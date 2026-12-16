"""Independent 8-Gate TLMC Proven/Disproved Submission Validator.

Validates any single TLMC submission directory (`solutions/<id>/<user>_submission_<ts>/`)
or batch-audits all submissions under `solutions/`, verifying:
  [1/8] Package Layout & Path Hygiene (clean files, naming, zero leaked host paths)
  [2/8] Lean Toolchain & Config (`lean-toolchain`, `warn.sorry = true`, `warningAsError = true`)
  [3/8] Forbidden Tokens Scan (zero `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`)
  [4/8] Full `lake build --no-ansi` & Strict Direct Compile (`-DwarningAsError=true`)
  [5/8] Kernel Axiom Audit (`Lean.collectAxioms` -> `{propext, Classical.choice, Quot.sound}`)
  [6/8] Independent Computational Script (`python3 verify.py` exits 0)
  [7/8] LaTeX / PDF Verification (`%PDF-` + isolated 2-pass `pdflatex` zero-warning check)
  [8/8] Proven / Disproved Verdict Consistency & Bilingual Semantic Alignment (deterministic + optional `--llm-audit`)
"""

from __future__ import annotations

import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any

from pipeline.lean_runner import (
    REPO_ROOT,
    make_lean_env,
    run_compliance_audit,
    run_lake_build,
    strip_lean_comments_and_strings,
)
from pipeline.llm_client import MiniMaxClient, extract_json_block
from pipeline.tlmc_ingest import TLMCConjecture, load_tlmc_conjecture, normalize_conjecture_id
from pipeline.tlmc_prompts import build_tlmc_verdict_alignment_messages

SUBMISSION_DIR_RE = re.compile(r"^[A-Za-z0-9_-]+_submission_\d{14}$")
LEAKED_PATH_PATTERNS = (
    re.compile(r"/(?:media|mnt)/[A-Za-z0-9_.-]+(?:/[^\s\"'`]+)?"),
    re.compile(r"/Users/[A-Za-z0-9_.-]+/"),
    re.compile(r"/home/[A-Za-z0-9_.-]+/"),
)
JUNK_SUFFIXES = {".aux", ".log", ".out", ".fls", ".fdb_latexmk", ".synctex.gz", ".toc"}
LATEX_WARN_RE = re.compile(
    r"(Overfull \\hbox|Underfull \\hbox|LaTeX Warning|Package .* Warning|Undefined control sequence|^! )",
    flags=re.IGNORECASE | re.MULTILINE,
)


def detect_verdict_in_text(text: str, *, source_kind: str = "generic") -> str | None:
    """Heuristically extract declared verdict (`'Proven'` or `'Disproved'`) from an artifact."""
    head = text[:2500]

    # 1. Explicit Verdict field (strongest signal, e.g. `- **Verdict**: **Proven**`)
    m_explicit = re.search(
        r"(?:\*\*)?Verdict(?:\*\*)?\s*[:\-]\s*(?:\*\*)?(Proven|Disproved|Disproven|True|False)\b",
        head,
        flags=re.IGNORECASE,
    )
    if m_explicit:
        tok = m_explicit.group(1).lower()
        return "Disproved" if tok in {"disproved", "disproven", "false"} else "Proven"

    # 2. Title-level signal (`Disproof of Conjecture` / `Refutation` vs `Proof of Conjecture`)
    title_block = "\n".join(head.splitlines()[:25])
    if re.search(
        r"\b(Disproof|Disproved|Disproven|Refutation|Counterexample)\b",
        title_block,
        flags=re.IGNORECASE,
    ):
        return "Disproved"
    if re.search(
        r"(?:^|\W)(?:Proof|Proved|Proven)\s+of\s+(?:Conjecture|\d{5,11}|the\b)",
        title_block,
        flags=re.IGNORECASE,
    ):
        return "Proven"

    # 3. Lean source docstring / declaration signal
    if source_kind == "lean":
        cleaned = strip_lean_comments_and_strings(text)
        if re.search(r"\b(disproof|disprove|counterexample|conjecture_false)\b", text[:3000], re.IGNORECASE):
            return "Disproved"
        if re.search(r"theorem\s+\w*not_|theorem\s+\w*false\b|:\s*¬", cleaned, re.IGNORECASE):
            return "Disproved"
        if re.search(r"\btheorem\s+[A-Za-z_]", cleaned):
            return "Proven"

    return None


def analyze_lean_verdict_structure(lean_code: str) -> dict[str, Any]:
    """Inspect Lean source structurally to report public theorems and negation/counterexample cues."""
    cleaned = strip_lean_comments_and_strings(lean_code)
    pub_theorems = re.findall(
        r"(?m)^\s*(?:theorem|lemma|proposition|corollary)\s+([A-Za-z_][A-Za-z0-9_']*)",
        cleaned,
    )
    has_negation = bool(re.search(r"(?:¬|\bNot\b|→\s*False\b|≠)", cleaned))
    has_exists = bool(re.search(r"(?:∃|\bExists\b)", cleaned))
    has_counterexample_name = bool(
        re.search(
            r"\b(counterexample|disproof|disprove|false|refute|neg|violat|exceed)\w*",
            " ".join(pub_theorems),
            flags=re.IGNORECASE,
        )
    )
    return {
        "public_theorem_count": len(pub_theorems),
        "public_theorems": pub_theorems,
        "has_negation_symbol": has_negation,
        "has_existential": has_exists,
        "has_counterexample_decl_name": has_counterexample_name,
    }


def compile_latex_isolated(tex_path: Path, timeout_sec: int = 90) -> dict[str, Any]:
    """Compile `tex_path` in an isolated temporary directory (2 passes) and check for 0 warnings."""
    if not shutil.which("pdflatex"):
        return {
            "checked": False,
            "ok": True,
            "skipped_reason": "pdflatex not installed",
            "warnings": [],
            "errors": [],
        }

    with tempfile.TemporaryDirectory(prefix="tlmc_latex_chk_") as tmp:
        tmp_dir = Path(tmp)
        dst = tmp_dir / tex_path.name
        shutil.copy2(tex_path, dst)
        # Copy any sibling .bib/.sty/.cls assets if present
        for extra in tex_path.parent.iterdir():
            if extra.is_file() and extra.suffix in {".bib", ".sty", ".cls"}:
                shutil.copy2(extra, tmp_dir / extra.name)

        last_rc = 0
        for _ in range(2):
            proc = subprocess.run(
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", tex_path.name],
                cwd=str(tmp_dir),
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=timeout_sec,
            )
            last_rc = proc.returncode
            if last_rc != 0:
                break

        log_path = tmp_dir / tex_path.with_suffix(".log").name
        log_text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.exists() else proc.stdout
        warnings = [
            line.strip()
            for line in log_text.splitlines()
            if LATEX_WARN_RE.search(line)
        ]
        pdf_out = tmp_dir / tex_path.with_suffix(".pdf").name
        return {
            "checked": True,
            "ok": last_rc == 0 and pdf_out.exists() and len(warnings) == 0,
            "returncode": last_rc,
            "pdf_generated": pdf_out.exists(),
            "warnings": warnings[:20],
            "errors": [line.strip() for line in log_text.splitlines() if line.startswith("! ")][:10],
        }


def run_verify_script(script_path: Path, timeout_sec: int = 90) -> dict[str, Any]:
    """Execute a submission's `verify.py` script in its directory and capture output."""
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["python3", script_path.name],
            cwd=str(script_path.parent),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout_sec,
        )
        dur = round(time.monotonic() - t0, 2)
        out = proc.stdout.strip()
        return {
            "ok": proc.returncode == 0 and bool(out),
            "returncode": proc.returncode,
            "duration_sec": dur,
            "output": out,
        }
    except subprocess.TimeoutExpired:
        return {
            "ok": False,
            "returncode": -1,
            "duration_sec": round(time.monotonic() - t0, 2),
            "output": f"TIMEOUT after {timeout_sec}s",
        }


def check_package_hygiene(sub_dir: Path, *, strict_naming: bool = True) -> dict[str, Any]:
    """Gate 1: Verify TLMC folder naming, required deliverables, zero junk files, zero leaked paths."""
    issues: list[str] = []
    warnings: list[str] = []

    if strict_naming and not SUBMISSION_DIR_RE.match(sub_dir.name):
        issues.append(
            f"Directory name `{sub_dir.name}` does not match `<github_id>_submission_<YYYYMMDDHHMMSS>`"
        )

    lean_dir = sub_dir / "lean"
    required = [
        sub_dir / "README.md",
        sub_dir / "verify.py",
        sub_dir / "verification.txt",
        lean_dir / "lean-toolchain",
        lean_dir / "lakefile.toml",
        lean_dir / "Solution.lean",
        lean_dir / "Solution" / "Main.lean",
    ]
    missing = [str(p.relative_to(sub_dir)) for p in required if not p.exists()]
    tex_files = sorted(sub_dir.glob("*.tex"))
    pdf_files = sorted(sub_dir.glob("*.pdf"))
    if not tex_files:
        missing.append("*.tex")
    if not pdf_files:
        missing.append("*.pdf")
    if missing:
        issues.append(f"Missing required files: {missing}")

    # Check for forbidden junk files or stray dot-directories outside lean/.lake
    junk: list[str] = []
    for p in sub_dir.rglob("*"):
        rel = p.relative_to(sub_dir)
        parts = rel.parts
        if len(parts) >= 2 and parts[0] == "lean" and parts[1] == ".lake":
            continue
        if "__pycache__" in parts or ".source" in parts:
            junk.append(str(rel))
            continue
        if p.is_file() and p.suffix in JUNK_SUFFIXES:
            junk.append(str(rel))
    if junk:
        issues.append(f"Stray temporary/build artifacts found: {junk[:10]}")

    # Check for leaked host/server absolute paths
    leaked: list[str] = []
    scan_files = [
        sub_dir / "README.md",
        sub_dir / "verification.txt",
        sub_dir / "verify.py",
        lean_dir / "lakefile.toml",
        lean_dir / "lake-manifest.json",
        *tex_files,
    ]
    for sf in scan_files:
        if not sf.exists() or not sf.is_file():
            continue
        content = sf.read_text(encoding="utf-8", errors="replace")
        for pat in LEAKED_PATH_PATTERNS:
            m = pat.search(content)
            if m:
                leaked.append(f"{sf.relative_to(sub_dir)}: {m.group(0)}")
                break
    if leaked:
        issues.append(f"Leaked absolute local/server paths: {leaked}")

    clean_file_count = sum(
        1
        for p in sub_dir.rglob("*")
        if p.is_file()
        and not (len(p.relative_to(sub_dir).parts) >= 2 and p.relative_to(sub_dir).parts[0] == "lean" and p.relative_to(sub_dir).parts[1] == ".lake")
    )

    return {
        "ok": len(issues) == 0,
        "issues": issues,
        "warnings": warnings,
        "clean_file_count": clean_file_count,
        "tex_file": str(tex_files[0].name) if tex_files else None,
        "pdf_file": str(pdf_files[0].name) if pdf_files else None,
    }


def _infer_conjecture_id(sub_dir: Path, explicit_id: str | None) -> str | None:
    if explicit_id:
        return normalize_conjecture_id(explicit_id)
    if sub_dir.parent.name.isdigit() and len(sub_dir.parent.name) >= 5:
        return normalize_conjecture_id(sub_dir.parent.name)
    m = re.search(r"(\d{11})", str(sub_dir))
    return m.group(1) if m else None


def verify_tlmc_submission(
    sub_dir: Path,
    *,
    conjecture_id: str | None = None,
    conjecture_file: Path | None = None,
    skip_build: bool = False,
    check_latex: bool = True,
    llm_audit: bool = False,
    model: str | None = None,
    strict_naming: bool = True,
    expected_verdict: str | None = None,
) -> dict[str, Any]:
    """Run the complete 8-gate Proven/Disproved verification audit on a TLMC submission."""
    sub_dir = sub_dir.resolve()
    t0 = time.monotonic()
    cid = _infer_conjecture_id(sub_dir, conjecture_id)
    lean_dir = sub_dir / "lean"

    # Gate 1: Package Layout & Path Hygiene
    g1 = check_package_hygiene(sub_dir, strict_naming=strict_naming)

    # Gate 2 & 3 & 4 & 5: Lean Build, Strict Direct Compile, Forbidden Tokens, Kernel Axioms
    build_res = None
    strict_ok = False
    strict_out = ""
    if lean_dir.exists():
        if not skip_build:
            build_res = run_lake_build(lean_dir, lib_name="Solution")
            strict_ok = build_res.ok
            strict_out = build_res.strict_direct_output or build_res.combined_output
        else:
            # Even when skipping full lake build, still run fast direct strict compile
            env = make_lean_env()
            p1 = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", "Solution/Main.lean"],
                cwd=str(lean_dir),
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=120,
            )
            p2 = subprocess.run(
                ["lake", "env", "lean", "-DwarningAsError=true", "Solution.lean"],
                cwd=str(lean_dir),
                env=env,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=120,
            )
            strict_ok = p1.returncode == 0 and p2.returncode == 0
            strict_out = (p1.stdout + "\n" + p2.stdout).strip()
        audit = run_compliance_audit(lean_dir, skip_build=True, skip_linter=True)
    else:
        audit = {"passed": False, "error": "Missing lean/ directory"}

    g2 = {
        "ok": bool((audit.get("config") or {}).get("ok")),
        "details": audit.get("config") or {},
    }
    static_info = audit.get("static_scan") or {}
    g3 = {
        "ok": bool(static_info.get("ok")) and len(static_info.get("violations") or []) == 0 and lean_dir.exists(),
        "violations": static_info.get("violations") or [],
    }
    g4 = {
        "ok": strict_ok,
        "skip_build": skip_build,
        "duration_sec": build_res.duration_sec if build_res else None,
        "output_excerpt": strict_out[:1200],
    }
    axioms_info = audit.get("axiom_audit") or {}
    axiom_results = axioms_info.get("results") or {}
    g5 = {
        "ok": bool(axioms_info.get("ok")) and len(axiom_results) > 0,
        "declaration_count": len(axiom_results),
        "declarations": axiom_results,
        "non_standard": axioms_info.get("disallowed") or {},
        "kernel_hygiene_ok": bool(axioms_info.get("kernel_hygiene_ok", False)),
        "kernel_issues": axioms_info.get("kernel_issues") or [],
        "disproof_junk_uses": axioms_info.get("disproof_junk_uses") or [],
        "nonvacuity_witnesses": axioms_info.get("nonvacuity_witnesses") or [],
    }

    # Gate 6: Independent Python verification script
    verify_py = sub_dir / "verify.py"
    if verify_py.exists():
        g6 = run_verify_script(verify_py)
    else:
        g6 = {"ok": False, "returncode": -1, "duration_sec": 0.0, "output": "Missing verify.py"}

    # Gate 7: LaTeX / PDF verification
    pdf_files = sorted(sub_dir.glob("*.pdf"))
    tex_files = sorted(sub_dir.glob("*.tex"))
    pdf_valid = False
    pdf_size = 0
    if pdf_files:
        raw_head = pdf_files[0].read_bytes()[:8]
        pdf_size = pdf_files[0].stat().st_size
        pdf_valid = raw_head.startswith(b"%PDF-") and pdf_size > 1024
    latex_compile = (
        compile_latex_isolated(tex_files[0])
        if (check_latex and tex_files)
        else {"checked": False, "ok": True, "warnings": [], "errors": []}
    )
    g7 = {
        "ok": pdf_valid and bool(latex_compile.get("ok")),
        "pdf_valid": pdf_valid,
        "pdf_size_bytes": pdf_size,
        "latex_compile": latex_compile,
    }

    # Gate 8: Proven / Disproved Verdict Consistency & Bilingual Semantic Alignment
    readme_txt = (sub_dir / "README.md").read_text(encoding="utf-8", errors="replace") if (sub_dir / "README.md").exists() else ""
    tex_txt = tex_files[0].read_text(encoding="utf-8", errors="replace") if tex_files else ""
    main_lean_path = lean_dir / "Solution" / "Main.lean"
    lean_txt = main_lean_path.read_text(encoding="utf-8", errors="replace") if main_lean_path.exists() else ""

    v_readme = detect_verdict_in_text(readme_txt, source_kind="readme")
    v_tex = detect_verdict_in_text(tex_txt, source_kind="tex")
    v_lean = detect_verdict_in_text(lean_txt, source_kind="lean")
    observed_verdicts = {v for v in (v_readme, v_tex, v_lean) if v is not None}

    verdict_issues: list[str] = []
    if len(observed_verdicts) == 0:
        detected_verdict = "Unknown"
        verdict_issues.append("Could not detect explicit Proven/Disproved verdict in README.md, proof.tex, or Main.lean.")
    elif len(observed_verdicts) > 1:
        detected_verdict = "Conflict"
        verdict_issues.append(
            f"Conflicting verdicts across files: README={v_readme}, proof.tex={v_tex}, Main.lean={v_lean}"
        )
    else:
        detected_verdict = next(iter(observed_verdicts))

    if expected_verdict:
        exp_norm = "Disproved" if expected_verdict.lower().startswith("dis") else "Proven"
        if detected_verdict != exp_norm:
            verdict_issues.append(
                f"Detected verdict `{detected_verdict}` does not match expected `{exp_norm}`."
            )

    lean_struct = analyze_lean_verdict_structure(lean_txt)
    if lean_struct["public_theorem_count"] == 0:
        verdict_issues.append("No public theorem/lemma/proposition declaration found in Solution/Main.lean.")

    # Load official bilingual conjecture if available
    conj: TLMCConjecture | None = None
    conj_load_err: str | None = None
    if cid or conjecture_file:
        try:
            conj = load_tlmc_conjecture(
                conjecture_id=cid,
                conjecture_file=conjecture_file,
                allow_remote_fetch=False,
            )
        except Exception as exc:
            conj_load_err = str(exc)

    llm_review: dict[str, Any] | None = None
    if llm_audit:
        if conj is None:
            verdict_issues.append(f"Cannot run --llm-audit: failed to load conjecture ({conj_load_err}).")
        elif detected_verdict not in {"Proven", "Disproved"}:
            verdict_issues.append("Cannot run --llm-audit: unresolved/conflicting declared verdict.")
        else:
            client = MiniMaxClient(model=model)
            resp = client.chat(
                build_tlmc_verdict_alignment_messages(
                    conj,
                    detected_verdict,
                    lean_txt,
                    g5["declarations"],
                    verify_output=g6.get("output", ""),
                    is_skeleton=False,
                ),
                temperature=0.1,
                max_tokens=16384,
                reasoning_effort="low",
                progress_label=f"tlmc_audit#{cid}",
            )
            try:
                llm_review = extract_json_block(resp["content"])
            except Exception as exc:
                llm_review = {"overall_verdict": "parse_error", "error": str(exc)}
                verdict_issues.append(f"LLM audit JSON parse error: {exc}")

            if isinstance(llm_review, dict) and llm_review.get("overall_verdict") != "parse_error":
                if llm_review.get("verdict_consistent") is False:
                    verdict_issues.append(
                        f"LLM reviewer flagged verdict inconsistency (declared={detected_verdict}, detected={llm_review.get('detected_verdict')})."
                    )
                for lang_key in ("overall_verdict", "english_aligned", "chinese_aligned"):
                    if llm_review.get(lang_key) == "misaligned":
                        verdict_issues.append(f"LLM reviewer flagged `{lang_key}=misaligned`.")
                for b in llm_review.get("blocking_issues") or []:
                    verdict_issues.append(f"LLM blocking issue: {b}")

    g8 = {
        "ok": len(verdict_issues) == 0,
        "verdict": detected_verdict,
        "verdict_by_file": {"README.md": v_readme, "proof.tex": v_tex, "Main.lean": v_lean},
        "lean_structure": lean_struct,
        "conjecture_loaded": conj is not None,
        "conjecture_id": conj.conjecture_id if conj else cid,
        "issues": verdict_issues,
        "llm_review": llm_review,
    }

    gates = {
        "1_package_hygiene": g1,
        "2_lean_config": g2,
        "3_forbidden_tokens": g3,
        "4_lean_build_strict": g4,
        "5_kernel_axioms": g5,
        "6_verify_script": g6,
        "7_latex_pdf": g7,
        "8_verdict_alignment": g8,
    }
    passed_count = sum(1 for g in gates.values() if g["ok"])
    all_passed = passed_count == len(gates)

    return {
        "conjecture_id": cid or "unknown",
        "submission_dir": str(sub_dir),
        "verdict": detected_verdict,
        "passed": all_passed,
        "gates_passed": passed_count,
        "gates_total": len(gates),
        "duration_sec": round(time.monotonic() - t0, 2),
        "gates": gates,
    }


def discover_tlmc_submissions(solutions_root: Path | None = None) -> list[Path]:
    """Find all `<solutions_root>/<id>/<user>_submission_<ts>` submission directories."""
    root = solutions_root or (REPO_ROOT / "solutions")
    if not root.exists():
        return []
    found: list[Path] = []
    for cid_dir in sorted(root.iterdir()):
        if not cid_dir.is_dir() or cid_dir.name.startswith("."):
            continue
        for sub in sorted(cid_dir.iterdir()):
            if sub.is_dir() and not sub.name.startswith(".") and (sub / "lean").exists():
                found.append(sub)
    return found


def format_verification_summary(report: dict[str, Any]) -> str:
    """Format a human-readable 8-gate summary for CLI output."""
    status = "PASS" if report["passed"] else "FAIL"
    lines = [
        f"=== TLMC 8-Gate Proven/Disproved Audit: {status} ({report['gates_passed']}/{report['gates_total']}) ===",
        f"Conjecture : {report['conjecture_id']} | Verdict: {report['verdict']} | Time: {report['duration_sec']}s",
        f"Submission : {report['submission_dir']}",
    ]
    labels = [
        ("1_package_hygiene", "[1/8] Package & Hygiene "),
        ("2_lean_config", "[2/8] Lean Config       "),
        ("3_forbidden_tokens", "[3/8] Forbidden Tokens  "),
        ("4_lean_build_strict", "[4/8] Build & Strict    "),
        ("5_kernel_axioms", "[5/8] Kernel Axioms     "),
        ("6_verify_script", "[6/8] verify.py Script  "),
        ("7_latex_pdf", "[7/8] LaTeX / PDF       "),
        ("8_verdict_alignment", "[8/8] Verdict & Align   "),
    ]
    for key, label in labels:
        g = report["gates"][key]
        tag = "OK" if g["ok"] else "FAIL"
        extra = ""
        if key == "1_package_hygiene":
            extra = f" ({g['clean_file_count']} clean files)" if g["ok"] else f" ({g['issues']})"
        elif key == "5_kernel_axioms":
            if g["ok"]:
                extra = f" ({g['declaration_count']} decls, standard axioms + kernel hygiene OK)"
            else:
                extra = f" (disallowed={g['non_standard']}, kernel_issues={g.get('kernel_issues')}, junk={g.get('disproof_junk_uses')})"
        elif key == "6_verify_script":
            extra = f" (rc={g['returncode']}, {g['duration_sec']}s)"
        elif key == "7_latex_pdf":
            lc = g.get("latex_compile") or {}
            if lc.get("checked"):
                extra = f" (pdf={g['pdf_size_bytes']}B, pdflatex 0 warnings)" if g["ok"] else f" (warnings={len(lc.get('warnings') or [])}, errors={lc.get('errors')})"
            else:
                extra = f" (pdf={g['pdf_size_bytes']}B)"
        elif key == "8_verdict_alignment":
            extra = f" (verdict={g['verdict']}, theorems={g['lean_structure']['public_theorem_count']}"
            if g.get("llm_review"):
                lr = g["llm_review"]
                extra += f", LLM: {lr.get('overall_verdict')}/EN={lr.get('english_aligned')}/ZH={lr.get('chinese_aligned')}/risk={lr.get('reviewer_risk')}"
            extra += ")"
            if g["issues"]:
                extra += f" ISSUES={g['issues']}"
        lines.append(f"  {label}: {tag}{extra}")
    return "\n".join(lines)
