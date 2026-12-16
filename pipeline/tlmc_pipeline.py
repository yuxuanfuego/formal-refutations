#!/usr/bin/env python3
"""End-to-end TLMC Proven/Disproved Automated Solver & 8-Gate Validator CLI.

Subcommands:
  1. `verify`: Run the 8-gate Proven/Disproved audit on a single submission or `--all` submissions
     under `solutions/` (checks hygiene, toolchain, forbidden tokens, strict build, kernel axioms,
     `verify.py`, isolated `pdflatex` 0-warning compile, and Proven/Disproved bilingual alignment).
  2. `solve`: End-to-end automated solver for a TLMC conjecture (`--conjecture-id <11-digit>`):
     Stage 0: Bilingual ingest + unclaimed guard
     Stage 1: Python `explore.py` execution + evidence-backed Proven/Disproved triage & DAG plan
     Stage 2: Shared v0.3 Staged Lean Prover (Skeleton + Pre-Proof Bilingual Verdict Gate +
              Per-Lemma Solver with Signature Lock & Fresh Strategy Reset + Stage C Auto-Polish)
     Stage 3: Standalone `verify.py`, 0-warning `proof.tex`/`proof.pdf`, `README.md`,
              sanitized `verification.txt`, and final 8-Gate Proven/Disproved Self-Audit.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

from pipeline.checkpoint import CheckpointManager
from pipeline.explorer import (
    ExplorationRound,
    run_iterative_exploration,
    run_python_script,
)
from pipeline.ingest import IngestedPaper
from pipeline.lean_runner import REPO_ROOT, make_lean_env, run_compliance_audit, scaffold_paper_project
from pipeline.llm_client import MiniMaxClient, extract_code_block, extract_json_block
from pipeline.staged_prover import run_staged_prover
from pipeline.tlmc_ingest import (
    TLMCConjecture,
    check_tlmc_claim_status,
    conjecture_to_ingested_paper,
    load_tlmc_conjecture,
    normalize_conjecture_id,
)
from pipeline.tlmc_prompts import (
    build_tlmc_explore_messages,
    build_tlmc_explore_repair_messages,
    build_tlmc_latex_messages,
    build_tlmc_latex_repair_messages,
    build_tlmc_skeleton_messages,
    build_tlmc_triage_plan_messages,
    build_tlmc_verdict_alignment_messages,
    build_tlmc_verify_script_messages,
)
from pipeline.tlmc_verify import (
    LATEX_WARN_RE,
    discover_tlmc_submissions,
    format_verification_summary,
    run_verify_script,
    verify_tlmc_submission,
)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _run_python_code(script_path: Path, timeout_sec: int = 30) -> tuple[bool, str]:
    return run_python_script(script_path, timeout_sec=timeout_sec)


def _compile_proof_tex_in_dir(sub_dir: Path, timeout_sec: int = 90) -> tuple[bool, list[str], str]:
    """Compile `proof.tex` -> `proof.pdf` (2 passes) inside `sub_dir`, inspect warnings, and clean aux files."""
    if not shutil.which("pdflatex"):
        return False, ["pdflatex is not installed on PATH"], ""
    last_rc = 0
    stdout_buf = ""
    for _ in range(2):
        proc = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "proof.tex"],
            cwd=str(sub_dir),
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout_sec,
        )
        last_rc = proc.returncode
        stdout_buf = proc.stdout
        if last_rc != 0:
            break
    log_path = sub_dir / "proof.log"
    log_txt = log_path.read_text(encoding="utf-8", errors="replace") if log_path.exists() else stdout_buf
    warns = [line.strip() for line in log_txt.splitlines() if LATEX_WARN_RE.search(line)]
    pdf_ok = (sub_dir / "proof.pdf").exists() and (sub_dir / "proof.pdf").stat().st_size > 1024
    # Clean auxiliary files immediately so the submission directory stays spotless
    for suffix in (".aux", ".log", ".out", ".toc"):
        aux = sub_dir / f"proof{suffix}"
        if aux.exists():
            aux.unlink()
    ok = last_rc == 0 and pdf_ok and len(warns) == 0
    return ok, warns, log_txt[-3000:]


def _render_tlmc_readme(
    conj: TLMCConjecture,
    verdict: str,
    short_title: str,
    triage_rationale: str,
    decls: list[str],
) -> str:
    verb = "Proof" if verdict == "Proven" else "Disproof"
    decl_lines = "\n".join(f"  - `{d}`" for d in sorted(decls)) if decls else "  - (See `lean/Solution/Main.lean`)"
    return (
        f"# {verb} of Conjecture {conj.conjecture_id} ({short_title})\n\n"
        f"- **Conjecture**: `conjectures/{conj.conjecture_id}.md`\n"
        f"- **Verdict**: **{verdict}**\n"
        f"- **Summary**: {triage_rationale}\n"
        f"- **Verified Lean 4 Declarations**:\n{decl_lines}\n"
        f"- **Files**:\n"
        f"  - `proof.tex` / `proof.pdf`: complete mathematical {verb.lower()} and semantic alignment table.\n"
        f"  - `lean/`: standalone Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization (`Solution/Main.lean`), zero `sorry`, zero `native_decide`, zero warnings, standard axioms only.\n"
        f"  - `verify.py`: independent Python verification script.\n"
        f"  - `verification.txt`: reproducible 5/5 audit output and SHA-256 checksums.\n\n"
        f"## Reproducing Locally\n\n"
        f"```bash\n"
        f"cd lean && lake exe cache get && lake build\n"
        f"cd .. && python3 verify.py\n"
        f"```\n"
    )


def _write_sanitized_verification_txt(
    sub_dir: Path,
    conj_id: str,
    verify_out: str,
) -> str:
    lean_dir = sub_dir / "lean"
    vpath = sub_dir / "verification.txt"
    vpath.write_text("pending\n", encoding="utf-8")

    # Run official scripts/audit_lean.py with --submission-dir so [5/5] Submission Package is verified
    audit_script = REPO_ROOT / "scripts" / "audit_lean.py"
    env = make_lean_env()
    proc = subprocess.run(
        [
            "python3",
            str(audit_script),
            str(lean_dir),
            "--skip-build",
            "--submission-dir",
            str(sub_dir),
        ],
        cwd=str(sub_dir),
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=180,
    )
    audit_text = proc.stdout.strip().replace(f"Project: {lean_dir}", "Project: ./lean")

    # Strict direct compile verification
    p_strict = subprocess.run(
        [
            "bash",
            "-lc",
            "lake env lean -DwarningAsError=true Solution/Main.lean && lake env lean -DwarningAsError=true Solution.lean",
        ],
        cwd=str(lean_dir),
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=180,
    )
    strict_line = (
        "STRICT DIRECT COMPILE: PASS (0 warnings, 0 errors)"
        if p_strict.returncode == 0
        else f"STRICT DIRECT COMPILE: FAIL\n{p_strict.stdout.strip()}"
    )

    checksum_files = [
        "README.md",
        "proof.tex",
        "proof.pdf",
        "verify.py",
        "lean/lean-toolchain",
        "lean/lakefile.toml",
        "lean/Solution.lean",
        "lean/Solution/Main.lean",
    ]
    sha_lines = [
        f"{_sha256_file(sub_dir / rel)}  {rel}"
        for rel in checksum_files
        if (sub_dir / rel).exists()
    ]

    report = (
        f"=== Conjecture {conj_id} Verification Report ===\n"
        f"Toolchain: leanprover/lean4:v4.36.0\n\n"
        f"=== 1. Lean 4 Full Build & Compliance Audit ===\n"
        f"{audit_text}\n\n"
        f"=== 2. Strict Direct Compilation Check (-DwarningAsError=true) ===\n"
        f"{strict_line}\n\n"
        f"=== 3. Independent Python Verification (verify.py) ===\n"
        f"{verify_out.strip()}\n\n"
        f"=== 4. SHA-256 Checksums ===\n"
        + "\n".join(sha_lines)
        + "\n"
    )
    # Guarantee no leaked local server paths
    report = report.replace(str(sub_dir), ".")
    report = report.replace(str(REPO_ROOT), ".")
    vpath.write_text(report, encoding="utf-8")
    return report


def solve_tlmc_conjecture(
    *,
    conjecture_id: str | None = None,
    conjecture_file: Path | None = None,
    github_id: str | None = None,
    forced_verdict: str | None = None,
    out_root: Path | None = None,
    model: str | None = None,
    reasoning_effort: str | None = None,
    temperature: float | None = 0.2,
    max_skeleton_iters: int = 5,
    max_item_iters: int = 6,
    reset_after: int = 3,
    max_polish_iters: int = 2,
    max_explore_rounds: int = 1,
    explore_timeout: int = 30,
    resume: bool = False,
    allow_claimed: bool = False,
    check_remote_claim: bool = False,
    skip_skeleton_audit: bool = False,
    skip_final_llm_audit: bool = False,
    client_override: MiniMaxClient | None = None,
) -> dict[str, Any]:
    """End-to-end automated TLMC Proven/Disproved solver & 8-gate self-auditor."""
    t_start = time.monotonic()
    resolved_github_id = (
        github_id
        or os.environ.get("TLMC_GITHUB_ID")
        or os.environ.get("GITHUB_USER")
        or ""
    ).strip()
    if not resolved_github_id:
        raise ValueError(
            "github_id is required; pass --github-id <your_github_username> or set TLMC_GITHUB_ID."
        )
    github_id = resolved_github_id
    solutions_root = (out_root or (REPO_ROOT / "solutions")).resolve()

    # ---- Stage 0: Bilingual Ingest & Unclaimed Guard ----
    conj = load_tlmc_conjecture(
        conjecture_id=conjecture_id,
        conjecture_file=conjecture_file,
    )
    cid = conj.conjecture_id
    print(f"[0/4] Loaded TLMC Conjecture {cid} from {conj.source_path}", flush=True)

    claim = check_tlmc_claim_status(
        cid,
        local_solutions_dir=solutions_root,
        check_remote=check_remote_claim,
    )
    if claim["claimed"] and not allow_claimed:
        raise RuntimeError(
            f"Conjecture {cid} appears already claimed ({claim}). Pass --allow-claimed to override."
        )

    work_dir = solutions_root / ".tlmc_work" / cid
    work_dir.mkdir(parents=True, exist_ok=True)
    ckpt = CheckpointManager(work_dir / "checkpoint.json")
    client = client_override or MiniMaxClient(model=model, reasoning_effort=reasoning_effort)

    if resume and ckpt.exists():
        ckpt.load()
        client.restore_usage(ckpt.data.get("usage"))
        sub_dir = Path(ckpt.data["submission_dir"])
        print(
            f"      Resuming TLMC checkpoint (stage={ckpt.data.get('stage')}, sub_dir={sub_dir.name})",
            flush=True,
        )
    else:
        ts = dt.datetime.now().strftime("%Y%m%d%H%M%S")
        sub_dir = solutions_root / cid / f"{github_id}_submission_{ts}"
        sub_dir.mkdir(parents=True, exist_ok=True)
        ckpt.init_new(
            paper_id=f"tlmc_{cid}",
            mode="tlmc_staged",
            model=client.model,
            lib_name="Solution",
            source_meta=conj.to_metadata(),
        )
        ckpt.data["submission_dir"] = str(sub_dir)
        ckpt.data["conjecture_id"] = cid
        ckpt.data["github_id"] = github_id
        ckpt.save()

    forced_norm: str | None = None
    if forced_verdict and forced_verdict.lower() != "auto":
        forced_norm = "Disproved" if forced_verdict.lower().startswith("dis") else "Proven"

    # ---- Stage 1: Exploration (`explore.py`) & Evidence-Backed Verdict Triage ----
    if resume and ckpt.data.get("triage_plan"):
        triage_plan = ckpt.data["triage_plan"]
        explore_code = ckpt.data.get("explore_code") or ""
        explore_output = ckpt.data.get("explore_output") or ""
        verdict = str(triage_plan.get("verdict") or forced_norm or "Proven")
        print(
            f"[1/4] Resumed TLMC triage verdict={verdict} ({triage_plan.get('short_title', '')})",
            flush=True,
        )
    else:
        print(
            f"[1/4] Generating & executing Python exploration script(s) for {cid} "
            f"(max_rounds={max_explore_rounds}) ...",
            flush=True,
        )

        def _tlmc_round_builder(r_idx: int, prior: list[ExplorationRound]) -> list[dict[str, str]]:
            msgs = build_tlmc_explore_messages(conj, forced_verdict=forced_norm)
            if r_idx > 1 and prior:
                prior_summary = "\n\n".join(
                    f"### Prior Round {p.round_idx} (ok={p.ok}, signal={p.signal})\n```\n{p.output[:2500]}\n```"
                    for p in prior[-2:]
                )
                msgs[-1]["content"] += (
                    f"\n\n### Iterative Refinement (Round {r_idx}/{max_explore_rounds})\n"
                    f"Previous round(s) did not yet settle the conjecture. Design a qualitatively "
                    f"stronger or structurally different search building on prior findings:\n{prior_summary}\n"
                    f"Print `STATUS: COUNTEREXAMPLE_FOUND` ONLY if an independently verified counterexample is found."
                )
            return msgs

        exp_res = run_iterative_exploration(
            target_id=cid,
            work_dir=work_dir,
            client=client,
            round_prompt_builder=_tlmc_round_builder,
            repair_prompt_builder=lambda _r_idx, code, err: build_tlmc_explore_repair_messages(
                conj, code, err
            ),
            max_rounds=max_explore_rounds,
            max_repairs_per_round=1,
            timeout_sec=explore_timeout,
            temperature=temperature,
            progress_prefix="tlmc_explore",
        )
        explore_code = exp_res.final_code
        explore_output = exp_res.combined_output if len(exp_res.rounds) > 1 else exp_res.final_output

        print(f"      Triaging Proven vs Disproved & planning Lean 4 DAG ...", flush=True)
        tri_resp = client.chat(
            build_tlmc_triage_plan_messages(
                conj, explore_code, explore_output, forced_verdict=forced_norm
            ),
            temperature=temperature,
            max_tokens=16384,
            reasoning_effort=client.reasoning_effort or "medium",
            progress_label=f"tlmc_triage#{cid}",
        )
        triage_plan = extract_json_block(tri_resp["content"])
        if not isinstance(triage_plan, dict):
            raise RuntimeError("TLMC triage planner did not return a JSON object")
        raw_v = str(triage_plan.get("verdict") or forced_norm or "Proven")
        verdict = "Disproved" if raw_v.lower().startswith("dis") else "Proven"
        triage_plan["verdict"] = verdict
        ckpt.data["explore_code"] = explore_code
        ckpt.data["explore_output"] = explore_output
        ckpt.data["triage_plan"] = triage_plan
        ckpt.save()
        print(
            f"      Triage verdict: {verdict} (confidence={triage_plan.get('confidence')}, "
            f"{len(triage_plan.get('items') or [])} Lean items)",
            flush=True,
        )

    short_title = str(triage_plan.get("short_title") or f"Conjecture {cid}")
    strategy_notes = (
        f"Title: {short_title}\n"
        f"Rationale: {triage_plan.get('triage_rationale', '')}\n"
        f"Statement: {triage_plan.get('mathematical_statement', '')}\n"
        f"Strategy: {triage_plan.get('formalization_strategy', '')}\n"
    )
    adapted_paper = conjecture_to_ingested_paper(
        conj,
        verdict=verdict,
        strategy_notes=strategy_notes,
        explore_output=explore_output,
        source_dir=work_dir,
    )

    # ---- Stage 2: Shared v0.3 Staged Lean Prover (with Bilingual TLMC Verdict Gate!) ----
    lean_dir = sub_dir / "lean"

    def _tlmc_align_builder(
        _paper: IngestedPaper,
        code: str,
        axiom_results: dict[str, list[str]],
        is_skeleton: bool,
    ) -> list[dict[str, str]]:
        return build_tlmc_verdict_alignment_messages(
            conj,
            verdict,
            code,
            axiom_results,
            is_skeleton=is_skeleton,
        )

    def _tlmc_scaffold(pdir: Path, _pid: str, lib: str, force_flag: bool) -> None:
        scaffold_paper_project(pdir, f"tlmc_{cid}", lib_name=lib, force=force_flag)

    print(f"[2/4] Running shared v0.3 Staged Lean Prover -> {lean_dir} ...", flush=True)
    plan, final_lean_code, lean_audit, item_records, total_attempts = run_staged_prover(
        paper=adapted_paper,
        project_dir=lean_dir,
        lib_name="Solution",
        client=client,
        ckpt=ckpt,
        resume=resume,
        force=not resume,
        max_skeleton_iters=max_skeleton_iters,
        max_item_iters=max_item_iters,
        reset_after=reset_after,
        max_polish_iters=max_polish_iters,
        temperature=temperature,
        skip_skeleton_audit=skip_skeleton_audit,
        work_dir=work_dir,
        precomputed_plan=triage_plan,
        skeleton_builder=build_tlmc_skeleton_messages,
        alignment_builder=_tlmc_align_builder,
        scaffold_fn=_tlmc_scaffold,
    )

    if not lean_audit.get("passed"):
        report = {
            "conjecture_id": cid,
            "verdict": verdict,
            "submission_dir": str(sub_dir),
            "passed": False,
            "stage_failed": "lean_prover",
            "lean_audit": lean_audit,
            "items": item_records,
            "total_attempts": total_attempts,
            "usage": client.usage_summary(),
            "duration_sec": round(time.monotonic() - t_start, 2),
        }
        (work_dir / "tlmc_report.json").write_text(
            json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        print(
            f"=== TLMC Solve {cid} ({verdict}) STOPPED at Lean Stage (run with --resume to continue) ===",
            flush=True,
        )
        return report

    # ---- Stage 3: Deliverables (verify.py, 0-warning proof.pdf, README.md, verification.txt) ----
    print(f"[3/4] Generating TLMC submission deliverables in {sub_dir} ...", flush=True)
    decls_map = (lean_audit.get("axiom_audit") or {}).get("results") or {}

    # 3a. Independent verify.py
    verify_py = sub_dir / "verify.py"
    v_resp = client.chat(
        build_tlmc_verify_script_messages(conj, verdict, final_lean_code, explore_code, explore_output),
        temperature=temperature,
        max_tokens=16384,
        reasoning_effort=client.reasoning_effort or "low",
        progress_label=f"tlmc_verify_py#{cid}",
    )
    v_code = extract_code_block(v_resp["content"], lang="python")
    verify_py.write_text(v_code.rstrip() + "\n", encoding="utf-8")
    verify_py.chmod(0o755)
    vres = run_verify_script(verify_py, timeout_sec=60)
    if not vres["ok"]:
        print("      verify.py failed; running 1 repair pass ...", flush=True)
        vr_resp = client.chat(
            build_tlmc_explore_repair_messages(conj, v_code, vres["output"]),
            temperature=temperature,
            max_tokens=16384,
            reasoning_effort=client.reasoning_effort or "low",
            progress_label=f"tlmc_verify_py_fix#{cid}",
        )
        v_code = extract_code_block(vr_resp["content"], lang="python")
        verify_py.write_text(v_code.rstrip() + "\n", encoding="utf-8")
        vres = run_verify_script(verify_py, timeout_sec=60)
    print(f"      verify.py: ok={vres['ok']} ({vres['duration_sec']}s)", flush=True)

    # 3b. Publication-grade proof.tex -> proof.pdf with 0-warning auto-repair loop
    tex_path = sub_dir / "proof.tex"
    tex_resp = client.chat(
        build_tlmc_latex_messages(
            conj,
            verdict,
            short_title,
            final_lean_code,
            decls_map,
            vres["output"],
            ckpt.data.get("skeleton_alignment"),
            github_id,
        ),
        temperature=temperature,
        max_tokens=16384,
        reasoning_effort=client.reasoning_effort or "low",
        progress_label=f"tlmc_latex#{cid}",
    )
    tex_src = extract_code_block(tex_resp["content"], lang="latex")
    tex_path.write_text(tex_src.rstrip() + "\n", encoding="utf-8")
    tex_ok, tex_warns, tex_log = _compile_proof_tex_in_dir(sub_dir)
    for lrep in range(1, 4):
        if tex_ok:
            break
        print(
            f"      proof.tex had {len(tex_warns)} warning(s)/error(s); running LaTeX auto-repair {lrep}/3 ...",
            flush=True,
        )
        diag = "\n".join(tex_warns) if tex_warns else tex_log
        lresp = client.chat(
            build_tlmc_latex_repair_messages(tex_src, diag),
            temperature=temperature,
            max_tokens=16384,
            reasoning_effort=client.reasoning_effort or "low",
            progress_label=f"tlmc_latex_fix{lrep}#{cid}",
        )
        new_tex = extract_code_block(lresp["content"], lang="latex")
        if new_tex.strip():
            tex_src = new_tex
            tex_path.write_text(tex_src.rstrip() + "\n", encoding="utf-8")
            tex_ok, tex_warns, tex_log = _compile_proof_tex_in_dir(sub_dir)
    print(f"      proof.pdf: ok={tex_ok} (warnings={len(tex_warns)})", flush=True)

    # 3c. README.md & sanitized verification.txt
    readme_txt = _render_tlmc_readme(
        conj,
        verdict,
        short_title,
        str(triage_plan.get("triage_rationale") or ""),
        list(decls_map.keys()),
    )
    (sub_dir / "README.md").write_text(readme_txt, encoding="utf-8")
    _write_sanitized_verification_txt(sub_dir, cid, vres["output"])

    # ---- Stage 4: Final 8-Gate Proven/Disproved Self-Audit ----
    print(f"[4/4] Running final 8-Gate Proven/Disproved Audit on {sub_dir} ...", flush=True)
    gate_report = verify_tlmc_submission(
        sub_dir,
        conjecture_id=cid,
        conjecture_file=conjecture_file,
        skip_build=True,  # already built strictly in Stage C; still runs strict direct compile!
        check_latex=True,
        llm_audit=not skip_final_llm_audit,
        model=model,
        expected_verdict=verdict,
    )
    print(format_verification_summary(gate_report), flush=True)

    ckpt.set_stage("done" if gate_report["passed"] else "audited", usage=client.usage_summary())
    full_report = {
        "conjecture_id": cid,
        "verdict": verdict,
        "short_title": short_title,
        "submission_dir": str(sub_dir),
        "passed": gate_report["passed"],
        "gate_report": gate_report,
        "items": item_records,
        "total_attempts": total_attempts,
        "usage": client.usage_summary(),
        "duration_sec": round(time.monotonic() - t_start, 2),
    }
    (work_dir / "tlmc_report.json").write_text(
        json.dumps(full_report, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    return full_report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="TLMC Proven/Disproved Automated Solver & 8-Gate Validator (v0.3)"
    )
    subparsers = parser.add_subparsers(dest="command", required=True)

    # ---- Subcommand: verify ----
    p_ver = subparsers.add_parser(
        "verify",
        help="Run the 8-gate Proven/Disproved audit on one or all TLMC submissions.",
    )
    grp = p_ver.add_mutually_exclusive_group(required=True)
    grp.add_argument("--submission", type=Path, help="Path to a single TLMC submission directory")
    grp.add_argument("--all", action="store_true", help="Audit all submissions under --solutions-root")
    p_ver.add_argument("--solutions-root", type=Path, default=None, help="Override solutions/ directory")
    p_ver.add_argument("--conjecture-id", default=None, help="Explicit 11-digit conjecture ID")
    p_ver.add_argument("--conjecture-file", type=Path, default=None, help="Explicit conjecture .md file")
    p_ver.add_argument("--expected-verdict", choices=["Proven", "Disproved"], default=None)
    p_ver.add_argument("--skip-build", action="store_true", help="Skip full lake build (still runs strict direct lean compile)")
    p_ver.add_argument("--no-latex", action="store_true", help="Skip isolated pdflatex recompile check")
    p_ver.add_argument("--llm-audit", action="store_true", help="Run deep bilingual LLM verdict alignment review")
    p_ver.add_argument("--model", default=None, help="Override LLM model for --llm-audit")
    p_ver.add_argument("--no-strict-naming", action="store_true", help="Allow custom submission directory names")
    p_ver.add_argument("--json-out", type=Path, default=None, help="Write machine-readable JSON report")

    # ---- Subcommand: solve ----
    p_sol = subparsers.add_parser(
        "solve",
        help="End-to-end automated TLMC Proven/Disproved solver (explore -> triage -> Lean -> PDF -> 8-gate audit).",
    )
    p_sol.add_argument("--conjecture-id", default=None, help="11-digit TLMC conjecture ID (e.g. 00000009492)")
    p_sol.add_argument("--conjecture-file", type=Path, default=None, help="Path to local conjecture .md file")
    p_sol.add_argument("--verdict", choices=["auto", "proven", "disproved"], default="auto", help="Verdict direction (default: auto)")
    p_sol.add_argument(
        "--github-id",
        default=os.environ.get("TLMC_GITHUB_ID") or os.environ.get("GITHUB_USER") or None,
        help="GitHub username for submission folder naming (or set TLMC_GITHUB_ID)",
    )
    p_sol.add_argument("--out-root", type=Path, default=None, help="Override solutions/ output root directory")
    p_sol.add_argument("--model", default=None, help="Override LLM model (default: LLM_MODEL / MINIMAX_MODEL)")
    p_sol.add_argument("--reasoning-effort", default=None, help="Override reasoning effort")
    p_sol.add_argument("--temperature", type=float, default=0.2)
    p_sol.add_argument("--max-skeleton-iters", type=int, default=5)
    p_sol.add_argument("--max-item-iters", type=int, default=6)
    p_sol.add_argument("--reset-after", type=int, default=3)
    p_sol.add_argument("--max-polish-iters", type=int, default=2)
    p_sol.add_argument("--max-explore-rounds", type=int, default=1, help="Iterative Python exploration rounds (default: 1)")
    p_sol.add_argument("--explore-timeout", type=int, default=30, help="Seconds per exploration script (default: 30)")
    p_sol.add_argument("--resume", action="store_true", help="Resume from .tlmc_work/<id>/checkpoint.json")
    p_sol.add_argument("--allow-claimed", action="store_true", help="Proceed even if conjecture is already marked claimed")
    p_sol.add_argument("--check-remote", action="store_true", help="Query GitHub API to verify upstream claim status")
    p_sol.add_argument("--skip-skeleton-audit", action="store_true")
    p_sol.add_argument("--skip-final-llm-audit", action="store_true")

    args = parser.parse_args(argv)

    if args.command == "verify":
        targets = (
            discover_tlmc_submissions(args.solutions_root)
            if args.all
            else [args.submission]
        )
        if not targets:
            print("No TLMC submissions found.", file=sys.stderr)
            return 1

        reports: list[dict[str, Any]] = []
        for sub in targets:
            rep = verify_tlmc_submission(
                sub,
                conjecture_id=args.conjecture_id if not args.all else None,
                conjecture_file=args.conjecture_file if not args.all else None,
                skip_build=args.skip_build,
                check_latex=not args.no_latex,
                llm_audit=args.llm_audit,
                model=args.model,
                strict_naming=not args.no_strict_naming,
                expected_verdict=args.expected_verdict if not args.all else None,
            )
            reports.append(rep)
            print(format_verification_summary(rep))
            print()

        if len(reports) > 1:
            n_pass = sum(1 for r in reports if r["passed"])
            n_prov = sum(1 for r in reports if r["verdict"] == "Proven")
            n_disp = sum(1 for r in reports if r["verdict"] == "Disproved")
            print(
                f"=== BATCH SUMMARY: {n_pass}/{len(reports)} PASSED "
                f"(Proven={n_prov}, Disproved={n_disp}) ==="
            )

        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            payload: Any = reports if args.all else reports[0]
            args.json_out.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")

        return 0 if all(r["passed"] for r in reports) else 1

    if args.command == "solve":
        if not args.conjecture_id and not args.conjecture_file:
            parser.error("solve requires --conjecture-id or --conjecture-file")
        if not args.github_id:
            parser.error("solve requires --github-id <your_github_username> (or set TLMC_GITHUB_ID)")
        res = solve_tlmc_conjecture(
            conjecture_id=args.conjecture_id,
            conjecture_file=args.conjecture_file,
            github_id=args.github_id,
            forced_verdict=args.verdict,
            out_root=args.out_root,
            model=args.model,
            reasoning_effort=args.reasoning_effort,
            temperature=args.temperature,
            max_skeleton_iters=args.max_skeleton_iters,
            max_item_iters=args.max_item_iters,
            reset_after=args.reset_after,
            max_polish_iters=args.max_polish_iters,
            max_explore_rounds=args.max_explore_rounds,
            explore_timeout=args.explore_timeout,
            resume=args.resume,
            allow_claimed=args.allow_claimed,
            check_remote_claim=args.check_remote,
            skip_skeleton_audit=args.skip_skeleton_audit,
            skip_final_llm_audit=args.skip_final_llm_audit,
        )
        return 0 if res.get("passed") else 1

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
