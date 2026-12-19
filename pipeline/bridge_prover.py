"""Post-hoc Automated BridgeCheck Prover (`python -m pipeline bridge`, v0.7.0).

Strictly post-hoc: runs ONLY AFTER blind discovery and main proving (`Paper/*.lean`) have
already succeeded. Given a verified local paper project and one or more upstream reference
Lean 4 files (e.g. `google-deepmind/formal-papers-2026` + `PaperLib` snippets), this module
drives MiniMax-M4 (or any configured OpenAI-compatible LLM) through an iterative Lean 4
compiler-feedback + dynamic Mathlib v4.36.0 retrieval + official 15-linter polish loop to
author and verify `Paper/BridgeCheck.lean` with ZERO hand-written Lean proof code.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import time
from pathlib import Path
from typing import Any

from pipeline.lean_runner import (
    REPO_ROOT,
    check_def_camel_case_naming,
    format_diagnostics_for_llm,
    run_compliance_audit,
    run_lake_build,
    run_lake_build_target,
    run_lean_check_file,
    static_preflight_check,
)
from pipeline.llm_client import MiniMaxClient, extract_code_block
from pipeline.mathlib_search import (
    collect_v436_migration_hints,
    format_grounding_context,
    infer_missing_safe_imports,
    resolve_compiler_unknowns,
)
from pipeline.prompts import LEAN4_V436_SYSTEM_RULES, _truncate_text


# ---------------- Upstream Declaration Extraction & Umbrella Helper ----------------


def extract_lean_declaration_context(
    source_files: list[Path],
    target_decls: list[str] | None = None,
    *,
    max_total_chars: int = 18000,
) -> str:
    """Extract verbatim upstream Lean 4 declaration context from one or more reference files.

    If `target_decls` is provided, extracts the enclosing declaration blocks and surrounding
    definitions around every matching declaration name (plus file headers/opens). Otherwise
    includes the files verbatim (truncated safely to `max_total_chars`).
    """
    if not source_files:
        return ""
    decls = [d.strip() for d in (target_decls or []) if d.strip()]
    sections: list[str] = []
    remaining = max_total_chars

    decl_hdr = re.compile(
        r"^(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s*)*"
        r"(?:def|abbrev|structure|class|inductive|theorem|lemma)\s+([A-Za-z0-9_.']+)",
        re.MULTILINE,
    )

    for path in source_files:
        if remaining <= 200:
            break
        if not path.is_file():
            raise FileNotFoundError(f"Upstream reference Lean file not found: {path}")
        raw = path.read_text(encoding="utf-8", errors="replace")
        label = path.name

        if not decls:
            body = _truncate_text(raw, max(800, remaining - 80))
            chunk = f"### Upstream Reference: `{label}`\n```lean\n{body}\n```"
            sections.append(chunk)
            remaining -= len(chunk)
            continue

        # Parse top-level declaration spans
        matches = list(decl_hdr.finditer(raw))
        selected_blocks: list[tuple[int, int, str]] = []
        for idx, m in enumerate(matches):
            name = m.group(1)
            short_name = name.rsplit(".", 1)[-1]
            if any(td == name or td == short_name or name.endswith("." + td) for td in decls):
                # Include preceding docstring if present
                start = m.start()
                pre = raw[max(0, start - 500) : start]
                doc_idx = pre.rfind("/--")
                if doc_idx != -1 and "-/" in pre[doc_idx:]:
                    start = max(0, start - 500) + doc_idx
                end = matches[idx + 1].start() if idx + 1 < len(matches) else len(raw)
                blk = raw[start:end].strip()
                selected_blocks.append((start, end, blk))

        if selected_blocks:
            joined = "\n\n".join(b for _, _, b in selected_blocks)
            body = _truncate_text(joined, max(800, remaining - 80))
            chunk = f"### Upstream Reference: `{label}` (matched declarations)\n```lean\n{body}\n```"
            sections.append(chunk)
            remaining -= len(chunk)
        else:
            # Fallback: include compact excerpt around first keyword mention if any
            found_pos = -1
            for td in decls:
                pos = raw.find(td)
                if pos != -1:
                    found_pos = pos
                    break
            if found_pos != -1:
                win = raw[max(0, found_pos - 400) : min(len(raw), found_pos + 2400)].strip()
                body = _truncate_text(win, max(800, remaining - 80))
                chunk = f"### Upstream Reference: `{label}` (context excerpt)\n```lean\n{body}\n```"
                sections.append(chunk)
                remaining -= len(chunk)

    return "\n\n".join(sections)


def ensure_umbrella_import(umbrella_path: Path, module_name: str) -> bool:
    """Ensure `Paper.lean` imports `module_name` (idempotent; respects Lean 4.36 `module` header).

    Returns True iff the file was modified.
    """
    import_line = f"public import {module_name}"
    plain_import = f"import {module_name}"
    if not umbrella_path.exists():
        umbrella_path.write_text(f"module\n\n{import_line}\n", encoding="utf-8")
        return True

    txt = umbrella_path.read_text(encoding="utf-8")
    lines = txt.splitlines()
    for line in lines:
        s = line.strip()
        if s == import_line or s == plain_import:
            return False

    uses_module = any(l.strip() == "module" for l in lines[:5])
    new_line = import_line if uses_module else plain_import
    out_text = txt.rstrip() + "\n" + new_line + "\n"
    umbrella_path.write_text(out_text, encoding="utf-8")
    return True


def _collect_local_paper_modules(
    project_dir: Path,
    lib_name: str,
    exclude_rel: str,
) -> list[tuple[str, str, str]]:
    """Return `(module_name, rel_path, source_text)` for all existing local proved modules."""
    mod_dir = project_dir / lib_name
    if not mod_dir.is_dir():
        return []
    results: list[tuple[str, str, str]] = []
    for p in sorted(mod_dir.rglob("*.lean")):
        rel = str(p.relative_to(project_dir))
        if rel == exclude_rel:
            continue
        stem = p.relative_to(project_dir).with_suffix("")
        mod_name = ".".join(stem.parts)
        results.append((mod_name, rel, p.read_text(encoding="utf-8", errors="replace")))
    return results


def _inject_missing_imports(code: str, missing_imports: list[str]) -> str:
    """Insert safe non-public Mathlib imports after the last existing import line."""
    if not missing_imports:
        return code
    lines = code.splitlines()
    existing = {l.strip() for l in lines}
    to_add = [
        f"import {m}"
        for m in missing_imports
        if f"import {m}" not in existing and f"public import {m}" not in existing
    ]
    if not to_add:
        return code
    last_imp = -1
    for i, l in enumerate(lines):
        s = l.strip()
        if s.startswith("import ") or s.startswith("public import "):
            last_imp = i
    if last_imp == -1:
        insert_at = 1 if lines and lines[0].strip() == "module" else 0
    else:
        insert_at = last_imp + 1
    new_lines = lines[:insert_at] + to_add + lines[insert_at:]
    return "\n".join(new_lines) + "\n"


# ---------------- Prompts ----------------


def build_bridge_init_messages(
    *,
    local_modules: list[tuple[str, str, str]],
    upstream_context: str,
    target_decls: list[str],
    out_module: str,
    extra_instructions: str = "",
) -> list[dict[str, str]]:
    """Build initial prompt asking MiniMax-M4 to write a complete pure-Mathlib `BridgeCheck.lean`."""
    local_blocks = "\n\n".join(
        f"### Local Proved Module `{mod}` (`{rel}`)\n```lean\n{_truncate_text(src, 20000)}\n```"
        for mod, rel, src in local_modules
    )
    local_imports = "\n".join(f"public import {mod}" for mod, _, _ in local_modules)
    targets_bullet = (
        "\n".join(f"- `{td}`" for td in target_decls)
        if target_decls
        else "- Mirror all main target definitions and statements from the upstream reference."
    )
    extra_block = f"\n### Additional Bridge Requirements\n{extra_instructions.strip()}\n" if extra_instructions.strip() else ""

    user_prompt = f"""Write a complete, zero-`sorry`, zero-warning Lean 4 v4.36.0 pure-Mathlib bridge module `{out_module}`.

### Mission
1. Import our already-proved local module(s) verbatim:
```lean
module

{local_imports}
```
(Add only genuine Mathlib v4.36.0 imports — NEVER import `PaperLib` or `TauCeti`, which are external libraries not installed in this pure-Mathlib project!)
2. Inside `namespace GoogleVerbatim` (within `@[expose] public section`), mirror the upstream reference definitions and target predicate(s) **verbatim in pure Mathlib v4.36.0** (same mathematical types, quantifiers, and logical formulas — do NOT weaken or alter any hypothesis or conclusion!).
3. Prove exact compiler-checked **bridge equivalence theorems** (`rfl`, `Iff.rfl`, or canonical equivalence theorems) connecting our local definitions/theorems to `GoogleVerbatim` definitions.
4. Transfer our already-proved local main theorem(s) / refutation(s) directly to the verbatim `GoogleVerbatim` target predicate(s):
{targets_bullet}
5. Include concrete non-vacuity / instantiation theorems if helpful (e.g. `Fin 3`, `Fin 4`, etc.), and make sure EVERY public `def`/`abbrev`/`theorem`/`lemma` has a `/-- ... -/` docstring and follows Lean 4.36 naming conventions (`camelCase` or `UpperCamelCase` for `def`/`abbrev`, `snake_case` for `theorem`/`lemma`, ZERO unused arguments/variables, ZERO `sorry`, ZERO `native_decide`, ZERO `bv_decide`, ZERO `set_option`, ZERO `opaque`/`partial`).
{extra_block}
### Already-Proved Local Modules
{local_blocks}

### Verbatim Upstream Reference Definitions (`formal-papers-2026` / `PaperLib`)
{upstream_context}

Return ONLY a single complete ` ```lean ... ``` ` code block for `{out_module}` (no extra prose outside the fence)."""

    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_bridge_repair_messages(
    *,
    current_code: str,
    diagnostics_text: str,
    mathlib_hints: str,
    upstream_context: str,
    out_module: str,
    is_linter_pass: bool = False,
) -> list[dict[str, str]]:
    """Build repair prompt feeding exact Lean 4 compiler or official linter diagnostics back to LLM."""
    hints_block = f"\n### Live Local Mathlib v4.36.0 Symbol & Migration Hints\n{mathlib_hints}\n" if mathlib_hints.strip() else ""
    phase_note = (
        "The module compiled, but the official Lean/Batteries 15-linter audit (`runLinter`) reported issues below. Fix EVERY linter issue (docstrings, unused arguments/variables, `def` camelCase naming, `simpNF`, etc.) while keeping ALL bridge theorems and verbatim `GoogleVerbatim` definitions intact."
        if is_linter_pass
        else "Fix ALL Lean 4 v4.36.0 compilation / preflight errors below while keeping ALL verbatim `GoogleVerbatim` definitions and target bridge theorems intact (do NOT drop or weaken any theorem, and NEVER add `sorry`, `native_decide`, `bv_decide`, or `set_option`)."
    )
    user_prompt = f"""{phase_note}

### Diagnostics for `{out_module}`
```text
{_truncate_text(diagnostics_text, 6000)}
```
{hints_block}
### Current `{out_module}`
```lean
{current_code}
```

### Verbatim Upstream Reference Reminder
{_truncate_text(upstream_context, 6000)}

Return ONLY the complete repaired ` ```lean ... ``` ` code block for `{out_module}`."""

    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Main Automated Bridge Prover ----------------


def run_bridge_prover(
    *,
    project_dir: Path,
    google_files: list[Path],
    target_decls: list[str] | None = None,
    lib_name: str = "Paper",
    out_module: str = "Paper.BridgeCheck",
    extra_instructions: str = "",
    max_iters: int = 8,
    max_lint_iters: int = 2,
    model: str | None = None,
    temperature: float = 0.2,
    reasoning_effort: str | None = None,
    max_total_tokens: int = 0,
    skip_audit: bool = False,
    resume: bool = False,
    client_override: Any | None = None,
) -> dict[str, Any]:
    """Autonomously generate, compile, repair, and 5-layer audit `Paper/BridgeCheck.lean` using MiniMax-M4."""
    project_dir = project_dir.resolve()
    rel_file = str(Path(*out_module.split(".")).with_suffix(".lean"))
    out_path = project_dir / rel_file
    umbrella_path = project_dir / f"{lib_name}.lean"

    # Enforce strict post-hoc discipline: local main module(s) must already exist
    local_modules = _collect_local_paper_modules(project_dir, lib_name, exclude_rel=rel_file)
    if not local_modules:
        raise RuntimeError(
            f"Refusing to run post-hoc bridge prover: no existing proved modules found under {project_dir / lib_name}"
        )

    upstream_context = extract_lean_declaration_context(google_files, target_decls=target_decls)
    if not upstream_context.strip():
        raise RuntimeError("Upstream reference context is empty; provide at least one valid --google-file.")

    client = client_override or MiniMaxClient(
        model=model,
        reasoning_effort=reasoning_effort,
        max_total_tokens=(max_total_tokens if max_total_tokens > 0 else None),
    )

    # Pre-build existing local modules so `lake env lean Paper/BridgeCheck.lean` is fast (~1-2s)
    if client_override is None:
        for mod_name, _, _ in local_modules:
            print(f"[Bridge 0/3] Ensuring local dependency `{mod_name}` is built ...", flush=True)
            b_dep = run_lake_build_target(project_dir, mod_name)
            if not b_dep.ok:
                raise RuntimeError(
                    f"Existing local dependency `{mod_name}` failed to build before bridge generation:\n"
                    f"{format_diagnostics_for_llm(b_dep, '')}"
                )

    t0 = time.monotonic()
    eff = reasoning_effort or "medium"
    init_eff = reasoning_effort or "low"
    if resume and out_path.is_file() and out_path.read_text(encoding="utf-8", errors="replace").strip():
        current_code = out_path.read_text(encoding="utf-8", errors="replace").strip() + "\n"
        print(
            f"[Bridge 1/3] Resuming existing `{out_module}` ({len(current_code)} chars) with {client.model} ...",
            flush=True,
        )
    else:
        print(
            f"[Bridge 1/3] Generating `{out_module}` with {client.model} "
            f"(local modules={[m for m, _, _ in local_modules]}, targets={target_decls or ['all']}) ...",
            flush=True,
        )
        init_msgs = build_bridge_init_messages(
            local_modules=local_modules,
            upstream_context=upstream_context,
            target_decls=list(target_decls or []),
            out_module=out_module,
            extra_instructions=extra_instructions,
        )
        resp = client.chat(
            init_msgs,
            temperature=temperature,
            max_tokens=32768,
            reasoning_effort=init_eff,
            progress_label="bridge#init",
        )
        current_code = extract_code_block(resp["content"], lang="lean").strip() + "\n"

    best_code = current_code
    best_diag_count = 10**9
    compiled_ok = False
    last_diag_text = ""
    attempts_used = 0

    for attempt in range(1, max(1, max_iters) + 1):
        attempts_used = attempt
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(current_code, encoding="utf-8")

        # 1. Static source policy + camelCase naming preflight
        pf_issues, _ = static_preflight_check(current_code, allow_sorry=False)
        cc_issues = check_def_camel_case_naming(current_code)
        all_pf = pf_issues + cc_issues
        if all_pf:
            last_diag_text = "Static preflight / naming violations:\n" + "\n".join(f"- {x}" for x in all_pf)
            print(
                f"      [Bridge {attempt}/{max_iters}] Preflight FAILED ({len(all_pf)} issue(s))",
                flush=True,
            )
            if attempt >= max_iters:
                break
            rep_msgs = build_bridge_repair_messages(
                current_code=current_code,
                diagnostics_text=last_diag_text,
                mathlib_hints="",
                upstream_context=upstream_context,
                out_module=out_module,
            )
            rep_resp = client.chat(
                rep_msgs,
                temperature=temperature,
                max_tokens=24576,
                reasoning_effort=eff,
                progress_label=f"bridge#rep{attempt}",
            )
            current_code = extract_code_block(rep_resp["content"], lang="lean").strip() + "\n"
            continue

        # 2. Fast strict direct Lean compile check
        chk = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
        if chk.ok:
            compiled_ok = True
            best_code = current_code
            best_diag_count = 0
            print(
                f"      [Bridge {attempt}/{max_iters}] Compiled cleanly in {chk.duration_sec:.2f}s!",
                flush=True,
            )
            break

        diag_count = len(chk.diagnostics) or 1
        diag_text = format_diagnostics_for_llm(chk, current_code)
        last_diag_text = diag_text

        # Auto-inject missing safe non-public Mathlib imports once if detected
        missing_imps = infer_missing_safe_imports(chk, current_code)
        if missing_imps:
            patched = _inject_missing_imports(current_code, missing_imps)
            if patched != current_code:
                out_path.write_text(patched, encoding="utf-8")
                chk2 = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
                if chk2.ok:
                    current_code = patched
                    best_code = patched
                    best_diag_count = 0
                    compiled_ok = True
                    print(
                        f"      [Bridge {attempt}/{max_iters}] Auto-imported {missing_imps} -> compiled cleanly!",
                        flush=True,
                    )
                    break
                if len(chk2.diagnostics) < diag_count:
                    current_code = patched
                    chk = chk2
                    diag_count = len(chk2.diagnostics) or 1
                    diag_text = format_diagnostics_for_llm(chk2, patched)
                    last_diag_text = diag_text

        # Best-candidate regression guard
        if diag_count <= best_diag_count:
            best_diag_count = diag_count
            best_code = current_code
            repair_base = current_code
        else:
            print(
                f"      [Bridge {attempt}/{max_iters}] Regression guard: reverting repair base to best {best_diag_count}-diag candidate.",
                flush=True,
            )
            repair_base = best_code

        # Dynamic Mathlib v4.36.0 hints
        mathlib_hints = ""
        try:
            decl_hits, mod_sugs = resolve_compiler_unknowns(chk.combined_output)
            mig = collect_v436_migration_hints(chk.combined_output)
            mathlib_hints = format_grounding_context(decl_hits, mod_sugs, migration_notes=mig)
        except Exception:
            pass

        print(
            f"      [Bridge {attempt}/{max_iters}] Lean check FAILED ({diag_count} diags, best={best_diag_count}, {chk.duration_sec:.2f}s)",
            flush=True,
        )
        if attempt >= max_iters:
            break

        rep_msgs = build_bridge_repair_messages(
            current_code=repair_base,
            diagnostics_text=diag_text,
            mathlib_hints=mathlib_hints,
            upstream_context=upstream_context,
            out_module=out_module,
        )
        rep_resp = client.chat(
            rep_msgs,
            temperature=temperature,
            max_tokens=24576,
            reasoning_effort=eff,
            progress_label=f"bridge#rep{attempt}",
        )
        current_code = extract_code_block(rep_resp["content"], lang="lean").strip() + "\n"

    if not compiled_ok:
        out_path.write_text(best_code, encoding="utf-8")
        return {
            "passed": False,
            "compiled": False,
            "module": out_module,
            "bridge_file": str(out_path),
            "attempts": attempts_used,
            "duration_sec": round(time.monotonic() - t0, 2),
            "usage": client.usage_summary(),
            "error": f"Failed to compile {out_module} after {attempts_used} attempts.",
            "last_diagnostics": last_diag_text,
        }

    # Register in umbrella Paper.lean and run full build + 5-layer audit (with linter polish loop)
    print(f"[Bridge 2/3] Registering `{out_module}` in `{umbrella_path.name}` and running strict build ...", flush=True)
    ensure_umbrella_import(umbrella_path, out_module)

    audit: dict[str, Any] = {"passed": True, "skipped": True}
    if not skip_audit:
        for lint_round in range(0, max(0, max_lint_iters) + 1):
            b_full = run_lake_build(project_dir, lib_name=lib_name)
            if not b_full.ok:
                return {
                    "passed": False,
                    "compiled": False,
                    "module": out_module,
                    "bridge_file": str(out_path),
                    "attempts": attempts_used,
                    "duration_sec": round(time.monotonic() - t0, 2),
                    "usage": client.usage_summary(),
                    "error": "Full lake build failed after registering BridgeCheck.",
                    "last_diagnostics": format_diagnostics_for_llm(b_full, current_code),
                }

            print(f"[Bridge 3/3] Running 5-layer compliance audit (round {lint_round + 1}) ...", flush=True)
            audit = run_compliance_audit(project_dir, skip_build=True, skip_linter=False)
            if audit.get("passed"):
                break

            linter_issues = ((audit.get("linter_audit") or {}).get("issues") or [])
            if lint_round >= max_lint_iters or not linter_issues:
                break

            lint_diag = "Official Lean/Batteries linter issues:\n" + "\n".join(
                json.dumps(iss, ensure_ascii=False) for iss in linter_issues[:25]
            )
            print(
                f"      [Bridge Lint Polish {lint_round + 1}/{max_lint_iters}] Fixing {len(linter_issues)} linter issue(s) ...",
                flush=True,
            )
            rep_msgs = build_bridge_repair_messages(
                current_code=current_code,
                diagnostics_text=lint_diag,
                mathlib_hints="",
                upstream_context=upstream_context,
                out_module=out_module,
                is_linter_pass=True,
            )
            rep_resp = client.chat(
                rep_msgs,
                temperature=temperature,
                max_tokens=24576,
                reasoning_effort=eff,
                progress_label=f"bridge#lint{lint_round + 1}",
            )
            candidate = extract_code_block(rep_resp["content"], lang="lean").strip() + "\n"
            pf_issues, _ = static_preflight_check(candidate, allow_sorry=False)
            if not pf_issues:
                out_path.write_text(candidate, encoding="utf-8")
                chk_l = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
                if chk_l.ok:
                    current_code = candidate
                    best_code = candidate
                else:
                    # Revert if polish broke compile
                    out_path.write_text(best_code, encoding="utf-8")

    passed = bool(compiled_ok and audit.get("passed", False))
    result = {
        "passed": passed,
        "compiled": compiled_ok,
        "module": out_module,
        "bridge_file": str(out_path),
        "attempts": attempts_used,
        "duration_sec": round(time.monotonic() - t0, 2),
        "usage": client.usage_summary(),
        "audit": audit,
    }
    print(
        f"=== BRIDGE DONE: {out_module} | Passed: {passed} | Attempts: {attempts_used} | "
        f"Tokens: {client.usage_summary().get('total_tokens', 0)} ===",
        flush=True,
    )
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Post-hoc automated BridgeCheck prover (`python -m pipeline bridge`, v0.7.0)."
    )
    parser.add_argument("--project", type=Path, required=True, help="Path to an already-proved Lean 4 paper project")
    parser.add_argument(
        "--google-file",
        type=Path,
        action="append",
        required=True,
        help="Upstream reference Lean 4 file (repeatable, e.g. ThickeningAndOutlook.lean + TropicalTorus.lean)",
    )
    parser.add_argument(
        "--target-decl",
        action="append",
        default=[],
        help="Target upstream declaration name(s) to mirror & bridge verbatim (repeatable)",
    )
    parser.add_argument("--lib-name", default="Paper", help="Lean library root name (default: Paper)")
    parser.add_argument("--out-module", default="Paper.BridgeCheck", help="Output bridge module (default: Paper.BridgeCheck)")
    parser.add_argument("--instructions", default="", help="Optional extra mathematical bridge instructions")
    parser.add_argument("--max-iters", type=int, default=8, help="Max compiler-guided repair attempts (default: 8)")
    parser.add_argument("--max-lint-iters", type=int, default=2, help="Max official-linter polish rounds (default: 2)")
    parser.add_argument("--model", default=None, help="Override LLM model")
    parser.add_argument("--temperature", type=float, default=0.2, help="Sampling temperature")
    parser.add_argument("--reasoning-effort", default=None, help="Optional reasoning effort")
    parser.add_argument("--max-total-tokens", type=int, default=0, help="Optional cumulative token budget cap")
    parser.add_argument("--skip-audit", action="store_true", help="Skip final 5-layer audit_lean.py gate")
    parser.add_argument("--resume", action="store_true", help="Resume compiler repair from existing BridgeCheck.lean")
    args = parser.parse_args(argv)

    res = run_bridge_prover(
        project_dir=args.project,
        google_files=args.google_file,
        target_decls=args.target_decl,
        lib_name=args.lib_name,
        out_module=args.out_module,
        extra_instructions=args.instructions,
        max_iters=args.max_iters,
        max_lint_iters=args.max_lint_iters,
        model=args.model,
        temperature=args.temperature,
        reasoning_effort=args.reasoning_effort,
        max_total_tokens=args.max_total_tokens,
        skip_audit=args.skip_audit,
        resume=args.resume,
    )
    out_rep = args.project.resolve() / ".source" / "bridge_report.json"
    out_rep.parent.mkdir(parents=True, exist_ok=True)
    out_rep.write_text(json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8")
    return 0 if res.get("passed") else 1


if __name__ == "__main__":
    raise SystemExit(main())
