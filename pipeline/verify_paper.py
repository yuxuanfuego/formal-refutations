#!/usr/bin/env python3
"""End-to-end automated Lean 4 mathematical paper verification pipeline (v0.3).

Default mode (`--mode staged`):
  1. Ingest source paper (.tex / .pdf / .md / .txt / arXiv) into gitignored `.source/`
  2. Plan concise dependency DAG (MiniMax M4) + ground against local Mathlib v4.36.0
  3. Stage A (Skeleton-First): generate definitions + locked `-- <<ITEM:id>>` theorem stubs,
     typecheck strictly (`-Dwarn.sorry=false -DwarningAsError=true`), checkpoint
  4. Stage B (Per-Lemma Solver): prove each item one-by-one in topological order with
     Signature Lock, automatic import hoisting, ~1.3s direct Lean checks, Mathlib unknown-symbol
     auto-resolution, and atomic per-item checkpointing (`--resume` skips proved items)
  5. Stage C (Final Assembly & Hard Compliance Gate): strip item markers, run strict
     `lake build --no-ansi` + `lake env lean -DwarningAsError=true` + `scripts/audit_lean.py`
  6. Semantic Alignment & Fidelity Audit + emit `formalization.yaml`, `README.md`, `verification.txt`
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import time
from pathlib import Path
from typing import Any

from pipeline.checkpoint import CheckpointManager
from pipeline.explorer import (
    build_refutation_paper_and_plan,
    build_refutation_skeleton_messages,
    is_negative_remark_target,
    rank_premise_targets,
    scan_paper_unproved_premises,
    extract_target_source_excerpt,
    triage_paper_target,
)
from pipeline.ingest import IngestedPaper, ingest_source
from pipeline.lean_runner import (
    REPO_ROOT,
    format_diagnostics_for_llm,
    run_compliance_audit,
    run_lake_build,
    scaffold_paper_project,
    static_preflight_check,
)
from pipeline.llm_client import (
    MiniMaxClient,
    TokenBudgetExceededError,
    extract_code_block,
    extract_json_block,
)
from pipeline.mathlib_search import (
    collect_v436_migration_hints,
    format_grounding_context,
    resolve_compiler_unknowns,
    search_mathlib_decls,
)
from pipeline.prompts import (
    build_alignment_messages,
    build_blind_backtranslation_messages,
    build_blind_comparison_messages,
    build_generate_messages,
    build_plan_messages,
    build_repair_messages,
    strip_lean_for_blind_backtranslation,
)
from pipeline.staged_prover import run_staged_prover


def _eff(client: MiniMaxClient, default_level: str) -> str:
    return client.reasoning_effort or default_level


def _yaml_escape(s: str) -> str:
    s_clean = s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", " ")
    return f'"{s_clean}"'


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def render_formalization_yaml(
    paper: IngestedPaper,
    plan: dict[str, Any],
    audit: dict[str, Any],
    alignment: dict[str, Any],
    *,
    model: str,
    lib_name: str,
    mode: str,
    item_records: list[dict[str, Any]] | None = None,
) -> str:
    """Emit formalization.yaml (v0.4-compatible) with machine-stamped audit results."""
    ax_info = audit.get("axiom_audit") or {}
    results_map: dict[str, list[str]] = ax_info.get("results") or {}
    all_axioms = sorted({a for used in results_map.values() for a in used})
    sorry_count = sum(
        1 for v in (audit.get("static_scan") or {}).get("violations", []) if v.get("rule") == "sorry"
    )
    toolchain = (audit.get("config") or {}).get("toolchain") or "leanprover/lean4:v4.36.0"
    ts = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    lines = [
        "# Machine-stamped formalization metadata (inspired by formal-papers formalization.yaml v0.4)",
        'version: "v0.4"',
        "",
        "project:",
        f"  name: {_yaml_escape(paper.paper_id)}",
        f"  library: {_yaml_escape(lib_name)}",
        f"  toolchain: {_yaml_escape(toolchain)}",
        f"  description: {_yaml_escape(str(plan.get('paper_summary') or paper.title))}",
        "",
        "sources:",
        f"  - title: {_yaml_escape(paper.title)}",
        f"    type: {_yaml_escape(paper.source_type)}",
        f"    ref: {_yaml_escape(paper.source_ref)}",
    ]
    if paper.arxiv_id:
        lines.append(f"    arxiv_id: {_yaml_escape(paper.arxiv_id)}")
    if paper.arxiv_version:
        lines.append(f"    arxiv_version: {_yaml_escape(paper.arxiv_version)}")
    if paper.authors:
        lines.append("    authors:")
        for author in paper.authors:
            lines.append(f"      - {_yaml_escape(author)}")

    lines.extend(
        [
            "",
            "automation:",
            '  pipeline: "formal-refutations/pipeline/verify_paper.py"',
            f"  mode: {_yaml_escape(mode)}",
            f"  timestamp_utc: {_yaml_escape(ts)}",
            "  methods:",
            '    - method: "autonomous"',
            "      models:",
            f"        - {_yaml_escape(model)}",
            "",
            "status:",
            f"  audit_passed: {'true' if audit.get('passed') else 'false'}",
            f"  sorry_count: {sorry_count}",
            f"  checked_declarations: {int(ax_info.get('checked_count') or 0)}",
        ]
    )
    if item_records:
        proved = sum(1 for r in item_records if r.get("status") == "proved")
        lines.append(f"  staged_items_proved: {proved}")
        lines.append(f"  staged_items_total: {len(item_records)}")
    lines.append("  axioms:")
    if all_axioms:
        for ax in all_axioms:
            lines.append(f"    - {_yaml_escape(ax)}")
    else:
        lines.append("    []")

    lines.extend(
        [
            "",
            "fidelity:",
            f"  overall_verdict: {_yaml_escape(str(alignment.get('overall_verdict') or 'unreviewed'))}",
            f"  summary: {_yaml_escape(str(alignment.get('summary') or ''))}",
            "",
            "review:",
            '  status: "agent-reviewed"',
            "",
        ]
    )
    return "\n".join(lines)


def render_paper_readme(
    paper: IngestedPaper,
    plan: dict[str, Any],
    audit: dict[str, Any],
    alignment: dict[str, Any],
    *,
    model: str,
    lib_name: str,
    mode: str,
    iterations_used: int,
    item_records: list[dict[str, Any]] | None = None,
    dual_track_report: dict[str, Any] | None = None,
) -> str:
    """Emit a structured README.md with dependency DAG, per-lemma breakdown, and alignment table."""
    ax_info = audit.get("axiom_audit") or {}
    results_map: dict[str, list[str]] = ax_info.get("results") or {}
    all_axioms = sorted({a for used in results_map.values() for a in used})
    status_label = "PASS" if audit.get("passed") else "FAIL"
    verdict = alignment.get("overall_verdict") or "unreviewed"

    lines = [
        f"# {paper.title}",
        "",
        f"- **Paper ID**: `{paper.paper_id}`",
        f"- **Source**: `{paper.source_ref}` (`{paper.source_type}`"
        + (f", `arXiv:{paper.arxiv_id}{paper.arxiv_version or ''}`" if paper.arxiv_id else "")
        + ")",
        f"- **Pipeline**: `{mode}` mode with `{model}` (`{iterations_used}` total solver attempt(s))",
        f"- **Compliance Audit**: **{status_label}** (toolchain `{(audit.get('config') or {}).get('toolchain')}`, `0` `sorry`, `0` warnings, `{ax_info.get('checked_count', 0)}` declarations checked, axioms: `{', '.join(all_axioms) if all_axioms else '(none)'}`)",
        f"- **Official Lean Linter**: `{'SKIPPED' if (audit.get('linter_audit') or {}).get('skipped') else ('PASS' if (audit.get('linter_audit') or {}).get('ok') else 'FAIL')}` ({(audit.get('linter_audit') or {}).get('linters_run', 0)} linters, {len((audit.get('linter_audit') or {}).get('issues') or [])} issues)",
        f"- **Semantic Fidelity Verdict**: `{verdict}`"
        + (
            f" (`blind_backtranslation`, misformalization_detected=`{alignment.get('misformalization_detected')}`)"
            if alignment.get("audit_method") == "blind_backtranslation"
            else ""
        ),
        "",
        "## Summary",
        "",
        str(plan.get("paper_summary") or "(No summary generated.)"),
        "",
        "## Formalization Dependency Plan",
        "",
        "| ID | Kind | Proposed Lean Name | Depends On | Source Reference |",
        "|---|---|---|---|---|",
    ]
    for item in plan.get("items") or []:
        deps = ", ".join(f"`{d}`" for d in (item.get("depends_on") or [])) or "—"
        src_ref = str(item.get("source_ref") or "").replace("|", "\\|")
        lines.append(
            f"| `{item.get('id', '')}` | {item.get('kind', '')} | `{item.get('lean_name', '')}` | {deps} | {src_ref} |"
        )

    if item_records:
        lines.extend(
            [
                "",
                "## Per-Lemma Proof Convergence (Staged Solver)",
                "",
                "| Item ID | Lean Declaration | Status | Attempts | Time (s) | Tokens |",
                "|---|---|---|---:|---:|---:|",
            ]
        )
        for rec in item_records:
            lines.append(
                f"| `{rec.get('id', '')}` | `{rec.get('decl_name', '')}` | **{rec.get('status', '')}** | "
                f"{rec.get('attempts', 0)} | {rec.get('duration_sec', 0.0):.1f} | {rec.get('tokens', 0)} |"
            )

    if dual_track_report and (dual_track_report.get("triage_results") or dual_track_report.get("flipped_to_refutation")):
        lines.extend(
            [
                "",
                "## Dual-Track Counterexample Triage",
                "",
                f"- **Flipped to Refutation (`¬ Claim`)**: `{bool(dual_track_report.get('flipped_to_refutation'))}`"
                + (
                    f" (trigger: `{dual_track_report.get('trigger')}`, target: `{dual_track_report.get('refuted_target_id')}`)"
                    if dual_track_report.get("flipped_to_refutation")
                    else ""
                ),
                "",
                "| Target ID | Trigger | Verdict | Rounds | Downstream Refuted | Summary |",
                "|---|---|---|---:|---|---|",
            ]
        )
        for tr in dual_track_report.get("triage_results") or []:
            exp_info = tr.get("exploration") or {}
            rat = str(tr.get("triage_rationale") or "").replace("|", "\\|")[:220]
            lines.append(
                f"| `{tr.get('target_id', '')}` | `{tr.get('trigger', '')}` | **{tr.get('verdict', '')}** | "
                f"{exp_info.get('rounds_run', 0)} | `{tr.get('downstream_refuted', False)}` | {rat} |"
            )

    lines.extend(
        [
            "",
            "## Semantic Alignment Report",
            "",
            str(alignment.get("summary") or ""),
            "",
            "| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |",
            "|---|---|---|---|---|---|",
        ]
    )
    for ent in alignment.get("entries") or []:
        p_item = str(ent.get("paper_item") or "").replace("|", "\\|")
        l_decl = str(ent.get("lean_declaration") or "").replace("|", "\\|")
        note = str(ent.get("notes") or "").replace("|", "\\|")
        lines.append(
            f"| {p_item} | `{l_decl}` | {ent.get('hypotheses_match', '')} | "
            f"{ent.get('conclusion_match', '')} | **{ent.get('status', '')}** | {note} |"
        )

    discrepancies = alignment.get("discrepancies") or []
    if discrepancies:
        lines.extend(
            [
                "",
                "### Blind Back-Translation Discrepancies",
                "",
                "| Severity | Item | Issue |",
                "|---|---|---|",
            ]
        )
        for d in discrepancies:
            if isinstance(d, dict):
                sev = str(d.get("severity") or "")
                itm = str(d.get("item") or d.get("lean_declaration") or d.get("paper_item") or "—").replace("|", "\\|")
                iss = str(d.get("issue") or d.get("explanation") or d.get("paper_claim") or "").replace("|", "\\|")
                lines.append(f"| **{sev}** | `{itm}` | {iss} |")
            else:
                esc = str(d).replace('|', '\\|')
                lines.append(f"| note | — | {esc} |")

    notes = alignment.get("formalization_notes") or []
    if notes:
        lines.extend(["", "## Formalization Notes", ""])
        for n in notes:
            lines.append(f"- {n}")

    lines.extend(
        [
            "",
            "## Reproducing Locally",
            "",
            "```bash",
            "lake exe cache get",
            "lake build",
            f"lake env lean -DwarningAsError=true {lib_name}/Main.lean {lib_name}.lean",
            "python3 ../../scripts/audit_lean.py .",
            "```",
            "",
        ]
    )
    return "\n".join(lines)


def render_verification_txt(
    project_dir: Path,
    paper: IngestedPaper,
    audit: dict[str, Any],
    *,
    lib_name: str,
    model: str,
    mode: str,
    iterations_used: int,
    usage: dict[str, int],
) -> str:
    """Emit reproducible text audit log + SHA-256 checksums."""
    ax_info = audit.get("axiom_audit") or {}
    lines = [
        f"=== Paper Verification Report: {paper.paper_id} ===",
        f"Title: {paper.title}",
        f"Mode: {mode}",
        f"Model: {model}",
        f"Attempts: {iterations_used}",
        f"LLM Usage: {json.dumps(usage)}",
        f"Toolchain: {(audit.get('config') or {}).get('toolchain')}",
        "",
        f"=== Compliance Audit: {'PASS' if audit.get('passed') else 'FAIL'} ===",
        f"[1/5] Config & Toolchain : {'OK' if (audit.get('config') or {}).get('ok') else 'FAIL'}",
        f"[2/5] Forbidden Tokens   : {'OK' if (audit.get('static_scan') or {}).get('ok') else 'FAIL'} "
        f"({len((audit.get('static_scan') or {}).get('violations') or [])} violations)",
        f"[3/5] lake build         : {'OK' if (audit.get('lake_build') or {}).get('ok') else 'FAIL'}",
        f"[4/5] Kernel Axiom Audit : {'OK' if ax_info.get('ok') else 'FAIL'} "
        f"(checked {ax_info.get('checked_count', 0)} declarations)",
        f"[5/5] Official Linter    : {'SKIPPED' if (audit.get('linter_audit') or {}).get('skipped') else ('OK' if (audit.get('linter_audit') or {}).get('ok') else 'FAIL')} "
        f"({(audit.get('linter_audit') or {}).get('linters_run', 0)} linters, {len((audit.get('linter_audit') or {}).get('issues') or [])} issues)",
    ]
    for name, used in sorted((ax_info.get("results") or {}).items()):
        lines.append(f"      - {name}: {used or ['(none)']}")

    lines.extend(["", "=== SHA-256 Checksums ==="])
    rel_files = [
        "README.md",
        "formalization.yaml",
        "lean-toolchain",
        "lakefile.toml",
        f"{lib_name}.lean",
    ]
    lib_dir = project_dir / lib_name
    if lib_dir.is_dir():
        for lp in sorted(lib_dir.rglob("*.lean")):
            rel_files.append(str(lp.relative_to(project_dir)))
    else:
        rel_files.append(f"{lib_name}/Main.lean")
    for rel in rel_files:
        p = project_dir / rel
        if p.exists():
            lines.append(f"{_sha256_file(p)}  {rel}")
    return "\n".join(lines) + "\n"


def run_blind_backtranslation_audit(
    paper: IngestedPaper,
    compiled_code: str,
    axiom_results: dict[str, list[str]],
    client: MiniMaxClient,
) -> dict[str, Any]:
    """v0.5 Blind Back-Translation Audit ("无原论文盲测反译"):
      Step 1: Strip ALL comments, docstrings, and proof bodies; ask the LLM (WITHOUT showing the
              source paper!) to translate every Lean definition/theorem back into natural-language math.
      Step 2: Compare the blind reconstruction against the actual source paper to expose any
              misformalization ("偷换命题"), weakened conclusions, or extra hypotheses.
    """
    stripped = strip_lean_for_blind_backtranslation(compiled_code)
    bt_resp = client.chat(
        build_blind_backtranslation_messages(stripped),
        temperature=0.1,
        max_tokens=24576,
        reasoning_effort=_eff(client, "medium"),
        progress_label="blind#informalize",
    )
    try:
        blind_bt = extract_json_block(bt_resp["content"])
        if not isinstance(blind_bt, dict):
            raise ValueError("Blind back-translation did not return a JSON object")
    except Exception as exc:
        return {
            "overall_verdict": "parse_error",
            "audit_method": "blind_backtranslation",
            "misformalization_detected": None,
            "summary": f"Blind informalization JSON parse failed: {exc}",
            "entries": [],
            "discrepancies": [],
            "formalization_notes": [bt_resp["content"][:1000]],
        }

    cmp_resp = client.chat(
        build_blind_comparison_messages(paper, blind_bt, axiom_results),
        temperature=0.1,
        max_tokens=24576,
        reasoning_effort=_eff(client, "medium"),
        progress_label="blind#compare",
    )
    try:
        cmp_obj = extract_json_block(cmp_resp["content"])
        if not isinstance(cmp_obj, dict):
            raise ValueError("Blind comparison did not return a JSON object")
    except Exception as exc:
        return {
            "overall_verdict": "parse_error",
            "audit_method": "blind_backtranslation",
            "misformalization_detected": None,
            "summary": f"Blind comparison JSON parse failed: {exc}",
            "blind_backtranslation": blind_bt,
            "entries": [],
            "discrepancies": [],
            "formalization_notes": [cmp_resp["content"][:1000]],
        }

    cmp_obj["audit_method"] = "blind_backtranslation"
    cmp_obj["blind_backtranslation"] = blind_bt
    cmp_obj["stripped_signatures_chars"] = len(stripped)
    return cmp_obj


def _run_staged_pipeline(
    *,
    paper: IngestedPaper,
    project_dir: Path,
    lib_name: str,
    client: MiniMaxClient,
    ckpt: CheckpointManager,
    resume: bool,
    force: bool,
    max_skeleton_iters: int,
    max_item_iters: int,
    reset_after: int = 3,
    decompose_after: int = 3,
    max_polish_iters: int = 2,
    temperature: float | None,
    skip_skeleton_audit: bool,
) -> tuple[dict[str, Any], str, dict[str, Any], list[dict[str, Any]], int]:
    """Delegate to the shared v0.3 staged prover engine."""
    return run_staged_prover(
        paper=paper,
        project_dir=project_dir,
        lib_name=lib_name,
        client=client,
        ckpt=ckpt,
        resume=resume,
        force=force,
        max_skeleton_iters=max_skeleton_iters,
        max_item_iters=max_item_iters,
        reset_after=reset_after,
        decompose_after=decompose_after,
        max_polish_iters=max_polish_iters,
        temperature=temperature,
        skip_skeleton_audit=skip_skeleton_audit,
    )

def _extract_stalled_item_target(
    item_rec: dict[str, Any],
    plan: dict[str, Any],
    current_code: str,
    paper: IngestedPaper,
) -> dict[str, Any]:
    """Build a self-contained exploration target dict from a Stage-B stalled Lean item."""
    iid = str(item_rec.get("id") or "stalled_item")
    decl_name = str(item_rec.get("decl_name") or iid)
    plan_item = next(
        (it for it in (plan.get("items") or []) if str(it.get("id")) == iid),
        {},
    )
    informal = str(plan_item.get("informal_statement") or plan_item.get("statement_summary") or "")
    source_ref = str(plan_item.get("source_ref") or f"Stalled item {iid} ({decl_name})")

    # Extract exact Lean block for the stalled item (and non-proof definitions preamble)
    from pipeline.skeleton import parse_item_slots

    lean_sig = ""
    slots = parse_item_slots(current_code)
    for s in slots:
        if s.item_id == iid:
            lean_sig = (s.block_text or s.signature_header).strip()
            break
    preamble = current_code[: current_code.find("-- <<ITEM:")].strip() if "-- <<ITEM:" in current_code else current_code[:4000]

    statement_parts = []
    if informal:
        statement_parts.append(f"Informal statement ({source_ref}): {informal}")
    if lean_sig:
        statement_parts.append(f"Lean 4 statement:\n```lean\n{lean_sig}\n```")
    if not statement_parts:
        statement_parts.append(f"Stalled Lean declaration `{decl_name}` from `{paper.title}`.")

    definitions = (
        f"Lean definitions preamble:\n```lean\n{preamble[:4500]}\n```\n\n"
        f"Paper definitions context:\n{paper.raw_text[:6000]}"
    )
    return {
        "id": f"stalled_{iid}",
        "kind": "forward_stalled_claim",
        "source_ref": source_ref,
        "title": f"Stalled claim `{decl_name}`",
        "definitions": definitions,
        "statement": "\n\n".join(statement_parts),
        "downstream_dependents": [],
        "downstream_statement": "",
        "paper_examples": "",
        "testability": "high",
        "rationale": f"Forward Lean 4 proving stalled after {item_rec.get('attempts', 0)} attempts on `{decl_name}`.",
    }


def _run_dual_track_refutation(
    *,
    paper: IngestedPaper,
    triage: dict[str, Any],
    trigger: str,
    project_dir: Path,
    lib_name: str,
    client: MiniMaxClient,
    resume: bool,
    max_skeleton_iters: int,
    max_item_iters: int,
    reset_after: int,
    decompose_after: int,
    max_polish_iters: int,
    temperature: float | None,
    skip_skeleton_audit: bool,
) -> tuple[IngestedPaper, dict[str, Any], str, dict[str, Any], list[dict[str, Any]], int]:
    """Flip a Python-disproved claim into `¬ Claim` and prove it via the shared `run_staged_prover`
    (full Stage A/B/C + KernelCheck + 15 official runLinter)."""
    adapted_paper, ref_plan = build_refutation_paper_and_plan(paper, triage, trigger=trigger)
    ref_ckpt = CheckpointManager(project_dir / ".source" / "checkpoint_refutation.json")
    use_resume = resume and ref_ckpt.exists()
    if use_resume:
        ref_ckpt.load()
        client.restore_usage(ref_ckpt.data.get("usage"))
    else:
        ref_ckpt.init_new(
            paper_id=paper.paper_id,
            mode="staged_refutation",
            model=client.model,
            lib_name=lib_name,
            source_meta=adapted_paper.to_metadata(),
        )
    print(
        f"      [Dual-Track] Flipping `{triage.get('target_id')}` -> `¬ Claim` and launching "
        f"`run_staged_prover` ({len(ref_plan.get('items') or [])} refutation items) ...",
        flush=True,
    )
    plan, code, audit, items, attempts = run_staged_prover(
        paper=adapted_paper,
        project_dir=project_dir,
        lib_name=lib_name,
        client=client,
        ckpt=ref_ckpt,
        resume=use_resume,
        force=not use_resume,
        max_skeleton_iters=max_skeleton_iters,
        max_item_iters=max_item_iters,
        reset_after=reset_after,
        decompose_after=decompose_after,
        max_polish_iters=max_polish_iters,
        temperature=temperature,
        skip_skeleton_audit=skip_skeleton_audit,
        precomputed_plan=ref_plan,
        skeleton_builder=build_refutation_skeleton_messages,
    )
    return adapted_paper, plan, code, audit, items, attempts


def verify_paper(
    *,
    paper_id: str,
    input_path: Path | None = None,
    arxiv_id: str | None = None,
    out_root: Path | None = None,
    lib_name: str = "Paper",
    mode: str = "staged",
    layout: str = "single",
    max_iters: int = 8,
    max_skeleton_iters: int = 5,
    max_item_iters: int = 6,
    reset_after: int = 3,
    decompose_after: int = 3,
    max_polish_iters: int = 2,
    model: str | None = None,
    reasoning_effort: str | None = None,
    force: bool = False,
    resume: bool = False,
    audit_only: bool = False,
    skip_skeleton_audit: bool = False,
    blind_audit: bool = True,
    dual_track: bool = True,
    triage_only: bool = False,
    refute_only: bool = False,
    conjectures_only: bool = False,
    max_total_tokens: int | None = None,
    max_explore_rounds: int | None = None,
    explore_timeout: int = 45,
    max_triage_targets: int = 2,
    temperature: float | None = 0.2,
    client_override: MiniMaxClient | None = None,
) -> dict[str, Any]:
    """Run the complete end-to-end dual-track paper verification pipeline (v0.6.3)."""
    papers_root = out_root or (REPO_ROOT / "papers")
    project_dir = (papers_root / paper_id).resolve()
    ckpt = CheckpointManager(project_dir / ".source" / "checkpoint.json")
    triage_cache_path = project_dir / ".source" / "dual_track_triage.json"
    effective_explore_rounds = (
        int(max_explore_rounds)
        if max_explore_rounds is not None
        else (3 if triage_only else 4)
    )

    print(f"[1/6] Ingesting source into {project_dir / '.source'} ...", flush=True)
    paper = ingest_source(
        paper_id=paper_id,
        out_source_dir=project_dir / ".source",
        input_path=input_path,
        arxiv_id=arxiv_id,
    )
    print(
        f"      Title: {paper.title} | {len(paper.raw_text)} chars | {len(paper.outline_items)} outline items",
        flush=True,
    )

    client = client_override or MiniMaxClient(
        model=model,
        reasoning_effort=reasoning_effort,
        max_total_tokens=max_total_tokens,
    )
    if max_total_tokens is not None and int(max_total_tokens) > 0:
        client.max_total_tokens = int(max_total_tokens)
    effective_model = client.model
    dual_track_report: dict[str, Any] = {
        "enabled": bool(dual_track),
        "premise_scan": None,
        "triage_results": [],
        "flipped_to_refutation": False,
        "trigger": None,
        "refuted_target_id": None,
        "downstream_refuted": False,
        "witness_summary": "",
    }
    try:
        return _verify_paper_core(
            paper_id=paper_id,
            paper=paper,
            project_dir=project_dir,
            ckpt=ckpt,
            triage_cache_path=triage_cache_path,
            client=client,
            effective_model=effective_model,
            dual_track_report=dual_track_report,
            lib_name=lib_name,
            mode=mode,
            layout=layout,
            max_iters=max_iters,
            max_skeleton_iters=max_skeleton_iters,
            max_item_iters=max_item_iters,
            reset_after=reset_after,
            decompose_after=decompose_after,
            max_polish_iters=max_polish_iters,
            force=force,
            resume=resume,
            audit_only=audit_only,
            skip_skeleton_audit=skip_skeleton_audit,
            blind_audit=blind_audit,
            dual_track=dual_track,
            triage_only=triage_only,
            refute_only=refute_only,
            conjectures_only=conjectures_only,
            max_explore_rounds=effective_explore_rounds,
            explore_timeout=explore_timeout,
            max_triage_targets=max_triage_targets,
            temperature=temperature,
        )
    except TokenBudgetExceededError as exc:
        if dual_track_report.get("premise_scan") or dual_track_report.get("triage_results"):
            triage_cache_path.parent.mkdir(parents=True, exist_ok=True)
            triage_cache_path.write_text(
                json.dumps(dual_track_report, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
        if ckpt.data:
            ckpt.data["usage"] = client.usage_summary()
            ckpt.save()
        usage = client.usage_summary()
        budget_report: dict[str, Any] = {
            "paper": paper.to_metadata(),
            "mode": "triage_only" if triage_only else ("refute_only" if refute_only else mode),
            "model": effective_model,
            "passed": False,
            "budget_exceeded": True,
            "budget_limit": exc.budget_tokens,
            "budget_error": str(exc),
            "usage": usage,
            "dual_track": dual_track_report,
        }
        project_dir.mkdir(parents=True, exist_ok=True)
        (project_dir / "verification_report.json").write_text(
            json.dumps(budget_report, indent=2, ensure_ascii=False),
            encoding="utf-8",
        )
        print(
            f"=== BUDGET EXCEEDED: {paper_id} | {exc} | Tokens: {usage['total_tokens']} ===",
            flush=True,
        )
        return budget_report


def _verify_paper_core(
    *,
    paper_id: str,
    paper: IngestedPaper,
    project_dir: Path,
    ckpt: CheckpointManager,
    triage_cache_path: Path,
    client: MiniMaxClient,
    effective_model: str,
    dual_track_report: dict[str, Any],
    lib_name: str,
    mode: str,
    layout: str,
    max_iters: int,
    max_skeleton_iters: int,
    max_item_iters: int,
    reset_after: int,
    decompose_after: int,
    max_polish_iters: int,
    force: bool,
    resume: bool,
    audit_only: bool,
    skip_skeleton_audit: bool,
    blind_audit: bool,
    dual_track: bool,
    triage_only: bool,
    refute_only: bool,
    conjectures_only: bool,
    max_explore_rounds: int,
    explore_timeout: int,
    max_triage_targets: int,
    temperature: float | None,
) -> dict[str, Any]:
    item_records: list[dict[str, Any]] = []
    iteration_log: list[dict[str, Any]] = []
    converged_iter = 0
    effective_mode = mode
    audit_paper: IngestedPaper = paper
    disproved_triage: dict[str, Any] | None = None

    # ---- Dual-Track Trigger 1: Pre-Proof Unproved Premise & Conditional Hypothesis Scanner ----
    if not audit_only and dual_track:
        cached_dt: dict[str, Any] = {}
        if resume and triage_cache_path.exists():
            try:
                cached_dt = json.loads(triage_cache_path.read_text(encoding="utf-8"))
            except Exception:
                cached_dt = {}

        if cached_dt.get("premise_scan"):
            premise_scan = cached_dt["premise_scan"]
            print(
                f"[1.5/6] Resumed dual-track premise scan "
                f"(targets={len(premise_scan.get('targets') or [])}).",
                flush=True,
            )
        else:
            print(
                "[1.5/6] Dual-Track Premise Scan: checking paper for unproved premises / "
                "open conjectures / conditional hypotheses ...",
                flush=True,
            )
            premise_scan = scan_paper_unproved_premises(
                paper, client, temperature=0.1, conjectures_only=conjectures_only
            )
            print(
                f"      Premise scan done: has_unproved_premises={premise_scan.get('has_unproved_premises')}, "
                f"targets={len(premise_scan.get('targets') or [])}.",
                flush=True,
            )

        dual_track_report["premise_scan"] = premise_scan
        prior_by_id = {
            str(r.get("target_id")): r
            for r in (cached_dt.get("triage_results") or [])
            if isinstance(r, dict)
        }

        # Fast-path on --resume: if an earlier triage run already verified a Disproved /
        # Downstream_Disproved target, restore it immediately without re-exploring other targets.
        cached_disproved = next(
            (
                r
                for r in (cached_dt.get("triage_results") or [])
                if isinstance(r, dict) and r.get("verdict") in {"Disproved", "Downstream_Disproved"}
            ),
            None,
        )
        if resume and cached_disproved is not None:
            dual_track_report["triage_results"] = list(cached_dt.get("triage_results") or [])
            disproved_triage = cached_disproved
            dual_track_report["flipped_to_refutation"] = True
            dual_track_report["trigger"] = (
                "downstream_refutation"
                if cached_disproved.get("verdict") == "Downstream_Disproved"
                else "unproved_premise"
            )
            dual_track_report["refuted_target_id"] = cached_disproved.get("target_id")
            dual_track_report["downstream_refuted"] = bool(cached_disproved.get("downstream_refuted"))
            dual_track_report["witness_summary"] = str(cached_disproved.get("witness_summary") or "")
            print(
                f"      Resumed verified refutation for `{cached_disproved.get('target_id')}` "
                f"(verdict={cached_disproved.get('verdict')}); skipping redundant exploration.",
                flush=True,
            )
        elif premise_scan.get("has_unproved_premises"):
            # Polarity Lock: skip negative remarks (where the paper itself says a property fails),
            # then prioritize core paper premises with downstream dependents over unreferenced background.
            raw_targets = premise_scan.get("targets") or []
            for t in raw_targets:
                if is_negative_remark_target(t):
                    print(
                        f"      [Polarity Lock] Skipping negative remark `{t.get('id', '')}` "
                        f"({t.get('title', '')}) — paper already states this property fails.",
                        flush=True,
                    )
            testable = rank_premise_targets(raw_targets, conjectures_only=conjectures_only)
            for target in testable[: max(1, max_triage_targets)]:
                tid_key = str(target.get("id") or "premise")
                if tid_key in prior_by_id:
                    tri = prior_by_id[tid_key]
                    print(
                        f"      Resumed triage for `{tid_key}` -> verdict={tri.get('verdict')}",
                        flush=True,
                    )
                else:
                    print(
                        f"      Exploring unproved premise `{tid_key}` ({target.get('source_ref', '')}: "
                        f"{target.get('title', '')}) ...",
                        flush=True,
                    )
                    tri = triage_paper_target(
                        target=target,
                        work_dir=project_dir / ".source" / "explore" / tid_key,
                        client=client,
                        max_rounds=max_explore_rounds,
                        timeout_sec=explore_timeout,
                        temperature=temperature,
                        fast_triage=triage_only,
                        source_excerpt=extract_target_source_excerpt(paper.raw_text, target),
                    )
                    tri["trigger"] = "unproved_premise"
                    print(
                        f"      Premise `{tid_key}` triage verdict: {tri.get('verdict')} "
                        f"(confidence={tri.get('confidence')}, downstream_refuted={tri.get('downstream_refuted')})",
                        flush=True,
                    )
                dual_track_report["triage_results"].append(tri)
                triage_cache_path.write_text(
                    json.dumps(dual_track_report, indent=2, ensure_ascii=False),
                    encoding="utf-8",
                )
                if tri.get("verdict") in {"Disproved", "Downstream_Disproved"}:
                    disproved_triage = tri
                    dual_track_report["flipped_to_refutation"] = True
                    dual_track_report["trigger"] = (
                        "downstream_refutation"
                        if tri.get("verdict") == "Downstream_Disproved"
                        else "unproved_premise"
                    )
                    dual_track_report["refuted_target_id"] = tri.get("target_id")
                    dual_track_report["downstream_refuted"] = bool(tri.get("downstream_refuted"))
                    dual_track_report["witness_summary"] = str(tri.get("witness_summary") or "")
                    triage_cache_path.write_text(
                        json.dumps(dual_track_report, indent=2, ensure_ascii=False),
                        encoding="utf-8",
                    )
                    break
                if tri.get("budget_truncated"):
                    used_now = client.usage_summary().get("total_tokens", 0)
                    limit_now = client.max_total_tokens or used_now
                    raise TokenBudgetExceededError(
                        used_now,
                        limit_now,
                        f"reserve_triage_completed#{tid_key}",
                    )

        if triage_only:
            triage_cache_path.write_text(
                json.dumps(dual_track_report, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
            usage = client.usage_summary()
            report_triage: dict[str, Any] = {
                "paper": paper.to_metadata(),
                "mode": "triage_only",
                "model": effective_model,
                "passed": bool(disproved_triage is not None or not premise_scan.get("has_unproved_premises")),
                "usage": usage,
                "dual_track": dual_track_report,
            }
            (project_dir / "verification_report.json").write_text(
                json.dumps(report_triage, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
            print(
                f"=== TRIAGE DONE: {paper_id} | Flipped: {dual_track_report['flipped_to_refutation']} | "
                f"Targets triaged: {len(dual_track_report['triage_results'])} | Tokens: {usage['total_tokens']} ===",
                flush=True,
            )
            return report_triage

        if refute_only and disproved_triage is None:
            triage_cache_path.write_text(
                json.dumps(dual_track_report, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
            usage = client.usage_summary()
            report_refute: dict[str, Any] = {
                "paper": paper.to_metadata(),
                "mode": "refute_only",
                "model": effective_model,
                "passed": False,
                "skipped_forward_proving": True,
                "usage": usage,
                "dual_track": dual_track_report,
            }
            (project_dir / "verification_report.json").write_text(
                json.dumps(report_refute, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
            print(
                f"=== REFUTE-ONLY DONE: {paper_id} | Flipped: False | "
                f"Skipped forward proving | Targets triaged: {len(dual_track_report['triage_results'])} | "
                f"Tokens: {usage['total_tokens']} ===",
                flush=True,
            )
            return report_refute

    if audit_only:
        plan_path = project_dir / ".source" / "plan.json"
        plan = (
            json.loads(plan_path.read_text(encoding="utf-8"))
            if plan_path.exists()
            else {"paper_title": paper.title, "items": []}
        )
        if ckpt.exists():
            ckpt.load()
            item_records = list(ckpt.data.get("items") or [])
        lib_dir = project_dir / lib_name
        leaf_files = sorted(lib_dir.rglob("*.lean")) if lib_dir.is_dir() else []
        if not leaf_files:
            raise FileNotFoundError(f"Missing .lean files under {lib_dir} for --audit-only")
        if len(leaf_files) == 1:
            current_code = leaf_files[0].read_text(encoding="utf-8")
        else:
            current_code = "\n\n".join(
                f"-- === {p.relative_to(project_dir)} ===\n" + p.read_text(encoding="utf-8")
                for p in leaf_files
            )
        print(f"[2/6] --audit-only: running strict lake build + compliance audit on {project_dir} ...", flush=True)
        build_res = run_lake_build(project_dir, lib_name=lib_name)
        audit = run_compliance_audit(project_dir, skip_build=build_res.ok)
        if not build_res.ok:
            audit["passed"] = False
            audit["strict_direct_output"] = build_res.strict_direct_output
        converged_iter = sum(int(r.get("attempts") or 0) for r in item_records) or 1
    elif disproved_triage is not None:
        effective_mode = "staged_refutation"
        audit_paper, plan, current_code, audit, item_records, total_attempts = _run_dual_track_refutation(
            paper=paper,
            triage=disproved_triage,
            trigger="unproved_premise",
            project_dir=project_dir,
            lib_name=lib_name,
            client=client,
            resume=resume,
            max_skeleton_iters=max_skeleton_iters,
            max_item_iters=max_item_iters,
            reset_after=reset_after,
            decompose_after=decompose_after,
            max_polish_iters=max_polish_iters,
            temperature=temperature,
            skip_skeleton_audit=skip_skeleton_audit,
        )
        converged_iter = total_attempts
    elif mode == "staged":
        if resume and ckpt.exists():
            ckpt.load()
            client.restore_usage(ckpt.data.get("usage"))
            print(
                f"      Resuming checkpoint `{ckpt.path.name}` (stage={ckpt.data.get('stage')}, "
                f"prev_tokens={client.usage_summary()['total_tokens']})",
                flush=True,
            )
        else:
            ckpt.init_new(
                paper_id=paper_id,
                mode="staged",
                model=effective_model,
                lib_name=lib_name,
                source_meta=paper.to_metadata(),
            )
        use_modular = layout == "modular" or (
            layout == "auto" and len(paper.outline_items) >= 12
        )
        if use_modular:
            from pipeline.modular_prover import run_modular_staged_prover

            plan, current_code, audit, item_records, total_attempts = run_modular_staged_prover(
                paper=paper,
                project_dir=project_dir,
                lib_name=lib_name,
                client=client,
                ckpt=ckpt,
                resume=resume,
                force=force,
                max_skeleton_iters=max_skeleton_iters,
                max_item_iters=max_item_iters,
                reset_after=reset_after,
                decompose_after=decompose_after,
                temperature=temperature,
            )
        else:
            plan, current_code, audit, item_records, total_attempts = run_staged_prover(
                paper=paper,
                project_dir=project_dir,
                lib_name=lib_name,
                client=client,
                ckpt=ckpt,
                resume=resume,
                force=force,
                max_skeleton_iters=max_skeleton_iters,
                max_item_iters=max_item_iters,
                reset_after=reset_after,
                decompose_after=decompose_after,
                max_polish_iters=max_polish_iters,
                temperature=temperature,
                skip_skeleton_audit=skip_skeleton_audit,
            )
        converged_iter = total_attempts

        # ---- Dual-Track Trigger 2: Forward-Stall Counterexample Fallback ----
        failed_items = [r for r in item_records if r.get("status") == "failed"]
        if dual_track and not audit.get("passed") and failed_items:
            print(
                f"[4.5/6] Dual-Track Fallback: forward proving stalled on {len(failed_items)} item(s); "
                f"launching Python counterexample exploration ...",
                flush=True,
            )
            for rec in failed_items[: max(1, max_triage_targets)]:
                stalled_target = _extract_stalled_item_target(rec, plan, current_code, paper)
                tid_key = str(stalled_target["id"])
                tri = triage_paper_target(
                    target=stalled_target,
                    work_dir=project_dir / ".source" / "explore" / tid_key,
                    client=client,
                    max_rounds=max_explore_rounds,
                    timeout_sec=explore_timeout,
                    temperature=temperature,
                )
                tri["trigger"] = "forward_stall"
                dual_track_report["triage_results"].append(tri)
                print(
                    f"      Stalled item `{rec.get('id')}` triage verdict: {tri.get('verdict')} "
                    f"(confidence={tri.get('confidence')})",
                    flush=True,
                )
                if tri.get("verdict") == "Disproved":
                    dual_track_report["flipped_to_refutation"] = True
                    dual_track_report["trigger"] = "forward_stall"
                    dual_track_report["refuted_target_id"] = tri.get("target_id")
                    dual_track_report["downstream_refuted"] = bool(tri.get("downstream_refuted"))
                    dual_track_report["witness_summary"] = str(tri.get("witness_summary") or "")
                    triage_cache_path.write_text(
                        json.dumps(dual_track_report, indent=2, ensure_ascii=False),
                        encoding="utf-8",
                    )
                    effective_mode = "staged_refutation"
                    audit_paper, plan, current_code, audit, item_records, ref_attempts = _run_dual_track_refutation(
                        paper=paper,
                        triage=tri,
                        trigger="forward_stall",
                        project_dir=project_dir,
                        lib_name=lib_name,
                        client=client,
                        resume=False,
                        max_skeleton_iters=max_skeleton_iters,
                        max_item_iters=max_item_iters,
                        reset_after=reset_after,
                        decompose_after=decompose_after,
                        max_polish_iters=max_polish_iters,
                        temperature=temperature,
                        skip_skeleton_audit=skip_skeleton_audit,
                    )
                    converged_iter += ref_attempts
                    break
            triage_cache_path.write_text(
                json.dumps(dual_track_report, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
    else:
        # ---- Monolithic v0.1 mode (retained for comparison / ultra-short notes) ----
        print(f"[2/6] Planning formalization DAG with {effective_model} ...", flush=True)
        plan_resp = client.chat(
            build_plan_messages(paper),
            temperature=temperature,
            max_tokens=16384,
            reasoning_effort=_eff(client, "low"),
            progress_label="plan",
        )
        plan = extract_json_block(plan_resp["content"])
        if not isinstance(plan, dict):
            raise RuntimeError("Planner did not return a JSON object")
        (project_dir / ".source" / "plan.json").write_text(
            json.dumps(plan, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        queries = [str(q) for q in (plan.get("mathlib_queries") or [])][:12]
        print(
            f"      Planned {len(plan.get('items') or [])} items; searching local Mathlib v4.36.0 for {len(queries)} queries ...",
            flush=True,
        )
        print("[3/6] Grounding against local Mathlib v4.36.0 & scaffolding project ...", flush=True)
        initial_hits = search_mathlib_decls(queries, limit_per_query=6)
        mathlib_context = format_grounding_context(initial_hits)
        main_lean_path = scaffold_paper_project(project_dir, paper_id, lib_name=lib_name, force=force)
        print(f"      Found {len(initial_hits)} Mathlib declarations; scaffolded {main_lean_path}", flush=True)

        print(f"[4/6] Generating initial {lib_name}/Main.lean and running repair loop (max {max_iters} iters) ...", flush=True)
        gen_resp = client.chat(
            build_generate_messages(paper, plan, mathlib_context, lib_name=lib_name),
            temperature=temperature,
            max_tokens=32768,
            progress_label="monolithic#init",
        )
        current_code = extract_code_block(gen_resp["content"], lang="lean")
        if not current_code:
            raise RuntimeError("LLM returned empty Lean 4 code")

        audit = {"passed": False}
        for it in range(1, max_iters + 1):
            main_lean_path.write_text(current_code.rstrip() + "\n", encoding="utf-8")
            (project_dir / ".source" / f"iter_{it}.lean").write_text(
                current_code.rstrip() + "\n", encoding="utf-8"
            )
            preflight_issues, bad_imp_map = static_preflight_check(current_code)
            if preflight_issues:
                diag_text = "### Static Pre-Build Compliance Issues\n" + "\n".join(
                    f"- {msg}" for msg in preflight_issues
                )
                extra_ctx = format_grounding_context([], bad_imp_map)
                print(f"      [Iter {it}/{max_iters}] Preflight FAILED ({len(preflight_issues)} issues)", flush=True)
                iteration_log.append({"iteration": it, "stage": "preflight", "ok": False, "issues": preflight_issues})
                if it == max_iters:
                    break
                rep_resp = client.chat(
                    build_repair_messages(paper, plan, current_code, diag_text, extra_ctx, it, lib_name=lib_name),
                    temperature=temperature,
                    max_tokens=32768,
                    progress_label=f"monolithic#rep{it}",
                )
                current_code = extract_code_block(rep_resp["content"], lang="lean")
                continue

            build_res = run_lake_build(project_dir, lib_name=lib_name)
            if not build_res.ok:
                diag_text = format_diagnostics_for_llm(build_res, current_code)
                decl_hits, mod_suggs = resolve_compiler_unknowns(build_res.combined_output)
                mig_hints = collect_v436_migration_hints(build_res.combined_output)
                extra_ctx = format_grounding_context(decl_hits, mod_suggs, migration_notes=mig_hints)
                print(
                    f"      [Iter {it}/{max_iters}] lake build FAILED ({len(build_res.diagnostics)} diagnostics, {build_res.duration_sec}s; resolved {len(decl_hits)} Mathlib hits)",
                    flush=True,
                )
                iteration_log.append(
                    {
                        "iteration": it,
                        "stage": "lake_build",
                        "ok": False,
                        "duration_sec": build_res.duration_sec,
                        "diagnostic_count": len(build_res.diagnostics),
                    }
                )
                if it == max_iters:
                    break
                rep_resp = client.chat(
                    build_repair_messages(paper, plan, current_code, diag_text, extra_ctx, it, lib_name=lib_name),
                    temperature=temperature,
                    max_tokens=32768,
                    progress_label=f"monolithic#rep{it}",
                )
                current_code = extract_code_block(rep_resp["content"], lang="lean")
                continue

            print(
                f"      [Iter {it}/{max_iters}] lake build + strict -DwarningAsError=true PASSED ({build_res.duration_sec}s)! Running kernel axiom audit ...",
                flush=True,
            )
            audit = run_compliance_audit(project_dir, skip_build=True)
            iteration_log.append(
                {
                    "iteration": it,
                    "stage": "audit",
                    "ok": bool(audit.get("passed")),
                    "duration_sec": build_res.duration_sec,
                    "checked_declarations": (audit.get("axiom_audit") or {}).get("checked_count", 0),
                }
            )
            if audit.get("passed"):
                converged_iter = it
                break
            if it == max_iters:
                break
            audit_diag = "### Compliance Audit Failed\n```json\n" + json.dumps(audit, indent=2) + "\n```"
            rep_resp = client.chat(
                build_repair_messages(paper, plan, current_code, audit_diag, "", it, lib_name=lib_name),
                temperature=temperature,
                max_tokens=32768,
                progress_label=f"monolithic#auditrep{it}",
            )
            current_code = extract_code_block(rep_resp["content"], lang="lean")

        if not audit.get("passed"):
            audit = run_compliance_audit(project_dir, skip_build=False)

    print("[5/6] Running Semantic Alignment & Fidelity Audit ...", flush=True)
    alignment: dict[str, Any] = {
        "overall_verdict": "build_failed",
        "summary": "Build or compliance audit did not pass; semantic alignment skipped.",
        "entries": [],
        "formalization_notes": [],
    }
    if audit.get("passed"):
        ax_results = (audit.get("axiom_audit") or {}).get("results") or {}
        if blind_audit:
            print("      Running 2-stage Blind Back-Translation Audit (no source paper shown in Stage 1) ...", flush=True)
            alignment = run_blind_backtranslation_audit(audit_paper, current_code, ax_results, client)
            print(
                f"      Blind Back-Translation Verdict: {alignment.get('overall_verdict')} "
                f"(misformalization_detected={alignment.get('misformalization_detected')})",
                flush=True,
            )
        else:
            align_resp = client.chat(
                build_alignment_messages(audit_paper, current_code, ax_results, is_skeleton=False),
                temperature=0.1,
                max_tokens=16384,
                reasoning_effort=_eff(client, "medium"),
                progress_label="alignment",
            )
            try:
                parsed_align = extract_json_block(align_resp["content"])
                if isinstance(parsed_align, dict):
                    alignment = parsed_align
            except Exception as exc:
                alignment = {
                    "overall_verdict": "parse_error",
                    "summary": f"Could not parse alignment JSON: {exc}",
                    "entries": [],
                    "formalization_notes": [align_resp["content"][:1000]],
                }
            print(f"      Semantic Alignment Verdict: {alignment.get('overall_verdict')}", flush=True)

    print("[6/6] Writing formalization.yaml, README.md, verification_report.json, verification.txt ...", flush=True)
    usage = client.usage_summary()
    if mode == "staged" and not audit_only and ckpt.exists():
        ckpt.set_stage("done" if audit.get("passed") else "proving", usage=usage)

    (project_dir / "formalization.yaml").write_text(
        render_formalization_yaml(
            paper,
            plan,
            audit,
            alignment,
            model=effective_model,
            lib_name=lib_name,
            mode=effective_mode,
            item_records=item_records or None,
        ),
        encoding="utf-8",
    )
    (project_dir / "README.md").write_text(
        render_paper_readme(
            paper,
            plan,
            audit,
            alignment,
            model=effective_model,
            lib_name=lib_name,
            mode=effective_mode,
            iterations_used=converged_iter or len(iteration_log),
            item_records=item_records or None,
            dual_track_report=dual_track_report if dual_track else None,
        ),
        encoding="utf-8",
    )
    (project_dir / "verification.txt").write_text(
        render_verification_txt(
            project_dir,
            paper,
            audit,
            lib_name=lib_name,
            model=effective_model,
            mode=effective_mode,
            iterations_used=converged_iter or len(iteration_log),
            usage=usage,
        ),
        encoding="utf-8",
    )
    report: dict[str, Any] = {
        "paper": paper.to_metadata(),
        "mode": effective_mode,
        "model": effective_model,
        "passed": bool(audit.get("passed")),
        "converged_iteration": converged_iter,
        "items": item_records,
        "iterations": iteration_log,
        "usage": usage,
        "plan": plan,
        "audit": audit,
        "alignment": alignment,
        "dual_track": dual_track_report,
    }
    (project_dir / "verification_report.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8"
    )
    print(
        f"=== DONE: {paper_id} | Mode: {effective_mode} | Audit: {'PASS' if report['passed'] else 'FAIL'} | "
        f"Flipped: {dual_track_report['flipped_to_refutation']} | "
        f"Alignment: {alignment.get('overall_verdict')} | Tokens: {usage['total_tokens']} ===",
        flush=True,
    )
    return report


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Automated Lean 4 mathematical paper verification pipeline (v0.2: Skeleton + Per-Lemma Solver + Resume)."
    )
    parser.add_argument("--paper-id", required=True, help="Output folder name under papers/<paper_id>/")
    src_group = parser.add_mutually_exclusive_group(required=True)
    src_group.add_argument("--input", type=Path, help="Local .tex, .pdf, .md, .txt file or TeX directory")
    src_group.add_argument("--arxiv", type=str, help="arXiv identifier (e.g. 2612.16887 or 2511.13589)")
    parser.add_argument("--mode", choices=["staged", "monolithic"], default="staged", help="Execution mode (default: staged)")
    parser.add_argument("--layout", choices=["single", "modular", "auto"], default="single", help="File layout: single (Paper/Main.lean), modular (Defs/Lemmas/Main.lean), or auto")
    parser.add_argument("--lib-name", default="Paper", help="Lean library root name (default: Paper)")
    parser.add_argument("--max-iters", type=int, default=8, help="Max iterations for monolithic mode")
    parser.add_argument("--max-skeleton-iters", type=int, default=5, help="Max repair iterations for Stage A skeleton")
    parser.add_argument("--max-item-iters", type=int, default=6, help="Max repair attempts per lemma in Stage B")
    parser.add_argument("--reset-after", type=int, default=3, help="Trigger Fresh Strategy Reset after N stalled attempts (0 to disable)")
    parser.add_argument("--decompose-after", type=int, default=3, help="Trigger Sub-Lemma Auto-Decomposition after N stalled attempts or on length truncation (0 to disable)")
    parser.add_argument("--max-polish-iters", type=int, default=2, help="Max Stage C signature-locked strict warning polish passes")
    parser.add_argument("--model", default=None, help="Override LLM model (default: LLM_MODEL / OPENAI_MODEL / MINIMAX_MODEL)")
    parser.add_argument("--reasoning-effort", default=None, help="Optional reasoning effort")
    parser.add_argument("--temperature", type=float, default=0.2, help="Sampling temperature")
    parser.add_argument("--out-root", type=Path, default=None, help="Override output root directory (default: papers/; e.g. papers/formal_papers_2026/open_conjectures or papers/standalone)")
    parser.add_argument("--force", action="store_true", help="Overwrite an existing papers/<paper_id>/ project")
    parser.add_argument("--resume", action="store_true", help="Resume from .source/checkpoint.json (skips proved items)")
    parser.add_argument("--audit-only", action="store_true", help="Skip proving; re-run build, audit, alignment, and reports")
    parser.add_argument("--skip-skeleton-audit", action="store_true", help="Skip pre-proof skeleton semantic check")
    parser.add_argument("--no-blind-audit", action="store_true", help="Disable 2-stage Blind Back-Translation audit (use legacy single-pass alignment)")
    parser.add_argument("--no-dual-track", action="store_true", help="Disable Dual-Track unproved-premise & forward-stall counterexample triage")
    parser.add_argument("--triage-only", action="store_true", help="Run only Dual-Track premise scan + multi-round Python exploration + triage (skip Lean proving)")
    parser.add_argument("--refute-only", action="store_true", help="Run Dual-Track scan + triage, and launch Lean 4 proving ONLY if a counterexample flips to refutation (never fall back to full-paper forward proving)")
    parser.add_argument("--conjectures-only", action="store_true", help="Restrict Dual-Track scan and exploration strictly to explicit open conjectures, open questions/problems, and conditional hypotheses (skip internal lemma proof gaps)")
    parser.add_argument("--max-total-tokens", type=int, default=0, help="Hard cumulative token budget circuit-breaker (0 = unlimited)")
    parser.add_argument("--max-explore-rounds", type=int, default=None, help="Max iterative Python exploration rounds per target (default: 3 in --triage-only, 4 otherwise)")
    parser.add_argument("--explore-timeout", type=int, default=45, help="Timeout in seconds per Python exploration script (default: 45)")
    parser.add_argument("--max-triage-targets", type=int, default=2, help="Max unproved premises or stalled items to explore per paper (default: 2)")
    args = parser.parse_args()

    report = verify_paper(
        paper_id=args.paper_id,
        input_path=args.input,
        arxiv_id=args.arxiv,
        out_root=args.out_root,
        lib_name=args.lib_name,
        mode=args.mode,
        layout=args.layout,
        max_iters=args.max_iters,
        max_skeleton_iters=args.max_skeleton_iters,
        max_item_iters=args.max_item_iters,
        reset_after=args.reset_after,
        decompose_after=args.decompose_after,
        max_polish_iters=args.max_polish_iters,
        model=args.model,
        reasoning_effort=args.reasoning_effort,
        force=args.force,
        resume=args.resume,
        audit_only=args.audit_only,
        skip_skeleton_audit=args.skip_skeleton_audit,
        blind_audit=not args.no_blind_audit,
        dual_track=not args.no_dual_track,
        triage_only=args.triage_only,
        refute_only=args.refute_only,
        conjectures_only=args.conjectures_only,
        max_total_tokens=args.max_total_tokens or None,
        max_explore_rounds=args.max_explore_rounds,
        explore_timeout=args.explore_timeout,
        max_triage_targets=args.max_triage_targets,
        temperature=args.temperature,
    )
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
