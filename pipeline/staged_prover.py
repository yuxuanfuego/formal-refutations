"""Shared v0.3 Staged Lean 4 Proving Engine used by both paper verification and TLMC solving.

Stages:
  - Stage A: Skeleton-First generation + fast `-Dwarn.sorry=false -DwarningAsError=true` check
             + Pre-Proof Semantic Alignment Repair Gate (pluggable for papers or TLMC Proven/Disproved)
  - Stage B: Per-Lemma Solver with Signature Lock, hoisted import validation, Mathlib unknown-symbol
             grounding, Fresh Strategy Reset after `reset_after` stalled attempts, and atomic checkpointing
  - Stage C: Marker stripping, strict `lake build --no-ansi` + `-DwarningAsError=true`,
             Strict-Warning Auto-Polish (signature-locked), and `audit_lean.py` kernel axiom gate
"""

from __future__ import annotations

import inspect
import json
import re
import time
from pathlib import Path
from typing import Any, Callable

from pipeline.checkpoint import CheckpointManager
from pipeline.ingest import IngestedPaper
from pipeline.lean_runner import (
    format_diagnostics_for_llm,
    run_compliance_audit,
    run_lake_build,
    run_lean_check_file,
    scaffold_paper_project,
    static_preflight_check,
)
from pipeline.llm_client import MiniMaxClient, extract_code_block, extract_json_block
from pipeline.mathlib_search import (
    collect_v436_migration_hints,
    format_grounding_context,
    infer_missing_safe_imports,
    resolve_compiler_unknowns,
    search_mathlib_decls,
)
from pipeline.prompts import (
    build_alignment_messages,
    build_item_decompose_messages,
    build_item_prove_messages,
    build_item_repair_messages,
    build_item_restart_messages,
    build_plan_messages,
    build_skeleton_messages,
    build_skeleton_repair_messages,
    build_strict_polish_messages,
    build_sublemma_decompose_messages,
    build_sublemma_prove_messages,
    build_sublemma_repair_messages,
)
from pipeline.skeleton import (
    add_private_imports,
    ensure_item_markers,
    ensure_sub_markers,
    expand_sub_slot,
    parse_item_slots,
    parse_sub_slots,
    prepend_imports_to_snippet,
    splice_item_proof,
    splice_sub_proof,
    strip_item_markers,
    strip_sub_markers,
    verify_locked_signatures_in_file,
)


def _missing_import_diag_lines(chk: Any, line_shift: int = 0) -> set[int]:
    """Return normalized line numbers of missing-tactic / unknown-constant / unknown-identifier diagnostics."""
    lines: set[int] = set()
    for dg in getattr(chk, "diagnostics", None) or []:
        m = str(getattr(dg, "message", "") or "").lower()
        if (
            "unknown tactic" in m
            or "unknown constant" in m
            or "unknown identifier" in m
        ):
            lno = int(getattr(dg, "line", 0) or 0)
            if lno > 0:
                lines.add(lno - line_shift)
    return lines


def _count_missing_import_diags(chk: Any) -> int:
    """Count diagnostics caused by missing tactics or unknown constants/identifiers."""
    cnt = 0
    for dg in getattr(chk, "diagnostics", None) or []:
        m = str(getattr(dg, "message", "") or "").lower()
        if (
            "unknown tactic" in m
            or "unknown constant" in m
            or "unknown identifier" in m
        ):
            cnt += 1
    return cnt


_KERNEL_TIMEOUT_RE = re.compile(
    r"maximum number of heartbeats|maximum recursion depth|\(deterministic\) timeout",
    re.IGNORECASE,
)


def is_kernel_timeout_diagnostic(chk: Any) -> bool:
    """Return True when a Lean check failed due to kernel heartbeat/recursion-depth or wall-clock timeout."""
    if getattr(chk, "returncode", 0) == 124:
        return True
    text = getattr(chk, "combined_output", "") or ""
    if _KERNEL_TIMEOUT_RE.search(text) or "timed out" in text.lower():
        return True
    for d in getattr(chk, "diagnostics", None) or []:
        msg = str(getattr(d, "message", "") or "")
        if _KERNEL_TIMEOUT_RE.search(msg) or "timed out" in msg.lower():
            return True
    return False


_DEPRECATED_IMPORT_RE = re.compile(
    r"'([A-Za-z0-9_.]+)'\s+has been deprecated:\s*please replace this import by\s+import\s+([A-Za-z0-9_.]+)"
)


def replace_deprecated_imports(code: str, chk: Any) -> tuple[str, list[tuple[str, str]]]:
    """Rewrite deprecated Mathlib imports using Lean's own replacement suggestion."""
    text = getattr(chk, "combined_output", "") or ""
    if not text and getattr(chk, "diagnostics", None):
        text = "\n".join(getattr(d, "message", "") or "" for d in chk.diagnostics)
    matches = _DEPRECATED_IMPORT_RE.findall(text)
    if not matches:
        return code, []
    existing = set(re.findall(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", code, re.M))
    updated = code
    replaced: list[tuple[str, str]] = []
    seen_old: set[str] = set()
    for old_mod, new_mod in matches:
        if old_mod in seen_old or old_mod == new_mod:
            continue
        seen_old.add(old_mod)
        pat = re.compile(rf"^(\s*(?:public\s+)?)import\s+{re.escape(old_mod)}(\s*)$", re.M)
        if not pat.search(updated):
            continue
        if new_mod in existing:
            updated = pat.sub("", updated)
        else:
            updated = pat.sub(rf"\1import {new_mod}\2", updated)
            existing.add(new_mod)
        replaced.append((old_mod, new_mod))
    return updated, replaced


def _run_auto_import_recovery(
    *,
    project_dir: Path,
    rel_file: str,
    spliced: str,
    chk: Any,
    candidate: str,
    log_prefix: str,
) -> tuple[str, Any, str, list[str]]:
    """Run up to 3 chained rounds of safe private auto-import recovery (0 LLM tokens)."""
    main_lean_path = project_dir / rel_file
    all_added: list[str] = []
    # First rewrite any deprecated imports suggested directly by Lean so warnings don't pollute diagnostics.
    spliced_dep, dep_replaced = replace_deprecated_imports(spliced, chk)
    if dep_replaced:
        main_lean_path.write_text(spliced_dep, encoding="utf-8")
        chk_dep = run_lean_check_file(project_dir, rel_file, allow_sorry=True)
        if chk_dep.ok or len(chk_dep.diagnostics) <= len(chk.diagnostics):
            spliced = spliced_dep
            chk = chk_dep
            print(
                f"{log_prefix} Auto-replaced deprecated imports {dep_replaced} "
                f"(diags -> {len(chk_dep.diagnostics)}, {chk_dep.duration_sec}s)",
                flush=True,
            )
        else:
            main_lean_path.write_text(spliced, encoding="utf-8")
    for _ in range(3):
        if chk.ok:
            break
        inferred_imps = infer_missing_safe_imports(chk, spliced)
        if not inferred_imps:
            break
        spliced_auto, added_imps = add_private_imports(spliced, inferred_imps)
        if not added_imps:
            break
        main_lean_path.write_text(spliced_auto, encoding="utf-8")
        chk_auto = run_lean_check_file(project_dir, rel_file, allow_sorry=True)
        orig_n = max(len(chk.diagnostics), 1)
        auto_n = len(chk_auto.diagnostics)
        orig_miss_lines = _missing_import_diag_lines(chk, line_shift=0)
        auto_miss_lines = _missing_import_diag_lines(chk_auto, line_shift=len(added_imps))
        resolved_a_missing_line = bool(orig_miss_lines - auto_miss_lines)
        improved = chk_auto.ok or (
            auto_n < orig_n
            or (
                auto_n <= orig_n
                and (
                    _count_missing_import_diags(chk_auto) < _count_missing_import_diags(chk)
                    or resolved_a_missing_line
                )
            )
        )
        if improved:
            spliced = spliced_auto
            chk = chk_auto
            candidate = prepend_imports_to_snippet(candidate, added_imps)
            all_added.extend(added_imps)
            print(
                f"{log_prefix} Auto-imported private {added_imps} "
                f"(diags {orig_n} -> {auto_n}, {chk_auto.duration_sec}s)",
                flush=True,
            )
        else:
            main_lean_path.write_text(spliced, encoding="utf-8")
            break
    return spliced, chk, candidate, all_added




def _truncation_chat_kwargs(client: Any, auto_escalate: bool) -> dict[str, Any]:
    """Pass `auto_escalate_on_truncation` only when supported by `client.chat`."""
    try:
        sig = inspect.signature(client.chat)
        params = sig.parameters
        if "auto_escalate_on_truncation" in params or any(
            pr.kind == inspect.Parameter.VAR_KEYWORD for pr in params.values()
        ):
            return {"auto_escalate_on_truncation": auto_escalate}
    except (TypeError, ValueError):
        pass
    return {}


def should_trigger_strategy_reset(
    *,
    att: int,
    reset_after: int,
    strategy_resets: int,
    best_diag_count: int,
    reset_min_diags: int,
    strictly_improved: bool,
) -> bool:
    """Trigger Fresh Strategy Reset once an item has stalled (`att >= reset_after`) and
    is NOT actively converging (`not strictly_improved`). Never throw away a converging
    proof (e.g. `61 -> 9 -> 4` diagnostics) mid-descent; if stuck at a low diagnostic count
    (`< reset_min_diags`, e.g. 1 diag) beyond `reset_after + 1` attempts, still allow one reset."""
    if reset_after <= 0 or strategy_resets != 0 or strictly_improved:
        return False
    if att >= reset_after and best_diag_count >= reset_min_diags:
        return True
    return att >= reset_after + 1 and best_diag_count >= 1


def _sub_diag_score(chk: Any) -> int:
    """Error-only diagnostic score for sub-lemma Regression Guard (timeouts scored as dead-ends)."""
    if is_kernel_timeout_diagnostic(chk):
        return 10_000
    err_diags = [
        d for d in (getattr(chk, "diagnostics", None) or [])
        if str(getattr(d, "severity", "error")).lower() == "error"
    ]
    return max(len(err_diags) if err_diags else len(getattr(chk, "diagnostics", None) or []), 1)


def _try_depth2_sub_decompose(
    *,
    paper: IngestedPaper,
    project_dir: Path,
    rel_file: str,
    lib_name: str,
    working_file: str,
    working_item_block: str,
    item_id: str,
    locked_decl: str,
    locked_sig: str,
    sub: Any,
    sub_best_cand: str,
    sub_best_diag: str,
    sub_best_ctx: str,
    client: MiniMaxClient,
    scratch_dir: Path,
    temperature: float | None,
    depth: int,
    max_decompose_depth: int,
    max_sub_iters: int,
) -> tuple[bool, str, str, int, int]:
    """Depth-2 recursive decomposition for a stalled/long `-- <<SUB:...>>` sub-lemma.

    Expands ONLY the stalled sub-slot in-place into flattened, uniquely namespaced child
    sub-lemmas while preserving all already-proved sibling sub-lemmas.
    Returns `(ok, updated_working_file, updated_working_item_block, used_tokens, added_sub_count)`.
    """
    main_lean_path = project_dir / rel_file
    used_tokens = 0
    indent = "          " + "  " * max(depth - 1, 0)

    print(
        f"{indent}[Decompose d={depth + 1}] Splitting stalled sub-lemma `{sub.decl_name}` "
        f"into smaller child helpers ...",
        flush=True,
    )
    mig_extra = collect_v436_migration_hints(
        f"{sub.block_text}\n{sub_best_cand[:4000]}\n{sub_best_diag[:2000]}"
    )
    merged_ctx = sub_best_ctx
    if mig_extra:
        extra_notes = format_grounding_context([], {}, migration_notes=mig_extra)
        if extra_notes and extra_notes not in merged_ctx:
            merged_ctx = (merged_ctx + "\n\n" + extra_notes).strip()

    fail_summary = (
        f"Direct proof attempts on `{sub.decl_name}` stalled or became too long.\n"
        f"Last best diagnostics:\n{sub_best_diag[:2400]}"
    )
    dec_resp = client.chat(
        build_sublemma_decompose_messages(
            paper,
            working_file,
            item_id,
            sub.item_id,
            sub.decl_name,
            sub.block_text,
            fail_summary,
            merged_ctx,
            lib_name=lib_name,
        ),
        temperature=temperature,
        max_tokens=32768,
        reasoning_effort=_eff(client, "high"),
        progress_label=f"{item_id}#{sub.item_id}#decomp_d{depth + 1}",
    )
    used_tokens += int(dec_resp.get("call_tokens") or 0)
    sub_decomp_snippet = ensure_sub_markers(extract_code_block(dec_resp["content"], lang="lean"))
    (scratch_dir / f"item_{item_id}_{sub.item_id}_decomp_d{depth + 1}.lean").write_text(
        sub_decomp_snippet.rstrip() + "\n", encoding="utf-8"
    )

    expanded_file: str | None = None
    expanded_item_block: str | None = None
    child_ids: list[str] = []

    for d_att in range(1, 4):
        exp_block, exp_imps, exp_issues, exp_bad_imps, cids = expand_sub_slot(
            working_item_block,
            sub.item_id,
            sub_decomp_snippet,
            locked_decl_name=sub.decl_name,
            locked_signature_norm=sub.signature_norm,
        )
        if not exp_issues and exp_block is not None:
            file_with_imps, _ = add_private_imports(working_file, exp_imps)
            spliced_exp, sp_issues, _ = splice_item_proof(
                file_with_imps,
                item_id,
                exp_block,
                locked_decl_name=locked_decl,
                locked_signature_norm=locked_sig,
                enforce_signature_lock=True,
                allow_sorry=True,
            )
            if not sp_issues and spliced_exp is not None:
                main_lean_path.write_text(spliced_exp, encoding="utf-8")
                chk_exp = run_lean_check_file(project_dir, rel_file, allow_sorry=True)
                spliced_exp, chk_exp, sub_decomp_snippet, _ = _run_auto_import_recovery(
                    project_dir=project_dir,
                    rel_file=rel_file,
                    spliced=spliced_exp,
                    chk=chk_exp,
                    candidate=sub_decomp_snippet,
                    log_prefix=f"{indent}[Decompose d={depth + 1}]",
                )
                if chk_exp.ok:
                    expanded_file = spliced_exp
                    slot_upd = next(
                        (s for s in parse_item_slots(expanded_file) if s.item_id == item_id),
                        None,
                    )
                    expanded_item_block = slot_upd.block_text if slot_upd else exp_block
                    child_ids = cids
                    break
                diag_txt = format_diagnostics_for_llm(chk_exp, spliced_exp)
                dh, ms = resolve_compiler_unknowns(chk_exp.combined_output)
                mh = collect_v436_migration_hints(chk_exp.combined_output)
                fix_ctx = format_grounding_context(dh, ms, migration_notes=mh)
            else:
                diag_txt = "\n".join(f"- {m}" for m in sp_issues)
                fix_ctx = merged_ctx
        else:
            diag_txt = "\n".join(f"- {m}" for m in exp_issues)
            fix_ctx = format_grounding_context([], exp_bad_imps) or merged_ctx

        if d_att == 3:
            break
        fix_resp = client.chat(
            build_sublemma_decompose_messages(
                paper,
                working_file,
                item_id,
                sub.item_id,
                sub.decl_name,
                sub.block_text,
                (
                    f"Previous depth-{depth + 1} decomposition skeleton (attempt {d_att}) failed typechecking. "
                    f"Fix ONLY the reported errors below while keeping small child sub-lemmas:\n\n"
                    f"### Previous Skeleton\n```lean\n{sub_decomp_snippet[:8000]}\n```\n\n"
                    f"### Compiler Diagnostics\n{diag_txt[:2500]}"
                ),
                fix_ctx or merged_ctx,
                lib_name=lib_name,
            ),
            temperature=temperature,
            max_tokens=32768,
            reasoning_effort=_eff(client, "medium"),
            progress_label=f"{item_id}#{sub.item_id}#decomp_d{depth + 1}_fix{d_att}",
        )
        used_tokens += int(fix_resp.get("call_tokens") or 0)
        cand2 = ensure_sub_markers(extract_code_block(fix_resp["content"], lang="lean"))
        if cand2.strip():
            sub_decomp_snippet = cand2

    if expanded_file is None or expanded_item_block is None:
        main_lean_path.write_text(working_file, encoding="utf-8")
        print(
            f"{indent}[Decompose d={depth + 1}] Child skeleton for `{sub.decl_name}` failed to typecheck; "
            f"restoring `{sub.decl_name}` stub.",
            flush=True,
        )
        return False, working_file, working_item_block, used_tokens, 0

    if not child_ids:
        print(
            f"{indent}[Decompose d={depth + 1}] PROVED `{sub.decl_name}` directly with 0 child sorry!",
            flush=True,
        )
        return True, expanded_file, expanded_item_block, used_tokens, 0

    child_names = [
        s.decl_name for s in parse_sub_slots(expanded_item_block) if s.item_id in child_ids
    ]
    print(
        f"{indent}[Decompose d={depth + 1}] Verified {len(child_ids)} child subgoal(s) for `{sub.decl_name}`: "
        + ", ".join(f"`{n}`" for n in child_names),
        flush=True,
    )

    ok_children, next_file, next_item_block, child_tokens, nested_count = _prove_sub_slots(
        paper=paper,
        project_dir=project_dir,
        rel_file=rel_file,
        lib_name=lib_name,
        working_file=expanded_file,
        working_item_block=expanded_item_block,
        item_id=item_id,
        locked_decl=locked_decl,
        locked_sig=locked_sig,
        target_sub_ids=child_ids,
        extra_ctx=merged_ctx,
        client=client,
        scratch_dir=scratch_dir,
        temperature=temperature,
        max_sub_iters=min(max_sub_iters, 5),
        depth=depth + 1,
        max_decompose_depth=max_decompose_depth,
    )
    used_tokens += child_tokens
    if ok_children:
        print(
            f"{indent}[Decompose d={depth + 1}] COMPLETED `{sub.decl_name}` via {nested_count} child subgoal(s)!",
            flush=True,
        )
        return True, next_file, next_item_block, used_tokens, nested_count

    main_lean_path.write_text(working_file, encoding="utf-8")
    print(
        f"{indent}[Decompose d={depth + 1}] Child decomposition for `{sub.decl_name}` incomplete; "
        f"restoring `{sub.decl_name}` stub.",
        flush=True,
    )
    return False, working_file, working_item_block, used_tokens, nested_count


def _prove_sub_slots(
    *,
    paper: IngestedPaper,
    project_dir: Path,
    rel_file: str,
    lib_name: str,
    working_file: str,
    working_item_block: str,
    item_id: str,
    locked_decl: str,
    locked_sig: str,
    target_sub_ids: list[str],
    extra_ctx: str,
    client: MiniMaxClient,
    scratch_dir: Path,
    temperature: float | None,
    max_sub_iters: int = 6,
    depth: int = 1,
    max_decompose_depth: int = 2,
) -> tuple[bool, str, str, int, int]:
    """Prove an ordered list of `-- <<SUB:...>>` slots inside `working_item_block`, with optional
    depth-2 recursive decomposition on stalled/long sub-lemmas and fresh-restart fallback."""
    main_lean_path = project_dir / rel_file
    used_tokens = 0
    total_subgoals = len(target_sub_ids)
    indent = "          " + "  " * max(depth - 1, 0)

    for sub_idx, target_sid in enumerate(target_sub_ids, start=1):
        sub = next((s for s in parse_sub_slots(working_item_block) if s.item_id == target_sid), None)
        if sub is None or not sub.has_sorry:
            continue

        sub_proved = False
        sub_resp = client.chat(
            build_sublemma_prove_messages(
                paper,
                working_file,
                item_id,
                sub.item_id,
                sub.decl_name,
                sub.block_text,
                extra_ctx,
                lib_name=lib_name,
            ),
            temperature=temperature,
            max_tokens=32768,
            reasoning_effort=_eff(client, "medium"),
            progress_label=f"{item_id}#{sub.item_id}#1",
        )
        used_tokens += int(sub_resp.get("call_tokens") or 0)
        sub_cand = extract_code_block(sub_resp["content"], lang="lean")
        sub_truncated = (
            sub_resp.get("finish_reason") == "length" or len(sub_cand) >= 9000
        )
        sub_best_cand = sub_cand
        sub_best_diag = ""
        sub_best_ctx = extra_ctx
        sub_best_n = 10**9

        for satt in range(1, max_sub_iters + 1):
            cur_diag_n = 10**6
            next_item_block, sub_imps, sub_issues, sub_bad_imps = splice_sub_proof(
                working_item_block,
                sub.item_id,
                sub_cand,
                locked_decl_name=sub.decl_name,
                locked_signature_norm=sub.signature_norm,
            )
            if sub_issues or next_item_block is None:
                sub_diag = "### Sub-Lemma Validation Errors\n" + "\n".join(f"- {m}" for m in sub_issues)
                sub_ctx = format_grounding_context([], sub_bad_imps)
                cur_diag_n = 10**5 + len(sub_issues)
            else:
                file_with_imps, _ = add_private_imports(working_file, sub_imps)
                spliced_sub, sp_issues, _ = splice_item_proof(
                    file_with_imps,
                    item_id,
                    next_item_block,
                    locked_decl_name=locked_decl,
                    locked_signature_norm=locked_sig,
                    enforce_signature_lock=True,
                    allow_sorry=True,
                )
                if sp_issues or spliced_sub is None:
                    sub_diag = "\n".join(f"- {m}" for m in sp_issues)
                    sub_ctx = extra_ctx
                    cur_diag_n = 10**5 + len(sp_issues)
                else:
                    main_lean_path.write_text(spliced_sub, encoding="utf-8")
                    chk_sub = run_lean_check_file(project_dir, rel_file, allow_sorry=True)
                    spliced_sub, chk_sub, sub_cand, _ = _run_auto_import_recovery(
                        project_dir=project_dir,
                        rel_file=rel_file,
                        spliced=spliced_sub,
                        chk=chk_sub,
                        candidate=sub_cand,
                        log_prefix=f"{indent}[{sub.item_id} Att {satt}/{max_sub_iters}]",
                    )
                    if chk_sub.ok:
                        working_file = spliced_sub
                        slot_upd = next(
                            (s for s in parse_item_slots(working_file) if s.item_id == item_id),
                            None,
                        )
                        working_item_block = slot_upd.block_text if slot_upd else next_item_block
                        sub_proved = True
                        print(
                            f"{indent}[Sub {sub_idx}/{len(target_sub_ids)}] PROVED `{sub.decl_name}` "
                            f"(Att {satt}/{max_sub_iters}, {chk_sub.duration_sec}s)",
                            flush=True,
                        )
                        break
                    cur_diag_n = _sub_diag_score(chk_sub)
                    sub_diag = format_diagnostics_for_llm(chk_sub, spliced_sub)
                    dh, ms = resolve_compiler_unknowns(chk_sub.combined_output)
                    mh = collect_v436_migration_hints(chk_sub.combined_output)
                    sub_ctx = format_grounding_context(dh, ms, migration_notes=mh)

            # Best-candidate regression guard inside sub-lemma repair loop
            if cur_diag_n <= sub_best_n:
                sub_best_n = cur_diag_n
                sub_best_cand = sub_cand
                sub_best_diag = sub_diag
                sub_best_ctx = sub_ctx
                repair_cand, repair_diag, repair_ctx = sub_cand, sub_diag, sub_ctx
            else:
                repair_cand, repair_diag, repair_ctx = sub_best_cand, sub_best_diag, sub_best_ctx

            # Early hand-off to depth-2 decomposition when a depth-1 sub-lemma is oversized/truncated
            if (
                depth < max_decompose_depth
                and satt >= 3
                and (sub_truncated or len(sub_best_cand) >= 9000)
            ):
                print(
                    f"{indent}[Sub {sub_idx}/{len(target_sub_ids)}] Early depth-{depth + 1} hand-off for "
                    f"oversized/truncated `{sub.decl_name}` (Att {satt}/{max_sub_iters}, {len(sub_best_cand)}c).",
                    flush=True,
                )
                break

            if satt == max_sub_iters:
                break
            rep_sub = client.chat(
                build_sublemma_repair_messages(
                    paper,
                    working_file,
                    item_id,
                    sub.item_id,
                    sub.decl_name,
                    sub.block_text,
                    repair_cand,
                    repair_diag,
                    repair_ctx,
                    satt,
                    lib_name=lib_name,
                ),
                temperature=temperature,
                max_tokens=32768,
                reasoning_effort=_eff(client, "high" if satt >= 3 else "medium"),
                progress_label=f"{item_id}#{sub.item_id}#rep{satt}",
            )
            used_tokens += int(rep_sub.get("call_tokens") or 0)
            nc = extract_code_block(rep_sub["content"], lang="lean")
            if rep_sub.get("finish_reason") == "length" or len(nc) >= 9000:
                sub_truncated = True
            if nc.strip():
                sub_cand = nc

        # Depth-2 recursive decomposition before blind monolithic fresh-restart
        if not sub_proved and depth < max_decompose_depth:
            d2_ok, d2_file, d2_block, d2_tokens, d2_subs = _try_depth2_sub_decompose(
                paper=paper,
                project_dir=project_dir,
                rel_file=rel_file,
                lib_name=lib_name,
                working_file=working_file,
                working_item_block=working_item_block,
                item_id=item_id,
                locked_decl=locked_decl,
                locked_sig=locked_sig,
                sub=sub,
                sub_best_cand=sub_best_cand,
                sub_best_diag=sub_best_diag,
                sub_best_ctx=sub_best_ctx,
                client=client,
                scratch_dir=scratch_dir,
                temperature=temperature,
                depth=depth,
                max_decompose_depth=max_decompose_depth,
                max_sub_iters=max_sub_iters,
            )
            used_tokens += d2_tokens
            if d2_ok:
                working_file = d2_file
                working_item_block = d2_block
                total_subgoals += max(d2_subs - 1, 0)
                sub_proved = True

        # Preserve already-proved sibling sub-lemmas: grant 1 high-effort fresh-restart pass
        # on a stalled sub-lemma before rolling back.
        if not sub_proved:
            print(
                f"{indent}[Sub {sub_idx}/{len(target_sub_ids)}] Fresh-restarting stalled `{sub.decl_name}` "
                f"(preserving {sub_idx - 1} proved sub-lemma(s)) ...",
                flush=True,
            )
            restart_ctx = (
                f"{sub_best_ctx}\n\n"
                f"### Previous Strategy Stalled on `{sub.decl_name}` — Switch Proof Strategy\n"
                f"The previous attempt failed with:\n{sub_best_diag[:2200]}\n"
                f"Do NOT repeat the same failing tactic chain. Switch to a cleaner strategy "
                f"(e.g., pure-`ℕ` pos/neg-split `Bool` bisection certificate + `by decide` for "
                f"tight real-interval inequalities, or local `private def` + `private lemma` "
                f"helpers directly above `{sub.decl_name}` inside this sub-slot)."
            )
            fr_resp = client.chat(
                build_sublemma_prove_messages(
                    paper,
                    working_file,
                    item_id,
                    sub.item_id,
                    sub.decl_name,
                    sub.block_text,
                    restart_ctx,
                    lib_name=lib_name,
                ),
                temperature=temperature,
                max_tokens=32768,
                reasoning_effort=_eff(client, "high"),
                progress_label=f"{item_id}#{sub.item_id}#fresh1",
            )
            used_tokens += int(fr_resp.get("call_tokens") or 0)
            sub_cand = extract_code_block(fr_resp["content"], lang="lean")
            fr_best_cand = sub_cand
            fr_best_diag = ""
            fr_best_ctx = sub_best_ctx
            fr_best_n = 10**9
            for fatt in range(1, 5):
                cur_diag_n = 10**6
                next_item_block, sub_imps, sub_issues, sub_bad_imps = splice_sub_proof(
                    working_item_block,
                    sub.item_id,
                    sub_cand,
                    locked_decl_name=sub.decl_name,
                    locked_signature_norm=sub.signature_norm,
                )
                if sub_issues or next_item_block is None:
                    sub_diag = "### Sub-Lemma Validation Errors\n" + "\n".join(f"- {m}" for m in sub_issues)
                    sub_ctx = format_grounding_context([], sub_bad_imps)
                    cur_diag_n = 10**5 + len(sub_issues)
                else:
                    file_with_imps, _ = add_private_imports(working_file, sub_imps)
                    spliced_sub, sp_issues, _ = splice_item_proof(
                        file_with_imps,
                        item_id,
                        next_item_block,
                        locked_decl_name=locked_decl,
                        locked_signature_norm=locked_sig,
                        enforce_signature_lock=True,
                        allow_sorry=True,
                    )
                    if sp_issues or spliced_sub is None:
                        sub_diag = "\n".join(f"- {m}" for m in sp_issues)
                        sub_ctx = extra_ctx
                        cur_diag_n = 10**5 + len(sp_issues)
                    else:
                        main_lean_path.write_text(spliced_sub, encoding="utf-8")
                        chk_sub = run_lean_check_file(project_dir, rel_file, allow_sorry=True)
                        spliced_sub, chk_sub, sub_cand, _ = _run_auto_import_recovery(
                            project_dir=project_dir,
                            rel_file=rel_file,
                            spliced=spliced_sub,
                            chk=chk_sub,
                            candidate=sub_cand,
                            log_prefix=f"{indent}[{sub.item_id} Fresh {fatt}/4]",
                        )
                        if chk_sub.ok:
                            working_file = spliced_sub
                            slot_upd = next(
                                (s for s in parse_item_slots(working_file) if s.item_id == item_id),
                                None,
                            )
                            working_item_block = slot_upd.block_text if slot_upd else next_item_block
                            sub_proved = True
                            print(
                                f"{indent}[Sub {sub_idx}/{len(target_sub_ids)}] PROVED `{sub.decl_name}` "
                                f"after fresh restart (Fresh {fatt}/4, {chk_sub.duration_sec}s)",
                                flush=True,
                            )
                            break
                        cur_diag_n = _sub_diag_score(chk_sub)
                        sub_diag = format_diagnostics_for_llm(chk_sub, spliced_sub)
                        dh, ms = resolve_compiler_unknowns(chk_sub.combined_output)
                        mh = collect_v436_migration_hints(chk_sub.combined_output)
                        sub_ctx = format_grounding_context(dh, ms, migration_notes=mh)
                if cur_diag_n <= fr_best_n:
                    fr_best_n = cur_diag_n
                    fr_best_cand = sub_cand
                    fr_best_diag = sub_diag
                    fr_best_ctx = sub_ctx
                    repair_cand, repair_diag, repair_ctx = sub_cand, sub_diag, sub_ctx
                else:
                    repair_cand, repair_diag, repair_ctx = fr_best_cand, fr_best_diag, fr_best_ctx
                if fatt == 4:
                    break
                rep_fr = client.chat(
                    build_sublemma_repair_messages(
                        paper,
                        working_file,
                        item_id,
                        sub.item_id,
                        sub.decl_name,
                        sub.block_text,
                        repair_cand,
                        repair_diag,
                        repair_ctx,
                        fatt,
                        lib_name=lib_name,
                    ),
                    temperature=temperature,
                    max_tokens=32768,
                    reasoning_effort=_eff(client, "high"),
                    progress_label=f"{item_id}#{sub.item_id}#frep{fatt}",
                )
                used_tokens += int(rep_fr.get("call_tokens") or 0)
                nc = extract_code_block(rep_fr["content"], lang="lean")
                if nc.strip():
                    sub_cand = nc

        if not sub_proved:
            return False, working_file, working_item_block, used_tokens, total_subgoals

    return True, working_file, working_item_block, used_tokens, total_subgoals


def _try_sublemma_decomposition(
    *,
    paper: IngestedPaper,
    plan_item: dict[str, Any] | None,
    project_dir: Path,
    rel_file: str,
    lib_name: str,
    baseline_code: str,
    item_id: str,
    locked_decl: str,
    locked_sig: str,
    locked_block: str,
    error_history: list[str],
    extra_ctx: str,
    client: MiniMaxClient,
    scratch_dir: Path,
    temperature: float | None,
    max_sub_iters: int = 6,
    max_decompose_depth: int = 2,
) -> tuple[bool, str, int, int]:
    """v0.5 Automatic Sub-Lemma Decomposition for long/stalled/truncated proofs.

    Splits a stuck theorem into 2-4 small `private lemma` subgoals (`-- <<SUB:...>>`),
    verifies the decomposed skeleton against Signature Lock, proves each sub-lemma
    individually, and reassembles & verifies the locked main theorem.
    """
    main_lean_path = project_dir / rel_file
    used_tokens = 0

    print(
        f"        [Decompose] Triggering Sub-Lemma Decomposition for `{locked_decl}` ...",
        flush=True,
    )
    dec_resp = client.chat(
        build_item_decompose_messages(
            paper,
            plan_item,
            baseline_code,
            item_id,
            locked_decl,
            locked_block,
            "\n".join(f"- {e}" for e in error_history[-5:]) or "(previous direct proof stalled/truncated)",
            extra_ctx,
            lib_name=lib_name,
        ),
        temperature=temperature,
        max_tokens=32768,
        reasoning_effort=_eff(client, "high"),
        progress_label=f"{item_id}#decompose",
    )
    used_tokens += int(dec_resp.get("call_tokens") or 0)
    decomp_snippet = ensure_sub_markers(extract_code_block(dec_resp["content"], lang="lean"))
    (scratch_dir / f"item_{item_id}_decompose.lean").write_text(
        decomp_snippet.rstrip() + "\n", encoding="utf-8"
    )

    # Phase D1: Verify decomposed sub-skeleton typechecks & preserves locked_decl signature
    working_file: str | None = None
    for d_att in range(1, 4):
        spliced, splice_issues, _ = splice_item_proof(
            baseline_code,
            item_id,
            decomp_snippet,
            locked_decl_name=locked_decl,
            locked_signature_norm=locked_sig,
            enforce_signature_lock=True,
            allow_sorry=True,
        )
        if not splice_issues and spliced is not None:
            main_lean_path.write_text(spliced, encoding="utf-8")
            chk_dec = run_lean_check_file(project_dir, rel_file, allow_sorry=True)
            spliced, chk_dec, decomp_snippet, _ = _run_auto_import_recovery(
                project_dir=project_dir,
                rel_file=rel_file,
                spliced=spliced,
                chk=chk_dec,
                candidate=decomp_snippet,
                log_prefix="        [Decompose]",
            )
            if chk_dec.ok:
                working_file = spliced
                break
            diag_txt = format_diagnostics_for_llm(chk_dec, spliced)
            dh, ms = resolve_compiler_unknowns(chk_dec.combined_output)
            mh = collect_v436_migration_hints(chk_dec.combined_output)
            fix_ctx = format_grounding_context(dh, ms, migration_notes=mh)
        else:
            diag_txt = "\n".join(f"- {m}" for m in splice_issues)
            fix_ctx = extra_ctx

        if d_att == 3:
            break
        fix_resp = client.chat(
            build_item_decompose_messages(
                paper,
                plan_item,
                baseline_code,
                item_id,
                locked_decl,
                locked_block,
                (
                    f"Previous decomposition skeleton (attempt {d_att}) failed typechecking. "
                    f"Fix ONLY the reported errors below while preserving the clean sub-lemma decomposition:\n\n"
                    f"### Previous Decomposition Skeleton\n```lean\n{decomp_snippet[:8000]}\n```\n\n"
                    f"### Compiler Diagnostics\n{diag_txt[:2500]}"
                ),
                fix_ctx or extra_ctx,
                lib_name=lib_name,
            ),
            temperature=temperature,
            max_tokens=32768,
            reasoning_effort=_eff(client, "medium"),
            progress_label=f"{item_id}#decomp_fix{d_att}",
        )
        used_tokens += int(fix_resp.get("call_tokens") or 0)
        cand2 = ensure_sub_markers(extract_code_block(fix_resp["content"], lang="lean"))
        if cand2.strip():
            decomp_snippet = cand2

    if working_file is None:
        main_lean_path.write_text(baseline_code, encoding="utf-8")
        print(
            f"        [Decompose] Decomposition skeleton failed to typecheck; rolling back.",
            flush=True,
        )
        return False, baseline_code, used_tokens, 0

    slot_now = next((s for s in parse_item_slots(working_file) if s.item_id == item_id), None)
    if slot_now is None:
        main_lean_path.write_text(baseline_code, encoding="utf-8")
        return False, baseline_code, used_tokens, 0

    working_item_block = slot_now.block_text
    sub_slots = [s for s in parse_sub_slots(working_item_block) if s.has_sorry]
    if not sub_slots:
        # Rare happy path: decomposition already proved the theorem directly with 0 sorry!
        clean_block = strip_sub_markers(working_item_block)
        final_spliced, f_issues, _ = splice_item_proof(
            working_file,
            item_id,
            clean_block,
            locked_decl_name=locked_decl,
            locked_signature_norm=locked_sig,
            enforce_signature_lock=True,
            allow_sorry=False,
        )
        if not f_issues and final_spliced is not None:
            main_lean_path.write_text(final_spliced, encoding="utf-8")
            chk_ok = run_lean_check_file(project_dir, rel_file, allow_sorry=True)
            if chk_ok.ok:
                return True, final_spliced, used_tokens, 0
        main_lean_path.write_text(baseline_code, encoding="utf-8")
        return False, baseline_code, used_tokens, 0

    # Ensure decomposition actually created at least one helper lemma (or multiple sub-slots)
    has_helper = any(s.decl_name != locked_decl for s in sub_slots)
    if not has_helper and len(sub_slots) < 2:
        main_lean_path.write_text(baseline_code, encoding="utf-8")
        print(
            f"        [Decompose] No helper sub-lemmas extracted; rolling back.",
            flush=True,
        )
        return False, baseline_code, used_tokens, 0

    print(
        f"        [Decompose] Verified {len(sub_slots)} subgoal(s): "
        + ", ".join(f"`{s.decl_name}`" for s in sub_slots),
        flush=True,
    )

    # Phase D2: Prove each sub-lemma one by one (with depth-2 recursive decomposition)
    all_ok, working_file, working_item_block, d2_tokens, total_subs = _prove_sub_slots(
        paper=paper,
        project_dir=project_dir,
        rel_file=rel_file,
        lib_name=lib_name,
        working_file=working_file,
        working_item_block=working_item_block,
        item_id=item_id,
        locked_decl=locked_decl,
        locked_sig=locked_sig,
        target_sub_ids=[s.item_id for s in sub_slots],
        extra_ctx=extra_ctx,
        client=client,
        scratch_dir=scratch_dir,
        temperature=temperature,
        max_sub_iters=max_sub_iters,
        depth=1,
        max_decompose_depth=max_decompose_depth,
    )
    used_tokens += d2_tokens
    if not all_ok:
        main_lean_path.write_text(baseline_code, encoding="utf-8")
        print(
            f"        [Decompose] Sub-lemma decomposition incomplete for `{locked_decl}`; rolling back.",
            flush=True,
        )
        return False, baseline_code, used_tokens, total_subs

    # Phase D3: Strip sub-markers and verify full locked item has 0 sorry & compiles cleanly!
    clean_item_block = strip_sub_markers(working_item_block)
    final_spliced, f_issues, _ = splice_item_proof(
        working_file,
        item_id,
        clean_item_block,
        locked_decl_name=locked_decl,
        locked_signature_norm=locked_sig,
        enforce_signature_lock=True,
        allow_sorry=False,
    )
    if f_issues or final_spliced is None:
        main_lean_path.write_text(baseline_code, encoding="utf-8")
        print(
            f"        [Decompose] Final assembly rejected ({len(f_issues)} issues); rolling back.",
            flush=True,
        )
        return False, baseline_code, used_tokens, total_subs

    main_lean_path.write_text(final_spliced, encoding="utf-8")
    chk_final = run_lean_check_file(project_dir, rel_file, allow_sorry=True)
    if chk_final.ok:
        return True, final_spliced, used_tokens, total_subs

    main_lean_path.write_text(baseline_code, encoding="utf-8")
    return False, baseline_code, used_tokens, total_subs


def _eff(client: MiniMaxClient, default_level: str) -> str | None:
    """Use caller override if explicitly provided on client; otherwise adaptive per-stage effort."""
    return client.reasoning_effort if client.reasoning_effort is not None else default_level


def _default_alignment_builder(
    paper: IngestedPaper,
    code: str,
    axiom_results: dict[str, list[str]],
    is_skeleton: bool,
) -> list[dict[str, str]]:
    return build_alignment_messages(paper, code, axiom_results, is_skeleton=is_skeleton)



def _extract_lint_context_snippets(code: str, lint_issues: list[dict[str, Any]]) -> str:
    """Extract compact verbatim line-window snippets around declarations flagged by runLinter."""
    lines = code.splitlines()
    n = len(lines)
    short_names: list[str] = []
    for li in lint_issues[:30]:
        decl = str(li.get("declaration") or "").strip()
        short = decl.rsplit(".", 1)[-1] if decl else ""
        if short and short not in short_names:
            short_names.append(short)
    ranges: list[tuple[int, int]] = []
    for name in short_names:
        pat = re.compile(rf"^\s*(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|public|noncomputable|unsafe|partial)\s+)*(?:def|abbrev|theorem|lemma|structure|class|inductive|instance)\s+{re.escape(name)}\b")
        matched = False
        for idx, ln in enumerate(lines):
            if pat.search(ln):
                ranges.append((max(0, idx - 6), min(n, idx + 22)))
                matched = True
        if not matched:
            for idx, ln in enumerate(lines):
                if re.search(rf"\b{re.escape(name)}\b", ln):
                    ranges.append((max(0, idx - 4), min(n, idx + 12)))
                    break
    if not ranges:
        return code[:12000]
    ranges.sort()
    merged: list[tuple[int, int]] = []
    for lo, hi in ranges:
        if merged and lo <= merged[-1][1] + 2:
            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        else:
            merged.append((lo, hi))
    parts: list[str] = []
    for lo, hi in merged:
        snippet = "\n".join(lines[lo:hi])
        parts.append(f"-- Lines {lo + 1}..{hi}\n```lean\n{snippet}\n```")
    return "\n\n".join(parts)


def _apply_targeted_lint_edits(code: str, edits: list[dict[str, Any]]) -> tuple[str | None, list[str]]:
    """Apply exact verbatim `{target, replacement}` edits returned by Stage C targeted lint polish."""
    updated = code
    errors: list[str] = []
    applied = 0
    for idx, ed in enumerate(edits):
        if not isinstance(ed, dict):
            errors.append(f"Edit #{idx + 1} is not an object.")
            continue
        tgt = str(ed.get("target") or "")
        rep = str(ed.get("replacement") if ed.get("replacement") is not None else "")
        if not tgt:
            errors.append(f"Edit #{idx + 1} has empty target.")
            continue
        cnt = updated.count(tgt)
        if cnt == 0:
            errors.append(f"Edit #{idx + 1} target not found verbatim.")
            continue
        if cnt > 1:
            errors.append(f"Edit #{idx + 1} target matched {cnt} times (must be unique).")
            continue
        updated = updated.replace(tgt, rep, 1)
        applied += 1
    if errors or applied == 0:
        return None, errors or ["No edits applied."]
    return updated, []


def run_staged_prover(
    *,
    paper: IngestedPaper,
    project_dir: Path,
    lib_name: str,
    client: MiniMaxClient,
    ckpt: CheckpointManager,
    resume: bool,
    force: bool,
    max_skeleton_iters: int = 5,
    max_item_iters: int = 6,
    reset_after: int = 3,
    reset_min_diags: int = 3,
    decompose_after: int = 3,
    max_sub_iters: int = 5,
    max_polish_iters: int = 2,
    temperature: float | None = 0.2,
    skip_skeleton_audit: bool = False,
    work_dir: Path | None = None,
    precomputed_plan: dict[str, Any] | None = None,
    plan_builder: Callable[[IngestedPaper], list[dict[str, str]]] | None = None,
    skeleton_builder: Callable[..., list[dict[str, str]]] | None = None,
    alignment_builder: Callable[
        [IngestedPaper, str, dict[str, list[str]], bool], list[dict[str, str]]
    ]
    | None = None,
    scaffold_fn: Callable[[Path, str, str, bool], None] | None = None,
) -> tuple[dict[str, Any], str, dict[str, Any], list[dict[str, Any]], int]:
    """Execute Stage A (Skeleton) -> Stage B (Per-Lemma Solver + Strategy Reset) -> Stage C (Strict Assembly + Polish)."""
    rel_main = f"{lib_name}/Main.lean"
    main_lean_path = project_dir / rel_main
    scratch_dir = work_dir or (project_dir / ".source")
    scratch_dir.mkdir(parents=True, exist_ok=True)

    _plan_builder = plan_builder or build_plan_messages
    _skel_builder = skeleton_builder or build_skeleton_messages
    _align_builder = alignment_builder or _default_alignment_builder

    # ---- Planning & Mathlib Grounding ----
    if resume and ckpt.data.get("plan"):
        plan = ckpt.data["plan"]
        mathlib_context = ckpt.data.get("mathlib_context") or ""
        print(
            f"[2/6] Resumed formalization plan ({len(plan.get('items') or [])} items) from checkpoint.",
            flush=True,
        )
    else:
        if precomputed_plan is not None:
            plan = precomputed_plan
            print(
                f"[2/6] Using precomputed formalization plan ({len(plan.get('items') or [])} items) ...",
                flush=True,
            )
        else:
            print(f"[2/6] Planning concise formalization DAG with {client.model} ...", flush=True)
            plan_resp = client.chat(
                _plan_builder(paper),
                temperature=temperature,
                max_tokens=16384,
                reasoning_effort=_eff(client, "low"),
                progress_label="plan",
            )
            plan = extract_json_block(plan_resp["content"])
            if not isinstance(plan, dict):
                raise RuntimeError("Planner did not return a JSON object")
        (scratch_dir / "plan.json").write_text(
            json.dumps(plan, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        queries = [str(q) for q in (plan.get("mathlib_queries") or [])][:12]
        print(
            f"      Planned {len(plan.get('items') or [])} items; searching local Mathlib v4.36.0 for {len(queries)} queries ...",
            flush=True,
        )
        initial_hits = search_mathlib_decls(queries, limit_per_query=6)
        mathlib_context = format_grounding_context(initial_hits)
        ckpt.data["plan"] = plan
        ckpt.data["mathlib_context"] = mathlib_context
        ckpt.set_stage("planned", usage=client.usage_summary())
        print(f"      Found {len(initial_hits)} Mathlib declarations.", flush=True)

    # Ensure Lean scaffold exists
    def _do_scaffold() -> None:
        if scaffold_fn is not None:
            scaffold_fn(project_dir, paper.paper_id, lib_name, True)
        else:
            scaffold_paper_project(project_dir, paper.paper_id, lib_name=lib_name, force=True)

    if not (project_dir / "lakefile.toml").exists():
        _do_scaffold()
    elif force and not resume:
        _do_scaffold()

    # ---- Stage A: Skeleton-First Typechecking + Pre-Proof Semantic Alignment Repair Gate ----
    stage_order = ["ingested", "planned", "skeleton_ok", "proving", "audited", "done"]
    cur_stage = ckpt.data.get("stage", "ingested")
    already_has_skeleton = (
        resume
        and cur_stage in stage_order[stage_order.index("skeleton_ok") :]
        and bool(ckpt.data.get("current_code") or ckpt.data.get("skeleton_code"))
    )

    if already_has_skeleton:
        current_code = ckpt.data.get("current_code") or ckpt.data["skeleton_code"]
        main_lean_path.write_text(current_code.rstrip() + "\n", encoding="utf-8")
        counts = ckpt.summary_counts()
        print(
            f"[3/6] Resumed verified skeleton ({counts['proved']}/{counts['total']} items already proved).",
            flush=True,
        )
    else:
        if resume and ckpt.data.get("skeleton_code"):
            skeleton_code = ensure_item_markers(str(ckpt.data["skeleton_code"]))
            print(
                f"[3/6] Stage A: Resuming in-progress Skeleton from checkpoint (max {max_skeleton_iters} repair iters) ...",
                flush=True,
            )
        else:
            print(
                f"[3/6] Stage A: Generating & typechecking Skeleton (max {max_skeleton_iters} iters) ...",
                flush=True,
            )
            skel_resp = client.chat(
                _skel_builder(paper, plan, mathlib_context, lib_name=lib_name),
                temperature=temperature,
                max_tokens=32768,
                reasoning_effort=_eff(client, "medium"),
                progress_label="skeleton#init",
            )
            skeleton_code = ensure_item_markers(extract_code_block(skel_resp["content"], lang="lean"))
            ckpt.data["skeleton_code"] = skeleton_code
            ckpt.save()

        skeleton_ok = False
        for s_it in range(1, max_skeleton_iters + 1):
            (scratch_dir / f"skeleton_iter_{s_it}.lean").write_text(
                skeleton_code.rstrip() + "\n", encoding="utf-8"
            )
            ckpt.data["skeleton_code"] = skeleton_code
            ckpt.data["skeleton_iters"] = s_it
            ckpt.save()

            preflight_issues, bad_imports = static_preflight_check(
                skeleton_code, allow_sorry=True, check_def_naming=True
            )
            slots = parse_item_slots(skeleton_code)
            if not slots:
                preflight_issues.append(
                    "No `-- <<ITEM:...>> ... -- <</ITEM:...>>` theorem slots found in skeleton."
                )

            if preflight_issues:
                diag_text = "### Skeleton Preflight Errors\n" + "\n".join(
                    f"- {m}" for m in preflight_issues
                )
                extra_ctx = format_grounding_context([], bad_imports)
                print(
                    f"      [Skeleton {s_it}/{max_skeleton_iters}] Preflight FAILED ({len(preflight_issues)} issues)",
                    flush=True,
                )
                if s_it == max_skeleton_iters:
                    break
                rep = client.chat(
                    build_skeleton_repair_messages(
                        paper, plan, skeleton_code, diag_text, extra_ctx, s_it, lib_name=lib_name
                    ),
                    temperature=temperature,
                    max_tokens=32768,
                    reasoning_effort=_eff(client, "medium"),
                    progress_label=f"skeleton#rep{s_it}",
                )
                skeleton_code = ensure_item_markers(extract_code_block(rep["content"], lang="lean"))
                continue

            main_lean_path.write_text(skeleton_code.rstrip() + "\n", encoding="utf-8")
            chk = run_lean_check_file(project_dir, rel_main, allow_sorry=True)
            if chk.ok:
                skeleton_ok = True
                ckpt.data["skeleton_iters"] = s_it
                print(
                    f"      [Skeleton {s_it}/{max_skeleton_iters}] Typechecked OK in {chk.duration_sec}s "
                    f"({len(slots)} marked items).",
                    flush=True,
                )
                break

            diag_text = format_diagnostics_for_llm(chk, skeleton_code)
            decl_hits, mod_suggs = resolve_compiler_unknowns(chk.combined_output)
            mig_hints = collect_v436_migration_hints(chk.combined_output)
            extra_ctx = format_grounding_context(decl_hits, mod_suggs, migration_notes=mig_hints)
            print(
                f"      [Skeleton {s_it}/{max_skeleton_iters}] Typecheck FAILED "
                f"({len(chk.diagnostics)} diags, {chk.duration_sec}s; {len(decl_hits)} Mathlib hits)",
                flush=True,
            )
            if s_it == max_skeleton_iters:
                break
            rep = client.chat(
                build_skeleton_repair_messages(
                    paper, plan, skeleton_code, diag_text, extra_ctx, s_it, lib_name=lib_name
                ),
                temperature=temperature,
                max_tokens=32768,
                reasoning_effort=_eff(client, "medium" if s_it < 3 else "high"),
                progress_label=f"skeleton#rep{s_it}",
            )
            skeleton_code = ensure_item_markers(extract_code_block(rep["content"], lang="lean"))

        if not skeleton_ok:
            audit = run_compliance_audit(project_dir, skip_build=False)
            return plan, skeleton_code, audit, [], 0

        # Pre-proof Skeleton Semantic Alignment Repair Gate (up to 2 rounds)
        if not skip_skeleton_audit:
            for align_round in range(1, 3):
                print(
                    f"      Running pre-proof Skeleton Semantic Alignment check (round {align_round}/2) ...",
                    flush=True,
                )
                sa_resp = client.chat(
                    _align_builder(paper, skeleton_code, {}, True),
                    temperature=0.1,
                    max_tokens=32768,
                    reasoning_effort=_eff(client, "low"),
                    progress_label=f"skeleton#align{align_round}",
                )
                try:
                    sa_json = extract_json_block(sa_resp["content"])
                except Exception:
                    sa_json = {"overall_verdict": "parse_error"}
                ckpt.data["skeleton_alignment"] = sa_json
                ckpt.save()
                verdict = (
                    sa_json.get("overall_verdict", "unknown")
                    if isinstance(sa_json, dict)
                    else "unknown"
                )
                blocking = (
                    sa_json.get("blocking_issues")
                    if isinstance(sa_json, dict)
                    else None
                )
                print(f"      Pre-proof Skeleton Alignment: {verdict}", flush=True)
                junk_risk = sa_json.get("junk_value_risk") if isinstance(sa_json, dict) else None
                needs_fix = verdict == "misaligned" or bool(blocking) or junk_risk == "detected"
                if not needs_fix or align_round == 2:
                    break
                bad_entries = [
                    e
                    for e in (sa_json.get("entries") or sa_json.get("statement_mapping") or [])
                    if isinstance(e, dict)
                    and (
                        e.get("status") == "gap"
                        or e.get("hypotheses_match") != "exact"
                        or e.get("conclusion_match") != "exact"
                    )
                ]
                align_diag = (
                    "### Pre-Proof Semantic Alignment Audit FAILED (MISALIGNED SKELETON)\n"
                    f"Summary: {sa_json.get('summary', '')}\n"
                    f"Blocking issues: {json.dumps(blocking or [], ensure_ascii=False)}\n"
                    f"Discrepancies:\n```json\n{json.dumps(bad_entries, indent=2, ensure_ascii=False)}\n```\n"
                    "Fix EVERY false or misaligned definition/theorem signature (add any missing hypotheses, "
                    "restore faithful conclusions, keep EXACTLY ONE theorem per `-- <<ITEM:...>>` block) and keep `:= by\n  sorry` stubs."
                )
                print(
                    "      Repairing misaligned skeleton statements before entering Stage B ...",
                    flush=True,
                )
                srep = client.chat(
                    build_skeleton_repair_messages(
                        paper, plan, skeleton_code, align_diag, "", align_round, lib_name=lib_name
                    ),
                    temperature=temperature,
                    max_tokens=32768,
                    reasoning_effort=_eff(client, "medium"),
                    progress_label=f"skeleton#semfix{align_round}",
                )
                cand_skel = ensure_item_markers(extract_code_block(srep["content"], lang="lean"))
                if cand_skel:
                    main_lean_path.write_text(cand_skel.rstrip() + "\n", encoding="utf-8")
                    chk_sem = run_lean_check_file(project_dir, rel_main, allow_sorry=True)
                    if chk_sem.ok and parse_item_slots(cand_skel):
                        skeleton_code = cand_skel
                        ckpt.data["skeleton_code"] = skeleton_code
                        ckpt.save()
                        print(
                            f"      Semantically repaired skeleton typechecked OK in {chk_sem.duration_sec}s!",
                            flush=True,
                        )
                    else:
                        dtxt = format_diagnostics_for_llm(chk_sem, cand_skel)
                        dh, ms = resolve_compiler_unknowns(chk_sem.combined_output)
                        mh = collect_v436_migration_hints(chk_sem.combined_output)
                        srep2 = client.chat(
                            build_skeleton_repair_messages(
                                paper,
                                plan,
                                cand_skel,
                                dtxt,
                                format_grounding_context(dh, ms, migration_notes=mh),
                                align_round,
                                lib_name=lib_name,
                            ),
                            temperature=temperature,
                            max_tokens=32768,
                            reasoning_effort=_eff(client, "medium"),
                            progress_label=f"skeleton#semtypefix{align_round}",
                        )
                        cand_skel2 = ensure_item_markers(
                            extract_code_block(srep2["content"], lang="lean")
                        )
                        if cand_skel2:
                            main_lean_path.write_text(cand_skel2.rstrip() + "\n", encoding="utf-8")
                            chk_sem2 = run_lean_check_file(project_dir, rel_main, allow_sorry=True)
                            if chk_sem2.ok and parse_item_slots(cand_skel2):
                                skeleton_code = cand_skel2
                                ckpt.data["skeleton_code"] = skeleton_code
                                ckpt.save()
                                print(
                                    f"      Semantically repaired skeleton typechecked OK on retry in {chk_sem2.duration_sec}s!",
                                    flush=True,
                                )
                            else:
                                main_lean_path.write_text(
                                    skeleton_code.rstrip() + "\n", encoding="utf-8"
                                )

        slots = parse_item_slots(skeleton_code)
        ckpt.data["skeleton_code"] = skeleton_code
        ckpt.data["current_code"] = skeleton_code
        ckpt.init_items(
            [
                {
                    "id": s.item_id,
                    "decl_name": s.decl_name,
                    "signature_norm": s.signature_norm,
                    "has_sorry": s.has_sorry,
                }
                for s in slots
            ]
        )
        ckpt.set_stage("skeleton_ok", usage=client.usage_summary())
        current_code = skeleton_code

    # ---- Stage B: Per-Lemma Solver with Signature Lock, Fresh Strategy Reset & Checkpointing ----
    plan_by_id = {str(it.get("id")): it for it in (plan.get("items") or [])}
    pending = ckpt.pending_items()
    ckpt.set_stage("proving", usage=client.usage_summary())
    print(
        f"[4/6] Stage B: Per-Lemma Solver ({len(pending)} item(s) to prove, max {max_item_iters} attempts each, strategy reset after {reset_after}) ...",
        flush=True,
    )

    total_attempts = 0
    for idx_item, rec in enumerate(pending, start=1):
        item_id = rec["id"]
        slots_now = parse_item_slots(current_code)
        slot = next((s for s in slots_now if s.item_id == item_id), None)
        if slot is None:
            print(
                f"      [{idx_item}/{len(pending)}] Skipping `{item_id}` (marker not found)",
                flush=True,
            )
            continue

        locked_decl = rec.get("decl_name") or slot.decl_name
        locked_sig = rec.get("signature_norm") or slot.signature_norm
        locked_block = slot.block_text
        plan_item = plan_by_id.get(item_id)

        print(
            f"      [{idx_item}/{len(pending)}] Proving `{item_id}` (`{locked_decl}`) ...",
            flush=True,
        )
        t_item0 = time.monotonic()
        item_tokens = 0
        item_proved = False
        last_err: str | None = None
        error_history: list[str] = []
        strategy_resets = 0
        item_decomposed = False
        best_candidate: str | None = None
        best_diag_count: int = 10**9
        best_diag_text: str = ""
        best_extra_ctx: str = ""
        baseline_code = current_code

        # Attempt 1: fresh proof generation for this single item
        gen_resp = client.chat(
            build_item_prove_messages(
                paper,
                plan_item,
                baseline_code,
                item_id,
                locked_decl,
                locked_block,
                mathlib_context,
                lib_name=lib_name,
            ),
            temperature=temperature,
            max_tokens=32768 if decompose_after > 0 else 32768,
            reasoning_effort=_eff(client, "medium"),
            progress_label=f"{item_id}#1",
            **_truncation_chat_kwargs(client, decompose_after <= 0),
        )
        item_tokens += int(gen_resp.get("call_tokens") or 0)
        last_finish_reason = str(gen_resp.get("finish_reason") or "")
        candidate = extract_code_block(gen_resp["content"], lang="lean")

        for att in range(1, max_item_iters + 1):
            total_attempts += 1
            (scratch_dir / f"item_{item_id}_att{att}.lean").write_text(
                candidate.rstrip() + "\n", encoding="utf-8"
            )
            spliced, splice_issues, bad_imps = splice_item_proof(
                baseline_code,
                item_id,
                candidate,
                locked_decl_name=locked_decl,
                locked_signature_norm=locked_sig,
                enforce_signature_lock=True,
            )

            if splice_issues or spliced is None:
                diag_text = "### Per-Item Validation / Signature Lock Errors\n" + "\n".join(
                    f"- {m}" for m in splice_issues
                )
                last_err = "; ".join(splice_issues)[:300]
                error_history.append(f"Attempt {att} (splice/lock): {last_err}")
                extra_ctx = format_grounding_context([], bad_imps)
                print(
                    f"        [Att {att}/{max_item_iters}] Splice/Lock REJECTED ({len(splice_issues)} issues)",
                    flush=True,
                )
                if att == max_item_iters:
                    break
                if decompose_after > 0 and not item_decomposed and last_finish_reason == "length":
                    item_decomposed = True
                    dec_ok, dec_code, dec_tokens, n_subs = _try_sublemma_decomposition(
                        paper=paper,
                        plan_item=plan_item,
                        project_dir=project_dir,
                        rel_file=rel_main,
                        lib_name=lib_name,
                        baseline_code=baseline_code,
                        item_id=item_id,
                        locked_decl=locked_decl,
                        locked_sig=locked_sig,
                        locked_block=locked_block,
                        error_history=error_history,
                        extra_ctx=extra_ctx or mathlib_context,
                        client=client,
                        scratch_dir=scratch_dir,
                        temperature=temperature,
                        max_sub_iters=max_sub_iters,
                    )
                    item_tokens += dec_tokens
                    if dec_ok:
                        current_code = dec_code
                        item_proved = True
                        elapsed_item = time.monotonic() - t_item0
                        print(
                            f"        [Att {att}/{max_item_iters}] PROVED `{locked_decl}` via Sub-Lemma Decomposition "
                            f"({n_subs} subgoals, {elapsed_item:.1f}s, {item_tokens} tokens)!",
                            flush=True,
                        )
                        ckpt.update_item(
                            item_id,
                            status="proved",
                            attempts=att,
                            duration_sec=elapsed_item,
                            tokens=item_tokens,
                            last_error=None,
                            current_code=current_code,
                            usage=client.usage_summary(),
                            decomposed=True,
                        )
                        break
                use_reset = reset_after > 0 and att == reset_after
                if use_reset:
                    strategy_resets += 1
                    print(
                        f"        [Att {att}/{max_item_iters}] Triggering Fresh Strategy Reset for `{locked_decl}` ...",
                        flush=True,
                    )
                    rep = client.chat(
                        build_item_restart_messages(
                            paper,
                            plan_item,
                            baseline_code,
                            item_id,
                            locked_decl,
                            locked_block,
                            "\n".join(f"- {e}" for e in error_history[-5:]),
                            extra_ctx or mathlib_context,
                            lib_name=lib_name,
                        ),
                        temperature=min(0.45, (temperature or 0.2) + 0.15),
                        max_tokens=32768,
                        reasoning_effort=_eff(client, "high"),
                        progress_label=f"{item_id}#reset{strategy_resets}",
                    )
                else:
                    rep = client.chat(
                        build_item_repair_messages(
                            paper,
                            plan_item,
                            baseline_code,
                            item_id,
                            locked_decl,
                            locked_block,
                            candidate,
                            diag_text,
                            extra_ctx,
                            att,
                            lib_name=lib_name,
                        ),
                        temperature=temperature,
                        max_tokens=32768,
                        reasoning_effort=_eff(client, "medium" if att < 2 else "high"),
                        progress_label=f"{item_id}#rep{att}",
                    )
                item_tokens += int(rep.get("call_tokens") or 0)
                new_cand = extract_code_block(rep["content"], lang="lean")
                if new_cand.strip():
                    candidate = new_cand
                continue

            main_lean_path.write_text(spliced, encoding="utf-8")
            chk = run_lean_check_file(project_dir, rel_main, allow_sorry=True)

            # v0.4.2: Safe Private Auto-Import Recovery in Stage B (0 extra LLM calls!).
            # When Lean reports missing Mathlib tactics (`ring`, `linarith`, ...) or known symbols
            # (`Nat.cast_sum`, `Finset.sum_sub_distrib`, ...), speculatively insert verified private
            # `import Mathlib.*` lines and re-check locally before spending a repair call.
            if not chk.ok:
                spliced, chk, candidate, _ = _run_auto_import_recovery(
                    project_dir=project_dir,
                    rel_file=rel_main,
                    spliced=spliced,
                    chk=chk,
                    candidate=candidate,
                    log_prefix=f"        [Att {att}/{max_item_iters}]",
                )

            if chk.ok:
                current_code = spliced
                item_proved = True
                elapsed_item = time.monotonic() - t_item0
                print(
                    f"        [Att {att}/{max_item_iters}] PROVED `{locked_decl}` in {elapsed_item:.1f}s "
                    f"(lean check {chk.duration_sec}s, {item_tokens} tokens, resets={strategy_resets})!",
                    flush=True,
                )
                ckpt.update_item(
                    item_id,
                    status="proved",
                    attempts=att,
                    duration_sec=elapsed_item,
                    tokens=item_tokens,
                    last_error=None,
                    current_code=current_code,
                    usage=client.usage_summary(),
                )
                break

            diag_text = format_diagnostics_for_llm(chk, spliced)
            decl_hits, mod_suggs = resolve_compiler_unknowns(chk.combined_output)
            mig_hints = collect_v436_migration_hints(chk.combined_output)
            extra_ctx = format_grounding_context(decl_hits, mod_suggs, migration_notes=mig_hints)
            error_diags = [
                d for d in chk.diagnostics
                if str(getattr(d, "severity", "error")).lower() == "error"
            ]
            raw_n_diags = max(len(error_diags) if error_diags else len(chk.diagnostics), 1)
            kernel_timed_out = is_kernel_timeout_diagnostic(chk)
            # Never let a 1-diag kernel timeout (`by decide` heartbeat/recursion dead-end)
            # beat a real structural proof in Regression Guard or block decomposition/reset.
            n_diags = 10_000 if kernel_timed_out else raw_n_diags
            last_err = (
                error_diags[0].message[:300]
                if error_diags
                else (
                    chk.diagnostics[0].message[:300]
                    if chk.diagnostics
                    else chk.combined_output[:300]
                )
            )
            error_history.append(f"Attempt {att} ({n_diags} diags): {last_err}")

            # Best-Candidate Retention: never drift away from a 1-2 error near-converged proof!
            regressed = False
            strictly_improved = (best_diag_count < 10**9) and (n_diags < best_diag_count)
            if n_diags <= best_diag_count:
                best_candidate = candidate
                best_diag_count = n_diags
                best_diag_text = diag_text
                best_extra_ctx = extra_ctx
            else:
                regressed = True

            print(
                f"        [Att {att}/{max_item_iters}] Lean check FAILED "
                f"({len(chk.diagnostics)} diags, best={best_diag_count}, {chk.duration_sec}s; {len(decl_hits)} Mathlib hits)",
                flush=True,
            )
            if att == max_item_iters:
                break

            # v0.5 Sub-Lemma Auto-Decomposition: trigger immediately on length truncation
            # OR when an item stalls for `decompose_after` attempts with >=2 errors.
            use_decompose = (
                decompose_after > 0
                and not item_decomposed
                and (
                    (last_finish_reason == "length" and att >= 1)
                    or (att >= decompose_after and not strictly_improved and best_diag_count >= 2)
                )
            )
            if use_decompose:
                item_decomposed = True
                dec_ok, dec_code, dec_tokens, n_subs = _try_sublemma_decomposition(
                    paper=paper,
                    plan_item=plan_item,
                    project_dir=project_dir,
                    rel_file=rel_main,
                    lib_name=lib_name,
                    baseline_code=baseline_code,
                    item_id=item_id,
                    locked_decl=locked_decl,
                    locked_sig=locked_sig,
                    locked_block=locked_block,
                    error_history=error_history,
                    extra_ctx=extra_ctx or mathlib_context,
                    client=client,
                    scratch_dir=scratch_dir,
                    temperature=temperature,
                    max_sub_iters=max_sub_iters,
                )
                item_tokens += dec_tokens
                if dec_ok:
                    current_code = dec_code
                    item_proved = True
                    elapsed_item = time.monotonic() - t_item0
                    print(
                        f"        [Att {att}/{max_item_iters}] PROVED `{locked_decl}` via Sub-Lemma Decomposition "
                        f"({n_subs} subgoals, {elapsed_item:.1f}s, {item_tokens} tokens)!",
                        flush=True,
                    )
                    ckpt.update_item(
                        item_id,
                        status="proved",
                        attempts=att,
                        duration_sec=elapsed_item,
                        tokens=item_tokens,
                        last_error=None,
                        current_code=current_code,
                        usage=client.usage_summary(),
                        decomposed=True,
                    )
                    break

            use_reset = should_trigger_strategy_reset(
                att=att,
                reset_after=reset_after,
                strategy_resets=strategy_resets,
                best_diag_count=best_diag_count,
                reset_min_diags=reset_min_diags,
                strictly_improved=strictly_improved,
            )
            if use_reset:
                strategy_resets += 1
                # Reset best-candidate baseline for the new strategy
                best_candidate = None
                best_diag_count = 10**9
                print(
                    f"        [Att {att}/{max_item_iters}] Triggering Fresh Strategy Reset for `{locked_decl}` ...",
                    flush=True,
                )
                rep = client.chat(
                    build_item_restart_messages(
                        paper,
                        plan_item,
                        baseline_code,
                        item_id,
                        locked_decl,
                        locked_block,
                        "\n".join(f"- {e}" for e in error_history[-5:]),
                        extra_ctx or mathlib_context,
                        lib_name=lib_name,
                    ),
                    temperature=min(0.45, (temperature or 0.2) + 0.15),
                    max_tokens=32768,
                    reasoning_effort=_eff(client, "high"),
                    progress_label=f"{item_id}#reset{strategy_resets}",
                )
            else:
                if regressed and best_candidate is not None:
                    repair_cand = best_candidate
                    repair_diag = (
                        f"### Regression Guard: Your previous edit regressed from {best_diag_count} to {n_diags} diagnostic(s) "
                        f"(failed edit error: {last_err}). Reverted to your BEST {best_diag_count}-diagnostic candidate below — "
                        f"make a minimal surgical fix ONLY for the remaining diagnostic(s)!\n\n"
                        + best_diag_text
                    )
                    repair_ctx = best_extra_ctx or extra_ctx
                    print(
                        f"        [Att {att}/{max_item_iters}] Regression guard: reverting repair base to best {best_diag_count}-diag candidate.",
                        flush=True,
                    )
                else:
                    repair_cand = candidate
                    repair_diag = diag_text
                    repair_ctx = extra_ctx
                rep = client.chat(
                    build_item_repair_messages(
                        paper,
                        plan_item,
                        baseline_code,
                        item_id,
                        locked_decl,
                        locked_block,
                        repair_cand,
                        repair_diag,
                        repair_ctx,
                        att,
                        lib_name=lib_name,
                    ),
                    temperature=temperature,
                    max_tokens=32768,
                    reasoning_effort=_eff(client, "medium" if att < 2 else "high"),
                    progress_label=f"{item_id}#rep{att}",
                )
            item_tokens += int(rep.get("call_tokens") or 0)
            last_finish_reason = str(rep.get("finish_reason") or "")
            new_cand = extract_code_block(rep["content"], lang="lean")
            if new_cand.strip():
                candidate = new_cand

        if not item_proved:
            main_lean_path.write_text(baseline_code, encoding="utf-8")
            elapsed_item = time.monotonic() - t_item0
            print(
                f"        FAILED `{locked_decl}` after {max_item_iters} attempts; "
                f"keeping stub & checkpointing (run with `--resume` to retry only unfinished items).",
                flush=True,
            )
            ckpt.update_item(
                item_id,
                status="failed",
                attempts=max_item_iters,
                duration_sec=elapsed_item,
                tokens=item_tokens,
                last_error=last_err,
                current_code=baseline_code,
                usage=client.usage_summary(),
            )

    # ---- Stage C: Final Clean Assembly, Strict-Warning Auto-Polish & Kernel Axiom Gate ----
    counts = ckpt.summary_counts()
    print(
        f"      Stage B summary: {counts['proved']}/{counts['total']} proved, {counts['failed']} failed.",
        flush=True,
    )
    locked_sigs = [
        (str(it.get("decl_name") or ""), str(it.get("signature_norm") or ""))
        for it in (ckpt.data.get("items") or [])
        if it.get("decl_name")
    ]

    if counts["failed"] == 0 and counts["pending"] == 0:
        final_code = strip_item_markers(current_code)
        main_lean_path.write_text(final_code, encoding="utf-8")
        print(
            "      Stage C: Running final strict `lake build --no-ansi` + `-DwarningAsError=true` + kernel axiom audit ...",
            flush=True,
        )
        build_res = run_lake_build(project_dir, lib_name=lib_name)

        # Stage C Strict-Warning Auto-Polish (if strict mode flags lingering warnings/errors)
        polish_att = 0
        while not build_res.ok and polish_att < max_polish_iters:
            polish_att += 1
            print(
                f"      Stage C: Strict build failed; running Signature-Locked Auto-Polish ({polish_att}/{max_polish_iters}) ...",
                flush=True,
            )
            diag_text = format_diagnostics_for_llm(build_res, final_code)
            dh, ms = resolve_compiler_unknowns(build_res.combined_output)
            mh = collect_v436_migration_hints(build_res.combined_output)
            prep = client.chat(
                build_strict_polish_messages(
                    paper,
                    final_code,
                    diag_text,
                    format_grounding_context(dh, ms, migration_notes=mh),
                    locked_sigs,
                    polish_att,
                    lib_name=lib_name,
                ),
                temperature=temperature,
                max_tokens=32768,
                reasoning_effort=_eff(client, "medium"),
                progress_label=f"stageC#polish{polish_att}",
            )
            cand_final = strip_item_markers(extract_code_block(prep["content"], lang="lean"))
            if not cand_final.strip():
                break
            pf_issues, _ = static_preflight_check(cand_final, allow_sorry=False)
            sig_issues = verify_locked_signatures_in_file(cand_final, locked_sigs)
            if pf_issues or sig_issues:
                print(
                    f"      Stage C polish rejected by preflight/Signature Lock: {(pf_issues + sig_issues)[:2]}",
                    flush=True,
                )
                break
            (scratch_dir / f"stageC_polish_{polish_att}.lean").write_text(
                cand_final.rstrip() + "\n", encoding="utf-8"
            )
            main_lean_path.write_text(cand_final.rstrip() + "\n", encoding="utf-8")
            cand_build = run_lake_build(project_dir, lib_name=lib_name)
            if cand_build.ok:
                final_code = cand_final.rstrip() + "\n"
                build_res = cand_build
                print(f"      Stage C polish SUCCEEDED in {build_res.duration_sec}s!", flush=True)
                break
            # Keep trying polish from cand_final only if it didn't regress severely
            final_code = cand_final.rstrip() + "\n"
            build_res = cand_build

        audit = run_compliance_audit(project_dir, skip_build=build_res.ok)
        if not build_res.ok:
            audit["passed"] = False
            audit["strict_direct_output"] = build_res.strict_direct_output

        # Stage C Official Linter Auto-Polish (if build & KernelCheck passed, only Batteries runLinter failed)
        lint_att = 0
        last_lint_build_err = ""
        while (
            build_res.ok
            and (audit.get("axiom_audit") or {}).get("ok")
            and not (audit.get("linter_audit") or {}).get("ok", True)
            and lint_att < max_polish_iters
        ):
            lint_att += 1
            lint_issues = (audit.get("linter_audit") or {}).get("issues") or []
            if not lint_issues:
                break
            use_targeted_patch = len(final_code) > 16000
            mode_tag = "targeted-patch" if use_targeted_patch else "full-file"
            print(
                f"      Stage C: Official Linter flagged {len(lint_issues)} issue(s); "
                f"running Signature-Locked Linter Auto-Polish ({lint_att}/{max_polish_iters}, {mode_tag}) ...",
                flush=True,
            )
            lint_diag = (
                "### Official Lean/Batteries `runLinter` Issues (ALL must be fixed without altering any locked theorem signature!)\n"
                + "\n".join(
                    f"- [{li.get('linter')}] `{li.get('declaration')}`: {li.get('message')}"
                    for li in lint_issues[:30]
                )
                + "\n\nRules:\n"
                "- For `docBlame`: add a concise `/-- ... -/` docstring directly above the flagged `def`/structure field.\n"
                "- For `defsWithUnderscore`: rename the `def` to `lowerCamelCase` (updating all call sites, never altering locked theorem statements if avoidable).\n"
                "- For `unusedArguments`: remove unused parameters/typeclass binders from private helpers or definitions (be careful not to remove binders still needed by `Decidable` instances or downstream explicit arguments; if a downstream proof breaks after removing a binder, adjust or keep only what is actually used).\n"
            )
            if last_lint_build_err:
                lint_diag += f"\n### Previous Patch Build Error (fix this cleanly!)\n{last_lint_build_err[:1500]}\n"

            if use_targeted_patch:
                ctx_snippets = _extract_lint_context_snippets(final_code, lint_issues)
                patch_msgs = [
                    {
                        "role": "system",
                        "content": (
                            "You are a Lean 4.36 linter repair assistant. Return ONLY a JSON block of minimal, "
                            "exact verbatim string edits (`{\"edits\": [{\"target\": \"...\", \"replacement\": \"...\"}]}`) "
                            "that resolve every flagged `runLinter` issue without altering any locked theorem signature."
                        ),
                    },
                    {
                        "role": "user",
                        "content": (
                            f"{lint_diag}\n### Relevant Verbatim Excerpts from `{lib_name}/Main.lean`\n"
                            f"{ctx_snippets}\n\n"
                            "Return ONLY a ```json ... ``` object with key `edits`, where each item has verbatim "
                            "`target` (unique substring of the file) and `replacement`."
                        ),
                    },
                ]
                prep = client.chat(
                    patch_msgs,
                    temperature=temperature,
                    max_tokens=16384,
                    reasoning_effort=_eff(client, "low"),
                    progress_label=f"stageC#lint_patch{lint_att}",
                )
                try:
                    patch_obj = extract_json_block(prep["content"])
                    edits = patch_obj.get("edits") if isinstance(patch_obj, dict) else None
                    if not isinstance(edits, list):
                        raise ValueError("JSON object missing `edits` list")
                except Exception as exc:
                    print(f"      Stage C targeted lint patch parse failed: {exc}", flush=True)
                    last_lint_build_err = f"JSON parse error: {exc}"
                    continue
                cand_final, patch_errs = _apply_targeted_lint_edits(final_code, edits)
                if not cand_final:
                    print(f"      Stage C targeted lint patch rejected: {patch_errs[:2]}", flush=True)
                    last_lint_build_err = "; ".join(patch_errs[:3])
                    continue
            else:
                prep = client.chat(
                    build_strict_polish_messages(
                        paper,
                        final_code,
                        lint_diag,
                        "",
                        locked_sigs,
                        lint_att,
                        lib_name=lib_name,
                    ),
                    temperature=temperature,
                    max_tokens=32768,
                    reasoning_effort=_eff(client, "medium"),
                    progress_label=f"stageC#lint{lint_att}",
                )
                cand_final = strip_item_markers(extract_code_block(prep["content"], lang="lean"))
                if not cand_final.strip():
                    break

            pf_issues, _ = static_preflight_check(cand_final, allow_sorry=False)
            sig_issues = verify_locked_signatures_in_file(cand_final, locked_sigs)
            if pf_issues or sig_issues:
                print(
                    f"      Stage C linter polish rejected by preflight/Signature Lock: {(pf_issues + sig_issues)[:2]}",
                    flush=True,
                )
                last_lint_build_err = "; ".join((pf_issues + sig_issues)[:3])
                continue
            main_lean_path.write_text(cand_final.rstrip() + "\n", encoding="utf-8")
            cand_build = run_lake_build(project_dir, lib_name=lib_name)
            if not cand_build.ok:
                main_lean_path.write_text(final_code, encoding="utf-8")
                last_lint_build_err = (cand_build.error_summary or cand_build.stderr or cand_build.stdout)[:1500]
                print(f"      Stage C linter patch failed lake build; retrying with compiler error.", flush=True)
                continue
            cand_audit = run_compliance_audit(project_dir, skip_build=True)
            if cand_audit.get("passed"):
                final_code = cand_final.rstrip() + "\n"
                build_res = cand_build
                audit = cand_audit
                print(f"      Stage C linter polish SUCCEEDED (0 linter issues)!", flush=True)
                break
            # Keep improved candidate if issue count strictly decreased
            old_n = len(lint_issues)
            new_n = len((cand_audit.get("linter_audit") or {}).get("issues") or [])
            if new_n < old_n:
                final_code = cand_final.rstrip() + "\n"
                build_res = cand_build
                audit = cand_audit
                last_lint_build_err = ""
            else:
                main_lean_path.write_text(final_code, encoding="utf-8")
                break
        current_code = final_code
        ckpt.data["current_code"] = final_code
        ckpt.set_stage("audited" if audit.get("passed") else "proving", usage=client.usage_summary())
    else:
        main_lean_path.write_text(current_code, encoding="utf-8")
        audit = run_compliance_audit(project_dir, skip_build=False)

    return plan, current_code, audit, list(ckpt.data.get("items") or []), total_attempts
