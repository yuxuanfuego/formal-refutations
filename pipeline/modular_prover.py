"""v0.5 Multi-File Modular Staged Lean 4 Proving Engine (Defs.lean -> Lemmas.lean -> Main.lean).

Aligned with Google DeepMind `formal-papers` multi-module architecture:
  1. `Defs.lean`   : shared definitions, structures, predicates, and `nonvacuity_witness`
                     (compiled once to `.olean` via `lake build <Lib>.Defs`).
  2. `Lemmas.lean` : supporting lemmas & propositions (`public import <Lib>.Defs`),
                     proved per-item with Signature Lock, safe auto-imports, dynamic Mathlib index,
                     and Sub-Lemma Auto-Decomposition, then compiled to `.olean` (`lake build <Lib>.Lemmas`).
  3. `Main.lean`   : main theorems & corollaries (`public import <Lib>.Defs`, `public import <Lib>.Lemmas`),
                     keeping Stage B context compact and incremental builds fast.
  4. `<Lib>.lean`  : umbrella module publicly re-exporting all leaf modules.
"""

from __future__ import annotations

import json
import time
from pathlib import Path
from typing import Any

from pipeline.checkpoint import CheckpointManager
from pipeline.ingest import IngestedPaper
from pipeline.lean_runner import (
    format_diagnostics_for_llm,
    run_compliance_audit,
    run_lake_build,
    run_lake_build_target,
    run_lean_check_file,
    scaffold_paper_project,
    static_preflight_check,
)
from pipeline.llm_client import MiniMaxClient, extract_code_block, extract_json_block
from pipeline.mathlib_search import (
    collect_v436_migration_hints,
    format_grounding_context,
    resolve_compiler_unknowns,
    search_mathlib_decls,
)
from pipeline.prompts import (
    build_item_prove_messages,
    build_item_repair_messages,
    build_item_restart_messages,
    build_modular_defs_skeleton_messages,
    build_modular_section_skeleton_messages,
    build_plan_messages,
    build_skeleton_repair_messages,
    strip_lean_for_blind_backtranslation,
)
from pipeline.skeleton import (
    ensure_item_markers,
    parse_item_slots,
    splice_item_proof,
    strip_item_markers,
)
from pipeline.staged_prover import (
    _eff,
    _run_auto_import_recovery,
    _try_sublemma_decomposition,
)


def plan_module_partition(
    plan: dict[str, Any],
    *,
    lib_name: str = "Paper",
) -> list[dict[str, Any]]:
    """Partition `plan["items"]` into ordered Lean 4 modules: Defs -> (Lemmas) -> Main."""
    items = list(plan.get("items") or [])
    def_kinds = {"definition", "structure", "notation", "class", "inductive", "abbrev"}
    lemma_kinds = {"lemma", "proposition", "claim", "fact"}

    def_items: list[dict[str, Any]] = []
    lemma_items: list[dict[str, Any]] = []
    main_items: list[dict[str, Any]] = []

    for it in items:
        kind = str(it.get("kind") or "").lower().strip()
        if kind in def_kinds:
            def_items.append(it)
        elif kind in lemma_kinds:
            lemma_items.append(it)
        else:
            main_items.append(it)

    # Guarantee Main always has at least one theorem-like item (if everything was labeled `lemma`, move last to Main)
    if not main_items and lemma_items:
        main_items.append(lemma_items.pop())

    modules: list[dict[str, Any]] = [
        {
            "short": "Defs",
            "module": f"{lib_name}.Defs",
            "rel_path": f"{lib_name}/Defs.lean",
            "upstream": [],
            "items": def_items,
            "has_proof_slots": False,
        }
    ]
    upstream = [f"{lib_name}.Defs"]
    if lemma_items:
        modules.append(
            {
                "short": "Lemmas",
                "module": f"{lib_name}.Lemmas",
                "rel_path": f"{lib_name}/Lemmas.lean",
                "upstream": list(upstream),
                "items": lemma_items,
                "has_proof_slots": True,
            }
        )
        upstream.append(f"{lib_name}.Lemmas")

    modules.append(
        {
            "short": "Main",
            "module": f"{lib_name}.Main",
            "rel_path": f"{lib_name}/Main.lean",
            "upstream": list(upstream),
            "items": main_items,
            "has_proof_slots": True,
        }
    )
    return modules


def write_modular_umbrella(
    project_dir: Path,
    lib_name: str,
    leaf_modules: list[str],
) -> Path:
    """Write umbrella `<Lib>.lean` publicly re-exporting all generated leaf modules."""
    umbrella = project_dir / f"{lib_name}.lean"
    lines = ["module", ""] + [f"public import {m}" for m in leaf_modules]
    umbrella.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return umbrella


def _generate_and_check_module_file(
    *,
    paper: IngestedPaper,
    plan: dict[str, Any],
    project_dir: Path,
    rel_path: str,
    lib_name: str,
    init_messages: list[dict[str, str]],
    allow_sorry: bool,
    client: MiniMaxClient,
    scratch_dir: Path,
    tag: str,
    max_iters: int,
    temperature: float | None,
) -> str:
    """Generate and repair a single Lean 4 module file (Defs.lean or a section skeleton)."""
    file_path = project_dir / rel_path
    file_path.parent.mkdir(parents=True, exist_ok=True)

    resp = client.chat(
        init_messages,
        temperature=temperature,
        max_tokens=32768,
        reasoning_effort=_eff(client, "medium"),
        progress_label=f"{tag}#init",
    )
    code = extract_code_block(resp["content"], lang="lean")
    if allow_sorry:
        code = ensure_item_markers(code)

    for it in range(1, max_iters + 1):
        (scratch_dir / f"{tag}_iter_{it}.lean").write_text(code.rstrip() + "\n", encoding="utf-8")
        pf_issues, bad_imps = static_preflight_check(
            code, allow_sorry=allow_sorry, require_module=True, check_def_naming=True
        )
        if pf_issues:
            diag_text = "### Preflight Issues\n" + "\n".join(f"- {m}" for m in pf_issues)
            extra_ctx = format_grounding_context([], bad_imps)
            print(f"      [{tag} {it}/{max_iters}] Preflight FAILED ({len(pf_issues)} issues)", flush=True)
        else:
            file_path.write_text(code.rstrip() + "\n", encoding="utf-8")
            chk = run_lean_check_file(project_dir, rel_path, allow_sorry=allow_sorry)
            if not chk.ok and allow_sorry:
                code, chk, _, _ = _run_auto_import_recovery(
                    project_dir=project_dir,
                    rel_file=rel_path,
                    spliced=code,
                    chk=chk,
                    candidate=code,
                    log_prefix=f"      [{tag} {it}/{max_iters}]",
                )
            if chk.ok:
                print(f"      [{tag} {it}/{max_iters}] Typechecked OK in {chk.duration_sec}s.", flush=True)
                return code
            diag_text = format_diagnostics_for_llm(chk, code)
            dh, ms = resolve_compiler_unknowns(chk.combined_output)
            mh = collect_v436_migration_hints(chk.combined_output)
            extra_ctx = format_grounding_context(dh, ms, migration_notes=mh)
            print(
                f"      [{tag} {it}/{max_iters}] Typecheck FAILED ({len(chk.diagnostics)} diags, {chk.duration_sec}s; {len(dh)} hits)",
                flush=True,
            )

        if it == max_iters:
            raise RuntimeError(f"Modular file `{rel_path}` failed to typecheck after {max_iters} iterations.")

        rep = client.chat(
            build_skeleton_repair_messages(
                paper, plan, code, diag_text, extra_ctx, it, lib_name=lib_name
            ),
            temperature=temperature,
            max_tokens=32768,
            reasoning_effort=_eff(client, "medium"),
            progress_label=f"{tag}#rep{it}",
        )
        cand = extract_code_block(rep["content"], lang="lean")
        if allow_sorry:
            cand = ensure_item_markers(cand)
        if cand.strip():
            code = cand

    return code


def run_modular_staged_prover(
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
    max_sub_iters: int = 3,
    temperature: float | None = 0.2,
    precomputed_plan: dict[str, Any] | None = None,
) -> tuple[dict[str, Any], str, dict[str, Any], list[dict[str, Any]], int]:
    """Run v0.5 Multi-File Modular Staged Prover (`Defs.lean` -> `Lemmas.lean` -> `Main.lean`)."""
    scratch_dir = project_dir / ".source"
    scratch_dir.mkdir(parents=True, exist_ok=True)

    # 1. Plan & Mathlib grounding
    if precomputed_plan is not None:
        plan = precomputed_plan
        queries = [str(q) for q in (plan.get("mathlib_queries") or [])][:12]
        mathlib_context = format_grounding_context(search_mathlib_decls(queries, limit_per_query=6))
    elif resume and ckpt.data.get("plan"):
        plan = ckpt.data["plan"]
        mathlib_context = ckpt.data.get("mathlib_context") or ""
    else:
        print(f"[2/6] Planning modular formalization DAG with {client.model} ...", flush=True)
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
        queries = [str(q) for q in (plan.get("mathlib_queries") or [])][:12]
        mathlib_context = format_grounding_context(search_mathlib_decls(queries, limit_per_query=6))
        (scratch_dir / "plan.json").write_text(
            json.dumps(plan, indent=2, ensure_ascii=False), encoding="utf-8"
        )
        ckpt.set_plan(plan, mathlib_context, client.usage_summary())

    scaffold_paper_project(project_dir, paper.paper_id, lib_name=lib_name, force=force)
    # Remove unused default empty Main.lean until generated
    modules_spec = plan_module_partition(plan, lib_name=lib_name)
    leaf_mod_names = [m["module"] for m in modules_spec]
    print(
        f"[3/6] Stage A (Modular): Partitioned into {len(modules_spec)} modules: "
        + " -> ".join(m["rel_path"] for m in modules_spec),
        flush=True,
    )

    # 2. Generate & compile Defs.lean ONCE into .olean!
    defs_spec = modules_spec[0]
    defs_code = _generate_and_check_module_file(
        paper=paper,
        plan=plan,
        project_dir=project_dir,
        rel_path=defs_spec["rel_path"],
        lib_name=lib_name,
        init_messages=build_modular_defs_skeleton_messages(
            paper, plan, defs_spec["items"], mathlib_context, lib_name=lib_name
        ),
        allow_sorry=False,
        client=client,
        scratch_dir=scratch_dir,
        tag="mod_Defs",
        max_iters=max_skeleton_iters,
        temperature=temperature,
    )
    (project_dir / defs_spec["rel_path"]).write_text(defs_code.rstrip() + "\n", encoding="utf-8")
    b_defs = run_lake_build_target(project_dir, defs_spec["module"])
    if not b_defs.ok:
        raise RuntimeError(f"Incremental `lake build {defs_spec['module']}` failed:\n{b_defs.combined_output[:2000]}")
    print(f"      Compiled `{defs_spec['module']}` (.olean cached in {b_defs.duration_sec}s)!", flush=True)

    module_codes: dict[str, str] = {defs_spec["rel_path"]: defs_code}
    plan_by_id = {str(it.get("id")): it for it in (plan.get("items") or [])}
    all_item_records: list[dict[str, Any]] = []
    total_attempts = 0
    all_proved = True

    # 3. For each proof module (Lemmas.lean -> Main.lean): generate skeleton, prove items incrementally, cache .olean!
    for spec in modules_spec[1:]:
        rel_path = spec["rel_path"]
        mod_short = spec["short"]
        mod_full = spec["module"]
        file_path = project_dir / rel_path

        # Compact upstream signatures view (Defs verbatim + proof-omitted signatures of earlier proof modules)
        upstream_chunks = [f"-- === {defs_spec['rel_path']} ===\n{defs_code}"]
        for prev_rel, prev_code in module_codes.items():
            if prev_rel == defs_spec["rel_path"]:
                continue
            upstream_chunks.append(
                f"-- === {prev_rel} (signatures) ===\n{strip_lean_for_blind_backtranslation(prev_code)}"
            )
        upstream_ctx = "\n\n".join(upstream_chunks)

        skel_code = _generate_and_check_module_file(
            paper=paper,
            plan=plan,
            project_dir=project_dir,
            rel_path=rel_path,
            lib_name=lib_name,
            init_messages=build_modular_section_skeleton_messages(
                paper,
                plan,
                mod_short,
                spec["upstream"],
                upstream_ctx,
                spec["items"],
                mathlib_context,
                lib_name=lib_name,
            ),
            allow_sorry=True,
            client=client,
            scratch_dir=scratch_dir,
            tag=f"mod_{mod_short}",
            max_iters=max_skeleton_iters,
            temperature=temperature,
        )

        slots = [s for s in parse_item_slots(skel_code) if s.has_sorry]
        current_mod_code = skel_code
        print(
            f"[4/6] Stage B ({rel_path}): Proving {len(slots)} item(s) incrementally ...",
            flush=True,
        )

        for idx_item, slot in enumerate(slots, start=1):
            item_id = slot.item_id
            locked_decl = slot.decl_name
            locked_sig = slot.signature_norm
            locked_block = slot.block_text
            plan_item = plan_by_id.get(item_id)

            t_item0 = time.monotonic()
            item_tokens = 0
            item_proved = False
            item_decomposed = False
            last_err: str | None = None
            error_history: list[str] = []
            strategy_resets = 0
            best_candidate: str | None = None
            best_diag_count = 10**9
            best_diag_text = ""
            best_extra_ctx = ""
            baseline_code = current_mod_code

            gen_resp = client.chat(
                build_item_prove_messages(
                    paper,
                    plan_item,
                    baseline_code,
                    item_id,
                    locked_decl,
                    locked_block,
                    mathlib_context + "\n\n### Upstream Module Signatures\n```lean\n" + upstream_ctx[:6000] + "\n```",
                    lib_name=lib_name,
                ),
                temperature=temperature,
                max_tokens=32768,
                reasoning_effort=_eff(client, "medium"),
                progress_label=f"{mod_short}:{item_id}#1",
            )
            item_tokens += int(gen_resp.get("call_tokens") or 0)
            last_finish_reason = str(gen_resp.get("finish_reason") or "")
            candidate = extract_code_block(gen_resp["content"], lang="lean")

            for att in range(1, max_item_iters + 1):
                total_attempts += 1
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
                    if att == max_item_iters:
                        break
                    if decompose_after > 0 and not item_decomposed and last_finish_reason == "length":
                        item_decomposed = True
                        dec_ok, dec_code, dec_tokens, _ = _try_sublemma_decomposition(
                            paper=paper,
                            plan_item=plan_item,
                            project_dir=project_dir,
                            rel_file=rel_path,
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
                            current_mod_code = dec_code
                            item_proved = True
                            break
                    rep = client.chat(
                        build_item_repair_messages(
                            paper, plan_item, baseline_code, item_id, locked_decl,
                            locked_block, candidate, diag_text, extra_ctx, att, lib_name=lib_name,
                        ),
                        temperature=temperature,
                        max_tokens=32768,
                        reasoning_effort=_eff(client, "medium"),
                        progress_label=f"{mod_short}:{item_id}#rep{att}",
                    )
                    item_tokens += int(rep.get("call_tokens") or 0)
                    last_finish_reason = str(rep.get("finish_reason") or "")
                    nc = extract_code_block(rep["content"], lang="lean")
                    if nc.strip():
                        candidate = nc
                    continue

                file_path.write_text(spliced, encoding="utf-8")
                chk = run_lean_check_file(project_dir, rel_path, allow_sorry=True)
                if not chk.ok:
                    spliced, chk, candidate, _ = _run_auto_import_recovery(
                        project_dir=project_dir,
                        rel_file=rel_path,
                        spliced=spliced,
                        chk=chk,
                        candidate=candidate,
                        log_prefix=f"        [{mod_short}:{item_id} Att {att}/{max_item_iters}]",
                    )

                if chk.ok:
                    current_mod_code = spliced
                    item_proved = True
                    print(
                        f"        [{mod_short} {idx_item}/{len(slots)}] PROVED `{locked_decl}` (Att {att}/{max_item_iters}, {chk.duration_sec}s)!",
                        flush=True,
                    )
                    break

                diag_text = format_diagnostics_for_llm(chk, spliced)
                dh, ms = resolve_compiler_unknowns(chk.combined_output)
                mh = collect_v436_migration_hints(chk.combined_output)
                extra_ctx = format_grounding_context(dh, ms, migration_notes=mh)
                n_diags = max(len(chk.diagnostics), 1)
                last_err = chk.diagnostics[0].message[:300] if chk.diagnostics else chk.combined_output[:300]
                error_history.append(f"Attempt {att} ({n_diags} diags): {last_err}")

                regressed = False
                if n_diags <= best_diag_count:
                    best_candidate = candidate
                    best_diag_count = n_diags
                    best_diag_text = diag_text
                    best_extra_ctx = extra_ctx
                else:
                    regressed = True

                if att == max_item_iters:
                    break

                # Sub-lemma decomposition trigger inside modular prover
                if decompose_after > 0 and not item_decomposed and (
                    (last_finish_reason == "length" and att >= 1)
                    or (att == decompose_after and best_diag_count >= 2)
                ):
                    item_decomposed = True
                    dec_ok, dec_code, dec_tokens, _ = _try_sublemma_decomposition(
                        paper=paper,
                        plan_item=plan_item,
                        project_dir=project_dir,
                        rel_file=rel_path,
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
                        current_mod_code = dec_code
                        item_proved = True
                        break

                use_reset = reset_after > 0 and att == reset_after and best_diag_count >= reset_min_diags
                if use_reset:
                    strategy_resets += 1
                    best_candidate = None
                    best_diag_count = 10**9
                    rep = client.chat(
                        build_item_restart_messages(
                            paper, plan_item, baseline_code, item_id, locked_decl, locked_block,
                            "\n".join(f"- {e}" for e in error_history[-5:]),
                            extra_ctx or mathlib_context, lib_name=lib_name,
                        ),
                        temperature=min(0.45, (temperature or 0.2) + 0.15),
                        max_tokens=32768,
                        reasoning_effort=_eff(client, "high"),
                        progress_label=f"{mod_short}:{item_id}#reset{strategy_resets}",
                    )
                else:
                    rcand = best_candidate if (regressed and best_candidate is not None) else candidate
                    rdiag = best_diag_text if (regressed and best_candidate is not None) else diag_text
                    rctx = best_extra_ctx if (regressed and best_candidate is not None) else extra_ctx
                    rep = client.chat(
                        build_item_repair_messages(
                            paper, plan_item, baseline_code, item_id, locked_decl,
                            locked_block, rcand, rdiag, rctx, att, lib_name=lib_name,
                        ),
                        temperature=temperature,
                        max_tokens=32768,
                        reasoning_effort=_eff(client, "medium" if att < 2 else "high"),
                        progress_label=f"{mod_short}:{item_id}#rep{att}",
                    )
                item_tokens += int(rep.get("call_tokens") or 0)
                last_finish_reason = str(rep.get("finish_reason") or "")
                nc = extract_code_block(rep["content"], lang="lean")
                if nc.strip():
                    candidate = nc

            if not item_proved:
                all_proved = False
                file_path.write_text(baseline_code, encoding="utf-8")

            all_item_records.append(
                {
                    "id": item_id,
                    "module": mod_full,
                    "decl_name": locked_decl,
                    "signature_norm": locked_sig,
                    "status": "proved" if item_proved else "failed",
                    "attempts": max_item_iters if not item_proved else att,
                    "duration_sec": round(time.monotonic() - t_item0, 2),
                    "tokens": item_tokens,
                    "decomposed": item_decomposed and item_proved,
                    "last_error": None if item_proved else last_err,
                }
            )

        clean_mod_code = strip_item_markers(current_mod_code)
        file_path.write_text(clean_mod_code, encoding="utf-8")
        module_codes[rel_path] = clean_mod_code

        # Incrementally compile this finished leaf module into `.olean` before starting downstream modules!
        if all(r["status"] == "proved" for r in all_item_records if r["module"] == mod_full):
            b_mod = run_lake_build_target(project_dir, mod_full)
            if b_mod.ok:
                print(
                    f"      Compiled `{mod_full}` (.olean cached in {b_mod.duration_sec}s)!",
                    flush=True,
                )

    # 4. Write umbrella `<Lib>.lean` & run Stage C full strict build + compliance audit
    write_modular_umbrella(project_dir, lib_name, leaf_mod_names)
    combined_code = "\n\n".join(
        f"-- ================= {rel} =================\n{code}"
        for rel, code in module_codes.items()
    )

    if all_proved:
        build_res = run_lake_build(project_dir, lib_name=lib_name)
        audit = run_compliance_audit(project_dir, skip_build=build_res.ok)
        if not build_res.ok:
            audit["passed"] = False
            audit["strict_direct_output"] = build_res.strict_direct_output
    else:
        audit = run_compliance_audit(project_dir, skip_build=False)
        audit["passed"] = False

    audit["modules"] = leaf_mod_names
    return plan, combined_code, audit, all_item_records, total_attempts
