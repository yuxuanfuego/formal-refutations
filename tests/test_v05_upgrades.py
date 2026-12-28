"""Unit and real Lean 4 integration tests for v0.5 Architecture Upgrades:
  1. Sub-Lemma Auto-Decomposition (including truncated `finish_reason == "length"` trigger)
  2. Dynamic Local Mathlib v4.36.0 Symbol & Type-Signature Search
  3. Multi-File Modular Generation (`Defs.lean` -> `Lemmas.lean` -> `Main.lean` + umbrella `Paper.lean`)
  4. Upgraded QA: Official Lean/Batteries `runLinter` (`Batteries.Tactic.Lint`) + 2-Stage Blind Back-Translation
"""

from __future__ import annotations

import json
import subprocess
import tempfile
import time
import unittest
from pathlib import Path
from typing import Any

from pipeline.checkpoint import CheckpointManager
from pipeline.ingest import IngestedPaper
from pipeline.lean_runner import REPO_ROOT, run_lake_build, scaffold_paper_project
from pipeline.llm_client import extract_code_block
from pipeline.mathlib_search import (
    DEFAULT_MATHLIB_DIR,
    get_mathlib_index,
    resolve_compiler_unknowns,
)
from pipeline.modular_prover import plan_module_partition, run_modular_staged_prover
from pipeline.prompts import strip_lean_for_blind_backtranslation
from pipeline.skeleton import (
    ensure_sub_markers,
    parse_sub_slots,
    splice_sub_proof,
    strip_sub_markers,
)
from pipeline.staged_prover import run_staged_prover
from pipeline.verify_paper import run_blind_backtranslation_audit
from scripts.audit_lean import make_lean_env, run_linter_audit


class _ScriptedMockClient:
    """Mock MiniMaxClient supporting custom `(content, finish_reason)` tuples for offline tests."""

    def __init__(self, responses: list[str | tuple[str, str]]) -> None:
        self.model = "mock-minimax-m4"
        self.reasoning_effort = None
        self._responses = list(responses)
        self.calls: list[dict[str, Any]] = []

    def chat(
        self,
        messages: list[dict[str, str]],
        *,
        temperature: float | None = 0.2,
        max_tokens: int = 8192,
        reasoning_effort: str | None = None,
        progress_label: str = "",
    ) -> dict[str, Any]:
        if not self._responses:
            raise AssertionError(f"Mock client ran out of scripted responses at label={progress_label!r}")
        raw = self._responses.pop(0)
        if isinstance(raw, tuple):
            content, finish_reason = raw
        else:
            content, finish_reason = raw, "stop"
        self.calls.append(
            {
                "progress_label": progress_label,
                "reasoning_effort": reasoning_effort,
                "messages": messages,
                "user_content": messages[-1]["content"],
                "all_text": "\n".join(m.get("content", "") for m in messages),
            }
        )
        return {"content": content, "call_tokens": 120, "finish_reason": finish_reason}

    def usage_summary(self) -> dict[str, int]:
        n = len(self.calls)
        return {
            "calls": n,
            "prompt_tokens": n * 60,
            "completion_tokens": n * 60,
            "reasoning_tokens": 0,
            "total_tokens": n * 120,
        }

    def restore_usage(self, usage: dict[str, int] | None) -> None:
        pass


class TestV05DynamicMathlibIndex(unittest.TestCase):
    def test_dynamic_fuzzy_rename_and_type_signature_retrieval(self) -> None:
        if not DEFAULT_MATHLIB_DIR.exists():
            self.skipTest("Local Mathlib v4.36.0 not installed in workspace/.lake")

        idx1 = get_mathlib_index()
        self.assertGreater(len(idx1.records), 100_000, "Expected >100k indexed Mathlib v4.36 decls")

        # Verify normalized in-memory cache returns instantaneously on second call
        t0 = time.monotonic()
        idx2 = get_mathlib_index(DEFAULT_MATHLIB_DIR)
        dt = time.monotonic() - t0
        self.assertIs(idx1, idx2)
        self.assertLess(dt, 0.05)

        # 1. Fuzzy unknown-identifier resolution (NO static rename lookup!)
        err1 = (
            "error: Paper/Main.lean:42:10: Unknown identifier `sub_orthogonalProjection_mem_orthogonal`\n"
            "error: Paper/Main.lean:55:10: Unknown identifier `orthogonalProjection_add_orthogonalProjection_orthogonal`\n"
        )
        hits1, _ = resolve_compiler_unknowns(err1)
        sigs1 = [h.signature for h in hits1]
        self.assertTrue(
            any("sub_starProjection_mem_orthogonal" in s for s in sigs1),
            f"Expected dynamic resolution to sub_starProjection_mem_orthogonal; got {sigs1}",
        )
        self.assertTrue(
            any("starProjection_add_starProjection_orthogonal" in s for s in sigs1),
            f"Expected dynamic resolution to starProjection_add_starProjection_orthogonal; got {sigs1}",
        )

        # 2. Type-class synthesis / expected instance signature lookup
        err2 = (
            "error: Paper/Main.lean:101:5: type class instance expected\n"
            "  (ArithmeticFunction.sigma 1).IsMultiplicative\n"
        )
        hits2, _ = resolve_compiler_unknowns(err2)
        sigs2 = [h.signature for h in hits2]
        self.assertTrue(
            any("isMultiplicative_sigma" in s for s in sigs2),
            f"Expected dynamic type-signature resolution to isMultiplicative_sigma; got {sigs2}",
        )

        # 3. Type mismatch lookup (neighborFinset <-> Adj)
        err3 = (
            "error: Paper/Main.lean:88:12: Type mismatch\n"
            "  hv\n"
            "has type\n"
            "  v ∈ G.neighborFinset u\n"
            "but is expected to have type\n"
            "  G.Adj u v\n"
        )
        hits3, _ = resolve_compiler_unknowns(err3)
        sigs3 = [h.signature for h in hits3]
        self.assertTrue(
            any("mem_neighborFinset" in s for s in sigs3),
            f"Expected dynamic type-mismatch resolution to mem_neighborFinset; got {sigs3}",
        )


class TestV05SublemmaDecomposition(unittest.TestCase):
    def test_extract_code_block_unclosed_fence_and_sub_slots(self) -> None:
        truncated = "Here is the start of the proof:\n```lean\ntheorem foo : True := by\n  have h := 1"
        extracted = extract_code_block(truncated, lang="lean")
        self.assertTrue(extracted.startswith("theorem foo : True := by"))
        self.assertIn("have h := 1", extracted)

        sub_skel = (
            "private lemma h1 (a b : Nat) : a + b = b + a := by\n"
            "  sorry\n\n"
            "private lemma h2 (a : Nat) : a + 0 = a := by\n"
            "  sorry\n\n"
            "theorem main_t (a b : Nat) : (a + 0) + b = b + a := by\n"
            "  rw [h2, h1]\n"
        )
        marked = ensure_sub_markers(sub_skel)
        slots = parse_sub_slots(marked)
        self.assertEqual(len(slots), 2)
        self.assertEqual([s.decl_name for s in slots], ["h1", "h2"])

        # Splicing a weakened private lemma signature must be blocked by sub-slot lock
        bad_rep = "private lemma h1 (a b : Nat) : a = a := by rfl"
        spliced_bad, _, issues_bad, _ = splice_sub_proof(
            marked, slots[0].item_id, bad_rep,
            locked_decl_name=slots[0].decl_name,
            locked_signature_norm=slots[0].signature_norm,
        )
        self.assertIsNone(spliced_bad)
        self.assertTrue(any("signature lock" in x.lower() for x in issues_bad), issues_bad)

        # Valid splice succeeds and strip_sub_markers cleans all markers
        good_rep = "private lemma h1 (a b : Nat) : a + b = b + a := by\n  omega"
        spliced_ok, _, issues_ok, _ = splice_sub_proof(
            marked, slots[0].item_id, good_rep,
            locked_decl_name=slots[0].decl_name,
            locked_signature_norm=slots[0].signature_norm,
        )
        self.assertEqual(issues_ok, [])
        assert spliced_ok is not None
        cleaned = strip_sub_markers(spliced_ok)
        self.assertNotIn("<<SUB:", cleaned)
        self.assertIn("omega", cleaned)

    def test_v071_splice_preserves_leading_defs_and_hoists_in_skeleton(self) -> None:
        """v0.7.1: splice_item_proof preserves shared leading defs/abbrevs trapped inside an
        `-- <<ITEM:...>>` slot, and ensure_item_markers hoists non-sorry leading defs above the slot."""
        from pipeline.skeleton import ensure_item_markers, splice_item_proof

        skel = (
            "module\n\n"
            "namespace Paper\n\n"
            "-- <<ITEM:lem_1>>\n"
            "/-- Shared helper def accidentally placed inside item marker. -/\n"
            "abbrev MyNat := Nat\n\n"
            "def myConst : MyNat := 42\n\n"
            "/-- Target theorem. -/\n"
            "theorem target_eq : myConst = 42 := by\n"
            "  sorry\n"
            "-- <</ITEM:lem_1>>\n\n"
            "end Paper\n"
        )
        # 1. Even on an already-checkpointed skeleton, splicing only `theorem target_eq` keeps abbrev/def!
        cand_only_thm = (
            "/-- Target theorem. -/\n"
            "theorem target_eq : myConst = 42 := by\n"
            "  rfl\n"
        )
        spliced, issues, _ = splice_item_proof(
            skel,
            "lem_1",
            cand_only_thm,
            locked_decl_name="target_eq",
            allow_sorry=False,
        )
        self.assertEqual(issues, [])
        assert spliced is not None
        self.assertIn("abbrev MyNat := Nat", spliced)
        self.assertIn("def myConst : MyNat := 42", spliced)
        self.assertEqual(spliced.count("def myConst"), 1)
        self.assertIn("rfl", spliced)

        # 2. If candidate ALREADY included the leading defs, do NOT duplicate them!
        cand_with_defs = (
            "abbrev MyNat := Nat\n"
            "def myConst : MyNat := 42\n"
            "theorem target_eq : myConst = 42 := by\n"
            "  rfl\n"
        )
        spliced2, issues2, _ = splice_item_proof(
            skel,
            "lem_1",
            cand_with_defs,
            locked_decl_name="target_eq",
            allow_sorry=False,
        )
        self.assertEqual(issues2, [])
        assert spliced2 is not None
        self.assertEqual(spliced2.count("def myConst"), 1)

        # 3. For fresh skeletons, ensure_item_markers automatically hoists leading defs ABOVE `-- <<ITEM:...>>`!
        normalized = ensure_item_markers(skel)
        self.assertLess(normalized.index("def myConst"), normalized.index("-- <<ITEM:lem_1>>"))
        self.assertLess(normalized.index("-- <<ITEM:lem_1>>"), normalized.index("theorem target_eq"))

    def test_v072_convergence_aware_reset_and_max_sub_iters(self) -> None:
        """v0.7.2: Fresh Strategy Reset defers while diagnostics are strictly decreasing
        (e.g. 61 -> 9 -> 4), triggers once stalled (4 -> 4), and run_staged_prover defaults
        max_sub_iters to 5."""
        import inspect
        from pipeline.staged_prover import run_staged_prover, should_trigger_strategy_reset

        sig = inspect.signature(run_staged_prover)
        self.assertEqual(sig.parameters["max_sub_iters"].default, 5)

        # Rapidly converging (61 -> 9 -> 4 at att=3): do NOT reset!
        self.assertFalse(
            should_trigger_strategy_reset(
                att=3,
                reset_after=3,
                strategy_resets=0,
                best_diag_count=4,
                reset_min_diags=3,
                strictly_improved=True,
            )
        )
        # Stalled at att=4 (4 -> 4, not strictly improved): DO reset!
        self.assertTrue(
            should_trigger_strategy_reset(
                att=4,
                reset_after=3,
                strategy_resets=0,
                best_diag_count=4,
                reset_min_diags=3,
                strictly_improved=False,
            )
        )
        # Persistent 1-diag stall: do NOT reset prematurely at att=3 (< reset_after+1), DO reset at att=4!
        self.assertFalse(
            should_trigger_strategy_reset(
                att=3,
                reset_after=3,
                strategy_resets=0,
                best_diag_count=1,
                reset_min_diags=2,
                strictly_improved=False,
            )
        )
        self.assertTrue(
            should_trigger_strategy_reset(
                att=4,
                reset_after=3,
                strategy_resets=0,
                best_diag_count=1,
                reset_min_diags=2,
                strictly_improved=False,
            )
        )
        # Already reset once: do NOT reset a second time!
        self.assertFalse(
            should_trigger_strategy_reset(
                att=5,
                reset_after=3,
                strategy_resets=1,
                best_diag_count=4,
                reset_min_diags=3,
                strictly_improved=False,
            )
        )

    def test_sublemma_auto_decomposition_real_lean(self) -> None:
        """Real Lean 4 test: truncated Attempt 1 (`finish_reason='length'`) triggers
        `_try_sublemma_decomposition`, splits into 2 private helper lemmas, proves each
        individually, strips `-- <<SUB:...>>`, preserves Signature Lock, and passes full audit."""
        with tempfile.TemporaryDirectory(prefix="test_v05_decomp_") as tmp:
            pdir = Path(tmp) / "decomp_paper"
            src_dir = pdir / ".source"
            src_dir.mkdir(parents=True, exist_ok=True)
            paper = IngestedPaper(
                paper_id="decomp_paper",
                title="Decomposition Test Paper",
                authors=["Test"],
                source_type="text",
                source_ref="decomp.txt",
                arxiv_id=None,
                arxiv_version=None,
                source_dir=src_dir,
                source_files=["decomp.txt"],
                raw_text="Theorem: For all natural numbers a, b, c, (a + b) + c = c + (b + a).",
                outline_items=[],
                outline_markdown="",
            )
            plan = {
                "paper_title": "Decomposition Test Paper",
                "mathlib_queries": [],
                "items": [{"id": "t1", "kind": "theorem", "lean_name": "sum_comm_assoc_demo", "depends_on": []}],
            }
            skeleton_lean = (
                "```lean\n"
                "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "-- <<ITEM:t1>>\n"
                "theorem sum_comm_assoc_demo (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  sorry\n"
                "-- <</ITEM:t1>>\n\n"
                "end Paper\n```"
            )
            # Att 1: truncated mid-proof with unclosed fence & finish_reason="length" -> triggers decompose!
            truncated_att1 = (
                "```lean\n"
                "theorem sum_comm_assoc_demo (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  have h1 : a + b = b + a := by",
                "length",
            )
            # Decompose response: 2 private helper theorems + locked main theorem combining them
            decompose_resp = (
                "```lean\n"
                "-- <<SUB:s1>>\n"
                "private theorem helper_ab (a b : Nat) : a + b = b + a := by\n"
                "  sorry\n"
                "-- <</SUB:s1>>\n\n"
                "-- <<SUB:s2>>\n"
                "private theorem helper_abc (a b c : Nat) : (a + b) + c = c + (a + b) := by\n"
                "  sorry\n"
                "-- <</SUB:s2>>\n\n"
                "theorem sum_comm_assoc_demo (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  rw [helper_abc, helper_ab a b]\n"
                "```"
            )
            sub1_proof = (
                "```lean\n"
                "private theorem helper_ab (a b : Nat) : a + b = b + a := by\n"
                "  omega\n"
                "```"
            )
            sub2_proof = (
                "```lean\n"
                "private theorem helper_abc (a b c : Nat) : (a + b) + c = c + (a + b) := by\n"
                "  omega\n"
                "```"
            )

            client = _ScriptedMockClient([skeleton_lean, truncated_att1, decompose_resp, sub1_proof, sub2_proof])
            ckpt = CheckpointManager(src_dir / "checkpoint.json")
            ckpt.init_new(
                paper_id="decomp_paper",
                mode="staged",
                model=client.model,
                lib_name="Paper",
                source_meta={},
            )

            _, final_code, audit, items, _ = run_staged_prover(
                paper=paper,
                project_dir=pdir,
                lib_name="Paper",
                client=client,
                ckpt=ckpt,
                resume=False,
                force=True,
                max_skeleton_iters=2,
                max_item_iters=4,
                reset_after=3,
                decompose_after=2,
                max_sub_iters=2,
                skip_skeleton_audit=True,
                precomputed_plan=plan,
            )

            self.assertTrue(audit["passed"], f"Audit failed after sub-lemma decomposition: {audit}")
            self.assertEqual(items[0]["status"], "proved")
            self.assertTrue(items[0].get("decomposed"), f"Expected decomposed=True in item record: {items[0]}")
            self.assertNotIn("<<SUB:", final_code)
            self.assertNotIn("<<ITEM:", final_code)
            self.assertIn("private theorem helper_ab", final_code)
            self.assertIn("private theorem helper_abc", final_code)
            self.assertIn("theorem sum_comm_assoc_demo (a b c : Nat) : (a + b) + c = c + (b + a)", final_code)
            labels = [c["progress_label"] for c in client.calls]
            self.assertIn("t1#decompose", labels, f"Expected t1#decompose call; got {labels}")
            self.assertIn("t1#s1#1", labels)
            self.assertIn("t1#s2#1", labels)


class TestV05ModularMultiFileProver(unittest.TestCase):
    def test_plan_module_partition_three_modules(self) -> None:
        plan = {
            "items": [
                {"id": "d1", "kind": "definition", "lean_name": "myDef", "depends_on": []},
                {"id": "l1", "kind": "lemma", "lean_name": "myLem", "depends_on": ["d1"]},
                {"id": "t1", "kind": "theorem", "lean_name": "myThm", "depends_on": ["l1"]},
            ]
        }
        mods = plan_module_partition(plan, lib_name="Paper")
        self.assertEqual([m["module"] for m in mods], ["Paper.Defs", "Paper.Lemmas", "Paper.Main"])
        self.assertEqual(mods[0]["upstream"], [])
        self.assertEqual(mods[1]["upstream"], ["Paper.Defs"])
        self.assertEqual(mods[2]["upstream"], ["Paper.Defs", "Paper.Lemmas"])

    def test_modular_multi_file_prover_real_lean(self) -> None:
        """Real Lean 4 test: `run_modular_staged_prover` generates & incrementally compiles
        `Paper/Defs.lean` -> `Paper/Lemmas.lean` -> `Paper/Main.lean` + umbrella `Paper.lean`,
        passing strict multi-file `lake build`, `KernelCheck`, and official `runLinter`."""
        with tempfile.TemporaryDirectory(prefix="test_v05_mod_") as tmp:
            pdir = Path(tmp) / "modular_paper"
            src_dir = pdir / ".source"
            src_dir.mkdir(parents=True, exist_ok=True)
            paper = IngestedPaper(
                paper_id="modular_paper",
                title="Modular Test Paper",
                authors=["Test"],
                source_type="text",
                source_ref="modular.txt",
                arxiv_id=None,
                arxiv_version=None,
                source_dir=src_dir,
                source_files=["modular.txt"],
                raw_text=(
                    "Definition 1: doubleNat n = n + n.\n"
                    "Lemma 1: doubleNat (a + b) = doubleNat a + doubleNat b.\n"
                    "Theorem 1: doubleNat (a + a) = doubleNat a + doubleNat a."
                ),
                outline_items=[],
                outline_markdown="",
            )
            plan = {
                "paper_title": "Modular Test Paper",
                "mathlib_queries": [],
                "items": [
                    {"id": "d1", "kind": "definition", "lean_name": "doubleNat", "depends_on": []},
                    {"id": "l1", "kind": "lemma", "lean_name": "doubleNat_add", "depends_on": ["d1"]},
                    {"id": "t1", "kind": "theorem", "lean_name": "doubleNat_twice", "depends_on": ["l1"]},
                ],
            }
            defs_lean = (
                "```lean\n"
                "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "/-- Doubles a natural number. -/\n"
                "def doubleNat (n : Nat) : Nat := n + n\n\n"
                "end Paper\n```"
            )
            lemmas_skel = (
                "```lean\n"
                "module\n\npublic import Paper.Defs\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "-- <<ITEM:l1>>\n"
                "theorem doubleNat_add (a b : Nat) : doubleNat (a + b) = doubleNat a + doubleNat b := by\n"
                "  sorry\n"
                "-- <</ITEM:l1>>\n\n"
                "end Paper\n```"
            )
            lemmas_proof = (
                "```lean\n"
                "theorem doubleNat_add (a b : Nat) : doubleNat (a + b) = doubleNat a + doubleNat b := by\n"
                "  unfold doubleNat\n"
                "  omega\n"
                "```"
            )
            main_skel = (
                "```lean\n"
                "module\n\npublic import Paper.Defs\npublic import Paper.Lemmas\n\n"
                "@[expose] public section\n\nnamespace Paper\n\n"
                "-- <<ITEM:t1>>\n"
                "theorem doubleNat_twice (a : Nat) : doubleNat (a + a) = doubleNat a + doubleNat a := by\n"
                "  sorry\n"
                "-- <</ITEM:t1>>\n\n"
                "end Paper\n```"
            )
            main_proof = (
                "```lean\n"
                "theorem doubleNat_twice (a : Nat) : doubleNat (a + a) = doubleNat a + doubleNat a := by\n"
                "  exact doubleNat_add a a\n"
                "```"
            )

            client = _ScriptedMockClient([defs_lean, lemmas_skel, lemmas_proof, main_skel, main_proof])
            ckpt = CheckpointManager(src_dir / "checkpoint.json")
            ckpt.init_new(
                paper_id="modular_paper",
                mode="staged",
                model=client.model,
                lib_name="Paper",
                source_meta={},
            )

            _, combined_code, audit, items, _ = run_modular_staged_prover(
                paper=paper,
                project_dir=pdir,
                lib_name="Paper",
                client=client,
                ckpt=ckpt,
                resume=False,
                force=True,
                max_skeleton_iters=2,
                max_item_iters=3,
                precomputed_plan=plan,
            )

            self.assertTrue(audit["passed"], f"Modular audit failed: {audit}")
            self.assertEqual(audit.get("modules"), ["Paper.Defs", "Paper.Lemmas", "Paper.Main"])
            self.assertTrue((pdir / "Paper" / "Defs.lean").exists())
            self.assertTrue((pdir / "Paper" / "Lemmas.lean").exists())
            self.assertTrue((pdir / "Paper" / "Main.lean").exists())
            umbrella_txt = (pdir / "Paper.lean").read_text(encoding="utf-8")
            self.assertIn("public import Paper.Defs", umbrella_txt)
            self.assertIn("public import Paper.Lemmas", umbrella_txt)
            self.assertIn("public import Paper.Main", umbrella_txt)
            self.assertEqual(len(items), 2)
            self.assertTrue(all(r["status"] == "proved" for r in items))
            self.assertGreaterEqual((audit.get("axiom_audit") or {}).get("checked_count", 0), 2)
            la = audit.get("linter_audit") or {}
            self.assertTrue(la.get("ok"), f"Official linter failed on modular repo: {la}")
            self.assertFalse(la.get("skipped"))
            self.assertGreaterEqual(la.get("linters_run", 0), 8)
            self.assertIn("Paper/Defs.lean", combined_code)
            self.assertIn("Paper/Lemmas.lean", combined_code)
            self.assertIn("Paper/Main.lean", combined_code)


class TestV05OfficialLinterAndBlindBackTranslation(unittest.TestCase):
    def test_official_linter_passes_clean_and_catches_real_violation(self) -> None:
        """Verify `run_linter_audit` (`Batteries.Tactic.Lint`) passes a clean documented module
        AND catches real linter issues (`docBlame` + `synTaut`) that slip past `-DwarningAsError=true`."""
        with tempfile.TemporaryDirectory(prefix="test_v05_lint_") as tmp:
            pdir = Path(tmp) / "lint_demo"
            scaffold_paper_project(pdir, "lint_demo", lib_name="Paper", force=True)
            main_p = pdir / "Paper" / "Main.lean"

            # 1. Clean documented module -> passes build + Official Linter
            main_p.write_text(
                "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "/-- Adds one to a natural number. -/\n"
                "def incNat (n : Nat) : Nat := n + 1\n\n"
                "theorem incNat_pos (n : Nat) : 0 < incNat n := by\n"
                "  unfold incNat\n"
                "  omega\n\n"
                "end Paper\n",
                encoding="utf-8",
            )
            b_clean = run_lake_build(pdir, lib_name="Paper")
            self.assertTrue(b_clean.ok, b_clean.combined_output)
            env = make_lean_env()
            res_clean = run_linter_audit(pdir, env)
            self.assertFalse(res_clean.get("skipped"), f"Batteries linter unexpectedly skipped: {res_clean}")
            self.assertTrue(res_clean["ok"], f"Clean module failed linter: {res_clean}")
            self.assertGreaterEqual(res_clean["linters_run"], 8)
            self.assertEqual(res_clean["issues"], [])

            # 2. Module with `docBlame` (undocumented public def) + `synTaut` (`x = x`):
            #    Compiles with ZERO warnings under `-DwarningAsError=true`, yet Official Linter CATCHES it!
            main_p.write_text(
                "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "def undocumentedDef (n : Nat) : Nat := n + 1\n\n"
                "theorem syn_taut_demo (x : Nat) : x = x := rfl\n\n"
                "end Paper\n",
                encoding="utf-8",
            )
            b_bad = run_lake_build(pdir, lib_name="Paper")
            self.assertTrue(b_bad.ok, f"Expected linter-only violation to pass lake build: {b_bad.combined_output}")
            res_bad = run_linter_audit(pdir, env)
            self.assertFalse(res_bad["ok"], f"Expected Official Linter to catch docBlame/synTaut; got {res_bad}")
            caught_linters = {i["linter"] for i in res_bad["issues"]}
            self.assertTrue(
                "docBlame" in caught_linters or "synTaut" in caught_linters,
                f"Expected docBlame or synTaut in caught linters; got {res_bad['issues']}",
            )

    def test_blind_backtranslation_strips_leaks_and_catches_misformalization(self) -> None:
        raw_lean = (
            "module\n\n"
            "-- SECRET_COMMENT_FROM_PAPER: Prime Number Theorem\n"
            "/- BLOCK_LEAK: Riemann Hypothesis -/\n"
            "namespace Paper\n\n"
            "/-- DOCSTRING_LEAK: This proves Goldbach's conjecture for all even n > 2. -/\n"
            "def isEven (n : Nat) : Prop := n % 2 = 0\n\n"
            "private lemma secret_helper : 1 + 1 = 2 := by\n"
            "  omega\n\n"
            "/-- DOCSTRING_LEAK_2: Main Theorem claiming n is sum of two primes. -/\n"
            "theorem main_thm (n : Nat) (h : n = 4) : isEven n := by\n"
            "  subst h\n"
            "  decide\n\n"
            "end Paper\n"
        )
        stripped = strip_lean_for_blind_backtranslation(raw_lean)
        # All comments, docstrings, private helpers, and tactic bodies MUST be gone!
        self.assertNotIn("SECRET_COMMENT_FROM_PAPER", stripped)
        self.assertNotIn("BLOCK_LEAK", stripped)
        self.assertNotIn("DOCSTRING_LEAK", stripped)
        self.assertNotIn("secret_helper", stripped)
        self.assertNotIn("subst h", stripped)
        self.assertNotIn("decide", stripped)
        # Definitions and public theorem signature MUST remain!
        self.assertIn("def isEven (n : Nat) : Prop := n % 2 = 0", stripped)
        self.assertIn("theorem main_thm (n : Nat) (h : n = 4) : isEven n", stripped)

        paper = IngestedPaper(
            paper_id="goldbach_fake",
            title="SECRET_TITLE_GOLDBACH_PAPER",
            authors=["Author"],
            source_type="text",
            source_ref="paper.txt",
            arxiv_id=None,
            arxiv_version=None,
            source_dir=Path("/tmp"),
            source_files=["paper.txt"],
            raw_text="Main Theorem (SECRET_PAPER_BODY): Every even integer n > 2 is the sum of two primes.",
            outline_items=[],
            outline_markdown="",
        )
        bt_json = json.dumps(
            {
                "reconstructed_definitions": [
                    {"lean_name": "Paper.isEven", "mathematical_meaning": "n is divisible by 2."}
                ],
                "reconstructed_results": [
                    {
                        "lean_name": "Paper.main_thm",
                        "reconstructed_hypotheses": ["n is a natural number", "n = 4"],
                        "reconstructed_conclusion": "n is even.",
                        "vacuity_or_triviality_flags": ["Hypothesis restricts n to a single constant n = 4."],
                    }
                ],
            }
        )
        cmp_json = json.dumps(
            {
                "overall_verdict": "misaligned",
                "misformalization_detected": True,
                "summary": "CRITICAL misformalization: Lean theorem only checks that 4 is even instead of Goldbach's conjecture.",
                "entries": [
                    {
                        "paper_item": "Main Theorem",
                        "lean_declaration": "Paper.main_thm",
                        "hypotheses_match": "stronger",
                        "conclusion_match": "weaker",
                        "status": "misaligned",
                        "notes": "Restricted to n = 4 and dropped sum-of-two-primes conclusion.",
                    }
                ],
                "discrepancies": [
                    {
                        "severity": "critical",
                        "item": "Paper.main_thm",
                        "issue": "Proves `4 is even` instead of every even n > 2 being a sum of two primes.",
                    }
                ],
                "formalization_notes": [],
            }
        )
        client = _ScriptedMockClient([f"```json\n{bt_json}\n```", f"```json\n{cmp_json}\n```"])
        res = run_blind_backtranslation_audit(paper, raw_lean, {"Paper.main_thm": []}, client)

        self.assertEqual(len(client.calls), 2)
        stage1_text = client.calls[0]["all_text"]
        stage2_text = client.calls[1]["all_text"]
        # Stage 1 MUST be 100% blind to paper title, body, comments, and docstrings!
        self.assertNotIn("SECRET_TITLE_GOLDBACH_PAPER", stage1_text)
        self.assertNotIn("SECRET_PAPER_BODY", stage1_text)
        self.assertNotIn("DOCSTRING_LEAK", stage1_text)
        self.assertNotIn("SECRET_COMMENT_FROM_PAPER", stage1_text)
        self.assertIn("theorem main_thm (n : Nat) (h : n = 4) : isEven n", stage1_text)

        # Stage 2 compares paper text vs blind reconstruction
        self.assertIn("SECRET_PAPER_BODY", stage2_text)
        self.assertIn("reconstructed_results", stage2_text)
        self.assertEqual(res["audit_method"], "blind_backtranslation")
        self.assertEqual(res["overall_verdict"], "misaligned")
        self.assertTrue(res["misformalization_detected"])
        self.assertEqual(len(res["discrepancies"]), 1)



    def test_stage_c_targeted_lint_context_and_patch_application(self) -> None:
        from pipeline.staged_prover import _apply_targeted_lint_edits, _extract_lint_context_snippets

        code = (
            "def IsFort {V : Type*} [DecidableEq V] (F : Finset V) : Prop := F.Nonempty\n"
            "private lemma helper {V : Type*} [DecidableEq V] (x : V) : x = x := rfl\n"
            + ("-- filler\n" * 40)
        )
        issues = [
            {"linter": "unusedArguments", "declaration": "Paper.IsFort", "message": "unused [DecidableEq V]"},
            {"linter": "unusedArguments", "declaration": "_private.Paper.Main.0.Paper.helper", "message": "unused [DecidableEq V]"},
        ]
        ctx = _extract_lint_context_snippets(code, issues)
        self.assertIn("def IsFort", ctx)
        self.assertIn("private lemma helper", ctx)
        updated, errs = _apply_targeted_lint_edits(
            code,
            [
                {
                    "target": "def IsFort {V : Type*} [DecidableEq V] (F : Finset V) : Prop := F.Nonempty",
                    "replacement": "def IsFort {V : Type*} (F : Finset V) : Prop := F.Nonempty",
                },
                {
                    "target": "private lemma helper {V : Type*} [DecidableEq V] (x : V) : x = x := rfl",
                    "replacement": "private lemma helper {V : Type*} (x : V) : x = x := rfl",
                },
            ],
        )
        self.assertEqual(errs, [])
        assert updated is not None
        self.assertNotIn("[DecidableEq V]", updated)


    def test_replace_deprecated_imports_and_ode_card_filter_hints(self) -> None:
        from types import SimpleNamespace
        from pipeline.staged_prover import replace_deprecated_imports
        from pipeline.mathlib_search import SAFE_SYMBOL_IMPORTS, collect_v436_migration_hints

        code = (
            "module\n"
            "public import Mathlib.Data.Real.Archimedean\n"
            "import Mathlib.Data.Real.Basic\n"
        )
        chk = SimpleNamespace(
            combined_output=(
                "'Mathlib.Data.Real.Archimedean' has been deprecated: "
                "please replace this import by\n\nimport Mathlib.Algebra.Order.Archimedean.Real.Basic\n"
            ),
            diagnostics=[],
        )
        updated, replaced = replace_deprecated_imports(code, chk)
        self.assertEqual(
            replaced,
            [("Mathlib.Data.Real.Archimedean", "Mathlib.Algebra.Order.Archimedean.Real.Basic")],
        )
        self.assertIn("public import Mathlib.Algebra.Order.Archimedean.Real.Basic", updated)
        self.assertNotIn("Mathlib.Data.Real.Archimedean", updated)

        self.assertEqual(
            SAFE_SYMBOL_IMPORTS["Finset.card_filter"],
            "Mathlib.Algebra.BigOperators.Group.Finset.Piecewise",
        )
        self.assertEqual(
            SAFE_SYMBOL_IMPORTS["exists_eq_forall_mem_Icc_hasDerivWithinAt"],
            "Mathlib.Analysis.ODE.ExistUnique",
        )
        hints = "\n".join(collect_v436_migration_hints("Unknown identifier `exists_forall_hasDerivAt` and `Finset.card_filter`"))
        self.assertIn("Mathlib.Analysis.ODE.ExistUnique", hints)
        self.assertIn("Mathlib.Algebra.BigOperators.Group.Finset.Piecewise", hints)

    def test_kernel_timeout_detection_and_v436_nnreal_prod_hints(self) -> None:
        from types import SimpleNamespace
        from pipeline.staged_prover import is_kernel_timeout_diagnostic
        from pipeline.mathlib_search import collect_v436_migration_hints

        chk_hb = SimpleNamespace(
            combined_output="(deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached",
            diagnostics=[],
        )
        chk_rec = SimpleNamespace(
            combined_output="",
            diagnostics=[SimpleNamespace(message="maximum recursion depth has been reached")],
        )
        chk_ok = SimpleNamespace(
            combined_output="Type mismatch: expected Nat",
            diagnostics=[SimpleNamespace(message="Type mismatch")],
        )
        self.assertTrue(is_kernel_timeout_diagnostic(chk_hb))
        self.assertTrue(is_kernel_timeout_diagnostic(chk_rec))
        chk_rc124 = SimpleNamespace(returncode=124, combined_output="", diagnostics=[])
        self.assertTrue(is_kernel_timeout_diagnostic(chk_rc124))
        self.assertFalse(is_kernel_timeout_diagnostic(chk_ok))

        hints = "\n".join(
            collect_v436_migration_hints(
                "failed to synthesize instance LE Type; HasFDerivAtFilter.fst; maximum number of heartbeats"
            )
        )
        self.assertIn("NNReal", hints)
        self.assertIn("ContinuousLinearMap.fst", hints)
        self.assertIn("bitmasks", hints)

    def test_expand_sub_slot_flattening_and_signature_lock(self) -> None:
        from pipeline.skeleton import expand_sub_slot, parse_sub_slots

        item_block = (
            "-- <<SUB:s1>>\n"
            "private lemma sib_ok (a : Nat) : a = a := by\n"
            "  rfl\n"
            "-- <</SUB:s1>>\n\n"
            "-- <<SUB:s2>>\n"
            "private lemma hard_sub (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
            "  sorry\n"
            "-- <</SUB:s2>>\n\n"
            "theorem main_t (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
            "  exact hard_sub a b c"
        )
        # Signature lock violation must be rejected
        bad_decomp = (
            "-- <<SUB:c1>>\n"
            "private lemma hard_sub_c1 (a b : Nat) : a + b = b + a := by sorry\n"
            "-- <</SUB:c1>>\n"
            "private lemma hard_sub (a b c : Nat) : a = a := by rfl"
        )
        blk_bad, _, issues_bad, _, cids_bad = expand_sub_slot(item_block, "s2", bad_decomp)
        self.assertIsNone(blk_bad)
        self.assertTrue(issues_bad)
        self.assertEqual(cids_bad, [])

        # Valid depth-2 expansion namespaces child IDs (even if colliding with `s1`) and preserves proved `s1`
        good_decomp = (
            "import Mathlib.Tactic.Ring\n\n"
            "-- <<SUB:s1>>\n"
            "private lemma hard_sub_step1 (a b : Nat) : a + b = b + a := by\n"
            "  sorry\n"
            "-- <</SUB:s1>>\n\n"
            "-- <<SUB:c2>>\n"
            "private lemma hard_sub_step2 (a b c : Nat) : (a + b) + c = c + (a + b) := by\n"
            "  sorry\n"
            "-- <</SUB:c2>>\n\n"
            "private lemma hard_sub (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
            "  rw [hard_sub_step2, hard_sub_step1 a b]"
        )
        blk_ok, imps, issues_ok, _, cids_ok = expand_sub_slot(item_block, "s2", good_decomp)
        self.assertEqual(issues_ok, [])
        self.assertIsNotNone(blk_ok)
        self.assertEqual(imps, ["Mathlib.Tactic.Ring"])
        self.assertEqual(cids_ok, ["s2__s1", "s2__c2"])
        assert blk_ok is not None
        self.assertIn("-- <<SUB:s1>>", blk_ok)
        self.assertNotIn("-- <<SUB:s2>>", blk_ok)
        slots_after = parse_sub_slots(blk_ok)
        self.assertEqual([s.item_id for s in slots_after], ["s1", "s2__s1", "s2__c2"])

    def test_ode_exists_solution_and_nnreal_hints(self) -> None:
        from pipeline.mathlib_search import SAFE_SYMBOL_IMPORTS, collect_v436_migration_hints

        self.assertEqual(
            SAFE_SYMBOL_IMPORTS["contDiff_one_iff_deriv"],
            "Mathlib.Analysis.Calculus.ContDiff.Deriv",
        )
        self.assertEqual(
            SAFE_SYMBOL_IMPORTS["exists_eq_forall_mem_Icc_hasDerivWithinAt₀"],
            "Mathlib.Analysis.ODE.ExistUnique",
        )
        ode_hints = "\n".join(
            collect_v436_migration_hints("Unknown constant `ODE.exists_solution`")
        )
        self.assertIn("ODE.exists_solution", ode_hints)
        self.assertIn("exists_eq_forall_mem_Icc_hasDerivWithinAt₀", ode_hints)
        self.assertIn("contDiff_one_iff_deriv", ode_hints)

        nn_hints = "\n".join(collect_v436_migration_hints("failed to synthesize LE Type"))
        self.assertIn("Mathlib.Data.NNReal.Defs", nn_hints)
        self.assertNotIn("Mathlib.Basic.NNReal.Basic", nn_hints)

    def test_depth2_recursive_sublemma_decomposition_real_lean(self) -> None:
        """Real Lean 4 test: depth-1 sub-lemma `s1` passes, `s2` stalls -> triggers depth-2
        recursive decomposition (`expand_sub_slot`), proves both depth-2 children while keeping
        proved `s1` intact, strips all markers, and passes full audit."""
        with tempfile.TemporaryDirectory(prefix="test_depth2_decomp_") as tmp:
            pdir = Path(tmp) / "depth2_paper"
            src_dir = pdir / ".source"
            src_dir.mkdir(parents=True, exist_ok=True)
            paper = IngestedPaper(
                paper_id="depth2_paper",
                title="Depth-2 Decomposition Test Paper",
                authors=["Test"],
                source_type="text",
                source_ref="depth2.txt",
                arxiv_id=None,
                arxiv_version=None,
                source_dir=src_dir,
                source_files=["depth2.txt"],
                raw_text="Theorem: For all natural numbers a, b, c, (a + b) + c = c + (b + a).",
                outline_items=[],
                outline_markdown="",
            )
            plan = {
                "paper_title": "Depth-2 Decomposition Test Paper",
                "mathlib_queries": [],
                "items": [{"id": "t1", "kind": "theorem", "lean_name": "depth2_demo", "depends_on": []}],
            }
            skeleton_lean = (
                "```lean\n"
                "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "-- <<ITEM:t1>>\n"
                "theorem depth2_demo (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  sorry\n"
                "-- <</ITEM:t1>>\n\n"
                "end Paper\n```"
            )
            truncated_att1 = (
                "```lean\n"
                "theorem depth2_demo (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  have h := by",
                "length",
            )
            d1_decomp = (
                "```lean\n"
                "-- <<SUB:s1>>\n"
                "private theorem t1_trivial (a : Nat) : a + 0 = a := by\n"
                "  sorry\n"
                "-- <</SUB:s1>>\n\n"
                "-- <<SUB:s2>>\n"
                "private theorem t1_hard (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  sorry\n"
                "-- <</SUB:s2>>\n\n"
                "theorem depth2_demo (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  have _ := t1_trivial a\n"
                "  exact t1_hard a b c\n"
                "```"
            )
            s1_proof = (
                "```lean\n"
                "private theorem t1_trivial (a : Nat) : a + 0 = a := by\n"
                "  omega\n"
                "```"
            )
            # s2 fails twice (max_sub_iters=2) -> triggers depth-2 decomposition!
            s2_fail = (
                "```lean\n"
                "private theorem t1_hard (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  exact rfl\n"
                "```"
            )
            d2_decomp = (
                "```lean\n"
                "-- <<SUB:c1>>\n"
                "private theorem t1_hard_step1 (a b : Nat) : a + b = b + a := by\n"
                "  sorry\n"
                "-- <</SUB:c1>>\n\n"
                "-- <<SUB:c2>>\n"
                "private theorem t1_hard_step2 (a b c : Nat) : (a + b) + c = c + (a + b) := by\n"
                "  sorry\n"
                "-- <</SUB:c2>>\n\n"
                "private theorem t1_hard (a b c : Nat) : (a + b) + c = c + (b + a) := by\n"
                "  rw [t1_hard_step2, t1_hard_step1 a b]\n"
                "```"
            )
            c1_proof = (
                "```lean\n"
                "private theorem t1_hard_step1 (a b : Nat) : a + b = b + a := by\n"
                "  omega\n"
                "```"
            )
            c2_proof = (
                "```lean\n"
                "private theorem t1_hard_step2 (a b c : Nat) : (a + b) + c = c + (a + b) := by\n"
                "  omega\n"
                "```"
            )

            client = _ScriptedMockClient([
                skeleton_lean,
                truncated_att1,
                d1_decomp,
                s1_proof,
                s2_fail,
                s2_fail,
                d2_decomp,
                c1_proof,
                c2_proof,
            ])
            ckpt = CheckpointManager(src_dir / "checkpoint.json")
            ckpt.init_new(
                paper_id="depth2_paper",
                mode="staged",
                model=client.model,
                lib_name="Paper",
                source_meta={},
            )

            _, final_code, audit, items, _ = run_staged_prover(
                paper=paper,
                project_dir=pdir,
                lib_name="Paper",
                client=client,
                ckpt=ckpt,
                resume=False,
                force=True,
                max_skeleton_iters=2,
                max_item_iters=4,
                reset_after=3,
                decompose_after=2,
                max_sub_iters=2,
                skip_skeleton_audit=True,
                precomputed_plan=plan,
            )

            self.assertTrue(audit["passed"], f"Audit failed after depth-2 decomposition: {audit}")
            self.assertEqual(items[0]["status"], "proved")
            self.assertNotIn("<<SUB:", final_code)
            self.assertIn("private theorem t1_trivial", final_code)
            self.assertIn("private theorem t1_hard_step1", final_code)
            self.assertIn("private theorem t1_hard_step2", final_code)
            labels = [c["progress_label"] for c in client.calls]
            self.assertIn("t1#s2#decomp_d2", labels, f"Expected depth-2 decompose call; got {labels}")

if __name__ == "__main__":
    unittest.main()
