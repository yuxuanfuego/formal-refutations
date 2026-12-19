"""Tests for v0.4 DeepMind KernelCheck-level anti-cheat, source policy, non-vacuity,
formalization.yaml schema/parity validator, and GitHub Actions CI workflow."""

from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

import yaml

from pipeline.lean_runner import REPO_ROOT, run_lake_build, scaffold_paper_project, static_preflight_check
from scripts.audit_lean import make_lean_env, run_axiom_audit, scan_source_policy_text
from scripts.validate_formalization_yaml import validate_formalization_yaml


class TestSourcePolicyAndSchema(unittest.TestCase):
    def test_source_policy_blocks_all_bypasses_and_ignores_comments(self) -> None:
        clean_src = (
            "module\n"
            "-- set_option warn.sorry false\n"
            "/- @[csimp] opaque #check native_decide import all -/\n"
            'def msg : String := "set_option opaque @[extern] #eval"\n'
            "theorem ok_thm : 1 + 1 = 2 := by decide\n"
        )
        self.assertEqual(scan_source_policy_text(clean_src, allow_sorry=False), [])

        bad_cases = [
            ("set_option", "set_option linter.unusedVariables false\n"),
            ("import_all", "import all Mathlib.Data.Nat.Basic\n"),
            ("direct_compiler_import", "import Lean.Elab.Command\n"),
            ("compiler_attribute", "@[csimp] theorem foo : True := trivial\n"),
            ("compiler_attribute", "@[extern \"c_foo\"] def bar : Nat := 0\n"),
            ("metaprogramming", "initialize foo : IO.Ref Nat ← IO.mkRef 0\n"),
            ("opaque_decl", "opaque secret : Nat := 0\n"),
            ("partial_decl", "partial def loop (n : Nat) : Nat := loop n\n"),
            ("bv_decide", "theorem t : True := by bv_decide\n"),
            ("decide_native", "theorem t : 1 = 1 := by decide +native\n"),
            ("logical_shadow_notation", 'notation "=" => Nat.add\n'),
            ("leftover_hash_command", "#check Nat.add\n"),
            ("control_or_bidi_char", "theorem trojan\u202e : True := trivial\n"),
        ]
        for expected_rule, snippet in bad_cases:
            with self.subTest(rule=expected_rule):
                viols = scan_source_policy_text(snippet, allow_sorry=False)
                rules = {v["rule"] for v in viols}
                self.assertIn(expected_rule, rules, f"Failed to detect `{expected_rule}` in {snippet!r}; got {viols}")

        # Verify static_preflight_check also surfaces set_option / opaque immediately
        pf_issues, _ = static_preflight_check("module\nset_option maxHeartbeats 0\n", allow_sorry=True)
        self.assertTrue(any("set_option" in m for m in pf_issues), pf_issues)

    def test_formalization_yaml_validator_and_parity(self) -> None:
        # Real checked-in papers discovered recursively under papers/ must all pass cleanly
        real_yaml = REPO_ROOT / "papers" / "standalone" / "arxiv_2612_16887" / "formalization.yaml"
        self.assertTrue(real_yaml.exists(), f"Expected checked-in formalization.yaml at {real_yaml}")
        res = validate_formalization_yaml(real_yaml, check_parity=True)
        self.assertTrue(res["ok"], f"Real paper formalization.yaml failed: {res}")

        with tempfile.TemporaryDirectory(prefix="test_fyaml_") as tmp:
            pdir = Path(tmp)
            (pdir / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            (pdir / "verification_report.json").write_text(
                json.dumps(
                    {
                        "audit": {
                            "passed": True,
                            "axiom_audit": {
                                "checked_count": 2,
                                "results": {"Paper.a": ["propext"], "Paper.b": ["Classical.choice"]},
                            },
                        }
                    }
                ),
                encoding="utf-8",
            )
            good = {
                "version": "v0.4",
                "project": {
                    "name": "demo",
                    "library": "Paper",
                    "toolchain": "leanprover/lean4:v4.36.0",
                    "description": "Demo paper",
                },
                "sources": [
                    {
                        "title": "Demo",
                        "type": "arxiv",
                        "ref": "https://arxiv.org/abs/2601.00001v1",
                        "arxiv_id": "2601.00001",
                        "arxiv_version": "v1",
                    }
                ],
                "automation": {
                    "pipeline": "formal-refutations/pipeline/verify_paper.py",
                    "timestamp_utc": "2026-12-13T12:00:00Z",
                    "methods": [{"method": "autonomous", "models": ["MiniMax-M4"]}],
                },
                "status": {
                    "audit_passed": True,
                    "sorry_count": 0,
                    "checked_declarations": 2,
                    "axioms": ["Classical.choice", "propext"],
                },
                "fidelity": {"overall_verdict": "aligned", "summary": "Exact match."},
                "review": {"status": "agent-reviewed"},
            }
            yp = pdir / "formalization.yaml"
            yp.write_text(yaml.safe_dump(good), encoding="utf-8")
            self.assertTrue(validate_formalization_yaml(yp, check_parity=True)["ok"])

            # Break arxiv_version, sorry_count, and axioms -> must report all 3 errors
            bad = json.loads(json.dumps(good))
            bad["sources"][0]["arxiv_version"] = "latest"
            bad["status"]["sorry_count"] = 1
            bad["status"]["axioms"].append("myCustomAxiom")
            yp.write_text(yaml.safe_dump(bad), encoding="utf-8")
            res_bad = validate_formalization_yaml(yp, check_parity=True)
            self.assertFalse(res_bad["ok"])
            joined = " ".join(res_bad["errors"])
            self.assertIn("arxiv_version", joined)
            self.assertIn("sorry_count", joined)
            self.assertIn("non-standard axioms", joined)

    def test_github_actions_ci_yaml_valid(self) -> None:
        ci_path = REPO_ROOT / ".github" / "workflows" / "ci.yml"
        self.assertTrue(ci_path.exists(), "Missing .github/workflows/ci.yml")
        data = yaml.safe_load(ci_path.read_text(encoding="utf-8"))
        self.assertIn("jobs", data)
        self.assertIn("python-metadata-ci", data["jobs"])
        self.assertIn("lean-kernel-audit-and-tlmc", data["jobs"])


class TestLeanKernelCheckIntegration(unittest.TestCase):
    def test_kernel_catches_disproof_junk_value_and_detects_nonvacuity(self) -> None:
        """Real Lean 4 kernel integration test:
        1) A disproof theorem exploiting `Nat.div_zero` (with zero forbidden source tokens and only
           standard axioms!) MUST be caught and rejected by our kernel proof-term BFS scanner.
        2) A clean theorem paired with `nonvacuity_witness` MUST pass with `kernel_hygiene_ok=True`
           and report the witness in `nonvacuity_witnesses`."""
        if not shutil.which("lake"):
            self.skipTest("lake not installed")

        with tempfile.TemporaryDirectory(prefix="test_kcheck_") as tmp:
            # Case A: sneaky disproof exploiting Nat.div_zero
            bad_dir = Path(tmp) / "bad_junk"
            scaffold_paper_project(bad_dir, "bad_junk", lib_name="Solution", force=True)
            (bad_dir / "Solution" / "Main.lean").write_text(
                "module\n\n@[expose] public section\n\nnamespace Solution\n\n"
                "private theorem helper_div : (1 : Nat) / 0 = 0 := Nat.div_zero 1\n\n"
                "theorem conjecture_disproof_by_junk : (1 : Nat) / 0 = 0 := helper_div\n\n"
                "end Solution\n",
                encoding="utf-8",
            )
            bres = run_lake_build(bad_dir, lib_name="Solution")
            self.assertTrue(bres.ok, f"Expected bad_junk to compile: {bres.combined_output}")
            ax_bad = run_axiom_audit(bad_dir, make_lean_env())
            self.assertFalse(ax_bad["ok"], f"KernelCheck failed to reject Nat.div_zero disproof: {ax_bad}")
            self.assertFalse(ax_bad["kernel_hygiene_ok"])
            self.assertTrue(
                any("Nat.div_zero" in j["junk_lemma"] for j in ax_bad["disproof_junk_uses"]),
                f"Expected Nat.div_zero in disproof_junk_uses, got: {ax_bad}",
            )

            # Case B: clean theorem + explicit non-vacuity witness
            good_dir = Path(tmp) / "good_nonvac"
            scaffold_paper_project(good_dir, "good_nonvac", lib_name="Paper", force=True)
            (good_dir / "Paper" / "Main.lean").write_text(
                "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "def IsEvenNat (n : Nat) : Prop := n % 2 = 0\n\n"
                "theorem nonvacuity_witness : ∃ n : Nat, IsEvenNat n := ⟨2, rfl⟩\n\n"
                "theorem double_is_even (n : Nat) : IsEvenNat (2 * n) := by\n"
                "  unfold IsEvenNat\n"
                "  omega\n\n"
                "end Paper\n",
                encoding="utf-8",
            )
            gres = run_lake_build(good_dir, lib_name="Paper")
            self.assertTrue(gres.ok, f"Expected good_nonvac to compile: {gres.combined_output}")
            ax_good = run_axiom_audit(good_dir, make_lean_env())
            self.assertTrue(ax_good["ok"], f"Expected good_nonvac to pass KernelCheck: {ax_good}")
            self.assertTrue(ax_good["kernel_hygiene_ok"])
            self.assertTrue(
                any("nonvacuity_witness" in w for w in ax_good["nonvacuity_witnesses"]),
                f"Expected nonvacuity_witness in {ax_good['nonvacuity_witnesses']}",
            )




    def test_v041_smart_truncation_retry_and_atomic_prompts(self) -> None:
        from types import SimpleNamespace
        from pipeline.ingest import IngestedPaper
        from pipeline.llm_client import MiniMaxClient
        from pipeline.prompts import build_alignment_messages, build_plan_messages

        # Verify atomic decomposition + concise alignment rules are present
        dummy_paper = IngestedPaper(
            paper_id="dummy",
            title="Dummy Paper",
            authors=["Author"],
            source_type="text",
            source_ref="dummy.txt",
            arxiv_id=None,
            arxiv_version=None,
            source_dir=Path("/tmp"),
            source_files=["dummy.txt"],
            raw_text="Theorem 1. A. Theorem 2. B.",
            outline_items=[],
            outline_markdown="- Theorem 1\n- Theorem 2",
        )
        plan_msgs = build_plan_messages(dummy_paper)
        self.assertIn("CRITICAL ATOMICITY RULE", plan_msgs[1]["content"])
        align_msgs = build_alignment_messages(dummy_paper, "-- code", {}, is_skeleton=True)
        self.assertIn("Keep internal reasoning brief", align_msgs[0]["content"])

        # Verify MiniMaxClient truncation retry expands 32768->65536, then steps reasoning_effort down
        recorded_calls: list[dict] = []

        class _FakeStream:
            def __init__(self, content: str, finish_reason: str):
                self._chunks = [
                    SimpleNamespace(
                        model="MiniMax-M4",
                        choices=[
                            SimpleNamespace(
                                delta=SimpleNamespace(content=content, reasoning_content="x"),
                                finish_reason=finish_reason,
                            )
                        ],
                        usage=SimpleNamespace(prompt_tokens=10, completion_tokens=20, model_dump=lambda: {"prompt_tokens": 10, "completion_tokens": 20}),
                    )
                ]

            def __iter__(self):
                return iter(self._chunks)

        class _FakeCompletions:
            def create(self, **kwargs):
                recorded_calls.append(dict(kwargs))
                if len(recorded_calls) < 3:
                    return _FakeStream("", "length")
                return _FakeStream("```lean\n-- ok\n```", "stop")

        client = MiniMaxClient(api_key="test-key", max_retries=3)
        client.client = SimpleNamespace(chat=SimpleNamespace(completions=_FakeCompletions()))
        resp = client.chat(
            [{"role": "user", "content": "prove"}],
            max_tokens=32768,
            reasoning_effort="medium",
        )
        self.assertEqual(resp["finish_reason"], "stop")
        self.assertEqual(len(recorded_calls), 3)
        self.assertEqual(recorded_calls[0]["max_tokens"], 32768)
        self.assertEqual(recorded_calls[1]["max_tokens"], 65536)
        self.assertEqual(recorded_calls[1]["reasoning_effort"], "medium")
        self.assertEqual(recorded_calls[2]["max_tokens"], 65536)
        self.assertEqual(recorded_calls[2]["reasoning_effort"], "low")


    def test_v042_mathlib_v436_renames_and_safe_import_inference(self) -> None:
        from types import SimpleNamespace
        from pipeline.mathlib_search import (
            collect_v436_migration_hints,
            format_grounding_context,
            infer_missing_safe_imports,
            is_safe_auto_import,
            resolve_compiler_unknowns,
        )
        from pipeline.prompts import LEAN4_V436_SYSTEM_RULES
        from pipeline.skeleton import add_private_imports, prepend_imports_to_snippet

        # 1. Prompt system rules document Lean 4.36 projection/graph/BigOperators renames
        self.assertIn("orthogonalProjectionOnto", LEAN4_V436_SYSTEM_RULES)
        self.assertIn("starProjection", LEAN4_V436_SYSTEM_RULES)
        self.assertIn("Nat.cast_sum", LEAN4_V436_SYSTEM_RULES)
        self.assertIn("SimpleGraph.mem_neighborFinset", LEAN4_V436_SYSTEM_RULES)

        # 2. Stem-rewrite lookup maps deprecated orthogonalProjection_* to real Mathlib v4.36.0 starProjection_*
        err_proj = (
            "Invalid field `sub_orthogonalProjection_mem_orthogonal`: "
            "The environment does not contain `Submodule.sub_orthogonalProjection_mem_orthogonal`\n"
            "Invalid field `orthogonalProjection_add_orthogonalProjection_orthogonal`: "
            "The environment does not contain `Submodule.orthogonalProjection_add_orthogonalProjection_orthogonal`\n"
        )
        hits, _ = resolve_compiler_unknowns(err_proj)
        hit_sigs = "\n".join(h.signature for h in hits)
        self.assertIn("sub_starProjection_mem_orthogonal", hit_sigs)
        self.assertIn("starProjection_add_starProjection_orthogonal", hit_sigs)
        hints = collect_v436_migration_hints(err_proj)
        ctx = format_grounding_context(hits, migration_notes=hints)
        self.assertIn("Mathlib v4.36.0 API Migration Hints", ctx)
        self.assertIn("orthogonalProjectionOnto", ctx)

        # 3. Safe auto-import inference resolves missing tactic + BigOperators cast symbols
        sample_src = (
            "module\n"
            "public import Mathlib.Algebra.BigOperators.Group.Finset.Defs\n"
            "theorem demo (group : Nat) : True := by\n"
            "  rw [Nat.cast_sum]\n"
            "  ring\n"
        )
        fake_chk = SimpleNamespace(
            diagnostics=[
                SimpleNamespace(line=4, col=7, message="Unknown constant `Nat.cast_sum`"),
                SimpleNamespace(line=5, col=3, message="unknown tactic"),
            ],
            combined_output="Unknown constant `Nat.cast_sum`\nunknown tactic",
        )
        inferred = infer_missing_safe_imports(fake_chk, sample_src)
        self.assertIn("Mathlib.Tactic.Ring", inferred)
        self.assertIn("Mathlib.Algebra.BigOperators.Ring.Finset", inferred)
        self.assertNotIn("Mathlib.Tactic.Group", inferred)

        # 4. Security policy: reject umbrella, compiler, fake, or `import all` modules
        for bad in [
            "Mathlib",
            "Mathlib.Tactic",
            "Mathlib.All",
            "Lean.Elab.Command",
            "all Mathlib.Tactic.Ring",
            "Mathlib.Fake.DoesNotExist",
        ]:
            self.assertFalse(is_safe_auto_import(bad), f"Expected reject for {bad}")

        # 5. Private import insertion preserves `module` and never widens `public import`
        updated, added = add_private_imports(sample_src, inferred)
        self.assertEqual(set(added), {"Mathlib.Tactic.Ring", "Mathlib.Algebra.BigOperators.Ring.Finset"})
        self.assertIn("import Mathlib.Tactic.Ring\n", updated)
        self.assertNotIn("public import Mathlib.Tactic.Ring", updated)
        sn = prepend_imports_to_snippet("theorem foo : True := trivial", ["Mathlib.Tactic.Ring"])
        self.assertTrue(sn.startswith("import Mathlib.Tactic.Ring\n"))

    def test_v042_stage_b_auto_import_recovery_real_lean(self) -> None:
        """Real Lean 4.36.0 end-to-end test: Stage B automatically injects verified private
        `import Mathlib.Tactic.Push` & `import Mathlib.Tactic.Tauto` when a candidate proof
        uses `push Not` + `tauto` without writing import lines, proving on Attempt 1 with
        ZERO repair LLM calls and passing full `lake build` + `KernelCheck` audit."""
        from pipeline.checkpoint import CheckpointManager
        from pipeline.ingest import IngestedPaper
        from pipeline.staged_prover import run_staged_prover

        tmp = Path(tempfile.mkdtemp(prefix="test_v042_autoimp_"))
        try:
            proj = tmp / "proj"
            scaffold_paper_project(proj, "v042_demo", lib_name="Paper", force=True)
            ckpt = CheckpointManager(proj / ".source" / "checkpoint.json")
            paper = IngestedPaper(
                paper_id="v042_demo",
                title="Auto-Import Recovery Demo",
                authors=["Tester"],
                source_type="text",
                source_ref="demo.txt",
                arxiv_id=None,
                arxiv_version=None,
                source_dir=proj / ".source",
                source_files=["demo.txt"],
                raw_text="Theorem: De Morgan implication ¬(P ∧ Q) → (¬P ∨ ¬Q).",
                outline_items=[],
                outline_markdown="- Theorem 1",
            )
            plan = {
                "paper_title": "Auto-Import Recovery Demo",
                "paper_summary": "Demo of Stage B private auto-import recovery.",
                "mathlib_queries": [],
                "items": [
                    {
                        "id": "thm_1",
                        "kind": "theorem",
                        "lean_name": "de_morgan_and_tauto",
                        "informal_statement": "¬(P ∧ Q) → (¬P ∨ ¬Q)",
                        "depends_on": [],
                        "source_ref": "Theorem 1",
                    }
                ],
            }
            skeleton_code = (
                "```lean\n"
                "module\n\n"
                "@[expose] public section\n\n"
                "namespace Paper\n\n"
                "-- <<ITEM:thm_1>>\n"
                "theorem de_morgan_and_tauto (P Q : Prop) : ¬(P ∧ Q) → (¬P ∨ ¬Q) := by\n"
                "  sorry\n"
                "-- <</ITEM:thm_1>>\n\n"
                "end Paper\n"
                "```"
            )
            # Candidate intentionally omits `import Mathlib.Tactic.Push` and `import Mathlib.Tactic.Tauto`!
            item_proof_no_imports = (
                "```lean\n"
                "theorem de_morgan_and_tauto (P Q : Prop) : ¬(P ∧ Q) → (¬P ∨ ¬Q) := by\n"
                "  intro h\n"
                "  push Not at h\n"
                "  tauto\n"
                "```"
            )

            call_labels: list[str] = []

            class _MockClient:
                model = "MiniMax-M4-mock"
                reasoning_effort = None

                def chat(self, messages, **kwargs):
                    lbl = str(kwargs.get("progress_label") or "")
                    call_labels.append(lbl)
                    if lbl.startswith("skeleton#init"):
                        return {"content": skeleton_code, "call_tokens": 50, "finish_reason": "stop"}
                    if lbl.startswith("thm_1#1"):
                        return {"content": item_proof_no_imports, "call_tokens": 50, "finish_reason": "stop"}
                    raise AssertionError(f"Unexpected repair LLM call `{lbl}`! Auto-import should prove on Att 1.")

                def usage_summary(self):
                    return {"calls": len(call_labels), "total_tokens": 50 * len(call_labels)}

            _, final_code, audit, items, total_attempts = run_staged_prover(
                paper=paper,
                project_dir=proj,
                lib_name="Paper",
                client=_MockClient(),  # type: ignore[arg-type]
                ckpt=ckpt,
                resume=False,
                force=True,
                max_skeleton_iters=2,
                max_item_iters=3,
                reset_after=2,
                skip_skeleton_audit=True,
                precomputed_plan=plan,
            )
            self.assertEqual(call_labels, ["skeleton#init", "thm_1#1"])
            self.assertEqual(total_attempts, 1)
            self.assertTrue(audit.get("passed"), f"Expected strict audit PASS: {audit}")
            self.assertIn("import Mathlib.Tactic.Push", final_code)
            self.assertIn("import Mathlib.Tactic.Tauto", final_code)
            self.assertNotIn("public import Mathlib.Tactic.Push", final_code)
            self.assertNotIn("public import Mathlib.Tactic.Tauto", final_code)
            self.assertEqual(items[0]["status"], "proved")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)

if __name__ == "__main__":
    unittest.main()
