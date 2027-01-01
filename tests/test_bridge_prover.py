"""Offline unit tests for post-hoc automated BridgeCheck prover (`pipeline/bridge_prover.py`)."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest.mock import patch

from pipeline.bridge_prover import (
    ensure_umbrella_import,
    extract_lean_declaration_context,
    run_bridge_prover,
)
from pipeline.lean_runner import BuildResult, LeanDiagnostic


class _MockBridgeClient:
    def __init__(self, responses: list[str]) -> None:
        self.model = "mock-minimax-m4"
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
        bypass_budget: bool = False,
    ) -> dict[str, Any]:
        content = self._responses.pop(0)
        self.calls.append(
            {
                "progress_label": progress_label,
                "user_content": messages[-1]["content"],
            }
        )
        return {"content": content, "usage": {"total_tokens": 100}}

    def usage_summary(self) -> dict[str, Any]:
        return {"calls": len(self.calls), "total_tokens": len(self.calls) * 100}


class TestBridgeProverUnit(unittest.TestCase):
    def test_extract_lean_declaration_context_and_umbrella_import(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ref = root / "Upstream.lean"
            ref.write_text(
                "module\n"
                "/-- Unrelated helper. -/\n"
                "def unrelated (n : Nat) : Nat := n\n\n"
                "/-- Target conjecture predicate. -/\n"
                "def TargetConjecture (n : Nat) : Prop := n = 0\n\n"
                "/-- Another helper. -/\n"
                "theorem another : True := trivial\n",
                encoding="utf-8",
            )
            ctx = extract_lean_declaration_context([ref], target_decls=["TargetConjecture"])
            self.assertIn("TargetConjecture", ctx)
            self.assertIn("Target conjecture predicate", ctx)
            self.assertNotIn("def unrelated", ctx)

            umb = root / "Paper.lean"
            umb.write_text("module\n\npublic import Paper.Main\n", encoding="utf-8")
            self.assertTrue(ensure_umbrella_import(umb, "Paper.BridgeCheck"))
            self.assertFalse(ensure_umbrella_import(umb, "Paper.BridgeCheck"))
            self.assertEqual(
                umb.read_text(encoding="utf-8"),
                "module\n\npublic import Paper.Main\npublic import Paper.BridgeCheck\n",
            )

    def test_run_bridge_prover_preflight_repair_and_linter_polish(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proj = root / "proj"
            (proj / "Paper").mkdir(parents=True)
            (proj / "Paper.lean").write_text("module\n\npublic import Paper.Main\n", encoding="utf-8")
            (proj / "Paper" / "Main.lean").write_text(
                "module\n@[expose] public section\nnamespace Paper\ntheorem main_ok : True := trivial\nend Paper\n",
                encoding="utf-8",
            )
            ref = root / "GoogleRef.lean"
            ref.write_text("def TargetClaim : Prop := True\n", encoding="utf-8")

            # Attempt 1: violates preflight (contains sorry) -> triggers repair 1
            bad_sorry = "```lean\nmodule\npublic import Paper.Main\ntheorem bridge_ok : True := by sorry\n```"
            # Attempt 2: clean compile, but linter reports missing docstring -> triggers lint polish 1
            no_doc = (
                "```lean\nmodule\npublic import Paper.Main\n@[expose] public section\n"
                "namespace GoogleVerbatim\ndef targetClaim : Prop := True\n"
                "theorem bridge_ok : targetClaim := Paper.main_ok\nend GoogleVerbatim\n```"
            )
            # Lint polish 1: clean docstring + passes 5-layer audit
            polished = (
                "```lean\nmodule\npublic import Paper.Main\n@[expose] public section\n"
                "namespace GoogleVerbatim\n/-- Verbatim target claim. -/\ndef targetClaim : Prop := True\n"
                "/-- Bridge proof. -/\ntheorem bridge_ok : targetClaim := Paper.main_ok\nend GoogleVerbatim\n```"
            )

            client = _MockBridgeClient([bad_sorry, no_doc, polished])
            audit_calls = [
                {"passed": False, "linter_audit": {"ok": False, "issues": [{"decl": "GoogleVerbatim.bridge_ok", "linter": "docBlame"}]}},
                {"passed": True, "linter_audit": {"ok": True, "issues": []}},
            ]

            with (
                patch("pipeline.bridge_prover.run_lean_check_file") as m_chk,
                patch("pipeline.bridge_prover.run_lake_build") as m_bld,
                patch("pipeline.bridge_prover.run_compliance_audit") as m_aud,
            ):
                m_chk.return_value = BuildResult(ok=True, returncode=0, duration_sec=0.1, stdout="", stderr="", diagnostics=[])
                m_bld.return_value = BuildResult(ok=True, returncode=0, duration_sec=0.1, stdout="", stderr="", diagnostics=[])
                m_aud.side_effect = audit_calls

                res = run_bridge_prover(
                    project_dir=proj,
                    google_files=[ref],
                    target_decls=["TargetClaim"],
                    max_iters=4,
                    max_lint_iters=2,
                    client_override=client,
                )

            self.assertTrue(res["passed"], res)
            self.assertTrue(res["compiled"])
            self.assertEqual([c["progress_label"] for c in client.calls], ["bridge#init", "bridge#rep1", "bridge#lint1"])
            self.assertIn("public import Paper.BridgeCheck", (proj / "Paper.lean").read_text(encoding="utf-8"))
            self.assertIn("/-- Bridge proof. -/", (proj / "Paper" / "BridgeCheck.lean").read_text(encoding="utf-8"))



    def test_run_bridge_prover_compiler_failure_repair_and_resume(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proj = root / "proj"
            (proj / "Paper").mkdir(parents=True)
            (proj / "Paper.lean").write_text("module\n\npublic import Paper.Main\n", encoding="utf-8")
            (proj / "Paper" / "Main.lean").write_text(
                "module\n@[expose] public section\nnamespace Paper\ntheorem main_ok : True := trivial\nend Paper\n",
                encoding="utf-8",
            )
            # Pre-seed an existing draft BridgeCheck.lean to test --resume + real failed BuildResult path
            (proj / "Paper" / "BridgeCheck.lean").write_text(
                "module\npublic import Paper.Main\n@[expose] public section\n"
                "namespace GoogleVerbatim\n/-- Target. -/\ndef targetClaim : Prop := True\n"
                "/-- Bridge. -/\ntheorem bridge_ok : targetClaim := unknownIdent\nend GoogleVerbatim\n",
                encoding="utf-8",
            )
            ref = root / "GoogleRef.lean"
            ref.write_text("def TargetClaim : Prop := True\n", encoding="utf-8")

            fixed = (
                "```lean\nmodule\npublic import Paper.Main\n@[expose] public section\n"
                "namespace GoogleVerbatim\n/-- Target. -/\ndef targetClaim : Prop := True\n"
                "/-- Bridge. -/\ntheorem bridge_ok : targetClaim := Paper.main_ok\nend GoogleVerbatim\n```"
            )
            client = _MockBridgeClient([fixed])
            fail_res = BuildResult(
                ok=False,
                returncode=1,
                duration_sec=0.2,
                stdout="Paper/BridgeCheck.lean:6:36: error: unknown identifier 'unknownIdent'",
                stderr="",
                diagnostics=[
                    LeanDiagnostic(
                        file="Paper/BridgeCheck.lean",
                        line=6,
                        col=36,
                        severity="error",
                        message="unknown identifier 'unknownIdent'",
                    )
                ],
            )
            ok_res = BuildResult(ok=True, returncode=0, duration_sec=0.1, stdout="", stderr="", diagnostics=[])

            with (
                patch("pipeline.bridge_prover.run_lean_check_file", side_effect=[fail_res, ok_res]),
                patch("pipeline.bridge_prover.run_lake_build", return_value=ok_res),
                patch("pipeline.bridge_prover.run_compliance_audit", return_value={"passed": True, "linter_audit": {"ok": True, "issues": []}}),
                patch("pipeline.bridge_prover.infer_missing_safe_imports", return_value=[]),
                patch("pipeline.bridge_prover.resolve_compiler_unknowns", return_value=([], {})),
            ):
                res = run_bridge_prover(
                    project_dir=proj,
                    google_files=[ref],
                    target_decls=["TargetClaim"],
                    max_iters=4,
                    staged=False,
                    resume=True,
                    client_override=client,
                )

            self.assertTrue(res["passed"], res)
            self.assertEqual([c["progress_label"] for c in client.calls], ["bridge#rep1"])
            self.assertIn("unknownIdent", client.calls[0]["user_content"])



    def test_parse_decls_closers_and_per_theorem_staged_repair(self) -> None:
        from pipeline.bridge_prover import compute_open_end_closers, parse_top_level_decls

        sample = (
            "module\n"
            "@[expose] public section\n"
            "namespace GoogleVerbatim\n"
            "/-- Target def. -/\n"
            "def targetDef : Nat := 1\n\n"
            "/-- First broken theorem. -/\n"
            "theorem thm_one : targetDef = 1 := by\n"
            "  exact bad1\n\n"
            "/-- Second broken theorem. -/\n"
            "theorem thm_two : targetDef = 1 := by\n"
            "  exact bad2\n"
            "end GoogleVerbatim\n"
        )
        spans = parse_top_level_decls(sample)
        self.assertEqual([(s.kind, s.name) for s in spans], [("def", "targetDef"), ("theorem", "thm_one"), ("theorem", "thm_two")])
        self.assertIn("/-- First broken theorem. -/", spans[1].text)
        self.assertEqual(compute_open_end_closers(sample, spans[1].start_line), ["end GoogleVerbatim"])

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proj = root / "proj"
            (proj / "Paper").mkdir(parents=True)
            (proj / "Paper.lean").write_text("module\n\npublic import Paper.Main\n", encoding="utf-8")
            (proj / "Paper" / "Main.lean").write_text(
                "module\n@[expose] public section\nnamespace Paper\ntheorem main_ok : True := trivial\nend Paper\n",
                encoding="utf-8",
            )
            (proj / "Paper" / "BridgeCheck.lean").write_text(sample, encoding="utf-8")
            ref = root / "GoogleRef.lean"
            ref.write_text("def targetDef : Nat := 1\n", encoding="utf-8")

            fix1 = "```lean\n/-- First broken theorem. -/\ntheorem thm_one : targetDef = 1 := by\n  rfl\n```"
            fix2 = "```lean\n/-- Second broken theorem. -/\ntheorem thm_two : targetDef = 1 := by\n  rfl\n```"
            client = _MockBridgeClient([fix1, fix2])

            def _fake_check(pdir: Path, rel: str, allow_sorry: bool = False) -> BuildResult:
                text = (pdir / rel).read_text(encoding="utf-8")
                diags: list[LeanDiagnostic] = []
                for ln, line in enumerate(text.splitlines(), 1):
                    if "bad1" in line:
                        diags.append(LeanDiagnostic(file=rel, line=ln, col=9, severity="error", message="unknown identifier 'bad1'"))
                    if "bad2" in line:
                        diags.append(LeanDiagnostic(file=rel, line=ln, col=9, severity="error", message="unknown identifier 'bad2'"))
                return BuildResult(ok=(len(diags) == 0), returncode=(0 if not diags else 1), duration_sec=0.05, stdout="", stderr="", diagnostics=diags)

            ok_res = BuildResult(ok=True, returncode=0, duration_sec=0.05, stdout="", stderr="", diagnostics=[])
            with (
                patch("pipeline.bridge_prover.run_lean_check_file", side_effect=_fake_check),
                patch("pipeline.bridge_prover.run_lake_build", return_value=ok_res),
                patch("pipeline.bridge_prover.run_compliance_audit", return_value={"passed": True, "linter_audit": {"ok": True, "issues": []}}),
                patch("pipeline.bridge_prover.resolve_compiler_unknowns", return_value=([], {})),
            ):
                res = run_bridge_prover(
                    project_dir=proj,
                    google_files=[ref],
                    target_decls=["targetDef"],
                    max_theorem_iters=3,
                    staged=True,
                    resume=True,
                    client_override=client,
                )

            self.assertTrue(res["passed"], res)
            self.assertEqual([c["progress_label"] for c in client.calls], ["bridge#thm#thm_one#r1", "bridge#thm#thm_two#r1"])
            final_txt = (proj / "Paper" / "BridgeCheck.lean").read_text(encoding="utf-8")
            self.assertNotIn("bad1", final_txt)
            self.assertNotIn("bad2", final_txt)
            self.assertIn("end GoogleVerbatim", final_txt)
            self.assertFalse((proj / "Paper" / "_BridgeCheckPrefix.lean").exists())



    def test_local_context_skip_and_continue_and_fresh_reset_pass2(self) -> None:
        from pipeline.bridge_prover import extract_compact_local_context

        local_src = (
            "module\n"
            "@[expose] public section\n"
            "namespace Paper\n"
            "/-- Local helper def. -/\n"
            "def localTarget (x : Nat) : Nat := x + 1\n\n"
            "/-- Local main theorem. -/\n"
            "theorem local_main : localTarget 0 = 1 := by\n"
            "  have h1 : 0 + 1 = 1 := rfl\n"
            "  exact h1\n"
            "end Paper\n"
        )
        ctx = extract_compact_local_context([("Paper.Main", "Paper/Main.lean", local_src)])
        self.assertIn("def localTarget (x : Nat) : Nat := x + 1", ctx)
        self.assertIn("theorem local_main : localTarget 0 = 1 := by", ctx)
        self.assertNotIn("have h1 : 0 + 1 = 1", ctx)

        sample = (
            "module\n"
            "public import Paper.Main\n"
            "@[expose] public section\n"
            "namespace GoogleVerbatim\n"
            "/-- Target def. -/\n"
            "def targetDef : Nat := 1\n\n"
            "/-- First stubborn theorem. -/\n"
            "theorem thm_one : targetDef = 1 := by\n"
            "  exact bad1\n\n"
            "/-- Second easy theorem. -/\n"
            "theorem thm_two : targetDef = 1 := by\n"
            "  exact bad2\n"
            "end GoogleVerbatim\n"
        )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proj = root / "proj"
            (proj / "Paper").mkdir(parents=True)
            (proj / "Paper.lean").write_text("module\n\npublic import Paper.Main\n", encoding="utf-8")
            (proj / "Paper" / "Main.lean").write_text(local_src, encoding="utf-8")
            (proj / "Paper" / "BridgeCheck.lean").write_text(sample, encoding="utf-8")
            ref = root / "GoogleRef.lean"
            ref.write_text("def targetDef : Nat := 1\n", encoding="utf-8")

            # Pass 1: thm_one fails both attempts (max_theorem_iters=2) -> skipped!
            #         thm_two fixes on attempt 1 even while thm_one still fails above it!
            # Pass 2: thm_one retried with Fresh Strategy Reset -> fixed!
            still_bad1 = "```lean\n/-- First stubborn theorem. -/\ntheorem thm_one : targetDef = 1 := by\n  exact bad1\n```"
            fix2 = "```lean\n/-- Second easy theorem. -/\ntheorem thm_two : targetDef = 1 := by\n  rfl\n```"
            fix1 = "```lean\n/-- First stubborn theorem. -/\ntheorem thm_one : targetDef = 1 := by\n  rfl\n```"
            client = _MockBridgeClient([still_bad1, still_bad1, fix2, fix1])

            def _fake_check(pdir: Path, rel: str, allow_sorry: bool = False) -> BuildResult:
                text = (pdir / rel).read_text(encoding="utf-8")
                diags: list[LeanDiagnostic] = []
                for ln, line in enumerate(text.splitlines(), 1):
                    if "bad1" in line:
                        diags.append(LeanDiagnostic(file=rel, line=ln, col=9, severity="error", message="unknown identifier 'bad1'"))
                    if "bad2" in line:
                        diags.append(LeanDiagnostic(file=rel, line=ln, col=9, severity="error", message="unknown identifier 'bad2'"))
                return BuildResult(ok=(len(diags) == 0), returncode=(0 if not diags else 1), duration_sec=0.05, stdout="", stderr="", diagnostics=diags)

            ok_res = BuildResult(ok=True, returncode=0, duration_sec=0.05, stdout="", stderr="", diagnostics=[])
            with (
                patch("pipeline.bridge_prover.run_lean_check_file", side_effect=_fake_check),
                patch("pipeline.bridge_prover.run_lake_build", return_value=ok_res),
                patch("pipeline.bridge_prover.run_compliance_audit", return_value={"passed": True, "linter_audit": {"ok": True, "issues": []}}),
                patch("pipeline.bridge_prover.resolve_compiler_unknowns", return_value=([], {})),
            ):
                res = run_bridge_prover(
                    project_dir=proj,
                    google_files=[ref],
                    target_decls=["targetDef"],
                    max_iters=4,
                    max_theorem_iters=2,
                    staged=True,
                    resume=True,
                    client_override=client,
                )

            self.assertTrue(res["passed"], res)
            self.assertEqual(
                [c["progress_label"] for c in client.calls],
                [
                    "bridge#thm#thm_one#r1",
                    "bridge#thm#thm_one#r2",
                    "bridge#thm#thm_two#r1",
                    "bridge#thm#thm_one#r1",
                ],
            )
            # Local module definition must be visible in per-theorem prompt
            self.assertIn("def localTarget (x : Nat) : Nat := x + 1", client.calls[0]["user_content"])
            # Pass 2 on thm_one must trigger Fresh Strategy Reset
            self.assertIn("FRESH STRATEGY RESET", client.calls[3]["user_content"])
            final_txt = (proj / "Paper" / "BridgeCheck.lean").read_text(encoding="utf-8")
            self.assertNotIn("bad1", final_txt)
            self.assertNotIn("bad2", final_txt)

    def test_stalled_theorems_stop_cleanly_without_monolithic_rewrite(self) -> None:
        sample = (
            "module\n"
            "public import Paper.Main\n"
            "@[expose] public section\n"
            "namespace GoogleVerbatim\n"
            "/-- Target def. -/\n"
            "def targetDef : Nat := 1\n\n"
            "/-- Always stubborn theorem. -/\n"
            "theorem thm_one : targetDef = 1 := by\n"
            "  exact bad1\n\n"
            "/-- Second easy theorem. -/\n"
            "theorem thm_two : targetDef = 1 := by\n"
            "  exact bad2\n"
            "end GoogleVerbatim\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            proj = root / "proj"
            (proj / "Paper").mkdir(parents=True)
            (proj / "Paper.lean").write_text("module\n\npublic import Paper.Main\n", encoding="utf-8")
            (proj / "Paper" / "Main.lean").write_text(
                "module\n@[expose] public section\nnamespace Paper\ntheorem main_ok : True := trivial\nend Paper\n",
                encoding="utf-8",
            )
            (proj / "Paper" / "BridgeCheck.lean").write_text(sample, encoding="utf-8")
            ref = root / "GoogleRef.lean"
            ref.write_text("def targetDef : Nat := 1\n", encoding="utf-8")

            still_bad1 = "```lean\n/-- Always stubborn theorem. -/\ntheorem thm_one : targetDef = 1 := by\n  exact bad1\n```"
            fix2 = "```lean\n/-- Second easy theorem. -/\ntheorem thm_two : targetDef = 1 := by\n  rfl\n```"
            # Pass 1: thm_one fails (1 iter), thm_two fixes; Pass 2: thm_one fails (1 iter) -> stops cleanly!
            client = _MockBridgeClient([still_bad1, fix2, still_bad1])

            def _fake_check(pdir: Path, rel: str, allow_sorry: bool = False) -> BuildResult:
                text = (pdir / rel).read_text(encoding="utf-8")
                diags: list[LeanDiagnostic] = []
                for ln, line in enumerate(text.splitlines(), 1):
                    if "bad1" in line:
                        diags.append(LeanDiagnostic(file=rel, line=ln, col=9, severity="error", message="unknown identifier 'bad1'"))
                    if "bad2" in line:
                        diags.append(LeanDiagnostic(file=rel, line=ln, col=9, severity="error", message="unknown identifier 'bad2'"))
                return BuildResult(ok=(len(diags) == 0), returncode=(0 if not diags else 1), duration_sec=0.05, stdout="", stderr="", diagnostics=diags)

            with (
                patch("pipeline.bridge_prover.run_lean_check_file", side_effect=_fake_check),
                patch("pipeline.bridge_prover.resolve_compiler_unknowns", return_value=([], {})),
            ):
                res = run_bridge_prover(
                    project_dir=proj,
                    google_files=[ref],
                    target_decls=["targetDef"],
                    max_iters=4,
                    max_theorem_iters=1,
                    staged=True,
                    resume=True,
                    client_override=client,
                )

            self.assertFalse(res["passed"])
            self.assertEqual(res["fixed_theorems"], ["thm_two"])
            self.assertEqual(res["stalled_theorems"], ["thm_one"])
            # Must NOT invoke slow monolithic bridge#rep* fallback
            self.assertTrue(all(not c["progress_label"].startswith("bridge#rep") for c in client.calls))
            final_txt = (proj / "Paper" / "BridgeCheck.lean").read_text(encoding="utf-8")
            self.assertNotIn("bad2", final_txt)


    def test_parse_decls_preserves_attributes_without_splitting_simp(self) -> None:
        from pipeline.bridge_prover import parse_top_level_decls

        sample = (
            "module\n"
            "namespace GoogleVerbatim\n"
            "@[simp]\n"
            "private theorem helper_a : True := by\n"
            "  trivial\n\n"
            "@[simp]\n"
            "private theorem helper_b : True := by\n"
            "  exact bad_b\n\n"
            "/-- Public theorem after simp helpers. -/\n"
            "theorem pub_c : True := trivial\n"
            "end GoogleVerbatim\n"
        )
        spans = parse_top_level_decls(sample)
        self.assertEqual([s.name for s in spans], ["helper_a", "helper_b", "pub_c"])
        self.assertTrue(spans[0].text.startswith("@[simp]"))
        self.assertFalse(spans[0].text.rstrip().endswith("@[simp]"))
        self.assertTrue(spans[1].text.startswith("@[simp]"))
        self.assertEqual(spans[1].start_line, 7)
        self.assertEqual(spans[1].end_line, 9)
        self.assertTrue(spans[2].text.startswith("/-- Public theorem"))


    def test_bigexpect_notation_hint(self) -> None:
        from pipeline.mathlib_search import collect_v436_migration_hints
        hints = collect_v436_migration_hints(
            "error: elaboration function for `_private.Paper.BridgeCheck.0.term𝔼_` has not been implemented"
        )
        self.assertTrue(any("Mathlib.Algebra.BigOperators.Expect" in h for h in hints))

    def test_implicit_transparency_and_over_intro_hints(self) -> None:
        from pipeline.mathlib_search import collect_v436_migration_hints

        diag = (
            "Note: The target expression is not type-correct under the `implicit` transparency level.\n"
            "Type mismatch: hsub has type Foo of sort `Type` but is expected to have type A ⊆ B of sort `Prop`"
        )
        hints = collect_v436_migration_hints(diag)
        joined = "\n".join(hints)
        self.assertIn("OUTER terms BEFORE inner ones", joined)
        self.assertIn("Over-`intro` pitfall", joined)

        from pipeline.lean_runner import parse_lean_diagnostics
        long_diag = (
            "error: Paper/BridgeCheck.lean:535:12: Tactic `rewrite` failed\n"
            + "".join(f"h{i} : Nat\n" for i in range(25))
            + "⊢ Foo = Bar\n\n"
            + "Note: The target expression is not type-correct under the `implicit` transparency level.\n"
            + "Full error:\n  Application type mismatch\n"
        )
        parsed = parse_lean_diagnostics(long_diag)
        self.assertEqual(len(parsed), 1)
        self.assertIn("⊢ Foo = Bar", parsed[0].message)
        self.assertIn("implicit` transparency level", parsed[0].message)
        self.assertIn("Application type mismatch", parsed[0].message)

    def test_metric_space_of_dist_hint(self) -> None:
        from pipeline.mathlib_search import collect_v436_migration_hints
        notes = collect_v436_migration_hints("Unknown constant `MetricSpace.ofDist`")
        self.assertTrue(any("@[instance_reducible]" in n and "MetricSpace α where" in n for n in notes))
        notes2 = collect_v436_migration_hints("Definition `xorMetricSpace` of class type is semireducible")
        self.assertTrue(any("@[instance_reducible]" in n for n in notes2))

    def test_max_rec_depth_finset_hint(self) -> None:
        from pipeline.mathlib_search import collect_v436_migration_hints
        notes = collect_v436_migration_hints("error: maximum recursion depth has been reached")
        self.assertTrue(any("Finset.biUnion" in n and "maxRecDepth" in n for n in notes))

    def test_decimal_dot_and_interval_bisection_hints(self) -> None:
        from pipeline.mathlib_search import collect_v436_migration_hints
        from pipeline.prompts import LEAN4_V436_SYSTEM_RULES

        notes_dot = collect_v436_migration_hints(
            "error: unexpected identifier after decimal point; consider parenthesizing the number"
        )
        self.assertTrue(any("Nat.factorial 8" in n for n in notes_dot))

        notes_nlin = collect_v436_migration_hints(
            "error: nlinarith failed to find a contradiction"
        )
        self.assertTrue(any("recursive bisection checker" in n and "integer-scaled" in n for n in notes_nlin))
        self.assertIn("recursive bisection checker", LEAN4_V436_SYSTEM_RULES)
        self.assertIn("Nat.factorial 8", LEAN4_V436_SYSTEM_RULES)

    def test_continuous_finset_sum_and_iscompact_univ_pi_hints(self) -> None:
        from pipeline.mathlib_search import collect_v436_migration_hints

        notes1 = collect_v436_migration_hints("Unknown identifier `continuous_finset_sum`")
        self.assertTrue(any("continuous_finsetSum" in n and "Mathlib.Topology.Algebra.Monoid" in n for n in notes1))

        notes2 = collect_v436_migration_hints("Type mismatch ... isCompact_univ_pi ... isCompact_univ")
        self.assertTrue(any("isCompact_univ_pi (fun _ => isCompact_Icc)" in n for n in notes2))

    def test_prompts_include_pure_nat_and_finite_bool_kernel_guidance(self) -> None:
        from pipeline.prompts import LEAN4_V436_SYSTEM_RULES, build_item_decompose_messages
        from pipeline.ingest import IngestedPaper

        self.assertIn("pure-`ℕ`", LEAN4_V436_SYSTEM_RULES)
        self.assertIn("pos : ℕ", LEAN4_V436_SYSTEM_RULES)
        self.assertIn("computable `Bool` functions on `Fin n`", LEAN4_V436_SYSTEM_RULES)
        paper = IngestedPaper(
            paper_id="test_paper",
            title="Test",
            authors=["Tester"],
            source_type="tex",
            source_ref="test.tex",
            arxiv_id="",
            arxiv_version="",
            source_dir=Path("/tmp"),
            source_files=[],
            raw_text="Test",
            outline_items=[],
            outline_markdown="",
        )
        msgs = build_item_decompose_messages(
            paper, None, "module", "lem_1", "foo", "theorem foo : True := by sorry", "err", ""
        )
        self.assertIn("private def", msgs[1]["content"])
        self.assertIn("2 to 6", msgs[1]["content"])


    def test_dif_pos_deprecation_hint(self) -> None:
        from pipeline.mathlib_search import collect_v436_migration_hints

        hints = collect_v436_migration_hints("`dif_pos` has been deprecated: Use `dite_eq_left` instead")
        self.assertTrue(any("↓reduceDIte" in h for h in hints))


    def test_chat_auto_escalate_on_truncation_flag(self) -> None:
        import inspect
        from pipeline.llm_client import LLMClient

        sig = inspect.signature(LLMClient.chat)
        self.assertIn("auto_escalate_on_truncation", sig.parameters)
        self.assertTrue(sig.parameters["auto_escalate_on_truncation"].default)


    def test_sanitize_nonexistent_mathlib_imports(self) -> None:
        from pipeline.bridge_prover import sanitize_nonexistent_mathlib_imports

        src = (
            "module\n\n"
            "public import Paper.Main\n"
            "import Mathlib.Combinatorics.SimpleGraph.Connectivity\n"
            "import Mathlib.Data.Matrix.Det\n"
            "import Mathlib.Data.Real.Basic\n"
        )
        bad = {
            "Mathlib.Combinatorics.SimpleGraph.Connectivity": [
                "Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected",
                "Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite",
            ],
            "Mathlib.Data.Matrix.Det": ["Mathlib.Data.Matrix.Det.Basic"],
        }
        out, actions = sanitize_nonexistent_mathlib_imports(src, bad)
        self.assertNotIn("Mathlib.Combinatorics.SimpleGraph.Connectivity\n", out)
        self.assertIn("import Mathlib.Data.Matrix.Det.Basic", out)
        self.assertIn("import Mathlib.Data.Real.Basic", out)
        self.assertEqual(len(actions), 2)

    def test_std_symm_hint_and_def_repair_prompt_includes_upstream(self) -> None:
        from pipeline.bridge_prover import DeclSpan, build_bridge_theorem_repair_messages
        from pipeline.mathlib_search import collect_v436_migration_hints

        hints = collect_v436_migration_hints("⊢ Std.Symm fun u v => ...")
        self.assertTrue(any("SimpleGraph" in h and "symm" in h for h in hints))

        sp = DeclSpan(kind="def", name="cGraph", start_line=10, end_line=18, text="def cGraph := ...")
        msgs = build_bridge_theorem_repair_messages(
            prefix_code="module\npublic import Paper.Main\n",
            target_span=sp,
            diagnostics_text="L12: Std.Symm",
            mathlib_hints="",
            out_module="Paper.BridgeCheck",
            attempt=1,
            upstream_context="def cGraph {m : Nat} := ...",
        )
        self.assertIn("Upstream Reference Definitions", msgs[1]["content"])
        self.assertIn("SINGLE failing def `cGraph`", msgs[1]["content"])

    def test_public_import_hoisting_and_upgrade_for_def_repair(self) -> None:
        from pipeline.bridge_prover import _inject_missing_imports
        from pipeline.skeleton import hoist_imports

        base = "module\n\npublic import Paper.Main\nimport Mathlib.Tactic.Ring\n\n@[expose] public section\n"
        snip = "public import Mathlib.Combinatorics.SimpleGraph.Metric\n\ndef f := 1\n"
        hoisted, body = hoist_imports(base, snip, allow_public_imports=True)
        self.assertIn("public import Mathlib.Combinatorics.SimpleGraph.Metric", hoisted)
        self.assertEqual(body, "def f := 1")

        upgraded = _inject_missing_imports(
            "module\n\nimport Mathlib.Combinatorics.SimpleGraph.Metric\n",
            ["Mathlib.Combinatorics.SimpleGraph.Metric"],
            public=True,
        )
        self.assertIn("public import Mathlib.Combinatorics.SimpleGraph.Metric", upgraded)
        self.assertNotIn("\nimport Mathlib.Combinatorics.SimpleGraph.Metric", upgraded)

    def test_parse_top_level_decls_includes_named_and_anonymous_instances(self) -> None:
        from pipeline.bridge_prover import parse_top_level_decls

        src = (
            "module\n\n"
            "private instance myDec (x : Nat) : Decidable (x = 0) :=\n"
            "  inferInstance\n\n"
            "instance : Inhabited Nat := ⟨0⟩\n\n"
            "theorem ok : True := trivial\n"
        )
        spans = parse_top_level_decls(src)
        self.assertEqual([(s.kind, s.name) for s in spans], [
            ("instance", "myDec"),
            ("instance", "instance_L6"),
            ("theorem", "ok"),
        ])


    def test_max_heartbeats_and_free_vars_bitmask_hints(self) -> None:
        from pipeline.mathlib_search import collect_v436_migration_hints
        from pipeline.prompts import LEAN4_V436_SYSTEM_RULES

        hb_notes = collect_v436_migration_hints(
            "error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached"
        )
        self.assertTrue(any("Finset.powersetCard" in n and "Pure-`Nat` Bitmask" in n for n in hb_notes))

        fv_notes = collect_v436_migration_hints(
            "error: Expected type must not contain free variables"
        )
        self.assertTrue(any("decide +revert" in n for n in fv_notes))
        self.assertIn("Finset.powersetCard", LEAN4_V436_SYSTEM_RULES)



    def test_detect_truncated_bridge_tail_preserves_clean_prefix(self) -> None:
        from pipeline.bridge_prover import detect_truncated_bridge_tail

        truncated = (
            "namespace GoogleVerbatim\n"
            "theorem ok_thm : True := trivial\n\n"
            "/-- Incomplete doc --/\n"
            "theorem broken_tail (k : ℕ) :\n"
            "    GoogleVer\n"
        )
        is_t, prefix, reason = detect_truncated_bridge_tail(truncated)
        self.assertTrue(is_t)
        self.assertIn("broken_tail", reason)
        self.assertIn("theorem ok_thm : True := trivial", prefix)
        self.assertNotIn("broken_tail", prefix)

        complete = (
            "namespace GoogleVerbatim\n"
            "theorem ok_thm : True := trivial\n"
            "end GoogleVerbatim\n"
        )
        is_t2, _, _ = detect_truncated_bridge_tail(complete)
        self.assertFalse(is_t2)



    def test_nat_lattice_auto_import_and_hint_for_sinf_ssup(self) -> None:
        import tempfile
        from types import SimpleNamespace
        from pipeline.mathlib_search import collect_v436_migration_hints, infer_missing_safe_imports

        msg = "failed to synthesize instance\n  SupSet ℕ"
        notes = collect_v436_migration_hints(msg)
        self.assertTrue(any("Mathlib.Order.Lattice.Nat" in n for n in notes))
        chk = SimpleNamespace(
            diagnostics=[SimpleNamespace(message=msg, line=1, col=1)],
            combined_output=msg,
        )
        with tempfile.TemporaryDirectory() as td:
            fake_ml = Path(td)
            (fake_ml / "Mathlib" / "Order" / "Lattice").mkdir(parents=True)
            (fake_ml / "Mathlib" / "Order" / "Lattice" / "Nat.lean").write_text("", encoding="utf-8")
            mods = infer_missing_safe_imports(chk, "def f : ℕ := sSup ∅\n", mathlib_dir=fake_ml / "Mathlib")
        self.assertIn("Mathlib.Order.Lattice.Nat", mods)


    def test_bisect_hanging_decl_skips_pure_defs_and_finds_hanging_theorem(self) -> None:
        import tempfile
        from unittest.mock import patch
        from pipeline.bridge_prover import _bisect_hanging_decl, parse_top_level_decls
        from pipeline.lean_runner import BuildResult

        code = (
            "namespace GoogleVerbatim\n"
            "def PureSpec (n : Nat) : Prop := n = n\n"
            "end GoogleVerbatim\n\n"
            "theorem fast_thm : True := by\n"
            "  trivial\n\n"
            "theorem slow_thm : True := by\n"
            "  trivial\n"
        )
        decls = parse_top_level_decls(code)
        seen_prefixes = []

        def fake_check(project_dir, rel_file, allow_sorry=True, timeout=25):
            txt = (project_dir / rel_file).read_text(encoding="utf-8")
            seen_prefixes.append(txt)
            rc = 124 if "theorem slow_thm" in txt else 0
            return BuildResult(ok=(rc == 0), returncode=rc, diagnostics=[], stdout="", stderr="", duration_sec=0.1)

        with tempfile.TemporaryDirectory() as td, patch("pipeline.bridge_prover.run_lean_check_file", side_effect=fake_check):
            (Path(td) / "Paper").mkdir()
            hung = _bisect_hanging_decl(Path(td), "Paper/BridgeCheck.lean", code, decls, timeout_per_probe=10)
        self.assertIsNotNone(hung)
        self.assertEqual(hung.name, "slow_thm")
        self.assertTrue(len(seen_prefixes) >= 2 and all("theorem fast_thm" in txt for txt in seen_prefixes[1:]))

    def test_hanging_theorem_repair_measures_prefix_baseline_and_accepts_fix(self) -> None:
        import tempfile
        from unittest.mock import patch
        from pipeline.bridge_prover import _repair_bridge_per_theorem
        from pipeline.lean_runner import BuildResult, LeanDiagnostic

        code = (
            "namespace Demo\n"
            "theorem earlier_broken : True := by\n"
            "  exact bad_ident\n\n"
            "theorem hanging_thm : True := by\n"
            "  simpa using trivial\n"
            "end Demo\n"
        )

        class FakeClient:
            def __init__(self):
                self.calls = 0

            def chat(self, msgs, **kwargs):
                self.calls += 1
                if self.calls == 1:
                    return {"content": "```lean\ntheorem hanging_thm : True := by\n  trivial\n```"}
                return {"content": "```lean\ntheorem earlier_broken : True := by\n  trivial\n```"}

        def fake_check(project_dir, rel_file, allow_sorry=False, timeout=90):
            txt = (project_dir / rel_file).read_text(encoding="utf-8")
            if "simpa using trivial" in txt:
                return BuildResult(ok=False, returncode=124, diagnostics=[], stdout="", stderr="timeout", duration_sec=90.0)
            if "exact bad_ident" in txt:
                ln = next((i + 1 for i, l in enumerate(txt.splitlines()) if "exact bad_ident" in l), 3)
                return BuildResult(
                    ok=False,
                    returncode=1,
                    diagnostics=[LeanDiagnostic(file=rel_file, line=ln, col=3, severity="error", message="unknown identifier `bad_ident`")],
                    stdout="",
                    stderr="",
                    duration_sec=0.2,
                )
            return BuildResult(ok=True, returncode=0, diagnostics=[], stdout="", stderr="", duration_sec=0.2)

        with tempfile.TemporaryDirectory() as td:
            pdir = Path(td)
            (pdir / "Paper").mkdir()
            out_path = pdir / "Paper" / "BridgeCheck.lean"
            out_path.write_text(code, encoding="utf-8")
            client = FakeClient()
            with patch("pipeline.bridge_prover.run_lean_check_file", side_effect=fake_check):
                outcome = _repair_bridge_per_theorem(
                    project_dir=pdir,
                    rel_file="Paper/BridgeCheck.lean",
                    out_path=out_path,
                    out_module="Paper.BridgeCheck",
                    current_code=code,
                    client=client,
                    temperature=0.0,
                    reasoning_effort="low",
                    max_theorem_iters=2,
                )
        self.assertTrue(outcome.compiled_ok)
        self.assertEqual(outcome.fixed_names, ["hanging_thm", "earlier_broken"])

    def test_extract_lean_declaration_context_preserves_mathlib_imports_open_and_variables(self) -> None:
        import tempfile
        from pathlib import Path
        from pipeline.bridge_prover import extract_lean_declaration_context

        with tempfile.TemporaryDirectory() as td:
            f = Path(td) / "Upstream.lean"
            f.write_text(
                "module\n"
                "public import Mathlib.Algebra.Group.Pointwise.Finset.Basic\n"
                "public import PaperLib.Foo\n"
                "open scoped Finset Pointwise\n"
                "variable {G : Type*} [Group G] [DecidableEq G]\n"
                "def IsMulDominant (A : Finset G) : Prop := #(A / A) < #(A * A)\n",
                encoding="utf-8",
            )
            out = extract_lean_declaration_context([f], ["IsMulDominant"])
            self.assertIn("Mathlib.Algebra.Group.Pointwise.Finset.Basic", out)
            self.assertNotIn("PaperLib.Foo", out)
            self.assertIn("open scoped Finset Pointwise", out)
            self.assertIn("variable {G : Type*} [Group G] [DecidableEq G]", out)
            self.assertIn("def IsMulDominant", out)

    def test_run_bridge_prover_repairs_lake_build_linter_warning(self) -> None:
        import tempfile
        from pathlib import Path
        from unittest.mock import patch
        from pipeline.bridge_prover import run_bridge_prover
        from pipeline.lean_runner import BuildResult, LeanDiagnostic

        long_line = "  -- " + ("a" * 105)
        initial_code = f"""module

public import Paper.Defs

public section

/-- Docstring for foo. -/
theorem foo : True := by
{long_line}
  trivial
"""
        fixed_decl = """/-- Docstring for foo. -/
theorem foo : True := by
  -- short line
  trivial"""

        class FakeClient:
            def __init__(self) -> None:
                self.model = "mock-minimax-m4"
                self.calls = 0

            def chat(self, messages, **kwargs):
                self.calls += 1
                return {"content": f"```lean\n{fixed_decl}\n```"}

            def usage_summary(self):
                return {"total_tokens": 100}

        with tempfile.TemporaryDirectory() as td:
            pdir = Path(td)
            (pdir / "Paper").mkdir()
            (pdir / "Paper" / "Defs.lean").write_text("import Mathlib\n", encoding="utf-8")
            out_path = pdir / "Paper" / "BridgeCheck.lean"
            out_path.write_text(initial_code, encoding="utf-8")
            google_ref = pdir / "GoogleRef.lean"
            google_ref.write_text("theorem bar : True := trivial\n", encoding="utf-8")

            def fake_lake_target(project_dir, target, **kwargs):
                if target == "Paper.BridgeCheck":
                    txt = out_path.read_text(encoding="utf-8")
                    if any(len(l) > 100 for l in txt.splitlines()):
                        return BuildResult(
                            ok=False,
                            returncode=1,
                            diagnostics=[
                                LeanDiagnostic(
                                    file="Paper/BridgeCheck.lean",
                                    line=9,
                                    col=1,
                                    severity="error",
                                    message="This line exceeds the 100 character limit",
                                )
                            ],
                            stdout="",
                            stderr="",
                            duration_sec=0.1,
                        )
                return BuildResult(ok=True, returncode=0, diagnostics=[], stdout="", stderr="", duration_sec=0.1)

            fake_client = FakeClient()
            with (
                patch("pipeline.bridge_prover.MiniMaxClient", return_value=fake_client),
                patch("pipeline.bridge_prover.run_lean_check_file", return_value=BuildResult(ok=True, returncode=0, diagnostics=[], stdout="", stderr="", duration_sec=0.1)),
                patch("pipeline.bridge_prover.run_lake_build_target", side_effect=fake_lake_target),
            ):
                res = run_bridge_prover(
                    project_dir=pdir,
                    google_files=[google_ref],
                    out_module="Paper.BridgeCheck",
                    resume=True,
                    skip_audit=True,
                )

            self.assertTrue(res["passed"])
            self.assertEqual(fake_client.calls, 1)
            self.assertIn("-- short line", out_path.read_text(encoding="utf-8"))

    def test_extra_instructions_passed_to_theorem_repair_messages(self) -> None:
        from pipeline.bridge_prover import DeclSpan, build_bridge_theorem_repair_messages

        span = DeclSpan(
            name="foo",
            kind="theorem",
            start_line=1,
            end_line=2,
            text="theorem foo : True := by\n  sorry",
        )
        msgs = build_bridge_theorem_repair_messages(
            prefix_code="",
            target_span=span,
            diagnostics_text="error",
            mathlib_hints="",
            out_module="Paper.BridgeCheck",
            attempt=1,
            extra_instructions="Use isMaxTropConvex_tropConvexHull directly.",
        )
        joined = "\n".join(m["content"] for m in msgs)
        self.assertIn("isMaxTropConvex_tropConvexHull", joined)

if __name__ == "__main__":
    unittest.main()
