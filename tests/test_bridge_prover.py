"""Offline unit tests for v0.7.0 post-hoc automated BridgeCheck prover (`pipeline/bridge_prover.py`)."""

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
                    resume=True,
                    client_override=client,
                )

            self.assertTrue(res["passed"], res)
            self.assertEqual([c["progress_label"] for c in client.calls], ["bridge#rep1"])
            self.assertIn("unknownIdent", client.calls[0]["user_content"])


if __name__ == "__main__":
    unittest.main()
