"""Unit and integration tests for v0.3 shared staged prover and TLMC Proven/Disproved pipeline."""

from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path
from typing import Any

from pipeline.checkpoint import CheckpointManager
from pipeline.ingest import IngestedPaper
from pipeline.lean_runner import REPO_ROOT
from pipeline.skeleton import verify_locked_signatures_in_file
from pipeline.staged_prover import run_staged_prover
from pipeline.tlmc_ingest import (
    check_tlmc_claim_status,
    load_tlmc_conjecture,
    normalize_conjecture_id,
    parse_bilingual_conjecture_markdown,
)
from pipeline.tlmc_pipeline import solve_tlmc_conjecture
from pipeline.tlmc_verify import (
    check_package_hygiene,
    detect_verdict_in_text,
    verify_tlmc_submission,
)


class _ScriptedMockClient:
    """Deterministic mock MiniMaxClient matching `client.chat(...)` interface for offline tests."""

    def __init__(self, responses: list[str]) -> None:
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
        content = self._responses.pop(0)
        self.calls.append(
            {
                "progress_label": progress_label,
                "reasoning_effort": reasoning_effort,
                "user_len": len(messages[-1]["content"]),
                "user_content": messages[-1]["content"],
            }
        )
        return {"content": content, "call_tokens": 100}

    def usage_summary(self) -> dict[str, int]:
        n = len(self.calls)
        return {
            "calls": n,
            "prompt_tokens": n * 50,
            "completion_tokens": n * 50,
            "reasoning_tokens": 0,
            "total_tokens": n * 100,
        }

    def restore_usage(self, usage: dict[str, int] | None) -> None:
        pass


class TestV03StagedProver(unittest.TestCase):
    def test_verify_locked_signatures_in_file(self) -> None:
        code = (
            "module\n@[expose] public section\nnamespace Demo\n"
            "theorem foo (n : Nat) : n + 0 = n := by omega\n"
            "theorem bar (a b : Nat) : a + b = b + a := by omega\n"
            "end Demo\n"
        )
        locked = [
            ("foo", "theorem foo (n : Nat) : n + 0 = n"),
            ("bar", "theorem bar (a b : Nat) : a + b = b + a"),
        ]
        self.assertEqual(verify_locked_signatures_in_file(code, locked), [])

        weakened = code.replace("n + 0 = n", "n = n")
        issues = verify_locked_signatures_in_file(weakened, locked)
        self.assertEqual(len(issues), 1)
        self.assertIn("Signature Lock violation", issues[0])

        dropped = code.replace("theorem bar (a b : Nat) : a + b = b + a := by omega\n", "")
        issues2 = verify_locked_signatures_in_file(dropped, locked)
        self.assertEqual(len(issues2), 1)
        self.assertIn("disappeared", issues2[0])

    def test_fresh_strategy_reset_and_stage_c_strict_polish(self) -> None:
        """Verify Stage B triggers Fresh Strategy Reset after `reset_after` failures and recovers,
        and Stage C completes clean audit with zero sorry."""
        with tempfile.TemporaryDirectory(prefix="test_v03_reset_") as tmp:
            pdir = Path(tmp) / "demo_paper"
            src_dir = pdir / ".source"
            src_dir.mkdir(parents=True, exist_ok=True)
            paper = IngestedPaper(
                paper_id="demo_paper",
                title="Demo Reset Test",
                authors=["Test"],
                source_type="text",
                source_ref="demo.txt",
                arxiv_id=None,
                arxiv_version=None,
                source_dir=src_dir,
                source_files=["demo.txt"],
                raw_text="Theorem: For all n : Nat, n + 0 = n.",
                outline_items=[],
                outline_markdown="",
            )
            plan = {
                "paper_title": "Demo Reset Test",
                "mathlib_queries": [],
                "items": [{"id": "t1", "kind": "theorem", "lean_name": "add_zero_demo", "depends_on": []}],
            }
            skeleton_lean = (
                "```lean\n"
                "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "-- <<ITEM:t1>>\n"
                "theorem add_zero_demo (n : Nat) : n + 0 = n := by\n"
                "  sorry\n"
                "-- <</ITEM:t1>>\n\n"
                "end Paper\n```"
            )
            # Att 1: bad proof (type error), Att 2: bad proof (triggers reset_after=2!), Att 3 (reset): valid proof!
            bad_att1 = "```lean\ntheorem add_zero_demo (n : Nat) : n + 0 = n := by\n  exact nonexistent_lemma\n```"
            bad_att2 = "```lean\ntheorem add_zero_demo (n : Nat) : n + 0 = n := by\n  exact still_broken\n```"
            good_reset = "```lean\ntheorem add_zero_demo (n : Nat) : n + 0 = n := by\n  omega\n```"

            client = _ScriptedMockClient([skeleton_lean, bad_att1, bad_att2, good_reset])
            ckpt = CheckpointManager(src_dir / "checkpoint.json")
            ckpt.init_new(
                paper_id="demo_paper",
                mode="staged",
                model=client.model,
                lib_name="Paper",
                source_meta={},
            )

            _, final_code, audit, items, total_attempts = run_staged_prover(
                paper=paper,
                project_dir=pdir,
                lib_name="Paper",
                client=client,
                ckpt=ckpt,
                resume=False,
                force=True,
                max_skeleton_iters=2,
                max_item_iters=4,
                reset_after=2,
                reset_min_diags=1,
                skip_skeleton_audit=True,
                precomputed_plan=plan,
            )
            self.assertTrue(audit["passed"], f"Audit failed: {audit}")
            self.assertEqual(total_attempts, 3)
            self.assertEqual(items[0]["status"], "proved")
            self.assertNotIn("<<ITEM:", final_code)
            labels = [c["progress_label"] for c in client.calls]
            self.assertIn("t1#reset1", labels, f"Expected Fresh Strategy Reset call; got {labels}")

    def test_best_candidate_regression_guard_prevents_premature_reset(self) -> None:
        """When best_diag_count < reset_min_diags (e.g. 1 diag) and a repair regresses to 2+ diags,
        verify the prover does NOT trigger destructive Strategy Reset and reverts to best candidate."""
        with tempfile.TemporaryDirectory(prefix="test_v03_regguard_") as tmp:
            pdir = Path(tmp) / "demo_guard"
            src_dir = pdir / ".source"
            src_dir.mkdir(parents=True, exist_ok=True)
            paper = IngestedPaper(
                paper_id="demo_guard",
                title="Regression Guard Test",
                authors=["Test"],
                source_type="text",
                source_ref="demo.txt",
                arxiv_id=None,
                arxiv_version=None,
                source_dir=src_dir,
                source_files=["demo.txt"],
                raw_text="Theorem: For all n : Nat, n + 0 = n.",
                outline_items=[],
                outline_markdown="",
            )
            plan = {
                "paper_title": "Regression Guard Test",
                "mathlib_queries": [],
                "items": [{"id": "t1", "kind": "theorem", "lean_name": "add_zero_guard", "depends_on": []}],
            }
            skeleton_lean = (
                "```lean\n"
                "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
                "-- <<ITEM:t1>>\n"
                "theorem add_zero_guard (n : Nat) : n + 0 = n := by\n"
                "  sorry\n"
                "-- <</ITEM:t1>>\n\n"
                "end Paper\n```"
            )
            # Att 1: 1 diagnostic; Att 2: regresses to 2 diagnostics -> must revert to Att 1 & NOT reset!
            att1_one_err = "```lean\ntheorem add_zero_guard (n : Nat) : n + 0 = n := by\n  exact unknown_one\n```"
            att2_two_err = (
                "```lean\ntheorem add_zero_guard (n : Nat) : n + 0 = n := by\n"
                "  have h1 : Nat := unknown_a\n"
                "  have h2 : Nat := unknown_b\n"
                "  omega\n```"
            )
            att3_ok = "```lean\ntheorem add_zero_guard (n : Nat) : n + 0 = n := by\n  omega\n```"

            client = _ScriptedMockClient([skeleton_lean, att1_one_err, att2_two_err, att3_ok])
            ckpt = CheckpointManager(src_dir / "checkpoint.json")
            ckpt.init_new(
                paper_id="demo_guard",
                mode="staged",
                model=client.model,
                lib_name="Paper",
                source_meta={},
            )

            _, _, audit, items, total_attempts = run_staged_prover(
                paper=paper,
                project_dir=pdir,
                lib_name="Paper",
                client=client,
                ckpt=ckpt,
                resume=False,
                force=True,
                max_skeleton_iters=2,
                max_item_iters=4,
                reset_after=2,
                reset_min_diags=3,
                skip_skeleton_audit=True,
                precomputed_plan=plan,
            )
            self.assertTrue(audit["passed"], f"Audit failed: {audit}")
            self.assertEqual(total_attempts, 3)
            self.assertEqual(items[0]["status"], "proved")
            labels = [c["progress_label"] for c in client.calls]
            self.assertNotIn("t1#reset1", labels, f"Should NOT reset when best_diag_count=1 < 3: {labels}")
            self.assertIn("t1#rep2", labels)
            rep2_call = next(c for c in client.calls if c["progress_label"] == "t1#rep2")
            self.assertIn("Regression Guard", rep2_call["user_content"])
            self.assertIn("unknown_one", rep2_call["user_content"])


class TestTLMCIngestAndVerify(unittest.TestCase):
    def test_normalize_and_parse_bilingual(self) -> None:
        self.assertEqual(normalize_conjecture_id("9491"), "00000009491")
        self.assertEqual(normalize_conjecture_id("00000009494.md"), "00000009494")
        md = (
            "# 00000009491\n\n"
            "**English.** Definition: CN. Conjecture: Alon's theorem.\n\n"
            "**中文。** 定义：组合零点。猜想：Alon 定理。\n"
        )
        en, zh = parse_bilingual_conjecture_markdown(md)
        self.assertIn("Alon's theorem", en)
        self.assertIn("Alon 定理", zh)

    def test_load_local_tlmc_conjecture_and_claim_check(self) -> None:
        tlmc_dir = REPO_ROOT / "refs" / "The-Last-Math-Competition"
        if not (tlmc_dir / "conjectures" / "00000009491.md").exists():
            self.skipTest("Local TLMC refs not present")
        conj = load_tlmc_conjecture(conjecture_id="9491", allow_remote_fetch=False)
        self.assertEqual(conj.conjecture_id, "00000009491")
        self.assertIn("Alon", conj.english_text)
        self.assertIn("Alon", conj.chinese_text)
        st = check_tlmc_claim_status("00000009491", check_remote=False)
        self.assertEqual(st["conjecture_id"], "00000009491")

    def test_verdict_detection_and_hygiene_failures(self) -> None:
        self.assertEqual(
            detect_verdict_in_text("# Proof of Conjecture 00000009491\n- **Verdict**: **Proven**\n"),
            "Proven",
        )
        self.assertEqual(
            detect_verdict_in_text("# Disproof of Conjecture 00000008664\n- **Verdict**: **Disproved**\n"),
            "Disproved",
        )

        with tempfile.TemporaryDirectory(prefix="test_hygiene_") as tmp:
            bad_sub = Path(tmp) / "00000009999" / "bad_folder_name"
            (bad_sub / "lean" / "Solution").mkdir(parents=True)
            (bad_sub / "README.md").write_text("# Proof of Conjecture 00000009999\n- **Verdict**: **Proven**\n")
            (bad_sub / "proof.tex").write_text("\\title{Disproof of Conjecture 00000009999}\n")
            (bad_sub / "proof.pdf").write_bytes(b"%PDF-1.4\n" + b"0" * 2048)
            (bad_sub / "verify.py").write_text("print('ok')\n")
            (bad_sub / "verification.txt").write_text("Project: /media/alice/secret/lean\n")
            (bad_sub / "proof.aux").write_text("junk\n")
            (bad_sub / "lean" / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
            (bad_sub / "lean" / "lakefile.toml").write_text('name = "Solution"\n')
            (bad_sub / "lean" / "Solution.lean").write_text("import Solution.Main\n")
            (bad_sub / "lean" / "Solution" / "Main.lean").write_text("theorem x : True := trivial\n")

            hyg = check_package_hygiene(bad_sub, strict_naming=True)
            self.assertFalse(hyg["ok"])
            joined = " ".join(hyg["issues"])
            self.assertIn("Directory name", joined)
            self.assertIn("Stray temporary", joined)
            self.assertIn("Leaked absolute", joined)

    def test_end_to_end_tlmc_solve_proven_and_disproved_mocked(self) -> None:
        """Full real-tool integration test (real Python exec, real Lean 4 lake build + axiom audit,
        real 2-pass pdflatex, and real 8-gate validator) for BOTH a Proven and a Disproved conjecture."""
        if not shutil.which("pdflatex"):
            self.skipTest("pdflatex not installed")

        cases = [
            (
                "00000009991",
                "Proven",
                "# 00000009991\n\n**English.** Conjecture: For every natural number n, n + 0 = n.\n\n**中文。** 猜想：对任意自然数 n，有 n + 0 = n。\n",
                "```python\nfor n in range(10):\n    assert n + 0 == n\nprint('ALL CHECKED: TRUE')\n```",
                json.dumps(
                    {
                        "conjecture_id": "00000009991",
                        "verdict": "Proven",
                        "confidence": "high",
                        "short_title": "Right Additive Identity on Nat",
                        "triage_rationale": "Holds for all natural numbers.",
                        "mathematical_statement": "For all n in N, n + 0 = n.",
                        "formalization_strategy": "Direct omega proof.",
                        "mathlib_queries": [],
                        "items": [{"id": "main", "kind": "theorem", "lean_name": "nat_add_zero_true", "depends_on": []}],
                    }
                ),
                "```lean\nmodule\n\n@[expose] public section\n\nnamespace Solution\n\n-- <<ITEM:main>>\ntheorem nat_add_zero_true (n : Nat) : n + 0 = n := by\n  sorry\n-- <</ITEM:main>>\n\nend Solution\n```",
                "```lean\ntheorem nat_add_zero_true (n : Nat) : n + 0 = n := by\n  omega\n```",
                "```python\nfor n in range(20):\n    assert n + 0 == n\nprint('ALL COMPUTATIONAL CHECKS PASSED.')\n```",
                "```latex\n\\documentclass[11pt]{article}\n\\usepackage[T1]{fontenc}\n\\usepackage{amsmath,amssymb,amsthm,geometry}\n\\geometry{margin=1in}\n\\title{Proof of Conjecture 00000009991}\n\\author{alice}\n\\begin{document}\n\\maketitle\n\\section{Verdict}\nVerdict: Proven. For every $n \\in \\mathbb{N}$, $n + 0 = n$ holds by definition of addition on $\\mathbb{N}$.\n\\end{document}\n```",
            ),
            (
                "00000009992",
                "Disproved",
                "# 00000009992\n\n**English.** Conjecture: For every natural number n, n * n = n.\n\n**中文。** 猜想：对任意自然数 n，有 n * n = n。\n",
                "```python\nassert 2 * 2 != 2\nprint('COUNTEREXAMPLE FOUND: n = 2')\n```",
                json.dumps(
                    {
                        "conjecture_id": "00000009992",
                        "verdict": "Disproved",
                        "confidence": "high",
                        "short_title": "Counterexample to Universal Idempotence on Nat",
                        "triage_rationale": "n = 2 gives 4 != 2.",
                        "mathematical_statement": "Exists n in N with n * n != n.",
                        "formalization_strategy": "Witness n = 2.",
                        "mathlib_queries": [],
                        "items": [{"id": "main", "kind": "theorem", "lean_name": "conjecture_disproved", "depends_on": []}],
                    }
                ),
                "```lean\nmodule\n\n@[expose] public section\n\nnamespace Solution\n\n-- <<ITEM:main>>\ntheorem conjecture_disproved : ¬ (∀ n : Nat, n * n = n) := by\n  sorry\n-- <</ITEM:main>>\n\nend Solution\n```",
                "```lean\ntheorem conjecture_disproved : ¬ (∀ n : Nat, n * n = n) := by\n  intro h\n  have h2 := h 2\n  omega\n```",
                "```python\nassert 2 * 2 == 4 and 4 != 2\nprint('Counterexample n=2 verified. ALL COMPUTATIONAL CHECKS PASSED.')\n```",
                "```latex\n\\documentclass[11pt]{article}\n\\usepackage[T1]{fontenc}\n\\usepackage{amsmath,amssymb,amsthm,geometry}\n\\geometry{margin=1in}\n\\title{Disproof of Conjecture 00000009992}\n\\author{alice}\n\\begin{document}\n\\maketitle\n\\section{Verdict}\nVerdict: Disproved. Taking $n = 2$ gives $2 \\cdot 2 = 4 \\ne 2$, refuting the claim.\n\\end{document}\n```",
            ),
        ]

        with tempfile.TemporaryDirectory(prefix="test_tlmc_e2e_") as tmp:
            tmp_root = Path(tmp)
            for cid, expected_v, md_txt, exp_py, tri_json, skel, proof, ver_py, tex_src in cases:
                with self.subTest(conjecture_id=cid, verdict=expected_v):
                    conj_file = tmp_root / f"{cid}.md"
                    conj_file.write_text(md_txt, encoding="utf-8")
                    out_root = tmp_root / "solutions"
                    client = _ScriptedMockClient([exp_py, f"```json\n{tri_json}\n```", skel, proof, ver_py, tex_src])
                    res = solve_tlmc_conjecture(
                        conjecture_id=cid,
                        conjecture_file=conj_file,
                        github_id="alice",
                        out_root=out_root,
                        allow_claimed=True,
                        skip_skeleton_audit=True,
                        skip_final_llm_audit=True,
                        client_override=client,
                    )
                    self.assertTrue(res["passed"], f"Failed E2E for {cid}: {res}")
                    self.assertEqual(res["verdict"], expected_v)
                    self.assertEqual(res["gate_report"]["gates_passed"], 8)
                    sub_dir = Path(res["submission_dir"])
                    # Ensure scratch files stayed OUTSIDE submission_dir
                    self.assertFalse((sub_dir / ".source").exists())
                    self.assertTrue((out_root / ".tlmc_work" / cid / "checkpoint.json").exists())
                    # Re-verify independently with verify_tlmc_submission
                    recheck = verify_tlmc_submission(
                        sub_dir,
                        conjecture_id=cid,
                        conjecture_file=conj_file,
                        skip_build=True,
                        check_latex=True,
                        expected_verdict=expected_v,
                    )
                    self.assertTrue(recheck["passed"], f"Independent recheck failed: {recheck}")


if __name__ == "__main__":
    unittest.main()
