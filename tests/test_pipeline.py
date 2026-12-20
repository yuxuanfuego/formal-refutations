#!/usr/bin/env python3
"""Unit & integration tests for the Lean 4 automated paper verification pipeline (v0.2)."""

from __future__ import annotations

import shutil
import tempfile
import unittest
from pathlib import Path

from pipeline.checkpoint import CheckpointManager
from pipeline.ingest import ingest_source
from pipeline.lean_runner import (
    REPO_ROOT,
    check_def_camel_case_naming,
    parse_lean_diagnostics,
    run_compliance_audit,
    run_lake_build,
    run_lean_check_file,
    scaffold_paper_project,
    static_preflight_check,
)
from pipeline.llm_client import extract_code_block, extract_json_block
from pipeline.mathlib_search import (
    resolve_compiler_unknowns,
    verify_mathlib_imports,
)
from pipeline.prompts import compact_context_before_slot
from pipeline.skeleton import (
    ensure_item_markers,
    parse_item_slots,
    splice_item_proof,
    strip_item_markers,
)


class TestLLMExtractors(unittest.TestCase):
    def test_extract_code_block(self) -> None:
        raw = "<think>hmm</think>\nHere is the code:\n```lean4\nmodule\ntheorem t : 1 = 1 := rfl\n```\nDone."
        self.assertEqual(extract_code_block(raw, "lean"), "module\ntheorem t : 1 = 1 := rfl")

    def test_extract_json_block(self) -> None:
        raw = 'Analysis:\n```json\n{"a": 1, "items": ["x"]}\n```'
        self.assertEqual(extract_json_block(raw), {"a": 1, "items": ["x"]})

    def test_extract_json_block_repairs_unescaped_latex_backslashes(self) -> None:
        raw = (
            '```json\n'
            '{"title": "Sum \\sum_{i=1}^n \\emph{x} \\vec{F}_{n,2} \\underline{f} \\{0,1\\}", '
            '"valid": "line1\\nline2\\t\\u03b1 \\\\already_escaped"}\n'
            '```'
        )
        parsed = extract_json_block(raw)
        self.assertIn("\\sum_{i=1}^n", parsed["title"])
        self.assertIn("\\emph{x}", parsed["title"])
        self.assertIn("\\underline{f}", parsed["title"])
        self.assertIn("\\{0,1\\}", parsed["title"])
        self.assertEqual(parsed["valid"], "line1\nline2\tα \\already_escaped")

    def test_check_def_camel_case_naming_in_stage_a_preflight(self) -> None:
        bad_code = (
            "module\n\n"
            "def witness_digraph : Nat := 5\n"
            "structure bad_struct where\n  x : Nat\n"
            "private def private_ok : Nat := 1\n"
            "def goodCamelDef : Nat := 2\n"
            "theorem snake_case_thm : True := trivial\n"
        )
        naming_issues = check_def_camel_case_naming(bad_code)
        self.assertEqual(len(naming_issues), 2)
        self.assertTrue(any("witness_digraph" in m and "witnessDigraph" in m for m in naming_issues))
        self.assertTrue(any("bad_struct" in m and "BadStruct" in m for m in naming_issues))

        pf_no_name, _ = static_preflight_check(bad_code, allow_sorry=True, check_def_naming=False)
        self.assertEqual(pf_no_name, [])
        pf_with_name, _ = static_preflight_check(bad_code, allow_sorry=True, check_def_naming=True)
        self.assertEqual(len(pf_with_name), 2)


class TestIngest(unittest.TestCase):
    def test_tex_outline_and_ingest(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            tex = td_path / "sample.tex"
            tex.write_text(
                r"""\documentclass{article}
\newtheorem*{mythm}{Custom Theorem}
\title{A Short Note on Squares}
\begin{document}
\section{Introduction}
\begin{definition}[Even Integer]\label{def:even}
An integer $n$ is even if $2 \mid n$.
\end{definition}
\begin{mythm}[Even Squares]\label{thm:sq}
If $n$ is even then $n^2$ is even.
\end{mythm}
\end{document}
""",
                encoding="utf-8",
            )
            paper = ingest_source("test_sq", td_path / ".source", input_path=tex)
            self.assertEqual(paper.title, "A Short Note on Squares")
            kinds = [it["kind"] for it in paper.outline_items]
            self.assertEqual(kinds, ["section", "definition", "mythm"])
            self.assertTrue((td_path / ".source" / "outline.md").exists())


    def test_expand_braceless_and_commented_tex_inputs(self) -> None:
        from pipeline.ingest import _expand_tex_inputs

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "main.tex").write_text(
                "\\documentclass{amsart}\n"
                "\\begin{document}\n"
                "% \\input commented_out.tex\n"
                "\\input section_a.tex\n"
                "\\subfile{openprob}\n"
                "\\end{document}\n",
                encoding="utf-8",
            )
            (root / "commented_out.tex").write_text("SHOULD_NOT_APPEAR\n", encoding="utf-8")
            (root / "section_a.tex").write_text("SECTION_A_BODY\n", encoding="utf-8")
            (root / "openprob.tex").write_text("OPEN_PROBLEM_CONJECTURE\n", encoding="utf-8")

            expanded = _expand_tex_inputs(root / "main.tex", root)
            self.assertIn("SECTION_A_BODY", expanded)
            self.assertIn("OPEN_PROBLEM_CONJECTURE", expanded)
            self.assertNotIn("SHOULD_NOT_APPEAR", expanded)

    def test_pdf_ingest(self) -> None:
        if not shutil.which("pdftotext"):
            self.skipTest("pdftotext (poppler-utils) is not installed")
        pdfs = list((REPO_ROOT / "solutions").glob("*/*_submission_*/proof.pdf"))
        if not pdfs:
            self.skipTest("No compiled proof.pdf available in solutions/")
        with tempfile.TemporaryDirectory() as td:
            paper = ingest_source("test_pdf", Path(td) / ".source", input_path=pdfs[0])
            self.assertEqual(paper.source_type, "pdf")
            self.assertGreater(len(paper.raw_text), 500)


class TestMathlibSearch(unittest.TestCase):
    def test_verify_imports_catches_fake_and_suggests_real(self) -> None:
        code = "module\npublic import Mathlib.Fake.Girth\npublic import Mathlib.Combinatorics.SimpleGraph.Girth\n"
        issues = verify_mathlib_imports(code)
        self.assertEqual(len(issues), 1)
        self.assertEqual(issues[0]["module"], "Mathlib.Fake.Girth")
        self.assertIn("Mathlib.Combinatorics.SimpleGraph.Girth", issues[0]["suggestions"])

    def test_resolve_compiler_unknowns(self) -> None:
        diag = "error: Paper/Main.lean:12:5: Unknown constant `egirth`\n"
        hits, _ = resolve_compiler_unknowns(diag, limit_per_symbol=3)
        self.assertTrue(any(h.module == "Mathlib.Combinatorics.SimpleGraph.Girth" for h in hits))


class TestSkeletonAndCheckpoint(unittest.TestCase):
    def test_skeleton_markers_hoist_and_signature_lock(self) -> None:
        unmarked = (
            "module\n\n"
            "@[expose] public section\n\n"
            "namespace Paper\n\n"
            "theorem sq_expand (x : ℤ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by\n"
            "  sorry\n\n"
            "end Paper\n"
        )
        marked = ensure_item_markers(unmarked)
        slots = parse_item_slots(marked)
        self.assertEqual(len(slots), 1)
        self.assertEqual(slots[0].decl_name, "sq_expand")
        self.assertTrue(slots[0].has_sorry)
        iid = slots[0].item_id

        # 1. Signature weakening must be REJECTED by Signature Lock
        weakened = "theorem sq_expand (x : ℤ) (_ : x = 0) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by simp"
        res_bad, issues_bad, _ = splice_item_proof(marked, iid, weakened)
        self.assertIsNone(res_bad)
        self.assertTrue(any("Signature lock violation" in msg for msg in issues_bad))

        # 2. Candidate leaving `sorry` must be REJECTED
        with_sorry = "theorem sq_expand (x : ℤ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by sorry"
        res_s, issues_s, _ = splice_item_proof(marked, iid, with_sorry)
        self.assertIsNone(res_s)
        self.assertTrue(any("sorry" in msg for msg in issues_s))

        # 3. Valid candidate with extra import + private helper succeeds and hoists import
        good = (
            "import Mathlib.Tactic.Ring\n\n"
            "private lemma helper_id (x : ℤ) : x + 0 = x := add_zero x\n\n"
            "theorem sq_expand (x : ℤ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by\n"
            "  ring\n"
        )
        res_ok, issues_ok, _ = splice_item_proof(marked, iid, good)
        self.assertEqual(issues_ok, [])
        assert res_ok is not None
        self.assertIn("import Mathlib.Tactic.Ring", res_ok.splitlines()[:4])
        stripped = strip_item_markers(res_ok)
        self.assertNotIn("<<ITEM:", stripped)

    def test_compact_context_and_checkpoint_resume(self) -> None:
        code = (
            "module\nnamespace Paper\n"
            "-- <<ITEM:lem_1>>\n"
            "theorem lem_1 : 1 = 1 := by\n" + "  -- line\n" * 16 + "  rfl\n"
            "-- <</ITEM:lem_1>>\n"
            "-- <<ITEM:thm_1>>\n"
            "theorem thm_1 : 2 = 2 := by\n  sorry\n"
            "-- <</ITEM:thm_1>>\n"
            "end Paper\n"
        )
        ctx = compact_context_before_slot(code, "thm_1")
        self.assertIn("already proved", ctx)
        self.assertIn("theorem thm_1", ctx)

        with tempfile.TemporaryDirectory() as td:
            ckpt = CheckpointManager(Path(td) / "checkpoint.json")
            ckpt.init_new(paper_id="p1", mode="staged", model="MiniMax-M4", lib_name="Paper", source_meta={})
            ckpt.init_items(
                [
                    {"id": "lem_1", "decl_name": "lem_1", "signature_norm": "theorem lem_1 : 1 = 1", "has_sorry": True},
                    {"id": "thm_1", "decl_name": "thm_1", "signature_norm": "theorem thm_1 : 2 = 2", "has_sorry": True},
                ]
            )
            ckpt.update_item("lem_1", status="proved", attempts=1, duration_sec=3.5, tokens=500)
            ckpt.update_item("thm_1", status="failed", attempts=2, duration_sec=8.0, tokens=1200, last_error="err")

            ckpt2 = CheckpointManager(Path(td) / "checkpoint.json")
            ckpt2.load()
            self.assertEqual(ckpt2.summary_counts(), {"total": 2, "proved": 1, "failed": 1, "pending": 0})
            self.assertEqual([it["id"] for it in ckpt2.pending_items()], ["thm_1"])


class TestLeanRunner(unittest.TestCase):
    def test_preflight_catches_forbidden_and_ignores_comments(self) -> None:
        clean = (
            "module\n"
            "-- sorry in comment is fine\n"
            "/- nested /- native_decide -/ comment -/\n"
            "public import Mathlib.Basic.Real.Basic\n"
            "theorem ok : 1 + 1 = 2 := rfl\n"
        )
        issues, _ = static_preflight_check(clean)
        self.assertEqual(issues, [])

        bad = "theorem nope : False := by sorry\naxiom cheat : False\n"
        issues_bad, _ = static_preflight_check(bad)
        joined = "\n".join(issues_bad)
        self.assertIn("sorry", joined)
        self.assertIn("custom_axiom", joined)
        self.assertIn("module", joined)

    def test_parse_both_lake_and_direct_lean_diagnostics(self) -> None:
        out = (
            "error: Paper/Main.lean:10:4: Type mismatch\n"
            "  Nat\n"
            "expected Int\n"
            "Paper/Main.lean:15:2: error(lean.synthInstanceFailed): failed to synthesize\n"
        )
        diags = parse_lean_diagnostics(out)
        self.assertEqual(len(diags), 2)
        self.assertEqual((diags[0].line, diags[0].severity), (10, "error"))
        self.assertEqual((diags[1].line, diags[1].severity), (15, "error"))

    def test_staged_skeleton_per_lemma_build_and_audit_integration(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            proj = Path(td) / "staged_paper"
            main_lean = scaffold_paper_project(proj, "staged_paper", lib_name="Paper")
            # Regression check: staged .source/*.lean snapshots must be ignored by audit_lean.py
            (proj / ".source").mkdir(exist_ok=True)
            (proj / ".source" / "iter_1.lean").write_text("theorem broken : False := by sorry\n", encoding="utf-8")

            skeleton = (
                "module\n\n"
                "public import Mathlib.Data.Int.Notation\n\n"
                "@[expose] public section\n\n"
                "namespace Paper\n\n"
                "-- <<ITEM:lem_1>>\n"
                "theorem sq_add (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by\n"
                "  sorry\n"
                "-- <</ITEM:lem_1>>\n\n"
                "-- <<ITEM:thm_1>>\n"
                "theorem sq_add_sub (a b : ℤ) : (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b := by\n"
                "  sorry\n"
                "-- <</ITEM:thm_1>>\n\n"
                "end Paper\n"
            )
            main_lean.write_text(skeleton, encoding="utf-8")
            # Stage A: skeleton typecheck allows sorry stubs while keeping warningAsError=true
            chk_skel = run_lean_check_file(proj, "Paper/Main.lean", allow_sorry=True)
            self.assertTrue(chk_skel.ok, msg=chk_skel.combined_output)

            # Stage B.1: prove lem_1 with hoisted import
            cand1 = (
                "import Mathlib.Tactic.Ring\n\n"
                "theorem sq_add (a b : ℤ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by\n"
                "  ring\n"
            )
            code1, issues1, _ = splice_item_proof(skeleton, "lem_1", cand1)
            self.assertEqual(issues1, [])
            assert code1 is not None
            main_lean.write_text(code1, encoding="utf-8")
            chk1 = run_lean_check_file(proj, "Paper/Main.lean", allow_sorry=True)
            self.assertTrue(chk1.ok, msg=chk1.combined_output)

            # Stage B.2: prove thm_1 using lem_1
            cand2 = (
                "theorem sq_add_sub (a b : ℤ) : (a + b) ^ 2 - (a - b) ^ 2 = 4 * a * b := by\n"
                "  rw [sq_add]\n"
                "  ring\n"
            )
            code2, issues2, _ = splice_item_proof(code1, "thm_1", cand2)
            self.assertEqual(issues2, [])
            assert code2 is not None

            # Stage C: strip markers, full strict lake build + kernel axiom audit
            final_code = strip_item_markers(code2)
            main_lean.write_text(final_code, encoding="utf-8")
            res = run_lake_build(proj, lib_name="Paper")
            self.assertTrue(res.ok, msg=res.combined_output)
            audit = run_compliance_audit(proj, skip_build=True)
            self.assertTrue(audit.get("passed"), msg=str(audit))
            self.assertEqual(audit["axiom_audit"]["checked_count"], 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
