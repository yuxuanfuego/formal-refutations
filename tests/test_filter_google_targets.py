"""Unit tests for `scripts/filter_google_targets.py` (Pool A, Pool B & Pool C static filters)."""

from __future__ import annotations

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent.parent / "scripts"
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import filter_google_targets as fgt  # noqa: E402


class TestLeanCommentAndBinderParsing(unittest.TestCase):
    def test_strip_lean_comments_handles_nested_blocks_and_lines(self) -> None:
        code = (
            "-- megatheorem fake_line : True\n"
            "/- outer /- inner megatheorem fake_nested : True -/ still comment -/\n"
            "megatheorem real_one : True\n"
        )
        stripped = fgt.strip_lean_comments(code)
        self.assertNotIn("fake_line", stripped)
        self.assertNotIn("fake_nested", stripped)
        self.assertIn("megatheorem real_one : True", stripped)

    def test_is_hyp_assumed_vs_def_vs_disproved(self) -> None:
        # 1. Explicit binder assumption
        self.assertTrue(
            fgt.is_hyp_assumed_in_theorem(
                "FooConjecture",
                "main_bound_of_conj",
                " (n : ℕ) (h : FooConjecture) : n ≥ 0 ",
            )
        )
        # 2. Top-level implication antecedent
        self.assertTrue(
            fgt.is_hyp_assumed_in_theorem(
                "FooConjecture",
                "main_imp",
                " (n : ℕ) : FooConjecture → n = n ",
            )
        )
        # 3. Definitional unfolding (_def / ↔) must NOT count as assumed
        self.assertFalse(
            fgt.is_hyp_assumed_in_theorem(
                "FooConjecture",
                "fooConjecture_def",
                " : FooConjecture ↔ ∀ n : ℕ, n ≥ 0 → n = n ",
            )
        )
        self.assertFalse(
            fgt.is_hyp_assumed_in_theorem(
                "FooConjecture",
                "characterization",
                " : FooConjecture ↔ BarProp ",
            )
        )
        # 4. Disproofs (¬ H, H → False, (h : H) : False)
        self.assertFalse(
            fgt.is_hyp_assumed_in_theorem(
                "FooConjecture", "not_foo", " : ¬ FooConjecture "
            )
        )
        self.assertFalse(
            fgt.is_hyp_assumed_in_theorem(
                "FooConjecture", "absurd_foo", " (h : FooConjecture) : False "
            )
        )
        self.assertFalse(
            fgt.is_hyp_assumed_in_theorem(
                "FooConjecture", "imp_false_foo", " : FooConjecture → False "
            )
        )
        self.assertTrue(
            fgt.is_hyp_disproved_in_theorem(
                "FooConjecture", "not_foo", " : ¬ FooConjecture "
            )
        )
        self.assertTrue(
            fgt.is_hyp_disproved_in_theorem(
                "FooConjecture", "absurd_foo", " (h : FooConjecture) : False "
            )
        )
        self.assertTrue(
            fgt.is_hyp_disproved_in_theorem(
                "FooConjecture", "imp_false_foo", " : FooConjecture → False "
            )
        )
        # 5. Unconditional proof of H itself
        self.assertTrue(
            fgt.is_hyp_proved_unconditionally(
                "FooConjecture", " (k : ℕ) : FooConjecture "
            )
        )
        # 6. Conditional refutation (assuming another conjecture) is NOT unconditional disproof
        self.assertFalse(
            fgt.is_hyp_disproved_in_theorem(
                "FooConjecture",
                "not_foo_of_other",
                " (h : OtherConjecture) : ¬ FooConjecture ",
            )
        )

    def test_extract_readme_conditional_section_filters_bold_none(self) -> None:
        md_none_bold = """# Paper Title

## Conditional Hypotheses
- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None. All definitions and theorems are proved unconditionally.

## Main Results
Foo.
"""
        self.assertEqual(fgt.extract_readme_conditional_section(md_none_bold), "")

        md_real = """# Paper Title

## Conditional Hypotheses
- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `SimpleGraph.MyGraphConjecture` passed as `(h : MyGraphConjecture)` to `main_thm`.

## Main Results
Bar.
"""
        extracted = fgt.extract_readme_conditional_section(md_real)
        self.assertIn("MyGraphConjecture", extracted)


class TestBuildGoogleTargetQueuesSynthetic(unittest.TestCase):
    def test_pool_a_and_pool_b_end_to_end(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            plib = root / "PaperLib"
            gfp = root / "gfp2026"
            repo_papers = root / "repo_papers"
            repo_papers.mkdir()

            # ---- Synthetic PaperLib ----
            # 1. Unsharp (sharp=False) discrete axiom module
            (plib / "Comb").mkdir(parents=True)
            (plib / "Comb" / "UnsharpAx.lean").write_text(
                "/- commented megatheorem fake_ax : True -/\n"
                "megatheorem graph_pillar_ax : ∀ n : ℕ, n = n\n",
                encoding="utf-8",
            )
            # 2. Intermediate module re-exporting UnsharpAx (2-hop transitive test!)
            (plib / "Comb" / "Bridge.lean").write_text(
                "import PaperLib.Comb.UnsharpAx\n"
                "def SimpleGraph.RemoteConjecture : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), True\n",
                encoding="utf-8",
            )
            # 3. Sharp (sharp=True) axiom module (contains 'sharpness')
            (plib / "NT").mkdir(parents=True)
            (plib / "NT" / "SharpAx.lean").write_text(
                "-- sharpness verified by explicit witness\n"
                "megatheorem nt_sharp_ax : ∀ p : ℕ, Nat.Prime p → p ≥ 2\n",
                encoding="utf-8",
            )
            # 4. Famous GRH unsharp axiom module
            (plib / "NumberTheory" / "LSeries").mkdir(parents=True)
            (plib / "NumberTheory" / "LSeries" / "GeneralizedRiemannHypothesis.lean").write_text(
                "megatheorem grh_zero_free : True\n",
                encoding="utf-8",
            )

            # ---- Synthetic Papers ----
            # P1: Pool A Core (README + PaperLib Prop + SimpleGraph) AND Pool B (2-hop unsharp!)
            p1 = gfp / "arxiv" / "2601.00001"
            (p1 / "Papers").mkdir(parents=True)
            (p1 / "README.md").write_text(
                "# Discrete Graph Conditional Paper\n\n"
                "## Conditional Hypotheses\n"
                "- **Explicit conjecture/preprint hypotheses:** `SimpleGraph.RemoteConjecture`.\n",
                encoding="utf-8",
            )
            (p1 / "Papers" / "Main.lean").write_text(
                "import PaperLib.Comb.Bridge\n"
                "theorem main_cond (h : RemoteConjecture) : True := trivial\n",
                encoding="utf-8",
            )

            # P2: Pool A Lean-only (no README heading, genuine discrete Conjecture assumed)
            p2 = gfp / "arxiv" / "2601.00002"
            (p2 / "Papers").mkdir(parents=True)
            (p2 / "README.md").write_text("# Matrix Rank Conditional Paper\n", encoding="utf-8")
            (p2 / "Papers" / "Main.lean").write_text(
                "def LocalMatrixConjecture : Prop := ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 5)), True\n"
                "theorem rank_bound (h : LocalMatrixConjecture) : 1 = 1 := rfl\n",
                encoding="utf-8",
            )

            # P3: MUST BE EXCLUDED from Pool A (famous open problem: ExplicitAbcConjecture + Schanuel)
            p3 = gfp / "arxiv" / "2601.00003"
            (p3 / "Papers").mkdir(parents=True)
            (p3 / "README.md").write_text(
                "# Conditional on ABC\n\n"
                "## Conditional Hypotheses\n"
                "- Uses `ExplicitAbcConjectureWithExponent`.\n",
                encoding="utf-8",
            )
            (p3 / "Papers" / "Main.lean").write_text(
                "def ExplicitAbcConjectureWithExponent : Prop := True\n"
                "theorem abc_cor (h : ExplicitAbcConjectureWithExponent) : True := trivial\n",
                encoding="utf-8",
            )

            # P4: MUST BE EXCLUDED from Pool A (disproves conjecture + README says None)
            p4 = gfp / "arxiv" / "2601.00004"
            (p4 / "Papers").mkdir(parents=True)
            (p4 / "README.md").write_text(
                "# Counterexamples to Foo's Conjecture\n\n"
                "## Conditional Hypotheses\n"
                "- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None.\n",
                encoding="utf-8",
            )
            (p4 / "Papers" / "Main.lean").write_text(
                "def FooConjecture : Prop := ∀ n : ℕ, n = 0\n"
                "theorem fooConjecture_def : FooConjecture ↔ ∀ n : ℕ, n = 0 := Iff.rfl\n"
                "theorem not_fooConjecture : ¬ FooConjecture := by intro h; exact absurd (h 1) (by decide)\n",
                encoding="utf-8",
            )

            # P5: MUST BE EXCLUDED from Pool A (local modeling *Assumptions struct, no README cond)
            p5 = gfp / "arxiv" / "2601.00005"
            (p5 / "Papers").mkdir(parents=True)
            (p5 / "README.md").write_text("# Convex Optimization Rates\n", encoding="utf-8")
            (p5 / "Papers" / "Main.lean").write_text(
                "structure FeasibleSetAssumptions (n : ℕ) : Prop where\n  nonempty : n > 0\n"
                "theorem conv_rate (n : ℕ) (h : FeasibleSetAssumptions n) : n > 0 := h.nonempty\n",
                encoding="utf-8",
            )

            # P6: Pool B compact sharp=True paper (NOT Pool A)
            p6 = gfp / "arxiv" / "2601.00006"
            (p6 / "Papers").mkdir(parents=True)
            (p6 / "README.md").write_text("# Compact Prime Paper\n", encoding="utf-8")
            (p6 / "Papers" / "Main.lean").write_text(
                "import PaperLib.NT.SharpAx\n"
                "theorem prime_app : True := trivial\n",
                encoding="utf-8",
            )

            # P7: Pool B GRH unsharp paper
            p7 = gfp / "arxiv" / "2601.00007"
            (p7 / "Papers").mkdir(parents=True)
            (p7 / "README.md").write_text("# GRH Bound Paper\n", encoding="utf-8")
            (p7 / "Papers" / "Main.lean").write_text(
                "import PaperLib.NumberTheory.LSeries.GeneralizedRiemannHypothesis\n"
                "theorem grh_app : True := trivial\n",
                encoding="utf-8",
            )

            data = fgt.build_google_target_queues(
                gfp2026_dir=gfp, paperlib_dir=plib, repo_papers_dir=repo_papers
            )
            s = data["summary"]
            self.assertEqual(s["total_papers_scanned"], 7)
            self.assertEqual(s["paperlib_megatheorem_count"], 3)
            self.assertEqual(s["paperlib_unsharp_axiom_module_count"], 2)

            # Pool A must contain ONLY P1 (core) and P2 (lean_conditional)
            pa_keys = [x["paper_key"] for x in data["pool_a"]]
            self.assertEqual(set(pa_keys), {"2601.00001", "2601.00002"})
            self.assertEqual(s["pool_a_core_readme_count"], 1)
            self.assertEqual(s["pool_a_lean_extra_count"], 1)
            self.assertEqual(s["pool_a_excluded_famous_count"], 1)
            self.assertEqual(data["pool_a_excluded_famous"][0]["paper_key"], "2601.00003")

            # Pool B must contain P1 (non-GRH sharp=False, 2-hop!), P7 (GRH sharp=False), P6 (compact sharp=True)
            pb_keys = [x["paper_key"] for x in data["pool_b"]]
            self.assertEqual(pb_keys, ["2601.00001", "2601.00007", "2601.00006"])
            self.assertEqual(data["pool_b"][0]["category"], "high_risk_unsharp")
            self.assertEqual(
                data["pool_b"][0]["transitive_axiom_modules"],
                ["PaperLib.Comb.UnsharpAx"],
            )
            self.assertEqual(data["pool_b"][1]["category"], "unsharp_famous_open")
            self.assertEqual(data["pool_b"][2]["category"], "compact_zero_axiom_candidate")
            self.assertEqual(s["overlap_keys"], ["2601.00001"])
            # Both synthetic Pool A papers have novel single-paper conjectures -> original_2026 (+5.0)
            self.assertEqual(s["pool_a_original_2026_count"], 2)
            self.assertTrue(all(x["conjecture_novelty"] == "original_2026" for x in data["pool_a"]))

    def test_classify_conjecture_novelty_2026_vs_older_literature(self) -> None:
        # 1. Local / unique 2026 conjecture (even if .tex filename has 2025 timestamp!) -> original_2026 (+5.0)
        nov1, d1 = fgt.classify_conjecture_novelty(
            hypotheses=[{"name": "LargeMinFortMarginalObsConjecture", "origin": "PaperLib", "snippet": "def ..."}],
            cond_section="Section 4 open conjecture (`2025.12.08.BB.JK.SE.no.comments.tex:1447`).",
            plib_hyp_paper_counts={"LargeMinFortMarginalObsConjecture": 1},
        )
        self.assertEqual((nov1, d1), ("original_2026", 5.0))

        # 2. Pre-2026 cited preprint or classic named conjecture -> older_literature (-3.0)
        nov2, d2 = fgt.classify_conjecture_novelty(
            hypotheses=[{"name": "FflvDemazureStringEquivHypothesis", "origin": "paper", "snippet": "def ..."}],
            cond_section="Cleusters, Fourier, and Lerner (`arXiv:2402.01492`).",
            plib_hyp_paper_counts={},
        )
        self.assertEqual((nov2, d2), ("older_literature", -3.0))

        # 3. Shared PaperLib conjecture referenced across >= 2 papers -> older_literature (-3.0)
        nov3, d3 = fgt.classify_conjecture_novelty(
            hypotheses=[{"name": "SharedConjecture", "origin": "PaperLib", "snippet": "def ..."}],
            cond_section="Some shared conjecture.",
            plib_hyp_paper_counts={"SharedConjecture": 2},
        )
        self.assertEqual((nov3, d3), ("older_literature", -3.0))

    def test_find_local_repo_papers_scans_nested_papers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "papers"
            (papers / "formal_papers_2026" / "open_conjectures" / "arxiv_2610_08599").mkdir(parents=True)
            (papers / "formal_papers_2026" / "premise_and_errata" / "arxiv_2606_16571").mkdir(parents=True)
            (papers / "formal_papers_2026" / "verified" / "arxiv_2601_12599").mkdir(parents=True)
            (papers / "standalone" / "arxiv_2612_16887").mkdir(parents=True)
            # Also verify non-arXiv custom projects with lakefile.toml are discovered and .lake is ignored
            custom = papers / "standalone" / "custom_proj"
            (custom / ".lake" / "packages" / "arxiv_9999_99999").mkdir(parents=True)
            (custom / "lakefile.toml").write_text('name = "custom"\n', encoding="utf-8")

            done = fgt._find_local_repo_papers(papers)
            self.assertIn("2610.08599", done)
            self.assertIn("2606.16571", done)
            self.assertIn("2601.12599", done)
            self.assertIn("2612.16887", done)
            self.assertIn("custom_proj", done)
            self.assertNotIn("formal_papers_2026", done)
            self.assertNotIn("open_conjectures", done)
            self.assertNotIn("standalone", done)
            self.assertNotIn("9999.99999", done)


    def test_pool_c_standalone_open_conjectures(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            plib = root / "PaperLib"
            gfp = root / "gfp2026"
            repo_papers = root / "papers"
            plib.mkdir()
            repo_papers.mkdir()

            # C1: Pure standalone 2026-original universal discrete open conjecture (`public def`) -> INCLUDED
            p1 = gfp / "arxiv" / "2605.00001"
            (p1 / "Papers").mkdir(parents=True)
            (p1 / "README.md").write_text("# Graph Coloring Bounds\n", encoding="utf-8")
            (p1 / "Papers" / "Main.lean").write_text(
                "/-- Conjecture 5.1 of this paper on finite graphs. -/\n"
                "@[expose] public def GraphColoringConjecture : Prop :=\n"
                "  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), True\n"
                "theorem graphColoringConjecture_def : GraphColoringConjecture ↔ True := by simp [GraphColoringConjecture]\n",
                encoding="utf-8",
            )

            # C2: Standalone older-literature question (pre-2026 doc-comment) -> INCLUDED as older_literature
            p2 = gfp / "arxiv" / "2605.00002"
            (p2 / "Papers").mkdir(parents=True)
            (p2 / "README.md").write_text("# Classical Number Theory Notes\n", encoding="utf-8")
            (p2 / "Papers" / "Main.lean").write_text(
                "/-- Open question raised by Smith (2019). -/\n"
                "def SmithDivisorQuestion : Prop := ∀ n : ℕ, n ≥ 0\n",
                encoding="utf-8",
            )

            # C3: Unconditionally PROVED in the paper -> EXCLUDED from Pool C
            p3 = gfp / "arxiv" / "2605.00003"
            (p3 / "Papers").mkdir(parents=True)
            (p3 / "README.md").write_text("# Proof of Main Conjecture\n", encoding="utf-8")
            (p3 / "Papers" / "Main.lean").write_text(
                "public def ProvedConjecture (n : ℕ) : Prop := n = n\n"
                "public theorem main_result : ∀ n : ℕ, ProvedConjecture n := fun _ => rfl\n",
                encoding="utf-8",
            )

            # C4: Existentially DISPROVED in the paper -> EXCLUDED from Pool C
            p4 = gfp / "arxiv" / "2605.00004"
            (p4 / "Papers").mkdir(parents=True)
            (p4 / "README.md").write_text("# Disproof Note\n", encoding="utf-8")
            (p4 / "Papers" / "Main.lean").write_text(
                "def BadMatrixConjecture (n : ℕ) : Prop := n = 0\n"
                "theorem counterexample_bad : ∃ n : ℕ, ¬ BadMatrixConjecture n := ⟨1, by decide⟩\n",
                encoding="utf-8",
            )

            # C5: Famous open problem -> EXCLUDED into pool_c_excluded_famous
            p5 = gfp / "arxiv" / "2605.00005"
            (p5 / "Papers").mkdir(parents=True)
            (p5 / "README.md").write_text("# Notes on Collatz\n", encoding="utf-8")
            (p5 / "Papers" / "Main.lean").write_text(
                "def CollatzConjecture : Prop := ∀ n : ℕ, True\n",
                encoding="utf-8",
            )

            # C6: Erratum/Literal helper def -> EXCLUDED by helper name filter
            p6 = gfp / "arxiv" / "2605.00006"
            (p6 / "Papers").mkdir(parents=True)
            (p6 / "README.md").write_text("# Erratum Note\n", encoding="utf-8")
            (p6 / "Papers" / "Main.lean").write_text(
                "def LiteralConjecture : Prop := False\n"
                "def HasUnansweredPQuestion : Prop := True\n",
                encoding="utf-8",
            )

            # C7: Partial special-case theorem proved for trees -> INCLUDED as open_partial
            p7 = gfp / "arxiv" / "2605.00007"
            (p7 / "Papers").mkdir(parents=True)
            (p7 / "README.md").write_text("# Partial Progress on Tree Conjecture\n", encoding="utf-8")
            (p7 / "Papers" / "Main.lean").write_text(
                "def GeneralGraphConjecture (n : ℕ) (G : SimpleGraph (Fin n)) : Prop := True\n"
                "theorem generalGraphConjecture_for_trees (n : ℕ) (G : SimpleGraph (Fin n)) : GeneralGraphConjecture n G := trivial\n",
                encoding="utf-8",
            )

            # C8: Already in Pool A (assumed in downstream theorem) -> strictly EXCLUDED from Pool C
            p8 = gfp / "arxiv" / "2605.00008"
            (p8 / "Papers").mkdir(parents=True)
            (p8 / "README.md").write_text("# Conditional Paper\n", encoding="utf-8")
            (p8 / "Papers" / "Main.lean").write_text(
                "def AssumedConjecture : Prop := ∀ n : ℕ, True\n"
                "def ExtraOpenQuestion : Prop := ∀ n : ℕ, True\n"
                "theorem main_cond (h : AssumedConjecture) : True := trivial\n",
                encoding="utf-8",
            )

            data = fgt.build_google_target_queues(
                gfp2026_dir=gfp, paperlib_dir=plib, repo_papers_dir=repo_papers
            )
            s = data["summary"]
            self.assertEqual([x["paper_key"] for x in data["pool_a"]], ["2605.00008"])

            pc_keys = [x["paper_key"] for x in data["pool_c"]]
            self.assertEqual(set(pc_keys), {"2605.00001", "2605.00002", "2605.00007"})
            # C1 (2026 discrete universal standalone) must rank #1 ahead of C2 (older_literature)
            self.assertEqual(pc_keys[0], "2605.00001")
            by_key = {x["paper_key"]: x for x in data["pool_c"]}
            self.assertEqual(by_key["2605.00001"]["conjecture_novelty"], "original_2026")
            self.assertEqual(by_key["2605.00001"]["resolution_bucket"], "open_standalone")
            self.assertTrue(by_key["2605.00001"]["has_universal_claim"])
            self.assertTrue(by_key["2605.00001"]["is_exact_non_asymptotic"])
            self.assertEqual(s["pool_c_exact_non_asymptotic_count"], 2)
            self.assertEqual(by_key["2605.00002"]["conjecture_novelty"], "older_literature")
            self.assertEqual(by_key["2605.00007"]["resolution_bucket"], "open_partial")

            self.assertEqual(s["pool_c_total_count"], 3)
            self.assertEqual(s["pool_c_standalone_count"], 2)
            self.assertEqual(s["pool_c_partial_count"], 1)
            self.assertEqual(s["pool_c_excluded_famous_count"], 1)
            self.assertEqual(data["pool_c_excluded_famous"][0]["paper_key"], "2605.00005")
            self.assertEqual(s["pool_c_resolved_skipped_decls"]["proved"], 1)
            self.assertEqual(s["pool_c_resolved_skipped_decls"]["disproved"], 1)

    def test_is_exact_non_asymptotic_distinguishes_escape_hatches(self) -> None:
        self.assertTrue(
            fgt.is_exact_non_asymptotic_conjecture(
                "WeaklyChordalCoverDepthConjecture",
                "def WeaklyChordalCoverDepthConjecture : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), True",
            )
        )
        self.assertFalse(
            fgt.is_exact_non_asymptotic_conjecture(
                "AsymptoticColoringConjecture",
                "def AsymptoticColoringConjecture : Prop := ∃ C : ℝ, ∀ (n : ℕ), True",
            )
        )
        self.assertFalse(
            fgt.is_exact_non_asymptotic_conjecture(
                "EventualTightnessConjecture",
                "def EventualTightnessConjecture : Prop := ∀ᶠ n in Filter.atTop, True",
            )
        )
        self.assertFalse(
            fgt.is_exact_non_asymptotic_conjecture(
                "PureExistentialQuestion",
                "def PureExistentialQuestion : Prop := ∃ n : ℕ, n > 5",
            )
        )

    def test_def_equality_and_conditional_not_theorem_not_misclassified(self) -> None:
        # 1. `theorem foo_def : FooConjecture = ...` must NOT mark FooConjecture as proved
        ths = [
            ("bellCramerConjecture_def", " : BellCramerConjecture = ∀ n : ℕ, n ≥ 0"),
            ("not_isPerfectCuboid_of_basisBlockerConjecture", " (h : BasisBlockerConjecture) : ¬ IsPerfectCuboid"),
        ]
        st1, _ = fgt.classify_conjecture_resolution("BellCramerConjecture", ths)
        self.assertEqual(st1, "open_standalone")
        self.assertFalse(
            fgt.is_hyp_proved_unconditionally(
                "BellCramerConjecture",
                " : BellCramerConjecture = ∀ n : ℕ, n ≥ 0",
                "bellCramerConjecture_def",
            )
        )
        # 2. Conditional theorem named `not_X_of_H` assuming H must be `assumed`, NOT `disproved`
        st2, refs2 = fgt.classify_conjecture_resolution("BasisBlockerConjecture", ths)
        self.assertEqual(st2, "assumed")
        self.assertEqual(refs2, ["not_isPerfectCuboid_of_basisBlockerConjecture"])

    def test_pool_d_readme_open_problems_and_pool_c_problem_defs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            gfp = root / "gfp2026"
            plib = root / "PaperLib"
            repo_papers = root / "repo_papers"
            (plib / "Dummy").mkdir(parents=True)
            (plib / "Dummy" / "Ax.lean").write_text("megatheorem dummy_ax (n : ℕ) : n = n\n", encoding="utf-8")
            repo_papers.mkdir(parents=True)

            # Paper 1: *Problem Prop def captured in Pool C (not excluded modeling problem)
            p1 = gfp / "arxiv" / "2609.90001"
            (p1 / "Papers").mkdir(parents=True)
            (p1 / "README.md").write_text("# Graph Rank Bound\n", encoding="utf-8")
            (p1 / "Papers" / "Open.lean").write_text(
                "def RankBoundProblem : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), True\n"
                "theorem rankBoundProblem_def : RankBoundProblem = (∀ (n : ℕ) (G : SimpleGraph (Fin n)), True) := rfl\n"
                "def DcOpfProblem : Prop := True\n",
                encoding="utf-8",
            )

            # Paper 2: README-only unformalized open problem captured in Pool D
            p2 = gfp / "arxiv" / "2609.90002"
            (p2 / "Papers").mkdir(parents=True)
            (p2 / "README.md").write_text(
                "# Cographs and Diamond Sets in Boolean Lattices\n"
                "- Section 8 poses Open Problem 8.1 on finite graphs, which is not formalized as a theorem.\n",
                encoding="utf-8",
            )
            (p2 / "Papers" / "Main.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")

            data = fgt.build_google_target_queues(
                gfp2026_dir=gfp, paperlib_dir=plib, repo_papers_dir=repo_papers
            )
            self.assertEqual([x["paper_key"] for x in data["pool_c"]], ["2609.90001"])
            self.assertEqual(
                [c["name"] for c in data["pool_c"][0]["open_conjectures"]],
                ["RankBoundProblem"],
            )
            self.assertEqual([x["paper_key"] for x in data["pool_d"]], ["2609.90002"])
            self.assertEqual(data["summary"]["pool_d_total_count"], 1)
            self.assertEqual(
                fgt.extract_readme_open_problems("Standard Lean axioms, zero unproven conjecture hypotheses."),
                [],
            )
            self.assertEqual(data["summary"]["paperlib_non_famous_unsharp_megatheorem_count"], 1)


if __name__ == "__main__":
    unittest.main()
