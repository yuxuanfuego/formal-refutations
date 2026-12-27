"""Unit and real-Lean-4 integration tests for v0.6 Dual-Track Exploration & Refutation Engine."""

from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path
from typing import Any

from pipeline.explorer import (
    ExplorationRound,
    build_paper_explore_round_messages,
    _slice_exploration_output_for_triage,
    build_paper_scan_context,
    build_premise_scan_messages,
    extract_target_source_excerpt,
    scan_paper_unproved_premises,
    decide_explore_round_mode,
    detect_exploration_signal,
    build_premise_scan_messages,
    extract_defective_near_miss_signature,
    is_explicit_conjecture_target,
    is_fast_python_crash,
    is_negative_remark_target,
    rank_premise_targets,
    run_iterative_exploration,
    run_python_script,
    triage_paper_target,
)
from pipeline.ingest import IngestedPaper
from pipeline.llm_client import TokenBudgetExceededError
from pipeline.verify_paper import verify_paper
from scripts.validate_formalization_yaml import validate_formalization_yaml


class _ScriptedMockClient:
    """Deterministic mock MiniMaxClient matching `client.chat(...)` for offline dual-track tests."""

    def __init__(self, responses: list[str], *, max_total_tokens: int | None = None) -> None:
        self.model = "mock-minimax-m4"
        self.reasoning_effort = None
        self.max_total_tokens = max_total_tokens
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
        used = len(self.calls) * 100
        if not bypass_budget and self.max_total_tokens is not None and used >= self.max_total_tokens:
            raise TokenBudgetExceededError(used, self.max_total_tokens, progress_label)
        if not self._responses:
            raise AssertionError(
                f"Mock client ran out of scripted responses at label={progress_label!r} "
                f"(previous labels={[c['progress_label'] for c in self.calls]})"
            )
        content = self._responses.pop(0)
        self.calls.append(
            {
                "progress_label": progress_label,
                "reasoning_effort": reasoning_effort,
                "max_tokens": max_tokens,
                "bypass_budget": bypass_budget,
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


class TestDualTrackExplorerUnit(unittest.TestCase):
    def test_build_paper_scan_context_preserves_middle_conjectures(self) -> None:
        head = "Section 1. Introduction.\n" + ("Background text. " * 1500)
        middle = (
            "\n\\section{Section 4}\n"
            "\\begin{conjecture}\\label{conj:mid}\n"
            "Every widget of rank >= 4 has marginal gain >= 4.\n"
            "\\end{conjecture}\n"
            "Assuming Conjecture~\\ref{conj:mid}, Theorem 4.2 follows.\n"
        )
        tail = ("Appendix tables. " * 2500) + "\nSection 6. Conclusion.\n"
        raw = head + middle + tail
        self.assertGreater(len(raw), 60000)

        paper = IngestedPaper(
            paper_id="long_paper",
            title="Long Paper",
            authors=["A"],
            source_type="tex",
            source_ref="long.tex",
            arxiv_id=None,
            arxiv_version=None,
            source_dir=Path("."),
            source_files=["long.tex"],
            raw_text=raw,
            outline_items=[],
            outline_markdown="",
        )
        ctx = build_paper_scan_context(paper, max_chars=40000)
        self.assertIn("Every widget of rank >= 4 has marginal gain >= 4.", ctx)
        self.assertIn("Theorem 4.2 follows", ctx)
        self.assertIn("Section 6. Conclusion.", ctx)

    def test_iterative_exploration_multi_round_repair_and_guardrail(self) -> None:
        with tempfile.TemporaryDirectory(prefix="test_dt_iter_") as tmp:
            wdir = Path(tmp)
            # Round 1: buggy script -> repaired script prints NO_COUNTEREXAMPLE_YET
            # Round 2: finds counterexample -> prints STATUS: COUNTEREXAMPLE_FOUND -> stops before Round 3!
            r1_buggy = "```python\nprint(1 / 0)\n```"
            r1_fixed = "```python\nprint('Tested n<=20: tightest margin 0')\nprint('STATUS: NO_COUNTEREXAMPLE_YET')\n```"
            r2_found = "```python\nassert 40*40 + 40 + 41 == 41*41\nprint('Witness: n=40, val=1681=41*41')\nprint('STATUS: COUNTEREXAMPLE_FOUND')\n```"
            client = _ScriptedMockClient([r1_buggy, r1_fixed, r2_found])

            res = run_iterative_exploration(
                target_id="euler_poly",
                work_dir=wdir,
                client=client,
                round_prompt_builder=lambda r, prior: [
                    {"role": "user", "content": f"round={r} prior={len(prior)}"}
                ],
                repair_prompt_builder=lambda r, code, err: [
                    {"role": "user", "content": f"fix round={r} err={err}"}
                ],
                max_rounds=4,
                max_repairs_per_round=1,
                timeout_sec=15,
            )
            self.assertTrue(res.counterexample_signaled)
            self.assertEqual(len(res.rounds), 2)
            self.assertEqual(res.rounds[0].repairs_used, 1)
            self.assertTrue(res.rounds[0].ok)
            self.assertEqual(res.rounds[1].signal, "counterexample_found")
            self.assertEqual(detect_exploration_signal(True, "foo\nSTATUS: LIKELY_TRUE\n"), "likely_true")

            # Anti-hallucination guardrail: if triage says Disproved with witness_verified_in_output=False -> downgrade!
            client_guard = _ScriptedMockClient(
                [
                    "```python\nprint('STATUS: NO_COUNTEREXAMPLE_YET')\n```",
                    json.dumps(
                        {
                            "target_id": "t_guard",
                            "verdict": "Disproved",
                            "confidence": "low",
                            "witness_verified_in_output": False,
                            "downstream_refuted": False,
                            "short_title": "Hallucinated CE",
                            "triage_rationale": "Guessed without witness.",
                            "witness_summary": "",
                            "items": [],
                        }
                    ),
                ]
            )
            tri = triage_paper_target(
                target={
                    "id": "t_guard",
                    "title": "Guardrail Claim",
                    "statement": "P(n) holds",
                    "definitions": "P(n) := True",
                },
                work_dir=wdir / "guard",
                client=client_guard,
                max_rounds=1,
                timeout_sec=15,
            )
            self.assertEqual(tri["verdict"], "Inconclusive")
            self.assertIn("Guardrail", tri["triage_rationale"])

    def test_polarity_lock_blocks_negative_remark_false_disproof(self) -> None:
        """Polarity Lock must catch negative remarks in scanner/filter AND block false flips to Disproved."""
        self.assertTrue(
            is_negative_remark_target(
                {"paper_polarity": "negative_remark", "title": "Reduction X", "statement": "X fails."}
            )
        )
        self.assertTrue(
            is_negative_remark_target(
                {
                    "title": "Failure of two-leaf reduction",
                    "statement": "The reduction need not remain valid for general cost weights.",
                }
            )
        )
        self.assertFalse(
            is_negative_remark_target(
                {
                    "paper_polarity": "universal_claim",
                    "title": "Universal lower bound",
                    "statement": "For all objects G with f(G) >= 4, gain >= 4.",
                }
            )
        )

        with tempfile.TemporaryDirectory(prefix="test_dt_pol_") as tmp:
            root = Path(tmp)
            # Case A: triage_paper_target downgrades Disproved -> Confirmed_Negative_Remark when refutes_paper_polarity=False
            client_pol = _ScriptedMockClient(
                [
                    "```python\nprint('Witness tree n=8 where reduction fails')\nprint('STATUS: COUNTEREXAMPLE_FOUND')\n```",
                    json.dumps(
                        {
                            "target_id": "rem_neg",
                            "verdict": "Disproved",
                            "confidence": "high",
                            "witness_verified_in_output": True,
                            "refutes_paper_polarity": False,
                            "downstream_refuted": False,
                            "short_title": "Reduction failure witness",
                            "triage_rationale": "Tree n=8 witnesses that the reduction fails (confirming paper remark).",
                            "witness_summary": "n=8 tree",
                            "items": [],
                        }
                    ),
                ]
            )
            tri = triage_paper_target(
                target={
                    "id": "rem_neg",
                    "paper_polarity": "universal_claim",
                    "title": "Ambiguous remark",
                    "statement": "Paper says reduction fails.",
                    "definitions": "Tree defs.",
                },
                work_dir=root / "pol_triage",
                client=client_pol,
                max_rounds=1,
                timeout_sec=15,
            )
            self.assertEqual(tri["verdict"], "Confirmed_Negative_Remark")
            self.assertIn("Polarity Guardrail", tri["triage_rationale"])

            # Case B: verify_paper Trigger 1 skips paper_polarity=negative_remark without exploring it!
            paper_md = root / "neg_remark.md"
            paper_md.write_text("# Note\nRemark: Reduction R need not hold in general.\n", encoding="utf-8")
            scan_neg_only = json.dumps(
                {
                    "has_unproved_premises": True,
                    "scan_summary": "Contains one unproved negative remark.",
                    "targets": [
                        {
                            "id": "neg_1",
                            "kind": "negative_remark",
                            "paper_polarity": "negative_remark",
                            "source_ref": "Section 5",
                            "title": "Failure of reduction R",
                            "definitions": "Standard.",
                            "statement": "Reduction R need not hold in general.",
                            "downstream_dependents": [],
                            "downstream_statement": "",
                            "paper_examples": "",
                            "testability": "high",
                            "rationale": "Negative remark.",
                        }
                    ],
                }
            )
            client_vp = _ScriptedMockClient([scan_neg_only])
            rep = verify_paper(
                paper_id="test_skip_neg",
                input_path=paper_md,
                out_root=root / "papers",
                triage_only=True,
                dual_track=True,
                client_override=client_vp,
            )
            self.assertFalse(rep["dual_track"]["flipped_to_refutation"])
            self.assertEqual(len(rep["dual_track"]["triage_results"]), 0)
            self.assertEqual(len(client_vp.calls), 1)

    def test_targeted_defect_repair_prompt_escalation_and_one_round_pivot_cap(self) -> None:
        """Brand-new DEFECTIVE_NEAR_MISS triggers a 1-round Targeted Defect Repair banner; if the
        same seed reappears in the next round, Round 3 must emit MANDATORY PIVOT to abandon it."""
        r1_defective = ExplorationRound(
            round_idx=1,
            script_path="explore_r1.py",
            code="print('seed')",
            ok=True,
            output=(
                "DEFECTIVE_NEAR_MISS: n=12, edges=[(0,1),(1,2)], defects=1, "
                "remaining_defects=[(0,2,5)], conclusion_margin=-1\n"
                "STATUS: NO_COUNTEREXAMPLE_YET"
            ),
            duration_sec=1.2,
            repairs_used=0,
            signal="continue",
        )
        self.assertIsNotNone(extract_defective_near_miss_signature(r1_defective.output))

        # Round 2: brand-new near-miss -> 1-round repair budget!
        msgs_repair = build_paper_explore_round_messages(
            target_title="Test Bound",
            target_statement="For all X with H(X), C(X) >= 4.",
            definitions="H(X), C(X) exact.",
            round_idx=2,
            max_rounds=4,
            prior_rounds=[r1_defective],
        )
        user_r2 = msgs_repair[-1]["content"]
        self.assertIn("BRAND-NEW LOW-DEFECT NEAR-MISS (1-ROUND REPAIR BUDGET)", user_r2)
        self.assertIn("remaining_defects=[(0,2,5)]", user_r2)
        self.assertNotIn("MANDATORY PIVOT", user_r2)

        # Round 3: Even if Round 2 completely reformatted dict keys/punctuation (v4 scenario!),
        # `last_round_was_repair` hard alternation MUST force MANDATORY PIVOT!
        r2_reformatted = ExplorationRound(
            round_idx=2,
            script_path="explore_r2.py",
            code="print('repair')",
            ok=True,
            output=(
                "DEFECTIVE_NEAR_MISS {'n': 12, 'edges': [(1, 2), (0, 1)], 'defect_count': 1, "
                "'exact_defects': [[0, 2, 5]]}\n"
                "STATUS: NO_COUNTEREXAMPLE_YET"
            ),
            duration_sec=2.0,
            repairs_used=0,
            signal="continue",
        )
        self.assertEqual(decide_explore_round_mode([r1_defective]), "repair")
        self.assertEqual(decide_explore_round_mode([r1_defective, r2_reformatted]), "pivot")
        msgs_pivot = build_paper_explore_round_messages(
            target_title="Test Bound",
            target_statement="For all X with H(X), C(X) >= 4.",
            definitions="H(X), C(X) exact.",
            round_idx=3,
            max_rounds=4,
            prior_rounds=[r1_defective, r2_reformatted],
        )
        user_r3 = msgs_pivot[-1]["content"]
        self.assertIn("MANDATORY PIVOT — ABANDON STALE SEED", user_r3)
        self.assertNotIn("BRAND-NEW LOW-DEFECT NEAR-MISS", user_r3)
        self.assertIn("Fresh Scale-Up Construction", user_r3)

        # Round 4: After Round 3 pivoted to a brand-new larger seed, Round 4 gets 1 repair budget again!
        r3_new_large_seed = ExplorationRound(
            round_idx=3,
            script_path="explore_r3.py",
            code="print('pivot')",
            ok=True,
            output=(
                "DEFECTIVE_NEAR_MISS: {'n': 28, 'edges': [(0, 10), (1, 11)], 'defects': 1}\n"
                "STATUS: NO_COUNTEREXAMPLE_YET"
            ),
            duration_sec=3.0,
            repairs_used=0,
            signal="continue",
        )
        self.assertEqual(decide_explore_round_mode([r1_defective, r2_reformatted, r3_new_large_seed]), "repair")

        # Clean tight-equality round (defects=0, no DEFECTIVE_NEAR_MISS) should trigger NEITHER banner
        r1_clean = ExplorationRound(
            round_idx=1,
            script_path="explore_r1.py",
            code="print('clean')",
            ok=True,
            output="best feasible tight example: margin=4, defects=0\nSTATUS: NO_COUNTEREXAMPLE_YET",
            duration_sec=0.8,
            repairs_used=0,
            signal="continue",
        )
        msgs_clean = build_paper_explore_round_messages(
            target_title="Test Bound",
            target_statement="For all X with H(X), C(X) >= 4.",
            definitions="H(X), C(X) exact.",
            round_idx=2,
            max_rounds=4,
            prior_rounds=[r1_clean],
        )
        self.assertNotIn("BRAND-NEW LOW-DEFECT NEAR-MISS", msgs_clean[-1]["content"])
        self.assertNotIn("MANDATORY PIVOT", msgs_clean[-1]["content"])

    def test_v062_unbuffered_timeout_nonexistence_ranking_and_downstream_flip(self) -> None:
        """v0.6.2 upgrades:
        1. `run_python_script` preserves unbuffered stdout even when a script omits `flush=True` and times out.
        2. Polarity Lock exempts concrete falsifiable nonexistence claims while still skipping true negative remarks.
        3. `rank_premise_targets` prioritizes downstream-used premises & core conjectures over Intro background.
        4. `Downstream_Disproved` flips `verify_paper` cleanly when a premise holds but its downstream corollary fails.
        """
        # 1. Unbuffered stdout preserved on timeout without flush=True
        with tempfile.TemporaryDirectory(prefix="test_v062_unbuf_") as tmp:
            sp = Path(tmp) / "slow_probe.py"
            sp.write_text(
                "import time\nprint('PROGRESS_BATCH_Q5_DONE')\ntime.sleep(5)\n",
                encoding="utf-8",
            )
            ok, out = run_python_script(sp, timeout_sec=1)
            self.assertFalse(ok)
            self.assertIn("PROGRESS_BATCH_Q5_DONE", out)
            self.assertIn("TIMEOUT after 1s", out)

        # 2. Concrete nonexistence claim exemption vs true negative remarks
        nonexist_target = {
            "id": "premise_6",
            "kind": "unproved_claim",
            "paper_polarity": "negative_remark",  # even if LLM mislabels polarity!
            "source_ref": "Proof of Proposition starprop",
            "title": "Asserted nonexistence of a 3-uniform 3-regular linear hypergraph on 10 vertices",
            "statement": "When (n,k,r)=(10,4,3), no 3-regular linear 3-uniform hypergraph exists.",
            "downstream_dependents": ["Proposition starprop"],
            "testability": "high",
        }
        self.assertFalse(is_negative_remark_target(nonexist_target))
        self.assertTrue(
            is_negative_remark_target(
                {
                    "id": "premise_13",
                    "kind": "negative_remark",
                    "paper_polarity": "negative_remark",
                    "title": "Open characterization of regular linear uniform hypergraphs",
                    "statement": "Characterizing regular linear hypergraphs remains open.",
                    "testability": "low",
                }
            )
        )
        self.assertTrue(
            is_negative_remark_target(
                {
                    "id": "premise_7",
                    "kind": "unproved_claim",
                    "paper_polarity": "negative_remark",
                    "title": "Regularity conditions are not sufficient",
                    "statement": "The two stated regularity conditions are not sufficient in general.",
                    "testability": "high",
                }
            )
        )

        # 3. Smart target prioritization
        raw_targets = [
            {
                "id": "premise_1",
                "kind": "unproved_conjecture",
                "paper_polarity": "universal_claim",
                "source_ref": "Introduction, background paragraph",
                "title": "Erdős–Sós tree conjecture mentioned as background",
                "statement": "Every graph with average degree > k-2 contains every tree on k vertices.",
                "downstream_dependents": [],
                "testability": "high",
            },
            {
                "id": "premise_2",
                "kind": "unproved_claim",
                "paper_polarity": "universal_claim",
                "source_ref": "Introduction, paragraph discussing small paths",
                "title": "Exact linear Turan number for P_2",
                "statement": "ex_lin(n, P_2^r) = floor(n/r).",
                "downstream_dependents": [],
                "testability": "high",
            },
            nonexist_target,
            {
                "id": "premise_10",
                "kind": "conditional_hypothesis",
                "paper_polarity": "existential_claim",
                "source_ref": "Theorem b4thm and Theorem P4thm",
                "title": "Existence of Steiner system S(2,r,r^2)",
                "statement": "A Steiner system S(2,r,r^2) exists.",
                "downstream_dependents": ["Theorem b4thm", "Theorem P4thm", "Cor 1", "Cor 2"],
                "testability": "high",
            },
            {
                "id": "premise_11",
                "kind": "unproved_conjecture",
                "paper_polarity": "universal_claim",
                "source_ref": "Conclusion and Future Directions",
                "title": "Sharp upper bound for linear P_4^r",
                "statement": "ex_lin(n, P_4^r) <= ...",
                "downstream_dependents": [],
                "testability": "high",
            },
            {
                "id": "premise_13",
                "kind": "negative_remark",
                "paper_polarity": "negative_remark",
                "title": "Open characterization",
                "statement": "Open characterization.",
                "testability": "high",
            },
        ]
        ranked_ids = [t["id"] for t in rank_premise_targets(raw_targets)]
        # Universal falsifiable claims (`premise_6` with deps, `premise_11` paper conjecture)
        # MUST outrank non-falsifiable existential preconditions (`premise_10`) and Intro background!
        self.assertEqual(
            ranked_ids,
            ["premise_6", "premise_11", "premise_10", "premise_1", "premise_2"],
        )

        # 4. Downstream_Disproved auto-flip in verify_paper(--triage-only)
        with tempfile.TemporaryDirectory(prefix="test_v062_down_") as tmp:
            root = Path(tmp)
            tex = root / "paper.tex"
            tex.write_text(
                "\\title{Palette Stability}\n\\begin{corollary}Edit distance <= O(sqrt(delta)) m^2.\\end{corollary}\n",
                encoding="utf-8",
            )
            client_down = _ScriptedMockClient(
                [
                    json.dumps(
                        {
                            "has_unproved_premises": True,
                            "scan_summary": "Auxiliary digraph claim with downstream stability corollary.",
                            "targets": [
                                {
                                    "id": "premise_1",
                                    "kind": "unproved_claim",
                                    "paper_polarity": "universal_claim",
                                    "source_ref": "Proof of Corollary 3.5",
                                    "title": "Auxiliary digraphs are loopless C3-free",
                                    "definitions": "Palette P=(C,A), G_L, G_R.",
                                    "statement": "G_L and G_R are loopless C3-free.",
                                    "downstream_dependents": ["Corollary 3.5"],
                                    "downstream_statement": "editDist(G_L, F_{m,2}) <= O(sqrt(delta)) m^2 for delta >= 0.",
                                    "testability": "high",
                                    "rationale": "Test premise and downstream bound.",
                                }
                            ],
                        }
                    ),
                    "```python\nprint('m=17 witness: G_L = rev(F_{17,2}), density = 1/3 - 1/(3*289), editDist > 0')\nprint('STATUS: COUNTEREXAMPLE_FOUND')\n```",
                    json.dumps(
                        {
                            "target_id": "premise_1",
                            "verdict": "Confirmed",
                            "confidence": "high",
                            "witness_verified_in_output": True,
                            "refutes_paper_polarity": True,
                            "downstream_refuted": True,
                            "short_title": "Odd-m reversal refutes Corollary 3.5 at delta=0",
                            "triage_rationale": "Premise holds, but explicit m=17 palette refutes downstream stability at delta=0.",
                            "witness_summary": "m=17 palette with G_L = rev(F_{17,2}), density = 96/289.",
                            "refutation_target_statement": "There exists a 17-color palette avoiding P_L, P_R with delta=0 and editDist(G_L, F_{17,2}) > 0.",
                            "formalization_strategy": "Construct Fin 17 palette and evaluate editDist.",
                            "mathlib_queries": ["Fintype.card"],
                            "items": [],
                        }
                    ),
                ]
            )
            rep = verify_paper(
                paper_id="test_downstream_flip",
                input_path=tex,
                out_root=root / "papers",
                triage_only=True,
                max_explore_rounds=2,
                explore_timeout=10,
                client_override=client_down,
                force=True,
            )
            self.assertTrue(rep["passed"])
            dt = rep["dual_track"]
            self.assertTrue(dt["flipped_to_refutation"])
            self.assertEqual(dt["trigger"], "downstream_refutation")
            self.assertTrue(dt["downstream_refuted"])
            self.assertEqual(dt["triage_results"][0]["verdict"], "Downstream_Disproved")

    def test_v063_fast_crash_2x_repair_refute_only_and_token_budget_breaker(self) -> None:
        """v0.6.3 upgrades:
        1. Fast Python coding crashes (SyntaxError/TypeError) get 2 quick repairs, while timeouts get 1.
        2. `fast_triage=True` uses low reasoning effort and defaults `--triage-only` to 3 rounds.
        3. `--refute-only` stops cleanly when no refutation flips (never enters forward proving).
        4. `--max-total-tokens` triggers clean circuit-breaker shutdown and saves `budget_exceeded=True`.
        """
        self.assertTrue(is_fast_python_crash(False, "SyntaxError: invalid syntax", 0.05, 45))
        self.assertTrue(is_fast_python_crash(False, "TypeError: cannot unpack", 0.2, 45))
        self.assertFalse(is_fast_python_crash(False, "TIMEOUT after 45s", 45.0, 45))

        with tempfile.TemporaryDirectory(prefix="test_v063_") as tmp:
            root = Path(tmp)
            # 1. Two consecutive fast Python crashes (SyntaxError -> TypeError -> OK) succeed via 2 repairs!
            client_crash = _ScriptedMockClient(
                [
                    "```python\ndef broken(:\n```",
                    "```python\na, b = 1\n```",
                    "```python\nprint('Witness ok')\nprint('STATUS: COUNTEREXAMPLE_FOUND')\n```",
                ]
            )
            res = run_iterative_exploration(
                target_id="crash_demo",
                work_dir=root / "crash",
                client=client_crash,
                round_prompt_builder=lambda r, prior: [{"role": "user", "content": f"r={r}"}],
                repair_prompt_builder=lambda r, code, err: [{"role": "user", "content": f"fix {err}"}],
                max_rounds=3,
                max_repairs_per_round=1,
                max_fast_crash_repairs=2,
                timeout_sec=15,
                fast_triage=True,
            )
            self.assertEqual(len(res.rounds), 1)
            self.assertTrue(res.rounds[0].ok)
            self.assertEqual(res.rounds[0].repairs_used, 2)
            self.assertTrue(res.counterexample_signaled)
            self.assertTrue(all(c["reasoning_effort"] == "low" for c in client_crash.calls))

            # 2. `--refute-only` skips forward proving when triage is Inconclusive
            tex = root / "paper.tex"
            tex.write_text("\\title{Open Conjecture}\n\\begin{conjecture}P holds.\\end{conjecture}\n", encoding="utf-8")
            scan_json = json.dumps(
                {
                    "has_unproved_premises": True,
                    "scan_summary": "One conjecture.",
                    "targets": [
                        {
                            "id": "p1",
                            "kind": "unproved_conjecture",
                            "paper_polarity": "universal_claim",
                            "source_ref": "Sec 1",
                            "title": "P holds",
                            "definitions": "Exact.",
                            "statement": "For all n, P(n).",
                            "downstream_dependents": [],
                            "downstream_statement": "",
                            "testability": "high",
                            "rationale": "Test P(n).",
                        }
                    ],
                }
            )
            no_ce_py = "```python\nprint('checked')\nprint('STATUS: NO_COUNTEREXAMPLE_YET')\n```"
            inconc_json = json.dumps(
                {
                    "target_id": "p1",
                    "verdict": "Inconclusive",
                    "confidence": "high",
                    "witness_verified_in_output": False,
                    "refutes_paper_polarity": False,
                    "downstream_refuted": False,
                    "short_title": "No CE",
                    "triage_rationale": "None found.",
                    "witness_summary": "",
                    "items": [],
                }
            )
            client_refonly = _ScriptedMockClient([scan_json, no_ce_py, inconc_json])
            rep_ro = verify_paper(
                paper_id="test_refute_only",
                input_path=tex,
                out_root=root / "papers",
                refute_only=True,
                max_explore_rounds=1,
                explore_timeout=10,
                client_override=client_refonly,
                force=True,
            )
            self.assertEqual(rep_ro["mode"], "refute_only")
            self.assertFalse(rep_ro["passed"])
            self.assertTrue(rep_ro["skipped_forward_proving"])
            self.assertEqual(len(client_refonly.calls), 3)

            # 3. `--triage-only` defaults to 3 rounds when max_explore_rounds=None & uses low effort
            client_fast_tri = _ScriptedMockClient(
                [scan_json, no_ce_py, no_ce_py, no_ce_py, inconc_json]
            )
            rep_ft = verify_paper(
                paper_id="test_fast_tri_default3",
                input_path=tex,
                out_root=root / "papers",
                triage_only=True,
                max_explore_rounds=None,
                explore_timeout=10,
                client_override=client_fast_tri,
                force=True,
            )
            exp_calls = [c for c in client_fast_tri.calls if c["progress_label"].startswith("dual_exp#")]
            self.assertEqual(len(exp_calls), 3)
            self.assertTrue(all(c["reasoning_effort"] == "low" for c in exp_calls))
            self.assertEqual(rep_ft["mode"], "triage_only")

            # 4. `--max-total-tokens` trips before Round 2, runs 1 lightweight reserve triage on
            #    completed Round 1 evidence (bypass_budget=True), and halts cleanly with budget_exceeded=True!
            client_budget = _ScriptedMockClient([scan_json, no_ce_py, inconc_json])
            rep_b = verify_paper(
                paper_id="test_budget_breaker",
                input_path=tex,
                out_root=root / "papers",
                triage_only=True,
                max_total_tokens=200,
                max_explore_rounds=3,
                explore_timeout=10,
                client_override=client_budget,
                force=True,
            )
            self.assertFalse(rep_b["passed"])
            self.assertTrue(rep_b["budget_exceeded"])
            self.assertEqual(rep_b["budget_limit"], 200)
            self.assertEqual(rep_b["usage"]["total_tokens"], 300)
            self.assertEqual(len(rep_b["dual_track"]["triage_results"]), 1)
            self.assertTrue(rep_b["dual_track"]["triage_results"][0].get("budget_truncated"))
            self.assertTrue(client_budget.calls[-1]["bypass_budget"])
            self.assertEqual(client_budget.calls[-1]["progress_label"], "dual_triage_reserve#p1")
            self.assertTrue((root / "papers" / "test_budget_breaker" / "verification_report.json").exists())


    def test_v064_max_tokens_scan_cap_verbatim_excerpt_and_head_tail_output(self) -> None:
        """v0.6.4 upgrades:
        1. Explore/triage max_tokens raised from 16384 to 24576 (fast_triage) / 32768 (full).
        2. dual#scan prompt enforces <= 8 targets AND scan_paper_unproved_premises defensively caps at 8.
        3. extract_target_source_excerpt injects ~1.5k verbatim paper text into Triage fidelity prompt.
        4. Verbose exploration stdout keeps both head sanity checks and tail witness/status lines.
        """
        raw_paper = (
            "Introduction. " + ("Filler prose. " * 200)
            + "\n\section{Small Example of a Submodel}\label{ex:small}\n"
            + "Consider f(x; theta) = W_2 sigma(W_1 x) with W_2 = [-2, 0].\n"
            + "The diagram prints -2 sigma(z_1) by typo, whereas the governing formula is -2 sigma(x_1+x_2).\n"
            + ("Trailing appendix text. " * 200)
        )
        target = {
            "id": "premise_7",
            "source_ref": "Appendix A Small Example of a Submodel (`ex:small`)",
            "title": "Concrete end-to-end identity",
            "statement": "The appendix asserts f(x) = -2 sigma(x_1 + x_2).",
        }
        excerpt = extract_target_source_excerpt(raw_paper, target, max_chars=1500)
        self.assertIn("ex:small", excerpt)
        self.assertIn("governing formula is -2 sigma(x_1+x_2)", excerpt)
        self.assertLessEqual(len(excerpt), 1520)

        verbose_out = (
            "SANITY CHECKS OK\n"
            + ("PROGRESS step i\n" * 600)
            + "CANDIDATE WITNESS: x=42\nSTATUS: COUNTEREXAMPLE_FOUND\n"
        )
        sliced = _slice_exploration_output_for_triage(verbose_out, limit=4500)
        self.assertIn("SANITY CHECKS OK", sliced)
        self.assertIn("CANDIDATE WITNESS: x=42", sliced)
        self.assertIn("STATUS: COUNTEREXAMPLE_FOUND", sliced)
        self.assertLessEqual(len(sliced), 4600)

        with tempfile.TemporaryDirectory(prefix="test_v064_") as tmp:
            paper = IngestedPaper(
                paper_id="p_v064",
                title="Test V064",
                authors=["A"],
                source_type="tex",
                source_ref="p.tex",
                arxiv_id=None,
                arxiv_version=None,
                source_dir=Path(tmp),
                source_files=["p.tex"],
                raw_text=raw_paper,
                outline_items=[],
                outline_markdown="",
            )
            scan_msgs = build_premise_scan_messages(paper)
            self.assertIn("AT MOST 8", scan_msgs[-1]["content"])

            twelve_targets = [
                {
                    "id": f"p_{i}",
                    "kind": "unproved_conjecture",
                    "paper_polarity": "universal_claim",
                    "source_ref": f"Sec {i}",
                    "title": f"Claim {i}",
                    "definitions": "Exact",
                    "statement": f"For all n, P_{i}(n).",
                    "downstream_dependents": ["Thm 1"] if i >= 8 else [],
                    "testability": "high" if i >= 4 else "low",
                }
                for i in range(12)
            ]
            scan_client = _ScriptedMockClient([json.dumps({"has_unproved_premises": True, "targets": twelve_targets})])
            scanned = scan_paper_unproved_premises(paper, scan_client)
            self.assertEqual(len(scanned["targets"]), 8)
            surviving_ids = {t["id"] for t in scanned["targets"]}
            for hi in ("p_8", "p_9", "p_10", "p_11"):
                self.assertIn(hi, surviving_ids)

            py_ok = "```python\nprint('checked')\nprint('STATUS: NO_COUNTEREXAMPLE_YET')\n```"
            tri_ok = json.dumps(
                {
                    "target_id": "premise_7",
                    "verdict": "Inconclusive",
                    "confidence": "high",
                    "witness_verified_in_output": False,
                    "refutes_paper_polarity": False,
                    "downstream_refuted": False,
                    "short_title": "Diagram typo only",
                    "triage_rationale": "Verbatim excerpt confirms governing formula is consistent.",
                    "witness_summary": "",
                    "items": [],
                }
            )
            c_fast = _ScriptedMockClient([py_ok, tri_ok])
            triage_paper_target(
                target=target,
                work_dir=Path(tmp) / "fast",
                client=c_fast,
                max_rounds=1,
                timeout_sec=10,
                fast_triage=True,
                source_excerpt=excerpt,
            )
            self.assertEqual(c_fast.calls[0]["max_tokens"], 24576)
            self.assertEqual(c_fast.calls[1]["max_tokens"], 24576)
            self.assertIn("Verbatim Source Paper Excerpt", c_fast.calls[1]["user_content"])
            self.assertIn("governing formula is -2 sigma(x_1+x_2)", c_fast.calls[1]["user_content"])

            c_full = _ScriptedMockClient([py_ok, tri_ok])
            triage_paper_target(
                target=target,
                work_dir=Path(tmp) / "full",
                client=c_full,
                max_rounds=1,
                timeout_sec=10,
                fast_triage=False,
                source_excerpt=excerpt,
            )
            self.assertEqual(c_full.calls[0]["max_tokens"], 32768)
            self.assertEqual(c_full.calls[1]["max_tokens"], 32768)

    def test_v065_preceding_definition_blocks_attached_for_triage_fidelity(self) -> None:
        """v0.6.5: extract_target_source_excerpt prepends matching preceding Definition / recursive
        definition blocks from earlier sections so Triage catches cross-section definition drift
        (e.g., Paley Walsh-Hadamard WH_N vs standard Hadamard H⊗H) without exceeding prompt cap."""
        raw_paper = (
            "\\section{Introduction}\n"
            + ("Background remarks on Fourier analysis. " * 60)
            + "\n\n\\subsection{Walsh--Hadamard matrices}\n"
            r"Define {\emph WH}_N recursively as follows. For N=1 let WH_1 be the Haar matrix. "
            r"For N>1 we define WH_N whose first 2^{N-1} rows form WH_{N-1} \otimes [1,1]/\sqrt{2} "
            r"and last 2^{N-1} rows form WH_{N-1} \otimes [1,-1]/\sqrt{2}." + "\n\n"
            r"\begin{definition}\label{def:unrelated}" + "\n"
            r"Let a Widget be a red-blue coloring of a complete bipartite graph." + "\n"
            r"\end{definition}" + "\n\n"
            r"\begin{definition}\label{def:standard_truncation}" + "\n"
            r"The standard Walsh--Hadamard truncation W_N^{opt} zeroes entries from the first negative entry, "
            r"and B_{N-1,K} = [W_{N-1}^{opt} \otimes (1,1)^T/\sqrt{2} | W_K^{opt} \otimes a(N-K) | T_{N-1,K}]." + "\n"
            r"\end{definition}" + "\n\n"
            + ("Intermediate section proofs and figures. " * 120)
            + "\n\\section{Evidence}\n"
            r"\begin{conjecture}\label{claim:bnk_opt}" + "\n"
            r"For fixed N and K=0,...,N, the norm of B_{N-1,K} is less than that of W_N^{opt}." + "\n"
            r"\end{conjecture}" + "\n"
            + ("Closing discussion. " * 40)
        )
        target = {
            "id": "premise_3",
            "source_ref": "Section 4, Conjecture claim:bnk_opt",
            "title": "Standard two-branch truncations have smaller norm than W_N^opt",
            "definitions": "WH_N is the recursively normalized Walsh-Hadamard matrix; W_N^opt and B_{N-1,K} are truncations.",
            "statement": "For fixed N and K, ||B_{N-1,K}|| < ||W_N^opt||.",
        }
        excerpt = extract_target_source_excerpt(raw_paper, target, max_chars=1200, def_max_chars=1200)
        self.assertIn("[Preceding Definition Context]", excerpt)
        self.assertIn("[Target Passage]", excerpt)
        self.assertIn("WH_{N-1}", excerpt)
        self.assertIn("def:standard_truncation", excerpt)
        self.assertIn("claim:bnk_opt", excerpt)
        self.assertNotIn("def:unrelated", excerpt)
        from pipeline.explorer import ExplorationResult, build_paper_triage_messages
        msgs = build_paper_triage_messages(
            target_id="premise_3",
            target_title=target["title"],
            target_statement=target["statement"],
            definitions=target["definitions"],
            downstream_statement="",
            exploration=ExplorationResult(target_id="premise_3", rounds=[], final_code="", final_output="", combined_output="", counterexample_signaled=False, total_duration_sec=0.0),
            source_excerpt=excerpt,
        )
        self.assertIn("WH_{N-1}", msgs[-1]["content"])
        self.assertIn("claim:bnk_opt", msgs[-1]["content"])

    def test_excerpt_extracts_preceding_construction_and_relative_unlabeled_conjecture(self) -> None:
        """Relative source_ref ('unlabeled conjecture immediately following Theorem thm:...')
        must advance to the actual conjecture block and pull matching preceding \begin{construction}
        blocks via custom LaTeX macros (e.g. \Ms)."""
        raw_paper = (
            "\\section{Symmetric Lower Bounds}\n\n"
            "\\begin{construction}\n"
            "  \\label{cons:symmatm}\n"
            "  Define the matrix \\(\\Ms(n, d)\\) of size \\((d+1) \\times (n+1)\\).\n"
            "  For \\(0 \\leq j \\leq d, 0 \\leq i \\leq n\\), the entry is \\(\\Ms_{j, i} = \\binom{i}{j}\\).\n"
            "\\end{construction}\n\n"
            + ("Background lemma text about lattice bases and determinant bounds.\n\n" * 60)
            + "\\begin{theorem}\n"
            "  \\label{thm:symtradeoff}\n"
            "  Any symmetric torus polynomial approximating majority has high degree.\n"
            "\\end{theorem}\n\n"
            + ("Proof details of Theorem thm:symtradeoff involving \\maj and \\dw.\n\n" * 45)
            + "We conclude with the following conjecture.\n\n"
            "\\begin{conjecture}\n"
            "  For any \\(n \\in \\mathbb{N}, 0 \\leq d < n\\), there is a vector "
            "\\(\\overline{\\psi} \\in \\nulls(\\Ms(n, d)) \\cap \\mathbb{Z}^{n+1}\\) "
            "with smallest \\(\\ell^1\\)-norm and \\(\\overline{\\psi}_n = 1\\).\n"
            "\\end{conjecture}\n"
        )
        target = {
            "id": "premise_2",
            "source_ref": "Paper conclusion, unlabeled conjecture immediately following Theorem thm:symtradeoff",
            "title": "A shortest symmetric integer null-vector has final coordinate one",
            "definitions": "The symmetric nullspace matrix M_hat(n,d) has binomial entries.",
            "statement": "For every n and 0 <= d < n, some shortest integer null-vector has final coordinate 1.",
        }
        excerpt = extract_target_source_excerpt(raw_paper, target, max_chars=1200, def_max_chars=1500)
        self.assertIn("[Preceding Definition Context]", excerpt)
        self.assertIn("[Target Passage]", excerpt)
        self.assertIn(r"\label{cons:symmatm}", excerpt)
        self.assertIn(r"\binom{i}{j}", excerpt)
        self.assertIn(r"\begin{conjecture}", excerpt)
        self.assertIn(r"\overline{\psi}_n = 1", excerpt)


class TestDualTrackEndToEndLean(unittest.TestCase):
    def test_trigger1_unproved_premise_flips_to_lean_refutation_and_passes_audit(self) -> None:
        """Trigger 1: Premise scanner spots unproved conjecture -> 2-round Python explore finds
        counterexample n=40 -> flips to `¬ Claim` -> `run_staged_prover` proves it cleanly through
        KernelCheck + 15 official runLinter!"""
        with tempfile.TemporaryDirectory(prefix="test_dt_trig1_") as tmp:
            root = Path(tmp)
            paper_md = root / "euler_paper.md"
            paper_md.write_text(
                "# On Quadratic Prime Generators\n\n"
                "## Section 4. An Open Conjecture\n\n"
                "Conjecture 4.1 (Unproved): For every natural number n, n^2 + n + 41 is prime.\n"
                "Conditional Corollary 4.2: Assuming Conjecture 4.1, 40^2 + 40 + 41 is prime.\n",
                encoding="utf-8",
            )

            scan_json = json.dumps(
                {
                    "has_unproved_premises": True,
                    "scan_summary": "Conjecture 4.1 is stated without proof and used by Corollary 4.2.",
                    "targets": [
                        {
                            "id": "conj_4_1",
                            "kind": "unproved_conjecture",
                            "source_ref": "Section 4, Conjecture 4.1",
                            "title": "Euler Quadratic Prime Conjecture",
                            "definitions": "Prime means a natural number >= 2 with no nontrivial divisors.",
                            "statement": "For all n : Nat, Nat.Prime (n * n + n + 41).",
                            "downstream_dependents": ["Conditional Corollary 4.2"],
                            "downstream_statement": "Nat.Prime (40 * 40 + 40 + 41).",
                            "paper_examples": "n=0 gives 41 (prime), n=1 gives 43 (prime).",
                            "testability": "high",
                            "rationale": "Directly testable in Python over small n.",
                        }
                    ],
                }
            )
            exp_r1 = (
                "```python\n"
                "def is_prime(k):\n"
                "    return k >= 2 and all(k % d != 0 for d in range(2, int(k**0.5) + 1))\n"
                "assert all(is_prime(n*n + n + 41) for n in range(20))\n"
                "print('All n < 20 are prime')\n"
                "print('STATUS: NO_COUNTEREXAMPLE_YET')\n"
                "```"
            )
            exp_r2 = (
                "```python\n"
                "val = 40 * 40 + 40 + 41\n"
                "assert val == 41 * 41\n"
                "print(f'Verified counterexample: n=40, 40^2+40+41={val}=41*41 (composite!)')\n"
                "print('STATUS: COUNTEREXAMPLE_FOUND')\n"
                "```"
            )
            triage_json = json.dumps(
                {
                    "target_id": "conj_4_1",
                    "verdict": "Disproved",
                    "confidence": "high",
                    "witness_verified_in_output": True,
                    "downstream_refuted": True,
                    "short_title": "Refutation of Euler Quadratic Prime Conjecture",
                    "triage_rationale": "Round 2 verified n=40 gives 40^2+40+41 = 1681 = 41*41, which is composite.",
                    "witness_summary": "n = 40 gives 1681 = 41 * 41, refuting both Conjecture 4.1 and Corollary 4.2.",
                    "refutation_target_statement": "¬ (∀ n : Nat, Nat.Prime (n * n + n + 41))",
                    "formalization_strategy": "Use Mathlib Nat.Prime and witness n = 40 with 41 ∣ 1681.",
                    "mathlib_queries": [],
                    "items": [
                        {
                            "id": "refute_euler",
                            "kind": "theorem",
                            "lean_name": "not_euler_quadratic_prime",
                            "informal_statement": "Not every n^2 + n + 41 is prime (witness n = 40).",
                            "depends_on": [],
                        }
                    ],
                }
            )
            ref_skeleton = (
                "```lean\n"
                "module\n\n"
                "public import Mathlib.Data.Nat.Prime.Basic\n\n"
                "@[expose] public section\n\n"
                "namespace Paper\n\n"
                "-- <<ITEM:refute_euler>>\n"
                "/-- Refutation of Conjecture 4.1 via the counterexample `n = 40` (`40^2 + 40 + 41 = 41 * 41`). -/\n"
                "theorem not_euler_quadratic_prime : ¬ (∀ n : Nat, Nat.Prime (n * n + n + 41)) := by\n"
                "  sorry\n"
                "-- <</ITEM:refute_euler>>\n\n"
                "end Paper\n"
                "```"
            )
            ref_proof = (
                "```lean\n"
                "/-- Refutation of Conjecture 4.1 via the counterexample `n = 40` (`40^2 + 40 + 41 = 41 * 41`). -/\n"
                "theorem not_euler_quadratic_prime : ¬ (∀ n : Nat, Nat.Prime (n * n + n + 41)) := by\n"
                "  intro h\n"
                "  have hp : Nat.Prime (41 * 41) := by simpa using h 40\n"
                "  have h1 : 41 = 1 ∨ 41 = 1 := (Nat.prime_mul_iff.mp hp).elim (fun a ↦ Or.inr a.2) (fun b ↦ Or.inl b.2)\n"
                "  omega\n"
                "```"
            )
            align_json = json.dumps(
                {
                    "overall_verdict": "aligned",
                    "summary": "Refutation faithfully disproves Conjecture 4.1 via n = 40.",
                    "entries": [
                        {
                            "paper_item": "Conjecture 4.1 (negated)",
                            "lean_declaration": "Paper.not_euler_quadratic_prime",
                            "hypotheses_match": "exact",
                            "conclusion_match": "exact",
                            "status": "aligned",
                            "notes": "Exact negation proved.",
                        }
                    ],
                    "formalization_notes": [],
                }
            )

            client = _ScriptedMockClient(
                [scan_json, exp_r1, exp_r2, triage_json, ref_skeleton, ref_proof, align_json]
            )
            report = verify_paper(
                paper_id="test_euler_refute",
                input_path=paper_md,
                out_root=root / "papers",
                mode="staged",
                max_skeleton_iters=2,
                max_item_iters=2,
                max_explore_rounds=3,
                explore_timeout=15,
                skip_skeleton_audit=True,
                blind_audit=False,
                dual_track=True,
                client_override=client,
            )
            self.assertTrue(report["passed"], f"Refutation audit failed: {report['audit']}")
            self.assertEqual(report["mode"], "staged_refutation")
            self.assertTrue(report["dual_track"]["flipped_to_refutation"])
            self.assertEqual(report["dual_track"]["trigger"], "unproved_premise")
            self.assertTrue(report["dual_track"]["downstream_refuted"])
            self.assertTrue(report["audit"]["linter_audit"]["ok"])
            self.assertEqual(len(report["audit"]["linter_audit"]["issues"]), 0)
            yval = validate_formalization_yaml(root / "papers" / "test_euler_refute" / "formalization.yaml")
            self.assertTrue(yval["ok"], f"formalization.yaml failed: {yval}")

    def test_trigger2_forward_stall_flips_to_lean_refutation_and_passes_audit(self) -> None:
        """Trigger 2: Premise scan sees no explicit conjecture -> forward proving stalls on a false
        claim -> fallback explore.py finds counterexample n=5 -> flips to `¬ Claim` -> `run_staged_prover`
        proves `¬ Claim` cleanly through KernelCheck + 15 official runLinter!"""
        with tempfile.TemporaryDirectory(prefix="test_dt_trig2_") as tmp:
            root = Path(tmp)
            paper_md = root / "false_claim.md"
            paper_md.write_text(
                "# A Flawed Linear Bound\n\n"
                "Theorem 1: For every natural number n, 2 * n + 1 < 10.\n",
                encoding="utf-8",
            )

            scan_none = json.dumps(
                {
                    "has_unproved_premises": False,
                    "scan_summary": "Paper states Theorem 1 unconditionally.",
                    "targets": [],
                }
            )
            fwd_plan = json.dumps(
                {
                    "paper_title": "A Flawed Linear Bound",
                    "paper_summary": "Claims 2*n+1 < 10 for all n.",
                    "mathlib_queries": [],
                    "items": [
                        {
                            "id": "thm_1",
                            "kind": "theorem",
                            "source_ref": "Theorem 1",
                            "lean_name": "two_n_add_one_lt_ten",
                            "informal_statement": "For all n : Nat, 2 * n + 1 < 10.",
                            "depends_on": [],
                        }
                    ],
                    "formalization_strategy": "Try omega.",
                }
            )
            fwd_skeleton = (
                "```lean\n"
                "module\n\n"
                "@[expose] public section\n\n"
                "namespace Paper\n\n"
                "-- <<ITEM:thm_1>>\n"
                "/-- Claimed bound `2 * n + 1 < 10` for all `n`. -/\n"
                "theorem two_n_add_one_lt_ten (n : Nat) : 2 * n + 1 < 10 := by\n"
                "  sorry\n"
                "-- <</ITEM:thm_1>>\n\n"
                "end Paper\n"
                "```"
            )
            # Forward proving stalls on both attempts
            fwd_fail1 = "```lean\ntheorem two_n_add_one_lt_ten (n : Nat) : 2 * n + 1 < 10 := by\n  omega\n```"
            fwd_fail2 = "```lean\ntheorem two_n_add_one_lt_ten (n : Nat) : 2 * n + 1 < 10 := by\n  omega\n```"
            # Trigger 2 exploration discovers counterexample n = 5!
            stall_exp = (
                "```python\n"
                "n = 5\n"
                "assert not (2 * n + 1 < 10)\n"
                "print('Counterexample: n=5 gives 2*5+1=11 >= 10')\n"
                "print('STATUS: COUNTEREXAMPLE_FOUND')\n"
                "```"
            )
            stall_triage = json.dumps(
                {
                    "target_id": "stalled_thm_1",
                    "verdict": "Disproved",
                    "confidence": "high",
                    "witness_verified_in_output": True,
                    "downstream_refuted": False,
                    "short_title": "Refutation of Flawed Linear Bound",
                    "triage_rationale": "n = 5 gives 2*5 + 1 = 11 >= 10, refuting Theorem 1.",
                    "witness_summary": "n = 5 violates 2 * n + 1 < 10.",
                    "refutation_target_statement": "¬ (∀ n : Nat, 2 * n + 1 < 10)",
                    "formalization_strategy": "Specialize to n = 5 and close by omega.",
                    "mathlib_queries": [],
                    "items": [
                        {
                            "id": "refute_thm_1",
                            "kind": "theorem",
                            "lean_name": "not_two_n_add_one_lt_ten",
                            "informal_statement": "¬ (∀ n : Nat, 2 * n + 1 < 10).",
                            "depends_on": [],
                        }
                    ],
                }
            )
            ref_skeleton = (
                "```lean\n"
                "module\n\n"
                "@[expose] public section\n\n"
                "namespace Paper\n\n"
                "-- <<ITEM:refute_thm_1>>\n"
                "/-- Refutation of Theorem 1 via counterexample `n = 5`. -/\n"
                "theorem not_two_n_add_one_lt_ten : ¬ (∀ n : Nat, 2 * n + 1 < 10) := by\n"
                "  sorry\n"
                "-- <</ITEM:refute_thm_1>>\n\n"
                "end Paper\n"
                "```"
            )
            ref_proof = (
                "```lean\n"
                "/-- Refutation of Theorem 1 via counterexample `n = 5`. -/\n"
                "theorem not_two_n_add_one_lt_ten : ¬ (∀ n : Nat, 2 * n + 1 < 10) := by\n"
                "  intro h\n"
                "  have h5 := h 5\n"
                "  omega\n"
                "```"
            )
            align_json = json.dumps(
                {
                    "overall_verdict": "aligned",
                    "summary": "Refutation faithfully disproves Theorem 1 via n = 5.",
                    "entries": [
                        {
                            "paper_item": "Theorem 1 (negated)",
                            "lean_declaration": "Paper.not_two_n_add_one_lt_ten",
                            "hypotheses_match": "exact",
                            "conclusion_match": "exact",
                            "status": "aligned",
                            "notes": "Exact negation proved.",
                        }
                    ],
                    "formalization_notes": [],
                }
            )

            client = _ScriptedMockClient(
                [
                    scan_none,
                    fwd_plan,
                    fwd_skeleton,
                    fwd_fail1,
                    fwd_fail2,
                    stall_exp,
                    stall_triage,
                    ref_skeleton,
                    ref_proof,
                    align_json,
                ]
            )
            report = verify_paper(
                paper_id="test_stall_refute",
                input_path=paper_md,
                out_root=root / "papers",
                mode="staged",
                max_skeleton_iters=2,
                max_item_iters=2,
                reset_after=0,
                decompose_after=0,
                max_explore_rounds=2,
                explore_timeout=15,
                skip_skeleton_audit=True,
                blind_audit=False,
                dual_track=True,
                client_override=client,
            )
            self.assertTrue(report["passed"], f"Fallback refutation audit failed: {report['audit']}")
            self.assertEqual(report["mode"], "staged_refutation")
            self.assertTrue(report["dual_track"]["flipped_to_refutation"])
            self.assertEqual(report["dual_track"]["trigger"], "forward_stall")
            self.assertTrue(report["audit"]["linter_audit"]["ok"])
            self.assertEqual(len(report["audit"]["linter_audit"]["issues"]), 0)


    def test_explicit_open_conjecture_outranks_ordinary_lemma_claim(self) -> None:
        """An explicit paper Conjecture/Question (even medium testability) must be tested before
        an ordinary lemma proof-gap claim (high testability) so early exit does not skip it."""
        targets = [
            {
                "id": "lemma_err",
                "kind": "unproved_claim",
                "paper_polarity": "universal_claim",
                "source_ref": "Lemma 2 (unitroot)",
                "title": "Exact finite-h identity",
                "statement": "For all h > 0, LHS = RHS.",
                "downstream_dependents": ["Thm 1", "Thm 2"],
                "testability": "high",
            },
            {
                "id": "open_conj",
                "kind": "unproved_conjecture",
                "paper_polarity": "universal_claim",
                "source_ref": "Conjecture 1, Section 6",
                "title": "Non-Gaussian dependence of the fixed-point gain",
                "statement": "Fixed-point gain depends only on autocovariance.",
                "downstream_dependents": [],
                "testability": "medium",
            },
        ]
        ranked = [t["id"] for t in rank_premise_targets(targets)]
        self.assertEqual(ranked, ["open_conj", "lemma_err"])

    def test_conjectures_only_filters_proof_gaps_and_updates_prompt(self) -> None:
        paper = IngestedPaper(
            paper_id="demo_conjs_only",
            title="Demo Paper",
            authors=["A. Author"],
            source_type="latex",
            source_ref="/tmp/demo.tex",
            arxiv_id=None,
            arxiv_version=None,
            source_dir="/tmp",
            source_files=["demo.tex"],
            raw_text="\section{Open Problems}\n\begin{conjecture} Every graph has property P. \end{conjecture}",
            outline_items=[],
            outline_markdown="- Open Problems",
        )
        msgs_default = build_premise_scan_messages(paper, conjectures_only=False)
        msgs_only = build_premise_scan_messages(paper, conjectures_only=True)
        self.assertNotIn("CONJECTURES-ONLY MODE", msgs_default[1]["content"])
        self.assertIn("CONJECTURES-ONLY MODE", msgs_only[1]["content"])
        self.assertIn("RESPECT STANDING CONVENTIONS", msgs_only[1]["content"])

        targets = [
            {
                "id": "premise_gap",
                "kind": "unproved_claim",
                "paper_polarity": "universal_claim",
                "source_ref": "Section 3, proof of Lemma 3.1",
                "title": "Boundary case k=0 fails",
                "statement": "For all k >= 0, bound holds",
                "downstream_dependents": ["Theorem 3.2"],
                "testability": "high",
            },
            {
                "id": "premise_proof_internal_mistagged",
                "kind": "unproved_conjecture",
                "paper_polarity": "universal_claim",
                "source_ref": "Section 2, proof of Theorem 2.1",
                "title": "Typographical slip in freeze assertion",
                "statement": "Weights freeze after phase i+1",
                "downstream_dependents": [],
                "testability": "high",
            },
            {
                "id": "premise_open_conj",
                "kind": "unproved_conjecture",
                "paper_polarity": "existential_claim",
                "source_ref": "Conclusion, Conjecture 5.1",
                "title": "Main open conjecture",
                "statement": "There exists c > 0 such that ...",
                "downstream_dependents": [],
                "testability": "medium",
            },
            {
                "id": "premise_unlabeled_conj",
                "kind": "unproved_conjecture",
                "paper_polarity": "universal_claim",
                "source_ref": "Section 4, unlabeled conjecture immediately following Theorem 4.2",
                "title": "Symmetric nullspace bound",
                "statement": "For all n >= 2, ...",
                "downstream_dependents": [],
                "testability": "high",
            },
        ]
        self.assertFalse(is_explicit_conjecture_target(targets[0]))
        self.assertFalse(is_explicit_conjecture_target(targets[1]))
        self.assertTrue(is_explicit_conjecture_target(targets[2]))
        self.assertTrue(is_explicit_conjecture_target(targets[3]))

        # Default mode keeps all 4 (proof gap ranked ahead of existential conjecture)
        ranked_default = rank_premise_targets(targets, conjectures_only=False)
        self.assertEqual(len(ranked_default), 4)

        # Conjectures-only mode keeps ONLY the 2 genuine open conjectures
        ranked_only = rank_premise_targets(targets, conjectures_only=True)
        self.assertEqual([t["id"] for t in ranked_only], ["premise_unlabeled_conj", "premise_open_conj"])

        # scan_paper_unproved_premises(conjectures_only=True) defensively strips leaked proof gaps
        mock_payload = json.dumps(
            {"has_unproved_premises": True, "scan_summary": "Mixed", "targets": targets}
        )
        fake_client = _ScriptedMockClient([f"```json\n{mock_payload}\n```"])
        scanned = scan_paper_unproved_premises(paper, fake_client, conjectures_only=True)
        self.assertTrue(scanned["has_unproved_premises"])
        self.assertEqual(
            [t["id"] for t in scanned["targets"]],
            ["premise_open_conj", "premise_unlabeled_conj"],
        )

    def test_explorer_and_triage_prompts_require_positive_and_negative_verifier_baselines(self):
        from pipeline.explorer import ExplorationResult, build_paper_triage_messages
        msgs_r1 = build_paper_explore_round_messages(
            target_title="Test Conj",
            target_statement="For all n >= 7, f(n) = n.",
            definitions="f(n) is the minimum size of a saturated family.",
            round_idx=1,
            max_rounds=3,
        )
        self.assertIn("known positive baseline", msgs_r1[1]["content"])
        self.assertIn("known negative baseline", msgs_r1[1]["content"])

        prior = [
            ExplorationRound(
                round_idx=1,
                script_path="/tmp/r1.py",
                code="print(1)",
                ok=True,
                output="STATUS: NO_COUNTEREXAMPLE_YET",
                signal="continue",
                repairs_used=0,
                duration_sec=1.0,
            )
        ]
        msgs_r2 = build_paper_explore_round_messages(
            target_title="Test Conj",
            target_statement="For all n >= 7, f(n) = n.",
            definitions="f(n) is the minimum size of a saturated family.",
            round_idx=2,
            max_rounds=3,
            prior_rounds=prior,
        )
        self.assertIn("known positive baseline", msgs_r2[1]["content"])
        self.assertIn("known negative baseline", msgs_r2[1]["content"])

        triage_msgs = build_paper_triage_messages(
            target_id="premise_1",
            target_title="Test Conj",
            target_statement="For all n >= 7, f(n) = n.",
            definitions="f(n) is the minimum size.",
            downstream_statement="",
            exploration=ExplorationResult(
                target_id="premise_1",
                rounds=prior,
                final_code="print(1)",
                final_output="STATUS: NO_COUNTEREXAMPLE_YET",
                combined_output="STATUS: NO_COUNTEREXAMPLE_YET",
                counterexample_signaled=False,
                total_duration_sec=1.0,
            ),
        )
        self.assertIn("boolean branch", triage_msgs[1]["content"])
        self.assertIn("positive and negative baselines", triage_msgs[1]["content"])

    def test_triage_and_skeleton_prompts_guard_downstream_biconditional_and_unverified_witnesses(self):
        from pipeline.explorer import (
            ExplorationResult,
            build_paper_triage_messages,
            build_refutation_skeleton_messages,
        )
        from pipeline.prompts import build_skeleton_repair_messages

        prior = [
            ExplorationRound(
                round_idx=1,
                script_path="/tmp/r1.py",
                code="print(1)",
                ok=True,
                output="STATUS: COUNTEREXAMPLE_FOUND",
                signal="counterexample_found",
                repairs_used=0,
                duration_sec=1.0,
            )
        ]
        triage_msgs = build_paper_triage_messages(
            target_id="premise_1",
            target_title="Test Conj",
            target_statement="N(a,b) = N*(a,b)",
            definitions="Standard definitions.",
            downstream_statement="For n=4, P(a,b) <-> Q(a,b).",
            exploration=ExplorationResult(
                target_id="premise_1",
                rounds=prior,
                final_code="print(1)",
                final_output="STATUS: COUNTEREXAMPLE_FOUND",
                combined_output="STATUS: COUNTEREXAMPLE_FOUND",
                counterexample_signaled=True,
                total_duration_sec=1.0,
            ),
        )
        self.assertIn("CRITICAL BICONDITIONAL RULE", triage_msgs[1]["content"])
        self.assertIn("False ↔ False = True", triage_msgs[1]["content"])

        paper = IngestedPaper(
            paper_id="test_paper",
            title="Test",
            authors=[],
            source_type="tex",
            source_ref="a.tex",
            arxiv_id=None,
            arxiv_version=None,
            source_dir=Path("/tmp"),
            source_files=["a.tex"],
            raw_text="Test",
            outline_items=[],
            outline_markdown="",
        )
        skel_msgs = build_refutation_skeleton_messages(paper, {"items": []}, "")
        self.assertIn("NEVER invent, guess, or substitute new unverified", skel_msgs[1]["content"])

        rep_msgs = build_skeleton_repair_messages(paper, {"items": []}, "-- skel", "diag", "", 1)
        self.assertIn("NEVER invent or guess new unverified", rep_msgs[1]["content"])

    def test_explore_round2_includes_obstruction_diagnosis_and_incidence_families(self) -> None:
        from pipeline.explorer import ExplorationRound, build_paper_explore_round_messages

        prior = [
            ExplorationRound(
                round_idx=1,
                ok=True,
                signal="no_counterexample_yet",
                duration_sec=2.0,
                code="print(1)",
                output="BEST_VALID n=8 margin=0\nSTATUS: NO_COUNTEREXAMPLE_YET\n",
                script_path="explore_r1.py",
                repairs_used=0,
            )
        ]
        msgs = build_paper_explore_round_messages(
            target_title="Test Claim",
            target_statement="For all G, P(G) -> Q(G).",
            definitions="G is a finite graph.",
            round_idx=2,
            max_rounds=5,
            prior_rounds=prior,
        )
        content = msgs[1]["content"]
        self.assertIn("small-regime mathematical obstructions", content)
        self.assertIn("incidence-graph", content)
        self.assertIn("Hub + Guard", content)
        self.assertIn("Target strictly INTERIOR steps", content)


    def test_self_test_failure_triggers_fast_crash_and_crashed_repair_preserves_slot(self) -> None:
        from pipeline.explorer import (
            ExplorationRound,
            decide_explore_round_mode,
            is_fast_python_crash,
            is_verifier_self_test_failure,
        )

        out_fail = "VERIFIER_SELF_TEST: positive=False, negative=False\nSTATUS: NO_COUNTEREXAMPLE_YET"
        self.assertTrue(is_verifier_self_test_failure(out_fail))
        self.assertTrue(is_fast_python_crash(False, out_fail, 1.2, 60))
        self.assertTrue(is_fast_python_crash(False, "AssertionError: sanity failed", 0.5, 60))
        self.assertFalse(
            is_verifier_self_test_failure("VERIFIER_SELF_TEST: positive=True, negative=False")
        )

        r1 = ExplorationRound(
            round_idx=1,
            script_path="r1.py",
            code="",
            ok=True,
            output="DEFECTIVE_NEAR_MISS: n=24 defects=1 violating=[(3,16)]\nSTATUS: NO_COUNTEREXAMPLE_YET",
            duration_sec=10.0,
            repairs_used=0,
            signal="continue",
            was_repair_round=False,
        )
        r2_crashed = ExplorationRound(
            round_idx=2,
            script_path="r2.py",
            code="",
            ok=False,
            output="AssertionError",
            duration_sec=1.0,
            repairs_used=2,
            signal="failed",
            was_repair_round=True,
        )
        self.assertEqual(decide_explore_round_mode([r1, r2_crashed]), "repair")

    def test_triage_rejected_false_counterexample_resumes_remaining_rounds(self) -> None:
        import tempfile
        from pathlib import Path
        from pipeline.explorer import triage_paper_target

        class _MockResumeClient:
            def __init__(self) -> None:
                self.reasoning_effort = None
                self.calls = 0

            def chat(self, messages, **kwargs):
                self.calls += 1
                lbl = kwargs.get("progress_label", "")
                if lbl.endswith("#r1"):
                    return {
                        "content": "```python\nprint('BOGUS: gamma=8')\nprint('STATUS: COUNTEREXAMPLE_FOUND')\n```"
                    }
                if lbl.startswith("dual_triage#"):
                    return {
                        "content": '```json\n{"verdict": "Inconclusive", "confidence": "high", "triage_rationale": "Buggy gamma=8 witness rejected.", "witness_verified_in_output": false, "witness_summary": "", "downstream_refuted": false, "items": []}\n```'
                    }
                if lbl.endswith("#r2"):
                    joined = "\n".join(m["content"] for m in messages)
                    assert "Buggy gamma=8 witness rejected" in joined
                    return {
                        "content": "```python\nprint('VERIFIED_WITNESS: n=24')\nprint('STATUS: COUNTEREXAMPLE_FOUND')\n```"
                    }
                return {
                    "content": '```json\n{"verdict": "Disproved", "confidence": "high", "triage_rationale": "Verified n=24 witness.", "witness_verified_in_output": true, "witness_summary": "n=24", "downstream_refuted": false, "items": []}\n```'
                }

        with tempfile.TemporaryDirectory() as td:
            res = triage_paper_target(
                target={"id": "p1", "title": "Claim", "statement": "For all G, P(G)", "definitions": "def P"},
                work_dir=Path(td),
                client=_MockResumeClient(),
                max_rounds=2,
            )
            self.assertEqual(res["verdict"], "Disproved")
            self.assertEqual(len(res["exploration"]["rounds"]), 2)

    def test_explore_round2_includes_interior_step_objective_rule(self) -> None:
        from pipeline.explorer import ExplorationRound, build_paper_explore_round_messages

        r1 = ExplorationRound(
            round_idx=1, script_path="r1.py", code="", ok=True,
            output="STATUS: NO_COUNTEREXAMPLE_YET", duration_sec=1.0, repairs_used=0, signal="continue"
        )
        msgs = build_paper_explore_round_messages(
            target_title="Marginal bound",
            target_statement="For all i <= K, M_i >= 4",
            definitions="def M_i",
            round_idx=2,
            max_rounds=6,
            prior_rounds=[r1],
        )
        self.assertIn("strictly interior steps", msgs[1]["content"])

    def test_scan_prompt_marks_explicit_analytic_inequalities_high_and_guards_definitions(self) -> None:
        from types import SimpleNamespace
        from pipeline.explorer import build_premise_scan_messages

        paper = SimpleNamespace(
            paper_id="test_analytic",
            title="Polygamma Inequality",
            source_type="tex",
            raw_text="Conjecture 1. For all x, y > 0, K(x, y) > -1/2.",
            outline_markdown="- Conjecture 1",
            source_dir=None,
            main_tex_path=None,
        )
        msgs = build_premise_scan_messages(paper, conjectures_only=True)
        body = msgs[1]["content"]
        self.assertIn("VERBATIM DEFINITION FIDELITY", body)
        self.assertIn("special-function inequality", body)
        self.assertIn("polygamma", body)

if __name__ == "__main__":
    unittest.main()
