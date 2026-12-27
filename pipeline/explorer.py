"""Shared Dual-Track Mathematical Exploration & Proven/Disproved Triage Engine (v0.6).

Used by BOTH:
  - `pipeline/tlmc_pipeline.py`: TLMC conjecture exploration (`explore.py`) & Proven/Disproved triage
  - `pipeline/verify_paper.py`:  Paper verification dual-track engine:
      Trigger 1 (Pre-Proof): scan paper for unproved premises / open conjectures / conditional
                             hypotheses, run multi-round Python counterexample search, and flip
                             to formal Lean 4 refutation (`¬ Claim`) if a verified counterexample
                             is found.
      Trigger 2 (Fallback):  when forward proving stalls on an item in `run_staged_prover`, run
                             multi-round Python counterexample exploration on the stalled claim
                             and flip to `¬ Claim` if disproved.

All exploration prompts are strictly domain-agnostic and follow universal mathematical
experimentation principles (exact arithmetic, sanity checks on definitions, near-miss tracking,
iterative structural refinement, and independent witness verification).
"""

from __future__ import annotations

import dataclasses
import json
import os
import re
import subprocess
import time
from pathlib import Path
from typing import Any, Callable

from pipeline.ingest import IngestedPaper
from pipeline.llm_client import MiniMaxClient, TokenBudgetExceededError, extract_code_block, extract_json_block
from pipeline.prompts import LEAN4_V436_SYSTEM_RULES, PLANNER_SYSTEM_PROMPT, _truncate_text


# ---------------- Shared Python Execution Engine ----------------


def run_python_script(script_path: Path, timeout_sec: int = 45) -> tuple[bool, str]:
    """Execute a standalone Python 3 script safely in its parent directory.

    If execution times out, any partial stdout captured before timeout is preserved
    so iterative exploration can still inspect progress and near-misses.
    """
    try:
        env = os.environ.copy()
        env["PYTHONUNBUFFERED"] = "1"
        proc = subprocess.run(
            ["python3", "-u", script_path.name],
            cwd=str(script_path.parent),
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout_sec,
        )
        return proc.returncode == 0, proc.stdout.strip()
    except subprocess.TimeoutExpired as exc:
        partial = ""
        if exc.stdout:
            partial = (
                exc.stdout.decode("utf-8", errors="replace")
                if isinstance(exc.stdout, bytes)
                else str(exc.stdout)
            ).strip()
        msg = f"TIMEOUT after {timeout_sec}s"
        if partial:
            # Keep tail of partial output so near-misses printed before timeout are not lost
            return False, (partial[-5000:] + "\n\n" + msg).strip()
        return False, msg


_FAST_CRASH_ERROR_RE = re.compile(
    r"\b(?:SyntaxError|IndentationError|TabError|TypeError|IndexError|KeyError|"
    r"NameError|AttributeError|ValueError|ZeroDivisionError|UnboundLocalError|AssertionError)\b"
)

_SELF_TEST_FAIL_RE = re.compile(
    r"VERIFIER_SELF_TEST\s*:[^\n]*(?:positive\s*=\s*False|negative\s*=\s*True)",
    re.IGNORECASE,
)


def is_verifier_self_test_failure(output: str) -> bool:
    """Return True when an exploration script reported a failed verifier self-test
    (`positive=False` or `negative=True`) and exited before actually searching."""
    return bool(_SELF_TEST_FAIL_RE.search(output or ""))


def is_fast_python_crash(ok: bool, output: str, exec_sec: float, timeout_sec: int) -> bool:
    """Return True when an exploration script died quickly from a Python coding/runtime bug
    (SyntaxError/TypeError/IndexError/AssertionError/failed self-test) rather than exhausting its search timeout."""
    if ok:
        return False
    if "TIMEOUT after" in output:
        return False
    if is_verifier_self_test_failure(output):
        return True
    return exec_sec < max(10.0, timeout_sec * 0.5) and bool(_FAST_CRASH_ERROR_RE.search(output))


def detect_exploration_signal(ok: bool, output: str) -> str:
    """Parse explicit machine-readable status markers printed by an exploration script."""
    if not ok:
        # Even on timeout, check if a verified counterexample was printed before timeout
        if re.search(r"^\s*STATUS\s*:\s*COUNTEREXAMPLE_FOUND\b", output, re.MULTILINE | re.IGNORECASE):
            return "counterexample_found"
        return "failed"
    if re.search(r"^\s*STATUS\s*:\s*COUNTEREXAMPLE_FOUND\b", output, re.MULTILINE | re.IGNORECASE):
        return "counterexample_found"
    if re.search(r"^\s*STATUS\s*:\s*LIKELY_TRUE\b", output, re.MULTILINE | re.IGNORECASE):
        return "likely_true"
    return "continue"


# ---------------- Exploration Result Dataclasses ----------------


@dataclasses.dataclass
class ExplorationRound:
    round_idx: int
    script_path: str
    code: str
    ok: bool
    output: str
    duration_sec: float
    repairs_used: int
    signal: str  # "counterexample_found" | "likely_true" | "continue" | "failed"
    was_repair_round: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "round": self.round_idx,
            "script_path": self.script_path,
            "ok": self.ok,
            "signal": self.signal,
            "was_repair_round": self.was_repair_round,
            "repairs_used": self.repairs_used,
            "duration_sec": round(self.duration_sec, 2),
            "output_chars": len(self.output),
            "output_preview": self.output[:1200],
        }


@dataclasses.dataclass
class ExplorationResult:
    target_id: str
    rounds: list[ExplorationRound]
    final_code: str
    final_output: str
    combined_output: str
    counterexample_signaled: bool
    total_duration_sec: float
    budget_exceeded: bool = False
    budget_exceeded_error: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "target_id": self.target_id,
            "rounds_run": len(self.rounds),
            "counterexample_signaled": self.counterexample_signaled,
            "total_duration_sec": round(self.total_duration_sec, 2),
            "rounds": [r.to_dict() for r in self.rounds],
        }


# ---------------- General-Purpose Paper Context Slicing ----------------

_PREMISE_SIGNAL_RE = re.compile(
    r"(?:\\begin\{(?:conjecture|conj|question|problem|openproblem|hypothesis)\}"
    r"|\bConjecture\b|\bOpen\s+(?:Problem|Question)\b|\bConditional(?:ly)?\b"
    r"|\bwe\s+conjecture\b|\bassuming\s+(?:Conjecture|Hypothesis|Theorem)\b"
    r"|\bsubject\s+to\b|\bremains?\s+open\b|\bunproved\b|\bunproven\b)",
    re.IGNORECASE,
)


def build_paper_scan_context(paper: IngestedPaper, max_chars: int = 48000) -> str:
    """Build a high-recall text context for scanning unproved premises & conditional theorems.

    For short/medium papers (`<= max_chars`), returns the entire paper text verbatim.
    For long papers, guarantees that ALL conjecture/open-problem/conditional-hypothesis
    passages anywhere in the paper (including middle sections!) are preserved in full
    alongside the opening definitions and outline.
    """
    raw = paper.raw_text
    if len(raw) <= max_chars:
        return raw

    # Merge windows around all premise/conjecture/conditional signals across the entire paper
    spans: list[tuple[int, int]] = []
    for m in _PREMISE_SIGNAL_RE.finditer(raw):
        lo = max(0, m.start() - 1200)
        hi = min(len(raw), m.end() + 2600)
        if spans and lo <= spans[-1][1] + 200:
            spans[-1] = (spans[-1][0], max(spans[-1][1], hi))
        else:
            spans.append((lo, hi))

    head_budget = 18000
    tail_budget = 6000
    parts: list[str] = [
        "=== PAPER OPENING (DEFINITIONS & MAIN SETUP) ===\n" + raw[:head_budget]
    ]
    used = head_budget

    # Add non-overlapping middle/late signal spans
    highlight_budget = max_chars - head_budget - tail_budget
    mid_chunks: list[str] = []
    mid_used = 0
    for lo, hi in spans:
        adj_lo = max(lo, head_budget)
        if hi <= adj_lo:
            continue
        snippet = raw[adj_lo:hi]
        if mid_used + len(snippet) > highlight_budget:
            rem = highlight_budget - mid_used
            if rem > 600:
                mid_chunks.append(
                    f"--- [EXCERPT chars {adj_lo}..{adj_lo + rem}] ---\n" + snippet[:rem]
                )
            break
        mid_chunks.append(f"--- [EXCERPT chars {adj_lo}..{hi}] ---\n" + snippet)
        mid_used += len(snippet)

    if mid_chunks:
        parts.append(
            "=== CONJECTURE / CONDITIONAL / OPEN-PROBLEM EXCERPTS ===\n"
            + "\n\n".join(mid_chunks)
        )
        used += mid_used

    tail_start = max(head_budget, len(raw) - tail_budget)
    parts.append("=== PAPER CONCLUSION ===\n" + raw[tail_start:])
    return "\n\n".join(parts)


# ---------------- Domain-Agnostic Dual-Track Prompts ----------------


_NEGATIVE_REMARK_RE = re.compile(
    r"(?:\bneed\s+not\s+(?:hold|remain|be|preserve|yield)\b"
    r"|\bmay\s+fail\b|\bdoes\s+not\s+(?:necessarily|always)\b"
    r"|\bfailure\s+of\b|\bnot\s+necessarily\s+valid\b"
    r"|\bnot\s+sufficient\b|\bopen\s+characterization\b)",
    re.IGNORECASE,
)

# Concrete falsifiable nonexistence assertions (e.g. "when (n,k,r)=(10,4,3), no such hypergraph exists")
# are universal claims (∀ x, ¬ P(x)) that CAN be refuted by exhibiting a witness — NOT negative remarks!
_NONEXISTENCE_CLAIM_RE = re.compile(
    r"(?:\bnonexistence\s+of\b"
    r"|\bno\s+(?:such\s+)?[A-Za-z0-9_$-]+(?:\s+[A-Za-z0-9_$-]+){0,8}\s+exists?\b"
    r"|\bdoes\s+not\s+exist\b|\bthere\s+is\s+no\b|\bthere\s+exists?\s+no\b)",
    re.IGNORECASE,
)

_BACKGROUND_FAMOUS_RE = re.compile(
    r"(?:mentioned\s+as\s+background|\bbackground\s+(?:conjecture|problem|remark)\b"
    r"|Erd[oő]s[\s–-]+S[oó]s|Riemann\s+Hypothesis|\bGRH\b|Schanuel|Collatz"
    r"|Goldbach|Twin\s+Prime|ABC\s+conjecture|P\s*(?:≠|!=)\s*NP|\bETH\b|\bOVH\b"
    r"|Continuum\s+Hypothesis|Crouzeix|Jacobian\s+Conjecture)",
    re.IGNORECASE,
)


def is_negative_remark_target(target: dict[str, Any]) -> bool:
    """Return True if a scanned target represents a paper's negative remark ('X need not hold')
    rather than a positive/universal claim or concrete falsifiable nonexistence claim asserted by the paper."""
    pol = str(target.get("paper_polarity") or "").strip().lower()
    kind = str(target.get("kind") or "").strip().lower()
    text = f"{target.get('title', '')}\n{target.get('statement', '')}"

    # Exempt concrete falsifiable nonexistence assertions (e.g. "no (10,4,3) hypergraph exists")
    # unless explicitly tagged kind=="negative_remark" or phrased as a general "need not hold" remark.
    if (
        kind != "negative_remark"
        and _NONEXISTENCE_CLAIM_RE.search(text)
        and not _NEGATIVE_REMARK_RE.search(text)
    ):
        return False

    if pol == "negative_remark" or kind == "negative_remark":
        return True
    if pol in {"universal_claim", "existential_claim"}:
        return False
    # Fallback heuristic only when `paper_polarity` was omitted
    return bool(_NEGATIVE_REMARK_RE.search(text))


_EXPLICIT_CONJ_MARKER_RE = re.compile(
    r"\b(?:conjecture|open\s+(?:question|problem)|question|problem|hypothesis|hypotheses)\b",
    re.IGNORECASE,
)
_PROOF_STEP_ONLY_RE = re.compile(
    r"\b(?:proof\s+of|proof-internal|inside\s+proof|typo|typographical\s+slip|gap\s+in\s+proof|missing\s+boundary)\b",
    re.IGNORECASE,
)


def is_explicit_conjecture_target(target: dict[str, Any]) -> bool:
    """Return True iff `target` is an explicit open conjecture, open question/problem, or conditional hypothesis.

    Excludes negative remarks and proof-internal lemma gaps/typos so `--conjectures-only`
    focuses 100% of exploration budget on genuine unresolved conjectures/questions.
    """
    if is_negative_remark_target(target):
        return False
    kind = str(target.get("kind") or "").strip().lower()
    if kind not in {"unproved_conjecture", "conditional_hypothesis", "open_question", "open_problem"}:
        return False
    src_ref = str(target.get("source_ref") or "")
    title = str(target.get("title") or "")
    combined = f"{src_ref}\n{title}"
    if _PROOF_STEP_ONLY_RE.search(combined) and not _EXPLICIT_CONJ_MARKER_RE.search(combined):
        return False
    return True


def rank_premise_targets(
    targets: list[dict[str, Any]],
    *,
    conjectures_only: bool = False,
) -> list[dict[str, Any]]:
    """Filter out negative remarks & low-testability items, then rank testable targets so
    falsifiable universal claims with downstream dependents come BEFORE non-falsifiable
    existential preconditions and unreferenced Introduction background.

    Priority tuple (ascending):
      1. testability: high (0) < medium (1)
      2. bg_penalty: 0 normally; 1 if deps==0 and framed as Introduction/classical background
      3. pol_rank: 0 for falsifiable universal_claim (or unspecified), 1 for existential_claim preconditions
      4. role_rank:
           0 = conditional_hypothesis / unproved_conjecture WITH downstream dependents/statement
           1 = unproved_claim WITH downstream dependents/statement
           2 = paper's own conditional_hypothesis / unproved_conjecture (deps==0)
           3 = standalone unproved_claim (deps==0)
      5. -len(downstream_dependents) (more downstream theorems depending on it first)
      6. original scan index (stable tie-breaker)
    """
    testability_rank = {"high": 0, "medium": 1}
    scored: list[tuple[tuple[int, int, int, int, int, int], dict[str, Any]]] = []
    for idx, t in enumerate(targets):
        if is_negative_remark_target(t):
            continue
        if conjectures_only and not is_explicit_conjecture_target(t):
            continue
        t_level = str(t.get("testability") or "low").strip().lower()
        if t_level not in testability_rank:
            continue
        deps_raw = t.get("downstream_dependents")
        deps_count = len(deps_raw) if isinstance(deps_raw, list) else 0
        has_downstream = deps_count > 0 or bool(str(t.get("downstream_statement") or "").strip())
        kind = str(t.get("kind") or "").strip().lower()
        pol = str(t.get("paper_polarity") or "").strip().lower()
        src_ref = str(t.get("source_ref") or "")
        title_stmt = f"{t.get('title', '')}\n{t.get('statement', '')}"

        is_intro = bool(re.search(r"\b(?:introduction|background|preliminar|literature)\b", src_ref, re.IGNORECASE))
        bg_penalty = 0
        if not has_downstream:
            if _BACKGROUND_FAMOUS_RE.search(title_stmt):
                bg_penalty = 1
            elif is_intro and kind == "unproved_claim" and not re.search(
                r"\b(?:theorem|proposition|lemma|corollary|conjecture)\s+\d", src_ref, re.IGNORECASE
            ):
                bg_penalty = 1

        # Existential preconditions ("Suppose S(2,r,t) exists...") are not refuted by nonexistence at one parameter;
        # always prioritize falsifiable universal claims ahead of existential preconditions.
        pol_rank = 1 if pol == "existential_claim" else 0

        if has_downstream and kind in {"conditional_hypothesis", "unproved_conjecture"}:
            role_rank = 0
        elif has_downstream:
            role_rank = 1
        elif kind in {"conditional_hypothesis", "unproved_conjecture"}:
            role_rank = 2
        else:
            role_rank = 3

        # Prioritize explicit paper conjectures / open questions / hypotheses ahead of ordinary
        # lemma proof-gap claims so early exit on a minor lemma erratum never skips the main conjecture.
        explicit_conj_rank = (
            0
            if (
                bg_penalty == 0
                and kind in {"conditional_hypothesis", "unproved_conjecture"}
                and bool(
                    re.search(
                        r"\b(?:conjecture|open\s+(?:question|problem)|question|problem)\b",
                        f"{src_ref}\n{t.get('title', '')}",
                        re.IGNORECASE,
                    )
                )
            )
            else 1
        )

        key = (bg_penalty, pol_rank, explicit_conj_rank, testability_rank[t_level], role_rank, -deps_count, idx)
        scored.append((key, t))

    scored.sort(key=lambda pair: pair[0])
    return [t for _, t in scored]


def build_premise_scan_messages(
    paper: IngestedPaper,
    *,
    conjectures_only: bool = False,
) -> list[dict[str, str]]:
    """Ask the LLM to identify unproved premises, open conjectures, or conditional hypotheses in a paper."""
    context = build_paper_scan_context(paper, max_chars=48000)
    conjectures_only_directive = (
        """
### CONJECTURES-ONLY MODE (STRICT FOCUS)
- Extract **ONLY explicit Open Conjectures, Open Questions, Open Problems, and Unproved Conditional Hypotheses** that the paper itself leaves unresolved (`kind` MUST be `"unproved_conjecture"` or `"conditional_hypothesis"`).
- **STRICTLY IGNORE** internal proof gaps, unproved steps inside proofs of theorems/lemmas, typographical slips, or missing boundary edge-cases (e.g., $k=0$, $t=0$, or characteristic $2$) inside already-proved lemmas/theorems.
- **RESPECT STANDING CONVENTIONS**: If the paper adopts standing domain assumptions (e.g., odd characteristic, finite simple graphs, $n \ge 2$, positive integers) anywhere in the Preliminaries/Setup, explicitly copy those standing assumptions into `definitions` and `statement` so computational exploration tests the genuine mathematical conjecture rather than a trivial convention omission.
"""
        if conjectures_only
        else ""
    )
    user_prompt = f"""Audit the following mathematical paper from first principles to detect any **unproved premises, open conjectures, unverified assumptions, or conditional theorems/corollaries** whose hypotheses are NOT proved in the paper itself.

Paper ID: {paper.paper_id}
Title: {paper.title}
Source Type: {paper.source_type}

### Extracted Outline
{paper.outline_markdown[:8000]}

### Paper Source Text
{context}

### Task{conjectures_only_directive}
Identify EVERY unproved conjecture, open question, unproved hypothesis, or conditional theorem/corollary in the paper that could potentially be **tested or refuted** computationally from scratch.
- Do NOT list standard background theorems that are already proved in the literature or famous classical background conjectures merely mentioned in passing in the Introduction (unless a theorem in THIS paper explicitly assumes them as a conditional hypothesis!).
- DO list every conjecture/hypothesis stated as open by this paper, assumed without proof, used as a conditional premise for downstream results (populate `downstream_dependents` with every theorem/corollary/remark that uses or references it!), OR any concrete unproved claim/example assertion inside proofs (e.g., an unproved identity or concrete nonexistence claim like *"for parameters (n,k,r)=(10,4,3), no such object exists"*).
- **STRICT POLARITY LOCK**: For every target, copy the **EXACT logical polarity** asserted or conjectured by the paper!
  - NEVER invert a negative remark in the paper (e.g. *"property P need not hold"*, *"reduction R fails"*, *"X does not necessarily imply Y"*) into its positive opposite (*"P always holds"*)! Finding a case where P fails merely *confirms* the paper's negative remark — it does NOT refute the paper.
  - IMPORTANT DISTINCTION: A **concrete falsifiable nonexistence claim** (e.g. *"no 3-regular linear 3-uniform hypergraph exists on 10 vertices"*) IS a falsifiable `"universal_claim"` (refuted by exhibiting ONE concrete witness!), NOT a `"negative_remark"`! Reserve `"negative_remark"` strictly for general non-sufficiency/failure remarks (*"need not hold"*, *"conditions are not sufficient"*, *"open characterization"*).
  - Omit informal negative remarks unless you explicitly tag them `"paper_polarity": "negative_remark"` (and NEVER give a `"negative_remark"` `"testability": "high"` as a refutation target).
- For each target, extract ALL exact mathematical definitions from the paper needed to evaluate the claim self-containedly (so a programmer reading ONLY your JSON can implement the exact definitions in Python without ambiguity!).
  - **VERBATIM DEFINITION FIDELITY**: Copy exact formulas, rounding operators (`floor` vs `ceil`), strict vs non-strict inequalities (`<` vs `≤`), and index bounds verbatim from the paper. If the paper relies on a standard textbook concept without printing its formula (e.g., catenary degree or matroid rank), NEVER guess or invent a formula from memory—explicitly state `"standard textbook definition (not printed in paper)"` and quote any equations from the paper's proofs that constrain it.
- Rank targets by `testability`:
  - `"high"` = discrete/finite/combinatorial/number-theoretic/algebraic/matrix universal claim OR explicit real-analytic / elementary / special-function inequality (e.g., polynomials, exponentials/logs, gamma/polygamma/beta/hypergeometric functions, integrals, explicit ODEs/equilibria, or closed-form functions over ℝ^d or (0,∞)^d) testable with exact or high-precision Python computation;
  - `"medium"` = testable on structured finite, exact, or parametrized families (including explicit analytic/dynamical inequalities over concrete parameter domains);
  - `"low"` = ONLY purely infinitary/abstract/non-constructive existence or asymptotic claims with NO explicit finite or numerical evaluation formula (e.g., general Banach-space/Borel-set/PDE well-posedness claims with no concrete test family).
- **HARD TARGET CAP (AT MOST 8 TARGETS)**: Return **AT MOST 8** highest-value falsifiable targets in `"targets"`, ordered by impact and testability (prioritize explicit open conjectures and conditional hypotheses with downstream dependents first, then concrete discrete universal claims). If the paper has more than 8 candidates, keep ONLY the top 8 and omit minor remarks or incidental examples so your JSON stays concise and never truncates.
- If the paper has NO unproved premises or conditional hypotheses (everything claimed is proved unconditionally inside the paper), return `"has_unproved_premises": false` and `"targets": []`.

Return ONLY a STRICT JSON code block matching this exact schema:
```json
{{
  "has_unproved_premises": true,
  "scan_summary": "2-3 sentence overview of unproved premises or conditional results found (or why none exist)",
  "targets": [
    {{
      "id": "premise_1",
      "kind": "unproved_conjecture | conditional_hypothesis | unproved_claim | negative_remark",
      "paper_polarity": "universal_claim | existential_claim | negative_remark",
      "source_ref": "exact section / conjecture / theorem number from the paper",
      "title": "concise descriptive name",
      "definitions": "complete, self-contained exact definitions of every mathematical object appearing in the claim, copied faithfully from the paper",
      "statement": "exact mathematical statement preserving the paper's EXACT polarity, ALL hypotheses, and ALL quantifiers",
      "downstream_dependents": ["Section/Theorem/Corollary names in the paper that assume this premise"],
      "downstream_statement": "exact mathematical statement of any downstream conditional theorem/bound/threshold that relies on this premise (empty string if none)",
      "paper_examples": "any concrete small examples or boundary values mentioned in the paper (useful for sanity-checking definitions)",
      "testability": "high | medium | low",
      "rationale": "why this premise is unproved/conditional and what computational search could test it"
    }}
  ]
}}
```"""
    return [
        {
            "role": "system",
            "content": (
                "You are a skeptical mathematical referee and formal verification auditor. "
                "Your job is to spot unproved premises, open conjectures, and conditional hypotheses "
                "in a paper with 100% precision and extract exact self-contained definitions. "
                "Keep your private reasoning concise (< 600 words) so you never run out of tokens, "
                "and immediately emit ONLY the requested STRICT JSON block."
            ),
        },
        {"role": "user", "content": user_prompt},
    ]


def extract_defective_near_miss_signature(output: str) -> str | None:
    """Extract a normalized signature for any defective near-miss printed in an exploration output."""
    m = re.search(r"DEFECTIVE_NEAR_MISS\s*:?\s*([^\n]+)", output, re.IGNORECASE)
    if m:
        line = m.group(1).strip()
        core = re.split(r"\b(?:score|tests|elapsed|evaluations)\s*=", line, maxsplit=1, flags=re.IGNORECASE)[0]
        return re.sub(r"\s+", " ", core).strip()[:240]
    m2 = re.search(r"(?:defective\s+near-?miss[^\n]*|defects?\s*[:=]\s*[1-9]\d*[^\n]*)", output, re.IGNORECASE)
    if m2:
        return re.sub(r"\s+", " ", m2.group(0)).strip()[:240]
    return None


def decide_explore_round_mode(prior_rounds: list[ExplorationRound]) -> str:
    """Deterministically alternate Explore/Pivot vs 1-Round Targeted Defect Repair (`last_round_was_repair`).

    Immune to dict-key or punctuation changes between rounds:
    - If the immediately preceding round ALREADY ran as a targeted repair round
      (`last_round_was_repair` is True), ALWAYS return `"pivot"` (abandon old seed,
      scale up, switch construction family).
    - Otherwise, if the immediately preceding round emitted a brand-new defective near-miss,
      grant ONE `"repair"` round.
    - If it repeated an earlier signature, return `"pivot"`.
    - Otherwise return `"explore"`.
    """
    # Filter out crashed/self-test-failed rounds so a broken script never consumes
    # a repair slot or discards a brand-new DEFECTIVE_NEAR_MISS from the previous round.
    effective_rounds = [
        pr for pr in prior_rounds
        if pr.ok and pr.signal != "failed" and not is_verifier_self_test_failure(pr.output)
    ]
    if not effective_rounds:
        return "explore"
    last_round_was_repair = False
    seen_sigs: set[str] = set()
    for idx, pr in enumerate(effective_rounds):
        sig = extract_defective_near_miss_signature(pr.output)
        if idx == len(effective_rounds) - 1:
            if last_round_was_repair or pr.was_repair_round:
                return "pivot"
            if sig is not None and sig not in seen_sigs:
                return "repair"
            if sig is not None and sig in seen_sigs:
                return "pivot"
            return "explore"
        if last_round_was_repair or pr.was_repair_round:
            last_round_was_repair = False
        elif sig is not None and sig not in seen_sigs:
            last_round_was_repair = True
        else:
            last_round_was_repair = False
        if sig is not None:
            seen_sigs.add(sig)
    return "explore"


def build_paper_explore_round_messages(
    *,
    target_title: str,
    target_statement: str,
    definitions: str,
    downstream_statement: str = "",
    paper_examples: str = "",
    round_idx: int = 1,
    max_rounds: int = 4,
    prior_rounds: list[ExplorationRound] | None = None,
    timeout_sec: int = 45,
    fast_triage: bool = False,
) -> list[dict[str, str]]:
    """Build domain-agnostic Python exploration prompts for Round 1 or iterative Round r >= 2."""
    prior_rounds = prior_rounds or []
    downstream_block = (
        f"\n### Downstream Conditional Conclusion (Also Check If a Witness Refutes This!)\n{downstream_statement}\n"
        if downstream_statement.strip()
        else ""
    )
    examples_block = (
        f"\n### Concrete Examples from Paper (for Sanity-Checking Definitions)\n{paper_examples}\n"
        if paper_examples.strip()
        else ""
    )

    if round_idx == 1 or not prior_rounds:
        strategy_section = f"""### Exploration Strategy (Round 1 of {max_rounds})
1. **Exact Definitions & Sanity Check**: Implement every mathematical definition faithfully using ONLY the Python 3 standard library (`math`, `fractions`, `itertools`, `random`, `collections`, etc.) and **exact arithmetic** (`int`, `fractions.Fraction`, exact sets/bitmasks — NEVER rely on floating-point equality or approximate checks). First verify your implementation on small canonical instances (and any examples from the paper) and print those sanity checks.
2. **Aggressive Initial Counterexample Search & Near-Miss Serialization**:
   - Test small exhaustive families, canonical structured / symmetric / extremal constructions, AND deterministic-seed randomized instances.
   - Track BOTH:
     (a) **Best feasible tight instance** (satisfies ALL hypotheses with smallest margin on the conclusion), AND
     (b) **Best non-degenerate defective near-miss** (ALREADY **strictly violates the conclusion** while failing the hypotheses by the **fewest possible defects**, `defects >= 1` — IGNORE trivial/degenerate failures such as disconnected/isolated trivial components or empty/size-1 defects when the hypothesis forbids small defects up to a larger threshold!).
   - Whenever a non-degenerate defective near-miss is found, ALWAYS print a `DEFECTIVE_NEAR_MISS:` block containing its **complete, copy-pasteable Python literal representation** (every parameter/element needed to reconstruct it) PLUS the **exact list of remaining defect(s)** (`defects = k`, listing every violating substructure/constraint) so the next round can surgically repair it!
3. **Strict Self-Verification Before Reporting**:
   - Before printing `STATUS: COUNTEREXAMPLE_FOUND`, run an **independent brute-force/exact re-verification** of EVERY SINGLE hypothesis AND the negation of the conclusion on the candidate witness, and print the complete explicit witness (every parameter/element needed to reconstruct it unambiguously!).
   - **Mandatory Positive & Negative Verifier Self-Test**: Before trusting your independent verifier function `direct_check(...)`, `assert` it on BOTH a known positive baseline (returns `True`) AND a known negative baseline (returns `False`, e.g., an empty/trivial non-satisfying instance), so sign-flip or dropped-mask bugs in the verifier fail immediately!
   - If you also test the downstream conditional conclusion on the witness, print its exact values too.
4. **End Output with Exactly One Status Line**:
   - `STATUS: COUNTEREXAMPLE_FOUND` (ONLY if an independently verified counterexample satisfying ALL hypotheses was found!)
   - `STATUS: NO_COUNTEREXAMPLE_YET` (along with the top feasible tight cases, any serialized `DEFECTIVE_NEAR_MISS:` block, and structural bottlenecks observed so Round 2 can attack them!).
   - Keep runtime comfortably under `{max(10, timeout_sec - 10)}s` (flush stdout regularly so progress is visible)."""
    else:
        history_parts: list[str] = []
        for pr in prior_rounds[-3:]:
            history_parts.append(
                f"#### Round {pr.round_idx} (ok={pr.ok}, signal={pr.signal}, {pr.duration_sec:.1f}s)\n"
                f"Output:\n```\n{pr.output[:4800]}\n```\n"
                f"Script excerpt:\n```python\n{pr.code[:2500]}\n```"
            )
        history_text = "\n\n".join(history_parts)
        round_mode = decide_explore_round_mode(prior_rounds)
        if round_mode == "repair":
            repair_priority_note = (
                "\n> **HIGHEST PRIORITY — BRAND-NEW LOW-DEFECT NEAR-MISS (1-ROUND REPAIR BUDGET)!** "
                "The immediately preceding round found a NEW defective near-miss that strictly violates the conclusion with only a small defect count. "
                "First check that it is **non-degenerate** (not a trivial disconnected/isolated-element defect). If non-degenerate, you have **ONE** round to load/reconstruct that exact near-miss as your starting seed and run **targeted surgical defect repair** to eliminate ONLY the remaining defect(s) while locking the strict conclusion violation. "
                "(If it is a trivial degenerate defect, skip it immediately and move to larger heterogeneous constructions!)\n"
            )
            step1_block = (
                "1. **Targeted Defect Repair (1-Round Budget for This Round ONLY)**:\n"
                "   - Build directly on the brand-new near-miss seed above: enumerate the exact defect(s) and apply **surgical repairs** "
                "(e.g., adding targeted auxiliary/blocking elements aimed at each defect, local edits/rewiring around the defect support, or guided local search minimizing `(defect_count, conclusion_margin)` from that seed) to drive `defect_count -> 0` while keeping the strict conclusion violation!"
            )
        elif round_mode == "pivot":
            repair_priority_note = (
                "\n> **MANDATORY PIVOT — ABANDON STALE SEED & ESCALATE SCALE / STRUCTURE!** "
                "The immediately preceding round ALREADY used its 1-round surgical repair budget without reaching `defects = 0` (Explore ↔ Exploit alternation). "
                "**DO NOT reuse, reconstruct, or keep editing ANY earlier defective near-miss seed!** Abandon all previous small seeds completely, **scale up object size (2×–3× larger parameters than earlier rounds)**, "
                "**break symmetry/homogeneity** (build heterogeneous/asymmetric/composite structures), and explore a qualitatively different mathematical construction family!\n"
            )
            step1_block = (
                "1. **Fresh Scale-Up Construction (DO NOT Reuse Prior Seeds)**:\n"
                "   - Strictly ignore all prior small seeds. Design a **brand-new, larger-scale construction family** (2×–3× larger than previous rounds) specifically chosen to bypass the obstruction seen in earlier rounds."
            )
        else:
            repair_priority_note = ""
            step1_block = (
                "1. **Diagnose Obstruction & Explore New Families**:\n"
                "   - Identify why earlier rounds could not break the conclusion bound while satisfying all hypotheses, and switch to a qualitatively richer construction family."
            )
        strategy_section = f"""### Previous Exploration Rounds (DO NOT Repeat the Same Search!)
{history_text}

### Iterative Refinement Strategy (Round {round_idx} of {max_rounds})
{repair_priority_note}Previous round(s) have NOT yet yielded a verified counterexample. Pause, diagnose **why** previous families satisfied the claim (or failed a hypothesis), and design a **qualitatively different, stronger** Round {round_idx} search:
{step1_block}
2. **Diagnose Small-Regime Obstructions & Escalate Structure**:
   - **Check for small-regime mathematical obstructions first**: if exhaustive/random search at small parameters only hits tight equality (`defects = 0`), ask whether a boundary/final-step invariant mathematically *forces* small or 2-step instances to obey the bound — if so, jump immediately to a strictly higher regime (e.g. `>= 3` stages/steps, `n` in `15..30`) instead of lingering in an obstructed small regime!
   - **Rich structured mathematical constructions**: move beyond uniform random sampling to algebraic, extremal, finite-geometry / block-design / incidence-graph (`AG(2,q)`, `PG(2,q)`, Steiner / BIBD / Levi graphs), Cayley/circulant, recursive/inductive, product, quotient, or composite constructions.
   - **Break symmetry / homogeneity (Hub + Guard / Asymmetric Composites)**: deliberately explore **heterogeneous / asymmetric / mixed-scale** constructions — e.g., combining a high-degree dominant hub with a structured incidence/bipartite core plus targeted auxiliary guard vertices/elements that eliminate small defective substructures without inflating intermediate marginal gains.
   - **Never spend an entire round testing only 1 fixed instance**: whenever you construct an algebraic / finite-geometry / structured candidate that evaluates quickly, ALSO sweep parametric variants, component sizes, auxiliary guard attachments, and local mutations around that construction within your remaining time budget.
3. **Guided Optimization, Anti-Saturation Objective, Serialization & Conciseness**:
   - Combine **heterogeneous / hub-plus-core / finite-geometry structured seeds** (NOT only uniform regular random graphs!) with **guided local search / hill-climbing / simulated annealing / backtracking** directly optimizing `(defect_count, conclusion_margin)`.
   - **Target strictly INTERIOR steps (avoid forced-final-step traps!)**: whenever the claim asserts a lower bound `M_i >= c` over sequential/marginal steps `1 <= i <= K` (`M_i = val(i) - val(i-1)`), check mathematically whether the **FINAL step `i = K`** (`M_K = total - val(K-1)`) is ALWAYS forced `>= c` for EVERY `K` (because any nonempty residual `total - val(K-1)` satisfies the hypothesis's minimum-size invariant!). If the final step `i = K` is ALWAYS forced `>= c`, **NEVER optimize `min(M_1, ..., M_K)` or `M_K`** (that traps local search into impossible final-step cheating with tiny defects!). Instead, enforce `K >= 3` (`val(2) <= total - c`) and **optimize ONLY strictly interior steps `2 <= i <= K - 1`** — specifically minimize `M_2 = val(2) - val(1)` (or `min(M_2, ..., M_(K-1))`) subject to `val(2) <= total - c` (e.g., make step 1 capture a large hub/core while ensuring any 2nd step adds `< c` without collapsing the remaining `>= c` core)!
   - Whenever you find a new **non-degenerate** lowest-defect instance that strictly violates the conclusion (`defects >= 1`, ignoring trivial disconnected/isolated/size-1 defects), ALWAYS print a `DEFECTIVE_NEAR_MISS:` block with its **complete copy-pasteable Python literal representation** AND the **exact list of remaining defect(s)** so the next round can repair it directly!
   - **Fast bitmask + early-exit evaluation & structured surrogate reduction**: make inner candidate evaluation 100x faster using integer bitmasks and early-exit pruning (stop checking larger subsets/higher steps as soon as a violation or boundary saturation is detected; run the full brute-force direct verifier ONLY on a candidate that beats the best margin or triggers `COUNTEREXAMPLE_FOUND`). When unconstrained search over general objects stalls or slows down at medium sizes, reduce to a compact structured/parametric family (e.g., bipartite incidence systems, set-family/hypergraph cores with a hub + auxiliary guard blocks, or block-quotient constructions) where exact checking runs in milliseconds so you can optimize thousands of larger structured instances (`n = 18..40`) within the time budget.
   - Keep the implementation **simple, direct, and concise (`< 160` lines)** using fast exact primitives (e.g., integer bitmasks or clean direct checks) — avoid complex stateful incremental trackers that are error-prone. Keep runtime under `{max(12, timeout_sec - 8)}s`.
4. **Independent Verification**:
   - Before printing `STATUS: COUNTEREXAMPLE_FOUND`, **independently re-verify EVERY SINGLE hypothesis and the conclusion** using a clean direct checker (separate from any fast search heuristic), `assert` that direct checker on BOTH a known positive baseline (`True`) AND a known negative baseline (`False`, e.g., empty/trivial instance) to catch inverted-boolean or dropped-mask bugs, and print the complete explicit witness!
5. **End Output with Exactly One Status Line**:
   - `STATUS: COUNTEREXAMPLE_FOUND` (ONLY with an independently verified full witness!)
   - `STATUS: NO_COUNTEREXAMPLE_YET` (print new tightest margins, serialized `DEFECTIVE_NEAR_MISS:` if any, and structural insights!)
   - `STATUS: LIKELY_TRUE` (ONLY if thorough diverse structural + optimization searches all fail and point to a clear mathematical reason why the claim holds)."""

    user_prompt = f"""Write a fast, self-contained Python 3 exploration script (`explore_r{round_idx}.py`) to test whether the following mathematical claim is TRUE or FALSE (searching aggressively for a genuine counterexample).

### Target Claim: {target_title}
{target_statement}

### Exact Definitions (Implement Faithfully!)
{definitions}
{downstream_block}{examples_block}
{strategy_section}

### Hard Coding Rules
- Python 3 standard library ONLY (no numpy/scipy/networkx/sympy).
- Exact arithmetic ONLY (`int`, `fractions.Fraction`) for all comparisons and verifications.
- **MANDATORY INTERNAL TIME BUDGET (NEVER BLINDLY TIMEOUT)**: Put `import time; T0 = time.monotonic()` at the top of the script and check `if time.monotonic() - T0 > {max(10, timeout_sec - 10)}: break` inside EVERY outer search loop! Print a short progress line (`flush=True`) after each size/parameter batch, and ALWAYS exit cleanly BEFORE `{timeout_sec}s` with a summary of tested parameter ranges, tightest margins / `DEFECTIVE_NEAR_MISS:` (if any), and the final `STATUS: ...` line.
- Keep the script concise (`< 160` lines) and easy to verify — prefer clean direct functions over elaborate classes.
- Deterministic random seed (`random.seed({1000 + round_idx})`) if randomness is used.
- Return ONLY a single fenced ```python ... ``` code block."""

    word_budget = 280 if fast_triage else 500
    return [
        {
            "role": "system",
            "content": (
                "You are a fast, sharp experimental mathematician searching for counterexamples "
                "using short, exact Python 3 scripts (< 160 lines). "
                f"Keep your private reasoning brief and focused (< {word_budget} words — do NOT try to prove "
                "the conjecture in your thoughts; let the Python script do the searching!) and "
                "immediately emit a single clean ```python ... ``` code block."
            ),
        },
        {"role": "user", "content": user_prompt},
    ]


def build_paper_explore_repair_messages(
    *,
    target_title: str,
    target_statement: str,
    last_script: str,
    error_output: str,
    timeout_sec: int = 45,
) -> list[dict[str, str]]:
    user_prompt = f"""The Python exploration script for `{target_title}` failed with an error or timeout.

### Target Claim
{target_statement}

### Error / Output
```
{error_output[:4000]}
```

### Previous Script
```python
{last_script[:8000]}
```

Fix the bug (or speed up the search if it timed out).
- **MANDATORY TIME BUDGET**: Put `import time; T0 = time.monotonic()` at the top and enforce `if time.monotonic() - T0 > {max(10, timeout_sec - 10)}: break` inside every outer search loop so the script ALWAYS exits cleanly BEFORE `{timeout_sec}s` (shrink brute-force parameter bounds if needed!) and prints incremental progress (`flush=True`) after each parameter step.
- Use ONLY Python 3 standard library modules and exact arithmetic. Preserve the `STATUS: COUNTEREXAMPLE_FOUND` / `STATUS: NO_COUNTEREXAMPLE_YET` output convention. Return ONLY a single fenced ```python ... ``` code block."""
    return [
        {
            "role": "system",
            "content": "You fix and optimize Python 3 mathematical exploration scripts concisely. Return ONLY a single fenced ```python ... ``` block.",
        },
        {"role": "user", "content": user_prompt},
    ]



_STD_LATEX_CMDS = {
    "begin", "end", "label", "ref", "eqref", "cite", "text", "textbf", "textit",
    "emph", "emph", "mathrm", "mathbf", "mathbb", "mathcal", "mathsf", "mathfrak",
    "operatorname", "mathop", "left", "right", "big", "Big", "bigg", "Bigg",
    "frac", "dfrac", "tfrac", "sqrt", "sum", "prod", "int", "lim", "sup", "inf",
    "min", "max", "log", "ln", "exp", "sin", "cos", "tan", "det", "dim", "ker",
    "binom", "choose", "overline", "underline", "widehat", "widetilde", "hat",
    "tilde", "bar", "vec", "dot", "ddot", "leq", "geq", "neq", "equiv", "approx",
    "sim", "simeq", "cong", "subset", "subseteq", "supset", "supseteq", "in",
    "notin", "ni", "cap", "cup", "setminus", "times", "cdot", "cdots", "ldots",
    "dots", "forall", "exists", "neg", "land", "lor", "implies", "iff", "to",
    "mapsto", "rightarrow", "leftarrow", "Rightarrow", "Leftarrow", "ell", "eps",
    "varepsilon", "epsilon", "alpha", "beta", "gamma", "delta", "lambda", "mu",
    "nu", "xi", "pi", "rho", "sigma", "tau", "phi", "varphi", "psi", "omega",
    "Gamma", "Delta", "Theta", "Lambda", "Xi", "Pi", "Sigma", "Phi", "Psi", "Omega",
    "norm", "abs", "ip", "langle", "rangle", "lfloor", "rfloor", "lceil", "rceil",
    "quad", "qquad", "hspace", "vspace", "item", "section", "subsection", "subsubsection",
    "paragraph", "footnote", "proof", "qed", "infty", "partial", "nabla", "pm", "mp",
    "mid", "colon", "bmod", "pmod", "mod", "gcd", "lcm", "deg", "rank", "span",
}


def _extract_preceding_definition_blocks(
    prefix_text: str,
    target: dict[str, Any],
    *,
    target_snippet: str = "",
    max_chars: int = 2100,
) -> str:
    """Extract up to 3 relevant preceding Definition/Construction/Notation blocks from earlier sections.

    Prevents cross-section definition drift during Triage (e.g. a later conjecture relying on an
    earlier Definition or Construction block, including custom LaTeX macros used verbatim in the
    target passage).
    """
    if not prefix_text or not prefix_text.strip() or max_chars <= 0:
        return ""
    query_text = " ".join(
        str(target.get(k) or "") for k in ("title", "statement", "definitions")
    )
    if not query_text.strip() and not target_snippet.strip():
        return ""

    # 1. High-weight symbol stems (e.g. WH_N, WH, DTWH, W_N, B_{N-1,K}, ConjDQDilworth)
    sym_stems: list[str] = []
    for m in re.finditer(r"\b([A-Za-z]{1,6})_\{?([A-Za-z0-9,-]+)\}?", query_text):
        base = m.group(1)
        full = f"{base}_{m.group(2)}"
        sym_stems.append(full)
        if len(base) >= 2 and base[0].isupper():
            sym_stems.append(base)
    for m in re.finditer(r"\b([A-Z]{2,8}|[A-Z][a-z]+[A-Z][A-Za-z0-9]*)\b", query_text):
        sym_stems.append(m.group(1))
    sym_stems = list(dict.fromkeys(sym_stems))[:18]

    # 1b. Custom LaTeX macro commands appearing verbatim in the target passage (e.g. \Ms, \Bs, \cG)
    latex_macros: list[str] = []
    if target_snippet:
        for m in re.finditer(r"\\([A-Za-z]{2,16})\b", target_snippet):
            cmd = m.group(1)
            if cmd not in _STD_LATEX_CMDS and cmd.lower() not in _STD_LATEX_CMDS:
                latex_macros.append(f"\\{cmd}")
        latex_macros = list(dict.fromkeys(latex_macros))[:12]

    # 2. Domain words (lowercase, len >= 5, excluding generic prose/math scaffolding)
    stop = {
        "every", "there", "exists", "where", "which", "holds", "satisfies", "satisfy",
        "theorem", "lemma", "conjecture", "proposition", "corollary", "section",
        "appendix", "definition", "define", "defined", "denote", "denoted", "paper",
        "claim", "proof", "false", "counterexample", "bound", "bounds", "standard",
        "following", "below", "above", "given", "other", "these", "those", "their",
        "since", "because", "using", "valid", "indices", "smaller", "larger", "equal",
        "matrix", "matrices", "graph", "graphs", "number", "numbers", "value", "values",
        "function", "functions", "column", "columns", "entries", "entry", "first",
    }
    domain_words = list(
        dict.fromkeys(
            w.lower()
            for w in re.findall(r"[A-Za-z]{5,}", query_text)
            if w.lower() not in stop
        )
    )[:24]

    if not sym_stems and not latex_macros and not domain_words:
        return ""

    # 3. Collect candidate definition/construction spans strictly inside prefix_text
    candidates: list[tuple[int, int, str, bool]] = []
    used_spans: list[tuple[int, int]] = []

    def _overlaps(a: int, b: int) -> bool:
        return any(not (b <= ua or a >= ub) for ua, ub in used_spans)

    env_pat = re.compile(
        r"\\begin\{(definition|defn|construction|notation|convention|terminology|assumption|setup|setting|hypothesis)\*?\}.*?\\end\{\1\*?\}",
        re.DOTALL | re.IGNORECASE,
    )
    for m in env_pat.finditer(prefix_text):
        s, e = m.start(), m.end()
        blk = m.group(0).strip()
        if len(blk) >= 40:
            candidates.append((s, e, blk, True))
            used_spans.append((s, e))

    def_trigger = re.compile(
        r"(?:^|\n)\s*(?:\\textbf\{)?(?:Definition|Construction|Notation|Convention|Setup|Setting)\b"
        r"|\b(?:we\s+define|is\s+defined\s+(?:as|recursively|by)|define\s+(?:the\s+)?[^\n]{1,40}\s+(?:recursively|as\s+follows|to\s+be|by|of\s+size)|recursively\s+as\s+follows)\b",
        re.IGNORECASE,
    )
    para_pat = re.compile(r"(?:^|\n\s*\n)(.*?)(?=\n\s*\n|\Z)", re.DOTALL)
    for m in para_pat.finditer(prefix_text):
        s, e = m.start(1), m.end(1)
        if _overlaps(s, e):
            continue
        blk = m.group(1).strip()
        if 60 <= len(blk) <= 2600 and def_trigger.search(blk):
            candidates.append((s, e, blk, False))
            used_spans.append((s, e))

    if not candidates:
        return ""

    scored: list[tuple[int, int, int, str]] = []
    for s, e, blk, is_env in candidates:
        sym_hits = 0
        for stem in sym_stems:
            pat = r"(?<![A-Za-z0-9])" + re.escape(stem) + r"(?![A-Za-z])"
            if re.search(pat, blk):
                sym_hits += 1
        for mac in latex_macros:
            pat = re.escape(mac) + r"(?![A-Za-z])"
            if re.search(pat, blk):
                sym_hits += 1
        blk_low = blk.lower()
        word_hits = sum(1 for w in domain_words if w in blk_low)
        base_score = 3 * sym_hits + word_hits
        if base_score >= 3:
            score = base_score + (2 if is_env else 0)
            scored.append((score, s, e, blk))

    if not scored:
        return ""

    # Pick top 3 highest-scoring blocks, then restore original document order
    scored.sort(key=lambda item: (-item[0], item[1]))
    chosen = sorted(scored[:3], key=lambda item: item[1])

    per_block = max(350, (max_chars - 30) // len(chosen))
    parts: list[str] = []
    for _, _, _, blk in chosen:
        if len(blk) > per_block:
            blk = blk[:per_block].rstrip() + "..."
        parts.append(blk)
    joined = "\n\n[...]\n\n".join(parts)
    if len(joined) > max_chars:
        joined = joined[:max_chars].rstrip() + "..."
    return joined


def extract_target_source_excerpt(
    paper_text: str,
    target: dict[str, Any],
    *,
    max_chars: int = 1600,
    def_max_chars: int = 2100,
) -> str:
    """Extract a verbatim ~1.5k-char passage around the target plus matching preceding Definition/Construction blocks."""
    if not paper_text or not paper_text.strip():
        return ""
    text = paper_text
    source_ref = str(target.get("source_ref") or "").strip()
    title = str(target.get("title") or "").strip()
    statement = str(target.get("statement") or "").strip()

    anchors: list[str] = []
    for raw in (source_ref, title, statement):
        for m in re.finditer(r"`([^`]{3,60})`", raw):
            anchors.append(m.group(1).strip())
        for m in re.finditer(r"\\label\{([^}]{2,60})\}", raw):
            anchors.append(m.group(1).strip())
    # Bare LaTeX label tokens in source_ref (e.g. `thm:symtradeoff`, `conj:asymlb`, `lem:unitroot`)
    for m in re.finditer(
        r"\b(?:thm|lem|lemma|prop|cor|corr|conj|def|defn|cons|clm|claim|rem|ex|eq|sec|app|assump|hyp|prob|ques):[A-Za-z0-9_.-]+\b",
        source_ref,
        re.IGNORECASE,
    ):
        lbl = m.group(0).strip()
        anchors.append(f"\\label{{{lbl}}}")
        anchors.append(lbl)
    for m in re.finditer(
        r"\b(?:Conjecture|Theorem|Proposition|Lemma|Corollary|Remark|Example|Assumption|Hypothesis|Appendix|Section)\s+[A-Za-z0-9]+(?:\.[A-Za-z0-9]+)*(?!:)",
        source_ref,
        re.IGNORECASE,
    ):
        anchors.append(m.group(0).strip())
    for raw in (source_ref, title):
        for m in re.finditer(r'["“]([^"”]{6,80})["”]', raw):
            anchors.append(m.group(1).strip())
        for seg in re.split(r"[,:;()]+", raw):
            seg = seg.strip()
            if len(seg) >= 12 and not seg.lower().startswith(("section ", "appendix ")):
                anchors.append(seg)

    best_idx = -1
    lower_text = text.lower()
    for anc in anchors:
        if not anc:
            continue
        pos = lower_text.find(anc.lower())
        if pos != -1:
            best_idx = pos
            break

    # If source_ref points to an unlabeled/relative environment following or preceding a landmark
    # (e.g. "unlabeled conjecture immediately following Theorem thm:symtradeoff"), advance/retreat
    # from the landmark to the actual target environment so the excerpt covers the target itself.
    if best_idx != -1:
        rel_after = re.search(
            r"\b(conjecture|question|problem|claim|lemma|proposition|corollary|theorem|remark|hypothesis|assumption)\b.{0,45}\b(?:immediately\s+)?(?:following|after)\b",
            source_ref,
            re.IGNORECASE,
        )
        rel_before = re.search(
            r"\b(conjecture|question|problem|claim|lemma|proposition|corollary|theorem|remark|hypothesis|assumption)\b.{0,45}\b(?:immediately\s+)?(?:before|preceding)\b",
            source_ref,
            re.IGNORECASE,
        )
        if rel_after:
            env_name = rel_after.group(1).lower()
            win = text[best_idx : min(len(text), best_idx + 20000)]
            m_env = re.search(rf"\\begin\{{{env_name}\*?\}}", win, re.IGNORECASE)
            if m_env:
                best_idx = best_idx + m_env.start()
        elif rel_before:
            env_name = rel_before.group(1).lower()
            lo = max(0, best_idx - 15000)
            win = text[lo:best_idx]
            matches = list(re.finditer(rf"\\begin\{{{env_name}\*?\}}", win, re.IGNORECASE))
            if matches:
                best_idx = lo + matches[-1].start()

    if best_idx == -1:
        stop = {
            "every", "there", "exists", "where", "which", "holds", "satisfies",
            "theorem", "lemma", "conjecture", "proposition", "corollary", "section",
            "appendix", "graph", "matrix", "number", "bound", "claim", "paper",
        }
        tokens = [
            tok.lower()
            for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_]{4,}", f"{source_ref} {title} {statement}")
            if tok.lower() not in stop
        ]
        uniq_tokens = list(dict.fromkeys(tokens))[:16]
        if uniq_tokens:
            step = max(200, max_chars // 3)
            best_score = 0
            for start in range(0, len(text), step):
                win = lower_text[start : start + max_chars]
                score = sum(1 for t in uniq_tokens if t in win)
                if score > best_score:
                    best_score = score
                    best_idx = start + min(350, len(win) // 4)
            if best_score < 2:
                return ""
        else:
            return ""

    lead = min(350, max_chars // 4)
    start = max(0, best_idx - lead)
    end = min(len(text), start + max_chars)
    start = max(0, end - max_chars)
    snippet = text[start:end].strip()
    if start > 0:
        snippet = "..." + snippet
    if end < len(text):
        snippet = snippet + "..."
    if def_max_chars > 0 and start > 0:
        # Focus macro extraction on the immediate target environment/window around best_idx
        # so custom macros from unrelated neighboring proofs do not drown out the target's symbols.
        core_window = text[max(0, best_idx - 80) : min(len(text), best_idx + 520)]
        def_ctx = _extract_preceding_definition_blocks(
            text[:start], target, target_snippet=core_window, max_chars=def_max_chars
        )
        if def_ctx:
            return f"[Preceding Definition Context]\n{def_ctx}\n\n[Target Passage]\n{snippet}"
    return snippet


def _slice_exploration_output_for_triage(output: str, limit: int = 4500) -> str:
    """Keep both initial sanity checks and final witness/status block when output is verbose."""
    if len(output) <= limit:
        return output
    head_len = min(1500, limit // 3)
    tail_len = limit - head_len - 40
    return f"{output[:head_len]}\n... [middle {len(output) - head_len - tail_len} chars truncated] ...\n{output[-tail_len:]}"


def build_paper_triage_messages(
    *,
    target_id: str,
    target_title: str,
    target_statement: str,
    definitions: str,
    downstream_statement: str,
    exploration: ExplorationResult,
    source_excerpt: str = "",
) -> list[dict[str, str]]:
    """Judge Disproved / Confirmed / Inconclusive strictly from actual Python execution output,
    and when Disproved, produce a concrete Lean 4 v4.36.0 refutation DAG plan."""
    round_summaries: list[str] = []
    for r in exploration.rounds:
        sliced_out = _slice_exploration_output_for_triage(r.output, limit=4500)
        round_summaries.append(
            f"### Round {r.round_idx} (ok={r.ok}, signal={r.signal}, {r.duration_sec:.1f}s)\n"
            f"Output:\n```\n{sliced_out}\n```\n"
            f"Script:\n```python\n{r.code[:3500]}\n```"
        )
    rounds_block = "\n\n".join(round_summaries)
    excerpt_block = (
        f"\n### Verbatim Source Paper Excerpt (Fidelity Ground Truth)\n"
        f"```text\n{source_excerpt[:4000]}\n```\n"
        if source_excerpt.strip()
        else ""
    )

    user_prompt = f"""Critically audit the Python exploration results below for Target `{target_id}` (`{target_title}`) and decide strictly whether a **genuine, verified counterexample** was found.

### Target Claim Under Test
{target_statement}

### Exact Definitions
{definitions}

### Downstream Conditional Conclusion (if any)
{downstream_statement or "(None)"}
{excerpt_block}
### Executed Python Exploration Logs
{rounds_block}

### Strict Verification, Polarity Lock & Anti-Hallucination Rules
1. **STRICT POLARITY LOCK**: Check the logical direction of what the PAPER actually asserts or conjectures!
   - Set `"refutes_paper_polarity": true` ONLY IF the witness refutes the **paper's own claimed/conjectured statement**!
   - If the paper itself asserted a **negative remark** (e.g., *"reduction R fails"* or *"property P need not hold"*) and the Python script constructed an example where R fails / P fails, that **CONFIRMS** the paper's negative remark rather than refuting the paper! In that case you MUST set `"refutes_paper_polarity": false` and `"verdict": "Confirmed_Negative_Remark"` (NEVER `"Disproved"`!).
2. Set `"verdict": "Disproved"` **IF AND ONLY IF**:
   - `"refutes_paper_polarity"` is `true`, AND
   - An executed script above actually printed a **complete, explicit concrete counterexample witness**, AND
   - You have carefully audited EVERY line and boolean branch (`if ok:` vs `if not ok:`, bitmask `& bits` filters, quantifier directions) of the script's independent verifier AND confirmed that the verifier was tested on both positive and negative baselines (or is trivially verifiable by inspection) and that the witness genuinely satisfies **ALL hypotheses** of the target claim (no dropped hypothesis, no inverted condition, no floating-point rounding illusion!) and strictly violates the conclusion, AND
   - **VERBATIM SOURCE FIDELITY CHECK**: Cross-check the paraphrased target definitions, earlier foundational definitions (including `[Preceding Definition Context]` such as matrix/ordering/Kronecker conventions), & target statement against the **Verbatim Source Paper Excerpt** above (when provided)! If the apparent counterexample only exploits a scanner paraphrase, drops a standing hypothesis/restriction present in the verbatim paper text, OR merely exploits an isolated diagram/caption typographical slip that directly contradicts the paper's explicit governing equation (e.g., an illustrative figure misprinting an extra activation while the explicit displayed formula is correct), you MUST NOT mark it `"Disproved"` — set `"verdict": "Inconclusive"`, `"witness_verified_in_output": false`, and document the notation/paraphrase discrepancy in `"triage_rationale"`.
3. If the script had a definition bug (false positive!), or only found near-misses, or timed out without verifying a complete witness, you MUST set `"verdict": "Inconclusive"` (or `"Confirmed"` if there is strong evidence/proof it holds) and explain the gap in `"triage_rationale"`.
4. If `"verdict": "Disproved"`:
   - **STRICT DOWNSTREAM REFUTATION CHECK**: Set `"downstream_refuted": true` **IF AND ONLY IF** an executed script above explicitly evaluated and printed a verified counterexample witness strictly falsifying `"downstream_statement"`.
     - **CRITICAL BICONDITIONAL RULE**: If `"downstream_statement"` is an equivalence `P ↔ Q`, a witness where BOTH `P` and `Q` are false (`¬P ∧ ¬Q`) evaluates `False ↔ False = True` and **DOES NOT refute `P ↔ Q`**! Refuting `P ↔ Q` requires an executed, verified witness where one side holds and the other fails (`(P ∧ ¬Q)` or `(¬P ∧ Q)`).
     - When `"downstream_refuted"` is `false`, do **NOT** plan any theorem/lemma claiming `¬ DownstreamConclusion` in `"items"`.
   - Design a clean, modular Lean 4 v4.36.0 + pure Mathlib formalization plan (`items`) to prove `¬ Claim` (and `¬ DownstreamConclusion` ONLY if `"downstream_refuted"` is `true` with an executed witness!) with **ZERO `sorry`, ZERO `native_decide`, ZERO `bv_decide`, standard axioms only**.
   - Plan realistic helper lemmas (definitions, witness construction, verifying each hypothesis on the witness, verifying conclusion violation, main negation theorem).
5. **DOWNSTREAM COROLLARY REFUTATION**: If the target premise itself holds (`Confirmed`), **BUT** an executed script above printed a complete, independently verified concrete witness that strictly refutes `"downstream_statement"`, set `"verdict": "Downstream_Disproved"`, `"witness_verified_in_output": true`, `"refutes_paper_polarity": true`, `"downstream_refuted": true`, and populate `"witness_summary"`, `"refutation_target_statement"`, `"formalization_strategy"`, and `"items"` to formally prove `¬ DownstreamConclusion` in Lean 4!

Return ONLY a STRICT JSON code block matching this exact schema:
```json
{{
  "target_id": "{target_id}",
  "verdict": "Disproved | Downstream_Disproved | Confirmed | Confirmed_Negative_Remark | Inconclusive",
  "confidence": "high | medium | low",
  "witness_verified_in_output": true,
  "refutes_paper_polarity": true,
  "downstream_refuted": false,
  "short_title": "concise title for the refutation or finding",
  "triage_rationale": "3-5 sentences rigorously explaining the verdict and auditing the Python script's definition fidelity",
  "witness_summary": "complete explicit specification of the counterexample witness and all its verified invariants (empty string if not Disproved)",
  "refutation_target_statement": "precise mathematical statement of ¬ Claim (and ¬ Downstream if refuted)",
  "formalization_strategy": "concrete Lean 4 v4.36.0 + pure Mathlib proof blueprint (NO native_decide/bv_decide)",
  "mathlib_queries": ["up to 12 short Mathlib identifiers/concepts to ground"],
  "items": [
    {{
      "id": "lem_1",
      "kind": "lemma | proposition | theorem | corollary",
      "lean_name": "snake_case_name",
      "informal_statement": "concise statement",
      "depends_on": []
    }}
  ]
}}
```"""
    return [
        {"role": "system", "content": PLANNER_SYSTEM_PROMPT},
        {"role": "user", "content": user_prompt},
    ]


def build_refutation_skeleton_messages(
    paper: IngestedPaper,
    plan: dict[str, Any],
    mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Stage-A Skeleton builder for formally DISPROVING (`¬ Claim`) a refuted paper premise or stalled lemma."""
    plan_json = json.dumps(plan, indent=2, ensure_ascii=False)
    user_prompt = f"""Write ONLY the Stage-A **Skeleton** of `{lib_name}/Main.lean` to formally **DISPROVE** (`¬ Claim`) the refuted mathematical claim documented below (`{paper.title}`).

### Formalization Refutation Plan
```json
{plan_json}
```

### Grounded Local Mathlib v4.36.0 Declarations
{mathlib_context or "(Use only standard, verified Mathlib v4.36.0 imports and declarations.)"}

### Exact Definitions, Refuted Claim & Verified Counterexample Witness
{_truncate_text(paper.raw_text, limit=18000)}

### Strict Refutation Fidelity Rules
1. Define ALL mathematical concepts faithfully to the source paper (exact definitions, no weakened predicates, no extra hypotheses that make the negation easier or vacuous!).
2. Explicitly construct ONLY the Python-verified concrete counterexample witness from the plan in Lean 4 (with complete computable/definitional bodies — NO `sorry` inside `def` / `structure` / `abbrev`!). **NEVER invent, guess, or substitute new unverified numerical/combinatorial counterexample parameters or secondary witnesses!**
3. State lemmas proving EVERY SINGLE hypothesis of the target claim holds on the verified witness, a lemma proving the conclusion fails on the witness, and the main theorem proving `¬ Claim` (plus `¬ DownstreamConclusion` ONLY if the verified witness itself refutes it and it is planned).
4. Pure Lean 4 kernel compliance: NEVER use `native_decide`, `bv_decide`, `sorry` (outside `-- <<ITEM:...>>` stubs), `axiom`, or `set_option`.
5. Start with `module`, minimal `public import ...`, private `import ...`, `@[expose] public section`, and `namespace {lib_name}` ... `end {lib_name}`. Add concise `/-- ... -/` docstrings above every public `def` and `theorem` (satisfies `docBlame` linter!). Every `def`, `abbrev`, `structure`, `class`, and `inductive` MUST use `lowerCamelCase` or `UpperCamelCase` with **NO underscores** (satisfies `defsWithUnderscore` linter; ONLY `theorem`/`lemma` use `snake_case`!).
6. Wrap EVERY planned `lemma` / `proposition` / `theorem` / `corollary` in EXPLICIT item markers with a `sorry` proof stub:
```lean
-- <<ITEM:item_id>>
theorem my_refutation_theorem ... := by
  sorry
-- <</ITEM:item_id>>
```
7. Place EXACTLY ONE main theorem/lemma inside each `-- <<ITEM:...>>` block. Ensure ZERO warnings under `-Dwarn.sorry=false -Dlinter.unusedVariables=false -DwarningAsError=true`.

Return ONLY a single fenced ```lean ... ``` code block."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Shared Multi-Round Exploration Runner ----------------


def run_iterative_exploration(
    *,
    target_id: str,
    work_dir: Path,
    client: MiniMaxClient,
    round_prompt_builder: Callable[[int, list[ExplorationRound]], list[dict[str, str]]],
    repair_prompt_builder: Callable[[int, str, str], list[dict[str, str]]],
    max_rounds: int = 4,
    max_repairs_per_round: int = 1,
    max_fast_crash_repairs: int = 2,
    timeout_sec: int = 45,
    temperature: float | None = 0.2,
    progress_prefix: str = "explore",
    initial_reasoning_effort: str = "low",
    iterative_reasoning_effort: str = "medium",
    fast_triage: bool = False,
    save_canonical_files: bool = True,
    initial_rounds: list[ExplorationRound] | None = None,
) -> ExplorationResult:
    """Run 1..`max_rounds` of LLM-generated Python exploration with error repair & iterative feedback.

    Shared by BOTH TLMC (`max_rounds=1` default) and Dual-Track Paper Verification (`max_rounds=4` default).
    Fast coding/runtime crashes (`SyntaxError`, `TypeError`, `IndexError`, etc.) get up to
    `max_fast_crash_repairs` (default 2) quick low-effort repair passes, whereas slow timeouts
    remain capped at `max_repairs_per_round` (default 1).
    """
    t0 = time.monotonic()
    work_dir.mkdir(parents=True, exist_ok=True)
    rounds: list[ExplorationRound] = list(initial_rounds or [])
    ce_signaled = False
    budget_exceeded = False
    budget_exceeded_error = ""
    explore_max_tokens = 24576 if fast_triage else 32768
    effective_iter_effort = "low" if fast_triage else iterative_reasoning_effort
    start_round = len(rounds) + 1

    for r_idx in range(start_round, max(1, max_rounds) + 1):
        rt0 = time.monotonic()
        eff = client.reasoning_effort or (
            initial_reasoning_effort if r_idx == 1 else effective_iter_effort
        )
        label = (
            f"{progress_prefix}#{target_id}"
            if max_rounds == 1
            else f"{progress_prefix}#{target_id}#r{r_idx}"
        )
        print(
            f"      [Explore {r_idx}/{max_rounds}] Generating & running Python probe for `{target_id}` ...",
            flush=True,
        )
        round_msgs = round_prompt_builder(r_idx, rounds)
        was_repair = bool(round_msgs and "1-ROUND REPAIR BUDGET" in round_msgs[-1].get("content", ""))
        try:
            resp = client.chat(
                round_msgs,
                temperature=temperature,
                max_tokens=explore_max_tokens,
                reasoning_effort=eff,
                progress_label=label,
            )
        except TokenBudgetExceededError as exc:
            if not rounds:
                raise
            budget_exceeded = True
            budget_exceeded_error = str(exc)
            print(
                f"      [Explore {r_idx}/{max_rounds}] Token budget reached after {len(rounds)} completed "
                f"round(s); stopping exploration for reserve triage.",
                flush=True,
            )
            break
        code = extract_code_block(resp["content"], lang="python")
        script_name = "explore.py" if max_rounds == 1 else f"explore_{target_id}_r{r_idx}.py"
        script_path = work_dir / script_name
        script_path.write_text(code.rstrip() + "\n", encoding="utf-8")

        exec_t0 = time.monotonic()
        ok, output = run_python_script(script_path, timeout_sec=timeout_sec)
        exec_sec = time.monotonic() - exec_t0
        if ok and is_verifier_self_test_failure(output):
            ok = False
            output = (
                output
                + "\n[Explorer] VERIFIER_SELF_TEST failed (`positive=False` or `negative=True`); "
                "script exited before running the search. Fix the verifier logic or pick a valid "
                "known positive/negative sanity baseline and re-run!"
            )
        repairs = 0
        while not ok:
            fast_crash = is_fast_python_crash(ok, output, exec_sec, timeout_sec)
            allowed_repairs = (
                max(max_repairs_per_round, max_fast_crash_repairs)
                if fast_crash
                else max_repairs_per_round
            )
            if repairs >= allowed_repairs:
                break
            repairs += 1
            kind_note = "fast Python crash" if fast_crash else "script failed/timed out"
            print(
                f"      [Explore {r_idx}/{max_rounds}] {kind_note}; running repair {repairs}/{allowed_repairs} ...",
                flush=True,
            )
            rep_label = (
                f"{progress_prefix}_fix#{target_id}"
                if max_rounds == 1
                else f"{progress_prefix}_fix#{target_id}#r{r_idx}"
            )
            try:
                rep_resp = client.chat(
                    repair_prompt_builder(r_idx, code, output),
                    temperature=temperature,
                    max_tokens=24576 if (fast_crash or fast_triage) else 32768,
                    reasoning_effort=client.reasoning_effort or "low",
                    progress_label=rep_label,
                )
            except TokenBudgetExceededError as exc:
                budget_exceeded = True
                budget_exceeded_error = str(exc)
                print(
                    f"      [Explore {r_idx}/{max_rounds}] Token budget reached during repair; "
                    f"saving partial round output for reserve triage.",
                    flush=True,
                )
                break
            repaired_code = extract_code_block(rep_resp["content"], lang="python")
            if repaired_code.strip():
                code = repaired_code
                script_path.write_text(code.rstrip() + "\n", encoding="utf-8")
                exec_t0 = time.monotonic()
                ok, output = run_python_script(script_path, timeout_sec=timeout_sec)
                exec_sec = time.monotonic() - exec_t0
                if ok and is_verifier_self_test_failure(output):
                    ok = False
                    output = (
                        output
                        + "\n[Explorer] VERIFIER_SELF_TEST failed (`positive=False` or `negative=True`); "
                        "script exited before running the search. Fix the verifier logic or pick a valid "
                        "known positive/negative sanity baseline and re-run!"
                    )
            else:
                break

        out_name = (
            "explore_output.txt" if max_rounds == 1 else f"explore_{target_id}_r{r_idx}_output.txt"
        )
        (work_dir / out_name).write_text(output + "\n", encoding="utf-8")
        signal = detect_exploration_signal(ok, output)
        rd = ExplorationRound(
            round_idx=r_idx,
            script_path=str(script_path),
            code=code,
            ok=ok,
            output=output,
            duration_sec=time.monotonic() - rt0,
            repairs_used=repairs,
            signal=signal,
            was_repair_round=was_repair,
        )
        rounds.append(rd)
        print(
            f"      [Explore {r_idx}/{max_rounds}] Finished (ok={ok}, signal={signal}, "
            f"{len(output)} chars, {rd.duration_sec:.1f}s).",
            flush=True,
        )

        if save_canonical_files and max_rounds > 1:
            (work_dir / "explore.py").write_text(code.rstrip() + "\n", encoding="utf-8")
            (work_dir / "explore_output.txt").write_text(output + "\n", encoding="utf-8")

        if signal == "counterexample_found":
            ce_signaled = True
            print(
                f"      [Explore {r_idx}/{max_rounds}] COUNTEREXAMPLE_FOUND signal detected! Stopping search early.",
                flush=True,
            )
            break
        if signal == "likely_true" and r_idx >= 2:
            print(
                f"      [Explore {r_idx}/{max_rounds}] LIKELY_TRUE signal after {r_idx} rounds; stopping search.",
                flush=True,
            )
            break
        if budget_exceeded:
            break

    final_code = rounds[-1].code if rounds else ""
    final_output = rounds[-1].output if rounds else ""
    combined_output = "\n\n".join(
        f"=== Round {r.round_idx} (ok={r.ok}, signal={r.signal}) ===\n{r.output}"
        for r in rounds
    )
    return ExplorationResult(
        target_id=target_id,
        rounds=rounds,
        final_code=final_code,
        final_output=final_output,
        combined_output=combined_output,
        counterexample_signaled=ce_signaled,
        total_duration_sec=time.monotonic() - t0,
        budget_exceeded=budget_exceeded,
        budget_exceeded_error=budget_exceeded_error,
    )


# ---------------- High-Level Paper Premise Scanner & Target Triager ----------------


def scan_paper_unproved_premises(
    paper: IngestedPaper,
    client: MiniMaxClient,
    *,
    temperature: float | None = 0.1,
    conjectures_only: bool = False,
) -> dict[str, Any]:
    """Scan an ingested paper for unproved premises, open conjectures, and conditional hypotheses.

    Automatically retries once with concise low-effort reasoning if the first scan truncates
    at `finish_reason == "length"` or fails JSON extraction.
    """
    msgs = build_premise_scan_messages(paper, conjectures_only=conjectures_only)
    last_exc: Exception | None = None
    last_content = ""
    attempts = [
        (24576, client.reasoning_effort or "low", "dual#scan"),
        (32768, "low", "dual#scan_retry"),
    ]
    for max_tok, eff, label in attempts:
        resp = client.chat(
            msgs,
            temperature=temperature,
            max_tokens=max_tok,
            reasoning_effort=eff,
            progress_label=label,
        )
        last_content = str(resp.get("content") or "")
        try:
            parsed = extract_json_block(last_content)
            if not isinstance(parsed, dict):
                raise ValueError("Premise scanner did not return a JSON object")
            targets = parsed.get("targets")
            if not isinstance(targets, list):
                targets = []
            cleaned_targets = [t for t in targets if isinstance(t, dict)]
            if conjectures_only:
                cleaned_targets = [t for t in cleaned_targets if is_explicit_conjecture_target(t)]
            if len(cleaned_targets) > 8:
                cleaned_targets = rank_premise_targets(cleaned_targets, conjectures_only=conjectures_only)[:8]
            parsed["targets"] = cleaned_targets
            parsed["has_unproved_premises"] = bool(parsed.get("has_unproved_premises")) and bool(parsed["targets"])
            return parsed
        except Exception as exc:
            last_exc = exc
            if label == "dual#scan":
                print(
                    f"      [dual#scan] JSON parse/truncation failure ({exc}); retrying with concise budget ...",
                    flush=True,
                )
    return {
        "has_unproved_premises": False,
        "scan_summary": f"Premise scan JSON parse failed: {last_exc}",
        "targets": [],
        "raw_preview": last_content[:1000],
    }


def triage_paper_target(
    *,
    target: dict[str, Any],
    work_dir: Path,
    client: MiniMaxClient,
    max_rounds: int = 4,
    max_repairs_per_round: int = 1,
    max_fast_crash_repairs: int = 2,
    timeout_sec: int = 45,
    temperature: float | None = 0.2,
    fast_triage: bool = False,
    source_excerpt: str = "",
) -> dict[str, Any]:
    """Run multi-round Python exploration + evidence-backed Proven/Disproved triage on one target claim."""
    tid = re.sub(r"[^A-Za-z0-9_]+", "_", str(target.get("id") or "target")).strip("_") or "target"
    title = str(target.get("title") or tid)
    statement = str(target.get("statement") or "")
    definitions = str(target.get("definitions") or "")
    downstream = str(target.get("downstream_statement") or "")
    examples = str(target.get("paper_examples") or "")

    exploration = run_iterative_exploration(
        target_id=tid,
        work_dir=work_dir,
        client=client,
        round_prompt_builder=lambda r_idx, prior: build_paper_explore_round_messages(
            target_title=title,
            target_statement=statement,
            definitions=definitions,
            downstream_statement=downstream,
            paper_examples=examples,
            round_idx=r_idx,
            max_rounds=max_rounds,
            prior_rounds=prior,
            timeout_sec=timeout_sec,
            fast_triage=fast_triage,
        ),
        repair_prompt_builder=lambda _r_idx, code, err: build_paper_explore_repair_messages(
            target_title=title,
            target_statement=statement,
            last_script=code,
            error_output=err,
            timeout_sec=timeout_sec,
        ),
        max_rounds=max_rounds,
        max_repairs_per_round=max_repairs_per_round,
        max_fast_crash_repairs=max_fast_crash_repairs,
        timeout_sec=timeout_sec,
        temperature=temperature,
        progress_prefix="dual_exp",
        fast_triage=fast_triage,
    )

    is_reserve_triage = bool(exploration.budget_exceeded)
    triage_label = f"dual_triage_reserve#{tid}" if is_reserve_triage else f"dual_triage#{tid}"
    triage_effort = (
        client.reasoning_effort or "low"
        if (is_reserve_triage or fast_triage)
        else (client.reasoning_effort or "medium")
    )
    triage_max_tokens = 24576 if (is_reserve_triage or fast_triage) else 32768
    if is_reserve_triage:
        print(
            f"      [Triage/Reserve] Budget limit reached; running lightweight reserve triage on "
            f"{len(exploration.rounds)} completed round(s) for `{tid}` ({title}) ...",
            flush=True,
        )
    else:
        print(f"      [Triage] Auditing exploration outputs for `{tid}` ({title}) ...", flush=True)
    triage_msgs = build_paper_triage_messages(
        target_id=tid,
        target_title=title,
        target_statement=statement,
        definitions=definitions,
        downstream_statement=downstream,
        exploration=exploration,
        source_excerpt=source_excerpt,
    )
    try:
        tri_resp = client.chat(
            triage_msgs,
            temperature=0.1,
            max_tokens=triage_max_tokens,
            reasoning_effort=triage_effort,
            progress_label=triage_label,
            bypass_budget=is_reserve_triage,
        )
    except TokenBudgetExceededError as exc:
        if not exploration.rounds:
            raise
        is_reserve_triage = True
        exploration.budget_exceeded = True
        exploration.budget_exceeded_error = str(exc)
        print(
            f"      [Triage/Reserve] Budget limit reached before triage; running 1 lightweight "
            f"reserve triage call on {len(exploration.rounds)} completed round(s) for `{tid}` ...",
            flush=True,
        )
        tri_resp = client.chat(
            triage_msgs,
            temperature=0.1,
            max_tokens=24576,
            reasoning_effort=client.reasoning_effort or "low",
            progress_label=f"dual_triage_reserve#{tid}",
            bypass_budget=True,
        )
    try:
        triage = extract_json_block(tri_resp["content"])
        if not isinstance(triage, dict):
            raise ValueError("Triage response was not a JSON object")
    except Exception as exc:
        triage = {
            "target_id": tid,
            "verdict": "Inconclusive",
            "confidence": "low",
            "witness_verified_in_output": False,
            "downstream_refuted": False,
            "short_title": title,
            "triage_rationale": f"Triage JSON parse error: {exc}",
            "witness_summary": "",
            "items": [],
        }

    # If an explore round prematurely triggered `COUNTEREXAMPLE_FOUND` with a verifier bug and
    # Triage rejected it (`Inconclusive`) while explore rounds still remain, feed Triage's exact
    # critique back and resume the remaining rounds (up to 1 continuation pass).
    if (
        exploration.counterexample_signaled
        and len(exploration.rounds) < max_rounds
        and not exploration.budget_exceeded
        and not fast_triage
        and str(triage.get("verdict") or "").strip().lower() not in {"disproved", "downstream_disproved", "proven", "confirmed"}
    ):
        critique = str(
            triage.get("triage_rationale")
            or triage.get("evidence_summary")
            or "Triage rejected the claimed counterexample as invalid."
        ).strip()
        print(
            f"      [Triage->Explore] Claimed counterexample rejected by Triage; resuming remaining "
            f"exploration rounds ({len(exploration.rounds) + 1}..{max_rounds}) with critique ...",
            flush=True,
        )
        prior_with_critique = list(exploration.rounds)
        if prior_with_critique:
            prior_with_critique[-1] = dataclasses.replace(
                prior_with_critique[-1],
                ok=False,
                signal="failed",
                output=(
                    prior_with_critique[-1].output
                    + f"\n[Triage Rejection Critique]: {critique[:1200]}\n"
                    "Fix this verifier bug completely before reporting STATUS: COUNTEREXAMPLE_FOUND!"
                ),
            )
        exploration = run_iterative_exploration(
            target_id=tid,
            work_dir=work_dir,
            client=client,
            round_prompt_builder=lambda r_idx, prior: build_paper_explore_round_messages(
                target_title=title,
                target_statement=statement,
                definitions=definitions,
                downstream_statement=downstream,
                paper_examples=examples,
                round_idx=r_idx,
                max_rounds=max_rounds,
                prior_rounds=prior,
                timeout_sec=timeout_sec,
                fast_triage=fast_triage,
            ),
            repair_prompt_builder=lambda _r_idx, code, err: build_paper_explore_repair_messages(
                target_title=title,
                target_statement=statement,
                last_script=code,
                error_output=err,
                timeout_sec=timeout_sec,
            ),
            max_rounds=max_rounds,
            max_repairs_per_round=max_repairs_per_round,
            max_fast_crash_repairs=max_fast_crash_repairs,
            timeout_sec=timeout_sec,
            temperature=temperature,
            progress_prefix="dual_exp",
            fast_triage=fast_triage,
            initial_rounds=prior_with_critique,
        )
        triage_msgs = build_paper_triage_messages(
            target_id=tid,
            target_title=title,
            target_statement=statement,
            definitions=definitions,
            downstream_statement=downstream,
            exploration=exploration,
            source_excerpt=source_excerpt,
        )
        tri_resp = client.chat(
            triage_msgs,
            temperature=0.1,
            max_tokens=32768,
            reasoning_effort=triage_effort,
            progress_label=f"dual_triage_retry#{tid}",
            bypass_budget=bool(exploration.budget_exceeded),
        )
        try:
            triage = extract_json_block(tri_resp["content"])
            if not isinstance(triage, dict):
                raise ValueError("Follow-up triage response was not a JSON object")
        except Exception as exc:
            triage = {
                "target_id": tid,
                "verdict": "Inconclusive",
                "confidence": "low",
                "witness_verified_in_output": False,
                "downstream_refuted": False,
                "short_title": title,
                "triage_rationale": f"Follow-up triage JSON parse error: {exc}",
                "witness_summary": "",
                "items": [],
            }

    # Anti-hallucination & Polarity Lock guardrails:
    # Never accept Disproved without executed Python evidence AND matching paper polarity!
    raw_verdict = str(triage.get("verdict") or "Inconclusive").strip()
    is_neg_remark = is_negative_remark_target(target)
    refutes_pol = triage.get("refutes_paper_polarity", True)
    has_executed_evidence = any(r.output.strip() for r in exploration.rounds)
    verified_flag = bool(triage.get("witness_verified_in_output", False))
    downstream_ref = bool(triage.get("downstream_refuted", False))
    ref_stmt_text = str(triage.get("refutation_target_statement") or "").strip()
    witness_text = str(triage.get("witness_summary") or "").strip()

    if raw_verdict.lower() == "confirmed_negative_remark":
        triage["verdict"] = "Confirmed_Negative_Remark"
    elif raw_verdict.lower() == "downstream_disproved" or (
        raw_verdict.lower().startswith(("conf", "prov"))
        and downstream_ref
        and bool(ref_stmt_text)
        and has_executed_evidence
    ):
        # Downstream corollary/theorem refuted while premise itself holds
        has_downstream_witness = verified_flag or bool(witness_text) or bool(ref_stmt_text)
        if is_neg_remark:
            triage["verdict"] = "Confirmed_Negative_Remark"
        elif not has_executed_evidence or not has_downstream_witness:
            triage["verdict"] = "Inconclusive"
            triage["triage_rationale"] = (
                str(triage.get("triage_rationale") or "")
                + " [Guardrail: downgraded Downstream_Disproved because witness was not verified in executed Python output.]"
            ).strip()
        else:
            triage["verdict"] = "Downstream_Disproved"
            triage["downstream_refuted"] = True
    elif raw_verdict.lower().startswith("dis"):
        if is_neg_remark or (refutes_pol is False):
            triage["verdict"] = "Confirmed_Negative_Remark" if (has_executed_evidence and verified_flag) else "Inconclusive"
            triage["triage_rationale"] = (
                str(triage.get("triage_rationale") or "")
                + " [Polarity Guardrail: blocked false flip to Disproved because the target is a negative remark or the witness does not refute the paper's asserted polarity.]"
            ).strip()
        elif not has_executed_evidence or not verified_flag:
            triage["verdict"] = "Inconclusive"
            triage["triage_rationale"] = (
                str(triage.get("triage_rationale") or "")
                + " [Guardrail: downgraded from Disproved because witness was not verified in executed Python output.]"
            ).strip()
        else:
            triage["verdict"] = "Disproved"
    elif raw_verdict.lower().startswith("conf") or raw_verdict.lower().startswith("prov"):
        triage["verdict"] = "Confirmed"
    else:
        triage["verdict"] = "Inconclusive"

    triage["target"] = target
    triage["exploration"] = exploration.to_dict()
    triage["final_explore_code"] = exploration.final_code
    triage["final_explore_output"] = exploration.final_output
    if is_reserve_triage or exploration.budget_exceeded:
        triage["budget_truncated"] = True
        triage["budget_exceeded_error"] = exploration.budget_exceeded_error
    return triage


def build_refutation_paper_and_plan(
    paper: IngestedPaper,
    triage: dict[str, Any],
    *,
    trigger: str,
) -> tuple[IngestedPaper, dict[str, Any]]:
    """Convert a Disproved triage result into an adapted `IngestedPaper` + `precomputed_plan`
    ready for `run_staged_prover(..., skeleton_builder=build_refutation_skeleton_messages)`."""
    target = triage.get("target") or {}
    short_title = str(triage.get("short_title") or target.get("title") or "Refuted Claim")
    definitions = str(target.get("definitions") or "")
    statement = str(target.get("statement") or "")
    downstream = str(target.get("downstream_statement") or "")
    witness = str(triage.get("witness_summary") or "")
    rationale = str(triage.get("triage_rationale") or "")
    ref_stmt = str(triage.get("refutation_target_statement") or f"¬ ({statement})")
    strategy = str(triage.get("formalization_strategy") or "")
    exp_out = str(triage.get("final_explore_output") or "")
    exp_code = str(triage.get("final_explore_code") or "")

    is_downstream_only = str(triage.get("verdict") or "") == "Downstream_Disproved"
    header_kind = (
        "Downstream Corollary/Theorem Refutation (`¬ DownstreamConclusion`)"
        if is_downstream_only
        else "Dual-Track Formal Refutation (`¬ Claim`)"
    )
    refutation_text = (
        f"# {header_kind} for {paper.title}\n"
        f"Trigger: {trigger}\n"
        f"Source Reference: {target.get('source_ref', '')}\n\n"
        f"## {'Confirmed Premise' if is_downstream_only else 'Refuted Claim'}\n{statement}\n\n"
        f"## Exact Definitions from Paper\n{definitions}\n\n"
        + (f"## Downstream Conditional Statement\n{downstream}\n\n" if downstream else "")
        + f"## Verified Counterexample Witness\n{witness}\n\n"
        + f"## Refutation Goal (`¬ Claim`)\n{ref_stmt}\n\n"
        + f"## Triage Rationale\n{rationale}\n\n"
        + f"## Lean 4 Proof Strategy\n{strategy}\n\n"
        + f"## Executed Python Verification Output\n```\n{exp_out[:5000]}\n```\n\n"
        + f"## Python Witness Script (Reference)\n```python\n{exp_code[:4000]}\n```\n"
    )

    adapted_paper = IngestedPaper(
        paper_id=paper.paper_id,
        title=f"{paper.title} [Refutation: {short_title}]",
        authors=list(paper.authors),
        source_type=paper.source_type,
        source_ref=paper.source_ref,
        arxiv_id=paper.arxiv_id,
        arxiv_version=paper.arxiv_version,
        source_dir=paper.source_dir,
        source_files=list(paper.source_files),
        raw_text=refutation_text,
        outline_items=list(paper.outline_items),
        outline_markdown=paper.outline_markdown,
    )

    items = triage.get("items") or []
    if not items:
        items = [
            {
                "id": "refute_main",
                "kind": "theorem",
                "lean_name": "refute_claim",
                "informal_statement": ref_stmt,
                "depends_on": [],
            }
        ]

    plan = {
        "paper_title": adapted_paper.title,
        "paper_summary": (
            f"Dual-track formal refutation ({trigger}): disproved `{target.get('source_ref') or short_title}`. "
            f"{rationale}"
        ),
        "verdict": "Disproved",
        "dual_track_trigger": trigger,
        "downstream_refuted": bool(triage.get("downstream_refuted")),
        "witness_summary": witness,
        "mathlib_queries": list(triage.get("mathlib_queries") or []),
        "items": items,
        "formalization_strategy": strategy,
    }
    return adapted_paper, plan
