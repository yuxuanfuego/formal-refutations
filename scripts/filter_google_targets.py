#!/usr/bin/env python3
"""Deterministic static filter for Google DeepMind `formal-papers-2026` & `PaperLib`.

Scans local clones of `formal-papers-2026` (~4,844 papers) and `PaperLib` using pure
static code/text rules (0 LLM calls) to produce three high-value prioritized task queues:

  Pool A — Papers with unproved Conditional Hypotheses (excluding famous open problems):
    1. README rule (`tier="readme_conditional"`, Core ~50-60 papers):
       Matches `## Conditional Hypotheses` whose body is non-empty and not `None`/unconditional.
    2. Lean code rule (`tier="lean_conditional"`):
       Matches top-level `def` / `abbrev` / `structure` / `class`
       `*Hypothesis|*Conjecture|*Question|*Assumption|*Postulate : Prop` (paper-local or
       imported from `PaperLib`) that is genuinely assumed in parameter/antecedent position of
       a downstream `theorem` / `lemma` (via depth-0 `:` / `→` parsing — excluding `_def`/`_iff`
       unfoldings, disproofs `¬ H` / `H → False`, unconditional proofs, and local optimization
       modeling `*Assumptions` structs when no README conditional section exists).
    3. Famous open problem exclusion regex blacklist (RH, GRH, Schanuel, ABC, P!=NP, ETH, OVH,
       ContinuumHypothesis, Crouzeix, Jacobian, OMv, k-Clique, Aaronson-Ambainis, ...).
    4. Computable/discrete testability priority score (`ℕ`, `Fin`, `SimpleGraph`, `Matrix`,
       `ZMod`, `Finset`, `Polynomial`, etc.) so the best `explore.py` targets sit at the top.

  Pool B — Papers transitively importing unproved `PaperLib` `megatheorem` axioms:
    1. Extracts all non-comment top-level `^megatheorem <name>` declarations in
       `PaperLib/**/*.lean` and tags `sharp=True/False` via `sharpness|counterexample|not_forall|witness`.
    2. Builds the `PaperLib` module import graph and computes the exact transitive closure of
       `import PaperLib.xxx` across all papers in `formal-papers-2026`.
    3. Ranks non-GRH `sharp=False` high-risk papers first, and surfaces compact short/medium
       papers (sorted by LOC / file count) ideal for premise auditing or zero-axiom re-proving.

  Pool C — Standalone unproved & unrefuted open conjectures/questions outside Pool A:
    1. Matches top-level `def`/`abbrev` `*Conjecture|*Question|*OpenProblem : Prop` declarations
       (excluding erratum/counterexample helper defs, famous open problems, and Pool A papers).
    2. Excludes any conjecture already proved or disproved in the paper's Lean theorems or README.
    3. Prioritizes 2026-original universal discrete/combinatorial open conjectures in compact papers.

Emits a structured JSON queue directly consumable by `pipeline/verify_paper.py`.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import time
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent

# ---------------- Regex Rules ----------------

_COND_HYP_HEADING_RE = re.compile(
    r"(?im)^#{2,3}\s+Conditional\s+Hypotheses\s*$"
)
_NEXT_H2_RE = re.compile(r"(?m)^##\s+")
_TRIVIAL_NONE_RE = re.compile(
    r"^(?:none|n/?a|no\s+conditional\s+hypotheses(?:\s+are\s+used)?|unconditional)[\.\!\s]*$",
    re.IGNORECASE,
)

# Top-level Prop hypothesis/conjecture/question/assumption declaration in Lean 4
_HYP_DECL_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe)\s+)*"
    r"(def|abbrev|structure|class)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*(?:Hypothesis|Conjecture|Question|Assumption|Postulate)[A-Za-z0-9_'.]*)\b"
)
# Pool C standalone open conjecture/question/problem declaration (`def`/`abbrev` `: Prop` only)
_POOL_C_DECL_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe)\s+)*"
    r"(def|abbrev)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*(?:Conjecture|Question|OpenProblem|Problem)[A-Za-z0-9_'.]*)\b"
)
_POOL_C_EXCLUDE_NAME_RE = re.compile(
    r"(?:^(?:Has|Is|Solves|Satisfies|DcOpf|LinearProgram|Optimization|BVP|IVP|SafetyVerification|Control|Tracking|Scheduling|Routing|Search|Decision|Sub|Dual|Primal|Relaxed|Auxiliary)[A-Z]"
    r"|Literal|Erratum|Counterexample|Disprov|Refut|Toy|Dummy|Aux|Spec|Data|Params|Config"
    r"|ProblemSpace|ProblemClass|ProblemSize|ProblemSet|ProblemData|ProblemDef|Instance|Solver|Algorithm|Oracle|Feasib|NPComplete|NPHard)",
    re.IGNORECASE,
)
_README_OPEN_PROB_A_RE = re.compile(
    r"(?:open\s+problems?|open\s+questions?|further\s+questions?|conjectures?\s+[0-9A-Za-z.]+|questions?\s+[0-9]+|problems?\s+[0-9]+\.[0-9]+)"
    r".{0,110}"
    r"(?:not\s+formalized|outside.{0,25}scope|left\s+open|remains?\s+open|unproved|unproven|future\s+(?:work|investigation)|posed\s+for\s+future|not\s+formalized\s+as\s+a\s+(?:proved\s+)?theorem)",
    re.IGNORECASE,
)
_README_OPEN_PROB_B_RE = re.compile(
    r"(?:not\s+formalized|outside.{0,25}scope|left\s+open|remains?\s+open|unproved|unproven)"
    r".{0,110}"
    r"(?:open\s+problems?|open\s+questions?|further\s+questions?|conjectures?\s+[0-9A-Za-z.]+|questions?\s+[0-9]+|problems?\s+[0-9]+\.[0-9]+)",
    re.IGNORECASE,
)
_THEOREM_HEADER_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b([\s\S]{0,1800}?)(?::=|\bwhere\b)"
)
_VARIABLE_LINE_RE = re.compile(r"(?m)^variable\s+([^\n]+)$")

# `PaperLib` megatheorem declarations & imports
_MEGATHEOREM_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
    r"megatheorem\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)
_IMPORT_PAPERLIB_RE = re.compile(
    r"(?m)^(?:(?:public|private|meta)\s+)*import\s+(PaperLib(?:\.[A-Za-z0-9_']+)+)\b"
)
_SHARP_SIGNAL_RE = re.compile(
    r"\b(?:sharpness|counterexample|not_forall|witness|tightness|nonvacu\w*)\b",
    re.IGNORECASE,
)

# Famous open problems / ZFC-independence / complexity-barrier blacklist (filtered out of Pool A)
FAMOUS_OPEN_PROBLEM_RE = re.compile(
    r"(?:"
    r"RiemannHypothesis|GeneralizedRiemann|ExtendedRiemann|GrandRiemann|\bGRH\b|\bERH\b"
    r"|Schanuel(?:Conjecture)?|\bABC\s*Conjecture|AbcConjecture"
    r"|Goldbach|TwinPrime|NavierStokes|YangMills|HodgeConjecture"
    r"|BirchSwinnertonDyer|\bBSD\s+Conjecture"
    r"|P\s*(?:≠|!=|\\ne)\s*NP|\bPNeNP\b|\bPvsNP\b"
    r"|\bSETH\b|\bETH\b|ExponentialTimeHypothesis"
    r"|\bOVH\b|OrthogonalVectorsHypothesis|StrongExponentialTime"
    r"|KCliqueConjecture|OMvConjecture|NonUniformHypercliqueConjecture"
    r"|UniqueGames|\bUGC\b|AaronsonAmbainis"
    r"|ContinuumHypothesis|\bGCH\b|MartinAxiom|DiamondPrinciple"
    r"|GrothendieckUniverse|InaccessibleCardinal|LargeCardinal|MeasurableCardinal"
    r"|Crouzeix(?:Conjecture)?|JacobianConjecture|BetkeHenkWills|BrennanConjecture"
    r"|ElliottHalberstam|HardyLittlewood|ArtinPrimitiveRoot|KummerVandiver"
    r"|LehmerTotient|ErdosStraus|Bunyakovsky|Schinzel|FermatCatalan|BealConjecture"
    r"|VojtaConjecture|Langlands|TateConjecture|StandardConjectures"
    r"|Kervaire|AndrewsCurtis|BaumConnes|NovikovConjecture|BorelConjecture"
    r"|KakeyaConjecture|BochnerRiesz|RestrictionConjecture|SendovConjecture"
    r"|HadamardConjecture|RotaBasis|LonelyRunner|LogRankConjecture"
    r"|FourExponentials|SixExponentials|MahlerConjecture|SarnakConjecture"
    r"|ChowlaConjecture|LittlewoodConjecture|Oppenheim|Zaremba"
    r"|TutteFiveFlow|TutteCubicFiveFlow|LenstraPomeranceWagstaff"
    r"|3SUM|AllPairsShortestPath|\bAPSP\b|PlantedClique"
    r"|ClassicalCollatz|CollatzConjecture"
    r"|HadwigerConjecture|ReconstructionConjecture|FranklUnionClosed|UnionClosedSetsConjecture"
    r"|SierpinskiConjecture|AntimagicConjecture|SloanePersistenceConjecture"
    r"|GrahamConjecture|KalaiConjecture"
    r")",
    re.IGNORECASE,
)

# Computable/discrete testability scoring signals
_HIGH_DISCRETE_SIGNALS: list[tuple[str, re.Pattern[str]]] = [
    ("SimpleGraph", re.compile(r"\bSimpleGraph\b")),
    ("Digraph", re.compile(r"\b(?:Digraph|Quiver|Tournament)\b")),
    ("Finset", re.compile(r"\bFinset\b")),
    ("Fintype", re.compile(r"\bFintype\b")),
    ("Fin", re.compile(r"\bFin\s+[A-Za-z0-9_(]")),
    ("ZMod", re.compile(r"\bZMod\b")),
    ("Polynomial", re.compile(r"\b(?:Mv)?Polynomial\b")),
    ("Matrix", re.compile(r"\bMatrix\b")),
    ("Perm", re.compile(r"\bEquiv\.Perm\b|\bPerm\b")),
    ("Nat.Prime", re.compile(r"\bNat\.Prime\b|\bPrime\b")),
    ("FiniteField", re.compile(r"\b(?:FiniteField|GaloisField|CharP)\b")),
    ("List/BitVec", re.compile(r"\b(?:BitVec|List)\b")),
    (
        "Graph/Combinatorics",
        re.compile(
            r"\b(?:graph|hypergraph|tournament|matroid|poset|coloring|domination|fort|clique|cycle|tree|latin\s+square|boolean\s+function)\b",
            re.IGNORECASE,
        ),
    ),
]

_MED_NUMERIC_SIGNALS: list[tuple[str, re.Pattern[str]]] = [
    ("Nat", re.compile(r"ℕ|\bNat\b")),
    ("Int", re.compile(r"ℤ|\bInt\b")),
    ("Rat", re.compile(r"ℚ|\bRat\b")),
    ("Real", re.compile(r"ℝ|\bReal\b")),
    ("Complex", re.compile(r"ℂ|\bComplex\b")),
    ("card/ncard", re.compile(r"\b(?:card|ncard|degree|det|trace|roots)\b")),
    (
        "inequality/extremal",
        re.compile(r"\b(?:sInf|sSup|min|max|convex|eigenvalue|spectral|Hurwitz|Lyapunov)\b", re.IGNORECASE),
    ),
]

_UNTESTABLE_PENALTY_SIGNALS: list[tuple[str, re.Pattern[str]]] = [
    ("Measure/PDE/Manifold", re.compile(r"\b(?:MeasureTheory|Measure\s|Haar|Sobolev|Manifold|Banach|Hilbert|Schwartz)\b")),
    ("Category/Scheme/Sheaf", re.compile(r"\b(?:CategoryTheory|Sheaf|Scheme|TopCat|Cohomology|DerivedCategory|Spectrum)\b")),
    ("Asymptotic/BigO/Oracle", re.compile(r"\b(?:CostIsBigO|IsBigO|Filter\.atTop|Eventually|Asymptotics|PolyTime|Turing|subroutine|amortized)\b", re.IGNORECASE)),
    ("ExternalLiteratureCitation", re.compile(r"\b(?:cited\s+to|external\s+(?:theorem|bound|result|subroutine|lemma)|omitted\s+from|black-?box)\b", re.IGNORECASE)),
]

# Detect older literature conjectures (pre-2026 citations, prior arXiv preprints, or established named conjectures)
# so 2026 paper-original speculative conjectures (never community-tested, like 2601.19775) get priority bonus.
_TEX_FILENAME_RE = re.compile(r"[A-Za-z0-9._-]+\.tex\b", re.IGNORECASE)
_OLDER_LITERATURE_CONJ_RE = re.compile(
    r"(?:"
    r"\b(?:19\d\d|200\d|201\d|202[0-5])\b"
    r"|arXiv:(?:1\d|2[0-5])\d{2}\.\d{4,5}"
    r"|\b(?:cited\s+(?:from|to|in)|attributed\s+to|classical\s+conjecture)\b"
    r"|HappyEdges|SwitchingMainEigenvalues|SignatureMainEigenvalues"
    r"|HuangJiangOblomkov|AlmkvistGuillera|GuilleraFibLucas|Zudilin"
    r"|IwaniecSbordone|IwaniecMartin|KrivelevichSamotij|CambieWanless"
    r"|Daskalakis|BarringtonConjecture|ComplexSpencer|FflvDemazure"
    r"|BjorckSaffari|SmallQuasiKernel|PrimeFourSpaceDirectionLine"
    r"|DiagonalPowerSumPerm|JaikinZapirain|KuronyaPintye|SchattenToeplitz"
    r"|MihailVazirani|AlbertsonBerman|ForeggerSinkhorn|Dobbertin"
    r"|Erdos|KacConjecture|TotalColoringConjecture|Grotzsch|WalshConjecture"
    r")",
    re.IGNORECASE,
)


def classify_conjecture_novelty(
    *,
    hypotheses: list[dict[str, Any]],
    cond_section: str,
    plib_hyp_paper_counts: dict[str, int],
) -> tuple[str, float]:
    """Classify a Pool A paper's conjecture novelty:
      - `original_2026` (+5.0): paper-local or single-paper PaperLib conjecture with no pre-2026 citation/classic match
      - `older_literature` (-3.0): cites pre-2026 year/arXiv, named older literature conjecture, or multi-paper shared PaperLib conjecture
      - `unknown` (0.0): mixed/unclear
    """
    raw_text = cond_section + "\n" + "\n".join(
        f"{h.get('name', '')} {h.get('snippet', '')}" for h in hypotheses
    )
    cleaned_text = _TEX_FILENAME_RE.sub("", raw_text)
    has_older_signal = bool(_OLDER_LITERATURE_CONJ_RE.search(cleaned_text))

    if hypotheses:
        has_local_or_unique = any(
            h.get("origin") == "paper"
            or plib_hyp_paper_counts.get(str(h.get("name", "")).split(".")[-1], 0) <= 1
            for h in hypotheses
        )
        all_multi_paper_plib = all(
            h.get("origin") == "PaperLib"
            and plib_hyp_paper_counts.get(str(h.get("name", "")).split(".")[-1], 0) >= 2
            for h in hypotheses
        )
    else:
        has_local_or_unique = True
        all_multi_paper_plib = False

    if has_older_signal or all_multi_paper_plib:
        return "older_literature", -3.0
    if has_local_or_unique:
        return "original_2026", 5.0
    return "unknown", 0.0

_FAST_HYP_HINT_RE = re.compile(
    r"(?:Hypothesis|Conjecture|Question|Assumption|Postulate|OpenProblem|Problem)"
)
_REFUTE_THM_NAME_RE = re.compile(
    r"(?:counterexample|disprov|refut|not_|_not\b|false_|_false\b|erratum|fails|violation)",
    re.IGNORECASE,
)
_PARTIAL_PROOF_NAME_RE = re.compile(
    r"(?:partial|special|case|small|tree|planar|bipartite|regular|bounded|when|under|of_|for_|prime|even|odd|zero|one|two|three|four|low|rank|dim)",
    re.IGNORECASE,
)
_README_REFUTE_NEAR_RE = re.compile(
    r"\b(?:disprov\w*|refut\w*|counterexample\w*|is\s+false|turns\s+out\s+to\s+be\s+false)\b",
    re.IGNORECASE,
)
_README_NO_REFUTE_GUARD_RE = re.compile(
    r"\b(?:no\s+counterexample|without\s+counterexample|not\s+(?:known\s+to\s+be\s+)?(?:disprov|refut)|would\s+(?:disprov|refut))",
    re.IGNORECASE,
)
_ASYMPTOTIC_ESCAPE_RE = re.compile(
    r"(?:Filter\.atTop|\batTop\b|\bEventually\b|\bIsBigO\b|\bIsLittleO\b|\bTendsto\b"
    r"|∃\s*(?:C|c|N|n₀|N₀|n0|M|k₀)\b|sufficiently\s+large|\basymptotic\w*\b)",
    re.IGNORECASE,
)


def is_exact_non_asymptotic_conjecture(name: str, snippet: str) -> bool:
    """Return True iff a conjecture has an explicit universal quantifier without asymptotic escape hatches."""
    has_univ = bool(re.search(r"(?:∀|\bforall\b)", snippet))
    if not has_univ:
        return False
    return not bool(_ASYMPTOTIC_ESCAPE_RE.search(f"{name}\n{snippet}"))
_BLOCK_COMMENT_RE = re.compile(r"/-[\s\S]*?-/")
_LINE_COMMENT_RE = re.compile(r"--[^\n]*")
_DEFINITIONAL_THM_SUFFIX_RE = re.compile(
    r"(?:_def|_iff|_iff_forall|_iff_forall_fintype|_eq|_spec|_aux)$"
)


# ---------------- Lean Comment Stripping & Depth-0 Parsing ----------------


def strip_lean_comments(code: str) -> str:
    """Fast Lean 4 comment stripper handling nested `/- ... -/` and `-- ...`."""
    if "/-" not in code and "--" not in code:
        return code
    if "/-" in code:
        # Use exact depth counter whenever nested `/-` may occur; fast regex otherwise.
        # Note: even if counts match, `/- /- -/ -/` is nested, so check if `/-` appears inside a match.
        first_open = code.find("/-")
        first_close = code.find("-/", first_open + 2) if first_open != -1 else -1
        has_nested = (
            first_open != -1
            and first_close != -1
            and code.find("/-", first_open + 2, first_close) != -1
        )
        if not has_nested and code.count("/-") == code.count("-/"):
            cleaned = _BLOCK_COMMENT_RE.sub(lambda m: "\n" * m.group(0).count("\n"), code)
        else:
            out: list[str] = []
            i = 0
            n = len(code)
            depth = 0
            while i < n:
                ch = code[i]
                nxt = code[i + 1] if i + 1 < n else ""
                if depth > 0:
                    if ch == "/" and nxt == "-":
                        depth += 1
                        i += 2
                    elif ch == "-" and nxt == "/":
                        depth -= 1
                        i += 2
                    elif ch == "\n":
                        out.append("\n")
                        i += 1
                    else:
                        i += 1
                elif ch == "/" and nxt == "-":
                    depth = 1
                    i += 2
                else:
                    out.append(ch)
                    i += 1
            cleaned = "".join(out)
    else:
        cleaned = code
    if "--" in cleaned:
        cleaned = _LINE_COMMENT_RE.sub("", cleaned)
    return cleaned


def split_theorem_binders_and_type(hdr: str) -> tuple[str, str]:
    """Split a Lean theorem header (after `theorem <name>`) at the first depth-0 `:`."""
    depth_p = depth_b = depth_c = depth_s = 0
    i = 0
    n = len(hdr)
    while i < n:
        ch = hdr[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p = max(0, depth_p - 1)
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b = max(0, depth_b - 1)
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c = max(0, depth_c - 1)
        elif ch == "⦃":
            depth_s += 1
        elif ch == "⦄":
            depth_s = max(0, depth_s - 1)
        elif ch == ":" and depth_p == depth_b == depth_c == depth_s == 0:
            if i + 1 < n and hdr[i + 1] == "=":
                break
            return hdr[:i], hdr[i + 1 :]
        i += 1
    return hdr, ""


def _split_top_level(expr: str, sep: str) -> list[str]:
    """Split a Lean type expression by `sep` at delimiter depth 0."""
    parts: list[str] = []
    depth_p = depth_b = depth_c = depth_s = 0
    start = 0
    i = 0
    n = len(expr)
    k = len(sep)
    while i < n:
        ch = expr[i]
        if ch == "(":
            depth_p += 1
        elif ch == ")":
            depth_p = max(0, depth_p - 1)
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b = max(0, depth_b - 1)
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c = max(0, depth_c - 1)
        elif ch == "⦃":
            depth_s += 1
        elif ch == "⦄":
            depth_s = max(0, depth_s - 1)
        elif (
            depth_p == depth_b == depth_c == depth_s == 0
            and expr[i : i + k] == sep
        ):
            parts.append(expr[start:i])
            i += k
            start = i
            continue
        i += 1
    parts.append(expr[start:])
    return parts


def _is_definitional_prop_eq(short_name: str, typ: str) -> bool:
    """Return True iff `typ` is a top-level definitional Prop equality `short_name ... = ...` (not `short_name → a = b`)."""
    if len(_split_top_level(typ, "→")) > 1:
        return False
    eq_segs = _split_top_level(typ, "=")
    if len(eq_segs) < 2:
        return False
    lhs = eq_segs[0].strip()
    return bool(re.match(rf"^(?:[A-Za-z0-9_'.]+\.)?{re.escape(short_name)}\b", lhs))


def is_hyp_assumed_in_theorem(short_name: str, thm_name: str, hdr: str) -> bool:
    """Return True iff `short_name` is genuinely passed as a hypothesis/antecedent to `thm_name`.

    Rejects:
      - definitional/unfolding lemmas (`*_def`, `*_iff`, `*_eq`, top-level `↔` equivalences)
      - disproofs (`¬ H`, `H → False`)
      - theorems that only mention `H` in their conclusion (proving `H`)
    """
    if _DEFINITIONAL_THM_SUFFIX_RE.search(thm_name):
        return False
    pat = re.compile(rf"\b{re.escape(short_name)}\b")
    neg_pat = re.compile(rf"(?:¬|Not\s+)\s*\(?{re.escape(short_name)}\b")

    binders, typ = split_theorem_binders_and_type(hdr)
    if binders and pat.search(binders) and not neg_pat.search(binders):
        # Also reject `(h : H) : False` (that's a disproof by contradiction!)
        if typ.strip() == "False":
            return False
        return True

    if typ and pat.search(typ):
        # Reject top-level biconditional or definitional equality (`H ↔ ...` / `H = ...`)
        if len(_split_top_level(typ, "↔")) > 1 or _is_definitional_prop_eq(short_name, typ):
            return False
        arrow_segs = _split_top_level(typ, "→")
        if len(arrow_segs) >= 2:
            concl = arrow_segs[-1].strip()
            if concl == "False":
                return False
            for ant in arrow_segs[:-1]:
                if pat.search(ant) and not neg_pat.search(ant):
                    return True
    return False


def is_hyp_disproved_in_theorem(short_name: str, thm_name: str, hdr: str) -> bool:
    """Return True if a theorem in the paper explicitly disproves `short_name` (`¬ H` or `H → False`)."""
    pat = re.compile(rf"\b{re.escape(short_name)}\b")
    binders, typ = split_theorem_binders_and_type(hdr)
    if not typ:
        return False
    if len(_split_top_level(typ, "↔")) > 1:
        return False
    # If the theorem itself assumes another unproved conjecture/hypothesis to derive ¬H,
    # it is a conditional refutation, not an unconditional disproof of H.
    other_hyp_in_binders = bool(
        _FAST_HYP_HINT_RE.search(binders) and not pat.search(binders)
    )
    if other_hyp_in_binders:
        return False

    arrow_segs = _split_top_level(typ, "→")
    concl = arrow_segs[-1].strip()
    if re.match(rf"^(?:¬|Not\s+)\s*\(?[A-Za-z0-9_'.]*\b{re.escape(short_name)}\b", concl):
        return True
    if concl == "False" and (
        pat.search(binders) or any(pat.search(s) for s in arrow_segs[:-1])
    ):
        return True
    return False


def is_hyp_proved_unconditionally(short_name: str, hdr: str, thm_name: str = "") -> bool:
    """Return True if a theorem unconditionally proves `short_name` itself (`theorem ... : H`)."""
    if thm_name and _DEFINITIONAL_THM_SUFFIX_RE.search(thm_name):
        return False
    binders, typ = split_theorem_binders_and_type(hdr)
    if not typ:
        return False
    if _FAST_HYP_HINT_RE.search(binders):
        return False
    if len(_split_top_level(typ, "↔")) > 1 or _is_definitional_prop_eq(short_name, typ):
        return False
    arrow_segs = _split_top_level(typ, "→")
    if any(_FAST_HYP_HINT_RE.search(s) for s in arrow_segs[:-1]):
        return False
    concl = arrow_segs[-1].strip()
    return bool(re.match(rf"^(?:[A-Za-z0-9_'.]+\.)?{re.escape(short_name)}\b", concl))


def _extract_snippet_prop_body(stripped_code: str, start_pos: int, max_len: int = 1200) -> str:
    """Extract the declaration header & body around `start_pos` up to the next top-level decl."""
    chunk = stripped_code[start_pos : start_pos + max_len]
    m = re.search(
        r"\n(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|megatheorem|end\s)\b",
        chunk[10:],
    )
    if m:
        return chunk[: 10 + m.start()].strip()
    return chunk.strip()


def _is_prop_decl_snippet(kind: str, snippet: str) -> bool:
    """Check whether a `def`/`abbrev`/`structure`/`class` snippet defines a `Prop`."""
    hdr = snippet.split(":=", 1)[0]
    if re.search(r":\s*Prop\b", hdr):
        return True
    if kind in {"structure", "class"} and re.search(r":\s*Prop\b", snippet[:300]):
        return True
    return False


def _extract_preceding_doc_comment(raw_code: str, decl_name: str, max_len: int = 600) -> str:
    """Extract the `/-- ... -/` doc-comment immediately preceding a `def`/`abbrev` in raw Lean source."""
    m = re.search(
        rf"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe)\s+)*(?:def|abbrev)\s+{re.escape(decl_name)}\b",
        raw_code,
    )
    if not m:
        return ""
    prefix = raw_code[max(0, m.start() - 1500) : m.start()].rstrip()
    if not prefix.endswith("-/"):
        return ""
    open_idx = prefix.rfind("/--")
    if open_idx == -1:
        return ""
    doc = prefix[open_idx:]
    if doc.count("-/") != 1:
        return ""
    return doc.strip()[:max_len]


def _readme_mentions_refutation(short_name: str, readme_text: str) -> bool:
    """Return True if README explicitly states `short_name` was disproved/counterexampled."""
    if not readme_text or short_name not in readme_text:
        return False
    for m in re.finditer(rf"\b{re.escape(short_name)}\b", readme_text):
        lo = max(0, m.start() - 180)
        hi = min(len(readme_text), m.end() + 220)
        window = readme_text[lo:hi]
        if _README_REFUTE_NEAR_RE.search(window) and not _README_NO_REFUTE_GUARD_RE.search(window):
            return True
    return False


def classify_conjecture_resolution(
    short_name: str,
    theorem_headers: list[tuple[str, str]],
    readme_text: str = "",
) -> tuple[str, list[str]]:
    """Classify whether a standalone conjecture `short_name` is already resolved in the paper.

    Returns `(status, refs)` where `status` is one of:
      - `disproved`: explicitly refuted in a theorem (`¬ H`, `∃ x, ¬ H x`, `H → False`, or counterexample thm) or README
      - `proved`: unconditionally proved in a theorem (`: H`, `: ∀ ..., H ...`)
      - `assumed`: passed as a hypothesis/antecedent to downstream theorems (belongs in Pool A)
      - `open_partial`: only special/partial cases proved; general conjecture remains open
      - `open_standalone`: stated in Lean without proof or disproof
    """
    pat = re.compile(rf"\b{re.escape(short_name)}\b")
    neg_in_concl_re = re.compile(
        rf"(?:(?:¬|Not\s+)\s*\(?[A-Za-z0-9_'.]*\b{re.escape(short_name)}\b"
        rf"|¬\s*\(?∀[\s\S]{{0,240}}\b{re.escape(short_name)}\b)"
    )

    disproof_refs: list[str] = []
    full_proof_refs: list[str] = []
    partial_proof_refs: list[str] = []
    assumed_refs: list[str] = []

    for tn, th in theorem_headers:
        if not pat.search(th):
            continue
        if is_hyp_disproved_in_theorem(short_name, tn, th):
            disproof_refs.append(tn)
            continue

        binders, typ = split_theorem_binders_and_type(th)
        if not typ:
            continue
        is_iff = len(_split_top_level(typ, "↔")) > 1
        is_eq = _is_definitional_prop_eq(short_name, typ)
        if _DEFINITIONAL_THM_SUFFIX_RE.search(tn) or is_iff or is_eq:
            continue
        arrow_segs = _split_top_level(typ, "→")
        concl = arrow_segs[-1].strip() if arrow_segs else typ.strip()

        # Conditional theorems assuming H (e.g. `not_isPerfectCuboid_of_basisBlockerConjecture`)
        # must be classified as `assumed`, NOT misread as disproofs of H due to `not_` in their name.
        if is_hyp_assumed_in_theorem(short_name, tn, th):
            assumed_refs.append(tn)
            continue

        # Check parametrized/existential disproofs (e.g. `∃ n, ¬ FooConjecture n` or counterexample thm name)
        other_hyp_assumed = bool(
            (_FAST_HYP_HINT_RE.search(binders) and not pat.search(binders))
            or any(_FAST_HYP_HINT_RE.search(s) and not pat.search(s) for s in arrow_segs[:-1])
        )
        if not other_hyp_assumed:
            if neg_in_concl_re.search(concl):
                disproof_refs.append(tn)
                continue
            if _REFUTE_THM_NAME_RE.search(tn) and pat.search(concl):
                disproof_refs.append(tn)
                continue

        if is_hyp_proved_unconditionally(short_name, th, tn):
            if _PARTIAL_PROOF_NAME_RE.search(tn):
                partial_proof_refs.append(tn)
            else:
                full_proof_refs.append(tn)
            continue

        if pat.search(concl) and not other_hyp_assumed:
            if _PARTIAL_PROOF_NAME_RE.search(tn):
                partial_proof_refs.append(tn)
            else:
                full_proof_refs.append(tn)

    if _readme_mentions_refutation(short_name, readme_text):
        disproof_refs.append("(README)")

    if disproof_refs:
        return "disproved", disproof_refs[:8]
    if full_proof_refs:
        return "proved", full_proof_refs[:8]
    if assumed_refs:
        return "assumed", assumed_refs[:8]
    if partial_proof_refs:
        return "open_partial", partial_proof_refs[:8]
    return "open_standalone", []


def score_computability(text: str, *, is_conjecture: bool = False) -> tuple[float, list[str], list[str]]:
    """Compute a deterministic discrete/computable testability score from Lean/README text."""
    score = 0.0
    pos_tags: list[str] = []
    neg_tags: list[str] = []

    for tag, pat in _HIGH_DISCRETE_SIGNALS:
        if pat.search(text):
            score += 3.0
            pos_tags.append(tag)
    for tag, pat in _MED_NUMERIC_SIGNALS:
        if pat.search(text):
            score += 1.5
            pos_tags.append(tag)
    for tag, pat in _UNTESTABLE_PENALTY_SIGNALS:
        if pat.search(text):
            score -= 2.5
            neg_tags.append(tag)
    if is_conjecture:
        score += 3.0
        pos_tags.append("ExplicitConjecture")

    return round(score, 2), pos_tags, neg_tags


# ---------------- PaperLib Indexing (Megatheorems + Import Graph + Imported Props) ----------------


def scan_paperlib(paperlib_dir: Path) -> dict[str, Any]:
    """Scan `PaperLib/**/*.lean` in a single pass to extract:
      1. All `megatheorem` declarations + `sharp` flag + discrete score
      2. Module import graph (`mod -> set[imported PaperLib mods]`) & transitive axiom closure
      3. All `PaperLib`-defined `*Hypothesis|*Conjecture|*Question|*Assumption : Prop` defs
    """
    paperlib_dir = paperlib_dir.resolve()
    if not paperlib_dir.is_dir():
        raise FileNotFoundError(f"PaperLib directory not found: {paperlib_dir}")

    imports_by_mod: dict[str, set[str]] = defaultdict(set)
    megatheorems_by_mod: dict[str, list[dict[str, Any]]] = defaultdict(list)
    module_sharp: dict[str, bool] = {}
    paperlib_prop_hyps: dict[str, dict[str, Any]] = {}

    lean_files = sorted(paperlib_dir.rglob("*.lean"))
    for path in lean_files:
        rel = path.relative_to(paperlib_dir)
        mod_name = "PaperLib." + ".".join(rel.with_suffix("").parts)
        raw = path.read_text(encoding="utf-8", errors="replace")
        has_plib = "PaperLib." in raw
        has_mega = "megatheorem" in raw
        has_hyp = bool(_FAST_HYP_HINT_RE.search(raw))
        if not (has_plib or has_mega or has_hyp):
            continue
        stripped = strip_lean_comments(raw)

        if has_plib:
            for im in _IMPORT_PAPERLIB_RE.finditer(stripped):
                imports_by_mod[mod_name].add(im.group(1))

        if has_mega:
            megas = list(_MEGATHEOREM_RE.finditer(stripped))
            if megas:
                is_sharp = bool(_SHARP_SIGNAL_RE.search(raw))
                module_sharp[mod_name] = is_sharp
                for m in megas:
                    name = m.group(1)
                    snippet = _extract_snippet_prop_body(stripped, m.start(), max_len=1000)
                    cscore, ptags, ntags = score_computability(snippet)
                    megatheorems_by_mod[mod_name].append(
                        {
                            "name": name,
                            "module": mod_name,
                            "file": str(rel),
                            "sharp": is_sharp,
                            "computable_score": cscore,
                            "positive_signals": ptags,
                            "penalty_signals": ntags,
                            "signature_preview": re.sub(r"\s+", " ", snippet)[:260],
                        }
                    )

        if has_hyp:
            for hm in _HYP_DECL_RE.finditer(stripped):
                kind, hname = hm.group(1), hm.group(2)
                snippet = _extract_snippet_prop_body(stripped, hm.start(), max_len=1000)
                if _is_prop_decl_snippet(kind, snippet):
                    short = hname.split(".")[-1]
                    paperlib_prop_hyps[short] = {
                        "name": hname,
                        "short_name": short,
                        "module": mod_name,
                        "file": str(rel),
                        "snippet": snippet,
                        "doc_comment": _extract_preceding_doc_comment(raw, hname),
                    }

    # Transitive closure: for every PaperLib module M, which axiom modules does M reach?
    axiom_mods = set(megatheorems_by_mod.keys())
    trans_axioms: dict[str, set[str]] = {}
    all_mods = set(imports_by_mod.keys()) | axiom_mods

    for mod in all_mods:
        visited: set[str] = set()
        queue: deque[str] = deque([mod])
        reached_axioms: set[str] = set()
        while queue:
            cur = queue.popleft()
            if cur in visited:
                continue
            visited.add(cur)
            if cur in axiom_mods:
                reached_axioms.add(cur)
            for dep in imports_by_mod.get(cur, ()):
                if dep not in visited:
                    queue.append(dep)
        if reached_axioms:
            trans_axioms[mod] = reached_axioms

    all_megas = [m for lst in megatheorems_by_mod.values() for m in lst]
    unsharp_mods = sorted(m for m, sh in module_sharp.items() if not sh)
    return {
        "lean_file_count": len(lean_files),
        "megatheorems": all_megas,
        "megatheorems_by_mod": dict(megatheorems_by_mod),
        "module_sharp": module_sharp,
        "unsharp_modules": unsharp_mods,
        "transitive_axioms_by_mod": trans_axioms,
        "paperlib_prop_hyps": paperlib_prop_hyps,
    }


# ---------------- README & Paper Directory Scanning ----------------


def _strip_md_bullet_and_bold_label(line: str) -> str:
    """Strip leading markdown bullet (`- `, `* `, `> `) and bold label (`**Label:** `)."""
    s = re.sub(r"^(?:[-*>]\s+)+", "", line.strip())
    s = re.sub(r"^\*\*[^*]+\*\*\s*:?\s*", "", s)
    return s.strip()


def extract_readme_conditional_section(readme_text: str) -> str:
    """Extract body of `## Conditional Hypotheses` if non-empty and not `None`/unconditional."""
    m = _COND_HYP_HEADING_RE.search(readme_text)
    if not m:
        return ""
    rest = readme_text[m.end() :]
    m_next = _NEXT_H2_RE.search(rest)
    body = rest[: m_next.start()] if m_next else rest
    body_clean = body.strip()
    if not body_clean:
        return ""
    if _TRIVIAL_NONE_RE.match(body_clean):
        return ""

    lines = [ln.strip() for ln in body_clean.splitlines() if ln.strip()]
    first_val = _strip_md_bullet_and_bold_label(lines[0])
    if re.match(r"^(?:none|n/?a|no\s+conditional\s+hypotheses)\b", first_val, re.IGNORECASE):
        # Keep only if a subsequent top-level bullet lists an actual non-None hypothesis
        has_real_other_bullet = False
        for ln in lines[1:]:
            if re.match(r"^[-*]\s+", ln):
                bval = _strip_md_bullet_and_bold_label(ln)
                if not re.match(
                    r"^(?:none|no\s+|unconditional|standard\s+lean\s+axioms)\b",
                    bval,
                    re.IGNORECASE,
                ):
                    has_real_other_bullet = True
                    break
        if not has_real_other_bullet:
            return ""
    return body_clean


_README_OPEN_PROB_BOILERPLATE_RE = re.compile(
    r"(?:not\s+formalized[^\n]{0,40}:\s*None\b"
    r"|(?:zero|no|without)\s+(?:any\s+)?(?:custom|external|unprov(?:ed|en)|conditional)[^\n]{0,45}(?:conjecture|hypothesis|assumption|axiom)"
    r"|unprov(?:ed|en)\s+conjecture\s+(?:hypotheses|assumptions)\s+(?:are\s+used|remain)"
    r"|or\s+unprov(?:ed|en)\s+conjecture\s+hypotheses"
    r"|standard\s+lean\s+axioms[^\n]{0,90}unprov(?:ed|en))",
    re.IGNORECASE,
)


def extract_readme_open_problems(readme_text: str) -> list[str]:
    """Extract README lines explicitly noting unformalized/open problems, conjectures, or questions."""
    if not readme_text:
        return []
    hits: list[str] = []
    for raw_line in readme_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if _README_OPEN_PROB_BOILERPLATE_RE.search(line):
            continue
        if _README_OPEN_PROB_A_RE.search(line) or _README_OPEN_PROB_B_RE.search(line):
            hits.append(line[:280])
            if len(hits) >= 4:
                break
    return hits


def extract_paper_title(paper_dir: Path, readme_text: str) -> str:
    """Extract concise paper title from README H1 or formalization.yaml."""
    if readme_text:
        m = re.search(r"(?m)^#\s+(.+)$", readme_text)
        if m:
            return m.group(1).strip()
    fy = paper_dir / "formalization.yaml"
    if fy.exists():
        txt = fy.read_text(encoding="utf-8", errors="replace")
        m = re.search(r'(?m)^\s*title:\s*["\']?([^"\'\n]+)', txt)
        if m:
            return m.group(1).strip()
    return paper_dir.name


def discover_gfp2026_paper_dirs(gfp2026_dir: Path) -> list[tuple[str, str, Path]]:
    """Return list of `(source_kind, paper_key, dir_path)` for all papers under `gfp2026`."""
    results: list[tuple[str, str, Path]] = []
    for bucket in ("arxiv", "journals", "other"):
        bdir = gfp2026_dir / bucket
        if not bdir.is_dir():
            continue
        with os.scandir(bdir) as it:
            for entry in sorted(it, key=lambda e: e.name):
                if entry.is_dir() and not entry.name.startswith("."):
                    p = Path(entry.path)
                    if (
                        (p / "README.md").exists()
                        or (p / "Papers").is_dir()
                        or (p / "formalization.yaml").exists()
                    ):
                        results.append((bucket, entry.name, p))
                    else:
                        with os.scandir(p) as sub_it:
                            for sub in sorted(sub_it, key=lambda e: e.name):
                                if sub.is_dir() and not sub.name.startswith("."):
                                    sp = Path(sub.path)
                                    if (sp / "README.md").exists() or (sp / "Papers").is_dir():
                                        results.append((bucket, f"{entry.name}/{sub.name}", sp))
    return results


def _find_local_repo_papers(repo_papers_dir: Path) -> set[str]:
    """Return normalized paper keys discovered recursively under `papers/`."""
    done: set[str] = set()
    if not repo_papers_dir.is_dir():
        return done

    def _record_dir(d: Path) -> None:
        name = d.name
        done.add(name)
        m = re.match(r"^arxiv_(\d{4})_(\d{4,5})$", name)
        if m:
            done.add(f"{m.group(1)}.{m.group(2)}")

    for dirpath, dirnames, filenames in os.walk(repo_papers_dir):
        # Never descend into hidden or build directories (.lake, .source, .git, etc.)
        dirnames[:] = sorted(d for d in dirnames if not d.startswith("."))
        cur = Path(dirpath)
        if cur == repo_papers_dir:
            continue
        is_project = (
            "lakefile.toml" in filenames
            or "formalization.yaml" in filenames
            or bool(re.match(r"^arxiv_\d{4}_\d{4,5}$", cur.name))
        )
        if is_project:
            _record_dir(cur)
            # Do not descend into Lean source/subfolders of a discovered project
            dirnames[:] = []
    return done


# ---------------- Main Dual-Pool Filter ----------------


def build_google_target_queues(
    *,
    gfp2026_dir: Path,
    paperlib_dir: Path,
    repo_papers_dir: Path | None = None,
) -> dict[str, Any]:
    """Scan `PaperLib` and `formal-papers-2026` deterministically and build Pool A + Pool B queues."""
    t0 = time.monotonic()
    gfp2026_dir = gfp2026_dir.resolve()
    paperlib_dir = paperlib_dir.resolve()
    already_done = _find_local_repo_papers(repo_papers_dir or (REPO_ROOT / "papers"))

    plib = scan_paperlib(paperlib_dir)
    trans_axioms: dict[str, set[str]] = plib["transitive_axioms_by_mod"]
    megas_by_mod: dict[str, list[dict[str, Any]]] = plib["megatheorems_by_mod"]
    mod_sharp: dict[str, bool] = plib["module_sharp"]
    plib_prop_hyps: dict[str, dict[str, Any]] = plib["paperlib_prop_hyps"]

    paper_dirs = discover_gfp2026_paper_dirs(gfp2026_dir)
    pool_a: list[dict[str, Any]] = []
    pool_a_excluded_famous: list[dict[str, Any]] = []
    pool_b: list[dict[str, Any]] = []
    pool_c: list[dict[str, Any]] = []
    pool_c_excluded_famous: list[dict[str, Any]] = []
    pool_c_resolved_skipped: dict[str, int] = {"proved": 0, "disproved": 0, "assumed": 0}
    pool_d: list[dict[str, Any]] = []
    pool_d_excluded_famous: list[dict[str, Any]] = []
    axiom_mod_papers: dict[str, list[str]] = defaultdict(list)
    plib_hyp_ref_papers: dict[str, set[str]] = defaultdict(set)
    plib_pool_c_ref_papers: dict[str, set[str]] = defaultdict(set)

    for bucket, pkey, pdir in paper_dirs:
        readme_path = pdir / "README.md"
        readme_text = readme_path.read_text(encoding="utf-8", errors="replace") if readme_path.exists() else ""
        cond_section = extract_readme_conditional_section(readme_text)
        title = extract_paper_title(pdir, readme_text)
        arxiv_id = pkey if bucket == "arxiv" else None
        in_repo = pkey in already_done

        lean_files = sorted(pdir.rglob("*.lean"))
        lean_file_count = len(lean_files)
        total_lines = 0

        local_hyp_defs: dict[str, dict[str, Any]] = {}
        local_pool_c_defs: dict[str, dict[str, Any]] = {}
        imported_plib_mods: set[str] = set()
        theorem_headers: list[tuple[str, str]] = []
        variable_lines: list[str] = []
        stripped_lean_chunks: list[str] = []

        for lf in lean_files:
            raw = lf.read_text(encoding="utf-8", errors="replace")
            total_lines += raw.count("\n") + (1 if raw and not raw.endswith("\n") else 0)
            has_plib_kw = "PaperLib." in raw
            has_hyp_kw = bool(_FAST_HYP_HINT_RE.search(raw))
            if not (has_plib_kw or has_hyp_kw or cond_section):
                continue
            stripped = strip_lean_comments(raw)

            if has_plib_kw:
                for im in _IMPORT_PAPERLIB_RE.finditer(stripped):
                    imported_plib_mods.add(im.group(1))

            if has_hyp_kw:
                stripped_lean_chunks.append(stripped)
                for hm in _HYP_DECL_RE.finditer(stripped):
                    kind, hname = hm.group(1), hm.group(2)
                    snippet = _extract_snippet_prop_body(stripped, hm.start(), max_len=1000)
                    if _is_prop_decl_snippet(kind, snippet):
                        short = hname.split(".")[-1]
                        local_hyp_defs[short] = {
                            "name": hname,
                            "short_name": short,
                            "file": str(lf.relative_to(pdir)),
                            "snippet": snippet,
                            "origin": "paper",
                        }
                for cm in _POOL_C_DECL_RE.finditer(stripped):
                    kind, cname = cm.group(1), cm.group(2)
                    short = cname.split(".")[-1]
                    if _POOL_C_EXCLUDE_NAME_RE.search(short):
                        continue
                    snippet = _extract_snippet_prop_body(stripped, cm.start(), max_len=1000)
                    if _is_prop_decl_snippet(kind, snippet):
                        local_pool_c_defs[short] = {
                            "name": cname,
                            "short_name": short,
                            "file": str(lf.relative_to(pdir)),
                            "snippet": snippet,
                            "doc_comment": _extract_preceding_doc_comment(raw, cname),
                            "origin": "paper",
                        }
                for vm in _VARIABLE_LINE_RE.finditer(stripped):
                    variable_lines.append(vm.group(1))

            if has_hyp_kw or cond_section or local_hyp_defs or any(
                h_info["module"] in imported_plib_mods for h_info in plib_prop_hyps.values()
            ):
                for tm in _THEOREM_HEADER_RE.finditer(stripped):
                    theorem_headers.append((tm.group(1), tm.group(2)))

        # ---- Pool A Evaluation ----
        candidate_hyps: dict[str, dict[str, Any]] = dict(local_hyp_defs)
        for short, hinfo in plib_prop_hyps.items():
            if hinfo["module"] in imported_plib_mods and short not in candidate_hyps:
                candidate_hyps[short] = {
                    "name": hinfo["name"],
                    "short_name": short,
                    "file": hinfo["module"],
                    "snippet": hinfo["snippet"],
                    "origin": "PaperLib",
                }

        assumed_hyps: list[dict[str, Any]] = []
        disproved_count = 0
        if candidate_hyps and theorem_headers:
            var_blob = "\n".join(variable_lines)
            for short, hinfo in candidate_hyps.items():
                # Skip conjectures already disproved or unconditionally proved in this paper
                if any(is_hyp_disproved_in_theorem(short, tn, th) for tn, th in theorem_headers):
                    disproved_count += 1
                    continue
                if any(is_hyp_proved_unconditionally(short, th, tn) for tn, th in theorem_headers):
                    continue
                consumers = [
                    tname
                    for tname, thdr in theorem_headers
                    if is_hyp_assumed_in_theorem(short, tname, thdr)
                ]
                # Also catch section-scoped `variable (h : FooConjecture)`
                if not consumers and var_blob and re.search(rf"\b{re.escape(short)}\b", var_blob):
                    consumers = ["(section-variable)"]
                if consumers:
                    if hinfo["origin"] == "PaperLib":
                        plib_hyp_ref_papers[short].add(pkey)
                    assumed_hyps.append(
                        {
                            "name": hinfo["name"],
                            "origin": hinfo["origin"],
                            "location": hinfo["file"],
                            "used_by_theorems": consumers[:8],
                            "used_by_count": len(consumers),
                            "snippet": hinfo["snippet"][:400],
                        }
                    )

        has_readme_cond = bool(cond_section)
        # For papers WITHOUT a README Conditional Hypotheses section, filter out pure
        # local optimization/modeling `*Assumption(s)` bundles (e.g. FeasibleSetAssumptions).
        if not has_readme_cond:
            assumed_hyps = [
                h
                for h in assumed_hyps
                if any(kw in h["name"] for kw in ("Conjecture", "Hypothesis", "Question", "Postulate"))
            ]

        # If a paper's main purpose is disproving its conjectures and none are assumed in Lean,
        # do not treat its README note about disproved conjectures as an unproved premise.
        if (
            has_readme_cond
            and not assumed_hyps
            and disproved_count > 0
            and re.search(r"\b(?:Disproving|Counterexamples?\s+to)\b", title, re.IGNORECASE)
        ):
            has_readme_cond = False

        has_lean_cond = bool(assumed_hyps)
        if has_readme_cond or has_lean_cond:
            hyp_text_for_filter = (
                cond_section
                + "\n"
                + "\n".join(f"{h['name']} {h['snippet']}" for h in assumed_hyps)
            )
            famous_matches = sorted({m.group(0) for m in FAMOUS_OPEN_PROBLEM_RE.finditer(hyp_text_for_filter)})
            if famous_matches:
                pool_a_excluded_famous.append(
                    {
                        "paper_key": pkey,
                        "arxiv_id": arxiv_id,
                        "title": title,
                        "famous_matches": famous_matches,
                        "used_hypotheses": [h["name"] for h in assumed_hyps],
                    }
                )
            else:
                score_text = hyp_text_for_filter
                is_conj = bool(
                    re.search(r"\bConjecture\b", score_text, re.IGNORECASE)
                    and not re.search(
                        r"\b(?:cited\s+to|external\s+subroutine|black-?box)\b",
                        score_text,
                        re.IGNORECASE,
                    )
                )
                cscore, pos_tags, neg_tags = score_computability(score_text, is_conjecture=is_conj)
                if has_readme_cond and has_lean_cond:
                    cscore = round(cscore + 2.5, 2)
                elif has_readme_cond:
                    cscore = round(cscore + 1.0, 2)
                if total_lines <= 5000:
                    cscore = round(cscore + 1.0, 2)

                matched_by = []
                if has_readme_cond:
                    matched_by.append("readme")
                if has_lean_cond:
                    matched_by.append("lean")
                tier = "readme_conditional" if has_readme_cond else "lean_conditional"

                rec_cmd = (
                    f"python3 -m pipeline paper --paper-id screen_{pkey.replace('.', '_')} "
                    f"--arxiv {arxiv_id} --triage-only --max-explore-rounds 3 --explore-timeout 45 --max-total-tokens 250000"
                    if arxiv_id
                    else ""
                )
                pool_a.append(
                    {
                        "paper_key": pkey,
                        "source_bucket": bucket,
                        "arxiv_id": arxiv_id,
                        "title": title,
                        "tier": tier,
                        "already_in_repo": in_repo,
                        "matched_by": matched_by,
                        "computable_score": cscore,
                        "positive_signals": pos_tags,
                        "penalty_signals": neg_tags,
                        "lean_file_count": lean_file_count,
                        "lean_lines": total_lines,
                        "hypotheses": assumed_hyps,
                        "readme_conditional_excerpt": cond_section[:600],
                        "recommended_command": rec_cmd,
                    }
                )

        # ---- Pool C Evaluation (Standalone unproved & unrefuted open conjectures outside Pool A) ----
        in_pool_a = has_readme_cond or has_lean_cond
        if not in_pool_a:
            pool_c_candidates: dict[str, dict[str, Any]] = dict(local_pool_c_defs)
            # Also include imported PaperLib open conjectures ONLY if explicitly referenced by name in this paper
            if imported_plib_mods and (stripped_lean_chunks or readme_text):
                paper_ref_blob = "\n".join(stripped_lean_chunks) + "\n" + readme_text
                for short, hinfo in plib_prop_hyps.items():
                    if (
                        hinfo["module"] in imported_plib_mods
                        and short not in pool_c_candidates
                        and re.search(r"(?:Conjecture|Question|OpenProblem)", short)
                        and not _POOL_C_EXCLUDE_NAME_RE.search(short)
                        and re.search(rf"\b{re.escape(short)}\b", paper_ref_blob)
                    ):
                        pool_c_candidates[short] = {
                            "name": hinfo["name"],
                            "short_name": short,
                            "file": hinfo["module"],
                            "snippet": hinfo["snippet"],
                            "doc_comment": hinfo.get("doc_comment", ""),
                            "origin": "PaperLib",
                        }

            if pool_c_candidates:
                open_conjs: list[dict[str, Any]] = []
                famous_c_matches: set[str] = set()
                famous_c_names: list[str] = []
                var_blob_c = "\n".join(variable_lines)
                for short, cinfo in pool_c_candidates.items():
                    if var_blob_c and re.search(rf"\b{re.escape(short)}\b", var_blob_c):
                        pool_c_resolved_skipped["assumed"] += 1
                        continue
                    res_status, res_refs = classify_conjecture_resolution(
                        short, theorem_headers, readme_text
                    )
                    if res_status in ("proved", "disproved", "assumed"):
                        pool_c_resolved_skipped[res_status] += 1
                        continue
                    ctext = f"{cinfo['name']} {cinfo['doc_comment']} {cinfo['snippet']}"
                    fm = [m.group(0) for m in FAMOUS_OPEN_PROBLEM_RE.finditer(ctext)]
                    if fm:
                        famous_c_matches.update(fm)
                        famous_c_names.append(cinfo["name"])
                        continue
                    if cinfo["origin"] == "PaperLib":
                        plib_pool_c_ref_papers[short].add(pkey)
                    has_univ = bool(re.search(r"(?:∀|\bforall\b)", cinfo["snippet"]))
                    is_exact = is_exact_non_asymptotic_conjecture(cinfo["name"], cinfo["snippet"])
                    open_conjs.append(
                        {
                            "name": cinfo["name"],
                            "origin": cinfo["origin"],
                            "location": cinfo["file"],
                            "resolution_status": res_status,
                            "partial_theorem_refs": res_refs,
                            "has_universal_quantifier": has_univ,
                            "is_exact_non_asymptotic": is_exact,
                            "doc_comment": cinfo["doc_comment"][:300],
                            "snippet": cinfo["snippet"][:400],
                        }
                    )

                if open_conjs:
                    c_score_text = "\n".join(
                        f"{c['name']} {c['doc_comment']} {c['snippet']}" for c in open_conjs
                    )
                    cscore, pos_tags, neg_tags = score_computability(c_score_text, is_conjecture=True)
                    has_univ_any = any(c["has_universal_quantifier"] for c in open_conjs)
                    has_exact_any = any(c["is_exact_non_asymptotic"] for c in open_conjs)
                    if has_univ_any:
                        cscore = round(cscore + 2.0, 2)
                        pos_tags.append("UniversalClaim")
                    if has_exact_any:
                        cscore = round(cscore + 3.0, 2)
                        pos_tags.append("ExactNonAsymptotic")
                    has_standalone = any(c["resolution_status"] == "open_standalone" for c in open_conjs)
                    if has_standalone:
                        cscore = round(cscore + 1.0, 2)
                        pos_tags.append("StandaloneOpen")
                    if total_lines <= 5000:
                        cscore = round(cscore + 1.0, 2)
                    res_bucket = "open_standalone" if has_standalone else "open_partial"
                    rec_cmd = (
                        f"python3 -m pipeline paper --paper-id screen_{pkey.replace('.', '_')} "
                        f"--arxiv {arxiv_id} --triage-only --conjectures-only --max-explore-rounds 3 --explore-timeout 45 --max-total-tokens 250000"
                        if arxiv_id
                        else ""
                    )
                    pool_c.append(
                        {
                            "paper_key": pkey,
                            "source_bucket": bucket,
                            "arxiv_id": arxiv_id,
                            "title": title,
                            "already_in_repo": in_repo,
                            "resolution_bucket": res_bucket,
                            "has_universal_claim": has_univ_any,
                            "is_exact_non_asymptotic": has_exact_any,
                            "computable_score": cscore,
                            "positive_signals": pos_tags,
                            "penalty_signals": neg_tags,
                            "lean_file_count": lean_file_count,
                            "lean_lines": total_lines,
                            "open_conjectures": open_conjs,
                            "recommended_command": rec_cmd,
                        }
                    )
                elif famous_c_matches:
                    pool_c_excluded_famous.append(
                        {
                            "paper_key": pkey,
                            "arxiv_id": arxiv_id,
                            "title": title,
                            "famous_matches": sorted(famous_c_matches),
                            "conjectures": famous_c_names,
                        }
                    )

        # ---- Pool D Evaluation (README-only unformalized Open Problems/Conjectures outside A & C) ----
        in_pool_c = bool(pool_c and pool_c[-1]["paper_key"] == pkey)
        if not in_pool_a and not in_pool_c:
            rd_open_hits = extract_readme_open_problems(readme_text)
            if rd_open_hits:
                d_blob = title + "\n" + "\n".join(rd_open_hits)
                famous_d = sorted({m.group(0) for m in FAMOUS_OPEN_PROBLEM_RE.finditer(d_blob)})
                if famous_d:
                    pool_d_excluded_famous.append(
                        {
                            "paper_key": pkey,
                            "arxiv_id": arxiv_id,
                            "title": title,
                            "famous_matches": famous_d,
                        }
                    )
                else:
                    dscore, dpos, dneg = score_computability(d_blob, is_conjecture=True)
                    if total_lines <= 4000:
                        dscore = round(dscore + 2.0, 2)
                    elif total_lines <= 8000:
                        dscore = round(dscore + 1.0, 2)
                    d_rec_cmd = (
                        f"python3 -m pipeline paper --paper-id screen_{pkey.replace('.', '_')} "
                        f"--arxiv {arxiv_id} --triage-only --conjectures-only --max-explore-rounds 3 --explore-timeout 45 --max-total-tokens 250000"
                        if arxiv_id
                        else ""
                    )
                    pool_d.append(
                        {
                            "paper_key": pkey,
                            "source_bucket": bucket,
                            "arxiv_id": arxiv_id,
                            "title": title,
                            "already_in_repo": in_repo,
                            "computable_score": dscore,
                            "positive_signals": dpos,
                            "penalty_signals": dneg,
                            "lean_file_count": lean_file_count,
                            "lean_lines": total_lines,
                            "readme_open_excerpts": rd_open_hits,
                            "recommended_command": d_rec_cmd,
                        }
                    )

        # ---- Pool B Evaluation (Transitive PaperLib megatheorem dependency) ----
        direct_ax_mods = sorted(m for m in imported_plib_mods if m in megas_by_mod)
        trans_ax_mods_set: set[str] = set()
        for imp in imported_plib_mods:
            trans_ax_mods_set.update(trans_axioms.get(imp, ()))
        if trans_ax_mods_set:
            trans_ax_mods = sorted(trans_ax_mods_set)
            for mod in trans_ax_mods:
                axiom_mod_papers[mod].append(pkey)
            megas_used = [m for mod in trans_ax_mods for m in megas_by_mod.get(mod, ())]
            unsharp_mods = [mod for mod in trans_ax_mods if not mod_sharp.get(mod, True)]
            has_unsharp = bool(unsharp_mods)
            uses_famous_axiom = any(FAMOUS_OPEN_PROBLEM_RE.search(mod) for mod in trans_ax_mods)
            has_non_famous_unsharp = any(not FAMOUS_OPEN_PROBLEM_RE.search(mod) for mod in unsharp_mods)
            max_mega_score = max((float(m["computable_score"]) for m in megas_used), default=0.0)

            if has_non_famous_unsharp:
                b_cat = "high_risk_unsharp"
            elif has_unsharp and uses_famous_axiom:
                b_cat = "unsharp_famous_open"
            elif total_lines <= 3000:
                b_cat = "compact_zero_axiom_candidate"
            else:
                b_cat = "standard_megatheorem_dep"

            rec_cmd = (
                f"python3 -m pipeline paper --paper-id screen_{pkey.replace('.', '_')} "
                f"--arxiv {arxiv_id} --triage-only --max-explore-rounds 3 --explore-timeout 45 --max-total-tokens 250000"
                if arxiv_id
                else ""
            )
            pool_b.append(
                {
                    "paper_key": pkey,
                    "source_bucket": bucket,
                    "arxiv_id": arxiv_id,
                    "title": title,
                    "already_in_repo": in_repo,
                    "category": b_cat,
                    "has_unsharp_axiom": has_unsharp,
                    "has_non_famous_unsharp_axiom": has_non_famous_unsharp,
                    "uses_famous_open_axiom": uses_famous_axiom,
                    "unsharp_axiom_modules": unsharp_mods,
                    "max_axiom_computable_score": max_mega_score,
                    "direct_axiom_modules": direct_ax_mods,
                    "transitive_axiom_modules": trans_ax_mods,
                    "megatheorem_count": len(megas_used),
                    "megatheorems": [
                        {
                            "name": m["name"],
                            "module": m["module"],
                            "sharp": m["sharp"],
                            "score": m["computable_score"],
                        }
                        for m in megas_used[:12]
                    ],
                    "lean_file_count": lean_file_count,
                    "lean_lines": total_lines,
                    "recommended_command": rec_cmd,
                }
            )

    # Second pass on Pool A: apply 2026 original-conjecture novelty weighting (+5.0 vs -3.0)
    plib_hyp_paper_counts = {short: len(pkeys) for short, pkeys in plib_hyp_ref_papers.items()}
    for item in pool_a:
        novelty, delta = classify_conjecture_novelty(
            hypotheses=item["hypotheses"],
            cond_section=item["readme_conditional_excerpt"],
            plib_hyp_paper_counts=plib_hyp_paper_counts,
        )
        item["conjecture_novelty"] = novelty
        item["novelty_score_delta"] = delta
        item["computable_score"] = round(float(item["computable_score"]) + delta, 2)
        if novelty == "original_2026":
            item["positive_signals"].append("Original2026Conjecture")
        elif novelty == "older_literature":
            item["penalty_signals"].append("OlderLiteratureConjecture")

    # Sort Pool A: highest computable score first, then 2026-original, then Core README tier, then not-yet-in-repo, then LOC
    pool_a.sort(
        key=lambda x: (
            -float(x["computable_score"]),
            0 if x.get("conjecture_novelty") == "original_2026" else 1,
            0 if x["tier"] == "readme_conditional" else 1,
            1 if x["already_in_repo"] else 0,
            int(x["lean_lines"]),
            x["paper_key"],
        )
    )

    # Sort Pool B: non-famous unsharp high-risk first, then compact size (LOC / files)
    pool_b.sort(
        key=lambda x: (
            0 if x["has_non_famous_unsharp_axiom"] else (1 if x["has_unsharp_axiom"] else 2),
            int(x["lean_lines"]),
            int(x["lean_file_count"]),
            -float(x["max_axiom_computable_score"]),
            x["paper_key"],
        )
    )

    # Second pass on Pool C: apply 2026 original-conjecture novelty weighting (+5.0 vs -3.0)
    plib_pool_c_counts = {short: len(pkeys) for short, pkeys in plib_pool_c_ref_papers.items()}
    for item in pool_c:
        doc_context = "\n".join(c.get("doc_comment", "") for c in item["open_conjectures"])
        novelty, delta = classify_conjecture_novelty(
            hypotheses=item["open_conjectures"],
            cond_section=doc_context,
            plib_hyp_paper_counts=plib_pool_c_counts,
        )
        item["conjecture_novelty"] = novelty
        item["novelty_score_delta"] = delta
        item["computable_score"] = round(float(item["computable_score"]) + delta, 2)
        if novelty == "original_2026":
            item["positive_signals"].append("Original2026Conjecture")
        elif novelty == "older_literature":
            item["penalty_signals"].append("OlderLiteratureConjecture")

    # Sort Pool C: highest computable score first, then exact non-asymptotic, 2026-original, universal, standalone, not-in-repo, LOC
    pool_c.sort(
        key=lambda x: (
            -float(x["computable_score"]),
            0 if x.get("is_exact_non_asymptotic") else 1,
            0 if x.get("conjecture_novelty") == "original_2026" else 1,
            0 if x.get("has_universal_claim") else 1,
            0 if x.get("resolution_bucket") == "open_standalone" else 1,
            1 if x["already_in_repo"] else 0,
            int(x["lean_lines"]),
            x["paper_key"],
        )
    )

    pool_d.sort(
        key=lambda x: (
            -float(x["computable_score"]),
            1 if x["already_in_repo"] else 0,
            int(x["lean_lines"]),
            x["paper_key"],
        )
    )

    unsharp_megatheorems = sorted(
        [
            m
            for m in plib["megatheorems"]
            if not m["sharp"] and not FAMOUS_OPEN_PROBLEM_RE.search(f"{m['module']} {m['name']}")
        ],
        key=lambda m: (
            -float(m["computable_score"]),
            1 if _ASYMPTOTIC_ESCAPE_RE.search(m["signature_preview"]) else 0,
            m["module"],
            m["name"],
        ),
    )

    axiom_modules_summary = sorted(
        [
            {
                "module": mod,
                "sharp": mod_sharp.get(mod, True),
                "megatheorem_count": len(megas_by_mod.get(mod, ())),
                "dependent_paper_count": len(papers),
                "dependent_papers": sorted(papers),
            }
            for mod, papers in axiom_mod_papers.items()
        ],
        key=lambda x: (0 if not x["sharp"] else 1, -x["dependent_paper_count"], x["module"]),
    )

    pool_a_core_count = sum(1 for x in pool_a if x["tier"] == "readme_conditional")
    pool_a_lean_count = sum(1 for x in pool_a if x["tier"] == "lean_conditional")
    pool_a_orig_count = sum(1 for x in pool_a if x.get("conjecture_novelty") == "original_2026")
    pool_a_older_count = sum(1 for x in pool_a if x.get("conjecture_novelty") == "older_literature")
    pool_a_keys = {x["paper_key"] for x in pool_a}
    pool_b_keys = {x["paper_key"] for x in pool_b}
    overlap_keys = sorted(pool_a_keys & pool_b_keys)

    pool_c_standalone_count = sum(1 for x in pool_c if x["resolution_bucket"] == "open_standalone")
    pool_c_partial_count = sum(1 for x in pool_c if x["resolution_bucket"] == "open_partial")
    pool_c_orig_count = sum(1 for x in pool_c if x.get("conjecture_novelty") == "original_2026")
    pool_c_older_count = sum(1 for x in pool_c if x.get("conjecture_novelty") == "older_literature")
    pool_c_univ_count = sum(1 for x in pool_c if x.get("has_universal_claim"))
    pool_c_exact_count = sum(1 for x in pool_c if x.get("is_exact_non_asymptotic"))

    elapsed = round(time.monotonic() - t0, 2)
    return {
        "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "duration_sec": elapsed,
        "sources": {
            "gfp2026_dir": str(gfp2026_dir),
            "paperlib_dir": str(paperlib_dir),
        },
        "summary": {
            "total_papers_scanned": len(paper_dirs),
            "paperlib_lean_files": plib["lean_file_count"],
            "paperlib_megatheorem_count": len(plib["megatheorems"]),
            "paperlib_axiom_module_count": len(megas_by_mod),
            "paperlib_unsharp_axiom_module_count": len(plib["unsharp_modules"]),
            "pool_a_total_count": len(pool_a),
            "pool_a_core_readme_count": pool_a_core_count,
            "pool_a_lean_extra_count": pool_a_lean_count,
            "pool_a_original_2026_count": pool_a_orig_count,
            "pool_a_older_literature_count": pool_a_older_count,
            "pool_a_excluded_famous_count": len(pool_a_excluded_famous),
            "pool_b_count": len(pool_b),
            "pool_b_unsharp_paper_count": sum(1 for x in pool_b if x["has_unsharp_axiom"]),
            "pool_b_non_famous_unsharp_count": sum(1 for x in pool_b if x["has_non_famous_unsharp_axiom"]),
            "pool_b_compact_count": sum(1 for x in pool_b if x["category"] == "compact_zero_axiom_candidate"),
            "pool_b_axiom_modules_used": len(axiom_mod_papers),
            "pool_c_total_count": len(pool_c),
            "pool_c_standalone_count": pool_c_standalone_count,
            "pool_c_partial_count": pool_c_partial_count,
            "pool_c_original_2026_count": pool_c_orig_count,
            "pool_c_older_literature_count": pool_c_older_count,
            "pool_c_universal_count": pool_c_univ_count,
            "pool_c_exact_non_asymptotic_count": pool_c_exact_count,
            "pool_c_excluded_famous_count": len(pool_c_excluded_famous),
            "pool_c_resolved_skipped_decls": pool_c_resolved_skipped,
            "pool_d_total_count": len(pool_d),
            "pool_d_excluded_famous_count": len(pool_d_excluded_famous),
            "paperlib_non_famous_unsharp_megatheorem_count": len(unsharp_megatheorems),
            "overlap_a_and_b_count": len(overlap_keys),
            "overlap_keys": overlap_keys,
        },
        "paperlib_unsharp_modules": plib["unsharp_modules"],
        "paperlib_unsharp_megatheorems": unsharp_megatheorems,
        "pool_b_axiom_modules_summary": axiom_modules_summary,
        "pool_a": pool_a,
        "pool_b": pool_b,
        "pool_c": pool_c,
        "pool_d": pool_d,
        "pool_a_excluded_famous": pool_a_excluded_famous,
        "pool_c_excluded_famous": pool_c_excluded_famous,
        "pool_d_excluded_famous": pool_d_excluded_famous,
    }


def _print_summary(data: dict[str, Any], top_a: int, top_b: int, top_c: int = 25, top_d: int = 20) -> None:
    s = data["summary"]
    print(f"=== Google formal-papers-2026 Target Filter ({data['duration_sec']}s) ===")
    print(f"Scanned papers          : {s['total_papers_scanned']}")
    print(
        f"PaperLib megatheorems   : {s['paperlib_megatheorem_count']} across "
        f"{s['paperlib_axiom_module_count']} modules ({s['paperlib_unsharp_axiom_module_count']} sharp=False)"
    )
    print(
        f"Pool A (Conditional Hyp): {s['pool_a_total_count']} total "
        f"({s['pool_a_core_readme_count']} Core README + {s['pool_a_lean_extra_count']} Lean-only; "
        f"{s['pool_a_original_2026_count']} original-2026 vs {s['pool_a_older_literature_count']} older-lit; "
        f"excluded {s['pool_a_excluded_famous_count']} famous open problems)"
    )
    print(
        f"Pool B (PaperLib Axioms): {s['pool_b_count']} papers across "
        f"{s['pool_b_axiom_modules_used']} used axiom modules "
        f"({s['pool_b_non_famous_unsharp_count']} non-GRH sharp=False, "
        f"{s['pool_b_unsharp_paper_count']} total sharp=False, "
        f"{s['pool_b_compact_count']} compact <=3k LOC)"
    )
    skipped_c = s.get("pool_c_resolved_skipped_decls", {})
    print(
        f"Pool C (Standalone Open): {s['pool_c_total_count']} papers outside Pool A "
        f"({s['pool_c_standalone_count']} purely-standalone + {s['pool_c_partial_count']} partial-case; "
        f"{s['pool_c_original_2026_count']} original-2026 vs {s['pool_c_older_literature_count']} older-lit; "
        f"{s['pool_c_universal_count']} universal; excluded {s['pool_c_excluded_famous_count']} famous; "
        f"skipped resolved decls: {skipped_c})"
    )
    print(
        f"Pool D (README Open)    : {s.get('pool_d_total_count', 0)} papers outside Pool A & C "
        f"(excluded {s.get('pool_d_excluded_famous_count', 0)} famous)"
    )
    print(f"Overlap (A ∩ B)         : {s['overlap_a_and_b_count']} {s['overlap_keys']}")

    print(f"\n--- Pool A Top {min(top_a, len(data['pool_a']))} (Ranked by Discrete/Computable Testability) ---")
    for idx, item in enumerate(data["pool_a"][:top_a], start=1):
        hyps = ", ".join(h["name"] for h in item["hypotheses"][:2]) or "(README-only)"
        tier_tag = "[CORE]" if item["tier"] == "readme_conditional" else "[LEAN]"
        nov_tag = (
            "[2026]"
            if item.get("conjecture_novelty") == "original_2026"
            else ("[OLD ]" if item.get("conjecture_novelty") == "older_literature" else "[----]")
        )
        done_tag = " [IN-REPO]" if item["already_in_repo"] else ""
        print(
            f"  A{idx:02d}. {item['paper_key']:12s} {tier_tag}{nov_tag} | score={item['computable_score']:5.1f} | "
            f"LOC={item['lean_lines']:5d} ({item['lean_file_count']:2d}f){done_tag} | {hyps}"
        )
        print(f"       title: {item['title'][:96]}")

    print(f"\n--- Pool B Top {min(top_b, len(data['pool_b']))} (Non-GRH sharp=False First, Then Compact Size) ---")
    for idx, item in enumerate(data["pool_b"][:top_b], start=1):
        mods = ", ".join(m.removeprefix("PaperLib.") for m in item["transitive_axiom_modules"][:2])
        unsharp_tag = (
            " [SHARP=FALSE]"
            if item["has_non_famous_unsharp_axiom"]
            else (" [SHARP=FALSE/GRH]" if item["has_unsharp_axiom"] else "")
        )
        print(
            f"  B{idx:02d}. {item['paper_key']:12s} | {item['category']:28s} | "
            f"LOC={item['lean_lines']:5d} ({item['lean_file_count']:2d}f) | "
            f"axS={item['max_axiom_computable_score']:4.1f}{unsharp_tag} | {mods}"
        )
        print(f"       title: {item['title'][:96]}")

    pool_c = data.get("pool_c", [])
    if top_c > 0 and pool_c:
        print(f"\n--- Pool C Top {min(top_c, len(pool_c))} (Standalone Unproved & Unrefuted Open Conjectures Outside Pool A) ---")
        for idx, item in enumerate(pool_c[:top_c], start=1):
            conjs = ", ".join(c["name"] for c in item["open_conjectures"][:2])
            bucket_tag = "[OPEN]" if item["resolution_bucket"] == "open_standalone" else "[PART]"
            nov_tag = (
                "[2026]"
                if item.get("conjecture_novelty") == "original_2026"
                else ("[OLD ]" if item.get("conjecture_novelty") == "older_literature" else "[----]")
            )
            univ_tag = "[EX]" if item.get("is_exact_non_asymptotic") else ("[∀ ]" if item.get("has_universal_claim") else "[  ]")
            done_tag = " [IN-REPO]" if item["already_in_repo"] else ""
            print(
                f"  C{idx:02d}. {item['paper_key']:12s} {bucket_tag}{nov_tag}{univ_tag} | "
                f"score={item['computable_score']:5.1f} | LOC={item['lean_lines']:5d} ({item['lean_file_count']:2d}f){done_tag} | {conjs}"
            )
            print(f"       title: {item['title'][:96]}")

    pool_d = data.get("pool_d", [])
    if top_d > 0 and pool_d:
        print(f"\n--- Pool D Top {min(top_d, len(pool_d))} (README-only Unformalized Open Problems Outside Pool A & C) ---")
        for idx, item in enumerate(pool_d[:top_d], start=1):
            done_tag = " [IN-REPO]" if item["already_in_repo"] else ""
            print(
                f"  D{idx:02d}. {item['paper_key']:12s} | score={item['computable_score']:5.1f} | "
                f"LOC={item['lean_lines']:5d} ({item['lean_file_count']:2d}f){done_tag}"
            )
            print(f"       title: {item['title'][:96]}")
            print(f"       note : {item['readme_open_excerpts'][0][:110]}")


def main(argv: list[str] | None = None) -> int:
    cache_root = Path(os.environ.get("XDG_CACHE_HOME") or (Path.home() / ".cache"))
    parser = argparse.ArgumentParser(
        description=(
            "Static rule-based filter extracting Pool A (Conditional Hypotheses) and "
            "Pool B (PaperLib megatheorem axioms) from Google formal-papers-2026."
        )
    )
    parser.add_argument(
        "--gfp2026-dir",
        type=Path,
        default=cache_root / "gfp2026",
        help="Path to local clone of google-deepmind/formal-papers-2026",
    )
    parser.add_argument(
        "--paperlib-dir",
        type=Path,
        default=cache_root / "gfp_main" / "PaperLib",
        help="Path to local PaperLib directory inside google-deepmind/formal-papers",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=cache_root / "google_target_queue.json",
        help="Output JSON queue path (keep outside git repo)",
    )
    parser.add_argument("--top-a", type=int, default=30, help="Number of Pool A entries to print")
    parser.add_argument("--top-b", type=int, default=25, help="Number of Pool B entries to print")
    parser.add_argument("--top-c", type=int, default=25, help="Number of Pool C entries to print")
    parser.add_argument("--top-d", type=int, default=20, help="Number of Pool D entries to print")
    args = parser.parse_args(argv)

    data = build_google_target_queues(
        gfp2026_dir=args.gfp2026_dir,
        paperlib_dir=args.paperlib_dir,
    )
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")
    _print_summary(data, top_a=args.top_a, top_b=args.top_b, top_c=args.top_c, top_d=args.top_d)
    print(f"\nWrote complete JSON queue -> {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
