"""Specialized prompts for TLMC Proven/Disproved exploration, triage, formalization,
deliverables generation (verify.py, proof.tex), and bilingual reviewer-grade verdict audit."""

from __future__ import annotations

import json
from typing import Any

from pipeline.ingest import IngestedPaper
from pipeline.prompts import LEAN4_V436_SYSTEM_RULES, PLANNER_SYSTEM_PROMPT, _truncate_text
from pipeline.tlmc_ingest import TLMCConjecture


# ---------------- Stage 1: Exploration & Verdict Triage ----------------


def build_tlmc_explore_messages(
    conj: TLMCConjecture,
    *,
    forced_verdict: str | None = None,
) -> list[dict[str, str]]:
    hint = (
        f"The user has requested focusing on verdict `{forced_verdict}`. "
        f"Design the script to verify concrete cases / witnesses supporting `{forced_verdict}` and also sanity-check boundary edge cases."
        if forced_verdict
        else "Following best practice, FIRST search aggressively for small or boundary counterexamples (`Disproved`), AND test canonical positive instances (`Proven`) so the execution output gives strong empirical evidence either way."
    )
    user_prompt = f"""Write a fast, self-contained Python 3 exploration script (`explore.py`) to investigate TLMC Conjecture `{conj.conjecture_id}`.

{conj.bilingual_block()}

### Goal
{hint}

### Requirements
1. Use ONLY the Python 3 standard library (`math`, `fractions`, `itertools`, `random`, etc.) — do NOT assume third-party packages are installed.
2. Finish in under 10 seconds with deterministic output (fixed random seed if any).
3. Use exact arithmetic (`int`, `fractions.Fraction`) wherever possible to avoid floating-point false positives.
4. Print a clear structured summary at the end:
   - What small/boundary instances were tested
   - Whether any counterexample was found (print explicit witness parameters if so!)
   - What quantitative pattern / sharpness / proof structure was observed
5. Return ONLY a single fenced ```python ... ``` code block."""
    return [
        {
            "role": "system",
            "content": "You are a fast, concise mathematical programmer writing a short Python 3 probe (<80 lines). Think VERY briefly (<200 words) and immediately emit the ```python ... ``` block. Do NOT work out formal proofs in your thoughts.",
        },
        {"role": "user", "content": user_prompt},
    ]


def build_tlmc_explore_repair_messages(
    conj: TLMCConjecture,
    last_script: str,
    error_output: str,
) -> list[dict[str, str]]:
    user_prompt = f"""The previous Python exploration script for TLMC Conjecture `{conj.conjecture_id}` failed with an error or timeout.

### Conjecture
{conj.bilingual_block()}

### Error / Output
```
{error_output[:4000]}
```

### Previous Script
```python
{last_script[:8000]}
```

Fix the bug so the script runs cleanly in < 10 seconds using ONLY Python standard library modules. Return ONLY a single fenced ```python ... ``` block."""
    return [
        {
            "role": "system",
            "content": "You fix Python 3 scripts concisely. Think briefly (<150 words) and immediately emit the fixed ```python ... ``` block.",
        },
        {"role": "user", "content": user_prompt},
    ]


def build_tlmc_triage_plan_messages(
    conj: TLMCConjecture,
    explore_code: str,
    explore_output: str,
    *,
    forced_verdict: str | None = None,
) -> list[dict[str, str]]:
    verdict_instr = (
        f'You MUST set `"verdict": "{forced_verdict}"` (explicitly requested by caller), unless mathematically impossible in which case explain why in `"triage_rationale"`.'
        if forced_verdict
        else 'Decide strictly between `"Proven"` (statement is genuinely TRUE) and `"Disproved"` (statement is FALSE with a rigorous counterexample), based on BOTH mathematical analysis and the computational evidence.'
    )
    user_prompt = f"""Analyze TLMC Conjecture `{conj.conjecture_id}` using BOTH its English and Chinese statements plus the real Python exploration results below, and output a STRICT JSON verdict & Lean 4 v4.36.0 formalization plan.

{conj.bilingual_block()}

### Exploration Script Output
```
{explore_output[:6000]}
```

### Exploration Script (Reference)
```python
{explore_code[:4000]}
```

### Instructions
1. {verdict_instr}
2. Ensure 100% **Bilingual Semantic Fidelity**: the Lean 4 main theorem MUST faithfully capture BOTH the English AND Chinese formulations.
   - If `"Disproved"`: prove the exact negation (or explicit counterexample satisfying EVERY premise of the conjecture while violating its conclusion). NEVER attack a strawman or omit a premise.
   - If `"Proven"`: prove the canonical theorem in full natural generality (no artificial extra hypotheses, no toy specializations). Optionally include a sharpness/tightness theorem if natural and short.
3. Plan **2 to 7 concise, cleanly ordered items** in a dependency DAG (`items`), keeping the total proof clean and modular so each item compiles fast in Lean 4 v4.36.0 + Mathlib v4.36.0.
4. Provide 4-10 short `mathlib_queries` to ground real Mathlib v4.36.0 declarations.

Return ONLY a JSON code block matching this exact schema:
```json
{{
  "conjecture_id": "{conj.conjecture_id}",
  "verdict": "Proven | Disproved",
  "confidence": "high | medium | low",
  "short_title": "concise mathematical title (e.g. Alon-Furedi Nonzero Point Theorem)",
  "triage_rationale": "2-4 sentences explaining why Proven or Disproved, citing exact evidence",
  "mathematical_statement": "precise mathematical formulation of the main theorem or counterexample",
  "formalization_strategy": "concrete Lean 4 + Mathlib v4.36.0 proof strategy",
  "mathlib_queries": ["query1", "query2"],
  "items": [
    {{
      "id": "lemma_1",
      "kind": "lemma | proposition | theorem | corollary",
      "lean_name": "helper_name",
      "statement_summary": "concise statement",
      "depends_on": []
    }}
  ]
}}
```"""
    return [
        {"role": "system", "content": PLANNER_SYSTEM_PROMPT},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Stage 2: TLMC Skeleton Prompt ----------------


def build_tlmc_skeleton_messages(
    paper: IngestedPaper,
    plan: dict[str, Any],
    mathlib_context: str,
    lib_name: str = "Solution",
) -> list[dict[str, str]]:
    verdict = str(plan.get("verdict") or "Proven")
    plan_json = json.dumps(plan, indent=2, ensure_ascii=False)
    verdict_rules = (
        "- Because the verdict is **Disproved**, the main theorem MUST explicitly construct/prove a counterexample satisfying EVERY hypothesis of the conjecture while violating its conclusion (or prove the exact negation `¬ (...)`).\n"
        "- NEVER introduce an extra hypothesis that makes the negation vacuous or easier."
        if verdict.lower().startswith("dis")
        else "- Because the verdict is **Proven**, the main theorem MUST state the full general theorem over genuine Mathlib objects (not hardcoded small numbers or toy surrogates).\n"
        "- NEVER sneak in extra unjustified restrictions that weaken the conjecture."
    )
    user_prompt = f"""Write ONLY the Stage-A **Skeleton** of `{lib_name}/Main.lean` for TLMC Conjecture (`{paper.title}`, Verdict: **{verdict}**).

### Formalization Plan
```json
{plan_json}
```

### Grounded Local Mathlib v4.36.0 Declarations
{mathlib_context or "(Use only standard, verified Mathlib v4.36.0 imports and declarations.)"}

### Bilingual Conjecture & Strategy
{_truncate_text(paper.raw_text, limit=12000)}

### Verdict-Specific Fidelity Rules
{verdict_rules}

### Strict Skeleton Output Requirements
1. Start with `module`, minimal `public import ...` (ONLY modules whose types appear in public signatures), private `import ...` (only what definitions need), `@[expose] public section`, and `namespace {lib_name}` ... `end {lib_name}`.
2. Include all necessary definitions and helper structures/functions with complete bodies (NO `sorry` inside `def` / `structure` / `abbrev`!).
3. Wrap EVERY planned `lemma` / `proposition` / `theorem` / `corollary` in EXPLICIT item markers with a `sorry` proof stub:
```lean
-- <<ITEM:item_id>>
theorem my_main_theorem ... := by
  sorry
-- <</ITEM:item_id>>
```
4. Place EXACTLY ONE main theorem/lemma inside each `-- <<ITEM:...>>` block.
5. Do NOT write proofs yet — just typechecking definitions and exact theorem signatures.
6. Ensure ZERO warnings under `-Dwarn.sorry=false -Dlinter.unusedVariables=false -DwarningAsError=true` (do NOT prefix theorem hypothesis names with `_` — keep clean mathematical names like `hf`, `hA`).

Return ONLY a single fenced ```lean ... ``` code block."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Stage 2 & 3: Bilingual TLMC Proven/Disproved Reviewer Audit ----------------


def build_tlmc_verdict_alignment_messages(
    conj: TLMCConjecture,
    declared_verdict: str,
    lean_code: str,
    axiom_results: dict[str, list[str]],
    *,
    verify_output: str = "",
    is_skeleton: bool = False,
) -> list[dict[str, str]]:
    decls_list = (
        "\n".join(f"- `{k}` (axioms: {v or ['(none)']})" for k, v in sorted(axiom_results.items()))
        if axiom_results
        else "(Pre-proof Skeleton Audit: `sorry` bodies are expected; check definitions, hypotheses, conclusions, and verdict direction!)"
    )
    stage_note = (
        "This is a **Pre-Proof Skeleton Verdict Audit**. `sorry` inside theorem bodies is expected right now. Focus strictly on whether the definitions and theorem signatures faithfully prove (for `Proven`) or genuinely refute (for `Disproved`) BOTH the English and Chinese conjecture statements."
        if is_skeleton
        else "This is a **Final TLMC Reviewer Verdict Audit**. Inspect the complete compiled Lean 4 proof and independent script output as a strict competition reviewer deciding whether to MERGE or REJECT this PR."
    )
    verify_block = (
        f"### Independent `verify.py` Output\n```\n{verify_output[:3000]}\n```\n"
        if verify_output.strip()
        else ""
    )
    user_prompt = f"""Audit this TLMC submission (`{conj.conjecture_id}`) claiming verdict **`{declared_verdict}`** against the official bilingual conjecture statement.

{stage_note}

### Official Bilingual Conjecture (`conjectures/{conj.conjecture_id}.md`)
{conj.bilingual_block()}

### Declared Verdict
`{declared_verdict}`

### Verified Lean 4 Declarations
{decls_list}

{verify_block}
### Lean 4 Code (`lean/Solution/Main.lean`)
```lean
{_truncate_text(lean_code, limit=22000)}
```

### Strict Reviewer Checklist
1. **Verdict Fidelity (`Proven` vs `Disproved`)**:
   - If `Proven`: Does the Lean code genuinely prove the conjecture's claim in full natural generality without sneaking in unjustified extra hypotheses or trivializing the conclusion?
   - If `Disproved`: Does the Lean code genuinely refute the conjecture by proving a concrete counterexample (or exact negation) that satisfies EVERY premise of the conjecture while violating its conclusion?
2. **Bilingual Fidelity**: Check BOTH the English statement AND the Chinese statement separately. Flag any semantic mismatch.
3. **Anti-Vacuity & Anti-Junk-Value**: Verify there are NO vacuous hypotheses (check whether custom predicates/structures have a non-degenerate witness), NO reliance on Mathlib totalization junk values (`div_zero`, `Real.log 0 = 0`, `Nat.sub` truncation, `integral_undef`, `sSup ∅ = 0`), NO hidden `set_option`/`opaque`/`sorry`/fake definitions, and genuine Mathlib objects.

Return ONLY a JSON code block with this exact schema:
```json
{{
  "detected_verdict": "Proven | Disproved | Unclear",
  "verdict_consistent": true,
  "overall_verdict": "aligned | minor_notes | misaligned",
  "english_aligned": "aligned | minor_notes | misaligned",
  "chinese_aligned": "aligned | minor_notes | misaligned",
  "nonvacuity_checked": "verified | missing_witness | not_applicable",
  "junk_value_risk": "none | detected",
  "reviewer_risk": "low | medium | high",
  "summary": "2-3 sentence strict reviewer judgment",
  "blocking_issues": [],
  "entries": [
    {{
      "paper_item": "Conjecture premise / conclusion / counterexample",
      "paper_quote": "short exact quote from official statement",
      "lean_declaration": "exact Lean declaration name",
      "hypotheses_match": "exact | stronger | weaker",
      "conclusion_match": "exact | stronger | weaker",
      "status": "aligned | minor_note | gap",
      "notes": "concise technical verification note"
    }}
  ],
  "formalization_notes": []
}}
```"""
    return [
        {
            "role": "system",
            "content": "You are a strict, concise referee for The Last Math Competition (TLMC) auditing Lean 4 Proven/Disproved submissions against bilingual official statements. Think concisely (<500 words) and immediately emit the requested JSON block; never rubber-stamp a misaligned theorem or strawman counterexample.",
        },
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Stage 3: Deliverables (verify.py & proof.tex) ----------------


def build_tlmc_verify_script_messages(
    conj: TLMCConjecture,
    verdict: str,
    lean_code: str,
    explore_code: str,
    explore_output: str,
) -> list[dict[str, str]]:
    user_prompt = f"""Write a clean, standalone, publication-grade Python 3 verification script `verify.py` for our verified TLMC submission (`{conj.conjecture_id}`, Verdict: **{verdict}**).

{conj.bilingual_block()}

### Verified Lean 4 Code (Excerpt)
```lean
{_truncate_text(lean_code, limit=12000)}
```

### Earlier Exploration Reference
```python
{explore_code[:4000]}
```
Output:
```
{explore_output[:2000]}
```

### Requirements
1. Use ONLY Python 3 standard library (`math`, `fractions`, `itertools`, etc.).
2. Perform exact, assertion-checked verification (every check uses `assert`) corresponding directly to the proved Lean 4 theorems / counterexamples.
3. Run fast (< 5 seconds), deterministic, printing concise readable tables and ending with `ALL COMPUTATIONAL CHECKS PASSED.`
4. Return ONLY a single fenced ```python ... ``` code block."""
    return [
        {
            "role": "system",
            "content": "You write concise, assertion-checked Python 3 verification scripts (<120 lines). Think briefly (<200 words) and immediately emit the ```python ... ``` block.",
        },
        {"role": "user", "content": user_prompt},
    ]


def build_tlmc_latex_messages(
    conj: TLMCConjecture,
    verdict: str,
    short_title: str,
    lean_code: str,
    axiom_results: dict[str, list[str]],
    verify_output: str,
    alignment: dict[str, Any] | None,
    github_id: str,
) -> list[dict[str, str]]:
    verb = "Proof" if verdict.lower().startswith("prov") else "Disproof"
    decls = ", ".join(sorted(axiom_results.keys()))
    align_json = json.dumps(alignment or {}, indent=2, ensure_ascii=False)[:4000]
    user_prompt = f"""Write a clean, publication-grade LaTeX document `proof.tex` for TLMC Conjecture `{conj.conjecture_id}` ({verb}: {short_title}).

{conj.bilingual_block()}

### Verdict
`{verdict}` (Author: `{github_id}`)

### Verified Lean 4 Declarations (`lean/Solution/Main.lean`)
{decls}

```lean
{_truncate_text(lean_code, limit=14000)}
```

### Independent `verify.py` Output
```
{verify_output[:3000]}
```

### Alignment Summary
```json
{align_json}
```

### Strict LaTeX Requirements (MUST COMPILE WITH ZERO WARNINGS UNDER `pdflatex`)
1. Use ONLY standard TeX Live packages:
   `\\documentclass[11pt]{{article}}`
   `\\usepackage[T1]{{fontenc}}`
   `\\usepackage{{amsmath,amssymb,amsthm,booktabs,geometry,array}}`
   `\\geometry{{margin=1in}}`
   DO NOT use CJK / xelatex / unicode Chinese characters inside `proof.tex` (since `pdflatex` is ASCII/T1; quote the English conjecture verbatim and summarize the companion Chinese statement in English prose).
2. Structure cleanly:
   - Title: `{verb} of Conjecture {conj.conjecture_id}` with subtitle `{short_title}`, author `{github_id}`.
   - Section 1: Official Conjecture Statement and Verdict (`{verdict}`) & Scope.
   - Section 2–3: Complete, self-contained mathematical {verb.lower()} matching the Lean 4 proof step-by-step (with explicit counterexample verification if `Disproved`, or full general proof + sharpness if `Proven`).
   - Section 4: Formalization, Independent Verification, and Semantic Alignment Table (use `\\small` and column widths summing to `<= 0.92\\textwidth` with `\\allowbreak` inside long `\\texttt{{...}}` Lean names so there are ZERO `Overfull \\hbox` warnings!).
3. Ensure ZERO `Overfull \\hbox`, ZERO `Underfull`, ZERO undefined citations/references, ZERO errors.
4. Return ONLY a single fenced ```latex ... ``` block."""
    return [
        {
            "role": "system",
            "content": "You are a concise mathematical expositor writing clean LaTeX proofs that compile with `pdflatex` with zero warnings. Think briefly (<300 words) and immediately emit the ```latex ... ``` block.",
        },
        {"role": "user", "content": user_prompt},
    ]


def build_tlmc_latex_repair_messages(
    last_tex: str,
    pdflatex_warnings_or_errors: str,
) -> list[dict[str, str]]:
    numbered = "\n".join(
        f"{idx:4d} | {line}" for idx, line in enumerate(last_tex.splitlines(), start=1)
    )
    user_prompt = f"""Fix EVERY `pdflatex` error and warning (including ALL `Overfull \\hbox` warnings!) in `proof.tex`.

### `pdflatex` Log Errors / Warnings
```
{pdflatex_warnings_or_errors[:4000]}
```

### Current `proof.tex` (Line-Numbered)
```latex
{numbered}
```

Make surgical layout/text adjustments (e.g. rephrase lines exceeding margin, insert `\\allowbreak` inside long `\\texttt{{...}}` identifiers, tighten table column widths, fix any syntax errors) WITHOUT omitting any mathematical content. Return ONLY a single fenced ```latex ... ``` block."""
    return [
        {
            "role": "system",
            "content": "You fix LaTeX warnings/errors surgically. Think briefly (<150 words) and immediately emit the corrected ```latex ... ``` block.",
        },
        {"role": "user", "content": user_prompt},
    ]
