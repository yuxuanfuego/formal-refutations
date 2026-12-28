"""Structured prompts for MiniMax M4 targeting Lean 4 v4.36.0 + Mathlib v4.36.0 (v0.2 staged + monolithic)."""

from __future__ import annotations

import json
import re
from typing import Any

from pipeline.ingest import IngestedPaper

LEAN4_V436_SYSTEM_RULES = """You are an expert Lean 4 formalization engineer targeting Lean 4 v4.36.0 and Mathlib v4.36.0.

NON-NEGOTIABLE RULES:
1. NEVER use `admit`, `native_decide`, `bv_decide`, `decide +native`, custom `axiom`, `unsafe`, `implemented_by`, `set_option`, `import all`, `opaque`, `partial`, `@[csimp]`, `@[extern]`, `@[init]`, `initialize`, or leftover `#check`/`#print`/`#eval` commands. Never leave `sorry` in final proofs (only allowed in explicit Stage-A skeleton theorem stubs when explicitly requested).
2. Every file MUST compile with `-DwarningAsError=true` (ZERO warnings, ZERO errors).
3. Start full files with `module`, then minimal `public import ...` (for types used in public signatures) and `import ...` (for proof-only tactics/lemmas), followed by `@[expose] public section` and `namespace <LibName>`.
4. Lean 4 v4.36.0 / Mathlib v4.36.0 conventions (DO NOT use deprecated names!):
   - Use `push Not` instead of `push_neg`.
   - Use `split_ifs` or `simp only [h, ↓reduceIte]` instead of `if_pos`/`if_neg`/`dif_pos`.
   - Use `have` / `let` instead of `haveI` / `letI`.
   - Use `ENat.natCast_ne_top` / `ENat.natCast_toNat` instead of `ENat.coe_ne_top` / `ENat.coe_toNat`.
   - Use `Sym2.mk_isDiag_iff` instead of `Sym2.isDiag_iff_proj_eq`.
   - Hilbert-space projections (`Mathlib.Analysis.InnerProductSpace.Projection.Basic`): `Submodule.orthogonalProjection` is deprecated — use `K.orthogonalProjectionOnto : E →L[𝕜] K` and ambient `K.starProjection : E →L[𝕜] E` (`K.subtypeL.comp K.orthogonalProjectionOnto = K.starProjection`), with `sub_starProjection_mem_orthogonal`, `starProjection_add_starProjection_orthogonal`, `starProjection_orthogonal_val`, `starProjection_eq_self_iff`, `starProjection_norm_le`.
   - Graph theory (`Mathlib.Combinatorics.SimpleGraph.Finite`): `SimpleGraph.mem_neighborFinset` takes BOTH vertices `(G.mem_neighborFinset u v) : v ∈ G.neighborFinset u ↔ G.Adj u v`.
   - BigOperators & casts: `Nat.cast_sum`, `Int.cast_sum`, `Finset.mul_sum`, `Finset.sum_mul` live in `Mathlib.Algebra.BigOperators.Ring.Finset`; `Finset.sum_sub_distrib` / `Finset.sum_bij` live in `Mathlib.Algebra.BigOperators.Group.Finset.Basic`.
   - Filter/Topology/Analysis: inside per-item snippets without `open Filter Topology`, qualify `Filter.Tendsto`, `Filter.atTop`, `nhds`; Open Mapping Theorem is `S.isOpenMap` (`Mathlib.Analysis.Normed.Operator.Banach`); use `Measurable.of_eval` (not `measurable_pi_lambda`), `smul_apply`/`add_apply`, `Matrix.posSemidef_iff_dotProduct_mulVec` (avoid `StarOrderedRing ℝ`), and `LinearMap.mul_apply` / `mul_apply_eq_comp`.
   - Import `Mathlib.Basic.Real.Basic` (NOT deprecated `Mathlib.Data.Real.Basic`).
   - Do NOT leave unused `simp` arguments or unused variables (use `_` for unused binders).
   - **NAMING CONVENTION (REQUIRED BY `defsWithUnderscore` LINTER)**: Every `def`, `abbrev`, `structure`, `class`, and `inductive` MUST use `lowerCamelCase` or `UpperCamelCase` with **NO underscores** (e.g. `witnessDigraph`, `smallQuasiKernelClaim`, NOT `witness_digraph`). ONLY `theorem` and `lemma` declarations use `snake_case`.
   - Prefer targeted private tactic imports (`import Mathlib.Tactic.Ring`, `import Mathlib.Tactic.Linarith`, `import Mathlib.Tactic.Positivity`, `import Mathlib.Tactic.NormNum`, `import Mathlib.Tactic.FieldSimp`, `import Mathlib.Tactic.FinCases`, `import Mathlib.Tactic.Abel`, `import Mathlib.Tactic.GCongr`, `import Mathlib.Tactic.Push`) over the heavy umbrella `import Mathlib.Tactic` so builds complete in ~1.5-4s instead of loading 6,000+ modules.
   - Real-interval inequalities (`∀ a : ℝ, L ≤ a → a ≤ U → C ≤ F a`) involving `Real.exp` or rational `Real.rpow`: NEVER rely on `nlinarith` to prove degree ≥ 3 univariate polynomial/Taylor bounds over an interval, and NEVER use giant rational powers like `(1 - x / 1000) ^ 1000` or manual multi-branch `by_cases` + `norm_num` chains over subintervals (they explode rational digit sizes and `maxHeartbeats`!). Prefer monotone endpoint-constant bounding on sub-boxes via a small computable **pure-`ℕ`** (fixed denominator `S`, avoiding BOTH `ℚ` `gcd` blowup AND `ℤ` subtraction) recursive bisection checker (or grid checker) `private def checkBox (fuel : ℕ) (l u : ℕ) : Bool` + a short induction soundness lemma + `by decide` (pure kernel reduction, NEVER `native_decide`). Specifically: (i) split alternating Taylor series bounds (e.g. `Real.exp_bound'` of modest degree 5–7 on `[0, 1]`) into nonnegative `pos : ℕ` (even-power terms) and `neg : ℕ` (odd-power terms) and check `neg + rhsScaled ≤ pos` purely in `ℕ`; (ii) compare rational powers `(r / M) ^ (p / d) ≤ y / D` via exact integer powers `r ^ p * D ^ d ≤ y ^ d * M ^ p` (`Real.rpow_mul` / `pow_le_pow_left₀`); (iii) NEVER write bare-numeral dot notation like `8.factorial` — write `Nat.factorial 8` or `(8 : ℕ).factorial`.
   - Finite-domain combinatorial / graph invariants on `Fin n` (`Connected`, `minFortNumber`, `powerDomMaxObs`, neighborhood / closure / bounded-size subset checks): NEVER run `decide` directly over `Finset.powersetCard k univ`, `Finset.filter`, or `Finset.biUnion` on `Finset (Finset (Fin n))` (they blow up kernel `whnf` / `maxHeartbeats`!). Instead use the **Pure-`Nat` Bitmask + `Bool` Loop Reflection Pattern**: encode neighborhoods/subsets as plain `Nat` bitmasks (`adjMask`, `List Nat`, `&&&`, `|||`, `1 <<< v`, `Nat.testBit`), write small computable `Bool` functions on `Fin n` / `Nat`-indexed recursive `Bool` checkers over `0 ≤ a < b (< c) < n` (camelCase, NO underscores), discharge `checker = true` via `by decide` (pure kernel reduction in `< 0.2s`, NEVER `native_decide`), and bridge back to `Finset` via a short soundness lemma.
5. SEMANTIC FIDELITY:
   - Formalize definitions, hypotheses, and theorem conclusions faithfully to the source paper.
   - NEVER weaken hypotheses, drop edge cases, invent unjustified extra assumptions, or substitute toy surrogates.
   - Prefer standard Mathlib definitions whenever they exist.
   - NON-VACUITY & TOTALIZATION SAFETY: Whenever you introduce custom predicates/structures or nontrivial joint hypotheses for a main theorem, include a concrete `nonvacuity_witness` theorem proving that the joint hypotheses are satisfiable on a non-degenerate instance (never `False → P`). Guard Mathlib totalizations (`/ 0`, `Nat.sub`, `Real.log 0`, `Real.sqrt`, `sSup`/`sInf`, `deriv`, `integral_undef`) and NEVER exploit junk values in proofs or counterexamples.
"""


def _truncate_text(text: str, limit: int = 24000) -> str:
    if len(text) <= limit:
        return text
    half = limit // 2
    return text[:half] + "\n\n... [MIDDLE TRUNCATED FOR CONTEXT BUDGET] ...\n\n" + text[-half:]


def compact_context_before_slot(full_code: str, target_item_id: str) -> str:
    """Return a compact view of `full_code` up through `target_item_id`, summarizing earlier
    already-proved theorem bodies so per-lemma prompts stay small and fast even on long papers."""
    lines = full_code.splitlines()
    out: list[str] = []
    in_item: str | None = None
    item_buf: list[str] = []

    item_start_re = re.compile(r"^\s*--\s*<<ITEM:([A-Za-z0-9_.\-]+)>>\s*$")
    item_end_re = re.compile(r"^\s*--\s*<</ITEM:([A-Za-z0-9_.\-]+)>>\s*$")

    for line in lines:
        ms = item_start_re.match(line)
        if ms:
            in_item = ms.group(1)
            item_buf = [line]
            continue
        me = item_end_re.match(line)
        if me and in_item == me.group(1):
            item_buf.append(line)
            if in_item == target_item_id:
                out.extend(item_buf)
                out.append("-- ... (downstream items omitted) ...")
                break
            else:
                # Keep signature of earlier items, summarize long proof bodies
                block = "\n".join(item_buf)
                if len(item_buf) <= 14:
                    out.extend(item_buf)
                else:
                    # Emit header up to `:=` of the main theorem
                    assign_idx = block.rfind(":=")
                    if assign_idx != -1:
                        hdr = block[: assign_idx + 2]
                        out.append(hdr + " by /- already proved -/")
                        out.append(item_buf[-1])
                    else:
                        out.extend(item_buf[:10])
                        out.append("  /- ... already proved ... -/")
                        out.append(item_buf[-1])
            in_item = None
            item_buf = []
            continue
        if in_item is not None:
            item_buf.append(line)
        else:
            out.append(line)
    return "\n".join(out)


PLANNER_SYSTEM_PROMPT = """You are a fast, concise mathematical formalization planner targeting Lean 4 v4.36.0 + Mathlib v4.36.0.
Think briefly (<300 words) and immediately emit the requested JSON plan.
Do NOT work out detailed Lean tactic proofs during planning — proofs will be generated later in a dedicated per-lemma stage."""

def build_plan_messages(paper: IngestedPaper) -> list[dict[str, str]]:
    user_prompt = f"""Analyze the following mathematical paper and produce a concrete Lean 4 v4.36.0 formalization plan in STRICT JSON format.

Paper ID: {paper.paper_id}
Title: {paper.title}
Source Type: {paper.source_type}

### Extracted Outline
{paper.outline_markdown[:5000]}

### Paper Source Text
{_truncate_text(paper.raw_text, limit=18000)}

Return ONLY a JSON code block with this exact schema:
```json
{{
  "paper_title": "string",
  "paper_summary": "2-3 sentence summary of the main mathematical result",
  "mathlib_queries": ["up to 12 short Mathlib identifier or concept names to search, e.g. SimpleGraph, Nat.Prime, Finset.sum, Real.log"],
  "items": [
    {{
      "id": "def_1 or lem_1 or thm_1",
      "kind": "definition | lemma | proposition | theorem | corollary",
      "source_ref": "exact section/theorem number or quote from the paper",
      "lean_name": "proposed Lean 4 identifier (snake_case for theorems, CamelCase for types/Predicates)",
      "informal_statement": "precise mathematical statement with all hypotheses",
      "depends_on": ["ids of prerequisite items"]
    }}
  ],
  "formalization_strategy": "concise proof blueprint explaining how the main results will be proved cleanly without sorry or custom axioms"
}}
```
Keep `items` FOCUSED, MODULAR, and ATOMIC (between 4 and 15 core items: key definitions, essential helper lemmas, individual main theorems, and sharpness/corollaries).
CRITICAL ATOMICITY RULE: Give EACH distinct paper theorem or multi-case theorem family (e.g., separate theorems for `n = 2, 3, 4, 5, 7`, or independent main theorems) its OWN dedicated atomic item rather than bundling 3+ distinct proofs into one giant Stage-B slot (you may optionally add a thin wrapper item at the end that dispatches to the atomic theorems). Do NOT split trivial 2-line arithmetic steps into micro-items. Order `items` topologically from foundational definitions up to the main theorem(s)."""
    return [
        {"role": "system", "content": PLANNER_SYSTEM_PROMPT},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Stage A: Skeleton-First Prompts (v0.2) ----------------


def build_skeleton_messages(
    paper: IngestedPaper,
    plan: dict[str, Any],
    mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    plan_json = json.dumps(plan, indent=2, ensure_ascii=False)
    user_prompt = f"""Write ONLY the **typechecking Skeleton** of `{lib_name}/Main.lean` for this paper (Stage A of a two-stage pipeline: definitions + theorem signatures FIRST, proofs will be filled one-by-one in Stage B).

### Paper Metadata
- ID: `{paper.paper_id}`
- Title: {paper.title}

### Formalization Plan
```json
{plan_json}
```

### Grounded Local Mathlib v4.36.0 Search Results
{mathlib_context or "(Use only verified Mathlib v4.36.0 modules.)"}

### Paper Source Text
{_truncate_text(paper.raw_text, limit=16000)}

### STRICT Skeleton Formatting Requirements
1. Start with `module`, minimal `public import ...` (needed for definition/theorem types), `@[expose] public section`, `namespace {lib_name}`, and finish with `end {lib_name}`.
2. Write **COMPLETE, `sorry`-free definitions** (`def`, `abbrev`, `structure`, `class`, `inductive`) for all planned definitions using **`lowerCamelCase` / `UpperCamelCase` with NO underscores** (required by Mathlib's `defsWithUnderscore` linter — ONLY `theorem`/`lemma` names use `snake_case`!). NEVER put `sorry` inside a definition!
3. For EVERY planned `lemma`, `proposition`, `theorem`, and `corollary` (in topological order!), wrap EXACTLY ONE theorem/lemma per marker block (NEVER wrap `def`/`structure` blocks and NEVER put two theorems in the same `-- <<ITEM:...>>` block!) with `:= by\n  sorry` as its temporary proof stub:
```lean
-- <<ITEM:lem_1>>
/-- Exact docstring referencing the source paper. -/
theorem some_lemma (...) : ... := by
  sorry
-- <</ITEM:lem_1>>
```
4. Use the EXACT `id` from `plan.items` inside `-- <<ITEM:<id>>>` and `-- <</ITEM:<id>>>`.
5. Make sure EVERY theorem signature is mathematically TRUE and 100% semantically faithful to the paper (double-check ALL boundary/nonemptiness/positivity hypotheses such as `H.Nonempty`, `0 < n`, `0 ≤ p ≤ 1`!), and compiles cleanly under `lake env lean -Dwarn.sorry=false -DwarningAsError=true` (zero type errors, zero unused variable warnings!).
6. Do NOT think through or write actual tactic proofs yet — think briefly and emit ONLY clean definitions + `:= by\n  sorry` stubs inside each `-- <<ITEM:...>>` block!
7. Return ONLY a single fenced ```lean ... ``` code block."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_skeleton_repair_messages(
    paper: IngestedPaper,
    plan: dict[str, Any],
    current_skeleton: str,
    diagnostics_text: str,
    extra_mathlib_context: str,
    iteration: int,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    numbered = "\n".join(
        f"{idx:4d} | {line}" for idx, line in enumerate(current_skeleton.splitlines(), start=1)
    )
    user_prompt = f"""Skeleton repair iteration #{iteration} for `{lib_name}/Main.lean` (`{paper.paper_id}`: {paper.title}).

Fix EVERY type error, bad import, or warning in the skeleton WITHOUT weakening any planned theorem statement and WITHOUT removing `-- <<ITEM:...>>` markers. Keep `sorry` ONLY inside the marked theorem/lemma stubs (zero `sorry` in definitions!). **NEVER invent or guess new unverified numerical/combinatorial counterexample parameters or secondary witnesses during skeleton repair** — use ONLY witnesses already verified in the plan!

### Diagnostics
{diagnostics_text}

### Grounded Local Mathlib v4.36.0 Lookup
{extra_mathlib_context or "(No additional lookup hits.)"}

### Planned Items
```json
{json.dumps(plan.get("items", []), indent=2, ensure_ascii=False)}
```

### Current Skeleton `{lib_name}/Main.lean`
```lean
{numbered}
```

Return ONLY a single fenced ```lean ... ``` block containing the complete corrected skeleton."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Stage B: Per-Lemma Solver Prompts (v0.2) ----------------


def build_item_prove_messages(
    paper: IngestedPaper,
    plan_item: dict[str, Any] | None,
    current_file_code: str,
    item_id: str,
    decl_name: str,
    target_block: str,
    mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    compact_ctx = compact_context_before_slot(current_file_code, item_id)
    item_desc = json.dumps(plan_item, indent=2, ensure_ascii=False) if plan_item else f"Item `{item_id}` (`{decl_name}`)"
    user_prompt = f"""Prove ONLY the single target item `-- <<ITEM:{item_id}>>` (`{decl_name}`) in `{lib_name}/Main.lean` for paper `{paper.paper_id}` ({paper.title}).

### Target Item Plan
```json
{item_desc}
```

### Locked Target Declaration (DO NOT MODIFY ITS SIGNATURE!)
```lean
{target_block}
```

### Existing Context Above Target in `{lib_name}/Main.lean`
```lean
{compact_ctx}
```

### Relevant Local Mathlib v4.36.0 Hints
{mathlib_context or "(Use only verified Mathlib v4.36.0 declarations.)"}

### Relevant Paper Source Excerpt
{_truncate_text(paper.raw_text, limit=12000)}

### Output Requirements (CRITICAL)
1. Return ONLY a single fenced ```lean ... ``` snippet for `-- <<ITEM:{item_id}>>` (NOT the whole file! Do NOT include `module`, `namespace {lib_name}`, `end {lib_name}`, or `-- <<ITEM:...>>` markers).
2. If you need any extra Mathlib proof imports not yet in the file, put them at the very top of your snippet as `import Mathlib....` (they will be automatically hoisted to the file header). Prefer targeted tactic imports like `import Mathlib.Tactic.Ring` or `import Mathlib.Tactic.Linarith`.
3. You MAY add `private lemma` helper lemmas directly above `{decl_name}` inside your snippet if helpful.
4. Keep the EXACT declaration name and type signature of `{decl_name}` UNCHANGED (enforced by Signature Lock!).
5. ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`, ZERO warnings."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_item_repair_messages(
    paper: IngestedPaper,
    plan_item: dict[str, Any] | None,
    current_file_code: str,
    item_id: str,
    decl_name: str,
    locked_block: str,
    last_candidate: str,
    diagnostics_text: str,
    extra_mathlib_context: str,
    attempt: int,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    compact_ctx = compact_context_before_slot(current_file_code, item_id)
    user_prompt = f"""Repair attempt #{attempt} for single target item `-- <<ITEM:{item_id}>>` (`{decl_name}`) in `{lib_name}/Main.lean` (`{paper.paper_id}`).

Fix EVERY error/warning in your proof of `{decl_name}` WITHOUT modifying `{decl_name}`'s locked signature and WITHOUT using `sorry`, `admit`, `native_decide`, or custom `axiom`.

### Locked Signature of `{decl_name}` (MUST STAY IDENTICAL)
```lean
{locked_block}
```

### Diagnostics from Previous Attempt
{diagnostics_text}

### Local Mathlib v4.36.0 Lookup for Unknown Symbols / Modules
{extra_mathlib_context or "(No additional lookup hits.)"}

### Previous Candidate Snippet for `{item_id}`
```lean
{last_candidate}
```

### Context Above Target in `{lib_name}/Main.lean`
```lean
{compact_ctx}
```

Return ONLY a single fenced ```lean ... ``` snippet containing optional hoisted `import Mathlib....` lines, optional `private lemma` helpers, and the exact locked `{decl_name}` with a complete, warning-free proof."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Monolithic Prompts (v0.1 compat & whole-file repair) ----------------


def build_generate_messages(
    paper: IngestedPaper,
    plan: dict[str, Any],
    mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    plan_json = json.dumps(plan, indent=2, ensure_ascii=False)
    user_prompt = f"""Write the complete, self-contained, `sorry`-free Lean 4 v4.36.0 file `{lib_name}/Main.lean` formalizing this paper.

### Paper Metadata
- ID: `{paper.paper_id}`
- Title: {paper.title}

### Formalization Plan
```json
{plan_json}
```

### Grounded Local Mathlib v4.36.0 Search Results
{mathlib_context or "(Use only standard Mathlib v4.36.0 modules you are certain exist.)"}

### Paper Source Text
{_truncate_text(paper.raw_text, limit=18000)}

### Output Requirements
1. Return ONLY a single fenced ```lean ... ``` code block containing the complete `{lib_name}/Main.lean`.
2. Start with `module`, followed by `public import ...` and `import ...`, then `@[expose] public section`, then `namespace {lib_name}`, and finish with `end {lib_name}`.
3. Include every planned definition, helper lemma, and main theorem/corollary with clean `/-- ... -/` docstrings referencing the source paper.
   - OFFICIAL LEAN LINTER COMPLIANCE (`Batteries.Tactic.Lint`): Every `def`, `structure`, `class`, AND every individual field inside a `structure`/`class` MUST have a `/-- ... -/` docstring (`docBlame`); all `def` names MUST use `lowerCamelCase` or `UpperCamelCase` with NO underscores (`defsWithUnderscore`; theorems/lemmas use `snake_case`); omit unused parameters/typeclass instances (`unusedArguments`).
4. ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`, ZERO warnings.
5. Keep the file clean, idiomatic, and concise (prefer short direct Mathlib proofs over verbose boilerplate)."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_repair_messages(
    paper: IngestedPaper,
    plan: dict[str, Any],
    current_code: str,
    diagnostics_text: str,
    extra_mathlib_context: str,
    iteration: int,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    numbered = "\n".join(
        f"{idx:4d} | {line}" for idx, line in enumerate(current_code.splitlines(), start=1)
    )
    user_prompt = f"""Repair iteration #{iteration} for `{lib_name}/Main.lean` (paper `{paper.paper_id}`: {paper.title}).

The previous code failed compilation or compliance checks. Fix EVERY error and warning WITHOUT weakening any theorem statement, WITHOUT dropping theorems from the plan, and WITHOUT introducing `sorry`, `admit`, `native_decide`, or custom `axiom`.

### Compiler / Compliance Diagnostics
{diagnostics_text}

### Grounded Local Mathlib v4.36.0 Lookup for Unknown Symbols / Modules
{extra_mathlib_context or "(No additional lookup hits.)"}

### Formalization Plan (Keep All Planned Main Results Faithful!)
```json
{json.dumps(plan.get("items", []), indent=2, ensure_ascii=False)}
```

### Current `{lib_name}/Main.lean` (Line-Numbered)
```lean
{numbered}
```

Return ONLY a single fenced ```lean ... ``` block containing the complete, corrected `{lib_name}/Main.lean`."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- Semantic Alignment Audit ----------------


def build_alignment_messages(
    paper: IngestedPaper,
    compiled_code: str,
    axiom_results: dict[str, list[str]],
    *,
    is_skeleton: bool = False,
) -> list[dict[str, str]]:
    decls_list = (
        "\n".join(f"- `{k}` (axioms: {v or ['(none)']})" for k, v in sorted(axiom_results.items()))
        if axiom_results
        else "(Skeleton stage: checking definitions and theorem signatures before proving.)"
    )
    stage_note = (
        "NOTE: This is a **Pre-Proof Skeleton Audit**. `sorry` placeholders inside theorem bodies are expected at this stage — focus strictly on whether every DEFINITION, HYPOTHESIS, and THEOREM CONCLUSION matches the source paper faithfully."
        if is_skeleton
        else "Inspect EVERY main definition, hypothesis, and conclusion carefully. Flag any discrepancy honestly (e.g., if an extra hypothesis was added, a boundary case omitted, or a definition simplified)."
    )
    user_prompt = f"""Perform a strict **Semantic Alignment & Fidelity Audit** comparing the source paper against the compiled Lean 4 code.

{stage_note}

### Paper Title
{paper.title}

### Paper Source Text
{_truncate_text(paper.raw_text, limit=14000)}

### Verified Lean 4 Declarations
{decls_list}

### Lean 4 Code (`Paper/Main.lean`)
```lean
{compiled_code}
```

Return ONLY a JSON code block with this exact schema:
```json
{{
  "overall_verdict": "aligned | minor_notes | misaligned",
  "nonvacuity_checked": "verified | missing_witness | not_applicable",
  "junk_value_risk": "none | detected",
  "summary": "2-3 sentence fidelity assessment",
  "entries": [
    {{
      "paper_item": "e.g. Theorem 1 / Definition 2",
      "paper_quote": "short exact statement from paper",
      "lean_declaration": "exact Lean declaration name",
      "hypotheses_match": "exact | stronger | weaker",
      "conclusion_match": "exact | stronger | weaker",
      "status": "aligned | minor_note | gap",
      "notes": "concise technical verification note"
    }}
  ],
  "formalization_notes": ["bullet list of any subtleties, conventions, or discrepancies"]
}}
```"""
    return [
        {
            "role": "system",
            "content": "You are a strict, concise formal verification reviewer auditing Lean 4 formalizations against source mathematical papers. Be completely honest and precise. Keep internal reasoning brief (<500 words) and emit the requested JSON block promptly.",
        },
        {"role": "user", "content": user_prompt},
    ]


def build_item_restart_messages(
    paper: IngestedPaper,
    plan_item: dict[str, Any] | None,
    current_file_code: str,
    item_id: str,
    decl_name: str,
    locked_block: str,
    failed_attempts_summary: str,
    extra_mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Fresh Strategy Reset prompt triggered after repeated repairs stall on a single item."""
    compact_ctx = compact_context_before_slot(current_file_code, item_id)
    item_desc = (
        json.dumps(plan_item, indent=2, ensure_ascii=False)
        if plan_item
        else f"Item `{item_id}` (`{decl_name}`)"
    )
    user_prompt = f"""FRESH STRATEGY RESET for target item `-- <<ITEM:{item_id}>>` (`{decl_name}`) in `{lib_name}/Main.lean` (`{paper.paper_id}`).

Earlier repair attempts got stuck on a dead-end proof approach. DO NOT patch the previous broken proof — step back, rethink the proof structure from scratch, and choose a CLEANER, SIMPLER strategy (for example, factor out 1-3 small `private lemma` helpers directly above `{decl_name}`, switch induction / algebraic decomposition, or use simpler Mathlib lemmas).

### Target Item Plan
```json
{item_desc}
```

### Locked Target Declaration (DO NOT MODIFY ITS SIGNATURE!)
```lean
{locked_block}
```

### Pitfalls / Errors From Previous Dead-End Attempts (AVOID THESE!)
{failed_attempts_summary}

### Local Mathlib v4.36.0 Hints
{extra_mathlib_context or "(Use only verified Mathlib v4.36.0 declarations.)"}

### Existing Context Above Target in `{lib_name}/Main.lean`
```lean
{compact_ctx}
```

### Relevant Source Excerpt
{_truncate_text(paper.raw_text, limit=10000)}

### Output Requirements
1. Return ONLY a single fenced ```lean ... ``` snippet for `-- <<ITEM:{item_id}>>` (NO `module`, NO `namespace`, NO `-- <<ITEM:...>>` markers).
2. Optional `import Mathlib....` lines may appear at the very top of the snippet (auto-hoisted).
3. You are encouraged to add small `private lemma` helpers above `{decl_name}` to keep each proof step short and modular.
4. Keep the EXACT declaration name and signature of `{decl_name}` UNCHANGED.
5. ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`, ZERO warnings."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_strict_polish_messages(
    paper: IngestedPaper,
    current_code: str,
    diagnostics_text: str,
    extra_mathlib_context: str,
    locked_signatures: list[tuple[str, str]],
    attempt: int,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Stage C strict-mode polish prompt for fixing lingering `-DwarningAsError=true` diagnostics
    without altering ANY locked public theorem signature."""
    numbered = "\n".join(
        f"{idx:4d} | {line}" for idx, line in enumerate(current_code.splitlines(), start=1)
    )
    sig_list = "\n".join(f"- `{name}`" for name, _ in locked_signatures)
    user_prompt = f"""Stage C Strict-Mode Polish #{attempt} for `{lib_name}/Main.lean` (`{paper.paper_id}`).

All items already passed individual checks, but final strict `lake build` / `lake env lean -DwarningAsError=true` reported remaining warnings or errors. Fix EVERY diagnostic with minimal surgical edits.

### Strict Diagnostics
{diagnostics_text}

### Local Mathlib Lookup
{extra_mathlib_context or "(No additional lookup hits.)"}

### Locked Public Declarations (DO NOT RENAME OR ALTER ANY OF THEIR TYPE SIGNATURES!)
{sig_list or "(Preserve all public theorem/lemma signatures verbatim.)"}

### Current `{lib_name}/Main.lean` (Line-Numbered)
```lean
{numbered}
```

Return ONLY a single fenced ```lean ... ``` block containing the complete, warning-free `{lib_name}/Main.lean` with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`, and ALL locked theorem signatures preserved."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- v0.5 Sub-Lemma Auto-Decomposition Prompts ----------------


def build_item_decompose_messages(
    paper: IngestedPaper,
    plan_item: dict[str, Any] | None,
    current_file_code: str,
    item_id: str,
    decl_name: str,
    locked_block: str,
    failed_attempts_summary: str,
    extra_mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Decompose a long/stalled/truncated item into 2-4 small `private lemma` helper subgoals
    that can be proved one by one and reassembled into the locked main theorem."""
    compact_ctx = compact_context_before_slot(current_file_code, item_id)
    item_desc = (
        json.dumps(plan_item, indent=2, ensure_ascii=False)
        if plan_item
        else f"Item `{item_id}` (`{decl_name}`)"
    )
    user_prompt = f"""AUTOMATIC SUB-LEMMA DECOMPOSITION for stalled/long target item `-- <<ITEM:{item_id}>>` (`{decl_name}`) in `{lib_name}/Main.lean` (`{paper.paper_id}`).

Direct monolithic proof attempts for `{decl_name}` stalled or truncated. Do NOT write one giant monolithic proof!
Instead, DECOMPOSE `{decl_name}` into **2 to 6 small, clean, independent `private lemma` helper subgoals** directly above `{decl_name}`, and write a SHORT proof skeleton of `{decl_name}` combining those helpers. When proving a tight analytic interval inequality or finite combinatorial bound, you MAY define pure computable `private def` checker functions (camelCase, NO underscores, e.g. `private def boxOk ... : Bool`) directly above the `-- <<SUB:...>>` stubs, then split the proof cleanly into: (a) elementary analytic/Taylor bounds, (b) checker soundness (`boxOk ... = true → ...`), and (c) a 1-line `by decide` certificate + interval/finite coverage.

### Target Item Plan
```json
{item_desc}
```

### Locked Target Declaration (DO NOT MODIFY ITS SIGNATURE!)
```lean
{locked_block}
```

### Why Direct Attempts Failed / Truncated
{failed_attempts_summary}

### Local Mathlib v4.36.0 Hints (Dynamic Index)
{extra_mathlib_context or "(Use only verified Mathlib v4.36.0 declarations.)"}

### Existing Context Above Target in `{lib_name}/Main.lean`
```lean
{compact_ctx}
```

### Relevant Paper Source Excerpt
{_truncate_text(paper.raw_text, limit=10000)}

### Output Requirements (CRITICAL)
1. Return ONLY a single fenced ```lean ... ``` snippet for `-- <<ITEM:{item_id}>>` (NO `module`, NO `namespace`, NO `-- <<ITEM:...>>` markers).
2. Optional `import Mathlib....` lines may appear at the top (auto-hoisted as private imports).
3. Wrap EACH `private lemma` helper stub in explicit sub-markers:
   ```lean
   -- <<SUB:sub_1>>
   private lemma <unique_helper_name_1> ... : ... := by
     sorry
   -- <</SUB:sub_1>>
   ```
   Make sure helper names are prefixed with `{item_id}_` to avoid colliding with earlier `private lemma`s!
4. Follow the helpers with the EXACT locked `{decl_name}` declaration. Either prove `{decl_name}` concisely using those helpers (preferred!) OR wrap `{decl_name}` in `-- <<SUB:sub_main>> ... := by sorry ... -- <</SUB:sub_main>>` so it is proved immediately after the helpers.
5. Every helper statement MUST be mathematically TRUE, strictly weaker/simpler than `{decl_name}`, and typecheck cleanly in Lean 4 v4.36.0 with `-Dwarn.sorry=false -DwarningAsError=true`.
6. Keep the skeleton lightweight and instantaneous to typecheck: NEVER place heavy `by decide` computations directly in the skeleton (wrap any computational evaluation lemma in `-- <<SUB:...>> ... := by sorry -- <</SUB:...>>`), and write `NNReal` explicitly instead of `ℝ≥0`."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_sublemma_decompose_messages(
    paper: IngestedPaper,
    file_code_with_decomp: str,
    item_id: str,
    sub_id: str,
    sub_decl_name: str,
    sub_block: str,
    failed_attempts_summary: str,
    extra_mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Decompose a stalled/long `-- <<SUB:...>>` sub-lemma into 2-5 tiny independent child
    `private lemma` helpers (depth-2 recursive decomposition) while preserving sibling proofs."""
    compact_ctx = compact_context_before_slot(file_code_with_decomp, item_id)
    user_prompt = f"""DEPTH-2 SUB-LEMMA DECOMPOSITION for stalled/long sub-lemma `-- <<SUB:{sub_id}>>` (`{sub_decl_name}`) inside item `{item_id}` of `{lib_name}/Main.lean` (`{paper.paper_id}`).

Direct proof attempts for `{sub_decl_name}` stalled or became too long (>150 lines / truncated). Do NOT write another giant monolithic proof!
Instead, DECOMPOSE `{sub_decl_name}` into **2 to 5 tiny, self-contained `private lemma` helper subgoals** (each targetable in 15-50 lines) placed directly above `{sub_decl_name}`, plus any small `private def` / `private noncomputable def` definitions needed (camelCase, NO underscores), followed by a SHORT proof of `{sub_decl_name}` combining those helpers.

### Locked Target Sub-Lemma (DO NOT MODIFY ITS NAME OR SIGNATURE!)
```lean
{sub_block}
```

### Why Direct Attempts on `{sub_decl_name}` Stalled / Truncated
{failed_attempts_summary}

### Local Mathlib v4.36.0 Hints (Dynamic Index)
{extra_mathlib_context or "(Use only verified Mathlib v4.36.0 declarations.)"}

### Current File & Already-Proved Sibling Context
```lean
{compact_ctx}
```

### Output Requirements (CRITICAL)
1. Return ONLY a single fenced ```lean ... ``` snippet replacing `-- <<SUB:{sub_id}>>` (NO `module`, NO `namespace`, NO `-- <<ITEM:...>>` markers).
2. Optional `import Mathlib....` lines may appear at the top (auto-hoisted as private imports).
3. Wrap EACH child `private lemma` helper stub in explicit sub-markers:
   ```lean
   -- <<SUB:c1>>
   private lemma {sub_decl_name}_step1 ... : ... := by
     sorry
   -- <</SUB:c1>>
   ```
   Prefix EVERY helper name with `{sub_decl_name}_` to avoid colliding with sibling helpers!
4. End the snippet with the EXACT locked `{sub_decl_name}` declaration. Either prove `{sub_decl_name}` concisely from the helpers (preferred) OR wrap `{sub_decl_name}` in `-- <<SUB:main>> ... := by sorry -- <</SUB:main>>` so it is proved right after the helpers.
5. Every helper statement MUST be mathematically TRUE, strictly simpler than `{sub_decl_name}`, and typecheck cleanly in Lean 4 v4.36.0 with `-Dwarn.sorry=false -DwarningAsError=true`.
6. Keep the skeleton lightweight and instantaneous to typecheck (no heavy `by decide` in the skeleton; write `NNReal` explicitly instead of `ℝ≥0`)."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_sublemma_prove_messages(
    paper: IngestedPaper,
    file_code_with_decomp: str,
    item_id: str,
    sub_id: str,
    sub_decl_name: str,
    sub_block: str,
    extra_mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Prove a single decomposed `-- <<SUB:...>>` helper sub-lemma."""
    compact_ctx = compact_context_before_slot(file_code_with_decomp, item_id)
    user_prompt = f"""Prove ONLY the single decomposed sub-lemma `-- <<SUB:{sub_id}>>` (`{sub_decl_name}`) inside item `{item_id}` of `{lib_name}/Main.lean` (`{paper.paper_id}`).

### Locked Sub-Lemma Declaration (DO NOT MODIFY ITS SIGNATURE!)
```lean
{sub_block}
```

### Current File & Sibling Helper Context
```lean
{compact_ctx}
```

### Local Mathlib v4.36.0 Hints
{extra_mathlib_context or "(Use only verified Mathlib v4.36.0 declarations.)"}

### Output Requirements
1. Return ONLY a single fenced ```lean ... ``` snippet for `-- <<SUB:{sub_id}>>` (NO `module`, NO `namespace`, NO `-- <<SUB:...>>` or `-- <<ITEM:...>>` markers).
2. Optional `import Mathlib....` lines at top will be auto-hoisted as private imports.
3. Keep the EXACT declaration name and signature of `{sub_decl_name}` UNCHANGED.
4. Keep the proof short, direct, and warning-free (`0 sorry`, `0 admit`, `0 native_decide`, `0 custom axiom`)."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_sublemma_repair_messages(
    paper: IngestedPaper,
    file_code_with_decomp: str,
    item_id: str,
    sub_id: str,
    sub_decl_name: str,
    sub_block: str,
    last_candidate: str,
    diagnostics_text: str,
    extra_mathlib_context: str,
    attempt: int,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Repair a single failing decomposed sub-lemma."""
    compact_ctx = compact_context_before_slot(file_code_with_decomp, item_id)
    user_prompt = f"""Repair attempt #{attempt} for decomposed sub-lemma `-- <<SUB:{sub_id}>>` (`{sub_decl_name}`) in `{lib_name}/Main.lean` (`{paper.paper_id}`).

### Locked Sub-Lemma Signature (MUST STAY IDENTICAL)
```lean
{sub_block}
```

### Diagnostics
{diagnostics_text}

### Local Mathlib v4.36.0 Lookup (Dynamic Index)
{extra_mathlib_context or "(No additional lookup hits.)"}

### Previous Candidate Snippet
```lean
{last_candidate}
```

### Context
```lean
{compact_ctx}
```

Return ONLY a single fenced ```lean ... ``` snippet with optional top `import Mathlib....` lines and the exact locked `{sub_decl_name}` with a complete, warning-free, `sorry`-free proof."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- v0.5 Multi-File Modular Generation Prompts ----------------


def build_modular_defs_skeleton_messages(
    paper: IngestedPaper,
    plan: dict[str, Any],
    def_items: list[dict[str, Any]],
    mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Generate `{lib_name}/Defs.lean` containing all shared definitions, structures, predicates,
    and a concrete `nonvacuity_witness` theorem (0 `sorry`)."""
    user_prompt = f"""Generate the foundational definitions module `{lib_name}/Defs.lean` for paper `{paper.paper_id}` ({paper.title}) in a multi-file modular Lean 4 v4.36.0 project (aligned with Google `formal-papers` structure: `{lib_name}/Defs.lean` -> `{lib_name}/Lemmas.lean` -> `{lib_name}/Main.lean`).

### Paper Summary
{plan.get("paper_summary", "")}

### Definitions Planned for `{lib_name}/Defs.lean`
```json
{json.dumps(def_items, indent=2, ensure_ascii=False)}
```

### Full Paper Plan (for downstream compatibility)
```json
{json.dumps(plan.get("items", []), indent=2, ensure_ascii=False)}
```

### Grounded Local Mathlib v4.36.0 Declarations
{mathlib_context or "(Use only verified Mathlib v4.36.0 imports and declarations.)"}

### Paper Source Text
{_truncate_text(paper.raw_text, limit=18000)}

### Output Requirements
1. Return ONLY a single fenced ```lean ... ``` block for `{lib_name}/Defs.lean`.
2. Start with `module`, minimal `public import Mathlib....`, `@[expose] public section`, `namespace {lib_name}`, and finish with `end {lib_name}`.
3. Implement ALL definitions/structures/predicates (including EVERY field of every `structure`/`class`) with `/-- ... -/` docstrings, use `lowerCamelCase`/`UpperCamelCase` without underscores for `def` names, avoid unused parameters/instances (official `runLinter` compliance), AND include a `sorry`-free `theorem nonvacuity_witness` instantiating the custom predicates/structures on a concrete non-degenerate object.
4. ZERO `sorry` in `{lib_name}/Defs.lean`, ZERO warnings under `-DwarningAsError=true`."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_modular_section_skeleton_messages(
    paper: IngestedPaper,
    plan: dict[str, Any],
    module_short_name: str,
    upstream_modules: list[str],
    upstream_signatures_code: str,
    assigned_items: list[dict[str, Any]],
    mathlib_context: str,
    lib_name: str = "Paper",
) -> list[dict[str, str]]:
    """Generate `{lib_name}/{module_short_name}.lean` (e.g., `Lemmas.lean` or `Main.lean`)
    importing upstream compiled modules and marking each assigned theorem/lemma with `-- <<ITEM:id>>`."""
    up_imports = "\n".join(f"public import {m}" for m in upstream_modules)
    user_prompt = f"""Generate the Lean 4 v4.36.0 module skeleton `{lib_name}/{module_short_name}.lean` for paper `{paper.paper_id}` ({paper.title}).

### Upstream Already-Compiled Modules (MUST be imported via `public import`)
```lean
{up_imports}
```

### Available Definitions & Upstream Signatures
```lean
{upstream_signatures_code}
```

### Items Assigned to `{lib_name}/{module_short_name}.lean`
```json
{json.dumps(assigned_items, indent=2, ensure_ascii=False)}
```

### Grounded Local Mathlib v4.36.0 Declarations
{mathlib_context or "(Use only verified Mathlib v4.36.0 imports.)"}

### Paper Source Text
{_truncate_text(paper.raw_text, limit=16000)}

### Output Requirements (CRITICAL)
1. Return ONLY a single fenced ```lean ... ``` block for `{lib_name}/{module_short_name}.lean`.
2. Start with `module`, followed by `{up_imports}` plus any needed `public import Mathlib....`, then `@[expose] public section`, `namespace {lib_name}`, and finish with `end {lib_name}`.
3. Do NOT redefine any definitions from upstream modules!
4. Wrap EVERY assigned theorem/lemma/proposition/corollary stub in exact item markers:
   ```lean
   -- <<ITEM:<item_id>>>
   theorem <lean_name> ... : ... := by
     sorry
   -- <</ITEM:<item_id>>>
   ```
5. Every signature must be faithful to the paper and typecheck cleanly with `-Dwarn.sorry=false -DwarningAsError=true`."""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


# ---------------- v0.5 Blind Back-Translation Audit ("无原论文盲测反译") ----------------


def strip_lean_for_blind_backtranslation(lean_code: str) -> str:
    """Strip ALL docstrings, comments, and proof bodies from Lean 4 code so the blind
    back-translator sees ONLY pure formal definitions and theorem type signatures
    (preventing comment-copying leakage from the source paper)."""
    # Strip comments (`-- ...`, `/- ... -/`, `/-- ... -/`) while preserving string literals and types.
    out: list[str] = []
    i = 0
    n = len(lean_code)
    block_depth = 0
    in_string = False
    while i < n:
        ch = lean_code[i]
        nxt = lean_code[i + 1] if i + 1 < n else ""
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and lean_code[i] != "\n":
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
            continue
        out.append(ch)
        i += 1

    no_comments = "".join(out)

    # Keep imports, namespaces, structures, inductives, defs/abbrevs, and ONLY signatures of theorems/lemmas
    # (hide proof bodies after `:= by` so the blind informalizer judges ONLY the formal statement!).
    lines = no_comments.splitlines()
    kept: list[str] = []
    skipping_proof = False
    decl_head_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|public)\s+)*"
        r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance|namespace|section|end|variable|open|import|public import|module)\b"
    )
    thm_head_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|public)\s+)*(?:theorem|lemma)\b"
    )
    private_thm_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*private\s+(?:noncomputable\s+)?(?:theorem|lemma)\b"
    )
    in_thm_sig = False
    skipping_private_thm = False

    for line in lines:
        s = line.strip()
        if not s:
            if not skipping_proof and not skipping_private_thm:
                if kept and kept[-1] != "":
                    kept.append("")
            continue

        if decl_head_re.match(line):
            skipping_proof = False
            skipping_private_thm = False
            in_thm_sig = False
            if private_thm_re.match(line):
                skipping_private_thm = True
                continue
            if thm_head_re.match(line):
                in_thm_sig = True

        if skipping_private_thm or skipping_proof:
            continue

        if in_thm_sig:
            idx_by = line.find(":= by")
            idx_assign = line.find(":=")
            if idx_by != -1:
                kept.append(line[:idx_by].rstrip() + " := <proof omitted>")
                skipping_proof = True
                in_thm_sig = False
                continue
            elif idx_assign != -1:
                kept.append(line[:idx_assign].rstrip() + " := <proof omitted>")
                skipping_proof = True
                in_thm_sig = False
                continue

        kept.append(line)

    return "\n".join(kept).strip()


def build_blind_backtranslation_messages(
    stripped_lean_code: str,
) -> list[dict[str, str]]:
    """Step 1 of Blind Back-Translation ("无原论文盲测反译"):
    Give the LLM ONLY the comment-free, proof-omitted Lean 4 definitions and theorem signatures
    (NO paper text, NO paper title, NO docstrings!) so it must reconstruct the exact mathematical
    meaning purely from the Lean types."""
    user_prompt = f"""BLIND FORMAL-TO-INFORMAL BACK-TRANSLATION (Stage 1 of 2).

You are given ONLY bare Lean 4 definitions and theorem type signatures — with ALL comments, docstrings, proof bodies, and source paper context REMOVED.

Translate EVERY public definition and EVERY public theorem/lemma back into crystal-clear, precise mathematical English strictly faithful to what the Lean types ACTUALLY assert (do NOT guess what you think the author "probably meant"!).

For EACH declaration, explicitly state:
1. All quantifiers, ambient types, and typeclasses (e.g., `Fintype`, `NonUnitalRing`, `Real`, `Nat`, `NormedField`).
2. Every hypothesis verbatim — explicitly flag if a hypothesis looks unusually strong, restricted, or potentially vacuous/unsatisfiable.
3. The exact conclusion — explicitly flag any potential totalization edge cases (`/ 0`, `Nat.sub`, `sSup`/`sInf` of empty sets, `n = 0` or `n = 1` edge cases).

### Bare Lean 4 Signatures
```lean
{stripped_lean_code}
```

Return ONLY a JSON code block with this exact schema:
```json
{{
  "definitions": [
    {{
      "lean_name": "exact Lean definition name",
      "mathematical_meaning": "precise natural-language mathematical definition strictly from Lean",
      "edge_cases_or_caveats": "any edge cases, totalizations, or implicit restrictions"
    }}
  ],
  "theorems": [
    {{
      "lean_name": "exact Lean theorem/lemma name",
      "ambient_assumptions": "all typeclasses and ambient variables",
      "hypotheses_plain": "exact mathematical hypotheses",
      "conclusion_plain": "exact mathematical conclusion",
      "suspicious_weakening_or_vacuity": "none | description of any potential vacuity, extra assumption, or weakened conclusion"
    }}
  ]
}}
```"""
    return [
        {
            "role": "system",
            "content": "You are an adversarial formal verification auditor performing a BLIND back-translation of Lean 4 code into mathematics. Judge ONLY what is literally encoded in the Lean types — never assume intended meaning. Keep internal reasoning concise (<500 words) and output the JSON block cleanly.",
        },
        {"role": "user", "content": user_prompt},
    ]


def build_blind_comparison_messages(
    paper: IngestedPaper,
    blind_backtranslation: dict[str, Any],
    axiom_results: dict[str, list[str]],
) -> list[dict[str, str]]:
    """Step 2 of Blind Back-Translation: compare the blind mathematical reconstruction against
    the actual source paper to catch misformalizations ("偷换命题") objectively."""
    decls_list = (
        "\n".join(f"- `{k}` (axioms: {v or ['(none)']})" for k, v in sorted(axiom_results.items()))
        if axiom_results
        else "(Skeleton stage: axioms not yet checked.)"
    )
    user_prompt = f"""BLIND BACK-TRANSLATION MISFORMALIZATION AUDIT (Stage 2 of 2).

Below is a **BLIND mathematical back-translation** produced by an auditor who saw ONLY the comment-free Lean 4 theorem signatures (WITHOUT seeing the source paper).
Compare this blind back-translation ruthlessly against the **ACTUAL SOURCE PAPER** below to detect any misformalization ("偷换命题"):
- Silently strengthened or invented hypotheses?
- Weakened conclusions or dropped edge cases (`n = 0`, `n = 1`, negative/nonunital/infinite cases)?
- Toy surrogates or altered definitions?
- Vacuous hypotheses (`False -> P`) or totalization junk-value shortcuts?
- Missing main theorems from the paper?

### Paper Title
{paper.title}

### Original Source Paper Text
{_truncate_text(paper.raw_text, limit=14000)}

### Verified Lean 4 Declarations & Axioms
{decls_list}

### Blind Back-Translation (Reconstructed Purely From Lean 4 Types)
```json
{json.dumps(blind_backtranslation, indent=2, ensure_ascii=False)}
```

Return ONLY a JSON code block with this exact schema:
```json
{{
  "overall_verdict": "aligned | minor_notes | misaligned",
  "misformalization_detected": false,
  "nonvacuity_checked": "verified | missing_witness | not_applicable",
  "junk_value_risk": "none | detected",
  "summary": "2-3 sentence honest verdict comparing the blind back-translation against the paper",
  "discrepancies": [
    {{
      "paper_item": "e.g. Theorem 1 / Definition 2",
      "lean_declaration": "exact Lean declaration name",
      "severity": "none | minor | major_misformalization",
      "paper_claim": "what the original paper claims",
      "blind_lean_meaning": "what the Lean signature actually says per blind back-translation",
      "explanation": "exact gap or confirmation of equivalence"
    }}
  ],
  "entries": [
    {{
      "paper_item": "e.g. Theorem 1",
      "paper_quote": "short quote from source paper",
      "lean_declaration": "exact Lean declaration name",
      "hypotheses_match": "exact | stronger | weaker",
      "conclusion_match": "exact | stronger | weaker",
      "status": "aligned | minor_note | gap",
      "notes": "concise technical note"
    }}
  ],
  "formalization_notes": ["concise bullet list of verified equivalences or discrepancies"]
}}
```"""
    return [
        {
            "role": "system",
            "content": "You are a strict formal verification judge comparing a blind Lean-to-math back-translation against the original research paper to detect misformalizations. Be completely honest and uncompromising. Keep internal reasoning brief (<500 words) and emit the JSON block cleanly.",
        },
        {"role": "user", "content": user_prompt},
    ]
