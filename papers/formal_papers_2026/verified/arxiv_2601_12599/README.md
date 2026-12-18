# Elementary proofs of ring commutativity theorems

- **Paper ID**: `arxiv_2601_12599`
- **Authors**: Michael Kinyon, Desmond MacHale
- **Source**: `https://arxiv.org/abs/2601.12599v1` (`arXiv:2601.12599v1`, CC-BY-4.0)
- **Toolchain & Dependencies**: `leanprover/lean4:v4.36.0`, **100% pure Mathlib** (no external helper library)
- **Provenance**: v0.4 staged pipeline (`MiniMax-M4` autonomous ingestion, DAG planning, skeleton + 8/19 items proved autonomously; remaining 11/19 items completed agent-assisted after MiniMax Token Plan hit quota error `429/2056`)
- **Compliance Audit**: **PASS** (`0` `sorry`, `0` warnings under `-DwarningAsError=true`, `0` source-policy violations, `19` declarations kernel-audited with `hygiene=OK`, axioms: `Classical.choice, Quot.sound, propext`)
- **Semantic Fidelity Verdict**: `minor_notes`

## Summary

Elementary proofs of commutativity theorems for nonunital rings: n-potent rings (x^n = x) for n in {2, 3, 4, 5, 7}, the infinite family of (2^i + 2^j)-potent rings (including (2^i + 2)-potent rings such as n = 6, 10, 18, ...), and fixed-exponent Herstein rings ([x^n - x, y] = 0) for n in {2, 4, 8}.

## Semantic Alignment Report

All main theorems and supporting lemmas of Sections 2 and 3 are faithfully formalized over arbitrary nonunital rings (`NonUnitalRing R`) with non-vacuity witness `ZMod 2`. Minor scope note: in Section 3, Lemmas `Lem:even`, `Lem:NL`, and `Lem:idem` are stated for all even fixed-exponent Herstein rings (`1 < n ∧ Even n`, covering n = 2, 4, 8 and every even monomial case of condition (E)), rather than arbitrary even integer polynomials q(t^2) t^2; all main theorems (`Thm:x2=x`, `thm:x3=x`, `Thm:x4=x`, `Thm:x5=x`, `Thm:x7=x`, `Thm:xgen=x`, `Cor:x6or10=x`, `Lem:equiv`, `Thm:sq`, `Thm:fourth`, `Thm:exp8`) hold with exact hypotheses and conclusions.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Section 1–2 — Non-vacuity witness | `Paper.RingCommutativity.nonvacuity_witness` | exact | exact | **aligned** | Constructs nontrivial `ZMod 2` witnessing `IsReduced`, `IsReversible`, `NPotent R 2`, `Herstein R 2`, `IsCommutative`. |
| Lemmas `Lem:rev_idem`, `Lem:ez`, `Lem:n-1` | `Paper.RingCommutativity.idempotent_and_potent_power_central` | exact | exact | **aligned** | Proved autonomously by MiniMax-M4. |
| Lemma `Lem:buckley` (odd `(2k+1)`-potent) | `Paper.RingCommutativity.odd_potent_power_central` | exact | exact | **aligned** | Proved autonomously by MiniMax-M4. |
| Lemma `Lem:char` (even `n`-potent char 2) | `Paper.RingCommutativity.even_potent_additive_char_two` | exact | exact | **aligned** | Proved autonomously by MiniMax-M4. |
| Lemmas `Lem:ab+ba`, `Lem:x2+x`, `Lem:binom` | `Paper.RingCommutativity.centrality_and_binomial_helpers` | exact | exact | **aligned** | Proved autonomously by MiniMax-M4. |
| Lemmas `Lem:even`, `Lem:ad_squares` | `Paper.RingCommutativity.ad_power_two_pow` | minor_note | exact | **aligned** | Stated for all even Herstein exponents `1 < n ∧ Even n` (monomial family of condition `(E)`); proved autonomously by MiniMax-M4. |
| Lemmas `Lem:NL`, `Lem:idem` | `Paper.RingCommutativity.ad_square_eq_zero_or_self` | minor_note | exact | **aligned** | Stated for all even Herstein exponents `1 < n ∧ Even n`; proved autonomously by MiniMax-M4. |
| Theorems `Thm:x2=x`, `thm:x3=x`, `Thm:x4=x`, `Thm:x5=x`, `Thm:x7=x` | `Paper.RingCommutativity.small_np_potent_ring_commutative` | exact | exact | **aligned** | Decomposed into individual theorems `two_potent_ring_commutative` (MiniMax-M4) through `seven_potent_ring_commutative` plus umbrella theorem. |
| Theorem `Thm:xgen=x` & Corollary `Cor:x6or10=x` | `Paper.RingCommutativity.sum_two_powers_potent_ring_commutative` | exact | exact | **aligned** | Exact statement for `(2^i + 2^j)`-potent rings and `(2^i + 2)`-potent corollary. |
| Lemma `Lem:equiv` & Theorems `Thm:sq`, `Thm:fourth`, `Thm:exp8` | `Paper.RingCommutativity.herstein_small_exponents_commutative` | exact | exact | **aligned** | Includes `herstein_two_pow_sum_central` (`Lem:equiv`) and individual theorems for exponents 2, 4, and 8. |

## Comparison vs. `google-deepmind/formal-papers-2026`

- **Google `formal-papers-2026`** (`Gemini 4`): 3 Lean files (`~81.0 KB`), builds on `mathlib4` + `TauCeti/PaperLib`, `0 sorry`, standard axioms.
- **Ours** (`MiniMax-M4` 8/19 autonomous + agent-assisted 11/19 after MiniMax quota cap): 1 self-contained Lean file (`Paper/Main.lean`, `2,003` lines / `87.6 KB`), **100% pure Mathlib v4.36.0** (no `TauCeti`/`PaperLib`), `19` kernel-audited declarations, `hygiene=OK`, `2.4s` build time, standard axioms only.
