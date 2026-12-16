# Two short proofs of incompatibility for correlation matrices

- **Paper ID**: `arxiv_2609_14610`
- **Authors**: Cedric Phillips
- **Source**: `https://arxiv.org/abs/2609.14610v1` (`arXiv:2609.14610v1`, CC-BY-4.0)
- **Toolchain & Dependencies**: `leanprover/lean4:v4.36.0`, **100% pure Mathlib** (no external helper library)
- **Provenance**: v0.4 staged pipeline (`MiniMax-M4` autonomous ingestion, DAG planning, skeleton + 1/9 items proved autonomously; remaining 8/9 items completed agent-assisted after MiniMax Token Plan hit quota error `429/2056`)
- **Compliance Audit**: **PASS** (`0` `sorry`, `0` warnings under `-DwarningAsError=true`, `0` source-policy violations, `22` declarations kernel-audited with `hygiene=OK`, axioms: `Classical.choice, Quot.sound, propext`)
- **Semantic Fidelity Verdict**: `minor_notes`

## Summary

Two short proofs of incompatibility for correlation matrices: (1) using Reznick's 11-term quartic identity on R^4 to show that the Spearman-compatible set S_d is strictly smaller than the elliptope P_d for every d >= 11; and (2) using the 6 diagonals of the regular icosahedron on R^3 together with an unconditional self-contained proof of the Devroye-Letac theorem for d <= 5 to show that S_d^F = P_d iff d <= 5 for standardized arcsine margins F.

## Semantic Alignment Report

Every lemma, quartic cubature identity, counterexample matrix, and main theorem (`lem:www`, `lem:pad`, `eq:reznick`/`eq:cub11`, `thm:11`, `eq:icos`, and `thm:arcsine`) is formalized and proved unconditionally under standard Lean axioms, including a complete from-scratch proof of the cited Devroye-Letac (2015, §4) direction (`d <= 5 -> S_d^F = P_d` for arcsine margins) via spectral rank reduction, mixture convexity, and circle rotation invariance. Minor definitional note: `S_d d` is defined directly as `S_dF uniformLaw ... d`, matching the paper's Section 1 & Section 3 identification `S_d = S_d^u`.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Section 3 — Standardized uniform law `u` on `[-√3, √3]` and `E[u^4] = 9/5` | `Paper.uniformLaw_moments` | exact | exact | **aligned** | Proved autonomously by MiniMax-M4; also supplies `standardizedLaw_nonvacuity_witness`. |
| Section 2, Lemma `lem:www` (rank-decomposition compatibility equivalence) | `Paper.rank_decomposition_compatibility_iff` | exact | exact | **aligned** | Both directions proved on the same underlying probability space via Moore-Penrose inverse `(Aᵀ A)⁻¹ Aᵀ`. |
| Section 2, Lemma `lem:pad` (block-diagonal identity padding) | `Paper.correlationMatrix_padding_incompatibility` | exact | exact | **aligned** | Shows `M ⊕ I_{d-m} ∈ P_d \ S_d^F` for every `d ≥ m`. |
| Sections 3–4 — Common quartic-identity obstruction | `Paper.quartic_identity_incompatibility` | exact | exact | **aligned** | Proved via variance nonnegativity `0 ≤ E[(‖V‖² - k)²]`. |
| Section 3, equations `eq:reznick` & `eq:cub11` | `Paper.reznick11_quartic_identity` | exact | exact | **aligned** | Verifies weights sum to 1, 11 unit vectors spanning R^4, and exact weighted quartic identity with constant `1/8`. |
| Section 3, Theorem `thm:11` (`S_d ≠ P_d` for `d ≥ 11`) | `Paper.spearman_incompatibility_of_dim_ge_eleven` | exact | exact | **aligned** | Direct consequence of `reznick11_quartic_identity`, `quartic_identity_incompatibility`, and `correlationMatrix_padding_incompatibility`. |
| Section 4 — Standardized arcsine law `√2 cos Θ` and `E[F^4] = 3/2` | `Paper.arcsineLaw_moments` | exact | exact | **aligned** | Proves probability measure, support on `[-√2, √2]`, mean 0, variance 1, and fourth moment `3/2`. |
| Section 4, equation `eq:icos` (6 icosahedron diagonals) | `Paper.icosahedron_quartic_identity` | exact | exact | **aligned** | Verifies norms `φ + 2`, unit normalization, spanning of R^3, and quartic constant `6/5`. |
| Section 4, Theorem `thm:arcsine` (`S_d^F = P_d ↔ d ≤ 5`) | `Paper.arcsine_compatibility_iff_dim_le_five` | exact | exact | **aligned** | Both directions proved unconditionally from scratch (including self-contained Devroye-Letac `d ≤ 5` via spectral rank reduction + mixture convexity + circle shift invariance). |

## Comparison vs. `google-deepmind/formal-papers-2026`

- **Google `formal-papers-2026`** (`Gemini 4`): 3 Lean files (`~91.2 KB`), builds on `mathlib4` + `TauCeti`, `0 sorry`, standard axioms, proves both directions unconditionally.
- **Ours** (`MiniMax-M4` Stage A semantic repair + `def_1` autonomous + agent-assisted 8/9 after MiniMax quota cap): 1 self-contained Lean file (`Paper/Main.lean`, `2,470` lines / `122.9 KB`), **100% pure Mathlib v4.36.0** (no `TauCeti`), `22` kernel-audited declarations, `hygiene=OK`, `9.4s` build time, standard axioms only, including full from-scratch proof of Devroye-Letac `d ≤ 5`.
