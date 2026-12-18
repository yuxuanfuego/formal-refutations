# A short proof of Friedrichs angle duality

- **Paper ID**: `arxiv_2612_05052`
- **Source**: [arXiv:2612.05052v1](https://arxiv.org/abs/2612.05052v1) (`math.FA`, Heinz H. Bauschke, Amaan Khan & Walaa M. Moursi, Dec 2026, CC-BY-4.0)
- **Pipeline**: `staged` mode v0.4.1 with `MiniMax-M4` (**7/10 items proved autonomously**, including both main theorems `friedrichs_angle_duality` and `sum_closed_iff_friedrichsCos_lt_one`; `prop_1`, `lem_2`, `lem_6` completed from MiniMax-M4's best attempts via Lean 4.36 API fixes)
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, `13` declarations checked, `hygiene=OK`, standard axioms only: `Classical.choice`, `Quot.sound`, `propext`)
- **Size & Build**: `1275` lines (`56505` bytes) in `Paper/Main.lean`, pure Mathlib `v4.36.0` (zero external `PaperLib`/`TauCeti`), ~4.2s `lake build`
- **Semantic Fidelity Verdict**: `minor_notes` (non-vacuity witness: `Paper.nonvacuity_witness`)

## Summary

The paper gives a short, elementary proof of Friedrichs angle duality: for any two closed subspaces $M, N$ of a real Hilbert space $H$, the cosine of the Friedrichs angle satisfies $c(M, N) = c(M^\perp, N^\perp)$. Using the projection-norm formula (Proposition 1), a projected Cauchy–Schwarz inequality and density identity (Key Inequality), and the Banach closed-range criterion, it also establishes that $E + F$ is closed if and only if $c(E, F) < 1$ (Theorem 2).

## Formalized Results

| Item ID | Lean Declaration | Provenance | Status | Source Reference |
|---|---|---|---|---|
| `nonvac` | `Paper.nonvacuity_witness` | MiniMax-M4 (skeleton) | **proved** | Concrete real Hilbert space witness (`IsClosedSubspace`, `BoundedBelow`) |
| `lem_1` | `Paper.friedrichsCos_basic` | MiniMax-M4 (Att 5/6) | **proved** | Basic properties: $0 \le c(E,F) \le 1$ and $c(E,F) = c(F,E)$ |
| `prop_1` | `Paper.friedrichsCos_eq_sup_projection_norm` | MiniMax-M4 + 1-line API fix | **proved** | Proposition `p:easy`: $c(E,F) = \sup \{\|P_F x\| : x \in E \cap (E \cap F)^\perp, \|x\| \le 1\}$ |
| `lem_2` | `Paper.projected_orthogonal_norm_estimate` | MiniMax-M4 + API/sign fix | **proved** | Lemma `l:key` (`e:projected-estimate`): $\|P_{M^\perp} P_{N^\perp} x\| \le c(M,N) \|P_{N^\perp} x\|$ |
| `lem_3` | `Paper.closure_projected_reduced_subspace` | MiniMax-M4 (Att 6/6) | **proved** | Lemma `l:key` (`e:density`): $\overline{P_{N^\perp}(D)} = N^\perp \cap (M^\perp \cap N^\perp)^\perp$ |
| `lem_4` | `Paper.friedrichsCos_orthogonal_le` | MiniMax-M4 (Att 3/6, 92.8s) | **proved** | Lemma `l:key` (Key Inequality): $c(M^\perp, N^\perp) \le c(M, N)$ |
| `thm_1` | `Paper.friedrichs_angle_duality` | MiniMax-M4 (Att 5/6, 192.3s) | **proved** | **Theorem `t:duality`**: $c(M, N) = c(M^\perp, N^\perp)$ |
| `prop_2` | `Paper.sum_closed_iff_projected_subspace_closed` | MiniMax-M4 (Att 2/6, 166.7s) | **proved** | Proposition `p:closed`: $E + F$ closed $\iff P_{F^\perp}(E)$ closed |
| `lem_5` | `Paper.reducedProjection_properties` | MiniMax-M4 (Att 1/6, 75.0s) | **proved** | Pythagoras + injectivity/range of reduced projection $T : D \to F^\perp$ |
| `lem_6` | `Paper.isClosed_range_iff_boundedBelow` | MiniMax-M4 + namespace fix | **proved** | Closed-range criterion via Open Mapping Theorem (Banach spaces) |
| `thm_2` | `Paper.sum_closed_iff_friedrichsCos_lt_one` | MiniMax-M4 (Att 2/6, 178.1s) | **proved** | **Theorem `t:closed`**: $E + F$ closed $\iff c(E, F) < 1$ |

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper.lean
python3 ../../../scripts/audit_lean.py .
python3 ../../../scripts/validate_formalization_yaml.py formalization.yaml
```
