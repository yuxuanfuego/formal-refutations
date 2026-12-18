# Refutation of the Section 4 Conjecture & $\beta$-Best Threshold in `arXiv:2601.19775v1`

- **Paper ID**: `arxiv_2601_19775`
- **Source Paper**: Beth Bjorkman, Sean English, and Johnathan Koch, *"Cost-Benefit Analysis for PMU Placement in Power Grids"*, [`arXiv:2601.19775v1`](https://arxiv.org/abs/2601.19775v1) (Jan 2026, CC BY 4.0)
- **Toolchain**: `leanprover/lean4:v4.36.0` + pure Mathlib `v4.36.0` (`-DwarningAsError=true`, zero external `PaperLib` / `TauCeti` dependencies)
- **Compliance Audit**: **PASS** (`0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings, `59` declarations checked, `hygiene=OK`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
- **Official Lean Linter**: **PASS** (`15` linters, `0` issues)

---

## Summary of Breakthrough Discovery

In Section 4 of `arXiv:2601.19775v1`, Bjorkman, English, and Koch formulate an open conjecture on power domination in graphs with large minimum fort number ($\underline{f}(G) \ge 4$): that every marginal observance step satisfies $\mathrm{MObs}(G; i) \ge 4$ for $1 \le i \le \gamma_P(G)$, and deduce a conditional $\beta$-best threshold guaranteeing that every minimum power dominating set is $\beta$-best whenever
$$\beta \ge \max\!\left(\frac{1}{4} - \frac{\underline{f}(G) - 4}{4\big(\underline{f}(G) + 4\gamma_P(G) - 8\big)},\;\; \frac{\gamma_P(G)}{|V(G)|}\right).$$

In `google-deepmind/formal-papers-2026/arxiv/2601.19775`, Google DeepMind formalized this conjecture as an explicit unproved hypothesis `SimpleGraph.LargeMinFortMarginalObsConjecture : Prop` (`PaperLib/Combinatorics/PowerDomination/Forts.lean:541`) and proved two conditional theorems in `Papers/arxiv_2601_19775/SquareGridBounds.lean`:
- `largeMinFortMarginalObsConjecture_four_le_marginalObs`
- `section_4_conditional_isBetaBest`

**Rather than blindly conditioning on an unproved premise**, our first-principles verification constructs an explicit **24-vertex connected simple graph counterexample `G24`** (minimum degree $\delta(G_{24}) = 4$) and proves directly in the Lean 4 kernel:

1. **Refutation of Unproved Premise $A$ (`not_largeMinFortMarginalObsConjecture`)**:
   `¬ LargeMinFortMarginalObsConjecture` — despite $\underline{f}(G_{24}) = 6 \ge 4$ and $\gamma_P(G_{24}) = 3$, the second marginal observance step drops to
   $$\mathrm{MObs}(G_{24}; 2) = \mathrm{maxObs}(G_{24}; 2) - \mathrm{maxObs}(G_{24}; 1) = 18 - 15 = 3 < 4.$$
2. **Vacuity of Both Google Conditional Theorems (`google_conditional_marginalObs_vacuous`, `google_conditional_section4_betaBest_vacuous`)**:
   Because `LargeMinFortMarginalObsConjecture` is provably false, both of Google's conditional Section 4 theorems in `SquareGridBounds.lean` are vacuously true (`False → ...`).
3. **Refutation of the Downstream Section 4 $\beta$-Best Threshold Itself (`not_section_4_beta_threshold_unconditional`, `google_not_unconditional_section4_betaBest`)**:
   Even if the conjecture is bypassed, the downstream Section 4 $\beta$-best threshold formula itself is **false** on `G24` (even restricted to connected graphs with $\delta(G) \ge 4$, $\underline{f}(G) \ge 4$, $\gamma_P(G) \ge 2$):
   - Section 4 threshold on `G24`:
     $$\max\!\left(\frac{1}{4} - \frac{6 - 4}{4(6 + 4 \cdot 3 - 8)},\;\; \frac{3}{24}\right) = \max\!\left(\frac{1}{5},\; \frac{1}{8}\right) = \frac{1}{5}.$$
   - Yet for every $\beta \in [1/5, 2/9)$ — in particular at the exact threshold $\beta = 1/5$ — placing a single PMU at the hub $\{0\}$ yields
     $$C(G_{24}; \{0\}, 1/5) = 1 + \frac{1}{5}(24 - 15) = \frac{14}{5} = 2.8 < 3 = C(G_{24}; S, 1/5)$$
     for **every** minimum power dominating set $S$ ($|S| = 3$, e.g., $S = \{0, 1, 2\}$). Hence **no** minimum power dominating set of `G24` is $\beta$-best!

---

## Construction & Certified Invariants of `G24`

`G24 : SimpleGraph (Fin 24)` (`Hub + AG(2, 3) + 2 parallel-class guards`, 24 vertices, 56 edges):
- **Vertex `0`**: hub $s$ adjacent to all 12 lines (`1..12`) and both guards (`22, 23`) — degree 14.
- **Vertices `1..12`**: the 12 lines of the affine plane $\mathrm{AG}(2, 3)$, organized into 4 parallel classes (`{1,2,3}`, `{4,5,6}`, `{7,8,9}`, `{10,11,12}`), each adjacent to its 3 points in `{13..21}` — degrees 5 (`1..6`) and 4 (`7..12`).
- **Vertices `13..21`**: the 9 points of $\mathrm{AG}(2, 3)$, each lying on 4 lines — degree 4.
- **Vertices `22, 23`**: parallel-class guards $t_0$ (adjacent to `0, 1, 2, 3`) and $t_1$ (adjacent to `0, 4, 5, 6`) — degree 4. These two guards eliminate all 36 size-5 line forts of `Hub + AG(2, 3)`, lifting $\underline{f}$ from $5$ to $6$ while preserving $\mathrm{MObs}(G_{24}; 2) = 3$.

| Invariant | Exact Value | Lean 4 Kernel Theorem |
|---|---:|---|
| Order $|V(G_{24})|$ | `24` | `Fintype.card_fin 24` |
| Connectedness | Connected (radius $\le 2$) | `Paper.PMU.G24_connected` |
| Minimum degree $\delta(G_{24})$ | `4` (attained at vertex `7`) | `Paper.PMU.G24_four_le_degree`, `G24_degree_seven` |
| Minimum fort number $\underline{f}(G_{24})$ | `6` (witness `{0,13,14,15,22,23}`) | `Paper.PMU.G24_minFortNumber_eq_six` |
| Maximum observance $\mathrm{maxObs}(G_{24}; k)$ | `[0, 15, 18, 24]` | `G24_powerDomMaxObs_{one,two,three}_eq` |
| Power domination number $\gamma_P(G_{24})$ | `3` (witness `{0,1,2}` in 1 ZF step) | `Paper.PMU.G24_powerDomNumber_eq_three` |
| Marginal observance $\mathrm{MObs}(G_{24}; 2)$ | `3` (`< 4`) | `Paper.PMU.G24_marginalObs_two_eq_three` |
| Section 4 $\beta$-best threshold | `1/5` | `Paper.PMU.G24_section_4_beta_threshold_eq` |
| Counterexample cost at $\beta = 1/5$ | `C({0}) = 2.8 < 3 = C(S)` | `Paper.PMU.G24_not_isBetaBest_at_section_4_threshold` |

---

## Module Structure

- [`Paper/Defs.lean`](Paper/Defs.lean): Pure-Mathlib definitions (`setClosedNeighborSet`, `ZeroForces`, `zeroForcingStep`, `zeroForcingClosure`, `powerDomStep`, `powerDomClosure`, `IsPowerDominatingSet`, `powerDomNumber`, `IsFort`, `minFortNumber`, `powerDomMaxObs`, `marginalObs`, `pmuCost`, `IsBetaBest`, `LargeMinFortMarginalObsConjecture`) and Fort Barrier Theorem (`ncard_powerDomClosure_add_le_of_isFort`).
- [`Paper/CounterexampleG24.lean`](Paper/CounterexampleG24.lean): Explicit construction of `G24` and pure-kernel proofs (zero `native_decide`) of all exact invariants using proof-carrying fort covers (`cover1Forts`, `cover2Forts`) and a structural case split with depth-$\le 12$ kernel verification (`forAllSubsetsLe`) for $\underline{f}(G_{24}) = 6$.
- [`Paper/Main.lean`](Paper/Main.lean): Main refutation theorems (`not_largeMinFortMarginalObsConjecture`, `section_4_conditional_hypothesis_vacuous`, `G24_not_isBetaBest_at_section_4_threshold`, `not_section_4_beta_threshold_unconditional`).
- [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean): Verbatim mirrors of Google DeepMind's `PaperLib` and `Papers.arxiv_2601_19775` specifications (`GoogleSpec.*`), 12 definitional equality bridges (`rfl` / `Iff.rfl`), and kernel-checked refutation/vacuity theorems directly under Google's exact signatures.

## Verification

```bash
cd papers/formal_papers_2026/open_conjectures/arxiv_2601_19775 && lake exe cache get && lake build
cd ../../../.. && python3 scripts/audit_lean.py papers/formal_papers_2026/open_conjectures/arxiv_2601_19775
python3 scripts/validate_formalization_yaml.py papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/formalization.yaml
```
