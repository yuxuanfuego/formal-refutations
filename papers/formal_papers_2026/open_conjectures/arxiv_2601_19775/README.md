# Refutation of the Section 4 Conjecture in `arXiv:2601.19775v1`

- **Paper ID**: `arxiv_2601_19775`
- **Source Paper**: Beth Bjorkman, Sean English, and Johnathan Koch, *"Cost-Benefit Analysis for PMU Placement in Power Grids"*, [`arXiv:2601.19775v1`](https://arxiv.org/abs/2601.19775v1) (Jan 2026, CC BY 4.0)
- **Automation**: **100% Autonomous (`MiniMax-M4`, 0 hand-written Lean proof lines)** — blind counterexample discovery (`G28`), `14/14` staged theorems in `Paper/Main.lean`, and `100%` of `Paper/BridgeCheck.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` + pure Mathlib `v4.36.0` (`-DwarningAsError=true`, zero external `PaperLib` / `TauCeti` dependencies)
- **Compliance Audit**: **PASS** (`0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings, `36` declarations checked, `hygiene=OK`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
- **Official Lean Linter**: **PASS** (`15` linters, `337` declarations, `0` issues)

---

## Summary of Discovery

In Section 4 of `arXiv:2601.19775v1`, Bjorkman, English, and Koch formulate an open conjecture on power domination in graphs with large minimum fort number ($\underline{f}(G) \ge 4$): that every marginal observance step satisfies $\mathrm{MObs}(G; i) \ge 4$ for $1 \le i \le \gamma_P(G)$, and use it to derive their conditional Section 4 $\beta$-best threshold.

In `google-deepmind/formal-papers-2026/arxiv/2601.19775`, Google DeepMind left this conjecture as an explicit unproved hypothesis `SimpleGraph.LargeMinFortMarginalObsConjecture : Prop` (`PaperLib/Combinatorics/PowerDomination/Forts.lean:541`) and proved two conditional theorems in `Papers/arxiv_2601_19775/SquareGridBounds.lean`:
- `largeMinFortMarginalObsConjecture_four_le_marginalObs`
- `section_4_conditional_isBetaBest`

**Rather than conditioning on an unproved premise**, our dual-track pipeline blindly explored finite graph families from the arXiv PDF alone (with zero access to Google's files) and autonomously discovered an explicit **28-vertex, 42-edge connected simple graph counterexample `G28`** (`Paper.witnessGraph`), then proved in the Lean 4 kernel:

1. **Counterexample invariants (`Paper/Main.lean`, `14/14` autonomous)**:
   - $\underline{f}(G_{28}) = 4$ (explicit rectangle fort `{13, 14, 16, 17}` plus exhaustive pure-kernel proof that no fort has cardinality $\le 3$);
   - $\gamma_P(G_{28}) = 3$ (the triple `{1, 2, 3}` power-dominates $G_{28}$, while $\mathrm{maxObs}(G_{28}; 2) = 22 < 28$);
   - $\mathrm{maxObs}(G_{28}; 0) = 0$, $\mathrm{maxObs}(G_{28}; 1) = 19$ (attained by `{0}`), $\mathrm{maxObs}(G_{28}; 2) = 22$ (attained by `{0, 1}`), and $\mathrm{maxObs}(G_{28}; 3) = 28$;
   - At the strictly interior step $i = 2 \le 3 = \gamma_P(G_{28})$, $\mathrm{MObs}(G_{28}; 2) = 22 - 19 = 3 < 4$, proving `Paper.premise1_counterexample : ¬ Paper.Claim`.
2. **Verbatim upstream Google/PaperLib bridge (`Paper/BridgeCheck.lean`, autonomous)**:
   - Mirrors all 13 upstream definitions (`setClosedNeighborSet`, `ZeroForces`, `zeroForcingStep`, `zeroForcingClosure`, `powerDomStep`, `powerDomClosure`, `IsPowerDominatingSet`, `powerDomNumber`, `powerDomMaxObs`, `IsFort`, `minFortNumber`, `marginalObs`, `LargeMinFortMarginalObsConjecture`) verbatim from `PaperLib` and `formal-papers-2026/arxiv/2601.19775`,
   - Proves exact correspondence between the local finite definitions and the upstream set/cardinal definitions (`powerDomClosure_eq_obs`, `isPowerDominatingSet_iff_isPowerDominating`, `isFort_iff_isFort`, `powerDomMaxObs_eq_maxObs`),
   - Proves `Paper.BridgeCheck.google_large_min_fort_marginal_obs_conjecture_false : ¬ GoogleVerbatim.LargeMinFortMarginalObsConjecture`, establishing in Lean 4's kernel that Google DeepMind's conditional Section 4 hypothesis is `False` (making both conditional Section 4 theorems vacuous `False → ...`).

---

## Construction of `G28` (`Paper.witnessGraph`)

The witness graph $G_{28}$ on `Fin 28` (`42` undirected edges) consists of:
- **Hub `0`** (degree `12`): adjacent to `1..12`.
- **Subdivided $K_{3,3}$**: bipartition `{1, 2, 3}` and `{4, 5, 6}` joined by 9 degree-2 subdivision vertices `13..21` (`13`: `1–4`, `14`: `1–5`, `15`: `1–6`, `16`: `2–4`, `17`: `2–5`, `18`: `2–6`, `19`: `3–4`, `20`: `3–5`, `21`: `3–6`).
- **Six length-3 parallel arcs from the hub to `1..6`**: `0–7–22–1`, `0–8–23–2`, `0–9–24–3`, `0–10–25–4`, `0–11–26–5`, `0–12–27–6`.

| Invariant | Exact Value | Lean 4 Kernel Theorem |
|---|---:|---|
| Order $|V(G_{28})|$ | `28` (`42` edges) | `Paper.premise1_witness_graph_valid` |
| Minimum fort number $\underline{f}(G_{28})$ | `4` (witness `{13, 14, 16, 17}`) | `Paper.premise1_minimum_fort_eq_four`, `Paper.BridgeCheck.witnessGraph_minFortNumber_eq_four` |
| Maximum observance $\mathrm{maxObs}(G_{28}; k)$ | `[0, 19, 22, 28]` | `Paper.premise1_maxObs_{zero,one_eq,two_eq}`, `Paper.premise1_left_triple_power_dominates` |
| Power domination number $\gamma_P(G_{28})$ | `3` (witness `{1, 2, 3}`) | `Paper.premise1_gammaP_eq_three`, `Paper.BridgeCheck.witnessGraph_powerDomNumber_eq_three` |
| Marginal observance $\mathrm{MObs}(G_{28}; 2)$ | `3` (`< 4`) | `Paper.premise1_marginal_two_eq_three`, `Paper.BridgeCheck.witnessGraph_marginalObs_two_eq_three` |
| Verbatim Google refutation | `¬ LargeMinFortMarginalObsConjecture` | `Paper.BridgeCheck.google_large_min_fort_marginal_obs_conjecture_false` |

---

## Module Structure

- [`Paper/Main.lean`](Paper/Main.lean) (`1,573` lines, `14/14` autonomous): Pure-Mathlib definition of `witnessGraph`, finite power domination and fort invariants, `Nat`-bitmask reflection certificates for $\mathrm{maxObs}(G_{28}; 1) = 19$, $\mathrm{maxObs}(G_{28}; 2) = 22$, and $\underline{f}(G_{28}) = 4$, and `premise1_counterexample : ¬ Claim`.
- [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean) (`535` lines, autonomous): Verbatim mirror of all 13 upstream `PaperLib` / `formal-papers-2026` definitions and kernel-checked proof of `google_large_min_fort_marginal_obs_conjecture_false`.
- [`Paper.lean`](Paper.lean): Umbrella module importing `Paper.Main` and `Paper.BridgeCheck`.

---

## Reproduction

```bash
cd papers/formal_papers_2026/open_conjectures/arxiv_2601_19775
lake build
python3 ../../../../scripts/audit_lean.py .
```
