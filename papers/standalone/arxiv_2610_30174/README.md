# An elementary proof of a tight $\Delta+1$ bound for the additive chromatic number

- **Paper ID**: `arxiv_2610_30174`
- **Source**: [arXiv:2610.30174v1](https://arxiv.org/abs/2610.30174v1) (`math.CO`, Alex Koutsoutis & Joseph Koutsoutis, CC-BY-4.0)
- **Pipeline**: `staged` mode v0.4.1 with `MiniMax-M4` (6/7 items proved autonomously; `lem_1` completed after adding missing top-level `Mathlib.Tactic.Ring` & `Mathlib.Algebra.BigOperators.Ring.Finset` imports + bonus universal termination theorem `reversalReachable_steps_le`)
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings under `-DwarningAsError=true`, `18` declarations checked, `hygiene=OK`, standard axioms only: `Classical.choice`, `Quot.sound`, `propext`)
- **Size & Build**: `845` lines (`35776` bytes) in `Paper/Main.lean`, pure Mathlib `v4.36.0` (zero external `PaperLib`/`TauCeti`), ~1.9s `lake build`
- **Semantic Fidelity Verdict**: `minor_notes` (non-vacuity witness: `Paper.AdditiveChromatic.nonvacuity_witness`)

## Summary

The paper proves that every finite simple graph $G$ admits an additive coloring with labels in $\{1, \dots, \Delta(G)+1\}$, and more strongly allows each vertex $v$ to pick a label in any prescribed degree interval $\{a_v, \dots, a_v + d(v)\}$ for positive integers $a_v$. The proof minimizes an orientation potential $\Phi(D) = \sum_{\{x,y\}\in E(G)} f_D(x) f_D(y)$ where $f_D(v) = a_v + d_D^+(v)$. Reversing an arc $u \to v$ changes the potential by $S_f(v) - S_f(u) - 1$, proving both the existence of an additive coloring and that repeatedly reversing equal-neighbor-sum arcs terminates in at most $|E(G)|((\Delta(G)+1)^2 - 1)$ steps. Tightness is established via $\eta(K_{\Delta+1}) = \Delta + 1$.

## Formalized Results

| Item ID | Lean Declaration | Provenance | Status | Source Reference |
|---|---|---|---|---|
| `nonvac` | `AdditiveChromatic.nonvacuity_witness` | MiniMax-M4 (skeleton) | **proved** | Concrete $K_2$ witness (`a = 1`, `Orientation`, `AdditiveColoring`) |
| `lem_1` | `AdditiveChromatic.reverse_potential_sub` | MiniMax-M4 + agent-assisted | **proved** | Equations (1)–(4): $\Phi(D') - \Phi(D) = S_f(v) - S_f(u) - 1$ |
| `lem_2` | `AdditiveChromatic.exists_minimizer_arc_neighborSum_ineq` | MiniMax-M4 (Att 2/6, 210.5s) | **proved** | Potential minimizer satisfies $S_f(v) \ge S_f(u) + 1$ on every arc |
| `thm_1` | `AdditiveChromatic.exists_additive_coloring_in_degree_intervals` | MiniMax-M4 (Att 1/6, 16.7s) | **proved** | Theorem 1 (interval form): $f(v) \in \{a_v, \dots, a_v + d(v)\}$ |
| `thm_2` | `AdditiveChromatic.additiveChromaticNumber_le_maximumDegree_succ` | MiniMax-M4 (Att 1/6, 11.5s) | **proved** | Theorem 1 consequence: $\eta(G) \le \Delta(G) + 1$ |
| `lem_3` | `AdditiveChromatic.unit_base_potential_bounds` | MiniMax-M4 (Att 2/6, 114.5s) | **proved** | Corollary bounds: $|E(G)| \le \Phi(D) \le |E(G)|(\Delta(G)+1)^2$ |
| `cor_1` | `AdditiveChromatic.exists_bounded_reversal_process` | MiniMax-M4 (Att 4/6, 279.7s) | **proved** | Corollary: reachable additive coloring within $|E(G)|((\Delta(G)+1)^2 - 1)$ reversals |
| `cor_1b` | `AdditiveChromatic.reversalReachable_steps_le` | Agent-assisted | **proved** | Corollary (universal): *every* valid reversal chain has length $\le |E(G)|((\Delta(G)+1)^2 - 1)$ |
| `thm_3` | `AdditiveChromatic.additiveChromaticNumber_completeGraph` | MiniMax-M4 (Att 2/6, 123.3s) | **proved** | Tightness: $\eta(K_{\Delta+1}) = \Delta + 1$ |

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper.lean
python3 ../../../scripts/audit_lean.py .
python3 ../../../scripts/validate_formalization_yaml.py formalization.yaml
```
