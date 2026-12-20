# Counterexample Study of Section 4.1 Open Question (`EpsBergmanThickeningQuestion`) in `arXiv:2602.24095v1`

- **Paper**: Fabian Lenzen & Lena Weis, *Tropical $k$-means clustering for phylogenetic trees* ([`arXiv:2602.24095v1`](https://arxiv.org/abs/2602.24095v1))
- **Toolchain**: `leanprover/lean4:v4.36.0` · **Pure Mathlib** (zero `PaperLib` / `TauCeti` dependencies)
- **Verification**: `0 sorry` · `0 native_decide` · Standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`) · `KernelCheck=OK` (53 theorems) · 15 official Batteries linters (`321` declarations checked, `0` issues)
- **Automation Provenance**: **100% MiniMax-M4 autonomous** across blind discovery (`--triage-only`), Layer 1 (`7/7`), Layer 2 (`13/13`), and post-hoc verbatim `BridgeCheck.lean` (`65/65` via `python -m pipeline bridge`) — **0 hand-written Lean proof lines**

---

## Summary of Findings

Section 4.1 (`q:epsilon_ultra_metric`) of Lenzen & Weis introduces the $\varepsilon$-ultrametric inequality on triples of distinct taxa,
$$(1 - \varepsilon)\max(x_{ab}, x_{ac}, x_{bc}) \le \operatorname{mid}(x_{ab}, x_{ac}, x_{bc}),$$
defines the $\varepsilon$-thickening $B(K_X)_\varepsilon$ of the Bergman fan in the tropical projective torus $\mathbb{R}^{\binom{X}{2}} / \mathbb{R}\mathbf{1}$, and asks:

1. **Part 1**: Does there exist $\varepsilon \in (0, 1)$ such that $B(K_X)_\varepsilon$ is max-tropically convex?
2. **Part 2**: If not, does there exist $\varepsilon \in (0, 1)$ such that for every finite $T \subseteq B(K_X)_\varepsilon$ with $\dim_{\mathbb{R}}\bigl(\operatorname{vectorSpan}_{\mathbb{R}}(\operatorname{tconv}(T))\bigr) \le |X| - 2$, one has $\operatorname{tconv}(T) \subseteq B(K_X)_\varepsilon$?

In `google-deepmind/formal-papers-2026` (`arxiv/2602.24095`), Google formalized the paper's main theorems, introduced a canonical zero-minimum gauge representative `minZeroRep` to formulate $B(K_X)_\varepsilon$ cleanly on the quotient torus, and explicitly recorded the open question as an unproved predicate `Papers.arxiv_2602_24095.EpsBergmanThickeningQuestion`.

Running our blind dual-track pipeline (`MiniMax-M4` + `explore.py`, fed only raw arXiv LaTeX with zero access to Google's repository) followed by automated post-hoc `BridgeCheck` yields a two-layer machine-checked analysis:

### Layer 1 — Representative Shift Sensitivity of the Literal Inequality (`Paper/RawShiftRefutation.lean`)

On $N = 4$ taxa ($\binom{4}{2} = 6$ pair coordinates ordered `(01, 02, 03, 12, 13, 23)`), the literal inequality $(1-\varepsilon)\max \le \operatorname{mid}$ is **not invariant under constant shifts** $t \mapsto t + c\mathbf{1}$:
- For $\varepsilon = \tfrac{1}{2}$ and $t = (2, 2.01, 2.02, 2.03, 2.04, 2.05)$, all four triples satisfy the inequality (`k4_witness_is_epsilon_ultrametric`).
- Shifting by $c = -3$ yields the tropically equivalent representative $t - 3\mathbf{1} = (-1, -0.99, -0.98, -0.97, -0.96, -0.95)$, which violates the inequality (`k4_translated_witness_not_epsilon_ultrametric`).

This gives a formal witness explaining why gauge normalization (`minZeroRep`) is mathematically necessary to obtain a well-defined subset of $\mathbb{R}^{\binom{X}{2}} / \mathbb{R}\mathbf{1}$.

### Layer 2 — Universal Counterexample to Both Parts of `EpsBergmanThickeningQuestion (Fin 4)` (`Paper/Main.lean`)

Even under the canonical `minZeroRep` gauge normalization, **both Part 1 and Part 2 fail on $X = \operatorname{Fin} 4$ for every $\varepsilon \in (0, 1)$**. MiniMax-M4 constructed the following explicit parametric two-point family $T = \{\pi(x), \pi(y)\}$ in $\mathbb{R}^6 / \mathbb{R}\mathbf{1}$:
- Let $H = (1, 1, 1, 1, 0, 1)$ (all ones except coordinate $\{1, 3\}$) and $e_{02} = \mathbf{1}_{\{0,2\}}$.
- Take $x = 0$ and $y = H + (\varepsilon / 2)\,e_{02}$. Both vectors have minimum coordinate $0$ (so $\operatorname{minZeroRep}(\pi(x)) = x$, $\operatorname{minZeroRep}(\pi(y)) = y$) and satisfy all four triple $\varepsilon$-ultrametric inequalities (`witness_points_mem_thickening`).
- Form the max-tropical combination with coefficient $c = -1 - \varepsilon / 4$:
  $$z = \max\bigl(x,\, y + c\mathbf{1}\bigr) = \frac{\varepsilon}{4}\,e_{02},$$
  so $\pi(z) \in \operatorname{tconv}(T)$ (`witness_combination_mem_tropical_hull`).
- **Dimension bound holds sharply**: $\operatorname{tconv}(T)$ is a 2-piece tropical line segment spanning $\operatorname{span}_{\mathbb{R}}\{\pi(H), \pi(e_{02})\}$, so
  $$\dim_{\mathbb{R}}\bigl(\operatorname{vectorSpan}_{\mathbb{R}}(\operatorname{tconv}(T))\bigr) = 2 = |X| - 2$$
  (`pair_hull_vector_span_eq_two`).
- **Membership fails**: on the triple $\{0, 1, 2\}$, $z$ has pair coordinates $(0, \varepsilon / 4, 0)$, so $(1 - \varepsilon)\cdot(\varepsilon / 4) > 0 = \operatorname{mid}(0, \varepsilon / 4, 0)$, giving $\pi(z) \notin B(K_4)_\varepsilon$ (`witness_combination_not_mem_thickening`).

### Positive Side (`Paper/BridgeCheck.lean`)

For $|X| \le 2$, there is no triple of pairwise distinct taxa, so `EpsBergmanThickeningQuestion X` holds vacuously (choosing $\varepsilon = 1/2$, `epsBergmanThickeningQuestion_of_card_le_two`).

---

## Module Architecture (3 Pure-Mathlib Modules · 1,994 Lines)

| Module | Lines | Autonomous Rate | Key Theorems |
|---|---:|---:|---|
| [`Paper/RawShiftRefutation.lean`](Paper/RawShiftRefutation.lean) | 149 | 7/7 (100%) | `mid3_translate`, `k4_witness_same_class`, `k4_witness_is_epsilon_ultrametric`, `k4_translated_witness_not_epsilon_ultrametric`, `k4_not_representative_invariant`, `premise_1_false` |
| [`Paper/Main.lean`](Paper/Main.lean) | 1,251 | 13/13 (100%) | `witness_points_mem_thickening`, `witness_combination_mem_tropical_hull`, `witness_combination_not_mem_thickening`, `pair_hull_segment_characterization`, `pair_hull_vector_span_le_two`, `pair_hull_vector_span_eq_two`, **`not_part1_four_taxa`**, **`not_part2_four_taxa`**, `premise1_refuted`, `nonvacuity_witness` |
| [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean) | 589 | 65/65 (100%) | Verbatim mirror `GoogleVerbatim.*` of `PaperLib` & `Papers.arxiv_2602_24095`; `minZeroRep_eq_minZeroRepOf`, `epsBergmanThickening_eq`, `isMaxTropConvex_iff_maxTropConvexOf`, `tropConvexHull_eq`, `vectorSpan_eq_vectorSpanOf`, `isRawEpsUltrametric_k4_iff`, **`not_k4RepresentativeInvarianceClaim`**, **`not_epsBergmanThickeningQuestion_four`**, **`epsBergmanThickeningQuestion_of_card_le_two`**, `epsBergmanThickeningQuestion_fin_two`, `not_epsBergmanThickeningQuestion_fin_four`, `k4_raw_shift_nonvacuity` |

---

## Comparison with `google-deepmind/formal-papers-2026`

| Aspect | `formal-papers-2026` (`arxiv/2602.24095`) | `formal-refutations` (`papers/formal_papers_2026/open_conjectures/arxiv_2602_24095/`) |
|---|---|---|
| Raw shift non-invariance (Section 4.1) | Implicitly handled by switching to `minZeroRep` | **Explicit finite witness** (`t` vs `t - 3·1` at `ε = 1/2`) in `Paper/RawShiftRefutation.lean` |
| Open question `EpsBergmanThickeningQuestion` | Recorded as unproved open predicate (`## Conditional Hypotheses`) | **Universal parametric counterexample** on `Fin 4` for all `ε ∈ (0, 1)` refuting both Part 1 and Part 2 + positive proof for `|X| ≤ 2` + verbatim `BridgeCheck.lean` |
| Dependencies | `PaperLib` + `TauCeti` | **Pure Mathlib v4.36.0** (3 modules, 1,994 lines) |
| Audit gates | `0 sorry`, standard axioms | `0 sorry`, `0 native_decide`, 53 theorems `KernelCheck=OK`, 15 linters (`321` decls) `0` issues |
| Authoring provenance | AI-generated | **100% MiniMax-M4 autonomous** (0 hand-written Lean lines across all 3 modules) |

## Verify Locally

```bash
cd papers/formal_papers_2026/open_conjectures/arxiv_2602_24095 && lake exe cache get && lake build
cd ../../../.. && python scripts/audit_lean.py papers/formal_papers_2026/open_conjectures/arxiv_2602_24095
```
