# Minimum-Order Unique 8-Vertex Refutation of Conjecture 5.5 in `arXiv:2610.08599v1`

- **Paper ID**: `arxiv_2610_08599`
- **Source Paper**: Santanu Mandal and Pallabi Manna, *"The Distance Laplacian and Distance Signless Laplacian Spectra of $\mathcal{C}$-Graphs"*, [`arXiv:2610.08599v1`](https://arxiv.org/abs/2610.08599v1) (Oct 2026)
- **Toolchain**: `leanprover/lean4:v4.36.0` + pure Mathlib `v4.36.0` (`-DwarningAsError=true`, zero external `PaperLib` dependencies)
- **Compliance Audit**: **PASS** (`0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings, `62` declarations checked, `hygiene=OK`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
- **Official Lean Linter**: **PASS** (`15` linters, `481` declarations, `0` issues)

---

## Summary of Blind Discovery & Refutation

In Section 5 of `arXiv:2610.08599v1` (`ArXiv.tex`, lines 534–536), Mandal and Manna state **Conjecture 5.5 (`conj:DQdilworth`)**:

> For every connected $\mathcal{C}$-graph $G = C(\alpha_1, \dots, \alpha_m)$ ($m \ge 2$ even, $\alpha_i \ge 1$), every eigenvalue $\theta \notin \mathcal{T}^Q(G)$ of the distance signless Laplacian $D^Q(G) = \operatorname{Tr}(G) + D(G)$ satisfies
> $$\operatorname{mult}_{D^Q(G)}(\theta) \le \nabla(G),$$
> where $\nabla(G)$ is the Dilworth number of $G$ (antichain width / minimum chain cover of the vicinal preorder $u \preceq v \iff N(u) \subseteq N[v]$).

In `google-deepmind/formal-papers-2026` (`arxiv/2610.08599`), Google formalized all five sections (6,218 lines), repaired three discrepancies in Section 3, and explicitly left Conjecture 5.5 as an **unproved open conjecture** (`Papers.arxiv_2610_08599.ConjDQDilworth` under `## Conditional Hypotheses`), while proving equality attainment `2 = 2` on the 7-vertex graph $C(1, 3, 1, 2)$.

Fed **only the raw arXiv LaTeX source** (`ArXiv.tex`, zero access to Google's repository), our v0.6.3 dual-track pipeline (`MiniMax-M4` + `explore.py`) automatically targeted Conjecture 5.5, exhaustively verified all 63 connected $\mathcal{C}$-graphs on $n \le 7$ vertices in **0.012 seconds**, and immediately discovered the **strictly minimal, unique 8-vertex counterexample** $G = C(1, 1, 1, 1, 1, 1, 1, 1)$:

- **Graph**: 8-vertex threshold $\mathcal{C}$-graph with creation sequence $\alpha = (1, 1, 1, 1, 1, 1, 1, 1)$ ($m = 8$ even, every block has size $1$). Vertex $7$ is universal, so $G$ is connected with diameter $2$, degree sequence `[4, 4, 3, 5, 2, 6, 1, 7]`, and transmission sequence `[10, 10, 11, 9, 12, 8, 13, 7]`.
- **Trivial set**: Because $\alpha_i = 1 < 2$ for every block $i$, $\mathcal{T}^Q(G) = \emptyset$, so $8 \notin \mathcal{T}^Q(G)$ trivially.
- **Dilworth number**: Every pair of vertices is comparable in the vicinal preorder ($6 \preceq 4 \preceq 2 \preceq 0 \sim 1 \preceq 3 \preceq 5 \preceq 7$), so $\nabla(G) = 1$.
- **Repeated non-trivial eigenvalue $\theta = 8$**: Two explicit linearly independent integer eigenvectors
  $$v = (-1, -1, 1, 1, 0, 0, 0, 0), \qquad w = (0, 0, 0, 2, -1, 1, -1, 1)$$
  satisfy $D^Q(G) v = 8 v$ and $D^Q(G) w = 8 w$, forcing $\operatorname{mult}_{D^Q(G)}(8) \ge 2 > 1 = \nabla(G)$.

---

## Module Architecture (3 Pure-Mathlib Modules · 2,592 Lines)

| Module | Lines | Key Theorems |
|---|---:|---|
| [`Paper/Main.lean`](Paper/Main.lean) | 570 | `witness_is_cograph`, `witness_connected`, `witness_distances_and_transmissions`, `witness_exceptional_set_empty`, `witness_vicinal_chain`, `witness_dq_matrix`, `witness_eigenvectors_eight`, `witness_eigenvectors_linear_independent`, `algebraic_multiplicity_ge_two`, `witness_violates_dilworth_bound`, `dilworth_bound_false`, `witness_quotient_repeated_eigenvalue`, `downstream_conclusion_false` (12/14 lemmas proved autonomously by MiniMax-M4) |
| [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean) | 1,093 | Verbatim mirror `GoogleSpec.*` of `Papers.arxiv_2610_08599` & `PaperLib`; `witnessIsoGoogle`, `graphDist_eq_dist_witness`, `distSignlessLapMatrix_witness_eq_reindex`, `charpoly_witness_google_eq`, `paper_vicinalPreorder_iff_google_vicinalLE`, `google_dilworthNumber_witness`, **`not_googleConjDQDilworth`**, `googleConjDQDilworth_iff_paperDilworthBound`; universal equitable-partition factorization (`charpoly_cGraph_eq_quotient_mul_local`, `count_roots_cGraph_eq_quotient`) and unconditional `m = 2` proof (`conjDQDilworth_of_m_eq_two`) |
| [`Paper/Minimality.lean`](Paper/Minimality.lean) | 929 | Pure-kernel computable `IntPoly` / `matDetPoly` Laplace determinant soundness (`toPoly_matDetPoly`, `toPoly_charpolyComp`); 94 kernel-checked integer Bézout certificates + 4 factored non-squarefree cases (`(2,1,1,1)`, `(1,3,1,2)`, `(3,1,1,1,1,1)`, `(1,1,1,2,1,2)`) establishing **strict order-8 minimality** (`conjDQDilworth_of_card_le_seven`, all 63 graphs with $n \le 7$) and **uniqueness up to order 8** (`unique_counterexample_of_card_le_eight`, all 127 graphs with $n \le 8$) |

---

## Comparison with `google-deepmind/formal-papers-2026`

| Aspect | `formal-papers-2026` (`arxiv/2610.08599`) | `lean4-math-agent` (`papers/formal_papers_2026/open_conjectures/arxiv_2610_08599/`) |
|---|---|---|
| Conjecture 5.5 (`ConjDQDilworth`) | Left as unproved open predicate (`## Conditional Hypotheses`) | **Verbatim refuted** (`not_googleConjDQDilworth`) via `C(1,1,1,1,1,1,1,1)` |
| Order-8 minimality & uniqueness | Proved tightness on `C(1,3,1,2)` only | **Machine-proved strict minimality ($n \le 7$, 63 graphs) & uniqueness ($n \le 8$, 127 graphs)** |
| Dependencies | `PaperLib` + `TauCeti` (6,218 lines) | **Pure Mathlib v4.36.0** (3 modules, 2,592 lines) |
| Audit gates | `0 sorry`, standard axioms | `0 sorry`, `0 native_decide`, 62 decls `KernelCheck=OK`, 15 linters `0` issues |

## Verify Locally

```bash
cd papers/formal_papers_2026/open_conjectures/arxiv_2610_08599 && lake exe cache get && lake build
cd ../../../.. && python scripts/audit_lean.py papers/formal_papers_2026/open_conjectures/arxiv_2610_08599
```
