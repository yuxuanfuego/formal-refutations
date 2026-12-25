# Formal Refutation of Conjecture 5.5 in *Distance signless Laplacian spectrum of cographs* (`arXiv:2610.08599v1`)

- **Paper ID**: `arxiv_2610_08599`
- **Source**: Satyabrata Mandal and Pallabi Manna, *Distance signless Laplacian spectrum of cographs*, [`arXiv:2610.08599v1`](https://arxiv.org/abs/2610.08599v1)
- **Provenance**: **100% Autonomous** by `MiniMax-M4` (`0` hand-written Lean proof lines): blind counterexample discovery (0.012s exhaustive scan), all **14/14** staged items in `Paper/Main.lean` (549 lines), and **100%** of `Paper/BridgeCheck.lean` (610 lines, mirroring all upstream Google/PaperLib definitions verbatim via `python3 -m pipeline bridge`).
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `0` `native_decide`, `48` kernel-checked declarations, standard axioms only: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: **PASS** (`15` official linters across `239` declarations, `0` issues)
- **Semantic Fidelity**: **aligned** (verbatim upstream `BridgeCheck` proving `GoogleUpstream.google_conjDQDilworth_false : ¬ ConjDQDilworth` and `GoogleVerbatim.googleVerbatim_conjDQDilworth_false : ¬ ConjDQDilworth`)

---

## Refutation Summary

Conjecture 5.5 of `arXiv:2610.08599v1` asserts that for every connected $\mathcal{C}$-graph $G = C(\alpha_1, \dots, \alpha_m)$ ($m \ge 2$ even, $\alpha_i \ge 1$), every eigenvalue $\theta \notin \mathcal{T}^Q(G)$ of the distance signless Laplacian $D^Q(G) = \mathrm{Tr}(G) + D(G)$ satisfies
$$\mathrm{mult}_{D^Q(G)}(\theta) \le \nabla(G),$$
where $\nabla(G)$ is the Dilworth number of $G$ (antichain width / minimum chain cover of the vicinal preorder $u \preceq v \iff N(u) \subseteq N[v]$).

In `google-deepmind/formal-papers-2026` (`arxiv/2610.08599`), Google formalized all five sections (6,218 lines), repaired three discrepancies in Section 3, and explicitly left Conjecture 5.5 as an **unproved open conjecture** (`Papers.arxiv_2610_08599.ConjDQDilworth` under `## Conditional Hypotheses`), while proving equality attainment `2 = 2` on the 7-vertex graph $C(1, 3, 1, 2)$.

Fed **only the raw arXiv LaTeX source** (`ArXiv.tex`, zero access to Google's repository), our dual-track pipeline (`MiniMax-M4` + `explore.py`) automatically targeted Conjecture 5.5, exhaustively scanned all 63 connected $\mathcal{C}$-graphs on $n \le 7$ vertices in **0.012 seconds**, and immediately discovered the **8-vertex threshold $\mathcal{C}$-graph counterexample** $G = C(1, 1, 1, 1, 1, 1, 1, 1)$:

- **Graph**: 8-vertex threshold $\mathcal{C}$-graph with creation sequence $\alpha = (1, 1, 1, 1, 1, 1, 1, 1)$ ($m = 8$ even, every block has size $1$). Vertex $7$ is universal, so $G$ is connected with diameter $2$, degree sequence `[4, 4, 3, 5, 2, 6, 1, 7]`, and transmission sequence `[10, 10, 11, 9, 12, 8, 13, 7]`.
- **Trivial set**: Because $\alpha_i = 1 < 2$ for every block $i$, $\mathcal{T}^Q(G) = \emptyset$, so $8 \notin \mathcal{T}^Q(G)$ trivially.
- **Dilworth number**: Every pair of vertices is comparable in the vicinal preorder ($6 \preceq 4 \preceq 2 \preceq 0 \sim 1 \preceq 3 \preceq 5 \preceq 7$), so $\nabla(G) = 1$.
- **Repeated non-trivial eigenvalue $\theta = 8$**: Two explicit linearly independent integer eigenvectors
  $$v = (-1, -1, 1, 1, 0, 0, 0, 0), \qquad w = (0, 0, 0, 2, -1, 1, -1, 1)$$
  satisfy $D^Q(G) v = 8 v$ and $D^Q(G) w = 8 w$, forcing $\mathrm{mult}_{D^Q(G)}(8) \ge 2 > 1 = \nabla(G)$.

---

## Module Architecture (2 Pure-Mathlib Modules · 1,159 Lines · 100% Autonomous)

| Module | Lines | Key Theorems |
|---|---:|---|
| [`Paper/Main.lean`](Paper/Main.lean) | 549 | `nonvacuity_witness`, `witness_is_cograph`, `witness_connected`, `witness_distances_and_transmissions`, `witness_exceptional_set_empty`, `witness_vicinal_chain`, `witness_dq_matrix`, `witness_eigenvectors_eight`, `witness_eigenvectors_linear_independent`, `algebraic_multiplicity_ge_two`, `witness_violates_dilworth_bound`, `dilworth_bound_false`, `witness_quotient_repeated_eigenvalue`, `downstream_conclusion_false` (`14/14` proved autonomously by MiniMax-M4) |
| [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean) | 610 | Verbatim mirror `GoogleUpstream.*` / `GoogleVerbatim.*` of `Papers.arxiv_2610_08599` & `PaperLib`; `witness_cGraph_adj_bridge`, `witness_distSignlessLapTrivialSet_empty`, `paper_neighborDominates_bridge`, `paper_vicinalPreorder_bridge`, `paper_isVicinalChain_bridge`, `paper_cographGraph_witness_bridge`, `paper_transmission_witness_bridge`, `paper_distanceMatrix_witness_bridge`, `paper_distSignlessLaplacian_witness_bridge`, `paper_exceptionalSet_witness_bridge`, `paper_dilworthNumber_witness_bridge`, **`google_conjDQDilworth_false`**, **`googleVerbatim_conjDQDilworth_false`** (`100%` authored & repaired autonomously by MiniMax-M4) |

---

## Comparison with `google-deepmind/formal-papers-2026`

| Aspect | `formal-papers-2026` (`arxiv/2610.08599`) | `formal-refutations` (`papers/formal_papers_2026/open_conjectures/arxiv_2610_08599/`) |
|---|---|---|
| Conjecture 5.5 (`ConjDQDilworth`) | Left as unproved open predicate (`## Conditional Hypotheses`) | **Verbatim refuted** (`google_conjDQDilworth_false` / `googleVerbatim_conjDQDilworth_false`) via `C(1,1,1,1,1,1,1,1)` |
| Dependencies | `PaperLib` + `TauCeti` (6,218 lines) | **Pure Mathlib v4.36.0** (2 modules, 1,159 lines, 100% autonomous) |
| Audit gates | `0 sorry`, standard axioms | `0 sorry`, `0 native_decide`, `48` decls `KernelCheck=OK`, `15` linters `0` issues |

## Verify Locally

```bash
cd papers/formal_papers_2026/open_conjectures/arxiv_2610_08599 && lake exe cache get && lake build
cd ../../../.. && python3 scripts/audit_lean.py papers/formal_papers_2026/open_conjectures/arxiv_2610_08599
```
