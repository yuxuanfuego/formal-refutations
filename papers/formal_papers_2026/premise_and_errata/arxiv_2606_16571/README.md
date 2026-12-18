# Minimum-Order 5-Vertex Refutation of Conjecture 1.1 in `arXiv:2606.16571v2`

- **Paper ID**: `arxiv_2606_16571`
- **Source Paper**: Jiangdong Ai, Tianyu Huang, Xiangzhou Liu, Chaoliang Tang, and Zongqun Xu, *"Quasi-kernels in Hereditary Classes and Applications to Break Digraphs"*, [`arXiv:2606.16571v2`](https://arxiv.org/abs/2606.16571v2) (Jun 2026)
- **Toolchain**: `leanprover/lean4:v4.36.0` + pure Mathlib `v4.36.0` (`-DwarningAsError=true`, zero external `PaperLib` dependencies)
- **Compliance Audit**: **PASS** (`0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings, `22` declarations checked, `hygiene=OK`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
- **Official Lean Linter**: **PASS** (`15` linters, `111` declarations, `0` issues)

---

## Summary of Blind Discovery & Refutation

In Section 1 of `arXiv:2606.16571v2` (`main-3.tex`, lines 59–71), the authors define a **quasi-kernel** using *outgoing* reachability (*"every vertex of $D$ is reachable from some vertex of $Q$ by a directed path of length at most $2$"*), yet state Conjecture 1.1 (*Small Quasi-kernel Conjecture*) under the dual **sink-free** hypothesis (carrying over Erdős–Székely's incoming-reachability convention instead of `source-free`, which the paper uses in its later theorems):

> **Conjecture 1.1 (literal statement in `arXiv:2606.16571v2`)**: If $D$ is a **sink-free** digraph, then $D$ has a quasi-kernel $Q$ with $|Q| \le \frac{1}{2}|V(D)|$.

Starting **strictly blind from the raw arXiv LaTeX source** (zero exposure to Google `formal-papers-2026`), our MiniMax-M4 Dual-Track engine (`pipeline/verify_paper.py`):
1. Automatically spotted Conjecture 1.1 as a testable unproved premise (`50k` tokens, Round 1 Python search).
2. Discovered the **provably minimum-order 5-vertex counterexample** $D_5$:
   - Vertices: $V(D_5) = \{0, 1, 2, 3, 4\}$ (`Fin 5`)
   - Arcs: $A(D_5) = \{(0, 1),\ (1, 0),\ (2, 0),\ (3, 0),\ (4, 0)\}$
   - **Loopless & sink-free**: every vertex has out-degree $1$ (`witness_sink_free`).
   - **Non-vacuous**: $Q = \{2, 3, 4\}$ is an explicit independent outgoing quasi-kernel (`witness_quasi_kernel`).
   - **Lower bound $|Q| \ge 3 > 5/2$**: vertices $2, 3, 4$ have in-degree $0$ (sources), so by `quasi_kernel_contains_forced_vertex`, **every** outgoing quasi-kernel must contain $\{2, 3, 4\}$, forcing $|Q| \ge 3$ and contradicting $2|Q| \le 5$ (`small_quasi_kernel_conjecture_false`).
3. Autonomously generated and proved all **7/7** Lean 4 theorems in [`Paper/Main.lean`](Paper/Main.lean) (`162` lines, `131k` tokens, `9m54s`; followed by 2 camelCase renames `witnessDigraph` / `smallQuasiKernelClaim` + 2 docstrings to clear the `defsWithUnderscore` linter).

### Comparison with Google `formal-papers-2026` & Strict Order-5 Minimality

Google DeepMind (`google-deepmind/formal-papers-2026/arxiv/2606.16571`) independently noted the same `sink-free` vs. `source-free` discrepancy in `Preliminaries.lean`, constructing a **7-vertex oriented** counterexample `sinkFreeOutCounterexampleFinSeven` (a directed $3$-cycle with $4$ incoming sources, $|Q| \ge 4 > 7/2$).

In [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean), we additionally prove in the Lean 4 kernel:
1. **Exact Semantic Bridge to Google's `PaperLib` Specs**: verbatim mirrors (`GoogleSpec.Digraph`, `IsLoopless`, `IsSinkFree`, `IsIndepSet`, `IsStepKernelTwo`) and `iff` bridges proving our 5-vertex `Paper.witnessDigraph` directly refutes Google's exact `Fin n` / `Set.ncard` / `ℝ` formulation (`not_google_outgoing_smallQuasiKernel_of_isSinkFree`).
2. **Strict Minimality of $n = 5$ (`exists_half_size_quasiKernel_of_card_le_four`)**: every finite loopless sink-free digraph on $n \le 4$ vertices **does** admit an outgoing quasi-kernel $Q$ with $2|Q| \le n$. Hence $n = 5$ is the exact minimum possible counterexample order for Conjecture 1.1 as stated (while $n = 7$ is needed only if one additionally restricts to *oriented* digraphs with no $2$-cycles).

---

## Module Structure

- [`Paper/Main.lean`](Paper/Main.lean) (`162` lines): Core definitions (`Digraph`, `SinkFree`, `Independent`, `ReachWithin2`, `IsQuasiKernel`, `smallQuasiKernelClaim`), `WitnessArc` / `witnessDigraph`, and all 7 autonomously proved refutation lemmas & main theorem (`small_quasi_kernel_conjecture_false`).
- [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean) (`500` lines): Verbatim `GoogleSpec` mirrors, semantic equivalence bridges to `PaperLib`, direct refutation of Google's `Set.ncard` / `ℝ` statement, and full elementary proof of order-5 minimality (`exists_half_size_quasiKernel_of_card_le_four`).

---

## Local Verification

```bash
cd papers/formal_papers_2026/premise_and_errata/arxiv_2606_16571 && lake build
cd ../../../.. && python3 scripts/audit_lean.py papers/formal_papers_2026/premise_and_errata/arxiv_2606_16571
python3 scripts/validate_formalization_yaml.py --all
```
