# 5-Vertex Boundary Witness for Literal `sink-free` Conjecture 1.1 in `arXiv:2606.16571v2`

- **Paper ID**: `arxiv_2606_16571`
- **Source Paper**: Jiangdong Ai, Tianyu Huang, Xiangzhou Liu, Chaoliang Tang, and Zongqun Xu, *"Quasi-kernels in Hereditary Classes and Applications to Break Digraphs"*, [`arXiv:2606.16571v2`](https://arxiv.org/abs/2606.16571v2) (June 2026)
- **Automation**: **100% Autonomous (`MiniMax-M4`, 0 hand-written Lean proof lines)** — blind discovery, `9/9` staged theorems in `Paper/Main.lean`, and `100%` of `Paper/BridgeCheck.lean`
- **Toolchain**: `leanprover/lean4:v4.36.0` + pure Mathlib `v4.36.0` (`-DwarningAsError=true`, zero external `PaperLib` / `TauCeti` dependencies)
- **Compliance Audit**: **PASS** (`0` `sorry`, `0` `native_decide`, `0` `bv_decide`, `0` warnings, `31` declarations checked, `hygiene=OK`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)
- **Official Lean Linter**: **PASS** (`15` linters, `87` declarations, `0` issues)

---

## Summary of Witness

In Section 1 of `arXiv:2606.16571v2`, Conjecture 1.1 (the Small Quasi-kernel Conjecture) is stated literally with **"sink-free"** together with **outgoing 2-step reachability** (`v ∈ Q`, `q → v`, or `q → w → v`). Under outgoing reachability, replacing source-free by sink-free creates forced in-degree-0 vertices that every quasi-kernel must contain; Google DeepMind's `formal-papers-2026/arxiv/2606.16571` (`Preliminaries.lean`) independently records a **7-vertex** oriented witness (`sinkFreeOutCounterexampleFinSeven`).

Fed only the raw arXiv LaTeX source (zero access to `formal-papers-2026`), **MiniMax-M4** blindly discovered a **5-vertex** loopless sink-free counterexample (`Paper.witnessDigraph` on `Fin 5`) with arc set
$$A = \{0 \to 1,\; 1 \to 0,\; 2 \to 0,\; 3 \to 0,\; 4 \to 0\},$$
and autonomously proved in pure Mathlib:
1. **Local refutation (`Paper/Main.lean`, `193` lines, `9/9` autonomous)**:
   - `witnessDigraph` is loopless (`witnessArc_ne`) and sink-free (`witness_sink_free`);
   - Vertices `2, 3, 4` have no incoming arcs (`witness_forced_vertices_have_no_incoming_arcs`), so every quasi-kernel $Q$ contains `{2, 3, 4}` (`witness_quasi_kernel_contains_forced_vertices`), forcing $|Q| \ge 3$ and hence $2|Q| > 5$ (`witness_has_no_half_size_quasi_kernel`), refuting `smallQuasiKernelClaim` (`small_quasi_kernel_conjecture_false`).
2. **Verbatim upstream `PaperLib` bridge (`Paper/BridgeCheck.lean`, `181` lines, autonomous)**:
   - Mirrors `Digraph`, `IsLoopless`, `IsSink`, `IsSinkFree`, `IsIndepSet`, `IsStableSet`, `StepCoversTwo`, and `IsStepKernelTwo` verbatim in `namespace GoogleVerbatim`,
   - Proves exact equivalences (`paper_is_loopless_iff`, `paper_is_sink_free_iff`, `paper_is_quasi_kernel_iff`, `paper_is_step_kernel_two_iff_to_finset`),
   - Proves `GoogleVerbatim.google_not_outgoing_smallQuasiKernel_of_isSinkFree_loopless`:
     $$\neg \forall (n : \mathbb{N})\,(D : \mathrm{Digraph}\,(\mathrm{Fin}\,n)),\; D.\mathrm{IsLoopless} \to D.\mathrm{IsSinkFree} \to \exists Q : \mathrm{Set}\,(\mathrm{Fin}\,n),\; D.\mathrm{IsStepKernelTwo}\,Q \land (Q.\mathrm{ncard} : \mathbb{R}) \le \frac{n}{2}.$$

---

## Module Structure

- [`Paper/Main.lean`](Paper/Main.lean) (`193` lines, `9/9` autonomous): Pure-Mathlib loopless digraph definitions, 5-vertex witness `witnessDigraph`, non-vacuity witness `{2, 3, 4}`, and `small_quasi_kernel_conjecture_false`.
- [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean) (`181` lines, autonomous): Verbatim mirror of `PaperLib` digraph & 2-step kernel definitions and kernel-checked refutation `google_not_outgoing_smallQuasiKernel_of_isSinkFree_loopless`.
- [`Paper.lean`](Paper.lean): Umbrella module importing `Paper.Main` and `Paper.BridgeCheck`.

---

## Reproduction

```bash
cd papers/formal_papers_2026/premise_and_errata/arxiv_2606_16571
lake build
python3 ../../../../scripts/audit_lean.py .
```
