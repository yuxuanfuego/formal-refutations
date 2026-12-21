# Minimal-Support Witness for the Literal Equality Clause of Conjecture 4.1 (`arXiv:2609.06531v1`)

- **Paper**: Iana Vranesko, *A counterexample to the Gowers $U^k$ uncertainty conjecture for $k \ge 6$* ([`arXiv:2609.06531v1`](https://arxiv.org/abs/2609.06531v1))
- **Toolchain**: `leanprover/lean4:v4.36.0` · **Pure Mathlib** (zero `PaperLib` / `TauCeti` dependencies)
- **Verification**: `0 sorry` · `0 native_decide` · Standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`) · `KernelCheck=OK` (30 theorems) · 15 official Batteries linters (`108` declarations checked, `0` issues)
- **Automation Provenance**: **100% MiniMax-M4 autonomous** across blind discovery (`--triage-only`), main formalization (`10/10`), and post-hoc verbatim `BridgeCheck.lean` (`python -m pipeline bridge`) — **0 hand-written Lean proof lines**

---

## Summary of Findings

In Section 4 ("What remains") of Vranesko (`arXiv:2609.06531v1`), Conjecture 4.1 (`\label{conj:restricted}`) states:

> *Conjecture 1.2 holds for $2 \le k \le 5$, with equality if and only if $\Sigma$ is a coset of a subgroup of $\mathbb{Z}_N^d$.*

Read literally at the signal level of Conjecture 1.2 — where $f : \mathbb{Z}_N^d \to \mathbb{C}$ is an arbitrary nonzero signal with physical support $E = \mathrm{supp}(f)$ and Fourier support $\Sigma = \mathrm{supp}(\widehat{f})$ — the "if" direction of the equality clause fails for **every** order $k \in \mathbb{N}$ (including the proved case $k = 2$).

Fed **only the raw arXiv LaTeX source** (`Gowers_Counterexample_k6.tex`, zero access to Google's repository), our dual-track pipeline (`MiniMax-M4` + `explore.py`) independently discovered a **strictly minimal 2-point support witness** on $\mathbb{Z}_3^1$ (sharpening the full-support 3-point witness $f = 2\delta_0 + \delta_1 + \delta_2$ recorded in `google-deepmind/formal-papers-2026`'s `Formalization Notes §1`):

- **Witness**: $f : \mathrm{Fin}\,1 \to \mathbb{Z}/3\mathbb{Z} \to \mathbb{C}$ with $f(0) = -1$, $f(1) = -1$, $f(2) = 0$ (`Paper.witnessFin`).
- **Strictly minimal physical support**: $E = \mathrm{supp}(f) = \{0, 1\}$, so $|E| = 2$ (`Paper.counterexample_support`). (Any nonzero signal with $|E| = 1$ is a modulated point mass and satisfies equality $1 = 1 \cdot 1$, so $|E| = 2$ is the theoretical minimum.)
- **Full-group coset Fourier support**: With $\zeta = e^{2\pi i / 3}$, the unnormalized Fourier sums at $m = 0, 1, 2$ are $-2$, $\zeta$, and $\zeta^2$ (all nonzero), so $\Sigma = \mathrm{supp}(\widehat{f}) = \mathbb{Z}_3^1 = 0 + \top$ is an additive coset (`Paper.counterexample_fourier_support`, `Paper.univ_is_additive_coset`).
- **Strict inequality at every order $k$**: Since $1_\Sigma \equiv 1$ on $\mathbb{Z}_3^1$, $\|1_\Sigma\|_{U^k} = 1$ for every $k \in \mathbb{N}$, giving
  $$|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k+1)} = 2 \cdot 1 = 2 \ne 1$$
  (`Paper.counterexample_strict_inequality`, `GoogleVerbatim.not_literalRestrictedSignalConjectureAt`).

---

## Module Structure

| Module | Lines | Role |
|---|---:|---|
| [`Paper/Main.lean`](Paper/Main.lean) | 505 | 100% MiniMax-M4 autonomous (`10/10`): exact definitions of `fourier`, `fourierSupport`, `gowersNorm`, `IsAdditiveCoset`, `gowersUncertaintyEqualityClaim`, explicit 2-point witness `witnessFin`, cube-root-of-unity algebra, Fourier support $\Sigma = \mathbb{Z}_3^1$, $\|1_{\mathbb{Z}_3^1}\|_{U^2} = 1$, and `premise_2_false`. |
| [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean) | 297 | 100% MiniMax-M4 autonomous (`python -m pipeline bridge`): mirrors all 11 upstream definitions (`cubeWeight`, `parityConj`, `cubeShift`, `gowersBoxInner`, `gowersBoxDiag`, `gowersNorm`, `supportFinset`, `prodDFT`, `IsAddCoset`, `LiteralRestrictedSignalConjectureAt`, `LiteralRestrictedSignalConjecture`) verbatim under `GoogleVerbatim`, bridges local vs upstream definitions, and transfers `Paper.witnessFin` ($|E| = 2$) to prove `not_literalRestrictedSignalConjectureAt_two`, `∀ k, ¬ LiteralRestrictedSignalConjectureAt k`, `¬ LiteralRestrictedSignalConjecture`, and `nonvacuity_witness`. |
| [`Paper.lean`](Paper.lean) | 4 | Root umbrella module importing `Paper.Main` and `Paper.BridgeCheck`. |

---

## Reproduce & Audit

```bash
cd papers/formal_papers_2026/premise_and_errata/arxiv_2609_06531
lake exe cache get
lake build
python3 ../../../../scripts/audit_lean.py .
```
