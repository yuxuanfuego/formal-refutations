# Proof of Conjecture 00000009494 (Schwartz–Zippel Lemma)

- **Conjecture**: `conjectures/00000009494.md` (Schwartz–Zippel randomized zero testing: nonvanishing probability lower bound via degree ratios).
- **Verdict**: **Proven** in full generality over any integral domain $R$: for every nonzero $p \in R[X_0, \dots, X_{n-1}]$ and finite nonempty $S \subseteq R$ (and heterogeneous product grids $\prod_i S_i$), we prove $\Pr[p(x) = 0] \le \deg(p)/|S|$, $\Pr[p(x) \ne 0] \ge 1 - \deg(p)/|S|$ (in both `ℚ` and `ℝ`), strict positivity and witness existence whenever $\deg(p) < |S|$, and exact tightness via $p_T(x) = \prod_{t \in T}(X_0 - t)$.
- **Files**:
  - `proof.tex` / `proof.pdf`: complete mathematical proof, sharpness construction, and semantic alignment report.
  - `lean/`: standalone Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization (`Solution/Main.lean`), zero `sorry`, zero `native_decide`, zero warnings, standard axioms only.
  - `verify.py`: independent Python exact-rational verification script.
  - `verification.txt`: reproducible 5/5 audit output and SHA-256 checksums.

## Reproducing Locally

```bash
cd lean && lake exe cache get && lake build
cd .. && python3 verify.py
```
