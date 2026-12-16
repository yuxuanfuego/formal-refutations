# Disproof of Conjecture 00000007716

- **Conjecture**: `conjectures/00000007716.md` (Contact numbers of mixed $\{1, s\}$-cube tilings in $\mathbb{R}^n$; claims $N(n, 1/2) = 3 \cdot 2^{n-1} + n - 2$).
- **Verdict**: **Disproved** for every dimension $n \ge 2$ via an explicit $2\mathbb{Z}^n$-periodic dyadic mixed cube tiling $\mathcal{T}_n$ in which $Q_0 = [0,1]^n$ has $n \cdot 2^n$ face-sharing half-cube neighbors ($8 > 6$ at $n = 2$, $24 > 13$ at $n = 3$).
- **Files**:
  - `proof.tex` / `proof.pdf`: complete mathematical proof and semantic alignment report.
  - `lean/`: standalone Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization (`Solution/Main.lean`), zero `sorry`, zero `native_decide`, zero warnings, standard axioms only.
  - `verify.py`: independent Python exact-rational verification script.
  - `verification.txt`: reproducible audit output and SHA-256 checksums.

## Reproducing Locally

```bash
cd lean && lake exe cache get && lake build
cd .. && python3 verify.py
```
