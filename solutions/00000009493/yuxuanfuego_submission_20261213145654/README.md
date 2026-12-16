# Proof of Conjecture 00000009493 (DeMillo–Lipton Grid Zero-Count and Product Formula)

- **Conjecture**: `conjectures/00000009493.md`
- **Verdict**: **Proven**
- **Summary**: The exhaustive tests covered 137107 nonzero polynomials, found no counterexample, and observed the sharp ratio 1; the 30 product checks also confirmed the exact zero-set identity. The asserted bound is the standard DeMillo–Lipton grid estimate: when d is below the smallest side length, combinatorial Nullstellensatz or a leading-coefficient induction gives at least (m-d)/m of the grid as nonzero points, while d≥m makes the bound immediate. Coordinate-factor polynomials provide equality, so both the validity and sharpness are mathematically established.
- **Verified Lean 4 Declarations**:
  - `Solution.TLMC.DeMilloLipton.coordinate_factor_sharp`
  - `Solution.TLMC.DeMilloLipton.no_full_grid_zero`
  - `Solution.TLMC.DeMilloLipton.product_zero_control`
  - `Solution.TLMC.DeMilloLipton.totalDegree_mul_eq`
  - `Solution.TLMC.DeMilloLipton.zeroCount_bound`
  - `Solution.TLMC.DeMilloLipton.zeroCount_mul`
- **Files**:
  - `proof.tex` / `proof.pdf`: complete mathematical proof and semantic alignment table.
  - `lean/`: standalone Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization (`Solution/Main.lean`), zero `sorry`, zero `native_decide`, zero warnings, standard axioms only.
  - `verify.py`: independent Python verification script.
  - `verification.txt`: reproducible 5/5 audit output and SHA-256 checksums.

## Reproducing Locally

```bash
cd lean && lake exe cache get && lake build
cd .. && python3 verify.py
```
