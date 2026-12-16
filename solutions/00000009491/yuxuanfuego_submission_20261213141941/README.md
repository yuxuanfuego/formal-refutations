# Proof of Conjecture 00000009491 (Alon's Combinatorial Nullstellensatz)

- **Conjecture**: `conjectures/00000009491.md` (Alon's Combinatorial Nullstellensatz: degree criterion for nonvanishing and grid-cover bounds).
- **Verdict**: **Proven** 100% from scratch in Lean 4 (without relying on any preexisting Nullstellensatz lemma in Mathlib) over an arbitrary integral domain $R$ / field $K$:
  1. `Solution.combinatorial_nullstellensatz_ideal` (**Alon 1999, Theorem 1.1**): any $f \in R[X_0, \dots, X_{n-1}]$ vanishing on $\prod_i S_i$ admits a representation $f = \sum_i h_i \prod_{s \in S_i}(X_i - s)$ with $\deg(h_i) + |S_i| \le \deg(f)$ for every nonzero $h_i$.
  2. `Solution.combinatorial_nullstellensatz` (**Alon 1999, Theorem 1.2**): if $\deg(f) = \sum_i t_i$, $[X^t]f \ne 0$, and $t_i < |S_i|$ for all $i$, then $\exists a \in \prod_i S_i$ with $f(a) \ne 0$.
  3. `Solution.grid_cover_degree_lower_bound`: over any field $K$, any polynomial vanishing on $(\prod_i S_i) \setminus \{a^*\}$ with $f(a^*) \ne 0$ satisfies $\sum_i (|S_i| - 1) \le \deg(f)$.
  4. `Solution.grid_cover_degree_tight`: exact sharpness witness $q(X) = \prod_i \prod_{s \in S_i \setminus \{a^*_i\}}(X_i - s)$ over any integral domain $R$.
- **Files**:
  - `proof.tex` / `proof.pdf`: complete self-contained mathematical proof, sharpness construction, and semantic alignment table.
  - `lean/`: standalone Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization (`Solution/Main.lean`), zero `sorry`, zero `native_decide`, zero warnings, standard axioms only.
  - `verify.py`: independent Python exact polynomial & finite-field linear-algebra verification script.
  - `verification.txt`: reproducible 5/5 audit output and SHA-256 checksums.

## Reproducing Locally

```bash
cd lean && lake exe cache get && lake build
cd .. && python3 verify.py
```
