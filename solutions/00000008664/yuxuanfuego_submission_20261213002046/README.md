# Disproof of Conjecture 00000008664

- **Conjecture**: `conjectures/00000008664.md` (Subgroup growth $a_n(G)$: claims "$a_n$ has polynomial growth if and only if $G$ is virtually nilpotent").
- **Verdict**: **Disproved** via the explicit finitely generated, torsion-free, polycyclic solvable group $G = \mathbb{Z}^2 \rtimes_{\phi} \mathbb{Z}$ with Arnold's cat map $\phi = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 1 \end{smallmatrix}\bigr) \in \mathrm{SL}_2(\mathbb{Z})$, which satisfies $a_n(G) \le n^6$ and $s_n(G) = \sum_{k=1}^{n} a_k(G) \le n^7$ for all $n \ge 1$ (polynomial subgroup growth under both pointwise and cumulative conventions), yet is **not** virtually nilpotent.
- **Files**:
  - `proof.tex` / `proof.pdf`: complete mathematical proof, computational tables, and semantic alignment report.
  - `lean/`: standalone Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization (`Solution/Main.lean`), zero `sorry`, zero `native_decide`, zero warnings, standard axioms only.
  - `verify.py`: independent Python script computing exact $a_n(G)$ and $s_n(G)$ for $1 \le n \le 30$ and verifying $\det(\phi^k - I) = 2 - \operatorname{tr}(\phi^k) \le -1$.
  - `verification.txt`: reproducible audit log and SHA-256 checksums.

## Reproducing Locally

```bash
cd lean && lake exe cache get && lake build
cd .. && python3 verify.py
```
