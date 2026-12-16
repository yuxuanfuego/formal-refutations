# Disproof of Conjecture 00000003959

- **Conjecture**: `conjectures/00000003959.md` (High-girth chromatic number: claims every graph of girth $g$ has chromatic number at most $(1 + o(1)) \cdot g / \log g$).
- **Verdict**: **Disproved** via a complete Lean 4 formalization of **Erdős's 1959 Theorem**: for every integer $g \ge 3$ and every $k \in \mathbb{N}$, there exists a finite simple graph $G$ on `Fin V` with **exact girth $g$** (`G.girth = g`, `G.egirth = g`) and chromatic number strictly greater than $k$ (`k < G.chromaticNumber`). Thus no function $f(g)$ — and in particular no $(1 + o(1)) \cdot g / \log g$ bound — can upper-bound $\chi(G)$ over all graphs of girth $= g$ or girth $\ge g$.
- **Files**:
  - `proof.tex` / `proof.pdf`: complete mathematical proof (elementary rational Erdős–Rényi deletion method + disjoint union with $C_g$), Mycielski verification table, and semantic alignment report.
  - `lean/`: standalone Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) formalization (`Solution/Main.lean`), zero `sorry`, zero `native_decide`, zero warnings, standard axioms only.
  - `verify.py`: independent Python verification of Mycielski graphs $M_3, M_4, M_5$ and the exact integer/rational parameter inequalities of Erdős (1959).
  - `verification.txt`: reproducible audit log and SHA-256 checksums.

## Reproducing Locally

```bash
cd lean && lake exe cache get && lake build
cd .. && python3 verify.py
```
