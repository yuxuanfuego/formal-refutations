# Counterexample Witness for the Omitted Odd-Index Hypothesis in Section 2.1 / Proposition 2.1 of `arXiv:2603.05809v1`

- **Paper**: P. G. Walsh, *On an elementary method for solving $Ax^4 - By^2 = 1$* ([`arXiv:2603.05809v1`](https://arxiv.org/abs/2603.05809v1))
- **Toolchain**: `leanprover/lean4:v4.36.0` · **Pure Mathlib** (zero `PaperLib` / `TauCeti` dependencies)
- **Verification**: `0 sorry` · `0 native_decide` · Standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`) · `KernelCheck=OK` (24 theorems) · 15 official Batteries linters (`101` declarations checked, `0` issues) · Blind Back-Translation `aligned`
- **Automation Provenance**: **100% MiniMax-M4 autonomous** across blind discovery (`--triage-only`), main refutation (`9/9`), and post-hoc verbatim `BridgeCheck.lean` (`python -m pipeline bridge`) — **0 hand-written Lean proof lines**

---

## Summary of Findings

In Section 2.1 and Proposition 2.1 of Walsh (`arXiv:2603.05809v1`), the paper defines the alternating coefficient sequence $P_k(2)$ from $(\sqrt{3} + \sqrt{2})^k$ for all integer indices $k$, introduces a 27-prime factor base
$$\mathrm{FB} = \{11, 13, 29, 41, 43, 59, 71, 83, 89, 97, 109, 179, 211, 241, 337, 419, 587, 673, 881, 1009, 1901, 3361, 3779, 4549, 5881, 8641, 9601\},$$
and states without repeating the parity restriction $n$ odd that:
1. Every residue class $k \pmod{1680}$ outside $\{1, 3, 837, 839, 841, 843, 1677, 1679\}$ admits a prime $p \in \mathrm{FB}$ with $(P_k(2)/p) = -1$;
2. (Proposition 2.1) If $P_n(2) = x^2$ for an integer $x$, then $n \equiv \pm 1, \pm 3 \pmod{840}$.

Fed **only the raw arXiv LaTeX source** (`bumbyness.tex`, zero access to Google's repository), our dual-track pipeline (`MiniMax-M4` + `explore.py`) independently discovered the explicit positive witness **$n = 4$** (matching the odd-index parity omission recorded in `google-deepmind/formal-papers-2026`'s `Formalization Notes`):

- **Exact value**: From $\alpha^2 = 5 + 2\sqrt{6}$ and $\alpha^4 = (5 + 2\sqrt{6})^2 = 49 + 20\sqrt{6}$, we have $P_4(2) = 49 = 7^2$ (`P_four_eq_forty_nine`, `P_four_is_square`).
- **Factor-base survival**: Every prime $p \in \mathrm{FB}$ satisfies $p > 7$ (`fb_entries_prime_and_gt_seven`), so $p \nmid 7$ and $(P_4(2)/p) = (7^2/p) = 1 \neq -1$ for all 27 primes (`fb_legendre_P_four_eq_one`, `no_fb_nonresidue_at_class_four`).
- **Modular exclusion**: $4 \bmod 1680 \notin \{1, 3, 837, 839, 841, 843, 1677, 1679\}$ and $4 \not\equiv \pm 1, \pm 3 \pmod{840}$ (`four_not_allowed_mod_840`), refuting both the literal factor-base cover claim (`premise_two_false`) and the literal unconditional Proposition 2.1 (`downstream_conclusion_false`).

---

## Module Architecture (2 Pure-Mathlib Modules · 388 Lines)

| Module | Lines | Autonomous Rate | Key Theorems |
|---|---:|---:|---|
| [`Paper/Main.lean`](Paper/Main.lean) | 161 | 9/9 (100%) | `P_four_eq_forty_nine`, `fb_entries_prime_and_gt_seven`, `fb_legendre_P_four_eq_one`, `no_fb_nonresidue_at_class_four`, **`premise_two_false`**, `P_four_is_square`, `four_not_allowed_mod_840`, **`downstream_conclusion_false`**, `nonvacuity_witness` |
| [`Paper/BridgeCheck.lean`](Paper/BridgeCheck.lean) | 223 | 100% | Verbatim mirror `GoogleVerbatim.*` of `Papers.arxiv_2603_05809.{Sequence,FactorBase}` (`pellUnit`, `pellUnitZPow`, `seqP`, `seqQ`, `factorBase`); `factorBase_eq` (`rfl`), **`seqP_two_nat_eq_P`** ($\forall k : \mathbb{N},\, \mathrm{seqP}\,2\,k = P_k$), `even_index_four_isSquare`, `even_index_four_no_factorBase_witness`, **`not_unconditional_prop21`**, **`not_unconditional_factorBase_cover`**, `nonvacuity_witness` |

## Verify Locally

```bash
cd papers/formal_papers_2026/premise_and_errata/arxiv_2603_05809 && lake exe cache get && lake build
cd ../../../.. && python scripts/audit_lean.py papers/formal_papers_2026/premise_and_errata/arxiv_2603_05809
```
