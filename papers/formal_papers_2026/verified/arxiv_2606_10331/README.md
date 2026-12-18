# Prime Quadruplets and Jump Conditions on Arithmetic Functions

- **Paper ID**: `arxiv_2606_10331`
- **Source**: `https://arxiv.org/abs/2606.10331v4` (`arxiv`, `arXiv:2606.10331v4`)
- **Pipeline**: `staged` mode with `MiniMax-M4` (`36` total solver attempt(s))
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `63` declarations checked, axioms: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: `PASS` (15 linters, 0 issues)
- **Semantic Fidelity Verdict**: `misaligned` (`blind_backtranslation`, misformalization_detected=`True`)

## Summary

The paper proves that simultaneous shifts by 12 in Euler's totient and the sum-of-divisors function characterize prime quadruplets whenever n and n+12 are squarefree semiprimes. It also proves that prime-quadruplet solutions satisfy n ≡ 65 mod 72 and that no prime power can satisfy both jump conditions; a computational search up to 10^12 found no counterexample to the broader conjecture.

## Formalization Dependency Plan

| ID | Kind | Proposed Lean Name | Depends On | Source Reference |
|---|---|---|---|---|
| `def_1` | definition | `PrimeQuadruplets.JumpConditions` | — | Introduction, simultaneous jump conditions |
| `def_2` | definition | `PrimeQuadruplets.PrimeQuadruplet` | — | Section 2, Definition of a prime quadruplet |
| `def_3` | definition | `PrimeQuadruplets.McCranieConjecture` | `def_1`, `def_2` | Introduction, Conjecture McCranie |
| `lem_1` | lemma | `PrimeQuadruplets.arith_mul_distinct_primes` | — | Introduction, recalled formulas for distinct prime factors |
| `thm_1` | theorem | `PrimeQuadruplets.quadruplet_jump_conditions` | `def_1`, `def_2`, `lem_1` | Introduction and Section 2, prime-quadruplet construction |
| `lem_2` | lemma | `PrimeQuadruplets.shifted_semiprime_jumps_iff_sum_eq` | `def_1`, `lem_1` | Theorem thm:semiprime-char, reduction of the two jump equations |
| `lem_3` | lemma | `PrimeQuadruplets.prime_factor_shift_classification` | — | Theorem thm:semiprime-char, converse factorization argument |
| `thm_2` | theorem | `PrimeQuadruplets.semiprime_jump_characterization` | `def_1`, `def_2`, `thm_1`, `lem_2`, `lem_3` | Section 2, Theorem thm:semiprime-char |
| `cor_1` | corollary | `PrimeQuadruplets.quadruplet_product_residue` | `def_2` | Section 2, Corollary cor:residue |
| `lem_4` | lemma | `PrimeQuadruplets.prime_power_jump_identities` | `def_1` | Theorem primepower, initial transformation of the jump equations |
| `lem_5` | lemma | `PrimeQuadruplets.no_power_of_two_jump_solution` | `def_1`, `lem_4` | Theorem primepower, case p = 2 |
| `lem_6` | lemma | `PrimeQuadruplets.no_odd_prime_even_exponent_jump_solution` | `def_1`, `lem_4` | Theorem primepower, odd-prime and even-exponent case |
| `lem_7` | lemma | `PrimeQuadruplets.no_odd_prime_odd_exponent_jump_solution` | `def_1`, `lem_4` | Theorem primepower, odd-prime and odd-exponent case |
| `thm_3` | theorem | `PrimeQuadruplets.no_prime_power_jump_solution` | `lem_5`, `lem_6`, `lem_7` | Section 2, Theorem primepower |
| `cor_2` | corollary | `PrimeQuadruplets.mccranie_implies_residue` | `def_1`, `def_3`, `cor_1` | Introduction, consequence of Conjecture McCranie and Corollary cor:residue |

## Per-Lemma Proof Convergence (Staged Solver)

| Item ID | Lean Declaration | Status | Attempts | Time (s) | Tokens |
|---|---|---|---:|---:|---:|
| `lem_1` | `arith_mul_distinct_primes` | **failed** | 6 | 505.7 | 70462 |
| `thm_1` | `quadruplet_jump_conditions` | **proved** | 1 | 68.6 | 15616 |
| `lem_2` | `shifted_semiprime_jumps_iff_sum_eq` | **proved** | 2 | 113.4 | 23540 |
| `lem_3` | `prime_factor_shift_classification` | **proved** | 2 | 282.7 | 44291 |
| `thm_2` | `semiprime_jump_characterization` | **proved** | 1 | 15.7 | 13838 |
| `cor_1` | `quadruplet_product_residue` | **proved** | 4 | 252.9 | 55675 |
| `lem_4` | `prime_power_jump_identities` | **proved** | 4 | 233.7 | 59841 |
| `lem_5` | `no_power_of_two_jump_solution` | **proved** | 4 | 530.3 | 91357 |
| `lem_6` | `no_odd_prime_even_exponent_jump_solution` | **proved** | 3 | 468.6 | 91104 |
| `lem_7` | `no_odd_prime_odd_exponent_jump_solution` | **failed** | 6 | 7257.2 | 408875 |
| `thm_3` | `no_prime_power_jump_solution` | **proved** | 2 | 25.5 | 32013 |
| `cor_2` | `mccranie_implies_residue` | **proved** | 1 | 6.1 | 18625 |

## Semantic Alignment Report

The central definitions and proved structural results—McCranie's conjecture, the squarefree-semiprime characterization, the prime-power exclusion, the forward construction, the residue implication, and the infinitude implication—are substantially faithful. The major gap is computational: the Lean development certifies the 166 listed solutions and their prime-quadruplet origins, but does not prove that they exhaust all solutions up to the paper's bound, so it does not formalize the claimed complete search or absence of counterexamples. One prime-power auxiliary theorem also has an antecedent rendered globally impossible by the final prime-power theorem, although this appears to be a proof-facing lemma rather than a replacement for the main result.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Conjecture McCranie | `Paper.McCranieConjecture` | exact | exact | **aligned** | The Lean statement quantifies over natural composite n, bundles the two jump equations, and explicitly requires 5 ≤ p, primality of all four tuple entries, and n = p(p+8). |
| Squarefree-semiprime characterization | `Paper.BridgeCheck.google_satisfiesJumpConditions_of_isSemiprime_squarefree_iff` | exact | exact | **aligned** | Both n and n+12 are required to be semiprime and squarefree. The iff conclusion gives exactly the existence of p ≥ 5 forming a prime quadruplet with n = p(p+8). The ordered-factor theorem Paper.semiprime_jump_characterization is an equivalent factorization-level formulation. |
| No prime-power solution | `Paper.no_prime_power_jump_solution` | exact | exact | **aligned** | For prime p and exponent k ≥ 2, p^k is automatically composite, so excluding JumpConditions (p^k) is the relevant claim. Exponent 1 is correctly not included: Paper.nonredundancy_prime_five shows that 5 itself satisfies the jump equations but is not composite. The bridge to Mathlib's IsPrimePow is justified because a composite IsPrimePow has a prime-base exponent at least 2. |
| Prime-quadruplet forward construction | `Paper.quadruplet_jump_conditions` | exact | exact | **aligned** | The theorem assumes 5 ≤ p and the four primality conditions and concludes both jump equations for p(p+8). The GoogleSpec version omits 5 ≤ p, but this is harmless because Paper.primeQuadruplet_five_le proves that every prime quadruplet base is at least 5. |
| McCranie-to-Stephan residue implication | `Paper.mccranie_implies_residue` | exact | exact | **aligned** | The theorem derives n ≡ 65 mod 72 from McCranie's conjecture and the composite jump hypotheses. It uses the corrected residue 65, while Paper.not_stephan_printed_64_mod_72 separately refutes the printed residue 64 using n = 65. |
| Infinitude implication | `Paper.infinitely_many_quadruplets_of_mccranie` | exact | exact | **aligned** | The Lean statement uses unboundedness of composite jump solutions, which is equivalent to infinitude for subsets of the naturals, and concludes unboundedness of prime-quadruplet bases. The absence of an explicit p ≥ 5 in the conclusion is harmless because every prime-quadruplet base is proved to satisfy that bound. |
| Computational search through 10^12 | `Paper.BridgeCheck.google_empirical_and_appendixA_bridge` | stronger | weaker | **gap** | The formalization restricts attention to membership in a fixed 166-element list and proves properties of those entries. It does not prove exhaustion of all composite jump solutions in the searched range, so it cannot establish the paper's no-counterexample search claim. |
| Prime-power contradiction identities | `Paper.prime_power_jump_identities` | stronger | exact | **minor_note** | This is a conditional intermediate identity theorem whose JumpConditions (p^k) hypothesis is ultimately impossible. It is not the formalization of the final prime-power result, which is separately and nonvacuously stated by Paper.no_prime_power_jump_solution. |

### Blind Back-Translation Discrepancies

| Severity | Item | Issue |
|---|---|---|
| **major_misformalization** | `` |  |
| **minor** | `` |  |

## Formalization Notes

- The natural-number domain and composite predicate correctly exclude n = 0 and n = 1; the paper's global assumption that n is composite makes n ≥ 4 automatic.
- The absence of p ≥ 5 from the bare PrimeQuadruplet predicate does not weaken the main statements because Paper.primeQuadruplet_five_le derives the lower bound.
- The exponent-one edge case is handled correctly: 5 satisfies the jump conditions but is prime, while the prime-power theorem only treats exponents k ≥ 2.
- The truncating-natural-subtraction issue at n = 0 is explicitly isolated by Paper.zero_totient_eq_sub_one_not_prime, and Paper.sieve_primality_criterion correctly guards its criterion with 2 ≤ n; no main result relies on a junk-value equality.
- Nonvacuity is certified by the explicit witness n = 65, the prime quadruplet based at 5, and the factorization 65 + 12 = 7·11.
- The principal missing result is an exhaustive theorem of the form: every composite jump solution n ≤ 10^12 belongs to appendixASolutions, and hence is generated by a prime quadruplet.

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper.lean
python3 ../../../../scripts/audit_lean.py .
```
