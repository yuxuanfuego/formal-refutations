# Exact and Asymptotic Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups

- **Paper ID**: `arxiv_2602_09073`
- **Source**: [`https://arxiv.org/abs/2602.09073v1`](https://arxiv.org/abs/2602.09073v1) (`arxiv`)
- **Pipeline**: `staged_refutation` mode with `MiniMax-M4` (`5` total solver attempt(s))
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `28` declarations checked, axioms: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: `PASS` (15 linters, 0 issues)
- **Semantic Fidelity Verdict**: `minor_notes` (`blind_backtranslation`, misformalization_detected=`False`)

## Summary

Dual-track formal refutation (unproved_premise): disproved `Section 6, Concluding remarks and future research, second unnumbered Question`. The script faithfully encodes the normal forms a^i and a^i b, including the multiplication rule (a^i b)(a^j b)=a^{i-j+n} and the inverse (a^i b)^{-1}=a^{i+n}b. For n=3 it completely enumerated all C(12,4)=495 four-subsets, and the independent tuple-based implementation also returned 126 MSTD subsets. Since 126 is not divisible by 4n=12, this is a genuine counterexample to the target claim. It also refutes the paper's stated divisibility-by-4 question at fixed m=4, because n=3 satisfies 4≤2n and 4 does not divide 126; thus the paper-polarity condition is satisfied rather than merely exposing a paraphrase mismatch.

## Formalization Dependency Plan

| ID | Kind | Proposed Lean Name | Depends On | Source Reference |
|---|---|---|---|---|
| `lem_1` | definition | `dic4n_normal_form` | — |  |
| `lem_2` | proposition | `dic12_group_laws` | `lem_1` |  |
| `lem_3` | definition | `dic4n_mstd_count` | `lem_1` |  |
| `lem_4` | theorem | `dic12_mstd_four_count` | `lem_3` |  |
| `lem_5` | theorem | `dic12_four_count_not_dvd_twelve` | `lem_4` |  |
| `lem_6` | lemma | `finite_count_gcd_dvd_member` | `lem_3` |  |
| `lem_7` | theorem | `premise_2_false` | `lem_4`, `lem_5`, `lem_6` |  |
| `lem_8` | corollary | `paper_fixed_four_divisibility_false` | `lem_4`, `lem_5` |  |

## Per-Lemma Proof Convergence (Staged Solver)

| Item ID | Lean Declaration | Status | Attempts | Time (s) | Tokens |
|---|---|---|---:|---:|---:|
| `lem_2` | `dic12_group_laws` | **proved** | 1 | 166.7 | 24371 |
| `lem_4` | `dic12_mstd_four_count` | **proved** | 5 | 10351.8 | 581016 |
| `lem_5` | `dic12_four_count_not_dvd_twelve` | **proved** | 1 | 5.8 | 11257 |
| `lem_6` | `finite_count_gcd_dvd_member` | **proved** | 1 | 96.0 | 21699 |
| `witness_hypotheses` | `dic12_witness_hypotheses` | **proved** | 1 | 4.5 | 11459 |
| `nonvacuity` | `nonvacuity_witness` | **proved** | 1 | 6.9 | 11632 |
| `lem_7` | `premise_2_false` | **proved** | 1 | 21.5 | 13516 |
| `main_refutation` | `dicyclic_gcd_claim_false` | **proved** | 1 | 11.0 | 12600 |
| `lem_8` | `paper_fixed_four_divisibility_false` | **proved** | 1 | 5.5 | 12280 |

## Dual-Track Counterexample Triage

- **Flipped to Refutation (`¬ Claim`)**: `True` (trigger: `unproved_premise`, target: `premise_2`)

| Target ID | Trigger | Verdict | Rounds | Downstream Refuted | Summary |
|---|---|---|---:|---|---|
| `premise_1` | `unproved_premise` | **Inconclusive** | 4 | `False` | No executed round printed a complete admissible pair (m,n) together with an exact value S_{Dic_{4n}}(m) not divisible by 4. Round 1 encountered a discrepancy between its fast and direct counts at n=2, which is outside th |
| `premise_2` | `unproved_premise` | **Disproved** | 1 | `False` | The script faithfully encodes the normal forms a^i and a^i b, including the multiplication rule (a^i b)(a^j b)=a^{i-j+n} and the inverse (a^i b)^{-1}=a^{i+n}b. For n=3 it completely enumerated all C(12,4)=495 four-subset |

## Semantic Alignment Report

The Lean formalization faithfully captures the paper's dicyclic normal forms, product and inverse formulas, MSTD definition, counting function, finite reduction of the infinite gcd, and both refutations using the unconditional count S_Dic12(4)=126. The only notable coverage limitation is that the custom group laws are formally checked only for n=3 rather than for every positive n; this does not weaken or invalidate either counterexample.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Dicyclic normal forms | `Paper.dic4nNormalForm` | exact | exact | **aligned** | Fin (2*n) × Bool canonically represents the two normal-form families and has exactly 4n elements. Although the type exists for n=0, all group operations and counts used in the claims require 0<n. |
| Dicyclic multiplication | `Paper.dicMul` | exact | exact | **aligned** | The three Boolean cases give a^(i+j), a^(i+j)b, a^(i-j)b, and a^(i-j+n), respectively. The use of a+2n-b avoids natural-number underflow and is equivalent modulo 2n to i-j. |
| Dicyclic inverse | `Paper.dicInv` | exact | exact | **aligned** | The rotation branch is reduced from 2n-i modulo 2n, and the reflected branch is i+n modulo 2n. The apparent natural-subtraction edge case is harmless because i<2n. |
| Sumset and difference-set definitions | `Paper.sumset` | exact | exact | **aligned** | sumset implements all ordered products from A×A. The companion declaration Paper.diffset implements all products x·y^{-1}, with Finset images correctly deduplicating results. |
| MSTD definition | `Paper.IsMSTD` | exact | exact | **aligned** | The Lean predicate is \|diffset A\|<\|sumset A\|, exactly equivalent to the paper's strict inequality. |
| Definition of S_{Dic_{4n}}(m) | `Paper.mstdCount` | exact | exact | **aligned** | Filtering powersetCard m over the finite universe counts precisely the MSTD m-subsets. It naturally returns zero for m>4n and does not exclude m=0 or m=1 at the definition level. |
| Finite reduction of the displayed gcd | `Paper.mstdGcd` | exact | exact | **aligned** | Folding Nat.gcd over Icc 2 (4n) represents the stated finite gcd. Counts beyond 4n are zero and therefore do not alter the standard gcd. |
| Group-law validation | `Paper.dic12_group_laws` | exact | weaker | **minor_note** | The theorem validates associativity, identity, and inverses for Dic 3, which is enough for the counterexample, but it does not prove the corresponding laws for all positive n. |
| Verified Dic_12 four-subset count | `Paper.dic12_mstd_four_count` | exact | exact | **aligned** | The unconditional theorem states the exact count 126 for n=3 and m=4 using the faithful definitions. |
| Nondivisibility witness | `Paper.dic12_four_count_not_dvd_twelve` | exact | exact | **aligned** | The theorem proves both 12∤126 and 4∤126, matching the two divisibility refutations described in the source. |
| GCD-member divisibility lemma | `Paper.finite_count_gcd_dvd_member` | exact | exact | **aligned** | For every positive n and every m in the inclusive interval 2≤m≤4n, the finite gcd divides the corresponding count. |
| Refutation of the 4n-divisibility claim | `Paper.dicyclic_gcd_claim_false` | exact | exact | **aligned** | This is exactly the negation of the universally quantified finite-gcd claim. Paper.premise_2_false additionally exposes the explicit n=3 existential counterexample. |
| Explicit existential gcd counterexample | `Paper.premise_2_false` | exact | exact | **aligned** | The theorem supplies n=3 and proves that 4n fails to divide the finite gcd; the separate count theorem identifies the offending member as the m=4 count 126. |
| Refutation of fixed-cardinality divisibility by 4 | `Paper.paper_fixed_four_divisibility_false` | exact | exact | **aligned** | The quantified range n≥3, fixed cardinality m=4, and divisor 4 exactly match the source's second refutation. |
| Nonvacuity | `Paper.nonvacuity_witness` | exact | exact | **aligned** | The development provides a concrete admissible parameter n=3, while Paper.dic12_witness_hypotheses proves its required inequalities. The main count and refutation theorems also have no external assumptions. |

### Blind Back-Translation Discrepancies

| Severity | Item | Issue |
|---|---|---|
| **minor** | `Paper.dic12_group_laws` | This is a limited formal validation of the algebra, not a change to the operations or to the refuted claim. It is sufficient to certify that the n=3 witness uses the intended group, but the Lean development does not formally establish the group laws for arbitrary positive n. |

## Formalization Notes

- The custom multiplication and inverse formulas agree with the paper's dicyclic presentation, including the reflected-reflected product and reflected inverse.
- Natural-number subtraction creates no unintended truncation in the multiplication or inverse formulas because the Fin coordinates are bounded by 2n.
- The finite gcd over 2≤m≤4n is equivalent to the paper's infinite gcd because all counts for m>4n are zero.
- Natural-number divisibility is equivalent here to the paper's integer divisibility because all moduli and counts are nonnegative and the relevant modulus 4n is positive.
- The n=0 type is harmless: every operation, count, and gcd declaration used by the claims requires a positivity proof, while the refuted claims require n≥3.
- No False hypothesis, junk-value shortcut, unproved existential, or native-decision trust axiom is indicated.
- The sole limitation is that general group laws are not formally proved; only the laws needed to certify the concrete Dic_12 witness are checked.

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper/BridgeCheck.lean Paper.lean
python3 ../../../../scripts/audit_lean.py .
```

## Upstream Bridge Check (`Paper/BridgeCheck.lean`)

Generated and verified 100% autonomously by `MiniMax-M4` via `python3 -m pipeline bridge` (`0` hand-written Lean proof lines):
- Mirrors all six `PaperLib.Combinatorics.Additive.SumDominant` definitions (`IsMulDominant`, `IsDivDominant`, `IsMulDivBalanced`, `Group.mulDominantCardCount`, `Group.divDominantCardCount`, `Group.mulDivBalancedCardCount`) and all three Section 6 open questions from `google-deepmind/formal-papers-2026` (`arxiv/2602.09073` `SizeThreeMain.lean`) verbatim: `DivisibilityByFourQuestion`, `DivisibilityByFourMulQuestion`, and `ParityOfCountsQuestion`.
- Constructs the explicit computable group isomorphism `dicThreeEquiv : Paper.Dic 3 ≃ QuaternionGroup 3`, transports `Paper.dic12_mstd_four_count` to prove `Group.mulDominantCardCount (QuaternionGroup 3) 4 = 126`, establishes the trichotomy partition `S + D + B = Nat.choose 12 4 = 495`, and certifies all three refutations simultaneously in `google_section6_all_three_questions_false : ¬ DivisibilityByFourQuestion ∧ ¬ DivisibilityByFourMulQuestion ∧ ¬ ParityOfCountsQuestion` under standard Lean axioms (`0` linter issues across 88 declarations).
