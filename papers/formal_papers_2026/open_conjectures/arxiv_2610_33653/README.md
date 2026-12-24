# A new arrangement inequality (revised and extended version)

- **Paper ID**: `arxiv_2610_33653`
- **Source**: `https://arxiv.org/abs/2610.33653v1` (`arxiv`, `arXiv:2610.33653v1`)
- **Pipeline**: `staged_refutation` mode with `MiniMax-M4` (`15` total solver attempt(s))
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `22` declarations checked, axioms: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: `PASS` (15 linters, 0 issues)
- **Semantic Fidelity Verdict**: `minor_notes` (`blind_backtranslation`, misformalization_detected=`False`)

## Summary

Dual-track formal refutation (unproved_premise): disproved `Introduction, Conjecture 1.3 (label conj:main); discussed in Section 8`. The printed witness uses a=17/8, b=1/8, and strictly positive integer sixteenth powers, so it avoids both floating-point error and any 0^0 convention. The script's integer encoding is faithful: x_i=r_i^16 gives x_i^a=r_i^34, x_i^b=r_i^2, and x_i^c=r_i^26 because c=13/8; the reported exact integers satisfy LHS>RHS. Independently, the threshold quotient is 25/34, which is at most sin²(π/3)=3/4 but greater than sin²(π/4)=1/2, while sin²(π/n)≤1/2 for n≥4, hence N*=3. This invalid n=3 tuple refutes the paper's conjectured equality, but it does not test or refute the separate n=4 biconditional, especially since its printed triangle value is false.

## Formalization Dependency Plan

| ID | Kind | Proposed Lean Name | Depends On | Source Reference |
|---|---|---|---|---|
| `lem_1` | proposition | `cyclic_validity_and_threshold_definitions` | — |  |
| `lem_2` | lemma | `witness_parameter_identities` | `lem_1` |  |
| `lem_3` | lemma | `witness_threshold_cutoff` | `lem_1`, `lem_2` |  |
| `lem_4` | theorem | `witness_nstar_eq_three` | `lem_2`, `lem_3` |  |
| `lem_5` | lemma | `sixteenth_power_rpow_reduction` | `lem_1` |  |
| `lem_6` | lemma | `witness_polynomial_strict_failure` | `lem_5` |  |
| `lem_7` | theorem | `witness_invalid_at_three` | `lem_1`, `lem_2`, `lem_5`, `lem_6` |  |
| `lem_8` | lemma | `supremum_ne_three_of_invalid_three` | `lem_1` |  |
| `lem_9` | theorem | `premise_one_false` | `lem_4`, `lem_7`, `lem_8` |  |

## Per-Lemma Proof Convergence (Staged Solver)

| Item ID | Lean Declaration | Status | Attempts | Time (s) | Tokens |
|---|---|---|---:|---:|---:|
| `lem_1` | `cyclic_validity_and_threshold_definitions` | **proved** | 1 | 6.6 | 12636 |
| `nonvacuity_witness` | `nonvacuity_witness` | **proved** | 1 | 12.8 | 13065 |
| `lem_2` | `witness_parameter_identities` | **proved** | 1 | 4.4 | 12696 |
| `lem_3` | `witness_threshold_cutoff` | **proved** | 2 | 98.2 | 29236 |
| `lem_4` | `witness_nstar_eq_three` | **proved** | 1 | 29.3 | 15467 |
| `lem_5` | `sixteenth_power_rpow_reduction` | **proved** | 2 | 30.6 | 22938 |
| `lem_6` | `witness_polynomial_strict_failure` | **proved** | 1 | 20.9 | 15842 |
| `lem_7` | `witness_invalid_at_three` | **proved** | 3 | 141.5 | 43700 |
| `lem_8` | `supremum_ne_three_of_invalid_three` | **proved** | 2 | 41.4 | 26609 |
| `lem_9` | `premise_one_false` | **proved** | 1 | 12.3 | 16901 |

## Dual-Track Counterexample Triage

- **Flipped to Refutation (`¬ Claim`)**: `True` (trigger: `unproved_premise`, target: `premise_1`)

| Target ID | Trigger | Verdict | Rounds | Downstream Refuted | Summary |
|---|---|---|---:|---|---|
| `premise_1` | `unproved_premise` | **Disproved** | 3 | `False` | The printed witness uses a=17/8, b=1/8, and strictly positive integer sixteenth powers, so it avoids both floating-point error and any 0^0 convention. The script's integer encoding is faithful: x_i=r_i^16 gives x_i^a=r_i |

## Semantic Alignment Report

The Lean statements faithfully encode the positive n=3 counterexample, the exact power reduction, the threshold computation N*(17/8,1/8)=3, and the negation of the paper's universal equality claim. There are minor encoding caveats: N and N* are defined as suprema rather than maxima, with equivalence relying on closure facts not separately present among the listed declarations, and Lean fixes a total convention for boundary real powers although the paper gives none; neither issue affects this positive-witness refutation.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Cyclic inequality and length definitions | `Paper.cyclic_validity_and_threshold_definitions` | exact | exact | **minor_note** | The cyclic sums, cyclic successor, exponent c=(1+a+b)/2, positivity guard, and WithTop ℕ codomain match. The supremum encoding is equivalent given the paper's downward-closure fact, though that equivalence is not separately among the listed declarations. |
| Nonvacuous witness parameters and tuple | `Paper.nonvacuity_witness` | exact | exact | **aligned** | The theorem verifies nonnegative parameters, a+b≠1, and strict positivity of the actual real tuple, so it is not vacuous. |
| Exact parameter identities | `Paper.witness_parameter_identities` | exact | exact | **aligned** | It also proves the threshold quotient is 25/34, exactly matching the source. |
| Exact sixteenth-power reduction | `Paper.sixteenth_power_rpow_reduction` | exact | exact | **aligned** | The strict positivity hypothesis is exactly sufficient for the real-power laws and is discharged for every witness root. |
| Verified integer counterexample | `Paper.witness_polynomial_strict_failure` | exact | exact | **aligned** | The Lean theorem states the same strict failure using natural-number powers and the same cyclic ordering, avoiding floating-point approximation. |
| Invalidity of the real cyclic inequality at n=3 | `Paper.witness_invalid_at_three` | exact | exact | **aligned** | It negates precisely the real-power cyclic inequality at the fixed positive tuple and includes the required positivity assertion. |
| Threshold cutoff and N* value | `Paper.witness_threshold_cutoff` | exact | exact | **aligned** | The theorem proves threshold validity at 2 and 3 and invalidity for every n≥4; n=1 is true by definition, so together these facts give the claimed supremum. |
| N*(17/8,1/8)=3 | `Paper.witness_nstar_eq_three` | exact | exact | **aligned** | The equality is made in WithTop ℕ and correctly distinguishes the finite value 3 from infinity. |
| Invalidity at 3 prevents the validity supremum from being 3 | `Paper.supremum_ne_three_of_invalid_three` | exact | exact | **aligned** | For subsets of ℕ embedded in WithTop ℕ, a set omitting 3 cannot have finite supremum 3: values above 3 make the supremum at least 4, while values confined below 3 have supremum at most 2. Empty and unbounded cases are also handled by the complete-lattice encoding. |
| Refutation goal | `Paper.premise_one_false` | exact | exact | **aligned** | This is the direct negation of the stated universal equality, with the same nonnegative-parameter and a+b≠1 hypotheses. Its proof can use the explicit witness despite the theorem type not exposing it. |
| Downstream n=4 prediction | `none` | exact | weaker | **gap** | No corresponding theorem appears. This is outside the stated refutation goal and is not contradicted by the n=3 witness. |

### Blind Back-Translation Discrepancies

| Severity | Item | Issue |
|---|---|---|
| **minor** | `Paper.cyclic_validity_and_threshold_definitions` | This is mathematically equivalent on the paper's domain because validity is stated to be downward closed and the threshold predicate is downward closed in n. However, the listed Lean declarations do not separately formalize the downward-closure or max-to-supremum equivalence, so the fidelity of this encoding relies on those source facts. The witness-specific supremum argument is nevertheless valid. |
| **minor** | `Paper.cyclicInequality` | This selects a convention absent from the source. It does not create a junk-value shortcut in the actual refutation because every coordinate of witnessTuple is strictly positive, and the proof of invalidity at n=3 never evaluates a zero-base real power. The n=0 totalizations in cyclicInequality and sineThreshold are excluded from the relevant length sets by explicit positivity guards. |
| **minor** | `none` | This is an omitted downstream statement, not a weakening of the main refutation. The source itself explicitly says that the n=3 witness does not refute the n=4 biconditional, so its omission from this refutation package is defensible. |

## Formalization Notes

- The n=3 witness, cyclic order, exponents, threshold quotient, and strict inequality direction all match the source exactly.
- The use of WithTop ℕ correctly represents finite values and infinity; explicit 0<n guards prevent n=0 totalization from entering either length set.
- The supremum encoding of N is justified mathematically by the source's downward-closure theorem and validity at n=1, although that equivalence is not separately listed as a Lean declaration.
- The supremum encoding of N* is justified by monotonicity of sin²(π/n) for n≥2 and the automatic inclusion of n=1.
- Lean fixes a convention for zero-base real powers that the paper does not specify, but all coordinates used by the counterexample are strictly positive, so the refutation does not depend on that convention.
- The separate n=4 biconditional is not formalized, but the source expressly acknowledges that the supplied n=3 witness does not refute it.

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper.lean
python3 ../../scripts/audit_lean.py .
```

## Upstream Verbatim BridgeCheck (`Paper/BridgeCheck.lean`)

`Paper/BridgeCheck.lean` (208 lines, authored and repaired 100% autonomously by `MiniMax-M4` via `python3 -m pipeline bridge`) mirrors all 8 upstream definitions (`cycNext`, `exponentC`, `cyclicSum`, `HoldsFor`, `thresholdN`, `starCond`, `thresholdNStar`, `ArrangementConjecture`) character-for-character verbatim from `google-deepmind/formal-papers-2026` (`Papers/arxiv_2610_33653/Defs.lean`), proves exact threshold equivalences (`threshold_n_eq_n` for `0 ≤ a, 0 ≤ b` including the `n = 0` boundary, and `threshold_n_star_eq_n_star`), and proves `¬ GoogleVerbatim.ArrangementConjecture` with `0 sorry`, standard 3 axioms only, and 15 official Lean linters reporting `0` issues across 73 declarations.
