# Rank Duality of Circulant Matrices from Primitive Roots

- **Paper ID**: `arxiv_2601_10757`
- **Source**: `https://arxiv.org/abs/2601.10757v1` (`arxiv`, `arXiv:2601.10757v1`)
- **Pipeline**: `staged_refutation` mode with `MiniMax-M4` (`15` total solver attempt(s))
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `10` declarations checked, axioms: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: `PASS` (15 linters, 0 issues)
- **Semantic Fidelity Verdict**: `minor_notes` (`blind_backtranslation`, misformalization_detected=`False`)

## Summary

Dual-track formal refutation (unproved_premise): disproved `Generalizations and further directions, subsection “Smith normal forms: small-p computations”`. The witness p=23, g=5 satisfies the hypotheses: 23 is an odd prime and 5 has order 22 modulo 23. The generated row is exactly the successive positive representatives of 5^j modulo 23, and the circulant construction uses right cyclic shifts as specified. Independently of the reported exact SNF, reduction modulo 3 has rank 11, whereas the conjectured SNF would have twelve diagonal entries nonzero modulo 3 and hence rank 12; this rank computation is a direct Gaussian-elimination check and is consistent with the reported factor 69=3·23. The scripts also include positive exact-SNF baselines and negative nonprimitive/rank baselines, with no inverted condition or omitted witness hypothesis apparent.

## Formalization Dependency Plan

| ID | Kind | Proposed Lean Name | Depends On | Source Reference |
|---|---|---|---|---|
| `lem_1` | proposition | `primitive_root_circulant_definitions` | — |  |
| `lem_2` | lemma | `five_is_primitive_root_mod_twenty_three` | `lem_1` |  |
| `lem_3` | lemma | `witness_row_matches_residue_representatives` | `lem_1`, `lem_2` |  |
| `lem_4` | lemma | `unimodular_smith_equivalence_preserves_mod_rank` | `lem_1` |  |
| `lem_5` | lemma | `expected_witness_diagonal_rank_mod_three` | `lem_1` |  |
| `lem_6` | lemma | `witness_circulant_kernel_certificate` | `lem_3` |  |
| `lem_7` | theorem | `witness_not_smith_equivalent_to_conjectured_diagonal` | `lem_4`, `lem_5`, `lem_6` |  |
| `lem_8` | theorem | `primitive_root_circulant_snf_conjecture_false` | `lem_2`, `lem_3`, `lem_7` |  |

## Per-Lemma Proof Convergence (Staged Solver)

| Item ID | Lean Declaration | Status | Attempts | Time (s) | Tokens |
|---|---|---|---:|---:|---:|
| `lem_2` | `five_is_primitive_root_mod_twenty_three` | **proved** | 2 | 118.3 | 25839 |
| `lem_3` | `witness_row_matches_residue_representatives` | **proved** | 2 | 123.6 | 25747 |
| `lem_4` | `unimodular_smith_equivalence_preserves_mod_rank` | **proved** | 1 | 100.0 | 18801 |
| `lem_5` | `expected_witness_diagonal_rank_mod_three` | **proved** | 3 | 165.6 | 34149 |
| `lem_6` | `witness_circulant_kernel_certificate` | **proved** | 5 | 1059.0 | 91215 |
| `lem_7` | `witness_not_smith_equivalent_to_conjectured_diagonal` | **proved** | 1 | 9.7 | 13631 |
| `lem_8` | `primitive_root_circulant_snf_conjecture_false` | **proved** | 1 | 20.8 | 14544 |

## Dual-Track Counterexample Triage

- **Flipped to Refutation (`¬ Claim`)**: `True` (trigger: `unproved_premise`, target: `premise_1`)

| Target ID | Trigger | Verdict | Rounds | Downstream Refuted | Summary |
|---|---|---|---:|---|---|
| `premise_1` | `unproved_premise` | **Disproved** | 2 | `False` | The witness p=23, g=5 satisfies the hypotheses: 23 is an odd prime and 5 has order 22 modulo 23. The generated row is exactly the successive positive representatives of 5^j modulo 23, and the circulant construction uses  |

## Semantic Alignment Report

The Lean formalization faithfully captures the paper's principal refutation: the universally quantified Smith-equivalence conjecture is false, with the valid witness p=23, g=5 and a decisive mod-3 rank obstruction. The only minor scope issues are that positiveResidue is defined on [0,p) rather than [1,p-1] globally, and the reported exact SNF containing 69 is not itself formalized; neither issue changes the refuted theorem because primitive-root powers are nonzero and the rank obstruction suffices.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Circulant construction | `Paper.rightShiftCirculant` | exact | exact | **aligned** | The entry formula row ((j+n-i) mod n) gives the first row unchanged and each subsequent row as a right cyclic shift. The n=0 fallback is irrelevant to the theorem's odd-prime domain. |
| Conjectured Smith diagonal | `Paper.conjecturedDiagonal` | exact | exact | **aligned** | For odd p=2k+1, the nonzero indices are 0 through k, with index 0 equal to 1 and indices 1 through k equal to p. This gives exactly k=(p−1)/2 copies of p and k−1=(p−3)/2 zeros. |
| Generated primitive-root row | `Paper.primitiveRootCirculant` | exact | exact | **minor_note** | The matrix definition itself is total and does not bundle primality or primitivity, but those conditions are imposed in the conjecture. Its use of the [0,p) remainder agrees with the paper on the relevant primitive-root powers because none is zero. |
| Smith-normal-form equivalence | `Paper.smithEquivalent` | exact | exact | **aligned** | Existence of integer U,V with unit determinants and U*A*V=B is the standard unimodular equivalence relation. No junk-value behavior affects the positive dimensions used. |
| Primitive-root hypothesis | `Paper.primitiveRootCirculantSNFConjecture` | exact | exact | **aligned** | For prime p, orderOf (g : ZMod p)=p−1 is equivalent to g being a generator of the nonzero residue classes. The lack of an explicit g<p bound is harmless because the coercion depends only on the residue class, and the order equality excludes zero. |
| Witness primality and oddness | `Paper.twenty_three_is_prime` | exact | exact | **aligned** | Together with Paper.twenty_three_is_odd, this verifies the numerical hypotheses on p. |
| Witness primitive-root property | `Paper.five_is_primitive_root_mod_twenty_three` | exact | exact | **aligned** | The order equality is exactly the needed primitive-root certificate in ZMod 23. |
| Explicit witness row | `Paper.witness_row_matches_residue_representatives` | exact | exact | **aligned** | The theorem connects the frozen 22-entry row to successive positive residues of 5^j modulo 23, preventing the witness circulant from being an unrelated toy matrix. |
| Rank preservation under Smith equivalence | `Paper.unimodular_smith_equivalence_preserves_mod_rank` | exact | exact | **aligned** | This is the correct general bridge from integer unimodular equivalence to equality of ranks after reduction modulo 3. |
| Expected diagonal rank obstruction | `Paper.expected_witness_diagonal_rank_mod_three` | exact | exact | **aligned** | For p=23, the expected diagonal has one entry 1 and eleven entries 23, all nonzero modulo 3, so its rank is exactly 12. |
| Witness rank obstruction | `Paper.witness_circulant_kernel_certificate` | exact | weaker | **minor_note** | The theorem proves only rank ≤ 11 rather than exact rank 11. This is nevertheless sufficient for the contradiction and directly matches the stated proof strategy of using a kernel certificate. |
| Specific non-equivalence witness | `Paper.witness_not_smith_equivalent_to_conjectured_diagonal` | exact | exact | **aligned** | The fixed 22×22 witness circulant is proved not integer-unimodularly equivalent to conjecturedDiagonal 23. |
| Main refutation goal | `Paper.primitive_root_circulant_snf_conjecture_false` | exact | exact | **aligned** | Negating the universally quantified conjecture is classically equivalent to the stated existential refutation. Although the final theorem does not expose p=23 and g=5 in its type, the supporting public witness declarations verify those values and rule out vacuity. |

### Blind Back-Translation Discrepancies

| Severity | Item | Issue |
|---|---|---|
| **minor** | `Paper.positiveResidue` | This differs at residue 0, but every exponent g^j used under the conjecture is nonzero modulo the odd prime p because orderOf (g : ZMod p) = p-1 excludes g ≡ 0. Thus the Lean row agrees with the paper's positive representatives on every input relevant to the theorem. The p=0 and p=1 totalizations are also excluded by Nat.Prime p and Odd p. |
| **minor** | `Paper.witness_not_smith_equivalent_to_conjectured_diagonal` | The exact-SNF computation is not formalized, but it is not needed for the paper's stated refutation goal. The mod-3 rank obstruction proves the required non-equivalence, so this is a minor omission of supplementary witness information rather than a change to the main theorem. |
| **none** | `Paper.witness_circulant_kernel_certificate` | The public statement does not establish the lower bound rank ≥ 11, but rank ≤ 11 is sufficient to contradict the expected rank 12 and prove non-Smith-equivalence. This weaker auxiliary conclusion does not weaken the main refutation. |

## Formalization Notes

- The right-shift convention is encoded correctly.
- The expected diagonal has the correct counts for every odd prime, including p=3.
- The orderOf criterion correctly represents primitivity for prime moduli without requiring a separate representative bound.
- The mod-3 kernel certificate proves only an upper rank bound, but that is enough to refute Smith equivalence.
- The final theorem is nonvacuous: 23 is prime and odd, 5 has order 22, the frozen row is generated from powers of 5, and the resulting circulant is not equivalent to the expected diagonal.
- Natural-subtraction and modulo-zero edge cases occur only outside the odd-prime theorem domain and do not create a junk-value proof shortcut.
- The exact SNF factor 69 is not formalized, but the principal refutation theorem is fully captured.


## Upstream BridgeCheck (`Paper/BridgeCheck.lean`)

`Paper/BridgeCheck.lean` (100% autonomously generated by MiniMax-M4) mirrors the exact upstream definitions `primRootSeq`, `primRootCirculantNat` (via pure-Mathlib `Matrix.transpose (Matrix.circulant a)`), and `smithNormalFormConjecture` from `google-deepmind/formal-papers-2026` (`arxiv/2601.10757`) verbatim in `namespace GoogleVerbatim`, and proves `GoogleVerbatim.not_google_smithNormalFormConjecture : ¬ GoogleVerbatim.smithNormalFormConjecture` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with `0` linter issues across 15 official linters.

## Mathematical Context

Exact integer Smith normal form computation for odd primes $p \le 31$ confirms that $p = 23$ is the **unique minimal counterexample prime**: the conjectured diagonal holds for all seven odd primes $p \in \{3, 5, 7, 11, 13, 17, 19\}$ (precisely the primes with relative cyclotomic class number $h^-(\mathbb{Q}(\zeta_p)) = 1$) and first fails at $p = 23$ ($h^-(\mathbb{Q}(\zeta_{23})) = 3$, giving invariant factor $69 = 3 \cdot 23$ and $\operatorname{rank}_{\mathbb{F}_3}(T_{23}) = 11 < 12$), followed by $p = 29$ ($h^- = 8$, three factors $58$) and $p = 31$ ($h^- = 9$, factor $279$).

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper.lean
python3 ../../../../scripts/audit_lean.py .
```
