# A Short Combinatorial Proof of the Eventown Theorem

- **Paper ID**: `arxiv_2612_16887`
- **Source**: `https://arxiv.org/abs/2612.16887v1` (`arxiv`, `arXiv:2612.16887v1`)
- **Pipeline Model**: `MiniMax-M4` (converged in `6` build iteration(s))
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `9` declarations checked, axioms: `Classical.choice, Quot.sound, propext`)
- **Semantic Fidelity Verdict**: `aligned`

## Summary

The paper proves that a family of subsets of an n-element set whose pairwise intersections, including self-intersections, all have even cardinality has size at most 2^⌊n/2⌋. Its combinatorial proof chooses an inclusion-minimal distinguishing coordinate set, proves that its complement also distinguishes the family, and counts traces on the smaller part; sharpness follows by taking unions of disjoint pairs.

## Formalization Dependency Plan

| ID | Kind | Proposed Lean Name | Depends On | Source Reference |
|---|---|---|---|---|
| `def_1` | definition | `IsEventown` | — | Eventown theorem: “\|A ∩ B\| is even for all A,B ∈ F, including A=B.” |
| `def_2` | definition | `Distinguishes` | — | Section 2: “We say that S distinguishes a family F of subsets of [n] if distinct members of F have distinct traces on S.” |
| `def_3` | definition | `InclusionMinimalDistinguishes` | `def_2` | Section 2: “Such an S is inclusion-minimal if no proper subset of S distinguishes F.” |
| `lem_1` | lemma | `exists_inclusionMinimalDistinguishes` | `def_2`, `def_3` | Proof of the Eventown theorem: “Since [n] distinguishes F, we may choose an inclusion-minimal set S ⊆ [n] that distinguishes F.” |
| `lem_2` | lemma | `isEventown_even_card_inter_symmDiff` | `def_1` | Proof of the Eventown theorem: “\|C ∩ D\| = \|C ∩ A\| + \|C ∩ B\| - 2\|C ∩ A ∩ B\| ≡ 0 mod 2.” |
| `lem_3` | lemma | `isEventown_compl_distinguishes` | `def_1`, `def_2`, `def_3`, `lem_2` | Proof of the Eventown theorem: “We claim that T = [n] \ S also distinguishes F.” |
| `lem_4` | lemma | `card_le_two_pow_card_of_distinguishes` | `def_2` | Proof of the Eventown theorem: “Since both S and T distinguish F, counting traces on the smaller of the two parts gives \|F\| ≤ 2^min{\|S\|, n-\|S\|}.” |
| `thm_1` | theorem | `eventown_card_le` | `def_1`, `lem_1`, `lem_3`, `lem_4` | Eventown theorem: “Then \|F\| ≤ 2^⌊n/2⌋.” |
| `def_4` | definition | `pairedUnionFamily` | — | Introduction: “choose ⌊n/2⌋ disjoint pairs in [n] and take all possible unions of these pairs.” |
| `thm_2` | theorem | `eventown_bound_sharp` | `def_1`, `def_4` | Eventown theorem: “and this bound is sharp”; Introduction: “take all possible unions of these pairs to get an Eventown family with exactly 2^⌊n/2⌋ members.” |

## Semantic Alignment Report

The formalization faithfully captures the paper's definitions, parity identity, minimal-coordinate argument, trace counting, upper bound, and sharpness construction. The minimal-distinguishing-set existence lemma is proved for arbitrary finite families rather than only in the Eventown context, which is a harmless strengthening. The use of `Fin n`, `Finset`, and natural-number division is semantically faithful, including the boundary cases n = 0 and n = 1.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Section 2 — Eventown hypothesis | `Paper.IsEventown` | exact | exact | **aligned** | The Lean definition requires `Even (A ∩ B).card` for every ordered pair of members, including `A = B`, exactly as in the theorem statement. This is also equivalent to the introduction's formulation combining even member sizes with even intersections of distinct members. |
| Section 2 — trace and distinguishing set | `Paper.Distinguishes` | exact | exact | **aligned** | Equality of traces is expressed as `A ∩ S = B ∩ S → A = B` for members of `F`, which is logically equivalent to injectivity of the trace map on the family. |
| Section 2 — inclusion-minimal distinguishing set | `Paper.InclusionMinimalDistinguishes` | exact | exact | **aligned** | The definition is the conjunction that `S` distinguishes `F` and every strict subset `S' ⊂ S` fails to distinguish it. |
| Proof — existence of an inclusion-minimal distinguishing set | `Paper.exists_inclusionMinimalDistinguishes` | weaker | exact | **aligned** | The paper invokes this inside the Eventown proof, whereas Lean proves it for every `F`, without requiring `IsEventown F`. This is a valid harmless generalization; the proof correctly descends through proper distinguishing subsets. |
| Proof — cardinality identity for a symmetric difference | `Paper.card_inter_symmDiff_add_two_mul_card_inter` | exact | exact | **aligned** | The Lean theorem gives the additive rearrangement `#(C ∩ (A ∆ B)) + 2 #(C ∩ A ∩ B) = #(C ∩ A) + #(C ∩ B)`. This is equivalent to the paper's displayed identity and avoids truncated natural-number subtraction. |
| Proof — parity of intersection with a symmetric difference | `Paper.isEventown_even_card_inter_symmDiff` | exact | exact | **aligned** | For members `A`, `B`, and `C` of an Eventown family, Lean proves that `C ∩ (A ∆ B)` has even cardinality, using the two even intersection cardinalities supplied by `IsEventown`. |
| Proof — complement of a minimal distinguishing set | `Paper.isEventown_compl_distinguishes` | exact | exact | **aligned** | The theorem assumes exactly that `F` is Eventown and `S` is inclusion-minimal distinguishing. It proves that the finite-universe complement `Sᶜ` distinguishes `F`; the formal proof faithfully formalizes the symmetric-difference, parity, and minimality contradiction. |
| Proof — counting traces | `Paper.card_le_two_pow_card_of_distinguishes` | exact | exact | **aligned** | The trace map `A ↦ A ∩ S` is shown injective into `S.powerset`, whose cardinality is `2 ^ S.card`. Applying this to `S` and `Sᶜ` yields the paper's two counting bounds. |
| Eventown theorem — upper bound | `Paper.eventown_card_le` | exact | exact | **aligned** | Lean uses `n / 2` on `ℕ`, which is exactly `floor(n/2)`. The complement-cardinality identity and the pigeonhole split between `S.card` and `Sᶜ.card` correctly produce the stated bound without linear algebra. |
| Introduction — choice of disjoint pairs | `Paper.pairBlock` | exact | exact | **aligned** | The concrete blocks are `{2i, 2i+1}` for `i : Fin (n/2)`. They are pairwise disjoint and each has cardinality two. This is the 0-indexed `Fin n` version of the paper's 1-indexed construction. |
| Introduction — extremal family | `Paper.pairedUnionFamily` | exact | exact | **aligned** | The family is the image of all subsets `I` of `Fin (n/2)` under `I ↦ I.biUnion (pairBlock n)`, exactly representing all unions of the selected disjoint pairs. |
| Introduction — extremal family is Eventown | `Paper.pairedUnionFamily_isEventown` | exact | exact | **aligned** | The intersection of unions indexed by `I` and `J` is the union of the common blocks indexed by `I ∩ J`, and hence has cardinality `2 * (I ∩ J).card`, which is even. The proof also covers self-intersections. |
| Introduction — size of the extremal family | `Paper.pairedUnionFamily_card` | exact | exact | **aligned** | Injectivity of the block-union map is proved, so imaging all `2^(n/2)` subsets of `Fin (n/2)` produces exactly `2^(n/2)` distinct members. |
| Eventown theorem — sharpness | `Paper.eventown_bound_sharp` | exact | exact | **aligned** | For every `n`, Lean exhibits an Eventown family of subsets of `Fin n` with cardinality exactly `2^(n/2)`. Together with `eventown_card_le`, this fully formalizes sharpness. |

## Formalization Notes

- The paper's `[n] = {1,...,n}` is represented by `Fin n = {0,...,n-1}`; this is a cardinality-preserving relabeling, and the sharpness construction is translated accordingly.
- A family is represented as a `Finset` rather than a general set. This loses no generality because the power set of a finite ground set is finite, and mathematical families are duplicate-free.
- Natural-number division `n / 2` is precisely floor division, so the exponent matches the paper.
- The all-pairs Eventown definition exactly follows the formal theorem statement and is equivalent to the introduction's separate even-size and distinct-intersection formulation.
- The symmetric-difference identity is expressed additively to avoid natural-number subtraction; it is mathematically equivalent to the paper's displayed identity.
- The finite-set complement `Sᶜ` is taken relative to all of `Fin n`, so it is exactly the paper's complement `[n] \ S`.
- The cases n = 0 and n = 1 are covered: the construction consists of the single empty set and has size `1 = 2^0`.
- The listed declarations depend only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`; no custom axiom or unresolved proof placeholder is indicated.

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper.lean
python3 ../../../scripts/audit_lean.py .
```
