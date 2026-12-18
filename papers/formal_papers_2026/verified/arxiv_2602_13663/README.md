# Cantor's Powerset Theorem, Graph-Theoretically

- **Paper ID**: `arxiv_2602_13663`
- **Source**: `https://arxiv.org/abs/2602.13663v2` (`arxiv`, `arXiv:2602.13663v2`)
- **Pipeline**: `staged` mode with `MiniMax-M4` (`11` total solver attempt(s))
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `10` declarations checked, axioms: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: `PASS` (15 linters, 0 issues)
- **Semantic Fidelity Verdict**: `minor_notes` (`blind_backtranslation`, misformalization_detected=`False`)

## Summary

The paper gives a graph-theoretic diagonal proof of Cantor's theorem: in any directed graph, the set of vertices without self-loops cannot be the outgoing neighborhood of any vertex. It extends the construction to vertices without finite closed walks of prescribed lengths, vertices without infinite outgoing paths, and intersections of the finite-walk diagonals indexed by a nonempty set of natural numbers.

## Formalization Dependency Plan

| ID | Kind | Proposed Lean Name | Depends On | Source Reference |
|---|---|---|---|---|
| `def_1` | definition | `Walk` | — | “there are no w_1,⋯,w_n with vEw_1E⋯Ew_nEv” |
| `def_2` | definition | `Outgoing` | — | “The outgoing set of a vertex v is the set of all the vertices to which v is E-connected.” |
| `def_3` | definition | `AntiDiagonal` | — | “Cantor's (anti-)diagonal set is the set of all unlooped vertices.” |
| `def_4` | definition | `FiniteDiag` | `def_1` | “Let D_n be the set of all the vertices that are not connected to themselves by an E-path of length n+1.” |
| `def_5` | definition | `InfiniteDiag` | — | “Let D_∞ be the set of all the vertices for which there is no infinite path starting from them.” |
| `def_6` | definition | `SetDiag` | `def_4` | “D_S = ⋂_{n∈S} D_n with the convention D_0 = D.” |
| `lem_1` | lemma | `walk_append` | `def_1` | “w_1E⋯Ew_nEvEw_1” in the finite-path diagonal argument |
| `lem_2` | lemma | `loop_walk` | `def_1` | “vEvE⋯EvE⋯” in the proof that looped vertices are excluded from the diagonal sets |
| `lem_3` | lemma | `closed_walk_rotate` | `def_1`, `lem_1` | “w_1E⋯Ew_nEvEw_1” in the proof for D_n and D_S |
| `lem_4` | lemma | `finiteDiag_zero` | `def_1`, `def_3`, `def_4` | “with the convention D_0 = D.” |
| `thm_1` | theorem | `antiDiagonal_ne_outgoing` | `def_2`, `def_3` | “Therefore, we have D ≠ Out(v) for each and every vertex v∈V.” |
| `thm_2` | theorem | `finiteDiag_ne_outgoing` | `def_2`, `def_4`, `lem_2`, `lem_3` | “We now prove that none of D_n/D_∞/D_S can be the outgoing set of a vertex.” |
| `thm_3` | theorem | `infiniteDiag_ne_outgoing` | `def_2`, `def_5` | “We now prove that none of D_n/D_∞/D_S can be the outgoing set of a vertex.” |
| `thm_4` | theorem | `setDiag_ne_outgoing` | `def_2`, `def_4`, `def_6`, `lem_2`, `lem_3` | “Fix S to be a nonempty set of natural numbers” and “none of D_n/D_∞/D_S can be the outgoing set of a vertex.” |
| `cor_1` | corollary | `no_surjective_to_powerset` | `def_2`, `def_3`, `thm_1` | “Cantor's Powerset Theorem, Graph--Theoretically” |

## Per-Lemma Proof Convergence (Staged Solver)

| Item ID | Lean Declaration | Status | Attempts | Time (s) | Tokens |
|---|---|---|---:|---:|---:|
| `lem_1` | `walk_append` | **proved** | 2 | 26.3 | 13357 |
| `lem_2` | `loop_walk` | **proved** | 1 | 6.9 | 8087 |
| `lem_3` | `closed_walk_rotate` | **proved** | 1 | 7.6 | 8529 |
| `lem_4` | `finiteDiag_zero` | **proved** | 1 | 16.9 | 9416 |
| `thm_1` | `antiDiagonal_ne_outgoing` | **proved** | 1 | 14.3 | 9176 |
| `thm_2` | `finiteDiag_ne_outgoing` | **proved** | 1 | 23.8 | 10351 |
| `thm_3` | `infiniteDiag_ne_outgoing` | **proved** | 1 | 28.5 | 11263 |
| `thm_4` | `setDiag_ne_outgoing` | **proved** | 2 | 44.3 | 18105 |
| `cor_1` | `no_surjective_to_powerset` | **proved** | 1 | 9.3 | 10109 |

## Semantic Alignment Report

The main constructions and non-equality results are faithfully represented, including the length offset, the n = 0 convention, infinite chains, and the essential nonemptiness of S. The Lean statements harmlessly allow empty carrier types and include the standard arbitrary-function form of Cantor's theorem. The only notable omission is the paper's explicit observation D_infinity ⊆ D_n ⊆ D for n > 0, for which no final declaration is listed.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Finite E-path notation | `Paper.Walk` | exact | exact | **aligned** | Walk E k v w correctly represents an E-walk of exactly k edges, allowing repetitions. The zero-length case is reflexivity, as needed for path concatenation. |
| Outgoing-set definition | `Paper.Outgoing` | exact | exact | **aligned** | The Lean set is precisely the collection of vertices reached by one outgoing edge from v. |
| Cantor anti-diagonal construction | `Paper.AntiDiagonal` | exact | exact | **aligned** | AntiDiagonal E is exactly the set of unlooped vertices. |
| Finite diagonal construction | `Paper.FiniteDiag` | exact | exact | **aligned** | The Lean definition excludes a closed walk of exactly n + 1 edges. This matches the paper's n intermediate vertices and the stated length n + 1. |
| Infinite diagonal construction | `Paper.InfiniteDiag` | exact | exact | **aligned** | The function f with f 0 = v and E (f n) (f (n + 1)) is exactly the paper's Nat-indexed infinite E-chain. No injectivity condition is added, correctly allowing repeated vertices. |
| Set-indexed diagonal construction | `Paper.SetDiag` | exact | exact | **aligned** | SetDiag E S is the intersection of FiniteDiag E n over n ∈ S. Since FiniteDiag E 0 is the anti-diagonal, this exactly implements the paper's convention. |
| Finite-path concatenation used implicitly in the proof | `Paper.walk_append` | exact | exact | **aligned** | The declaration correctly composes walks of lengths m and n into one of length m + n, with no hidden relation assumptions. |
| Looped vertices are outside every variant of the diagonal | `Paper.loop_walk` | exact | exact | **aligned** | A self-loop yields closed walks of every natural length by repetition, including the zero-length case by reflexivity. This supports the paper's argument for D_n, D_infinity, and D_S. |
| Rotation of a closed finite walk | `Paper.closed_walk_rotate` | exact | exact | **aligned** | From a closed walk of length n + 1 based at v, the declaration obtains the first successor u and a closed walk of the same length based at u. This is precisely the rotation used in the paper. |
| Convention D_0 = D | `Paper.finiteDiag_zero` | exact | exact | **aligned** | A one-edge closed walk at v is exactly a self-loop E v v, so FiniteDiag E 0 equals AntiDiagonal E. |
| Cantor anti-diagonal is not an outgoing set | `Paper.antiDiagonal_ne_outgoing` | exact | exact | **aligned** | The theorem states the paper's conclusion for every vertex and arbitrary relation, without invented assumptions. |
| Finite diagonal is not an outgoing set | `Paper.finiteDiag_ne_outgoing` | weaker | exact | **aligned** | The paper initially takes n positive, whereas Lean treats every n : Nat. The extra n = 0 case is exactly the anti-diagonal case and is not a misformalization. |
| Infinite diagonal is not an outgoing set | `Paper.infiniteDiag_ne_outgoing` | exact | exact | **aligned** | The theorem exactly expresses the paper's claim for D_infinity and does not require finiteness, decidability, or choice principles as hypotheses. |
| Set-indexed diagonal is not an outgoing set | `Paper.setDiag_ne_outgoing` | exact | exact | **aligned** | The explicit S.Nonempty hypothesis matches the paper and is necessary: for empty S, SetDiag E S is all of V and may equal an outgoing set. |
| Nonemptiness of the graph instances and assumptions | `Paper.nonvacuity_witness` | exact | stronger | **aligned** | The existential witness supplies a vertex, hence a nonempty carrier, together with a nonempty S and simultaneous instances of all diagonal non-equality statements. Its restriction to Type 0 is only a smallness choice and does not create vacuity. |
| Cantor's powerset theorem | `Paper.no_surjective_to_powerset` | weaker | stronger | **aligned** | This is the standard stronger form of Cantor's theorem for an arbitrary f : V → Set V. It includes empty and infinite types and is not used as a replacement for the paper's explicit graph-theoretic diagonal theorems, which are also present. |

### Blind Back-Translation Discrepancies

| Severity | Item | Issue |
|---|---|---|
| **minor** | `none` | These are valid consequences of the definitions and Paper.loop_walk, but they are not formalized as standalone declarations. This is an omitted secondary observation rather than a failure to capture the paper's main non-equality results. |
| **none** | `Paper.finiteDiag_ne_outgoing` | This is a harmless and exact extension of the paper's convention. The theorem for all natural n includes the paper's positive-n claim and additionally proves the n = 0 case. |
| **none** | `Paper.Outgoing` | A Prop-valued relation is equivalent to a subset of V². Allowing V to be empty is a harmless generalization; the graph non-equality theorems quantify over a vertex v, so every substantive graph instance is nonempty. The remaining definitions and standard Cantor theorem also remain valid for empty types. |

## Formalization Notes

- The finite-walk length convention is correct: D_n excludes closed walks of length n + 1.
- FiniteDiag E 0 = AntiDiagonal E exactly implements the paper's D_0 convention.
- InfiniteDiag correctly models infinite Nat-indexed chains and permits repeated vertices and edges.
- SetDiag is exactly the intersection over S, and its S.Nonempty theorem hypothesis faithfully matches the source.
- The empty-S behavior is not hidden: SetDiag E ∅ = V, and the main set-diagonal theorem excludes this case for good mathematical reason.
- Allowing empty Lean carrier types is a harmless extension; all graph non-equality results quantify over a vertex and therefore instantiate only nonempty carriers.
- No totalized junk values, partial operations, or vacuous False hypotheses are present.
- The paper's explicit inclusion observation D_infinity ⊆ D_n ⊆ D for n > 0 has no dedicated final theorem among the listed declarations.

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper.lean
python3 ../../../../scripts/audit_lean.py .
```
