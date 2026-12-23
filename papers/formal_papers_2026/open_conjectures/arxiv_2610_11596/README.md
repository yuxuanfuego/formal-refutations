# On the Graph Corresponding to Center of Distances of Metric Space

- **Paper ID**: `arxiv_2610_11596`
- **Source**: `https://arxiv.org/abs/2610.11596v1` (`arxiv`, `arXiv:2610.11596v1`)
- **Pipeline**: `staged_refutation` mode with `MiniMax-M4` (`12` total solver attempt(s))
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `33` declarations checked across `Paper.Main` + `Paper.BridgeCheck`, axioms: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: `PASS` (15 linters, 0 issues)
- **Semantic Fidelity Verdict**: `minor_notes` (`blind_backtranslation`, misformalization_detected=`False`)

## Summary

Dual-track formal refutation (unproved_premise): disproved `Section 4 “Expected results”, Conjecture skin`. The paper states the target as Conjecture `skin`, so an order outside {1,2,4} satisfying the metric, completeness, and |C(X)|=|X| conditions directly refutes the paper's polarity. Round 3 implements the definitions correctly: its center is the intersection of all distance rows, completeness means every off-diagonal distance is central, and k-centrality means exactly |C|=64; all computations use exact integers, and the triangle inequality follows because positive distances lie in [100,199], so a two-edge sum is at least 200. Although the displayed matrix is visually truncated, the executed script printed the witness, and the complete first row together with the formula D[i][j]=L[(i xor j)-1] uniquely specifies every entry. There is no omitted ultrametric or other standing restriction in the target conjecture.

## Formalization Dependency Plan

| ID | Kind | Proposed Lean Name | Depends On | Source Reference |
|---|---|---|---|---|
| `lem_1` | proposition | `premise1_statement` | — |  |
| `lem_2` | lemma | `xor_fin64_closure_and_injectivity` | `lem_1` |  |
| `lem_3` | proposition | `xor_metric_witness` | `lem_2` |  |
| `lem_4` | theorem | `xor_metric_witness_is_metric` | `lem_2`, `lem_3` |  |
| `lem_5` | lemma | `xor_metric_row_values` | `lem_2`, `lem_3` |  |
| `lem_6` | theorem | `xor_metric_center_eq` | `lem_4`, `lem_5` |  |
| `lem_7` | theorem | `xor_metric_center_card` | `lem_6` |  |
| `lem_8` | theorem | `xor_metric_central_graph_complete` | `lem_5`, `lem_6` |  |
| `lem_9` | theorem | `not_premise_1` | `lem_1`, `lem_4`, `lem_7`, `lem_8` |  |

## Per-Lemma Proof Convergence (Staged Solver)

| Item ID | Lean Declaration | Status | Attempts | Time (s) | Tokens |
|---|---|---|---:|---:|---:|
| `lem_1` | `premise1_statement` | **proved** | 1 | 4.2 | 11431 |
| `lem_2` | `xor_fin64_closure_and_injectivity` | **proved** | 2 | 88.1 | 26255 |
| `lem_3` | `xor_metric_witness` | **proved** | 1 | 11.9 | 12159 |
| `lem_4` | `xor_metric_witness_is_metric` | **proved** | 1 | 83.1 | 22266 |
| `lem_5` | `xor_metric_row_values` | **proved** | 1 | 508.8 | 48870 |
| `lem_6` | `xor_metric_center_eq` | **proved** | 2 | 45.5 | 24227 |
| `lem_7` | `xor_metric_center_card` | **proved** | 1 | 12.5 | 14630 |
| `lem_8` | `xor_metric_central_graph_complete` | **proved** | 1 | 10.8 | 14523 |
| `nonvacuity_witness` | `nonvacuity_witness` | **proved** | 1 | 7.0 | 14218 |
| `lem_9` | `not_premise_1` | **proved** | 1 | 7.0 | 14353 |

## Dual-Track Counterexample Triage

- **Flipped to Refutation (`¬ Claim`)**: `True` (trigger: `unproved_premise`, target: `premise_1`)

| Target ID | Trigger | Verdict | Rounds | Downstream Refuted | Summary |
|---|---|---|---:|---|---|
| `premise_1` | `unproved_premise` | **Disproved** | 3 | `False` | The paper states the target as Conjecture `skin`, so an order outside {1,2,4} satisfying the metric, completeness, and \|C(X)\|=\|X\| conditions directly refutes the paper's polarity. Round 3 implements the definitions c |

## Semantic Alignment Report

The formal negation, definitions used on the nonempty finite domain, and the Fin 64 XOR counterexample align with the paper; in particular, the metric, center cardinality, graph completeness, and nonvacuity results are all present. The only caveats concern behavior or scope outside the paper's theorem domain: IsMetricOn does not encode nonemptiness, and the Finset-based center is specialized to finite types and differs from the set-comprehension definition on an empty type.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Metric definition | `Paper.IsMetricOn` | weaker | exact | **minor_note** | All three metric axioms and the nonnegative-real codomain match. Nonemptiness is supplied separately by skinClaim rather than built into IsMetricOn. |
| Distance-center definition | `Paper.distanceCenter` | stronger | weaker | **minor_note** | The Finset union-and-filter construction is exactly the intersection of column value sets on nonempty finite X. It is not the paper's general infinite-set realization and has different vacuous behavior at empty X, but those cases lie outside the refuted claim. |
| Central-graph definition | `Paper.centralGraph` | exact | exact | **aligned** | Adjacency is explicitly restricted to distinct vertices, and membership in the distance center is checked using the same metric. |
| Complete-graph definition | `Paper.IsCompleteGraph` | exact | exact | **aligned** | The universal implication over distinct vertices exactly implements completeness, including the vacuous empty and singleton cases. |
| Refuted claim | `Paper.skinClaim` | exact | exact | **aligned** | The formal statement quantifies over finite nonempty types, existentially quantifies the metric and its proof, requires completeness and \|C(X)\|=\|X\|, and uses the exact right-hand set {1,2,4}. Since k=\|X\| in the paper, omitting a separate k parameter is exact. |
| Cleaner Fin 64 XOR witness | `Paper.xorMetricWitness` | exact | exact | **aligned** | The Lean witness uses 0 on the diagonal and 100 plus the underlying XOR value off the diagonal, exactly matching the paper's explicitly permitted cleaner witness rather than the displayed random-length witness. |
| Metric verification for the Fin 64 witness | `Paper.xor_metric_witness_is_metric` | exact | exact | **aligned** | The theorem proves the full custom metric predicate for the cleaner witness. Its off-diagonal range is actually 101 through 163, which makes the stated two-edge lower bound even stronger. |
| Row-value identity | `Paper.xor_metric_row_values` | exact | exact | **aligned** | The theorem identifies every row's value set with the image of xorCenterValue over Fin 64, which is the required XOR-translation invariance. The Finset image appropriately states equality of value sets rather than multiplicities. |
| Center identity and cardinality | `Paper.xor_metric_center_eq` | exact | exact | **aligned** | For the cleaner witness, xorCenterValue has image {0,101,...,163}; the theorem also proves injectivity, so the 64 parameter values yield 64 distinct center values. |
| Order-64 cardinality and exclusion | `Paper.xor_metric_center_card` | exact | exact | **aligned** | The theorem explicitly proves both the center cardinality 64 and the failure of membership in {1,2,4}. |
| Completeness of the witness central graph | `Paper.xor_metric_central_graph_complete` | exact | exact | **aligned** | The theorem proves that every pair of distinct Fin 64 vertices is adjacent in the central graph. |
| Nonvacuous counterexample | `Paper.nonvacuity_witness` | exact | exact | **aligned** | The theorem provides a nonempty Fin 64 type and an actual metric satisfying graph completeness and \|C(X)\|=\|X\|. Although the existential is not syntactically forced to name xorMetricWitness, the accompanying XOR theorems verify that concrete witness. |
| Refutation goal | `Paper.not_premise_1` | exact | exact | **aligned** | This is the required unconditional negation of skinClaim, supported by the independently stated Fin 64 metric, center-cardinality, completeness, and nonvacuity results. |

### Blind Back-Translation Discrepancies

| Severity | Item | Issue |
|---|---|---|
| **minor** | `Paper.IsMetricOn` | The three mathematical clauses match exactly, but nonemptiness is omitted from the predicate. This does not alter the formalized claim because skinClaim explicitly quantifies only over types with Nonempty X. |
| **minor** | `Paper.distanceCenter` | On every nonempty finite X, this is exactly the paper's set. It is a finite-type specialization of the general definition, and on empty X it returns the empty finset rather than the vacuous set of all nonnegative reals; neither issue affects skinClaim, which excludes empty types and is specifically finite. |
| **none** | `Paper.centralGraph` | This is exact on the finite nonempty types used by the claim. The metric proof is used only to discharge SimpleGraph symmetry and does not alter adjacency. |

## Formalization Notes

- The theorem-level formalization excludes n=0 through Nonempty X, matching the paper's metric convention and explicit Refutation Goal.
- The finite Finset realization of the center is exact on the theorem's nonempty finite domain.
- The explicit diagonal and r=0 branches are intended parts of the metric and center coding, not junk-value shortcuts.
- The proof uses only standard Lean axioms plus classical choice; the reported declarations do not rely on native_decide, bv_decide, or an unsound computational trust extension.
- Paper.premise1_statement is only a definitional unfolding/equational restatement of skinClaim and is not incorrectly presented as a proof of the positive classification.
- The theorem named xor_fin64_closure_and_injectivity directly states the zero-kernel characterization rather than full injectivity, but xor_metric_row_values supplies the concrete row-image result needed for the refutation.

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper.lean
python3 ../../scripts/audit_lean.py .
```

## Upstream Bridge Check (`Paper/BridgeCheck.lean`)

Generated and verified 100% autonomously by `MiniMax-M4` via `python3 -m pipeline bridge`:
- Mirrors all six upstream definitions from `google-deepmind/formal-papers-2026` (`arxiv/2610.11596` `Defs.lean` & `Conjectures.lean`) verbatim: `centerOfDistances`, `centralGraph`, `IsKCentral`, `AdmitsCompleteKCentralOfOrder`, `CompleteSelfCentralConjectureFor`, and `CompleteSelfCentralConjecture`.
- Constructs a genuine Mathlib `MetricSpace (Fin 64)` (`xorMetricSpace`) from the `Paper.Main` XOR witness $D(i, j) = 100 + (i \oplus j)$ and proves `AdmitsCompleteKCentralOfOrder 64`, `¬ CompleteSelfCentralConjectureFor (Fin 64)`, and `¬ CompleteSelfCentralConjecture` under standard Lean axioms (`0` linter issues across 87 declarations).
