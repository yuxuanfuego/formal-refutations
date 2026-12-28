# Relaxation dynamics of the Inertial Winfree model

- **Paper ID**: `arxiv_2605_01695`
- **Source**: [`https://arxiv.org/abs/2605.01695v1`](https://arxiv.org/abs/2605.01695v1) (`arxiv`)
- **Pipeline**: `staged_refutation` mode with `MiniMax-M4` (`1` total solver attempt(s))
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `40` declarations checked, axioms: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: `PASS` (15 linters, 0 issues)
- **Semantic Fidelity Verdict**: `minor_notes` (`blind_backtranslation`, misformalization_detected=`False`)

## Summary

Dual-track formal refutation (unproved_premise): disproved `Section 7, Conjecture labeled conj:weak`. The paper states the target as a positive conjecture, so an initial-data/parameter family exhibiting nonconvergence has the correct refuting polarity. The concrete exact witness has κ=1, m=1/11, N=23, all initial angles equal to π, one forcing 1/11, and one initial velocity 1/22; its three normalized quantities are respectively 1/11, 1/11, and 1/22, while the active oscillator has a strictly positive velocity lower bound. The finite rational grid alone would not disprove an existential choice of constants, but the printed universal reduction is valid: for arbitrary positive a,b,c, choose a positive rational δ<min(a,b,c), take κ=1, m=δ, active forcing δ, active initial velocity δ/2, and choose N>2/δ. The exact verifier was tested on both positive and negative baselines, and the construction uses m>0 and κ>0, so it does not exploit an omitted standing restriction; smooth globally Lipschitz ODE theory supplies a global solution, and the certificate applies to every solution with those data.

## Formalization Dependency Plan

| ID | Kind | Proposed Lean Name | Depends On | Source Reference |
|---|---|---|---|---|
| `lem_1` | proposition | `inertial_winfree_claim` | — |  |
| `lem_2` | lemma | `exists_rational_dilution_parameters` | `lem_1` |  |
| `lem_3` | lemma | `dilution_witness_hypotheses` | `lem_2` |  |
| `lem_4` | lemma | `active_oscillator_global_solution` | `lem_2` |  |
| `lem_5` | lemma | `embed_active_solution_with_frozen_oscillators` | `lem_3`, `lem_4` |  |
| `lem_6` | lemma | `frozen_oscillators_reduce_coupling` | `lem_5` |  |
| `lem_7` | lemma | `winfree_factor_upper_bound` | — |  |
| `lem_8` | lemma | `active_velocity_positive_lower_bound` | `lem_6`, `lem_7` |  |
| `lem_9` | lemma | `active_angle_tends_to_infinity` | `lem_8` |  |
| `lem_10` | theorem | `no_uniform_synchronization_thresholds` | `lem_1`, `lem_3`, `lem_5`, `lem_9` |  |

## Per-Lemma Proof Convergence (Staged Solver)

| Item ID | Lean Declaration | Status | Attempts | Time (s) | Tokens |
|---|---|---|---:|---:|---:|
| `lem_2` | `exists_rational_dilution_parameters` | **proved** | 2 | 38.9 | 19966 |
| `lem_3` | `dilution_witness_hypotheses` | **proved** | 2 | 97.2 | 25898 |
| `lem_4` | `active_oscillator_global_solution` | **proved** | 1 | 11098.7 | 835953 |
| `lem_5` | `embed_active_solution_with_frozen_oscillators` | **proved** | 1 | 152.6 | 28532 |
| `lem_6` | `frozen_oscillators_reduce_coupling` | **proved** | 2 | 30.7 | 23732 |
| `lem_7` | `winfree_factor_upper_bound` | **proved** | 2 | 35.1 | 25281 |
| `lem_8` | `active_velocity_positive_lower_bound` | **proved** | 5 | 1000.9 | 190910 |
| `lem_9` | `active_angle_tends_to_infinity` | **proved** | 5 | 557.9 | 118464 |
| `lem_10` | `no_uniform_synchronization_thresholds` | **proved** | 1 | 158.1 | 39908 |

## Dual-Track Counterexample Triage

- **Flipped to Refutation (`¬ Claim`)**: `True` (trigger: `unproved_premise`, target: `premise_2`)

| Target ID | Trigger | Verdict | Rounds | Downstream Refuted | Summary |
|---|---|---|---:|---|---|
| `premise_1` | `unproved_premise` | **Inconclusive** | 1 | `False` | The proposed parameters satisfy the coupling hypothesis: the quoted upper bound gives κ_c(𝒱) ≤ (4/(3√3))·(3√3/4)=1=κ. However, the certificate's crucial assertion q(θ)≤3√3/4 is false: at θ=3π/2, (1+cos θ)sin θ=-1, so q(θ |
| `premise_2` | `unproved_premise` | **Disproved** | 1 | `False` | The paper states the target as a positive conjecture, so an initial-data/parameter family exhibiting nonconvergence has the correct refuting polarity. The concrete exact witness has κ=1, m=1/11, N=23, all initial angles  |

## Semantic Alignment Report

The Lean formalization captures the paper’s central refutation: uniform positive thresholds are negated by a positive-mass, positive-coupling dilution construction with frozen π-oscillators and an active angle tending to +∞. The main caveat is that IsGlobalSolution requires a C² trajectory on all of ℝ rather than explicitly merely a forward solution; this is a syntactic strengthening, although the paper’s globally Lipschitz ODE setting and the constructed witness make it mathematically harmless here. Lean’s totalized division by zero appears in auxiliary definitions, but it is excluded from the main construction by NeZero N and δ > 0.

| Paper Item | Lean Declaration | Hypotheses | Conclusion | Status | Notes |
|---|---|---|---|---|---|
| Exact finite-dimensional setup and normalized hypotheses | `Paper.NormalizedBounds` | exact | exact | **aligned** | NeZero N excludes N = 0; IsAdmissible imposes m, κ ≥ 0; NormalizedBounds additionally imposes κ > 0 and the three strict normalized inequalities. |
| Coupling average | `Paper.coupling` | exact | exact | **minor_note** | The formula is exact for positive N. Its N = 0 value is Lean junk, but every system-level declaration uses NeZero N. |
| Global solution formulation | `Paper.IsGlobalSolution` | stronger | exact | **minor_note** | The equations, initial angle, and initial velocity are encoded correctly, but the Lean predicate explicitly demands C² regularity on all of ℝ. |
| Oscillator death | `Paper.OscillatorDeath` | exact | exact | **aligned** | The coordinatewise finite limits and derivative limits are both present; totalized deriv is harmless under the solution regularity hypothesis. |
| Universal rational reduction | `Paper.exists_rational_dilution_parameters` | exact | exact | **aligned** | The theorem obtains a positive rational δ below all three thresholds and a positive N satisfying 2/N < δ. |
| Dilution witness satisfies the threshold bounds | `Paper.dilution_witness_hypotheses` | exact | exact | **aligned** | For δ > 0, the constructed mass and normalized forcing/velocity norms are δ, δ, and δ/2, respectively, so all strict bounds follow from δ < min(a,b,c). |
| Frozen π-oscillator reduction | `Paper.frozen_oscillators_reduce_coupling` | exact | exact | **aligned** | The embedded passive coordinates are π and the coupling reduces to (1 + cos x)/N. The N = 1 case correctly has no passive coordinates. |
| Positive active-velocity certificate | `Paper.active_velocity_positive_lower_bound` | exact | exact | **aligned** | The differential inequality, exponential lower bound, and strict positivity conclusion match the paper's argument. |
| Active angle divergence | `Paper.active_angle_tends_to_infinity` | exact | exact | **aligned** | A positive uniform velocity floor implies divergence to +∞ and hence rules out a finite angle limit. |
| Main refutation | `Paper.no_uniform_synchronization_thresholds` | stronger | exact | **minor_note** | The negation has the correct polarity and quantifier structure. The only formal qualification is that the quantified solution predicate is all-real-time and C². |
| Concrete nonvacuity witness | `Paper.nonvacuity_witness` | weaker | weaker | **minor_note** | The declaration supplies the same parameter data for any positive N rather than explicitly specializing to N = 23, and by itself proves only data admissibility, not dynamics. Nevertheless, N = 23 is an instance, and the other declarations collectively provide a global solution and nonconvergence for the universal construction. |

### Blind Back-Translation Discrepancies

| Severity | Item | Issue |
|---|---|---|
| **minor** | `Paper.IsGlobalSolution` | Requiring an all-real-time C² trajectory is formally stronger than a basic forward-time solution predicate. In this autonomous globally Lipschitz ODE setting, solutions have the required regularity and extend globally, and the active witness is itself constructed globally, so this does not undermine the refutation. Nevertheless, no declaration shown explicitly proves the general forward-to-global extension needed to make the syntactic equivalence transparent. |
| **minor** | `Paper.IsActiveSolution` | The intended paper equation is represented exactly when δ > 0 and N > 0, as in active_oscillator_global_solution. The unrestricted definition has junk-value semantics at zero, but those cases are not used by the universal counterexample. |
| **minor** | `Paper.embed_active_solution_with_frozen_oscillators` | This is broader than the paper’s intended lemma and relies on junk division at δ = 0. It does not create vacuity or affect the main theorem, because the constructed witness uses δ > 0. |
| **none** | `Paper.OscillatorDeath` | This matches the paper in every use under IsGlobalSolution, whose C² assumption makes the derivative genuine. Although deriv is totalized when the predicate is viewed in isolation, the main implication never applies it to an irregular trajectory. |
| **none** | `Paper.no_uniform_synchronization_thresholds` | The thresholds are uniform over N, data, and parameters; positivity of N and κ, nonnegativity of mass, the three strict bounds, and the death conclusion are represented correctly. The only caveat is the all-real-time formulation of IsGlobalSolution. |

## Formalization Notes

- The main negation has the correct polarity, positive threshold quantifiers, uniformity over positive N, and strict normalized bounds.
- The forcing, coupling average, admissible mass/κ regime, initial data, and coordinatewise oscillator-death predicate agree with the paper.
- The dilution mechanism is faithfully represented: one active oscillator, all others frozen at π, κ = 1, m = δ, active forcing δ, and active initial velocity δ/2.
- The trigonometric bound, differential-inequality lower bound, and positive-velocity-to-angle-divergence step are all present.
- Junk division occurs in coupling at N = 0 and in IsActiveSolution at δ = 0, but NeZero N and δ > 0 exclude these cases from the actual refutation.
- The all-real-time C² solution predicate is a minor syntactic strengthening; it does not invalidate the constructed all-time counterexample.

## Reproducing Locally

```bash
lake exe cache get
lake build
lake env lean -DwarningAsError=true Paper/Main.lean Paper/BridgeCheck.lean Paper.lean
python3 ../../../../scripts/audit_lean.py .
```

## Upstream Bridge Check (`Paper/BridgeCheck.lean`)

Generated and verified 100% autonomously by `MiniMax-M4` via `python3 -m pipeline bridge` (`0` hand-written Lean proof lines):
- Mirrors all nine upstream definitions from `google-deepmind/formal-papers-2026` (`arxiv/2605.01695` `Defs.lean` & `VolumeAndConjectures.lean`) verbatim in pure Mathlib: `partialOrderParam`, `orderParam`, `winfreeField`, `IsInertialWinfreeSol`, `HasOscillatorDeath`, `criticalCouplingStrength`, `RefinedLyapunovConjecture`, `UniformPathwiseSyncConjecture`, and `LargeInertiaGlobalSyncConjecture`.
- Bridges the pure-Mathlib global Lipschitz ODE solution from `Paper.Main` (`active_oscillator_global_solution`, constructed from scratch via local Picard–Lindelöf uniform-step extension) into `GoogleVerbatim.IsInertialWinfreeSol`, establishes `criticalCouplingStrength (dilutionNu 23 (1/11)) ≤ 1/11 < 1` via 1D IVT, proves the integrating-factor velocity upper bound `v(t) ≤ 1` and compact $2\pi$-periodic lower bound on any candidate $C^1$ Lyapunov functional, and simultaneously certifies all three refutations in `google_all_three_conjectures_false : ¬ UniformPathwiseSyncConjecture ∧ ¬ LargeInertiaGlobalSyncConjecture ∧ ¬ RefinedLyapunovConjecture` under standard Lean axioms (`0` linter issues across 154 declarations).
