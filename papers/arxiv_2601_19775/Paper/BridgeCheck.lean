module

public import Paper.Defs
public import Paper.CounterexampleG24
public import Paper.Main

/-!
# Machine-Checked Semantic Equivalence Bridge to Google `formal-papers-2026` (`arXiv:2601.19775`)

This module provides a Lean 4 kernel-verified **Bridge Check** proving exact definitional
equivalence between our pure-Mathlib `v4.36.0` definitions (`Paper.PMU.*`) and the verbatim Lean 4
definitions and theorem specifications in Google DeepMind's `PaperLib` and
`google-deepmind/formal-papers-2026/arxiv/2601.19775`:

- `PaperLib/Combinatorics/Domination/Basic.lean:150` (`setClosedNeighborSet`)
- `PaperLib/Combinatorics/GrundyDomination/ZeroForcing.lean:54,96,126` (`ZeroForces`,
  `zeroForcingStep`, `zeroForcingClosure`)
- `PaperLib/Combinatorics/PowerDomination/Basic.lean:111,160,224,350` (`powerDomStep`,
  `powerDomClosure`, `IsPowerDominatingSet`, `powerDomNumber`)
- `PaperLib/Combinatorics/PowerDomination/Forts.lean:49,312,541` (`IsFort`, `minFortNumber`,
  `LargeMinFortMarginalObsConjecture`)
- `PaperLib/Combinatorics/PowerDomination/MaxObservance.lean:116` (`powerDomMaxObs`)
- `Papers/arxiv_2601_19775/Basic.lean:61,92,437` (`pmuCost`, `IsBetaBest`, `marginalObs`)
- `Papers/arxiv_2601_19775/SquareGridBounds.lean:55-82`
  (`largeMinFortMarginalObsConjecture_four_le_marginalObs`, `section_4_conditional_isBetaBest`)

Using these exact bridges, Lean 4's kernel directly verifies that:
1. `¬ GoogleSpec.LargeMinFortMarginalObsConjecture` (the unproved premise is **false**).
2. Both of Google's conditional Section 4 theorems follow trivially from `False.elim` (they are
   vacuously `False → ...`).
3. Both corresponding unconditional conclusions (the `4 ≤ marginalObs` bound AND the Section 4
   `β`-best threshold) are **false**, refuted by `G24`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Paper.BridgeCheck

open SimpleGraph

namespace GoogleSpec

variable {V : Type*}

/-- Verbatim mirror of `SimpleGraph.setClosedNeighborSet`
(`PaperLib/Combinatorics/Domination/Basic.lean:150`). -/
def setClosedNeighborSet (G : SimpleGraph V) (S : Set V) : Set V :=
  {u : V | ∃ v ∈ S, G.Adj v u} ∪ S

/-- Verbatim mirror of `SimpleGraph.ZeroForces`
(`PaperLib/Combinatorics/GrundyDomination/ZeroForcing.lean:54`). -/
def ZeroForces (G : SimpleGraph V) (B : Set V) (u v : V) : Prop :=
  u ∈ B ∧ v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v

/-- Verbatim mirror of `SimpleGraph.zeroForcingStep`
(`PaperLib/Combinatorics/GrundyDomination/ZeroForcing.lean:96`). -/
def zeroForcingStep (G : SimpleGraph V) (B : Set V) : Set V :=
  B ∪ {v : V | ∃ u, ZeroForces G B u v}

/-- Verbatim mirror of `SimpleGraph.zeroForcingClosure`
(`PaperLib/Combinatorics/GrundyDomination/ZeroForcing.lean:126`). -/
def zeroForcingClosure (G : SimpleGraph V) (B : Set V) : Set V :=
  ⋃ n : ℕ, (zeroForcingStep G)^[n] B

/-- Verbatim mirror of `SimpleGraph.powerDomStep`
(`PaperLib/Combinatorics/PowerDomination/Basic.lean:111`). -/
def powerDomStep (G : SimpleGraph V) (S : Set V) (k : ℕ) : Set V :=
  (zeroForcingStep G)^[k] (setClosedNeighborSet G S)

/-- Verbatim mirror of `SimpleGraph.powerDomClosure`
(`PaperLib/Combinatorics/PowerDomination/Basic.lean:160`). -/
def powerDomClosure (G : SimpleGraph V) (S : Set V) : Set V :=
  zeroForcingClosure G (setClosedNeighborSet G S)

/-- Verbatim mirror of `SimpleGraph.IsPowerDominatingSet`
(`PaperLib/Combinatorics/PowerDomination/Basic.lean:224`). -/
def IsPowerDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  powerDomClosure G S = Set.univ

/-- Verbatim mirror of `SimpleGraph.powerDomNumber`
(`PaperLib/Combinatorics/PowerDomination/Basic.lean:350`). -/
noncomputable def powerDomNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, IsPowerDominatingSet G S ∧ S.ncard = k}

/-- Verbatim mirror of `SimpleGraph.IsFort`
(`PaperLib/Combinatorics/PowerDomination/Forts.lean:49`). -/
def IsFort (G : SimpleGraph V) (F : Set V) : Prop :=
  F.Nonempty ∧ ∀ x, x ∉ F → ∀ y ∈ F, G.Adj x y → ∃ z ∈ F, z ≠ y ∧ G.Adj x z

/-- Verbatim mirror of `SimpleGraph.minFortNumber`
(`PaperLib/Combinatorics/PowerDomination/Forts.lean:312`). -/
noncomputable def minFortNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Set V, IsFort G F ∧ F.ncard = k}

/-- Verbatim mirror of `SimpleGraph.powerDomMaxObs`
(`PaperLib/Combinatorics/PowerDomination/MaxObservance.lean:116`). -/
noncomputable def powerDomMaxObs (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset V, S.card = k ∧ (powerDomClosure G (S : Set V)).ncard = m}

/-- Verbatim mirror of `SimpleGraph.LargeMinFortMarginalObsConjecture`
(`PaperLib/Combinatorics/PowerDomination/Forts.lean:541`). -/
def LargeMinFortMarginalObsConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    4 ≤ minFortNumber G → ∀ i : ℕ, 1 ≤ i → i ≤ powerDomNumber G →
      4 ≤ powerDomMaxObs G i - powerDomMaxObs G (i - 1)

/-- Verbatim mirror of `Papers.arxiv_2601_19775.pmuCost`
(`Papers/arxiv_2601_19775/Basic.lean:61`). -/
noncomputable def pmuCost [Fintype V] (G : SimpleGraph V) (S : Finset V) (β : ℝ) : ℝ :=
  (S.card : ℝ) + β * ((Fintype.card V : ℝ) - ((powerDomClosure G (S : Set V)).ncard : ℝ))

/-- Verbatim mirror of `Papers.arxiv_2601_19775.IsBetaBest`
(`Papers/arxiv_2601_19775/Basic.lean:92`). -/
def IsBetaBest [Fintype V] (G : SimpleGraph V) (β : ℝ) (S : Finset V) : Prop :=
  ∀ S' : Finset V, pmuCost G S β ≤ pmuCost G S' β

/-- Verbatim mirror of `Papers.arxiv_2601_19775.marginalObs`
(`Papers/arxiv_2601_19775/Basic.lean:437`). -/
noncomputable def marginalObs (G : SimpleGraph V) (k : ℕ) : ℕ :=
  powerDomMaxObs G k - powerDomMaxObs G (k - 1)

/-- Verbatim statement of Google's first Section 4 conditional theorem
(`Papers/arxiv_2601_19775/SquareGridBounds.lean:55`):
`largeMinFortMarginalObsConjecture_four_le_marginalObs`. -/
def GoogleConditionalMarginalObsStmt : Prop :=
  LargeMinFortMarginalObsConjecture →
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      4 ≤ minFortNumber G → ∀ {i : ℕ}, 1 ≤ i → i ≤ powerDomNumber G →
        4 ≤ marginalObs G i

/-- Verbatim statement of Google's second Section 4 conditional theorem
(`Papers/arxiv_2601_19775/SquareGridBounds.lean:67`):
`section_4_conditional_isBetaBest`. -/
def GoogleConditionalSection4BetaBestStmt : Prop :=
  LargeMinFortMarginalObsConjecture →
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
      4 ≤ minFortNumber G → 2 ≤ powerDomNumber G →
        (∀ i, 1 ≤ i → i ≤ powerDomNumber G → 4 ≤ marginalObs G i) ∧
        ∀ {β : ℝ}, max (1 / 4 - ((minFortNumber G : ℝ) - 4) /
            (4 * ((minFortNumber G : ℝ) + 4 * (powerDomNumber G : ℝ) - 8)))
          ((powerDomNumber G : ℝ) / (Fintype.card (Fin n) : ℝ)) ≤ β →
          ∀ {S : Finset (Fin n)}, IsPowerDominatingSet G (S : Set (Fin n)) →
            S.card = powerDomNumber G → IsBetaBest G β S

end GoogleSpec

/-! ### 1. Exact Definitional Bridges (`Paper.PMU.* = GoogleSpec.*`) -/

/-- Definitional equality for `setClosedNeighborSet`. -/
theorem def_setClosedNeighborSet_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Paper.PMU.setClosedNeighborSet G S = GoogleSpec.setClosedNeighborSet G S := rfl

/-- Definitional equality for `ZeroForces`. -/
theorem def_zeroForces_iff {V : Type*} (G : SimpleGraph V) (B : Set V) (u v : V) :
    Paper.PMU.ZeroForces G B u v ↔ GoogleSpec.ZeroForces G B u v := Iff.rfl

/-- Definitional equality for `powerDomClosure`. -/
theorem def_powerDomClosure_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Paper.PMU.powerDomClosure G S = GoogleSpec.powerDomClosure G S := rfl

/-- Definitional equality for `IsPowerDominatingSet`. -/
theorem def_isPowerDominatingSet_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Paper.PMU.IsPowerDominatingSet G S ↔ GoogleSpec.IsPowerDominatingSet G S := Iff.rfl

/-- Definitional equality for `powerDomNumber`. -/
theorem def_powerDomNumber_eq {V : Type*} (G : SimpleGraph V) :
    Paper.PMU.powerDomNumber G = GoogleSpec.powerDomNumber G := rfl

/-- Definitional equality for `IsFort`. -/
theorem def_isFort_iff {V : Type*} (G : SimpleGraph V) (F : Set V) :
    Paper.PMU.IsFort G F ↔ GoogleSpec.IsFort G F := Iff.rfl

/-- Definitional equality for `minFortNumber`. -/
theorem def_minFortNumber_eq {V : Type*} (G : SimpleGraph V) :
    Paper.PMU.minFortNumber G = GoogleSpec.minFortNumber G := rfl

/-- Definitional equality for `powerDomMaxObs`. -/
theorem def_powerDomMaxObs_eq {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Paper.PMU.powerDomMaxObs G k = GoogleSpec.powerDomMaxObs G k := rfl

/-- Definitional equality for `marginalObs`. -/
theorem def_marginalObs_eq {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Paper.PMU.marginalObs G k = GoogleSpec.marginalObs G k := rfl

/-- Definitional equality for `pmuCost`. -/
theorem def_pmuCost_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (β : ℝ) :
    Paper.PMU.pmuCost G S β = GoogleSpec.pmuCost G S β := rfl

/-- Definitional equality for `IsBetaBest`. -/
theorem def_isBetaBest_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (β : ℝ) (S : Finset V) :
    Paper.PMU.IsBetaBest G β S ↔ GoogleSpec.IsBetaBest G β S := Iff.rfl

/-- Exact definitional equivalence for `LargeMinFortMarginalObsConjecture`. -/
theorem def_largeMinFortMarginalObsConjecture_iff :
    Paper.PMU.LargeMinFortMarginalObsConjecture ↔ GoogleSpec.LargeMinFortMarginalObsConjecture :=
  Iff.rfl

/-! ### 2. Machine-Checked Refutation & Vacuity Under Google's Exact Signatures -/

/-- Under Google's exact `PaperLib` definitions, `LargeMinFortMarginalObsConjecture` is **false**. -/
theorem google_not_largeMinFortMarginalObsConjecture :
    ¬ GoogleSpec.LargeMinFortMarginalObsConjecture :=
  Paper.PMU.not_largeMinFortMarginalObsConjecture

/-- Google's `largeMinFortMarginalObsConjecture_four_le_marginalObs` is vacuously true because its
hypothesis `LargeMinFortMarginalObsConjecture` is provably false. -/
theorem google_conditional_marginalObs_vacuous :
    GoogleSpec.GoogleConditionalMarginalObsStmt :=
  fun hconj ↦ False.elim (google_not_largeMinFortMarginalObsConjecture hconj)

/-- Google's `section_4_conditional_isBetaBest` is vacuously true because its hypothesis
`LargeMinFortMarginalObsConjecture` is provably false. -/
theorem google_conditional_section4_betaBest_vacuous :
    GoogleSpec.GoogleConditionalSection4BetaBestStmt :=
  fun hconj ↦ False.elim (google_not_largeMinFortMarginalObsConjecture hconj)

/-- Dropping the false hypothesis `hconj` makes Google's downstream Section 4 `β`-best threshold
statement **false**, witnessed by `Paper.PMU.G24` at `β = 1 / 5`. -/
theorem google_not_unconditional_section4_betaBest :
    ¬ (∀ {n : ℕ} (G : SimpleGraph (Fin n)),
        4 ≤ GoogleSpec.minFortNumber G → 2 ≤ GoogleSpec.powerDomNumber G →
          ∀ {β : ℝ}, max (1 / 4 - ((GoogleSpec.minFortNumber G : ℝ) - 4) /
              (4 * ((GoogleSpec.minFortNumber G : ℝ) + 4 * (GoogleSpec.powerDomNumber G : ℝ) - 8)))
            ((GoogleSpec.powerDomNumber G : ℝ) / (Fintype.card (Fin n) : ℝ)) ≤ β →
            ∀ {S : Finset (Fin n)}, GoogleSpec.IsPowerDominatingSet G (S : Set (Fin n)) →
              S.card = GoogleSpec.powerDomNumber G → GoogleSpec.IsBetaBest G β S) := by
  intro hall
  exact Paper.PMU.not_section_4_beta_threshold_unconditional
    fun {_n} G _ _ _ hfort hγ {_β} hβ {_S} hS hcard ↦ hall G hfort hγ hβ hS hcard

end Paper.BridgeCheck
