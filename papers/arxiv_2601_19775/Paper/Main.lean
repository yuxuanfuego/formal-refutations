module

public import Paper.Defs
public import Paper.CounterexampleG24
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refutation of the Section 4 Conjecture and `β`-Best Threshold (`arXiv:2601.19775`)

We prove that the 24-vertex connected graph `G24` (minimum degree `4`, `minFortNumber G24 = 6`,
`powerDomNumber G24 = 3`, `maxObs = [0, 15, 18, 24]`) simultaneously:

1. **Refutes the unproved premise `A`**: `¬ LargeMinFortMarginalObsConjecture`
   (`MObs(G24; 2) = 18 - 15 = 3 < 4` despite `minFortNumber G24 = 6 ≥ 4` and `2 ≤ γ_P(G24) = 3`).
2. **Establishes vacuity of the conditional Section 4 theorems**: any implication taking
   `LargeMinFortMarginalObsConjecture` as a hypothesis (such as Google DeepMind's
   `Papers.arxiv_2601_19775.largeMinFortMarginalObsConjecture_four_le_marginalObs` and
   `Papers.arxiv_2601_19775.section_4_conditional_isBetaBest`) is vacuously `False → ...`.
3. **Refutes the downstream Section 4 `β`-best threshold itself**: on `G24`, the Section 4 formula
   evaluates to `max (1/4 - (6 - 4) / (4*(6 + 4*3 - 8))) (3/24) = 1/5`, yet for every `β < 2/9`
   (including every `β ∈ [1/5, 2/9)`), placing a single PMU at the hub `{0}` strictly beats every
   minimum power dominating set (`1 + 9 β < 3`), so NO minimum power dominating set is `β`-best.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Paper.PMU

open SimpleGraph

/-- **Main Theorem 1 (Refutation of Unproved Premise `A`)**:
`LargeMinFortMarginalObsConjecture` is **false**, witnessed by the 24-vertex connected graph `G24`
with `minFortNumber G24 = 6 ≥ 4`, `powerDomNumber G24 = 3`, and `marginalObs G24 2 = 3 < 4`. -/
theorem not_largeMinFortMarginalObsConjecture : ¬ LargeMinFortMarginalObsConjecture := by
  intro hconj
  have h4 := hconj G24 (by rw [G24_minFortNumber_eq_six]; omega) 2 (by omega)
    (by rw [G24_powerDomNumber_eq_three]; omega)
  have hsub : (2 - 1 : ℕ) = 1 := rfl
  rw [hsub, G24_powerDomMaxObs_two_eq, G24_powerDomMaxObs_one_eq] at h4
  omega

/-- Because `LargeMinFortMarginalObsConjecture` is provably false, every conditional theorem taking
it as a hypothesis is vacuously true (`False → P`). -/
theorem section_4_conditional_hypothesis_vacuous (P : Prop) :
    LargeMinFortMarginalObsConjecture → P :=
  fun hconj ↦ False.elim (not_largeMinFortMarginalObsConjecture hconj)

/-- The Section 4 `β`-best threshold expression evaluated on `G24` equals `1 / 5`. -/
theorem G24_section_4_beta_threshold_eq :
    max (1 / 4 - ((minFortNumber G24 : ℝ) - 4) /
        (4 * ((minFortNumber G24 : ℝ) + 4 * (powerDomNumber G24 : ℝ) - 8)))
      ((powerDomNumber G24 : ℝ) / (Fintype.card (Fin 24) : ℝ)) = 1 / 5 := by
  rw [G24_minFortNumber_eq_six, G24_powerDomNumber_eq_three, Fintype.card_fin]
  norm_num

/-- Placing a single PMU at the hub `{0}` in `G24` has PMU cost `1 + 9 β`. -/
theorem G24_pmuCost_zero (β : ℝ) :
    pmuCost G24 ({0} : Finset (Fin 24)) β = 1 + 9 * β := by
  rw [pmuCost, Finset.card_singleton, Finset.coe_singleton,
    G24_ncard_powerDomClosure_zero, Fintype.card_fin]
  norm_num
  linarith

/-- Every minimum power dominating set `S` of `G24` has PMU cost `3` independent of `β`. -/
theorem G24_pmuCost_of_minPowerDominatingSet {S : Finset (Fin 24)}
    (hS : IsPowerDominatingSet G24 (S : Set (Fin 24)))
    (hcard : S.card = powerDomNumber G24) (β : ℝ) :
    pmuCost G24 S β = 3 := by
  rw [pmuCost, hcard, G24_powerDomNumber_eq_three, hS, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- For every `β < 2 / 9`, the 1-PMU hub placement `{0}` has strictly lower cost than every
minimum power dominating set of `G24`. -/
theorem G24_pmuCost_zero_lt_minPDS {S : Finset (Fin 24)}
    (hS : IsPowerDominatingSet G24 (S : Set (Fin 24)))
    (hcard : S.card = powerDomNumber G24) {β : ℝ} (hβ : β < 2 / 9) :
    pmuCost G24 ({0} : Finset (Fin 24)) β < pmuCost G24 S β := by
  rw [G24_pmuCost_zero, G24_pmuCost_of_minPowerDominatingSet hS hcard]
  linarith

/-- Consequently, for every `β < 2 / 9` (including every `β ∈ [1 / 5, 2 / 9)`), no minimum power
dominating set of `G24` is `β`-best. -/
theorem G24_not_isBetaBest_of_lt {S : Finset (Fin 24)}
    (hS : IsPowerDominatingSet G24 (S : Set (Fin 24)))
    (hcard : S.card = powerDomNumber G24) {β : ℝ} (hβ : β < 2 / 9) :
    ¬ IsBetaBest G24 β S := by
  intro hbest
  have hle := hbest ({0} : Finset (Fin 24))
  have hlt := G24_pmuCost_zero_lt_minPDS hS hcard hβ
  linarith

/-- In particular, at the exact Section 4 threshold `β = 1 / 5`, no minimum power dominating set of
`G24` is `β`-best. -/
theorem G24_not_isBetaBest_at_section_4_threshold {S : Finset (Fin 24)}
    (hS : IsPowerDominatingSet G24 (S : Set (Fin 24)))
    (hcard : S.card = powerDomNumber G24) :
    ¬ IsBetaBest G24
      (max (1 / 4 - ((minFortNumber G24 : ℝ) - 4) /
          (4 * ((minFortNumber G24 : ℝ) + 4 * (powerDomNumber G24 : ℝ) - 8)))
        ((powerDomNumber G24 : ℝ) / (Fintype.card (Fin 24) : ℝ))) S := by
  rw [G24_section_4_beta_threshold_eq]
  exact G24_not_isBetaBest_of_lt hS hcard (by norm_num)

/-- **Main Theorem 2 (Refutation of the Downstream Section 4 `β`-Best Threshold)**:
Even when restricted to connected finite simple graphs of minimum degree at least `4` with
`minFortNumber G ≥ 4` and `powerDomNumber G ≥ 2`, the Section 4 `β`-best threshold claim is
**false**: on `G24`, at `β = 1 / 5` (which attains the Section 4 threshold), the minimum power
dominating set `{0, 1, 2}` is NOT `β`-best (`C(G24; {0}, 1/5) = 14/5 = 2.8 < 3 = C(G24; {0,1,2}, 1/5)`). -/
theorem not_section_4_beta_threshold_unconditional :
    ¬ (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected →
        (∀ v : Fin n, 4 ≤ G.degree v) →
        4 ≤ minFortNumber G →
        2 ≤ powerDomNumber G →
        ∀ {β : ℝ},
          max (1 / 4 - ((minFortNumber G : ℝ) - 4) /
              (4 * ((minFortNumber G : ℝ) + 4 * (powerDomNumber G : ℝ) - 8)))
            ((powerDomNumber G : ℝ) / (Fintype.card (Fin n) : ℝ)) ≤ β →
          ∀ {S : Finset (Fin n)}, IsPowerDominatingSet G (S : Set (Fin n)) →
            S.card = powerDomNumber G → IsBetaBest G β S) := by
  intro hall
  have hbest := hall G24 G24_connected G24_four_le_degree
    (by rw [G24_minFortNumber_eq_six]; omega)
    (by rw [G24_powerDomNumber_eq_three]; omega)
    (β := (1 / 5 : ℝ))
    (by rw [G24_section_4_beta_threshold_eq])
    (S := ({0, 1, 2} : Finset (Fin 24)))
    G24_isPowerDominatingSet_012
    (by rw [G24_powerDomNumber_eq_three]; decide)
  exact G24_not_isBetaBest_of_lt G24_isPowerDominatingSet_012
    (by rw [G24_powerDomNumber_eq_three]; decide) (by norm_num) hbest

end Paper.PMU
