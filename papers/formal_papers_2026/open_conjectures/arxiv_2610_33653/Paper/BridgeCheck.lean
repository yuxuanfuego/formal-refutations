module

public import Paper.Main

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace GoogleVerbatim

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n`. -/
def cycNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

/-- The exponent `c = (a + b + 1) / 2` appearing on the right-hand side of the inequality. -/
noncomputable def exponentC (a b : ℝ) : ℝ :=
  (a + b + 1) / 2

/-- The cyclic sum `∑_{i=1}^n x_i^a x_{i+1}^b` with indices modulo `n`. -/
noncomputable def cyclicSum {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i ^ a * x (cycNext i) ^ b

/-- Predicate stating that the arrangement inequality holds for all nonnegative `n`-tuples `x`. -/
def HoldsFor (a b : ℝ) (n : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) →
    (∑ i : Fin n, x i) * cyclicSum a b x ≤ (∑ i : Fin n, x i ^ exponentC a b) ^ 2

/-- The threshold `N(a, b) ∈ ℕ ∪ {∞}`, defined as the supremum of all `n : ℕ` for which the
arrangement inequality holds on all nonnegative `n`-tuples. -/
noncomputable def thresholdN (a b : ℝ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | HoldsFor a b n})

/-- The second-variation admissibility condition at size `n`: either `n = 1` or
`2 ≤ n` and `(a + b - 1)^2 ≤ 8 a b sin^2(π / n)`. -/
def starCond (a b : ℝ) (n : ℕ) : Prop :=
  n = 1 ∨ (2 ≤ n ∧ (a + b - 1) ^ 2 ≤ 8 * a * b * Real.sin (Real.pi / n) ^ 2)

/-- The spectral upper bound `N^*(a, b) ∈ ℕ ∪ {∞}` from the second variation at the constant
vector. -/
noncomputable def thresholdNStar (a b : ℝ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | starCond a b n})

/-- Conjecture that `N(a, b) = N^*(a, b)` for all `a, b ≥ 0` with `a + b ≠ 1`. -/
def ArrangementConjecture : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≠ 1 → thresholdN a b = thresholdNStar a b

/-- The upstream cyclic successor agrees with the local cyclic successor. -/
theorem cyc_next_eq_cyclic_next {n : ℕ} (i : Fin n) :
    cycNext i = Paper.cyclicNext i := by
  apply Fin.ext
  rfl

/-- The upstream exponent agrees with the exponent used in the local inequality. -/
theorem exponent_c_eq (a b : ℝ) :
    exponentC a b = (1 + a + b) / 2 := by
  unfold exponentC
  ring

/-- The upstream cyclic sum agrees with the cyclic sum in the local inequality. -/
theorem cyclic_sum_eq {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    cyclicSum a b x =
      ∑ i : Fin n, x i ^ a * x (Paper.cyclicNext i) ^ b := by
  unfold cyclicSum
  simp only [cyc_next_eq_cyclic_next]
/-- The upstream validity predicate is exactly the local cyclic inequality. -/
theorem holds_for_iff_cyclic_inequality (a b : ℝ) (n : ℕ) :
    HoldsFor a b n ↔ Paper.cyclicInequality a b n := by
  unfold HoldsFor Paper.cyclicInequality
  constructor
  · intro h x hx
    have h' := h x hx
    unfold cyclicSum at h'
    rw [exponent_c_eq] at h'
    simpa only [cyc_next_eq_cyclic_next] using h'
  · intro h x hx
    have h' := h x hx
    unfold cyclicSum
    rw [exponent_c_eq]
    simpa only [cyc_next_eq_cyclic_next] using h'

/-- At every positive length, upstream validity is exactly local cyclic validity. -/
theorem holds_for_iff_cyclic_valid (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    HoldsFor a b n ↔ Paper.cyclicValid a b n := by
  constructor
  · intro h
    exact ⟨hn, (holds_for_iff_cyclic_inequality a b n).mp h⟩
  · intro h
    exact (holds_for_iff_cyclic_inequality a b n).mpr h.2

/-- The upstream predicate holds vacuously at length zero. -/
theorem holds_for_zero (a b : ℝ) : HoldsFor a b 0 := by
  intro x _
  simp [cyclicSum]

private lemma cyclic_inequality_one_of_nonneg
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Paper.cyclicInequality a b 1 := by
  intro x hx
  have hnext : Paper.cyclicNext (0 : Fin 1) = 0 := by
    apply Fin.ext
    simp [Paper.cyclicNext]
  simp only [Fin.sum_univ_one, hnext]
  by_cases hzero : x 0 = 0
  · have hc : (1 + a + b) / 2 ≠ 0 := by linarith
    rw [hzero, Real.zero_rpow hc]
    simp
  · have hpos : 0 < x 0 := lt_of_le_of_ne (hx 0) (Ne.symm hzero)
    have heq :
        x 0 * (x 0 ^ a * x 0 ^ b) =
          (x 0 ^ ((1 + a + b) / 2)) ^ 2 := by
      calc
        x 0 * (x 0 ^ a * x 0 ^ b)
            = x 0 ^ (1 : ℝ) * (x 0 ^ a * x 0 ^ b) := by
              rw [Real.rpow_one]
        _ = (x 0 ^ (1 : ℝ) * x 0 ^ a) * x 0 ^ b := by
              ring
        _ = x 0 ^ ((1 : ℝ) + a) * x 0 ^ b :=
              congrArg (fun t : ℝ => t * x 0 ^ b)
                (Real.rpow_add hpos 1 a).symm
        _ = x 0 ^ ((1 : ℝ) + a + b) :=
              (Real.rpow_add hpos ((1 : ℝ) + a) b).symm
        _ = x 0 ^ (((1 + a + b) / 2) * (2 : ℝ)) :=
              congrArg (fun t : ℝ => x 0 ^ t) (by ring)
        _ = (x 0 ^ ((1 + a + b) / 2)) ^ (2 : ℝ) :=
              Real.rpow_mul hpos.le _ _
        _ = (x 0 ^ ((1 + a + b) / 2)) ^ 2 :=
              Real.rpow_natCast (x 0 ^ ((1 + a + b) / 2)) 2
    rw [heq]

/-- For nonnegative parameters, the upstream threshold `N` agrees with the local `N`;
the additional upstream length zero does not change the supremum. -/
theorem threshold_n_eq_n (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    thresholdN a b = Paper.N a b := by
  unfold thresholdN Paper.N
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨n, hn, rfl⟩
    by_cases hn0 : n = 0
    · subst n
      have hvalidOne : Paper.cyclicValid a b 1 :=
        ⟨Nat.one_pos, cyclic_inequality_one_of_nonneg a b ha hb⟩
      exact (WithTop.coe_le_coe.mpr (Nat.zero_le 1)).trans
        (le_sSup ⟨1, hvalidOne, rfl⟩)
    · have hvalid : Paper.cyclicValid a b n :=
        (holds_for_iff_cyclic_valid a b (Nat.pos_of_ne_zero hn0)).mp hn
      exact le_sSup ⟨n, hvalid, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨n, hvalid, rfl⟩
    have hholds : HoldsFor a b n :=
      (holds_for_iff_cyclic_valid a b hvalid.1).mpr hvalid
    exact le_sSup ⟨n, hholds, rfl⟩
/-- The upstream spectral condition is exactly the local sine threshold. -/
theorem star_cond_iff_sine_threshold (a b : ℝ) (n : ℕ) :
    starCond a b n ↔ Paper.sineThreshold a b n := by
  unfold starCond Paper.sineThreshold
  constructor
  · rintro (rfl | ⟨hn, hineq⟩)
    · exact ⟨Nat.one_pos, Or.inl rfl⟩
    · exact ⟨by omega, Or.inr hineq⟩
  · rintro ⟨hn, rfl | hineq⟩
    · exact Or.inl rfl
    · by_cases hn1 : n = 1
      · exact Or.inl hn1
      · exact Or.inr ⟨by omega, hineq⟩
/-- The upstream spectral upper bound `N*` agrees with the local `N*`. -/
theorem threshold_n_star_eq_n_star (a b : ℝ) :
    thresholdNStar a b = Paper.nStar a b := by
  unfold thresholdNStar Paper.nStar Paper.thresholdLengths
  apply congrArg sSup
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, (star_cond_iff_sine_threshold a b n).mp hn, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, (star_cond_iff_sine_threshold a b n).mpr hn, rfl⟩

/-- The upstream arrangement conjecture is exactly the local threshold equality claim. -/
theorem arrangement_conjecture_iff :
    ArrangementConjecture ↔
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≠ 1 →
        Paper.N a b = Paper.nStar a b) := by
  unfold ArrangementConjecture
  constructor
  · intro h a b ha hb hab
    have h' := h a b ha hb hab
    rw [threshold_n_eq_n a b ha hb, threshold_n_star_eq_n_star a b] at h'
    exact h'
  · intro h a b ha hb hab
    rw [threshold_n_eq_n a b ha hb, threshold_n_star_eq_n_star a b]
    exact h a b ha hb hab

/-- The arrangement conjecture's parameter hypotheses are jointly satisfiable, with a
strictly positive three-point tuple. -/
theorem arrangement_hypotheses_nonvacuous :
    ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a + b ≠ 1 ∧
        ∃ x : Fin 3 → ℝ, ∀ i : Fin 3, 0 < x i := by
  rcases Paper.nonvacuity_witness with ⟨ha, hb, hab, x, _, hx⟩
  exact ⟨Paper.witnessA, Paper.witnessB, ha, hb, hab, x, hx⟩

/-- The upstream arrangement conjecture is false. -/
theorem not_arrangement_conjecture : ¬ ArrangementConjecture := by
  rw [arrangement_conjecture_iff]
  exact Paper.premise_one_false

end GoogleVerbatim
