module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Image

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Paper

/-- The cyclic successor on `Fin n`, sending the last index back to the first. -/
def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The paper's cyclic arrangement inequality for a nonnegative `n`-tuple. -/
def cyclicInequality (a b : ℝ) (n : ℕ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i : Fin n, 0 ≤ x i) →
    (∑ i : Fin n, x i) *
        (∑ i : Fin n, x i ^ a * x (cyclicNext i) ^ b) ≤
      (∑ i : Fin n, x i ^ ((1 + a + b) / 2)) ^ 2

/-- A positive length is cyclically valid when the inequality holds for every
nonnegative tuple of that length. -/
def cyclicValid (a b : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ cyclicInequality a b n

/-- The set of positive lengths for which the cyclic inequality is valid. -/
def validLengths (a b : ℝ) : Set ℕ :=
  {n : ℕ | cyclicValid a b n}

/-- The paper's quantity `N(a,b)`, represented as a supremum in `WithTop ℕ`. -/
noncomputable def N (a b : ℝ) : WithTop ℕ :=
  sSup ((fun n : ℕ => ((n : ℕ) : WithTop ℕ)) '' validLengths a b)

/-- The sine threshold defining the positive lengths counted by `N*(a,b)`. -/
def sineThreshold (a b : ℝ) (n : ℕ) : Prop :=
  0 < n ∧
    (n = 1 ∨
      (a + b - 1) ^ 2 ≤
        8 * a * b * Real.sin (Real.pi / (n : ℝ)) ^ 2)

/-- The set of positive lengths satisfying the sine-threshold condition. -/
def thresholdLengths (a b : ℝ) : Set ℕ :=
  {n : ℕ | sineThreshold a b n}

/-- The paper's quantity `N*(a,b)`, represented as a supremum in `WithTop ℕ`. -/
noncomputable def nStar (a b : ℝ) : WithTop ℕ :=
  sSup ((fun n : ℕ => ((n : ℕ) : WithTop ℕ)) '' thresholdLengths a b)

/-- The first parameter in the verified counterexample. -/
noncomputable def witnessA : ℝ := 17 / 8

/-- The second parameter in the verified counterexample. -/
noncomputable def witnessB : ℝ := 1 / 8

/-- The three positive integer roots used to encode the counterexample. -/
def witnessRoots : Fin 3 → ℕ := ![10064, 10000, 9936]

/-- The verified positive counterexample tuple, with `xᵢ = rᵢ ^ 16`. -/
noncomputable def witnessTuple : Fin 3 → ℝ :=
  fun i => (witnessRoots i : ℝ) ^ 16

/-- The definitions of cyclic validity, the sine threshold, `N`, and `N*`
agree with their displayed characterizations. -/
theorem cyclic_validity_and_threshold_definitions (a b : ℝ) (n : ℕ) :
    (cyclicValid a b n ↔ 0 < n ∧ cyclicInequality a b n) ∧
      (sineThreshold a b n ↔
        0 < n ∧
          (n = 1 ∨
            (a + b - 1) ^ 2 ≤
              8 * a * b * Real.sin (Real.pi / (n : ℝ)) ^ 2)) ∧
      N a b =
        sSup ((fun m : ℕ => ((m : ℕ) : WithTop ℕ)) '' validLengths a b) ∧
      nStar a b =
        sSup ((fun m : ℕ => ((m : ℕ) : WithTop ℕ)) '' thresholdLengths a b) := by
  exact ⟨Iff.rfl, Iff.rfl, rfl, rfl⟩

/-- The joint parameter hypotheses are satisfiable, and the concrete witness
tuple is strictly positive. -/
theorem nonvacuity_witness :
    0 ≤ witnessA ∧ 0 ≤ witnessB ∧ witnessA + witnessB ≠ 1 ∧
      ∃ x : Fin 3 → ℝ, x = witnessTuple ∧ ∀ i : Fin 3, 0 < x i := by
  refine ⟨by norm_num [witnessA], by norm_num [witnessB],
    by norm_num [witnessA, witnessB], witnessTuple, rfl, fun i => ?_⟩
  have hroot : 0 < witnessRoots i := by
    fin_cases i <;> norm_num [witnessRoots]
  exact pow_pos (Nat.cast_pos.mpr hroot) 16

/-- The verified parameters satisfy the claim's hypotheses, have
`c = 13/8`, and have threshold quotient `25/34`. -/
theorem witness_parameter_identities :
    0 ≤ witnessA ∧
      0 ≤ witnessB ∧
      witnessA + witnessB = 9 / 4 ∧
      witnessA + witnessB ≠ 1 ∧
      (1 + witnessA + witnessB) / 2 = 13 / 8 ∧
      (witnessA + witnessB - 1) ^ 2 / (8 * witnessA * witnessB) = 25 / 34 := by
  refine ⟨by norm_num [witnessA], by norm_num [witnessB],
    by norm_num [witnessA, witnessB], by norm_num [witnessA, witnessB],
    by norm_num [witnessA, witnessB], by norm_num [witnessA, witnessB]⟩

/-- The sine threshold holds at lengths two and three and fails at every
length at least four for the verified parameters. -/
theorem witness_threshold_cutoff :
    sineThreshold witnessA witnessB 2 ∧
      sineThreshold witnessA witnessB 3 ∧
      ∀ n : ℕ, 4 ≤ n → ¬ sineThreshold witnessA witnessB n := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sineThreshold]
    refine ⟨by norm_num, Or.inr ?_⟩
    norm_num [witnessA, witnessB, Real.sin_pi_div_two]
  · simp only [sineThreshold]
    refine ⟨by norm_num, Or.inr ?_⟩
    norm_num [witnessA, witnessB, Real.sin_pi_div_three]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · intro n hn hthreshold
    simp only [sineThreshold] at hthreshold
    rcases hthreshold with ⟨_, hn1 | hineq⟩
    · omega
    · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hdiv : Real.pi / (n : ℝ) ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn4
      have hsin : Real.sin (Real.pi / (n : ℝ)) ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by
            have hnonneg : 0 ≤ Real.pi / (n : ℝ) :=
              div_nonneg Real.pi_pos.le (Nat.cast_nonneg n)
            linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
          hdiv
      have hsinNonneg : 0 ≤ Real.sin (Real.pi / (n : ℝ)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi
          (div_nonneg Real.pi_pos.le (Nat.cast_nonneg n))
          (by linarith [Real.pi_pos])
      have hsq : Real.sin (Real.pi / (n : ℝ)) ^ 2 ≤
          Real.sin (Real.pi / 4) ^ 2 := by
        nlinarith
      have hquarter : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
        rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hsq' : Real.sin (Real.pi / (n : ℝ)) ^ 2 ≤ 1 / 2 := by
        linarith
      have hcoef : 8 * witnessA * witnessB = 17 / 8 := by
        norm_num [witnessA, witnessB]
      have hbound :
          8 * witnessA * witnessB * Real.sin (Real.pi / (n : ℝ)) ^ 2 ≤
            17 / 16 := by
        rw [hcoef]
        linarith
      have hlhs : (witnessA + witnessB - 1) ^ 2 = 25 / 16 := by
        norm_num [witnessA, witnessB]
      linarith

private lemma witness_threshold_le_three {n : ℕ}
    (hn : sineThreshold witnessA witnessB n) : n ≤ 3 := by
  by_contra h
  have hn4 : 4 ≤ n := by omega
  exact witness_threshold_cutoff.2.2 n hn4 hn

/-- The threshold supremum for the verified parameters is exactly three. -/
theorem witness_nstar_eq_three :
    nStar witnessA witnessB = ((3 : ℕ) : WithTop ℕ) := by
  unfold nStar
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨((3 : ℕ) : WithTop ℕ), ⟨3, witness_threshold_cutoff.2.1, rfl⟩⟩
    · rintro _ ⟨n, hn, rfl⟩
      exact WithTop.coe_le_coe.mpr (witness_threshold_le_three hn)
  · refine le_csSup ?_ ⟨3, witness_threshold_cutoff.2.1, rfl⟩
    refine ⟨((3 : ℕ) : WithTop ℕ), ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact WithTop.coe_le_coe.mpr (witness_threshold_le_three hn)

theorem sixteenth_power_rpow_reduction {r : ℝ} (hr : 0 < r) :
    (r ^ 16) ^ (17 / 8 : ℝ) = r ^ 34 ∧
      (r ^ 16) ^ (1 / 8 : ℝ) = r ^ 2 ∧
      (r ^ 16) ^ (13 / 8 : ℝ) = r ^ 26 := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      (r ^ 16) ^ (17 / 8 : ℝ)
          = (r ^ (16 : ℝ)) ^ (17 / 8 : ℝ) :=
            congrArg (fun t : ℝ => t ^ (17 / 8 : ℝ))
              (Real.rpow_natCast r 16).symm
      _ = r ^ ((16 : ℝ) * (17 / 8 : ℝ)) :=
            (Real.rpow_mul hr.le 16 (17 / 8 : ℝ)).symm
      _ = r ^ (34 : ℝ) :=
            congrArg (fun t : ℝ => r ^ t) (by norm_num)
      _ = r ^ 34 := Real.rpow_natCast r 34
  · calc
      (r ^ 16) ^ (1 / 8 : ℝ)
          = (r ^ (16 : ℝ)) ^ (1 / 8 : ℝ) :=
            congrArg (fun t : ℝ => t ^ (1 / 8 : ℝ))
              (Real.rpow_natCast r 16).symm
      _ = r ^ ((16 : ℝ) * (1 / 8 : ℝ)) :=
            (Real.rpow_mul hr.le 16 (1 / 8 : ℝ)).symm
      _ = r ^ (2 : ℝ) :=
            congrArg (fun t : ℝ => r ^ t) (by norm_num)
      _ = r ^ 2 := Real.rpow_natCast r 2
  · calc
      (r ^ 16) ^ (13 / 8 : ℝ)
          = (r ^ (16 : ℝ)) ^ (13 / 8 : ℝ) :=
            congrArg (fun t : ℝ => t ^ (13 / 8 : ℝ))
              (Real.rpow_natCast r 16).symm
      _ = r ^ ((16 : ℝ) * (13 / 8 : ℝ)) :=
            (Real.rpow_mul hr.le 16 (13 / 8 : ℝ)).symm
      _ = r ^ (26 : ℝ) :=
            congrArg (fun t : ℝ => r ^ t) (by norm_num)
      _ = r ^ 26 := Real.rpow_natCast r 26

/-- The exact integer encoding of the cyclic inequality fails strictly for the
verified roots. -/
theorem witness_polynomial_strict_failure :
    (∑ i : Fin 3, witnessRoots i ^ 16) *
        (∑ i : Fin 3,
          witnessRoots i ^ 34 * witnessRoots (cyclicNext i) ^ 2) >
      (∑ i : Fin 3, witnessRoots i ^ 26) ^ 2 := by
  simp only [Fin.sum_univ_three]
  norm_num [witnessRoots, cyclicNext]

private lemma witness_roots_pos (i : Fin 3) : 0 < witnessRoots i := by
  fin_cases i <;> norm_num [witnessRoots]

private lemma cyclic_next_zero : cyclicNext (0 : Fin 3) = 1 := by
  norm_num [cyclicNext]

private lemma cyclic_next_one : cyclicNext (1 : Fin 3) = 2 := by
  norm_num [cyclicNext]

private lemma cyclic_next_two : cyclicNext (2 : Fin 3) = 0 := by
  norm_num [cyclicNext]

private lemma witness_tuple_rpow (i : Fin 3) :
    witnessTuple i ^ witnessA = (witnessRoots i : ℝ) ^ 34 ∧
      witnessTuple i ^ witnessB = (witnessRoots i : ℝ) ^ 2 ∧
      witnessTuple i ^ ((1 + witnessA + witnessB) / 2) =
        (witnessRoots i : ℝ) ^ 26 := by
  have hroot : 0 < (witnessRoots i : ℝ) :=
    Nat.cast_pos.mpr (witness_roots_pos i)
  have h := sixteenth_power_rpow_reduction hroot
  have hc : (1 + witnessA + witnessB) / 2 = 13 / 8 :=
    witness_parameter_identities.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · simpa only [witnessTuple, witnessA] using h.1
  · simpa only [witnessTuple, witnessB] using h.2.1
  · rw [hc]
    simpa only [witnessTuple] using h.2.2

private lemma witness_left_eq :
    (∑ i : Fin 3, witnessTuple i) *
        (∑ i : Fin 3,
          witnessTuple i ^ witnessA *
            witnessTuple (cyclicNext i) ^ witnessB) =
      (((∑ i : Fin 3, witnessRoots i ^ 16) *
          (∑ i : Fin 3,
            witnessRoots i ^ 34 * witnessRoots (cyclicNext i) ^ 2) : ℕ) : ℝ) := by
  simp only [Fin.sum_univ_three]
  rw [(witness_tuple_rpow 0).1, (witness_tuple_rpow 1).1,
    (witness_tuple_rpow 2).1, (witness_tuple_rpow (cyclicNext 0)).2.1,
    (witness_tuple_rpow (cyclicNext 1)).2.1,
    (witness_tuple_rpow (cyclicNext 2)).2.1]
  simp only [witnessTuple]
  rw [cyclic_next_zero, cyclic_next_one, cyclic_next_two]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]

private lemma witness_right_eq :
    (∑ i : Fin 3,
        witnessTuple i ^ ((1 + witnessA + witnessB) / 2)) ^ 2 =
      (((∑ i : Fin 3, witnessRoots i ^ 26) ^ 2 : ℕ) : ℝ) := by
  simp only [Fin.sum_univ_three]
  rw [(witness_tuple_rpow 0).2.2, (witness_tuple_rpow 1).2.2,
    (witness_tuple_rpow 2).2.2]
  simp only [Nat.cast_pow, Nat.cast_add]

/-- The verified three-point tuple is strictly positive and violates the
cyclic inequality for `a = 17/8` and `b = 1/8`. -/
theorem witness_invalid_at_three :
    (∀ i : Fin 3, 0 < witnessTuple i) ∧
      ¬ ((∑ i : Fin 3, witnessTuple i) *
          (∑ i : Fin 3,
            witnessTuple i ^ witnessA *
              witnessTuple (cyclicNext i) ^ witnessB) ≤
        (∑ i : Fin 3,
          witnessTuple i ^ ((1 + witnessA + witnessB) / 2)) ^ 2) := by
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [witnessTuple] using
      pow_pos (Nat.cast_pos.mpr (witness_roots_pos i)) 16
  · intro hle
    have hstrict :
        (((∑ i : Fin 3, witnessRoots i ^ 16) *
            (∑ i : Fin 3,
              witnessRoots i ^ 34 * witnessRoots (cyclicNext i) ^ 2) : ℕ) : ℝ) >
          (((∑ i : Fin 3, witnessRoots i ^ 26) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr witness_polynomial_strict_failure
    rw [witness_left_eq, witness_right_eq] at hle
    linarith

/-- A natural-number predicate that fails at three cannot have three as the
supremum of its image in `WithTop ℕ`. -/
theorem supremum_ne_three_of_invalid_three
    (P : ℕ → Prop) (h3 : ¬ P 3) :
    sSup ((fun n : ℕ => ((n : ℕ) : WithTop ℕ)) '' {n : ℕ | P n}) ≠
      ((3 : ℕ) : WithTop ℕ) := by
  intro hsup
  by_cases hbig : ∃ n : ℕ, 4 ≤ n ∧ P n
  · rcases hbig with ⟨n, hn, hPn⟩
    have hmem :
        ((n : ℕ) : WithTop ℕ) ∈
          (fun n : ℕ => ((n : ℕ) : WithTop ℕ)) '' {n : ℕ | P n} :=
      ⟨n, hPn, rfl⟩
    have hle :
        ((n : ℕ) : WithTop ℕ) ≤
          sSup ((fun n : ℕ => ((n : ℕ) : WithTop ℕ)) '' {n : ℕ | P n}) :=
      le_sSup hmem
    rw [hsup] at hle
    have hn3 : n ≤ 3 := by exact_mod_cast hle
    omega
  · have hle :
        sSup ((fun n : ℕ => ((n : ℕ) : WithTop ℕ)) '' {n : ℕ | P n}) ≤
          ((2 : ℕ) : WithTop ℕ) := by
      refine sSup_le ?_
      rintro _ ⟨n, hPn, rfl⟩
      have hn2 : n ≤ 2 := by
        by_contra h
        rcases (by omega : n = 3 ∨ 4 ≤ n) with rfl | hn4
        · exact h3 hPn
        · exact hbig ⟨n, hn4, hPn⟩
      change ((n : ℕ) : WithTop ℕ) ≤ ((2 : ℕ) : WithTop ℕ)
      exact_mod_cast hn2
    rw [hsup] at hle
    have h32 : (3 : ℕ) ≤ 2 := by exact_mod_cast hle
    omega

theorem premise_one_false :
    ¬ (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≠ 1 → N a b = nStar a b) := by
  intro h
  have hN : N witnessA witnessB ≠ ((3 : ℕ) : WithTop ℕ) := by
    refine supremum_ne_three_of_invalid_three
      (fun n => cyclicValid witnessA witnessB n) ?_
    intro hvalid
    exact witness_invalid_at_three.2
      (hvalid.2 witnessTuple fun i => (witness_invalid_at_three.1 i).le)
  have heq := h witnessA witnessB
    witness_parameter_identities.1
    witness_parameter_identities.2.1
    witness_parameter_identities.2.2.2.1
  rw [witness_nstar_eq_three] at heq
  exact hN heq

end Paper
