module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Conjecture 00000009494 (Schwartz–Zippel Lemma)

Official conjecture statement (`conjectures/00000009494.md`):
- **English**: "Definition: Schwartz-Zippel: randomized zero testing. Conjecture: The SZ zero
  probability: the nonvanishing probability of random points, with the lower bound of the
  probability degree ratios. (Schwartz-Zippel degree ratio random nonvanishing probability lower bound)"
- **Chinese**: "定义：Schwartz–Zippel：随机零点测试。猜想：SZ 的零点概率：随机点的非零概率且率的下界为次数比。
  （Schwartz-Zippel 次数比随机点非零概率零点测试下界随机）"

## Main Results

Over any integral domain `R` (`[CommRing R] [IsDomain R] [DecidableEq R]`), for a nonzero
multivariate polynomial `p : MvPolynomial (Fin n) R` sampled uniformly at random from a finite
nonempty subset `S ⊆ R` (or a product grid `∏ i, S i`):
1. `schwartz_zippel_zeroProb_le`: `zeroProb p S ≤ p.totalDegree / #S` (and dependent-grid form
   `schwartz_zippel_grid_zeroProb_le`: `gridZeroProb p S ≤ ∑ i, degreeOf i p / #(S i)`).
2. `schwartz_zippel_nonvanishingProb_ge` (and `schwartz_zippel_nonvanishingProb_real_ge` over `ℝ`):
   `1 - p.totalDegree / #S ≤ nonvanishingProb p S` (and dependent-grid version
   `schwartz_zippel_grid_nonvanishingProb_ge`: `1 - ∑ i, degreeOf i p / #(S i) ≤ gridNonvanishingProb p S`).
3. `schwartz_zippel_nonvanishing_pos_and_exists`: whenever `p.totalDegree < #S`, the nonvanishing
   probability is strictly positive and there exists `x ∈ S^n` with `eval x p ≠ 0`.
4. `schwartz_zippel_tight`: for every `n ≥ 1`, nonempty `S : Finset R`, and `T ⊆ S` of size `d`,
   the explicit polynomial `∏ t ∈ T, (X 0 - C t)` is nonzero of exact total degree `d` and attains
   exact equality `zeroProb = d / #S` and `nonvanishingProb = 1 - d / #S`.
-/

@[expose] public section

namespace Solution

open Finset Fintype MvPolynomial

/-! ### 1. Exact Uniform Sampling Probabilities on Finite Grids -/

/-- Exact rational probability that `p` vanishes at a uniformly random point of the product grid
`∏ i : Fin n, S i`. -/
def gridZeroProb {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (S : Fin n → Finset R) : ℚ :=
  (#{x ∈ piFinset S | eval x p = 0} : ℚ) / (∏ i : Fin n, (#(S i) : ℚ))

/-- Exact rational probability that `p` is nonzero at a uniformly random point of the product grid
`∏ i : Fin n, S i`. -/
def gridNonvanishingProb {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (S : Fin n → Finset R) : ℚ :=
  (#{x ∈ piFinset S | eval x p ≠ 0} : ℚ) / (∏ i : Fin n, (#(S i) : ℚ))

/-- Exact rational zero probability of `p` on the uniform cube `S^n`. -/
def zeroProb {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (S : Finset R) : ℚ :=
  gridZeroProb p (fun _ => S)

/-- Exact rational nonvanishing probability of `p` on the uniform cube `S^n`. -/
def nonvanishingProb {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (S : Finset R) : ℚ :=
  gridNonvanishingProb p (fun _ => S)

/-- Real-valued nonvanishing probability of `p` on the uniform cube `S^n`. -/
noncomputable def nonvanishingProbReal {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (S : Finset R) : ℝ :=
  (nonvanishingProb p S : ℝ)

theorem gridZeroProb_add_gridNonvanishingProb {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (S : Fin n → Finset R) (hS : ∀ i, (S i).Nonempty) :
    gridZeroProb p S + gridNonvanishingProb p S = 1 := by
  unfold gridZeroProb gridNonvanishingProb
  have hprod_pos : (0 : ℚ) < ∏ i : Fin n, (#(S i) : ℚ) := by
    refine Finset.prod_pos fun i _ => ?_
    exact_mod_cast (hS i).card_pos
  rw [← add_div, ← Nat.cast_add]
  have hpart :
      #{x ∈ piFinset S | eval x p = 0} + #{x ∈ piFinset S | eval x p ≠ 0} =
        #(piFinset S) :=
    Finset.card_filter_add_card_filter_not (s := piFinset S) (p := fun x => eval x p = 0)
  rw [hpart, Fintype.card_piFinset, Nat.cast_prod]
  exact div_self hprod_pos.ne'

theorem zeroProb_add_nonvanishingProb {R : Type*} [CommRing R] [DecidableEq R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (S : Finset R) (hS : S.Nonempty) :
    zeroProb p S + nonvanishingProb p S = 1 :=
  gridZeroProb_add_gridNonvanishingProb p (fun _ => S) (fun _ => hS)

/-! ### 2. Schwartz–Zippel Zero Upper Bounds and Nonvanishing Lower Bounds -/

/-- **Schwartz–Zippel (Product Grid, Coordinate Degree Ratio Sum)**:
for nonzero `p`, `gridZeroProb p S ≤ ∑ i, degreeOf i p / #(S i)`. -/
theorem schwartz_zippel_grid_zeroProb_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Fin n → Finset R) :
    gridZeroProb p S ≤ ∑ i : Fin n, ((p.degreeOf i : ℚ) / (#(S i) : ℚ)) := by
  have hnn :
      (#{x ∈ piFinset S | eval x p = 0} : ℚ≥0) / (∏ i : Fin n, (#(S i) : ℚ≥0)) ≤
        ∑ i : Fin n, ((p.degreeOf i : ℚ≥0) / (#(S i) : ℚ≥0)) :=
    MvPolynomial.schwartz_zippel_sum_degreeOf hp S
  have hq :
      (((#{x ∈ piFinset S | eval x p = 0} : ℚ≥0) / (∏ i : Fin n, (#(S i) : ℚ≥0)) : ℚ≥0) : ℚ) ≤
        ((∑ i : Fin n, ((p.degreeOf i : ℚ≥0) / (#(S i) : ℚ≥0)) : ℚ≥0) : ℚ) :=
    NNRat.cast_le.mpr hnn
  change ((NNRat.castHom ℚ) _) ≤ (NNRat.castHom ℚ) _ at hq
  simp only [map_div₀, map_prod, map_sum, NNRat.coe_castHom, NNRat.cast_natCast] at hq
  exact hq

/-- **Schwartz–Zippel (Product Grid, Nonvanishing Probability Lower Bound)**:
for nonzero `p` and nonempty finite sets `S i`,
`1 - ∑ i, degreeOf i p / #(S i) ≤ gridNonvanishingProb p S`. -/
theorem schwartz_zippel_grid_nonvanishingProb_ge {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (S : Fin n → Finset R) (hS : ∀ i, (S i).Nonempty) :
    1 - ∑ i : Fin n, ((p.degreeOf i : ℚ) / (#(S i) : ℚ)) ≤ gridNonvanishingProb p S := by
  have hsum := gridZeroProb_add_gridNonvanishingProb p S hS
  have hle := schwartz_zippel_grid_zeroProb_le hp S
  linarith

/-- **Schwartz–Zippel (Uniform Cube `S^n`, Zero Probability Upper Bound)**:
for nonzero `p : MvPolynomial (Fin n) R` and finite `S ⊆ R`,
`zeroProb p S ≤ p.totalDegree / #S`. -/
theorem schwartz_zippel_zeroProb_le {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) :
    zeroProb p S ≤ (p.totalDegree : ℚ) / (#S : ℚ) := by
  have hnn :
      (#{f ∈ piFinset (fun _ : Fin n => S) | eval f p = 0} : ℚ≥0) / ((#S : ℚ≥0) ^ n) ≤
        (p.totalDegree : ℚ≥0) / (#S : ℚ≥0) :=
    MvPolynomial.schwartz_zippel_totalDegree hp S
  have hq :
      (((#{f ∈ piFinset (fun _ : Fin n => S) | eval f p = 0} : ℚ≥0) / ((#S : ℚ≥0) ^ n) : ℚ≥0) : ℚ) ≤
        (((p.totalDegree : ℚ≥0) / (#S : ℚ≥0) : ℚ≥0) : ℚ) :=
    NNRat.cast_le.mpr hnn
  push_cast at hq
  simpa [zeroProb, gridZeroProb, Finset.prod_const, Finset.card_fin] using hq

/-- **Main Theorem (Schwartz–Zippel Nonvanishing Probability Lower Bound over `ℚ`)**:
for any nonzero `p : MvPolynomial (Fin n) R` over an integral domain `R` and any finite nonempty
subset `S ⊆ R`,
`1 - p.totalDegree / #S ≤ nonvanishingProb p S`. -/
theorem schwartz_zippel_nonvanishingProb_ge {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) (hS : S.Nonempty) :
    1 - (p.totalDegree : ℚ) / (#S : ℚ) ≤ nonvanishingProb p S := by
  have hsum := zeroProb_add_nonvanishingProb p S hS
  have hle := schwartz_zippel_zeroProb_le hp S
  linarith

/-- **Main Theorem (Real-Valued Schwartz–Zippel Nonvanishing Probability Lower Bound)**:
for any nonzero `p : MvPolynomial (Fin n) R` and nonempty `S ⊆ R`,
`1 - (p.totalDegree : ℝ) / (#S : ℝ) ≤ nonvanishingProbReal p S`. -/
theorem schwartz_zippel_nonvanishingProb_real_ge {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (S : Finset R) (hS : S.Nonempty) :
    1 - (p.totalDegree : ℝ) / (#S : ℝ) ≤ nonvanishingProbReal p S := by
  have hq := schwartz_zippel_nonvanishingProb_ge hp S hS
  have hr : ((1 - (p.totalDegree : ℚ) / (#S : ℚ) : ℚ) : ℝ) ≤ (nonvanishingProb p S : ℝ) :=
    Rat.cast_le.mpr hq
  simpa [nonvanishingProbReal] using hr

/-- **Randomized Identity-Testing Corollary**: if `p ≠ 0` and `p.totalDegree < #S`, then
`0 < nonvanishingProb p S` and there exists a point `x ∈ S^n` at which `p(x) ≠ 0`. -/
theorem schwartz_zippel_nonvanishing_pos_and_exists {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] {n : ℕ} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
    (S : Finset R) (hdeg : p.totalDegree < #S) :
    0 < nonvanishingProb p S ∧ ∃ x : Fin n → R, (∀ i, x i ∈ S) ∧ eval x p ≠ 0 := by
  have hS : S.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hdeg)
  have hS_pos : (0 : ℚ) < (#S : ℚ) := by exact_mod_cast hS.card_pos
  have hdeg_q : (p.totalDegree : ℚ) < (#S : ℚ) := by exact_mod_cast hdeg
  have hrat_lt : (p.totalDegree : ℚ) / (#S : ℚ) < 1 := (div_lt_one hS_pos).mpr hdeg_q
  have hge := schwartz_zippel_nonvanishingProb_ge hp S hS
  have hpos : 0 < nonvanishingProb p S := by linarith
  refine ⟨hpos, ?_⟩
  have hcard_pos : 0 < #{x ∈ piFinset (fun _ : Fin n => S) | eval x p ≠ 0} := by
    by_contra h0
    have hzero : #{x ∈ piFinset (fun _ : Fin n => S) | eval x p ≠ 0} = 0 := by omega
    have hnv0 : nonvanishingProb p S = 0 := by
      simp [nonvanishingProb, gridNonvanishingProb, hzero]
    linarith
  rcases Finset.card_pos.mp hcard_pos with ⟨x, hx⟩
  rcases Finset.mem_filter.mp hx with ⟨hx_pi, hx_ne⟩
  exact ⟨x, fun i => (Fintype.mem_piFinset.mp hx_pi) i, hx_ne⟩

/-! ### 3. Sharpness (Exact Tightness Witness Achieving `1 - d / #S`) -/

/-- Explicit sharpness polynomial `∏ t ∈ T, (X 0 - C t)` in `n + 1` variables. -/
noncomputable def tightnessPoly {R : Type*} [CommRing R] (n : ℕ) (T : Finset R) :
    MvPolynomial (Fin (n + 1)) R :=
  ∏ t ∈ T, (X (0 : Fin (n + 1)) - C t)

private lemma eval_tightnessPoly {R : Type*} [CommRing R] (n : ℕ) (T : Finset R)
    (x : Fin (n + 1) → R) :
    eval x (tightnessPoly n T) = ∏ t ∈ T, (x 0 - t) := by
  simp [tightnessPoly, map_prod, eval_X, eval_C]

private lemma tightnessPoly_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (T : Finset R) : tightnessPoly n T ≠ 0 := by
  unfold tightnessPoly
  refine Finset.prod_ne_zero_iff.mpr fun t _ h => ?_
  have hcoeff := congrArg (fun q : MvPolynomial (Fin (n + 1)) R =>
    q.coeff (Finsupp.single (0 : Fin (n + 1)) 1)) h
  have hne0 : (0 : Fin (n + 1) →₀ ℕ) ≠ Finsupp.single (0 : Fin (n + 1)) 1 := by
    intro heq; have := congrArg (fun f => f 0) heq; simp at this
  simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0] at hcoeff

private lemma finSuccEquiv_tightnessPoly {R : Type*} [CommRing R] (n : ℕ) (T : Finset R) :
    MvPolynomial.finSuccEquiv R n (tightnessPoly n T) =
      ∏ t ∈ T, (Polynomial.X - Polynomial.C (MvPolynomial.C t)) := by
  unfold tightnessPoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [map_sub, MvPolynomial.finSuccEquiv_X_zero]
  congr 1
  simp [MvPolynomial.finSuccEquiv_apply]

private lemma totalDegree_prod_le {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma totalDegree_tightnessPoly {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (T : Finset R) : (tightnessPoly n T).totalDegree = #T := by
  apply le_antisymm
  · unfold tightnessPoly
    calc (∏ t ∈ T, (X (0 : Fin (n + 1)) - C t)).totalDegree
        ≤ ∑ t ∈ T, (X (0 : Fin (n + 1)) - C t).totalDegree := totalDegree_prod_le T _
      _ ≤ ∑ _ ∈ T, 1 := by
          refine Finset.sum_le_sum fun t _ => ?_
          refine le_trans (MvPolynomial.totalDegree_sub_C_le _ _) ?_
          simp [MvPolynomial.totalDegree_X]
      _ = #T := by simp
  · have hmonic : (MvPolynomial.finSuccEquiv R n (tightnessPoly n T)).Monic := by
      rw [finSuccEquiv_tightnessPoly]
      exact Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _
    have hdeg : (MvPolynomial.finSuccEquiv R n (tightnessPoly n T)).natDegree = #T := by
      rw [finSuccEquiv_tightnessPoly]
      classical
      clear hmonic
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hm1 : (Polynomial.X - Polynomial.C (MvPolynomial.C a : MvPolynomial (Fin n) R)).Monic :=
          Polynomial.monic_X_sub_C _
        have hm2 : (∏ t ∈ s, (Polynomial.X - Polynomial.C (MvPolynomial.C t : MvPolynomial (Fin n) R))).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun t _ => Polynomial.monic_X_sub_C _
        rw [hm1.natDegree_mul hm2, Polynomial.natDegree_X_sub_C, ih, add_comm]
    have hlead : (MvPolynomial.finSuccEquiv R n (tightnessPoly n T)).coeff #T = 1 := by
      rw [← hdeg]
      exact hmonic.leadingCoeff
    have hcoeff : (tightnessPoly n T).coeff (Finsupp.single (0 : Fin (n + 1)) #T) = 1 := by
      have h0 := congrArg (fun q : MvPolynomial (Fin n) R => q.coeff (0 : Fin n →₀ ℕ)) hlead
      rw [MvPolynomial.finSuccEquiv_coeff_coeff] at h0
      have hcons : Finsupp.cons #T (0 : Fin n →₀ ℕ) = Finsupp.single (0 : Fin (n + 1)) #T := by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      rw [hcons] at h0
      simpa [MvPolynomial.coeff_one] using h0
    have hmem : Finsupp.single (0 : Fin (n + 1)) #T ∈ (tightnessPoly n T).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact one_ne_zero
    have hle := MvPolynomial.le_totalDegree hmem
    simpa using hle

/-- **Sharpness of Schwartz–Zippel**: for every `n ≥ 1`, finite nonempty `S ⊆ R`, and `T ⊆ S`
of cardinality `d = #T`, the polynomial `tightnessPoly (n - 1) T` is nonzero of exact total
degree `#T`, and attains exact equality `zeroProb = #T / #S` and `nonvanishingProb = 1 - #T / #S`. -/
theorem schwartz_zippel_tight {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    (n : ℕ) (S T : Finset R) (hS : S.Nonempty) (hTS : T ⊆ S) :
    tightnessPoly n T ≠ 0 ∧
    (tightnessPoly n T).totalDegree = #T ∧
    zeroProb (tightnessPoly n T) S = (#T : ℚ) / (#S : ℚ) ∧
    nonvanishingProb (tightnessPoly n T) S = 1 - (#T : ℚ) / (#S : ℚ) := by
  have hne := tightnessPoly_ne_zero n T
  have hdeg := totalDegree_tightnessPoly n T
  have hzero_eq : zeroProb (tightnessPoly n T) S = (#T : ℚ) / (#S : ℚ) := by
    have hfilt :
        {x ∈ piFinset (fun _ : Fin (n + 1) => S) | eval x (tightnessPoly n T) = 0} =
          piFinset (Fin.cons T (fun _ : Fin n => S)) := by
      ext x
      simp only [Finset.mem_filter, Fintype.mem_piFinset, eval_tightnessPoly,
        Finset.prod_eq_zero_iff, sub_eq_zero]
      constructor
      · rintro ⟨hxS, t, htT, hxt⟩ i
        refine Fin.cases ?_ ?_ i
        · simpa [hxt] using htT
        · intro j; simpa using hxS j.succ
      · intro hx
        refine ⟨fun i => ?_, x 0, ?_, rfl⟩
        · refine Fin.cases ?_ ?_ i
          · exact hTS (by simpa using hx 0)
          · intro j; simpa using hx j.succ
        · simpa using hx 0
    unfold zeroProb gridZeroProb
    rw [hfilt, Fintype.card_piFinset, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin]
    have hS_pos : (0 : ℚ) < (#S : ℚ) := by exact_mod_cast hS.card_pos
    push_cast
    rw [pow_succ']
    field_simp [hS_pos.ne']
  have hnv_eq : nonvanishingProb (tightnessPoly n T) S = 1 - (#T : ℚ) / (#S : ℚ) := by
    have hsum := zeroProb_add_nonvanishingProb (tightnessPoly n T) S hS
    linarith
  exact ⟨hne, hdeg, hzero_eq, hnv_eq⟩

end Solution
