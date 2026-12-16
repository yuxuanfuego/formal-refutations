module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Conjecture 00000009491 (Alon's Combinatorial Nullstellensatz)

Official conjecture statement (`conjectures/00000009491.md`):
- **English**: "Definition: The combinatorial Nullstellensatz: polynomial combinatorial zeros.
  Conjecture: Alon's combinatorial nulltheorem: the degree criterion of nonvanishing, with the
  combination of the criterion grid covers. (Alon combinatorial degree criterion nonvanishing grid cover)"
- **Chinese**: "定义：组合 Nullstellensatz：多项式组合零点。猜想：Alon 组合零点定理：非零化的次数判据且
  据的组合为网格覆盖。（Alon 组合零点定理次数判据非零化网格覆盖组合组合零点）"

## Main Results (100% Proved from Scratch in Lean 4)

Over an arbitrary integral domain `R` (`[CommRing R] [IsDomain R] [DecidableEq R]`):
1. `combinatorial_nullstellensatz_ideal` (**Alon 1999, Theorem 1.1 — Grid-Cover Ideal
   Representation**): if `f : MvPolynomial (Fin n) R` vanishes on the Cartesian grid
   `∏ i, S i` (with each `S i` finite and nonempty), then
   `f = ∑ i, h i * gridPoly S i` where `gridPoly S i = ∏ s ∈ S i, (X i - C s)` and every
   nonzero `h i` satisfies `(h i).totalDegree + #(S i) ≤ f.totalDegree`.
2. `combinatorial_nullstellensatz` (**Alon 1999, Theorem 1.2 — Degree Criterion for
   Nonvanishing**): if `f.totalDegree = ∑ i, t i`, the coefficient of `∏ i, X i ^ (t i)` in `f`
   is nonzero, and `t i < #(S i)` for all `i`, then there exists `a ∈ ∏ i, S i` with `eval a f ≠ 0`.
3. `grid_cover_degree_lower_bound` (**Grid-Cover Degree Criterion over any Field `K`**):
   if `f : MvPolynomial (Fin n) K` vanishes on `(∏ i, S i) \ {a*}` and `eval a* f ≠ 0`, then
   `∑ i, (#(S i) - 1) ≤ f.totalDegree`.
4. `grid_cover_degree_tight` (**Exact Sharpness of the Grid-Cover Degree Bound**): over any
   integral domain `R`, the canonical witness `∏ i, ∏ s ∈ (S i).erase (a* i), (X i - C s)`
   attains exact total degree `∑ i, (#(S i) - 1)`, vanishes on `(∏ i, S i) \ {a*}`, and is
   nonzero at `a*`.
-/

@[expose] public section

namespace Solution

open Finset MvPolynomial

/-! ### 1. Grid Polynomials and Total-Degree Accounting under `finSuccEquiv` -/

/-- The coordinate grid polynomial `g_i(X) = ∏ s ∈ S i, (X i - C s)`. -/
noncomputable def gridPoly {R : Type*} [CommRing R] {n : ℕ}
    (S : Fin n → Finset R) (i : Fin n) : MvPolynomial (Fin n) R :=
  ∏ s ∈ S i, (X i - C s)

private noncomputable def uniGridPoly {R : Type*} [CommRing R] (n : ℕ) (S0 : Finset R) :
    Polynomial (MvPolynomial (Fin n) R) :=
  ∏ s ∈ S0, (Polynomial.X - Polynomial.C (MvPolynomial.C s))

private lemma finSuccEquiv_gridPoly_zero {R : Type*} [CommRing R] {n : ℕ}
    (S : Fin (n + 1) → Finset R) :
    MvPolynomial.finSuccEquiv R n (gridPoly S 0) = uniGridPoly n (S 0) := by
  unfold gridPoly uniGridPoly
  rw [map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_sub, MvPolynomial.finSuccEquiv_X_zero]
  congr 1
  simp [MvPolynomial.finSuccEquiv_apply]

private lemma finSuccEquiv_gridPoly_succ {R : Type*} [CommRing R] {n : ℕ}
    (S : Fin (n + 1) → Finset R) (j : Fin n) :
    MvPolynomial.finSuccEquiv R n (gridPoly S j.succ) =
      Polynomial.C (gridPoly (fun k => S k.succ) j) := by
  unfold gridPoly
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [map_sub, map_sub, MvPolynomial.finSuccEquiv_X_succ]
  congr 1
  simp [MvPolynomial.finSuccEquiv_apply]

private lemma uniGridPoly_monic {R : Type*} [CommRing R] (n : ℕ) (S0 : Finset R) :
    (uniGridPoly n S0).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

private lemma uniGridPoly_natDegree {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (S0 : Finset R) : (uniGridPoly n S0).natDegree = #S0 := by
  classical
  unfold uniGridPoly
  induction S0 using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hm1 : (Polynomial.X - Polynomial.C (MvPolynomial.C a : MvPolynomial (Fin n) R)).Monic :=
      Polynomial.monic_X_sub_C _
    have hm2 : (∏ t ∈ s, (Polynomial.X - Polynomial.C (MvPolynomial.C t : MvPolynomial (Fin n) R))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    rw [hm1.natDegree_mul hm2, Polynomial.natDegree_X_sub_C, ih, add_comm]

private lemma uniGridPoly_eq_map_C {R : Type*} [CommRing R] (n : ℕ) (S0 : Finset R) :
    uniGridPoly n S0 = Polynomial.map (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)
      (∏ s ∈ S0, (Polynomial.X - Polynomial.C s)) := by
  unfold uniGridPoly
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun s _ => by simp

private lemma uniGridPoly_coeff_totalDegree {R : Type*} [CommRing R] (n : ℕ) (S0 : Finset R)
    (j : ℕ) : ((uniGridPoly n S0).coeff j).totalDegree = 0 := by
  rw [uniGridPoly_eq_map_C, Polynomial.coeff_map, MvPolynomial.totalDegree_C]

/-- Total-degree predicate on `Polynomial (MvPolynomial (Fin n) R)`:
every nonzero coefficient `P.coeff j` satisfies `(P.coeff j).totalDegree + j ≤ d`. -/
private def PolyDegLe {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (P : Polynomial (MvPolynomial (Fin n) R)) : Prop :=
  ∀ j : ℕ, P.coeff j ≠ 0 → (P.coeff j).totalDegree + j ≤ d

private lemma polyDegLe_iff_totalDegree_le {R : Type*} [CommRing R] {n : ℕ}
    (d : ℕ) (f : MvPolynomial (Fin (n + 1)) R) :
    PolyDegLe d (MvPolynomial.finSuccEquiv R n f) ↔ f.totalDegree ≤ d := by
  constructor
  · intro h
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm => ?_
    have hne : f.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    let j : ℕ := m 0
    let m' : Fin n →₀ ℕ := m.tail
    have hm_eq : Finsupp.cons j m' = m := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [j]
      · intro k; rfl
    have hcoeff_ne : ((MvPolynomial.finSuccEquiv R n f).coeff j).coeff m' ≠ 0 := by
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, hm_eq]
      exact hne
    have hpoly_ne : (MvPolynomial.finSuccEquiv R n f).coeff j ≠ 0 := by
      intro h0
      simp [h0] at hcoeff_ne
    have hdeg_j := h j hpoly_ne
    have hm'_le : m'.sum (fun _ k => k) ≤ ((MvPolynomial.finSuccEquiv R n f).coeff j).totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
    have hm_sum : m.sum (fun _ k => k) = m'.sum (fun _ k => k) + j := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_succ, add_comm]
      rfl
    omega
  · intro h j hj
    have hall : ∀ m' ∈ ((MvPolynomial.finSuccEquiv R n f).coeff j).support,
        m'.sum (fun _ k => k) + j ≤ d := by
      intro m' hm'
      have hne : f.coeff (Finsupp.cons j m') ≠ 0 := by
        rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
        exact MvPolynomial.mem_support_iff.mp hm'
      have hsum_le : (Finsupp.cons j m').sum (fun _ k => k) ≤ d :=
        le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)) h
      have hcons_sum : (Finsupp.cons j m').sum (fun _ k => k) = m'.sum (fun _ k => k) + j := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Fin.sum_univ_succ, add_comm]
        simp
      omega
    rcases MvPolynomial.support_nonempty.mpr hj with ⟨m₀, hm₀⟩
    have hj_le : j ≤ d := by have := hall m₀ hm₀; omega
    have htd : ((MvPolynomial.finSuccEquiv R n f).coeff j).totalDegree ≤ d - j := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun m' hm' => ?_
      have := hall m' hm'
      omega
    omega

private lemma polyDegLe_add {R : Type*} [CommRing R] {n : ℕ} {d : ℕ}
    {P Q : Polynomial (MvPolynomial (Fin n) R)} (hP : PolyDegLe d P) (hQ : PolyDegLe d Q) :
    PolyDegLe d (P + Q) := by
  intro j hj
  rw [Polynomial.coeff_add] at hj ⊢
  have hle : (P.coeff j + Q.coeff j).totalDegree ≤ max (P.coeff j).totalDegree (Q.coeff j).totalDegree :=
    MvPolynomial.totalDegree_add _ _
  by_cases h1 : P.coeff j = 0
  · rw [h1, zero_add] at hj ⊢
    exact hQ j hj
  · by_cases h2 : Q.coeff j = 0
    · rw [h2, add_zero] at hj ⊢
      exact hP j hj
    · have hp := hP j h1
      have hq := hQ j h2
      omega

private lemma polyDegLe_sub {R : Type*} [CommRing R] {n : ℕ} {d : ℕ}
    {P Q : Polynomial (MvPolynomial (Fin n) R)} (hP : PolyDegLe d P) (hQ : PolyDegLe d Q) :
    PolyDegLe d (P - Q) := by
  intro j hj
  rw [Polynomial.coeff_sub] at hj ⊢
  have hle : (P.coeff j - Q.coeff j).totalDegree ≤ max (P.coeff j).totalDegree (Q.coeff j).totalDegree :=
    MvPolynomial.totalDegree_sub _ _
  by_cases h1 : P.coeff j = 0
  · rw [h1, zero_sub] at hj ⊢
    have h2 : Q.coeff j ≠ 0 := by intro h0; rw [h0, neg_zero] at hj; exact hj rfl
    rw [MvPolynomial.totalDegree_neg]
    exact hQ j h2
  · by_cases h2 : Q.coeff j = 0
    · rw [h2, sub_zero] at hj ⊢
      exact hP j h1
    · have hp := hP j h1
      have hq := hQ j h2
      omega

private lemma coeff_monomial_mul_general {A : Type*} [Semiring A] (k j : ℕ) (c : A)
    (p : Polynomial A) :
    (Polynomial.monomial k c * p).coeff j = if k ≤ j then c * p.coeff (j - k) else 0 := by
  by_cases hkj : k ≤ j
  · simp only [hkj, ↓reduceIte]
    have hj : j = (j - k) + k := (Nat.sub_add_cancel hkj).symm
    conv_lhs => rw [hj]
    rw [Polynomial.coeff_monomial_mul]
  · simp only [hkj, ↓reduceIte]
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hadd : x.1 + x.2 = j := Finset.mem_antidiagonal.mp hx
    have hne : k ≠ x.1 := by omega
    rw [Polynomial.coeff_monomial]
    simp [hne]

private lemma polyDegLe_monomial_mul_uniGridPoly {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {S0 : Finset R} {k d : ℕ} {c : MvPolynomial (Fin n) R}
    (hc : c.totalDegree + k + #S0 ≤ d) :
    PolyDegLe d (Polynomial.monomial k c * uniGridPoly n S0) := by
  intro j hj
  rw [coeff_monomial_mul_general] at hj ⊢
  split_ifs at hj ⊢ with hkj
  · have hdeg_g : (uniGridPoly n S0).natDegree = #S0 := uniGridPoly_natDegree n S0
    have hsub_le : j - k ≤ #S0 := by
      by_contra hgt
      have h0 : (uniGridPoly n S0).coeff (j - k) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0, mul_zero] at hj
      exact hj rfl
    have htd_mul : (c * (uniGridPoly n S0).coeff (j - k)).totalDegree ≤ c.totalDegree := by
      calc (c * (uniGridPoly n S0).coeff (j - k)).totalDegree
          ≤ c.totalDegree + ((uniGridPoly n S0).coeff (j - k)).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = c.totalDegree := by rw [uniGridPoly_coeff_totalDegree, add_zero]
    omega
  · exact absurd rfl hj

/-! ### 2. Total-Degree-Preserving Monic Division by `uniGridPoly` -/

private lemma exists_div_rem_uniGridPoly {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (S0 : Finset R) (hS0 : S0.Nonempty) (d : ℕ) :
    ∀ P : Polynomial (MvPolynomial (Fin n) R), PolyDegLe d P →
      ∃ Q R_poly : Polynomial (MvPolynomial (Fin n) R),
        P = Q * uniGridPoly n S0 + R_poly ∧
        (R_poly = 0 ∨ R_poly.natDegree < #S0) ∧
        (Q = 0 ∨ (#S0 ≤ d ∧ PolyDegLe (d - #S0) Q)) ∧
        PolyDegLe d R_poly := by
  intro P
  induction hdegP : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ k ih =>
    intro hP
    by_cases hlt : P = 0 ∨ k < #S0
    · refine ⟨0, P, by simp, ?_, Or.inl rfl, hP⟩
      rcases hlt with rfl | hk
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    · push Not at hlt
      rcases hlt with ⟨hP0, hge⟩
      set c := P.coeff k
      have hc0 : c ≠ 0 := by
        intro hc
        have hlc : P.leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, hdegP]
          exact hc
        exact hP0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
      have hck : c.totalDegree + k ≤ d := hP k hc0
      have hS0_le_d : #S0 ≤ d := by omega
      let step : Polynomial (MvPolynomial (Fin n) R) := Polynomial.monomial (k - #S0) c
      let P' : Polynomial (MvPolynomial (Fin n) R) := P - step * uniGridPoly n S0
      have hstep_deg : PolyDegLe d (step * uniGridPoly n S0) :=
        polyDegLe_monomial_mul_uniGridPoly (by omega)
      have hP'_deg : PolyDegLe d P' := polyDegLe_sub hP hstep_deg
      have hP'_natDeg_lt : P'.natDegree < k := by
        have hS0_pos : 0 < #S0 := hS0.card_pos
        have hk_pos : 0 < k := by omega
        have hcoeff_ge : ∀ j : ℕ, k ≤ j → P'.coeff j = 0 := by
          intro j hj
          dsimp only [P', step]
          rw [Polynomial.coeff_sub, coeff_monomial_mul_general]
          have hsub_ge : k - #S0 ≤ j := by omega
          simp only [hsub_ge, ↓reduceIte]
          by_cases hjk : j = k
          · subst hjk
            have hidx : j - (j - #S0) = #S0 := by omega
            rw [hidx]
            have hlc : (uniGridPoly n S0).coeff #S0 = 1 := by
              rw [← uniGridPoly_natDegree n S0]
              exact (uniGridPoly_monic n S0).leadingCoeff
            rw [hlc, mul_one, sub_self]
          · have hP_zero : P.coeff j = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hg_zero : (uniGridPoly n S0).coeff (j - (k - #S0)) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by
                rw [uniGridPoly_natDegree n S0]; omega)
            rw [hP_zero, hg_zero, mul_zero, sub_zero]
        by_cases hP'0 : P' = 0
        · rw [hP'0, Polynomial.natDegree_zero]; exact hk_pos
        · by_contra hnot
          have hge' : k ≤ P'.natDegree := by omega
          have hlc' : P'.leadingCoeff = 0 := hcoeff_ge P'.natDegree hge'
          exact hP'0 (Polynomial.leadingCoeff_eq_zero.mp hlc')
      rcases ih P'.natDegree hP'_natDeg_lt P' rfl hP'_deg with ⟨Q', R_poly, hEq', hRlt, hQ'deg, hRdeg⟩
      refine ⟨Q' + step, R_poly, ?_, hRlt, ?_, hRdeg⟩
      · have : P = P' + step * uniGridPoly n S0 := by dsimp only [P']; ring
        rw [this, hEq']
        ring
      · right
        refine ⟨hS0_le_d, ?_⟩
        have hstep_Q : PolyDegLe (d - #S0) step := by
          intro j hj
          by_cases hjeq : k - #S0 = j
          · subst hjeq
            have hcoeff : step.coeff (k - #S0) = c := by simp [step]
            rw [hcoeff]
            omega
          · exfalso
            apply hj
            simp [step, Polynomial.coeff_monomial, hjeq]
        rcases hQ'deg with rfl | ⟨_, hQ'⟩
        · simpa using hstep_Q
        · exact polyDegLe_add hQ' hstep_Q

/-! ### 3. Alon's Combinatorial Nullstellensatz — Theorem 1.1 (Ideal / Grid-Cover Form) -/

private lemma totalDegree_rename_succ {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) :
    (MvPolynomial.rename Fin.succ p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le Fin.succ p

private lemma totalDegree_X_pow_mul_rename_succ {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (j : ℕ) (p : MvPolynomial (Fin n) R) :
    ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
      MvPolynomial.rename Fin.succ p).totalDegree ≤ p.totalDegree + j := by
  calc ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
          MvPolynomial.rename Fin.succ p).totalDegree
      ≤ ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j).totalDegree +
          (MvPolynomial.rename Fin.succ p).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ j + p.totalDegree := by
        have h1 : ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j).totalDegree ≤ j := by
          have hpow := MvPolynomial.totalDegree_pow (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) j
          rw [MvPolynomial.totalDegree_X, mul_one] at hpow
          exact hpow
        have h2 := totalDegree_rename_succ p
        omega
    _ = p.totalDegree + j := add_comm _ _

private lemma totalDegree_sum_le {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private lemma finSuccEquiv_symm_eq_sum {R : Type*} [CommRing R] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin n) R)) (m : ℕ) (hm : P = 0 ∨ P.natDegree < m) :
    (MvPolynomial.finSuccEquiv R n).symm P =
      ∑ j ∈ Finset.range m,
        (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
          MvPolynomial.rename Fin.succ (P.coeff j) := by
  apply (MvPolynomial.finSuccEquiv R n).injective
  rw [AlgEquiv.apply_symm_apply, map_sum]
  have hterm : ∀ j ∈ Finset.range m,
      MvPolynomial.finSuccEquiv R n
        ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
          MvPolynomial.rename Fin.succ (P.coeff j)) =
        Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    intro j _
    rw [map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero, mul_comm]
    congr 1
    induction (P.coeff j) using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.finSuccEquiv_apply]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p k ih =>
      simp [map_mul, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_succ, ih]
  rw [Finset.sum_congr rfl hterm]
  rcases hm with rfl | hlt
  · simp
  · conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    refine Finset.sum_subset (Finset.range_mono (by omega : P.natDegree + 1 ≤ m)) fun j _ hj_not => ?_
    have hge : P.natDegree + 1 ≤ j := by
      simp only [Finset.mem_range] at hj_not
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]

/-- **Alon's Combinatorial Nullstellensatz — Theorem 1.1 (Ideal / Grid-Cover Form)**:
Let `R` be an integral domain, `S : Fin n → Finset R` nonempty finite subsets, and
`f : MvPolynomial (Fin n) R`. If `f` vanishes on the entire grid `∏ i, S i`, then
`f = ∑ i, h i * gridPoly S i` for polynomials `h : Fin n → MvPolynomial (Fin n) R`
such that every nonzero `h i` satisfies `(h i).totalDegree + #(S i) ≤ f.totalDegree`. -/
theorem combinatorial_nullstellensatz_ideal {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R] :
    ∀ {n : ℕ} (S : Fin n → Finset R) (_ : ∀ i, (S i).Nonempty)
      (f : MvPolynomial (Fin n) R),
      (∀ a : Fin n → R, (∀ i, a i ∈ S i) → eval a f = 0) →
      ∃ h : Fin n → MvPolynomial (Fin n) R,
        f = ∑ i : Fin n, h i * gridPoly S i ∧
        ∀ i : Fin n, h i = 0 ∨ (h i).totalDegree + #(S i) ≤ f.totalDegree
  | 0, S, _, f, hvan => by
    refine ⟨Fin.elim0, ?_, fun i => i.elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [MvPolynomial.eq_C_of_isEmpty f]
    have h0 := hvan Fin.elim0 (fun i => i.elim0)
    rw [MvPolynomial.eq_C_of_isEmpty f, MvPolynomial.eval_C] at h0
    simp [h0]
  | n + 1, S, hS, f, hvan => by
    have hf_pdeg : PolyDegLe f.totalDegree (MvPolynomial.finSuccEquiv R n f) :=
      (polyDegLe_iff_totalDegree_le f.totalDegree f).mpr le_rfl
    rcases exists_div_rem_uniGridPoly (S 0) (hS 0) f.totalDegree
      (MvPolynomial.finSuccEquiv R n f) hf_pdeg with
      ⟨Q, R_poly, hdiv, hRlt, hQdeg, hRdeg⟩
    let h0 : MvPolynomial (Fin (n + 1)) R := (MvPolynomial.finSuccEquiv R n).symm Q
    let r : MvPolynomial (Fin (n + 1)) R := (MvPolynomial.finSuccEquiv R n).symm R_poly
    have hf_eq : f = h0 * gridPoly S 0 + r := by
      apply (MvPolynomial.finSuccEquiv R n).injective
      rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        finSuccEquiv_gridPoly_zero]
      exact hdiv
    -- Show every coefficient `R_poly.coeff j` vanishes on the n-dimensional tail grid
    have hR_coeff_van : ∀ j : ℕ, ∀ a' : Fin n → R, (∀ i, a' i ∈ S i.succ) →
        eval a' (R_poly.coeff j) = 0 := by
      intro j a' ha'
      let u : Polynomial R := R_poly.map (MvPolynomial.eval a')
      have hu_roots : ∀ s ∈ S 0, u.eval s = 0 := by
        intro s hs
        let a : Fin (n + 1) → R := Fin.cons s a'
        have hcons_in : ∀ i : Fin (n + 1), a i ∈ S i := by
          intro i
          refine Fin.cases ?_ ?_ i
          · simpa [a] using hs
          · intro k; simpa [a] using ha' k
        have hfv : eval a f = 0 := hvan a hcons_in
        have hgv : eval a (gridPoly S 0) = 0 := by
          unfold gridPoly
          rw [map_prod]
          exact Finset.prod_eq_zero hs (by simp [a, eval_X, eval_C])
        have hrv : eval a r = 0 := by
          rw [hf_eq, map_add, map_mul, hgv, mul_zero, zero_add] at hfv
          exact hfv
        have heval_u : u.eval s = eval a r := by
          dsimp only [u, a]
          have hfin : MvPolynomial.finSuccEquiv R n r = R_poly := AlgEquiv.apply_symm_apply _ _
          rw [← hfin, ← MvPolynomial.eval_eq_eval_mv_eval']
        rw [heval_u, hrv]
      have hu_zero : u = 0 := by
        by_contra hu0
        have hsub : (S 0).val ⊆ u.roots := by
          intro s hs
          rw [Polynomial.mem_roots hu0, Polynomial.IsRoot.def]
          exact hu_roots s hs
        have hcard_le : #(S 0) ≤ u.natDegree := by
          calc #(S 0) = Multiset.card (S 0).val := rfl
            _ ≤ Multiset.card u.roots := Multiset.card_le_card (Multiset.le_iff_subset (S 0).nodup |>.mpr hsub)
            _ ≤ u.natDegree := u.card_roots'
        have hu_deg : u.natDegree ≤ R_poly.natDegree := Polynomial.natDegree_map_le
        rcases hRlt with hR0 | hRdeg_lt
        · exact hu0 (by simp [u, hR0])
        · omega
      have h0_eq : u.coeff j = 0 := by rw [hu_zero, Polynomial.coeff_zero]
      simpa [u, Polynomial.coeff_map] using h0_eq
    -- Apply IH to each coefficient `R_poly.coeff j`
    let S' : Fin n → Finset R := fun i => S i.succ
    have hS' : ∀ i, (S' i).Nonempty := fun i => hS i.succ
    have hIH : ∀ j : ℕ, ∃ hj : Fin n → MvPolynomial (Fin n) R,
        R_poly.coeff j = ∑ i : Fin n, hj i * gridPoly S' i ∧
        ∀ i : Fin n, hj i = 0 ∨ (hj i).totalDegree + #(S' i) ≤ (R_poly.coeff j).totalDegree :=
      fun j => combinatorial_nullstellensatz_ideal S' hS' (R_poly.coeff j) (hR_coeff_van j)
    choose h_tail hh_eq hh_deg using hIH
    -- Reassemble `H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R`
    let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R :=
      Fin.cons h0 fun i =>
        ∑ j ∈ Finset.range #(S 0),
          (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
            MvPolynomial.rename Fin.succ (h_tail j i)
    refine ⟨H, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [H, Fin.cons_zero, Fin.cons_succ]
      rw [hf_eq]
      congr 1
      dsimp only [r]
      rw [finSuccEquiv_symm_eq_sum R_poly #(S 0) hRlt]
      calc ∑ j ∈ Finset.range #(S 0),
              (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
                MvPolynomial.rename Fin.succ (R_poly.coeff j)
          = ∑ j ∈ Finset.range #(S 0),
              ∑ i : Fin n,
                ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
                  MvPolynomial.rename Fin.succ (h_tail j i)) *
                  gridPoly S i.succ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hh_eq j, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_mul, ← mul_assoc]
            congr 1
            unfold gridPoly S'
            rw [map_prod]
            refine Finset.prod_congr rfl fun s _ => by
              simp [map_sub, MvPolynomial.rename_X]
        _ = ∑ i : Fin n,
              (∑ j ∈ Finset.range #(S 0),
                (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
                  MvPolynomial.rename Fin.succ (h_tail j i)) *
                gridPoly S i.succ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [H, Fin.cons_zero]
        rcases hQdeg with hQ0 | ⟨hS0_le, hQle⟩
        · left; simp [h0, hQ0]
        · right
          have htd : h0.totalDegree ≤ f.totalDegree - #(S 0) := by
            rw [← polyDegLe_iff_totalDegree_le]
            simpa [h0] using hQle
          omega
      · intro k
        simp only [H, Fin.cons_succ]
        by_cases hH0 : (∑ j ∈ Finset.range #(S 0),
            (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
              MvPolynomial.rename Fin.succ (h_tail j k)) = 0
        · exact Or.inl hH0
        · right
          have hex : ∃ j ∈ Finset.range #(S 0), h_tail j k ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hH0
            refine Finset.sum_eq_zero fun j hj => by rw [hall j hj, map_zero, mul_zero]
          rcases hex with ⟨j₀, _, hj₀_ne⟩
          have hR_j0_ne : R_poly.coeff j₀ ≠ 0 := by
            intro h0
            rcases hh_deg j₀ k with h | h
            · exact hj₀_ne h
            · rw [h0, MvPolynomial.totalDegree_zero] at h
              dsimp only [S'] at h
              have := (hS k.succ).card_pos
              omega
          have hSk_le : #(S k.succ) ≤ f.totalDegree := by
            have h1 := hRdeg j₀ hR_j0_ne
            rcases hh_deg j₀ k with h | h
            · exact absurd h hj₀_ne
            · dsimp only [S'] at h; omega
          have hsum_le : (∑ j ∈ Finset.range #(S 0),
              (X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) R) ^ j *
                MvPolynomial.rename Fin.succ (h_tail j k)).totalDegree ≤
                f.totalDegree - #(S k.succ) := by
            refine totalDegree_sum_le _ _ _ fun j _ => ?_
            rcases hh_deg j k with h0 | hle
            · simp [h0]
            · dsimp only [S'] at hle
              have hRj_ne : R_poly.coeff j ≠ 0 := by
                intro h0
                rw [h0, MvPolynomial.totalDegree_zero] at hle
                have := (hS k.succ).card_pos
                omega
              have hRj_deg := hRdeg j hRj_ne
              have hterm := totalDegree_X_pow_mul_rename_succ j (h_tail j k)
              omega
          omega

/-! ### 4. Alon's Combinatorial Nullstellensatz — Theorem 1.2 (Degree Criterion for Nonvanishing) -/

private lemma support_gridPoly_subset {R : Type*} [CommRing R] {n : ℕ}
    (S : Fin n → Finset R) (i : Fin n) :
    ∀ β ∈ (gridPoly S i).support, ∃ k : ℕ, β = Finsupp.single i k := by
  classical
  unfold gridPoly
  generalize S i = T
  induction T using Finset.induction_on with
  | empty =>
    intro β hβ
    rw [Finset.prod_empty] at hβ
    have h0 : β = 0 := by
      by_contra hne
      have : (1 : MvPolynomial (Fin n) R).coeff β = 0 := by
        rw [MvPolynomial.coeff_one]; simp [Ne.symm hne]
      exact MvPolynomial.mem_support_iff.mp hβ this
    exact ⟨0, by simp [h0]⟩
  | insert s T hs ih =>
    intro β hβ
    rw [Finset.prod_insert hs] at hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hβ
    have hex : ∃ p ∈ Finset.antidiagonal β,
        (X i - C s : MvPolynomial (Fin n) R).coeff p.1 * (∏ a ∈ T, (X i - C a)).coeff p.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hβ (Finset.sum_eq_zero hall)
    rcases hex with ⟨⟨α₁, α₂⟩, hanti, hne⟩
    have h1 : (X i - C s : MvPolynomial (Fin n) R).coeff α₁ ≠ 0 := left_ne_zero_of_mul hne
    have h2 : (∏ a ∈ T, (X i - C a)).coeff α₂ ≠ 0 := right_ne_zero_of_mul hne
    rcases ih α₂ (MvPolynomial.mem_support_iff.mpr h2) with ⟨k₂, rfl⟩
    have hα₁ : α₁ = 0 ∨ α₁ = Finsupp.single i 1 := by
      by_contra hneither
      push Not at hneither
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C] at h1
      simp [Ne.symm hneither.1, Ne.symm hneither.2] at h1
    have hsum : α₁ + Finsupp.single i k₂ = β := Finset.mem_antidiagonal.mp hanti
    rcases hα₁ with rfl | rfl
    · exact ⟨k₂, by simpa using hsum.symm⟩
    · exact ⟨1 + k₂, by rw [← hsum, Finsupp.single_add]⟩

/-- **Alon's Combinatorial Nullstellensatz — Theorem 1.2 (Degree Criterion for Nonvanishing)**:
Let `R` be an integral domain, `f : MvPolynomial (Fin n) R`, `t : Fin n → ℕ`, and
`S : Fin n → Finset R`. If `f.totalDegree = ∑ i, t i`, the coefficient of the monomial
`∏ i, X i ^ (t i)` in `f` is nonzero, and `t i < #(S i)` for every `i`, then there exists
`a : Fin n → R` with `∀ i, a i ∈ S i` such that `eval a f ≠ 0`. -/
theorem combinatorial_nullstellensatz {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} (f : MvPolynomial (Fin n) R) (t : Fin n → ℕ) (S : Fin n → Finset R)
    (hdeg : f.totalDegree = ∑ i : Fin n, t i)
    (hcoeff : f.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0)
    (hcard : ∀ i : Fin n, t i < #(S i)) :
    ∃ a : Fin n → R, (∀ i : Fin n, a i ∈ S i) ∧ eval a f ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hS : ∀ i : Fin n, (S i).Nonempty := fun i =>
    Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le (t i)) (hcard i))
  rcases combinatorial_nullstellensatz_ideal S hS f hnone with ⟨h, hf_eq, hh_deg⟩
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have hm_sum : m.sum (fun _ k => k) = f.totalDegree := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), hdeg]
    rfl
  have hzero_each : ∀ i : Fin n, (h i * gridPoly S i).coeff m = 0 := by
    intro i
    rcases hh_deg i with h0 | hle
    · simp [h0]
    · rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      by_cases h1 : (h i).coeff p.1 = 0
      · rw [h1, zero_mul]
      · by_cases h2 : (gridPoly S i).coeff p.2 = 0
        · rw [h2, mul_zero]
        · exfalso
          have hα_le : p.1.sum (fun _ k => k) ≤ (h i).totalDegree :=
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h1)
          rcases support_gridPoly_subset S i p.2 (MvPolynomial.mem_support_iff.mpr h2) with ⟨k, hk⟩
          have hadd : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
          have hk_le : k ≤ t i := by
            have := congrArg (fun g : Fin n →₀ ℕ => g i) hadd
            simp only [Finsupp.add_apply, hk, Finsupp.single_eq_same] at this
            have hmi : m i = t i := rfl
            omega
          have hsum_add : p.1.sum (fun _ r => r) + p.2.sum (fun _ r => r) = m.sum (fun _ r => r) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
              Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← hadd, Finsupp.add_apply]
          have hp2_sum : p.2.sum (fun _ r => r) = k := by
            rw [hk, Finsupp.sum_single_index rfl]
          have hti_lt : t i < #(S i) := hcard i
          omega
  have hfm : f.coeff m = 0 := by
    rw [hf_eq, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun i _ => hzero_each i
  exact hcoeff hfm

/-! ### 5. Grid-Cover Degree Criterion Corollary (Alon–Füredi Single-Uncovered-Point Bound) -/

private lemma totalDegree_prod_le {R : Type*} [CommRing R] {σ ι : Type*}
    (s : Finset ι) (g : ι → MvPolynomial σ R) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

private lemma prod_X_sub_C_top_coeff {R : Type*} [CommRing R] {n : ℕ}
    (i : Fin n) (U : Finset R) :
    (∏ s ∈ U, (X i - C s : MvPolynomial (Fin n) R)).coeff (Finsupp.single i #U) = 1 ∧
    ∀ β ∈ (∏ s ∈ U, (X i - C s : MvPolynomial (Fin n) R)).support,
      ∃ k ≤ #U, β = Finsupp.single i k := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun β hβ => ?_⟩
    rw [Finset.prod_empty] at hβ
    have h0 : β = 0 := by
      by_contra hne
      have h1 : (1 : MvPolynomial (Fin n) R).coeff β = 0 := by
        rw [MvPolynomial.coeff_one]; simp [Ne.symm hne]
      exact MvPolynomial.mem_support_iff.mp hβ h1
    exact ⟨0, le_rfl, by simp [h0]⟩
  | insert s U hs ih =>
    rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs]
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.coeff_mul]
      have honly : ∀ p ∈ Finset.antidiagonal (Finsupp.single i (#U + 1)),
          p ≠ (Finsupp.single i 1, Finsupp.single i #U) →
          (X i - C s : MvPolynomial (Fin n) R).coeff p.1 *
            (∏ a ∈ U, (X i - C a)).coeff p.2 = 0 := by
        intro p hp hne
        by_cases h1 : (X i - C s : MvPolynomial (Fin n) R).coeff p.1 = 0
        · rw [h1, zero_mul]
        · by_cases h2 : (∏ a ∈ U, (X i - C a)).coeff p.2 = 0
          · rw [h2, mul_zero]
          · exfalso
            rcases ih.2 p.2 (MvPolynomial.mem_support_iff.mpr h2) with ⟨k, hk_le, hk_eq⟩
            have hα₁ : p.1 = 0 ∨ p.1 = Finsupp.single i 1 := by
              by_contra hneither; push Not at hneither
              rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C] at h1
              simp [Ne.symm hneither.1, Ne.symm hneither.2] at h1
            have hadd : p.1 + p.2 = Finsupp.single i (#U + 1) := Finset.mem_antidiagonal.mp hp
            rcases hα₁ with h0 | h1eq
            · have := congrArg (fun g : Fin n →₀ ℕ => g i) hadd
              simp [h0, hk_eq] at this; omega
            · have := congrArg (fun g : Fin n →₀ ℕ => g i) hadd
              simp [h1eq, hk_eq] at this
              have hk_eqU : k = #U := by omega
              exact hne (Prod.ext h1eq (by rw [hk_eq, hk_eqU]))
      rw [Finset.sum_eq_single (Finsupp.single i 1, Finsupp.single i #U)
        (fun p hp hne => honly p hp hne)
        (fun hnot => absurd (Finset.mem_antidiagonal.mpr (by rw [← Finsupp.single_add, add_comm])) hnot)]
      have hc1 : (X i - C s : MvPolynomial (Fin n) R).coeff (Finsupp.single i 1) = 1 := by
        have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 1 := by
          intro h; have := congrArg (fun g => g i) h; simp at this
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0]
      rw [hc1, ih.1, one_mul]
    · intro β hβ
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hβ
      have hex : ∃ p ∈ Finset.antidiagonal β,
          (X i - C s : MvPolynomial (Fin n) R).coeff p.1 * (∏ a ∈ U, (X i - C a)).coeff p.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact hβ (Finset.sum_eq_zero hall)
      rcases hex with ⟨⟨α₁, α₂⟩, hanti, hne⟩
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      rcases ih.2 α₂ (MvPolynomial.mem_support_iff.mpr h2) with ⟨k, hk_le, rfl⟩
      have hα₁ : α₁ = 0 ∨ α₁ = Finsupp.single i 1 := by
        by_contra hneither; push Not at hneither
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C] at h1
        simp [Ne.symm hneither.1, Ne.symm hneither.2] at h1
      have hadd : α₁ + Finsupp.single i k = β := Finset.mem_antidiagonal.mp hanti
      rcases hα₁ with rfl | rfl
      · exact ⟨k, by omega, by simpa using hadd.symm⟩
      · exact ⟨1 + k, by omega, by rw [← hadd, Finsupp.single_add]⟩

private lemma finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, (f i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx _ => simp [Finset.sum_insert hx]

private lemma prod_gridPoly_top_coeff {R : Type*} [CommRing R] {n : ℕ}
    (T : Fin n → Finset R) (I : Finset (Fin n)) :
    (∏ i ∈ I, gridPoly T i).coeff (∑ i ∈ I, Finsupp.single i #(T i)) = 1 ∧
    ∀ β ∈ (∏ i ∈ I, gridPoly T i).support, ∀ j : Fin n,
      (j ∈ I → β j ≤ #(T j)) ∧ (j ∉ I → β j = 0) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun β hβ j => ?_⟩
    rw [Finset.prod_empty] at hβ
    have h0 : β = 0 := by
      by_contra hne
      have h1 : (1 : MvPolynomial (Fin n) R).coeff β = 0 := by
        rw [MvPolynomial.coeff_one]; simp [Ne.symm hne]
      exact MvPolynomial.mem_support_iff.mp hβ h1
    simp [h0]
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have htop_a := prod_X_sub_C_top_coeff a (T a)
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.coeff_mul]
      have honly : ∀ p ∈ Finset.antidiagonal (Finsupp.single a #(T a) + ∑ i ∈ I, Finsupp.single i #(T i)),
          p ≠ (Finsupp.single a #(T a), ∑ i ∈ I, Finsupp.single i #(T i)) →
          (gridPoly T a).coeff p.1 * (∏ i ∈ I, gridPoly T i).coeff p.2 = 0 := by
        intro p hp hne
        by_cases h1 : (gridPoly T a).coeff p.1 = 0
        · rw [h1, zero_mul]
        · by_cases h2 : (∏ i ∈ I, gridPoly T i).coeff p.2 = 0
          · rw [h2, mul_zero]
          · exfalso
            rcases htop_a.2 p.1 (MvPolynomial.mem_support_iff.mpr h1) with ⟨ka, _, hka⟩
            have hp2_a : p.2 a = 0 := (ih.2 p.2 (MvPolynomial.mem_support_iff.mpr h2) a).2 ha
            have hadd : p.1 + p.2 = Finsupp.single a #(T a) + ∑ i ∈ I, Finsupp.single i #(T i) :=
              Finset.mem_antidiagonal.mp hp
            have hsum_a : (∑ i ∈ I, Finsupp.single i #(T i)) a = 0 := by
              rw [finsupp_finset_sum_apply]
              refine Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (fun h => ha (h ▸ hi))
            have hka_eq : ka = #(T a) := by
              have hval := congrArg (fun g : Fin n →₀ ℕ => g a) hadd
              simp only [Finsupp.add_apply, hka, Finsupp.single_eq_same, hp2_a, add_zero, hsum_a] at hval
              exact hval
            have hp1_eq : p.1 = Finsupp.single a #(T a) := by rw [hka, hka_eq]
            have hp2_eq : p.2 = ∑ i ∈ I, Finsupp.single i #(T i) := by
              rw [hp1_eq] at hadd
              exact add_left_cancel hadd
            exact hne (Prod.ext hp1_eq hp2_eq)
      have hmem : (Finsupp.single a #(T a), ∑ i ∈ I, Finsupp.single i #(T i)) ∈
          Finset.antidiagonal (Finsupp.single a #(T a) + ∑ i ∈ I, Finsupp.single i #(T i)) :=
        Finset.mem_antidiagonal.mpr rfl
      rw [Finset.sum_eq_single_of_mem _ hmem honly]
      rw [show (gridPoly T a).coeff (Finsupp.single a #(T a)) = 1 from htop_a.1, ih.1, one_mul]
    · intro β hβ j
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hβ
      have hex : ∃ p ∈ Finset.antidiagonal β,
          (gridPoly T a).coeff p.1 * (∏ i ∈ I, gridPoly T i).coeff p.2 ≠ 0 := by
        by_contra hall; push Not at hall; exact hβ (Finset.sum_eq_zero hall)
      rcases hex with ⟨⟨α₁, α₂⟩, hanti, hne⟩
      have h1 := left_ne_zero_of_mul hne
      have h2 := right_ne_zero_of_mul hne
      rcases htop_a.2 α₁ (MvPolynomial.mem_support_iff.mpr h1) with ⟨ka, hka_le, hka⟩
      have hadd : α₁ + α₂ = β := Finset.mem_antidiagonal.mp hanti
      have hβj : β j = α₁ j + α₂ j := by rw [← hadd, Finsupp.add_apply]
      have h2j := ih.2 α₂ (MvPolynomial.mem_support_iff.mpr h2) j
      constructor
      · intro hj
        rcases Finset.mem_insert.mp hj with rfl | hjI
        · rw [hβj, hka, Finsupp.single_eq_same, h2j.2 ha, add_zero]; exact hka_le
        · have hja : j ≠ a := fun h => ha (h ▸ hjI)
          rw [hβj, hka, Finsupp.single_eq_of_ne hja, zero_add]
          exact h2j.1 hjI
      · intro hj
        have hja : j ≠ a := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
        have hjI : j ∉ I := fun h => hj (Finset.mem_insert.mpr (Or.inr h))
        rw [hβj, hka, Finsupp.single_eq_of_ne hja, h2j.2 hjI, add_zero]

/-- **Grid-Cover Degree Lower Bound (over any Field `K`)**:
If `f : MvPolynomial (Fin n) K` vanishes on every point of `∏ i, S i` except a single point
`a* ∈ ∏ i, S i` where `eval a* f ≠ 0`, then `∑ i, (#(S i) - 1) ≤ f.totalDegree`. -/
theorem grid_cover_degree_lower_bound {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} (S : Fin n → Finset K) (aStar : Fin n → K) (haStar : ∀ i, aStar i ∈ S i)
    (f : MvPolynomial (Fin n) K) (hf_nz : eval aStar f ≠ 0)
    (hf_van : ∀ a : Fin n → K, (∀ i, a i ∈ S i) → a ≠ aStar → eval a f = 0) :
    ∑ i : Fin n, (#(S i) - 1) ≤ f.totalDegree := by
  by_contra hlt
  push Not at hlt
  let T : Fin n → Finset K := fun i => (S i).erase (aStar i)
  let q : MvPolynomial (Fin n) K := ∏ i : Fin n, gridPoly T i
  have hT_card : ∀ i : Fin n, #(T i) = #(S i) - 1 := fun i =>
    Finset.card_erase_of_mem (haStar i)
  have hq_nz : eval aStar q ≠ 0 := by
    unfold q gridPoly
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    have hne : s ≠ aStar i := (Finset.mem_erase.mp hs).1
    simp [eval_X, eval_C, sub_ne_zero, hne.symm]
  have hq_van : ∀ a : Fin n → K, (∀ i, a i ∈ S i) → a ≠ aStar → eval a q = 0 := by
    intro a ha hne
    have hex : ∃ i : Fin n, a i ≠ aStar i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hmemT : a i₀ ∈ T i₀ := Finset.mem_erase.mpr ⟨hi₀, ha i₀⟩
    unfold q
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    unfold gridPoly
    rw [map_prod]
    exact Finset.prod_eq_zero hmemT (by simp [eval_X, eval_C])
  let t : Fin n → ℕ := fun i => #(T i)
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have hq_deg_le : q.totalDegree ≤ ∑ i : Fin n, t i := by
    dsimp only [q]
    refine le_trans (totalDegree_prod_le Finset.univ (gridPoly T)) (Finset.sum_le_sum fun i _ => ?_)
    unfold gridPoly
    refine le_trans (totalDegree_prod_le (T i) (fun s => X i - C s)) ?_
    calc ∑ s ∈ T i, (X i - C s : MvPolynomial (Fin n) K).totalDegree
        ≤ ∑ _ ∈ T i, 1 := Finset.sum_le_sum fun s _ => by
          simpa [MvPolynomial.totalDegree_X] using
            MvPolynomial.totalDegree_sub_C_le (X i : MvPolynomial (Fin n) K) s
      _ = t i := by simp [t]
  have hq_coeff_m : q.coeff m = 1 := by
    have hm_eq : ∑ i ∈ (Finset.univ : Finset (Fin n)), Finsupp.single i #(T i) = m := by
      ext j
      rw [finsupp_finset_sum_apply]
      simp [m, t, Finsupp.single_apply]
    simpa [q, hm_eq] using (prod_gridPoly_top_coeff T Finset.univ).1
  let c : K := eval aStar q / eval aStar f
  let g : MvPolynomial (Fin n) K := q - C c * f
  have hg_van : ∀ a : Fin n → K, (∀ i, a i ∈ S i) → eval a g = 0 := by
    intro a ha
    by_cases hEq : a = aStar
    · rw [hEq]
      simp only [g, c, map_sub, map_mul, eval_C]
      have : eval aStar q / eval aStar f * eval aStar f = eval aStar q := div_mul_cancel₀ _ hf_nz
      rw [this, sub_self]
    · simp only [g, map_sub, map_mul, eval_C, hq_van a ha hEq, hf_van a ha hEq, mul_zero, sub_zero]
  have hf_lt : f.totalDegree < ∑ i : Fin n, t i := by
    simpa [t, hT_card] using hlt
  have hmsum : m.sum (fun _ k => k) = ∑ i : Fin n, t i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
  have hfm : f.coeff m = 0 := by
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    omega
  have hgm : g.coeff m = 1 := by
    simp [g, MvPolynomial.coeff_C_mul, hq_coeff_m, hfm]
  have hg_deg : g.totalDegree = ∑ i : Fin n, t i := by
    apply le_antisymm
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hq_deg_le ?_)
      have hcf : (C c * f).totalDegree ≤ f.totalDegree := by
        simpa [MvPolynomial.totalDegree_C] using MvPolynomial.totalDegree_mul (C c) f
      omega
    · have hmem : m ∈ g.support := by rw [MvPolynomial.mem_support_iff, hgm]; exact one_ne_zero
      have hle := MvPolynomial.le_totalDegree hmem
      omega
  have ht_lt : ∀ i : Fin n, t i < #(S i) := by
    intro i
    have hpos : 0 < #(S i) := Finset.card_pos.mpr ⟨aStar i, haStar i⟩
    rw [show t i = #(S i) - 1 from hT_card i]
    omega
  rcases combinatorial_nullstellensatz g t S hg_deg (by rw [hgm]; exact one_ne_zero) ht_lt with
    ⟨a, haS, ha_nz⟩
  exact ha_nz (hg_van a haS)

/-- **Exact Sharpness of the Grid-Cover Degree Criterion**:
For any finite grid `∏ i, S i` over an integral domain `R` and any point `a* ∈ ∏ i, S i`, the
grid-cover polynomial `q = ∏ i, ∏ s ∈ (S i).erase (a* i), (X i - C s)` attains exact total
degree `∑ i, (#(S i) - 1)`, vanishes on `(∏ i, S i) \ {a*}`, and satisfies `eval a* q ≠ 0`. -/
theorem grid_cover_degree_tight {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} (S : Fin n → Finset R) (aStar : Fin n → R) (haStar : ∀ i, aStar i ∈ S i) :
    ∃ q : MvPolynomial (Fin n) R,
      q.totalDegree = ∑ i : Fin n, (#(S i) - 1) ∧
      eval aStar q ≠ 0 ∧
      ∀ a : Fin n → R, (∀ i, a i ∈ S i) → a ≠ aStar → eval a q = 0 := by
  let T : Fin n → Finset R := fun i => (S i).erase (aStar i)
  let q : MvPolynomial (Fin n) R := ∏ i : Fin n, gridPoly T i
  have hT_card : ∀ i : Fin n, #(T i) = #(S i) - 1 := fun i =>
    Finset.card_erase_of_mem (haStar i)
  let t : Fin n → ℕ := fun i => #(T i)
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  refine ⟨q, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [show (∑ i : Fin n, (#(S i) - 1)) = ∑ i : Fin n, t i from
        Finset.sum_congr rfl fun i _ => (hT_card i).symm]
      dsimp only [q]
      refine le_trans (totalDegree_prod_le Finset.univ (gridPoly T)) (Finset.sum_le_sum fun i _ => ?_)
      unfold gridPoly
      refine le_trans (totalDegree_prod_le (T i) (fun s => X i - C s)) ?_
      calc ∑ s ∈ T i, (X i - C s : MvPolynomial (Fin n) R).totalDegree
          ≤ ∑ _ ∈ T i, 1 := Finset.sum_le_sum fun s _ => by
            simpa [MvPolynomial.totalDegree_X] using
              MvPolynomial.totalDegree_sub_C_le (X i : MvPolynomial (Fin n) R) s
        _ = t i := by simp [t]
    · have hq_coeff_m : q.coeff m = 1 := by
        have hm_eq : ∑ i ∈ (Finset.univ : Finset (Fin n)), Finsupp.single i #(T i) = m := by
          ext j
          rw [finsupp_finset_sum_apply]
          simp [m, t, Finsupp.single_apply]
        simpa [q, hm_eq] using (prod_gridPoly_top_coeff T Finset.univ).1
      have hmem : m ∈ q.support := by rw [MvPolynomial.mem_support_iff, hq_coeff_m]; exact one_ne_zero
      have hle := MvPolynomial.le_totalDegree hmem
      have hmsum : m.sum (fun _ k => k) = ∑ i : Fin n, (#(S i) - 1) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_congr rfl fun i _ => hT_card i
      omega
  · unfold q gridPoly
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    have hne : s ≠ aStar i := (Finset.mem_erase.mp hs).1
    simp [eval_X, eval_C, sub_ne_zero, hne.symm]
  · intro a ha hne
    have hex : ∃ i : Fin n, a i ≠ aStar i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hmemT : a i₀ ∈ T i₀ := Finset.mem_erase.mpr ⟨hi₀, ha i₀⟩
    unfold q
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    unfold gridPoly
    rw [map_prod]
    exact Finset.prod_eq_zero hmemT (by simp [eval_X, eval_C])

end Solution
