module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Paper

-- <<ITEM:lem_1>>
/-- An ordered finite configuration of `k` points in the unit interval `[0,1]`:
`x₁ ≤ x₂ ≤ ⋯ ≤ x_k` and every coordinate lies in `[0,1]`. -/
def IsOrderedConfig (k : ℕ) (X : Fin k → ℝ) : Prop :=
  Monotone X ∧ ∀ i : Fin k, 0 ≤ X i ∧ X i ≤ 1

/-- The pairwise exponential energy `E_{k,q}(X) = ∑_{i<j} exp(-|x_j - x_i|^q)`. -/
noncomputable def configEnergy (k : ℕ) (q : ℝ) (X : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j < i),
    Real.exp (-|X i - X j| ^ q)

/-- The balanced endpoint energy `E_even,end = m(m-1) + m² e^{-1}` of the
configuration with `m` points at `0` and `m` points at `1`. -/
noncomputable def endpointEnergy (m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - 1) + (m : ℝ) ^ 2 * Real.exp (-1)

/-- The even symmetric interior branch
`E_even,int(a;q) = (m-1)(m-2) + (m-1)² e^{-1}
  + 2(m-1)(exp(-a^q) + exp(-(1-a)^q)) + exp(-(1-2a)^q)`
for `X_even,int(a) = (0^{m-1}, a, 1-a, 1^{m-1})`, `0 ≤ a ≤ 1/2`. -/
noncomputable def branchEnergy (m : ℕ) (q a : ℝ) : ℝ :=
  ((m : ℝ) - 1) * ((m : ℝ) - 2) + ((m : ℝ) - 1) ^ 2 * Real.exp (-1) +
    2 * ((m : ℝ) - 1) * (Real.exp (-(a ^ q)) + Real.exp (-((1 - a) ^ q))) +
    Real.exp (-((1 - 2 * a) ^ q))

/-- The auxiliary function `h(t) = t^{q-1} exp(-t^q)` appearing in the derivative
of the symmetric branch. -/
noncomputable def branchAux (q t : ℝ) : ℝ :=
  t ^ (q - 1) * Real.exp (-(t ^ q))

/-- The verified exponent `q = 29/25 > 1`. -/
noncomputable def witnessExponent : ℝ := 29 / 25

/-- The verified asymmetric six-point witness `X = (0,0,0,3/4,1,1)`. -/
noncomputable def witnessConfig : Fin 6 → ℝ := ![0, 0, 0, 3 / 4, 1, 1]

/-- The refuted claim: for the even values considered in the paper
(`k = 4,6,…,20`, i.e. `2 ≤ m ≤ 10`), whenever the symmetric branch is minimized
by the balanced endpoint configuration, that endpoint is a global energy
minimizer over all ordered configurations in `[0,1]^{2m}`. -/
def EvenBranchCapturesGlobalTransition : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 10 → ∀ q : ℝ, 1 < q →
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 → endpointEnergy m ≤ branchEnergy m q a) →
      ∀ X : Fin (2 * m) → ℝ, IsOrderedConfig (2 * m) X →
        endpointEnergy m ≤ configEnergy (2 * m) q X
-- <</ITEM:lem_1>>

-- <<ITEM:lem_2>>
private lemma witnessConfig_mk_zero (h : 0 < 6) : witnessConfig ⟨0, h⟩ = 0 := rfl

private lemma witnessConfig_mk_one (h : 1 < 6) : witnessConfig ⟨1, h⟩ = 0 := rfl

private lemma witnessConfig_mk_two (h : 2 < 6) : witnessConfig ⟨2, h⟩ = 0 := rfl

private lemma witnessConfig_mk_three (h : 3 < 6) : witnessConfig ⟨3, h⟩ = 3 / 4 := rfl

private lemma witnessConfig_mk_four (h : 4 < 6) : witnessConfig ⟨4, h⟩ = 1 := rfl

private lemma witnessConfig_mk_five (h : 5 < 6) : witnessConfig ⟨5, h⟩ = 1 := rfl

/-- The witness `(0,0,0,3/4,1,1)` is ordered and all its coordinates lie in
`[0,1]`. -/
theorem asymmetric_witness_admissible : IsOrderedConfig 6 witnessConfig := by
  refine ⟨?_, ?_⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i ≤ j := hij
    have h1 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    have h2 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | omega
      | (simp only [witnessConfig_mk_zero, witnessConfig_mk_one, witnessConfig_mk_two,
          witnessConfig_mk_three, witnessConfig_mk_four, witnessConfig_mk_five]; norm_num)
  · intro ⟨i, hi⟩
    have h1 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [witnessConfig_mk_zero, witnessConfig_mk_one, witnessConfig_mk_two,
        witnessConfig_mk_three, witnessConfig_mk_four, witnessConfig_mk_five]; norm_num)
-- <</ITEM:lem_2>>

-- <<ITEM:lem_3>>
theorem branch_at_zero_eq_endpoint (m : ℕ) (q : ℝ) (hq : 0 < q) :
    branchEnergy m q 0 = endpointEnergy m := by
  unfold branchEnergy endpointEnergy
  simp only [sub_zero, mul_zero, Real.zero_rpow hq.ne', Real.one_rpow,
    neg_zero, Real.exp_zero]
  ring
-- <</ITEM:lem_3>>

-- <<ITEM:lem_4>>
/-- For `m = 3` and `q = 29/25`, the derivative of the symmetric branch on
`0 < a < 1/2` is `4q(h(1-a) - h(a)) + 2q h(1-2a)`, where `h(t) = t^{q-1}e^{-t^q}`. -/
theorem branch_derivative_formula {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    HasDerivAt (branchEnergy 3 witnessExponent)
      (4 * witnessExponent * (branchAux witnessExponent (1 - a) - branchAux witnessExponent a) +
        2 * witnessExponent * branchAux witnessExponent (1 - 2 * a)) a := by
  have h1a : 0 < 1 - a := by linarith
  have h12a : 0 < 1 - 2 * a := by linarith
  have ha_pow :
      HasDerivAt (fun x : ℝ => x ^ witnessExponent)
        (witnessExponent * a ^ (witnessExponent - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inl ha0.ne')
  have h1_lin : HasDerivAt (fun x : ℝ => 1 - x) (-1) a := by
    exact ((hasDerivAt_const a (1 : ℝ)).fun_sub (hasDerivAt_id a)).congr_deriv (by ring)
  have h12_lin : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) a := by
    exact ((hasDerivAt_const a (1 : ℝ)).fun_sub
      ((hasDerivAt_id a).const_mul 2)).congr_deriv (by ring)
  have h1_pow :
      HasDerivAt (fun x : ℝ => (1 - x) ^ witnessExponent)
        (witnessExponent * (1 - a) ^ (witnessExponent - 1) * -1) a := by
    have hpow :
        HasDerivAt (fun x : ℝ => x ^ witnessExponent)
          (witnessExponent * (1 - a) ^ (witnessExponent - 1)) (1 - a) :=
      Real.hasDerivAt_rpow_const (Or.inl h1a.ne')
    simpa only [Function.comp_def] using hpow.comp a h1_lin
  have h12_pow :
      HasDerivAt (fun x : ℝ => (1 - 2 * x) ^ witnessExponent)
        (witnessExponent * (1 - 2 * a) ^ (witnessExponent - 1) * -2) a := by
    have hpow :
        HasDerivAt (fun x : ℝ => x ^ witnessExponent)
          (witnessExponent * (1 - 2 * a) ^ (witnessExponent - 1)) (1 - 2 * a) :=
      Real.hasDerivAt_rpow_const (Or.inl h12a.ne')
    simpa only [Function.comp_def] using hpow.comp a h12_lin
  have ha_exp := (ha_pow.fun_neg).exp
  have h1_exp := (h1_pow.fun_neg).exp
  have h12_exp := (h12_pow.fun_neg).exp
  have hconst :
      HasDerivAt
        (fun _ : ℝ =>
          (((3 : ℕ) : ℝ) - 1) * (((3 : ℕ) : ℝ) - 2) +
            (((3 : ℕ) : ℝ) - 1) ^ 2 * Real.exp (-1))
        0 a :=
    hasDerivAt_const a _
  have hmid :=
    (ha_exp.fun_add h1_exp).const_mul (2 * (((3 : ℕ) : ℝ) - 1))
  have hsum := (hconst.fun_add hmid).fun_add h12_exp
  have hbranch :
      HasDerivAt (branchEnergy 3 witnessExponent)
        (0 +
            2 * (((3 : ℕ) : ℝ) - 1) *
              (Real.exp (-a ^ witnessExponent) *
                  -(witnessExponent * a ^ (witnessExponent - 1)) +
                Real.exp (-(1 - a) ^ witnessExponent) *
                  -(witnessExponent * (1 - a) ^ (witnessExponent - 1) * -1)) +
          Real.exp (-(1 - 2 * a) ^ witnessExponent) *
            -(witnessExponent * (1 - 2 * a) ^ (witnessExponent - 1) * -2)) a := by
    unfold branchEnergy
    exact hsum
  exact hbranch.congr_deriv (by
    unfold branchAux
    norm_num
    ring)
-- <</ITEM:lem_4>>

-- <<ITEM:lem_5>>
private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := by
  intro t ht
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hderiv x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hderiv x (le_of_lt hx)).deriv]
      exact hnonneg x (le_of_lt hx)
  exact le_trans hf0 (hmono le_rfl ht ht)

private lemma exp_neg_ge_taylor7 {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 +
      t ^ 6 / 720 - t ^ 7 / 5040 ≤ Real.exp (-t) := by
  have hdExp : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := fun x => by
    have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert h using 1
    · funext y; rfl
    · ring
  have hdPow : ∀ (k : ℕ) (c x : ℝ),
      HasDerivAt (fun y : ℝ => y ^ (k + 1) / c) (((k + 1 : ℕ) : ℝ) * x ^ k / c) x :=
    fun k c x => by
      simpa using (hasDerivAt_pow (k + 1) x).div_const c
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - Real.exp (-x) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ => by
        have hd := (hasDerivAt_const x (1 : ℝ)).sub (hdExp x)
        convert hd using 1
        ring)
      (fun x _ => le_of_lt (Real.exp_pos (-x)))
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp (-x) - (1 - x) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ => by
        have hd := (hdExp x).sub ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x))
        convert hd using 1
        ring)
      h1
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - x + x ^ 2 / 2 - Real.exp (-x) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ => by
        have hd := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add (hdPow 1 2 x)).sub
          (hdExp x)
        convert hd using 1
        norm_num
        ring)
      h2
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ => by
        have hd := (hdExp x).sub
          ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add (hdPow 1 2 x)).sub
            (hdPow 2 6 x))
        convert hd using 1
        norm_num
        ring)
      h3
  have h5 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ => by
        have hd := (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add (hdPow 1 2 x)).sub
            (hdPow 2 6 x)).add (hdPow 3 24 x)).sub (hdExp x)
        convert hd using 1
        norm_num
        ring)
      h4
  have h6 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ => by
        have hd := (hdExp x).sub
          ((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add (hdPow 1 2 x)).sub
            (hdPow 2 6 x)).add (hdPow 3 24 x)).sub (hdPow 4 120 x))
        convert hd using 1
        norm_num
        ring)
      h5
  have h7 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
        x ^ 6 / 720 - Real.exp (-x) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ => by
        have hd := (((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add (hdPow 1 2 x)).sub
            (hdPow 2 6 x)).add (hdPow 3 24 x)).sub (hdPow 4 120 x)).add (hdPow 5 720 x)).sub
          (hdExp x)
        convert hd using 1
        norm_num
        ring)
      h6
  have h8 : ∀ x : ℝ, 0 ≤ x →
      0 ≤ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 +
        x ^ 6 / 720 - x ^ 7 / 5040) :=
    nonneg_of_deriv_nonneg (by norm_num)
      (fun x _ => by
        have hd := (hdExp x).sub
          ((((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).add (hdPow 1 2 x)).sub
            (hdPow 2 6 x)).add (hdPow 3 24 x)).sub (hdPow 4 120 x)).add (hdPow 5 720 x)).sub
            (hdPow 6 5040 x))
        convert hd using 1
        norm_num
        ring)
      h7
  linarith [h8 t ht]

private lemma exp_neg_one_upper_bound : Real.exp (-1) ≤ 36788 / 100000 := by
  have h1 : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (-1)]

private lemma exp_neg_one_lower_bound : (367 / 1000 : ℝ) ≤ Real.exp (-1) := by
  have h := exp_neg_ge_taylor7 (t := 1) (by norm_num)
  norm_num at h
  linarith

private lemma rpow_le_rat_of_nat_pow {x : ℝ} (hx : 0 ≤ x) {m y : ℕ}
    (hxm : x ≤ (m : ℝ) / 10000) (hpow : m ^ 29 ≤ y ^ 25 * 10000 ^ 4) :
    x ^ witnessExponent ≤ (y : ℝ) / 10000 := by
  have hmono : x ^ witnessExponent ≤ ((m : ℝ) / 10000) ^ witnessExponent :=
    Real.rpow_le_rpow hx hxm (by norm_num [witnessExponent])
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / 10000 := by positivity
  have hy0 : (0 : ℝ) ≤ (y : ℝ) / 10000 := by positivity
  have h25 : (((m : ℝ) / 10000) ^ witnessExponent) ^ 25 = ((m : ℝ) / 10000) ^ 29 := by
    rw [← Real.rpow_natCast _ 25, ← Real.rpow_mul hm0,
      show witnessExponent * ((25 : ℕ) : ℝ) = ((29 : ℕ) : ℝ) by norm_num [witnessExponent],
      Real.rpow_natCast]
  have hcast : ((m : ℝ) ^ 29) ≤ (y : ℝ) ^ 25 * (10000 : ℝ) ^ 4 := by
    exact_mod_cast hpow
  have hineq : ((m : ℝ) / 10000) ^ 29 ≤ ((y : ℝ) / 10000) ^ 25 := by
    rw [div_pow, div_pow]
    have hpos1 : (0 : ℝ) < (10000 : ℝ) ^ 29 := by positivity
    have hpos2 : (0 : ℝ) < (10000 : ℝ) ^ 25 := by positivity
    rw [div_le_div_iff₀ hpos1 hpos2]
    calc
      (m : ℝ) ^ 29 * (10000 : ℝ) ^ 25
          ≤ ((y : ℝ) ^ 25 * (10000 : ℝ) ^ 4) * (10000 : ℝ) ^ 25 :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = (y : ℝ) ^ 25 * (10000 : ℝ) ^ 29 := by ring
  have hle : ((m : ℝ) / 10000) ^ witnessExponent ≤ (y : ℝ) / 10000 := by
    by_contra hlt
    have hgt : ((y : ℝ) / 10000) ^ 25 < (((m : ℝ) / 10000) ^ witnessExponent) ^ 25 :=
      pow_lt_pow_left₀ (lt_of_not_ge hlt) hy0 (by norm_num)
    rw [h25] at hgt
    linarith
  exact le_trans hmono hle

private def certPos7 (y : ℕ) : ℕ :=
  5040 * 10000 ^ 7 + 2520 * 10000 ^ 5 * y ^ 2 + 210 * 10000 ^ 3 * y ^ 4 + 7 * 10000 * y ^ 6

private def certNeg7 (y : ℕ) : ℕ :=
  5040 * 10000 ^ 6 * y + 840 * 10000 ^ 4 * y ^ 3 + 42 * 10000 ^ 2 * y ^ 5 + y ^ 7

private def certBoxOk (b : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (l, u, y1, y2, y3) := b
  decide (l ≤ u ∧ 2 * l ≤ 10000 ∧
    u ^ 29 ≤ y1 ^ 25 * 10000 ^ 4 ∧
    (10000 - l) ^ 29 ≤ y2 ^ 25 * 10000 ^ 4 ∧
    (10000 - 2 * l) ^ 29 ≤ y3 ^ 25 * 10000 ^ 4 ∧
    58394 * 5040 * 10000 ^ 6 + 4 * certNeg7 y1 + 4 * certNeg7 y2 + certNeg7 y3 ≤
      4 * certPos7 y1 + 4 * certPos7 y2 + certPos7 y3)

private def certListOk : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → Bool
  | [], cur => decide (cur = 5000)
  | b :: bs, cur => decide (b.1 = cur) && certBoxOk b && certListOk bs b.2.1

private def certBoxes : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (100, 126, 63, 9885, 9769), (126, 157, 81, 9854, 9709), (157, 190, 101, 9819, 9637),
  (190, 225, 123, 9780, 9561), (225, 261, 146, 9740, 9480), (261, 299, 171, 9698, 9398),
  (299, 337, 196, 9654, 9310), (337, 375, 222, 9611, 9223), (375, 412, 248, 9567, 9136),
  (412, 450, 274, 9524, 9051), (450, 487, 301, 9480, 8964), (487, 522, 326, 9438, 8880),
  (522, 557, 351, 9398, 8800), (557, 591, 376, 9357, 8720), (591, 624, 401, 9318, 8643),
  (624, 655, 424, 9280, 8568), (655, 686, 447, 9245, 8497), (686, 716, 470, 9209, 8427),
  (716, 745, 492, 9175, 8359), (745, 772, 513, 9142, 8294), (772, 798, 533, 9111, 8233),
  (798, 824, 553, 9081, 8174), (824, 848, 572, 9051, 8115), (848, 871, 590, 9024, 8061),
  (871, 894, 608, 8997, 8009), (894, 917, 626, 8971, 7958), (917, 938, 643, 8945, 7906),
  (938, 958, 659, 8921, 7859), (958, 978, 675, 8898, 7814), (978, 998, 691, 8875, 7769),
  (998, 1017, 706, 8852, 7724), (1017, 1036, 721, 8831, 7682), (1036, 1054, 736, 8809, 7639),
  (1054, 1073, 751, 8788, 7599), (1073, 1090, 765, 8767, 7557), (1090, 1107, 779, 8747, 7519),
  (1107, 1124, 793, 8728, 7481), (1124, 1140, 806, 8709, 7443), (1140, 1156, 819, 8691, 7407),
  (1156, 1172, 832, 8672, 7372), (1172, 1188, 845, 8654, 7336), (1188, 1203, 858, 8636, 7301),
  (1203, 1218, 870, 8619, 7267), (1218, 1232, 882, 8602, 7234), (1232, 1247, 894, 8586, 7203),
  (1247, 1261, 906, 8569, 7170), (1261, 1276, 918, 8553, 7139), (1276, 1290, 930, 8536, 7106),
  (1290, 1304, 942, 8520, 7075), (1304, 1317, 953, 8504, 7044), (1317, 1331, 964, 8490, 7015),
  (1331, 1345, 976, 8474, 6984), (1345, 1359, 988, 8458, 6953), (1359, 1373, 1000, 8442, 6922),
  (1373, 1386, 1011, 8426, 6891), (1386, 1399, 1022, 8411, 6863), (1399, 1412, 1033, 8397, 6834),
  (1412, 1425, 1044, 8382, 6805), (1425, 1439, 1056, 8367, 6777), (1439, 1453, 1068, 8351, 6746),
  (1453, 1468, 1080, 8335, 6715), (1468, 1482, 1092, 8319, 6682), (1482, 1496, 1104, 8303, 6652),
  (1496, 1511, 1117, 8287, 6621), (1511, 1526, 1130, 8270, 6588), (1526, 1541, 1143, 8253, 6555),
  (1541, 1556, 1156, 8236, 6522), (1556, 1571, 1169, 8219, 6490), (1571, 1586, 1182, 8202, 6457),
  (1586, 1603, 1196, 8185, 6424), (1603, 1620, 1211, 8166, 6387), (1620, 1637, 1226, 8147, 6350),
  (1637, 1654, 1241, 8128, 6313), (1654, 1672, 1256, 8109, 6276), (1672, 1690, 1272, 8088, 6237),
  (1690, 1709, 1289, 8068, 6198), (1709, 1729, 1306, 8047, 6156), (1729, 1749, 1324, 8024, 6113),
  (1749, 1770, 1342, 8002, 6070), (1770, 1793, 1362, 7978, 6024), (1793, 1816, 1383, 7952, 5975),
  (1816, 1840, 1404, 7926, 5925), (1840, 1866, 1427, 7899, 5873), (1866, 1893, 1451, 7870, 5817),
  (1893, 1921, 1476, 7840, 5759), (1921, 1952, 1503, 7808, 5699), (1952, 1984, 1532, 7774, 5632),
  (1984, 2019, 1563, 7738, 5564), (2019, 2056, 1597, 7699, 5489), (2056, 2096, 1633, 7657, 5410),
  (2096, 2139, 1672, 7613, 5325), (2139, 2186, 1714, 7565, 5234), (2186, 2238, 1762, 7512, 5134),
  (2238, 2295, 1814, 7454, 5024), (2295, 2358, 1872, 7391, 4904), (2358, 2429, 1937, 7321, 4772),
  (2429, 2510, 2012, 7242, 4623), (2510, 2603, 2099, 7152, 4455), (2603, 2710, 2200, 7049, 4262),
  (2710, 2836, 2319, 6931, 4043), (2836, 2988, 2463, 6792, 3786), (2988, 3174, 2642, 6625, 3479),
  (3174, 3408, 2869, 6422, 3109), (3408, 3713, 3169, 6167, 2652), (3713, 4127, 3583, 5838, 2072),
  (4127, 4724, 4190, 5394, 1321), (4724, 5000, 4476, 4763, 348)
]

private lemma cert_boxes_ok : certListOk certBoxes 100 = true := by
  decide

private lemma taylor7_rat_identity (y : ℕ) :
    ((certPos7 y : ℝ) - (certNeg7 y : ℝ)) / (5040 * (10000 : ℝ) ^ 7) =
      1 - ((y : ℝ) / 10000) + ((y : ℝ) / 10000) ^ 2 / 2 -
      ((y : ℝ) / 10000) ^ 3 / 6 + ((y : ℝ) / 10000) ^ 4 / 24 -
      ((y : ℝ) / 10000) ^ 5 / 120 + ((y : ℝ) / 10000) ^ 6 / 720 -
      ((y : ℝ) / 10000) ^ 7 / 5040 := by
  unfold certPos7 certNeg7
  push_cast
  ring

private lemma exp_neg_ge_cert_rat {t : ℝ} {y : ℕ} (hty : t ≤ (y : ℝ) / 10000) :
    ((certPos7 y : ℝ) - (certNeg7 y : ℝ)) / (5040 * (10000 : ℝ) ^ 7) ≤ Real.exp (-t) := by
  have hy0 : (0 : ℝ) ≤ (y : ℝ) / 10000 := by positivity
  have h1 := exp_neg_ge_taylor7 hy0
  rw [← taylor7_rat_identity y] at h1
  have h2 : Real.exp (-((y : ℝ) / 10000)) ≤ Real.exp (-t) :=
    Real.exp_le_exp.mpr (neg_le_neg hty)
  exact le_trans h1 h2

private lemma cert_box_sound (b : ℕ × ℕ × ℕ × ℕ × ℕ) (hb : certBoxOk b = true)
    {a : ℝ} (hl : (b.1 : ℝ) / 10000 ≤ a) (hu : a ≤ (b.2.1 : ℝ) / 10000)
    (ha12 : a ≤ 1 / 2) :
    endpointEnergy 3 ≤ branchEnergy 3 witnessExponent a := by
  rcases b with ⟨l, u, y1, y2, y3⟩
  simp only [certBoxOk, decide_eq_true_eq] at hb
  rcases hb with ⟨_, h2l, hy1, hy2, hy3, hsum⟩
  have ha0 : 0 ≤ a := le_trans (by positivity) hl
  have h1a0 : 0 ≤ 1 - a := by linarith
  have h12a0 : 0 ≤ 1 - 2 * a := by linarith
  have h1a_le : 1 - a ≤ ((10000 - l : ℕ) : ℝ) / 10000 := by
    have hle : l ≤ 10000 := by omega
    rw [Nat.cast_sub hle]
    push_cast
    linarith
  have h12a_le : 1 - 2 * a ≤ ((10000 - 2 * l : ℕ) : ℝ) / 10000 := by
    rw [Nat.cast_sub h2l]
    push_cast
    linarith
  have he1 : ((certPos7 y1 : ℝ) - (certNeg7 y1 : ℝ)) / (5040 * (10000 : ℝ) ^ 7) ≤
      Real.exp (-(a ^ witnessExponent)) :=
    exp_neg_ge_cert_rat (rpow_le_rat_of_nat_pow ha0 hu hy1)
  have he2 : ((certPos7 y2 : ℝ) - (certNeg7 y2 : ℝ)) / (5040 * (10000 : ℝ) ^ 7) ≤
      Real.exp (-((1 - a) ^ witnessExponent)) :=
    exp_neg_ge_cert_rat (rpow_le_rat_of_nat_pow h1a0 h1a_le hy2)
  have he3 : ((certPos7 y3 : ℝ) - (certNeg7 y3 : ℝ)) / (5040 * (10000 : ℝ) ^ 7) ≤
      Real.exp (-((1 - 2 * a) ^ witnessExponent)) :=
    exp_neg_ge_cert_rat (rpow_le_rat_of_nat_pow h12a0 h12a_le hy3)
  have hsumR :
      (58394 : ℝ) * 5040 * 10000 ^ 6 +
        4 * (certNeg7 y1 : ℝ) + 4 * (certNeg7 y2 : ℝ) + (certNeg7 y3 : ℝ) ≤
      4 * (certPos7 y1 : ℝ) + 4 * (certPos7 y2 : ℝ) + (certPos7 y3 : ℝ) := by
    exact_mod_cast hsum
  have hD : (0 : ℝ) < 5040 * (10000 : ℝ) ^ 7 := by positivity
  have hcomb :
      (58394 : ℝ) / 10000 ≤
        4 * (((certPos7 y1 : ℝ) - (certNeg7 y1 : ℝ)) / (5040 * (10000 : ℝ) ^ 7)) +
        4 * (((certPos7 y2 : ℝ) - (certNeg7 y2 : ℝ)) / (5040 * (10000 : ℝ) ^ 7)) +
        (((certPos7 y3 : ℝ) - (certNeg7 y3 : ℝ)) / (5040 * (10000 : ℝ) ^ 7)) := by
    rw [show (58394 : ℝ) / 10000 =
        ((58394 : ℝ) * 5040 * 10000 ^ 6) / (5040 * (10000 : ℝ) ^ 7) by ring]
    have hnum :
        (58394 : ℝ) * 5040 * 10000 ^ 6 ≤
          4 * ((certPos7 y1 : ℝ) - (certNeg7 y1 : ℝ)) +
          4 * ((certPos7 y2 : ℝ) - (certNeg7 y2 : ℝ)) +
          ((certPos7 y3 : ℝ) - (certNeg7 y3 : ℝ)) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hD)
    linarith
  have hEend : endpointEnergy 3 = 6 + 9 * Real.exp (-1) := by
    unfold endpointEnergy
    norm_num
  have hEbr :
      branchEnergy 3 witnessExponent a =
        2 + 4 * Real.exp (-1) +
          (4 * Real.exp (-(a ^ witnessExponent)) +
            4 * Real.exp (-((1 - a) ^ witnessExponent)) +
            Real.exp (-((1 - 2 * a) ^ witnessExponent))) := by
    unfold branchEnergy
    norm_num
    ring
  rw [hEend, hEbr]
  linarith [exp_neg_one_upper_bound]

private lemma cert_list_sound :
    ∀ (bs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cur : ℕ),
      certListOk bs cur = true →
      ∀ a : ℝ, (cur : ℝ) / 10000 ≤ a → a ≤ 1 / 2 →
        endpointEnergy 3 ≤ branchEnergy 3 witnessExponent a
  | [], cur, hok, a, hl, hu => by
      simp only [certListOk, decide_eq_true_eq] at hok
      subst hok
      have ha : a = 1 / 2 := by norm_num at hl; linarith
      subst ha
      unfold endpointEnergy branchEnergy
      norm_num [witnessExponent]
      have h1 : (1 / 2 : ℝ) ^ (29 / 25 : ℝ) ≤ (1 / 2 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 29 / 25)
        simpa using h
      have he : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-((1 / 2 : ℝ) ^ (29 / 25 : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg h1)
      have hehalf : (606 / 1000 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have ht := exp_neg_ge_taylor7 (t := 1 / 2) (by norm_num)
        norm_num at ht
        linarith
      have hge : (606 / 1000 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ (29 / 25 : ℝ))) := le_trans hehalf he
      linarith [hge, exp_neg_one_upper_bound]
  | b :: bs, cur, hok, a, hl, hu => by
      simp only [certListOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hcur, hbox⟩, hrest⟩
      rcases le_total a ((b.2.1 : ℝ) / 10000) with hle | hge
      · rw [← hcur] at hl
        exact cert_box_sound b hbox hl hle hu
      · exact cert_list_sound bs b.2.1 hrest a hge hu

private lemma near_origin_aux_upper {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 100) :
    branchAux witnessExponent a ≤ 1 / 2 := by
  have ha0' : 0 ≤ a := le_of_lt ha0
  have hexp : Real.exp (-(a ^ witnessExponent)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [Real.rpow_nonneg ha0' witnessExponent]
  have hpow : a ^ (witnessExponent - 1) ≤ 1 / 2 := by
    have hmono : a ^ (witnessExponent - 1) ≤ ((1 / 100 : ℝ) ^ (witnessExponent - 1)) :=
      Real.rpow_le_rpow ha0' ha1 (by norm_num [witnessExponent])
    have h25 : (((1 / 100 : ℝ) ^ (witnessExponent - 1)) ^ 25) = (1 / 100 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast _ 25, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 100),
        show (witnessExponent - 1) * ((25 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num [witnessExponent],
        Real.rpow_natCast]
    have hle : ((1 / 100 : ℝ) ^ (witnessExponent - 1)) ≤ 1 / 2 := by
      by_contra hlt
      have hgt : (1 / 2 : ℝ) ^ 25 < (((1 / 100 : ℝ) ^ (witnessExponent - 1)) ^ 25) :=
        pow_lt_pow_left₀ (lt_of_not_ge hlt) (by norm_num) (by norm_num)
      rw [h25] at hgt
      norm_num at hgt
    exact le_trans hmono hle
  unfold branchAux
  have hnonneg : 0 ≤ a ^ (witnessExponent - 1) := Real.rpow_nonneg ha0' _
  nlinarith

private lemma near_one_aux_lower {t : ℝ} (ht0 : 98 / 100 ≤ t) (ht1 : t ≤ 1) :
    7 / 20 ≤ branchAux witnessExponent t := by
  have htpos : 0 < t := by linarith
  have hpow : t ≤ t ^ (witnessExponent - 1) := by
    have h := Real.rpow_le_rpow_of_exponent_ge htpos ht1
      (by norm_num [witnessExponent] : witnessExponent - 1 ≤ 1)
    simpa using h
  have hpow1 : t ^ witnessExponent ≤ 1 := by
    have h := Real.rpow_le_rpow (le_of_lt htpos) ht1
      (by norm_num [witnessExponent] : (0 : ℝ) ≤ witnessExponent)
    simpa using h
  have hexp : (367 / 1000 : ℝ) ≤ Real.exp (-(t ^ witnessExponent)) :=
    le_trans exp_neg_one_lower_bound (Real.exp_le_exp.mpr (neg_le_neg hpow1))
  unfold branchAux
  nlinarith

/-- The finite rational interval certificate for the symmetric branch at
`m = 3`, `q = 29/25`, as executed in the source: the branch derivative is
strictly positive on the near-endpoint box `(0, 1/100]`, while on the remaining
boxes `[1/100, 1/2]` the branch energy itself is certified to be at least the
balanced endpoint energy.  (Global derivative positivity on all of `(0,1/2)`
is false: the derivative is negative near `a = 3/25`.) -/
theorem branch_interval_certificate :
    (∀ a : ℝ, 0 < a → a ≤ 1 / 100 →
      0 < 4 * witnessExponent *
            (branchAux witnessExponent (1 - a) - branchAux witnessExponent a) +
          2 * witnessExponent * branchAux witnessExponent (1 - 2 * a)) ∧
    (∀ a : ℝ, 1 / 100 ≤ a → a ≤ 1 / 2 →
      endpointEnergy 3 ≤ branchEnergy 3 witnessExponent a) := by
  constructor
  · intro a ha0 ha1
    have h1 := near_one_aux_lower (t := 1 - a) (by linarith) (by linarith)
    have h2 := near_one_aux_lower (t := 1 - 2 * a) (by linarith) (by linarith)
    have h3 := near_origin_aux_upper ha0 ha1
    unfold witnessExponent at h1 h2 h3 ⊢
    linarith
  · intro a ha0 ha1
    exact cert_list_sound certBoxes 100 cert_boxes_ok a (by norm_num; linarith) ha1
-- <</ITEM:lem_5>>

-- <<ITEM:lem_6>>
private lemma witnessExponent_pos : 0 < witnessExponent := by
  norm_num [witnessExponent]

private lemma continuous_branchEnergy : Continuous (branchEnergy 3 witnessExponent) := by
  have hpow : Continuous (fun x : ℝ => x ^ witnessExponent) :=
    Real.continuous_rpow_const witnessExponent_pos.le
  have h1 : Continuous (fun x : ℝ => 1 - x) :=
    continuous_const.sub continuous_id
  have h2 : Continuous (fun x : ℝ => 1 - 2 * x) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have he0 : Continuous (fun x : ℝ => Real.exp (-(x ^ witnessExponent))) :=
    Real.continuous_exp.comp (continuous_neg.comp hpow)
  have he1 :
      Continuous (fun x : ℝ => Real.exp (-((1 - x) ^ witnessExponent))) :=
    Real.continuous_exp.comp (continuous_neg.comp (hpow.comp h1))
  have he2 :
      Continuous (fun x : ℝ => Real.exp (-((1 - 2 * x) ^ witnessExponent))) :=
    Real.continuous_exp.comp (continuous_neg.comp (hpow.comp h2))
  unfold branchEnergy
  exact (continuous_const.add ((he0.add he1).const_mul _)).add he2

/-- At `q = 29/25` and `m = 3`, every `a ∈ [0,1/2]` has symmetric-branch energy
at least the balanced endpoint energy. -/
theorem symmetric_branch_minimized_at_zero :
    ∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 → endpointEnergy 3 ≤ branchEnergy 3 witnessExponent a := by
  intro a ha0 ha1
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · rw [branch_at_zero_eq_endpoint 3 witnessExponent witnessExponent_pos]
  · by_cases hsmall : a ≤ 1 / 100
    · have hmono :
          StrictMonoOn (branchEnergy 3 witnessExponent) (Set.Icc 0 (1 / 100)) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos
          (f' := fun x : ℝ =>
            4 * witnessExponent *
                (branchAux witnessExponent (1 - x) - branchAux witnessExponent x) +
              2 * witnessExponent * branchAux witnessExponent (1 - 2 * x))
          (convex_Icc 0 (1 / 100))
          continuous_branchEnergy.continuousOn ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact
            (branch_derivative_formula hx.1 (by linarith [hx.2])).hasDerivWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact branch_interval_certificate.1 x hx.1 (le_of_lt hx.2)
      have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 100) :=
        ⟨le_rfl, by norm_num⟩
      have ha_mem : a ∈ Set.Icc (0 : ℝ) (1 / 100) := ⟨ha0, hsmall⟩
      have hlt := hmono hzero ha_mem ha_pos
      rw [branch_at_zero_eq_endpoint 3 witnessExponent witnessExponent_pos] at hlt
      exact hlt.le
    · exact branch_interval_certificate.2 a (le_of_not_ge hsmall) ha1
-- <</ITEM:lem_6>>

-- <<ITEM:nonvacuity_witness>>
/-- Non-vacuity: the range, exponent, symmetric-branch minimality and
admissibility hypotheses occurring in the refuted claim are jointly satisfiable
on a non-degenerate instance (`m = 3`, `q = 29/25`,
`X = (0,0,0,3/4,1,1)`). -/
theorem nonvacuity_witness :
    ∃ (m : ℕ) (q : ℝ) (X : Fin (2 * m) → ℝ),
      2 ≤ m ∧ m ≤ 10 ∧ 1 < q ∧
      (∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 → endpointEnergy m ≤ branchEnergy m q a) ∧
      IsOrderedConfig (2 * m) X := by
  refine ⟨3, witnessExponent, witnessConfig, by norm_num, by norm_num,
    by norm_num [witnessExponent], symmetric_branch_minimized_at_zero,
    asymmetric_witness_admissible⟩
-- <</ITEM:nonvacuity_witness>>

-- <<ITEM:lem_7>>
private lemma witnessConfig_apply_zero : witnessConfig 0 = 0 := rfl

private lemma witnessConfig_apply_one : witnessConfig 1 = 0 := rfl

private lemma witnessConfig_apply_two : witnessConfig 2 = 0 := rfl

private lemma witnessConfig_apply_three : witnessConfig 3 = 3 / 4 := rfl

private lemma witnessConfig_apply_four : witnessConfig 4 = 1 := rfl

private lemma witnessConfig_apply_five : witnessConfig 5 = 1 := rfl

/-- The energy of `(0,0,0,3/4,1,1)` at `q = 29/25` equals
`4 + 6/e + 3 exp(-(3/4)^{29/25}) + 2 exp(-(1/4)^{29/25})`. -/
theorem witness_energy_formula :
    configEnergy 6 witnessExponent witnessConfig =
      4 + 6 * Real.exp (-1) +
        3 * Real.exp (-(((3 : ℝ) / 4) ^ witnessExponent)) +
        2 * Real.exp (-(((1 : ℝ) / 4) ^ witnessExponent)) := by
  have hq : witnessExponent ≠ 0 := by norm_num [witnessExponent]
  unfold configEnergy
  simp only [Finset.sum_filter, Fin.sum_univ_six, Fin.lt_def]
  simp only [witnessConfig_apply_zero, witnessConfig_apply_one, witnessConfig_apply_two,
    witnessConfig_apply_three, witnessConfig_apply_four, witnessConfig_apply_five]
  norm_num
  repeat rw [Real.zero_rpow hq]
  simp only [neg_zero, Real.exp_zero]
  ring
-- <</ITEM:lem_7>>

-- <<ITEM:lem_8>>
private lemma rpow_bounds_of_pow_bounds {x a b : ℝ}
    (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hlo : a ^ 25 ≤ x ^ 29) (hhi : x ^ 29 ≤ b ^ 25) :
    a ≤ x ^ witnessExponent ∧ x ^ witnessExponent ≤ b := by
  have hpow : (x ^ witnessExponent) ^ 25 = x ^ 29 := by
    calc
      (x ^ witnessExponent) ^ 25 =
          (x ^ witnessExponent) ^ ((25 : ℕ) : ℝ) :=
        (Real.rpow_natCast (x ^ witnessExponent) 25).symm
      _ = x ^ (witnessExponent * (25 : ℝ)) :=
        (Real.rpow_mul hx witnessExponent (25 : ℝ)).symm
      _ = x ^ ((29 : ℕ) : ℝ) := by
        rw [show witnessExponent * (25 : ℝ) = ((29 : ℕ) : ℝ) by
          norm_num [witnessExponent]]
      _ = x ^ 29 := Real.rpow_natCast x 29
  refine ⟨?_, ?_⟩
  · by_contra h
    have hlt : (x ^ witnessExponent) ^ 25 < a ^ 25 :=
      pow_lt_pow_left₀ (lt_of_not_ge h)
        (Real.rpow_nonneg hx witnessExponent) (by norm_num)
    rw [hpow] at hlt
    exact not_lt_of_ge hlo hlt
  · by_contra h
    have hlt : b ^ 25 < (x ^ witnessExponent) ^ 25 :=
      pow_lt_pow_left₀ (lt_of_not_ge h) hb (by norm_num)
    rw [hpow] at hlt
    exact not_lt_of_ge hhi hlt

private lemma exp_neg_lower_of_taylor {x c : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hc : c ≤
      ((∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
        x ^ 10 * (10 + 1) / ((Nat.factorial 10 : ℝ) * 10))⁻¹) :
    c ≤ Real.exp (-x) := by
  have hU :
      Real.exp x ≤ (∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
        x ^ 10 * (10 + 1) / ((Nat.factorial 10 : ℝ) * 10) :=
    Real.exp_bound' hx0 hx1 (by norm_num)
  have hinv :
      ((∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
        x ^ 10 * (10 + 1) / ((Nat.factorial 10 : ℝ) * 10))⁻¹ ≤
          Real.exp (-x) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos x) hU
  exact hc.trans hinv

private lemma exp_neg_upper_of_taylor {x c : ℝ}
    (hx0 : 0 ≤ x)
    (hc : (∑ m ∈ Finset.range 10, x ^ m / m.factorial)⁻¹ ≤ c) :
    Real.exp (-x) ≤ c := by
  have hL :
      (∑ m ∈ Finset.range 10, x ^ m / m.factorial) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 10
  have hS :
      0 < ∑ m ∈ Finset.range 10, x ^ m / m.factorial := by
    have hsingle :=
      Finset.single_le_sum
        (f := fun m : ℕ => x ^ m / (m.factorial : ℝ))
        (fun m _ => div_nonneg (pow_nonneg hx0 m) (Nat.cast_nonneg _))
        (by simp : (0 : ℕ) ∈ Finset.range 10)
    have hone :
        (1 : ℝ) ≤ ∑ m ∈ Finset.range 10, x ^ m / m.factorial := by
      simpa using hsingle
    linarith
  have hinv :
      Real.exp (-x) ≤ (∑ m ∈ Finset.range 10, x ^ m / m.factorial)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hS hL
  exact hinv.trans hc

/-- Rational enclosures for the two rational powers and the two exponentials
occurring in the witness energy formula. -/
theorem witness_power_exp_bounds :
    (7162 : ℝ) / 10000 ≤ ((3 : ℝ) / 4) ^ witnessExponent ∧
      ((3 : ℝ) / 4) ^ witnessExponent ≤ (7163 : ℝ) / 10000 ∧
    (2002 : ℝ) / 10000 ≤ ((1 : ℝ) / 4) ^ witnessExponent ∧
      ((1 : ℝ) / 4) ^ witnessExponent ≤ (2003 : ℝ) / 10000 ∧
    (4885 : ℝ) / 10000 ≤ Real.exp (-(((3 : ℝ) / 4) ^ witnessExponent)) ∧
      Real.exp (-(((3 : ℝ) / 4) ^ witnessExponent)) ≤ (4886 : ℝ) / 10000 ∧
    (8185 : ℝ) / 10000 ≤ Real.exp (-(((1 : ℝ) / 4) ^ witnessExponent)) ∧
      Real.exp (-(((1 : ℝ) / 4) ^ witnessExponent)) ≤ (8186 : ℝ) / 10000 := by
  have hp3 :
      (71623 : ℝ) / 100000 ≤ ((3 : ℝ) / 4) ^ witnessExponent ∧
        ((3 : ℝ) / 4) ^ witnessExponent ≤ (7163 : ℝ) / 10000 := by
    exact rpow_bounds_of_pow_bounds
      (x := (3 : ℝ) / 4) (a := (71623 : ℝ) / 100000)
      (b := (7163 : ℝ) / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp1 :
      (2002 : ℝ) / 10000 ≤ ((1 : ℝ) / 4) ^ witnessExponent ∧
        ((1 : ℝ) / 4) ^ witnessExponent ≤ (2003 : ℝ) / 10000 := by
    exact rpow_bounds_of_pow_bounds
      (x := (1 : ℝ) / 4) (a := (2002 : ℝ) / 10000)
      (b := (2003 : ℝ) / 10000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp1tight :
      ((1 : ℝ) / 4) ^ witnessExponent ≤ (20027 : ℝ) / 100000 := by
    have hbounds := rpow_bounds_of_pow_bounds
      (x := (1 : ℝ) / 4) (a := (2002 : ℝ) / 10000)
      (b := (20027 : ℝ) / 100000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hbounds.2
  have he3lower :
      (4885 : ℝ) / 10000 ≤ Real.exp (-((7163 : ℝ) / 10000)) := by
    exact exp_neg_lower_of_taylor
      (x := (7163 : ℝ) / 10000) (c := (4885 : ℝ) / 10000)
      (by norm_num) (by norm_num)
      (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num)
  have he3upper :
      Real.exp (-((71623 : ℝ) / 100000)) ≤ (4886 : ℝ) / 10000 := by
    exact exp_neg_upper_of_taylor
      (x := (71623 : ℝ) / 100000) (c := (4886 : ℝ) / 10000)
      (by norm_num)
      (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num)
  have he1lower :
      (8185 : ℝ) / 10000 ≤ Real.exp (-((20027 : ℝ) / 100000)) := by
    exact exp_neg_lower_of_taylor
      (x := (20027 : ℝ) / 100000) (c := (8185 : ℝ) / 10000)
      (by norm_num) (by norm_num)
      (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num)
  have he1upper :
      Real.exp (-((2002 : ℝ) / 10000)) ≤ (8186 : ℝ) / 10000 := by
    exact exp_neg_upper_of_taylor
      (x := (2002 : ℝ) / 10000) (c := (8186 : ℝ) / 10000)
      (by norm_num)
      (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num)
  have h3lower :
      (7162 : ℝ) / 10000 ≤ ((3 : ℝ) / 4) ^ witnessExponent :=
    le_trans (by norm_num) hp3.1
  have h3exp_lower :
      (4885 : ℝ) / 10000 ≤
        Real.exp (-(((3 : ℝ) / 4) ^ witnessExponent)) := by
    have hmono :
        Real.exp (-((7163 : ℝ) / 10000)) ≤
          Real.exp (-(((3 : ℝ) / 4) ^ witnessExponent)) :=
      Real.exp_le_exp_of_le (by linarith [hp3.2])
    exact he3lower.trans hmono
  have h3exp_upper :
      Real.exp (-(((3 : ℝ) / 4) ^ witnessExponent)) ≤ (4886 : ℝ) / 10000 := by
    have hmono :
        Real.exp (-(((3 : ℝ) / 4) ^ witnessExponent)) ≤
          Real.exp (-((71623 : ℝ) / 100000)) :=
      Real.exp_le_exp_of_le (by linarith [hp3.1])
    exact hmono.trans he3upper
  have h1exp_lower :
      (8185 : ℝ) / 10000 ≤
        Real.exp (-(((1 : ℝ) / 4) ^ witnessExponent)) := by
    have hmono :
        Real.exp (-((20027 : ℝ) / 100000)) ≤
          Real.exp (-(((1 : ℝ) / 4) ^ witnessExponent)) :=
      Real.exp_le_exp_of_le (by linarith [hp1tight])
    exact he1lower.trans hmono
  have h1exp_upper :
      Real.exp (-(((1 : ℝ) / 4) ^ witnessExponent)) ≤ (8186 : ℝ) / 10000 := by
    have hmono :
        Real.exp (-(((1 : ℝ) / 4) ^ witnessExponent)) ≤
          Real.exp (-((2002 : ℝ) / 10000)) :=
      Real.exp_le_exp_of_le (by linarith [hp1.1])
    exact hmono.trans he1upper
  exact ⟨h3lower, hp3.2, hp1.1, hp1.2, h3exp_lower, h3exp_upper,
    h1exp_lower, h1exp_upper⟩
-- <</ITEM:lem_8>>

-- <<ITEM:lem_9>>
/-- The explicit six-point witness has energy strictly below the balanced
endpoint energy `6 + 9/e` at `q = 29/25`. -/
theorem witness_beats_balanced_endpoint :
    configEnergy 6 witnessExponent witnessConfig < endpointEnergy 3 := by
  have hend : endpointEnergy 3 = 6 + 9 * Real.exp (-1) := by
    unfold endpointEnergy
    norm_num
  rw [witness_energy_formula, hend]
  rcases witness_power_exp_bounds with ⟨_, _, _, _, _, h3, _, h1⟩
  have he : (3678 : ℝ) / 10000 ≤ Real.exp (-1) := by
    exact exp_neg_lower_of_taylor
      (x := 1) (c := (3678 : ℝ) / 10000)
      (by norm_num) (by norm_num)
      (by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num)
  linarith
-- <</ITEM:lem_9>>

-- <<ITEM:lem_10>>
theorem even_symmetric_branch_not_global :
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 → endpointEnergy 3 ≤ branchEnergy 3 witnessExponent a) ∧
    (∃ X : Fin 6 → ℝ, IsOrderedConfig 6 X ∧
      configEnergy 6 witnessExponent X < endpointEnergy 3) := by
  refine ⟨symmetric_branch_minimized_at_zero, ?_⟩
  exact ⟨witnessConfig, asymmetric_witness_admissible, witness_beats_balanced_endpoint⟩
-- <</ITEM:lem_10>>

-- <<ITEM:lem_11>>
/-- The implication from symmetric-branch endpoint minimality to global
endpoint minimality is false for an even `k` in the paper's range. -/
theorem not_even_branch_captures_global_transition :
    ¬ EvenBranchCapturesGlobalTransition := by
  intro h
  rcases even_symmetric_branch_not_global with ⟨hbranch, X, hX, hlt⟩
  have hglobal :=
    h 3 (by norm_num) (by norm_num) witnessExponent
      (by norm_num [witnessExponent]) hbranch X hX
  exact not_lt_of_ge hglobal hlt
-- <</ITEM:lem_11>>

end Paper
