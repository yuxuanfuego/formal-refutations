module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace Paper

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

theorem branch_at_zero_eq_endpoint (m : ℕ) (q : ℝ) (hq : 0 < q) :
    branchEnergy m q 0 = endpointEnergy m := by
  unfold branchEnergy endpointEnergy
  simp only [sub_zero, mul_zero, Real.zero_rpow hq.ne', Real.one_rpow,
    neg_zero, Real.exp_zero]
  ring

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

private noncomputable def lem5BoxLo (i : ℕ) : ℝ := (2048 + 49 * (i : ℝ)) / 204800

private noncomputable def lem5BoxUp (i : ℕ) : ℝ := (2097 + 49 * (i : ℝ)) / 204800

private lemma lem_5_aux_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 100) :
    branchAux witnessExponent a ≤ (1 / 100 : ℝ) ^ (4 / 25 : ℝ) ∧
    (99 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) ≤
      branchAux witnessExponent (1 - a) ∧
    (98 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) ≤
      branchAux witnessExponent (1 - 2 * a) := by
  have hq : 0 < witnessExponent := by norm_num [witnessExponent]
  have hq1 : witnessExponent - 1 = 4 / 25 := by norm_num [witnessExponent]
  have hr : 0 ≤ (4 / 25 : ℝ) := by norm_num
  have h1a : 0 < 1 - a := by linarith
  have h2a : 0 < 1 - 2 * a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold branchAux
    rw [hq1]
    have hpow : a ^ (4 / 25 : ℝ) ≤ (1 / 100 : ℝ) ^ (4 / 25 : ℝ) :=
      Real.rpow_le_rpow ha0.le ha1 hr
    have hexp : Real.exp (-(a ^ witnessExponent)) ≤ 1 := by
      have hnn : 0 ≤ a ^ witnessExponent := Real.rpow_nonneg ha0.le _
      have hle : Real.exp (-(a ^ witnessExponent)) ≤ Real.exp 0 :=
        Real.exp_le_exp_of_le (by linarith)
      rwa [Real.exp_zero] at hle
    calc a ^ (4 / 25 : ℝ) * Real.exp (-(a ^ witnessExponent))
        ≤ (1 / 100 : ℝ) ^ (4 / 25 : ℝ) * 1 :=
          mul_le_mul hpow hexp (Real.exp_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      _ = (1 / 100 : ℝ) ^ (4 / 25 : ℝ) := mul_one _
  · unfold branchAux
    rw [hq1]
    have hpow : (99 / 100 : ℝ) ^ (4 / 25 : ℝ) ≤ (1 - a) ^ (4 / 25 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) hr
    have hexp : Real.exp (-1) ≤ Real.exp (-((1 - a) ^ witnessExponent)) := by
      apply Real.exp_le_exp_of_le
      have hle : (1 - a) ^ witnessExponent ≤ (1 : ℝ) ^ witnessExponent :=
        Real.rpow_le_rpow h1a.le (by linarith) hq.le
      rw [Real.one_rpow] at hle
      linarith
    exact mul_le_mul hpow hexp (Real.exp_nonneg _) (Real.rpow_nonneg h1a.le _)
  · unfold branchAux
    rw [hq1]
    have hpow : (98 / 100 : ℝ) ^ (4 / 25 : ℝ) ≤ (1 - 2 * a) ^ (4 / 25 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) hr
    have hexp : Real.exp (-1) ≤ Real.exp (-((1 - 2 * a) ^ witnessExponent)) := by
      apply Real.exp_le_exp_of_le
      have hle : (1 - 2 * a) ^ witnessExponent ≤ (1 : ℝ) ^ witnessExponent :=
        Real.rpow_le_rpow h2a.le (by linarith) hq.le
      rw [Real.one_rpow] at hle
      linarith
    exact mul_le_mul hpow hexp (Real.exp_nonneg _) (Real.rpow_nonneg h2a.le _)

private lemma lem_5_near_endpoint_constant :
    0 < 4 * witnessExponent *
          ((99 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) -
            (1 / 100 : ℝ) ^ (4 / 25 : ℝ)) +
        2 * witnessExponent * ((98 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1)) := by
  have hq : 0 < witnessExponent := by norm_num [witnessExponent]
  have h4q : 0 ≤ 4 * witnessExponent := by linarith
  have h2q : 0 ≤ 2 * witnessExponent := by linarith
  have hA : (99 / 100 : ℝ) ≤ (99 / 100 : ℝ) ^ (4 / 25 : ℝ) := by
    have hp : ((99 / 100 : ℝ) ^ 25) ≤ ((99 / 100 : ℝ) ^ 4) := by norm_num
    have h :
        (((99 / 100 : ℝ) ^ 25) ^ (1 / 25 : ℝ)) ≤
          (((99 / 100 : ℝ) ^ 4) ^ (1 / 25 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hp (by norm_num)
    have hl : (((99 / 100 : ℝ) ^ 25) ^ (1 / 25 : ℝ)) = 99 / 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h25 : ((25 : ℕ) : ℝ) * (1 / 25 : ℝ) = 1 := by norm_num
      rw [h25, Real.rpow_one]
    have hr : (((99 / 100 : ℝ) ^ 4) ^ (1 / 25 : ℝ)) =
        (99 / 100 : ℝ) ^ (4 / 25 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h4 : ((4 : ℕ) : ℝ) * (1 / 25 : ℝ) = 4 / 25 := by norm_num
      rw [h4]
    rwa [hl, hr] at h
  have hC : (98 / 100 : ℝ) ≤ (98 / 100 : ℝ) ^ (4 / 25 : ℝ) := by
    have hp : ((98 / 100 : ℝ) ^ 25) ≤ ((98 / 100 : ℝ) ^ 4) := by norm_num
    have h :
        (((98 / 100 : ℝ) ^ 25) ^ (1 / 25 : ℝ)) ≤
          (((98 / 100 : ℝ) ^ 4) ^ (1 / 25 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hp (by norm_num)
    have hl : (((98 / 100 : ℝ) ^ 25) ^ (1 / 25 : ℝ)) = 98 / 100 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h25 : ((25 : ℕ) : ℝ) * (1 / 25 : ℝ) = 1 := by norm_num
      rw [h25, Real.rpow_one]
    have hr : (((98 / 100 : ℝ) ^ 4) ^ (1 / 25 : ℝ)) =
        (98 / 100 : ℝ) ^ (4 / 25 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h4 : ((4 : ℕ) : ℝ) * (1 / 25 : ℝ) = 4 / 25 := by norm_num
      rw [h4]
    rwa [hl, hr] at h
  have hB : (1 / 100 : ℝ) ^ (4 / 25 : ℝ) ≤ 1 / 2 := by
    have hp : ((1 / 100 : ℝ) ^ 4) ≤ ((1 / 2 : ℝ) ^ 25) := by norm_num
    have h :
        (((1 / 100 : ℝ) ^ 4) ^ (1 / 25 : ℝ)) ≤
          (((1 / 2 : ℝ) ^ 25) ^ (1 / 25 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hp (by norm_num)
    have hl : (((1 / 100 : ℝ) ^ 4) ^ (1 / 25 : ℝ)) =
        (1 / 100 : ℝ) ^ (4 / 25 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h4 : ((4 : ℕ) : ℝ) * (1 / 25 : ℝ) = 4 / 25 := by norm_num
      rw [h4]
    have hr : (((1 / 2 : ℝ) ^ 25) ^ (1 / 25 : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h25 : ((25 : ℕ) : ℝ) * (1 / 25 : ℝ) = 1 := by norm_num
      rw [h25, Real.rpow_one]
    rwa [hl, hr] at h
  have he : (17 / 50 : ℝ) ≤ Real.exp (-1) := by
    have h1 : (9 / 10 : ℝ) ≤ Real.exp (-1 / 10) := by
      have h := Real.add_one_le_exp (-1 / 10 : ℝ)
      linarith
    have h2 : (9 / 10 : ℝ) ^ 10 ≤ Real.exp (-1 / 10) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) h1 10
    have h3 : Real.exp (-1 / 10) ^ 10 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    have h4 : (17 / 50 : ℝ) ≤ (9 / 10 : ℝ) ^ 10 := by norm_num
    linarith
  have hAe : (99 / 100 : ℝ) * (17 / 50 : ℝ) ≤
      (99 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) :=
    mul_le_mul hA he (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  have hCe : (98 / 100 : ℝ) * (17 / 50 : ℝ) ≤
      (98 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) :=
    mul_le_mul hC he (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  have hdiff : (99 / 100 : ℝ) * (17 / 50 : ℝ) - 1 / 2 ≤
      (99 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) -
        (1 / 100 : ℝ) ^ (4 / 25 : ℝ) := by
    linarith
  have hmain : 0 < 4 * witnessExponent *
      ((99 / 100 : ℝ) * (17 / 50 : ℝ) - 1 / 2) +
      2 * witnessExponent * ((98 / 100 : ℝ) * (17 / 50 : ℝ)) := by
    norm_num [witnessExponent]
  have hL : 4 * witnessExponent *
      ((99 / 100 : ℝ) * (17 / 50 : ℝ) - 1 / 2) ≤
      4 * witnessExponent *
        ((99 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) -
          (1 / 100 : ℝ) ^ (4 / 25 : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiff h4q
  have hR : 2 * witnessExponent * ((98 / 100 : ℝ) * (17 / 50 : ℝ)) ≤
      2 * witnessExponent *
        ((98 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_left hCe h2q
  linarith

private lemma lem_5_near_endpoint_derivative_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 100) :
    0 < 4 * witnessExponent *
          (branchAux witnessExponent (1 - a) - branchAux witnessExponent a) +
        2 * witnessExponent * branchAux witnessExponent (1 - 2 * a) := by
  obtain ⟨hupper, hlower, hmid⟩ := lem_5_aux_bounds ha0 ha1
  have hq : 0 < witnessExponent := by norm_num [witnessExponent]
  have hdiff :
      (99 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) - (1 / 100 : ℝ) ^ (4 / 25 : ℝ) ≤
        branchAux witnessExponent (1 - a) - branchAux witnessExponent a := by
    linarith
  have hA :
      4 * witnessExponent *
          ((99 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1) -
            (1 / 100 : ℝ) ^ (4 / 25 : ℝ)) ≤
        4 * witnessExponent *
          (branchAux witnessExponent (1 - a) - branchAux witnessExponent a) :=
    mul_le_mul_of_nonneg_left hdiff (by linarith)
  have hB :
      2 * witnessExponent * ((98 / 100 : ℝ) ^ (4 / 25 : ℝ) * Real.exp (-1)) ≤
        2 * witnessExponent * branchAux witnessExponent (1 - 2 * a) :=
    mul_le_mul_of_nonneg_left hmid (by linarith)
  linarith [lem_5_near_endpoint_constant]

private lemma lem_5_energy_box_lower {l u a : ℝ}
    (hl : 0 ≤ l) (hu : u ≤ 1 / 2) (hlu : l ≤ a) (hau : a ≤ u) :
    2 + 4 * Real.exp (-1) +
        4 * (Real.exp (-(u ^ witnessExponent)) +
          Real.exp (-((1 - l) ^ witnessExponent))) +
        Real.exp (-((1 - 2 * l) ^ witnessExponent)) ≤
      branchEnergy 3 witnessExponent a := by
  have hq : 0 < witnessExponent := by norm_num [witnessExponent]
  have ha0 : 0 ≤ a := le_trans hl hlu
  have h1l : 0 ≤ 1 - l := by linarith
  have h1a : 0 ≤ 1 - a := by linarith
  have h2l : 0 ≤ 1 - 2 * l := by linarith
  have h2a : 0 ≤ 1 - 2 * a := by linarith
  have e1 : Real.exp (-(u ^ witnessExponent)) ≤ Real.exp (-(a ^ witnessExponent)) := by
    apply Real.exp_le_exp_of_le
    have hpow : a ^ witnessExponent ≤ u ^ witnessExponent :=
      Real.rpow_le_rpow ha0 hau hq.le
    linarith
  have e2 : Real.exp (-((1 - l) ^ witnessExponent)) ≤
      Real.exp (-((1 - a) ^ witnessExponent)) := by
    apply Real.exp_le_exp_of_le
    have hpow : (1 - a) ^ witnessExponent ≤ (1 - l) ^ witnessExponent :=
      Real.rpow_le_rpow h1a (by linarith) hq.le
    linarith
  have e3 : Real.exp (-((1 - 2 * l) ^ witnessExponent)) ≤
      Real.exp (-((1 - 2 * a) ^ witnessExponent)) := by
    apply Real.exp_le_exp_of_le
    have hpow : (1 - 2 * a) ^ witnessExponent ≤ (1 - 2 * l) ^ witnessExponent :=
      Real.rpow_le_rpow h2a (by linarith) hq.le
    linarith
  have hc :
      (((3 : ℕ) : ℝ) - 1) * (((3 : ℕ) : ℝ) - 2) +
          (((3 : ℕ) : ℝ) - 1) ^ 2 * Real.exp (-1) =
        2 + 4 * Real.exp (-1) := by
    push_cast
    ring
  have hm : 2 * (((3 : ℕ) : ℝ) - 1) = 4 := by
    push_cast
    ring
  unfold branchEnergy
  rw [hc, hm]
  linarith

private def lem5LoNum (i : ℕ) : ℕ := 2048 + 49 * i

private def lem5UpNum (i : ℕ) : ℕ := 2097 + 49 * i

private def lem5MidNum (i : ℕ) : ℕ := 204800 - lem5LoNum i

private def lem5GapNum (i : ℕ) : ℕ := 204800 - 2 * lem5LoNum i

private def lem5FindExp (fuel n lo hi : ℕ) : ℕ :=
  match fuel with
  | 0 => hi
  | fuel + 1 =>
      let mid := (lo + hi) / 2
      if n ^ 29 * 10000 ^ 25 ≤ mid ^ 25 * 204800 ^ 29 then
        lem5FindExp fuel n lo mid
      else
        lem5FindExp fuel n (mid + 1) hi

private def lem5ExpNum (n : ℕ) : ℕ :=
  lem5FindExp 14 n 0 10000

private def lem5ExpDen : ℤ := 40320 * 10000 ^ 8

private def lem5ExpLowerNum (r : ℕ) : ℤ :=
  40320 * 10000 ^ 8 - 40320 * (r : ℤ) * 10000 ^ 7 +
    20160 * (r : ℤ) ^ 2 * 10000 ^ 6 - 6720 * (r : ℤ) ^ 3 * 10000 ^ 5 +
    1680 * (r : ℤ) ^ 4 * 10000 ^ 4 - 336 * (r : ℤ) ^ 5 * 10000 ^ 3 +
    56 * (r : ℤ) ^ 6 * 10000 ^ 2 - 8 * (r : ℤ) ^ 7 * 10000 -
    9 * (r : ℤ) ^ 8

private def lem5CheckBox (lo hi : ℕ) : Bool :=
  let a := lem5ExpNum (lem5UpNum hi)
  let b := lem5ExpNum (lem5MidNum lo)
  let c := lem5ExpNum (lem5GapNum lo)
  decide
    (lem5UpNum hi ^ 29 * 10000 ^ 25 ≤ a ^ 25 * 204800 ^ 29 ∧
      lem5MidNum lo ^ 29 * 10000 ^ 25 ≤ b ^ 25 * 204800 ^ 29 ∧
      lem5GapNum lo ^ 29 * 10000 ^ 25 ≤ c ^ 25 * 204800 ^ 29 ∧
      a ≤ 10000 ∧ b ≤ 10000 ∧ c ≤ 10000 ∧
      146 * lem5ExpDen ≤
        25 * (4 * (lem5ExpLowerNum a + lem5ExpLowerNum b) + lem5ExpLowerNum c))

private def lem5CheckRange (fuel lo n : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
      match n with
      | 0 => true
      | n + 1 =>
          if lem5CheckBox lo (lo + n) then
            true
          else
            match n with
            | 0 => false
            | n + 1 =>
                let m := (n + 2) / 2
                lem5CheckRange fuel lo m &&
                  lem5CheckRange fuel (lo + m) (n + 2 - m)

private lemma lem5CheckRange_spec {fuel lo n : ℕ}
    (h : lem5CheckRange fuel lo n = true) :
    ∀ j, lo ≤ j → j < lo + n →
      ∃ p q, p ≤ j ∧ j ≤ q ∧ lo ≤ p ∧ q < lo + n ∧
        lem5CheckBox p q = true := by
  induction fuel generalizing lo n with
  | zero =>
      intro j _ _
      simp only [lem5CheckRange] at h
      cases h
  | succ fuel ih =>
      intro j hjlo hjn
      rcases n with _ | n
      · simp only [lem5CheckRange] at h
        omega
      · simp only [lem5CheckRange] at h
        by_cases hbox : lem5CheckBox lo (lo + n) = true
        · simp only [hbox, ↓reduceIte] at h
          exact ⟨lo, lo + n, by omega, by omega, le_rfl, by omega, hbox⟩
        · have hboxf : lem5CheckBox lo (lo + n) = false :=
            Bool.eq_false_iff.mpr hbox
          simp only [hboxf, Bool.false_eq_true, ↓reduceIte] at h
          rcases n with _ | n
          · cases h
          · obtain ⟨hleft, hright⟩ := Bool.and_eq_true_iff.mp h
            by_cases hjleft : j < lo + (n + 2) / 2
            · obtain ⟨p, q, hpj, hjq, hlop, hqhi, hcert⟩ :=
                ih (lo := lo) (n := (n + 2) / 2) hleft j hjlo (by omega)
              exact ⟨p, q, hpj, hjq, hlop, by omega, hcert⟩
            · obtain ⟨p, q, hpj, hjq, hlop, hqhi, hcert⟩ :=
                ih (lo := lo + (n + 2) / 2) (n := n + 2 - (n + 2) / 2)
                  hright j (by omega) (by omega)
              exact ⟨p, q, hpj, hjq, by omega, by omega, hcert⟩

private lemma lem5_up_eq (i : ℕ) :
    lem5BoxUp i = (lem5UpNum i : ℝ) / 204800 := by
  unfold lem5BoxUp lem5UpNum
  push_cast
  ring

private lemma lem5_mid_eq (i : ℕ) (hi : i < 2048) :
    1 - lem5BoxLo i = (lem5MidNum i : ℝ) / 204800 := by
  unfold lem5BoxLo lem5MidNum lem5LoNum
  have h : 2048 + 49 * i ≤ 204800 := by omega
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma lem5_gap_eq (i : ℕ) (hi : i < 2048) :
    1 - 2 * lem5BoxLo i = (lem5GapNum i : ℝ) / 204800 := by
  unfold lem5BoxLo lem5GapNum lem5LoNum
  have h : 2 * (2048 + 49 * i) ≤ 204800 := by omega
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma lem5_rpow_bound {n r : ℕ} (_hn : n ≤ 204800)
    (h : n ^ 29 * 10000 ^ 25 ≤ r ^ 25 * 204800 ^ 29) :
    ((n : ℝ) / 204800) ^ witnessExponent ≤ (r : ℝ) / 10000 := by
  have hn' : (0 : ℝ) ≤ (n : ℝ) / 204800 := by positivity
  have hr' : (0 : ℝ) ≤ (r : ℝ) / 10000 := by positivity
  have hpow :
      ((n : ℝ) / 204800) ^ (29 : ℕ) ≤ ((r : ℝ) / 10000) ^ (25 : ℕ) := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
    exact_mod_cast h
  have hp :
      (((n : ℝ) / 204800) ^ (29 : ℕ)) ^ (1 / 25 : ℝ) ≤
        (((r : ℝ) / 10000) ^ (25 : ℕ)) ^ (1 / 25 : ℝ) :=
    Real.rpow_le_rpow (pow_nonneg hn' 29) hpow (by norm_num)
  have hl :
      (((n : ℝ) / 204800) ^ (29 : ℕ)) ^ (1 / 25 : ℝ) =
        ((n : ℝ) / 204800) ^ witnessExponent := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn']
    norm_num [witnessExponent]
  have hr :
      (((r : ℝ) / 10000) ^ (25 : ℕ)) ^ (1 / 25 : ℝ) =
        (r : ℝ) / 10000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr']
    norm_num
  rwa [hl, hr] at hp

private lemma lem5_exp_lower (r : ℕ) (hr : r ≤ 10000) :
    (lem5ExpLowerNum r : ℝ) / (lem5ExpDen : ℝ) ≤
      Real.exp (-((r : ℝ) / 10000)) := by
  have hr' : (r : ℝ) ≤ 10000 := by exact_mod_cast hr
  have hx : |(-((r : ℝ) / 10000))| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    linarith
  have h := Real.exp_bound (x := -((r : ℝ) / 10000)) (n := 8) hx (by norm_num)
  have hl := (abs_le.mp h).1
  rw [abs_neg, abs_of_nonneg (by positivity)] at hl
  norm_num [Nat.factorial] at hl
  have hident :
      (∑ m ∈ Finset.range 8, (-((r : ℝ) / 10000)) ^ m / (m.factorial : ℝ)) -
          9 * ((r : ℝ) / 10000) ^ 8 / 40320 =
        (lem5ExpLowerNum r : ℝ) / (lem5ExpDen : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    unfold lem5ExpLowerNum lem5ExpDen
    push_cast
    ring
  have hrem :
      ((r : ℝ) / 10000) ^ 8 * (1 / 35840) ≤
        9 * ((r : ℝ) / 10000) ^ 8 / 40320 := by
    have hnn : 0 ≤ ((r : ℝ) / 10000) ^ 8 := by positivity
    have hcoef : (1 / 35840 : ℝ) ≤ 9 / 40320 := by norm_num
    calc
      ((r : ℝ) / 10000) ^ 8 * (1 / 35840)
          ≤ ((r : ℝ) / 10000) ^ 8 * (9 / 40320) :=
        mul_le_mul_of_nonneg_left hcoef hnn
      _ = 9 * ((r : ℝ) / 10000) ^ 8 / 40320 := by ring
  have hl' :
      (∑ m ∈ Finset.range 8, (-((r : ℝ) / 10000)) ^ m / (m.factorial : ℝ)) -
          9 * ((r : ℝ) / 10000) ^ 8 / 40320 ≤
        Real.exp (-((r : ℝ) / 10000)) := by
    linarith
  rwa [hident] at hl'

private lemma lem5_exp_neg_one_upper : Real.exp (-1) ≤ 46 / 125 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  have hl := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at hl
  have hlow : 125 / 46 ≤ Real.exp 1 := by linarith
  rw [Real.exp_neg]
  have hinv := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 125 / 46)).mpr hlow
  norm_num at hinv
  exact hinv

private lemma lem_5_energy_grid_certificate (i : ℕ) (hi : i < 2048) :
    endpointEnergy 3 ≤
      2 + 4 * Real.exp (-1) +
        4 * (Real.exp (-((lem5BoxUp i) ^ witnessExponent)) +
          Real.exp (-((1 - lem5BoxLo i) ^ witnessExponent))) +
        Real.exp (-((1 - 2 * lem5BoxLo i) ^ witnessExponent)) := by
  have hcheck : lem5CheckRange 12 0 2048 = true := by decide
  obtain ⟨p, q, hpi, hiq, _, hq, hbox⟩ :=
    lem5CheckRange_spec hcheck i (Nat.zero_le i) (by omega)
  have hp : p < 2048 := lt_of_le_of_lt hpi hi
  have hq' : q < 2048 := by omega
  rcases of_decide_eq_true hbox with ⟨hA, hB, hC, ha, hb, hc, hpoly⟩
  let a := lem5ExpNum (lem5UpNum q)
  let b := lem5ExpNum (lem5MidNum p)
  let c := lem5ExpNum (lem5GapNum p)
  have hUp : lem5UpNum q ≤ 204800 := by
    unfold lem5UpNum
    omega
  have hMid : lem5MidNum p ≤ 204800 := by
    unfold lem5MidNum
    omega
  have hGap : lem5GapNum p ≤ 204800 := by
    unfold lem5GapNum
    omega
  have hw : 0 ≤ witnessExponent := by norm_num [witnessExponent]
  have hup0 : 0 ≤ lem5BoxUp i := by
    unfold lem5BoxUp
    positivity
  have hup_le : lem5BoxUp i ≤ lem5BoxUp q := by
    unfold lem5BoxUp
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hcast : (i : ℝ) ≤ (q : ℝ) := by exact_mod_cast hiq
    linarith
  have hA' : lem5BoxUp i ^ witnessExponent ≤ (a : ℝ) / 10000 := by
    calc
      lem5BoxUp i ^ witnessExponent ≤ lem5BoxUp q ^ witnessExponent :=
        Real.rpow_le_rpow hup0 hup_le hw
      _ ≤ (a : ℝ) / 10000 := by
        rw [lem5_up_eq]
        exact lem5_rpow_bound hUp hA
  have hlo_le : lem5BoxLo p ≤ lem5BoxLo i := by
    unfold lem5BoxLo
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hcast : (p : ℝ) ≤ (i : ℝ) := by exact_mod_cast hpi
    linarith
  have hmid0 : 0 ≤ 1 - lem5BoxLo i := by
    rw [lem5_mid_eq i hi]
    positivity
  have hB' : (1 - lem5BoxLo i) ^ witnessExponent ≤ (b : ℝ) / 10000 := by
    calc
      (1 - lem5BoxLo i) ^ witnessExponent ≤
          (1 - lem5BoxLo p) ^ witnessExponent :=
        Real.rpow_le_rpow hmid0 (by linarith) hw
      _ ≤ (b : ℝ) / 10000 := by
        rw [lem5_mid_eq p hp]
        exact lem5_rpow_bound hMid hB
  have hgap0 : 0 ≤ 1 - 2 * lem5BoxLo i := by
    rw [lem5_gap_eq i hi]
    positivity
  have hC' : (1 - 2 * lem5BoxLo i) ^ witnessExponent ≤ (c : ℝ) / 10000 := by
    calc
      (1 - 2 * lem5BoxLo i) ^ witnessExponent ≤
          (1 - 2 * lem5BoxLo p) ^ witnessExponent :=
        Real.rpow_le_rpow hgap0 (by linarith) hw
      _ ≤ (c : ℝ) / 10000 := by
        rw [lem5_gap_eq p hp]
        exact lem5_rpow_bound hGap hC
  have eA : Real.exp (-((a : ℝ) / 10000)) ≤
      Real.exp (-((lem5BoxUp i) ^ witnessExponent)) :=
    Real.exp_le_exp_of_le (neg_le_neg hA')
  have eB : Real.exp (-((b : ℝ) / 10000)) ≤
      Real.exp (-((1 - lem5BoxLo i) ^ witnessExponent)) :=
    Real.exp_le_exp_of_le (neg_le_neg hB')
  have eC : Real.exp (-((c : ℝ) / 10000)) ≤
      Real.exp (-((1 - 2 * lem5BoxLo i) ^ witnessExponent)) :=
    Real.exp_le_exp_of_le (neg_le_neg hC')
  have lA := lem5_exp_lower a ha
  have lB := lem5_exp_lower b hb
  have lC := lem5_exp_lower c hc
  have hpoly' :
      146 / 25 ≤
        (4 * ((lem5ExpLowerNum a : ℝ) + (lem5ExpLowerNum b : ℝ)) +
          (lem5ExpLowerNum c : ℝ)) / (lem5ExpDen : ℝ) := by
    have hp' :
        (146 : ℝ) * (lem5ExpDen : ℝ) ≤
          25 * (4 * ((lem5ExpLowerNum a : ℝ) + (lem5ExpLowerNum b : ℝ)) +
            (lem5ExpLowerNum c : ℝ)) := by
      exact_mod_cast hpoly
    have hden : (0 : ℝ) < (lem5ExpDen : ℝ) := by
      norm_num [lem5ExpDen]
    rw [le_div_iff₀ hden]
    linarith
  have hpoly'' :
      146 / 25 ≤
        4 * ((lem5ExpLowerNum a : ℝ) / (lem5ExpDen : ℝ) +
          (lem5ExpLowerNum b : ℝ) / (lem5ExpDen : ℝ)) +
          (lem5ExpLowerNum c : ℝ) / (lem5ExpDen : ℝ) := by
    have heq :
        (4 * ((lem5ExpLowerNum a : ℝ) + (lem5ExpLowerNum b : ℝ)) +
            (lem5ExpLowerNum c : ℝ)) / (lem5ExpDen : ℝ) =
          4 * ((lem5ExpLowerNum a : ℝ) / (lem5ExpDen : ℝ) +
            (lem5ExpLowerNum b : ℝ) / (lem5ExpDen : ℝ)) +
            (lem5ExpLowerNum c : ℝ) / (lem5ExpDen : ℝ) := by
      ring
    linarith
  have hsum :
      146 / 25 ≤
        4 * (Real.exp (-((a : ℝ) / 10000)) + Real.exp (-((b : ℝ) / 10000))) +
          Real.exp (-((c : ℝ) / 10000)) := by
    linarith
  have hgrid :
      146 / 25 ≤
        4 * (Real.exp (-((lem5BoxUp i) ^ witnessExponent)) +
          Real.exp (-((1 - lem5BoxLo i) ^ witnessExponent))) +
          Real.exp (-((1 - 2 * lem5BoxLo i) ^ witnessExponent)) := by
    linarith
  have hendpoint : endpointEnergy 3 ≤ 2 + 4 * Real.exp (-1) + 146 / 25 := by
    unfold endpointEnergy
    norm_num
    linarith [lem5_exp_neg_one_upper]
  linarith

private lemma lem_5_grid_covers {a : ℝ} (ha0 : 1 / 100 ≤ a) (ha1 : a ≤ 1 / 2) :
    ∃ i : ℕ, i < 2048 ∧ lem5BoxLo i ≤ a ∧ a ≤ lem5BoxUp i := by
  have ht0 : 0 ≤ (204800 * a - 2048) / 49 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have ht1 : (204800 * a - 2048) / 49 ≤ 2048 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  let k : ℕ := ⌊(204800 * a - 2048) / 49⌋₊
  have hk : (k : ℝ) ≤ (204800 * a - 2048) / 49 := Nat.floor_le ht0
  have hk' : (204800 * a - 2048) / 49 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkL : (k : ℝ) * 49 ≤ 204800 * a - 2048 := by
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 49)).mp hk
    linarith
  have hkU : 204800 * a - 2048 < ((k : ℝ) + 1) * 49 := by
    have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 49)).mp hk'
    linarith
  have hk2048 : k ≤ 2048 := by
    have h : (k : ℝ) ≤ 2048 := le_trans hk ht1
    exact_mod_cast h
  by_cases hklt : k < 2048
  · refine ⟨k, hklt, ?_, ?_⟩
    · unfold lem5BoxLo
      rw [div_le_iff₀ (by norm_num)]
      linarith
    · unfold lem5BoxUp
      rw [le_div_iff₀ (by norm_num)]
      linarith
  · have hk_eq : k = 2048 := by omega
    have hk2 : (k : ℝ) = 2048 := by exact_mod_cast hk_eq
    have h2 : 204800 * a - 2048 ≤ 2048 * 49 := by
      have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 49)).mp ht1
      linarith
    have ha : a = 1 / 2 := by linarith
    refine ⟨2047, by omega, ?_, ?_⟩
    · unfold lem5BoxLo
      rw [ha]
      norm_num
    · unfold lem5BoxUp
      rw [ha]
      norm_num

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
  refine ⟨?_, ?_⟩
  · intro a ha0 ha1
    exact lem_5_near_endpoint_derivative_pos ha0 ha1
  · intro a ha0 ha1
    obtain ⟨i, hi, hlo, hup⟩ := lem_5_grid_covers ha0 ha1
    have hlo0 : 0 ≤ lem5BoxLo i := by
      unfold lem5BoxLo
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hnum : (0 : ℝ) ≤ 2048 + 49 * (i : ℝ) := by linarith
      exact div_nonneg hnum (by norm_num)
    have hup1 : lem5BoxUp i ≤ 1 / 2 := by
      unfold lem5BoxUp
      have hi' : (i : ℝ) ≤ 2047 := by
        have hnat : i ≤ 2047 := by omega
        exact_mod_cast hnat
      have hden : (0 : ℝ) < 204800 := by norm_num
      rw [div_le_iff₀ hden]
      linarith
    have hbox :
        2 + 4 * Real.exp (-1) +
            4 * (Real.exp (-((lem5BoxUp i) ^ witnessExponent)) +
              Real.exp (-((1 - lem5BoxLo i) ^ witnessExponent))) +
            Real.exp (-((1 - 2 * lem5BoxLo i) ^ witnessExponent)) ≤
          branchEnergy 3 witnessExponent a :=
      lem_5_energy_box_lower (l := lem5BoxLo i) (u := lem5BoxUp i) (a := a)
        hlo0 hup1 hlo hup
    linarith [lem_5_energy_grid_certificate i hi]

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

theorem even_symmetric_branch_not_global :
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 / 2 → endpointEnergy 3 ≤ branchEnergy 3 witnessExponent a) ∧
    (∃ X : Fin 6 → ℝ, IsOrderedConfig 6 X ∧
      configEnergy 6 witnessExponent X < endpointEnergy 3) := by
  refine ⟨symmetric_branch_minimized_at_zero, ?_⟩
  exact ⟨witnessConfig, asymmetric_witness_admissible, witness_beats_balanced_endpoint⟩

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

end Paper
