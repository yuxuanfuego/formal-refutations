module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

namespace Paper

/-- Finite-dimensional data of the inertial Winfree model on `N` oscillators:
the coupling strength `κ`, the inertia `m`, the forcing `𝒱 = (ν_i)`, the
initial angles `Θ⁰ = (θ_i⁰)` and the initial angular velocities `Ω⁰ = (ω_i⁰)`. -/
structure InertialWinfreeData (N : ℕ) [NeZero N] where
  /-- The coupling strength `κ`. -/
  kappa : ℝ
  /-- The inertia `m`. -/
  mass : ℝ
  /-- The external forcing `𝒱 = (ν_i)`. -/
  forcing : Fin N → ℝ
  /-- The initial angles `Θ⁰ = (θ_i⁰)`. -/
  theta0 : Fin N → ℝ
  /-- The initial angular velocities `Ω⁰ = (ω_i⁰)`. -/
  omega0 : Fin N → ℝ

/-- The supremum norm `‖f‖_∞ = max_i |f i|` of a state vector. -/
noncomputable def supNorm {N : ℕ} [NeZero N] (f : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |f i|)

/-- The order parameter `R(Θ) = (1/N) ∑_j (1 + cos θ_j)`. -/
noncomputable def coupling {N : ℕ} (theta : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, (1 + Real.cos (theta j))) / (N : ℝ)

/-- Admissibility of the model data: the standing setup of the paper permits
only nonnegative inertia `m ≥ 0` and nonnegative coupling `κ ≥ 0`. -/
def IsAdmissible {N : ℕ} [NeZero N] (sys : InertialWinfreeData N) : Prop :=
  0 ≤ sys.mass ∧ 0 ≤ sys.kappa

/-- `IsGlobalSolution sys theta` states that `theta` is a globally defined,
twice continuously differentiable trajectory solving
`m θ̈_i + θ̇_i = ν_i − κ R(Θ) sin θ_i` for all times and all oscillators, with
the prescribed initial angles and velocities.

We use the convenient global convention that the trajectory is defined and
`C²` on all of `ℝ`; this is stronger than a forward solution on `[0, ∞)`,
so every forward solution extends to one of these. -/
def IsGlobalSolution {N : ℕ} [NeZero N] (sys : InertialWinfreeData N)
    (theta : ℝ → Fin N → ℝ) : Prop :=
  ContDiff ℝ 2 theta ∧
    theta 0 = sys.theta0 ∧
    (∀ i, deriv (fun t => theta t i) 0 = sys.omega0 i) ∧
    ∀ t i,
      sys.mass * deriv (fun s => deriv (fun u => theta u i) s) t +
          deriv (fun s => theta s i) t =
        sys.forcing i - sys.kappa * coupling (theta t) * Real.sin (theta t i)

/-- Oscillator death: every angle admits a finite limit and every angular
velocity tends to `0` as `t → +∞`. -/
def OscillatorDeath {N : ℕ} (theta : ℝ → Fin N → ℝ) : Prop :=
  (∀ i, ∃ L : ℝ, Filter.Tendsto (fun t => theta t i) Filter.atTop (nhds L)) ∧
    (∀ i, Filter.Tendsto (fun t => deriv (fun s => theta s i) t) Filter.atTop (nhds 0))

/-- The three normalized smallness hypotheses
`‖𝒱‖_∞/κ < a`, `m κ < b`, `‖Ω⁰‖_∞/κ < c`, together with the admissibility
restriction `m ≥ 0`, `κ ≥ 0` of the standing setup and with `κ > 0` (required
for the displayed ratios to be defined). -/
def NormalizedBounds {N : ℕ} [NeZero N] (sys : InertialWinfreeData N) (a b c : ℝ) : Prop :=
  IsAdmissible sys ∧
    0 < sys.kappa ∧
    supNorm sys.forcing / sys.kappa < a ∧
    sys.mass * sys.kappa < b ∧
    supNorm sys.omega0 / sys.kappa < c

/-- The refuted claim (Section 7, `conj:weak`): there exist absolute positive
constants `a, b, c` such that every admissible inertial Winfree system
satisfying the three normalized bounds exhibits oscillator death. -/
def inertialWinfreeClaim : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    ∀ (N : ℕ) [NeZero N] (sys : InertialWinfreeData N) (theta : ℝ → Fin N → ℝ),
      NormalizedBounds sys a b c → IsGlobalSolution sys theta → OscillatorDeath theta

/-- The dilution construction: `κ = 1`, `m = δ`, all initial angles equal to
`π`, the single active forcing `ν₀ = δ`, the single active initial velocity
`ω₀⁰ = δ/2`, and all remaining forcings and initial velocities equal to `0`. -/
noncomputable def dilutionSystem (N : ℕ) [NeZero N] (δ : ℝ) : InertialWinfreeData N where
  kappa := 1
  mass := δ
  forcing := fun i => if i = 0 then δ else 0
  theta0 := fun _ => Real.pi
  omega0 := fun i => if i = 0 then δ / 2 else 0

/-- The reduced two-dimensional active-oscillator dynamics
`x' = v`, `v' = (δ − (1 + cos x) sin x / N − v)/δ`, with initial data
`x(0) = π`, `v(0) = δ/2`. -/
def IsActiveSolution (N : ℕ) (δ : ℝ) (x v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 x ∧
    (∀ t, HasDerivAt x (v t) t) ∧
    (∀ t, HasDerivAt v
      ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) t) ∧
    x 0 = Real.pi ∧ v 0 = δ / 2

/-- The embedding of the active angle into the full state: oscillator `0`
follows `x`, all other oscillators are frozen at `π`. -/
noncomputable def embeddedState (N : ℕ) [NeZero N] (x : ℝ → ℝ) : ℝ → Fin N → ℝ :=
  fun t i => if i = 0 then x t else Real.pi

/-- A velocity trajectory satisfying the differential inequality
`m v' + v ≥ L` on `[0, ∞)` with initial value `v(0) = v₀`. -/
structure ActiveVelocityData (m L v0 : ℝ) where
  /-- The velocity. -/
  v : ℝ → ℝ
  /-- Its time derivative. -/
  dv : ℝ → ℝ
  /-- The derivative relation. -/
  hasDeriv : ∀ t, HasDerivAt v (dv t) t
  /-- The differential inequality. -/
  ode : ∀ t, 0 ≤ t → L ≤ m * dv t + v t
  /-- The initial condition. -/
  init : v 0 = v0

theorem exists_rational_dilution_parameters (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ (δ : ℚ) (N : ℕ),
      0 < δ ∧ (δ : ℝ) < min a (min b c) ∧ 0 < N ∧ 2 / (N : ℝ) < (δ : ℝ) := by
  have hmin : 0 < min a (min b c) := lt_min ha (lt_min hb hc)
  obtain ⟨δ, hδ0, hδlt⟩ := exists_rat_btwn hmin
  have hδq : 0 < δ := by exact_mod_cast hδ0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (δ : ℝ))
  have h2δ : 0 < 2 / (δ : ℝ) := div_pos (by norm_num) hδ0
  have hNpos : 0 < (N : ℝ) := lt_trans h2δ hN
  refine ⟨δ, N, hδq, hδlt, Nat.cast_pos.mp hNpos, ?_⟩
  have hmul : 2 < (N : ℝ) * (δ : ℝ) := (div_lt_iff₀ hδ0).mp hN
  rw [div_lt_iff₀ hNpos]
  rw [mul_comm] at hmul
  exact hmul

/-- The dilution system satisfies all three strict normalized bounds. -/
theorem dilution_witness_hypotheses {a b c : ℝ} {δ : ℝ} {N : ℕ} [NeZero N]
    (hδ : 0 < δ) (hδmin : δ < min a (min b c)) :
    NormalizedBounds (dilutionSystem N δ) a b c := by
  unfold NormalizedBounds
  have hδa : δ < a :=
    lt_of_lt_of_le hδmin (min_le_left a (min b c))
  have hδb : δ < b :=
    lt_of_lt_of_le hδmin
      (le_trans (min_le_right a (min b c)) (min_le_left b c))
  have hδc : δ < c :=
    lt_of_lt_of_le hδmin
      (le_trans (min_le_right a (min b c)) (min_le_right b c))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 0 ≤ δ ∧ 0 ≤ 1
    exact ⟨hδ.le, by norm_num⟩
  · change 0 < 1
    norm_num
  · change supNorm (fun i : Fin N => if i = 0 then δ else 0) / 1 < a
    rw [div_one]
    refine lt_of_le_of_lt ?_ hδa
    unfold supNorm
    apply Finset.sup'_le
    intro i _
    change |if i = 0 then δ else 0| ≤ δ
    split_ifs
    · exact (abs_of_pos hδ).le
    · rw [abs_zero]
      exact hδ.le
  · change δ * 1 < b
    rw [mul_one]
    exact hδb
  · change supNorm (fun i : Fin N => if i = 0 then δ / 2 else 0) / 1 < c
    rw [div_one]
    have hδhalf : δ / 2 < c := by linarith
    refine lt_of_le_of_lt ?_ hδhalf
    unfold supNorm
    apply Finset.sup'_le
    intro i _
    change |if i = 0 then δ / 2 else 0| ≤ δ / 2
    split_ifs
    · rw [abs_of_pos (by linarith : 0 < δ / 2)]
    · rw [abs_zero]
      exact div_nonneg hδ.le (by norm_num)

/-- The autonomous first-order vector field associated with the reduced
active-oscillator equation. -/
private noncomputable def lem4Field (N : ℕ) (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (δ - (1 + Real.cos p.1) * Real.sin p.1 / (N : ℝ) - p.2) / δ)

private lemma lem_4_field_lipschitz (N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : NNReal, LipschitzWith K (lem4Field N δ) := by
  let g : ℝ → ℝ := fun x => (1 + Real.cos x) * Real.sin x
  have hgderiv : ∀ c,
      HasDerivAt g (-Real.sin c * Real.sin c + (1 + Real.cos c) * Real.cos c) c := by
    intro c
    have h1 : HasDerivAt (fun x => 1 + Real.cos x) (-Real.sin c) c := by
      have h := (hasDerivAt_const c (1 : ℝ)).add (Real.hasDerivAt_cos c)
      rwa [zero_add] at h
    exact h1.mul (Real.hasDerivAt_sin c)
  have hgbound : ∀ c, |-Real.sin c * Real.sin c + (1 + Real.cos c) * Real.cos c| ≤ 3 := by
    intro c
    have hs : |Real.sin c| ≤ 1 := Real.abs_sin_le_one c
    have hcc : |Real.cos c| ≤ 1 := Real.abs_cos_le_one c
    have h1 : |1 + Real.cos c| ≤ 2 := by
      calc |1 + Real.cos c| ≤ |(1 : ℝ)| + |Real.cos c| := abs_add_le _ _
        _ = 1 + |Real.cos c| := by rw [abs_one]
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    have h2 : |-Real.sin c * Real.sin c| ≤ 1 := by
      rw [abs_mul, abs_neg]
      calc |Real.sin c| * |Real.sin c| ≤ 1 * 1 :=
            mul_le_mul hs hs (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have h3 : |(1 + Real.cos c) * Real.cos c| ≤ 2 := by
      rw [abs_mul]
      calc |1 + Real.cos c| * |Real.cos c| ≤ 2 * 1 :=
            mul_le_mul h1 hcc (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    calc |-Real.sin c * Real.sin c + (1 + Real.cos c) * Real.cos c|
        ≤ |-Real.sin c * Real.sin c| + |(1 + Real.cos c) * Real.cos c| := abs_add_le _ _
      _ ≤ 1 + 2 := add_le_add h2 h3
      _ = 3 := by norm_num
  have hg : ∀ x y, |g x - g y| ≤ 3 * |x - y| := by
    have hlt : ∀ a b, a < b → |g a - g b| ≤ 3 * |a - b| := by
      intro a b hab
      obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g
        (fun t => -Real.sin t * Real.sin t + (1 + Real.cos t) * Real.cos t) hab
        (fun t _ => (hgderiv t).continuousAt.continuousWithinAt)
        (fun t _ => hgderiv t)
      have hpos : 0 < b - a := sub_pos.mpr hab
      have hsub : g a - g b =
          -((-Real.sin c * Real.sin c + (1 + Real.cos c) * Real.cos c) * (b - a)) := by
        have h1 : g b - g a =
            (-Real.sin c * Real.sin c + (1 + Real.cos c) * Real.cos c) * (b - a) := by
          rw [hc, div_mul_cancel₀ _ hpos.ne']
        linarith
      rw [hsub, abs_neg, abs_mul, abs_of_pos hpos]
      calc |-Real.sin c * Real.sin c + (1 + Real.cos c) * Real.cos c| * (b - a)
          ≤ 3 * (b - a) := mul_le_mul_of_nonneg_right (hgbound c) hpos.le
        _ = 3 * |a - b| := by rw [abs_sub_comm a b, abs_of_pos hpos]
    intro x y
    rcases le_total x y with h | h
    · rcases eq_or_lt_of_le h with rfl | h'
      · simp
      · exact hlt x y h'
    · rcases eq_or_lt_of_le h with rfl | h'
      · simp
      · calc |g x - g y| = |g y - g x| := abs_sub_comm _ _
          _ ≤ 3 * |y - x| := hlt y x h'
          _ = 3 * |x - y| := by rw [abs_sub_comm y x]
  have hfield : ∀ r : ℝ × ℝ,
      lem4Field N δ r = (r.2, (δ - g r.1 / (N : ℝ) - r.2) / δ) := fun _ => rfl
  have hK : 0 ≤ (3 / (N : ℝ) + 1) / δ :=
    div_nonneg
      (add_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg N)) zero_le_one) hδ.le
  refine ⟨⟨1 + (3 / (N : ℝ) + 1) / δ, by linarith⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro p q
  change dist (lem4Field N δ p) (lem4Field N δ q) ≤
    (1 + (3 / (N : ℝ) + 1) / δ) * dist p q
  have hL : dist (p.2, (δ - g p.1 / (N : ℝ) - p.2) / δ)
        (q.2, (δ - g q.1 / (N : ℝ) - q.2) / δ) =
      max |p.2 - q.2|
        |(δ - g p.1 / (N : ℝ) - p.2) / δ - (δ - g q.1 / (N : ℝ) - q.2) / δ| := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rw [hfield p, hfield q, hL]
  have hd1 : |p.1 - q.1| ≤ dist p q := by
    calc |p.1 - q.1| = dist p.1 q.1 := (Real.dist_eq _ _).symm
      _ ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : |p.2 - q.2| ≤ dist p q := by
    calc |p.2 - q.2| = dist p.2 q.2 := (Real.dist_eq _ _).symm
      _ ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hquot : |g q.1 / (N : ℝ) - g p.1 / (N : ℝ)| ≤ 3 / (N : ℝ) * dist p q := by
    have hNabs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    calc |g q.1 / (N : ℝ) - g p.1 / (N : ℝ)|
        = |(g q.1 - g p.1) / (N : ℝ)| := by rw [sub_div]
      _ = |g q.1 - g p.1| / (N : ℝ) := by rw [abs_div, hNabs]
      _ ≤ 3 * |q.1 - p.1| / (N : ℝ) :=
          div_le_div_of_nonneg_right (hg q.1 p.1) (Nat.cast_nonneg N)
      _ = 3 / (N : ℝ) * |q.1 - p.1| := by ring
      _ ≤ 3 / (N : ℝ) * dist p q := by
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (by norm_num) (Nat.cast_nonneg N))
          calc |q.1 - p.1| = |p.1 - q.1| := abs_sub_comm _ _
            _ ≤ dist p q := hd1
  have h2 : |(δ - g p.1 / (N : ℝ) - p.2) / δ - (δ - g q.1 / (N : ℝ) - q.2) / δ| ≤
      (3 / (N : ℝ) + 1) / δ * dist p q := by
    have hkey : (δ - g p.1 / (N : ℝ) - p.2) / δ - (δ - g q.1 / (N : ℝ) - q.2) / δ =
        ((g q.1 / (N : ℝ) - g p.1 / (N : ℝ)) - (p.2 - q.2)) / δ := by ring
    have hδabs : |δ| = δ := abs_of_pos hδ
    rw [hkey, abs_div, hδabs]
    have hnum : |(g q.1 / (N : ℝ) - g p.1 / (N : ℝ)) - (p.2 - q.2)| ≤
        3 / (N : ℝ) * dist p q + dist p q := by
      calc |(g q.1 / (N : ℝ) - g p.1 / (N : ℝ)) - (p.2 - q.2)|
          ≤ |g q.1 / (N : ℝ) - g p.1 / (N : ℝ)| + |p.2 - q.2| := abs_sub _ _
        _ ≤ 3 / (N : ℝ) * dist p q + dist p q := add_le_add hquot hd2
    calc |(g q.1 / (N : ℝ) - g p.1 / (N : ℝ)) - (p.2 - q.2)| / δ
        ≤ (3 / (N : ℝ) * dist p q + dist p q) / δ :=
          div_le_div_of_nonneg_right hnum hδ.le
      _ = (3 / (N : ℝ) + 1) / δ * dist p q := by ring
  refine max_le ?_ ?_
  · calc |p.2 - q.2| ≤ dist p q := hd2
      _ = 1 * dist p q := (one_mul _).symm
      _ ≤ (1 + (3 / (N : ℝ) + 1) / δ) * dist p q :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  · exact le_trans h2 (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

private lemma lem_4_global_ode_solution_step_pos (K : NNReal) :
    0 < 1 / (8 * ((K : ℝ) + 1)) := by
  have hK : (0 : ℝ) ≤ (K : ℝ) := NNReal.coe_nonneg K
  have hden : 0 < 8 * ((K : ℝ) + 1) := by linarith
  exact div_pos one_pos hden

private lemma lem_4_global_ode_solution_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (K : NNReal) (hF : LipschitzWith K F)
    (h : ℝ) (hh0 : 0 < h) (hh : h ≤ 1 / (8 * ((K : ℝ) + 1)))
    (t₀ : ℝ) (x₀ : E) :
    ∃ f : ℝ → E, f t₀ = x₀ ∧
      ∀ t ∈ Set.Icc (t₀ - h) (t₀ + h), HasDerivAt f (F (f t)) t := by
  let M : ℝ := ‖F x₀‖
  have hM0 : 0 ≤ M := norm_nonneg (F x₀)
  have hK : (0 : ℝ) ≤ (K : ℝ) := NNReal.coe_nonneg K
  have hden : 0 < 8 * ((K : ℝ) + 1) := by linarith
  have hKh : (K : ℝ) * h ≤ 1 / 8 := by
    have h1 : h * (8 * ((K : ℝ) + 1)) ≤ 1 := (le_div_iff₀ hden).mp hh
    have h2 : ((K : ℝ) + 1) * h ≤ 1 / 8 := by
      have h3 : h * (8 * ((K : ℝ) + 1)) = 8 * (((K : ℝ) + 1) * h) := by ring
      linarith
    have h4 : (K : ℝ) * h ≤ ((K : ℝ) + 1) * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh0.le
    linarith
  have ha0 : 0 ≤ 4 * M * h + 1 := by
    have h1 : 0 ≤ 4 * M * h :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM0) hh0.le
    linarith
  have hL0 : 0 ≤ M + (K : ℝ) * (4 * M * h + 1) :=
    add_nonneg hM0 (mul_nonneg hK ha0)
  let a : NNReal := ⟨4 * M * h + 1, ha0⟩
  let L : NNReal := ⟨M + (K : ℝ) * (4 * M * h + 1), hL0⟩
  have ht₀ : t₀ ∈ Set.Icc (t₀ - 2 * h) (t₀ + 2 * h) :=
    ⟨by linarith, by linarith⟩
  have hpL : IsPicardLindelof (fun _ : ℝ => F)
      (⟨t₀, ht₀⟩ : Set.Icc (t₀ - 2 * h) (t₀ + 2 * h)) x₀ a 0 L K := by
    refine ⟨fun _ _ => hF.lipschitzOnWith, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro _ _ x hx
      have hxa : dist x x₀ ≤ 4 * M * h + 1 := Metric.mem_closedBall.mp hx
      have h1 : ‖F x‖ ≤ ‖F x - F x₀‖ + M := by
        have hx1 : F x = (F x - F x₀) + F x₀ :=
          (sub_add_cancel (F x) (F x₀)).symm
        calc ‖F x‖ = ‖(F x - F x₀) + F x₀‖ := congrArg norm hx1
          _ ≤ ‖F x - F x₀‖ + ‖F x₀‖ := norm_add_le _ _
      have h2 : ‖F x - F x₀‖ ≤ (K : ℝ) * (4 * M * h + 1) := by
        rw [← dist_eq_norm]
        calc dist (F x) (F x₀) ≤ (K : ℝ) * dist x x₀ := hF.dist_le_mul x x₀
          _ ≤ (K : ℝ) * (4 * M * h + 1) := mul_le_mul_of_nonneg_left hxa hK
      show ‖F x‖ ≤ M + (K : ℝ) * (4 * M * h + 1)
      linarith
    · have hmax : max (t₀ + 2 * h - t₀) (t₀ - (t₀ - 2 * h)) = 2 * h := by
        have h1 : t₀ + 2 * h - t₀ = 2 * h := by ring
        have h2 : t₀ - (t₀ - 2 * h) = 2 * h := by ring
        rw [h1, h2, max_self]
      have h8 : 8 * (K : ℝ) * M * h ^ 2 ≤ M * h := by
        have h1 : 8 * (K : ℝ) * M * h ^ 2 = 8 * M * h * ((K : ℝ) * h) := by ring
        rw [h1]
        have h8Mh : 0 ≤ 8 * M * h :=
          mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hM0) hh0.le
        calc 8 * M * h * ((K : ℝ) * h) ≤ 8 * M * h * (1 / 8) :=
              mul_le_mul_of_nonneg_left hKh h8Mh
          _ = M * h := by ring
      have hMh : 0 ≤ M * h := mul_nonneg hM0 hh0.le
      have hbound : (M + (K : ℝ) * (4 * M * h + 1)) * (2 * h) ≤ 4 * M * h + 1 := by
        have hexp : (M + (K : ℝ) * (4 * M * h + 1)) * (2 * h) =
            2 * (M * h) + 8 * (K : ℝ) * M * h ^ 2 + 2 * ((K : ℝ) * h) := by ring
        rw [hexp]
        linarith
      have hmain : (L : ℝ) * max (t₀ + 2 * h - t₀) (t₀ - (t₀ - 2 * h)) ≤
          4 * M * h + 1 := by
        calc (L : ℝ) * max (t₀ + 2 * h - t₀) (t₀ - (t₀ - 2 * h))
            = (M + (K : ℝ) * (4 * M * h + 1)) *
                max (t₀ + 2 * h - t₀) (t₀ - (t₀ - 2 * h)) := rfl
          _ = (M + (K : ℝ) * (4 * M * h + 1)) * (2 * h) := by rw [hmax]
          _ ≤ 4 * M * h + 1 := hbound
      refine le_trans hmain ?_
      have hkey : 4 * M * h + 1 = ((a : NNReal) : ℝ) := rfl
      rw [hkey]
      simp [a]
  obtain ⟨α, hα0, hα⟩ := hpL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α, hα0, fun t ht => ?_⟩
  have ht1 : t₀ - h ≤ t := ht.1
  have ht2 : t ≤ t₀ + h := ht.2
  have ht' : t ∈ Set.Icc (t₀ - 2 * h) (t₀ + 2 * h) :=
    ⟨by linarith, by linarith⟩
  have hmem : Set.Icc (t₀ - 2 * h) (t₀ + 2 * h) ∈ nhds t := by
    refine Filter.mem_of_superset (Ioo_mem_nhds ?_ ?_) Set.Ioo_subset_Icc_self
    · linarith
    · linarith
  exact (hα t ht').hasDerivAt hmem

private lemma lem_4_global_ode_solution_extend
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (K : NNReal) (hF : LipschitzWith K F)
    (h : ℝ) (hh0 : 0 < h) (hh : h ≤ 1 / (8 * ((K : ℝ) + 1)))
    (f : ℝ → E) (a b : ℝ) (hab : a < b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (F (f t)) t) :
    ∃ g : ℝ → E, (∀ t ∈ Set.Icc a b, g t = f t) ∧
      (∀ t ∈ Set.Icc (a - h) (b + h), HasDerivAt g (F (g t)) t) := by
  obtain ⟨u, hu0, hu⟩ :=
    lem_4_global_ode_solution_local F K hF h hh0 hh a (f a)
  obtain ⟨v, hv0, hv⟩ :=
    lem_4_global_ode_solution_local F K hF h hh0 hh b (f b)
  let q : ℝ → E := fun t => if t ≤ b then f t else v t
  let p : ℝ → E := fun t => if t < a then u t else f t
  let g : ℝ → E := fun t => if t < a then u t else q t
  have hga : g a = f a := by simp [g, q, hab.le]
  have hgb : g b = f b := by simp [g, q, not_lt_of_gt hab]
  have hqa : q a = f a := by simp [q, hab.le]
  have hpb : p b = f b := by simp [p, not_lt_of_gt hab]
  have hqeq : f =ᶠ[nhds a] q := by
    filter_upwards [Iio_mem_nhds hab] with t ht
    simp [q, ht.le]
  have hpeq : f =ᶠ[nhds b] p := by
    filter_upwards [Ioi_mem_nhds hab] with t ht
    simp [p, not_lt_of_gt ht]
  have hua : HasDerivAt u (F (g a)) a := by
    have h' := hu a ⟨by linarith, by linarith⟩
    simpa [hga, hu0] using h'
  have hqa' : HasDerivAt q (F (g a)) a := by
    have h' := (hf a ⟨le_rfl, hab.le⟩).congr_of_eventuallyEq hqeq.symm
    simpa [hga] using h'
  have hpb' : HasDerivAt p (F (g b)) b := by
    have h' := (hf b ⟨hab.le, le_rfl⟩).congr_of_eventuallyEq hpeq.symm
    simpa [hgb] using h'
  have hvb' : HasDerivAt v (F (g b)) b := by
    have h' := hv b ⟨by linarith, by linarith⟩
    simpa [hgb, hv0] using h'
  have glue : ∀ {c : ℝ} {r p q : ℝ → E} {L : E},
      HasDerivAt p L c → HasDerivAt q L c → p c = r c → q c = r c →
      (∀ t, t < c → r t = p t) → (∀ t, c < t → r t = q t) →
      HasDerivAt r L c := by
    intro c r p q L hp hq hpr hqr hleft hright
    rw [hasDerivAt_iff_tendsto_slope]
    have hp' : Filter.Tendsto (fun t : ℝ => (t - c)⁻¹ • (p t - p c))
        (nhdsWithin c ({c}ᶜ)) (nhds L) :=
      (hasDerivAt_iff_tendsto_slope).mp hp
    have hq' : Filter.Tendsto (fun t : ℝ => (t - c)⁻¹ • (q t - q c))
        (nhdsWithin c ({c}ᶜ)) (nhds L) :=
      (hasDerivAt_iff_tendsto_slope).mp hq
    have hleft' : Filter.Tendsto (fun t : ℝ => (t - c)⁻¹ • (r t - r c))
        (nhdsWithin c (Set.Iio c)) (nhds L) := by
      have heq : (fun t : ℝ => (t - c)⁻¹ • (p t - p c)) =ᶠ[
          nhdsWithin c (Set.Iio c)] (fun t : ℝ => (t - c)⁻¹ • (r t - r c)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [hleft t ht, hpr]
      exact Filter.Tendsto.congr' heq
        (hp'.mono_left (nhdsWithin_mono c fun t ht => ne_of_lt ht))
    have hright' : Filter.Tendsto (fun t : ℝ => (t - c)⁻¹ • (r t - r c))
        (nhdsWithin c (Set.Ioi c)) (nhds L) := by
      have heq : (fun t : ℝ => (t - c)⁻¹ • (q t - q c)) =ᶠ[
          nhdsWithin c (Set.Ioi c)] (fun t : ℝ => (t - c)⁻¹ • (r t - r c)) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [hright t ht, hqr]
      exact Filter.Tendsto.congr' heq
        (hq'.mono_left (nhdsWithin_mono c fun t ht => ne_of_gt ht))
    have hset : ({c}ᶜ : Set ℝ) = Set.Iio c ∪ Set.Ioi c := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
      exact ⟨fun ht => lt_or_gt_of_ne ht, fun ht => ht.elim ne_of_lt ne_of_gt⟩
    have hsplit : nhdsWithin c ({c}ᶜ) =
        nhdsWithin c (Set.Iio c) ⊔ nhdsWithin c (Set.Ioi c) := by
      rw [hset, nhdsWithin_union]
    rw [hsplit]
    exact Filter.tendsto_sup.mpr ⟨hleft', hright'⟩
  have hglue_a : HasDerivAt g (F (g a)) a := by
    refine glue hua hqa' (hu0.trans hga.symm) (hqa.trans hga.symm) ?_ ?_
    · intro t ht
      simp [g, ht]
    · intro t ht
      simp [g, not_lt_of_gt ht]
  have hglue_b : HasDerivAt g (F (g b)) b := by
    refine glue hpb' hvb' (hpb.trans hgb.symm) (hv0.trans hgb.symm) ?_ ?_
    · intro t ht
      by_cases hta : t < a
      · simp [g, p, hta]
      · have htb : t ≤ b := ht.le
        simp [g, p, q, hta, htb]
    · intro t ht
      have hta : ¬ t < a := not_lt_of_gt (hab.trans ht)
      have htb : ¬ t ≤ b := not_le_of_gt ht
      simp [g, q, hta, htb]
  refine ⟨g, ?_, ?_⟩
  · intro t ht
    have hta : ¬ t < a := not_lt_of_ge ht.1
    simp [g, q, hta, ht.2]
  · intro t ht
    rcases lt_trichotomy t a with hta | rfl | hta
    · have hmem : t ∈ Set.Icc (a - h) (a + h) := ⟨ht.1, by linarith⟩
      have heq : g =ᶠ[nhds t] u := by
        filter_upwards [Iio_mem_nhds hta] with s hs
        have hsa : s < a := hs
        simp [g, hsa]
      have hgt : g t = u t := by simp [g, hta]
      have h' := (hu t hmem).congr_of_eventuallyEq heq
      rw [hgt]
      exact h'
    · exact hglue_a
    · rcases lt_trichotomy t b with htb | rfl | htb
      · have hmem : t ∈ Set.Icc a b := ⟨hta.le, htb.le⟩
        have heq : g =ᶠ[nhds t] f := by
          filter_upwards [Ioo_mem_nhds hta htb] with s hs
          have hsa : ¬ s < a := not_lt_of_gt hs.1
          have hsb : s ≤ b := hs.2.le
          simp [g, q, hsa, hsb]
        have hgt : g t = f t := by
          have hta' : ¬ t < a := not_lt_of_gt hta
          have htb' : t ≤ b := htb.le
          simp [g, q, hta', htb']
        have h' := (hf t hmem).congr_of_eventuallyEq heq
        rw [hgt]
        exact h'
      · exact hglue_b
      · have hmem : t ∈ Set.Icc (b - h) (b + h) := ⟨by linarith, ht.2⟩
        have heq : g =ᶠ[nhds t] v := by
          filter_upwards [Ioi_mem_nhds htb] with s hs
          have hsa : ¬ s < a := not_lt_of_gt (hab.trans hs)
          have hsb : ¬ s ≤ b := not_le_of_gt hs
          simp [g, q, hsa, hsb]
        have hgt : g t = v t := by
          have hta' : ¬ t < a := not_lt_of_gt (hab.trans htb)
          have htb' : ¬ t ≤ b := not_le_of_gt htb
          simp [g, q, hta', htb']
        have h' := (hv t hmem).congr_of_eventuallyEq heq
        rw [hgt]
        exact h'

private lemma lem_4_global_ode_solution_tower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (K : NNReal) (hF : LipschitzWith K F)
    (h : ℝ) (hh0 : 0 < h) (hh : h ≤ 1 / (8 * ((K : ℝ) + 1)))
    (z₀ : E) :
    ∃ α : ℕ → ℝ → E,
      (∀ n : ℕ, α n 0 = z₀) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (-((n : ℝ) * h)) ((n : ℝ) * h),
        HasDerivAt (α n) (F (α n t)) t) ∧
      (∀ n : ℕ, ∀ t ∈ Set.Icc (-((n : ℝ) * h)) ((n : ℝ) * h),
        α (n + 1) t = α n t) := by
  obtain ⟨f₀, hf₀0, hf₀⟩ := lem_4_global_ode_solution_local F K hF h hh0 hh 0 z₀
  have hab : ∀ n : ℕ, -(((n + 1 : ℕ) : ℝ) * h) < ((n + 1 : ℕ) : ℝ) * h := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * h :=
      mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hh0
    linarith
  let extFn : ∀ (n : ℕ) (f : ℝ → E),
      (∀ t ∈ Set.Icc (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h),
        HasDerivAt f (F (f t)) t) → ℝ → E :=
    fun n f hf => Classical.choose (lem_4_global_ode_solution_extend F K hF h hh0 hh f
      (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h) (hab n) hf)
  have extFnEq : ∀ (n : ℕ) (f : ℝ → E)
      (hf : ∀ t ∈ Set.Icc (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h),
        HasDerivAt f (F (f t)) t),
      ∀ t ∈ Set.Icc (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h),
        extFn n f hf t = f t :=
    fun n f hf => (Classical.choose_spec (lem_4_global_ode_solution_extend F K hF h hh0 hh f
      (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h) (hab n) hf)).1
  have extFnDeriv : ∀ (n : ℕ) (f : ℝ → E)
      (hf : ∀ t ∈ Set.Icc (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h),
        HasDerivAt f (F (f t)) t),
      ∀ t ∈ Set.Icc (-(((n + 1 : ℕ) : ℝ) * h) - h) (((n + 1 : ℕ) : ℝ) * h + h),
        HasDerivAt (extFn n f hf) (F (extFn n f hf t)) t :=
    fun n f hf => (Classical.choose_spec (lem_4_global_ode_solution_extend F K hF h hh0 hh f
      (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h) (hab n) hf)).2
  have hle : ∀ n : ℕ, (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := by
    intro n
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact mul_le_mul_of_nonneg_right hn hh0.le
  have hmem : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc (-((n : ℝ) * h)) ((n : ℝ) * h) →
      t ∈ Set.Icc (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h) := by
    intro n t ht
    have hn := hle n
    exact ⟨by linarith [ht.1, hn], by linarith [ht.2, hn]⟩
  let M := fun n : ℕ => {a : ℕ → ℝ → E //
      (∀ k, k ≤ n → a k 0 = z₀) ∧
      (∀ k, k ≤ n → ∀ t ∈ Set.Icc (-(((k + 1 : ℕ) : ℝ) * h)) (((k + 1 : ℕ) : ℝ) * h),
        HasDerivAt (a k) (F (a k t)) t) ∧
      (∀ k, k < n → ∀ t ∈ Set.Icc (-(((k + 1 : ℕ) : ℝ) * h)) (((k + 1 : ℕ) : ℝ) * h),
        a (k + 1) t = a k t)}
  let base : M 0 := ⟨fun _ => f₀, by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      exact hf₀0
    · intro k hk t ht
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      have ht' : t ∈ Set.Icc (0 - h) (0 + h) := by
        simp only [Nat.zero_add, Nat.cast_one, one_mul] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact hf₀ t ht'
    · intro k hk
      omega⟩
  let stepFn : ∀ n, M n → M (n + 1) := fun n ih =>
    ⟨fun k => if k ≤ n then ih.1 k else extFn n (ih.1 n) (ih.2.2.1 n le_rfl), by
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        by_cases hkn : k ≤ n
        · simp only [hkn, ↓reduceIte]
          exact ih.2.1 k hkn
        · have hk1 : k = n + 1 := by omega
          subst hk1
          simp only [hkn, ↓reduceIte]
          have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * h :=
            mul_nonneg (Nat.cast_nonneg _) hh0.le
          have h0 : (0 : ℝ) ∈
              Set.Icc (-(((n + 1 : ℕ) : ℝ) * h)) (((n + 1 : ℕ) : ℝ) * h) :=
            ⟨by linarith [hnn], by linarith [hnn]⟩
          rw [extFnEq n (ih.1 n) (ih.2.2.1 n le_rfl) 0 h0]
          exact ih.2.1 n le_rfl
      · intro k hk t ht
        by_cases hkn : k ≤ n
        · simp only [hkn, ↓reduceIte]
          exact ih.2.2.1 k hkn t ht
        · have hk1 : k = n + 1 := by omega
          subst hk1
          simp only [hkn, ↓reduceIte]
          have hcast : ((n + 1 : ℕ) : ℝ) * h + h = ((n + 1 + 1 : ℕ) : ℝ) * h := by
            simp only [Nat.cast_add, Nat.cast_one]
            ring
          have hcastNeg :
              -(((n + 1 : ℕ) : ℝ) * h) - h = -(((n + 1 + 1 : ℕ) : ℝ) * h) := by
            simp only [Nat.cast_add, Nat.cast_one]
            ring
          have ht' : t ∈ Set.Icc (-(((n + 1 : ℕ) : ℝ) * h) - h)
              (((n + 1 : ℕ) : ℝ) * h + h) :=
            ⟨by rw [hcastNeg]; exact ht.1, by rw [hcast]; exact ht.2⟩
          exact extFnDeriv n (ih.1 n) (ih.2.2.1 n le_rfl) t ht'
      · intro k hk t ht
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hklt | hkeq
        · have hk1 : k + 1 ≤ n := by omega
          simp only [hk1, hklt.le, ↓reduceIte]
          exact ih.2.2.2 k hklt t ht
        · have hk2 : ¬ (n + 1 ≤ n) := by omega
          have hk3 : n ≤ n := le_rfl
          rw [hkeq] at ht ⊢
          simp only [hk2, hk3, ↓reduceIte]
          exact extFnEq n (ih.1 n) (ih.2.2.1 n le_rfl) t ht⟩
  let β : ∀ n, M n := @Nat.rec M base stepFn
  have hβ : ∀ (n k : ℕ), k ≤ n → (β (n + 1)).1 k = (β n).1 k := by
    intro n k hk
    have h1 : (β (n + 1)).1 k = if k ≤ n then (β n).1 k else
        extFn n ((β n).1 n) ((β n).2.2.1 n le_rfl) := rfl
    simp only [h1, hk, ↓reduceIte]
  refine ⟨fun n => (β n).1 n, ?_, ?_, ?_⟩
  · intro n
    exact (β n).2.1 n le_rfl
  · intro n t ht
    exact (β n).2.2.1 n le_rfl t (hmem n t ht)
  · intro n t ht
    calc (β (n + 1)).1 (n + 1) t = (β (n + 1)).1 n t :=
          (β (n + 1)).2.2.2 n (Nat.lt_succ_self n) t (hmem n t ht)
      _ = (β n).1 n t := by rw [hβ n n le_rfl]

private lemma lem_4_global_ode_solution_globalize
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (h : ℝ) (hh0 : 0 < h) (α : ℕ → ℝ → E)
    (hα : ∀ n : ℕ, ∀ t ∈ Set.Icc (-((n : ℝ) * h)) ((n : ℝ) * h),
      HasDerivAt (α n) (F (α n t)) t)
    (hagree : ∀ n : ℕ, ∀ t ∈ Set.Icc (-((n : ℝ) * h)) ((n : ℝ) * h),
      α (n + 1) t = α n t) :
    ∃ z : ℝ → E,
      (∀ n : ℕ, ∀ t ∈ Set.Icc (-((n : ℝ) * h)) ((n : ℝ) * h), z t = α n t) ∧
      (∀ t, HasDerivAt z (F (z t)) t) := by
  have _ := hh0
  have _ := hα
  have _ := hagree
  let m : ℝ → ℕ := fun t => Classical.choose (exists_nat_gt (|t| / h))
  have hm : ∀ t : ℝ, |t| / h < (m t : ℝ) := fun t =>
    Classical.choose_spec (exists_nat_gt (|t| / h))
  have hstrict : ∀ t : ℝ, t ∈ Set.Ioo (-((m t : ℝ) * h)) ((m t : ℝ) * h) := by
    intro t
    exact abs_lt.mp ((div_lt_iff₀ hh0).mp (hm t))
  let z : ℝ → E := fun t => α (m t) t
  have hchain : ∀ l k : ℕ, k ≤ l → ∀ t ∈
      Set.Icc (-((k : ℝ) * h)) ((k : ℝ) * h), α l t = α k t := by
    intro l
    induction l with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      intro t _
      rfl
    | succ l ih =>
      intro k hk
      rcases eq_or_lt_of_le hk with rfl | hklt
      · intro t _
        rfl
      · intro t ht
        have hkl : k ≤ l := Nat.lt_succ_iff.mp hklt
        have hmul : (k : ℝ) * h ≤ (l : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) hh0.le
        have htl : t ∈ Set.Icc (-((l : ℝ) * h)) ((l : ℝ) * h) :=
          ⟨by linarith [ht.1, hmul], by linarith [ht.2, hmul]⟩
        exact (hagree l t htl).trans (ih k hkl t ht)
  have hz : ∀ (n : ℕ), ∀ t ∈ Set.Icc (-((n : ℝ) * h)) ((n : ℝ) * h),
      z t = α n t := by
    intro n t ht
    change α (m t) t = α n t
    rcases le_total (m t) n with hmn | hnm
    · exact (hchain n (m t) hmn t ⟨(hstrict t).1.le, (hstrict t).2.le⟩).symm
    · exact hchain (m t) n hnm t ht
  refine ⟨z, hz, fun t => ?_⟩
  have hmem : t ∈ Set.Icc (-((m t : ℝ) * h)) ((m t : ℝ) * h) :=
    ⟨(hstrict t).1.le, (hstrict t).2.le⟩
  have heq : z =ᶠ[nhds t] α (m t) := by
    filter_upwards [Ioo_mem_nhds (hstrict t).1 (hstrict t).2] with s hs
    exact hz (m t) s ⟨hs.1.le, hs.2.le⟩
  have hd := (hα (m t) t hmem).congr_of_eventuallyEq heq
  rw [hz (m t) t hmem]
  exact hd

private lemma lem_4_global_ode_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (K : NNReal) (hF : LipschitzWith K F) (z₀ : E) :
    ∃ z : ℝ → E, z 0 = z₀ ∧ ∀ t, HasDerivAt z (F (z t)) t := by
  let h : ℝ := 1 / (8 * ((K : ℝ) + 1))
  have hh0 : 0 < h := lem_4_global_ode_solution_step_pos K
  have hh : h ≤ 1 / (8 * ((K : ℝ) + 1)) := le_rfl
  obtain ⟨α, hα0, hα, hagree⟩ :=
    lem_4_global_ode_solution_tower F K hF h hh0 hh z₀
  obtain ⟨z, hz, hzd⟩ :=
    lem_4_global_ode_solution_globalize F h hh0 α hα hagree
  refine ⟨z, ?_, hzd⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-(((0 : ℕ) : ℝ) * h)) (((0 : ℕ) : ℝ) * h) := by
    simp only [Set.mem_Icc, Nat.cast_zero, zero_mul, neg_zero]
    exact ⟨le_rfl, le_rfl⟩
  exact (hz 0 (0 : ℝ) h0).trans (hα0 0)

private lemma lem_4_projection_derivatives {N : ℕ} {δ : ℝ}
    {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, HasDerivAt z (lem4Field N δ (z t)) t) :
    (∀ t, HasDerivAt (fun s => (z s).1) ((z t).2) t) ∧
      (∀ t, HasDerivAt (fun s => (z s).2)
        ((δ - (1 + Real.cos ((z t).1)) * Real.sin ((z t).1) / (N : ℝ) -
          (z t).2) / δ) t) := by
  exact ⟨fun t => (hz t).fst, fun t => (hz t).snd⟩

private lemma lem_4_second_order_regularity {N : ℕ} {δ : ℝ}
    (x v : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v
      ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) t) :
    ContDiff ℝ 2 x := by
  have hxd : Differentiable ℝ x := fun t => (hx t).differentiableAt
  have hvd : Differentiable ℝ v := fun t => (hv t).differentiableAt
  have hderivx : deriv x = v := funext fun t => (hx t).deriv
  have hderivv : deriv v = fun t =>
      (δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ :=
    funext fun t => (hv t).deriv
  have hcos : Differentiable ℝ (fun t => Real.cos (x t)) :=
    Real.differentiable_cos.comp hxd
  have hsin : Differentiable ℝ (fun t => Real.sin (x t)) :=
    Real.differentiable_sin.comp hxd
  have hrhs : Differentiable ℝ (fun t =>
      (δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) := by
    have hprod : Differentiable ℝ
        (fun t => (1 + Real.cos (x t)) * Real.sin (x t)) :=
      ((differentiable_const (1 : ℝ)).add hcos).mul hsin
    exact (((differentiable_const δ).sub
      (hprod.div_const (N : ℝ))).sub hvd).div_const δ
  have hv1 : ContDiff ℝ 1 v :=
    contDiff_one_iff_deriv.mpr ⟨hvd, by
      rw [hderivv]
      exact hrhs.continuous⟩
  have hx2 : ContDiff ℝ (1 + 1) x :=
    contDiff_succ_iff_deriv.mpr ⟨hxd, by
      intro h
      simp at h, by
      rw [hderivx]
      exact hv1⟩
  exact hx2

/-- The reduced active second-order equation admits a global solution with
initial angle `π` and initial velocity `δ/2`. -/
theorem active_oscillator_global_solution {N : ℕ} [NeZero N] {δ : ℝ} (hδ : 0 < δ) :
    ∃ x v : ℝ → ℝ, IsActiveSolution N δ x v := by
  have _ : N ≠ 0 := NeZero.ne N
  obtain ⟨K, hK⟩ := lem_4_field_lipschitz N δ hδ
  obtain ⟨z, hz0, hz⟩ :=
    lem_4_global_ode_solution (lem4Field N δ) K hK (Real.pi, δ / 2)
  have hproj := lem_4_projection_derivatives hz
  refine ⟨fun t => (z t).1, fun t => (z t).2, ?_⟩
  unfold IsActiveSolution
  refine ⟨lem_4_second_order_regularity
      (fun t => (z t).1) (fun t => (z t).2) hproj.1 hproj.2,
    hproj.1, hproj.2, ?_, ?_⟩
  · change (z 0).1 = Real.pi
    calc
      (z 0).1 = (Real.pi, δ / 2).1 := congrArg Prod.fst hz0
      _ = Real.pi := rfl
  · change (z 0).2 = δ / 2
    calc
      (z 0).2 = (Real.pi, δ / 2).2 := congrArg Prod.snd hz0
      _ = δ / 2 := rfl

private lemma contDiff_embeddedState {N : ℕ} [NeZero N] {x : ℝ → ℝ}
    (hx : ContDiff ℝ 2 x) : ContDiff ℝ 2 (embeddedState N x) := by
  rw [contDiff_pi]
  intro i
  change ContDiff ℝ 2 (fun t => if i = 0 then x t else Real.pi)
  split_ifs
  · exact hx
  · exact contDiff_const

private lemma deriv_embeddedState_zero {N : ℕ} [NeZero N] {x v : ℝ → ℝ}
    (hxv : ∀ t, HasDerivAt x (v t) t) :
    ∀ t, deriv (fun s => embeddedState N x s 0) t = v t := by
  intro t
  change deriv (fun s => if (0 : Fin N) = 0 then x s else Real.pi) t = v t
  simp only [↓reduceIte]
  exact (hxv t).deriv

private lemma deriv_embeddedState_of_ne {N : ℕ} [NeZero N] {x v : ℝ → ℝ}
    (_hxv : ∀ t, HasDerivAt x (v t) t) {i : Fin N} (hi : i ≠ 0) (t : ℝ) :
    deriv (fun s => embeddedState N x s i) t = 0 := by
  change deriv (fun s => if i = 0 then x s else Real.pi) t = 0
  simp [hi]

private lemma coupling_embeddedState {N : ℕ} [NeZero N] (x : ℝ → ℝ) (t : ℝ) :
    coupling (embeddedState N x t) = (1 + Real.cos (x t)) / (N : ℝ) := by
  unfold coupling
  apply congrArg (fun r : ℝ => r / (N : ℝ))
  rw [Finset.sum_eq_single (0 : Fin N)]
  · change 1 + Real.cos (if (0 : Fin N) = 0 then x t else Real.pi) =
      1 + Real.cos (x t)
    simp
  · intro j _ hj
    change 1 + Real.cos (if j = 0 then x t else Real.pi) = 0
    simp [hj, Real.cos_pi]
  · intro h0
    exact (h0 (Finset.mem_univ (0 : Fin N))).elim

private lemma active_balance {N : ℕ} {δ : ℝ} {x v : ℝ → ℝ}
    (hxv : ∀ t, HasDerivAt x (v t) t)
    (hvv : ∀ t, HasDerivAt v
      ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) t)
    (hx0 : x 0 = Real.pi) (hv0 : v 0 = δ / 2) (t : ℝ) :
    δ * deriv v t + v t =
      δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · have hvzero : ∀ s, HasDerivAt v 0 s := by
      intro s
      simpa using hvv s
    have hvd : Differentiable ℝ v := fun s => (hvzero s).differentiableAt
    have hvconst : ∀ a b, v a = v b :=
      is_const_of_deriv_eq_zero hvd (fun s => (hvzero s).deriv)
    have hvs : ∀ s, v s = 0 := by
      intro s
      rw [hvconst s 0, hv0]
      norm_num
    have hxzero : ∀ s, HasDerivAt x 0 s := by
      intro s
      simpa only [hvs s] using hxv s
    have hxd : Differentiable ℝ x := fun s => (hxzero s).differentiableAt
    have hxconst : ∀ a b, x a = x b :=
      is_const_of_deriv_eq_zero hxd (fun s => (hxzero s).deriv)
    have hxs : x t = Real.pi := by
      rw [hxconst t 0, hx0]
    rw [hvs t, hxs]
    simp [Real.cos_pi, Real.sin_pi]
  · calc
      δ * deriv v t + v t
        = δ * ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) +
            v t := by
          rw [(hvv t).deriv]
      _ = δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) := by
          rw [mul_div_cancel₀ _ hδ]
          ring

/-- Embedding the active solution together with the frozen `π`-oscillators
gives a global solution of the full `N`-oscillator inertial Winfree system. -/
theorem embed_active_solution_with_frozen_oscillators {N : ℕ} [NeZero N] {δ : ℝ} {x v : ℝ → ℝ}
    (h : IsActiveSolution N δ x v) :
    IsGlobalSolution (dilutionSystem N δ) (embeddedState N x) := by
  rcases h with ⟨hx, hxv, hvv, hx0, hv0⟩
  have hcont : ContDiff ℝ 2 (embeddedState N x) := contDiff_embeddedState hx
  have hinit : embeddedState N x 0 = (dilutionSystem N δ).theta0 := by
    funext i
    change (if i = 0 then x 0 else Real.pi) = Real.pi
    split_ifs
    · exact hx0
    · rfl
  have hinitderiv : ∀ i, deriv (fun t => embeddedState N x t i) 0 =
      (dilutionSystem N δ).omega0 i := by
    intro i
    by_cases hi : i = 0
    · subst i
      rw [deriv_embeddedState_zero hxv 0]
      change v 0 = if (0 : Fin N) = 0 then δ / 2 else 0
      simp only [↓reduceIte]
      exact hv0
    · rw [deriv_embeddedState_of_ne hxv hi 0]
      change (0 : ℝ) = if i = 0 then δ / 2 else 0
      simp [hi]
  refine ⟨hcont, hinit, hinitderiv, ?_⟩
  intro t i
  by_cases hi : i = 0
  · subst i
    have hfun : (fun s => deriv (fun u => embeddedState N x u 0) s) = v :=
      funext (deriv_embeddedState_zero hxv)
    rw [hfun, deriv_embeddedState_zero hxv t]
    change δ * deriv v t + v t =
      δ - 1 * coupling (embeddedState N x t) * Real.sin (x t)
    rw [active_balance hxv hvv hx0 hv0 t, coupling_embeddedState x t]
    ring
  · have hfun :
        (fun s => deriv (fun u => embeddedState N x u i) s) =
          fun _ : ℝ => (0 : ℝ) :=
      funext (deriv_embeddedState_of_ne hxv hi)
    rw [hfun, deriv_embeddedState_of_ne hxv hi t]
    change δ * deriv (fun _ : ℝ => (0 : ℝ)) t + 0 =
      (if i = 0 then δ else 0) - 1 * coupling (embeddedState N x t) *
        Real.sin (if i = 0 then x t else Real.pi)
    simp [hi, Real.sin_pi]

/-- Along the embedded solution all passive oscillators stay at `π` and the
coupling average is exactly `(1 + cos x(t))/N`. -/
theorem frozen_oscillators_reduce_coupling {N : ℕ} [NeZero N] (x : ℝ → ℝ) (t : ℝ) :
    (∀ i : Fin N, i ≠ 0 → embeddedState N x t i = Real.pi) ∧
      coupling (embeddedState N x t) = (1 + Real.cos (x t)) / (N : ℝ) := by
  refine ⟨fun i hi => ?_, coupling_embeddedState x t⟩
  change (if i = 0 then x t else Real.pi) = Real.pi
  simp only [hi, ↓reduceIte]

/-- The elementary trigonometric bound `(1 + cos x) sin x ≤ 2`. -/
theorem winfree_factor_upper_bound (x : ℝ) : (1 + Real.cos x) * Real.sin x ≤ 2 := by
  have hpos : 0 ≤ 1 + Real.cos x := by
    linarith [Real.neg_one_le_cos x]
  by_cases h : 0 ≤ Real.sin x
  · have hcos : 1 + Real.cos x ≤ 2 := by
      linarith [Real.cos_le_one x]
    calc
      (1 + Real.cos x) * Real.sin x ≤ 2 * 1 :=
        mul_le_mul hcos (Real.sin_le_one x) h (by norm_num)
      _ = 2 := mul_one 2
  · have hsin : Real.sin x ≤ 0 := le_of_not_ge h
    have hnonpos : (1 + Real.cos x) * Real.sin x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hpos hsin
    exact hnonpos.trans (by norm_num)

/-- If `L > 0` and `m v' + v ≥ L` on `[0, ∞)` with `v(0) = v₀ > 0`, then
`v(t) ≥ L + (v₀ − L) exp(−t/m) > 0` for every `t ≥ 0`. -/
theorem active_velocity_positive_lower_bound {m L v0 : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hv0 : 0 < v0) (d : ActiveVelocityData m L v0) :
    ∀ t, 0 ≤ t → L + (v0 - L) * Real.exp (-t / m) ≤ d.v t ∧ 0 < d.v t := by
  rcases d with ⟨v, dv, hderiv, hode, hinit⟩
  have hderiv_eq : ∀ s, deriv v s = dv s := fun s => (hderiv s).deriv
  have hvderiv : ∀ s, HasDerivAt v (deriv v s) s := by
    intro s
    rw [hderiv_eq s]
    exact hderiv s
  have hbal : ∀ s, 0 ≤ s → 0 ≤ m * deriv v s + v s - L := by
    intro s hs
    rw [hderiv_eq s]
    linarith [hode s hs]
  let F : ℝ → ℝ := fun s =>
    Real.exp (s / m) * (v s - L) - (v0 - L)
  have hFderiv : ∀ s, HasDerivAt F
      (Real.exp (s / m) * (1 / m) * (v s - L) +
        Real.exp (s / m) * deriv v s) s := by
    intro s
    have hlin : HasDerivAt (fun r : ℝ => r / m) (1 / m) s :=
      (hasDerivAt_id s).div_const m
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (r / m))
        (Real.exp (s / m) * (1 / m)) s := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (s / m)).comp s hlin
    have hvsub : HasDerivAt (fun r : ℝ => v r - L) (deriv v s) s :=
      (hvderiv s).sub_const L
    simpa [F] using (hexp.mul hvsub).sub_const (v0 - L)
  have hcancel : (1 / m) * m = 1 := by
    rw [one_div]
    exact inv_mul_cancel₀ hm.ne'
  have hFderiv_eq : ∀ s,
      Real.exp (s / m) * (1 / m) * (v s - L) +
        Real.exp (s / m) * deriv v s =
      Real.exp (s / m) * (1 / m) * (m * deriv v s + v s - L) := by
    intro s
    calc
      Real.exp (s / m) * (1 / m) * (v s - L) +
          Real.exp (s / m) * deriv v s
        = Real.exp (s / m) * (1 / m) * (v s - L) +
            Real.exp (s / m) * ((1 / m) * m) * deriv v s := by
          rw [hcancel]
          ring
      _ = Real.exp (s / m) * (1 / m) * (v s - L) +
            Real.exp (s / m) * (1 / m) * (m * deriv v s) := by
          ring
      _ = Real.exp (s / m) * (1 / m) * (m * deriv v s + v s - L) := by
          ring
  have hFderiv_nonneg : ∀ s, 0 ≤ s →
      0 ≤ Real.exp (s / m) * (1 / m) * (v s - L) +
        Real.exp (s / m) * deriv v s := by
    intro s hs
    rw [hFderiv_eq s]
    exact mul_nonneg
      (mul_nonneg (Real.exp_pos (s / m)).le (div_nonneg zero_le_one hm.le))
      (hbal s hs)
  intro t ht
  change L + (v0 - L) * Real.exp (-t / m) ≤ v t ∧ 0 < v t
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [hinit]
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
    exact ⟨by linarith, hv0⟩
  · have hcont : ContinuousOn F (Set.Icc 0 t) :=
      fun s _ => (hFderiv s).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope F
        (fun s => Real.exp (s / m) * (1 / m) * (v s - L) +
          Real.exp (s / m) * deriv v s)
        ht hcont (fun s _ => hFderiv s)
    have hquot : 0 ≤ (F t - F 0) / (t - 0) := by
      linarith [hFderiv_nonneg c hc.1.le, hslope]
    have hnum : 0 ≤ F t - F 0 := by
      rcases div_nonneg_iff.mp hquot with h | h
      · exact h.1
      · linarith [h.2, ht]
    have hF0 : F 0 = 0 := by
      simp [F, hinit]
    have hFt : 0 ≤ F t := by
      rw [hF0, sub_zero] at hnum
      exact hnum
    have hexp_prod : Real.exp (-t / m) * Real.exp (t / m) = 1 := by
      rw [← Real.exp_add]
      have hzero : -t / m + t / m = 0 := by ring
      rw [hzero, Real.exp_zero]
    have hcalc :
        (v t - L) - (v0 - L) * Real.exp (-t / m) =
          Real.exp (-t / m) * F t := by
      calc
        (v t - L) - (v0 - L) * Real.exp (-t / m) =
            Real.exp (-t / m) * Real.exp (t / m) * (v t - L) -
              (v0 - L) * Real.exp (-t / m) := by
          rw [hexp_prod]
          ring
        _ = Real.exp (-t / m) *
              (Real.exp (t / m) * (v t - L) - (v0 - L)) := by
          ring
        _ = Real.exp (-t / m) * F t := rfl
    have hnonneg :
        0 ≤ (v t - L) - (v0 - L) * Real.exp (-t / m) := by
      rw [hcalc]
      exact mul_nonneg (Real.exp_pos (-t / m)).le hFt
    have hbound : L + (v0 - L) * Real.exp (-t / m) ≤ v t := by
      linarith
    have hexp_le : Real.exp (-t / m) ≤ 1 := by
      calc
        Real.exp (-t / m) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hm.le)
        _ = 1 := Real.exp_zero
    have hpositive :
        0 < L + (v0 - L) * Real.exp (-t / m) := by
      have hLterm : 0 ≤ L * (1 - Real.exp (-t / m)) :=
        mul_nonneg hL.le (sub_nonneg.mpr hexp_le)
      have hvterm : 0 < v0 * Real.exp (-t / m) :=
        mul_pos hv0 (Real.exp_pos (-t / m))
      have hdecomp :
          L + (v0 - L) * Real.exp (-t / m) =
            L * (1 - Real.exp (-t / m)) + v0 * Real.exp (-t / m) := by
        ring
      rw [hdecomp]
      exact add_pos_of_nonneg_of_pos hLterm hvterm
    exact ⟨hbound, lt_of_lt_of_le hpositive hbound⟩

private lemma active_angle_linear_lower_bound {x v : ℝ → ℝ} {ε : ℝ} (_hε : 0 < ε)
    (hd : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, 0 ≤ t → ε ≤ v t) :
    ∀ t, 0 ≤ t → x 0 + ε * t ≤ x t := by
  have hderiv : ∀ t, HasDerivAt (fun s => x s - ε * s) (v t - ε) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => ε * s) ε t := by
      simpa using (hasDerivAt_id t).const_mul ε
    exact (hd t).sub hlin
  have hdiff : Differentiable ℝ (fun s => x s - ε * s) :=
    fun t => (hderiv t).differentiableAt
  have hmono : MonotoneOn (fun s => x s - ε * s) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht => by
        rw [interior_Ici] at ht
        rw [(hderiv t).deriv]
        linarith [hv t (Set.mem_Ioi.mp ht).le]
  intro t ht
  have h : x 0 - ε * 0 ≤ x t - ε * t :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  linarith

/-- A differentiable angle whose derivative admits a uniform positive lower
bound tends to `+∞`, and hence has no finite limit. -/
theorem active_angle_tends_to_infinity {x v : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hd : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, 0 ≤ t → ε ≤ v t) :
    Filter.Tendsto x Filter.atTop Filter.atTop ∧
      ∀ L : ℝ, ¬ Filter.Tendsto x Filter.atTop (nhds L) := by
  have hbound : ∀ t, 0 ≤ t → x 0 + ε * t ≤ x t :=
    active_angle_linear_lower_bound hε hd hv
  have hx : Filter.Tendsto x Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 ((b - x 0) / ε), fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left 0 ((b - x 0) / ε)) ht
    have hq : (b - x 0) / ε ≤ t :=
      le_trans (le_max_right 0 ((b - x 0) / ε)) ht
    have hmul : b - x 0 ≤ t * ε := (div_le_iff₀ hε).mp hq
    calc
      b = x 0 + (b - x 0) := by ring
      _ ≤ x 0 + t * ε := by linarith
      _ = x 0 + ε * t := by ring
      _ ≤ x t := hbound t ht0
  refine ⟨hx, ?_⟩
  intro L hL
  have hge : ∀ᶠ t in Filter.atTop, L + 1 ≤ x t := by
    rcases (Filter.tendsto_atTop_atTop.mp hx) (L + 1) with ⟨i, hi⟩
    filter_upwards [Filter.eventually_ge_atTop i] with t ht
    exact hi t ht
  have hlt : ∀ᶠ t in Filter.atTop, x t < L + 1 :=
    hL (Iio_mem_nhds (by linarith))
  rcases (hge.and hlt).exists with ⟨t, ht⟩
  linarith [ht.1, ht.2]

private lemma nonneg_of_mul_nonneg_of_pos {E y : ℝ} (hE : 0 < E) (h : 0 ≤ E * y) : 0 ≤ y := by
  by_contra hy
  linarith [mul_neg_of_pos_of_neg hE (not_le.mp hy)]

private lemma active_velocity_floor {N : ℕ} {δ : ℝ} {x v : ℝ → ℝ}
    (hδ : 0 < δ) (hNpos : 0 < (N : ℝ))
    (hvv : ∀ t, HasDerivAt v
      ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) t)
    (hv0 : v 0 = δ / 2) :
    ∀ t, 0 ≤ t → min (δ - 2 / (N : ℝ)) (δ / 2) ≤ v t := by
  set ε : ℝ := min (δ - 2 / (N : ℝ)) (δ / 2)
  have hεL : ε ≤ δ - 2 / (N : ℝ) := min_le_left (δ - 2 / (N : ℝ)) (δ / 2)
  have hεhalf : ε ≤ δ / 2 := min_le_right (δ - 2 / (N : ℝ)) (δ / 2)
  have hφ : ∀ t, HasDerivAt (fun s => Real.exp (s / δ) * (v s - ε))
      (Real.exp (t / δ) * (1 / δ) * (v t - ε) +
        Real.exp (t / δ) *
          ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s / δ)) (Real.exp (t / δ) * (1 / δ)) t :=
      ((hasDerivAt_id t).div_const δ).exp
    exact hexp.mul ((hvv t).sub_const ε)
  have hnn : ∀ t, 0 ≤ Real.exp (t / δ) * (1 / δ) * (v t - ε) +
      Real.exp (t / δ) *
        ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) := by
    intro t
    have hb : (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) ≤ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (winfree_factor_upper_bound (x t)) hNpos.le
    have hnum : 0 ≤ δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - ε := by linarith
    have heq : Real.exp (t / δ) * (1 / δ) * (v t - ε) +
        Real.exp (t / δ) *
          ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) =
        Real.exp (t / δ) *
          ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - ε) / δ) := by
      ring
    rw [heq]
    exact mul_nonneg (Real.exp_nonneg _) (div_nonneg hnum hδ.le)
  have hdiff : Differentiable ℝ (fun s => Real.exp (s / δ) * (v s - ε)) :=
    fun t => (hφ t).differentiableAt
  have hmono : MonotoneOn (fun s => Real.exp (s / δ) * (v s - ε)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t _ => by
        rw [(hφ t).deriv]
        exact hnn t
  intro t ht
  have h1 : Real.exp (0 / δ) * (v 0 - ε) ≤ Real.exp (t / δ) * (v t - ε) :=
    hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [zero_div, Real.exp_zero, one_mul, hv0] at h1
  have h2 : 0 ≤ Real.exp (t / δ) * (v t - ε) := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_of_pos (Real.exp_pos _) h2)

/-- Refutation of the weak conjecture: no positive absolute constants
`a, b, c` can force oscillator death for all admissible data satisfying the
three normalized bounds. -/
theorem no_uniform_synchronization_thresholds : ¬ inertialWinfreeClaim := by
  rintro ⟨a, b, c, ha, hb, hc, hclaim⟩
  obtain ⟨δ, N, hδ0, hδlt, hN0, hN2⟩ := exists_rational_dilution_parameters a b c ha hb hc
  have hδ0' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNne : NeZero N := ⟨hN0.ne'⟩
  have hbounds : NormalizedBounds (dilutionSystem N (δ : ℝ)) a b c :=
    dilution_witness_hypotheses hδ0' hδlt
  obtain ⟨x, v, hsol⟩ := active_oscillator_global_solution (N := N) (δ := (δ : ℝ)) hδ0'
  have hglob : IsGlobalSolution (dilutionSystem N (δ : ℝ)) (embeddedState N x) :=
    embed_active_solution_with_frozen_oscillators hsol
  have hdeath : OscillatorDeath (embeddedState N x) :=
    @hclaim N hNne (dilutionSystem N (δ : ℝ)) (embeddedState N x) hbounds hglob
  unfold OscillatorDeath at hdeath
  rcases hdeath with ⟨hlim, _⟩
  rcases hsol with ⟨_, hxv, hvv, _, hv0⟩
  have hfloor : ∀ t, 0 ≤ t → min ((δ : ℝ) - 2 / (N : ℝ)) ((δ : ℝ) / 2) ≤ v t :=
    active_velocity_floor hδ0' hNpos hvv hv0
  have hε : 0 < min ((δ : ℝ) - 2 / (N : ℝ)) ((δ : ℝ) / 2) :=
    lt_min (by linarith) (by linarith)
  obtain ⟨_, hnolim⟩ := active_angle_tends_to_infinity hε hxv hfloor
  obtain ⟨L, hL⟩ := hlim (0 : Fin N)
  have hL' : Filter.Tendsto (fun t => if (0 : Fin N) = 0 then x t else Real.pi)
      Filter.atTop (nhds L) := hL
  simp only [↓reduceIte] at hL'
  exact hnolim L hL'

/-- Non-vacuity of the data structure and of the admissibility restriction:
the concrete verified witness data (`κ = 1`, `m = 1/11`, all initial angles
`π`, active forcing `1/11`, active initial velocity `1/22`, all passive
forcings and initial velocities equal to `0`) are realizable on any positive
number of oscillators, including the verified instance `N = 23`. -/
theorem nonvacuity_witness (N : ℕ) [NeZero N] :
    ∃ sys : InertialWinfreeData N,
      IsAdmissible sys ∧
        sys.kappa = 1 ∧ sys.mass = 1 / 11 ∧
        sys.theta0 = (fun _ => Real.pi) ∧
        sys.forcing 0 = 1 / 11 ∧ sys.omega0 0 = 1 / 22 ∧
        (∀ i : Fin N, i ≠ 0 → sys.forcing i = 0 ∧ sys.omega0 i = 0) := by
  refine ⟨{ kappa := 1
            mass := 1 / 11
            forcing := fun i => if i = 0 then 1 / 11 else 0
            theta0 := fun _ => Real.pi
            omega0 := fun i => if i = 0 then 1 / 22 else 0 },
          ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · show 0 ≤ (1 / 11 : ℝ) ∧ 0 ≤ (1 : ℝ)
    exact ⟨by norm_num, by norm_num⟩
  · show (if (0 : Fin N) = 0 then (1 / 11 : ℝ) else 0) = 1 / 11
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · show (if (0 : Fin N) = 0 then (1 / 22 : ℝ) else 0) = 1 / 22
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro i hi
    constructor
    · show (if i = 0 then (1 / 11 : ℝ) else 0) = 0
      split_ifs with h
      · exact absurd h hi
      · rfl
    · show (if i = 0 then (1 / 22 : ℝ) else 0) = 0
      split_ifs with h
      · exact absurd h hi
      · rfl

end Paper
