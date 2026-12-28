module

public import Paper.Main
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace GoogleVerbatim

open Filter Set Topology
/-- The partial order parameter $R_{\mathcal{B}}(\Theta) = \frac{1}{N}\sum_{j \in \mathcal{B}}
(1 + \cos \theta_j)$ associated with a subset $\mathcal{B} \subseteq \mathrm{Fin}\, N$. -/
noncomputable def partialOrderParam {N : ℕ} (ℬ : Finset (Fin N)) (θ : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j ∈ ℬ, (1 + Real.cos (θ j))
/-- The full Winfree order parameter $R(\Theta) = \frac{1}{N}\sum_{j=1}^N (1 + \cos \theta_j)$. -/
noncomputable def orderParam {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  partialOrderParam Finset.univ θ
/-- The Winfree mean-field vector field $F_i(\Theta) = \nu_i - \kappa R(\Theta)\sin \theta_i$. -/
noncomputable def winfreeField {N : ℕ} (ν : Fin N → ℝ) (κ : ℝ) (θ : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i ↦ ν i - κ * orderParam θ * Real.sin (θ i)
/-- Predicate asserting that `θ : ℝ → Fin N → ℝ` is a global solution on `ℝ` to the second-order
inertial Winfree system $m\ddot{\theta}_i + \dot{\theta}_i = \nu_i - \kappa R(\Theta)\sin\theta_i$
with initial data $(\theta(0), \dot{\theta}(0)) = (\theta_0, \omega_0)$. -/
def IsInertialWinfreeSol {N : ℕ} (ν : Fin N → ℝ) (κ m : ℝ) (θ₀ ω₀ : Fin N → ℝ)
    (θ : ℝ → Fin N → ℝ) : Prop :=
  θ 0 = θ₀ ∧ deriv θ 0 = ω₀ ∧
    ∀ t : ℝ, HasDerivAt θ (deriv θ t) t ∧
      HasDerivAt (deriv θ) (m⁻¹ • (winfreeField ν κ (θ t) - deriv θ t)) t
/-- **Asymptotic oscillator death**: every oscillator phase $\theta_i(t)$ converges to a finite
limit $\theta_i^\infty$ and every instantaneous frequency $\dot{\theta}_i(t)$ converges to $0$ as
$t \to +\infty$. -/
def HasOscillatorDeath {N : ℕ} (θ : ℝ → Fin N → ℝ) : Prop :=
  ∃ θInf : Fin N → ℝ, ∀ i : Fin N,
    Tendsto (fun t ↦ θ t i) atTop (𝓝 (θInf i)) ∧
      Tendsto (fun t ↦ deriv θ t i) atTop (𝓝 0)
/-- Critical coupling strength $\kappa_c(\mathcal{V}) := \inf\{\kappa \ge 0 \mid \exists
\Theta^\infty \in \mathbb{R}^N, F_{\mathcal{V},\kappa}(\Theta^\infty) = 0\}$ above which
phase-locked equilibria exist for the first-order Winfree model. -/
noncomputable def criticalCouplingStrength {N : ℕ} (ν : Fin N → ℝ) : ℝ :=
  sInf {κ : ℝ | 0 ≤ κ ∧ ∃ θInf : Fin N → ℝ, ∀ i : Fin N, winfreeField ν κ θInf i = 0}
/-- The refined Lyapunov conjecture from the reference paper. -/
def RefinedLyapunovConjecture : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (ν : Fin N → ℝ) (κ m lam : ℝ),
    criticalCouplingStrength ν < κ → 0 < m → 0 < lam →
    ∃ (C₁ C₂ : ℝ) (L : (Fin N → ℝ) → (Fin N → ℝ) → ℝ),
      0 < C₁ ∧ 0 < C₂ ∧
      ContDiff ℝ 1 (Function.uncurry L) ∧
      (∀ (θ p : Fin N → ℝ) (i : Fin N),
        L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p) ∧
      ∀ (θ₀ ω₀ : Fin N → ℝ) (θ : ℝ → Fin N → ℝ),
        ‖ω₀‖ + ‖ν‖ + 2 * κ ≤ lam →
        IsInertialWinfreeSol ν κ m θ₀ ω₀ θ →
        ∀ t ≥ 0, ∃ dL : ℝ,
          HasDerivAt (fun s : ℝ ↦ L (θ s) (deriv θ s)) dL t ∧
          -C₁ * ‖deriv θ t‖ ^ 2 ≤ dL ∧ dL ≤ -C₂ * ‖deriv θ t‖ ^ 2
/-- **$R_0$-independent pathwise synchronization conjecture**:
There exist absolute constants $a, b, c > 0$ (independent of $N$, $\mathcal{V}$, $\kappa$, $m$,
and initial data) such that whenever $N > 0$, $\kappa > 0$, $m > 0$, and
$$
\frac{\|\mathcal{V}\|_\infty}{\kappa} < a,\qquad
m \kappa < b,\qquad
\frac{\|\Omega^0\|_\infty}{\kappa} < c,
$$
every solution $\Theta(t)$ to the inertial Winfree system exhibits oscillator death
(`HasOscillatorDeath θ`). -/
def UniformPathwiseSyncConjecture : Prop :=
  ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    ∀ (N : ℕ), 0 < N → ∀ (ν θ₀ ω₀ : Fin N → ℝ) (κ m : ℝ) (θ : ℝ → Fin N → ℝ),
      0 < κ → 0 < m →
      ‖ν‖ / κ < a →
      m * κ < b →
      ‖ω₀‖ / κ < c →
      IsInertialWinfreeSol ν κ m θ₀ ω₀ θ →
      HasOscillatorDeath θ
/-- **Large inertia and large initial velocity synchronization conjecture**:
For every $N > 0$, intrinsic velocities $\mathcal{V} \in \mathbb{R}^N$, coupling strength
$\kappa \ge \kappa_c(\mathcal{V})$ with $\kappa \ge 0$, any initial data
$(\Theta^0, \Omega^0) \in \mathbb{R}^N \times \mathbb{R}^N$, and any positive inertia $m > 0$,
the solution $\Theta(t)$ to the inertial Winfree system exhibits oscillator death
(`HasOscillatorDeath θ`). -/
def LargeInertiaGlobalSyncConjecture : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (ν θ₀ ω₀ : Fin N → ℝ) (κ m : ℝ) (θ : ℝ → Fin N → ℝ),
    0 ≤ κ → criticalCouplingStrength ν ≤ κ → 0 < m →
    IsInertialWinfreeSol ν κ m θ₀ ω₀ θ →
    HasOscillatorDeath θ
/-- The dilution forcing with one active oscillator. -/
noncomputable def dilutionNu (N : ℕ) (δ : ℝ) : Fin N → ℝ :=
  fun i => if i.val = 0 then δ else 0

/-- The dilution initial angle vector, with every oscillator at `π`. -/
noncomputable def dilutionTheta0 (N : ℕ) : Fin N → ℝ :=
  fun _ => Real.pi
/-- The dilution initial velocity with one active oscillator. -/
noncomputable def dilutionOmega0 (N : ℕ) (δ : ℝ) : Fin N → ℝ :=
  fun i => if i.val = 0 then δ / 2 else 0

/-- The full upstream order parameter agrees with the local `Paper.coupling` definition. -/
theorem orderParam_eq_coupling {N : ℕ} (θ : Fin N → ℝ) :
    orderParam θ = Paper.coupling θ := by
  unfold orderParam partialOrderParam Paper.coupling
  ring

/-- Restricting the partial order parameter to all oscillators is definitionally the full order
parameter. -/
theorem partialOrderParam_univ {N : ℕ} (θ : Fin N → ℝ) :
    partialOrderParam Finset.univ θ = orderParam θ :=
  rfl
/-- The `Pi` sup norm of the dilution forcing is exactly `δ`. -/
theorem norm_dilutionNu (N : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ) :
    ‖dilutionNu N δ‖ = δ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg hδ.le).mpr ?_
    intro i
    change |if i.val = 0 then δ else 0| ≤ δ
    split_ifs
    · exact (abs_of_pos hδ).le
    · simpa using hδ.le
  · have h0 := norm_le_pi_norm (dilutionNu N δ) (0 : Fin N)
    simpa [dilutionNu, abs_of_pos hδ] using h0
/-- The `Pi` sup norm of the dilution initial velocity is exactly `δ / 2`. -/
theorem norm_dilutionOmega0 (N : ℕ) [NeZero N] {δ : ℝ} (hδ : 0 < δ) :
    ‖dilutionOmega0 N δ‖ = δ / 2 := by
  have hhalf : 0 < δ / 2 := by positivity
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg hhalf.le]
    intro i
    change |if i.val = 0 then δ / 2 else 0| ≤ δ / 2
    split_ifs
    · exact (abs_of_pos hhalf).le
    · rw [abs_zero]
      exact hhalf.le
  · have h0 := norm_le_pi_norm (dilutionOmega0 N δ) (0 : Fin N)
    change |δ / 2| ≤ ‖dilutionOmega0 N δ‖ at h0
    rw [abs_of_pos hhalf] at h0
    exact h0
/-- The upstream order parameter of an embedded active state reduces to the local frozen-oscillator
formula. -/
theorem orderParam_embeddedState (N : ℕ) [NeZero N] (x : ℝ → ℝ) (t : ℝ) :
    orderParam (Paper.embeddedState N x t) = (1 + Real.cos (x t)) / (N : ℝ) := by
  rw [orderParam_eq_coupling]
  exact (Paper.frozen_oscillators_reduce_coupling (N := N) x t).2

/-- The upstream Winfree field on an embedded active state is zero on frozen oscillators and
reduces to the active forcing term on oscillator `0`. -/
theorem winfreeField_embeddedState (N : ℕ) [NeZero N] (δ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    winfreeField (dilutionNu N δ) 1 (Paper.embeddedState N x t) =
      fun i => if i = 0 then
        δ - ((1 + Real.cos (x t)) / (N : ℝ)) * Real.sin (x t)
      else 0 := by
  funext i
  unfold winfreeField
  rw [orderParam_embeddedState]
  by_cases hi : i = 0
  · subst hi
    simp [dilutionNu, Paper.embeddedState]
  · simp [dilutionNu, Paper.embeddedState, hi]

private theorem hasDerivAt_embeddedState {N : ℕ} [NeZero N] {x v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (t : ℝ) :
    HasDerivAt (Paper.embeddedState N x) (fun i => if i = 0 then v t else 0) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = 0
  · subst hi
    simpa [Paper.embeddedState] using hx t
  · simpa [Paper.embeddedState, hi] using hasDerivAt_const t Real.pi

/-- The derivative of the embedded state is active only on coordinate `0`. -/
theorem deriv_embeddedState {N : ℕ} [NeZero N] {x v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (t : ℝ) :
    deriv (Paper.embeddedState N x) t = fun i => if i = 0 then v t else 0 :=
  (hasDerivAt_embeddedState hx t).deriv
/-- Coordinatewise and `Pi`-valued derivatives agree for an embedded active state. -/
theorem deriv_embeddedState_apply {N : ℕ} [NeZero N] {x v : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (t : ℝ) (i : Fin N) :
    deriv (fun s => Paper.embeddedState N x s i) t =
      deriv (Paper.embeddedState N x) t i := by
  rw [deriv_embeddedState hx]
  by_cases hi : i = 0
  · subst hi
    simpa [Paper.embeddedState] using (hx t).deriv
  · simp [Paper.embeddedState, hi]

/-- The upstream oscillator-death predicate is equivalent to the local predicate on embedded
active solutions. -/
theorem oscillatorDeath_embeddedState_iff {N : ℕ} [NeZero N] {δ : ℝ} {x v : ℝ → ℝ}
    (hsol : Paper.IsActiveSolution N δ x v) :
    Paper.OscillatorDeath (Paper.embeddedState N x) ↔
      HasOscillatorDeath (Paper.embeddedState N x) := by
  rcases hsol with ⟨_, hxv, _, _, _⟩
  constructor
  · rintro ⟨hangle, hvel⟩
    let θInf : Fin N → ℝ := fun i => Classical.choose (hangle i)
    have hθInf : ∀ i, Tendsto (fun t => Paper.embeddedState N x t i) atTop
        (𝓝 (θInf i)) := fun i => Classical.choose_spec (hangle i)
    refine ⟨θInf, fun i => ⟨hθInf i, ?_⟩⟩
    simpa only [← deriv_embeddedState_apply hxv] using hvel i
  · rintro ⟨θInf, hdeath⟩
    refine ⟨fun i => ⟨θInf i, (hdeath i).1⟩, fun i => ?_⟩
    simpa only [deriv_embeddedState_apply hxv] using (hdeath i).2
/-- Every local active solution embeds into an upstream inertial Winfree solution for the
dilution data. -/
theorem isInertialWinfreeSol_embeddedState {N : ℕ} [NeZero N] {δ : ℝ} {x v : ℝ → ℝ}
    (hδ : 0 < δ) (hsol : Paper.IsActiveSolution N δ x v) :
    IsInertialWinfreeSol (dilutionNu N δ) 1 δ (dilutionTheta0 N) (dilutionOmega0 N δ)
      (Paper.embeddedState N x) := by
  rcases hsol with ⟨_, hxv, hvv, hx0, hv0⟩
  have hderiv : ∀ t, deriv (Paper.embeddedState N x) t =
      fun i => if i = 0 then v t else 0 := deriv_embeddedState hxv
  have hθ0 : Paper.embeddedState N x 0 = dilutionTheta0 N := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [Paper.embeddedState, dilutionTheta0, hx0]
    · simp [Paper.embeddedState, dilutionTheta0, hi]
  have hω0 : deriv (Paper.embeddedState N x) 0 = dilutionOmega0 N δ := by
    rw [hderiv 0]
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [dilutionOmega0, hv0]
    · simp [dilutionOmega0, hi]
  refine ⟨hθ0, hω0, fun t => ?_⟩
  constructor
  · rw [hderiv t]
    exact hasDerivAt_embeddedState hxv t
  · have htarget :
        δ⁻¹ • (winfreeField (dilutionNu N δ) 1 (Paper.embeddedState N x t) -
            deriv (Paper.embeddedState N x) t) =
          fun i => if i = 0 then
            (δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ
          else 0 := by
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, winfreeField_embeddedState,
        hderiv t]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        rw [div_eq_mul_inv]
        calc
          δ⁻¹ * (δ - (1 + Real.cos (x t)) / (N : ℝ) * Real.sin (x t) - v t) =
              δ⁻¹ * δ - δ⁻¹ * ((1 + Real.cos (x t)) / (N : ℝ)) * Real.sin (x t) -
                δ⁻¹ * v t := by ring
          _ = 1 - δ⁻¹ * ((1 + Real.cos (x t)) / (N : ℝ)) * Real.sin (x t) -
                δ⁻¹ * v t := by rw [inv_mul_cancel₀ hδ.ne']
          _ = δ * δ⁻¹ - δ⁻¹ * ((1 + Real.cos (x t)) / (N : ℝ)) * Real.sin (x t) -
                δ⁻¹ * v t := by rw [mul_inv_cancel₀ hδ.ne']
          _ = (δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) * δ⁻¹ := by
            ring
      · simp [hi]
    rw [htarget]
    have hderivFun : deriv (Paper.embeddedState N x) =
        fun s i => if i = 0 then v s else 0 := by
      funext s
      exact hderiv s
    rw [hderivFun]
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = 0
    · simpa only [hi, ↓reduceIte] using hvv t
    · simpa only [hi, ↓reduceIte] using hasDerivAt_const t (0 : ℝ)

/-- A general positive velocity floor for the reduced active oscillator. -/
theorem active_velocity_floor {N : ℕ} {δ : ℝ} {x v : ℝ → ℝ}
    (hδ : 0 < δ) (hNpos : 0 < (N : ℝ))
    (hvv : ∀ t, HasDerivAt v
      ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) t)
    (hv0 : v 0 = δ / 2) :
    ∀ t, 0 ≤ t → min (δ - 2 / (N : ℝ)) (δ / 2) ≤ v t := by
  set ε : ℝ := min (δ - 2 / (N : ℝ)) (δ / 2)
  have hεL : ε ≤ δ - 2 / (N : ℝ) := min_le_left _ _
  have hεhalf : ε ≤ δ / 2 := min_le_right _ _
  have hφ : ∀ t, HasDerivAt (fun s => Real.exp (s / δ) * (v s - ε))
      (Real.exp (t / δ) * (1 / δ) * (v t - ε) +
        Real.exp (t / δ) *
          ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ)) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (s / δ))
        (Real.exp (t / δ) * (1 / δ)) t :=
      ((hasDerivAt_id t).div_const δ).exp
    exact hexp.mul ((hvv t).sub_const ε)
  have hnn : ∀ t, 0 ≤ Real.exp (t / δ) * (1 / δ) * (v t - ε) +
      Real.exp (t / δ) *
        ((δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - v t) / δ) := by
    intro t
    have hb : (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) ≤ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (Paper.winfree_factor_upper_bound (x t)) hNpos.le
    have hnum : 0 ≤ δ - (1 + Real.cos (x t)) * Real.sin (x t) / (N : ℝ) - ε := by
      linarith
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
  have h3 : 0 ≤ v t - ε := by
    by_contra hneg
    have hmul : Real.exp (t / δ) * (v t - ε) < 0 :=
      mul_neg_of_pos_of_neg (Real.exp_pos _) (not_le.mp hneg)
    linarith
  exact sub_nonneg.mp h3
/-- The specialized dilution solution has the explicit positive lower velocity `1 / 253`. -/
theorem active_velocity_lower_bound_23 {x v : ℝ → ℝ}
    (hsol : Paper.IsActiveSolution 23 (1 / 11 : ℝ) x v) :
    ∀ t, 0 ≤ t → (1 / 253 : ℝ) ≤ v t := by
  intro t ht
  have hfloor : min ((1 / 11 : ℝ) - 2 / 23) ((1 / 11 : ℝ) / 2) ≤ v t :=
    active_velocity_floor (N := 23) (δ := (1 / 11 : ℝ)) (x := x) (v := v)
      (by norm_num) (by norm_num) hsol.2.2.1 hsol.2.2.2.2 t ht
  exact le_trans (by norm_num) hfloor
private theorem winfree_factor_lower_bound (x : ℝ) :
    -2 ≤ (1 + Real.cos x) * Real.sin x := by
  have hfactor : 0 ≤ 1 + Real.cos x := by
    linarith [Real.neg_one_le_cos x]
  have hfactorUpper : 1 + Real.cos x ≤ 2 := by
    linarith [Real.cos_le_one x]
  have hsin : -1 ≤ Real.sin x := Real.neg_one_le_sin x
  have hmul : -(1 + Real.cos x) ≤ (1 + Real.cos x) * Real.sin x := by
    simpa using mul_le_mul_of_nonneg_left hsin hfactor
  linarith
/-- The specialized dilution velocity never exceeds `1`. -/
theorem active_velocity_upper_bound_23 {x v : ℝ → ℝ}
    (hsol : Paper.IsActiveSolution 23 (1 / 11 : ℝ) x v) :
    ∀ t, 0 ≤ t → v t ≤ 1 := by
  rcases hsol with ⟨_, _, hvv, _, hv0⟩
  let F : ℝ → ℝ := fun t => Real.exp (11 * t) * (v t - 1)
  have hφ : ∀ t, HasDerivAt F
      (Real.exp (11 * t) * (-10 -
        (11 / 23 : ℝ) * ((1 + Real.cos (x t)) * Real.sin (x t)))) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (11 * s))
        (Real.exp (11 * t) * 11) t := by
      simpa using ((hasDerivAt_id t).const_mul (11 : ℝ)).exp
    have hmul : HasDerivAt F
        (Real.exp (11 * t) * 11 * (v t - 1) +
          Real.exp (11 * t) *
            (((1 / 11 : ℝ) - (1 + Real.cos (x t)) * Real.sin (x t) / 23 - v t) /
              (1 / 11 : ℝ))) t :=
      hexp.mul ((hvv t).sub_const 1)
    have hval :
        Real.exp (11 * t) * 11 * (v t - 1) +
          Real.exp (11 * t) *
            (((1 / 11 : ℝ) - (1 + Real.cos (x t)) * Real.sin (x t) / 23 - v t) /
              (1 / 11 : ℝ)) =
        Real.exp (11 * t) * (-10 -
          (11 / 23 : ℝ) * ((1 + Real.cos (x t)) * Real.sin (x t))) := by
      field_simp
      ring
    rw [hval] at hmul
    exact hmul
  have hnonpos : ∀ t, Real.exp (11 * t) * (-10 -
      (11 / 23 : ℝ) * ((1 + Real.cos (x t)) * Real.sin (x t))) ≤ 0 := by
    intro t
    have hfactor := winfree_factor_lower_bound (x t)
    have hbracket : -10 -
        (11 / 23 : ℝ) * ((1 + Real.cos (x t)) * Real.sin (x t)) ≤ 0 := by
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hbracket
  have hdiff : Differentiable ℝ F := fun t => (hφ t).differentiableAt
  have hanti : AntitoneOn F (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t _ => by
        rw [(hφ t).deriv]
        exact hnonpos t
  intro t ht
  have hle : F t ≤ F 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hF0 : F 0 = (1 / 22 : ℝ) - 1 := by
    norm_num [F, hv0]
  have hFt : F t < 0 := by linarith
  by_contra hgt
  have hnonneg : 0 ≤ F t :=
    mul_nonneg (Real.exp_nonneg _) (by linarith [not_le.mp hgt])
  linarith
private theorem hasDerivAt_embeddedState_23 {x v : ℝ → ℝ}
    (hsol : Paper.IsActiveSolution 23 (1 / 11 : ℝ) x v) (t : ℝ) :
    HasDerivAt (fun s i => Paper.embeddedState 23 x s i) (fun i => dilutionNu 23 (v t) i) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  by_cases hi : i = 0
  · subst hi
    simpa [Paper.embeddedState, dilutionNu] using hsol.2.1 t
  · have hval : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simpa [Paper.embeddedState, dilutionNu, hi, hval] using hasDerivAt_const t Real.pi

/-- The norm of the derivative of the specialized embedded state equals its active velocity. -/
theorem norm_deriv_embeddedState_23 {x v : ℝ → ℝ}
    (hsol : Paper.IsActiveSolution 23 (1 / 11 : ℝ) x v)
    (hlower : ∀ t, 0 ≤ t → (1 / 253 : ℝ) ≤ v t) (t : ℝ) (ht : 0 ≤ t) :
    ‖deriv (Paper.embeddedState 23 x) t‖ = v t := by
  have hderiv : deriv (Paper.embeddedState 23 x) t = dilutionNu 23 (v t) :=
    (hasDerivAt_embeddedState_23 hsol t).deriv
  rw [hderiv]
  exact norm_dilutionNu 23 (lt_of_lt_of_le (by norm_num) (hlower t ht))

/-- The upstream uniform pathwise synchronization conjecture is false. -/
theorem not_uniformPathwiseSyncConjecture : ¬ UniformPathwiseSyncConjecture := by
  rintro ⟨a, b, c, ha, hb, hc, hconj⟩
  obtain ⟨δq, N, hδq0, hδlt, hN0, _⟩ :=
    Paper.exists_rational_dilution_parameters a b c ha hb hc
  have hδ0 : (0 : ℝ) < (δq : ℝ) := by exact_mod_cast hδq0
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hNne : NeZero N := ⟨hN0.ne'⟩
  have hδa : (δq : ℝ) < a :=
    lt_of_lt_of_le hδlt (min_le_left a (min b c))
  have hδb : (δq : ℝ) < b :=
    lt_of_lt_of_le hδlt
      (le_trans (min_le_right a (min b c)) (min_le_left b c))
  have hδc : (δq : ℝ) < c :=
    lt_of_lt_of_le hδlt
      (le_trans (min_le_right a (min b c)) (min_le_right b c))
  obtain ⟨x, v, hsol⟩ :=
    Paper.active_oscillator_global_solution (N := N) (δ := (δq : ℝ)) hδ0
  have hsolI :
      IsInertialWinfreeSol (dilutionNu N (δq : ℝ)) 1 (δq : ℝ)
        (dilutionTheta0 N) (dilutionOmega0 N (δq : ℝ)) (Paper.embeddedState N x) :=
    isInertialWinfreeSol_embeddedState hδ0 hsol
  have hν : ‖dilutionNu N (δq : ℝ)‖ / 1 < a := by
    rw [norm_dilutionNu N hδ0, div_one]
    exact hδa
  have hm : (δq : ℝ) * 1 < b := by
    rw [mul_one]
    exact hδb
  have hω : ‖dilutionOmega0 N (δq : ℝ)‖ / 1 < c := by
    rw [norm_dilutionOmega0 N hδ0, div_one]
    linarith
  obtain ⟨θInf, hdeath⟩ :=
    hconj N hN0 (dilutionNu N (δq : ℝ)) (dilutionTheta0 N)
      (dilutionOmega0 N (δq : ℝ)) 1 (δq : ℝ) (Paper.embeddedState N x)
      (by norm_num) hδ0 hν hm hω hsolI
  rcases hsol with ⟨_, hxv, hvv, _, hv0⟩
  have hfloor : ∀ t, 0 ≤ t →
      min ((δq : ℝ) - 2 / (N : ℝ)) ((δq : ℝ) / 2) ≤ v t :=
    active_velocity_floor hδ0 hNpos hvv hv0
  have hε : 0 < min ((δq : ℝ) - 2 / (N : ℝ)) ((δq : ℝ) / 2) := by
    have h2N : 2 / (N : ℝ) < (δq : ℝ) := by
      simpa [div_lt_iff₀ hNpos, mul_comm] using ‹2 / (N : ℝ) < (δq : ℝ)›
    exact lt_min (by linarith) (by linarith)
  obtain ⟨_, hnolim⟩ := Paper.active_angle_tends_to_infinity hε hxv hfloor
  have hlim : Tendsto x atTop (𝓝 (θInf 0)) := by
    simpa [Paper.embeddedState] using (hdeath 0).1
  exact hnolim (θInf 0) hlim

private noncomputable def criticalTestFunction (s : ℝ) : ℝ :=
  (1 / 11 : ℝ) - (1 / 11 : ℝ) * (((45 : ℝ) + Real.cos s) / 23) * Real.sin s
private theorem orderParam_dilution23 (s : ℝ) :
    orderParam (fun i : Fin 23 => if i = 0 then s else 0) =
      ((45 : ℝ) + Real.cos s) / 23 := by
  unfold orderParam partialOrderParam
  have hconst :
      ∑ j ∈ Finset.univ.erase (0 : Fin 23),
        (1 + Real.cos (if j = 0 then s else 0)) = 44 := by
    calc
      ∑ j ∈ Finset.univ.erase (0 : Fin 23),
          (1 + Real.cos (if j = 0 then s else 0))
        = ∑ _j ∈ Finset.univ.erase (0 : Fin 23), (2 : ℝ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          simp only [hj0, ↓reduceIte, Real.cos_zero]
          norm_num
      _ = 44 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
          norm_num
  have hsum :
      ∑ j : Fin 23, (1 + Real.cos (if j = 0 then s else 0)) = 45 + Real.cos s := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin 23 => 1 + Real.cos (if j = 0 then s else 0))
      (Finset.mem_univ (0 : Fin 23))]
    simp only [↓reduceIte]
    rw [hconst]
    ring
  rw [hsum]
  ring
private theorem criticalTestFunction_zero_exists :
    ∃ s₀ ∈ Icc 0 (Real.pi / 2), criticalTestFunction s₀ = 0 := by
  have hcont : Continuous criticalTestFunction := by
    unfold criticalTestFunction
    fun_prop
  have h0 : criticalTestFunction 0 = 1 / 11 := by
    simp [criticalTestFunction]
  have hpi : criticalTestFunction (Real.pi / 2) < 0 := by
    simp [criticalTestFunction, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hmem :
      -criticalTestFunction 0 ≤ 0 ∧ 0 ≤ -criticalTestFunction (Real.pi / 2) := by
    constructor <;> linarith
  obtain ⟨s₀, hs₀, hs₀eq⟩ :=
    intermediate_value_Icc (by positivity : 0 ≤ Real.pi / 2)
      hcont.neg.continuousOn hmem
  refine ⟨s₀, hs₀, ?_⟩
  simpa using hs₀eq

/-- At `N = 23` and `δ = 1 / 11`, the critical coupling strength is at most `1 / 11`. -/
theorem criticalCouplingStrength_dilution23_le :
    criticalCouplingStrength (dilutionNu 23 (1 / 11 : ℝ)) ≤ 1 / 11 := by
  obtain ⟨s₀, _, hs₀⟩ := criticalTestFunction_zero_exists
  let θInf : Fin 23 → ℝ := fun i => if i = 0 then s₀ else 0
  have hfield : ∀ i : Fin 23,
      winfreeField (dilutionNu 23 (1 / 11 : ℝ)) (1 / 11 : ℝ) θInf i = 0 := by
    intro i
    unfold winfreeField
    have horder : orderParam θInf = ((45 : ℝ) + Real.cos s₀) / 23 :=
      orderParam_dilution23 s₀
    rw [horder]
    by_cases hi : i = 0
    · subst hi
      simp only [dilutionNu, θInf, ↓reduceIte]
      simpa [criticalTestFunction] using hs₀
    · simp [dilutionNu, θInf, hi]
  have hmem : (1 / 11 : ℝ) ∈
      {κ : ℝ | 0 ≤ κ ∧ ∃ θInf : Fin 23 → ℝ,
        ∀ i : Fin 23, winfreeField (dilutionNu 23 (1 / 11 : ℝ)) κ θInf i = 0} :=
    ⟨by norm_num, θInf, hfield⟩
  exact csInf_le ⟨0, fun _ hκ => hκ.1⟩ hmem
/-- The upstream large-inertia global synchronization conjecture is false. -/
theorem not_largeInertiaGlobalSyncConjecture : ¬ LargeInertiaGlobalSyncConjecture := by
  intro hconj
  obtain ⟨x, v, hsol⟩ :=
    Paper.active_oscillator_global_solution (N := 23) (δ := (1 / 11 : ℝ)) (by norm_num)
  have hsolI :
      IsInertialWinfreeSol (dilutionNu 23 (1 / 11 : ℝ)) 1 (1 / 11 : ℝ)
        (dilutionTheta0 23) (dilutionOmega0 23 (1 / 11 : ℝ))
        (Paper.embeddedState 23 x) :=
    isInertialWinfreeSol_embeddedState (by norm_num) hsol
  obtain ⟨θInf, hdeath⟩ :=
    hconj 23 (by norm_num) (dilutionNu 23 (1 / 11 : ℝ)) (dilutionTheta0 23)
      (dilutionOmega0 23 (1 / 11 : ℝ)) 1 (1 / 11 : ℝ) (Paper.embeddedState 23 x)
      (by norm_num) (le_trans criticalCouplingStrength_dilution23_le (by norm_num))
      (by norm_num) hsolI
  have hlower := active_velocity_lower_bound_23 hsol
  obtain ⟨_, hnolim⟩ :=
    Paper.active_angle_tends_to_infinity (ε := (1 / 253 : ℝ)) (by norm_num) hsol.2.1 hlower
  have hlim : Tendsto x atTop (𝓝 (θInf 0)) := by
    simpa [Paper.embeddedState] using (hdeath 0).1
  exact hnolim (θInf 0) hlim
private theorem update_shift_two_pi {N : ℕ} [NeZero N] (θ : Fin N → ℝ) (a : ℝ) :
    Function.update (Function.update θ 0 (θ 0 + a)) 0
        ((Function.update θ 0 (θ 0 + a)) 0 + 2 * Real.pi) =
      Function.update θ 0 (θ 0 + (a + 2 * Real.pi)) := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [Function.update_self]
    ring
  · simp [hi]
private theorem periodic_lyapunov_ofNat {N : ℕ} [NeZero N]
    (L : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hper : ∀ (θ p : Fin N → ℝ) (i : Fin N),
      L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p)
    (θ p : Fin N → ℝ) (n : ℕ) :
    L (Function.update θ 0 (θ 0 + (n : ℝ) * (2 * Real.pi))) p = L θ p := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hstep :=
      hper (Function.update θ 0 (θ 0 + (n : ℝ) * (2 * Real.pi))) p 0
    have harg :
        Function.update (Function.update θ 0 (θ 0 + (n : ℝ) * (2 * Real.pi))) 0
            ((Function.update θ 0 (θ 0 + (n : ℝ) * (2 * Real.pi))) 0 + 2 * Real.pi) =
          Function.update θ 0 (θ 0 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp only [Function.update_self]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      · simp [hi]
    rw [harg] at hstep
    exact hstep.trans ih

private theorem periodic_lyapunov_negNat {N : ℕ} [NeZero N]
    (L : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hper : ∀ (θ p : Fin N → ℝ) (i : Fin N),
      L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p)
    (θ p : Fin N → ℝ) (n : ℕ) :
    L (Function.update θ 0 (θ 0 - (n : ℝ) * (2 * Real.pi))) p = L θ p := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hstep :=
      hper (Function.update θ 0 (θ 0 - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi))) p 0
    have harg :
        Function.update
            (Function.update θ 0 (θ 0 - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi))) 0
            ((Function.update θ 0
              (θ 0 - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi))) 0 + 2 * Real.pi) =
          Function.update θ 0 (θ 0 - (n : ℝ) * (2 * Real.pi)) := by
      funext i
      by_cases hi : i = 0
      · subst hi
        simp only [Function.update_self]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      · simp [hi]
    rw [harg] at hstep
    exact hstep.symm.trans ih

/-- One-period phase invariance of a Lyapunov function implies invariance under all integral
phase shifts. -/
theorem periodic_lyapunov_int {N : ℕ} [NeZero N]
    (L : (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (hper : ∀ (θ p : Fin N → ℝ) (i : Fin N),
      L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p)
    (θ p : Fin N → ℝ) (k : ℤ) :
    L (Function.update θ 0 (θ 0 + k * (2 * Real.pi))) p = L θ p := by
  rcases k with k | k
  · exact periodic_lyapunov_ofNat L hper θ p k
  · have harg :
        Function.update θ 0 (θ 0 + (Int.negSucc k : ℝ) * (2 * Real.pi)) =
          Function.update θ 0 (θ 0 - ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) := by
      congr 1
      rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [harg]
    exact periodic_lyapunov_negNat L hper θ p (k + 1)
private theorem exists_lyapunov_lower_bound
    (L : (Fin 23 → ℝ) → (Fin 23 → ℝ) → ℝ)
    (hLdiff : ContDiff ℝ 1 (Function.uncurry L))
    (hper : ∀ (θ p : Fin 23 → ℝ) (i : Fin 23),
      L (Function.update θ i (θ i + 2 * Real.pi)) p = L θ p)
    {x v : ℝ → ℝ} (hsol : Paper.IsActiveSolution 23 (1 / 11 : ℝ) x v) :
    ∃ M : ℝ, ∀ t, 0 ≤ t →
      M ≤ L (Paper.embeddedState 23 x t) (deriv (Paper.embeddedState 23 x) t) := by
  have hlower := active_velocity_lower_bound_23 hsol
  have hupper := active_velocity_upper_bound_23 hsol
  have hxv : ∀ t, HasDerivAt x (v t) t := hsol.2.1
  let probe : ℝ × ℝ → (Fin 23 → ℝ) × (Fin 23 → ℝ) :=
    fun u => (fun i => if i = 0 then u.1 else Real.pi,
      fun i => if i = 0 then u.2 else 0)
  have hprobe : Continuous probe := by
    have hθ : Continuous (fun u : ℝ × ℝ =>
        fun i : Fin 23 => if i = 0 then u.1 else Real.pi) := by
      refine continuous_pi fun i => ?_
      split_ifs
      · exact continuous_fst
      · exact continuous_const
    have hp : Continuous (fun u : ℝ × ℝ =>
        fun i : Fin 23 => if i = 0 then u.2 else 0) := by
      refine continuous_pi fun i => ?_
      split_ifs
      · exact continuous_snd
      · exact continuous_const
    exact hθ.prodMk hp
  have hcont : Continuous (fun u : ℝ × ℝ => L (probe u).1 (probe u).2) := by
    simpa [Function.comp_def, Function.uncurry, probe] using hLdiff.continuous.comp hprobe
  let K : Set (ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), by
    simp only [K, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, zero_le_one⟩⟩⟩
  obtain ⟨u₀, _, hu₀⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  refine ⟨L (probe u₀).1 (probe u₀).2, fun t ht => ?_⟩
  let q : ℝ := x t / (2 * Real.pi)
  let z : ℤ := Int.floor q
  let s : ℝ := x t + (-z) * (2 * Real.pi)
  have hden : 0 < 2 * Real.pi := by positivity
  have hfloor : (z : ℝ) ≤ q := Int.floor_le q
  have hlt : q < (z : ℝ) + 1 := Int.lt_floor_add_one q
  have hxq : x t = q * (2 * Real.pi) := by
    dsimp [q]
    field_simp [hden.ne']
  have hs_eq : s = (2 * Real.pi) * (q - (z : ℝ)) := by
    dsimp [s]
    rw [hxq]
    ring
  have hs0 : 0 ≤ s := by
    rw [hs_eq]
    exact mul_nonneg hden.le (sub_nonneg.mpr hfloor)
  have hs2 : s ≤ 2 * Real.pi := by
    rw [hs_eq]
    have hq : q - (z : ℝ) < 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left hq hden
    linarith
  have hv0' : v t ∈ Icc 0 1 := ⟨le_trans (by norm_num) (hlower t ht), hupper t ht⟩
  have hmem : (s, v t) ∈ K := ⟨⟨hs0, hs2⟩, hv0'⟩
  have hmin := hu₀ hmem
  have hθ :
      Function.update (Paper.embeddedState 23 x t) 0
          ((Paper.embeddedState 23 x t) 0 + (-z) * (2 * Real.pi)) =
        (fun i : Fin 23 => if i = 0 then s else Real.pi) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [s, Paper.embeddedState]
    · simp [hi, Paper.embeddedState]
  have hp : deriv (Paper.embeddedState 23 x) t =
      (fun i : Fin 23 => if i = 0 then v t else 0) := by
    rw [deriv_embeddedState hxv]
  have hshift := periodic_lyapunov_int L hper
    (Paper.embeddedState 23 x t) (deriv (Paper.embeddedState 23 x) t) (-z)
  rw [Int.cast_neg] at hshift
  have hEq :
      L (Paper.embeddedState 23 x t) (deriv (Paper.embeddedState 23 x) t) =
        L (probe (s, v t)).1 (probe (s, v t)).2 := by
    rw [← hshift, hθ, hp]
  rw [hEq]
  exact hmin
/-- The upstream refined Lyapunov conjecture is false. -/
theorem not_refinedLyapunovConjecture : ¬ RefinedLyapunovConjecture := by
  intro hconj
  obtain ⟨x, v, hsol⟩ :=
    Paper.active_oscillator_global_solution (N := 23) (δ := (1 / 11 : ℝ)) (by norm_num)
  have hsolI :
      IsInertialWinfreeSol (dilutionNu 23 (1 / 11 : ℝ)) 1 (1 / 11 : ℝ)
        (dilutionTheta0 23) (dilutionOmega0 23 (1 / 11 : ℝ))
        (Paper.embeddedState 23 x) :=
    isInertialWinfreeSol_embeddedState (by norm_num) hsol
  have hbound :
      ‖dilutionOmega0 23 (1 / 11 : ℝ)‖ + ‖dilutionNu 23 (1 / 11 : ℝ)‖ + 2 * 1 ≤ 3 := by
    rw [norm_dilutionOmega0 23 (by norm_num), norm_dilutionNu 23 (by norm_num)]
    norm_num
  obtain ⟨_, C₂, L, _, hC₂, hLdiff, hper, hconcl⟩ :=
    hconj 23 (by norm_num) (dilutionNu 23 (1 / 11 : ℝ)) 1 (1 / 11 : ℝ) 3
      (lt_of_le_of_lt criticalCouplingStrength_dilution23_le (by norm_num))
      (by norm_num) (by norm_num)
  have hlower := active_velocity_lower_bound_23 hsol
  obtain ⟨M, hM⟩ := exists_lyapunov_lower_bound L hLdiff hper hsol
  let θ : ℝ → Fin 23 → ℝ := Paper.embeddedState 23 x
  let f : ℝ → ℝ := fun t => L (θ t) (deriv θ t)
  let d : ℝ → ℝ := fun t =>
    if ht : 0 ≤ t then
      Classical.choose (hconcl (dilutionTheta0 23) (dilutionOmega0 23 (1 / 11 : ℝ)) θ
        hbound hsolI t ht)
    else 0
  have hd : ∀ t, 0 ≤ t → HasDerivAt f (d t) t := by
    intro t ht
    simp only [d, ht, ↓reduceDIte]
    exact (Classical.choose_spec (hconcl (dilutionTheta0 23)
      (dilutionOmega0 23 (1 / 11 : ℝ)) θ hbound hsolI t ht)).1
  have hM0 : M ≤ f 0 := hM 0 le_rfl
  let c₀ : ℝ := C₂ * (1 / 253 : ℝ) ^ 2
  have hc₀ : 0 < c₀ := mul_pos hC₂ (by norm_num)
  let T : ℝ := (f 0 - M) / c₀ + 1
  have hT : 0 < T := by
    dsimp [T]
    have hnum : 0 ≤ f 0 - M := sub_nonneg.mpr hM0
    positivity
  have hcontOn : ContinuousOn f (Icc 0 T) := by
    intro t ht
    exact (hd t ht.1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcslope⟩ :=
    exists_hasDerivAt_eq_slope f d hT hcontOn
      fun t (ht : t ∈ Ioo 0 T) => hd t (le_of_lt ht.1)
  have hc0 : 0 ≤ c := le_of_lt hc.1
  have hchoose := hconcl (dilutionTheta0 23) (dilutionOmega0 23 (1 / 11 : ℝ)) θ
    hbound hsolI c hc0
  have hspec := Classical.choose_spec hchoose
  have hdc : d c = Classical.choose hchoose := by
    simp only [d, hc0, ↓reduceDIte]
  have hnorm : ‖deriv θ c‖ = v c :=
    norm_deriv_embeddedState_23 hsol hlower c hc0
  have hsq : (1 / 253 : ℝ) ^ 2 ≤ ‖deriv θ c‖ ^ 2 := by
    rw [hnorm]
    have hpos : 0 ≤ (1 / 253 : ℝ) := by norm_num
    have hmul : (1 / 253 : ℝ) * (1 / 253) ≤ v c * v c :=
      mul_le_mul (hlower c hc0) (hlower c hc0) hpos (le_trans hpos (hlower c hc0))
    calc
      (1 / 253 : ℝ) ^ 2 = (1 / 253 : ℝ) * (1 / 253) := by ring
      _ ≤ v c * v c := hmul
      _ = v c ^ 2 := by ring
  have hdupper : d c ≤ -c₀ := by
    have hmul : C₂ * (1 / 253 : ℝ) ^ 2 ≤ C₂ * ‖deriv θ c‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hC₂.le
    have hup : Classical.choose hchoose ≤ -C₂ * ‖deriv θ c‖ ^ 2 := hspec.2.2
    rw [hdc]
    dsimp [c₀]
    linarith
  have hdiff : f T - f 0 = d c * T := by
    rw [hcslope, sub_zero, div_mul_cancel₀ _ hT.ne']
  have hdec : f T - f 0 ≤ -c₀ * T := by
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hdupper hT.le
  have hTformula : c₀ * T = f 0 - M + c₀ := by
    dsimp [T]
    have hexp : c₀ * ((f 0 - M) / c₀ + 1) = (f 0 - M) / c₀ * c₀ + c₀ := by ring
    rw [hexp, div_mul_cancel₀ _ hc₀.ne']
  have hfT : f T < M := by
    linarith [hdec, hTformula]
  exact not_le_of_gt hfT (hM T hT.le)

/-- All three upstream conjectures are false simultaneously. -/
theorem google_all_three_conjectures_false :
    ¬ UniformPathwiseSyncConjecture ∧
      ¬ LargeInertiaGlobalSyncConjecture ∧
      ¬ RefinedLyapunovConjecture :=
  ⟨not_uniformPathwiseSyncConjecture,
    not_largeInertiaGlobalSyncConjecture,
    not_refinedLyapunovConjecture⟩

end GoogleVerbatim
