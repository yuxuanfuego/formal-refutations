module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace Paper

open MeasureTheory
open scoped Matrix

/-- The elliptope `P_d`: real symmetric positive-semidefinite matrices with unit
diagonal, as defined in the introduction of the paper. -/
def CorrelationMatrix (d : ℕ) (R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  R.IsHermitian ∧ Matrix.PosSemidef R ∧ ∀ i, R i i = 1

/-- A probability law on `ℝ` is standardized when it has finite mean zero and
finite variance one. -/
structure StandardizedLaw (F : Measure ℝ) : Prop where
  isProbability : IsProbabilityMeasure F
  mean_integrable : Integrable (fun x : ℝ => x) F
  mean_eq_zero : ∫ x, x ∂F = 0
  second_integrable : Integrable (fun x : ℝ => x ^ 2) F
  second_eq_one : ∫ x, x ^ 2 ∂F = 1

/-- A measurable random variable on a probability space. -/
structure RandomVariable (α : Type*) [MeasurableSpace α] where
  /-- The underlying sample space. -/
  Ω : Type
  /-- The σ-algebra on the sample space. -/
  [measurableSpace : MeasurableSpace Ω]
  /-- The probability measure on `Ω`. -/
  μ : Measure Ω
  /-- The measurable random variable map `Ω → α`. -/
  X : Ω → α
  measurable : Measurable X
  isProbability : IsProbabilityMeasure μ

instance instMeasurableSpaceRandomVariable {α : Type*} [MeasurableSpace α]
    (P : RandomVariable α) : MeasurableSpace P.Ω :=
  P.measurableSpace

/-- Compatibility of a matrix with a standardized margin law: it is the raw
second-moment matrix of a random vector whose coordinate laws are all `F`.
Since `F` is standardized, this is the correlation matrix. -/
def MarginCompatible (F : Measure ℝ) (_hF : StandardizedLaw F) (d : ℕ)
    (R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ P : RandomVariable (Fin d → ℝ),
    (∀ j, Measure.map (fun ω => P.X ω j) P.μ = F) ∧
    (∀ i j, ∫ ω, P.X ω i * P.X ω j ∂P.μ = R i j)

/-- The set `P_d` of all `d × d` correlation matrices. -/
def elliptope (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R | CorrelationMatrix d R}

/-- The set `S_d^F` of correlation matrices compatible with the standardized
margin law `F`. -/
def marginCompatibleSet (F : Measure ℝ) (hF : StandardizedLaw F) (d : ℕ) :
    Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R | MarginCompatible F hF d R}

/-- The uniform probability law on `[-√3, √3]`. -/
noncomputable def uniformLaw : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.sqrt 3))⁻¹ •
    (volume : Measure ℝ).restrict (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))

private lemma two_mul_sqrt3_pos : 0 < 2 * Real.sqrt 3 :=
  mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num))

private lemma uniformLaw_scale_ne_top :
    (ENNReal.ofReal (2 * Real.sqrt 3))⁻¹ ≠ ⊤ := by
  rw [ENNReal.inv_ne_top]
  exact (ENNReal.ofReal_pos.mpr two_mul_sqrt3_pos).ne'

private lemma uniformLaw_isProbability : IsProbabilityMeasure uniformLaw := by
  have hlen :
      (volume : Measure ℝ) (Set.Icc (-Real.sqrt 3) (Real.sqrt 3)) =
        ENNReal.ofReal (2 * Real.sqrt 3) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  refine ⟨?_⟩
  rw [uniformLaw, smul_apply, Measure.restrict_apply_univ, hlen, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr two_mul_sqrt3_pos).ne' ENNReal.ofReal_ne_top

private lemma uniformLaw_integrable_pow (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) uniformLaw := by
  have hI : Integrable (fun x : ℝ => x ^ n)
      ((volume : Measure ℝ).restrict (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))) :=
    (continuous_pow n).integrableOn_Icc
  unfold uniformLaw
  exact hI.smul_measure uniformLaw_scale_ne_top

private lemma integral_pow_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∫ x, x ^ n ∂((volume : Measure ℝ).restrict (Set.Icc a b)) =
      (b ^ (n + 1) - a ^ (n + 1)) / (n + 1 : ℝ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  exact integral_pow n

private lemma uniformLaw_integral_pow (n : ℕ) :
    ∫ x, x ^ n ∂uniformLaw =
      (2 * Real.sqrt 3)⁻¹ *
        ((Real.sqrt 3) ^ (n + 1) - (-Real.sqrt 3) ^ (n + 1)) /
          (n + 1 : ℝ) := by
  have hscale :
      ∫ x, x ^ n ∂((ENNReal.ofReal (2 * Real.sqrt 3))⁻¹ •
          (volume : Measure ℝ).restrict (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))) =
        ((ENNReal.ofReal (2 * Real.sqrt 3))⁻¹).toReal •
          ∫ x, x ^ n ∂((volume : Measure ℝ).restrict
            (Set.Icc (-Real.sqrt 3) (Real.sqrt 3))) := by
    exact integral_smul_measure (fun x : ℝ => x ^ n)
      (ENNReal.ofReal (2 * Real.sqrt 3))⁻¹
  rw [uniformLaw, hscale, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal two_mul_sqrt3_pos.le,
    integral_pow_Icc (by linarith [Real.sqrt_nonneg 3]) n]
  ring

/-- The uniform law on `[-√3, √3]` is standardized and has fourth moment
`9/5`, as recorded in Section 3 of the paper. -/
theorem uniformLaw_moments :
    StandardizedLaw uniformLaw ∧
      ∫ x, x ^ 4 ∂uniformLaw = 9 / 5 := by
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2s : 2 * Real.sqrt 3 ≠ 0 := (mul_pos two_pos hs).ne'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hneg2 : (-Real.sqrt 3) ^ 2 = 3 := by
    calc
      (-Real.sqrt 3) ^ 2 = Real.sqrt 3 ^ 2 := by ring
      _ = 3 := hsq
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 3 = Real.sqrt 3 * Real.sqrt 3 ^ 2 := by ring
      _ = Real.sqrt 3 * 3 := by rw [hsq]
      _ = 3 * Real.sqrt 3 := by ring
  have hneg3 : (-Real.sqrt 3) ^ 3 = -(3 * Real.sqrt 3) := by
    calc
      (-Real.sqrt 3) ^ 3 = -(Real.sqrt 3 ^ 3) := by ring
      _ = -(3 * Real.sqrt 3) := by rw [hs3]
  have hs5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
    calc
      Real.sqrt 3 ^ 5 = Real.sqrt 3 * (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = Real.sqrt 3 * 3 ^ 2 := by rw [hsq]
      _ = 9 * Real.sqrt 3 := by ring
  have hneg5 : (-Real.sqrt 3) ^ 5 = -(9 * Real.sqrt 3) := by
    calc
      (-Real.sqrt 3) ^ 5 = -(Real.sqrt 3 ^ 5) := by ring
      _ = -(9 * Real.sqrt 3) := by rw [hs5]
  have hmean : ∫ x, x ∂uniformLaw = 0 := by
    calc
      ∫ x, x ∂uniformLaw = ∫ x, x ^ 1 ∂uniformLaw := by
        simp only [pow_one]
      _ =
          (2 * Real.sqrt 3)⁻¹ *
            (Real.sqrt 3 ^ (1 + 1) - (-Real.sqrt 3) ^ (1 + 1)) /
              ((1 : ℕ) + 1 : ℝ) :=
        uniformLaw_integral_pow 1
      _ = 0 := by
        rw [hsq, hneg2]
        ring
  have hsecond : ∫ x, x ^ 2 ∂uniformLaw = 1 := by
    rw [uniformLaw_integral_pow, hs3, hneg3]
    calc
      _ = (2 * Real.sqrt 3)⁻¹ * (2 * Real.sqrt 3) := by ring
      _ = 1 := inv_mul_cancel₀ h2s
  have hfourth : ∫ x, x ^ 4 ∂uniformLaw = 9 / 5 := by
    rw [uniformLaw_integral_pow, hs5, hneg5]
    calc
      _ = (9 / 5) * ((2 * Real.sqrt 3)⁻¹ * (2 * Real.sqrt 3)) := by ring
      _ = 9 / 5 := by rw [inv_mul_cancel₀ h2s, mul_one]
  refine ⟨⟨uniformLaw_isProbability, ?_, hmean, ?_, hsecond⟩, hfourth⟩
  · simpa only [pow_one] using uniformLaw_integrable_pow 1
  · exact uniformLaw_integrable_pow 2

/-- The standardization proof for the uniform law. -/
theorem uniformLawStandardized : StandardizedLaw uniformLaw :=
  uniformLaw_moments.1

/-- The Spearman-compatible set `S_d`, identified in the paper with `S_d^u`
for the standardized uniform law `u`. -/
noncomputable def spearmanSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  marginCompatibleSet uniformLaw uniformLawStandardized d

/-- A concrete standardized law exists, witnessing non-vacuity of the
standardization hypotheses. -/
theorem standardizedLaw_nonvacuity_witness : ∃ F : Measure ℝ, StandardizedLaw F :=
  ⟨uniformLaw, uniformLawStandardized⟩

/-- The Euclidean inner product on coordinate vectors. -/
noncomputable def innerVec {k : ℕ} (a x : Fin k → ℝ) : ℝ :=
  ∑ i, a i * x i

/-- A coordinate vector is a unit vector for the Euclidean norm. -/
def IsUnitVector {k : ℕ} (a : Fin k → ℝ) : Prop :=
  ∑ i, a i ^ 2 = 1

/-- A finite family of coordinate vectors spans `ℝ^k`. -/
def SpansFin {n k : ℕ} (a : Fin n → Fin k → ℝ) : Prop :=
  Submodule.span ℝ (Set.range a) = ⊤

/-- The Gram matrix with entries `⟨a_i, a_j⟩`. -/
noncomputable def gramMatrix {n k : ℕ} (a : Fin n → Fin k → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => innerVec (a i) (a j)

/-- The block-diagonal padding `M ⊕ I_{d-m}`, represented directly on `Fin d`. -/
noncomputable def padMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j =>
    if hi : i.val < m then
      if hj : j.val < m then
        M ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        0
    else if i = j then
      1
    else
      0

private lemma memLp_two_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (hsq : Integrable (fun ω => f ω ^ 2) μ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hsq

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => f ω * g ω) μ := by
  have hdom : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) μ :=
    hf.integrable_sq.add hg.integrable_sq
  refine hdom.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ (f ω - g ω) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (f ω + g ω) ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> nlinarith

private lemma memLp_two_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun ω => c * f ω) 2 μ :=
  hf.const_mul c

private lemma memLp_two_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have h1 : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
      have h2 : MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hEq : (fun ω => ∑ i ∈ insert a s, f i ω) =
          f a + (fun ω => ∑ i ∈ s, f i ω) := by
        funext ω
        exact Finset.sum_insert ha
      rw [hEq]
      exact h1.add h2

private lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hEq : (fun ω => ∑ i ∈ insert a s, f i ω) =
          fun ω => f a ω + ∑ i ∈ s, f i ω := by
        funext ω
        exact Finset.sum_insert ha
      rw [hEq]
      exact h1.add h2

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
        integrable_finset_sum' s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hEq : (fun ω => ∑ i ∈ insert a s, f i ω) =
          fun ω => f a ω + ∑ i ∈ s, f i ω := by
        funext ω
        exact Finset.sum_insert ha
      rw [hEq, integral_add h1 h2, Finset.sum_insert ha,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integrable_of_memLp_two_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    Integrable f μ :=
  hf.integrable one_le_two

private lemma posSemidef_mul_transpose {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) :
    (A * Aᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · intro x
    have hEq : star x ⬝ᵥ ((A * Aᵀ) *ᵥ x) = ∑ l : Fin k, (Aᵀ *ᵥ x) l ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hv : star x ᵥ* A = Aᵀ *ᵥ x := by
        ext l
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [hv]
      simp [dotProduct, sq]
    rw [hEq]
    exact Finset.sum_nonneg (fun l _ => sq_nonneg _)

private lemma isUnit_transpose_mul_self_of_rank_eq {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (hArank : A.rank = k) :
    IsUnit (Aᵀ * A) := by
  have hkerA : LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
    have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
    have hcard : Module.finrank ℝ (Fin k → ℝ) = k := Module.finrank_fin_fun ℝ
    have hrange : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin A)) = k := hArank
    have hker0 : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hker0
  have hinjA : Function.Injective (Matrix.mulVecLin A) :=
    LinearMap.ker_eq_bot.mp hkerA
  have hinjATA : Function.Injective (Matrix.mulVecLin (Aᵀ * A)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hv' : (Aᵀ * A) *ᵥ v = 0 := hv
    have hdot : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = 0 := by rw [hv', dotProduct_zero]
    have h1 : v ⬝ᵥ ((Aᵀ * A) *ᵥ v) = ∑ i : Fin d, (A *ᵥ v) i ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    have hsq : ∑ i : Fin d, (A *ᵥ v) i ^ 2 = 0 := h1.symm.trans hdot
    have hAv : A *ᵥ v = 0 := by
      ext i
      have hi : (A *ᵥ v) i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((A *ᵥ v) j))).mp hsq i
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    exact hinjA (by simpa [Matrix.mulVecLin_apply] using hAv)
  have hdet : (Aᵀ * A).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h0' : Matrix.mulVecLin (Aᵀ * A) v = Matrix.mulVecLin (Aᵀ * A) 0 := by
      rw [Matrix.mulVecLin_apply, hv0, map_zero]
    exact hv_ne (hinjATA h0')
  exact (Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Section 2, Lemma `lem:www`: a rank decomposition reduces compatibility to
the existence of a centered random vector in the rank space with identity
covariance and prescribed linear-form laws. -/
theorem rank_decomposition_compatibility_iff
    (F : Measure ℝ) (hF : StandardizedLaw F)
    {d k : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ)
    (_hR : CorrelationMatrix d R)
    (_hRrank : R.rank = k)
    (_hArank : A.rank = k)
    (_hdecomp : A * Aᵀ = R) :
    MarginCompatible F hF d R ↔
      ∃ P : RandomVariable (Fin k → ℝ),
        (∀ l, MemLp (fun ω => P.X ω l) 2 P.μ) ∧
        (∀ l, ∫ ω, P.X ω l ∂P.μ = 0) ∧
        (∀ l m,
          ∫ ω, P.X ω l * P.X ω m ∂P.μ =
            (1 : Matrix (Fin k) (Fin k) ℝ) l m) ∧
        (∀ j,
          Measure.map
            (fun ω => innerVec (fun l => A j l) (P.X ω)) P.μ = F) := by
  constructor
  · rintro ⟨P, hmarg, hcov⟩
    have : IsProbabilityMeasure P.μ := P.isProbability
    have hY_meas : ∀ j, Measurable (fun ω => P.X ω j) := fun j =>
      (measurable_pi_apply j).comp P.measurable
    have hY_memLp : ∀ j, MemLp (fun ω => P.X ω j) 2 P.μ := by
      intro j
      have hsqF : Integrable (fun x : ℝ => x ^ 2) (Measure.map (fun ω => P.X ω j) P.μ) := by
        rw [hmarg j]; exact hF.second_integrable
      have hsq : Integrable (fun ω => P.X ω j ^ 2) P.μ :=
        (integrable_map_measure hsqF.aestronglyMeasurable (hY_meas j).aemeasurable).mp hsqF
      exact memLp_two_of_integrable_sq (hY_meas j) hsq
    have hY_int : ∀ j, Integrable (fun ω => P.X ω j) P.μ := fun j =>
      integrable_of_memLp_two_prob (hY_memLp j)
    have hY_mean : ∀ j, ∫ ω, P.X ω j ∂P.μ = 0 := by
      intro j
      have h1 := integral_map (hY_meas j).aemeasurable
        (f := fun x : ℝ => x) (by
          rw [hmarg j]; exact hF.mean_integrable.aestronglyMeasurable)
      rw [hmarg j, hF.mean_eq_zero] at h1
      exact h1.symm
    have hunit : IsUnit (Aᵀ * A) := isUnit_transpose_mul_self_of_rank_eq A _hArank
    let Aplus : Matrix (Fin k) (Fin d) ℝ := (Aᵀ * A)⁻¹ * Aᵀ
    have hAplusA : Aplus * A = 1 := by
      dsimp [Aplus]
      rw [Matrix.mul_assoc]
      exact Matrix.nonsing_inv_mul (Aᵀ * A) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    let V : P.Ω → Fin k → ℝ := fun ω => Aplus *ᵥ P.X ω
    have hV_meas_coord : ∀ l, Measurable (fun ω => V ω l) := by
      intro l
      change Measurable (fun ω => ∑ j : Fin d, Aplus l j * P.X ω j)
      exact Finset.measurable_sum Finset.univ (fun j _ => measurable_const.mul (hY_meas j))
    have hV_meas : Measurable V := Measurable.of_eval hV_meas_coord
    let PV : RandomVariable (Fin k → ℝ) :=
      { Ω := P.Ω
        measurableSpace := P.measurableSpace
        μ := P.μ
        X := V
        measurable := hV_meas
        isProbability := P.isProbability }
    have hV_memLp : ∀ l, MemLp (fun ω => PV.X ω l) 2 PV.μ := by
      intro l
      exact memLp_two_finset_sum Finset.univ (fun j _ => memLp_two_const_mul _ (hY_memLp j))
    have hV_mean : ∀ l, ∫ ω, PV.X ω l ∂PV.μ = 0 := by
      intro l
      have hsum :
          ∫ ω, (∑ j : Fin d, Aplus l j * P.X ω j) ∂P.μ =
            ∑ j : Fin d, ∫ ω, Aplus l j * P.X ω j ∂P.μ :=
        integral_finset_sum' Finset.univ (fun j _ => (hY_int j).const_mul (Aplus l j))
      change ∫ ω, (∑ j : Fin d, Aplus l j * P.X ω j) ∂P.μ = 0
      rw [hsum]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [integral_const_mul, hY_mean j, mul_zero]
    have hV_cov : ∀ l m,
        ∫ ω, PV.X ω l * PV.X ω m ∂PV.μ = (1 : Matrix (Fin k) (Fin k) ℝ) l m := by
      intro l m
      have hexp : ∀ ω, PV.X ω l * PV.X ω m =
          ∑ i : Fin d, ∑ j : Fin d, (Aplus l i * Aplus m j) * (P.X ω i * P.X ω j) := by
        intro ω
        change (∑ i : Fin d, Aplus l i * P.X ω i) * (∑ j : Fin d, Aplus m j * P.X ω j) = _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      have hint_ij : ∀ i j : Fin d,
          Integrable (fun ω => (Aplus l i * Aplus m j) * (P.X ω i * P.X ω j)) P.μ :=
        fun i j => (integrable_mul_of_memLp_two (hY_memLp i) (hY_memLp j)).const_mul _
      calc
        ∫ ω, PV.X ω l * PV.X ω m ∂PV.μ
            = ∫ ω, (∑ i : Fin d, ∑ j : Fin d,
                (Aplus l i * Aplus m j) * (P.X ω i * P.X ω j)) ∂P.μ := by
              congr 1; funext ω; exact hexp ω
        _ = ∑ i : Fin d, ∫ ω, (∑ j : Fin d,
              (Aplus l i * Aplus m j) * (P.X ω i * P.X ω j)) ∂P.μ :=
            integral_finset_sum' Finset.univ (fun i _ =>
              integrable_finset_sum' Finset.univ (fun j _ => hint_ij i j))
        _ = ∑ i : Fin d, ∑ j : Fin d,
              ∫ ω, (Aplus l i * Aplus m j) * (P.X ω i * P.X ω j) ∂P.μ := by
            refine Finset.sum_congr rfl (fun i _ =>
              integral_finset_sum' Finset.univ (fun j _ => hint_ij i j))
        _ = ∑ i : Fin d, ∑ j : Fin d, Aplus l i * R i j * Aplus m j := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [integral_const_mul, hcov i j]; ring
        _ = (Aplus * R * Aplusᵀ) l m := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
        _ = ((Aplus * A) * (Aplus * A)ᵀ) l m := by
            have hmat : Aplus * R * Aplusᵀ = (Aplus * A) * (Aplus * A)ᵀ := by
              rw [← _hdecomp, Matrix.transpose_mul Aplus A]
              calc
                Aplus * (A * Aᵀ) * Aplusᵀ = Aplus * ((A * Aᵀ) * Aplusᵀ) := Matrix.mul_assoc _ _ _
                _ = Aplus * (A * (Aᵀ * Aplusᵀ)) := by rw [Matrix.mul_assoc A]
                _ = (Aplus * A) * (Aᵀ * Aplusᵀ) := (Matrix.mul_assoc _ _ _).symm
            rw [hmat]
        _ = (1 : Matrix (Fin k) (Fin k) ℝ) l m := by
            rw [hAplusA, Matrix.transpose_one, Matrix.mul_one]
    have hV_marg : ∀ j,
        Measure.map (fun ω => innerVec (fun l => A j l) (PV.X ω)) PV.μ = F := by
      intro j
      let B : Matrix (Fin d) (Fin d) ℝ := 1 - A * Aplus
      have hBA : B * A = 0 := by
        dsimp [B]
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hAplusA, Matrix.mul_one, sub_self]
      have hdiff_eq : ∀ ω, P.X ω j - innerVec (fun l => A j l) (PV.X ω) =
          ∑ r : Fin d, B j r * P.X ω r := by
        intro ω
        have h1 : innerVec (fun l => A j l) (PV.X ω) = ((A * Aplus) *ᵥ P.X ω) j := by
          rw [← Matrix.mulVec_mulVec]
          rfl
        rw [h1]
        have h2 : P.X ω j - ((A * Aplus) *ᵥ P.X ω) j = ((1 - A * Aplus) *ᵥ P.X ω) j := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
        exact h2
      have hdiff_memLp : MemLp (fun ω => P.X ω j - innerVec (fun l => A j l) (PV.X ω)) 2 P.μ := by
        have hEq : (fun ω => P.X ω j - innerVec (fun l => A j l) (PV.X ω)) =
            (fun ω => ∑ r : Fin d, B j r * P.X ω r) := funext hdiff_eq
        rw [hEq]
        exact memLp_two_finset_sum Finset.univ (fun r _ => memLp_two_const_mul _ (hY_memLp r))
      have hint_rs : ∀ r s : Fin d,
          Integrable (fun ω => (B j r * B j s) * (P.X ω r * P.X ω s)) P.μ :=
        fun r s => (integrable_mul_of_memLp_two (hY_memLp r) (hY_memLp s)).const_mul _
      have hsq_zero : ∫ ω, (P.X ω j - innerVec (fun l => A j l) (PV.X ω)) ^ 2 ∂P.μ = 0 := by
        have hexp : ∀ ω, (P.X ω j - innerVec (fun l => A j l) (PV.X ω)) ^ 2 =
            ∑ r : Fin d, ∑ s : Fin d, (B j r * B j s) * (P.X ω r * P.X ω s) := by
          intro ω
          rw [hdiff_eq ω, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => by ring)
        calc
          ∫ ω, (P.X ω j - innerVec (fun l => A j l) (PV.X ω)) ^ 2 ∂P.μ
              = ∫ ω, (∑ r : Fin d, ∑ s : Fin d,
                  (B j r * B j s) * (P.X ω r * P.X ω s)) ∂P.μ := by
                congr 1; funext ω; exact hexp ω
          _ = ∑ r : Fin d, ∫ ω, (∑ s : Fin d,
                (B j r * B j s) * (P.X ω r * P.X ω s)) ∂P.μ :=
              integral_finset_sum' Finset.univ (fun r _ =>
                integrable_finset_sum' Finset.univ (fun s _ => hint_rs r s))
          _ = ∑ r : Fin d, ∑ s : Fin d,
                ∫ ω, (B j r * B j s) * (P.X ω r * P.X ω s) ∂P.μ := by
              refine Finset.sum_congr rfl (fun r _ =>
                integral_finset_sum' Finset.univ (fun s _ => hint_rs r s))
          _ = ∑ r : Fin d, ∑ s : Fin d, B j r * R r s * B j s := by
              refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
              rw [integral_const_mul, hcov r s]; ring
          _ = (B * R * Bᵀ) j j := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
          _ = ((B * A) * (B * A)ᵀ) j j := by
              rw [← _hdecomp, Matrix.transpose_mul]
              simp only [Matrix.mul_assoc]
          _ = 0 := by
              rw [hBA, Matrix.zero_mul, Matrix.zero_apply]
      have hae_sq : (fun ω => (P.X ω j - innerVec (fun l => A j l) (PV.X ω)) ^ 2) =ᵐ[P.μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall (fun ω => sq_nonneg _))
          hdiff_memLp.integrable_sq).mp hsq_zero
      have hae_eq : (fun ω => innerVec (fun l => A j l) (PV.X ω)) =ᵐ[P.μ] (fun ω => P.X ω j) := by
        filter_upwards [hae_sq] with ω hω
        have h0 : P.X ω j - innerVec (fun l => A j l) (PV.X ω) = 0 :=
          sq_eq_zero_iff.mp hω
        linarith
      rw [Measure.map_congr hae_eq]
      exact hmarg j
    exact ⟨PV, hV_memLp, hV_mean, hV_cov, hV_marg⟩
  · rintro ⟨P, hmemLp, _hmean, hcov, hmarg⟩
    have : IsProbabilityMeasure P.μ := P.isProbability
    let Xd : P.Ω → Fin d → ℝ := fun ω j => innerVec (fun l => A j l) (P.X ω)
    have hXd_meas : Measurable Xd :=
      Measurable.of_eval (fun j =>
        Finset.measurable_sum Finset.univ (fun l _ =>
          measurable_const.mul ((measurable_pi_apply l).comp P.measurable)))
    let Q : RandomVariable (Fin d → ℝ) :=
      { Ω := P.Ω
        measurableSpace := P.measurableSpace
        μ := P.μ
        X := Xd
        measurable := hXd_meas
        isProbability := P.isProbability }
    refine ⟨Q, hmarg, ?_⟩
    intro i j
    have hint_lm : ∀ l m : Fin k,
        Integrable (fun ω => (A i l * A j m) * (P.X ω l * P.X ω m)) P.μ :=
      fun l m => (integrable_mul_of_memLp_two (hmemLp l) (hmemLp m)).const_mul _
    have hexp : ∀ ω, Q.X ω i * Q.X ω j =
        ∑ l : Fin k, ∑ m : Fin k, (A i l * A j m) * (P.X ω l * P.X ω m) := by
      intro ω
      change (∑ l : Fin k, A i l * P.X ω l) * (∑ m : Fin k, A j m * P.X ω m) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => by ring)
    calc
      ∫ ω, Q.X ω i * Q.X ω j ∂Q.μ
          = ∫ ω, (∑ l : Fin k, ∑ m : Fin k,
              (A i l * A j m) * (P.X ω l * P.X ω m)) ∂P.μ := by
            congr 1; funext ω; exact hexp ω
      _ = ∑ l : Fin k, ∫ ω, (∑ m : Fin k,
            (A i l * A j m) * (P.X ω l * P.X ω m)) ∂P.μ :=
          integral_finset_sum' Finset.univ (fun l _ =>
            integrable_finset_sum' Finset.univ (fun m _ => hint_lm l m))
      _ = ∑ l : Fin k, ∑ m : Fin k,
            ∫ ω, (A i l * A j m) * (P.X ω l * P.X ω m) ∂P.μ := by
          refine Finset.sum_congr rfl (fun l _ =>
            integral_finset_sum' Finset.univ (fun m _ => hint_lm l m))
      _ = ∑ l : Fin k, ∑ m : Fin k,
            (A i l * A j m) * (1 : Matrix (Fin k) (Fin k) ℝ) l m := by
          refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun m _ => ?_))
          rw [integral_const_mul, hcov l m]
      _ = ∑ l : Fin k, A i l * A j l := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [Finset.sum_eq_single l]
          · simp
          · intro m _ hml
            simp [Ne.symm hml]
          · intro hl; exact absurd (Finset.mem_univ l) hl
      _ = (A * Aᵀ) i j := by
          simp [Matrix.mul_apply]
      _ = R i j := by rw [_hdecomp]

private lemma sum_fin_dite_lt {m d : ℕ} (hmd : m ≤ d) (f : Fin m → ℝ) :
    (∑ i : Fin d, if hi : i.val < m then f ⟨i.val, hi⟩ else 0) = ∑ i : Fin m, f i := by
  let emb : Fin m ↪ Fin d :=
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmd⟩,
      fun a b h => Fin.ext (by
        have h' : (⟨a.val, Nat.lt_of_lt_of_le a.isLt hmd⟩ : Fin d).val =
            (⟨b.val, Nat.lt_of_lt_of_le b.isLt hmd⟩ : Fin d).val := congrArg Fin.val h
        exact h')⟩
  have hmap :
      ∑ i : Fin m, f i =
        ∑ i ∈ Finset.univ.map emb, if hi : i.val < m then f ⟨i.val, hi⟩ else 0 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp [emb]
    split_ifs with hlt
    · rfl
    · exact absurd i.isLt hlt
  rw [hmap]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi_not => ?_)
  have hnotlt : ¬ i.val < m := by
    intro hlt
    apply hi_not
    rw [Finset.mem_map]
    exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp [hnotlt]

/-- Section 2, Lemma `lem:pad`: block-diagonal padding by an identity block
preserves incompatibility. -/
theorem correlationMatrix_padding_incompatibility
    (F : Measure ℝ) (hF : StandardizedLaw F)
    {m d : ℕ}
    (_hmd : m ≤ d)
    {M : Matrix (Fin m) (Fin m) ℝ}
    (_hM : CorrelationMatrix m M)
    (_hnot : ¬ MarginCompatible F hF m M) :
    CorrelationMatrix d (padMatrix M d) ∧
      ¬ MarginCompatible F hF d (padMatrix M d) := by
  have hsymm : (padMatrix M d).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, padMatrix]
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · simp only [hi, hj, ↓reduceDIte]
      have h := congrFun (congrFun _hM.1 ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simpa [Matrix.conjTranspose_apply] using h
    · have hne : j ≠ i := fun h => hj (h ▸ hi)
      simp [hi, hj, hne]
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hne]
    · by_cases hji : j = i
      · subst hji; simp [hi]
      · have hij : i ≠ j := Ne.symm hji
        simp [hi, hj, hji, hij]
  have hdiag : ∀ i : Fin d, padMatrix M d i i = 1 := by
    intro i
    simp only [padMatrix]
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
      exact _hM.2.2 ⟨i.val, hi⟩
    · simp [hi]
  have hpsd : Matrix.PosSemidef (padMatrix M d) := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, ?_⟩
    intro x
    let x' : Fin m → ℝ := fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt _hmd⟩
    have hMnn : 0 ≤ star x' ⬝ᵥ (M *ᵥ x') :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp _hM.2.1).2 x'
    have hsplit :
        star x ⬝ᵥ (padMatrix M d *ᵥ x) =
          (star x' ⬝ᵥ (M *ᵥ x')) +
            ∑ i : Fin d, if i.val < m then 0 else x i ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      have h1 :
          ∑ i : Fin d, ∑ j : Fin d, x i * (padMatrix M d i j * x j) =
            (∑ i : Fin d, if hi : i.val < m then
                ∑ j : Fin d, if hj : j.val < m then
                  x i * (M ⟨i.val, hi⟩ ⟨j.val, hj⟩ * x j) else 0
              else 0) +
            ∑ i : Fin d, if i.val < m then 0 else x i ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : j.val < m
          · simp [padMatrix, hi, hj]
          · simp [padMatrix, hi, hj]
        · simp only [hi, ↓reduceDIte, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single i]
          · simp [padMatrix, hi, sq]
          · intro j _ hji
            have hij : i ≠ j := Ne.symm hji
            simp [padMatrix, hi, hij]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
      rw [h1]
      congr 1
      have hinner :
          ∀ (i : Fin d) (hi : i.val < m),
            (∑ j : Fin d, if hj : j.val < m then
                x i * (M ⟨i.val, hi⟩ ⟨j.val, hj⟩ * x j) else 0) =
              ∑ j : Fin m, x i * (M ⟨i.val, hi⟩ j * x' j) := fun i hi =>
        sum_fin_dite_lt _hmd (fun j : Fin m => x i * (M ⟨i.val, hi⟩ j * x' j))
      calc
        ∑ i : Fin d, (if hi : i.val < m then
            ∑ j : Fin d, if hj : j.val < m then
              x i * (M ⟨i.val, hi⟩ ⟨j.val, hj⟩ * x j) else 0
          else 0)
            = ∑ i : Fin d, (if hi : i.val < m then
                ∑ j : Fin m, x' ⟨i.val, hi⟩ * (M ⟨i.val, hi⟩ j * x' j)
              else 0) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases hi : i.val < m
              · simp only [hi, ↓reduceDIte, hinner i hi, x']
              · simp only [hi, ↓reduceDIte]
        _ = ∑ i : Fin m, ∑ j : Fin m, x' i * (M i j * x' j) :=
            sum_fin_dite_lt _hmd (fun i : Fin m => ∑ j : Fin m, x' i * (M i j * x' j))
    rw [hsplit]
    have htail : 0 ≤ ∑ i : Fin d, if i.val < m then 0 else x i ^ 2 :=
      Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)
    linarith
  refine ⟨⟨hsymm, hpsd, hdiag⟩, ?_⟩
  rintro ⟨P, hmarg, hcov⟩
  apply _hnot
  let proj : (Fin d → ℝ) → (Fin m → ℝ) := fun v i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt _hmd⟩
  have hproj_meas : Measurable (fun ω => proj (P.X ω)) :=
    Measurable.of_eval (fun i => by
      change Measurable ((fun v : Fin d → ℝ => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt _hmd⟩) ∘ P.X)
      exact (measurable_pi_apply ⟨i.val, Nat.lt_of_lt_of_le i.isLt _hmd⟩).comp P.measurable)
  refine ⟨{ Ω := P.Ω
            measurableSpace := P.measurableSpace
            μ := P.μ
            X := fun ω => proj (P.X ω)
            measurable := hproj_meas
            isProbability := P.isProbability }, ?_, ?_⟩
  · intro j
    exact hmarg ⟨j.val, Nat.lt_of_lt_of_le j.isLt _hmd⟩
  · intro i j
    have h := hcov ⟨i.val, Nat.lt_of_lt_of_le i.isLt _hmd⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt _hmd⟩
    simpa [proj, padMatrix, i.isLt, j.isLt] using h

/-- Sections 3 and 4: the common quartic-identity obstruction. If a positive
weighted fourth-power identity holds for spanning unit vectors and the fourth
moment of the standardized margin is too small, their Gram matrix is not
compatible. -/
theorem quartic_identity_incompatibility
    (F : Measure ℝ) (hF : StandardizedLaw F)
    {n k : ℕ}
    (a : Fin n → Fin k → ℝ)
    (w : Fin n → ℝ)
    (c q : ℝ)
    (_hunit : ∀ i, IsUnitVector (a i))
    (_hspan : SpansFin a)
    (_hw : ∀ i, 0 < w i)
    (_hc : 0 < c)
    (_hq : Integrable (fun x : ℝ => x ^ 4) F)
    (_hfourth : ∫ x, x ^ 4 ∂F = q)
    (_hquartic :
      ∀ x : Fin k → ℝ,
        ∑ i, w i * innerVec (a i) x ^ 4 =
          c * (∑ j, x j ^ 2) ^ 2)
    (_hsmall : q * (∑ i, w i) / c < (k : ℝ) ^ 2) :
    ¬ MarginCompatible F hF n (gramMatrix a) := by
  intro hcompat
  let A : Matrix (Fin n) (Fin k) ℝ := fun i j => a i j
  have hAA : A * Aᵀ = gramMatrix a := by
    ext i j
    rfl
  have hpsd : Matrix.PosSemidef (A * Aᵀ) := posSemidef_mul_transpose A
  have hcorr : CorrelationMatrix n (gramMatrix a) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hAA]; exact hpsd.isHermitian
    · rw [← hAA]; exact hpsd
    · intro i
      have hu : ∑ l : Fin k, a i l ^ 2 = 1 := _hunit i
      simpa [gramMatrix, innerVec, sq] using hu
  have hrangeT : LinearMap.range (Matrix.mulVecLin Aᵀ) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← _hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    change ∑ l : Fin n, a l j * (Pi.single i (1 : ℝ) : Fin n → ℝ) l = a i j
    simp [Pi.single_apply]
  have hArankT : Aᵀ.rank = k := by
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Aᵀ)) = k
    rw [hrangeT, finrank_top, Module.finrank_fin_fun]
  have hArank : A.rank = k := (Matrix.rank_transpose A).symm.trans hArankT
  have hsurjT : Function.Surjective (Matrix.mulVecLin Aᵀ) := by
    intro y
    have hy : y ∈ LinearMap.range (Matrix.mulVecLin Aᵀ) := by
      rw [hrangeT]; exact Submodule.mem_top
    exact hy
  have hrangeG :
      LinearMap.range (Matrix.mulVecLin (A * Aᵀ)) =
        LinearMap.range (Matrix.mulVecLin A) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨Aᵀ *ᵥ x, ?_⟩
      change A *ᵥ (Aᵀ *ᵥ x) = (A * Aᵀ) *ᵥ x
      rw [Matrix.mulVec_mulVec]
    · rintro _ ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := hsurjT z
      refine ⟨x, ?_⟩
      change (A * Aᵀ) *ᵥ x = A *ᵥ z
      rw [← Matrix.mulVec_mulVec]
      exact congrArg (Matrix.mulVec A) hx
  have hRrank : (gramMatrix a).rank = k := by
    rw [← hAA]
    change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (A * Aᵀ))) = k
    rw [hrangeG]
    exact hArank
  obtain ⟨P, hmemLp, _hmean, hcov, hmarg⟩ :=
    (rank_decomposition_compatibility_iff F hF (gramMatrix a) A hcorr hRrank hArank hAA).mp
      hcompat
  have : IsProbabilityMeasure P.μ := P.isProbability
  have hlin_meas : ∀ i : Fin n, Measurable (fun ω => innerVec (a i) (P.X ω)) := by
    intro i
    refine Finset.measurable_sum Finset.univ (fun l _ => ?_)
    exact measurable_const.mul ((measurable_pi_apply l).comp P.measurable)
  have hint4 : ∀ i : Fin n, Integrable (fun ω => innerVec (a i) (P.X ω) ^ 4) P.μ := by
    intro i
    have hF4 : Integrable (fun x : ℝ => x ^ 4)
        (Measure.map (fun ω => innerVec (a i) (P.X ω)) P.μ) := by
      rw [hmarg i]; exact _hq
    exact (integrable_map_measure hF4.aestronglyMeasurable (hlin_meas i).aemeasurable).mp hF4
  have hval4 : ∀ i : Fin n, ∫ ω, innerVec (a i) (P.X ω) ^ 4 ∂P.μ = q := by
    intro i
    have h1 := integral_map (hlin_meas i).aemeasurable
      (f := fun x : ℝ => x ^ 4) (by rw [hmarg i]; exact _hq.aestronglyMeasurable)
    rw [hmarg i, _hfourth] at h1
    exact h1.symm
  let S : P.Ω → ℝ := fun ω => ∑ j : Fin k, P.X ω j ^ 2
  have hS_int : Integrable S P.μ :=
    integrable_finset_sum' Finset.univ (fun j _ => (hmemLp j).integrable_sq)
  have hS_val : ∫ ω, S ω ∂P.μ = (k : ℝ) := by
    have h1 : ∫ ω, (∑ j : Fin k, P.X ω j ^ 2) ∂P.μ =
        ∑ j : Fin k, ∫ ω, P.X ω j ^ 2 ∂P.μ :=
      integral_finset_sum' Finset.univ (fun j _ => (hmemLp j).integrable_sq)
    change ∫ ω, (∑ j : Fin k, P.X ω j ^ 2) ∂P.μ = (k : ℝ)
    rw [h1]
    have hterm : ∀ j : Fin k, ∫ ω, P.X ω j ^ 2 ∂P.μ = 1 := by
      intro j
      simpa [sq] using hcov j j
    simp [hterm]
  have hS2_eq : ∀ ω, S ω ^ 2 = c⁻¹ * ∑ i : Fin n, w i * innerVec (a i) (P.X ω) ^ 4 := by
    intro ω
    have hq := _hquartic (P.X ω)
    have hcne : c ≠ 0 := _hc.ne'
    calc
      S ω ^ 2 = c⁻¹ * (c * S ω ^ 2) := by field_simp
      _ = c⁻¹ * ∑ i : Fin n, w i * innerVec (a i) (P.X ω) ^ 4 := by rw [← hq]
  have hS2_int : Integrable (fun ω => S ω ^ 2) P.μ := by
    have hsum_int : Integrable (fun ω => ∑ i : Fin n, w i * innerVec (a i) (P.X ω) ^ 4) P.μ :=
      integrable_finset_sum' Finset.univ (fun i _ => (hint4 i).const_mul (w i))
    have hEq : (fun ω => S ω ^ 2) =
        fun ω => c⁻¹ * ∑ i : Fin n, w i * innerVec (a i) (P.X ω) ^ 4 := funext hS2_eq
    rw [hEq]
    exact hsum_int.const_mul c⁻¹
  have hS2_val : ∫ ω, S ω ^ 2 ∂P.μ = q * (∑ i : Fin n, w i) / c := by
    calc
      ∫ ω, S ω ^ 2 ∂P.μ
          = ∫ ω, c⁻¹ * (∑ i : Fin n, w i * innerVec (a i) (P.X ω) ^ 4) ∂P.μ := by
            congr 1; funext ω; exact hS2_eq ω
      _ = c⁻¹ * ∫ ω, (∑ i : Fin n, w i * innerVec (a i) (P.X ω) ^ 4) ∂P.μ :=
          integral_const_mul c⁻¹ _
      _ = c⁻¹ * ∑ i : Fin n, ∫ ω, w i * innerVec (a i) (P.X ω) ^ 4 ∂P.μ := by
          rw [integral_finset_sum' Finset.univ (fun i _ => (hint4 i).const_mul (w i))]
      _ = c⁻¹ * ∑ i : Fin n, w i * q := by
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [integral_const_mul, hval4 i]
      _ = q * (∑ i : Fin n, w i) / c := by
          rw [← Finset.sum_mul]
          ring
  have hvar_nonneg : 0 ≤ ∫ ω, (S ω - (k : ℝ)) ^ 2 ∂P.μ :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hvar_exp :
      ∫ ω, (S ω - (k : ℝ)) ^ 2 ∂P.μ =
        (∫ ω, S ω ^ 2 ∂P.μ) - 2 * (k : ℝ) * (∫ ω, S ω ∂P.μ) + (k : ℝ) ^ 2 := by
    have h1 : (fun ω => (S ω - (k : ℝ)) ^ 2) =
        fun ω => (S ω ^ 2 - (2 * (k : ℝ)) * S ω) + (k : ℝ) ^ 2 := by
      funext ω; ring
    rw [h1]
    have hsub_int : Integrable (fun ω => S ω ^ 2 - (2 * (k : ℝ)) * S ω) P.μ :=
      hS2_int.sub (hS_int.const_mul _)
    rw [integral_add hsub_int (integrable_const _),
        integral_sub hS2_int (hS_int.const_mul _),
        integral_const_mul, integral_const]
    simp [smul_eq_mul]
  rw [hvar_exp, hS2_val, hS_val] at hvar_nonneg
  linarith

/-- The eleven coefficient vectors occurring in Reznick's identity. -/
noncomputable def reznickCoefficientVectors : Fin 11 → Fin 4 → ℝ :=
  ![![1, 1, 1, 1],
    ![3, -1, -1, -1],
    ![-1, 3, -1, -1],
    ![-1, -1, 3, -1],
    ![-1, -1, -1, 3],
    ![1 + Real.sqrt 2, 1 + Real.sqrt 2, 1 - Real.sqrt 2, 1 - Real.sqrt 2],
    ![1 + Real.sqrt 2, 1 - Real.sqrt 2, 1 + Real.sqrt 2, 1 - Real.sqrt 2],
    ![1 + Real.sqrt 2, 1 - Real.sqrt 2, 1 - Real.sqrt 2, 1 + Real.sqrt 2],
    ![1 - Real.sqrt 2, 1 + Real.sqrt 2, 1 + Real.sqrt 2, 1 - Real.sqrt 2],
    ![1 - Real.sqrt 2, 1 + Real.sqrt 2, 1 - Real.sqrt 2, 1 + Real.sqrt 2],
    ![1 - Real.sqrt 2, 1 - Real.sqrt 2, 1 + Real.sqrt 2, 1 + Real.sqrt 2]]

/-- The normalized vectors used in the eleven-term quartic identity. -/
noncomputable def reznickVectors : Fin 11 → Fin 4 → ℝ :=
  fun i j =>
    reznickCoefficientVectors i j /
      Real.sqrt (∑ l, reznickCoefficientVectors i l ^ 2)

/-- The weights `1/16` for the first normalized vector and `3/32` for each of
the remaining ten normalized vectors. -/
noncomputable def reznickWeights : Fin 11 → ℝ :=
  fun i => if i = 0 then 1 / 16 else 3 / 32

private lemma sum_fin11 (f : Fin 11 → ℝ) :
    ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp [Fin.sum_univ_succ]
  ring

private lemma reznick_norm_sq (i : Fin 11) :
    ∑ l : Fin 4, reznickCoefficientVectors i l ^ 2 = if i = 0 then 4 else 12 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    simp [Fin.sum_univ_four, reznickCoefficientVectors] <;>
    nlinarith [h2]

/-- Section 3, equations `eq:reznick` and `eq:cub11`: the normalized
eleven-vector configuration has weights summing to one, consists of spanning
unit vectors, and satisfies the weighted quartic identity with constant
`1/8`. -/
theorem reznick11_quartic_identity :
    (∑ i, reznickWeights i = 1) ∧
    (∀ i, IsUnitVector (reznickVectors i)) ∧
    SpansFin reznickVectors ∧
    (∀ x : Fin 4 → ℝ,
      ∑ i, reznickWeights i * innerVec (reznickVectors i) x ^ 4 =
        (1 / 8 : ℝ) * (∑ j, x j ^ 2) ^ 2) := by
  have hsum_w : ∑ i : Fin 11, reznickWeights i = 1 := by
    rw [sum_fin11]
    simp [reznickWeights]
    norm_num
  have hunit : ∀ i : Fin 11, IsUnitVector (reznickVectors i) := by
    intro i
    dsimp [IsUnitVector, reznickVectors]
    have hni := reznick_norm_sq i
    have hpos : 0 < ∑ l : Fin 4, reznickCoefficientVectors i l ^ 2 := by
      rw [hni]; split_ifs <;> norm_num
    have hsq : Real.sqrt (∑ l : Fin 4, reznickCoefficientVectors i l ^ 2) ^ 2 =
        ∑ l : Fin 4, reznickCoefficientVectors i l ^ 2 := Real.sq_sqrt hpos.le
    calc
      ∑ j : Fin 4,
          (reznickCoefficientVectors i j /
            Real.sqrt (∑ l : Fin 4, reznickCoefficientVectors i l ^ 2)) ^ 2
          = (∑ j : Fin 4, reznickCoefficientVectors i j ^ 2) /
              Real.sqrt (∑ l : Fin 4, reznickCoefficientVectors i l ^ 2) ^ 2 := by
            simp only [div_pow, Finset.sum_div]
      _ = (∑ j : Fin 4, reznickCoefficientVectors i j ^ 2) /
            (∑ l : Fin 4, reznickCoefficientVectors i l ^ 2) := by rw [hsq]
      _ = 1 := div_self hpos.ne'
  have hspan : SpansFin reznickVectors := by
    rw [SpansFin, eq_top_iff]
    intro x _
    have hmem_coeff : ∀ i : Fin 11,
        reznickCoefficientVectors i ∈ Submodule.span ℝ (Set.range reznickVectors) := by
      intro i
      have hni := reznick_norm_sq i
      have hpos : 0 < ∑ l : Fin 4, reznickCoefficientVectors i l ^ 2 := by
        rw [hni]; split_ifs <;> norm_num
      have hne : Real.sqrt (∑ l : Fin 4, reznickCoefficientVectors i l ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr hpos).ne'
      have heq : reznickCoefficientVectors i =
          Real.sqrt (∑ l : Fin 4, reznickCoefficientVectors i l ^ 2) • reznickVectors i := by
        ext j
        simp [reznickVectors, smul_eq_mul, mul_div_cancel₀ _ hne]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hbasis : ∀ j : Fin 4,
        Pi.single j (1 : ℝ) ∈ Submodule.span ℝ (Set.range reznickVectors) := by
      intro j
      fin_cases j
      · have h : (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) =
            (1 / 4 : ℝ) • (reznickCoefficientVectors 0 + reznickCoefficientVectors 1) := by
          ext k; fin_cases k <;> simp [reznickCoefficientVectors]; norm_num
        change (Pi.single (0 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) ∈ _
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem_coeff 0) (hmem_coeff 1))
      · have h : (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) =
            (1 / 4 : ℝ) • (reznickCoefficientVectors 0 + reznickCoefficientVectors 2) := by
          ext k; fin_cases k <;> simp [reznickCoefficientVectors]; norm_num
        change (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) ∈ _
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem_coeff 0) (hmem_coeff 2))
      · have h : (Pi.single (2 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) =
            (1 / 4 : ℝ) • (reznickCoefficientVectors 0 + reznickCoefficientVectors 3) := by
          ext k; fin_cases k <;> simp [reznickCoefficientVectors]; norm_num
        change (Pi.single (2 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) ∈ _
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem_coeff 0) (hmem_coeff 3))
      · have h : (Pi.single (3 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) =
            (1 / 4 : ℝ) • (reznickCoefficientVectors 0 + reznickCoefficientVectors 4) := by
          ext k; fin_cases k <;> simp [reznickCoefficientVectors]; norm_num
        change (Pi.single (3 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) ∈ _
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem_coeff 0) (hmem_coeff 4))
    have hx : x = ∑ j : Fin 4, x j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hbasis j))
  have hquartic : ∀ x : Fin 4 → ℝ,
      ∑ i : Fin 11, reznickWeights i * innerVec (reznickVectors i) x ^ 4 =
        (1 / 8 : ℝ) * (∑ j : Fin 4, x j ^ 2) ^ 2 := by
    intro x
    have hterm : ∀ i : Fin 11,
        reznickWeights i * innerVec (reznickVectors i) x ^ 4 =
          (if i = 0 then (6 : ℝ) / 1536 else (1 : ℝ) / 1536) *
            innerVec (reznickCoefficientVectors i) x ^ 4 := by
      intro i
      have hni := reznick_norm_sq i
      have hlin : innerVec (reznickVectors i) x =
          innerVec (reznickCoefficientVectors i) x /
            Real.sqrt (∑ l : Fin 4, reznickCoefficientVectors i l ^ 2) := by
        simp only [innerVec, reznickVectors, div_mul_eq_mul_div, Finset.sum_div]
      rw [hlin, div_pow]
      by_cases hi : i = 0
      · subst hi
        have h4 : Real.sqrt (∑ l : Fin 4, reznickCoefficientVectors 0 l ^ 2) ^ 4 = 16 := by
          rw [hni]; simp only [↓reduceIte]
          have hsq : Real.sqrt 4 ^ 2 = 4 := Real.sq_sqrt (by norm_num)
          calc Real.sqrt 4 ^ 4 = (Real.sqrt 4 ^ 2) ^ 2 := by ring
            _ = 16 := by rw [hsq]; norm_num
        rw [h4]; simp only [reznickWeights, ↓reduceIte]; ring
      · have h12 : Real.sqrt (∑ l : Fin 4, reznickCoefficientVectors i l ^ 2) ^ 4 = 144 := by
          rw [hni]; simp only [hi, ↓reduceIte]
          have hsq : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
          calc Real.sqrt 12 ^ 4 = (Real.sqrt 12 ^ 2) ^ 2 := by ring
            _ = 144 := by rw [hsq]; norm_num
        rw [h12]; simp only [reznickWeights, hi, ↓reduceIte]; ring
    simp_rw [hterm]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    set a := x 0
    set b := x 1
    set c := x 2
    set d := x 3
    set s := Real.sqrt 2
    have hpoly :
        (6 * (a + b + c + d) ^ 4 +
          (3 * a - b - c - d) ^ 4 +
          (-a + 3 * b - c - d) ^ 4 +
          (-a - b + 3 * c - d) ^ 4 +
          (-a - b - c + 3 * d) ^ 4 +
          ((1 + s) * a + (1 + s) * b + (1 - s) * c + (1 - s) * d) ^ 4 +
          ((1 + s) * a + (1 - s) * b + (1 + s) * c + (1 - s) * d) ^ 4 +
          ((1 + s) * a + (1 - s) * b + (1 - s) * c + (1 + s) * d) ^ 4 +
          ((1 - s) * a + (1 + s) * b + (1 + s) * c + (1 - s) * d) ^ 4 +
          ((1 - s) * a + (1 + s) * b + (1 - s) * c + (1 + s) * d) ^ 4 +
          ((1 - s) * a + (1 - s) * b + (1 + s) * c + (1 + s) * d) ^ 4) =
          192 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 := by
      linear_combination
        ((6 * s ^ 2 + 48) * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) +
          (36 * s ^ 2 + 96) *
            (a ^ 2 * b ^ 2 + a ^ 2 * c ^ 2 + a ^ 2 * d ^ 2 +
              b ^ 2 * c ^ 2 + b ^ 2 * d ^ 2 + c ^ 2 * d ^ 2) +
          (-8 * s ^ 2 + 32) *
            (a ^ 3 * (b + c + d) + b ^ 3 * (a + c + d) +
              c ^ 3 * (a + b + d) + d ^ 3 * (a + b + c)) +
          (-24 * s ^ 2 - 96) *
            (a ^ 2 * (b * c + b * d + c * d) + b ^ 2 * (a * c + a * d + c * d) +
              c ^ 2 * (a * b + a * d + b * d) + d ^ 2 * (a * b + a * c + b * c)) +
          144 * s ^ 2 * a * b * c * d) * h2
    have hlhs :
        (∑ i : Fin 11,
            (if i = 0 then (6 : ℝ) / 1536 else (1 : ℝ) / 1536) *
              innerVec (reznickCoefficientVectors i) x ^ 4) =
          (1 / 1536 : ℝ) *
            (6 * (a + b + c + d) ^ 4 +
              (3 * a - b - c - d) ^ 4 +
              (-a + 3 * b - c - d) ^ 4 +
              (-a - b + 3 * c - d) ^ 4 +
              (-a - b - c + 3 * d) ^ 4 +
              ((1 + s) * a + (1 + s) * b + (1 - s) * c + (1 - s) * d) ^ 4 +
              ((1 + s) * a + (1 - s) * b + (1 + s) * c + (1 - s) * d) ^ 4 +
              ((1 + s) * a + (1 - s) * b + (1 - s) * c + (1 + s) * d) ^ 4 +
              ((1 - s) * a + (1 + s) * b + (1 + s) * c + (1 - s) * d) ^ 4 +
              ((1 - s) * a + (1 + s) * b + (1 - s) * c + (1 + s) * d) ^ 4 +
              ((1 - s) * a + (1 - s) * b + (1 + s) * c + (1 + s) * d) ^ 4) := by
      rw [sum_fin11]
      simp only [innerVec, Fin.sum_univ_four, reznickCoefficientVectors]
      simp [a, b, c, d, s]
      ring
    rw [hlhs, hpoly]
    simp only [Fin.sum_univ_four, a, b, c, d]
    ring
  exact ⟨hsum_w, hunit, hspan, hquartic⟩

/-- Section 3, Theorem `thm:11`: for every dimension at least eleven, the
Spearman-compatible set is not the full elliptope. -/
theorem spearman_incompatibility_of_dim_ge_eleven
    (d : ℕ) (_hd : 11 ≤ d) :
    spearmanSet d ≠ elliptope d := by
  obtain ⟨hsum_w, hunit, hspan, hquartic⟩ := reznick11_quartic_identity
  have hw : ∀ i : Fin 11, 0 < reznickWeights i := by
    intro i; dsimp [reznickWeights]; split_ifs <;> norm_num
  have hq4 : Integrable (fun x : ℝ => x ^ 4) uniformLaw := uniformLaw_integrable_pow 4
  have hnot11 : ¬ MarginCompatible uniformLaw uniformLawStandardized 11
      (gramMatrix reznickVectors) := by
    refine quartic_identity_incompatibility uniformLaw uniformLawStandardized
      reznickVectors reznickWeights (1 / 8) (9 / 5) hunit hspan hw (by norm_num)
      hq4 uniformLaw_moments.2 hquartic ?_
    rw [hsum_w]; norm_num
  have hcorr11 : CorrelationMatrix 11 (gramMatrix reznickVectors) := by
    let A : Matrix (Fin 11) (Fin 4) ℝ := fun i j => reznickVectors i j
    have hAA : A * Aᵀ = gramMatrix reznickVectors := by
      ext i j
      rfl
    have hpsd : Matrix.PosSemidef (A * Aᵀ) := posSemidef_mul_transpose A
    refine ⟨?_, ?_, ?_⟩
    · rw [← hAA]; exact hpsd.isHermitian
    · rw [← hAA]; exact hpsd
    · intro i
      have hu : ∑ l : Fin 4, reznickVectors i l ^ 2 = 1 := hunit i
      simpa [gramMatrix, innerVec, sq] using hu
  obtain ⟨hcorrd, hnotd⟩ :=
    correlationMatrix_padding_incompatibility uniformLaw uniformLawStandardized _hd hcorr11 hnot11
  intro heq
  have hmemP : padMatrix (gramMatrix reznickVectors) d ∈ elliptope d := hcorrd
  rw [← heq] at hmemP
  exact hnotd hmemP

/-- The uniform angle law on `[0, 2π)`. -/
noncomputable def arcsineAngleLaw : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ •
    (volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi))

/-- The standardized arcsine law, defined as the law of `√2 cos Θ` for
`Θ` uniform on `[0, 2π)`. -/
noncomputable def arcsineLaw : Measure ℝ :=
  Measure.map (fun θ : ℝ => Real.sqrt 2 * Real.cos θ) arcsineAngleLaw

private lemma two_mul_pi_pos : 0 < 2 * Real.pi :=
  mul_pos two_pos Real.pi_pos

private lemma arcsineAngleLaw_isProbability : IsProbabilityMeasure arcsineAngleLaw := by
  have hlen :
      (volume : Measure ℝ) (Set.Ico 0 (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Ico, sub_zero]
  refine ⟨?_⟩
  rw [arcsineAngleLaw, smul_apply, Measure.restrict_apply_univ, hlen, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr two_mul_pi_pos).ne' ENNReal.ofReal_ne_top

private lemma arcsineAngleLaw_integrable_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g arcsineAngleLaw := by
  have hscale : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact (ENNReal.ofReal_pos.mpr two_mul_pi_pos).ne'
  have hIcc : IntegrableOn g (Set.Icc 0 (2 * Real.pi)) volume :=
    hg.integrableOn_Icc
  have hIco : IntegrableOn g (Set.Ico 0 (2 * Real.pi)) volume :=
    hIcc.mono_set Set.Ico_subset_Icc_self
  simpa [arcsineAngleLaw] using hIco.smul_measure hscale

private lemma arcsineAngleLaw_integral_of_continuous {g : ℝ → ℝ} (_hg : Continuous g) :
    ∫ θ, g θ ∂arcsineAngleLaw = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
  rw [arcsineAngleLaw, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal two_mul_pi_pos.le, smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le two_mul_pi_pos.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ico_eq_integral_Ioo]

private lemma arcsineLaw_integrable_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f arcsineLaw := by
  have hφ : Measurable (fun θ : ℝ => Real.sqrt 2 * Real.cos θ) :=
    (continuous_const.mul Real.continuous_cos).measurable
  have hcomp : Integrable (fun θ : ℝ => f (Real.sqrt 2 * Real.cos θ)) arcsineAngleLaw :=
    arcsineAngleLaw_integrable_of_continuous (hf.comp (continuous_const.mul Real.continuous_cos))
  exact (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mpr hcomp

private lemma arcsineLaw_integral_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂arcsineLaw =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (Real.sqrt 2 * Real.cos θ) := by
  have hφ : Measurable (fun θ : ℝ => Real.sqrt 2 * Real.cos θ) :=
    (continuous_const.mul Real.continuous_cos).measurable
  rw [arcsineLaw, integral_map hφ.aemeasurable hf.aestronglyMeasurable]
  exact arcsineAngleLaw_integral_of_continuous (hf.comp (continuous_const.mul Real.continuous_cos))

private lemma intervalIntegral_cos_mul (m : ℕ) (hm : m ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => Real.sin ((m : ℝ) * t) / (m : ℝ))
        (Real.cos ((m : ℝ) * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * t) (m : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin ((m : ℝ) * t))
        (Real.cos ((m : ℝ) * θ) * (m : ℝ)) θ :=
      (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ h1
    have h3 := h2.div_const (m : ℝ)
    simpa [mul_div_cancel_right₀ _ hmR] using h3
  have hint : IntervalIntegrable (fun t : ℝ => Real.cos ((m : ℝ) * t)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    have heq : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [heq]
    exact Real.sin_nat_mul_pi (2 * m)
  simp [hsin]

/-- Section 4: the standardized arcsine law is a probability law supported on
`[-√2, √2]`, has mean zero and variance one, and has fourth moment `3/2`. -/
theorem arcsineLaw_moments :
    StandardizedLaw arcsineLaw ∧
    (∀ᵐ x ∂arcsineLaw, x ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2)) ∧
    ∫ x, x ^ 4 ∂arcsineLaw = 3 / 2 := by
  have : IsProbabilityMeasure arcsineAngleLaw := arcsineAngleLaw_isProbability
  have hφ : Measurable (fun θ : ℝ => Real.sqrt 2 * Real.cos θ) :=
    (continuous_const.mul Real.continuous_cos).measurable
  have hprob : IsProbabilityMeasure arcsineLaw := by
    refine ⟨?_⟩
    rw [arcsineLaw, Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have h2pi_ne : (2 * Real.pi) ≠ 0 := two_mul_pi_pos.ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmean_int : Integrable (fun x : ℝ => x) arcsineLaw :=
    arcsineLaw_integrable_of_continuous continuous_id
  have hsec_int : Integrable (fun x : ℝ => x ^ 2) arcsineLaw :=
    arcsineLaw_integrable_of_continuous (continuous_pow 2)
  have hmean : ∫ x, x ∂arcsineLaw = 0 := by
    have h0 := arcsineLaw_integral_of_continuous (f := fun x : ℝ => x) continuous_id
    rw [h0]
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt 2 * Real.cos θ =
        Real.sqrt 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((1 : ℕ) * θ) := by
      simp [intervalIntegral.integral_const_mul]
    rw [h1, intervalIntegral_cos_mul 1 one_ne_zero]
    ring
  have hsec : ∫ x, x ^ 2 ∂arcsineLaw = 1 := by
    rw [arcsineLaw_integral_of_continuous (continuous_pow 2)]
    have htrig : ∀ θ : ℝ, (Real.sqrt 2 * Real.cos θ) ^ 2 = 1 + Real.cos ((2 : ℕ) * θ) := by
      intro θ
      have hc := Real.cos_two_mul θ
      push_cast
      nlinarith [hsq2, hc]
    simp_rw [htrig]
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun θ : ℝ => Real.cos ((2 : ℕ) * θ)) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
      intervalIntegral_cos_mul 2 (by norm_num)]
    simp only [sub_zero, smul_eq_mul, mul_one, add_zero]
    exact inv_mul_cancel₀ h2pi_ne
  have hfourth : ∫ x, x ^ 4 ∂arcsineLaw = 3 / 2 := by
    rw [arcsineLaw_integral_of_continuous (continuous_pow 4)]
    have htrig : ∀ θ : ℝ,
        (Real.sqrt 2 * Real.cos θ) ^ 4 =
          (3 / 2 : ℝ) + 2 * Real.cos ((2 : ℕ) * θ) + (1 / 2 : ℝ) * Real.cos ((4 : ℕ) * θ) := by
      intro θ
      have hc2 := Real.cos_two_mul θ
      have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
        have h4 : 4 * θ = 2 * (2 * θ) := by ring
        rw [h4, Real.cos_two_mul]
      have hsq2_4 : Real.sqrt 2 ^ 4 = 4 := by
        calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
          _ = 4 := by rw [hsq2]; norm_num
      push_cast
      rw [hc4, hc2]
      linear_combination Real.cos θ ^ 4 * hsq2_4
    simp_rw [htrig]
    have hint1 : IntervalIntegrable (fun _ : ℝ => (3 / 2 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun θ : ℝ => 2 * Real.cos ((2 : ℕ) * θ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hint3 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos ((4 : ℕ) * θ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral_cos_mul 2 (by norm_num),
      intervalIntegral_cos_mul 4 (by norm_num)]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
    field_simp [h2pi_ne]
  have hsupp : ∀ᵐ x ∂arcsineLaw, x ∈ Set.Icc (-Real.sqrt 2) (Real.sqrt 2) := by
    rw [arcsineLaw]
    refine (ae_map_iff hφ.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards with θ
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    constructor
    · nlinarith [Real.neg_one_le_cos θ]
    · nlinarith [Real.cos_le_one θ]
  exact ⟨⟨hprob, hmean_int, hmean, hsec_int, hsec⟩, hsupp, hfourth⟩

/-- The standardization proof for the arcsine law. -/
theorem arcsineLawStandardized : StandardizedLaw arcsineLaw :=
  arcsineLaw_moments.1

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def icosahedronPhi : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- The six unnormalized icosahedron vectors from Section 4. -/
noncomputable def icosahedronRawVectors : Fin 6 → Fin 3 → ℝ :=
  ![![0, 1, icosahedronPhi],
    ![0, -1, icosahedronPhi],
    ![icosahedronPhi, 0, 1],
    ![icosahedronPhi, 0, -1],
    ![1, icosahedronPhi, 0],
    ![-1, icosahedronPhi, 0]]

/-- The normalized icosahedron vectors `a_j = u_j / √(φ + 2)`. -/
noncomputable def icosahedronVectors : Fin 6 → Fin 3 → ℝ :=
  fun i j => icosahedronRawVectors i j / Real.sqrt (icosahedronPhi + 2)

private lemma icosahedronPhi_sq : icosahedronPhi ^ 2 = icosahedronPhi + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [icosahedronPhi]
  nlinarith [h5]

private lemma icosahedronPhi_pos : 0 < icosahedronPhi := by
  dsimp [icosahedronPhi]
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  ring

/-- Section 4, equation `eq:icos`: the six normalized icosahedron vectors are
spanning unit vectors and satisfy the unweighted quartic identity with
constant `6/5`. -/
theorem icosahedron_quartic_identity :
    (∀ j, ∑ l, icosahedronRawVectors j l ^ 2 = icosahedronPhi + 2) ∧
    (∀ j, IsUnitVector (icosahedronVectors j)) ∧
    SpansFin icosahedronVectors ∧
    (∀ x : Fin 3 → ℝ,
      ∑ j, innerVec (icosahedronVectors j) x ^ 4 =
        (6 / 5 : ℝ) * (∑ l, x l ^ 2) ^ 2) := by
  have hphi2 : icosahedronPhi ^ 2 = icosahedronPhi + 1 := icosahedronPhi_sq
  have hphi_pos : 0 < icosahedronPhi := icosahedronPhi_pos
  have hden_pos : 0 < icosahedronPhi + 2 := by linarith
  have hraw : ∀ j : Fin 6, ∑ l : Fin 3, icosahedronRawVectors j l ^ 2 = icosahedronPhi + 2 := by
    intro j
    fin_cases j <;>
      simp [Fin.sum_univ_three, icosahedronRawVectors] <;>
      nlinarith [hphi2]
  have hunit : ∀ j : Fin 6, IsUnitVector (icosahedronVectors j) := by
    intro j
    dsimp [IsUnitVector, icosahedronVectors]
    have hsq : Real.sqrt (icosahedronPhi + 2) ^ 2 = icosahedronPhi + 2 := Real.sq_sqrt hden_pos.le
    calc
      ∑ l : Fin 3, (icosahedronRawVectors j l / Real.sqrt (icosahedronPhi + 2)) ^ 2
          = (∑ l : Fin 3, icosahedronRawVectors j l ^ 2) / Real.sqrt (icosahedronPhi + 2) ^ 2 := by
            simp only [div_pow, Finset.sum_div]
      _ = (icosahedronPhi + 2) / (icosahedronPhi + 2) := by rw [hraw j, hsq]
      _ = 1 := div_self hden_pos.ne'
  have hspan : SpansFin icosahedronVectors := by
    rw [SpansFin, eq_top_iff]
    intro x _
    have hmem_raw : ∀ j : Fin 6,
        icosahedronRawVectors j ∈ Submodule.span ℝ (Set.range icosahedronVectors) := by
      intro j
      have hne : Real.sqrt (icosahedronPhi + 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
      have heq : icosahedronRawVectors j =
          Real.sqrt (icosahedronPhi + 2) • icosahedronVectors j := by
        ext l
        simp [icosahedronVectors, smul_eq_mul, mul_div_cancel₀ _ hne]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hbasis : ∀ l : Fin 3,
        Pi.single l (1 : ℝ) ∈ Submodule.span ℝ (Set.range icosahedronVectors) := by
      intro l
      have h2phi : 2 * icosahedronPhi ≠ 0 := by linarith
      fin_cases l
      · have h : (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) =
            (2 * icosahedronPhi)⁻¹ • (icosahedronRawVectors 2 + icosahedronRawVectors 3) := by
          ext k; fin_cases k <;> simp [icosahedronRawVectors]; field_simp [h2phi]; ring
        change (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ∈ _
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem_raw 2) (hmem_raw 3))
      · have h : (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) =
            (1 / 2 : ℝ) • (icosahedronRawVectors 0 - icosahedronRawVectors 1) := by
          ext k; fin_cases k <;> simp [icosahedronRawVectors]; norm_num
        change (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ∈ _
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem_raw 0) (hmem_raw 1))
      · have h : (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) =
            (2 * icosahedronPhi)⁻¹ • (icosahedronRawVectors 0 + icosahedronRawVectors 1) := by
          ext k; fin_cases k <;> simp [icosahedronRawVectors]; field_simp [h2phi]; ring
        change (Pi.single (2 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ∈ _
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hmem_raw 0) (hmem_raw 1))
    have hx : x = ∑ l : Fin 3, x l • Pi.single l (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (hbasis l))
  have hquartic : ∀ x : Fin 3 → ℝ,
      ∑ j : Fin 6, innerVec (icosahedronVectors j) x ^ 4 =
        (6 / 5 : ℝ) * (∑ l : Fin 3, x l ^ 2) ^ 2 := by
    intro x
    have hsq : Real.sqrt (icosahedronPhi + 2) ^ 4 = (icosahedronPhi + 2) ^ 2 := by
      have h2 := Real.sq_sqrt hden_pos.le
      calc Real.sqrt (icosahedronPhi + 2) ^ 4 = (Real.sqrt (icosahedronPhi + 2) ^ 2) ^ 2 := by ring
        _ = (icosahedronPhi + 2) ^ 2 := by rw [h2]
    have hden5 : (icosahedronPhi + 2) ^ 2 = 5 * icosahedronPhi ^ 2 := by
      linear_combination -4 * hphi2
    have hnorm : ∀ j : Fin 6,
        innerVec (icosahedronVectors j) x ^ 4 =
          innerVec (icosahedronRawVectors j) x ^ 4 / (icosahedronPhi + 2) ^ 2 := by
      intro j
      have hlin : innerVec (icosahedronVectors j) x =
          innerVec (icosahedronRawVectors j) x / Real.sqrt (icosahedronPhi + 2) := by
        simp only [innerVec, icosahedronVectors, div_mul_eq_mul_div, Finset.sum_div]
      rw [hlin, div_pow, hsq]
    simp_rw [hnorm]
    rw [← Finset.sum_div]
    set a := x 0
    set b := x 1
    set c := x 2
    set φ := icosahedronPhi
    have hraw_sum :
        ∑ j : Fin 6, innerVec (icosahedronRawVectors j) x ^ 4 =
          6 * φ ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by
      have hexp :
          ∑ j : Fin 6, innerVec (icosahedronRawVectors j) x ^ 4 =
            (b + φ * c) ^ 4 + (-b + φ * c) ^ 4 +
            (φ * a + c) ^ 4 + (φ * a - c) ^ 4 +
            (a + φ * b) ^ 4 + (-a + φ * b) ^ 4 := by
        rw [sum_fin6]
        simp only [innerVec, Fin.sum_univ_three, icosahedronRawVectors]
        simp [a, b, c, φ]
        ring
      rw [hexp]
      linear_combination (2 * (φ ^ 2 + φ - 1) * (a ^ 4 + b ^ 4 + c ^ 4)) * hphi2
    rw [hraw_sum, hden5]
    have hphi_ne : φ ≠ 0 := hphi_pos.ne'
    simp only [Fin.sum_univ_three, a, b, c]
    field_simp [hphi_ne]
  exact ⟨hraw, hunit, hspan, hquartic⟩

private lemma S_dF_subset_P_d (F : Measure ℝ) (hF : StandardizedLaw F) (d : ℕ) :
    marginCompatibleSet F hF d ⊆ elliptope d := by
  rintro R ⟨P, hmarg, hcov⟩
  have : IsProbabilityMeasure P.μ := P.isProbability
  have hY_meas : ∀ j, Measurable (fun ω => P.X ω j) := fun j =>
    (measurable_pi_apply j).comp P.measurable
  have hY_memLp : ∀ j, MemLp (fun ω => P.X ω j) 2 P.μ := by
    intro j
    have hsqF : Integrable (fun x : ℝ => x ^ 2) (Measure.map (fun ω => P.X ω j) P.μ) := by
      rw [hmarg j]; exact hF.second_integrable
    have hsq : Integrable (fun ω => P.X ω j ^ 2) P.μ :=
      (integrable_map_measure hsqF.aestronglyMeasurable (hY_meas j).aemeasurable).mp hsqF
    exact memLp_two_of_integrable_sq (hY_meas j) hsq
  have hsymm : R.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    rw [← hcov j i, ← hcov i j]
    congr 1; funext ω; ring
  have hdiag : ∀ i : Fin d, R i i = 1 := by
    intro i
    rw [← hcov i i]
    have h1 := integral_map (hY_meas i).aemeasurable
      (f := fun x : ℝ => x ^ 2) (by rw [hmarg i]; exact hF.second_integrable.aestronglyMeasurable)
    rw [hmarg i, hF.second_eq_one] at h1
    simpa [sq] using h1.symm
  have hpsd : Matrix.PosSemidef R := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, ?_⟩
    intro v
    have hint_ij : ∀ i j : Fin d,
        Integrable (fun ω => (v i * v j) * (P.X ω i * P.X ω j)) P.μ :=
      fun i j => (integrable_mul_of_memLp_two (hY_memLp i) (hY_memLp j)).const_mul _
    have hEq : star v ⬝ᵥ (R *ᵥ v) = ∫ ω, (∑ i : Fin d, v i * P.X ω i) ^ 2 ∂P.μ := by
      have hexp : ∀ ω, (∑ i : Fin d, v i * P.X ω i) ^ 2 =
          ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * (P.X ω i * P.X ω j) := by
        intro ω
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      calc
        star v ⬝ᵥ (R *ᵥ v)
            = ∑ i : Fin d, ∑ j : Fin d, (v i * v j) * R i j := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
        _ = ∑ i : Fin d, ∑ j : Fin d,
              ∫ ω, (v i * v j) * (P.X ω i * P.X ω j) ∂P.μ := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
              rw [integral_const_mul, hcov i j]
        _ = ∑ i : Fin d, ∫ ω, (∑ j : Fin d,
              (v i * v j) * (P.X ω i * P.X ω j)) ∂P.μ := by
              refine Finset.sum_congr rfl (fun i _ =>
                (integral_finset_sum' Finset.univ (fun j _ => hint_ij i j)).symm)
        _ = ∫ ω, (∑ i : Fin d, ∑ j : Fin d,
              (v i * v j) * (P.X ω i * P.X ω j)) ∂P.μ :=
              (integral_finset_sum' Finset.univ (fun i _ =>
                integrable_finset_sum' Finset.univ (fun j _ => hint_ij i j))).symm
        _ = ∫ ω, (∑ i : Fin d, v i * P.X ω i) ^ 2 ∂P.μ := by
              congr 1; funext ω; exact (hexp ω).symm
    rw [hEq]
    exact integral_nonneg (fun ω => sq_nonneg _)
  exact ⟨hsymm, hpsd, hdiag⟩

private lemma S_dF_convex_comb (F : Measure ℝ) (hF : StandardizedLaw F) (d : ℕ)
    {R₁ R₂ : Matrix (Fin d) (Fin d) ℝ}
    (hR₁ : R₁ ∈ marginCompatibleSet F hF d) (hR₂ : R₂ ∈ marginCompatibleSet F hF d)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • R₁ + b • R₂ ∈ marginCompatibleSet F hF d := by
  obtain ⟨P₁, hmarg₁, hcov₁⟩ := hR₁
  obtain ⟨P₂, hmarg₂, hcov₂⟩ := hR₂
  have : IsProbabilityMeasure P₁.μ := P₁.isProbability
  have : IsProbabilityMeasure P₂.μ := P₂.isProbability
  let μ₁ : Measure (P₁.Ω ⊕ P₂.Ω) := Measure.map Sum.inl P₁.μ
  let μ₂ : Measure (P₁.Ω ⊕ P₂.Ω) := Measure.map Sum.inr P₂.μ
  let μ : Measure (P₁.Ω ⊕ P₂.Ω) := ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h1 : μ₁ Set.univ = 1 := by
      rw [Measure.map_apply measurable_inl MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have h2 : μ₂ Set.univ = 1 := by
      rw [Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simp only [μ, add_apply, smul_apply, smul_eq_mul, h1, h2, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  let X : P₁.Ω ⊕ P₂.Ω → Fin d → ℝ := Sum.elim P₁.X P₂.X
  have hX_meas : Measurable X := P₁.measurable.sumElim P₂.measurable
  let Q : RandomVariable (Fin d → ℝ) :=
    { Ω := P₁.Ω ⊕ P₂.Ω
      measurableSpace := inferInstance
      μ := μ
      X := X
      measurable := hX_meas
      isProbability := hprob }
  refine ⟨Q, ?_, ?_⟩
  · intro j
    have hcoord_meas : Measurable (fun ω : P₁.Ω ⊕ P₂.Ω => X ω j) :=
      (measurable_pi_apply j).comp hX_meas
    ext s hs
    rw [Measure.map_apply hcoord_meas hs]
    simp only [Q, μ, add_apply, smul_apply, smul_eq_mul]
    have hm1 : μ₁ ((fun ω => X ω j) ⁻¹' s) = F s := by
      have hm1j : Measurable (fun ω => P₁.X ω j) := (measurable_pi_apply j).comp P₁.measurable
      rw [Measure.map_apply measurable_inl (hcoord_meas hs)]
      have hpre : Sum.inl ⁻¹' ((fun ω => X ω j) ⁻¹' s) = (fun ω => P₁.X ω j) ⁻¹' s := rfl
      rw [hpre, ← Measure.map_apply hm1j hs, hmarg₁ j]
    have hm2 : μ₂ ((fun ω => X ω j) ⁻¹' s) = F s := by
      have hm2j : Measurable (fun ω => P₂.X ω j) := (measurable_pi_apply j).comp P₂.measurable
      rw [Measure.map_apply measurable_inr (hcoord_meas hs)]
      have hpre : Sum.inr ⁻¹' ((fun ω => X ω j) ⁻¹' s) = (fun ω => P₂.X ω j) ⁻¹' s := rfl
      rw [hpre, ← Measure.map_apply hm2j hs, hmarg₂ j]
    rw [hm1, hm2, ← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]
  · intro i j
    have hprod_meas : Measurable (fun ω : P₁.Ω ⊕ P₂.Ω => X ω i * X ω j) :=
      ((measurable_pi_apply i).comp hX_meas).mul ((measurable_pi_apply j).comp hX_meas)
    have hP1_memLp : ∀ k, MemLp (fun ω => P₁.X ω k) 2 P₁.μ := by
      intro k
      have hm : Measurable (fun ω => P₁.X ω k) := (measurable_pi_apply k).comp P₁.measurable
      have hsqF : Integrable (fun x : ℝ => x ^ 2) (Measure.map (fun ω => P₁.X ω k) P₁.μ) := by
        rw [hmarg₁ k]; exact hF.second_integrable
      exact memLp_two_of_integrable_sq hm
        ((integrable_map_measure hsqF.aestronglyMeasurable hm.aemeasurable).mp hsqF)
    have hP2_memLp : ∀ k, MemLp (fun ω => P₂.X ω k) 2 P₂.μ := by
      intro k
      have hm : Measurable (fun ω => P₂.X ω k) := (measurable_pi_apply k).comp P₂.measurable
      have hsqF : Integrable (fun x : ℝ => x ^ 2) (Measure.map (fun ω => P₂.X ω k) P₂.μ) := by
        rw [hmarg₂ k]; exact hF.second_integrable
      exact memLp_two_of_integrable_sq hm
        ((integrable_map_measure hsqF.aestronglyMeasurable hm.aemeasurable).mp hsqF)
    have hint1 : Integrable (fun ω => X ω i * X ω j) μ₁ := by
      refine (integrable_map_measure hprod_meas.aestronglyMeasurable
        measurable_inl.aemeasurable).mpr ?_
      exact integrable_mul_of_memLp_two (hP1_memLp i) (hP1_memLp j)
    have hint2 : Integrable (fun ω => X ω i * X ω j) μ₂ := by
      refine (integrable_map_measure hprod_meas.aestronglyMeasurable
        measurable_inr.aemeasurable).mpr ?_
      exact integrable_mul_of_memLp_two (hP2_memLp i) (hP2_memLp j)
    have hsmul1 : Integrable (fun ω => X ω i * X ω j) (ENNReal.ofReal a • μ₁) :=
      hint1.smul_measure ENNReal.ofReal_ne_top
    have hsmul2 : Integrable (fun ω => X ω i * X ω j) (ENNReal.ofReal b • μ₂) :=
      hint2.smul_measure ENNReal.ofReal_ne_top
    change ∫ ω, X ω i * X ω j ∂(ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂) =
      a * R₁ i j + b * R₂ i j
    rw [integral_add_measure hsmul1 hsmul2, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
    have hi1 : ∫ ω, X ω i * X ω j ∂μ₁ = R₁ i j := by
      rw [integral_map measurable_inl.aemeasurable hprod_meas.aestronglyMeasurable]
      exact hcov₁ i j
    have hi2 : ∫ ω, X ω i * X ω j ∂μ₂ = R₂ i j := by
      rw [integral_map measurable_inr.aemeasurable hprod_meas.aestronglyMeasurable]
      exact hcov₂ i j
    rw [hi1, hi2]

private lemma arcsineAngleLaw_map_cos_sub (α : ℝ) :
    Measure.map (fun θ : ℝ => Real.cos (θ - α)) arcsineAngleLaw =
      Measure.map Real.cos arcsineAngleLaw := by
  have h2pi_pos : 0 < 2 * Real.pi := two_mul_pi_pos
  let k : ℤ := ⌊α / (2 * Real.pi)⌋
  let t : ℝ := α - (k : ℝ) * (2 * Real.pi)
  have ht0 : 0 ≤ t := by
    have hk : (k : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
    have := (le_div_iff₀ h2pi_pos).mp hk
    dsimp [t]; linarith
  have htlt : t < 2 * Real.pi := by
    have hk : α / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2pi_pos).mp hk
    dsimp [t]; linarith
  have hper : ∀ θ : ℝ, Real.cos (θ - α) = Real.cos (θ - t) := by
    intro θ
    have hdiff : θ - α = (θ - t) + (-k : ℤ) * (2 * Real.pi) := by
      dsimp [t]; push_cast; ring
    rw [hdiff, Real.cos_add_int_mul_two_pi]
  have hshift_eq : (fun θ : ℝ => Real.cos (θ - α)) = (fun θ : ℝ => Real.cos (θ - t)) :=
    funext hper
  rw [hshift_eq]
  ext s hs
  have hm1 : Measurable (fun θ : ℝ => Real.cos (θ - t)) :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable
  have hm2 : Measurable Real.cos := Real.continuous_cos.measurable
  rw [Measure.map_apply hm1 hs, Measure.map_apply hm2 hs]
  simp only [arcsineAngleLaw, smul_apply, smul_eq_mul,
    Measure.restrict_apply (hm1 hs), Measure.restrict_apply (hm2 hs)]
  congr 1
  -- Split `[0, 2π)` into `[0, t) ∪ [t, 2π)` on LHS and `[0, 2π-t) ∪ [2π-t, 2π)` on RHS
  let A : Set ℝ := (fun θ => Real.cos (θ - t)) ⁻¹' s
  let B : Set ℝ := Real.cos ⁻¹' s
  have hA_meas : MeasurableSet A := hm1 hs
  have hB_meas : MeasurableSet B := hm2 hs
  have hIco_L : Set.Ico (0 : ℝ) (2 * Real.pi) = Set.Ico 0 t ∪ Set.Ico t (2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico ht0 htlt.le).symm
  have hIco_R : Set.Ico (0 : ℝ) (2 * Real.pi) =
      Set.Ico 0 (2 * Real.pi - t) ∪ Set.Ico (2 * Real.pi - t) (2 * Real.pi) :=
    (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdisj_L : Disjoint (A ∩ Set.Ico 0 t) (A ∩ Set.Ico t (2 * Real.pi)) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2.2.1 h1.2.2)
  have hdisj_R : Disjoint (B ∩ Set.Ico 0 (2 * Real.pi - t))
      (B ∩ Set.Ico (2 * Real.pi - t) (2 * Real.pi)) :=
    Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2.2.1 h1.2.2)
  have hsplit_L :
      (volume : Measure ℝ) (A ∩ Set.Ico 0 (2 * Real.pi)) =
        volume (A ∩ Set.Ico 0 t) + volume (A ∩ Set.Ico t (2 * Real.pi)) := by
    rw [hIco_L, Set.inter_union_distrib_left,
      measure_union hdisj_L (hA_meas.inter measurableSet_Ico)]
  have hsplit_R :
      (volume : Measure ℝ) (B ∩ Set.Ico 0 (2 * Real.pi)) =
        volume (B ∩ Set.Ico 0 (2 * Real.pi - t)) +
          volume (B ∩ Set.Ico (2 * Real.pi - t) (2 * Real.pi)) := by
    rw [hIco_R, Set.inter_union_distrib_left,
      measure_union hdisj_R (hB_meas.inter measurableSet_Ico)]
  have hpiece1 :
      (volume : Measure ℝ) (A ∩ Set.Ico t (2 * Real.pi)) =
        volume (B ∩ Set.Ico 0 (2 * Real.pi - t)) := by
    have hpre : A ∩ Set.Ico t (2 * Real.pi) =
        (fun θ => θ + (-t)) ⁻¹' (B ∩ Set.Ico 0 (2 * Real.pi - t)) := by
      ext θ
      simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
      constructor
      · rintro ⟨hcos, h1, h2⟩
        refine ⟨by simpa [sub_eq_add_neg] using hcos, by linarith, by linarith⟩
      · rintro ⟨hcos, h1, h2⟩
        refine ⟨by simpa [sub_eq_add_neg] using hcos, by linarith, by linarith⟩
    rw [hpre]
    exact measure_preimage_add_right volume (-t) _
  have hpiece2 :
      (volume : Measure ℝ) (A ∩ Set.Ico 0 t) =
        volume (B ∩ Set.Ico (2 * Real.pi - t) (2 * Real.pi)) := by
    have hpre : A ∩ Set.Ico 0 t =
        (fun θ => θ + (2 * Real.pi - t)) ⁻¹' (B ∩ Set.Ico (2 * Real.pi - t) (2 * Real.pi)) := by
      ext θ
      simp only [A, B, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
      have hcos_eq : Real.cos (θ + (2 * Real.pi - t)) = Real.cos (θ - t) := by
        have : θ + (2 * Real.pi - t) = (θ - t) + 2 * Real.pi := by ring
        rw [this, Real.cos_add_two_pi]
      rw [hcos_eq]
      constructor
      · rintro ⟨hcos, h1, h2⟩; exact ⟨hcos, by linarith, by linarith⟩
      · rintro ⟨hcos, h1, h2⟩; exact ⟨hcos, by linarith, by linarith⟩
    rw [hpre]
    exact measure_preimage_add_right volume (2 * Real.pi - t) _
  change (volume : Measure ℝ) (A ∩ Set.Ico 0 (2 * Real.pi)) =
      volume (B ∩ Set.Ico 0 (2 * Real.pi))
  rw [hsplit_L, hsplit_R, hpiece1, hpiece2, add_comm]

private lemma arcsineAngleLaw_map_unit_lincomb {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    Measure.map (fun θ : ℝ => Real.sqrt 2 * (a * Real.cos θ + b * Real.sin θ))
      arcsineAngleLaw = arcsineLaw := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  let α : ℝ := if 0 ≤ b then Real.arccos a else -Real.arccos a
  have hcosα : Real.cos α = a := by
    dsimp [α]
    split_ifs
    · exact Real.cos_arccos ha1 ha2
    · rw [Real.cos_neg]; exact Real.cos_arccos ha1 ha2
  have hsinα : Real.sin α = b := by
    have h1 : 1 - a ^ 2 = b ^ 2 := by linarith
    dsimp [α]
    split_ifs with hb
    · rw [Real.sin_arccos, h1, Real.sqrt_sq hb]
    · push Not at hb
      rw [Real.sin_neg, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs, abs_of_neg hb, neg_neg]
  have hfun :
      (fun θ : ℝ => Real.sqrt 2 * (a * Real.cos θ + b * Real.sin θ)) =
        (fun x : ℝ => Real.sqrt 2 * x) ∘ (fun θ : ℝ => Real.cos (θ - α)) := by
    funext θ
    simp only [Function.comp_apply, Real.cos_sub, hcosα, hsinα]
    ring
  have hm_scale : Measurable (fun x : ℝ => Real.sqrt 2 * x) :=
    (continuous_const.mul continuous_id).measurable
  have hm_shift : Measurable (fun θ : ℝ => Real.cos (θ - α)) :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable
  rw [hfun, ← Measure.map_map hm_scale hm_shift, arcsineAngleLaw_map_cos_sub α,
    Measure.map_map hm_scale Real.continuous_cos.measurable]
  rfl

private lemma arcsineAngleLaw_trig_moments :
    (∫ θ, Real.cos θ * Real.cos θ ∂arcsineAngleLaw = 1 / 2) ∧
    (∫ θ, Real.sin θ * Real.sin θ ∂arcsineAngleLaw = 1 / 2) ∧
    (∫ θ, Real.cos θ * Real.sin θ ∂arcsineAngleLaw = 0) := by
  have h2pi_ne : (2 * Real.pi) ≠ 0 := two_mul_pi_pos.ne'
  have hcos2 : ∫ θ, Real.cos θ * Real.cos θ ∂arcsineAngleLaw = 1 / 2 := by
    rw [arcsineAngleLaw_integral_of_continuous (g := fun θ => Real.cos θ * Real.cos θ) (Real.continuous_cos.mul Real.continuous_cos)]
    have htrig : ∀ θ : ℝ, Real.cos θ * Real.cos θ = (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * θ) := by
      intro θ; have hc := Real.cos_two_mul θ; push_cast; linarith
    simp_rw [htrig]
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * θ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral_cos_mul 2 (by norm_num)]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
    field_simp [h2pi_ne]
  have hsin2 : ∫ θ, Real.sin θ * Real.sin θ ∂arcsineAngleLaw = 1 / 2 := by
    rw [arcsineAngleLaw_integral_of_continuous (g := fun θ => Real.sin θ * Real.sin θ) (Real.continuous_sin.mul Real.continuous_sin)]
    have htrig : ∀ θ : ℝ, Real.sin θ * Real.sin θ = (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * θ) := by
      intro θ
      have hc := Real.cos_two_mul θ
      have hpyth := Real.sin_sq_add_cos_sq θ
      push_cast; nlinarith
    simp_rw [htrig]
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun θ : ℝ => (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * θ))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral_cos_mul 2 (by norm_num)]
    simp only [sub_zero, smul_eq_mul, mul_zero, sub_zero]
    field_simp [h2pi_ne]
  have hcossin : ∫ θ, Real.cos θ * Real.sin θ ∂arcsineAngleLaw = 0 := by
    rw [arcsineAngleLaw_integral_of_continuous (g := fun θ => Real.cos θ * Real.sin θ) (Real.continuous_cos.mul Real.continuous_sin)]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.sin t ^ 2) (Real.cos θ * Real.sin θ) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ ^ 1 * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).pow 2
      have h2 := h1.const_mul (1 / 2 : ℝ)
      convert h2 using 1; ring
    have hint : IntervalIntegrable (fun t : ℝ => Real.cos t * Real.sin t) volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.sin_two_pi]
  exact ⟨hcos2, hsin2, hcossin⟩

private lemma rank_diagonal_eq_card_ne_zero {n : ℕ} (v : Fin n → ℝ) :
    (Matrix.diagonal v).rank = (Finset.univ.filter (fun k : Fin n => v k ≠ 0)).card := by
  let S := Finset.univ.filter (fun k : Fin n => v k ≠ 0)
  let e : LinearMap.range (Matrix.mulVecLin (Matrix.diagonal v)) ≃ₗ[ℝ] ({k : Fin n // k ∈ S} → ℝ) :=
    { toFun := fun y k => y.1 k.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z =>
        ⟨fun i => if hi : i ∈ S then z ⟨i, hi⟩ else 0, by
          refine ⟨fun i => if hi : i ∈ S then (v i)⁻¹ * z ⟨i, hi⟩ else 0, ?_⟩
          ext i
          change (Matrix.diagonal v *ᵥ _) i = _
          simp only [Matrix.mulVec_diagonal]
          by_cases hi : i ∈ S
          · have hne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
            simp [hi, mul_inv_cancel_left₀ hne]
          · have hzero : v i = 0 := by
              by_contra hne
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            simp [hi, hzero]⟩
      left_inv := by
        rintro ⟨y, ⟨x, rfl⟩⟩
        ext i
        change (if hi : i ∈ S then (Matrix.diagonal v *ᵥ x) i else 0) = (Matrix.diagonal v *ᵥ x) i
        simp only [Matrix.mulVec_diagonal]
        by_cases hi : i ∈ S
        · simp [hi]
        · have hzero : v i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hi, hzero]
      right_inv := by
        intro z
        ext ⟨i, hi⟩
        simp [hi] }
  change Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin (Matrix.diagonal v))) = S.card
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

private lemma rank_hermitian_eq_card_eigenvalues_ne_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    M.rank = (Finset.univ.filter (fun k : Fin n => hM.eigenvalues k ≠ 0)).card := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
  have hU_mem := hM.eigenvectorUnitary.property
  have hUUT : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff (A := U)).mp hU_mem
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUTU : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff' (A := U)).mp hU_mem
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hM.spectral_theorem
  have hdiag_eq : Matrix.diagonal hM.eigenvalues = Uᵀ * M * U := by
    calc
      Matrix.diagonal hM.eigenvalues
          = 1 * Matrix.diagonal hM.eigenvalues * 1 := by simp
      _ = (Uᵀ * U) * Matrix.diagonal hM.eigenvalues * (Uᵀ * U) := by rw [hUTU]
      _ = Uᵀ * (U * Matrix.diagonal hM.eigenvalues * Uᵀ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * M * U := by rw [← hspec]
  have hle1 : M.rank ≤ (Matrix.diagonal hM.eigenvalues).rank := by
    calc
      M.rank = (U * Matrix.diagonal hM.eigenvalues * Uᵀ).rank := congrArg Matrix.rank hspec
      _ ≤ (U * Matrix.diagonal hM.eigenvalues).rank :=
          (Matrix.rank_mul_le _ _).trans (min_le_left _ _)
      _ ≤ (Matrix.diagonal hM.eigenvalues).rank :=
          (Matrix.rank_mul_le _ _).trans (min_le_right _ _)
  have hle2 : (Matrix.diagonal hM.eigenvalues).rank ≤ M.rank := by
    calc
      (Matrix.diagonal hM.eigenvalues).rank = (Uᵀ * M * U).rank := congrArg Matrix.rank hdiag_eq
      _ ≤ (Uᵀ * M).rank := (Matrix.rank_mul_le _ _).trans (min_le_left _ _)
      _ ≤ M.rank := (Matrix.rank_mul_le _ _).trans (min_le_right _ _)
  have heq : M.rank = (Matrix.diagonal hM.eigenvalues).rank := le_antisymm hle1 hle2
  rw [heq, rank_diagonal_eq_card_ne_zero]

private lemma arcsine_compatible_of_rank_le_two (d : ℕ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ elliptope d) (hrank : R.rank ≤ 2) :
    R ∈ marginCompatibleSet arcsineLaw arcsineLawStandardized d := by
  let U : Matrix (Fin d) (Fin d) ℝ := hR.1.eigenvectorUnitary
  let ev : Fin d → ℝ := hR.1.eigenvalues
  have hev_nn : ∀ k, 0 ≤ ev k := fun k => hR.2.1.eigenvalues_nonneg k
  have hspec : R = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hR.1.spectral_theorem
  let S := Finset.univ.filter (fun k : Fin d => ev k ≠ 0)
  have hScard : S.card ≤ 2 := by
    rw [← rank_hermitian_eq_card_eigenvalues_ne_zero hR.1]
    exact hrank
  have hR_sum : ∀ i j : Fin d, R i j = ∑ k ∈ S, ev k * U i k * U j k := by
    intro i j
    have h1 : R i j = ∑ k : Fin d, ev k * U i k * U j k := by
      rw [hspec, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
    have h0 : ev k = 0 := by
      by_contra hne
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    simp [h0]
  -- Extract a 2-column factor `a : Fin d → Fin 2 → ℝ` with `a i 0 * a j 0 + a i 1 * a j 1 = R i j`
  have hfactor : ∃ a : Fin d → Fin 2 → ℝ,
      ∀ i j : Fin d, a i 0 * a j 0 + a i 1 * a j 1 = R i j := by
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · refine ⟨fun _ _ => 0, fun i j => ?_⟩
      rw [hR_sum i j, Finset.card_eq_zero.mp h0]
      simp
    · obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp h1
      refine ⟨fun i l => if l = 0 then Real.sqrt (ev k0) * U i k0 else 0, fun i j => ?_⟩
      rw [hR_sum i j, hk0, Finset.sum_singleton]
      have hsq : Real.sqrt (ev k0) * Real.sqrt (ev k0) = ev k0 := Real.mul_self_sqrt (hev_nn k0)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10, mul_zero, add_zero]
      calc
        Real.sqrt (ev k0) * U i k0 * (Real.sqrt (ev k0) * U j k0)
            = (Real.sqrt (ev k0) * Real.sqrt (ev k0)) * U i k0 * U j k0 := by ring
        _ = ev k0 * U i k0 * U j k0 := by rw [hsq]
    · obtain ⟨k0, k1, hne, hk01⟩ := Finset.card_eq_two.mp h2
      refine ⟨fun i l => if l = 0 then Real.sqrt (ev k0) * U i k0
          else Real.sqrt (ev k1) * U i k1, fun i j => ?_⟩
      rw [hR_sum i j, hk01, Finset.sum_pair hne]
      have hsq0 : Real.sqrt (ev k0) * Real.sqrt (ev k0) = ev k0 := Real.mul_self_sqrt (hev_nn k0)
      have hsq1 : Real.sqrt (ev k1) * Real.sqrt (ev k1) = ev k1 := Real.mul_self_sqrt (hev_nn k1)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [↓reduceIte, h10]
      calc
        Real.sqrt (ev k0) * U i k0 * (Real.sqrt (ev k0) * U j k0) +
            Real.sqrt (ev k1) * U i k1 * (Real.sqrt (ev k1) * U j k1)
            = (Real.sqrt (ev k0) * Real.sqrt (ev k0)) * U i k0 * U j k0 +
                (Real.sqrt (ev k1) * Real.sqrt (ev k1)) * U i k1 * U j k1 := by ring
        _ = ev k0 * U i k0 * U j k0 + ev k1 * U i k1 * U j k1 := by rw [hsq0, hsq1]
  obtain ⟨a, ha⟩ := hfactor
  let X : ℝ → Fin d → ℝ := fun θ i => Real.sqrt 2 * (a i 0 * Real.cos θ + a i 1 * Real.sin θ)
  have hX_meas : Measurable X :=
    Measurable.of_eval (fun i =>
      (continuous_const.mul
        ((continuous_const.mul Real.continuous_cos).add
          (continuous_const.mul Real.continuous_sin))).measurable)
  let P : RandomVariable (Fin d → ℝ) :=
    { Ω := ℝ
      measurableSpace := inferInstance
      μ := arcsineAngleLaw
      X := X
      measurable := hX_meas
      isProbability := arcsineAngleLaw_isProbability }
  refine ⟨P, ?_, ?_⟩
  · intro i
    have hunit : a i 0 ^ 2 + a i 1 ^ 2 = 1 := by
      have h := ha i i
      rw [hR.2.2 i] at h
      linarith
    exact arcsineAngleLaw_map_unit_lincomb hunit
  · intro i j
    obtain ⟨hc2, hs2, hcs⟩ := arcsineAngleLaw_trig_moments
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hexp : ∀ θ : ℝ, X θ i * X θ j =
        (2 * a i 0 * a j 0) * (Real.cos θ * Real.cos θ) +
        (2 * (a i 0 * a j 1 + a i 1 * a j 0)) * (Real.cos θ * Real.sin θ) +
        (2 * a i 1 * a j 1) * (Real.sin θ * Real.sin θ) := by
      intro θ
      dsimp [X]
      calc
        Real.sqrt 2 * (a i 0 * Real.cos θ + a i 1 * Real.sin θ) *
            (Real.sqrt 2 * (a j 0 * Real.cos θ + a j 1 * Real.sin θ))
            = (Real.sqrt 2 * Real.sqrt 2) *
                ((a i 0 * Real.cos θ + a i 1 * Real.sin θ) *
                  (a j 0 * Real.cos θ + a j 1 * Real.sin θ)) := by ring
        _ = 2 * ((a i 0 * Real.cos θ + a i 1 * Real.sin θ) *
              (a j 0 * Real.cos θ + a j 1 * Real.sin θ)) := by rw [hsq2]
        _ = _ := by ring
    have hint1 : Integrable (fun θ => (2 * a i 0 * a j 0) * (Real.cos θ * Real.cos θ))
        arcsineAngleLaw :=
      arcsineAngleLaw_integrable_of_continuous
        (continuous_const.mul (Real.continuous_cos.mul Real.continuous_cos))
    have hint2 : Integrable (fun θ => (2 * (a i 0 * a j 1 + a i 1 * a j 0)) *
        (Real.cos θ * Real.sin θ)) arcsineAngleLaw :=
      arcsineAngleLaw_integrable_of_continuous
        (continuous_const.mul (Real.continuous_cos.mul Real.continuous_sin))
    have hint3 : Integrable (fun θ => (2 * a i 1 * a j 1) * (Real.sin θ * Real.sin θ))
        arcsineAngleLaw :=
      arcsineAngleLaw_integrable_of_continuous
        (continuous_const.mul (Real.continuous_sin.mul Real.continuous_sin))
    change ∫ θ, X θ i * X θ j ∂arcsineAngleLaw = R i j
    simp_rw [hexp]
    have hint12 : Integrable
        (fun θ => (2 * a i 0 * a j 0) * (Real.cos θ * Real.cos θ) +
          (2 * (a i 0 * a j 1 + a i 1 * a j 0)) * (Real.cos θ * Real.sin θ)) arcsineAngleLaw :=
      hint1.add hint2
    rw [integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul, hc2, hcs, hs2]
    linarith [ha i j]

private lemma arcsine_compatible_of_dim_le_five (d : ℕ) (hd : d ≤ 5) :
    ∀ r : ℕ, ∀ R : Matrix (Fin d) (Fin d) ℝ,
      R ∈ elliptope d → R.rank ≤ r → R ∈ marginCompatibleSet arcsineLaw arcsineLawStandardized d := by
  intro r
  induction r with
  | zero =>
      intro R hR hrank
      exact arcsine_compatible_of_rank_le_two d hR (by omega)
  | succ r ih =>
      intro R hR hrank
      by_cases hle2 : R.rank ≤ 2
      · exact arcsine_compatible_of_rank_le_two d hR hle2
      by_cases hlt : R.rank ≤ r
      · exact ih R hR hlt
      have hr_eq : R.rank = r + 1 := by omega
      have hr3 : 3 ≤ r + 1 := by omega
      -- Spectral factorization `R = A * Aᵀ` with `A : Matrix (Fin d) (Fin (r + 1)) ℝ`
      -- and `Aᵀ * A = diagonal (ev ∘ e)` (strictly positive diagonal!)
      let U : Matrix (Fin d) (Fin d) ℝ := hR.1.eigenvectorUnitary
      let ev : Fin d → ℝ := hR.1.eigenvalues
      have hev_nn : ∀ k, 0 ≤ ev k := fun k => hR.2.1.eigenvalues_nonneg k
      have hU_mem := hR.1.eigenvectorUnitary.property
      have hUTU : Uᵀ * U = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff' (A := U)).mp hU_mem
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      have hspec : R = U * Matrix.diagonal ev * Uᵀ := by
        simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hR.1.spectral_theorem
      let S := Finset.univ.filter (fun k : Fin d => ev k ≠ 0)
      have hScard : Fintype.card {k : Fin d // k ∈ S} = r + 1 := by
        rw [Fintype.card_coe, ← rank_hermitian_eq_card_eigenvalues_ne_zero hR.1, hr_eq]
      let e : Fin (r + 1) ≃ {k : Fin d // k ∈ S} := (Fintype.equivFinOfCardEq hScard).symm
      have hev_pos : ∀ c : Fin (r + 1), 0 < ev (e c).1 := by
        intro c
        have hne : ev (e c).1 ≠ 0 := (Finset.mem_filter.mp (e c).2).2
        exact lt_of_le_of_ne (hev_nn _) hne.symm
      let A : Matrix (Fin d) (Fin (r + 1)) ℝ := fun i c => Real.sqrt (ev (e c).1) * U i (e c).1
      have hAA : A * Aᵀ = R := by
        ext i j
        rw [hspec]
        have h1 : (U * Matrix.diagonal ev * Uᵀ) i j = ∑ k ∈ S, ev k * U i k * U j k := by
          have h0 : (U * Matrix.diagonal ev * Uᵀ) i j = ∑ k : Fin d, ev k * U i k * U j k := by
            rw [Matrix.mul_apply]
            simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
            refine Finset.sum_congr rfl (fun k _ => by ring)
          rw [h0]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
          have hzero : ev k = 0 := by
            by_contra hne
            exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
          simp [hzero]
        rw [h1]
        change ∑ c : Fin (r + 1), (Real.sqrt (ev (e c).1) * U i (e c).1) *
            (Real.sqrt (ev (e c).1) * U j (e c).1) = ∑ k ∈ S, ev k * U i k * U j k
        have hterm : ∀ c : Fin (r + 1),
            (Real.sqrt (ev (e c).1) * U i (e c).1) * (Real.sqrt (ev (e c).1) * U j (e c).1) =
              ev (e c).1 * U i (e c).1 * U j (e c).1 := by
          intro c
          have hsq := Real.mul_self_sqrt (hev_nn (e c).1)
          calc
            Real.sqrt (ev (e c).1) * U i (e c).1 * (Real.sqrt (ev (e c).1) * U j (e c).1)
                = (Real.sqrt (ev (e c).1) * Real.sqrt (ev (e c).1)) * U i (e c).1 * U j (e c).1 := by
                  ring
            _ = ev (e c).1 * U i (e c).1 * U j (e c).1 := by rw [hsq]
        simp_rw [hterm]
        rw [← Finset.sum_coe_sort S]
        exact Equiv.sum_comp e (fun k : {k : Fin d // k ∈ S} => ev k.1 * U i k.1 * U j k.1)
      have hATA : Aᵀ * A = Matrix.diagonal (fun c => ev (e c).1) := by
        ext a b
        change ∑ i : Fin d, (Real.sqrt (ev (e a).1) * U i (e a).1) *
            (Real.sqrt (ev (e b).1) * U i (e b).1) = _
        have hsum :
            ∑ i : Fin d, (Real.sqrt (ev (e a).1) * U i (e a).1) *
                (Real.sqrt (ev (e b).1) * U i (e b).1) =
              Real.sqrt (ev (e a).1) * Real.sqrt (ev (e b).1) *
                (Uᵀ * U) (e a).1 (e b).1 := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsum, hUTU]
        by_cases hab : a = b
        · subst hab
          simp [Real.mul_self_sqrt (hev_nn (e a).1)]
        · have hene : (e a).1 ≠ (e b).1 := fun h => hab (e.injective (Subtype.ext h))
          simp [hab, hene]
      -- Find a nonzero symmetric `(r + 1) × (r + 1)` matrix `H` with `diag(A * H * Aᵀ) = 0`
      let Pair := {p : Fin (r + 1) × Fin (r + 1) // p.1 ≤ p.2}
      have hcard6 : 6 ≤ Fintype.card Pair := by
        let i0 : Fin (r + 1) := ⟨0, by omega⟩
        let i1 : Fin (r + 1) := ⟨1, by omega⟩
        let i2 : Fin (r + 1) := ⟨2, by omega⟩
        let f : Fin 6 → Pair := fun
          | ⟨0, _⟩ => ⟨(i0, i0), le_rfl⟩
          | ⟨1, _⟩ => ⟨(i0, i1), by simp [i0, i1]⟩
          | ⟨2, _⟩ => ⟨(i0, i2), by simp [i0, i2]⟩
          | ⟨3, _⟩ => ⟨(i1, i1), le_rfl⟩
          | ⟨4, _⟩ => ⟨(i1, i2), by simp [i1, i2]⟩
          | ⟨5, _⟩ => ⟨(i2, i2), le_rfl⟩
        have hf_inj : Function.Injective f := by
          intro x y hxy
          have hval : 3 * (f x).1.1.val + (f x).1.2.val = 3 * (f y).1.1.val + (f y).1.2.val :=
            congrArg (fun p : Pair => 3 * p.1.1.val + p.1.2.val) hxy
          fin_cases x <;> fin_cases y <;> simp [f, i0, i1, i2] at hval ⊢
        have hle := Fintype.card_le_of_injective f hf_inj
        simpa using hle
      let symMat : (Pair → ℝ) → Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := fun v a b =>
        if h : a ≤ b then v ⟨(a, b), h⟩ else v ⟨(b, a), le_of_not_ge h⟩
      let L : (Pair → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
        { toFun := fun v i => (A * symMat v * Aᵀ) i i
          map_add' := fun v w => by
            ext i
            have hadd : symMat (v + w) = symMat v + symMat w := by
              ext a b
              rw [Matrix.add_apply]
              dsimp only [symMat, Pi.add_apply]
              split_ifs <;> rfl
            rw [hadd, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
            rfl
          map_smul' := fun c v => by
            ext i
            have hsmul : symMat (c • v) = c • symMat v := by
              ext a b
              rw [Matrix.smul_apply]
              dsimp only [symMat, Pi.smul_apply]
              split_ifs <;> rfl
            rw [hsmul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
            rfl }
      have hker_nontriv : ∃ v : Pair → ℝ, v ≠ 0 ∧ L v = 0 := by
        have hdim_dom : Module.finrank ℝ (Pair → ℝ) = Fintype.card Pair := Module.finrank_pi ℝ
        have hdim_cod : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
        have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
          have h1 := LinearMap.finrank_range_add_finrank_ker L
          have h2 : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin d → ℝ) :=
            Submodule.finrank_le _
          omega
        have hker_ne : LinearMap.ker L ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hker_pos
          omega
        obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        exact ⟨v, hv_ne, hv_mem⟩
      obtain ⟨v, hv_ne, hLv⟩ := hker_nontriv
      let H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := symMat v
      have hH_herm : H.IsHermitian := by
        ext a b
        change H b a = H a b
        dsimp only [H, symMat]
        by_cases hba : b ≤ a
        · by_cases hab : a ≤ b
          · have heq : a = b := le_antisymm hab hba
            subst heq; rfl
          · simp [hba, hab]
        · have hab : a ≤ b := le_of_not_ge hba
          simp [hba, hab]
      have hH_ne : H ≠ 0 := by
        intro h0
        apply hv_ne
        ext ⟨⟨a, b⟩, hab⟩
        have h := congrFun (congrFun h0 a) b
        simpa [H, symMat, hab] using h
      have hdiagH : ∀ i : Fin d, (A * H * Aᵀ) i i = 0 := fun i => congrFun hLv i
      -- Trace identity: `∑ c, ev (e c) * H c c = ∑ i, (A * H * Aᵀ) i i = 0`
      have htr0 : ∑ c : Fin (r + 1), ev (e c).1 * H c c = 0 := by
        have hsum0 : ∑ i : Fin d, (A * H * Aᵀ) i i = 0 :=
          Finset.sum_eq_zero (fun i _ => hdiagH i)
        have hcalc : ∑ i : Fin d, (A * H * Aᵀ) i i =
            ∑ c : Fin (r + 1), ev (e c).1 * H c c := by
          calc
            ∑ i : Fin d, (A * H * Aᵀ) i i
                = ∑ i : Fin d, ∑ b : Fin (r + 1), ∑ a : Fin (r + 1),
                    A i a * H a b * A i b := by
                  refine Finset.sum_congr rfl (fun i _ => ?_)
                  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
            _ = ∑ b : Fin (r + 1), ∑ a : Fin (r + 1),
                  (∑ i : Fin d, A i a * A i b) * H a b := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl (fun i _ => by ring)
            _ = ∑ b : Fin (r + 1), ∑ a : Fin (r + 1),
                  (Aᵀ * A) a b * H a b := rfl
            _ = ∑ b : Fin (r + 1), ev (e b).1 * H b b := by
                  rw [hATA]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  rw [Finset.sum_eq_single b]
                  · simp
                  · intro a _ hab; simp [hab]
                  · intro hb; exact absurd (Finset.mem_univ b) hb
        exact hcalc.symm.trans hsum0
      -- Show `H` has both a strictly positive and a strictly negative eigenvalue
      let μH : Fin (r + 1) → ℝ := hH_herm.eigenvalues
      let UH : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := hH_herm.eigenvectorUnitary
      have hUH_mem := hH_herm.eigenvectorUnitary.property
      have hUH_UHT : UH * UHᵀ = 1 := by
        have h := (Matrix.mem_unitaryGroup_iff (A := UH)).mp hUH_mem
        simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
      have hspecH : H = UH * Matrix.diagonal μH * UHᵀ := by
        simpa [UH, μH, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hH_herm.spectral_theorem
      have hH_diag_val : ∀ c : Fin (r + 1), H c c = ∑ k : Fin (r + 1), μH k * UH c k ^ 2 := by
        intro c
        rw [hspecH, Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      have hμ_ne : ∃ k : Fin (r + 1), μH k ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hH_ne
        rw [hspecH]
        have hd0 : Matrix.diagonal μH = 0 := by
          ext a b; simp [Matrix.diagonal_apply, hall]
        rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
      have hUH_col_norm : ∀ k : Fin (r + 1), ∑ c : Fin (r + 1), UH c k ^ 2 = 1 := by
        intro k
        have hUTU_H : UHᵀ * UH = 1 := by
          have h := (Matrix.mem_unitaryGroup_iff' (A := UH)).mp hUH_mem
          simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
        have hkk := congrFun (congrFun hUTU_H k) k
        simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hkk
      have hex_pos : ∃ k : Fin (r + 1), 0 < μH k := by
        by_contra hnopos
        push Not at hnopos
        have hHcc_le : ∀ c : Fin (r + 1), H c c ≤ 0 := by
          intro c
          rw [hH_diag_val c]
          exact Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hnopos k) (sq_nonneg _))
        have hterm_le : ∀ c : Fin (r + 1), ev (e c).1 * H c c ≤ 0 := fun c =>
          mul_nonpos_of_nonneg_of_nonpos (hev_pos c).le (hHcc_le c)
        have hterm_zero : ∀ c : Fin (r + 1), ev (e c).1 * H c c = 0 := by
          intro c
          have h := (Finset.sum_eq_zero_iff_of_nonpos (fun a _ => hterm_le a)).mp htr0 c
            (Finset.mem_univ c)
          exact h
        have hHcc_zero : ∀ c : Fin (r + 1), H c c = 0 := by
          intro c
          rcases mul_eq_zero.mp (hterm_zero c) with h1 | h2
          · exact absurd h1 (hev_pos c).ne'
          · exact h2
        have hsum_μ : ∑ k : Fin (r + 1), μH k = 0 := by
          calc
            ∑ k : Fin (r + 1), μH k
                = ∑ k : Fin (r + 1), μH k * (∑ c : Fin (r + 1), UH c k ^ 2) := by
                  refine Finset.sum_congr rfl (fun k _ => by rw [hUH_col_norm k, mul_one])
            _ = ∑ c : Fin (r + 1), ∑ k : Fin (r + 1), μH k * UH c k ^ 2 := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            _ = ∑ c : Fin (r + 1), H c c := by
                  refine Finset.sum_congr rfl (fun c _ => (hH_diag_val c).symm)
            _ = 0 := Finset.sum_eq_zero (fun c _ => hHcc_zero c)
        obtain ⟨k, hk⟩ := hμ_ne
        have hk0 : μH k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hnopos j)).mp hsum_μ k (Finset.mem_univ k)
        exact hk hk0
      have hex_neg : ∃ k : Fin (r + 1), μH k < 0 := by
        by_contra hnoneg
        push Not at hnoneg
        have hHcc_ge : ∀ c : Fin (r + 1), 0 ≤ H c c := by
          intro c
          rw [hH_diag_val c]
          exact Finset.sum_nonneg (fun k _ => mul_nonneg (hnoneg k) (sq_nonneg _))
        have hterm_ge : ∀ c : Fin (r + 1), 0 ≤ ev (e c).1 * H c c := fun c =>
          mul_nonneg (hev_pos c).le (hHcc_ge c)
        have hHcc_zero : ∀ c : Fin (r + 1), H c c = 0 := by
          intro c
          have h := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm_ge a)).mp htr0 c
            (Finset.mem_univ c)
          rcases mul_eq_zero.mp h with h1 | h2
          · exact absurd h1 (hev_pos c).ne'
          · exact h2
        have hsum_μ : ∑ k : Fin (r + 1), μH k = 0 := by
          calc
            ∑ k : Fin (r + 1), μH k
                = ∑ k : Fin (r + 1), μH k * (∑ c : Fin (r + 1), UH c k ^ 2) := by
                  refine Finset.sum_congr rfl (fun k _ => by rw [hUH_col_norm k, mul_one])
            _ = ∑ c : Fin (r + 1), ∑ k : Fin (r + 1), μH k * UH c k ^ 2 := by
                  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            _ = ∑ c : Fin (r + 1), H c c := by
                  refine Finset.sum_congr rfl (fun c _ => (hH_diag_val c).symm)
            _ = 0 := Finset.sum_eq_zero (fun c _ => hHcc_zero c)
        obtain ⟨k, hk⟩ := hμ_ne
        have hk0 : μH k = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnoneg j)).mp hsum_μ k (Finset.mem_univ k)
        exact hk hk0
      -- Extremal eigenvalues `Mpos > 0`, `Mneg < 0`
      have hne_univ : (Finset.univ : Finset (Fin (r + 1))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨jpos, _, hjpos⟩ := Finset.exists_max_image Finset.univ μH hne_univ
      obtain ⟨jneg, _, hjneg⟩ := Finset.exists_min_image Finset.univ μH hne_univ
      have hMpos : 0 < μH jpos := by
        obtain ⟨k, hk⟩ := hex_pos
        exact lt_of_lt_of_le hk (hjpos k (Finset.mem_univ k))
      have hMneg : μH jneg < 0 := by
        obtain ⟨k, hk⟩ := hex_neg
        exact lt_of_le_of_lt (hjneg k (Finset.mem_univ k)) hk
      let tpos : ℝ := -(1 / μH jneg)
      let tneg : ℝ := -(1 / μH jpos)
      have htpos_pos : 0 < tpos := by
        dsimp [tpos]; exact neg_pos.mpr (div_neg_of_pos_of_neg one_pos hMneg)
      have htneg_neg : tneg < 0 := by
        dsimp [tneg]; exact neg_neg_of_pos (div_pos one_pos hMpos)
      -- Helper: for any `t` such that `∀ k, 0 ≤ 1 + t * μH k` and `∃ j0, 1 + t * μH j0 = 0`,
      -- `R_t := A * (1 + t • H) * Aᵀ` is in `P_d d` and has `rank ≤ r`!
      have hstep : ∀ t : ℝ,
          (∀ k : Fin (r + 1), 0 ≤ 1 + t * μH k) →
          (∃ j0 : Fin (r + 1), 1 + t * μH j0 = 0) →
          A * ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H) * Aᵀ ∈ elliptope d ∧
            (A * ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H) * Aᵀ).rank ≤ r := by
        intro t hnn ⟨j0, hj0⟩
        let D : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
          Matrix.diagonal (fun k => 1 + t * μH k)
        have hM_eq : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H = UH * D * UHᵀ := by
          have h1 : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) = UH * 1 * UHᵀ := by
            rw [Matrix.mul_one, hUH_UHT]
          have h2 : t • H = UH * (t • Matrix.diagonal μH) * UHᵀ := by
            rw [hspecH, Matrix.mul_smul, Matrix.smul_mul]
          rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
          congr 2
          ext a b
          by_cases hab : a = b
          · subst hab; simp [D]
          · simp [D, hab]
        have hB : ∃ B : Matrix (Fin d) (Fin (r + 1)) ℝ, A * (1 + t • H) * Aᵀ = B * Bᵀ := by
          let Dhalf : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
            Matrix.diagonal (fun k => Real.sqrt (1 + t * μH k))
          have hDhalf : Dhalf * Dhalfᵀ = D := by
            ext a b
            by_cases hab : a = b
            · subst hab
              simp [Dhalf, D, Matrix.mul_diagonal, Matrix.diagonal_transpose,
                Real.mul_self_sqrt (hnn a)]
            · simp [Dhalf, D, Matrix.mul_diagonal, Matrix.diagonal_transpose, hab]
          refine ⟨A * UH * Dhalf, ?_⟩
          rw [hM_eq, ← hDhalf, Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        obtain ⟨B, hB_eq⟩ := hB
        have hpsd_t : (A * (1 + t • H) * Aᵀ).PosSemidef := by
          rw [hB_eq]; exact posSemidef_mul_transpose B
        have hdiag_t : ∀ i : Fin d,
            (A * ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H) * Aᵀ) i i = 1 := by
          intro i
          have hlin : A * ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H) * Aᵀ =
              A * Aᵀ + t • (A * H * Aᵀ) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
          rw [hlin, hAA, Matrix.add_apply, Matrix.smul_apply, hdiagH i, smul_zero, add_zero]
          exact hR.2.2 i
        have hrank_t :
            (A * ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H) * Aᵀ).rank ≤ r := by
          have hle1 :
              (A * ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H) * Aᵀ).rank ≤
                ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H).rank :=
            calc
              (A * ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H) * Aᵀ).rank
                  ≤ (A * ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H)).rank :=
                    (Matrix.rank_mul_le _ _).trans (min_le_left _ _)
              _ ≤ ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H).rank :=
                    (Matrix.rank_mul_le _ _).trans (min_le_right _ _)
          have hle2 : ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) + t • H).rank ≤ D.rank := by
            rw [hM_eq]
            exact
              ((Matrix.rank_mul_le _ _).trans (min_le_left _ _)).trans
                ((Matrix.rank_mul_le _ _).trans (min_le_right _ _))
          have hDrank : D.rank ≤ r := by
            rw [rank_diagonal_eq_card_ne_zero]
            have hss : Finset.univ.filter (fun k : Fin (r + 1) => 1 + t * μH k ≠ 0) ⊆
                Finset.univ.erase j0 := by
              intro k hk
              rw [Finset.mem_erase]
              refine ⟨?_, Finset.mem_univ k⟩
              intro hkj
              subst hkj
              exact (Finset.mem_filter.mp hk).2 hj0
            have hle := Finset.card_le_card hss
            rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
              Fintype.card_fin] at hle
            omega
          exact (hle1.trans hle2).trans hDrank
        exact ⟨⟨hpsd_t.isHermitian, hpsd_t, hdiag_t⟩, hrank_t⟩
      have hpos_spec := hstep tpos
        (fun k => by
          have hk : μH jneg ≤ μH k := hjneg k (Finset.mem_univ k)
          dsimp [tpos]
          have hdiv : μH k / μH jneg ≤ 1 := (div_le_one_of_neg hMneg).mpr hk
          linarith [show -(1 / μH jneg) * μH k = -(μH k / μH jneg) by ring])
        ⟨jneg, by dsimp [tpos]; field_simp [hMneg.ne]; ring⟩
      have hneg_spec := hstep tneg
        (fun k => by
          have hk : μH k ≤ μH jpos := hjpos k (Finset.mem_univ k)
          dsimp [tneg]
          have hdiv : μH k / μH jpos ≤ 1 := (div_le_one hMpos).mpr hk
          linarith [show -(1 / μH jpos) * μH k = -(μH k / μH jpos) by ring])
        ⟨jpos, by dsimp [tneg]; field_simp [hMpos.ne]; ring⟩
      have hRpos_mem : A * (1 + tpos • H) * Aᵀ ∈ marginCompatibleSet arcsineLaw arcsineLawStandardized d :=
        ih _ hpos_spec.1 hpos_spec.2
      have hRneg_mem : A * (1 + tneg • H) * Aᵀ ∈ marginCompatibleSet arcsineLaw arcsineLawStandardized d :=
        ih _ hneg_spec.1 hneg_spec.2
      let α : ℝ := tpos / (tpos - tneg)
      let β : ℝ := (-tneg) / (tpos - tneg)
      have hden : 0 < tpos - tneg := by linarith
      have hα_nn : 0 ≤ α := div_nonneg htpos_pos.le hden.le
      have hβ_nn : 0 ≤ β := div_nonneg (by linarith) hden.le
      have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hden.ne']; ring
      have hcomb_eq :
          α • (A * (1 + tneg • H) * Aᵀ) + β • (A * (1 + tpos • H) * Aᵀ) = R := by
        have hlin1 : A * (1 + tneg • H) * Aᵀ = R + tneg • (A * H * Aᵀ) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hAA, Matrix.mul_smul, Matrix.smul_mul]
        have hlin2 : A * (1 + tpos • H) * Aᵀ = R + tpos • (A * H * Aᵀ) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hAA, Matrix.mul_smul, Matrix.smul_mul]
        rw [hlin1, hlin2]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hzero_coeff : α * tneg + β * tpos = 0 := by
          dsimp [α, β]; field_simp [hden.ne']; ring
        calc
          α * (R i j + tneg * (A * H * Aᵀ) i j) + β * (R i j + tpos * (A * H * Aᵀ) i j)
              = (α + β) * R i j + (α * tneg + β * tpos) * (A * H * Aᵀ) i j := by ring
          _ = R i j := by rw [hαβ, hzero_coeff]; ring
      rw [← hcomb_eq]
      exact S_dF_convex_comb arcsineLaw arcsineLawStandardized d hRneg_mem hRpos_mem hα_nn hβ_nn hαβ

/-- Section 4, Theorem `thm:arcsine`: the arcsine-compatible set equals the
elliptope if and only if the dimension is at most five. Both directions are
proved from scratch (combining the six-diagonal icosahedron obstruction for
`d ≥ 6` with an elementary rank-reduction proof of the Devroye–Letac theorem
for `d ≤ 5`). -/
theorem arcsine_compatibility_iff_dim_le_five
    (d : ℕ) :
    marginCompatibleSet arcsineLaw arcsineLawStandardized d = elliptope d ↔ d ≤ 5 := by
  constructor
  · intro heq
    by_contra hnotle
    have hd6 : 6 ≤ d := by omega
    obtain ⟨_hraw, hunit, hspan, hquartic⟩ := icosahedron_quartic_identity
    have hw : ∀ _ : Fin 6, (0 : ℝ) < 1 := fun _ => one_pos
    have hq4 : Integrable (fun x : ℝ => x ^ 4) arcsineLaw :=
      arcsineLaw_integrable_of_continuous (continuous_pow 4)
    have hnot6 : ¬ MarginCompatible arcsineLaw arcsineLawStandardized 6
        (gramMatrix icosahedronVectors) := by
      refine quartic_identity_incompatibility arcsineLaw arcsineLawStandardized
        icosahedronVectors (fun _ => 1) (6 / 5) (3 / 2) hunit hspan hw (by norm_num)
        hq4 arcsineLaw_moments.2.2 (by simpa using hquartic) ?_
      norm_num
    have hcorr6 : CorrelationMatrix 6 (gramMatrix icosahedronVectors) := by
      let A : Matrix (Fin 6) (Fin 3) ℝ := fun i j => icosahedronVectors i j
      have hAA : A * Aᵀ = gramMatrix icosahedronVectors := by ext i j; rfl
      have hpsd : Matrix.PosSemidef (A * Aᵀ) := posSemidef_mul_transpose A
      refine ⟨?_, ?_, ?_⟩
      · rw [← hAA]; exact hpsd.isHermitian
      · rw [← hAA]; exact hpsd
      · intro i
        have hu : ∑ l : Fin 3, icosahedronVectors i l ^ 2 = 1 := hunit i
        simpa [gramMatrix, innerVec, sq] using hu
    obtain ⟨hcorrd, hnotd⟩ :=
      correlationMatrix_padding_incompatibility arcsineLaw arcsineLawStandardized
        hd6 hcorr6 hnot6
    have hmemP : padMatrix (gramMatrix icosahedronVectors) d ∈ elliptope d := hcorrd
    rw [← heq] at hmemP
    exact hnotd hmemP
  · intro hd
    refine Set.Subset.antisymm (S_dF_subset_P_d arcsineLaw arcsineLawStandardized d) ?_
    intro R hR
    exact arcsine_compatible_of_dim_le_five d hd R.rank R hR le_rfl

end Paper
