module

public import Paper.Main
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace GoogleVerbatim

/-- Hamming weight `|ω|₁ = #{i | ω(i) = true}` on `{0,1}^d`. -/
def cubeWeight {d : ℕ} (ω : Fin d → Bool) : ℕ := #{i | ω i}

/-- Parity conjugation `C^k(z)`, equal to `z` for even `k` and to `conj z` for odd `k`. -/
noncomputable def parityConj (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else starRingEnd ℂ z

/-- Hypercube dot shift `ω · h = ∑ i, ωᵢ hᵢ`. -/
def cubeShift {d : ℕ} {G : Type*} [AddCommMonoid G] (ω : Fin d → Bool) (h : Fin d → G) : G :=
  ∑ i, if ω i then h i else 0

/-- Degree-`d` Gowers box inner product. -/
noncomputable def gowersBoxInner {d : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (f : (Fin d → Bool) → G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 h : (Fin d → G),
    ∏ ω : (Fin d → Bool), parityConj (cubeWeight ω) (f ω (x + cubeShift ω h))

/-- Diagonal degree-`d` Gowers box evaluation. -/
noncomputable def gowersBoxDiag {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) (f : G → ℂ) : ℂ :=
  gowersBoxInner (fun _ : Fin d → Bool ↦ f)

/-- Gowers `U^d(G)` functional `(Re Λ_{□ᵈ}(f))^(1/2ᵈ)`. -/
noncomputable def gowersNorm {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) (f : G → ℂ) : ℝ :=
  (gowersBoxDiag d f).re ^ ((1 : ℝ) / (2 ^ d : ℝ))

/-- Decidability-free finite support `{x | f(x) ≠ 0}` on a finite type. -/
noncomputable def supportFinset {α β : Type*} [Fintype α] [Zero β] (f : α → β) : Finset α :=
  (Set.toFinite (Function.support f)).toFinset

/-- Unitary discrete Fourier transform
`f̂(m) = N^{-d/2} ∑ x, f(x) χ(-m · x)`. -/
noncomputable def prodDFT {N d : ℕ} [NeZero N] (f : (Fin d → ZMod N) → ℂ)
    (m : Fin d → ZMod N) : ℂ :=
  (((N : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    ∑ x : Fin d → ZMod N, f x * ZMod.stdAddChar (-dotProduct m x)

/-- A finite set is an additive coset if it is a translate of an additive subgroup. -/
def IsAddCoset {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∃ (y : G) (H : AddSubgroup G), (A : Set G) = y +ᵥ (H : Set G)

/-- Literal signal-level restricted uncertainty conjecture at fixed order `k`. -/
def LiteralRestrictedSignalConjectureAt (k : ℕ) : Prop :=
  ∀ ⦃N : ℕ⦄ [NeZero N], 2 ≤ N → ∀ ⦃d : ℕ⦄, 1 ≤ d →
    ∀ f : (Fin d → ZMod N) → ℂ, f ≠ 0 →
      (1 ≤ (#(supportFinset f) : ℝ) *
        gowersNorm k
          ((supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
            (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1))) ∧
      (1 = (#(supportFinset f) : ℝ) *
        gowersNorm k
          ((supportFinset (prodDFT f) : Set (Fin d → ZMod N)).indicator
            (1 : (Fin d → ZMod N) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) ↔
        IsAddCoset (supportFinset (prodDFT f)))

/-- Literal signal-level restricted uncertainty conjecture for `2 ≤ k ≤ 5`. -/
def LiteralRestrictedSignalConjecture : Prop :=
  ∀ ⦃k : ℕ⦄, 2 ≤ k → k ≤ 5 → LiteralRestrictedSignalConjectureAt k

/-- The verbatim cube weight agrees definitionally with the local vertex weight. -/
theorem cubeWeight_eq_paper_vertexWeight {d : ℕ} (ω : Fin d → Bool) :
    cubeWeight ω = Paper.vertexWeight ω := by
  rfl

/-- Iterated complex conjugation agrees with parity conjugation. -/
theorem paper_conjIter_eq_parityConj (n : ℕ) (z : ℂ) :
    Paper.conjIter n z = parityConj n z := by
  induction n with
  | zero =>
      simp [Paper.conjIter, parityConj]
  | succ n ih =>
      simp only [Paper.conjIter] at ih ⊢
      rw [Function.iterate_succ_apply', ih]
      unfold parityConj
      by_cases h : Even n
      · simp [h, Nat.even_add_one]
      · simp [h, Nat.even_add_one]

/-- The verbatim cube shift agrees definitionally with the shift in the local vertex product. -/
theorem cubeShift_eq_paper_shift {d : ℕ} {G : Type*} [AddCommGroup G]
    (ω : Fin d → Bool) (h : Fin d → G) :
    cubeShift ω h = ∑ i : Fin d, if ω i then h i else 0 := by
  rfl

/-- The diagonal box evaluation is the averaged local Gowers vertex product. -/
theorem gowersBoxDiag_eq_paper_gowersVertexProduct {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) (f : G → ℂ) :
    gowersBoxDiag d f =
      𝔼 x : G, 𝔼 h : Fin d → G, Paper.gowersVertexProduct f x h := by
  unfold gowersBoxDiag gowersBoxInner
  simp only [Paper.gowersVertexProduct, cubeShift, paper_conjIter_eq_parityConj,
    cubeWeight_eq_paper_vertexWeight]

/-- The two finite-support definitions agree on complex-valued functions. -/
theorem supportFinset_eq_paper_supportFinset {α : Type*} [Fintype α] (f : α → ℂ) :
    supportFinset f = Paper.supportFinset f := by
  ext x
  simp [supportFinset, Paper.supportFinset]

/-- The finite-set and set-level additive-coset predicates agree. -/
theorem isAddCoset_iff_paper_isAdditiveCoset {G : Type*} [AddCommGroup G] (A : Finset G) :
    IsAddCoset A ↔ Paper.IsAdditiveCoset (A : Set G) := by
  unfold IsAddCoset Paper.IsAdditiveCoset
  constructor
  · rintro ⟨y, H, h⟩
    exact ⟨y, H, h⟩
  · rintro ⟨y, H, h⟩
    exact ⟨y, H, h⟩

/-- Under the canonical identification of the powered box sum with the real part of the
verbatim diagonal box evaluation, the local and verbatim Gowers norms agree. -/
theorem paper_gowersNorm_eq_google_of_diagonal_eq {N d k : ℕ} [NeZero N]
    (hN : 2 ≤ N) (hd : 1 ≤ d) (f : (Fin d → ZMod N) → ℂ)
    (hdiag : Paper.gowersPowSum N d k hN hd f = ((gowersBoxDiag k f).re : ℂ))
    (hnonneg : 0 ≤ (gowersBoxDiag k f).re) :
    Paper.gowersNorm N d k hN hd f = gowersNorm k f := by
  unfold Paper.gowersNorm gowersNorm
  rw [hdiag, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]

private theorem stdAddChar3 (a : ZMod 3) :
    (ZMod.stdAddChar a : ℂ) = Paper.fourierChar 3 (by decide) a := by
  have ha : ((a.val : ℤ) : ZMod 3) = a := by
    rw [Int.cast_natCast]
    exact ZMod.natCast_zmod_val a
  trans ZMod.stdAddChar ((a.val : ℤ) : ZMod 3)
  · rw [ha]
  · rw [ZMod.stdAddChar_coe]
    unfold Paper.fourierChar Paper.residueAngle
    apply congrArg Complex.exp
    push_cast
    ring

/-- The verbatim unitary Fourier transform agrees exactly with the local Fourier transform on
the minimal witness. -/
theorem prodDFT_witnessFin_eq (m : Fin 1 → ZMod 3) :
    prodDFT Paper.witnessFin m =
      Paper.fourier (N := 3) (d := 1) (by decide) (by decide) Paper.witnessFin m := by
  have hfactorReal :
      ((3 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) =
        (Real.sqrt (((3 : ℕ) : ℝ) ^ (1 : ℕ)))⁻¹ := by
    have hexp : -((1 : ℕ) : ℝ) / 2 = -(1 / 2 : ℝ) := by norm_num
    calc
      ((3 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / 2)
        = ((3 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hexp]
      _ = (((3 : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        apply Real.rpow_neg
        norm_num
      _ = (Real.sqrt ((3 : ℕ) : ℝ))⁻¹ := by rw [Real.sqrt_eq_rpow]
      _ = (Real.sqrt (((3 : ℕ) : ℝ) ^ (1 : ℕ)))⁻¹ := by
        have hpow : ((3 : ℕ) : ℝ) ^ (1 : ℕ) = (3 : ℕ) := by norm_num
        rw [hpow]
  have hfactor :
      ((((3 : ℕ) : ℝ) ^ (-((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
        (Paper.fourierNormFactor 3 1 (by decide) (by decide) : ℂ) := by
    unfold Paper.fourierNormFactor
    exact_mod_cast hfactorReal
  unfold prodDFT Paper.fourier
  rw [hfactor]
  congr 1
  unfold Paper.fourierSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have hdot : dotProduct m x = Paper.dotZMod m x := rfl
  rw [hdot, stdAddChar3]

/-- The Fourier support of the minimal witness in the verbatim definitions is the whole group. -/
theorem supportFinset_prodDFT_witnessFin :
    supportFinset (prodDFT Paper.witnessFin) = Finset.univ := by
  ext m
  rw [supportFinset_eq_paper_supportFinset]
  simp [Paper.supportFinset]
  rw [prodDFT_witnessFin_eq]
  have h := congrArg (fun S : Set (Fin 1 → ZMod 3) => m ∈ S)
    Paper.counterexample_fourier_support
  simpa [Paper.fourierSupport] using h

/-- The full finite group is an additive coset. -/
theorem univ_isAddCoset {G : Type*} [AddCommGroup G] [Fintype G] :
    IsAddCoset (Finset.univ : Finset G) := by
  refine ⟨0, ⊤, ?_⟩
  ext x
  simp

private theorem parityConj_one (k : ℕ) : parityConj k 1 = 1 := by
  unfold parityConj
  by_cases h : Even k <;> simp [h]
private theorem gowersBoxDiag_indicator_univ {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) :
    gowersBoxDiag d
      (((Finset.univ : Finset G) : Set G).indicator (1 : G → ℂ)) = 1 := by
  have huniv :
      ((Finset.univ : Finset G) : Set G).indicator (1 : G → ℂ) = fun _ => 1 := by
    ext x
    simp
  unfold gowersBoxDiag gowersBoxInner
  rw [huniv]
  simp only [parityConj_one, Finset.prod_const_one, Fintype.expect_const]

/-- The verbatim Gowers norm of the constant-one function is one at every order. -/
theorem gowersNorm_indicator_univ {G : Type*} [AddCommGroup G] [Fintype G] (d : ℕ) :
    gowersNorm d
      (((Finset.univ : Finset G) : Set G).indicator (1 : G → ℂ)) = 1 := by
  unfold gowersNorm
  rw [gowersBoxDiag_indicator_univ]
  simp

/-- The local and verbatim Gowers norms agree on the constant-one witness at order two. -/
theorem paper_gowersNorm_witness_eq_google :
    Paper.gowersNorm 3 1 2 (by decide) (by decide)
        (Paper.indicator (Set.univ : Set (Fin 1 → ZMod 3))) =
      gowersNorm 2
        (((Finset.univ : Finset (Fin 1 → ZMod 3)) : Set (Fin 1 → ZMod 3)).indicator
          (1 : (Fin 1 → ZMod 3) → ℂ)) := by
  rw [Paper.constant_one_u2_norm, gowersNorm_indicator_univ]

/-- The minimal witness is nonzero, has physical support cardinality two, and its verbatim
Fourier support is an additive coset. -/
theorem nonvacuity_witness :
    Paper.witnessFin ≠ 0 ∧
      (supportFinset Paper.witnessFin).card = 2 ∧
      IsAddCoset (supportFinset (prodDFT Paper.witnessFin)) := by
  refine ⟨Paper.counterexample_function.2, ?_, ?_⟩
  · rw [supportFinset_eq_paper_supportFinset]
    exact Paper.counterexample_support.2.2
  · rw [supportFinset_prodDFT_witnessFin]
    exact univ_isAddCoset

private theorem witness_rhs_eq_two (k : ℕ) :
    (#(supportFinset Paper.witnessFin) : ℝ) *
      gowersNorm k
        ((supportFinset (prodDFT Paper.witnessFin) : Set (Fin 1 → ZMod 3)).indicator
          (1 : (Fin 1 → ZMod 3) → ℂ)) ^ ((2 : ℝ) ^ k / ((k : ℝ) + 1)) = 2 := by
  have hcard : (supportFinset Paper.witnessFin).card = 2 := by
    rw [supportFinset_eq_paper_supportFinset]
    exact Paper.counterexample_support.2.2
  have hnorm :
      gowersNorm k
        ((supportFinset (prodDFT Paper.witnessFin) : Set (Fin 1 → ZMod 3)).indicator
          (1 : (Fin 1 → ZMod 3) → ℂ)) = 1 := by
    rw [supportFinset_prodDFT_witnessFin]
    exact gowersNorm_indicator_univ k
  rw [hcard, hnorm, Real.one_rpow]
  norm_num

/-- The minimal two-point witness refutes the verbatim fixed-order conjecture at order two. -/
theorem not_literalRestrictedSignalConjectureAt_two :
    ¬ LiteralRestrictedSignalConjectureAt 2 := by
  intro h
  have hspec := h (N := 3) (by decide) (d := 1) (by decide) Paper.witnessFin
    Paper.counterexample_function.2
  have hcos : IsAddCoset (supportFinset (prodDFT Paper.witnessFin)) :=
    nonvacuity_witness.2.2
  have heq := hspec.2.mpr hcos
  rw [witness_rhs_eq_two] at heq
  norm_num at heq

/-- The minimal two-point witness refutes the verbatim fixed-order conjecture at every order. -/
theorem not_literalRestrictedSignalConjectureAt (k : ℕ) :
    ¬ LiteralRestrictedSignalConjectureAt k := by
  intro h
  have hspec := h (N := 3) (by decide) (d := 1) (by decide) Paper.witnessFin
    Paper.counterexample_function.2
  have hcos : IsAddCoset (supportFinset (prodDFT Paper.witnessFin)) :=
    nonvacuity_witness.2.2
  have heq := hspec.2.mpr hcos
  rw [witness_rhs_eq_two k] at heq
  norm_num at heq

/-- The verbatim restricted signal conjecture across orders `2 ≤ k ≤ 5` is false. -/
theorem not_literalRestrictedSignalConjecture :
    ¬ LiteralRestrictedSignalConjecture := by
  intro h
  exact not_literalRestrictedSignalConjectureAt_two (h (k := 2) (by decide) (by decide))

end GoogleVerbatim

end
