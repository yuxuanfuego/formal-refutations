module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Paper

/-!
# A counterexample to the Gowers `U^k` uncertainty conjecture for `k ≥ 6`

Stage-A skeleton: exact definitions from the source paper (on the paper's domain `N ≥ 2`,
`d ≥ 1`), the explicit witness on `ℤ/3ℤ`, and `sorry`-stubbed statements for every planned item.
-/

/-- The real number `a / N` associated with the residue `a : ZMod N`, used to build the
additive characters `χ(t) = exp(2πi t / N)` of the paper.  The paper assumes `N ≥ 2`. -/
noncomputable def residueAngle (N : ℕ) (_hN : 2 ≤ N) (a : ZMod N) : ℝ :=
  ((a.val : ℕ) : ℝ) / (N : ℝ)

/-- The additive character `χ(a) = exp(2πi · a / N)` on `ZMod N`, for `N ≥ 2`. -/
noncomputable def fourierChar (N : ℕ) (hN : 2 ≤ N) (a : ZMod N) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (residueAngle N hN a : ℂ))

/-- The standard dot product `m · x` on `(ZMod N)^d = Fin d → ZMod N`. -/
def dotZMod {N d : ℕ} (m x : Fin d → ZMod N) : ZMod N := ∑ i : Fin d, m i * x i

/-- The normalization factor `N^{-d/2}` of the paper's Fourier transform, for `N ≥ 2` and
`d ≥ 1`. -/
noncomputable def fourierNormFactor (N d : ℕ) (_hN : 2 ≤ N) (_hd : 1 ≤ d) : ℝ :=
  (Real.sqrt ((N : ℝ) ^ d))⁻¹

/-- The unnormalized Fourier sum `∑_{x ∈ G} f(x) χ(-m · x)`, for `N ≥ 2` and `d ≥ 1`. -/
noncomputable def fourierSum {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (_hd : 1 ≤ d)
    (f : (Fin d → ZMod N) → ℂ) (m : Fin d → ZMod N) : ℂ :=
  ∑ x : Fin d → ZMod N, f x * fourierChar N hN (-dotZMod m x)

/-- The Fourier transform `f̂(m) = N^{-d/2} ∑_{x ∈ G} f(x) χ(-m · x)`, for `N ≥ 2` and
`d ≥ 1`. -/
noncomputable def fourier {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 1 ≤ d)
    (f : (Fin d → ZMod N) → ℂ) (m : Fin d → ZMod N) : ℂ :=
  (fourierNormFactor N d hN hd : ℂ) * fourierSum (N := N) (d := d) hN hd f m

/-- The Fourier support `Σ = supp(f̂)`, for `N ≥ 2` and `d ≥ 1`. -/
noncomputable def fourierSupport {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 1 ≤ d)
    (f : (Fin d → ZMod N) → ℂ) : Set (Fin d → ZMod N) :=
  {m | fourier (N := N) (d := d) hN hd f m ≠ 0}

/-- The finite support `E = supp(f)` of a function on a finite type. -/
noncomputable def supportFinset {α : Type*} [Fintype α] (f : α → ℂ) : Finset α := by
  classical exact Finset.univ.filter (fun x => f x ≠ 0)

/-- The indicator function `1_S` of a set `S`. -/
noncomputable def indicator {α : Type*} (S : Set α) (x : α) : ℂ := by
  classical exact if x ∈ S then 1 else 0

/-- The Hamming weight `|w|` of a vertex `w ∈ {0,1}^k`. -/
def vertexWeight {k : ℕ} (w : Fin k → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => w i = true)).card

/-- The `n`-fold iterated complex conjugation `Conj^n`. -/
def conjIter (n : ℕ) (z : ℂ) : ℂ := ((starRingEnd ℂ : ℂ → ℂ))^[n] z

/-- The cube product `∏_{w ∈ {0,1}^k} Conj^{|w|} f(x + w · h)` appearing in the Gowers norm. -/
def gowersVertexProduct {G : Type*} [AddCommGroup G] {k : ℕ} (f : G → ℂ) (x : G)
    (h : Fin k → G) : ℂ :=
  ∏ w : Fin k → Bool, conjIter (vertexWeight w) (f (x + ∑ i : Fin k, if w i then h i else 0))

/-- The `2^k`-th power of the Gowers norm, i.e. the paper's expression
`N^{-d(k+1)} ∑_x ∑_{h_1,…,h_k} ∏_w Conj^{|w|} f(x + w · h)`, for `N ≥ 2` and `d ≥ 1`. -/
noncomputable def gowersPowSum (N d k : ℕ) [NeZero N] (_hN : 2 ≤ N) (_hd : 1 ≤ d)
    (f : (Fin d → ZMod N) → ℂ) : ℂ :=
  ((((N : ℝ) ^ (d * (k + 1)))⁻¹ : ℝ) : ℂ) *
    ∑ x : Fin d → ZMod N, ∑ h : Fin k → (Fin d → ZMod N), gowersVertexProduct f x h

/-- The Gowers `U^k` norm, defined as the nonnegative `2^k`-th root of `gowersPowSum`.  On the
paper's domain (`N ≥ 2`, `d ≥ 1`) the powered Gowers expression is real and nonnegative, so this
coincides with the paper's definition; taking the modulus first keeps the real root totalized
only on nonnegative inputs. -/
noncomputable def gowersNorm (N d k : ℕ) [NeZero N] (hN : 2 ≤ N) (hd : 1 ≤ d)
    (f : (Fin d → ZMod N) → ℂ) : ℝ :=
  ‖gowersPowSum N d k hN hd f‖ ^ ((1 : ℝ) / ((2 : ℝ) ^ k))

/-- The exponent `2^k / (k + 1)` occurring in the uncertainty inequality. -/
noncomputable def gowersExponent (k : ℕ) : ℝ := ((2 : ℝ) ^ k) / ((k : ℝ) + 1)

/-- A set `S ⊆ G` is a coset if `S = y + H` for some `y : G` and some subgroup `H ≤ G`. -/
def IsAdditiveCoset {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∃ (y : G) (H : AddSubgroup G), S = (fun h : G => y + h) '' (H : Set G)

/-- The refuted claim (Section "What remains", Conjecture `conj:restricted`, equality clause):
for `2 ≤ k ≤ 5`, `N ≥ 2`, `d ≥ 1` and every nonzero `f : (ℤ/Nℤ)^d → ℂ`, the inequality
`1 ≤ |supp f| · ‖1_{supp f̂}‖_{U^k}^{2^k/(k+1)}` holds, with equality if and only if the Fourier
support of `f` is a coset of a subgroup. -/
def gowersUncertaintyEqualityClaim : Prop :=
  ∀ (k : ℕ), 2 ≤ k → k ≤ 5 →
    ∀ (N : ℕ) [NeZero N], (hN : 2 ≤ N) →
      ∀ (d : ℕ), (hd : 1 ≤ d) →
        ∀ (f : (Fin d → ZMod N) → ℂ), f ≠ 0 →
          let rhs := ((supportFinset f).card : ℝ) *
            gowersNorm N d k hN hd
              (indicator (fourierSupport (N := N) (d := d) hN hd f)) ^ gowersExponent k
          1 ≤ rhs ∧ (rhs = 1 ↔ IsAdditiveCoset (fourierSupport (N := N) (d := d) hN hd f))

/-- The witness `f : ℤ/3ℤ → ℂ` with `f(0) = f(1) = -1` and `f(2) = 0`. -/
def witness : ZMod 3 → ℂ := fun t => if t = 0 then -1 else if t = 1 then -1 else 0

/-- The witness regarded as a function on `(ℤ/3ℤ)^1 = Fin 1 → ZMod 3`. -/
def witnessFin : (Fin 1 → ZMod 3) → ℂ := fun x => witness (x 0)

/-- The primitive cube root of unity `ζ = exp(2πi/3)`. -/
noncomputable def zeta : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

theorem counterexample_function : witness ≠ 0 ∧ witnessFin ≠ 0 := by
  constructor
  · intro h
    have h0 : witness 0 = -1 := by simp [witness]
    have h1 : (-1 : ℂ) = 0 := by
      rw [← h0]
      exact congr_fun h 0
    simp at h1
  · intro h
    have h0 : witnessFin (fun _ : Fin 1 => (0 : ZMod 3)) = -1 := by simp [witnessFin, witness]
    have h1 : (-1 : ℂ) = 0 := by
      rw [← h0]
      exact congr_fun h _
    simp at h1

private lemma witness_ne_zero_iff (t : ZMod 3) : witness t ≠ 0 ↔ t = 0 ∨ t = 1 := by
  unfold witness
  by_cases h0 : t = 0
  · simp [h0]
  · by_cases h1 : t = 1
    · simp [h1]
    · simp [h0, h1]

private lemma mem_supportFinset {α : Type*} [Fintype α] (f : α → ℂ) (x : α) :
    x ∈ supportFinset f ↔ f x ≠ 0 := by
  simp [supportFinset]

private lemma supportFinset_witness : supportFinset witness = {0, 1} := by
  ext t
  rw [mem_supportFinset, Finset.mem_insert, Finset.mem_singleton]
  exact witness_ne_zero_iff t

private lemma fin1_fun_eq (x : Fin 1 → ZMod 3) (c : ZMod 3) :
    (x = fun _ : Fin 1 => c) ↔ x 0 = c := by
  constructor
  · intro h
    exact congr_fun h 0
  · intro h
    funext i
    fin_cases i
    exact h

private lemma supportFinset_witnessFin :
    supportFinset witnessFin =
      {fun _ : Fin 1 => (0 : ZMod 3), fun _ : Fin 1 => (1 : ZMod 3)} := by
  ext x
  rw [mem_supportFinset, Finset.mem_insert, Finset.mem_singleton]
  change witness (x 0) ≠ 0 ↔
    x = (fun _ : Fin 1 => (0 : ZMod 3)) ∨
      x = (fun _ : Fin 1 => (1 : ZMod 3))
  rw [witness_ne_zero_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl ((fin1_fun_eq x 0).2 h)
    · exact Or.inr ((fin1_fun_eq x 1).2 h)
  · rintro (h | h)
    · exact Or.inl ((fin1_fun_eq x 0).1 h)
    · exact Or.inr ((fin1_fun_eq x 1).1 h)

/-- The support of the witness is `{0,1}`, of cardinality two. -/
theorem counterexample_support :
    supportFinset witness = {0, 1} ∧ (supportFinset witness).card = 2 ∧
      (supportFinset witnessFin).card = 2 := by
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have hpair : (fun _ : Fin 1 => (0 : ZMod 3)) ≠
      (fun _ : Fin 1 => (1 : ZMod 3)) := by
    intro h
    exact h01 (congr_fun h 0)
  refine ⟨supportFinset_witness, ?_, ?_⟩
  · rw [supportFinset_witness, Finset.card_pair h01]
  · rw [supportFinset_witnessFin, Finset.card_pair hpair]

/-- The cube root of unity `ζ = exp(2πi/3)` satisfies `ζ³ = 1`, `ζ ≠ 1`, `ζ ≠ 0` and
`1 + ζ + ζ² = 0`. -/
theorem cube_root_of_unity_identities :
    zeta ^ 3 = 1 ∧ zeta ≠ 1 ∧ zeta ≠ 0 ∧ 1 + zeta + zeta ^ 2 = 0 := by
  have h3 : zeta ^ 3 = 1 := by
    unfold zeta
    rw [pow_succ, pow_two, ← Complex.exp_add, ← Complex.exp_add]
    have harg : 2 * (Real.pi : ℂ) * Complex.I / 3 + 2 * (Real.pi : ℂ) * Complex.I / 3 +
        2 * (Real.pi : ℂ) * Complex.I / 3 = 2 * (Real.pi : ℂ) * Complex.I := by ring
    rw [harg, Complex.exp_two_pi_mul_I]
  have hne1 : zeta ≠ 1 := by
    intro h
    unfold zeta at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨n, hn⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_zero]
      intro h0
      exact Real.pi_ne_zero (Complex.ofReal_injective h0)
    have hbase : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * 1 =
        (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) + (n : ℂ) + (n : ℂ)) := by
      calc
        (2 * (Real.pi : ℂ) * Complex.I) * 1 = 2 * (Real.pi : ℂ) * Complex.I := by ring
        _ = (2 * (Real.pi : ℂ) * Complex.I / 3) * 3 := by ring
        _ = ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * 3 := by rw [hn]
        _ = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) + (n : ℂ) + (n : ℂ)) := by ring
    have hn3 : (1 : ℂ) = (n : ℂ) + (n : ℂ) + (n : ℂ) := mul_left_cancel₀ hbase hmul
    have hz' : ((1 : ℤ) : ℂ) = ((n + n + n : ℤ) : ℂ) := by
      simp only [Int.cast_add, Int.cast_one]
      exact hn3
    have hz : (1 : ℤ) = n + n + n := Int.cast_injective hz'
    omega
  have hne0 : zeta ≠ 0 := by
    unfold zeta
    exact Complex.exp_ne_zero _
  refine ⟨h3, hne1, hne0, ?_⟩
  have hfac : (zeta - 1) * (1 + zeta + zeta ^ 2) = 0 := by
    calc
      (zeta - 1) * (1 + zeta + zeta ^ 2) = zeta ^ 3 - 1 := by ring
      _ = 0 := by rw [h3]; ring
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hne1
  · exact h

private lemma fourierChar3_zero :
    fourierChar 3 (by decide) 0 = 1 := by
  have hv : (0 : ZMod 3).val = 0 := by decide
  unfold fourierChar residueAngle
  rw [hv]
  simp

private lemma fourierChar3_one :
    fourierChar 3 (by decide) 1 = zeta := by
  have hv : (1 : ZMod 3).val = 1 := by decide
  unfold fourierChar residueAngle zeta
  rw [hv]
  apply congrArg Complex.exp
  push_cast
  ring

private lemma fourierChar3_two :
    fourierChar 3 (by decide) 2 = zeta ^ 2 := by
  have hv : (2 : ZMod 3).val = 2 := by decide
  unfold fourierChar residueAngle zeta
  rw [hv, pow_two, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

private lemma sum_fin1_zmod3 (g : (Fin 1 → ZMod 3) → ℂ) :
    ∑ x : Fin 1 → ZMod 3, g x = ∑ t : ZMod 3, g (fun _ => t) := by
  let e : (Fin 1 → ZMod 3) ≃ ZMod 3 :=
    { toFun := fun x => x 0
      invFun := fun t _ => t
      left_inv := fun x => by
        funext i
        fin_cases i
        rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e g (fun t => g (fun _ => t)) ?_
  intro x
  apply congrArg g
  funext i
  fin_cases i
  rfl

private lemma sum_zmod3 (g : ZMod 3 → ℂ) :
    ∑ t : ZMod 3, g t = g 0 + g 1 + g 2 := by
  change ∑ t : Fin 3, g t = g 0 + g 1 + g 2
  exact Fin.sum_univ_three g

private lemma witness_two : witness 2 = 0 := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  unfold witness
  simp only [h20, h21, ↓reduceIte]

private lemma fourierSum_witnessFin_eq (m : ZMod 3) :
    fourierSum (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => m) =
      ∑ t : ZMod 3, witness t * fourierChar 3 (by decide) (-(m * t)) := by
  unfold fourierSum
  rw [sum_fin1_zmod3]
  simp [dotZMod, witnessFin]

private lemma fourierSum_witnessFin_zero :
    fourierSum (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (0 : ZMod 3)) = -2 := by
  rw [fourierSum_witnessFin_eq, sum_zmod3]
  have ha0 : -(0 * (0 : ZMod 3)) = 0 := by decide
  have ha1 : -(0 * (1 : ZMod 3)) = 0 := by decide
  have ha2 : -(0 * (2 : ZMod 3)) = 0 := by decide
  have hw0 : witness 0 = -1 := by simp [witness]
  have hw1 : witness 1 = -1 := by simp [witness]
  rw [ha0, ha1, ha2, hw0, hw1, witness_two, fourierChar3_zero]
  norm_num

private lemma fourierSum_witnessFin_one :
    fourierSum (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (1 : ZMod 3)) = zeta := by
  rw [fourierSum_witnessFin_eq, sum_zmod3]
  have ha0 : -(1 * (0 : ZMod 3)) = 0 := by decide
  have ha1 : -(1 * (1 : ZMod 3)) = 2 := by decide
  have ha2 : -(1 * (2 : ZMod 3)) = 1 := by decide
  have hw0 : witness 0 = -1 := by simp [witness]
  have hw1 : witness 1 = -1 := by simp [witness]
  rw [ha0, ha1, ha2, hw0, hw1, witness_two,
    fourierChar3_zero, fourierChar3_two, fourierChar3_one]
  have hroot : 1 + zeta + zeta ^ 2 = 0 :=
    cube_root_of_unity_identities.2.2.2
  calc
    (-1 : ℂ) * 1 + (-1 : ℂ) * zeta ^ 2 + 0 * zeta
      = zeta - (1 + zeta + zeta ^ 2) := by ring
    _ = zeta := by rw [hroot]; ring

private lemma fourierSum_witnessFin_two :
    fourierSum (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (2 : ZMod 3)) = zeta ^ 2 := by
  rw [fourierSum_witnessFin_eq, sum_zmod3]
  have ha0 : -(2 * (0 : ZMod 3)) = 0 := by decide
  have ha1 : -(2 * (1 : ZMod 3)) = 1 := by decide
  have ha2 : -(2 * (2 : ZMod 3)) = 2 := by decide
  have hw0 : witness 0 = -1 := by simp [witness]
  have hw1 : witness 1 = -1 := by simp [witness]
  rw [ha0, ha1, ha2, hw0, hw1, witness_two,
    fourierChar3_zero, fourierChar3_one, fourierChar3_two]
  have hroot : 1 + zeta + zeta ^ 2 = 0 :=
    cube_root_of_unity_identities.2.2.2
  calc
    (-1 : ℂ) * 1 + (-1 : ℂ) * zeta + 0 * zeta ^ 2
      = zeta ^ 2 - (1 + zeta + zeta ^ 2) := by ring
    _ = zeta ^ 2 := by rw [hroot]; ring

private lemma fourierNormFactor3_ne_zero :
    (fourierNormFactor 3 1 (by decide) (by decide) : ℂ) ≠ 0 := by
  unfold fourierNormFactor
  rw [Complex.ofReal_ne_zero]
  apply inv_ne_zero
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  norm_num

private lemma fourier_witnessFin_ne_zero (m : ZMod 3)
    (hm : fourierSum (N := 3) (d := 1) (by decide) (by decide) witnessFin
      (fun _ : Fin 1 => m) ≠ 0) :
    fourier (N := 3) (d := 1) (by decide) (by decide) witnessFin
      (fun _ : Fin 1 => m) ≠ 0 := by
  unfold fourier
  exact mul_ne_zero fourierNormFactor3_ne_zero hm

/-- The unnormalized Fourier sums of the witness at the frequencies `0,1,2` are `-2`, `ζ` and
`ζ²`, and the corresponding normalized Fourier coefficients are all nonzero. -/
theorem counterexample_fourier_coefficients :
    fourierSum (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (0 : ZMod 3)) = -2 ∧
      fourierSum (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (1 : ZMod 3)) = zeta ∧
      fourierSum (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (2 : ZMod 3)) = zeta ^ 2 ∧
      fourier (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (0 : ZMod 3)) ≠ 0 ∧
      fourier (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (1 : ZMod 3)) ≠ 0 ∧
      fourier (N := 3) (d := 1) (by decide) (by decide) witnessFin
        (fun _ : Fin 1 => (2 : ZMod 3)) ≠ 0 := by
  refine ⟨fourierSum_witnessFin_zero, fourierSum_witnessFin_one,
    fourierSum_witnessFin_two, ?_, ?_, ?_⟩
  · apply fourier_witnessFin_ne_zero
    rw [fourierSum_witnessFin_zero]
    norm_num
  · apply fourier_witnessFin_ne_zero
    rw [fourierSum_witnessFin_one]
    exact cube_root_of_unity_identities.2.2.1
  · apply fourier_witnessFin_ne_zero
    rw [fourierSum_witnessFin_two]
    exact pow_ne_zero 2 cube_root_of_unity_identities.2.2.1

/-- The Fourier support of the witness is all of `(ℤ/3ℤ)^1`. -/
theorem counterexample_fourier_support :
    fourierSupport (N := 3) (d := 1) (by decide) (by decide) witnessFin = Set.univ := by
  ext m
  simp only [Set.mem_univ, iff_true]
  change fourier (N := 3) (d := 1) (by decide) (by decide) witnessFin m ≠ 0
  have hcases : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 := by
    revert m
    decide
  have hm : m = fun _ : Fin 1 => m 0 := by
    funext i
    fin_cases i
    rfl
  rw [hm]
  rcases hcases with h | h | h
  · rw [h]
    exact counterexample_fourier_coefficients.2.2.2.1
  · rw [h]
    exact counterexample_fourier_coefficients.2.2.2.2.1
  · rw [h]
    exact counterexample_fourier_coefficients.2.2.2.2.2

theorem univ_is_additive_coset {G : Type*} [AddCommGroup G] :
    IsAdditiveCoset (Set.univ : Set G) := by
  refine ⟨0, ⊤, ?_⟩
  ext x
  constructor
  · intro _
    exact ⟨x, by simp, by simp⟩
  · rintro ⟨_, _, _⟩
    exact Set.mem_univ x

private lemma conjIter_one (n : ℕ) : conjIter n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold conjIter at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    exact map_one (starRingEnd ℂ)

private lemma indicator_univ_eq_one (y : Fin 1 → ZMod 3) :
    indicator (Set.univ : Set (Fin 1 → ZMod 3)) y = 1 := by
  simp [indicator]

private lemma gowersVertexProduct_indicator_univ (x : Fin 1 → ZMod 3)
    (h : Fin 2 → Fin 1 → ZMod 3) :
    gowersVertexProduct (indicator (Set.univ : Set (Fin 1 → ZMod 3))) x h = 1 := by
  unfold gowersVertexProduct
  refine Finset.prod_eq_one fun w _ => ?_
  rw [indicator_univ_eq_one, conjIter_one]

/-- For the constant-one indicator of the full group, the fourth power of the `U²` norm is one. -/
theorem constant_one_u2_power :
    gowersPowSum 3 1 2 (by decide) (by decide)
      (indicator (Set.univ : Set (Fin 1 → ZMod 3))) = 1 := by
  unfold gowersPowSum
  simp_rw [gowersVertexProduct_indicator_univ]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul]
  push_cast
  norm_num

/-- The `U²` norm of the constant-one indicator of the full group is one. -/
theorem constant_one_u2_norm :
    gowersNorm 3 1 2 (by decide) (by decide)
      (indicator (Set.univ : Set (Fin 1 → ZMod 3))) = 1 := by
  unfold gowersNorm
  rw [constant_one_u2_power, norm_one, Real.one_rpow]

theorem counterexample_strict_inequality :
    ((supportFinset witnessFin).card : ℝ) *
        gowersNorm 3 1 2 (by decide) (by decide)
          (indicator (fourierSupport (N := 3) (d := 1) (by decide) (by decide) witnessFin)) ^
            gowersExponent 2 = 2 ∧
      1 < ((supportFinset witnessFin).card : ℝ) *
        gowersNorm 3 1 2 (by decide) (by decide)
          (indicator (fourierSupport (N := 3) (d := 1) (by decide) (by decide) witnessFin)) ^
            gowersExponent 2 := by
  have hcard : (supportFinset witnessFin).card = 2 := counterexample_support.2.2
  constructor
  · rw [counterexample_fourier_support, constant_one_u2_norm, hcard, Real.one_rpow]
    norm_num
  · rw [counterexample_fourier_support, constant_one_u2_norm, hcard, Real.one_rpow]
    norm_num

theorem premise_2_false : ¬ gowersUncertaintyEqualityClaim := by
  intro h
  have hspec := h 2 (by decide) (by decide) 3 (by decide) 1 (by decide) witnessFin
    counterexample_function.2
  obtain ⟨_, heq⟩ := hspec
  have hcos : IsAdditiveCoset
      (fourierSupport (N := 3) (d := 1) (by decide) (by decide) witnessFin) := by
    rw [counterexample_fourier_support]
    exact univ_is_additive_coset
  have h1 := heq.mpr hcos
  have h21 : (2 : ℝ) = 1 := counterexample_strict_inequality.1.symm.trans h1
  have hne : (2 : ℝ) ≠ 1 := by norm_num
  exact hne h21

end Paper

end
