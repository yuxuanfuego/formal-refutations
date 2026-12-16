module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Paper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A real linear subspace `E` of the real Hilbert space `H` is closed as a subset of `H`.
This is the closedness convention used throughout the paper. -/
abbrev IsClosedSubspace (E : Submodule ℝ H) : Prop :=
  IsClosed (E : Set H)

/-- For a closed linear subspace `E`, this is the bounded orthogonal projection `P_E`
onto `E`, regarded as a continuous linear map on the ambient Hilbert space. -/
noncomputable def orthProj (E : Submodule ℝ H) (hE : IsClosedSubspace E) :
    H →L[ℝ] H :=
  have : CompleteSpace E := hE.completeSpace_coe
  E.subtypeL.comp E.orthogonalProjectionOnto

/-- The reduced component of `E` on which the Friedrichs angle is measured:
`E ∩ (E ∩ F)⊥`. -/
noncomputable def ReducedSubspace (E F : Submodule ℝ H) : Submodule ℝ H :=
  E ⊓ (E ⊓ F)ᗮ

/-- The cosine of the Friedrichs angle between closed subspaces `E` and `F`, defined as
the supremum of `|⟨x, y⟩|` over `x ∈ E ∩ (E ∩ F)⊥` and `y ∈ F ∩ (E ∩ F)⊥`
with `‖x‖ ≤ 1` and `‖y‖ ≤ 1`. -/
noncomputable def friedrichsCos (E F : Submodule ℝ H)
    (_hE : IsClosedSubspace E) (_hF : IsClosedSubspace F) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ (ReducedSubspace E F : Set H),
    ∃ y ∈ (F ⊓ (E ⊓ F)ᗮ : Set H),
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = abs (inner ℝ x y)}

/-- The defining sets contain zero, and symmetry and Cauchy–Schwarz give
`0 ≤ c(E,F) ≤ 1` and `c(E,F) = c(F,E)`. -/
theorem friedrichsCos_basic (E F : Submodule ℝ H)
    (hE : IsClosedSubspace E) (hF : IsClosedSubspace F) :
    0 ≤ friedrichsCos E F hE hF ∧
    friedrichsCos E F hE hF ≤ 1 ∧
    friedrichsCos E F hE hF = friedrichsCos F E hF hE := by
  have _ : CompleteSpace H := inferInstance
  have hzero : 0 ∈ {r : ℝ | ∃ x ∈ (ReducedSubspace E F : Set H),
      ∃ y ∈ (F ⊓ (E ⊓ F)ᗮ : Set H),
        ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = abs (inner ℝ x y)} := by
    have hx : 0 ∈ (ReducedSubspace E F : Set H) :=
      SetLike.mem_coe.mpr (zero_mem (ReducedSubspace E F))
    have hy : 0 ∈ (F ⊓ (E ⊓ F)ᗮ : Set H) :=
      SetLike.mem_coe.mpr (zero_mem (F ⊓ (E ⊓ F)ᗮ))
    refine ⟨0, hx, 0, hy, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  have hle : ∀ r ∈ {r : ℝ | ∃ x ∈ (ReducedSubspace E F : Set H),
      ∃ y ∈ (F ⊓ (E ⊓ F)ᗮ : Set H),
        ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = abs (inner ℝ x y)}, r ≤ 1 := by
    rintro r ⟨x, -, y, -, hx, hy, rfl⟩
    calc
      abs (inner ℝ x y) ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg y) zero_le_one
      _ = 1 := one_mul 1
  have hsymm :
      {r : ℝ | ∃ x ∈ (ReducedSubspace E F : Set H),
        ∃ y ∈ (F ⊓ (E ⊓ F)ᗮ : Set H),
          ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = abs (inner ℝ x y)} =
      {r : ℝ | ∃ x ∈ (ReducedSubspace F E : Set H),
        ∃ y ∈ (E ⊓ (F ⊓ E)ᗮ : Set H),
          ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = abs (inner ℝ x y)} := by
    have hcomm : E ⊓ F = F ⊓ E := inf_comm E F
    ext r
    constructor
    · rintro ⟨x, hx, y, hy, hx1, hy1, hr⟩
      have hx' : x ∈ E ⊓ (E ⊓ F)ᗮ := SetLike.mem_coe.mp hx
      have hy' : y ∈ F ⊓ (E ⊓ F)ᗮ := SetLike.mem_coe.mp hy
      obtain ⟨hxE, hxO⟩ := Submodule.mem_inf.mp hx'
      obtain ⟨hyF, hyO⟩ := Submodule.mem_inf.mp hy'
      have hyR : y ∈ ReducedSubspace F E := by
        change y ∈ F ⊓ (F ⊓ E)ᗮ
        exact Submodule.mem_inf.mpr ⟨hyF, by
          rw [← hcomm]
          exact hyO⟩
      have hxR : x ∈ E ⊓ (F ⊓ E)ᗮ :=
        Submodule.mem_inf.mpr ⟨hxE, by
          rw [← hcomm]
          exact hxO⟩
      refine ⟨y, SetLike.mem_coe.mpr hyR, x, SetLike.mem_coe.mpr hxR,
        hy1, hx1, ?_⟩
      rw [hr, real_inner_comm]
    · rintro ⟨x, hx, y, hy, hx1, hy1, hr⟩
      have hx' : x ∈ F ⊓ (F ⊓ E)ᗮ := SetLike.mem_coe.mp hx
      have hy' : y ∈ E ⊓ (F ⊓ E)ᗮ := SetLike.mem_coe.mp hy
      obtain ⟨hxF, hxO⟩ := Submodule.mem_inf.mp hx'
      obtain ⟨hyE, hyO⟩ := Submodule.mem_inf.mp hy'
      have hyR : y ∈ ReducedSubspace E F := by
        change y ∈ E ⊓ (E ⊓ F)ᗮ
        exact Submodule.mem_inf.mpr ⟨hyE, by
          rw [hcomm]
          exact hyO⟩
      have hxR : x ∈ F ⊓ (E ⊓ F)ᗮ :=
        Submodule.mem_inf.mpr ⟨hxF, by
          rw [hcomm]
          exact hxO⟩
      refine ⟨y, SetLike.mem_coe.mpr hyR, x, SetLike.mem_coe.mpr hxR,
        hy1, hx1, ?_⟩
      rw [hr, real_inner_comm]
  refine ⟨?_, ?_, ?_⟩
  · unfold friedrichsCos
    exact le_csSup ⟨1, fun r hr => hle r hr⟩ hzero
  · unfold friedrichsCos
    exact csSup_le ⟨0, hzero⟩ (fun r hr => hle r hr)
  · unfold friedrichsCos
    rw [hsymm]

/-- Proposition p:easy: the Friedrichs cosine is the supremum of `‖P_F x‖` over the
unit ball of `E ∩ (E ∩ F)⊥`. -/
theorem friedrichsCos_eq_sup_projection_norm (E F : Submodule ℝ H)
    (hE : IsClosedSubspace E) (hF : IsClosedSubspace F) :
    friedrichsCos E F hE hF =
      sSup {r : ℝ | ∃ x ∈ (ReducedSubspace E F : Set H),
        ‖x‖ ≤ 1 ∧ r = ‖orthProj F hF x‖} := by
  let A : Set ℝ := {r : ℝ | ∃ x ∈ (ReducedSubspace E F : Set H),
    ∃ y ∈ (F ⊓ (E ⊓ F)ᗮ : Set H),
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = abs (inner ℝ x y)}
  let B : Set ℝ := {r : ℝ | ∃ x ∈ (ReducedSubspace E F : Set H),
    ‖x‖ ≤ 1 ∧ r = ‖orthProj F hF x‖}
  change sSup A = sSup B
  have : CompleteSpace F := hF.completeSpace_coe
  have hproj : ∀ x : H,
      orthProj F hF x = ((F.orthogonalProjectionOnto x : F) : H) := by
    intro x
    rfl
  have hproj_mem : ∀ x : H, orthProj F hF x ∈ F := by
    intro x
    rw [hproj x]
    exact (F.orthogonalProjectionOnto x).2
  have hres : ∀ x : H, x - orthProj F hF x ∈ Fᗮ := by
    intro x
    simp [orthProj]
  have hinner : ∀ x y : H, y ∈ F →
      inner ℝ x y = inner ℝ (orthProj F hF x) y := by
    intro x y hy
    have hq : inner ℝ y (x - orthProj F hF x) = 0 := hres x y hy
    have hq' : inner ℝ (x - orthProj F hF x) y = 0 := by
      rw [real_inner_comm]
      exact hq
    rw [inner_sub_left] at hq'
    exact sub_eq_zero.mp hq'
  have hproj_orth : ∀ x ∈ ReducedSubspace E F,
      orthProj F hF x ∈ (E ⊓ F)ᗮ := by
    intro x hx
    have hxO : x ∈ (E ⊓ F)ᗮ := (Submodule.mem_inf.mp hx).2
    change ∀ z ∈ E ⊓ F, inner ℝ z (orthProj F hF x) = 0
    intro z hz
    have hzF : z ∈ F := (Submodule.mem_inf.mp hz).2
    calc
      inner ℝ z (orthProj F hF x) = inner ℝ (orthProj F hF x) z := by
        rw [real_inner_comm]
      _ = inner ℝ x z := (hinner x z hzF).symm
      _ = 0 := by
        rw [real_inner_comm]
        exact hxO z hz
  have hproj_norm : ∀ x : H, ‖orthProj F hF x‖ ≤ ‖x‖ := by
    intro x
    let p : H := orthProj F hF x
    by_cases hp : p = 0
    · simp [p, hp]
    · have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
      have hmul : ‖p‖ * ‖p‖ ≤ ‖x‖ * ‖p‖ := by
        calc
          ‖p‖ * ‖p‖ = inner ℝ p p := by
            rw [real_inner_self_eq_norm_sq, sq]
          _ = inner ℝ x p := (hinner x p (hproj_mem x)).symm
          _ ≤ abs (inner ℝ x p) := le_abs_self _
          _ ≤ ‖x‖ * ‖p‖ := abs_real_inner_le_norm x p
      exact le_of_mul_le_mul_right hmul hn
  have hA : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro r ⟨x, -, y, -, hx, hy, rfl⟩
    calc
      abs (inner ℝ x y) ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ ≤ 1 * 1 := mul_le_mul hx hy (norm_nonneg y) zero_le_one
      _ = 1 := one_mul 1
  have hB : BddAbove B := by
    refine ⟨1, ?_⟩
    rintro r ⟨x, -, hx, rfl⟩
    exact (hproj_norm x).trans hx
  have hA0 : 0 ∈ A := by
    refine ⟨0, SetLike.mem_coe.mpr (zero_mem (ReducedSubspace E F)),
      0, SetLike.mem_coe.mpr (zero_mem (F ⊓ (E ⊓ F)ᗮ)), ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  have hB0 : 0 ∈ B :=
    ⟨0, SetLike.mem_coe.mpr (zero_mem (ReducedSubspace E F)), by simp, by simp⟩
  have hAB : ∀ r ∈ A, r ≤ sSup B := by
    rintro r ⟨x, hx, y, hy, hx1, hy1, rfl⟩
    have hyF : y ∈ F := (Submodule.mem_inf.mp (SetLike.mem_coe.mp hy)).1
    have hpB : ‖orthProj F hF x‖ ∈ B := ⟨x, hx, hx1, rfl⟩
    calc
      abs (inner ℝ x y) = abs (inner ℝ (orthProj F hF x) y) := by
        rw [hinner x y hyF]
      _ ≤ ‖orthProj F hF x‖ * ‖y‖ :=
        abs_real_inner_le_norm (orthProj F hF x) y
      _ ≤ ‖orthProj F hF x‖ * 1 :=
        mul_le_mul_of_nonneg_left hy1 (norm_nonneg (orthProj F hF x))
      _ = ‖orthProj F hF x‖ := mul_one _
      _ ≤ sSup B := le_csSup hB hpB
  have hBA : ∀ r ∈ B, r ≤ sSup A := by
    rintro r ⟨x, hx, hx1, rfl⟩
    have hx' : x ∈ ReducedSubspace E F := SetLike.mem_coe.mp hx
    let p : H := orthProj F hF x
    by_cases hp : p = 0
    · have hval : ‖p‖ = abs (inner ℝ x 0) := by
        rw [hp, inner_zero_right, abs_zero, norm_zero]
      refine le_csSup hA ⟨x, hx, 0,
        SetLike.mem_coe.mpr (zero_mem (F ⊓ (E ⊓ F)ᗮ)), hx1, by simp, hval⟩
    · let c : ℝ := ‖p‖⁻¹
      let y : H := c • p
      have hyF : y ∈ F := F.smul_mem c (hproj_mem x)
      have hyO : y ∈ (E ⊓ F)ᗮ :=
        ((E ⊓ F)ᗮ).smul_mem c (hproj_orth x hx')
      have hy : y ∈ F ⊓ (E ⊓ F)ᗮ := Submodule.mem_inf.mpr ⟨hyF, hyO⟩
      have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
      have hnz : ‖p‖ ≠ 0 := ne_of_gt hn
      have hnormy : ‖y‖ = 1 := by
        dsimp only [y, c]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hnz]
      have hinner_y : inner ℝ x y = ‖p‖ := by
        rw [hinner x y hyF]
        dsimp only [y, c]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
          inv_mul_cancel₀ hnz, one_mul]
      refine le_csSup hA ⟨x, hx, y, SetLike.mem_coe.mpr hy, hx1, hnormy.le, ?_⟩
      rw [hinner_y, abs_of_nonneg (norm_nonneg p)]
  exact le_antisymm
    (csSup_le ⟨0, hA0⟩ hAB)
    (csSup_le ⟨0, hB0⟩ hBA)

/-- The projected estimate from the proof of the Key Inequality: for
`D = M ∩ (M ∩ N)⊥`, `v = P_{N⊥}x`, and more generally for every
`v ∈ P_{N⊥}(D)`, one has `‖P_{M⊥}v‖ ≤ c(M,N)‖v‖`. -/
private lemma lem2_orthProj_mem (E : Submodule ℝ H) (hE : IsClosedSubspace E) (x : H) :
    orthProj E hE x ∈ E := by
  have : CompleteSpace E := hE.completeSpace_coe
  simp [orthProj]

private lemma lem2_sub_orthProj_mem_orthogonal (E : Submodule ℝ H)
    (hE : IsClosedSubspace E) (x : H) :
    x - orthProj E hE x ∈ Eᗮ := by
  have : CompleteSpace E := hE.completeSpace_coe
  simp [orthProj]

private lemma lem2_eq_zero_of_mem_and_orth {E : Submodule ℝ H} {x : H}
    (hx : x ∈ E) (hxo : x ∈ Eᗮ) : x = 0 := by
  have _ : CompleteSpace H := inferInstance
  have h0 : inner ℝ x x = 0 := by
    rw [Submodule.mem_orthogonal] at hxo
    exact hxo x hx
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h0

private lemma lem2_orthProj_eq_self (E : Submodule ℝ H) (hE : IsClosedSubspace E)
    {x : H} (hx : x ∈ E) : orthProj E hE x = x := by
  have hp : orthProj E hE x ∈ E := lem2_orthProj_mem E hE x
  have hq : x - orthProj E hE x ∈ Eᗮ := lem2_sub_orthProj_mem_orthogonal E hE x
  have hz : x - orthProj E hE x = 0 :=
    lem2_eq_zero_of_mem_and_orth (sub_mem hx hp) hq
  exact (sub_eq_zero.mp hz).symm

private lemma lem2_orthProj_eq_zero_of_orth (E : Submodule ℝ H)
    (hE : IsClosedSubspace E) {x : H} (hx : x ∈ Eᗮ) :
    orthProj E hE x = 0 := by
  have hp : orthProj E hE x ∈ E := lem2_orthProj_mem E hE x
  have hq : x - orthProj E hE x ∈ Eᗮ := lem2_sub_orthProj_mem_orthogonal E hE x
  have hpo : orthProj E hE x ∈ Eᗮ := by
    have h : x - (x - orthProj E hE x) ∈ Eᗮ := sub_mem hx hq
    simpa only [sub_sub_cancel] using h
  exact lem2_eq_zero_of_mem_and_orth hp hpo

private lemma lem2_orthProj_add_orthogonal (E : Submodule ℝ H) (hE : IsClosedSubspace E)
    (x : H) :
    orthProj E hE x + orthProj Eᗮ E.isClosed_orthogonal x = x := by
  let p := orthProj E hE x
  have hp : p ∈ E := lem2_orthProj_mem E hE x
  have hq : x - p ∈ Eᗮ := lem2_sub_orthProj_mem_orthogonal E hE x
  have hp_oo : p ∈ Eᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [real_inner_comm]
    rw [Submodule.mem_orthogonal] at hy
    exact hy p hp
  have hPp : orthProj Eᗮ E.isClosed_orthogonal p = 0 :=
    lem2_orthProj_eq_zero_of_orth Eᗮ E.isClosed_orthogonal hp_oo
  have hPq : orthProj Eᗮ E.isClosed_orthogonal (x - p) = x - p :=
    lem2_orthProj_eq_self Eᗮ E.isClosed_orthogonal hq
  have hPx : orthProj Eᗮ E.isClosed_orthogonal x = x - p := by
    have hx : x = p + (x - p) := by abel
    calc
      orthProj Eᗮ E.isClosed_orthogonal x
          = orthProj Eᗮ E.isClosed_orthogonal (p + (x - p)) := by rw [← hx]
      _ = orthProj Eᗮ E.isClosed_orthogonal p +
            orthProj Eᗮ E.isClosed_orthogonal (x - p) := map_add _ _ _
      _ = 0 + (x - p) := by rw [hPp, hPq]
      _ = x - p := zero_add _
  rw [hPx]
  abel

private lemma lem2_inner_orthProj_eq_of_mem (E : Submodule ℝ H) (hE : IsClosedSubspace E)
    {x y : H} (hy : y ∈ E) :
    inner ℝ (orthProj E hE x) y = inner ℝ x y := by
  have hsum := lem2_orthProj_add_orthogonal E hE x
  have hqmem : orthProj Eᗮ E.isClosed_orthogonal x ∈ Eᗮ :=
    lem2_orthProj_mem Eᗮ E.isClosed_orthogonal x
  rw [Submodule.mem_orthogonal] at hqmem
  have hq : inner ℝ (orthProj Eᗮ E.isClosed_orthogonal x) y = 0 := by
    rw [real_inner_comm]
    exact hqmem y hy
  calc
    inner ℝ (orthProj E hE x) y =
        inner ℝ (orthProj E hE x) y +
          inner ℝ (orthProj Eᗮ E.isClosed_orthogonal x) y := by
      rw [hq, add_zero]
    _ = inner ℝ (orthProj E hE x + orthProj Eᗮ E.isClosed_orthogonal x) y := by
      rw [inner_add_left]
    _ = inner ℝ x y := by rw [hsum]

private lemma lem2_norm_sq_orthProj_add (E : Submodule ℝ H) (hE : IsClosedSubspace E)
    (x : H) :
    ‖x‖ ^ 2 =
      ‖orthProj E hE x‖ ^ 2 +
        ‖orthProj Eᗮ E.isClosed_orthogonal x‖ ^ 2 := by
  let p := orthProj E hE x
  let q := orthProj Eᗮ E.isClosed_orthogonal x
  have hp : p ∈ E := lem2_orthProj_mem E hE x
  have hq : q ∈ Eᗮ := lem2_orthProj_mem Eᗮ E.isClosed_orthogonal x
  have hpq : inner ℝ p q = 0 := by
    rw [Submodule.mem_orthogonal] at hq
    exact hq p hp
  have hqp : inner ℝ q p = 0 := by
    rw [real_inner_comm]
    exact hpq
  have hsum : p + q = x := lem2_orthProj_add_orthogonal E hE x
  calc
    ‖x‖ ^ 2 = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
    _ = inner ℝ (p + q) (p + q) := by rw [hsum]
    _ = inner ℝ p p + inner ℝ p q + (inner ℝ q p + inner ℝ q q) := by
      rw [inner_add_left, inner_add_right, inner_add_right]
    _ = inner ℝ p p + inner ℝ q q := by
      rw [hpq, hqp]
      ring
    _ = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      simp only [real_inner_self_eq_norm_sq]

private lemma lem2_norm_orthProj_le (E : Submodule ℝ H) (hE : IsClosedSubspace E)
    (x : H) : ‖orthProj E hE x‖ ≤ ‖x‖ := by
  have hsq : ‖orthProj E hE x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [lem2_norm_sq_orthProj_add E hE x,
      sq_nonneg ‖orthProj Eᗮ E.isClosed_orthogonal x‖]
  have habs : |‖orthProj E hE x‖| ≤ |‖x‖| := sq_le_sq.mp hsq
  rw [abs_of_nonneg (norm_nonneg (orthProj E hE x)),
    abs_of_nonneg (norm_nonneg x)] at habs
  exact habs

private lemma lem2_norm_orthProj_le_friedrichsCos (E F : Submodule ℝ H)
    (hE : IsClosedSubspace E) (hF : IsClosedSubspace F)
    {x : H} (hx : x ∈ ReducedSubspace E F) :
    ‖orthProj F hF x‖ ≤ friedrichsCos E F hE hF * ‖x‖ := by
  by_cases hx0 : x = 0
  · rw [hx0]
    simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : H := ‖x‖⁻¹ • x
    have hu : u ∈ ReducedSubspace E F :=
      Submodule.smul_mem (ReducedSubspace E F) ‖x‖⁻¹ hx
    have hunorm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x),
        inv_mul_cancel₀ (ne_of_gt hxpos)]
    have hbdd : BddAbove {r : ℝ | ∃ u ∈ (ReducedSubspace E F : Set H),
        ‖u‖ ≤ 1 ∧ r = ‖orthProj F hF u‖} := by
      refine ⟨1, ?_⟩
      rintro r ⟨u, -, hu1, rfl⟩
      exact (lem2_norm_orthProj_le F hF u).trans hu1
    have hc : ‖orthProj F hF u‖ ≤ friedrichsCos E F hE hF := by
      rw [friedrichsCos_eq_sup_projection_norm E F hE hF]
      exact le_csSup hbdd ⟨u, SetLike.mem_coe.mpr hu, hunorm.le, rfl⟩
    have hPu : orthProj F hF u = ‖x‖⁻¹ • orthProj F hF x := by
      simp only [u, map_smul]
    have hnormPu :
        ‖orthProj F hF u‖ = ‖x‖⁻¹ * ‖orthProj F hF x‖ := by
      rw [hPu, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg x)]
    have hdiv : ‖orthProj F hF x‖ / ‖x‖ ≤ friedrichsCos E F hE hF := by
      calc
        ‖orthProj F hF x‖ / ‖x‖ =
            ‖x‖⁻¹ * ‖orthProj F hF x‖ := by
          rw [div_eq_mul_inv, mul_comm]
        _ = ‖orthProj F hF u‖ := hnormPu.symm
        _ ≤ friedrichsCos E F hE hF := hc
    exact (div_le_iff₀ hxpos).mp hdiv

private lemma lem2_projected_orthogonal_norm_bound (E F : Submodule ℝ H)
    (hE : IsClosedSubspace E) (hF : IsClosedSubspace F)
    {x : H} (hx : x ∈ ReducedSubspace E F) :
    ‖orthProj Eᗮ E.isClosed_orthogonal
        (orthProj Fᗮ F.isClosed_orthogonal x)‖ ≤
      friedrichsCos E F hE hF *
        ‖orthProj Fᗮ F.isClosed_orthogonal x‖ := by
  by_cases hx0 : x = 0
  · rw [hx0]
    simp
  · have hxE : x ∈ E := (Submodule.mem_inf.mp hx).1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hx_sq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
    let p := orthProj F hF x
    let q := orthProj Fᗮ F.isClosed_orthogonal x
    let a := orthProj E hE p
    let b := orthProj Eᗮ E.isClosed_orthogonal p
    have hp : p ∈ F := lem2_orthProj_mem F hF x
    have hpythx : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 :=
      lem2_norm_sq_orthProj_add F hF x
    have hpythp : ‖p‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
      lem2_norm_sq_orthProj_add E hE p
    have hinnerp : inner ℝ p x = ‖p‖ ^ 2 := by
      calc
        inner ℝ p x = inner ℝ x p := real_inner_comm x p
        _ = inner ℝ p p :=
          (lem2_inner_orthProj_eq_of_mem F hF hp (x := x)).symm
        _ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
    have hinnera : inner ℝ a x = inner ℝ p x :=
      lem2_inner_orthProj_eq_of_mem E hE hxE (x := p)
    have hpx : inner ℝ a x = ‖p‖ ^ 2 := hinnera.trans hinnerp
    have hcs : ‖p‖ ^ 2 ≤ ‖a‖ * ‖x‖ := by
      calc
        ‖p‖ ^ 2 = inner ℝ a x := hpx.symm
        _ ≤ |inner ℝ a x| := le_abs_self _
        _ ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x
    have hcs_sq : ‖p‖ ^ 4 ≤ ‖a‖ ^ 2 * ‖x‖ ^ 2 := by
      have hmul :
          ‖p‖ ^ 2 * ‖p‖ ^ 2 ≤
            (‖a‖ * ‖x‖) * (‖a‖ * ‖x‖) :=
        mul_le_mul hcs hcs (sq_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg x))
      calc
        ‖p‖ ^ 4 = ‖p‖ ^ 2 * ‖p‖ ^ 2 := by ring
        _ ≤ (‖a‖ * ‖x‖) * (‖a‖ * ‖x‖) := hmul
        _ = ‖a‖ ^ 2 * ‖x‖ ^ 2 := by ring
    have hc0 : 0 ≤ friedrichsCos E F hE hF :=
      (friedrichsCos_basic E F hE hF).1
    have hpbound : ‖p‖ ≤ friedrichsCos E F hE hF * ‖x‖ :=
      lem2_norm_orthProj_le_friedrichsCos E F hE hF hx
    have hpbound_sq :
        ‖p‖ ^ 2 ≤ friedrichsCos E F hE hF ^ 2 * ‖x‖ ^ 2 := by
      have hmul :
          ‖p‖ * ‖p‖ ≤
            (friedrichsCos E F hE hF * ‖x‖) *
              (friedrichsCos E F hE hF * ‖x‖) :=
        mul_le_mul hpbound hpbound (norm_nonneg p)
          (mul_nonneg hc0 (norm_nonneg x))
      calc
        ‖p‖ ^ 2 = ‖p‖ * ‖p‖ := by ring
        _ ≤ (friedrichsCos E F hE hF * ‖x‖) *
              (friedrichsCos E F hE hF * ‖x‖) := hmul
        _ = friedrichsCos E F hE hF ^ 2 * ‖x‖ ^ 2 := by ring
    have hb_eq : ‖b‖ ^ 2 = ‖p‖ ^ 2 - ‖a‖ ^ 2 := by
      linarith [hpythp]
    have hq_eq : ‖q‖ ^ 2 = ‖x‖ ^ 2 - ‖p‖ ^ 2 := by
      linarith [hpythx]
    have hB : ‖b‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
      calc
        ‖b‖ ^ 2 * ‖x‖ ^ 2 =
            (‖p‖ ^ 2 - ‖a‖ ^ 2) * ‖x‖ ^ 2 := by rw [hb_eq]
        _ = ‖p‖ ^ 2 * ‖x‖ ^ 2 - ‖a‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ ‖p‖ ^ 2 * ‖x‖ ^ 2 - ‖p‖ ^ 4 := by linarith [hcs_sq]
        _ = ‖p‖ ^ 2 * (‖x‖ ^ 2 - ‖p‖ ^ 2) := by ring
        _ = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by rw [hq_eq]
    have hmain :
        ‖b‖ ^ 2 * ‖x‖ ^ 2 ≤
          friedrichsCos E F hE hF ^ 2 * ‖q‖ ^ 2 * ‖x‖ ^ 2 := by
      calc
        ‖b‖ ^ 2 * ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := hB
        _ ≤ (friedrichsCos E F hE hF ^ 2 * ‖x‖ ^ 2) * ‖q‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpbound_sq (sq_nonneg ‖q‖)
        _ = friedrichsCos E F hE hF ^ 2 * ‖q‖ ^ 2 * ‖x‖ ^ 2 := by ring
    have hBbound :
        ‖b‖ ^ 2 ≤ friedrichsCos E F hE hF ^ 2 * ‖q‖ ^ 2 :=
      le_of_mul_le_mul_right hmain hx_sq_pos
    have hsq :
        ‖b‖ ^ 2 ≤ (friedrichsCos E F hE hF * ‖q‖) ^ 2 := by
      calc
        ‖b‖ ^ 2 ≤ friedrichsCos E F hE hF ^ 2 * ‖q‖ ^ 2 := hBbound
        _ = (friedrichsCos E F hE hF * ‖q‖) ^ 2 := by ring
    have habs :
        |‖b‖| ≤ |friedrichsCos E F hE hF * ‖q‖| := sq_le_sq.mp hsq
    rw [abs_of_nonneg (norm_nonneg b),
      abs_of_nonneg (mul_nonneg hc0 (norm_nonneg q))] at habs
    have hx_oo : x ∈ Eᗮᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [real_inner_comm]
      rw [Submodule.mem_orthogonal] at hy
      exact hy x hxE
    have hPx : orthProj Eᗮ E.isClosed_orthogonal x = 0 :=
      lem2_orthProj_eq_zero_of_orth Eᗮ E.isClosed_orthogonal hx_oo
    have hpq_sum : p + q = x := lem2_orthProj_add_orthogonal F hF x
    have hPq_neg : orthProj Eᗮ E.isClosed_orthogonal q = -b := by
      have h0 : b + orthProj Eᗮ E.isClosed_orthogonal q = 0 := by
        calc
          b + orthProj Eᗮ E.isClosed_orthogonal q
              = orthProj Eᗮ E.isClosed_orthogonal (p + q) := (map_add _ p q).symm
          _ = orthProj Eᗮ E.isClosed_orthogonal x := by rw [hpq_sum]
          _ = 0 := hPx
      exact eq_neg_of_add_eq_zero_right h0
    change ‖orthProj Eᗮ E.isClosed_orthogonal q‖ ≤ friedrichsCos E F hE hF * ‖q‖
    rw [hPq_neg, norm_neg]
    exact habs

theorem projected_orthogonal_norm_estimate (M N : Submodule ℝ H)
    (hM : IsClosedSubspace M) (hN : IsClosedSubspace N) :
    (∀ x : ReducedSubspace M N,
      ‖orthProj Mᗮ M.isClosed_orthogonal
          (orthProj Nᗮ N.isClosed_orthogonal (x : H))‖ ≤
        friedrichsCos M N hM hN *
          ‖orthProj Nᗮ N.isClosed_orthogonal (x : H)‖) ∧
    (∀ v ∈ orthProj Nᗮ N.isClosed_orthogonal '' (ReducedSubspace M N : Set H),
      ‖orthProj Mᗮ M.isClosed_orthogonal v‖ ≤
        friedrichsCos M N hM hN * ‖v‖) := by
  constructor
  · intro x
    exact lem2_projected_orthogonal_norm_bound M N hM hN x.2
  · rintro v ⟨x, hx, rfl⟩
    exact lem2_projected_orthogonal_norm_bound M N hM hN (SetLike.mem_coe.mp hx)

/-- The density identity from the proof of the Key Inequality:
`closure(P_{N⊥}(M ∩ (M ∩ N)⊥)) = N⊥ ∩ (M⊥ ∩ N⊥)⊥`. -/
private lemma inner_eq_zero_of_mem_orthogonal {E : Submodule ℝ H} {x y : H}
    (hx : x ∈ Eᗮ) (hy : y ∈ E) : inner ℝ y x = 0 := by
  have _ : CompleteSpace H := inferInstance
  rw [Submodule.mem_orthogonal] at hx
  exact hx y hy

private lemma inner_eq_zero_of_mem_orthogonal_symm {E : Submodule ℝ H} {x y : H}
    (hx : x ∈ Eᗮ) (hy : y ∈ E) : inner ℝ x y = 0 := by
  have _ : CompleteSpace H := inferInstance
  have h : inner ℝ y x = 0 := inner_eq_zero_of_mem_orthogonal hx hy
  rwa [real_inner_comm x y] at h

private lemma eq_zero_of_mem_and_mem_orthogonal {E : Submodule ℝ H} {x : H}
    (hx : x ∈ E) (hx_orth : x ∈ Eᗮ) : x = 0 := by
  have _ : CompleteSpace H := inferInstance
  have h0 : inner ℝ x x = 0 := inner_eq_zero_of_mem_orthogonal hx_orth hx
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h0

private lemma mem_orthogonal_orthogonal_of_mem {E : Submodule ℝ H} {x : H}
    (hx : x ∈ E) : x ∈ Eᗮᗮ := by
  have _ : CompleteSpace H := inferInstance
  rw [Submodule.mem_orthogonal]
  intro y hy
  exact inner_eq_zero_of_mem_orthogonal_symm hy hx

private lemma orthProj_mem (E : Submodule ℝ H) (hE : IsClosedSubspace E) (x : H) :
    orthProj E hE x ∈ E := by
  have : CompleteSpace E := hE.completeSpace_coe
  simp [orthProj]

private lemma sub_orthProj_mem_orthogonal (E : Submodule ℝ H)
    (hE : IsClosedSubspace E) (x : H) :
    x - orthProj E hE x ∈ Eᗮ := by
  have : CompleteSpace E := hE.completeSpace_coe
  simp [orthProj]

private lemma orthProj_eq_self (E : Submodule ℝ H) (hE : IsClosedSubspace E)
    {x : H} (hx : x ∈ E) : orthProj E hE x = x := by
  have hp : orthProj E hE x ∈ E := orthProj_mem E hE x
  have hq : x - orthProj E hE x ∈ Eᗮ := sub_orthProj_mem_orthogonal E hE x
  have hz : x - orthProj E hE x = 0 :=
    eq_zero_of_mem_and_mem_orthogonal (sub_mem hx hp) hq
  exact (sub_eq_zero.mp hz).symm

private lemma orthProj_eq_zero_of_mem_orthogonal (E : Submodule ℝ H)
    (hE : IsClosedSubspace E) {x : H} (hx : x ∈ Eᗮ) :
    orthProj E hE x = 0 := by
  have hp : orthProj E hE x ∈ E := orthProj_mem E hE x
  have hq : x - orthProj E hE x ∈ Eᗮ := sub_orthProj_mem_orthogonal E hE x
  have hp_orth : orthProj E hE x ∈ Eᗮ := by
    have h : x - (x - orthProj E hE x) ∈ Eᗮ := sub_mem hx hq
    rwa [sub_sub_cancel] at h
  exact eq_zero_of_mem_and_mem_orthogonal hp hp_orth

private lemma orthogonal_sup_eq (M N : Submodule ℝ H) :
    (M ⊔ N)ᗮ = Mᗮ ⊓ Nᗮ := by
  have _ : CompleteSpace H := inferInstance
  ext x
  rw [Submodule.mem_orthogonal, Submodule.mem_inf]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · rw [Submodule.mem_orthogonal]
      intro y hy
      exact hx y (Submodule.mem_sup_left hy)
    · rw [Submodule.mem_orthogonal]
      intro y hy
      exact hx y (Submodule.mem_sup_right hy)
  · rintro ⟨hxM, hxN⟩ y hy
    obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp hy
    rw [inner_add_left, hxM m hm, hxN n hn, add_zero]

private lemma orthogonal_inter_orthogonal_eq_closure_sup (M N : Submodule ℝ H) :
    (((Mᗮ ⊓ Nᗮ)ᗮ : Submodule ℝ H) : Set H) =
      closure ((M ⊔ N : Submodule ℝ H) : Set H) := by
  rw [← orthogonal_sup_eq M N, Submodule.orthogonal_orthogonal_eq_closure]
  rfl

/-- The density identity from the proof of the Key Inequality:
`closure(P_{N⊥}(M ∩ (M ∩ N)⊥)) = N⊥ ∩ (M⊥ ∩ N⊥)⊥`. -/
theorem closure_projected_reduced_subspace (M N : Submodule ℝ H)
    (_hM : IsClosedSubspace M) (_hN : IsClosedSubspace N) :
    closure (orthProj Nᗮ N.isClosed_orthogonal '' (ReducedSubspace M N : Set H)) =
      ((Nᗮ ⊓ (Mᗮ ⊓ Nᗮ)ᗮ : Submodule ℝ H) : Set H) := by
  have hdouble := orthogonal_inter_orthogonal_eq_closure_sup M N
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ M ⊓ (M ⊓ N)ᗮ := SetLike.mem_coe.mp hx
      have hxM : x ∈ M := (Submodule.mem_inf.mp hx').1
      refine SetLike.mem_coe.mpr (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
      · exact orthProj_mem Nᗮ N.isClosed_orthogonal x
      · rw [Submodule.mem_orthogonal]
        intro y hy
        obtain ⟨hyM, hyN⟩ := Submodule.mem_inf.mp hy
        have hres : x - orthProj Nᗮ N.isClosed_orthogonal x ∈ (Nᗮ)ᗮ :=
          sub_orthProj_mem_orthogonal Nᗮ N.isClosed_orthogonal x
        have hres0 :
            inner ℝ y (x - orthProj Nᗮ N.isClosed_orthogonal x) = 0 :=
          inner_eq_zero_of_mem_orthogonal hres hyN
        have hx0 : inner ℝ y x = 0 :=
          inner_eq_zero_of_mem_orthogonal_symm hyM hxM
        calc
          inner ℝ y (orthProj Nᗮ N.isClosed_orthogonal x) =
              inner ℝ y x -
                inner ℝ y (x - orthProj Nᗮ N.isClosed_orthogonal x) := by
            rw [inner_sub_right, sub_sub_cancel]
          _ = 0 := by rw [hx0, hres0, sub_zero]
    · rw [Submodule.coe_inf]
      exact N.isClosed_orthogonal.inter (Mᗮ ⊓ Nᗮ).isClosed_orthogonal
  · intro v hv
    obtain ⟨hvN, hvA⟩ := Submodule.mem_inf.mp (SetLike.mem_coe.mp hv)
    have hvclosure : v ∈ closure ((M ⊔ N : Submodule ℝ H) : Set H) := by
      rw [← hdouble]
      exact SetLike.mem_coe.mpr hvA
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp
      (orthProj Nᗮ N.isClosed_orthogonal).continuous.continuousAt ε hε
    obtain ⟨z, hz, hzδ⟩ := Metric.mem_closure_iff.mp hvclosure δ hδ
    have hzδ' : dist z v < δ := by
      rw [dist_comm]
      exact hzδ
    obtain ⟨m, hm, n, hn, rfl⟩ :=
      Submodule.mem_sup.mp (SetLike.mem_coe.mp hz)
    have hMN : IsClosedSubspace (M ⊓ N) := by
      change IsClosed ((M ⊓ N : Submodule ℝ H) : Set H)
      rw [Submodule.coe_inf]
      exact _hM.inter _hN
    let p := orthProj (M ⊓ N) hMN m
    have hp : p ∈ M ⊓ N := orthProj_mem (M ⊓ N) hMN m
    have hpM : p ∈ M := (Submodule.mem_inf.mp hp).1
    have hpN : p ∈ N := (Submodule.mem_inf.mp hp).2
    have hres : m - p ∈ (M ⊓ N)ᗮ :=
      sub_orthProj_mem_orthogonal (M ⊓ N) hMN m
    have hd : m - p ∈ ReducedSubspace M N := by
      change m - p ∈ M ⊓ (M ⊓ N)ᗮ
      exact Submodule.mem_inf.mpr ⟨sub_mem hm hpM, hres⟩
    have hn0 : orthProj Nᗮ N.isClosed_orthogonal n = 0 :=
      orthProj_eq_zero_of_mem_orthogonal Nᗮ N.isClosed_orthogonal
        (mem_orthogonal_orthogonal_of_mem hn)
    have hp0 : orthProj Nᗮ N.isClosed_orthogonal p = 0 :=
      orthProj_eq_zero_of_mem_orthogonal Nᗮ N.isClosed_orthogonal
        (mem_orthogonal_orthogonal_of_mem hpN)
    have hPv : orthProj Nᗮ N.isClosed_orthogonal v = v :=
      orthProj_eq_self Nᗮ N.isClosed_orthogonal hvN
    have hPz :
        orthProj Nᗮ N.isClosed_orthogonal (m + n) =
          orthProj Nᗮ N.isClosed_orthogonal (m - p) := by
      rw [map_add, hn0, add_zero, map_sub, hp0, sub_zero]
    refine ⟨orthProj Nᗮ N.isClosed_orthogonal (m - p),
      ⟨m - p, SetLike.mem_coe.mpr hd, rfl⟩, ?_⟩
    have hclose := hcont hzδ'
    rw [hPz, hPv] at hclose
    rw [dist_comm]
    exact hclose

/-- Key Inequality: for closed subspaces `M` and `N`,
`c(M⊥, N⊥) ≤ c(M, N)`. -/
theorem friedrichsCos_orthogonal_le (M N : Submodule ℝ H)
    (hM : IsClosedSubspace M) (hN : IsClosedSubspace N) :
    friedrichsCos Mᗮ Nᗮ M.isClosed_orthogonal N.isClosed_orthogonal ≤
      friedrichsCos M N hM hN := by
  let c := friedrichsCos M N hM hN
  let P : H →L[ℝ] H := orthProj Mᗮ M.isClosed_orthogonal
  have hc : 0 ≤ c := (friedrichsCos_basic M N hM hN).1
  have hclosed : IsClosed {v : H | ‖P v‖ ≤ c * ‖v‖} :=
    isClosed_le (continuous_norm.comp P.continuous)
      (continuous_const.mul continuous_norm)
  have hclosure :
      closure (orthProj Nᗮ N.isClosed_orthogonal '' (ReducedSubspace M N : Set H)) ⊆
        {v : H | ‖P v‖ ≤ c * ‖v‖} := by
    refine closure_minimal ?_ hclosed
    rintro v hv
    exact (projected_orthogonal_norm_estimate M N hM hN).2 v hv
  have hred : ReducedSubspace Nᗮ Mᗮ = Nᗮ ⊓ (Mᗮ ⊓ Nᗮ)ᗮ := by
    unfold ReducedSubspace
    rw [inf_comm Nᗮ Mᗮ]
  rw [(friedrichsCos_basic Mᗮ Nᗮ M.isClosed_orthogonal
      N.isClosed_orthogonal).2.2]
  rw [friedrichsCos_eq_sup_projection_norm Nᗮ Mᗮ
      N.isClosed_orthogonal M.isClosed_orthogonal]
  have hub : ∀ r ∈ {r : ℝ | ∃ v ∈ (ReducedSubspace Nᗮ Mᗮ : Set H),
      ‖v‖ ≤ 1 ∧ r = ‖P v‖}, r ≤ c := by
    rintro r ⟨v, hv, hv1, rfl⟩
    have hvclosure :
        v ∈ closure
          (orthProj Nᗮ N.isClosed_orthogonal '' (ReducedSubspace M N : Set H)) := by
      rw [closure_projected_reduced_subspace M N hM hN]
      have hv' : v ∈ Nᗮ ⊓ (Mᗮ ⊓ Nᗮ)ᗮ := by
        rw [← hred]
        exact SetLike.mem_coe.mp hv
      exact SetLike.mem_coe.mpr hv'
    calc
      ‖P v‖ ≤ c * ‖v‖ := hclosure hvclosure
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hv1 hc
      _ = c := mul_one c
  refine csSup_le ⟨0, ?_⟩ hub
  refine ⟨0, ?_, ?_, ?_⟩
  · exact SetLike.mem_coe.mpr (zero_mem (ReducedSubspace Nᗮ Mᗮ))
  · simp
  · simp

/-- Theorem t:duality: the cosine of the Friedrichs angle is unchanged when both
closed subspaces are replaced by their orthogonal complements. -/
theorem friedrichs_angle_duality (M N : Submodule ℝ H)
    (hM : IsClosedSubspace M) (hN : IsClosedSubspace N) :
    friedrichsCos Mᗮ Nᗮ M.isClosed_orthogonal N.isClosed_orthogonal =
      friedrichsCos M N hM hN := by
  apply le_antisymm
  · exact friedrichsCos_orthogonal_le M N hM hN
  · have hMdouble : Mᗮᗮ = M := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      ext x
      change x ∈ closure (M : Set H) ↔ x ∈ M
      rw [hM.closure_eq]
      rfl
    have hNdouble : Nᗮᗮ = N := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      ext x
      change x ∈ closure (N : Set H) ↔ x ∈ N
      rw [hN.closure_eq]
      rfl
    have hrev := friedrichsCos_orthogonal_le Mᗮ Nᗮ
      M.isClosed_orthogonal N.isClosed_orthogonal
    simpa only [hMdouble, hNdouble] using hrev

/-- Proposition p:closed: `P_{F⊥}(E) = (E + F) ∩ F⊥`, `E + F` is the inverse image of
`P_{F⊥}(E)` under `P_{F⊥}`, and consequently `E + F` is closed if and only if
`P_{F⊥}(E)` is closed. -/
theorem sum_closed_iff_projected_subspace_closed (E F : Submodule ℝ H)
    (_hE : IsClosedSubspace E) (_hF : IsClosedSubspace F) :
    orthProj Fᗮ F.isClosed_orthogonal '' (E : Set H) =
      (((E ⊔ F) ⊓ Fᗮ : Submodule ℝ H) : Set H) ∧
    ((E ⊔ F : Submodule ℝ H) : Set H) =
      (orthProj Fᗮ F.isClosed_orthogonal) ⁻¹'
        (orthProj Fᗮ F.isClosed_orthogonal '' (E : Set H)) ∧
    (IsClosed ((E ⊔ F : Submodule ℝ H) : Set H) ↔
      IsClosed (orthProj Fᗮ F.isClosed_orthogonal '' (E : Set H))) := by
  let P := orthProj Fᗮ F.isClosed_orthogonal
  have hFdouble : Fᗮᗮ = F := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    ext x
    change x ∈ closure (F : Set H) ↔ x ∈ F
    rw [_hF.closure_eq]
    rfl
  have hPmem : ∀ x, P x ∈ Fᗮ := fun x =>
    orthProj_mem Fᗮ F.isClosed_orthogonal x
  have hres : ∀ x, x - P x ∈ F := fun x => by
    have hx : x - P x ∈ (Fᗮ)ᗮ :=
      sub_orthProj_mem_orthogonal Fᗮ F.isClosed_orthogonal x
    rwa [hFdouble] at hx
  have hPzero : ∀ x ∈ F, P x = 0 := fun x hx =>
    orthProj_eq_zero_of_mem_orthogonal Fᗮ F.isClosed_orthogonal (by
      rw [hFdouble]
      exact hx)
  have himg :
      P '' (E : Set H) = (((E ⊔ F) ⊓ Fᗮ : Submodule ℝ H) : Set H) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxE : x ∈ E := SetLike.mem_coe.mp hx
      refine SetLike.mem_coe.mpr (Submodule.mem_inf.mpr ⟨?_, hPmem x⟩)
      refine Submodule.mem_sup.mpr
        ⟨x, hxE, P x - x, ?_, by
          calc
            x + (P x - x) = (P x - x) + x := add_comm _ _
            _ = P x := sub_add_cancel (P x) x⟩
      have hneg : P x - x = -(x - P x) := by rw [neg_sub]
      rw [hneg]
      exact neg_mem (hres x)
    · intro hy
      obtain ⟨hysup, hyFperp⟩ :=
        Submodule.mem_inf.mp (SetLike.mem_coe.mp hy)
      obtain ⟨e, he, f, hf, rfl⟩ := Submodule.mem_sup.mp hysup
      refine ⟨e, SetLike.mem_coe.mpr he, ?_⟩
      have hfix : P (e + f) = e + f :=
        orthProj_eq_self Fᗮ F.isClosed_orthogonal hyFperp
      rw [← hfix, map_add, hPzero f hf, add_zero]
  have hpre :
      ((E ⊔ F : Submodule ℝ H) : Set H) = P ⁻¹' (P '' (E : Set H)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨e, he, f, hf, rfl⟩ :=
        Submodule.mem_sup.mp (SetLike.mem_coe.mp hz)
      refine ⟨e, SetLike.mem_coe.mpr he, ?_⟩
      rw [map_add, hPzero f hf, add_zero]
    · rintro ⟨e, he, hPe⟩
      have hPe_mem : P e ∈ E ⊔ F := by
        have hmem :
            P e ∈ (((E ⊔ F) ⊓ Fᗮ : Submodule ℝ H) : Set H) := by
          rw [← himg]
          exact ⟨e, he, rfl⟩
        exact (Submodule.mem_inf.mp (SetLike.mem_coe.mp hmem)).1
      have hzres : z - P e ∈ F := by
        rw [hPe]
        exact hres z
      have hz_eq : z = P e + (z - P e) := by
        calc
          z = (z - P e) + P e := (sub_add_cancel z (P e)).symm
          _ = P e + (z - P e) := add_comm _ _
      rw [hz_eq]
      exact add_mem hPe_mem (Submodule.mem_sup_right hzres)
  refine ⟨himg, hpre, ?_⟩
  constructor
  · intro hclosed
    rw [himg, Submodule.coe_inf]
    exact hclosed.inter F.isClosed_orthogonal
  · intro hclosed
    rw [hpre]
    exact hclosed.preimage P.continuous

/-- A continuous linear map `T` is bounded below when there is `α > 0` such that
`α‖x‖ ≤ ‖T x‖` for every `x` in its domain. -/
def BoundedBelow {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ x : E, α * ‖x‖ ≤ ‖T x‖

/-- The closed subspaces `⊥` and `⊤` of `ℝ` witness the closed-subspace hypotheses,
and the identity map witnesses the bounded-below predicate on a nontrivial space. -/
theorem nonvacuity_witness :
    (∃ E F : Submodule ℝ ℝ,
      IsClosedSubspace E ∧ IsClosedSubspace F ∧ E ≠ F) ∧
    BoundedBelow (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨⟨⊥, ⊤, ?_, ?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
  · change IsClosed ((⊥ : Submodule ℝ ℝ) : Set ℝ)
    simp
  · change IsClosed ((⊤ : Submodule ℝ ℝ) : Set ℝ)
    simp
  · intro h
    have h1 : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := by
      rw [h]
      exact Submodule.mem_top
    simp at h1
  · intro x
    simp

/-- The continuous linear map `T : D → H`, `x ↦ P_{F⊥}x`, where
`D = E ∩ (E ∩ F)⊥`. -/
noncomputable def ReducedProjection (E F : Submodule ℝ H)
    (_hE : IsClosedSubspace E) (_hF : IsClosedSubspace F) :
    ReducedSubspace E F →L[ℝ] H :=
  (orthProj Fᗮ F.isClosed_orthogonal).comp (ReducedSubspace E F).subtypeL

/-- For `D = E ∩ (E ∩ F)⊥` and `T = ReducedProjection E F`, the map `T` is injective,
its range is `P_{F⊥}(E)`, and `‖T x‖² = ‖x‖² - ‖P_F x‖²` for every `x ∈ D`. -/
theorem reducedProjection_properties (E F : Submodule ℝ H)
    (hE : IsClosedSubspace E) (hF : IsClosedSubspace F) :
    Function.Injective (ReducedProjection E F hE hF) ∧
    Set.range (ReducedProjection E F hE hF) =
      orthProj Fᗮ F.isClosed_orthogonal '' (E : Set H) ∧
    (∀ x : ReducedSubspace E F,
      ‖ReducedProjection E F hE hF x‖ ^ 2 =
        ‖(x : H)‖ ^ 2 - ‖orthProj F hF (x : H)‖ ^ 2) := by
  let P := orthProj Fᗮ F.isClosed_orthogonal
  have hFdouble : Fᗮᗮ = F := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    ext x
    change x ∈ closure (F : Set H) ↔ x ∈ F
    rw [hF.closure_eq]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    change P (x : H) = P (y : H) at hxy
    have hz : P ((x : H) - (y : H)) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hd : (x : H) - (y : H) ∈ E ⊓ (E ⊓ F)ᗮ :=
      sub_mem x.2 y.2
    obtain ⟨hdE, hdOrth⟩ := Submodule.mem_inf.mp hd
    have hres : ((x : H) - (y : H)) - P ((x : H) - (y : H)) ∈ (Fᗮ)ᗮ :=
      sub_orthProj_mem_orthogonal Fᗮ F.isClosed_orthogonal ((x : H) - (y : H))
    rw [hz, sub_zero] at hres
    have hzF : (x : H) - (y : H) ∈ F := by
      rwa [hFdouble] at hres
    have hzEF : (x : H) - (y : H) ∈ E ⊓ F :=
      Submodule.mem_inf.mpr ⟨hdE, hzF⟩
    have hzero : (x : H) - (y : H) = 0 :=
      eq_zero_of_mem_and_mem_orthogonal hzEF hdOrth
    exact Subtype.ext (sub_eq_zero.mp hzero)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x : H), SetLike.mem_coe.mpr x.2.1, ?_⟩
      simp [ReducedProjection]
    · rintro ⟨e, he, rfl⟩
      have heE : e ∈ E := SetLike.mem_coe.mp he
      have hG : IsClosedSubspace (E ⊓ F) := by
        change IsClosed ((E ⊓ F : Submodule ℝ H) : Set H)
        rw [Submodule.coe_inf]
        exact hE.inter hF
      let p := orthProj (E ⊓ F) hG e
      have hp : p ∈ E ⊓ F := orthProj_mem (E ⊓ F) hG e
      obtain ⟨hpE, hpF⟩ := Submodule.mem_inf.mp hp
      have hres : e - p ∈ (E ⊓ F)ᗮ :=
        sub_orthProj_mem_orthogonal (E ⊓ F) hG e
      have hd : e - p ∈ ReducedSubspace E F := by
        change e - p ∈ E ⊓ (E ⊓ F)ᗮ
        exact Submodule.mem_inf.mpr ⟨sub_mem heE hpE, hres⟩
      have hp0 : P p = 0 :=
        orthProj_eq_zero_of_mem_orthogonal Fᗮ F.isClosed_orthogonal
          (mem_orthogonal_orthogonal_of_mem hpF)
      refine ⟨⟨e - p, hd⟩, ?_⟩
      change P (e - p) = P e
      rw [map_sub, hp0, sub_zero]
  · intro x
    let p := orthProj F hF (x : H)
    let q := P (x : H)
    have hpF : p ∈ F := orthProj_mem F hF (x : H)
    have hqFperp : q ∈ Fᗮ := orthProj_mem Fᗮ F.isClosed_orthogonal (x : H)
    have hres : (x : H) - p ∈ Fᗮ :=
      sub_orthProj_mem_orthogonal F hF (x : H)
    have hp0 : P p = 0 :=
      orthProj_eq_zero_of_mem_orthogonal Fᗮ F.isClosed_orthogonal
        (mem_orthogonal_orthogonal_of_mem hpF)
    have hx : (x : H) = p + ((x : H) - p) := by
      calc
        (x : H) = ((x : H) - p) + p := (sub_add_cancel (x : H) p).symm
        _ = p + ((x : H) - p) := add_comm _ _
    have hq_eq : q = (x : H) - p := by
      calc
        q = P (p + ((x : H) - p)) := congrArg P hx
        _ = P p + P ((x : H) - p) := map_add P p ((x : H) - p)
        _ = 0 + ((x : H) - p) := by
          rw [hp0, orthProj_eq_self Fᗮ F.isClosed_orthogonal hres]
        _ = (x : H) - p := zero_add ((x : H) - p)
    have hxp : (x : H) = p + q := by
      rw [hq_eq]
      exact hx
    have hpq : inner ℝ p q = 0 :=
      inner_eq_zero_of_mem_orthogonal hqFperp hpF
    have hqp : inner ℝ q p = 0 :=
      inner_eq_zero_of_mem_orthogonal_symm hqFperp hpF
    have hnorm : ‖(x : H)‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
      calc
        ‖(x : H)‖ ^ 2 = inner ℝ (x : H) (x : H) :=
          (real_inner_self_eq_norm_sq (x : H)).symm
        _ = inner ℝ (p + q) (p + q) := by rw [hxp]
        _ = inner ℝ p p + inner ℝ q q := by
          simp only [inner_add_left, inner_add_right, hpq, hqp, add_zero, zero_add]
        _ = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change ‖q‖ ^ 2 = ‖(x : H)‖ ^ 2 - ‖p‖ ^ 2
    rw [hnorm]
    ring

/-- The closed-range criterion: for an injective continuous linear map between real
Banach spaces, the range is closed if and only if the map is bounded below. -/
private lemma isClosed_range_of_boundedBelow
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hB : BoundedBelow T) :
    IsClosed (Set.range T) := by
  obtain ⟨α, hα, hbound⟩ := hB
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu huy
  have hx_exists : ∀ n, ∃ x, T x = u n := fun n =>
    Set.mem_range.mp (hu n)
  choose x hx using hx_exists
  have hxCauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp huy.cauchySeq (α * ε) (mul_pos hα hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : ‖T (x m - x n)‖ < α * ε := by
      rw [map_sub, hx m, hx n]
      simpa only [dist_eq_norm] using hN m hm n hn
    have hle : α * ‖x m - x n‖ ≤ ‖T (x m - x n)‖ :=
      hbound (x m - x n)
    rw [dist_eq_norm]
    exact (mul_lt_mul_iff_right₀ hα).mp (lt_of_le_of_lt hle hdist)
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hxCauchy
  have hTx : Filter.Tendsto (fun n => T (x n)) Filter.atTop (nhds (T x₀)) :=
    (T.continuous.tendsto x₀).comp hx₀
  have hu' : Filter.Tendsto u Filter.atTop (nhds (T x₀)) := by
    simpa only [hx] using hTx
  exact ⟨x₀, tendsto_nhds_unique hu' huy⟩

private lemma boundedBelow_of_isClosed_range
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : Function.Injective T)
    (hclosed : IsClosed (Set.range T)) :
    BoundedBelow T := by
  let R : Submodule ℝ F := LinearMap.range T.toLinearMap
  have hR : (R : Set F) = Set.range T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hy)
      exact Set.mem_range.mpr ⟨x, hx⟩
    · intro hy
      obtain ⟨x, hx⟩ := Set.mem_range.mp hy
      exact SetLike.mem_coe.mpr (LinearMap.mem_range.mpr ⟨x, hx⟩)
  have hRclosed : IsClosed (R : Set F) := by
    rw [hR]
    exact hclosed
  have : CompleteSpace R := hRclosed.completeSpace_coe
  let S : E →L[ℝ] R :=
    T.codRestrict R (fun x => LinearMap.mem_range.mpr ⟨x, rfl⟩)
  have hSsurj : Function.Surjective S := by
    intro y
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp y.2
    exact ⟨x, Subtype.ext hx⟩
  have hSinj : Function.Injective S := by
    intro x y hxy
    exact hT (congrArg Subtype.val hxy)
  have hSopen : IsOpenMap S := S.isOpenMap hSsurj
  have hSopen_ball : IsOpen (S '' Metric.ball (0 : E) 1) :=
    hSopen (Metric.ball 0 1) Metric.isOpen_ball
  have hzero_ball : (0 : E) ∈ Metric.ball (0 : E) 1 := by
    simp
  have hzero : (0 : R) ∈ S '' Metric.ball (0 : E) 1 :=
    ⟨0, hzero_ball, map_zero S⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hSopen_ball 0 hzero
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro x
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have hTx0 : T x ≠ 0 := by
      intro h
      exact hx0 (hT (h.trans (map_zero T).symm))
    have hn : 0 < ‖T x‖ := norm_pos_iff.mpr hTx0
    let c : ℝ := ε / (2 * ‖T x‖)
    have hc : 0 < c := div_pos hε (mul_pos zero_lt_two hn)
    have hcTx : c * ‖T x‖ = ε / 2 := by
      dsimp [c]
      rw [← div_div]
      exact div_mul_cancel₀ (ε / 2) hn.ne'
    have hnormSx : ‖S x‖ = ‖T x‖ := rfl
    have htarget : c • S x ∈ Metric.ball (0 : R) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hc, hnormSx, hcTx]
      exact half_lt_self hε
    obtain ⟨z, hzball, hzEq⟩ := hball htarget
    have hz : z = c • x :=
      hSinj (hzEq.trans (map_smul S c x).symm)
    have hznorm : c * ‖x‖ < 1 := by
      have hznorm' : ‖z‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hzball
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hznorm'
      exact hznorm'
    have hmul : c * ‖x‖ * ‖T x‖ < ‖T x‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hznorm hn
    calc
      ε / 2 * ‖x‖ = c * ‖T x‖ * ‖x‖ := by rw [hcTx]
      _ = c * ‖x‖ * ‖T x‖ := by rw [mul_right_comm]
      _ ≤ ‖T x‖ := le_of_lt hmul

theorem isClosed_range_iff_boundedBelow
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : Function.Injective T) :
    IsClosed (Set.range T) ↔ BoundedBelow T := by
  constructor
  · exact boundedBelow_of_isClosed_range T hT
  · exact isClosed_range_of_boundedBelow T

/-- Theorem t:closed: for closed subspaces `E` and `F`, the sum `E + F` is closed,
the Friedrichs cosine satisfies `c(E,F) < 1`, and the complementary sum
`E⊥ + F⊥` is closed, all equivalently. -/
private lemma sum_closed_iff_friedrichsCos_lt_one_aux (E F : Submodule ℝ H)
    (hE : IsClosedSubspace E) (hF : IsClosedSubspace F) :
    IsClosed ((E ⊔ F : Submodule ℝ H) : Set H) ↔
      friedrichsCos E F hE hF < 1 := by
  let D := ReducedSubspace E F
  let P := orthProj F hF
  let T := ReducedProjection E F hE hF
  let c := friedrichsCos E F hE hF
  let S : Set ℝ :=
    {r : ℝ | ∃ x ∈ (ReducedSubspace E F : Set H),
      ‖x‖ ≤ 1 ∧ r = ‖orthProj F hF x‖}
  have hclosed_bounded :
      IsClosed ((E ⊔ F : Submodule ℝ H) : Set H) ↔ BoundedBelow T := by
    have hD : IsClosedSubspace D := by
      change IsClosed ((E ⊓ (E ⊓ F)ᗮ : Submodule ℝ H) : Set H)
      rw [Submodule.coe_inf]
      exact hE.inter (E ⊓ F).isClosed_orthogonal
    have : CompleteSpace D := hD.completeSpace_coe
    have hinj : Function.Injective T :=
      (reducedProjection_properties E F hE hF).1
    calc
      IsClosed ((E ⊔ F : Submodule ℝ H) : Set H) ↔
          IsClosed (orthProj Fᗮ F.isClosed_orthogonal '' (E : Set H)) :=
        (sum_closed_iff_projected_subspace_closed E F hE hF).2.2
      _ ↔ IsClosed (Set.range T) := by
        rw [(reducedProjection_properties E F hE hF).2.1]
      _ ↔ BoundedBelow T := isClosed_range_iff_boundedBelow T hinj
  have hcontract : ∀ x : D, ‖P (x : H)‖ ≤ ‖(x : H)‖ := by
    intro x
    have hpy : ‖T x‖ ^ 2 =
        ‖(x : H)‖ ^ 2 - ‖P (x : H)‖ ^ 2 :=
      (reducedProjection_properties E F hE hF).2.2 x
    have hsq : ‖P (x : H)‖ ^ 2 ≤ ‖(x : H)‖ ^ 2 := by
      linarith [sq_nonneg ‖T x‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hS : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro r ⟨x, hx, hx1, rfl⟩
    have hxD : x ∈ D := SetLike.mem_coe.mp hx
    exact (hcontract ⟨x, hxD⟩).trans hx1
  have hSne : S.Nonempty := ⟨0, 0, by simp, by simp, by simp⟩
  have hproj_bound : ∀ x : D, ‖P (x : H)‖ ≤ c * ‖(x : H)‖ := by
    intro x
    by_cases hn : ‖(x : H)‖ = 0
    · have hx : x = 0 := Subtype.ext (norm_eq_zero.mp hn)
      subst hx
      simp
    · have hnpos : 0 < ‖(x : H)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
      let u : D := ‖(x : H)‖⁻¹ • x
      have hcoe : (u : H) = ‖(x : H)‖⁻¹ • (x : H) := rfl
      have hu : ‖(u : H)‖ ≤ 1 := by
        rw [hcoe, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnpos), inv_mul_cancel₀ hn]
      have huS : ‖P (u : H)‖ ∈ S :=
        ⟨(u : H), SetLike.mem_coe.mpr u.2, hu, rfl⟩
      have hle : ‖P (u : H)‖ ≤ c := by
        change ‖P (u : H)‖ ≤ friedrichsCos E F hE hF
        rw [friedrichsCos_eq_sup_projection_norm E F hE hF]
        exact le_csSup hS huS
      have hPu : ‖P (u : H)‖ =
          ‖(x : H)‖⁻¹ * ‖P (x : H)‖ := by
        rw [hcoe, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnpos)]
      have hmul : ‖(x : H)‖ * (‖(x : H)‖⁻¹ * ‖P (x : H)‖) ≤
          ‖(x : H)‖ * c := by
        rw [← hPu]
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      calc
        ‖P (x : H)‖ =
            ‖(x : H)‖ * (‖(x : H)‖⁻¹ * ‖P (x : H)‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
        _ ≤ ‖(x : H)‖ * c := hmul
        _ = c * ‖(x : H)‖ := mul_comm _ _
  rw [hclosed_bounded]
  constructor
  · rintro ⟨α, hα, hαbound⟩
    let β := min α 1
    have hβpos : 0 < β := lt_min hα zero_lt_one
    have hβα : β ≤ α := min_le_left _ _
    have hβ1 : β ≤ 1 := min_le_right _ _
    have hub : ∀ r ∈ S, r ≤ 1 - β ^ 2 / 2 := by
      rintro r ⟨x, hx, hx1, rfl⟩
      have hxD : x ∈ D := SetLike.mem_coe.mp hx
      let xD : D := ⟨x, hxD⟩
      have hlow : β * ‖(xD : H)‖ ≤ ‖T xD‖ :=
        (mul_le_mul_of_nonneg_right hβα (norm_nonneg _)).trans (hαbound xD)
      have hlowsq : (β * ‖(xD : H)‖) ^ 2 ≤ ‖T xD‖ ^ 2 :=
        (sq_le_sq₀ (mul_nonneg hβpos.le (norm_nonneg _)) (norm_nonneg _)).mpr hlow
      have hpy : ‖T xD‖ ^ 2 =
          ‖(xD : H)‖ ^ 2 - ‖P (xD : H)‖ ^ 2 :=
        (reducedProjection_properties E F hE hF).2.2 xD
      have hp2 : ‖P (xD : H)‖ ^ 2 ≤
          (1 - β ^ 2) * ‖(xD : H)‖ ^ 2 := by
        calc
          ‖P (xD : H)‖ ^ 2 ≤
              ‖(xD : H)‖ ^ 2 - β ^ 2 * ‖(xD : H)‖ ^ 2 := by
            rw [mul_pow] at hlowsq
            rw [hpy] at hlowsq
            linarith
          _ = (1 - β ^ 2) * ‖(xD : H)‖ ^ 2 := by ring
      have hx2 : ‖(xD : H)‖ ^ 2 ≤ 1 := by
        simpa using
          (sq_le_sq₀ (norm_nonneg (xD : H)) zero_le_one).mpr hx1
      have hβ2 : β ^ 2 ≤ 1 := by nlinarith
      have hcoef : 0 ≤ 1 - β ^ 2 := sub_nonneg.mpr hβ2
      have hmul : (1 - β ^ 2) * ‖(xD : H)‖ ^ 2 ≤ 1 - β ^ 2 := by
        calc
          (1 - β ^ 2) * ‖(xD : H)‖ ^ 2 ≤ (1 - β ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hx2 hcoef
          _ = 1 - β ^ 2 := mul_one _
      have hp2' : ‖P (xD : H)‖ ^ 2 ≤ 1 - β ^ 2 := hp2.trans hmul
      have hp1 : ‖P (xD : H)‖ ≤ 1 := (hcontract xD).trans hx1
      have hsq : 0 ≤ ‖P (xD : H)‖ ^ 2 - 2 * ‖P (xD : H)‖ + 1 := by
        calc
          0 ≤ (‖P (xD : H)‖ - 1) ^ 2 := sq_nonneg _
          _ = ‖P (xD : H)‖ ^ 2 - 2 * ‖P (xD : H)‖ + 1 := by ring
      linarith
    have hc_le : c ≤ 1 - β ^ 2 / 2 := by
      change friedrichsCos E F hE hF ≤ 1 - β ^ 2 / 2
      rw [friedrichsCos_eq_sup_projection_norm E F hE hF]
      exact csSup_le hSne hub
    have hβsq : 0 < β ^ 2 := sq_pos_of_pos hβpos
    linarith
  · intro hc
    have hc0 : 0 ≤ c := (friedrichsCos_basic E F hE hF).1
    have hc1 : c ≤ 1 := (friedrichsCos_basic E F hE hF).2.1
    refine ⟨1 - c, sub_pos.mpr hc, ?_⟩
    intro x
    have hP : ‖P (x : H)‖ ≤ c * ‖(x : H)‖ := hproj_bound x
    have hP2 : ‖P (x : H)‖ ^ 2 ≤ (c * ‖(x : H)‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _))).mpr hP
    have hcoef : (1 - c) ^ 2 ≤ 1 - c ^ 2 := by
      have hprod : 0 ≤ c * (1 - c) := mul_nonneg hc0 (sub_nonneg.mpr hc1)
      calc
        (1 - c) ^ 2 = 1 - c ^ 2 - 2 * c * (1 - c) := by ring
        _ ≤ 1 - c ^ 2 := by linarith
    have hpy : ‖T x‖ ^ 2 =
        ‖(x : H)‖ ^ 2 - ‖P (x : H)‖ ^ 2 :=
      (reducedProjection_properties E F hE hF).2.2 x
    have hT2 : ((1 - c) * ‖(x : H)‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
      have hP2' : ‖P (x : H)‖ ^ 2 ≤ c ^ 2 * ‖(x : H)‖ ^ 2 := by
        calc
          ‖P (x : H)‖ ^ 2 ≤ (c * ‖(x : H)‖) ^ 2 := hP2
          _ = c ^ 2 * ‖(x : H)‖ ^ 2 := by ring
      calc
        ((1 - c) * ‖(x : H)‖) ^ 2 =
            (1 - c) ^ 2 * ‖(x : H)‖ ^ 2 := by ring
        _ ≤ (1 - c ^ 2) * ‖(x : H)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = ‖(x : H)‖ ^ 2 - c ^ 2 * ‖(x : H)‖ ^ 2 := by ring
        _ ≤ ‖(x : H)‖ ^ 2 - ‖P (x : H)‖ ^ 2 := by linarith
        _ = ‖T x‖ ^ 2 := hpy.symm
    exact (sq_le_sq₀
      (mul_nonneg (sub_pos.mpr hc).le (norm_nonneg _)) (norm_nonneg _)).mp hT2

theorem sum_closed_iff_friedrichsCos_lt_one (E F : Submodule ℝ H)
    (hE : IsClosedSubspace E) (hF : IsClosedSubspace F) :
    (IsClosed ((E ⊔ F : Submodule ℝ H) : Set H) ↔
      friedrichsCos E F hE hF < 1) ∧
    (friedrichsCos E F hE hF < 1 ↔
      IsClosed ((Eᗮ ⊔ Fᗮ : Submodule ℝ H) : Set H)) := by
  refine ⟨sum_closed_iff_friedrichsCos_lt_one_aux E F hE hF, ?_⟩
  have horth := sum_closed_iff_friedrichsCos_lt_one_aux Eᗮ Fᗮ
    E.isClosed_orthogonal F.isClosed_orthogonal
  rw [friedrichs_angle_duality E F hE hF] at horth
  exact horth.symm

end Paper
