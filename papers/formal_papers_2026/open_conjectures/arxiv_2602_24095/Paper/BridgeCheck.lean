module

public import Paper.Main
public import Paper.RawShiftRefutation
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace GoogleVerbatim

/-- The subspace `ℝ·1 ≤ ℝ^ι` spanned by the all-ones vector. -/
noncomputable def constSubmodule (ι : Type*) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {(1 : ι → ℝ)}

/-- The tropical projective torus `ℝ^ι / ℝ1`. -/
abbrev TropicalTorus (ι : Type*) := (ι → ℝ) ⧸ constSubmodule ι

/-- The canonical quotient map `ℝ^ι → ℝ^ι / ℝ1`. -/
noncomputable def mk {ι : Type*} : (ι → ℝ) →ₗ[ℝ] TropicalTorus ι :=
  (constSubmodule ι).mkQ

/-- Every point of the tropical torus has a representative. -/
theorem exists_mk {ι : Type*} (q : TropicalTorus ι) :
    ∃ x : ι → ℝ, mk x = q := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (constSubmodule ι) q
  exact ⟨x, hx⟩

/-- Max-tropical convexity on `TropicalTorus ι`. -/
def IsMaxTropConvex {ι : Type*} (S : Set (TropicalTorus ι)) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, mk x ∈ S → mk y ∈ S →
    ∀ a b : ℝ, mk (fun i ↦ max (x i + a) (y i + b)) ∈ S

/-- The max-tropical convex hull of `S ⊆ ℝ^ι / ℝ1`. -/
def tropConvexHull {ι : Type*} (S : Set (TropicalTorus ι)) :
    Set (TropicalTorus ι) :=
  {q | ∃ (T : Finset (TropicalTorus ι)) (hT : T.Nonempty)
      (rep : T → ι → ℝ) (c : T → ℝ),
    (∀ t : T, t.1 ∈ S ∧ mk (rep t) = t.1) ∧
      q = mk (fun i ↦ Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr hT.to_subtype) (fun t : T ↦ rep t i + c t))}

/-- The type of unordered pairs `{a,b}` of distinct taxa in `X`. -/
abbrev TaxonPair (X : Type*) : Type _ := {s : Finset X // s.card = 2}

/-- Construct a `TaxonPair X` from two distinct taxa `a ≠ b`. -/
def mkPair {X : Type*} {a b : X} [DecidableEq X] (hab : a ≠ b) : TaxonPair X :=
  ⟨{a, b}, Finset.card_pair hab⟩

/-- The middle value
`mid(x,y,z) := x + y + z - max(x,max(y,z)) - min(x,min(y,z))`. -/
noncomputable def midThree (x y z : ℝ) : ℝ :=
  x + y + z - max x (max y z) - min x (min y z)

/-- The raw `ε`-ultrametric inequalities on all triples of pairwise distinct taxa. -/
def IsRawEpsUltrametric {X : Type*} [DecidableEq X] (ε : ℝ)
    (x : TaxonPair X → ℝ) : Prop :=
  ∀ a b c : X, ∀ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    (1 - ε) * max (x (mkPair hab)) (max (x (mkPair hac)) (x (mkPair hbc))) ≤
      midThree (x (mkPair hab)) (x (mkPair hac)) (x (mkPair hbc))

/-- The minimum-zero gauge representative of a tropical-torus point. -/
noncomputable def minZeroRep {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : TropicalTorus ι) : ι → ℝ :=
  let x := Classical.choose (exists_mk q)
  fun i ↦ x i - Finset.univ.inf' Finset.univ_nonempty x

/-- The gauge-normalized `ε`-thickening of the Bergman fan. -/
noncomputable def epsBergmanThickening (X : Type*) [Fintype X] [DecidableEq X]
    (ε : ℝ) : Set (TropicalTorus (TaxonPair X)) :=
  {q | ∃ (_ : Nonempty (TaxonPair X)), IsRawEpsUltrametric ε (minZeroRep q)}

/-- The upstream open question for a finite taxon set `X`. -/
def EpsBergmanThickeningQuestion (X : Type*) [Fintype X] [DecidableEq X] : Prop :=
  (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    IsMaxTropConvex (epsBergmanThickening X ε)) ∨
    (¬ (∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      IsMaxTropConvex (epsBergmanThickening X ε)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ T : Finset (TropicalTorus (TaxonPair X)),
        (T : Set (TropicalTorus (TaxonPair X))) ⊆ epsBergmanThickening X ε →
        Module.finrank ℝ (vectorSpan ℝ
          (tropConvexHull (T : Set (TropicalTorus (TaxonPair X))))) ≤
            Fintype.card X - 2 →
        tropConvexHull (T : Set (TropicalTorus (TaxonPair X))) ⊆
          epsBergmanThickening X ε)

/-- The upstream constant submodule is definitionally the local constant line. -/
theorem constSubmodule_eq_constantLineOf (X : Type*) :
    constSubmodule (TaxonPair X) = Paper.constantLineOf X := rfl

/-- The upstream torus is definitionally the local torus. -/
theorem tropicalTorus_eq_torusOf (X : Type*) :
    TropicalTorus (TaxonPair X) = Paper.TorusOf X := rfl

/-- The upstream quotient map is definitionally the local quotient map. -/
theorem mk_eq_projOf (X : Type*) :
    (mk : (TaxonPair X → ℝ) →ₗ[ℝ] TropicalTorus (TaxonPair X)) = Paper.projOf X := rfl

/-- The upstream pair type is definitionally the local taxon-edge type. -/
theorem taxonPair_eq_taxonEdge (X : Type*) :
    TaxonPair X = Paper.TaxonEdge X := rfl

/-- The upstream pair constructor is definitionally the local edge constructor. -/
theorem mkPair_eq_edgeOf {X : Type*} [DecidableEq X] {a b : X} (hab : a ≠ b) :
    mkPair hab = Paper.edgeOf a b hab := rfl

/-- The upstream median is definitionally the local median. -/
theorem midThree_eq_mid (x y z : ℝ) : midThree x y z = Paper.mid x y z := rfl

/-- The upstream raw ultrametric predicate is definitionally the local predicate. -/
theorem isRawEpsUltrametric_iff_rawUltraOf {X : Type*} [DecidableEq X]
    (ε : ℝ) (x : TaxonPair X → ℝ) :
    IsRawEpsUltrametric ε x ↔ Paper.rawUltraOf X ε x := Iff.rfl

private theorem inf_add_const {ι α : Type*} [Fintype ι] [Nonempty ι]
    [LinearOrder α] [AddCommMonoid α] [IsOrderedAddMonoid α]
    (f : ι → α) (c : α) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => f i + c) =
      Finset.univ.inf' Finset.univ_nonempty f + c := by
  apply le_antisymm
  · obtain ⟨i, hi, hi_eq⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    calc
      Finset.univ.inf' Finset.univ_nonempty (fun j => f j + c)
          ≤ f i + c :=
        Finset.inf'_le (fun j => f j + c) hi
      _ = Finset.univ.inf' Finset.univ_nonempty f + c := by
        rw [hi_eq]
  · refine Finset.le_inf' Finset.univ_nonempty (fun i => f i + c) ?_
    intro i hi
    calc
      Finset.univ.inf' Finset.univ_nonempty f + c
          = c + Finset.univ.inf' Finset.univ_nonempty f := add_comm _ _
      _ ≤ c + f i := add_le_add_right (Finset.inf'_le f hi) c
      _ = f i + c := add_comm _ _

/-- Shifting a representative by a constant does not change its minimum-zero normalization. -/
private theorem normalize_of_mk_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {x y : ι → ℝ} (hxy : mk x = mk y) :
    (fun i => x i - Finset.univ.inf' Finset.univ_nonempty x) =
      (fun i => y i - Finset.univ.inf' Finset.univ_nonempty y) := by
  have hmem : x - y ∈ constSubmodule ι :=
    (Submodule.Quotient.eq (constSubmodule ι)).mp hxy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hfun : x = fun i => y i + c := by
    funext i
    have hci := congrFun hc i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hci
    linarith
  have hinf :
      Finset.univ.inf' Finset.univ_nonempty x =
        Finset.univ.inf' Finset.univ_nonempty y + c := by
    rw [hfun]
    exact inf_add_const y c
  funext i
  have hi := congrFun hfun i
  change x i - Finset.univ.inf' Finset.univ_nonempty x =
    y i - Finset.univ.inf' Finset.univ_nonempty y
  rw [hi, hinf]
  ring

/-- The upstream minimum-zero representative agrees with the local representative. -/
theorem minZeroRep_eq_minZeroRepOf (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (hN : Nonempty (TaxonPair X)) :
    (fun q => minZeroRep q) =
      (fun q => Paper.minZeroRepOf X hX q) := by
  funext q
  let x := Classical.choose (exists_mk q)
  have hx : mk x = q := Classical.choose_spec (exists_mk q)
  have hout : mk (Quotient.out q) = q := by
    change (constSubmodule (TaxonPair X)).mkQ (Quotient.out q) = q
    exact Quotient.out_eq q
  have hxy : mk x = mk (Quotient.out q) := hx.trans hout.symm
  have hnorm := normalize_of_mk_eq hxy
  change (fun i => x i - Finset.univ.inf' Finset.univ_nonempty x) =
    (fun i => Quotient.out q i -
      Finset.univ.inf' (Paper.edge_finset_nonempty X hX) (Quotient.out q))
  exact hnorm

/-- A cardinality bound of at least three supplies nonempty taxon pairs. -/
theorem taxonPair_nonempty_of_card {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) : Nonempty (TaxonPair X) := by
  obtain ⟨p, _⟩ := Paper.edge_finset_nonempty X hX
  exact ⟨p⟩

/-- The upstream and local thickenings agree. -/
theorem epsBergmanThickening_eq (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (ε : ℝ) :
    epsBergmanThickening X ε = Paper.bergmanThickeningOf X hX ε := by
  have hN : Nonempty (TaxonPair X) := taxonPair_nonempty_of_card hX
  ext q
  rw [Paper.bergmanThickeningOf]
  simp only [epsBergmanThickening, Set.mem_ofPred_eq]
  have hmin := congrFun (minZeroRep_eq_minZeroRepOf X hX hN) q
  constructor
  · rintro ⟨_, hraw⟩
    rw [hmin] at hraw
    exact hraw
  · intro hraw
    refine ⟨hN, ?_⟩
    rw [hmin]
    exact hraw

/-- Upstream and local max-tropical convexity are equivalent. -/
theorem isMaxTropConvex_iff_maxTropConvexOf (X : Type*)
    (S : Set (TropicalTorus (TaxonPair X))) :
    IsMaxTropConvex S ↔ Paper.maxTropConvexOf X S := by
  constructor
  · intro h x y a b hx hy
    exact h hx hy a b
  · intro h x y hx hy a b
    exact h x y a b hx hy

private theorem subtype_sup_eq {β α : Type*} [SemilatticeSup α]
    (T : Finset β) (hT : T.Nonempty) (f : β → α) :
    T.sup' hT f =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype)
        (fun t : {t : β // t ∈ T} => f t.1) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro t ht
    exact Finset.le_sup'
      (f := fun u : {u : β // u ∈ T} => f u.1)
      (Finset.mem_univ (⟨t, ht⟩ : {u : β // u ∈ T}))
  · apply Finset.sup'_le
    intro t _
    exact Finset.le_sup' (f := f) t.2
private theorem subtype_sup'_eq {β α : Type*} [SemilatticeSup α]
    (T : Finset β) (hT : T.Nonempty) (f : β → α) (g : {t : β // t ∈ T} → α)
    (h : ∀ t : {t : β // t ∈ T}, f t.1 = g t) :
    T.sup' hT f =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hT.to_subtype) g := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro t ht
    exact le_trans (le_of_eq (h ⟨t, ht⟩)) (Finset.le_sup' (f := g) (Finset.mem_univ _))
  · apply Finset.sup'_le
    intro t _
    exact le_trans (le_of_eq (h t).symm) (Finset.le_sup' (f := f) t.2)

/-- The upstream and local tropical convex hulls agree. -/
theorem tropConvexHull_eq (X : Type*)
    (S : Set (TropicalTorus (TaxonPair X))) :
    tropConvexHull S = Paper.tropHullOf X S := by
  classical
  ext q
  constructor
  · rintro ⟨T, hT, rep, c, hrep, rfl⟩
    let rep' : TropicalTorus (TaxonPair X) → TaxonPair X → ℝ :=
      fun t => if ht : t ∈ T then rep ⟨t, ht⟩ else 0
    let c' : TropicalTorus (TaxonPair X) → ℝ :=
      fun t => if ht : t ∈ T then c ⟨t, ht⟩ else 0
    refine ⟨T, hT, rep', c', ?_, ?_, ?_⟩
    · intro t ht
      exact (hrep ⟨t, ht⟩).1
    · intro t ht
      have hmk := (hrep ⟨t, ht⟩).2
      rw [mk_eq_projOf X] at hmk
      have hrep' : rep' t = rep ⟨t, ht⟩ := by
        dsimp only [rep']
        split_ifs with h
        · rfl
        · exact (h ht).elim
      rw [hrep']
      exact hmk
    · rw [mk_eq_projOf X]
      congr 1
      funext i
      exact (subtype_sup'_eq T hT (fun t => rep' t i + c' t)
        (fun t => rep t i + c t) (fun t => by
          have hrep' : rep' t.1 = rep t := by
            dsimp only [rep']
            split_ifs with h
            · rfl
            · exact (h t.2).elim
          have hc' : c' t.1 = c t := by
            dsimp only [c']
            split_ifs with h
            · rfl
            · exact (h t.2).elim
          rw [hrep', hc'])).symm
  · rintro ⟨T, hT, rep, c, hS, hrep, rfl⟩
    refine ⟨T, hT, fun t => rep t.1, fun t => c t.1, ?_, ?_⟩
    · intro t
      refine ⟨hS t.2, ?_⟩
      rw [mk_eq_projOf X]
      exact hrep t.1 t.2
    · rw [mk_eq_projOf X]
      congr 1
      funext i
      exact subtype_sup_eq T hT
        (fun t : Paper.TorusOf X => rep t i + c t)
/-- Mathlib's affine vector span agrees with the local difference-span definition. -/
theorem vectorSpan_eq_vectorSpanOf (X : Type*)
    (A : Set (TropicalTorus (TaxonPair X))) :
    vectorSpan ℝ A = Paper.vectorSpanOf X A := by
  rw [vectorSpan_def]
  unfold Paper.vectorSpanOf
  congr 1
  ext v
  change v ∈ Set.image2 (fun p q => p - q) A A ↔
    ∃ p ∈ A, ∃ q ∈ A, v = p - q
  rw [Set.mem_image2]
  constructor
  · rintro ⟨p, hp, q, hq, hpq⟩
    exact ⟨p, hp, q, hq, hpq.symm⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hp, q, hq, rfl⟩

/-- The canonical enumeration of the six unordered pairs of `Fin 4`. -/
noncomputable def edgeCode : Fin 6 → TaxonPair (Fin 4)
  | 0 => mkPair (a := 0) (b := 1) (by decide)
  | 1 => mkPair (a := 0) (b := 2) (by decide)
  | 2 => mkPair (a := 0) (b := 3) (by decide)
  | 3 => mkPair (a := 1) (b := 2) (by decide)
  | 4 => mkPair (a := 1) (b := 3) (by decide)
  | 5 => mkPair (a := 2) (b := 3) (by decide)

/-- The canonical enumeration `edgeCode` is bijective. -/
theorem edgeCode_bijective : Function.Bijective edgeCode := by
  constructor <;> decide

/-- The canonical enumeration of the six unordered pairs of `Fin 4`. -/
noncomputable def edgeEquiv : Fin 6 ≃ TaxonPair (Fin 4) :=
  Equiv.ofBijective edgeCode edgeCode_bijective

private theorem edgeEquiv_apply (i : Fin 6) : edgeEquiv i = edgeCode i := by
  simp [edgeEquiv]

private theorem edgeCode_zero : edgeCode 0 = mkPair (a := 0) (b := 1) (by decide) := rfl
private theorem edgeCode_one : edgeCode 1 = mkPair (a := 0) (b := 2) (by decide) := rfl
private theorem edgeCode_two : edgeCode 2 = mkPair (a := 0) (b := 3) (by decide) := rfl
private theorem edgeCode_three : edgeCode 3 = mkPair (a := 1) (b := 2) (by decide) := rfl
private theorem edgeCode_four : edgeCode 4 = mkPair (a := 1) (b := 3) (by decide) := rfl
private theorem edgeCode_five : edgeCode 5 = mkPair (a := 2) (b := 3) (by decide) := rfl

/-- The two presentations of an unordered taxon pair are equal. -/
private theorem mkPair_comm {X : Type*} [DecidableEq X] {a b : X} (hab : a ≠ b) :
    mkPair hab = mkPair (Ne.symm hab) := by
  ext x
  simp only [mkPair, Finset.mem_insert, Finset.mem_singleton]
  exact or_comm

/-- Transport a `Fin 6`-coordinate vector to the six unordered pairs of `Fin 4`. -/
noncomputable def k4Coordinates (t : Fin 6 → ℝ) : TaxonPair (Fin 4) → ℝ :=
  fun p => t (edgeEquiv.symm p)

private theorem edgeEquiv_symm_edgeCode (i : Fin 6) :
    edgeEquiv.symm (edgeCode i) = i := by
  apply edgeEquiv.injective
  rw [edgeEquiv.apply_symm_apply, edgeEquiv_apply]

private theorem k4Coordinates_edgeCode (t : Fin 6 → ℝ) (i : Fin 6) :
    k4Coordinates t (edgeCode i) = t i := by
  unfold k4Coordinates
  rw [edgeEquiv_symm_edgeCode]

@[simp]
private theorem k4Coordinates_mkPair_zero (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 0) (b := 1) (by decide)) = t 0 := by
  rw [← edgeCode_zero]
  exact k4Coordinates_edgeCode t 0

@[simp]
private theorem k4Coordinates_mkPair_one (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 0) (b := 2) (by decide)) = t 1 := by
  rw [← edgeCode_one]
  exact k4Coordinates_edgeCode t 1

@[simp]
private theorem k4Coordinates_mkPair_two (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 0) (b := 3) (by decide)) = t 2 := by
  rw [← edgeCode_two]
  exact k4Coordinates_edgeCode t 2

@[simp]
private theorem k4Coordinates_mkPair_three (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 1) (b := 2) (by decide)) = t 3 := by
  rw [← edgeCode_three]
  exact k4Coordinates_edgeCode t 3

@[simp]
private theorem k4Coordinates_mkPair_four (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 1) (b := 3) (by decide)) = t 4 := by
  rw [← edgeCode_four]
  exact k4Coordinates_edgeCode t 4

@[simp]
private theorem k4Coordinates_mkPair_five (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 2) (b := 3) (by decide)) = t 5 := by
  rw [← edgeCode_five]
  exact k4Coordinates_edgeCode t 5
@[simp]
private theorem k4Coordinates_mkPair_zero_rev (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 1) (b := 0) (by decide)) = t 0 := by
  exact (congrArg (k4Coordinates t) (mkPair_comm (by decide))).trans
    (k4Coordinates_mkPair_zero t)
@[simp]
private theorem k4Coordinates_mkPair_one_rev (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 2) (b := 0) (by decide)) = t 1 := by
  exact (congrArg (k4Coordinates t) (mkPair_comm (by decide))).trans
    (k4Coordinates_mkPair_one t)
@[simp]
private theorem k4Coordinates_mkPair_two_rev (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 3) (b := 0) (by decide)) = t 2 := by
  exact (congrArg (k4Coordinates t) (mkPair_comm (by decide))).trans
    (k4Coordinates_mkPair_two t)
@[simp]
private theorem k4Coordinates_mkPair_three_rev (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 2) (b := 1) (by decide)) = t 3 := by
  exact (congrArg (k4Coordinates t) (mkPair_comm (by decide))).trans
    (k4Coordinates_mkPair_three t)
@[simp]
private theorem k4Coordinates_mkPair_four_rev (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 3) (b := 1) (by decide)) = t 4 := by
  exact (congrArg (k4Coordinates t) (mkPair_comm (by decide))).trans
    (k4Coordinates_mkPair_four t)
@[simp]
private theorem k4Coordinates_mkPair_five_rev (t : Fin 6 → ℝ) :
    k4Coordinates t (mkPair (a := 3) (b := 2) (by decide)) = t 5 := by
  exact (congrArg (k4Coordinates t) (mkPair_comm (by decide))).trans
    (k4Coordinates_mkPair_five t)
/-- The transported coordinates turn the local translation into a constant shift. -/
theorem k4Coordinates_translate (c : ℝ) (t : Fin 6 → ℝ) :
    k4Coordinates (Paper.translate c t) =
      k4Coordinates t + c • (1 : TaxonPair (Fin 4) → ℝ) := by
  funext p
  simp only [k4Coordinates, Paper.translate, Pi.add_apply, Pi.smul_apply,
    Paper.allOnes, Pi.one_apply, smul_eq_mul]
/-- The upstream raw predicate on the six canonical coordinates is exactly the local
four-taxon predicate. -/
theorem isRawEpsUltrametric_k4_iff (ε : ℝ) (t : Fin 6 → ℝ) :
    IsRawEpsUltrametric ε (k4Coordinates t) ↔ Paper.k4EpsUltra ε t := by
  constructor
  · intro h i
    have h012 := h 0 1 2 (by decide) (by decide) (by decide)
    have h013 := h 0 1 3 (by decide) (by decide) (by decide)
    have h023 := h 0 2 3 (by decide) (by decide) (by decide)
    have h123 := h 1 2 3 (by decide) (by decide) (by decide)
    fin_cases i
    all_goals
      dsimp only [midThree, Paper.k4TripleIneq, Paper.k4Triple, Paper.mid3]
        at h012 h013 h023 h123 ⊢
    all_goals
      simp at h012 h013 h023 h123 ⊢
    all_goals
      first
      | exact h012
      | exact h013
      | exact h023
      | exact h123
  · intro h a b c hab hac hbc
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    fin_cases a <;> fin_cases b <;> fin_cases c
    all_goals
      simp at hab hac hbc
    all_goals
      dsimp only [midThree, Paper.k4TripleIneq, Paper.k4Triple, Paper.mid3]
        at h0 h1 h2 h3 ⊢
    all_goals
      simp at h0 h1 h2 h3 ⊢
    all_goals
      first
      | exact h0
      | exact h1
      | exact h2
      | exact h3
      | (convert h0 using 1 <;> ac_rfl)
      | (convert h1 using 1 <;> ac_rfl)
      | (convert h2 using 1 <;> ac_rfl)
      | (convert h3 using 1 <;> ac_rfl)

/-- The upstream representative-invariance claim for `Fin 4`. -/
def k4RepresentativeInvarianceClaim : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 →
    ∀ (x : TaxonPair (Fin 4) → ℝ) (c : ℝ),
      IsRawEpsUltrametric ε x ↔
        IsRawEpsUltrametric ε (x + c • (1 : TaxonPair (Fin 4) → ℝ))

/-- The upstream raw `ε`-ultrametric predicate is not invariant under constant shifts. -/
theorem not_k4RepresentativeInvarianceClaim : ¬ k4RepresentativeInvarianceClaim := by
  intro hinv
  have hε := Paper.k4_witness_epsilon_positive
  have hleft : IsRawEpsUltrametric Paper.witnessEps
      (k4Coordinates Paper.witnessT) :=
    (isRawEpsUltrametric_k4_iff Paper.witnessEps Paper.witnessT).mpr
      Paper.k4_witness_is_epsilon_ultrametric
  have hshift :
      IsRawEpsUltrametric Paper.witnessEps
        (k4Coordinates Paper.witnessT +
          (-3 : ℝ) • (1 : TaxonPair (Fin 4) → ℝ)) :=
    (hinv Paper.witnessEps hε.1 hε.2 (k4Coordinates Paper.witnessT) (-3)).mp hleft
  rw [← k4Coordinates_translate] at hshift
  rw [← Paper.k4_witness_same_class] at hshift
  have hright :
      Paper.k4EpsUltra Paper.witnessEps Paper.witnessTShifted :=
    (isRawEpsUltrametric_k4_iff Paper.witnessEps Paper.witnessTShifted).mp hshift
  exact Paper.k4_translated_witness_not_epsilon_ultrametric hright
/-- The upstream four-taxon question is false. -/
theorem not_epsBergmanThickeningQuestion_four :
    ¬ EpsBergmanThickeningQuestion (Fin 4) := by
  intro hq
  have hX := Paper.four_taxon_card
  rcases hq with ⟨ε, h0, h1, hconv⟩ | ⟨_, ε, h0, h1, hpart⟩
  · have hconv' : Paper.part1 ε := by
      unfold Paper.part1 Paper.part1Of
      rw [← epsBergmanThickening_eq (Fin 4) hX ε]
      exact (isMaxTropConvex_iff_maxTropConvexOf (Fin 4) _).mp hconv
    exact Paper.not_part1_four_taxa ε h0 h1 hconv'
  · have hpart' : Paper.part2 ε := by
      unfold Paper.part2 Paper.part2Of
      intro T hT hdim
      let T' : Finset (TropicalTorus (TaxonPair (Fin 4))) := T
      have hT' :
          (T' : Set (TropicalTorus (TaxonPair (Fin 4)))) ⊆
            epsBergmanThickening (Fin 4) ε := by
        rw [epsBergmanThickening_eq (Fin 4) hX ε]
        exact hT
      have hdim' :
          Module.finrank ℝ
              (vectorSpan ℝ
                (tropConvexHull
                  (T' : Set (TropicalTorus (TaxonPair (Fin 4)))))) ≤
            Fintype.card (Fin 4) - 2 := by
        rw [vectorSpan_eq_vectorSpanOf (Fin 4)]
        rw [tropConvexHull_eq (Fin 4)]
        exact hdim
      have hsub := hpart T' hT' hdim'
      rw [tropConvexHull_eq (Fin 4), epsBergmanThickening_eq (Fin 4) hX ε] at hsub
      exact hsub
    exact Paper.not_part2_four_taxa ε h0 h1 hpart'

/-- A taxon set with at most two taxa has no triple of pairwise distinct taxa. -/
theorem no_three_distinct_of_card_le_two (X : Type*) [Fintype X] [DecidableEq X]
    (hX : Fintype.card X ≤ 2) :
    ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → False := by
  intro a b c hab hac hbc
  have hcard : ({a, b, c} : Finset X).card ≤ Fintype.card X :=
    Finset.card_le_univ _
  have hthree : ({a, b, c} : Finset X).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  omega
/-- The upstream question holds for every taxon set with at most two taxa. -/
theorem epsBergmanThickeningQuestion_of_card_le_two (X : Type*) [Fintype X]
    [DecidableEq X] (hX : Fintype.card X ≤ 2) :
    EpsBergmanThickeningQuestion X := by
  have hno := no_three_distinct_of_card_le_two X hX
  left
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  intro x y hx _ a b
  rcases hx with ⟨hN, _⟩
  refine ⟨hN, ?_⟩
  intro p q r hpq hpr hqr
  exact (hno p q r hpq hpr hqr).elim

/-- Concrete `Fin 2` instantiation of the positive bridge theorem. -/
theorem epsBergmanThickeningQuestion_fin_two :
    EpsBergmanThickeningQuestion (Fin 2) := by
  apply epsBergmanThickeningQuestion_of_card_le_two
  decide

/-- Concrete `Fin 4` instantiation of the negative bridge theorem. -/
theorem not_epsBergmanThickeningQuestion_fin_four :
    ¬ EpsBergmanThickeningQuestion (Fin 4) :=
  not_epsBergmanThickeningQuestion_four

/-- The four-taxon raw predicate has a concrete non-vacuous positive witness and a
shifted negative witness. -/
theorem k4_raw_shift_nonvacuity :
    IsRawEpsUltrametric Paper.witnessEps (k4Coordinates Paper.witnessT) ∧
      ¬ IsRawEpsUltrametric Paper.witnessEps
          (k4Coordinates Paper.witnessTShifted) := by
  constructor
  · exact (isRawEpsUltrametric_k4_iff Paper.witnessEps Paper.witnessT).mpr
      Paper.k4_witness_is_epsilon_ultrametric
  · intro h
    exact Paper.k4_translated_witness_not_epsilon_ultrametric
      ((isRawEpsUltrametric_k4_iff Paper.witnessEps Paper.witnessTShifted).mp h)

end GoogleVerbatim
