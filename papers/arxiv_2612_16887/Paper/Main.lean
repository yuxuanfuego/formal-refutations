module

public import Mathlib.Order.SymmDiff
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs

@[expose] public section

namespace Paper

/-!
# A Short Combinatorial Proof of the Eventown Theorem

Formalization of Abisek Dewan, *A Short Combinatorial Proof of the Eventown Theorem*
(arXiv:2612.16887).  A family `F` of subsets of `[n] ≃ Fin n` is *Eventown* if
`#(A ∩ B)` is even for all `A, B ∈ F`, including `A = B`.  The paper proves
`#F ≤ 2 ^ (n / 2)` combinatorially, by choosing an inclusion-minimal
distinguishing coordinate set `S`, showing that its complement also
distinguishes `F`, and counting traces; sharpness is obtained from unions of
disjoint pairs.
-/

/-- A family `F` of subsets of `Fin n` is *Eventown* if `#(A ∩ B)` is even for all
`A, B ∈ F`, including `A = B` (paper, statement of the Eventown theorem). -/
def IsEventown {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Even (A ∩ B).card

/-- `S` *distinguishes* `F` if distinct members of `F` have distinct traces on `S`
(paper, Section 2). -/
def Distinguishes {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∩ S = B ∩ S → A = B

/-- `S` is an *inclusion-minimal* distinguishing set for `F` if it distinguishes `F`
and no proper subset of `S` does (paper, Section 2). -/
def InclusionMinimalDistinguishes {n : ℕ} (F : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : Prop :=
  Distinguishes F S ∧ ∀ S' ⊂ S, ¬ Distinguishes F S'

/-! ### Minimal distinguishing sets -/

/-- Since `Finset.univ` distinguishes any family, an inclusion-minimal
distinguishing set exists: one obtains it by descending on the cardinality of
distinguishing sets (paper, beginning of the proof). -/
theorem exists_inclusionMinimalDistinguishes {n : ℕ} (F : Finset (Finset (Fin n))) :
    ∃ S : Finset (Fin n), InclusionMinimalDistinguishes F S := by
  classical
  have hex : ∀ k : ℕ, ∀ S : Finset (Fin n), Distinguishes F S → S.card ≤ k →
      ∃ T : Finset (Fin n), InclusionMinimalDistinguishes F T := by
    intro k
    induction k with
    | zero =>
      intro S hS hk
      refine ⟨S, hS, fun S' hS' _ => ?_⟩
      have hlt : S'.card < S.card := Finset.card_lt_card hS'
      omega
    | succ k ih =>
      intro S hS hk
      by_cases hmin : ∀ S' ⊂ S, ¬ Distinguishes F S'
      · exact ⟨S, hS, hmin⟩
      · push Not at hmin
        obtain ⟨S', hS', hdist⟩ := hmin
        have hlt : S'.card < S.card := Finset.card_lt_card hS'
        exact ih S' hdist (by omega)
  exact hex _ Finset.univ (fun A _ B _ h => by simpa using h) le_rfl

/-! ### Parity of intersections with symmetric differences -/

private lemma mem_symmDiff_iff {α : Type*} [DecidableEq α]
    (X Y : Finset α) (x : α) :
    x ∈ symmDiff X Y ↔ (x ∈ X ∧ x ∉ Y) ∨ (x ∈ Y ∧ x ∉ X) := by
  simp [symmDiff]

private lemma card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α]
    (X Y : Finset α) :
    (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
  have h1 : symmDiff X Y = X \ Y ∪ Y \ X := by
    ext x
    simp only [mem_symmDiff_iff, Finset.mem_union, Finset.mem_sdiff]
  have hdisj : Disjoint (X \ Y) (Y \ X) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_sdiff] at hx1 hx2
    exact hx1.2 hx2.1
  have h2 : X \ Y = X \ (X ∩ Y) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h3 : Y \ X = Y \ (X ∩ Y) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [h1, Finset.card_union_of_disjoint hdisj, h2, h3,
    Finset.card_sdiff_of_subset Finset.inter_subset_left,
    Finset.card_sdiff_of_subset Finset.inter_subset_right]
  have h4 : (X ∩ Y).card ≤ X.card := Finset.card_le_card Finset.inter_subset_left
  have h5 : (X ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
  omega

private lemma even_of_add_two_mul {a b c : ℕ} (h : a + 2 * b = c) (hc : Even c) :
    Even a := by
  rcases hc with ⟨k, hk⟩
  exact ⟨k - b, by omega⟩

/-- The cardinality identity used in the paper:
`#(C ∩ D) = #(C ∩ A) + #(C ∩ B) - 2 #(C ∩ A ∩ B)` for `D = A ∆ B`. -/
theorem card_inter_symmDiff_add_two_mul_card_inter {n : ℕ} (C A B : Finset (Fin n)) :
    (C ∩ symmDiff A B).card + 2 * (C ∩ A ∩ B).card =
      (C ∩ A).card + (C ∩ B).card := by
  have h1 : C ∩ symmDiff A B = symmDiff (C ∩ A) (C ∩ B) := by
    ext x
    simp only [mem_symmDiff_iff, Finset.mem_inter]
    tauto
  have h2 : (C ∩ A) ∩ (C ∩ B) = C ∩ A ∩ B := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [h1, ← h2, card_symmDiff_add_two_mul_card_inter]

/-- For an Eventown family and `A, B, C ∈ F`, the set `C ∩ (A ∆ B)` has even
cardinality (paper, displayed congruence in the proof). -/
theorem isEventown_even_card_inter_symmDiff {n : ℕ} (F : Finset (Finset (Fin n)))
    (hF : IsEventown F) {A B C : Finset (Fin n)} (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F) :
    Even (C ∩ symmDiff A B).card :=
  even_of_add_two_mul (card_inter_symmDiff_add_two_mul_card_inter C A B)
    ((hF C hC A hA).add (hF C hC B hB))

/-! ### The complement of a minimal distinguishing set also distinguishes -/

private lemma card_inter_eq_add_ite {α : Type*} [DecidableEq α] (C D : Finset α) {x : α}
    (hx : x ∈ D) :
    (C ∩ D).card = (C ∩ D.erase x).card + if x ∈ C then 1 else 0 := by
  have h1 : C ∩ D = C ∩ D.erase x ∪ C ∩ {x} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hyC, hyD⟩
      by_cases hy : y = x
      · subst hy
        exact Or.inr ⟨hyC, rfl⟩
      · exact Or.inl ⟨hyC, Finset.mem_erase.mpr ⟨hy, hyD⟩⟩
    · rintro (⟨hyC, hyE⟩ | ⟨hyC, hyx⟩)
      · exact ⟨hyC, (Finset.mem_erase.mp hyE).2⟩
      · subst hyx
        exact ⟨hyC, hx⟩
  have hdisj : Disjoint (C ∩ D.erase x) (C ∩ {x}) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨_, hyE⟩ := Finset.mem_inter.mp hy1
    obtain ⟨_, hyx⟩ := Finset.mem_inter.mp hy2
    exact (Finset.mem_erase.mp hyE).1 (Finset.mem_singleton.mp hyx)
  rw [h1, Finset.card_union_of_disjoint hdisj]
  by_cases hxC : x ∈ C
  · have h2 : C ∩ {x} = {x} := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl⟩
        rfl
      · rintro rfl
        exact ⟨hxC, rfl⟩
    simp only [h2, Finset.card_singleton, hxC, ↓reduceIte]
  · have h2 : C ∩ {x} = ∅ := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyC, rfl⟩
        exact False.elim (hxC hyC)
      · intro hy
        simp at hy
    simp only [h2, Finset.card_empty, hxC, ↓reduceIte]

private lemma inter_eq_of_inter_erase_eq {α : Type*} [DecidableEq α] {C C' S : Finset α}
    {x : α} (h : C ∩ S.erase x = C' ∩ S.erase x) (hx : x ∈ C ↔ x ∈ C') :
    C ∩ S = C' ∩ S := by
  ext y
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hyC, hyS⟩
    refine ⟨?_, hyS⟩
    by_cases hyx : y = x
    · subst hyx
      exact hx.mp hyC
    · have h1 : y ∈ C ∩ S.erase x :=
        Finset.mem_inter.mpr ⟨hyC, Finset.mem_erase.mpr ⟨hyx, hyS⟩⟩
      exact (Finset.mem_inter.mp ((Finset.ext_iff.mp h y).mp h1)).1
  · rintro ⟨hyC, hyS⟩
    refine ⟨?_, hyS⟩
    by_cases hyx : y = x
    · subst hyx
      exact hx.mpr hyC
    · have h1 : y ∈ C' ∩ S.erase x :=
        Finset.mem_inter.mpr ⟨hyC, Finset.mem_erase.mpr ⟨hyx, hyS⟩⟩
      exact (Finset.mem_inter.mp ((Finset.ext_iff.mp h y).mpr h1)).1

/-- If `F` is Eventown and `S` is an inclusion-minimal distinguishing set, then
`Sᶜ` also distinguishes `F` (paper: “We claim that `T = [n] \ S` also
distinguishes `F`”). -/
theorem isEventown_compl_distinguishes {n : ℕ} (F : Finset (Finset (Fin n)))
    (hF : IsEventown F) {S : Finset (Fin n)} (hS : InclusionMinimalDistinguishes F S) :
    Distinguishes F Sᶜ := by
  intro A hA B hB hAB
  by_contra hne
  set D := symmDiff A B with hD
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply hne
    ext y
    have hy : y ∉ D := by simp [h0]
    have hy' : y ∉ symmDiff A B := by
      rw [← hD]
      exact hy
    rw [mem_symmDiff_iff] at hy'
    by_cases h1 : y ∈ A <;> by_cases h2 : y ∈ B
    · exact ⟨fun _ => h2, fun _ => h1⟩
    · exact False.elim (hy' (Or.inl ⟨h1, h2⟩))
    · exact False.elim (hy' (Or.inr ⟨h2, h1⟩))
    · exact ⟨fun h => False.elim (h1 h), fun h => False.elim (h2 h)⟩
  have hDS : D ⊆ S := by
    intro x hx
    have hx' : x ∈ symmDiff A B := by
      rw [← hD]
      exact hx
    rw [mem_symmDiff_iff] at hx'
    by_contra hxS
    have hxc : x ∈ A ∩ Sᶜ ↔ x ∈ B ∩ Sᶜ := by rw [hAB]
    rcases hx' with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
    · have hxcA : x ∈ A ∩ Sᶜ :=
        Finset.mem_inter.mpr ⟨hxA, Finset.mem_compl.mpr hxS⟩
      have hxcB : x ∈ B ∩ Sᶜ := hxc.mp hxcA
      exact False.elim (hxB (Finset.mem_inter.mp hxcB).1)
    · have hxcB : x ∈ B ∩ Sᶜ :=
        Finset.mem_inter.mpr ⟨hxB, Finset.mem_compl.mpr hxS⟩
      have hxcA : x ∈ A ∩ Sᶜ := hxc.mpr hxcB
      exact False.elim (hxA (Finset.mem_inter.mp hxcA).1)
  obtain ⟨x, hx⟩ := hDne
  have hxS : x ∈ S := hDS hx
  have hnot : ¬ Distinguishes F (S.erase x) :=
    hS.2 (S.erase x) (Finset.erase_ssubset hxS)
  have hex : ∃ C ∈ F, ∃ C' ∈ F,
      C ≠ C' ∧ C ∩ S.erase x = C' ∩ S.erase x := by
    by_contra h
    apply hnot
    intro C hC C' hC' hCC'
    by_contra hneC
    exact h ⟨C, hC, C', hC', hneC, hCC'⟩
  obtain ⟨C, hC, C', hC', hneC, hCC'⟩ := hex
  have hsub : D.erase x ⊆ S.erase x := fun y hy =>
    Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hy).1, hDS (Finset.mem_erase.mp hy).2⟩
  have hE : C ∩ D.erase x = C' ∩ D.erase x := by
    calc C ∩ D.erase x = (C ∩ S.erase x) ∩ D.erase x := by
          ext y
          simp only [Finset.mem_inter]
          exact ⟨fun ⟨hyC, hyD⟩ => ⟨⟨hyC, hsub hyD⟩, hyD⟩,
            fun ⟨⟨hyC, _⟩, hyD⟩ => ⟨hyC, hyD⟩⟩
      _ = (C' ∩ S.erase x) ∩ D.erase x := by rw [hCC']
      _ = C' ∩ D.erase x := by
          ext y
          simp only [Finset.mem_inter]
          exact ⟨fun ⟨⟨hyC, _⟩, hyD⟩ => ⟨hyC, hyD⟩,
            fun ⟨hyC, hyD⟩ => ⟨⟨hyC, hsub hyD⟩, hyD⟩⟩
  have he1 : Even (C ∩ D).card :=
    isEventown_even_card_inter_symmDiff F hF hA hB hC
  have he2 : Even (C' ∩ D).card :=
    isEventown_even_card_inter_symmDiff F hF hA hB hC'
  rw [card_inter_eq_add_ite C D hx] at he1
  rw [card_inter_eq_add_ite C' D hx, hE.symm] at he2
  rcases he1 with ⟨k1, hk1⟩
  rcases he2 with ⟨k2, hk2⟩
  have hite : (if x ∈ C then 1 else 0) = (if x ∈ C' then 1 else 0) := by
    by_cases h1 : x ∈ C <;> by_cases h2 : x ∈ C' <;>
      simp only [h1, h2, ↓reduceIte] at hk1 hk2 ⊢ <;> omega
  have hxmem : x ∈ C ↔ x ∈ C' := by
    constructor
    · intro h1
      by_contra h2
      simp only [h1, h2, ↓reduceIte] at hite
      omega
    · intro h2
      by_contra h1
      simp only [h1, h2, ↓reduceIte] at hite
      omega
  have hEq : C = C' :=
    hS.1 C hC C' hC' (inter_eq_of_inter_erase_eq hCC' hxmem)
  exact hneC hEq

/-! ### Counting traces -/

/-- If `S` distinguishes `F`, then the trace map is injective on `F`, so
`#F ≤ 2 ^ #S` (paper: counting traces). -/
theorem card_le_two_pow_card_of_distinguishes {n : ℕ} (F : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) (hS : Distinguishes F S) : F.card ≤ 2 ^ S.card := by
  have h : F.card ≤ S.powerset.card :=
    Finset.card_le_card_of_injOn (fun A => A ∩ S)
      (fun A _ => Finset.mem_powerset.mpr Finset.inter_subset_right)
      (fun A hA B hB h => hS A hA B hB h)
  rwa [Finset.card_powerset] at h

/-- **Eventown theorem** (upper bound): if `#(A ∩ B)` is even for all `A, B ∈ F`,
including `A = B`, then `#F ≤ 2 ^ ⌊n / 2⌋`. -/
theorem eventown_card_le {n : ℕ} (F : Finset (Finset (Fin n))) (hF : IsEventown F) :
    F.card ≤ 2 ^ (n / 2) := by
  obtain ⟨S, hS⟩ := exists_inclusionMinimalDistinguishes F
  have h1 : F.card ≤ 2 ^ S.card := card_le_two_pow_card_of_distinguishes F S hS.1
  have h2 : F.card ≤ 2 ^ Sᶜ.card :=
    card_le_two_pow_card_of_distinguishes F Sᶜ (isEventown_compl_distinguishes F hF hS)
  have hle : S.card ≤ n := by
    simpa using Finset.card_le_univ S
  have h3 : S.card + Sᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  rcases (by omega : S.card ≤ n / 2 ∨ Sᶜ.card ≤ n / 2) with h | h
  · exact h1.trans (Nat.pow_le_pow_right (by omega : 0 < 2) h)
  · exact h2.trans (Nat.pow_le_pow_right (by omega : 0 < 2) h)

/-! ### Sharpness: unions of disjoint pairs -/

/-- The `i`-th block `{2i, 2i+1}` of `Fin n`, for `i : Fin (n / 2)`. -/
def pairBlock (n : ℕ) (i : Fin (n / 2)) : Finset (Fin n) :=
  {⟨2 * i.1, by have := i.isLt; omega⟩, ⟨2 * i.1 + 1, by have := i.isLt; omega⟩}

private lemma mem_pairBlock_iff {n : ℕ} (i : Fin (n / 2)) (x : Fin n) :
    x ∈ pairBlock n i ↔ x.1 = 2 * i.1 ∨ x.1 = 2 * i.1 + 1 := by
  simp only [pairBlock, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

private lemma pairBlock_card (n : ℕ) (i : Fin (n / 2)) : (pairBlock n i).card = 2 := by
  unfold pairBlock
  rw [Finset.card_pair]
  intro h
  have hv := congr_arg Fin.val h
  dsimp at hv
  omega

private lemma pairBlock_disjoint {n : ℕ} {i j : Fin (n / 2)} (hij : i ≠ j) :
    Disjoint (pairBlock n i) (pairBlock n j) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [mem_pairBlock_iff] at hx1 hx2
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases hx1 with hx1 | hx1 <;> rcases hx2 with hx2 | hx2 <;> omega

private lemma card_biUnion_pairBlock (n : ℕ) (I : Finset (Fin (n / 2))) :
    (I.biUnion (pairBlock n)).card = 2 * I.card := by
  rw [Finset.card_biUnion (fun i _ j _ hij => pairBlock_disjoint hij)]
  simp only [pairBlock_card, Finset.sum_const, smul_eq_mul]
  omega

private lemma inter_biUnion_pairBlock (n : ℕ) (I J : Finset (Fin (n / 2))) :
    I.biUnion (pairBlock n) ∩ J.biUnion (pairBlock n) =
      (I ∩ J).biUnion (pairBlock n) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨i, hi, hx⟩, ⟨j, hj, hy⟩⟩
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (pairBlock_disjoint hne) hx hy
    rw [← hij] at hj
    exact ⟨i, ⟨hi, hj⟩, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨⟨i, hi.1, hx⟩, ⟨i, hi.2, hx⟩⟩

private lemma mem_of_subset_biUnion_pairBlock {n : ℕ} {I J : Finset (Fin (n / 2))}
    {i : Fin (n / 2)} (hi : i ∈ I)
    (h : I.biUnion (pairBlock n) ⊆ J.biUnion (pairBlock n)) : i ∈ J := by
  have hx : (⟨2 * i.1, by have := i.isLt; omega⟩ : Fin n) ∈ pairBlock n i :=
    (mem_pairBlock_iff i _).mpr (Or.inl rfl)
  have hxI : (⟨2 * i.1, by have := i.isLt; omega⟩ : Fin n) ∈
      I.biUnion (pairBlock n) :=
    Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (h hxI)
  have hij : i = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (pairBlock_disjoint hne) hx hxj
  rw [hij]
  exact hj

private lemma biUnion_pairBlock_injective (n : ℕ) :
    Function.Injective (fun I : Finset (Fin (n / 2)) => I.biUnion (pairBlock n)) := by
  intro I J h
  have hEq : I.biUnion (pairBlock n) = J.biUnion (pairBlock n) := h
  have hIJ : I.biUnion (pairBlock n) ⊆ J.biUnion (pairBlock n) := calc
    I.biUnion (pairBlock n) = J.biUnion (pairBlock n) := hEq
    _ ⊆ J.biUnion (pairBlock n) := Finset.Subset.refl _
  have hJI : J.biUnion (pairBlock n) ⊆ I.biUnion (pairBlock n) := calc
    J.biUnion (pairBlock n) = I.biUnion (pairBlock n) := hEq.symm
    _ ⊆ I.biUnion (pairBlock n) := Finset.Subset.refl _
  ext i
  exact ⟨fun hi => mem_of_subset_biUnion_pairBlock hi hIJ,
    fun hi => mem_of_subset_biUnion_pairBlock hi hJI⟩

/-- The extremal family: all unions of the `n / 2` disjoint pairs
`{2i, 2i+1}` (paper, Introduction). -/
def pairedUnionFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.image (fun I : Finset (Fin (n / 2)) => I.biUnion (pairBlock n))

/-- `pairedUnionFamily n` is Eventown: the intersection of two such unions is the
union of their common blocks, hence has even cardinality. -/
theorem pairedUnionFamily_isEventown (n : ℕ) : IsEventown (pairedUnionFamily n) := by
  intro A hA B hB
  obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hB
  rw [inter_biUnion_pairBlock, card_biUnion_pairBlock]
  exact ⟨(I ∩ J).card, by omega⟩

/-- `pairedUnionFamily n` has exactly `2 ^ (n / 2)` members. -/
theorem pairedUnionFamily_card (n : ℕ) : (pairedUnionFamily n).card = 2 ^ (n / 2) := by
  unfold pairedUnionFamily
  rw [Finset.card_image_of_injective _ (biUnion_pairBlock_injective n)]
  simp

/-- **Eventown theorem** (sharpness): for every `n` there is an Eventown family of
subsets of `Fin n` with exactly `2 ^ ⌊n / 2⌋` members. -/
theorem eventown_bound_sharp (n : ℕ) :
    ∃ F : Finset (Finset (Fin n)), IsEventown F ∧ F.card = 2 ^ (n / 2) :=
  ⟨pairedUnionFamily n, pairedUnionFamily_isEventown n, pairedUnionFamily_card n⟩

end Paper
