module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Pi
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Solution

namespace TLMC.DeMilloLipton

open Classical

/-- The finite grid `A₁ × ⋯ × Aₙ`, represented as a finset of coordinate functions. -/
noncomputable def grid {K : Type*} {n : ℕ} (A : Fin n → Finset K) :
    Finset (Fin n → K) :=
  (Finset.univ.pi A).map
    ⟨fun f i => f i (Finset.mem_univ i), fun f g h =>
      funext fun i => funext fun hi =>
        let hp : hi = Finset.mem_univ i := Subsingleton.elim _ _
        (congrArg (f i) hp).trans
          ((congrFun h i).trans (congrArg (g i) hp.symm))⟩

/-- The number `N = ∏ᵢ |Aᵢ|` of points in the grid. -/
noncomputable def gridCard {K : Type*} {n : ℕ} (A : Fin n → Finset K) : ℕ :=
  (grid A).card

/-- The length `m = minᵢ |Aᵢ|` of the shortest side of the grid. -/
noncomputable def minSide {K : Type*} {n : ℕ} (A : Fin n → Finset K) (hn : 0 < n) :
    ℕ :=
  (Finset.univ : Finset (Fin n)).inf'
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => (A i).card)

/-- The number `Z_G(f)` of grid points at which `f` vanishes. -/
noncomputable def zeroCount {K : Type*} [CommSemiring K] {n : ℕ}
    (A : Fin n → Finset K) (f : MvPolynomial (Fin n) K) : ℕ :=
  ((grid A).filter fun x => MvPolynomial.eval x f = 0).card

/-- The number `Z_G(f,g)` of grid points at which both `f` and `g` vanish. -/
noncomputable def jointZeroCount {K : Type*} [CommSemiring K] {n : ℕ}
    (A : Fin n → Finset K) (f g : MvPolynomial (Fin n) K) : ℕ :=
  ((grid A).filter fun x =>
    MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0).card

/-- The product of the coordinate factors `xᵢ - a` over `a ∈ S`. -/
noncomputable def coordinateFactor {K : Type*} [CommRing K] {n : ℕ}
    (i : Fin n) (S : Finset K) : MvPolynomial (Fin n) K :=
  Finset.prod S fun a : K =>
    (MvPolynomial.X i : MvPolynomial (Fin n) K) -
      (MvPolynomial.C a : MvPolynomial (Fin n) K)

theorem zeroCount_mul {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Finset K) (f g : MvPolynomial (Fin n) K) :
    zeroCount A (f * g) =
      zeroCount A f + zeroCount A g - jointZeroCount A f g := by
  unfold zeroCount jointZeroCount
  have hmul :
      (grid A).filter (fun x => MvPolynomial.eval x (f * g) = 0) =
        (grid A).filter (fun x => MvPolynomial.eval x f = 0) ∪
          (grid A).filter (fun x => MvPolynomial.eval x g = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, MvPolynomial.eval_mul, mul_eq_zero]
    constructor
    · rintro ⟨hx, hf | hg⟩
      · exact Or.inl ⟨hx, hf⟩
      · exact Or.inr ⟨hx, hg⟩
    · rintro (⟨hx, hf⟩ | ⟨hx, hg⟩)
      · exact ⟨hx, Or.inl hf⟩
      · exact ⟨hx, Or.inr hg⟩
  have hjoint :
      (grid A).filter (fun x =>
        MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0) =
        (grid A).filter (fun x => MvPolynomial.eval x f = 0) ∩
          (grid A).filter (fun x => MvPolynomial.eval x g = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hx, hf, hg⟩
      exact ⟨⟨hx, hf⟩, ⟨hx, hg⟩⟩
    · rintro ⟨⟨hx, hf⟩, ⟨_, hg⟩⟩
      exact ⟨hx, hf, hg⟩
  rw [hmul, hjoint]
  have hcard := Finset.card_union_add_card_inter
    ((grid A).filter (fun x => MvPolynomial.eval x f = 0))
    ((grid A).filter (fun x => MvPolynomial.eval x g = 0))
  omega

theorem totalDegree_mul_eq {K : Type*} [Field K] {n : ℕ}
    (f g : MvPolynomial (Fin n) K) (_hf : f ≠ 0) (_hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree := by
  exact MvPolynomial.totalDegree_mul_of_isDomain _hf _hg

private lemma grid_succ_bijection {K : Type*} {n : ℕ}
    (A : Fin (n + 1) → Finset K) :
    grid A =
      (A 0 ×ˢ grid (fun i : Fin n => A i.succ)).image
        (fun p : K × (Fin n → K) => (Fin.cons p.1 p.2 : Fin (n + 1) → K)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product]
  constructor
  · intro hx
    unfold grid at hx
    rcases Finset.mem_map.mp hx with ⟨f, hf, rfl⟩
    have hf_mem := Finset.mem_pi.mp hf
    refine ⟨(f 0 (Finset.mem_univ 0), fun i => f i.succ (Finset.mem_univ i.succ)), ⟨?_, ?_⟩, ?_⟩
    · exact hf_mem 0 (Finset.mem_univ 0)
    · unfold grid
      exact Finset.mem_map.mpr
        ⟨fun i _ => f i.succ (Finset.mem_univ i.succ),
          Finset.mem_pi.mpr fun i _ => hf_mem i.succ (Finset.mem_univ i.succ), rfl⟩
    · ext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro k; rfl
  · rintro ⟨⟨a0, a'⟩, ⟨ha0, ha'⟩, rfl⟩
    unfold grid at ha' ⊢
    rcases Finset.mem_map.mp ha' with ⟨g, hg, rfl⟩
    have hg_mem := Finset.mem_pi.mp hg
    refine Finset.mem_map.mpr ⟨fun i _ => Fin.cases a0 (fun k => g k (Finset.mem_univ k)) i, ?_, ?_⟩
    · refine Finset.mem_pi.mpr fun i _ => ?_
      refine Fin.cases ?_ ?_ i
      · exact ha0
      · intro k; exact hg_mem k (Finset.mem_univ k)
    · ext i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro k; rfl

private lemma gridCard_succ {K : Type*} {n : ℕ} (A : Fin (n + 1) → Finset K) :
    gridCard A = (A 0).card * gridCard (fun i : Fin n => A i.succ) := by
  unfold gridCard
  rw [grid_succ_bijection A, Finset.card_image_of_injective, Finset.card_product]
  intro p q hpq
  have h0 : p.1 = q.1 := by simpa using congrArg (fun f : Fin (n + 1) → K => f 0) hpq
  have htail : p.2 = q.2 := by
    ext k
    simpa using congrArg (fun f : Fin (n + 1) → K => f k.succ) hpq
  exact Prod.ext h0 htail

private lemma zeroCount_succ_eq_sum {K : Type*} [CommSemiring K] {n : ℕ}
    (A : Fin (n + 1) → Finset K) (f : MvPolynomial (Fin (n + 1)) K) :
    zeroCount A f =
      ∑ a' ∈ grid (fun i : Fin n => A i.succ),
        ((A 0).filter fun s => MvPolynomial.eval (Fin.cons s a') f = 0).card := by
  unfold zeroCount
  let A' : Fin n → Finset K := fun i => A i.succ
  have hinj : Function.Injective (fun p : K × (Fin n → K) => (Fin.cons p.1 p.2 : Fin (n + 1) → K)) := by
    intro p q hpq
    have h0 : p.1 = q.1 := by simpa using congrArg (fun g : Fin (n + 1) → K => g 0) hpq
    have htail : p.2 = q.2 := by
      ext k
      simpa using congrArg (fun g : Fin (n + 1) → K => g k.succ) hpq
    exact Prod.ext h0 htail
  have hfilt :
      (grid A).filter (fun x => MvPolynomial.eval x f = 0) =
        ((A 0 ×ˢ grid A').filter (fun p : K × (Fin n → K) =>
            MvPolynomial.eval ((Fin.cons p.1 p.2 : Fin (n + 1) → K)) f = 0)).image
          (fun p : K × (Fin n → K) => (Fin.cons p.1 p.2 : Fin (n + 1) → K)) := by
    rw [grid_succ_bijection A]
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hfx⟩
      exact ⟨p, ⟨hp, hfx⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hfx⟩, rfl⟩
      exact ⟨⟨p, hp, rfl⟩, hfx⟩
  rw [hfilt, Finset.card_image_of_injective _ hinj]
  have hbi :
      ((A 0 ×ˢ grid A').filter (fun p : K × (Fin n → K) =>
          MvPolynomial.eval ((Fin.cons p.1 p.2 : Fin (n + 1) → K)) f = 0)) =
        (grid A').biUnion (fun a' =>
          ((A 0).filter fun s => MvPolynomial.eval (Fin.cons s a') f = 0).image (fun s => (s, a'))) := by
    ext ⟨s, a'⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hs, ha'⟩, hf0⟩
      exact ⟨a', ha', s, ⟨hs, hf0⟩, rfl, rfl⟩
    · rintro ⟨b', hb', t, ⟨ht, hf0⟩, rfl, rfl⟩
      exact ⟨⟨ht, hb'⟩, hf0⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.card_image_of_injective]
    intro s₁ s₂ h
    exact (Prod.mk.inj h).1
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨s₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨s₂, _, hEq⟩
    exact hne (Prod.mk.inj hEq).2.symm

private lemma leadingCoeff_totalDegree_add_natDegree_le {K : Type*} [CommRing K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) (hf : f ≠ 0) :
    (MvPolynomial.finSuccEquiv K n f).leadingCoeff.totalDegree +
      (MvPolynomial.finSuccEquiv K n f).natDegree ≤ f.totalDegree := by
  let P := MvPolynomial.finSuccEquiv K n f
  have hP0 : P ≠ 0 := by
    intro h0
    exact hf ((MvPolynomial.finSuccEquiv K n).injective (by simpa [P] using h0))
  have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hsupp : P.leadingCoeff.support.Nonempty := MvPolynomial.support_nonempty.mpr hlc0
  have hall : ∀ m' ∈ P.leadingCoeff.support, m'.sum (fun _ e => e) + P.natDegree ≤ f.totalDegree := by
    intro m' hm'
    have hcoeff : f.coeff (Finsupp.cons P.natDegree m') ≠ 0 := by
      rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
      exact MvPolynomial.mem_support_iff.mp hm'
    have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
    have hsum : (Finsupp.cons P.natDegree m').sum (fun _ e => e) = m'.sum (fun _ e => e) + P.natDegree := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
        Fin.sum_univ_succ, add_comm]
      simp
    omega
  rcases hsupp with ⟨m₀, hm₀⟩
  have hk_le : P.natDegree ≤ f.totalDegree := by have := hall m₀ hm₀; omega
  have htd : P.leadingCoeff.totalDegree ≤ f.totalDegree - P.natDegree := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m' hm' => ?_
    have := hall m' hm'
    omega
  dsimp only [P] at hk_le htd
  omega

private lemma zeroCount_mul_bound_aux {K : Type*} [Field K] :
    ∀ {n : ℕ} (m : ℕ) (A : Fin n → Finset K) (_hm : ∀ i, m ≤ (A i).card)
      (f : MvPolynomial (Fin n) K) (_hf : f ≠ 0),
      m * zeroCount A f ≤ f.totalDegree * gridCard A
  | 0, m, A, _, f, hf => by
    have hz : zeroCount A f = 0 := by
      unfold zeroCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      rw [MvPolynomial.eq_C_of_isEmpty f, MvPolynomial.eval_C]
      intro hc0
      apply hf
      rw [MvPolynomial.eq_C_of_isEmpty f, hc0, map_zero]
    rw [hz, mul_zero]
    exact Nat.zero_le _
  | n + 1, m, A, hm, f, hf => by
    let A' : Fin n → Finset K := fun i => A i.succ
    let P := MvPolynomial.finSuccEquiv K n f
    let c : MvPolynomial (Fin n) K := P.leadingCoeff
    let k : ℕ := P.natDegree
    have hP0 : P ≠ 0 := by
      intro h0
      exact hf ((MvPolynomial.finSuccEquiv K n).injective (by simpa [P] using h0))
    have hc0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hdeg_split : c.totalDegree + k ≤ f.totalDegree :=
      leadingCoeff_totalDegree_add_natDegree_le f hf
    have hsum_bound :
        zeroCount A f ≤ (A 0).card * zeroCount A' c + k * gridCard A' := by
      rw [zeroCount_succ_eq_sum A f]
      have hterm :
          ∀ a' ∈ grid A',
            ((A 0).filter fun s => MvPolynomial.eval (Fin.cons s a') f = 0).card ≤
              (if MvPolynomial.eval a' c = 0 then (A 0).card else 0) + k := by
        intro a' _
        by_cases hca : MvPolynomial.eval a' c = 0
        · simp only [hca, ↓reduceIte]
          exact le_trans (Finset.card_filter_le _ _) (Nat.le_add_right _ _)
        · simp only [hca, ↓reduceIte, zero_add]
          let u : Polynomial K := P.map (MvPolynomial.eval a')
          have huk_ne : u.coeff k ≠ 0 := by
            dsimp only [u]
            rw [Polynomial.coeff_map]
            exact hca
          have hu0 : u ≠ 0 := by
            intro h0
            rw [h0, Polynomial.coeff_zero] at huk_ne
            exact huk_ne rfl
          have hsub :
              ((A 0).filter fun s => MvPolynomial.eval (Fin.cons s a') f = 0).val ⊆ u.roots := by
            intro s hs
            have hsmem := Finset.mem_filter.mp hs
            rw [Polynomial.mem_roots hu0, Polynomial.IsRoot.def]
            have heval : u.eval s = MvPolynomial.eval (Fin.cons s a') f := by
              dsimp only [u, P]
              rw [← MvPolynomial.eval_eq_eval_mv_eval']
            rw [heval]
            exact hsmem.2
          have hcard_le :
              ((A 0).filter fun s => MvPolynomial.eval (Fin.cons s a') f = 0).card ≤ u.natDegree := by
            calc ((A 0).filter fun s => MvPolynomial.eval (Fin.cons s a') f = 0).card
                = Multiset.card ((A 0).filter fun s => MvPolynomial.eval (Fin.cons s a') f = 0).val := rfl
              _ ≤ Multiset.card u.roots :=
                  Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
              _ ≤ u.natDegree := u.card_roots'
          have hu_deg : u.natDegree ≤ k := Polynomial.natDegree_map_le
          exact le_trans hcard_le hu_deg
      calc ∑ a' ∈ grid A', ((A 0).filter fun s => MvPolynomial.eval (Fin.cons s a') f = 0).card
          ≤ ∑ a' ∈ grid A', ((if MvPolynomial.eval a' c = 0 then (A 0).card else 0) + k) :=
            Finset.sum_le_sum hterm
        _ = (∑ a' ∈ grid A', if MvPolynomial.eval a' c = 0 then (A 0).card else 0) +
              ∑ _ ∈ grid A', k := Finset.sum_add_distrib
        _ = (A 0).card * zeroCount A' c + k * gridCard A' := by
            congr 1
            · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
              rfl
            · rw [Finset.sum_const, smul_eq_mul, mul_comm]
              rfl
    have hIH : m * zeroCount A' c ≤ c.totalDegree * gridCard A' :=
      zeroCount_mul_bound_aux m A' (fun i => hm i.succ) c hc0
    have hm0 : m ≤ (A 0).card := hm 0
    have h1 : m * ((A 0).card * zeroCount A' c) ≤ (A 0).card * (c.totalDegree * gridCard A') := by
      calc m * ((A 0).card * zeroCount A' c)
          = (A 0).card * (m * zeroCount A' c) := by ring
        _ ≤ (A 0).card * (c.totalDegree * gridCard A') := Nat.mul_le_mul_left _ hIH
    have h2 : m * (k * gridCard A') ≤ (A 0).card * (k * gridCard A') :=
      Nat.mul_le_mul_right _ hm0
    calc m * zeroCount A f
        ≤ m * ((A 0).card * zeroCount A' c + k * gridCard A') := Nat.mul_le_mul_left _ hsum_bound
      _ = m * ((A 0).card * zeroCount A' c) + m * (k * gridCard A') := Nat.mul_add _ _ _
      _ ≤ (A 0).card * (c.totalDegree * gridCard A') + (A 0).card * (k * gridCard A') :=
          Nat.add_le_add h1 h2
      _ = (c.totalDegree + k) * ((A 0).card * gridCard A') := by ring
      _ = (c.totalDegree + k) * gridCard A := by rw [gridCard_succ A]
      _ ≤ f.totalDegree * gridCard A := Nat.mul_le_mul_right _ hdeg_split

theorem zeroCount_bound {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (A : Fin n → Finset K) (_hA : ∀ i, (A i).Nonempty)
    (f : MvPolynomial (Fin n) K) (_hf : f ≠ 0) :
    minSide A hn * zeroCount A f ≤ f.totalDegree * gridCard A :=
  zeroCount_mul_bound_aux (minSide A hn) A
    (fun i => Finset.inf'_le (fun j => (A j).card) (Finset.mem_univ i)) f _hf

theorem no_full_grid_zero {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (A : Fin n → Finset K) (_hA : ∀ i, (A i).Nonempty)
    (f : MvPolynomial (Fin n) K) (_hf : f ≠ 0)
    (hdeg : f.totalDegree < minSide A hn) :
    ∃ x ∈ grid A, MvPolynomial.eval x f ≠ 0 := by
  have hgrid : (grid A).Nonempty := by
    let a : Fin n → K := fun i => Classical.choose (_hA i)
    refine ⟨a, ?_⟩
    unfold grid
    exact Finset.mem_map.mpr
      ⟨fun i _ => a i, Finset.mem_pi.mpr fun i _ => Classical.choose_spec (_hA i), rfl⟩
  have hN : 0 < gridCard A := Finset.card_pos.mpr hgrid
  by_contra h
  have hall : ∀ x ∈ grid A, MvPolynomial.eval x f = 0 := by
    intro x hx
    by_contra hx'
    exact h ⟨x, hx, hx'⟩
  have hz : zeroCount A f = gridCard A := by
    unfold zeroCount gridCard
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun hx => ⟨hx, hall x hx⟩⟩
  have hb := zeroCount_bound hn A _hA f _hf
  rw [hz] at hb
  exact (Nat.not_le_of_gt hdeg) (Nat.le_of_mul_le_mul_right hb hN)

theorem product_zero_control {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (A : Fin n → Finset K) (_hA : ∀ i, (A i).Nonempty)
    (f g : MvPolynomial (Fin n) K) (_hf : f ≠ 0) (_hg : g ≠ 0) :
    zeroCount A (f * g) =
        zeroCount A f + zeroCount A g - jointZeroCount A f g ∧
      (f * g).totalDegree = f.totalDegree + g.totalDegree ∧
      minSide A hn * zeroCount A (f * g) ≤
        (f * g).totalDegree * gridCard A := by
  refine ⟨zeroCount_mul A f g, totalDegree_mul_eq f g _hf _hg, ?_⟩
  exact zeroCount_bound hn A _hA (f * g) (mul_ne_zero _hf _hg)

private lemma linearFactor_spec {K : Type*} [Field K] {n : ℕ}
    (i : Fin n) (a : K) :
    ((MvPolynomial.X i : MvPolynomial (Fin n) K) - MvPolynomial.C a) ≠ 0 ∧
      ((MvPolynomial.X i : MvPolynomial (Fin n) K) - MvPolynomial.C a).totalDegree = 1 := by
  have he0 : Finsupp.single i (1 : ℕ) ≠ 0 := by
    intro h
    have hi := congrArg (fun d : Fin n →₀ ℕ => d i) h
    simp at hi
  have hXsingle :
      (MvPolynomial.X i : MvPolynomial (Fin n) K).coeff
        (Finsupp.single i 1) = 1 := by
    rw [MvPolynomial.coeff_X]
    simp
  have hCsingle :
      (MvPolynomial.C a : MvPolynomial (Fin n) K).coeff
        (Finsupp.single i 1) = 0 :=
    MvPolynomial.coeff_C_of_ne_zero he0 a
  have hcoeff :
      ((MvPolynomial.X i : MvPolynomial (Fin n) K) -
        MvPolynomial.C a).coeff (Finsupp.single i 1) ≠ 0 := by
    rw [MvPolynomial.coeff_sub, hXsingle, hCsingle, sub_zero]
    exact one_ne_zero
  refine ⟨?_, ?_⟩
  · intro h
    apply hcoeff
    rw [h]
    simp
  · have hsupp :
        ∀ d ∈ ((MvPolynomial.X i : MvPolynomial (Fin n) K) -
          MvPolynomial.C a).support,
          d = Finsupp.single i 1 ∨ d = 0 := by
      intro d hd
      have hdcoeff :
          ((MvPolynomial.X i : MvPolynomial (Fin n) K) -
            MvPolynomial.C a).coeff d ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hd
      by_cases hd0 : d = 0
      · exact Or.inr hd0
      · by_cases hde : d = Finsupp.single i 1
        · exact Or.inl hde
        · exfalso
          have hX :
              (MvPolynomial.X i : MvPolynomial (Fin n) K).coeff d = 0 := by
            rw [MvPolynomial.coeff_X]
            split_ifs with h
            · exact False.elim (hde (by cases h; rfl))
            · rfl
          have hC :
              (MvPolynomial.C a : MvPolynomial (Fin n) K).coeff d = 0 :=
            MvPolynomial.coeff_C_of_ne_zero hd0 a
          apply hdcoeff
          rw [MvPolynomial.coeff_sub, hX, hC, sub_self]
    unfold MvPolynomial.totalDegree
    apply le_antisymm
    · apply Finset.sup_le
      intro d hd
      rcases hsupp d hd with rfl | rfl
      · simp
      · simp
    · have hmem :
          Finsupp.single i 1 ∈
            ((MvPolynomial.X i : MvPolynomial (Fin n) K) -
              MvPolynomial.C a).support :=
        MvPolynomial.mem_support_iff.mpr hcoeff
      have hle :=
        Finset.le_sup
          (f := fun d : Fin n →₀ ℕ => d.sum fun _ e => e) hmem
      simpa using hle

private lemma coordinateFactor_spec {K : Type*} [Field K] {n : ℕ}
    (i : Fin n) (S : Finset K) :
    coordinateFactor i S ≠ 0 ∧
      (coordinateFactor i S).totalDegree = S.card := by
  induction S using Finset.induction_on with
  | empty =>
      simp [coordinateFactor]
  | @insert a S ha ih =>
      have hfac := linearFactor_spec i a
      have hprod :
          coordinateFactor i (insert a S) =
            ((MvPolynomial.X i : MvPolynomial (Fin n) K) - MvPolynomial.C a) *
              coordinateFactor i S := by
        simp only [coordinateFactor, Finset.prod_insert ha]
      rw [hprod]
      refine ⟨mul_ne_zero hfac.1 ih.1, ?_⟩
      rw [MvPolynomial.totalDegree_mul_of_isDomain hfac.1 ih.1, hfac.2, ih.2,
        Finset.card_insert_of_notMem ha]
      omega

private lemma mem_grid {K : Type*} {n : ℕ}
    (A : Fin n → Finset K) (x : Fin n → K) :
    x ∈ grid A ↔ ∀ i, x i ∈ A i := by
  unfold grid
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨f, hf, rfl⟩
    intro i
    exact Finset.mem_pi.mp hf i (Finset.mem_univ i)
  · intro hx
    refine Finset.mem_map.mpr ⟨fun i _ => x i, Finset.mem_pi.mpr ?_, rfl⟩
    intro i _
    exact hx i

private lemma eval_coordinateFactor {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → K) (i : Fin n) (S : Finset K) :
    MvPolynomial.eval x (coordinateFactor i S) = ∏ a ∈ S, (x i - a) := by
  simp only [coordinateFactor, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]

private lemma eval_coordinateFactor_eq_zero {K : Type*} [Field K] {n : ℕ}
    (x : Fin n → K) (i : Fin n) (S : Finset K) :
    MvPolynomial.eval x (coordinateFactor i S) = 0 ↔ x i ∈ S := by
  rw [eval_coordinateFactor, Finset.prod_eq_zero_iff]
  simp only [sub_eq_zero]
  constructor
  · rintro ⟨a, ha, h⟩
    simpa only [h] using ha
  · intro hx
    exact ⟨x i, hx, rfl⟩

private lemma coordinateFactor_zero_filter {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Finset K) (i : Fin n) (S : Finset K) (hS : S ⊆ A i) :
    (grid A).filter
        (fun x => MvPolynomial.eval x (coordinateFactor i S) = 0) =
      grid (Function.update A i S) := by
  ext x
  rw [Finset.mem_filter, mem_grid, eval_coordinateFactor_eq_zero, mem_grid]
  constructor
  · rintro ⟨hx, hxi⟩ j
    by_cases hji : j = i
    · subst hji
      simpa only [Function.update_self] using hxi
    · simpa only [Function.update_of_ne hji] using hx j
  · intro hx
    have hxi : x i ∈ S := by
      simpa only [Function.update_self] using hx i
    refine ⟨fun j => ?_, hxi⟩
    by_cases hji : j = i
    · subst hji
      exact hS hxi
    · simpa only [Function.update_of_ne hji] using hx j

private lemma zeroCount_coordinateFactor {K : Type*} [Field K] {n : ℕ}
    (A : Fin n → Finset K) (i : Fin n) (S : Finset K) (hS : S ⊆ A i) :
    zeroCount A (coordinateFactor i S) = gridCard (Function.update A i S) := by
  unfold zeroCount
  rw [coordinateFactor_zero_filter A i S hS]
  rfl

private lemma gridCard_update {K : Type*} {n : ℕ}
    (A : Fin n → Finset K) (i : Fin n) (S : Finset K) :
    gridCard (Function.update A i S) =
      S.card * ∏ j ∈ Finset.univ.erase i, (A j).card := by
  unfold gridCard grid
  rw [Finset.card_map, Finset.card_pi]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => (Function.update A i S j).card) (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hprod :
      (∏ j ∈ Finset.univ.erase i, (Function.update A i S j).card) =
        ∏ j ∈ Finset.univ.erase i, (A j).card := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]

private lemma mul_sub_one_mul_div {m : ℕ} (hm : 0 < m) (p : ℕ) :
    (m - 1) * (m * p) / m = (m - 1) * p := by
  rw [← Nat.mul_assoc, Nat.mul_comm (m - 1) m, Nat.mul_assoc]
  exact Nat.mul_div_cancel_left _ hm

theorem coordinate_factor_sharp {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (A : Fin n → Finset K) (_hA : ∀ i, (A i).Nonempty)
    (i : Fin n) (_hmin : (A i).card = minSide A hn)
    (a₀ : K) (_ha₀ : a₀ ∈ A i) :
    let f := coordinateFactor i ((A i).erase a₀)
    let g := coordinateFactor i (A i)
    f ≠ 0 ∧
      g ≠ 0 ∧
      f.totalDegree = minSide A hn - 1 ∧
      zeroCount A f =
        (minSide A hn - 1) * gridCard A / minSide A hn ∧
      minSide A hn * zeroCount A f = f.totalDegree * gridCard A ∧
      g.totalDegree = minSide A hn ∧
      zeroCount A g = gridCard A ∧
      minSide A hn * zeroCount A g = g.totalDegree * gridCard A := by
  dsimp only
  let P : ℕ := ∏ j ∈ Finset.univ.erase i, (A j).card
  have hspec_f := coordinateFactor_spec i ((A i).erase a₀)
  have hspec_g := coordinateFactor_spec i (A i)
  have hcardS : ((A i).erase a₀).card = minSide A hn - 1 := by
    rw [Finset.card_erase_of_mem _ha₀, _hmin]
  have hm : 0 < minSide A hn := by
    rw [← _hmin]
    exact Finset.card_pos.mpr (_hA i)
  have hZf :
      zeroCount A (coordinateFactor i ((A i).erase a₀)) =
        (minSide A hn - 1) * P := by
    rw [zeroCount_coordinateFactor A i ((A i).erase a₀)
      (Finset.erase_subset a₀ (A i))]
    rw [gridCard_update, hcardS]
  have hupd : Function.update A i (A i) = A := by
    funext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hji]
  have hZg : zeroCount A (coordinateFactor i (A i)) = gridCard A := by
    rw [zeroCount_coordinateFactor A i (A i) Finset.Subset.rfl, hupd]
  have hdegf :
      (coordinateFactor i ((A i).erase a₀)).totalDegree = minSide A hn - 1 :=
    hspec_f.2.trans hcardS
  have hdegg : (coordinateFactor i (A i)).totalDegree = minSide A hn :=
    hspec_g.2.trans _hmin
  have hN : gridCard A = minSide A hn * P := by
    have h := gridCard_update A i (A i)
    rw [hupd, _hmin] at h
    exact h
  refine ⟨hspec_f.1, hspec_g.1, hdegf, ?_, ?_, hdegg, hZg, ?_⟩
  · rw [hZf, hN]
    exact (mul_sub_one_mul_div hm P).symm
  · rw [hZf, hdegf, hN]
    ring
  · rw [hZg, hdegg]

end TLMC.DeMilloLipton

end Solution
