module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.AddAut
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open scoped commutatorElement

/-!
# Disproof of Conjecture 00000008664 (Polynomial Subgroup Growth vs Virtual Nilpotency)

Conjecture 00000008664 defines subgroup growth as the count `a_n(G)` of subgroups of index `n`
and asserts:
  "`a_n` has polynomial growth if and only if `G` is virtually nilpotent."

This conflates Gromov's theorem (polynomial *word* growth ↔ virtually nilpotent) with the
Lubotzky–Mann–Segal theorem (polynomial *subgroup* growth ↔ virtually solvable of finite rank).

We give an explicit, elementary, completely self-contained counterexample:
  `CatGroup = ℤ² ⋊_φ ℤ`, where `φ = [[2, 1], [1, 1]] ∈ SL₂(ℤ)` (Arnold's cat map).

We prove in Lean 4 (using Mathlib's actual `Group`, `Group.FG`, `Subgroup.index`,
`Group.IsNilpotent`, and `Subgroup.lowerCentralSeries`):
1. `CatGroup` is finitely generated (`Group.FG CatGroup`) and torsion-free.
2. For every `n ≥ 1`, the type `{ H : Subgroup CatGroup // H.index = n }` is finite and
   its cardinality satisfies `a_n(CatGroup) ≤ n^6` (and cumulative `∑_{k=1}^n a_k(CatGroup) ≤ n^7`),
   so `CatGroup` has polynomial subgroup growth (in both point-wise and cumulative senses).
3. `CatGroup` is **not** virtually nilpotent: for every finite-index subgroup `H ≤ CatGroup`,
   iterated commutators `[t^k, [..., [t^k, e₁^m]...]]` stay nonzero forever because
   `det(φ^k - I) = 2 - tr(φ^k) ≤ -1 ≠ 0`, so `H.lowerCentralSeries r ≠ ⊥` for all `r : ℕ`.
-/

namespace Solution

/-! ### 1. General Definitions (Subgroup Growth and Virtual Nilpotency) -/

/-- The subgroup growth sequence `a_n(G)`: the number of subgroups of `G` of exact index `n`. -/
noncomputable def subgroupGrowth (G : Type*) [Group G] (n : ℕ) : ℕ :=
  Nat.card { H : Subgroup G // H.index = n }

/-- Pointwise polynomial subgroup growth: for every `n ≥ 1`, there are finitely many subgroups
of index `n` and `a_n(G) ≤ C * n^d` for fixed constants `C, d : ℕ`. -/
def HasPolynomialSubgroupGrowth (G : Type*) [Group G] : Prop :=
  (∀ n : ℕ, 1 ≤ n → Finite { H : Subgroup G // H.index = n }) ∧
  ∃ C d : ℕ, ∀ n : ℕ, 1 ≤ n → subgroupGrowth G n ≤ C * n ^ d

/-- Cumulative polynomial subgroup growth: `s_n(G) = ∑_{k=1}^n a_k(G) ≤ C * n^d`. -/
def HasPolynomialCumulativeSubgroupGrowth (G : Type*) [Group G] : Prop :=
  (∀ n : ℕ, 1 ≤ n → Finite { H : Subgroup G // H.index = n }) ∧
  ∃ C d : ℕ, ∀ n : ℕ, 1 ≤ n →
    (Finset.Icc 1 n).sum (fun k => subgroupGrowth G k) ≤ C * n ^ d

/-- A group `G` is virtually nilpotent iff it has a finite-index nilpotent subgroup. -/
def IsVirtuallyNilpotent (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-! ### 2. The Counterexample Group `CatGroup = ℤ² ⋊_φ ℤ` -/

/-- Arnold's cat automorphism `φ(x, y) = (2x + y, x + y)` on `ℤ × ℤ`, with inverse
`φ⁻¹(x, y) = (x - y, -x + 2y)`. -/
def phiAut : AddAut (ℤ × ℤ) where
  toFun v := (2 * v.1 + v.2, v.1 + v.2)
  invFun v := (v.1 - v.2, -v.1 + 2 * v.2)
  left_inv := by rintro ⟨x, y⟩; ext <;> dsimp <;> ring
  right_inv := by rintro ⟨x, y⟩; ext <;> dsimp <;> ring
  map_add' := by rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩; ext <;> dsimp <;> ring

/-- Elements of `CatGroup = ℤ² ⋊_φ ℤ` are pairs `(v, k) ∈ (ℤ × ℤ) × ℤ` with group law
`(v₁, k₁) * (v₂, k₂) = (v₁ + φ^{k₁}(v₂), k₁ + k₂)`.
In Mathlib v4.36.0 `AddAut` carries an `AddGroup` structure, so the `k`-th iterate `φ^k`
is written `k • phiAut`. -/
@[ext]
structure CatGroup where
  vec : ℤ × ℤ
  exp : ℤ
  deriving DecidableEq

instance : One CatGroup where
  one := ⟨(0, 0), 0⟩

instance : Mul CatGroup where
  mul g h := ⟨g.vec + (g.exp • phiAut) h.vec, g.exp + h.exp⟩

instance : Inv CatGroup where
  inv g := ⟨-((-g.exp • phiAut) g.vec), -g.exp⟩

@[simp] private theorem addAut_zero (f : AddAut (ℤ × ℤ)) : f (0, 0) = (0, 0) :=
  map_zero f

private theorem one_def : (1 : CatGroup) = ⟨(0, 0), 0⟩ := rfl
private theorem mul_def (g h : CatGroup) :
    g * h = ⟨g.vec + (g.exp • phiAut) h.vec, g.exp + h.exp⟩ := rfl
private theorem inv_def (g : CatGroup) :
    g⁻¹ = ⟨-((-g.exp • phiAut) g.vec), -g.exp⟩ := rfl

instance : Group CatGroup where
  mul_assoc a b c := by
    ext
    · simp only [mul_def, map_add, add_zsmul, AddAut.add_apply, Prod.fst_add, add_assoc]
    · simp only [mul_def, map_add, add_zsmul, AddAut.add_apply, Prod.snd_add, add_assoc]
    · simp only [mul_def, add_assoc]
  one_mul a := by
    ext <;> simp [one_def, mul_def]
  mul_one a := by
    ext <;> simp [one_def, mul_def]
  inv_mul_cancel a := by
    ext
    · simp only [one_def, mul_def, inv_def, Prod.fst_add, Prod.fst_neg]
      omega
    · simp only [one_def, mul_def, inv_def, Prod.snd_add, Prod.snd_neg]
      omega
    · simp [one_def, mul_def, inv_def]

/-- Standard generators of `CatGroup`. -/
def genE1 : CatGroup := ⟨(1, 0), 0⟩
def genE2 : CatGroup := ⟨(0, 1), 0⟩
def genT : CatGroup := ⟨(0, 0), 1⟩

/-- The normal subgroup elements `⟨v, 0⟩` multiply by vector addition. -/
theorem normal_mul (v w : ℤ × ℤ) :
    (⟨v, 0⟩ : CatGroup) * ⟨w, 0⟩ = ⟨v + w, 0⟩ := by
  ext <;> simp [mul_def]

theorem normal_mul_any (v w : ℤ × ℤ) (k : ℤ) :
    (⟨v, 0⟩ : CatGroup) * ⟨w, k⟩ = ⟨v + w, k⟩ := by
  ext <;> simp [mul_def]

theorem normal_inv (v : ℤ × ℤ) :
    (⟨v, 0⟩ : CatGroup)⁻¹ = ⟨-v, 0⟩ := by
  ext <;> simp [inv_def]

theorem normal_zpow (v : ℤ × ℤ) (m : ℤ) :
    (⟨v, 0⟩ : CatGroup) ^ m = ⟨(m * v.1, m * v.2), 0⟩ := by
  induction m using Int.induction_on with
  | zero => ext <;> simp [one_def]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, normal_mul]
    ext <;> dsimp <;> ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih, normal_inv, normal_mul]
    ext <;> dsimp <;> ring

theorem normal_pow (v : ℤ × ℤ) (n : ℕ) :
    (⟨v, 0⟩ : CatGroup) ^ n = ⟨((n : ℤ) * v.1, (n : ℤ) * v.2), 0⟩ := by
  simpa using normal_zpow v (n : ℤ)

theorem genT_zpow (k : ℤ) : genT ^ k = ⟨(0, 0), k⟩ := by
  induction k using Int.induction_on with
  | zero => ext <;> simp [one_def]
  | succ n ih =>
    rw [zpow_add, zpow_one, ih]
    ext <;> simp [genT, mul_def]
  | pred n ih =>
    rw [zpow_sub, zpow_one, ih]
    have hinv : genT⁻¹ = ⟨(0, 0), -1⟩ := by
      ext <;> simp [genT, inv_def]
    rw [hinv]
    ext
    · simp [mul_def]
    · simp [mul_def]
    · simp only [mul_def]; ring

theorem genT_pow (n : ℕ) : genT ^ n = ⟨(0, 0), (n : ℤ)⟩ := by
  simpa using genT_zpow (n : ℤ)

theorem exp_mul (g h : CatGroup) : (g * h).exp = g.exp + h.exp := rfl
theorem exp_inv (g : CatGroup) : g⁻¹.exp = -g.exp := rfl
theorem exp_one : (1 : CatGroup).exp = 0 := rfl

theorem exp_zpow (g : CatGroup) (m : ℤ) : (g ^ m).exp = m * g.exp := by
  induction m using Int.induction_on with
  | zero => simp [exp_one]
  | succ n ih =>
    rw [zpow_add, zpow_one, exp_mul, ih]
    ring
  | pred n ih =>
    rw [zpow_sub, zpow_one, exp_mul, exp_inv, ih]
    ring

theorem exp_pow (g : CatGroup) (n : ℕ) : (g ^ n).exp = (n : ℤ) * g.exp := by
  simpa using exp_zpow g (n : ℤ)

/-- `CatGroup` is finitely generated by `{genE1, genE2, genT}`. -/
private theorem zpow_mem_subsemigroup {S : Subsemigroup CatGroup} {x : CatGroup}
    (h1 : (1 : CatGroup) ∈ S) (hx : x ∈ S) (hxinv : x⁻¹ ∈ S) (m : ℤ) : x ^ m ∈ S := by
  induction m using Int.induction_on with
  | zero => simpa using h1
  | succ n ih => rw [zpow_add, zpow_one]; exact S.mul_mem ih hx
  | pred n ih => rw [zpow_sub, zpow_one]; exact S.mul_mem ih hxinv

theorem catGroup_fg : Group.FG CatGroup := by
  refine ⟨⟨{1, genE1, genE1⁻¹, genE2, genE2⁻¹, genT, genT⁻¹}, ?_⟩⟩
  rw [eq_top_iff]
  intro g _
  let S : Subsemigroup CatGroup :=
    Subsemigroup.closure (({1, genE1, genE1⁻¹, genE2, genE2⁻¹, genT, genT⁻¹} : Finset CatGroup) : Set CatGroup)
  have h0 : (1 : CatGroup) ∈ S := Subsemigroup.subset_closure (by simp)
  have h1 : genE1 ∈ S := Subsemigroup.subset_closure (by simp)
  have h1i : genE1⁻¹ ∈ S := Subsemigroup.subset_closure (by simp)
  have h2 : genE2 ∈ S := Subsemigroup.subset_closure (by simp)
  have h2i : genE2⁻¹ ∈ S := Subsemigroup.subset_closure (by simp)
  have h3 : genT ∈ S := Subsemigroup.subset_closure (by simp)
  have h3i : genT⁻¹ ∈ S := Subsemigroup.subset_closure (by simp)
  have heq : g = genE1 ^ g.vec.1 * genE2 ^ g.vec.2 * genT ^ g.exp := by
    rw [genE1, genE2, normal_zpow, normal_zpow, genT_zpow, normal_mul, normal_mul_any]
    ext <;> simp
  rw [heq]
  exact S.mul_mem
    (S.mul_mem (zpow_mem_subsemigroup h0 h1 h1i _) (zpow_mem_subsemigroup h0 h2 h2i _))
    (zpow_mem_subsemigroup h0 h3 h3i _)

/-- `CatGroup` is torsion-free. -/
theorem catGroup_torsion_free (g : CatGroup) (n : ℕ) (hn : 0 < n) (hg : g ^ n = 1) : g = 1 := by
  have hexp : g.exp = 0 := by
    have h := congrArg CatGroup.exp hg
    rw [exp_pow, exp_one] at h
    have hn' : (n : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp h).resolve_left hn'
  have hg' : g = ⟨g.vec, 0⟩ := by ext <;> simp [hexp]
  rw [hg', normal_pow] at hg
  have h1 := congrArg (fun x => x.vec.1) hg
  have h2 := congrArg (fun x => x.vec.2) hg
  simp only [one_def] at h1 h2
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hv1 : g.vec.1 = 0 := (mul_eq_zero.mp h1).resolve_left hn'
  have hv2 : g.vec.2 = 0 := (mul_eq_zero.mp h2).resolve_left hn'
  ext <;> simp [hv1, hv2, hexp, one_def]

/-! ### 3. Polynomial Subgroup Growth of `CatGroup` (`a_n(CatGroup) ≤ n^6`) -/

/-- Pigeonhole principle in any group: if `[G : H] = n` with `1 ≤ n`, then every element `g`
has a positive power `g^k ∈ H` with `1 ≤ k ≤ n`. -/
theorem exists_pow_mem_of_index_eq {G : Type*} [Group G] (H : Subgroup G) {n : ℕ}
    (hn : 1 ≤ n) (hidx : H.index = n) (g : G) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ g ^ k ∈ H := by
  have hne : H.index ≠ 0 := by omega
  have _ : H.FiniteIndex := Subgroup.finiteIndex_iff.mpr hne
  have _ : Finite (G ⧸ H) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hcard : Fintype.card (G ⧸ H) = n := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx]
  let f : Fin (n + 1) → G ⧸ H := fun i => ((g ^ (i : ℕ) : G) : G ⧸ H)
  have hlt : Fintype.card (G ⧸ H) < Fintype.card (Fin (n + 1)) := by
    rw [hcard, Fintype.card_fin]; omega
  rcases Fintype.exists_ne_map_eq_of_card_lt f hlt with ⟨i, j, hij, hfeq⟩
  have key : ∀ (u v : Fin (n + 1)), (u : ℕ) < (v : ℕ) →
      ((g ^ (u : ℕ) : G) : G ⧸ H) = ((g ^ (v : ℕ) : G) : G ⧸ H) →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ g ^ k ∈ H := by
    intro u v huv heq
    have hmem : (g ^ (u : ℕ))⁻¹ * g ^ (v : ℕ) ∈ H := QuotientGroup.eq.mp heq
    have hpow : (g ^ (u : ℕ))⁻¹ * g ^ (v : ℕ) = g ^ ((v : ℕ) - (u : ℕ)) := by
      have hsplit : (v : ℕ) = (u : ℕ) + ((v : ℕ) - (u : ℕ)) := by omega
      conv_lhs => rw [hsplit, pow_add, inv_mul_cancel_left]
    rw [hpow] at hmem
    exact ⟨(v : ℕ) - (u : ℕ), by omega, by omega, hmem⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · exact key i j hlt' hfeq
  · exact key j i hgt' hfeq.symm

/-- Canonical Hermite-normal-form + coset-representative tuple for a subgroup `H ≤ CatGroup`
of index `n ≥ 1`. -/
private structure SubTuple (n : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  q : ℕ
  rx : ℕ
  ry : ℕ
  ha1 : 1 ≤ a
  ha2 : a ≤ n
  hb : b < a
  hc1 : 1 ≤ c
  hc2 : c ≤ n
  hq1 : 1 ≤ q
  hq2 : q ≤ n
  hrx : rx < a
  hry : ry < c

private theorem exists_subTuple_spec (H : Subgroup CatGroup) {n : ℕ}
    (hn : 1 ≤ n) (hidx : H.index = n) :
    ∃ T : SubTuple n,
      (∀ x y : ℤ, (⟨(x, y), 0⟩ : CatGroup) ∈ H ↔
        (T.c : ℤ) ∣ y ∧ (T.a : ℤ) ∣ (x - (y / (T.c : ℤ)) * (T.b : ℤ))) ∧
      (∀ g : CatGroup, g ∈ H → (T.q : ℤ) ∣ g.exp) ∧
      (⟨((T.rx : ℤ), (T.ry : ℤ)), (T.q : ℤ)⟩ : CatGroup) ∈ H := by
  classical
  -- Step 1: smallest positive `a ≤ n` with `⟨(a, 0), 0⟩ ∈ H`
  have hexA : ∃ k : ℕ, 1 ≤ k ∧ (⟨((k : ℤ), 0), 0⟩ : CatGroup) ∈ H := by
    rcases exists_pow_mem_of_index_eq H hn hidx genE1 with ⟨k, hk1, _, hkH⟩
    rw [genE1, normal_pow] at hkH
    exact ⟨k, hk1, by simpa using hkH⟩
  let a : ℕ := Nat.find hexA
  have ha_spec : 1 ≤ a ∧ (⟨((a : ℤ), 0), 0⟩ : CatGroup) ∈ H := Nat.find_spec hexA
  have ha_le : a ≤ n := by
    rcases exists_pow_mem_of_index_eq H hn hidx genE1 with ⟨k, hk1, hkn, hkH⟩
    rw [genE1, normal_pow] at hkH
    have hmin : a ≤ k := Nat.find_min' hexA ⟨hk1, by simpa using hkH⟩
    omega
  have ha_div : ∀ x : ℤ, (⟨(x, 0), 0⟩ : CatGroup) ∈ H ↔ (a : ℤ) ∣ x := by
    intro x
    constructor
    · intro hx
      set r : ℤ := x % (a : ℤ)
      set m : ℤ := x / (a : ℤ)
      have ha_pos : (0 : ℤ) < (a : ℤ) := by omega
      have hr_nn : 0 ≤ r := Int.emod_nonneg x (by omega)
      have hr_lt : r < (a : ℤ) := Int.emod_lt_of_pos x ha_pos
      have hdiv_x : (a : ℤ) * m + r = x := Int.mul_ediv_add_emod x (a : ℤ)
      have hrem : (⟨(r, 0), 0⟩ : CatGroup) ∈ H := by
        have h1 : (⟨(x, 0), 0⟩ : CatGroup) * (⟨((a : ℤ), 0), 0⟩ : CatGroup) ^ (-m) ∈ H :=
          mul_mem hx (zpow_mem ha_spec.2 (-m))
        rw [normal_zpow, normal_mul] at h1
        have heq : (⟨(r, 0), 0⟩ : CatGroup) =
            ⟨(x, 0) + ((-m) * (a : ℤ), (-m) * 0), 0⟩ := by
          ext <;> dsimp <;> linarith
        rwa [heq]
      have hr0 : r = 0 := by
        by_contra hne
        have hr_pos : 1 ≤ r.toNat := by omega
        have hr_lt_a : r.toNat < a := by omega
        have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
        have hmem' : (⟨((r.toNat : ℤ), 0), 0⟩ : CatGroup) ∈ H := by rwa [hcast]
        exact Nat.find_min hexA hr_lt_a ⟨hr_pos, hmem'⟩
      exact Int.dvd_of_emod_eq_zero hr0
    · rintro ⟨m, rfl⟩
      have h1 : (⟨((a : ℤ), 0), 0⟩ : CatGroup) ^ m ∈ H := zpow_mem ha_spec.2 m
      rw [normal_zpow] at h1
      have heq : (⟨((a : ℤ) * m, 0), 0⟩ : CatGroup) = ⟨(m * (a : ℤ), m * 0), 0⟩ := by
        ext <;> dsimp <;> ring
      rwa [heq]
  -- Step 2: smallest positive `c ≤ n` with `∃ x, ⟨(x, c), 0⟩ ∈ H`
  have hexC : ∃ k : ℕ, 1 ≤ k ∧ ∃ x : ℤ, (⟨(x, (k : ℤ)), 0⟩ : CatGroup) ∈ H := by
    rcases exists_pow_mem_of_index_eq H hn hidx genE2 with ⟨k, hk1, _, hkH⟩
    rw [genE2, normal_pow] at hkH
    exact ⟨k, hk1, 0, by simpa using hkH⟩
  let c : ℕ := Nat.find hexC
  have hc_spec : 1 ≤ c ∧ ∃ x : ℤ, (⟨(x, (c : ℤ)), 0⟩ : CatGroup) ∈ H := Nat.find_spec hexC
  have hc_le : c ≤ n := by
    rcases exists_pow_mem_of_index_eq H hn hidx genE2 with ⟨k, hk1, hkn, hkH⟩
    rw [genE2, normal_pow] at hkH
    have hmin : c ≤ k := Nat.find_min' hexC ⟨hk1, 0, by simpa using hkH⟩
    omega
  rcases hc_spec.2 with ⟨x₀, hx₀⟩
  let b : ℕ := (x₀ % (a : ℤ)).toNat
  have hb_lt : b < a := by
    have h1 : 0 ≤ x₀ % (a : ℤ) := Int.emod_nonneg x₀ (by omega)
    have h2 : x₀ % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos x₀ (by omega)
    omega
  have hbc_mem : (⟨((b : ℤ), (c : ℤ)), 0⟩ : CatGroup) ∈ H := by
    have hb_eq : (b : ℤ) = x₀ % (a : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x₀ (by omega))
    have hdiv_x₀ : (a : ℤ) * (x₀ / (a : ℤ)) + x₀ % (a : ℤ) = x₀ :=
      Int.mul_ediv_add_emod x₀ (a : ℤ)
    have h1 : (⟨(x₀, (c : ℤ)), 0⟩ : CatGroup) * (⟨((a : ℤ), 0), 0⟩ : CatGroup) ^ (-(x₀ / (a : ℤ))) ∈ H :=
      mul_mem hx₀ (zpow_mem ha_spec.2 _)
    rw [normal_zpow, normal_mul] at h1
    have heq : (⟨((b : ℤ), (c : ℤ)), 0⟩ : CatGroup) =
        ⟨(x₀, (c : ℤ)) + (-(x₀ / (a : ℤ)) * (a : ℤ), -(x₀ / (a : ℤ)) * 0), 0⟩ := by
      ext <;> dsimp <;> linarith
    rwa [heq]
  have hnormal_iff : ∀ x y : ℤ, (⟨(x, y), 0⟩ : CatGroup) ∈ H ↔
      (c : ℤ) ∣ y ∧ (a : ℤ) ∣ (x - (y / (c : ℤ)) * (b : ℤ)) := by
    intro x y
    constructor
    · intro hxy
      set r : ℤ := y % (c : ℤ)
      set m : ℤ := y / (c : ℤ)
      have hc_pos : (0 : ℤ) < (c : ℤ) := by omega
      have hr_nn : 0 ≤ r := Int.emod_nonneg y (by omega)
      have hr_lt : r < (c : ℤ) := Int.emod_lt_of_pos y hc_pos
      have hdiv_y : (c : ℤ) * m + r = y := Int.mul_ediv_add_emod y (c : ℤ)
      have h1 : (⟨(x, y), 0⟩ : CatGroup) * (⟨((b : ℤ), (c : ℤ)), 0⟩ : CatGroup) ^ (-m) ∈ H :=
        mul_mem hxy (zpow_mem hbc_mem (-m))
      rw [normal_zpow, normal_mul] at h1
      have hrem : (⟨(x - m * (b : ℤ), r), 0⟩ : CatGroup) ∈ H := by
        have heq : (⟨(x - m * (b : ℤ), r), 0⟩ : CatGroup) =
            ⟨(x, y) + ((-m) * (b : ℤ), (-m) * (c : ℤ)), 0⟩ := by
          ext <;> dsimp <;> linarith
        rwa [heq]
      have hr0 : r = 0 := by
        by_contra hne
        have hr_pos : 1 ≤ r.toNat := by omega
        have hr_lt_c : r.toNat < c := by omega
        have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
        exact Nat.find_min hexC hr_lt_c ⟨hr_pos, x - m * (b : ℤ), by rwa [hcast]⟩
      rw [hr0] at hrem
      exact ⟨Int.dvd_of_emod_eq_zero hr0, (ha_div _).mp hrem⟩
    · rintro ⟨hdvd_y, hdvd_x⟩
      set m : ℤ := y / (c : ℤ)
      have hmy : m * (c : ℤ) = y := by
        rcases hdvd_y with ⟨k, rfl⟩
        have hc_ne : (c : ℤ) ≠ 0 := by omega
        simp [m, Int.mul_ediv_cancel_left k hc_ne, mul_comm]
      have hpart1 : (⟨(x - m * (b : ℤ), 0), 0⟩ : CatGroup) ∈ H := (ha_div _).mpr hdvd_x
      have hpart2 : (⟨((b : ℤ), (c : ℤ)), 0⟩ : CatGroup) ^ m ∈ H := zpow_mem hbc_mem m
      have hprod := mul_mem hpart1 hpart2
      rw [normal_zpow, normal_mul] at hprod
      have heq : (⟨(x, y), 0⟩ : CatGroup) =
          ⟨(x - m * (b : ℤ), 0) + (m * (b : ℤ), m * (c : ℤ)), 0⟩ := by
        ext <;> dsimp <;> linarith
      rwa [heq]
  -- Step 3: smallest positive `q ≤ n` with `∃ v, ⟨v, q⟩ ∈ H`
  have hexQ : ∃ k : ℕ, 1 ≤ k ∧ ∃ v : ℤ × ℤ, (⟨v, (k : ℤ)⟩ : CatGroup) ∈ H := by
    rcases exists_pow_mem_of_index_eq H hn hidx genT with ⟨k, hk1, _, hkH⟩
    rw [genT_pow] at hkH
    exact ⟨k, hk1, (0, 0), hkH⟩
  let q : ℕ := Nat.find hexQ
  have hq_spec : 1 ≤ q ∧ ∃ v : ℤ × ℤ, (⟨v, (q : ℤ)⟩ : CatGroup) ∈ H := Nat.find_spec hexQ
  have hq_le : q ≤ n := by
    rcases exists_pow_mem_of_index_eq H hn hidx genT with ⟨k, hk1, hkn, hkH⟩
    rw [genT_pow] at hkH
    have hmin : q ≤ k := Nat.find_min' hexQ ⟨hk1, (0, 0), hkH⟩
    omega
  rcases hq_spec.2 with ⟨⟨vx, vy⟩, hvq⟩
  have hq_div : ∀ g : CatGroup, g ∈ H → (q : ℤ) ∣ g.exp := by
    intro g hg
    set r : ℤ := g.exp % (q : ℤ)
    set m : ℤ := g.exp / (q : ℤ)
    have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
    have hr_nn : 0 ≤ r := Int.emod_nonneg g.exp (by omega)
    have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos g.exp hq_pos
    have hdiv_g : (q : ℤ) * m + r = g.exp := Int.mul_ediv_add_emod g.exp (q : ℤ)
    let h' : CatGroup := g * (⟨(vx, vy), (q : ℤ)⟩ : CatGroup) ^ (-m)
    have hh' : h' ∈ H := mul_mem hg (zpow_mem hvq (-m))
    have hexp' : h'.exp = r := by
      simp only [h', exp_mul, exp_zpow]
      linarith
    have hr0 : r = 0 := by
      by_contra hne
      have hr_pos : 1 ≤ r.toNat := by omega
      have hr_lt_q : r.toNat < q := by omega
      have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
      have hmem' : (⟨h'.vec, (r.toNat : ℤ)⟩ : CatGroup) ∈ H := by
        have heq : (⟨h'.vec, (r.toNat : ℤ)⟩ : CatGroup) = h' := by ext <;> simp [hcast, hexp']
        rwa [heq]
      exact Nat.find_min hexQ hr_lt_q ⟨hr_pos, h'.vec, hmem'⟩
    exact Int.dvd_of_emod_eq_zero hr0
  -- Reduce `(vx, vy)` modulo `K` using left-multiplication by normal elements of `H`
  set my : ℤ := vy / (c : ℤ)
  let ry : ℕ := (vy % (c : ℤ)).toNat
  have hry_lt : ry < c := by
    have h1 : 0 ≤ vy % (c : ℤ) := Int.emod_nonneg vy (by omega)
    have h2 : vy % (c : ℤ) < (c : ℤ) := Int.emod_lt_of_pos vy (by omega)
    omega
  set vx' : ℤ := vx - my * (b : ℤ)
  set mx : ℤ := vx' / (a : ℤ)
  let rx : ℕ := (vx' % (a : ℤ)).toNat
  have hrx_lt : rx < a := by
    have h1 : 0 ≤ vx' % (a : ℤ) := Int.emod_nonneg vx' (by omega)
    have h2 : vx' % (a : ℤ) < (a : ℤ) := Int.emod_lt_of_pos vx' (by omega)
    omega
  have hg₀_mem : (⟨((rx : ℤ), (ry : ℤ)), (q : ℤ)⟩ : CatGroup) ∈ H := by
    have h1 : (⟨((a : ℤ), 0), 0⟩ : CatGroup) ^ (-mx) *
        ((⟨((b : ℤ), (c : ℤ)), 0⟩ : CatGroup) ^ (-my) *
          (⟨(vx, vy), (q : ℤ)⟩ : CatGroup)) ∈ H :=
      mul_mem (zpow_mem ha_spec.2 (-mx)) (mul_mem (zpow_mem hbc_mem (-my)) hvq)
    rw [normal_zpow, normal_zpow, normal_mul_any, normal_mul_any] at h1
    have hrx_eq : (rx : ℤ) = vx' % (a : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg vx' (by omega))
    have hry_eq : (ry : ℤ) = vy % (c : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg vy (by omega))
    have hdiv_vy : (c : ℤ) * my + vy % (c : ℤ) = vy := Int.mul_ediv_add_emod vy (c : ℤ)
    have hdiv_vx' : (a : ℤ) * mx + vx' % (a : ℤ) = vx' := Int.mul_ediv_add_emod vx' (a : ℤ)
    have heq : (⟨((rx : ℤ), (ry : ℤ)), (q : ℤ)⟩ : CatGroup) =
        ⟨((-mx) * (a : ℤ), (-mx) * 0) + (((-my) * (b : ℤ), (-my) * (c : ℤ)) + (vx, vy)), (q : ℤ)⟩ := by
      ext <;> dsimp <;> linarith
    rwa [heq]
  exact ⟨⟨a, b, c, q, rx, ry, ha_spec.1, ha_le, hb_lt, hc_spec.1, hc_le, hq_spec.1, hq_le,
    hrx_lt, hry_lt⟩, hnormal_iff, hq_div, hg₀_mem⟩

/-- Every index-`n` subgroup of `CatGroup` (`n ≥ 1`) is uniquely determined by its 6-tuple
in `(Fin n)^6`, yielding `Finite { H // H.index = n }` and `a_n(CatGroup) ≤ n^6`. -/
theorem catGroup_subgroupGrowth_finite_and_le (n : ℕ) (hn : 1 ≤ n) :
    Finite { H : Subgroup CatGroup // H.index = n } ∧ subgroupGrowth CatGroup n ≤ n ^ 6 := by
  classical
  let T : { H : Subgroup CatGroup // H.index = n } → SubTuple n := fun H =>
    Classical.choose (exists_subTuple_spec H.1 hn H.2)
  have hT_spec : ∀ H : { H : Subgroup CatGroup // H.index = n },
      (∀ x y : ℤ, (⟨(x, y), 0⟩ : CatGroup) ∈ H.1 ↔
        ((T H).c : ℤ) ∣ y ∧ ((T H).a : ℤ) ∣ (x - (y / ((T H).c : ℤ)) * ((T H).b : ℤ))) ∧
      (∀ g : CatGroup, g ∈ H.1 → ((T H).q : ℤ) ∣ g.exp) ∧
      (⟨(((T H).rx : ℤ), ((T H).ry : ℤ)), ((T H).q : ℤ)⟩ : CatGroup) ∈ H.1 :=
    fun H => Classical.choose_spec (exists_subTuple_spec H.1 hn H.2)
  let encode : { H : Subgroup CatGroup // H.index = n } →
      Fin n × Fin n × Fin n × Fin n × Fin n × Fin n := fun H =>
    let t := T H
    (⟨t.a - 1, by have := t.ha1; have := t.ha2; omega⟩,
     ⟨t.b, by have := t.hb; have := t.ha2; omega⟩,
     ⟨t.c - 1, by have := t.hc1; have := t.hc2; omega⟩,
     ⟨t.q - 1, by have := t.hq1; have := t.hq2; omega⟩,
     ⟨t.rx, by have := t.hrx; have := t.ha2; omega⟩,
     ⟨t.ry, by have := t.hry; have := t.hc2; omega⟩)
  have henc_inj : Function.Injective encode := by
    intro H₁ H₂ heq
    have ha : (T H₁).a = (T H₂).a := by
      have h := congrArg (fun p => p.1.val) heq
      dsimp only [encode] at h
      have := (T H₁).ha1; have := (T H₂).ha1; omega
    have hb : (T H₁).b = (T H₂).b := by
      simpa [encode] using congrArg (fun p => p.2.1.val) heq
    have hc : (T H₁).c = (T H₂).c := by
      have h := congrArg (fun p => p.2.2.1.val) heq
      dsimp only [encode] at h
      have := (T H₁).hc1; have := (T H₂).hc1; omega
    have hq : (T H₁).q = (T H₂).q := by
      have h := congrArg (fun p => p.2.2.2.1.val) heq
      dsimp only [encode] at h
      have := (T H₁).hq1; have := (T H₂).hq1; omega
    have hrx : (T H₁).rx = (T H₂).rx := by
      simpa [encode] using congrArg (fun p => p.2.2.2.2.1.val) heq
    have hry : (T H₁).ry = (T H₂).ry := by
      simpa [encode] using congrArg (fun p => p.2.2.2.2.2.val) heq
    have hsub : ∀ A B : { H : Subgroup CatGroup // H.index = n },
        (T A).a = (T B).a → (T A).b = (T B).b → (T A).c = (T B).c →
        (T A).q = (T B).q → (T A).rx = (T B).rx → (T A).ry = (T B).ry →
        A.1 ≤ B.1 := by
      intro A B ha' hb' hc' hq' hrx' hry' h hhA
      rcases (hT_spec A).2.1 h hhA with ⟨m, hm⟩
      let g₀ : CatGroup := ⟨(((T A).rx : ℤ), ((T A).ry : ℤ)), ((T A).q : ℤ)⟩
      have hg₀A : g₀ ∈ A.1 := (hT_spec A).2.2
      have hg₀B : g₀ ∈ B.1 := by
        have hB := (hT_spec B).2.2
        rwa [← hrx', ← hry', ← hq'] at hB
      let u : CatGroup := h * g₀ ^ (-m)
      have huA : u ∈ A.1 := mul_mem hhA (zpow_mem hg₀A (-m))
      have hu_exp : u.exp = 0 := by
        simp only [u, g₀, exp_mul, exp_zpow]
        rw [hm]; ring
      have hu_eq : u = ⟨u.vec, 0⟩ := by ext <;> simp [hu_exp]
      have huB : u ∈ B.1 := by
        rw [hu_eq] at huA ⊢
        have hcond := ((hT_spec A).1 u.vec.1 u.vec.2).mp huA
        rw [ha', hb', hc'] at hcond
        exact ((hT_spec B).1 u.vec.1 u.vec.2).mpr hcond
      have hh_eq : h = u * g₀ ^ m := by
        simp only [u, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      rw [hh_eq]
      exact mul_mem huB (zpow_mem hg₀B m)
    apply Subtype.ext
    exact le_antisymm
      (hsub H₁ H₂ ha hb hc hq hrx hry)
      (hsub H₂ H₁ ha.symm hb.symm hc.symm hq.symm hrx.symm hry.symm)
  refine ⟨Finite.of_injective encode henc_inj, ?_⟩
  have hle := Nat.card_le_card_of_injective encode henc_inj
  have hcard : Nat.card (Fin n × Fin n × Fin n × Fin n × Fin n × Fin n) = n ^ 6 := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_prod]
    ring
  calc subgroupGrowth CatGroup n
      = Nat.card { H : Subgroup CatGroup // H.index = n } := rfl
    _ ≤ Nat.card (Fin n × Fin n × Fin n × Fin n × Fin n × Fin n) := hle
    _ = n ^ 6 := hcard

/-- `CatGroup` has pointwise polynomial subgroup growth (`a_n(CatGroup) ≤ 1 * n^6`). -/
theorem catGroup_hasPolynomialSubgroupGrowth : HasPolynomialSubgroupGrowth CatGroup := by
  refine ⟨fun n hn => (catGroup_subgroupGrowth_finite_and_le n hn).1, 1, 6, fun n hn => ?_⟩
  simpa using (catGroup_subgroupGrowth_finite_and_le n hn).2

/-- `CatGroup` also has cumulative polynomial subgroup growth (`s_n(CatGroup) ≤ 1 * n^7`). -/
theorem catGroup_hasPolynomialCumulativeSubgroupGrowth :
    HasPolynomialCumulativeSubgroupGrowth CatGroup := by
  refine ⟨fun n hn => (catGroup_subgroupGrowth_finite_and_le n hn).1, 1, 7, fun n hn => ?_⟩
  calc (Finset.Icc 1 n).sum (fun k => subgroupGrowth CatGroup k)
      ≤ (Finset.Icc 1 n).sum (fun _ => n ^ 6) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        calc subgroupGrowth CatGroup k ≤ k ^ 6 := (catGroup_subgroupGrowth_finite_and_le k hk1).2
          _ ≤ n ^ 6 := Nat.pow_le_pow_left hkn 6
    _ = n * n ^ 6 := by simp
    _ = 1 * n ^ 7 := by ring

/-! ### 4. Proof that `CatGroup` Is NOT Virtually Nilpotent -/

/-- Explicit integer matrix entries `(a, b, c, d)` of `φ^k` for `k : ℕ`. -/
private def catMat : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 1)
  | k + 1 =>
    let (a, b, c, d) := catMat k
    (2 * a + c, 2 * b + d, a + c, b + d)

private theorem phiAut_pow_eq_catMat (k : ℕ) (v : ℤ × ℤ) :
    ((k : ℤ) • phiAut) v =
      let (a, b, c, d) := catMat k
      (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  induction k with
  | zero =>
    ext <;> simp [catMat]
  | succ k ih =>
    have hpow : ((k + 1 : ℕ) : ℤ) • phiAut = phiAut + ((k : ℤ) • phiAut) := by
      push_cast
      rw [add_comm, add_zsmul, one_zsmul]
    rw [hpow, AddAut.add_apply, ih]
    rcases h : catMat k with ⟨a, b, c, d⟩
    simp only [catMat, h, phiAut, AddEquiv.coe_mk, Equiv.coe_fn_mk]
    ext <;> dsimp <;> ring

private theorem catMat_det (k : ℕ) :
    let (a, b, c, d) := catMat k
    a * d - b * c = 1 := by
  induction k with
  | zero => simp [catMat]
  | succ k ih =>
    rcases h : catMat k with ⟨a, b, c, d⟩
    rw [h] at ih
    simp only [catMat, h]
    linarith

private theorem catMat_pos {k : ℕ} (hk : 1 ≤ k) :
    let (a, b, c, d) := catMat k
    2 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [catMat]
  | succ m hm ih =>
    rcases h : catMat m with ⟨a, b, c, d⟩
    rw [h] at ih
    simp only [catMat, h]
    omega

/-- For every `k ≥ 1`, `φ^k - I` has trivial kernel on `ℤ × ℤ` because
`det(φ^k - I) = 2 - tr(φ^k) ≤ -1 ≠ 0`. -/
private theorem phiAut_pow_sub_id_ne_zero {k : ℕ} (hk : 1 ≤ k) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    ((k : ℤ) • phiAut) v - v ≠ (0, 0) := by
  rw [phiAut_pow_eq_catMat]
  rcases h : catMat k with ⟨a, b, c, d⟩
  have hdet : a * d - b * c = 1 := by
    have := catMat_det k; rwa [h] at this
  have hpos : 2 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d := by
    have := catMat_pos hk; rwa [h] at this
  have hdet_sub : (a - 1) * (d - 1) - b * c ≤ -1 := by linarith
  intro hzero
  have hx : (a - 1) * v.1 + b * v.2 = 0 := by
    have h1 := congrArg Prod.fst hzero
    dsimp at h1; linarith
  have hy : c * v.1 + (d - 1) * v.2 = 0 := by
    have h2 := congrArg Prod.snd hzero
    dsimp at h2; linarith
  have hdet_x : ((a - 1) * (d - 1) - b * c) * v.1 = 0 := by
    calc ((a - 1) * (d - 1) - b * c) * v.1
        = (d - 1) * ((a - 1) * v.1 + b * v.2) - b * (c * v.1 + (d - 1) * v.2) := by ring
      _ = 0 := by rw [hx, hy]; ring
  have hdet_y : ((a - 1) * (d - 1) - b * c) * v.2 = 0 := by
    calc ((a - 1) * (d - 1) - b * c) * v.2
        = (a - 1) * (c * v.1 + (d - 1) * v.2) - c * ((a - 1) * v.1 + b * v.2) := by ring
      _ = 0 := by rw [hx, hy]; ring
  have hdet_ne : (a - 1) * (d - 1) - b * c ≠ 0 := by omega
  have hv1 : v.1 = 0 := (mul_eq_zero.mp hdet_x).resolve_left hdet_ne
  have hv2 : v.2 = 0 := (mul_eq_zero.mp hdet_y).resolve_left hdet_ne
  exact hv (Prod.ext hv1 hv2)

/-- Commutator identity in `CatGroup`: `⁅⟨v, 0⟩, ⟨(0, 0), k⟩⁆⁻¹ = ⟨φ^k(v) - v, 0⟩`. -/
private theorem commutator_normal_genT_inv (v : ℤ × ℤ) (k : ℤ) :
    ⁅(⟨v, 0⟩ : CatGroup), (⟨(0, 0), k⟩ : CatGroup)⁆⁻¹ = ⟨(k • phiAut) v - v, 0⟩ := by
  have h1 : ⁅(⟨v, 0⟩ : CatGroup), (⟨(0, 0), k⟩ : CatGroup)⁆ = ⟨v - (k • phiAut) v, 0⟩ := by
    change (⟨v, 0⟩ : CatGroup) * ⟨(0, 0), k⟩ * (⟨v, 0⟩ : CatGroup)⁻¹ * (⟨(0, 0), k⟩ : CatGroup)⁻¹ = _
    simp only [mul_def, inv_def, addAut_zero, map_neg, add_zero, zero_add, neg_zero,
      zero_zsmul, AddAut.zero_apply, add_neg_cancel]
    ext
    · simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_sub]; ring
    · simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_sub]; ring
    · rfl
  rw [h1, normal_inv]
  ext
  · simp only [Prod.fst_neg, Prod.fst_sub]; ring
  · simp only [Prod.snd_neg, Prod.snd_sub]; ring
  · rfl

/-- Iterated `(φ^k - I)^r (m, 0)` vectors. -/
private def iterVec (k m : ℕ) : ℕ → ℤ × ℤ
  | 0 => ((m : ℤ), 0)
  | r + 1 => ((k : ℤ) • phiAut) (iterVec k m r) - iterVec k m r

private theorem iterVec_ne_zero {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (r : ℕ) :
    iterVec k m r ≠ (0, 0) := by
  induction r with
  | zero =>
    intro h
    have h1 := congrArg Prod.fst h
    simp only [iterVec] at h1
    omega
  | succ r ih =>
    exact phiAut_pow_sub_id_ne_zero hk ih

/-- `CatGroup` is NOT virtually nilpotent. -/
theorem catGroup_not_virtuallyNilpotent : ¬ IsVirtuallyNilpotent CatGroup := by
  rintro ⟨H, hfin, hnil⟩
  have hidx_pos : 1 ≤ H.index := Subgroup.index_pos (H := H)
  rcases exists_pow_mem_of_index_eq H hidx_pos rfl genT with ⟨k, hk1, _, htk⟩
  rcases exists_pow_mem_of_index_eq H hidx_pos rfl genE1 with ⟨m, hm1, _, hem⟩
  rw [genT_pow] at htk
  rw [genE1, normal_pow] at hem
  have hm_mem : (⟨((m : ℤ), 0), 0⟩ : CatGroup) ∈ H := by simpa using hem
  have hmem_lcs : ∀ r : ℕ, (⟨iterVec k m r, 0⟩ : CatGroup) ∈ H.lowerCentralSeries r := by
    intro r
    induction r with
    | zero =>
      simpa [iterVec] using hm_mem
    | succ r ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      have hcomm : ⁅(⟨iterVec k m r, 0⟩ : CatGroup), (⟨(0, 0), (k : ℤ)⟩ : CatGroup)⁆ ∈
          ⁅H.lowerCentralSeries r, H⁆ :=
        Subgroup.commutator_mem_commutator ih htk
      have hinv : ⁅(⟨iterVec k m r, 0⟩ : CatGroup), (⟨(0, 0), (k : ℤ)⟩ : CatGroup)⁆⁻¹ ∈
          ⁅H.lowerCentralSeries r, H⁆ :=
        inv_mem hcomm
      rwa [commutator_normal_genT_inv] at hinv
  rcases (Subgroup.isNilpotent_iff_lowerCentralSeries H).mp hnil with ⟨r, hr⟩
  have hbot : (⟨iterVec k m r, 0⟩ : CatGroup) ∈ (⊥ : Subgroup CatGroup) := by
    rw [← hr]; exact hmem_lcs r
  rw [Subgroup.mem_bot] at hbot
  have hzero : iterVec k m r = (0, 0) := congrArg CatGroup.vec hbot
  exact iterVec_ne_zero hk1 hm1 r hzero

/-! ### 5. Decisive Disproof Theorems for Conjecture 00000008664 -/

/-- **Main Disproof (Finitely Generated Groups, Pointwise Subgroup Growth)**:
Refutes the claimed equivalence "`a_n(G)` has polynomial growth iff `G` is virtually nilpotent",
even when restricted to finitely generated groups. -/
theorem conjecture_00000008664_false_fg :
    ¬ (∀ (G : Type) [Group G], Group.FG G →
        (HasPolynomialSubgroupGrowth G ↔ IsVirtuallyNilpotent G)) := by
  intro hall
  exact catGroup_not_virtuallyNilpotent
    ((hall CatGroup catGroup_fg).mp catGroup_hasPolynomialSubgroupGrowth)

/-- **Main Disproof (All Groups, Pointwise Subgroup Growth)**:
Refutes the literal biconditional over all groups. -/
theorem conjecture_00000008664_false :
    ¬ (∀ (G : Type) [Group G],
        HasPolynomialSubgroupGrowth G ↔ IsVirtuallyNilpotent G) := by
  intro hall
  exact catGroup_not_virtuallyNilpotent
    ((hall CatGroup).mp catGroup_hasPolynomialSubgroupGrowth)

/-- **Main Disproof (Cumulative Subgroup Growth `s_n(G) = ∑_{k=1}^n a_k(G)`)**:
Refutes the biconditional equally under the cumulative subgroup growth convention. -/
theorem conjecture_00000008664_false_cumulative :
    ¬ (∀ (G : Type) [Group G], Group.FG G →
        (HasPolynomialCumulativeSubgroupGrowth G ↔ IsVirtuallyNilpotent G)) := by
  intro hall
  exact catGroup_not_virtuallyNilpotent
    ((hall CatGroup catGroup_fg).mp catGroup_hasPolynomialCumulativeSubgroupGrowth)

end Solution
