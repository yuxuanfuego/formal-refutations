module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

/-!
# Disproof of Conjecture 00000007716 (Contact Numbers of Mixed Cube Tilings)

Conjecture 00000007716 defines, for a mixed tiling of `ℝ^n` by cubes of two edge lengths
`{1, s}`, the contact number `N(n, s)` as the maximum number of adjacent (face-sharing) pairs,
and conjectures that for `s = 1/2` in `ℝ^n`:
  `N(n, 1/2) = 3 * 2^(n - 1) + n - 2`.

We disprove this conjecture for **every dimension `n ≥ 2`** (in particular at `n = 2`, where
the claimed value is `6`, while our explicit periodic mixed tiling yields `8` face-sharing
half-cube neighbors around a single unit cube; at `n = 3`, `24 > 13`; and in general
`n * 2^n > 3 * 2^(n - 1) + n - 2`).

To eliminate any definitional ambiguity, we also prove:
1. Genuine topological tiling properties in `ℝ^n = Fin n → ℝ`: covering all of `ℝ^n`,
   pairwise disjointness of topological interiors `interior Q.toSet`, presence of both edge
   lengths `1` and `1/2`, and `2ℤ^n`-periodicity.
2. Refutation under the **per-tile contact number** reading (`N(n, 1/2) ≥ n * 2^n > claimed`).
3. Refutation under the **global adjacent pair count** reading (at least `n * 2^n` distinct
   unordered face-sharing pairs incident to `[0, 1]^n` alone).
4. Refutation under the **strict full-facet-to-full-facet** reading (any cube has at most
   `2 * n` full-facet neighbors, giving `≤ 4 < 6` at `n = 2`).
-/

namespace Solution

/-- An axis-aligned closed cube `∏ i, [origin i, origin i + side]` in `ℝ^n`. -/
@[ext]
structure Cube (n : ℕ) where
  origin : Fin n → ℝ
  side : ℝ
  side_pos : 0 < side

/-- The closed subset of `ℝ^n = Fin n → ℝ` occupied by `Q`. -/
def Cube.toSet {n : ℕ} (Q : Cube n) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Set.Icc (Q.origin i) (Q.origin i + Q.side)

/-- The open cube `∏ i, (origin i, origin i + side)` in `ℝ^n`. -/
def Cube.openInterior {n : ℕ} (Q : Cube n) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (Q.origin i) (Q.origin i + Q.side)

/-- `Q.openInterior` is literally the topological interior of `Q.toSet` in `ℝ^n`. -/
theorem Cube.openInterior_eq_interior {n : ℕ} (Q : Cube n) :
    Q.openInterior = interior Q.toSet := by
  unfold Cube.openInterior Cube.toSet
  rw [interior_pi_set Set.finite_univ]
  ext x
  simp [interior_Icc]

/-- A mixed cube tiling of `ℝ^n` by axis-aligned cubes of edge lengths `{1, s}`:
every cube has side `1` or `s`, both sizes occur, the closed cubes cover `ℝ^n`, and
distinct cubes have disjoint topological interiors. -/
structure IsMixedCubeTiling (n : ℕ) (s : ℝ) (T : Set (Cube n)) : Prop where
  sides : ∀ Q ∈ T, Q.side = 1 ∨ Q.side = s
  has_unit : ∃ Q ∈ T, Q.side = 1
  has_scaled : ∃ Q ∈ T, Q.side = s
  covers : ∀ x : Fin n → ℝ, ∃ Q ∈ T, x ∈ Q.toSet
  disjoint_interiors :
    ∀ Q₁ ∈ T, ∀ Q₂ ∈ T, Q₁ ≠ Q₂ → Disjoint (interior Q₁.toSet) (interior Q₂.toSet)

/-- Two axis-aligned cubes in `ℝ^n` are face-sharing iff they lie on opposite sides of a
common coordinate hyperplane `x_j = c` and their projections onto every other coordinate
`i ≠ j` overlap on an interval of strictly positive length (hence their intersection is a
codimension-1 box of strictly positive `(n - 1)`-dimensional volume). -/
def FaceSharing {n : ℕ} (Q₁ Q₂ : Cube n) : Prop :=
  ∃ j : Fin n,
    (Q₁.origin j + Q₁.side = Q₂.origin j ∨ Q₂.origin j + Q₂.side = Q₁.origin j) ∧
    ∀ i : Fin n, i ≠ j →
      max (Q₁.origin i) (Q₂.origin i) < min (Q₁.origin i + Q₁.side) (Q₂.origin i + Q₂.side)

theorem FaceSharing.symm {n : ℕ} {Q₁ Q₂ : Cube n} (h : FaceSharing Q₁ Q₂) :
    FaceSharing Q₂ Q₁ := by
  rcases h with ⟨j, hj, hover⟩
  refine ⟨j, hj.symm, fun i hi => ?_⟩
  simpa [max_comm, min_comm] using hover i hi

theorem FaceSharing.ne {n : ℕ} {Q₁ Q₂ : Cube n} (h : FaceSharing Q₁ Q₂) : Q₁ ≠ Q₂ := by
  intro heq
  subst heq
  rcases h with ⟨j, hj | hj, _⟩
  · linarith [Q₁.side_pos]
  · linarith [Q₁.side_pos]

/-- Face-sharing cubes indeed intersect in `ℝ^n`. -/
theorem FaceSharing.inter_nonempty {n : ℕ} {Q₁ Q₂ : Cube n} (h : FaceSharing Q₁ Q₂) :
    (Q₁.toSet ∩ Q₂.toSet).Nonempty := by
  classical
  rcases h with ⟨j, hj, hover⟩
  let x : Fin n → ℝ := fun i =>
    if i = j then
      max (Q₁.origin j) (Q₂.origin j)
    else
      (max (Q₁.origin i) (Q₂.origin i) + min (Q₁.origin i + Q₁.side) (Q₂.origin i + Q₂.side)) / 2
  refine ⟨x, ?_, ?_⟩
  · intro i _
    simp only [x]
    split_ifs with hi
    · subst hi
      rcases hj with h1 | h2
      · have hmax : max (Q₁.origin i) (Q₂.origin i) = Q₂.origin i :=
          max_eq_right (by linarith [Q₁.side_pos])
        rw [hmax]
        exact ⟨by linarith [Q₁.side_pos], by linarith⟩
      · have hmax : max (Q₁.origin i) (Q₂.origin i) = Q₁.origin i :=
          max_eq_left (by linarith [Q₂.side_pos])
        rw [hmax]
        exact ⟨le_rfl, by linarith [Q₁.side_pos]⟩
    · have hlt := hover i hi
      have h1 : Q₁.origin i ≤ max (Q₁.origin i) (Q₂.origin i) := le_max_left _ _
      have h2 : min (Q₁.origin i + Q₁.side) (Q₂.origin i + Q₂.side) ≤ Q₁.origin i + Q₁.side :=
        min_le_left _ _
      exact ⟨by linarith, by linarith⟩
  · intro i _
    simp only [x]
    split_ifs with hi
    · subst hi
      rcases hj with h1 | h2
      · have hmax : max (Q₁.origin i) (Q₂.origin i) = Q₂.origin i :=
          max_eq_right (by linarith [Q₁.side_pos])
        rw [hmax]
        exact ⟨le_rfl, by linarith [Q₂.side_pos]⟩
      · have hmax : max (Q₁.origin i) (Q₂.origin i) = Q₁.origin i :=
          max_eq_left (by linarith [Q₂.side_pos])
        rw [hmax]
        exact ⟨by linarith [Q₂.side_pos], by linarith⟩
    · have hlt := hover i hi
      have h1 : Q₂.origin i ≤ max (Q₁.origin i) (Q₂.origin i) := le_max_right _ _
      have h2 : min (Q₁.origin i + Q₁.side) (Q₂.origin i + Q₂.side) ≤ Q₂.origin i + Q₂.side :=
        min_le_right _ _
      exact ⟨by linarith, by linarith⟩

/-- The formula `3 * 2^(n - 1) + n - 2` claimed by Conjecture 00000007716 for `N(n, 1/2)`. -/
def claimedContactNumber (n : ℕ) : ℕ :=
  3 * 2 ^ (n - 1) + n - 2

theorem claimedContactNumber_two : claimedContactNumber 2 = 6 := rfl

theorem claimedContactNumber_three : claimedContactNumber 3 = 13 := rfl

/-- For every `n ≥ 2`, the actual face-sharing neighbor count `n * 2^n` of `[0, 1]^n`
strictly exceeds the conjectured formula `3 * 2^(n - 1) + n - 2`. -/
theorem claimedContactNumber_lt_mul_two_pow {n : ℕ} (hn : 2 ≤ n) :
    claimedContactNumber n < n * 2 ^ n := by
  unfold claimedContactNumber
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by
      simp [Nat.pow_succ, Nat.mul_comm]
    have hpow_ge : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hmul : (k + 1) * 2 ^ (k + 1) = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by
      rw [hpow2]
      calc (k + 1) * (2 * 2 ^ k) = k * (2 * 2 ^ k) + 1 * (2 * 2 ^ k) := Nat.add_mul k 1 _
        _ = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by
          rw [Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    rw [Nat.add_sub_cancel, hmul]
    omega

/-! ### Explicit `2ℤ^n`-periodic dyadic mixed tiling `T_n` -/

/-- Unit cube `[2*m_1, 2*m_1 + 1] × ... × [2*m_n, 2*m_n + 1]`. -/
def unitCube {n : ℕ} (m : Fin n → ℤ) : Cube n where
  origin := fun i => (2 * m i : ℝ)
  side := 1
  side_pos := by norm_num

/-- Half-cube `[k_1/2, (k_1+1)/2] × ... × [k_n/2, (k_n+1)/2]`. -/
def halfCube {n : ℕ} (k : Fin n → ℤ) : Cube n where
  origin := fun i => (k i : ℝ) / 2
  side := (1 : ℝ) / 2
  side_pos := by norm_num

/-- A half-integer lattice index lies outside every `unitCube m` iff some coordinate
satisfies `k i % 4 ∈ {2, 3}`, i.e. `2 ≤ k i % 4`. -/
def isHalfKey {n : ℕ} (k : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, 2 ≤ k i % 4

/-- Our explicit `2ℤ^n`-periodic mixed cube tiling of `ℝ^n` with edge lengths `{1, 1/2}`. -/
def dyadicMixedTiling (n : ℕ) : Set (Cube n) :=
  { Q | (∃ m, Q = unitCube m) ∨ (∃ k, isHalfKey k ∧ Q = halfCube k) }

private theorem unitCube_disjoint_unitCube {n : ℕ} {m₁ m₂ : Fin n → ℤ}
    (hne : unitCube m₁ ≠ unitCube m₂) :
    Disjoint (unitCube m₁).openInterior (unitCube m₂).openInterior := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  congr 1
  funext i
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  simp only [unitCube, Set.mem_Ioo] at h1 h2
  have hlt1 : (2 * m₁ i : ℝ) < (2 * m₂ i + 1 : ℝ) := by linarith
  have hlt2 : (2 * m₂ i : ℝ) < (2 * m₁ i + 1 : ℝ) := by linarith
  have hz1 : 2 * m₁ i < 2 * m₂ i + 1 := by exact_mod_cast hlt1
  have hz2 : 2 * m₂ i < 2 * m₁ i + 1 := by exact_mod_cast hlt2
  omega

private theorem halfCube_disjoint_halfCube {n : ℕ} {k₁ k₂ : Fin n → ℤ}
    (hne : halfCube k₁ ≠ halfCube k₂) :
    Disjoint (halfCube k₁).openInterior (halfCube k₂).openInterior := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  congr 1
  funext i
  have h1 := hx₁ i (Set.mem_univ i)
  have h2 := hx₂ i (Set.mem_univ i)
  simp only [halfCube, Set.mem_Ioo] at h1 h2
  have hlt1 : (k₁ i : ℝ) < (k₂ i + 1 : ℝ) := by linarith
  have hlt2 : (k₂ i : ℝ) < (k₁ i + 1 : ℝ) := by linarith
  have hz1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
  have hz2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
  omega

private theorem unitCube_disjoint_halfCube {n : ℕ} {m k : Fin n → ℤ} (hk : isHalfKey k) :
    Disjoint (unitCube m).openInterior (halfCube k).openInterior := by
  rw [Set.disjoint_left]
  intro x hxu hxh
  rcases hk with ⟨i, hi⟩
  have hu := hxu i (Set.mem_univ i)
  have hh := hxh i (Set.mem_univ i)
  simp only [unitCube, halfCube, Set.mem_Ioo] at hu hh
  set q : ℤ := k i / 4
  have hlo_z : 4 * q + 2 ≤ k i := by omega
  have hhi_z : k i + 1 ≤ 4 * q + 4 := by omega
  have hlo : (4 * q + 2 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hlo_z
  have hhi : (k i + 1 : ℝ) ≤ (4 * q + 4 : ℝ) := by exact_mod_cast hhi_z
  have hlt1 : (2 * q + 1 : ℝ) < (2 * m i + 1 : ℝ) := by linarith
  have hlt2 : (2 * m i : ℝ) < (2 * q + 2 : ℝ) := by linarith
  have hz1 : 2 * q + 1 < 2 * m i + 1 := by exact_mod_cast hlt1
  have hz2 : 2 * m i < 2 * q + 2 := by exact_mod_cast hlt2
  omega

/-- `dyadicMixedTiling n` is a genuine mixed cube tiling of `ℝ^n` with edge lengths `{1, 1/2}`
for every dimension `n ≥ 1`. -/
theorem dyadicMixedTiling_isMixedCubeTiling {n : ℕ} (hn : 1 ≤ n) :
    IsMixedCubeTiling n (1 / 2) (dyadicMixedTiling n) where
  sides := by
    rintro Q (⟨m, rfl⟩ | ⟨k, _, rfl⟩)
    · left; rfl
    · right; rfl
  has_unit := ⟨unitCube 0, Or.inl ⟨0, rfl⟩, rfl⟩
  has_scaled := by
    refine ⟨halfCube (fun _ => 2), Or.inr ⟨fun _ => 2, ?_, rfl⟩, rfl⟩
    exact ⟨⟨0, by omega⟩, by norm_num⟩
  covers := by
    intro x
    let k : Fin n → ℤ := fun i => ⌊2 * x i⌋
    by_cases hk : isHalfKey k
    · refine ⟨halfCube k, Or.inr ⟨k, hk, rfl⟩, ?_⟩
      intro i _
      simp only [halfCube, Set.mem_Icc]
      have hle : (k i : ℝ) ≤ 2 * x i := Int.floor_le (2 * x i)
      have hlt : 2 * x i < (k i : ℝ) + 1 := Int.lt_floor_add_one (2 * x i)
      exact ⟨by linarith, by linarith⟩
    · let m : Fin n → ℤ := fun i => k i / 4
      refine ⟨unitCube m, Or.inl ⟨m, rfl⟩, ?_⟩
      intro i _
      simp only [unitCube, Set.mem_Icc]
      have hrem_lt : k i % 4 < 2 := by
        by_contra hge
        exact hk ⟨i, by omega⟩
      have hlo_z : 4 * m i ≤ k i := by dsimp only [m]; omega
      have hhi_z : k i + 1 ≤ 4 * m i + 2 := by dsimp only [m]; omega
      have hlo : (4 * m i : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hlo_z
      have hhi : (k i + 1 : ℝ) ≤ (4 * m i + 2 : ℝ) := by exact_mod_cast hhi_z
      have hfle : (k i : ℝ) ≤ 2 * x i := Int.floor_le (2 * x i)
      have hflt : 2 * x i < (k i : ℝ) + 1 := Int.lt_floor_add_one (2 * x i)
      exact ⟨by linarith, by linarith⟩
  disjoint_interiors := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [← Cube.openInterior_eq_interior, ← Cube.openInterior_eq_interior]
    rcases hQ₁ with ⟨m₁, rfl⟩ | ⟨k₁, hk₁, rfl⟩
    · rcases hQ₂ with ⟨m₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩
      · exact unitCube_disjoint_unitCube hne
      · exact unitCube_disjoint_halfCube hk₂
    · rcases hQ₂ with ⟨m₂, rfl⟩ | ⟨k₂, hk₂, rfl⟩
      · exact (unitCube_disjoint_halfCube hk₁).symm
      · exact halfCube_disjoint_halfCube hne

/-- `dyadicMixedTiling n` is invariant under translation by any vector in `2ℤ^n`. -/
theorem dyadicMixedTiling_periodic {n : ℕ} (t : Fin n → ℤ) {Q : Cube n}
    (hQ : Q ∈ dyadicMixedTiling n) :
    (⟨fun i => Q.origin i + (2 * t i : ℝ), Q.side, Q.side_pos⟩ : Cube n) ∈
      dyadicMixedTiling n := by
  rcases hQ with ⟨m, rfl⟩ | ⟨k, hk, rfl⟩
  · left
    refine ⟨fun i => m i + t i, ?_⟩
    ext i
    · simp only [unitCube]; push_cast; ring
    · rfl
  · right
    refine ⟨fun i => k i + 4 * t i, ?_, ?_⟩
    · rcases hk with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      dsimp only
      omega
    · ext i
      · simp only [halfCube]; push_cast; ring
      · rfl

/-! ### Explicit `n * 2^n` face-sharing half-cube neighbors of `Q₀ = [0, 1]^n` -/

/-- Index encoding for the `n * 2^n` half-cubes sharing a full `(n-1)`-facet with `[0, 1]^n`:
coordinate `j` chooses the facet (`b j = false` for `x_j = 0`, `b j = true` for `x_j = 1`),
and the remaining `n - 1` bits choose the dyadic half-interval `[0, 1/2]` vs `[1/2, 1]`. -/
def neighborKey {n : ℕ} (j : Fin n) (b : Fin n → Bool) : Fin n → ℤ :=
  fun i => if i = j then (if b j then 2 else -1) else (if b i then 1 else 0)

def neighborCube {n : ℕ} (p : Fin n × (Fin n → Bool)) : Cube n :=
  halfCube (neighborKey p.1 p.2)

theorem neighborCube_mem {n : ℕ} (p : Fin n × (Fin n → Bool)) :
    neighborCube p ∈ dyadicMixedTiling n := by
  right
  refine ⟨neighborKey p.1 p.2, ?_, rfl⟩
  refine ⟨p.1, ?_⟩
  simp only [neighborKey, ↓reduceIte]
  cases p.2 p.1 <;> norm_num

theorem neighborCube_side {n : ℕ} (p : Fin n × (Fin n → Bool)) :
    (neighborCube p).side = 1 / 2 := rfl

theorem neighborCube_faceSharing {n : ℕ} (p : Fin n × (Fin n → Bool)) :
    FaceSharing (unitCube (0 : Fin n → ℤ)) (neighborCube p) := by
  refine ⟨p.1, ?_, ?_⟩
  · simp only [unitCube, neighborCube, halfCube, neighborKey, Pi.zero_apply, ↓reduceIte]
    cases p.2 p.1
    · right; norm_num
    · left; norm_num
  · intro i hi
    simp only [unitCube, neighborCube, halfCube, neighborKey, Pi.zero_apply, hi, ↓reduceIte]
    cases p.2 i <;> norm_num

private theorem halfCube_injective {n : ℕ} : Function.Injective (halfCube (n := n)) := by
  intro k₁ k₂ h
  funext i
  have horig : (halfCube k₁).origin i = (halfCube k₂).origin i := congrArg (fun Q => Q.origin i) h
  simp only [halfCube] at horig
  have hr : (k₁ i : ℝ) = (k₂ i : ℝ) := by linarith
  exact_mod_cast hr

theorem neighborCube_injective {n : ℕ} :
    Function.Injective (neighborCube (n := n)) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  have hk : neighborKey j₁ b₁ = neighborKey j₂ b₂ := halfCube_injective h
  have hj : j₁ = j₂ := by
    by_contra hne
    have hval := congrFun hk j₁
    simp only [neighborKey, ↓reduceIte, hne] at hval
    cases h1 : b₁ j₁ <;> cases h2 : b₂ j₁ <;> simp_all
  subst hj
  congr 1
  funext i
  have hval := congrFun hk i
  by_cases hi : i = j₁
  · subst hi
    simp only [neighborKey, ↓reduceIte] at hval
    cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all
  · simp only [neighborKey, hi, ↓reduceIte] at hval
    cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all

/-- The finite set of `n * 2^n` explicit face-sharing half-cube neighbors of `[0, 1]^n`. -/
def neighborFinset (n : ℕ) : Finset (Cube n) :=
  Finset.univ.map ⟨neighborCube (n := n), neighborCube_injective⟩

theorem neighborFinset_card (n : ℕ) : (neighborFinset n).card = n * 2 ^ n := by
  rw [neighborFinset, Finset.card_map]
  simp [Fintype.card_prod]

theorem neighborFinset_spec {n : ℕ} {Q : Cube n} (hQ : Q ∈ neighborFinset n) :
    Q ∈ dyadicMixedTiling n ∧ Q.side = 1 / 2 ∧ FaceSharing (unitCube (0 : Fin n → ℤ)) Q := by
  rcases Finset.mem_map.mp hQ with ⟨p, _, rfl⟩
  exact ⟨neighborCube_mem p, neighborCube_side p, neighborCube_faceSharing p⟩

/-! ### Decisive Disproof Theorems (All Readings of Conjecture 00000007716) -/

/-- **Main Structural Counterexample (all `n ≥ 2`)**:
In `ℝ^n`, the explicit `2ℤ^n`-periodic mixed cube tiling `dyadicMixedTiling n` with edge
lengths `{1, 1/2}` contains the unit cube `Q₀ = [0, 1]^n`, which has `n * 2^n` distinct
face-sharing half-cube neighbors in the tiling, strictly exceeding the conjectured value
`claimedContactNumber n = 3 * 2^(n - 1) + n - 2`. -/
theorem conjecture_00000007716_counterexample {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : Set (Cube n)) (Q₀ : Cube n) (S : Finset (Cube n)),
      IsMixedCubeTiling n (1 / 2) T ∧
      Q₀ ∈ T ∧
      Q₀.side = 1 ∧
      (∀ Q ∈ S, Q ∈ T ∧ Q.side = 1 / 2 ∧ FaceSharing Q₀ Q) ∧
      S.card = n * 2 ^ n ∧
      claimedContactNumber n < S.card := by
  refine ⟨dyadicMixedTiling n, unitCube 0, neighborFinset n,
    dyadicMixedTiling_isMixedCubeTiling (by omega),
    Or.inl ⟨0, rfl⟩, rfl,
    fun Q hQ => neighborFinset_spec hQ,
    neighborFinset_card n, ?_⟩
  rw [neighborFinset_card]
  exact claimedContactNumber_lt_mul_two_pow hn

/-- **Reading 1 (Per-tile contact number)**:
Disproves the claim that `3 * 2^(n - 1) + n - 2` is an upper bound on (hence equal to)
the number of face-sharing neighbors of a tile in a `{1, 1/2}` mixed tiling of `ℝ^n`,
for every `n ≥ 2`. -/
theorem conjecture_00000007716_false_per_tile {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ T : Set (Cube n), IsMixedCubeTiling n (1 / 2) T →
        ∀ Q₀ ∈ T, ∀ S : Finset (Cube n),
          (∀ Q ∈ S, Q ∈ T ∧ FaceSharing Q₀ Q) →
          S.card ≤ claimedContactNumber n) := by
  intro hbound
  rcases conjecture_00000007716_counterexample hn with
    ⟨T, Q₀, S, hT, hQ₀, _, hS, _, hlt⟩
  have hle := hbound T hT Q₀ hQ₀ S (fun Q hQ => ⟨(hS Q hQ).1, (hS Q hQ).2.2⟩)
  omega

/-- Concrete `n = 2` corollary: in `ℝ^2`, `[0, 1]^2` has `8` face-sharing half-square
neighbors in `dyadicMixedTiling 2`, refuting `N(2, 1/2) = 6`. -/
theorem conjecture_00000007716_false_n2 :
    ¬ (∀ T : Set (Cube 2), IsMixedCubeTiling 2 (1 / 2) T →
        ∀ Q₀ ∈ T, ∀ S : Finset (Cube 2),
          (∀ Q ∈ S, Q ∈ T ∧ FaceSharing Q₀ Q) →
          S.card ≤ 6) := by
  simpa [claimedContactNumber_two] using conjecture_00000007716_false_per_tile (n := 2) (by omega)

/-- **Reading 2 (Global count of unordered face-sharing pairs in the tiling)**:
Disproves the claim that the total number of unordered face-sharing pairs `{Q₁, Q₂}` in a
`{1, 1/2}` mixed tiling of `ℝ^n` is at most `3 * 2^(n - 1) + n - 2`, for every `n ≥ 2`. -/
theorem conjecture_00000007716_false_global_pairs {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ T : Set (Cube n), IsMixedCubeTiling n (1 / 2) T →
        ∀ P : Finset (Sym2 (Cube n)),
          (∀ e ∈ P, ∃ Q₁ ∈ T, ∃ Q₂ ∈ T, FaceSharing Q₁ Q₂ ∧ e = s(Q₁, Q₂)) →
          P.card ≤ claimedContactNumber n) := by
  classical
  intro hbound
  rcases conjecture_00000007716_counterexample hn with
    ⟨T, Q₀, S, hT, hQ₀, _, hS, _, hlt⟩
  let f : Cube n → Sym2 (Cube n) := fun Q => s(Q₀, Q)
  let P : Finset (Sym2 (Cube n)) := S.image f
  have hf_inj : Set.InjOn f (S : Set (Cube n)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ heq
    have hneq₁ : Q₀ ≠ Q₁ := (hS Q₁ hQ₁).2.2.ne
    have hmem : Q₁ ∈ s(Q₀, Q₂) := by
      change Q₁ ∈ f Q₂
      rw [← heq]
      simp [f]
    rcases Sym2.mem_iff.mp hmem with rfl | rfl
    · exact absurd rfl hneq₁
    · rfl
  have hP_card : P.card = S.card := Finset.card_image_of_injOn hf_inj
  have hP_spec : ∀ e ∈ P, ∃ Q₁ ∈ T, ∃ Q₂ ∈ T, FaceSharing Q₁ Q₂ ∧ e = s(Q₁, Q₂) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨Q, hQ, rfl⟩
    exact ⟨Q₀, hQ₀, Q, (hS Q hQ).1, (hS Q hQ).2.2, rfl⟩
  have hle := hbound T hT P hP_spec
  omega

/-- **Reading 3 (Strict full-facet-to-full-facet adjacency)**:
Even if one artificially restricts adjacency to cubes sharing an *entire* facet of both cubes
(equal side length, identical coordinates on all `i ≠ j`, opposite sides of a hyperplane at `j`),
any cube in `ℝ^n` can have at most `2 * n` such neighbors. At `n = 2`, `2 * 2 = 4 < 6`,
so `N(2, 1/2) = 6` is still impossible. -/
def FullFacetAdjacent {n : ℕ} (Q₁ Q₂ : Cube n) : Prop :=
  Q₁.side = Q₂.side ∧
  ∃ (j : Fin n) (dir : Bool),
    (∀ i : Fin n, i ≠ j → Q₁.origin i = Q₂.origin i) ∧
    (if dir then Q₁.origin j + Q₁.side = Q₂.origin j else Q₂.origin j + Q₂.side = Q₁.origin j)

theorem fullFacetAdjacent_card_le {n : ℕ} (Q₁ : Cube n) (S : Finset (Cube n))
    (hS : ∀ Q₂ ∈ S, FullFacetAdjacent Q₁ Q₂) : S.card ≤ 2 * n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hEmpty : S = ∅ := by
      ext Q₂
      simp only [Finset.notMem_empty, iff_false]
      intro hmem
      rcases hS Q₂ hmem with ⟨_, j, _⟩
      exact Fin.elim0 j
    simp [hEmpty]
  · let slot : Cube n → Fin n × Bool := fun Q₂ =>
      if h : ∃ p : Fin n × Bool,
          (∀ i : Fin n, i ≠ p.1 → Q₁.origin i = Q₂.origin i) ∧
          (if p.2 then Q₁.origin p.1 + Q₁.side = Q₂.origin p.1
           else Q₂.origin p.1 + Q₂.side = Q₁.origin p.1)
      then Classical.choose h
      else (⟨0, hn_pos⟩, false)
    have hslot_spec : ∀ Q₂ ∈ S,
        let p := slot Q₂
        (∀ i : Fin n, i ≠ p.1 → Q₁.origin i = Q₂.origin i) ∧
        (if p.2 then Q₁.origin p.1 + Q₁.side = Q₂.origin p.1
         else Q₂.origin p.1 + Q₂.side = Q₁.origin p.1) := by
      intro Q₂ hQ₂
      rcases hS Q₂ hQ₂ with ⟨_, j, dir, h1, h2⟩
      have hex : ∃ p : Fin n × Bool,
          (∀ i : Fin n, i ≠ p.1 → Q₁.origin i = Q₂.origin i) ∧
          (if p.2 then Q₁.origin p.1 + Q₁.side = Q₂.origin p.1
           else Q₂.origin p.1 + Q₂.side = Q₁.origin p.1) := ⟨(j, dir), h1, h2⟩
      simp only [slot, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    have hinj : Set.InjOn slot (S : Set (Cube n)) := by
      intro A hA B hB heq
      have hAs := (hS A hA).1
      have hBs := (hS B hB).1
      have hAp := hslot_spec A hA
      have hBp := hslot_spec B hB
      rw [heq] at hAp
      ext i
      · by_cases hi : i = (slot B).1
        · subst hi
          cases hdir : (slot B).2
          · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hAp hBp
            linarith
          · simp only [hdir, ↓reduceIte] at hAp hBp
            linarith
        · rw [← hAp.1 i hi, hBp.1 i hi]
      · linarith
    calc S.card = (S.image slot).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n × Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * n := by simp [Fintype.card_prod, Nat.mul_comm]

theorem strict_full_facet_cannot_reach_six (Q₁ : Cube 2) (S : Finset (Cube 2))
    (hS : ∀ Q₂ ∈ S, FullFacetAdjacent Q₁ Q₂) : S.card < claimedContactNumber 2 := by
  have hle := fullFacetAdjacent_card_le Q₁ S hS
  rw [claimedContactNumber_two]
  omega

end Solution
