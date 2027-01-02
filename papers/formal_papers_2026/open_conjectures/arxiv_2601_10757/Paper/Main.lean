module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace Paper

/-- The representative in `{0, 1, …, p − 1}` of the natural number `x` modulo `p`.
When `p ∤ x` (in particular for `x = g ^ j` with `g` a primitive root modulo the odd
prime `p` and `j < p − 1`) this is the positive representative in `{1, 2, …, p − 1}`
used as an entry of the first row of the circulant. -/
def positiveResidue (p x : ℕ) : ℤ := ((x % p : ℕ) : ℤ)

/-- The `n × n` right-shift circulant matrix over `ℤ` with first row `row`: row `i` is the
right cyclic shift of `row` by `i` positions, so its `(i, j)` entry is `row ((j − i) mod n)`. -/
def rightShiftCirculant (n : ℕ) (row : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if h : 0 < n then row ⟨(j.val + n - i.val) % n, Nat.mod_lt _ h⟩ else 0

/-- The conjectured Smith normal form `diag(1, p, …, p, 0, …, 0)` for the odd prime `p`:
the diagonal entry at index `0` is `1`, the entries at indices `1, …, (p − 1)/2` are `p`
(that is, exactly `(p − 1)/2` copies of `p`), and the remaining `(p − 3)/2` entries are `0`. -/
def conjecturedDiagonal (p : ℕ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ :=
  Matrix.diagonal fun i : Fin (p - 1) =>
    if i.val = 0 then 1 else if i.val ≤ (p - 1) / 2 then (p : ℤ) else 0

/-- The `(p − 1) × (p − 1)` integer circulant `T_p` whose first row consists of the positive
representatives of `g ^ 0, g ^ 1, …, g ^ (p − 2)` modulo `p`, and whose subsequent rows are
right cyclic shifts. -/
def primitiveRootCirculant (p g : ℕ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ :=
  rightShiftCirculant (p - 1) fun j => positiveResidue p (g ^ j.val)

/-- Integer unimodular (Smith normal form) equivalence of square integer matrices: `A` and `B`
are equivalent when there exist square integer matrices `U`, `V` with unit determinants
(i.e. determinants `± 1`) such that `U * A * V = B`. -/
def smithEquivalent {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ U V : Matrix (Fin n) (Fin n) ℤ, IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = B

/-- Entrywise reduction of an integer matrix modulo `3`, landing in
`Matrix (Fin n) (Fin n) (ZMod 3)`. -/
def modThree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) (ZMod 3) :=
  A.map fun x => (x : ZMod 3)

/-- The frozen first row of the verified counterexample circulant `T₂₃` for `p = 23`, `g = 5`. -/
def witnessRow : Fin 22 → ℤ :=
  ![1, 5, 2, 10, 4, 20, 8, 17, 16, 11, 9, 22, 18, 21, 13, 19, 3, 15, 6, 7, 12, 14]

/-- The frozen counterexample circulant `T₂₃`: the right-shift circulant with first row
`witnessRow`. -/
def witnessCirculant : Matrix (Fin 22) (Fin 22) ℤ :=
  rightShiftCirculant 22 witnessRow

/-- The refuted claim: for every odd prime `p` and every primitive root `g` modulo `p`
(that is, `g` has multiplicative order `p − 1` in `ZMod p`), the circulant `T_p` is
integer-unimodularly equivalent to `diag(1, p, …, p, 0, …, 0)` with `(p − 1)/2` copies of `p`. -/
def primitiveRootCirculantSNFConjecture : Prop :=
  ∀ (p g : ℕ), Nat.Prime p → Odd p → orderOf (g : ZMod p) = p - 1 →
    smithEquivalent (primitiveRootCirculant p g) (conjecturedDiagonal p)

/-- Primality fact for `3`, needed so that `ZMod 3` is a field and matrix rank over `ZMod 3`
is available. -/
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- The witness modulus `23` is prime, so the first hypothesis of the refuted claim holds. -/
theorem twenty_three_is_prime : Nat.Prime 23 := by
  decide

/-- The witness modulus `23` is odd, so the second hypothesis of the refuted claim holds. -/
theorem twenty_three_is_odd : Odd 23 :=
  ⟨11, rfl⟩

private lemma pow_five_twenty_two_eq_one : (5 : ZMod 23) ^ 22 = 1 := by
  decide

private lemma orderOf_five_ne_of_pow_ne_one {n : ℕ} (h : (5 : ZMod 23) ^ n ≠ 1) :
    orderOf (5 : ZMod 23) ≠ n := by
  intro hn
  apply h
  rw [← orderOf_dvd_iff_pow_eq_one, hn]

private lemma dvd_twenty_two_eq {d : ℕ} (hd : d ∣ 22) (h1 : d ≠ 1) (h2 : d ≠ 2)
    (h11 : d ≠ 11) : d = 22 := by
  have hle : d ≤ 22 := Nat.le_of_dvd (by decide) hd
  have key : ∀ m ≤ 22, m ∣ 22 → m ≠ 1 → m ≠ 2 → m ≠ 11 → m = 22 := by decide
  exact key d hle hd h1 h2 h11

/-- The element `5` of `ZMod 23` has multiplicative order `22 = 23 − 1`, i.e. `5` is a
primitive root modulo `23`. -/
theorem five_is_primitive_root_mod_twenty_three : orderOf (5 : ZMod 23) = 22 := by
  have hdvd : orderOf (5 : ZMod 23) ∣ 22 :=
    orderOf_dvd_iff_pow_eq_one.mpr pow_five_twenty_two_eq_one
  exact dvd_twenty_two_eq hdvd
    (orderOf_five_ne_of_pow_ne_one (n := 1) (by decide))
    (orderOf_five_ne_of_pow_ne_one (n := 2) (by decide))
    (orderOf_five_ne_of_pow_ne_one (n := 11) (by decide))

/-- The frozen 22-entry witness row is exactly the sequence of positive representatives of
`5 ^ j` modulo `23` for `0 ≤ j < 22`. -/
theorem witness_row_matches_residue_representatives :
    witnessRow = fun j : Fin 22 => positiveResidue 23 (5 ^ j.val) := by
  funext j
  fin_cases j <;> rfl

private lemma modThree_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    modThree (M * N) = modThree M * modThree N := by
  ext i j
  simp [modThree, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

private lemma modThree_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (modThree M).det = (M.det : ZMod 3) := by
  simpa [modThree] using
    (RingHom.map_det (Int.castRingHom (ZMod 3)) M).symm

private lemma isUnit_modThree_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsUnit M.det) : IsUnit (modThree M).det := by
  rw [modThree_det]
  exact IsUnit.map (Int.castRingHom (ZMod 3)) h

/-- Integer unimodular equivalence preserves the rank of the reduction modulo `3`:
if `U` and `V` are integer matrices with unit determinants and `U * A * V = B`, then
`A` and `B` have the same rank over `ZMod 3`. -/
theorem unimodular_smith_equivalence_preserves_mod_rank {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℤ) (_h : smithEquivalent A B) :
    (modThree A).rank = (modThree B).rank := by
  rcases _h with ⟨U, V, hU, hV, hUV⟩
  have hU' : IsUnit (modThree U).det := isUnit_modThree_det hU
  have hV' : IsUnit (modThree V).det := isUnit_modThree_det hV
  have hB : modThree B = modThree U * modThree A * modThree V := by
    rw [← hUV, modThree_mul, modThree_mul]
  rw [hB,
    Matrix.rank_mul_eq_left_of_isUnit_det (modThree V) (modThree U * modThree A) hV',
    Matrix.rank_mul_eq_right_of_isUnit_det (modThree U) (modThree A) hU']

private lemma modThree_conjecturedDiagonal_eq_diagonal :
    modThree (conjecturedDiagonal 23) =
      Matrix.diagonal (fun i : Fin 22 =>
        if i.val = 0 then (1 : ZMod 3)
        else if i.val ≤ (23 - 1) / 2 then ((23 : ℤ) : ZMod 3)
        else 0) := by
  ext i j
  simp [modThree, conjecturedDiagonal, Matrix.diagonal_apply]

/-- The conjectured `22 × 22` diagonal for `p = 23` has rank `12` over `ZMod 3`, since it has
twelve diagonal entries (`1` and eleven copies of `23`) that are nonzero modulo `3`. -/
theorem expected_witness_diagonal_rank_mod_three :
    (modThree (conjecturedDiagonal 23)).rank = 12 := by
  rw [modThree_conjecturedDiagonal_eq_diagonal, Matrix.rank_diagonal]
  decide

private def kernelCoeff : Fin 12 → ZMod 3 :=
  ![2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1]

private def kernelVector (i : Fin 11) (j : Fin 22) : ZMod 3 :=
  if h : i.val ≤ j.val ∧ j.val ≤ i.val + 11 then
    kernelCoeff ⟨j.val - i.val, by omega⟩
  else 0

private lemma kernelVector_mulVec_eq_zero :
    ∀ i : Fin 11, (modThree witnessCirculant).mulVec (kernelVector i) = 0 := by
  decide

private lemma kernelVector_linearIndependent :
    LinearIndependent (ZMod 3) kernelVector := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcoord : ∀ j : Fin 11,
      (∀ k : Fin 11, j.val < k.val → c k = 0) → c j = 0 := by
    intro j hhigher
    let p : Fin 22 := ⟨j.val + 11, by omega⟩
    have hsum : (∑ k : Fin 11, c k • kernelVector k) p = c j := by
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · have hp : j.val ≤ p.val ∧ p.val ≤ j.val + 11 := by
          dsimp [p]
          omega
        simp only [kernelVector, hp, and_self, ↓reduceDIte]
        have hidx : (⟨p.val - j.val, by omega⟩ : Fin 12) = 11 := by
          ext
          dsimp [p]
          omega
        rw [hidx]
        have hcoeff : kernelCoeff (11 : Fin 12) = 1 := by decide
        rw [hcoeff, mul_one]
      · intro k _ hkj
        by_cases hk : k.val < j.val
        · have hnot : ¬(k.val ≤ p.val ∧ p.val ≤ k.val + 11) := by
            dsimp [p]
            omega
          have hz : kernelVector k p = 0 := by
            simp only [kernelVector, hnot, ↓reduceDIte]
          rw [hz, mul_zero]
        · have hgt : j.val < k.val := by
            have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
            omega
          rw [hhigher k hgt, zero_mul]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have hzero := congr_fun hc p
    rw [hsum] at hzero
    simpa using hzero
  have hdown : ∀ n : ℕ, ∀ j : Fin 11, 10 - j.val ≤ n → c j = 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj
      apply hcoord j
      intro k hk
      omega
    | succ n ih =>
      intro j hj
      apply hcoord j
      intro k hk
      apply ih k
      omega
  exact hdown 10 i (by omega)

private lemma witness_rank_le_eleven :
    (modThree witnessCirculant).rank ≤ 11 := by
  let A := modThree witnessCirculant
  let f := A.mulVecLin
  have hzero : ∀ i : Fin 11, f (kernelVector i) = 0 := by
    intro i
    exact kernelVector_mulVec_eq_zero i
  let w : Fin 11 → f.ker := fun i => ⟨kernelVector i, hzero i⟩
  have hwcomp : f.ker.subtype ∘ w = kernelVector := by
    funext i
    rfl
  have hw : LinearIndependent (ZMod 3) w :=
    LinearIndependent.of_comp f.ker.subtype (by
      rw [hwcomp]
      exact kernelVector_linearIndependent)
  have hcard : 11 ≤ Module.finrank (ZMod 3) f.ker := by
    have h := hw.fintype_card_le_finrank
    simpa using h
  have hnullity := LinearMap.finrank_range_add_finrank_ker f
  have hdim : Module.finrank (ZMod 3) (Fin 22 → ZMod 3) = 22 := by
    simp
  have hrank : A.rank = Module.finrank (ZMod 3) f.range := by
    dsimp only [f]
    rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin]
  change A.rank ≤ 11
  omega

/-- Kernel certificate for the counterexample: the reduction of `T₂₃` modulo `3` annihilates a
linearly independent family of eleven vectors, and consequently has rank at most `11`. -/
theorem witness_circulant_kernel_certificate :
    (∃ v : Fin 11 → Fin 22 → ZMod 3,
      LinearIndependent (ZMod 3) v ∧ ∀ i, (modThree witnessCirculant).mulVec (v i) = 0) ∧
    (modThree witnessCirculant).rank ≤ 11 := by
  exact ⟨⟨kernelVector, kernelVector_linearIndependent, kernelVector_mulVec_eq_zero⟩,
    witness_rank_le_eleven⟩

theorem witness_not_smith_equivalent_to_conjectured_diagonal :
    ¬ smithEquivalent witnessCirculant (conjecturedDiagonal 23) := by
  intro h
  have hrank := unimodular_smith_equivalence_preserves_mod_rank
    witnessCirculant (conjecturedDiagonal 23) h
  have hdiag := expected_witness_diagonal_rank_mod_three
  have hcirc := (witness_circulant_kernel_certificate).2
  omega

/-- Refutation of the universally quantified conjectured Smith normal form for primitive-root
circulants. -/
theorem primitive_root_circulant_snf_conjecture_false :
    ¬ primitiveRootCirculantSNFConjecture := by
  intro h
  have hEq : primitiveRootCirculant 23 5 = witnessCirculant := by
    unfold primitiveRootCirculant witnessCirculant
    exact congrArg (rightShiftCirculant 22) witness_row_matches_residue_representatives.symm
  have hw := h 23 5 twenty_three_is_prime twenty_three_is_odd
    five_is_primitive_root_mod_twenty_three
  rw [hEq] at hw
  exact witness_not_smith_equivalent_to_conjectured_diagonal hw

end Paper
