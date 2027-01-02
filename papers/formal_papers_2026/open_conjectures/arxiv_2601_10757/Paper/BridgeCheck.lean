module

public import Paper.Main
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace GoogleVerbatim
/-- The row-circulant matrix determined by `a`, defined as the transpose of Mathlib's
column-oriented circulant matrix. -/
def rowCirculant {n : ℕ} {R : Type*} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transpose (Matrix.circulant a)

/-- Canonical integer representatives `a_j ∈ {1, …, p − 1}` of `g ^ j mod p` for
`j = 0, …, p − 2`. -/
def primRootSeq (p : ℕ) (g : (ZMod p)ˣ) : Fin (p - 1) → ℕ :=
  fun j ↦ ((g ^ j.1 : (ZMod p)ˣ) : ZMod p).val

/-- The `(p − 1) × (p − 1)` circulant matrix `T_p = circ(a_0, …, a_{p−2})` over `ℕ`
whose first row is `(a_0, …, a_{p−2})` and whose subsequent rows are right cyclic shifts. -/
def primRootCirculantNat (p : ℕ) (g : (ZMod p)ˣ) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) ℕ :=
  rowCirculant (primRootSeq p g)

/-- For every odd prime `p` and primitive root `g mod p`, the Smith normal form of the
integer matrix `T_p` has diagonal `diag(1, p, …, p, 0, …, 0)` with `(p − 1) / 2` copies of
`p` and `(p − 3) / 2` zeros. -/
def smithNormalFormConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (g : (ZMod p)ˣ), IsPrimitiveRoot g (p - 1) →
    ∃ U V : Matrix (Fin (p - 1)) (Fin (p - 1)) ℤ,
      IsUnit U ∧ IsUnit V ∧
      U * (primRootCirculantNat p g).map Nat.cast * V =
        Matrix.diagonal (fun j : Fin (p - 1) ↦
          if j.1 = 0 then 1 else if j.1 ≤ (p - 1) / 2 then (p : ℤ) else 0)
private theorem prim_root_seq_entry_eq (p : ℕ) [NeZero p] (g : (ZMod p)ˣ) (k : ℕ) :
    ((g ^ k : (ZMod p)ˣ) : ZMod p).val = g.val.val ^ k % p := by
  calc
    ((g ^ k : (ZMod p)ˣ) : ZMod p).val
      = ((g : ZMod p) ^ k).val := by
          rw [Units.val_pow_eq_pow_val]
    _ = (((g.val.val : ℕ) : ZMod p) ^ k).val := by
          rw [ZMod.natCast_zmod_val]
    _ = (((g.val.val ^ k : ℕ) : ZMod p)).val := by
          rw [Nat.cast_pow]
    _ = g.val.val ^ k % p := by
          rw [ZMod.val_natCast]

/-- The canonical representatives in `primRootSeq`, cast to integers, are exactly the
positive residues used by `Paper.primitiveRootCirculant`. -/
theorem prim_root_seq_cast_eq_positive_residue (p : ℕ) [NeZero p] (g : (ZMod p)ˣ) :
    (fun j : Fin (p - 1) ↦ (primRootSeq p g j : ℤ)) =
      fun j : Fin (p - 1) ↦ Paper.positiveResidue p (g.val.val ^ j.val) := by
  funext j
  unfold primRootSeq Paper.positiveResidue
  rw [prim_root_seq_entry_eq]
/-- The integer cast of the upstream natural-number primitive-root circulant is exactly the
right-shift circulant defined in `Paper`. -/
theorem prim_root_circulant_nat_map_eq_primitive_root_circulant
    (p : ℕ) (g : (ZMod p)ˣ) :
    (primRootCirculantNat p g).map (Nat.cast : ℕ → ℤ) =
      Paper.primitiveRootCirculant p g.val.val := by
  ext i j
  have hn : 0 < p - 1 := Nat.zero_lt_of_lt i.isLt
  have : NeZero p := ⟨by omega⟩
  have hsub :
      (j - i).val = (j.val + (p - 1) - i.val) % (p - 1) := by
    rw [Fin.val_sub]
    apply congrArg (fun k => k % (p - 1))
    omega
  calc
    (primRootCirculantNat p g).map (Nat.cast : ℕ → ℤ) i j
      = (primRootSeq p g (j - i) : ℤ) := by
          unfold primRootCirculantNat rowCirculant Matrix.circulant
          rfl
    _ = Paper.positiveResidue p (g.val.val ^ (j - i).val) :=
          congrFun (prim_root_seq_cast_eq_positive_residue p g) (j - i)
    _ = Paper.positiveResidue p
          (g.val.val ^ ((j.val + (p - 1) - i.val) % (p - 1))) := by
          rw [hsub]
    _ = Paper.primitiveRootCirculant p g.val.val i j := by
          unfold Paper.primitiveRootCirculant Paper.rightShiftCirculant
          simp only [hn, ↓reduceDIte]

/-- Matrix-unit Smith equivalence is equivalent to the determinant-unit formulation used
in `Paper.smithEquivalent`. -/
theorem paper_smith_equivalent_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    Paper.smithEquivalent A B ↔
      ∃ U V : Matrix (Fin n) (Fin n) ℤ,
        IsUnit U ∧ IsUnit V ∧ U * A * V = B := by
  constructor
  · rintro ⟨U, V, hU, hV, hUV⟩
    exact ⟨U, V, (Matrix.isUnit_iff_isUnit_det U).mpr hU,
      (Matrix.isUnit_iff_isUnit_det V).mpr hV, hUV⟩
  · rintro ⟨U, V, hU, hV, hUV⟩
    exact ⟨U, V, (Matrix.isUnit_iff_isUnit_det U).mp hU,
      (Matrix.isUnit_iff_isUnit_det V).mp hV, hUV⟩
/-- The unit `5` in `ZMod 23`, used as the primitive root in the verified counterexample. -/
def twentyThreeRoot : (ZMod 23)ˣ :=
  Units.mk (5 : ZMod 23) (14 : ZMod 23) (by decide) (by decide)

/-- The natural-number value of `twentyThreeRoot` is `5`. -/
theorem twenty_three_root_val_eq_five : twentyThreeRoot.val.val = 5 := by
  rfl

private theorem orderOf_twentyThreeRoot_ne_of_pow_ne_one {n : ℕ}
    (h : twentyThreeRoot ^ n ≠ 1) : orderOf twentyThreeRoot ≠ n := by
  intro hn
  apply h
  rw [← orderOf_dvd_iff_pow_eq_one, hn]

private theorem dvd_twenty_two_eq {d : ℕ} (hd : d ∣ 22) (h1 : d ≠ 1) (h2 : d ≠ 2)
    (h11 : d ≠ 11) : d = 22 := by
  have hle : d ≤ 22 := Nat.le_of_dvd (by decide) hd
  have key : ∀ m ≤ 22, m ∣ 22 → m ≠ 1 → m ≠ 2 → m ≠ 11 → m = 22 := by decide
  exact key d hle hd h1 h2 h11
theorem twenty_three_root_is_primitive_root : IsPrimitiveRoot twentyThreeRoot 22 := by
  have h1 : twentyThreeRoot ^ 1 ≠ 1 := by decide
  have h2 : twentyThreeRoot ^ 2 ≠ 1 := by decide
  have h11 : twentyThreeRoot ^ 11 ≠ 1 := by decide
  have h22 : twentyThreeRoot ^ 22 = 1 := by decide
  have hdvd : orderOf twentyThreeRoot ∣ 22 := orderOf_dvd_iff_pow_eq_one.mpr h22
  have hord : orderOf twentyThreeRoot = 22 :=
    dvd_twenty_two_eq hdvd (orderOf_twentyThreeRoot_ne_of_pow_ne_one h1)
      (orderOf_twentyThreeRoot_ne_of_pow_ne_one h2)
      (orderOf_twentyThreeRoot_ne_of_pow_ne_one h11)
  refine ⟨h22, fun m hm => ?_⟩
  rw [← hord]
  exact orderOf_dvd_iff_pow_eq_one.mpr hm

/-- The local primitive-root circulant at `p = 23`, `g = 5` is the frozen witness
circulant. -/
theorem primitive_root_circulant_twenty_three_eq_witness :
    Paper.primitiveRootCirculant 23 5 = Paper.witnessCirculant := by
  unfold Paper.primitiveRootCirculant Paper.witnessCirculant
  exact congrArg (Paper.rightShiftCirculant 22)
    Paper.witness_row_matches_residue_representatives.symm

/-- The verified counterexample refutes the verbatim upstream Smith normal form
conjecture. -/
theorem not_google_smithNormalFormConjecture : ¬ smithNormalFormConjecture := by
  intro h
  have hfact : Fact (Nat.Prime 23) := ⟨Paper.twenty_three_is_prime⟩
  have h23 := @h 23 hfact (by decide) twentyThreeRoot twenty_three_root_is_primitive_root
  rcases h23 with ⟨U, V, hU, hV, hUV⟩
  have hmat :
      (primRootCirculantNat 23 twentyThreeRoot).map (Nat.cast : ℕ → ℤ) =
        Paper.witnessCirculant := by
    rw [prim_root_circulant_nat_map_eq_primitive_root_circulant,
      twenty_three_root_val_eq_five]
    exact primitive_root_circulant_twenty_three_eq_witness
  have hEq : U * Paper.witnessCirculant * V = Paper.conjecturedDiagonal 23 := by
    calc
      U * Paper.witnessCirculant * V
        = U * (primRootCirculantNat 23 twentyThreeRoot).map (Nat.cast : ℕ → ℤ) * V := by
            rw [← hmat]
      _ = Paper.conjecturedDiagonal 23 := hUV
  have hs : Paper.smithEquivalent Paper.witnessCirculant (Paper.conjecturedDiagonal 23) :=
    (paper_smith_equivalent_iff Paper.witnessCirculant (Paper.conjecturedDiagonal 23)).mpr
      ⟨U, V, hU, hV, hEq⟩
  exact Paper.witness_not_smith_equivalent_to_conjectured_diagonal hs

end GoogleVerbatim
