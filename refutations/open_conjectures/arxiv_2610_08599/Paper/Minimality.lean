module

public import Paper.BridgeCheck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Strict Order-8 Minimality & Uniqueness for Conjecture 5.5 (`arXiv:2610.08599`)

Building on the universal equitable-partition spectral factorization in `Paper.BridgeCheck`,
this module establishes two sharp structural theorems inside Lean 4's pure kernel (no
`native_decide`, no extra axioms):

1. **Strict Order-8 Minimality (`conjDQDilworth_of_card_le_seven`)**: Every connected `C`-graph
   `cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`) on `n = ∑ i, α i ≤ 7` vertices (`63` graphs
   total) satisfies Google's exact `GoogleSpec.ConjDQDilworth`.
2. **Uniqueness up to Order 8 (`unique_counterexample_of_card_le_eight`)**: Out of all `127`
   connected `C`-graphs on `n ≤ 8` vertices (`63` on `n ≤ 7` and `64` on `n = 8`), the `8`-vertex
   threshold `C`-graph `C(1, 1, 1, 1, 1, 1, 1, 1)` is the **unique** counterexample to
   `GoogleSpec.ConjDQDilworth`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Paper.Minimality

open Paper.BridgeCheck

/-! ### 1. Computable Integer Polynomials & Exact Determinant Engine -/

/-- Interpret a little-endian integer coefficient list as a real polynomial. -/
noncomputable def toPoly : List ℤ → Polynomial ℝ
  | [] => 0
  | a :: as => Polynomial.C (a : ℝ) + Polynomial.X * toPoly as

/-- Computable addition on integer coefficient lists. -/
def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

/-- Computable negation on integer coefficient lists. -/
def polyNeg (p : List ℤ) : List ℤ := p.map (-·)

/-- Computable subtraction on integer coefficient lists. -/
def polySub (p q : List ℤ) : List ℤ := polyAdd p (polyNeg q)

/-- Computable scalar multiplication on integer coefficient lists. -/
def polyScale (a : ℤ) (p : List ℤ) : List ℤ := p.map (a * ·)

/-- Computable multiplication on integer coefficient lists. -/
def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

/-- Computable formal derivative on integer coefficient lists (`d/dX (a + X·P) = P + X·P'`). -/
def polyDeriv : List ℤ → List ℤ
  | [] => []
  | _ :: as => polyAdd as (0 :: polyDeriv as)

/-- Decidable test that every coefficient in a list is zero. -/
def isZeroPoly (p : List ℤ) : Bool := p.all (· == 0)

/-- Decidable test that a coefficient list represents a nonzero constant polynomial. -/
def isNonzeroConst : List ℤ → Bool
  | [] => false
  | c :: cs => decide (c ≠ 0) && isZeroPoly cs

private theorem toPoly_polyAdd (p q : List ℤ) : toPoly (polyAdd p q) = toPoly p + toPoly q := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyAdd, toPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, toPoly]
    | cons b bs =>
      simp only [polyAdd, toPoly, ih, Int.cast_add, map_add]
      ring

private theorem toPoly_polyNeg (p : List ℤ) : toPoly (polyNeg p) = -toPoly p := by
  induction p with
  | nil => simp [polyNeg, toPoly]
  | cons a as ih =>
    simp only [polyNeg, List.map_cons, toPoly, Int.cast_neg, map_neg]
    rw [show polyNeg as = as.map (-·) from rfl] at ih
    rw [ih]
    ring

private theorem toPoly_polySub (p q : List ℤ) : toPoly (polySub p q) = toPoly p - toPoly q := by
  rw [polySub, toPoly_polyAdd, toPoly_polyNeg, sub_eq_add_neg]

private theorem toPoly_polyScale (a : ℤ) (p : List ℤ) :
    toPoly (polyScale a p) = Polynomial.C (a : ℝ) * toPoly p := by
  induction p with
  | nil => simp [polyScale, toPoly]
  | cons b bs ih =>
    simp only [polyScale, List.map_cons, toPoly, Int.cast_mul, map_mul]
    rw [show polyScale a bs = bs.map (a * ·) from rfl] at ih
    rw [ih]
    ring

private theorem toPoly_polyMul (p q : List ℤ) : toPoly (polyMul p q) = toPoly p * toPoly q := by
  induction p with
  | nil => simp [polyMul, toPoly]
  | cons a as ih =>
    simp only [polyMul, toPoly_polyAdd, toPoly_polyScale, toPoly, Int.cast_zero, map_zero,
      zero_add, ih]
    ring

private theorem toPoly_polyDeriv (p : List ℤ) :
    toPoly (polyDeriv p) = Polynomial.derivative (toPoly p) := by
  induction p with
  | nil => simp [polyDeriv, toPoly]
  | cons a as ih =>
    simp only [polyDeriv, toPoly_polyAdd, toPoly, Int.cast_zero, map_zero, zero_add, ih,
      Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul]

private theorem toPoly_eq_zero_of_isZeroPoly {p : List ℤ} (h : isZeroPoly p = true) :
    toPoly p = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [isZeroPoly, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [toPoly, h.1, ih h.2]

private theorem exists_nonzero_const_of_isNonzeroConst {p : List ℤ}
    (h : isNonzeroConst p = true) :
    ∃ c : ℝ, c ≠ 0 ∧ toPoly p = Polynomial.C c := by
  cases p with
  | nil => simp [isNonzeroConst] at h
  | cons c cs =>
    simp only [isNonzeroConst, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨(c : ℝ), Int.cast_ne_zero.mpr h.1, ?_⟩
    simp [toPoly, toPoly_eq_zero_of_isZeroPoly h.2]

/-- Computable determinant of an `m × m` integer-polynomial matrix via Laplace expansion along
row `0`. -/
def matDetPoly : {m : ℕ} → Matrix (Fin m) (Fin m) (List ℤ) → List ℤ
  | 0, _ => [1]
  | m + 1, M =>
      (List.finRange (m + 1)).foldr (fun j acc =>
        let term := polyMul (M 0 j) (matDetPoly (M.submatrix Fin.succ j.succAbove))
        if j.1 % 2 = 0 then polyAdd term acc else polySub acc term) []

private theorem toPoly_foldr_signed {m : ℕ} (f : Fin m → List ℤ) (l : List (Fin m)) :
    toPoly (l.foldr (fun j acc =>
      if j.1 % 2 = 0 then polyAdd (f j) acc else polySub acc (f j)) []) =
    (l.map fun j : Fin m => (-1 : Polynomial ℝ) ^ j.1 * toPoly (f j)).sum := by
  induction l with
  | nil => simp [toPoly]
  | cons j js ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    by_cases he : j.1 % 2 = 0
    · simp only [he, ↓reduceIte, toPoly_polyAdd, ih]
      have hpow : (-1 : Polynomial ℝ) ^ j.1 = 1 :=
        (Nat.even_iff.mpr he).neg_one_pow
      rw [hpow, one_mul]
    · simp only [he, ↓reduceIte, toPoly_polySub, ih]
      have hodd : Odd j.1 := Nat.odd_iff.mpr (by omega)
      rw [hodd.neg_one_pow]
      ring

/-- Soundness of `matDetPoly`: interpreting `matDetPoly M` as a real polynomial yields
`(M.map toPoly).det`. -/
theorem toPoly_matDetPoly {m : ℕ} (M : Matrix (Fin m) (Fin m) (List ℤ)) :
    toPoly (matDetPoly M) = (M.map toPoly).det := by
  induction m with
  | zero =>
    simp [matDetPoly, toPoly]
  | succ m ih =>
    rw [matDetPoly, toPoly_foldr_signed, Matrix.det_succ_row_zero, Fin.sum_univ_def]
    change (List.map (fun j : Fin (m + 1) =>
        (-1 : Polynomial ℝ) ^ j.1 *
          toPoly (polyMul (M 0 j) (matDetPoly (M.submatrix Fin.succ j.succAbove))))
        (List.finRange (m + 1))).sum =
      (List.map (fun j : Fin (m + 1) =>
        (-1 : Polynomial ℝ) ^ (j : ℕ) * (M.map toPoly) 0 j *
          ((M.map toPoly).submatrix Fin.succ j.succAbove).det)
        (List.finRange (m + 1))).sum
    congr 1
    refine List.map_congr_left fun j _ => ?_
    rw [toPoly_polyMul, ih, mul_assoc]
    rfl

/-- Computable integer quotient matrix `Q_{D^Q}(α)` using `% 2` parity for fast kernel reduction. -/
def quotientMatrixComp {m : ℕ} (α : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  let tot := (List.finRange m).foldr (fun k acc => α k + acc) 0
  let deg (i : Fin m) : ℕ :=
    (if (m - i.1) % 2 == 0 then α i - 1 else 0) +
      (List.finRange m).foldr (fun j acc =>
        if j == i then acc
        else if (m - max i.1 j.1) % 2 == 1 then α j + acc else acc) 0
  let tr (i : Fin m) : ℕ := 2 * (tot - 1) - deg i
  Matrix.of fun i j =>
    if i == j then
      (tr i : ℤ) + (if i.1 % 2 == 0 then 1 else 2) * ((α i : ℤ) - 1)
    else
      (if max i.1 j.1 % 2 == 1 then 1 else 2) * (α j : ℤ)

private theorem foldr_finRange_eq_sum {m : ℕ} (f : Fin m → ℕ) :
    (List.finRange m).foldr (fun k acc => f k + acc) 0 = ∑ k : Fin m, f k := by
  have h : ∀ l : List (Fin m), l.foldr (fun k acc => f k + acc) 0 = (l.map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h, Fin.sum_univ_def]

/-- `quotientMatrixComp α` equals `Paper.BridgeCheck.quotientMatrixInt α` for every `α`. -/
theorem quotientMatrixComp_eq {m : ℕ} (α : Fin m → ℕ) :
    quotientMatrixComp α = quotientMatrixInt α := by
  ext i j
  unfold quotientMatrixComp quotientMatrixInt GoogleSpec.blockTransmission GoogleSpec.blockDegree
  simp only [Matrix.of_apply]
  have htot : (List.finRange m).foldr (fun k acc => α k + acc) 0 = ∑ k : Fin m, α k :=
    foldr_finRange_eq_sum α
  have hdeg :
      ((if (m - i.1) % 2 == 0 then α i - 1 else 0) +
        (List.finRange m).foldr (fun k acc =>
          if k == i then acc else if (m - max i.1 k.1) % 2 == 1 then α k + acc else acc) 0) =
      (if Even (m - i.1) then α i - 1 else 0) +
        ∑ k ∈ Finset.univ.erase i, if Odd (m - max i.1 k.1) then α k else 0 := by
    congr 1
    · simp only [beq_iff_eq, Nat.even_iff]
    · have hsum_ite :
          (List.finRange m).foldr (fun k acc =>
            if k == i then acc else if (m - max i.1 k.1) % 2 == 1 then α k + acc else acc) 0 =
          ∑ k : Fin m, if k = i then 0 else if Odd (m - max i.1 k.1) then α k else 0 := by
        rw [← foldr_finRange_eq_sum]
        congr 1
        funext k acc
        by_cases hki : k = i
        · subst hki; simp
        · simp only [beq_iff_eq, hki, ↓reduceIte, Nat.odd_iff]
          split_ifs <;> omega
      rw [hsum_ite, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [Finset.ne_of_mem_erase hk]
  rw [htot, hdeg]
  simp only [beq_iff_eq, Nat.even_iff, Nat.odd_iff]

/-- Computable characteristic polynomial of `quotientMatrixComp α`. -/
def charpolyComp {m : ℕ} (α : Fin m → ℕ) : List ℤ :=
  let Q := quotientMatrixComp α
  matDetPoly (Matrix.of fun i j => if i = j then [-Q i j, 1] else [-Q i j])

/-- Soundness of `charpolyComp`: `toPoly (charpolyComp α)` is the exact real characteristic
polynomial of `quotientMatrixInt α`. -/
theorem toPoly_charpolyComp {m : ℕ} (α : Fin m → ℕ) :
    toPoly (charpolyComp α) = ((quotientMatrixInt α).map (Int.castRingHom ℝ)).charpoly := by
  rw [charpolyComp, toPoly_matDetPoly, ← quotientMatrixComp_eq α, Matrix.charpoly]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.charmatrix, Matrix.diagonal, toPoly, sub_eq_add_neg, add_comm]
  · simp [Matrix.charmatrix, Matrix.diagonal, hij, toPoly]

/-- Computable Bezout combination `u * p + v * p'`. -/
def bezoutExpr (p u v : List ℤ) : List ℤ :=
  polyAdd (polyMul u p) (polyMul v (polyDeriv p))

/-- If `isNonzeroConst (bezoutExpr (charpolyComp α) u v) = true`, then `ConjDQDilworth` holds
for `cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`). -/
theorem conjDQDilworth_of_bezoutCert {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) (u v : List ℤ)
    (hcert : isNonzeroConst (bezoutExpr (charpolyComp α) u v) = true) {θ : ℝ}
    (hθ : θ ∉ GoogleSpec.distSignlessLapTrivialSet α) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ ≤
      GoogleSpec.dilworthNumber (GoogleSpec.cGraph α) := by
  rw [count_roots_cGraph_eq_quotient hm hm_even hα hθ, Polynomial.count_roots]
  obtain ⟨c, hc, hbez_list⟩ := exists_nonzero_const_of_isNonzeroConst hcert
  have hbez :
      toPoly u * ((quotientMatrixInt α).map (Int.castRingHom ℝ)).charpoly +
        toPoly v * Polynomial.derivative ((quotientMatrixInt α).map (Int.castRingHom ℝ)).charpoly =
      Polynomial.C c := by
    rw [← toPoly_charpolyComp α, ← toPoly_polyDeriv, ← toPoly_polyMul, ← toPoly_polyMul,
      ← toPoly_polyAdd]
    exact hbez_list
  have hle1 := rootMultiplicity_le_one_of_bezout hc hbez θ
  have : Nonempty (Σ i : Fin m, Fin (α i)) := ⟨⟨⟨0, by omega⟩, ⟨0, hα ⟨0, by omega⟩⟩⟩⟩
  exact hle1.trans (one_le_google_dilworthNumber (GoogleSpec.cGraph α))

/-- Soundness for the factored non-squarefree case `charpoly(Q) = (X - r)^2 * q(X)` where `r` is
excluded (`r ∈ distSignlessLapTrivialSet α`) and `q` is squarefree. -/
theorem conjDQDilworth_of_trivial_double_root {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) (r : ℤ) (q u v : List ℤ)
    (hr_triv : (r : ℝ) ∈ GoogleSpec.distSignlessLapTrivialSet α)
    (hfac : isZeroPoly (polySub (charpolyComp α) (polyMul [r * r, -(2 * r), 1] q)) = true)
    (hcert : isNonzeroConst (bezoutExpr q u v) = true) {θ : ℝ}
    (hθ : θ ∉ GoogleSpec.distSignlessLapTrivialSet α) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ ≤
      GoogleSpec.dilworthNumber (GoogleSpec.cGraph α) := by
  rw [count_roots_cGraph_eq_quotient hm hm_even hα hθ, Polynomial.count_roots]
  have hne_r : θ ≠ (r : ℝ) := fun heq => hθ (heq ▸ hr_triv)
  have hchar : ((quotientMatrixInt α).map (Int.castRingHom ℝ)).charpoly =
      (Polynomial.X - Polynomial.C (r : ℝ)) ^ 2 * toPoly q := by
    have hsub := toPoly_eq_zero_of_isZeroPoly hfac
    rw [toPoly_polySub, toPoly_charpolyComp, toPoly_polyMul, sub_eq_zero] at hsub
    rw [hsub]
    congr 1
    simp only [toPoly, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one, map_mul,
      map_neg, map_ofNat, map_one, mul_zero, add_zero]
    ring
  have hq_ne : toPoly q ≠ 0 := by
    intro h0
    have hmon := (Matrix.charpoly_monic ((quotientMatrixInt α).map (Int.castRingHom ℝ))).ne_zero
    rw [hchar, h0, mul_zero] at hmon
    exact hmon rfl
  have hfac_ne : (Polynomial.X - Polynomial.C (r : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
  rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero hfac_ne hq_ne)]
  have hrm0 : ((Polynomial.X - Polynomial.C (r : ℝ)) ^ 2).rootMultiplicity θ = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero_iff.mpr
    intro hroot
    exfalso
    have : (θ - (r : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne_r)
    simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hroot
    exact this hroot
  rw [hrm0, zero_add]
  obtain ⟨c, hc, hbez_list⟩ := exists_nonzero_const_of_isNonzeroConst hcert
  have hbez : toPoly u * toPoly q + toPoly v * Polynomial.derivative (toPoly q) = Polynomial.C c := by
    rw [← toPoly_polyDeriv, ← toPoly_polyMul, ← toPoly_polyMul, ← toPoly_polyAdd]
    exact hbez_list
  have hle1 := rootMultiplicity_le_one_of_bezout hc hbez θ
  have : Nonempty (Σ i : Fin m, Fin (α i)) := ⟨⟨⟨0, by omega⟩, ⟨0, hα ⟨0, by omega⟩⟩⟩⟩
  exact hle1.trans (one_le_google_dilworthNumber (GoogleSpec.cGraph α))

/-- Soundness for the factored non-squarefree case `charpoly(Q) = (X - r)^2 * q(X)` where `q` is
squarefree, `q(r) ≠ 0`, and `cGraph α` has two vicinal-incomparable vertices (`∇ ≥ 2`). -/
theorem conjDQDilworth_of_double_root_ge_two {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) (r : ℤ) (q u v : List ℤ)
    (hfac : isZeroPoly (polySub (charpolyComp α) (polyMul [r * r, -(2 * r), 1] q)) = true)
    (hcert : isNonzeroConst (bezoutExpr q u v) = true)
    (hqr : (toPoly q).eval (r : ℝ) ≠ 0)
    (hdil2 : 2 ≤ GoogleSpec.dilworthNumber (GoogleSpec.cGraph α)) {θ : ℝ}
    (hθ : θ ∉ GoogleSpec.distSignlessLapTrivialSet α) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ ≤
      GoogleSpec.dilworthNumber (GoogleSpec.cGraph α) := by
  rw [count_roots_cGraph_eq_quotient hm hm_even hα hθ, Polynomial.count_roots]
  have hchar : ((quotientMatrixInt α).map (Int.castRingHom ℝ)).charpoly =
      (Polynomial.X - Polynomial.C (r : ℝ)) ^ 2 * toPoly q := by
    have hsub := toPoly_eq_zero_of_isZeroPoly hfac
    rw [toPoly_polySub, toPoly_charpolyComp, toPoly_polyMul, sub_eq_zero] at hsub
    rw [hsub]
    congr 1
    simp only [toPoly, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one, map_mul,
      map_neg, map_ofNat, map_one, mul_zero, add_zero]
    ring
  have hq_ne : toPoly q ≠ 0 := by
    intro h0
    have hmon := (Matrix.charpoly_monic ((quotientMatrixInt α).map (Int.castRingHom ℝ))).ne_zero
    rw [hchar, h0, mul_zero] at hmon
    exact hmon rfl
  have hfac_ne : (Polynomial.X - Polynomial.C (r : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)
  rw [hchar, Polynomial.rootMultiplicity_mul (mul_ne_zero hfac_ne hq_ne)]
  by_cases hθr : θ = (r : ℝ)
  · subst hθr
    have hq0 : (toPoly q).rootMultiplicity (r : ℝ) = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero_iff.mpr
      intro hroot
      exact absurd hroot hqr
    have hr2 : ((Polynomial.X - Polynomial.C (r : ℝ)) ^ 2).rootMultiplicity (r : ℝ) = 2 := by
      rw [sq, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.rootMultiplicity_X_sub_C]
      simp
    rw [hq0, hr2, add_zero]
    exact hdil2
  · have hrm0 : ((Polynomial.X - Polynomial.C (r : ℝ)) ^ 2).rootMultiplicity θ = 0 := by
      apply Polynomial.rootMultiplicity_eq_zero_iff.mpr
      intro hroot
      exfalso
      have : (θ - (r : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hθr)
      simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at hroot
      exact this hroot
    rw [hrm0, zero_add]
    obtain ⟨c, hc, hbez_list⟩ := exists_nonzero_const_of_isNonzeroConst hcert
    have hbez : toPoly u * toPoly q + toPoly v * Polynomial.derivative (toPoly q) = Polynomial.C c := by
      rw [← toPoly_polyDeriv, ← toPoly_polyMul, ← toPoly_polyMul, ← toPoly_polyAdd]
      exact hbez_list
    have hle1 := rootMultiplicity_le_one_of_bezout hc hbez θ
    omega

/-- Two vicinal-incomparable vertices witness `2 ≤ GoogleSpec.dilworthNumber G`. -/
theorem two_le_google_dilworthNumber_of_incomp {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (huv : ¬ GoogleSpec.vicinalLE G u v) (hvu : ¬ GoogleSpec.vicinalLE G v u) :
    2 ≤ GoogleSpec.dilworthNumber G := by
  classical
  let pu := GoogleSpec.toVicinalPoset G u
  let pv := GoogleSpec.toVicinalPoset G v
  have hne : pu ≠ pv := by
    intro h
    have heq : GoogleSpec.vicinalLE G u v ∧ GoogleSpec.vicinalLE G v u := Quotient.exact h
    exact huv heq.1
  have hanti : IsAntichain (· ≤ ·) (({pu, pv} : Finset (GoogleSpec.VicinalPoset G)) :
      Set (GoogleSpec.VicinalPoset G)) := by
    intro x hx y hy hxy hle
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact huv hle
    · exact hvu hle
    · exact hxy rfl
  have hcard : ({pu, pv} : Finset (GoogleSpec.VicinalPoset G)).card = 2 :=
    Finset.card_pair hne
  have hle_card : 2 ≤ Fintype.card (GoogleSpec.VicinalPoset G) := by
    rw [← hcard]
    exact Finset.card_le_univ _
  have hbdd : BddAbove {m : ℕ | m ≤ Fintype.card (GoogleSpec.VicinalPoset G) ∧
      ∃ A : Finset (GoogleSpec.VicinalPoset G),
        IsAntichain (· ≤ ·) (A : Set (GoogleSpec.VicinalPoset G)) ∧ A.card = m} :=
    ⟨Fintype.card (GoogleSpec.VicinalPoset G), fun _ hm => hm.1⟩
  exact le_csSup hbdd ⟨hle_card, {pu, pv}, hanti, hcard⟩

/-! ### 2. Verified Integer Bezout Tables for `m = 4` and `m = 6` (`n ≤ 8`) -/

/-- Structured Bezout certificate for a `4`-block creation sequence. -/
structure Cert4 where
  /-- First block size. -/
  a : ℕ
  /-- Second block size. -/
  b : ℕ
  /-- Third block size. -/
  c : ℕ
  /-- Fourth block size. -/
  d : ℕ
  /-- First Bezout cofactor `u`. -/
  u : List ℤ
  /-- Second Bezout cofactor `v`. -/
  v : List ℤ

/-- Structured Bezout certificate for a `6`-block creation sequence. -/
structure Cert6 where
  /-- First block size. -/
  a : ℕ
  /-- Second block size. -/
  b : ℕ
  /-- Third block size. -/
  c : ℕ
  /-- Fourth block size. -/
  d : ℕ
  /-- Fifth block size. -/
  e : ℕ
  /-- Sixth block size. -/
  f : ℕ
  /-- First Bezout cofactor `u`. -/
  u : List ℤ
  /-- Second Bezout cofactor `v`. -/
  v : List ℤ

/-- Decidable verification of a single `Cert4` entry. -/
def checkCert4 (r : Cert4) : Bool :=
  isNonzeroConst (bezoutExpr (charpolyComp ![r.a, r.b, r.c, r.d]) r.u r.v)

/-- Decidable verification of a single `Cert6` entry. -/
def checkCert6 (r : Cert6) : Bool :=
  isNonzeroConst (bezoutExpr (charpolyComp ![r.a, r.b, r.c, r.d, r.e, r.f]) r.u r.v)

private def bezoutTable4Part0 : List Cert4 :=
  [⟨1, 1, 1, 1, [-15134, 8528, -916], [-11352, 10823, -3048, 229]⟩,
  ⟨1, 1, 1, 2, [-5006, 1741, -132], [-5876, 3484, -625, 33]⟩,
  ⟨1, 1, 2, 1, [-81115, 27651, -1996], [-89320, 54195, -9782, 499]⟩,
  ⟨1, 2, 1, 1, [-35766, 12348, -884], [-42348, 24922, -4413, 221]⟩,
  ⟨1, 1, 1, 3, [-1881490, 477104, -27224], [-2889167, 1274763, -170321, 6806]⟩,
  ⟨1, 1, 2, 2, [-4636, 1370, -84], [-7200, 3460, -500, 21]⟩,
  ⟨1, 1, 3, 1, [-351802, 89000, -4936], [-516909, 233539, -31505, 1234]⟩,
  ⟨1, 2, 1, 2, [-906592, 246183, -14412], [-1497736, 659716, -89469, 3603]⟩,
  ⟨1, 2, 2, 1, [-226657, 55798, -2984], [-345578, 150459, -19731, 746]⟩,
  ⟨1, 3, 1, 1, [-3781102, 951204, -50772], [-5990444, 2600170, -339345, 12693]⟩,
  ⟨2, 1, 1, 2, [-813657, 216383, -12884], [-1237736, 557963, -77448, 3221]⟩,
  ⟨2, 1, 2, 1, [-167636, 46265, -2684], [-237960, 113896, -16431, 671]⟩,
  ⟨2, 2, 1, 1, [-289530, 81272, -4776], [-441223, 206559, -29273, 1194]⟩,
  ⟨3, 1, 1, 1, [-525202, 162104, -10196], [-743140, 378022, -58369, 2549]⟩,
  ⟨1, 1, 1, 4, [-11117282, 2274155, -104116], [-20876916, 7473800, -809307, 26029]⟩,
  ⟨1, 1, 2, 3, [-6862103, 1533845, -75100], [-13292496, 4939847, -557130, 18775]⟩,
  ⟨1, 1, 3, 2, [-5706442, 1365653, -68492], [-11097028, 4281820, -499801, 17123]⟩]

private def bezoutTable4Part1 : List Cert4 :=
  [⟨1, 1, 4, 1, [-14043899, 2854121, -129484], [-25960980, 9360527, -1012962, 32371]⟩,
  ⟨1, 2, 1, 3, [-1353818, 279508, -13072], [-2760786, 949181, -100923, 3268]⟩,
  ⟨1, 2, 2, 2, [-1017570, 231672, -11144], [-2045321, 750983, -84385, 2786]⟩,
  ⟨1, 2, 3, 1, [-18128058, 3570416, -155384], [-34031147, 11953199, -1261641, 38846]⟩,
  ⟨1, 3, 2, 1, [-5789064, 1155765, -49700], [-11173656, 3895576, -410085, 12425]⟩,
  ⟨1, 4, 1, 1, [-26419022, 5206208, -220372], [-52078650, 17939939, -1852482, 55093]⟩,
  ⟨2, 1, 1, 3, [-191766, 39432, -1868], [-363384, 128958, -14061, 467]⟩,
  ⟨2, 1, 2, 2, [-4346146, 1047544, -52916], [-8168428, 3198774, -380947, 13229]⟩,
  ⟨2, 1, 3, 1, [-408466, 86836, -4012], [-723540, 271921, -30736, 1003]⟩,
  ⟨2, 2, 1, 2, [-2592637, 588956, -29120], [-5193190, 1895915, -214579, 7280]⟩,
  ⟨2, 2, 2, 1, [-10364754, 2172847, -98948], [-19187416, 6992834, -772029, 24737]⟩,
  ⟨2, 3, 1, 1, [-1289946, 275008, -12632], [-2494251, 902207, -98753, 3158]⟩,
  ⟨3, 1, 1, 2, [-2473148, 534835, -26284], [-4615464, 1685156, -191205, 6571]⟩,
  ⟨3, 1, 2, 1, [-448827, 105495, -5164], [-783540, 311751, -37670, 1291]⟩,
  ⟨3, 2, 1, 1, [-528310, 124524, -6196], [-985932, 382051, -45072, 1549]⟩,
  ⟨4, 1, 1, 1, [-2374202, 577208, -29704], [-4150785, 1677167, -207423, 7426]⟩,
  ⟨1, 1, 1, 5, [-3619094, 626956, -23988], [-8000102, 2428003, -222706, 5997]⟩]

private def bezoutTable4Part2 : List Cert4 :=
  [⟨1, 1, 2, 4, [-28832, 5244, -212], [-66176, 20304, -1894, 53]⟩,
  ⟨1, 1, 3, 3, [-1037426, 203308, -8620], [-2434656, 772121, -74532, 2155]⟩,
  ⟨1, 1, 4, 2, [-118940, 23176, -972], [-278630, 87880, -8467, 243]⟩,
  ⟨1, 1, 5, 1, [-45704654, 7812492, -301316], [-102119378, 30688311, -2781742, 75329]⟩,
  ⟨1, 2, 1, 4, [-680472, 115747, -4500], [-1631648, 469008, -41593, 1125]⟩,
  ⟨1, 2, 2, 3, [-20247817, 3717048, -150672], [-48914550, 14661559, -1353027, 37668]⟩,
  ⟨1, 2, 3, 2, [-21922339, 4148375, -167636], [-52144726, 16029443, -1508570, 41909]⟩,
  ⟨1, 2, 4, 1, [-234129, 38758, -1432], [-524792, 154763, -13717, 358]⟩,
  ⟨1, 3, 1, 3, [-2414920, 430402, -17084], [-6026016, 1746106, -156717, 4271]⟩,
  ⟨1, 3, 2, 2, [-1091442, 200100, -7840], [-2663752, 791798, -72565, 1960]⟩,
  ⟨1, 3, 3, 1, [-4501082, 743918, -26908], [-10263900, 2993273, -263340, 6727]⟩,
  ⟨1, 4, 1, 2, [-25869188, 4697137, -181716], [-64481216, 18939178, -1708075, 45429]⟩,
  ⟨1, 4, 2, 1, [-5524213, 929331, -33388], [-12838630, 3750477, -330410, 8347]⟩,
  ⟨1, 5, 1, 1, [-43211466, 6986264, -244460], [-101598706, 29042041, -2479946, 61115]⟩,
  ⟨2, 1, 1, 4, [-12311071, 2106721, -82964], [-27647244, 8227537, -749646, 20741]⟩,
  ⟨2, 1, 2, 3, [-532944, 100115, -4172], [-1211424, 378632, -36241, 1043]⟩,
  ⟨2, 1, 3, 2, [-1995486, 409209, -17476], [-4489884, 1486392, -149269, 4369]⟩]

private def bezoutTable4Part3 : List Cert4 :=
  [⟨2, 1, 4, 1, [-11587838, 2025551, -78364], [-24754044, 7680656, -716991, 19591]⟩,
  ⟨2, 2, 1, 3, [-1312126, 236060, -9652], [-3152498, 930143, -85558, 2413]⟩,
  ⟨2, 2, 2, 2, [-432892, 84752, -3524], [-1014034, 319266, -30879, 881]⟩,
  ⟨2, 2, 3, 1, [-17276818, 2943388, -111004], [-37845024, 11428361, -1041108, 27751]⟩,
  ⟨2, 3, 1, 2, [-103999, 19635, -804], [-253782, 76663, -7170, 201]⟩,
  ⟨2, 3, 2, 1, [-12303607, 2129415, -80276], [-27856704, 8348669, -758130, 20069]⟩,
  ⟨2, 4, 1, 1, [-7751818, 1334812, -50144], [-18051246, 5346181, -477867, 12536]⟩,
  ⟨3, 1, 1, 3, [-345906, 60342, -2452], [-778836, 232461, -21522, 613]⟩,
  ⟨3, 1, 2, 2, [-660124, 133386, -5724], [-1460760, 479752, -48372, 1431]⟩,
  ⟨3, 1, 3, 1, [-6950758, 1284414, -51220], [-14503578, 4670705, -455556, 12805]⟩,
  ⟨3, 2, 1, 2, [-723709, 138885, -5892], [-1702810, 525181, -50556, 1473]⟩,
  ⟨3, 2, 2, 1, [-955693, 176549, -7044], [-2088490, 657597, -63068, 1761]⟩,
  ⟨3, 3, 1, 1, [-4111898, 763468, -30796], [-9392544, 2915789, -275556, 7699]⟩,
  ⟨4, 1, 1, 2, [-6803150, 1246255, -52308], [-15027452, 4630324, -445603, 13077]⟩,
  ⟨4, 1, 2, 1, [-9386102, 1936899, -82436], [-19481648, 6667086, -695467, 20609]⟩,
  ⟨4, 2, 1, 1, [-1116330, 224894, -9668], [-2465164, 810817, -81602, 2417]⟩,
  ⟨5, 1, 1, 1, [-8677934, 1735328, -75460], [-18064866, 6045611, -622482, 18865]⟩]

/-- Combined table of all `68` squarefree `m = 4` certificates (`n ≤ 8`). -/
private def bezoutTable4 : List Cert4 :=
  bezoutTable4Part0 ++ bezoutTable4Part1 ++ bezoutTable4Part2 ++ bezoutTable4Part3

private theorem bezoutTable4Part0_valid :
    bezoutTable4Part0.all checkCert4 = true := by decide
private theorem bezoutTable4Part1_valid :
    bezoutTable4Part1.all checkCert4 = true := by decide
private theorem bezoutTable4Part2_valid :
    bezoutTable4Part2.all checkCert4 = true := by decide
private theorem bezoutTable4Part3_valid :
    bezoutTable4Part3.all checkCert4 = true := by decide

private theorem bezoutTable4_valid : bezoutTable4.all checkCert4 = true := by
  simp only [bezoutTable4, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨bezoutTable4Part0_valid, bezoutTable4Part1_valid⟩,
    bezoutTable4Part2_valid⟩, bezoutTable4Part3_valid⟩

private def bezoutTable6Part0 : List Cert6 :=
  [⟨1, 1, 1, 1, 1, 1, [-5824570528, 3688932456, -842330322, 81249768, -2731986], [-5771095910, 4721422858, -1499170011, 229412257, -16728945, 455331]⟩,
  ⟨1, 1, 1, 1, 1, 2, [-178009604, 90543423, -16796851, 1333752, -37596], [-222990312, 145375532, -37091385, 4603844, -275553, 6266]⟩]

private def bezoutTable6Part1 : List Cert6 :=
  [⟨1, 1, 1, 1, 2, 1, [-29330914288, 15129368823, -2819669868, 222035467, -6074898], [-36845873112, 24378431414, -6268708417, 777452727, -45949511, 1012483]⟩,
  ⟨1, 1, 1, 2, 1, 1, [-91005388384, 46520041914, -8601226206, 674896038, -18624618], [-113778750072, 74757398548, -19099209065, 2358032085, -139384899, 3104103]⟩]

private def bezoutTable6Part2 : List Cert6 :=
  [⟨1, 1, 2, 1, 1, 1, [-292253787064, 147980422296, -27047666452, 2093912308, -56787114], [-359288823600, 235548873820, -59945262036, 7356865001, -431011216, 9464519]⟩,
  ⟨1, 2, 1, 1, 1, 1, [-7016010777, 3491058162, -626318369, 47584588, -1269060], [-8818902636, 5677745571, -1417333229, 170534423, -9799103, 211510]⟩]

private def bezoutTable6Part3 : List Cert6 :=
  [⟨2, 1, 1, 1, 1, 1, [-320694090838, 167994652921, -31724410962, 2530555041, -70539426], [-387846555000, 261871828906, -68623458817, 8665635095, -521690027, 11756571]⟩,
  ⟨1, 1, 1, 1, 1, 3, [-25812347058, 10666195374, -1610178384, 104563710, -2440242], [-38197467508, 20429826130, -4275283621, 435721895, -21494355, 406707]⟩]

private def bezoutTable6Part4 : List Cert6 :=
  [⟨1, 1, 1, 1, 2, 2, [-1351330766348, 573576164222, -88619833568, 5850133102, -136830066], [-2067112181912, 1119235387504, -236992674224, 24399236833, -1210673964, 22805011]⟩,
  ⟨1, 1, 1, 1, 3, 1, [-911221094, 393857370, -61494404, 4057718, -93246], [-1385022300, 766707394, -164758219, 17060449, -842057, 15541]⟩]

private def bezoutTable6Part5 : List Cert6 :=
  [⟨1, 1, 1, 2, 2, 1, [-45073947448044, 18975952728000, -2887249442355, 186301755351, -4226045706], [-68184109017328, 36921853899732, -7771317267210, 790156044195, -38445872544, 704340951]⟩,
  ⟨1, 1, 1, 3, 1, 1, [-334977209602, 140155330134, -21227165562, 1368711116, -31259622], [-499139348612, 270167049618, -56831259817, 5779309249, -281954535, 5209937]⟩]

private def bezoutTable6Part6 : List Cert6 :=
  [⟨1, 1, 2, 1, 1, 2, [-24710560798, 10565823409, -1646205643, 109687576, -2593596], [-37044986684, 20279850120, -4341916547, 451954020, -22675967, 432266]⟩,
  ⟨1, 1, 2, 1, 2, 1, [-570217428624, 239433862080, -36324555754, 2334848877, -52554594], [-854504512384, 462946516816, -97470167028, 9907232112, -481112019, 8759099]⟩]

private def bezoutTable6Part7 : List Cert6 :=
  [⟨1, 1, 2, 2, 1, 1, [-1543757478416, 672996465350, -106021730092, 7079441252, -166142514], [-2309213174240, 1288594496836, -279415594187, 29256546889, -1466041205, 27690419]⟩,
  ⟨1, 1, 3, 1, 1, 1, [-6119041339842, 2611535871278, -402840346426, 26366667356, -606186390], [-8984065000692, 4961940100662, -1063874178469, 110034767233, -5438432231, 101031065]⟩]

private def bezoutTable6Part8 : List Cert6 :=
  [⟨1, 2, 1, 1, 1, 2, [-241592976728, 102880052560, -15938504804, 1054774170, -24762114], [-369752617792, 200790868084, -42615337036, 4395018179, -218441558, 4127019]⟩,
  ⟨1, 2, 1, 1, 2, 1, [-31707887838220, 13799592446728, -2169665705508, 144072810322, -3320394222], [-48270737191264, 26824340304176, -5792019238341, 603044572619, -29915058115, 553399037]⟩]

private def bezoutTable6Part9 : List Cert6 :=
  [⟨1, 2, 1, 2, 1, 1, [-806350505646548, 342612990938224, -52637241607619, 3434003381595, -79044049266], [-1231455550409216, 670316280772252, -141799777520290, 14498040508507, -710660983148, 13174008211]⟩,
  ⟨1, 2, 2, 1, 1, 1, [-1108004707852366, 458791927691412, -68438112849372, 4324751376207, -96150255222], [-1651983003836984, 887965428800450, -184933142354058, 18554009683328, -889054842673, 16025042537]⟩]

private def bezoutTable6Part10 : List Cert6 :=
  [⟨1, 3, 1, 1, 1, 1, [-10695249139024, 4391149021980, -649626072396, 40716420268, -897807522], [-16180445018304, 8620411994560, -1778443295690, 176682129621, -8382172306, 149634587]⟩,
  ⟨2, 1, 1, 1, 1, 2, [-1170996226, 485281706, -73523366, 4789332, -111696], [-1728000316, 926383466, -194487859, 19894821, -984382, 18616]⟩]

private def bezoutTable6Part11 : List Cert6 :=
  [⟨2, 1, 1, 1, 2, 1, [-431784205792, 184499447792, -28470839144, 1860504574, -42580914], [-636982636136, 351070313448, -75171548738, 7767979027, -383417892, 7096819]⟩,
  ⟨2, 1, 1, 2, 1, 1, [-5588559539606, 2392368200119, -370617274498, 24429626939, -569808618], [-8233256853440, 4543232769742, -974790692927, 101156671219, -5037113537, 94968103]⟩]

private def bezoutTable6Part12 : List Cert6 :=
  [⟨2, 1, 2, 1, 1, 1, [-29242049107296, 12504333546408, -1930377273363, 126294701083, -2902331838], [-42244444604664, 23424752781120, -5042611531656, 523568667241, -25966956906, 483721973]⟩,
  ⟨2, 2, 1, 1, 1, 1, [-13569215422906, 5732415138428, -874347163742, 56596473286, -1292258112], [-20067047971992, 10971617143186, -2327149912191, 238122921658, -11658301185, 215376352]⟩]

/-- Combined table of all `26` squarefree `m = 6` certificates (`n ≤ 8`). -/
private def bezoutTable6 : List Cert6 :=
  bezoutTable6Part0 ++ bezoutTable6Part1 ++ bezoutTable6Part2 ++ bezoutTable6Part3 ++ bezoutTable6Part4 ++ bezoutTable6Part5 ++ bezoutTable6Part6 ++ bezoutTable6Part7 ++ bezoutTable6Part8 ++ bezoutTable6Part9 ++ bezoutTable6Part10 ++ bezoutTable6Part11 ++ bezoutTable6Part12

private theorem bezoutTable6Part0_valid :
    bezoutTable6Part0.all checkCert6 = true := by decide
private theorem bezoutTable6Part1_valid :
    bezoutTable6Part1.all checkCert6 = true := by decide
private theorem bezoutTable6Part2_valid :
    bezoutTable6Part2.all checkCert6 = true := by decide
private theorem bezoutTable6Part3_valid :
    bezoutTable6Part3.all checkCert6 = true := by decide
private theorem bezoutTable6Part4_valid :
    bezoutTable6Part4.all checkCert6 = true := by decide
private theorem bezoutTable6Part5_valid :
    bezoutTable6Part5.all checkCert6 = true := by decide
private theorem bezoutTable6Part6_valid :
    bezoutTable6Part6.all checkCert6 = true := by decide
private theorem bezoutTable6Part7_valid :
    bezoutTable6Part7.all checkCert6 = true := by decide
private theorem bezoutTable6Part8_valid :
    bezoutTable6Part8.all checkCert6 = true := by decide
private theorem bezoutTable6Part9_valid :
    bezoutTable6Part9.all checkCert6 = true := by decide
private theorem bezoutTable6Part10_valid :
    bezoutTable6Part10.all checkCert6 = true := by decide
private theorem bezoutTable6Part11_valid :
    bezoutTable6Part11.all checkCert6 = true := by decide
private theorem bezoutTable6Part12_valid :
    bezoutTable6Part12.all checkCert6 = true := by decide

private theorem bezoutTable6_valid : bezoutTable6.all checkCert6 = true := by
  simp only [bezoutTable6, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bezoutTable6Part0_valid, bezoutTable6Part1_valid⟩, bezoutTable6Part2_valid⟩, bezoutTable6Part3_valid⟩, bezoutTable6Part4_valid⟩, bezoutTable6Part5_valid⟩, bezoutTable6Part6_valid⟩, bezoutTable6Part7_valid⟩, bezoutTable6Part8_valid⟩, bezoutTable6Part9_valid⟩, bezoutTable6Part10_valid⟩, bezoutTable6Part11_valid⟩, bezoutTable6Part12_valid⟩

/-- Exhaustive coverage check over all positive `4`-tuples summing to `≤ 8`. -/
private def checkCover4 : Bool :=
  ([1, 2, 3, 4, 5] : List ℕ).all fun a =>
  ([1, 2, 3, 4, 5] : List ℕ).all fun b =>
    if a + b ≤ 6 then
      ([1, 2, 3, 4, 5] : List ℕ).all fun c =>
        if a + b + c ≤ 7 then
          ([1, 2, 3, 4, 5] : List ℕ).all fun d =>
            if a + b + c + d ≤ 8 then
              (a == 2 && b == 1 && c == 1 && d == 1) ||
              (a == 1 && b == 3 && c == 1 && d == 2) ||
              bezoutTable4.any (fun r => r.a == a && r.b == b && r.c == c && r.d == d)
            else true
        else true
    else true

/-- Exhaustive coverage check over all positive `6`-tuples summing to `≤ 8`. -/
private def checkCover6 : Bool :=
  ([1, 2, 3] : List ℕ).all fun a =>
  ([1, 2, 3] : List ℕ).all fun b =>
    if a + b ≤ 4 then
      ([1, 2, 3] : List ℕ).all fun c =>
        if a + b + c ≤ 5 then
          ([1, 2, 3] : List ℕ).all fun d =>
            if a + b + c + d ≤ 6 then
              ([1, 2, 3] : List ℕ).all fun e =>
                if a + b + c + d + e ≤ 7 then
                  ([1, 2, 3] : List ℕ).all fun f =>
                    if a + b + c + d + e + f ≤ 8 then
                      (a == 3 && b == 1 && c == 1 && d == 1 && e == 1 && f == 1) ||
                      (a == 1 && b == 1 && c == 1 && d == 2 && e == 1 && f == 2) ||
                      bezoutTable6.any (fun r =>
                        r.a == a && r.b == b && r.c == c && r.d == d && r.e == e && r.f == f)
                    else true
                else true
            else true
        else true
    else true

private theorem checkCover4_ok : checkCover4 = true := by decide
private theorem checkCover6_ok : checkCover6 = true := by decide

private theorem mem_one_to_five {x : ℕ} (h1 : 1 ≤ x) (h5 : x ≤ 5) :
    x ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
  have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem mem_one_to_three {x : ℕ} (h1 : 1 ≤ x) (h3 : x ≤ 3) :
    x ∈ ([1, 2, 3] : List ℕ) := by
  have : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with rfl | rfl | rfl <;> decide

private theorem bezoutTable4_covers (a b c d : Fin 6)
    (ha : 1 ≤ a.1) (hb : 1 ≤ b.1) (hc : 1 ≤ c.1) (hd : 1 ≤ d.1)
    (hsum : a.1 + b.1 + c.1 + d.1 ≤ 8) :
    (a.1 = 2 ∧ b.1 = 1 ∧ c.1 = 1 ∧ d.1 = 1) ∨
    (a.1 = 1 ∧ b.1 = 3 ∧ c.1 = 1 ∧ d.1 = 2) ∨
    bezoutTable4.any (fun r => r.a == a.1 && r.b == b.1 && r.c == c.1 && r.d == d.1) = true := by
  have h1 := List.all_eq_true.mp checkCover4_ok a.1 (mem_one_to_five ha (by omega))
  have h2 := List.all_eq_true.mp h1 b.1 (mem_one_to_five hb (by omega))
  have hab : a.1 + b.1 ≤ 6 := by omega
  simp only [hab, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 c.1 (mem_one_to_five hc (by omega))
  have habc : a.1 + b.1 + c.1 ≤ 7 := by omega
  simp only [habc, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 d.1 (mem_one_to_five hd (by omega))
  simp only [hsum, ↓reduceIte] at h4
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h4
  rcases h4 with (⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩ | ⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩) | hany
  · exact Or.inl ⟨h1', h2', h3', h4'⟩
  · exact Or.inr (Or.inl ⟨h1', h2', h3', h4'⟩)
  · exact Or.inr (Or.inr hany)

private theorem bezoutTable6_covers (a b c d e f : Fin 4)
    (ha : 1 ≤ a.1) (hb : 1 ≤ b.1) (hc : 1 ≤ c.1) (hd : 1 ≤ d.1) (he : 1 ≤ e.1) (hf : 1 ≤ f.1)
    (hsum : a.1 + b.1 + c.1 + d.1 + e.1 + f.1 ≤ 8) :
    (a.1 = 3 ∧ b.1 = 1 ∧ c.1 = 1 ∧ d.1 = 1 ∧ e.1 = 1 ∧ f.1 = 1) ∨
    (a.1 = 1 ∧ b.1 = 1 ∧ c.1 = 1 ∧ d.1 = 2 ∧ e.1 = 1 ∧ f.1 = 2) ∨
    bezoutTable6.any (fun r =>
      r.a == a.1 && r.b == b.1 && r.c == c.1 && r.d == d.1 && r.e == e.1 && r.f == f.1) = true := by
  have h1 := List.all_eq_true.mp checkCover6_ok a.1 (mem_one_to_three ha (by omega))
  have h2 := List.all_eq_true.mp h1 b.1 (mem_one_to_three hb (by omega))
  have hab : a.1 + b.1 ≤ 4 := by omega
  simp only [hab, ↓reduceIte] at h2
  have h3 := List.all_eq_true.mp h2 c.1 (mem_one_to_three hc (by omega))
  have habc : a.1 + b.1 + c.1 ≤ 5 := by omega
  simp only [habc, ↓reduceIte] at h3
  have h4 := List.all_eq_true.mp h3 d.1 (mem_one_to_three hd (by omega))
  have habcd : a.1 + b.1 + c.1 + d.1 ≤ 6 := by omega
  simp only [habcd, ↓reduceIte] at h4
  have h5 := List.all_eq_true.mp h4 e.1 (mem_one_to_three he (by omega))
  have habcde : a.1 + b.1 + c.1 + d.1 + e.1 ≤ 7 := by omega
  simp only [habcde, ↓reduceIte] at h5
  have h6 := List.all_eq_true.mp h5 f.1 (mem_one_to_three hf (by omega))
  simp only [hsum, ↓reduceIte] at h6
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h6
  rcases h6 with (⟨⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩, h6'⟩ |
      ⟨⟨⟨⟨⟨h1', h2'⟩, h3'⟩, h4'⟩, h5'⟩, h6'⟩) | hany
  · exact Or.inl ⟨h1', h2', h3', h4', h5', h6'⟩
  · exact Or.inr (Or.inl ⟨h1', h2', h3', h4', h5', h6'⟩)
  · exact Or.inr (Or.inr hany)

private theorem conjDQDilworth_m4_le_eight {α : Fin 4 → ℕ} (hα : ∀ i, 1 ≤ α i)
    (hsum : ∑ i : Fin 4, α i ≤ 8) {θ : ℝ}
    (hθ : θ ∉ GoogleSpec.distSignlessLapTrivialSet α) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ ≤
      GoogleSpec.dilworthNumber (GoogleSpec.cGraph α) := by
  have hsum4 : α 0 + α 1 + α 2 + α 3 ≤ 8 := by
    simpa [Fin.sum_univ_four, add_assoc] using hsum
  have h0 : 1 ≤ α 0 := hα 0
  have h1 : 1 ≤ α 1 := hα 1
  have h2 : 1 ≤ α 2 := hα 2
  have h3 : 1 ≤ α 3 := hα 3
  have hα_eq : α = ![α 0, α 1, α 2, α 3] := by
    funext i; fin_cases i <;> rfl
  rcases bezoutTable4_covers ⟨α 0, by omega⟩ ⟨α 1, by omega⟩ ⟨α 2, by omega⟩ ⟨α 3, by omega⟩
      h0 h1 h2 h3 hsum4 with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ | hany
  · dsimp only at e0 e1 e2 e3
    have hα_val : α = ![2, 1, 1, 1] := by rw [hα_eq, e0, e1, e2, e3]
    subst hα_val
    have htriv4 : ((4 : ℤ) : ℝ) ∈ GoogleSpec.distSignlessLapTrivialSet ![2, 1, 1, 1] := by
      refine ⟨0, by decide, Or.inl ⟨by decide, ?_⟩⟩
      have htr : GoogleSpec.blockTransmission ![2, 1, 1, 1] 0 = 5 := by decide
      rw [htr]; norm_num
    exact conjDQDilworth_of_trivial_double_root (by decide) ⟨2, rfl⟩
      (fun i => by fin_cases i <;> decide) 4 [33, -14, 1] [-2] [-7, 1]
      htriv4 (by decide) (by decide) hθ
  · dsimp only at e0 e1 e2 e3
    have hα_val : α = ![1, 3, 1, 2] := by rw [hα_eq, e0, e1, e2, e3]
    subst hα_val
    have hdil : 2 ≤ GoogleSpec.dilworthNumber (GoogleSpec.cGraph ![1, 3, 1, 2]) := by
      apply two_le_google_dilworthNumber_of_incomp
        (u := ⟨0, ⟨0, by decide⟩⟩) (v := ⟨3, ⟨0, by decide⟩⟩)
      · intro h
        have h1 : (GoogleSpec.cGraph ![1, 3, 1, 2]).Adj ⟨0, ⟨0, by decide⟩⟩ ⟨3, ⟨1, by decide⟩⟩ := by decide
        have := h ⟨3, ⟨1, by decide⟩⟩ h1
        exact absurd this (by decide)
      · intro h
        have h1 : (GoogleSpec.cGraph ![1, 3, 1, 2]).Adj ⟨3, ⟨0, by decide⟩⟩ ⟨2, ⟨0, by decide⟩⟩ := by decide
        have := h ⟨2, ⟨0, by decide⟩⟩ h1
        exact absurd this (by decide)
    have hqr : (toPoly [100, -23, 1]).eval ((8 : ℤ) : ℝ) ≠ 0 := by
      simp [toPoly]; norm_num
    exact conjDQDilworth_of_double_root_ge_two (by decide) ⟨2, rfl⟩
      (fun i => by fin_cases i <;> decide) 8 [100, -23, 1] [-4] [-23, 2]
      (by decide) (by decide) hqr hdil hθ
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨r, hmem, heq⟩
    dsimp only at heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
    have hcert := List.all_eq_true.mp bezoutTable4_valid r hmem
    have hα_val : α = ![r.a, r.b, r.c, r.d] := by rw [hα_eq, ← ha, ← hb, ← hc, ← hd]
    rw [hα_val] at hα hθ ⊢
    exact conjDQDilworth_of_bezoutCert (by decide) ⟨2, rfl⟩ hα r.u r.v hcert hθ

private theorem conjDQDilworth_m6_le_eight {α : Fin 6 → ℕ} (hα : ∀ i, 1 ≤ α i)
    (hsum : ∑ i : Fin 6, α i ≤ 8) {θ : ℝ}
    (hθ : θ ∉ GoogleSpec.distSignlessLapTrivialSet α) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ ≤
      GoogleSpec.dilworthNumber (GoogleSpec.cGraph α) := by
  have hsum6 : α 0 + α 1 + α 2 + α 3 + α 4 + α 5 ≤ 8 := by
    simpa [Fin.sum_univ_six, add_assoc] using hsum
  have h0 : 1 ≤ α 0 := hα 0
  have h1 : 1 ≤ α 1 := hα 1
  have h2 : 1 ≤ α 2 := hα 2
  have h3 : 1 ≤ α 3 := hα 3
  have h4 : 1 ≤ α 4 := hα 4
  have h5 : 1 ≤ α 5 := hα 5
  have hα_eq : α = ![α 0, α 1, α 2, α 3, α 4, α 5] := by
    funext i; fin_cases i <;> rfl
  rcases bezoutTable6_covers ⟨α 0, by omega⟩ ⟨α 1, by omega⟩ ⟨α 2, by omega⟩
      ⟨α 3, by omega⟩ ⟨α 4, by omega⟩ ⟨α 5, by omega⟩
      h0 h1 h2 h3 h4 h5 hsum6 with
      ⟨e0, e1, e2, e3, e4, e5⟩ | ⟨e0, e1, e2, e3, e4, e5⟩ | hany
  · dsimp only at e0 e1 e2 e3 e4 e5
    have hα_val : α = ![3, 1, 1, 1, 1, 1] := by rw [hα_eq, e0, e1, e2, e3, e4, e5]
    subst hα_val
    have htriv8 : ((8 : ℤ) : ℝ) ∈ GoogleSpec.distSignlessLapTrivialSet ![3, 1, 1, 1, 1, 1] := by
      refine ⟨0, by decide, Or.inl ⟨by decide, ?_⟩⟩
      have htr : GoogleSpec.blockTransmission ![3, 1, 1, 1, 1, 1] 0 = 9 := by decide
      rw [htr]; norm_num
    exact conjDQDilworth_of_trivial_double_root (by decide) ⟨3, rfl⟩
      (fun i => by fin_cases i <;> decide) 8 [9212, -4144, 663, -44, 1] [-5254246, 897268, -34324] [-11682272, 3510747, -318708, 8581]
      htriv8 (by decide) (by decide) hθ
  · dsimp only at e0 e1 e2 e3 e4 e5
    have hα_val : α = ![1, 1, 1, 2, 1, 2] := by rw [hα_eq, e0, e1, e2, e3, e4, e5]
    subst hα_val
    have hdil : 2 ≤ GoogleSpec.dilworthNumber (GoogleSpec.cGraph ![1, 1, 1, 2, 1, 2]) := by
      apply two_le_google_dilworthNumber_of_incomp
        (u := ⟨0, ⟨0, by decide⟩⟩) (v := ⟨3, ⟨0, by decide⟩⟩)
      · intro h
        have h1 : (GoogleSpec.cGraph ![1, 1, 1, 2, 1, 2]).Adj ⟨0, ⟨0, by decide⟩⟩ ⟨3, ⟨1, by decide⟩⟩ := by decide
        have := h ⟨3, ⟨1, by decide⟩⟩ h1
        exact absurd this (by decide)
      · intro h
        have h1 : (GoogleSpec.cGraph ![1, 1, 1, 2, 1, 2]).Adj ⟨3, ⟨0, by decide⟩⟩ ⟨2, ⟨0, by decide⟩⟩ := by decide
        have := h ⟨2, ⟨0, by decide⟩⟩ h1
        exact absurd this (by decide)
    have hqr : (toPoly [11912, -4852, 716, -45, 1]).eval ((8 : ℤ) : ℝ) ≠ 0 := by
      simp [toPoly]; norm_num
    exact conjDQDilworth_of_double_root_ge_two (by decide) ⟨3, rfl⟩
      (fun i => by fin_cases i <;> decide) 8 [11912, -4852, 716, -45, 1] [-10933279, 2068055, -85076] [-26842016, 8088453, -756290, 21269]
      (by decide) (by decide) hqr hdil hθ
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨r, hmem, heq⟩
    dsimp only at heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩, hf⟩
    have hcert := List.all_eq_true.mp bezoutTable6_valid r hmem
    have hα_val : α = ![r.a, r.b, r.c, r.d, r.e, r.f] := by rw [hα_eq, ← ha, ← hb, ← hc, ← hd, ← he, ← hf]
    rw [hα_val] at hα hθ ⊢
    exact conjDQDilworth_of_bezoutCert (by decide) ⟨3, rfl⟩ hα r.u r.v hcert hθ

/-! ### 3. Main Minimality and Uniqueness Theorems -/

/-- **Strict Order-8 Minimality**: Conjecture 5.5 (`GoogleSpec.ConjDQDilworth`) holds for EVERY
connected `C`-graph on `n ≤ 7` vertices (`63` graphs total), proving that our `8`-vertex witness
`C(1, 1, 1, 1, 1, 1, 1, 1)` attains the exact minimum possible counterexample order. -/
theorem conjDQDilworth_of_card_le_seven {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) (hcard : ∑ i : Fin m, α i ≤ 7) {θ : ℝ}
    (hθ : θ ∉ GoogleSpec.distSignlessLapTrivialSet α) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ ≤
      GoogleSpec.dilworthNumber (GoogleSpec.cGraph α) := by
  have hm_le : m ≤ ∑ i : Fin m, α i := by
    calc
      m = ∑ _i : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin m, α i := Finset.sum_le_sum fun i _ => hα i
  rcases hm_even with ⟨k, hk⟩
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · subst hk
    exact conjDQDilworth_of_m_eq_two hα hθ
  · subst hk
    exact conjDQDilworth_m4_le_eight hα (Nat.le_trans hcard (by decide)) hθ
  · subst hk
    exact conjDQDilworth_m6_le_eight hα (Nat.le_trans hcard (by decide)) hθ

/-- **Uniqueness up to Order 8**: Out of all `127` connected `C`-graphs on `n ≤ 8` vertices,
any counterexample to `GoogleSpec.ConjDQDilworth` MUST have `m = 8` and `∀ i, α i = 1`
(i.e. `C(1, 1, 1, 1, 1, 1, 1, 1)` is the unique counterexample with at most `8` vertices). -/
theorem unique_counterexample_of_card_le_eight {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) (hcard : ∑ i : Fin m, α i ≤ 8)
    (hviol : ∃ θ : ℝ, θ ∉ GoogleSpec.distSignlessLapTrivialSet α ∧
      GoogleSpec.dilworthNumber (GoogleSpec.cGraph α) <
        (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ) :
    m = 8 ∧ ∀ i : Fin m, α i = 1 := by
  have hm_le : m ≤ ∑ i : Fin m, α i := by
    calc
      m = ∑ _i : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ i : Fin m, α i := Finset.sum_le_sum fun i _ => hα i
  rcases hm_even with ⟨k, hk⟩
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hviol with ⟨θ, hθ, hlt⟩
  rcases hk_cases with rfl | rfl | rfl | rfl
  · subst hk
    exact absurd hlt (not_lt.mpr (conjDQDilworth_of_m_eq_two hα hθ))
  · subst hk
    exact absurd hlt (not_lt.mpr (conjDQDilworth_m4_le_eight hα hcard hθ))
  · subst hk
    exact absurd hlt (not_lt.mpr (conjDQDilworth_m6_le_eight hα hcard hθ))
  · subst hk
    refine ⟨rfl, fun i => ?_⟩
    by_contra hne
    have hge2 : 2 ≤ α i := by have := hα i; omega
    have hsum_ge9 : 9 ≤ ∑ j : Fin (4 + 4), α j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : (Finset.univ.erase i : Finset (Fin (4 + 4))).card ≤
          ∑ j ∈ Finset.univ.erase i, α j := by
        calc
          _ = ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) := by simp
          _ ≤ ∑ j ∈ Finset.univ.erase i, α j := Finset.sum_le_sum fun j _ => hα j
      have hcard_er : (Finset.univ.erase i : Finset (Fin (4 + 4))).card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      omega
    omega

end Paper.Minimality
