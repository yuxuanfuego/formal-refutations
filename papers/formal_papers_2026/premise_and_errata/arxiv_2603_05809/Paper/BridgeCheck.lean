module

public import Paper.Main
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace GoogleVerbatim

/-- The unit `u_t = (2t + 1) + 2√(t(t + 1))` in `ℤ[√(t(t + 1))]`, corresponding to
`α_t² = (√(t + 1) + √t)²`. -/
def pellUnit (t : ℤ) : ℤ√(t * (t + 1)) := ⟨2 * t + 1, 2⟩

/-- The `m`-th integer power `u_t^m` in `ℤ[√(t(t + 1))]` for `m : ℤ`. -/
def pellUnitZPow (t : ℤ) : ℤ → ℤ√(t * (t + 1))
  | Int.ofNat n => pellUnit t ^ n
  | Int.negSucc n => star (pellUnit t) ^ (n + 1)

/-- The sequence `P_k(t)`, defined by
`α_t^k = P_k(t) + Q_k(t)√(t(t + 1))` for even `k` and
`α_t^k = P_k(t)√(t + 1) + Q_k(t)√t` for odd `k`. -/
def seqP (t k : ℤ) : ℤ :=
  let z := pellUnitZPow t (k / 2)
  if k % 2 = 0 then z.re else z.re + t * z.im

/-- The sequence `Q_k(t)` paired with `seqP t k`. -/
def seqQ (t k : ℤ) : ℤ :=
  let z := pellUnitZPow t (k / 2)
  if k % 2 = 0 then z.im else z.re + (t + 1) * z.im

/-- The 27-prime factor base whose modulo-`p` periods for `P_k(2)` divide `1680`. -/
def factorBase : List ℕ :=
  [11, 13, 29, 41, 43, 59, 71, 83, 89, 97, 109, 179, 211, 241, 337, 419, 587,
    673, 881, 1009, 1901, 3361, 3779, 4549, 5881, 8641, 9601]

/-- The upstream factor base is definitionally identical to the paper's factor base. -/
theorem factorBase_eq : factorBase = Paper.factorBase := rfl
/-- Iterating the paper's coefficient step twice agrees with multiplication by
`pellUnit 2 = 5 + 2√6`. -/
private lemma coeffState_even (n : ℕ) :
    (Paper.coeffState (2 * n)).isOdd = false ∧
      (Paper.coeffState (2 * n)).pCoeff = (pellUnit 2 ^ n).re ∧
      (Paper.coeffState (2 * n)).qCoeff = (pellUnit 2 ^ n).im := by
  induction n with
  | zero =>
    simp [Paper.coeffState, Paper.coeffInit, pellUnit]
  | succ n ih =>
    have hstate :
        Paper.coeffState (2 * (n + 1)) =
          Paper.coeffStep (Paper.coeffStep (Paper.coeffState (2 * n))) := by
      rw [Nat.mul_add, Nat.mul_one]
      rfl
    rw [hstate]
    simp only [Paper.coeffStep, ih.1, ih.2.1, ih.2.2]
    refine ⟨rfl, ?_, ?_⟩
    · rw [pow_succ]
      dsimp [pellUnit]
      ring
    · rw [pow_succ]
      dsimp [pellUnit]
      ring
/-- The odd-index coefficient state is obtained from the preceding even state by the
paper's single-step formula. -/
private lemma coeffState_odd (n : ℕ) :
    (Paper.coeffState (2 * n + 1)).isOdd = true ∧
      (Paper.coeffState (2 * n + 1)).pCoeff =
        (pellUnit 2 ^ n).re + 2 * (pellUnit 2 ^ n).im ∧
      (Paper.coeffState (2 * n + 1)).qCoeff =
        (pellUnit 2 ^ n).re + 3 * (pellUnit 2 ^ n).im := by
  have heven := coeffState_even n
  have hstate :
      Paper.coeffState (2 * n + 1) =
        Paper.coeffStep (Paper.coeffState (2 * n)) := rfl
  rw [hstate]
  simp only [Paper.coeffStep, heven.1, heven.2.1, heven.2.2]
  exact ⟨rfl, rfl, rfl⟩
/-- The upstream sequence `seqP 2` agrees with the paper's coefficient sequence `P` on all
natural-number indices. -/
theorem seqP_two_nat_eq_P (k : ℕ) : seqP 2 (k : ℤ) = Paper.P k := by
  have hparity : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hparity with hk | hk
  · have hkEq : k = 2 * (k / 2) := by omega
    rw [hkEq]
    have hdiv :
        ((2 * (k / 2) : ℕ) : ℤ) / 2 = ((k / 2 : ℕ) : ℤ) := by omega
    have hmod : ((2 * (k / 2) : ℕ) : ℤ) % 2 = 0 := by omega
    have heven := coeffState_even (k / 2)
    unfold seqP
    rw [hdiv, hmod]
    simp only [pellUnitZPow, ↓reduceIte]
    change (pellUnit 2 ^ (k / 2)).re = (Paper.coeffState (2 * (k / 2))).pCoeff
    exact heven.2.1.symm
  · have hkEq : k = 2 * (k / 2) + 1 := by omega
    rw [hkEq]
    have hdiv :
        ((2 * (k / 2) + 1 : ℕ) : ℤ) / 2 = ((k / 2 : ℕ) : ℤ) := by omega
    have hmod : ((2 * (k / 2) + 1 : ℕ) : ℤ) % 2 = 1 := by omega
    have hone : (1 : ℤ) ≠ 0 := by norm_num
    have hodd := coeffState_odd (k / 2)
    unfold seqP
    rw [hdiv, hmod]
    simp only [pellUnitZPow, hone, ↓reduceIte]
    change (pellUnit 2 ^ (k / 2)).re + 2 * (pellUnit 2 ^ (k / 2)).im =
      (Paper.coeffState (2 * (k / 2) + 1)).pCoeff
    exact hodd.2.1.symm

/-- The concrete value `P_4(2) = 49`. -/
theorem seqP_two_four : seqP 2 4 = 49 := by
  change seqP 2 ((4 : ℕ) : ℤ) = 49
  rw [seqP_two_nat_eq_P, Paper.P_four_eq_forty_nine]

/-- The upstream counterexample at index `4`: `P_4(2) = 7²`, while `4` is not congruent
to `±1` or `±3` modulo `840`. -/
theorem even_index_four_isSquare :
    seqP 2 4 = (7 : ℤ) ^ 2 ∧
      ¬ (4 ≡ 1 [ZMOD 840] ∨ 4 ≡ -1 [ZMOD 840] ∨
          4 ≡ 3 [ZMOD 840] ∨ 4 ≡ -3 [ZMOD 840]) := by
  refine ⟨?_, ?_⟩
  · rw [seqP_two_four]
    norm_num
  · rintro (h | h | h | h) <;> rw [Int.ModEq] at h <;> omega

/-- The square-value counterexample at index `4`, with the modular conclusion stated
explicitly. -/
theorem even_index_four_isSquare_not_modEq_840 :
    seqP 2 4 = (7 : ℤ) ^ 2 ∧
      ¬ (4 ≡ 1 [ZMOD 840] ∨ 4 ≡ -1 [ZMOD 840] ∨
          4 ≡ 3 [ZMOD 840] ∨ 4 ≡ -3 [ZMOD 840]) :=
  even_index_four_isSquare

/-- The local Legendre-symbol refutation at class `4`, transferred to the upstream
`seqP 2` and `factorBase`. -/
theorem no_fb_nonresidue_at_class_four :
    1 ≤ (4 : ℤ) ∧
      (4 : ℤ) % 1680 ∉ ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℤ) ∧
      ∀ (p : ℕ) (_ : p ∈ factorBase) (hprime : Nat.Prime p),
        @legendreSym p ⟨hprime⟩ (seqP 2 4) ≠ -1 := by
  refine ⟨by norm_num, by simp, ?_⟩
  intro p hp hprime
  have hpPaper : p ∈ Paper.factorBase := by
    simpa only [factorBase_eq] using hp
  have hseq : seqP 2 4 = Paper.P 4 := by
    change seqP 2 ((4 : ℕ) : ℤ) = Paper.P 4
    exact seqP_two_nat_eq_P 4
  have hlocal := Paper.no_fb_nonresidue_at_class_four.2.2 p hpPaper hprime
  rw [hseq]
  exact hlocal

/-- No factor-base prime gives Jacobi symbol `-1` for `P_4(2) = 49`. -/
theorem even_index_four_no_factorBase_witness :
    ∀ p ∈ factorBase, jacobiSym (seqP 2 4) p ≠ -1 := by
  intro p _
  rw [seqP_two_four]
  have hsquare : (49 : ℤ) = 7 ^ 2 := by norm_num
  rw [hsquare, jacobiSym.pow_left]
  rcases jacobiSym.trichotomy 7 p with h | h | h <;> rw [h] <;> norm_num

/-- The Jacobi-symbol form of the factor-base witness refutation at index `4`. -/
theorem even_index_four_no_factorBase_jacobi_witness :
    ∀ p ∈ factorBase, jacobiSym (seqP 2 4) p ≠ -1 :=
  even_index_four_no_factorBase_witness
/-- The local `Paper.premise_two_false` refutation transferred to the upstream sequence
and factor base, with the nonsquare-witness clause stated for positive integer indices. -/
theorem premise_two_false :
    ¬ (Paper.PeriodClaim ∧
      ∀ k : ℤ, 1 ≤ k →
        k % 1680 ∉ ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℤ) →
        ∃ (p : ℕ) (_ : p ∈ factorBase) (hprime : Nat.Prime p),
          @legendreSym p ⟨hprime⟩ (seqP 2 k) = -1) := by
  rintro ⟨hperiod, hcover⟩
  apply Paper.premise_two_false
  refine ⟨hperiod, ?_⟩
  intro k hk hres
  have hkInt : 1 ≤ (k : ℤ) := by omega
  have hresInt :
      (k : ℤ) % 1680 ∉
        ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℤ) := by
    intro hmem
    apply hres
    simp only [Paper.survivorResidues, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    omega
  rcases hcover (k : ℤ) hkInt hresInt with ⟨p, hp, hprime, hsym⟩
  refine ⟨p, ?_, hprime, ?_⟩
  · simpa only [factorBase_eq] using hp
  · rw [← seqP_two_nat_eq_P k]
    exact hsym

/-- The unconditional square-index conclusion is false, witnessed by `n = 4` and
`x = 7`. -/
theorem not_unconditional_prop21 :
    ¬ (∀ n x : ℤ, 1 ≤ n → seqP 2 n = x ^ 2 →
      n ≡ 1 [ZMOD 840] ∨ n ≡ -1 [ZMOD 840] ∨
        n ≡ 3 [ZMOD 840] ∨ n ≡ -3 [ZMOD 840]) := by
  intro h
  exact even_index_four_isSquare.2
    (h 4 7 (by norm_num) even_index_four_isSquare.1)

/-- The unconditional factor-base nonsquare-witness cover is false, witnessed by the
positive index `k = 4`. -/
theorem not_unconditional_factorBase_cover :
    ¬ (∀ k : ℤ, 1 ≤ k →
      k % 1680 ∉ ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℤ) →
      ∃ p ∈ factorBase, jacobiSym (seqP 2 k) p = -1) := by
  intro h
  have hres :
      (4 : ℤ) % 1680 ∉
        ([1, 3, 837, 839, 841, 843, 1677, 1679] : List ℤ) := by simp
  rcases h 4 (by norm_num) hres with ⟨p, hp, hsym⟩
  exact even_index_four_no_factorBase_witness p hp hsym

/-- A concrete non-vacuity witness for the square counterexample and its excluded modular
classes. -/
theorem nonvacuity_witness :
    ∃ n x : ℤ, 1 ≤ n ∧ seqP 2 n = x ^ 2 ∧
      ¬ (n ≡ 1 [ZMOD 840] ∨ n ≡ -1 [ZMOD 840] ∨
          n ≡ 3 [ZMOD 840] ∨ n ≡ -3 [ZMOD 840]) := by
  refine ⟨4, 7, by norm_num, even_index_four_isSquare.1, even_index_four_isSquare.2⟩

end GoogleVerbatim
