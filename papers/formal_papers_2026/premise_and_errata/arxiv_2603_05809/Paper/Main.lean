module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Paper

/-- A coefficient state for the alternating representation of powers of `α = √3 + √2`:
when `isOdd = true` the state represents `α^k = pCoeff · √3 + qCoeff · √2`, and when
`isOdd = false` it represents `α^k = pCoeff + qCoeff · √6`. -/
structure CoeffState where
  /-- The coefficient `P_k` in the representation of `α^k`. -/
  pCoeff : ℤ
  /-- The coefficient `Q_k` in the representation of `α^k`. -/
  qCoeff : ℤ
  /-- Whether the exponent `k` is odd, i.e. whether the `√3`, `√2` form is used. -/
  isOdd : Bool
deriving DecidableEq

/-- The initial coefficient state `α^0 = 1 + 0 · √6`. -/
def coeffInit : CoeffState := { pCoeff := 1, qCoeff := 0, isOdd := false }

/-- Multiplication of a coefficient state by `α = √3 + √2`, using the paper's two
alternating formulas `(P√3 + Q√2)·α = (3P + 2Q) + (P + Q)√6` and
`(P + Q√6)·α = (P + 2Q)√3 + (P + 3Q)√2`. -/
def coeffStep (s : CoeffState) : CoeffState :=
  if s.isOdd then
    { pCoeff := 3 * s.pCoeff + 2 * s.qCoeff, qCoeff := s.pCoeff + s.qCoeff, isOdd := false }
  else
    { pCoeff := s.pCoeff + 2 * s.qCoeff, qCoeff := s.pCoeff + 3 * s.qCoeff, isOdd := true }

/-- The coefficient state of `α^k`, obtained by iterating `coeffStep` from `coeffInit`. -/
def coeffState : ℕ → CoeffState
  | 0 => coeffInit
  | k + 1 => coeffStep (coeffState k)

/-- The coefficient `P_k` of the paper, defined by `α^k = P_k √3 + Q_k √2` for odd `k`
and `α^k = P_k + Q_k √6` for even `k`. -/
def P (k : ℕ) : ℤ := (coeffState k).pCoeff

/-- The factor base `FB` listed in Section 2.1 of the paper. -/
def factorBase : List ℕ :=
  [11, 13, 29, 41, 43, 59, 71, 83, 89, 97, 109, 179, 211, 241, 337, 419, 587, 673, 881,
    1009, 1901, 3361, 3779, 4549, 5881, 8641, 9601]

/-- The residue classes modulo `1680` exempted by the nonsquare-witness clause. -/
def survivorResidues : List ℕ := [1, 3, 837, 839, 841, 843, 1677, 1679]

/-- The residue classes `±1, ±3` modulo `840` allowed by the downstream conditional. -/
def allowedResidues : List ℕ := [1, 3, 837, 839]

/-- `IsPeriodMod p t` states that `t` is a positive period of `k ↦ P k` modulo `p`. -/
def IsPeriodMod (p t : ℕ) : Prop :=
  0 < t ∧ ∀ k : ℕ, P (k + t) % (p : ℤ) = P k % (p : ℤ)

/-- The period clause of the refuted claim: for every factor-base prime the order of the
sequence `P_k mod p` divides `1680`.  The coefficient recurrence is invertible modulo `p`,
so the sequence is purely periodic and this is equivalent to the existence of a positive
period dividing `1680`. -/
def PeriodClaim : Prop :=
  ∀ p ∈ factorBase, ∃ t : ℕ, 0 < t ∧ t ∣ 1680 ∧ IsPeriodMod p t

/-- The nonsquare-witness clause of the refuted claim: every residue class `k` modulo `1680`
outside `survivorResidues` admits a factor-base prime `p` with Legendre symbol
`(P_k/p) = -1`. -/
def LegendreCoverClaim : Prop :=
  ∀ (k : ℕ), 1 ≤ k → k % 1680 ∉ survivorResidues →
    ∃ (p : ℕ) (_ : p ∈ factorBase) (hprime : Nat.Prime p),
      @legendreSym p ⟨hprime⟩ (P k) = -1

/-- The full refuted claim: the period clause conjoined with the nonsquare-witness clause. -/
def TargetClaim : Prop := PeriodClaim ∧ LegendreCoverClaim

/-- The downstream conditional: if `P_n` is an integer square, then `n` is congruent to
`±1` or `±3` modulo `840`. -/
def DownstreamClaim : Prop :=
  ∀ (n : ℕ), 1 ≤ n → IsSquare (P n) → n % 840 ∈ allowedResidues

/-- The faithful alternating coefficient iteration yields `P 4 = 49`. -/
theorem P_four_eq_forty_nine : P 4 = 49 := by
  norm_num [P, coeffState, coeffStep, coeffInit]

/-- Every entry of the factor base is a prime strictly greater than `7`. -/
theorem fb_entries_prime_and_gt_seven :
    ∀ p ∈ factorBase, Nat.Prime p ∧ 7 < p := by
  intro p hp
  simp only [factorBase, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

private lemma legendreSym_forty_nine_eq_one {p : ℕ} (hprime : Nat.Prime p) (hgt : 7 < p) :
    @legendreSym p ⟨hprime⟩ 49 = 1 := by
  have : NeZero p := ⟨hprime.ne_zero⟩
  have : Fact p.Prime := ⟨hprime⟩
  have hseven : ((7 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hle : (p : ℤ) ≤ 7 := Int.le_of_dvd (by norm_num) h
    omega
  have hfortyNine : ((49 : ℤ) : ZMod p) ≠ 0 := by
    have hsquare : ((49 : ℤ) : ZMod p) = ((7 : ℤ) : ZMod p) ^ 2 := by norm_num
    rw [hsquare]
    exact pow_ne_zero 2 hseven
  exact (legendreSym.eq_one_iff p hfortyNine).mpr ⟨(7 : ZMod p), by norm_num⟩

/-- For every factor-base prime `p`, the Legendre symbol of `P 4 = 49 = 7²` is `1`. -/
theorem fb_legendre_P_four_eq_one :
    ∀ (p : ℕ) (_ : p ∈ factorBase) (hprime : Nat.Prime p),
      @legendreSym p ⟨hprime⟩ (P 4) = 1 := by
  intro p hp hprime
  rw [P_four_eq_forty_nine]
  exact legendreSym_forty_nine_eq_one hprime (fb_entries_prime_and_gt_seven p hp).2

theorem no_fb_nonresidue_at_class_four :
    1 ≤ (4 : ℕ) ∧ (4 : ℕ) % 1680 ∉ survivorResidues ∧
      ∀ (p : ℕ) (_ : p ∈ factorBase) (hprime : Nat.Prime p),
        @legendreSym p ⟨hprime⟩ (P 4) ≠ -1 := by
  refine ⟨by norm_num, by simp [survivorResidues], ?_⟩
  intro p hp hprime
  have h := fb_legendre_P_four_eq_one p hp hprime
  rw [h]
  norm_num

theorem premise_two_false : ¬ TargetClaim := by
  rintro ⟨_, hcover⟩
  rcases no_fb_nonresidue_at_class_four with ⟨hk, hclass, hno⟩
  rcases hcover 4 hk hclass with ⟨p, hp, hprime, hsym⟩
  exact hno p hp hprime hsym

/-- The value `P 4 = 49` is an integer square, witnessed by `7`. -/
theorem P_four_is_square : IsSquare (P 4) := by
  refine ⟨7, ?_⟩
  rw [P_four_eq_forty_nine]
  norm_num

/-- The residue `4` modulo `840` is not one of `1, 3, 837, 839`. -/
theorem four_not_allowed_mod_840 : (4 : ℕ) % 840 ∉ allowedResidues := by
  simp [allowedResidues]

theorem downstream_conclusion_false : ¬ DownstreamClaim := by
  intro h
  apply four_not_allowed_mod_840
  apply h
  all_goals
    first
    | exact P_four_is_square
    | norm_num

theorem nonvacuity_witness :
    ∃ k : ℕ, 1 ≤ k ∧ k % 1680 ∉ survivorResidues ∧ IsSquare (P k) := by
  refine ⟨4, by norm_num, by simp [survivorResidues], P_four_is_square⟩

end Paper
