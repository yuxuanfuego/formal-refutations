module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Finset.Insert

@[expose] public section

namespace Paper

/-- The transparent normal-form representation of `Dic_{4n}`: `(i, false)` denotes
`a^i`, while `(i, true)` denotes `a^i b`. -/
abbrev dic4nNormalForm (n : ℕ) : Type :=
  Fin (2 * n) × Bool

/-- Convenient name for the normal-form carrier of the dicyclic group. -/
abbrev Dic (n : ℕ) : Type :=
  dic4nNormalForm n

/-- Construct the canonical representative of an integer exponent modulo `m`. -/
def finMod (m : ℕ) (hm : 0 < m) (i : ℕ) : Fin m :=
  ⟨i % m, Nat.mod_lt i hm⟩

/-- Positivity of `2n` obtained from positivity of `n`. -/
abbrev twoMulPos {n : ℕ} (hn : 0 < n) : 0 < 2 * n :=
  Nat.mul_pos (Nat.zero_lt_succ 1) hn

/-- Positivity of `n` obtained from the hypothesis `3 ≤ n`. -/
abbrev threeLePos {n : ℕ} (hn : 3 ≤ n) : 0 < n :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn

/-- The identity normal form `a^0`. -/
def dicOne (n : ℕ) (hn : 0 < n) : Dic n :=
  (finMod (2 * n) (twoMulPos hn) 0, false)

/-- Multiplication in the dicyclic normal form. The four cases implement
`a^i a^j = a^(i+j)`, `a^i(a^j b) = a^(i+j)b`, `(a^i b)a^j = a^(i-j)b`,
and `(a^i b)(a^j b) = a^(i-j+n)`. -/
def dicMul (n : ℕ) (hn : 0 < n) (x y : Dic n) : Dic n :=
  match x.2, y.2 with
  | false, b =>
      (finMod (2 * n) (twoMulPos hn) (x.1.val + y.1.val), b)
  | true, false =>
      (finMod (2 * n) (twoMulPos hn) (x.1.val + 2 * n - y.1.val), true)
  | true, true =>
      (finMod (2 * n) (twoMulPos hn) (x.1.val + 2 * n - y.1.val + n), false)

/-- Inversion in the dicyclic normal form:
`(a^i)⁻¹ = a^(-i)` and `(a^i b)⁻¹ = a^(i+n)b`. -/
def dicInv (n : ℕ) (hn : 0 < n) (x : Dic n) : Dic n :=
  match x.2 with
  | false =>
      (finMod (2 * n) (twoMulPos hn) (2 * n - x.1.val), false)
  | true =>
      (finMod (2 * n) (twoMulPos hn) (x.1.val + n), true)

/-- The associativity, identity, and inverse laws for the concrete `Dic₁₂`
normal-form implementation. -/
def Dic12GroupLaws : Prop :=
  let hn : 0 < 3 := Nat.zero_lt_succ 2
  (∀ x y z : Dic 3,
      dicMul 3 hn (dicMul 3 hn x y) z =
        dicMul 3 hn x (dicMul 3 hn y z)) ∧
    (∀ x : Dic 3,
      dicMul 3 hn (dicOne 3 hn) x = x ∧
        dicMul 3 hn x (dicOne 3 hn) = x) ∧
    (∀ x : Dic 3,
      dicMul 3 hn x (dicInv 3 hn x) = dicOne 3 hn ∧
        dicMul 3 hn (dicInv 3 hn x) x = dicOne 3 hn)

theorem dic12_group_laws : Dic12GroupLaws := by
  dsimp only [Dic12GroupLaws]
  refine ⟨by decide, by decide, by decide⟩

/-- The product set `A + A = {xy : x, y ∈ A}` in `Dic_{4n}`. The binary image is
spelled out as the union of the row images, since `Finset.image₂` is not
available in this Mathlib version. -/
def sumset (n : ℕ) (hn : 0 < n) (A : Finset (Dic n)) : Finset (Dic n) :=
  A.biUnion (fun x => A.image (fun y => dicMul n hn x y))

/-- The difference set `A - A = {xy⁻¹ : x, y ∈ A}` in `Dic_{4n}`. -/
def diffset (n : ℕ) (hn : 0 < n) (A : Finset (Dic n)) : Finset (Dic n) :=
  A.biUnion (fun x => A.image (fun y => dicMul n hn x (dicInv n hn y)))

/-- A subset is MSTD precisely when its sumset is strictly larger than its
difference set. -/
abbrev IsMSTD (n : ℕ) (hn : 0 < n) (A : Finset (Dic n)) : Prop :=
  (diffset n hn A).card < (sumset n hn A).card

/-- The number `S_{Dic_{4n}}(m)` of MSTD subsets of cardinality `m`. -/
def mstdCount (n : ℕ) (hn : 0 < n) (m : ℕ) : ℕ :=
  (((Finset.univ : Finset (Dic n)).powersetCard m).filter
    (fun A => IsMSTD n hn A)).card

/-- The finite gcd `gcd {S_{Dic_{4n}}(m) : 2 ≤ m ≤ 4n}`. Counts above `4n`
are zero and therefore do not alter the displayed infinite gcd. -/
def mstdGcd (n : ℕ) (hn : 0 < n) : ℕ :=
  (Finset.Icc 2 (4 * n)).fold Nat.gcd 0 (mstdCount n hn)

/-- Exhaustive enumeration in `Dic₁₂` gives exactly `126` MSTD four-subsets. -/
theorem dic12_mstd_four_count :
    mstdCount 3 (Nat.zero_lt_succ 2) 4 = 126 := by
  decide +kernel

theorem dic12_four_count_not_dvd_twelve :
    ¬(12 ∣ mstdCount 3 (Nat.zero_lt_succ 2) 4) ∧
      ¬(4 ∣ mstdCount 3 (Nat.zero_lt_succ 2) 4) := by
  rw [dic12_mstd_four_count]
  decide

private lemma fold_gcd_dvd_member {α : Type*} [DecidableEq α] (f : α → ℕ) (s : Finset α)
    {m : α} (hm : m ∈ s) : s.fold Nat.gcd 0 f ∣ f m := by
  induction s using Finset.induction with
  | empty => simp at hm
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih hms)

/-- Every count indexed by the finite range `2 ≤ m ≤ 4n` is divisible by the
fold-defined gcd over that range. -/
theorem finite_count_gcd_dvd_member
    (n : ℕ) (hn : 0 < n) (m : ℕ) (hm : m ∈ Finset.Icc 2 (4 * n)) :
    mstdGcd n hn ∣ mstdCount n hn m := by
  unfold mstdGcd
  exact fold_gcd_dvd_member (fun k => mstdCount n hn k) (Finset.Icc 2 (4 * n)) hm

theorem dic12_witness_hypotheses : 3 ≤ 3 ∧ 0 < 3 :=
  ⟨Nat.le_refl 3, Nat.zero_lt_succ 2⟩

/-- A concrete non-vacuity witness for the parameter hypotheses of the claim. -/
theorem nonvacuity_witness :
    ∃ n : ℕ, n = 3 ∧ 3 ≤ n ∧ 0 < n := by
  exact ⟨3, rfl, Nat.le_refl 3, Nat.zero_lt_succ 2⟩

/-- The verified parameter `n = 3` witnesses failure of divisibility of the
finite gcd by `4n`. -/
theorem premise_2_false :
    ∃ (n : ℕ) (hn : 3 ≤ n),
      n = 3 ∧ ¬(4 * n ∣ mstdGcd n (threeLePos hn)) := by
  refine ⟨3, Nat.le_refl 3, rfl, ?_⟩
  intro h
  have hm : 4 ∈ Finset.Icc 2 (4 * 3) :=
    Finset.mem_Icc.mpr ⟨by decide, by decide⟩
  have hdvd :
      mstdGcd 3 (threeLePos (Nat.le_refl 3)) ∣
        mstdCount 3 (threeLePos (Nat.le_refl 3)) 4 :=
    finite_count_gcd_dvd_member 3 (threeLePos (Nat.le_refl 3)) 4 hm
  exact (dic12_four_count_not_dvd_twelve).1 (h.trans hdvd)

/-- The source claim: for every `n ≥ 3`, `4n` divides
`gcd {S_{Dic_{4n}}(m) : 2 ≤ m ≤ 4n}`. -/
def DicyclicGcdClaim : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    4 * n ∣ mstdGcd n (threeLePos hn)

/-- The verified `Dic₁₂` computation disproves the source gcd-divisibility
claim. -/
theorem dicyclic_gcd_claim_false : ¬DicyclicGcdClaim := by
  intro hclaim
  exact (fun ⟨n, hn, _, hnd⟩ => hnd (hclaim n hn)) premise_2_false

/-- The fixed-cardinality assertion: for every `n ≥ 3`, `4` divides
`S_{Dic_{4n}}(4)`. -/
def FixedFourDivisibilityClaim : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n),
    4 ∣ mstdCount n (threeLePos hn) 4

theorem paper_fixed_four_divisibility_false : ¬FixedFourDivisibilityClaim := by
  intro hclaim
  exact dic12_four_count_not_dvd_twelve.2 (hclaim 3 (Nat.le_refl 3))

end Paper
