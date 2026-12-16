module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Factorization.Divisors

@[expose] public section

namespace Nat

/-- A natural number is composite if it is greater than `1` and is not prime. -/
def Composite (n : ℕ) : Prop :=
  1 < n ∧ ¬ Nat.Prime n

instance instDecidableComposite (n : ℕ) : Decidable (Nat.Composite n) :=
  inferInstanceAs (Decidable (1 < n ∧ ¬ Nat.Prime n))

end Nat

namespace Paper

/-- The simultaneous jump conditions from the introduction:
`φ(n + 12) = φ(n) + 12` and `σ₁(n + 12) = σ₁(n) + 12`. -/
def JumpConditions (n : ℕ) : Prop :=
  Nat.totient (n + 12) = Nat.totient n + 12 ∧
    ArithmeticFunction.sigma 1 (n + 12) = ArithmeticFunction.sigma 1 n + 12

instance instDecidableJumpConditions (n : ℕ) : Decidable (JumpConditions n) :=
  inferInstanceAs
    (Decidable
      (Nat.totient (n + 12) = Nat.totient n + 12 ∧
        ArithmeticFunction.sigma 1 (n + 12) = ArithmeticFunction.sigma 1 n + 12))

/-- A prime quadruplet is a prime tuple of the form
`(p, p + 2, p + 6, p + 8)` (Section 2). -/
def PrimeQuadruplet (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 8)

instance instDecidablePrimeQuadruplet (p : ℕ) : Decidable (PrimeQuadruplet p) :=
  inferInstanceAs
    (Decidable
      (Nat.Prime p ∧ Nat.Prime (p + 2) ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 8)))

/-- McCranie's conjecture from the introduction: every composite integer satisfying
both jump conditions is `p(p + 8)` for a prime quadruplet beginning at some `p ≥ 5`. -/
def McCranieConjecture : Prop :=
  ∀ n : ℕ, Nat.Composite n → JumpConditions n →
    ∃ p : ℕ, 5 ≤ p ∧ PrimeQuadruplet p ∧ n = p * (p + 8)

/-- A concrete non-degenerate instance of the principal predicates and semiprime
factorization hypotheses. -/
theorem nonvacuity_witness :
    Nat.Composite 65 ∧ JumpConditions 65 ∧ PrimeQuadruplet 5 ∧
      Nat.Prime 5 ∧ Nat.Prime 13 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧
      5 < 13 ∧ 7 < 11 ∧ 5 * 13 + 12 = 7 * 11 := by
  decide

private lemma sigma_one_prime {p : ℕ} (hp : Nat.Prime p) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors,
    Finset.sum_pair hp.ne_one.symm]
  ring

/-- Introduction: for distinct primes `r` and `s`,
`φ(rs) = (r - 1)(s - 1)` and `σ₁(rs) = (r + 1)(s + 1)`. -/
theorem arith_mul_distinct_primes {r s : ℕ}
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hrs : r ≠ s) :
    Nat.totient (r * s) = (r - 1) * (s - 1) ∧
      ArithmeticFunction.sigma 1 (r * s) = (r + 1) * (s + 1) := by
  have hcop : Nat.Coprime r s :=
    (hr.coprime_iff_not_dvd).2 fun hdvd =>
      hrs ((hs.dvd_iff_eq hr.ne_one).mp hdvd).symm
  refine ⟨?_, ?_⟩
  · rw [Nat.totient_mul hcop, Nat.totient_prime hr, Nat.totient_prime hs]
  · rw [ArithmeticFunction.isMultiplicative_sigma.2 hcop,
      sigma_one_prime hr, sigma_one_prime hs]

private lemma quadruplet_arithmetic {p : ℕ} (hp : 5 ≤ p) :
    (p + 2 - 1) * (p + 6 - 1) = (p - 1) * (p + 8 - 1) + 12 ∧
      (p + 2 + 1) * (p + 6 + 1) = (p + 1) * (p + 8 + 1) + 12 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 5 := ⟨p - 5, by omega⟩
  rw [hq]
  constructor
  · have h1 : q + 5 + 2 - 1 = q + 6 := by omega
    have h2 : q + 5 + 6 - 1 = q + 10 := by omega
    have h3 : q + 5 - 1 = q + 4 := by omega
    have h4 : q + 5 + 8 - 1 = q + 12 := by omega
    rw [h1, h2, h3, h4]
    ring
  · have h1 : q + 5 + 2 + 1 = q + 8 := by omega
    have h2 : q + 5 + 6 + 1 = q + 12 := by omega
    have h3 : q + 5 + 1 = q + 6 := by omega
    have h4 : q + 5 + 8 + 1 = q + 14 := by omega
    rw [h1, h2, h3, h4]
    ring

/-- Introduction and Section 2: if `(p, p + 2, p + 6, p + 8)` is a prime
quadruplet with `p ≥ 5`, then `p(p + 8)` satisfies both jump conditions. -/
theorem quadruplet_jump_conditions {p : ℕ}
    (hp : 5 ≤ p) (hquad : PrimeQuadruplet p) :
    JumpConditions (p * (p + 8)) := by
  rcases hquad with ⟨hp0, hp2, hp6, hp8⟩
  have hfac : p * (p + 8) + 12 = (p + 2) * (p + 6) := by ring
  have hn := arith_mul_distinct_primes hp0 hp8 (by omega)
  have hn12 := arith_mul_distinct_primes hp2 hp6 (by omega)
  have harith := quadruplet_arithmetic hp
  unfold JumpConditions
  constructor
  · calc
      Nat.totient (p * (p + 8) + 12)
          = Nat.totient ((p + 2) * (p + 6)) := by rw [hfac]
      _ = (p + 2 - 1) * (p + 6 - 1) := hn12.1
      _ = (p - 1) * (p + 8 - 1) + 12 := harith.1
      _ = Nat.totient (p * (p + 8)) + 12 := by rw [hn.1]
  · calc
      ArithmeticFunction.sigma 1 (p * (p + 8) + 12)
          = ArithmeticFunction.sigma 1 ((p + 2) * (p + 6)) := by rw [hfac]
      _ = (p + 2 + 1) * (p + 6 + 1) := hn12.2
      _ = (p + 1) * (p + 8 + 1) + 12 := harith.2
      _ = ArithmeticFunction.sigma 1 (p * (p + 8)) + 12 := by rw [hn.2]

private lemma sub_one_mul_add_sum {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (p - 1) * (q - 1) + (p + q) = p * q + 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 2 := ⟨p - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 2 := ⟨q - 2, by omega⟩
  have ha : a + 2 - 1 = a + 1 := by omega
  have hb : b + 2 - 1 = b + 1 := by omega
  rw [ha, hb]
  ring

private lemma add_one_mul_eq (p q : ℕ) :
    (p + 1) * (q + 1) = p * q + (p + q) + 1 := by
  ring

/-- Reduction used in Theorem `thm:semiprime-char`: if `pq` and `p'q'` are
products of distinct primes and `pq + 12 = p'q'`, then the two jump conditions
for `pq` hold if and only if the two factor pairs have equal sums. -/
theorem shifted_semiprime_jumps_iff_sum_eq {p q p' q' : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hp' : Nat.Prime p') (hq' : Nat.Prime q') (hpq' : p' ≠ q')
    (hshift : p * q + 12 = p' * q') :
    JumpConditions (p * q) ↔ p + q = p' + q' := by
  have h1 := arith_mul_distinct_primes hp hq hpq
  have h2 := arith_mul_distinct_primes hp' hq' hpq'
  have hsub := sub_one_mul_add_sum hp.two_le hq.two_le
  have hsub' := sub_one_mul_add_sum hp'.two_le hq'.two_le
  have hadd := add_one_mul_eq p q
  have hadd' := add_one_mul_eq p' q'
  unfold JumpConditions
  constructor
  · rintro ⟨hφ, _⟩
    rw [hshift, h2.1, h1.1] at hφ
    omega
  · intro hsum
    constructor
    · rw [hshift, h2.1, h1.1]
      omega
    · rw [hshift, h2.2, h1.2]
      omega

private lemma prime_odd_of_two_lt {r : ℕ} (hr : Nat.Prime r) (hr2 : 2 < r) :
    Odd r := by
  rcases hr.eq_two_or_odd with rfl | hmod
  · omega
  · exact ⟨r / 2, by omega⟩

private lemma not_prime_add_odd {p a : ℕ} (hp : Nat.Prime p)
    (hp2 : 2 < p) (ha : Odd a) : ¬ Nat.Prime (p + a) := by
  have hpOdd : Odd p := prime_odd_of_two_lt hp hp2
  rcases hpOdd with ⟨u, hu⟩
  rcases ha with ⟨v, hv⟩
  intro hprime
  rcases hprime.eq_two_or_odd with htwo | hmod
  · omega
  · omega

/-- Converse factorization argument for Theorem `thm:semiprime-char`: equal sums
and a product increase of `12` force the ordered prime factors to be
`p, p + 8, p + 2, p + 6`, with `p ≥ 5`. -/
theorem prime_factor_shift_classification {p q p' q' : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hp' : Nat.Prime p') (hq' : Nat.Prime q') (hpq' : p' < q')
    (hshift : p * q + 12 = p' * q')
    (hsum : p + q = p' + q') :
    5 ≤ p ∧ q = p + 8 ∧ p' = p + 2 ∧ q' = p + 6 := by
  have hqrel : (q : ℤ) = (p' : ℤ) + (q' : ℤ) - (p : ℤ) := by
    have hsumZ : (p : ℤ) + (q : ℤ) = (p' : ℤ) + (q' : ℤ) := by
      exact_mod_cast hsum
    linarith
  have hfac : ((p' : ℤ) - (p : ℤ)) * ((q' : ℤ) - (p : ℤ)) = 12 := by
    calc
      ((p' : ℤ) - (p : ℤ)) * ((q' : ℤ) - (p : ℤ))
          = (p' : ℤ) * (q' : ℤ) - (p : ℤ) * (q : ℤ) := by
            rw [hqrel]
            ring
      _ = 12 := by
        have hshiftZ :
            (p : ℤ) * (q : ℤ) + 12 = (p' : ℤ) * (q' : ℤ) := by
          exact_mod_cast hshift
        linarith
  have hpp' : p < p' := by
    by_contra h
    have hq' : p < q' := by omega
    have hnonpos :
        ((p' : ℤ) - (p : ℤ)) * ((q' : ℤ) - (p : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    linarith
  obtain ⟨a, ha⟩ : ∃ a, p' = p + a := ⟨p' - p, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, q' = p + b := ⟨q' - p, by omega⟩
  have ha_pos : 0 < a := by omega
  have hab_lt : a < b := by omega
  have hab : a * b = 12 := by
    have hq_eq : q = p + a + b := by omega
    have hid : (p + a) * (p + b) = p * (p + a + b) + a * b := by ring
    rw [ha, hb, hq_eq, hid] at hshift
    omega
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    have hqOdd : Odd q := prime_odd_of_two_lt hq (by omega)
    have hp'Odd : Odd p' := prime_odd_of_two_lt hp' (by omega)
    have hq'Odd : Odd q' := prime_odd_of_two_lt hq' (by omega)
    rcases hqOdd with ⟨u, hu⟩
    rcases hp'Odd with ⟨v, hv⟩
    rcases hq'Odd with ⟨w, hw⟩
    omega
  have hp2 : 2 < p := by
    have htwo := hp.two_le
    omega
  have hcases : (a = 1 ∧ b = 12) ∨ (a = 2 ∧ b = 6) ∨ (a = 3 ∧ b = 4) := by
    have ha_le : a ≤ 3 := by
      by_contra h
      have ha4 : 4 ≤ a := by omega
      have hb5 : 5 ≤ b := by omega
      have hmul : 4 * 5 ≤ a * b := Nat.mul_le_mul ha4 hb5
      omega
    have ha_cases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases ha_cases with ha1 | ha2 | ha3
    · rw [ha1] at hab
      exact Or.inl ⟨ha1, by omega⟩
    · rw [ha2] at hab
      exact Or.inr (Or.inl ⟨ha2, by omega⟩)
    · rw [ha3] at hab
      exact Or.inr (Or.inr ⟨ha3, by omega⟩)
  rcases hcases with ⟨ha1, _⟩ | ⟨ha2, hb2⟩ | ⟨ha3, _⟩
  · exfalso
    have hnot : ¬ Nat.Prime (p + a) :=
      not_prime_add_odd hp hp2 ⟨0, by omega⟩
    apply hnot
    rw [← ha]
    exact hp'
  · have hp'_eq : p' = p + 2 := by omega
    have hq'_eq : q' = p + 6 := by omega
    have hq_eq : q = p + 8 := by omega
    have hp5 : 5 ≤ p := by
      have hp_cases : p = 3 ∨ 5 ≤ p := by
        rcases prime_odd_of_two_lt hp hp2 with ⟨u, hu⟩
        omega
      rcases hp_cases with hp3 | hle
      · exfalso
        have hnot : ¬ Nat.Prime 9 := by decide
        apply hnot
        have hq'9 : q' = 9 := by omega
        rw [← hq'9]
        exact hq'
      · exact hle
    exact ⟨hp5, hq_eq, hp'_eq, hq'_eq⟩
  · exfalso
    have hnot : ¬ Nat.Prime (p + a) :=
      not_prime_add_odd hp hp2 ⟨1, by omega⟩
    apply hnot
    rw [← ha]
    exact hp'

/-- Section 2, Theorem `thm:semiprime-char`: for ordered prime factorizations
`pq` and `p'q'` satisfying `pq + 12 = p'q'`, the jump conditions hold exactly
when the factors form the prime quadruplet `(p, p + 2, p + 6, p + 8)`. -/
theorem semiprime_jump_characterization {p q p' q' : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hp' : Nat.Prime p') (hq' : Nat.Prime q') (hpq' : p' < q')
    (hshift : p * q + 12 = p' * q') :
    JumpConditions (p * q) ↔
      5 ≤ p ∧ q = p + 8 ∧ p' = p + 2 ∧ q' = p + 6 := by
  have hne : p ≠ q := by omega
  have hne' : p' ≠ q' := by omega
  have hjump_iff :
      JumpConditions (p * q) ↔ p + q = p' + q' :=
    shifted_semiprime_jumps_iff_sum_eq hp hq hne hp' hq' hne' hshift
  constructor
  · intro hjump
    exact prime_factor_shift_classification hp hq hpq hp' hq' hpq' hshift
      (hjump_iff.mp hjump)
  · rintro ⟨_, hq_eq, hp'_eq, hq'_eq⟩
    have hsum : p + q = p' + q' := by omega
    exact hjump_iff.mpr hsum

/-- Section 2, Corollary `cor:residue`: the product associated with a prime
quadruplet beginning at `p ≥ 5` is congruent to `65` modulo `72`. -/
theorem quadruplet_product_residue {p : ℕ}
    (hp : 5 ≤ p) (hquad : PrimeQuadruplet p) :
    Nat.ModEq 72 (p * (p + 8)) 65 := by
  rcases hquad with ⟨hp0, hp2, _, _⟩
  have hodd : p % 2 = 1 := by
    rcases hp0.eq_two_or_odd with htwo | hmod
    · omega
    · exact hmod
  have hp3 : p % 3 = 2 := by
    have hnot0 : p % 3 ≠ 0 := by
      intro hmod
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp0.eq_one_or_self_of_dvd 3 hdvd with h | h
      · omega
      · omega
    have hnot1 : p % 3 ≠ 1 := by
      intro hmod
      have hmod' : (p + 2) % 3 = 0 := by omega
      have hdvd : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero hmod'
      rcases hp2.eq_one_or_self_of_dvd 3 hdvd with h | h
      · omega
      · omega
    omega
  have hp6 : p % 6 = 5 := by omega
  obtain ⟨q, hq⟩ : ∃ q, p = 6 * q + 5 := by
    refine ⟨p / 6, ?_⟩
    have hdiv := Nat.mod_add_div p 6
    omega
  have hmod : p * (p + 8) % 72 = 65 % 72 := by
    rw [hq]
    rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hident :
          (6 * q + 5) * (6 * q + 5 + 8) =
            72 * (2 * r * r + 3 * r) + 65 := by
        rw [hr]
        ring
      rw [hident]
      omega
    · have hident :
          (6 * q + 5) * (6 * q + 5 + 8) =
            72 * (2 * r * r + 5 * r + 2) + 65 := by
        rw [hr]
        ring
      rw [hident]
      omega
  exact hmod

/-- Initial transformation in the prime-power theorem: if `m = p^k + 12`
satisfies the jump conditions at `p^k`, then
`φ(m) + p^(k-1) = m` and
`σ₁(m) = m + ∑_{i < k} p^i`. -/
theorem prime_power_jump_identities {p k m : ℕ}
    (hp : Nat.Prime p) (hk : 2 ≤ k) (hm : m = p ^ k + 12)
    (hjump : JumpConditions (p ^ k)) :
    Nat.totient m + p ^ (k - 1) = m ∧
      ArithmeticFunction.sigma 1 m = m + ∑ i ∈ Finset.range k, p ^ i := by
  rcases hjump with ⟨hphi_jump, hsigma_jump⟩
  have hk1 : k - 1 + 1 = k := by omega
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hphi : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) := by
    calc
      Nat.totient (p ^ k)
          = Nat.totient (p ^ (k - 1 + 1)) := by rw [hk1]
      _ = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow_succ hp (k - 1)
  have hphi_eq : Nat.totient (p ^ k) + p ^ (k - 1) = p ^ k := by
    calc
      Nat.totient (p ^ k) + p ^ (k - 1)
          = p ^ (k - 1) * (p - 1) + p ^ (k - 1) := by rw [hphi]
      _ = p ^ (k - 1) * ((p - 1) + 1) := by ring
      _ = p ^ (k - 1) * p := by rw [hp1]
      _ = p ^ (k - 1 + 1) := (pow_succ p (k - 1)).symm
      _ = p ^ k := by rw [hk1]
  have hsigma : ArithmeticFunction.sigma 1 (p ^ k) =
      p ^ k + ∑ i ∈ Finset.range k, p ^ i := by
    calc
      ArithmeticFunction.sigma 1 (p ^ k)
          = ∑ d ∈ (p ^ k).divisors, d ^ 1 := by
            rw [ArithmeticFunction.sigma_apply]
      _ = ∑ i ∈ Finset.range (k + 1), p ^ i := by
            rw [Nat.divisors_prime_pow hp, Finset.sum_map]
            simp only [pow_one]
            rfl
      _ = ∑ i ∈ Finset.range k, p ^ i + p ^ k := by
            rw [Finset.sum_range_succ]
      _ = p ^ k + ∑ i ∈ Finset.range k, p ^ i := add_comm _ _
  constructor
  · rw [hm]
    calc
      Nat.totient (p ^ k + 12) + p ^ (k - 1)
          = (Nat.totient (p ^ k) + 12) + p ^ (k - 1) := by rw [hphi_jump]
      _ = (Nat.totient (p ^ k) + p ^ (k - 1)) + 12 := by ring
      _ = p ^ k + 12 := by rw [hphi_eq]
  · rw [hm]
    calc
      ArithmeticFunction.sigma 1 (p ^ k + 12)
          = ArithmeticFunction.sigma 1 (p ^ k) + 12 := hsigma_jump
      _ = (p ^ k + ∑ i ∈ Finset.range k, p ^ i) + 12 := by rw [hsigma]
      _ = p ^ k + 12 + ∑ i ∈ Finset.range k, p ^ i := by ring

/-- Case `p = 2` in the prime-power theorem: no power `2^k` with `k ≥ 2`
satisfies the simultaneous jump conditions. -/
theorem no_power_of_two_jump_solution {k : ℕ} (hk : 2 ≤ k) :
    ¬ JumpConditions (2 ^ k) := by
  intro hjump
  rcases eq_or_lt_of_le hk with rfl | hk'
  · exact (by decide : ¬ JumpConditions (2 ^ 2)) hjump
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    let q : ℕ := 2 ^ (j + 1) + 3
    have hm : 2 ^ (j + 3) + 12 = 4 * q := by
      dsimp [q]
      rw [show j + 3 = j + 1 + 2 by omega, pow_add]
      ring
    have hqodd : Odd q := by
      refine ⟨2 ^ j + 1, ?_⟩
      dsimp [q]
      rw [pow_succ]
      ring
    have h2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hqodd
    have hcop : Nat.Coprime 4 q := h2q.pow_left 2
    have hident :=
      prime_power_jump_identities (p := 2) (k := j + 3)
        (m := 2 ^ (j + 3) + 12) Nat.prime_two (by omega) rfl hjump
    have hsub : j + 3 - 1 = j + 2 := by omega
    have hphi := hident.1
    rw [hsub, hm] at hphi
    have hphi_four : Nat.totient 4 = 2 := by decide
    have hphi' : 2 * Nat.totient q + 2 ^ (j + 2) = 4 * q := by
      rw [Nat.totient_mul hcop, hphi_four] at hphi
      exact hphi
    have hpow : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by
      calc
        2 ^ (j + 2) = 2 ^ (j + 1 + 1) :=
          congrArg (fun n => 2 ^ n) (by omega)
        _ = 2 ^ (j + 1) * 2 := pow_succ 2 (j + 1)
        _ = 2 * 2 ^ (j + 1) := by ring
    have halg : 2 * (q + 3) + 2 ^ (j + 2) = 4 * q := by
      dsimp [q]
      rw [hpow]
      ring
    have hphi_q : Nat.totient q = q + 3 := by omega
    have hphi_le : Nat.totient q ≤ q := Nat.totient_le q
    omega

private lemma odd_of_dvd_odd {d n : ℕ} (hn : Odd n) (hd : d ∣ n) : Odd d := by
  rcases hd with ⟨q, hnq⟩
  rcases hn with ⟨r, hnr⟩
  rcases Nat.even_or_odd d with ⟨s, hs⟩ | hdodd
  · exfalso
    have hprod : n = 2 * (s * q) := by
      rw [hnq, hs]
      ring
    omega
  · exact hdodd

private lemma sum_odd_mod_two {s : Finset ℕ}
    (hs : ∀ x ∈ s, Odd x) :
    (∑ x ∈ s, x) % 2 = s.card % 2 := by
  revert hs
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro hs
    have ha_mod : a % 2 = 1 := by
      rcases hs a (Finset.mem_insert_self a s) with ⟨r, hr⟩
      omega
    have hs' : ∀ x ∈ s, Odd x :=
      fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have ih' := ih hs'
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    omega

private lemma sum_range_odd_pow_mod_two {p : ℕ} (hp : Odd p) (k : ℕ) :
    (∑ i ∈ Finset.range k, p ^ i) % 2 = k % 2 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpk : Odd (p ^ k) := hp.pow
    rcases hpk with ⟨r, hr⟩
    omega

private lemma even_card_of_involutive_no_fixed {s : Finset ℕ} (f : ℕ → ℕ)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hnofix : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  suffices h : ∀ n (t : Finset ℕ), t.card = n →
      (∀ x ∈ t, f x ∈ t) →
      (∀ x ∈ t, f (f x) = x) →
      (∀ x ∈ t, f x ≠ x) → Even t.card by
    exact h s.card s rfl hmem hinv hnofix
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht hmem hinv hnofix
    rcases Finset.eq_empty_or_nonempty t with rfl | ⟨a, ha⟩
    · simp
    · let u : Finset ℕ := t.erase a
      have hfa_t : f a ∈ t := hmem a ha
      have hfa_ne : f a ≠ a := hnofix a ha
      have hfa_u : f a ∈ u := Finset.mem_erase.mpr ⟨hfa_ne, hfa_t⟩
      let v : Finset ℕ := u.erase (f a)
      have hv_mem : ∀ x ∈ v, f x ∈ v := by
        intro x hx
        have hx_ne_fa : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hx_u : x ∈ u := Finset.mem_of_mem_erase hx
        have hx_t : x ∈ t := Finset.mem_of_mem_erase hx_u
        have hfx_ne_a : f x ≠ a := by
          intro hfx_eq_a
          have hx_eq_fa : x = f a := by
            calc
              x = f (f x) := (hinv x hx_t).symm
              _ = f a := congrArg f hfx_eq_a
          exact hx_ne_fa hx_eq_fa
        have hfx_t : f x ∈ t := hmem x hx_t
        have hfx_u : f x ∈ u := Finset.mem_erase.mpr ⟨hfx_ne_a, hfx_t⟩
        have hfx_ne_fa : f x ≠ f a := by
          intro hfx_eq_fa
          have hx_eq_a : x = a := by
            calc
              x = f (f x) := (hinv x hx_t).symm
              _ = f (f a) := congrArg f hfx_eq_fa
              _ = a := hinv a ha
          have hx_ne_a : x ≠ a := (Finset.mem_erase.mp hx_u).1
          exact hx_ne_a hx_eq_a
        exact Finset.mem_erase.mpr ⟨hfx_ne_fa, hfx_u⟩
      have hv_inv : ∀ x ∈ v, f (f x) = x := by
        intro x hx
        exact hinv x
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hv_nofix : ∀ x ∈ v, f x ≠ x := by
        intro x hx
        exact hnofix x
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have ha_not_u : a ∉ u := by
        simp [u]
      have hfa_not_v : f a ∉ v := by
        simp [v]
      have hu_card : t.card = u.card + 1 := by
        calc
          t.card = (insert a u).card := by rw [Finset.insert_erase ha]
          _ = u.card + 1 := Finset.card_insert_of_notMem ha_not_u
      have hv_card : u.card = v.card + 1 := by
        calc
          u.card = (insert (f a) v).card := by rw [Finset.insert_erase hfa_u]
          _ = v.card + 1 := Finset.card_insert_of_notMem hfa_not_v
      have hcard : t.card = v.card + 2 := by omega
      have hv_lt_n : v.card < n := by omega
      have hv_even : Even v.card :=
        ih v.card hv_lt_n v rfl hv_mem hv_inv hv_nofix
      rcases hv_even with ⟨r, hr⟩
      refine ⟨r + 1, ?_⟩
      omega

private lemma divisor_pair_properties {n d : ℕ} (hn : n ≠ 0)
    (hd : d ∈ n.divisors) :
    n / d ∈ n.divisors ∧ n / (n / d) = d := by
  rcases Nat.mem_divisors.mp hd with ⟨⟨q, hnq⟩, _⟩
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at hnq
    exact hn hnq
  have hqpos : 0 < q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hnq
    exact hn hnq
  have hdiv : n / d = q := by
    rw [hnq]
    exact Nat.mul_div_right q hdpos
  constructor
  · rw [Nat.mem_divisors]
    refine ⟨?_, hn⟩
    rw [hdiv]
    exact ⟨d, by rw [hnq]; ring⟩
  · rw [hdiv, hnq]
    exact Nat.mul_div_left d hqpos

private lemma square_of_odd_sigma {n : ℕ} (hn : Odd n)
    (hσ : Odd (ArithmeticFunction.sigma 1 n)) : IsSquare n := by
  have hsum_odd : Odd (∑ d ∈ n.divisors, d) := by
    rw [ArithmeticFunction.sigma_apply] at hσ
    simpa only [pow_one] using hσ
  have hdiv_odd : ∀ d ∈ n.divisors, Odd d := by
    intro d hd
    exact odd_of_dvd_odd hn (Nat.dvd_of_mem_divisors hd)
  have hmod : (∑ d ∈ n.divisors, d) % 2 = n.divisors.card % 2 :=
    sum_odd_mod_two hdiv_odd
  have hcard_odd : Odd n.divisors.card := by
    rcases hsum_odd with ⟨r, hr⟩
    refine ⟨n.divisors.card / 2, ?_⟩
    omega
  have hn0 : n ≠ 0 := by
    rcases hn with ⟨r, hr⟩
    omega
  by_contra hnsq
  have hmem : ∀ d ∈ n.divisors, n / d ∈ n.divisors :=
    fun d hd => (divisor_pair_properties hn0 hd).1
  have hinv : ∀ d ∈ n.divisors, n / (n / d) = d :=
    fun d hd => (divisor_pair_properties hn0 hd).2
  have hnofix : ∀ d ∈ n.divisors, n / d ≠ d := by
    intro d hd heq
    rcases Nat.mem_divisors.mp hd with ⟨⟨q, hnq⟩, _⟩
    have hdpos : 0 < d := by
      by_contra h
      have hd0 : d = 0 := by omega
      rw [hd0, zero_mul] at hnq
      exact hn0 hnq
    have hdiv : n / d = q := by
      rw [hnq]
      exact Nat.mul_div_right q hdpos
    have hqd : q = d := hdiv.symm.trans heq
    apply hnsq
    refine ⟨d, ?_⟩
    rw [hnq, hqd]
  have hcard_even : Even n.divisors.card :=
    even_card_of_involutive_no_fixed (fun d => n / d) hmem hinv hnofix
  rcases hcard_even with ⟨a, ha⟩
  rcases hcard_odd with ⟨b, hb⟩
  omega

private lemma odd_mul_self_mod_eight {a : ℕ} (ha : Odd a) :
    a * a % 8 = 1 := by
  rcases ha with ⟨q, hq⟩
  have hmod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  rcases hmod with h | h | h | h
  all_goals rw [Nat.mul_mod, h]

/-- Odd-prime, even-exponent case in the prime-power theorem. -/
theorem no_odd_prime_even_exponent_jump_solution {p k : ℕ}
    (hp : Nat.Prime p) (hpodd : Odd p) (hk : 2 ≤ k) (hkeven : Even k) :
    ¬ JumpConditions (p ^ k) := by
  intro hjump
  let m : ℕ := p ^ k + 12
  have hident :=
    prime_power_jump_identities (p := p) (k := k) (m := m) hp hk rfl hjump
  rcases hkeven with ⟨t, hkt⟩
  have hkt' : k = t + t := by omega
  have hm_odd : Odd m := by
    have hpk_odd : Odd (p ^ k) := hpodd.pow
    rcases hpk_odd with ⟨a, ha⟩
    refine ⟨a + 6, ?_⟩
    change p ^ k + 12 = 2 * (a + 6) + 1
    omega
  have hsum_mod : (∑ i ∈ Finset.range k, p ^ i) % 2 = 0 := by
    have h := sum_range_odd_pow_mod_two hpodd k
    rw [hkt'] at h ⊢
    omega
  have hsigma_mod : ArithmeticFunction.sigma 1 m % 2 = 1 := by
    rw [hident.2]
    have hm_mod : m % 2 = 1 := by
      rcases hm_odd with ⟨a, ha⟩
      omega
    omega
  have hsigma_odd : Odd (ArithmeticFunction.sigma 1 m) :=
    ⟨ArithmeticFunction.sigma 1 m / 2, by omega⟩
  have hsquare : IsSquare m := square_of_odd_sigma hm_odd hsigma_odd
  rcases hsquare with ⟨r, hr⟩
  have hr_odd : Odd r := odd_of_dvd_odd hm_odd ⟨r, hr⟩
  have hpm : p ^ k % 8 = 1 := by
    rw [hkt', pow_add]
    exact odd_mul_self_mod_eight (hpodd.pow (n := t))
  have hm_mod_eight : m % 8 = 5 := by
    change (p ^ k + 12) % 8 = 5
    rw [Nat.add_mod, hpm]
  have hr_mod_eight : m % 8 = 1 := by
    rw [hr]
    exact odd_mul_self_mod_eight hr_odd
  omega

private lemma jumpOdd_sigma_one_prime {p : ℕ} (hp : Nat.Prime p) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  ring

private lemma jumpOdd_totient_sigma_le_sq_of_sqfree :
    ∀ n : ℕ, 0 < n → (∀ r : ℕ, Nat.Prime r → ¬ r ^ 2 ∣ n) →
      Nat.totient n * ArithmeticFunction.sigma 1 n ≤ n ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hsq
    by_cases hn1 : n = 1
    · subst hn1
      simp [ArithmeticFunction.sigma_apply]
    · have hn2 : 2 ≤ n := by omega
      let r : ℕ := Nat.minFac n
      have hr : Nat.Prime r := Nat.minFac_prime (by omega)
      have hr_dvd : r ∣ n := Nat.minFac_dvd n
      let d : ℕ := n / r
      have hmul : r * d = n := Nat.mul_div_cancel' hr_dvd
      have hd_pos : 0 < d := by
        apply Nat.pos_of_ne_zero
        intro hd0
        rw [hd0, mul_zero] at hmul
        omega
      have hd_lt : d < n := by
        have h2 : 2 * d ≤ r * d := Nat.mul_le_mul_right d hr.two_le
        rw [hmul] at h2
        omega
      have hr_not_dvd_d : ¬ r ∣ d := by
        intro hrd
        rcases hrd with ⟨t, ht⟩
        apply hsq r hr
        refine ⟨t, ?_⟩
        rw [← hmul, ht]
        ring
      have hcop : Nat.Coprime r d := hr.coprime_iff_not_dvd.mpr hr_not_dvd_d
      have hdsq : ∀ s : ℕ, Nat.Prime s → ¬ s ^ 2 ∣ d := by
        intro s hs hs2
        rcases hs2 with ⟨t, ht⟩
        apply hsq s hs
        refine ⟨r * t, ?_⟩
        rw [← hmul, ht]
        ring
      have hih : Nat.totient d * ArithmeticFunction.sigma 1 d ≤ d ^ 2 :=
        ih d hd_lt hd_pos hdsq
      have hprod_le : (r - 1) * (r + 1) ≤ r ^ 2 := by
        obtain ⟨u, hu⟩ : ∃ u, r = u + 2 := ⟨r - 2, by have := hr.two_le; omega⟩
        rw [hu]
        have hsub : u + 2 - 1 = u + 1 := by omega
        rw [hsub]
        have hid : (u + 2) ^ 2 = (u + 1) * (u + 2 + 1) + 1 := by ring
        omega
      calc
        Nat.totient n * ArithmeticFunction.sigma 1 n
            = Nat.totient (r * d) * ArithmeticFunction.sigma 1 (r * d) := by rw [hmul]
        _ = ((r - 1) * Nat.totient d) * ((r + 1) * ArithmeticFunction.sigma 1 d) := by
            rw [Nat.totient_mul hcop,
              ArithmeticFunction.isMultiplicative_sigma.2 hcop,
              Nat.totient_prime hr, jumpOdd_sigma_one_prime hr]
        _ = ((r - 1) * (r + 1)) * (Nat.totient d * ArithmeticFunction.sigma 1 d) := by ring
        _ ≤ r ^ 2 * d ^ 2 := Nat.mul_le_mul hprod_le hih
        _ = (r * d) ^ 2 := by ring
        _ = n ^ 2 := by rw [hmul]

private lemma jumpOdd_geom_sum_mul_pred {p : ℕ} (hp : 2 ≤ p) :
    ∀ t : ℕ, (p - 1) * ∑ i ∈ Finset.range t, p ^ i = p ^ t - 1 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ p ^ t := Nat.one_le_pow t p (by omega)
    have hmul : (p - 1) * p ^ t + p ^ t = p ^ (t + 1) := by
      have hp1 : p - 1 + 1 = p := by omega
      calc
        (p - 1) * p ^ t + p ^ t = (p - 1 + 1) * p ^ t := by ring
        _ = p * p ^ t := by rw [hp1]
        _ = p ^ (t + 1) := (pow_succ' p t).symm
    omega

/-- Odd-prime, odd-exponent case in the prime-power theorem. -/
theorem no_odd_prime_odd_exponent_jump_solution {p k : ℕ}
    (hp : Nat.Prime p) (hpodd : Odd p) (hk : 3 ≤ k) (hkodd : Odd k) :
    ¬ JumpConditions (p ^ k) := by
  let _ := hkodd
  intro hjump
  let m : ℕ := p ^ k + 12
  have hident :=
    prime_power_jump_identities (p := p) (k := k) (m := m) hp (by omega) rfl hjump
  let P : ℕ := p ^ (k - 1)
  let A : ℕ := ∑ i ∈ Finset.range (k - 1), p ^ i
  have hk1 : k - 1 + 1 = k := by omega
  have hpP : p ^ k = p * P := by
    calc
      p ^ k = p ^ (k - 1 + 1) := by rw [hk1]
      _ = p * P := pow_succ' p (k - 1)
  have hp3 : 3 ≤ p := by
    rcases hpodd with ⟨u, hu⟩
    have hp2 := hp.two_le
    omega
  -- Case p = 3: m = 3 * (3^(k-1) + 4) with Coprime 3 (3^(k-1) + 4), giving 12 <= 8
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    have h3dvdP : 3 ∣ P := by
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      change 3 ∣ 3 ^ (k - 1)
      rw [hk2, pow_succ']
      exact dvd_mul_right 3 _
    have hm_eq : m = 3 * (P + 4) := by
      change 3 ^ k + 12 = 3 * (P + 4)
      rw [hpP]
      ring
    have hcop3 : Nat.Coprime 3 (P + 4) := by
      rw [(Nat.prime_three).coprime_iff_not_dvd]
      intro hd
      have h4 : 3 ∣ 4 := by
        have hsub := Nat.dvd_sub hd h3dvdP
        simp only [Nat.add_sub_cancel_left] at hsub
        exact hsub
      omega
    have hphi_le : Nat.totient m ≤ 2 * (P + 4) := by
      rw [hm_eq, Nat.totient_mul hcop3, Nat.totient_prime Nat.prime_three]
      have hle : Nat.totient (P + 4) ≤ P + 4 := Nat.totient_le (P + 4)
      omega
    have hphi_eq : Nat.totient m = 2 * P + 12 := by
      have h := hident.1
      change Nat.totient m + P = 3 ^ k + 12 at h
      rw [hpP] at h
      omega
    omega
  -- Case p >= 5: p does not divide 12, so m is squarefree and composite
  have hp5 : 5 ≤ p := by
    rcases hpodd with ⟨u, hu⟩
    omega
  have hP_ge : 5 ≤ P := by
    have hle : p ^ 1 ≤ p ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hle
    exact le_trans hp5 hle
  have hp_not_dvd_m : ¬ p ∣ m := by
    intro hpm
    have hppk : p ∣ p ^ k := by
      rw [hpP]
      exact dvd_mul_right p P
    have h12 : p ∣ 12 := by
      have hsub := Nat.dvd_sub hpm hppk
      simp only [m, Nat.add_sub_cancel_left] at hsub
      exact hsub
    have hle12 : p ≤ 12 := Nat.le_of_dvd (by decide) h12
    rcases hpodd with ⟨u, hu⟩
    have hp_cases : p = 5 ∨ p = 7 ∨ p = 9 ∨ p = 11 := by omega
    rcases hp_cases with rfl | rfl | rfl | rfl <;> omega
  have hm_not_prime : ¬ Nat.Prime m := by
    intro hmp
    have hphi_p : Nat.totient m = m - 1 := Nat.totient_prime hmp
    have h := hident.1
    omega
  have hno_sq : ∀ r : ℕ, Nat.Prime r → ¬ r ^ 2 ∣ m := by
    intro r hr hr2
    have hrdvd : r ∣ m := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2
    have hphi_r2 : Nat.totient (r ^ 2) = r * (r - 1) := by
      have h := Nat.totient_prime_pow_succ hr 1
      simpa using h
    have hr_phi : r ∣ Nat.totient m := by
      have h1 : r ∣ Nat.totient (r ^ 2) := by
        rw [hphi_r2]
        exact dvd_mul_right r (r - 1)
      exact dvd_trans h1 (Nat.totient_dvd_of_dvd hr2)
    have hrP : r ∣ P := by
      have hd := Nat.dvd_sub hrdvd hr_phi
      have hsub : m - Nat.totient m = P := by
        have h := hident.1
        omega
      rwa [hsub] at hd
    have hrp : r ∣ p := hr.dvd_of_dvd_pow hrP
    rcases (Nat.dvd_prime hp).mp hrp with hr1 | rfl
    · exact hr.ne_one hr1
    · exact hp_not_dvd_m hrdvd
  let q : ℕ := Nat.minFac m
  have hm2 : 2 ≤ m := by
    change 2 ≤ p ^ k + 12
    omega
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m := Nat.minFac_dvd m
  let c : ℕ := m / q
  have hmul : q * c = m := Nat.mul_div_cancel' hq_dvd
  have hc_ge2 : 2 ≤ c := by
    have hc_ne0 : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    have hc_ne1 : c ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hmul
      exact hm_not_prime (hmul ▸ hq)
    have hc_pos : 1 ≤ c := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hc_ne0)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hc_pos hc_ne1.symm)
  have hq_le_c : q ≤ c := by
    let s : ℕ := Nat.minFac c
    have hs : Nat.Prime s := Nat.minFac_prime (by omega)
    have hs_dvd_m : s ∣ m := dvd_trans (Nat.minFac_dvd c) ⟨q, by rw [mul_comm]; exact hmul.symm⟩
    have hqs : q ≤ s := Nat.minFac_le_of_dvd hs.two_le hs_dvd_m
    have hsc : s ≤ c := Nat.le_of_dvd (by omega) (Nat.minFac_dvd c)
    exact le_trans hqs hsc
  have hm_le_csq : m ≤ c ^ 2 := by
    calc
      m = q * c := hmul.symm
      _ ≤ c * c := Nat.mul_le_mul_right c hq_le_c
      _ = c ^ 2 := (sq c).symm
  have hq_not_dvd_c : ¬ q ∣ c := by
    intro hqc
    rcases hqc with ⟨t, ht⟩
    apply hno_sq q hq
    refine ⟨t, ?_⟩
    rw [← hmul, ht]
    ring
  have hcop : Nat.Coprime q c := hq.coprime_iff_not_dvd.mpr hq_not_dvd_c
  have hcsq : ∀ r : ℕ, Nat.Prime r → ¬ r ^ 2 ∣ c := by
    intro r hr hr2
    rcases hr2 with ⟨t, ht⟩
    apply hno_sq r hr
    refine ⟨q * t, ?_⟩
    rw [← hmul, ht]
    ring
  have hrec : Nat.totient c * ArithmeticFunction.sigma 1 c ≤ c ^ 2 :=
    jumpOdd_totient_sigma_le_sq_of_sqfree c (by omega) hcsq
  have hfac_add : Nat.totient m * ArithmeticFunction.sigma 1 m + c ^ 2 ≤ m ^ 2 := by
    have hq_id : (q - 1) * (q + 1) + 1 = q ^ 2 := by
      obtain ⟨u, hu⟩ : ∃ u, q = u + 2 := ⟨q - 2, by have := hq.two_le; omega⟩
      rw [hu]
      have hsub : u + 2 - 1 = u + 1 := by omega
      rw [hsub]
      ring
    have hfac :
        Nat.totient m * ArithmeticFunction.sigma 1 m ≤ ((q - 1) * (q + 1)) * c ^ 2 := by
      calc
        Nat.totient m * ArithmeticFunction.sigma 1 m
            = Nat.totient (q * c) * ArithmeticFunction.sigma 1 (q * c) := by rw [hmul]
        _ = ((q - 1) * Nat.totient c) * ((q + 1) * ArithmeticFunction.sigma 1 c) := by
            rw [Nat.totient_mul hcop,
              ArithmeticFunction.isMultiplicative_sigma.2 hcop,
              Nat.totient_prime hq, jumpOdd_sigma_one_prime hq]
        _ = ((q - 1) * (q + 1)) * (Nat.totient c * ArithmeticFunction.sigma 1 c) := by ring
        _ ≤ ((q - 1) * (q + 1)) * c ^ 2 := Nat.mul_le_mul_left _ hrec
    calc
      Nat.totient m * ArithmeticFunction.sigma 1 m + c ^ 2
          ≤ ((q - 1) * (q + 1)) * c ^ 2 + c ^ 2 := by omega
      _ = ((q - 1) * (q + 1) + 1) * c ^ 2 := by ring
      _ = q ^ 2 * c ^ 2 := by rw [hq_id]
      _ = (q * c) ^ 2 := by ring
      _ = m ^ 2 := by rw [hmul]
  have hsum : ∑ i ∈ Finset.range k, p ^ i = A + P := by
    calc
      ∑ i ∈ Finset.range k, p ^ i
          = ∑ i ∈ Finset.range (k - 1 + 1), p ^ i := by rw [hk1]
      _ = A + P := Finset.sum_range_succ _ _
  have hphi : Nat.totient m = m - P := by
    have h := hident.1
    omega
  have hsigma : ArithmeticFunction.sigma 1 m = m + A + P := by
    rw [hident.2, hsum]
    ring
  have hgeom : (p - 1) * A = P - 1 := jumpOdd_geom_sum_mul_pred (by omega) (k - 1)
  have hmdef : m = p * P + 12 := by
    change p ^ k + 12 = p * P + 12
    rw [hpP]
  have hgap : Nat.totient m * ArithmeticFunction.sigma 1 m + P = m ^ 2 + 12 * A := by
    obtain ⟨a, ha⟩ : ∃ a, p = a + 3 := ⟨p - 3, by omega⟩
    have hpred : p - 1 = a + 2 := by omega
    have hsub : (p * P + 12) - P = (a + 2) * P + 12 := by
      have hmulP : p * P = (a + 2) * P + P := by rw [ha]; ring
      omega
    have hP : P = (a + 2) * A + 1 := by
      rw [hpred] at hgeom
      omega
    rw [hphi, hsigma, hmdef, hsub, hP, ha]
    ring
  have hc_le_P : c ^ 2 ≤ P := by omega
  have hm_gt_P : P < m := by
    rw [hmdef]
    have h1 : 1 * P ≤ p * P := Nat.mul_le_mul_right P (by omega)
    omega
  omega

theorem no_prime_power_jump_solution {p k : ℕ}
    (hp : Nat.Prime p) (hk : 2 ≤ k) :
    ¬ JumpConditions (p ^ k) := by
  rcases hp.eq_two_or_odd with rfl | hpmod
  · exact no_power_of_two_jump_solution hk
  · have hpodd : Odd p := ⟨p / 2, by omega⟩
    rcases Nat.even_or_odd k with hkeven | hkodd
    · exact no_odd_prime_even_exponent_jump_solution hp hpodd hk hkeven
    · rcases hkodd with ⟨t, ht⟩
      exact no_odd_prime_odd_exponent_jump_solution hp hpodd (by omega) ⟨t, ht⟩

theorem mccranie_implies_residue
    (hconj : McCranieConjecture) {n : ℕ}
    (hn : Nat.Composite n) (hjump : JumpConditions n) :
    Nat.ModEq 72 n 65 := by
  obtain ⟨p, hp, hquad, rfl⟩ := hconj n hn hjump
  exact quadruplet_product_residue hp hquad

/-- Conditional infinitude consequence from the Introduction: assuming McCranie's
conjecture, infinitely many composite solutions to the simultaneous jump conditions
imply infinitely many prime quadruplets. -/
theorem infinitely_many_quadruplets_of_mccranie
    (hmc : McCranieConjecture)
    (hinf : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.Composite n ∧ JumpConditions n) :
    ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ PrimeQuadruplet p := by
  intro M
  obtain ⟨n, hge, hcomp, hjump⟩ := hinf (M * (M + 8) + 1)
  obtain ⟨p, _, hquad, rfl⟩ := hmc n hcomp hjump
  refine ⟨p, ?_, hquad⟩
  by_contra hlt
  have hle : p ≤ M := by omega
  have hmul : p * (p + 8) ≤ M * (M + 8) :=
    Nat.mul_le_mul hle (by omega)
  omega

/-- Concrete refutation of the printed `64 (mod 72)` typographical slip in Stephan's
earlier statement, witnessed by the smallest composite solution `n = 65`. -/
theorem not_stephan_printed_64_mod_72 :
    Nat.Composite 65 ∧ JumpConditions 65 ∧ 65 ≡ 65 [MOD 72] ∧ ¬ (65 ≡ 64 [MOD 72]) := by
  refine ⟨nonvacuity_witness.1, nonvacuity_witness.2.1, rfl, ?_⟩
  decide

end Paper
