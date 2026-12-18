module

public import Paper.Main
public import Paper.Empirical
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-!
# Machine-Checked Semantic Equivalence Bridge (`arXiv:2606.10331`)

This module provides a Lean 4 kernel-verified **Bridge Check** proving exact bidirectional semantic
equivalence (`Our Signature ↔ Google Signature`) between our pure-Mathlib `v4.36.0` formalization
(`Paper.Main` + `Paper.Empirical`) and the public theorem specifications of
`google-deepmind/formal-papers-2026/arxiv/2606.10331` (`Papers.arxiv_2606_10331.*`, Apache-2.0).

Every predicate in `Paper.BridgeCheck.GoogleSpec` reproduces Google's exact Lean 4 specification
(including `PaperLib.Nat.IsComposite`), and every theorem below is checked directly by Lean 4's
kernel under standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Paper.BridgeCheck

namespace GoogleSpec

/-- Exact mirror of `PaperLib.Nat.IsComposite` (`1 < m ∧ ¬ m.Prime`). -/
def IsComposite (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime

/-- Exact mirror of `Papers.arxiv_2606_10331.SatisfiesJumpConditions`. -/
def SatisfiesJumpConditions (n : ℕ) : Prop :=
  Nat.totient (n + 12) = Nat.totient n + 12 ∧
    ArithmeticFunction.sigma 1 (n + 12) = ArithmeticFunction.sigma 1 n + 12

/-- Exact mirror of `Papers.arxiv_2606_10331.IsCompositeJumpSolution`. -/
def IsCompositeJumpSolution (n : ℕ) : Prop :=
  IsComposite n ∧ SatisfiesJumpConditions n

/-- Exact mirror of `Papers.arxiv_2606_10331.IsPrimeQuadruplet`. -/
def IsPrimeQuadruplet (p : ℕ) : Prop :=
  p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime

/-- Exact mirror of `Papers.arxiv_2606_10331.McCranieConjecture`. -/
def McCranieConjecture : Prop :=
  ∀ n : ℕ, IsCompositeJumpSolution n →
    ∃ p : ℕ, 5 ≤ p ∧ IsPrimeQuadruplet p ∧ n = p * (p + 8)

/-- Exact mirror of `Papers.arxiv_2606_10331.StephanResidueConjecture`. -/
def StephanResidueConjecture : Prop :=
  ∀ n : ℕ, IsCompositeJumpSolution n → n ≡ 65 [MOD 72]

/-- Exact mirror of `Papers.arxiv_2606_10331.PrimeQuadrupletsInfinite`. -/
def PrimeQuadrupletsInfinite : Prop :=
  Set.Infinite {p : ℕ | IsPrimeQuadruplet p}

end GoogleSpec

/-! ### 1. Exact Definition Bridges (Our Predicates ⟺ Google Predicates) -/

/-- Exact equivalence: `Nat.Composite` ⟺ Google `PaperLib.Nat.IsComposite`. -/
theorem def_isComposite_iff (n : ℕ) :
    Nat.Composite n ↔ GoogleSpec.IsComposite n :=
  Iff.rfl

/-- Exact equivalence: `Paper.JumpConditions` ⟺ Google `SatisfiesJumpConditions`. -/
theorem def_jumpConditions_iff (n : ℕ) :
    Paper.JumpConditions n ↔ GoogleSpec.SatisfiesJumpConditions n :=
  Iff.rfl

/-- Exact equivalence: `Nat.Composite n ∧ Paper.JumpConditions n` ⟺ Google `IsCompositeJumpSolution n`. -/
theorem def_compositeJumpSolution_iff (n : ℕ) :
    (Nat.Composite n ∧ Paper.JumpConditions n) ↔ GoogleSpec.IsCompositeJumpSolution n :=
  Iff.rfl

/-- Exact equivalence: `Paper.PrimeQuadruplet` ⟺ Google `IsPrimeQuadruplet`. -/
theorem def_primeQuadruplet_iff (p : ℕ) :
    Paper.PrimeQuadruplet p ↔ GoogleSpec.IsPrimeQuadruplet p :=
  Iff.rfl

/-- Exact equivalence: `Paper.McCranieConjecture` ⟺ Google `McCranieConjecture`. -/
theorem def_mcCranieConjecture_iff :
    Paper.McCranieConjecture ↔ GoogleSpec.McCranieConjecture :=
  ⟨fun h n hn => h n hn.1 hn.2, fun h n hc hj => h n ⟨hc, hj⟩⟩

/-- Exact equivalence: unbounded prime quadruplet existence ⟺ Google `PrimeQuadrupletsInfinite`. -/
theorem def_primeQuadrupletsInfinite_iff :
    (∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ Paper.PrimeQuadruplet p) ↔
      GoogleSpec.PrimeQuadrupletsInfinite := by
  rw [GoogleSpec.PrimeQuadrupletsInfinite, Set.infinite_iff_exists_gt]
  constructor
  · intro h N
    obtain ⟨p, hp, hq⟩ := h (N + 1)
    exact ⟨p, hq, by omega⟩
  · intro h M
    obtain ⟨p, hq, hgt⟩ := h M
    exact ⟨p, hgt.le, hq⟩

/-! ### 2. Machine-Checked Main Theorem Bridges (`Our Theorem ⟺ Google Theorem`) -/

/-- Bridge 1 (Forward Construction): our `Paper.quadruplet_jump_conditions` signature is
logically equivalent to Google's `isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet`. -/
theorem bridge_quadruplet_forward_iff :
    (∀ p : ℕ, 5 ≤ p → Paper.PrimeQuadruplet p →
        Paper.JumpConditions (p * (p + 8))) ↔
      (∀ p : ℕ, GoogleSpec.IsPrimeQuadruplet p →
        GoogleSpec.IsCompositeJumpSolution (p * (p + 8))) :=
  ⟨fun h p hp => ⟨Paper.primeQuadruplet_composite_mul hp, h p (Paper.primeQuadruplet_five_le hp) hp⟩,
   fun h p _ hp => (h p hp).2⟩

/-- Direct derivation of Google's `isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet`
from our `Paper.quadruplet_jump_conditions`. -/
theorem google_isCompositeJumpSolution_mul_add_eight_of_isPrimeQuadruplet {p : ℕ}
    (hp : GoogleSpec.IsPrimeQuadruplet p) :
    GoogleSpec.IsCompositeJumpSolution (p * (p + 8)) :=
  ⟨Paper.primeQuadruplet_composite_mul hp,
   Paper.quadruplet_jump_conditions (Paper.primeQuadruplet_five_le hp) hp⟩

/-- Bridge 2a (Ordered Semiprime Characterization): our `Paper.semiprime_jump_characterization`
signature is equivalent to Google's `satisfiesJumpConditions_semiprime_iff`. -/
theorem bridge_semiprime_ordered_iff {n p q p' q' : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hn : n = p * q)
    (hp' : p'.Prime) (hq' : q'.Prime) (hp'q' : p' < q') (hn12 : n + 12 = p' * q') :
    (Paper.JumpConditions (p * q) ↔
        5 ≤ p ∧ q = p + 8 ∧ p' = p + 2 ∧ q' = p + 6) ↔
      (GoogleSpec.SatisfiesJumpConditions n ↔
        5 ≤ p ∧ q = p + 8 ∧ p' = p + 2 ∧ q' = p + 6 ∧ GoogleSpec.IsPrimeQuadruplet p) := by
  subst hn
  have h1 := Paper.semiprime_jump_characterization hp hq hpq hp' hq' hp'q' hn12
  constructor
  · intro h
    constructor
    · intro hj
      rcases h.mp hj with ⟨hp5, hq8, hp'2, hq'6⟩
      refine ⟨hp5, hq8, hp'2, hq'6, hp, ?_, ?_, ?_⟩
      · simpa [hp'2] using hp'
      · simpa [hq'6] using hq'
      · simpa [hq8] using hq
    · rintro ⟨hp5, hq8, hp'2, hq'6, -⟩
      exact h.mpr ⟨hp5, hq8, hp'2, hq'6⟩
  · intro _
    exact h1

private lemma exists_ordered_primes_of_isSemiprime_squarefree {n : ℕ}
    (hsemi : n.IsSemiprime) (hsq : Squarefree n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q := by
  have hn0 : n ≠ 0 := hsemi.1
  have hlen : n.primeFactorsList.length = 2 := by
    have hc := hsemi.2
    simpa [ArithmeticFunction.cardFactors_apply] using hc
  have hnodup : n.primeFactorsList.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList hn0).mp hsq
  have hsorted : n.primeFactorsList.Pairwise (· ≤ ·) :=
    (Nat.primeFactorsList_sorted n).pairwise
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn0
  cases hlist : n.primeFactorsList with
  | nil => simp [hlist] at hlen
  | cons p rest =>
    cases rest with
    | nil => simp [hlist] at hlen
    | cons q tail =>
      cases tail with
      | cons r rs => simp [hlist] at hlen
      | nil =>
        have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_self)
        have hq : q.Prime := Nat.prime_of_mem_primeFactorsList
          (hlist ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hne : p ≠ q := by
          rw [hlist, List.nodup_cons] at hnodup
          exact fun heq => hnodup.1 (by simp [heq])
        have hle : p ≤ q := by
          rw [hlist, List.pairwise_cons] at hsorted
          exact hsorted.1 q (by simp)
        have hmul : n = p * q := by
          rw [← hprod, hlist]
          simp
        exact ⟨p, q, hp, hq, lt_of_le_of_ne hle hne, hmul⟩

/-- Bridge 2b (Coordinate-Free Semiprime Characterization): direct derivation of Google's
`satisfiesJumpConditions_of_isSemiprime_squarefree_iff` from our `Paper.semiprime_jump_characterization`. -/
theorem google_satisfiesJumpConditions_of_isSemiprime_squarefree_iff {n : ℕ}
    (hn_semi : n.IsSemiprime) (hn_sq : Squarefree n)
    (hn12_semi : (n + 12).IsSemiprime) (hn12_sq : Squarefree (n + 12)) :
    GoogleSpec.SatisfiesJumpConditions n ↔
      ∃ p : ℕ, 5 ≤ p ∧ GoogleSpec.IsPrimeQuadruplet p ∧ n = p * (p + 8) := by
  obtain ⟨p, q, hp, hq, hpq, rfl⟩ :=
    exists_ordered_primes_of_isSemiprime_squarefree hn_semi hn_sq
  obtain ⟨p', q', hp', hq', hp'q', hn12⟩ :=
    exists_ordered_primes_of_isSemiprime_squarefree hn12_semi hn12_sq
  have hchar := Paper.semiprime_jump_characterization hp hq hpq hp' hq' hp'q' hn12
  constructor
  · intro hj
    rcases hchar.mp hj with ⟨hp5, hq8, hp'2, hq'6⟩
    refine ⟨p, hp5, ⟨hp, ?_, ?_, ?_⟩, ?_⟩
    · simpa [hp'2] using hp'
    · simpa [hq'6] using hq'
    · simpa [hq8] using hq
    · rw [hq8]
  · rintro ⟨r, hr5, hquad, hmul⟩
    rw [hmul]
    exact Paper.quadruplet_jump_conditions hr5 hquad

/-- Bridge 3 (Residue Mod 72): our `Paper.quadruplet_product_residue` signature is equivalent to
Google's `mul_add_eight_modEq_65_of_isPrimeQuadruplet` (since `5 ≤ p` is automatic for prime
quadruplets). -/
theorem bridge_quadruplet_residue_iff :
    (∀ p : ℕ, 5 ≤ p → Paper.PrimeQuadruplet p → p * (p + 8) ≡ 65 [MOD 72]) ↔
      (∀ p : ℕ, GoogleSpec.IsPrimeQuadruplet p → p * (p + 8) ≡ 65 [MOD 72]) :=
  ⟨fun h p hp => h p (Paper.primeQuadruplet_five_le hp) hp,
   fun h p _ hp => h p hp⟩

/-- Direct derivation of Google's `mul_add_eight_modEq_65_of_isPrimeQuadruplet` from our
`Paper.quadruplet_product_residue`. -/
theorem google_mul_add_eight_modEq_65_of_isPrimeQuadruplet {p : ℕ}
    (hp : GoogleSpec.IsPrimeQuadruplet p) :
    p * (p + 8) ≡ 65 [MOD 72] :=
  Paper.quadruplet_product_residue (Paper.primeQuadruplet_five_le hp) hp

/-- Bridge 4 (Theorem 3.1 — No Prime Power Solutions): exact equivalence between our
`Paper.no_prime_power_jump_solution`, Google's `not_satisfiesJumpConditions_prime_pow`, AND
Google's `not_isPrimePow_of_isCompositeJumpSolution`. -/
theorem bridge_no_prime_power_iff :
    (∀ p k : ℕ, Nat.Prime p → 2 ≤ k → ¬ Paper.JumpConditions (p ^ k)) ↔
      (∀ n : ℕ, GoogleSpec.IsCompositeJumpSolution n → ¬ IsPrimePow n) := by
  constructor
  · intro h n ⟨hcomp, hjump⟩ hpp
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hkpos, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hcomp
      exact hcomp.2 hp
    exact h p k hp hk2 hjump
  · intro h p k hp hk hjump
    have hcomp : GoogleSpec.IsComposite (p ^ k) := by
      refine ⟨?_, ?_⟩
      · have hp2 : 2 ≤ p := hp.two_le
        have h4 : 2 ^ 2 ≤ p ^ k :=
          le_trans (Nat.pow_le_pow_left hp2 2) (Nat.pow_le_pow_right (by omega) hk)
        omega
      · intro hpk
        have hdvd : p ∣ p ^ k := dvd_pow_self p (by omega)
        have hlt : p < p ^ k := by
          have hp1 : 1 < p := hp.one_lt
          calc
            p = p ^ 1 := (pow_one p).symm
            _ < p ^ k := Nat.pow_lt_pow_right hp1 (by omega)
        rcases hpk.eq_one_or_self_of_dvd p hdvd with h1 | hself
        · exact hp.ne_one h1
        · omega
    have hpp : IsPrimePow (p ^ k) :=
      (isPrimePow_nat_iff (p ^ k)).mpr ⟨p, k, hp, by omega, rfl⟩
    exact h (p ^ k) ⟨hcomp, hjump⟩ hpp

/-- Direct derivation of Google's `not_isPrimePow_of_isCompositeJumpSolution` from our
`Paper.no_prime_power_jump_solution`. -/
theorem google_not_isPrimePow_of_isCompositeJumpSolution {n : ℕ}
    (hn : GoogleSpec.IsCompositeJumpSolution n) :
    ¬ IsPrimePow n :=
  bridge_no_prime_power_iff.mp (fun _ _ hp hk => Paper.no_prime_power_jump_solution hp hk) n hn

/-- Bridge 5 (McCranie ⇒ Stephan Residue): exact equivalence between our
`Paper.mccranie_implies_residue` and Google's `stephanResidueConjecture_of_mcCranieConjecture`. -/
theorem bridge_mccranie_implies_stephan_iff :
    (Paper.McCranieConjecture →
        ∀ n : ℕ, Nat.Composite n → Paper.JumpConditions n → n ≡ 65 [MOD 72]) ↔
      (GoogleSpec.McCranieConjecture → GoogleSpec.StephanResidueConjecture) :=
  ⟨fun h hmc n hn => h (def_mcCranieConjecture_iff.mpr hmc) n hn.1 hn.2,
   fun h hmc n hc hj => h (def_mcCranieConjecture_iff.mp hmc) n ⟨hc, hj⟩⟩

/-- Direct derivation of Google's `stephanResidueConjecture_of_mcCranieConjecture` from our
`Paper.mccranie_implies_residue`. -/
theorem google_stephanResidueConjecture_of_mcCranieConjecture
    (hMc : GoogleSpec.McCranieConjecture) :
    GoogleSpec.StephanResidueConjecture :=
  bridge_mccranie_implies_stephan_iff.mp
    (fun h _ hc hj => Paper.mccranie_implies_residue h hc hj) hMc

/-- Bridge 6 (McCranie ⇒ Infinitude of Prime Quadruplets): exact equivalence between our
`Paper.infinitely_many_quadruplets_of_mccranie` and Google's
`primeQuadrupletsInfinite_of_mcCranieConjecture`. -/
theorem bridge_mccranie_infinitude_iff :
    (Paper.McCranieConjecture →
        (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.Composite n ∧ Paper.JumpConditions n) →
        ∀ M : ℕ, ∃ p : ℕ, M ≤ p ∧ Paper.PrimeQuadruplet p) ↔
      (GoogleSpec.McCranieConjecture →
        Set.Infinite {n : ℕ | GoogleSpec.IsCompositeJumpSolution n} →
        GoogleSpec.PrimeQuadrupletsInfinite) := by
  have hcomp_inf :
      (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Nat.Composite n ∧ Paper.JumpConditions n) ↔
        Set.Infinite {n : ℕ | GoogleSpec.IsCompositeJumpSolution n} := by
    rw [Set.infinite_iff_exists_gt]
    constructor
    · intro h N
      obtain ⟨n, hge, hc, hj⟩ := h (N + 1)
      exact ⟨n, ⟨hc, hj⟩, by omega⟩
    · intro h N
      obtain ⟨n, hn, hgt⟩ := h N
      exact ⟨n, hgt.le, hn.1, hn.2⟩
  constructor
  · intro h hmc hinf
    exact def_primeQuadrupletsInfinite_iff.mp
      (h (def_mcCranieConjecture_iff.mpr hmc) (hcomp_inf.mpr hinf))
  · intro h hmc hinf
    exact def_primeQuadrupletsInfinite_iff.mpr
      (h (def_mcCranieConjecture_iff.mp hmc) (hcomp_inf.mp hinf))

/-- Direct derivation of Google's `primeQuadrupletsInfinite_of_mcCranieConjecture` from our
`Paper.infinitely_many_quadruplets_of_mccranie`. -/
theorem google_primeQuadrupletsInfinite_of_mcCranieConjecture
    (hMc : GoogleSpec.McCranieConjecture)
    (hinf : Set.Infinite {n : ℕ | GoogleSpec.IsCompositeJumpSolution n}) :
    GoogleSpec.PrimeQuadrupletsInfinite :=
  bridge_mccranie_infinitude_iff.mp Paper.infinitely_many_quadruplets_of_mccranie hMc hinf

/-- Direct derivation of Google's converse `infinite_isCompositeJumpSolution_of_primeQuadrupletsInfinite`
from our `Paper.quadruplet_jump_conditions`. -/
theorem google_infinite_isCompositeJumpSolution_of_primeQuadrupletsInfinite
    (hquad : GoogleSpec.PrimeQuadrupletsInfinite) :
    Set.Infinite {n : ℕ | GoogleSpec.IsCompositeJumpSolution n} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpge, hq⟩ := def_primeQuadrupletsInfinite_iff.mpr hquad (N + 1)
  have hp5 : 5 ≤ p := Paper.primeQuadruplet_five_le hq
  refine ⟨p * (p + 8), ⟨Paper.primeQuadruplet_composite_mul hq, Paper.quadruplet_jump_conditions hp5 hq⟩, ?_⟩
  have hmul : p * 1 ≤ p * (p + 8) := Nat.mul_le_mul_left p (by omega)
  omega

/-- Bridge 7 (Minimality `n = 65`, Stephan `64 mod 72` Refutation & Appendix A `166` Solutions):
direct derivation of Google's empirical & boundary theorems from `Paper.Empirical`. -/
theorem google_empirical_and_appendixA_bridge :
    (∀ n < 65, ¬ GoogleSpec.IsCompositeJumpSolution n) ∧
      (¬ (∀ n : ℕ, GoogleSpec.IsCompositeJumpSolution n → n ≡ 64 [MOD 72])) ∧
      Paper.appendixASolutions.length = 166 ∧
      Paper.appendixASolutions.Pairwise (· < ·) ∧
      (∀ n ∈ Paper.appendixASolutions,
        n < 10 ^ 12 ∧
          GoogleSpec.IsCompositeJumpSolution n ∧
          n ≡ 65 [MOD 72] ∧
          n.IsSemiprime ∧
          Squarefree n) := by
  refine ⟨Paper.no_composite_jump_solution_lt_65, ?_,
    Paper.appendixASolutions_length, Paper.appendixASolutions_pairwise_lt, ?_⟩
  · intro h
    exact Paper.not_stephan_printed_64_mod_72.2.2.2
      (h 65 ⟨Paper.not_stephan_printed_64_mod_72.1, Paper.not_stephan_printed_64_mod_72.2.1⟩)
  · intro n hn
    exact ⟨Paper.appendixASolutions_lt_ten_pow_twelve n hn,
      Paper.forall_mem_appendixASolutions_composite_jump n hn,
      Paper.forall_mem_appendixASolutions_modEq_65 n hn,
      (Paper.forall_mem_appendixASolutions_isSemiprime_squarefree n hn).1,
      (Paper.forall_mem_appendixASolutions_isSemiprime_squarefree n hn).2⟩

end Paper.BridgeCheck
