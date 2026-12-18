module

public import Paper.Main
public import Mathlib.NumberTheory.AlmostPrime
public import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Minimality, Boundary Non-Redundancy, Section 4 Sieve Criterion, and Appendix A (`arXiv:2606.10331`)

Pure Mathlib `v4.36.0` verification of all remaining empirical, boundary, and algorithmic claims
from Himaghna Roy Choudhury and Shicheng Wei, *Prime Quadruplets and Jump Conditions on Arithmetic
Functions* (`arXiv:2606.10331v4`, Sections 1, 2, 4, and Appendix A):

1. Complete minimality of `n = 65` among composite jump solutions (`∀ n < 65, ¬ (Nat.Composite n ∧ JumpConditions n)`).
2. Non-redundancy and sharpness counterexamples (`n = 5` prime solution & `k = 1` sharpness,
   `n = 45` totient-only composite witness, `n = 4` smallest composite failing jumps, general
   prime pair `(p, p + 12)` witness, and prime quadruplet witnesses `5`, `11`, `¬ 3`, `¬ 7`).
3. Section 4 segmented-sieve primality criterion (`Nat.Prime n ↔ Nat.totient n = n - 1` for `2 ≤ n`,
   sharpness at `n = 0`) and complete OEIS `A007530` prefix up to `2081`.
4. Appendix A: certified kernel verification (via `norm_num`, zero `native_decide`) of all `166`
   tabulated solutions below `10 ^ 12` (`65` through `967,164,068,009`).
-/

@[expose] public section

namespace Paper

/-! ### 1. Minimality of `n = 65` Among Composite Jump Solutions -/

/-- `n = 65 = 5 * 13` is a composite integer satisfying both simultaneous jump conditions. -/
theorem composite_jump_solution_65 : Nat.Composite 65 ∧ JumpConditions 65 :=
  ⟨nonvacuity_witness.1, nonvacuity_witness.2.1⟩

/-- Exhaustive completeness below `65`: no composite integer `n < 65` satisfies both jump
conditions. -/
theorem no_composite_jump_solution_lt_65 :
    ∀ n < 65, ¬ (Nat.Composite n ∧ JumpConditions n) := by
  decide

/-- `n = 65` is the smallest composite solution to the simultaneous jump conditions. -/
theorem smallest_composite_jump_solution_65 :
    (Nat.Composite 65 ∧ JumpConditions 65) ∧
      ∀ n < 65, ¬ (Nat.Composite n ∧ JumpConditions n) :=
  ⟨composite_jump_solution_65, no_composite_jump_solution_lt_65⟩

/-! ### 2. Boundary Non-Redundancy & Sharpness Counterexamples -/

/-- Every prime `p` such that `p + 12` is also prime satisfies both jump conditions, proving that
the compositeness hypothesis is essential in McCranie's conjecture and Theorem 3.1. -/
theorem jumpConditions_of_prime_add_twelve {p : ℕ}
    (hp : Nat.Prime p) (hp12 : Nat.Prime (p + 12)) :
    JumpConditions p := by
  have hsig : ∀ q : ℕ, Nat.Prime q → ArithmeticFunction.sigma 1 q = q + 1 := by
    intro q hq
    rw [ArithmeticFunction.sigma_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm]
    simp [add_comm]
  refine ⟨?_, ?_⟩
  · rw [Nat.totient_prime hp, Nat.totient_prime hp12]
    have hp1 : 1 ≤ p := hp.one_le
    omega
  · rw [hsig p hp, hsig (p + 12) hp12]

/-- Boundary witness `n = 5`: satisfies both jump conditions (`φ(17) = φ(5) + 12`,
`σ(17) = σ(5) + 12`) yet is not composite; also shows `k ≥ 2` is sharp in Theorem 3.1 since
`5 ^ 1` satisfies `JumpConditions`. -/
theorem nonredundancy_prime_five :
    JumpConditions 5 ∧ ¬ Nat.Composite 5 ∧ JumpConditions (5 ^ 1) := by
  decide

/-- Boundary witness `n = 45`: composite and satisfies the Euler totient jump condition
`φ(45 + 12) = φ(45) + 12`, yet fails the divisor-sum jump condition `σ(45 + 12) = σ(45) + 12`,
proving that neither jump condition is redundant. -/
theorem nonredundancy_totient_only_45 :
    Nat.Composite 45 ∧
      Nat.totient (45 + 12) = Nat.totient 45 + 12 ∧
      ArithmeticFunction.sigma 1 (45 + 12) ≠ ArithmeticFunction.sigma 1 45 + 12 := by
  decide

/-- Boundary witness `n = 4`: the smallest composite integer fails the jump conditions. -/
theorem nonredundancy_composite_four :
    Nat.Composite 4 ∧ ¬ JumpConditions 4 := by
  decide

/-- Every prime quadruplet `(p, p + 2, p + 6, p + 8)` automatically satisfies `5 ≤ p`. -/
theorem primeQuadruplet_five_le {p : ℕ} (hp : PrimeQuadruplet p) : 5 ≤ p := by
  rcases hp with ⟨hp0, hp2, hp6, _⟩
  by_contra hlt
  have h2 : 2 ≤ p := hp0.two_le
  interval_cases p
  · exact absurd hp2 (by decide)
  · exact absurd hp6 (by decide)
  · exact absurd hp0 (by decide)

/-- Every prime quadruplet starts either at `p = 5` or at `p % 30 = 11`. -/
theorem primeQuadruplet_five_or_mod_thirty {p : ℕ} (hp : PrimeQuadruplet p) :
    p = 5 ∨ p % 30 = 11 := by
  have hp5 : 5 ≤ p := primeQuadruplet_five_le hp
  rcases eq_or_ne p 5 with rfl | hne5
  · exact Or.inl rfl
  · right
    rcases hp with ⟨hp0, hp2, hp6, hp8⟩
    have hgt5 : 5 < p := lt_of_le_of_ne hp5 hne5.symm
    have h2 : p % 2 = 1 := hp0.eq_two_or_odd.resolve_left (by omega)
    have h3 : p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := fun h => by
        rcases hp0.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
      have h1 : p % 3 ≠ 1 := fun h => by
        rcases hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega
      omega
    have h5 : p % 5 = 1 := by
      have h0 : p % 5 ≠ 0 := fun h => by
        rcases hp0.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
      have h3' : p % 5 ≠ 3 := fun h => by
        rcases hp2.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega
      have h4 : p % 5 ≠ 4 := fun h => by
        rcases hp6.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega
      have h2' : p % 5 ≠ 2 := fun h => by
        rcases hp8.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero (by omega)) with h' | h' <;> omega
      omega
    omega

/-- Every prime quadruplet produces a composite product `p * (p + 8)`. -/
theorem primeQuadruplet_composite_mul {p : ℕ} (hp : PrimeQuadruplet p) :
    Nat.Composite (p * (p + 8)) := by
  refine ⟨?_, Nat.not_prime_mul hp.1.ne_one hp.2.2.2.ne_one⟩
  have hp5 : 5 ≤ p := primeQuadruplet_five_le hp
  have hmul : 5 * 13 ≤ p * (p + 8) := Nat.mul_le_mul hp5 (by omega)
  omega

/-- Every prime quadruplet produces a squarefree semiprime product `p * (p + 8)`. -/
theorem primeQuadruplet_isSemiprime_squarefree {p : ℕ} (hp : PrimeQuadruplet p) :
    (p * (p + 8)).IsSemiprime ∧ Squarefree (p * (p + 8)) := by
  refine ⟨hp.1.mul_isAlmostPrime_two hp.2.2.2, ?_⟩
  refine Nat.squarefree_mul_iff.mpr ⟨?_, hp.1.squarefree, hp.2.2.2.squarefree⟩
  exact (Nat.coprime_primes hp.1 hp.2.2.2).mpr (by omega)

/-- Positive prime quadruplet witness `(5, 7, 11, 13)`. -/
theorem primeQuadruplet_5 : PrimeQuadruplet 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Positive prime quadruplet witness `(11, 13, 17, 19)`. -/
theorem primeQuadruplet_11 : PrimeQuadruplet 11 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Negative prime quadruplet witness `p = 3` (`3 + 6 = 9` is composite). -/
theorem not_primeQuadruplet_3 : ¬ PrimeQuadruplet 3 := by
  decide

/-- Negative prime quadruplet witness `p = 7` (`7 + 2 = 9` is composite). -/
theorem not_primeQuadruplet_7 : ¬ PrimeQuadruplet 7 := by
  decide

/-! ### 3. Section 4 Sieve Primality Criterion & OEIS `A007530` Prefix -/

/-- Section 4 (Algorithmic Method) primality test used by the segmented sieve: for every `n ≥ 2`,
`n` is prime if and only if `φ(n) = n - 1`. -/
theorem sieve_primality_criterion {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔ Nat.totient n = n - 1 :=
  (Nat.totient_eq_iff_prime (by omega)).symm

/-- Sharpness of `2 ≤ n` in `sieve_primality_criterion` over `ℕ`: `φ(0) = 0 = 0 - 1` even though
`0` is not prime. -/
theorem zero_totient_eq_sub_one_not_prime :
    Nat.totient 0 = 0 - 1 ∧ ¬ Nat.Prime 0 := by
  decide

/-- The complete prefix of OEIS `A007530` (initial primes of prime quadruplets) up to `2081`. -/
def a007530Prefix : List ℕ :=
  [5, 11, 101, 191, 821, 1481, 1871, 2081]

/-- Every entry in `a007530Prefix` is a verified prime quadruplet. -/
theorem forall_mem_a007530Prefix_primeQuadruplet :
    ∀ p ∈ a007530Prefix, PrimeQuadruplet p := by
  intro p hp
  dsimp only [a007530Prefix] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact False.elim (List.not_mem_nil hp)

/-- Exhaustive completeness of `a007530Prefix`: for every `p ≤ 2081`, `PrimeQuadruplet p` holds
if and only if `p ∈ a007530Prefix`. -/
theorem a007530Prefix_complete :
    ∀ p ≤ 2081, PrimeQuadruplet p ↔ p ∈ a007530Prefix := by
  intro p hp
  constructor
  · intro hq
    rcases primeQuadruplet_five_or_mod_thirty hq with rfl | hmod
    · decide
    · have hk : ∃ k < 70, p = 30 * k + 11 := ⟨p / 30, by omega, by omega⟩
      rcases hk with ⟨k, hklt, rfl⟩
      have hcomp : ∀ j < 70, 30 * j + 11 ∈ a007530Prefix ∨
          ∃ o ∈ ([0, 2, 6, 8] : List ℕ),
            ∃ d ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ),
              d < 30 * j + 11 + o ∧ (30 * j + 11 + o) % d = 0 := by
        decide
      rcases hcomp k hklt with hmem | ⟨o, ho, d, hd, hdlt, hmod0⟩
      · exact hmem
      · exfalso
        have hd1 : 1 < d := by
          have hall : ∀ x ∈ ([7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ), 1 < x := by
            decide
          exact hall d hd
        have hprime : Nat.Prime (30 * k + 11 + o) := by
          rcases List.mem_cons.mp ho with rfl | ho
          · simpa using hq.1
          rcases List.mem_cons.mp ho with rfl | ho
          · exact hq.2.1
          rcases List.mem_cons.mp ho with rfl | ho
          · exact hq.2.2.1
          rcases List.mem_cons.mp ho with rfl | ho
          · exact hq.2.2.2
          exact False.elim (List.not_mem_nil ho)
        rcases hprime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod0) with rfl | heq <;>
          omega
  · intro hmem
    exact forall_mem_a007530Prefix_primeQuadruplet p hmem

/-! ### 4. Appendix A: Complete Verification of All 166 Solutions Below `10 ^ 12` -/

/-- The `166` prime quadruplet seeds `p ∈ [5, 983441]` corresponding to Appendix A of
`arXiv:2606.10331v4`, partitioned into `8` blocks for fast kernel reduction. -/
def appendixASeedBlocks : List (List ℕ) :=
  [
    [
      5, 11, 101, 191, 821, 1481, 1871,
      2081, 3251, 3461, 5651, 9431, 13001, 15641,
      15731, 16061, 18041, 18911, 19421, 21011, 22271
    ],
    [
      25301, 31721, 34841, 43781, 51341, 55331, 62981,
      67211, 69491, 72221, 77261, 79691, 81041, 82721,
      88811, 97841, 99131, 101111, 109841, 116531, 119291
    ],
    [
      122201, 135461, 144161, 157271, 165701, 166841, 171161,
      187631, 194861, 195731, 201491, 201821, 217361, 225341,
      240041, 243701, 247601, 247991, 257861, 260411, 266681
    ],
    [
      268811, 276041, 284741, 285281, 294311, 295871, 299471,
      300491, 301991, 326141, 334421, 340931, 346391, 347981,
      354251, 358901, 361211, 375251, 388691, 389561, 392261
    ],
    [
      394811, 397541, 397751, 402131, 402761, 412031, 419051,
      420851, 427241, 442571, 444341, 452531, 463451, 465161,
      467471, 470081, 477011, 490571, 495611, 500231, 510611
    ],
    [
      518801, 536441, 536771, 539501, 549161, 559211, 563411,
      570041, 572651, 585911, 594821, 597671, 607301, 622241,
      626621, 632081, 632321, 633461, 633791, 654161, 657491
    ],
    [
      661091, 663581, 664661, 666431, 680291, 681251, 691721,
      705161, 715151, 734471, 736361, 739391, 768191, 773021,
      795791, 803441, 814061, 822161, 823721, 829721
    ],
    [
      833711, 837071, 845981, 854921, 855731, 857951, 875261,
      876011, 881471, 889871, 907391, 930071, 938051, 946661,
      954971, 958541, 959471, 976301, 978071, 983441
    ]
  ]

/-- The `166` tabulated composite jump solutions `n < 10 ^ 12` from Appendix A of
`arXiv:2606.10331v4`, partitioned into `8` blocks matching `appendixASeedBlocks`. -/
def appendixASolutionBlocks : List (List ℕ) :=
  [
    [
      65, 209, 11009, 38009,
      680609, 2205209, 3515609, 4347209,
      10595009, 12006209, 31979009, 89019209,
      169130009, 244766009, 247590209, 258084209,
      325622009, 357777209, 377330609, 441630209,
      496175609
    ],
    [
      640343009, 1006475609, 1214174009, 1917126209,
      2636309009, 3061962209, 3967110209, 4517856209,
      4829555009, 5216450609, 5969880209, 6351293009,
      6568292009, 6843425609, 7888104209, 9573644009,
      9827748209, 10224243209, 12065924009, 13580406209,
      14231297009
    ],
    [
      14934062009, 18350766209, 20783547209, 24735425609,
      27458147009, 27837254009, 29297457209, 35206893209,
      37972368209, 38312190209, 40600235009, 40733330609,
      47247543209, 50780369009, 57621602009, 59392127009,
      61308236009, 61501520009, 66494358209, 67815972209,
      71120889209
    ],
    [
      72261504209, 76200842009, 81079715009, 81387531209,
      86621319209, 87542015609, 89685275609, 90297245009,
      91200980009, 106370561009, 111840080609, 116236674209,
      119989496009, 121093560209, 125496605009, 128812799009,
      130476276209, 140816315009, 151083803009, 151760889209,
      153871830209
    ],
    [
      155878884209, 158042027009, 158209040009, 161712558209,
      162219645209, 169772841209, 175607093009, 177118931009,
      182538290009, 195872630609, 197442479009, 204787926209,
      214790537009, 216378477209, 218532875609, 220979907209,
      227543310209, 240663830609, 245634228209, 250235055209,
      260727678209
    ],
    [
      269158628009, 287773238009, 288127400609, 291065645009,
      301582197209, 312721416209, 317436462209, 324951302009,
      327933749009, 343296387209, 353816780609, 357215405609,
      368819363009, 387188840009, 392658890609, 399531447209,
      399834905609, 401277906209, 401696102009, 427931847209,
      432299675009
    ],
    [
      437046599009, 440345052209, 441779562209, 444135609209,
      462801287009, 464108375009, 478483475609, 497257677209,
      511446674009, 539453525609, 542233413209, 546704966009,
      590123558009, 597567650609, 633289682009, 645523868009,
      662701824209, 675955287209, 678522875609, 688443575609
    ],
    [
      695080701209, 700694555609, 715690620209, 730896755609,
      732282390209, 736086782009, 766088820209, 767402280209,
      776998175609, 791877515609, 823365686009, 865039505609,
      879947183009, 896174622209, 911977250609, 918808517009,
      920592275609, 953171453009, 956630705609, 967164068009
    ]
  ]

/-- The flattened list of all `166` Appendix A prime quadruplet seeds. -/
def appendixASeeds : List ℕ :=
  appendixASeedBlocks.flatten

/-- The flattened list of all `166` Appendix A composite jump solutions below `10 ^ 12`. -/
def appendixASolutions : List ℕ :=
  appendixASolutionBlocks.flatten

/-- Exact correspondence `n = p * (p + 8)` between Appendix A seeds and tabulated solutions. -/
theorem appendixASolutions_eq_map :
    appendixASolutions = appendixASeeds.map (fun p => p * (p + 8)) := by
  have hblocks :
      appendixASolutionBlocks =
        appendixASeedBlocks.map (fun b => b.map (fun p => p * (p + 8))) := by
    dsimp only [appendixASolutionBlocks, appendixASeedBlocks]
    iterate 8 refine congrArg₂ List.cons (by decide) ?_
    rfl
  dsimp only [appendixASolutions, appendixASeeds]
  rw [hblocks, List.map_flatten]

/-- Appendix A contains exactly `166` tabulated composite jump solutions. -/
theorem appendixASolutions_length : appendixASolutions.length = 166 := by
  have hlen : appendixASolutionBlocks.map List.length = [21, 21, 21, 21, 21, 21, 20, 20] := by
    dsimp only [appendixASolutionBlocks]
    iterate 8 refine congrArg₂ List.cons (by decide) ?_
    rfl
  dsimp only [appendixASolutions]
  rw [List.length_flatten, hlen]
  decide

private lemma isChain_append_lt :
    ∀ {l₁ l₂ : List ℕ}, l₁.IsChain (· < ·) → l₂.IsChain (· < ·) →
      (∀ a ∈ l₁.getLast?, ∀ b ∈ l₂.head?, a < b) →
      (l₁ ++ l₂).IsChain (· < ·)
  | [], _, _, h₂, _ => h₂
  | [a], [], h₁, _, _ => h₁
  | [a], b :: bs, _, h₂, hlink =>
      List.IsChain.cons_cons (hlink a (by simp) b (by simp)) h₂
  | a :: a' :: as, l₂, List.IsChain.cons_cons hrel h1tail, h₂, hlink => by
      have htail : ((a' :: as) ++ l₂).IsChain (· < ·) :=
        isChain_append_lt h1tail h₂ fun x hx y hy =>
          hlink x (by simpa [List.getLast?_cons_cons] using hx) y hy
      exact List.IsChain.cons_cons hrel htail

private lemma head?_flatten_of_ne_nil :
    ∀ {b : List ℕ} {bs : List (List ℕ)}, b ≠ [] →
      (b :: bs).flatten.head? = b.head?
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

private lemma isChain_flatten_lt :
    ∀ (bs : List (List ℕ)),
      (∀ b ∈ bs, b ≠ [] ∧ b.IsChain (· < ·)) →
      bs.IsChain (fun b₁ b₂ => ∀ a ∈ b₁.getLast?, ∀ b ∈ b₂.head?, a < b) →
      bs.flatten.IsChain (· < ·)
  | [], _, _ => List.IsChain.nil
  | [b], hb, _ => by
      simpa using (hb b List.mem_cons_self).2
  | b₁ :: b₂ :: rest, hb, hlink => by
      have hb₁ := hb b₁ List.mem_cons_self
      have hb₂_ne : b₂ ≠ [] := (hb b₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have hrest : (b₂ :: rest).flatten.IsChain (· < ·) :=
        isChain_flatten_lt (b₂ :: rest)
          (fun b hm => hb b (List.mem_cons_of_mem _ hm)) hlink.of_cons
      have hhead : (b₂ :: rest).flatten.head? = b₂.head? :=
        head?_flatten_of_ne_nil hb₂_ne
      simpa [List.flatten_cons] using isChain_append_lt hb₁.2 hrest fun a ha c hc =>
        hlink.rel a ha c (hhead ▸ hc)

/-- All `166` Appendix A solutions are strictly increasing (hence pairwise distinct). -/
theorem appendixASolutions_pairwise_lt :
    appendixASolutions.Pairwise (· < ·) := by
  have hblocks : ∀ b ∈ appendixASolutionBlocks, b ≠ [] ∧ b.IsChain (· < ·) := by
    dsimp only [appendixASolutionBlocks]
    iterate 8 refine List.forall_mem_cons.mpr ⟨by decide, ?_⟩
    exact List.forall_mem_nil _
  have hlink :
      appendixASolutionBlocks.IsChain
        (fun b₁ b₂ => ∀ a ∈ b₁.getLast?, ∀ b ∈ b₂.head?, a < b) := by
    dsimp only [appendixASolutionBlocks]
    iterate 7 refine List.IsChain.cons_cons (by decide) ?_
    exact List.IsChain.singleton _
  dsimp only [appendixASolutions]
  exact (isChain_flatten_lt appendixASolutionBlocks hblocks hlink).pairwise

/-- Every Appendix A solution is strictly less than `10 ^ 12`. -/
theorem appendixASolutions_lt_ten_pow_twelve :
    ∀ n ∈ appendixASolutions, n < 10 ^ 12 := by
  have hblocks : ∀ b ∈ appendixASolutionBlocks, ∀ n ∈ b, n < 10 ^ 12 := by
    dsimp only [appendixASolutionBlocks]
    iterate 8 refine List.forall_mem_cons.mpr ⟨by decide, ?_⟩
    exact List.forall_mem_nil _
  intro n hn
  dsimp only [appendixASolutions] at hn
  rw [List.mem_flatten] at hn
  rcases hn with ⟨b, hb_mem, hn_mem⟩
  exact hblocks b hb_mem n hn_mem

/-- Certified kernel verification (pure Mathlib `norm_num`, zero `native_decide`) that all `166`
Appendix A seeds `5 ≤ p ≤ 983441` satisfy `5 ≤ p ∧ PrimeQuadruplet p`. -/
theorem forall_mem_appendixASeeds_primeQuadruplet :
    ∀ p ∈ appendixASeeds, 5 ≤ p ∧ PrimeQuadruplet p := by
  have hblocks : ∀ b ∈ appendixASeedBlocks, ∀ p ∈ b, PrimeQuadruplet p := by
    dsimp only [appendixASeedBlocks]
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals
      repeat
        refine List.forall_mem_cons.mpr
          ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_⟩
      exact List.forall_mem_nil _
  intro p hp
  dsimp only [appendixASeeds] at hp
  rw [List.mem_flatten] at hp
  rcases hp with ⟨b, hb_mem, hp_mem⟩
  have hq := hblocks b hb_mem p hp_mem
  exact ⟨primeQuadruplet_five_le hq, hq⟩

/-- Every Appendix A solution has the form `n = p * (p + 8)` for a certified prime quadruplet
with `5 ≤ p`. -/
theorem forall_mem_appendixASolutions_exists_quadruplet :
    ∀ n ∈ appendixASolutions, ∃ p : ℕ, 5 ≤ p ∧ PrimeQuadruplet p ∧ n = p * (p + 8) := by
  intro n hn
  rw [appendixASolutions_eq_map, List.mem_map] at hn
  rcases hn with ⟨p, hp_mem, rfl⟩
  rcases forall_mem_appendixASeeds_primeQuadruplet p hp_mem with ⟨hp5, hq⟩
  exact ⟨p, hp5, hq, rfl⟩

/-- Every Appendix A solution is a composite solution to the simultaneous jump conditions. -/
theorem forall_mem_appendixASolutions_composite_jump :
    ∀ n ∈ appendixASolutions, Nat.Composite n ∧ JumpConditions n := by
  intro n hn
  rcases forall_mem_appendixASolutions_exists_quadruplet n hn with ⟨p, hp5, hq, rfl⟩
  exact ⟨primeQuadruplet_composite_mul hq, quadruplet_jump_conditions hp5 hq⟩

/-- Every Appendix A solution satisfies Stephan's corrected congruence `n ≡ 65 [MOD 72]`. -/
theorem forall_mem_appendixASolutions_modEq_65 :
    ∀ n ∈ appendixASolutions, n ≡ 65 [MOD 72] := by
  intro n hn
  rcases forall_mem_appendixASolutions_exists_quadruplet n hn with ⟨p, hp5, hq, rfl⟩
  exact quadruplet_product_residue hp5 hq

/-- Every Appendix A solution is a squarefree semiprime. -/
theorem forall_mem_appendixASolutions_isSemiprime_squarefree :
    ∀ n ∈ appendixASolutions, n.IsSemiprime ∧ Squarefree n := by
  intro n hn
  rcases forall_mem_appendixASolutions_exists_quadruplet n hn with ⟨p, _, hq, rfl⟩
  exact primeQuadruplet_isSemiprime_squarefree hq

end Paper
