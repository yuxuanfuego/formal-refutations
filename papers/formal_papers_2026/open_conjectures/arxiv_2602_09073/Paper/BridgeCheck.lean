module

public import Paper.Main
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

@[expose] public section

namespace GoogleVerbatim

open scoped Finset Pointwise

/-- A finite subset `A` of a multiplicative group `G` is *product-dominant* (or an MSTD set in
multiplicative notation) if `#(A / A) < #(A * A)`. -/
def IsMulDominant {G : Type*} [Group G] [DecidableEq G] (A : Finset G) : Prop :=
  #(A / A) < #(A * A)

/-- A finite subset `A` of a multiplicative group `G` is *quotient-dominant* (or an MDTS set in
multiplicative notation) if `#(A * A) < #(A / A)`. -/
def IsDivDominant {G : Type*} [Group G] [DecidableEq G] (A : Finset G) : Prop :=
  #(A * A) < #(A / A)

/-- A finite subset `A` of a multiplicative group `G` is *product-quotient balanced* (or simply
*balanced*) if `#(A * A) = #(A / A)`. -/
def IsMulDivBalanced {G : Type*} [Group G] [DecidableEq G] (A : Finset G) : Prop :=
  #(A * A) = #(A / A)

/-- The number of product-dominant (MSTD) subsets of `G` of cardinality `k` (taking the value `0`
if infinitely many such subsets exist). -/
noncomputable def Group.mulDominantCardCount (G : Type*) [Group G] (k : ℕ) : ℕ := by
  classical
  exact Nat.card {A : Finset G // #A = k ∧ IsMulDominant A}

/-- The number of quotient-dominant (MDTS) subsets of `G` of cardinality `k` (taking the value `0`
if infinitely many such subsets exist). -/
noncomputable def Group.divDominantCardCount (G : Type*) [Group G] (k : ℕ) : ℕ := by
  classical
  exact Nat.card {A : Finset G // #A = k ∧ IsDivDominant A}

/-- The number of product-quotient balanced subsets of `G` of cardinality `k` (taking the value `0`
if infinitely many such subsets exist). -/
noncomputable def Group.mulDivBalancedCardCount (G : Type*) [Group G] (k : ℕ) : ℕ := by
  classical
  exact Nat.card {A : Finset G // #A = k ∧ IsMulDivBalanced A}
/-- Question 6.1 (`Main.tex:783-785`): for every fixed integer $m \ge 2$, does
$4$ divide $\gcd\{\mathrm{S}_{\mathrm{Dic}_{4n}}(m) : n \ge 3,\ 2 \le m \le 2n\}$ (equivalently,
$4 \mid \mathrm{S}_{\mathrm{Dic}_{4n}}(m)$ for all $n \ge 3$ and $2 \le m \le 2n$)? -/
def DivisibilityByFourQuestion : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ, 3 ≤ n → m ≤ 2 * n →
    4 ∣ Group.mulDominantCardCount (QuaternionGroup n) m
/-- Question 6.2 (`Main.tex:787-789`): for every fixed integer $n \ge 3$, does
$4n$ divide $\gcd\{\mathrm{S}_{\mathrm{Dic}_{4n}}(m) : m \ge 2\}$ (equivalently,
$4n \mid \mathrm{S}_{\mathrm{Dic}_{4n}}(m)$ for all $n \ge 3$ and $m \ge 2$)? -/
def DivisibilityByFourMulQuestion : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ, 2 ≤ m →
    4 * n ∣ Group.mulDominantCardCount (QuaternionGroup n) m
/-- Question 6.3 (`Main.tex:791-793`): are
$\mathrm{S}_{\mathrm{Dic}_{4n}}(m)$, $\mathrm{D}_{\mathrm{Dic}_{4n}}(m)$, and
$\mathrm{B}_{\mathrm{Dic}_{4n}}(m)$ all even integers for every $n \ge 3$ and $2 \le m \le 2n$? -/
def ParityOfCountsQuestion : Prop :=
  ∀ n m : ℕ, 3 ≤ n → 2 ≤ m → m ≤ 2 * n →
    Even (Group.mulDominantCardCount (QuaternionGroup n) m) ∧
      Even (Group.divDominantCardCount (QuaternionGroup n) m) ∧
      Even (Group.mulDivBalancedCardCount (QuaternionGroup n) m)

/-- The positivity proof used by the concrete `Dic₁₂` normal form. -/
abbrev dicThreePos : 0 < 3 :=
  Nat.zero_lt_succ 2

/-- The computable isomorphism from the local `Dic₁₂` normal form to `QuaternionGroup 3`.
The minus sign in the `xa` branch accounts for the opposite conventions in the two
multiplication laws. -/
def dicThreeEquiv : Paper.Dic 3 ≃ QuaternionGroup 3 where
  toFun x :=
    match x.2 with
    | false => QuaternionGroup.a (x.1.val : ZMod (2 * 3))
    | true => QuaternionGroup.xa (-(x.1.val : ZMod (2 * 3)))
  invFun q :=
    match q with
    | QuaternionGroup.a z => (⟨z.val, z.val_lt⟩, false)
    | QuaternionGroup.xa z => (⟨(-z).val, (-z).val_lt⟩, true)
  left_inv := by decide
  right_inv := by decide

/-- The concrete isomorphism preserves multiplication. -/
theorem dicThreeEquiv_mul (x y : Paper.Dic 3) :
    dicThreeEquiv (Paper.dicMul 3 dicThreePos x y) =
      dicThreeEquiv x * dicThreeEquiv y := by
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  cases b <;> cases c <;> fin_cases i <;> fin_cases j <;> decide

/-- The concrete isomorphism preserves inversion. -/
theorem dicThreeEquiv_inv (x : Paper.Dic 3) :
    dicThreeEquiv (Paper.dicInv 3 dicThreePos x) = (dicThreeEquiv x)⁻¹ := by
  rcases x with ⟨i, b⟩
  cases b <;> fin_cases i <;> decide

/-- Mapping finite subsets through an equivalence gives an equivalence of finite subsets. -/
def finsetMapEquiv {α β : Type*} (e : α ≃ β) : Finset α ≃ Finset β where
  toFun A := A.map e.toEmbedding
  invFun A := A.map e.symm.toEmbedding
  left_inv A := by
    ext x
    simp
  right_inv A := by
    ext x
    simp
/-- The isomorphism transports the local sumset to the pointwise product set. -/
theorem dicThreeEquiv_sumset [DecidableEq (QuaternionGroup 3)]
    (A : Finset (Paper.Dic 3)) :
    (Paper.sumset 3 dicThreePos A).map dicThreeEquiv.toEmbedding =
      A.map dicThreeEquiv.toEmbedding * A.map dicThreeEquiv.toEmbedding := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [Paper.sumset] at hw
    rcases Finset.mem_biUnion.mp hw with ⟨x, hx, hw⟩
    rcases Finset.mem_image.mp hw with ⟨y, hy, hxy⟩
    refine Finset.mem_mul.mpr
      ⟨dicThreeEquiv x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
        dicThreeEquiv y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    calc
      dicThreeEquiv x * dicThreeEquiv y =
          dicThreeEquiv (Paper.dicMul 3 dicThreePos x y) :=
        (dicThreeEquiv_mul x y).symm
      _ = dicThreeEquiv w := congrArg dicThreeEquiv hxy
  · intro hz
    rcases Finset.mem_mul.mp hz with ⟨u, hu, v, hv, huv⟩
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    refine Finset.mem_map.mpr ⟨Paper.dicMul 3 dicThreePos x y, ?_, ?_⟩
    · rw [Paper.sumset]
      exact Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
    · calc
        dicThreeEquiv.toEmbedding (Paper.dicMul 3 dicThreePos x y) =
            dicThreeEquiv (Paper.dicMul 3 dicThreePos x y) := rfl
        _ = dicThreeEquiv x * dicThreeEquiv y := dicThreeEquiv_mul x y
        _ = z := huv
/-- The isomorphism transports the local difference set to the pointwise quotient set. -/
theorem dicThreeEquiv_diffset [DecidableEq (QuaternionGroup 3)]
    (A : Finset (Paper.Dic 3)) :
    (Paper.diffset 3 dicThreePos A).map dicThreeEquiv.toEmbedding =
      A.map dicThreeEquiv.toEmbedding / A.map dicThreeEquiv.toEmbedding := by
  ext z
  constructor
  · intro hz
    rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
    rw [Paper.diffset] at hw
    rcases Finset.mem_biUnion.mp hw with ⟨x, hx, hw⟩
    rcases Finset.mem_image.mp hw with ⟨y, hy, hxy⟩
    refine Finset.mem_div.mpr
      ⟨dicThreeEquiv x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
        dicThreeEquiv y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    calc
      dicThreeEquiv x / dicThreeEquiv y =
          dicThreeEquiv x * (dicThreeEquiv y)⁻¹ := div_eq_mul_inv _ _
      _ = dicThreeEquiv (Paper.dicMul 3 dicThreePos x (Paper.dicInv 3 dicThreePos y)) := by
        rw [dicThreeEquiv_mul, dicThreeEquiv_inv]
      _ = dicThreeEquiv w := congrArg dicThreeEquiv hxy
  · intro hz
    rcases Finset.mem_div.mp hz with ⟨u, hu, v, hv, huv⟩
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    rw [div_eq_mul_inv] at huv
    refine Finset.mem_map.mpr
      ⟨Paper.dicMul 3 dicThreePos x (Paper.dicInv 3 dicThreePos y), ?_, ?_⟩
    · rw [Paper.diffset]
      exact Finset.mem_biUnion.mpr
        ⟨x, hx, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
    · change dicThreeEquiv (Paper.dicMul 3 dicThreePos x (Paper.dicInv 3 dicThreePos y)) = z
      rw [dicThreeEquiv_mul, dicThreeEquiv_inv]
      exact huv
/-- The local MSTD predicate is equivalent, under `dicThreeEquiv`, to the verbatim
product-dominant predicate using the classical decidable-equality instance used by the count
definitions. -/
theorem dicThreeEquiv_isMulDominant (A : Finset (Paper.Dic 3)) :
    Paper.IsMSTD 3 dicThreePos A ↔
      @IsMulDominant (QuaternionGroup 3) _ (Classical.decEq (QuaternionGroup 3))
        (finsetMapEquiv dicThreeEquiv A) := by
  have hsum :=
    @dicThreeEquiv_sumset (Classical.decEq (QuaternionGroup 3)) A
  have hdiff :=
    @dicThreeEquiv_diffset (Classical.decEq (QuaternionGroup 3)) A
  have hmap : finsetMapEquiv dicThreeEquiv A = A.map dicThreeEquiv.toEmbedding := rfl
  unfold Paper.IsMSTD IsMulDominant
  rw [hmap, ← hdiff, ← hsum]
  simp only [Finset.card_map]
/-- The subtype equivalence between local MSTD four-subsets and product-dominant four-subsets of
`QuaternionGroup 3`. -/
def dicThreeMulDominantSubtypeEquiv :
    {A : Finset (Paper.Dic 3) //
      #A = 4 ∧ Paper.IsMSTD 3 dicThreePos A} ≃
    {A : Finset (QuaternionGroup 3) //
      #A = 4 ∧
        @IsMulDominant (QuaternionGroup 3) _ (Classical.decEq (QuaternionGroup 3)) A} where
  toFun A := ⟨finsetMapEquiv dicThreeEquiv A.1, by
    refine ⟨?_, ?_⟩
    · change #(A.1.map dicThreeEquiv.toEmbedding) = 4
      rw [Finset.card_map]
      exact A.2.1
    · exact (dicThreeEquiv_isMulDominant A.1).mp A.2.2⟩
  invFun A := ⟨(finsetMapEquiv dicThreeEquiv).symm A.1, by
    refine ⟨?_, ?_⟩
    · change #(A.1.map dicThreeEquiv.symm.toEmbedding) = 4
      rw [Finset.card_map]
      exact A.2.1
    · apply (dicThreeEquiv_isMulDominant
        ((finsetMapEquiv dicThreeEquiv).symm A.1)).mpr
      rw [(finsetMapEquiv dicThreeEquiv).apply_symm_apply]
      exact A.2.2⟩
  left_inv A := by
    apply Subtype.ext
    exact (finsetMapEquiv dicThreeEquiv).symm_apply_apply A.1
  right_inv A := by
    apply Subtype.ext
    exact (finsetMapEquiv dicThreeEquiv).apply_symm_apply A.1
/-- For a finite type, the cardinality of the subtype of fixed-size sets satisfying `P` is the
cardinality of the corresponding filtered powerset. -/
theorem natCard_cardEqPred_eq_filterCard
    (G : Type*) [Fintype G] (k : ℕ) (P : Finset G → Prop) [DecidablePred P] :
    Nat.card {A : Finset G // #A = k ∧ P A} =
      (((Finset.univ : Finset G).powersetCard k).filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ,
    Finset.subset_univ, true_and]
/-- The local MSTD subtype count is exactly the local filtered-powerset count. -/
theorem natCard_dicMstdFour :
    Nat.card {A : Finset (Paper.Dic 3) //
      #A = 4 ∧ Paper.IsMSTD 3 dicThreePos A} =
      Paper.mstdCount 3 dicThreePos 4 := by
  rw [natCard_cardEqPred_eq_filterCard]
  unfold Paper.mstdCount
  rfl

/-- Transporting the local exhaustive computation through `dicThreeEquiv` gives exactly `126`
product-dominant four-subsets of `QuaternionGroup 3`. -/
theorem mulDominantCardCount_quaternion_three :
    Group.mulDominantCardCount (QuaternionGroup 3) 4 = 126 := by
  unfold Group.mulDominantCardCount
  rw [← Nat.card_congr dicThreeMulDominantSubtypeEquiv]
  exact natCard_dicMstdFour.trans Paper.dic12_mstd_four_count
open Classical in
/-- The product-dominant count is the cardinality of the corresponding filtered powerset. -/
theorem mulDominantCardCount_eq_filterCard
    (G : Type*) [Group G] [Fintype G] (k : ℕ) :
    Group.mulDominantCardCount G k =
      (((Finset.univ : Finset G).powersetCard k).filter
        (fun A => @IsMulDominant G _ (Classical.decEq G) A)).card := by
  unfold Group.mulDominantCardCount
  exact natCard_cardEqPred_eq_filterCard G k
    (fun A => @IsMulDominant G _ (Classical.decEq G) A)
open Classical in
/-- The quotient-dominant count is the cardinality of the corresponding filtered powerset. -/
theorem divDominantCardCount_eq_filterCard
    (G : Type*) [Group G] [Fintype G] (k : ℕ) :
    Group.divDominantCardCount G k =
      (((Finset.univ : Finset G).powersetCard k).filter
        (fun A => @IsDivDominant G _ (Classical.decEq G) A)).card := by
  unfold Group.divDominantCardCount
  exact natCard_cardEqPred_eq_filterCard G k
    (fun A => @IsDivDominant G _ (Classical.decEq G) A)
open Classical in

/-- The balanced count is the cardinality of the corresponding filtered powerset. -/
theorem mulDivBalancedCardCount_eq_filterCard
    (G : Type*) [Group G] [Fintype G] (k : ℕ) :
    Group.mulDivBalancedCardCount G k =
      (((Finset.univ : Finset G).powersetCard k).filter
        (fun A => @IsMulDivBalanced G _ (Classical.decEq G) A)).card := by
  unfold Group.mulDivBalancedCardCount
  exact natCard_cardEqPred_eq_filterCard G k
    (fun A => @IsMulDivBalanced G _ (Classical.decEq G) A)
/-- The three verbatim count functions partition the fixed-cardinality subsets of a finite
group. -/
theorem dominantCounts_sum
    (G : Type*) [Group G] [Fintype G] (k : ℕ) :
    Group.mulDominantCardCount G k + Group.divDominantCardCount G k +
        Group.mulDivBalancedCardCount G k =
      (Fintype.card G).choose k := by
  classical
  rw [mulDominantCardCount_eq_filterCard G k,
    divDominantCardCount_eq_filterCard G k,
    mulDivBalancedCardCount_eq_filterCard G k]
  let U : Finset (Finset G) :=
    (Finset.univ : Finset G).powersetCard k
  let S : Finset (Finset G) :=
    U.filter (fun A => @IsMulDominant G _ (Classical.decEq G) A)
  let D : Finset (Finset G) :=
    U.filter (fun A => @IsDivDominant G _ (Classical.decEq G) A)
  let B : Finset (Finset G) :=
    U.filter (fun A => @IsMulDivBalanced G _ (Classical.decEq G) A)
  change #S + #D + #B = (Fintype.card G).choose k
  have hSD : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro A hSA hDA
    have hS := (Finset.mem_filter.mp hSA).2
    have hD := (Finset.mem_filter.mp hDA).2
    dsimp only [IsMulDominant, IsDivDominant] at hS hD
    omega
  have hSDB : Disjoint (S ∪ D) B := by
    rw [Finset.disjoint_left]
    intro A hSDA hBA
    rcases Finset.mem_union.mp hSDA with hSA | hDA
    · have hS := (Finset.mem_filter.mp hSA).2
      have hB := (Finset.mem_filter.mp hBA).2
      dsimp only [IsMulDominant, IsMulDivBalanced] at hS hB
      omega
    · have hD := (Finset.mem_filter.mp hDA).2
      have hB := (Finset.mem_filter.mp hBA).2
      dsimp only [IsDivDominant, IsMulDivBalanced] at hD hB
      omega
  have hU : (S ∪ D) ∪ B = U := by
    ext A
    simp only [Finset.mem_union]
    constructor
    · intro hA
      rcases hA with (hSA | hDA) | hBA
      · exact (Finset.mem_filter.mp hSA).1
      · exact (Finset.mem_filter.mp hDA).1
      · exact (Finset.mem_filter.mp hBA).1
    · intro hA
      have htri :
          @IsMulDominant G _ (Classical.decEq G) A ∨
            @IsDivDominant G _ (Classical.decEq G) A ∨
            @IsMulDivBalanced G _ (Classical.decEq G) A := by
        unfold IsMulDominant IsDivDominant IsMulDivBalanced
        omega
      rcases htri with hS | hD | hB
      · left
        left
        exact Finset.mem_filter.mpr ⟨hA, hS⟩
      · left
        right
        exact Finset.mem_filter.mpr ⟨hA, hD⟩
      · right
        exact Finset.mem_filter.mpr ⟨hA, hB⟩
  have hcardU : #U = (Fintype.card G).choose k := by
    simp only [U, Finset.card_powersetCard, Finset.card_univ]
  calc
    #S + #D + #B = #(S ∪ D) + #B := by
      rw [Finset.card_union_of_disjoint hSD]
    _ = #((S ∪ D) ∪ B) := (Finset.card_union_of_disjoint hSDB).symm
    _ = #U := congrArg Finset.card hU
    _ = (Fintype.card G).choose k := hcardU

/-- The concrete quaternion group has twelve elements. -/
theorem card_quaternion_three : Fintype.card (QuaternionGroup 3) = 12 := by
  decide

/-- Question 6.1 is false: the four-subset product-dominant count for `QuaternionGroup 3` is
`126`, which is not divisible by `4`. -/
theorem not_divisibilityByFourQuestion : ¬ DivisibilityByFourQuestion := by
  intro h
  have hfour := h 4 (by decide) 3 (by decide) (by decide)
  rw [mulDominantCardCount_quaternion_three] at hfour
  exact (by decide : ¬ 4 ∣ 126) hfour

/-- Question 6.2 is false at `n = 3` and `m = 4`, since `12` does not divide `126`. -/
theorem not_divisibilityByFourMulQuestion : ¬ DivisibilityByFourMulQuestion := by
  intro h
  have hfour := h 3 (by decide) 4 (by decide)
  rw [mulDominantCardCount_quaternion_three] at hfour
  exact (by decide : ¬ 12 ∣ 126) hfour
/-- Question 6.3 is false: the three counts at `n = 3` and `m = 4` sum to
`Nat.choose 12 4 = 495`, so they cannot all be even. -/
theorem not_parityOfCountsQuestion : ¬ ParityOfCountsQuestion := by
  intro h
  rcases h 3 4 (by decide) (by decide) (by decide) with ⟨hS, hD, hB⟩
  have hsum := dominantCounts_sum (QuaternionGroup 3) 4
  rw [card_quaternion_three] at hsum
  have hEvenSum :
      Even (Group.mulDominantCardCount (QuaternionGroup 3) 4 +
        Group.divDominantCardCount (QuaternionGroup 3) 4 +
        Group.mulDivBalancedCardCount (QuaternionGroup 3) 4) := by
    rcases hS with ⟨s, hs⟩
    rcases hD with ⟨d, hd⟩
    rcases hB with ⟨b, hb⟩
    refine ⟨s + d + b, ?_⟩
    omega
  rw [hsum] at hEvenSum
  rcases hEvenSum with ⟨r, hr⟩
  have hchoose : Nat.choose 12 4 = 495 := by decide
  rw [hchoose] at hr
  omega

/-- All three verbatim Section 6 questions are false. -/
theorem google_section6_all_three_questions_false :
    ¬ DivisibilityByFourQuestion ∧
      ¬ DivisibilityByFourMulQuestion ∧
      ¬ ParityOfCountsQuestion :=
  ⟨not_divisibilityByFourQuestion,
    not_divisibilityByFourMulQuestion,
    not_parityOfCountsQuestion⟩

end GoogleVerbatim
