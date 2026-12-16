module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Disproof of Conjecture 00000003959

Official conjecture statement (`conjectures/00000003959.md`):
- **English**: "Definition: High girth means girth at least `g`. Conjecture: There exist graphs of
  girth `g` with chromatic number `(1/2 - o(1)) * g/log g`; every graph of girth `g` has chromatic
  number at most `(1 + o(1)) * g/log g`, so the factor-2 gap genuinely exists and cannot be
  eliminated."
- **Chinese**: "定义：高围长指围长至少 `g`。猜想：存在围长 `g`、色数达 `(1/2 − o(1))·g/log g` 的图;
  任何围长 `g` 图的色数上界为 `(1 + o(1))·g/log g`, 故因子 2 的间隙真实存在且不可消除。"

## Strategy

We formalize **Erdős's 1959 Theorem** (*Graph theory and probability*, Canad. J. Math. 11 (1959),
34–38): for **every** `g ≥ 3` and **every** `k : ℕ`, there exists a finite simple graph `G` on
`Fin V` with **exact girth `g`** (`G.girth = g` and `G.egirth = (g : ℕ∞)`) and chromatic number
strictly greater than `k` (`(k : ℕ∞) < G.chromaticNumber`).

Our proof uses an exact finite rational Erdős–Rényi probability space `Ω = EdgeType n → Bool` with
purely rational parameters `p = 1 / b` (avoiding measure theory and logarithms in the construction),
combined with a disjoint union `G' ⊕g cycleGraph g` to realize exact girth `g`.
This refutes the upper-bound clause under every reading (both exact girth `= g` and girth `≥ g`,
for any bounding function `f : ℕ → ℕ`, and for the literal `(1 + ε(g)) * g / log g` expression).
-/

@[expose] public section

namespace Solution

open SimpleGraph

/-! ### 1. Finite Product Probability on `ι → Bool` over `ℚ` -/

private def boolWeight (p : ℚ) : Bool → ℚ
  | true => p
  | false => 1 - p

private lemma boolWeight_nonneg {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ boolWeight p b := by
  cases b <;> simp [boolWeight] <;> linarith

private def prodWeight {ι : Type*} [Fintype ι] (p : ℚ) (ω : ι → Bool) : ℚ :=
  ∏ i : ι, boolWeight p (ω i)

private lemma prodWeight_nonneg {ι : Type*} [Fintype ι] {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ω : ι → Bool) :
    0 ≤ prodWeight p ω :=
  Finset.prod_nonneg fun _ _ => boolWeight_nonneg hp0 hp1 _

private lemma sum_prodWeight_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℚ) :
    ∑ ω : ι → Bool, prodWeight p ω = 1 := by
  have h := Fintype.prod_sum (fun (_ : ι) (b : Bool) => boolWeight p b)
  unfold prodWeight
  rw [← h]
  refine Finset.prod_eq_one fun _ _ => ?_
  simp [boolWeight]

/-- Exact cylinder weight: the total weight of all `ω : ι → Bool` that equal `b` on every
coordinate `i ∈ A` is `(boolWeight p b) ^ A.card`. -/
private lemma sum_prodWeight_filter_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℚ) (A : Finset ι) (b : Bool) :
    ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ∀ i ∈ A, ω i = b), prodWeight p ω =
      (boolWeight p b) ^ A.card := by
  let g : ι → Bool → ℚ := fun i x => if i ∈ A ∧ x ≠ b then 0 else boolWeight p x
  have hrewrite :
      ∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool => ∀ i ∈ A, ω i = b), prodWeight p ω =
        ∑ ω : ι → Bool, ∏ i : ι, g i (ω i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs with hω
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hne : ¬ (i ∈ A ∧ ω i ≠ b) := fun ⟨hi, hne⟩ => hne (hω i hi)
      simp [g, hne]
    ·
      push Not at hω
      rcases hω with ⟨i₀, hi₀A, hi₀ne⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀A, hi₀ne])
  rw [hrewrite, ← Fintype.prod_sum g]
  have hfac : ∀ i : ι, ∑ x : Bool, g i x = if i ∈ A then boolWeight p b else 1 := by
    intro i
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      cases b <;> simp [g, hi]
    · simp only [hi, ↓reduceIte]
      simp [g, hi, boolWeight]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  congr 1
  ext i
  simp

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℚ}
    (hf : ∀ a, 0 ≤ f a) (s t : Finset α) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : β → ℚ} (hf : ∀ b, 0 ≤ f b) (s : Finset α) (t : α → Finset β) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_union_le_of_nonneg hf (t a) (s.biUnion t), ih]

/-! ### 2. Random Graph Encoding on `Fin n` -/

private abbrev EdgeType (n : ℕ) := { e : Sym2 (Fin n) // ¬ e.IsDiag }

private def mkEdge {n : ℕ} {u v : Fin n} (h : u ≠ v) : EdgeType n :=
  ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩

private lemma mkEdge_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    mkEdge h.symm = mkEdge h := by
  apply Subtype.ext
  exact Sym2.eq_swap

private def graphOf (n : ℕ) (ω : EdgeType n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, ω (mkEdge h) = true
  symm := ⟨fun _ _ ⟨h, hω⟩ => ⟨h.symm, by rwa [mkEdge_symm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private lemma graphOf_adj_iff {n : ℕ} (ω : EdgeType n → Bool) {u v : Fin n} (h : u ≠ v) :
    (graphOf n ω).Adj u v ↔ ω (mkEdge h) = true :=
  ⟨fun ⟨_, hω⟩ => hω, fun hω => ⟨h, hω⟩⟩

/-! ### 3. Short Cycles and Vertex Deletion -/

private def nextIdx (l : ℕ) (hl : 3 ≤ l) (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩

private lemma nextIdx_ne {l : ℕ} (hl : 3 ≤ l) (i : Fin l) : nextIdx l hl i ≠ i := by
  intro h
  have hv : (i.val + 1) % l = i.val := congrArg Fin.val h
  have hi : i.val < l := i.isLt
  by_cases hlast : i.val + 1 < l
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have : i.val + 1 = l := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma nextIdx_nextIdx_ne {l : ℕ} (hl : 3 ≤ l) (i : Fin l) :
    nextIdx l hl (nextIdx l hl i) ≠ i := by
  intro h
  have hv : ((i.val + 1) % l + 1) % l = i.val := congrArg Fin.val h
  have hi : i.val < l := i.isLt
  by_cases h1 : i.val + 2 < l
  · have h1a : i.val + 1 < l := by omega
    rw [Nat.mod_eq_of_lt h1a, Nat.mod_eq_of_lt h1] at hv; omega
  · by_cases h2 : i.val + 1 < l
    · have h2a : i.val + 1 + 1 = l := by omega
      rw [Nat.mod_eq_of_lt h2, h2a, Nat.mod_self] at hv; omega
    · have h3 : i.val + 1 = l := by omega
      have h3b : 1 < l := by omega
      rw [h3, Nat.mod_self, zero_add, Nat.mod_eq_of_lt h3b] at hv; omega

private def cycleEdge {n l : ℕ} (hl : 3 ≤ l) (c : Fin l → Fin n)
    (hc : Function.Injective c) (i : Fin l) : EdgeType n :=
  mkEdge (fun h => nextIdx_ne hl i (hc h.symm))

private lemma cycleEdge_inj {n l : ℕ} (hl : 3 ≤ l) (c : Fin l → Fin n)
    (hc : Function.Injective c) : Function.Injective (cycleEdge hl c hc) := by
  intro i j hij
  have hs : s(c i, c (nextIdx l hl i)) = s(c j, c (nextIdx l hl j)) :=
    congrArg Subtype.val hij
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hc h1
  · have hij1 : i = nextIdx l hl j := hc h1
    have hij2 : nextIdx l hl i = j := hc h2
    exfalso
    exact nextIdx_nextIdx_ne hl j (by rw [← hij1, hij2])

private noncomputable def cycleEdgeSet {n l : ℕ} (hl : 3 ≤ l) (c : Fin l → Fin n)
    (hc : Function.Injective c) : Finset (EdgeType n) :=
  Finset.univ.image (cycleEdge hl c hc)

private lemma card_cycleEdgeSet {n l : ℕ} (hl : 3 ≤ l) (c : Fin l → Fin n)
    (hc : Function.Injective c) : (cycleEdgeSet hl c hc).card = l := by
  classical
  unfold cycleEdgeSet
  rw [Finset.card_image_of_injective _ (cycleEdge_inj hl c hc), Finset.card_fin]

private lemma all_cycleEdges_iff {n l : ℕ} (hl : 3 ≤ l) (c : Fin l → Fin n)
    (hc : Function.Injective c) (ω : EdgeType n → Bool) :
    (∀ e ∈ cycleEdgeSet hl c hc, ω e = true) ↔
      ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl i)) := by
  classical
  simp only [cycleEdgeSet, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, cycleEdge]
  constructor
  · intro h i
    exact (graphOf_adj_iff ω _).mpr (h i)
  · intro h i
    exact (graphOf_adj_iff ω _).mp (h i)

private noncomputable def injTuples (n l : ℕ) : Finset (Fin l → Fin n) := by
  classical
  exact Finset.univ.filter Function.Injective

private lemma card_injTuples_le (n l : ℕ) : (injTuples n l).card ≤ n ^ l := by
  classical
  calc (injTuples n l).card
      ≤ (Finset.univ : Finset (Fin l → Fin n)).card := Finset.card_filter_le _ _
    _ = n ^ l := by simp

private noncomputable def badVerts (g n : ℕ) (ω : EdgeType n → Bool) : Finset (Fin n) := by
  classical
  exact (Finset.Ico 3 g).biUnion fun l =>
    if hl : 3 ≤ l then
      ((injTuples n l).filter fun c =>
        ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl i))).image
        (fun c => c ⟨0, by omega⟩)
    else ∅

/-- Deleting `badVerts g n ω` eliminates every cycle of length `< g` from `graphOf n ω`. -/
private lemma le_egirth_induce_compl_badVerts (g n : ℕ) (ω : EdgeType n → Bool) :
    (g : ℕ∞) ≤ ((graphOf n ω).induce { v : Fin n | v ∉ badVerts g n ω }).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro a w hw
  by_contra hlt
  have hlt_nat : w.length < g := by
    have hlt' : (w.length : ℕ∞) < (g : ℕ∞) := lt_of_not_ge hlt
    exact_mod_cast hlt'
  have hl3 : 3 ≤ w.length := hw.three_le_length
  let emb : ((graphOf n ω).induce { v : Fin n | v ∉ badVerts g n ω }) ↪g (graphOf n ω) :=
    SimpleGraph.Embedding.induce (G := graphOf n ω) { v : Fin n | v ∉ badVerts g n ω }
  let w' : (graphOf n ω).Walk a.val a.val := w.map emb.toHom
  have hw' : w'.IsCycle := hw.map emb.injective
  have hlen : w'.length = w.length := Walk.length_map _ _
  let l := w'.length
  have hl3' : 3 ≤ l := by omega
  have hlg' : l < g := by omega
  let c : Fin l → Fin n := fun i => w'.getVert i.val
  have hc_inj : Function.Injective c := by
    intro i j hij
    apply Fin.ext
    exact hw'.getVert_injOn' (by show i.val ≤ l - 1; omega) (by show j.val ≤ l - 1; omega) hij
  have hc_adj : ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl3' i)) := by
    intro i
    show (graphOf n ω).Adj (w'.getVert i.val) (w'.getVert ((i.val + 1) % l))
    by_cases hlast : i.val + 1 < l
    · rw [Nat.mod_eq_of_lt hlast]
      exact w'.adj_getVert_succ (by omega)
    · have hi_last : i.val = l - 1 := by omega
      have hmod : (i.val + 1) % l = 0 := by
        rw [show i.val + 1 = l by omega, Nat.mod_self]
      rw [hmod, hi_last, Walk.getVert_zero]
      exact w'.adj_penultimate hw'.not_nil
  have ha_bad : a.val ∈ badVerts g n ω := by
    unfold badVerts
    rw [Finset.mem_biUnion]
    refine ⟨l, Finset.mem_Ico.mpr ⟨hl3', hlg'⟩, ?_⟩
    simp only [hl3', ↓reduceDIte, Finset.mem_image]
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_inj⟩, hc_adj⟩
    · simp [c, Walk.getVert_zero]
  exact a.property ha_bad

/-- Upper bound on the expected number of deleted vertices `badVerts g n ω`. -/
private lemma sum_prodWeight_card_badVerts_le (g n : ℕ) {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ω : EdgeType n → Bool, prodWeight p ω * ((badVerts g n ω).card : ℚ) ≤
      ∑ l ∈ Finset.Ico 3 g, ((n : ℚ) * p) ^ l := by
  classical
  have hpoint : ∀ ω : EdgeType n → Bool,
      ((badVerts g n ω).card : ℚ) ≤
        ∑ l ∈ Finset.Ico 3 g,
          if hl : 3 ≤ l then
            (((injTuples n l).filter fun c =>
              ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl i))).card : ℚ)
          else 0 := by
    intro ω
    have hnat : (badVerts g n ω).card ≤
        ∑ l ∈ Finset.Ico 3 g,
          if hl : 3 ≤ l then
            ((injTuples n l).filter fun c =>
              ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl i))).card
          else 0 := by
      unfold badVerts
      refine le_trans Finset.card_biUnion_le ?_
      refine Finset.sum_le_sum fun l _ => ?_
      split_ifs with hl
      · exact Finset.card_image_le
      · simp
    have hq : ((badVerts g n ω).card : ℚ) ≤
        ((∑ l ∈ Finset.Ico 3 g,
          if hl : 3 ≤ l then
            ((injTuples n l).filter fun c =>
              ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl i))).card
          else 0 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sum] at hq
    refine le_trans hq (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
    split_ifs <;> simp
  calc ∑ ω : EdgeType n → Bool, prodWeight p ω * ((badVerts g n ω).card : ℚ)
      ≤ ∑ ω : EdgeType n → Bool, prodWeight p ω *
          (∑ l ∈ Finset.Ico 3 g,
            if hl : 3 ≤ l then
              (((injTuples n l).filter fun c =>
                ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl i))).card : ℚ)
            else 0) := by
        refine Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hpoint ω) (prodWeight_nonneg hp0 hp1 ω)
    _ = ∑ l ∈ Finset.Ico 3 g,
          ∑ ω : EdgeType n → Bool, prodWeight p ω *
            (if hl : 3 ≤ l then
              (((injTuples n l).filter fun c =>
                ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl i))).card : ℚ)
            else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ l ∈ Finset.Ico 3 g, ((n : ℚ) * p) ^ l := by
        refine Finset.sum_le_sum fun l hlmem => ?_
        have hl3 : 3 ≤ l := (Finset.mem_Ico.mp hlmem).1
        simp only [hl3, ↓reduceDIte]
        have hswap :
            ∑ ω : EdgeType n → Bool, prodWeight p ω *
              (((injTuples n l).filter fun c =>
                ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl3 i))).card : ℚ) =
            ∑ c ∈ injTuples n l,
              ∑ ω ∈ Finset.univ.filter (fun ω : EdgeType n → Bool =>
                ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl3 i))),
                prodWeight p ω := by
          trans ∑ ω : EdgeType n → Bool, ∑ c ∈ injTuples n l,
              if ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl3 i))
              then prodWeight p ω else 0
          · refine Finset.sum_congr rfl fun ω _ => ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            split_ifs <;> simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_filter]
        rw [hswap]
        have heach : ∀ c ∈ injTuples n l,
            ∑ ω ∈ Finset.univ.filter (fun ω : EdgeType n → Bool =>
              ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl3 i))),
              prodWeight p ω = p ^ l := by
          intro c hc
          have hcinj : Function.Injective c := (Finset.mem_filter.mp hc).2
          have hfilt :
              Finset.univ.filter (fun ω : EdgeType n → Bool =>
                ∀ i : Fin l, (graphOf n ω).Adj (c i) (c (nextIdx l hl3 i))) =
              Finset.univ.filter (fun ω : EdgeType n → Bool =>
                ∀ e ∈ cycleEdgeSet hl3 c hcinj, ω e = true) := by
            ext ω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact (all_cycleEdges_iff hl3 c hcinj ω).symm
          rw [hfilt, sum_prodWeight_filter_eq, card_cycleEdgeSet hl3 c hcinj]
          rfl
        rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul, mul_pow]
        have hcard : ((injTuples n l).card : ℚ) ≤ (n : ℚ) ^ l := by
          exact_mod_cast card_injTuples_le n l
        exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hp0 l)

/-! ### 4. Independent Sets and Non-Edge Cylinder Probability -/

private noncomputable def pairsIn {n : ℕ} (S : Finset (Fin n)) : Finset (EdgeType n) := by
  classical
  exact Finset.univ.filter fun e => ∀ v ∈ e.1, v ∈ S

private lemma two_mul_card_pairsIn_ge {n : ℕ} (S : Finset (Fin n)) :
    S.card * (S.card - 1) ≤ 2 * (pairsIn S).card := by
  classical
  let f : Fin n × Fin n → Sym2 (Fin n) := fun q => s(q.1, q.2)
  have hmap : ∀ q ∈ S.offDiag, f q ∈ (pairsIn S).image Subtype.val := by
    intro q hq
    rcases Finset.mem_offDiag.mp hq with ⟨hq1, hq2, hne⟩
    rw [Finset.mem_image]
    refine ⟨mkEdge hne, ?_, rfl⟩
    unfold pairsIn
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
    simp only [mkEdge, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  have hfiber : ∀ y ∈ (pairsIn S).image Subtype.val,
      (S.offDiag.filter (fun q => f q = y)).card ≤ 2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : S.offDiag.filter (fun q => f q = s(a, b)) ⊆ {(a, b), (b, a)} := by
        intro q hq
        have hf : s(q.1, q.2) = s(a, b) := (Finset.mem_filter.mp hq).2
        rw [Sym2.eq_iff] at hf
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        exact hf
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hoff : S.offDiag.card ≤ 2 * ((pairsIn S).image Subtype.val).card := by
    calc S.offDiag.card
        = ∑ y ∈ (pairsIn S).image Subtype.val, (S.offDiag.filter (fun q => f q = y)).card := by
          rw [Finset.card_eq_sum_card_fiberwise hmap]
      _ ≤ ∑ _ ∈ (pairsIn S).image Subtype.val, 2 := Finset.sum_le_sum hfiber
      _ = 2 * ((pairsIn S).image Subtype.val).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at hoff
  have hoff_card : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : S.card with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, Nat.mul_succ, add_tsub_cancel_right]
  omega

private lemma isIndep_iff_pairsIn_false {n : ℕ} (ω : EdgeType n → Bool) (S : Finset (Fin n)) :
    (∀ u ∈ S, ∀ v ∈ S, ¬ (graphOf n ω).Adj u v) ↔
      ∀ e ∈ pairsIn S, ω e = false := by
  classical
  constructor
  · intro hind e he
    have hmem : ∀ v ∈ e.1, v ∈ S := (Finset.mem_filter.mp he).2
    rcases e with ⟨e, hnd⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hu : u ∈ S := hmem u (Sym2.mem_mk_left u v)
      have hv : v ∈ S := hmem v (Sym2.mem_mk_right u v)
      have hnot : ¬ (graphOf n ω).Adj u v := hind u hu v hv
      rw [graphOf_adj_iff ω huv] at hnot
      cases hval : ω ⟨s(u, v), hnd⟩
      · rfl
      · exact absurd hval hnot
  · intro hfalse u hu v hv hadj
    have huv : u ≠ v := hadj.1
    have htrue : ω (mkEdge huv) = true := (graphOf_adj_iff ω huv).mp hadj
    have he : mkEdge huv ∈ pairsIn S := by
      unfold pairsIn
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun w hw => ?_⟩
      simp only [mkEdge, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl <;> assumption
    have hf := hfalse (mkEdge huv) he
    rw [htrue] at hf
    exact Bool.noConfusion hf

/-! ### 5. Elementary Parameter Inequalities (Pure `ℕ` and `ℚ`, Zero Logarithms) -/

private lemma descFactorial_two_mul_ge (m d : ℕ) (hd : d ≤ m) :
    m ^ d ≤ (2 * m).descFactorial d := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ m := Nat.le_of_succ_le hd
    rw [Nat.descFactorial_succ, pow_succ']
    have hfac : m ≤ 2 * m - k := by omega
    exact Nat.mul_le_mul hfac (ih hk)

private lemma bernoulli_inv_bound {b : ℕ} (hb : 1 ≤ b) :
    (1 - (1 : ℚ) / (b : ℚ)) ^ b ≤ (1 : ℚ) / 2 := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  set p : ℚ := 1 / (b : ℚ)
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 := by
    rw [div_le_one hb_pos]
    exact_mod_cast hb
  have h1p_pos : 0 < 1 + p := by linarith
  have h1m_le : 1 - p ≤ (1 + p)⁻¹ := by
    rw [← one_div, le_div_iff₀ h1p_pos]
    nlinarith
  have h1m_nonneg : 0 ≤ 1 - p := by linarith
  have hpow1 : (1 - p) ^ b ≤ ((1 + p) ^ b)⁻¹ := by
    calc (1 - p) ^ b ≤ ((1 + p)⁻¹) ^ b := pow_le_pow_left₀ h1m_nonneg h1m_le b
      _ = ((1 + p) ^ b)⁻¹ := inv_pow (1 + p) b
  have hbern : (2 : ℚ) ≤ (1 + p) ^ b := by
    have h := one_add_mul_le_pow (a := p) (by linarith) b
    have hbp : (b : ℚ) * p = 1 := by
      simp only [p]
      field_simp [hb_pos.ne']
    linarith
  have hpow2 : ((1 + p) ^ b)⁻¹ ≤ (1 : ℚ) / 2 := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hbern
  exact le_trans hpow1 hpow2

/-! ### 6. Erdős's 1959 Theorem (Girth `≥ g`) -/

/-- **Erdős's 1959 Theorem (girth `≥ g`)**: for every `g ≥ 3` and every `k : ℕ`, there exists a
finite simple graph `G` on `Fin V` with `(g : ℕ∞) ≤ G.egirth` and `(k : ℕ∞) < G.chromaticNumber`. -/
theorem erdos_1959_ge (g : ℕ) (hg : 3 ≤ g) (k : ℕ) :
    ∃ (V : ℕ) (G : SimpleGraph (Fin V)),
      (g : ℕ∞) ≤ G.egirth ∧ (k : ℕ∞) < G.chromaticNumber := by
  classical
  suffices hpos : ∀ k' : ℕ, 1 ≤ k' →
      ∃ (V : ℕ) (G : SimpleGraph (Fin V)),
        (g : ℕ∞) ≤ G.egirth ∧ (k' : ℕ∞) < G.chromaticNumber by
    rcases hpos (max k 1) (le_max_right k 1) with ⟨V, G, hgG, hchiG⟩
    exact ⟨V, G, hgG, lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left k 1)) hchiG⟩
  intro k hk1
  let d : ℕ := 2 * g + 1
  let m : ℕ := max d (4 * k * 8 ^ (2 * g) * d.factorial + 2 * g * (2 * k) ^ (g - 1) + 2)
  let r : ℕ := 2 * m
  let M : ℕ := 4 * r
  let b : ℕ := M ^ (2 * g - 1)
  let s : ℕ := M ^ (2 * g)
  let n : ℕ := 2 * k * s
  let p : ℚ := 1 / (b : ℚ)
  have hm_ge_d : d ≤ m := le_max_left _ _
  have hm_ge_big : 4 * k * 8 ^ (2 * g) * d.factorial + 2 * g * (2 * k) ^ (g - 1) + 2 ≤ m :=
    le_max_right _ _
  have hm_ge2 : 2 ≤ m := by omega
  have hr_pos : 1 ≤ r := by omega
  have hM_eq : M = 8 * m := by omega
  have hM_ge2 : 2 ≤ M := by omega
  have hb_pos : 1 ≤ b := Nat.one_le_pow _ _ (by omega)
  have hs_eq : s = M * b := by
    show M ^ (2 * g) = M * M ^ (2 * g - 1)
    rw [← pow_succ', show (2 * g - 1) + 1 = 2 * g by omega]
  have hs_ge2 : 2 ≤ s := by nlinarith
  have hb_qpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb_pos
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hb_qpos]
    exact_mod_cast hb_pos
  -- Event B₁: too many deleted vertices (`badVerts.card ≥ k * s`)
  let B₁ : Finset (EdgeType n → Bool) :=
    Finset.univ.filter fun ω => k * s ≤ (badVerts g n ω).card
  -- Event B₂: existence of an independent set of size `s`
  let B₂ : Finset (EdgeType n → Bool) :=
    Finset.univ.filter fun ω =>
      ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∀ u ∈ S, ∀ v ∈ S, ¬ (graphOf n ω).Adj u v
  -- Step A: `P(B₁) < 1 / 2` via Markov's inequality
  have hP_B1 : ∑ ω ∈ B₁, prodWeight p ω < (1 : ℚ) / 2 := by
    have hks_pos : (0 : ℚ) < ((k * s : ℕ) : ℚ) := by
      have : 0 < k * s := Nat.mul_pos hk1 (by omega)
      exact_mod_cast this
    have hmarkov : ((k * s : ℕ) : ℚ) * ∑ ω ∈ B₁, prodWeight p ω ≤
        ∑ ω : EdgeType n → Bool, prodWeight p ω * ((badVerts g n ω).card : ℚ) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ B₁, ((k * s : ℕ) : ℚ) * prodWeight p ω
          ≤ ∑ ω ∈ B₁, prodWeight p ω * ((badVerts g n ω).card : ℚ) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hle : ((k * s : ℕ) : ℚ) ≤ ((badVerts g n ω).card : ℚ) := by
              exact_mod_cast (Finset.mem_filter.mp hω).2
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hle (prodWeight_nonneg hp0 hp1 ω)
        _ ≤ ∑ ω : EdgeType n → Bool, prodWeight p ω * ((badVerts g n ω).card : ℚ) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun ω =>
              mul_nonneg (prodWeight_nonneg hp0 hp1 ω) (Nat.cast_nonneg _)
    have hnp_eq : (n : ℚ) * p = ((2 * k * M : ℕ) : ℚ) := by
      have hn_cast : (n : ℚ) = (2 * k * M : ℕ) * (b : ℚ) := by
        have : n = (2 * k * M) * b := by
          dsimp only [n]
          rw [hs_eq]
          ring
        exact_mod_cast this
      rw [hn_cast]
      simp only [p]
      field_simp [hb_qpos.ne']
    have hsum_cyc : ∑ l ∈ Finset.Ico 3 g, ((n : ℚ) * p) ^ l < ((k * s : ℕ) : ℚ) / 2 := by
      rw [hnp_eq]
      have hterm : ∀ l ∈ Finset.Ico 3 g,
          (((2 * k * M : ℕ) : ℚ) ^ l) ≤ ((2 * k * M : ℕ) : ℚ) ^ (g - 1) := by
        intro l hl
        have hle : l ≤ g - 1 := by
          have := (Finset.mem_Ico.mp hl).2
          omega
        have hbase : (1 : ℚ) ≤ ((2 * k * M : ℕ) : ℚ) := by
          have : 1 ≤ 2 * k * M := by nlinarith
          exact_mod_cast this
        exact pow_le_pow_right₀ hbase hle
      have hcard_ico : (Finset.Ico 3 g).card ≤ g := by
        rw [Nat.card_Ico]; omega
      have hbound_nat : 2 * g * (2 * k * M) ^ (g - 1) < k * s := by
        have hM_big : 2 * g * (2 * k) ^ (g - 1) < M := by omega
        have hpow_M : M ≤ M ^ (g + 1) := by
          calc M = M ^ 1 := (pow_one M).symm
            _ ≤ M ^ (g + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hstep1 : 2 * g * (2 * k) ^ (g - 1) < k * M ^ (g + 1) := by
          have h1 : 2 * g * (2 * k) ^ (g - 1) < M ^ (g + 1) := lt_of_lt_of_le hM_big hpow_M
          nlinarith
        have hpos_Mg : 0 < M ^ (g - 1) := pow_pos (by omega) _
        have hstep2 : (2 * g * (2 * k) ^ (g - 1)) * M ^ (g - 1) <
            (k * M ^ (g + 1)) * M ^ (g - 1) :=
          Nat.mul_lt_mul_of_pos_right hstep1 hpos_Mg
        have hlhs : 2 * g * (2 * k * M) ^ (g - 1) =
            (2 * g * (2 * k) ^ (g - 1)) * M ^ (g - 1) := by
          rw [mul_pow]; ring
        have hrhs : k * s = (k * M ^ (g + 1)) * M ^ (g - 1) := by
          dsimp only [s]
          rw [mul_assoc, ← pow_add, show (g + 1) + (g - 1) = 2 * g by omega]
        omega
      calc ∑ l ∈ Finset.Ico 3 g, ((2 * k * M : ℕ) : ℚ) ^ l
          ≤ ∑ _ ∈ Finset.Ico 3 g, ((2 * k * M : ℕ) : ℚ) ^ (g - 1) := Finset.sum_le_sum hterm
        _ = ((Finset.Ico 3 g).card : ℚ) * ((2 * k * M : ℕ) : ℚ) ^ (g - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (g : ℚ) * ((2 * k * M : ℕ) : ℚ) ^ (g - 1) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ico) (by positivity)
        _ < ((k * s : ℕ) : ℚ) / 2 := by
            have hq : (2 : ℚ) * (g : ℚ) * ((2 * k * M : ℕ) : ℚ) ^ (g - 1) <
                ((k * s : ℕ) : ℚ) := by
              exact_mod_cast hbound_nat
            linarith
    have hcomb := le_trans hmarkov (sum_prodWeight_card_badVerts_le g n hp0 hp1)
    have hlt : ((k * s : ℕ) : ℚ) * ∑ ω ∈ B₁, prodWeight p ω < ((k * s : ℕ) : ℚ) / 2 :=
      lt_of_le_of_lt hcomb hsum_cyc
    have hlt2 : ((k * s : ℕ) : ℚ) * ∑ ω ∈ B₁, prodWeight p ω <
        ((k * s : ℕ) : ℚ) * ((1 : ℚ) / 2) := by linarith
    exact lt_of_mul_lt_mul_left hlt2 hks_pos.le
  -- Step B: `P(B₂) < 1 / 2` via union bound + Bernoulli inequality (no logarithms!)
  have hP_B2 : ∑ ω ∈ B₂, prodWeight p ω < (1 : ℚ) / 2 := by
    have hpow_bound : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (1 - p) ^ (pairsIn S).card ≤ ((1 : ℚ) / (2 ^ r : ℚ)) ^ s := by
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hpairs_ge : s * r * b ≤ (pairsIn S).card := by
        have h2 := two_mul_card_pairsIn_ge S
        rw [hScard] at h2
        have hs_sub : 2 * r * b ≤ s - 1 := by
          have hs2 : s = 2 * (2 * r * b) := by
            rw [hs_eq]
            dsimp only [M]
            ring
          have hrb : 1 ≤ r * b := Nat.mul_pos hr_pos hb_pos
          omega
        have hmul : 2 * (s * r * b) ≤ s * (s - 1) := by
          calc 2 * (s * r * b) = s * (2 * r * b) := by ring
            _ ≤ s * (s - 1) := Nat.mul_le_mul_left s hs_sub
        have hle2 : 2 * (s * r * b) ≤ 2 * (pairsIn S).card := le_trans hmul h2
        omega
      have h1mp_le1 : 1 - p ≤ 1 := by linarith
      have h1mp_nn : 0 ≤ 1 - p := by linarith
      calc (1 - p) ^ (pairsIn S).card
          ≤ (1 - p) ^ (s * r * b) := pow_le_pow_of_le_one h1mp_nn h1mp_le1 hpairs_ge
        _ = ((1 - p) ^ b) ^ (s * r) := by rw [← pow_mul, mul_comm b (s * r)]
        _ ≤ ((1 : ℚ) / 2) ^ (s * r) :=
            pow_le_pow_left₀ (pow_nonneg h1mp_nn b) (bernoulli_inv_bound hb_pos) (s * r)
        _ = (((1 : ℚ) / 2) ^ r) ^ s := by rw [← pow_mul, mul_comm r s]
        _ = ((1 : ℚ) / (2 ^ r : ℚ)) ^ s := by rw [one_div_pow]
    have h2n_le_2r : 2 * n ≤ 2 ^ r := by
      have hstep1 : 2 * n * d.factorial ≤ m ^ d := by
        have hcoef : 4 * k * 8 ^ (2 * g) * d.factorial ≤ m := by omega
        have hn_expand : 2 * n = 4 * k * 8 ^ (2 * g) * m ^ (2 * g) := by
          dsimp only [n, s]
          rw [hM_eq, mul_pow]
          ring
        calc 2 * n * d.factorial
            = (4 * k * 8 ^ (2 * g) * d.factorial) * m ^ (2 * g) := by rw [hn_expand]; ring
          _ ≤ m * m ^ (2 * g) := Nat.mul_le_mul_right _ hcoef
          _ = m ^ d := by dsimp only [d]; rw [← pow_succ']
      have hstep2 : m ^ d ≤ (2 * m).descFactorial d := descFactorial_two_mul_ge m d hm_ge_d
      have hstep3 : (2 * m).descFactorial d ≤ d.factorial * 2 ^ r := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left d.factorial (Nat.choose_le_two_pow (2 * m) d)
      have hcomb : 2 * n * d.factorial ≤ 2 ^ r * d.factorial := by
        calc 2 * n * d.factorial ≤ d.factorial * 2 ^ r := le_trans (le_trans hstep1 hstep2) hstep3
          _ = 2 ^ r * d.factorial := mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hcomb (Nat.factorial_pos d)
    have hunion : ∑ ω ∈ B₂, prodWeight p ω ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ ω ∈ Finset.univ.filter (fun ω : EdgeType n → Bool =>
            ∀ u ∈ S, ∀ v ∈ S, ¬ (graphOf n ω).Adj u v), prodWeight p ω := by
      have hsub : B₂ ⊆ ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion fun S =>
          Finset.univ.filter (fun ω : EdgeType n → Bool =>
            ∀ u ∈ S, ∀ v ∈ S, ¬ (graphOf n ω).Adj u v) := by
        intro ω hω
        rcases (Finset.mem_filter.mp hω).2 with ⟨S, hS, hind⟩
        rw [Finset.mem_biUnion]
        exact ⟨S, hS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩⟩
      calc ∑ ω ∈ B₂, prodWeight p ω
          ≤ ∑ ω ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion fun S =>
              Finset.univ.filter (fun ω : EdgeType n → Bool =>
                ∀ u ∈ S, ∀ v ∈ S, ¬ (graphOf n ω).Adj u v), prodWeight p ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => prodWeight_nonneg hp0 hp1 ω
        _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              ∑ ω ∈ Finset.univ.filter (fun ω : EdgeType n → Bool =>
                ∀ u ∈ S, ∀ v ∈ S, ¬ (graphOf n ω).Adj u v), prodWeight p ω :=
            sum_biUnion_le_of_nonneg (fun ω => prodWeight_nonneg hp0 hp1 ω) _ _
    have heach : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        ∑ ω ∈ Finset.univ.filter (fun ω : EdgeType n → Bool =>
          ∀ u ∈ S, ∀ v ∈ S, ¬ (graphOf n ω).Adj u v), prodWeight p ω =
          (1 - p) ^ (pairsIn S).card := by
      intro S _
      have hfilt : Finset.univ.filter (fun ω : EdgeType n → Bool =>
            ∀ u ∈ S, ∀ v ∈ S, ¬ (graphOf n ω).Adj u v) =
          Finset.univ.filter (fun ω : EdgeType n → Bool =>
            ∀ e ∈ pairsIn S, ω e = false) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact isIndep_iff_pairsIn_false ω S
      rw [hfilt, sum_prodWeight_filter_eq]
      rfl
    have hcard_choose : (((Finset.univ : Finset (Fin n)).powersetCard s).card : ℚ) ≤ (n : ℚ) ^ s := by
      have : ((Finset.univ : Finset (Fin n)).powersetCard s).card ≤ n ^ s := by
        rw [Finset.card_powersetCard, Finset.card_fin]
        exact Nat.choose_le_pow n s
      exact_mod_cast this
    have hn_div_2r : (n : ℚ) / (2 ^ r : ℚ) ≤ (1 : ℚ) / 2 := by
      have h2rq : (2 : ℚ) * (n : ℚ) ≤ (2 ^ r : ℚ) := by exact_mod_cast h2n_le_2r
      have h2r_pos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
      rw [div_le_div_iff₀ h2r_pos (by norm_num : (0 : ℚ) < 2)]
      linarith
    calc ∑ ω ∈ B₂, prodWeight p ω
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s, (1 - p) ^ (pairsIn S).card := by
          rwa [Finset.sum_congr rfl heach] at hunion
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard s, ((1 : ℚ) / (2 ^ r : ℚ)) ^ s :=
          Finset.sum_le_sum hpow_bound
      _ = (((Finset.univ : Finset (Fin n)).powersetCard s).card : ℚ) *
            ((1 : ℚ) / (2 ^ r : ℚ)) ^ s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℚ) ^ s * ((1 : ℚ) / (2 ^ r : ℚ)) ^ s :=
          mul_le_mul_of_nonneg_right hcard_choose (by positivity)
      _ = ((n : ℚ) / (2 ^ r : ℚ)) ^ s := by
          rw [← mul_pow, mul_one_div]
      _ ≤ ((1 : ℚ) / 2) ^ s := pow_le_pow_left₀ (by positivity) hn_div_2r s
      _ ≤ ((1 : ℚ) / 2) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) hs_ge2
      _ < (1 : ℚ) / 2 := by norm_num
  -- Step C: There exists a good outcome `ω₀ ∉ B₁ ∪ B₂`
  have hexists : ∃ ω₀ : EdgeType n → Bool, ω₀ ∉ B₁ ∧ ω₀ ∉ B₂ := by
    by_contra hnone
    push Not at hnone
    have huniv : Finset.univ ⊆ B₁ ∪ B₂ := by
      intro ω _
      rw [Finset.mem_union]
      by_cases h1 : ω ∈ B₁
      · exact Or.inl h1
      · exact Or.inr (hnone ω h1)
    have h1 : (1 : ℚ) ≤ ∑ ω ∈ B₁ ∪ B₂, prodWeight p ω := by
      rw [← sum_prodWeight_eq_one (ι := EdgeType n) p]
      exact Finset.sum_le_sum_of_subset_of_nonneg huniv fun ω _ _ => prodWeight_nonneg hp0 hp1 ω
    have h2 : ∑ ω ∈ B₁ ∪ B₂, prodWeight p ω ≤
        ∑ ω ∈ B₁, prodWeight p ω + ∑ ω ∈ B₂, prodWeight p ω :=
      sum_union_le_of_nonneg (fun ω => prodWeight_nonneg hp0 hp1 ω) B₁ B₂
    linarith
  rcases hexists with ⟨ω₀, hnotB1, hnotB2⟩
  have hbad_lt : (badVerts g n ω₀).card < k * s := by
    have := (Finset.mem_filter.not.mp hnotB1)
    push Not at this
    exact this (Finset.mem_univ ω₀)
  have hno_indep : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      ∃ u ∈ S, ∃ v ∈ S, (graphOf n ω₀).Adj u v := by
    have := Finset.mem_filter.not.mp hnotB2
    push Not at this
    exact this (Finset.mem_univ ω₀)
  -- Step D: Induced subgraph `G'` on `V' = { v : Fin n // v ∉ badVerts g n ω₀ }`
  let goodSet : Set (Fin n) := { v : Fin n | v ∉ badVerts g n ω₀ }
  let G' : SimpleGraph goodSet := (graphOf n ω₀).induce goodSet
  have hgirth' : (g : ℕ∞) ≤ G'.egirth := le_egirth_induce_compl_badVerts g n ω₀
  have hcard_good : k * s < Fintype.card goodSet := by
    have hcompl : Fintype.card goodSet = (Finset.univ \ badVerts g n ω₀).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext v
      simp [goodSet]
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
    have h2ks : n = 2 * (k * s) := by dsimp only [n]; ring
    omega
  have hnot_col : ¬ G'.Colorable k := by
    rintro ⟨C⟩
    have hsum : Fintype.card goodSet =
        ∑ c : Fin k, (Finset.univ.filter fun v : goodSet => C v = c).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := C) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    have hex_big : ∃ c : Fin k, s ≤ (Finset.univ.filter fun v : goodSet => C v = c).card := by
      by_contra hsmall
      push Not at hsmall
      have hle : ∑ c : Fin k, (Finset.univ.filter fun v : goodSet => C v = c).card ≤
          ∑ _ : Fin k, s := Finset.sum_le_sum fun c _ => (hsmall c).le
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
      omega
    rcases hex_big with ⟨c, hc_ge⟩
    let T : Finset (Fin n) := (Finset.univ.filter fun v : goodSet => C v = c).image Subtype.val
    have hT_card : s ≤ T.card := by
      rwa [Finset.card_image_of_injective _ Subtype.val_injective]
    rcases Finset.exists_subset_card_eq hT_card with ⟨S, hST, hScard⟩
    have hSmem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
    rcases hno_indep S hSmem with ⟨u, huS, v, hvS, hadj⟩
    rcases Finset.mem_image.mp (hST huS) with ⟨u', hu', rfl⟩
    rcases Finset.mem_image.mp (hST hvS) with ⟨v', hv', rfl⟩
    have hCu : C u' = c := (Finset.mem_filter.mp hu').2
    have hCv : C v' = c := (Finset.mem_filter.mp hv').2
    exact C.valid (v := u') (w := v') hadj (hCu.trans hCv.symm)
  have hchi' : (k : ℕ∞) < G'.chromaticNumber := by
    rw [lt_iff_not_ge, SimpleGraph.chromaticNumber_le_iff_colorable]
    exact hnot_col
  -- Transport `G'` along `Fintype.equivFin goodSet` to `SimpleGraph (Fin V)`
  let e := Fintype.equivFin goodSet
  let Gfin : SimpleGraph (Fin (Fintype.card goodSet)) := G'.map e.toEmbedding
  have hiso : G' ≃g Gfin := SimpleGraph.Iso.map e G'
  refine ⟨Fintype.card goodSet, Gfin, ?_, ?_⟩
  · rwa [← hiso.egirth_eq]
  · have hmono : G'.chromaticNumber ≤ Gfin.chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom hiso.toHom
    exact lt_of_lt_of_le hchi' hmono

/-! ### 7. Exact Girth `g` via Disjoint Union with `cycleGraph g` -/

private lemma fin_add_one_val {m : ℕ} (x : Fin (m + 3)) :
    (x + 1).val = (x.val + 1) % (m + 3) := by
  change (x.val + (1 : Fin (m + 3)).val) % (m + 3) = (x.val + 1) % (m + 3)
  simp

private lemma fin_sub_one_add_one {m : ℕ} (x : Fin (m + 3)) :
    (x - 1) + 1 = x := by
  apply Fin.ext
  have hx := x.isLt
  have h1 : (1 : Fin (m + 3)).val = 1 := by simp
  change ((x - 1).val + (1 : Fin (m + 3)).val) % (m + 3) = x.val
  rw [h1, Fin.val_sub, h1]
  by_cases hx0 : x.val = 0
  · rw [hx0, add_zero, Nat.mod_eq_of_lt (show m + 3 - 1 < m + 3 by omega), show m + 3 - 1 + 1 = m + 3 by omega, Nat.mod_self]
  · have : ((m + 3) - 1 + x.val) % (m + 3) = x.val - 1 := by
      have : (m + 3) - 1 + x.val = (m + 3) + (x.val - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    rw [show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hx]

private lemma cycleGraph_cycle_length_ge_of_step_plus {m : ℕ} {u : Fin (m + 3)}
    (p : (SimpleGraph.cycleGraph (m + 3)).Walk u u) (hp : p.IsCycle)
    (h1 : p.getVert 1 = u + 1) : m + 3 ≤ p.length := by
  have hl3 : 3 ≤ p.length := hp.three_le_length
  have hval : ∀ i : ℕ, i ≤ p.length → (p.getVert i).val = (u.val + i) % (m + 3) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i with
      | 0 =>
        rw [Walk.getVert_zero, add_zero, Nat.mod_eq_of_lt u.isLt]
      | 1 =>
        rw [h1, fin_add_one_val]
      | j + 2 =>
        have hj1 : j + 1 < p.length := by omega
        have hadj : (SimpleGraph.cycleGraph (m + 3)).Adj
            (p.getVert (j + 1)) (p.getVert (j + 2)) := p.adj_getVert_succ hj1
        have hmem : p.getVert (j + 2) ∈
            (SimpleGraph.cycleGraph (m + 3)).neighborSet (p.getVert (j + 1)) := hadj
        rw [SimpleGraph.cycleGraph_neighborSet] at hmem
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        have hprev1 : (p.getVert (j + 1)).val = (u.val + (j + 1)) % (m + 3) :=
          ih (j + 1) (by omega) (by omega)
        have hprev0 : (p.getVert j).val = (u.val + j) % (m + 3) :=
          ih j (by omega) (by omega)
        have hne : p.getVert j ≠ p.getVert (j + 2) :=
          hp.getVert_sub_one_ne_getVert_add_one (i := j + 1) (by omega)
        rcases hmem with hsub | hadd
        · exfalso
          apply hne
          have hstep : p.getVert j + 1 = p.getVert (j + 1) := by
            apply Fin.ext
            rw [fin_add_one_val, hprev0, hprev1, Nat.mod_add_mod, add_assoc]
          have hback : p.getVert (j + 2) + 1 = p.getVert (j + 1) := by
            rw [hsub, fin_sub_one_add_one]
          have hsame : p.getVert j + 1 = p.getVert (j + 2) + 1 := hstep.trans hback.symm
          apply Fin.ext
          have hv := congrArg Fin.val hsame
          rw [fin_add_one_val, fin_add_one_val] at hv
          have ha := (p.getVert j).isLt
          have hb := (p.getVert (j + 2)).isLt
          by_cases ha1 : (p.getVert j).val + 1 < m + 3 <;>
          by_cases hb1 : (p.getVert (j + 2)).val + 1 < m + 3
          · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv; omega
          · have : (p.getVert (j + 2)).val + 1 = m + 3 := by omega
            rw [Nat.mod_eq_of_lt ha1, this, Nat.mod_self] at hv; omega
          · have : (p.getVert j).val + 1 = m + 3 := by omega
            rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hv; omega
          · omega
        · rw [hadd, fin_add_one_val, hprev1, Nat.mod_add_mod, add_assoc]
  have hend := hval p.length le_rfl
  rw [Walk.getVert_length] at hend
  have hu_lt := u.isLt
  have hmod0 : p.length % (m + 3) = 0 := by
    have h1 : (u.val + p.length % (m + 3)) % (m + 3) = u.val := by
      rw [Nat.add_mod_mod]
      exact hend.symm
    have hrem : p.length % (m + 3) < m + 3 := Nat.mod_lt _ (by omega)
    by_cases hsum : u.val + p.length % (m + 3) < m + 3
    · rw [Nat.mod_eq_of_lt hsum] at h1; omega
    · have hred : (u.val + p.length % (m + 3)) % (m + 3) = u.val + p.length % (m + 3) - (m + 3) := by
        calc (u.val + p.length % (m + 3)) % (m + 3)
            = ((m + 3) + (u.val + p.length % (m + 3) - (m + 3))) % (m + 3) := by congr 1; omega
          _ = (u.val + p.length % (m + 3) - (m + 3)) % (m + 3) := Nat.add_mod_left _ _
          _ = u.val + p.length % (m + 3) - (m + 3) := Nat.mod_eq_of_lt (by omega)
      rw [hred] at h1; omega
  exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod0)

private lemma cycleGraph_egirth_eq (m : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).egirth = ((m + 3 : ℕ) : ℕ∞) := by
  apply le_antisymm
  · have hc := SimpleGraph.cycleGraph.isCycle_cycle (n := m)
    have hle := hc.egirth_le_length
    simpa [SimpleGraph.cycleGraph.length_cycle] using hle
  · rw [SimpleGraph.le_egirth]
    intro u p hp
    have hl3 : 3 ≤ p.length := hp.three_le_length
    have hadj01 : (SimpleGraph.cycleGraph (m + 3)).Adj (p.getVert 0) (p.getVert 1) :=
      p.adj_getVert_succ (by omega)
    rw [Walk.getVert_zero] at hadj01
    have hmem01 : p.getVert 1 ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet u := hadj01
    rw [SimpleGraph.cycleGraph_neighborSet] at hmem01
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem01
    have hle_nat : m + 3 ≤ p.length := by
      rcases hmem01 with h1 | h1
      · have hrev_cyc : p.reverse.IsCycle := hp.reverse
        have hadj_rev : (SimpleGraph.cycleGraph (m + 3)).Adj u (p.reverse.getVert 1) := by
          have := p.reverse.adj_getVert_succ (i := 0) (by rw [Walk.length_reverse]; omega)
          simpa [Walk.getVert_zero] using this
        have hmem_rev : p.reverse.getVert 1 ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet u := hadj_rev
        rw [SimpleGraph.cycleGraph_neighborSet] at hmem_rev
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem_rev
        have hne_snd : p.getVert 1 ≠ p.reverse.getVert 1 := by
          have hpen : p.reverse.getVert 1 = p.penultimate := by
            rw [Walk.getVert_reverse]
          rw [hpen]
          exact hp.snd_ne_penultimate
        have hrev1 : p.reverse.getVert 1 = u + 1 := by
          rcases hmem_rev with hsub | hadd
          · exact absurd (h1.trans hsub.symm) hne_snd
          · exact hadd
        have := cycleGraph_cycle_length_ge_of_step_plus p.reverse hrev_cyc hrev1
        simpa [Walk.length_reverse] using this
      · exact cycleGraph_cycle_length_ge_of_step_plus p hp h1
    exact_mod_cast hle_nat

private lemma exists_walk_sum_left_aux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {a b : V ⊕ W} (w : (G ⊕g H).Walk a b) (u v : V)
      (ha : a = .inl u) (hb : b = .inl v),
      ∃ w' : G.Walk u v, w'.map SimpleGraph.Embedding.sumInl.toHom = ha ▸ hb ▸ w := by
  intro a b w
  induction w with
  | nil =>
    intro u v ha hb
    subst ha
    have huv : u = v := Sum.inl.inj hb
    subst huv
    exact ⟨Walk.nil, rfl⟩
  | @cons a c b hadj tail ih =>
    intro u v ha hb
    subst ha
    cases c with
    | inr y => exact absurd hadj (SimpleGraph.not_adj_sum_inl_inr u y)
    | inl u' =>
      have hadj' : G.Adj u u' := SimpleGraph.sum_adj_inl.mp hadj
      rcases ih u' v rfl hb with ⟨w', hw'⟩
      subst hb
      refine ⟨Walk.cons hadj' w', ?_⟩
      dsimp only at hw' ⊢
      rw [Walk.map_cons, hw']; rfl

private lemma exists_walk_sum_right_aux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ {a b : V ⊕ W} (w : (G ⊕g H).Walk a b) (u v : W)
      (ha : a = .inr u) (hb : b = .inr v),
      ∃ w' : H.Walk u v, w'.map SimpleGraph.Embedding.sumInr.toHom = ha ▸ hb ▸ w := by
  intro a b w
  induction w with
  | nil =>
    intro u v ha hb
    subst ha
    have huv : u = v := Sum.inr.inj hb
    subst huv
    exact ⟨Walk.nil, rfl⟩
  | @cons a c b hadj tail ih =>
    intro u v ha hb
    subst ha
    cases c with
    | inl x => exact absurd hadj.symm (SimpleGraph.not_adj_sum_inl_inr x u)
    | inr u' =>
      have hadj' : H.Adj u u' := SimpleGraph.sum_adj_inr.mp hadj
      rcases ih u' v rfl hb with ⟨w', hw'⟩
      subst hb
      refine ⟨Walk.cons hadj' w', ?_⟩
      dsimp only at hw' ⊢
      rw [Walk.map_cons, hw']; rfl

private lemma egirth_sum_eq_min {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).egirth = min G.egirth H.egirth := by
  apply le_antisymm
  · exact le_min
      (SimpleGraph.IsContained.egirth_le ⟨SimpleGraph.Embedding.sumInl.toCopy⟩)
      (SimpleGraph.IsContained.egirth_le ⟨SimpleGraph.Embedding.sumInr.toCopy⟩)
  · rw [SimpleGraph.le_egirth]
    intro a w hw
    cases a with
    | inl u =>
      rcases exists_walk_sum_left_aux w u u rfl rfl with ⟨w', hw'⟩
      dsimp only at hw'
      have hw'_cyc : w'.IsCycle := by
        rw [← hw'] at hw
        exact Walk.IsCycle.of_map hw
      have hlen : w'.length = w.length := by
        rw [← Walk.length_map (SimpleGraph.Embedding.sumInl.toHom) w', hw']; rfl
      calc min G.egirth H.egirth ≤ G.egirth := min_le_left _ _
        _ ≤ w'.length := hw'_cyc.egirth_le_length
        _ = w.length := by rw [hlen]
    | inr u =>
      rcases exists_walk_sum_right_aux w u u rfl rfl with ⟨w', hw'⟩
      dsimp only at hw'
      have hw'_cyc : w'.IsCycle := by
        rw [← hw'] at hw
        exact Walk.IsCycle.of_map hw
      have hlen : w'.length = w.length := by
        rw [← Walk.length_map (SimpleGraph.Embedding.sumInr.toHom) w', hw']; rfl
      calc min G.egirth H.egirth ≤ H.egirth := min_le_right _ _
        _ ≤ w'.length := hw'_cyc.egirth_le_length
        _ = w.length := by rw [hlen]

/-- **Erdős's 1959 Theorem (exact girth `= g`)**: for every `g ≥ 3` and every `k : ℕ`, there exists
a finite simple graph `G` on `Fin V` with exact girth `G.girth = g`, `G.egirth = (g : ℕ∞)`, and
chromatic number strictly greater than `k` (`(k : ℕ∞) < G.chromaticNumber`). -/
theorem erdos_1959_exact (g : ℕ) (hg : 3 ≤ g) (k : ℕ) :
    ∃ (V : ℕ) (G : SimpleGraph (Fin V)),
      G.girth = g ∧ G.egirth = (g : ℕ∞) ∧ (k : ℕ∞) < G.chromaticNumber := by
  rcases erdos_1959_ge g hg k with ⟨V', G', hg', hchi'⟩
  let H := G' ⊕g SimpleGraph.cycleGraph g
  have hcyc_egirth : (SimpleGraph.cycleGraph g).egirth = (g : ℕ∞) := by
    have hg_eq : g = (g - 3) + 3 := by omega
    rw [hg_eq]
    exact cycleGraph_egirth_eq (g - 3)
  have hH_egirth : H.egirth = (g : ℕ∞) := by
    dsimp only [H]
    rw [egirth_sum_eq_min, hcyc_egirth]
    exact min_eq_right hg'
  have hH_girth : H.girth = g := by
    unfold SimpleGraph.girth
    rw [hH_egirth]
    rfl
  have hH_chi : (k : ℕ∞) < H.chromaticNumber := by
    rw [lt_iff_not_ge, SimpleGraph.chromaticNumber_le_iff_colorable] at hchi' ⊢
    intro hcol
    exact hchi' (SimpleGraph.Colorable.of_sum_left hcol)
  let e : Fin V' ⊕ Fin g ≃ Fin (V' + g) := finSumFinEquiv
  let Gfin : SimpleGraph (Fin (V' + g)) := H.map e.toEmbedding
  have hiso : H ≃g Gfin := SimpleGraph.Iso.map e H
  refine ⟨V' + g, Gfin, ?_, ?_, ?_⟩
  · rwa [← hiso.girth_eq]
  · rwa [← hiso.egirth_eq]
  · exact lt_of_lt_of_le hH_chi (SimpleGraph.chromaticNumber_mono_of_hom hiso.toHom)

/-! ### 8. Decisive Disproof Theorems for Conjecture 00000003959 -/

/-- **Main Disproof 1 (No Upper Bound for Exact Girth `g`)**:
There is NO bounding function `f : ℕ → ℕ` that eventually bounds the chromatic number of all
finite simple graphs of exact girth `g`. -/
theorem conjecture_00000003959_false_no_bound_exact :
    ¬ ∃ (f : ℕ → ℕ) (g₀ : ℕ), ∀ g ≥ g₀, ∀ (V : ℕ) (G : SimpleGraph (Fin V)),
      G.girth = g → G.chromaticNumber ≤ (f g : ℕ∞) := by
  rintro ⟨f, g₀, hf⟩
  let g := max g₀ 3
  rcases erdos_1959_exact g (le_max_right g₀ 3) (f g) with ⟨V, G, hgirth, _, hchi⟩
  exact not_lt_of_ge (hf g (le_max_left g₀ 3) V G hgirth) hchi

/-- **Main Disproof 2 (No Upper Bound for High Girth `≥ g`)**:
Under the conjecture's definition ("high girth means girth at least `g`"), there is NO bounding
function `f : ℕ → ℕ` that eventually bounds the chromatic number of all finite simple graphs
with `g ≤ G.egirth`. -/
theorem conjecture_00000003959_false_no_bound_ge :
    ¬ ∃ (f : ℕ → ℕ) (g₀ : ℕ), ∀ g ≥ g₀, ∀ (V : ℕ) (G : SimpleGraph (Fin V)),
      (g : ℕ∞) ≤ G.egirth → G.chromaticNumber ≤ (f g : ℕ∞) := by
  rintro ⟨f, g₀, hf⟩
  let g := max g₀ 3
  rcases erdos_1959_ge g (le_max_right g₀ 3) (f g) with ⟨V, G, hegirth, hchi⟩
  exact not_lt_of_ge (hf g (le_max_left g₀ 3) V G hegirth) hchi

/-- **Main Disproof 3 (Literal `(1 + o(1)) * g / log g` Asymptotic Bound, Exact Girth `= g`)**:
Directly refutes the literal upper-bound claim `(1 + ε(g)) * g / log g` for ANY function
`ε : ℕ → ℝ` (in particular any `ε(g) = o(1)`). -/
theorem conjecture_00000003959_false_asymptotic_exact :
    ¬ ∃ (ε : ℕ → ℝ) (g₀ : ℕ), ∀ g ≥ g₀, ∀ (V : ℕ) (G : SimpleGraph (Fin V)),
      G.girth = g →
        (G.chromaticNumber.toNat : ℝ) ≤ (1 + ε g) * ((g : ℝ) / Real.log (g : ℝ)) := by
  rintro ⟨ε, g₀, hε⟩
  let g := max g₀ 3
  let k : ℕ := Nat.ceil ((1 + ε g) * ((g : ℝ) / Real.log (g : ℝ)))
  rcases erdos_1959_exact g (le_max_right g₀ 3) k with ⟨V, G, hgirth, _, hchi⟩
  have hbound := hε g (le_max_left g₀ 3) V G hgirth
  have hfin : G.chromaticNumber ≠ ⊤ := by
    have hle : G.chromaticNumber ≤ (V : ℕ∞) :=
      (SimpleGraph.Colorable.chromaticNumber_le ⟨G.selfColoring⟩)
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top V) hle
  have hchi_nat : k < G.chromaticNumber.toNat := by
    have hcast : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hfin
    rw [← hcast] at hchi
    exact_mod_cast hchi
  have hk_ge : (1 + ε g) * ((g : ℝ) / Real.log (g : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
  have hchi_real : (k : ℝ) < (G.chromaticNumber.toNat : ℝ) := by exact_mod_cast hchi_nat
  linarith

/-- **Main Disproof 4 (Literal `(1 + o(1)) * g / log g` Asymptotic Bound, Girth `≥ g`)**:
Directly refutes the literal upper-bound claim under the `g ≤ G.egirth` ("girth at least `g`")
interpretation as well. -/
theorem conjecture_00000003959_false_asymptotic_ge :
    ¬ ∃ (ε : ℕ → ℝ) (g₀ : ℕ), ∀ g ≥ g₀, ∀ (V : ℕ) (G : SimpleGraph (Fin V)),
      (g : ℕ∞) ≤ G.egirth →
        (G.chromaticNumber.toNat : ℝ) ≤ (1 + ε g) * ((g : ℝ) / Real.log (g : ℝ)) := by
  rintro ⟨ε, g₀, hε⟩
  let g := max g₀ 3
  let k : ℕ := Nat.ceil ((1 + ε g) * ((g : ℝ) / Real.log (g : ℝ)))
  rcases erdos_1959_ge g (le_max_right g₀ 3) k with ⟨V, G, hegirth, hchi⟩
  have hbound := hε g (le_max_left g₀ 3) V G hegirth
  have hfin : G.chromaticNumber ≠ ⊤ := by
    have hle : G.chromaticNumber ≤ (V : ℕ∞) :=
      (SimpleGraph.Colorable.chromaticNumber_le ⟨G.selfColoring⟩)
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top V) hle
  have hchi_nat : k < G.chromaticNumber.toNat := by
    have hcast : (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat hfin
    rw [← hcast] at hchi
    exact_mod_cast hchi
  have hk_ge : (1 + ε g) * ((g : ℝ) / Real.log (g : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
  have hchi_real : (k : ℝ) < (G.chromaticNumber.toNat : ℝ) := by exact_mod_cast hchi_nat
  linarith

end Solution
