module

public import Paper.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases

/-!
# The 24-Vertex Counterexample Graph `G24` (`arXiv:2601.19775`)

We construct an explicit 24-vertex connected simple graph `G24 : SimpleGraph (Fin 24)` of minimum
degree `4` (`Hub + AG(2, 3) + 2 parallel-class guards`) and certify all of its exact invariants
directly in the Lean 4 kernel (zero `sorry`, zero `native_decide`, zero `bv_decide`):

- `G24_connected : G24.Connected`
- `G24_four_le_degree : ∀ v : Fin 24, 4 ≤ G24.degree v` and `G24_degree_seven : G24.degree 7 = 4`
- `G24_minFortNumber_eq_six : minFortNumber G24 = 6`
- `G24_powerDomMaxObs_one_eq : powerDomMaxObs G24 1 = 15`
- `G24_powerDomMaxObs_two_eq : powerDomMaxObs G24 2 = 18`
- `G24_powerDomMaxObs_three_eq : powerDomMaxObs G24 3 = 24`
- `G24_powerDomNumber_eq_three : powerDomNumber G24 = 3`
- `G24_marginalObs_two_eq_three : marginalObs G24 2 = 3`

All upper bounds on `powerDomMaxObs` are certified via proof-carrying fort barriers (`cover1Forts`
and `cover2Forts`), and the lower bound `6 ≤ minFortNumber G24` is proved via a structural split on
`(0 ∈ F, |F ∩ P|, |F ∩ L|)` with depth-`≤ 12` kernel checks (`forAllSubsetsLe`).
-/

@[expose] public section

namespace Paper.PMU

open SimpleGraph

/-! ### 1. Definition of `G24`, Adjacency Lists, Connectivity, and Degrees -/

/-- 24-bit adjacency mask for each vertex of `G24`:
- `0`: hub `s` adjacent to the 12 lines `1..12` and 2 guards `22, 23` (degree 14).
- `1..12`: the 12 lines of `AG(2, 3)` (`1..3` in parallel class 0, `4..6` in class 1,
  `7..9` in class 2, `10..12` in class 3).
- `13..21`: the 9 points of `AG(2, 3)` (degree 4 each).
- `22, 23`: parallel-class guards `t₀` (adjacent to `0, 1, 2, 3`) and `t₁` (adjacent to `0, 4, 5, 6`). -/
def adjMask (v : Fin 24) : ℕ :=
  match v.val with
  | 0  => 12591102
  | 1  => 4251649
  | 2  => 4653057
  | 3  => 7864321
  | 4  => 8986625
  | 5  => 9584641
  | 6  => 10780673
  | 7  => 2236417
  | 8  => 802817
  | 9  => 1146881
  | 10 => 1318913
  | 11 => 2179073
  | 12 => 688129
  | 13 => 1170
  | 14 => 2338
  | 15 => 4674
  | 16 => 2580
  | 17 => 4260
  | 18 => 1348
  | 19 => 4376
  | 20 => 1576
  | 21 => 2248
  | 22 => 15
  | 23 => 113
  | _  => 0

/-- Explicit sorted adjacency list for each vertex of `G24`. -/
def adjList (v : Fin 24) : List (Fin 24) :=
  match v.val with
  | 0  => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23]
  | 1  => [0, 13, 14, 15, 22]
  | 2  => [0, 16, 17, 18, 22]
  | 3  => [0, 19, 20, 21, 22]
  | 4  => [0, 13, 16, 19, 23]
  | 5  => [0, 14, 17, 20, 23]
  | 6  => [0, 15, 18, 21, 23]
  | 7  => [0, 13, 17, 21]
  | 8  => [0, 14, 18, 19]
  | 9  => [0, 15, 16, 20]
  | 10 => [0, 13, 18, 20]
  | 11 => [0, 14, 16, 21]
  | 12 => [0, 15, 17, 19]
  | 13 => [1, 4, 7, 10]
  | 14 => [1, 5, 8, 11]
  | 15 => [1, 6, 9, 12]
  | 16 => [2, 4, 9, 11]
  | 17 => [2, 5, 7, 12]
  | 18 => [2, 6, 8, 10]
  | 19 => [3, 4, 8, 12]
  | 20 => [3, 5, 9, 10]
  | 21 => [3, 6, 7, 11]
  | 22 => [0, 1, 2, 3]
  | 23 => [0, 4, 5, 6]
  | _  => []

/-- 24-bit closed neighborhood mask `N[v]` for each vertex `v` of `G24`. -/
def closedMask (v : Fin 24) : ℕ :=
  adjMask v ||| (1 <<< v.val)

/-- The 24-vertex connected counterexample graph `G24` (`Hub + AG(2, 3) + 2 guards`). -/
def G24 : SimpleGraph (Fin 24) where
  Adj u v := (adjMask u).testBit v.val = true
  symm := ⟨by
    have h : ∀ u v : Fin 24, (adjMask u).testBit v.val = true →
        (adjMask v).testBit u.val = true := by decide
    exact fun u v ↦ h u v⟩
  loopless := ⟨by
    have h : ∀ u : Fin 24, (adjMask u).testBit u.val ≠ true := by decide
    exact fun u ↦ h u⟩

instance : DecidableRel G24.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((adjMask u).testBit v.val = true))

/-- Adjacency in `G24` agrees with membership in `adjList`. -/
theorem G24_adj_iff_mem_adjList (u v : Fin 24) : G24.Adj u v ↔ v ∈ adjList u := by
  decide +revert

/-- Every `adjList u` is duplicate-free. -/
theorem adjList_nodup (u : Fin 24) : (adjList u).Nodup := by
  decide +revert

private def viaZero (v : Fin 24) : Fin 24 :=
  if v.val < 13 then 0
  else if v.val < 16 then 1
  else if v.val < 19 then 2
  else if v.val < 22 then 3
  else 0

private lemma G24_reachable_zero (v : Fin 24) : G24.Reachable 0 v := by
  by_cases h0 : v = 0
  · subst h0
    exact SimpleGraph.Reachable.refl 0
  · by_cases hadj : G24.Adj 0 v
    · exact hadj.reachable
    · have h1 : ∀ w : Fin 24, w ≠ 0 → ¬ G24.Adj 0 w → G24.Adj 0 (viaZero w) := by decide
      have h2 : ∀ w : Fin 24, w ≠ 0 → ¬ G24.Adj 0 w → G24.Adj (viaZero w) w := by decide
      exact (h1 v h0 hadj).reachable.trans (h2 v h0 hadj).reachable

/-- `G24` is connected (every vertex lies at distance at most `2` from the hub `0`). -/
theorem G24_connected : G24.Connected :=
  ⟨fun u v ↦ (G24_reachable_zero u).symm.trans (G24_reachable_zero v)⟩

/-- The degree of each vertex `v` in `G24` equals `(adjList v).length`. -/
theorem G24_degree_eq (v : Fin 24) : G24.degree v = (adjList v).length := by
  have hnf : G24.neighborFinset v = (adjList v).toFinset := by
    ext u
    simp [SimpleGraph.mem_neighborFinset, G24_adj_iff_mem_adjList]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, List.toFinset_card_of_nodup (adjList_nodup v)]

/-- Every vertex of `G24` has degree at least `4`. -/
theorem G24_four_le_degree (v : Fin 24) : 4 ≤ G24.degree v := by
  rw [G24_degree_eq]
  have h : ∀ w : Fin 24, 4 ≤ (adjList w).length := by decide
  exact h v

/-- Vertex `7` attains the minimum degree `4` in `G24`. -/
theorem G24_degree_seven : G24.degree 7 = 4 := by
  rw [G24_degree_eq]
  decide

/-! ### 2. Bitmask Fort Representation and Proof-Carrying Soundness -/

/-- Vertex subset of `Fin 24` decoded from a 24-bit natural number mask `M`. -/
def maskToSet (M : ℕ) : Set (Fin 24) :=
  {v : Fin 24 | M.testBit v.val = true}

/-- Number of neighbors of `x` in `G24` whose bit is set in `M`. -/
def nbrCount (x : Fin 24) (M : ℕ) : ℕ :=
  (adjList x).countP (fun y ↦ M.testBit y.val)

/-- Number of vertices of `Fin 24` whose bit is set in `M`. -/
def maskCard (M : ℕ) : ℕ :=
  (List.finRange 24).countP (fun v ↦ M.testBit v.val)

/-- Computable kernel verifier certifying that bitmask `M` represents a fort of `G24`. -/
def isFortMask (M : ℕ) : Bool :=
  (List.finRange 24).any (fun v ↦ M.testBit v.val) &&
    (List.finRange 24).all (fun x ↦ M.testBit x.val || nbrCount x M != 1)

private lemma exists_ne_mem_of_nodup_two_le {α : Type*} {l : List α}
    (hnd : l.Nodup) (hlen : 2 ≤ l.length) {y : α} :
    ∃ z ∈ l, z ≠ y := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: t =>
    have hab : a ≠ b := by
      rw [List.nodup_cons] at hnd
      intro h
      exact hnd.1 (h ▸ List.mem_cons_self)
    by_cases hya : y = a
    · exact ⟨b, List.mem_cons_of_mem a List.mem_cons_self, hya ▸ hab.symm⟩
    · exact ⟨a, List.mem_cons_self, fun h ↦ hya h.symm⟩

/-- Soundness of `isFortMask`: every bitmask accepted by `isFortMask` decodes to a genuine fort
of `G24`. -/
theorem isFort_maskToSet {M : ℕ} (h : isFortMask M = true) :
    IsFort G24 (maskToSet M) := by
  simp only [isFortMask, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨v, _, hv⟩, hall⟩
  refine ⟨⟨v, hv⟩, fun x hx y hy hxy ↦ ?_⟩
  have hxf : M.testBit x.val = false := by
    cases hb : M.testBit x.val
    · rfl
    · exact (hx hb).elim
  have hne1 : nbrCount x M ≠ 1 := by
    have hx' := hall x (List.mem_finRange x)
    rw [hxf] at hx'
    exact hx'.resolve_left Bool.false_ne_true
  set l := (adjList x).filter (fun z ↦ M.testBit z.val)
  have hyl : y ∈ l := List.mem_filter.mpr ⟨(G24_adj_iff_mem_adjList x y).mp hxy, hy⟩
  have hpos : 0 < l.length := List.length_pos_of_mem hyl
  have hlen_eq : l.length = nbrCount x M := by
    rw [nbrCount, List.countP_eq_length_filter]
  have h2 : 2 ≤ l.length := by omega
  have hnd : l.Nodup := (adjList_nodup x).filter _
  obtain ⟨z, hzl, hzy⟩ := exists_ne_mem_of_nodup_two_le hnd h2 (y := y)
  have hzmem := List.mem_filter.mp hzl
  exact ⟨z, hzmem.2, hzy, (G24_adj_iff_mem_adjList x z).mpr hzmem.1⟩

/-- The cardinality of `maskToSet M` equals `maskCard M`. -/
theorem ncard_maskToSet (M : ℕ) : (maskToSet M).ncard = maskCard M := by
  set l := (List.finRange 24).filter (fun v ↦ M.testBit v.val)
  have hset : maskToSet M = (l.toFinset : Set (Fin 24)) := by
    ext v
    simp [maskToSet, l]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((List.nodup_finRange 24).filter _),
    maskCard, List.countP_eq_length_filter]

private lemma testBit_closedMask_of_eq_or_adj {v u : Fin 24} (h : u = v ∨ G24.Adj v u) :
    (closedMask v).testBit u.val = true := by
  rcases h with rfl | hadj
  · have hself : ∀ w : Fin 24, (closedMask w).testBit w.val = true := by decide
    exact hself u
  · have hstep : ∀ a b : Fin 24, G24.Adj a b → (closedMask a).testBit b.val = true := by decide
    exact hstep v u hadj

private lemma disjoint_closedNbr_maskToSet {S : Finset (Fin 24)} {M : ℕ}
    (h : ∀ v ∈ S, M &&& closedMask v = 0) :
    Disjoint (setClosedNeighborSet G24 (S : Set (Fin 24))) (maskToSet M) := by
  rw [Set.disjoint_left]
  intro u hu huM
  have hclosed : ∃ v ∈ S, (closedMask v).testBit u.val = true := by
    rcases hu with ⟨v, hvS, hvu⟩ | huS
    · exact ⟨v, hvS, testBit_closedMask_of_eq_or_adj (Or.inr hvu)⟩
    · exact ⟨u, huS, testBit_closedMask_of_eq_or_adj (Or.inl rfl)⟩
  rcases hclosed with ⟨v, hvS, hvbit⟩
  have hzero : (M &&& closedMask v).testBit u.val = false := by simp [h v hvS]
  rw [Nat.testBit_and, huM, hvbit] at hzero
  simp at hzero

/-! ### 3. Maximum Observance for `k = 1, 2, 3` and Power Domination Number `γ_P(G24) = 3` -/

/-- Seven forts of size `≥ 9` covering all 24 single-vertex closed neighborhoods of `G24`. -/
def cover1Forts : List ℕ :=
  [15456256, 2119146, 16083968, 145206, 2168540, 4186112, 14533376]

private lemma cover1Forts_valid :
    ∀ M ∈ cover1Forts, isFortMask M = true ∧ 9 ≤ maskCard M := by
  decide

private lemma cover1Forts_covers :
    ∀ v : Fin 24, ∃ M ∈ cover1Forts, M &&& closedMask v = 0 := by
  decide

/-- Every single-PMU placement in `G24` observes at most `15` vertices. -/
theorem G24_ncard_powerDomClosure_singleton_le (v : Fin 24) :
    (powerDomClosure G24 ({v} : Set (Fin 24))).ncard ≤ 15 := by
  obtain ⟨M, hM, hdisj⟩ := cover1Forts_covers v
  have ⟨hfort, hcard⟩ := cover1Forts_valid M hM
  have hbound := ncard_powerDomClosure_add_le_of_isFort (G := G24)
    (S := (({v} : Finset (Fin 24)) : Set (Fin 24)))
    (isFort_maskToSet hfort)
    (disjoint_closedNbr_maskToSet fun w hw ↦ by
      rw [Finset.mem_singleton.mp hw]
      exact hdisj)
  simp only [Finset.coe_singleton, ncard_maskToSet, Fintype.card_fin] at hbound
  omega

/-- Upper bound `powerDomMaxObs G24 1 ≤ 15`. -/
theorem G24_powerDomMaxObs_one_le : powerDomMaxObs G24 1 ≤ 15 := by
  refine powerDomMaxObs_le_of_forall fun S hcard ↦ ?_
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  simpa using G24_ncard_powerDomClosure_singleton_le v

/-- Closed neighborhood of the hub `{0}` contains 15 vertices (`{0..12, 22, 23}`). -/
private def hubClosedFinset : Finset (Fin 24) :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 22, 23}

/-- Placing a single PMU at the hub `0` observes exactly `15` vertices of `G24`. -/
theorem G24_ncard_powerDomClosure_zero :
    (powerDomClosure G24 ({0} : Set (Fin 24))).ncard = 15 := by
  apply le_antisymm (G24_ncard_powerDomClosure_singleton_le 0)
  have hsub : (hubClosedFinset : Set (Fin 24)) ⊆ setClosedNeighborSet G24 ({0} : Set (Fin 24)) := by
    intro v hv
    have hcheck : ∀ w ∈ hubClosedFinset, w = 0 ∨ G24.Adj 0 w := by decide
    rcases hcheck v hv with rfl | hadj
    · exact Or.inr rfl
    · exact Or.inl ⟨0, rfl, hadj⟩
  have hcard : (hubClosedFinset : Set (Fin 24)).ncard = 15 := by
    rw [Set.ncard_coe_finset]
    decide
  rw [← hcard]
  exact Set.ncard_le_ncard (hsub.trans (setClosedNeighborSet_subset_powerDomClosure G24 _))
    (Set.toFinite _)

/-- Exact single-PMU maximum observance: `maxObs(G24; 1) = 15`. -/
theorem G24_powerDomMaxObs_one_eq : powerDomMaxObs G24 1 = 15 := by
  apply le_antisymm G24_powerDomMaxObs_one_le
  have hle := le_powerDomMaxObs_of_card_eq (G := G24) (S := ({0} : Finset (Fin 24))) (k := 1)
    (Finset.card_singleton 0)
  simpa [G24_ncard_powerDomClosure_zero] using hle

/-- 41 forts of size `≥ 6` covering all 276 two-vertex closed neighborhoods of `G24`. -/
def cover2Forts : List ℕ :=
  [6534, 5840, 3850, 3588096, 1794048, 7008, 3504, 13803554, 13221906, 5772, 14909508,
   15802392, 14966850, 13508628, 13975588, 14450760, 2990080, 15351848, 3727360, 516096,
   12583934, 12590206, 6608, 6794, 6832, 6924, 5894, 5514, 3468, 5600, 3718, 3808,
   5936, 3920, 4128768, 1949696, 3383296, 3039232, 3497984, 2007040, 2867200]

private lemma cover2Forts_valid :
    ∀ M ∈ cover2Forts, isFortMask M = true ∧ 6 ≤ maskCard M := by
  decide

private lemma cover2Forts_covers :
    ∀ u v : Fin 24, u ≠ v →
      ∃ M ∈ cover2Forts, M &&& closedMask u = 0 ∧ M &&& closedMask v = 0 := by
  decide

/-- Upper bound `powerDomMaxObs G24 2 ≤ 18`. -/
theorem G24_powerDomMaxObs_two_le : powerDomMaxObs G24 2 ≤ 18 := by
  refine powerDomMaxObs_le_of_forall fun S hcard ↦ ?_
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨M, hM, hdu, hdv⟩ := cover2Forts_covers u v huv
  have ⟨hfort, hcardM⟩ := cover2Forts_valid M hM
  have hbound := ncard_powerDomClosure_add_le_of_isFort (G := G24)
    (S := (({u, v} : Finset (Fin 24)) : Set (Fin 24)))
    (isFort_maskToSet hfort)
    (disjoint_closedNbr_maskToSet fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hwv
      · exact hdu
      · rw [Finset.mem_singleton.mp hwv]
        exact hdv)
  simp only [ncard_maskToSet, Fintype.card_fin] at hbound
  omega

private def pair01ClosedFinset : Finset (Fin 24) :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 22, 23}

/-- Exact two-PMU maximum observance: `maxObs(G24; 2) = 18`. -/
theorem G24_powerDomMaxObs_two_eq : powerDomMaxObs G24 2 = 18 := by
  apply le_antisymm G24_powerDomMaxObs_two_le
  have hsub : (pair01ClosedFinset : Set (Fin 24)) ⊆
      setClosedNeighborSet G24 (({0, 1} : Finset (Fin 24)) : Set (Fin 24)) := by
    intro v hv
    have hcheck : ∀ w ∈ pair01ClosedFinset, w = 0 ∨ w = 1 ∨ G24.Adj 0 w ∨ G24.Adj 1 w := by decide
    rcases hcheck v hv with rfl | rfl | h0 | h1
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl ⟨0, by simp, h0⟩
    · exact Or.inl ⟨1, by simp, h1⟩
  have hcard : (pair01ClosedFinset : Set (Fin 24)).ncard = 18 := by
    rw [Set.ncard_coe_finset]
    decide
  have hle : 18 ≤ (powerDomClosure G24 (({0, 1} : Finset (Fin 24)) : Set (Fin 24))).ncard := by
    rw [← hcard]
    exact Set.ncard_le_ncard (hsub.trans (setClosedNeighborSet_subset_powerDomClosure G24 _))
      (Set.toFinite _)
  exact hle.trans (le_powerDomMaxObs_of_card_eq (G := G24) (S := ({0, 1} : Finset (Fin 24)))
    (k := 2) (by decide))

/-- The 3-vertex set `{0, 1, 2}` is a power dominating set of `G24` (reaches `Set.univ` in 1
zero-forcing step: `4 → 19`, `5 → 20`, `6 → 21`). -/
theorem G24_isPowerDominatingSet_012 :
    IsPowerDominatingSet G24 (({0, 1, 2} : Finset (Fin 24)) : Set (Fin 24)) := by
  set S : Set (Fin 24) := (({0, 1, 2} : Finset (Fin 24)) : Set (Fin 24))
  set B := setClosedNeighborSet G24 S
  have hmemB : ∀ v : Fin 24, v ≠ 19 → v ≠ 20 → v ≠ 21 → v ∈ B := by
    intro v h19 h20 h21
    have hc : ∀ w : Fin 24, w ≠ 19 → w ≠ 20 → w ≠ 21 →
        w = 0 ∨ w = 1 ∨ w = 2 ∨ G24.Adj 0 w ∨ G24.Adj 1 w ∨ G24.Adj 2 w := by decide
    rcases hc v h19 h20 h21 with rfl | rfl | rfl | h0 | h1 | h2
    · exact Or.inr (by simp [S])
    · exact Or.inr (by simp [S])
    · exact Or.inr (by simp [S])
    · exact Or.inl ⟨0, by simp [S], h0⟩
    · exact Or.inl ⟨1, by simp [S], h1⟩
    · exact Or.inl ⟨2, by simp [S], h2⟩
  have hstep1 : Set.univ ⊆ powerDomStep G24 S 1 := by
    intro v _
    change v ∈ zeroForcingStep G24 B
    by_cases hv : v ∈ B
    · exact Or.inl hv
    · refine Or.inr ?_
      have hv_cases : v = 19 ∨ v = 20 ∨ v = 21 := by
        by_contra h
        exact hv (hmemB v (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr (Or.inl h2)))
          (fun h3 ↦ h (Or.inr (Or.inr h3))))
      rcases hv_cases with rfl | rfl | rfl
      · refine ⟨4, hmemB 4 (by decide) (by decide) (by decide), hv, by decide, fun w h4w hwB ↦ ?_⟩
        have hw : w = 19 ∨ w = 20 ∨ w = 21 := by
          by_contra h
          exact hwB (hmemB w (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr (Or.inl h2)))
            (fun h3 ↦ h (Or.inr (Or.inr h3))))
        have hcheck : ∀ x : Fin 24, G24.Adj 4 x → (x = 19 ∨ x = 20 ∨ x = 21) → x = 19 := by decide
        exact hcheck w h4w hw
      · refine ⟨5, hmemB 5 (by decide) (by decide) (by decide), hv, by decide, fun w h5w hwB ↦ ?_⟩
        have hw : w = 19 ∨ w = 20 ∨ w = 21 := by
          by_contra h
          exact hwB (hmemB w (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr (Or.inl h2)))
            (fun h3 ↦ h (Or.inr (Or.inr h3))))
        have hcheck : ∀ x : Fin 24, G24.Adj 5 x → (x = 19 ∨ x = 20 ∨ x = 21) → x = 20 := by decide
        exact hcheck w h5w hw
      · refine ⟨6, hmemB 6 (by decide) (by decide) (by decide), hv, by decide, fun w h6w hwB ↦ ?_⟩
        have hw : w = 19 ∨ w = 20 ∨ w = 21 := by
          by_contra h
          exact hwB (hmemB w (fun h1 ↦ h (Or.inl h1)) (fun h2 ↦ h (Or.inr (Or.inl h2)))
            (fun h3 ↦ h (Or.inr (Or.inr h3))))
        have hcheck : ∀ x : Fin 24, G24.Adj 6 x → (x = 19 ∨ x = 20 ∨ x = 21) → x = 21 := by decide
        exact hcheck w h6w hw
  rw [IsPowerDominatingSet]
  exact Set.eq_univ_of_univ_subset (hstep1.trans (powerDomStep_subset_powerDomClosure G24 S 1))

/-- The power domination number of `G24` is exactly `3`. -/
theorem G24_powerDomNumber_eq_three : powerDomNumber G24 = 3 := by
  apply le_antisymm
  · have hle := powerDomNumber_le_of_isPowerDominatingSet G24_isPowerDominatingSet_012
    have hcard : ((({0, 1, 2} : Finset (Fin 24)) : Set (Fin 24))).ncard = 3 := by
      rw [Set.ncard_coe_finset]
      decide
    rwa [hcard] at hle
  · refine le_powerDomNumber_of_forall fun S hS ↦ ?_
    set T := (Set.toFinite S).toFinset
    have hST : (T : Set (Fin 24)) = S := Set.Finite.coe_toFinset (Set.toFinite S)
    have hcard_eq : S.ncard = T.card := by
      rw [← hST, Set.ncard_coe_finset]
    rw [hcard_eq]
    by_contra hlt
    have hle2 : T.card ≤ 2 := by omega
    have hobs24 : (powerDomClosure G24 (T : Set (Fin 24))).ncard = 24 := by
      rw [hST, hS, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    interval_cases hk : T.card
    · have hT0 : T = ∅ := Finset.card_eq_zero.mp hk
      have hdisj : Disjoint (setClosedNeighborSet G24 (T : Set (Fin 24))) (maskToSet 4186112) := by
        simp [hT0, setClosedNeighborSet]
      have hfort : isFortMask 4186112 = true := by decide
      have hbd := ncard_powerDomClosure_add_le_of_isFort (isFort_maskToSet hfort) hdisj
      have hmc : maskCard 4186112 = 9 := by decide
      rw [hobs24, ncard_maskToSet, hmc, Fintype.card_fin] at hbd
      omega
    · have hle1 := le_powerDomMaxObs_of_card_eq (G := G24) hk
      rw [hobs24, G24_powerDomMaxObs_one_eq] at hle1
      omega
    · have hle2' := le_powerDomMaxObs_of_card_eq (G := G24) hk
      rw [hobs24, G24_powerDomMaxObs_two_eq] at hle2'
      omega

/-- Exact three-PMU maximum observance: `maxObs(G24; 3) = 24`. -/
theorem G24_powerDomMaxObs_three_eq : powerDomMaxObs G24 3 = 24 := by
  apply le_antisymm
  · refine powerDomMaxObs_le_of_forall fun S _ ↦ ?_
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ (powerDomClosure G24 (S : Set (Fin 24))))
        (Set.toFinite Set.univ)
  · have hle := le_powerDomMaxObs_of_card_eq (G := G24) (S := ({0, 1, 2} : Finset (Fin 24)))
      (k := 3) (by decide)
    rw [G24_isPowerDominatingSet_012, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at hle
    exact hle

/-- **Key Marginal Observance Drop**: `MObs(G24; 2) = maxObs(G24; 2) - maxObs(G24; 1) = 18 - 15 = 3 < 4`. -/
theorem G24_marginalObs_two_eq_three : marginalObs G24 2 = 3 := by
  simp [marginalObs, G24_powerDomMaxObs_two_eq, G24_powerDomMaxObs_one_eq]

/-! ### 4. Minimum Fort Number `minFortNumber G24 = 6` -/

/-- The 6-vertex fort `{0, 13, 14, 15, 22, 23}` of `G24`. -/
def F6Mask : ℕ := 12640257

/-- Upper bound `minFortNumber G24 ≤ 6`. -/
theorem G24_minFortNumber_le_six : minFortNumber G24 ≤ 6 := by
  have hfort : isFortMask F6Mask = true := by decide
  have hcard : maskCard F6Mask = 6 := by decide
  have hle := minFortNumber_le_of_isFort (isFort_maskToSet hfort)
  rwa [ncard_maskToSet, hcard] at hle

/-- Depth-`k` binary tree traversal over all `k`-bit masks with Hamming weight `≤ rem`. -/
def forAllSubsetsLe : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, acc, p => p acc
  | k + 1, rem, acc, p =>
      forAllSubsetsLe k rem acc p &&
        match rem with
        | 0 => true
        | r + 1 => forAllSubsetsLe k r (acc ||| (1 <<< k)) p

/-- Bitmask encoding `{i < k | f i = true}`. -/
def subMask (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if f k then subMask f k ||| (1 <<< k) else subMask f k

/-- Number of indices `i < k` with `f i = true`. -/
def subCount (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (if f k then 1 else 0) + subCount f k

private lemma forAllSubsetsLe_subMask (f : ℕ → Bool) :
    ∀ {k rem acc : ℕ} {p : ℕ → Bool},
      forAllSubsetsLe k rem acc p = true →
      subCount f k ≤ rem →
      p (acc ||| subMask f k) = true
  | 0, _, _, _, h, _ => by simpa [forAllSubsetsLe, subMask] using h
  | k + 1, rem, acc, p, h, hc => by
      simp only [forAllSubsetsLe, Bool.and_eq_true] at h
      by_cases hfk : f k = true
      · simp only [subMask, subCount, hfk, ↓reduceIte] at hc ⊢
        cases rem with
        | zero => omega
        | succ r =>
          have hrec := forAllSubsetsLe_subMask f h.2 (by omega)
          have heq : (acc ||| 1 <<< k) ||| subMask f k = acc ||| (subMask f k ||| 1 <<< k) := by
            rw [Nat.or_assoc, Nat.or_comm (1 <<< k) (subMask f k)]
          rwa [heq] at hrec
      · simp only [subMask, subCount, hfk, Bool.false_eq_true, ↓reduceIte, zero_add] at hc ⊢
        exact forAllSubsetsLe_subMask f h.1 hc

private lemma testBit_subMask (f : ℕ → Bool) :
    ∀ (k i : ℕ), (subMask f k).testBit i = (decide (i < k) && f i)
  | 0, i => by simp [subMask]
  | k + 1, i => by
      by_cases hfk : f k = true
      · simp only [subMask, hfk, ↓reduceIte, Nat.testBit_or, testBit_subMask f k i,
          Nat.testBit_shiftLeft]
        by_cases hik : i = k
        · subst hik
          simp [hfk]
        · by_cases hlt : i < k
          · have hlt' : i < k + 1 := by omega
            have hge : ¬ k ≤ i := by omega
            simp [hlt, hlt', hge]
          · have hlt' : ¬ i < k + 1 := by omega
            have hbit1 : (1 : ℕ).testBit (i - k) = false := by
              cases hm : i - k with
              | zero => omega
              | succ m => simp [Nat.testBit_succ]
            simp [hlt, hlt', hbit1]
      · have hfk' : f k = false := Bool.eq_false_iff.mpr hfk
        simp only [subMask, hfk', Bool.false_eq_true, ↓reduceIte, testBit_subMask f k i]
        by_cases hik : i = k
        · subst hik
          simp [hfk']
        · by_cases hlt : i < k
          · have hlt' : i < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ i < k + 1 := by omega
            simp [hlt, hlt']

private lemma not_isFort_of_unique_nbr {F : Finset (Fin 24)} {x y : Fin 24}
    (hx : x ∉ F) (hy : y ∈ F) (hxy : G24.Adj x y)
    (huniq : ∀ z ∈ F, G24.Adj x z → z = y) :
    ¬ IsFort G24 (F : Set (Fin 24)) := by
  intro hF
  obtain ⟨z, hzF, hzy, hxz⟩ := hF.2 x hx y hy hxy
  exact hzy (huniq z hzF hxz)

/-- Partition of `Fin 24 \ {0}` into lines `L = {1..12}`, points `P = {13..21}`, guards `T = {22, 23}`. -/
private def LSet : Finset (Fin 24) := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12}
private def PSet : Finset (Fin 24) := {13, 14, 15, 16, 17, 18, 19, 20, 21}
private def TSet : Finset (Fin 24) := {22, 23}

private lemma vertex_partition (v : Fin 24) :
    v = 0 ∨ v ∈ LSet ∨ v ∈ PSet ∨ v ∈ TSet := by
  decide +revert

private lemma card_partition_of_mem_zero {F : Finset (Fin 24)} (h0 : (0 : Fin 24) ∈ F) :
    (F ∩ LSet).card + (F ∩ PSet).card + (F ∩ TSet).card + 1 = F.card := by
  have hunion : F = (F ∩ LSet) ∪ (F ∩ PSet) ∪ (F ∩ TSet) ∪ {0} := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
    constructor
    · intro hv
      rcases vertex_partition v with rfl | hL | hP | hT
      · exact Or.inr rfl
      · exact Or.inl (Or.inl (Or.inl ⟨hv, hL⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hv, hP⟩))
      · exact Or.inl (Or.inr ⟨hv, hT⟩)
    · rintro (((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) | rfl)
      · exact hv
      · exact hv
      · exact hv
      · exact h0
  have hdLP : Disjoint (F ∩ LSet) (F ∩ PSet) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      (by decide : ∀ w : Fin 24, w ∈ LSet → w ∉ PSet) v (Finset.mem_inter.mp h1).2
        (Finset.mem_inter.mp h2).2
  have hdLPT : Disjoint ((F ∩ LSet) ∪ (F ∩ PSet)) (F ∩ TSet) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have hT := (Finset.mem_inter.mp h2).2
      rcases Finset.mem_union.mp h1 with hL | hP
      · exact (by decide : ∀ w : Fin 24, w ∈ LSet → w ∉ TSet) v (Finset.mem_inter.mp hL).2 hT
      · exact (by decide : ∀ w : Fin 24, w ∈ PSet → w ∉ TSet) v (Finset.mem_inter.mp hP).2 hT
  have hd0 : Disjoint ((F ∩ LSet) ∪ (F ∩ PSet) ∪ (F ∩ TSet)) ({0} : Finset (Fin 24)) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      rw [Finset.mem_singleton.mp h2] at h1
      rcases Finset.mem_union.mp h1 with hLP | hT
      · rcases Finset.mem_union.mp hLP with hL | hP
        · exact (by decide : (0 : Fin 24) ∉ LSet) (Finset.mem_inter.mp hL).2
        · exact (by decide : (0 : Fin 24) ∉ PSet) (Finset.mem_inter.mp hP).2
      · exact (by decide : (0 : Fin 24) ∉ TSet) (Finset.mem_inter.mp hT).2
  conv_rhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hdLPT,
    Finset.card_union_of_disjoint hdLP, Finset.card_singleton]

private lemma card_partition_of_not_mem_zero {F : Finset (Fin 24)} (h0 : (0 : Fin 24) ∉ F) :
    (F ∩ LSet).card + (F ∩ PSet).card + (F ∩ TSet).card = F.card := by
  have hunion : F = (F ∩ LSet) ∪ (F ∩ PSet) ∪ (F ∩ TSet) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv
      rcases vertex_partition v with rfl | hL | hP | hT
      · exact (h0 hv).elim
      · exact Or.inl (Or.inl ⟨hv, hL⟩)
      · exact Or.inl (Or.inr ⟨hv, hP⟩)
      · exact Or.inr ⟨hv, hT⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hdLP : Disjoint (F ∩ LSet) (F ∩ PSet) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦
      (by decide : ∀ w : Fin 24, w ∈ LSet → w ∉ PSet) v (Finset.mem_inter.mp h1).2
        (Finset.mem_inter.mp h2).2
  have hdLPT : Disjoint ((F ∩ LSet) ∪ (F ∩ PSet)) (F ∩ TSet) :=
    Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have hT := (Finset.mem_inter.mp h2).2
      rcases Finset.mem_union.mp h1 with hL | hP
      · exact (by decide : ∀ w : Fin 24, w ∈ LSet → w ∉ TSet) v (Finset.mem_inter.mp hL).2 hT
      · exact (by decide : ∀ w : Fin 24, w ∈ PSet → w ∉ TSet) v (Finset.mem_inter.mp hP).2 hT
  conv_rhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdLPT, Finset.card_union_of_disjoint hdLP]

/-- Lines in `LSet` equal to or adjacent to `v`. -/
private def coverL (v : Fin 24) : Finset (Fin 24) :=
  LSet.filter (fun a ↦ a = v ∨ G24.Adj a v)

/-- **Case 1 (`0 ∈ F`)**: no fort of `G24` containing the hub `0` has cardinality `≤ 5`. -/
private lemma no_small_fort_zero_mem {F : Finset (Fin 24)} (hcard : F.card ≤ 5)
    (h0 : (0 : Fin 24) ∈ F) : ¬ IsFort G24 (F : Set (Fin 24)) := by
  intro hF
  set FL := F ∩ LSet
  set FP := F ∩ PSet
  set FT := F ∩ TSet
  have hpart : FL.card + FP.card + FT.card + 1 = F.card := card_partition_of_mem_zero h0
  have hFT_le : FT.card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide : TSet.card ≤ 2)
  have hsum : FL.card + FP.card + FT.card ≤ 4 := by omega
  -- Every line `a ∈ LSet` is either in `FL` or adjacent to some vertex in `FP ∪ FT`.
  have hLcov : LSet ⊆ FL ∪ FP.biUnion coverL ∪ FT.biUnion coverL := by
    intro a haL
    by_cases haF : a ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨haF, haL⟩))
    · have ha0 : G24.Adj a 0 := (by decide : ∀ w ∈ LSet, G24.Adj w 0) a haL
      obtain ⟨z, hzF, hz0, haz⟩ := hF.2 a haF 0 h0 ha0
      rcases vertex_partition z with rfl | hzL | hzP | hzT
      · exact (hz0 rfl).elim
      · exact ((by decide : ∀ w ∈ LSet, ∀ u ∈ LSet, ¬ G24.Adj w u) a haL z hzL haz).elim
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_inter.mpr ⟨hzF, hzP⟩,
          Finset.mem_filter.mpr ⟨haL, Or.inr haz⟩⟩
      · refine Finset.mem_union_right _ ?_
        exact Finset.mem_biUnion.mpr ⟨z, Finset.mem_inter.mpr ⟨hzF, hzT⟩,
          Finset.mem_filter.mpr ⟨haL, Or.inr haz⟩⟩
  have hLcard : 12 ≤ FL.card + (FP.biUnion coverL).card + (FT.biUnion coverL).card := by
    have h1 : (12 : ℕ) = LSet.card := by decide
    rw [h1]
    exact (Finset.card_le_card hLcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hFT_cov : (FT.biUnion coverL).card ≤ 3 * FT.card := by
    have h1 := Finset.card_biUnion_le (s := FT) (t := coverL)
    have h2 : ∑ t ∈ FT, (coverL t).card ≤ ∑ _t ∈ FT, 3 :=
      Finset.sum_le_sum fun t ht ↦
        (by decide : ∀ w ∈ TSet, (coverL w).card ≤ 3) t (Finset.mem_inter.mp ht).2
    simpa [Finset.sum_const, mul_comm] using h1.trans h2
  have hFP_cov : (FP.biUnion coverL).card ≤ 4 * FP.card := by
    have h1 := Finset.card_biUnion_le (s := FP) (t := coverL)
    have h2 : ∑ p ∈ FP, (coverL p).card ≤ ∑ _p ∈ FP, 4 :=
      Finset.sum_le_sum fun p hp ↦
        (by decide : ∀ w ∈ PSet, (coverL w).card ≤ 4) p (Finset.mem_inter.mp hp).2
    simpa [Finset.sum_const, mul_comm] using h1.trans h2
  by_cases hp1 : FP.card ≤ 1
  · omega
  · have hp_cases : FP.card = 2 ∨ FP.card = 3 ∨ FP.card = 4 := by omega
    rcases hp_cases with hp2 | hp3 | hp4
    · obtain ⟨p1, p2, hp12, hFPeq⟩ := Finset.card_eq_two.mp hp2
      have hp1P : p1 ∈ PSet := (Finset.mem_inter.mp (hFPeq ▸ Finset.mem_insert_self p1 {p2})).2
      have hp2P : p2 ∈ PSet :=
        (Finset.mem_inter.mp (hFPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p2))).2
      have hcov7 : (FP.biUnion coverL).card ≤ 7 := by
        rw [hFPeq, Finset.biUnion_insert, Finset.singleton_biUnion]
        exact (by decide : ∀ a ∈ PSet, ∀ b ∈ PSet, (coverL a ∪ coverL b).card ≤ 7) p1 hp1P p2 hp2P
      by_cases ht1 : FT.card ≤ 1
      · omega
      · have ht2 : FT.card = 2 := by omega
        have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (by omega)
        have hFTeq : FT = TSet := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [ht2]; decide)
        have hsub' : LSet ⊆ coverL p1 ∪ coverL p2 ∪ coverL 22 ∪ coverL 23 := by
          intro a ha
          have ha' := hLcov ha
          rw [hFL0, hFPeq, hFTeq] at ha'
          simp only [Finset.empty_union, TSet, Finset.biUnion_insert, Finset.singleton_biUnion,
            Finset.union_assoc] at ha' ⊢
          exact ha'
        have hlt12 : (coverL p1 ∪ coverL p2 ∪ coverL 22 ∪ coverL 23).card < 12 :=
          (by decide : ∀ a ∈ PSet, ∀ b ∈ PSet,
            (coverL a ∪ coverL b ∪ coverL 22 ∪ coverL 23).card < 12) p1 hp1P p2 hp2P
        have hL12 : (12 : ℕ) = LSet.card := by decide
        have := Finset.card_le_card hsub'
        omega
    · by_cases ht0 : FT.card = 0
      · obtain ⟨p1, p2, p3, _, _, _, hFPeq⟩ := Finset.card_eq_three.mp hp3
        have hp1m : p1 ∈ FP := by rw [hFPeq]; simp
        have hp2m : p2 ∈ FP := by rw [hFPeq]; simp
        have hp3m : p3 ∈ FP := by rw [hFPeq]; simp
        have hp1P : p1 ∈ PSet := (Finset.mem_inter.mp hp1m).2
        have hp2P : p2 ∈ PSet := (Finset.mem_inter.mp hp2m).2
        have hp3P : p3 ∈ PSet := (Finset.mem_inter.mp hp3m).2
        have hcov10 : (FP.biUnion coverL).card ≤ 10 := by
          rw [hFPeq, Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion]
          exact (by decide : ∀ a ∈ PSet, ∀ b ∈ PSet, ∀ c ∈ PSet,
            (coverL a ∪ (coverL b ∪ coverL c)).card ≤ 10) p1 hp1P p2 hp2P p3 hp3P
        omega
      · -- `FP.card = 3`, `FT.card = 1`, `FL = ∅`, so the other guard in `TSet \ FT` has unique neighbor `0`!
        have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (by omega)
        have hlt : FT.card < TSet.card := by
          have : TSet.card = 2 := by decide
          omega
        obtain ⟨t', ht'T, ht'FT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have ht'F : t' ∉ F := fun h ↦ ht'FT (Finset.mem_inter.mpr ⟨h, ht'T⟩)
        refine not_isFort_of_unique_nbr ht'F h0
          ((by decide : ∀ w ∈ TSet, G24.Adj w 0) t' ht'T) ?_ hF
        intro z hzF ht'z
        rcases vertex_partition z with rfl | hzL | hzP | hzT
        · rfl
        · have : z ∈ FL := Finset.mem_inter.mpr ⟨hzF, hzL⟩
          rw [hFL0] at this
          exact (Finset.notMem_empty z this).elim
        · exact ((by decide : ∀ w ∈ TSet, ∀ u ∈ PSet, ¬ G24.Adj w u) t' ht'T z hzP ht'z).elim
        · exact ((by decide : ∀ w ∈ TSet, ∀ u ∈ TSet, ¬ G24.Adj w u) t' ht'T z hzT ht'z).elim
    · -- `FP.card = 4`, so `FL = ∅` and `FT = ∅`, hence `22 ∉ F` has unique neighbor `0`!
      have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (by omega)
      have hFT0 : FT = ∅ := Finset.card_eq_zero.mp (by omega)
      have h22F : (22 : Fin 24) ∉ F := fun h ↦ by
        have : (22 : Fin 24) ∈ FT := Finset.mem_inter.mpr ⟨h, by decide⟩
        rw [hFT0] at this
        exact Finset.notMem_empty 22 this
      refine not_isFort_of_unique_nbr h22F h0 (by decide) ?_ hF
      intro z hzF h22z
      rcases vertex_partition z with rfl | hzL | hzP | hzT
      · rfl
      · have : z ∈ FL := Finset.mem_inter.mpr ⟨hzF, hzL⟩
        rw [hFL0] at this
        exact (Finset.notMem_empty z this).elim
      · exact ((by decide : ∀ u ∈ PSet, ¬ G24.Adj 22 u) z hzP h22z).elim
      · exact ((by decide : ∀ u ∈ TSet, ¬ G24.Adj 22 u) z hzT h22z).elim

/-- Depth-9 check: no nonempty subset `F ⊆ PSet` of size `≤ 5` is a fort of `G24`. -/
private def checkNoFortInP : Bool :=
  forAllSubsetsLe 9 5 0 (fun m ↦ m == 0 || !isFortMask (m <<< 13))

private lemma checkNoFortInP_true : checkNoFortInP = true := by
  decide

/-- Depth-12 check: no nonempty subset `F ⊆ LSet` of size `≤ 5` is a fort of `G24`. -/
private def checkNoFortInL : Bool :=
  forAllSubsetsLe 12 5 0 (fun m ↦ m == 0 || !isFortMask (m <<< 1))

private lemma checkNoFortInL_true : checkNoFortInL = true := by
  decide

private lemma isFortMask_eq_true_of_isFort {F : Finset (Fin 24)} {M : ℕ}
    (hF : IsFort G24 (F : Set (Fin 24)))
    (hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F)) :
    isFortMask M = true := by
  simp only [isFortMask, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · obtain ⟨v, hv⟩ := hF.1
    exact ⟨v, List.mem_finRange v, by rw [hbit v]; exact decide_eq_true hv⟩
  · intro x _
    by_cases hxF : x ∈ F
    · exact Or.inl (by rw [hbit x]; exact decide_eq_true hxF)
    · right
      intro h1
      set l := (adjList x).filter (fun y ↦ M.testBit y.val)
      have hlen1 : l.length = 1 := by
        simpa [l, nbrCount, List.countP_eq_length_filter] using h1
      obtain ⟨y, hl_eq⟩ := List.length_eq_one_iff.mp hlen1
      have hyl : y ∈ l := by rw [hl_eq]; exact List.mem_cons_self
      have hy_filt := List.mem_filter.mp hyl
      have hyF : y ∈ F := of_decide_eq_true (hbit y ▸ hy_filt.2)
      have hxy : G24.Adj x y := (G24_adj_iff_mem_adjList x y).mpr hy_filt.1
      obtain ⟨z, hzF, hzy, hxz⟩ := hF.2 x hxF y hyF hxy
      have hzl : z ∈ l := List.mem_filter.mpr
        ⟨(G24_adj_iff_mem_adjList x z).mp hxz, by rw [hbit z]; exact decide_eq_true hzF⟩
      rw [hl_eq, List.mem_singleton] at hzl
      exact hzy hzl

private lemma subCount_le_card_of_offset (F : Finset (Fin 24)) (off k : ℕ)
    (hoff : off + k ≤ 24) :
    subCount (fun i ↦ if h : off + i < 24 then decide ((⟨off + i, h⟩ : Fin 24) ∈ F) else false) k ≤
      F.card := by
  have hsub : ∀ m, m ≤ k →
      subCount (fun i ↦ if h : off + i < 24 then decide ((⟨off + i, h⟩ : Fin 24) ∈ F) else false) m =
        (F.filter (fun v : Fin 24 ↦ off ≤ v.val ∧ v.val < off + m)).card := by
    intro m hm
    induction m with
    | zero =>
      simp only [subCount, Nat.add_zero]
      exact (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ ↦ by omega)).symm
    | succ r ih =>
      have hr : r ≤ k := by omega
      have hlt24 : off + r < 24 := by omega
      let vr : Fin 24 := ⟨off + r, hlt24⟩
      have hsplit : F.filter (fun v : Fin 24 ↦ off ≤ v.val ∧ v.val < off + (r + 1)) =
          (if vr ∈ F then {vr} else ∅) ∪
            F.filter (fun v : Fin 24 ↦ off ≤ v.val ∧ v.val < off + r) := by
        ext v
        by_cases hvr : vr ∈ F
        · simp only [hvr, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
          constructor
          · rintro ⟨hvF, h1, h2⟩
            by_cases heq : v.val = off + r
            · left; exact Fin.ext heq
            · right; exact ⟨hvF, h1, by omega⟩
          · rintro (rfl | ⟨hvF, h1, h2⟩)
            · exact ⟨hvr, by dsimp [vr]; omega, by dsimp [vr]; omega⟩
            · exact ⟨hvF, h1, by omega⟩
        · simp only [hvr, ↓reduceIte, Finset.empty_union, Finset.mem_filter]
          constructor
          · rintro ⟨hvF, h1, h2⟩
            refine ⟨hvF, h1, ?_⟩
            by_contra hge
            have : v = vr := Fin.ext (by dsimp [vr]; omega)
            exact hvr (this ▸ hvF)
          · rintro ⟨hvF, h1, h2⟩
            exact ⟨hvF, h1, by omega⟩
      have hdisj : Disjoint (if vr ∈ F then ({vr} : Finset (Fin 24)) else ∅)
          (F.filter (fun v : Fin 24 ↦ off ≤ v.val ∧ v.val < off + r)) := by
        split_ifs
        · exact Finset.disjoint_singleton_left.mpr fun h ↦ by
            have := (Finset.mem_filter.mp h).2.2
            dsimp [vr] at this
            omega
        · exact Finset.disjoint_empty_left _
      rw [hsplit, Finset.card_union_of_disjoint hdisj, ← ih hr]
      simp only [subCount, hlt24, ↓reduceDIte]
      by_cases hvr : vr ∈ F <;> simp [hvr, vr]
  rw [hsub k le_rfl]
  exact Finset.card_le_card (Finset.filter_subset _ F)

/-- No nonempty subset of `PSet` of size `≤ 5` is a fort of `G24`. -/
private lemma no_small_fort_subset_P {F : Finset (Fin 24)} (hne : F.Nonempty) (hcard : F.card ≤ 5)
    (hsub : F ⊆ PSet) : ¬ IsFort G24 (F : Set (Fin 24)) := by
  intro hF
  let f : ℕ → Bool := fun i ↦ if h : 13 + i < 24 then decide ((⟨13 + i, h⟩ : Fin 24) ∈ F) else false
  have hc : subCount f 9 ≤ 5 := (subCount_le_card_of_offset F 13 9 (by omega)).trans hcard
  have hcheck := forAllSubsetsLe_subMask f checkNoFortInP_true hc
  simp only [Nat.zero_or, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcheck
  have hbit : ∀ v : Fin 24, (subMask f 9 <<< 13).testBit v.val = decide (v ∈ F) := by
    intro v
    rw [Nat.testBit_shiftLeft]
    by_cases hge : 13 ≤ v.val
    · rw [decide_eq_true hge, Bool.true_and, testBit_subMask]
      by_cases hlt : v.val - 13 < 9
      · have hlt24 : 13 + (v.val - 13) < 24 := by omega
        have heq : (⟨13 + (v.val - 13), hlt24⟩ : Fin 24) = v := Fin.ext (by dsimp; omega)
        simp [f, hlt, hlt24, heq]
      · have hvP : v ∉ PSet := by
          have : ∀ w : Fin 24, 13 ≤ w.val → ¬ w.val - 13 < 9 → w ∉ PSet := by decide
          exact this v hge hlt
        have hvF : v ∉ F := fun h ↦ hvP (hsub h)
        simp [hlt, hvF]
    · have hvP : v ∉ PSet := by
        have : ∀ w : Fin 24, ¬ 13 ≤ w.val → w ∉ PSet := by decide
        exact this v hge
      have hvF : v ∉ F := fun h ↦ hvP (hsub h)
      simp [hge, hvF]
  rcases hcheck with hzero | hnotfort
  · obtain ⟨v, hvF⟩ := hne
    have hvbit := hbit v
    rw [hzero, Nat.zero_shiftLeft, Nat.zero_testBit, decide_eq_true hvF] at hvbit
    exact Bool.false_ne_true hvbit
  · have := isFortMask_eq_true_of_isFort hF hbit
    rw [hnotfort] at this
    exact Bool.false_ne_true this

/-- No nonempty subset of `LSet` of size `≤ 5` is a fort of `G24`. -/
private lemma no_small_fort_subset_L {F : Finset (Fin 24)} (hne : F.Nonempty) (hcard : F.card ≤ 5)
    (hsub : F ⊆ LSet) : ¬ IsFort G24 (F : Set (Fin 24)) := by
  intro hF
  let f : ℕ → Bool := fun i ↦ if h : 1 + i < 24 then decide ((⟨1 + i, h⟩ : Fin 24) ∈ F) else false
  have hc : subCount f 12 ≤ 5 := (subCount_le_card_of_offset F 1 12 (by omega)).trans hcard
  have hcheck := forAllSubsetsLe_subMask f checkNoFortInL_true hc
  simp only [Nat.zero_or, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcheck
  have hbit : ∀ v : Fin 24, (subMask f 12 <<< 1).testBit v.val = decide (v ∈ F) := by
    intro v
    rw [Nat.testBit_shiftLeft]
    by_cases hge : 1 ≤ v.val
    · rw [decide_eq_true hge, Bool.true_and, testBit_subMask]
      by_cases hlt : v.val - 1 < 12
      · have hlt24 : 1 + (v.val - 1) < 24 := by omega
        have heq : (⟨1 + (v.val - 1), hlt24⟩ : Fin 24) = v := Fin.ext (by dsimp; omega)
        simp [f, hlt, hlt24, heq]
      · have hvL : v ∉ LSet := by
          have : ∀ w : Fin 24, 1 ≤ w.val → ¬ w.val - 1 < 12 → w ∉ LSet := by decide
          exact this v hge hlt
        have hvF : v ∉ F := fun h ↦ hvL (hsub h)
        simp [hlt, hvF]
    · have hvL : v ∉ LSet := by
        have : ∀ w : Fin 24, ¬ 1 ≤ w.val → w ∉ LSet := by decide
        exact this v hge
      have hvF : v ∉ F := fun h ↦ hvL (hsub h)
      simp [hge, hvF]
  rcases hcheck with hzero | hnotfort
  · obtain ⟨v, hvF⟩ := hne
    have hvbit := hbit v
    rw [hzero, Nat.zero_shiftLeft, Nat.zero_testBit, decide_eq_true hvF] at hvbit
    exact Bool.false_ne_true hvbit
  · have := isFortMask_eq_true_of_isFort hF hbit
    rw [hnotfort] at this
    exact Bool.false_ne_true this

/-- Helper for symmetric-difference elimination when `FL = {a₁, a₂}` (`a₁ ≠ a₂`) and `FP.card ≤ 3`. -/
private lemma no_fort_of_two_lines {F : Finset (Fin 24)} {a1 a2 : Fin 24}
    (ha1L : a1 ∈ LSet) (ha2L : a2 ∈ LSet) (hneq : a1 ≠ a2)
    (hFL : F ∩ LSet = {a1, a2}) (hFP : (F ∩ PSet).card ≤ 3) :
    ¬ IsFort G24 (F : Set (Fin 24)) := by
  intro hF
  set S := PSet.filter (fun r ↦ decide (G24.Adj a1 r) ≠ decide (G24.Adj a2 r))
  have hS4 : 4 ≤ S.card :=
    (by decide : ∀ x ∈ LSet, ∀ y ∈ LSet, x ≠ y →
      4 ≤ (PSet.filter (fun r ↦ decide (G24.Adj x r) ≠ decide (G24.Adj y r))).card)
      a1 ha1L a2 ha2L hneq
  have hlt : (F ∩ PSet).card < S.card := by omega
  obtain ⟨r, hrS, hrFP⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hrP : r ∈ PSet := (Finset.mem_filter.mp hrS).1
  have hrDiff : decide (G24.Adj a1 r) ≠ decide (G24.Adj a2 r) := (Finset.mem_filter.mp hrS).2
  have hrF : r ∉ F := fun h ↦ hrFP (Finset.mem_inter.mpr ⟨h, hrP⟩)
  have hP_nbr_L : ∀ z : Fin 24, G24.Adj r z → z ∈ LSet :=
    (by decide : ∀ u ∈ PSet, ∀ z : Fin 24, G24.Adj u z → z ∈ LSet) r hrP
  by_cases h1 : G24.Adj a1 r
  · have h2 : ¬ G24.Adj a2 r := by
      intro h2
      exact hrDiff (by simp [h1, h2])
    have ha1F : a1 ∈ F := (Finset.mem_inter.mp (hFL ▸ Finset.mem_insert_self a1 {a2})).1
    refine not_isFort_of_unique_nbr hrF ha1F h1.symm ?_ hF
    intro z hzF hrz
    have hzFL : z ∈ F ∩ LSet := Finset.mem_inter.mpr ⟨hzF, hP_nbr_L z hrz⟩
    rw [hFL, Finset.mem_insert, Finset.mem_singleton] at hzFL
    rcases hzFL with rfl | rfl
    · rfl
    · exact (h2 hrz.symm).elim
  · have h2 : G24.Adj a2 r := by
      by_contra h2
      exact hrDiff (by simp [h1, h2])
    have ha2F : a2 ∈ F :=
      (Finset.mem_inter.mp (hFL ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2))).1
    refine not_isFort_of_unique_nbr hrF ha2F h2.symm ?_ hF
    intro z hzF hrz
    have hzFL : z ∈ F ∩ LSet := Finset.mem_inter.mpr ⟨hzF, hP_nbr_L z hrz⟩
    rw [hFL, Finset.mem_insert, Finset.mem_singleton] at hzFL
    rcases hzFL with rfl | rfl
    · exact (h1 hrz.symm).elim
    · rfl

/-- Helper: when `0 ∉ F`, `F ∩ PSet = ∅`, `F.card ≤ 5`, neither guard `22` nor `23` can lie in `F`. -/
private lemma guard_not_mem_of_FP_empty {F : Finset (Fin 24)} (hcard : F.card ≤ 5)
    (h0 : (0 : Fin 24) ∉ F) (hFP0 : F ∩ PSet = ∅) (hF : IsFort G24 (F : Set (Fin 24))) :
    (22 : Fin 24) ∉ F ∧ (23 : Fin 24) ∉ F := by
  have hguard : ∀ (t : Fin 24) (C : Finset (Fin 24)),
      t ∈ TSet → C ⊆ LSet → C.card = 3 →
      (∀ a ∈ C, G24.Adj a t ∧ ∀ z : Fin 24, G24.Adj a z → z = 0 ∨ z ∈ PSet ∨ z = t) →
      (∀ p ∈ PSet, (C.filter (G24.Adj p)).card = 1) →
      t ∉ F := by
    intro t C _ hCL hC3 hCnbr hCpart htF
    -- Every `a ∈ C` must lie in `F` (otherwise its unique neighbor in `F` is `t`).
    have hCF : C ⊆ F := by
      intro a haC
      by_contra haF
      refine not_isFort_of_unique_nbr haF htF (hCnbr a haC).1 ?_ hF
      intro z hzF haz
      rcases (hCnbr a haC).2 z haz with rfl | hzP | rfl
      · exact (h0 hzF).elim
      · have : z ∈ F ∩ PSet := Finset.mem_inter.mpr ⟨hzF, hzP⟩
        rw [hFP0] at this
        exact (Finset.notMem_empty z this).elim
      · rfl
    -- `insert t C ⊆ F` has size `4`, so `((F ∩ LSet) \ C).card ≤ 1`.
    have htnotC : t ∉ C := fun h ↦
      (by decide : ∀ w ∈ TSet, w ∉ LSet) t (‹t ∈ TSet›) (hCL h)
    have h4 : (insert t C).card = 4 := by rw [Finset.card_insert_of_notMem htnotC, hC3]
    have hsub4 : insert t C ⊆ F := Finset.insert_subset htF hCF
    have hFL_diff : ((F ∩ LSet) \ C).card ≤ 1 := by
      have hsubD : (F ∩ LSet) \ C ⊆ F \ insert t C := by
        intro v hv
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨(Finset.mem_inter.mp hv.1).1, fun hv' ↦ ?_⟩
        rcases Finset.mem_insert.mp hv' with rfl | hvC
        · exact (by decide : ∀ w ∈ TSet, w ∉ LSet) v ‹v ∈ TSet› (Finset.mem_inter.mp hv.1).2
        · exact hv.2 hvC
      have hcd := Finset.card_le_card hsubD
      rw [Finset.card_sdiff_of_subset hsub4, h4] at hcd
      omega
    -- Any single extra line in `(F ∩ LSet) \ C` hits at most 3 points of `PSet`; 3 < 9 = PSet.card!
    set hitP := ((F ∩ LSet) \ C).biUnion (fun a ↦ PSet.filter (G24.Adj a))
    have hhit_le : hitP.card ≤ 3 := by
      have h1 := Finset.card_biUnion_le (s := (F ∩ LSet) \ C) (t := fun a ↦ PSet.filter (G24.Adj a))
      have h2 : ∑ a ∈ (F ∩ LSet) \ C, (PSet.filter (G24.Adj a)).card ≤
          ∑ _a ∈ (F ∩ LSet) \ C, 3 :=
        Finset.sum_le_sum fun a ha ↦
          (by decide : ∀ w ∈ LSet, (PSet.filter (G24.Adj w)).card ≤ 3) a
            (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
      have h3 : hitP.card ≤ ((F ∩ LSet) \ C).card * 3 := by
        simpa [Finset.sum_const] using h1.trans h2
      omega
    have hlt9 : hitP.card < PSet.card := by
      have : PSet.card = 9 := by decide
      omega
    obtain ⟨p, hpP, hphit⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt9
    have hpF : p ∉ F := fun h ↦ by
      have : p ∈ F ∩ PSet := Finset.mem_inter.mpr ⟨h, hpP⟩
      rw [hFP0] at this
      exact Finset.notMem_empty p this
    obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp (hCpart p hpP)
    have haMem : a ∈ C.filter (G24.Adj p) := haEq ▸ Finset.mem_singleton_self a
    have haC : a ∈ C := (Finset.mem_filter.mp haMem).1
    have hpa : G24.Adj p a := (Finset.mem_filter.mp haMem).2
    refine not_isFort_of_unique_nbr hpF (hCF haC) hpa ?_ hF
    intro z hzF hpz
    have hzL : z ∈ LSet := (by decide : ∀ u ∈ PSet, ∀ w : Fin 24, G24.Adj u w → w ∈ LSet) p hpP z hpz
    by_cases hzC : z ∈ C
    · have hzMem : z ∈ C.filter (G24.Adj p) := Finset.mem_filter.mpr ⟨hzC, hpz⟩
      rw [haEq, Finset.mem_singleton] at hzMem
      exact hzMem
    · exfalso
      exact hphit (Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hzF, hzL⟩, hzC⟩,
        Finset.mem_filter.mpr ⟨hpP, hpz.symm⟩⟩)
  constructor
  · exact hguard 22 {1, 2, 3} (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hguard 23 {4, 5, 6} (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Helper: lines in `{7..12}` adjacent to a point `q ∈ PSet` (always exactly 2 lines). -/
private def unguardedLines (q : Fin 24) : Finset (Fin 24) :=
  ({7, 8, 9, 10, 11, 12} : Finset (Fin 24)).filter (G24.Adj q)

private def unguardedMask (q : Fin 24) : ℕ :=
  adjMask q &&& 8064

private lemma testBit_one_shiftLeft_fin (a u : Fin 24) :
    (1 <<< a.val).testBit u.val = decide (u = a) := by
  decide +revert

private lemma testBit_unguardedMask (q : Fin 24) (hq : q ∈ PSet) (u : Fin 24) :
    (unguardedMask q).testBit u.val = decide (u ∈ unguardedLines q) := by
  exact (by decide : ∀ w ∈ PSet, ∀ x : Fin 24,
    (unguardedMask w).testBit x.val = decide (x ∈ unguardedLines w)) q hq u

private lemma testBit_linePtsMask (a : Fin 24) (ha : a ∈ LSet) (u : Fin 24) :
    (adjMask a &&& 4186112).testBit u.val = decide (u ∈ PSet.filter (G24.Adj a)) := by
  exact (by decide : ∀ w ∈ LSet, ∀ x : Fin 24,
    (adjMask w &&& 4186112).testBit x.val = decide (x ∈ PSet.filter (G24.Adj w))) a ha u

/-- **Case 2 (`0 ∉ F`)**: no nonempty fort of `G24` avoiding `0` has cardinality `≤ 5`. -/
private lemma no_small_fort_zero_notMem {F : Finset (Fin 24)} (hne : F.Nonempty)
    (hcard : F.card ≤ 5) (h0 : (0 : Fin 24) ∉ F) : ¬ IsFort G24 (F : Set (Fin 24)) := by
  intro hF
  set FL := F ∩ LSet
  set FP := F ∩ PSet
  set FT := F ∩ TSet
  have hpart : FL.card + FP.card + FT.card = F.card := card_partition_of_not_mem_zero h0
  have hFT_le : FT.card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide : TSet.card ≤ 2)
  -- Since `0 ∉ F` and `N(0) = LSet ∪ TSet`, `FL.card + FT.card ≠ 1`.
  have hLT_ne1 : FL.card + FT.card ≠ 1 := by
    intro h1
    have hdisj : Disjoint FL FT :=
      Finset.disjoint_left.mpr fun v hL hT ↦
        (by decide : ∀ w : Fin 24, w ∈ LSet → w ∉ TSet) v (Finset.mem_inter.mp hL).2
          (Finset.mem_inter.mp hT).2
    have hcardU : (FL ∪ FT).card = 1 := by
      rw [Finset.card_union_of_disjoint hdisj, h1]
    obtain ⟨y, hyEq⟩ := Finset.card_eq_one.mp hcardU
    have hyMem : y ∈ FL ∪ FT := hyEq ▸ Finset.mem_singleton_self y
    have hyF : y ∈ F := by
      rcases Finset.mem_union.mp hyMem with h | h <;> exact (Finset.mem_inter.mp h).1
    have h0y : G24.Adj 0 y := by
      rcases Finset.mem_union.mp hyMem with h | h
      · exact (by decide : ∀ w ∈ LSet, G24.Adj 0 w) y (Finset.mem_inter.mp h).2
      · exact (by decide : ∀ w ∈ TSet, G24.Adj 0 w) y (Finset.mem_inter.mp h).2
    refine not_isFort_of_unique_nbr h0 hyF h0y ?_ hF
    intro z hzF h0z
    have hzU : z ∈ FL ∪ FT := by
      rcases vertex_partition z with rfl | hzL | hzP | hzT
      · exact (G24.loopless.irrefl 0 h0z).elim
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzF, hzL⟩)
      · exact ((by decide : ∀ w ∈ PSet, ¬ G24.Adj 0 w) z hzP h0z).elim
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzF, hzT⟩)
    rw [hyEq, Finset.mem_singleton] at hzU
    exact hzU
  -- Split on `FL.card + FT.card = 0` (`F ⊆ PSet`) vs `2 ≤ FL.card + FT.card`.
  by_cases hLT0 : FL.card + FT.card = 0
  · have hFL0 : FL = ∅ := Finset.card_eq_zero.mp (by omega)
    have hFT0 : FT = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsubP : F ⊆ PSet := by
      intro v hv
      rcases vertex_partition v with rfl | hvL | hvP | hvT
      · exact (h0 hv).elim
      · have : v ∈ FL := Finset.mem_inter.mpr ⟨hv, hvL⟩
        rw [hFL0] at this; exact (Finset.notMem_empty v this).elim
      · exact hvP
      · have : v ∈ FT := Finset.mem_inter.mpr ⟨hv, hvT⟩
        rw [hFT0] at this; exact (Finset.notMem_empty v this).elim
    exact no_small_fort_subset_P hne hcard hsubP hF
  · have hLT2 : 2 ≤ FL.card + FT.card := by omega
    have hFP_le3 : FP.card ≤ 3 := by omega
    interval_cases hp : FP.card
    · -- Subcase `p = 0`: `FP = ∅`, so guards `22, 23 ∉ F`, hence `F ⊆ LSet`.
      have hFP0 : FP = ∅ := Finset.card_eq_zero.mp hp
      have ⟨h22, h23⟩ := guard_not_mem_of_FP_empty hcard h0 hFP0 hF
      have hsubL : F ⊆ LSet := by
        intro v hv
        rcases vertex_partition v with rfl | hvL | hvP | hvT
        · exact (h0 hv).elim
        · exact hvL
        · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
          rw [hFP0] at this; exact (Finset.notMem_empty v this).elim
        · have : v = 22 ∨ v = 23 := by simpa [TSet] using hvT
          rcases this with rfl | rfl
          · exact (h22 hv).elim
          · exact (h23 hv).elim
      exact no_small_fort_subset_L hne hcard hsubL hF
    · -- Subcase `p = 1`: `FP = {q}`. Both unguarded lines `a₁, a₂ ∈ {7..12}` through `q` lie in `F`,
      -- forcing 2 more lines `b₁, b₂ ∈ FL` and `FT = ∅`, checked on `9 × 12 × 12` triples.
      obtain ⟨q, hFPq⟩ := Finset.card_eq_one.mp hp
      have hqMem : q ∈ FP := hFPq ▸ Finset.mem_singleton_self q
      have hqF : q ∈ F := (Finset.mem_inter.mp hqMem).1
      have hqP : q ∈ PSet := (Finset.mem_inter.mp hqMem).2
      have hUsubF : unguardedLines q ⊆ FL := by
        intro a haU
        have ha712 : a ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 24)) := (Finset.mem_filter.mp haU).1
        have hqa : G24.Adj q a := (Finset.mem_filter.mp haU).2
        have haL : a ∈ LSet := (by decide : ({7, 8, 9, 10, 11, 12} : Finset (Fin 24)) ⊆ LSet) ha712
        refine Finset.mem_inter.mpr ⟨?_, haL⟩
        by_contra haF
        refine not_isFort_of_unique_nbr haF hqF hqa.symm ?_ hF
        intro z hzF haz
        rcases vertex_partition z with rfl | hzL | hzP | hzT
        · exact (h0 hzF).elim
        · exact ((by decide : ∀ w ∈ LSet, ∀ u ∈ LSet, ¬ G24.Adj w u) a haL z hzL haz).elim
        · have hzFP : z ∈ FP := Finset.mem_inter.mpr ⟨hzF, hzP⟩
          rw [hFPq, Finset.mem_singleton] at hzFP
          exact hzFP
        · exact ((by decide : ∀ w ∈ ({7, 8, 9, 10, 11, 12} : Finset (Fin 24)),
            ∀ u ∈ TSet, ¬ G24.Adj w u) a ha712 z hzT haz).elim
      have hUcard : (unguardedLines q).card = 2 :=
        (by decide : ∀ w ∈ PSet, (unguardedLines w).card = 2) q hqP
      -- Every point `r ∈ PSet \ {q}` adjacent to `unguardedLines q` (4 points!) needs a neighbor in `FL \ unguardedLines q`.
      set Q := ((unguardedLines q).biUnion (fun a ↦ PSet.filter (G24.Adj a))).erase q
      have hQ4 : Q.card = 4 :=
        (by decide : ∀ w ∈ PSet,
          (((unguardedLines w).biUnion (fun a ↦ PSet.filter (G24.Adj a))).erase w).card = 4) q hqP
      have hQcov : Q ⊆ (FL \ unguardedLines q).biUnion (fun b ↦ PSet.filter (G24.Adj b)) := by
        intro r hrQ
        have hrne : r ≠ q := (Finset.mem_erase.mp hrQ).1
        have hrU := Finset.mem_biUnion.mp (Finset.mem_erase.mp hrQ).2
        rcases hrU with ⟨a, haU, hra⟩
        have hrP : r ∈ PSet := (Finset.mem_filter.mp hra).1
        have har : G24.Adj a r := (Finset.mem_filter.mp hra).2
        have hrF : r ∉ F := fun h ↦ by
          have : r ∈ FP := Finset.mem_inter.mpr ⟨h, hrP⟩
          rw [hFPq, Finset.mem_singleton] at this
          exact hrne this
        have haF : a ∈ F := (Finset.mem_inter.mp (hUsubF haU)).1
        obtain ⟨b, hbF, hba, hrb⟩ := hF.2 r hrF a haF har.symm
        have hbL : b ∈ LSet := (by decide : ∀ u ∈ PSet, ∀ w : Fin 24, G24.Adj u w → w ∈ LSet) r hrP b hrb
        have hbU : b ∉ unguardedLines q := by
          intro hbU
          have hdisj : ∀ w ∈ PSet, ∀ x ∈ unguardedLines w, ∀ y ∈ unguardedLines w,
              x ≠ y → ∀ u ∈ PSet, u ≠ w → ¬ (G24.Adj x u ∧ G24.Adj y u) := by decide
          exact hdisj q hqP a haU b hbU hba.symm r hrP hrne ⟨har, hrb.symm⟩
        exact Finset.mem_biUnion.mpr
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hbF, hbL⟩, hbU⟩,
            Finset.mem_filter.mpr ⟨hrP, hrb.symm⟩⟩
      have hdiff_ge2 : 2 ≤ (FL \ unguardedLines q).card := by
        have h1 := (Finset.card_le_card hQcov).trans
          (Finset.card_biUnion_le (s := FL \ unguardedLines q) (t := fun b ↦ PSet.filter (G24.Adj b)))
        have h2 : ∑ b ∈ FL \ unguardedLines q, (PSet.filter (G24.Adj b)).card ≤
            ∑ _b ∈ FL \ unguardedLines q, 3 :=
          Finset.sum_le_sum fun b hb ↦
            (by decide : ∀ w ∈ LSet, (PSet.filter (G24.Adj w)).card ≤ 3) b
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb).1).2
        have h3 : Q.card ≤ (FL \ unguardedLines q).card * 3 := by
          simpa [Finset.sum_const] using h1.trans h2
        omega
      have hFL_ge4 : 4 ≤ FL.card := by
        have := Finset.card_sdiff_of_subset hUsubF
        omega
      have hFT0 : FT = ∅ := Finset.card_eq_zero.mp (by omega)
      have hdiff2 : (FL \ unguardedLines q).card = 2 := by
        have := Finset.card_sdiff_of_subset hUsubF
        omega
      obtain ⟨b1, b2, _, hdiffEq⟩ := Finset.card_eq_two.mp hdiff2
      have hb1L : b1 ∈ LSet :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hdiffEq ▸ Finset.mem_insert_self b1 {b2})).1).2
      have hb2L : b2 ∈ LSet :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp
          (hdiffEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b2))).1).2
      have hFeq : F = insert q (unguardedLines q ∪ {b1, b2}) := by
        ext v
        constructor
        · intro hv
          rcases vertex_partition v with rfl | hvL | hvP | hvT
          · exact (h0 hv).elim
          · refine Finset.mem_insert_of_mem ?_
            by_cases hvU : v ∈ unguardedLines q
            · exact Finset.mem_union_left _ hvU
            · have : v ∈ FL \ unguardedLines q :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hv, hvL⟩, hvU⟩
              rw [hdiffEq] at this
              exact Finset.mem_union_right _ this
          · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
            rw [hFPq, Finset.mem_singleton] at this
            rw [this]; exact Finset.mem_insert_self _ _
          · have : v ∈ FT := Finset.mem_inter.mpr ⟨hv, hvT⟩
            rw [hFT0] at this; exact (Finset.notMem_empty v this).elim
        · intro hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hqF
          · rcases Finset.mem_union.mp hv' with hvU | hvB
            · exact (Finset.mem_inter.mp (hUsubF hvU)).1
            · rw [← hdiffEq] at hvB
              exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvB).1).1
      -- Build the 5-vertex bitmask and refute via `9 × 12 × 12` kernel check!
      let M := (1 <<< q.val) ||| (1 <<< b1.val) ||| (1 <<< b2.val) ||| unguardedMask q
      have hnot : ∀ w ∈ PSet, ∀ x ∈ LSet, ∀ y ∈ LSet,
          isFortMask ((1 <<< w.val) ||| (1 <<< x.val) ||| (1 <<< y.val) ||| unguardedMask w) =
            false := by decide
      have hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F) := by
        intro v
        rw [hFeq]
        simp only [M, Nat.testBit_or, testBit_one_shiftLeft_fin, testBit_unguardedMask q hqP v,
          Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        by_cases h1 : v = q <;> by_cases h2 : v = b1 <;> by_cases h3 : v = b2 <;>
          by_cases h4 : v ∈ unguardedLines q <;> simp [h1, h2, h3, h4]
      have htrue := isFortMask_eq_true_of_isFort hF hbit
      rw [hnot q hqP b1 hb1L b2 hb2L] at htrue
      exact Bool.false_ne_true htrue
    · -- Subcase `p = 2`: `FP = {q₁, q₂}`, split on `FL.card ∈ {0, 1, 2, 3}`.
      obtain ⟨q1, q2, hq12, hFPeq⟩ := Finset.card_eq_two.mp hp
      have hq1m : q1 ∈ FP := by rw [hFPeq]; simp
      have hq2m : q2 ∈ FP := by rw [hFPeq]; simp
      have hq1P : q1 ∈ PSet := (Finset.mem_inter.mp hq1m).2
      have hq2P : q2 ∈ PSet := (Finset.mem_inter.mp hq2m).2
      have hq1F : q1 ∈ F := (Finset.mem_inter.mp hq1m).1
      have hq2F : q2 ∈ F := (Finset.mem_inter.mp hq2m).1
      have hFL_le3 : FL.card ≤ 3 := by omega
      interval_cases hl : FL.card
      · -- `l = 0, t = 2`: `F = {q₁, q₂, 22, 23}` (`9 × 9 = 81` checks).
        have hFL0 : FL = ∅ := Finset.card_eq_zero.mp hl
        have hFT2 : FT = TSet := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [(by decide : TSet.card = 2)]; omega)
        have hFeq : F = {q1, q2, 22, 23} := by
          ext v
          constructor
          · intro hv
            rcases vertex_partition v with rfl | hvL | hvP | hvT
            · exact (h0 hv).elim
            · have : v ∈ FL := Finset.mem_inter.mpr ⟨hv, hvL⟩
              rw [hFL0] at this; exact (Finset.notMem_empty v this).elim
            · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
              rw [hFPeq] at this
              rcases Finset.mem_insert.mp this with rfl | hv2
              · exact Finset.mem_insert_self _ _
              · rw [Finset.mem_singleton.mp hv2]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases Finset.mem_insert.mp hvT with rfl | hv23
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · rw [Finset.mem_singleton.mp hv23]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · intro hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact hq1F
            · exact hq2F
            · exact (Finset.mem_inter.mp (hFT2 ▸ (by decide : (22 : Fin 24) ∈ TSet))).1
            · exact (Finset.mem_inter.mp (hFT2 ▸ (by decide : (23 : Fin 24) ∈ TSet))).1
        let M := (1 <<< q1.val) ||| (1 <<< q2.val) ||| (1 <<< 22) ||| (1 <<< 23)
        have hnot : ∀ a ∈ PSet, ∀ b ∈ PSet,
            isFortMask ((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< 22) ||| (1 <<< 23)) = false := by
          decide
        have hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F) := by
          intro v
          rw [hFeq]
          simp only [M, Nat.testBit_or, testBit_one_shiftLeft_fin,
            show ((1 <<< 22 : ℕ).testBit v.val) = decide (v = 22) from testBit_one_shiftLeft_fin 22 v,
            show ((1 <<< 23 : ℕ).testBit v.val) = decide (v = 23) from testBit_one_shiftLeft_fin 23 v,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : v = q1 <;> by_cases h2 : v = q2 <;>
            by_cases h3 : v = 22 <;> by_cases h4 : v = 23 <;> simp [h1, h2, h3, h4]
        have htrue := isFortMask_eq_true_of_isFort hF hbit
        rw [hnot q1 hq1P q2 hq2P] at htrue
        exact Bool.false_ne_true htrue
      · -- `l = 1`: `FL = {a}`, line `a` has 3 points in `PSet`, leaving `r ∈ a \ FP` with unique neighbor `a`.
        obtain ⟨a, hFLa⟩ := Finset.card_eq_one.mp hl
        have haF : a ∈ F := (Finset.mem_inter.mp (hFLa ▸ Finset.mem_singleton_self a)).1
        have haL : a ∈ LSet := (Finset.mem_inter.mp (hFLa ▸ Finset.mem_singleton_self a)).2
        have h3 : (PSet.filter (G24.Adj a)).card = 3 :=
          (by decide : ∀ w ∈ LSet, (PSet.filter (G24.Adj w)).card = 3) a haL
        obtain ⟨r, hrA, hrFP⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : FP.card < (PSet.filter (G24.Adj a)).card)
        have hrP : r ∈ PSet := (Finset.mem_filter.mp hrA).1
        have har : G24.Adj a r := (Finset.mem_filter.mp hrA).2
        have hrF : r ∉ F := fun h ↦ hrFP (Finset.mem_inter.mpr ⟨h, hrP⟩)
        refine not_isFort_of_unique_nbr hrF haF har.symm ?_ hF
        intro z hzF hrz
        have hzL : z ∈ LSet := (by decide : ∀ u ∈ PSet, ∀ w : Fin 24, G24.Adj u w → w ∈ LSet) r hrP z hrz
        have hzFL : z ∈ FL := Finset.mem_inter.mpr ⟨hzF, hzL⟩
        rw [hFLa, Finset.mem_singleton] at hzFL
        exact hzFL
      · -- `l = 2`: `FL = {a₁, a₂}`, symmetric-difference lemma!
        obtain ⟨a1, a2, ha12, hFLeq⟩ := Finset.card_eq_two.mp hl
        have ha1m : a1 ∈ FL := by rw [hFLeq]; simp
        have ha2m : a2 ∈ FL := by rw [hFLeq]; simp
        have ha1L : a1 ∈ LSet := (Finset.mem_inter.mp ha1m).2
        have ha2L : a2 ∈ LSet := (Finset.mem_inter.mp ha2m).2
        exact no_fort_of_two_lines ha1L ha2L ha12 hFLeq (by change FP.card ≤ 3; omega) hF
      · -- `l = 3`: `FT = ∅`, and 6 lines in `LSet` hit exactly 1 of `{q₁, q₂}` (`3 < 6`).
        have hFT0 : FT = ∅ := Finset.card_eq_zero.mp (by omega)
        set H := LSet.filter (fun a ↦ decide (G24.Adj a q1) ≠ decide (G24.Adj a q2))
        have hH6 : H.card = 6 :=
          (by decide : ∀ u ∈ PSet, ∀ v ∈ PSet, u ≠ v →
            (LSet.filter (fun a ↦ decide (G24.Adj a u) ≠ decide (G24.Adj a v))).card = 6)
            q1 hq1P q2 hq2P hq12
        obtain ⟨a, haH, haFL⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : FL.card < H.card)
        have haL : a ∈ LSet := (Finset.mem_filter.mp haH).1
        have haDiff : decide (G24.Adj a q1) ≠ decide (G24.Adj a q2) := (Finset.mem_filter.mp haH).2
        have haF : a ∉ F := fun h ↦ haFL (Finset.mem_inter.mpr ⟨h, haL⟩)
        have ha_nbr_P : ∀ z ∈ F, G24.Adj a z → z ∈ FP := by
          intro z hzF haz
          rcases vertex_partition z with rfl | hzL | hzP | hzT
          · exact (h0 hzF).elim
          · exact ((by decide : ∀ w ∈ LSet, ∀ u ∈ LSet, ¬ G24.Adj w u) a haL z hzL haz).elim
          · exact Finset.mem_inter.mpr ⟨hzF, hzP⟩
          · have : z ∈ FT := Finset.mem_inter.mpr ⟨hzF, hzT⟩
            rw [hFT0] at this; exact (Finset.notMem_empty z this).elim
        by_cases h1 : G24.Adj a q1
        · have h2 : ¬ G24.Adj a q2 := fun h2 ↦ haDiff (by simp [h1, h2])
          refine not_isFort_of_unique_nbr haF hq1F h1 ?_ hF
          intro z hzF haz
          have hzFP := ha_nbr_P z hzF haz
          rw [hFPeq, Finset.mem_insert, Finset.mem_singleton] at hzFP
          rcases hzFP with rfl | rfl
          · rfl
          · exact (h2 haz).elim
        · have h2 : G24.Adj a q2 := by
            by_contra h2; exact haDiff (by simp [h1, h2])
          refine not_isFort_of_unique_nbr haF hq2F h2 ?_ hF
          intro z hzF haz
          have hzFP := ha_nbr_P z hzF haz
          rw [hFPeq, Finset.mem_insert, Finset.mem_singleton] at hzFP
          rcases hzFP with rfl | rfl
          · exact (h1 haz).elim
          · rfl
    · -- Subcase `p = 3`: `FP = {q₁, q₂, q₃}`, `FL.card + FT.card = 2`, so `FL.card ∈ {0, 1, 2}`.
      obtain ⟨q1, q2, q3, _, _, _, hFPeq⟩ := Finset.card_eq_three.mp hp
      have hq1m : q1 ∈ FP := by rw [hFPeq]; simp
      have hq2m : q2 ∈ FP := by rw [hFPeq]; simp
      have hq3m : q3 ∈ FP := by rw [hFPeq]; simp
      have hq1P : q1 ∈ PSet := (Finset.mem_inter.mp hq1m).2
      have hq2P : q2 ∈ PSet := (Finset.mem_inter.mp hq2m).2
      have hq3P : q3 ∈ PSet := (Finset.mem_inter.mp hq3m).2
      have hq1F : q1 ∈ F := (Finset.mem_inter.mp hq1m).1
      have hq2F : q2 ∈ F := (Finset.mem_inter.mp hq2m).1
      have hq3F : q3 ∈ F := (Finset.mem_inter.mp hq3m).1
      have hFL_le2 : FL.card ≤ 2 := by omega
      interval_cases hl : FL.card
      · -- `l = 0, t = 2`: `F = {q₁, q₂, q₃, 22, 23}` (`9³ = 729` checks).
        have hFL0 : FL = ∅ := Finset.card_eq_zero.mp hl
        have hFT2 : FT = TSet := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [(by decide : TSet.card = 2)]; omega)
        have hFeq : F = {q1, q2, q3, 22, 23} := by
          ext v
          constructor
          · intro hv
            rcases vertex_partition v with rfl | hvL | hvP | hvT
            · exact (h0 hv).elim
            · have : v ∈ FL := Finset.mem_inter.mpr ⟨hv, hvL⟩
              rw [hFL0] at this; exact (Finset.notMem_empty v this).elim
            · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
              rw [hFPeq] at this
              rcases Finset.mem_insert.mp this with rfl | hv2
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.mp hv2 with rfl | hv3
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · rw [Finset.mem_singleton.mp hv3]
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            · rcases Finset.mem_insert.mp hvT with rfl | hv23
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              · rw [Finset.mem_singleton.mp hv23]
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
          · intro hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl | rfl
            · exact hq1F
            · exact hq2F
            · exact hq3F
            · exact (Finset.mem_inter.mp (hFT2 ▸ (by decide : (22 : Fin 24) ∈ TSet))).1
            · exact (Finset.mem_inter.mp (hFT2 ▸ (by decide : (23 : Fin 24) ∈ TSet))).1
        let M := (1 <<< q1.val) ||| (1 <<< q2.val) ||| (1 <<< q3.val) ||| (1 <<< 22) ||| (1 <<< 23)
        have hnot : ∀ a ∈ PSet, ∀ b ∈ PSet, ∀ c ∈ PSet,
            isFortMask ((1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val) |||
              (1 <<< 22) ||| (1 <<< 23)) = false := by decide
        have hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F) := by
          intro v
          rw [hFeq]
          simp only [M, Nat.testBit_or, testBit_one_shiftLeft_fin,
            show ((1 <<< 22 : ℕ).testBit v.val) = decide (v = 22) from testBit_one_shiftLeft_fin 22 v,
            show ((1 <<< 23 : ℕ).testBit v.val) = decide (v = 23) from testBit_one_shiftLeft_fin 23 v,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : v = q1 <;> by_cases h2 : v = q2 <;> by_cases h3 : v = q3 <;>
            by_cases h4 : v = 22 <;> by_cases h5 : v = 23 <;> simp [h1, h2, h3, h4, h5]
        have htrue := isFortMask_eq_true_of_isFort hF hbit
        rw [hnot q1 hq1P q2 hq2P q3 hq3P] at htrue
        exact Bool.false_ne_true htrue
      · -- `l = 1, t = 1`: `FL = {a}`, `FT = {t₀}`. Either `∃ r ∈ line(a) \ FP` (unique nbr `a`),
        -- or `FP = line(a)` (`12 × 2 = 24` checks).
        obtain ⟨a, hFLa⟩ := Finset.card_eq_one.mp hl
        have haF : a ∈ F := (Finset.mem_inter.mp (hFLa ▸ Finset.mem_singleton_self a)).1
        have haL : a ∈ LSet := (Finset.mem_inter.mp (hFLa ▸ Finset.mem_singleton_self a)).2
        have hFT1 : FT.card = 1 := by omega
        obtain ⟨t0, hFTt⟩ := Finset.card_eq_one.mp hFT1
        have ht0F : t0 ∈ F := (Finset.mem_inter.mp (hFTt ▸ Finset.mem_singleton_self t0)).1
        have ht0T : t0 ∈ TSet := (Finset.mem_inter.mp (hFTt ▸ Finset.mem_singleton_self t0)).2
        by_cases hsubA : PSet.filter (G24.Adj a) ⊆ FP
        · have hAeq : PSet.filter (G24.Adj a) = FP := Finset.eq_of_subset_of_card_le hsubA
            (by rw [hp]; exact (by decide : ∀ w ∈ LSet, 3 ≤ (PSet.filter (G24.Adj w)).card) a haL)
          have hFeq : F = insert a (insert t0 (PSet.filter (G24.Adj a))) := by
            ext v
            constructor
            · intro hv
              rcases vertex_partition v with rfl | hvL | hvP | hvT
              · exact (h0 hv).elim
              · have : v ∈ FL := Finset.mem_inter.mpr ⟨hv, hvL⟩
                rw [hFLa, Finset.mem_singleton] at this
                rw [this]; exact Finset.mem_insert_self _ _
              · have : v ∈ FP := Finset.mem_inter.mpr ⟨hv, hvP⟩
                rw [← hAeq] at this
                exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem this)
              · have : v ∈ FT := Finset.mem_inter.mpr ⟨hv, hvT⟩
                rw [hFTt, Finset.mem_singleton] at this
                rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · intro hv
              rcases Finset.mem_insert.mp hv with rfl | hv1
              · exact haF
              · rcases Finset.mem_insert.mp hv1 with rfl | hv2
                · exact ht0F
                · rw [hAeq] at hv2
                  exact (Finset.mem_inter.mp hv2).1
          let M := (1 <<< a.val) ||| (1 <<< t0.val) ||| (adjMask a &&& 4186112)
          have hnot : ∀ x ∈ LSet, ∀ y ∈ TSet,
              isFortMask ((1 <<< x.val) ||| (1 <<< y.val) ||| (adjMask x &&& 4186112)) = false := by
            decide
          have hbit : ∀ v : Fin 24, M.testBit v.val = decide (v ∈ F) := by
            intro v
            rw [hFeq]
            simp only [M, Nat.testBit_or, testBit_one_shiftLeft_fin, testBit_linePtsMask a haL v,
              Finset.mem_insert]
            by_cases h1 : v = a <;> by_cases h2 : v = t0 <;>
              by_cases h3 : v ∈ PSet.filter (G24.Adj a) <;> simp [h1, h2, h3]
          have htrue := isFortMask_eq_true_of_isFort hF hbit
          rw [hnot a haL t0 ht0T] at htrue
          exact Bool.false_ne_true htrue
        · obtain ⟨r, hrA, hrFP⟩ := Finset.not_subset.mp hsubA
          have hrP : r ∈ PSet := (Finset.mem_filter.mp hrA).1
          have har : G24.Adj a r := (Finset.mem_filter.mp hrA).2
          have hrF : r ∉ F := fun h ↦ hrFP (Finset.mem_inter.mpr ⟨h, hrP⟩)
          refine not_isFort_of_unique_nbr hrF haF har.symm ?_ hF
          intro z hzF hrz
          have hzL : z ∈ LSet := (by decide : ∀ u ∈ PSet, ∀ w : Fin 24, G24.Adj u w → w ∈ LSet) r hrP z hrz
          have hzFL : z ∈ FL := Finset.mem_inter.mpr ⟨hzF, hzL⟩
          rw [hFLa, Finset.mem_singleton] at hzFL
          exact hzFL
      · -- `l = 2`: `FL = {a₁, a₂}`, symmetric-difference lemma!
        obtain ⟨a1, a2, ha12, hFLeq⟩ := Finset.card_eq_two.mp hl
        have ha1m : a1 ∈ FL := by rw [hFLeq]; simp
        have ha2m : a2 ∈ FL := by rw [hFLeq]; simp
        have ha1L : a1 ∈ LSet := (Finset.mem_inter.mp ha1m).2
        have ha2L : a2 ∈ LSet := (Finset.mem_inter.mp ha2m).2
        exact no_fort_of_two_lines ha1L ha2L ha12 hFLeq (by change FP.card ≤ 3; omega) hF

/-- Lower bound `6 ≤ minFortNumber G24`: no fort of `G24` has cardinality `≤ 5`. -/
theorem G24_six_le_minFortNumber : 6 ≤ minFortNumber G24 := by
  refine le_minFortNumber_of_forall fun F hF ↦ ?_
  set T := (Set.toFinite F).toFinset
  have hTF : (T : Set (Fin 24)) = F := Set.Finite.coe_toFinset (Set.toFinite F)
  have hcard : F.ncard = T.card := by rw [← hTF, Set.ncard_coe_finset]
  rw [hcard]
  by_contra hlt
  have hle5 : T.card ≤ 5 := by omega
  have hFT : IsFort G24 (T : Set (Fin 24)) := hTF.symm ▸ hF
  have hne : T.Nonempty := by
    obtain ⟨v, hv⟩ := hFT.1
    exact ⟨v, hv⟩
  by_cases h0 : (0 : Fin 24) ∈ T
  · exact no_small_fort_zero_mem hle5 h0 hFT
  · exact no_small_fort_zero_notMem hne hle5 h0 hFT

/-- **Exact minimum fort number**: `f̲(G24) = 6`. -/
theorem G24_minFortNumber_eq_six : minFortNumber G24 = 6 :=
  le_antisymm G24_minFortNumber_le_six G24_six_le_minFortNumber

end Paper.PMU
