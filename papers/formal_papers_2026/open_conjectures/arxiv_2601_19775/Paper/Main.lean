module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

@[expose] public section

namespace Paper

/-- The undirected edge list of the verified 28-vertex witness graph. -/
def witnessEdges : List (Fin 28 × Fin 28) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8),
    (0, 9), (0, 10), (0, 11), (0, 12),
    (1, 13), (1, 14), (1, 15), (1, 22),
    (2, 16), (2, 17), (2, 18), (2, 23),
    (3, 19), (3, 20), (3, 21), (3, 24),
    (4, 13), (4, 16), (4, 19), (4, 25),
    (5, 14), (5, 17), (5, 20), (5, 26),
    (6, 15), (6, 18), (6, 21), (6, 27),
    (7, 22), (8, 23), (9, 24), (10, 25), (11, 26), (12, 27)]

/-- The symmetric irreflexive adjacency relation of the witness graph. -/
def witnessAdj (u v : Fin 28) : Prop :=
  u ≠ v ∧ ((u, v) ∈ witnessEdges ∨ (v, u) ∈ witnessEdges)

/-- Decidability of the witness adjacency relation. -/
instance instDecidableWitnessAdj : DecidableRel witnessAdj := by
  intro u v
  unfold witnessAdj
  infer_instance

/-- The verified witness graph on `Fin 28`. -/
def witnessGraph : SimpleGraph (Fin 28) where
  Adj := witnessAdj
  symm := ⟨by
    intro u v h
    exact ⟨h.1.symm, h.2.elim (fun huv => Or.inr huv) (fun hvu => Or.inl hvu)⟩⟩
  loopless := ⟨by
    intro u h
    exact h.1 rfl⟩

/-- Decidability of adjacency in the witness graph. -/
instance instDecidableRelWitnessGraphAdj : DecidableRel witnessGraph.Adj := by
  intro u v
  change Decidable (witnessAdj u v)
  infer_instance

/-- The closed neighborhood `N[S]` of a sensor set `S`. -/
def closedNeighborhood {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S ∪ Finset.univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

/-- A vertex `y` is forceable from `B` when an observed vertex has exactly one
neighbor outside `B`, namely `y`. -/
def IsForceable {V : Type*}
    (G : SimpleGraph V) (B : Finset V) (y : V) : Prop :=
  y ∉ B ∧ ∃ x ∈ B, G.Adj x y ∧
    ∀ z, G.Adj x z → z ∉ B → z = y

/-- Decidability of the finite forcing predicate. -/
instance instDecidableIsForceable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (y : V) :
    Decidable (IsForceable G B y) := by
  unfold IsForceable
  infer_instance

/-- One simultaneous batch forcing step. -/
def forceStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Finset V :=
  B ∪ Finset.univ.filter (fun y => IsForceable G B y)

/-- The observation closure obtained by iterating the batch forcing step
`Fintype.card V` times, which is sufficient for stabilization on a finite
vertex set. -/
def obs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  (forceStep G)^[Fintype.card V] (closedNeighborhood G S)

/-- A set is forcing-closed when no vertex outside it is forceable. -/
def IsForcingClosed {V : Type*}
    (G : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ y, ¬ IsForceable G B y

/-- The least forcing-closed superset of the initial closed neighborhood,
which is the closure reached by sequential forcing. -/
def IsObsClosure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S B : Finset V) : Prop :=
  closedNeighborhood G S ⊆ B ∧ IsForcingClosed G B ∧
    ∀ T : Finset V, closedNeighborhood G S ⊆ T →
      IsForcingClosed G T → B ⊆ T

/-- A sensor set is power dominating when its observation closure is the whole
vertex set. -/
def IsPowerDominating {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  obs G S = Finset.univ

/-- Decidability of the power domination predicate. -/
instance instDecidableIsPowerDominating {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsPowerDominating G S) := by
  unfold IsPowerDominating
  infer_instance

/-- The power domination number, represented by `none` only when the finite
search set is empty. -/
def gammaP {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Option ℕ :=
  let P : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V => IsPowerDominating G S)
  if h : P.Nonempty then some (P.inf' h Finset.card) else none

/-- A fort is a nonempty set such that every vertex outside it has either zero
or at least two neighbors in it. -/
def IsFort {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) : Prop :=
  F.Nonempty ∧ ∀ v : V, v ∉ F →
    (F.filter (fun u => G.Adj v u)).card ≠ 1

/-- A minimal fort is a fort with no proper nonempty fort subset. -/
def IsMinimalFort {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) : Prop :=
  IsFort G F ∧ ∀ F' : Finset V, F' ⊆ F → F'.Nonempty → IsFort G F' → F' = F

/-- Decidability of the fort predicate. -/
instance instDecidableIsFort {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    Decidable (IsFort G F) := by
  unfold IsFort
  infer_instance

/-- The minimum fort size, represented by `none` when no fort exists. -/
def minFort {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Option ℕ :=
  let F : Finset (Finset V) :=
    Finset.univ.filter (fun F : Finset V => IsFort G F)
  if h : F.Nonempty then some (F.inf' h Finset.card) else none

/-- The maximum observation cardinality among sensor sets of cardinality `k`.
The out-of-range value is set to zero; the claim only uses values for which
the corresponding family of sensor sets is nonempty. -/
def maxObs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  if k ≤ Fintype.card V then
    (Finset.powersetCard k (Finset.univ : Finset V)).sup
      (fun S => (obs G S).card)
  else 0

/-- The marginal observation at a positive index. -/
def marginalObs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : ℕ :=
  if 1 ≤ i then maxObs G i - maxObs G (i - 1) else 0

/-- The refuted claim: minimum fort size at least four implies marginal
observance at least four for every positive index up to the power domination
number. -/
def Claim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    (∃ f : ℕ, minFort G = some f ∧ 4 ≤ f) →
      ∃ p : ℕ, gammaP G = some p ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ p → 4 ≤ marginalObs G i

theorem premise1_witness_graph_valid :
    ∃ G : SimpleGraph (Fin 28),
      (∀ u v : Fin 28, G.Adj u v ↔ witnessAdj u v) ∧
      (∀ u v : Fin 28, G.Adj u v → G.Adj v u) ∧
      (∀ u : Fin 28, ¬ G.Adj u u) := by
  refine ⟨witnessGraph, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro u v h
    exact ⟨h.1.symm, h.2.elim (fun huv => Or.inr huv) (fun hvu => Or.inl hvu)⟩
  · intro u h
    exact h.1 rfl

private lemma mem_forceStep_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (y : V) :
    y ∈ forceStep G B ↔ y ∈ B ∨ IsForceable G B y := by
  simp only [forceStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma subset_forceStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    B ⊆ forceStep G B :=
  Finset.subset_union_left

private lemma forceStep_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B B' : Finset V} (h : B ⊆ B') :
    forceStep G B ⊆ forceStep G B' := by
  intro y hy
  rw [mem_forceStep_iff G B y] at hy
  rw [mem_forceStep_iff G B' y]
  rcases hy with hyB | hyf
  · exact Or.inl (h hyB)
  · unfold IsForceable at hyf
    rcases hyf with ⟨hyB, x, hxB, hxy, huniq⟩
    by_cases hyB' : y ∈ B'
    · exact Or.inl hyB'
    · refine Or.inr ?_
      unfold IsForceable
      refine ⟨hyB', x, h hxB, hxy, fun z hz hzB' => ?_⟩
      exact huniq z hz (fun hzB => hzB' (h hzB))

private lemma subset_iterate_forceStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (n : ℕ) :
    B ⊆ (forceStep G)^[n] B := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_forceStep G _)

private lemma subset_iterate_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (m : ℕ) :
    (forceStep G)^[m] B ⊆ (forceStep G)^[m + 1] B := by
  rw [Function.iterate_succ_apply']
  exact subset_forceStep G _

private lemma iterate_forceStep_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B B' : Finset V} (h : B ⊆ B') (n : ℕ) :
    (forceStep G)^[n] B ⊆ (forceStep G)^[n] B' := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact forceStep_mono G ih

private lemma iterate_forceStep_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V}
    (h : forceStep G B = B) (n : ℕ) :
    (forceStep G)^[n] B = B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]

private lemma forceStep_eq_of_isForcingClosed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V}
    (hB : IsForcingClosed G B) :
    forceStep G B = B := by
  ext y
  simp only [forceStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hy => hy.elim id (fun hyf => (hB y hyf).elim), Or.inl⟩

private lemma isForcingClosed_of_forceStep_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V}
    (h : forceStep G B = B) :
    IsForcingClosed G B := by
  intro y hy
  have hm : y ∈ forceStep G B :=
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  rw [h] at hm
  exact hy.1 hm

private lemma card_lt_of_subset_ne {V : Type*}
    {B B' : Finset V} (h : B ⊆ B') (hne : B ≠ B') :
    B.card < B'.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)

private lemma iterate_forceStep_fixed_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} {k : ℕ}
    (h : (forceStep G)^[k] B = (forceStep G)^[k + 1] B) (m : ℕ) :
    (forceStep G)^[k + m] B = (forceStep G)^[k] B := by
  induction m with
  | zero => rw [Nat.add_zero]
  | succ m ih =>
    have h1 : (forceStep G)^[k + (m + 1)] B = forceStep G ((forceStep G)^[k + m] B) := by
      rw [Nat.add_succ, Function.iterate_succ_apply']
    have h2 : forceStep G ((forceStep G)^[k] B) = (forceStep G)^[k + 1] B :=
      (Function.iterate_succ_apply' (forceStep G) k B).symm
    rw [h1, ih, h2, h]

private lemma card_iterate_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) {m : ℕ}
    (h : ∀ k < m, (forceStep G)^[k] B ≠ (forceStep G)^[k + 1] B) :
    B.card + m ≤ ((forceStep G)^[m] B).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : B.card + m ≤ ((forceStep G)^[m] B).card :=
      ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have hlt : ((forceStep G)^[m] B).card < ((forceStep G)^[m + 1] B).card :=
      card_lt_of_subset_ne (subset_iterate_succ G B m) (h m (Nat.lt_succ_self m))
    omega

private lemma iterate_forceStep_stable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    forceStep G ((forceStep G)^[Fintype.card V] B) = (forceStep G)^[Fintype.card V] B := by
  set N := Fintype.card V
  by_contra hne
  have hne' : (forceStep G)^[N] B ≠ (forceStep G)^[N + 1] B := by
    rw [Function.iterate_succ_apply']
    exact Ne.symm hne
  have hall : ∀ k < N + 1, (forceStep G)^[k] B ≠ (forceStep G)^[k + 1] B := by
    intro k hk
    by_contra hkeq
    have hkN : k ≤ N := Nat.lt_succ_iff.mp hk
    have h1 := iterate_forceStep_fixed_of_eq G hkeq (N - k)
    have h2 := iterate_forceStep_fixed_of_eq G hkeq (N + 1 - k)
    rw [Nat.add_sub_of_le hkN] at h1
    rw [Nat.add_sub_of_le (Nat.le_succ_of_le hkN)] at h2
    exact hne' (h1.trans h2.symm)
  have hcard : B.card + (N + 1) ≤ ((forceStep G)^[N + 1] B).card :=
    card_iterate_ge G B hall
  have hle : ((forceStep G)^[N + 1] B).card ≤ N := by
    calc ((forceStep G)^[N + 1] B).card
        ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := Finset.card_univ
  omega

/-- A batch forcing step adds only forceable vertices, and iteration of the
batch step gives the same closure as sequential forcing. -/
theorem premise1_force_step_sound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ (B : Finset V) (y : V),
      y ∈ forceStep G B → y ∈ B ∨ IsForceable G B y) ∧
    (∀ (S B : Finset V), IsObsClosure G S B ↔ obs G S = B) := by
  refine ⟨fun B y hy => (mem_forceStep_iff G B y).mp hy, ?_⟩
  intro S B
  constructor
  · intro h
    unfold IsObsClosure at h
    rcases h with ⟨hN, hBclosed, hmin⟩
    have hstep : forceStep G B = B := forceStep_eq_of_isForcingClosed G hBclosed
    have hiter : (forceStep G)^[Fintype.card V] B = B :=
      iterate_forceStep_eq_of_eq G hstep _
    have h1 : obs G S ⊆ B := by
      unfold obs
      calc (forceStep G)^[Fintype.card V] (closedNeighborhood G S)
          ⊆ (forceStep G)^[Fintype.card V] B := iterate_forceStep_mono G hN _
        _ = B := hiter
    have h2 : B ⊆ obs G S := by
      refine hmin (obs G S) ?_ ?_
      · unfold obs
        exact subset_iterate_forceStep G _ _
      · exact isForcingClosed_of_forceStep_eq G
          (iterate_forceStep_stable G (closedNeighborhood G S))
    exact le_antisymm h1 h2
  · intro hobs
    unfold IsObsClosure
    refine ⟨?_, ?_, ?_⟩
    · rw [← hobs]
      unfold obs
      exact subset_iterate_forceStep G _ _
    · rw [← hobs]
      exact isForcingClosed_of_forceStep_eq G
        (iterate_forceStep_stable G (closedNeighborhood G S))
    · intro T hT hTclosed
      have hstep : forceStep G T = T := forceStep_eq_of_isForcingClosed G hTclosed
      have hiter : (forceStep G)^[Fintype.card V] T = T :=
        iterate_forceStep_eq_of_eq G hstep _
      calc B = obs G S := hobs.symm
        _ ⊆ (forceStep G)^[Fintype.card V] T := by
            unfold obs
            exact iterate_forceStep_mono G hT _
        _ = T := hiter

private lemma witnessHubClosedNeighborhood :
    closedNeighborhood witnessGraph ({0} : Finset (Fin 28)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)) := by
  decide

private lemma witnessHubForceStep :
    forceStep witnessGraph
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
  decide

private lemma witnessHubForceStepStable :
    forceStep witnessGraph
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
          22, 23, 24, 25, 26, 27} : Finset (Fin 28)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
  decide

/-- The observation closure of the hub sensor `{0}` has cardinality 19. -/
theorem premise1_obs_hub_card :
    (obs witnessGraph ({0} : Finset (Fin 28))).card = 19 := by
  unfold obs
  rw [Fintype.card_fin, witnessHubClosedNeighborhood]
  have hfixed :
      (forceStep witnessGraph)^[1]
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)) =
        (forceStep witnessGraph)^[2]
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)) := by
    change forceStep witnessGraph
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)) =
        forceStep witnessGraph
          (forceStep witnessGraph
            ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)))
    rw [witnessHubForceStep, witnessHubForceStepStable]
  have hiter := iterate_forceStep_fixed_of_eq witnessGraph hfixed 27
  have hobs :
      (forceStep witnessGraph)^[28]
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)) =
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
          22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
    calc
      (forceStep witnessGraph)^[28]
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28))
        = (forceStep witnessGraph)^[1 + 27]
            ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)) := by
          rfl
      _ = (forceStep witnessGraph)^[1]
            ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset (Fin 28)) := hiter
      _ = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
          simpa only [Function.iterate_one] using witnessHubForceStep
  rw [hobs]
  decide

private lemma witnessHubLeftClosedNeighborhood :
    closedNeighborhood witnessGraph ({0, 1} : Finset (Fin 28)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        13, 14, 15, 22} : Finset (Fin 28)) := by
  decide

private lemma witnessHubLeftForceStep :
    forceStep witnessGraph
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
          13, 14, 15, 22} : Finset (Fin 28)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        13, 14, 15, 22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
  decide

private lemma witnessHubLeftForceStepStable :
    forceStep witnessGraph
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
          13, 14, 15, 22, 23, 24, 25, 26, 27} : Finset (Fin 28)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        13, 14, 15, 22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
  decide

/-- The observation closure of the sensor set `{0,1}` has cardinality 22. -/
theorem premise1_obs_hub_left_card :
    (obs witnessGraph ({0, 1} : Finset (Fin 28))).card = 22 := by
  unfold obs
  rw [Fintype.card_fin, witnessHubLeftClosedNeighborhood]
  have hfixed :
      (forceStep witnessGraph)^[1]
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            13, 14, 15, 22} : Finset (Fin 28)) =
        (forceStep witnessGraph)^[2]
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            13, 14, 15, 22} : Finset (Fin 28)) := by
    change forceStep witnessGraph
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            13, 14, 15, 22} : Finset (Fin 28)) =
        forceStep witnessGraph
          (forceStep witnessGraph
            ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
              13, 14, 15, 22} : Finset (Fin 28)))
    calc
      forceStep witnessGraph
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            13, 14, 15, 22} : Finset (Fin 28))
        = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            13, 14, 15, 22, 23, 24, 25, 26, 27} : Finset (Fin 28)) :=
          witnessHubLeftForceStep
      _ = forceStep witnessGraph
            ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
              13, 14, 15, 22, 23, 24, 25, 26, 27} : Finset (Fin 28)) :=
          witnessHubLeftForceStepStable.symm
      _ = forceStep witnessGraph
            (forceStep witnessGraph
              ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
                13, 14, 15, 22} : Finset (Fin 28))) :=
          congrArg (forceStep witnessGraph) witnessHubLeftForceStep.symm
  have hiter := iterate_forceStep_fixed_of_eq witnessGraph hfixed 27
  have hobs :
      (forceStep witnessGraph)^[28]
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            13, 14, 15, 22} : Finset (Fin 28)) =
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
          13, 14, 15, 22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
    calc
      (forceStep witnessGraph)^[28]
          ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            13, 14, 15, 22} : Finset (Fin 28))
        = (forceStep witnessGraph)^[1 + 27]
            ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
              13, 14, 15, 22} : Finset (Fin 28)) := rfl
      _ = (forceStep witnessGraph)^[1]
            ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
              13, 14, 15, 22} : Finset (Fin 28)) := hiter
      _ = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
            13, 14, 15, 22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
          change forceStep witnessGraph
              ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
                13, 14, 15, 22} : Finset (Fin 28)) =
            ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
              13, 14, 15, 22, 23, 24, 25, 26, 27} : Finset (Fin 28))
          exact witnessHubLeftForceStep
  rw [hobs]
  decide

private lemma witness_left_triple_closed_neighborhood :
    closedNeighborhood witnessGraph ({1, 2, 3} : Finset (Fin 28)) =
      ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
        Finset (Fin 28)) := by
  decide

private lemma witness_left_triple_force_step_one :
    forceStep witnessGraph
        ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
          Finset (Fin 28)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
        Finset (Fin 28)) := by
  decide

private lemma witness_left_triple_force_step_two :
    forceStep witnessGraph
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
          13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
          Finset (Fin 28)) =
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27} :
        Finset (Fin 28)) := by
  decide

private lemma witness_left_triple_ten_forceable :
    IsForceable witnessGraph
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27} :
        Finset (Fin 28)) 10 := by
  decide

private lemma witness_left_triple_eleven_forceable :
    IsForceable witnessGraph
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27} :
        Finset (Fin 28)) 11 := by
  decide

private lemma witness_left_triple_twelve_forceable :
    IsForceable witnessGraph
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27} :
        Finset (Fin 28)) 12 := by
  decide

private lemma witness_left_triple_force_step_three :
    forceStep witnessGraph
        ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
          13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27} :
          Finset (Fin 28)) =
      Finset.univ := by
  ext y
  rw [mem_forceStep_iff]
  simp only [Finset.mem_univ, iff_true]
  by_cases hy :
      y ∈ ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27} :
        Finset (Fin 28))
  · exact Or.inl hy
  · right
    fin_cases y <;> simp at hy
    · exact witness_left_triple_ten_forceable
    · exact witness_left_triple_eleven_forceable
    · exact witness_left_triple_twelve_forceable

private lemma witness_left_triple_force_step_stable :
    forceStep witnessGraph (Finset.univ : Finset (Fin 28)) = Finset.univ := by
  apply forceStep_eq_of_isForcingClosed
  intro y hy
  exact hy.1 (Finset.mem_univ y)

private lemma witness_left_triple_three :
    (forceStep witnessGraph)^[3]
        ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
          Finset (Fin 28)) =
      Finset.univ := by
  change forceStep witnessGraph
      (forceStep witnessGraph
        (forceStep witnessGraph
          ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
            Finset (Fin 28)))) =
    Finset.univ
  rw [witness_left_triple_force_step_one,
    witness_left_triple_force_step_two,
    witness_left_triple_force_step_three]

private lemma witness_left_triple_iterate_fixed :
    (forceStep witnessGraph)^[3]
        ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
          Finset (Fin 28)) =
      (forceStep witnessGraph)^[4]
        ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
          Finset (Fin 28)) := by
  have hfour :
      (forceStep witnessGraph)^[4]
          ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
            Finset (Fin 28)) =
        Finset.univ := by
    change forceStep witnessGraph
        ((forceStep witnessGraph)^[3]
          ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
            Finset (Fin 28))) =
      Finset.univ
    rw [witness_left_triple_three, witness_left_triple_force_step_stable]
  exact witness_left_triple_three.trans hfour.symm

/-- The sensor set `{1,2,3}` observes every vertex of the witness graph. -/
theorem premise1_left_triple_power_dominates :
    obs witnessGraph ({1, 2, 3} : Finset (Fin 28)) = Finset.univ := by
  unfold obs
  rw [Fintype.card_fin, witness_left_triple_closed_neighborhood]
  have hiter :=
    iterate_forceStep_fixed_of_eq witnessGraph witness_left_triple_iterate_fixed 25
  calc
    (forceStep witnessGraph)^[28]
        ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
          Finset (Fin 28))
      = (forceStep witnessGraph)^[3 + 25]
          ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
            Finset (Fin 28)) := rfl
    _ = (forceStep witnessGraph)^[3]
          ({0, 1, 2, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} :
            Finset (Fin 28)) := hiter
    _ = Finset.univ := witness_left_triple_three

private lemma witnessGraph_closedNeighborhood_empty :
    closedNeighborhood witnessGraph (∅ : Finset (Fin 28)) = ∅ := by
  ext y
  simp [closedNeighborhood]

private lemma witnessGraph_isForcingClosed_empty :
    IsForcingClosed witnessGraph (∅ : Finset (Fin 28)) := by
  intro y hy
  rcases hy.2 with ⟨x, hx, _, _⟩
  exact Finset.notMem_empty x hx

private lemma witnessGraph_obs_empty :
    obs witnessGraph (∅ : Finset (Fin 28)) = ∅ := by
  unfold obs
  rw [witnessGraph_closedNeighborhood_empty]
  exact iterate_forceStep_eq_of_eq witnessGraph
    (forceStep_eq_of_isForcingClosed witnessGraph witnessGraph_isForcingClosed_empty) _

/-- The maximum observation cardinality for zero sensors is zero. -/
theorem premise1_maxObs_zero :
    maxObs witnessGraph 0 = 0 := by
  unfold maxObs
  simp only [Nat.zero_le, ↓reduceIte]
  rw [Finset.powersetCard_zero, Finset.sup_singleton, witnessGraph_obs_empty,
    Finset.card_empty]

private lemma obs_subset_of_forcingClosed_superset
    (S B : Finset (Fin 28))
    (hS : closedNeighborhood witnessGraph S ⊆ B)
    (hB : IsForcingClosed witnessGraph B) :
    obs witnessGraph S ⊆ B := by
  unfold obs
  have hstep : forceStep witnessGraph B = B :=
    forceStep_eq_of_isForcingClosed witnessGraph hB
  calc
    (forceStep witnessGraph)^[Fintype.card (Fin 28)]
        (closedNeighborhood witnessGraph S)
      ⊆ (forceStep witnessGraph)^[Fintype.card (Fin 28)] B :=
        iterate_forceStep_mono witnessGraph hS _
    _ = B := iterate_forceStep_eq_of_eq witnessGraph hstep _

private lemma witness_groupA_closed_subset {v : Fin 28}
    (hv : v ∈ ({0, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27} :
      Finset (Fin 28))) :
    closedNeighborhood witnessGraph ({v} : Finset (Fin 28)) ⊆
      ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        22, 23, 24, 25, 26, 27} : Finset (Fin 28)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma witness_groupA_bound {v : Fin 28}
    (hv : v ∈ ({0, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27} :
      Finset (Fin 28))) :
    ∃ B : Finset (Fin 28),
      closedNeighborhood witnessGraph ({v} : Finset (Fin 28)) ⊆ B ∧
        forceStep witnessGraph B = B ∧ B.card ≤ 19 := by
  refine ⟨{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
      22, 23, 24, 25, 26, 27}, witness_groupA_closed_subset hv,
    witnessHubForceStepStable, ?_⟩
  decide

private lemma witness_groupB1_bound {v : Fin 28}
    (hv : v ∈ ({1, 2, 3} : Finset (Fin 28))) :
    ∃ B : Finset (Fin 28),
      closedNeighborhood witnessGraph ({v} : Finset (Fin 28)) ⊆ B ∧
        forceStep witnessGraph B = B ∧ B.card ≤ 19 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨{0, 1, 4, 5, 6, 7, 13, 14, 15, 22}, by decide, by decide, by decide⟩
  · exact ⟨{0, 2, 4, 5, 6, 8, 16, 17, 18, 23}, by decide, by decide, by decide⟩
  · exact ⟨{0, 3, 4, 5, 6, 9, 19, 20, 21, 24}, by decide, by decide, by decide⟩

private lemma witness_groupB2_bound {v : Fin 28}
    (hv : v ∈ ({4, 5, 6} : Finset (Fin 28))) :
    ∃ B : Finset (Fin 28),
      closedNeighborhood witnessGraph ({v} : Finset (Fin 28)) ⊆ B ∧
        forceStep witnessGraph B = B ∧ B.card ≤ 19 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨{0, 1, 2, 3, 4, 10, 13, 16, 19, 25}, by decide, by decide, by decide⟩
  · exact ⟨{0, 1, 2, 3, 5, 11, 14, 17, 20, 26}, by decide, by decide, by decide⟩
  · exact ⟨{0, 1, 2, 3, 6, 12, 15, 18, 21, 27}, by decide, by decide, by decide⟩

private lemma witness_groupC1_bound {v : Fin 28}
    (hv : v ∈ ({13, 14, 15} : Finset (Fin 28))) :
    ∃ B : Finset (Fin 28),
      closedNeighborhood witnessGraph ({v} : Finset (Fin 28)) ⊆ B ∧
        forceStep witnessGraph B = B ∧ B.card ≤ 19 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨{1, 4, 13}, by decide, by decide, by decide⟩
  · exact ⟨{1, 5, 14}, by decide, by decide, by decide⟩
  · exact ⟨{1, 6, 15}, by decide, by decide, by decide⟩

private lemma witness_groupC2_bound {v : Fin 28}
    (hv : v ∈ ({16, 17, 18} : Finset (Fin 28))) :
    ∃ B : Finset (Fin 28),
      closedNeighborhood witnessGraph ({v} : Finset (Fin 28)) ⊆ B ∧
        forceStep witnessGraph B = B ∧ B.card ≤ 19 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨{2, 4, 16}, by decide, by decide, by decide⟩
  · exact ⟨{2, 5, 17}, by decide, by decide, by decide⟩
  · exact ⟨{2, 6, 18}, by decide, by decide, by decide⟩

private lemma witness_groupC3_bound {v : Fin 28}
    (hv : v ∈ ({19, 20, 21} : Finset (Fin 28))) :
    ∃ B : Finset (Fin 28),
      closedNeighborhood witnessGraph ({v} : Finset (Fin 28)) ⊆ B ∧
        forceStep witnessGraph B = B ∧ B.card ≤ 19 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨{3, 4, 19}, by decide, by decide, by decide⟩
  · exact ⟨{3, 5, 20}, by decide, by decide, by decide⟩
  · exact ⟨{3, 6, 21}, by decide, by decide, by decide⟩

private lemma witness_vertex_mem_groups (v : Fin 28) :
    v ∈ ({0, 7, 8, 9, 10, 11, 12, 22, 23, 24, 25, 26, 27} :
      Finset (Fin 28)) ∨
    v ∈ ({1, 2, 3} : Finset (Fin 28)) ∨
    v ∈ ({4, 5, 6} : Finset (Fin 28)) ∨
    v ∈ ({13, 14, 15} : Finset (Fin 28)) ∨
    v ∈ ({16, 17, 18} : Finset (Fin 28)) ∨
    v ∈ ({19, 20, 21} : Finset (Fin 28)) := by
  fin_cases v <;> decide

private lemma witness_singleton_obs_card_le (v : Fin 28) :
    (obs witnessGraph ({v} : Finset (Fin 28))).card ≤ 19 := by
  rcases witness_vertex_mem_groups v with hA | hB1 | hB2 | hC1 | hC2 | hC3
  · rcases witness_groupA_bound hA with ⟨B, hN, hstep, hcard⟩
    exact (Finset.card_le_card
      (obs_subset_of_forcingClosed_superset ({v} : Finset (Fin 28)) B hN
        (isForcingClosed_of_forceStep_eq witnessGraph hstep))).trans hcard
  · rcases witness_groupB1_bound hB1 with ⟨B, hN, hstep, hcard⟩
    exact (Finset.card_le_card
      (obs_subset_of_forcingClosed_superset ({v} : Finset (Fin 28)) B hN
        (isForcingClosed_of_forceStep_eq witnessGraph hstep))).trans hcard
  · rcases witness_groupB2_bound hB2 with ⟨B, hN, hstep, hcard⟩
    exact (Finset.card_le_card
      (obs_subset_of_forcingClosed_superset ({v} : Finset (Fin 28)) B hN
        (isForcingClosed_of_forceStep_eq witnessGraph hstep))).trans hcard
  · rcases witness_groupC1_bound hC1 with ⟨B, hN, hstep, hcard⟩
    exact (Finset.card_le_card
      (obs_subset_of_forcingClosed_superset ({v} : Finset (Fin 28)) B hN
        (isForcingClosed_of_forceStep_eq witnessGraph hstep))).trans hcard
  · rcases witness_groupC2_bound hC2 with ⟨B, hN, hstep, hcard⟩
    exact (Finset.card_le_card
      (obs_subset_of_forcingClosed_superset ({v} : Finset (Fin 28)) B hN
        (isForcingClosed_of_forceStep_eq witnessGraph hstep))).trans hcard
  · rcases witness_groupC3_bound hC3 with ⟨B, hN, hstep, hcard⟩
    exact (Finset.card_le_card
      (obs_subset_of_forcingClosed_superset ({v} : Finset (Fin 28)) B hN
        (isForcingClosed_of_forceStep_eq witnessGraph hstep))).trans hcard

/-- The maximum observation cardinality for one sensor is 19. -/
theorem premise1_maxObs_one_eq :
    maxObs witnessGraph 1 = 19 := by
  unfold maxObs
  have hcard : 1 ≤ Fintype.card (Fin 28) := by decide
  simp only [hcard, ↓reduceIte]
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rcases Finset.card_eq_one.mp hS.2 with ⟨v, rfl⟩
    exact witness_singleton_obs_card_le v
  · have hmem : ({0} : Finset (Fin 28)) ∈
        Finset.powersetCard 1 (Finset.univ : Finset (Fin 28)) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_singleton 0⟩
    have hle :
        (obs witnessGraph ({0} : Finset (Fin 28))).card ≤
          (Finset.powersetCard 1 (Finset.univ : Finset (Fin 28))).sup
            (fun S => (obs witnessGraph S).card) :=
      Finset.le_sup (f := fun S : Finset (Fin 28) => (obs witnessGraph S).card) hmem
    rw [premise1_obs_hub_card] at hle
    exact hle

private def witnessOpenMaskList : List Nat :=
  [8190, 4251649, 8847361, 20447233, 34152449, 68304897, 136609793,
    4194305, 8388609, 16777217, 33554433, 67108865, 134217729,
    18, 34, 66, 20, 36, 68, 24, 40, 72, 130, 260, 520, 1040, 2080, 4160]

private def witnessOpenMask (x : Fin 28) : Nat :=
  witnessOpenMaskList.getD x.val 0

private def witnessClosedMask (x : Fin 28) : Nat :=
  witnessOpenMask x ||| 1 <<< x.val

private def maskFinset (m : Nat) : Finset (Fin 28) :=
  Finset.univ.filter (fun v => Nat.testBit m v.val = true)

private def maskCard : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => maskCard n m + if Nat.testBit m n = true then 1 else 0

private def outsideNeighbors (b : Nat) (x : Fin 28) : List (Fin 28) :=
  (List.finRange 28).filter (fun y =>
    Nat.testBit (witnessOpenMask x) y.val && !Nat.testBit b y.val)

private def forcingMask (b : Nat) (x : Fin 28) : Nat :=
  if Nat.testBit b x.val then
    match outsideNeighbors b x with
    | [y] => 1 <<< y.val
    | _ => 0
  else 0

private def orMasks : List Nat → Nat
  | [] => 0
  | m :: ms => m ||| orMasks ms

private def forceAddMask (b : Nat) : Nat :=
  orMasks ((List.finRange 28).map (forcingMask b))

private def forceMask (b : Nat) : Nat :=
  b ||| forceAddMask b

private def forceIter : Nat → Nat → Nat
  | 0, b => b
  | n + 1, b =>
      if forceMask b = b then b else forceIter n (forceMask b)

private def witnessPairObsMask (a b : Fin 28) : Nat :=
  forceIter 28 (witnessClosedMask a ||| witnessClosedMask b)

private def witnessPairBoundBool : Bool :=
  (List.finRange 28).all fun a =>
    (List.finRange 28).all fun b =>
      if a.val < b.val then
        decide (maskCard 28 (witnessPairObsMask a b) ≤ 22)
      else true

private lemma witnessOpenMask_all :
    ∀ x y : Fin 28,
      Nat.testBit (witnessOpenMask x) y.val =
        decide (witnessGraph.Adj x y) := by
  decide

private lemma witnessOpenMask_spec (x y : Fin 28) :
    Nat.testBit (witnessOpenMask x) y.val =
      decide (witnessGraph.Adj x y) :=
  witnessOpenMask_all x y

private lemma witnessClosedMask_all :
    ∀ x y : Fin 28,
      Nat.testBit (witnessClosedMask x) y.val =
        decide (y = x ∨ witnessGraph.Adj x y) := by
  decide

private lemma witnessClosedMask_spec (x y : Fin 28) :
    Nat.testBit (witnessClosedMask x) y.val =
      decide (y = x ∨ witnessGraph.Adj x y) :=
  witnessClosedMask_all x y

private lemma witnessSingletonMask_all :
    ∀ x y : Fin 28,
      Nat.testBit (1 <<< x.val) y.val = decide (y = x) := by
  decide

private lemma witnessSingletonMask_spec (x y : Fin 28) :
    Nat.testBit (1 <<< x.val) y.val = decide (y = x) :=
  witnessSingletonMask_all x y

private lemma sum_range_maskCard (n m : Nat) :
    (∑ i ∈ Finset.range n, if Nat.testBit m i = true then 1 else 0) =
      maskCard n m := by
  induction n with
  | zero => simp [maskCard]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [maskCard]

private lemma card_maskFinset (m : Nat) :
    (maskFinset m).card = maskCard 28 m := by
  calc
    (maskFinset m).card
      = ∑ x : Fin 28, if Nat.testBit m x.val = true then 1 else 0 := by
          simp [maskFinset]
    _ = ∑ i ∈ Finset.range 28, if Nat.testBit m i = true then 1 else 0 :=
          Fin.sum_univ_eq_sum_range
            (fun i : Nat => if Nat.testBit m i = true then 1 else 0) 28
    _ = maskCard 28 m := sum_range_maskCard 28 m

private lemma mem_outsideNeighbors_iff (b : Nat) (x y : Fin 28) :
    y ∈ outsideNeighbors b x ↔
      witnessGraph.Adj x y ∧ Nat.testBit b y.val = false := by
  simp [outsideNeighbors, witnessOpenMask_spec]

private lemma nodup_outsideNeighbors (b : Nat) (x : Fin 28) :
    (outsideNeighbors b x).Nodup := by
  unfold outsideNeighbors
  exact (List.nodup_finRange 28).filter _

private lemma eq_singleton_of_nodup {α : Type*}
    {l : List α} {y : α} (hn : l.Nodup) (hy : y ∈ l)
    (hall : ∀ z ∈ l, z = y) : l = [y] := by
  cases l with
  | nil => simp at hy
  | cons z zs =>
    simp only [List.nodup_cons] at hn
    have hz : z = y := hall z (by simp)
    cases zs with
    | nil => simp [hz]
    | cons w ws =>
      have hw : w = y := hall w (by simp)
      have hzw : z = w := hz.trans hw.symm
      exact (hn.1 (by simp [hzw])).elim

private lemma outsideNeighbors_eq_singleton_iff (b : Nat) (x y : Fin 28) :
    outsideNeighbors b x = [y] ↔
      witnessGraph.Adj x y ∧ Nat.testBit b y.val = false ∧
        ∀ z, witnessGraph.Adj x z → Nat.testBit b z.val = false → z = y := by
  constructor
  · intro h
    have hy : y ∈ outsideNeighbors b x := by simp [h]
    rw [mem_outsideNeighbors_iff] at hy
    refine ⟨hy.1, hy.2, ?_⟩
    intro z hz hzb
    have hzmem : z ∈ outsideNeighbors b x :=
      (mem_outsideNeighbors_iff b x z).mpr ⟨hz, hzb⟩
    rw [h] at hzmem
    simpa using hzmem
  · rintro ⟨hyAdj, hyb, huniq⟩
    apply eq_singleton_of_nodup (nodup_outsideNeighbors b x)
    · exact (mem_outsideNeighbors_iff b x y).mpr ⟨hyAdj, hyb⟩
    · intro z hz
      rcases (mem_outsideNeighbors_iff b x z).mp hz with ⟨hzAdj, hzb⟩
      exact huniq z hzAdj hzb

private lemma testBit_forcingMask_iff (b : Nat) (x y : Fin 28) :
    Nat.testBit (forcingMask b x) y.val = true ↔
      Nat.testBit b x.val = true ∧ outsideNeighbors b x = [y] := by
  unfold forcingMask
  by_cases hx : Nat.testBit b x.val = true
  · simp only [hx, ↓reduceIte, true_and]
    cases h : outsideNeighbors b x with
    | nil => simp
    | cons z zs =>
      cases zs with
      | nil =>
        rw [witnessSingletonMask_spec]
        simp only [decide_eq_true_eq, List.cons.injEq, and_true]
        exact eq_comm
      | cons w ws => simp
  · simp [hx]

private lemma testBit_orMasks (ms : List Nat) (i : Nat) :
    Nat.testBit (orMasks ms) i = true ↔
      ∃ m ∈ ms, Nat.testBit m i = true := by
  induction ms with
  | nil => simp [orMasks]
  | cons m ms ih => simp [orMasks, Nat.testBit_or, ih]

private lemma testBit_forceAddMask_iff (b : Nat) (y : Fin 28) :
    Nat.testBit (forceAddMask b) y.val = true ↔
      ∃ x : Fin 28, Nat.testBit (forcingMask b x) y.val = true := by
  simp [forceAddMask, testBit_orMasks]

private lemma mem_maskFinset_iff (b : Nat) (y : Fin 28) :
    y ∈ maskFinset b ↔ Nat.testBit b y.val = true := by
  simp [maskFinset]

private lemma not_mem_maskFinset_iff (b : Nat) (y : Fin 28) :
    y ∉ maskFinset b ↔ Nat.testBit b y.val = false := by
  simp [maskFinset]

private lemma isForceable_maskFinset_iff (b : Nat) (y : Fin 28) :
    IsForceable witnessGraph (maskFinset b) y ↔
      Nat.testBit b y.val = false ∧
        ∃ x : Fin 28, Nat.testBit b x.val = true ∧ witnessGraph.Adj x y ∧
          ∀ z, witnessGraph.Adj x z → Nat.testBit b z.val = false → z = y := by
  unfold IsForceable
  constructor
  · rintro ⟨hy, x, hx, hxy, huniq⟩
    refine ⟨(not_mem_maskFinset_iff b y).mp hy, x,
      (mem_maskFinset_iff b x).mp hx, hxy, ?_⟩
    intro z hz hzb
    exact huniq z hz ((not_mem_maskFinset_iff b z).mpr hzb)
  · rintro ⟨hy, x, hx, hxy, huniq⟩
    refine ⟨(not_mem_maskFinset_iff b y).mpr hy, x,
      (mem_maskFinset_iff b x).mpr hx, hxy, ?_⟩
    intro z hz hzb
    exact huniq z hz ((not_mem_maskFinset_iff b z).mp hzb)

private lemma testBit_forceAddMask_iff_isForceable (b : Nat) (y : Fin 28) :
    Nat.testBit (forceAddMask b) y.val = true ↔
      IsForceable witnessGraph (maskFinset b) y := by
  rw [testBit_forceAddMask_iff]
  simp only [testBit_forcingMask_iff]
  rw [isForceable_maskFinset_iff]
  constructor
  · rintro ⟨x, hx, hlist⟩
    rw [outsideNeighbors_eq_singleton_iff] at hlist
    exact ⟨hlist.2.1, x, hx, hlist.1, hlist.2.2⟩
  · rintro ⟨hyb, x, hx, hxy, huniq⟩
    refine ⟨x, hx, ?_⟩
    rw [outsideNeighbors_eq_singleton_iff]
    exact ⟨hxy, hyb, huniq⟩

private lemma maskFinset_forceMask (b : Nat) :
    maskFinset (forceMask b) = forceStep witnessGraph (maskFinset b) := by
  ext y
  rw [mem_forceStep_iff]
  have hleft : y ∈ maskFinset (forceMask b) ↔
      Nat.testBit (forceMask b) y.val = true := by
    simp [maskFinset]
  have hright : y ∈ maskFinset b ↔ Nat.testBit b y.val = true := by
    simp [maskFinset]
  rw [hleft, hright]
  unfold forceMask
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_forceAddMask_iff_isForceable]

private lemma forceIter_eq_iterate (n b : Nat) :
    forceIter n b = (forceMask)^[n] b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [forceIter]
    by_cases h : forceMask b = b
    · simp only [h, ↓reduceIte]
      have hfixed : ∀ k, (forceMask)^[k] b = b := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk, h]
      exact (hfixed (n + 1)).symm
    · simp only [h, ↓reduceIte]
      exact (ih (forceMask b)).trans
        (Function.iterate_succ_apply forceMask n b).symm

private lemma maskFinset_iterate_forceMask (n : Nat) (b : Nat) :
    maskFinset ((forceMask)^[n] b) =
      (forceStep witnessGraph)^[n] (maskFinset b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [maskFinset_forceMask, ih]

private lemma mem_closedNeighborhood_pair_iff (a b y : Fin 28) :
    y ∈ closedNeighborhood witnessGraph ({a, b} : Finset (Fin 28)) ↔
      (y = a ∨ witnessGraph.Adj a y) ∨
        (y = b ∨ witnessGraph.Adj b y) := by
  simp only [closedNeighborhood, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hy | ⟨u, hu, huy⟩)
    · rcases hy with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · rcases hu with rfl | rfl
      · exact Or.inl (Or.inr huy)
      · exact Or.inr (Or.inr huy)
  · rintro ((rfl | h) | (rfl | h))
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr ⟨a, Or.inl rfl, h⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨b, Or.inr rfl, h⟩

private lemma maskFinset_closedPair (a b : Fin 28) :
    maskFinset (witnessClosedMask a ||| witnessClosedMask b) =
      closedNeighborhood witnessGraph ({a, b} : Finset (Fin 28)) := by
  ext y
  simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Nat.testBit_or, witnessClosedMask_spec, witnessClosedMask_spec,
    mem_closedNeighborhood_pair_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]

private lemma maskFinset_pairObsMask (a b : Fin 28) :
    maskFinset (witnessPairObsMask a b) =
      obs witnessGraph ({a, b} : Finset (Fin 28)) := by
  unfold witnessPairObsMask obs
  rw [Fintype.card_fin, forceIter_eq_iterate, maskFinset_iterate_forceMask,
    maskFinset_closedPair]

private lemma witnessPairBoundBool_true : witnessPairBoundBool = true := by
  decide

private lemma maskCard_pair_le_of_lt {a b : Fin 28} (h : a.val < b.val) :
    maskCard 28 (witnessPairObsMask a b) ≤ 22 := by
  have hall : ∀ x ∈ List.finRange 28,
      (List.finRange 28).all (fun y =>
        if x.val < y.val then
          decide (maskCard 28 (witnessPairObsMask x y) ≤ 22)
        else true) = true := by
    have hbound := witnessPairBoundBool_true
    unfold witnessPairBoundBool at hbound
    exact List.all_eq_true.mp hbound
  have hrow := List.all_eq_true.mp (hall a (by simp)) b (by simp)
  simp only [h, ↓reduceIte] at hrow
  exact of_decide_eq_true hrow

private lemma maskCard_pair_le (a b : Fin 28) (hab : a ≠ b) :
    maskCard 28 (witnessPairObsMask a b) ≤ 22 := by
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact maskCard_pair_le_of_lt hlt
  · exact (hab (Fin.ext heq)).elim
  · have hs : witnessPairObsMask b a = witnessPairObsMask a b := by
      unfold witnessPairObsMask
      rw [Nat.or_comm (witnessClosedMask b) (witnessClosedMask a)]
    rw [← hs]
    exact maskCard_pair_le_of_lt hgt

private lemma witness_pair_obs_card_le (a b : Fin 28) (hab : a ≠ b) :
    (obs witnessGraph ({a, b} : Finset (Fin 28))).card ≤ 22 := by
  rw [← maskFinset_pairObsMask a b, card_maskFinset]
  exact maskCard_pair_le a b hab

/-- The maximum observation cardinality for two sensors is 22. -/
theorem premise1_maxObs_two_eq :
    maxObs witnessGraph 2 = 22 := by
  unfold maxObs
  have hcard : 2 ≤ Fintype.card (Fin 28) := by decide
  simp only [hcard, ↓reduceIte]
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rcases Finset.card_eq_two.mp hS.2 with ⟨a, b, hab, rfl⟩
    exact witness_pair_obs_card_le a b hab
  · have hmem : ({0, 1} : Finset (Fin 28)) ∈
        Finset.powersetCard 2 (Finset.univ : Finset (Fin 28)) := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      decide
    calc
      22 = (obs witnessGraph ({0, 1} : Finset (Fin 28))).card :=
        premise1_obs_hub_left_card.symm
      _ ≤ (Finset.powersetCard 2 (Finset.univ : Finset (Fin 28))).sup
            (fun S : Finset (Fin 28) => (obs witnessGraph S).card) :=
        Finset.le_sup
          (f := fun S : Finset (Fin 28) => (obs witnessGraph S).card) hmem

/-- The set `{13,14,16,17}` is a fort in the witness graph. -/
theorem premise1_rectangle_fort :
    IsFort witnessGraph ({13, 14, 16, 17} : Finset (Fin 28)) := by
  decide

private def fortMaskBool (m : Nat) : Bool :=
  (List.finRange 28).all fun v =>
    if Nat.testBit m v.val then true
    else decide (maskCard 28 (witnessOpenMask v &&& m) ≠ 1)

private def noSingletonFortBool : Bool :=
  (List.finRange 28).all fun a =>
    !fortMaskBool (1 <<< a.val)

private def noPairFortBool : Bool :=
  (List.finRange 28).all fun a =>
    (List.finRange 28).all fun b =>
      !fortMaskBool (1 <<< a.val ||| (1 <<< b.val))

private def exactlyOneTripleBool (x y z : Bool) : Bool :=
  (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

private def tripleRowBool (a b c : Fin 28) (p : Fin 28 × Nat) : Bool :=
  if p.1 = a ∨ p.1 = b ∨ p.1 = c then true
  else
    !exactlyOneTripleBool
      (Nat.testBit p.2 a.val)
      (Nat.testBit p.2 b.val)
      (Nat.testBit p.2 c.val)

private def noTripleFortBool : Bool :=
  let rows := (List.finRange 28).map
    (fun v : Fin 28 => (v, witnessOpenMask v))
  (List.finRange 28).all fun a =>
    (List.finRange 28).all fun b =>
      if a.val < b.val then
        (List.finRange 28).all fun c =>
          if b.val < c.val then
            !(rows.all (tripleRowBool a b c))
          else true
      else true

private lemma noSingletonFortBool_true : noSingletonFortBool = true := by
  decide

private lemma noPairFortBool_true : noPairFortBool = true := by
  decide

private lemma noTripleFortBool_true : noTripleFortBool = true := by
  decide

private lemma filter_maskFinset_adj (m : Nat) (v : Fin 28) :
    (maskFinset m).filter (fun u => witnessGraph.Adj v u) =
      maskFinset (witnessOpenMask v &&& m) := by
  ext u
  simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_and, Bool.and_eq_true, witnessOpenMask_spec, decide_eq_true_eq,
    and_comm]

private lemma fortMaskBool_true_of_isFort {m : Nat}
    (hF : IsFort witnessGraph (maskFinset m)) :
    fortMaskBool m = true := by
  unfold fortMaskBool
  rw [List.all_eq_true]
  intro v _
  by_cases hvm : v ∈ maskFinset m
  · have hbit : Nat.testBit m v.val = true :=
      (mem_maskFinset_iff m v).mp hvm
    simp [hbit]
  · have hbit : Nat.testBit m v.val = false :=
      (not_mem_maskFinset_iff m v).mp hvm
    have hcard := hF.2 v hvm
    rw [filter_maskFinset_adj, card_maskFinset] at hcard
    simp [hbit, hcard]

private lemma refute_of_fortMaskBool_false {F : Finset (Fin 28)} {m : Nat}
    (hm : F = maskFinset m) (hbool : fortMaskBool m = false)
    (hF : IsFort witnessGraph F) : False := by
  rw [hm] at hF
  have htrue := fortMaskBool_true_of_isFort hF
  rw [hbool] at htrue
  cases htrue

private lemma maskFinset_singleton (a : Fin 28) :
    maskFinset (1 <<< a.val) = ({a} : Finset (Fin 28)) := by
  ext y
  simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    witnessSingletonMask_spec, decide_eq_true_eq, Finset.mem_singleton]

private lemma maskFinset_pair (a b : Fin 28) :
    maskFinset (1 <<< a.val ||| (1 <<< b.val)) =
      ({a, b} : Finset (Fin 28)) := by
  ext y
  simp only [maskFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.testBit_or, Bool.or_eq_true, witnessSingletonMask_spec, decide_eq_true_eq,
    Finset.mem_insert, Finset.mem_singleton]

private lemma exactlyOneTripleBool_cases {x y z : Bool}
    (h : exactlyOneTripleBool x y z = true) :
    (x = true ∧ y = false ∧ z = false) ∨
      (x = false ∧ y = true ∧ z = false) ∨
      (x = false ∧ y = false ∧ z = true) := by
  cases x <;> cases y <;> cases z <;>
    simp [exactlyOneTripleBool] at h ⊢

private lemma card_filter_triple_eq_one_of_exactlyOne
    {a b c v : Fin 28}
    (h : exactlyOneTripleBool
      (Nat.testBit (witnessOpenMask v) a.val)
      (Nat.testBit (witnessOpenMask v) b.val)
      (Nat.testBit (witnessOpenMask v) c.val) = true) :
    (({a, b, c} : Finset (Fin 28)).filter
      (fun u => witnessGraph.Adj v u)).card = 1 := by
  rcases exactlyOneTripleBool_cases h with h | h | h
  · have h' :
        witnessGraph.Adj v a ∧
          ¬ witnessGraph.Adj v b ∧ ¬ witnessGraph.Adj v c := by
      simpa only [witnessOpenMask_spec, decide_eq_true_eq,
        decide_eq_false_iff_not] using h
    have hfilter :
        ({a, b, c} : Finset (Fin 28)).filter
          (fun u => witnessGraph.Adj v u) = {a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [hfilter, Finset.card_singleton]
  · have h' :
        ¬ witnessGraph.Adj v a ∧
          witnessGraph.Adj v b ∧ ¬ witnessGraph.Adj v c := by
      simpa only [witnessOpenMask_spec, decide_eq_true_eq,
        decide_eq_false_iff_not] using h
    have hfilter :
        ({a, b, c} : Finset (Fin 28)).filter
          (fun u => witnessGraph.Adj v u) = {b} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [hfilter, Finset.card_singleton]
  · have h' :
        ¬ witnessGraph.Adj v a ∧
          ¬ witnessGraph.Adj v b ∧ witnessGraph.Adj v c := by
      simpa only [witnessOpenMask_spec, decide_eq_true_eq,
        decide_eq_false_iff_not] using h
    have hfilter :
        ({a, b, c} : Finset (Fin 28)).filter
          (fun u => witnessGraph.Adj v u) = {c} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [hfilter, Finset.card_singleton]

private lemma tripleRows_true_of_isFort {a b c : Fin 28}
    (hF : IsFort witnessGraph ({a, b, c} : Finset (Fin 28))) :
    ((List.finRange 28).map
      (fun v : Fin 28 => (v, witnessOpenMask v))).all
        (tripleRowBool a b c) = true := by
  rw [List.all_eq_true]
  intro p hp
  rcases List.mem_map.mp hp with ⟨v, _, rfl⟩
  by_cases hv : v = a ∨ v = b ∨ v = c
  · simp [tripleRowBool, hv]
  · have hv' : v ∉ ({a, b, c} : Finset (Fin 28)) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
    have hnot :
        exactlyOneTripleBool
          (Nat.testBit (witnessOpenMask v) a.val)
          (Nat.testBit (witnessOpenMask v) b.val)
          (Nat.testBit (witnessOpenMask v) c.val) = false := by
      cases h :
        exactlyOneTripleBool
          (Nat.testBit (witnessOpenMask v) a.val)
          (Nat.testBit (witnessOpenMask v) b.val)
          (Nat.testBit (witnessOpenMask v) c.val) with
      | false => rfl
      | true =>
        have hcard := card_filter_triple_eq_one_of_exactlyOne h
        exact (hF.2 v hv' hcard).elim
    simp [tripleRowBool, hv, hnot]

private lemma exists_sorted_three {F : Finset (Fin 28)} (h : F.card = 3) :
    ∃ a b c : Fin 28,
      a.val < b.val ∧ b.val < c.val ∧ F = ({a, b, c} : Finset (Fin 28)) := by
  rcases Finset.card_eq_three.mp h with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  rcases lt_trichotomy x.val y.val with hxy' | hxy_eq | hyx'
  · rcases lt_trichotomy y.val z.val with hyz' | hyz_eq | hzy'
    · exact ⟨x, y, z, hxy', hyz', rfl⟩
    · exact (hyz (Fin.ext hyz_eq)).elim
    · rcases lt_trichotomy x.val z.val with hxz' | hxz_eq | hzx'
      · exact ⟨x, z, y, hxz', hzy', by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          grind⟩
      · exact (hxz (Fin.ext hxz_eq)).elim
      · exact ⟨z, x, y, hzx', hxy', by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          grind⟩
  · exact (hxy (Fin.ext hxy_eq)).elim
  · rcases lt_trichotomy y.val z.val with hyz' | hyz_eq | hzy'
    · rcases lt_trichotomy x.val z.val with hxz' | hxz_eq | hzx'
      · exact ⟨y, x, z, hyx', hxz', by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          grind⟩
      · exact (hxz (Fin.ext hxz_eq)).elim
      · exact ⟨y, z, x, hyz', hzx', by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton]
          grind⟩
    · exact (hyz (Fin.ext hyz_eq)).elim
    · exact ⟨z, y, x, hzy', hyx', by
        ext w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        grind⟩

/-- The witness graph has no fort of cardinality at most three. -/
theorem premise1_no_fort_card_le_three :
    ∀ F : Finset (Fin 28), IsFort witnessGraph F → F.card ≤ 3 → False := by
  intro F hF hcard
  have hpos : 0 < F.card := Finset.card_pos.mpr hF.1
  have hcases : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
    have hbool : fortMaskBool (1 <<< a.val) = false := by
      have hs := noSingletonFortBool_true
      unfold noSingletonFortBool at hs
      have hall := List.all_eq_true.mp hs
      simpa using hall a (by simp)
    exact refute_of_fortMaskBool_false (maskFinset_singleton a).symm hbool hF
  · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hbool : fortMaskBool (1 <<< a.val ||| (1 <<< b.val)) = false := by
      have hs := noPairFortBool_true
      unfold noPairFortBool at hs
      have hall := List.all_eq_true.mp hs
      have hrow := List.all_eq_true.mp (hall a (by simp)) b (by simp)
      simpa using hrow
    exact refute_of_fortMaskBool_false (maskFinset_pair a b).symm hbool hF
  · rcases exists_sorted_three h3 with ⟨a, b, c, hab, hbc, rfl⟩
    have hs := noTripleFortBool_true
    simp only [noTripleFortBool] at hs
    have hrowA := List.all_eq_true.mp hs a (by simp)
    have hrowB := List.all_eq_true.mp hrowA b (by simp)
    simp only [hab, ↓reduceIte] at hrowB
    have hrowC := List.all_eq_true.mp hrowB c (by simp)
    simp only [hbc, ↓reduceIte] at hrowC
    have hfalse :
        ((List.finRange 28).map
          (fun v : Fin 28 => (v, witnessOpenMask v))).all
            (tripleRowBool a b c) = false := by
      simpa using hrowC
    have htrue := tripleRows_true_of_isFort hF
    rw [htrue] at hfalse
    cases hfalse

private lemma lem_11_fortFamily_nonempty :
    (Finset.univ.filter (fun F : Finset (Fin 28) => IsFort witnessGraph F)).Nonempty := by
  refine ⟨{13, 14, 16, 17}, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, premise1_rectangle_fort⟩

private lemma lem_11_four_le_card_of_isFort {F : Finset (Fin 28)}
    (hF : IsFort witnessGraph F) : 4 ≤ F.card := by
  by_contra hlt
  exact premise1_no_fort_card_le_three F hF (by omega)

private lemma lem_11_fortFamily_inf'_eq_four
    (h : (Finset.univ.filter
      (fun F : Finset (Fin 28) => IsFort witnessGraph F)).Nonempty) :
    (Finset.univ.filter
      (fun F : Finset (Fin 28) => IsFort witnessGraph F)).inf' h Finset.card = 4 := by
  apply le_antisymm
  · have hmem :
        ({13, 14, 16, 17} : Finset (Fin 28)) ∈
          Finset.univ.filter (fun F : Finset (Fin 28) => IsFort witnessGraph F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, premise1_rectangle_fort⟩
    have hle :
        (Finset.univ.filter
          (fun F : Finset (Fin 28) => IsFort witnessGraph F)).inf' h Finset.card ≤
          ({13, 14, 16, 17} : Finset (Fin 28)).card := by
      apply Finset.inf'_le
      exact hmem
    exact hle.trans_eq (by decide)
  · apply Finset.le_inf'
    intro F hF
    exact lem_11_four_le_card_of_isFort (Finset.mem_filter.mp hF).2

/-- The minimum fort size of the witness graph is four. -/
theorem premise1_minimum_fort_eq_four :
    minFort witnessGraph = some 4 := by
  unfold minFort
  dsimp only
  split_ifs with h
  · exact congrArg some (lem_11_fortFamily_inf'_eq_four h)
  · exact (h lem_11_fortFamily_nonempty).elim

private lemma closedNeighborhood_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (h : S ⊆ T) :
    closedNeighborhood G S ⊆ closedNeighborhood G T := by
  intro v hv
  simp only [closedNeighborhood, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hv ⊢
  rcases hv with hv | ⟨u, hu, huv⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨u, h hu, huv⟩

private lemma obs_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Finset V} (h : S ⊆ T) :
    obs G S ⊆ obs G T := by
  unfold obs
  exact iterate_forceStep_mono G (closedNeighborhood_mono G h) _

private lemma witness_exists_two_superset {S : Finset (Fin 28)}
    (hS : S.card ≤ 2) :
    ∃ T : Finset (Fin 28), S ⊆ T ∧ T.card = 2 := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · refine ⟨{0, 1}, ?_, by decide⟩
    rw [Finset.card_eq_zero.mp h0]
    exact Finset.empty_subset _
  · rcases Finset.card_eq_one.mp h1 with ⟨v, rfl⟩
    by_cases hv : v = 0
    · subst hv
      refine ⟨{0, 1}, ?_, by decide⟩
      simp
    · refine ⟨{v, 0}, ?_, ?_⟩
      · simp
      · rw [Finset.card_pair]
        exact hv
  · exact ⟨S, Finset.Subset.rfl, h2⟩

private lemma witness_powerDominating_card_ge_three {S : Finset (Fin 28)}
    (hS : IsPowerDominating witnessGraph S) :
    3 ≤ S.card := by
  by_contra hlt
  rcases witness_exists_two_superset (by omega : S.card ≤ 2) with
    ⟨T, hST, hTcard⟩
  have huniv : (Finset.univ : Finset (Fin 28)) ⊆ obs witnessGraph T := by
    rw [← hS]
    exact obs_mono witnessGraph hST
  have hobsT : obs witnessGraph T = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (Finset.card_le_card huniv)
  have hmem : T ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin 28)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩
  have hle : (obs witnessGraph T).card ≤ 22 := by
    rw [← premise1_maxObs_two_eq]
    unfold maxObs
    have hcard : 2 ≤ Fintype.card (Fin 28) := by decide
    simp only [hcard, ↓reduceIte]
    exact Finset.le_sup (f := fun U : Finset (Fin 28) =>
      (obs witnessGraph U).card) hmem
  have hcard : (obs witnessGraph T).card = 28 := by
    rw [hobsT]
    decide
  omega

private lemma witness_powerDomFamily_nonempty :
    (Finset.univ.filter
      (fun S : Finset (Fin 28) => IsPowerDominating witnessGraph S)).Nonempty := by
  refine ⟨{1, 2, 3}, ?_⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, premise1_left_triple_power_dominates⟩

/-- The power domination number of the witness graph is three. -/
theorem premise1_gammaP_eq_three :
    gammaP witnessGraph = some 3 := by
  simp only [gammaP, witness_powerDomFamily_nonempty, ↓reduceDIte]
  apply congrArg some
  apply le_antisymm
  · have hmem :
        ({1, 2, 3} : Finset (Fin 28)) ∈
          Finset.univ.filter
            (fun S : Finset (Fin 28) => IsPowerDominating witnessGraph S) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, premise1_left_triple_power_dominates⟩
    have hle :
        (Finset.univ.filter
          (fun S : Finset (Fin 28) => IsPowerDominating witnessGraph S)).inf'
            witness_powerDomFamily_nonempty Finset.card ≤
          ({1, 2, 3} : Finset (Fin 28)).card := by
      apply Finset.inf'_le
      exact hmem
    exact hle.trans_eq (by decide)
  · apply Finset.le_inf'
    intro S hS
    exact witness_powerDominating_card_ge_three (Finset.mem_filter.mp hS).2

theorem premise1_marginal_two_eq_three :
    marginalObs witnessGraph 2 = 3 := by
  unfold marginalObs
  have hle : 1 ≤ 2 := by decide
  have hsub : 2 - 1 = 1 := rfl
  simp only [hle, hsub, ↓reduceIte]
  rw [premise1_maxObs_two_eq, premise1_maxObs_one_eq]

theorem premise1_counterexample : ¬ Claim := by
  intro hClaim
  obtain ⟨p, hp, hmargin⟩ := hClaim (Fin 28) witnessGraph
    ⟨4, premise1_minimum_fort_eq_four, by decide⟩
  rw [premise1_gammaP_eq_three] at hp
  injection hp with hp
  have htwo : 4 ≤ marginalObs witnessGraph 2 :=
    hmargin 2 (by decide) (by omega)
  rw [premise1_marginal_two_eq_three] at htwo
  omega

end Paper
