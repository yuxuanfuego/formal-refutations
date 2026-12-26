module

public import Paper.Main
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace GoogleVerbatim

/-- A digraph on a vertex type `V`, represented by its adjacency relation. -/
structure Digraph (V : Type) where
  /-- The adjacency relation: `Adj u v` means that `u → v` is an arc. -/
  Adj : V → V → Prop

namespace Digraph

/-- A digraph is loopless (irreflexive) if no vertex has a self-loop. -/
def IsLoopless {V : Type} (D : Digraph V) : Prop :=
  ∀ v : V, ¬ D.Adj v v

/-- A vertex is a sink if it has no outgoing arc. -/
def IsSink {V : Type} (D : Digraph V) (v : V) : Prop :=
  ∀ w : V, ¬ D.Adj v w

/-- A digraph is sink-free if no vertex is a sink. -/
def IsSinkFree {V : Type} (D : Digraph V) : Prop :=
  ∀ v : V, ¬ D.IsSink v

/-- A set is independent if no directed arc joins two of its vertices, including
self-loops. -/
def IsIndepSet {V : Type} (D : Digraph V) (I : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ I → ∀ ⦃v : V⦄, v ∈ I → ¬ D.Adj u v

/-- A set is stable if no directed arc has both endpoints in the set. -/
def IsStableSet {V : Type} (D : Digraph V) (X : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ X → ∀ ⦃v : V⦄, v ∈ X → ¬ D.Adj u v

/-- `X` two-step covers `Y` if every vertex of `Y` belongs to `X`, has an
in-neighbour in `X`, or is reached from `X` by two directed arcs. -/
def StepCoversTwo {V : Type} (D : Digraph V) (X Y : Set V) : Prop :=
  ∀ y ∈ Y, y ∈ X ∨ (∃ x ∈ X, D.Adj x y) ∨
    ∃ x ∈ X, ∃ w : V, D.Adj x w ∧ D.Adj w y

/-- Definitional characterization of two-step covering. -/
theorem stepCovers_two_iff {V : Type} {D : Digraph V} {X Y : Set V} :
    D.StepCoversTwo X Y ↔
      ∀ y ∈ Y, y ∈ X ∨ (∃ x ∈ X, D.Adj x y) ∨
        ∃ x ∈ X, ∃ w : V, D.Adj x w ∧ D.Adj w y :=
  Iff.rfl

/-- `K` is a two-step kernel if it is stable and two-step covers the whole
vertex set. -/
def IsStepKernelTwo {V : Type} (D : Digraph V) (K : Set V) : Prop :=
  D.IsStableSet K ∧ D.StepCoversTwo K Set.univ

/-- Definitional characterization of a two-step kernel. -/
theorem is_step_kernel_two_iff {V : Type} (D : Digraph V) (K : Set V) :
    D.IsStepKernelTwo K ↔ D.IsStableSet K ∧ D.StepCoversTwo K Set.univ :=
  Iff.rfl

/-- The upstream independent-set and stable-set predicates are definitionally
equivalent. -/
theorem is_indep_set_iff_is_stable_set {V : Type} (D : Digraph V) (X : Set V) :
    D.IsIndepSet X ↔ D.IsStableSet X :=
  Iff.rfl

/-- Forget the bundled looplessness proof when passing a local digraph to the
upstream adjacency-based representation. -/
def ofPaper {V : Type} (D : Paper.Digraph V) : Digraph V where
  Adj := D.arc

/-- The loopless predicate agrees definitionally with the looplessness field of
a local digraph. -/
theorem paper_is_loopless_iff {V : Type} (D : Paper.Digraph V) :
    (ofPaper D).IsLoopless ↔ ∀ v : V, ¬ D.arc v v :=
  Iff.rfl

/-- Local sink-freeness is equivalent to upstream sink-freeness. -/
theorem paper_is_sink_free_iff {V : Type} (D : Paper.Digraph V) :
    Paper.IsSinkFree D ↔ (ofPaper D).IsSinkFree := by
  constructor
  · intro h v hs
    obtain ⟨w, hw⟩ := h v
    exact hs w hw
  · intro h v
    by_contra hv
    exact h v fun w hw => hv ⟨w, hw⟩

/-- Local finset independence is equivalent to upstream set stability for the
associated loopless digraph. -/
theorem paper_is_independent_iff_is_stable_set {V : Type} (D : Paper.Digraph V)
    (Q : Finset V) :
    Paper.IsIndependent D Q ↔ (ofPaper D).IsStableSet (Q : Set V) := by
  constructor
  · intro h u hu v hv
    by_cases huv : u = v
    · subst huv
      exact D.loopless u
    · exact (h (Finset.mem_coe.mp hu) (Finset.mem_coe.mp hv) huv).1
  · intro h u hu v hv _
    exact ⟨h hu hv, h hv hu⟩

/-- Local finset independence is equivalent to the upstream independent-set
predicate for the associated loopless digraph. -/
theorem paper_is_independent_iff_is_indep_set {V : Type} (D : Paper.Digraph V)
    (Q : Finset V) :
    Paper.IsIndependent D Q ↔ (ofPaper D).IsIndepSet (Q : Set V) :=
  (paper_is_independent_iff_is_stable_set D Q).trans
    (is_indep_set_iff_is_stable_set (ofPaper D) (Q : Set V)).symm

/-- Local quasi-kernels are exactly upstream two-step kernels of the associated
loopless digraph. -/
theorem paper_is_quasi_kernel_iff {V : Type} (D : Paper.Digraph V) (Q : Finset V) :
    Paper.IsQuasiKernel D Q ↔ (ofPaper D).IsStepKernelTwo (Q : Set V) := by
  constructor
  · rintro ⟨hind, hcover⟩
    refine ⟨(paper_is_independent_iff_is_stable_set D Q).mp hind, ?_⟩
    intro y _
    obtain ⟨q, hq, hreach⟩ := hcover y
    rcases hreach with rfl | hqy | ⟨w, hqw, hwy⟩
    · exact Or.inl (Finset.mem_coe.mpr hq)
    · exact Or.inr (Or.inl ⟨q, Finset.mem_coe.mpr hq, hqy⟩)
    · exact Or.inr (Or.inr ⟨q, Finset.mem_coe.mpr hq, w, hqw, hwy⟩)
  · rintro ⟨hstable, hcover⟩
    refine ⟨(paper_is_independent_iff_is_stable_set D Q).mpr hstable, ?_⟩
    intro v
    rcases hcover v (Set.mem_univ v) with hv | ⟨q, hq, hqv⟩ | ⟨q, hq, w, hqw, hwv⟩
    · exact ⟨v, Finset.mem_coe.mp hv, Or.inl rfl⟩
    · exact ⟨q, Finset.mem_coe.mp hq, Or.inr (Or.inl hqv)⟩
    · exact ⟨q, Finset.mem_coe.mp hq, Or.inr (Or.inr ⟨w, hqw, hwv⟩)⟩
open Classical in
/-- Upstream two-step kernels on sets are exactly local quasi-kernels after
passing to the finite ambient vertex type. -/
theorem paper_is_step_kernel_two_iff_to_finset {V : Type} [Fintype V]
    (D : Paper.Digraph V) (Q : Set V) :
    (ofPaper D).IsStepKernelTwo Q ↔ Paper.IsQuasiKernel D Q.toFinset := by
  simpa only [Set.coe_toFinset] using
    (paper_is_quasi_kernel_iff D Q.toFinset).symm

end Digraph

/-- The five-vertex local counterexample, viewed as an upstream digraph. -/
def witnessDigraph : Digraph (Fin 5) :=
  Digraph.ofPaper Paper.witnessDigraph

/-- The five-vertex upstream witness is loopless. -/
theorem witness_digraph_is_loopless : witnessDigraph.IsLoopless :=
  Paper.witnessDigraph.loopless
/-- The five-vertex upstream witness is sink-free. -/
theorem witness_digraph_is_sink_free : witnessDigraph.IsSinkFree :=
  (Digraph.paper_is_sink_free_iff Paper.witnessDigraph).mp
    Paper.witness_sink_free

/-- The joint looplessness and sink-freeness hypotheses are satisfied by the
five-vertex witness. -/
theorem witness_nonvacuity :
    ∃ D : Digraph (Fin 5), D.IsLoopless ∧ D.IsSinkFree :=
  ⟨witnessDigraph, witness_digraph_is_loopless, witness_digraph_is_sink_free⟩
/-- The outgoing small quasi-kernel assertion with the `n / 2` real-valued
cardinality bound is false, already on the five-vertex local witness. -/
theorem google_not_outgoing_smallQuasiKernel_of_isSinkFree_loopless :
    ¬ ∀ (n : ℕ) (D : GoogleVerbatim.Digraph (Fin n)), D.IsLoopless → D.IsSinkFree →
      ∃ Q : Set (Fin n), D.IsStepKernelTwo Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2 := by
  classical
  intro hall
  obtain ⟨Q, hQ, hQcard⟩ :=
    hall 5 witnessDigraph witness_digraph_is_loopless witness_digraph_is_sink_free
  have hQf : Paper.IsQuasiKernel Paper.witnessDigraph Q.toFinset :=
    (Digraph.paper_is_step_kernel_two_iff_to_finset Paper.witnessDigraph Q).mp hQ
  have hncard : Q.ncard = Q.toFinset.card := Set.ncard_eq_toFinset_card' Q
  have hcardReal : (2 : ℝ) * (Q.toFinset.card : ℝ) ≤ (5 : ℝ) := by
    rw [← hncard]
    linarith
  have hcardNat : 2 * Q.toFinset.card ≤ 5 := by
    exact_mod_cast hcardReal
  exact Paper.witness_has_no_half_size_quasi_kernel Q.toFinset hQf
    (by simpa only [Fintype.card_fin] using hcardNat)

end GoogleVerbatim
