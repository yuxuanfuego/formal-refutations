module

public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Paper

/-- A loopless digraph on a vertex type `V`, represented by its arc relation. -/
structure Digraph (V : Type) where
  /-- The arc relation: `arc u v` means that `u → v` is an arc. -/
  arc : V → V → Prop
  /-- The digraph is loopless: no vertex has an arc to itself. -/
  loopless : ∀ v : V, ¬ arc v v

/-- A digraph is sink-free when every vertex has an out-neighbour. -/
def IsSinkFree {V : Type} (D : Digraph V) : Prop :=
  ∀ v : V, ∃ w : V, D.arc v w

/-- A set `Q` is independent when there is no arc in either direction between
any two distinct members of `Q`. -/
def IsIndependent {V : Type} (D : Digraph V) (Q : Finset V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ Q → ∀ ⦃v : V⦄, v ∈ Q → u ≠ v → ¬ D.arc u v ∧ ¬ D.arc v u

/-- `v` is reachable from `u` by a directed path of length at most two. -/
def ReachWithinTwo {V : Type} (D : Digraph V) (u v : V) : Prop :=
  u = v ∨ D.arc u v ∨ ∃ w : V, D.arc u w ∧ D.arc w v

/-- `Q` is a quasi-kernel when it is independent and every vertex is reachable
from some member of `Q` by a directed path of length at most two. -/
def IsQuasiKernel {V : Type} (D : Digraph V) (Q : Finset V) : Prop :=
  IsIndependent D Q ∧ ∀ v : V, ∃ q ∈ Q, ReachWithinTwo D q v

/-- The refuted Small Quasi-kernel Conjecture: every finite sink-free digraph has
a quasi-kernel `Q` with `2·|Q| ≤ |V|`. -/
def smallQuasiKernelClaim : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V), IsSinkFree D →
    ∃ Q : Finset V, IsQuasiKernel D Q ∧ 2 * Q.card ≤ Fintype.card V

/-- The arc relation of the five-vertex counterexample witness. -/
inductive witnessArc : Fin 5 → Fin 5 → Prop
  /-- The arc `0 → 1`. -/
  | zeroOne : witnessArc 0 1
  /-- The arc `1 → 0`. -/
  | oneZero : witnessArc 1 0
  /-- The arc `2 → 0`. -/
  | twoZero : witnessArc 2 0
  /-- The arc `3 → 0`. -/
  | threeZero : witnessArc 3 0
  /-- The arc `4 → 0`. -/
  | fourZero : witnessArc 4 0

/-- Every witness arc joins two distinct vertices. -/
theorem witnessArc_ne {u v : Fin 5} (h : witnessArc u v) : u ≠ v := by
  cases h <;> decide

/-- The verified five-vertex counterexample digraph with arcs `0→1`, `1→0`,
`2→0`, `3→0`, `4→0`. -/
def witnessDigraph : Digraph (Fin 5) where
  arc := witnessArc
  loopless := fun _ h => witnessArc_ne h rfl

/-- The verified quasi-kernel `{2, 3, 4}` of the witness digraph. -/
def witnessSet : Finset (Fin 5) := {2, 3, 4}

/-- The joint hypotheses of the refuted claim are satisfiable on a
non-degenerate instance. -/
theorem nonvacuity_witness :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V), IsSinkFree D := by
  refine ⟨Fin 2, inferInstance, ⟨fun u v => u ≠ v, fun _ h => h rfl⟩, ?_⟩
  intro v
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

theorem small_quasi_kernel_claim_iff :
    smallQuasiKernelClaim ↔
      ∀ (V : Type) [Fintype V] (D : Digraph V), IsSinkFree D →
        ∃ Q : Finset V, IsQuasiKernel D Q ∧ 2 * Q.card ≤ Fintype.card V := by
  rfl

theorem witness_digraph_arcs (u v : Fin 5) :
    witnessDigraph.arc u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) ∨
        (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 0) := by
  constructor
  · intro h
    change witnessArc u v at h
    cases h <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact witnessArc.zeroOne
    · exact witnessArc.oneZero
    · exact witnessArc.twoZero
    · exact witnessArc.threeZero
    · exact witnessArc.fourZero

/-- The five-vertex witness digraph is sink-free. -/
theorem witness_sink_free : IsSinkFree witnessDigraph := by
  intro v
  fin_cases v
  · exact ⟨1, witnessArc.zeroOne⟩
  · exact ⟨0, witnessArc.oneZero⟩
  · exact ⟨0, witnessArc.twoZero⟩
  · exact ⟨0, witnessArc.threeZero⟩
  · exact ⟨0, witnessArc.fourZero⟩

private lemma mem_witnessSet_iff {a : Fin 5} :
    a ∈ witnessSet ↔ a = 2 ∨ a = 3 ∨ a = 4 := by
  unfold witnessSet
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]

/-- The set `{2, 3, 4}` is an independent quasi-kernel of the witness digraph. -/
theorem witness_quasi_kernel : IsQuasiKernel witnessDigraph witnessSet := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv _
    rcases mem_witnessSet_iff.mp hu with rfl | rfl | rfl <;>
      rcases mem_witnessSet_iff.mp hv with rfl | rfl | rfl <;>
      simp only [witness_digraph_arcs] <;> decide
  · intro v
    fin_cases v
    · exact ⟨2, mem_witnessSet_iff.mpr (Or.inl rfl), Or.inr (Or.inl witnessArc.twoZero)⟩
    · exact ⟨2, mem_witnessSet_iff.mpr (Or.inl rfl),
        Or.inr (Or.inr ⟨0, witnessArc.twoZero, witnessArc.zeroOne⟩)⟩
    · exact ⟨2, mem_witnessSet_iff.mpr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨3, mem_witnessSet_iff.mpr (Or.inr (Or.inl rfl)), Or.inl rfl⟩
    · exact ⟨4, mem_witnessSet_iff.mpr (Or.inr (Or.inr rfl)), Or.inl rfl⟩

/-- No witness arc enters any of the vertices `2`, `3`, or `4`. -/
theorem witness_forced_vertices_have_no_incoming_arcs :
    (∀ u : Fin 5, ¬ witnessDigraph.arc u 2) ∧
      (∀ u : Fin 5, ¬ witnessDigraph.arc u 3) ∧
      (∀ u : Fin 5, ¬ witnessDigraph.arc u 4) := by
  refine ⟨fun u h => ?_, fun u h => ?_, fun u h => ?_⟩
  · rw [witness_digraph_arcs] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd h (by decide)
  · rw [witness_digraph_arcs] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd h (by decide)
  · rw [witness_digraph_arcs] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd h (by decide)

/-- A vertex with no incoming arc belongs to every quasi-kernel. -/
theorem quasi_kernel_contains_forced_vertex {V : Type} (D : Digraph V) (Q : Finset V)
    (hQ : IsQuasiKernel D Q) (v : V) (hv : ∀ u : V, ¬ D.arc u v) : v ∈ Q := by
  rcases hQ.2 v with ⟨q, hq, h | h | ⟨w, _, hw⟩⟩
  · subst h
    exact hq
  · exact absurd h (hv q)
  · exact absurd hw (hv w)

/-- Every quasi-kernel of the witness contains `2`, `3`, and `4`, and hence has
cardinality at least three. -/
theorem witness_quasi_kernel_contains_forced_vertices (Q : Finset (Fin 5))
    (hQ : IsQuasiKernel witnessDigraph Q) :
    2 ∈ Q ∧ 3 ∈ Q ∧ 4 ∈ Q ∧ 3 ≤ Q.card := by
  obtain ⟨hno2, hno3, hno4⟩ := witness_forced_vertices_have_no_incoming_arcs
  have h2 : 2 ∈ Q :=
    quasi_kernel_contains_forced_vertex witnessDigraph Q hQ 2 hno2
  have h3 : 3 ∈ Q :=
    quasi_kernel_contains_forced_vertex witnessDigraph Q hQ 3 hno3
  have h4 : 4 ∈ Q :=
    quasi_kernel_contains_forced_vertex witnessDigraph Q hQ 4 hno4
  refine ⟨h2, h3, h4, ?_⟩
  have hsub : witnessSet ⊆ Q := by
    intro a ha
    rw [mem_witnessSet_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h4
  have hcard : witnessSet.card = 3 := by decide
  calc
    3 = witnessSet.card := hcard.symm
    _ ≤ Q.card := Finset.card_le_card hsub

/-- No quasi-kernel of the five-vertex witness satisfies `2·|Q| ≤ 5`. -/
theorem witness_has_no_half_size_quasi_kernel (Q : Finset (Fin 5))
    (hQ : IsQuasiKernel witnessDigraph Q) :
    ¬ (2 * Q.card ≤ Fintype.card (Fin 5)) := by
  obtain ⟨_, _, _, hcard⟩ := witness_quasi_kernel_contains_forced_vertices Q hQ
  rw [Fintype.card_fin]
  omega

/-- The Small Quasi-kernel Conjecture is false under the stated definitions. -/
theorem small_quasi_kernel_conjecture_false : ¬ smallQuasiKernelClaim := by
  intro h
  obtain ⟨Q, hQ, hcard⟩ := h (Fin 5) witnessDigraph witness_sink_free
  exact witness_has_no_half_size_quasi_kernel Q hQ hcard

end Paper
