module

public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Card

@[expose] public section

namespace Paper

/-- A loopless digraph on a vertex type `V`, represented by its arc relation. -/
structure Digraph (V : Type) where
  /-- `Adj u v` holds when the digraph has an arc `u → v`. -/
  Adj : V → V → Prop
  /-- The digraph has no loops. -/
  loopless : ∀ v : V, ¬ Adj v v

/-- A digraph is sink-free when every vertex has at least one out-neighbour. -/
def Digraph.SinkFree {V : Type} (D : Digraph V) : Prop :=
  ∀ v : V, ∃ w : V, D.Adj v w

/-- A set of vertices is independent when no arc joins two distinct members of it,
in either direction. -/
def Digraph.Independent {V : Type} (D : Digraph V) (Q : Finset V) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬ D.Adj u v ∧ ¬ D.Adj v u

/-- `ReachWithin2 q v` holds when `v` is reachable from `q` by a directed path of
length at most `2` (length `0` is allowed, so `q` reaches itself). -/
def Digraph.ReachWithin2 {V : Type} (D : Digraph V) (q v : V) : Prop :=
  q = v ∨ D.Adj q v ∨ ∃ w : V, D.Adj q w ∧ D.Adj w v

/-- A quasi-kernel is an independent set from which every vertex is reachable by a
directed path of length at most `2`. -/
def Digraph.IsQuasiKernel {V : Type} (D : Digraph V) (Q : Finset V) : Prop :=
  D.Independent Q ∧ ∀ v : V, ∃ q ∈ Q, D.ReachWithin2 q v

/-- The arc relation of the five-vertex witness digraph on `Fin 5`, whose arcs are
`0 → 1`, `1 → 0`, `2 → 0`, `3 → 0` and `4 → 0`. -/
inductive WitnessArc : Fin 5 → Fin 5 → Prop where
  /-- The arc `0 → 1`. -/
  | a01 : WitnessArc 0 1
  /-- The arc `1 → 0`. -/
  | a10 : WitnessArc 1 0
  /-- The arc `2 → 0`. -/
  | a20 : WitnessArc 2 0
  /-- The arc `3 → 0`. -/
  | a30 : WitnessArc 3 0
  /-- The arc `4 → 0`. -/
  | a40 : WitnessArc 4 0

/-- Every witness arc joins two distinct vertices, so the witness relation is
irreflexive. -/
theorem witnessArc_ne {u v : Fin 5} (h : WitnessArc u v) : u ≠ v := by
  cases h <;> decide

/-- The Small Quasi-kernel Conjecture: every finite loopless sink-free digraph has a
quasi-kernel `Q` with `2·|Q| ≤ |V(D)|`. -/
def smallQuasiKernelClaim : Prop :=
  ∀ (V : Type) [Fintype V] (D : Digraph V), D.SinkFree →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V

/-- The concrete five-vertex loopless digraph with arcs `0 → 1`, `1 → 0`, `2 → 0`,
`3 → 0` and `4 → 0`. -/
def witnessDigraph : Digraph (Fin 5) where
  Adj := WitnessArc
  loopless _ h := witnessArc_ne h rfl

/-- The five-vertex witness digraph is sink-free: every vertex has an out-neighbour. -/
theorem witness_sink_free : witnessDigraph.SinkFree := by
  intro v
  fin_cases v
  · exact ⟨1, WitnessArc.a01⟩
  · exact ⟨0, WitnessArc.a10⟩
  · exact ⟨0, WitnessArc.a20⟩
  · exact ⟨0, WitnessArc.a30⟩
  · exact ⟨0, WitnessArc.a40⟩

/-- The set `{2, 3, 4}` is an independent quasi-kernel of the witness digraph. -/
theorem witness_quasi_kernel :
    witnessDigraph.IsQuasiKernel ({2, 3, 4} : Finset (Fin 5)) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl huv
      | constructor <;> intro h <;> cases h
  · intro v
    fin_cases v
    · exact ⟨2, by simp, Or.inr (Or.inl WitnessArc.a20)⟩
    · exact ⟨2, by simp, Or.inr (Or.inr ⟨0, WitnessArc.a20, WitnessArc.a01⟩)⟩
    · exact ⟨2, by simp, Or.inl rfl⟩
    · exact ⟨3, by simp, Or.inl rfl⟩
    · exact ⟨4, by simp, Or.inl rfl⟩

/-- No witness arc enters any of the vertices `2`, `3` or `4`. -/
theorem witness_forced_vertices_have_no_incoming_arcs :
    (∀ u : Fin 5, ¬ witnessDigraph.Adj u 2) ∧
      (∀ u : Fin 5, ¬ witnessDigraph.Adj u 3) ∧
      (∀ u : Fin 5, ¬ witnessDigraph.Adj u 4) := by
  refine ⟨fun u h => ?_, fun u h => ?_, fun u h => ?_⟩
  · change WitnessArc u 2 at h
    cases h
  · change WitnessArc u 3 at h
    cases h
  · change WitnessArc u 4 at h
    cases h

/-- Every vertex with no incoming arcs must belong to every quasi-kernel. -/
theorem quasi_kernel_contains_forced_vertex {V : Type} (D : Digraph V) (Q : Finset V)
    (hQ : D.IsQuasiKernel Q) {v : V} (hv : ∀ u : V, ¬ D.Adj u v) : v ∈ Q := by
  obtain ⟨q, hq, hr⟩ := hQ.2 v
  rcases hr with h | h | ⟨w, _, hwv⟩
  · rw [h] at hq
    exact hq
  · exact False.elim (hv q h)
  · exact False.elim (hv w hwv)

/-- Every quasi-kernel of the witness digraph contains `2`, `3` and `4`, and hence has
cardinality at least `3`. -/
theorem witness_quasi_kernel_contains_forced_vertices (Q : Finset (Fin 5))
    (hQ : witnessDigraph.IsQuasiKernel Q) :
    2 ∈ Q ∧ 3 ∈ Q ∧ 4 ∈ Q ∧ 3 ≤ Q.card := by
  have h2 : 2 ∈ Q :=
    quasi_kernel_contains_forced_vertex witnessDigraph Q hQ
      witness_forced_vertices_have_no_incoming_arcs.1
  have h3 : 3 ∈ Q :=
    quasi_kernel_contains_forced_vertex witnessDigraph Q hQ
      witness_forced_vertices_have_no_incoming_arcs.2.1
  have h4 : 4 ∈ Q :=
    quasi_kernel_contains_forced_vertex witnessDigraph Q hQ
      witness_forced_vertices_have_no_incoming_arcs.2.2
  refine ⟨h2, h3, h4, ?_⟩
  have hsub : ({2, 3, 4} : Finset (Fin 5)) ⊆ Q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h4
  have hcard : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
  have hle : ({2, 3, 4} : Finset (Fin 5)).card ≤ Q.card := Finset.card_le_card hsub
  omega

/-- No quasi-kernel `Q` of the five-vertex witness satisfies `2·|Q| ≤ |V(D)| = 5`. -/
theorem witness_has_no_half_size_quasi_kernel (Q : Finset (Fin 5))
    (hQ : witnessDigraph.IsQuasiKernel Q) :
    ¬ (2 * Q.card ≤ Fintype.card (Fin 5)) := by
  intro h
  have hcard : 3 ≤ Q.card :=
    (witness_quasi_kernel_contains_forced_vertices Q hQ).2.2.2
  rw [Fintype.card_fin] at h
  omega

/-- The literal sink-free Small Quasi-kernel Conjecture under outgoing reachability is false. -/
theorem small_quasi_kernel_conjecture_false : ¬ smallQuasiKernelClaim := by
  intro h
  obtain ⟨Q, hQ, hcard⟩ := h (Fin 5) witnessDigraph witness_sink_free
  exact witness_has_no_half_size_quasi_kernel Q hQ hcard

end Paper
