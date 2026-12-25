module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace Paper

/-!
## Distance, transmission and spectral definitions

The definitions below are used by every later item.  Graph distance is computed by an
exhaustive bounded search, so it is a total computable function; on connected graphs it agrees
with the usual shortest-walk distance.
-/

/-- Boolean test for the existence of a walk of length `n` from `u` to `v`. -/
def walkExists {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ → V → V → Bool
  | 0, u, v => decide (u = v)
  | n + 1, u, v =>
    decide (∃ w : V, G.Adj u w ∧ walkExists G n w v = true)

/-- Auxiliary bounded search for the least `k ≥ start` with `walkExists G k u v`. -/
def distScan {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => if walkExists G k u v = true then k else distScan G u v n (k + 1)

/-- The distance `d(u,v)` between two vertices of `G`.

The search is bounded by `Fintype.card V`, which is sufficient for connected graphs; for
disconnected pairs the value is the harmless fallback `0`, and such pairs are never used. -/
def graphDist {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : ℕ :=
  distScan G u v (Fintype.card V) 0

/-- The transmission `Tr(v) = ∑ u, d(v,u)` of a vertex. -/
def transmission {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℕ :=
  ∑ u : V, graphDist G v u

/-- The distance matrix `D(G)` of a graph. -/
def distMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℕ :=
  Matrix.of fun u v => graphDist G u v

/-- The distance signless Laplacian `D^Q(G) = Tr(G) + D(G)`. -/
def distSignlessLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v =>
    (graphDist G u v : ℝ) + if u = v then (transmission G u : ℝ) else 0

/-- The vicinal preorder `u ≼ v`: `N(u) ⊆ N[v]` when `u` and `v` are adjacent, and
`N(u) ⊆ N(v)` when they are nonadjacent.  The two cases are expressed uniformly as
`N(u) ⊆ N(v) ∪ {v}` for adjacent pairs and `N(u) ⊆ N(v)` for nonadjacent pairs. -/
def vicinalPreorder {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  {w : V | G.Adj u w} ⊆ {w : V | G.Adj v w} ∪ {w : V | G.Adj u v ∧ w = v}

/-- A set of vertices is a chain when its elements are pairwise comparable in the vicinal
preorder. -/
def IsVicinalChain {V : Type*} (G : SimpleGraph V) (s : Set V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, vicinalPreorder G u v ∨ vicinalPreorder G v u

open Classical in
/-- The Dilworth number `∇(G)`: the minimum number of vicinal chains covering the vertex set. -/
noncomputable def dilworthNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  let P : ℕ → Prop := fun k =>
    ∃ c : Fin k → Set V, (∀ i, IsVicinalChain G (c i)) ∧ ∀ v : V, ∃ i : Fin k, v ∈ c i
  if h : ∃ k, P k then Nat.find h else 0

/-- The algebraic multiplicity of `θ` as an eigenvalue of the square matrix `M`, i.e. the
multiplicity of `θ` as a root of the characteristic polynomial of `M`. -/
noncomputable def eigenMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (θ : ℝ) : ℕ :=
  Polynomial.rootMultiplicity θ M.charpoly

open Classical in
/-- The quotient matrix of `M` with respect to the partition `cell` of the index type: its
`(a,b)` entry is the number (with multiplicities, i.e. the row sum over cell `b`) of indices
`v` in cell `b` weighted by `M u v`, for a representative `u` of cell `a`.  For an equitable
partition — in particular for the twin partition — this is independent of the representative. -/
noncomputable def quotientMatrix {V κ : Type*} [Fintype V] [DecidableEq κ]
    (M : Matrix V V ℝ) (cell : V → κ) : Matrix κ κ ℝ :=
  Matrix.of fun a b =>
    if ha : ∃ u : V, cell u = a then
      ∑ v ∈ Finset.univ.filter (fun v => cell v = b), M (Classical.choose ha) v
    else 0

/-- A creation sequence `α = (α₁, …, α_m)`: a tuple of positive integers with `m` even. -/
structure CreationSeq where
  /-- The number `m` of creation steps. -/
  m : ℕ
  /-- The sizes `α_i` of the creation blocks. -/
  size : Fin m → ℕ
  /-- There is at least one creation step. -/
  mPos : 0 < m
  /-- The number of creation steps is even. -/
  mEven : m % 2 = 0
  /-- All block sizes are positive. -/
  sizePos : ∀ i, 0 < size i

/-- The vertex type of the cograph generated by `α`: the blocks are laid out consecutively. -/
abbrev CographVertex (α : CreationSeq) : Type := Fin (∑ i : Fin α.m, α.size i)

/-- The index of the first vertex of the block created at step `k`. -/
def blockStartAt (α : CreationSeq) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin α.m => j.val < k), α.size j

/-- The size of the block created at step `k`, or `0` when `k` is out of range. -/
def sizeAt (α : CreationSeq) (k : ℕ) : ℕ :=
  if hk : k < α.m then α.size ⟨k, hk⟩ else 0

/-- Auxiliary bounded search for the least creation step `k` whose block contains `v`. -/
def blockScan (α : CreationSeq) (v : CographVertex α) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k =>
    if v.val < blockStartAt α k + sizeAt α k then k else blockScan α v n (k + 1)

/-- The index of the creation block containing the vertex `v`. -/
def blockIndex (α : CreationSeq) (v : CographVertex α) : Fin α.m :=
  ⟨min (blockScan α v α.m 0) (α.m - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt α.mPos Nat.one_pos)⟩

/-- The cograph generated by the creation sequence `α`, i.e. the graph obtained by the
alternating complement/disjoint-union construction: odd-numbered blocks are cliques,
even-numbered blocks are independent sets, and two vertices in distinct blocks are adjacent
exactly when the later of the two blocks is even-numbered. -/
def cographGraph (α : CreationSeq) : SimpleGraph (CographVertex α) where
  Adj u v := u ≠ v ∧
    ((blockIndex α u = blockIndex α v ∧ (blockIndex α u).val % 2 = 0) ∨
      (blockIndex α u ≠ blockIndex α v ∧
        max (blockIndex α u).val (blockIndex α v).val % 2 = 1))
  symm := by
    constructor
    intro _ _ h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, by rw [← h1]; exact h2⟩
    · exact Or.inr ⟨h1.symm, by rw [Nat.max_comm]; exact h2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidability of adjacency in the generated cograph. -/
instance instDecidableRelCographGraphAdj (α : CreationSeq) :
    DecidableRel (cographGraph α).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧
    ((blockIndex α u = blockIndex α v ∧ (blockIndex α u).val % 2 = 0) ∨
      (blockIndex α u ≠ blockIndex α v ∧
        max (blockIndex α u).val (blockIndex α v).val % 2 = 1))))

/-- A graph is a C-graph if it is isomorphic to the graph generated by some creation sequence. -/
def IsCGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (α : CreationSeq) (e : V ≃ CographVertex α),
    ∀ u v : V, G.Adj u v ↔ (cographGraph α).Adj (e u) (e v)

/-- The creation sequence `(1,1,1,1,1,1,1,1)` of the counterexample. -/
def witnessSeq : CreationSeq where
  m := 8
  size := fun _ => 1
  mPos := by decide
  mEven := by decide
  sizePos := fun _ => by decide

/-- The adjacency masks of the witness graph, in the vertex order `0, …, 7`. -/
def witnessAdjMask : Fin 8 → ℕ := ![170, 169, 168, 167, 160, 159, 128, 127]

/-- The eight-vertex witness C-graph.  Its adjacency is the closed form of the displayed
masks: two distinct vertices are adjacent exactly when the larger of the two indices is odd. -/
def witnessGraph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ max u.val v.val % 2 = 1
  symm := by
    constructor
    intro _ _ h
    refine ⟨h.1.symm, ?_⟩
    rw [Nat.max_comm]
    exact h.2
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidability of adjacency in the witness graph. -/
instance instDecidableRelWitnessGraphAdj : DecidableRel witnessGraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ max u.val v.val % 2 = 1))

/-- The creation sequence and a nontrivial edge provide concrete non-vacuity witnesses. -/
theorem nonvacuity_witness : Nonempty CreationSeq ∧ witnessGraph.Adj 0 1 := by
  refine ⟨⟨witnessSeq⟩, ?_⟩
  decide

/-- The common transmission `Tr_i` of the vertices in the creation block `i`. -/
def blockTransmission (α : CreationSeq) (i : Fin α.m) : ℕ :=
  if h : blockStartAt α i.val < ∑ j : Fin α.m, α.size j then
    transmission (cographGraph α) ⟨blockStartAt α i.val, h⟩
  else 0

/-- The exceptional set `T^Q(G) = {Tr_i − 1 : i odd, α_i ≥ 2} ∪ {Tr_i − 2 : i even, α_i ≥ 2}`
associated with a creation sequence. -/
def exceptionalSet (α : CreationSeq) : Set ℝ :=
  {θ : ℝ | ∃ i : Fin α.m, 2 ≤ α.size i ∧
    ((i.val % 2 = 0 ∧ θ = (blockTransmission α i : ℝ) - 1) ∨
      (i.val % 2 = 1 ∧ θ = (blockTransmission α i : ℝ) - 2))}

/-- The first witness eigenvector `v = (-1,-1,1,1,0,0,0,0)`. -/
def witnessVecV : Fin 8 → ℝ := ![-1, -1, 1, 1, 0, 0, 0, 0]

/-- The second witness eigenvector `w = (0,0,0,2,-1,1,-1,1)`. -/
def witnessVecW : Fin 8 → ℝ := ![0, 0, 0, 2, -1, 1, -1, 1]

/-- The twin partition of the witness: the true twins `0` and `1` form one cell, every other
vertex forms a singleton cell. -/
def witnessTwinCell : Fin 8 → Fin 7 := ![0, 0, 1, 2, 3, 4, 5, 6]

/-- The refuted conjecture: for every connected C-graph `G`, every eigenvalue `θ` of `D^Q(G)`
outside `T^Q(G)` has algebraic multiplicity at most the Dilworth number `∇(G)`. -/
def dilworthBoundClaim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : CreationSeq) (e : V ≃ CographVertex α),
    (∀ u v : V, G.Adj u v ↔ (cographGraph α).Adj (e u) (e v)) →
    G.Connected →
    ∀ θ : ℝ,
      (∃ v : V → ℝ, v ≠ 0 ∧ Matrix.mulVec (distSignlessLaplacian G) v = θ • v) →
      θ ∉ exceptionalSet α →
      eigenMultiplicity (distSignlessLaplacian G) θ ≤ dilworthNumber G

/-- The downstream conditional statement: the Dilworth number is the correct governing
quantity, and the quotient matrix of `D^Q(G)` need not have simple spectrum. -/
def downstreamConclusion : Prop :=
  dilworthBoundClaim ∧
  ∃ (V : Type) (instFintypeV : Fintype V) (instDecidableEqV : DecidableEq V)
    (G : SimpleGraph V) (instDecidableRelG : DecidableRel G.Adj)
    (α : CreationSeq) (e : V ≃ CographVertex α)
    (κ : Type) (instFintypeκ : Fintype κ) (instDecidableEqκ : DecidableEq κ)
    (cell : V → κ),
    (∀ u v : V, G.Adj u v ↔ (cographGraph α).Adj (e u) (e v)) ∧
    G.Connected ∧
    ∃ θ : ℝ,
      2 ≤ @eigenMultiplicity κ instFintypeκ instDecidableEqκ
        (@quotientMatrix V κ instFintypeV instDecidableEqκ
          (@distSignlessLaplacian V instFintypeV instDecidableEqV G instDecidableRelG) cell) θ

theorem witness_is_cograph : IsCGraph witnessGraph := by
  unfold IsCGraph
  let hsum : (∑ i : Fin witnessSeq.m, witnessSeq.size i) = 8 := by decide
  let e : Fin 8 ≃ CographVertex witnessSeq :=
    { toFun := fun u => ⟨u.val, by rw [hsum]; exact u.isLt⟩
      invFun := fun v => ⟨v.val, by rw [← hsum]; exact v.isLt⟩
      left_inv := fun u => Fin.ext rfl
      right_inv := fun v => Fin.ext rfl }
  refine ⟨witnessSeq, e, ?_⟩
  intro u v
  revert u v
  decide

theorem witness_connected : witnessGraph.Connected := by
  have hadj : ∀ v : Fin 8, v ≠ 7 → witnessGraph.Adj 7 v := by
    intro v hv
    refine ⟨fun h => hv h.symm, ?_⟩
    have hmax : max (7 : Fin 8).val v.val = 7 :=
      max_eq_left (Nat.le_of_lt_succ v.isLt)
    exact (congrArg (fun n : ℕ => n % 2) hmax).trans (by decide)
  have hreach : ∀ v : Fin 8, witnessGraph.Reachable v 7 := by
    intro v
    by_cases h : v = 7
    · subst h
      exact SimpleGraph.Reachable.refl 7
    · exact SimpleGraph.Adj.reachable (hadj v h).symm
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

theorem witness_distances_and_transmissions :
    (∀ u v : Fin 8, u ≠ v → ¬ witnessGraph.Adj u v → graphDist witnessGraph u v = 2) ∧
    transmission witnessGraph = ![10, 10, 11, 9, 12, 8, 13, 7] := by
  refine ⟨?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> decide
  · funext i
    fin_cases i <;> decide

/-- The exceptional set of the witness is empty, because all eight creation blocks have
size one. -/
theorem witness_exceptional_set_empty : exceptionalSet witnessSeq = ∅ := by
  ext θ
  simp only [exceptionalSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, hsize, -⟩
  have hsize1 : witnessSeq.size i = 1 := rfl
  omega

open Classical in
/-- If `1` satisfies a predicate and `0` does not, then `Nat.find` of an existence proof is `1`. -/
private lemma vicinal_find_eq_one {p : ℕ → Prop} (h : ∃ k, p k) (h1 : p 1) (h0 : ¬ p 0) :
    Nat.find h = 1 := by
  have hne : Nat.find h ≠ 0 := by
    intro hz
    have hs := Nat.find_spec h
    rw [hz] at hs
    exact h0 hs
  exact Nat.le_antisymm (Nat.find_min' h h1) (Nat.pos_of_ne_zero hne)

/-- The vertices of the witness form the vicinal chain `6 ≼ 4 ≼ 2 ≼ 0 ∼ 1 ≼ 3 ≼ 5 ≼ 7`, so
`∇(G) = 1`. -/
theorem witness_vicinal_chain :
    IsVicinalChain witnessGraph ({(6 : Fin 8), 4, 2, 0, 1, 3, 5, 7}) ∧
    dilworthNumber witnessGraph = 1 := by
  have hchain :
      IsVicinalChain witnessGraph ({(6 : Fin 8), 4, 2, 0, 1, 3, 5, 7}) := by
    intro u _ v _
    simp only [vicinalPreorder, Set.subset_def]
    fin_cases u <;> fin_cases v <;> decide
  have hP1 :
      ∃ c : Fin 1 → Set (Fin 8),
        (∀ i, IsVicinalChain witnessGraph (c i)) ∧
          ∀ v : Fin 8, ∃ i : Fin 1, v ∈ c i := by
    refine ⟨fun _ => {(6 : Fin 8), 4, 2, 0, 1, 3, 5, 7}, fun _ => hchain, ?_⟩
    intro v
    refine ⟨0, ?_⟩
    fin_cases v <;> decide
  have hP0 :
      ¬ ∃ c : Fin 0 → Set (Fin 8),
        (∀ i, IsVicinalChain witnessGraph (c i)) ∧
          ∀ v : Fin 8, ∃ i : Fin 0, v ∈ c i := by
    rintro ⟨_, _, hc⟩
    rcases hc 0 with ⟨i, _⟩
    exact Fin.elim0 i
  refine ⟨hchain, ?_⟩
  simp only [dilworthNumber]
  split_ifs with h
  · exact vicinal_find_eq_one h hP1 hP0
  · exact (h ⟨1, hP1⟩).elim

private theorem witness_graph_dist_apply (u v : Fin 8) :
    graphDist witnessGraph u v =
      (![![0, 1, 2, 1, 2, 1, 2, 1],
          ![1, 0, 2, 1, 2, 1, 2, 1],
          ![2, 2, 0, 1, 2, 1, 2, 1],
          ![1, 1, 1, 0, 2, 1, 2, 1],
          ![2, 2, 2, 2, 0, 1, 2, 1],
          ![1, 1, 1, 1, 1, 0, 2, 1],
          ![2, 2, 2, 2, 2, 2, 0, 1],
          ![1, 1, 1, 1, 1, 1, 1, 0]]) u v := by
  fin_cases u <;> fin_cases v <;> decide

private theorem witness_transmission_apply (u : Fin 8) :
    transmission witnessGraph u = ![10, 10, 11, 9, 12, 8, 13, 7] u :=
  congrFun witness_distances_and_transmissions.2 u

/-- The distance signless Laplacian of the witness is the displayed explicit matrix. -/
theorem witness_dq_matrix :
    distSignlessLaplacian witnessGraph =
      Matrix.of
        ![![10, 1, 2, 1, 2, 1, 2, 1],
          ![1, 10, 2, 1, 2, 1, 2, 1],
          ![2, 2, 11, 1, 2, 1, 2, 1],
          ![1, 1, 1, 9, 2, 1, 2, 1],
          ![2, 2, 2, 2, 12, 1, 2, 1],
          ![1, 1, 1, 1, 1, 8, 2, 1],
          ![2, 2, 2, 2, 2, 2, 13, 1],
          ![1, 1, 1, 1, 1, 1, 1, 7]] := by
  unfold distSignlessLaplacian
  simp only [witness_graph_dist_apply, witness_transmission_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem witness_eigenvectors_eight :
    Matrix.mulVec (distSignlessLaplacian witnessGraph) witnessVecV =
      (8 : ℝ) • witnessVecV ∧
    Matrix.mulVec (distSignlessLaplacian witnessGraph) witnessVecW =
      (8 : ℝ) • witnessVecW := by
  simp only [witness_dq_matrix]
  constructor
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, witnessVecV] <;>
      norm_num
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, witnessVecW] <;>
      norm_num

/-- The two displayed eigenvectors are linearly independent. -/
theorem witness_eigenvectors_linear_independent :
    LinearIndependent ℝ ![witnessVecV, witnessVecW] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h4 := congrFun hg 4
  simp [Fin.sum_univ_two, witnessVecV, witnessVecW] at h0 h4
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  fin_cases i
  · exact hg0
  · exact hg1

/-- Two linearly independent eigenvectors for the same scalar force the characteristic
polynomial to have the factor `(X − θ)^2`, hence algebraic multiplicity at least two. -/
theorem algebraic_multiplicity_ge_two {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ)
    (v w : Fin n → ℝ) (hv : Matrix.mulVec M v = θ • v)
    (hw : Matrix.mulVec M w = θ • w)
    (hli : LinearIndependent ℝ ![v, w]) :
    2 ≤ eigenMultiplicity M θ := by
  let f : Module.End ℝ (Fin n → ℝ) := Matrix.toLin' M
  have hspan : Submodule.span ℝ (Set.range ![v, w]) ≤ f.eigenspace θ := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
    fin_cases i
    · simpa [f] using hv
    · simpa [f] using hw
  have hdim : 2 ≤ Module.finrank ℝ (f.eigenspace θ) := by
    calc
      2 = Module.finrank ℝ (Submodule.span ℝ (Set.range ![v, w])) := by
        rw [finrank_span_eq_card hli]
        simp
      _ ≤ Module.finrank ℝ (f.eigenspace θ) := Submodule.finrank_mono hspan
  have hchar : f.charpoly = M.charpoly := by simp [f]
  calc
    2 ≤ Module.finrank ℝ (f.eigenspace θ) := hdim
    _ ≤ f.charpoly.rootMultiplicity θ := LinearMap.finrank_eigenspace_le f θ
    _ = eigenMultiplicity M θ := by
      unfold eigenMultiplicity
      rw [hchar]

theorem witness_violates_dilworth_bound :
    IsCGraph witnessGraph ∧
    witnessGraph.Connected ∧
    (8 : ℝ) ∉ exceptionalSet witnessSeq ∧
    (∃ v : Fin 8 → ℝ, v ≠ 0 ∧
      Matrix.mulVec (distSignlessLaplacian witnessGraph) v = (8 : ℝ) • v) ∧
    2 ≤ eigenMultiplicity (distSignlessLaplacian witnessGraph) 8 ∧
    dilworthNumber witnessGraph = 1 := by
  refine ⟨witness_is_cograph, witness_connected, ?_, ?_, ?_, witness_vicinal_chain.2⟩
  · simp [witness_exceptional_set_empty]
  · refine ⟨witnessVecV, ?_, witness_eigenvectors_eight.1⟩
    intro h
    have h0 := congrFun h 0
    norm_num [witnessVecV] at h0
  · exact algebraic_multiplicity_ge_two
      (distSignlessLaplacian witnessGraph) 8 witnessVecV witnessVecW
      witness_eigenvectors_eight.1 witness_eigenvectors_eight.2
      witness_eigenvectors_linear_independent

private theorem witness_creation_equiv :
    ∃ e : Fin 8 ≃ CographVertex witnessSeq,
      ∀ u v : Fin 8,
        witnessGraph.Adj u v ↔ (cographGraph witnessSeq).Adj (e u) (e v) := by
  let hsum : (∑ i : Fin witnessSeq.m, witnessSeq.size i) = 8 := by decide
  let e : Fin 8 ≃ CographVertex witnessSeq :=
    { toFun := fun u => ⟨u.val, by rw [hsum]; exact u.isLt⟩
      invFun := fun v => ⟨v.val, by rw [← hsum]; exact v.isLt⟩
      left_inv := fun u => Fin.ext rfl
      right_inv := fun v => Fin.ext rfl }
  refine ⟨e, ?_⟩
  intro u v
  revert u v
  decide

/-- The universal Dilworth-number bound for non-exceptional `D^Q`-eigenvalues is false. -/
theorem dilworth_bound_false : ¬ dilworthBoundClaim := by
  intro h
  rcases witness_creation_equiv with ⟨e, he⟩
  rcases witness_violates_dilworth_bound with ⟨_, hconn, h8, heig, hmult, hdil⟩
  have hbound := h (Fin 8) witnessGraph witnessSeq e he hconn 8 heig h8
  omega

private def witnessQuotientVecV : Fin 7 → ℝ := ![-1, 1, 1, 0, 0, 0, 0]

private def witnessQuotientVecW : Fin 7 → ℝ := ![0, 0, 2, -1, 1, -1, 1]

private theorem witness_quotient_matrix :
    quotientMatrix (distSignlessLaplacian witnessGraph) witnessTwinCell =
      Matrix.of
        ![![11, 2, 1, 2, 1, 2, 1],
          ![4, 11, 1, 2, 1, 2, 1],
          ![2, 1, 9, 2, 1, 2, 1],
          ![4, 2, 2, 12, 1, 2, 1],
          ![2, 1, 1, 1, 8, 2, 1],
          ![4, 2, 2, 2, 2, 13, 1],
          ![2, 1, 1, 1, 1, 1, 7]] := by
  have hrep : ∀ a : Fin 7, ∃ u : Fin 8, witnessTwinCell u = a := by
    intro a
    refine ⟨![0, 2, 3, 4, 5, 6, 7] a, ?_⟩
    fin_cases a <;> rfl
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp only [quotientMatrix, Matrix.of_apply]
    split_ifs with ha
    · have hu := Classical.choose_spec ha
      generalize hchoose : Classical.choose ha = u at hu ⊢
      fin_cases u <;>
        rw [Finset.sum_filter] <;>
        simp_all [witness_dq_matrix, witnessTwinCell, Fin.sum_univ_eight] <;>
        norm_num
    · exact False.elim (ha (hrep _))

private theorem witness_quotient_eigenvectors_eight :
    Matrix.mulVec
        (quotientMatrix (distSignlessLaplacian witnessGraph) witnessTwinCell)
        witnessQuotientVecV =
      (8 : ℝ) • witnessQuotientVecV ∧
    Matrix.mulVec
        (quotientMatrix (distSignlessLaplacian witnessGraph) witnessTwinCell)
        witnessQuotientVecW =
      (8 : ℝ) • witnessQuotientVecW := by
  rw [witness_quotient_matrix]
  constructor <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven,
      witnessQuotientVecV, witnessQuotientVecW] <;>
    norm_num

private theorem witness_quotient_vectors_linear_independent :
    LinearIndependent ℝ ![witnessQuotientVecV, witnessQuotientVecW] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h2 := congrFun hg 2
  simp [Fin.sum_univ_two, witnessQuotientVecV, witnessQuotientVecW] at h0 h2
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  fin_cases i
  · exact hg0
  · exact hg1

/-- The twin quotient of `D^Q(G)` also has the eigenvalue `8` with multiplicity at least two. -/
theorem witness_quotient_repeated_eigenvalue :
    2 ≤ eigenMultiplicity
      (quotientMatrix (distSignlessLaplacian witnessGraph) witnessTwinCell) 8 := by
  exact algebraic_multiplicity_ge_two
    (quotientMatrix (distSignlessLaplacian witnessGraph) witnessTwinCell)
    8 witnessQuotientVecV witnessQuotientVecW
    witness_quotient_eigenvectors_eight.1
    witness_quotient_eigenvectors_eight.2
    witness_quotient_vectors_linear_independent

theorem downstream_conclusion_false : ¬ downstreamConclusion := by
  intro h
  exact dilworth_bound_false h.1

end Paper
