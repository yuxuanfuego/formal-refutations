module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Paper

/-- The edge set `P(X)` of two-element subsets of a finite taxon set `X`. -/
abbrev TaxonEdge (X : Type*) := { s : Finset X // s.card = 2 }

/-- The ambient edge space `ℝ^{P(X)}`. -/
abbrev TaxonVec (X : Type*) := TaxonEdge X → ℝ

/-- The all-ones line `ℝ·1 ≤ ℝ^{P(X)}` used to form the tropical projective torus. -/
noncomputable def constantLineOf (X : Type*) : Submodule ℝ (TaxonVec X) :=
  Submodule.span ℝ {fun _ : TaxonEdge X => (1 : ℝ)}

/-- The tropical projective torus `T^{P(X)} = ℝ^{P(X)}/ℝ1`. -/
abbrev TorusOf (X : Type*) := TaxonVec X ⧸ constantLineOf X

/-- The quotient map `π : ℝ^{P(X)} → T^{P(X)}`. -/
noncomputable def projOf (X : Type*) : TaxonVec X →ₗ[ℝ] TorusOf X :=
  Submodule.mkQ (constantLineOf X)

/-- The edge `{a,b}` of `X`, for `a ≠ b`. -/
def edgeOf {X : Type*} [DecidableEq X] (a b : X) (h : a ≠ b) : TaxonEdge X :=
  ⟨{a, b}, Finset.card_pair h⟩

/-- A canonical edge obtained from the hypothesis that `X` has at least three taxa. -/
noncomputable def edgeWitnessOfCard (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) : TaxonEdge X :=
  let e := Fintype.equivFin X
  edgeOf (e.symm ⟨0, by omega⟩) (e.symm ⟨1, by omega⟩) (by
    intro h
    have h' := e.symm.injective h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h'
    omega)

/-- The edge set is nonempty when `X` has at least three taxa. -/
theorem edge_finset_nonempty (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) : (Finset.univ : Finset (TaxonEdge X)).Nonempty :=
  ⟨edgeWitnessOfCard X hX, Finset.mem_univ _⟩

/-- Subtracting the minimum coordinate: the minimum-zero normalization of a vector. -/
noncomputable def normalizeOf (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x : TaxonVec X) : TaxonVec X :=
  fun i => x i - Finset.univ.inf' (edge_finset_nonempty X hX) x

/-- `minZeroRepOf X hX q` is the minimum-zero representative of `q ∈ T^{P(X)}`. -/
noncomputable def minZeroRepOf (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (q : TorusOf X) : TaxonVec X :=
  normalizeOf X hX (Quotient.out q)

/-- The median-type functional `Mid(x,y,z) = x+y+z-max-min`. -/
noncomputable def mid (x y z : ℝ) : ℝ :=
  x + y + z - max x (max y z) - min x (min y z)

/-- The raw `ε`-ultrametric condition on a vector of `ℝ^{P(X)}`: for every triple of
pairwise distinct taxa, `(1-ε)·max ≤ Mid`. -/
def rawUltraOf (X : Type*) [DecidableEq X] (ε : ℝ) (x : TaxonVec X) : Prop :=
  ∀ (a b c : X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
    (1 - ε) * max (x (edgeOf a b hab)) (max (x (edgeOf a c hac)) (x (edgeOf b c hbc))) ≤
      mid (x (edgeOf a b hab)) (x (edgeOf a c hac)) (x (edgeOf b c hbc))

/-- The thickening `B(K_X)_ε`: classes whose minimum-zero representative satisfies the raw
`ε`-ultrametric condition. -/
noncomputable def bergmanThickeningOf (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (ε : ℝ) : Set (TorusOf X) :=
  { q : TorusOf X | rawUltraOf X ε (minZeroRepOf X hX q) }

/-- The max-tropical combination `π(i ↦ max(x_i + a, y_i + b))`. -/
noncomputable def tropCombOf (X : Type*) (x y : TaxonVec X) (a b : ℝ) : TorusOf X :=
  projOf X (fun i => max (x i + a) (y i + b))

/-- Max-tropical convexity of a subset of `T^{P(X)}`. -/
def maxTropConvexOf (X : Type*) (S : Set (TorusOf X)) : Prop :=
  ∀ (x y : TaxonVec X) (a b : ℝ),
    projOf X x ∈ S → projOf X y ∈ S → tropCombOf X x y a b ∈ S

/-- The max-tropical convex hull `tconv(S)`: classes of tropical combinations of
representatives of nonempty finite subsets of `S`. -/
noncomputable def tropHullOf (X : Type*) (S : Set (TorusOf X)) : Set (TorusOf X) :=
  { q : TorusOf X |
    ∃ (T : Finset (TorusOf X)) (hT : T.Nonempty)
      (rep : TorusOf X → TaxonVec X) (c : TorusOf X → ℝ),
      (↑T : Set (TorusOf X)) ⊆ S ∧
        (∀ t ∈ T, projOf X (rep t) = t) ∧
        q = projOf X (fun i => T.sup' hT (fun t => rep t i + c t)) }

/-- `vectorSpanOf X A = span_R{p - q : p,q ∈ A} ≤ T^{P(X)}`. -/
noncomputable def vectorSpanOf (X : Type*) (A : Set (TorusOf X)) :
    Submodule ℝ (TorusOf X) :=
  Submodule.span ℝ { v : TorusOf X | ∃ p ∈ A, ∃ q ∈ A, v = p - q }

/-- Part 1 for a finite taxon set `X`: `B(K_X)_ε` is max-tropically convex. -/
def part1Of (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (ε : ℝ) : Prop :=
  maxTropConvexOf X (bergmanThickeningOf X hX ε)

/-- Part 2 for a finite taxon set `X`: every finite `T ⊆ B(K_X)_ε` with
`dim_R(vectorSpan_R(tconv(T))) ≤ |X| - 2` satisfies `tconv(T) ⊆ B(K_X)_ε`. -/
def part2Of (X : Type*) [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (ε : ℝ) : Prop :=
  ∀ T : Finset (TorusOf X), (↑T : Set (TorusOf X)) ⊆ bergmanThickeningOf X hX ε →
    Module.finrank ℝ (vectorSpanOf X (tropHullOf X (↑T : Set (TorusOf X)))) ≤
      Fintype.card X - 2 →
      tropHullOf X (↑T : Set (TorusOf X)) ⊆ bergmanThickeningOf X hX ε

/-- The edge set `P(X)` for the four-taxon set `X = Fin 4`. -/
abbrev Edge := TaxonEdge (Fin 4)

/-- The ambient edge space `ℝ^{P(X)}` for `X = Fin 4`. -/
abbrev EdgeVec := TaxonVec (Fin 4)

/-- The four-taxon set satisfies the cardinality hypothesis `|X| ≥ 3`. -/
theorem four_taxon_card : 3 ≤ Fintype.card (Fin 4) := by
  decide

/-- The all-ones line `ℝ·1 ≤ ℝ^{P(X)}` for `X = Fin 4`. -/
noncomputable def constantLine : Submodule ℝ EdgeVec :=
  constantLineOf (Fin 4)

/-- The tropical projective torus `T^{P(X)} = ℝ^{P(X)}/ℝ1` for `X = Fin 4`. -/
abbrev Torus := EdgeVec ⧸ constantLine

/-- The quotient map `π : ℝ^{P(X)} → T^{P(X)}` for `X = Fin 4`. -/
noncomputable def proj : EdgeVec →ₗ[ℝ] Torus :=
  projOf (Fin 4)

/-- The minimum-zero normalization for `X = Fin 4`. -/
noncomputable def normalize (x : EdgeVec) : EdgeVec :=
  normalizeOf (Fin 4) four_taxon_card x

/-- `minZeroRep(q)` is the minimum-zero representative of `q ∈ T^{P(X)}`. -/
noncomputable def minZeroRep (q : Torus) : EdgeVec :=
  minZeroRepOf (Fin 4) four_taxon_card q

/-- The edge `{a,b}` of `Fin 4`, for `a ≠ b`. -/
def edge (a b : Fin 4) (h : a ≠ b) : Edge :=
  edgeOf a b h

/-- The raw `ε`-ultrametric condition for `X = Fin 4`. -/
def rawUltra (ε : ℝ) (x : EdgeVec) : Prop :=
  rawUltraOf (Fin 4) ε x

/-- The thickening `B(K_4)_ε`. -/
noncomputable def bergmanThickening (ε : ℝ) : Set Torus :=
  bergmanThickeningOf (Fin 4) four_taxon_card ε

/-- The max-tropical combination for `X = Fin 4`. -/
noncomputable def tropComb (x y : EdgeVec) (a b : ℝ) : Torus :=
  tropCombOf (Fin 4) x y a b

/-- Max-tropical convexity of a subset of `T^{P(X)}` for `X = Fin 4`. -/
def maxTropConvex (S : Set Torus) : Prop :=
  maxTropConvexOf (Fin 4) S

/-- The max-tropical convex hull for `X = Fin 4`. -/
noncomputable def tropHull (S : Set Torus) : Set Torus :=
  tropHullOf (Fin 4) S

/-- The vector span for `X = Fin 4`. -/
noncomputable def vectorSpan (A : Set Torus) : Submodule ℝ Torus :=
  vectorSpanOf (Fin 4) A

/-- The number of taxa, `N = |X| = 4`. -/
def taxonCard : ℕ := 4

/-- Part 1 of the refuted conjecture at `N = 4`: `B(K_4)_ε` is max-tropically convex. -/
def part1 (ε : ℝ) : Prop :=
  part1Of (Fin 4) four_taxon_card ε

/-- Part 2 of the refuted conjecture at `N = 4`. -/
def part2 (ε : ℝ) : Prop :=
  part2Of (Fin 4) four_taxon_card ε

/-- The refuted conjecture specialized to `X = Fin 4`: there exists `ε ∈ (0,1)` satisfying
Part 1 or Part 2. -/
def fourTaxonEpsBergmanThickeningQuestion : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (part1 ε ∨ part2 ε)

/-- The all-taxa conjecture: there exists a common `ε ∈ (0,1)` such that every finite taxon set
`X` with `|X| ≥ 3` satisfies Part 1 or Part 2. -/
def epsBergmanThickeningQuestion : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ (X : Type) [Fintype X] [DecidableEq X] (hX : 3 ≤ Fintype.card X),
      part1Of X hX ε ∨ part2Of X hX ε

/-- Faithfulness check: both the four-taxon specialization and the universally quantified
all-taxa question unfold to the stated definitions. -/
theorem premise1_exact_definitions :
    (fourTaxonEpsBergmanThickeningQuestion ↔
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        (maxTropConvex (bergmanThickening ε) ∨
          ∀ T : Finset Torus, (↑T : Set Torus) ⊆ bergmanThickening ε →
            Module.finrank ℝ (vectorSpan (tropHull (↑T : Set Torus))) ≤ taxonCard - 2 →
              tropHull (↑T : Set Torus) ⊆ bergmanThickening ε)) ∧
    (epsBergmanThickeningQuestion ↔
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        ∀ (X : Type) [Fintype X] [DecidableEq X] (hX : 3 ≤ Fintype.card X),
          maxTropConvexOf X (bergmanThickeningOf X hX ε) ∨
            ∀ T : Finset (TorusOf X),
              (↑T : Set (TorusOf X)) ⊆ bergmanThickeningOf X hX ε →
                Module.finrank ℝ
                    (vectorSpanOf X (tropHullOf X (↑T : Set (TorusOf X)))) ≤
                  Fintype.card X - 2 →
                  tropHullOf X (↑T : Set (TorusOf X)) ⊆
                    bergmanThickeningOf X hX ε) := by
  have hcard : taxonCard = Fintype.card (Fin 4) := by simp [taxonCard]
  constructor
  · constructor
    · rintro ⟨ε, hε0, hε1, h⟩
      refine ⟨ε, hε0, hε1, ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr fun T hT hdim =>
          h T hT (by rw [← hcard]; exact hdim)
    · rintro ⟨ε, hε0, hε1, h⟩
      refine ⟨ε, hε0, hε1, ?_⟩
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr fun T hT hdim =>
          h T hT (by rw [hcard]; exact hdim)
  · constructor
    · rintro ⟨ε, hε0, hε1, h⟩
      refine ⟨ε, hε0, hε1, fun X _ _ hX => ?_⟩
      rcases h X hX with h | h
      · exact Or.inl h
      · exact Or.inr fun T hT hdim => h T hT hdim
    · rintro ⟨ε, hε0, hε1, h⟩
      refine ⟨ε, hε0, hε1, fun X _ _ hX => ?_⟩
      rcases h X hX with h | h
      · exact Or.inl h
      · exact Or.inr fun T hT hdim => h T hT hdim

/-- The edge `{0,2}` of `Fin 4`. -/
def edge02 : Edge := edge 0 2 (by decide)

/-- The edge `{1,3}` of `Fin 4`. -/
def edge13 : Edge := edge 1 3 (by decide)

/-- The indicator vector `e_02` of the edge `{0,2}`. -/
noncomputable def witnessE02 : EdgeVec := fun e => if e = edge02 then 1 else 0

/-- The vector `H = (1,1,1,1,0,1)`, i.e. all ones except at the edge `{1,3}`. -/
noncomputable def witnessH : EdgeVec := fun e => if e = edge13 then 0 else 1

/-- The first witness representative `x = 0`. -/
noncomputable def witnessX (_ε : ℝ) : EdgeVec := fun _ => 0

/-- The second witness representative `y = H + (ε/2)·e_02`. -/
noncomputable def witnessY (ε : ℝ) : EdgeVec :=
  fun e => witnessH e + (ε / 2) * witnessE02 e

/-- The tropical coefficient `c = -1 - ε/4`. -/
noncomputable def witnessC (ε : ℝ) : ℝ := -1 - ε / 4

/-- The tropical combination `z = max(x, y + c) = (ε/4)·e_02`. -/
noncomputable def witnessZ (ε : ℝ) : EdgeVec :=
  fun e => (ε / 4) * witnessE02 e

/-- The two-point witness set `T = {π(x), π(y)}`. -/
noncomputable def witnessSet (ε : ℝ) : Set Torus :=
  {proj (witnessX ε), proj (witnessY ε)}

private theorem edge02_ne_edge13 : edge02 ≠ edge13 := by
  decide

private theorem edge13_ne_edge02 : edge13 ≠ edge02 :=
  edge02_ne_edge13.symm

/-- For `0 < ε < 1`, the witness data satisfy `y = H + (ε/2)e_02`,
`c = -1 - ε/4`, `z = (ε/4)e_02`, and `max(x, y + c)` represents `π(z)`. -/
theorem four_taxon_witness_definitions (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    witnessY ε = (fun e => witnessH e + (ε / 2) * witnessE02 e) ∧
    witnessC ε = -1 - ε / 4 ∧
    witnessZ ε = (fun e => (ε / 4) * witnessE02 e) ∧
    tropComb (witnessX ε) (witnessY ε) 0 (witnessC ε) = proj (witnessZ ε) := by
  have _ := h0
  have _ := h1
  refine ⟨rfl, rfl, rfl, ?_⟩
  change proj (fun e => max (witnessX ε e + 0) (witnessY ε e + witnessC ε)) =
    proj (witnessZ ε)
  apply congrArg proj
  funext e
  by_cases h02 : e = edge02
  · subst e
    simp only [witnessX, witnessY, witnessC, witnessZ, witnessH, witnessE02,
      edge02_ne_edge13, ↓reduceIte]
    rw [max_eq_right (by linarith)]
    linarith
  · by_cases h13 : e = edge13
    · subst e
      simp only [witnessX, witnessY, witnessC, witnessZ, witnessH, witnessE02,
        edge13_ne_edge02, ↓reduceIte]
      rw [max_eq_left (by linarith)]
      linarith
    · simp only [witnessX, witnessY, witnessC, witnessZ, witnessH, witnessE02,
        h02, h13, ↓reduceIte]
      rw [max_eq_left (by linarith)]
      linarith

private theorem minZeroRepOf_projOf
    (X : Type*) [Fintype X] [DecidableEq X] (hX : 3 ≤ Fintype.card X)
    (x : TaxonVec X) :
    minZeroRepOf X hX (projOf X x) = normalizeOf X hX x := by
  unfold minZeroRepOf
  have hmem : Quotient.out (projOf X x) - x ∈ constantLineOf X := by
    rw [← Submodule.Quotient.eq]
    simp [projOf]
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hout : ∀ e, Quotient.out (projOf X x) e = x e + c := by
    intro e
    have hce := congrFun hc e
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hce
    linarith
  have hinf :
      Finset.univ.inf' (edge_finset_nonempty X hX) (Quotient.out (projOf X x)) =
        Finset.univ.inf' (edge_finset_nonempty X hX) x + c := by
    obtain ⟨i, hi, hmin⟩ :=
      Finset.exists_mem_eq_inf' (edge_finset_nonempty X hX) x
    apply le_antisymm
    · calc
        Finset.univ.inf' (edge_finset_nonempty X hX) (Quotient.out (projOf X x)) ≤
            Quotient.out (projOf X x) i :=
          Finset.inf'_le (Quotient.out (projOf X x)) hi
        _ = x i + c := hout i
        _ = Finset.univ.inf' (edge_finset_nonempty X hX) x + c := by rw [hmin]
    · apply Finset.le_inf'
      intro j hj
      have hxj :
          Finset.univ.inf' (edge_finset_nonempty X hX) x ≤ x j :=
        Finset.inf'_le x hj
      rw [hout j]
      linarith
  ext e
  simp only [normalizeOf]
  rw [hout e, hinf]
  ring

private theorem edgeOf_eq_edge02_iff (a b : Fin 4) (h : a ≠ b) :
    edgeOf a b h = edge02 ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) := by
  simp only [edgeOf, edge02, edge, Subtype.mk.injEq]
  fin_cases a <;> fin_cases b <;> decide

private theorem edgeOf_eq_edge13_iff (a b : Fin 4) (h : a ≠ b) :
    edgeOf a b h = edge13 ↔ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
  simp only [edgeOf, edge13, edge, Subtype.mk.injEq]
  fin_cases a <;> fin_cases b <;> decide

private theorem normalizeOf_witnessX (ε : ℝ) :
    normalizeOf (Fin 4) four_taxon_card (witnessX ε) = witnessX ε := by
  have hle :
      Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card)
        (fun _ : Edge => (0 : ℝ)) ≤ 0 :=
    Finset.inf'_le (fun _ : Edge => (0 : ℝ)) (Finset.mem_univ edge13)
  have hge :
      0 ≤ Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card)
        (fun _ : Edge => (0 : ℝ)) := by
    apply Finset.le_inf'
    intro i _
    exact le_rfl
  have hinf :
      Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card)
        (fun _ : Edge => (0 : ℝ)) = 0 :=
    le_antisymm hle hge
  ext e
  simp only [normalizeOf, witnessX]
  change (0 : ℝ) -
      Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card)
        (fun _ : Edge => (0 : ℝ)) = 0
  rw [hinf, sub_zero]

private theorem witnessY_edge13 (ε : ℝ) : witnessY ε edge13 = 0 := by
  simp [witnessY, witnessH, witnessE02, edge13_ne_edge02]

private theorem witnessY_nonneg (ε : ℝ) (h0 : 0 < ε) (e : Edge) :
    0 ≤ witnessY ε e := by
  by_cases h13 : e = edge13
  · subst e
    rw [witnessY_edge13]
  · by_cases h02 : e = edge02
    · subst e
      have hval : witnessY ε edge02 = 1 + ε / 2 := by
        simp [witnessY, witnessH, witnessE02, h13]
      rw [hval]
      linarith
    · have hval : witnessY ε e = 1 := by
        simp [witnessY, witnessH, witnessE02, h13, h02]
      rw [hval]
      norm_num

private theorem normalizeOf_witnessY (ε : ℝ) (h0 : 0 < ε) :
    normalizeOf (Fin 4) four_taxon_card (witnessY ε) = witnessY ε := by
  have hle :
      Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card) (witnessY ε) ≤ 0 := by
    have h := Finset.inf'_le (witnessY ε) (Finset.mem_univ edge13)
    rwa [witnessY_edge13] at h
  have hge :
      0 ≤ Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card) (witnessY ε) := by
    apply Finset.le_inf'
    intro i _
    exact witnessY_nonneg ε h0 i
  have hinf :
      Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card) (witnessY ε) = 0 :=
    le_antisymm hle hge
  ext e
  simp only [normalizeOf]
  rw [hinf, sub_zero]

private theorem rawUltra_witnessX (ε : ℝ) : rawUltra ε (witnessX ε) := by
  unfold rawUltra rawUltraOf
  intro a b c hab hac hbc
  simp [witnessX, mid]

private theorem rawUltra_witnessY (ε : ℝ) (h0 : 0 < ε) :
    rawUltra ε (witnessY ε) := by
  unfold rawUltra rawUltraOf
  intro a b c hab hac hbc
  simp only [witnessY, witnessH, witnessE02,
    edgeOf_eq_edge02_iff, edgeOf_eq_edge13_iff]
  have hhalf : 1 ≤ 1 + ε / 2 := by linarith
  have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp_all [mid] <;>
    nlinarith

/-- For `0 < ε < 1`, both witness classes `π(x)` and `π(y)` belong to `B(K_4)_ε`. -/
theorem witness_points_mem_thickening (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    proj (witnessX ε) ∈ bergmanThickening ε ∧
      proj (witnessY ε) ∈ bergmanThickening ε := by
  have _ := h0
  have _ := h1
  constructor
  · change rawUltra ε
      (minZeroRepOf (Fin 4) four_taxon_card (projOf (Fin 4) (witnessX ε)))
    rw [minZeroRepOf_projOf, normalizeOf_witnessX ε]
    exact rawUltra_witnessX ε
  · change rawUltra ε
      (minZeroRepOf (Fin 4) four_taxon_card (projOf (Fin 4) (witnessY ε)))
    rw [minZeroRepOf_projOf, normalizeOf_witnessY ε h0]
    exact rawUltra_witnessY ε h0

private theorem inf'_add_const {ι : Type*} [Fintype ι]
    (h : (Finset.univ : Finset ι).Nonempty) (x : ι → ℝ) (c : ℝ) :
    Finset.univ.inf' h (fun i => x i + c) =
      Finset.univ.inf' h x + c := by
  obtain ⟨i, hi, hxi⟩ := Finset.exists_mem_eq_inf' h x
  obtain ⟨j, hj, hxj⟩ := Finset.exists_mem_eq_inf' h (fun i => x i + c)
  apply le_antisymm
  · have hle :
        Finset.univ.inf' h (fun i => x i + c) ≤ x i + c := by
      apply Finset.inf'_le
      exact hi
    linarith
  · have hle : Finset.univ.inf' h x ≤ x j := by
      apply Finset.inf'_le
      exact hj
    linarith

private theorem normalize_add_const (x : EdgeVec) (c : ℝ) :
    normalize (fun e => x e + c) = normalize x := by
  funext e
  simp only [normalize, normalizeOf]
  rw [inf'_add_const]
  linarith

private theorem normalize_out_proj (x : EdgeVec) :
    normalize (Quotient.out (proj x)) = normalize x := by
  have hq : proj (Quotient.out (proj x)) = proj x := Quotient.out_eq _
  have hmem : Quotient.out (proj x) - x ∈ constantLine :=
    Iff.mp (Submodule.Quotient.eq constantLine) hq
  have hmem' : Quotient.out (proj x) - x ∈
      Submodule.span ℝ {fun _ : Edge => (1 : ℝ)} := hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem'
  have hout : Quotient.out (proj x) = fun e => x e + c := by
    funext e
    have hce := congrFun hc e
    change c • (1 : ℝ) = Quotient.out (proj x) e - x e at hce
    rw [smul_eq_mul, mul_one] at hce
    linarith
  rw [hout, normalize_add_const]

private theorem witness_z_edge01 (ε : ℝ) (h : (0 : Fin 4) ≠ 1) :
    witnessZ ε (edgeOf 0 1 h) = 0 := by
  have hne : edgeOf 0 1 h ≠ edge02 := by
    intro heq
    have hmem : (2 : Fin 4) ∈ (edgeOf 0 1 h).1 := by
      rw [heq]
      simp [edge02, edge, edgeOf]
    simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton] at hmem
    revert hmem
    decide
  simp [witnessZ, witnessE02, hne]

private theorem witness_z_edge02 (ε : ℝ) (h : (0 : Fin 4) ≠ 2) :
    witnessZ ε (edgeOf 0 2 h) = ε / 4 := by
  have heq : edgeOf 0 2 h = edge02 := by
    apply Subtype.ext
    apply Finset.ext
    intro x
    simp [edge02, edge, edgeOf]
  simp [witnessZ, witnessE02, heq]

private theorem witness_z_edge12 (ε : ℝ) (h : (1 : Fin 4) ≠ 2) :
    witnessZ ε (edgeOf 1 2 h) = 0 := by
  have hne : edgeOf 1 2 h ≠ edge02 := by
    intro heq
    have hmem : (0 : Fin 4) ∈ (edgeOf 1 2 h).1 := by
      rw [heq]
      simp [edge02, edge, edgeOf]
    simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton] at hmem
    revert hmem
    decide
  simp [witnessZ, witnessE02, hne]

private theorem witness_z_edge13 (ε : ℝ) : witnessZ ε edge13 = 0 := by
  simp [witnessZ, witnessE02, edge13_ne_edge02]

private theorem witness_z_nonneg (ε : ℝ) (h0 : 0 < ε) (e : Edge) :
    0 ≤ witnessZ ε e := by
  simp only [witnessZ, witnessE02]
  split_ifs
  · linarith
  · linarith

private theorem witness_z_inf (ε : ℝ) (h0 : 0 < ε) :
    Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card) (witnessZ ε) = 0 := by
  apply le_antisymm
  · have hle :
        Finset.univ.inf' (edge_finset_nonempty (Fin 4) four_taxon_card) (witnessZ ε) ≤
          witnessZ ε edge13 := by
      apply Finset.inf'_le
      exact Finset.mem_univ _
    rw [witness_z_edge13 ε] at hle
    exact hle
  · apply Finset.le_inf'
    intro e _
    exact witness_z_nonneg ε h0 e

private theorem normalize_witness_z (ε : ℝ) (h0 : 0 < ε) :
    normalize (witnessZ ε) = witnessZ ε := by
  funext e
  simp only [normalize, normalizeOf]
  rw [witness_z_inf ε h0]
  simp

private theorem min_zero_rep_proj_witness_z (ε : ℝ) (h0 : 0 < ε) :
    minZeroRep (proj (witnessZ ε)) = witnessZ ε := by
  change normalize (Quotient.out (proj (witnessZ ε))) = witnessZ ε
  rw [normalize_out_proj, normalize_witness_z ε h0]

private theorem witness_z_not_raw_ultra (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ¬ rawUltra ε (witnessZ ε) := by
  intro hraw
  have hab : (0 : Fin 4) ≠ 1 := by decide
  have hac : (0 : Fin 4) ≠ 2 := by decide
  have hbc : (1 : Fin 4) ≠ 2 := by decide
  have hbad := hraw 0 1 2 hab hac hbc
  have hε4 : 0 < ε / 4 := by linarith
  have hmax : max (0 : ℝ) (max (ε / 4) 0) = ε / 4 := by
    rw [max_eq_left hε4.le, max_eq_right hε4.le]
  have hmin : min (0 : ℝ) (min (ε / 4) 0) = 0 := by
    rw [min_eq_right hε4.le]
    exact min_self 0
  have hmid : mid 0 (ε / 4) 0 = 0 := by
    simp only [mid, hmax, hmin]
    linarith
  rw [witness_z_edge01 ε hab, witness_z_edge02 ε hac, witness_z_edge12 ε hbc] at hbad
  rw [hmax, hmid] at hbad
  have hpos : 0 < (1 - ε) * (ε / 4) :=
    mul_pos (sub_pos.mpr h1) (by linarith)
  linarith

/-- For `0 < ε < 1`, the minimum-zero representative of `π(z)` violates the `ε`-ultrametric
condition on the triangles `012` and `023`, so `π(z) ∉ B(K_4)_ε`. -/
theorem witness_combination_not_mem_thickening (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    proj (witnessZ ε) ∉ bergmanThickening ε := by
  intro hmem
  change rawUltra ε (minZeroRep (proj (witnessZ ε))) at hmem
  rw [min_zero_rep_proj_witness_z ε h0] at hmem
  exact witness_z_not_raw_ultra ε h0 h1 hmem

private theorem witness_y_at_edge13 (ε : ℝ) :
    witnessY ε edge13 = 0 := by
  simp [witnessY, witnessH, witnessE02, edge13_ne_edge02]

private theorem witness_y_at_edge02 (ε : ℝ) :
    witnessY ε edge02 = 1 + ε / 2 := by
  simp [witnessY, witnessH, witnessE02, edge02_ne_edge13]

private theorem witness_proj_x_ne_proj_y (ε : ℝ) (h0 : 0 < ε) :
    proj (witnessX ε) ≠ proj (witnessY ε) := by
  intro h
  have hmem : witnessX ε - witnessY ε ∈ constantLine :=
    Iff.mp (Submodule.Quotient.eq constantLine) h
  have hmem' : witnessX ε - witnessY ε ∈
      Submodule.span ℝ {fun _ : Edge => (1 : ℝ)} := hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem'
  have hc13 := congrFun hc edge13
  change c • (1 : ℝ) = witnessX ε edge13 - witnessY ε edge13 at hc13
  rw [smul_eq_mul, mul_one, witness_y_at_edge13 ε] at hc13
  have hc0 : c = 0 := by
    simpa [witnessX] using hc13
  have hc02 := congrFun hc edge02
  change c • (1 : ℝ) = witnessX ε edge02 - witnessY ε edge02 at hc02
  rw [smul_eq_mul, mul_one, witness_y_at_edge02 ε, hc0] at hc02
  simp only [witnessX] at hc02
  linarith

private theorem witness_finset_sup_pair {α β : Type*} [DecidableEq α] [LinearOrder β]
    (a b : α) (f : α → β) :
    ({a, b} : Finset α).sup' ⟨a, by simp⟩ f = max (f a) (f b) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact le_max_left (f t) (f b)
    · exact le_max_right (f a) (f t)
  · exact max_le
      (Finset.le_sup' f (by simp))
      (Finset.le_sup' f (by simp))

/-- For `0 < ε < 1`, the combination point `π(z)` lies in the tropical hull of
`{π(x), π(y)}`, using the representatives `x`, `y` and tropical coefficients `0`, `c`. -/
theorem witness_combination_mem_tropical_hull (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    proj (witnessZ ε) ∈ tropHull (witnessSet ε) := by
  classical
  have hneq := witness_proj_x_ne_proj_y ε h0
  let T : Finset Torus := {proj (witnessX ε), proj (witnessY ε)}
  have hT : T.Nonempty := ⟨proj (witnessX ε), by simp [T]⟩
  change ∃ (T : Finset Torus) (hT : T.Nonempty)
      (rep : Torus → EdgeVec) (c : Torus → ℝ),
      (↑T : Set Torus) ⊆ witnessSet ε ∧
        (∀ t ∈ T, proj (rep t) = t) ∧
        proj (witnessZ ε) =
          proj (fun i => T.sup' hT (fun t => rep t i + c t))
  refine ⟨T, hT,
    (fun t => if t = proj (witnessX ε) then witnessX ε else witnessY ε),
    (fun t => if t = proj (witnessX ε) then 0 else witnessC ε), ?_, ?_, ?_⟩
  · intro t ht
    simpa [T, witnessSet] using ht
  · intro t ht
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simp
    · simp [hneq.symm]
  · have hcomb :
        tropComb (witnessX ε) (witnessY ε) 0 (witnessC ε) = proj (witnessZ ε) :=
      (four_taxon_witness_definitions ε h0 h1).2.2.2
    have hfun :
        (fun i : Edge => T.sup' hT (fun t =>
          (if t = proj (witnessX ε) then witnessX ε else witnessY ε) i +
            (if t = proj (witnessX ε) then 0 else witnessC ε))) =
        (fun i : Edge => max (witnessX ε i + 0)
          (witnessY ε i + witnessC ε)) := by
      funext i
      rw [witness_finset_sup_pair]
      simp only [↓reduceIte, hneq.symm]
    change proj (witnessZ ε) = proj (fun i => T.sup' hT (fun t =>
      (if t = proj (witnessX ε) then witnessX ε else witnessY ε) i +
        (if t = proj (witnessX ε) then 0 else witnessC ε)))
    rw [hfun]
    exact hcomb.symm

private theorem proj_eq_add_const (u v : EdgeVec) (h : proj u = proj v) :
    ∃ c : ℝ, u = fun e => v e + c := by
  have hmem : u - v ∈ constantLine :=
    Iff.mp (Submodule.Quotient.eq constantLine) h
  have hmem' : u - v ∈ Submodule.span ℝ {fun _ : Edge => (1 : ℝ)} := hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem'
  refine ⟨c, ?_⟩
  funext e
  have hce := congrFun hc e
  change c • (1 : ℝ) = u e - v e at hce
  rw [smul_eq_mul, mul_one] at hce
  linarith

private theorem add_sup'_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    c + s.sup' hs f = s.sup' hs (fun i => c + f i) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup' hs f
  apply le_antisymm
  · calc
      c + s.sup' hs f = c + f i := by rw [hfi]
      _ ≤ s.sup' hs (fun j => c + f j) := by
        have hle := Finset.le_sup' (fun j => c + f j) hi
        linarith
  · apply Finset.sup'_le
    intro j hj
    have hle := Finset.le_sup' f hj
    linarith

/-- Every point of the two-point tropical hull is represented by `max(x + a, y + b)`, i.e.
the hull is the projective tropical segment; its scalar breakpoints are
`-1 - ε/2`, `-1` and `0`. -/
theorem pair_hull_segment_characterization (ε : ℝ) {q : Torus}
    (hq : q ∈ tropHull (witnessSet ε)) :
    ∃ a b : ℝ, q = tropComb (witnessX ε) (witnessY ε) a b := by
  classical
  change ∃ (T : Finset Torus) (hT : T.Nonempty)
      (rep : Torus → EdgeVec) (c : Torus → ℝ),
      (↑T : Set Torus) ⊆ witnessSet ε ∧
        (∀ t ∈ T, proj (rep t) = t) ∧
        q = proj (fun i => T.sup' hT (fun t => rep t i + c t)) at hq
  rcases hq with ⟨T, hT, rep, c, hTS, hrep, hq⟩
  let X : Torus := proj (witnessX ε)
  let Y : Torus := proj (witnessY ε)
  have hclass : ∀ t ∈ T, t = X ∨ t = Y := by
    intro t ht
    simpa [witnessSet, X, Y] using hTS ht
  have hrepX : ∀ t ∈ T, t = X →
      ∃ d : ℝ, rep t = fun e => witnessX ε e + d := by
    intro t ht hEq
    have hp : proj (rep t) = proj (witnessX ε) := by
      rw [hrep t ht, hEq]
    exact proj_eq_add_const (rep t) (witnessX ε) hp
  have hrepY : ∀ t ∈ T, t ≠ X →
      ∃ d : ℝ, rep t = fun e => witnessY ε e + d := by
    intro t ht hne
    have hY : t = Y := by
      rcases hclass t ht with hX | hY
      · exact False.elim (hne hX)
      · exact hY
    have hp : proj (rep t) = proj (witnessY ε) := by
      rw [hrep t ht, hY]
    exact proj_eq_add_const (rep t) (witnessY ε) hp
  have exX : ∀ t : Torus, ∃ d : ℝ,
      t ∈ T → t = X → rep t = fun e => witnessX ε e + d := by
    intro t
    by_cases ht : t ∈ T
    · by_cases hEq : t = X
      · obtain ⟨d, hd⟩ := hrepX t ht hEq
        exact ⟨d, fun _ _ => hd⟩
      · exact ⟨0, fun _ h => False.elim (hEq h)⟩
    · exact ⟨0, fun h => False.elim (ht h)⟩
  have exY : ∀ t : Torus, ∃ d : ℝ,
      t ∈ T → t ≠ X → rep t = fun e => witnessY ε e + d := by
    intro t
    by_cases ht : t ∈ T
    · by_cases hEq : t = X
      · exact ⟨0, fun _ hne => False.elim (hne hEq)⟩
      · obtain ⟨d, hd⟩ := hrepY t ht hEq
        exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun h => False.elim (ht h)⟩
  let dx : Torus → ℝ := fun t => Classical.choose (exX t)
  let dy : Torus → ℝ := fun t => Classical.choose (exY t)
  have hdx : ∀ t ∈ T, t = X →
      rep t = fun e => witnessX ε e + dx t :=
    fun t ht hEq => Classical.choose_spec (exX t) ht hEq
  have hdy : ∀ t ∈ T, t ≠ X →
      rep t = fun e => witnessY ε e + dy t :=
    fun t ht hne => Classical.choose_spec (exY t) ht hne
  let ax : Torus → ℝ := fun t => dx t + c t
  let bx : Torus → ℝ := fun t => dy t + c t
  have hterm : ∀ t ∈ T, ∀ i : Edge,
      rep t i + c t =
        if t = X then witnessX ε i + ax t else witnessY ε i + bx t := by
    intro t ht i
    split_ifs with h
    · have hi := congrFun (hdx t ht h) i
      rw [hi]
      dsimp only [ax]
      linarith
    · have hi := congrFun (hdy t ht h) i
      rw [hi]
      dsimp only [bx]
      linarith
  let Tx : Finset Torus := T.filter (fun t => t = X)
  let Ty : Finset Torus := T.filter (fun t => t ≠ X)
  let hE : (Finset.univ : Finset Edge).Nonempty :=
    edge_finset_nonempty (Fin 4) four_taxon_card
  let ySup : ℝ := Finset.univ.sup' hE (witnessY ε)
  let yInf : ℝ := Finset.univ.inf' hE (witnessY ε)
  have hySup : ∀ e : Edge, witnessY ε e ≤ ySup := by
    intro e
    exact Finset.le_sup' (witnessY ε) (Finset.mem_univ e)
  have hyInf : ∀ e : Edge, yInf ≤ witnessY ε e := by
    intro e
    apply Finset.inf'_le
    exact Finset.mem_univ e
  by_cases hx : Tx.Nonempty
  · by_cases hy : Ty.Nonempty
    · let a : ℝ := Tx.sup' hx ax
      let b : ℝ := Ty.sup' hy bx
      refine ⟨a, b, ?_⟩
      rw [hq]
      change proj (fun i => T.sup' hT (fun t => rep t i + c t)) =
        proj (fun i => max (witnessX ε i + a) (witnessY ε i + b))
      apply congrArg proj
      funext i
      apply le_antisymm
      · apply Finset.sup'_le
        intro t ht
        rw [hterm t ht i]
        split_ifs with h
        · simp only [witnessX, zero_add]
          have hcoef : ax t ≤ a :=
            Finset.le_sup' ax (Finset.mem_filter.mpr ⟨ht, h⟩)
          exact le_trans hcoef (le_max_left _ _)
        · have hcoef : bx t ≤ b :=
            Finset.le_sup' bx (Finset.mem_filter.mpr ⟨ht, h⟩)
          have hle : witnessY ε i + bx t ≤ witnessY ε i + b := by linarith
          exact le_trans hle (le_max_right _ _)
      · apply max_le
        · simp only [witnessX, zero_add]
          dsimp only [a]
          apply Finset.sup'_le
          intro t htX
          have ht : t ∈ T := (Finset.mem_filter.mp htX).1
          have hX : t = X := (Finset.mem_filter.mp htX).2
          have hle := Finset.le_sup' (fun t => rep t i + c t) ht
          rw [hterm t ht i] at hle
          simp only [hX, ↓reduceIte, witnessX, zero_add] at hle ⊢
          exact hle
        · dsimp only [b]
          rw [add_sup'_eq Ty hy bx (witnessY ε i)]
          apply Finset.sup'_le
          intro t htY
          have ht : t ∈ T := (Finset.mem_filter.mp htY).1
          have hne : t ≠ X := (Finset.mem_filter.mp htY).2
          have hle := Finset.le_sup' (fun t => rep t i + c t) ht
          rw [hterm t ht i] at hle
          simp only [hne, ↓reduceIte] at hle
          exact hle
    · let a : ℝ := Tx.sup' hx ax
      let b : ℝ := a - ySup
      refine ⟨a, b, ?_⟩
      rw [hq]
      change proj (fun i => T.sup' hT (fun t => rep t i + c t)) =
        proj (fun i => max (witnessX ε i + a) (witnessY ε i + b))
      apply congrArg proj
      funext i
      apply le_antisymm
      · apply Finset.sup'_le
        intro t ht
        rw [hterm t ht i]
        split_ifs with h
        · simp only [witnessX, zero_add]
          have hcoef : ax t ≤ a :=
            Finset.le_sup' ax (Finset.mem_filter.mpr ⟨ht, h⟩)
          exact le_trans hcoef (le_max_left _ _)
        · exact False.elim (hy ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩)
      · apply max_le
        · simp only [witnessX, zero_add]
          dsimp only [a]
          apply Finset.sup'_le
          intro t htX
          have ht : t ∈ T := (Finset.mem_filter.mp htX).1
          have hX : t = X := (Finset.mem_filter.mp htX).2
          have hle := Finset.le_sup' (fun t => rep t i + c t) ht
          rw [hterm t ht i] at hle
          simp only [hX, ↓reduceIte, witnessX, zero_add] at hle ⊢
          exact hle
        · have hSup : witnessY ε i ≤ ySup := hySup i
          have ha : a ≤ T.sup' hT (fun t => rep t i + c t) := by
            dsimp only [a]
            apply Finset.sup'_le
            intro t htX
            have ht : t ∈ T := (Finset.mem_filter.mp htX).1
            have hX : t = X := (Finset.mem_filter.mp htX).2
            have hle := Finset.le_sup' (fun t => rep t i + c t) ht
            rw [hterm t ht i] at hle
            simp only [hX, ↓reduceIte, witnessX, zero_add] at hle ⊢
            exact hle
          dsimp only [b]
          linarith
  · have hy : Ty.Nonempty := by
      obtain ⟨t, ht⟩ := hT
      by_cases h : t = X
      · exact False.elim (hx ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩)
      · exact ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩
    let b : ℝ := Ty.sup' hy bx
    let a : ℝ := yInf + b
    refine ⟨a, b, ?_⟩
    rw [hq]
    change proj (fun i => T.sup' hT (fun t => rep t i + c t)) =
      proj (fun i => max (witnessX ε i + a) (witnessY ε i + b))
    apply congrArg proj
    funext i
    apply le_antisymm
    · apply Finset.sup'_le
      intro t ht
      rw [hterm t ht i]
      split_ifs with h
      · exact False.elim (hx ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩)
      · simp only [witnessX, zero_add]
        have hcoef : bx t ≤ b :=
          Finset.le_sup' bx (Finset.mem_filter.mpr ⟨ht, h⟩)
        have hle : witnessY ε i + bx t ≤ witnessY ε i + b := by linarith
        exact le_trans hle (le_max_right _ _)
    · have hInf : yInf ≤ witnessY ε i := hyInf i
      have hb : witnessY ε i + b ≤ T.sup' hT (fun t => rep t i + c t) := by
        dsimp only [b]
        rw [add_sup'_eq Ty hy bx (witnessY ε i)]
        apply Finset.sup'_le
        intro t htY
        have ht : t ∈ T := (Finset.mem_filter.mp htY).1
        have hne : t ≠ X := (Finset.mem_filter.mp htY).2
        have hle := Finset.le_sup' (fun t => rep t i + c t) ht
        rw [hterm t ht i] at hle
        simp only [hne, ↓reduceIte] at hle
        exact hle
      apply max_le
      · simp only [witnessX, zero_add]
        dsimp only [a]
        linarith
      · exact hb

private theorem proj_const (c : ℝ) : proj (fun _ : Edge => c) = 0 := by
  have hmem : (fun _ : Edge => c) - (fun _ : Edge => (0 : ℝ)) ∈ constantLine := by
    rw [constantLine, constantLineOf]
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    funext e
    change c • (1 : ℝ) = c - 0
    rw [smul_eq_mul, mul_one, sub_zero]
  have heq : proj (fun _ : Edge => c) = proj (0 : EdgeVec) :=
    (Submodule.Quotient.eq constantLine).mpr hmem
  rw [heq, map_zero]

private theorem pair_combination_mem_span (ε a b : ℝ) :
    tropComb (witnessX ε) (witnessY ε) a b ∈
      Submodule.span ℝ {proj witnessH, proj witnessE02} := by
  let m0 : ℝ := max a b
  let m1 : ℝ := max a (1 + b)
  let md : ℝ := max a (1 + ε / 2 + b)
  let α : ℝ := m1 - m0
  let β : ℝ := md - m1
  have hfun :
      (fun e : Edge => max (witnessX ε e + a) (witnessY ε e + b)) =
        fun e : Edge => m0 + α * witnessH e + β * witnessE02 e := by
    funext e
    by_cases h02 : e = edge02
    · subst e
      simp only [witnessX, witnessY, witnessH, witnessE02, edge02_ne_edge13,
        ↓reduceIte, zero_add, mul_one]
      dsimp only [m0, m1, md, α, β]
      ring
    · by_cases h13 : e = edge13
      · subst e
        simp only [witnessX, witnessY, witnessH, witnessE02, edge13_ne_edge02,
          ↓reduceIte, zero_add, mul_zero, add_zero, m0]
      · simp only [witnessX, witnessY, witnessH, witnessE02, h02, h13,
          ↓reduceIte, zero_add, mul_one, mul_zero, add_zero]
        dsimp only [m0, m1, md, α, β]
        ring
  change proj (fun e : Edge => max (witnessX ε e + a) (witnessY ε e + b)) ∈
    Submodule.span ℝ {proj witnessH, proj witnessE02}
  rw [hfun]
  have hvec :
      (fun e : Edge => m0 + α * witnessH e + β * witnessE02 e) =
        α • witnessH + β • witnessE02 + fun _ : Edge => m0 := by
    funext e
    change m0 + α * witnessH e + β * witnessE02 e =
      α * witnessH e + β * witnessE02 e + m0
    ring
  have hproj :
      proj (fun e : Edge => m0 + α * witnessH e + β * witnessE02 e) =
        α • proj witnessH + β • proj witnessE02 := by
    rw [hvec, map_add, map_add, map_smul, map_smul, proj_const, add_zero]
  rw [hproj]
  have hH : proj witnessH ∈ Submodule.span ℝ {proj witnessH, proj witnessE02} := by
    apply Submodule.subset_span
    rw [Set.mem_insert_iff]
    exact Or.inl rfl
  have hE : proj witnessE02 ∈ Submodule.span ℝ {proj witnessH, proj witnessE02} := by
    apply Submodule.subset_span
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr rfl
  exact Submodule.add_mem (Submodule.span ℝ {proj witnessH, proj witnessE02})
    (Submodule.smul_mem _ α hH)
    (Submodule.smul_mem _ β hE)

/-- The vector span of the two-point tropical hull is contained in
`span_R{π(H), π(e_02)}`. -/
theorem pair_hull_vector_span_le_two (ε : ℝ) :
    vectorSpan (tropHull (witnessSet ε)) ≤
      Submodule.span ℝ {proj witnessH, proj witnessE02} := by
  change Submodule.span ℝ
      {v : Torus | ∃ p ∈ tropHull (witnessSet ε),
        ∃ q ∈ tropHull (witnessSet ε), v = p - q} ≤
    Submodule.span ℝ {proj witnessH, proj witnessE02}
  apply Submodule.span_le.mpr
  rintro v ⟨p, hp, q, hq, rfl⟩
  obtain ⟨a, b, rfl⟩ := pair_hull_segment_characterization ε hp
  obtain ⟨c, d, rfl⟩ := pair_hull_segment_characterization ε hq
  exact Submodule.sub_mem (Submodule.span ℝ {proj witnessH, proj witnessE02})
    (pair_combination_mem_span ε a b)
    (pair_combination_mem_span ε c d)

private theorem witness_y_at_edge01 (ε : ℝ) :
    witnessY ε (edge 0 1 (by decide)) = 1 := by
  have h02 : edge 0 1 (by decide) ≠ edge02 := by decide
  have h13 : edge 0 1 (by decide) ≠ edge13 := by decide
  simp [witnessY, witnessH, witnessE02, h02, h13]

private theorem witness_z_at_edge01 (ε : ℝ) :
    witnessZ ε (edge 0 1 (by decide)) = 0 :=
  witness_z_edge01 ε (by decide)

private theorem witness_z_at_edge02 (ε : ℝ) :
    witnessZ ε edge02 = ε / 4 :=
  witness_z_edge02 ε (by decide)

/-- The hull points `π(z)` and `π(y)` are linearly independent in the quotient modulo `ℝ1`. -/
theorem witness_hull_points_linear_independent (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    LinearIndependent ℝ ![proj (witnessZ ε), proj (witnessY ε)] := by
  have _ := h0
  have _ := h1
  rw [linearIndependent_iff]
  intro g hg
  have hsum :
      g 0 • proj (witnessZ ε) + g 1 • proj (witnessY ε) = 0 := by
    rw [Finsupp.linearCombination_apply] at hg
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hg
    simpa [Fin.sum_univ_two] using hg
  have hproj :
      proj (g 0 • witnessZ ε + g 1 • witnessY ε) = 0 := by
    rw [map_add, map_smul, map_smul]
    exact hsum
  have hq :
      proj (g 0 • witnessZ ε + g 1 • witnessY ε) = proj 0 := by
    simpa using hproj
  have hmem : g 0 • witnessZ ε + g 1 • witnessY ε - 0 ∈ constantLine :=
    (Submodule.Quotient.eq constantLine).mp hq
  have hmem' : g 0 • witnessZ ε + g 1 • witnessY ε - 0 ∈
      Submodule.span ℝ {fun _ : Edge => (1 : ℝ)} := hmem
  obtain ⟨c, hcfun⟩ := Submodule.mem_span_singleton.mp hmem'
  have hc13 := congrFun hcfun edge13
  change c • (1 : ℝ) =
      (g 0 • witnessZ ε + g 1 • witnessY ε) edge13 - 0 at hc13
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    witness_z_edge13 ε, witness_y_at_edge13 ε] at hc13
  have hc : c = 0 := by linarith
  have hc01 := congrFun hcfun (edge 0 1 (by decide))
  change c • (1 : ℝ) =
      (g 0 • witnessZ ε + g 1 • witnessY ε) (edge 0 1 (by decide)) - 0 at hc01
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    witness_z_at_edge01 ε, witness_y_at_edge01 ε] at hc01
  have hb : g 1 = 0 := by linarith
  have hc02 := congrFun hcfun edge02
  change c • (1 : ℝ) =
      (g 0 • witnessZ ε + g 1 • witnessY ε) edge02 - 0 at hc02
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one,
    witness_z_at_edge02 ε, witness_y_at_edge02 ε] at hc02
  rw [hc, hb] at hc02
  simp only [zero_mul, sub_zero] at hc02
  have haProd : g 0 * (ε / 4) = 0 := by linarith
  have ha : g 0 = 0 := by
    rcases mul_eq_zero.mp haProd with ha | hε
    · exact ha
    · linarith
  apply Finsupp.ext
  intro i
  fin_cases i
  · simpa using ha
  · simpa using hb

private theorem proj_mem_tropHull_of_mem (S : Set Torus) (v : EdgeVec)
    (hv : proj v ∈ S) : proj v ∈ tropHull S := by
  classical
  change ∃ (T : Finset Torus) (hT : T.Nonempty)
      (rep : Torus → EdgeVec) (c : Torus → ℝ),
      (↑T : Set Torus) ⊆ S ∧
        (∀ t ∈ T, proj (rep t) = t) ∧
        proj v = proj (fun i => T.sup' hT (fun t => rep t i + c t))
  refine ⟨{proj v}, ⟨proj v, by simp⟩, (fun _ => v), (fun _ => 0), ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t = proj v := by simpa using ht
    rw [ht']
    exact hv
  · intro t ht
    have ht' : t = proj v := by simpa using ht
    rw [ht']
  · simp

private theorem sub_mem_vectorSpan (S : Set Torus) {p q : Torus}
    (hp : p ∈ S) (hq : q ∈ S) : p - q ∈ vectorSpan S := by
  change p - q ∈ Submodule.span ℝ
    {v : Torus | ∃ a ∈ S, ∃ b ∈ S, v = a - b}
  apply Submodule.mem_span.mpr
  intro U hU
  exact hU ⟨p, hp, q, hq, rfl⟩

/-- The vector span of the two-point tropical hull has real dimension exactly two. -/
theorem pair_hull_vector_span_eq_two (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    Module.finrank ℝ (vectorSpan (tropHull (witnessSet ε))) = 2 := by
  have hx : proj (witnessX ε) ∈ tropHull (witnessSet ε) :=
    proj_mem_tropHull_of_mem (witnessSet ε) (witnessX ε) (by simp [witnessSet])
  have hy : proj (witnessY ε) ∈ tropHull (witnessSet ε) :=
    proj_mem_tropHull_of_mem (witnessSet ε) (witnessY ε) (by simp [witnessSet])
  have hz : proj (witnessZ ε) ∈ tropHull (witnessSet ε) :=
    witness_combination_mem_tropical_hull ε h0 h1
  have hx0 : proj (witnessX ε) = 0 := by
    change proj (0 : EdgeVec) = 0
    exact map_zero proj
  have h0mem : (0 : Torus) ∈ tropHull (witnessSet ε) := by
    rw [← hx0]
    exact hx
  have hzspan : proj (witnessZ ε) ∈ vectorSpan (tropHull (witnessSet ε)) := by
    simpa only [sub_zero] using
      sub_mem_vectorSpan (tropHull (witnessSet ε)) hz h0mem
  have hyspan : proj (witnessY ε) ∈ vectorSpan (tropHull (witnessSet ε)) := by
    simpa only [sub_zero] using
      sub_mem_vectorSpan (tropHull (witnessSet ε)) hy h0mem
  have hLI : LinearIndependent ℝ ![proj (witnessZ ε), proj (witnessY ε)] :=
    witness_hull_points_linear_independent ε h0 h1
  have hlowSpan :
      Submodule.span ℝ (Set.range ![proj (witnessZ ε), proj (witnessY ε)]) ≤
        vectorSpan (tropHull (witnessSet ε)) := by
    apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    fin_cases i
    · simpa using hzspan
    · simpa using hyspan
  have hlowEq :
      Module.finrank ℝ
          (Submodule.span ℝ (Set.range ![proj (witnessZ ε), proj (witnessY ε)])) = 2 := by
    rw [finrank_span_eq_card hLI]
    simp
  have hlow :
      2 ≤ Module.finrank ℝ (vectorSpan (tropHull (witnessSet ε))) := by
    calc
      2 = Module.finrank ℝ
            (Submodule.span ℝ
              (Set.range ![proj (witnessZ ε), proj (witnessY ε)])) := hlowEq.symm
      _ ≤ Module.finrank ℝ (vectorSpan (tropHull (witnessSet ε))) :=
        Submodule.finrank_mono hlowSpan
  let f : (Fin 2 → ℝ) →ₗ[ℝ] Torus :=
    { toFun := fun c => c 0 • proj witnessH + c 1 • proj witnessE02
      map_add' := by
        intro c d
        simp only [Pi.add_apply, add_smul]
        abel
      map_smul' := by
        intro r c
        change (r * c 0) • proj witnessH + (r * c 1) • proj witnessE02 =
          r • (c 0 • proj witnessH + c 1 • proj witnessE02)
        rw [smul_add, mul_smul, mul_smul] }
  have hspanRange :
      Submodule.span ℝ {proj witnessH, proj witnessE02} ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · change proj witnessH ∈ LinearMap.range f
      rw [LinearMap.mem_range]
      refine ⟨![1, 0], ?_⟩
      change (1 : ℝ) • proj witnessH + (0 : ℝ) • proj witnessE02 = proj witnessH
      simp
    · change proj witnessE02 ∈ LinearMap.range f
      rw [LinearMap.mem_range]
      refine ⟨![0, 1], ?_⟩
      change (0 : ℝ) • proj witnessH + (1 : ℝ) • proj witnessE02 = proj witnessE02
      simp
  have hupper :
      Module.finrank ℝ (vectorSpan (tropHull (witnessSet ε))) ≤ 2 := by
    calc
      Module.finrank ℝ (vectorSpan (tropHull (witnessSet ε))) ≤
          Module.finrank ℝ (LinearMap.range f) :=
        Submodule.finrank_mono
          ((pair_hull_vector_span_le_two ε).trans hspanRange)
      _ ≤ Module.finrank ℝ (Fin 2 → ℝ) := LinearMap.finrank_range_le f
      _ = 2 := by simp
  omega

/-- For every `ε ∈ (0,1)`, `B(K_4)_ε` is not max-tropically convex. -/
theorem not_part1_four_taxa (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : ¬ part1 ε := by
  intro hconv
  have hxy := witness_points_mem_thickening ε h0 h1
  have hcomb :
      tropComb (witnessX ε) (witnessY ε) 0 (witnessC ε) = proj (witnessZ ε) :=
    (four_taxon_witness_definitions ε h0 h1).2.2.2
  have hzmem : tropComb (witnessX ε) (witnessY ε) 0 (witnessC ε) ∈
      bergmanThickening ε := by
    unfold part1 part1Of maxTropConvexOf at hconv
    exact hconv (witnessX ε) (witnessY ε) 0 (witnessC ε) hxy.1 hxy.2
  rw [hcomb] at hzmem
  exact witness_combination_not_mem_thickening ε h0 h1 hzmem

theorem not_part2_four_taxa (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : ¬ part2 ε := by
  classical
  intro hpart
  let T : Finset Torus := {proj (witnessX ε), proj (witnessY ε)}
  have hTsub : (↑T : Set Torus) ⊆ bergmanThickening ε := by
    intro q hq
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (witness_points_mem_thickening ε h0 h1).1
    · exact (witness_points_mem_thickening ε h0 h1).2
  have hTset : (↑T : Set Torus) = witnessSet ε := by
    ext q
    simp [T, witnessSet]
  have hdim :
      Module.finrank ℝ (vectorSpan (tropHull (↑T : Set Torus))) ≤
        Fintype.card (Fin 4) - 2 := by
    rw [hTset, pair_hull_vector_span_eq_two ε h0 h1]
    decide
  have hzHull : proj (witnessZ ε) ∈ tropHull (↑T : Set Torus) := by
    rw [hTset]
    exact witness_combination_mem_tropical_hull ε h0 h1
  exact witness_combination_not_mem_thickening ε h0 h1 (hpart T hTsub hdim hzHull)

theorem nonvacuity_witness :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      proj (witnessX ε) ∈ bergmanThickening ε ∧
      proj (witnessY ε) ∈ bergmanThickening ε := by
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hε' : (1 / 2 : ℝ) < 1 := by norm_num
  have hmem := witness_points_mem_thickening (1 / 2) hε hε'
  exact ⟨1 / 2, hε, hε', hmem.1, hmem.2⟩

/-- Refutation of the `ε`-Bergman thickening convexity question: no `ε ∈ (0,1)` satisfies
Part 1 or Part 2 for `X = Fin 4`, and consequently no common `ε ∈ (0,1)` satisfies the
all-taxa disjunction. -/
theorem premise1_refuted :
    ¬ fourTaxonEpsBergmanThickeningQuestion ∧ ¬ epsBergmanThickeningQuestion := by
  constructor
  · rintro ⟨ε, h0, h1, hfour⟩
    rcases hfour with hpart1 | hpart2
    · exact not_part1_four_taxa ε h0 h1 hpart1
    · exact not_part2_four_taxa ε h0 h1 hpart2
  · rintro ⟨ε, h0, h1, hall⟩
    have hfour : part1 ε ∨ part2 ε := hall (Fin 4) four_taxon_card
    rcases hfour with hpart1 | hpart2
    · exact not_part1_four_taxa ε h0 h1 hpart1
    · exact not_part2_four_taxa ε h0 h1 hpart2

end Paper
