module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

@[expose] public section
open scoped NNReal Classical

namespace Paper

/-- The paper's metric predicate, with codomain `ℝ≥0 = [0, ∞)`. -/
def IsMetricOn {X : Type} (d : X → X → ℝ≥0) : Prop :=
  (∀ x y : X, d x y = d y x) ∧
    (∀ x y : X, d x y = 0 ↔ x = y) ∧
    (∀ x y z : X, d x y ≤ d x z + d z y)

/-- The center of distances is the finite set of values occurring in every distance row. -/
noncomputable def distanceCenter {X : Type} [Fintype X]
    (d : X → X → ℝ≥0) : Finset ℝ≥0 := by
  exact
    (Finset.univ.biUnion fun p : X =>
      Finset.univ.image fun y : X => d y p).filter
      fun t => ∀ p : X, ∃ y : X, d y p = t

/-- The central graph has distinct vertices `u` and `v` adjacent exactly when `d(u,v)`
belongs to the center of distances. -/
noncomputable def centralGraph {X : Type} [Fintype X]
    (d : X → X → ℝ≥0) (hd : IsMetricOn d) : SimpleGraph X where
  Adj u v := u ≠ v ∧ d u v ∈ distanceCenter d
  symm := by
    constructor
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rw [hd.1 v u]
    exact h.2
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

/-- A simple graph is complete when every pair of distinct vertices is adjacent. -/
def IsCompleteGraph {X : Type} (G : SimpleGraph X) : Prop :=
  ∀ u v : X, u ≠ v → G.Adj u v

/-- The refuted conjecture: existence of a metric whose central graph is complete and whose
center has cardinality `|X|` is equivalent to `|X| ∈ {1, 2, 4}`. -/
noncomputable def skinClaim : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X],
    (∃ d : X → X → ℝ≥0, ∃ hd : IsMetricOn d,
      IsCompleteGraph (centralGraph d hd) ∧
        (distanceCenter d).card = Fintype.card X) ↔
      Fintype.card X ∈ ({1, 2, 4} : Finset ℕ)

/-- The order-64 XOR distance: zero on the diagonal and `100 + (i xor j)` otherwise. -/
def xorMetricWitness (i j : Fin 64) : ℝ≥0 :=
  if i = j then 0 else ((100 + (i ^^^ j).val : ℕ) : ℝ≥0)

/-- The value indexed by an XOR difference: zero for the zero difference and `100 + r`
for every nonzero difference. -/
def xorCenterValue (r : Fin 64) : ℝ≥0 :=
  if r = 0 then 0 else ((100 + r.val : ℕ) : ℝ≥0)

theorem premise1_statement :
    skinClaim ↔
      ∀ (X : Type) [Fintype X] [Nonempty X],
        (∃ d : X → X → ℝ≥0, ∃ hd : IsMetricOn d,
          IsCompleteGraph (centralGraph d hd) ∧
            (distanceCenter d).card = Fintype.card X) ↔
          Fintype.card X ∈ ({1, 2, 4} : Finset ℕ) := by
  rfl

/-- XOR on `Fin 64` is closed, symmetric, and has zero difference exactly on the diagonal. -/
theorem xor_fin64_closure_and_injectivity (x r : Fin 64) :
    (x ^^^ r).val < 64 ∧
      x ^^^ r = r ^^^ x ∧
      (x ^^^ r = 0 ↔ x = r) := by
  refine ⟨(x ^^^ r).isLt, Fin.xor_comm x r, ?_⟩
  constructor
  · intro h
    have hval : (x.val ^^^ r.val) % 64 = 0 := congrArg Fin.val h
    have hx : x.val < 2 ^ 6 := x.isLt
    have hr : r.val < 2 ^ 6 := r.isLt
    have hlt : x.val ^^^ r.val < 64 := Nat.xor_lt_two_pow hx hr
    rw [Nat.mod_eq_of_lt hlt] at hval
    exact Fin.ext (xor_eq_zero_iff.mp hval)
  · intro h
    subst h
    exact Fin.xor_self x

/-- The XOR witness has zero distance on the diagonal and `100 + (i xor j)` off it. -/
theorem xor_metric_witness (i j : Fin 64) :
    xorMetricWitness i j =
      if i = j then 0 else ((100 + (i ^^^ j).val : ℕ) : ℝ≥0) := by
  rfl

/-- The XOR witness satisfies symmetry, positive definiteness, and the triangle inequality;
nonnegativity is supplied by its `ℝ≥0` codomain. -/
theorem xor_metric_witness_is_metric : IsMetricOn xorMetricWitness := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases h : x = y
    · subst h
      simp [xor_metric_witness]
    · have hyx : y ≠ x := fun h' => h h'.symm
      simp only [xor_metric_witness, h, hyx, ↓reduceIte]
      rw [Fin.xor_comm y x]
  · intro x y
    constructor
    · intro hzero
      by_contra hne
      simp only [xor_metric_witness, hne, ↓reduceIte] at hzero
      have hval : (x ^^^ y).val ≠ 0 := by
        intro hv
        exact hne
          ((xor_fin64_closure_and_injectivity x y).2.2.mp (Fin.ext hv))
      have hnat : 100 + (x ^^^ y).val ≠ 0 := by omega
      have hcast : ((100 + (x ^^^ y).val : ℕ) : ℝ≥0) ≠ 0 := by
        exact_mod_cast hnat
      exact hcast hzero
    · intro hxy
      subst hxy
      simp [xor_metric_witness]
  · intro x y z
    by_cases hxy : x = y
    · subst hxy
      simp [xor_metric_witness]
    · by_cases hxz : x = z
      · subst hxz
        simp [xor_metric_witness]
      · by_cases hzy : z = y
        · subst hzy
          simp [xor_metric_witness]
        · simp only [xor_metric_witness, hxy, hxz, hzy, ↓reduceIte]
          have hxyLt : (x ^^^ y).val < 64 := (x ^^^ y).isLt
          have hxzLt : (x ^^^ z).val < 64 := (x ^^^ z).isLt
          have hzyLt : (z ^^^ y).val < 64 := (z ^^^ y).isLt
          have hxzNe : (x ^^^ z).val ≠ 0 := by
            intro hv
            exact hxz
              ((xor_fin64_closure_and_injectivity x z).2.2.mp (Fin.ext hv))
          have hzyNe : (z ^^^ y).val ≠ 0 := by
            intro hv
            exact hzy
              ((xor_fin64_closure_and_injectivity z y).2.2.mp (Fin.ext hv))
          have hnat :
              100 + (x ^^^ y).val ≤
                (100 + (x ^^^ z).val) + (100 + (z ^^^ y).val) := by
            omega
          exact_mod_cast hnat

private theorem xor_fin64_cancel (r p : Fin 64) : (r ^^^ p) ^^^ p = r := by
  apply Fin.ext
  have hr : r.val < 2 ^ 6 := r.isLt
  have hp : p.val < 2 ^ 6 := p.isLt
  have hlt : r.val ^^^ p.val < 64 := Nat.xor_lt_two_pow hr hp
  calc
    ((r ^^^ p) ^^^ p).val = (((r.val ^^^ p.val) % 64) ^^^ p.val) % 64 := rfl
    _ = ((r.val ^^^ p.val) ^^^ p.val) % 64 := by rw [Nat.mod_eq_of_lt hlt]
    _ = r.val % 64 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = r.val := Nat.mod_eq_of_lt r.isLt

private theorem xor_metric_witness_eq_center_value (y p : Fin 64) :
    xorMetricWitness y p = xorCenterValue (y ^^^ p) := by
  simp only [xorMetricWitness, xorCenterValue]
  have heq : (y = p) = (y ^^^ p = 0) :=
    propext (xor_fin64_closure_and_injectivity y p).2.2.symm
  simp only [heq]

/-- Every distance row contains exactly the values indexed by all XOR differences. -/
theorem xor_metric_row_values (p : Fin 64) :
    (Finset.univ : Finset (Fin 64)).image
        (fun y => xorMetricWitness y p) =
      (Finset.univ : Finset (Fin 64)).image xorCenterValue := by
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y ^^^ p, (xor_metric_witness_eq_center_value y p).symm.trans hy⟩
  · rintro ⟨r, hr⟩
    refine ⟨r ^^^ p, ?_⟩
    rw [xor_metric_witness_eq_center_value (r ^^^ p) p, xor_fin64_cancel r p, hr]

theorem xor_metric_center_eq :
    distanceCenter xorMetricWitness =
      (Finset.univ : Finset (Fin 64)).image xorCenterValue ∧
      Function.Injective xorCenterValue := by
  have hcenter :
      distanceCenter xorMetricWitness =
        (Finset.univ : Finset (Fin 64)).image xorCenterValue := by
    ext t
    simp only [distanceCenter, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro h
      rcases h with ⟨⟨p, _, hp⟩, _⟩
      rw [xor_metric_row_values p] at hp
      exact hp
    · intro ht
      refine ⟨⟨0, Finset.mem_univ 0, ?_⟩, ?_⟩
      · rw [xor_metric_row_values 0]
        exact ht
      · intro p
        have hp :
            t ∈ (Finset.univ : Finset (Fin 64)).image
              (fun y => xorMetricWitness y p) := by
          rw [xor_metric_row_values p]
          exact ht
        rcases Finset.mem_image.mp hp with ⟨y, _, hy⟩
        exact ⟨y, hy⟩
  refine ⟨hcenter, ?_⟩
  intro r s hrs
  by_cases hr : r = 0
  · by_cases hs : s = 0
    · rw [hr, hs]
    · simp only [xorCenterValue, hr, hs, ↓reduceIte] at hrs
      have hnat : 100 + s.val ≠ 0 := by omega
      have hcast : ((100 + s.val : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast hnat
      exact False.elim (hcast hrs.symm)
  · by_cases hs : s = 0
    · simp only [xorCenterValue, hr, hs, ↓reduceIte] at hrs
      have hnat : 100 + r.val ≠ 0 := by omega
      have hcast : ((100 + r.val : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast hnat
      exact False.elim (hcast hrs)
    · simp only [xorCenterValue, hr, hs, ↓reduceIte] at hrs
      have hnat : 100 + r.val = 100 + s.val := by exact_mod_cast hrs
      exact Fin.ext (by omega)

/-- The witness center has cardinality 64, while the order 64 is not one of `1`, `2`, or `4`. -/
theorem xor_metric_center_card :
    (distanceCenter xorMetricWitness).card = 64 ∧
      Fintype.card (Fin 64) ∉ ({1, 2, 4} : Finset ℕ) := by
  refine ⟨?_, ?_⟩
  · rw [xor_metric_center_eq.1,
      Finset.card_image_of_injective _ xor_metric_center_eq.2, Finset.card_fin]
  · rw [Fintype.card_fin]
    norm_num

theorem xor_metric_central_graph_complete :
    IsCompleteGraph
      (centralGraph xorMetricWitness xor_metric_witness_is_metric) := by
  intro u v huv
  refine ⟨huv, ?_⟩
  rw [xor_metric_center_eq.1]
  have hmem : xorMetricWitness u v ∈
      (Finset.univ : Finset (Fin 64)).image
        (fun y => xorMetricWitness y v) :=
    Finset.mem_image_of_mem (fun y => xorMetricWitness y v) (Finset.mem_univ u)
  rwa [xor_metric_row_values v] at hmem

/-- The concrete order-64 instance is nonempty and satisfies all joint hypotheses on the
left-hand side of the conjecture. -/
theorem nonvacuity_witness :
    Nonempty (Fin 64) ∧
      ∃ d : Fin 64 → Fin 64 → ℝ≥0, ∃ hd : IsMetricOn d,
        IsCompleteGraph (centralGraph d hd) ∧
          (distanceCenter d).card = Fintype.card (Fin 64) := by
  refine ⟨⟨0⟩, ?_⟩
  refine ⟨xorMetricWitness, xor_metric_witness_is_metric, ?_⟩
  refine ⟨xor_metric_central_graph_complete, ?_⟩
  rw [xor_metric_center_card.1, Fintype.card_fin]

theorem not_premise_1 : ¬ skinClaim := by
  intro h
  have hleft :
      ∃ d : Fin 64 → Fin 64 → ℝ≥0, ∃ hd : IsMetricOn d,
        IsCompleteGraph (centralGraph d hd) ∧
          (distanceCenter d).card = Fintype.card (Fin 64) := by
    refine ⟨xorMetricWitness, xor_metric_witness_is_metric,
      xor_metric_central_graph_complete, ?_⟩
    rw [xor_metric_center_card.1, Fintype.card_fin]
  have hright : Fintype.card (Fin 64) ∈ ({1, 2, 4} : Finset ℕ) :=
    (h (Fin 64)).mp hleft
  exact xor_metric_center_card.2 hright

end Paper
