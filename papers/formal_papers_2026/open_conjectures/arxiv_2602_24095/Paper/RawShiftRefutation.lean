module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace Paper

/-- The paper's tropical median of three coordinates:
`Mid(x,y,z) = x + y + z - max{x,y,z} - min{x,y,z}`. -/
def mid3 (x y z : ℝ) : ℝ :=
  x + y + z - max x (max y z) - min x (min y z)

/-- Coordinate map for the four triples of distinct taxa of `X = {0,1,2,3}`,
with the six unordered-pair coordinates ordered `(01,02,03,12,13,23)`.
The first argument indexes the triple (`0 ↦ 012`, `1 ↦ 013`, `2 ↦ 023`, `3 ↦ 123`);
the second argument selects one of its three pair coordinates. -/
def k4Triple (i : Fin 4) (j : Fin 3) : Fin 6 :=
  match i.val, j.val with
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 3
  | 1, 0 => 0
  | 1, 1 => 2
  | 1, 2 => 4
  | 2, 0 => 1
  | 2, 1 => 2
  | 2, 2 => 5
  | 3, 0 => 3
  | 3, 1 => 4
  | 3, 2 => 5
  | _, _ => 0

/-- The paper's ε-ultrametric inequality
`(1-ε)·max{t_ab,t_ac,t_bc} ≤ Mid(t_ab,t_ac,t_bc)`
for the `i`-th triple of distinct taxa of `X = {0,1,2,3}`. -/
def k4TripleIneq (ε : ℝ) (t : Fin 6 → ℝ) (i : Fin 4) : Prop :=
  (1 - ε) * max (t (k4Triple i 0)) (max (t (k4Triple i 1)) (t (k4Triple i 2))) ≤
    mid3 (t (k4Triple i 0)) (t (k4Triple i 1)) (t (k4Triple i 2))

/-- The paper's ε-ultrametric predicate for `N = 4`: the ε-ultrametric
inequality holds for each of the four triples of distinct taxa. -/
def k4EpsUltra (ε : ℝ) (t : Fin 6 → ℝ) : Prop :=
  ∀ i : Fin 4, k4TripleIneq ε t i

/-- The all-ones vector `1 ∈ ℝ⁶`, the direction quotiented out in the tropical torus
`T⁶ = ℝ⁶/ℝ1`. -/
def allOnes : Fin 6 → ℝ := fun _ => 1

/-- Translation of a representative by the constant vector `c·1`:
`t ↦ t + c·1`. -/
def translate (c : ℝ) (t : Fin 6 → ℝ) : Fin 6 → ℝ :=
  t + c • allOnes

/-- Two vectors of `ℝ⁶` represent the same class in the tropical torus `ℝ⁶/ℝ1`
when one is a constant translate of the other. -/
def sameClass (s t : Fin 6 → ℝ) : Prop :=
  ∃ c : ℝ, s = translate c t

/-- The witness parameter `ε = 1/2`. -/
noncomputable def witnessEps : ℝ := 1 / 2

/-- The witness representative `t = (2, 201/100, 101/50, 203/100, 51/25, 41/20)`
in the coordinate order `(01,02,03,12,13,23)`. -/
noncomputable def witnessT : Fin 6 → ℝ := fun i =>
  match i.val with
  | 0 => 2
  | 1 => 201 / 100
  | 2 => 101 / 50
  | 3 => 203 / 100
  | 4 => 51 / 25
  | _ => 41 / 20

/-- The displayed translated representative
`t - 3·1 = (-1, -99/100, -49/50, -97/100, -24/25, -19/20)`
in the coordinate order `(01,02,03,12,13,23)`. -/
noncomputable def witnessTShifted : Fin 6 → ℝ := fun i =>
  match i.val with
  | 0 => -1
  | 1 => -99 / 100
  | 2 => -49 / 50
  | 3 => -97 / 100
  | 4 => -24 / 25
  | _ => -19 / 20

/-- The refuted premise: for every `ε` in the intended range `0 < ε < 1`, every
representative `t ∈ ℝ⁶` and every constant `c`, the ε-ultrametric predicate has the
same truth value on `t` and on the equivalent representative `t + c·1`. -/
def representativeInvarianceClaim : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ (t : Fin 6 → ℝ) (c : ℝ),
    k4EpsUltra ε t ↔ k4EpsUltra ε (translate c t)

/-- Adding the same real constant to all three inputs adds that constant to
their tropical median. -/
theorem mid3_translate (c x y z : ℝ) :
    mid3 (x + c) (y + c) (z + c) = mid3 x y z + c := by
  simp only [mid3, max_add_add_right, min_add_add_right]
  ring

theorem k4_witness_same_class : witnessTShifted = translate (-3) witnessT := by
  funext i
  fin_cases i <;> simp [translate, witnessTShifted, witnessT, allOnes] <;> norm_num

theorem k4_witness_epsilon_positive : 0 < witnessEps ∧ witnessEps < 1 := by
  unfold witnessEps
  norm_num

theorem k4_witness_is_epsilon_ultrametric : k4EpsUltra witnessEps witnessT := by
  unfold k4EpsUltra
  intro i
  fin_cases i <;>
    simp [k4TripleIneq, k4Triple, mid3, witnessEps, witnessT] <;>
    norm_num

/-- The representative `t - 3·1` violates the ε-ultrametric inequality for every
one of the four triples (margins `-101/200, -1/2, -101/200, -97/200`). -/
theorem k4_translated_witness_not_epsilon_ultrametric :
    ¬ k4EpsUltra witnessEps witnessTShifted := by
  intro h
  have h0 := h 0
  simp [k4TripleIneq, k4Triple, mid3, witnessEps, witnessTShifted] at h0
  norm_num at h0

theorem k4_not_representative_invariant :
    ∃ t s : Fin 6 → ℝ, sameClass s t ∧
      ¬ (k4EpsUltra witnessEps t ↔ k4EpsUltra witnessEps s) := by
  refine ⟨witnessT, witnessTShifted, ⟨-3, k4_witness_same_class⟩, ?_⟩
  intro h
  exact k4_translated_witness_not_epsilon_ultrametric
    (h.mp k4_witness_is_epsilon_ultrametric)

/-- The universal representative-invariance claim for the ε-ultrametric
inequalities is false. -/
theorem premise_1_false : ¬ representativeInvarianceClaim := by
  intro h
  obtain ⟨t, s, ⟨c, hs⟩, hne⟩ := k4_not_representative_invariant
  apply hne
  rw [hs]
  exact h witnessEps k4_witness_epsilon_positive.1
    k4_witness_epsilon_positive.2 t c

end Paper
