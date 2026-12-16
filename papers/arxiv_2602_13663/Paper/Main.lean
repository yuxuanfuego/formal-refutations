module

public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace Paper

universe u

/-- For a relation `E` on a type `V`, `Walk E n v w` means that there is a directed
`E`-path of exactly `n` edges from `v` to `w`:
`Walk E 0 v w := v = w` and `Walk E (n + 1) v w := ∃ u, E v u ∧ Walk E n u w`.
Source: “there are no `w_1,⋯,w_n` with `vEw_1E⋯Ew_nEv`”. -/
def Walk {V : Type u} (E : V → V → Prop) : Nat → V → V → Prop
  | 0, v, w => v = w
  | n + 1, v, w => ∃ u, E v u ∧ Walk E n u w

/-- The outgoing set of a vertex `v` is the set of all vertices to which `v` is
`E`-connected, `Out(v) = {w | vEw}`.
Source: “The outgoing set of a vertex `v` is the set of all the vertices to which `v`
is `E`-connected.” -/
def Outgoing {V : Type u} (E : V → V → Prop) (v : V) : Set V :=
  {w : V | E v w}

/-- Cantor's (anti-)diagonal set is the set of all unlooped vertices,
`D = {u | ¬ uEu}`.
Source: “Cantor's (anti-)diagonal set is the set of all unlooped vertices.” -/
def AntiDiagonal {V : Type u} (E : V → V → Prop) : Set V :=
  {v : V | ¬ E v v}

/-- `D_n` is the set of all vertices that are not connected to themselves by an
`E`-path of length `n + 1`, `D_n = {v | ¬ Walk E (n + 1) v v}`.
Source: “Let `D_n` be the set of all the vertices that are not connected to
themselves by an `E`-path of length `n+1`.” -/
def FiniteDiag {V : Type u} (E : V → V → Prop) (n : Nat) : Set V :=
  {v : V | ¬ Walk E (n + 1) v v}

/-- `D_∞` is the set of all vertices for which there is no infinite path starting
from them, i.e. no `f : Nat → V` with `f 0 = v` and `E (f n) (f (n + 1))` for all `n`.
Source: “Let `D_∞` be the set of all the vertices for which there is no infinite path
starting from them.” -/
def InfiniteDiag {V : Type u} (E : V → V → Prop) : Set V :=
  {v : V | ¬ ∃ f : Nat → V, f 0 = v ∧ ∀ n : Nat, E (f n) (f (n + 1))}

/-- `D_S = ⋂_{n ∈ S} D_n` with the convention `D_0 = D`.
Source: “`D_S = ⋂_{n∈S} D_n` with the convention `D_0 = D`.” -/
def SetDiag {V : Type u} (E : V → V → Prop) (S : Set Nat) : Set V :=
  {v : V | ∀ n ∈ S, v ∈ FiniteDiag E n}

theorem walk_append {V : Type u} {E : V → V → Prop} {m n : Nat} {v u w : V}
    (h₁ : Walk E m v u) (h₂ : Walk E n u w) : Walk E (m + n) v w := by
  induction m generalizing v with
  | zero =>
    simp only [Walk] at h₁
    subst h₁
    rw [Nat.zero_add]
    exact h₂
  | succ m ih =>
    simp only [Walk] at h₁
    rcases h₁ with ⟨x, hx, hr⟩
    rw [Nat.succ_add]
    exact ⟨x, hx, ih hr⟩

/-- A looped vertex has a closed walk of every length: if `vEv`, then
`Walk E n v v` for every `n : Nat`.
Source: “`vEvE⋯EvE⋯`” in the proof that looped vertices are excluded from the
diagonal sets. -/
theorem loop_walk {V : Type u} {E : V → V → Prop} {v : V} (h : E v v) (n : Nat) :
    Walk E n v v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨v, h, ih⟩

/-- Rotation of a closed walk: if `v` is connected to itself by an `E`-path of length
`n + 1`, then the first successor `u` of `v` on that path is itself connected to
itself by an `E`-path of length `n + 1`.
Source: “`w_1E⋯Ew_nEvEw_1`” in the proof for `D_n` and `D_S`. -/
theorem closed_walk_rotate {V : Type u} {E : V → V → Prop} {n : Nat} {v : V}
    (h : Walk E (n + 1) v v) : ∃ u : V, E v u ∧ Walk E (n + 1) u u := by
  rcases h with ⟨u, hvu, huv⟩
  exact ⟨u, hvu, walk_append huv ⟨u, hvu, rfl⟩⟩

/-- With the convention `D_0 = D`, the zeroth finite diagonal is the ordinary
anti-diagonal.
Source: “with the convention `D_0 = D`.” -/
theorem finiteDiag_zero {V : Type u} (E : V → V → Prop) :
    FiniteDiag E 0 = AntiDiagonal E := by
  ext v
  change ¬ Walk E 1 v v ↔ ¬ E v v
  constructor
  · intro h hEv
    exact h ⟨v, hEv, rfl⟩
  · rintro h ⟨u, hvu, rfl⟩
    exact h hvu

theorem antiDiagonal_ne_outgoing {V : Type u} (E : V → V → Prop) (v : V) :
    AntiDiagonal E ≠ Outgoing E v := by
  intro h
  have hv : v ∈ AntiDiagonal E ↔ v ∈ Outgoing E v := by
    rw [h]
  by_cases hvv : E v v
  · exact hv.mpr hvv hvv
  · exact hvv (hv.mp hvv)

/-- No finite diagonal `D_n` is the outgoing set of any vertex; this includes the
convention `n = 0`.
Source: “We now prove that none of `D_n/D_∞/D_S` can be the outgoing set of a
vertex.” -/
theorem finiteDiag_ne_outgoing {V : Type u} (E : V → V → Prop) (n : Nat) (v : V) :
    FiniteDiag E n ≠ Outgoing E v := by
  intro h
  have hv : v ∈ FiniteDiag E n ↔ v ∈ Outgoing E v := by rw [h]
  by_cases hvv : E v v
  · have hvD : v ∉ FiniteDiag E n := fun hvD => hvD (loop_walk hvv (n + 1))
    exact hvD (hv.mpr hvv)
  · have hvD : v ∉ FiniteDiag E n := fun hvD => hvv (hv.mp hvD)
    have hw : Walk E (n + 1) v v :=
      Classical.byContradiction fun hnw => hvD fun hvw => hnw hvw
    rcases closed_walk_rotate hw with ⟨u, hvu, huu⟩
    have huD : u ∈ FiniteDiag E n := by
      rw [h]
      exact hvu
    exact huD huu

/-- The infinite diagonal `D_∞` is not the outgoing set of any vertex.
Source: “We now prove that none of `D_n/D_∞/D_S` can be the outgoing set of a
vertex.” -/
theorem infiniteDiag_ne_outgoing {V : Type u} (E : V → V → Prop) (v : V) :
    InfiniteDiag E ≠ Outgoing E v := by
  intro h
  have hmem : ∀ w : V, w ∈ InfiniteDiag E ↔ w ∈ Outgoing E v := by
    intro w
    rw [h]
  by_cases hvv : E v v
  · have hvD : v ∉ InfiniteDiag E := by
      intro hvD
      exact hvD ⟨fun _ => v, rfl, fun _ => hvv⟩
    exact hvD ((hmem v).mpr hvv)
  · have hvD : v ∉ InfiniteDiag E := fun hvD => hvv ((hmem v).mp hvD)
    have hpath : ∃ f : Nat → V, f 0 = v ∧ ∀ n : Nat, E (f n) (f (n + 1)) :=
      Classical.byContradiction fun hn => hvD hn
    rcases hpath with ⟨f, hf0, hE⟩
    have hE0 : E v (f 1) := by
      rw [← hf0]
      exact hE 0
    have hwD : f 1 ∈ InfiniteDiag E := (hmem (f 1)).mpr hE0
    exact hwD ⟨fun n => f (n + 1), rfl, fun n => hE (n + 1)⟩

/-- For a nonempty set `S` of natural numbers, the diagonal `D_S` is not the outgoing
set of any vertex.
Source: “Fix `S` to be a nonempty set of natural numbers” and “none of
`D_n/D_∞/D_S` can be the outgoing set of a vertex.” -/
theorem setDiag_ne_outgoing {V : Type u} (E : V → V → Prop) {S : Set Nat}
    (hS : S.Nonempty) (v : V) : SetDiag E S ≠ Outgoing E v := by
  intro h
  have hmem : ∀ w : V, w ∈ SetDiag E S ↔ w ∈ Outgoing E v := by
    intro w
    rw [h]
  rcases hS with ⟨n, hn⟩
  by_cases hvv : E v v
  · have hvD : v ∈ SetDiag E S := (hmem v).mpr hvv
    exact hvD n hn (loop_walk hvv (n + 1))
  · have hvD : v ∉ SetDiag E S := fun hvD => hvv ((hmem v).mp hvD)
    have hex : ∃ m ∈ S, v ∉ FiniteDiag E m := by
      apply Classical.byContradiction
      intro hne
      apply hvD
      intro m hm
      exact Classical.byContradiction fun hnot => hne ⟨m, hm, hnot⟩
    rcases hex with ⟨m, hm, hvm⟩
    have hw : Walk E (m + 1) v v := Classical.byContradiction fun h' => hvm h'
    rcases closed_walk_rotate hw with ⟨u, hvu, huu⟩
    have huD : u ∈ SetDiag E S := (hmem u).mpr hvu
    exact huD m hm huu

/-- Non-vacuity witness: the hypotheses of `setDiag_ne_outgoing` (and of the other
diagonal theorems) are jointly satisfiable on a non-degenerate instance (two
vertices, empty relation, `S = Set.univ`). -/
theorem nonvacuity_witness :
    ∃ (V : Type) (E : V → V → Prop) (S : Set Nat) (v : V),
      S.Nonempty ∧ SetDiag E S ≠ Outgoing E v ∧
        FiniteDiag E 0 ≠ Outgoing E v ∧
        AntiDiagonal E ≠ Outgoing E v ∧
        InfiniteDiag E ≠ Outgoing E v :=
  ⟨Bool, fun _ _ => False, Set.univ, true, ⟨0, trivial⟩,
    setDiag_ne_outgoing _ ⟨0, trivial⟩ _,
    finiteDiag_ne_outgoing _ 0 _,
    antiDiagonal_ne_outgoing _ _,
    infiniteDiag_ne_outgoing _ _⟩

/-- Cantor's powerset theorem: no function from a type to its powerset is
surjective.
Source: “Cantor's Powerset Theorem, Graph--Theoretically”. -/
theorem no_surjective_to_powerset {V : Type u} (f : V → Set V) :
    ¬ Function.Surjective f := by
  intro hf
  let E : V → V → Prop := fun v w => w ∈ f v
  rcases hf (AntiDiagonal E) with ⟨v, hv⟩
  have hout : Outgoing E v = f v := by
    ext w
    rfl
  exact antiDiagonal_ne_outgoing E v (hv.symm.trans hout.symm)

end Paper
