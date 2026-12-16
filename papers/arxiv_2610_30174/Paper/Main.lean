module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

@[expose] public section

namespace Paper

namespace AdditiveChromatic

/-- For a vertex `v`, the neighbor sum `S_f(v)` is the sum of the labels of all
neighbors of `v`. -/
def neighborSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) (v : V) : ℕ :=
  ∑ w ∈ G.neighborFinset v, f w

/-- A labeling is an additive coloring when all labels are positive and adjacent
vertices have distinct neighbor sums. -/
def AdditiveColoring {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  (∀ v, 0 < f v) ∧
    ∀ u v, G.Adj u v → neighborSum G f u ≠ neighborSum G f v

/-- The additive chromatic number `η(G)` is the least positive integer `k` for
which `G` admits an additive coloring whose labels all belong to `{1, …, k}`. -/
noncomputable def additiveChromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | 0 < k ∧
    ∃ f : V → ℕ, AdditiveColoring G f ∧ ∀ v, f v ≤ k}

/-- The maximum degree `Δ(G)`, defined as the supremum of all vertex degrees and
equal to `0` when the vertex type is empty. -/
def maximumDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun v : V => G.degree v)

/-- An orientation of `G`, represented by a Boolean directed relation. Every
directed pair is an edge, every edge is directed in exactly one direction, and
no pair is directed in both directions. -/
structure Orientation {V : Type*} (G : SimpleGraph V) where
  /-- The Boolean directed adjacency function (`dir u v = true` iff arc `u → v`). -/
  dir : V → V → Bool
  dir_adj : ∀ {u v : V}, dir u v = true → G.Adj u v
  exactly_one : ∀ {u v : V}, G.Adj u v →
    (dir u v = true ∧ dir v u = false) ∨
      (dir u v = false ∧ dir v u = true)
  not_both : ∀ u v : V, ¬(dir u v = true ∧ dir v u = true)

/-- The arc predicate associated with an orientation. -/
def Orientation.IsArc {V : Type*} {G : SimpleGraph V}
    (D : Orientation G) (u v : V) : Prop :=
  G.Adj u v ∧ D.dir u v = true

/-- The Boolean relation obtained by reversing the arc `u → v`. -/
def reverseDir {V : Type*} [DecidableEq V] (u v : V)
    (dir : V → V → Bool) : V → V → Bool :=
  fun x y =>
    if x = u ∧ y = v then
      false
    else if x = v ∧ y = u then
      true
    else
      dir x y

/-- The orientation labeling `f_D(v) = a_v + d_D⁺(v)`. -/
def orientationLabel {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℕ) (D : Orientation G) (v : V) : ℕ :=
  a v + ((G.neighborFinset v).filter (fun w => D.dir v w = true)).card

/-- Evaluate the product of a vertex function at the two endpoints of an
unordered pair. -/
def edgeProduct {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => f x * f y, fun x y => mul_comm (f x) (f y)⟩

/-- The orientation potential
`Φ(D) = ∑_{{x,y} ∈ E(G)} f_D(x) f_D(y)`. -/
def orientationPotential {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℕ) (D : Orientation G) : ℕ :=
  ∑ e ∈ G.edgeFinset, edgeProduct (orientationLabel G a D) e

/-- Indexed reachability by reversals of arcs whose endpoints have equal
neighbor sums. The index records the number of reversals performed. -/
inductive ReversalReachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℕ) :
    Orientation G → Orientation G → ℕ → Prop where
  | refl (D : Orientation G) : ReversalReachable G a D D 0
  | reverse {D₀ D D' : Orientation G} {u v : V} {n : ℕ} :
      ReversalReachable G a D₀ D n →
      D.IsArc u v →
      neighborSum G (orientationLabel G a D) u =
        neighborSum G (orientationLabel G a D) v →
      (∀ x y, D'.dir x y = reverseDir u v D.dir x y) →
      ReversalReachable G a D₀ D' (n + 1)

/-- A concrete nondegenerate instance satisfying the positivity hypothesis and
instantiating both the orientation and additive-coloring notions. -/
theorem nonvacuity_witness :
    ∃ a : Fin 2 → ℕ,
      (∀ v, 0 < a v) ∧
      Nonempty (Orientation (SimpleGraph.completeGraph (Fin 2))) ∧
      ∃ f, AdditiveColoring (SimpleGraph.completeGraph (Fin 2)) f := by
  refine ⟨fun _ => 1, fun _ => Nat.zero_lt_one, ?_, ?_⟩
  · exact ⟨{
      dir := fun x y => decide (x = 0 ∧ y = 1)
      dir_adj := by
        intro u v h
        simp only [decide_eq_true_eq] at h
        rcases h with ⟨hu, hv⟩
        intro huv
        have h01 : (0 : Fin 2) = 1 := hu.symm.trans (huv.trans hv)
        exact absurd h01 (by decide)
      exactly_one := by
        intro u v h
        revert u v h
        decide
      not_both := by decide }⟩
  · refine ⟨fun v : Fin 2 => v.val + 1, ?_⟩
    unfold AdditiveColoring
    decide

private lemma edgeProduct_sum_update {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℕ) (p : V)
    (hfg : ∀ x, x ≠ p → g x = f x) :
    ((∑ e ∈ G.edgeFinset, edgeProduct g e : ℕ) : ℤ) -
        ((∑ e ∈ G.edgeFinset, edgeProduct f e : ℕ) : ℤ) =
      ((g p : ℤ) - (f p : ℤ)) * (neighborSum G f p : ℤ) := by
  let F : Sym2 V → ℤ := fun e =>
    (edgeProduct g e : ℤ) - (edgeProduct f e : ℤ)
  have hsum :
      ((∑ e ∈ G.edgeFinset, edgeProduct g e : ℕ) : ℤ) -
          ((∑ e ∈ G.edgeFinset, edgeProduct f e : ℕ) : ℤ) =
        ∑ e ∈ G.edgeFinset, F e := by
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have hfilter :
      ∑ e ∈ G.edgeFinset, F e =
        ∑ e ∈ G.edgeFinset.filter (fun e => p ∈ e), F e := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he hnot
    have hp : p ∉ e := fun hp => hnot (Finset.mem_filter.mpr ⟨he, hp⟩)
    induction e using Sym2.ind with
    | _ x y =>
      have hpx : p ≠ x := fun h => hp (by simp [h])
      have hpy : p ≠ y := fun h => hp (by simp [h])
      have hgx : g x = f x := hfg x hpx.symm
      have hgy : g y = f y := hfg y hpy.symm
      change ((g x * g y : ℕ) : ℤ) - ((f x * f y : ℕ) : ℤ) = 0
      rw [hgx, hgy]
      ring
  have hval : ∀ w ∈ G.neighborFinset p,
      F s(p, w) = ((g p : ℤ) - (f p : ℤ)) * (f w : ℤ) := by
    intro w hw
    have hadj : G.Adj p w := (G.mem_neighborFinset p w).mp hw
    have hwp : w ≠ p := (G.ne_of_adj hadj).symm
    have hgw : g w = f w := hfg w hwp
    change ((g p * g w : ℕ) : ℤ) - ((f p * f w : ℕ) : ℤ) =
      ((g p : ℤ) - (f p : ℤ)) * (f w : ℤ)
    rw [hgw]
    simp only [Nat.cast_mul]
    ring
  have hinc :
      ∑ e ∈ G.edgeFinset.filter (fun e => p ∈ e), F e =
        ∑ w ∈ G.neighborFinset p, F s(p, w) := by
    symm
    refine Finset.sum_bij (fun w _ => s(p, w)) ?_ ?_ ?_ ?_
    · intro w hw
      have hadj : G.Adj p w := (G.mem_neighborFinset p w).mp hw
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact G.mem_edgeSet.mpr hadj
      · rw [Sym2.mem_iff]
        exact Or.inl rfl
    · intro w₁ hw₁ w₂ hw₂ h
      have hadj₂ : G.Adj p w₂ := (G.mem_neighborFinset p w₂).mp hw₂
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim ((G.ne_of_adj hadj₂) h)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he, hp⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hadj : G.Adj x y := by
          rw [SimpleGraph.mem_edgeFinset] at he
          exact G.mem_edgeSet.mp he
        have hp' : p = x ∨ p = y := by
          rw [Sym2.mem_iff] at hp
          exact hp
        rcases hp' with rfl | rfl
        · exact ⟨y, (G.mem_neighborFinset p y).mpr hadj, rfl⟩
        · exact ⟨x, (G.mem_neighborFinset p x).mpr hadj.symm, by simp [Sym2.eq_swap]⟩
    · intro _ _; rfl
  rw [hsum]
  calc
    ∑ e ∈ G.edgeFinset, F e =
        ∑ e ∈ G.edgeFinset.filter (fun e => p ∈ e), F e := hfilter
    _ = ∑ w ∈ G.neighborFinset p, F s(p, w) := hinc
    _ = ∑ w ∈ G.neighborFinset p,
          ((g p : ℤ) - (f p : ℤ)) * (f w : ℤ) :=
        Finset.sum_congr rfl hval
    _ = ((g p : ℤ) - (f p : ℤ)) *
          ∑ w ∈ G.neighborFinset p, (f w : ℤ) := by
        rw [← Finset.mul_sum]
    _ = ((g p : ℤ) - (f p : ℤ)) * (neighborSum G f p : ℤ) := by
        simp only [neighborSum, Nat.cast_sum]

/-- Proof of the upper bound, equations (1)–(4): if `D'` is obtained from `D`
by reversing the arc `u → v`, then
`Φ(D') - Φ(D) = S_f(v) - S_f(u) - 1`, where `f = f_D`. In particular, equal
endpoint neighbor sums make the potential decrease by exactly one. -/
theorem reverse_potential_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℕ)
    (D D' : Orientation G) (u v : V)
    (harc : D.IsArc u v)
    (hrev : ∀ x y, D'.dir x y = reverseDir u v D.dir x y) :
    (orientationPotential G a D' : ℤ) - (orientationPotential G a D : ℤ) =
        (neighborSum G (orientationLabel G a D) v : ℤ) -
          (neighborSum G (orientationLabel G a D) u : ℤ) - 1 ∧
      (neighborSum G (orientationLabel G a D) u =
          neighborSum G (orientationLabel G a D) v →
        orientationPotential G a D' + 1 = orientationPotential G a D) := by
  have huv : u ≠ v := G.ne_of_adj harc.1
  have hdir_uv : D.dir u v = true := harc.2
  have hdir_vu : D.dir v u = false := by
    cases h : D.dir v u with
    | false => rfl
    | true => exact False.elim (D.not_both u v ⟨harc.2, h⟩)
  have hD'_uv : D'.dir u v = false := by
    rw [hrev]; simp [reverseDir]
  have hD'_vu : D'.dir v u = true := by
    rw [hrev]; simp [reverseDir, huv.symm]
  have hD'_u : ∀ w, w ≠ v → D'.dir u w = D.dir u w := by
    intro w hw; rw [hrev]; simp [reverseDir, huv, hw]
  have hD'_v : ∀ w, w ≠ u → D'.dir v w = D.dir v w := by
    intro w hw; rw [hrev]; simp [reverseDir, huv.symm, hw]
  have hD'_other : ∀ x, x ≠ u → x ≠ v → ∀ y, D'.dir x y = D.dir x y := by
    intro x hxu hxv y; rw [hrev]; simp [reverseDir, hxu, hxv]
  have hvN : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr harc.1
  have huN : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr harc.1.symm
  have hvF : v ∈ (G.neighborFinset u).filter (fun w => D.dir u w = true) :=
    Finset.mem_filter.mpr ⟨hvN, hdir_uv⟩
  have hfilter_u :
      (G.neighborFinset u).filter (fun w => D'.dir u w = true) =
        ((G.neighborFinset u).filter (fun w => D.dir u w = true)).erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases hwv : w = v
    · subst hwv; simp [hD'_uv]
    · simp [hwv, hD'_u w hwv]
  have huNotF : u ∉ (G.neighborFinset v).filter (fun w => D.dir v w = true) := by
    simp [hdir_vu]
  have hfilter_v :
      (G.neighborFinset v).filter (fun w => D'.dir v w = true) =
        insert u ((G.neighborFinset v).filter (fun w => D.dir v w = true)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hwu : w = u
    · subst hwu; simp [huN, hD'_vu]
    · simp [hwu, hD'_v w hwu]
  set f := orientationLabel G a D
  set g := orientationLabel G a D'
  have hgu : g u + 1 = f u := by
    dsimp [f, g, orientationLabel]
    rw [hfilter_u, Finset.card_erase_of_mem hvF]
    have hpos : 0 < ((G.neighborFinset u).filter (fun w => D.dir u w = true)).card :=
      Finset.card_pos.mpr ⟨v, hvF⟩
    omega
  have hgv : g v = f v + 1 := by
    dsimp [f, g, orientationLabel]
    rw [hfilter_v, Finset.card_insert_of_notMem huNotF]
    omega
  have hg_other : ∀ x, x ≠ u → x ≠ v → g x = f x := by
    intro x hxu hxv
    dsimp [f, g, orientationLabel]
    congr 1
    congr 1
    ext w
    simp [hD'_other x hxu hxv w]
  -- Two-step update: `f -> h` (at `u`) then `h -> g` (at `v`)
  let h : V → ℕ := fun x => if x = u then g u else f x
  have hfh : ∀ x, x ≠ u → h x = f x := fun x hxu => by simp [h, hxu]
  have hhg : ∀ x, x ≠ v → g x = h x := by
    intro x hxv
    by_cases hxu : x = u
    · subst hxu; simp [h]
    · simp [h, hxu, hg_other x hxu hxv]
  have hstep1 := edgeProduct_sum_update G f h u hfh
  have hstep2 := edgeProduct_sum_update G h g v hhg
  have hhu : (h u : ℤ) - (f u : ℤ) = -1 := by
    have : h u = g u := by simp [h]
    rw [this]; omega
  have hgv_h : (g v : ℤ) - (h v : ℤ) = 1 := by
    have : h v = f v := by simp [h, huv.symm]
    rw [this]; omega
  have hShv : (neighborSum G h v : ℤ) = (neighborSum G f v : ℤ) - 1 := by
    have hsum_h :
        (neighborSum G h v : ℤ) - (neighborSum G f v : ℤ) =
          ∑ w ∈ G.neighborFinset v, ((h w : ℤ) - (f w : ℤ)) := by
      simp only [neighborSum, Nat.cast_sum, Finset.sum_sub_distrib]
    have hsingle :
        ∑ w ∈ G.neighborFinset v, ((h w : ℤ) - (f w : ℤ)) = (h u : ℤ) - (f u : ℤ) := by
      rw [Finset.sum_eq_single u]
      · intro w _ hwu
        rw [hfh w hwu, sub_self]
      · intro hu_not; exact absurd huN hu_not
    rw [hsingle, hhu] at hsum_h
    omega
  have hdiff :
      (orientationPotential G a D' : ℤ) - (orientationPotential G a D : ℤ) =
        (neighborSum G f v : ℤ) - (neighborSum G f u : ℤ) - 1 := by
    change ((∑ e ∈ G.edgeFinset, edgeProduct g e : ℕ) : ℤ) -
        ((∑ e ∈ G.edgeFinset, edgeProduct f e : ℕ) : ℤ) = _
    calc
      ((∑ e ∈ G.edgeFinset, edgeProduct g e : ℕ) : ℤ) -
          ((∑ e ∈ G.edgeFinset, edgeProduct f e : ℕ) : ℤ)
          = (((∑ e ∈ G.edgeFinset, edgeProduct g e : ℕ) : ℤ) -
              ((∑ e ∈ G.edgeFinset, edgeProduct h e : ℕ) : ℤ)) +
            (((∑ e ∈ G.edgeFinset, edgeProduct h e : ℕ) : ℤ) -
              ((∑ e ∈ G.edgeFinset, edgeProduct f e : ℕ) : ℤ)) := by ring
      _ = ((g v : ℤ) - (h v : ℤ)) * (neighborSum G h v : ℤ) +
            ((h u : ℤ) - (f u : ℤ)) * (neighborSum G f u : ℤ) := by rw [hstep2, hstep1]
      _ = 1 * ((neighborSum G f v : ℤ) - 1) + (-1) * (neighborSum G f u : ℤ) := by
            rw [hgv_h, hShv, hhu]
      _ = (neighborSum G f v : ℤ) - (neighborSum G f u : ℤ) - 1 := by ring
  refine ⟨hdiff, ?_⟩
  intro heq
  have : (orientationPotential G a D' : ℤ) - (orientationPotential G a D : ℤ) = -1 := by
    rw [hdiff, heq]; ring
  omega

private noncomputable def initialOrientation {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Orientation G :=
  let e := Fintype.equivFin V
  { dir := fun x y => decide (G.Adj x y) && decide (e x < e y)
    dir_adj := by
      intro u v h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    exactly_one := by
      intro u v hadj
      have hne : u ≠ v := hadj.ne
      have hene : e u ≠ e v := fun h => hne (e.injective h)
      rcases lt_trichotomy (e u) (e v) with hlt | heq | hgt
      · left
        refine ⟨?_, ?_⟩
        · simp [hadj, hlt]
        · simp [hadj.symm, not_lt_of_gt hlt]
      · exact False.elim (hene heq)
      · right
        refine ⟨?_, ?_⟩
        · simp [hadj, not_lt_of_gt hgt]
        · simp [hadj.symm, hgt]
    not_both := by
      intro x y h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact lt_asymm h.1.2 h.2.2 }

private lemma exists_orientationPotential_minimizer
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℕ) :
    ∃ D : Orientation G, ∀ D' : Orientation G,
      orientationPotential G a D ≤ orientationPotential G a D' := by
  let S : Set ℕ := {n | ∃ D : Orientation G, orientationPotential G a D = n}
  have hS : S.Nonempty :=
    ⟨orientationPotential G a (initialOrientation G),
      initialOrientation G, rfl⟩
  obtain ⟨D, hD⟩ := Nat.sInf_mem hS
  refine ⟨D, fun D' => ?_⟩
  have hD' : orientationPotential G a D' ∈ S := ⟨D', rfl⟩
  rw [hD]
  exact Nat.sInf_le hD'

private lemma reverseDir_eq_of_not_endpoints {V : Type*} [DecidableEq V]
    (u v : V) (dir : V → V → Bool) {x y : V}
    (h1 : ¬(x = u ∧ y = v)) (h2 : ¬(x = v ∧ y = u)) :
    reverseDir u v dir x y = dir x y := by
  simp only [reverseDir, h1, h2, ↓reduceIte]

private lemma reverseDir_uv {V : Type*} [DecidableEq V]
    (u v : V) (dir : V → V → Bool) :
    reverseDir u v dir u v = false := by
  simp [reverseDir]

private lemma reverseDir_vu {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (D : Orientation G) {u v : V} (harc : D.IsArc u v) :
    reverseDir u v D.dir v u = true := by
  have hne : u ≠ v := harc.1.ne
  simp [reverseDir, hne, hne.symm]

private def reverseOrientation {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (D : Orientation G) {u v : V} (harc : D.IsArc u v) : Orientation G where
  dir := reverseDir u v D.dir
  dir_adj := by
    intro x y h
    by_cases huv : x = u ∧ y = v
    · have hfalse : reverseDir u v D.dir x y = false := by
        rw [huv.1, huv.2]
        exact reverseDir_uv u v D.dir
      rw [hfalse] at h
      cases h
    · by_cases hvu : x = v ∧ y = u
      · rw [hvu.1, hvu.2]
        exact harc.1.symm
      · rw [reverseDir_eq_of_not_endpoints u v D.dir huv hvu] at h
        exact D.dir_adj h
  exactly_one := by
    intro x y hadj
    by_cases hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · rcases hxy with huv | hvu
      · right
        refine ⟨?_, ?_⟩
        · rw [huv.1, huv.2]
          exact reverseDir_uv u v D.dir
        · rw [huv.1, huv.2]
          exact reverseDir_vu D harc
      · left
        refine ⟨?_, ?_⟩
        · rw [hvu.1, hvu.2]
          exact reverseDir_vu D harc
        · rw [hvu.1, hvu.2]
          exact reverseDir_uv u v D.dir
    · rcases D.exactly_one hadj with h | h
      · left
        refine ⟨?_, ?_⟩
        · rw [reverseDir_eq_of_not_endpoints u v D.dir
            (fun h => hxy (Or.inl h))
            (fun h => hxy (Or.inr h))]
          exact h.1
        · rw [reverseDir_eq_of_not_endpoints u v D.dir
            (fun h => hxy (Or.inr ⟨h.2, h.1⟩))
            (fun h => hxy (Or.inl ⟨h.2, h.1⟩))]
          exact h.2
      · right
        refine ⟨?_, ?_⟩
        · rw [reverseDir_eq_of_not_endpoints u v D.dir
            (fun h => hxy (Or.inl h))
            (fun h => hxy (Or.inr h))]
          exact h.1
        · rw [reverseDir_eq_of_not_endpoints u v D.dir
            (fun h => hxy (Or.inr ⟨h.2, h.1⟩))
            (fun h => hxy (Or.inl ⟨h.2, h.1⟩))]
          exact h.2
  not_both := by
    intro x y h
    by_cases hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · rcases hxy with huv | hvu
      · have hfalse : reverseDir u v D.dir x y = false := by
          rw [huv.1, huv.2]
          exact reverseDir_uv u v D.dir
        rw [hfalse] at h
        cases h.1
      · have hfalse : reverseDir u v D.dir y x = false := by
          rw [hvu.1, hvu.2]
          exact reverseDir_uv u v D.dir
        rw [hfalse] at h
        cases h.2
    · rw [reverseDir_eq_of_not_endpoints u v D.dir
        (fun h => hxy (Or.inl h))
        (fun h => hxy (Or.inr h))] at h
      rw [reverseDir_eq_of_not_endpoints u v D.dir
        (fun h => hxy (Or.inr ⟨h.2, h.1⟩))
        (fun h => hxy (Or.inl ⟨h.2, h.1⟩))] at h
      exact D.not_both x y h

/-- Proof of the upper bound: choose an orientation minimizing `Φ`. Minimality
implies `S_f(v) ≥ S_f(u) + 1` on every arc `u → v`, where `f = f_D`. -/
theorem exists_minimizer_arc_neighborSum_ineq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℕ) :
    ∃ D : Orientation G,
      (∀ D' : Orientation G,
        orientationPotential G a D ≤ orientationPotential G a D') ∧
      ∀ u v, D.IsArc u v →
        neighborSum G (orientationLabel G a D) u + 1 ≤
          neighborSum G (orientationLabel G a D) v := by
  obtain ⟨D, hmin⟩ := exists_orientationPotential_minimizer G a
  refine ⟨D, hmin, ?_⟩
  intro u v harc
  let D' : Orientation G := reverseOrientation D harc
  have hrev : ∀ x y, D'.dir x y = reverseDir u v D.dir x y := by
    intro x y
    rfl
  have hrel := (reverse_potential_sub G a D D' u v harc hrev).1
  have hmin' :
      (orientationPotential G a D : ℤ) ≤ orientationPotential G a D' :=
    Int.ofNat_le.mpr (hmin D')
  omega

theorem exists_additive_coloring_in_degree_intervals {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → ℕ) (ha : ∀ v, 0 < a v) :
    ∃ f : V → ℕ, AdditiveColoring G f ∧
      ∀ v, a v ≤ f v ∧ f v ≤ a v + G.degree v := by
  obtain ⟨D, -, harc⟩ := exists_minimizer_arc_neighborSum_ineq G a
  refine ⟨orientationLabel G a D, ⟨?_, ?_⟩, ?_⟩
  · intro v
    dsimp [orientationLabel]
    have hv := ha v
    omega
  · intro u v hadj
    rcases D.exactly_one hadj with ⟨huv, _⟩ | ⟨_, hvu⟩
    · have h := harc u v ⟨hadj, huv⟩
      intro heq
      omega
    · have h := harc v u ⟨hadj.symm, hvu⟩
      intro heq
      omega
  · intro v
    have hcard :
        ((G.neighborFinset v).filter (fun w => D.dir v w = true)).card ≤
          G.degree v := by
      change ((G.neighborFinset v).filter (fun w => D.dir v w = true)).card ≤
        (G.neighborFinset v).card
      exact Finset.card_filter_le _ _
    dsimp [orientationLabel]
    omega

/-- The second assertion of Theorem `thm:upper`: in particular,
`η(G) ≤ Δ(G) + 1`. -/
theorem additiveChromaticNumber_le_maximumDegree_succ {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    additiveChromaticNumber G ≤ maximumDegree G + 1 := by
  unfold additiveChromaticNumber
  apply Nat.sInf_le
  refine ⟨Nat.succ_pos _, ?_⟩
  obtain ⟨f, hf, hbound⟩ :=
    exists_additive_coloring_in_degree_intervals G (fun _ => 1)
      (fun _ => Nat.zero_lt_one)
  refine ⟨f, hf, fun v => ?_⟩
  have hdeg : G.degree v ≤ maximumDegree G := by
    unfold maximumDegree
    exact Finset.le_sup (f := fun w : V => G.degree w) (Finset.mem_univ v)
  have hv := (hbound v).2
  omega

private lemma unit_orientationLabel_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Orientation G) :
    ∀ v,
      1 ≤ orientationLabel G (fun _ : V => 1) D v ∧
        orientationLabel G (fun _ : V => 1) D v ≤ maximumDegree G + 1 := by
  intro v
  have hfilter :
      ((G.neighborFinset v).filter (fun w => D.dir v w = true)).card ≤
        G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_filter_le _ _
  have hdeg : G.degree v ≤ maximumDegree G := by
    unfold maximumDegree
    exact Finset.le_sup (f := fun w : V => G.degree w) (Finset.mem_univ v)
  dsimp [orientationLabel]
  omega

private lemma unit_edgeProduct_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Orientation G) (e : Sym2 V) :
    1 ≤ edgeProduct (orientationLabel G (fun _ : V => 1) D) e ∧
      edgeProduct (orientationLabel G (fun _ : V => 1) D) e ≤
        (maximumDegree G + 1) ^ 2 := by
  refine Sym2.ind (fun x y => ?_) e
  dsimp [edgeProduct]
  have hx := unit_orientationLabel_bounds G D x
  have hy := unit_orientationLabel_bounds G D y
  constructor
  · simpa using Nat.mul_le_mul hx.1 hy.1
  · simpa [Nat.pow_two] using Nat.mul_le_mul hx.2 hy.2

/-- Corollary proof: with all base labels equal to `1`, every orientation label
lies between `1` and `Δ(G) + 1`, and hence
`|E(G)| ≤ Φ(D) ≤ |E(G)|(Δ(G) + 1)²`. -/
theorem unit_base_potential_bounds {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Orientation G) :
    (∀ v,
      1 ≤ orientationLabel G (fun _ : V => 1) D v ∧
        orientationLabel G (fun _ : V => 1) D v ≤ maximumDegree G + 1) ∧
    G.edgeFinset.card ≤ orientationPotential G (fun _ : V => 1) D ∧
    orientationPotential G (fun _ : V => 1) D ≤
      G.edgeFinset.card * (maximumDegree G + 1) ^ 2 := by
  refine ⟨unit_orientationLabel_bounds G D, ?_, ?_⟩
  · calc
      G.edgeFinset.card = ∑ _e ∈ G.edgeFinset, 1 := by
        rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ e ∈ G.edgeFinset,
            edgeProduct (orientationLabel G (fun _ : V => 1) D) e := by
        exact Finset.sum_le_sum fun e _ => (unit_edgeProduct_bounds G D e).1
      _ = orientationPotential G (fun _ : V => 1) D := rfl
  · calc
      orientationPotential G (fun _ : V => 1) D
        = ∑ e ∈ G.edgeFinset,
            edgeProduct (orientationLabel G (fun _ : V => 1) D) e := rfl
      _ ≤ ∑ _e ∈ G.edgeFinset, (maximumDegree G + 1) ^ 2 := by
        exact Finset.sum_le_sum fun e _ => (unit_edgeProduct_bounds G D e).2
      _ = G.edgeFinset.card * (maximumDegree G + 1) ^ 2 := by simp

private lemma reversalReachable_trans {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → ℕ)
    {D₀ D₁ : Orientation G} {m : ℕ}
    (h₁ : ReversalReachable G a D₀ D₁ m) :
    ∀ {D₂ : Orientation G} {n : ℕ},
      ReversalReachable G a D₁ D₂ n →
      ReversalReachable G a D₀ D₂ (m + n)
  | _, _, .refl _ => h₁
  | _, _, .reverse hreach harc heq hrev =>
      ReversalReachable.reverse
        (reversalReachable_trans G a h₁ hreach) harc heq hrev

private lemma exists_bounded_reversal_process_aux
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D₀ : Orientation G) :
    ∃ (n : ℕ) (D : Orientation G),
      n ≤ orientationPotential G (fun _ : V => 1) D₀ - G.edgeFinset.card ∧
      ReversalReachable G (fun _ : V => 1) D₀ D n ∧
      AdditiveColoring G (orientationLabel G (fun _ : V => 1) D) := by
  let a : V → ℕ := fun _ => 1
  let P : ℕ → Prop := fun m => ∀ D : Orientation G,
    orientationPotential G a D = m →
      ∃ (n : ℕ) (D' : Orientation G),
        n ≤ orientationPotential G a D - G.edgeFinset.card ∧
        ReversalReachable G a D D' n ∧
        AdditiveColoring G (orientationLabel G a D')
  have hP : ∀ m, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro D hm
      by_cases hadd : AdditiveColoring G (orientationLabel G a D)
      · exact ⟨0, D, Nat.zero_le _, ReversalReachable.refl D, hadd⟩
      · have hpos : ∀ v, 0 < orientationLabel G a D v := fun v =>
          Nat.lt_of_lt_of_le Nat.zero_lt_one
            (unit_orientationLabel_bounds G D v).1
        have hbad : ∃ u v, G.Adj u v ∧
            neighborSum G (orientationLabel G a D) u =
              neighborSum G (orientationLabel G a D) v := by
          by_contra h
          apply hadd
          refine ⟨hpos, ?_⟩
          intro u v huv
          by_contra heq
          exact h ⟨u, v, huv, heq⟩
        obtain ⟨u, v, huv, heq⟩ := hbad
        rcases D.exactly_one huv with ⟨hdir, _⟩ | ⟨_, hdir⟩
        · let D' : Orientation G := reverseOrientation D ⟨huv, hdir⟩
          have harc : D.IsArc u v := ⟨huv, hdir⟩
          have hrev : ∀ x y, D'.dir x y = reverseDir u v D.dir x y :=
            fun _ _ => rfl
          have hpot :
              orientationPotential G a D' + 1 = orientationPotential G a D :=
            (reverse_potential_sub G a D D' u v harc hrev).2 heq
          have hlow :
              G.edgeFinset.card ≤ orientationPotential G a D' :=
            (unit_base_potential_bounds G D').2.1
          have hlt : orientationPotential G a D' < m := by omega
          obtain ⟨n, E, hn, hreach, hE⟩ :=
            ih (orientationPotential G a D') hlt D' rfl
          have hstep : ReversalReachable G a D D' 1 :=
            ReversalReachable.reverse (ReversalReachable.refl D) harc heq hrev
          have hreach' : ReversalReachable G a D E (n + 1) := by
            rw [Nat.add_comm n 1]
            exact reversalReachable_trans G a hstep hreach
          refine ⟨n + 1, E, ?_, hreach', hE⟩
          omega
        · let D' : Orientation G := reverseOrientation D ⟨huv.symm, hdir⟩
          have harc : D.IsArc v u := ⟨huv.symm, hdir⟩
          have hrev : ∀ x y, D'.dir x y = reverseDir v u D.dir x y :=
            fun _ _ => rfl
          have hpot :
              orientationPotential G a D' + 1 = orientationPotential G a D :=
            (reverse_potential_sub G a D D' v u harc hrev).2 heq.symm
          have hlow :
              G.edgeFinset.card ≤ orientationPotential G a D' :=
            (unit_base_potential_bounds G D').2.1
          have hlt : orientationPotential G a D' < m := by omega
          obtain ⟨n, E, hn, hreach, hE⟩ :=
            ih (orientationPotential G a D') hlt D' rfl
          have hstep : ReversalReachable G a D D' 1 :=
            ReversalReachable.reverse (ReversalReachable.refl D) harc heq.symm hrev
          have hreach' : ReversalReachable G a D E (n + 1) := by
            rw [Nat.add_comm n 1]
            exact reversalReachable_trans G a hstep hreach
          refine ⟨n + 1, E, ?_, hreach', hE⟩
          omega
  obtain ⟨n, D, hn, hreach, hadd⟩ :=
    hP (orientationPotential G a D₀) D₀ rfl
  exact ⟨n, D, hn, hreach, hadd⟩

/-- The corollary: starting from any orientation with unit base labels and
reversing arcs with equal endpoint neighbor sums, the process reaches an
additive coloring after at most
`|E(G)|((Δ(G) + 1)² - 1)` reversals. -/
theorem exists_bounded_reversal_process {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D₀ : Orientation G) :
    ∃ (n : ℕ) (D : Orientation G),
      n ≤ G.edgeFinset.card * ((maximumDegree G + 1) ^ 2 - 1) ∧
      ReversalReachable G (fun _ : V => 1) D₀ D n ∧
      AdditiveColoring G (orientationLabel G (fun _ : V => 1) D) := by
  obtain ⟨n, D, hn, hreach, hadd⟩ :=
    exists_bounded_reversal_process_aux G D₀
  have hbounds := unit_base_potential_bounds G D₀
  have hq : 1 ≤ (maximumDegree G + 1) ^ 2 :=
    Nat.succ_le_of_lt (Nat.pow_pos (Nat.succ_pos _))
  have hmul :
      G.edgeFinset.card * ((maximumDegree G + 1) ^ 2 - 1) +
          G.edgeFinset.card =
        G.edgeFinset.card * (maximumDegree G + 1) ^ 2 := by
    calc
      G.edgeFinset.card * ((maximumDegree G + 1) ^ 2 - 1) +
          G.edgeFinset.card
        = G.edgeFinset.card * (((maximumDegree G + 1) ^ 2 - 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
      _ = G.edgeFinset.card * (maximumDegree G + 1) ^ 2 := by
          rw [Nat.sub_add_cancel hq]
  refine ⟨n, D, ?_, hreach, hadd⟩
  omega


/-- Universal termination bound for the Corollary: every sequence of valid
equal-neighbor-sum arc reversals starting from any orientation `D₀` with unit
base labels decreases the potential by `n` and therefore has length at most
`|E(G)| * ((Δ(G) + 1)^2 - 1)`. -/
theorem reversalReachable_steps_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (D₀ D : Orientation G) (n : ℕ)
    (hreach : ReversalReachable G (fun _ => 1) D₀ D n) :
    orientationPotential G (fun _ => 1) D + n =
        orientationPotential G (fun _ => 1) D₀ ∧
      n ≤ G.edgeFinset.card * ((maximumDegree G + 1) ^ 2 - 1) := by
  have hpot :
      orientationPotential G (fun _ => 1) D + n =
        orientationPotential G (fun _ => 1) D₀ := by
    induction hreach with
    | refl => omega
    | reverse _ harc heq hrev ih =>
      have hdec := (reverse_potential_sub G (fun _ => 1) _ _ _ _ harc hrev).2 heq
      omega
  refine ⟨hpot, ?_⟩
  have hlo : G.edgeFinset.card ≤ orientationPotential G (fun _ => 1) D :=
    (unit_base_potential_bounds G D).2.1
  have hhi :
      orientationPotential G (fun _ => 1) D₀ ≤
        G.edgeFinset.card * (maximumDegree G + 1) ^ 2 :=
    (unit_base_potential_bounds G D₀).2.2
  have hge1 : 1 ≤ (maximumDegree G + 1) ^ 2 :=
    Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have hmul :
      G.edgeFinset.card * ((maximumDegree G + 1) ^ 2 - 1) + G.edgeFinset.card =
        G.edgeFinset.card * (maximumDegree G + 1) ^ 2 := by
    calc
      G.edgeFinset.card * ((maximumDegree G + 1) ^ 2 - 1) + G.edgeFinset.card
          = G.edgeFinset.card * (((maximumDegree G + 1) ^ 2 - 1) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
      _ = G.edgeFinset.card * (maximumDegree G + 1) ^ 2 := by
              rw [Nat.sub_add_cancel hge1]
  omega

private lemma completeGraph_neighborSum_eq_iff {n : ℕ}
    (f : Fin n → ℕ) (u v : Fin n) :
    neighborSum (SimpleGraph.completeGraph (Fin n)) f u =
        neighborSum (SimpleGraph.completeGraph (Fin n)) f v ↔
      f u = f v := by
  have hN : ∀ x : Fin n,
      (SimpleGraph.completeGraph (Fin n)).neighborFinset x =
        Finset.univ.erase x := by
    intro x
    ext w
    simp
  have hsum : ∀ x : Fin n,
      neighborSum (SimpleGraph.completeGraph (Fin n)) f x + f x =
        ∑ w : Fin n, f w := by
    intro x
    rw [neighborSum, hN x,
      Finset.sum_erase_add Finset.univ f (Finset.mem_univ x)]
  constructor
  · intro h
    have hu := hsum u
    have hv := hsum v
    omega
  · intro h
    have hu := hsum u
    have hv := hsum v
    omega

private lemma completeGraph_additiveColoring_injective {n : ℕ}
    {f : Fin n → ℕ}
    (hf : AdditiveColoring (SimpleGraph.completeGraph (Fin n)) f) :
    Function.Injective f := by
  intro u v h
  by_contra hne
  exact hf.2 u v hne
    ((completeGraph_neighborSum_eq_iff f u v).mpr h)

/-- The bound is tight: for every `Δ`, the complete graph on `Δ + 1` vertices
has additive chromatic number `Δ + 1`. -/
theorem additiveChromaticNumber_completeGraph (Δ : ℕ) :
    additiveChromaticNumber (SimpleGraph.completeGraph (Fin (Δ + 1))) = Δ + 1 := by
  let f₀ : Fin (Δ + 1) → ℕ := fun v => v.val + 1
  have hf₀ : AdditiveColoring
      (SimpleGraph.completeGraph (Fin (Δ + 1))) f₀ := by
    refine ⟨fun v => Nat.succ_pos v.val, ?_⟩
    intro u v hadj heq
    have hlabel : u.val + 1 = v.val + 1 :=
      (completeGraph_neighborSum_eq_iff f₀ u v).mp heq
    exact hadj.ne (Fin.ext (by omega))
  have hmem : Δ + 1 ∈
      {k : ℕ | 0 < k ∧
        ∃ f : Fin (Δ + 1) → ℕ,
          AdditiveColoring (SimpleGraph.completeGraph (Fin (Δ + 1))) f ∧
            ∀ v, f v ≤ k} := by
    refine ⟨Nat.succ_pos Δ, f₀, hf₀, fun v => ?_⟩
    exact Nat.succ_le_of_lt v.isLt
  unfold additiveChromaticNumber
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · obtain ⟨_, f, hf, hfb⟩ := Nat.sInf_mem ⟨Δ + 1, hmem⟩
    have hinj : Function.Injective f :=
      completeGraph_additiveColoring_injective hf
    let m : ℕ := sInf
        {k : ℕ | 0 < k ∧
          ∃ f : Fin (Δ + 1) → ℕ,
            AdditiveColoring (SimpleGraph.completeGraph (Fin (Δ + 1))) f ∧
              ∀ v, f v ≤ k}
    let g : Fin (Δ + 1) → Fin m := fun v =>
      ⟨f v - 1, by
        have hpos := hf.1 v
        have hle := hfb v
        omega⟩
    have hginj : Function.Injective g := by
      intro u v h
      have hsub : f u - 1 = f v - 1 := congrArg Fin.val h
      have hu := hf.1 u
      have hv := hf.1 v
      exact hinj (by omega)
    have hcard : Δ + 1 ≤ m := by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective g hginj
    exact hcard

end AdditiveChromatic

end Paper
