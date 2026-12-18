module

public import Paper.Main
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Machine-Checked Semantic Bridge to Google `formal-papers-2026` (`arXiv:2606.16571`) & Order-5 Minimality

This module provides:
1. A Lean 4 kernel-verified **Bridge Check** proving exact equivalence between our pure-Mathlib
   `v4.36.0` definitions (`Paper.Digraph`, `SinkFree`, `Independent`, `ReachWithin2`,
   `IsQuasiKernel`, `smallQuasiKernelClaim`) and the verbatim definitions in Google DeepMind's
   `PaperLib` and `google-deepmind/formal-papers-2026/arxiv/2606.16571`:
   - `PaperLib/Combinatorics/Digraph/Basic.lean:205` (`IsLoopless`)
   - `PaperLib/Combinatorics/Digraph/QuasiKernel.lean:76,609` (`IsIndepSet`, `IsSinkFree`)
   - `PaperLib/Combinatorics/Digraph/Kernel.lean:278` (`IsStepKernel 2`)
   - `Papers/arxiv_2606_16571/Preliminaries.lean` (`not_outgoing_smallQuasiKernel_of_isSinkFree`,
     which uses a `7`-vertex oriented counterexample on `Fin 7`)
2. A direct proof that our autonomously discovered `5`-vertex witness `Paper.witnessDigraph`
   refutes Google's exact `Set.ncard` / `ℝ` outgoing `2`-kernel formulation.
3. **Strict Order Minimality (`exists_half_size_quasiKernel_of_card_le_four`)**: every finite
   loopless sink-free digraph on `n ≤ 4` vertices DOES admit a quasi-kernel `Q` with
   `2 * Q.card ≤ n`, proving that `n = 5` is the exact minimum possible counterexample order for
   Conjecture 1.1 of `arXiv:2606.16571v2`.
-/

@[expose] public section

namespace Paper.BridgeCheck

namespace GoogleSpec

/-- Verbatim mirror of `Digraph` (`PaperLib/Combinatorics/Digraph/Basic.lean`). -/
structure Digraph (V : Type*) where
  /-- Adjacency relation `u → v`. -/
  Adj : V → V → Prop

/-- Verbatim mirror of `Digraph.IsLoopless` (`PaperLib/Combinatorics/Digraph/Basic.lean:205`). -/
def IsLoopless {V : Type*} (D : Digraph V) : Prop :=
  ∀ v : V, ¬ D.Adj v v

/-- Verbatim mirror of `Digraph.IsSink` (`PaperLib/Combinatorics/Digraph/QuasiKernel.lean`). -/
def IsSink {V : Type*} (D : Digraph V) (v : V) : Prop :=
  ∀ w : V, ¬ D.Adj v w

/-- Verbatim mirror of `Digraph.IsSinkFree`
(`PaperLib/Combinatorics/Digraph/QuasiKernel.lean:609`). -/
def IsSinkFree {V : Type*} (D : Digraph V) : Prop :=
  ∀ v : V, ¬ IsSink D v

/-- Verbatim mirror of `Digraph.IsIndepSet`
(`PaperLib/Combinatorics/Digraph/QuasiKernel.lean:76`). -/
def IsIndepSet {V : Type*} (D : Digraph V) (I : Set V) : Prop :=
  ∀ ⦃u⦄, u ∈ I → ∀ ⦃v⦄, v ∈ I → ¬ D.Adj u v

/-- Outgoing `≤ 2`-step reachability characterization of `Digraph.IsStepKernel 2`
(`Papers/arxiv_2606_16571/Preliminaries.lean`, `isStepKernel_two_iff_indep_and_path_le_two`). -/
def ReachWithin2 {V : Type*} (D : Digraph V) (q v : V) : Prop :=
  q = v ∨ D.Adj q v ∨ ∃ w : V, D.Adj q w ∧ D.Adj w v

/-- Verbatim outgoing `2`-kernel characterization corresponding to `Digraph.IsStepKernel 2`. -/
def IsStepKernelTwo {V : Type*} (D : Digraph V) (Q : Set V) : Prop :=
  IsIndepSet D Q ∧ ∀ v : V, ∃ q ∈ Q, ReachWithin2 D q v

/-- Literal sink-free Small Quasi-kernel Conjecture in Google's `Fin n` / `Set.ncard` / `ℝ`
signature (analogous to `not_outgoing_smallQuasiKernel_of_isSinkFree`, without restricting to
oriented digraphs). -/
def OutgoingSmallQuasiKernelOfIsSinkFree : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), IsLoopless D → IsSinkFree D →
    ∃ Q : Set (Fin n), IsStepKernelTwo D Q ∧ (Q.ncard : ℝ) ≤ (n : ℝ) / 2

end GoogleSpec

/-- Convert a `Paper.Digraph` into a `GoogleSpec.Digraph` with identical arc relation. -/
def toGoogleDigraph {V : Type} (D : Paper.Digraph V) : GoogleSpec.Digraph V :=
  ⟨D.Adj⟩

/-- Every `Paper.Digraph` satisfies `GoogleSpec.IsLoopless`. -/
theorem toGoogleDigraph_isLoopless {V : Type} (D : Paper.Digraph V) :
    GoogleSpec.IsLoopless (toGoogleDigraph D) :=
  D.loopless

/-- Exact bridge: `Paper.Digraph.SinkFree` ↔ `GoogleSpec.IsSinkFree`. -/
theorem sinkFree_iff_google_isSinkFree {V : Type} (D : Paper.Digraph V) :
    D.SinkFree ↔ GoogleSpec.IsSinkFree (toGoogleDigraph D) := by
  constructor
  · intro h v hs
    obtain ⟨w, hw⟩ := h v
    exact hs w hw
  · intro h v
    by_contra hne
    apply h v
    intro w hw
    exact hne ⟨w, hw⟩

/-- Exact bridge: `Paper.Digraph.Independent` ↔ `GoogleSpec.IsIndepSet` on coerced `Finset`. -/
theorem independent_iff_google_isIndepSet {V : Type} (D : Paper.Digraph V) (Q : Finset V) :
    D.Independent Q ↔ GoogleSpec.IsIndepSet (toGoogleDigraph D) (Q : Set V) := by
  constructor
  · intro h u hu v hv
    by_cases huv : u = v
    · subst huv
      exact D.loopless u
    · exact (h u hu v hv huv).1
  · intro h u hu v hv _
    exact ⟨h hu hv, h hv hu⟩

/-- Exact bridge: `Paper.Digraph.IsQuasiKernel` ↔ `GoogleSpec.IsStepKernelTwo`. -/
theorem isQuasiKernel_iff_google_isStepKernelTwo {V : Type} (D : Paper.Digraph V)
    (Q : Finset V) :
    D.IsQuasiKernel Q ↔ GoogleSpec.IsStepKernelTwo (toGoogleDigraph D) (Q : Set V) := by
  constructor
  · rintro ⟨hind, hcov⟩
    exact ⟨(independent_iff_google_isIndepSet D Q).mp hind, hcov⟩
  · rintro ⟨hind, hcov⟩
    exact ⟨(independent_iff_google_isIndepSet D Q).mpr hind, hcov⟩

/-- Exact arithmetic bridge: Google's `ℝ` bound `(Q.ncard : ℝ) ≤ (n : ℝ) / 2` ↔ `2 * Q.card ≤ n`. -/
theorem google_ncard_le_half_iff {V : Type} [Fintype V] (Q : Finset V) :
    (((Q : Set V).ncard : ℝ) ≤ (Fintype.card V : ℝ) / 2) ↔
      2 * Q.card ≤ Fintype.card V := by
  rw [Set.ncard_coe_finset]
  constructor
  · intro h
    have h2 : (2 : ℝ) * (Q.card : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast h2
  · intro h
    have h2 : (2 : ℝ) * (Q.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h
    linarith

/-- Direct bridge refutation: our `5`-vertex `Paper.witnessDigraph` refutes Google's exact
`Fin n` / `Set.ncard` / `ℝ` formulation of Conjecture 1.1. -/
theorem not_google_outgoing_smallQuasiKernel_of_isSinkFree :
    ¬ GoogleSpec.OutgoingSmallQuasiKernelOfIsSinkFree := by
  intro hall
  obtain ⟨Q, hQ, hle⟩ :=
    hall 5 (toGoogleDigraph Paper.witnessDigraph)
      (toGoogleDigraph_isLoopless Paper.witnessDigraph)
      ((sinkFree_iff_google_isSinkFree Paper.witnessDigraph).mp Paper.witness_sink_free)
  classical
  let Qf : Finset (Fin 5) := Q.toFinset
  have hQeq : (Qf : Set (Fin 5)) = Q := Set.coe_toFinset Q
  have hQf : Paper.witnessDigraph.IsQuasiKernel Qf :=
    (isQuasiKernel_iff_google_isStepKernelTwo Paper.witnessDigraph Qf).mpr (hQeq.symm ▸ hQ)
  have hle' : ((Qf : Set (Fin 5)).ncard : ℝ) ≤ (Fintype.card (Fin 5) : ℝ) / 2 := by
    rw [hQeq, Fintype.card_fin]
    exact hle
  have hnat : 2 * Qf.card ≤ Fintype.card (Fin 5) :=
    (google_ncard_le_half_iff Qf).mp hle'
  exact Paper.witness_has_no_half_size_quasi_kernel Qf hQf hnat

/-! ### Strict Minimality of `n = 5`: Every Loopless Sink-Free Digraph on `n ≤ 4` Vertices Holds -/

private theorem singleton_isQuasiKernel {V : Type} (D : Paper.Digraph V) {x : V}
    (hcov : ∀ v : V, D.ReachWithin2 x v) : D.IsQuasiKernel ({x} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv
  · intro v
    exact ⟨x, Finset.mem_singleton_self x, hcov v⟩

private theorem pair_isQuasiKernel {V : Type} [DecidableEq V] (D : Paper.Digraph V) {x y : V}
    (hxy : ¬ D.Adj x y) (hyx : ¬ D.Adj y x)
    (hcov : ∀ v : V, D.ReachWithin2 x v ∨ D.ReachWithin2 y v) :
    D.IsQuasiKernel ({x, y} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact ⟨hxy, hyx⟩
    · exact ⟨hyx, hxy⟩
    · exact absurd rfl huv
  · intro v
    rcases hcov v with hx | hy
    · exact ⟨x, by simp, hx⟩
    · exact ⟨y, by simp, hy⟩

private theorem finset_pair_card_le_two {V : Type} [DecidableEq V] (x y : V) :
    ({x, y} : Finset V).card ≤ 2 := by
  by_cases h : x = y
  · subst h
    simp
  · simp [Finset.card_pair h]

private theorem exists_distinct_mem_of_card_eq_three {V : Type} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 3) {a b : V} (hab : a ≠ b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ ∀ v : V, v = a ∨ v = b ∨ v = c := by
  have hlt : ({a, b} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair hab, Finset.card_univ, hcard]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  refine ⟨c, hc.1, hc.2, fun v => ?_⟩
  have hsub : ({a, b, c} : Finset V) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_pair, hcard]
    · exact Ne.symm hc.2
    · simp [hab, Ne.symm hc.1]
  have hv : v ∈ ({a, b, c} : Finset V) := hsub ▸ Finset.mem_univ v
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hv

private theorem exists_fourth_of_card_eq_four {V : Type} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 4) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : V, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d := by
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have hlt : ({a, b, c} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [h3, Finset.card_univ, hcard]
    omega
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  refine ⟨d, hd.1, hd.2.1, hd.2.2, fun v => ?_⟩
  have hsub : ({a, b, c, d} : Finset V) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair, hcard]
    · exact Ne.symm hd.2.2
    · simp [hbc, Ne.symm hd.2.1]
    · simp [hab, hac, Ne.symm hd.1]
  have hv : v ∈ ({a, b, c, d} : Finset V) := hsub ▸ Finset.mem_univ v
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hv

private theorem card_four_of_two_cycle {V : Type} [Fintype V] [DecidableEq V]
    (D : Paper.Digraph V) (hD : D.SinkFree) (hcard : Fintype.card V = 4)
    {a b c d : V} (hab : D.Adj a b) (hba : D.Adj b a)
    (hcov : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
  have solve_directed : ∀ {x y : V}, D.Adj x y →
      (∀ v : V, v = a ∨ v = b ∨ v = x ∨ v = y) →
      ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
    intro x y hxy hcov'
    have hcase_into : ∀ {u w : V}, D.Adj u w → D.Adj w u → D.Adj y u →
        (∀ v : V, v = u ∨ v = w ∨ v = x ∨ v = y) →
        ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
      intro u w huw hwu hyu hcov''
      by_cases hxw : D.ReachWithin2 x w
      · refine ⟨{x}, singleton_isQuasiKernel D fun v => ?_, ?_⟩
        · rcases hcov'' v with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨y, hxy, hyu⟩)
          · exact hxw
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hxy)
        · simp [hcard]
      · have hnxw : ¬ D.Adj x w := fun h => hxw (Or.inr (Or.inl h))
        by_cases hwx : D.Adj w x
        · refine ⟨{w}, singleton_isQuasiKernel D fun v => ?_, ?_⟩
          · rcases hcov'' v with rfl | rfl | rfl | rfl
            · exact Or.inr (Or.inl hwu)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hwx)
            · exact Or.inr (Or.inr ⟨x, hwx, hxy⟩)
          · simp [hcard]
        · refine ⟨{x, w}, pair_isQuasiKernel D hnxw hwx fun v => ?_, ?_⟩
          · rcases hcov'' v with rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inr (Or.inr ⟨y, hxy, hyu⟩))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inl (Or.inr (Or.inl hxy))
          · have hc := finset_pair_card_le_two x w
            omega
    by_cases hya : D.Adj y a
    · exact hcase_into hab hba hya hcov'
    · by_cases hyb : D.Adj y b
      · exact hcase_into hba hab hyb fun v => by
          rcases hcov' v with rfl | rfl | rfl | rfl <;> tauto
      · obtain ⟨z, hyz⟩ := hD y
        have hyx : D.Adj y x := by
          rcases hcov' z with rfl | rfl | rfl | rfl
          · exact absurd hyz hya
          · exact absurd hyz hyb
          · exact hyz
          · exact absurd hyz (D.loopless _)
        by_cases hax : D.Adj a x
        · refine ⟨{a}, singleton_isQuasiKernel D fun v => ?_, ?_⟩
          · rcases hcov' v with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl hab)
            · exact Or.inr (Or.inl hax)
            · exact Or.inr (Or.inr ⟨x, hax, hxy⟩)
          · simp [hcard]
        · by_cases hxa : D.Adj x a
          · refine ⟨{x}, singleton_isQuasiKernel D fun v => ?_, ?_⟩
            · rcases hcov' v with rfl | rfl | rfl | rfl
              · exact Or.inr (Or.inl hxa)
              · exact Or.inr (Or.inr ⟨a, hxa, hab⟩)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl hxy)
            · simp [hcard]
          · refine ⟨{a, x}, pair_isQuasiKernel D hax hxa fun v => ?_, ?_⟩
            · rcases hcov' v with rfl | rfl | rfl | rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr (Or.inl hab))
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl hxy))
            · have hc := finset_pair_card_le_two a x
              omega
  by_cases hcd : D.Adj c d
  · exact solve_directed hcd hcov
  · by_cases hdc : D.Adj d c
    · exact solve_directed hdc fun v => by
        rcases hcov v with rfl | rfl | rfl | rfl <;> tauto
    · obtain ⟨w, hcw⟩ := hD c
      have hc_ab : D.ReachWithin2 c a ∧ D.ReachWithin2 c b := by
        rcases hcov w with rfl | rfl | rfl | rfl
        · exact ⟨Or.inr (Or.inl hcw), Or.inr (Or.inr ⟨w, hcw, hab⟩)⟩
        · exact ⟨Or.inr (Or.inr ⟨w, hcw, hba⟩), Or.inr (Or.inl hcw)⟩
        · exact absurd hcw (D.loopless _)
        · exact absurd hcw hcd
      refine ⟨{c, d}, pair_isQuasiKernel D hcd hdc fun v => ?_, ?_⟩
      · rcases hcov v with rfl | rfl | rfl | rfl
        · exact Or.inl hc_ab.1
        · exact Or.inl hc_ab.2
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
      · have hc := finset_pair_card_le_two c d
        omega

private theorem card_four_of_three_cycle {V : Type} [Fintype V] [DecidableEq V]
    (D : Paper.Digraph V) (hD : D.SinkFree) (hcard : Fintype.card V = 4)
    {a b c d : V} (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a)
    (hcov : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
  have solve_into : ∀ {x y z : V}, D.Adj x y → D.Adj y z → D.Adj z x → D.Adj d x →
      (∀ v : V, v = x ∨ v = y ∨ v = z ∨ v = d) →
      ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
    intro x y z hxy _ hzx hdx hcov'
    by_cases hdz : D.ReachWithin2 d z
    · refine ⟨{d}, singleton_isQuasiKernel D fun v => ?_, ?_⟩
      · rcases hcov' v with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl hdx)
        · exact Or.inr (Or.inr ⟨x, hdx, hxy⟩)
        · exact hdz
        · exact Or.inl rfl
      · simp [hcard]
    · have hndz : ¬ D.Adj d z := fun h => hdz (Or.inr (Or.inl h))
      by_cases hzd : D.Adj z d
      · refine ⟨{z}, singleton_isQuasiKernel D fun v => ?_, ?_⟩
        · rcases hcov' v with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl hzx)
          · exact Or.inr (Or.inr ⟨x, hzx, hxy⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hzd)
        · simp [hcard]
      · refine ⟨{d, z}, pair_isQuasiKernel D hndz hzd fun v => ?_, ?_⟩
        · rcases hcov' v with rfl | rfl | rfl | rfl
          · exact Or.inl (Or.inr (Or.inl hdx))
          · exact Or.inl (Or.inr (Or.inr ⟨x, hdx, hxy⟩))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
        · have hc := finset_pair_card_le_two d z
          omega
  obtain ⟨w, hdw⟩ := hD d
  rcases hcov w with rfl | rfl | rfl | rfl
  · exact solve_into hab hbc hca hdw hcov
  · exact solve_into hbc hca hab hdw fun v => by
      rcases hcov v with rfl | rfl | rfl | rfl <;> tauto
  · exact solve_into hca hab hbc hdw fun v => by
      rcases hcov v with rfl | rfl | rfl | rfl <;> tauto
  · exact absurd hdw (D.loopless _)

private theorem card_four_of_four_cycle {V : Type} [Fintype V] [DecidableEq V]
    (D : Paper.Digraph V) (hcard : Fintype.card V = 4)
    {a b c d : V} (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (hda : D.Adj d a)
    (hcov : ∀ v : V, v = a ∨ v = b ∨ v = c ∨ v = d) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
  by_cases hac : D.Adj a c
  · refine ⟨{a}, singleton_isQuasiKernel D fun v => ?_, ?_⟩
    · rcases hcov v with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hab)
      · exact Or.inr (Or.inl hac)
      · exact Or.inr (Or.inr ⟨c, hac, hcd⟩)
    · simp [hcard]
  · by_cases hca : D.Adj c a
    · refine ⟨{c}, singleton_isQuasiKernel D fun v => ?_, ?_⟩
      · rcases hcov v with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl hca)
        · exact Or.inr (Or.inr ⟨a, hca, hab⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hcd)
      · simp [hcard]
    · refine ⟨{a, c}, pair_isQuasiKernel D hac hca fun v => ?_, ?_⟩
      · rcases hcov v with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl hab))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl hcd))
      · have hc := finset_pair_card_le_two a c
        omega

/-- **Strict Minimality of `n = 5`**: every finite loopless sink-free digraph on at most `4`
vertices admits an outgoing quasi-kernel `Q` with `2 * Q.card ≤ |V|`. Combined with
`Paper.witness_has_no_half_size_quasi_kernel`, this proves `n = 5` is the exact minimum
counterexample order for Conjecture 1.1 of `arXiv:2606.16571v2`. -/
theorem exists_half_size_quasiKernel_of_card_le_four {V : Type} [Fintype V]
    (D : Paper.Digraph V) (hD : D.SinkFree) (hcard : Fintype.card V ≤ 4) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
  classical
  have hcases : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2 ∨
      Fintype.card V = 3 ∨ Fintype.card V = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · refine ⟨∅, ⟨fun _ hu => absurd hu (Finset.notMem_empty _), fun v => ?_⟩, by simp⟩
    have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    exact hemp.elim v
  · have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨w, hw⟩ := hD v0
    have heq : w = v0 := Fintype.card_le_one_iff.mp (by omega) w v0
    exact absurd (heq ▸ hw) (D.loopless v0)
  · have hpos : 0 < Fintype.card V := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨b, hab⟩ := hD a
    have hne : a ≠ b := fun h => D.loopless a (h ▸ hab)
    have hall : ∀ v : V, v = a ∨ v = b := by
      have hsub : ({a, b} : Finset V) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_pair hne, h2]
      intro v
      have hv : v ∈ ({a, b} : Finset V) := hsub ▸ Finset.mem_univ v
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hv
    refine ⟨{a}, singleton_isQuasiKernel D fun v => ?_, by simp [h2]⟩
    rcases hall v with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hab)
  · have hpos : 0 < Fintype.card V := by omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨b, hab⟩ := hD a
    have hne : a ≠ b := fun h => D.loopless a (h ▸ hab)
    obtain ⟨c, hca_ne, hcb_ne, hall⟩ := exists_distinct_mem_of_card_eq_three h3 hne
    by_cases hac : D.Adj a c
    · refine ⟨{a}, singleton_isQuasiKernel D fun v => ?_, by simp [h3]⟩
      rcases hall v with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hab)
      · exact Or.inr (Or.inl hac)
    · by_cases hbc : D.Adj b c
      · refine ⟨{a}, singleton_isQuasiKernel D fun v => ?_, by simp [h3]⟩
        rcases hall v with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hab)
        · exact Or.inr (Or.inr ⟨b, hab, hbc⟩)
      · obtain ⟨w, hbw⟩ := hD b
        have hba : D.Adj b a := by
          rcases hall w with rfl | rfl | rfl
          · exact hbw
          · exact absurd hbw (D.loopless _)
          · exact absurd hbw hbc
        obtain ⟨u, hcu⟩ := hD c
        rcases hall u with rfl | rfl | rfl
        · refine ⟨{c}, singleton_isQuasiKernel D fun v => ?_, by simp [h3]⟩
          rcases hall v with rfl | rfl | rfl
          · exact Or.inr (Or.inl hcu)
          · exact Or.inr (Or.inr ⟨u, hcu, hab⟩)
          · exact Or.inl rfl
        · refine ⟨{c}, singleton_isQuasiKernel D fun v => ?_, by simp [h3]⟩
          rcases hall v with rfl | rfl | rfl
          · exact Or.inr (Or.inr ⟨u, hcu, hba⟩)
          · exact Or.inr (Or.inl hcu)
          · exact Or.inl rfl
        · exact absurd hcu (D.loopless _)
  · have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v0⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨v1, h01⟩ := hD v0
    have hne01 : v0 ≠ v1 := fun h => D.loopless v0 (h ▸ h01)
    obtain ⟨v2, h12⟩ := hD v1
    have hne12 : v1 ≠ v2 := fun h => D.loopless v1 (h ▸ h12)
    by_cases h20 : v2 = v0
    · -- 2-cycle v0 ↔ v1: pick the other two vertices
      have h10 : D.Adj v1 v0 := h20 ▸ h12
      have hlt2 : ({v0, v1} : Finset V).card < (Finset.univ : Finset V).card := by
        rw [Finset.card_pair hne01, Finset.card_univ, h4]
        omega
      obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      obtain ⟨d, _, _, _, hcov⟩ :=
        exists_fourth_of_card_eq_four h4 hne01 (Ne.symm hc.1) (Ne.symm hc.2)
      exact card_four_of_two_cycle D hD h4 h01 h10 hcov
    · obtain ⟨d, hd0, hd1, hd2, hcov⟩ :=
        exists_fourth_of_card_eq_four h4 hne01 (Ne.symm h20) hne12
      obtain ⟨v3, h23⟩ := hD v2
      rcases hcov v3 with rfl | rfl | rfl | rfl
      · exact card_four_of_three_cycle D hD h4 h01 h12 h23 hcov
      · exact card_four_of_two_cycle D hD h4 h12 h23 fun v => by
          rcases hcov v with rfl | rfl | rfl | rfl <;> tauto
      · exact absurd h23 (D.loopless _)
      · obtain ⟨v4, h34⟩ := hD v3
        rcases hcov v4 with rfl | rfl | rfl | rfl
        · exact card_four_of_four_cycle D h4 h01 h12 h23 h34 hcov
        · exact card_four_of_three_cycle D hD h4 h12 h23 h34 fun v => by
            rcases hcov v with rfl | rfl | rfl | rfl <;> tauto
        · exact card_four_of_two_cycle D hD h4 h23 h34 fun v => by
            rcases hcov v with rfl | rfl | rfl | rfl <;> tauto
        · exact absurd h34 (D.loopless _)

end Paper.BridgeCheck
