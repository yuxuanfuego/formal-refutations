module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic

/-!
# Power Domination, Forts, Maximum Observance, and PMU Cost Definitions (`arXiv:2601.19775`)

Pure-Mathlib definitions matching Bjorkman, English, and Koch,
*"Cost-Benefit Analysis for PMU Placement in Power Grids"* (`arXiv:2601.19775v1`, Jan 2026),
and matching character-for-character the corresponding definitions in Google DeepMind's
`PaperLib.Combinatorics.{Domination,GrundyDomination,PowerDomination}` and
`Papers.arxiv_2601_19775`.

All proofs in this file use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace Paper.PMU

open SimpleGraph

section CoreDefs

variable {V : Type*}

/-- The closed neighborhood `N[S] = N(S) ∪ S` of a vertex set `S` in `G`. -/
def setClosedNeighborSet (G : SimpleGraph V) (S : Set V) : Set V :=
  {u : V | ∃ v ∈ S, G.Adj v u} ∪ S

/-- `u` zero-forces `v` from observed set `B` in `G` iff `u ∈ B`, `v ∉ B`, `G.Adj u v`,
and `v` is the unique neighbor of `u` outside `B`. -/
def ZeroForces (G : SimpleGraph V) (B : Set V) (u v : V) : Prop :=
  u ∈ B ∧ v ∉ B ∧ G.Adj u v ∧ ∀ w, G.Adj u w → w ∉ B → w = v

/-- One parallel round of zero forcing on `B` in `G`. -/
def zeroForcingStep (G : SimpleGraph V) (B : Set V) : Set V :=
  B ∪ {v : V | ∃ u, ZeroForces G B u v}

/-- The zero-forcing closure (derived set) of `B` in `G`. -/
def zeroForcingClosure (G : SimpleGraph V) (B : Set V) : Set V :=
  ⋃ n : ℕ, (zeroForcingStep G)^[n] B

/-- The `k`-th stage of the power domination process starting from `S` in `G`. -/
def powerDomStep (G : SimpleGraph V) (S : Set V) (k : ℕ) : Set V :=
  (zeroForcingStep G)^[k] (setClosedNeighborSet G S)

/-- The power domination closure `Obs(G; S)` of a sensor set `S` in `G`. -/
def powerDomClosure (G : SimpleGraph V) (S : Set V) : Set V :=
  zeroForcingClosure G (setClosedNeighborSet G S)

/-- `S` is a power dominating set of `G` iff `Obs(G; S) = V`. -/
def IsPowerDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  powerDomClosure G S = Set.univ

/-- The power domination number `γ_P(G)` of `G`. -/
noncomputable def powerDomNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, IsPowerDominatingSet G S ∧ S.ncard = k}

/-- A fort `F` in `G`: a nonempty vertex set such that no vertex outside `F` has a unique
neighbor inside `F`. -/
def IsFort (G : SimpleGraph V) (F : Set V) : Prop :=
  F.Nonempty ∧ ∀ x, x ∉ F → ∀ y ∈ F, G.Adj x y → ∃ z ∈ F, z ≠ y ∧ G.Adj x z

/-- The minimum fort number `f̲(G)` of `G`. -/
noncomputable def minFortNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Set V, IsFort G F ∧ F.ncard = k}

/-- The maximum observance `maxObs(G; k)` achievable by a `k`-element sensor set in `G`. -/
noncomputable def powerDomMaxObs (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset V, S.card = k ∧ (powerDomClosure G (S : Set V)).ncard = m}

/-- The marginal observance `MObs(G; k) = maxObs(G; k) - maxObs(G; k - 1)`. -/
noncomputable def marginalObs (G : SimpleGraph V) (k : ℕ) : ℕ :=
  powerDomMaxObs G k - powerDomMaxObs G (k - 1)

/-- The PMU placement cost `C(G; S, β) = |S| + β * (|V| - |Obs(G; S)|)`. -/
noncomputable def pmuCost [Fintype V] (G : SimpleGraph V) (S : Finset V) (β : ℝ) : ℝ :=
  (S.card : ℝ) + β * ((Fintype.card V : ℝ) - ((powerDomClosure G (S : Set V)).ncard : ℝ))

/-- A sensor placement `S` is `β`-best in `G` iff it minimizes `pmuCost G · β` over all finsets. -/
def IsBetaBest [Fintype V] (G : SimpleGraph V) (β : ℝ) (S : Finset V) : Prop :=
  ∀ S' : Finset V, pmuCost G S β ≤ pmuCost G S' β

/-- **Section 4 Conjecture of Bjorkman–English–Koch (`arXiv:2601.19775v1`, Section 4)**,
formalized verbatim as `SimpleGraph.LargeMinFortMarginalObsConjecture` in Google DeepMind's
`PaperLib/Combinatorics/PowerDomination/Forts.lean:541`:
for every finite graph `G` with minimum fort number `f̲(G) ≥ 4`, every marginal observance step
`1 ≤ i ≤ γ_P(G)` increases the maximum observance by at least `4`. -/
def LargeMinFortMarginalObsConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    4 ≤ minFortNumber G → ∀ i : ℕ, 1 ≤ i → i ≤ powerDomNumber G →
      4 ≤ powerDomMaxObs G i - powerDomMaxObs G (i - 1)

end CoreDefs

section BasicLemmas

variable {V : Type*}

/-- Every element of `S` belongs to `setClosedNeighborSet G S`. -/
lemma subset_setClosedNeighborSet (G : SimpleGraph V) (S : Set V) :
    S ⊆ setClosedNeighborSet G S :=
  fun _ hv ↦ Or.inr hv

/-- Every vertex in `B` remains in `zeroForcingStep G B`. -/
lemma subset_zeroForcingStep (G : SimpleGraph V) (B : Set V) :
    B ⊆ zeroForcingStep G B :=
  fun _ hv ↦ Or.inl hv

/-- Every `k`-th stage of power domination is contained in `powerDomClosure G S`. -/
lemma powerDomStep_subset_powerDomClosure (G : SimpleGraph V) (S : Set V) (k : ℕ) :
    powerDomStep G S k ⊆ powerDomClosure G S :=
  Set.subset_iUnion (fun n ↦ (zeroForcingStep G)^[n] (setClosedNeighborSet G S)) k

/-- In particular, the closed neighborhood `N[S]` is contained in `powerDomClosure G S`. -/
lemma setClosedNeighborSet_subset_powerDomClosure (G : SimpleGraph V) (S : Set V) :
    setClosedNeighborSet G S ⊆ powerDomClosure G S :=
  powerDomStep_subset_powerDomClosure G S 0

/-- **Fort Barrier Step Lemma**: if `F` is a fort disjoint from `B`, then `F` remains disjoint
from `zeroForcingStep G B`. -/
lemma disjoint_zeroForcingStep_of_isFort {G : SimpleGraph V} {B F : Set V}
    (hF : IsFort G F) (hdisj : Disjoint B F) :
    Disjoint (zeroForcingStep G B) F := by
  rw [Set.disjoint_left] at hdisj ⊢
  intro v hv hvF
  rcases hv with hvB | ⟨u, huB, _, huv, huniq⟩
  · exact hdisj hvB hvF
  · have huF : u ∉ F := hdisj huB
    obtain ⟨z, hzF, hzv, huz⟩ := hF.2 u huF v hvF huv
    have hzB : z ∉ B := fun hzB ↦ hdisj hzB hzF
    exact hzv (huniq z huz hzB)

/-- **Fort Barrier Theorem**: if `F` is a fort disjoint from `N[S]`, then `F` is disjoint from
the entire power domination closure `Obs(G; S)`. -/
theorem disjoint_powerDomClosure_of_isFort {G : SimpleGraph V} {S F : Set V}
    (hF : IsFort G F) (hdisj : Disjoint (setClosedNeighborSet G S) F) :
    Disjoint (powerDomClosure G S) F := by
  rw [powerDomClosure, zeroForcingClosure, Set.disjoint_iUnion_left]
  intro n
  induction n with
  | zero => exact hdisj
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact disjoint_zeroForcingStep_of_isFort hF ih

/-- **Fort Barrier Cardinality Bound**: if `F` is a fort disjoint from `N[S]` in a finite graph,
then `|Obs(G; S)| + |F| ≤ |V|`. -/
theorem ncard_powerDomClosure_add_le_of_isFort [Fintype V] {G : SimpleGraph V} {S F : Set V}
    (hF : IsFort G F) (hdisj : Disjoint (setClosedNeighborSet G S) F) :
    (powerDomClosure G S).ncard + F.ncard ≤ Fintype.card V := by
  have hcl := disjoint_powerDomClosure_of_isFort hF hdisj
  have hunion : (powerDomClosure G S ∪ F).ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ (powerDomClosure G S ∪ F)) (Set.toFinite Set.univ)
  rwa [Set.ncard_union_eq hcl (Set.toFinite _) (Set.toFinite _)] at hunion

/-- Any `k`-element sensor set `S` gives a lower bound on `powerDomMaxObs G k`. -/
theorem le_powerDomMaxObs_of_card_eq [Fintype V] {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hcard : S.card = k) :
    (powerDomClosure G (S : Set V)).ncard ≤ powerDomMaxObs G k := by
  refine le_csSup ?_ ⟨S, hcard, rfl⟩
  refine ⟨Fintype.card V, ?_⟩
  rintro _ ⟨T, _, rfl⟩
  simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard (Set.subset_univ (powerDomClosure G (T : Set V))) (Set.toFinite Set.univ)

/-- A uniform upper bound on `|Obs(G; S)|` over all `k`-element finsets `S` bounds
`powerDomMaxObs G k` from above. -/
theorem powerDomMaxObs_le_of_forall {G : SimpleGraph V} {k M : ℕ}
    (hM : ∀ S : Finset V, S.card = k → (powerDomClosure G (S : Set V)).ncard ≤ M) :
    powerDomMaxObs G k ≤ M := by
  by_cases hne : {m : ℕ | ∃ S : Finset V, S.card = k ∧
      (powerDomClosure G (S : Set V)).ncard = m}.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨S, hcard, rfl⟩
    exact hM S hcard
  · classical
    rw [powerDomMaxObs, Set.not_nonempty_iff_eq_empty.mp hne,
      Nat.sSup_def (s := (∅ : Set ℕ)) ⟨0, fun _ h ↦ False.elim h⟩]
    exact (Nat.find_min' _ (m := 0) (fun _ h ↦ False.elim h)).trans (Nat.zero_le M)

/-- Any power dominating set `S` gives an upper bound `γ_P(G) ≤ |S|`. -/
theorem powerDomNumber_le_of_isPowerDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsPowerDominatingSet G S) : powerDomNumber G ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- If every power dominating set has cardinality at least `k`, then `k ≤ γ_P(G)`. -/
theorem le_powerDomNumber_of_forall {G : SimpleGraph V} {k : ℕ}
    (h : ∀ S : Set V, IsPowerDominatingSet G S → k ≤ S.ncard) :
    k ≤ powerDomNumber G := by
  have hne : {m : ℕ | ∃ S : Set V, IsPowerDominatingSet G S ∧ S.ncard = m}.Nonempty := by
    refine ⟨(Set.univ : Set V).ncard, Set.univ, ?_, rfl⟩
    rw [IsPowerDominatingSet]
    exact Set.eq_univ_of_univ_subset
      ((subset_setClosedNeighborSet G Set.univ).trans
        (setClosedNeighborSet_subset_powerDomClosure G Set.univ))
  obtain ⟨S, hS, hcard⟩ := Nat.sInf_mem hne
  rw [powerDomNumber, ← hcard]
  exact h S hS

/-- Any fort `F` gives an upper bound `f̲(G) ≤ |F|`. -/
theorem minFortNumber_le_of_isFort {G : SimpleGraph V} {F : Set V} (hF : IsFort G F) :
    minFortNumber G ≤ F.ncard :=
  Nat.sInf_le ⟨F, hF, rfl⟩

/-- On a nonempty finite graph, if every fort has cardinality at least `k`, then `k ≤ f̲(G)`. -/
theorem le_minFortNumber_of_forall [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : ∀ F : Set V, IsFort G F → k ≤ F.ncard) :
    k ≤ minFortNumber G := by
  have huniv : IsFort G Set.univ :=
    ⟨Set.univ_nonempty, fun x hx ↦ (hx (Set.mem_univ x)).elim⟩
  have hne : {m : ℕ | ∃ F : Set V, IsFort G F ∧ F.ncard = m}.Nonempty :=
    ⟨(Set.univ : Set V).ncard, Set.univ, huniv, rfl⟩
  obtain ⟨F, hF, hcard⟩ := Nat.sInf_mem hne
  rw [minFortNumber, ← hcard]
  exact h F hF

end BasicLemmas

end Paper.PMU
