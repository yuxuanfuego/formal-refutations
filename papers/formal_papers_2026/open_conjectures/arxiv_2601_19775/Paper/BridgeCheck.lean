module

public import Paper.Main
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card

@[expose] public section

namespace Paper.BridgeCheck

namespace GoogleVerbatim

namespace SimpleGraph
/-- The closed neighborhood $N[S] = N(S) \cup S$ of a vertex set `S`. -/
def setClosedNeighborSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  (⋃ u ∈ S, G.neighborSet u) ∪ S
/-- Vertex `u` **zero-forces** `v` in `G` with respect to the currently colored set `B` if `u ∈ B`,
`v ∉ B`, `u` is adjacent to `v`, and `v` is the unique neighbor of `u` outside `B`. -/
def ZeroForces {V : Type*} (G : SimpleGraph V) (B : Set V) (u v : V) : Prop :=
  u ∈ B ∧ v ∉ B ∧ G.Adj u v ∧ ∀ w : V, G.Adj u w → w ∉ B → w = v
/-- One synchronous round of the zero forcing color-change rule from `B` in `G`. -/
def zeroForcingStep {V : Type*} (G : SimpleGraph V) (B : Set V) : Set V :=
  B ∪ {v : V | ∃ u, ZeroForces G B u v}
/-- The **zero forcing closure** (derived set) of `B` in `G`: the union of all finite iterates of
`SimpleGraph.zeroForcingStep`. -/
def zeroForcingClosure {V : Type*} (G : SimpleGraph V) (B : Set V) : Set V :=
  ⋃ n : ℕ, (zeroForcingStep G)^[n] B
/-- The `k`-th stage of the power domination process starting from `S` in `G`: the `k`-fold
iterate of `SimpleGraph.zeroForcingStep` applied to the closed neighborhood $N[S]$. -/
def powerDomStep {V : Type*} (G : SimpleGraph V) (S : Set V) (k : ℕ) : Set V :=
  (zeroForcingStep G)^[k] (setClosedNeighborSet G S)
/-- The **power domination closure** (monitored vertex set) of `S` in `G`: the zero forcing closure
of the closed neighborhood $N[S]$. -/
def powerDomClosure {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  zeroForcingClosure G (setClosedNeighborSet G S)
/-- A vertex set `S` is a **power dominating set** of `G` if its power domination closure equals
`Set.univ`. -/
def IsPowerDominatingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  powerDomClosure G S = Set.univ
/-- The **power domination number** $\gamma_P(G)$ of a graph `G`: the minimum cardinality of a
power dominating set in `G` (meaningful for `[Finite V]`, where `Set.ncard` agrees with finite
cardinality). -/
noncomputable def powerDomNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Set V, IsPowerDominatingSet G S ∧ S.ncard = k}
/-- The **maximum observance** $\mathrm{maxObs}(G; k)$ of `G` with `k` sensors: the maximum
cardinality of `G.powerDomClosure S` over all `k`-element vertex finsets `S`. -/
noncomputable def powerDomMaxObs {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset V, S.card = k ∧ (powerDomClosure G (S : Set V)).ncard = m}

/-- A nonempty vertex set `F` is a **fort** of `G` if no vertex outside `F` has a unique
neighbor in `F` (equivalently, every neighbor `y ∈ F` of `x ∉ F` is accompanied by another
neighbor `z ∈ F`, `z ≠ y`, of `x`). -/
def IsFort {V : Type*} (G : SimpleGraph V) (F : Set V) : Prop :=
  F.Nonempty ∧ ∀ x, x ∉ F → ∀ y ∈ F, G.Adj x y → ∃ z ∈ F, z ≠ y ∧ G.Adj x z
/-- The **minimum fort number** $\underline{f}(G)$ of `G`: the minimum cardinality of a fort
in `G`. -/
noncomputable def minFortNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Set V, IsFort G F ∧ F.ncard = k}
/-- The **marginal observance** `MObs(G; k) = maxObs(G; k) - maxObs(G; k - 1)`. -/
noncomputable def marginalObs {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  powerDomMaxObs G k - powerDomMaxObs G (k - 1)
/-- **Large-Minimum-Fort Marginal Observance Conjecture**: for every finite graph `G` with
minimum fort number at least `4`, every marginal observance step `1 ≤ i ≤ γ_P(G)` increases the
maximum observance by at least `4`. -/
def LargeMinFortMarginalObsConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    4 ≤ Paper.BridgeCheck.GoogleVerbatim.SimpleGraph.minFortNumber G →
      ∀ i : ℕ, 1 ≤ i →
        i ≤ Paper.BridgeCheck.GoogleVerbatim.SimpleGraph.powerDomNumber G →
          4 ≤ Paper.BridgeCheck.GoogleVerbatim.SimpleGraph.powerDomMaxObs G i -
            Paper.BridgeCheck.GoogleVerbatim.SimpleGraph.powerDomMaxObs G (i - 1)

end SimpleGraph

/-- The verbatim upstream large-minimum-fort marginal-observance conjecture. -/
abbrev LargeMinFortMarginalObsConjecture : Prop :=
  GoogleVerbatim.SimpleGraph.LargeMinFortMarginalObsConjecture

end GoogleVerbatim
private abbrev _root_.SimpleGraph.setNeighborSet {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Set V :=
  ⋃ u ∈ S, G.neighborSet u

private lemma mem_setNeighborSet {V : Type*} (G : SimpleGraph V) (S : Set V) (v : V) :
    v ∈ G.setNeighborSet S ↔ ∃ u ∈ S, G.Adj u v := by
  change v ∈ ⋃ u ∈ S, G.neighborSet u ↔ ∃ u ∈ S, G.Adj u v
  constructor
  · intro hv
    rcases Set.mem_iUnion₂.mp hv with ⟨u, hu, huv⟩
    exact ⟨u, hu, (G.mem_neighborSet u v).mp huv⟩
  · rintro ⟨u, hu, huv⟩
    exact Set.mem_iUnion₂.mpr
      ⟨u, ⟨hu, (G.mem_neighborSet u v).mpr huv⟩⟩
/-- The local finset closed neighborhood agrees with the verbatim set closed neighborhood. -/
theorem closedNeighborhood_eq_setClosedNeighborSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (Paper.closedNeighborhood G S : Set V) =
      GoogleVerbatim.SimpleGraph.setClosedNeighborSet G (S : Set V) := by
  ext v
  simp only [Paper.closedNeighborhood, GoogleVerbatim.SimpleGraph.setClosedNeighborSet,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
  constructor
  · rintro (hv | ⟨u, hu, huv⟩)
    · exact Or.inr hv
    · exact Or.inl (Set.mem_iUnion₂.mpr
        ⟨u, hu, (G.mem_neighborSet u v).mpr huv⟩)
  · rintro (hv | hv)
    · rcases Set.mem_iUnion₂.mp hv with ⟨u, hu, huv⟩
      exact Or.inr ⟨u, hu, (G.mem_neighborSet u v).mp huv⟩
    · exact Or.inl hv
theorem zeroForces_iff_isForceable {V : Type*}
    (G : SimpleGraph V) (B : Finset V) (u v : V) :
    GoogleVerbatim.SimpleGraph.ZeroForces G (B : Set V) u v ↔
      u ∈ B ∧ G.Adj u v ∧ Paper.IsForceable G B v ∧
        ∀ z, G.Adj u z → z ∉ B → z = v := by
  unfold GoogleVerbatim.SimpleGraph.ZeroForces
  constructor
  · rintro ⟨hu, hv, huv, huniq⟩
    have huB : u ∈ B := Finset.mem_coe.mp hu
    have hvB : v ∉ B := fun h => hv (Finset.mem_coe.mpr h)
    have huniqB : ∀ z, G.Adj u z → z ∉ B → z = v :=
      fun z hadj hz => huniq z hadj (fun h => hz (Finset.mem_coe.mp h))
    exact ⟨huB, huv, ⟨hvB, u, huB, huv, huniqB⟩, huniqB⟩
  · rintro ⟨hu, huv, hF, huniq⟩
    obtain ⟨hv, _⟩ := hF
    refine ⟨Finset.mem_coe.mpr hu, fun h => hv (Finset.mem_coe.mp h), huv, ?_⟩
    intro z hadj hz
    exact huniq z hadj (fun h => hz (Finset.mem_coe.mpr h))
/-- One local batch forcing step agrees with one verbatim synchronous zero-forcing step. -/
theorem zeroForcingStep_coe_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    GoogleVerbatim.SimpleGraph.zeroForcingStep G (B : Set V) =
      (Paper.forceStep G B : Set V) := by
  ext v
  simp only [GoogleVerbatim.SimpleGraph.zeroForcingStep, Paper.forceStep,
    Set.mem_union, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_coe]
  constructor
  · rintro (hv | ⟨u, hu, hv, huv, huniq⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨hv, u, hu, huv, huniq⟩
  · rintro (hv | ⟨hv, u, hu, huv, huniq⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨u, hu, hv, huv, huniq⟩

private lemma forceStep_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    B ⊆ Paper.forceStep G B :=
  Finset.subset_union_left

private lemma forceStep_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B B' : Finset V} (h : B ⊆ B') :
    Paper.forceStep G B ⊆ Paper.forceStep G B' := by
  intro y hy
  simp only [Paper.forceStep, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hy ⊢
  rcases hy with hyB | hyf
  · exact Or.inl (h hyB)
  · rcases hyf with ⟨hyB, x, hxB, hxy, huniq⟩
    by_cases hyB' : y ∈ B'
    · exact Or.inl hyB'
    · exact Or.inr ⟨hyB', x, h hxB, hxy, fun z hz hzB' =>
        huniq z hz (fun hzB => hzB' (h hzB))⟩

private lemma iterate_forceStep_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (n : ℕ) :
    B ⊆ (Paper.forceStep G)^[n] B := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (forceStep_subset G _)

private lemma iterate_forceStep_mono {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B B' : Finset V} (h : B ⊆ B') (n : ℕ) :
    (Paper.forceStep G)^[n] B ⊆ (Paper.forceStep G)^[n] B' := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact forceStep_mono G ih

private lemma iterate_eq_of_fixed {V : Type*} (f : Finset V → Finset V) {B : Finset V}
    (h : f B = B) (n : ℕ) : f^[n] B = B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h]
private lemma forceStep_iterate_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (k : ℕ) :
    (Paper.forceStep G)^[k] B ⊆ (Paper.forceStep G)^[k + 1] B := by
  rw [Function.iterate_succ_apply]
  exact iterate_forceStep_mono G (forceStep_subset G B) k

private lemma forceStep_iterate_eq_of_eq_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) {k : ℕ}
    (h : (Paper.forceStep G)^[k] B = (Paper.forceStep G)^[k + 1] B) (m : ℕ) :
    (Paper.forceStep G)^[k + m] B = (Paper.forceStep G)^[k] B := by
  have hfix : Paper.forceStep G ((Paper.forceStep G)^[k] B) =
      (Paper.forceStep G)^[k] B :=
    (Function.iterate_succ_apply' (Paper.forceStep G) k B).symm.trans h.symm
  have hcomm : (Paper.forceStep G)^[k + m] B =
      (Paper.forceStep G)^[m] ((Paper.forceStep G)^[k] B) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  exact hcomm.trans (iterate_eq_of_fixed (Paper.forceStep G) hfix m)

private lemma forceStep_iterate_ne_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    ∀ k, (Paper.forceStep G)^[k] B ≠ (Paper.forceStep G)^[k + 1] B →
      k ≤ ((Paper.forceStep G)^[k] B).card := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Nat.zero_le _
  | succ k ih =>
    intro hne
    have hprev : (Paper.forceStep G)^[k] B ≠ (Paper.forceStep G)^[k + 1] B := by
      intro heq
      apply hne
      have h1 := forceStep_iterate_eq_of_eq_succ G B heq 1
      have h2 := forceStep_iterate_eq_of_eq_succ G B heq 2
      exact h1.trans h2.symm
    have hsub : (Paper.forceStep G)^[k] B ⊂ (Paper.forceStep G)^[k + 1] B :=
      lt_of_le_of_ne (forceStep_iterate_subset G B k) hprev
    have hcard : ((Paper.forceStep G)^[k] B).card <
        ((Paper.forceStep G)^[k + 1] B).card := Finset.card_lt_card hsub
    have hk : k ≤ ((Paper.forceStep G)^[k] B).card := ih hprev
    omega

private lemma forceStep_iterate_stable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    (Paper.forceStep G)^[Fintype.card V] B =
      (Paper.forceStep G)^[Fintype.card V + 1] B := by
  by_cases hne : (Paper.forceStep G)^[Fintype.card V] B =
      (Paper.forceStep G)^[Fintype.card V + 1] B
  · exact hne
  · exfalso
    have h1 : Fintype.card V ≤ ((Paper.forceStep G)^[Fintype.card V] B).card :=
      forceStep_iterate_ne_card G B (Fintype.card V) hne
    have h2 : ((Paper.forceStep G)^[Fintype.card V] B).card <
        ((Paper.forceStep G)^[Fintype.card V + 1] B).card :=
      Finset.card_lt_card
        (lt_of_le_of_ne (forceStep_iterate_subset G B (Fintype.card V)) hne)
    have h3 : ((Paper.forceStep G)^[Fintype.card V + 1] B).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    omega

private lemma zeroForcingStep_iterate_coe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (n : ℕ) :
    (GoogleVerbatim.SimpleGraph.zeroForcingStep G)^[n] (B : Set V) =
      ((Paper.forceStep G)^[n] B : Set V) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact zeroForcingStep_coe_eq G ((Paper.forceStep G)^[n] B)
private lemma zeroForcingClosure_coe_eq_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    GoogleVerbatim.SimpleGraph.zeroForcingClosure G (B : Set V) =
      ((Paper.forceStep G)^[Fintype.card V] B : Set V) := by
  let n := Fintype.card V
  have hstable := forceStep_iterate_stable G B
  have hfix :
      Paper.forceStep G ((Paper.forceStep G)^[n] B) =
        (Paper.forceStep G)^[n] B :=
    (Function.iterate_succ_apply' (Paper.forceStep G) n B).symm.trans hstable.symm
  ext v
  simp only [GoogleVerbatim.SimpleGraph.zeroForcingClosure, Set.mem_iUnion]
  constructor
  · rintro ⟨m, hm⟩
    rw [zeroForcingStep_iterate_coe] at hm
    by_cases hmn : m ≤ n
    · have hsub : (Paper.forceStep G)^[m] B ⊆ (Paper.forceStep G)^[n] B := by
        have hdecomp : n = (n - m) + m := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact iterate_forceStep_subset G ((Paper.forceStep G)^[m] B) (n - m)
      exact hsub hm
    · have hdecomp : m = (m - n) + n := by omega
      rw [hdecomp, Function.iterate_add_apply,
        iterate_eq_of_fixed (Paper.forceStep G) hfix (m - n)] at hm
      exact hm
  · intro hv
    refine ⟨n, ?_⟩
    rw [zeroForcingStep_iterate_coe]
    exact hv
/-- The verbatim power-domination closure agrees with the local finite observation closure. -/
theorem powerDomClosure_eq_obs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    GoogleVerbatim.SimpleGraph.powerDomClosure G (S : Set V) =
      (Paper.obs G S : Set V) := by
  unfold GoogleVerbatim.SimpleGraph.powerDomClosure
  rw [← closedNeighborhood_eq_setClosedNeighborSet G S,
    zeroForcingClosure_coe_eq_iterate]
  rfl
private lemma coe_eq_univ_iff {V : Type*} [Fintype V] (A : Finset V) :
    (A : Set V) = Set.univ ↔ A = Finset.univ := by
  constructor
  · intro h
    apply Finset.ext
    intro v
    constructor
    · intro hv
      have hvUnivSet : v ∈ ((Finset.univ : Finset V) : Set V) := by
        rw [Finset.coe_univ]
        exact (Set.ext_iff.mp h v).mp (Finset.mem_coe.mpr hv)
      exact Finset.mem_coe.mp hvUnivSet
    · intro _
      have hvSet : v ∈ (A : Set V) :=
        (Set.ext_iff.mp h v).mpr (Set.mem_univ v)
      exact Finset.mem_coe.mp hvSet
  · intro h
    rw [h, Finset.coe_univ]

/-- The verbatim and local power-domination predicates are equivalent. -/
theorem isPowerDominatingSet_iff_isPowerDominating {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    GoogleVerbatim.SimpleGraph.IsPowerDominatingSet G (S : Set V) ↔
      Paper.IsPowerDominating G S := by
  unfold GoogleVerbatim.SimpleGraph.IsPowerDominatingSet Paper.IsPowerDominating
  rw [powerDomClosure_eq_obs, coe_eq_univ_iff]

/-- The verbatim and local fort predicates are equivalent. -/
theorem isFort_iff_isFort {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    GoogleVerbatim.SimpleGraph.IsFort G (F : Set V) ↔ Paper.IsFort G F := by
  constructor
  · rintro ⟨hne, hfort⟩
    refine ⟨?_, ?_⟩
    · simpa using hne
    · intro v hv hcard
      rcases Finset.card_eq_one.mp hcard with ⟨y, hy⟩
      have hyMem : y ∈ F.filter (fun u => G.Adj v u) := by
        rw [hy]
        simp
      rcases Finset.mem_filter.mp hyMem with ⟨hyF, hvy⟩
      rcases hfort v hv y hyF hvy with ⟨z, hzF, hzy, hvz⟩
      have hzMem : z ∈ F.filter (fun u => G.Adj v u) :=
        Finset.mem_filter.mpr ⟨hzF, hvz⟩
      rw [hy] at hzMem
      simp only [Finset.mem_singleton] at hzMem
      exact hzy hzMem
  · rintro ⟨hne, hcard⟩
    refine ⟨?_, ?_⟩
    · simpa using hne
    · intro v hv y hyF hvy
      by_contra hno
      have hfilter : F.filter (fun u => G.Adj v u) = {y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hzF, hvz⟩
          by_contra hzy
          exact hno ⟨z, hzF, hzy, hvz⟩
        · rintro rfl
          exact ⟨hyF, hvy⟩
      have hbad := hcard v hv
      rw [hfilter] at hbad
      simp at hbad
/-- The verbatim maximum observance agrees with the local finite maximum observation. -/
theorem powerDomMaxObs_eq_maxObs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    GoogleVerbatim.SimpleGraph.powerDomMaxObs G k = Paper.maxObs G k := by
  unfold GoogleVerbatim.SimpleGraph.powerDomMaxObs
  by_cases hk : k ≤ Fintype.card V
  · simp only [Paper.maxObs, hk, ↓reduceIte]
    have hP : (Finset.powersetCard k (Finset.univ : Finset V)).Nonempty :=
      Finset.powersetCard_nonempty.mpr hk
    obtain ⟨S, hS⟩ := hP
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    apply le_antisymm
    · apply csSup_le
      · refine ⟨(Paper.obs G S).card, S, hScard, ?_⟩
        rw [powerDomClosure_eq_obs, Set.ncard_coe_finset]
      · rintro m ⟨T, hTcard, hm⟩
        rw [powerDomClosure_eq_obs, Set.ncard_coe_finset] at hm
        calc
          m = (Paper.obs G T).card := hm.symm
          _ ≤ (Finset.powersetCard k (Finset.univ : Finset V)).sup
                (fun U : Finset V => (Paper.obs G U).card) :=
            Finset.le_sup
              (f := fun U : Finset V => (Paper.obs G U).card)
              (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩)
    · apply Finset.sup_le
      intro T hT
      apply le_csSup
      · refine ⟨Fintype.card V, ?_⟩
        rintro m ⟨U, _, hm⟩
        rw [powerDomClosure_eq_obs, Set.ncard_coe_finset] at hm
        calc
          m = (Paper.obs G U).card := hm.symm
          _ ≤ Fintype.card V := Finset.card_le_univ (Paper.obs G U)
      · refine ⟨T, (Finset.mem_powersetCard.mp hT).2, ?_⟩
        rw [powerDomClosure_eq_obs, Set.ncard_coe_finset]
  · simp only [Paper.maxObs, hk, ↓reduceIte]
    have hempty :
        {m : ℕ | ∃ S : Finset V, S.card = k ∧
          (GoogleVerbatim.SimpleGraph.powerDomClosure G (S : Set V)).ncard = m} =
          (∅ : Set ℕ) := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, hScard, _⟩
      have hle := Finset.card_le_univ S
      omega
    rw [hempty]
    simp
private lemma witness_powerDominating_card_ge_three {S : Finset (Fin 28)}
    (hS : Paper.IsPowerDominating Paper.witnessGraph S) : 3 ≤ S.card := by
  have hfamily :
      (Finset.univ.filter
        (fun T : Finset (Fin 28) => Paper.IsPowerDominating Paper.witnessGraph T)).Nonempty := by
    refine ⟨{1, 2, 3}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Paper.premise1_left_triple_power_dominates
  have hgamma := Paper.premise1_gammaP_eq_three
  unfold Paper.gammaP at hgamma
  simp only [hfamily, ↓reduceDIte] at hgamma
  injection hgamma with hgamma
  have hmem :
      S ∈ Finset.univ.filter
        (fun T : Finset (Fin 28) => Paper.IsPowerDominating Paper.witnessGraph T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩
  have hle :
      (Finset.univ.filter
        (fun T : Finset (Fin 28) => Paper.IsPowerDominating Paper.witnessGraph T)).inf'
          hfamily Finset.card ≤ S.card :=
    Finset.inf'_le Finset.card hmem
  omega
/-- The verbatim power-domination number of the witness graph is three. -/
theorem witnessGraph_powerDomNumber_eq_three :
    GoogleVerbatim.SimpleGraph.powerDomNumber Paper.witnessGraph = 3 := by
  apply le_antisymm
  · unfold GoogleVerbatim.SimpleGraph.powerDomNumber
    apply Nat.sInf_le
    refine ⟨(({1, 2, 3} : Finset (Fin 28)) : Set (Fin 28)), ?_, ?_⟩
    · exact (isPowerDominatingSet_iff_isPowerDominating Paper.witnessGraph _).mpr
        Paper.premise1_left_triple_power_dominates
    · simp
  · unfold GoogleVerbatim.SimpleGraph.powerDomNumber
    apply le_csInf
    · refine ⟨3, (({1, 2, 3} : Finset (Fin 28)) : Set (Fin 28)), ?_, ?_⟩
      · exact (isPowerDominatingSet_iff_isPowerDominating Paper.witnessGraph _).mpr
          Paper.premise1_left_triple_power_dominates
      · simp
    · rintro k ⟨S, hS, hncard⟩
      classical
      let T : Finset (Fin 28) := S.toFinset
      have hcoe : (T : Set (Fin 28)) = S := Set.coe_toFinset S
      have hT : Paper.IsPowerDominating Paper.witnessGraph T := by
        apply (isPowerDominatingSet_iff_isPowerDominating Paper.witnessGraph T).mp
        rw [hcoe]
        exact hS
      calc
        3 ≤ T.card := witness_powerDominating_card_ge_three hT
        _ = S.ncard := by rw [← Set.ncard_coe_finset, hcoe]
        _ = k := hncard

/-- The local option-valued minimum fort size of the witness graph is four. -/
theorem witnessGraph_minFort_eq_four :
    Paper.minFort Paper.witnessGraph = some 4 :=
  Paper.premise1_minimum_fort_eq_four
/-- The verbatim minimum fort number of the witness graph is four. -/
theorem witnessGraph_minFortNumber_eq_four :
    GoogleVerbatim.SimpleGraph.minFortNumber Paper.witnessGraph = 4 := by
  apply le_antisymm
  · unfold GoogleVerbatim.SimpleGraph.minFortNumber
    apply Nat.sInf_le
    refine ⟨(({13, 14, 16, 17} : Finset (Fin 28)) : Set (Fin 28)), ?_, ?_⟩
    · exact (isFort_iff_isFort Paper.witnessGraph _).mpr Paper.premise1_rectangle_fort
    · simp
  · unfold GoogleVerbatim.SimpleGraph.minFortNumber
    apply le_csInf
    · refine ⟨4, (({13, 14, 16, 17} : Finset (Fin 28)) : Set (Fin 28)), ?_, ?_⟩
      · exact (isFort_iff_isFort Paper.witnessGraph _).mpr Paper.premise1_rectangle_fort
      · simp
    · rintro k ⟨F, hF, hncard⟩
      classical
      let T : Finset (Fin 28) := F.toFinset
      have hcoe : (T : Set (Fin 28)) = F := Set.coe_toFinset F
      have hT : Paper.IsFort Paper.witnessGraph T := by
        have hF' : GoogleVerbatim.SimpleGraph.IsFort Paper.witnessGraph (T : Set _) := by
          simpa [hcoe] using hF
        exact (isFort_iff_isFort Paper.witnessGraph T).mp hF'
      have hcard : F.ncard = T.card := by
        calc
          F.ncard = (T : Set (Fin 28)).ncard := by rw [hcoe]
          _ = T.card := Set.ncard_coe_finset T
      by_contra hlt
      exact Paper.premise1_no_fort_card_le_three T hT (by omega)

/-- The verbatim maximum observance of the witness graph with one sensor agrees with the local
value. -/
theorem witnessGraph_powerDomMaxObs_one_eq :
    GoogleVerbatim.SimpleGraph.powerDomMaxObs Paper.witnessGraph 1 =
      Paper.maxObs Paper.witnessGraph 1 := by
  exact powerDomMaxObs_eq_maxObs Paper.witnessGraph 1

/-- The verbatim maximum observance of the witness graph with two sensors agrees with the local
value. -/
theorem witnessGraph_powerDomMaxObs_two_eq :
    GoogleVerbatim.SimpleGraph.powerDomMaxObs Paper.witnessGraph 2 =
      Paper.maxObs Paper.witnessGraph 2 := by
  exact powerDomMaxObs_eq_maxObs Paper.witnessGraph 2
/-- The verbatim marginal observance at two sensors of the witness graph is three. -/
theorem witnessGraph_marginalObs_two_eq_three :
    GoogleVerbatim.SimpleGraph.marginalObs Paper.witnessGraph 2 = 3 := by
  unfold GoogleVerbatim.SimpleGraph.marginalObs
  change GoogleVerbatim.SimpleGraph.powerDomMaxObs Paper.witnessGraph 2 -
      GoogleVerbatim.SimpleGraph.powerDomMaxObs Paper.witnessGraph 1 = 3
  rw [witnessGraph_powerDomMaxObs_two_eq, witnessGraph_powerDomMaxObs_one_eq,
    Paper.premise1_maxObs_two_eq, Paper.premise1_maxObs_one_eq]

/-- The local main refutation is available unchanged in the bridge module. -/
theorem paper_claim_false : ¬ Paper.Claim :=
  Paper.premise1_counterexample

/-- The witness graph simultaneously instantiates the minimum-fort, power-domination, and
marginal-observance values used by the refutation. -/
theorem witnessGraph_nonvacuity :
    GoogleVerbatim.SimpleGraph.minFortNumber Paper.witnessGraph = 4 ∧
      GoogleVerbatim.SimpleGraph.powerDomNumber Paper.witnessGraph = 3 ∧
      GoogleVerbatim.SimpleGraph.marginalObs Paper.witnessGraph 2 = 3 :=
  ⟨witnessGraph_minFortNumber_eq_four, witnessGraph_powerDomNumber_eq_three,
    witnessGraph_marginalObs_two_eq_three⟩
/-- The verbatim large-minimum-fort marginal-observance conjecture is false. -/
theorem google_large_min_fort_marginal_obs_conjecture_false :
    ¬ GoogleVerbatim.LargeMinFortMarginalObsConjecture := by
  intro h
  have hbad : 4 ≤ GoogleVerbatim.SimpleGraph.marginalObs Paper.witnessGraph 2 :=
    h Paper.witnessGraph
      (by have hfort := witnessGraph_minFortNumber_eq_four; omega) 2 (by omega)
      (by have hpd := witnessGraph_powerDomNumber_eq_three; omega)
  rw [witnessGraph_marginalObs_two_eq_three] at hbad
  omega

end Paper.BridgeCheck
