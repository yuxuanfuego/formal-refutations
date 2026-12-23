module

public import Paper.Main
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.NormNum

@[expose] public section

open scoped NNReal Classical

namespace Paper.BridgeCheck

namespace GoogleUpstream

/-- The center of distances of a pseudometric space `Y`: the set of all nonnegative real numbers `t`
such that for every `p : Y`, the distance equation `dist y p = t` has a solution `y : Y`. -/
def centerOfDistances (Y : Type*) [PseudoMetricSpace Y] : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ∀ p : Y, ∃ y : Y, dist y p = t}

/-- The central graph of a pseudometric space `Y`: distinct vertices `u, v : Y` are adjacent if
and only if `dist u v ∈ centerOfDistances Y`. -/
def centralGraph (Y : Type*) [PseudoMetricSpace Y] : SimpleGraph Y where
  Adj u v := u ≠ v ∧ dist u v ∈ centerOfDistances Y
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- A metric space `Y` (or its central graph) is `k`-central if `centerOfDistances Y` is finite of
cardinality `k`. -/
def IsKCentral (Y : Type*) [MetricSpace Y] (k : ℕ) : Prop :=
  (centerOfDistances Y).Finite ∧ (centerOfDistances Y).ncard = k

/-- Predicate asserting that `Fin n` admits a metric whose central graph is complete and whose
center of distances has cardinality `n`. -/
def AdmitsCompleteKCentralOfOrder (n : ℕ) : Prop :=
  ∃ m : MetricSpace (Fin n),
    @centralGraph (Fin n) m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral (Fin n) m n

/-- Set-level formulation of the complete self-central conjecture for a finite type `X`: `X`
admits a metric with complete `|X|`-central graph if and only if `Fintype.card X ∈ {1, 2, 4}`. -/
def CompleteSelfCentralConjectureFor (X : Type*) [Fintype X] : Prop :=
  (∃ m : MetricSpace X,
    @centralGraph X m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral X m (Fintype.card X)) ↔
    (Fintype.card X = 1 ∨ Fintype.card X = 2 ∨ Fintype.card X = 4)

/-- Global formulation of the complete self-central conjecture across all orders `n : ℕ`. -/
def CompleteSelfCentralConjecture : Prop :=
  ∀ n : ℕ, AdmitsCompleteKCentralOfOrder n ↔ (n = 1 ∨ n = 2 ∨ n = 4)

end GoogleUpstream

namespace GoogleVerbatim

/-- The center of distances of a pseudometric space `Y`: the set of all nonnegative real numbers `t`
such that for every `p : Y`, the distance equation `dist y p = t` has a solution `y : Y`. -/
def centerOfDistances (Y : Type*) [PseudoMetricSpace Y] : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ ∀ p : Y, ∃ y : Y, dist y p = t}

/-- The central graph of a pseudometric space `Y`: distinct vertices `u, v : Y` are adjacent if
and only if `dist u v ∈ centerOfDistances Y`. -/
def centralGraph (Y : Type*) [PseudoMetricSpace Y] : SimpleGraph Y where
  Adj u v := u ≠ v ∧ dist u v ∈ centerOfDistances Y
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- A metric space `Y` (or its central graph) is `k`-central if `centerOfDistances Y` is finite of
cardinality `k`. -/
def IsKCentral (Y : Type*) [MetricSpace Y] (k : ℕ) : Prop :=
  (centerOfDistances Y).Finite ∧ (centerOfDistances Y).ncard = k

/-- Predicate asserting that `Fin n` admits a metric whose central graph is complete and whose
center of distances has cardinality `n`. -/
def AdmitsCompleteKCentralOfOrder (n : ℕ) : Prop :=
  ∃ m : MetricSpace (Fin n),
    @centralGraph (Fin n) m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral (Fin n) m n

/-- Set-level formulation of the complete self-central conjecture for a finite type `X`: `X`
admits a metric with complete `|X|`-central graph if and only if `Fintype.card X ∈ {1, 2, 4}`. -/
def CompleteSelfCentralConjectureFor (X : Type*) [Fintype X] : Prop :=
  (∃ m : MetricSpace X,
    @centralGraph X m.toPseudoMetricSpace = ⊤ ∧ @IsKCentral X m (Fintype.card X)) ↔
    (Fintype.card X = 1 ∨ Fintype.card X = 2 ∨ Fintype.card X = 4)

/-- Global formulation of the complete self-central conjecture across all orders `n : ℕ`. -/
def CompleteSelfCentralConjecture : Prop :=
  ∀ n : ℕ, AdmitsCompleteKCentralOfOrder n ↔ (n = 1 ∨ n = 2 ∨ n = 4)

/-- The two verbatim copies of the upstream center of distances are definitionally equal. -/
theorem center_of_distances_eq (Y : Type*) [PseudoMetricSpace Y] :
    GoogleVerbatim.centerOfDistances Y = GoogleUpstream.centerOfDistances Y :=
  rfl

/-- The two verbatim copies of the upstream central graph are definitionally equal. -/
theorem central_graph_eq (Y : Type*) [PseudoMetricSpace Y] :
    GoogleVerbatim.centralGraph Y = GoogleUpstream.centralGraph Y :=
  rfl

/-- The two verbatim copies of the upstream `k`-centrality predicate are equivalent. -/
theorem is_k_central_iff (Y : Type*) [MetricSpace Y] (k : ℕ) :
    GoogleVerbatim.IsKCentral Y k ↔ GoogleUpstream.IsKCentral Y k :=
  Iff.rfl

/-- The two verbatim copies of the order-level admissibility predicate are equivalent. -/
theorem admits_complete_k_central_of_order_iff (n : ℕ) :
    GoogleVerbatim.AdmitsCompleteKCentralOfOrder n ↔
      GoogleUpstream.AdmitsCompleteKCentralOfOrder n :=
  Iff.rfl

/-- The two verbatim copies of the type-level conjecture are equivalent. -/
theorem complete_self_central_conjecture_for_iff (X : Type*) [Fintype X] :
    GoogleVerbatim.CompleteSelfCentralConjectureFor X ↔
      GoogleUpstream.CompleteSelfCentralConjectureFor X :=
  Iff.rfl

/-- The two verbatim copies of the global conjecture are equivalent. -/
theorem complete_self_central_conjecture_iff :
    GoogleVerbatim.CompleteSelfCentralConjecture ↔
      GoogleUpstream.CompleteSelfCentralConjecture :=
  Iff.rfl

end GoogleVerbatim

/-- The real-valued distance induced by the order-64 XOR witness from `Paper.Main`. -/
noncomputable def xorMetricRealDist (i j : Fin 64) : ℝ :=
  (Paper.xorMetricWitness i j : ℝ)

/-- The induced real-valued XOR distance vanishes on the diagonal. -/
theorem xor_metric_real_dist_self (i : Fin 64) :
    xorMetricRealDist i i = 0 := by
  simp [xorMetricRealDist, Paper.xorMetricWitness]

/-- The induced real-valued XOR distance is symmetric. -/
theorem xor_metric_real_dist_comm (i j : Fin 64) :
    xorMetricRealDist i j = xorMetricRealDist j i := by
  exact congrArg (fun q : ℝ≥0 => (q : ℝ))
    (Paper.xor_metric_witness_is_metric.1 i j)

/-- The induced real-valued XOR distance satisfies the triangle inequality. -/
theorem xor_metric_real_dist_triangle (i j k : Fin 64) :
    xorMetricRealDist i k ≤ xorMetricRealDist i j + xorMetricRealDist j k := by
  change (Paper.xorMetricWitness i k : ℝ) ≤
    (Paper.xorMetricWitness i j : ℝ) + (Paper.xorMetricWitness j k : ℝ)
  rw [← NNReal.coe_add]
  exact NNReal.coe_le_coe.mpr
    (Paper.xor_metric_witness_is_metric.2.2 i k j)

/-- Zero induced XOR distance forces equality of the two points. -/
theorem xor_metric_real_dist_eq_zero {i j : Fin 64}
    (h : xorMetricRealDist i j = 0) : i = j := by
  apply (Paper.xor_metric_witness_is_metric.2.1 i j).mp
  exact NNReal.coe_eq_zero.mp h

/-- The genuine `MetricSpace` structure on `Fin 64` induced by the local XOR witness. -/
@[instance_reducible]
noncomputable def xorMetricSpace : MetricSpace (Fin 64) where
  dist := xorMetricRealDist
  dist_self := xor_metric_real_dist_self
  dist_comm := xor_metric_real_dist_comm
  dist_triangle := xor_metric_real_dist_triangle
  eq_of_dist_eq_zero := xor_metric_real_dist_eq_zero
/-- The upstream center of distances of the induced metric is exactly the real cast of the local
finite distance center. -/
theorem xor_center_of_distances_eq_distance_center :
    @GoogleUpstream.centerOfDistances (Fin 64) xorMetricSpace.toPseudoMetricSpace =
      (((Paper.distanceCenter Paper.xorMetricWitness).image
        (fun q : ℝ≥0 => (q : ℝ)) : Finset ℝ) : Set ℝ) := by
  rw [GoogleUpstream.centerOfDistances, Paper.xor_metric_center_eq.1]
  ext t
  change
    (0 ≤ t ∧ ∀ p : Fin 64, ∃ y : Fin 64, xorMetricRealDist y p = t) ↔
      t ∈ (((Finset.univ : Finset (Fin 64)).image Paper.xorCenterValue).image
        (fun q : ℝ≥0 => (q : ℝ)) : Finset ℝ)
  constructor
  · rintro ⟨_, hrow⟩
    rcases hrow 0 with ⟨y, hy⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨Paper.xorMetricWitness y 0, ?_, hy⟩)
    rw [← Paper.xor_metric_row_values 0]
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
  · intro ht
    rcases Finset.mem_coe.mp ht with ht
    rcases Finset.mem_image.mp ht with ⟨q, hq, hqt⟩
    refine ⟨?_, ?_⟩
    · rw [← hqt]
      exact NNReal.coe_nonneg q
    · intro p
      have hqrow :
          q ∈ (Finset.univ : Finset (Fin 64)).image
            (fun y => Paper.xorMetricWitness y p) := by
        rw [Paper.xor_metric_row_values p]
        exact hq
      rcases Finset.mem_image.mp hqrow with ⟨y, _, hy⟩
      refine ⟨y, ?_⟩
      change (Paper.xorMetricWitness y p : ℝ) = t
      rw [hy, hqt]

/-- The center of distances of the induced order-64 metric is finite. -/
theorem xor_center_of_distances_finite :
    (@GoogleUpstream.centerOfDistances (Fin 64)
      xorMetricSpace.toPseudoMetricSpace).Finite := by
  rw [xor_center_of_distances_eq_distance_center]
  exact Finset.finite_toSet _
/-- The upstream central graph of the induced order-64 metric is the complete graph. -/
theorem xor_central_graph_eq_top :
    @GoogleUpstream.centralGraph (Fin 64) xorMetricSpace.toPseudoMetricSpace = ⊤ := by
  ext u v
  change
    (u ≠ v ∧ xorMetricRealDist u v ∈
      @GoogleUpstream.centerOfDistances (Fin 64) xorMetricSpace.toPseudoMetricSpace) ↔
      u ≠ v
  constructor
  · exact fun h => h.1
  · intro huv
    refine ⟨huv, ?_⟩
    rw [xor_center_of_distances_eq_distance_center]
    rw [Paper.xor_metric_center_eq.1]
    change (Paper.xorMetricWitness u v : ℝ) ∈
      (((Finset.univ : Finset (Fin 64)).image Paper.xorCenterValue).image
        (fun q : ℝ≥0 => (q : ℝ)) : Finset ℝ)
    rw [← Paper.xor_metric_row_values v]
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨Paper.xorMetricWitness u v, ?_, rfl⟩)
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩

/-- The induced order-64 metric is `64`-central in the upstream sense. -/
theorem xor_is_k_central :
    @GoogleUpstream.IsKCentral (Fin 64) xorMetricSpace 64 := by
  refine ⟨xor_center_of_distances_finite, ?_⟩
  rw [xor_center_of_distances_eq_distance_center, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ NNReal.coe_injective,
    Paper.xor_metric_center_card.1]

/-- The order-64 XOR witness satisfies the upstream order-level admissibility predicate. -/
theorem admits_complete_k_central_of_order_64 :
    GoogleUpstream.AdmitsCompleteKCentralOfOrder 64 :=
  ⟨xorMetricSpace, xor_central_graph_eq_top, xor_is_k_central⟩

/-- The upstream type-level conjecture fails for `Fin 64`. -/
theorem not_complete_self_central_conjecture_for_fin64 :
    ¬ GoogleUpstream.CompleteSelfCentralConjectureFor (Fin 64) := by
  intro h
  have hright := h.mp admits_complete_k_central_of_order_64
  have hcard : Fintype.card (Fin 64) = 64 := Fintype.card_fin 64
  rw [hcard] at hright
  rcases hright with h1 | h2 | h4
  · norm_num at h1
  · norm_num at h2
  · norm_num at h4

/-- The upstream global complete self-central conjecture is false. -/
theorem not_complete_self_central_conjecture :
    ¬ GoogleUpstream.CompleteSelfCentralConjecture := by
  intro h
  exact not_complete_self_central_conjecture_for_fin64 (h 64)

/-- The `GoogleVerbatim` center of distances agrees exactly with the local finite center. -/
theorem verbatim_xor_center_of_distances_eq_distance_center :
    @GoogleVerbatim.centerOfDistances (Fin 64) xorMetricSpace.toPseudoMetricSpace =
      (((Paper.distanceCenter Paper.xorMetricWitness).image
        (fun q : ℝ≥0 => (q : ℝ)) : Finset ℝ) : Set ℝ) := by
  rw [GoogleVerbatim.center_of_distances_eq]
  exact xor_center_of_distances_eq_distance_center

/-- The `GoogleVerbatim` central graph of the induced metric is complete. -/
theorem verbatim_xor_central_graph_eq_top :
    @GoogleVerbatim.centralGraph (Fin 64) xorMetricSpace.toPseudoMetricSpace = ⊤ := by
  rw [GoogleVerbatim.central_graph_eq]
  exact xor_central_graph_eq_top

/-- The induced order-64 metric is `64`-central in the `GoogleVerbatim` sense. -/
theorem verbatim_xor_is_k_central :
    @GoogleVerbatim.IsKCentral (Fin 64) xorMetricSpace 64 := by
  rw [GoogleVerbatim.is_k_central_iff]
  exact xor_is_k_central

/-- The order-64 XOR witness satisfies the `GoogleVerbatim` admissibility predicate. -/
theorem verbatim_admits_complete_k_central_of_order_64 :
    GoogleVerbatim.AdmitsCompleteKCentralOfOrder 64 :=
  (GoogleVerbatim.admits_complete_k_central_of_order_iff 64).mpr
    admits_complete_k_central_of_order_64

/-- The `GoogleVerbatim` type-level conjecture fails for `Fin 64`. -/
theorem verbatim_not_complete_self_central_conjecture_for_fin64 :
    ¬ GoogleVerbatim.CompleteSelfCentralConjectureFor (Fin 64) := by
  intro h
  exact not_complete_self_central_conjecture_for_fin64
    ((GoogleVerbatim.complete_self_central_conjecture_for_iff (Fin 64)).mp h)

/-- The `GoogleVerbatim` global complete self-central conjecture is false. -/
theorem verbatim_not_complete_self_central_conjecture :
    ¬ GoogleVerbatim.CompleteSelfCentralConjecture := by
  intro h
  exact not_complete_self_central_conjecture
    (GoogleVerbatim.complete_self_central_conjecture_iff.mp h)

end Paper.BridgeCheck
