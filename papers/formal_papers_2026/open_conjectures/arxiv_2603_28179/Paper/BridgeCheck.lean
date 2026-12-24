module

public import Paper.Main
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace GoogleVerbatim

/-- The bounded exponential pair kernel $K_q(d) = \exp(-d^q)$. -/
noncomputable def expKernel (q d : ℝ) : ℝ :=
  Real.exp (-(d ^ q))

/-- Unapplied definitional equality for `expKernel`. -/
lemma exp_kernel_def (q d : ℝ) :
    expKernel q d = Real.exp (-(d ^ q)) := rfl

/-- The space of ordered $k$-point configurations $0 \le x_0 \le \cdots \le x_{k-1} \le 1$ in the
unit interval $[0, 1]$. -/
def orderedUnitConfigs (k : ℕ) : Set (Fin k → ℝ) :=
  {x | Monotone x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional characterization of `orderedUnitConfigs`. -/
lemma ordered_unit_configs_def (k : ℕ) :
    orderedUnitConfigs k = {x | Monotone x ∧ ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

/-- Discrete pairwise exponential energy $E_{k,q}(x) = \sum_{i < j} \exp(-|x_j - x_i|^q)$ of a
$k$-point configuration $x : \mathrm{Fin}\,k \to \mathbb{R}$. -/
noncomputable def pointEnergy (k : ℕ) (q : ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i|

/-- Unapplied definitional equality for `pointEnergy`. -/
lemma point_energy_def (k : ℕ) (q : ℝ) (x : Fin k → ℝ) :
    pointEnergy k q x = ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, expKernel q |x j - x i| := rfl

/-- Predicate asserting that every point of $x : \mathrm{Fin}\,k \to \mathbb{R}$ lies in
$\{0, 1\}$. -/
def IsEndpointSupported {k : ℕ} (x : Fin k → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- Unapplied definitional equality for `IsEndpointSupported`. -/
lemma is_endpoint_supported_def {k : ℕ} (x : Fin k → ℝ) :
    IsEndpointSupported x = ∀ i, x i = 0 ∨ x i = 1 := rfl

/-- Ordered $k$-point endpoint split placing the first $a$ coordinates at $0$ and the rest at
$1$. -/
def endpointSplitConfig (k a : ℕ) : Fin k → ℝ := fun i ↦ if i.1 < a then 0 else 1

/-- Unapplied definitional equality for `endpointSplitConfig`. -/
lemma endpoint_split_config_def (k a : ℕ) :
    endpointSplitConfig k a = fun i ↦ if i.1 < a then 0 else 1 := rfl

/-- Symmetric even configuration $(0^{(m-1)}, a, 1 - a, 1^{(m-1)})$ with two interior points at
$a$ and $1 - a$. -/
def evenInteriorConfig (m : ℕ) (a : ℝ) : Fin (2 * m) → ℝ :=
  fun i ↦ if i.1 + 1 < m then 0 else if i.1 + 1 = m then a else if i.1 = m then 1 - a else 1

/-- Unapplied definitional equality for `evenInteriorConfig`. -/
lemma even_interior_config_def (m : ℕ) (a : ℝ) :
    evenInteriorConfig m a =
      fun i ↦
        if i.1 + 1 < m then 0 else if i.1 + 1 = m then a else if i.1 = m then 1 - a else 1 := rfl

/-- Balanced endpoint-supported even configuration $(0^{(m)}, 1^{(m)})$. -/
def evenEndpointConfig (m : ℕ) : Fin (2 * m) → ℝ := endpointSplitConfig (2 * m) m

/-- Unapplied definitional equality for `evenEndpointConfig`. -/
lemma even_endpoint_config_def (m : ℕ) :
    evenEndpointConfig m = endpointSplitConfig (2 * m) m := rfl

/-- Even symmetric branch-energy difference
$\Phi_m(q) = \inf_{a \in [0, 1/2]} E_{2m,q}(X_{\mathrm{even,int}}(a)) -
E_{2m,q}(X_{\mathrm{even,end}})$. -/
noncomputable def evenBranchDiff (m : ℕ) (q : ℝ) : ℝ :=
  sInf ((fun a ↦ pointEnergy (2 * m) q (evenInteriorConfig m a)) '' Set.Icc (0 : ℝ) (1 / 2)) -
    pointEnergy (2 * m) q (evenEndpointConfig m)

/-- Unapplied definitional equality for `evenBranchDiff`. -/
lemma even_branch_diff_def (m : ℕ) (q : ℝ) :
    evenBranchDiff m q =
      sInf ((fun a ↦ pointEnergy (2 * m) q (evenInteriorConfig m a)) ''
        Set.Icc (0 : ℝ) (1 / 2)) -
        pointEnergy (2 * m) q (evenEndpointConfig m) := rfl

/-- Set of exponents $q > 1$ for which every global minimizer of `pointEnergy k q` on
`orderedUnitConfigs k` is supported exclusively on $\{0, 1\}$. -/
def endpointOptimalExponents (k : ℕ) : Set ℝ :=
  {q : ℝ | 1 < q ∧ ∀ x ∈ orderedUnitConfigs k,
    IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x → IsEndpointSupported x}

/-- Unapplied definitional equality for `endpointOptimalExponents`. -/
lemma endpoint_optimal_exponents_def (k : ℕ) :
    endpointOptimalExponents k =
      {q : ℝ | 1 < q ∧ ∀ x ∈ orderedUnitConfigs k,
        IsMinOn (pointEnergy k q) (orderedUnitConfigs k) x → IsEndpointSupported x} := rfl

/-- Global critical exponent $q_k = \inf \{q > 1 : \text{all global minimizers of } E_{k,q}
\text{ are supported on } \{0, 1\}\}$. -/
noncomputable def globalCriticalExponent (k : ℕ) : ℝ := sInf (endpointOptimalExponents k)

/-- Unapplied definitional equality for `globalCriticalExponent`. -/
lemma global_critical_exponent_def (k : ℕ) :
    globalCriticalExponent k = sInf (endpointOptimalExponents k) := rfl

private lemma finset_Ioi_eq_filter (k : ℕ) (i : Fin k) :
    Finset.Ioi i = Finset.univ.filter (fun j : Fin k => i < j) := by
  ext j
  simp

private lemma sum_Ioi_six (f : Fin 6 → ℝ) (i : Fin 6) :
    (∑ j ∈ Finset.Ioi i, f j) = ∑ j : Fin 6, if i < j then f j else 0 := by
  rw [finset_Ioi_eq_filter, Finset.sum_filter]

private lemma evenEndpointConfig_apply_zero : evenEndpointConfig 3 0 = 0 := rfl

private lemma evenEndpointConfig_apply_one : evenEndpointConfig 3 1 = 0 := rfl

private lemma evenEndpointConfig_apply_two : evenEndpointConfig 3 2 = 0 := rfl

private lemma evenEndpointConfig_apply_three : evenEndpointConfig 3 3 = 1 := rfl

private lemma evenEndpointConfig_apply_four : evenEndpointConfig 3 4 = 1 := rfl

private lemma evenEndpointConfig_apply_five : evenEndpointConfig 3 5 = 1 := rfl

private lemma evenInteriorConfig_apply_zero (a : ℝ) : evenInteriorConfig 3 a 0 = 0 := rfl

private lemma evenInteriorConfig_apply_one (a : ℝ) : evenInteriorConfig 3 a 1 = 0 := rfl

private lemma evenInteriorConfig_apply_two (a : ℝ) : evenInteriorConfig 3 a 2 = a := rfl

private lemma evenInteriorConfig_apply_three (a : ℝ) :
    evenInteriorConfig 3 a 3 = 1 - a := rfl

private lemma evenInteriorConfig_apply_four (a : ℝ) : evenInteriorConfig 3 a 4 = 1 := rfl

private lemma evenInteriorConfig_apply_five (a : ℝ) : evenInteriorConfig 3 a 5 = 1 := rfl

/-- The upstream point energy is equal to the locally defined configuration energy. -/
theorem point_energy_eq_config_energy (k : ℕ) (q : ℝ) (x : Fin k → ℝ) :
    pointEnergy k q x = Paper.configEnergy k q x := by
  unfold pointEnergy expKernel Paper.configEnergy
  simp only [finset_Ioi_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Membership in the upstream configuration space is equivalent to the local ordered
configuration predicate. -/
theorem ordered_unit_configs_iff (k : ℕ) (x : Fin k → ℝ) :
    x ∈ orderedUnitConfigs k ↔ Paper.IsOrderedConfig k x := by
  rfl

/-- The balanced six-point upstream endpoint configuration has the locally defined endpoint
energy. -/
theorem even_endpoint_energy_eq :
    pointEnergy 6 (29 / 25) (evenEndpointConfig 3) = Paper.endpointEnergy 3 := by
  unfold pointEnergy
  simp only [sum_Ioi_six, Fin.sum_univ_six]
  simp only [Fin.lt_def, evenEndpointConfig_apply_zero, evenEndpointConfig_apply_one,
    evenEndpointConfig_apply_two, evenEndpointConfig_apply_three, evenEndpointConfig_apply_four,
    evenEndpointConfig_apply_five, expKernel]
  norm_num
  unfold Paper.endpointEnergy
  norm_num
  ring
/-- On the symmetric interval, the upstream six-point interior configuration has the locally
defined branch energy. -/
theorem even_interior_energy_eq :
    ∀ a ∈ Set.Icc (0 : ℝ) (1 / 2),
      pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a) = Paper.branchEnergy 3 (29 / 25) a := by
  intro a ha
  have ha0 : 0 ≤ a := ha.1
  have ha1 : a ≤ 1 / 2 := ha.2
  have h1a : 0 ≤ 1 - a := by linarith
  have h12a : 0 ≤ 1 - 2 * a := by linarith
  have hsub : 1 - a - a = 1 - 2 * a := by ring
  have hcancel : 1 - (1 - a) = a := by ring
  unfold pointEnergy
  simp only [sum_Ioi_six, Fin.sum_univ_six]
  simp only [Fin.lt_def, evenInteriorConfig_apply_zero, evenInteriorConfig_apply_one,
    evenInteriorConfig_apply_two, evenInteriorConfig_apply_three, evenInteriorConfig_apply_four,
    evenInteriorConfig_apply_five, expKernel]
  simp only [sub_zero, hsub, hcancel, abs_of_nonneg ha0, abs_of_nonneg h1a,
    abs_of_nonneg h12a]
  norm_num
  unfold Paper.branchEnergy
  norm_num
  ring
/-- At `m = 3` and `q = 29/25`, the upstream symmetric-branch difference vanishes. -/
theorem even_branch_diff_three_eq_zero : evenBranchDiff 3 (29 / 25) = 0 := by
  let S : Set ℝ :=
    (fun a ↦ pointEnergy 6 (29 / 25) (evenInteriorConfig 3 a)) '' Set.Icc (0 : ℝ) (1 / 2)
  have hzero :
      pointEnergy 6 (29 / 25) (evenInteriorConfig 3 0) = Paper.endpointEnergy 3 := by
    rw [even_interior_energy_eq 0 (by norm_num)]
    exact Paper.branch_at_zero_eq_endpoint 3 (29 / 25) (by norm_num)
  have hmem : Paper.endpointEnergy 3 ∈ S := ⟨0, by norm_num, hzero⟩
  have hlower : ∀ y ∈ S, Paper.endpointEnergy 3 ≤ y := by
    rintro _ ⟨a, ha, rfl⟩
    dsimp only
    rw [even_interior_energy_eq a ha]
    simpa only [Paper.witnessExponent] using
      Paper.even_symmetric_branch_not_global.1 a ha.1 ha.2
  have hinf : sInf S = Paper.endpointEnergy 3 :=
    le_antisymm
      (csInf_le ⟨_, hlower⟩ hmem)
      (le_csInf ⟨_, hmem⟩ hlower)
  change sInf S - pointEnergy 6 (29 / 25) (evenEndpointConfig 3) = 0
  rw [hinf, even_endpoint_energy_eq]
  ring
/-- The balanced six-point endpoint configuration belongs to the upstream ordered
configuration space. -/
theorem even_endpoint_config_three_mem_ordered :
    evenEndpointConfig 3 ∈ orderedUnitConfigs 6 := by
  rw [orderedUnitConfigs, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hij' : i.1 ≤ j.1 := hij
    by_cases hi : i.1 < 3
    · by_cases hj : j.1 < 3
      · simp [evenEndpointConfig, endpointSplitConfig, hi, hj]
      · simp [evenEndpointConfig, endpointSplitConfig, hi, hj]
    · have hj : ¬ j.1 < 3 := by omega
      simp [evenEndpointConfig, endpointSplitConfig, hi, hj]
  · intro i
    dsimp [evenEndpointConfig, endpointSplitConfig]
    split_ifs <;> norm_num

/-- The ordered six-point configuration space and endpoint-support predicate are jointly
satisfiable. -/
theorem nonvacuity_witness :
    ∃ x ∈ orderedUnitConfigs 6, IsEndpointSupported x := by
  refine ⟨evenEndpointConfig 3, even_endpoint_config_three_mem_ordered, ?_⟩
  intro i
  dsimp [evenEndpointConfig, endpointSplitConfig]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The local asymmetric witness belongs to the upstream ordered configuration space. -/
theorem witness_config_mem_ordered :
    Paper.witnessConfig ∈ orderedUnitConfigs 6 :=
  (ordered_unit_configs_iff 6 Paper.witnessConfig).2 Paper.asymmetric_witness_admissible
/-- At `q = 29/25`, the balanced six-point endpoint configuration is not a global minimizer. -/
theorem not_is_min_on_even_endpoint_six :
    ¬ IsMinOn (pointEnergy 6 (29 / 25)) (orderedUnitConfigs 6) (evenEndpointConfig 3) := by
  intro hmin
  have hle : pointEnergy 6 (29 / 25) (evenEndpointConfig 3) ≤
      pointEnergy 6 (29 / 25) Paper.witnessConfig :=
    hmin witness_config_mem_ordered
  rw [even_endpoint_energy_eq, point_energy_eq_config_energy] at hle
  exact not_lt_of_ge hle Paper.witness_beats_balanced_endpoint
private theorem exists_global_minimizer_six :
    ∃ x ∈ orderedUnitConfigs 6,
      IsMinOn (pointEnergy 6 (29 / 25)) (orderedUnitConfigs 6) x := by
  let box : Set (Fin 6 → ℝ) :=
    Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmonotoneClosed : IsClosed {x : Fin 6 → ℝ | Monotone x} := by
    have heq :
        {x : Fin 6 → ℝ | Monotone x} =
          ⋂ i : Fin 6, ⋂ j : Fin 6, {x : Fin 6 → ℝ | i ≤ j → x i ≤ x j} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rfl
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    by_cases hij : i ≤ j
    · have hset :
          {x : Fin 6 → ℝ | i ≤ j → x i ≤ x j} =
            {x : Fin 6 → ℝ | x i ≤ x j} := by
        ext x
        simp [hij]
      rw [hset]
      exact isClosed_le (continuous_apply i) (continuous_apply j)
    · have hset :
          {x : Fin 6 → ℝ | i ≤ j → x i ≤ x j} = Set.univ := by
        ext x
        simp [hij]
      rw [hset]
      exact isClosed_univ
  have hconfigs : orderedUnitConfigs 6 = box ∩ {x : Fin 6 → ℝ | Monotone x} := by
    ext x
    simp only [orderedUnitConfigs, box, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi]
    constructor
    · rintro ⟨hmono, hbounds⟩
      exact ⟨fun i _ ↦ hbounds i, hmono⟩
    · rintro ⟨hbounds, hmono⟩
      exact ⟨hmono, fun i ↦ hbounds i (Set.mem_univ i)⟩
  have hcompact : IsCompact (orderedUnitConfigs 6) := by
    rw [hconfigs]
    exact hbox.inter_right hmonotoneClosed
  have hcontinuous : Continuous (pointEnergy 6 (29 / 25)) := by
    unfold pointEnergy expKernel
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact Real.continuous_exp.comp
      (continuous_neg.comp
        ((Real.continuous_rpow_const (by norm_num)).comp
          (continuous_abs.comp ((continuous_apply j).sub (continuous_apply i)))))
  exact hcompact.exists_isMinOn
    (hf := hcontinuous.continuousOn)
    (ne_s := ⟨evenEndpointConfig 3, even_endpoint_config_three_mem_ordered⟩)
private theorem endpoint_supported_energy_ge {x : Fin 6 → ℝ}
    (hx : IsEndpointSupported x) :
    Paper.endpointEnergy 3 ≤ pointEnergy 6 (29 / 25) x := by
  have hexp : Real.exp (-1 : ℝ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by norm_num)
  have h0 : x 0 = 0 ∨ x 0 = 1 := hx 0
  have h1 : x 1 = 0 ∨ x 1 = 1 := hx 1
  have h2 : x 2 = 0 ∨ x 2 = 1 := hx 2
  have h3 : x 3 = 0 ∨ x 3 = 1 := hx 3
  have h4 : x 4 = 0 ∨ x 4 = 1 := hx 4
  have h5 : x 5 = 0 ∨ x 5 = 1 := hx 5
  unfold pointEnergy
  simp only [sum_Ioi_six, Fin.sum_univ_six, Fin.lt_def]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
  all_goals
    rw [h0, h1, h2, h3, h4, h5]
    unfold expKernel
    norm_num
    unfold Paper.endpointEnergy
    norm_num
    linarith [hexp]
/-- The verified exponent `29/25` is not an endpoint-optimal exponent for six points. -/
theorem witness_exponent_not_mem_endpoint_optimal :
    (29 / 25 : ℝ) ∉ endpointOptimalExponents 6 := by
  intro hmem
  obtain ⟨x, hx, hmin⟩ := exists_global_minimizer_six
  have hsupported : IsEndpointSupported x := hmem.2 x hx hmin
  have hlower : Paper.endpointEnergy 3 ≤ pointEnergy 6 (29 / 25) x :=
    endpoint_supported_energy_ge hsupported
  have hupper :
      pointEnergy 6 (29 / 25) x ≤ pointEnergy 6 (29 / 25) Paper.witnessConfig :=
    hmin witness_config_mem_ordered
  have hlt :
      pointEnergy 6 (29 / 25) Paper.witnessConfig < Paper.endpointEnergy 3 := by
    rw [point_energy_eq_config_energy]
    exact Paper.witness_beats_balanced_endpoint
  exact not_lt_of_ge (hlower.trans hupper) hlt

/-- The upstream six-point even branch vanishes at `29/25`, while its balanced endpoint is not
globally minimizing and `29/25` is not endpoint-optimal. -/
theorem google_even_branch_not_global :
    evenBranchDiff 3 (29 / 25) = 0 ∧
      ¬ IsMinOn (pointEnergy 6 (29 / 25)) (orderedUnitConfigs 6) (evenEndpointConfig 3) ∧
      (29 / 25 : ℝ) ∉ endpointOptimalExponents 6 :=
  ⟨even_branch_diff_three_eq_zero, not_is_min_on_even_endpoint_six,
    witness_exponent_not_mem_endpoint_optimal⟩

end GoogleVerbatim
