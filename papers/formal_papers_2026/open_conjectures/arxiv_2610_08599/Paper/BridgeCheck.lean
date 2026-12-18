module

public import Paper.Main
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Order.Antichain
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Data.Matrix.Block
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Machine-Checked Semantic Bridge to Google `formal-papers-2026` (`arXiv:2610.08599`) & Order-8 Minimality

This module provides:
1. A Lean 4 kernel-verified **Bridge Check** mirroring verbatim the definitions in Google DeepMind's
   `PaperLib` and `google-deepmind/formal-papers-2026/arxiv/2610.08599`:
   - `Papers/arxiv_2610_08599/CGraph.lean` (`cGraph`, `blockDegree`)
   - `Papers/arxiv_2610_08599/DiameterAndMaster.lean` (`blockTransmission`)
   - `PaperLib/Combinatorics/DistanceSpectrum/SignlessLaplacian.lean` (`transmission`,
     `distanceMatrix`, `transmissionMatrix`, `distSignlessLapMatrix`)
   - `PaperLib/Combinatorics/SpectralGraph/LaplacianZero.lean` (`NeighborDominates`)
   - `PaperLib/Order/UpperLower/CompactPoset.lean` (`Order.antichainWidth`)
   - `Papers/arxiv_2610_08599/DilworthAndConjecture.lean` (`vicinalLE`, `VicinalPoset`,
     `dilworthNumber`, `distSignlessLapTrivialSet`, `ConjDQDilworth`)
2. A direct structural proof transferring our autonomously discovered `8`-vertex counterexample
   `Paper.witnessGraph` (`C(1, 1, 1, 1, 1, 1, 1, 1)`) to a verbatim refutation
   `not_googleConjDQDilworth : ¬ GoogleSpec.ConjDQDilworth`.
3. A universal equitable-partition spectral factorization theorem (`count_roots_cGraph_eq_quotient`)
   reducing non-trivial `D^Q` eigenvalue multiplicities of every connected `C`-graph to its `m × m`
   quotient matrix, together with an unconditional proof for all `m = 2` `C`-graphs.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Paper.BridgeCheck

namespace GoogleSpec

/-- Verbatim mirror of `Papers.arxiv_2610_08599.cGraph` (`CGraph.lean`). -/
def cGraph {m : ℕ} (α : Fin m → ℕ) : SimpleGraph (Σ i : Fin m, Fin (α i)) where
  Adj u v := u ≠ v ∧ if u.1 = v.1 then Even (m - u.1.1) else Odd (m - max u.1.1 v.1.1)
  symm := ⟨fun u v huv => by
    rcases huv with ⟨hne, hadj⟩
    refine ⟨hne.symm, ?_⟩
    split_ifs at hadj ⊢ with h1 h2 h3
    · rw [h1]; exact hadj
    · exact absurd h1.symm h2
    · exact absurd h3.symm h1
    · rw [max_comm]; exact hadj⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidability of adjacency in `GoogleSpec.cGraph`. -/
instance instDecidableRelCGraphAdj {m : ℕ} (α : Fin m → ℕ) :
    DecidableRel (cGraph α).Adj :=
  fun u v => inferInstanceAs
    (Decidable (u ≠ v ∧ if u.1 = v.1 then Even (m - u.1.1) else Odd (m - max u.1.1 v.1.1)))

/-- Verbatim mirror of `Papers.arxiv_2610_08599.blockDegree` (`CGraph.lean`). -/
def blockDegree {m : ℕ} (α : Fin m → ℕ) (i : Fin m) : ℕ :=
  (if Even (m - i.1) then α i - 1 else 0) +
    ∑ j ∈ Finset.univ.erase i, if Odd (m - max i.1 j.1) then α j else 0

/-- Verbatim mirror of `Papers.arxiv_2610_08599.blockTransmission` (`DiameterAndMaster.lean`). -/
def blockTransmission {m : ℕ} (α : Fin m → ℕ) (i : Fin m) : ℕ :=
  2 * ((∑ k : Fin m, α k) - 1) - blockDegree α i

/-- Verbatim mirror of `Papers.arxiv_2610_08599.distSignlessLapTrivialSet`
(`DilworthAndConjecture.lean:969`). -/
def distSignlessLapTrivialSet {m : ℕ} (α : Fin m → ℕ) : Set ℝ :=
  {θ | ∃ i : Fin m, 2 ≤ α i ∧
    ((Even i.1 ∧ θ = (blockTransmission α i : ℝ) - 1) ∨
     (Odd i.1 ∧ θ = (blockTransmission α i : ℝ) - 2))}

/-- Verbatim mirror of `SimpleGraph.transmission`
(`PaperLib/Combinatorics/DistanceSpectrum/SignlessLaplacian.lean:86`). -/
noncomputable def transmission {V : Type*} [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  ∑ v : V, G.dist u v

/-- Verbatim mirror of `SimpleGraph.distanceMatrix`
(`PaperLib/Combinatorics/DistanceSpectrum/SignlessLaplacian.lean`). -/
noncomputable def distanceMatrix {V : Type*} (G : SimpleGraph V) (R : Type*)
    [AddMonoidWithOne R] : Matrix V V R :=
  Matrix.of fun u v => (G.dist u v : R)

/-- Verbatim mirror of `SimpleGraph.transmissionMatrix`
(`PaperLib/Combinatorics/DistanceSpectrum/SignlessLaplacian.lean`). -/
noncomputable def transmissionMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Type*) [AddMonoidWithOne R] : Matrix V V R :=
  Matrix.diagonal fun u => (transmission G u : R)

/-- Verbatim mirror of `SimpleGraph.distSignlessLapMatrix`
(`PaperLib/Combinatorics/DistanceSpectrum/SignlessLaplacian.lean`). -/
noncomputable def distSignlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Type*) [AddMonoidWithOne R] : Matrix V V R :=
  transmissionMatrix G R + distanceMatrix G R

/-- Verbatim mirror of `Papers.arxiv_2610_08599.vicinalLE` (`G.NeighborDominates v u`). -/
def vicinalLE {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  ∀ w, G.Adj u w → w = v ∨ G.Adj v w

/-- Reflexivity of `GoogleSpec.vicinalLE`. -/
theorem vicinalLE_refl {V : Type*} (G : SimpleGraph V) (u : V) : vicinalLE G u u :=
  fun _ hw => Or.inr hw

/-- Transitivity of `GoogleSpec.vicinalLE`. -/
theorem vicinalLE_trans {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : vicinalLE G u v) (hvw : vicinalLE G v w) : vicinalLE G u w := by
  intro x hux
  rcases huv x hux with rfl | hvx
  · rcases hvw u (hux.symm) with rfl | hwu
    · exact Or.inr hux
    · rcases huv w (hwu.symm) with rfl | hxw
      · exact Or.inl rfl
      · exact Or.inr (hxw.symm)
  · exact hvw x hvx

/-- Verbatim mirror of `Papers.arxiv_2610_08599.VicinalVertex`. -/
@[ext] structure VicinalVertex {V : Type*} (_G : SimpleGraph V) where
  /-- Underlying graph vertex. -/
  val : V

/-- Canonical `Preorder` on `VicinalVertex G` given by `vicinalLE G`. -/
instance instPreorderVicinalVertex {V : Type*} (G : SimpleGraph V) :
    Preorder (VicinalVertex G) where
  le u v := vicinalLE G u.val v.val
  le_refl u := vicinalLE_refl G u.val
  le_trans _ _ _ := vicinalLE_trans

/-- Canonical `Fintype` instance on `VicinalVertex G`. -/
noncomputable instance instFintypeVicinalVertex {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (VicinalVertex G) :=
  Fintype.ofEquiv V ⟨VicinalVertex.mk, VicinalVertex.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩

/-- Verbatim mirror of `Papers.arxiv_2610_08599.VicinalPoset`. -/
abbrev VicinalPoset {V : Type*} (G : SimpleGraph V) : Type _ :=
  Antisymmetrization (VicinalVertex G) (· ≤ ·)

/-- Canonical `Fintype` instance on `VicinalPoset G`. -/
noncomputable instance instFintypeVicinalPoset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (VicinalPoset G) :=
  @Fintype.ofFinite _ (Finite.of_surjective
    (toAntisymmetrization (α := VicinalVertex G) (· ≤ ·)) Quotient.mk_surjective)

/-- Canonical projection from `V` onto `VicinalPoset G`. -/
def toVicinalPoset {V : Type*} (G : SimpleGraph V) (v : V) : VicinalPoset G :=
  toAntisymmetrization (· ≤ ·) ⟨v⟩

/-- Verbatim mirror of `Order.antichainWidth`
(`PaperLib/Order/UpperLower/CompactPoset.lean`). -/
noncomputable def antichainWidth (P : Type*) [PartialOrder P] [Fintype P] : ℕ :=
  sSup {m : ℕ | m ≤ Fintype.card P ∧
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = m}

/-- Verbatim mirror of `Papers.arxiv_2610_08599.dilworthNumber`
(`DilworthAndConjecture.lean:145`). -/
noncomputable def dilworthNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  antichainWidth (VicinalPoset G)

/-- Verbatim mirror of `Papers.arxiv_2610_08599.ConjDQDilworth`
(`DilworthAndConjecture.lean:1218`). -/
def ConjDQDilworth : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → Even m → ∀ {α : Fin m → ℕ}, (∀ i, 1 ≤ α i) → ∀ {θ : ℝ},
    θ ∈ (distSignlessLapMatrix (cGraph α) ℝ).charpoly.roots →
    θ ∉ distSignlessLapTrivialSet α →
    (distSignlessLapMatrix (cGraph α) ℝ).charpoly.roots.count θ ≤ dilworthNumber (cGraph α)

end GoogleSpec

/-! ### 1. Definition-Level Bridge & Verbatim Disproof of `GoogleSpec.ConjDQDilworth` -/

/-- The all-ones creation sequence `α = (1,1,1,1,1,1,1,1)` in Google's `Fin 8 → ℕ` signature. -/
def witnessAlpha : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1]

/-- Exact equivalence between `Paper.vicinalPreorder` and `GoogleSpec.vicinalLE` on every graph. -/
theorem paper_vicinalPreorder_iff_google_vicinalLE {V : Type*} (G : SimpleGraph V) (u v : V) :
    Paper.vicinalPreorder G u v ↔ GoogleSpec.vicinalLE G u v := by
  constructor
  · intro h w hux
    rcases h hux with hvx | ⟨_, rfl⟩
    · exact Or.inr hvx
    · exact Or.inl rfl
  · intro h w hux
    rcases h w hux with rfl | hvx
    · exact Or.inr ⟨hux, rfl⟩
    · exact Or.inl hvx

/-- Graph isomorphism between our `Paper.witnessGraph` (`Fin 8`) and Google's
`cGraph ![1, 1, 1, 1, 1, 1, 1, 1]` (`Σ i : Fin 8, Fin 1`). -/
def witnessIsoGoogle : Paper.witnessGraph ≃g GoogleSpec.cGraph witnessAlpha where
  toFun i := ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨i, ⟨a, ha⟩⟩
    have ha0 : a = 0 := by
      have hi1 : witnessAlpha i = 1 := by fin_cases i <;> rfl
      omega
    subst ha0
    rfl
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

/-- Our computable BFS distance `Paper.graphDist` agrees with Mathlib's canonical
`SimpleGraph.dist` on every pair of vertices of `Paper.witnessGraph`. -/
theorem graphDist_eq_dist_witness (u v : Fin 8) :
    Paper.graphDist Paper.witnessGraph u v = Paper.witnessGraph.dist u v := by
  by_cases huv : u = v
  · subst huv
    have h0 : Paper.graphDist Paper.witnessGraph u u = 0 := by fin_cases u <;> decide
    rw [h0, SimpleGraph.dist_self]
  · by_cases hadj : Paper.witnessGraph.Adj u v
    · have h1 : Paper.graphDist Paper.witnessGraph u v = 1 := by
        fin_cases u <;> fin_cases v <;> first | decide | exact absurd hadj (by decide)
      rw [h1, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).symm]
    · have hg2 : Paper.graphDist Paper.witnessGraph u v = 2 :=
        Paper.witness_distances_and_transmissions.1 u v huv hadj
      have hu7 : Paper.witnessGraph.Adj u 7 := by
        fin_cases u <;> fin_cases v <;> first | decide | exact absurd huv (by decide) |
          exact absurd hadj (by decide)
      have h7v : Paper.witnessGraph.Adj 7 v := by
        fin_cases u <;> fin_cases v <;> first | decide | exact absurd huv (by decide) |
          exact absurd hadj (by decide)
      have hle2 : Paper.witnessGraph.dist u v ≤ 2 := by
        let hw : Paper.witnessGraph.Walk u v :=
          SimpleGraph.Walk.cons hu7 (SimpleGraph.Walk.cons h7v SimpleGraph.Walk.nil)
        have hlen : hw.length = 2 := rfl
        exact hlen ▸ SimpleGraph.dist_le hw
      have hne0 : Paper.witnessGraph.dist u v ≠ 0 := by
        intro hz
        exact huv (Paper.witness_connected.dist_eq_zero_iff.mp hz)
      have hne1 : Paper.witnessGraph.dist u v ≠ 1 := by
        intro h1
        exact hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      omega

/-- Google's `distSignlessLapMatrix` on `cGraph ![1,1,1,1,1,1,1,1]` is the exact reindexing of
`Paper.distSignlessLaplacian Paper.witnessGraph` along `witnessIsoGoogle`. -/
theorem distSignlessLapMatrix_witness_eq_reindex :
    GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph witnessAlpha) ℝ =
      Matrix.reindex witnessIsoGoogle.toEquiv witnessIsoGoogle.toEquiv
        (Paper.distSignlessLaplacian Paper.witnessGraph) := by
  ext a b
  have ha : witnessIsoGoogle (witnessIsoGoogle.symm a) = a :=
    witnessIsoGoogle.apply_symm_apply a
  have hb : witnessIsoGoogle (witnessIsoGoogle.symm b) = b :=
    witnessIsoGoogle.apply_symm_apply b
  generalize hu : witnessIsoGoogle.symm a = u at ha
  generalize hv : witnessIsoGoogle.symm b = v at hb
  rw [← ha, ← hb]
  have hsymm_u : witnessIsoGoogle.toEquiv.symm (witnessIsoGoogle u) = u :=
    witnessIsoGoogle.toEquiv.symm_apply_apply u
  have hsymm_v : witnessIsoGoogle.toEquiv.symm (witnessIsoGoogle v) = v :=
    witnessIsoGoogle.toEquiv.symm_apply_apply v
  simp only [GoogleSpec.distSignlessLapMatrix, GoogleSpec.transmissionMatrix,
    GoogleSpec.distanceMatrix, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, hsymm_u, hsymm_v, Paper.distSignlessLaplacian]
  have hdist : (GoogleSpec.cGraph witnessAlpha).dist (witnessIsoGoogle u) (witnessIsoGoogle v) =
      Paper.graphDist Paper.witnessGraph u v := by
    rw [witnessIsoGoogle.dist_eq, graphDist_eq_dist_witness]
  have htr : GoogleSpec.transmission (GoogleSpec.cGraph witnessAlpha) (witnessIsoGoogle u) =
      Paper.transmission Paper.witnessGraph u := by
    unfold GoogleSpec.transmission Paper.transmission
    rw [← Equiv.sum_comp witnessIsoGoogle.toEquiv]
    refine Finset.sum_congr rfl fun w _ => ?_
    change (GoogleSpec.cGraph witnessAlpha).dist (witnessIsoGoogle u) (witnessIsoGoogle w) =
      Paper.graphDist Paper.witnessGraph u w
    rw [witnessIsoGoogle.dist_eq, graphDist_eq_dist_witness]
  rw [hdist, htr]
  by_cases huv : u = v
  · subst huv
    simp [add_comm]
  · have hne : witnessIsoGoogle u ≠ witnessIsoGoogle v := fun h => huv (witnessIsoGoogle.injective h)
    simp [huv, hne]

/-- Identical characteristic polynomial between Google's `D^Q` and `Paper.distSignlessLaplacian`
on the `8`-vertex counterexample. -/
theorem charpoly_witness_google_eq :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph witnessAlpha) ℝ).charpoly =
      (Paper.distSignlessLaplacian Paper.witnessGraph).charpoly := by
  rw [distSignlessLapMatrix_witness_eq_reindex, Matrix.charpoly_reindex]

/-- Every nonempty finite graph has `1 ≤ GoogleSpec.dilworthNumber G`. -/
theorem one_le_google_dilworthNumber {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ GoogleSpec.dilworthNumber G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hbdd : BddAbove {m : ℕ | m ≤ Fintype.card (GoogleSpec.VicinalPoset G) ∧
      ∃ A : Finset (GoogleSpec.VicinalPoset G),
        IsAntichain (· ≤ ·) (A : Set (GoogleSpec.VicinalPoset G)) ∧ A.card = m} :=
    ⟨Fintype.card (GoogleSpec.VicinalPoset G), fun _ hm => hm.1⟩
  have hmem : 1 ∈ {m : ℕ | m ≤ Fintype.card (GoogleSpec.VicinalPoset G) ∧
      ∃ A : Finset (GoogleSpec.VicinalPoset G),
        IsAntichain (· ≤ ·) (A : Set (GoogleSpec.VicinalPoset G)) ∧ A.card = m} := by
    refine ⟨?_, {GoogleSpec.toVicinalPoset G v₀}, by simp, by simp⟩
    have : Nonempty (GoogleSpec.VicinalPoset G) := ⟨GoogleSpec.toVicinalPoset G v₀⟩
    exact Fintype.card_pos
  exact le_csSup hbdd hmem

/-- On the `8`-vertex counterexample, Google's exact `dilworthNumber` equals `1`. -/
theorem google_dilworthNumber_witness :
    GoogleSpec.dilworthNumber (GoogleSpec.cGraph witnessAlpha) = 1 := by
  have hall : ∀ x : Fin 8, x ∈ ({(6 : Fin 8), 4, 2, 0, 1, 3, 5, 7} : Set (Fin 8)) := by
    intro x
    fin_cases x <;> simp
  have hchain : ∀ p q : GoogleSpec.VicinalPoset (GoogleSpec.cGraph witnessAlpha), p ≤ q ∨ q ≤ p := by
    intro p q
    obtain ⟨⟨a⟩, rfl⟩ := Quotient.exists_rep p
    obtain ⟨⟨b⟩, rfl⟩ := Quotient.exists_rep q
    have hcomp := Paper.witness_vicinal_chain.1
      (witnessIsoGoogle.symm a) (hall _) (witnessIsoGoogle.symm b) (hall _)
    have htr : ∀ x y : Fin 8, Paper.vicinalPreorder Paper.witnessGraph x y →
        GoogleSpec.vicinalLE (GoogleSpec.cGraph witnessAlpha)
          (witnessIsoGoogle x) (witnessIsoGoogle y) := by
      intro x y hxy w hxw
      have hxy' := (paper_vicinalPreorder_iff_google_vicinalLE Paper.witnessGraph x y).mp hxy
      have hxw' : Paper.witnessGraph.Adj x (witnessIsoGoogle.symm w) := by
        exact (witnessIsoGoogle.map_rel_iff).mp (by simpa [witnessIsoGoogle.apply_symm_apply] using hxw)
      rcases hxy' (witnessIsoGoogle.symm w) hxw' with heq | hyw
      · left
        have := congrArg witnessIsoGoogle heq
        simpa [witnessIsoGoogle.apply_symm_apply] using this
      · right
        have := (witnessIsoGoogle.map_rel_iff).mpr hyw
        simpa [witnessIsoGoogle.apply_symm_apply] using this
    rcases hcomp with h1 | h2
    · left
      exact show GoogleSpec.vicinalLE (GoogleSpec.cGraph witnessAlpha) a b from by
        simpa [witnessIsoGoogle.apply_symm_apply] using htr _ _ h1
    · right
      exact show GoogleSpec.vicinalLE (GoogleSpec.cGraph witnessAlpha) b a from by
        simpa [witnessIsoGoogle.apply_symm_apply] using htr _ _ h2
  have hle1 : GoogleSpec.dilworthNumber (GoogleSpec.cGraph witnessAlpha) ≤ 1 := by
    unfold GoogleSpec.dilworthNumber GoogleSpec.antichainWidth
    apply csSup_le
    · exact ⟨0, Nat.zero_le _, ∅, by simp, rfl⟩
    · rintro m ⟨_, A, hA, rfl⟩
      by_contra hgt
      have h2 : 1 < A.card := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
      rcases hchain p q with hle | hge
      · exact hA hp hq hpq hle
      · exact hA hq hp hpq.symm hge
  have : Nonempty (Σ i : Fin 8, Fin (witnessAlpha i)) := ⟨witnessIsoGoogle 0⟩
  exact le_antisymm hle1 (one_le_google_dilworthNumber (GoogleSpec.cGraph witnessAlpha))

/-- `8` does not belong to Google's `distSignlessLapTrivialSet ![1, 1, 1, 1, 1, 1, 1, 1]`. -/
theorem eight_not_mem_googleTrivialSet_witness :
    (8 : ℝ) ∉ GoogleSpec.distSignlessLapTrivialSet witnessAlpha := by
  rintro ⟨i, hi, -⟩
  have h1 : witnessAlpha i = 1 := by fin_cases i <;> rfl
  omega

/-- **Main Bridge Refutation Theorem**: Google DeepMind's exact formalization of Conjecture 5.5
(`Papers.arxiv_2610_08599.ConjDQDilworth`) is **false**, disproved by our `8`-vertex counterexample
`C(1, 1, 1, 1, 1, 1, 1, 1)` from `Paper/Main.lean`. -/
theorem not_googleConjDQDilworth : ¬ GoogleSpec.ConjDQDilworth := by
  intro hconj
  have hmult2 : 2 ≤ Paper.eigenMultiplicity (Paper.distSignlessLaplacian Paper.witnessGraph) 8 :=
    Paper.witness_violates_dilworth_bound.2.2.2.2.1
  have hcount :
      (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph witnessAlpha) ℝ).charpoly.roots.count
        (8 : ℝ) ≥ 2 := by
    rw [Polynomial.count_roots, charpoly_witness_google_eq]
    exact hmult2
  have hmem :
      (8 : ℝ) ∈
        (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph witnessAlpha) ℝ).charpoly.roots :=
    Multiset.count_pos.mp (by omega)
  have hbound := hconj (m := 8) (by decide) ⟨4, rfl⟩ (α := witnessAlpha)
    (fun i => by fin_cases i <;> decide) hmem eight_not_mem_googleTrivialSet_witness
  rw [google_dilworthNumber_witness] at hbound
  omega

/-- Bidirectional equivalence between Google's `ConjDQDilworth` and `Paper.dilworthBoundClaim`. -/
theorem googleConjDQDilworth_iff_paperDilworthBound :
    GoogleSpec.ConjDQDilworth ↔ Paper.dilworthBoundClaim :=
  iff_of_false not_googleConjDQDilworth Paper.dilworth_bound_false

/-! ### 2. Universal Equitable-Partition Spectral Factorization for Connected `C`-Graphs -/

/-- Exact integer quotient matrix `Q_{D^Q}(α)` of size `m × m` for `cGraph α` (`m` even). -/
def quotientMatrixInt {m : ℕ} (α : Fin m → ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j =>
    if i = j then
      (GoogleSpec.blockTransmission α i : ℤ) +
        (if Even i.1 then 1 else 2) * ((α i : ℤ) - 1)
    else
      (if Odd (max i.1 j.1) then 1 else 2) * (α j : ℤ)

/-- Local twin-block eigenvalue `Tr_i - 1` (even 0-based `i`) or `Tr_i - 2` (odd 0-based `i`). -/
def localBlockEig {m : ℕ} (α : Fin m → ℕ) (i : Fin m) : ℝ :=
  (GoogleSpec.blockTransmission α i : ℝ) - if Even i.1 then 1 else 2

/-- Exact distance formula in every connected `C`-graph `cGraph α` (`2 ≤ m`, `Even m`,
`∀ i, 1 ≤ α i`): every distinct non-adjacent pair has distance `2`. -/
theorem cGraph_dist_eq {m : ℕ} (hm : 2 ≤ m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) (u v : Σ i : Fin m, Fin (α i)) :
    (GoogleSpec.cGraph α).dist u v =
      if u = v then 0 else if (GoogleSpec.cGraph α).Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.dist_self]
  · simp only [huv, ↓reduceIte]
    by_cases hadj : (GoogleSpec.cGraph α).Adj u v
    · simp only [hadj, ↓reduceIte, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · simp only [hadj, ↓reduceIte]
      have hlast : ∀ w : Σ i : Fin m, Fin (α i), w.1.1 < m - 1 →
          (GoogleSpec.cGraph α).Adj w ⟨⟨m - 1, by omega⟩, ⟨0, hα ⟨m - 1, by omega⟩⟩⟩ := by
        intro w hw
        have hne : w ≠ ⟨⟨m - 1, by omega⟩, ⟨0, hα ⟨m - 1, by omega⟩⟩⟩ := fun h => by
          have := congrArg (fun z => z.1.1) h; dsimp at this; omega
        refine ⟨hne, ?_⟩
        have h1 : w.1 ≠ ⟨m - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [h1, ↓reduceIte]
        have hmax : max w.1.1 (m - 1) = m - 1 := Nat.max_eq_right (Nat.le_of_lt hw)
        rw [hmax, show m - (m - 1) = 1 by omega]
        exact odd_one
      have hzero : ∀ w : Σ i : Fin m, Fin (α i), w.1.1 = m - 1 →
          (GoogleSpec.cGraph α).Adj w ⟨⟨0, by omega⟩, ⟨0, hα ⟨0, by omega⟩⟩⟩ := by
        intro w hw
        have hne : w ≠ ⟨⟨0, by omega⟩, ⟨0, hα ⟨0, by omega⟩⟩⟩ := fun h => by
          have := congrArg (fun z => z.1.1) h; dsimp at this; omega
        refine ⟨hne, ?_⟩
        have h1 : w.1 ≠ ⟨0, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [h1, ↓reduceIte]
        have hmax : max w.1.1 0 = m - 1 := by omega
        rw [hmax, show m - (m - 1) = 1 by omega]
        exact odd_one
      have hwalk : ∃ w : (GoogleSpec.cGraph α).Walk u v, w.length = 2 := by
        by_cases hu : u.1.1 < m - 1
        · by_cases hv : v.1.1 < m - 1
          · exact ⟨SimpleGraph.Walk.cons (hlast u hu)
              (SimpleGraph.Walk.cons ((hlast v hv).symm)
                SimpleGraph.Walk.nil), rfl⟩
          · exfalso
            have hv' : v.1.1 = m - 1 := by omega
            apply hadj
            refine ⟨huv, ?_⟩
            have h1 : u.1 ≠ v.1 := fun h => by
              have := congrArg Fin.val h; omega
            simp only [h1, ↓reduceIte]
            have hmax : max u.1.1 v.1.1 = m - 1 := by omega
            rw [hmax, show m - (m - 1) = 1 by omega]
            exact odd_one
        · have hu' : u.1.1 = m - 1 := by omega
          by_cases hv : v.1.1 < m - 1
          · exfalso
            apply hadj
            refine ⟨huv, ?_⟩
            have h1 : u.1 ≠ v.1 := fun h => by
              have := congrArg Fin.val h; omega
            simp only [h1, ↓reduceIte]
            have hmax : max u.1.1 v.1.1 = m - 1 := by omega
            rw [hmax, show m - (m - 1) = 1 by omega]
            exact odd_one
          · have hv' : v.1.1 = m - 1 := by omega
            exact ⟨SimpleGraph.Walk.cons (hzero u hu')
              (SimpleGraph.Walk.cons ((hzero v hv').symm)
                SimpleGraph.Walk.nil), rfl⟩
      rcases hwalk with ⟨w, hwlen⟩
      have hreach : (GoogleSpec.cGraph α).Reachable u v := ⟨w⟩
      have hle2 : (GoogleSpec.cGraph α).dist u v ≤ 2 := hwlen ▸ SimpleGraph.dist_le w
      have hne0 : (GoogleSpec.cGraph α).dist u v ≠ 0 := by
        intro h0
        exact huv (hreach.dist_eq_zero_iff.mp h0)
      have hne1 : (GoogleSpec.cGraph α).dist u v ≠ 1 := by
        intro h1
        exact hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      omega

/-- Exact vertex transmission in `cGraph α`: every vertex in block `i` has transmission
`GoogleSpec.blockTransmission α i`. -/
theorem cGraph_transmission_eq {m : ℕ} (hm : 2 ≤ m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) (u : Σ i : Fin m, Fin (α i)) :
    GoogleSpec.transmission (GoogleSpec.cGraph α) u = GoogleSpec.blockTransmission α u.1 := by
  unfold GoogleSpec.transmission GoogleSpec.blockTransmission GoogleSpec.blockDegree
  have hsum :
      (∑ v : Σ j : Fin m, Fin (α j), (GoogleSpec.cGraph α).dist u v) +
        ((if Even (m - u.1.1) then α u.1 - 1 else 0) +
          ∑ j ∈ Finset.univ.erase u.1, if Odd (m - max u.1.1 j.1) then α j else 0) =
      2 * ((∑ k : Fin m, α k) - 1) := by
    have hsplit :
        (∑ v : Σ j : Fin m, Fin (α j), (GoogleSpec.cGraph α).dist u v) =
          ∑ j : Fin m, ∑ b : Fin (α j),
            (if u = ⟨j, b⟩ then 0
             else if (GoogleSpec.cGraph α).Adj u ⟨j, b⟩ then 1 else 2) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
      exact cGraph_dist_eq hm hα u ⟨j, b⟩
    rw [hsplit]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u.1)]
    have hsame :
        (∑ b : Fin (α u.1),
            if u = ⟨u.1, b⟩ then 0 else if (GoogleSpec.cGraph α).Adj u ⟨u.1, b⟩ then 1 else 2) +
          (if Even (m - u.1.1) then α u.1 - 1 else 0) =
        2 * (α u.1 - 1) := by
      have hcard : (Finset.univ.erase u.2 : Finset (Fin (α u.1))).card = α u.1 - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u.2), Finset.card_fin]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u.2)]
      have hself : (if u = ⟨u.1, u.2⟩ then 0
          else if (GoogleSpec.cGraph α).Adj u ⟨u.1, u.2⟩ then 1 else 2) = 0 := by
        simp
      rw [hself, zero_add]
      have hrest :
          (∑ b ∈ Finset.univ.erase u.2,
              if u = ⟨u.1, b⟩ then 0 else if (GoogleSpec.cGraph α).Adj u ⟨u.1, b⟩ then 1 else 2) =
            (if Even (m - u.1.1) then 1 else 2) * (α u.1 - 1) := by
        calc
          (∑ b ∈ Finset.univ.erase u.2,
              if u = ⟨u.1, b⟩ then 0 else if (GoogleSpec.cGraph α).Adj u ⟨u.1, b⟩ then 1 else 2)
            = ∑ _b ∈ Finset.univ.erase u.2, (if Even (m - u.1.1) then 1 else 2) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hne : b ≠ u.2 := Finset.ne_of_mem_erase hb
              have hune : u ≠ ⟨u.1, b⟩ := fun h => hne (by cases u; cases h; rfl)
              simp [GoogleSpec.cGraph, hune]
          _ = (Finset.univ.erase u.2).card * (if Even (m - u.1.1) then 1 else 2) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (if Even (m - u.1.1) then 1 else 2) * (α u.1 - 1) := by
              rw [hcard, mul_comm]
      rw [hrest]
      split_ifs <;> omega
    have hother :
        (∑ j ∈ Finset.univ.erase u.1, ∑ b : Fin (α j),
            if u = ⟨j, b⟩ then 0 else if (GoogleSpec.cGraph α).Adj u ⟨j, b⟩ then 1 else 2) +
          (∑ j ∈ Finset.univ.erase u.1, if Odd (m - max u.1.1 j.1) then α j else 0) =
        2 * ∑ j ∈ Finset.univ.erase u.1, α j := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ u.1 := Finset.ne_of_mem_erase hj
      have hinner :
          (∑ b : Fin (α j),
              if u = ⟨j, b⟩ then 0 else if (GoogleSpec.cGraph α).Adj u ⟨j, b⟩ then 1 else 2) =
            (if Odd (m - max u.1.1 j.1) then 1 else 2) * α j := by
        calc
          (∑ b : Fin (α j),
              if u = ⟨j, b⟩ then 0 else if (GoogleSpec.cGraph α).Adj u ⟨j, b⟩ then 1 else 2)
            = ∑ _b : Fin (α j), (if Odd (m - max u.1.1 j.1) then 1 else 2) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              have hune : u ≠ ⟨j, b⟩ := fun h => hne (by cases u; cases h; rfl)
              simp [GoogleSpec.cGraph, hune, hne.symm]
          _ = α j * (if Odd (m - max u.1.1 j.1) then 1 else 2) := by
              rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
          _ = (if Odd (m - max u.1.1 j.1) then 1 else 2) * α j := mul_comm _ _
      rw [hinner]
      split_ifs <;> omega
    have htot :
        (∑ k : Fin m, α k) = α u.1 + ∑ j ∈ Finset.univ.erase u.1, α j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u.1)]
    have hpos : 1 ≤ α u.1 := hα u.1
    omega
  omega

/-- Index equivalence splitting the vertex set `Σ i : Fin m, Fin (α i)` into `m` block
representatives (left) and `∑ (α i - 1)` within-block offsets (right). -/
def blockSplitEquiv {m : ℕ} {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    (Fin m ⊕ Σ i : Fin m, Fin (α i - 1)) ≃ (Σ i : Fin m, Fin (α i)) where
  toFun
    | Sum.inl i => ⟨i, ⟨0, hα i⟩⟩
    | Sum.inr ⟨i, k⟩ => ⟨i, ⟨k.1 + 1, by have := hα i; omega⟩⟩
  invFun u :=
    if h0 : u.2.1 = 0 then Sum.inl u.1
    else Sum.inr ⟨u.1, ⟨u.2.1 - 1, by have := u.2.2; omega⟩⟩
  left_inv x := by
    cases x with
    | inl i => simp
    | inr p =>
      rcases p with ⟨i, ⟨k, hk⟩⟩
      simp
  right_inv u := by
    rcases u with ⟨i, ⟨a, ha⟩⟩
    by_cases h0 : a = 0
    · subst h0; simp
    · simp only [h0, ↓reduceDIte]
      ext <;> simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]

/-- Explicit equitable-partition change-of-basis matrix `P` with block-indicator columns on the
left and within-block contrast vectors `δ_{j, k+1} - δ_{j, 0}` on the right. -/
def eqPartBasis {m : ℕ} {α : Fin m → ℕ} :
    Matrix (Σ i : Fin m, Fin (α i)) (Fin m ⊕ Σ i : Fin m, Fin (α i - 1)) ℝ :=
  Matrix.of fun u col =>
    match col with
    | Sum.inl j => if u.1 = j then 1 else 0
    | Sum.inr ⟨j, k⟩ =>
        if u.1 = j then
          (if u.2.1 = k.1 + 1 then 1 else 0) - (if u.2.1 = 0 then 1 else 0)
        else 0

/-- Explicit inverse `P⁻¹` of `eqPartBasis`. -/
noncomputable def eqPartBasisInv {m : ℕ} {α : Fin m → ℕ} :
    Matrix (Fin m ⊕ Σ i : Fin m, Fin (α i - 1)) (Σ i : Fin m, Fin (α i)) ℝ :=
  Matrix.of fun row u =>
    match row with
    | Sum.inl i => if u.1 = i then ((α i : ℝ))⁻¹ else 0
    | Sum.inr ⟨i, r⟩ =>
        if u.1 = i then (if u.2.1 = r.1 + 1 then 1 else 0) - ((α i : ℝ))⁻¹ else 0

/-- `eqPartBasisInv * eqPartBasis = 1`. -/
private theorem eqPartBasisInv_mul_eqPartBasis {m : ℕ} {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    eqPartBasisInv (α := α) * eqPartBasis (α := α) = 1 := by
  ext row col
  simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma]
  cases row with
  | inl i =>
    have hα_ne : (α i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hα i; omega)
    cases col with
    | inl j =>
      simp only [eqPartBasisInv, eqPartBasis, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp [Finset.sum_const, mul_inv_cancel₀ hα_ne]
        · simp [hij]
      · intro k _ hki
        simp [hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    | inr p =>
      rcases p with ⟨j, k⟩
      simp only [eqPartBasisInv, eqPartBasis, Matrix.of_apply, reduceCtorEq, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
          have h1 : (∑ a : Fin (α i), (if a.1 = k.1 + 1 then (1 : ℝ) else 0)) = 1 := by
            rw [Finset.sum_eq_single ⟨k.1 + 1, by have := hα i; omega⟩]
            · simp
            · intro a _ ha
              have : a.1 ≠ k.1 + 1 := fun h => ha (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h0 : (∑ a : Fin (α i), (if a.1 = 0 then (1 : ℝ) else 0)) = 1 := by
            rw [Finset.sum_eq_single ⟨0, hα i⟩]
            · simp
            · intro a _ ha
              have : a.1 ≠ 0 := fun h => ha (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, h0, sub_self, mul_zero]
        · simp [hij]
      · intro t _ hti
        simp [hti]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  | inr q =>
    rcases q with ⟨i, r⟩
    have hα_ne : (α i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hα i; omega)
    cases col with
    | inl j =>
      simp only [eqPartBasisInv, eqPartBasis, Matrix.of_apply, reduceCtorEq, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, mul_one]
          rw [Finset.sum_sub_distrib]
          have h1 : (∑ a : Fin (α i), (if a.1 = r.1 + 1 then (1 : ℝ) else 0)) = 1 := by
            rw [Finset.sum_eq_single ⟨r.1 + 1, by have := hα i; omega⟩]
            · simp
            · intro a _ ha
              have : a.1 ≠ r.1 + 1 := fun h => ha (Fin.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hα_ne, sub_self]
        · simp [hij]
      · intro t _ hti
        simp [hti]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    | inr p =>
      rcases p with ⟨j, k⟩
      simp only [eqPartBasisInv, eqPartBasis, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hsum_k :
              (∑ a : Fin (α i),
                ((if a.1 = r.1 + 1 then (1 : ℝ) else 0) - (α i : ℝ)⁻¹) *
                  ((if a.1 = k.1 + 1 then (1 : ℝ) else 0) - (if a.1 = 0 then 1 else 0))) =
              if r = k then 1 else 0 := by
            have hexp : ∀ a : Fin (α i),
                ((if a.1 = r.1 + 1 then (1 : ℝ) else 0) - (α i : ℝ)⁻¹) *
                  ((if a.1 = k.1 + 1 then (1 : ℝ) else 0) - (if a.1 = 0 then 1 else 0)) =
                (if a.1 = r.1 + 1 ∧ a.1 = k.1 + 1 then 1 else 0) -
                (if a.1 = r.1 + 1 ∧ a.1 = 0 then 1 else 0) -
                (α i : ℝ)⁻¹ * (if a.1 = k.1 + 1 then 1 else 0) +
                (α i : ℝ)⁻¹ * (if a.1 = 0 then 1 else 0) := by
              intro a
              have ha1 : (if a.1 = r.1 + 1 then (1 : ℝ) else 0) * (if a.1 = k.1 + 1 then 1 else 0) =
                  if a.1 = r.1 + 1 ∧ a.1 = k.1 + 1 then 1 else 0 := by split_ifs <;> first | omega | simp_all
              have ha2 : (if a.1 = r.1 + 1 then (1 : ℝ) else 0) * (if a.1 = 0 then 1 else 0) =
                  if a.1 = r.1 + 1 ∧ a.1 = 0 then 1 else 0 := by split_ifs <;> first | omega | simp_all
              linarith
            simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hzero : (∑ a : Fin (α i), (if a.1 = r.1 + 1 ∧ a.1 = 0 then (1 : ℝ) else 0)) = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              have : ¬ (a.1 = r.1 + 1 ∧ a.1 = 0) := by omega
              simp [this]
            have hk1 : (∑ a : Fin (α i), (if a.1 = k.1 + 1 then (1 : ℝ) else 0)) = 1 := by
              rw [Finset.sum_eq_single ⟨k.1 + 1, by have := hα i; omega⟩]
              · simp
              · intro a _ ha
                have : a.1 ≠ k.1 + 1 := fun h => ha (Fin.ext h)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h01 : (∑ a : Fin (α i), (if a.1 = 0 then (1 : ℝ) else 0)) = 1 := by
              rw [Finset.sum_eq_single ⟨0, hα i⟩]
              · simp
              · intro a _ ha
                have : a.1 ≠ 0 := fun h => ha (Fin.ext h)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hrk : (∑ a : Fin (α i), (if a.1 = r.1 + 1 ∧ a.1 = k.1 + 1 then (1 : ℝ) else 0)) =
                if r = k then 1 else 0 := by
              by_cases h : r = k
              · subst h
                simp only [↓reduceIte]
                rw [Finset.sum_eq_single ⟨r.1 + 1, by have := hα i; omega⟩]
                · simp
                · intro a _ ha
                  have : a.1 ≠ r.1 + 1 := fun h => ha (Fin.ext h)
                  simp [this]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · simp only [h, ↓reduceIte]
                refine Finset.sum_eq_zero fun a _ => ?_
                have : ¬ (a.1 = r.1 + 1 ∧ a.1 = k.1 + 1) := by
                  rintro ⟨h1, h2⟩
                  exact h (Fin.ext (by omega))
                simp [this]
            rw [hzero, hk1, h01, hrk]
            ring
          rw [hsum_k]
          by_cases h : r = k
          · subst h; simp
          · simp [h]
        · have hne : (Sum.inr ⟨i, r⟩ : Fin m ⊕ Σ t : Fin m, Fin (α t - 1)) ≠ Sum.inr ⟨j, k⟩ := by
            intro h
            have := congrArg (fun x => match x with | Sum.inl _ => i | Sum.inr s => s.1) h
            exact hij this
          simp [hij, hne]
      · intro t _ hti
        simp [hti]
      · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Block-diagonal intertwining identity: `D^Q(cGraph α) * P = P * fromBlocks Q 0 0 D_loc`. -/
private theorem distSignlessLapMatrix_mul_eqPartBasis {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ * eqPartBasis (α := α) =
      eqPartBasis (α := α) *
        Matrix.fromBlocks ((quotientMatrixInt α).map (Int.castRingHom ℝ)) 0 0
          (Matrix.diagonal fun p : Σ i : Fin m, Fin (α i - 1) => localBlockEig α p.1) := by
  have heven_sub : ∀ k : Fin m, Even (m - k.1) ↔ Even k.1 := by
    intro k
    rw [Nat.even_sub (Nat.le_of_lt k.2)]
    simp [hm_even]
  have hodd_sub : ∀ k l : Fin m, Odd (m - max k.1 l.1) ↔ Odd (max k.1 l.1) := by
    intro k l
    have hle : max k.1 l.1 ≤ m := by omega
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, Nat.even_sub hle]
    simp [hm_even]
  have hentry : ∀ (u v : Σ i : Fin m, Fin (α i)),
      GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ u v =
        if u = v then (GoogleSpec.blockTransmission α u.1 : ℝ)
        else if u.1 = v.1 then (if Even u.1.1 then 1 else 2)
        else (if Odd (max u.1.1 v.1.1) then 1 else 2) := by
    intro u v
    simp only [GoogleSpec.distSignlessLapMatrix, GoogleSpec.transmissionMatrix,
      GoogleSpec.distanceMatrix, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
      cGraph_dist_eq hm hα, cGraph_transmission_eq hm hα]
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte, zero_add]
      by_cases h1 : u.1 = v.1
      · simp [GoogleSpec.cGraph, huv, h1, heven_sub]
      · simp [GoogleSpec.cGraph, huv, h1, hodd_sub]
  ext u col
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sum_type]
  cases col with
  | inl j =>
    have hrhs :
        (∑ x : Fin m, eqPartBasis (α := α) u (Sum.inl x) *
            Matrix.fromBlocks ((quotientMatrixInt α).map (Int.castRingHom ℝ)) 0 0
              (Matrix.diagonal fun p : Σ i : Fin m, Fin (α i - 1) => localBlockEig α p.1)
              (Sum.inl x) (Sum.inl j)) +
        (∑ i : Fin m, ∑ b : Fin (α i - 1), eqPartBasis (α := α) u (Sum.inr ⟨i, b⟩) *
            Matrix.fromBlocks ((quotientMatrixInt α).map (Int.castRingHom ℝ)) 0 0
              (Matrix.diagonal fun p : Σ i : Fin m, Fin (α i - 1) => localBlockEig α p.1)
              (Sum.inr ⟨i, b⟩) (Sum.inl j)) =
        ((quotientMatrixInt α u.1 j : ℤ) : ℝ) := by
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, Matrix.map_apply, eq_intCast]
      rw [Finset.sum_eq_single u.1]
      · simp [eqPartBasis]
      · intro k _ hku; simp [eqPartBasis, hku.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs]
    simp only [eqPartBasis, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, hentry, quotientMatrixInt, Matrix.of_apply]
      by_cases huj : u.1 = j
      · subst huj
        simp only [↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u.2)]
        have hself : (if u = ⟨u.1, u.2⟩ then (GoogleSpec.blockTransmission α u.1 : ℝ)
            else if Even u.1.1 then 1 else 2) =
            (GoogleSpec.blockTransmission α u.1 : ℝ) := by simp
        rw [hself]
        have hrest :
            (∑ b ∈ Finset.univ.erase u.2,
              if u = ⟨u.1, b⟩ then (GoogleSpec.blockTransmission α u.1 : ℝ)
              else if Even u.1.1 then 1 else 2) =
            (if Even u.1.1 then (1 : ℝ) else 2) * ((α u.1 : ℝ) - 1) := by
          have hcard : (Finset.univ.erase u.2 : Finset (Fin (α u.1))).card = α u.1 - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u.2), Finset.card_fin]
          calc
            _ = ∑ _b ∈ Finset.univ.erase u.2, (if Even u.1.1 then (1 : ℝ) else 2) := by
                  refine Finset.sum_congr rfl fun b hb => ?_
                  have hne : u ≠ ⟨u.1, b⟩ := fun h => Finset.ne_of_mem_erase hb (by cases u; cases h; rfl)
                  simp [hne]
            _ = ((α u.1 - 1 : ℕ) : ℝ) * (if Even u.1.1 then (1 : ℝ) else 2) := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]
            _ = (if Even u.1.1 then (1 : ℝ) else 2) * ((α u.1 : ℝ) - 1) := by
                  rw [Nat.cast_sub (hα u.1), Nat.cast_one, mul_comm]
        rw [hrest]
        push_cast
        split_ifs <;> ring
      · simp only [huj, ↓reduceIte]
        have hsum :
            (∑ b : Fin (α j),
              if u = ⟨j, b⟩ then (GoogleSpec.blockTransmission α u.1 : ℝ)
              else if Odd (max u.1.1 j.1) then 1 else 2) =
            (if Odd (max u.1.1 j.1) then (1 : ℝ) else 2) * (α j : ℝ) := by
          calc
            _ = ∑ _b : Fin (α j), (if Odd (max u.1.1 j.1) then (1 : ℝ) else 2) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  have hne : u ≠ ⟨j, b⟩ := fun h => huj (by cases u; cases h; rfl)
                  simp [hne]
            _ = (α j : ℝ) * (if Odd (max u.1.1 j.1) then (1 : ℝ) else 2) := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            _ = (if Odd (max u.1.1 j.1) then (1 : ℝ) else 2) * (α j : ℝ) := mul_comm _ _
        rw [hsum]
        push_cast
        split_ifs <;> ring
    · intro k _ hkj; simp [hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
  | inr p =>
    rcases p with ⟨j, k⟩
    have hrhs :
        (∑ x : Fin m, eqPartBasis (α := α) u (Sum.inl x) *
            Matrix.fromBlocks ((quotientMatrixInt α).map (Int.castRingHom ℝ)) 0 0
              (Matrix.diagonal fun q : Σ i : Fin m, Fin (α i - 1) => localBlockEig α q.1)
              (Sum.inl x) (Sum.inr ⟨j, k⟩)) +
        (∑ i : Fin m, ∑ b : Fin (α i - 1), eqPartBasis (α := α) u (Sum.inr ⟨i, b⟩) *
            Matrix.fromBlocks ((quotientMatrixInt α).map (Int.castRingHom ℝ)) 0 0
              (Matrix.diagonal fun q : Σ i : Fin m, Fin (α i - 1) => localBlockEig α q.1)
              (Sum.inr ⟨i, b⟩) (Sum.inr ⟨j, k⟩)) =
        eqPartBasis (α := α) u (Sum.inr ⟨j, k⟩) * localBlockEig α j := by
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        mul_zero, Finset.sum_const_zero, zero_add, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk
          have hne : (⟨j, b⟩ : Σ i : Fin m, Fin (α i - 1)) ≠ ⟨j, k⟩ := fun h =>
            hbk (by cases h; rfl)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hij
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : (⟨i, b⟩ : Σ t : Fin m, Fin (α t - 1)) ≠ ⟨j, k⟩ := fun h =>
          hij (by cases h; rfl)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hrhs]
    simp only [eqPartBasis, Matrix.of_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hlhs :
          (∑ b : Fin (α j),
            GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ u ⟨j, b⟩ *
              ((if b.1 = k.1 + 1 then (1 : ℝ) else 0) - (if b.1 = 0 then 1 else 0))) =
          GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ u
              ⟨j, ⟨k.1 + 1, by have := hα j; omega⟩⟩ -
            GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ u ⟨j, ⟨0, hα j⟩⟩ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single ⟨k.1 + 1, by have := hα j; omega⟩]
          · simp
          · intro b _ hb
            have : b.1 ≠ k.1 + 1 := fun h => hb (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_single ⟨0, hα j⟩]
          · simp
          · intro b _ hb
            have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [hlhs, hentry, hentry]
      rcases u with ⟨i, ⟨a, ha⟩⟩
      dsimp only
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, localBlockEig]
        have hklt : k.1 + 1 < α i := by have := k.2; have := hα i; omega
        by_cases hak : a = k.1 + 1
        · subst hak
          have hne0 : (⟨i, ⟨k.1 + 1, ha⟩⟩ : Σ t : Fin m, Fin (α t)) ≠ ⟨i, ⟨0, hα i⟩⟩ := by
            intro h; have := congrArg (fun z => z.2.1) h; dsimp at this; omega
          have heq : (⟨i, ⟨k.1 + 1, ha⟩⟩ : Σ t : Fin m, Fin (α t)) = ⟨i, ⟨k.1 + 1, hklt⟩⟩ := rfl
          simp [hne0, heq]
        · by_cases ha0 : a = 0
          · subst ha0
            have hnek : (⟨i, ⟨0, ha⟩⟩ : Σ t : Fin m, Fin (α t)) ≠ ⟨i, ⟨k.1 + 1, hklt⟩⟩ := by
              intro h; have := congrArg (fun z => z.2.1) h; dsimp at this; omega
            have heq : (⟨i, ⟨0, ha⟩⟩ : Σ t : Fin m, Fin (α t)) = ⟨i, ⟨0, hα i⟩⟩ := rfl
            simp [hnek, heq]
          · have hnek : (⟨i, ⟨a, ha⟩⟩ : Σ t : Fin m, Fin (α t)) ≠ ⟨i, ⟨k.1 + 1, hklt⟩⟩ := by
              intro h; exact hak (by simpa using congrArg (fun z => z.2.1) h)
            have hne0 : (⟨i, ⟨a, ha⟩⟩ : Σ t : Fin m, Fin (α t)) ≠ ⟨i, ⟨0, hα i⟩⟩ := by
              intro h; exact ha0 (by simpa using congrArg (fun z => z.2.1) h)
            simp [hak, ha0, hnek, hne0]
      · have hne1 : (⟨i, ⟨a, ha⟩⟩ : Σ t : Fin m, Fin (α t)) ≠
            ⟨j, ⟨k.1 + 1, by have := k.2; have := hα j; omega⟩⟩ := fun h =>
          hij (by simpa using congrArg Sigma.fst h)
        have hne2 : (⟨i, ⟨a, ha⟩⟩ : Σ t : Fin m, Fin (α t)) ≠ ⟨j, ⟨0, hα j⟩⟩ := fun h =>
          hij (by simpa using congrArg Sigma.fst h)
        simp [hij, hne1, hne2]
    · intro t _ htj; simp [htj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Universal Equitable-Partition Factorization Theorem**: for every connected `C`-graph
`cGraph α` (`2 ≤ m`, `Even m`, `∀ i, 1 ≤ α i`), the characteristic polynomial of `D^Q(cGraph α)`
factors as `charpoly(Q_{D^Q}(α)) * ∏_{i, k < α_i - 1} (X - localBlockEig α i)`. -/
theorem charpoly_cGraph_eq_quotient_mul_local {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly =
      ((quotientMatrixInt α).map (Int.castRingHom ℝ)).charpoly *
        ∏ p : Σ i : Fin m, Fin (α i - 1), (Polynomial.X - Polynomial.C (localBlockEig α p.1)) := by
  let e := blockSplitEquiv hα
  let M := GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ
  let B : Matrix (Fin m ⊕ Σ i : Fin m, Fin (α i - 1))
      (Fin m ⊕ Σ i : Fin m, Fin (α i - 1)) ℝ :=
    Matrix.fromBlocks ((quotientMatrixInt α).map (Int.castRingHom ℝ)) 0 0
      (Matrix.diagonal fun p : Σ i : Fin m, Fin (α i - 1) => localBlockEig α p.1)
  let Psq : Matrix (Fin m ⊕ Σ i : Fin m, Fin (α i - 1))
      (Fin m ⊕ Σ i : Fin m, Fin (α i - 1)) ℝ :=
    (eqPartBasis (α := α)).submatrix e id
  let Pinvsq : Matrix (Fin m ⊕ Σ i : Fin m, Fin (α i - 1))
      (Fin m ⊕ Σ i : Fin m, Fin (α i - 1)) ℝ :=
    (eqPartBasisInv (α := α)).submatrix id e
  let Msq : Matrix (Fin m ⊕ Σ i : Fin m, Fin (α i - 1))
      (Fin m ⊕ Σ i : Fin m, Fin (α i - 1)) ℝ :=
    Matrix.reindex e.symm e.symm M
  have hinv : Pinvsq * Psq = 1 := by
    ext x y
    change (∑ z, eqPartBasisInv (α := α) x (e z) * eqPartBasis (α := α) (e z) y) = (1 : Matrix _ _ ℝ) x y
    rw [Equiv.sum_comp e (fun j => eqPartBasisInv (α := α) x j * eqPartBasis (α := α) j y)]
    exact congrFun (congrFun (eqPartBasisInv_mul_eqPartBasis hα) x) y
  have hinter : Msq * Psq = Psq * B := by
    ext x y
    have h := congrFun (congrFun (distSignlessLapMatrix_mul_eqPartBasis hm hm_even hα) (e x)) y
    change (∑ z, M (e x) (e z) * eqPartBasis (α := α) (e z) y) =
      ∑ z, eqPartBasis (α := α) (e x) z * B z y
    rw [Equiv.sum_comp e (fun j => M (e x) j * eqPartBasis (α := α) j y)]
    exact h
  have hB_eq : B = Pinvsq * (Msq * Psq) := by
    rw [hinter, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hPsq_mul : Psq * Pinvsq = 1 := mul_eq_one_comm.mp hinv
  have hchar_B : B.charpoly = M.charpoly := by
    rw [hB_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hPsq_mul, Matrix.mul_one]
    exact Matrix.charpoly_reindex e.symm M
  rw [← hchar_B, Matrix.charpoly_fromBlocks_zero₂₁]
  congr 1
  simp [Matrix.charpoly_diagonal]

/-- **Quotient Multiplicity Reduction**: for every connected `C`-graph `cGraph α` and every
`θ ∉ distSignlessLapTrivialSet α`, the algebraic multiplicity of `θ` in `D^Q(cGraph α)` equals its
multiplicity in the `m × m` integer quotient matrix `quotientMatrixInt α`. -/
theorem count_roots_cGraph_eq_quotient {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m)
    {α : Fin m → ℕ} (hα : ∀ i, 1 ≤ α i) {θ : ℝ}
    (hθ : θ ∉ GoogleSpec.distSignlessLapTrivialSet α) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ =
      ((quotientMatrixInt α).map (Int.castRingHom ℝ)).charpoly.roots.count θ := by
  rw [Polynomial.count_roots, Polynomial.count_roots,
    charpoly_cGraph_eq_quotient_mul_local hm hm_even hα]
  have hq_ne : ((quotientMatrixInt α).map (Int.castRingHom ℝ)).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hprod_ne :
      (∏ p : Σ i : Fin m, Fin (α i - 1),
        (Polynomial.X - Polynomial.C (localBlockEig α p.1))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hq_ne hprod_ne)]
  have hzero :
      (∏ p : Σ i : Fin m, Fin (α i - 1),
        (Polynomial.X - Polynomial.C (localBlockEig α p.1))).rootMultiplicity θ = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero_iff.mpr
    intro hroot
    exfalso
    have heval :
        (∏ p : Σ i : Fin m, Fin (α i - 1),
          (Polynomial.X - Polynomial.C (localBlockEig α p.1))).eval θ ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun p _ => ?_
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      intro heq
      apply hθ
      refine ⟨p.1, by have := p.2.2; omega, ?_⟩
      unfold localBlockEig at heq
      by_cases he : Even p.1.1
      · left; exact ⟨he, by simpa [he] using heq⟩
      · right; exact ⟨Nat.not_even_iff_odd.mp he, by simpa [he] using heq⟩
    exact heval hroot
  omega

/-- Elementary Bezout certificate soundness: if `U * P + V * P' = C c` with `c ≠ 0`, then every
real root of `P` is simple (`rootMultiplicity ≤ 1`). -/
theorem rootMultiplicity_le_one_of_bezout {P U V : Polynomial ℝ} {c : ℝ} (hc : c ≠ 0)
    (hbez : U * P + V * Polynomial.derivative P = Polynomial.C c) (θ : ℝ) :
    P.rootMultiplicity θ ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ P.rootMultiplicity θ := by omega
  have hdvd : (Polynomial.X - Polynomial.C θ) ^ 2 ∣ P :=
    dvd_trans (pow_dvd_pow _ h2) (Polynomial.pow_rootMultiplicity_dvd P θ)
  rcases hdvd with ⟨R, hR⟩
  have hP0 : P.eval θ = 0 := by
    rw [hR]; simp
  have hdP0 : (Polynomial.derivative P).eval θ = 0 := by
    rw [hR, Polynomial.derivative_mul, Polynomial.derivative_pow]
    simp
  have heval := congrArg (Polynomial.eval θ) hbez
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hP0, hdP0,
    mul_zero, add_zero] at heval
  exact hc heval.symm

/-- **Unconditional `m = 2` Theorem**: Conjecture 5.5 holds for EVERY connected `C`-graph with
`m = 2` blocks of ANY positive sizes `α 0, α 1 ≥ 1`. -/
theorem conjDQDilworth_of_m_eq_two {α : Fin 2 → ℕ} (hα : ∀ i, 1 ≤ α i) {θ : ℝ}
    (hθ : θ ∉ GoogleSpec.distSignlessLapTrivialSet α) :
    (GoogleSpec.distSignlessLapMatrix (GoogleSpec.cGraph α) ℝ).charpoly.roots.count θ ≤
      GoogleSpec.dilworthNumber (GoogleSpec.cGraph α) := by
  rw [count_roots_cGraph_eq_quotient (by decide) ⟨1, rfl⟩ hα hθ, Polynomial.count_roots]
  set Q := (quotientMatrixInt α).map (Int.castRingHom ℝ)
  have hchar : Q.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (Q 0 0 + Q 1 1) * Polynomial.X +
        Polynomial.C (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, Matrix.diagonal]
    ring
  have hQ01 : (0 : ℝ) < Q 0 1 := by
    have h1 : 1 ≤ α 1 := hα 1
    simp only [Q, quotientMatrixInt, Matrix.map_apply, Matrix.of_apply, eq_intCast]
    have hne : (0 : Fin 2) ≠ 1 := by decide
    have hodd : Odd (max (0 : Fin 2).1 (1 : Fin 2).1) := by decide
    simp only [hne, hodd, ↓reduceIte]
    push_cast
    linarith [show (1 : ℝ) ≤ (α 1 : ℝ) by exact_mod_cast h1]
  have hQ10 : (0 : ℝ) < Q 1 0 := by
    have h0 : 1 ≤ α 0 := hα 0
    simp only [Q, quotientMatrixInt, Matrix.map_apply, Matrix.of_apply, eq_intCast]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hodd : Odd (max (1 : Fin 2).1 (0 : Fin 2).1) := by decide
    simp only [hne, hodd, ↓reduceIte]
    push_cast
    linarith [show (1 : ℝ) ≤ (α 0 : ℝ) by exact_mod_cast h0]
  have hdisc : (Q 0 0 - Q 1 1) ^ 2 + 4 * (Q 0 1 * Q 1 0) ≠ 0 := by nlinarith
  have hbez :
      ((-4 : Polynomial ℝ)) * Q.charpoly +
        ((2 : Polynomial ℝ) * Polynomial.X - Polynomial.C (Q 0 0 + Q 1 1)) *
          Polynomial.derivative Q.charpoly =
      Polynomial.C ((Q 0 0 - Q 1 1) ^ 2 + 4 * (Q 0 1 * Q 1 0)) := by
    rw [hchar]
    simp only [map_add, map_sub, map_mul, map_pow, Nat.cast_ofNat, map_ofNat,
      Polynomial.derivative_pow, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X]
    ring
  have hle1 : Q.charpoly.rootMultiplicity θ ≤ 1 :=
    rootMultiplicity_le_one_of_bezout hdisc hbez θ
  have : Nonempty (Σ i : Fin 2, Fin (α i)) := ⟨⟨0, ⟨0, hα 0⟩⟩⟩
  exact hle1.trans (one_le_google_dilworthNumber (GoogleSpec.cGraph α))

end Paper.BridgeCheck
