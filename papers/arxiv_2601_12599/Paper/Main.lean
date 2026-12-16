module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.Abel
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.Choose.Vandermonde

@[expose] public section

namespace Paper
namespace RingCommutativity

universe u

/-- The commutator `[x,y] = xy - yx`, following the conventions in the Introduction. -/
def commutator {R : Type*} [NonUnitalRing R] (x y : R) : R :=
  x * y - y * x

/-- An element is central when it commutes with every element of the ring. -/
def IsCentral {R : Type*} [NonUnitalRing R] (x : R) : Prop :=
  ∀ y : R, x * y = y * x

/-- Positive powers in a nonunital ring, defined recursively by `x¹ = x` and
`xⁿ⁺¹ = xⁿx`. Since a nonunital ring has no distinguished multiplicative identity, the auxiliary
value at exponent zero is set to zero. -/
def ringPow {R : Type*} [NonUnitalRing R] (x : R) : ℕ → R
  | 0 => 0
  | 1 => x
  | n + 2 => ringPow x (n + 1) * x

/-- A ring is reduced when it has no nonzero square-zero elements. -/
def IsReduced (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ x : R, ringPow x 2 = 0 → x = 0

/-- A ring is reversible when `xy = 0` implies `yx = 0`. -/
def IsReversible (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ x y : R, x * y = 0 → y * x = 0

/-- A ring is `n`-potent when every element satisfies `xⁿ = x`. -/
def NPotent (R : Type*) [NonUnitalRing R] (n : ℕ) : Prop :=
  ∀ x : R, ringPow x n = x

/-- The fixed-exponent Herstein condition `[xⁿ - x,y] = 0`. -/
def Herstein (R : Type*) [NonUnitalRing R] (n : ℕ) : Prop :=
  ∀ x y : R, commutator (ringPow x n - x) y = 0

/-- A ring is commutative when all products commute. -/
def IsCommutative (R : Type*) [NonUnitalRing R] : Prop :=
  ∀ x y : R, x * y = y * x

/-- The inner derivation `ad_x`, viewed as an `ℤ`-linear endomorphism. -/
def ad {R : Type*} [NonUnitalRing R] (x : R) : R →ₗ[ℤ] R where
  toFun y := commutator x y
  map_add' y z := by
    simp only [commutator, mul_add, add_mul]
    abel
  map_smul' z y := by
    let f : R →+ R :=
      { toFun := fun u => commutator x u
        map_zero' := by simp [commutator]
        map_add' := fun a b => by
          simp only [commutator, mul_add, add_mul]
          abel }
    exact f.map_zsmul z y

private lemma zmod_two_mul_self : ∀ x : ZMod 2, x * x = x := by
  decide

private lemma zmod_two_ringPow_two (x : ZMod 2) : ringPow x 2 = x := by
  change x * x = x
  exact zmod_two_mul_self x

/-- A concrete nondegenerate instance satisfying the principal ring-theoretic predicates. -/
theorem nonvacuity_witness :
    ∃ (R : Type) (_ : NonUnitalRing R),
      Nontrivial R ∧ IsReduced R ∧ IsReversible R ∧
        NPotent R 2 ∧ Herstein R 2 ∧ IsCommutative R := by
  refine ⟨ZMod 2, inferInstance,
    (⟨⟨1, 0, by decide⟩⟩ : Nontrivial (ZMod 2)), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [zmod_two_ringPow_two] at hx
    exact hx
  · intro x y hxy
    rw [mul_comm]
    exact hxy
  · intro x
    exact zmod_two_ringPow_two x
  · intro x y
    rw [zmod_two_ringPow_two, sub_self]
    simp [commutator]
  · intro x y
    exact mul_comm x y

private theorem int_smul_mul {R : Type u} [NonUnitalRing R] (t : ℤ) (x y : R) :
    (t • x) * y = t • (x * y) := by
  let f : R →+ R :=
    { toFun := fun z => z * y
      map_zero' := zero_mul y
      map_add' := fun a b => add_mul a b y }
  exact f.map_zsmul t x

private theorem mul_int_smul {R : Type u} [NonUnitalRing R] (t : ℤ) (x y : R) :
    x * (t • y) = t • (x * y) := by
  let f : R →+ R :=
    { toFun := fun z => x * z
      map_zero' := mul_zero x
      map_add' := fun a b => mul_add x a b }
  exact f.map_zsmul t y

private theorem reversible_of_reduced {R : Type u} [NonUnitalRing R] (hR : IsReduced R) :
    IsReversible R := by
  intro x y hxy
  apply hR (y * x)
  change (y * x) * (y * x) = 0
  calc
    (y * x) * (y * x) = y * (x * (y * x)) := mul_assoc y x (y * x)
    _ = y * ((x * y) * x) := by rw [← mul_assoc x y x]
    _ = y * (0 * x) := by rw [hxy]
    _ = 0 := by rw [zero_mul, mul_zero]

private theorem central_of_reversible_idempotent {R : Type u} [NonUnitalRing R]
    (hR : IsReversible R) {e : R} (he : e * e = e) : IsCentral e := by
  intro y
  have h1 : (y - y * e) * e = 0 := by
    rw [sub_mul, mul_assoc y e e, he, sub_self]
  have h1' : e * (y - y * e) = 0 := hR _ _ h1
  have hey : e * y = (e * y) * e := by
    rw [mul_sub, sub_eq_zero] at h1'
    rw [mul_assoc]
    exact h1'
  have h2 : e * (y - e * y) = 0 := by
    rw [mul_sub, ← mul_assoc e e y, he, sub_self]
  have h2' : (y - e * y) * e = 0 := hR _ _ h2
  have hye : y * e = (e * y) * e := by
    rw [sub_mul, sub_eq_zero] at h2'
    exact h2'
  exact hey.trans hye.symm

private theorem central_of_reduced_quadratic {R : Type u} [NonUnitalRing R]
    (hR : IsReduced R) (c : R) (t : ℤ) (h : ringPow c 2 = t • c) : IsCentral c := by
  intro y
  have hrev : IsReversible R := reversible_of_reduced hR
  have hc : c * c = t • c := h
  have h1 : c * (c * y - t • y) = 0 := by
    rw [mul_sub, ← mul_assoc c c y, hc, int_smul_mul t c y, mul_int_smul t c y, sub_self]
  have h2 : (y * c - t • y) * c = 0 := by
    rw [sub_mul, mul_assoc y c c, hc, mul_int_smul t y c, int_smul_mul t y c, sub_self]
  have hA : (c * y) * c = t • (y * c) := by
    have hz : (c * y - t • y) * c = 0 := hrev _ _ h1
    rw [sub_mul, int_smul_mul t y c, sub_eq_zero] at hz
    exact hz
  have hB : (c * y) * c = t • (c * y) := by
    have hz : c * (y * c - t • y) = 0 := hrev _ _ h2
    rw [mul_sub, mul_int_smul t c y, sub_eq_zero] at hz
    rw [← mul_assoc c y c] at hz
    exact hz
  have hdc : (c * y - y * c) * c = 0 := by
    rw [sub_mul, hA, mul_assoc y c c, hc, mul_int_smul t y c, sub_self]
  have hcd : c * (c * y - y * c) = 0 := by
    rw [mul_sub, ← mul_assoc c c y, hc, int_smul_mul t c y, ← mul_assoc c y c, hB,
      sub_self]
  have hdyc : ((c * y - y * c) * y) * c = 0 := by
    refine hrev c ((c * y - y * c) * y) ?_
    rw [← mul_assoc c (c * y - y * c) y, hcd, zero_mul]
  have hd2 : ringPow (c * y - y * c) 2 = 0 := by
    change (c * y - y * c) * (c * y - y * c) = 0
    calc
      (c * y - y * c) * (c * y - y * c)
          = ((c * y - y * c) * c) * y - ((c * y - y * c) * y) * c := by
            rw [mul_sub, ← mul_assoc (c * y - y * c) c y,
              ← mul_assoc (c * y - y * c) y c]
      _ = 0 := by rw [hdc, zero_mul, hdyc, sub_zero]
  exact sub_eq_zero.mp (hR (c * y - y * c) hd2)

private theorem ringPow_succ {R : Type u} [NonUnitalRing R] (x : R) {n : ℕ}
    (hn : 1 ≤ n) : ringPow x (n + 1) = ringPow x n * x := by
  cases n with
  | zero => omega
  | succ _ => rfl

private theorem ringPow_add_of_positive {R : Type u} [NonUnitalRing R] (x : R)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ringPow x (m + n) = ringPow x m * ringPow x n := by
  revert hn
  induction n with
  | zero =>
    intro hn
    omega
  | succ n ih =>
    intro _
    cases n with
    | zero => exact ringPow_succ x hm
    | succ n =>
      have hn0 : 1 ≤ n + 1 := by omega
      have hmn : 1 ≤ m + (n + 1) := by omega
      calc
        ringPow x (m + (n + 1 + 1))
            = ringPow x ((m + (n + 1)) + 1) :=
          congrArg (ringPow x) (by omega)
        _ = ringPow x (m + (n + 1)) * x := ringPow_succ x hmn
        _ = (ringPow x m * ringPow x (n + 1)) * x := by rw [ih hn0]
        _ = ringPow x m * (ringPow x (n + 1) * x) :=
          mul_assoc (ringPow x m) (ringPow x (n + 1)) x
        _ = ringPow x m * ringPow x (n + 1 + 1) := by
          rw [ringPow_succ x hn0]

/-- Reversible rings have central idempotents; the reduced-ring centrality and potent-power
consequences are stated independently so that no hypothesis is strengthened. -/
theorem idempotent_and_potent_power_central :
    (∀ (R : Type u) [NonUnitalRing R], IsReversible R →
      ∀ e : R, e * e = e → IsCentral e) ∧
    (∀ (R : Type u) [NonUnitalRing R], IsReduced R →
      ∀ (c : R) (t : ℤ), ringPow c 2 = t • c → IsCentral c) ∧
    (∀ (R : Type u) [NonUnitalRing R], IsReduced R →
      ∀ (c : R) (n : ℕ), 1 < n → ringPow c n = c →
        IsCentral (ringPow c (n - 1)) ∧
          ringPow (ringPow c (n - 1)) 2 = ringPow c (n - 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ hR e he
    exact central_of_reversible_idempotent hR he
  · intro R _ hR c t h
    exact central_of_reduced_quadratic hR c t h
  · intro R _ hR c n hn hcn
    have hrev : IsReversible R := reversible_of_reduced hR
    have he : ringPow c (n - 1) * ringPow c (n - 1) = ringPow c (n - 1) := by
      rcases n with _ | _ | k
      · omega
      · omega
      · rcases k with _ | k
        · exact hcn
        · calc
            ringPow c (k + 2) * ringPow c (k + 2)
                = ringPow c ((k + 2) + (k + 2)) :=
              (ringPow_add_of_positive c (by omega) (by omega)).symm
            _ = ringPow c ((k + 1) + (k + 3)) :=
              congrArg (ringPow c) (by omega)
            _ = ringPow c (k + 1) * ringPow c (k + 3) :=
              ringPow_add_of_positive c (by omega) (by omega)
            _ = ringPow c (k + 1) * c := by rw [hcn]
            _ = ringPow c (k + 2) := (ringPow_succ c (by omega)).symm
    exact ⟨central_of_reversible_idempotent hrev he, he⟩

private theorem ringPow_eq_zero_of_square_zero {R : Type u} [NonUnitalRing R] {x : R}
    (hx : ringPow x 2 = 0) {n : ℕ} (hn : 2 ≤ n) : ringPow x n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero => exact hx
  | succ m ih =>
    change ringPow x (m + 2) * x = 0
    rw [ih (by omega), zero_mul]

private theorem reduced_of_odd_potent {R : Type u} [NonUnitalRing R] {k : ℕ}
    (hk : 1 ≤ k) (hR : NPotent R (2 * k + 1)) : IsReduced R := by
  intro x hx
  have hz : ringPow x (2 * k + 1) = 0 :=
    ringPow_eq_zero_of_square_zero hx (by omega)
  exact (hR x).symm.trans hz

private theorem tripotent_of_odd_potent {R : Type u} [NonUnitalRing R] {k : ℕ}
    (hk : 1 ≤ k) (hR : NPotent R (2 * k + 1)) (x : R) :
    ringPow (ringPow x k) 3 = ringPow x k := by
  have hc3 : ringPow (ringPow x k) 3 = ringPow x (3 * k) := by
    calc
      ringPow (ringPow x k) 3
          = ringPow x k * ringPow x k * ringPow x k := rfl
      _ = ringPow x (k + k) * ringPow x k := by
        rw [← ringPow_add_of_positive x hk hk]
      _ = ringPow x (k + k + k) := by
        rw [← ringPow_add_of_positive x (by omega) hk]
      _ = ringPow x (3 * k) := congrArg (ringPow x) (by omega)
  rw [hc3]
  rcases k with _ | _ | k
  · omega
  · change ringPow x 3 = x
    exact hR x
  · calc
      ringPow x (3 * (k + 2))
          = ringPow x ((k + 1) + (2 * (k + 2) + 1)) :=
        congrArg (ringPow x) (by omega)
      _ = ringPow x (k + 1) * ringPow x (2 * (k + 2) + 1) :=
        ringPow_add_of_positive x (by omega) (by omega)
      _ = ringPow x (k + 1) * x := by rw [hR x]
      _ = ringPow x (k + 2) :=
        (ringPow_succ x (n := k + 1) (by omega)).symm

/-- In a `(2k+1)`-potent ring, every `k`-th power is central. -/
theorem odd_potent_power_central :
    ∀ (R : Type u) [NonUnitalRing R] (k : ℕ),
      1 ≤ k → NPotent R (2 * k + 1) →
        ∀ x : R, IsCentral (ringPow x k) := by
  intro R _ k hk hR x
  have hred : IsReduced R := reduced_of_odd_potent hk hR
  let c : R := ringPow x k
  have ht : ringPow c 3 = c := tripotent_of_odd_potent hk hR x
  have hccc : c * c * c = c := ht
  let e : R := c * c
  have hcc : c * c = e := rfl
  have hce : c * e = c := by
    change c * (c * c) = c
    rw [← mul_assoc]
    exact hccc
  have hec : e * c = c := hccc
  have hee : e * e = e := by
    calc
      e * e = (c * c) * (c * c) := rfl
      _ = (c * c * c) * c := by rw [← mul_assoc]
      _ = c * c := by rw [hccc]
      _ = e := rfl
  have hp : (c + e) * (c + e) = (2 : ℤ) • (c + e) := by
    calc
      (c + e) * (c + e)
          = c * c + c * e + e * c + e * e := by
            simp only [mul_add, add_mul]
            abel
      _ = e + c + c + e := by rw [hcc, hce, hec, hee]
      _ = (2 : ℤ) • (c + e) := by
        rw [two_zsmul]
        abel
  have hplus : IsCentral (c + e) := central_of_reduced_quadratic hred (c + e) 2 hp
  have he : IsCentral e :=
    central_of_reversible_idempotent (reversible_of_reduced hred) hee
  intro y
  have hplusy : (c + e) * y = y * (c + e) := hplus y
  have hey : e * y = y * e := he y
  calc
    c * y = (c + e - e) * y := by rw [add_sub_cancel_right]
    _ = (c + e) * y - e * y := sub_mul (c + e) e y
    _ = y * (c + e) - y * e := by rw [hplusy, hey]
    _ = y * (c + e - e) := by rw [mul_sub]
    _ = y * c := by rw [add_sub_cancel_right]

private theorem ringPow_neg_parity {R : Type u} [NonUnitalRing R] (x : R) (k : ℕ) :
    ringPow (-x) (2 * k + 1) = -ringPow x (2 * k + 1) ∧
      (1 ≤ k → ringPow (-x) (2 * k) = ringPow x (2 * k)) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun h => by omega⟩
  | succ k ih =>
    have hodd : ringPow (-x) (2 * k + 1) = -ringPow x (2 * k + 1) := ih.1
    have heven : ringPow (-x) (2 * (k + 1)) = ringPow x (2 * (k + 1)) := by
      calc
        ringPow (-x) (2 * (k + 1))
            = ringPow (-x) ((2 * k + 1) + 1) :=
          congrArg (ringPow (-x)) (by omega)
        _ = ringPow (-x) (2 * k + 1) * (-x) :=
          ringPow_succ (-x) (n := 2 * k + 1) (by omega)
        _ = (-ringPow x (2 * k + 1)) * (-x) := by rw [hodd]
        _ = ringPow x (2 * k + 1) * x := neg_mul_neg _ _
        _ = ringPow x ((2 * k + 1) + 1) :=
          (ringPow_succ x (n := 2 * k + 1) (by omega)).symm
        _ = ringPow x (2 * (k + 1)) :=
          congrArg (ringPow x) (by omega)
    refine ⟨?_, fun _ => heven⟩
    calc
      ringPow (-x) (2 * (k + 1) + 1)
          = ringPow (-x) (2 * (k + 1)) * (-x) :=
        ringPow_succ (-x) (n := 2 * (k + 1)) (by omega)
      _ = ringPow x (2 * (k + 1)) * (-x) := by rw [heven]
      _ = -(ringPow x (2 * (k + 1)) * x) := mul_neg _ _
      _ = -ringPow x (2 * (k + 1) + 1) := by
        rw [ringPow_succ x (n := 2 * (k + 1)) (by omega)]

/-- An even potent exponent greater than one forces additive characteristic two. -/
theorem even_potent_additive_char_two :
    ∀ (R : Type u) [NonUnitalRing R] (n : ℕ),
      1 < n → Even n → NPotent R n →
        ∀ x : R, x + x = 0 := by
  intro R _ n hn heven hR x
  rcases heven with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have hpar : ringPow (-x) (2 * k) = ringPow x (2 * k) :=
    (ringPow_neg_parity x k).2 hk1
  have hpow : ringPow (-x) n = ringPow x n := by
    calc
      ringPow (-x) n = ringPow (-x) (k + k) := congrArg (ringPow (-x)) hk
      _ = ringPow (-x) (2 * k) := congrArg (ringPow (-x)) (by omega)
      _ = ringPow x (2 * k) := hpar
      _ = ringPow x (k + k) := congrArg (ringPow x) (by omega)
      _ = ringPow x n := congrArg (ringPow x) hk.symm
  have hxneg : x = -x := by
    calc
      x = ringPow x n := (hR x).symm
      _ = ringPow (-x) n := hpow.symm
      _ = -x := hR (-x)
  calc
    x + x = (-x) + x := congrArg (fun y => y + x) hxneg
    _ = 0 := neg_add_cancel x

private theorem central_zsmul_square_of_central_symmetric
    {R : Type u} [NonUnitalRing R] (k : ℤ)
    (h : ∀ x y : R, IsCentral (k • (x * y + y * x))) :
    ∀ x : R, IsCentral (k • ringPow x 2) := by
  intro x y
  have hc := h x y x
  rw [int_smul_mul, mul_int_smul] at hc
  have hc' :
      k • (x * y * x + y * x * x) = k • (x * x * y + x * y * x) := by
    rw [add_mul, mul_add, ← mul_assoc x x y, ← mul_assoc x y x] at hc
    exact hc
  calc
    (k • ringPow x 2) * y = k • (x * x * y) :=
      int_smul_mul k (x * x) y
    _ = k • (x * x * y + x * y * x) - k • (x * y * x) := by
      rw [smul_add, add_sub_cancel_right]
    _ = k • (x * y * x + y * x * x) - k • (x * y * x) := by
      rw [← hc']
    _ = k • (y * x * x) := by
      rw [smul_add, add_sub_cancel_left]
    _ = y * (k • ringPow x 2) := by
      rw [mul_assoc y x x]
      exact (mul_int_smul k y (x * x)).symm

private theorem central_sub {R : Type u} [NonUnitalRing R] {a b : R}
    (ha : IsCentral a) (hb : IsCentral b) : IsCentral (a - b) := by
  intro z
  rw [sub_mul, mul_sub, ha z, hb z]

private theorem central_symmetric_of_central_square_add
    {R : Type u} [NonUnitalRing R]
    (h : ∀ x : R, IsCentral (ringPow x 2 + x)) :
    ∀ x y : R, IsCentral (x * y + y * x) := by
  intro x y
  have hsub :
      IsCentral
        ((ringPow (x + y) 2 + (x + y)) - (ringPow x 2 + x) -
          (ringPow y 2 + y)) :=
    central_sub (central_sub (h (x + y)) (h x)) (h y)
  have heq :
      (ringPow (x + y) 2 + (x + y)) - (ringPow x 2 + x) -
          (ringPow y 2 + y) = x * y + y * x := by
    change (x + y) * (x + y) + (x + y) - (x * x + x) - (y * y + y) =
      x * y + y * x
    simp only [mul_add, add_mul]
    abel
  rw [heq] at hsub
  exact hsub

private theorem even_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, Even (f i)) : Even (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases h a (Finset.mem_insert_self a s) with ⟨u, hu⟩
    rcases ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) with ⟨v, hv⟩
    exact ⟨u + v, by rw [hu, hv]; omega⟩

private theorem even_mul_of_even_left {a b : ℕ} (h : Even a) : Even (a * b) := by
  rcases h with ⟨c, hc⟩
  exact ⟨c * b, by rw [hc, add_mul]⟩

private theorem even_mul_of_even_right {a b : ℕ} (h : Even b) : Even (a * b) := by
  rcases h with ⟨c, hc⟩
  exact ⟨a * c, by rw [hc, mul_add]⟩

private theorem even_choose_two_pow : ∀ m : ℕ, 0 < m →
    ∀ r : ℕ, 0 < r → r < 2 ^ m → Even (Nat.choose (2 ^ m) r) := by
  intro m
  induction m with
  | zero =>
    intro hm
    omega
  | succ m ih =>
    intro _ r hr hrtop
    by_cases hm0 : m = 0
    · subst m
      change r < 2 at hrtop
      have hr1 : r = 1 := by omega
      subst r
      exact ⟨1, by decide⟩
    · have hmp : 0 < m := by omega
      let N := 2 ^ m
      have hN : 0 < N := pow_pos (by decide : 0 < 2) m
      have htop : 2 ^ (m + 1) = 2 * N := by
        rw [pow_succ]
        omega
      rw [htop] at hrtop ⊢
      have hlow : ∀ q : ℕ, 0 < q → q < N →
          Even (Nat.choose (2 * N) q) := by
        intro q hq hqN
        have hv : Nat.choose (2 * N) q =
            ∑ p ∈ Finset.antidiagonal q, N.choose p.1 * N.choose p.2 := by
          rw [two_mul]
          exact Nat.add_choose_eq N N q
        rw [hv]
        apply even_finset_sum
        intro p hp
        have hsum : p.1 + p.2 = q := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · have hp2 : 0 < p.2 := by omega
          have hp2lt : p.2 < N := by omega
          exact even_mul_of_even_right (ih hmp p.2 hp2 hp2lt)
        · have hp1pos : 0 < p.1 := by omega
          have hp1lt : p.1 < N := by omega
          exact even_mul_of_even_left (ih hmp p.1 hp1pos hp1lt)
      by_cases hlt : r < N
      · exact hlow r hr hlt
      · by_cases heq : r = N
        · subst r
          have hle : (N - 1) + 1 ≤ 2 * N - 1 := by omega
          have hsub : 2 * N - 1 - ((N - 1) + 1) = N - 1 := by omega
          have hs : Nat.choose (2 * N - 1) ((N - 1) + 1) =
              Nat.choose (2 * N - 1) (N - 1) := by
            calc
              Nat.choose (2 * N - 1) ((N - 1) + 1)
                  = Nat.choose (2 * N - 1) (2 * N - 1 - ((N - 1) + 1)) :=
                (Nat.choose_symm hle).symm
              _ = Nat.choose (2 * N - 1) (N - 1) := by
                rw [hsub]
          have hc : Nat.choose (2 * N) N =
              Nat.choose (2 * N - 1) (N - 1) +
                Nat.choose (2 * N - 1) (N - 1) := by
            calc
              Nat.choose (2 * N) N
                  = Nat.choose ((2 * N - 1) + 1) ((N - 1) + 1) :=
                congrArg₂ Nat.choose (by omega) (by omega)
              _ = Nat.choose (2 * N - 1) (N - 1) +
                    Nat.choose (2 * N - 1) ((N - 1) + 1) :=
                Nat.choose_succ_succ (2 * N - 1) (N - 1)
              _ = Nat.choose (2 * N - 1) (N - 1) +
                    Nat.choose (2 * N - 1) (N - 1) := by
                rw [hs]
          exact ⟨Nat.choose (2 * N - 1) (N - 1), hc⟩
        · have hspos : 0 < 2 * N - r := by omega
          have hslt : 2 * N - r < N := by omega
          have he : Even (Nat.choose (2 * N) (2 * N - r)) :=
            hlow (2 * N - r) hspos hslt
          have hle : r ≤ 2 * N := by omega
          have hsymm : Nat.choose (2 * N) r = Nat.choose (2 * N) (2 * N - r) :=
            (Nat.choose_symm hle).symm
          rw [hsymm]
          exact he

/-- Centrality consequences of symmetric products, the `x²+x` criterion, and parity of the
interior binomial coefficients of powers of two. -/
theorem centrality_and_binomial_helpers :
    (∀ (R : Type u) [NonUnitalRing R] (k : ℤ),
      (∀ x y : R, IsCentral (k • (x * y + y * x))) →
        ∀ x : R, IsCentral (k • ringPow x 2)) ∧
    (∀ (R : Type u) [NonUnitalRing R],
      (∀ x : R, IsCentral (ringPow x 2 + x)) → IsCommutative R) ∧
    (∀ n : ℕ, (∃ m : ℕ, 0 < m ∧ n = 2 ^ m) →
      ∀ r : ℕ, 0 < r → r < n → Even (Nat.choose n r)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ k h
    exact central_zsmul_square_of_central_symmetric k h
  · intro R _ h
    have hS : ∀ x y : R, IsCentral (x * y + y * x) :=
      central_symmetric_of_central_square_add h
    have h1 : ∀ x y : R, IsCentral ((1 : ℤ) • (x * y + y * x)) := by
      intro x y
      rw [one_zsmul]
      exact hS x y
    have hsq : ∀ x : R, IsCentral (ringPow x 2) := by
      intro x
      have hx := central_zsmul_square_of_central_symmetric 1 h1 x
      rw [one_zsmul] at hx
      exact hx
    have hx : ∀ x : R, IsCentral x := by
      intro x
      have hc := central_sub (h x) (hsq x)
      have heq : ringPow x 2 + x - ringPow x 2 = x := by abel
      rw [heq] at hc
      exact hc
    intro x y
    exact hx x y
  · intro n hn r hr hrn
    rcases hn with ⟨m, hm, rfl⟩
    exact even_choose_two_pow m hm r hr hrn

private theorem herstein_isCentral {R : Type u} [NonUnitalRing R] {n : ℕ}
    (hR : Herstein R n) (x : R) : IsCentral (ringPow x n - x) := by
  intro y
  apply sub_eq_zero.mp
  exact hR x y

private theorem double_commutator_of_even_herstein
    {R : Type u} [NonUnitalRing R] {n : ℕ}
    (hn : 1 < n) (heven : Even n) (hR : Herstein R n) :
    ∀ x y : R, commutator x y + commutator x y = 0 := by
  intro x y
  rcases heven with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by omega
  have hpow : ringPow (-x) n = ringPow x n := by
    calc
      ringPow (-x) n = ringPow (-x) (2 * k) :=
        congrArg (ringPow (-x)) (by omega)
      _ = ringPow x (2 * k) := (ringPow_neg_parity x k).2 hk1
      _ = ringPow x n := congrArg (ringPow x) (by omega)
  have hx : IsCentral (ringPow x n - x) := herstein_isCentral hR x
  have hneg : IsCentral (ringPow (-x) n - -x) := herstein_isCentral hR (-x)
  have htwo : IsCentral (x + x) := by
    have hc := central_sub hneg hx
    have heq :
        (ringPow (-x) n - -x) - (ringPow x n - x) = x + x := by
      rw [hpow]
      abel
    rw [heq] at hc
    exact hc
  have hxy := htwo y
  rw [add_mul, mul_add] at hxy
  calc
    commutator x y + commutator x y
        = (x * y + x * y) - (y * x + y * x) := by
          simp only [commutator]
          abel
    _ = 0 := sub_eq_zero.mpr hxy

private theorem two_smul_ad_eq_zero
    {R : Type u} [NonUnitalRing R]
    (h : ∀ x y : R, commutator x y + commutator x y = 0) (x : R) :
    (2 : ℤ) • ad x = 0 := by
  ext y
  change (2 : ℤ) • commutator x y = 0
  rw [two_zsmul]
  exact h x y

private theorem ad_mul_self_of_two_smul_ad
    {R : Type u} [NonUnitalRing R]
    (h : ∀ x : R, (2 : ℤ) • ad x = 0) (a : R) :
    ad a * ad a = ad (a * a) := by
  ext y
  change commutator a (commutator a y) = commutator (a * a) y
  have hc : (2 : ℤ) • commutator a y = 0 := by
    have hy := congrArg (fun f : R →ₗ[ℤ] R => f y) (h a)
    change (2 : ℤ) • commutator a y = 0 at hy
    exact hy
  have hm : (2 : ℤ) • (commutator a y * a) = 0 := by
    rw [← int_smul_mul, hc, zero_mul]
  have hmid : a * y * a + a * y * a = y * a * a + y * a * a := by
    rw [commutator, sub_mul, smul_sub, sub_eq_zero] at hm
    simpa only [two_zsmul] using hm
  calc
    commutator a (commutator a y)
        = a * (a * y - y * a) - (a * y - y * a) * a := by
          simp only [commutator]
    _ = a * a * y - a * y * a - a * y * a + y * a * a := by
          simp only [mul_sub, sub_mul, mul_assoc]
          abel
    _ = a * a * y - (a * y * a + a * y * a) + y * a * a := by
          abel
    _ = a * a * y - (y * a * a + y * a * a) + y * a * a := by
          rw [hmid]
    _ = a * a * y - y * a * a := by
          abel
    _ = commutator (a * a) y := by
          simp only [commutator, mul_assoc]

/-- The Herstein condition forces commutators to have additive order dividing two, and the
resulting identity `2 ad_x = 0` yields the iterated adjoint-power formula. -/
theorem ad_power_two_pow :
    (∀ (R : Type u) [NonUnitalRing R] (n : ℕ), 1 < n → Even n → Herstein R n →
      (∀ x y : R, commutator x y + commutator x y = 0) ∧
        (∀ x : R, (2 : ℤ) • ad x = 0)) ∧
    (∀ (R : Type u) [NonUnitalRing R],
      (∀ x : R, (2 : ℤ) • ad x = 0) →
        ∀ (x : R) (m : ℕ),
          (ad x) ^ (2 ^ m) = ad (ringPow x (2 ^ m))) := by
  refine ⟨?_, ?_⟩
  · intro R _ n hn heven hR
    have hcomm := double_commutator_of_even_herstein hn heven hR
    exact ⟨hcomm, fun x => two_smul_ad_eq_zero hcomm x⟩
  · intro R _ htwo x m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hN : 1 ≤ 2 ^ m := by
        have hpos : 0 < 2 ^ m := pow_pos (by decide : 0 < 2) m
        omega
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        rw [pow_succ]
        omega
      rw [hpow, pow_add, ih, ad_mul_self_of_two_smul_ad htwo]
      rw [← ringPow_add_of_positive x hN hN]

private theorem lem6_commutator_sub_left {R : Type u} [NonUnitalRing R]
    (a b y : R) :
    commutator (a - b) y = commutator a y - commutator b y := by
  simp only [commutator, sub_mul, mul_sub]
  abel

private theorem lem6_commutator_sub_right {R : Type u} [NonUnitalRing R]
    (x a b : R) :
    commutator x (a - b) = commutator x a - commutator x b := by
  simp only [commutator, sub_mul, mul_sub]
  abel

private theorem lem6_commutator_mul_left {R : Type u} [NonUnitalRing R]
    (a b y : R) :
    commutator (a * b) y = a * commutator b y + commutator a y * b := by
  simp only [commutator, mul_sub, sub_mul, mul_assoc]
  abel

private theorem lem6_commutator_mul_right {R : Type u} [NonUnitalRing R]
    (x a b : R) :
    commutator x (a * b) = commutator x a * b + a * commutator x b := by
  simp only [commutator, mul_sub, sub_mul, mul_assoc]
  abel

private theorem lem6_zsmul_eq_zero_of_even {R : Type u} [AddCommGroup R]
    {m : ℕ} (hm : Even m) {a : R} (ha : a + a = 0) :
    (m : ℤ) • a = 0 := by
  rcases hm with ⟨k, hk⟩
  rw [hk, Nat.cast_add, add_zsmul, ← smul_add, ha, smul_zero]

private theorem lem6_commutator_ringPow_left_of_commute
    {R : Type u} [NonUnitalRing R] {x y : R}
    (hc : commutator x (commutator x y) = 0) (k : ℕ) :
    commutator (ringPow x (k + 2)) y =
      ((k + 2 : ℕ) : ℤ) • (ringPow x (k + 1) * commutator x y) := by
  induction k with
  | zero =>
    change commutator (x * x) y = (2 : ℤ) • (x * commutator x y)
    have hxc : commutator x y * x = x * commutator x y :=
      (sub_eq_zero.mp hc).symm
    rw [lem6_commutator_mul_left, two_zsmul, hxc]
  | succ k ih =>
    have hxc : commutator x y * x = x * commutator x y :=
      (sub_eq_zero.mp hc).symm
    have hAx :
        (ringPow x (k + 1) * commutator x y) * x =
          ringPow x (k + 2) * commutator x y := by
      calc
        (ringPow x (k + 1) * commutator x y) * x
            = ringPow x (k + 1) * (commutator x y * x) :=
          mul_assoc (ringPow x (k + 1)) (commutator x y) x
        _ = ringPow x (k + 1) * (x * commutator x y) := by rw [hxc]
        _ = (ringPow x (k + 1) * x) * commutator x y :=
          (mul_assoc (ringPow x (k + 1)) x (commutator x y)).symm
        _ = ringPow x (k + 2) * commutator x y := by
          rw [ringPow_succ x (n := k + 1) (by omega)]
    have hcast :
        ((k + 3 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 := by omega
    calc
      commutator (ringPow x (k + 3)) y
          = ringPow x (k + 2) * commutator x y +
              commutator (ringPow x (k + 2)) y * x :=
        lem6_commutator_mul_left (ringPow x (k + 2)) x y
      _ = ringPow x (k + 2) * commutator x y +
            (((k + 2 : ℕ) : ℤ) • (ringPow x (k + 1) * commutator x y)) * x := by
        rw [ih]
      _ = ringPow x (k + 2) * commutator x y +
            ((k + 2 : ℕ) : ℤ) • (ringPow x (k + 2) * commutator x y) := by
        rw [int_smul_mul, hAx]
      _ = ((k + 3 : ℕ) : ℤ) • (ringPow x (k + 2) * commutator x y) := by
        rw [hcast, add_zsmul, one_zsmul]
        abel

private theorem lem6_commutator_ringPow_right_of_fixed
    {R : Type u} [NonUnitalRing R] {x c : R}
    (hc : commutator x c = c) (k : ℕ) :
    commutator x (ringPow c (k + 1)) =
      ((k + 1 : ℕ) : ℤ) • ringPow c (k + 1) := by
  induction k with
  | zero =>
    change commutator x c = (1 : ℤ) • c
    rw [one_zsmul]
    exact hc
  | succ k ih =>
    have hcast :
        ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) + 1 := by omega
    calc
      commutator x (ringPow c (k + 2))
          = commutator x (ringPow c (k + 1)) * c +
              ringPow c (k + 1) * commutator x c :=
        lem6_commutator_mul_right x (ringPow c (k + 1)) c
      _ = (((k + 1 : ℕ) : ℤ) • ringPow c (k + 1)) * c +
            ringPow c (k + 1) * c := by
        rw [ih, hc]
      _ = ((k + 1 : ℕ) : ℤ) • ringPow c (k + 2) + ringPow c (k + 2) := by
        rw [int_smul_mul, ringPow_succ c (n := k + 1) (by omega)]
      _ = ((k + 2 : ℕ) : ℤ) • ringPow c (k + 2) := by
        rw [hcast, add_zsmul, one_zsmul]

/-- Under the Herstein condition, an adjoint has neither nonzero square-zero values nor
nonzero fixed values. -/
theorem ad_square_eq_zero_or_self :
    ∀ (R : Type u) [NonUnitalRing R] (n : ℕ), 1 < n → Even n → Herstein R n →
      (∀ x y : R,
        commutator x (commutator x y) = 0 → commutator x y = 0) ∧
      (∀ x y : R,
        commutator x (commutator x y) = commutator x y → commutator x y = 0) := by
  intro R _ n hn heven hR
  have hdouble := double_commutator_of_even_herstein hn heven hR
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  constructor
  · intro x y hsquare
    let c : R := commutator x y
    have hc2 : c + c = 0 := hdouble x y
    have hHerstein : commutator (ringPow x (k + 2)) y = c := by
      have h := hR x y
      rw [lem6_commutator_sub_left] at h
      exact sub_eq_zero.mp h
    have hA2 :
        ringPow x (k + 1) * c + ringPow x (k + 1) * c = 0 := by
      rw [← mul_add, hc2, mul_zero]
    have hAz :
        ((k + 2 : ℕ) : ℤ) • (ringPow x (k + 1) * c) = 0 :=
      lem6_zsmul_eq_zero_of_even heven hA2
    calc
      c = commutator (ringPow x (k + 2)) y := hHerstein.symm
      _ = ((k + 2 : ℕ) : ℤ) • (ringPow x (k + 1) * c) :=
        lem6_commutator_ringPow_left_of_commute hsquare k
      _ = 0 := hAz
  · intro x y hfixed
    let c : R := commutator x y
    have hc2 : c + c = 0 := hdouble x y
    have hcentral : commutator x (ringPow c (k + 2) - c) = 0 := by
      unfold commutator
      exact sub_eq_zero.mpr (herstein_isCentral hR c x).symm
    have hsplit :
        commutator x (ringPow c (k + 2)) - commutator x c = 0 := by
      rw [← lem6_commutator_sub_right]
      exact hcentral
    have hexp :
        commutator x (ringPow c (k + 2)) =
          ((k + 2 : ℕ) : ℤ) • ringPow c (k + 2) :=
      lem6_commutator_ringPow_right_of_fixed hfixed (k + 1)
    have hp2 : ringPow c (k + 2) + ringPow c (k + 2) = 0 := by
      change ringPow c (k + 1) * c + ringPow c (k + 1) * c = 0
      rw [← mul_add, hc2, mul_zero]
    have hpz : ((k + 2 : ℕ) : ℤ) • ringPow c (k + 2) = 0 :=
      lem6_zsmul_eq_zero_of_even heven hp2
    have hc0 : ((k + 2 : ℕ) : ℤ) • ringPow c (k + 2) = c := by
      calc
        ((k + 2 : ℕ) : ℤ) • ringPow c (k + 2)
            = commutator x (ringPow c (k + 2)) := hexp.symm
        _ = commutator x c := sub_eq_zero.mp hsplit
        _ = c := hfixed
    exact (hpz.symm.trans hc0).symm

/-- Theorem 2.6: every 2-potent ring is commutative. -/
theorem two_potent_ring_commutative :
    ∀ (R : Type u) [NonUnitalRing R], NPotent R 2 → IsCommutative R := by
  intro R _ hR x y
  have hchar : ∀ z : R, z + z = 0 := by
    intro z
    have hz : z * z = z := hR z
    have h : (z + z) * (z + z) = z + z := hR (z + z)
    simp only [mul_add, add_mul] at h
    rw [hz] at h
    calc
      z + z = ((z + z) + (z + z)) - (z + z) := by abel
      _ = (z + z) - (z + z) := by rw [h]
      _ = 0 := sub_self (z + z)
  have hx : x * x = x := hR x
  have hy : y * y = y := hR y
  have h : (x + y) * (x + y) = x + y := hR (x + y)
  simp only [mul_add, add_mul] at h
  rw [hx, hy] at h
  have hxy : x * y + y * x = 0 := by
    calc
      x * y + y * x = ((x + y * x) + (x * y + y)) - (x + y) := by abel
      _ = (x + y) - (x + y) := by rw [h]
      _ = 0 := sub_self (x + y)
  exact add_right_cancel (hxy.trans (hchar (y * x)).symm)

/-- Theorem 2.7 (`thm:x3=x`): every `3`-potent ring is commutative. -/
theorem three_potent_ring_commutative :
    ∀ (R : Type u) [NonUnitalRing R], NPotent R 3 → IsCommutative R := by
  intro R _ hR x y
  exact odd_potent_power_central R 1 (by omega) hR x y

private lemma thm_ringPow_add_pos {R : Type*} [NonUnitalRing R] (x : R) :
    ∀ {a b : ℕ}, 0 < a → 0 < b → ringPow x (a + b) = ringPow x a * ringPow x b
  | a, 0, _, hb => absurd hb (by omega)
  | a, 1, ha, _ => by
      cases a with
      | zero => omega
      | succ k => rfl
  | a, b + 2, ha, _ => by
      have h1 : ringPow x (a + (b + 2)) = ringPow x (a + (b + 1)) * x := by
        cases a with
        | zero => omega
        | succ k =>
            have : k + 1 + (b + 2) = (k + b + 1) + 2 := by omega
            have h2 : k + 1 + (b + 1) = (k + b + 1) + 1 := by omega
            rw [this, h2]
            rfl
      have ih := thm_ringPow_add_pos x ha (by omega : 0 < b + 1)
      rw [h1, ih, mul_assoc]
      rfl

private lemma thm_ringPow_comm {R : Type*} [NonUnitalRing R] (x : R)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ringPow x a * ringPow x b = ringPow x b * ringPow x a := by
  rw [← thm_ringPow_add_pos x ha hb, Nat.add_comm, thm_ringPow_add_pos x hb ha]

private lemma thm_isCentral_add {R : Type*} [NonUnitalRing R] {a b : R}
    (ha : IsCentral a) (hb : IsCentral b) : IsCentral (a + b) := by
  intro y
  rw [add_mul, mul_add, ha y, hb y]

private lemma thm_isCentral_sub {R : Type*} [NonUnitalRing R] {a b : R}
    (ha : IsCentral a) (hb : IsCentral b) : IsCentral (a - b) := by
  intro y
  rw [sub_mul, mul_sub, ha y, hb y]

private lemma thm_isCentral_mul {R : Type*} [NonUnitalRing R] {a b : R}
    (ha : IsCentral a) (hb : IsCentral b) : IsCentral (a * b) := by
  intro y
  calc
    a * b * y = a * (b * y) := mul_assoc a b y
    _ = a * (y * b) := by rw [hb y]
    _ = (a * y) * b := (mul_assoc a y b).symm
    _ = (y * a) * b := by rw [ha y]
    _ = y * (a * b) := mul_assoc y a b

private lemma thm_isCentral_zsmul {R : Type*} [NonUnitalRing R] (k : ℤ) {a : R}
    (ha : IsCentral a) : IsCentral (k • a) := by
  intro y
  have h : commutator (k • a) y = 0 := by
    let f : R →+ R :=
      { toFun := fun u => commutator u y
        map_zero' := by simp [commutator]
        map_add' := fun u v => by
          simp only [commutator, add_mul, mul_add]
          abel }
    have h0 : f a = 0 := sub_eq_zero.mpr (ha y)
    change f (k • a) = 0
    rw [f.map_zsmul, h0, smul_zero]
  exact sub_eq_zero.mp h

private lemma thm_isReduced_of_npotent {R : Type*} [NonUnitalRing R] {n : ℕ}
    (hn : 2 ≤ n) (hR : NPotent R n) : IsReduced R := by
  intro x hx
  have hx2 : x * x = 0 := hx
  have hpow : ∀ m : ℕ, 2 ≤ m → ringPow x m = 0 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => omega
        | succ j =>
            cases j with
            | zero => exact hx2
            | succ l =>
                change ringPow x (l + 2) * x = 0
                rw [ih (by omega), zero_mul]
  exact (hR x).symm.trans (hpow n hn)

/-- Theorem 2.11 (`Thm:x4=x`): every `4`-potent ring is commutative. -/
theorem four_potent_ring_commutative :
    ∀ (R : Type u) [NonUnitalRing R], NPotent R 4 → IsCommutative R := by
  intro R _ hR
  have hchar : ∀ z : R, z + z = 0 :=
    even_potent_additive_char_two R 4 (by omega) ⟨2, rfl⟩ hR
  have hred : IsReduced R := thm_isReduced_of_npotent (by omega) hR
  apply centrality_and_binomial_helpers.2.1 R
  intro x
  have hx4 : ringPow x 4 = x := hR x
  have hxx : ringPow x 2 * x = x * ringPow x 2 := thm_ringPow_comm x 2 1 (by omega) (by omega)
  have hsq : ringPow (ringPow x 2 + x) 2 = (1 : ℤ) • (ringPow x 2 + x) := by
    rw [one_zsmul]
    change (ringPow x 2 + x) * (ringPow x 2 + x) = ringPow x 2 + x
    have h4 : ringPow x 2 * ringPow x 2 = x := by
      rw [← thm_ringPow_add_pos x (by omega : 0 < 2) (by omega : 0 < 2)]
      exact hx4
    calc
      (ringPow x 2 + x) * (ringPow x 2 + x)
          = ringPow x 2 * ringPow x 2 + (ringPow x 2 * x + x * ringPow x 2) + x * x := by
            simp only [add_mul, mul_add]; abel
      _ = x + (x * ringPow x 2 + x * ringPow x 2) + ringPow x 2 := by
            rw [h4, hxx]; rfl
      _ = x + 0 + ringPow x 2 := by rw [hchar (x * ringPow x 2)]
      _ = ringPow x 2 + x := by abel
  exact idempotent_and_potent_power_central.2.1 R hred (ringPow x 2 + x) 1 hsq

private lemma thm_add_ringPow_two_comm {R : Type*} [NonUnitalRing R] {a b : R}
    (hab : a * b = b * a) :
    ringPow (a + b) 2 = ringPow a 2 + (2 : ℤ) • (a * b) + ringPow b 2 := by
  change (a + b) * (a + b) = a * a + (2 : ℤ) • (a * b) + b * b
  rw [two_zsmul]
  simp only [add_mul, mul_add, ← hab]
  abel

private lemma thm_zsmul_mul_left {R : Type*} [NonUnitalRing R] (k : ℤ) (a b : R) :
    (k • a) * b = k • (a * b) := by
  let f : R →+ R :=
    { toFun := fun u => u * b
      map_zero' := zero_mul b
      map_add' := fun u v => add_mul u v b }
  exact f.map_zsmul k a

/-- Theorem 2.12 (`Thm:x5=x`): every `5`-potent ring is commutative. -/
theorem five_potent_ring_commutative :
    ∀ (R : Type u) [NonUnitalRing R], NPotent R 5 → IsCommutative R := by
  intro R _ hR
  have hx2 : ∀ x : R, IsCentral (ringPow x 2) :=
    odd_potent_power_central R 2 (by omega) hR
  have h2x : ∀ x : R, IsCentral ((2 : ℤ) • x) := by
    intro x
    have hcomm : ringPow x 2 * x = x * ringPow x 2 := thm_ringPow_comm x 2 1 (by omega) (by omega)
    have h2x3 : IsCentral ((2 : ℤ) • ringPow x 3) := by
      have heq : (2 : ℤ) • ringPow x 3 =
          ringPow (ringPow x 2 + x) 2 - ringPow (ringPow x 2) 2 - ringPow x 2 := by
        rw [thm_add_ringPow_two_comm hcomm]
        have h3 : ringPow x 2 * x = ringPow x 3 := rfl
        rw [h3]
        abel
      rw [heq]
      exact thm_isCentral_sub (thm_isCentral_sub (hx2 (ringPow x 2 + x)) (hx2 (ringPow x 2))) (hx2 x)
    have hmul : (2 : ℤ) • x = ((2 : ℤ) • ringPow x 3) * ringPow x 2 := by
      rw [thm_zsmul_mul_left, ← thm_ringPow_add_pos x (by omega : 0 < 3) (by omega : 0 < 2), hR x]
    rw [hmul]
    exact thm_isCentral_mul h2x3 (hx2 x)
  apply centrality_and_binomial_helpers.2.1 R
  intro x
  have hp5 : ringPow x 5 = x := hR x
  have hp6 : ringPow x 6 = ringPow x 2 := by
    change ringPow x 5 * x = x * x; rw [hp5]
  have hp7 : ringPow x 7 = ringPow x 3 := by
    change ringPow x 6 * x = ringPow x 2 * x; rw [hp6]
  have hp8 : ringPow x 8 = ringPow x 4 := by
    change ringPow x 7 * x = ringPow x 3 * x; rw [hp7]
  have hp9 : ringPow x 9 = x := by
    change ringPow x 8 * x = x; rw [hp8]; exact hp5
  have hp10 : ringPow x 10 = ringPow x 2 := by
    change ringPow x 9 * x = x * x; rw [hp9]
  have ha : ringPow x 2 * x = x * ringPow x 2 := thm_ringPow_comm x 2 1 (by omega) (by omega)
  set a := ringPow x 2
  have ha2 : ringPow a 2 = ringPow x 4 :=
    (thm_ringPow_add_pos x (by omega : 0 < 2) (by omega : 0 < 2)).symm
  have h1 : ringPow (a + x) 2 = ringPow x 4 + (2 : ℤ) • ringPow x 3 + ringPow x 2 := by
    rw [thm_add_ringPow_two_comm ha, ha2]; rfl
  have h2 : ringPow (a + x) 3 =
      ringPow x 6 + (3 : ℤ) • ringPow x 5 + (3 : ℤ) • ringPow x 4 + ringPow x 3 := by
    change ringPow (a + x) 2 * (a + x) = _
    rw [h1]
    simp only [add_mul, mul_add, thm_zsmul_mul_left]
    have m42 : ringPow x 4 * a = ringPow x 6 :=
      (thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 2)).symm
    have m41 : ringPow x 4 * x = ringPow x 5 := rfl
    have m32 : ringPow x 3 * a = ringPow x 5 :=
      (thm_ringPow_add_pos x (by omega : 0 < 3) (by omega : 0 < 2)).symm
    have m31 : ringPow x 3 * x = ringPow x 4 := rfl
    have m22 : ringPow x 2 * a = ringPow x 4 := ha2
    have m21 : ringPow x 2 * x = ringPow x 3 := rfl
    rw [m42, m41, m32, m31, m22, m21]
    abel
  have h3 : ringPow (a + x) 4 =
      ringPow x 8 + (4 : ℤ) • ringPow x 7 + (6 : ℤ) • ringPow x 6 +
        (4 : ℤ) • ringPow x 5 + ringPow x 4 := by
    change ringPow (a + x) 3 * (a + x) = _
    rw [h2]
    simp only [add_mul, mul_add, thm_zsmul_mul_left]
    have m62 : ringPow x 6 * a = ringPow x 8 :=
      (thm_ringPow_add_pos x (by omega : 0 < 6) (by omega : 0 < 2)).symm
    have m61 : ringPow x 6 * x = ringPow x 7 := rfl
    have m52 : ringPow x 5 * a = ringPow x 7 :=
      (thm_ringPow_add_pos x (by omega : 0 < 5) (by omega : 0 < 2)).symm
    have m51 : ringPow x 5 * x = ringPow x 6 := rfl
    have m42 : ringPow x 4 * a = ringPow x 6 :=
      (thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 2)).symm
    have m41 : ringPow x 4 * x = ringPow x 5 := rfl
    have m32 : ringPow x 3 * a = ringPow x 5 :=
      (thm_ringPow_add_pos x (by omega : 0 < 3) (by omega : 0 < 2)).symm
    have m31 : ringPow x 3 * x = ringPow x 4 := rfl
    rw [m62, m61, m52, m51, m42, m41, m32, m31]
    abel
  have h4 : ringPow (a + x) 5 =
      ringPow x 10 + (5 : ℤ) • ringPow x 9 + (10 : ℤ) • ringPow x 8 +
        (10 : ℤ) • ringPow x 7 + (5 : ℤ) • ringPow x 6 + ringPow x 5 := by
    change ringPow (a + x) 4 * (a + x) = _
    rw [h3]
    simp only [add_mul, mul_add, thm_zsmul_mul_left]
    have m82 : ringPow x 8 * a = ringPow x 10 :=
      (thm_ringPow_add_pos x (by omega : 0 < 8) (by omega : 0 < 2)).symm
    have m81 : ringPow x 8 * x = ringPow x 9 := rfl
    have m72 : ringPow x 7 * a = ringPow x 9 :=
      (thm_ringPow_add_pos x (by omega : 0 < 7) (by omega : 0 < 2)).symm
    have m71 : ringPow x 7 * x = ringPow x 8 := rfl
    have m62 : ringPow x 6 * a = ringPow x 8 :=
      (thm_ringPow_add_pos x (by omega : 0 < 6) (by omega : 0 < 2)).symm
    have m61 : ringPow x 6 * x = ringPow x 7 := rfl
    have m52 : ringPow x 5 * a = ringPow x 7 :=
      (thm_ringPow_add_pos x (by omega : 0 < 5) (by omega : 0 < 2)).symm
    have m51 : ringPow x 5 * x = ringPow x 6 := rfl
    have m42 : ringPow x 4 * a = ringPow x 6 :=
      (thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 2)).symm
    have m41 : ringPow x 4 * x = ringPow x 5 := rfl
    rw [m82, m81, m72, m71, m62, m61, m52, m51, m42, m41]
    abel
  have heq : ringPow x 2 + x =
      (2 : ℤ) • ((5 : ℤ) • ringPow x 4 + (5 : ℤ) • ringPow x 3 +
        (3 : ℤ) • ringPow x 2 + (3 : ℤ) • x) := by
    calc
      ringPow x 2 + x = ringPow (a + x) 5 := (hR (a + x)).symm
      _ = ringPow x 10 + (5 : ℤ) • ringPow x 9 + (10 : ℤ) • ringPow x 8 +
            (10 : ℤ) • ringPow x 7 + (5 : ℤ) • ringPow x 6 + ringPow x 5 := h4
      _ = ringPow x 2 + (5 : ℤ) • x + (10 : ℤ) • ringPow x 4 +
            (10 : ℤ) • ringPow x 3 + (5 : ℤ) • ringPow x 2 + x := by
          rw [hp10, hp9, hp8, hp7, hp6, hp5]
      _ = (2 : ℤ) • ((5 : ℤ) • ringPow x 4 + (5 : ℤ) • ringPow x 3 +
            (3 : ℤ) • ringPow x 2 + (3 : ℤ) • x) := by abel
  rw [heq]
  exact h2x _

private lemma thm_ringPow_neg_even {R : Type*} [NonUnitalRing R] (x : R) :
    ∀ k : ℕ, 0 < k → ringPow (-x) (2 * k) = ringPow x (2 * k)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
      change (-x) * (-x) = x * x
      exact neg_mul_neg x x
  | k + 2, _ => by
      have h1 : 2 * (k + 2) = 2 * (k + 1) + 2 := by omega
      rw [h1, thm_ringPow_add_pos (-x) (by omega) (by omega),
          thm_ringPow_add_pos x (by omega) (by omega),
          thm_ringPow_neg_even x (k + 1) (by omega),
          thm_ringPow_neg_even x 1 (by omega)]

private lemma thm_ringPow_neg_odd {R : Type*} [NonUnitalRing R] (x : R) :
    ∀ k : ℕ, ringPow (-x) (2 * k + 1) = -ringPow x (2 * k + 1)
  | 0 => rfl
  | k + 1 => by
      rw [thm_ringPow_add_pos (-x) (by omega : 0 < 2 * (k + 1)) (by omega : 0 < 1),
          thm_ringPow_add_pos x (by omega : 0 < 2 * (k + 1)) (by omega : 0 < 1),
          thm_ringPow_neg_even x (k + 1) (by omega)]
      exact mul_neg (ringPow x (2 * (k + 1))) x

/-- Theorem 2.13 (`Thm:x7=x`): every `7`-potent ring is commutative. -/
theorem seven_potent_ring_commutative :
    ∀ (R : Type u) [NonUnitalRing R], NPotent R 7 → IsCommutative R := by
  intro R _ hR
  have hx3 : ∀ x : R, IsCentral (ringPow x 3) :=
    odd_potent_power_central R 3 (by omega) hR
  have h3_x2_add_x : ∀ x : R, IsCentral ((3 : ℤ) • (ringPow x 2 + x)) := by
    intro x
    set a := ringPow x 2
    have ha : a * x = x * a := thm_ringPow_comm x 2 1 (by omega) (by omega)
    have ha2 : ringPow a 2 = ringPow x 4 :=
      (thm_ringPow_add_pos x (by omega : 0 < 2) (by omega : 0 < 2)).symm
    have hsq : ringPow (a + x) 2 = ringPow x 4 + (2 : ℤ) • ringPow x 3 + ringPow x 2 := by
      rw [thm_add_ringPow_two_comm ha, ha2]; rfl
    have hcube : ringPow (a + x) 3 =
        ringPow x 6 + (3 : ℤ) • ringPow x 5 + (3 : ℤ) • ringPow x 4 + ringPow x 3 := by
      change ringPow (a + x) 2 * (a + x) = _
      rw [hsq]
      simp only [add_mul, mul_add, thm_zsmul_mul_left]
      have m42 : ringPow x 4 * a = ringPow x 6 :=
        (thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 2)).symm
      have m41 : ringPow x 4 * x = ringPow x 5 := rfl
      have m32 : ringPow x 3 * a = ringPow x 5 :=
        (thm_ringPow_add_pos x (by omega : 0 < 3) (by omega : 0 < 2)).symm
      have m31 : ringPow x 3 * x = ringPow x 4 := rfl
      have m22 : ringPow x 2 * a = ringPow x 4 := ha2
      have m21 : ringPow x 2 * x = ringPow x 3 := rfl
      rw [m42, m41, m32, m31, m22, m21]
      abel
    have h354 : IsCentral ((3 : ℤ) • (ringPow x 5 + ringPow x 4)) := by
      have heq : (3 : ℤ) • (ringPow x 5 + ringPow x 4) =
          ringPow (a + x) 3 - ringPow (ringPow x 2) 3 - ringPow x 3 := by
        have hp23 : ringPow (ringPow x 2) 3 = ringPow x 6 := by
          change ringPow a 2 * a = ringPow x 6
          rw [ha2]
          exact (thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 2)).symm
        rw [hcube, hp23]
        abel
      rw [heq]
      exact thm_isCentral_sub (thm_isCentral_sub (hx3 (a + x)) (hx3 (ringPow x 2))) (hx3 x)
    have hmul : (3 : ℤ) • (ringPow x 2 + x) =
        ((3 : ℤ) • (ringPow x 5 + ringPow x 4)) * ringPow x 3 := by
      rw [thm_zsmul_mul_left, add_mul,
          ← thm_ringPow_add_pos x (by omega : 0 < 5) (by omega : 0 < 3),
          ← thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 3)]
      have hp8 : ringPow x 8 = ringPow x 2 := by
        change ringPow x 7 * x = x * x; rw [hR x]
      rw [hp8, hR x]
    rw [hmul]
    exact thm_isCentral_mul h354 (hx3 x)
  have h3x2 : ∀ x : R, IsCentral ((3 : ℤ) • ringPow x 2) := by
    apply centrality_and_binomial_helpers.1 R 3
    intro x y
    have heq : (3 : ℤ) • (x * y + y * x) =
        (3 : ℤ) • (ringPow (x + y) 2 + (x + y)) -
          (3 : ℤ) • (ringPow x 2 + x) - (3 : ℤ) • (ringPow y 2 + y) := by
      have hxy : ringPow (x + y) 2 = ringPow x 2 + x * y + y * x + ringPow y 2 := by
        change (x + y) * (x + y) = x * x + x * y + y * x + y * y
        simp only [add_mul, mul_add]; abel
      rw [hxy]
      abel
    rw [heq]
    exact thm_isCentral_sub (thm_isCentral_sub (h3_x2_add_x (x + y)) (h3_x2_add_x x)) (h3_x2_add_x y)
  have h3x : ∀ x : R, IsCentral ((3 : ℤ) • x) := by
    intro x
    have heq : (3 : ℤ) • x = (3 : ℤ) • (ringPow x 2 + x) - (3 : ℤ) • ringPow x 2 := by abel
    rw [heq]
    exact thm_isCentral_sub (h3_x2_add_x x) (h3x2 x)
  have hpoly : ∀ x : R, IsCentral ((2 : ℤ) • ringPow x 5 + (2 : ℤ) • ringPow x 4 + ringPow x 2 + x) := by
    intro x
    set a := ringPow x 2
    have ha : a * x = x * a := thm_ringPow_comm x 2 1 (by omega) (by omega)
    have ha2 : ringPow a 2 = ringPow x 4 :=
      (thm_ringPow_add_pos x (by omega : 0 < 2) (by omega : 0 < 2)).symm
    have hmul_a : ∀ k : ℕ, 0 < k → ringPow x k * a = ringPow x (k + 2) := fun k hk =>
      (thm_ringPow_add_pos x hk (by omega : 0 < 2)).symm
    have hmul_x : ∀ k : ℕ, 0 < k → ringPow x k * x = ringPow x (k + 1) := fun k hk =>
      (thm_ringPow_add_pos x hk (by omega : 0 < 1)).symm
    have h2 : ringPow (a + x) 2 = ringPow x 4 + (2 : ℤ) • ringPow x 3 + ringPow x 2 := by
      rw [thm_add_ringPow_two_comm ha, ha2]; rfl
    have h3 : ringPow (a + x) 3 =
        ringPow x 6 + (3 : ℤ) • ringPow x 5 + (3 : ℤ) • ringPow x 4 + ringPow x 3 := by
      change ringPow (a + x) 2 * (a + x) = _
      rw [h2]
      simp only [add_mul, mul_add, thm_zsmul_mul_left,
        hmul_a 4 (by omega), hmul_x 4 (by omega), hmul_a 3 (by omega), hmul_x 3 (by omega),
        hmul_a 2 (by omega), hmul_x 2 (by omega)]
      abel
    have h4 : ringPow (a + x) 4 =
        ringPow x 8 + (4 : ℤ) • ringPow x 7 + (6 : ℤ) • ringPow x 6 +
          (4 : ℤ) • ringPow x 5 + ringPow x 4 := by
      change ringPow (a + x) 3 * (a + x) = _
      rw [h3]
      simp only [add_mul, mul_add, thm_zsmul_mul_left,
        hmul_a 6 (by omega), hmul_x 6 (by omega), hmul_a 5 (by omega), hmul_x 5 (by omega),
        hmul_a 4 (by omega), hmul_x 4 (by omega), hmul_a 3 (by omega), hmul_x 3 (by omega)]
      abel
    have h5 : ringPow (a + x) 5 =
        ringPow x 10 + (5 : ℤ) • ringPow x 9 + (10 : ℤ) • ringPow x 8 +
          (10 : ℤ) • ringPow x 7 + (5 : ℤ) • ringPow x 6 + ringPow x 5 := by
      change ringPow (a + x) 4 * (a + x) = _
      rw [h4]
      simp only [add_mul, mul_add, thm_zsmul_mul_left,
        hmul_a 8 (by omega), hmul_x 8 (by omega), hmul_a 7 (by omega), hmul_x 7 (by omega),
        hmul_a 6 (by omega), hmul_x 6 (by omega), hmul_a 5 (by omega), hmul_x 5 (by omega),
        hmul_a 4 (by omega), hmul_x 4 (by omega)]
      abel
    have h6 : ringPow (a + x) 6 =
        ringPow x 12 + (6 : ℤ) • ringPow x 11 + (15 : ℤ) • ringPow x 10 +
          (20 : ℤ) • ringPow x 9 + (15 : ℤ) • ringPow x 8 + (6 : ℤ) • ringPow x 7 +
          ringPow x 6 := by
      change ringPow (a + x) 5 * (a + x) = _
      rw [h5]
      simp only [add_mul, mul_add, thm_zsmul_mul_left,
        hmul_a 10 (by omega), hmul_x 10 (by omega), hmul_a 9 (by omega), hmul_x 9 (by omega),
        hmul_a 8 (by omega), hmul_x 8 (by omega), hmul_a 7 (by omega), hmul_x 7 (by omega),
        hmul_a 6 (by omega), hmul_x 6 (by omega), hmul_a 5 (by omega), hmul_x 5 (by omega)]
      abel
    have h7 : ringPow (a + x) 7 =
        ringPow x 14 + (7 : ℤ) • ringPow x 13 + (21 : ℤ) • ringPow x 12 +
          (35 : ℤ) • ringPow x 11 + (35 : ℤ) • ringPow x 10 + (21 : ℤ) • ringPow x 9 +
          (7 : ℤ) • ringPow x 8 + ringPow x 7 := by
      change ringPow (a + x) 6 * (a + x) = _
      rw [h6]
      simp only [add_mul, mul_add, thm_zsmul_mul_left,
        hmul_a 12 (by omega), hmul_x 12 (by omega), hmul_a 11 (by omega), hmul_x 11 (by omega),
        hmul_a 10 (by omega), hmul_x 10 (by omega), hmul_a 9 (by omega), hmul_x 9 (by omega),
        hmul_a 8 (by omega), hmul_x 8 (by omega), hmul_a 7 (by omega), hmul_x 7 (by omega),
        hmul_a 6 (by omega), hmul_x 6 (by omega)]
      abel
    have hp7 : ringPow x 7 = x := hR x
    have hp8 : ringPow x 8 = ringPow x 2 := by change ringPow x 7 * x = x * x; rw [hp7]
    have hp9 : ringPow x 9 = ringPow x 3 := by change ringPow x 8 * x = ringPow x 2 * x; rw [hp8]
    have hp10 : ringPow x 10 = ringPow x 4 := by change ringPow x 9 * x = ringPow x 3 * x; rw [hp9]
    have hp11 : ringPow x 11 = ringPow x 5 := by change ringPow x 10 * x = ringPow x 4 * x; rw [hp10]
    have hp12 : ringPow x 12 = ringPow x 6 := by change ringPow x 11 * x = ringPow x 5 * x; rw [hp11]
    have hp13 : ringPow x 13 = x := by change ringPow x 12 * x = x; rw [hp12]; exact hp7
    have hp14 : ringPow x 14 = ringPow x 2 := by change ringPow x 13 * x = x * x; rw [hp13]
    have heq : ringPow x 2 + x =
        ringPow x 2 + (7 : ℤ) • x + (21 : ℤ) • ringPow x 6 + (35 : ℤ) • ringPow x 5 +
          (35 : ℤ) • ringPow x 4 + (21 : ℤ) • ringPow x 3 + (7 : ℤ) • ringPow x 2 + x := by
      calc
        ringPow x 2 + x = ringPow (a + x) 7 := (hR (a + x)).symm
        _ = _ := h7
        _ = _ := by rw [hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7]
    have htarget : (2 : ℤ) • ringPow x 5 + (2 : ℤ) • ringPow x 4 + ringPow x 2 + x =
        (3 : ℤ) • (-((2 : ℤ) • x + (7 : ℤ) • ringPow x 6 + (11 : ℤ) • ringPow x 5 +
          (11 : ℤ) • ringPow x 4 + (7 : ℤ) • ringPow x 3 + (2 : ℤ) • ringPow x 2)) := by
      have hzero : (ringPow x 2 + (7 : ℤ) • x + (21 : ℤ) • ringPow x 6 + (35 : ℤ) • ringPow x 5 +
            (35 : ℤ) • ringPow x 4 + (21 : ℤ) • ringPow x 3 + (7 : ℤ) • ringPow x 2 + x) -
            (ringPow x 2 + x) = 0 := sub_eq_zero.mpr heq.symm
      calc
        (2 : ℤ) • ringPow x 5 + (2 : ℤ) • ringPow x 4 + ringPow x 2 + x
            = ((ringPow x 2 + (7 : ℤ) • x + (21 : ℤ) • ringPow x 6 + (35 : ℤ) • ringPow x 5 +
                (35 : ℤ) • ringPow x 4 + (21 : ℤ) • ringPow x 3 + (7 : ℤ) • ringPow x 2 + x) -
                (ringPow x 2 + x)) +
              (3 : ℤ) • (-((2 : ℤ) • x + (7 : ℤ) • ringPow x 6 + (11 : ℤ) • ringPow x 5 +
                (11 : ℤ) • ringPow x 4 + (7 : ℤ) • ringPow x 3 + (2 : ℤ) • ringPow x 2)) := by
              abel
        _ = 0 + _ := by rw [hzero]
        _ = _ := zero_add _
    rw [htarget]
    exact h3x _
  intro x
  have hpx := hpoly x
  have hpnx := hpoly (-x)
  have hn5 : ringPow (-x) 5 = -ringPow x 5 := thm_ringPow_neg_odd x 2
  have hn4 : ringPow (-x) 4 = ringPow x 4 := thm_ringPow_neg_even x 2 (by omega)
  have hn2 : ringPow (-x) 2 = ringPow x 2 := thm_ringPow_neg_even x 1 (by omega)
  rw [hn5, hn4, hn2] at hpnx
  have h42 : IsCentral ((4 : ℤ) • ringPow x 4 + (2 : ℤ) • ringPow x 2) := by
    have heq : (4 : ℤ) • ringPow x 4 + (2 : ℤ) • ringPow x 2 =
        ((2 : ℤ) • ringPow x 5 + (2 : ℤ) • ringPow x 4 + ringPow x 2 + x) +
        ((2 : ℤ) • (-ringPow x 5) + (2 : ℤ) • ringPow x 4 + ringPow x 2 + -x) := by abel
    rw [heq]
    exact thm_isCentral_add hpx hpnx
  have hx4_sub_x2 : IsCentral (ringPow x 4 - ringPow x 2) := by
    have heq : ringPow x 4 - ringPow x 2 =
        ((4 : ℤ) • ringPow x 4 + (2 : ℤ) • ringPow x 2) -
          (3 : ℤ) • (ringPow x 4 + ringPow x 2) := by abel
    rw [heq]
    exact thm_isCentral_sub h42 (h3x _)
  have hx2_add_x4 : IsCentral (ringPow x 2 + ringPow x 4) := by
    have heq : ringPow x 2 + ringPow x 4 =
        (ringPow x 4 - ringPow x 2) * (ringPow x 4 - ringPow x 2) +
          (2 : ℤ) • (ringPow x 3 * ringPow x 3) := by
      have m44 : ringPow x 4 * ringPow x 4 = ringPow x 2 := by
        rw [← thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 4)]
        change ringPow x 7 * x = x * x; rw [hR x]
      have m42 : ringPow x 4 * ringPow x 2 = ringPow x 6 :=
        (thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 2)).symm
      have m24 : ringPow x 2 * ringPow x 4 = ringPow x 6 :=
        (thm_ringPow_add_pos x (by omega : 0 < 2) (by omega : 0 < 4)).symm
      have m22 : ringPow x 2 * ringPow x 2 = ringPow x 4 :=
        (thm_ringPow_add_pos x (by omega : 0 < 2) (by omega : 0 < 2)).symm
      have m33 : ringPow x 3 * ringPow x 3 = ringPow x 6 :=
        (thm_ringPow_add_pos x (by omega : 0 < 3) (by omega : 0 < 3)).symm
      simp only [sub_mul, mul_sub, m44, m42, m24, m22, m33]
      abel
    rw [heq]
    exact thm_isCentral_add (thm_isCentral_mul hx4_sub_x2 hx4_sub_x2)
      (thm_isCentral_zsmul 2 (thm_isCentral_mul (hx3 x) (hx3 x)))
  have h2x2 : IsCentral ((2 : ℤ) • ringPow x 2) := by
    have heq : (2 : ℤ) • ringPow x 2 = (ringPow x 2 + ringPow x 4) - (ringPow x 4 - ringPow x 2) := by
      abel
    rw [heq]
    exact thm_isCentral_sub hx2_add_x4 hx4_sub_x2
  have hx2 : IsCentral (ringPow x 2) := by
    have heq : ringPow x 2 = (3 : ℤ) • ringPow x 2 - (2 : ℤ) • ringPow x 2 := by abel
    rw [heq]
    exact thm_isCentral_sub (h3x2 x) h2x2
  have hx_eq : x = (ringPow x 2 * ringPow x 2) * ringPow x 3 := by
    rw [← thm_ringPow_add_pos x (by omega : 0 < 2) (by omega : 0 < 2),
        ← thm_ringPow_add_pos x (by omega : 0 < 4) (by omega : 0 < 3)]
    exact (hR x).symm
  intro y
  rw [hx_eq]
  exact thm_isCentral_mul (thm_isCentral_mul hx2 hx2) (hx3 x) y

/-- Every `n`-potent nonunital ring is commutative for `n ∈ {2, 3, 4, 5, 7}`. -/
theorem small_np_potent_ring_commutative :
    ∀ n : ℕ, n ∈ ([2, 3, 4, 5, 7] : List ℕ) →
      ∀ (R : Type u) [NonUnitalRing R], NPotent R n → IsCommutative R := by
  intro n hn R _ hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact two_potent_ring_commutative R hR
  · exact three_potent_ring_commutative R hR
  · exact four_potent_ring_commutative R hR
  · exact five_potent_ring_commutative R hR
  · exact seven_potent_ring_commutative R hR

private lemma thm_ringPow_mul_comm_of_comm {R : Type*} [NonUnitalRing R] {a b : R}
    (hab : a * b = b * a) :
    ∀ {m n : ℕ}, 0 < m → 0 < n → ringPow a m * ringPow b n = ringPow b n * ringPow a m := by
  have h1 : ∀ {m : ℕ}, 0 < m → ringPow a m * b = b * ringPow a m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => exact hab
        | succ j =>
            change (ringPow a (j + 1) * a) * b = b * (ringPow a (j + 1) * a)
            rw [mul_assoc, hab, ← mul_assoc, ih (by omega), mul_assoc]
  intro m n hm hn
  induction n with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => exact h1 hm
      | succ j =>
          change ringPow a m * (ringPow b (j + 1) * b) = (ringPow b (j + 1) * b) * ringPow a m
          rw [← mul_assoc, ih (by omega), mul_assoc, h1 hm, ← mul_assoc]

private lemma thm_ringPow_add_two_pow_of_char_two {R : Type*} [NonUnitalRing R]
    (hchar : ∀ z : R, z + z = 0) {a b : R} (hab : a * b = b * a) :
    ∀ k : ℕ, ringPow (a + b) (2 ^ k) = ringPow a (2 ^ k) + ringPow b (2 ^ k)
  | 0 => rfl
  | k + 1 => by
      have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
      rw [hpow, thm_ringPow_add_pos (a + b) hkpos hkpos,
          thm_ringPow_add_pos a hkpos hkpos, thm_ringPow_add_pos b hkpos hkpos,
          thm_ringPow_add_two_pow_of_char_two hchar hab k]
      have hcomm : ringPow a (2 ^ k) * ringPow b (2 ^ k) =
          ringPow b (2 ^ k) * ringPow a (2 ^ k) :=
        thm_ringPow_mul_comm_of_comm hab hkpos hkpos
      calc
        (ringPow a (2 ^ k) + ringPow b (2 ^ k)) * (ringPow a (2 ^ k) + ringPow b (2 ^ k))
            = ringPow a (2 ^ k) * ringPow a (2 ^ k) +
                (ringPow a (2 ^ k) * ringPow b (2 ^ k) +
                  ringPow b (2 ^ k) * ringPow a (2 ^ k)) +
                ringPow b (2 ^ k) * ringPow b (2 ^ k) := by
              simp only [add_mul, mul_add]; abel
        _ = ringPow a (2 ^ k) * ringPow a (2 ^ k) + 0 +
              ringPow b (2 ^ k) * ringPow b (2 ^ k) := by
              rw [hcomm, hchar]
        _ = ringPow a (2 ^ k) * ringPow a (2 ^ k) +
              ringPow b (2 ^ k) * ringPow b (2 ^ k) := by abel

private lemma thm_ringPow_two_pow_mul {R : Type*} [NonUnitalRing R] (x : R) :
    ∀ (k : ℕ), ringPow (ringPow x 2) (2 ^ k) = ringPow x (2 ^ (k + 1))
  | 0 => rfl
  | k + 1 => by
      have hkpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hk1pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      have h1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
      rw [h1, thm_ringPow_add_pos (ringPow x 2) hkpos hkpos,
          thm_ringPow_two_pow_mul x k,
          ← thm_ringPow_add_pos x hk1pos hk1pos, ← h2]

/-- The sum-of-two-powers theorem and its `(2^i + 2)`-potent corollary. -/
theorem sum_two_powers_potent_ring_commutative :
    ∀ j : ℕ, 1 ≤ j →
      (∀ (S : Type u) [NonUnitalRing S],
        NPotent S (2 ^ (j + 1)) → IsCommutative S) →
      (∀ i : ℕ, j < i →
        ∀ (R : Type u) [NonUnitalRing R],
          NPotent R (2 ^ i + 2 ^ j) → IsCommutative R) ∧
      (∀ i : ℕ, 1 < i →
        ∀ (R : Type u) [NonUnitalRing R],
          NPotent R (2 ^ i + 2) → IsCommutative R) := by
  intro j hj hcomm_j
  have hmain : ∀ (j' : ℕ), 1 ≤ j' →
      (∀ (S : Type u) [NonUnitalRing S], NPotent S (2 ^ (j' + 1)) → IsCommutative S) →
      ∀ i : ℕ, j' < i →
        ∀ (R : Type u) [NonUnitalRing R],
          NPotent R (2 ^ i + 2 ^ j') → IsCommutative R := by
    intro j' hj' hcj i hi R _ hR
    have hipos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hjpos : 0 < 2 ^ j' := Nat.two_pow_pos j'
    have heven : Even (2 ^ i + 2 ^ j') := by
      obtain ⟨ai, hai⟩ : ∃ a, 2 ^ i = 2 * a := by
        cases i with
        | zero => omega
        | succ i' => exact ⟨2 ^ i', by rw [Nat.pow_succ]; omega⟩
      obtain ⟨aj, haj⟩ : ∃ a, 2 ^ j' = 2 * a := by
        cases j' with
        | zero => omega
        | succ j0 => exact ⟨2 ^ j0, by rw [Nat.pow_succ]; omega⟩
      exact ⟨ai + aj, by omega⟩
    have hgt1 : 1 < 2 ^ i + 2 ^ j' := by
      have : 2 ≤ 2 ^ j' := by
        cases j' with
        | zero => omega
        | succ j0 =>
            have := Nat.two_pow_pos j0
            rw [Nat.pow_succ]; omega
      omega
    have hchar : ∀ z : R, z + z = 0 :=
      even_potent_additive_char_two R (2 ^ i + 2 ^ j') hgt1 heven hR
    apply hcj R
    intro x
    have ha : ringPow x 2 * x = x * ringPow x 2 := thm_ringPow_comm x 2 1 (by omega) (by omega)
    have hpow_i : ringPow (ringPow x 2 + x) (2 ^ i) =
        ringPow x (2 ^ (i + 1)) + ringPow x (2 ^ i) := by
      rw [thm_ringPow_add_two_pow_of_char_two hchar ha i, thm_ringPow_two_pow_mul x i]
    have hpow_j : ringPow (ringPow x 2 + x) (2 ^ j') =
        ringPow x (2 ^ (j' + 1)) + ringPow x (2 ^ j') := by
      rw [thm_ringPow_add_two_pow_of_char_two hchar ha j', thm_ringPow_two_pow_mul x j']
    have hexp : ringPow x 2 + x =
        ringPow x 2 + ringPow x (2 ^ j' + 1) + ringPow x (2 ^ i + 1) + x := by
      have h2ij : ringPow x (2 ^ (i + 1) + 2 ^ (j' + 1)) = ringPow x 2 := by
        have he : 2 ^ (i + 1) + 2 ^ (j' + 1) = (2 ^ i + 2 ^ j') + (2 ^ i + 2 ^ j') := by
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        rw [he, thm_ringPow_add_pos x (by omega) (by omega), hR x]
        rfl
      have hijj : ringPow x (2 ^ i + 2 ^ (j' + 1)) = ringPow x (2 ^ j' + 1) := by
        have he : 2 ^ i + 2 ^ (j' + 1) = (2 ^ i + 2 ^ j') + 2 ^ j' := by
          rw [Nat.pow_succ]; omega
        rw [he, thm_ringPow_add_pos x (by omega) hjpos, hR x]
        change ringPow x 1 * ringPow x (2 ^ j') = ringPow x (2 ^ j' + 1)
        rw [← thm_ringPow_add_pos x (by omega : 0 < 1) hjpos, Nat.add_comm]
      have hiij : ringPow x (2 ^ (i + 1) + 2 ^ j') = ringPow x (2 ^ i + 1) := by
        have he : 2 ^ (i + 1) + 2 ^ j' = (2 ^ i + 2 ^ j') + 2 ^ i := by
          rw [Nat.pow_succ]; omega
        rw [he, thm_ringPow_add_pos x (by omega) hipos, hR x]
        change ringPow x 1 * ringPow x (2 ^ i) = ringPow x (2 ^ i + 1)
        rw [← thm_ringPow_add_pos x (by omega : 0 < 1) hipos, Nat.add_comm]
      calc
        ringPow x 2 + x = ringPow (ringPow x 2 + x) (2 ^ i + 2 ^ j') := (hR _).symm
        _ = ringPow (ringPow x 2 + x) (2 ^ i) * ringPow (ringPow x 2 + x) (2 ^ j') :=
            thm_ringPow_add_pos _ hipos hjpos
        _ = (ringPow x (2 ^ (i + 1)) + ringPow x (2 ^ i)) *
              (ringPow x (2 ^ (j' + 1)) + ringPow x (2 ^ j')) := by rw [hpow_i, hpow_j]
        _ = ringPow x (2 ^ (i + 1)) * ringPow x (2 ^ (j' + 1)) +
              ringPow x (2 ^ i) * ringPow x (2 ^ (j' + 1)) +
              ringPow x (2 ^ (i + 1)) * ringPow x (2 ^ j') +
              ringPow x (2 ^ i) * ringPow x (2 ^ j') := by
            simp only [add_mul, mul_add]; abel
        _ = ringPow x (2 ^ (i + 1) + 2 ^ (j' + 1)) +
              ringPow x (2 ^ i + 2 ^ (j' + 1)) +
              ringPow x (2 ^ (i + 1) + 2 ^ j') +
              ringPow x (2 ^ i + 2 ^ j') := by
            rw [← thm_ringPow_add_pos x (Nat.two_pow_pos _) (Nat.two_pow_pos _),
                ← thm_ringPow_add_pos x hipos (Nat.two_pow_pos _),
                ← thm_ringPow_add_pos x (Nat.two_pow_pos _) hjpos,
                ← thm_ringPow_add_pos x hipos hjpos]
        _ = ringPow x 2 + ringPow x (2 ^ j' + 1) + ringPow x (2 ^ i + 1) + x := by
            rw [h2ij, hijj, hiij, hR x]
    have hsum0 : ringPow x (2 ^ j' + 1) + ringPow x (2 ^ i + 1) = 0 := by
      have hsub := sub_eq_zero.mpr hexp.symm
      calc
        ringPow x (2 ^ j' + 1) + ringPow x (2 ^ i + 1)
            = (ringPow x 2 + ringPow x (2 ^ j' + 1) + ringPow x (2 ^ i + 1) + x) -
                (ringPow x 2 + x) := by abel
        _ = 0 := hsub
    have heq_pow : ringPow x (2 ^ i + 1) = ringPow x (2 ^ j' + 1) := by
      have := hchar (ringPow x (2 ^ j' + 1))
      exact add_left_cancel (hsum0.trans this.symm)
    have hj_sub_pos : 0 < 2 ^ j' - 1 := by
      cases j' with
      | zero => omega
      | succ j0 =>
          have := Nat.two_pow_pos j0
          rw [Nat.pow_succ]; omega
    have hfinal : ringPow x (2 ^ (j' + 1)) = x := by
      have he1 : 2 ^ i + 2 ^ j' = (2 ^ i + 1) + (2 ^ j' - 1) := by omega
      have he2 : 2 ^ (j' + 1) = (2 ^ j' + 1) + (2 ^ j' - 1) := by
        rw [Nat.pow_succ]; omega
      calc
        ringPow x (2 ^ (j' + 1))
            = ringPow x (2 ^ j' + 1) * ringPow x (2 ^ j' - 1) := by
              rw [he2, thm_ringPow_add_pos x (by omega) hj_sub_pos]
        _ = ringPow x (2 ^ i + 1) * ringPow x (2 ^ j' - 1) := by rw [heq_pow]
        _ = ringPow x (2 ^ i + 2 ^ j') := by
              rw [he1, thm_ringPow_add_pos x (by omega) hj_sub_pos]
        _ = x := hR x
    exact hfinal
  refine ⟨hmain j hj hcomm_j, ?_⟩
  intro i hi R _ hR
  exact hmain 1 (by omega) four_potent_ring_commutative i hi R hR

/-- Partial sum `x + x² + x⁴ + ⋯ + x^(2^(n-1))` used in Lemma `Lem:equiv`. -/
def twoPowSum {R : Type*} [NonUnitalRing R] (x : R) : ℕ → R
  | 0 => 0
  | 1 => x
  | n + 2 => twoPowSum x (n + 1) + ringPow x (2 ^ (n + 1))

private lemma thm_ad_add {R : Type*} [NonUnitalRing R] (a b : R) :
    ad (a + b) = ad a + ad b := by
  ext y
  change commutator (a + b) y = commutator a y + commutator b y
  simp only [commutator, add_mul, mul_add]
  abel

private lemma thm_ad_add_self_eq_zero {R : Type*} [NonUnitalRing R]
    (h2 : ∀ x : R, (2 : ℤ) • ad x = 0) (x : R) :
    ad x + ad x = 0 := by
  rw [← two_zsmul]
  exact h2 x

private lemma thm_end_sq_add_of_two_mul_zero {R : Type*} [NonUnitalRing R]
    {f g : R →ₗ[ℤ] R} (hfg : f * g = g * f) (h2 : f * g + f * g = 0) :
    (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  rw [pow_two, pow_two, pow_two, add_mul, mul_add, mul_add, ← hfg]
  calc
    f * f + f * g + (f * g + g * g) = f * f + (f * g + f * g) + g * g := by abel
    _ = f * f + 0 + g * g := by rw [h2]
    _ = f * f + g * g := by abel

private lemma thm_ad_twoPowSum_sq {R : Type*} [NonUnitalRing R]
    (h2 : ∀ x : R, (2 : ℤ) • ad x = 0) (x : R) :
    ∀ n : ℕ, 1 ≤ n →
      ad (twoPowSum x n) ^ 2 + ad x = ad (twoPowSum x n) + (ad x) ^ (2 ^ n) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          change ad x ^ 2 + ad x = ad x + ad x ^ 2
          abel
      | succ m =>
          have hm : 1 ≤ m + 1 := by omega
          have hih := ih hm
          change ad (twoPowSum x (m + 1) + ringPow x (2 ^ (m + 1))) ^ 2 + ad x =
              ad (twoPowSum x (m + 1) + ringPow x (2 ^ (m + 1))) + (ad x) ^ (2 ^ (m + 2))
          rw [thm_ad_add]
          have hpow : ad (ringPow x (2 ^ (m + 1))) = (ad x) ^ (2 ^ (m + 1)) :=
            (ad_power_two_pow.2 R h2 x (m + 1)).symm
          have hcomm_sum : ∀ j : ℕ, 1 ≤ j →
              ad (twoPowSum x j) * (ad x) = (ad x) * ad (twoPowSum x j) := by
            intro j hj
            induction j with
            | zero => omega
            | succ r ihr =>
                cases r with
                | zero => rfl
                | succ s =>
                    change ad (twoPowSum x (s + 1) + ringPow x (2 ^ (s + 1))) * ad x =
                        ad x * ad (twoPowSum x (s + 1) + ringPow x (2 ^ (s + 1)))
                    rw [thm_ad_add, add_mul, mul_add, ihr (by omega),
                        (ad_power_two_pow.2 R h2 x (s + 1)).symm, ← pow_succ, ← pow_succ']
          have hcomm_pow : ∀ r : ℕ,
              ad (twoPowSum x (m + 1)) * (ad x) ^ r = (ad x) ^ r * ad (twoPowSum x (m + 1)) := by
            intro r
            induction r with
            | zero => simp
            | succ r ihr =>
                rw [pow_succ, ← mul_assoc, ihr, mul_assoc, hcomm_sum (m + 1) hm, ← mul_assoc]
          have h2cross :
              ad (twoPowSum x (m + 1)) * ad (ringPow x (2 ^ (m + 1))) +
                ad (twoPowSum x (m + 1)) * ad (ringPow x (2 ^ (m + 1))) = 0 := by
            rw [← mul_add, thm_ad_add_self_eq_zero h2, mul_zero]
          have hsq :
              (ad (twoPowSum x (m + 1)) + ad (ringPow x (2 ^ (m + 1)))) ^ 2 =
                ad (twoPowSum x (m + 1)) ^ 2 + ad (ringPow x (2 ^ (m + 1))) ^ 2 := by
            apply thm_end_sq_add_of_two_mul_zero
            · rw [hpow]; exact hcomm_pow (2 ^ (m + 1))
            · exact h2cross
          rw [hsq, hpow]
          have h2pow : ((ad x) ^ (2 ^ (m + 1))) ^ 2 = (ad x) ^ (2 ^ (m + 2)) := by
            rw [← pow_mul, ← Nat.pow_succ]
          rw [h2pow]
          calc
            ad (twoPowSum x (m + 1)) ^ 2 + (ad x) ^ (2 ^ (m + 2)) + ad x
                = (ad (twoPowSum x (m + 1)) ^ 2 + ad x) + (ad x) ^ (2 ^ (m + 2)) := by abel
            _ = (ad (twoPowSum x (m + 1)) + (ad x) ^ (2 ^ (m + 1))) + (ad x) ^ (2 ^ (m + 2)) := by
                rw [hih]
            _ = ad (twoPowSum x (m + 1)) + (ad x) ^ (2 ^ (m + 1)) + (ad x) ^ (2 ^ (m + 2)) := by
                abel

/-- Lemma `Lem:equiv`: for `n ≥ 1`, if `[x^(2^n) - x, y] = 0` for all `x, y`,
then `[x + x² + ⋯ + x^(2^(n-1)), y] = 0` for all `x, y`. -/
theorem herstein_two_pow_sum_central :
    ∀ (R : Type u) [NonUnitalRing R] (n : ℕ), 1 ≤ n →
      Herstein R (2 ^ n) →
        ∀ x y : R, commutator (twoPowSum x n) y = 0 := by
  intro R _ n hn hR x y
  have hgt1 : 1 < 2 ^ n := by
    cases n with
    | zero => omega
    | succ k =>
        have := Nat.two_pow_pos k
        rw [Nat.pow_succ]; omega
  have heven : Even (2 ^ n) := by
    cases n with
    | zero => omega
    | succ k =>
        exact ⟨2 ^ k, by rw [Nat.pow_succ]; omega⟩
  have h2ad : ∀ z : R, (2 : ℤ) • ad z = 0 :=
    (ad_power_two_pow.1 R (2 ^ n) hgt1 heven hR).2
  have had_pow : (ad x) ^ (2 ^ n) = ad x := by
    rw [ad_power_two_pow.2 R h2ad x n]
    ext z
    change commutator (ringPow x (2 ^ n)) z = commutator x z
    have h0 : commutator (ringPow x (2 ^ n) - x) z = 0 := hR x z
    have hsplit : commutator (ringPow x (2 ^ n) - x) z =
        commutator (ringPow x (2 ^ n)) z - commutator x z := by
      simp only [commutator, sub_mul, mul_sub]; abel
    rw [hsplit] at h0
    exact sub_eq_zero.mp h0
  have hsq_eq : ad (twoPowSum x n) ^ 2 = ad (twoPowSum x n) := by
    have h := thm_ad_twoPowSum_sq h2ad x n hn
    rw [had_pow] at h
    exact add_right_cancel h
  have hfixed : commutator (twoPowSum x n) (commutator (twoPowSum x n) y) =
      commutator (twoPowSum x n) y := by
    have h := LinearMap.congr_fun hsq_eq y
    rw [pow_two, mul_apply_eq_comp] at h
    exact h
  exact (ad_square_eq_zero_or_self R (2 ^ n) hgt1 heven hR).2 (twoPowSum x n) y hfixed

/-- Theorem `Thm:sq`: every ring satisfying `[x² - x, y] = 0` is commutative. -/
theorem herstein_two_commutative :
    ∀ (R : Type u) [NonUnitalRing R], Herstein R 2 → IsCommutative R := by
  intro R _ hR x y
  have h := herstein_two_pow_sum_central R 1 (by omega) hR x y
  exact sub_eq_zero.mp h

/-- Theorem `Thm:fourth`: every ring satisfying `[x⁴ - x, y] = 0` is commutative. -/
theorem herstein_four_commutative :
    ∀ (R : Type u) [NonUnitalRing R], Herstein R 4 → IsCommutative R := by
  intro R _ hR
  apply centrality_and_binomial_helpers.2.1 R
  intro x y
  have h := herstein_two_pow_sum_central R 2 (by omega) hR x y
  have heq : twoPowSum x 2 = x + ringPow x 2 := rfl
  rw [heq, add_comm] at h
  exact sub_eq_zero.mp h

private lemma thm_ad_commutator {R : Type*} [NonUnitalRing R] (x y : R) :
    ad (commutator x y) = ad x * ad y - ad y * ad x := by
  ext z
  change commutator (x * y - y * x) z =
      commutator x (commutator y z) - commutator y (commutator x z)
  simp only [commutator, sub_mul, mul_sub, mul_assoc]
  abel

private lemma thm_ad_neg_eq_self {R : Type*} [NonUnitalRing R]
    (h2 : ∀ x : R, (2 : ℤ) • ad x = 0) (x : R) :
    -ad x = ad x := by
  have h := thm_ad_add_self_eq_zero h2 x
  exact (eq_neg_of_add_eq_zero_left h).symm

private lemma thm_comm_symm_of_two_ad_zero {R : Type*} [NonUnitalRing R]
    (h2 : ∀ x : R, (2 : ℤ) • ad x = 0) (x y : R) :
    commutator y x = commutator x y := by
  have h0 : commutator x y + commutator x y = 0 :=
    LinearMap.congr_fun (thm_ad_add_self_eq_zero h2 x) y
  have hneg : commutator y x = -commutator x y := by
    simp only [commutator]; abel
  rw [hneg]
  exact (eq_neg_of_add_eq_zero_left h0).symm

private lemma thm_ad_comm_self_zero {R : Type*} [NonUnitalRing R] (x : R) :
    commutator x x = 0 := sub_self (x * x)

/-- Theorem `Thm:exp8`: every ring satisfying `[x⁸ - x, y] = 0` is commutative. -/
theorem herstein_eight_commutative :
    ∀ (R : Type u) [NonUnitalRing R], Herstein R 8 → IsCommutative R := by
  intro R _ hR
  have h2ad : ∀ z : R, (2 : ℤ) • ad z = 0 :=
    (ad_power_two_pow.1 R 8 (by omega) ⟨4, rfl⟩ hR).2
  have hNL : ∀ x y : R, commutator x (commutator x y) = 0 → commutator x y = 0 :=
    (ad_square_eq_zero_or_self R 8 (by omega) ⟨4, rfl⟩ hR).1
  have hcsym : ∀ a b : R, commutator b a = commutator a b :=
    thm_comm_symm_of_two_ad_zero h2ad
  have hadd0 : ∀ a : R, ad a + ad a = 0 := thm_ad_add_self_eq_zero h2ad
  have hsub_mul_eq_add : ∀ (a : R) (f g : R →ₗ[ℤ] R), f - ad a * g = f + ad a * g := by
    intro a f g
    rw [sub_eq_add_neg, ← neg_mul, thm_ad_neg_eq_self h2ad a]
  have hpoly : ∀ x : R, (ad x) ^ 4 + (ad x) ^ 2 + ad x = 0 := by
    intro x
    have h := herstein_two_pow_sum_central R 3 (by omega) hR x
    have h0 : ad (twoPowSum x 3) = 0 := by
      ext y; exact h y
    have hsum : twoPowSum x 3 = (x + ringPow x 2) + ringPow x 4 := rfl
    have hp2 : ad (ringPow x 2) = (ad x) ^ 2 := (ad_power_two_pow.2 R h2ad x 1).symm
    have hp4 : ad (ringPow x 4) = (ad x) ^ 4 := (ad_power_two_pow.2 R h2ad x 2).symm
    rw [hsum, thm_ad_add, thm_ad_add, hp2, hp4] at h0
    calc
      (ad x) ^ 4 + (ad x) ^ 2 + ad x = ad x + (ad x) ^ 2 + (ad x) ^ 4 := by abel
      _ = 0 := h0
  have hpow4 : ∀ x : R, (ad x) ^ 4 = (ad x) ^ 2 + ad x := by
    intro x
    have h := hpoly x
    have h2f : (ad x) ^ 4 + (ad x) ^ 4 = 0 := by
      have : (ad x) ^ 4 = ad x * (ad x) ^ 3 := by rw [pow_succ']
      rw [this, ← add_mul, hadd0 x, zero_mul]
    have hneg : (ad x) ^ 4 = -((ad x) ^ 2 + ad x) := by
      have : (ad x) ^ 4 + ((ad x) ^ 2 + ad x) = 0 := by
        calc
          (ad x) ^ 4 + ((ad x) ^ 2 + ad x) = (ad x) ^ 4 + (ad x) ^ 2 + ad x := by abel
          _ = 0 := h
      exact eq_neg_of_add_eq_zero_left this
    have hneg4 : -((ad x) ^ 4) = (ad x) ^ 4 :=
      (eq_neg_of_add_eq_zero_left h2f).symm
    calc
      (ad x) ^ 4 = -((ad x) ^ 4) := hneg4.symm
      _ = -(-((ad x) ^ 2 + ad x)) := by rw [hneg]
      _ = (ad x) ^ 2 + ad x := neg_neg _
  have hexp8_1 : ∀ u v : R,
      commutator (u + commutator u v) (((ad (commutator u v)) ^ 3) u) = 0 := by
    have hstep : ∀ u v : R,
        ad (u + v) (((ad v) ^ 3) u) =
          ad (u + v) (v + ad u v + ((ad u) ^ 3) v) := by
      intro u v
      have hsq_uv : (ad (u + v)) ^ 2 = (ad u) ^ 2 + ad (commutator u v) + (ad v) ^ 2 := by
        rw [thm_ad_add, pow_two, add_mul, mul_add, mul_add,
            thm_ad_commutator u v, hsub_mul_eq_add v (ad u * ad v) (ad u)]
        simp only [pow_two]
        abel
      have h1 : ((ad u) ^ 2 + (ad v) ^ 2) (commutator u v) = ((ad (u + v)) ^ 3) v := by
        have hself : ad (commutator u v) (commutator u v) = 0 := thm_ad_comm_self_zero _
        have hcu : commutator (u + v) v = commutator u v := by
          simp only [commutator, add_mul, mul_add]; abel
        calc
          ((ad u) ^ 2 + (ad v) ^ 2) (commutator u v)
              = ((ad u) ^ 2 + (ad v) ^ 2) (commutator u v) +
                  ad (commutator u v) (commutator u v) := by rw [hself, add_zero]
          _ = ((ad u) ^ 2 + ad (commutator u v) + (ad v) ^ 2) (commutator u v) := by
                simp only [LinearMap.add_apply]; abel
          _ = ((ad (u + v)) ^ 2) (commutator u v) := by rw [← hsq_uv]
          _ = ((ad (u + v)) ^ 2) (commutator (u + v) v) := by rw [hcu]
          _ = ((ad (u + v)) ^ 3) v := by
                change ((ad (u + v)) ^ 2) (ad (u + v) v) = ((ad (u + v)) ^ 3) v
                rw [pow_succ]
                rfl
      have h2 : ad (u + v) (((ad u) ^ 2 + (ad v) ^ 2) (commutator u v)) =
          ad (u + v) (v + commutator u v) := by
        have hcu : commutator (u + v) v = commutator u v := by
          simp only [commutator, add_mul, mul_add]; abel
        calc
          ad (u + v) (((ad u) ^ 2 + (ad v) ^ 2) (commutator u v))
              = ad (u + v) (((ad (u + v)) ^ 3) v) := by rw [h1]
          _ = ((ad (u + v)) ^ 4) v := by rw [pow_succ']; rfl
          _ = ((ad (u + v)) ^ 2 + ad (u + v)) v := by rw [hpow4]
          _ = ad (u + v) (ad (u + v) v) + ad (u + v) v := by
                simp only [LinearMap.add_apply, pow_two, mul_apply_eq_comp]
          _ = ad (u + v) (ad (u + v) v + v) := (map_add _ _ _).symm
          _ = ad (u + v) (v + commutator u v) := by
                change ad (u + v) (commutator (u + v) v + v) = _
                rw [hcu]
                congr 1
                exact add_comm (commutator u v) v
      have hv3 : ((ad v) ^ 2) (commutator u v) = ((ad v) ^ 3) u := by
        rw [← hcsym u v, pow_succ]
        rfl
      have hu3 : ((ad u) ^ 2) (commutator u v) = ((ad u) ^ 3) v := by
        rw [pow_succ]
        rfl
      have hlin : ad (u + v) (((ad u) ^ 3) v) + ad (u + v) (((ad v) ^ 3) u) =
          ad (u + v) (v + ad u v) := by
        rw [← map_add, ← hu3, ← hv3]
        change ad (u + v) (((ad u) ^ 2 + (ad v) ^ 2) (commutator u v)) =
          ad (u + v) (v + commutator u v)
        exact h2
      have h2term : ad (u + v) (((ad u) ^ 3) v) + ad (u + v) (((ad u) ^ 3) v) = 0 :=
        LinearMap.congr_fun (hadd0 (u + v)) (((ad u) ^ 3) v)
      rw [map_add]
      calc
        ad (u + v) (((ad v) ^ 3) u)
            = 0 + ad (u + v) (((ad v) ^ 3) u) := (zero_add _).symm
        _ = (ad (u + v) (((ad u) ^ 3) v) + ad (u + v) (((ad u) ^ 3) v)) +
              ad (u + v) (((ad v) ^ 3) u) := by rw [h2term]
        _ = (ad (u + v) (((ad u) ^ 3) v) + ad (u + v) (((ad v) ^ 3) u)) +
              ad (u + v) (((ad u) ^ 3) v) := by abel
        _ = ad (u + v) (v + ad u v) + ad (u + v) (((ad u) ^ 3) v) := by rw [hlin]
    intro u v
    have h := hstep u (commutator u v)
    have hrhs : commutator u v + ad u (commutator u v) + ((ad u) ^ 3) (commutator u v) = 0 := by
      have ha1 : ad u v = commutator u v := rfl
      have ha2 : ad u (commutator u v) = ((ad u) ^ 2) v := by
        rw [pow_two]; rfl
      have ha4 : ((ad u) ^ 3) (commutator u v) = ((ad u) ^ 4) v := by
        rw [pow_succ]; rfl
      rw [ha2, ha4, ← ha1]
      have hp := LinearMap.congr_fun (hpoly u) v
      simp only [LinearMap.add_apply, LinearMap.zero_apply] at hp
      calc
        ad u v + ((ad u) ^ 2) v + ((ad u) ^ 4) v = ((ad u) ^ 4) v + ((ad u) ^ 2) v + ad u v := by
          abel
        _ = 0 := hp
    rw [hrhs, map_zero] at h
    exact h
  intro x y
  set u := commutator (ringPow x 2) (ringPow y 2 + y)
  set v := ringPow y 2 + y
  have huv : commutator u v = commutator (ringPow x 2) y := by
    have h1 : commutator u v = ((ad v) ^ 2) (ringPow x 2) := by
      change commutator (commutator (ringPow x 2) v) v = _
      rw [hcsym v (commutator (ringPow x 2) v), hcsym v (ringPow x 2), pow_two]
      rfl
    have hadv : ad v = (ad y) ^ 2 + ad y := by
      change ad (ringPow y 2 + y) = _
      have hy2 : ad (ringPow y 2) = (ad y) ^ 2 := (ad_power_two_pow.2 R h2ad y 1).symm
      rw [thm_ad_add, hy2]
    have hadv2 : (ad v) ^ 2 = ad y := by
      rw [hadv]
      have hcomm : (ad y) ^ 2 * ad y = ad y * (ad y) ^ 2 := by
        rw [← pow_succ, ← pow_succ']
      have h2cross : (ad y) ^ 2 * ad y + (ad y) ^ 2 * ad y = 0 := by
        rw [pow_two, mul_assoc, ← add_mul, hadd0 y, zero_mul]
      rw [thm_end_sq_add_of_two_mul_zero hcomm h2cross]
      have h22 : ((ad y) ^ 2) ^ 2 = (ad y) ^ 4 := by rw [← pow_mul]
      rw [h22, hpow4 y]
      have hsq0 : (ad y) ^ 2 + (ad y) ^ 2 = 0 := by
        rw [pow_two, ← add_mul, hadd0 y, zero_mul]
      calc
        (ad y) ^ 2 + ad y + (ad y) ^ 2 = ((ad y) ^ 2 + (ad y) ^ 2) + ad y := by abel
        _ = 0 + ad y := by rw [hsq0]
        _ = ad y := zero_add _
    rw [h1, hadv2]
    change commutator y (ringPow x 2) = commutator (ringPow x 2) y
    exact hcsym (ringPow x 2) y
  have hu_add : u + commutator u v = commutator (ringPow x 2) (ringPow y 2) := by
    rw [huv]
    have hsplit : u = commutator (ringPow x 2) (ringPow y 2) + commutator (ringPow x 2) y := by
      change ad (ringPow x 2) (ringPow y 2 + y) = _
      exact map_add (ad (ringPow x 2)) (ringPow y 2) y
    have h2c : commutator (ringPow x 2) y + commutator (ringPow x 2) y = 0 :=
      LinearMap.congr_fun (hadd0 (ringPow x 2)) y
    rw [hsplit, add_assoc, h2c, add_zero]
  have h8_2 : commutator (commutator (ringPow x 2) (ringPow y 2))
      (((ad (commutator (ringPow x 2) y)) ^ 3) u) = 0 := by
    have h := hexp8_1 u v
    rw [hu_add, huv] at h
    exact h
  set c := commutator (ringPow x 2) y
  set d := commutator (ringPow x 2) (ringPow y 2)
  have hd_eq : d = ((ad y) ^ 2) (ringPow x 2) := by
    have h1 : d = commutator (ringPow y 2) (ringPow x 2) := hcsym _ _
    rw [h1]
    have h2 := LinearMap.congr_fun (ad_power_two_pow.2 R h2ad y 1) (ringPow x 2)
    exact h2.symm
  have hd_eq_cy : d = commutator c y := by
    rw [hd_eq, pow_two, mul_apply_eq_comp]
    change commutator y (commutator y (ringPow x 2)) = commutator (commutator (ringPow x 2) y) y
    rw [hcsym (ringPow x 2) y, hcsym c y]
  have hu_split : u = d + c := by
    change ad (ringPow x 2) (ringPow y 2 + y) = _
    exact map_add (ad (ringPow x 2)) (ringPow y 2) y
  have hadc3u : ((ad c) ^ 3) u = commutator c d + d := by
    have hcu : ad c u = ad c d := by
      rw [hu_split, map_add]
      have : ad c c = 0 := thm_ad_comm_self_zero c
      rw [this, add_zero]
    have hstep1 : ((ad c) ^ 3) u = ((ad c) ^ 4) y := by
      calc
        ((ad c) ^ 3) u = ((ad c) ^ 2) (ad c u) := by rw [pow_succ]; rfl
        _ = ((ad c) ^ 2) (ad c d) := by rw [hcu]
        _ = ((ad c) ^ 3) d := by rw [pow_succ]; rfl
        _ = ((ad c) ^ 3) (ad c y) := by rw [hd_eq_cy]; rfl
        _ = ((ad c) ^ 4) y := by rw [pow_succ]; rfl
    rw [hstep1, hpow4 c, LinearMap.add_apply]
    have h1 : ((ad c) ^ 2) y = commutator c d := by
      rw [pow_two, mul_apply_eq_comp]
      change commutator c (commutator c y) = commutator c d
      rw [← hd_eq_cy]
    have h2 : ad c y = d := hd_eq_cy.symm
    rw [h1, h2]
  have hdd_c : commutator d (commutator d c) = 0 := by
    rw [hadc3u] at h8_2
    have hsplit : commutator d (commutator c d + d) =
        commutator d (commutator c d) + commutator d d :=
      map_add (ad d) (commutator c d) d
    rw [hsplit, thm_ad_comm_self_zero d, add_zero, hcsym d c] at h8_2
    exact h8_2
  have hdc : commutator d c = 0 := hNL d c hdd_c
  have hccy : commutator c (commutator c y) = 0 := by
    rw [← hd_eq_cy, hcsym d c]
    exact hdc
  have hcy : commutator c y = 0 := hNL c y hccy
  have hyyx2 : commutator y (commutator y (ringPow x 2)) = 0 := by
    have hd0 : d = 0 := hd_eq_cy.trans hcy
    rw [hd_eq, pow_two, mul_apply_eq_comp] at hd0
    exact hd0
  have hyx2 : commutator y (ringPow x 2) = 0 := hNL y (ringPow x 2) hyyx2
  have hxx_y : commutator x (commutator x y) = 0 := by
    have h1 : commutator (ringPow x 2) y = ((ad x) ^ 2) y :=
      (LinearMap.congr_fun (ad_power_two_pow.2 R h2ad x 1) y).symm
    have h2 : commutator (ringPow x 2) y = 0 := by
      rw [hcsym y (ringPow x 2)]; exact hyx2
    rw [h1] at h2
    exact h2
  have hxy : commutator x y = 0 := hNL x y hxx_y
  exact sub_eq_zero.mp hxy

/-- Every ring satisfying the fixed-exponent Herstein condition is commutative for exponents
`2`, `4`, and `8`. -/
theorem herstein_small_exponents_commutative :
    ∀ n : ℕ, n ∈ ([2, 4, 8] : List ℕ) →
      ∀ (R : Type u) [NonUnitalRing R], Herstein R n → IsCommutative R := by
  intro n hn R _ hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl
  · exact herstein_two_commutative R hR
  · exact herstein_four_commutative R hR
  · exact herstein_eight_commutative R hR

end RingCommutativity
end Paper
