module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Template

/-- Sanity check: algebraic identity verified without sorry or custom axioms. -/
theorem sum_squares_nonneg (x y : ℝ) : 0 ≤ x ^ 2 + y ^ 2 := by
  positivity

/-- Sanity check: concrete counterexample style disproof (TLMC pattern). -/
theorem exists_counterexample_div_bound :
    ∃ n : ℕ, n ≥ 2 ∧ ¬ (n ^ 2 < 2 * n) := by
  exact ⟨2, by omega, by omega⟩

end Template
