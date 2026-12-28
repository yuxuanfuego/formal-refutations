"""Dynamic local Mathlib v4.36.0 declaration & type-signature index, fuzzy symbol search,
and safe private auto-import inference for Stage A/B/C grounding and repair (v0.5)."""

from __future__ import annotations

import dataclasses
import difflib
import json
import re
from collections import Counter
from functools import lru_cache
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_MATHLIB_DIR = (
    REPO_ROOT
    / "templates"
    / "lean4-mathlib"
    / ".lake"
    / "packages"
    / "mathlib"
    / "Mathlib"
)
INDEX_CACHE_PATH = REPO_ROOT / ".cache" / "mathlib_v436_index.json"
INDEX_SCHEMA_VERSION = 2

# Curated lightweight, private Mathlib v4.36.0 tactic imports (every module verified locally).
# Never map to umbrella `Mathlib` or `Mathlib.Tactic`.
SAFE_TACTIC_IMPORTS: dict[str, str] = {
    "ring": "Mathlib.Tactic.Ring",
    "ring_nf": "Mathlib.Tactic.Ring",
    "ring1": "Mathlib.Tactic.Ring",
    "linarith": "Mathlib.Tactic.Linarith",
    "nlinarith": "Mathlib.Tactic.Linarith",
    "positivity": "Mathlib.Tactic.Positivity",
    "norm_num": "Mathlib.Tactic.NormNum",
    "field_simp": "Mathlib.Tactic.FieldSimp",
    "fin_cases": "Mathlib.Tactic.FinCases",
    "abel": "Mathlib.Tactic.Abel",
    "abel_nf": "Mathlib.Tactic.Abel",
    "group": "Mathlib.Tactic.Group",
    "gcongr": "Mathlib.Tactic.GCongr",
    "tauto": "Mathlib.Tactic.Tauto",
    "push": "Mathlib.Tactic.Push",
    "push_neg": "Mathlib.Tactic.Push",
    "peel": "Mathlib.Tactic.Peel",
    "fun_prop": "Mathlib.Tactic.FunProp",
    "continuity": "Mathlib.Tactic.FunProp",
    "measurability": "Mathlib.Tactic.FunProp",
    "polyrith": "Mathlib.Tactic.Polyrith",
}

# Curated high-confidence symbol -> lightweight private Mathlib v4.36.0 module map
# (covers `@[to_additive]` lemmas not spelled verbatim in source and high-frequency BigOperators/casts).
SAFE_SYMBOL_IMPORTS: dict[str, str] = {
    "continuous_finsetSum": "Mathlib.Topology.Algebra.Monoid",
    "continuousOn_finsetSum": "Mathlib.Topology.Algebra.Monoid",
    "Nat.cast_sum": "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Int.cast_sum": "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Finset.mul_sum": "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Finset.sum_mul": "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Finset.sum_mul_sum": "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Finset.sum_mul_boole": "Mathlib.Algebra.BigOperators.Ring.Finset",
    "Finset.sum_sub_distrib": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Finset.sum_add_distrib": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Finset.sum_neg_distrib": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Finset.sum_bij": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Finset.sum_subset": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Finset.sum_eq_single": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Finset.sum_congr": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Finset.sum_const": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Finset.sum_le_sum": "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Finset.sum_nonneg": "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Finset.sum_pos": "Mathlib.Algebra.Order.BigOperators.Group.Finset",
    "Fintype.sum_eq_single": "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    "Real.sqrt": "Mathlib.Data.Real.Sqrt",
    "Real.sq_sqrt": "Mathlib.Data.Real.Sqrt",
    "Real.sqrt_sq": "Mathlib.Data.Real.Sqrt",
    "ContinuousLinearMap.isOpenMap": "Mathlib.Analysis.Normed.Operator.Banach",
    "isSeqClosed_iff_isClosed": "Mathlib.Topology.Sequences",
    "sub_starProjection_mem_orthogonal": "Mathlib.Analysis.InnerProductSpace.Projection.Basic",
    "starProjection_add_starProjection_orthogonal": "Mathlib.Analysis.InnerProductSpace.Projection.Basic",
    "starProjection_orthogonal": "Mathlib.Analysis.InnerProductSpace.Projection.Basic",
    "starProjection_orthogonal_val": "Mathlib.Analysis.InnerProductSpace.Projection.Basic",
    "starProjection_eq_self_iff": "Mathlib.Analysis.InnerProductSpace.Projection.Basic",
    "starProjection_norm_le": "Mathlib.Analysis.InnerProductSpace.Projection.Basic",
    "orthogonalProjectionOnto": "Mathlib.Analysis.InnerProductSpace.Projection.Basic",
    "Finset.card_filter": "Mathlib.Algebra.BigOperators.Group.Finset.Piecewise",
    "exists_eq_forall_mem_Icc_hasDerivWithinAt": "Mathlib.Analysis.ODE.ExistUnique",
    "exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt": "Mathlib.Analysis.ODE.ExistUnique",
    "ODE_solution_unique_univ": "Mathlib.Analysis.ODE.ExistUnique",
    "ODE_solution_unique_of_mem_Icc": "Mathlib.Analysis.ODE.ExistUnique",
    "IsPicardLindelof": "Mathlib.Analysis.ODE.PicardLindelof",
    "exists_eq_forall_mem_Icc_hasDerivWithinAt₀": "Mathlib.Analysis.ODE.ExistUnique",
    "contDiff_one_iff_deriv": "Mathlib.Analysis.Calculus.ContDiff.Deriv",
}

# Forbidden umbrella or compiler-internal imports that auto-import must NEVER touch.
_FORBIDDEN_AUTO_IMPORTS: set[str] = {
    "Mathlib",
    "Mathlib.Tactic",
    "Mathlib.All",
}

# Minimal complementary hints (dynamic local Mathlib v4.36 index handles general symbol/type search!).
MATHLIB_V436_MIGRATION_RULES: list[tuple[str, str]] = [
    (
        r"orthogonalProjection",
        "`Submodule.orthogonalProjection` was deprecated in Mathlib v4.36.0 (`Mathlib.Analysis.InnerProductSpace.Projection.Basic`): "
        "use `K.orthogonalProjectionOnto : E →L[𝕜] K` and ambient `K.starProjection : E →L[𝕜] E`.",
    ),
    (
        r"mem_neighborFinset",
        "`SimpleGraph.mem_neighborFinset` in Mathlib v4.36.0 takes BOTH vertices: "
        "`(G.mem_neighborFinset u v) : v ∈ G.neighborFinset u ↔ G.Adj u v`.",
    ),
    (
        r"\b(?:Tendsto|atTop|𝓝)\b",
        "Inside per-item snippets without `open Filter Topology`, qualify `Filter.Tendsto`, `Filter.atTop`, and `nhds` explicitly.",
    ),
    (
        r"\bpush_neg\b",
        "In Lean 4.36 / Mathlib v4.36.0, use `push Not` (`import Mathlib.Tactic.Push`) instead of deprecated `push_neg`.",
    ),
    (
        r"\b(?:if_pos|if_neg|dif_pos|dif_neg)\b",
        "In Lean 4.36, prefer `split_ifs`, `simp only [h, ↓reduceIte]`, or `ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right`.",
    ),
    (
        r"\b(?:haveI|letI)\b",
        "In Lean 4.36, use `have` / `let` instead of deprecated `haveI` / `letI`.",
    ),
    (
        r"StarOrderedRing|PosSemidef",
        "For `Matrix.PosSemidef` over `ℝ` in Mathlib v4.36.0, prefer `Matrix.posSemidef_iff_dotProduct_mulVec` to avoid `StarOrderedRing ℝ` pitfalls.",
    ),
    (
        r"not type-correct under the `?implicit`? transparency level|unfolding of semireducible definitions",
        "Lean 4.36 `implicit` transparency pitfall: when bridging two definitionally-equal semireducible types (`A` vs `B`), "
        "rewriting an INNER term first mixes types and makes outer `rw` fail. Rewrite OUTER terms BEFORE inner ones "
        "(`rw [outer_eq, inner_eq]` instead of `rw [inner_eq]; rw [outer_eq]`), or prove the equality via `calc` / `congrArg` / "
        "`have h := ...; rw [...] at h` (or `change ...` before `rw`).",
    ),
    (
        r"of sort `Type`[\s\S]{0,120}?expected to have type[\s\S]{0,120}?(?:⊆|of sort `Prop`)",
        "Over-`intro` pitfall: a variable has sort `Type` where a `Prop` / subset `S₁ ⊆ S₂` is expected — "
        "check the exact arity of the unfolded definition (a conclusion `S₁ ⊆ S₂` means `∀ x ∈ S₁, x ∈ S₂`, so an extra `intro` "
        "binds an element `x` of the carrier type instead of a subset proof; apply the hypothesis directly to get `S₁ ⊆ S₂`, "
        "then rewrite at that hypothesis!).",
    ),
    (
        r"legendreSym|ZMod\s+[A-Za-z_]|¬\d+\s*=\s*0",
        "Mathlib v4.36.0 `legendreSym` / `ZMod p` hint: for a prime `p` and nonzero integer `a` with `((a : ℤ) : ZMod p) ≠ 0`, "
        "use `legendreSym.sq_one` (or `(legendreSym.eq_one_iff _).mpr ⟨_, ...⟩`). To prove `((n : ℤ) : ZMod p) ≠ 0` when `p` is an "
        "abstract prime variable (where `norm_num` alone cannot close it), use `ZMod.intCast_zmod_eq_zero_iff_dvd` (or "
        "`ZMod.natCast_eq_zero_iff`) together with `Nat.le_of_dvd` / `Nat.Prime.dvd_of_dvd_pow` / `omega`.",
    ),
    (
        r"term𝔼_|bigexpect|Fintype\.expect|Finset\.expect|local notation.*𝔼",
        "Mathlib v4.36.0 `𝔼` (`Fintype.expect` / `Finset.expect`) hint: do NOT define a custom "
        "`local notation \"𝔼\" ...`. Instead `public import Mathlib.Algebra.BigOperators.Expect` "
        "(and `open scoped BigOperators`), which provides Mathlib's built-in `𝔼 x : α, f x` syntax "
        "along with `Fintype.expect_const`, `Finset.expect_const`, and `Fintype.expect_eq_sum`.",
    ),
    (
        r"MetricSpace\.ofDist|PseudoMetricSpace\.ofDist|warn\.classDefReducibility|of class type is semireducible",
        "Mathlib v4.36.0 `MetricSpace` constructor & `warn.classDefReducibility` hint: "
        "`MetricSpace.ofDist` and `PseudoMetricSpace.ofDist` do NOT exist in Mathlib v4.36.0. "
        "Construct `MetricSpace α` directly using structure syntax marked with `@[instance_reducible]` "
        "(required in Lean 4.36 for `def`s returning a typeclass): "
        "`@[instance_reducible] def myMetric : MetricSpace α where dist := d; dist_self := ...; "
        "dist_comm := ...; dist_triangle := ...; eq_of_dist_eq_zero := ...` "
        "(all `edist` / `UniformSpace` / `TopologicalSpace` fields have built-in defaults).",
    ),
    (
        r"maximum recursion depth has been reached",
        "Lean 4.36 `maximum recursion depth has been reached` pitfall on concrete `Fin N` `Finset` definitions: "
        "do NOT bump `maxRecDepth`. This occurs when Lean's `isDefEq` eagerly reduces a concrete `Fin N` "
        "`Finset.univ` / `Finset.biUnion` / `Finset.filter` definition (e.g. during `change`, `Finset.mem_coe`, "
        "or projecting `(thm ...).2` when two `Classical` / `DecidableEq` instances differ). "
        "FIX: (1) Immediately rewrite the raw `Finset` definition to its already-proved simpler characterization "
        "lemma (e.g. `rw [Paper.xxx_eq]` or `rw [Paper.xxx_eq.1]`) at the VERY START of the proof BEFORE `ext` / "
        "`change` / `Finset.mem_coe` / `rcases`! (2) Avoid projecting `.2` from an un-unfolded `Paper.*` theorem "
        "whose type contains the raw `Finset.biUnion`/`filter` — instead prove membership directly against the "
        "simpler rewritten `Finset.image` form using `Finset.mem_image` and existing row/value lemmas.",
    ),
    (
        r"unexpected identifier after decimal point",
        "Lean 4 numeric literal dot-notation syntax rule: NEVER write `8.factorial` or `10.succ` "
        "directly on a bare numeral (the parser reads `<digits>.<ident>` as a malformed decimal literal). "
        "Write `Nat.factorial 8` or `(8 : ℕ).factorial` instead.",
    ),
    (
        r"(?:nlinarith|linarith)\s+failed",
        "Real-interval transcendental / power inequality tip: NEVER try to prove a degree >= 3 "
        "univariate polynomial or Taylor expansion over a closed interval `[L, U]` with `nlinarith`! "
        "Instead, for `∀ a : ℝ, L ≤ a → a ≤ U → C ≤ F a` where each term of `F` is monotone "
        "(e.g. `Real.exp (-(t ^ q))` is antitone in `t ≥ 0`), eliminate the variable `a` on each "
        "sub-box `[l, u]` by evaluating monotone endpoint constants using a small computable "
        "**integer-scaled fixed-point** (`ℕ`/`ℤ` with fixed denominator `S`, avoiding `ℚ` `gcd` blowup!) "
        "recursive bisection checker `private def checkBox (fuel : ℕ) (l u : ℕ) : Bool` + a short "
        "soundness lemma by `induction fuel` + `by decide` (pure kernel reduction, ZERO `native_decide`). "
        "For rational powers `x ^ (p / r) ≤ b`, compare integer powers `x ^ p ≤ b ^ r` via "
        "`pow_le_pow_left₀` and `Real.rpow_mul` / `Real.rpow_natCast`; for `Real.exp (-x)`, use "
        "`Real.exp_bound'` on `[0, 1]` with `Real.exp_neg`.",
    ),
    (
        r"continuous_finset_sum|continuousOn_finset_sum|continuous_finset_prod|continuousOn_finset_prod",
        "Mathlib v4.36.0 rename: `continuous_finset_sum` / `continuousOn_finset_sum` / `continuous_finset_prod` "
        "were renamed to camelCase `continuous_finsetSum` / `continuousOn_finsetSum` / `continuous_finsetProd` "
        "(defined via `@[to_additive]` in `Mathlib.Topology.Algebra.Monoid`). Import `Mathlib.Topology.Algebra.Monoid` "
        "and use `continuous_finsetSum _ fun i _ => ...`.",
    ),
    (
        r"isCompact_univ_pi|isCompact_univ",
        "Mathlib v4.36.0 `isCompact_univ_pi` signature: `theorem isCompact_univ_pi {s : ∀ i, Set (X i)} "
        "(h : ∀ i, IsCompact (s i)) : IsCompact (Set.univ.pi s)` — the family `s` is IMPLICIT, so call "
        "`isCompact_univ_pi (fun _ => isCompact_Icc)` directly (do NOT pass `s` as an explicit argument, and remember "
        "`(Set.univ : Set ℝ)` is NOT compact — bound inside `Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1`!).",
    ),
    (
        r"dif_pos|dif_neg|dite_eq_left|dite_eq_right|reduceDIte",
        "Lean 4 v4.36.0 `dif_pos` / `dif_neg` deprecation: prefer `simp only [h, ↓reduceDIte]` "
        "or `split_ifs` (note `dite_eq_left` / `dite_eq_right` have different argument shapes than `dif_pos`).",
    ),
    (
        r"Std\.Symm|symm\.symm|loopless\.irrefl",
        "Lean 4 v4.36.0 `SimpleGraph` fields: use `symm := fun u v huv => ...` (or `symm u v huv := by ...`) "
        "and `loopless := fun u h => ...` instead of `symm.symm` / `loopless.irrefl`.",
    ),
    (
        r"maximum number of heartbeats|timeout at `whnf`",
        "Lean 4 kernel `maxHeartbeats` / `whnf` timeout on finite `Finset` enumeration: NEVER run `decide` "
        "directly over `Finset.powersetCard k (Finset.univ : Finset (Fin N))`, `Finset.filter`, or "
        "`Finset.biUnion` on `Finset (Finset (Fin N))` (they build huge `Quotient`/`Multiset`/`Nodup` proof "
        "terms that explode kernel `whnf`!). FIX — **Pure-`Nat` Bitmask + `Bool` Loop Reflection Pattern**: "
        "(1) encode vertex neighborhoods/sets as plain `Nat` bitmasks (`adjMask : Fin N → Nat`, `List Nat` "
        "of witness bitmasks, using `&&&`, `|||`, `1 <<< v`, `Nat.testBit`); (2) write a small `Nat`-indexed "
        "recursive `Bool` checker over `0 ≤ a < b (< c) < N` (e.g., `checkAllPairs` / `checkAllTriples : Bool`) "
        "and discharge `checkAll... = true` in `< 0.2s` via `by decide` (pure kernel reduction, ZERO "
        "`native_decide`!); (3) prove a short soundness lemma bridging the `Bool` checker back to `Finset` "
        "(unpack `F.card = 2` / `F.card ≤ 3` into vertices `a, b, c : Fin N` and connect `Nat.testBit` to "
        "`Finset` membership / graph adjacency).",
    ),
    (
        r"Expected type must not contain free variables",
        "Lean 4 `decide` free-variables error: `decide` requires a closed goal with no free local variables. "
        "Use `decide +revert`, or lift the finite check into a closed `private lemma` with explicit `∀` "
        "quantifiers (or a pure-`Nat` bitmask `Bool` checker discharged by `by decide`).",
    ),
    (
        r"timed out after \d+s",
        "Lean elaboration/kernel timeout (2^N Finset.univ explosion pitfall): NEVER trigger kernel `isDefEq` "
        "on `Finset.univ : Finset (Finset (Fin N))` or `Finset.univ.filter ...` for N >= 16 (2^N subsets "
        "exhausts RAM!). For example, when using a theorem whose statement mentions a `dite` over "
        "`(Finset.univ.filter P).Nonempty`, do NOT rewrite with a separately constructed `hfamily` whose "
        "`DecidablePred` instance might differ (use `split_ifs at h with hne` instead!), or derive the "
        "cardinality bound directly from `maxObs` / smaller already-proved lemmas without unfolding `Finset.univ`.",
    ),
    (
        r"definition is not exposed|not unfolded because their definition is not exposed",
        "Lean 4 `module` visibility: imported `def`s without `@[expose]` CANNOT be unfolded by `rfl`, "
        "`unfold`, `change`, or bare `simp`! Rewrite them using their exported `*_def`, `*_apply`, "
        "or `*_iff` equation lemmas from the upstream module instead (e.g. `rw [foo_def]`, `rw [foo_apply]`, "
        "`rw [mem_foo_iff]`).",
    ),
    (
        r"InfSet\s+(?:ℕ|Nat)|SupSet\s+(?:ℕ|Nat)|ConditionallyCompleteLinearOrderBot\s+(?:ℕ|Nat)",
        "Mathlib v4.36.0 `sInf` / `sSup` on `ℕ`: `InfSet ℕ` and `SupSet ℕ` live in `Mathlib.Order.Lattice.Nat` "
        "(and `Set.ncard` lives in `Mathlib.Data.Set.Card`). ALWAYS `public import Mathlib.Order.Lattice.Nat` "
        "so `sInf`/`sSup` work verbatim with `Nat.sInf_le`, `Nat.sInf_mem`, `csSup_le`, `le_csSup` — NEVER "
        "hand-craft custom `@InfSet.sInf ℕ ⟨...⟩` or `@SupSet.sSup ℕ ⟨...⟩` instances!",
    ),
    (
        r"exists_forall_hasDerivAt|ODE\.exists_solution|IsPicardLindelof|ODE_solution|PicardLindelof",
        "Mathlib v4.36.0 ODE existence & uniqueness: `ODE.exists_solution`, `exists_forall_hasDerivAt`, and "
        "`exists_forall_hasDerivAt_eq_and_norm_le` do NOT exist in Mathlib v4.36.0! Mathlib only provides local "
        "`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` (in `Mathlib.Analysis.ODE.ExistUnique`) where "
        "`structure IsPicardLindelof (f : ℝ → E → E) {tmin tmax : ℝ} (t₀ : Set.Icc tmin tmax) (x₀ : E) (a r L K : NNReal)` "
        "has fields `lipschitzOnWith`, `continuousOn`, `norm_le`, `mul_max_le` (`L * max (tmax - t₀) (t₀ - tmin) ≤ a - r`). "
        "For a globally `K`-Lipschitz autonomous ODE `y' = F(y)` on a Banach space `E` (such as `ℝ × ℝ`), split the global proof "
        "into tiny modular helpers: (1) uniform-step local existence with fixed `h = 1 / (4 * (K + 1))`, radius `a(y₀) = 2 * h * ‖F y₀‖ + 1`, "
        "bound `L(y₀) = ‖F y₀‖ + K * a(y₀)` (so `L * h ≤ a - 0`), giving `α` on `Icc (t₀ - h) (t₀ + h)` via `exists_eq_forall_mem_Icc_hasDerivWithinAt₀`; "
        "(2) glue two adjacent `Icc` solutions matching at the boundary point using `hasDerivAt_iff_hasDerivWithinAt` (or `ODE_solution_unique_of_mem_Icc` on overlaps); "
        "(3) inductively build a nested sequence `α_n` on `Icc (-(n*h)) (n*h)` with `α_{n+1} = α_n` on `Icc (-(n*h)) (n*h)` by `Nat.rec` (extending one step left and one step right); "
        "(4) define global `X t := α_(Nat.ceil (|t| / h) + 1) t`, get `HasDerivAt X (F (X t)) t` from an open `Ioo` neighborhood, and lift to `ContDiff ℝ 1 X` via `contDiff_one_iff_deriv` "
        "(`Mathlib.Analysis.Calculus.ContDiff.Deriv`). Remember to `open Set Metric` when using `Icc`, `Ioo`, `closedBall`, `EqOn`.",
    ),
    (
        r"Finset\.card_filter",
        "`Finset.card_filter` lives in `Mathlib.Algebra.BigOperators.Group.Finset.Piecewise` (not `Mathlib.Data.Finset.Card`).",
    ),
    (
        r"LE\s+Type|OfNat\s+Type\s+0",
        "Notation pitfall (`LE Type` / `OfNat Type 0`): `ℝ≥0` requires `open scoped NNReal`; without it Lean parses `ℝ ≥ 0`. "
        "ALWAYS write `NNReal` explicitly (imported from `Mathlib.Data.NNReal.Defs` or `Mathlib.Data.NNReal.Basic`) instead of `ℝ≥0`.",
    ),
    (
        r"HasFDerivAtFilter\.(?:fst|snd)",
        "Mathlib v4.36.0 product-valued `HasDerivAt`: `h.fst` / `h.snd` on `h : HasDerivAt u (a, b) t` "
        "resolve to `HasFDerivAtFilter.fst/snd` (producing `HasFDerivAt`, NOT `HasDerivAt`). "
        "To extract component `HasDerivAt`s, use `(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h` "
        "and `(ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h` (which have types "
        "`HasDerivAt (fun s => (u s).1) a t` and `HasDerivAt (fun s => (u s).2) b t`).",
    ),
    (
        r"maximum number of heartbeats|maximum recursion depth|\(deterministic\) timeout",
        "Kernel reduction timeout (`maxHeartbeats` / `maxRecDepth`): do NOT retry bare `decide` on `Finset.powersetCard` "
        "or `List.sublistsLen` (quadratic/deep recursion in the kernel). Instead, reflect the finite set onto pure `Nat` "
        "bitmasks / tail-recursive `Nat` accumulators or nested `Fin` loops, prove soundness once, and run `decide` ONLY "
        "on the fast pure-`Nat` boolean/counter expression.",
    ),
    (
        r"Classical\.decEq|DecidableEq",
        "`DecidableEq` instance diamond: when a predicate (like pointwise `Finset` `(A * A).card`) uses `Classical.decEq` "
        "while a lemma uses a `[DecidableEq G]` parameter, `A * A` terms are NOT definitionally equal; either preserve "
        "`[DecidableEq G]` in the definition signature or bridge via `convert ... using 2` / `Subsingleton.elim`.",
    ),
    (
        r"(?:HMul|HDiv|Mul|Div)\s+\(?Finset|Pointwise",
        "Pointwise `Finset` multiplication/division (`A * A`, `A / A`) lives in "
        "`Mathlib.Algebra.Group.Pointwise.Finset.Basic` (NOT `Mathlib.Algebra.Group.Finset.Basic`) "
        "and requires `open scoped Pointwise`.",
    ),
]

# Stop-words excluded from dynamic token indexing so queries stay sharp and fast.
_TOKEN_STOPWORDS: set[str] = {
    "of", "in", "to", "by", "on", "at", "for", "and", "or", "the", "is", "eq", "ne",
    "le", "lt", "ge", "gt", "iff", "not", "add", "sub", "mul", "div", "neg", "one",
    "zero", "self", "left", "right", "coe", "map", "apply", "def", "thm", "lem",
    "type", "prop", "sort", "nat", "int", "real", "rat", "bool", "fun", "let", "set",
    "have", "with", "from", "that", "this", "some", "none", "true", "false", "and",
    "imp", "ext", "mk", "val", "out", "aux", "h", "x", "y", "z", "n", "m", "k", "p",
    "q", "r", "s", "t", "a", "b", "c", "d", "e", "f", "g", "u", "v", "w", "i", "j",
}


@dataclasses.dataclass
class MathlibHit:
    module: str
    line: int
    signature: str
    query: str

    def format(self) -> str:
        return f"- `{self.module}` (L{self.line}): `{self.signature}`"


def _tokenize_identifier(text: str) -> list[str]:
    """Split camelCase, PascalCase, snake_case, and dotted names into lowercase tokens."""
    # Split camelCase boundaries before splitting on non-alphanumerics
    s = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", text)
    s = re.sub(r"([A-Z]+)([A-Z][a-z])", r"\1_\2", s)
    raw = [t.lower() for t in re.split(r"[^A-Za-z0-9]+", s) if len(t) >= 2]
    return raw


def _tokenize_signature(sig: str) -> set[str]:
    """Extract distinctive domain identifier tokens from a Lean type signature."""
    # Extract dotted / capitalized / multi-char identifiers
    idents = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", sig)
    toks: set[str] = set()
    for ident in idents:
        low = ident.lower()
        if len(low) >= 3 and low not in _TOKEN_STOPWORDS:
            toks.add(low)
        for sub in _tokenize_identifier(ident):
            if len(sub) >= 3 and sub not in _TOKEN_STOPWORDS:
                toks.add(sub)
    return toks


def _path_to_module(file_path: Path, mathlib_root_parent: Path) -> str:
    rel = file_path.relative_to(mathlib_root_parent).with_suffix("")
    return ".".join(rel.parts)


_DECL_LINE_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(public|protected|noncomputable|private)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|alias)\s+"
    r"([A-Za-z_][A-Za-z0-9_.']*)"
)
_NS_OPEN_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
_NS_END_RE = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
_DEPRECATED_RE = re.compile(r"@\[[^\]]*deprecated")


@dataclasses.dataclass
class _DeclRecord:
    module: str
    line: int
    kind: str
    full_name: str
    short_name: str
    signature: str
    deprecated: bool


class MathlibDeclIndex:
    """In-memory inverted index over all public declarations in local Mathlib v4.36.0."""

    def __init__(self, records: list[_DeclRecord]) -> None:
        self.records = records
        self.by_full: dict[str, list[int]] = {}
        self.by_short: dict[str, list[int]] = {}
        self.by_name_tok: dict[str, list[int]] = {}
        self._by_sig_tok: dict[str, list[int]] | None = None

        for idx, rec in enumerate(records):
            self.by_full.setdefault(rec.full_name, []).append(idx)
            self.by_short.setdefault(rec.short_name, []).append(idx)
            ntoks = set(_tokenize_identifier(rec.full_name))
            for tok in ntoks:
                if len(tok) >= 2:
                    self.by_name_tok.setdefault(tok, []).append(idx)

    @property
    def by_sig_tok(self) -> dict[str, list[int]]:
        """Lazily build signature-token inverted index on first type-mismatch query."""
        if self._by_sig_tok is None:
            sig_map: dict[str, list[int]] = {}
            for idx, rec in enumerate(self.records):
                for tok in _tokenize_signature(rec.signature):
                    sig_map.setdefault(tok, []).append(idx)
            self._by_sig_tok = sig_map
        return self._by_sig_tok

    @classmethod
    def build_or_load(
        cls,
        mathlib_dir: Path = DEFAULT_MATHLIB_DIR,
        cache_path: Path | None = None,
    ) -> "MathlibDeclIndex":
        if not mathlib_dir.exists():
            return cls([])

        use_cache = cache_path if cache_path is not None else (
            INDEX_CACHE_PATH if mathlib_dir.resolve() == DEFAULT_MATHLIB_DIR.resolve() else None
        )
        lean_files = sorted(mathlib_dir.rglob("*.lean"))
        file_count = len(lean_files)

        if use_cache is not None and use_cache.exists():
            try:
                raw = json.loads(use_cache.read_text(encoding="utf-8"))
                if (
                    isinstance(raw, dict)
                    and raw.get("version") == INDEX_SCHEMA_VERSION
                    and raw.get("mathlib_dir") == str(mathlib_dir.resolve())
                    and raw.get("file_count") == file_count
                ):
                    recs = [
                        _DeclRecord(
                            module=r[0],
                            line=r[1],
                            kind=r[2],
                            full_name=r[3],
                            short_name=r[4],
                            signature=r[5],
                            deprecated=bool(r[6]),
                        )
                        for r in raw.get("records", [])
                    ]
                    return cls(recs)
            except Exception:
                pass

        parent = mathlib_dir.parent
        records: list[_DeclRecord] = []

        for fpath in lean_files:
            mod = _path_to_module(fpath, parent)
            try:
                text = fpath.read_text(encoding="utf-8", errors="ignore")
            except OSError:
                continue
            lines = text.splitlines()
            ns_stack: list[str] = []
            prev_deprecated = False
            n_lines = len(lines)

            for i, raw_line in enumerate(lines):
                s = raw_line.strip()
                if not s:
                    prev_deprecated = False
                    continue
                if s.startswith("--") or s.startswith("/-"):
                    continue
                if _DEPRECATED_RE.search(s):
                    prev_deprecated = True
                    # Don't `continue` if declaration is on the same line as `@[deprecated]`
                    if not _DECL_LINE_RE.match(raw_line):
                        continue

                m_ns = _NS_OPEN_RE.match(raw_line)
                if m_ns:
                    ns_stack.append(m_ns.group(1))
                    prev_deprecated = False
                    continue
                m_end = _NS_END_RE.match(raw_line)
                if m_end:
                    end_name = m_end.group(1)
                    if end_name and ns_stack and ns_stack[-1] == end_name:
                        ns_stack.pop()
                    elif not end_name and ns_stack:
                        ns_stack.pop()
                    prev_deprecated = False
                    continue

                m_decl = _DECL_LINE_RE.match(raw_line)
                if not m_decl:
                    if not s.startswith("@["):
                        prev_deprecated = False
                    continue
                # Skip private declarations inside Mathlib
                prefix_part = raw_line[: m_decl.start(2)]
                if re.search(r"\bprivate\b", prefix_part):
                    prev_deprecated = False
                    continue

                kind = m_decl.group(2)
                decl_name = m_decl.group(3)
                is_dep = prev_deprecated or bool(_DEPRECATED_RE.search(raw_line))
                prev_deprecated = False

                if decl_name.startswith("_root_."):
                    full_name = decl_name[len("_root_.") :]
                elif ns_stack:
                    full_name = ".".join(ns_stack) + "." + decl_name
                else:
                    full_name = decl_name
                short_name = full_name.split(".")[-1]

                # Join multi-line header up to `:=` / `where` (max 4 lines, 240 chars)
                sig_parts = [s]
                j = i + 1
                while (
                    j < n_lines
                    and j <= i + 3
                    and ":=" not in sig_parts[-1]
                    and not sig_parts[-1].endswith(" where")
                    and len(" ".join(sig_parts)) < 240
                ):
                    nxt = lines[j].strip()
                    if not nxt or nxt.startswith("--") or _DECL_LINE_RE.match(lines[j]):
                        break
                    sig_parts.append(nxt)
                    j += 1
                sig_joined = re.sub(r"\s+", " ", " ".join(sig_parts))
                # Trim proof body after `:=` so signature stays dense and informative
                cut = sig_joined.find(":=")
                if cut != -1:
                    sig_joined = sig_joined[:cut].strip()
                sig_joined = sig_joined[:220]

                records.append(
                    _DeclRecord(
                        module=mod,
                        line=i + 1,
                        kind=kind,
                        full_name=full_name,
                        short_name=short_name,
                        signature=sig_joined,
                        deprecated=is_dep,
                    )
                )

        if use_cache is not None:
            try:
                use_cache.parent.mkdir(parents=True, exist_ok=True)
                payload = {
                    "version": INDEX_SCHEMA_VERSION,
                    "mathlib_dir": str(mathlib_dir.resolve()),
                    "file_count": file_count,
                    "records": [
                        [r.module, r.line, r.kind, r.full_name, r.short_name, r.signature, int(r.deprecated)]
                        for r in records
                    ],
                }
                tmp = use_cache.with_suffix(".json.tmp")
                tmp.write_text(json.dumps(payload, separators=(",", ":")), encoding="utf-8")
                tmp.replace(use_cache)
            except OSError:
                pass

        return cls(records)

    def search_name(self, query: str, limit: int = 5) -> list[MathlibHit]:
        """Search exact + dynamically fuzzy-matched Mathlib v4.36.0 declarations by name."""
        q = query.strip()
        if not q or len(q) < 2 or not self.records:
            return []

        short_q = q.split(".")[-1]
        q_parts = [p.lower() for p in q.split(".") if p]
        prefix_tok = q_parts[0] if len(q_parts) >= 2 else ""

        scored: dict[int, float] = {}

        # 1. Exact full_name & short_name hits (O(1))
        for idx in self.by_full.get(q, ()):
            rec = self.records[idx]
            sc = 100.0 - (40.0 if rec.deprecated else 0.0)
            scored[idx] = max(scored.get(idx, -1e9), sc)

        for idx in self.by_short.get(short_q, ()):
            rec = self.records[idx]
            sc = 60.0 - (40.0 if rec.deprecated else 0.0)
            fn_l = rec.full_name.lower()
            mod_l = rec.module.lower()
            for tok in q_parts[:-1]:
                if tok in fn_l:
                    sc += 15.0
                elif tok in mod_l:
                    sc += 8.0
            if prefix_tok == "nat" and ("→ ℕ" in rec.signature or ": ℕ" in rec.signature):
                sc += 10.0
            elif prefix_tok == "int" and ("→ ℤ" in rec.signature or ": ℤ" in rec.signature):
                sc += 10.0
            scored[idx] = max(scored.get(idx, -1e9), sc)

        # 2. Dynamic fuzzy token-overlap + SequenceMatcher fallback (catches API renames automatically!)
        good_exact = sum(1 for idx, sc in scored.items() if sc >= 40.0 and not self.records[idx].deprecated)
        if good_exact < limit:
            q_toks = _tokenize_identifier(short_q)
            q_tok_set = set(q_toks)
            # Also fold namespace tokens for context bonus
            ns_tok_set = set(_tokenize_identifier(".".join(q_parts[:-1]))) if len(q_parts) >= 2 else set()

            cand_counts: Counter[int] = Counter()
            # Prefer informative tokens (skip ultra-common tokens unless query only has them)
            informative = [t for t in q_tok_set if t not in _TOKEN_STOPWORDS] or list(q_tok_set)
            rarest = [t for t in informative if len(self.by_name_tok.get(t) or ()) <= 12000] or informative
            for tok in rarest:
                postings = self.by_name_tok.get(tok)
                if not postings:
                    continue
                # Weight rarer tokens higher (inverse posting frequency)
                weight = 3 if len(postings) <= 400 else (2 if len(postings) <= 2500 else 1)
                for idx in postings:
                    cand_counts[idx] += weight

            # Evaluate top 250 fuzzy candidates with Jaccard + SequenceMatcher
            short_q_low = short_q.lower()
            for idx, _ in cand_counts.most_common(250):
                if idx in scored and scored[idx] >= 40.0:
                    continue
                rec = self.records[idx]
                if rec.deprecated:
                    continue
                rec_toks = set(_tokenize_identifier(rec.short_name))
                if not rec_toks or not q_tok_set:
                    continue
                inter = len(q_tok_set & rec_toks)
                if inter == 0:
                    continue
                union = len(q_tok_set | rec_toks)
                jaccard = inter / union
                # Require meaningful overlap so random unrelated lemmas don't leak in
                if len(q_tok_set) >= 2 and inter < 2 and jaccard < 0.45:
                    continue
                seq_ratio = difflib.SequenceMatcher(None, short_q_low, rec.short_name.lower()).ratio()
                sc = 25.0 * jaccard + 20.0 * seq_ratio
                if ns_tok_set:
                    rec_full_toks = set(_tokenize_identifier(rec.full_name))
                    if ns_tok_set & rec_full_toks:
                        sc += 8.0
                if sc >= 18.0:
                    scored[idx] = max(scored.get(idx, -1e9), sc)

        ranked = sorted(
            scored.items(),
            key=lambda kv: (
                -kv[1],
                len(self.records[kv[0]].module),
                self.records[kv[0]].module,
                self.records[kv[0]].line,
            ),
        )
        out: list[MathlibHit] = []
        for idx, _ in ranked[:limit]:
            rec = self.records[idx]
            display_sig = rec.signature
            if "." in rec.full_name and rec.full_name not in display_sig:
                display_sig = f"[{rec.full_name}] {display_sig}"
            out.append(MathlibHit(module=rec.module, line=rec.line, signature=display_sig[:220], query=q))
        return out

    def search_by_signature_tokens(
        self,
        tokens: list[str],
        *,
        query_label: str = "type_signature",
        limit: int = 5,
    ) -> list[MathlibHit]:
        """Dynamically search local Mathlib v4.36.0 declarations whose type signature or name
        matches the extracted tokens from a Lean `Type mismatch` or `failed to synthesize` error."""
        clean_toks: list[str] = []
        for raw in tokens:
            for t in _tokenize_identifier(raw):
                if len(t) >= 3 and t not in _TOKEN_STOPWORDS and t not in clean_toks:
                    clean_toks.append(t)
        if not clean_toks or not self.records:
            return []

        scores: dict[int, float] = {}
        hit_toks: dict[int, set[str]] = {}
        for tok in clean_toks[:8]:
            # Declarations matching in name get extra weight over signature-only matches
            n_post = self.by_name_tok.get(tok) or []
            s_post = self.by_sig_tok.get(tok) or []
            n_w = 5.0 if len(n_post) <= 500 else (3.0 if len(n_post) <= 3000 else 1.5)
            s_w = 3.0 if len(s_post) <= 800 else (1.8 if len(s_post) <= 4000 else 0.8)
            for idx in n_post:
                scores[idx] = scores.get(idx, 0.0) + n_w
                hit_toks.setdefault(idx, set()).add(tok)
            for idx in s_post:
                scores[idx] = scores.get(idx, 0.0) + s_w
                hit_toks.setdefault(idx, set()).add(tok)

        if not scores:
            return []

        # Require matching at least 2 distinct query tokens when >= 2 tokens were provided
        min_distinct = 2 if len(clean_toks) >= 2 else 1
        filtered: list[tuple[float, int]] = []
        for idx, base_sc in scores.items():
            rec = self.records[idx]
            if rec.deprecated:
                continue
            distinct = len(hit_toks.get(idx, ()))
            if distinct < min_distinct:
                continue
            # Prefer theorems/lemmas/defs with concise signatures matching multiple distinct tokens
            sc = base_sc + 6.0 * distinct + (2.0 if rec.kind in ("theorem", "lemma") else 0.0)
            filtered.append((sc, idx))

        filtered.sort(
            key=lambda pair: (
                -pair[0],
                len(self.records[pair[1]].module),
                self.records[pair[1]].module,
                self.records[pair[1]].line,
            )
        )
        out: list[MathlibHit] = []
        for _, idx in filtered[:limit]:
            rec = self.records[idx]
            display_sig = rec.signature
            if "." in rec.full_name and rec.full_name not in display_sig:
                display_sig = f"[{rec.full_name}] {display_sig}"
            out.append(
                MathlibHit(
                    module=rec.module,
                    line=rec.line,
                    signature=display_sig[:220],
                    query=query_label,
                )
            )
        return out


_INDEX_CACHE: dict[str, MathlibDeclIndex] = {}


def get_mathlib_index(mathlib_dir: Path = DEFAULT_MATHLIB_DIR) -> MathlibDeclIndex:
    """Return cached local Mathlib v4.36.0 declaration index (normalized path key)."""
    key = str(mathlib_dir.resolve())
    cached = _INDEX_CACHE.get(key)
    if cached is not None:
        return cached
    idx = MathlibDeclIndex.build_or_load(mathlib_dir)
    _INDEX_CACHE[key] = idx
    return idx


@lru_cache(maxsize=2)
def list_mathlib_modules(mathlib_dir: Path = DEFAULT_MATHLIB_DIR) -> tuple[str, ...]:
    """Return sorted tuple of all dotted Mathlib module names present locally."""
    if not mathlib_dir.exists():
        return ()
    modules: list[str] = []
    parent = mathlib_dir.parent
    for p in mathlib_dir.rglob("*.lean"):
        rel = p.relative_to(parent).with_suffix("")
        modules.append(".".join(rel.parts))
    modules.sort()
    return tuple(modules)


def is_safe_auto_import(mod: str, mathlib_dir: Path = DEFAULT_MATHLIB_DIR) -> bool:
    """Strictly verify `mod` is an allowed, existing, non-umbrella `Mathlib.*` module."""
    m = mod.strip()
    if not m or m in _FORBIDDEN_AUTO_IMPORTS:
        return False
    if not re.fullmatch(r"Mathlib\.[A-Za-z0-9_.']+", m):
        return False
    parts = set(m.split("."))
    if parts & {"Test", "Testing", "TacticTest", "Deprecated"}:
        return False
    mod_set = set(list_mathlib_modules(mathlib_dir))
    return m in mod_set


def suggest_modules(query: str, limit: int = 6, mathlib_dir: Path = DEFAULT_MATHLIB_DIR) -> list[str]:
    """Suggest real local Mathlib v4.36.0 module names matching a broken import or concept."""
    modules = list_mathlib_modules(mathlib_dir)
    if not modules:
        return []
    q = query.strip()
    if not q:
        return []
    mod_set = set(modules)
    if q in mod_set:
        return [q]

    q_lower = q.lower()
    tokens = [t for t in re.split(r"[^a-zA-Z0-9]+", q_lower) if len(t) >= 2 and t != "mathlib"]
    tail = q.split(".")[-1].lower()

    scored: list[tuple[float, str]] = []
    for mod in modules:
        ml = mod.lower()
        score = 0.0
        if ml.endswith("." + tail):
            score += 3.0
        elif tail and tail in ml:
            score += 1.5
        if tokens:
            hits = sum(1 for t in tokens if t in ml)
            score += 2.0 * (hits / len(tokens))
        if score > 0:
            scored.append((score, mod))

    scored.sort(key=lambda x: (-x[0], len(x[1]), x[1]))
    top = [m for _, m in scored[:limit]]
    if len(top) < limit:
        close = difflib.get_close_matches(q, modules, n=limit, cutoff=0.45)
        for c in close:
            if c not in top:
                top.append(c)
    return top[:limit]


def verify_mathlib_imports(
    lean_code: str, mathlib_dir: Path = DEFAULT_MATHLIB_DIR
) -> list[dict[str, object]]:
    """Verify every `import Mathlib.*` in `lean_code` against local Mathlib v4.36.0."""
    mod_set = set(list_mathlib_modules(mathlib_dir))
    if not mod_set:
        return []
    issues: list[dict[str, object]] = []
    imp_pat = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+(Mathlib(?:\.[A-Za-z0-9_']+)*)\b")
    for lineno, line in enumerate(lean_code.splitlines(), start=1):
        m = imp_pat.match(line)
        if not m:
            continue
        mod = m.group(1)
        if mod == "Mathlib":
            continue
        if mod not in mod_set:
            issues.append(
                {
                    "line": lineno,
                    "module": mod,
                    "suggestions": suggest_modules(mod, limit=6, mathlib_dir=mathlib_dir),
                }
            )
    return issues


def search_mathlib_decls(
    queries: list[str],
    *,
    limit_per_query: int = 8,
    mathlib_dir: Path = DEFAULT_MATHLIB_DIR,
) -> list[MathlibHit]:
    """Dynamically search local Mathlib v4.36.0 declarations using the cached index
    (exact O(1) lookup + automatic fuzzy token/edit-distance fallback)."""
    index = get_mathlib_index(mathlib_dir)
    hits: list[MathlibHit] = []
    seen: set[tuple[str, int]] = set()
    for raw_q in queries:
        q = raw_q.strip()
        if not q or len(q) < 2:
            continue
        for h in index.search_name(q, limit=limit_per_query):
            key = (h.module, h.line)
            if key not in seen:
                seen.add(key)
                hits.append(h)
    return hits


def search_mathlib_by_type_signature(
    type_snippets: list[str],
    *,
    limit: int = 5,
    mathlib_dir: Path = DEFAULT_MATHLIB_DIR,
) -> list[MathlibHit]:
    """Query the local Mathlib v4.36.0 index using type-signature expressions extracted from
    `Type mismatch`, `type class instance expected`, or `failed to synthesize` errors."""
    index = get_mathlib_index(mathlib_dir)
    tokens: list[str] = []
    for snip in type_snippets:
        for ident in re.findall(r"[A-Za-z_][A-Za-z0-9_.']*", snip):
            tokens.append(ident)
    return index.search_by_signature_tokens(tokens, query_label="type_signature", limit=limit)


def collect_v436_migration_hints(diagnostics_text: str) -> list[str]:
    """Return deduplicated Lean 4.36 / Mathlib v4.36.0 migration hints triggered by diagnostics."""
    hints: list[str] = []
    for pat, note in MATHLIB_V436_MIGRATION_RULES:
        if re.search(pat, diagnostics_text):
            if note not in hints:
                hints.append(note)
    return hints


def _extract_type_error_queries(diagnostics_text: str) -> list[list[str]]:
    """Extract token groups from `Type mismatch`, `type class instance expected`,
    `failed to synthesize`, and `Invalid field ... of type ...` diagnostics."""
    groups: list[list[str]] = []

    # 1. `type class instance expected <newline> <TypeExpr>` or `failed to synthesize <newline> <TypeExpr>`
    for m in re.finditer(
        r"(?:type class instance expected|failed to synthesize(?: instance)?)\s*\n\s*([^\n]+)",
        diagnostics_text,
        re.IGNORECASE,
    ):
        expr = m.group(1).strip()
        if expr:
            groups.append([expr])

    # 2. `Type mismatch ... has type <T1> but is expected to have type <T2>`
    for m in re.finditer(
        r"has type\s*\n?\s*([^\n]+?)\s*\n?\s*but is expected to have type\s*\n?\s*([^\n]+)",
        diagnostics_text,
        re.IGNORECASE,
    ):
        t1, t2 = m.group(1).strip(), m.group(2).strip()
        if t1 or t2:
            groups.append([t1, t2])

    # 3. `Invalid field `<f>` ... expression ... of type <T>`
    for m in re.finditer(
        r"Invalid field `([^`]+)`[\s\S]{0,220}?of type\s*\n?\s*([^\n]+)",
        diagnostics_text,
    ):
        fld, ty = m.group(1).strip(), m.group(2).strip()
        if fld and ty:
            groups.append([fld, ty])

    return groups[:4]


def resolve_compiler_unknowns(
    diagnostics_text: str,
    *,
    limit_per_symbol: int = 5,
    mathlib_dir: Path = DEFAULT_MATHLIB_DIR,
) -> tuple[list[MathlibHit], dict[str, list[str]]]:
    """Dynamically resolve Lean 4 compiler errors against local Mathlib v4.36.0:
      - Unknown constants / identifiers / invalid fields (exact + dynamic fuzzy token search)
      - Broken module imports
      - Type mismatches & missing typeclass instances (real signature lookup)
    """
    unknown_consts: list[str] = []
    for pat in [
        r"Unknown constant `([^`]+)`",
        r"Unknown identifier `([^`]+)`",
        r"Invalid field `([^`]+)`",
        r"unknown constant '([^']+)'",
        r"unknown identifier '([^']+)'",
    ]:
        for m in re.finditer(pat, diagnostics_text):
            sym = m.group(1).strip()
            if sym and sym not in unknown_consts:
                unknown_consts.append(sym)

    bad_modules: dict[str, list[str]] = {}
    for pat in [
        r"unknown module prefix '([^']+)'",
        r"object file '[^']*?/(Mathlib/[^']+?)\.olean' of module (Mathlib\.[A-Za-z0-9_.']+) does not exist",
        r"bad import '(Mathlib\.[A-Za-z0-9_.']+)'",
    ]:
        for m in re.finditer(pat, diagnostics_text):
            mod = m.group(m.lastindex or 1).strip()
            if mod and mod not in bad_modules:
                bad_modules[mod] = suggest_modules(mod, limit=6, mathlib_dir=mathlib_dir)

    decl_hits = search_mathlib_decls(
        unknown_consts[:8], limit_per_query=limit_per_symbol, mathlib_dir=mathlib_dir
    )
    seen = {(h.module, h.line) for h in decl_hits}

    # Dynamic type-signature search for type mismatches / missing instances / typed invalid fields
    for expr_group in _extract_type_error_queries(diagnostics_text):
        sig_hits = search_mathlib_by_type_signature(
            expr_group, limit=min(4, limit_per_symbol), mathlib_dir=mathlib_dir
        )
        for h in sig_hits:
            key = (h.module, h.line)
            if key not in seen:
                seen.add(key)
                decl_hits.append(h)

    return decl_hits, bad_modules


def infer_missing_safe_imports(
    check_result: Any,
    file_code: str,
    *,
    max_imports: int = 4,
    mathlib_dir: Path = DEFAULT_MATHLIB_DIR,
) -> list[str]:
    """Infer safe, verified, lightweight private `Mathlib.*` imports from Lean 4 diagnostics."""
    existing_mods: set[str] = set()
    for line in file_code.splitlines():
        m = re.match(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.']+)\b", line)
        if m:
            existing_mods.add(m.group(1))

    file_lines = file_code.splitlines()
    candidates: list[str] = []

    def _add(mod: str) -> None:
        if mod in existing_mods or mod in candidates:
            return
        if is_safe_auto_import(mod, mathlib_dir=mathlib_dir):
            candidates.append(mod)

    diagnostics = getattr(check_result, "diagnostics", None) or []
    unknown_syms: list[str] = []

    for dg in diagnostics:
        msg = str(getattr(dg, "message", "") or "")
        lno = int(getattr(dg, "line", 0) or 0)
        msg_lower = msg.lower()

        if "unknown tactic" in msg_lower or "unknown identifier" in msg_lower:
            if 1 <= lno <= len(file_lines):
                src_line = file_lines[lno - 1]
                code_part = src_line.split("--", 1)[0]
                col = int(getattr(dg, "col", 0) or 0)
                col_slice = code_part[max(col - 1, 0) :] if col > 0 else code_part
                for tac, mod in SAFE_TACTIC_IMPORTS.items():
                    at_col = bool(re.match(rf"\s*{re.escape(tac)}\b", col_slice))
                    in_tac_pos = bool(
                        re.search(rf"(?:^|[;·]|\bby\s+|<;>\s*)\s*{re.escape(tac)}\b", code_part)
                    )
                    if at_col or in_tac_pos:
                        if "unknown tactic" in msg_lower or f"`{tac}`" in msg or f"'{tac}'" in msg:
                            _add(mod)

        if re.search(r"(?:InfSet|SupSet|ConditionallyCompleteLinearOrderBot)\s+(?:ℕ|Nat)", msg):
            _add("Mathlib.Order.Lattice.Nat")
        if "Set.ncard" in msg or "`ncard`" in msg:
            _add("Mathlib.Data.Set.Card")

        for pat in (
            r"Unknown constant `([^`]+)`",
            r"Unknown identifier `([^`]+)`",
            r"The environment does not contain `([^`]+)`",
            r"Invalid field `([^`]+)`",
            r"unknown constant '([^']+)'",
            r"unknown identifier '([^']+)'",
        ):
            for m in re.finditer(pat, msg):
                sym = m.group(1).strip()
                if sym and sym not in unknown_syms:
                    unknown_syms.append(sym)

    combined = str(getattr(check_result, "combined_output", "") or "")
    for pat in (
        r"Unknown constant `([^`]+)`",
        r"Unknown identifier `([^`]+)`",
    ):
        for m in re.finditer(pat, combined):
            sym = m.group(1).strip()
            if sym and sym not in unknown_syms:
                unknown_syms.append(sym)

    unresolved: list[str] = []
    for sym in unknown_syms:
        if sym in SAFE_SYMBOL_IMPORTS:
            _add(SAFE_SYMBOL_IMPORTS[sym])
        else:
            matched_curated = False
            for k, mod in SAFE_SYMBOL_IMPORTS.items():
                if k.endswith("." + sym):
                    _add(mod)
                    matched_curated = True
                    break
            if not matched_curated:
                unresolved.append(sym)

    # Dynamic exact-match lookup from the local Mathlib v4.36.0 index
    if unresolved and len(candidates) < max_imports:
        idx = get_mathlib_index(mathlib_dir)
        for sym in unresolved[:4]:
            exact_ids = idx.by_full.get(sym) or idx.by_short.get(sym.split(".")[-1]) or []
            exact_mods = sorted(
                {idx.records[i].module for i in exact_ids if not idx.records[i].deprecated}
            )
            if len(exact_mods) == 1:
                _add(exact_mods[0])
            elif len(exact_mods) >= 2 and "." in sym:
                prefix = sym.split(".")[0].lower()
                pref_mods = [m for m in exact_mods if prefix in m.lower()]
                if len(pref_mods) == 1:
                    _add(pref_mods[0])

    return candidates[:max_imports]


def format_grounding_context(
    decl_hits: list[MathlibHit],
    module_suggestions: dict[str, list[str]] | None = None,
    migration_notes: list[str] | None = None,
) -> str:
    """Format local Mathlib v4.36.0 search hits & API migration hints for inclusion in LLM prompts."""
    lines: list[str] = []
    if migration_notes:
        lines.append("### Mathlib v4.36.0 API Migration Hints")
        for note in migration_notes:
            lines.append(f"- {note}")
        lines.append("")
    if module_suggestions:
        lines.append("### Verified Local Mathlib v4.36.0 Module Suggestions")
        for bad, suggs in module_suggestions.items():
            s_str = ", ".join(f"`{m}`" for m in suggs) if suggs else "(none found)"
            lines.append(f"- Instead of `{bad}`: {s_str}")
        lines.append("")
    if decl_hits:
        lines.append("### Verified Local Mathlib v4.36.0 Declarations (Dynamic Local Index)")
        for h in decl_hits:
            lines.append(h.format())
        lines.append("")
    return "\n".join(lines).strip()
