# Critical phase transitions in minimum-energy configurations for the exponential kernel family $e^{-|x-y|^q}$ on the unit interval

- **Paper ID**: `arxiv_2603_28179`
- **Source**: `https://arxiv.org/abs/2603.28179v2` (`arxiv`, `arXiv:2603.28179v2`, Michael T. M. Emmerich)
- **Provenance**: **100% Autonomous** by `MiniMax-M4` (`0` hand-written Lean proof lines): blind counterexample discovery, all **11/11** staged items in `Paper/Main.lean` (1,076 lines, including the 2,048-box binary-tree pure-kernel `Nat`/`Int` interval certificate `branch_interval_certificate`), and **100%** of `Paper/BridgeCheck.lean` (359 lines, mirroring all 10 Google upstream definitions verbatim).
- **Compliance Audit**: **PASS** (toolchain `leanprover/lean4:v4.36.0`, `0` `sorry`, `0` warnings, `0` `native_decide`, `32` kernel-checked declarations, standard axioms only: `Classical.choice, Quot.sound, propext`)
- **Official Lean Linter**: **PASS** (`15` official linters across `181` declarations, `0` issues)
- **Semantic Fidelity**: **aligned** (independently confirmed via 2-stage Blind Back-Translation + 10-definition verbatim `BridgeCheck`)

## Refutation Summary

Section 5.2, Tables 1–2, Figures 2 & 4, and Appendix A.2 of `arXiv:2603.28179v2` claim that for even $k = 2m$, the global phase transition to endpoint-supported minimizers is governed by the symmetric two-interior-point branch $X_{\mathrm{even,int}}(a) = (0^{(m-1)}, a, 1-a, 1^{(m-1)})$ crossing the balanced endpoint energy $E_{\mathrm{even,end}} = m(m-1) + m^2 e^{-1}$ (giving $q_6 \approx 1.155601329$).

At **$k = 6$ ($m = 3$) and $q = 29/25 = 1.16 > 1.155601329$**:
1. Along the entire symmetric branch $a \in [0, 1/2]$, $E_{\mathrm{even,int}}(a; 29/25) \ge 6 + 9/e = E_{\mathrm{even,end}}$ (`symmetric_branch_minimized_at_zero`, certified by positive derivative on $(0, 1/100]$ and a 2,048-box binary-tree pure-kernel `Nat`/`Int` interval certificate on $[1/100, 1/2]$ verified purely inside Lean's kernel via `decide`).
2. Yet the explicit **asymmetric one-interior-point witness** $X = (0, 0, 0, 3/4, 1, 1)$ satisfies
   $$E_{6, 29/25}(X) = 4 + \frac{6}{e} + 3 e^{-(3/4)^{29/25}} + 2 e^{-(1/4)^{29/25}} \approx 9.310028 < 9.310915 \approx 6 + \frac{9}{e}$$
   (`witness_beats_balanced_endpoint`), refuting the symmetric-branch transition criterion (`not_even_branch_captures_global_transition`).

## Upstream Verbatim BridgeCheck (`Paper/BridgeCheck.lean`)

`Paper/BridgeCheck.lean` (359 lines, **100% authored and repaired autonomously by `MiniMax-M4`** via `python3 -m pipeline bridge`) mirrors all **10** upstream definitions (`expKernel`, `orderedUnitConfigs`, `pointEnergy`, `IsEndpointSupported`, `endpointSplitConfig`, `evenInteriorConfig`, `evenEndpointConfig`, `evenBranchDiff`, `endpointOptimalExponents`, `globalCriticalExponent`) character-for-character verbatim from `google-deepmind/formal-papers-2026` (`Papers/arxiv_2603_28179/Defs.lean` and `CriticalExponents.lean`), proves exact energy/configuration equivalence, and proves `GoogleVerbatim.google_even_branch_not_global`:
- `GoogleVerbatim.evenBranchDiff 3 (29 / 25) = 0`
- `¬ IsMinOn (GoogleVerbatim.pointEnergy 6 (29 / 25)) (GoogleVerbatim.orderedUnitConfigs 6) (GoogleVerbatim.evenEndpointConfig 3)`
- `(29 / 25 : ℝ) ∉ GoogleVerbatim.endpointOptimalExponents 6` (via compactness of `orderedUnitConfigs 6` and global optimality of the balanced split among all endpoint-supported 6-tuples).

## Modules

- `Paper/Main.lean` (893 lines): Self-contained pure Mathlib refutation of the even-$k$ symmetric-branch transition claim (`11` verified theorems).
- `Paper/BridgeCheck.lean` (359 lines): Verbatim 10-definition bridge to `google-deepmind/formal-papers-2026` (`21` verified theorems).
