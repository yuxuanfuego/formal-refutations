<div align="center">

# 🧮 formal-refutations

**Dual-track Lean 4 formal paper verification, counterexample falsification, and compliance auditing.**

[![CI](https://github.com/yuxuanfuego/formal-refutations/actions/workflows/ci.yml/badge.svg)](https://github.com/yuxuanfuego/formal-refutations/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-141414?style=flat-square)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-FF4D00?style=flat-square)](templates/lean4-mathlib/lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-Pure-141414?style=flat-square)](templates/lean4-mathlib/lakefile.toml)
[![Python](https://img.shields.io/badge/Python-3.10%2B-141414?style=flat-square)](pyproject.toml)
[![Refutations](https://img.shields.io/badge/Refutations-9%20Open%20Conjectures%20%2B%203%20Boundaries-FF4D00?style=flat-square)](papers/formal_papers_2026/open_conjectures/)
[![Upstream PRs](https://img.shields.io/badge/formal--papers--2026-9%20Live%20PRs-141414?style=flat-square)](https://github.com/google-deepmind/formal-papers-2026/pulls/yuxuanfuego)

**[🇬🇧 English](README.md) | [🇨🇳 简体中文](README_ZH.md)**

</div>

<p align="center">
  <img src="assets/architecture.svg" alt="formal-refutations dual-track verification architecture" width="100%" />
</p>

`formal-refutations` verifies research mathematics in pure **Lean 4 + Mathlib** with zero external helper libraries. Formalizing contemporary papers often relies on **unverified upstream premises, open conjectures, or inherited notational conventions** that compile conditionally (`H → B`) without testing the boundary of `H` itself. Our dual-track engine complements formal proving by tracing those upstream assumptions, searching for concrete finite witnesses, and certifying them in the Lean 4 kernel — **surfacing subtle premises and edge cases that warrant human mathematical review, rather than treating automated Lean compilation alone as a final verdict.**

> [!NOTE]
> 🔄 **Continuously Updated**: This project is under active, ongoing development. We continuously audit additional papers from `google-deepmind/formal-papers-2026` and new arXiv preprints, regularly adding new machine-checked counterexamples, pure-Mathlib formalizations, and engine improvements.

---

## 🔥 Key Results: Premise & Open-Conjecture Audits (`formal-papers-2026`)

Building on the open formalizations in `google-deepmind/formal-papers-2026`, we currently host **12 machine-checked counterexample studies** examining unverified upstream conjectures and literal formal premises (all pure Mathlib, `0 sorry`, `0 native_decide`, standard 3 axioms, 15 official linters with `0` issues, and compiler-checked `BridgeCheck.lean` alignment) — and **we will keep adding more**:

- 💥 **9 unproved open conjectures & branch-transition claims across 9 distinct mathematical fields — all 9/9 100% autonomous by MiniMax-M4 (0 hand-written Lean proof lines across `Main.lean` & `BridgeCheck.lean`)** → [`papers/formal_papers_2026/open_conjectures/`](papers/formal_papers_2026/open_conjectures/)
- 🔍 **3 minimum-order witnesses for literal hypothesis/convention boundaries — also 3/3 100% autonomous by MiniMax-M4 (all 12/12 counterexample studies in the repo have 0 hand-written Lean proof lines)** → [`papers/formal_papers_2026/premise_and_errata/`](papers/formal_papers_2026/premise_and_errata/) (`arXiv:2606.16571v2`, `arXiv:2603.05809v1`, `arXiv:2609.06531v1`)
- 🚀 **Upstream contributions**: 9 live [`google-deepmind/formal-papers-2026`](https://github.com/google-deepmind/formal-papers-2026/pulls/yuxuanfuego) PRs ([PR #78](https://github.com/google-deepmind/formal-papers-2026/pull/78), [PR #84](https://github.com/google-deepmind/formal-papers-2026/pull/84), [PR #97](https://github.com/google-deepmind/formal-papers-2026/pull/97)–[#100](https://github.com/google-deepmind/formal-papers-2026/pull/100), [PR #117](https://github.com/google-deepmind/formal-papers-2026/pull/117)–[#119](https://github.com/google-deepmind/formal-papers-2026/pull/119)), plus 6 reference submissions to `RSI-Labs/The-Last-Math-Competition` (`#1354`–`#1359`)

| Paper | Field | Open Claim Tested | Explicit Lean 4 Witness | Automation | Upstream PR |
|---|---|---|---|---|---|
| [`arXiv:2601.10757v1`](papers/formal_papers_2026/open_conjectures/arxiv_2601_10757/) | Number Theory / Linear Algebra | Section 7 SNF Conjecture (`smithNormalFormConjecture`) | Minimal prime $p=23, g=5$ ($h^-(\mathbb{Q}(\zeta_{23}))=3$): $\operatorname{rank}_{\mathbb{F}_3}(T_{23})\le 11 < 12$ (SNF factor $69=3\cdot 23$) | **100% Autonomous** | [PR #119](https://github.com/google-deepmind/formal-papers-2026/pull/119) |
| [`arXiv:2610.33653v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_33653/) | Real Analysis | Conjecture 1.3 (2006/2026: $N = N^*$) | $(a,b)=(\tfrac{17}{8},\tfrac{1}{8})$, $x_i=r_i^{16}$, $r=(10064,10000,9936)$ ($N \le 2 < 3 = N^*$) | **100% Autonomous** | [PR #84](https://github.com/google-deepmind/formal-papers-2026/pull/84) |
| [`arXiv:2602.09073v1`](papers/formal_papers_2026/open_conjectures/arxiv_2602_09073/) | Finite Group Theory | All 3 Section 6 Questions ($4 \mid S$, $4n \mid S$, all-even parity) | $\mathrm{Dic}_{12}$ (`QuaternionGroup 3`), $m=4$: $S=126$ ($4 \nmid 126, 12 \nmid 126$) & $S+D+B=\binom{12}{4}=495$ (odd) | **100% Autonomous** | [PR #99](https://github.com/google-deepmind/formal-papers-2026/pull/99) |
| [`arXiv:2605.01695v1`](papers/formal_papers_2026/open_conjectures/arxiv_2605_01695/) | Dynamical Systems / ODEs | All 3 Open Conjectures (Conj 7.1, Conj 7.2, Q6.2 Lyapunov) | Frozen-$\pi$ dilution ($N=23, \delta=\tfrac{1}{11}, \kappa=1, m=\tfrac{1}{11}$): $v(t) \in [\tfrac{1}{253}, 1]$, $x(t) \to +\infty$, $\kappa_c \le \tfrac{1}{11} < 1$ | **100% Autonomous** | [PR #100](https://github.com/google-deepmind/formal-papers-2026/pull/100) |
| [`arXiv:2603.28179v2`](papers/formal_papers_2026/open_conjectures/arxiv_2603_28179/) | Energy Minimization | Even-$k$ symmetric transition ($q_6 \approx 1.1556$) | $k=6, q=\tfrac{29}{25}=1.16$, asymmetric $(0,0,0,\tfrac{3}{4},1,1)$ beats $6+9/e$ (2,048-box `Nat`/`Int` tree cert) | **100% Autonomous** | [PR #98](https://github.com/google-deepmind/formal-papers-2026/pull/98) |
| [`arXiv:2610.11596v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_11596/) | Metric Geometry | Conjecture 4.1 ($\lvert X\rvert \in \{1,2,4\}$) | 64-point XOR metric $d(i,j)=100+(i\oplus j)$ ($\lvert C(X)\rvert=64$, $CG_X=K_{64}$) | **100% Autonomous** | [PR #97](https://github.com/google-deepmind/formal-papers-2026/pull/97) |
| [`arXiv:2610.08599v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_08599/) | Spectral Graph Theory | Conjecture 5.5 ($\mathrm{mult}_{D^Q} \le \nabla$) | 8-vertex threshold $\mathcal{C}$-graph $C(1,\dots,1)$ ($\theta=8$: $\mathrm{mult}\ge 2 > 1=\nabla$) | **100% Autonomous** | [PR #117](https://github.com/google-deepmind/formal-papers-2026/pull/117) |
| [`arXiv:2602.24095v1`](papers/formal_papers_2026/open_conjectures/arxiv_2602_24095/) | Tropical Geometry | Question 4.1 ($\varepsilon$-thickening convexity) | Universal 2-point `Fin 4` family $T=\{0, H+\tfrac{\varepsilon}{2}e_{02}\}$ refuting Parts 1 & 2 $\forall \varepsilon \in (0,1)$ | **100% Autonomous** | [PR #118](https://github.com/google-deepmind/formal-papers-2026/pull/118) |
| [`arXiv:2601.10757v1`](papers/formal_papers_2026/open_conjectures/arxiv_2601_10757/) | Number Theory / Linear Algebra | 2 modules · 456 lines · 17 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: minimal counterexample prime $p=23, g=5$ (driven by $h^-(\mathbb{Q}(\zeta_{23}))=3$, invariant factor $69$) proved via explicit 11-vector $\mathbb{F}_3$-kernel certificate ($\operatorname{rank}_{\mathbb{F}_3}(T_{23})\le 11 < 12$) + verbatim pure-Mathlib `BridgeCheck` refuting `smithNormalFormConjecture` |
| [`arXiv:2601.19775v1`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/) | Combinatorics | Section 4 conjecture (`LargeMinFortMarginalObsConjecture`) | 28-vertex connected `G28` ($\underline{f}=4, \gamma_P=3, \mathrm{maxObs}=[0,19,22,28], \mathrm{MObs}(2)=3<4$) | **100% Autonomous** | [PR #78](https://github.com/google-deepmind/formal-papers-2026/pull/78) |

> [!IMPORTANT]
> 💡 **Scope & Human-in-the-Loop**: Each counterexample tests the **literal formalized statement and its unverified upstream assumptions**, not the broader value of a manuscript. Finite witnesses typically point to an unverified open conjecture, an unstated side condition, or a definitional convention mismatch — precisely the kind of upstream detail that merits **human mathematical review** rather than a purely automated machine judgment.

Below we spotlight two representative case studies (**`arXiv:2610.33653v1`** and **`arXiv:2601.19775v1`**). All 19 verified projects (12 counterexample studies + 7 pure-Mathlib forward formalizations) are cataloged in [Verified Benchmarks](#-verified-benchmarks).

### 🎯 Spotlight 1: `arXiv:2610.33653v1` (2006/2026 Arrangement Conjecture — 100% Autonomous · [PR #84](https://github.com/google-deepmind/formal-papers-2026/pull/84))

In *A new arrangement inequality (revised and extended version)* ([`arXiv:2610.33653v1`](https://arxiv.org/abs/2610.33653v1), extending a 2006 paper), Mohammad Javaheri conjectures (Conjecture 1.3) that the cyclic inequality threshold $N(a,b)$ always equals the second-variation spectral bound $N^*(a,b)$ for all $a,b \ge 0$ with $a+b \ne 1$. In `google-deepmind/formal-papers-2026`, `ArrangementConjecture` is formalized across 14,227 lines as an unproved open predicate.

Fed only the raw arXiv LaTeX source (zero access to `formal-papers-2026`), **MiniMax-M4** autonomously discovered and proved in pure Mathlib ([`papers/formal_papers_2026/open_conjectures/arxiv_2610_33653/`](papers/formal_papers_2026/open_conjectures/arxiv_2610_33653/), 2 modules · 565 lines · **0 hand-written Lean lines**):
- At $(a, b) = (17/8, 1/8)$ ($c = 13/8$), the spectral quotient $(a+b-1)^2/(8ab) = 25/34 \in (1/2, 3/4]$ forces $N^*(17/8, 1/8) = 3$ (the constant vector is a strict local maximum).
- Yet the strictly positive integer sixteenth-power tuple $x_i = r_i^{16}$ with $(r_1, r_2, r_3) = (10064, 10000, 9936)$ reduces all real powers to exact natural numbers ($x_i^a = r_i^{34}$, $x_i^b = r_i^2$, $x_i^c = r_i^{26}$) and violates the $n = 3$ inequality ($\mathrm{LHS}/\mathrm{RHS} \approx 1.00002315 > 1$), proving $N(17/8, 1/8) \le 2 < 3 = N^*(17/8, 1/8)$ and `¬ ArrangementConjecture` — verified verbatim against all 8 upstream definitions and submitted as [PR #84](https://github.com/google-deepmind/formal-papers-2026/pull/84).

### 🎯 Spotlight 2: `arXiv:2601.19775v1` (`G28` — 100% Autonomous · Companion [PR #78](https://github.com/google-deepmind/formal-papers-2026/pull/78))

In Section 4 of Bjorkman, English & Koch (*Cost-Benefit Analysis for PMU Placement in Power Grids*, [`arXiv:2601.19775v1`](https://arxiv.org/abs/2601.19775v1)), the authors conjecture a marginal observation lower bound ($\mathrm{MObs}(G; i) \ge 4$ for $1 \le i \le \gamma_P(G)$) for graphs with $\underline{f}(G) \ge 4$ and derive conditional $\beta$-best bounds. In `google-deepmind/formal-papers-2026` (`arxiv/2601.19775`), that conjecture is assumed as an unproved hypothesis `LargeMinFortMarginalObsConjecture` to prove two conditional theorems.

Fed only the raw arXiv PDF (zero access to `formal-papers-2026`), **MiniMax-M4** blindly discovered a **28-vertex, 42-edge connected simple graph `G28`** (subdivided $K_{3,3}$ with hub `0` and six length-3 parallel arcs) and autonomously proved the entire refutation and verbatim bridge in [`papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/) (2 modules · 2,108 lines · **0 hand-written Lean lines**, `0 sorry`, `0 native_decide`, standard 3 axioms, 15 official linters with `0` issues):

- 💥 **Autonomous counterexample to the unverified premise** (`premise1_counterexample`): `G28` satisfies $\underline{f}(G_{28}) = 4$ (rectangle fort `{13, 14, 16, 17}` + exhaustive `Nat`-bitmask proof of zero forts of size $\le 3$) and $\gamma_P(G_{28}) = 3$ with $\mathrm{maxObs} = [0, 19, 22, 28]$, giving strictly interior $\mathrm{MObs}(G_{28}; 2) = 3 < 4$.
- 🌉 **Autonomous verbatim alignment with `formal-papers-2026`** ([`BridgeCheck.lean`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/Paper/BridgeCheck.lean)): mirrors all 13 upstream `PaperLib` & `arxiv/2601.19775` definitions verbatim and proves `google_large_min_fort_marginal_obs_conjecture_false : ¬ GoogleVerbatim.LargeMinFortMarginalObsConjecture`, establishing in Lean 4's kernel that both conditional Section 4 theorems carry a `False` hypothesis. *(Upstream [PR #78](https://github.com/google-deepmind/formal-papers-2026/pull/78) also contributes our companion 24-vertex `G24` witness with $\underline{f}=6$ and an explicit $\beta = 1/5$ cost witness.)*

| Aspect | `formal-papers-2026` (`arxiv/2601.19775`) | `formal-refutations` ([`papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/)) |
|---|---|---|
| Section 4 conjecture | Stated as conditional hypothesis `hconj` | **100% autonomous 28-vertex witness `G28`** proving `¬ LargeMinFortMarginalObsConjecture` |
| Verbatim bridge | Conditional theorems (`hconj → ...`) | **13-definition verbatim `BridgeCheck.lean`** proving `hconj` is `False` in the kernel |
| Footprint & dependencies | 42 files · 24,504 lines (`PaperLib` + `TauCeti`) | **2 modules · 2,108 lines pure Mathlib** (0 hand-written lines) |
| Kernel & linter audit | `0 sorry`, standard axioms | `0 sorry`, `0 native_decide`, 36 decls `KernelCheck=OK`, 15 linters `0` issues |

🧪 Verify locally:

```bash
cd papers/formal_papers_2026/open_conjectures/arxiv_2601_19775 && lake exe cache get && lake build
cd ../../../.. && python scripts/audit_lean.py papers/formal_papers_2026/open_conjectures/arxiv_2601_19775
```

---

## 🛡️ 5-Layer Audit Gate

Every Lean 4 artifact passes [`scripts/audit_lean.py`](scripts/audit_lean.py) and GitHub Actions CI:

1. 🚫 **Static Source Policy** — blocks `sorry`, `admit`, `native_decide`, `bv_decide`, custom `axiom`, `set_option` relaxations, `import all`, `@[csimp|extern|init]`, `opaque`, `partial`, Trojan bidi chars, and stray `#check`.
2. ⚙️ **Strict Compilation** — full `lake build` plus direct compile under `-DwarningAsError=true`.
3. 🔬 **KernelCheck & Non-Vacuity** — Lean 4 kernel reflection (`Lean.collectAxioms`) restricts declarations to `{propext, Classical.choice, Quot.sound}`, walks proof terms to reject 32 totalization junk-value lemmas (e.g., `Nat.div_zero`, `Nat.sub_self`), and records non-vacuity witnesses.
4. 🧹 **Official Linter** — 15 `Batteries.Tactic.Lint` (`runLinter`) checks with `0` issues required.
5. 🔄 **Blind Back-Translation** — strips comments, docstrings, and proof bodies before translating Lean statements back to natural language to detect specification drift.

---

## 🚀 Quickstart

🧰 **Prerequisites**: Python `3.10+` and [`elan`](https://github.com/leanprover/elan) (optional: `poppler-utils` for PDF ingestion, TeX Live for TLMC LaTeX audits).

```bash
git clone https://github.com/yuxuanfuego/formal-refutations.git
cd formal-refutations

# 1. Install package & dependencies
python3 -m venv .venv && source .venv/bin/activate
pip install -e .

# 2. Fetch prebuilt Mathlib cache once (avoids compiling Mathlib from scratch)
cd templates/lean4-mathlib && lake exe cache get && cd ../..

# 3. Verify offline metadata, audit a paper, and run the test suite
python scripts/validate_formalization_yaml.py --all
python scripts/audit_lean.py papers/formal_papers_2026/verified/arxiv_2602_13663
python -m unittest discover -s tests -v
```

🔑 To run automated proving or counterexample search, configure any **OpenAI-compatible** endpoint (OpenAI, Gemini, Anthropic, MiniMax, DeepSeek, local vLLM, etc.):

```bash
cp .env.example .env
# Set LLM_BASE_URL, LLM_API_KEY, LLM_MODEL
```

---

## ⚡ Usage

```bash
# Dual-track paper verification (scan unproved premises -> hunt counterexamples -> prove or refute)
python -m pipeline paper --paper-id arxiv_2612_16887 --arxiv 2612.16887 --max-explore-rounds 4

# Fast premise triage only (screen papers for false conjectures / unproved hypotheses)
python -m pipeline paper --paper-id screen_2601_19775 --arxiv 2601.19775 --triage-only

# Multi-file modular proving (Defs.lean -> Lemmas.lean -> Main.lean with incremental .olean cache)
python -m pipeline paper --paper-id my_paper --arxiv 2606.10331 --layout modular

# Resume from checkpoint or run audit-only on a local manuscript
python -m pipeline paper --paper-id my_paper --input /path/to/paper.tex --resume

# Post-hoc automated BridgeCheck against upstream Lean 4 definitions (per-theorem staged repair)
python -m pipeline bridge --project papers/formal_papers_2026/open_conjectures/arxiv_2602_24095 --google-file /path/to/Upstream.lean

# TLMC 8-gate compliance audit & automated solver
python -m pipeline tlmc verify --all --skip-build
python -m pipeline tlmc solve --conjecture-id 00000009493 --github-id <your_github_username> --check-remote
```

---

## 📊 Verified Benchmarks

🔄 *This catalog is continuously updated as new papers are audited.* Every project below passes `scripts/audit_lean.py` (`KernelCheck=OK`, `0 sorry`, standard 3 axioms, 15 official linters `0` issues) and `scripts/validate_formalization_yaml.py --all`. Full provenance is logged in each project's `formalization.yaml`.

### 🧭 1. Benchmarks Against Google `formal-papers-2026` (`papers/formal_papers_2026/` — 16 Papers)

#### 💥 Unproved Open Conjectures (`papers/formal_papers_2026/open_conjectures/` — 9 Papers)

Open conjectures recorded as explicit conditional hypotheses in `google-deepmind/formal-papers-2026`, where our dual-track search produced concrete finite witnesses with verbatim compiler-checked `BridgeCheck` alignment for human review:

| Paper | Area | Scope (Pure Mathlib) | Witness Highlight |
|---|---|---|---|
| [`arXiv:2601.19775v1`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/) | Combinatorics | 2 modules · 2,108 lines · 36 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: blindly discovered 28-vertex witness `G28` ($\underline{f}=4, \gamma_P=3, \mathrm{maxObs}=[0,19,22,28], \mathrm{MObs}(2)=3<4$) + 13-def verbatim `BridgeCheck` proving `¬ LargeMinFortMarginalObsConjecture` |
| [`arXiv:2602.09073v1`](papers/formal_papers_2026/open_conjectures/arxiv_2602_09073/) | Finite Group Theory / Additive Combinatorics | 2 modules · 586 lines · 28 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: exact $\mathrm{Dic}_{12}$ four-subset count $S_{\mathrm{Dic}_{12}}(4) = 126$ and partition $S + D + B = \binom{12}{4} = 495$ (odd) simultaneously refuting all 3 Section 6 open questions (`DivisibilityByFourQuestion`, `DivisibilityByFourMulQuestion`, `ParityOfCountsQuestion`) + verbatim 9-def `QuaternionGroup 3` `BridgeCheck` |
| [`arXiv:2602.24095v1`](papers/formal_papers_2026/open_conjectures/arxiv_2602_24095/) | Tropical Geometry / Phylogenetics | 3 modules · 1,989 lines · 53 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: shift non-invariance of raw $\varepsilon$-ultrametrics + universal 2-point `Fin 4` witness refuting both Parts 1 & 2 of `EpsBergmanThickeningQuestion` for all $\varepsilon \in (0, 1)$ + positive $|X| \le 2$ theorem |
| [`arXiv:2603.28179v2`](papers/formal_papers_2026/open_conjectures/arxiv_2603_28179/) | Numerical Analysis / Energy Minimization | 2 modules · 1,435 lines · 32 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: asymmetric 6-point witness $(0, 0, 0, 3/4, 1, 1)$ at $q = 29/25$ beating $6 + 9/e$ while `evenBranchDiff 3 (29/25) = 0` (2,048-box binary-tree pure-kernel `Nat`/`Int` interval certificate via 6-sublemma decomposition) + 10-def verbatim `BridgeCheck` proving `(29/25) ∉ endpointOptimalExponents 6` |
| [`arXiv:2605.01695v1`](papers/formal_papers_2026/open_conjectures/arxiv_2605_01695/) | Dynamical Systems / Nonlinear ODEs | 2 modules · 2,091 lines · 40 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: pure-Mathlib global Lipschitz ODE existence built from scratch via depth-2 recursive decomposition + frozen-$\pi$ dilution witness ($N=23, \delta=1/11, \kappa=1, m=1/11$) simultaneously refuting all 3 upstream conjectures (`UniformPathwiseSyncConjecture`, `LargeInertiaGlobalSyncConjecture`, `RefinedLyapunovConjecture`) + verbatim 9-def `BridgeCheck` |
| [`arXiv:2610.08599v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_08599/) | Spectral Graph Theory | 2 modules · 1,159 lines · 48 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: 8-vertex threshold $\mathcal{C}$-graph witness `C(1,...,1)` refuting Conjecture 5.5 (`ConjDQDilworth`) + 14/14 autonomous `Main.lean` & verbatim Google/PaperLib `BridgeCheck` |
| [`arXiv:2610.11596v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_11596/) | Metric Geometry / Graph Theory | 2 modules · 581 lines · 33 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: order-64 XOR metric witness $D(i, j) = 100 + (i \oplus j)$ refuting Conjecture 4.1 (`CompleteSelfCentralConjecture`) + verbatim 6-definition `BridgeCheck` constructing a Mathlib `MetricSpace (Fin 64)` |
| [`arXiv:2610.33653v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_33653/) | Real Analysis / Inequalities | 2 modules · 565 lines · 22 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: exact positive integer witness $x_i = r_i^{16}$, $r = (10064, 10000, 9936)$ at $(a, b) = (17/8, 1/8)$ proving $N(17/8, 1/8) \ne 3 = N^*(17/8, 1/8)$ and refuting Conjecture 1.3 (`ArrangementConjecture`) + verbatim 8-definition `BridgeCheck` |

#### 🔍 Literal Premise & Convention Boundary Witnesses (`papers/formal_papers_2026/premise_and_errata/` — 3 Papers)

Finite witnesses surfacing literal hypothesis or notational convention boundaries worth human inspection, sharpened to minimum possible order:

| Paper | Area | Scope (Pure Mathlib) | Highlight |
|---|---|---|---|
| [`arXiv:2606.16571v2`](papers/formal_papers_2026/premise_and_errata/arxiv_2606_16571/) | Digraph Theory | 2 modules · 374 lines · 31 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: 5-vertex witness for the literal `sink-free` formulation of Conjecture 1.1 (sharpening the 7-vertex witness) + verbatim `PaperLib` `BridgeCheck` |
| [`arXiv:2603.05809v1`](papers/formal_papers_2026/premise_and_errata/arxiv_2603_05809/) | Number Theory | 2 modules · 388 lines · 24 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: explicit $n = 4$ ($P_4(2) = 49 = 7^2$) witness for the omitted odd-index parity hypothesis in Section 2.1 & Proposition 2.1 + universal `seqP_two_nat_eq_P` bridge |
| [`arXiv:2609.06531v1`](papers/formal_papers_2026/premise_and_errata/arxiv_2609_06531/) | Additive Combinatorics | 2 modules · 806 lines · 30 decls | **100% MiniMax-M4 autonomous end-to-end (incl. `BridgeCheck`)**: strictly minimal 2-point support witness ($|E| = 2 < 3$, sharpening the 3-point witness) for the literal Conjecture 4.1 equality clause across all orders $k$ + 11-def verbatim `BridgeCheck` |

#### ✅ Verified Forward Formalizations (`papers/formal_papers_2026/verified/` — 4 Papers, Pure Mathlib)

| Paper | Area | Scope (Pure Mathlib) | Highlight |
|---|---|---|---|
| [`arXiv:2602.13663v2`](papers/formal_papers_2026/verified/arxiv_2602_13663/) | Set / Graph Theory | 1 file · 206 lines · 10 decls | **100% zero-assist autonomous (9/9)**; <1/4 code size of `formal-papers-2026` (8.4 vs 36.7 KB) |
| [`arXiv:2606.10331v4`](papers/formal_papers_2026/verified/arxiv_2606_10331/) | Number Theory | 3 files · 1,864 lines · 63 decls | Full 166 Appendix A solutions + **20 compiler-checked `BridgeCheck` theorems** |
| [`arXiv:2601.12599v1`](papers/formal_papers_2026/verified/arxiv_2601_12599/) | Ring Theory | 1 file · 2,003 lines · 19 decls | Elementary ring commutativity (`n ∈ {2,3,4,5,7}`, `2^i+2^j`, Herstein `n=2,4,8`) |
| [`arXiv:2609.14610v1`](papers/formal_papers_2026/verified/arxiv_2609_14610/) | Statistics | 1 file · 2,470 lines · 22 decls | Both directions of $S_d^F = P_d \iff d \le 5$ from first principles |

### 📚 2. Standalone Forward Formalizations (`papers/standalone/` — 3 Independent Papers Not in `formal-papers-2026`)

| Paper | Area | Scope (Pure Mathlib) | Highlight |
|---|---|---|---|
| [`arXiv:2610.30174v1`](papers/standalone/arxiv_2610_30174/) | Graph Theory | 1 file · 845 lines · 18 decls | Potential-function proof of additive chromatic number $\eta(G) \le \Delta(G)+1$ |
| [`arXiv:2612.05052v1`](papers/standalone/arxiv_2612_05052/) | Functional Analysis | 1 file · 1,275 lines · 13 decls | Real Hilbert space Friedrichs angle duality $c(M,N)=c(M^\perp,N^\perp)$ |
| [`arXiv:2612.16887v1`](papers/standalone/arxiv_2612_16887/) | Combinatorics | 1 file · 9 decls | End-to-end automated Eventown theorem formalization |

<details>
<summary><strong>🏆 TLMC Reference Submissions (<code>solutions/</code> — 6 PRs, 48/48 Compliance Gates Passing)</strong></summary>

| Conjecture ID | Verdict | Result | Upstream PR |
|---|---|---|---|
| `00000007716` | ❌ **Disproved** | $2\mathbb{Z}^n$-periodic dyadic $\{1, 1/2\}$-cube tiling beating upper bound for all $n \ge 2$ | [PR #1354](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1354) |
| `00000008664` | ❌ **Disproved** | Arnold cat map semidirect product $\mathbb{Z}^2 \rtimes_\phi \mathbb{Z}$ (non-virtually nilpotent) | [PR #1355](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1355) |
| `00000003959` | ❌ **Disproved** | From-scratch formalization of Erdős (1959) high-girth unbounded chromatic number | [PR #1356](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1356) |
| `00000009494` | ✅ **Proven** | Schwartz–Zippel lemma over arbitrary integral domains + tightness | [PR #1357](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1357) |
| `00000009491` | ✅ **Proven** | From-scratch Alon Combinatorial Nullstellensatz (Theorems 1.1 & 1.2) | [PR #1358](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1358) |
| `00000009493` | ✅ **Proven** | From-scratch DeMillo–Lipton polynomial zero-set bound (fully automated) | [PR #1359](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1359) |

</details>

---

## 📂 Repository Structure

```text
formal-refutations/
├── assets/          # Architecture schematics
├── pipeline/        # Dual-track counterexample explorer, modular prover & TLMC CLI
├── scripts/         # KernelCheck / linter auditor, schema validator, scaffolder & Google target filter
├── papers/
│   ├── formal_papers_2026/
│   │   ├── open_conjectures/    # Counterexample witnesses for open conjectures stated as conditional hypotheses
│   │   ├── premise_and_errata/  # Minimum-order witnesses for literal premise/convention boundaries
│   │   └── verified/            # Pure-Mathlib forward formalizations benchmarked against formal-papers-2026
│   └── standalone/              # Independent pure-Mathlib forward paper formalizations
├── solutions/       # Verified TLMC reference submission packages
├── templates/       # Shared Lean 4.36 + Mathlib & TLMC submission templates
└── tests/           # 90 unit and real Lean 4 integration tests
```

---

## 🌟 Contributors

`formal-refutations` is developed through collaboration between academic and industry researchers, aiming to build open, verifiable, and practically useful infrastructure for formal mathematics and reasoning.

### 🏆 Core Team

- 🧑‍💻 **Yuxuan Fu** ([Homepage](https://yuxuanfuego.github.io/) · [GitHub](https://github.com/yuxuanfuego) · [WeChat](assets/wechat_yuxuan.jpg)) – Project Lead  
  *AI researcher based in Shanghai focusing on AI agents, reinforcement learning, and formal mathematical verification.*

  <details>
  <summary>💬 WeChat QR Code (click to scan)</summary>
  <p><img src="assets/wechat_yuxuan.jpg" alt="Yuxuan Fu WeChat QR Code" width="180" /></p>
  </details>

- 🧑‍🔬 **Xiaoyu Tan** ([Google Scholar](https://scholar.google.com/citations?user=ftq5rBYAAAAJ&hl=en) · [GitHub](https://github.com/WilliamBUG)) – Research Advisor  
  *AI researcher at MiniMax specializing in large language models, post-training, and agentic reinforcement learning.*

---

## 🙏 Acknowledgments

✨ This project is supported by **MiniMax** via the **[MiniMax Fellow](https://platform.minimax.cn/activity/minimax-fellow-cn)** program.

---

## 🤝 Contributing & License

Contributions are welcome — see [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`AGENTS.md`](AGENTS.md).

📜 Code, tooling, templates, and tests are licensed under the **Apache License 2.0** ([`LICENSE`](LICENSE)). Individual paper formalizations under `papers/` retain attribution and license metadata from their source manuscripts (e.g., CC-BY-4.0, recorded in each `formalization.yaml`).
