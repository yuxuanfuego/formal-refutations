<div align="center">

# 🧮 formal-refutations

**基于 Lean 4 的双轨数学论文形式化验证、反例证伪与内核级合规审计引擎。**

[![CI](https://github.com/yuxuanfuego/formal-refutations/actions/workflows/ci.yml/badge.svg)](https://github.com/yuxuanfuego/formal-refutations/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-141414?style=flat-square)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-FF4D00?style=flat-square)](templates/lean4-mathlib/lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-Pure-141414?style=flat-square)](templates/lean4-mathlib/lakefile.toml)
[![Python](https://img.shields.io/badge/Python-3.10%2B-141414?style=flat-square)](pyproject.toml)
[![Refutations](https://img.shields.io/badge/Refutations-9%20Open%20Conjectures%20%2B%203%20Boundaries-FF4D00?style=flat-square)](papers/formal_papers_2026/open_conjectures/)
[![Upstream PRs](https://img.shields.io/badge/formal--papers--2026-8%20Live%20PRs-141414?style=flat-square)](https://github.com/google-deepmind/formal-papers-2026/pulls/yuxuanfuego)

**[🇬🇧 English](README.md) | [🇨🇳 简体中文](README_ZH.md)**

</div>

<p align="center">
  <img src="assets/architecture.svg" alt="formal-refutations dual-track verification architecture" width="100%" />
</p>

`formal-refutations` 在纯 **Lean 4 + Mathlib** 环境下对科研论文进行形式化验证与前提溯源（零外置辅助库）。前沿论文的形式化常常依赖**尚未证实的上游前置假设、开放猜想或文献沿用的记号约定**，这类条件定理（`H → B`）即便编译通过也并未检验前件 `H` 本身的边界。本引擎在正向证明之外引入双轨反例探索，对前置假设与边界条件做溯源检验，并将命中的有限见证转化为内核级机器证明——**帮助定位值得数学家人工复核的源头前提与边界情形，而不是仅靠计算机或 Lean 编译结果下最终定论。**

> [!NOTE]
> 🔄 **持续更新中**：本项目正在持续迭代与扩展中——我们将不断审计更多 `google-deepmind/formal-papers-2026` 与最新 arXiv 数学论文，持续补充新的机器验证反例、纯 Mathlib 正向形式化与双轨引擎升级。

---

## 🔥 核心成果：基于 `formal-papers-2026` 的前置假设与开放猜想溯源检验

基于 `google-deepmind/formal-papers-2026` 公开的形式化基准，目前仓库已收录 **11 篇围绕未证开放猜想与字面形式化前提的机器验证反例研究**（全部纯 Mathlib、`0 sorry`、`0 native_decide`、仅标准三公理、15 项官方 Linter 0 问题，并附带编译器级逐字 `BridgeCheck.lean` 对齐证明），且**仍在持续扩充中**：

- 💥 **8 篇横跨 8 大数学领域的未证开放猜想与相变分支反例——全部 8/8 由 MiniMax-M4 100% 全自动完成（`Main.lean` 与 `BridgeCheck.lean` 均 0 行手写 Lean 证明）** → [`papers/formal_papers_2026/open_conjectures/`](papers/formal_papers_2026/open_conjectures/)
- 🔍 **3 篇收紧至最小阶的字面前提与记号约定边界见证——同样 3/3 由 MiniMax-M4 100% 全自动完成（全仓库 11/11 反例研究均 0 行手写 Lean 证明）** → [`papers/formal_papers_2026/premise_and_errata/`](papers/formal_papers_2026/premise_and_errata/)（`arXiv:2606.16571v2`、`arXiv:2603.05809v1`、`arXiv:2609.06531v1`）
- 🚀 **上游社区贡献**：8 个已提交且 CI 全绿的 [`google-deepmind/formal-papers-2026`](https://github.com/google-deepmind/formal-papers-2026/pulls/yuxuanfuego) 上游 PR（[PR #78](https://github.com/google-deepmind/formal-papers-2026/pull/78)、[PR #84](https://github.com/google-deepmind/formal-papers-2026/pull/84)、[PR #97](https://github.com/google-deepmind/formal-papers-2026/pull/97)–[#100](https://github.com/google-deepmind/formal-papers-2026/pull/100)、[PR #117](https://github.com/google-deepmind/formal-papers-2026/pull/117)、[PR #118](https://github.com/google-deepmind/formal-papers-2026/pull/118)），以及向 `RSI-Labs/The-Last-Math-Competition` 提交的 6 个参考 PR（`#1354`–`#1359`）

| 论文 | 数学领域 | 检验的开放命题 | 显式 Lean 4 反例见证 | 自动化程度 | 上游 PR |
|---|---|---|---|---|---|
| [`arXiv:2610.33653v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_33653/) | 实分析 / 不等式 | Conjecture 1.3（2006/2026：$N = N^*$） | $(a,b)=(\tfrac{17}{8},\tfrac{1}{8})$，$x_i=r_i^{16}$，$r=(10064,10000,9936)$（$N \le 2 < 3 = N^*$） | **100% 全自动** | [PR #84](https://github.com/google-deepmind/formal-papers-2026/pull/84) |
| [`arXiv:2602.09073v1`](papers/formal_papers_2026/open_conjectures/arxiv_2602_09073/) | 有限群论 / 加性组合 | Section 6 全部 3 条有限开放问题（$4 \mid S$、$4n \mid S$、全偶奇偶性） | $\mathrm{Dic}_{12}$（`QuaternionGroup 3`），$m=4$：$S=126$（$4 \nmid 126, 12 \nmid 126$）且 $S+D+B=\binom{12}{4}=495$（奇数） | **100% 全自动** | 独立入库 + 逐字桥接 |
| [`arXiv:2605.01695v1`](papers/formal_papers_2026/open_conjectures/arxiv_2605_01695/) | 动力系统 / 非线性 ODE | 全部 3 条开放猜想（Conj 7.1、Conj 7.2、Q6.2 Lyapunov） | 冻结 $\pi$-振子稀释族（$N=23, \delta=\tfrac{1}{11}, \kappa=1, m=\tfrac{1}{11}$）：$v(t) \in [\tfrac{1}{253}, 1]$、$x(t) \to +\infty$、$\kappa_c \le \tfrac{1}{11} < 1$ | **100% 全自动** | 独立入库 + 逐字桥接 |
| [`arXiv:2603.28179v2`](papers/formal_papers_2026/open_conjectures/arxiv_2603_28179/) | 能量最小化相变 | 偶 $k$ 对称分支阈值（$q_6 \approx 1.1556$） | $k=6, q=\tfrac{29}{25}=1.16$，非对称 $(0,0,0,\tfrac{3}{4},1,1)$ 击穿 $6+9/e$（2,048 盒 `Nat`/`Int` 二叉树证书） | **100% 全自动** | 独立入库 + 逐字桥接 |
| [`arXiv:2610.11596v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_11596/) | 度量几何 | Conjecture 4.1（$\lvert X\rvert \in \{1,2,4\}$） | 64 点 XOR 度量 $d(i,j)=100+(i\oplus j)$（$\lvert C(X)\rvert=64, CG_X=K_{64}$） | **100% 全自动** | 独立入库 + 逐字桥接 |
| [`arXiv:2610.08599v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_08599/) | 谱图论 | Conjecture 5.5（$\mathrm{mult}_{D^Q} \le \nabla$） | 8 顶点阈值 $\mathcal{C}$-图 $C(1,\dots,1)$（$\theta=8$：$\mathrm{mult}\ge 2 > 1=\nabla$） | **100% 全自动** | 独立入库 + 逐字桥接 |
| [`arXiv:2602.24095v1`](papers/formal_papers_2026/open_conjectures/arxiv_2602_24095/) | 热带几何 | Question 4.1（$\varepsilon$-加厚凸性） | 通用双点 `Fin 4` 族 $T=\{0, H+\tfrac{\varepsilon}{2}e_{02}\}$ 对全 $\varepsilon\in(0,1)$ 否定 Part 1 & 2 | **100% 全自动** | 独立入库 + 逐字桥接 |
| [`arXiv:2601.19775v1`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/) | 组合图论 | Section 4 猜想（`LargeMinFortMarginalObsConjecture`） | 28 顶点连通图 `G28`（$\underline{f}=4, \gamma_P=3, \mathrm{maxObs}=[0,19,22,28], \mathrm{MObs}(2)=3<4$） | **100% 全自动** | [PR #78](https://github.com/google-deepmind/formal-papers-2026/pull/78) |

> [!IMPORTANT]
> 💡 **定位说明与人机协同**：机器验证反例检验的是**字面形式化陈述及其尚未证实的上游前置假设**，并非对原论文整体工作的否定。有限反例往往指向某个尚未证明的开放猜想、隐含附加条件或沿用记号约定的边界差异——这些源头环节**更值得数学家人工复核与界定**，而不是仅交由计算机或 Lean 自动下结论。

下面重点展示两篇代表案例（**`arXiv:2610.33653v1`** 与 **`arXiv:2601.19775v1`**）；全部 18 个已验证工程（11 篇反例研究 + 7 篇纯 Mathlib 正向形式化）请见下方 [已验证基准库](#-已验证基准库)。

### 🎯 精选案例 1：`arXiv:2610.33653v1`（悬置 20 年的排列不等式猜想 — 100% 全自动 · [PR #84](https://github.com/google-deepmind/formal-papers-2026/pull/84)）

在 Mohammad Javaheri 2006 年原论文的 2026 修订扩展版 *A new arrangement inequality*（[`arXiv:2610.33653v1`](https://arxiv.org/abs/2610.33653v1)）中，Conjecture 1.3 猜想循环不等式阈值 $N(a,b)$ 对所有 $a,b \ge 0$、$a+b \ne 1$ 恒等于二阶变分谱上界 $N^*(a,b)$。`google-deepmind/formal-papers-2026` 用 14,227 行形式化了全篇已证定理，将该猜想留为未证谓词 `ArrangementConjecture`。

仅输入原始 arXiv LaTeX 源码（零接触 Google 仓库），**MiniMax-M4** 全自动完成发现、纯 Mathlib 证伪与逐字桥接（[`papers/formal_papers_2026/open_conjectures/arxiv_2610_33653/`](papers/formal_papers_2026/open_conjectures/arxiv_2610_33653/)，2 模块 · 565 行 · **0 行手写 Lean 证明**）：
- 在 $(a, b) = (17/8, 1/8)$（$c = 13/8$）处，谱商 $(a+b-1)^2/(8ab) = 25/34 \in (1/2, 3/4]$，故 $N^*(17/8, 1/8) = 3$（常向量是严格局部极大值）。
- 但取严格正整数 16 次幂元组 $x_i = r_i^{16}$、$(r_1, r_2, r_3) = (10064, 10000, 9936)$，所有实数幂精确化为自然数幂（$x_i^a = r_i^{34}$、$x_i^b = r_i^2$、$x_i^c = r_i^{26}$），严格打破 $n = 3$ 不等式（$\mathrm{LHS}/\mathrm{RHS} \approx 1.00002315 > 1$），从而机器证死 $N(17/8, 1/8) \le 2 < 3 = N^*(17/8, 1/8)$ 与 `¬ ArrangementConjecture`——并与上游全部 8 条定义逐字对齐，已提交为 [PR #84](https://github.com/google-deepmind/formal-papers-2026/pull/84)。

### 🎯 精选案例 2：`arXiv:2601.19775v1`（`G28` — 100% 全自动 · 配套 [PR #78](https://github.com/google-deepmind/formal-papers-2026/pull/78)）

在 Bjorkman–English–Koch 论文 *Cost-Benefit Analysis for PMU Placement in Power Grids*（[`arXiv:2601.19775v1`](https://arxiv.org/abs/2601.19775v1)）Section 4 中，作者对 $\underline{f}(G) \ge 4$ 的图提出边际观测下界猜想（对 $1 \le i \le \gamma_P(G)$ 恒有 $\mathrm{MObs}(G; i) \ge 4$）并由此推导条件 $\beta$-最优阈值。`google-deepmind/formal-papers-2026`（`arxiv/2601.19775`）将该猜想声明为未证明假设 `LargeMinFortMarginalObsConjecture`，在其下条件证明了两条定理。

仅输入原始 arXiv PDF（零接触 Google 仓库），**MiniMax-M4** 盲测自主构造出 **28 顶点、42 条边的连通简单图 `G28`**（细分 $K_{3,3}$ 加枢纽 `0` 与 6 条长为 3 的并行弧），并在 [`papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/) 中 100% 全自动完成主证伪与逐字桥接（2 模块 · 2,108 行 · **0 行手写 Lean 证明**，`0 sorry`、`0 native_decide`、标准三公理、15 项官方 Linter 0 问题）：

- 💥 **全自动盲测未证前置猜想反例**（`premise1_counterexample`）：`G28` 满足 $\underline{f}(G_{28}) = 4$（显式矩形堡垒 `{13, 14, 16, 17}` + 纯内核 `Nat` 位掩码穷举证明无 $\le 3$ 阶堡垒）、$\gamma_P(G_{28}) = 3$，精确观测序列 $\mathrm{maxObs} = [0, 19, 22, 28]$，在严格内部步 $i = 2$ 处给出 $\mathrm{MObs}(G_{28}; 2) = 3 < 4$。
- 🌉 **全自动与上游条件声明逐字对齐**（[`BridgeCheck.lean`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/Paper/BridgeCheck.lean)）：逐字符镜像 `PaperLib` 与 `arxiv/2601.19775` 全部 13 条上游定义，在 Lean 4 内核证死 `google_large_min_fort_marginal_obs_conjecture_false : ¬ GoogleVerbatim.LargeMinFortMarginalObsConjecture`，确认两条条件 Section 4 定理的前置假设为 `False`。*（上游 [PR #78](https://github.com/google-deepmind/formal-papers-2026/pull/78) 同步附带了我们早先构造的 $\underline{f}=6$ 配套 24 顶点图 `G24` 及显式 $\beta=1/5$ 代价见证。）*

| 维度 | `formal-papers-2026`（`arxiv/2601.19775`） | `formal-refutations`（[`papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/)） |
|---|---|---|
| Section 4 猜想 | 声明为条件假设 `hconj` | **100% 全自动 28 顶点有限见证 `G28`**，直接证伪 `LargeMinFortMarginalObsConjecture` |
| 逐字上游桥接 | 条件定理（`hconj → ...`） | **13 条上游定义逐字 `BridgeCheck.lean`**，在内核确认 `hconj` 为 `False` |
| 体量与外部依赖 | 42 文件 · 24,504 行（`PaperLib` + `TauCeti`） | **2 模块 · 2,108 行纯 Mathlib**（0 行手写 Lean 证明） |
| 内核与 Linter 审计 | `0 sorry`，标准公理 | `0 sorry`，`0 native_decide`，36 声明 `KernelCheck=OK`，15 项 Linter 0 问题 |

🧪 本地一键复现：

```bash
cd papers/formal_papers_2026/open_conjectures/arxiv_2601_19775 && lake exe cache get && lake build
cd ../../../.. && python scripts/audit_lean.py papers/formal_papers_2026/open_conjectures/arxiv_2601_19775
```

---

## 🛡️ 5 层合规审计门禁

所有 Lean 4 产物均须通过 [`scripts/audit_lean.py`](scripts/audit_lean.py) 与 GitHub Actions CI：

1. 🚫 **静态源码策略** — 拦截 `sorry`、`admit`、`native_decide`、`bv_decide`、自定义 `axiom`、`set_option`、`import all`、`@[csimp|extern|init]`、`opaque`、`partial`、Trojan 控制字符与残留 `#check`。
2. ⚙️ **严格零告警编译** — 全量 `lake build` 及 `-DwarningAsError=true` 校验。
3. 🔬 **内核级 `KernelCheck` 与非空洞性** — 通过 `Lean.collectAxioms` 锁定标准三公理 `{propext, Classical.choice, Quot.sound}`，遍历证明项拦截 32 条全函数垃圾值引理（如 `Nat.div_zero`、`Nat.sub_self`），并检测非空洞性见证。
4. 🧹 **官方 Linter** — 15 项 `Batteries.Tactic.Lint`（`runLinter`）全部 0 问题。
5. 🔄 **无原论文盲测反译** — 剥离注释、文档与证明体后盲译回自然语言并与原论文比对，捕捉偷换命题。

---

## 🚀 快速开始

🧰 **环境要求**：Python `3.10+` 与 [`elan`](https://github.com/leanprover/elan)（可选：PDF 提取需 `poppler-utils`，TLMC LaTeX 门禁需 TeX Live）。

```bash
git clone https://github.com/yuxuanfuego/formal-refutations.git
cd formal-refutations

# 1. 安装依赖
python3 -m venv .venv && source .venv/bin/activate
pip install -e .

# 2. 拉取 Mathlib 预编译缓存（避免从零编译）
cd templates/lean4-mathlib && lake exe cache get && cd ../..

# 3. 运行元数据校验、单篇论文审计与测试套件
python scripts/validate_formalization_yaml.py --all
python scripts/audit_lean.py papers/formal_papers_2026/verified/arxiv_2602_13663
python -m unittest discover -s tests -v
```

🔑 如需运行自动证明或反例探索，配置任意 **OpenAI 兼容** 接口（OpenAI、Gemini、Anthropic、MiniMax、DeepSeek、本地 vLLM 等）：

```bash
cp .env.example .env
# 填写 LLM_BASE_URL、LLM_API_KEY、LLM_MODEL
```

---

## ⚡ 常用命令

```bash
# 正反双轨论文验证（扫描未证前提 -> 搜反例 -> 证明或自动翻转证伪）
python -m pipeline paper --paper-id arxiv_2612_16887 --arxiv 2612.16887 --max-explore-rounds 4

# 仅跑前提分诊与反例筛查
python -m pipeline paper --paper-id screen_2601_19775 --arxiv 2601.19775 --triage-only

# 多文件模块化证明（Defs.lean -> Lemmas.lean -> Main.lean 增量 .olean 缓存）
python -m pipeline paper --paper-id my_paper --arxiv 2606.10331 --layout modular

# 本地稿件验证与断点续跑
python -m pipeline paper --paper-id my_paper --input /path/to/paper.tex --resume

# 事后自动生成并逐定理修复上游逐字 BridgeCheck 桥接证明
python -m pipeline bridge --project papers/formal_papers_2026/open_conjectures/arxiv_2602_24095 --google-file /path/to/Upstream.lean

# TLMC 8 门禁校验与自动求解
python -m pipeline tlmc verify --all --skip-build
python -m pipeline tlmc solve --conjecture-id 00000009493 --github-id <your_github_username> --check-remote
```

---

## 📊 已验证基准库

🔄 *本基准库随新论文审计持续更新。* 下表全部工程均通过 `scripts/audit_lean.py`（`KernelCheck=OK`、`0 sorry`、标准三公理、15 项官方 Linter 0 问题）与 `scripts/validate_formalization_yaml.py --all`，详细记录见各目录 `formalization.yaml`。

### 🧭 1. 对标 Google `formal-papers-2026`（`papers/formal_papers_2026/` — 16 篇）

#### 💥 未证开放猜想溯源反例（`papers/formal_papers_2026/open_conjectures/` — 9 篇）

针对 `google-deepmind/formal-papers-2026` 中显式记为未证条件假设的开放猜想，通过双轨探索产出有限见证并完成编译器级逐字 `BridgeCheck` 对齐（供人工复核参考）：

| 论文 | 领域 | 规模（纯 Mathlib） | 见证亮点 |
|---|---|---|---|
| [`arXiv:2601.19775v1`](papers/formal_papers_2026/open_conjectures/arxiv_2601_19775/) | 组合图论 | 2 模块 · 2,108 行 · 36 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：盲测自主发现 28 顶点连通图 `G28`（$\underline{f}=4, \gamma_P=3, \mathrm{maxObs}=[0,19,22,28], \mathrm{MObs}(2)=3<4$）+ 13 条上游定义逐字 `BridgeCheck` 证死 `¬ LargeMinFortMarginalObsConjecture` |
| [`arXiv:2602.09073v1`](papers/formal_papers_2026/open_conjectures/arxiv_2602_09073/) | 有限群论 / 加性组合 | 2 模块 · 586 行 · 28 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：精确计算 $\mathrm{Dic}_{12}$ 四元子集 MSTD 计数 $S_{\mathrm{Dic}_{12}}(4) = 126$ 与三分划 $S + D + B = \binom{12}{4} = 495$（奇数），同步证伪 Section 6 全部 3 条开放问题（`DivisibilityByFourQuestion`、`DivisibilityByFourMulQuestion`、`ParityOfCountsQuestion`）+ 9 条上游定义逐字 `QuaternionGroup 3` `BridgeCheck` |
| [`arXiv:2602.24095v1`](papers/formal_papers_2026/open_conjectures/arxiv_2602_24095/) | 热带几何 / 系统发育树 | 3 模块 · 1,989 行 · 53 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：字面 $\varepsilon$-超度量平移非不变性 + 对任意 $\varepsilon \in (0, 1)$ 同步反驳 `EpsBergmanThickeningQuestion (Fin 4)` Part 1 & 2 的通用双点见证 + $|X| \le 2$ 正向定理 |
| [`arXiv:2603.28179v2`](papers/formal_papers_2026/open_conjectures/arxiv_2603_28179/) | 数值分析 / 能量最小化相变 | 2 模块 · 1,435 行 · 32 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：$k=6, q=29/25$ 非对称单内点见证 $(0, 0, 0, 3/4, 1, 1)$ 能量严格低于 $6 + 9/e$ 且通过 6 子引理自动拆解 + 2,048 盒纯内核 `Nat`/`Int` 二叉树区间证书证死 `evenBranchDiff 3 (29/25) = 0` + 10 条上游定义逐字 `BridgeCheck` 证死 `(29/25) ∉ endpointOptimalExponents 6` |
| [`arXiv:2605.01695v1`](papers/formal_papers_2026/open_conjectures/arxiv_2605_01695/) | 动力系统 / 非线性 ODE | 2 模块 · 2,091 行 · 40 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：借 2 层递归拆解从零在纯 Mathlib 证通全局 Lipschitz ODE 存在性 + 冻结 $\pi$-振子稀释见证（$N=23, \delta=1/11, \kappa=1, m=1/11$）同步证伪全部 3 条上游开放猜想（`UniformPathwiseSyncConjecture`、`LargeInertiaGlobalSyncConjecture`、`RefinedLyapunovConjecture`）+ 9 条上游定义逐字 `BridgeCheck` |
| [`arXiv:2610.08599v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_08599/) | 谱图论 | 2 模块 · 1,159 行 · 48 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：8 顶点阈值 $\mathcal{C}$-图见证 `C(1,...,1)` 证伪 Conjecture 5.5（`ConjDQDilworth`）+ 14/14 自主 `Main.lean` 与逐字镜像上游 `PaperLib` 的 `BridgeCheck` |
| [`arXiv:2610.11596v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_11596/) | 度量几何 / 图论 | 2 模块 · 581 行 · 33 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：64 点 XOR 度量见证 $D(i, j) = 100 + (i \oplus j)$ 证伪 Conjecture 4.1（`CompleteSelfCentralConjecture`）+ 逐字镜像 6 条上游定义构造 Mathlib `MetricSpace (Fin 64)` 的 `BridgeCheck` |
| [`arXiv:2610.33653v1`](papers/formal_papers_2026/open_conjectures/arxiv_2610_33653/) | 实分析 / 不等式 | 2 模块 · 565 行 · 22 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：精确正整数见证 $x_i = r_i^{16}$、$r = (10064, 10000, 9936)$ 在 $(a, b) = (17/8, 1/8)$ 处证明 $N(17/8, 1/8) \ne 3 = N^*(17/8, 1/8)$，证伪 Conjecture 1.3（`ArrangementConjecture`）+ 逐字镜像 8 条上游定义的 `BridgeCheck` |

#### 🔍 字面前提与记号约定边界的见证（`papers/formal_papers_2026/premise_and_errata/` — 3 篇）

通过无先验探索定位字面前提或记号约定边界、并收紧至最小阶的有限见证案例（供人工复核参考）：

| 论文 | 领域 | 规模（纯 Mathlib） | 核心亮点 |
|---|---|---|---|
| [`arXiv:2606.16571v2`](papers/formal_papers_2026/premise_and_errata/arxiv_2606_16571/) | 有向图论 | 2 模块 · 374 行 · 31 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：5 顶点见证（Conjecture 1.1 字面 `sink-free` 表述，较既有 7 顶点见证进一步收紧）+ 逐字镜像上游 `PaperLib` 的 `BridgeCheck` |
| [`arXiv:2603.05809v1`](papers/formal_papers_2026/premise_and_errata/arxiv_2603_05809/) | 数论 | 2 模块 · 388 行 · 24 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：显式 $n=4$（$P_4(2)=49=7^2$）见证定位 Section 2.1 与 Prop 2.1 省略奇偶前提边界 + 通用 `seqP_two_nat_eq_P` 桥接 |
| [`arXiv:2609.06531v1`](papers/formal_papers_2026/premise_and_errata/arxiv_2609_06531/) | 加性组合 | 2 模块 · 806 行 · 30 声明 | **MiniMax-M4 全流程 100% 自主完成（含 `BridgeCheck`）**：严格极小 2 点支撑见证（$|E|=2<3$，较 3 点全支撑证人进一步收紧）在任意阶 $k$ 定位 Conjecture 4.1 字面等号条款边界 + 11 条上游定义逐字 `BridgeCheck` |

#### ✅ 同题正向纯 Mathlib 形式化（`papers/formal_papers_2026/verified/` — 4 篇）

| 论文 | 领域 | 规模（纯 Mathlib） | 核心亮点 |
|---|---|---|---|
| [`arXiv:2602.13663v2`](papers/formal_papers_2026/verified/arxiv_2602_13663/) | 集合论 / 图论 | 1 文件 · 206 行 · 10 声明 | **100% 零人工介入全自动（9/9）**；体量不足 `formal-papers-2026` 的 1/4（8.4 vs 36.7 KB） |
| [`arXiv:2606.10331v4`](papers/formal_papers_2026/verified/arxiv_2606_10331/) | 数论 | 3 文件 · 1,864 行 · 63 声明 | 覆盖 Appendix A 全 166 解 + **20 条编译器级 `BridgeCheck` 等价定理** |
| [`arXiv:2601.12599v1`](papers/formal_papers_2026/verified/arxiv_2601_12599/) | 结合环论 | 1 文件 · 2,003 行 · 19 声明 | 环交换性初等证明（`n ∈ {2,3,4,5,7}`、`2^i+2^j`、Herstein `n=2,4,8`） |
| [`arXiv:2609.14610v1`](papers/formal_papers_2026/verified/arxiv_2609_14610/) | 概率统计 | 1 文件 · 2,470 行 · 22 声明 | 零外置公理双方向从零证明 $S_d^F = P_d \iff d \le 5$ |

### 📚 2. 独立自选正向论文形式化（`papers/standalone/` — 3 篇，Google `formal-papers-2026` 未收录）

| 论文 | 领域 | 规模（纯 Mathlib） | 核心亮点 |
|---|---|---|---|
| [`arXiv:2610.30174v1`](papers/standalone/arxiv_2610_30174/) | 图论 | 1 文件 · 845 行 · 18 声明 | 势能法形式化加性色数 $\eta(G) \le \Delta(G)+1$ 与紧性 |
| [`arXiv:2612.05052v1`](papers/standalone/arxiv_2612_05052/) | 泛函分析 | 1 文件 · 1,275 行 · 13 声明 | 任意实 Hilbert 空间 Friedrichs 角对偶性 $c(M,N)=c(M^\perp,N^\perp)$ |
| [`arXiv:2612.16887v1`](papers/standalone/arxiv_2612_16887/) | 组合数学 | 1 文件 · 9 声明 | Eventown 定理端到端全自动形式化 |

<details>
<summary><strong>🏆 TLMC 参考提交（<code>solutions/</code> — 6 个 PR，48/48 门禁全部通过）</strong></summary>

| 题号 | 结论 | 核心结果 | 上游 PR |
|---|---|---|---|
| `00000007716` | ❌ **Disproved** | $2\mathbb{Z}^n$-周期二进 $\{1, 1/2\}$-立方体密铺，对所有 $n \ge 2$ 打破猜想上界 | [PR #1354](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1354) |
| `00000008664` | ❌ **Disproved** | Arnold 猫映射半直积 $\mathbb{Z}^2 \rtimes_\phi \mathbb{Z}$（非几乎幂零反例） | [PR #1355](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1355) |
| `00000003959` | ❌ **Disproved** | 从零形式化 Erdős (1959) 高围长无界色数定理 | [PR #1356](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1356) |
| `00000009494` | ✅ **Proven** | 任意整环上的 Schwartz–Zippel 引理及紧性构造 | [PR #1357](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1357) |
| `00000009491` | ✅ **Proven** | 从零证明 Alon 组合零点定理（Theorem 1.1 & 1.2） | [PR #1358](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1358) |
| `00000009493` | ✅ **Proven** | 从零证明 DeMillo–Lipton 网格低次多项式零点上界（全自动交付） | [PR #1359](https://github.com/RSI-Labs/The-Last-Math-Competition/pull/1359) |

</details>

---

## 📂 目录结构

```text
formal-refutations/
├── assets/          # 架构示意图
├── pipeline/        # 双轨反例探索器、模块化证明引擎与 TLMC CLI
├── scripts/         # KernelCheck / Linter 审计、Schema 校验、脚手架与 Google 目标筛选
├── papers/
│   ├── formal_papers_2026/
│   │   ├── open_conjectures/    # 针对条件假设中未证开放猜想的反例见证 + BridgeCheck
│   │   ├── premise_and_errata/  # 字面前提/约定边界的最小阶反例见证
│   │   └── verified/            # 对标 formal-papers-2026 的纯 Mathlib 正向形式化
│   └── standalone/              # Google 未收录的独立自选纯 Mathlib 正向论文
├── solutions/       # 通过 8 门禁验证的 TLMC 参考提交包
├── templates/       # 共享 Lean 4.36 + Mathlib 与 TLMC 模板
└── tests/           # 101 项单元测试与真实 Lean 4 集成测试
```

---

## 🌟 贡献者

`formal-refutations` 由来自学术界与工业界的研究者共同推进，致力于构建开放、可机器验证且面向真实研究场景的形式化数学与推理基础设施。

### 🏆 核心团队

- 🧑‍💻 **Yuxuan Fu**（[个人主页](https://yuxuanfuego.github.io/) · [GitHub](https://github.com/yuxuanfuego) · [微信](assets/wechat_yuxuan.jpg)）– 项目负责人  
  *AI 研究者（现居上海），研究方向涵盖智能体（Agents）、强化学习与形式化数学验证。*

  <details>
  <summary>💬 微信二维码（点击展开扫码）</summary>
  <p><img src="assets/wechat_yuxuan.jpg" alt="Yuxuan Fu 微信二维码" width="180" /></p>
  </details>

- 🧑‍🔬 **Xiaoyu Tan**（[Google Scholar](https://scholar.google.com/citations?user=ftq5rBYAAAAJ&hl=en) · [GitHub](https://github.com/WilliamBUG)）– 研究指导  
  *MiniMax AI 研究员，专注于大语言模型、后训练（Post-Training）与智能体强化学习。*

---

## 🙏 致谢

✨ 本项目由 **MiniMax** 通过 **[MiniMax Fellow 计划](https://platform.minimax.cn/activity/minimax-fellow-cn)** 提供支持。

---

## 🤝 参与贡献与开源协议

欢迎贡献新论文形式化、反例验证或引擎改进，详见 [`CONTRIBUTING.md`](CONTRIBUTING.md) 与 [`AGENTS.md`](AGENTS.md)。

📜 本项目软件代码、脚本、模板与测试采用 **Apache License 2.0** 开源（见 [`LICENSE`](LICENSE)）；`papers/` 下各论文形式化保留原论文署名与对应协议元数据（如 CC-BY-4.0，记录在各目录 `formalization.yaml` 中）。
