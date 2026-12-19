# Contributing to `formal-refutations`

Thank you for your interest in contributing to `formal-refutations` — whether by improving the dual-track formalization & falsification engine, adding new Lean 4 paper verifications or counterexamples, or contributing benchmark audits.

## 1. Local Setup

### Prerequisites
- **Python 3.10+**
- **Lean 4 toolchain manager (`elan`)**: install via <https://github.com/leanprover/elan>
- **Optional (for PDF ingestion / TLMC LaTeX gate)**:
  - `pdftotext` (`poppler-utils` on Debian/Ubuntu, `poppler` on macOS)
  - `pdflatex` (`texlive-latex-base`, `texlive-latex-recommended`, `texlive-latex-extra`)

### Install Dependencies & Mathlib Cache

```bash
python3 -m venv .venv
source .venv/bin/activate
pip install -e .        # or: pip install -r requirements.txt

# Fetch prebuilt Mathlib v4.36.0 cache once (avoid compiling Mathlib from scratch)
cd templates/lean4-mathlib && lake exe cache get && cd ../..
```

Copy `.env.example` to `.env` and configure any OpenAI-compatible LLM endpoint if you plan to run automated proof/exploration commands.

## 2. Hard Verification & Compliance Rules

Every Lean 4 artifact in `papers/` or `solutions/` must pass all automated gates before opening a PR:

1. **Zero placeholders or unsafe bypasses**: No `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `unsafe`, `partial`, `opaque`, `import all`, `@[csimp|extern|init]`, or `set_option` relaxations.
2. **Strict compilation**: `warn.sorry = true` and `warningAsError = true` in `lakefile.toml`; `lake build` must exit `0` with zero warnings.
3. **Standard kernel axioms only**: `scripts/audit_lean.py` verifies via Lean 4 kernel reflection (`Lean.collectAxioms`) that all declarations use only `{propext, Classical.choice, Quot.sound}` and checks proof terms against totalization junk-value lemmas (e.g., `Nat.div_zero`, `Nat.sub_self`).
4. **Official Lean / Batteries linter**: `Batteries.Tactic.Lint` (`runLinter`, 15 linters) must report **0 issues**.
5. **Metadata & zero path leaks**:
   - Every paper under `papers/` (e.g., `papers/formal_papers_2026/<category>/<paper_id>/` or `papers/standalone/<paper_id>/`) must include a valid `formalization.yaml` passing `python scripts/validate_formalization_yaml.py --all`.
   - Never commit `.env`, `.source/`, `.lake/`, `.tlmc_work/`, local environment scripts (`env.sh`), or machine-specific absolute paths (`/home/...`, `/Users/...`, `/media/...`).

## 3. Adding a New Paper Formalization or Counterexample

1. Scaffold a new standalone Lake project:
   ```bash
   python scripts/new_project.py paper arxiv_2601_xxxxx
   ```
   Or run the dual-track automated pipeline:
   ```bash
   python -m pipeline paper --paper-id arxiv_2601_xxxxx --arxiv 2601.xxxxx
   ```
2. Verify the project end-to-end:
   ```bash
   python scripts/audit_lean.py papers/standalone/arxiv_2601_xxxxx
   python scripts/validate_formalization_yaml.py papers/standalone/arxiv_2601_xxxxx/formalization.yaml
   ```
3. Document the source paper, license/attribution (e.g., arXiv CC-BY-4.0), and semantic alignment (or counterexample bridge) in `papers/standalone/arxiv_2601_xxxxx/README.md`.

## 4. Running the Test Suite Before Opening a PR

```bash
# Fast syntax & schema checks
python -m compileall -q pipeline scripts tests
python scripts/validate_formalization_yaml.py --all

# Full unit & real Lean 4 integration test suite
python -m unittest discover -s tests -v
```

## 5. Licensing

- Software, pipeline code, scripts, templates, and tests are licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE)).
- Paper formalizations under `papers/` retain attribution and license metadata for their source manuscripts (typically CC-BY-4.0, recorded in each paper's `formalization.yaml`).
