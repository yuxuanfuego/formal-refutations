# AGENTS.md — Operating Guidelines for Contributors & AI Agents

## 1. Project Mission

`formal-refutations` is an open-source Lean 4 verification and falsification platform serving two workflows:

1. **Dual-Track Paper Formalization & Falsification (`papers/`)**: Formalize mathematical manuscripts in pure Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`) while tracing unverified upstream premises and boundary conditions to surface concrete counterexample witnesses that warrant human mathematical review.
2. **Competition Verification (`solutions/`)**: Produce and audit self-contained `Proven` / `Disproved` submission packages for *The Last Math Competition (TLMC)* passing all 8 compliance gates.

---

## 2. Hard Rules & Compliance Red Lines

Before any Lean 4 artifact is considered complete, it MUST satisfy all of the following:

1. **Zero placeholders or unsafe bypasses**: No `sorry`, `admit`, `native_decide`, `bv_decide`, custom `axiom`, `unsafe`, `partial`, `opaque`, `import all`, `@[csimp|extern|init]`, or `set_option` relaxations.
2. **Strict zero-warning build**: `lakefile.toml` must enforce `warn.sorry = true` and `warningAsError = true`, and `lake build` must exit `0`.
3. **Kernel axiom & hygiene audit**: `python scripts/audit_lean.py <project_dir>` must pass with only standard axioms (`{propext, Classical.choice, Quot.sound}`), zero totalization junk-value exploits on disproofs, and **0 issues** across all 15 official `Batteries.Tactic.Lint` (`runLinter`) checks.
4. **Faithful semantics**: Never weaken hypotheses, alter definitions, or change conclusions just to make a proof compile. Verify every definition, hypothesis, and conclusion against the source manuscript (and run blind back-translation).
5. **Portability & zero leaks**: Never hardcode machine-specific paths (`/home/...`, `/Users/...`, `/media/...`), personal usernames, or API keys in source files, docs, templates, or reports. Keep local environment scripts (e.g., `env.sh`) and `.env` untracked.
6. **External competition hygiene**: When preparing TLMC PRs, never modify upstream files outside `solutions/<11-digit-id>/<github_id>_submission_<YYYYMMDDHHMMSS>/`.

---

## 3. Repository Structure

- `pipeline/`: Core Python orchestration (`verify_paper.py`, `explorer.py`, `staged_prover.py`, `modular_prover.py`, `mathlib_search.py`, `llm_client.py`, `lean_runner.py`, `tlmc_*.py`).
- `scripts/`: Standalone compliance & scaffolding CLIs (`audit_lean.py`, `validate_formalization_yaml.py`, `new_project.py`).
- `papers/` (`formal_papers_2026/{open_conjectures,premise_and_errata,verified}/<paper_id>/` and `standalone/<paper_id>/`): Standalone Lake projects (`lakefile.toml`, `lean-toolchain`, `formalization.yaml`, `Paper/*.lean`, `README.md`), discovered recursively by CI and scripts.
- `solutions/<11-digit-id>/<github_id>_submission_<YYYYMMDDHHMMSS>/`: Standalone TLMC submission (`lean/`, `verify.py`, `proof.tex`, `proof.pdf`, `README.md`, `verification.txt`).

---

## 4. Standard Verification Workflow

1. **Cache first**: Inside any standalone Lake subproject, run `lake exe cache get` before `lake build` (never compile Mathlib from scratch).
2. **Test truth before proving**: For conjectures or unproved paper premises, run Python counterexample exploration before committing to a forward proof.
3. **Iterate against real Lean 4 diagnostics**: Fix type mismatches, API renames, and tactic failures incrementally while keeping signatures locked.
4. **Run full verification before committing**:
   ```bash
   python -m compileall -q pipeline scripts tests
   python scripts/validate_formalization_yaml.py --all
   python scripts/audit_lean.py <project_dir>
   python -m unittest discover -s tests -v
   ```
