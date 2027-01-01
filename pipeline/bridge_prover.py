"""Post-hoc Automated BridgeCheck Prover (`python -m pipeline bridge`).

Strictly post-hoc: runs ONLY AFTER blind discovery and main proving (`Paper/*.lean`) have
already succeeded. Given a verified local paper project and one or more upstream reference
Lean 4 files (e.g. `google-deepmind/formal-papers-2026` + `PaperLib` snippets), this module
drives MiniMax-M4 (or any configured OpenAI-compatible LLM) through an iterative Lean 4
compiler-feedback + dynamic Mathlib v4.36.0 retrieval + official 15-linter polish loop to
author and verify `Paper/BridgeCheck.lean` with ZERO hand-written Lean proof code.
"""

from __future__ import annotations

import argparse
import dataclasses
import json
import re
import sys
import time
from pathlib import Path
from typing import Any

from pipeline.lean_runner import (
    REPO_ROOT,
    check_def_camel_case_naming,
    format_diagnostics_for_llm,
    run_compliance_audit,
    run_lake_build,
    run_lake_build_target,
    run_lean_check_file,
    static_preflight_check,
    strip_lean_comments_and_strings,
)
from pipeline.skeleton import (
    ANY_TOP_DECL_RE,
    hoist_imports,
)
from pipeline.staged_prover import should_trigger_strategy_reset
from pipeline.llm_client import MiniMaxClient, extract_code_block
from pipeline.mathlib_search import (
    collect_v436_migration_hints,
    format_grounding_context,
    infer_missing_safe_imports,
    resolve_compiler_unknowns,
)
from pipeline.prompts import LEAN4_V436_SYSTEM_RULES, _truncate_text


# ---------------- Upstream Declaration Extraction & Umbrella Helper ----------------


def extract_lean_declaration_context(
    source_files: list[Path],
    target_decls: list[str] | None = None,
    *,
    max_total_chars: int = 18000,
) -> str:
    """Extract verbatim upstream Lean 4 declaration context from one or more reference files.

    If `target_decls` is provided, extracts the enclosing declaration blocks and surrounding
    definitions around every matching declaration name (plus file headers/opens). Otherwise
    includes the files verbatim (truncated safely to `max_total_chars`).
    """
    if not source_files:
        return ""
    decls = [d.strip() for d in (target_decls or []) if d.strip()]
    sections: list[str] = []
    remaining = max_total_chars

    decl_hdr = re.compile(
        r"^(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s*)*"
        r"(?:def|abbrev|structure|class|inductive|theorem|lemma)\s+([A-Za-z0-9_.']+)",
        re.MULTILINE,
    )

    for path in source_files:
        if remaining <= 200:
            break
        if not path.is_file():
            raise FileNotFoundError(f"Upstream reference Lean file not found: {path}")
        raw = path.read_text(encoding="utf-8", errors="replace")
        label = path.name

        if not decls:
            body = _truncate_text(raw, max(800, remaining - 80))
            chunk = f"### Upstream Reference: `{label}`\n```lean\n{body}\n```"
            sections.append(chunk)
            remaining -= len(chunk)
            continue

        # Parse top-level declaration spans
        matches = list(decl_hdr.finditer(raw))
        selected_blocks: list[tuple[int, int, str]] = []
        for idx, m in enumerate(matches):
            name = m.group(1)
            short_name = name.rsplit(".", 1)[-1]
            if any(td == name or td == short_name or name.endswith("." + td) for td in decls):
                # Include preceding docstring if present
                start = m.start()
                pre = raw[max(0, start - 500) : start]
                doc_idx = pre.rfind("/--")
                if doc_idx != -1 and "-/" in pre[doc_idx:]:
                    start = max(0, start - 500) + doc_idx
                end = matches[idx + 1].start() if idx + 1 < len(matches) else len(raw)
                blk = raw[start:end].strip()
                selected_blocks.append((start, end, blk))

        if selected_blocks:
            # Preserve upstream Mathlib imports, `open` directives, and active `variable` binders
            # so verbatim definitions never lose required typeclass parameters or scoped notations.
            mathlib_imps = [
                ln.strip()
                for ln in raw.splitlines()
                if re.match(r"^\s*(?:public\s+)?import\s+Mathlib\.", ln)
            ]
            first_start = selected_blocks[0][0]
            pre_hdr = raw[:first_start]
            open_lines = [
                ln.strip()
                for ln in pre_hdr.splitlines()
                if re.match(r"^\s*open\s+", ln)
            ][:8]
            var_lines = [
                ln.strip()
                for ln in pre_hdr.splitlines()
                if re.match(r"^\s*variable\s+", ln)
            ][-6:]
            preamble_parts = []
            if mathlib_imps:
                preamble_parts.append("-- Upstream Mathlib imports:\n" + "\n".join(mathlib_imps[:20]))
            if open_lines:
                preamble_parts.append("-- Upstream open/scoped directives:\n" + "\n".join(open_lines))
            if var_lines:
                preamble_parts.append("-- Upstream section variables in scope:\n" + "\n".join(var_lines))
            joined = "\n\n".join(preamble_parts + [b for _, _, b in selected_blocks])
            body = _truncate_text(joined, max(800, remaining - 80))
            chunk = f"### Upstream Reference: `{label}` (matched declarations)\n```lean\n{body}\n```"
            sections.append(chunk)
            remaining -= len(chunk)
        else:
            # Fallback: include compact excerpt around first keyword mention if any
            found_pos = -1
            for td in decls:
                pos = raw.find(td)
                if pos != -1:
                    found_pos = pos
                    break
            if found_pos != -1:
                win = raw[max(0, found_pos - 400) : min(len(raw), found_pos + 2400)].strip()
                body = _truncate_text(win, max(800, remaining - 80))
                chunk = f"### Upstream Reference: `{label}` (context excerpt)\n```lean\n{body}\n```"
                sections.append(chunk)
                remaining -= len(chunk)

    return "\n\n".join(sections)


def sanitize_nonexistent_mathlib_imports(
    code: str, bad_imports: dict[str, list[str]]
) -> tuple[str, list[str]]:
    """Deterministically fix nonexistent Mathlib import paths before burning an LLM rewrite.

    For each nonexistent module `mod` in `bad_imports`:
    - If `f"{mod}.Basic"` is among the real candidate modules, replace with `f"{mod}.Basic"`.
    - Else if there is exactly 1 candidate module, replace with that candidate.
    - Otherwise, drop the nonexistent import line so `run_lean_check_file` +
      `infer_missing_safe_imports` can add only the exact real submodules needed.
    """
    if not bad_imports:
        return code, []
    actions: list[str] = []
    out_lines: list[str] = []
    imp_re = re.compile(r"^(\s*(?:public\s+)?import\s+)(Mathlib\.[A-Za-z0-9_.]+)(\s*)$")
    seen_imports: set[str] = set()
    for line in code.splitlines():
        m = imp_re.match(line)
        if m and m.group(2) in bad_imports:
            prefix, mod, suffix = m.group(1), m.group(2), m.group(3)
            cands = bad_imports.get(mod) or []
            replacement: str | None = None
            if f"{mod}.Basic" in cands:
                replacement = f"{mod}.Basic"
            elif len(cands) == 1:
                replacement = cands[0]
            if replacement:
                new_line = f"{prefix}{replacement}{suffix}"
                if replacement not in seen_imports:
                    seen_imports.add(replacement)
                    out_lines.append(new_line)
                actions.append(f"replaced `{mod}` -> `{replacement}`")
            else:
                actions.append(f"removed nonexistent `{mod}`")
            continue
        if m:
            seen_imports.add(m.group(2))
        out_lines.append(line)
    return "\n".join(out_lines) + ("\n" if code.endswith("\n") else ""), actions


def ensure_umbrella_import(umbrella_path: Path, module_name: str) -> bool:
    """Ensure `Paper.lean` imports `module_name` (idempotent; respects Lean 4.36 `module` header).

    Returns True iff the file was modified.
    """
    import_line = f"public import {module_name}"
    plain_import = f"import {module_name}"
    if not umbrella_path.exists():
        umbrella_path.write_text(f"module\n\n{import_line}\n", encoding="utf-8")
        return True

    txt = umbrella_path.read_text(encoding="utf-8")
    lines = txt.splitlines()
    for line in lines:
        s = line.strip()
        if s == import_line or s == plain_import:
            return False

    uses_module = any(l.strip() == "module" for l in lines[:5])
    new_line = import_line if uses_module else plain_import
    out_text = txt.rstrip() + "\n" + new_line + "\n"
    umbrella_path.write_text(out_text, encoding="utf-8")
    return True


def _collect_local_paper_modules(
    project_dir: Path,
    lib_name: str,
    exclude_rel: str,
) -> list[tuple[str, str, str]]:
    """Return `(module_name, rel_path, source_text)` for all existing local proved modules."""
    mod_dir = project_dir / lib_name
    if not mod_dir.is_dir():
        return []
    results: list[tuple[str, str, str]] = []
    for p in sorted(mod_dir.rglob("*.lean")):
        rel = str(p.relative_to(project_dir))
        if rel == exclude_rel or p.name.startswith("_"):
            continue
        stem = p.relative_to(project_dir).with_suffix("")
        mod_name = ".".join(stem.parts)
        results.append((mod_name, rel, p.read_text(encoding="utf-8", errors="replace")))
    return results


def _inject_missing_imports(code: str, missing_imports: list[str], *, public: bool = False) -> str:
    """Insert safe Mathlib imports after the last existing import line (upgrading to `public import` if requested)."""
    if not missing_imports:
        return code
    lines = code.splitlines()
    upgraded_lines: list[str] = []
    existing_pub: set[str] = set()
    existing_any: set[str] = set()
    target_set = set(missing_imports)
    for l in lines:
        s = l.strip()
        if s.startswith("public import "):
            mod = s[len("public import "):].strip()
            existing_pub.add(mod)
            existing_any.add(mod)
            upgraded_lines.append(l)
        elif s.startswith("import "):
            mod = s[len("import "):].strip()
            existing_any.add(mod)
            if public and mod in target_set:
                upgraded_lines.append(f"public import {mod}")
                existing_pub.add(mod)
            else:
                upgraded_lines.append(l)
        else:
            upgraded_lines.append(l)

    prefix = "public import " if public else "import "
    to_add = [
        f"{prefix}{m}"
        for m in missing_imports
        if (m not in existing_pub if public else m not in existing_any)
    ]
    if not to_add and upgraded_lines == lines:
        return code
    last_imp = -1
    for i, l in enumerate(upgraded_lines):
        s = l.strip()
        if s.startswith("import ") or s.startswith("public import "):
            last_imp = i
    if last_imp == -1:
        insert_at = 1 if upgraded_lines and upgraded_lines[0].strip() == "module" else 0
    else:
        insert_at = last_imp + 1
    new_lines = upgraded_lines[:insert_at] + to_add + upgraded_lines[insert_at:]
    return "\n".join(new_lines) + "\n"


# ---------------- Prompts ----------------


def build_bridge_init_messages(
    *,
    local_modules: list[tuple[str, str, str]],
    upstream_context: str,
    target_decls: list[str],
    out_module: str,
    extra_instructions: str = "",
) -> list[dict[str, str]]:
    """Build initial prompt asking MiniMax-M4 to write a complete pure-Mathlib `BridgeCheck.lean`."""
    local_blocks = "\n\n".join(
        f"### Local Proved Module `{mod}` (`{rel}`)\n```lean\n{_truncate_text(src, 20000)}\n```"
        for mod, rel, src in local_modules
    )
    local_imports = "\n".join(f"public import {mod}" for mod, _, _ in local_modules)
    targets_bullet = (
        "\n".join(f"- `{td}`" for td in target_decls)
        if target_decls
        else "- Mirror all main target definitions and statements from the upstream reference."
    )
    extra_block = f"\n### Additional Bridge Requirements\n{extra_instructions.strip()}\n" if extra_instructions.strip() else ""

    user_prompt = f"""Write a complete, zero-`sorry`, zero-warning Lean 4 v4.36.0 pure-Mathlib bridge module `{out_module}`.

### Mission
1. Import our already-proved local module(s) verbatim:
```lean
module

{local_imports}
```
(Add only genuine Mathlib v4.36.0 imports — NEVER import `PaperLib` or `TauCeti`, which are external libraries not installed in this pure-Mathlib project!)
2. Inside `namespace GoogleVerbatim` (within `@[expose] public section`), mirror the upstream reference definitions and target predicate(s) **verbatim in pure Mathlib v4.36.0** (same mathematical types, quantifiers, and logical formulas — do NOT weaken or alter any hypothesis or conclusion!).
3. Prove exact compiler-checked **bridge equivalence theorems** (`rfl`, `Iff.rfl`, or canonical equivalence theorems) connecting our local definitions/theorems to `GoogleVerbatim` definitions.
4. Transfer our already-proved local main theorem(s) / refutation(s) directly to the verbatim `GoogleVerbatim` target predicate(s):
{targets_bullet}
5. Include concrete non-vacuity / instantiation theorems if helpful (e.g. `Fin 3`, `Fin 4`, etc.), and make sure EVERY public `def`/`abbrev`/`theorem`/`lemma` has a `/-- ... -/` docstring and follows Lean 4.36 naming conventions (`camelCase` or `UpperCamelCase` for `def`/`abbrev`, `snake_case` for `theorem`/`lemma`, ZERO unused arguments/variables, ZERO `sorry`, ZERO `native_decide`, ZERO `bv_decide`, ZERO `set_option`, ZERO `opaque`/`partial`).
{extra_block}
### Already-Proved Local Modules
{local_blocks}

### Verbatim Upstream Reference Definitions (`formal-papers-2026` / `PaperLib`)
{upstream_context}

Return ONLY a single complete ` ```lean ... ``` ` code block for `{out_module}` (no extra prose outside the fence)."""

    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


def build_bridge_repair_messages(
    *,
    current_code: str,
    diagnostics_text: str,
    mathlib_hints: str,
    upstream_context: str,
    out_module: str,
    is_linter_pass: bool = False,
) -> list[dict[str, str]]:
    """Build repair prompt feeding exact Lean 4 compiler or official linter diagnostics back to LLM."""
    hints_block = f"\n### Live Local Mathlib v4.36.0 Symbol & Migration Hints\n{mathlib_hints}\n" if mathlib_hints.strip() else ""
    phase_note = (
        "The module compiled, but the official Lean/Batteries 15-linter audit (`runLinter`) reported issues below. Fix EVERY linter issue (docstrings, unused arguments/variables, `def` camelCase naming, `simpNF`, etc.) while keeping ALL bridge theorems and verbatim `GoogleVerbatim` definitions intact."
        if is_linter_pass
        else "Fix ALL Lean 4 v4.36.0 compilation / preflight errors below while keeping ALL verbatim `GoogleVerbatim` definitions and target bridge theorems intact (do NOT drop or weaken any theorem, and NEVER add `sorry`, `native_decide`, `bv_decide`, or `set_option`)."
    )
    user_prompt = f"""{phase_note}

### Diagnostics for `{out_module}`
```text
{_truncate_text(diagnostics_text, 6000)}
```
{hints_block}
### Current `{out_module}`
```lean
{current_code}
```

### Verbatim Upstream Reference Reminder
{_truncate_text(upstream_context, 6000)}

Return ONLY the complete repaired ` ```lean ... ``` ` code block for `{out_module}`."""

    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]




# ---------------- Per-Theorem Staged Bridge Repair ----------------


@dataclasses.dataclass
class DeclSpan:
    kind: str  # "theorem", "lemma", "def", "abbrev", etc.
    name: str
    start_line: int  # 1-indexed inclusive (includes attached docstring)
    end_line: int    # 1-indexed inclusive
    text: str


_BLOCK_BOUNDARY_RE = re.compile(
    r"^(?:namespace\s+\S+|section(?:\s+\S+)?|end(?:\s+\S+)?|@\[expose\]\s+public\s+section|public\s+section)\b"
)


_INSTANCE_DECL_RE = re.compile(
    r"^(?:(?:local|scoped|private|protected|noncomputable|unsafe|@\[[^\]]+\])\s+)*"
    r"(instance)(?:\s*\([^)]*\))?(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?(?=\s*(?::|\(|\{|\[|where|:=|$))"
)


def parse_top_level_decls(code: str) -> list[DeclSpan]:
    """Parse 0-indent top-level declarations into exact 1-indexed line spans."""
    cleaned = strip_lean_comments_and_strings(code)
    raw_lines = code.splitlines()
    clean_lines = cleaned.splitlines()
    n = len(raw_lines)

    # Collect every 0-indent declaration or block boundary line (1-indexed)
    events: list[tuple[int, str, str]] = []
    for idx in range(1, n + 1):
        cl = clean_lines[idx - 1] if idx - 1 < len(clean_lines) else ""
        if not cl or cl[0].isspace():
            continue
        m_decl = ANY_TOP_DECL_RE.match(cl)
        if m_decl:
            events.append((idx, m_decl.group(1), m_decl.group(2)))
        else:
            m_inst = _INSTANCE_DECL_RE.match(cl)
            if m_inst:
                inst_name = m_inst.group(2) or f"instance_L{idx}"
                events.append((idx, "instance", inst_name))
            elif _BLOCK_BOUNDARY_RE.match(cl):
                events.append((idx, "__boundary__", ""))

    spans: list[DeclSpan] = []
    for i, (line_no, kind, name) in enumerate(events):
        if kind == "__boundary__":
            continue
        # Walk start_line back over immediately attached `@[...]` attributes, `/-- ... -/` docstrings,
        # and `--` comments (in any Lean 4 ordering, e.g. `/-- doc -/ @[simp] private theorem ...`).
        start_ln = line_no
        while start_ln > 1:
            prev = raw_lines[start_ln - 2].strip()
            if not prev:
                break
            if prev.startswith("--") or prev.startswith("@["):
                start_ln -= 1
                continue
            if prev.endswith("-/"):
                j = start_ln - 1
                found_doc = False
                while j >= 1:
                    s = raw_lines[j - 1].strip()
                    if s.startswith("/--"):
                        found_doc = True
                        break
                    if s.startswith("/-"):
                        break
                    j -= 1
                if found_doc:
                    start_ln = j
                    continue
            break

        next_event_ln = events[i + 1][0] if i + 1 < len(events) else n + 1
        end_ln = next_event_ln - 1
        # Trim trailing blank lines, attributes (`@[...]`), section comments (`/-!`), or docstrings
        # belonging to the next declaration.
        while end_ln > line_no:
            s = raw_lines[end_ln - 1].strip()
            if not s or s.startswith("@[") or s.startswith("/-!") or s.startswith("/--") or s.startswith("--"):
                end_ln -= 1
            elif s.endswith("-/"):
                # Multi-line docstring right before the next declaration (possibly before `@[...]`)
                k = end_ln
                found_doc = False
                while k > line_no:
                    sk = raw_lines[k - 1].strip()
                    if sk.startswith("/--") or sk.startswith("/-!"):
                        found_doc = True
                        break
                    if sk.startswith("/-"):
                        break
                    k -= 1
                if found_doc:
                    end_ln = k - 1
                else:
                    break
            else:
                break

        text = "\n".join(raw_lines[start_ln - 1 : end_ln])
        spans.append(DeclSpan(kind=kind, name=name, start_line=start_ln, end_line=end_ln, text=text))
    return spans


def compute_open_end_closers(code: str, before_line: int) -> list[str]:
    """Return closing `end ...` lines needed to close open `namespace`/`section` blocks
    that were opened strictly before 1-indexed `before_line` (ignoring `public section`)."""
    cleaned = strip_lean_comments_and_strings(code)
    clean_lines = cleaned.splitlines()
    stack: list[str] = []
    limit = min(max(0, before_line - 1), len(clean_lines))
    for i in range(limit):
        s = clean_lines[i].strip()
        if not s:
            continue
        if re.match(r"^(?:@\[expose\]\s+)?public\s+section\b", s):
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.']+)", s)
        if m_ns:
            stack.append(f"end {m_ns.group(1)}")
            continue
        m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.']+))?\s*$", s)
        if m_sec:
            stack.append(f"end {m_sec.group(1)}" if m_sec.group(1) else "end")
            continue
        if re.match(r"^end(?:\s+[A-Za-z0-9_.']+)?\s*$", s):
            if stack:
                stack.pop()
    return list(reversed(stack))


def _extract_decl_signature(decl_text: str) -> str:
    """Return a declaration's header/signature up to `:= by` / `:=`, stripping its proof body."""
    cleaned = strip_lean_comments_and_strings(decl_text)
    m = re.search(r":=\s*by\b", cleaned)
    if m:
        return decl_text[: m.end()].rstrip() + "\n  -- <write fresh proof here>"
    m2 = re.search(r":=", cleaned)
    if m2:
        return decl_text[: m2.end()].rstrip() + " ..."
    return decl_text.strip()


def _format_numbered_block(text: str, start_line: int) -> str:
    """Annotate every line of `text` with its 1-indexed file line number for crisp compiler feedback."""
    lines = text.splitlines()
    return "\n".join(f"{start_line + idx:4d} | {line}" for idx, line in enumerate(lines))


def _format_filtered_diagnostics(diags: list[Any], file_text: str) -> str:
    """Format a subset of `LeanDiagnostic` objects with exact offending source line + caret."""
    src_lines = file_text.splitlines()
    blocks: list[str] = []
    for d in diags:
        hdr = f"Line {d.line}:{d.col} [{d.severity}] {d.message}"
        if 1 <= d.line <= len(src_lines):
            code_ln = src_lines[d.line - 1]
            caret = " " * max(0, d.col - 1) + "^"
            blocks.append(f"{hdr}\n  {d.line:4d} | {code_ln}\n       | {caret}")
        else:
            blocks.append(hdr)
    return "\n\n".join(blocks)


def _strip_leading_doc_and_comments(decl_text: str) -> str:
    """Drop leading `/-- ... -/` docstrings and `--` comment lines to compact signature lists."""
    lines = decl_text.splitlines()
    i = 0
    in_block = False
    while i < len(lines):
        s = lines[i].strip()
        if in_block:
            if "-/" in s:
                in_block = False
            i += 1
            continue
        if not s or s.startswith("--"):
            i += 1
            continue
        if s.startswith("/--") or s.startswith("/-"):
            if "-/" not in s[2:]:
                in_block = True
            i += 1
            continue
        break
    return "\n".join(lines[i:]).strip()


def extract_compact_local_context(
    local_modules: list[tuple[str, str, str]],
    *,
    max_chars: int = 12000,
) -> str:
    """Extract compact local public definitions (full body, prioritized first) + public theorem/lemma
    signatures (proof & docstrings stripped, omitting private helpers) from all `Paper/*.lean` modules."""
    if not local_modules:
        return ""
    sections: list[str] = []
    remaining = max_chars
    total_mods = len(local_modules)
    for mod_idx, (mod, rel, mod_src) in enumerate(local_modules):
        if remaining <= 300:
            break
        mods_left = total_mods - mod_idx
        mod_budget = max(1600, remaining - 2200 * (mods_left - 1))
        cleaned = strip_lean_comments_and_strings(mod_src)
        ns_lines = [
            ln.strip()
            for ln in cleaned.splitlines()
            if re.match(r"^namespace\s+\S+\s*$", ln.strip())
        ]
        spans = parse_top_level_decls(mod_src)
        def_chunks: list[str] = []
        thm_chunks: list[str] = []
        for sp in spans:
            is_priv = bool(re.search(r"^\s*private\s+", strip_lean_comments_and_strings(sp.text), re.MULTILINE))
            if is_priv:
                continue
            compact_decl = _strip_leading_doc_and_comments(sp.text)
            if sp.kind in {"def", "abbrev", "structure", "class", "inductive"}:
                def_chunks.append(_truncate_text(compact_decl, 900))
            else:
                sig = _extract_decl_signature(compact_decl).replace("\n  -- <write fresh proof here>", " ...")
                thm_chunks.append(sig)
        hdr = "\n".join(ns_lines[:2])
        parts = ([hdr] if hdr else []) + def_chunks + thm_chunks
        # Keep defs first; truncate only trailing theorems if over budget
        body_parts: list[str] = []
        used = 0
        limit = max(600, mod_budget - 100)
        for part in parts:
            if used + len(part) + 2 > limit:
                if not body_parts:
                    body_parts.append(_truncate_text(part, limit))
                break
            body_parts.append(part)
            used += len(part) + 2
        body = "\n\n".join(body_parts)
        chunk = f"### Local Proved Module `{mod}` (`{rel}` — public defs & theorem signatures)\n```lean\n{body}\n```"
        sections.append(chunk)
        remaining -= len(chunk)
    return "\n\n".join(sections)


def compact_prefix_context(prefix_code: str, *, max_chars: int = 12000) -> str:
    """Keep `prefix_code` verbatim when short; otherwise preserve header, all defs/abbrevs/structures,
    earlier theorem signatures (proofs stripped), and the last 4 declarations verbatim."""
    if len(prefix_code) <= max_chars:
        return prefix_code
    spans = parse_top_level_decls(prefix_code)
    if not spans:
        return _truncate_text(prefix_code, max_chars)
    raw_lines = prefix_code.splitlines()
    keep_verbatim = {sp.name for sp in spans[-4:]}
    first_start = spans[0].start_line
    chunks: list[str] = ["\n".join(raw_lines[: first_start - 1]).rstrip()]
    for sp in spans:
        if sp.kind in {"def", "abbrev", "structure", "class", "inductive"} or sp.name in keep_verbatim:
            chunks.append(sp.text.strip())
        else:
            chunks.append(_extract_decl_signature(sp.text))
    compacted = "\n\n".join(c for c in chunks if c)
    return _truncate_text(compacted, max_chars)


def build_bridge_theorem_repair_messages(
    *,
    prefix_code: str,
    target_span: DeclSpan,
    diagnostics_text: str,
    mathlib_hints: str,
    out_module: str,
    attempt: int,
    local_context: str = "",
    upstream_context: str = "",
    extra_instructions: str = "",
    fresh_reset: bool = False,
) -> list[dict[str, str]]:
    """Build focused per-theorem repair prompt for a single failing theorem in `BridgeCheck.lean`."""
    extra_block = (
        f"\n### Additional User / Caller Hints & API Guidance\n{extra_instructions.strip()}\n"
        if extra_instructions.strip()
        else ""
    )
    hints_block = (
        f"\n### Live Local Mathlib v4.36.0 Symbol & Migration Hints\n{mathlib_hints}\n"
        if mathlib_hints.strip()
        else ""
    )
    local_block = (
        f"\n### Local Proved Module Definitions & Theorem Signatures (for bridging)\n{local_context}\n"
        if local_context.strip()
        else ""
    )
    if fresh_reset:
        reset_banner = (
            f"\n### FRESH STRATEGY RESET (attempt #{attempt})\n"
            f"Previous incremental edits to `{target_span.name}` stalled on the errors below. "
            "DISCARD the stuck tactic path and rewrite the proof of this theorem FROM SCRATCH using a simpler, "
            "direct Lean 4 v4.36.0 proof strategy (e.g. `dsimp only`, `rw [dif_pos ...]`, `change ...`, "
            "`rcases`, `convert`, `refine`, or a short 3-line `private theorem` helper immediately above it).\n"
        )
        decl_section = (
            f"### Target Declaration Signature (`{target_span.name}`, write a clean proof from scratch)\n"
            f"```lean\n{_extract_decl_signature(target_span.text)}\n```"
        )
    else:
        reset_banner = ""
        numbered = _format_numbered_block(target_span.text, target_span.start_line)
        decl_section = (
            f"### Current Failing Declaration (`{target_span.name}`, lines {target_span.start_line}..{target_span.end_line}) — line numbers match diagnostics\\n"
            f"```text\\n{numbered}\\n```"
        )

    is_def_like = target_span.kind not in {"theorem", "lemma"}
    upstream_block = (
        f"\n### Upstream Reference Definitions (preserve exact mathematical meaning!)\n{_truncate_text(upstream_context, 6000)}\n"
        if (is_def_like and upstream_context.strip())
        else ""
    )
    decl_label = f"{target_span.kind} `{target_span.name}`"
    fidelity_rule = (
        f"1. Keep the EXACT declaration name `{target_span.name}` and preserve its EXACT mathematical definition from the upstream reference; ONLY fix Lean 4 v4.36.0 syntax, field projections (e.g. `symm` vs `symm.symm`), missing `import Mathlib....` lines, or namespace qualification."
        if is_def_like
        else f"1. Keep the EXACT declaration name and theorem statement signature of `{target_span.name}` (do NOT weaken, delete, or rename it!)."
    )
    user_prompt = f"""Repair attempt #{attempt} for the SINGLE failing {decl_label} inside `{out_module}`.

Fix ONLY `{target_span.name}` below (you may add small `private` helpers immediately above `{target_span.name}` if helpful, or leading `import Mathlib....` lines at the top of your snippet which will be hoisted automatically).
{reset_banner}
### Strict Rules
{fidelity_rule}
2. ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`, ZERO `set_option`, ZERO `opaque`/`partial`.
3. If a `simp`/`fin_cases` tactic hit `maxHeartbeats`, replace brute-force `fin_cases` + `simp` with a clean structured proof (e.g. a small helper lemma or `rcases`/`match` without giant `simp` expansion).
4. Preserve attributes like `@[simp]` and visibility (`private`) if present; place any `/-- ... -/` docstring *before* `@[...]` (public declarations must have `/-- ... -/`; private helpers do not need one). Ensure ZERO unused variables, unused simp args, or unused tactics (`warningAsError = true`).
5. Output ONLY a single ` ```lean ... ``` ` code block containing ONLY `{target_span.name}` (and any private helper immediately above it) — do NOT repeat earlier declarations or `module`/`namespace`/`end`.

### Diagnostics for `{target_span.name}`
```text
{_truncate_text(diagnostics_text, 4500)}
```
{extra_block}{hints_block}
{decl_section}
{upstream_block}{local_block}
### Context Above `{target_span.name}` in `{out_module}` (for reference only — DO NOT repeat)
```lean
{compact_prefix_context(prefix_code, max_chars=12000)}
```"""
    return [
        {"role": "system", "content": LEAN4_V436_SYSTEM_RULES},
        {"role": "user", "content": user_prompt},
    ]


@dataclasses.dataclass
class StagedBridgeOutcome:
    """Structured result from `_repair_bridge_per_theorem`."""

    compiled_ok: bool
    code: str
    llm_calls: int
    last_diag: str
    fixed_names: list[str]
    stalled_names: list[str]
    has_non_theorem_error: bool



def _bisect_hanging_decl(
    project_dir: Path,
    rel_file: str,
    code: str,
    decls: list[DeclSpan],
    timeout_per_probe: int = 25,
) -> DeclSpan | None:
    """Binary-search the first proof-bearing top-level declaration that causes `lean` to time out."""
    if not decls:
        return None
    # Pure specification defs/abbrevs/structures without tactics (e.g. verbatim Google defs)
    # should not be targeted by timeout bisection when proof-bearing declarations exist.
    candidates = [
        d for d in decls
        if d.kind in {"theorem", "lemma", "instance"} or ":= by" in d.text
    ]
    if not candidates:
        candidates = list(decls)
    lines = code.splitlines()
    lo, hi = 0, len(candidates) - 1
    found: DeclSpan | None = None
    tmp_rel = str(Path(rel_file).with_name("_BridgeTimeoutProbe.lean"))
    tmp_path = project_dir / tmp_rel
    try:
        # Warm up `.olean` OS page cache once before bisecting (a prior killed OOM/timeout run can
        # evict Mathlib `.olean` pages from RAM, causing the very first probe to stall on disk I/O).
        hdr_end = max(0, candidates[0].start_line - 1)
        hdr_closers = compute_open_end_closers(code, candidates[0].start_line)
        tmp_path.write_text("\n".join(lines[:hdr_end] + hdr_closers) + "\n", encoding="utf-8")
        run_lean_check_file(project_dir, tmp_rel, allow_sorry=True, timeout=60)
        while lo <= hi:
            mid = (lo + hi) // 2
            end_ln = candidates[mid].end_line
            closers = compute_open_end_closers(code, end_ln + 1)
            prefix = "\n".join(lines[:end_ln] + closers) + "\n"
            tmp_path.write_text(prefix, encoding="utf-8")
            chk = run_lean_check_file(project_dir, tmp_rel, allow_sorry=True, timeout=timeout_per_probe)
            if chk.returncode == 124:
                found = candidates[mid]
                hi = mid - 1
            else:
                lo = mid + 1
    finally:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
    return found


def _repair_bridge_per_theorem(
    *,
    project_dir: Path,
    rel_file: str,
    out_path: Path,
    out_module: str,
    current_code: str,
    client: Any,
    temperature: float,
    reasoning_effort: str | None,
    local_context: str = "",
    upstream_context: str = "",
    extra_instructions: str = "",
    max_theorem_iters: int = 5,
    max_theorems_to_fix: int = 30,
    target_only_names: set[str] | None = None,
    force_fresh_reset: bool = False,
) -> StagedBridgeOutcome:
    """Stage-B-style theorem-by-theorem repair loop for `BridgeCheck.lean`.

    Isolates each failing top-level `theorem`/`lemma` in topological order, supplies compact local
    `Paper/*.lean` definitions/signatures + compacted prefix context, applies Fresh Strategy Reset
    when stalled, skips any single stubborn theorem so remaining independent theorems still get
    fixed in the same pass, and checkpoints every fixed theorem atomically to `out_path`.
    """
    prefix_rel = str(Path(rel_file).with_name("_BridgeCheckPrefix.lean"))
    prefix_path = project_dir / prefix_rel
    llm_calls = 0
    last_diag = ""
    attempted_names: set[str] = set()
    fixed_names: list[str] = []
    stalled_names: list[str] = []
    has_non_theorem_error = False

    try:
        for _ in range(max_theorems_to_fix):
            out_path.write_text(current_code, encoding="utf-8")
            chk_full = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
            if not chk_full.ok and chk_full.returncode != 124:
                auto_imps = infer_missing_safe_imports(chk_full, current_code)
                if auto_imps:
                    improved_imp = False
                    for use_pub in (False, True):
                        if use_pub and "public section" not in current_code:
                            continue
                        cand_imp_code = _inject_missing_imports(current_code, auto_imps, public=use_pub)
                        if cand_imp_code != current_code:
                            out_path.write_text(cand_imp_code, encoding="utf-8")
                            chk_imp = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
                            if chk_imp.ok or (chk_imp.returncode != 124 and chk_imp.diagnostics and len(chk_imp.diagnostics) < len(chk_full.diagnostics)):
                                vis = "public " if use_pub else ""
                                print(
                                    f"      [Bridge Staged] Auto-imported safe {vis}Mathlib module(s) {auto_imps} "
                                    f"(diags {len(chk_full.diagnostics)} -> {len(chk_imp.diagnostics)})",
                                    flush=True,
                                )
                                current_code = cand_imp_code
                                chk_full = chk_imp
                                improved_imp = True
                                break
                    if not improved_imp:
                        out_path.write_text(current_code, encoding="utf-8")
            if chk_full.ok:
                return StagedBridgeOutcome(
                    compiled_ok=True,
                    code=current_code,
                    llm_calls=llm_calls,
                    last_diag="",
                    fixed_names=fixed_names,
                    stalled_names=stalled_names,
                    has_non_theorem_error=False,
                )

            # Auto-upgrade known deprecated Mathlib imports flagged by -DwarningAsError=true
            if "has been deprecated: please replace this import by" in chk_full.combined_output:
                m_dep = re.search(
                    r"'([A-Za-z0-9_.]+)' has been deprecated: please replace this import by\s+import\s+([A-Za-z0-9_.]+)",
                    chk_full.combined_output,
                )
                if m_dep:
                    old_mod, new_mod = m_dep.group(1), m_dep.group(2)
                    if old_mod in current_code and new_mod != old_mod:
                        current_code = current_code.replace(old_mod, new_mod)
                        print(
                            f"      [Bridge Staged] Auto-replaced deprecated import `{old_mod}` -> `{new_mod}`",
                            flush=True,
                        )
                        continue

            # If full-file check timed out (rc=124), bisect & repair the hanging declaration FIRST
            # (even when earlier lines also had ordinary errors!) so every later check runs in ~1s.
            is_hanging_target = False
            if chk_full.returncode == 124:
                decls_now = parse_top_level_decls(current_code)
                hung = _bisect_hanging_decl(project_dir, rel_file, current_code, decls_now, timeout_per_probe=25)
                if hung is not None:
                    is_hanging_target = True
                    from .lean_runner import LeanDiagnostic
                    print(
                        f"      [Bridge Staged] Full check timed out; bisected hanging declaration `{hung.name}` (L{hung.start_line}..{hung.end_line})!",
                        flush=True,
                    )
                    chk_full.diagnostics = [
                        LeanDiagnostic(
                            file=rel_file,
                            line=hung.start_line,
                            col=1,
                            severity="error",
                            message=(
                                f"Declaration `{hung.name}` timed out during elaboration/kernel reduction "
                                "(likely exponential `Finset.univ : Finset (Finset (Fin N))` reduction or diverging `simp`). "
                                "Rewrite its proof cleanly without unfolding `Finset.univ` over powersets!"
                            ),
                        )
                    ]

            last_diag = format_diagnostics_for_llm(chk_full, current_code)
            err_diags = [d for d in chk_full.diagnostics if d.severity == "error"] or list(chk_full.diagnostics)
            if not err_diags:
                return StagedBridgeOutcome(
                    compiled_ok=False,
                    code=current_code,
                    llm_calls=llm_calls,
                    last_diag=last_diag,
                    fixed_names=fixed_names,
                    stalled_names=stalled_names,
                    has_non_theorem_error=True,
                )

            spans = parse_top_level_decls(current_code)

            # Map every diagnostic to its exact enclosing (or nearest adjacent) declaration span
            by_span_name: dict[str, list[Any]] = {}
            unowned_non_theorem_lines: list[int] = []
            for d in chk_full.diagnostics:
                owner: DeclSpan | None = None
                for sp in spans:
                    if sp.start_line <= d.line <= sp.end_line:
                        owner = sp
                        break
                if owner is None:
                    for sp in spans:
                        if abs(sp.start_line - d.line) <= 2 or abs(sp.end_line - d.line) <= 1:
                            owner = sp
                            break
                _repairable_kinds = {"theorem", "lemma", "def", "abbrev", "structure", "class", "inductive", "instance"}
                if owner is not None and owner.kind in _repairable_kinds:
                    by_span_name.setdefault(owner.name, []).append(d)
                elif d in err_diags:
                    unowned_non_theorem_lines.append(d.line)

            failing_spans: list[tuple[DeclSpan, list[Any]]] = [
                (sp, by_span_name[sp.name])
                for sp in spans
                if sp.kind in {"theorem", "lemma", "def", "abbrev", "structure", "class", "inductive", "instance"}
                and sp.name in by_span_name
            ]

            # Pick the first failing theorem not yet attempted (respecting target_only_names)
            target_span: DeclSpan | None = None
            span_diags: list[Any] = []
            for sp, ds in failing_spans:
                if sp.name in attempted_names:
                    continue
                if target_only_names is not None and sp.name not in target_only_names:
                    continue
                target_span = sp
                span_diags = ds
                break

            if target_span is None:
                if unowned_non_theorem_lines:
                    has_non_theorem_error = True
                break

            # If a non-theorem (import/def/namespace) error precedes this theorem, let caller handle it
            if any(ln < target_span.start_line for ln in unowned_non_theorem_lines):
                has_non_theorem_error = True
                break

            lines = current_code.splitlines()
            prefix_lines = lines[: target_span.start_line - 1]
            suffix_lines = lines[target_span.end_line :]
            prefix_text = "\n".join(prefix_lines)
            closers = compute_open_end_closers(current_code, target_span.start_line)
            if is_hanging_target:
                # Full check timed out and replaced chk_full.diagnostics with 1 synthetic error,
                # so measure the real diagnostic count in the non-hanging prefix before target_span.
                prefix_only_text = "\n".join(prefix_lines + closers) + "\n"
                prefix_path.write_text(prefix_only_text, encoding="utf-8")
                chk_prefix_base = run_lean_check_file(
                    project_dir, prefix_rel, allow_sorry=False, timeout=45
                )
                baseline_prefix_diags = (
                    len(chk_prefix_base.diagnostics) if chk_prefix_base.returncode != 124 else 0
                )
            else:
                baseline_prefix_diags = len(
                    [d for d in chk_full.diagnostics if d.line < target_span.start_line]
                )

            span_diag_text = (
                _format_filtered_diagnostics(span_diags, current_code)
                if span_diags
                else last_diag
            )
            span_mathlib_hints = ""
            try:
                dh, ms = resolve_compiler_unknowns(span_diag_text)
                mig = collect_v436_migration_hints(span_diag_text)
                span_mathlib_hints = format_grounding_context(dh, ms, migration_notes=mig)
            except Exception:
                pass

            print(
                f"      [Bridge Staged] Repairing theorem `{target_span.name}` "
                f"(L{target_span.start_line}..{target_span.end_line}, {len(span_diags) or 1} diag(s)"
                + (f", earlier_stalls={baseline_prefix_diags}" if baseline_prefix_diags else "")
                + ") ...",
                flush=True,
            )

            best_cand = target_span.text
            best_diag_n = len(span_diags) or 1
            best_first_err_rel = (
                min((max(0, d.line - target_span.start_line) for d in span_diags), default=0)
            )
            best_diag_str = span_diag_text
            best_hints = span_mathlib_hints
            best_start_line = target_span.start_line
            cur_start_line = target_span.start_line
            cur_cand = target_span.text
            cur_diag_str = span_diag_text
            cur_hints = span_mathlib_hints
            thm_fixed = False
            strategy_resets = 0
            last_strictly_improved = False

            for att in range(1, max(1, max_theorem_iters) + 1):
                do_fresh_reset = (force_fresh_reset and att == 1) or should_trigger_strategy_reset(
                    att=att,
                    reset_after=3,
                    strategy_resets=strategy_resets,
                    best_diag_count=best_diag_n,
                    reset_min_diags=1,
                    strictly_improved=last_strictly_improved,
                )
                if do_fresh_reset:
                    strategy_resets += 1
                    print(
                        f"        [{target_span.name} Att {att}/{max_theorem_iters}] Triggering Fresh Strategy Reset ...",
                        flush=True,
                    )
                step_eff = reasoning_effort or ("low" if (att <= 2 and not do_fresh_reset) else "medium")
                cur_span_view = DeclSpan(
                    kind=target_span.kind,
                    name=target_span.name,
                    start_line=cur_start_line,
                    end_line=cur_start_line + max(0, len(cur_cand.splitlines()) - 1),
                    text=cur_cand,
                )
                msgs = build_bridge_theorem_repair_messages(
                    prefix_code=prefix_text,
                    target_span=cur_span_view,
                    diagnostics_text=cur_diag_str,
                    mathlib_hints=cur_hints,
                    out_module=out_module,
                    attempt=att,
                    local_context=local_context,
                    upstream_context=upstream_context,
                    extra_instructions=extra_instructions,
                    fresh_reset=do_fresh_reset,
                )
                resp = client.chat(
                    msgs,
                    temperature=temperature,
                    max_tokens=32768,
                    reasoning_effort=step_eff,
                    progress_label=f"bridge#thm#{target_span.name}#r{att}",
                )
                llm_calls += 1
                raw_cand = extract_code_block(resp["content"], lang="lean").strip()
                if not raw_cand:
                    cur_diag_str = "Returned empty Lean code block."
                    last_strictly_improved = False
                    continue

                pf_issues, _ = static_preflight_check(raw_cand, allow_sorry=False, require_module=False)
                cc_issues = check_def_camel_case_naming(raw_cand)
                cand_clean = strip_lean_comments_and_strings(raw_cand)
                cand_clean_names = {
                    m.group(2)
                    for m in ANY_TOP_DECL_RE.finditer(cand_clean)
                }
                for m_i in _INSTANCE_DECL_RE.finditer(cand_clean):
                    if m_i.group(2):
                        cand_clean_names.add(m_i.group(2))
                if target_span.kind == "instance" and target_span.name.startswith("instance_L"):
                    if not any(_INSTANCE_DECL_RE.match(ln) for ln in cand_clean.splitlines()):
                        pf_issues.append("Missing required `instance` declaration in repaired snippet.")
                elif target_span.name not in cand_clean_names:
                    pf_issues.append(
                        f"Missing required declaration `{target_span.name}` in repaired snippet."
                    )
                if pf_issues or cc_issues:
                    cur_diag_str = "Preflight / naming issues:\n" + "\n".join(
                        f"- {x}" for x in (pf_issues + cc_issues)
                    )
                    cur_cand = best_cand
                    last_strictly_improved = False
                    continue

                # Hoist any newly requested safe imports cleanly into prefix
                hoisted_prefix, cand_body = hoist_imports(prefix_text, raw_cand, allow_public_imports=(target_span.kind not in {'theorem', 'lemma'}))
                pre_lines = hoisted_prefix.splitlines()
                cand_lines = cand_body.splitlines()
                test_file_text = "\n".join(pre_lines + cand_lines + closers) + "\n"
                prefix_path.write_text(test_file_text, encoding="utf-8")

                chk_pre = run_lean_check_file(project_dir, prefix_rel, allow_sorry=False)
                if not chk_pre.ok and chk_pre.returncode != 124:
                    missing_imps = infer_missing_safe_imports(chk_pre, test_file_text)
                    if missing_imps:
                        hoisted_prefix2 = _inject_missing_imports(hoisted_prefix, missing_imps, public=(target_span.kind not in {'theorem', 'lemma'}))
                        if hoisted_prefix2 != hoisted_prefix:
                            test_file_text2 = "\n".join(hoisted_prefix2.splitlines() + cand_lines + closers) + "\n"
                            prefix_path.write_text(test_file_text2, encoding="utf-8")
                            chk_pre2 = run_lean_check_file(project_dir, prefix_rel, allow_sorry=False)
                            if chk_pre2.ok or (chk_pre2.returncode != 124 and chk_pre2.diagnostics and len(chk_pre2.diagnostics) < len(chk_pre.diagnostics)):
                                hoisted_prefix = hoisted_prefix2
                                pre_lines = hoisted_prefix.splitlines()
                                test_file_text = test_file_text2
                                chk_pre = chk_pre2

                cand_start = len(pre_lines) + 1
                pre_diags = [d for d in chk_pre.diagnostics if d.line < cand_start]
                cand_diags = [d for d in chk_pre.diagnostics if d.line >= cand_start]

                if chk_pre.returncode == 124:
                    cand_ok = False
                elif baseline_prefix_diags == 0:
                    cand_ok = chk_pre.ok
                else:
                    cand_ok = (
                        len(cand_diags) == 0
                        and len(pre_diags) <= baseline_prefix_diags
                        and (chk_pre.ok or len(pre_diags) > 0)
                    )

                if cand_ok:
                    current_code = "\n".join(pre_lines + cand_lines + suffix_lines) + "\n"
                    out_path.write_text(current_code, encoding="utf-8")
                    attempted_names.add(target_span.name)
                    fixed_names.append(target_span.name)
                    thm_fixed = True
                    print(
                        f"      [Bridge Staged] FIXED `{target_span.name}` "
                        f"(Att {att}/{max_theorem_iters}, {chk_pre.duration_sec:.2f}s)!",
                        flush=True,
                    )
                    break

                if chk_pre.returncode == 124:
                    n_d = 1
                    d_str = (
                        f"Lean timed out checking `{target_span.name}` (rc=124). "
                        "Avoid `simpa` / `simp` unfolding large `Finset` / `powersetCard` / `Finset.univ` terms; "
                        "use direct `rw [...]` and `omega` or `exact` instead."
                    )
                    hint_src = d_str
                elif baseline_prefix_diags > 0 and cand_diags:
                    n_d = len(cand_diags)
                    d_str = _format_filtered_diagnostics(cand_diags, test_file_text)
                    hint_src = d_str
                else:
                    n_d = len(chk_pre.diagnostics) or 1
                    d_str = format_diagnostics_for_llm(chk_pre, test_file_text)
                    hint_src = chk_pre.combined_output

                h_str = ""
                try:
                    dh, ms = resolve_compiler_unknowns(hint_src)
                    mig = collect_v436_migration_hints(hint_src)
                    h_str = format_grounding_context(dh, ms, migration_notes=mig)
                except Exception:
                    pass

                active_diags = cand_diags if cand_diags else list(chk_pre.diagnostics)
                cand_first_err_rel = min(
                    (max(0, d.line - cand_start) for d in active_diags),
                    default=0,
                )
                advanced_past_blocker = cand_first_err_rel > best_first_err_rel
                print(
                    f"        [{target_span.name} Att {att}/{max_theorem_iters}] FAILED "
                    f"({n_d} diags, first_rel=+{cand_first_err_rel}, best={best_diag_n}@+{best_first_err_rel}, "
                    f"{chk_pre.duration_sec:.2f}s)",
                    flush=True,
                )
                last_strictly_improved = (
                    advanced_past_blocker
                    or (cand_first_err_rel == best_first_err_rel and n_d < best_diag_n)
                    or (n_d < best_diag_n)
                )
                if do_fresh_reset or advanced_past_blocker or n_d <= best_diag_n:
                    best_diag_n = n_d
                    best_first_err_rel = cand_first_err_rel
                    best_cand = cand_body
                    best_start_line = cand_start
                    best_diag_str = d_str
                    best_hints = h_str
                    cur_cand, cur_start_line, cur_diag_str, cur_hints = cand_body, cand_start, d_str, h_str
                else:
                    cur_cand, cur_start_line, cur_diag_str, cur_hints = best_cand, best_start_line, best_diag_str, best_hints

            if not thm_fixed:
                attempted_names.add(target_span.name)
                stalled_names.append(target_span.name)
                print(
                    f"      [Bridge Staged] STALLED `{target_span.name}` "
                    f"(best={best_diag_n} diags) — skipping to remaining theorems ...",
                    flush=True,
                )

        # Final check after pass
        out_path.write_text(current_code, encoding="utf-8")
        chk_end = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
        return StagedBridgeOutcome(
            compiled_ok=chk_end.ok,
            code=current_code,
            llm_calls=llm_calls,
            last_diag=("" if chk_end.ok else format_diagnostics_for_llm(chk_end, current_code)),
            fixed_names=fixed_names,
            stalled_names=stalled_names,
            has_non_theorem_error=has_non_theorem_error,
        )
    finally:
        if prefix_path.exists():
            try:
                prefix_path.unlink()
            except OSError:
                pass


# ---------------- Main Automated Bridge Prover ----------------



def detect_truncated_bridge_tail(code: str, finish_reason: str | None = None) -> tuple[bool, str, str]:
    """Detect if a generated BridgeCheck.lean file was truncated mid-declaration.

    Returns `(is_truncated, clean_prefix, reason)`. When truncated, `clean_prefix` drops
    only the incomplete trailing declaration while preserving all preceding valid code.
    """
    decls = parse_top_level_decls(code)
    lines = code.splitlines()
    if not decls:
        return (finish_reason == "length"), code, "empty or truncated before first declaration"
    last = decls[-1]
    last_body = "\n".join(lines[last.start_line - 1 : last.end_line])
    has_assign = ":=" in last_body or re.search(r"\bwhere\b", last_body) is not None
    unclosed_ns = (
        len(re.findall(r"^\s*namespace\s+", code, flags=re.MULTILINE))
        > len(re.findall(r"^\s*end\s+", code, flags=re.MULTILINE))
    )
    if (not has_assign) or (finish_reason == "length" and unclosed_ns):
        cut_idx = max(0, last.start_line - 1)
        # Also trim any immediately preceding docstring belonging to the truncated decl
        while cut_idx > 0 and (
            lines[cut_idx - 1].strip() == ""
            or lines[cut_idx - 1].strip().startswith(("/--", "--", "-/", "@["))
        ):
            if lines[cut_idx - 1].strip().startswith("/--"):
                cut_idx -= 1
                break
            cut_idx -= 1
        prefix = "\n".join(lines[:cut_idx]).rstrip() + "\n"
        reason = (
            f"trailing declaration `{last.name}` (L{last.start_line}..{last.end_line}) is incomplete/truncated"
            if not has_assign
            else f"response hit finish_reason=length with unclosed namespace at `{last.name}`"
        )
        return True, prefix, reason
    return False, code, ""


def build_bridge_tail_completion_messages(
    *,
    clean_prefix: str,
    local_context: str,
    upstream_context: str,
    target_decls: list[str],
    out_module: str,
    extra_instructions: str = "",
) -> list[dict[str, str]]:
    """Prompt the model to output ONLY the missing tail theorems after a truncated BridgeCheck prefix."""
    tail_excerpt = "\n".join(clean_prefix.splitlines()[-110:])
    decl_names = [d.name for d in parse_top_level_decls(clean_prefix)]
    targets_str = ", ".join(f"`{t}`" for t in target_decls) if target_decls else "(all target decls)"
    extra_block = f"\n### Additional Bridge Goals\n{extra_instructions.strip()}\n" if extra_instructions.strip() else ""
    return [
        {
            "role": "system",
            "content": (
                "You are a Lean 4.36.0 bridge-completion engineer. The earlier generation of "
                f"`{out_module}` was truncated near the end, while the prefix already compiles cleanly. "
                "Output ONLY a single ```lean ... ``` block containing the REMAINING definitions/theorems "
                "to append directly after the prefix (do NOT repeat `module`, `import`, `namespace`, or "
                "already-defined declarations; DO include closing `end <Namespace>` if a namespace is open). "
                "Zero `sorry`, zero `native_decide`, standard axioms only, camelCase defs with docstrings."
            ),
        },
        {
            "role": "user",
            "content": (
                f"Continue `{out_module}` directly after the verified prefix below.\n\n"
                f"### Already-Defined Declarations in Prefix\n{decl_names}\n\n"
                f"### Target Upstream Declarations\n{targets_str}\n"
                f"{extra_block}\n"
                f"### Local Project Theorem Signatures (`Paper.Main`)\n```lean\n{local_context[:14000]}\n```\n\n"
                f"### Tail of Existing Prefix (append directly after this)\n```lean\n{tail_excerpt}\n```\n\n"
                "Write ONLY the remaining Lean theorems/helpers needed to complete the bridge and prove the final "
                "target refutation/equivalence theorem (plus closing `end ...` if needed). Keep proofs concise and direct."
            ),
        },
    ]


def run_bridge_prover(
    *,
    project_dir: Path,
    google_files: list[Path],
    target_decls: list[str] | None = None,
    lib_name: str = "Paper",
    out_module: str = "Paper.BridgeCheck",
    local_module_filter: list[str] | None = None,
    extra_instructions: str = "",
    max_iters: int = 8,
    max_theorem_iters: int = 5,
    max_lint_iters: int = 2,
    staged: bool = True,
    model: str | None = None,
    temperature: float = 0.2,
    reasoning_effort: str | None = None,
    max_total_tokens: int = 0,
    skip_audit: bool = False,
    resume: bool = False,
    client_override: Any | None = None,
) -> dict[str, Any]:
    """Autonomously generate, compile, repair, and 5-layer audit `Paper/BridgeCheck.lean` using MiniMax-M4."""
    project_dir = project_dir.resolve()
    rel_file = str(Path(*out_module.split(".")).with_suffix(".lean"))
    out_path = project_dir / rel_file
    umbrella_path = project_dir / f"{lib_name}.lean"

    # Enforce strict post-hoc discipline: local main module(s) must already exist
    local_modules = _collect_local_paper_modules(project_dir, lib_name, exclude_rel=rel_file)
    if local_module_filter:
        allowed = set(local_module_filter)
        local_modules = [m for m in local_modules if m[0] in allowed]
    if not local_modules:
        raise RuntimeError(
            f"Refusing to run post-hoc bridge prover: no existing proved modules found under {project_dir / lib_name}"
        )

    upstream_context = extract_lean_declaration_context(google_files, target_decls=target_decls)
    if not upstream_context.strip():
        raise RuntimeError("Upstream reference context is empty; provide at least one valid --google-file.")

    client = client_override or MiniMaxClient(
        model=model,
        reasoning_effort=reasoning_effort,
        max_total_tokens=(max_total_tokens if max_total_tokens > 0 else None),
    )

    # Pre-build existing local modules so `lake env lean Paper/BridgeCheck.lean` is fast (~1-2s)
    if client_override is None:
        for mod_name, _, _ in local_modules:
            print(f"[Bridge 0/3] Ensuring local dependency `{mod_name}` is built ...", flush=True)
            b_dep = run_lake_build_target(project_dir, mod_name)
            if not b_dep.ok:
                raise RuntimeError(
                    f"Existing local dependency `{mod_name}` failed to build before bridge generation:\n"
                    f"{format_diagnostics_for_llm(b_dep, '')}"
                )

    t0 = time.monotonic()
    eff = reasoning_effort or "medium"
    init_eff = reasoning_effort or "low"
    if resume and out_path.is_file() and out_path.read_text(encoding="utf-8", errors="replace").strip():
        current_code = out_path.read_text(encoding="utf-8", errors="replace").strip() + "\n"
        print(
            f"[Bridge 1/3] Resuming existing `{out_module}` ({len(current_code)} chars) with {client.model} ...",
            flush=True,
        )
    else:
        print(
            f"[Bridge 1/3] Generating `{out_module}` with {client.model} "
            f"(local modules={[m for m, _, _ in local_modules]}, targets={target_decls or ['all']}) ...",
            flush=True,
        )
        init_msgs = build_bridge_init_messages(
            local_modules=local_modules,
            upstream_context=upstream_context,
            target_decls=list(target_decls or []),
            out_module=out_module,
            extra_instructions=extra_instructions,
        )
        resp = client.chat(
            init_msgs,
            temperature=temperature,
            max_tokens=49152,
            reasoning_effort=init_eff,
            progress_label="bridge#init",
        )
        current_code = extract_code_block(resp["content"], lang="lean").strip() + "\n"
        init_finish_reason = resp.get("finish_reason")
    if resume:
        init_finish_reason = None

    local_context = extract_compact_local_context(local_modules)
    is_trunc, clean_prefix, trunc_reason = detect_truncated_bridge_tail(
        current_code, finish_reason=init_finish_reason
    )
    if is_trunc:
        print(
            f"      [Bridge Tail Completion] Detected {trunc_reason}; completing remaining theorems from clean prefix ({len(clean_prefix)} chars) ...",
            flush=True,
        )
        tail_msgs = build_bridge_tail_completion_messages(
            clean_prefix=clean_prefix,
            local_context=local_context,
            upstream_context=upstream_context,
            target_decls=list(target_decls or []),
            out_module=out_module,
            extra_instructions=extra_instructions,
        )
        tail_resp = client.chat(
            tail_msgs,
            temperature=temperature,
            max_tokens=32768,
            reasoning_effort=eff,
            progress_label="bridge#complete_tail",
        )
        tail_code = extract_code_block(tail_resp["content"], lang="lean").strip()
        if tail_code:
            # Strip any accidentally repeated module/import header lines from continuation
            tail_lines = [
                ln for ln in tail_code.splitlines()
                if not re.match(r"^\s*(?:module|@\[expose\]\s+public\s+section|(?:public\s+)?import\s+)", ln)
            ]
            current_code = clean_prefix.rstrip() + "\n\n" + "\n".join(tail_lines).strip() + "\n"

    best_code = current_code
    best_diag_count = 10**9
    compiled_ok = False
    last_diag_text = ""
    attempts_used = 0
    stalled_theorems: list[str] = []
    fixed_theorems: list[str] = []

    for attempt in range(1, max(1, max_iters) + 1):
        attempts_used = attempt
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(current_code, encoding="utf-8")

        # 1. Static source policy + camelCase naming preflight
        pf_issues, bad_imports = static_preflight_check(current_code, allow_sorry=False)
        if bad_imports:
            sanitized_code, imp_actions = sanitize_nonexistent_mathlib_imports(current_code, bad_imports)
            if sanitized_code != current_code:
                print(
                    f"      [Bridge {attempt}/{max_iters}] Auto-sanitized nonexistent Mathlib import(s): "
                    + ", ".join(imp_actions),
                    flush=True,
                )
                current_code = sanitized_code
                out_path.write_text(current_code, encoding="utf-8")
                pf_issues, bad_imports = static_preflight_check(current_code, allow_sorry=False)
        cc_issues = check_def_camel_case_naming(current_code)
        all_pf = pf_issues + cc_issues
        if all_pf:
            last_diag_text = "Static preflight / naming violations:\n" + "\n".join(f"- {x}" for x in all_pf)
            print(
                f"      [Bridge {attempt}/{max_iters}] Preflight FAILED ({len(all_pf)} issue(s))",
                flush=True,
            )
            if attempt >= max_iters:
                break
            rep_msgs = build_bridge_repair_messages(
                current_code=current_code,
                diagnostics_text=last_diag_text,
                mathlib_hints="",
                upstream_context=upstream_context,
                out_module=out_module,
            )
            rep_resp = client.chat(
                rep_msgs,
                temperature=temperature,
                max_tokens=32768,
                reasoning_effort="low",
                progress_label=f"bridge#rep{attempt}",
            )
            current_code = extract_code_block(rep_resp["content"], lang="lean").strip() + "\n"
            continue

        # 2. Fast strict direct Lean compile check
        chk = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
        if chk.ok:
            compiled_ok = True
            best_code = current_code
            best_diag_count = 0
            print(
                f"      [Bridge {attempt}/{max_iters}] Compiled cleanly in {chk.duration_sec:.2f}s!",
                flush=True,
            )
            break

        # Record baseline best_code BEFORE staged repair so regression guard never loses it
        init_d = len(chk.diagnostics) or 1
        if init_d < best_diag_count:
            best_diag_count = init_d
            best_code = current_code

        # 2b. Per-Theorem Staged Repair with Skip-and-Continue + Fresh Strategy Reset Pass 2:
        # fixes all independent failing theorems one by one without clobbering working code!
        if staged:
            st1 = _repair_bridge_per_theorem(
                project_dir=project_dir,
                rel_file=rel_file,
                out_path=out_path,
                out_module=out_module,
                current_code=current_code,
                client=client,
                temperature=temperature,
                reasoning_effort=reasoning_effort,
                local_context=local_context,

                upstream_context=upstream_context,
                extra_instructions=extra_instructions,
                max_theorem_iters=max_theorem_iters,
            )
            current_code = st1.code
            fixed_theorems.extend(st1.fixed_names)
            stalled_theorems = list(st1.stalled_names)
            attempts_used += st1.llm_calls
            if st1.compiled_ok:
                compiled_ok = True
                best_code = current_code
                best_diag_count = 0
                print(
                    f"      [Bridge Staged] All bridge theorems compiled cleanly ({st1.llm_calls} targeted repair call(s))!",
                    flush=True,
                )
                break

            # Targeted Pass 2 ONLY on remaining stalled theorems with Fresh Strategy Reset + medium effort
            if st1.stalled_names and not st1.has_non_theorem_error:
                print(
                    f"      [Bridge Staged Pass 2] Focused Fresh-Strategy pass on {len(st1.stalled_names)} "
                    f"stalled theorem(s): {st1.stalled_names} ...",
                    flush=True,
                )
                st2 = _repair_bridge_per_theorem(
                    project_dir=project_dir,
                    rel_file=rel_file,
                    out_path=out_path,
                    out_module=out_module,
                    current_code=current_code,
                    client=client,
                    temperature=temperature,
                    reasoning_effort=reasoning_effort or "medium",
                    local_context=local_context,

                    upstream_context=upstream_context,
                    extra_instructions=extra_instructions,
                    max_theorem_iters=max_theorem_iters,
                    target_only_names=set(st1.stalled_names),
                    force_fresh_reset=True,
                )
                current_code = st2.code
                fixed_theorems.extend(st2.fixed_names)
                stalled_theorems = list(st2.stalled_names)
                attempts_used += st2.llm_calls
                if st2.compiled_ok:
                    compiled_ok = True
                    best_code = current_code
                    best_diag_count = 0
                    print(
                        f"      [Bridge Staged Pass 2] All bridge theorems compiled cleanly "
                        f"({st1.llm_calls + st2.llm_calls} total targeted repair call(s))!",
                        flush=True,
                    )
                    break

            # Re-check updated file and preserve best_code safely (never clobber a better file!)
            chk = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
            if chk.ok:
                compiled_ok = True
                best_code = current_code
                best_diag_count = 0
                break
            post_d = len(chk.diagnostics) or 1
            if post_d <= best_diag_count:
                best_diag_count = post_d
                best_code = current_code
            last_diag_text = format_diagnostics_for_llm(chk, current_code)

            # If ONLY individual theorems stalled (zero non-theorem errors), STOP cleanly instead of
            # burning slow 20KB+ monolithic rewrites that break already-passing declarations!
            if stalled_theorems and not st1.has_non_theorem_error:
                print(
                    f"      [Bridge Staged] Stopping cleanly after 2 focused passes: "
                    f"fixed={len(fixed_theorems)}, stalled={stalled_theorems} ({post_d} diag(s) remain).",
                    flush=True,
                )
                break

        diag_count = len(chk.diagnostics) or 1
        diag_text = format_diagnostics_for_llm(chk, current_code)
        last_diag_text = diag_text

        # Auto-inject missing safe non-public Mathlib imports once if detected
        missing_imps = infer_missing_safe_imports(chk, current_code)
        if missing_imps:
            patched = _inject_missing_imports(current_code, missing_imps)
            if patched != current_code:
                out_path.write_text(patched, encoding="utf-8")
                chk2 = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
                if chk2.ok:
                    current_code = patched
                    best_code = patched
                    best_diag_count = 0
                    compiled_ok = True
                    print(
                        f"      [Bridge {attempt}/{max_iters}] Auto-imported {missing_imps} -> compiled cleanly!",
                        flush=True,
                    )
                    break
                if len(chk2.diagnostics) < diag_count:
                    current_code = patched
                    chk = chk2
                    diag_count = len(chk2.diagnostics) or 1
                    diag_text = format_diagnostics_for_llm(chk2, patched)
                    last_diag_text = diag_text

        # Best-candidate regression guard
        if diag_count <= best_diag_count:
            best_diag_count = diag_count
            best_code = current_code
            repair_base = current_code
        else:
            print(
                f"      [Bridge {attempt}/{max_iters}] Regression guard: reverting repair base to best {best_diag_count}-diag candidate.",
                flush=True,
            )
            repair_base = best_code

        # Dynamic Mathlib v4.36.0 hints
        mathlib_hints = ""
        try:
            decl_hits, mod_sugs = resolve_compiler_unknowns(chk.combined_output)
            mig = collect_v436_migration_hints(chk.combined_output)
            mathlib_hints = format_grounding_context(decl_hits, mod_sugs, migration_notes=mig)
        except Exception:
            pass

        print(
            f"      [Bridge {attempt}/{max_iters}] Lean check FAILED ({diag_count} diags, best={best_diag_count}, {chk.duration_sec:.2f}s)",
            flush=True,
        )
        if attempt >= max_iters:
            break

        rep_msgs = build_bridge_repair_messages(
            current_code=repair_base,
            diagnostics_text=diag_text,
            mathlib_hints=mathlib_hints,
            upstream_context=upstream_context,
            out_module=out_module,
        )
        rep_resp = client.chat(
            rep_msgs,
            temperature=temperature,
            max_tokens=32768,
            reasoning_effort=eff,
            progress_label=f"bridge#rep{attempt}",
        )
        current_code = extract_code_block(rep_resp["content"], lang="lean").strip() + "\n"

    if not compiled_ok:
        out_path.write_text(best_code, encoding="utf-8")
        return {
            "passed": False,
            "compiled": False,
            "module": out_module,
            "bridge_file": str(out_path),
            "attempts": attempts_used,
            "duration_sec": round(time.monotonic() - t0, 2),
            "usage": client.usage_summary(),
            "error": f"Failed to compile {out_module} after {attempts_used} attempts.",
            "fixed_theorems": fixed_theorems,
            "stalled_theorems": stalled_theorems,
            "last_diagnostics": last_diag_text,
        }

    # Verify `lake build <out_module>` so lakefile.toml linters (longLine, flexible, warningAsError)
    # are enforced and repaired automatically even when `lake env lean` passed.
    if client_override is None:
        max_lb_rounds = max(5, max_lint_iters * 2)
        for lb_round in range(1, max_lb_rounds + 2):
            b_mod = run_lake_build_target(project_dir, out_module)
            if b_mod.ok:
                break
            b_diags = [
                d for d in (b_mod.diagnostics or [])
                if str(getattr(d, "severity", "error")).lower() == "error"
            ] or (b_mod.diagnostics or [])
            if lb_round > max_lb_rounds or not b_diags:
                return {
                    "passed": False,
                    "compiled": False,
                    "module": out_module,
                    "bridge_file": str(out_path),
                    "attempts": attempts_used,
                    "duration_sec": round(time.monotonic() - t0, 2),
                    "usage": client.usage_summary(),
                    "error": f"`lake build {out_module}` failed lakefile linter/strict check.",
                    "last_diagnostics": format_diagnostics_for_llm(b_mod, current_code),
                }
            target_line = getattr(b_diags[0], "line", 1) or 1
            decls_now = parse_top_level_decls(current_code)
            enclosing = next(
                (d for d in decls_now if d.start_line <= target_line <= d.end_line),
                None,
            )
            if enclosing is None:
                return {
                    "passed": False,
                    "compiled": False,
                    "module": out_module,
                    "bridge_file": str(out_path),
                    "attempts": attempts_used,
                    "duration_sec": round(time.monotonic() - t0, 2),
                    "usage": client.usage_summary(),
                    "error": f"`lake build {out_module}` failed outside a top-level declaration.",
                    "last_diagnostics": format_diagnostics_for_llm(b_mod, current_code),
                }
            decl_name = enclosing.name
            decl_lines = current_code.splitlines()
            prefix_code = "\n".join(decl_lines[: enclosing.start_line - 1])
            print(
                f"      [Bridge LakeBuild Lint {lb_round}/{max_lb_rounds}] Repairing `{decl_name}` "
                f"(L{enclosing.start_line}..{enclosing.end_line}, {len(b_diags)} diag(s)) ...",
                flush=True,
            )
            diag_txt = format_diagnostics_for_llm(b_mod, current_code)
            attempts_used += 1
            rep = client.chat(
                build_bridge_theorem_repair_messages(
                    prefix_code=prefix_code,
                    target_span=enclosing,
                    diagnostics_text=diag_txt,
                    mathlib_hints=(
                        "Fix ONLY the reported lakefile.toml linter/build error(s) "
                        "(e.g. wrap lines >100 chars cleanly, replace non-terminal `simp` with `simp only`, "
                        "remove unused vars) while keeping the declaration signature and proof valid."
                    ),
                    out_module=out_module,
                    attempt=lb_round,
                ),
                temperature=temperature,
                max_tokens=16384,
                reasoning_effort="low",
                progress_label=f"bridge#lakelint#{decl_name}#r{lb_round}",
            )
            cand_snip = extract_code_block(rep["content"], lang="lean").strip()
            if cand_snip:
                new_lines = (
                    decl_lines[: enclosing.start_line - 1]
                    + cand_snip.splitlines()
                    + decl_lines[enclosing.end_line :]
                )
                current_code = "\n".join(new_lines).rstrip() + "\n"
                best_code = current_code
                out_path.write_text(current_code, encoding="utf-8")

    # Register in umbrella Paper.lean and run full build + 5-layer audit (with linter polish loop)
    if umbrella_path.exists() or not skip_audit:
        print(f"[Bridge 2/3] Registering `{out_module}` in `{umbrella_path.name}` and running strict build ...", flush=True)
        ensure_umbrella_import(umbrella_path, out_module)

    audit: dict[str, Any] = {"passed": True, "skipped": True}
    if not skip_audit:
        for lint_round in range(0, max(0, max_lint_iters) + 1):
            b_full = run_lake_build(project_dir, lib_name=lib_name)
            if not b_full.ok:
                return {
                    "passed": False,
                    "compiled": False,
                    "module": out_module,
                    "bridge_file": str(out_path),
                    "attempts": attempts_used,
                    "duration_sec": round(time.monotonic() - t0, 2),
                    "usage": client.usage_summary(),
                    "error": "Full lake build failed after registering BridgeCheck.",
                    "last_diagnostics": format_diagnostics_for_llm(b_full, current_code),
                }

            print(f"[Bridge 3/3] Running 5-layer compliance audit (round {lint_round + 1}) ...", flush=True)
            audit = run_compliance_audit(project_dir, skip_build=True, skip_linter=False)
            if audit.get("passed"):
                break

            linter_issues = ((audit.get("linter_audit") or {}).get("issues") or [])
            if lint_round >= max_lint_iters or not linter_issues:
                break

            lint_diag = "Official Lean/Batteries linter issues:\n" + "\n".join(
                json.dumps(iss, ensure_ascii=False) for iss in linter_issues[:25]
            )
            print(
                f"      [Bridge Lint Polish {lint_round + 1}/{max_lint_iters}] Fixing {len(linter_issues)} linter issue(s) ...",
                flush=True,
            )
            rep_msgs = build_bridge_repair_messages(
                current_code=current_code,
                diagnostics_text=lint_diag,
                mathlib_hints="",
                upstream_context=upstream_context,
                out_module=out_module,
                is_linter_pass=True,
            )
            rep_resp = client.chat(
                rep_msgs,
                temperature=temperature,
                max_tokens=32768,
                reasoning_effort=eff,
                progress_label=f"bridge#lint{lint_round + 1}",
            )
            candidate = extract_code_block(rep_resp["content"], lang="lean").strip() + "\n"
            pf_issues, _ = static_preflight_check(candidate, allow_sorry=False)
            if not pf_issues:
                out_path.write_text(candidate, encoding="utf-8")
                chk_l = run_lean_check_file(project_dir, rel_file, allow_sorry=False)
                if chk_l.ok:
                    current_code = candidate
                    best_code = candidate
                else:
                    # Revert if polish broke compile
                    out_path.write_text(best_code, encoding="utf-8")

    passed = bool(compiled_ok and audit.get("passed", False))
    result = {
        "passed": passed,
        "compiled": compiled_ok,
        "module": out_module,
        "bridge_file": str(out_path),
        "attempts": attempts_used,
        "duration_sec": round(time.monotonic() - t0, 2),
        "usage": client.usage_summary(),
        "audit": audit,
    }
    print(
        f"=== BRIDGE DONE: {out_module} | Passed: {passed} | Attempts: {attempts_used} | "
        f"Tokens: {client.usage_summary().get('total_tokens', 0)} ===",
        flush=True,
    )
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Post-hoc automated BridgeCheck prover (`python -m pipeline bridge`)."
    )
    parser.add_argument("--project", type=Path, required=True, help="Path to an already-proved Lean 4 paper project")
    parser.add_argument(
        "--google-file",
        type=Path,
        action="append",
        required=True,
        help="Upstream reference Lean 4 file (repeatable, e.g. ThickeningAndOutlook.lean + TropicalTorus.lean)",
    )
    parser.add_argument(
        "--target-decl",
        action="append",
        default=[],
        help="Target upstream declaration name(s) to mirror & bridge verbatim (repeatable)",
    )
    parser.add_argument("--lib-name", default="Paper", help="Lean library root name (default: Paper)")
    parser.add_argument("--out-module", default="Paper.BridgeCheck", help="Output bridge module (default: Paper.BridgeCheck)")
    parser.add_argument("--local-module", action="append", default=[], help="Restrict local proved modules loaded into context/built (repeatable)")
    parser.add_argument("--instructions", default="", help="Optional extra mathematical bridge instructions")
    parser.add_argument("--max-iters", type=int, default=8, help="Max monolithic fallback repair attempts (default: 8)")
    parser.add_argument("--max-theorem-iters", type=int, default=5, help="Max repair attempts per failing theorem in staged mode (default: 5)")
    parser.add_argument("--monolithic", action="store_true", help="Disable per-theorem staged repair and rewrite full file each round")
    parser.add_argument("--max-lint-iters", type=int, default=2, help="Max official-linter polish rounds (default: 2)")
    parser.add_argument("--model", default=None, help="Override LLM model")
    parser.add_argument("--temperature", type=float, default=0.2, help="Sampling temperature")
    parser.add_argument("--reasoning-effort", default=None, help="Optional reasoning effort")
    parser.add_argument("--max-total-tokens", type=int, default=0, help="Optional cumulative token budget cap")
    parser.add_argument("--skip-audit", action="store_true", help="Skip final 5-layer audit_lean.py gate")
    parser.add_argument("--resume", action="store_true", help="Resume compiler repair from existing BridgeCheck.lean")
    args = parser.parse_args(argv)

    res = run_bridge_prover(
        project_dir=args.project,
        google_files=args.google_file,
        target_decls=args.target_decl,
        lib_name=args.lib_name,
        out_module=args.out_module,
        local_module_filter=args.local_module or None,
        extra_instructions=args.instructions,
        max_iters=args.max_iters,
        max_theorem_iters=args.max_theorem_iters,
        staged=not args.monolithic,
        max_lint_iters=args.max_lint_iters,
        model=args.model,
        temperature=args.temperature,
        reasoning_effort=args.reasoning_effort,
        max_total_tokens=args.max_total_tokens,
        skip_audit=args.skip_audit,
        resume=args.resume,
    )
    out_rep = args.project.resolve() / ".source" / "bridge_report.json"
    out_rep.parent.mkdir(parents=True, exist_ok=True)
    out_rep.write_text(json.dumps(res, indent=2, ensure_ascii=False), encoding="utf-8")
    return 0 if res.get("passed") else 1


if __name__ == "__main__":
    raise SystemExit(main())
