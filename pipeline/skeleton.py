"""Skeleton item-slot parser, import hoister, and signature-locked per-lemma splicer."""

from __future__ import annotations

import dataclasses
import re

from pipeline.lean_runner import (
    static_preflight_check,
    strip_lean_comments_and_strings,
)

ITEM_START_RE = re.compile(r"^\s*--\s*<<ITEM:([A-Za-z0-9_.\-]+)>>\s*$")
ITEM_END_RE = re.compile(r"^\s*--\s*<</ITEM:([A-Za-z0-9_.\-]+)>>\s*$")
IMPORT_LINE_RE = re.compile(r"^\s*(?:public\s+|private\s+)?import\s+[A-Za-z0-9_.']+\s*$")

# Matches a public (non-private) theorem / lemma / proposition / corollary declaration header
DECL_START_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:protected\s+|noncomputable\s+)*"
    r"(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)
ANY_TOP_DECL_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)


@dataclasses.dataclass
class ItemSlot:
    item_id: str
    decl_name: str
    signature_header: str
    signature_norm: str
    block_text: str
    start_line: int  # 1-indexed line of `-- <<ITEM:...>>`
    end_line: int    # 1-indexed line of `-- <</ITEM:...>>`
    has_sorry: bool


def normalize_signature(sig: str) -> str:
    """Whitespace-normalized form of a Lean theorem/lemma header (up to `:=`)."""
    cleaned = strip_lean_comments_and_strings(sig)
    return re.sub(r"\s+", " ", cleaned).strip()


def extract_primary_signature(block_text: str) -> tuple[str, str, str]:
    """Extract `(decl_name, raw_header_before_assign, normalized_header)` for the main public
    theorem/lemma inside a marked item block (skipping any `private` helper lemmas above it)."""
    cleaned = strip_lean_comments_and_strings(block_text)
    matches = list(DECL_START_RE.finditer(cleaned))
    if not matches:
        return "", "", ""
    # Take the LAST non-private theorem/lemma in the block (helpers precede the main theorem)
    m = matches[-1]
    decl_name = m.group(2)
    start_pos = m.start()
    assign_pos = cleaned.find(":=", m.end())
    if assign_pos == -1:
        raw_hdr = block_text[start_pos:].strip()
    else:
        raw_hdr = block_text[start_pos:assign_pos].strip()
    return decl_name, raw_hdr, normalize_signature(raw_hdr)


def parse_item_slots(code: str) -> list[ItemSlot]:
    """Parse all `-- <<ITEM:id>> ... -- <</ITEM:id>>` slots in order."""
    lines = code.splitlines()
    slots: list[ItemSlot] = []
    cur_id: str | None = None
    cur_start = 0
    cur_lines: list[str] = []

    for idx, line in enumerate(lines, start=1):
        m_start = ITEM_START_RE.match(line)
        if m_start:
            cur_id = m_start.group(1)
            cur_start = idx
            cur_lines = []
            continue
        m_end = ITEM_END_RE.match(line)
        if m_end and cur_id is not None and m_end.group(1) == cur_id:
            block_text = "\n".join(cur_lines)
            decl_name, raw_hdr, norm_hdr = extract_primary_signature(block_text)
            cleaned_block = strip_lean_comments_and_strings(block_text)
            has_sorry = bool(re.search(r"\bsorry\b", cleaned_block))
            if not decl_name and not has_sorry:
                cur_id = None
                cur_lines = []
                continue
            slots.append(
                ItemSlot(
                    item_id=cur_id,
                    decl_name=decl_name,
                    signature_header=raw_hdr,
                    signature_norm=norm_hdr,
                    block_text=block_text,
                    start_line=cur_start,
                    end_line=idx,
                    has_sorry=has_sorry,
                )
            )
            cur_id = None
            cur_lines = []
            continue
        if cur_id is not None:
            cur_lines.append(line)
    return slots



def _find_decl_block_start_line(block_text: str, target_decl: str) -> int | None:
    """Return 0-indexed line in `block_text` where `target_decl` (including any immediately
    attached docstring or `--` comment directly above it) begins, or None if not found."""
    if not target_decl:
        return None
    cleaned = strip_lean_comments_and_strings(block_text)
    matches = [m for m in DECL_START_RE.finditer(cleaned) if m.group(2) == target_decl]
    if not matches:
        return None
    m = matches[-1]
    decl_line = cleaned[: m.start()].count("\n")
    lines = block_text.splitlines()
    idx = decl_line
    # Walk backward over an immediately attached `/-- ... -/` docstring or `--` comment block
    while idx > 0:
        prev = lines[idx - 1].strip()
        if not prev:
            break
        if prev.startswith("--"):
            idx -= 1
            continue
        if prev.endswith("-/"):
            j = idx - 1
            found_doc = False
            while j >= 0:
                s = lines[j].strip()
                if s.startswith("/--"):
                    found_doc = True
                    break
                if s.startswith("/-"):
                    break
                j -= 1
            if found_doc:
                idx = j
                continue
        break
    return idx


def _preserve_leading_slot_prefix(
    original_block: str,
    candidate_body: str,
    target_decl: str,
) -> str:
    """If an `-- <<ITEM:...>>` slot in the skeleton mistakenly contains shared leading
    `def`/`abbrev`/`structure`/`theorem` declarations before `target_decl`, and the solver's
    per-item replacement outputs only `target_decl`, preserve those leading declarations
    instead of deleting them and breaking downstream references."""
    start_idx = _find_decl_block_start_line(original_block, target_decl)
    if start_idx is None or start_idx <= 0:
        return candidate_body
    orig_lines = original_block.splitlines()
    leading_prefix = "\n".join(orig_lines[:start_idx]).strip()
    if not leading_prefix:
        return candidate_body

    lead_clean = strip_lean_comments_and_strings(leading_prefix)
    lead_decls = [m.group(2) for m in ANY_TOP_DECL_RE.finditer(lead_clean)]
    if not lead_decls:
        return candidate_body

    cand_clean = strip_lean_comments_and_strings(candidate_body)
    cand_decls = {m.group(2) for m in ANY_TOP_DECL_RE.finditer(cand_clean)}
    if any(name not in cand_decls for name in lead_decls):
        return leading_prefix + "\n\n" + candidate_body.lstrip()
    return candidate_body


def hoist_leading_defs_outside_item_markers(code: str) -> str:
    """Move any non-`sorry` leading `def`/`abbrev`/`structure`/helper declarations trapped
    inside an `-- <<ITEM:id>>` block immediately above `-- <<ITEM:id>>`."""
    slots = parse_item_slots(code)
    if not slots:
        return code
    lines = code.splitlines()
    changed = False
    for slot in reversed(slots):
        if not slot.decl_name:
            continue
        start_idx = _find_decl_block_start_line(slot.block_text, slot.decl_name)
        if start_idx is None or start_idx <= 0:
            continue
        block_lines = slot.block_text.splitlines()
        leading_lines = block_lines[:start_idx]
        leading_text = "\n".join(leading_lines).strip()
        if not leading_text:
            continue
        lead_clean = strip_lean_comments_and_strings(leading_text)
        if re.search(r"\bsorry\b", lead_clean):
            continue
        if not ANY_TOP_DECL_RE.search(lead_clean):
            continue
        tail_lines = block_lines[start_idx:]
        marker_line = lines[slot.start_line - 1]
        replacement = (
            leading_text.splitlines()
            + [""]
            + [marker_line]
            + tail_lines
        )
        lines[slot.start_line - 1 : slot.end_line - 1] = replacement
        changed = True
    if not changed:
        return code
    return "\n".join(lines) + ("\n" if code.endswith("\n") else "")


def ensure_item_markers(code: str) -> str:
    """Ensure every top-level theorem/lemma containing `sorry` is wrapped in `-- <<ITEM:...>>`.

    If the skeleton already marks all `sorry` declarations, returns `code` unchanged.
    Otherwise, wraps any unmarked top-level `theorem`/`lemma` containing `sorry`.
    """
    existing = parse_item_slots(code)
    covered_ranges = [(s.start_line, s.end_line) for s in existing]
    used_ids = {s.item_id for s in existing}

    def is_covered(line_no: int) -> bool:
        return any(a <= line_no <= b for a, b in covered_ranges)

    cleaned = strip_lean_comments_and_strings(code)
    lines = code.splitlines()
    clean_lines = cleaned.splitlines()

    # Locate top-level declaration starts (1-indexed)
    decl_starts: list[tuple[int, str, str]] = []
    for i, cline in enumerate(clean_lines, start=1):
        if re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|end)\b", cline):
            m = re.match(
                r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b",
                cline,
            )
            kind = m.group(1) if m else "other"
            name = m.group(2) if m else ""
            decl_starts.append((i, kind, name))

    if not decl_starts:
        return code

    # Identify unmarked theorem/lemma spans that contain `sorry`
    wraps: list[tuple[int, int, str]] = []
    for idx, (start_ln, kind, name) in enumerate(decl_starts):
        if kind not in ("theorem", "lemma") or is_covered(start_ln):
            continue
        end_ln = decl_starts[idx + 1][0] - 1 if idx + 1 < len(decl_starts) else len(lines)
        # Trim trailing blank lines or existing item markers from span
        while end_ln > start_ln and (
            not lines[end_ln - 1].strip()
            or ITEM_START_RE.match(lines[end_ln - 1])
            or ITEM_END_RE.match(lines[end_ln - 1])
            or lines[end_ln - 1].strip().startswith("/-!")
            or lines[end_ln - 1].strip().startswith("/--")
        ):
            end_ln -= 1
        span_clean = "\n".join(clean_lines[start_ln - 1 : end_ln])
        if re.search(r"\bsorry\b", span_clean):
            base_id = f"auto_{name}" if name else f"auto_{start_ln}"
            item_id = base_id
            suffix = 2
            while item_id in used_ids:
                item_id = f"{base_id}_{suffix}"
                suffix += 1
            used_ids.add(item_id)
            wraps.append((start_ln, end_ln, item_id))

    if not wraps:
        return hoist_leading_defs_outside_item_markers(code)

    out_lines = list(lines)
    for start_ln, end_ln, item_id in reversed(wraps):
        out_lines.insert(end_ln, f"-- <</ITEM:{item_id}>>")
        out_lines.insert(start_ln - 1, f"-- <<ITEM:{item_id}>>")
    marked = "\n".join(out_lines) + ("\n" if code.endswith("\n") else "")
    return hoist_leading_defs_outside_item_markers(marked)


def add_private_imports(file_code: str, modules: list[str]) -> tuple[str, list[str]]:
    """Insert deduplicated non-public `import <Mod>` lines into `file_code`'s import header.

    Returns `(updated_file_code, actually_added_modules)`. Never emits `public import` or `import all`.
    """
    if not modules:
        return file_code, []

    file_lines = file_code.splitlines()
    existing_mods: set[str] = set()
    last_import_idx = -1
    module_idx = -1
    for i, fl in enumerate(file_lines):
        if re.match(r"^\s*module\b", fl):
            module_idx = i
        m = re.match(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.']+)\b", fl)
        if m:
            existing_mods.add(m.group(1))
            last_import_idx = i

    added_mods: list[str] = []
    to_add: list[str] = []
    for raw in modules:
        mod = raw.strip()
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.']*", mod):
            continue
        if mod not in existing_mods:
            existing_mods.add(mod)
            added_mods.append(mod)
            # Proof-only imports must stay non-public `import <Mod>` (avoid widening public API)
            to_add.append(f"import {mod}")

    if not to_add:
        return file_code, []

    insert_at = (
        (last_import_idx + 1)
        if last_import_idx != -1
        else (module_idx + 1 if module_idx != -1 else 0)
    )
    new_file_lines = file_lines[:insert_at] + to_add + file_lines[insert_at:]
    return (
        "\n".join(new_file_lines) + ("\n" if file_code.endswith("\n") else ""),
        added_mods,
    )


def prepend_imports_to_snippet(snippet_code: str, modules: list[str]) -> str:
    """Prepend missing `import <Mod>` lines to the top of a Stage-B item snippet so re-splicing preserves them."""
    if not modules:
        return snippet_code
    existing: set[str] = set()
    for line in snippet_code.splitlines():
        m = re.match(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.']+)\b", line)
        if m:
            existing.add(m.group(1))
    header = [
        f"import {m.strip()}"
        for m in modules
        if re.fullmatch(r"[A-Za-z][A-Za-z0-9_.']*", m.strip()) and m.strip() not in existing
    ]
    if not header:
        return snippet_code
    return "\n".join(header) + "\n" + snippet_code.lstrip("\n")


def hoist_imports(
    file_code: str, snippet_code: str, *, allow_public_imports: bool = False
) -> tuple[str, str]:
    """Extract leading `import` lines from a per-lemma snippet and insert new ones into `file_code`.

    When `allow_public_imports=True` (used for repairing `public` defs/structures inside Lean 4.36
    `module` files), any `public import M` emitted by the snippet is preserved as `public import M`
    (upgrading an existing private `import M` if present).
    """
    snip_lines = snippet_code.splitlines()
    private_mods: list[str] = []
    public_mods: list[str] = []
    body_lines: list[str] = []
    in_header = True

    for line in snip_lines:
        s = line.strip()
        if in_header and (not s or (s.startswith("--") and not SUB_START_RE.match(line) and not SUB_END_RE.match(line)) or IMPORT_LINE_RE.match(line)):
            if IMPORT_LINE_RE.match(line):
                m = re.match(r"^(public\s+|private\s+)?import\s+([A-Za-z0-9_.']+)\b", s)
                if m:
                    is_pub = bool(m.group(1) and m.group(1).strip() == "public")
                    mod = m.group(2)
                    if allow_public_imports and is_pub:
                        public_mods.append(mod)
                    else:
                        private_mods.append(mod)
            elif body_lines:
                body_lines.append(line)
        else:
            in_header = False
            body_lines.append(line)

    clean_body = "\n".join(body_lines).strip()
    if not private_mods and not public_mods:
        return file_code, clean_body

    updated_file = file_code
    if private_mods:
        updated_file, _ = add_private_imports(updated_file, private_mods)
    if public_mods:
        lines = updated_file.splitlines()
        new_lines: list[str] = []
        present_pub: set[str] = set()
        for ln in lines:
            st = ln.strip()
            upgraded = False
            for mod in public_mods:
                if st == f"public import {mod}":
                    present_pub.add(mod)
                elif st == f"import {mod}":
                    new_lines.append(f"public import {mod}")
                    present_pub.add(mod)
                    upgraded = True
                    break
            if not upgraded:
                new_lines.append(ln)
        to_insert = [f"public import {m}" for m in public_mods if m not in present_pub]
        if to_insert:
            last_imp = -1
            for i, ln in enumerate(new_lines):
                st = ln.strip()
                if st.startswith("import ") or st.startswith("public import "):
                    last_imp = i
            insert_at = (last_imp + 1) if last_imp != -1 else (1 if new_lines and new_lines[0].strip() == "module" else 0)
            new_lines = new_lines[:insert_at] + to_insert + new_lines[insert_at:]
        updated_file = "\n".join(new_lines) + ("\n" if updated_file.endswith("\n") else "")
    return updated_file, clean_body


def splice_item_proof(
    file_code: str,
    item_id: str,
    candidate_snippet: str,
    *,
    locked_decl_name: str | None = None,
    locked_signature_norm: str | None = None,
    enforce_signature_lock: bool = True,
    allow_sorry: bool = False,
) -> tuple[str | None, list[str], dict[str, list[str]]]:
    """Validate and splice a single item's proof into `file_code`.

    Returns `(new_file_code_or_None, issues, bad_import_suggestions)`.
    """
    if not candidate_snippet.strip():
        return None, ["LLM returned an empty proof snippet (likely truncated during reasoning)."], {}

    # 1. Check candidate snippet for forbidden tokens (`sorry`, `admit`, `native_decide`, custom `axiom`, ...)
    issues, bad_imp_map = static_preflight_check(
        candidate_snippet, allow_sorry=allow_sorry, require_module=False
    )

    # 2. Hoist imports cleanly
    updated_file, clean_body = hoist_imports(file_code, candidate_snippet)

    # 3. Locate the target slot in `updated_file`
    slots = parse_item_slots(updated_file)
    target = next((s for s in slots if s.item_id == item_id), None)
    if target is None:
        issues.append(f"Internal error: item marker `-- <<ITEM:{item_id}>>` not found in file.")
        return None, issues, bad_imp_map

    # 4. Enforce Signature Lock so solver cannot weaken/alter the locked theorem statement
    if enforce_signature_lock:
        expected_name = locked_decl_name or target.decl_name
        expected_norm = locked_signature_norm or target.signature_norm
        cand_name, _, cand_norm = extract_primary_signature(clean_body)
        if expected_name and cand_name != expected_name:
            issues.append(
                f"Signature lock violation for `{item_id}`: expected public declaration `{expected_name}`, "
                f"but found `{cand_name or '(none)'}`. Keep the exact locked theorem signature."
            )
        elif expected_norm and cand_norm != expected_norm:
            issues.append(
                f"Signature lock violation for `{item_id}` (`{expected_name}`): theorem signature was modified.\n"
                f"Expected: `{expected_norm}`\nFound:    `{cand_norm}`\n"
                f"Do NOT change any binder, hypothesis, or conclusion of `{expected_name}`."
            )

    if issues:
        return None, issues, bad_imp_map

    # 5. Preserve any shared leading declarations inside the slot if the solver returned only target decl
    effective_decl = locked_decl_name or target.decl_name
    final_body = _preserve_leading_slot_prefix(target.block_text, clean_body, effective_decl)

    # 6. Splice replacement strictly inside `-- <<ITEM:item_id>> ... -- <</ITEM:item_id>>`
    lines = updated_file.splitlines()
    new_lines = (
        lines[: target.start_line]
        + final_body.splitlines()
        + lines[target.end_line - 1 :]
    )
    return "\n".join(new_lines) + "\n", [], {}


def strip_item_markers(code: str) -> str:
    """Remove all `-- <<ITEM:...>>` and `-- <</ITEM:...>>` lines for final clean delivery."""
    kept = [
        line
        for line in code.splitlines()
        if not ITEM_START_RE.match(line) and not ITEM_END_RE.match(line)
    ]
    return "\n".join(kept).rstrip() + "\n"


def extract_public_signatures_map(code: str) -> dict[str, str]:
    """Return `{decl_name: normalized_signature}` for all non-private theorems/lemmas in `code`."""
    cleaned = strip_lean_comments_and_strings(code)
    matches = list(DECL_START_RE.finditer(cleaned))
    out: dict[str, str] = {}
    for idx, m in enumerate(matches):
        decl_name = m.group(2)
        end_bound = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
        assign_pos = cleaned.find(":=", m.end(), end_bound)
        if assign_pos == -1:
            raw_hdr = cleaned[m.start() : end_bound].strip()
        else:
            raw_hdr = cleaned[m.start() : assign_pos].strip()
        out[decl_name] = normalize_signature(raw_hdr)
    return out


def verify_locked_signatures_in_file(
    code: str, locked_signatures: list[tuple[str, str]]
) -> list[str]:
    """Verify every `(decl_name, expected_norm_sig)` still exists with identical normalized signature
    in `code` (used to guard Stage C strict-mode polish against weakening theorems)."""
    if not locked_signatures:
        return []
    found = extract_public_signatures_map(code)
    issues: list[str] = []
    for decl_name, expected_sig in locked_signatures:
        if not decl_name:
            continue
        if decl_name not in found:
            issues.append(f"Locked declaration `{decl_name}` disappeared during strict polish.")
        elif expected_sig and found[decl_name] != expected_sig:
            issues.append(
                f"Signature Lock violation during strict polish on `{decl_name}`: "
                f"expected `{expected_sig[:180]}`, got `{found[decl_name][:180]}`."
            )
    return issues


# ---------------- v0.5 Sub-Lemma Auto-Decomposition Helpers ----------------

SUB_START_RE = re.compile(r"^\s*--\s*<<SUB:([A-Za-z0-9_.\-]+)>>\s*$")
SUB_END_RE = re.compile(r"^\s*--\s*<</SUB:([A-Za-z0-9_.\-]+)>>\s*$")
ANY_THM_START_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
    r"(theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)\b"
)


def extract_any_primary_signature(block_text: str) -> tuple[str, str, str]:
    """Extract `(decl_name, raw_header_before_assign, normalized_header)` for either a `private`
    or public theorem/lemma inside a `-- <<SUB:...>>` sub-slot."""
    cleaned = strip_lean_comments_and_strings(block_text)
    matches = list(ANY_THM_START_RE.finditer(cleaned))
    if not matches:
        return "", "", ""
    m = matches[-1]
    decl_name = m.group(2)
    start_pos = m.start()
    assign_pos = cleaned.find(":=", m.end())
    if assign_pos == -1:
        raw_hdr = block_text[start_pos:].strip()
    else:
        raw_hdr = block_text[start_pos:assign_pos].strip()
    return decl_name, raw_hdr, normalize_signature(raw_hdr)


def parse_sub_slots(item_block: str) -> list[ItemSlot]:
    """Parse all `-- <<SUB:id>> ... -- <</SUB:id>>` slots inside a decomposed item block."""
    lines = item_block.splitlines()
    slots: list[ItemSlot] = []
    cur_id: str | None = None
    cur_start = 0
    cur_lines: list[str] = []

    for idx, line in enumerate(lines, start=1):
        ms = SUB_START_RE.match(line)
        if ms:
            cur_id = ms.group(1)
            cur_start = idx
            cur_lines = []
            continue
        me = SUB_END_RE.match(line)
        if me and cur_id is not None and me.group(1) == cur_id:
            block_text = "\n".join(cur_lines)
            decl_name, raw_hdr, norm_hdr = extract_any_primary_signature(block_text)
            cleaned_block = strip_lean_comments_and_strings(block_text)
            has_sorry = bool(re.search(r"\bsorry\b", cleaned_block))
            if decl_name or has_sorry:
                slots.append(
                    ItemSlot(
                        item_id=cur_id,
                        decl_name=decl_name,
                        signature_header=raw_hdr,
                        signature_norm=norm_hdr,
                        block_text=block_text,
                        start_line=cur_start,
                        end_line=idx,
                        has_sorry=has_sorry,
                    )
                )
            cur_id = None
            cur_lines = []
            continue
        if cur_id is not None:
            cur_lines.append(line)
    return slots


def ensure_sub_markers(item_block: str) -> str:
    """Ensure every `private` or public theorem/lemma containing `sorry` inside `item_block`
    is wrapped in `-- <<SUB:...>> ... -- <</SUB:...>>` markers."""
    existing = parse_sub_slots(item_block)
    covered = [(s.start_line, s.end_line) for s in existing]
    used_ids = {s.item_id for s in existing}

    def is_cov(ln: int) -> bool:
        return any(a <= ln <= b for a, b in covered)

    cleaned = strip_lean_comments_and_strings(item_block)
    lines = item_block.splitlines()
    clean_lines = cleaned.splitlines()

    decl_starts: list[tuple[int, str, str]] = []
    for i, cline in enumerate(clean_lines, start=1):
        m = re.match(
            r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_.']*)\b",
            cline,
        )
        if m:
            decl_starts.append((i, m.group(1), m.group(2)))

    if not decl_starts:
        return item_block

    wraps: list[tuple[int, int, str]] = []
    for idx, (start_ln, kind, name) in enumerate(decl_starts):
        if kind not in ("theorem", "lemma") or is_cov(start_ln):
            continue
        end_ln = decl_starts[idx + 1][0] - 1 if idx + 1 < len(decl_starts) else len(lines)
        while end_ln > start_ln and (
            not lines[end_ln - 1].strip()
            or SUB_START_RE.match(lines[end_ln - 1])
            or SUB_END_RE.match(lines[end_ln - 1])
            or lines[end_ln - 1].strip().startswith("/--")
        ):
            end_ln -= 1
        span_clean = "\n".join(clean_lines[start_ln - 1 : end_ln])
        if re.search(r"\bsorry\b", span_clean):
            base_id = f"sub_{name}" if name else f"sub_{start_ln}"
            sid = base_id
            k = 2
            while sid in used_ids:
                sid = f"{base_id}_{k}"
                k += 1
            used_ids.add(sid)
            wraps.append((start_ln, end_ln, sid))

    if not wraps:
        return item_block

    out = list(lines)
    for start_ln, end_ln, sid in reversed(wraps):
        out.insert(end_ln, f"-- <</SUB:{sid}>>")
        out.insert(start_ln - 1, f"-- <<SUB:{sid}>>")
    return "\n".join(out)


def strip_sub_markers(item_block: str) -> str:
    """Remove all `-- <<SUB:...>>` and `-- <</SUB:...>>` lines from an item block."""
    kept = [
        line
        for line in item_block.splitlines()
        if not SUB_START_RE.match(line) and not SUB_END_RE.match(line)
    ]
    return "\n".join(kept).strip()


def splice_sub_proof(
    item_block: str,
    sub_id: str,
    sub_candidate: str,
    *,
    locked_decl_name: str | None = None,
    locked_signature_norm: str | None = None,
) -> tuple[str | None, list[str], list[str], dict[str, list[str]]]:
    """Validate and splice a proved sub-lemma into `item_block`.

    Returns `(updated_item_block_or_None, extracted_import_modules, issues, bad_import_suggestions)`.
    """
    if not sub_candidate.strip():
        return None, [], ["LLM returned an empty sub-lemma proof snippet."], {}

    issues, bad_imp_map = static_preflight_check(
        sub_candidate, allow_sorry=False, require_module=False
    )

    # Extract any leading `import Mathlib.*` lines so caller can hoist them into the outer file
    extracted_mods: list[str] = []
    body_lines: list[str] = []
    in_header = True
    for line in sub_candidate.splitlines():
        s = line.strip()
        if in_header and not SUB_START_RE.match(line) and (not s or s.startswith("--") or IMPORT_LINE_RE.match(line)):
            if IMPORT_LINE_RE.match(line):
                m = re.match(r"^(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.']+)\b", s)
                if m:
                    extracted_mods.append(m.group(1))
            elif body_lines:
                body_lines.append(line)
        else:
            in_header = False
            body_lines.append(line)
    clean_body = "\n".join(body_lines).strip()

    slots = parse_sub_slots(item_block)
    target = next((s for s in slots if s.item_id == sub_id), None)
    if target is None:
        issues.append(f"Internal error: sub-lemma marker `-- <<SUB:{sub_id}>>` not found.")
        return None, extracted_mods, issues, bad_imp_map

    expected_name = locked_decl_name or target.decl_name
    expected_norm = locked_signature_norm or target.signature_norm
    cand_name, _, cand_norm = extract_any_primary_signature(clean_body)
    if expected_name and cand_name != expected_name:
        issues.append(
            f"Sub-lemma signature lock violation for `{sub_id}`: expected `{expected_name}`, "
            f"found `{cand_name or '(none)'}`."
        )
    elif expected_norm and cand_norm != expected_norm:
        issues.append(
            f"Sub-lemma signature lock violation for `{sub_id}` (`{expected_name}`): signature was altered.\n"
            f"Expected: `{expected_norm}`\nFound:    `{cand_norm}`"
        )

    if issues:
        return None, extracted_mods, issues, bad_imp_map

    lines = item_block.splitlines()
    new_lines = (
        lines[: target.start_line]
        + clean_body.splitlines()
        + lines[target.end_line - 1 :]
    )
    return "\n".join(new_lines), extracted_mods, [], {}


def expand_sub_slot(
    item_block: str,
    sub_id: str,
    sub_decomp_snippet: str,
    *,
    locked_decl_name: str | None = None,
    locked_signature_norm: str | None = None,
) -> tuple[str | None, list[str], list[str], dict[str, list[str]], list[str]]:
    """Expand a stalled `-- <<SUB:sub_id>> ... -- <</SUB:sub_id>>` slot in-place into
    flattened, uniquely namespaced child `-- <<SUB:...>>` slots (depth-2 decomposition).

    Returns `(updated_item_block_or_None, extracted_import_modules, issues, bad_import_suggestions, child_sub_ids)`.
    """
    if not sub_decomp_snippet.strip():
        return None, [], ["LLM returned an empty sub-lemma decomposition snippet."], {}, []

    issues, bad_imp_map = static_preflight_check(
        sub_decomp_snippet, allow_sorry=True, require_module=False
    )

    extracted_mods: list[str] = []
    body_lines: list[str] = []
    in_header = True
    for line in sub_decomp_snippet.splitlines():
        s = line.strip()
        if in_header and not SUB_START_RE.match(line) and (not s or s.startswith("--") or IMPORT_LINE_RE.match(line)):
            if IMPORT_LINE_RE.match(line):
                m = re.match(r"^(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.']+)\b", s)
                if m:
                    extracted_mods.append(m.group(1))
            elif body_lines:
                body_lines.append(line)
        else:
            in_header = False
            body_lines.append(line)
    clean_body = "\n".join(body_lines).strip()

    slots = parse_sub_slots(item_block)
    target = next((s for s in slots if s.item_id == sub_id), None)
    if target is None:
        issues.append(f"Internal error: sub-lemma marker `-- <<SUB:{sub_id}>>` not found.")
        return None, extracted_mods, issues, bad_imp_map, []

    expected_name = locked_decl_name or target.decl_name
    expected_norm = locked_signature_norm or target.signature_norm
    cand_name, _, cand_norm = extract_any_primary_signature(clean_body)
    if expected_name and cand_name != expected_name:
        issues.append(
            f"Sub-lemma decomposition signature lock violation for `{sub_id}`: expected `{expected_name}`, "
            f"found `{cand_name or '(none)'}`."
        )
    elif expected_norm and cand_norm != expected_norm:
        issues.append(
            f"Sub-lemma decomposition signature lock violation for `{sub_id}` (`{expected_name}`): "
            f"signature was altered.\nExpected: `{expected_norm}`\nFound:    `{cand_norm}`"
        )

    if issues:
        return None, extracted_mods, issues, bad_imp_map, []

    marked_body = ensure_sub_markers(clean_body)
    existing_ids = {s.item_id for s in slots if s.item_id != sub_id}

    # Namespace all child SUB markers under `{sub_id}__` to guarantee uniqueness inside `item_block`.
    id_remap: dict[str, str] = {}
    used_ids = set(existing_ids)
    namespaced_lines: list[str] = []
    for line in marked_body.splitlines():
        ms = SUB_START_RE.match(line)
        if ms:
            raw_cid = ms.group(1)
            base_cid = raw_cid if raw_cid.startswith(f"{sub_id}__") else f"{sub_id}__{raw_cid}"
            cid = base_cid
            k = 2
            while cid in used_ids:
                cid = f"{base_cid}_{k}"
                k += 1
            used_ids.add(cid)
            id_remap[raw_cid] = cid
            namespaced_lines.append(f"-- <<SUB:{cid}>>")
            continue
        me = SUB_END_RE.match(line)
        if me:
            raw_cid = me.group(1)
            cid = id_remap.get(raw_cid, f"{sub_id}__{raw_cid}")
            namespaced_lines.append(f"-- <</SUB:{cid}>>")
            continue
        namespaced_lines.append(line)

    namespaced_body = "\n".join(namespaced_lines).strip()
    child_slots = [s for s in parse_sub_slots(namespaced_body) if s.has_sorry]

    # Reject trivial no-op decompositions that did not extract any helper lemma (unless 0 sorry!)
    if child_slots:
        has_helper = any(s.decl_name != expected_name for s in child_slots)
        if not has_helper and len(child_slots) < 2:
            return (
                None,
                extracted_mods,
                [f"Sub-lemma decomposition for `{expected_name}` extracted no helper sub-lemmas."],
                bad_imp_map,
                [],
            )

    lines = item_block.splitlines()
    # Replace the entire `-- <<SUB:sub_id>> ... -- <</SUB:sub_id>>` span with flattened child slots.
    new_lines = (
        lines[: target.start_line - 1]
        + namespaced_body.splitlines()
        + lines[target.end_line :]
    )
    return "\n".join(new_lines), extracted_mods, [], {}, [s.item_id for s in child_slots]
