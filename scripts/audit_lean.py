#!/usr/bin/env python3
"""
One-click compliance & kernel-hygiene auditor for Lean 4 paper verification & TLMC submissions.

Enforces AGENTS.md Hard Rules + DeepMind formal-papers KernelCheck-level soundness gates:
  1. Static source policy: zero sorry / admit / native_decide / bv_decide / decide +native /
     custom axiom / unsafe / implemented_by / set_option / import all / direct Lean|Lake imports /
     @[csimp|extern|init] / metaprogramming / opaque / partial / logical-shadow notation /
     Trojan Source bidi control chars / leftover #print|#check|#eval commands
  2. Strict compiler settings (warn.sorry = true, warningAsError = true)
  3. Clean `lake build --no-ansi` with exit code 0
  4. Lean 4 kernel-level audit:
     - `Lean.collectAxioms` -> strictly subset of {propext, Classical.choice, Quot.sound}
     - Kernel inspection of compiled `.olean`s: rejects `import all`, `@[csimp]`, `@[extern]`,
       `@[implemented_by]` (non-ctorIdx), `initialize`/`@[init]`, `unsafe` (non-ctorIdx._impl)
     - Kernel proof-term BFS scanner: rejects 32 Mathlib totalization junk-value lemmas
       (`div_zero`, `integral_undef`, `deriv_zero_of_not_differentiableAt`, `Real.sSup_empty`, ...)
       in disproof/counterexample/refutation theorems (or all theorems under `--strict-junk-all`)
     - Non-vacuity witness declaration detection (`*nonvacu*`, `*witness*`, `*satisfiable*`)
  5. Optional competition submission package checks (.tex, .pdf, folder naming)
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

CONTROL_OR_BIDI_RE = re.compile(
    r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f-\x9f"
    r"\u061c\u200b-\u200f\u202a-\u202e\u2060-\u2064\u2066-\u206f\ufeff]"
)

FORBIDDEN_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("decide_native", re.compile(r"\bdecide\b(?:\s+(?:[+-][A-Za-z_]\w*|\([^)\n]*\)))*\s+\+native\b")),
    ("custom_axiom", re.compile(r"(?m)^\s*(?:(?:private|protected|public|noncomputable|unsafe)\s+)*axiom\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe_decl", re.compile(r"(?m)^\s*(?:(?:private|protected|public|noncomputable)\s+)*unsafe\s+(?:def|theorem|lemma|axiom|opaque|instance|inductive|structure)\b")),
    ("set_option", re.compile(r"(?m)^\s*(?:local\s+)?set_option\b")),
    ("import_all", re.compile(r"(?m)^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+all\b")),
    ("direct_compiler_import", re.compile(r"(?m)^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?(?:Lean|Lake|Mathlib\.Lean)(?:\.|\s|$)")),
    ("compiler_attribute", re.compile(r"(?:@|attribute)\s*\[\s*[^\]]*\b(?:builtin_)?(?:csimp|extern|init|implemented_by|command_elab|term_elab|doElem_elab|tactic|grind_tactic|inductive_elab)\b")),
    ("metaprogramming", re.compile(r"(?m)^\s*(?:(?:private|protected|public|local|scoped)\s+)*(?:builtin_initialize|initialize|run_cmd|run_elab|run_tac|run_meta|elab_rules|elab|guard_min_heartbeats|count_heartbeats!?)\b|\bby_elab\b")),
    ("opaque_decl", re.compile(r"(?m)^\s*(?:(?:private|protected|public|noncomputable|unsafe)\s+)*opaque\b")),
    ("partial_decl", re.compile(r"(?m)^\s*(?:(?:private|protected|public|noncomputable|unsafe|local|scoped)\s+)*partial\s+(?:(?:noncomputable|private|protected|public|unsafe|local|scoped)\s+)*(?:def|abbrev|instance)\b")),
    ("leftover_hash_command", re.compile(
        r"(?m)^\s*(?:#print|#check_tactic|#check_failure|#check_simp|#check|#eval|#reduce|#whnf|#synth|#redundant_imports|#minimize_imports|#lint|#guard_msgs|#guard|#time|#where|#find_home|#find|#exit|#count_heartbeats)\b"
    )),
]

LOGICAL_SHADOW_NOTATION_RE = re.compile(
    r'\b(?:notation|infixl|infixr|infix|prefix|postfix)\b[^\n]*"\s*'
    r'(?:True|False|Eq|Ne|Not|And|Or|Iff|Exists|Prop|Type|Sort|=|≠|¬|∧|∨|↔|∀|∃)\s*"'
)


def strip_lean_comments_only(src: str) -> str:
    """Remove Lean 4 line and nested block comments while preserving string literals and newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(ch + nxt)
                i += 2
            elif ch == '"':
                in_string = False
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)

# Unambiguous Lean/Mathlib totalization junk-value lemmas forbidden in disproof/counterexample proofs.
DISPROOF_JUNK_LEMMAS: list[str] = [
    "MeasureTheory.integral_undef",
    "intervalIntegral.integral_undef",
    "circleIntegral.integral_undef",
    "MeasureTheory.VectorMeasure.integral_undef",
    "deriv_zero_of_not_differentiableAt",
    "fderiv_zero_of_not_differentiableAt",
    "gradient_eq_zero_of_not_differentiableAt",
    "SimpleGraph.dist_eq_zero_of_not_reachable",
    "Real.sSup_of_not_bddAbove",
    "Real.sInf_of_not_bddBelow",
    "csSup_of_not_bddAbove",
    "csInf_of_not_bddBelow",
    "tsum_eq_zero_of_not_summable",
    "Real.sSup_empty",
    "Real.sInf_empty",
    "div_zero",
    "Nat.div_zero",
    "Int.ediv_zero",
    "EuclideanDomain.div_zero",
    "EReal.div_zero",
    "Ordinal.div_zero",
    "Real.sqrt_eq_zero_of_nonpos",
    "ZMod.inv_zero",
    "Complex.Gamma_zero",
    "Real.Gamma_zero",
    "Complex.Gamma_neg_nat_eq_zero",
    "Real.Gamma_neg_nat_eq_zero",
    "Matrix.nonsing_inv_apply_not_isUnit",
    "riemannZeta_one",
    "Mathlib.Meta.NormNum.isNat_inv_zero",
    "Mathlib.Meta.NormNum.isInt_ediv_zero",
    "Real.log_zero",
]


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean 4 line comments, nested block comments, and string literals
    while preserving newlines so line numbers stay accurate."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
            elif ch == "\"":
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "\"":
            in_string = True
            out.append(" ")
            i += 1
            continue

        out.append(ch)
        i += 1

    return "".join(out)


def find_lean_files(project_dir: Path) -> list[Path]:
    files: list[Path] = []
    for p in sorted(project_dir.rglob("*.lean")):
        rel_parts = p.relative_to(project_dir).parts
        if any(part in {".lake", "build", ".git", ".source"} or part.startswith(".") for part in rel_parts):
            continue
        files.append(p)
    return files


def scan_source_policy_text(raw: str, *, file_label: str = "<input>", allow_sorry: bool = False) -> list[dict[str, Any]]:
    """Run static source policy checks on a single Lean source string."""
    violations: list[dict[str, Any]] = []
    raw_lines = raw.splitlines()

    # Check raw text for control / Trojan Source bidi / zero-width chars
    for m in CONTROL_OR_BIDI_RE.finditer(raw):
        line_no = raw.count("\n", 0, m.start()) + 1
        cp = ord(m.group(0))
        violations.append(
            {
                "file": file_label,
                "line": line_no,
                "rule": "control_or_bidi_char",
                "snippet": f"Disallowed Unicode codepoint U+{cp:04X}",
            }
        )

    cleaned = strip_lean_comments_and_strings(raw)
    for rule_name, pattern in FORBIDDEN_PATTERNS:
        if allow_sorry and rule_name == "sorry":
            continue
        for match in pattern.finditer(cleaned):
            line_no = cleaned.count("\n", 0, match.start()) + 1
            snippet = raw_lines[line_no - 1].strip() if line_no <= len(raw_lines) else ""
            violations.append(
                {
                    "file": file_label,
                    "line": line_no,
                    "rule": rule_name,
                    "snippet": snippet,
                }
            )
    comments_stripped = strip_lean_comments_only(raw)
    for match in LOGICAL_SHADOW_NOTATION_RE.finditer(comments_stripped):
        line_no = comments_stripped.count("\n", 0, match.start()) + 1
        snippet = raw_lines[line_no - 1].strip() if line_no <= len(raw_lines) else ""
        violations.append(
            {
                "file": file_label,
                "line": line_no,
                "rule": "logical_shadow_notation",
                "snippet": snippet,
            }
        )

    return violations


def scan_forbidden_tokens(project_dir: Path) -> list[dict[str, Any]]:
    violations: list[dict[str, Any]] = []
    for path in find_lean_files(project_dir):
        raw = path.read_text(encoding="utf-8", errors="replace")
        rel = str(path.relative_to(project_dir))
        violations.extend(scan_source_policy_text(raw, file_label=rel, allow_sorry=False))
    return violations


def check_lake_config(project_dir: Path) -> dict[str, Any]:
    toml_path = project_dir / "lakefile.toml"
    lean_path = project_dir / "lakefile.lean"
    toolchain_path = project_dir / "lean-toolchain"

    errors: list[str] = []
    if not toolchain_path.exists():
        errors.append("Missing lean-toolchain")

    config_text = ""
    config_file = None
    if toml_path.exists():
        config_file = "lakefile.toml"
        config_text = toml_path.read_text(encoding="utf-8", errors="replace")
    elif lean_path.exists():
        config_file = "lakefile.lean"
        config_text = lean_path.read_text(encoding="utf-8", errors="replace")
    else:
        errors.append("Missing lakefile.toml or lakefile.lean")

    if config_text:
        if "warn.sorry" not in config_text:
            errors.append(f"{config_file} does not set warn.sorry = true")
        if "warningAsError" not in config_text:
            errors.append(f"{config_file} does not set warningAsError = true")

    return {
        "ok": len(errors) == 0,
        "config_file": config_file,
        "toolchain": toolchain_path.read_text(encoding="utf-8").strip()
        if toolchain_path.exists()
        else None,
        "errors": errors,
    }


def make_lean_env() -> dict[str, str]:
    """Build a portable subprocess environment with elan on PATH."""
    env = os.environ.copy()
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = str(elan_home / "bin")
    path_parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    if Path(elan_bin).is_dir() and elan_bin not in path_parts:
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else elan_bin
    return env


def run_lake_build(project_dir: Path, env: dict[str, str]) -> dict[str, Any]:
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8", errors="replace") as logf:
        proc = subprocess.run(
            ["lake", "build", "--no-ansi"],
            cwd=str(project_dir),
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=logf,
            stderr=subprocess.STDOUT,
        )
        logf.seek(0)
        combined = logf.read()
    return {
        "ok": proc.returncode == 0,
        "returncode": proc.returncode,
        "stdout": combined[-4000:],
        "stderr": "",
    }


def discover_module_names(project_dir: Path) -> list[str]:
    """Infer Lean import module names from .lean files (excluding lakefile.lean)."""
    modules: list[str] = []
    for path in find_lean_files(project_dir):
        rel = path.relative_to(project_dir)
        if rel.name == "lakefile.lean":
            continue
        mod = ".".join(rel.with_suffix("").parts)
        modules.append(mod)
    return modules


def _build_kernel_audit_lean_script(
    target_modules: list[str],
    theorems: list[str] | None,
    strict_junk_all: bool,
) -> str:
    mod_list = ", ".join(f"`{m}" for m in target_modules)
    junk_list = ", ".join(f"`{j}" for j in DISPROOF_JUNK_LEMMAS)
    strict_flag = "true" if strict_junk_all else "false"
    explicit_thms = (
        ", ".join(f"`{t}" for t in theorems) if theorems else ""
    )
    return f"""import Lean

open Lean

private def isLocalMultiCtorInd (env : Environment) (modIdx : ModuleIdx) (ind : Name) : Bool :=
  env.getModuleIdxFor? ind == some modIdx &&
    match env.checked.get.find? ind with
    | some (.inductInfo iv) => iv.ctors.length >= 2
    | _ => false

private def isCompilerCtorIdxImpl (env : Environment) (modIdx : ModuleIdx) : Name → Bool
  | .str (.str ind "ctorIdx") "_impl" => isLocalMultiCtorInd env modIdx ind
  | _ => false

private def isCompilerCtorIdx (env : Environment) (modIdx : ModuleIdx) (n target : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" => target == .str n "_impl" && isLocalMultiCtorInd env modIdx ind
  | _ => false

private def disproofJunkLemmas : NameSet :=
  ([{junk_list}] : List Name).foldl (·.insert ·) {{}}

private def startsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && startsWithChars xs ys

private def containsChars (pat : List Char) : List Char → Bool
  | [] => pat.isEmpty
  | s@(_ :: xs) => startsWithChars s pat || containsChars pat xs

private def containsRefutNotIrrefut (s : List Char) : Bool :=
  let rec go (p2 p1 : Option Char) : List Char → Bool
    | [] => false
    | cur@(c :: xs) =>
      (startsWithChars cur ['r', 'e', 'f', 'u', 't'] && !(p2 == some 'i' && p1 == some 'r')) ||
        go p1 (some c) xs
  go none none s

private def disproofKeywords : List (List Char) :=
  ["disproof", "disprov", "counterexample", "errata", "erratum", "literal_false"].map String.toList

private def nonvacuityKeywords : List (List Char) :=
  ["nonvacu", "non_vacu", "witness", "satisfiabl", "inhabited_hyp"].map String.toList

private def isDisproofSegment (s : String) : Bool :=
  let cs := s.toLower.toList
  disproofKeywords.any (containsChars · cs) || containsRefutNotIrrefut cs

private def isNonvacuitySegment (s : String) : Bool :=
  let cs := s.toLower.toList
  nonvacuityKeywords.any (containsChars · cs)

private def isDigitsOnly (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

private def isCompilerAuxSegment (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || s == "eq_spec" ||
    s == "congr_simp" || s == "splitter" ||
    (s.startsWith "eq_" && isDigitsOnly (s.drop 3).toString) ||
    (s.startsWith "match_" && isDigitsOnly (s.drop 6).toString) ||
    (s.startsWith "proof_" && isDigitsOnly (s.drop 6).toString) ||
    (s.startsWith "_proof_" && isDigitsOnly (s.drop 7).toString)

private def isCompilerAuxName (n : Name) : Bool :=
  n.isInternalDetail || match n with
    | .str _ s => isCompilerAuxSegment s
    | .num (.str _ "_auxLemma") _ => true
    | _ => false

private def isDisproofDeclName (env : Environment) (n : Name) : Bool :=
  let user := (privateToUserName? n).getD n
  if (declRangeExt.find? env n).isNone && isCompilerAuxName user then false
  else match user with
    | .str _ s => isDisproofSegment s
    | _ => false

private def isNonvacuityDeclName (n : Name) : Bool :=
  let user := (privateToUserName? n).getD n
  if isCompilerAuxName user then false
  else match user with
    | .str _ s => isNonvacuitySegment s
    | _ => false

private partial def findJunkUses (env : Environment) (modIdx : ModuleIdx) (root : Name) :
    Array (Name × List Name) := Id.run do
  let mut visited : NameSet := ({{}} : NameSet).insert root
  let mut found : NameMap (List Name) := {{}}
  let mut queue : Array (Name × List Name) := #[(root, [])]
  let mut head : Nat := 0
  while head < queue.size do
    let (cur, path) := queue[head]!
    head := head + 1
    let curUser := (privateToUserName? cur).getD cur
    let value? : Option Expr :=
      match env.checked.get.find? cur with
      | some (.thmInfo v) => some v.value
      | some (.defnInfo v) =>
        if isPrivateName cur || isCompilerAuxName curUser then some v.value else none
      | _ => none
    if let some val := value? then
      for c in val.getUsedConstants do
        if disproofJunkLemmas.contains c then
          if !found.contains c then
            found := found.insert c path
        else if !visited.contains c && env.getModuleIdxFor? c == some modIdx then
          let user := (privateToUserName? c).getD c
          let isAux := isCompilerAuxName user
          if isPrivateName c || isAux then
            visited := visited.insert c
            let nextPath := if isAux then path else path ++ [user]
            queue := queue.push (c, nextPath)
  return found.toArray.qsort fun a b => Name.lt a.1 b.1

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let targetMods : List Name := [{mod_list}]
  let explicitTargets : List Name := [{explicit_thms}]
  let strictJunkAll : Bool := {strict_flag}
  let mut checked : Nat := 0
  let imports : Array Import := targetMods.toArray.map fun m => {{ module := m, importAll := true }}
  let privEnv := (← importModules imports {{}}).setExporting false
  let collect (cname : Name) : IO (Array Name) := do
    let coreCtx : Core.Context := {{ fileName := "<kernel-audit>", fileMap := default }}
    let (res, _) ← Core.CoreM.toIO (Lean.collectAxioms cname) coreCtx {{ env := privEnv }}
    return res
  for modName in targetMods do
    let some modIdx := privEnv.getModuleIdx? modName
      | IO.println s!"KERNEL_ISSUE|{{modName}}|module not found in environment"
        continue
    let modData := privEnv.header.moduleData[modIdx.toNat]!
    if modData.imports.any (·.importAll) then
      IO.println s!"KERNEL_ISSUE|{{modName}}|`import all` is forbidden"
    if !(Compiler.CSimp.ext.ext.getModuleEntries privEnv modIdx).isEmpty then
      IO.println s!"KERNEL_ISSUE|{{modName}}|@[csimp] is forbidden"
    for name in modData.constNames do
      let displayName := (privateToUserName? name).getD name
      if isExtern privEnv name then
        IO.println s!"KERNEL_ISSUE|{{modName}}|{{displayName}}: @[extern] is forbidden"
      if let some impl := Compiler.getImplementedBy? privEnv name then
        if !isCompilerCtorIdx privEnv modIdx name impl then
          IO.println s!"KERNEL_ISSUE|{{modName}}|{{displayName}}: @[implemented_by] is forbidden"
      if hasInitAttr privEnv name || isIOUnitInitFn privEnv name
          || (getInitFnNameFor? privEnv name).isSome then
        IO.println s!"KERNEL_ISSUE|{{modName}}|{{displayName}}: initialize/@[init] is forbidden"
      if let some ci := privEnv.checked.get.find? name then
        if ci.isUnsafe && !isCompilerCtorIdxImpl privEnv modIdx name then
          IO.println s!"KERNEL_ISSUE|{{modName}}|{{displayName}}: unsafe declaration is forbidden"
        if (ci matches .thmInfo _) && (strictJunkAll || isDisproofDeclName privEnv name) then
          for (junk, chain) in findJunkUses privEnv modIdx name do
            let via :=
              if chain.isEmpty then ""
              else s!" (via {{" -> ".intercalate (chain.map toString)}})"
            IO.println s!"JUNK_USE|{{modName}}|{{displayName}}|{{junk}}{{via}}"
        if !isPrivateName name && !name.isInternal && !name.isInternalDetail then
          if isNonvacuityDeclName name then
            IO.println s!"NONVACUITY_WITNESS|{{displayName}}"
          if explicitTargets.isEmpty then
            match ci with
            | .thmInfo _ | .axiomInfo _ =>
              let axioms ← collect name
              IO.println s!"AXIOM_AUDIT|{{name}}|{{String.intercalate "," (axioms.toList.map toString)}}"
              checked := checked + 1
            | _ => pure ()
  if !explicitTargets.isEmpty then
    for nm in explicitTargets do
      let axioms ← collect nm
      IO.println s!"AXIOM_AUDIT|{{nm}}|{{String.intercalate "," (axioms.toList.map toString)}}"
      checked := checked + 1
  IO.println s!"AXIOM_AUDIT_COUNT|{{checked}}"
"""


def run_axiom_audit(
    project_dir: Path,
    env: dict[str, str],
    modules: list[str] | None = None,
    theorems: list[str] | None = None,
    strict_junk_all: bool = False,
) -> dict[str, Any]:
    target_modules = modules if modules else discover_module_names(project_dir)
    if not target_modules:
        return {
            "ok": False,
            "error": "No .lean modules found to audit",
            "results": {},
            "kernel_hygiene_ok": False,
            "kernel_issues": [],
            "disproof_junk_uses": [],
            "nonvacuity_witnesses": [],
        }
        report["linter_audit"] = {"ok": False, "skipped": True, "error": "Skipped because lake build failed", "issues": []}

    check_body = _build_kernel_audit_lean_script(
        target_modules=target_modules,
        theorems=theorems,
        strict_junk_all=strict_junk_all,
    )

    with tempfile.NamedTemporaryFile(
        mode="w",
        suffix=".lean",
        prefix="_audit_kernel_",
        dir=str(project_dir),
        delete=False,
        encoding="utf-8",
    ) as tf:
        tf.write(check_body)
        temp_path = Path(tf.name)

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(temp_path)],
            cwd=str(project_dir),
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=300,
        )
    except subprocess.TimeoutExpired as exc:
        return {
            "ok": False,
            "error": f"Kernel audit script timed out after {exc.timeout}s",
            "stdout": (exc.stdout or "")[-4000:] if isinstance(exc.stdout, str) else "",
            "stderr": (exc.stderr or "")[-4000:] if isinstance(exc.stderr, str) else "",
            "results": {},
            "kernel_hygiene_ok": False,
            "kernel_issues": [],
            "disproof_junk_uses": [],
            "nonvacuity_witnesses": [],
        }
    finally:
        temp_path.unlink(missing_ok=True)

    if proc.returncode != 0:
        return {
            "ok": False,
            "error": "Kernel audit script failed to execute",
            "stdout": proc.stdout[-4000:],
            "stderr": proc.stderr[-4000:],
            "results": {},
            "kernel_hygiene_ok": False,
            "kernel_issues": [],
            "disproof_junk_uses": [],
            "nonvacuity_witnesses": [],
        }

    results: dict[str, list[str]] = {}
    disallowed: dict[str, list[str]] = {}
    kernel_issues: list[str] = []
    disproof_junk_uses: list[dict[str, str]] = []
    nonvacuity_witnesses: list[str] = []

    for line in proc.stdout.splitlines():
        if line.startswith("AXIOM_AUDIT|"):
            _, name, ax_str = line.split("|", 2)
            ax_list = [a for a in ax_str.split(",") if a]
            results[name] = ax_list
            bad = [a for a in ax_list if a not in ALLOWED_AXIOMS]
            if bad:
                disallowed[name] = bad
        elif line.startswith("KERNEL_ISSUE|"):
            _, mod, msg = line.split("|", 2)
            kernel_issues.append(f"{mod}: {msg}")
        elif line.startswith("JUNK_USE|"):
            _, mod, decl, junk = line.split("|", 3)
            disproof_junk_uses.append({"module": mod, "declaration": decl, "junk_lemma": junk})
        elif line.startswith("NONVACUITY_WITNESS|"):
            _, decl = line.split("|", 1)
            nonvacuity_witnesses.append(decl)

    kernel_hygiene_ok = len(kernel_issues) == 0 and len(disproof_junk_uses) == 0
    overall_ok = len(disallowed) == 0 and len(results) > 0 and kernel_hygiene_ok

    return {
        "ok": overall_ok,
        "checked_count": len(results),
        "disallowed": disallowed,
        "results": results,
        "kernel_hygiene_ok": kernel_hygiene_ok,
        "kernel_issues": kernel_issues,
        "disproof_junk_uses": disproof_junk_uses,
        "nonvacuity_witnesses": sorted(set(nonvacuity_witnesses)),
        "note": None if results else "No theorem declarations found in audited modules",
    }


def _build_official_linter_lean_script(
    root_modules: list[str],
    *,
    slow: bool = False,
) -> str:
    """Build a Lean 4 script invoking the official `Batteries.Tactic.Lint` suite (`runLinter` engine)
    on all declarations belonging to the project's root package(s)."""
    imports_arr = ", ".join(f"{{ module := `{m}, importAll := true }}" for m in root_modules)
    roots_arr = ", ".join(f"`{m.split('.')[0]}" for m in root_modules)
    slow_flag = "true" if slow else "false"
    return f"""import Batteries.Tactic.Lint

open Lean Core Batteries.Tactic.Lint

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.enableInitializersExecution
  let imports : Array Import := #[{imports_arr}, {{ module := `Batteries.Tactic.Lint }}]
  let env ← importModules imports {{}} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {{ fileName := "<runLinter>", fileMap := default }}
  let pkgRoots : Array Name := #[{roots_arr}]
  Prod.fst <$> (CoreM.toIO · ctx {{ env }}) do
    let mut allDecls : Array Name := #[]
    let mut seenRoots : Array Name := #[]
    for r in pkgRoots do
      if !seenRoots.contains r then
        seenRoots := seenRoots.push r
        let ds ← getDeclsInPackage r
        allDecls := allDecls ++ ds
    let linters ← getChecks (slow := {slow_flag}) (runAlways := none) (runOnly := none)
    let results ← lintCore allDecls linters (inIO := true) (currentModule := pkgRoots[0]!) (localDecls := some allDecls)
    let mut failCount : Nat := 0
    for (linter, declMap) in results do
      if !declMap.isEmpty then
        for (decl, msg) in declMap.toList do
          let msgStr := (← msg.toString).replace "\\n" " "
          IO.println s!"LINT_ISSUE|{{linter.name}}|{{decl}}|{{msgStr}}"
          failCount := failCount + 1
    IO.println s!"LINTER_SUMMARY|decls={{allDecls.size}}|linters={{linters.size}}|issues={{failCount}}"
  IO.Process.exit 0
"""


def run_linter_audit(
    project_dir: Path,
    env: dict[str, str],
    modules: list[str] | None = None,
    *,
    slow: bool = False,
    timeout: int = 300,
) -> dict[str, Any]:
    """Run the official Lean 4 / Batteries `runLinter` suite (`Batteries.Tactic.Lint`) on all
    project modules (aligned with Google DeepMind `formal-papers` `runLinter`)."""
    batteries_dir = project_dir / ".lake" / "packages" / "batteries"
    if not batteries_dir.exists():
        return {
            "ok": True,
            "skipped": True,
            "reason": "batteries not present in workspace",
            "checked_decls": 0,
            "linters_run": 0,
            "issues": [],
        }

    target_modules = modules if modules else discover_module_names(project_dir)
    if not target_modules:
        return {
            "ok": False,
            "skipped": False,
            "error": "No .lean modules found to lint",
            "checked_decls": 0,
            "linters_run": 0,
            "issues": [],
        }

    # Prefer root umbrella module(s) if present (which transitively import leaf modules),
    # otherwise pass all discovered leaf modules.
    top_roots = [m for m in target_modules if "." not in m]
    import_targets = top_roots if top_roots else target_modules

    script_body = _build_official_linter_lean_script(import_targets, slow=slow)
    with tempfile.NamedTemporaryFile(
        mode="w",
        suffix=".lean",
        prefix="_audit_linter_",
        dir=str(project_dir),
        delete=False,
        encoding="utf-8",
    ) as tf:
        tf.write(script_body)
        temp_path = Path(tf.name)

    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", str(temp_path)],
            cwd=str(project_dir),
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    except subprocess.TimeoutExpired as exc:
        return {
            "ok": False,
            "skipped": False,
            "error": f"Official runLinter timed out after {exc.timeout}s",
            "checked_decls": 0,
            "linters_run": 0,
            "issues": [],
        }
    finally:
        temp_path.unlink(missing_ok=True)

    if proc.returncode != 0:
        return {
            "ok": False,
            "skipped": False,
            "error": "Official runLinter execution failed",
            "stdout": proc.stdout[-3000:],
            "stderr": proc.stderr[-3000:],
            "checked_decls": 0,
            "linters_run": 0,
            "issues": [],
        }

    issues: list[dict[str, str]] = []
    checked_decls = 0
    linters_run = 0
    for line in proc.stdout.splitlines():
        if line.startswith("LINT_ISSUE|"):
            parts = line.split("|", 3)
            if len(parts) == 4:
                issues.append({"linter": parts[1], "declaration": parts[2], "message": parts[3]})
        elif line.startswith("LINTER_SUMMARY|"):
            m_d = re.search(r"decls=(\d+)", line)
            m_l = re.search(r"linters=(\d+)", line)
            if m_d:
                checked_decls = int(m_d.group(1))
            if m_l:
                linters_run = int(m_l.group(1))

    return {
        "ok": len(issues) == 0,
        "skipped": False,
        "checked_decls": checked_decls,
        "linters_run": linters_run,
        "issues": issues,
    }


def check_submission_package(sub_dir: Path, github_id: str | None = None) -> dict[str, Any]:
    errors: list[str] = []
    name = sub_dir.name
    parent_name = sub_dir.parent.name

    if not re.fullmatch(r"\d{11}", parent_name):
        errors.append(f"Parent directory {parent_name!r} is not an 11-digit conjecture ID")

    id_pat = re.escape(github_id) if github_id else r"[A-Za-z0-9-]+"
    if not re.fullmatch(rf"{id_pat}_submission_\d{{14}}", name):
        errors.append(
            f"Submission folder {name!r} does not match <GitHub_ID>_submission_<YYYYMMDDHHMMSS>"
        )

    tex_files = list(sub_dir.glob("*.tex"))
    pdf_files = list(sub_dir.glob("*.pdf"))
    if not tex_files:
        errors.append("Missing *.tex report in submission directory")
    if not pdf_files or all(p.stat().st_size == 0 for p in pdf_files):
        errors.append("Missing non-empty *.pdf report in submission directory")

    return {"ok": len(errors) == 0, "errors": errors}


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit a Lean 4 verification project (with KernelCheck hygiene).")
    parser.add_argument("project_dir", type=Path, help="Path to the Lean 4 project directory")
    parser.add_argument("--modules", nargs="*", help="Specific Lean module names to audit")
    parser.add_argument("--theorems", nargs="*", help="Specific theorem full names to audit")
    parser.add_argument("--skip-build", action="store_true", help="Skip running `lake build`")
    parser.add_argument("--skip-linter", action="store_true", help="Skip official Lean/Batteries `runLinter` check")
    parser.add_argument("--slow-linters", action="store_true", help="Include slow linters (e.g. simpNF) in `runLinter`")
    parser.add_argument(
        "--strict-junk-all",
        action="store_true",
        help="Scan totalization junk-value lemmas across ALL theorems (not just disproof/counterexample decls)",
    )
    parser.add_argument(
        "--submission-dir",
        type=Path,
        default=None,
        help="Optional TLMC submission folder to validate naming and .tex/.pdf deliverables",
    )
    parser.add_argument("--github-id", default=None, help="Expected GitHub ID for submission check")
    parser.add_argument("--json", action="store_true", help="Print JSON report")
    args = parser.parse_args()

    project_dir = args.project_dir.resolve()
    if not project_dir.is_dir():
        print(f"ERROR: Not a directory: {project_dir}", file=sys.stderr)
        return 2

    env = make_lean_env()

    repo_root = Path(__file__).resolve().parent.parent
    try:
        display_project_dir = project_dir.relative_to(repo_root).as_posix()
    except ValueError:
        display_project_dir = str(args.project_dir)

    report: dict[str, Any] = {
        "project_dir": display_project_dir,
        "config": check_lake_config(project_dir),
        "static_scan": {},
        "lake_build": None,
        "axiom_audit": None,
        "linter_audit": None,
        "submission": None,
    }

    violations = scan_forbidden_tokens(project_dir)
    report["static_scan"] = {"ok": len(violations) == 0, "violations": violations}

    if not args.skip_build:
        report["lake_build"] = run_lake_build(project_dir, env)
    else:
        report["lake_build"] = {"ok": True, "skipped": True}

    if report["lake_build"]["ok"]:
        report["axiom_audit"] = run_axiom_audit(
            project_dir,
            env,
            modules=args.modules,
            theorems=args.theorems,
            strict_junk_all=args.strict_junk_all,
        )
        if not args.skip_linter:
            report["linter_audit"] = run_linter_audit(
                project_dir,
                env,
                modules=args.modules,
                slow=args.slow_linters,
            )
        else:
            report["linter_audit"] = {"ok": True, "skipped": True, "checked_decls": 0, "linters_run": 0, "issues": []}
    else:
        report["axiom_audit"] = {
            "ok": False,
            "error": "Skipped because lake build failed",
            "kernel_hygiene_ok": False,
            "kernel_issues": [],
            "disproof_junk_uses": [],
            "nonvacuity_witnesses": [],
        }

    if args.submission_dir is not None:
        report["submission"] = check_submission_package(
            args.submission_dir.resolve(), github_id=args.github_id
        )

    all_ok = (
        report["config"]["ok"]
        and report["static_scan"]["ok"]
        and report["lake_build"]["ok"]
        and report["axiom_audit"]["ok"]
        and ((report["linter_audit"] or {}).get("ok", True))
        and (report["submission"]["ok"] if report["submission"] is not None else True)
    )
    report["passed"] = all_ok

    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    else:
        status = "PASS" if all_ok else "FAIL"
        print(f"=== Lean 4 Compliance Audit: {status} ===")
        print(f"Project: {display_project_dir}")
        print(f"[1/5] Config & Toolchain : {'OK' if report['config']['ok'] else 'FAIL'} ({report['config'].get('toolchain')})")
        for err in report["config"]["errors"]:
            print(f"      - {err}")
        print(f"[2/5] Source Policy Scan : {'OK' if report['static_scan']['ok'] else 'FAIL'} ({len(violations)} violations)")
        for v in violations[:20]:
            print(f"      - {v['file']}:{v['line']} [{v['rule']}] {v['snippet']}")
        lb = report["lake_build"]
        print(f"[3/5] lake build         : {'OK' if lb['ok'] else 'FAIL'}")
        if not lb["ok"]:
            print(lb.get("stderr") or lb.get("stdout"))
        ax = report["axiom_audit"]
        kh_tag = "OK" if ax.get("kernel_hygiene_ok") else "FAIL"
        print(
            f"[4/5] Kernel & Axioms    : {'OK' if ax['ok'] else 'FAIL'} "
            f"(checked {ax.get('checked_count', 0)} decls, hygiene={kh_tag})"
        )
        if ax.get("kernel_issues"):
            for ki in ax["kernel_issues"]:
                print(f"      - KERNEL ISSUE: {ki}")
        if ax.get("disproof_junk_uses"):
            for ju in ax["disproof_junk_uses"]:
                print(f"      - JUNK LEMMA: {ju['module']}:{ju['declaration']} uses `{ju['junk_lemma']}`")
        if ax.get("disallowed"):
            for name, bad in ax["disallowed"].items():
                print(f"      - {name}: DISALLOWED axioms {bad}")
        elif ax.get("error"):
            print(f"      - {ax['error']}")
            if ax.get("stderr") or ax.get("stdout"):
                print(ax.get("stderr") or ax.get("stdout"))
        elif ax.get("note"):
            print(f"      - {ax['note']}")
        else:
            for name, used in ax.get("results", {}).items():
                print(f"      - {name}: {used}")
            if ax.get("nonvacuity_witnesses"):
                print(f"      Non-vacuity witnesses: {ax['nonvacuity_witnesses']}")
        la = report.get("linter_audit") or {}
        if la.get("skipped"):
            reason = la.get("reason") or la.get("error") or "skipped"
            print(f"[5/5] Official Linter    : SKIPPED ({reason})")
        else:
            print(
                f"[5/5] Official Linter    : {'OK' if la.get('ok') else 'FAIL'} "
                f"({la.get('linters_run', 0)} linters, {la.get('checked_decls', 0)} decls, {len(la.get('issues') or [])} issues)"
            )
            for li in (la.get("issues") or [])[:20]:
                print(f"      - [{li['linter']}] {li['declaration']}: {li['message']}")
            if la.get("error"):
                print(f"      - {la['error']}")
        if report["submission"] is not None:
            sub = report["submission"]
            print(f"[5/5] Submission Package : {'OK' if sub['ok'] else 'FAIL'}")
            for err in sub["errors"]:
                print(f"      - {err}")

    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
