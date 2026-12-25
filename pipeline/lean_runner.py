"""Lean 4 scaffolding, strict compilation, diagnostic parsing, and compliance audit runner."""

from __future__ import annotations

import dataclasses
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

from pipeline.mathlib_search import verify_mathlib_imports

REPO_ROOT = Path(__file__).resolve().parent.parent
TPL_LEAN = REPO_ROOT / "templates" / "lean4-mathlib"
AUDIT_SCRIPT = REPO_ROOT / "scripts" / "audit_lean.py"

FORBIDDEN_CODE_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom_axiom", re.compile(r"(?m)^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe_decl", re.compile(r"(?m)^\s*unsafe\s+(?:def|theorem|lemma|axiom|opaque|instance)\b")),
]


@dataclasses.dataclass
class LeanDiagnostic:
    file: str
    line: int
    col: int
    severity: str
    message: str


@dataclasses.dataclass
class BuildResult:
    ok: bool
    returncode: int
    duration_sec: float
    stdout: str
    stderr: str
    diagnostics: list[LeanDiagnostic]
    strict_direct_ok: bool = False
    strict_direct_output: str = ""

    @property
    def combined_output(self) -> str:
        parts = [p for p in (self.stdout, self.stderr, self.strict_direct_output) if p and p.strip()]
        return "\n".join(parts)


def make_lean_env() -> dict[str, str]:
    """Build a portable subprocess environment with elan on PATH."""
    env = os.environ.copy()
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = str(elan_home / "bin")
    path_parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    if Path(elan_bin).is_dir() and elan_bin not in path_parts:
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}" if env.get("PATH") else elan_bin
    return env


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 line comments, nested block comments, and string literals preserving lines."""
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
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


_DEF_NAME_LINE_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|unsafe)\s+)*"
    r"(def|abbrev|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)


def check_def_camel_case_naming(lean_code: str) -> list[str]:
    """Catch public `def`/`abbrev`/`structure`/`class`/`inductive` names containing underscores
    during Stage A so they never fail Mathlib's `defsWithUnderscore` linter after Stage B locks
    theorem signatures."""
    cleaned = strip_lean_comments_and_strings(lean_code)
    issues: list[str] = []
    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        if re.match(r"^\s*(?:@\[[^\]]*\]\s*)*private\s+", line):
            continue
        m = _DEF_NAME_LINE_RE.match(line)
        if not m:
            continue
        kind, full_name = m.group(1), m.group(2)
        short_name = full_name.split(".")[-1]
        if "_" in short_name:
            parts = [p for p in short_name.split("_") if p]
            if kind in {"structure", "class", "inductive"}:
                sugg = "".join(p[:1].upper() + p[1:] for p in parts)
            else:
                sugg = (parts[0] + "".join(p[:1].upper() + p[1:] for p in parts[1:])) if parts else short_name
            issues.append(
                f"Line {lineno}: `{kind} {full_name}` contains an underscore (`defsWithUnderscore` "
                f"linter error). Rename it to camelCase (e.g. `{sugg}`); ONLY `theorem`/`lemma` "
                f"declarations should use `snake_case`."
            )
    return issues


def static_preflight_check(
    lean_code: str,
    *,
    allow_sorry: bool = False,
    require_module: bool = True,
    check_def_naming: bool = False,
) -> tuple[list[str], dict[str, list[str]]]:
    """Fast pre-build check for forbidden tokens, non-existent Mathlib v4.36.0 imports,
    and (optionally in Stage A) `defsWithUnderscore` camelCase naming."""
    issues: list[str] = []
    from scripts.audit_lean import scan_source_policy_text

    cleaned = strip_lean_comments_and_strings(lean_code)
    for v in scan_source_policy_text(lean_code, file_label="Main.lean", allow_sorry=allow_sorry):
        issues.append(
            f"Line {v['line']}: Forbidden `{v['rule']}` detected (`{v['snippet']}`). Never use `{v['rule']}`."
        )

    if require_module and not re.match(r"^\s*(?:/-.*?-/\s*)*module\b", cleaned, re.DOTALL):
        issues.append("File must start with `module` (Lean 4 v4.36.0 module system).")

    if check_def_naming:
        issues.extend(check_def_camel_case_naming(lean_code))

    bad_imp_map: dict[str, list[str]] = {}
    for item in verify_mathlib_imports(lean_code):
        mod = str(item["module"])
        suggs = list(item["suggestions"])  # type: ignore[arg-type]
        bad_imp_map[mod] = suggs
        sugg_txt = ", ".join(f"`{m}`" for m in suggs[:5]) if suggs else "none"
        issues.append(
            f"Line {item['line']}: Mathlib module `{mod}` does not exist in local Mathlib v4.36.0. "
            f"Closest real modules: {sugg_txt}."
        )
    return issues, bad_imp_map


def scaffold_paper_project(
    project_dir: Path,
    paper_id: str,
    *,
    lib_name: str = "Paper",
    force: bool = False,
) -> Path:
    """Create a standalone Lean 4 v4.36.0 + Mathlib project reusing cached .lake/packages."""
    if project_dir.exists() and not force:
        # Allow reusing directory if only .source/ was staged inside it
        other = [p for p in project_dir.iterdir() if p.name != ".source"]
        if other:
            raise FileExistsError(f"Paper project already exists: {project_dir} (use --force to overwrite)")

    project_dir.mkdir(parents=True, exist_ok=True)
    for fname in [".gitignore", "lean-toolchain", "lake-manifest.json"]:
        src = TPL_LEAN / fname
        if src.exists():
            shutil.copy2(src, project_dir / fname)

    pkg = re.sub(r"[^a-zA-Z0-9_]", "_", paper_id).lower()
    lakefile = (TPL_LEAN / "lakefile.toml").read_text(encoding="utf-8")
    lakefile = lakefile.replace('name = "Template"', f'name = "{pkg}"', 1)
    lakefile = lakefile.replace('defaultTargets = ["Template"]', f'defaultTargets = ["{lib_name}"]')
    lakefile = lakefile.replace('name = "Template"\n', f'name = "{lib_name}"\n')
    (project_dir / "lakefile.toml").write_text(lakefile, encoding="utf-8")

    (project_dir / f"{lib_name}.lean").write_text(
        f"module\n\npublic import {lib_name}.Main\n",
        encoding="utf-8",
    )
    mod_dir = project_dir / lib_name
    mod_dir.mkdir(exist_ok=True)

    # Reuse cached Mathlib packages via symlink inside gitignored .lake/
    tpl_pkgs = TPL_LEAN / ".lake" / "packages"
    if tpl_pkgs.exists():
        lake_dir = project_dir / ".lake"
        lake_dir.mkdir(exist_ok=True)
        dst_pkgs = lake_dir / "packages"
        if dst_pkgs.is_symlink() or dst_pkgs.exists():
            if dst_pkgs.is_symlink():
                dst_pkgs.unlink()
        if not dst_pkgs.exists():
            dst_pkgs.symlink_to(tpl_pkgs)

    return mod_dir / "Main.lean"


def parse_lean_diagnostics(output: str) -> list[LeanDiagnostic]:
    """Parse Lean 4 compiler error/warning blocks from both `lake build` and direct `lean` output."""
    pat_lake = re.compile(r"^(error|warning|info)(?:\([^)]*\))?:\s+([^:\s]+):(\d+):(\d+):\s*(.*)$")
    pat_lean = re.compile(r"^([^:\s]+):(\d+):(\d+):\s*(error|warning|info)(?:\([^)]*\))?:\s*(.*)$")
    diags: list[LeanDiagnostic] = []
    current: LeanDiagnostic | None = None
    buf: list[str] = []

    def flush() -> None:
        nonlocal current, buf
        if current is not None:
            # Preserve head (error summary) AND tail (goal `⊢`, `Hint:`, `Note:`, `Full error:`)
            # when a tactic state has many local hypotheses.
            if len(buf) > 55:
                kept = buf[:18] + ["  ... (middle context omitted) ..."] + buf[-32:]
            else:
                kept = buf
            current.message = "\n".join(kept).strip()
            diags.append(current)
            current = None
            buf = []

    for line in output.splitlines():
        m1 = pat_lake.match(line)
        m2 = None if m1 else pat_lean.match(line)
        if m1 or m2:
            flush()
            if m1:
                sev, fname, lno, col, msg = m1.groups()
            else:
                assert m2 is not None
                fname, lno, col, sev, msg = m2.groups()
            if sev in ("error", "warning"):
                current = LeanDiagnostic(
                    file=fname,
                    line=int(lno),
                    col=int(col),
                    severity=sev,
                    message="",
                )
                buf = [msg]
        elif current is not None:
            if line.startswith(("trace:", "Some required targets", "✖", "✔", "error: build failed")):
                flush()
            else:
                if len(buf) < 200:
                    buf.append(line)
    flush()
    return diags


def format_diagnostics_for_llm(
    build_res: BuildResult,
    source_code: str,
    *,
    max_diags: int = 12,
) -> str:
    """Format compiler diagnostics with pinpoint numbered source snippets for LLM repair."""
    src_lines = source_code.splitlines()
    if not build_res.diagnostics:
        raw = build_res.combined_output.strip()
        return raw[-3500:] if len(raw) > 3500 else raw

    blocks: list[str] = []
    for idx, d in enumerate(build_res.diagnostics[:max_diags], start=1):
        start = max(1, d.line - 3)
        end = min(len(src_lines), d.line + 3)
        excerpt_lines = []
        for lno in range(start, end + 1):
            marker = ">>>" if lno == d.line else "   "
            excerpt_lines.append(f"{marker} {lno:4d} | {src_lines[lno - 1]}")
        excerpt = "\n".join(excerpt_lines)
        blocks.append(
            f"### Diagnostic {idx} ({d.severity.upper()} at {d.file}:{d.line}:{d.col})\n"
            f"Message:\n```\n{d.message}\n```\n"
            f"Code around line {d.line}:\n```lean\n{excerpt}\n```"
        )
    if len(build_res.diagnostics) > max_diags:
        blocks.append(f"... ({len(build_res.diagnostics) - max_diags} additional diagnostics omitted)")
    return "\n\n".join(blocks)


def _run_subprocess_filebacked(
    cmd: list[str],
    *,
    cwd: Path,
    env: dict[str, str],
    timeout: int = 300,
) -> tuple[int, str]:
    """Run a subprocess writing combined output to a temporary file (prevents pipe deadlocks).

    Runs in its own process group (`start_new_session=True`) and kills the entire group on
    timeout so child `lean` processes are never leaked as RAM-consuming orphans.
    """
    with tempfile.TemporaryFile(mode="w+", encoding="utf-8", errors="replace") as logf:
        proc = subprocess.Popen(
            cmd,
            cwd=str(cwd),
            env=env,
            stdin=subprocess.DEVNULL,
            stdout=logf,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        try:
            rc = proc.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            try:
                proc.wait(timeout=5)
            except Exception:
                pass
            logf.seek(0)
            partial = logf.read()
            timeout_msg = (
                f"error: command timed out after {timeout}s (likely exponential kernel/Finset.univ reduction; "
                "killed process group).\n"
            )
            return 124, (partial + ("\n" if partial and not partial.endswith("\n") else "") + timeout_msg)
        logf.seek(0)
        return rc, logf.read()


def run_lean_check_file(
    project_dir: Path,
    rel_file: str,
    *,
    allow_sorry: bool = False,
    timeout: int = 180,
) -> BuildResult:
    """Fast direct `lake env lean` check (~1.3s) for skeleton / per-lemma iterations.

    Never modifies `lakefile.toml`; uses `-Dwarn.sorry=false` ONLY for intermediate
    skeleton/per-lemma stages while keeping `-DwarningAsError=true` active.
    """
    env = make_lean_env()
    t0 = time.monotonic()
    cmd = ["lake", "env", "lean"]
    if allow_sorry:
        cmd.extend(["-Dwarn.sorry=false", "-Dlinter.unusedVariables=false"])
    else:
        cmd.append("-Dwarn.sorry=true")
    cmd.extend(["-DwarningAsError=true", rel_file])
    rc, combined = _run_subprocess_filebacked(cmd, cwd=project_dir, env=env, timeout=timeout)
    dur = time.monotonic() - t0
    diags = parse_lean_diagnostics(combined)
    return BuildResult(
        ok=(rc == 0),
        returncode=rc,
        duration_sec=round(dur, 2),
        stdout=combined,
        stderr="",
        diagnostics=diags,
        strict_direct_ok=(rc == 0),
        strict_direct_output=combined if rc != 0 else "",
    )


def run_lake_build(
    project_dir: Path,
    *,
    lib_name: str = "Paper",
    timeout: int = 300,
) -> BuildResult:
    """Run `lake build --no-ansi` and (on success) strict `lake env lean -DwarningAsError=true`."""
    env = make_lean_env()
    t0 = time.monotonic()
    rc, combined = _run_subprocess_filebacked(
        ["lake", "build", "--no-ansi"],
        cwd=project_dir,
        env=env,
        timeout=timeout,
    )
    dur = time.monotonic() - t0
    diags = parse_lean_diagnostics(combined)
    if rc != 0:
        return BuildResult(
            ok=False,
            returncode=rc,
            duration_sec=round(dur, 2),
            stdout=combined,
            stderr="",
            diagnostics=diags,
        )

    # Strict direct compile check across ALL leaf modules + umbrella (single-file & modular projects)
    strict_outputs: list[str] = []
    strict_ok = True
    mod_dir = project_dir / lib_name
    strict_targets: list[str] = []
    if mod_dir.is_dir():
        for p in sorted(mod_dir.rglob("*.lean")):
            strict_targets.append(str(p.relative_to(project_dir)))
    umbrella_rel = f"{lib_name}.lean"
    if (project_dir / umbrella_rel).exists():
        strict_targets.append(umbrella_rel)
    if not strict_targets:
        strict_targets = [f"{lib_name}/Main.lean", umbrella_rel]
    for rel in strict_targets:
        rc2, out2 = _run_subprocess_filebacked(
            ["lake", "env", "lean", "-DwarningAsError=true", rel],
            cwd=project_dir,
            env=env,
            timeout=timeout,
        )
        out2 = out2.strip()
        if out2:
            strict_outputs.append(out2)
        if rc2 != 0:
            strict_ok = False
            diags.extend(parse_lean_diagnostics(out2))

    return BuildResult(
        ok=strict_ok,
        returncode=0 if strict_ok else 1,
        duration_sec=round(time.monotonic() - t0, 2),
        stdout=combined,
        stderr="",
        diagnostics=diags,
        strict_direct_ok=strict_ok,
        strict_direct_output="\n".join(strict_outputs),
    )


def run_lake_build_target(
    project_dir: Path,
    target_module: str,
    *,
    timeout: int = 300,
) -> BuildResult:
    """Incrementally build a single Lean module (e.g. `Paper.Defs` or `Paper.Lemmas`) so its `.olean`
    is cached before elaborating downstream modules in a multi-file modular project."""
    env = make_lean_env()
    t0 = time.monotonic()
    rc, combined = _run_subprocess_filebacked(
        ["lake", "build", "--no-ansi", target_module],
        cwd=project_dir,
        env=env,
        timeout=timeout,
    )
    dur = time.monotonic() - t0
    diags = parse_lean_diagnostics(combined)
    return BuildResult(
        ok=(rc == 0),
        returncode=rc,
        duration_sec=round(dur, 2),
        stdout=combined,
        stderr="",
        diagnostics=diags,
    )


def run_compliance_audit(
    project_dir: Path,
    *,
    skip_build: bool = True,
    skip_linter: bool = False,
) -> dict[str, Any]:
    """Run `scripts/audit_lean.py --json` (including KernelCheck & official runLinter) as the compliance gate."""
    cmd = [sys.executable, str(AUDIT_SCRIPT), str(project_dir), "--json"]
    if skip_build:
        cmd.append("--skip-build")
    if skip_linter:
        cmd.append("--skip-linter")
    proc = subprocess.run(
        cmd,
        cwd=str(REPO_ROOT),
        env=make_lean_env(),
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    try:
        return json.loads(proc.stdout)
    except Exception as exc:
        return {
            "passed": False,
            "error": f"Failed to parse audit_lean.py JSON output: {exc}",
            "stdout": proc.stdout,
            "stderr": proc.stderr,
            "returncode": proc.returncode,
        }
