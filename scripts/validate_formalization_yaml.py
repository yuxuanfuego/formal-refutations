#!/usr/bin/env python3
"""Strict validator for v0.4 `formalization.yaml` files under `papers/<paper_id>/`.

Checks schema completeness, arXiv version hygiene, standard-axiom compliance,
and cross-file parity with sibling `lean-toolchain` and `verification_report.json`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

import yaml

REPO_ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_SOURCE_TYPES = {"arxiv", "tex", "pdf", "markdown", "text", "literature", "tlmc_conjecture"}
ALLOWED_FIDELITY_VERDICTS = {"aligned", "minor_notes"}


def validate_formalization_yaml(yaml_path: Path, *, check_parity: bool = True) -> dict[str, Any]:
    """Validate a single `formalization.yaml` file and return structured result."""
    yaml_path = yaml_path.resolve()
    errors: list[str] = []
    warnings: list[str] = []

    if not yaml_path.exists():
        return {"ok": False, "path": str(yaml_path), "errors": ["File does not exist"], "warnings": []}

    try:
        data = yaml.safe_load(yaml_path.read_text(encoding="utf-8"))
    except Exception as exc:
        return {"ok": False, "path": str(yaml_path), "errors": [f"YAML parse error: {exc}"], "warnings": []}

    if not isinstance(data, dict):
        return {"ok": False, "path": str(yaml_path), "errors": ["Root YAML document must be a mapping"], "warnings": []}

    # 1. Version
    if data.get("version") != "v0.4":
        errors.append(f"Expected version 'v0.4', got {data.get('version')!r}")

    # 2. Project section
    proj = data.get("project")
    if not isinstance(proj, dict):
        errors.append("Missing or non-mapping `project` section")
    else:
        for req in ("name", "library", "toolchain", "description"):
            if not isinstance(proj.get(req), str) or not proj[req].strip():
                errors.append(f"`project.{req}` must be a non-empty string")
        tc = str(proj.get("toolchain") or "")
        if tc and not re.match(r"^leanprover/lean4:v\d+\.\d+\.\d+", tc):
            errors.append(f"`project.toolchain` has invalid format: {tc!r}")

    # 3. Sources section
    sources = data.get("sources")
    if not isinstance(sources, list) or not sources:
        errors.append("`sources` must be a non-empty list")
    else:
        for idx, src in enumerate(sources):
            if not isinstance(src, dict):
                errors.append(f"`sources[{idx}]` must be a mapping")
                continue
            for req in ("title", "type", "ref"):
                if not isinstance(src.get(req), str) or not src[req].strip():
                    errors.append(f"`sources[{idx}].{req}` must be a non-empty string")
            stype = src.get("type")
            if stype not in ALLOWED_SOURCE_TYPES:
                errors.append(f"`sources[{idx}].type`={stype!r} not in {sorted(ALLOWED_SOURCE_TYPES)}")
            if stype == "arxiv":
                aid = src.get("arxiv_id")
                aver = src.get("arxiv_version")
                if not isinstance(aid, str) or not re.match(r"^\d{4}\.\d{4,5}$", aid):
                    errors.append(f"`sources[{idx}].arxiv_id` must match YYMM.NNNNN, got {aid!r}")
                if not isinstance(aver, str) or not re.match(r"^v\d+$", aver):
                    errors.append(f"`sources[{idx}].arxiv_version` must match v<N> (e.g. 'v1'), got {aver!r}")

    # 4. Automation section
    auto = data.get("automation")
    if not isinstance(auto, dict):
        errors.append("Missing or non-mapping `automation` section")
    else:
        if not isinstance(auto.get("pipeline"), str) or not auto["pipeline"].strip():
            errors.append("`automation.pipeline` must be a non-empty string")
        ts = auto.get("timestamp_utc")
        if not isinstance(ts, str) or not re.match(r"^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}Z$", ts):
            errors.append(f"`automation.timestamp_utc` must be ISO-8601 UTC, got {ts!r}")
        if not isinstance(auto.get("methods"), list) or not auto["methods"]:
            errors.append("`automation.methods` must be a non-empty list")

    # 5. Status section (Hard Rules enforcement)
    status = data.get("status")
    if not isinstance(status, dict):
        errors.append("Missing or non-mapping `status` section")
    else:
        if status.get("audit_passed") is not True:
            errors.append(f"`status.audit_passed` must be true for published papers, got {status.get('audit_passed')!r}")
        if status.get("sorry_count") != 0:
            errors.append(f"`status.sorry_count` must be 0, got {status.get('sorry_count')!r}")
        checked = status.get("checked_declarations")
        if not isinstance(checked, int) or checked < 1:
            errors.append(f"`status.checked_declarations` must be an integer >= 1, got {checked!r}")
        axioms = status.get("axioms")
        if not isinstance(axioms, list):
            errors.append("`status.axioms` must be a list")
        else:
            bad_ax = [a for a in axioms if a not in ALLOWED_AXIOMS]
            if bad_ax:
                errors.append(f"`status.axioms` contains non-standard axioms: {bad_ax}")

    # 6. Fidelity & review sections
    fid = data.get("fidelity")
    if not isinstance(fid, dict):
        errors.append("Missing or non-mapping `fidelity` section")
    else:
        ov = fid.get("overall_verdict")
        if ov not in ALLOWED_FIDELITY_VERDICTS:
            errors.append(f"`fidelity.overall_verdict` must be in {sorted(ALLOWED_FIDELITY_VERDICTS)}, got {ov!r}")
        if not isinstance(fid.get("summary"), str) or not fid["summary"].strip():
            errors.append("`fidelity.summary` must be a non-empty string")

    rev = data.get("review")
    if not isinstance(rev, dict) or not isinstance(rev.get("status"), str) or not rev["status"].strip():
        errors.append("`review.status` must be a non-empty string")

    # 7. Cross-file parity checks
    if check_parity and isinstance(proj, dict) and isinstance(status, dict):
        pdir = yaml_path.parent
        tc_file = pdir / "lean-toolchain"
        if tc_file.exists():
            actual_tc = tc_file.read_text(encoding="utf-8").strip()
            if proj.get("toolchain") != actual_tc:
                errors.append(f"Toolchain parity mismatch: yaml={proj.get('toolchain')!r} vs lean-toolchain={actual_tc!r}")
        rep_file = pdir / "verification_report.json"
        if rep_file.exists():
            try:
                rep = json.loads(rep_file.read_text(encoding="utf-8"))
                ax_audit = (rep.get("audit") or {}).get("axiom_audit") or {}
                rep_passed = bool((rep.get("audit") or {}).get("passed"))
                if status.get("audit_passed") != rep_passed:
                    errors.append(f"Parity mismatch: yaml audit_passed={status.get('audit_passed')} vs verification_report.json={rep_passed}")
                rep_count = ax_audit.get("checked_count")
                if isinstance(rep_count, int) and status.get("checked_declarations") != rep_count:
                    errors.append(f"Parity mismatch: yaml checked_declarations={status.get('checked_declarations')} vs report={rep_count}")
                rep_results = ax_audit.get("results") or {}
                if isinstance(rep_results, dict) and rep_results:
                    rep_axioms = sorted({a for lst in rep_results.values() for a in lst})
                    yaml_axioms = sorted(status.get("axioms") or [])
                    if yaml_axioms != rep_axioms:
                        errors.append(f"Axiom parity mismatch: yaml={yaml_axioms} vs report={rep_axioms}")
            except Exception as exc:
                warnings.append(f"Could not parse sibling verification_report.json: {exc}")

    return {"ok": len(errors) == 0, "path": str(yaml_path), "errors": errors, "warnings": warnings}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Validate v0.4 formalization.yaml files.")
    grp = parser.add_mutually_exclusive_group(required=True)
    grp.add_argument("yaml_file", nargs="?", type=Path, help="Single formalization.yaml path")
    grp.add_argument(
        "--all",
        action="store_true",
        help="Validate all formalization.yaml files under papers/ and refutations/",
    )
    parser.add_argument("--papers-root", type=Path, default=None, help="Override root directory to scan recursively")
    parser.add_argument("--no-parity", action="store_true", help="Skip sibling file parity checks")
    args = parser.parse_args(argv)

    def _collect_yamls(base: Path) -> list[Path]:
        if not base.is_dir():
            return []
        found = []
        for p in sorted(base.rglob("formalization.yaml")):
            if any(part in {".lake", ".source", ".git"} for part in p.parts):
                continue
            found.append(p)
        return found

    if args.all:
        if args.papers_root is not None:
            targets = _collect_yamls(args.papers_root)
        else:
            targets = sorted(
                _collect_yamls(REPO_ROOT / "papers")
                + _collect_yamls(REPO_ROOT / "refutations")
            )
        if not targets:
            scope = args.papers_root or REPO_ROOT
            print(f"No formalization.yaml files found under {scope}")
            return 0
    else:
        targets = [args.yaml_file]

    all_ok = True
    for t in targets:
        res = validate_formalization_yaml(t, check_parity=not args.no_parity)
        tag = "OK" if res["ok"] else "FAIL"
        print(f"[{tag}] {t}")
        for err in res["errors"]:
            print(f"       ERROR: {err}")
        for warn in res["warnings"]:
            print(f"       WARN : {warn}")
        if not res["ok"]:
            all_ok = False
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
