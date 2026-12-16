#!/usr/bin/env python3
"""Scaffold a new paper verification project or TLMC competition submission."""

from __future__ import annotations

import argparse
import datetime as dt
import os
import re
import shutil
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TPL_LEAN = ROOT / "templates" / "lean4-mathlib"
TPL_TLMC = ROOT / "templates" / "tlmc-submission"


def copy_lean_template(dest: Path, lib_name: str, pkg_name: str) -> None:
    dest.mkdir(parents=True, exist_ok=True)
    for fname in [".gitignore", "lean-toolchain", "lake-manifest.json"]:
        src = TPL_LEAN / fname
        if src.exists():
            shutil.copy2(src, dest / fname)

    lakefile = (TPL_LEAN / "lakefile.toml").read_text(encoding="utf-8")
    lakefile = lakefile.replace("name = \"Template\"", f"name = \"{pkg_name}\"", 1)
    lakefile = lakefile.replace("defaultTargets = [\"Template\"]", f"defaultTargets = [\"{lib_name}\"]")
    lakefile = lakefile.replace("name = \"Template\"\n", f"name = \"{lib_name}\"\n")
    (dest / "lakefile.toml").write_text(lakefile, encoding="utf-8")

    (dest / f"{lib_name}.lean").write_text(f"module\n\npublic import {lib_name}.Main\n", encoding="utf-8")
    mod_dir = dest / lib_name
    mod_dir.mkdir(exist_ok=True)
    (mod_dir / "Main.lean").write_text(
        f"module\n\npublic import Mathlib.Basic.Real.Basic\nimport Mathlib.Tactic.Positivity\n\n@[expose] public section\n\nnamespace {lib_name}\n\n"
        f"/-- Replace with your target theorem or disproof. -/\n"
        f"theorem sanity_check : 1 + 1 = 2 := rfl\n\nend {lib_name}\n",
        encoding="utf-8",
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Create a new Lean 4 paper or TLMC project.")
    sub = parser.add_subparsers(dest="kind", required=True)

    p_paper = sub.add_parser("paper", help="Create papers/<paper_id>/")
    p_paper.add_argument("paper_id", help="e.g. arxiv_2601_01234")
    p_paper.add_argument("--lib-name", default="Paper", help="Lean library root name")

    p_tlmc = sub.add_parser("tlmc", help="Create solutions/<11-digit-id>/<github_id>_submission_<ts>/")
    p_tlmc.add_argument("conjecture_id", help="11-digit conjecture ID, e.g. 00000000001")
    p_tlmc.add_argument(
        "--github-id",
        default=os.environ.get("TLMC_GITHUB_ID") or os.environ.get("GITHUB_USER") or None,
        help="Your GitHub username (or set TLMC_GITHUB_ID)",
    )

    args = parser.parse_args()

    if args.kind == "paper":
        dest = ROOT / "papers" / args.paper_id
        if dest.exists():
            raise SystemExit(f"Already exists: {dest}")
        pkg = re.sub(r"[^a-zA-Z0-9_]", "_", args.paper_id).lower()
        copy_lean_template(dest, lib_name=args.lib_name, pkg_name=pkg)
        (dest / "README.md").write_text(
            f"# {args.paper_id}\n\n"
            f"## Source Paper\n- Title / URL:\n\n"
            f"## Semantic Alignment Checklist\n- [ ] Definitions checked\n- [ ] Hypotheses checked\n- [ ] Conclusions checked\n",
            encoding="utf-8",
        )
        print(f"Created paper project: {dest}")
        print(f"Next: cd {dest} && lake exe cache get && lake build")
    else:
        if not args.github_id:
            parser.error("tlmc requires --github-id <your_github_username> (or set TLMC_GITHUB_ID)")
        cid = args.conjecture_id.zfill(11)
        if not re.fullmatch(r"\d{11}", cid):
            raise SystemExit(f"Invalid conjecture ID: {args.conjecture_id}")
        ts = dt.datetime.now().strftime("%Y%m%d%H%M%S")
        dest = ROOT / "solutions" / cid / f"{args.github_id}_submission_{ts}"
        dest.mkdir(parents=True, exist_ok=True)
        copy_lean_template(dest / "lean", lib_name="Solution", pkg_name=f"conjecture_{cid}")
        tex = (TPL_TLMC / "proof.tex").read_text(encoding="utf-8")
        tex = tex.replace("CONJECTURE_ID", cid).replace("GITHUB_ID", args.github_id)
        (dest / "proof.tex").write_text(tex, encoding="utf-8")
        shutil.copy2(TPL_TLMC / "verify.py", dest / "verify.py")
        print(f"Created TLMC submission: {dest}")
        print(f"Next: cd {dest}/lean && lake exe cache get && lake build")


if __name__ == "__main__":
    main()
