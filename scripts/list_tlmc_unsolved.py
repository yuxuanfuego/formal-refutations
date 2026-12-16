#!/usr/bin/env python3
"""Filter unsolved conjectures in refs/The-Last-Math-Competition for rapid counterexample hunting."""

from __future__ import annotations

import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TLMC = ROOT / "refs" / "The-Last-Math-Competition"


def main() -> None:
    parser = argparse.ArgumentParser(description="Search unsolved TLMC conjectures.")
    parser.add_argument("--keyword", default="", help="Case-insensitive keyword filter (e.g. inequality, graph, prime)")
    parser.add_argument("--max-chars", type=int, default=600, help="Prefer short statements (default <= 600 chars)")
    parser.add_argument("--limit", type=int, default=15, help="Max results to display")
    parser.add_argument("--start-id", type=int, default=1, help="Start scanning from conjecture integer ID")
    args = parser.parse_args()

    meta_path = TLMC / "metadata.csv"
    if not meta_path.exists():
        raise SystemExit(f"Missing {meta_path}. Clone TLMC into refs/ first.")

    unsolved_ids: list[str] = []
    with meta_path.open(encoding="utf-8", errors="replace") as f:
        for row in csv.DictReader(f):
            if row.get("proven") == "false" and row.get("disproven") == "false":
                cid = row["id"]
                if int(cid) >= args.start_id:
                    unsolved_ids.append(cid)

    print(f"Total unsolved conjectures (>= {args.start_id}): {len(unsolved_ids)}")
    kw = args.keyword.lower()
    shown = 0
    for cid in unsolved_ids:
        md = TLMC / "conjectures" / f"{cid}.md"
        if not md.exists():
            continue
        text = md.read_text(encoding="utf-8", errors="replace").strip()
        if args.max_chars and len(text) > args.max_chars:
            continue
        if kw and kw not in text.lower():
            continue
        print("=" * 60)
        print(text)
        shown += 1
        if shown >= args.limit:
            break
    print("=" * 60)
    print(f"Displayed {shown} candidates.")


if __name__ == "__main__":
    main()
