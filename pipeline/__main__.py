"""Unified CLI entrypoint for `formal-refutations`:

  python -m pipeline paper ...         # Automated Lean 4 paper verification
  python -m pipeline bridge ...        # Post-hoc automated BridgeCheck prover
  python -m pipeline tlmc verify ...   # 8-Gate TLMC Proven/Disproved validator
  python -m pipeline tlmc solve ...    # Automated TLMC Proven/Disproved solver
"""

from __future__ import annotations

import sys


def main(argv: list[str] | None = None) -> int:
    args = list(sys.argv[1:] if argv is None else argv)
    if not args or args[0] in {"-h", "--help"}:
        print(
            "Usage:\n"
            "  python -m pipeline paper [verify_paper options...]\n"
            "  python -m pipeline bridge --project DIR --google-file FILE [--target-decl NAME ...]\n"
            "  python -m pipeline tlmc verify [--submission DIR | --all] [--llm-audit] ...\n"
            "  python -m pipeline tlmc solve  --conjecture-id ID [--verdict auto|proven|disproved] ...\n"
        )
        return 0

    cmd, rest = args[0], args[1:]
    if cmd == "paper":
        from pipeline import verify_paper

        old_argv = sys.argv
        try:
            sys.argv = ["pipeline.verify_paper", *rest]
            return verify_paper.main()
        finally:
            sys.argv = old_argv

    if cmd == "bridge":
        from pipeline import bridge_prover

        return bridge_prover.main(rest)

    if cmd == "tlmc":
        from pipeline import tlmc_pipeline

        return tlmc_pipeline.main(rest)

    print(f"Unknown pipeline subcommand: {cmd!r} (expected 'paper', 'bridge', or 'tlmc')", file=sys.stderr)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
