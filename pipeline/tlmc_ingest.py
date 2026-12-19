"""TLMC conjecture bilingual ingestion, claim-status checking, and IngestedPaper adapter."""

from __future__ import annotations

import base64
import csv
import dataclasses
import re
from pathlib import Path
from typing import Any

import requests

from pipeline.ingest import IngestedPaper
from pipeline.lean_runner import REPO_ROOT

TLMC_REPO_OWNER = "RSI-Labs"
TLMC_REPO_NAME = "The-Last-Math-Competition"
TLMC_LOCAL_DIR = REPO_ROOT / "refs" / "The-Last-Math-Competition"


@dataclasses.dataclass
class TLMCConjecture:
    conjecture_id: str  # 11-digit zero-padded string, e.g. "00000009491"
    english_text: str
    chinese_text: str
    raw_markdown: str
    source_path: str
    metadata: dict[str, Any]

    def bilingual_block(self) -> str:
        return (
            f"# Conjecture {self.conjecture_id}\n\n"
            f"**English.** {self.english_text}\n\n"
            f"**中文。** {self.chinese_text}\n"
        )

    def to_metadata(self) -> dict[str, Any]:
        return {
            "conjecture_id": self.conjecture_id,
            "source_path": self.source_path,
            "english_text": self.english_text,
            "chinese_text": self.chinese_text,
            "metadata": self.metadata,
        }


def normalize_conjecture_id(raw_id: str) -> str:
    """Normalize numeric TLMC conjecture ID to 11-digit zero-padded string."""
    cleaned = raw_id.strip().removesuffix(".md")
    if cleaned.isdigit():
        return cleaned.zfill(11)
    m = re.search(r"(\d{5,11})", cleaned)
    if m:
        return m.group(1).zfill(11)
    raise ValueError(f"Invalid TLMC conjecture ID: {raw_id!r}")


def parse_bilingual_conjecture_markdown(md_text: str) -> tuple[str, str]:
    """Parse official TLMC conjecture markdown into `(english_text, chinese_text)`."""
    en_match = re.search(
        r"\*\*English\.?\*\*\s*(.*?)(?=\n\s*\*\*中文|\Z)",
        md_text,
        flags=re.DOTALL,
    )
    zh_match = re.search(
        r"\*\*中文[。.]?\*\*\s*(.*?)(?=\Z)",
        md_text,
        flags=re.DOTALL,
    )
    en_text = en_match.group(1).strip() if en_match else ""
    zh_text = zh_match.group(1).strip() if zh_match else ""
    if not en_text and not zh_text:
        # Fallback: strip title line and return body as English text
        body = re.sub(r"^\s*#\s*\S+\s*\n+", "", md_text.strip())
        en_text = body.strip()
    return en_text, zh_text


def _lookup_metadata_csv(conjecture_id: str, tlmc_dir: Path) -> dict[str, Any]:
    meta_csv = tlmc_dir / "metadata.csv"
    if not meta_csv.exists():
        return {}
    try:
        with meta_csv.open(encoding="utf-8", errors="replace") as f:
            for row in csv.DictReader(f):
                if row.get("id", "").zfill(11) == conjecture_id:
                    return dict(row)
    except Exception:
        return {}
    return {}


def fetch_conjecture_from_github(conjecture_id: str, timeout: int = 20) -> str:
    """Fallback fetch from upstream RSI-Labs/The-Last-Math-Competition GitHub API."""
    url = (
        f"https://api.github.com/repos/{TLMC_REPO_OWNER}/{TLMC_REPO_NAME}"
        f"/contents/conjectures/{conjecture_id}.md"
    )
    resp = requests.get(
        url,
        headers={"Accept": "application/vnd.github+json", "User-Agent": "formal-refutations/0.3"},
        timeout=timeout,
    )
    resp.raise_for_status()
    payload = resp.json()
    content_b64 = payload.get("content") or ""
    return base64.b64decode(content_b64).decode("utf-8")


def load_tlmc_conjecture(
    *,
    conjecture_id: str | None = None,
    conjecture_file: Path | None = None,
    tlmc_dir: Path | None = None,
    allow_remote_fetch: bool = True,
) -> TLMCConjecture:
    """Load an official TLMC conjecture from local clone, explicit file, or GitHub API."""
    ref_dir = tlmc_dir or TLMC_LOCAL_DIR

    if conjecture_file is not None:
        p = conjecture_file.resolve()
        if not p.exists():
            raise FileNotFoundError(f"Conjecture file not found: {p}")
        cid = normalize_conjecture_id(conjecture_id or p.stem)
        raw_md = p.read_text(encoding="utf-8")
        source_path = str(p)
    else:
        if not conjecture_id:
            raise ValueError("Must specify either conjecture_id or conjecture_file")
        cid = normalize_conjecture_id(conjecture_id)
        local_md = ref_dir / "conjectures" / f"{cid}.md"
        if local_md.exists():
            raw_md = local_md.read_text(encoding="utf-8")
            source_path = str(local_md)
        elif allow_remote_fetch:
            raw_md = fetch_conjecture_from_github(cid)
            source_path = f"github:{TLMC_REPO_OWNER}/{TLMC_REPO_NAME}/conjectures/{cid}.md"
        else:
            raise FileNotFoundError(f"Conjecture {cid} not found at {local_md}")

    en_text, zh_text = parse_bilingual_conjecture_markdown(raw_md)
    meta = _lookup_metadata_csv(cid, ref_dir)
    return TLMCConjecture(
        conjecture_id=cid,
        english_text=en_text,
        chinese_text=zh_text,
        raw_markdown=raw_md,
        source_path=source_path,
        metadata=meta,
    )


def check_tlmc_claim_status(
    conjecture_id: str,
    *,
    tlmc_dir: Path | None = None,
    local_solutions_dir: Path | None = None,
    check_remote: bool = False,
) -> dict[str, Any]:
    """Check whether a TLMC conjecture is already solved locally or upstream on GitHub."""
    cid = normalize_conjecture_id(conjecture_id)
    ref_dir = tlmc_dir or TLMC_LOCAL_DIR
    sol_root = local_solutions_dir or (REPO_ROOT / "solutions")

    local_ref_sol = ref_dir / "solutions" / cid
    local_ws_sol = sol_root / cid
    meta = _lookup_metadata_csv(cid, ref_dir)

    result: dict[str, Any] = {
        "conjecture_id": cid,
        "metadata_proven": meta.get("proven") == "true",
        "metadata_disproven": meta.get("disproven") == "true",
        "local_ref_solution_exists": local_ref_sol.exists() and any(local_ref_sol.iterdir()),
        "local_workspace_submissions": (
            sorted(p.name for p in local_ws_sol.iterdir() if p.is_dir())
            if local_ws_sol.exists()
            else []
        ),
        "remote_checked": False,
        "remote_main_solution_exists": None,
        "remote_open_prs": [],
        "claimed": False,
    }

    if check_remote:
        result["remote_checked"] = True
        try:
            sol_url = (
                f"https://api.github.com/repos/{TLMC_REPO_OWNER}/{TLMC_REPO_NAME}"
                f"/contents/solutions/{cid}"
            )
            r1 = requests.get(
                sol_url,
                headers={"Accept": "application/vnd.github+json", "User-Agent": "formal-refutations/0.3"},
                timeout=15,
            )
            result["remote_main_solution_exists"] = r1.status_code == 200

            pr_url = (
                f"https://api.github.com/search/issues"
                f"?q=repo:{TLMC_REPO_OWNER}/{TLMC_REPO_NAME}+is:pr+{cid}"
            )
            r2 = requests.get(
                pr_url,
                headers={"Accept": "application/vnd.github+json", "User-Agent": "formal-refutations/0.3"},
                timeout=15,
            )
            if r2.status_code == 200:
                items = r2.json().get("items") or []
                result["remote_open_prs"] = [
                    {
                        "number": it.get("number"),
                        "state": it.get("state"),
                        "title": it.get("title"),
                        "url": it.get("html_url"),
                    }
                    for it in items
                ]
        except Exception as exc:
            result["remote_error"] = str(exc)

    result["claimed"] = bool(
        result["metadata_proven"]
        or result["metadata_disproven"]
        or result["local_ref_solution_exists"]
        or result["remote_main_solution_exists"]
        or result["remote_open_prs"]
    )
    return result


def conjecture_to_ingested_paper(
    conj: TLMCConjecture,
    *,
    verdict: str,
    strategy_notes: str,
    explore_output: str,
    source_dir: Path,
) -> IngestedPaper:
    """Adapt a TLMC conjecture + triage findings into `IngestedPaper` for the shared staged prover."""
    verdict_norm = "Proven" if verdict.lower().startswith("prov") else "Disproved"
    raw_text = (
        f"{conj.bilingual_block()}\n"
        f"## Target Verdict: {verdict_norm}\n\n"
        f"### Mathematical Strategy & Alignment Notes\n{strategy_notes.strip()}\n\n"
        f"### Computational Exploration Evidence (`explore.py`)\n```\n{explore_output.strip()[:6000]}\n```\n"
    )
    return IngestedPaper(
        paper_id=f"tlmc_{conj.conjecture_id}",
        title=f"TLMC Conjecture {conj.conjecture_id} ({verdict_norm})",
        authors=["TLMC Automated Solver"],
        source_type="tlmc_conjecture",
        source_ref=conj.source_path,
        arxiv_id=None,
        arxiv_version=None,
        source_dir=source_dir,
        source_files=[f"conjecture_{conj.conjecture_id}.md"],
        raw_text=raw_text,
        outline_items=[
            {
                "kind": "conjecture",
                "title": f"TLMC {conj.conjecture_id} ({verdict_norm})",
                "body": conj.bilingual_block(),
            }
        ],
        outline_markdown=conj.bilingual_block(),
    )
