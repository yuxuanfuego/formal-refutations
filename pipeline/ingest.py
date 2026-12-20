"""Multi-source paper ingestion (.tex, .pdf, .md, .txt, arXiv) and outline extraction."""

from __future__ import annotations

import dataclasses
import gzip
import html
import io
import re
import shutil
import subprocess
import tarfile
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any

import requests

ARXIV_API = "https://export.arxiv.org/api/query"
ARXIV_EPRINT = "https://arxiv.org/e-print/{arxiv_id}"
ARXIV_PDF = "https://arxiv.org/pdf/{arxiv_id}.pdf"
USER_AGENT = "formal-refutations/0.1 (paper-verification-pipeline)"

ENV_KINDS = (
    "definition",
    "defn",
    "lemma",
    "lem",
    "proposition",
    "prop",
    "theorem",
    "thm",
    "corollary",
    "cor",
    "claim",
    "conjecture",
    "remark",
    "example",
)


@dataclasses.dataclass
class IngestedPaper:
    paper_id: str
    title: str
    authors: list[str]
    source_type: str  # "arxiv" | "tex" | "pdf" | "markdown" | "text"
    source_ref: str
    arxiv_id: str | None
    arxiv_version: str | None
    source_dir: Path
    source_files: list[str]
    raw_text: str
    outline_items: list[dict[str, Any]]
    outline_markdown: str

    def to_metadata(self) -> dict[str, Any]:
        return {
            "paper_id": self.paper_id,
            "title": self.title,
            "authors": self.authors,
            "source_type": self.source_type,
            "source_ref": self.source_ref,
            "arxiv_id": self.arxiv_id,
            "arxiv_version": self.arxiv_version,
            "source_files": self.source_files,
            "char_count": len(self.raw_text),
            "outline_count": len(self.outline_items),
        }


def _strip_tex_comments(tex: str) -> str:
    lines: list[str] = []
    for line in tex.splitlines():
        out = []
        escaped = False
        for ch in line:
            if ch == "%" and not escaped:
                break
            out.append(ch)
            escaped = (ch == "\\") and not escaped
        lines.append("".join(out))
    return "\n".join(lines)


def _expand_tex_inputs(main_file: Path, base_dir: Path, seen: set[Path] | None = None) -> str:
    if seen is None:
        seen = set()
    resolved = main_file.resolve()
    if resolved in seen or not resolved.exists():
        return ""
    seen.add(resolved)
    text = resolved.read_text(encoding="utf-8", errors="replace")

    # Match braced `\input{foo}`, `\include{foo}`, `\subfile{foo}` AND classic TeX braceless `\input foo.tex`
    input_re = re.compile(
        r"\\(?:input|include|subfile)\s*(?:\{([^}]+)\}|([A-Za-z0-9_./-]+\.tex|[A-Za-z0-9_./-]+)(?=\s|$))"
    )

    def _expand_line(line: str) -> str:
        # Ignore commented-out `\input` directives (after an unescaped `%`)
        comment_idx = -1
        escaped = False
        for idx, ch in enumerate(line):
            if ch == "%" and not escaped:
                comment_idx = idx
                break
            escaped = (ch == "\\") and not escaped
        code_part = line if comment_idx == -1 else line[:comment_idx]
        comment_part = "" if comment_idx == -1 else line[comment_idx:]

        def repl(match: re.Match[str]) -> str:
            ref = (match.group(1) or match.group(2) or "").strip()
            if not ref:
                return match.group(0)
            cand = base_dir / ref
            if not cand.exists() and not ref.endswith(".tex"):
                cand = base_dir / f"{ref}.tex"
            if cand.exists() and cand.is_file():
                return "\n" + _expand_tex_inputs(cand, base_dir, seen) + "\n"
            return match.group(0)

        return input_re.sub(repl, code_part) + comment_part

    return "\n".join(_expand_line(ln) for ln in text.splitlines())


def _pick_main_tex(tex_files: list[Path]) -> Path:
    for p in tex_files:
        txt = p.read_text(encoding="utf-8", errors="replace")
        if r"\begin{document}" in txt:
            return p
    return max(tex_files, key=lambda p: p.stat().st_size)


def _pdf_to_text(pdf_path: Path) -> str:
    pdftotext = shutil.which("pdftotext")
    if not pdftotext:
        raise RuntimeError("pdftotext is not installed; cannot extract text from PDF.")
    proc = subprocess.run(
        [pdftotext, str(pdf_path), "-"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"pdftotext failed on {pdf_path}: {proc.stderr.strip()}")
    return proc.stdout


def _fetch_arxiv_metadata_from_abs(clean_id: str) -> dict[str, Any]:
    """Fallback metadata parser using standard citation meta tags on https://arxiv.org/abs/<id>."""
    base_id = re.sub(r"v\d+$", "", clean_id)
    resp = requests.get(
        f"https://arxiv.org/abs/{clean_id}",
        headers={"User-Agent": USER_AGENT},
        timeout=30,
    )
    resp.raise_for_status()
    page = resp.text
    title_m = re.search(r'<meta\s+name="citation_title"\s+content="([^"]+)"', page)
    title = html.unescape(title_m.group(1)).strip() if title_m else f"arXiv:{clean_id}"
    title = re.sub(r"\s+", " ", title)
    authors = [
        html.unescape(m.group(1)).strip()
        for m in re.finditer(r'<meta\s+name="citation_author"\s+content="([^"]+)"', page)
        if m.group(1).strip()
    ]
    abs_m = re.search(r'<meta\s+name="citation_abstract"\s+content="([^"]+)"', page)
    summary = re.sub(r"\s+", " ", html.unescape(abs_m.group(1)).strip()) if abs_m else ""
    ver_m = re.search(rf"{re.escape(base_id)}(v\d+)", page)
    version = ver_m.group(1) if ver_m else (re.search(r"(v\d+)$", clean_id).group(1) if re.search(r"(v\d+)$", clean_id) else None)
    return {
        "arxiv_id": base_id,
        "arxiv_version": version,
        "title": title or f"arXiv:{clean_id}",
        "authors": authors,
        "abstract": summary,
        "url": f"https://arxiv.org/abs/{base_id}{version or ''}",
    }


def fetch_arxiv_metadata(arxiv_id: str) -> dict[str, Any]:
    """Fetch title, authors, abstract, and verified version from arXiv Atom API (with /abs/ fallback on 429)."""
    clean_id = arxiv_id.strip().removeprefix("arXiv:").removeprefix("arxiv:")
    resp = requests.get(
        ARXIV_API,
        params={"id_list": clean_id},
        headers={"User-Agent": USER_AGENT},
        timeout=30,
    )
    if resp.status_code in {429, 500, 502, 503, 504}:
        return _fetch_arxiv_metadata_from_abs(clean_id)
    resp.raise_for_status()
    root = ET.fromstring(resp.text)
    ns = {"atom": "http://www.w3.org/2005/Atom"}
    entry = root.find("atom:entry", ns)
    if entry is None:
        raise RuntimeError(f"arXiv entry not found for {clean_id}")
    raw_id = (entry.findtext("atom:id", default="", namespaces=ns) or "").strip()
    title = re.sub(r"\s+", " ", (entry.findtext("atom:title", default="", namespaces=ns) or "").strip())
    summary = re.sub(r"\s+", " ", (entry.findtext("atom:summary", default="", namespaces=ns) or "").strip())
    authors = [
        (a.findtext("atom:name", default="", namespaces=ns) or "").strip()
        for a in entry.findall("atom:author", ns)
    ]
    ver_match = re.search(r"(v\d+)$", raw_id)
    version = ver_match.group(1) if ver_match else None
    base_id = re.sub(r"v\d+$", "", clean_id)
    return {
        "arxiv_id": base_id,
        "arxiv_version": version,
        "title": title or f"arXiv:{clean_id}",
        "authors": [a for a in authors if a],
        "abstract": summary,
        "url": f"https://arxiv.org/abs/{base_id}{version or ''}",
    }


def download_arxiv_source(arxiv_id: str, out_dir: Path) -> tuple[str, list[str], str]:
    """Download arXiv e-print source (TeX tarball or gzipped TeX, fallback to PDF)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    clean_id = arxiv_id.strip().removeprefix("arXiv:").removeprefix("arxiv:")
    resp = requests.get(
        ARXIV_EPRINT.format(arxiv_id=clean_id),
        headers={"User-Agent": USER_AGENT},
        timeout=60,
    )
    if resp.status_code == 200 and resp.content:
        data = resp.content
        # 1. Try tar / tar.gz
        try:
            with tarfile.open(fileobj=io.BytesIO(data), mode="r:*") as tf:
                members = [
                    m for m in tf.getmembers()
                    if m.isfile() and not m.name.startswith("/") and ".." not in Path(m.name).parts
                ]
                for m in members:
                    target = out_dir / m.name
                    target.parent.mkdir(parents=True, exist_ok=True)
                    src_f = tf.extractfile(m)
                    if src_f is not None:
                        target.write_bytes(src_f.read())
            tex_files = sorted(out_dir.rglob("*.tex"))
            if tex_files:
                main_tex = _pick_main_tex(tex_files)
                merged = _expand_tex_inputs(main_tex, main_tex.parent)
                rel_files = [str(p.relative_to(out_dir)) for p in tex_files]
                return merged, rel_files, "arxiv"
        except tarfile.TarError:
            pass

        # 2. Try single gzipped .tex
        if data[:2] == b"\x1f\x8b":
            try:
                decompressed = gzip.decompress(data)
                if b"\\begin{document}" in decompressed or b"\\section" in decompressed:
                    tex_path = out_dir / f"{clean_id.replace('/', '_')}.tex"
                    tex_path.write_bytes(decompressed)
                    return decompressed.decode("utf-8", errors="replace"), [tex_path.name], "arxiv"
            except Exception:
                pass

        # 3. Try raw PDF returned by e-print endpoint
        if data[:4] == b"%PDF":
            pdf_path = out_dir / f"{clean_id.replace('/', '_')}.pdf"
            pdf_path.write_bytes(data)
            return _pdf_to_text(pdf_path), [pdf_path.name], "arxiv"

    # Fallback: fetch official PDF directly
    pdf_resp = requests.get(
        ARXIV_PDF.format(arxiv_id=clean_id),
        headers={"User-Agent": USER_AGENT},
        timeout=60,
    )
    pdf_resp.raise_for_status()
    pdf_path = out_dir / f"{clean_id.replace('/', '_')}.pdf"
    pdf_path.write_bytes(pdf_resp.content)
    return _pdf_to_text(pdf_path), [pdf_path.name], "arxiv"


def extract_outline(raw_text: str, is_tex: bool) -> tuple[str | None, list[dict[str, Any]], str]:
    """Extract title, sections, and formal math environments into a compact outline."""
    items: list[dict[str, Any]] = []
    detected_title: str | None = None

    if is_tex:
        clean = _strip_tex_comments(raw_text)
        m_title = re.search(r"\\title(?:\[[^\]]*\])?\{(.*?)\}", clean, re.DOTALL)
        if m_title:
            detected_title = re.sub(r"\s+", " ", re.sub(r"\\[a-zA-Z]+\s*", " ", m_title.group(1))).strip()

        doc_start = clean.find(r"\begin{document}")
        doc_end = clean.find(r"\end{document}")
        body = clean[doc_start + len(r"\begin{document}") : doc_end if doc_end != -1 else len(clean)] if doc_start != -1 else clean

        custom_envs = re.findall(r"\\newtheorem\*?\{([a-zA-Z0-9_]+)\}", clean)
        all_envs = list(dict.fromkeys([*ENV_KINDS, *custom_envs]))
        env_alt = "|".join(re.escape(e) for e in all_envs)
        token_pat = re.compile(
            rf"\\(?P<sec>section|subsection)\*?\{{(?P<sectitle>[^}}]+)\}}"
            rf"|\\begin\{{(?P<env>{env_alt})\*?\}}(?:\[(?P<envopt>[^\]]*)\])?(?P<envbody>.*?)\\end\{{(?P=env)\*?\}}",
            re.DOTALL | re.IGNORECASE,
        )
        for idx, m in enumerate(token_pat.finditer(body), start=1):
            if m.group("sec"):
                items.append(
                    {
                        "index": idx,
                        "kind": m.group("sec").lower(),
                        "title": re.sub(r"\s+", " ", m.group("sectitle")).strip(),
                        "label": None,
                        "snippet": "",
                    }
                )
            else:
                env = m.group("env").lower()
                opt = (m.group("envopt") or "").strip()
                env_body = m.group("envbody")
                lbl_m = re.search(r"\\label\{([^}]+)\}", env_body)
                label = lbl_m.group(1).strip() if lbl_m else None
                snippet = re.sub(r"\s+", " ", env_body).strip()
                items.append(
                    {
                        "index": idx,
                        "kind": env,
                        "title": opt,
                        "label": label,
                        "snippet": snippet[:500],
                    }
                )
    else:
        for idx, line in enumerate(raw_text.splitlines(), start=1):
            s = line.strip()
            if not s:
                continue
            if s.startswith("# ") and detected_title is None:
                detected_title = s[2:].strip()
            m_hdr = re.match(r"^(#{1,3})\s+(.+)$", s)
            if m_hdr:
                items.append(
                    {
                        "index": idx,
                        "kind": "section" if len(m_hdr.group(1)) <= 2 else "subsection",
                        "title": m_hdr.group(2).strip(),
                        "label": None,
                        "snippet": "",
                    }
                )
                continue
            m_thm = re.match(
                r"^(?:\*\*)?(Definition|Lemma|Proposition|Theorem|Corollary|Claim|Conjecture)\b([^.:]*)[.:](?:\*\*)?\s*(.*)$",
                s,
                re.IGNORECASE,
            )
            if m_thm:
                items.append(
                    {
                        "index": idx,
                        "kind": m_thm.group(1).lower(),
                        "title": m_thm.group(2).strip(),
                        "label": None,
                        "snippet": m_thm.group(3).strip()[:500],
                    }
                )

    md_lines = ["# Extracted Paper Outline", ""]
    if detected_title:
        md_lines.append(f"**Title**: {detected_title}")
        md_lines.append("")
    for item in items:
        kind = item["kind"]
        title = f" ({item['title']})" if item["title"] else ""
        label = f" [`{item['label']}`]" if item["label"] else ""
        if kind in ("section", "subsection"):
            prefix = "##" if kind == "section" else "###"
            md_lines.append(f"{prefix} {item['title']}")
        else:
            md_lines.append(f"- **{kind.capitalize()}**{title}{label}: {item['snippet']}")
    outline_md = "\n".join(md_lines) + "\n"
    return detected_title, items, outline_md


def ingest_source(
    paper_id: str,
    out_source_dir: Path,
    *,
    input_path: Path | None = None,
    arxiv_id: str | None = None,
) -> IngestedPaper:
    """Ingest a paper from local path (.tex/.pdf/.md/.txt/dir) or arXiv into gitignored `.source/`."""
    if bool(input_path) == bool(arxiv_id):
        raise ValueError("Provide exactly one of `input_path` or `arxiv_id`.")

    out_source_dir.mkdir(parents=True, exist_ok=True)
    title = paper_id
    authors: list[str] = []
    verified_arxiv_id: str | None = None
    verified_version: str | None = None
    source_files: list[str] = []
    source_type = "text"
    source_ref = ""
    raw_text = ""

    if arxiv_id:
        meta = fetch_arxiv_metadata(arxiv_id)
        title = meta["title"]
        authors = meta["authors"]
        verified_arxiv_id = meta["arxiv_id"]
        verified_version = meta["arxiv_version"]
        source_ref = meta["url"]
        full_id = f"{verified_arxiv_id}{verified_version or ''}"
        raw_text, source_files, source_type = download_arxiv_source(full_id, out_source_dir)
        if verified_version:
            (out_source_dir / ".arxiv_version").write_text(verified_version + "\n", encoding="utf-8")
        is_tex = any(f.endswith(".tex") for f in source_files)
    else:
        assert input_path is not None
        src = input_path.resolve()
        if not src.exists():
            raise FileNotFoundError(f"Input source not found: {src}")
        source_ref = str(src)
        if src.is_dir():
            tex_files = sorted(src.rglob("*.tex"))
            if not tex_files:
                raise ValueError(f"No .tex files found inside directory {src}")
            for p in tex_files:
                rel = p.relative_to(src)
                dst = out_source_dir / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(p, dst)
                source_files.append(str(rel))
            main_tex = _pick_main_tex(tex_files)
            raw_text = _expand_tex_inputs(main_tex, main_tex.parent)
            source_type = "tex"
            is_tex = True
        else:
            dst = out_source_dir / src.name
            if dst.resolve() != src:
                shutil.copy2(src, dst)
            source_files = [src.name]
            suffix = src.suffix.lower()
            if suffix == ".tex":
                raw_text = _expand_tex_inputs(src, src.parent)
                source_type = "tex"
                is_tex = True
            elif suffix == ".pdf":
                raw_text = _pdf_to_text(src)
                source_type = "pdf"
                is_tex = False
            elif suffix == ".md":
                raw_text = src.read_text(encoding="utf-8", errors="replace")
                source_type = "markdown"
                is_tex = False
            else:
                raw_text = src.read_text(encoding="utf-8", errors="replace")
                source_type = "text"
                is_tex = r"\begin{document}" in raw_text or r"\begin{theorem}" in raw_text

    detected_title, outline_items, outline_md = extract_outline(raw_text, is_tex=is_tex)
    if detected_title and (not arxiv_id or title == paper_id):
        title = detected_title

    (out_source_dir / "outline.md").write_text(outline_md, encoding="utf-8")
    (out_source_dir / "extracted.txt").write_text(raw_text, encoding="utf-8")

    return IngestedPaper(
        paper_id=paper_id,
        title=title,
        authors=authors,
        source_type=source_type,
        source_ref=source_ref,
        arxiv_id=verified_arxiv_id,
        arxiv_version=verified_version,
        source_dir=out_source_dir,
        source_files=source_files,
        raw_text=raw_text,
        outline_items=outline_items,
        outline_markdown=outline_md,
    )
