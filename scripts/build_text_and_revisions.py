"""Build the exact text-layer copies and the combined revision history.

Usage: python -I build_text_and_revisions.py PDF_DIR REV_RAW_DIR OUT_DIR
"""
import re
import sys
from pathlib import Path

import pymupdf

pdf_dir, rev_dir, out = map(Path, sys.argv[1:4])
BASE = "https://www.kurims.kyoto-u.ac.jp/~motizuki/"
TITLES = {
    "I": "Inter-universal Teichmüller Theory I: Construction of Hodge Theaters",
    "II": "Inter-universal Teichmüller Theory II: Hodge-Arakelov-theoretic Evaluation",
    "III": "Inter-universal Teichmüller Theory III: Canonical Splittings of the Log-theta-lattice",
    "IV": "Inter-universal Teichmüller Theory IV: Log-volume Computations and Set-theoretic Foundations",
}

# 1) Exact text layer, one file per paper, with page markers.
(out / "text").mkdir(parents=True, exist_ok=True)
for n, title in TITLES.items():
    pdf = pdf_dir / f"IUTch-{n}.pdf"
    doc = pymupdf.open(pdf)
    parts = [
        f"{title}\nShinichi Mochizuki\n"
        f"Exact text layer of {pdf.name} ({doc.page_count} pages), extracted with PyMuPDF.\n"
        "Every character is the author's, but sub/superscripts, fractions and diagrams are flattened.\n"
        "Use ../markdown/ for readable math; use this file to check exact wording.\n"
    ]
    for i, page in enumerate(doc, start=1):
        parts.append(f"\n===== page {i} =====\n")
        parts.append(page.get_text("text").rstrip() + "\n")
    (out / "text" / f"IUTch-{n}.txt").write_text("".join(parts), encoding="utf-8")
    print(f"text: IUTch-{n}.txt  {doc.page_count} pages")

# 2) Revision history, newest first, decoded from Shift_JIS.
WHICH = {"i": "I", "1": "I", "ii": "II", "2": "II", "iii": "III", "3": "III", "iv": "IV", "4": "IV"}
entries = []
for f in sorted(rev_dir.glob("*-iu-teich*-revisions.txt"), reverse=True):
    m = re.match(r"(\d{4}-\d{2}-\d{2})-iu-teich(?:-([0-9iv-]+))?-revisions\.txt$", f.name)
    date, suffix = m.group(1), m.group(2)
    if suffix:
        papers = "IUT " + ", ".join(WHICH[p] for p in suffix.split("-"))
    else:
        papers = "IUT " + ", ".join(
            n for n in TITLES if re.search(rf"Inter-universal Teichmuller Theory {n}\s*\n-+", f.read_bytes().decode("cp932", "replace"))
        ) or "several papers"
    body = f.read_bytes().decode("cp932", errors="replace").replace("\r\n", "\n")
    body = body.replace("　", "  ").replace("・", "- ").strip()
    entries.append(f"## {date} ({papers})\n\nSource: <{BASE}{f.name}>\n\n```text\n{body}\n```\n")

header = (
    "# Revision history of the IUT papers (2012–2020)\n\n"
    "Mochizuki's own lists of revisions to Inter-universal Teichmüller Theory I–IV, as posted on his RIMS\n"
    "website and linked from his news page. Newest first. Each entry is his text unchanged (converted from\n"
    "Shift_JIS to UTF-8, with Japanese bullets shown as '-'). The last revisions are 2020-04-22 (IV),\n"
    "2020-05-18 (I, III) and 2020-12-23 (II), which are the versions saved in ../pdf/.\n\n"
    f"{len(entries)} revision notes.\n\n"
)
(out / "revisions.md").write_text(header + "\n".join(entries), encoding="utf-8")
print(f"revisions.md: {len(entries)} entries")
