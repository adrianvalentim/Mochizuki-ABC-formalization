"""Turn Marker's paginated output into the final markdown/IUTch-N.md files.

Usage: python -I finish_markdown.py MARKER_OUT_DIR PROJECT_DIR N [N ...]

Marker writes "{k}" followed by 48 dashes before page k (0-based). Each becomes "<!-- page k+1 -->",
which matches the PDF's page numbers and the "===== page N =====" markers in text/.
"""
import re
import shutil
import sys
from pathlib import Path

marker_out, project = Path(sys.argv[1]), Path(sys.argv[2])
TITLES = {
    "I": "Inter-universal Teichmüller Theory I: Construction of Hodge Theaters",
    "II": "Inter-universal Teichmüller Theory II: Hodge-Arakelov-theoretic Evaluation",
    "III": "Inter-universal Teichmüller Theory III: Canonical Splittings of the Log-theta-lattice",
    "IV": "Inter-universal Teichmüller Theory IV: Log-volume Computations and Set-theoretic Foundations",
}
VERSION = {"I": "2020-05-18", "II": "2020-12-23", "III": "2020-05-18", "IV": "2020-04-22"}
PAGES = {"I": 186, "II": 174, "III": 199, "IV": 87}

(project / "markdown").mkdir(exist_ok=True)
for n in sys.argv[3:]:
    src = marker_out / f"IUTch-{n}" / f"IUTch-{n}.md"
    md = src.read_text(encoding="utf-8")
    md, count = re.subn(r"^\{(\d+)\}-{48}\s*$", lambda m: f"<!-- page {int(m.group(1)) + 1} -->", md, flags=re.M)

    # Figures: Marker saves "_page_{k}_{Type}_{i}.jpeg" (k 0-based) next to the .md. Copy them to
    # markdown/figures/IUTch-N/p{page:03d}-{type}-{i}.jpeg and point the image links there.
    fig_dir = project / "markdown" / "figures" / f"IUTch-{n}"
    shutil.rmtree(fig_dir, ignore_errors=True)
    fig_dir.mkdir(parents=True)
    renamed = {}
    for img in sorted(src.parent.glob("_page_*")):
        m = re.match(r"_page_(\d+)_([A-Za-z]+)_(\d+)\.(\w+)$", img.name)
        new = f"p{int(m.group(1)) + 1:03d}-{m.group(2).lower()}-{m.group(3)}.{m.group(4)}"
        (fig_dir / new).write_bytes(img.read_bytes())
        renamed[img.name] = new

    def link(m):
        new = renamed[m.group(1)]
        return f"![Figure on page {int(new[1:4])}](figures/IUTch-{n}/{new})"

    md, figs = re.subn(r"!\[[^\]]*\]\((_page_[^)]+)\)", link, md)
    seen = [int(x) for x in re.findall(r"<!-- page (\d+) -->", md)]
    missing = sorted(set(range(1, PAGES[n] + 1)) - set(seen))
    header = (
        f"<!--\n{TITLES[n]}\nShinichi Mochizuki. Version of {VERSION[n]} from "
        f"https://www.kurims.kyoto-u.ac.jp/~motizuki/papers-english.html\n"
        "Converted from ../pdf/IUTch-" + n + ".pdf by OCR (Marker 2.2.0, accurate mode, Surya OCR 2.5).\n"
        "Formulas are LaTeX. OCR can misread rare symbols: check exact wording in ../text/ or the PDF.\n"
        "A \"page N\" comment marks the start of page N of the PDF. Figures are images in figures/IUTch-" + n + "/: every\n"
        "captioned figure is cut from the PDF (pNNN-fig-X.Y.png); many are also transcribed above it as a table or LaTeX.\n-->\n\n"
    )
    out = project / "markdown" / f"IUTch-{n}.md"
    out.write_text(header + md.lstrip(), encoding="utf-8")
    print(f"IUTch-{n}.md: {count} page markers, {figs} figure links ({len(renamed)} images), "
          f"{len(md):,} chars, missing pages: {missing or 'none'}")
