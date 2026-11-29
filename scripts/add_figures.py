"""Add every captioned figure to markdown/IUTch-N.md as an image cut from the PDF.

Usage: python -I add_figures.py PROJECT_DIR N [N ...]   (needs PyMuPDF; run after finish_markdown.py)

Marker transcribes many of Mochizuki's figures as tables or LaTeX and cuts out only some as images. This
script crops each captioned figure ("Fig. X.Y: ...") from the PDF page, from below the last line of running
text above it down to the end of its caption, saves it as figures/IUTch-N/pNNN-fig-X.Y.png and links it just
before the caption in the Markdown. Marker's own images on those pages are then redundant and are removed;
its images of uncaptioned diagrams elsewhere are kept.
"""
import re
import sys
from pathlib import Path

import pymupdf

project = Path(sys.argv[1])


def dist(a, b):
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        cur = [i]
        for j, cb in enumerate(b, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (ca != cb)))
        prev = cur
    return prev[-1]


def crop_figures(n, fig_dir):
    res = []
    doc = pymupdf.open(project / "pdf" / f"IUTch-{n}.pdf")
    for i, page in enumerate(doc):
        p = i + 1
        # rows of text: lines merged by baseline
        def wide(l, t):  # one line of running text: table cells and figure labels are far narrower
            return l["bbox"][2] - l["bbox"][0] >= 300 and len(re.findall(r"\b[a-z]{2,}\b", t)) >= 5
        rows = []
        for b in page.get_text("dict")["blocks"]:
            for l in b.get("lines", []):
                t = "".join(s["text"] for s in l["spans"])
                if not t.strip():
                    continue
                y = round(l["bbox"][3])
                for r in rows:
                    if abs(r["y"] - y) <= 2:
                        r["x0"] = min(r["x0"], l["bbox"][0]); r["x1"] = max(r["x1"], l["bbox"][2])
                        r["y0"] = min(r["y0"], l["bbox"][1]); r["t"] += " " + t
                        r["wide"] = r["wide"] or wide(l, t)
                        break
                else:
                    rows.append({"y": y, "y0": l["bbox"][1], "x0": l["bbox"][0], "x1": l["bbox"][2], "t": t, "wide": wide(l, t)})
        rows.sort(key=lambda r: r["y"])
        caps = [r for r in rows if re.match(r"\s*Fig\.\s*[0-9I]+\.[0-9]+\s*:", r["t"])]
        if not caps:
            continue
        def prose(r):
            # body text, including Mochizuki's indented displayed paragraphs; figure labels and table cells are narrower
            return r["wide"]
        floor = 0
        for r in rows:  # running header
            if r["y"] < 90 and re.search(r"MOCHIZUKI|INTER-UNIVERSAL", r["t"]):
                floor = r["y"] + 2
        dr = [d["rect"] for d in page.get_drawings()]
        for cap in caps:
            f = re.match(r"\s*Fig\.\s*([0-9I]+\.[0-9]+)", cap["t"]).group(1)
            # the caption may wrap onto more lines: take rows right below it that are centred and close
            cap_y1 = cap["y"]
            for r in rows:
                if cap_y1 < r["y"] <= cap_y1 + 16 and not prose(r) and r["x0"] > 80:
                    cap_y1 = r["y"]
            above = [r for r in rows if floor < r["y"] < cap["y0"] - 1]
            pb = None  # bottom of the prose above the figure
            for k in range(len(above) - 1, -1, -1):
                if prose(above[k]):
                    pb, rest, px0 = above[k]["y"], above[k + 1:], above[k]["x0"]
                    break
            else:  # no full prose line: a paragraph carried over from the previous page may open the page
                rest, px0 = above, 72
                if above and above[0]["x0"] <= 76:
                    pb, rest = above[0]["y"], above[1:]
            if pb is not None:
                for r in rest:  # the paragraph's short last line(s) belong to the prose, not the figure
                    if r["y0"] < pb + 1:  # sub- and superscripts of the same text line
                        pb = max(pb, r["y"])
                    elif r["y0"] - pb < 12 and r["x0"] <= px0 + 15 and re.search(r"[a-z]{3,}", r["t"]):
                        pb = r["y"]
                    else:
                        break
                top = pb + 2
            else:
                top = min([r["y0"] for r in above] + [cap["y0"]]) - 4
            band = [d for d in dr if d.y0 >= top - 2 and d.y1 <= cap["y0"] + 1]
            content = [r["y0"] for r in above if r["y0"] >= top - 1] + [d.y0 for d in band]
            top = max(top, min(content + [cap["y0"]]) - 6)  # trim the white space above the figure
            x0 = min([66] + [d.x0 - 4 for d in band]); x1 = max([508] + [d.x1 + 4 for d in band])
            clip = pymupdf.Rect(x0, top, x1, cap_y1 + 4) & page.rect
            name = f"p{p:03d}-fig-{f}.png"
            page.get_pixmap(clip=clip, dpi=200).save(fig_dir / name)
            res.append({"page": p, "fig": f, "file": name, "caption": re.sub(r"\s+", " ", cap["t"]).strip()})
            floor = cap_y1 + 2
    return res


CAP = r"^[ \t>*_#]*Fig(?:ure)?\.?[ \t*_]*({label})[ \t*_]*[:.]"

for n in sys.argv[2:]:
    md_path = project / "markdown" / f"IUTch-{n}.md"
    fig_dir = project / "markdown" / "figures" / f"IUTch-{n}"
    for old in fig_dir.glob("p*-fig-*.png"):
        old.unlink()
    figs = crop_figures(n, fig_dir)
    parts = re.split(r"(<!-- page \d+ -->\n)", md_path.read_text(encoding="utf-8"))
    removed, relabelled, appended = 0, [], []
    page = 0
    for i, part in enumerate(parts):
        m = re.match(r"<!-- page (\d+) -->\n", part)
        if m:
            page = int(m.group(1))
            continue
        here = [f for f in figs if f["page"] == page]
        if not here:
            continue
        # Marker's cut-outs on this page show the same figures: drop them
        for mm in re.finditer(r"!\[[^\]]*\]\(figures/IUTch-" + n + r"/(p\d{3}-diagram-\d+\.\w+)\)\n?", part):
            (fig_dir / mm.group(1)).unlink(missing_ok=True)
            removed += 1
        part = re.sub(r"!\[[^\]]*\]\(figures/IUTch-" + n + r"/p\d{3}-diagram-\d+\.\w+\)\n?\n?", "", part)
        # OCR may misread a caption's label (e.g. "Fig. II.4" for "Fig. I1.4"): match leftover captions by label
        want = [f["fig"] for f in here]
        found = re.findall(CAP.format(label=r"[0-9Il]+\.[0-9]+"), part, re.M)
        stray = [x for x in found if x not in want]
        missing = [f for f in want if not re.search(CAP.format(label=re.escape(f)), part, re.M)]
        if len(stray) == 1 and len(missing) == 1 and dist(stray[0], missing[0]) <= 1:
            part = re.sub(CAP.format(label=re.escape(stray[0])),
                          lambda mm: mm.group(0).replace(stray[0], missing[0]), part, count=1, flags=re.M)
            relabelled.append(f"p. {page}: {stray[0]} -> {missing[0]}")
        for f in here:
            link = f"![Fig. {f['fig']} (picture of the figure from the PDF)](figures/IUTch-{n}/{f['file']})\n\n"
            mm = re.search(CAP.format(label=re.escape(f["fig"])), part, re.M)
            if mm:
                part = part[:mm.start()] + link + part[mm.start():]
            else:
                part = part.rstrip("\n") + "\n\n" + link + f"{f['caption']}\n\n"
                appended.append(f"p. {page}: Fig. {f['fig']}")
        parts[i] = part
    md_path.write_text("".join(parts), encoding="utf-8")
    print(f"IUT {n}: {len(figs)} figures cut from the PDF, {removed} Marker images replaced, "
          f"relabelled {relabelled or 'none'}, caption not found (appended at page end): {appended or 'none'}")
