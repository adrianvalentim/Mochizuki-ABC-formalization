"""Compare the OCR Markdown with the exact text layer, page by page, to find dropped or garbled pages.

Usage: python -I check_pages.py PROJECT_DIR N [N ...]

Per page: word recall (share of the text layer's ordinary words, 4+ letters, found in the Markdown page),
repeated-line loops (a sign of OCR hallucination), and citation keys whose counts differ from the PDF.
"""
import re
import sys
from collections import Counter
from pathlib import Path

project = Path(sys.argv[1])
LIG = {"ﬁ": "fi", "ﬀ": "ff", "ﬂ": "fl", "ﬃ": "ffi", "ﬄ": "ffl"}


def words(s):
    for a, b in LIG.items():
        s = s.replace(a, b)
    s = re.sub(r"(\w)-\n(\w)", r"\1\2", s)  # join words hyphenated at line ends
    s = re.sub(r"\\[A-Za-z]+", " ", s)  # drop LaTeX commands
    return re.findall(r"(?<![A-Za-z])[a-z][a-z]{3,}(?![A-Za-z])", s)  # lowercase prose words only


for n in sys.argv[2:]:
    md = (project / "markdown" / f"IUTch-{n}.md").read_text(encoding="utf-8")
    tx = (project / "text" / f"IUTch-{n}.txt").read_text(encoding="utf-8")
    md_pages = dict((int(k), v) for k, v in re.findall(r"<!-- page (\d+) -->\n(.*?)(?=<!-- page \d+ -->|\Z)", md, re.S))
    tx_pages = dict((int(k), v) for k, v in re.findall(r"===== page (\d+) =====\n(.*?)(?=\n===== page \d+ =====|\Z)", tx, re.S))
    flagged, recalls, cite_bad = [], [], []
    for p, t in sorted(tx_pages.items()):
        m = md_pages.get(p, "")
        tw, mw = Counter(words(t)), Counter(words(m))
        total = sum(tw.values()) or 1
        recall = sum(min(c, mw[w]) for w, c in tw.items()) / total
        recalls.append(recall)
        lines = [l.strip() for l in m.splitlines() if len(l.strip()) > 20]
        loops = [l[:60] for l, c in Counter(lines).items() if c >= 4]
        if recall < 0.95 or loops:
            missing = sorted(((w, c - mw[w]) for w, c in tw.items() if c > mw[w]), key=lambda x: -x[1])[:6]
            flagged.append((p, round(recall, 3), missing, loops[:1]))
        ct = Counter(re.findall(r"\[([A-Z][A-Za-z0-9]+)\]", re.sub(r"\s+", "", re.sub(r"-\n", "", t))))
        cm = Counter(re.findall(r"\[([A-Z][A-Za-z0-9]+)\]", re.sub(r"\s+", "", m)))
        diff = {k: cm[k] - ct[k] for k in set(ct) | set(cm) if cm[k] != ct[k] and (ct[k] or k.startswith(("IUT", "Abs")))}
        if diff:
            cite_bad.append((p, diff))
    print(f"IUT {n}: {len(tx_pages)} pages, word recall mean {sum(recalls) / len(recalls):.3f}, "
          f"min {min(recalls):.3f}; pages under 0.95 or looping: {len(flagged)}; pages with citation count differences: {len(cite_bad)}")
    for f in flagged:
        print("   page", *f)
    for c in cite_bad[:15]:
        print("   cites p.", *c)
