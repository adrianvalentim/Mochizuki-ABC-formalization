"""Repair OCR-misspelled citation keys (e.g. [IUtTchIII] -> [IUTchIII]) in markdown/IUTch-N.md.

Usage: python -I fix_citations.py PROJECT_DIR N [N ...]

Every repair is checked against the same page of the exact text layer (text/IUTch-N.txt):

- A bracketed token that is not a bibliography key becomes the nearest key when exactly one key that the PDF
  page cites more often than the Markdown page does is nearest to it (edit distance at most 2, less for short
  tokens).
- The same rule closes keys whose bracket the OCR dropped ("[IUtTchI, Definition" -> "[IUTchI], Definition").
- A valid but wrong key (e.g. [IUTchI] where the PDF has [IUTchIII]) is swapped for the PDF's key when the
  page's keys line up one to one with the PDF's.

A fix can settle another token's ambiguity, so each page is repaired until nothing changes. Anything else is
left as it is and reported.
"""
import re
import sys
from collections import Counter
from pathlib import Path

project = Path(sys.argv[1])


def dist(a, b):
    prev = list(range(len(b) + 1))
    for i, ca in enumerate(a, 1):
        cur = [i]
        for j, cb in enumerate(b, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (ca != cb)))
        prev = cur
    return prev[-1]


def tolerance(tok):
    return 2 if len(tok) >= 5 else 1 if len(tok) == 4 else 0


def pdf_keys(text_page):
    """Citation keys of a text-layer page, in order (keys hyphenated across lines are joined)."""
    flat = re.sub(r"\s+", "", re.sub(r"-\n", "", text_page))
    return [k for k in re.findall(r"\[([A-Za-z0-9]+)\]", flat) if k in keys]


keys = {"IUTchI", "IUTchII", "IUTchIII", "IUTchIV"}
for n in ("I", "II", "III", "IV"):
    t = (project / "text" / f"IUTch-{n}.txt").read_text(encoding="utf-8")
    keys |= set(re.findall(r"^\[([A-Za-z0-9]+)\]", t[t.rfind("Bibliography"):], re.M))


def repair(part, text_page, page, fixed):
    unresolved = Counter()
    tx_seq = pdf_keys(text_page)
    # How many times each key is cited on this page of the PDF, minus the correct citations already in the
    # Markdown page: the misread tokens must account for the difference.
    deficit = Counter(tx_seq) - Counter(k for k in re.findall(r"\[([A-Za-z0-9]+)\]", part) if k in keys)

    def nearest(tok):
        near = {k: d for k in keys if (d := dist(k.lower(), tok.lower())) <= tolerance(tok)}
        owed = {k: d for k, d in near.items() if deficit[k] > 0}
        best = [k for k, d in owed.items() if d == min(owed.values())] if owed else []
        return near, (best[0] if len(best) == 1 else None)

    def closed(mm):
        tok = mm.group(1)
        if tok in keys:
            return mm.group(0)
        if tok.replace("-", "") in keys:  # a key hyphenated across lines in the PDF, e.g. [HA-SurI]
            k = tok.replace("-", "")
            deficit[k] -= 1
            fixed[f"{tok} -> {k}"] += 1
            return f"[{k}]"
        near, k = nearest(tok)
        if k:
            deficit[k] -= 1
            fixed[f"{tok} -> {k}"] += 1
            return f"[{k}]"
        if near:
            unresolved[f"{tok} (p. {page}; near {sorted(near)})"] += 1
        return mm.group(0)  # otherwise an ordinary bracketed word, e.g. [small]

    def unclosed(mm):
        tok = mm.group(1)
        near, k = nearest(tok)
        if not k:
            return mm.group(0)
        deficit[k] -= 1
        fixed[f"[{tok}, -> [{k}], (unclosed)"] += 1
        return f"[{k}],"

    part = re.sub(r"\[([A-Za-z][A-Za-z0-9-]{1,13})\]", closed, part)
    part = re.sub(r"\[([A-Za-z][A-Za-z0-9]{1,12}),(?=\s)", unclosed, part)

    # Valid but wrong keys: when the page cites as many keys as the PDF page, take the PDF's key at each
    # position where the Markdown has a key too many and the PDF's key is one too few.
    spans = [mm for mm in re.finditer(r"\[([A-Za-z0-9]+)\]", part) if mm.group(1) in keys]
    if len(spans) == len(tx_seq):
        surplus = Counter(mm.group(1) for mm in spans) - Counter(tx_seq)
        short = Counter(tx_seq) - Counter(mm.group(1) for mm in spans)
        out, last = [], 0
        for mm, want in zip(spans, tx_seq):
            got = mm.group(1)
            if got != want and surplus[got] > 0 and short[want] > 0 and dist(got.lower(), want.lower()) <= 3:
                surplus[got] -= 1
                short[want] -= 1
                fixed[f"{got} -> {want} (swap)"] += 1
                out.append(part[last:mm.start()] + f"[{want}]")
                last = mm.end()
        part = "".join(out) + part[last:]
    return part, unresolved


for n in sys.argv[2:]:
    md_path = project / "markdown" / f"IUTch-{n}.md"
    md = md_path.read_text(encoding="utf-8")
    tx = (project / "text" / f"IUTch-{n}.txt").read_text(encoding="utf-8")
    tx_pages = dict((int(k), v) for k, v in re.findall(r"===== page (\d+) =====\n(.*?)(?=\n===== page \d+ =====|\Z)", tx, re.S))
    parts = re.split(r"(<!-- page \d+ -->\n)", md)
    fixed, unresolved = Counter(), Counter()
    page = 0
    for i, part in enumerate(parts):
        m = re.match(r"<!-- page (\d+) -->\n", part)
        if m:
            page = int(m.group(1))
            continue
        for _ in range(4):
            before = sum(fixed.values())
            part, left = repair(part, tx_pages.get(page, ""), page, fixed)
            if sum(fixed.values()) == before:
                break
        unresolved.update(left)
        parts[i] = part
    md_path.write_text("".join(parts), encoding="utf-8")
    print(f"IUT {n}: fixed {sum(fixed.values())}: {dict(fixed)}")
    if unresolved:
        print(f"   unresolved: {dict(unresolved)}")
