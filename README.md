# Mochizuki's claimed proof of the abc conjecture (Inter-universal Teichmüller Theory I–IV)

This repository holds the full text of Shinichi Mochizuki's four papers on **Inter-universal Teichmüller
Theory** (IUT). These papers are his claimed proof of the abc conjecture. The versions here are the latest
ones on his RIMS website, retrieved on 2026-11-25. He has not revised the four papers since December 2020.

## Lean formalization

The Lean project derives classical abc for coprime positive integers from a precisely stated
variant of IUT III, Corollary 3.12. Establishing that variant for every initial Θ-datum remains
open. A weaker sufficient condition asks for one auxiliary prime per sufficiently high
Legendre point with normalized pilot deficit sublinear in the point height. Lean proves
that this condition is equivalent to the bounded-degree tripod height inequality on
compactly bounded sets. The proof accounts for the normalized discriminant and conductor
of the field of the Legendre parameter. Lean proves exact comparison on an unbounded family of rational points with
prime denominator. More generally, in any fixed compact set and degree range,
a sufficiently high point admits exact comparison at each selected prime $\ell$
for which the Weil height exceeds the log-different plus log-conductor by at most
$h/(6\ell)$, where $h$ is the Legendre height. The uniform height inequality remains open.
The project also checks how independently written formalizations of the pilot inequality,
the arithmetic target and the explicit estimates agree. [Build instructions and theorem map](lean/README.md)
· [Survey of formalization attempts](lean/SOURCES.md)

See [Two research directions for IUT III, Corollary 3.12](RESEARCH_DIRECTIONS.md) for what would establish the published inference and what new arithmetic estimate would suffice for $abc$.

## Which file to read

| Folder | What it is | Use it for |
|---|---|---|
| `markdown/` | Markdown with LaTeX math, one file per paper, with a `<!-- page N -->` marker before each PDF page. Each of the 81 captioned figures (Hodge theaters, the log-theta-lattice, the comparison tables and others) is an image cut from the PDF, in `markdown/figures/`, linked just above its caption. Most of them are also transcribed above the image as a Markdown table or a LaTeX array. | **Reading by an AI or a person.** Formulas are in LaTeX, and headings and theorem labels are kept. |
| `text/` | The PDFs' exact text layer, one file per paper, with `===== page N =====` markers | **Checking exact wording.** Every character is Mochizuki's, but subscripts, fractions and diagrams are flattened. |
| `pdf/` | The original PDFs from his website | **The authoritative text.** Check here whenever the other two disagree. |
| `revisions.md` | All 101 of Mochizuki's revision notes for these papers (2012–2020), newest first | Seeing what changed between versions. |

The Markdown was produced by OCR, not by Mochizuki, so it can be wrong. In tests it was accurate on ordinary
prose and formulas but sometimes misread rare symbols. For example, $\mathfrak{q}^{\forall}$ came out as
$\mathfrak{q}^{\vee}$, and the $\nmid$ in $\mathfrak{q}^{\nmid 2}$ came out as $\uparrow$. It also silently
fixed a typo ("neceesary"). Before relying on a symbol, check it against `text/` or the PDF.

## The papers

| # | Title | Pages | Latest version | Published |
|---|---|---|---|---|
| I | Inter-universal Teichmüller Theory I: Construction of Hodge Theaters | 186 | 2020-05-18 | Publ. RIMS 57 (2021), 3–207 |
| II | Inter-universal Teichmüller Theory II: Hodge-Arakelov-theoretic Evaluation | 174 | 2020-12-23 | Publ. RIMS 57 (2021), 209–401 |
| III | Inter-universal Teichmüller Theory III: Canonical Splittings of the Log-theta-lattice | 199 | 2020-05-18 | Publ. RIMS 57 (2021), 403–626 |
| IV | Inter-universal Teichmüller Theory IV: Log-volume Computations and Set-theoretic Foundations | 87 | 2020-04-22 | Publ. RIMS 57 (2021), 627–723 |

- Sources: `https://www.kurims.kyoto-u.ac.jp/~motizuki/Inter-universal%20Teichmuller%20Theory%20{I,II,III,IV}.pdf`,
  linked from his [papers page](https://www.kurims.kyoto-u.ac.jp/~motizuki/papers-english.html).
- The "latest version" dates come from that page and his [news page](https://www.kurims.kyoto-u.ac.jp/~motizuki/news-english.html).
  They match the PDFs' own metadata ("TeX output 2020.05.18", "2020.12.23", "2020.04.22"). The last change to
  II (2020-12-23) only undid a small edit from 2020-12-12, so the four papers have been unchanged in
  substance since May 2020.
- The website versions are the author's own latest versions. They may differ slightly from the typeset
  journal versions in PRIMS. The page ranges above come from Mochizuki's
  [list of papers](https://www.kurims.kyoto-u.ac.jp/~motizuki/list-of-papers.pdf).

## Where the abc conjecture appears

- **IUT IV, Introduction, Theorem A (p. 3)** states the main Diophantine inequality, which is Vojta's
  conjecture for hyperbolic curves. The text says that the abc conjecture and the Szpiro conjecture follow
  as special cases.
- **IUT IV, §2 "Diophantine Inequalities" (pp. 40–66)** derives it. In Mochizuki's words, §2 combines
  "Theorem 1.10 with the theory of [GenEll] to give a proof of the ABC Conjecture". Corollary 2.2 builds
  the initial Θ-data. Corollary 2.3 (pp. 54–55) is Theorem A, and its proof reduces to [GenEll], Theorem 2.1.
- **IUT IV, Theorem 1.10** is the log-volume estimate that feeds §2. It rests on **IUT III, Corollary 3.12**
  (the main inequality of the theory, also Theorem B in IUT III's introduction). IUT I and II build the
  objects and algorithms that III uses.

## Status: the proof is disputed

The papers were first posted on 2012-08-30 and published in PRIMS in 2021. The proof is not generally
accepted. In March 2018 Peter Scholze and Jakob Stix discussed it with Mochizuki and Yuichiro Hoshi at RIMS.
In their reports (May and August 2018), Scholze and Stix concluded that the argument behind Corollary 3.12
of IUT III does not work. Mochizuki rejects their objection. His
[March 2018 discussions page](https://www.kurims.kyoto-u.ac.jp/~motizuki/IUTch-discussions-2018-03.html)
has both sides' documents: his report, the two reports by "the other participants", and his replies.

Mochizuki's later writing explains and defends the theory but does not change the four papers. All of it
is linked from his [papers](https://www.kurims.kyoto-u.ac.jp/~motizuki/papers-english.html) and
[news](https://www.kurims.kyoto-u.ac.jp/~motizuki/news-english.html) pages:

- *Explicit Estimates in Inter-universal Teichmüller Theory* (with Fesenko, Hoshi, Minamide and Porowski),
  Kodai Math. J. 45 (2022), 175–236. It gives explicit numerical forms of the inequalities.
- *On the Essential Logical Structure of Inter-universal Teichmüller Theory in Terms of Logical AND/OR
  Relations*, revised 2024-03-24. It is his account of the proof's logic.
- A report on "a certain series of preprints" (2024-03) and a report on the current situation around IUT
  (2025-10, typo fixes on 2025-10-28).
- Slides "Formalization of IUT" from the Workshop on AI and Theorem Provers in Mathematics, posted 2026-04-08.

## What the papers depend on

IUT relies heavily on Mochizuki's earlier papers. The ones cited most, as listed in the bibliographies of
IUT I and IV, are:

- [GenEll] *Arithmetic Elliptic Curves in General Position*, used in the final step to abc
- [EtTh] *The Étale Theta Function and its Frobenioid-theoretic Manifestations*
- [FrdI] and [FrdII] *The Geometry of Frobenioids I* and *II*
- [AbsTopI], [AbsTopII] and [AbsTopIII] *Topics in Absolute Anabelian Geometry I–III*
- [SemiAnbd] *Semi-graphs of Anabelioids*
- [CombGC] *A Combinatorial Version of the Grothendieck Conjecture*

All of these are on the same papers page. They are **not** included here.

## How this folder was made

- PDFs: downloaded unchanged from the URLs above.
- `markdown/`: [Marker](https://github.com/datalab-to/marker) 2.2.0 in `accurate` mode. Every page was
  read by the Surya OCR 2.5 vision model, run locally through llama.cpp b12751, which took about 13 s a page
  (2¼ hours for all 646 pages on a Mac). Page separators were then turned into `<!-- page N -->` comments.
- Figures: Marker transcribed most figures as tables or LaTeX and cut out only some as images. So every
  captioned figure ("Fig. X.Y: …") was also cut from the PDF itself at 200 dpi: the area from below the
  last line of running text above it down to the end of its caption (`pNNN-fig-X.Y.png`). The crops'
  edges were checked by eye. Marker's images of the same figures were dropped, and its 9 images of uncaptioned
  diagrams (`pNNN-diagram-N.jpeg`) were kept. One caption the OCR misread ("Fig. II.4" for Fig. I1.4) was
  corrected.
- Citations: 455 citation keys the OCR misspelled (e.g. `[IUtTchIII]`), split (`[HA-SurI]`), left
  unclosed (`[IUtTchI, Definition 6.13`) or swapped (e.g. `[IUTchI]` for `[IUTchIII]`) were corrected
  against the exact text of the same page. A key was changed only when the PDF page settled which key it had
  to be.
- Checking: each Markdown page was compared with the exact text of the same PDF page.
  - On average 98–99% of each page's ordinary words appear in its Markdown page. The 23 pages below 95%
    are bibliography pages (accented names), pages whose figures hold the missing words as images, and pages
    whose formulas the comparison cannot match (`log_k` in the PDF's text is `\log_k` in LaTeX).
  - Citation counts now match the PDF on every page but three: IUT I p. 27 has two citations inside a LaTeX
    display, IUT III p. 114 has the bracketed term [LGP-Gaussian], and IUT IV p. 55 has the notation [EL].
  - No page has an OCR loop. IUT III p. 45 repeats lines, but those are the two log-theta-lattice
    diagrams, which really do repeat.
- `text/`: PyMuPDF `page.get_text("text")`, page by page.
- `revisions.md`: the 101 `*-iu-teich*-revisions.txt` files linked from his news page, converted from
  Shift_JIS to UTF-8.

The scripts are in `scripts/`. They need `marker-pdf==2.2.0` and PyMuPDF, plus llama.cpp's `llama-server`
for the OCR model. To rebuild the Markdown from the PDFs, run these from this folder:

```zsh
MARKER=…/marker_single LLAMA_CPP_BINARY=…/llama-server scripts/convert.sh MARKER_OUT   # the OCR
python -I scripts/finish_markdown.py MARKER_OUT . I II III IV   # page markers, Marker's images, header
python -I scripts/add_figures.py . I II III IV                  # figures cut from the PDFs
python -I scripts/fix_citations.py . I II III IV                # citation keys checked against text/
python -I scripts/check_pages.py . I II III IV                  # the page-by-page comparison
```

`scripts/build_text_and_revisions.py` built `text/` and `revisions.md`.
