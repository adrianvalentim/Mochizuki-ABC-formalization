# Building the IUT I–IV reference corpus

These scripts generate the machine-readable reference copies of Shinichi Mochizuki's four papers on
Inter-universal Teichmüller Theory (`markdown/`, `text/`, and `revisions.md`) from the original PDFs
in `../pdf/`.

## Provenance of each folder

- **`../pdf/`**: Downloaded unchanged from Mochizuki's RIMS website
  (`https://www.kurims.kyoto-u.ac.jp/~motizuki/Inter-universal%20Teichmuller%20Theory%20{I,II,III,IV}.pdf`),
  retrieved on 2026-11-25.
- **`../markdown/`**: Produced with [Marker](https://github.com/datalab-to/marker) 2.2.0 in
  `accurate` mode. Every page was read by the Surya OCR 2.5 vision model, run locally through
  `llama.cpp` b12751 (~13 s per page, ~2¼ hours for all 646 pages on a Mac). Page separators were
  converted to `<!-- page N -->` comments.
- **Figures (`../markdown/figures/`)**: Marker transcribed most figures as tables or LaTeX and cut
  out only some as images. Every captioned figure (`Fig. X.Y: …`) was therefore also cropped
  directly from the PDF at 200 dpi (from below the last line of running text above it down to the
  end of its caption, saved as `pNNN-fig-X.Y.png`), with crop edges checked by eye. Marker's own
  images of those same figures were dropped, while its 9 images of uncaptioned diagrams
  (`pNNN-diagram-N.jpeg`) were kept. One OCR-misread caption (`Fig. II.4` for `Fig. I1.4`) was
  corrected.
- **Citation repair**: 455 citation keys misspelled by OCR (e.g., `[IUtTchIII]`), split
  (`[HA-SurI]`), left unclosed (`[IUtTchI, Definition 6.13`), or swapped (e.g., `[IUTchI]` for
  `[IUTchIII]`) were corrected against the exact PDF text layer of the same page. A key was changed
  only when the PDF page settled which key it had to be.
- **Page-by-page checking**: Each Markdown page was compared against the exact text layer of the
  same PDF page:
  - On average 98–99% of each page's ordinary words appear in its Markdown page. The 23 pages below
    95% are bibliography pages (accented names), pages whose figures hold the missing words as
    images, and pages whose formulas the text comparison cannot match (`log_k` in the PDF's text is
    `\log_k` in LaTeX).
  - Citation counts match the PDF on every page except three: IUT I p. 27 (two citations inside a
    LaTeX display), IUT III p. 114 (the bracketed term `[LGP-Gaussian]`), and IUT IV p. 55 (the
    notation `[EL]`).
  - No page has an OCR loop. IUT III p. 45 repeats lines, which reflects the two log-theta-lattice
    diagrams on that page.
- **`../text/`**: Extracted page by page with PyMuPDF (`page.get_text("text")`), delimited by
  `===== page N =====` markers.
- **`../revisions.md`**: All 101 `*-iu-teich*-revisions.txt` files linked from Mochizuki's news
  page (2012–2020, newest first), converted from Shift_JIS to UTF-8.

### OCR caveats

The Markdown was produced by OCR, not by Mochizuki, so rare symbols can still be misread. For
example, $\mathfrak{q}^{\forall}$ came out as $\mathfrak{q}^{\vee}$, and the $\nmid$ in
$\mathfrak{q}^{\nmid 2}$ came out as $\uparrow$; a typo (`neceesary`) was also silently fixed.
Before relying on an exact symbol or wording, check `../text/` or `../pdf/`.

## Reproducing the conversion

The scripts require `marker-pdf==2.2.0`, PyMuPDF, and `llama.cpp`'s `llama-server` for the OCR
model. Run from the repository root:

```sh
MARKER=…/marker_single LLAMA_CPP_BINARY=…/llama-server scripts/convert.sh MARKER_OUT   # OCR
python -I scripts/finish_markdown.py MARKER_OUT . I II III IV   # page markers, Marker's images, header
python -I scripts/add_figures.py . I II III IV                  # figures cropped from the PDFs
python -I scripts/fix_citations.py . I II III IV                # citation keys checked against text/
python -I scripts/check_pages.py . I II III IV                  # page-by-page comparison
```

`scripts/build_text_and_revisions.py` generated `text/` and `revisions.md`.
