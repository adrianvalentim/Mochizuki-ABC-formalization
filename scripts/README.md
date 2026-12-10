# Research scripts

## Building the IUT I–IV reference corpus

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

## Searching for a rational Step (xi) counterexample

Run the following from the repository root with Python 3.9 or later.

```sh
python3 scripts/screen_rational_triples.py --max-sum 10000
python3 scripts/screen_rational_triples.py --positive-hull --max-sum 10000
```

For each coprime positive pair $a \le b$ with $c=a+b$ up to the chosen bound, the script tests the rational Legendre parameter $a/c$. The inequalities used are symmetric in $a,b$. An auxiliary prime $\ell\ge 7$ with $8c\le\ell^3$ already satisfies the cube bound. For the remaining primes, the script factors $abc$, omits $2$ and $\ell$, then applies the radical-cube and prime-power bounds. If both are inconclusive, it tests the two-term shell inequality. If that also fails, it tries the strongest single logarithm term $1+j-p^j/\ell$ at each retained prime. That inequality involves rational multiples of logarithms of primes. After clearing denominators, the script compares a product of prime powers with one. It bounds each base-two logarithm between dyadic rationals using integer powers and bit lengths, refining until the sign is determined. A surviving pair would still need an admissible datum and the sign of its actual pilot deficit. [Cube, prime-power and shell bounds](../lean/MochizukiABC/RationalShellComparison.lean) · [Radical-cube bound](../lean/MochizukiABC/RationalLegendre.lean) · [Equality of hulls for rational $j$](../lean/MochizukiABC/LabelVolume.lean)

At $c\le 10{,}000$, the search visits 15,198,743 triples. Eighty-seven triple/prime pairs reach the full shell test and all pass in each run. The second run proves strict positivity of the signed designated hull on this range by testing the full Gaussian degree and including the archimedean contribution. It checks the individual logarithm terms for those 87 pairs, allowing index $2\ell$ at primes of odd multiplicity where doubling avoids a break of the local logarithm. This is a finite computation using Lean-proved sufficient conditions. Each conclusion about theta data is conditional on the auxiliary prime being admissible for that triple.

For Nitaj’s second example in Table II at $\ell=47$, the original test fails and the individual logarithm terms suffice. The following reproduces the two comparisons from the repository root. Lean independently verifies the improved bound on the factored triple and derives the designated comparison for any admissible datum at that prime. [Table II](https://nitaj.users.lmno.cnrs.fr/abc.html) · [Checked arithmetic and implication](../lean/MochizukiABC/RationalShellComparison.lean) · [Admissibility proof and remaining Lean witness](../RESEARCH_DIRECTIONS.md#4-exhibit-a-counterexample-to-a-stated-inequality)

```python
from scripts.screen_rational_triples import shell_sum_holds, shell_terms_hold

retained = {3: 7, 5: 15, 7: 11, 11: 2, 19: 9, 37: 2, 743: 1}
assert not shell_sum_holds(retained, 47)
assert shell_terms_hold(retained, 47)
```

For the same triple, the following exact calculation verifies the signed positivity criterion at every prime $7\le\ell<2\cdot19^3$. At larger primes, the hybrid bound applies because $19^9$ is the largest retained odd prime power of exponent greater than three in the full factorization. Together these tests prove positivity at every admissible prime for this triple. [Hybrid bound and positivity criterion](../lean/MochizukiABC/RationalShellComparison.lean)

```python
from scripts.screen_rational_triples import factorizations, shell_terms_hold

factors = {2: 5, 3: 7, 5: 15, 7: 11, 11: 2, 19: 9, 37: 2, 47: 1, 743: 1}
limit = 2 * 19**3
primes = [p for p in factorizations(limit - 1)[1] if p >= 7]
assert len(primes) == 1619
for ell in primes:
    retained = {p: v for p, v in factors.items() if p not in (2, ell)}
    assert shell_terms_hold(retained, ell, positive_hull=True)
assert max(p**v for p, v in factors.items() if p != 2 and v > 3) == 19**9
```

### Screening all ten abc–Szpiro examples

Run the following from the repository root.

```sh
python3 scripts/screen_nitaj_szpiro.py
```

The script checks the Table II factorizations, the sums and coprimality. At each prime $7\le\ell<101$, it first tests strict positivity with the index $\ell$. Seven further pairs pass with $2\ell$ at the eligible places. At row 4 and 13 the order at 3 excludes the standard marking. For $\ell\ge101$ it tests the inequality below, where $S$ denotes the retained prime factors and $v_p$ their multiplicities. It runs once for each prime factor at least 101 that could be omitted, and once with all odd factors retained.

$$
\sum_{p\in S} v_p \log p \;\le\; 3\sum_{p\in S}\left(1+j_p-\frac{p^{j_p}}{101}\right)\log p .
$$

Increasing the auxiliary prime improves the lower bound term by term for this choice of $j_p$. The successful comparisons give a positive signed hull for every admissible prime of the standard construction on every row. The full table computation uses Python integer arithmetic. Row 4 at 29 and row 9 at 37 also have self-contained Lean proofs. [Source table](https://nitaj.users.lmno.cnrs.fr/abc.html) · [Local estimates and tail theorem](../lean/MochizukiABC/RationalSquareShell.lean) · [Individual Lean proofs](../lean/MochizukiABC/SzpiroBenchmarks.lean)

For arbitrary markings the script evaluates the expression on $T$, the odd prime factors away from $\ell$ whose multiplicity is prime to $\ell$. Some primes of $T$ can be unmarked. Lean bounds the marked Tate cost by the sum on $T$ and proves that every prime in $T$ still contributes to the global shell. Every exponent in Table II is below 101, so $T=S$ for the tail check. The successful tests give strict positivity before (Ind2) and recovery of the marked mean for every permitted marking on the fixed stabilizing curve and field. The row 4 proof at 13 bounds the marked Tate cost using $T=\{5,19,29,37,43,101,149,911\}$. Its field-independent certificate also counts shell contributions at 3 and 13. [Comparison and tail theorem](../lean/MochizukiABC/MarkedLegendre.lean) · [Row 4 proof](../lean/MochizukiABC/SzpiroBenchmarks.lean)

The field-independent test runs at each prime from 5 through 97. At every odd factor of $N=ab(a+b)$ it uses $d=3\ell/\gcd(3\ell,v_p(N))$ and the exponent maximizing $1+j-p^j/d$. The cost still includes only the eligible primes. At every eligible prime $d\ge\ell$, so the very same floor-101 tests certify the full tail on arbitrary fields. Every passing row therefore has positive margin before (Ind2) and admits a modeled input recovering the mean for every admissible datum with that rational invariant. [All-field shell and floor bounds](../lean/MochizukiABC/RationalTorsionShell.lean) · [Individual all-field certificate](../lean/MochizukiABC/SzpiroBenchmarks.lean)
