# Lean 4 Formalization of Mochizuki's IUT Proof of the *abc* Conjecture

This repository is an ongoing attempt to formalize Shinichi Mochizuki's Inter-universal Teichmüller
Theory (IUT) proof of the *abc* conjecture in Lean 4 as completely as possible. It unifies the
strongest existing Lean formalizations from across the community into one audited codebase, extends
them with our own formalization work attacking the remaining gap, and keeps local copies of
Mochizuki's four papers right next to the code for reference.

**Current status.** The repository contains about 278,000 lines of Lean source. Its two builds
audit **1,156 declarations** and verify that each uses only a subset of Lean's standard classical
axioms (`propext`, `Classical.choice`, `Quot.sound`). Lean verifies the conditional reduction
to classical *abc*. In a fixed arithmetic realization, the marked prime-strip and the
input packet give the same divisor at every place when the input line occupies the chosen base slot.
Obtaining the input pilot’s signed log-volume from a permitted theta output in Step (xi) of IUT III,
Corollary 3.12, remains open. [Input calculation and output question](RESEARCH_DIRECTIONS.md#what-the-prime-strip-isomorphism-preserves)

**A problem before Step (xi).** [Gaussian localization at 43 and 59](GAUSSIAN_LOCALIZATION.md)
tests the compatibility asserted in IUT II, Remark 4.8.1(iii), and IUT III, Proposition 3.7(v).
The strip map and the realified fractional ideals require different ratios between the same two
marked generators. A single global change of scale cannot reconcile them. Matching just the total
class forces an [irrational scale](GAUSSIAN_LOCALIZATION.md#what-matching-the-total-class-costs)
that loses the local fractional ideals. Even [two global classes](GAUSSIAN_LOCALIZATION.md#two-collections-of-ideals)
give a contradiction when the algorithm takes arbitrary monoid elements. The note explains
the reading of the paper's maps, the resulting gap and the scope of the Lean check.
The designated numerical comparison holds for this example.

[The local-global test](HULL_GLUING.md) shows why the local maps to a hull in
IUT III, Remark 3.9.5(ix), need a global compatibility condition. The three listed pieces
of data allow arbitrary global degree. Lean verifies that requiring a lift in the component
of the distinguished hull recovers exactly the designated comparison after realification.

**Local tests of the passage to IUT IV.** At a split prime with one marked place, the
Step (v) upper bound fails if the union includes the label permutations in a fixed packet.
The designated-position bound survives. [Split-prime example](MIXED_PRIME_STEP_V.md)
A [fixed-label example](FIXED_LABEL_STEP_V.md) tests a different intermediate estimate
using actual logarithms at 7. Its application depends on which transported samples
the paper includes in the theta output.

> This project does **not** prove the *abc* conjecture unconditionally, nor does it claim to settle
> the mathematical dispute over Mochizuki's papers. Its goal is to make the exact state of the
> formalization—what is machine-checked, what fails, and what still needs a proof—completely
> explicit in Lean.

---

## Where the Formalization Stands

### 1. Proved and machine-checked in Lean

* **Full conditional proof of classical *abc*** ([`MochizukiABC.abc_of_variant`](lean/MochizukiABC/Reduction.lean)):
  ```lean
  MochizukiABC.abc_of_variant : Iut.Cor312VariantHolds → MochizukiABC.ABC
  ```
  Assuming a single concrete hypothesis—the designated-label log-volume inequality of IUT III,
  Corollary 3.12—Lean proves the Masser–Oesterlé *abc* conjecture (`c ≤ C · rad(abc)^(1 + ε)` for
  all coprime positive integers `a + b = c`), plus machine-checked equivalences to the strict,
  logarithmic, finite-exception, quality $> 1 + \varepsilon$, finite-box exception count, and
  rational Vojta ($\mathbb{P}^1 \setminus \{0, 1, \infty\}$) formulations.

* **The IUT algebraic & geometric stack** ([`lean/vendor/iut`](lean/vendor/iut), 765 files / ~234k
  lines): an editable snapshot of [`lana-agents/iut`](https://github.com/lana-agents/iut) with our
  own extensions propagating additive pilot errors through IUT IV. It constructs genuine model
  orbicurves, étale and tempered fundamental groups (identified with André's tempered group at bad
  places), Tate curves and the étale theta function, Frobenioids, Arakelov line bundles,
  $\Theta^{\pm\mathrm{ell}}\mathrm{NF}$-Hodge theaters, the $\Theta$-link, log-links, the
  log-theta-lattice, Theorem 3.11 in the concrete model, and the IUT IV §1–§2 + `[GenEll]`
  reduction on Legendre elliptic curves (using an explicit Chebyshev prime-counting factor $3/2$).
  The reconstruction modules characterize the κ-coric functions on the coarse line and derive
  cusp stabilizer results from explicit Galois Tate-cover hypotheses. [Coarse line](lean/vendor/iut/Iut/Reconstruction/Thm19/CvLine.lean) · [Tate-cover theorem](lean/vendor/iut/Iut/Reconstruction/Cusp/RouteBTate.lean#L239)

* **Unified community formalizations** ([`lean/SOURCES.md`](lean/SOURCES.md)): integrates and
  cross-checks **16+ independent Lean repositories**—including `lana-agents/iut`,
  `LANA-Project/iut4-sec1`, `LANA-Project/genl`, `google-deepmind/formal-conjectures`,
  `conao3/lean-abcbound`, `adamrsophie/IUTLean`, `yygotm/expest-section5-lean`,
  `turahigashi/iut-explicit-initial-theta`, `sfingali/joshi-abc-formalization`,
  `Gogopex/iut-lean`, `aniimura/ABC`, `Takkun-kohinata/IUT_LEAN`, `Krakaur/iut-lean-reference`,
  `DrAbx123`, `wyx66624/ABCConjecture`, `Sumuji-zkdwn/primitive-lean`, and
  `b-mehta/ABC-Exceptions`—verifying that their *abc* targets, label groups, pilot-volume schemas,
  Gaussian normalizations, and *Explicit Estimates* §5 conclusions agree.

* **Our original analysis of the open step** ([`lean/MochizukiABC`](lean/MochizukiABC), 158 files /
  ~34.1k lines):
  * **Exact deficit formula & tripod-height equivalence**
    ([`PilotDeficit.lean`](lean/MochizukiABC/PilotDeficit.lean),
    [`HeightComparison.lean`](lean/MochizukiABC/HeightComparison.lean),
    [`ShellUpper.lean`](lean/MochizukiABC/ShellUpper.lean)): gives an exact closed-form expression
    for the pilot deficit $\Delta$ and proves that a weakened sublinear bound
    $\Delta \le t\,h(\ell + 9)$ at even *one* selected auxiliary prime per sufficiently high
    Legendre point is **logically equivalent** to the bounded-degree tripod height inequality
    $h_{\mathrm{can}}(\lambda) \le (1 + \varepsilon)(\mathrm{logDiff}(\lambda) + \mathrm{logCond}(\lambda)) + B$
    on compactly bounded sets (which implies classical *abc*).
  * **Independent torsion choices at the nonzero theta labels.** Pooling all permitted root-of-unity multiples before (Ind2) leaves the designated raw packet unchanged at $e\le p-2$. At higher ramification the extra volume fits within the previous (Ind2) upper bound after accounting for the gain already used. The signed sublinear estimate for the enlarged hull is still equivalent to the bounded-degree tripod height inequality. [Theorems and fixed-datum failure test](lean/MochizukiABC/ThetaUnitDeficit.lean)
  * **Strict separation in Step (xi).** For every datum and every nonempty choice of label sets,
    the full hull log-volume differs from every rational multiple of the signed input log-volume.
    Whenever recovery holds, the input lies strictly below that endpoint. For the designated
    comparison, one scalar on one positive power over the field of moduli can certify either sign.
    A terminating rational test decides the comparison given a certified finite norm product and exponent.
    [What exact recovery requires](RESEARCH_DIRECTIONS.md#can-the-full-hull-itself-recover-the-input)
    · [Lean proof](lean/MochizukiABC/HullMetric.lean) · [Test](lean/MochizukiABC/PrimeProductTest.lean)
  * **Exact comparison of the all-label and designated hulls.** For rational $j$ the hulls agree.
    On an unbounded rational family, even their common hull excludes the canonical $q$-region
    while containing another region of exactly its log-volume. At one rational prime every adelic region in that hull falls strictly short of the input even after the full procession average. For a general datum the difference
    of the two numerical bounds is an explicit weighted sum over places above bad primes.
    [Hull comparison](lean/MochizukiABC/LabelVolume.lean) · [Single-place sum](lean/MochizukiABC/LabelFiberSum.lean)
  * **A denominator test for rational $j$.** If the odd part of its reduced denominator is at most the sixth power of its radical, the signed hull is positive before the (Ind2) gain for every admissible datum with that invariant. The test gives infinite families with prescribed depth at 43. [Criterion, proof and examples](RATIONAL_POLE_TEST.md)
  * **What the theta outputs remember.** On the prescribed tripod data with rational $j$, the final equal-weight hull average detects every marked prime for $\ell\ge7$ and its multiplicity at sufficiently large primes for $\ell\ge31$. For general bounded-degree data at sufficiently high admissible selections, comparing that average with the unscaled shell average recovers every marked prime contribution, including at wild places. Two individual capsule degrees also recover the magnitude on these data. The local results trace what survives changes of completion, give two curves with identical pooled local sets at $p=337$ for $\ell=7$, and construct an allowed global output on the fully marked family at 43. [Reconstructions, examples and the outstanding signed inequality](THETA_OUTPUT_RECOVERY.md)
  * **What local symmetries contribute.** At every marked place and label, the designated full lattice group reaches points outside the raw multiplied theta shell. The all-level group from IUT II, Example 1.8(iv), preserves that shell in a fixed logarithmic realization. This gives a strict difference on genuine inputs. Between two local fields, a Galois-group isomorphism preserves the Haar cost of each multiplier. Even independent choices at every label retain the square-label loss on an individual marked theta profile before the hull. On an unbounded rational family, one marked place still falls short in the mean over labels after all changes of local coordinates and integral spans in a common target. The global numerical variant holds on those same data. On a family meeting the base-field and good-reduction conditions of IUT IV, Theorem 1.10, one absolute Galois automorphism fixes the multiplicative pilot and attains the largest possible local integral spans at every label simultaneously. Even then the full tensor packet at 43 has an unbounded shortfall. The global numerical comparison holds with every bad place marked. [Full marking and prescribed field](FULL_MARKING_EXAMPLE.md) · [Explicit Galois action](LOCAL_GALOIS_EXAMPLE.md) · [Local volume product and family](lean/MochizukiABC/GaloisOrbitBound.lean) · [Galois comparison and marked mean](lean/MochizukiABC/GaloisPilotTransport.lean) · [All-level action](lean/MochizukiABC/IsmNormLattice.lean) · [Full lattice orbit and global bound](lean/MochizukiABC/MarkedOrbitGain.lean) With the all-level actions in fixed logarithmic coordinates, the pooled neutral and nonzero-label readings recover the marked magnitude exactly at every height. Their signed comparison is precisely the identified-copies inequality. [Fixed-group calculation](lean/MochizukiABC/FixedIsmPacket.lean)
  * **Algebraic representatives for local theta values.** At every marked place of residue characteristic $p$, roots of one polynomial determined by $j(E)$ realize the theta values' Kummer classes at every level prime to $p$. When $j(E)$ is rational, one choice of representatives also gives exactly the original finite theta-pilot regions, for every label and every prime, even before taking hulls. Under the classical Mahler–Manin theorem, some $p$-power Kummer test still distinguishes each nonzero label at a marked place. Raising each multiplier to $2\ell$ before forming the finite regions permits a single rational scalar at every prime. Its absolute value at infinity gives exactly the original Gaussian factor after normalization. The signed cross-theater bound remains open. [Global scalar and necessary ramification](lean/MochizukiABC/ThetaPowerDescent.lean) · [Kummer comparison](lean/MochizukiABC/ThetaValueDescent.lean) · [Finite regions](lean/MochizukiABC/ThetaHullDescent.lean)
  * **Height of a comparison section.** For rational $j$, the sum of the positive local shortfalls gives the least asymptotic height per tensor power whenever the comparison divisor has positive degree. On an unbounded family, ordinary rational sections exist, and every section needs positive order over a prime that can exceed any prescribed bound and the selected auxiliary prime. [Section height](lean/MochizukiABC/SectionHeight.lean)
  * **Recovery before averaging over capsules.** On arbitrarily high rational seventh-power points,
    the last capsule of every adelic region in the all-label hull falls short of the input at every
    selected auxiliary prime, even after summing all places. Any recovery of the mean requires
    a positive signed volume in another capsule. On balanced seventh-power triples satisfying an
    explicit squarefreeness condition, a fixed (Ind3) input recovers the mean in the modeled algorithm
    at every admissible prime. The signed designated hull is positive on those squarefree triples. [Averaged recovery](lean/MochizukiABC/SeventhPowerComparison.lean) · [Exact capsule ranges](lean/MochizukiABC/CapsuleRecovery.lean) · [Arithmetic family](lean/MochizukiABC/CapsuleFamily.lean)
  * **A comparison from the field of moduli.** The orders of $j$ and $j-1728$ give shell contributions independent of the choice of base field or marking. For $j=7^{-26}$ at auxiliary prime 5, the pole-only test falls short and a good-reduction place above 71 supplies the missing volume. On all ten abc–Szpiro examples in Nitaj’s Table II the designated hull is positive before (Ind2) for every admissible datum with that invariant, including every admissible auxiliary prime from 5 onward. [Research findings](RESEARCH_DIRECTIONS.md#2-complete-the-strategy-with-a-new-arithmetic-estimate) · [General theorem](lean/MochizukiABC/IntegralModuliShell.lean) · [Worked example](lean/MochizukiABC/RationalThreePoint.lean)
  * **An unconditional all-label comparison on mixed prime fibers.** In quadratic fields of
    moduli, if every bad rational prime also has a non-bad place above it, the all-label
    inequality holds for every admissible auxiliary prime. A degree-dependent threshold
    extends the result to higher degree. The arithmetic estimate needed for the designated
    hull remains open. [Proof](lean/MochizukiABC/LabelPoleOrders.lean) · [Test family](RESEARCH_DIRECTIONS.md#2-complete-the-strategy-with-a-new-arithmetic-estimate)
  * **Product formulas and inverse systems.** On arithmetic divisors, one nonzero-degree
    calibration determines any monotone additive log-volume measurement invariant under principal
    divisors. In the concrete adelic container, passing to outer log-volumes preserves the range
    of finite volumes inside a fixed hull. A nonempty collection can have covers of every finite
    log-volume while its own outer log-volume is minus infinity.
    [Arithmetic degree](lean/MochizukiABC/ProductFormulaReading.lean) · [Outer covers](lean/MochizukiABC/OuterLogVolume.lean)
  * **Formal audit of Mochizuki's 2019–2020 Step (xi) revisions**
    ([`StepXIAudit.lean`](lean/MochizukiABC/StepXIAudit.lean), 56 audited declarations; writeup in
    [`STEP_XI_AUDIT.md`](STEP_XI_AUDIT.md)): builds on LANA's independence theorem
    ([`NonDerivable.lean`](lean/vendor/iut/Iut/WallEquiv/NonDerivable.lean)) by formalizing two
    distinct ordered real lines (`{}^Θ ℝ` vs. `{}^q ℝ`), Remark 3.9.5's $\bar{\wedge}$-quotient
    and $\det_{\otimes M}$ closed loops, Remark 3.12.2(ii)'s toy model, Remark 3.12.1(ii)'s
    generalized $\lambda$-$\Theta$-link, `(cQ3)` local-global witnesses and concrete
    `GlobalRealified` degree-one morphisms, and the 6-arrow diagram of Remarks 3.10.2 and
    3.11.1(iii). Proves these algebraic and diagrammatic additions still do not derive Step (xi).
  * **Unconditional cases where the Corollary 3.12 comparison holds**:
    * **Density-1 primitive triples** ([`PilotDensity.lean`](lean/MochizukiABC/PilotDensity.lean),
      [`SelectedPilotDensity.lean`](lean/MochizukiABC/SelectedPilotDensity.lean)): at most
      $8X^{11/6}$ ordered primitive triples with $c \le X$ fail the comparison at any admissible
      prime, and the proportion where every prime in the IUT IV selection window gives exact
      comparison tends to $1$.
    * **Pointwise eventual comparison** ([`PointwiseComparison.lean`](lean/MochizukiABC/PointwiseComparison.lean)):
      for every fixed admissible Legendre point (and every primitive triple $a + b = c > 9$), exact
      comparison holds at all sufficiently large primes $\ell$.
    * **Exact height-excess range** ([`ExactHeightRange.lean`](lean/MochizukiABC/ExactHeightRange.lean)):
      in any fixed compact set and degree range, sufficiently high points satisfy exact comparison
      at every selected prime $\ell$ with
      $h_{\mathrm{can}}(x) \le \mathrm{logDiff}(x) + \mathrm{logCond}(x) + h/(6\ell)$.
    * **Unbounded families with canonical containment failure**
      ([`CanonicalFamily.lean`](lean/MochizukiABC/CanonicalFamily.lean),
      [`FullPilotRecovery.lean`](lean/MochizukiABC/FullPilotRecovery.lean),
      [`PilotVolumeCompensation.lean`](lean/MochizukiABC/PilotVolumeCompensation.lean)): on
      unbounded rational families, global volume recovery holds in every designated hull even when
      the canonical $q$-pilot region fails literal set containment, via unavoidable cross-place
      volume compensation.
  * **Equivalent reformulations & ruled-out dead ends**: recasts the open inequality as an Arakelov
    divisor section problem ([`PilotFiniteSection.lean`](lean/MochizukiABC/PilotFiniteSection.lean)),
    a finite norm-product inequality ([`PrimeProductBound.lean`](lean/MochizukiABC/PrimeProductBound.lean)),
    and a full Kummer transport approximation problem
    ([`FullPilotRecovery.lean`](lean/MochizukiABC/FullPilotRecovery.lean)); rules out conductor-only
    bounds via an explicit degree-2 counterexample $\lambda(1 - \lambda) = 3^n / 5^{\lfloor\log_5(3^n)\rfloor}$
    ([`TateConductorObstruction.lean`](lean/MochizukiABC/TateConductorObstruction.lean)), bare
    Gaussian scaling ([`Gaussian.lean`](lean/MochizukiABC/Gaussian.lean)), and local-bound-free
    hull models ([`vendor/Urahigashi`](lean/vendor/Urahigashi/M3/relative/ActualValuePartProfileIndependence.lean)).

### 2. What remains open

Closing the formalization to an unconditional proof of *abc* reduces to proving **one** uniform
estimate on the remaining points—specifically, points whose canonical height exceeds
$\mathrm{logDiff}(x) + \mathrm{logCond}(x) + h/(6\ell)$ at every selected prime $\ell$.
In Lean, any of the following proved-equivalent (or sufficient) goals would finish the proof:

* `Iut.Cor312VariantHolds` — the designated-label Corollary 3.12 inequality for every initial
  $\Theta$-datum ([`Reduction.lean`](lean/MochizukiABC/Reduction.lean)).
* `MochizukiABC.SublinearPilotDeficit` — the weakened sublinear bound $\Delta \le t\,h(\ell + 9)$
  at one selected prime per sufficiently high Legendre point
  ([`PilotDeficit.lean`](lean/MochizukiABC/PilotDeficit.lean)).
* A concrete degree-one linear morphism from the $M$-scaled designated hull divisor to the
  $M$-scaled $q$-pilot object in `GlobalRealified D.Kt`
  ([`StepXIAudit.lean`](lean/MochizukiABC/StepXIAudit.lean)).
* The residual prime-product bound ([`PrimeProductBound.lean`](lean/MochizukiABC/PrimeProductBound.lean))
  or uniform full-Kummer transport approximation
  ([`FullPilotRecovery.lean`](lean/MochizukiABC/FullPilotRecovery.lean)).

Contributors can reconstruct the published inference, develop a new arithmetic estimate, test a
specific inference for a gap, or seek a counterexample on admissible arithmetic data. The
[research directions](RESEARCH_DIRECTIONS.md) give starting points and explain what each result
would settle. The [Step (xi) audit](STEP_XI_AUDIT.md) records the hypotheses checked so far.

---

## Building and Auditing the Lean Proofs

Install [elan](https://github.com/leanprover/elan) (Lean's toolchain manager), then build and audit
both Lean projects from the repository root:

```sh
# 1. Main formalization and axiom audit (Lean 4.32.0 — 1,154 audited declarations)
cd lean
lake exe cache get
lake build
lake env leanchecker MochizukiABC.StepXIAudit   # optional kernel replay

# 2. Companion rational-Vojta comparison (Lean 4.36.0 — 2 audited declarations)
cd compare/iutlean
lake exe cache get
lake build
```

* **Fast partial build**: run `lake build +MochizukiABC.Arithmetic` inside `lean/` to check the
  integer *abc* statement and equivalences without compiling the vendored geometric trunk.
* **Axiom audit**: both default builds run `#audit_abc` ([`lean/audit/Check.lean`](lean/audit/Check.lean)),
  which checks the transitive axiom closure of all **1,156** named declarations and fails on
  `sorryAx` or any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. (Explicit
  theorem hypotheses such as `Iut.Cor312VariantHolds` remain visible in the theorem types.)
* Cold builds compile [`lean/vendor/iut`](lean/vendor/iut) from source after fetching Mathlib's
  cache; allow time and disk space.

---

## Repository Structure

### Lean formalization & research notes

| Path | What it is |
|---|---|
| [`lean/MochizukiABC/`](lean/MochizukiABC) | **158 Lean 4 modules** (~34.1k lines): conditional reduction to *abc*, exact deficit formula, tripod-height equivalences, density-1 and unbounded-family proofs, Arakelov & Kummer models, obstructions, and the [`StepXIAudit.lean`](lean/MochizukiABC/StepXIAudit.lean) audit. |
| [`lean/ABCAudit.lean`](lean/ABCAudit.lean) | Axiom-audit target verifying **1,154** declarations across `MochizukiABC`, `vendor/iut`, and integrated external libraries. |
| [`lean/vendor/iut/`](lean/vendor/iut) | Editable snapshot of [`lana-agents/iut`](https://github.com/lana-agents/iut) (**765 Lean files**, ~234k lines) plus our additive-error extensions to IUT IV Theorem 1.10 and Corollaries 2.2–2.3. |
| [`lean/vendor/`](lean/vendor) | Vendored Lean code and licenses from `Gogopex`, `DrAbx123`, `Urahigashi`, `Shimizu`, `wyx66624`, `ABCExceptions`, and `IsTranscendentalPi` (other external repos are pinned in [`lean/lakefile.toml`](lean/lakefile.toml)). |
| [`lean/compare/iutlean/`](lean/compare/iutlean) | Lean 4.36.0 companion project (**2** audited declarations) proving equivalence between `MochizukiABC.ABC` and rational Vojta from `adamrsophie/IUTLean`. |
| [`lean/README.md`](lean/README.md) | Detailed technical guide to every Lean module, theorem, and entry point for working on the open step. |
| [`STEP_XI_AUDIT.md`](STEP_XI_AUDIT.md) | Full report on the 56-declaration Lean audit of IUT III, Step (xi) and the 2019–2020 revisions. |
| [`RESEARCH_DIRECTIONS.md`](RESEARCH_DIRECTIONS.md) | Contributor guide to proving the comparison, repairing the strategy, testing the inference, and certifying counterexamples. |
| [`lean/SOURCES.md`](lean/SOURCES.md) | Survey of 30+ public Lean formalization attempts, what was integrated, what was ruled out, and licenses. |

### Downloaded reference papers (IUT I–IV)

To let both human contributors and AI agents check formal statements directly against Mochizuki's
text without leaving the repo, we downloaded the latest versions of his four IUT papers (May/Dec
2020 revisions, retrieved 2026-11-25 from his
[RIMS website](https://www.kurims.kyoto-u.ac.jp/~motizuki/papers-english.html)) and converted them
into searchable formats:

| Path | What it is | When to use it |
|---|---|---|
| [`pdf/`](pdf) | Original PDFs of IUT I–IV downloaded unchanged from Mochizuki's website (`IUTch-I.pdf`–`IUTch-IV.pdf`). | Authoritative ground truth whenever OCR or plain text is ambiguous. |
| [`markdown/`](markdown) | OCR-converted Markdown with LaTeX math, `<!-- page N -->` markers, and all 81 cropped figures in [`markdown/figures/`](markdown/figures). | Reading and cross-referencing equations/theorems (check rare symbols against `text/` or `pdf/`). |
| [`text/`](text) | Exact PDF text layer extracted page by page (`===== page N =====`). | Grepping exact wording and verifying OCR output. |
| [`revisions.md`](revisions.md) | All 101 of Mochizuki's revision notes for IUT I–IV (2012–2020), converted to UTF-8. | Checking how Step (xi) and Remarks 2.4.2 / 3.9.5 / 3.12.2 changed across versions. |
| [`scripts/`](scripts) | Reproducible OCR, figure-cropping, citation-repair, and page-verification pipeline. | Rebuilding `markdown/`, `text/`, and `revisions.md` from `pdf/` ([instructions](scripts/README.md)). |

---

## Contributing & License

Pull requests, proof improvements, and discussions are welcome—see [`CONTRIBUTING.md`](CONTRIBUTING.md)
for the verification checklist (zero `sorry`, standard classical axioms only, `#audit_abc`
registration) and [`RESEARCH_DIRECTIONS.md`](RESEARCH_DIRECTIONS.md) for open problems.

- **Original Lean code, documentation, and scripts** (`lean/MochizukiABC/`, `lean/audit/`,
  `lean/compare/iutlean/`, `scripts/`): licensed under [Apache-2.0](LICENSE).
- **Vendored external Lean libraries** (`lean/vendor/`): retain their respective upstream licenses
  (see [`lean/SOURCES.md`](lean/SOURCES.md)).
- **Downloaded primary-source papers** (`pdf/`, `text/`, `markdown/`, `revisions.md`): works of
  Shinichi Mochizuki, included for non-commercial academic research and formalization reference.
