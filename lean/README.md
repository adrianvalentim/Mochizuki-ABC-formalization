# Mochizuki's IUT and classical abc in Lean

The main result, `MochizukiABC.abc_of_variant`, is a conditional theorem. Its conclusion is
the Masser–Oesterlé abc conjecture. For every real ε > 0 there is a constant C depending only
on ε such that every pair of coprime positive integers a and b, with c = a + b, satisfies
c ≤ C · rad(abc)^(1+ε). The radical is the product of the distinct prime divisors.

```lean
import MochizukiABC

#check MochizukiABC.abc_of_variant
-- Iut.Cor312VariantHolds → MochizukiABC.ABC
#print Iut.Cor312VariantHolds
```

The premise asks for a lower bound on the log-volume of the theta hull for **every** initial
Θ-datum. It uses the designated-label region used in IUT IV, Theorem 1.10, steps (iv)–(v).
The trunk also defines an all-label reading of IUT III. It proves the designated-label
inequality implies the all-label inequality. A proof for the all-label region alone would
still need an argument for the smaller designated-label region. [Two readings in Lean](vendor/iut/Iut/Concrete/Literal.lean)
· [IUT III](../pdf/IUTch-III.pdf) · [IUT IV](../pdf/IUTch-IV.pdf)

The reduction also uses a prime-counting estimate with the factor 3/2 in place of the
printed 4/3 in IUT IV, Proposition 1.6. The weaker estimate suffices for the implication to
abc. The package records the place and admissibility hypotheses used by its local volume
lemmas. [Upstream account of the formalized statements](https://github.com/lana-agents/iut/blob/b4a9966ffe09b5019b57e05b2497972b22799e4a/README.md#honesty-boundary)

## Build and check the proofs

Install Lean's toolchain manager [elan](https://github.com/leanprover/elan). From the
repository root run the following commands. The two projects share the source of
`MochizukiABC.ABC`. Each has its own toolchain and committed Lake manifest.

```sh
cd lean
lake exe cache get
lake build

cd compare/iutlean
lake exe cache get
lake build
```

The main build uses Lean 4.32.0. The editable [IUT trunk](vendor/iut/Iut) and [IUT IV §1 library](vendor/iut/Iut4Sec1) are tracked in this repository. It compiles the imported IUT libraries from source after
downloading mathlib's matching cache. Allow time and disk space for a cold build. The
companion uses Lean 4.36.0, the version pinned by the independent rational-height library.
For a smaller first build, `lake build +MochizukiABC.Arithmetic` from this directory checks
the integer abc statement and equivalences without compiling the geometric reduction.

Both default builds check the transitive axioms of their named results. The checks fail on
an admitted proof (`sorryAx`) or any other axiom outside `propext`, `Classical.choice` and
`Quot.sound`. A hypothesis in a theorem's type is still required, even when its axiom check
passes. [Main declarations checked](ABCAudit.lean) · [Companion declarations checked](compare/iutlean/Audit.lean)

## Results and where to work

| Question | Lean entry point | What it provides |
|---|---|---|
| What would suffice for integer abc? | [Reduction](MochizukiABC/Reduction.lean), `abc_of_variant` | A proof from the designated-label inequality through the tripod height bounds to the shared arithmetic target. The proof of the variant stays open. |
| Can a proof in another pilot model be reused? | [Reduction](MochizukiABC/Reduction.lean), `variant_iff_signedPilots` and `abc_of_containmentModels` | An exact sign conversion on the arithmetic volumes, and a transfer from a containment model given comparisons to both actual pilot volumes for each datum. The model includes its containment hypothesis. |
| Can local estimates be assembled? | [Component bounds](MochizukiABC/ComponentBounds.lean), [Reduction](MochizukiABC/Reduction.lean) | Lower and upper component bounds propagate through the packet weights, finite-support place sum and procession average. `variant_of_componentBounds` supplies nonempty integral components on the genuine datum. The local lower estimates and the q-pilot comparison are the remaining inputs to this route. |
| How does the extended-real pilot model feed the real comparison? | [Hull argument](MochizukiABC/Hull.lean), `signedComparison_of_outputMembership` | The ABC3 output-set description and q-pilot membership imply the signed comparison once both ends are compared with the finite arithmetic volumes. |
| What goes wrong when one drops the local comparison? | [Hull argument](MochizukiABC/Hull.lean), [profile countermodel](vendor/Urahigashi/M3/relative/ActualValuePartProfileIndependence.lean) | Nonnegative weighted placewise bounds suffice in the abstract hull model. At ℓ = 7 Urahigashi gives compatible unit-side data with aggregate theta volume −14/3 and q-volume −1. This tests a weakening of the model's hypotheses. |
| Is the Gaussian normalization the same in the Joshi comparison? | [Gaussian scaling](MochizukiABC/Gaussian.lean), `processionFactor_eq` | The averages agree at every procession length. For length ≥ 2 and 0 < q < 1 the bare rescaled q-volume fails the required inequality. The actual theta hull has additional structure. |
| Do the label types in IUT I match? | [Label groups](MochizukiABC/Labels.lean), `labelEquiv`, `prototypeLabelEquiv` | Multiplicative equivalences between the unit labels modulo sign in three projects. |
| Does the formalized Theorem 3.11 package decide Step (xi)? | [Step (xi) models](vendor/iut/Iut/WallEquiv/NonDerivable.lean), `nonDerivability` | The package has models satisfying Step (xi) and models violating it. A proof on every genuine initial datum would imply abc. The independence result is about the abstract package. |
| Which formulations of abc agree? | [Arithmetic](MochizukiABC/Arithmetic.lean), [Reduction](MochizukiABC/Reduction.lean) | The strict and non-strict bounds, finite exceptional triples and the logarithmic bound are equivalent. The variant also implies symmetric integer abc and finiteness of the triples of quality exceeding 1 + ε. |
| How does a finite numerical search relate to abc? | [Exceptional triples](MochizukiABC/Exceptions.lean), `abc_iff_boundedExceptionCount` | The change δ = ε/(1+ε) identifies the exception thresholds. Classical abc is equivalent to a bound on the number of exceptions independent of the search box, for each ε > 0. |
| How does the geometric statement compare? | [Rational Vojta comparison](compare/iutlean/CompareVojta.lean), `abc_iff_rationalVojta` | An equivalence with the height/conductor bound on rational points of the projective line minus 0, 1 and ∞. The general bounded-degree Vojta statement has a wider domain. |
| Which explicit estimates agree? | [Explicit estimates](MochizukiABC/ExplicitEstimates.lean), `explicit54_iff` | Two independent implementations of Theorem 5.4 have equivalent conclusions for every ε. The numerical derivation `explicitEstimates` requires the prime estimate and the per-curve inputs, and assumes 0 < ε ≤ 1. |

For work on the disputed step, start at `variant_of_componentBounds` or
`abc_of_signedPilots` and fix an arbitrary `D : Iut.InitialThetaData.{0}`. A proposed
witness has to realize the q-pilot lower bound on that same D and use its designated-label
theta hull. A toy datum, a bound in the opposite direction, or a proof on just one D leaves
a quantifier or inequality in the Lean goal outstanding. The paper-to-code identification
of these objects remains a mathematical question. [Concrete construction](vendor/iut/Iut/Concrete/ThetaRegion.lean)
· [Project LANA interim report](https://github.com/katobungen/LANA_report_202607/blob/293bdd89463473ae13d40834d70fb4b7ba81da1f/LANA_report_202607.tex)

The survey records the origin and license of the reused files, the projects on different
interfaces, and the published work for which code was unavailable. [Sources and integration decisions](SOURCES.md)
