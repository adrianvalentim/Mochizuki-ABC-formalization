# Mochizuki's IUT and Classical *abc* in Lean

*Technical guide to the Lean 4 formalization. For a high-level overview of the project and where
things stand, see the [repository README](../README.md).*

The main conditional result, `MochizukiABC.abc_of_variant`, derives the Masser–Oesterlé *abc*
conjecture from a precisely stated variant of IUT III, Corollary 3.12. For every real $\varepsilon > 0$
there is a constant $C$ depending only on $\varepsilon$ such that every pair of coprime positive
integers $a$ and $b$, with $c = a + b$, satisfies $c \le C \cdot \mathrm{rad}(abc)^{1+\varepsilon}$,
where the radical is the product of the distinct prime divisors.

```lean
import MochizukiABC

#check MochizukiABC.abc_of_variant
-- Iut.Cor312VariantHolds → MochizukiABC.ABC
#print Iut.Cor312VariantHolds
```

The premise asks for a lower bound on the log-volume of the theta hull for **every** initial
$\Theta$-datum. It uses the designated-label region used in IUT IV, Theorem 1.10, steps (iv)–(v).
The trunk also defines an all-label reading of IUT III and proves that the designated-label
inequality implies the all-label inequality. The two hulls agree on data with rational $j$. For a general datum, the exact difference is the label gain computed below.
[Two readings in Lean](vendor/iut/Iut/Concrete/Literal.lean) · [IUT III, Step (xi-f)](../pdf/IUTch-III.pdf#page=184) · [IUT IV, Theorem 1.10, Steps (iv)–(v)](../pdf/IUTch-IV.pdf#page=27)

The reduction also uses a prime-counting estimate with the factor $3/2$ in place of the printed
$4/3$ in IUT IV, Proposition 1.6. The weaker estimate suffices for the implication to *abc*. The
package records the place and admissibility hypotheses used by its local volume lemmas.
[Upstream account of the formalized statements](https://github.com/lana-agents/iut/blob/a6f2bedbcec772a609d3d902039cd6e7cba76b15/README.md#honesty-boundary)

## Build and check the proofs

Install Lean's toolchain manager [elan](https://github.com/leanprover/elan). From the repository
root run the following commands. The two projects share the source of `MochizukiABC.ABC`. Each has
its own toolchain and committed Lake manifest.

```sh
cd lean
lake exe cache get
lake build

cd compare/iutlean
lake exe cache get
lake build
```

The main build uses Lean 4.32.0. The editable [IUT trunk](vendor/iut/Iut) and
[IUT IV §1 library](vendor/iut/Iut4Sec1) are tracked in this repository. It compiles the imported
IUT libraries from source after downloading Mathlib's matching cache; allow time and disk space for
a cold build. The companion uses Lean 4.36.0, the version pinned by the independent rational-height
library. For a smaller first build, `lake build +MochizukiABC.Arithmetic` from this directory checks
the integer *abc* statement and equivalences without compiling the geometric reduction.

Both default builds check the transitive axioms of their named results (**1,163** declarations in
`ABCAudit.lean` and **2** in `compare/iutlean/Audit.lean`). The checks fail on an admitted proof
(`sorryAx`) or any other axiom outside `propext`, `Classical.choice`, and `Quot.sound`. A
hypothesis in a theorem's type is still required even when its axiom check passes.
[Gaussian localization](../GAUSSIAN_LOCALIZATION.md) · [23 checks of the divisor comparison](MochizukiABC/GaussianLocalization.lean)
· [19 checks of classes and local valuations](MochizukiABC/GaussianScale.lean)
· [9 checks of ideals and arbitrary equivalences](MochizukiABC/GaussianIdeals.lean).
The single-divisor test uses the arithmetic invariant, marking, auxiliary prime and a local
degree as hypotheses. The argument identifying the maps and constructing this particular
datum is given separately in the note.

[Main declarations checked](ABCAudit.lean) · [Companion declarations checked](compare/iutlean/Audit.lean)

---

## Analysis of the remaining gap (Corollary 3.12 / Step (xi))

### Testing the local bound in IUT IV, Theorem 1.10

[MixedPrimeStepV.lean](MochizukiABC/MixedPrimeStepV.lean) proves that one sample per
tuple and its label transports suffice to exceed both Step (v) averages under explicit
mixed-fiber hypotheses. At the four-label capsule the designated and all-label hulls
lie on opposite sides of the local certificate. [MixedLegendre7.lean](MochizukiABC/MixedLegendre7.lean)
checks the finite calculations for the [arithmetic example](../MIXED_PRIME_STEP_V.md).

[LargeTameLog.lean](MochizukiABC/LargeTameLog.lean) computes the order of a p-adic
logarithm at every positive input depth in the [fixed-label test](../FIXED_LABEL_STEP_V.md).
It verifies the failure of a factor inclusion and a conditional obstruction to the
first component bound, before the small-prime relaxation.

### Deciding a single certified comparison

[`HullMetric.lean`](MochizukiABC/HullMetric.lean) proves that the signed pilot deficit is
never zero. The proof works for every nonempty choice of label sets. For the designated
comparison, `variant_iff_zero_allowance` removes the quantifier over arbitrarily small
positive allowances. The theorems `variant_iff_basePlace_strict` and
`not_variant_iff_basePlace_strict` give opposite sign tests over the field of moduli.

[`PrimeProductTest.lean`](MochizukiABC/PrimeProductTest.lean) computes whether $q\le\pi^d$
using only rational arithmetic. These examples test the numerical routine.

```lean
import MochizukiABC.PrimeProductTest

#eval MochizukiABC.primeProductTest (103993 / 33102) 1  -- true
#eval MochizukiABC.primeProductTest (104348 / 33215) 1  -- false
```

For an actual datum, `variant_iff_primeProductTest` requires an integral divisor $Z$
and a proof that its realification equals a positive multiple $m$ of the
[comparison divisor](MochizukiABC/PilotPrimeProduct.lean). Supply the resulting rational
`pilotPrimeFactor D m Z.1` and natural `pilotPiPower D m` as the two numerical inputs.
For the stronger identified-copies condition, `simultaneousInputVolume_iff_primeProductTest`
uses a certified rational power of [`finiteThetaRadius`](MochizukiABC/ThetaRadius.lean).
The routine does not compute the field, local orders or certificate from a curve.
Large exponents can make exact powering expensive.

### Equivalence with the bounded-degree tripod height inequality

Write $h$ for the Legendre height and $\Delta$ for the signed pilot deficit. For each compactly
bounded set, degree bound, and $t > 0$, it suffices that every sufficiently high point admit one
auxiliary prime in the IUT IV selection window with $\Delta \le t h (\ell + 9)$. The window is
nonempty by the proved prime-selection theorem. At sufficiently large height every selected prime
supplies the witnesses needed to construct the initial $\Theta$-datum. The choice of prime can
depend on the point and $t$.
[Selected-prime deficit theorem](MochizukiABC/PilotDeficit.lean) · [Prime selection and height reduction](MochizukiABC/TripodReduction.lean)

Lean proves that this sublinear estimate is **equivalent** to the following compact bounded-degree
height inequality on the tripod. For every $d$, every $\varepsilon > 0$, and every compactly
bounded $K$, there is a constant $B$ such that every $\lambda \in K$ of degree at most $d$
satisfies

$$
 h_{\rm can}(\lambda)\le(1+\varepsilon)
   (\mathrm{logDiff}(\lambda)+\mathrm{logCond}(\lambda))+B .
$$

Here $h_{\rm can}$ is the logarithmic Weil height. On $K$, it differs from $h/6$ by a bounded
amount. In the reverse implication, finite shell mass accounts for both the normalized different
and conductor of $T = \mathbf Q(\lambda)$. In degree at most $d$, their sum times $(1 - 1/\ell)$ is
at most the finite log-shell mass $M$ plus $\sum_{p < d+2} (d+1) \log p$, where the sum runs over
primes. The same condition can be stated using only the finite shell mass and the point height: for
each $K, d$ and $t > 0$, every sufficiently high point must admit a selected prime for which
$h \le 6M + th$. Lean proves this formulation equivalent to the displayed height inequality. At
every selected prime the omitted Tate terms over $2$ and $\ell$ contribute $o(h)$ uniformly. The
general lower bound for $M$ in terms of $h$ remains unproved.
[Finite-shell criterion](MochizukiABC/ShellHeight.lean) · [Tate degree and shell mass](MochizukiABC/TateShellComparison.lean) · [Equivalence](MochizukiABC/HeightComparison.lean) · [Different and conductor](MochizukiABC/DifferentShell.lean)

There is an unconditional two-sided estimate. For fixed degree and any $t > 0$, at every
sufficiently high point and every selected prime the finite shell mass satisfies
$|M - (\mathrm{logDiff}(\lambda) + \mathrm{logCond}(\lambda))| \le th$. The estimate is
uniform even as the field varies. Consequently, for a sublinear height bound, being able to select
one successful prime is equivalent to obtaining the bound at every selected prime.
[Two-sided shell estimate](MochizukiABC/ShellUpper.lean)

A stronger sufficient condition controls every admissible auxiliary prime by a height-independent
constant after division by $\ell + 9$. For each compactly bounded set and degree bound, choose a
height cutoff $H$ and a constant $\kappa \ge 0$. Above $H$, the required estimate on those data is

$$
  \text{q-pilot lhs} - \text{designated theta-hull rhs} \le \kappa(\ell+9).
$$

The same $\kappa$ must work as the point and its auxiliary prime vary in that range. Northcott
finiteness handles the bounded-height points. The error increases the additive constant in the
height estimate of Corollary 2.2 by $40\kappa$. The uniform estimates above remain open.
[Lean reduction](MochizukiABC/TripodReduction.lean)

### Exact deficit formula, log-shells, and second indeterminacy

The designated finite-place model uses independent full lattice automorphisms in its tensor factors. In a fixed logarithmic realization, the all-level group of IUT II, Example 1.8(iv), preserves every compact open additive subgroup of a factor. At a marked place the full group reaches values in a strictly larger set for every label. The calculation below uses the full group. [Group comparison](MochizukiABC/IsmNormLattice.lean) · [Lower bound for the designated gain](MochizukiABC/MarkedOrbitGain.lean)

A local Galois-group isomorphism gives an additive log-shell comparison and a multiplicative reciprocity map. Transporting an already multiplied set gives the same target Haar measure as multiplying its additive image by the reciprocity image of the multiplier. For an individual theta-value profile, the exact loss against the single pilot persists after averaging over all labels with independent Galois identifications. The union theorem gives a separate test for enlargement before the hull. [Local comparisons, union criterion and marked mean](MochizukiABC/GaloisPilotTransport.lean)

For fixed source and target fields, the induced map between two finite log-shell quotients determines the transported norm of every element. One finite subfamily of any allowed family gives exactly its pooled integral span for all source regions simultaneously. Reduction modulo the residue prime suffices when the target ramification index is at most $p-2$. [Finite precision and tensor hulls](MochizukiABC/LocalComparisonReduction.lean)

At a place with ramification index at most $p-2$, pool every representative of an order $d$ and every shell-preserving additive identification with a fixed target. The union lies in the target shell scaled by $p^{\lfloor d\rfloor}$. The product of target integral-span volumes over all labels falls strictly below the corresponding single-pilot product whenever the sum of the floored theta orders exceeds the sum of the single-pilot orders. The family theorem realizes that strict inequality at a marked place on arbitrarily high rational points for every prime in their selection window. [Volume product, marked profiles and realization](MochizukiABC/GaloisOrbitBound.lean)

For rational $j$, the odd denominator and its radical give a sufficient test for positive signed hull across all admissible fields, markings and auxiliary primes. A separate exact sum recovers the global finite shell mass from torsion ramification indices outside a finite set and its correction there. [Denominator and realization theorems](MochizukiABC/RationalPoleRadical.lean) · [Finite shell sum](MochizukiABC/TorsionShellSum.lean) · [Arithmetic applications](../RATIONAL_POLE_TEST.md)

For a marked family at 43, Lean checks inclusion of the Galois representatives in the underlying strip and capsule, a bound on the correlated tensor hull, and a global recovery certificate using two unmarked primes. A second construction uses IUT IV’s prescribed field and marks every bad place. Lean checks the rational descent identity, finite-field tests, global sign and growth of the local shortfall. The identification of the completions and the absolute Galois action uses the cited arithmetic arguments. [Full marking](../FULL_MARKING_EXAMPLE.md) · [Lean certificates](MochizukiABC/MarkedLegendre43.lean) · [Marked family and global certificate](MochizukiABC/MarkedGaloisProcession.lean) [Formal implications](MochizukiABC/QuadraticShellAction.lean) · [Arithmetic construction](../LOCAL_GALOIS_EXAMPLE.md)

Two finite theta readings per prime determine the pilot magnitude and the shell contribution. After pooling the full lattice orbit, a calibrated mixed tuple still determines an integer and, under the square-label precision bound, the exact pole order. The two unpooled readings determine an algebraic archimedean factor radius. When it fits inside the original shell, every modeled full Kummer transport of the resulting input has the marked global volume. For admissible data at sufficiently high points of bounded degree, the paired all-label hulls of the last capsule retain the finite information at every selected prime. Their relative scales can be read by repeated addition. Transporting the raw union by factorwise shell identifications and forming the hull in the target gives the same integer as in the source. A containment test on the raw target region recovers it with one or more independently chosen representatives per label. [Raw integral spans and target hulls](MochizukiABC/ThetaOrbitSpan.lean) · [All-label inverse and height-window theorem](MochizukiABC/ThetaHistogram.lean) · [Reading and inversion](MochizukiABC/ThetaReadings.lean) · [Construction and transport](MochizukiABC/ThetaRadius.lean) · [Arithmetic scope](../THETA_OUTPUT_RECOVERY.md)

Two exact global designated capsule degrees suffice to recover the marked magnitude at all sufficiently high admissible points in the IUT IV window. The combination of the degrees at $k$ and $2k+1$ cancels the shell, rational prime coefficients separate, and nearest-integer rounding recovers the marked orders. The signed comparison then becomes an inequality on the measured capsule degrees. [Formal reconstruction and equivalence](MochizukiABC/CapsuleDegreeReading.lean) · [Interpretation in Step (xi)](../THETA_OUTPUT_RECOVERY.md#two-global-capsule-degrees-determine-the-marked-magnitude)

On the prescribed IUT IV tripod data with rational $j$, a single exact procession average identifies all marked primes at every admissible $\ell\ge7$. For $\ell\ge31$ it recovers their multiplicities at $p\ge30\ell\,\deg(x)+2$. The code gives a sufficient test for the signed inequality and identifies the unresolved small-prime contribution as the logarithm of an integer divided by $2\ell$. [Single-average theorems](MochizukiABC/ProcessionDegreeReading.lean) · [Derivation and limitations](../THETA_OUTPUT_RECOVERY.md#what-the-final-procession-average-determines)

When the unscaled shell average is available in the same normalization, its difference from the designated average recovers every marked contribution at high bounded-degree admissible selections, including for nonrational $j$. Taking separate hulls of the unpowered zero-label branches and intersecting them also recovers the shell hull. Pooling the branches first can enlarge the hull on a marked arithmetic example. [Local obstruction and global comparison](MochizukiABC/ZeroLabelHull.lean) · [Reconstruction and zero-label packet](MochizukiABC/CapsuleDegreeReading.lean) · [Application to Step (xi)](../THETA_OUTPUT_RECOVERY.md#calibrating-the-procession-average-at-the-zero-label)

For the actual all-level groups acting in fixed local logarithmic realizations, the unpowered pooled neutral and nonzero-label hulls give $V$ and $R_0=V-sa$ on every initial datum. Thus $a=(V-R_0)/s$ even at low height. The exact signed comparison in those coordinates is `SSIneq D`. [Fixed local groups through the global average](MochizukiABC/FixedIsmPacket.lean) · [Source comparison](../THETA_OUTPUT_RECOVERY.md#the-all-level-group-in-a-fixed-logarithmic-realization)

The deficit has an exact formula within the designated-label model. Write $Q$ for the unscaled Tate
log-degree, $M$ for the sum of weighted single-place log-shell radii (including the $\log p$
factors), and $G_2$ for the average gain from the second indeterminacy at the bad primes. Then

$$
\mathrm{deficit} =
  \frac{(\ell+1-12/\ell)Q}{24}
  - \frac{\ell+5}{4}(\log\pi + M)
  - \frac{\ell+1}{8}\log 2 - G_2.
$$

For $m$ complex factors the archimedean hull is exactly the integral polydisc scaled by
$\pi^m \sqrt{2^{m-1}}$. Every archimedean factor of the initial data here is complex. Only $2$ and
primes ramified in the torsion field can contribute to $M$. For $G_2$, each local change of volume
depends only on the designated factor. Its orbit under log-shell automorphisms has an attained
maximum norm. At a place with ramification index $e \le p - 2$ and multiplier of normalized order
$v$, the gain lies between zero and $(v - \lfloor v \rfloor)\log p$.
[Archimedean hull](MochizukiABC/LocalLower.lean) · [Shell radii and their weights](MochizukiABC/StepXI.lean) · [Factor orbits](MochizukiABC/FactorOrbit.lean) · [Bounds on the gain](MochizukiABC/Indeterminacy.lean)

The theorem `processionOrbitGain_le` bounds $G_2$ at all primes in terms of the bad primes, their
local weights, and their ramification indices. This bound is independent of the orders of the
individual Tate multipliers once these data are fixed. In bounded degree the gain satisfies
$G_2 = o(h(\ell + 9))$ uniformly on all selected primes. Consequently the selected-prime sublinear
estimate is equivalent for the model that identifies the copies and the model that varies them
over the allowed automorphisms. The term $Q$ counts the Tate orders with their multiplicities.
[Uniform gain estimate](MochizukiABC/OrbitAsymptotic.lean)

Allow each marked multiplier $\underline q_w^{j^2}$ to be multiplied independently by $\mu_{2\ell}$ before (Ind2), then take the hull of the joint union. For $e\le p-2$ even the raw orbit is unchanged. At every other place, write $v$ for the multiplier order and $A+B$ for the log-lattice width. The combined old and new gains are at most $(v-\lfloor v-A-B\rfloor)\log p$. The weighted global sum is still bounded by `orbitGainBound`. Hence the sublinear signed deficit estimate for these enlarged hulls is equivalent to bounded-degree Statement II. The theorem allows any set of local norm-one units containing the identity and compares finite packets with the original archimedean normalization. [Unit orbits and the signed deficit](MochizukiABC/ThetaUnitDeficit.lean)

The theorem `pilotDeficit_eq` identifies this expression with the difference of the actual pilot
log-volumes. The open hypothesis of `abc_of_eventual_pilotDeficit` requires a bound by
$\kappa(\ell + 9)$ as $Q$ grows on the Legendre family. To use the exact Corollary 3.12 variant one
would need the stronger upper bound zero for every initial datum. In IUT III, Corollary 3.12, step
(xi-f), the corresponding claim is that the $q$-pilot log-volume belongs to the interval of
possible output log-volumes.
[Deficit and ABC theorem](MochizukiABC/PilotDeficit.lean) · [IUT III, p. 184](../pdf/IUTch-III.pdf#page=184)

For a capsule of size $m$ and a bad prime $p$, write $s(v)$ for the change in orbit radius when the factor at $v$ receives the theta value, and $w(v)$ for its normalized local degree. The all-label hull on a tuple attains the largest of its $m$ shifts. To compute the weight of tuples attaining a particular shift $t$, subtract the weight with every shift strictly below $t$ from the weight with every shift at most $t$. This gives

$$
\left(\sum_{s(v)\le t}w(v)\right)^m -
\left(\sum_{s(v)<t}w(v)\right)^m.
$$

Multiplying these weights by $t$ and summing over distinct shifts gives the mean maximum. Subtract the single-place mean $\sum_v w(v)s(v)$, multiply by $\log p$, sum over bad primes, and average over capsules. The result is exactly $G=R_{\mathrm{all}}-R_{\mathrm{des}}$. Thus the all-label inequality holds precisely when $\Delta\le G$. The designated inequality requires $\Delta\le 0$. All local orbit radii must still be determined or bounded for the chosen datum. [Finite-sum theorem](MochizukiABC/LabelFiberSum.lean) · [Arithmetic deficit](MochizukiABC/PilotDeficit.lean)

The gain vanishes exactly when the shift is constant on each prime fiber for every capsule. In that case the actual hull regions coincide at every place. Rational $j$ guarantees this constancy. On arbitrarily high rational Legendre points in the checked family, every prime in a nonempty selection window admits data for which this common hull excludes the canonical $q$-region but contains an adelic region of the same global log-volume. [Hull and family theorems](MochizukiABC/LabelVolume.lean) · [Recovery errors](MochizukiABC/PilotRecovery.lean)

The ordinary Tate orders already decide some all-label comparisons. If every bad rational prime has a non-bad place above it in the field of moduli of degree $d$, the all-label inequality holds for $(\ell-1)/2\ge d(d-1)(2d-1)$. For $d=2$ it holds for every admissible $\ell$. The proof uses the product weights to bound the mass of tuples missing a non-bad place. On general fibers the same calculation bounds the difference of hull volumes by the spread of the normalized pole orders and the (Ind2) gain. [Mixed-fiber proof and spread bounds](MochizukiABC/LabelPoleOrders.lean) · [Quadratic example and implications for the published argument](../RESEARCH_DIRECTIONS.md#2-complete-the-strategy-with-a-new-arithmetic-estimate)

A geometric obstruction limits the rational-$j$ shortcut on Belyi covers. If a Belyi function $f$ avoids $0,1,\infty$ at a place of relative ramification index greater than three, its Legendre invariant $j(f)$ cannot descend as a function to the base. This applies to the Kummer–Fermat cover above a simple cusp. [Function-field proof](MochizukiABC/BelyiModuliDescent.lean) · [Implications for the rational reduction](../RESEARCH_DIRECTIONS.md#can-the-belyi-reduction-keep-the-two-hulls-equal)

### Bad-place shell evaluation, ramification, and obstructions

At every bad place, the Tate root and the prime-selection coprimality condition force $\ell$ to
divide the absolute ramification index. For an element $x$ of order $1/\ell$, the logarithm of
$1 + x$ has a unique term of largest norm. This gives a log-shell radius at least $1 - 1/\ell$,
including at wildly ramified places. Lean also computes the exact radius whenever the absolute
ramification index differs from every $p^j(p - 1)$. Summing over places gives the unconditional
estimate $M \ge (1 - 1/\ell) C$, where $C$ is the normalized tripodal log-conductor. Consequently
$Q \le 6C + E$ for $E \ge 0$ implies $\Delta \le (\ell + 9)E/24$. The stronger proposal to bound
the excess $Q - 6C$ by $o(h)$ on one selected prime per point is false on the full bounded-degree
family; the comparison that includes the field different uses the preceding bound for $M$.
[Local logarithm](MochizukiABC/WildShell.lean) · [Conductor estimate](MochizukiABC/BadShell.lean)

For genuine Legendre data with $\deg(x) \le \ell$, Lean evaluates every bad-place radius. Away from
$e = p - 1$, it is $1 + \mathbf 1_{p=2} + k - p^k/e$, where $k$ is the least index with
$p^k(p - 1) > e$. A breakpoint at a bad place forces $p \equiv 1 \pmod \ell$. At $e = p - 1$ the
radius is $1 - 1/e$, except that it is $1 - 2/e$ when the residue field has $p$ elements and
$\pi_w^{p-1}/p$ reduces to $-1$, with $\pi_w$ a uniformizer. This test comes from the leading
residue polynomial $b + \overline{\pi_w^{p-1}/p}\,b^p$ in the logarithm of a principal unit.
[Bad-place evaluation](MochizukiABC/BadShellEvaluation.lean) · [First-break residue test](MochizukiABC/BreakCriterion.lean)

For an explicit test of the conductor-only bound, take $u = 3^n/5^m$ with
$m = \lfloor\log_5(3^n)\rfloor$ and $\lambda(1 - \lambda) = u$. These degree-two points lie in a
single compactly bounded set with normalized conductor at most $\log 3 + \log 5$ and unbounded
height. For arbitrarily high points in this family every selected prime fails $Q \le 6C + h/2$.
[Quadratic counterexample](MochizukiABC/TateConductorObstruction.lean)

Ramified primes of good reduction provide an additional contribution. At
$p \ge [\mathbf Q(\lambda):\mathbf Q] + 2$ this includes the weighted average of
$(1 - 1/e_w)\log p$ in the field of the parameter, which equals the entire $p$-part of the
normalized logarithmic different. Lean adds this contribution to the bad-place bound for any finite
set of prime fibers with zero bad weight. This can certify the exact designated-label comparison
even when the signed sum over bad places is positive.
[Ramification away from the bad locus](MochizukiABC/RamifiedPoleComparison.lean)

In particular, on the degree-two family $\lambda(1 - \lambda) = 3^n/5^m$ above, one has
$B_x(u) > (1 - \varepsilon)h$ for every $0 < u \le Ch$ and a genuine admissible prime lies in
$[Ch/10, Ch]$ for arbitrarily high points (with prescribed $C, \varepsilon > 0$). The tripod field
is generated by a square root of $D_n = 5^{m \bmod 2}(5^m - 4 \cdot 3^n)$. For $n \ge 2$, a finite
set $S$ of primes $p \ge 7$ with odd $v_p(D_n)$ certifies the exact comparison at **every**
admissible auxiliary prime if $3^n \le 225 \prod_{p \in S} p$, and each point admits at least one
such auxiliary prime. At $n = 10$, $D_{10} = -13 \cdot 19^2 \cdot 47$ and $S = \{13, 47\}$ suffices
although $B_x(1) = 14\log 3 > 0$.
[Quadratic obstruction](MochizukiABC/QuadraticPoleBalance.lean) · [Ramified primes and the checked example](MochizukiABC/QuadraticRamification.lean)

### Pointwise growth, flexible prime windows, and signed pole balance

For a fixed Legendre point admitting one admissible auxiliary prime, the comparison holds at every
sufficiently large prime. Write $W$ for the sum of normalized local degrees at the bad places of
the field of moduli. The finite shells give $M \ge (\log\ell - 1)W$ and
$W \ge 1/[F_{\rm mod}:\mathbf Q]$. The Tate log-degree is bounded by the height of the fixed point.
In particular, $\log\ell \ge 1 + \deg(x)h(x)/6$ suffices at any admissible prime. For every
$B \ge 0$, all sufficiently large primes are admissible and satisfy $\Delta \le -B(\ell + 9)$. The
threshold depends on the point; the *abc* deduction requires a comparison with controlled height
error as the point varies. The missing estimate can now be restricted to points outside the exact
height range below that also fail the bad-place mass test at every selection.
[Local shell growth](MochizukiABC/LargeAuxiliaryShell.lean) · [Pointwise comparison](MochizukiABC/PointwiseComparison.lean) · [Residual estimate for ABC](MochizukiABC/AuxiliaryComparison.lean)

The prime may also be chosen outside the usual window. For any $t > 0$, every sufficiently high
point of a fixed compactly bounded set and bounded degree has a genuine admissible prime in
$[th/10, th]$. The Tate height omitted over $2$ and $\ell$ is at most $\eta h$ for any preassigned
$\eta > 0$ after raising the height threshold, and the local Tate orders over $\ell$ are bounded
independently of the point. A second selection theorem permits any prescribed lower endpoint
$u \ge \sqrt h$, with upper endpoint $20 \delta_d u \log(8 \delta_d u^2)$.
[Linear prime selection](MochizukiABC/LinearPrimeSelection.lean) · [Selection at arbitrary scales](MochizukiABC/FlexiblePrimeSelection.lean)

For the deduction from Theorem 1.10, let $s$ count the distinguished primes below its ramification
cutoff. The proof retains the quantity $3 + \log\ell + s\log(e^*\ell)$ before bounding $s$ by prime
counting. A single admissible prime per high point suffices if this quantity and $h - Q$ are at
most $th$, $1/\ell \le t$, and $\Delta \le th(\ell + 9)$ for each $t > 0$. The existence of such
primes is equivalent to the bounded-degree tripod height inequality. The earlier sufficient
pointwise threshold $\log\ell \ge 1 + \deg(x)h/6$ already forces this quantity above $h/6$.
[Height bound with the actual support](MochizukiABC/SupportComparison.lean) · [Transfer between two admissible primes](MochizukiABC/PrimeTransfer.lean)

For a primitive rational triple, one can choose an integer $j_p\ge 0$ independently at each retained bad prime and use the shell contribution $(1+j_p-p^{j_p}/\ell)\log p$. Its maximum occurs at the first $j_p$ with $(p-1)p^{j_p}\ge\ell$. Lean verifies the resulting comparison on Nitaj’s second abc–Szpiro triple at $\ell=47$ whenever its data are admissible. The two-term shell test alone is inconclusive on the same pair. [Finite test and checked example](MochizukiABC/RationalShellComparison.lean) · [Nitaj’s Table II](https://nitaj.users.lmno.cnrs.fr/abc.html)

For arbitrary initial data, the field-of-moduli orders of $j$ and $j-1728$ give a sufficient global test before (Ind2). The six-torsion and auxiliary-prime torsion force ramification at every odd pole. A good model forces further ramification at integral places. A worked example with $j=7^{-26}$ and $\ell=5$ needs the integral prime 71 to pass this test. For the ten rational Legendre invariants in Nitaj’s Table II, the pole contribution already pays the full comparison for every admissible prime and field. The full table uses exact Python integer arithmetic. [General theorem](MochizukiABC/IntegralModuliShell.lean) · [Rational example](MochizukiABC/RationalThreePoint.lean) · [Legendre bounds](MochizukiABC/RationalTorsionShell.lean) · [Table computation](../scripts/README.md#screening-all-ten-abc-szpiro-examples)

At residue characteristic at least five, the two elliptic-point orders characterize existence of a curve with that invariant and good reduction at one place. A single extension of degree at most six supplies one curve good at every integral place of residue characteristic at least five. The bound is sharp at $j=7/19$. When the field of moduli contains a Legendre parameter, the three-point estimate contributes zero at every prime where the invariant is integral throughout the fiber. [Good-reduction criteria and sharp degree](MochizukiABC/IntegralModuliReduction.lean)

For a primitive rational triple write $N = ab(a + b)$ and $v_p = v_p(N)$. The linear window
contains a prime giving the exact comparison whenever $8 p^{v_p} \le (th/10)^3$ for every odd
$p \mid N$ with $v_p > 3$. There is also a signed criterion that allows contributions at different
primes to cancel. At scale $u > 0$ set

$$
B(u)=\sum_{2\ne p\mid N}
\big[v_p\log p-3\max\{\log p,\log(u/2)\}\big].
$$

Fix $1/2 \le \alpha < 1$, a compactly bounded set, and $\varepsilon > 0$. There are $t, C > 0$ such
that every primitive positive triple in the set with $B(h^\alpha) \le th$ satisfies
$a + b \le C\,\mathrm{rad}(N)^{1+\varepsilon}$. In particular there are $c_0, C > 0$ for each fixed
compact set and $\varepsilon$ such that the same radical inequality holds whenever each odd prime
power with $v_p > 3$ satisfies $p^{v_p} \le c_0 h^3$. At unit scale
$B(1) = \log N - 3\log\mathrm{rad}(N) - (v_2 - 3)\log 2$, and for $u \ge 1$ one has
$0 \le B(1) - B(u) \le 3u$ for every triple. The unrestricted comparison in IUT III, Corollary 3.12
remains open here.
[Signed prime contributions](MochizukiABC/RationalShellBalance.lean) · [Radical inequality on the stated family](MochizukiABC/RationalPowerPrime.lean)

The same signed estimate holds over number fields. Write $B_x(u)$ for the weighted sum over odd
multiplicative places of the Legendre curve. A place above $p$ contributes its local degree divided
by the field degree, times

$$\frac{\mathrm{ord}_w(q_w)}{e_w}\log p
      - 6\max\{\log p,\log(u/2)\}.$$

At such a place the Tate order is exactly twice the integral cusp depth computed from $\lambda$ and
$1 - \lambda$. Across all finite places twice the degree-normalized sum of cusp proximities differs
from the Tate height by between $0$ and $8\log 2$. For a primitive positive rational triple the
identity $B_x(u) = 2B(u)$ holds at every scale.
[Cusp orders and global height](MochizukiABC/LegendreCuspOrder.lean) · [Rational specialization](MochizukiABC/RationalPoleBalance.lean)

For each compactly bounded $K$, degree bound $d$, and $\varepsilon > 0$, there are $t > 0$ and $C$
such that every $x$ in this family with $B_x(th/10) \le th$ satisfies
$h_{\rm can}(x) \le (1 + \varepsilon)(\mathrm{logDiff}(x) + \mathrm{logCond}(x)) + C$.
To deduce classical *abc* it suffices to show, for each $K$, each degree bound $d$, and every
$t > 0$, that all sufficiently high remaining points with $B_x(th/10) > th$ satisfy
$h \le 6(\mathrm{logDiff}(x) + \mathrm{logCond}(x)) + th$. When the excess is small,
Lean constructs an admissible prime in $[th/10, th]$.
[Local signed inequality](MochizukiABC/LocalPoleComparison.lean) · [Canonical height bound and residual implication](MochizukiABC/PoleComparisonReduction.lean)

At unit scale $B_x(1) = h - h_2 - 6R$, where $h_2$ is the dyadic contribution and $R$ is the
weighted odd radical. This radical descends exactly to the odd cusp places of $\mathbf Q(\lambda)$
and satisfies
$\mathrm{logCond}(x) - \log 2 \le R \le \mathrm{logCond}(x) + \mathrm{logDiff}(x)$,
including at wildly ramified places. For $u \ge 1$ the difference $B_x(1) - B_x(u)$ lies in
$[0, 6u]$.
[Descent of the weighted radical](MochizukiABC/OddTateRadical.lean) · [Scale dependence](MochizukiABC/TripodPoleBalance.lean)

### Unconditional exact comparisons, density-one bounds, and unbounded families

For every primitive positive triple $a + b = c > 9$, all sufficiently large primes yield genuine
data with the exact comparison. At any admissible prime $\ell$, a direct test uses the
multiplicities $v_p$ in $abc$: for every prime divisor $p$ other than $2$ and $\ell$, it suffices
that $v_p \le 3$ or $8p^{v_p} \le \ell^3$ (in particular $8c \le \ell^3$ suffices). The example
$2 + 3^{10}\cdot 109 = 23^5$ satisfies the exact comparison at every admissible $\ell \ge 373$,
although its Tate log-degree exceeds six times its conductor degree there.
[Rational admissibility](MochizukiABC/RationalAdmissibility.lean) · [Prime multiplicities and worked example](MochizukiABC/RationalShellComparison.lean)

Among all ordered primitive positive triples with $c \le X$, at most $8X^{11/6}$ have an admissible
prime where the designated-label comparison fails (proved by bounding the square divisors of $a$,
$b$, and $c$). In addition, the proportion of triples with a nonempty degree-one IUT IV selection
window in which every selected prime is admissible and gives the exact comparison tends to one.
This second result uses compact bounds at $2$ and at infinity to establish existence of selected
primes. The exceptional triples and the varying bounded-degree families still enter the uniform
problem.
[Power-saving exception bound](MochizukiABC/PilotDensity.lean) · [Density in the IUT IV window](MochizukiABC/SelectedPilotDensity.lean)

At rational points $\lambda = a/(a + b)$ with $a, b$ coprime and positive, Lean gives the exact
excess $2\sum_{p \in S} (v_p(ab(a + b)) - 3)\log p$, where $S$ consists of the prime divisors of
$ab(a + b)$ away from $2$ and $\ell$. The exact designated-label comparison follows if the part of
$ab(a + b)$ supported on $S$ is at most the cube of its radical. This holds when all retained
multiplicities are at most three, and also whenever $p = a + b$ is an odd prime distinct from
$\ell$, since the retained radical contains $p$ and $abp \le p^3$.
[Rational Tate degree and conductor](MochizukiABC/RationalLegendre.lean)

For arbitrarily large primes $p$, take $b = 4\lfloor p/8 \rfloor + 2$ and $a = p - b$. These
rational points lie in a single compactly bounded set and have $2\log p \le h \le 6\log p$. At
sufficiently large height the prime-selection window is nonempty and lies below $p$; its selected
primes give genuine initial $\Theta$-data satisfying the exact comparison.
[Unbounded family](MochizukiABC/PrimeFamily.lean) · [Rational heights](MochizukiABC/PrimeHeights.lean)

Cancellation also occurs on actual rational points of unbounded height in a fixed compact set. At
every scale $0 < u \le \exp(h/60)$ one odd prime contributes at least $h/12$ to $B(u)$ while
$B(u) \le -h/20$. Every admissible auxiliary prime gives the exact designated-label comparison on
these points.
[Prime-sum triples and cancellation](MochizukiABC/PrimeSumCancellation.lean)

The exact comparison holds in a range that allows a positive excess of canonical height. Write
$A = \mathrm{logDiff}(x) + \mathrm{logCond}(x)$. For fixed $K, d$ and sufficiently
large $h$, any selected prime $\ell$ with $h_{\rm can}(x) \le A + h/(6\ell)$ gives exact $q$-pilot
volume recovery in the unit-induced Kummer model and the designated-label inequality. The proof
retains the $1/\ell$ correction in the Gaussian coefficient and absorbs the omitted $\log(2\ell)$
conductor cost using the upper end of the selection window. For the implication to *abc* it now
suffices to bound the deficit at points where $h_{\rm can}(x) > A + h/(6\ell)$ at every selected
prime.
[Exact height range and residual implication](MochizukiABC/ExactHeightRange.lean)

### Arakelov sections and prime-product criteria

The comparison also has a formulation in terms of actual field elements. Let $Z$ be the arithmetic
divisor of the prescribed $q$-pilot minus the divisor of the designated theta-hull packet means
over the torsion field; its normalized degree is $-\Delta$. For every datum, there are a positive
integer $m$ and a constant $C$ such that for every $k \ge 1$ one can choose a single field element
whose principal divisor, added to $kmZ$, cancels every finite coefficient, while at each infinite
place the resulting coefficient lies within $C$ of $-km\Delta$ (via finiteness of the ideal class
group and Dirichlet's unit theorem). For rational $j$, one rational scalar already makes the
infinite coefficients of $mZ$ exactly $-m\Delta$ after the correction, with all finite coefficients
vanishing even when $\Delta = 0$. All designated labels give the same divisor. An unbounded family
of rational Legendre points admits effective representatives of this form although the original
$q$-region fails containment in the hull.
[Arakelov comparison](MochizukiABC/PilotSection.lean) · [Finite cancellation and archimedean bounds](MochizukiABC/PilotFiniteSection.lean) · [Rational sections and Legendre family](MochizukiABC/RationalPilotSection.lean)

A direct change of section also works on the $q$-pilot bundle before realification. For every monic
integer polynomial $P$ of positive degree $m$, multiplication by $P(j)$ cancels the bad-place
orders of its $2\ell m$-th tensor power. If $j = a/b$ in lowest terms with $b > 0$, one can take
$m = \varphi(b)$ and $P(j) = b^{-m}$. The product formula tracks the remaining finite and infinite
contributions; the sign of the global comparison still requires the estimate above.
[Change of section on the q-pilot](MochizukiABC/PilotPrincipal.lean)

There is also an exact prime-product test for the sign. Take any $m > 0$ for which $mZ$ has
integral finite orders $z_w$, put $d_K = [K_t:\mathbf Q]$, and write $N(w)$ for the residue field
size. The designated-label comparison is equivalent on this datum to

$$
  \frac{(\prod_w N(w)^{z_w})^{-8}}{2^{m d_K(\ell+1)}}\;\le\;
  \pi^{2m d_K(\ell+5)}.
$$

For the implication to *abc*, one may replace $\pi$ by a fixed positive rational base on the right,
chosen for each compact set and degree bound. It suffices to prove that rational inequality at one
selected prime for each sufficiently high point outside the exact range. The change in the deficit
threshold is $(\ell + 5)\log(b/\pi)/4$ for base $b$. The uniform norm-product estimate remains
open.
[Prime-product identity](MochizukiABC/PilotPrimeProduct.lean) · [Rational bound sufficient for abc](MochizukiABC/PrimeProductBound.lean)

### Kummer transports, canonical containment failure, and local volume compensation

On an explicit unbounded family, the canonical input region fails containment even though its
log-volume is attained inside every single-label theta hull. Take $a = 5p^8$ or $7p^8$ and $a + b$
prime between $10p^8$ and $20p^8$, choosing the coefficient of $p^8$ so that $b$ is exactly twice
an odd integer. At arbitrarily large heights the prime $p$ exceeds the torsion-field degree bound
for every selected $\ell$, and the final capsule over $p$ excludes the canonical $q$-region for
every choice of label. A different region of the same log-volume exists in each hull and is fixed
by holomorphic hulling. On these same points a single choice of the third indeterminacy, made
before the vertices or Kummer data are chosen, gives exactly the input log-volume after every
permitted transport in the unit-induced lattice model.
[Unbounded family and witnesses](MochizukiABC/CanonicalFamily.lean) · [Local containment criterion](MochizukiABC/CanonicalInput.lean) · [Equal-volume approximation from IUT III, Remark 3.9.5(iv)](MochizukiABC/HullApproximant.lean)

The condition that a genuine adelic region recover the $q$-pilot volume to tolerance
$t h(\ell + 9)$ on one selected prime per high point is equivalent to the same compact
bounded-degree height inequality. The smallest absolute error in recovering the $q$-pilot volume
from an adelic region in the designated hull is $\max(0, \Delta)$ and is attained. In the
unit-induced Kummer lattice model, the minimum over actual transported outputs is
$\max(0, \Delta + G)$ for each choice of links. One explicit archimedean contraction of the maximal
log-shell hull attains this minimum simultaneously for all transports and preserves every finite
packet. With $A = \mathrm{logDiff}(x) + \mathrm{logCond}(x)$, the signed deficits
$4\Delta/(\ell + 5)$ and $4(\Delta + G)/(\ell + 5)$ both equal $h_{\rm can}(x) - A + o(h)$. Thus
the normalized minimum transport error is $\max(0, h_{\rm can}(x) - A) + o(h)$, uniformly over the
selection window for fixed $K, d$.
[Signed estimates](MochizukiABC/HeightShortfall.lean) · [Common optimal input](MochizukiABC/OptimalInput.lean) · [Minimum transport error](MochizukiABC/OptimalHeightError.lean)

Within the multiplicative scaling model, every log-shell-compatible identification fixes the
canonical $q$-region and each admissible holomorphic hull as sets. This proves that transported
algorithm outputs land in their designated hulls. On arbitrarily high rational points the
$q$-region itself lies outside those hulls although another representative realizes its exact
volume. The general argument still needs recovery of the prescribed volume.
[Transport and exact-volume examples](MochizukiABC/PilotTransport.lean)

For full Kummer transports, the archimedean factor maps preserve the marked $q$-region and each
designated theta-image hull as sets. If actual outputs can reach the fixed $q$-volume from below to
within every positive tolerance, a single explicit input realizes that volume exactly for every
pair of vertices (the approximating choices may vary with the tolerance). The uniform existence of
sufficiently accurate outputs on the required Legendre data remains the missing arithmetic step.
[Archimedean hulls](MochizukiABC/ArchPilotTransport.lean) · [Recovery and the implication to abc](MochizukiABC/FullPilotRecovery.lean)

The distinction between global and local approximation is visible on arbitrarily high rational
points. Global degree is recovered exactly on these data, yet every equal-degree witness loses
positive log-volume at a finite tuple and gains it at a different tuple. For each such datum the
total weighted loss has a strictly positive lower bound, uniform over label choices. A sequence of
witnesses can therefore recover the marked global degree even when their component volumes cannot
converge to the marked ones in weighted total loss.
[Positive and negative component changes](MochizukiABC/PilotVolumeCompensation.lean)

---

## Results and where to work

| Question | Lean entry point | What it provides |
|---|---|---|
| What would suffice for integer *abc*? | [Reduction](MochizukiABC/Reduction.lean), `abc_of_variant` | A proof from the designated-label inequality through the tripod height bounds to the shared arithmetic target. The proof of the variant stays open. |
| Can a proof in another pilot model be reused? | [Reduction](MochizukiABC/Reduction.lean), `variant_iff_signedPilots` and `abc_of_containmentModels` | An exact sign conversion on the arithmetic volumes, and a transfer from a containment model given comparisons to both actual pilot volumes for each datum. The model includes its containment hypothesis. |
| Can local estimates be assembled? | [Component bounds](MochizukiABC/ComponentBounds.lean), [Reduction](MochizukiABC/Reduction.lean) | Lower and upper component bounds propagate through the packet weights, finite-support place sum, and procession average. `variant_of_componentBounds` supplies nonempty integral components on the genuine datum. The local lower estimates and the $q$-pilot comparison are the remaining inputs to this route. |
| How does the extended-real pilot model feed the real comparison? | [Hull argument](MochizukiABC/Hull.lean), `signedComparison_of_outputMembership` | The ABC3 output-set description and $q$-pilot membership imply the signed comparison once both ends are compared with the finite arithmetic volumes. |
| What goes wrong when one drops the local comparison? | [Hull argument](MochizukiABC/Hull.lean), [profile countermodel](vendor/Urahigashi/M3/relative/ActualValuePartProfileIndependence.lean) | Nonnegative weighted placewise bounds suffice in the abstract hull model. At $\ell = 7$ Urahigashi gives compatible unit-side data with aggregate theta volume $-14/3$ and $q$-volume $-1$. This tests a weakening of the model's hypotheses. |
| Is the Gaussian normalization the same in the Joshi comparison? | [Gaussian scaling](MochizukiABC/Gaussian.lean), `processionFactor_eq` | The averages agree at every procession length. For length $\ge 2$ and $0 < q < 1$ the bare rescaled $q$-volume fails the required inequality. The actual theta hull has additional structure. |
| Do the label types in IUT I match? | [Label groups](MochizukiABC/Labels.lean), `labelEquiv`, `prototypeLabelEquiv` | Multiplicative equivalences between the unit labels modulo sign in three projects. |
| Does the formalized Theorem 3.11 package decide Step (xi)? | [Step (xi) models](vendor/iut/Iut/WallEquiv/NonDerivable.lean), `nonDerivability` | The package has models satisfying Step (xi) and models violating it. A proof on every genuine initial datum would imply *abc*. The independence result is about the abstract package. |
| Do the 2019–2020 revisions (distinct real lines, $\bar{\wedge}$-quotient, $\det_{\otimes M}$, toy model, Remark 3.10.2 diagram) resolve Step (xi)? | [Step (xi) audit](MochizukiABC/StepXIAudit.lean), `iut_stepXI_audit_master`, `exists_remark3102_extended_fails` | 56 audited declarations formalizing Remarks 2.4.2, 3.9.5, 3.10.2, 3.11.1(iii), 3.12.1(ii), and 3.12.2(ii), showing these algebraic and diagrammatic hypotheses still do not derive Step (xi) ([full report](../STEP_XI_AUDIT.md)). |
| Which formulations of *abc* agree? | [Arithmetic](MochizukiABC/Arithmetic.lean), [Reduction](MochizukiABC/Reduction.lean) | The strict and non-strict bounds, finite exceptional triples, and the logarithmic bound are equivalent. The variant also implies symmetric integer *abc* and finiteness of the triples of quality exceeding $1 + \varepsilon$. |
| How does a finite numerical search relate to *abc*? | [Exceptional triples](MochizukiABC/Exceptions.lean), `abc_iff_boundedExceptionCount` | The change $\delta = \varepsilon/(1+\varepsilon)$ identifies the exception thresholds. Classical *abc* is equivalent to a bound on the number of exceptions independent of the search box, for each $\varepsilon > 0$. |
| How does the geometric statement compare? | [Rational Vojta comparison](compare/iutlean/CompareVojta.lean), `abc_iff_rationalVojta` | An equivalence with the height/conductor bound on rational points of the projective line minus $0$, $1$, and $\infty$. The general bounded-degree Vojta statement has a wider domain. |
| Which explicit estimates agree? | [Explicit estimates](MochizukiABC/ExplicitEstimates.lean), `explicit54_iff` | Two independent implementations of Theorem 5.4 have equivalent conclusions for every $\varepsilon$. The numerical derivation `explicitEstimates` requires the prime estimate and the per-curve inputs, and assumes $0 < \varepsilon \le 1$. |

For work on the disputed step, start at `variant_of_componentBounds` or `abc_of_signedPilots` and
fix an arbitrary `D : Iut.InitialThetaData.{0}`, or see the proof and counterexample projects in
[RESEARCH_DIRECTIONS.md](../RESEARCH_DIRECTIONS.md). A proposed witness has to realize the $q$-pilot
lower bound on that same `D` and use its designated-label theta hull. A toy datum, a bound in the
opposite direction, or a proof on just one `D` leaves a quantifier or inequality in the Lean goal
outstanding. The paper-to-code identification of these objects remains a mathematical question.
[Concrete construction](vendor/iut/Iut/Concrete/ThetaRegion.lean) · [Step (xi) audit report](../STEP_XI_AUDIT.md) · [Project LANA interim report](https://github.com/katobungen/LANA_report_202607/blob/293bdd89463473ae13d40834d70fb4b7ba81da1f/LANA_report_202607.tex)

The survey records the origin and license of the reused files, the projects on different
interfaces, and the published work for which code was unavailable.
[Sources and integration decisions](SOURCES.md)

The marked prime-strip recovers the input at every genuine datum after dividing the local generator degrees by the relative completion degrees. The ordinary normalized degree of the raw negative divisor is at most $-\ell|\log q|$. [Prime-strip calculation](MochizukiABC/PrimeStripPilot.lean) · [Scope in Step (xi-e)](../RESEARCH_DIRECTIONS.md#what-the-prime-strip-isomorphism-preserves)

The corrected divisor pulls back coefficient by coefficient to the input on the torsion field. The rational packet average preserves that divisor exactly if the Tate orders are constant above each rational prime. On a mixed fiber equality of divisors fails even for unrestricted packets. [Divisor and packet comparison](MochizukiABC/PrimeStripPacket.lean)

The determinant of multiplication over any chosen tensor factor recovers the finite hull degree after restriction to the rational prime. Fixing its base place retains the local coefficient of a line in that factor and averages a line in any other factor. [Determinant](MochizukiABC/PacketDeterminant.lean) · [Base-label formulas](MochizukiABC/BaseLabel.lean)

On an unbounded rational Legendre family, every adelic region in the all-label hull has strictly smaller procession mean than the input at a specified prime. Some adelic region in the same hull attains the total input log-volume. A principal correction on a degree-one field of moduli has an explicit necessary order at each place of the torsion field over a prime with a deficit. [Local deficit and global recovery](MochizukiABC/LocalPilotComparison.lean)

A common positive tensor power works at every finite place for the relative determinants in a datum. The local output takes a base scalar to that power and gives the fixed-place weighted mean after normalization. Averaging over the base place restores the full designated packet reading. On the unbounded rational family the primewise shortfall exceeds $h(x)(\ell+9)/7560$ throughout the selection window. [Weighted determinant](MochizukiABC/WeightedPacketDeterminant.lean) · [Failure of uniform primewise approximation](MochizukiABC/LocalPilotComparison.lean)

Holding the base place fixed gives a divisor on the field of moduli. With matching carrier and base labels it recovers the marked input at every place. A positive power of the designated hull divisor has integral finite coefficients. A scalar from the field of moduli can cancel every finite coefficient of the comparison on a power. The archimedean cost per power tends to the signed surplus. [Place-by-place comparison](MochizukiABC/BasePlaceDivisor.lean)

For a fixed full Kummer transport, one (Ind3) input realizes prescribed global capsule readings exactly when each reading is below or equal to its capsule's explicit upper endpoint. On a seventh-power family of arbitrarily high rational points, the last capsule falls short of the input by more than $h(x)(\ell+9)/2000$ even in the full all-label hull. Any region recovering the mean there must have a positive reading greater than $h(x)/8000$ in another capsule. [Capsule range](MochizukiABC/CapsuleRecovery.lean) · [Family and compensation](MochizukiABC/CapsuleFamily.lean)

For $x=u^7/v^7$ with $v\ge64$, $4(v^7-u^7)\ge v^7$, $0<u<v$, and $uv(v^7-u^7)$ squarefree, the averaged comparison holds and the signed designated hull is strictly positive at every admissible auxiliary prime. With both balance inequalities, fixed residues modulo four and sufficiently large $v$, the model recovers the mean and misses the last capsule on the same data. Lean checks the implication from these elementary inputs. Greaves's squarefree-value theorem supplies unbounded examples as detailed in the research directions. [Averaged comparison](MochizukiABC/SeventhPowerComparison.lean) · [Existence argument](../RESEARCH_DIRECTIONS.md#1-recover-the-comparison-from-the-published-argument)
