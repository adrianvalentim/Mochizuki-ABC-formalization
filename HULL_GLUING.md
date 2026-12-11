# What must glue in IUT III, Remark 3.9.5(ix)?

**The three pieces of data in (cQ3), p. 142, admit every global degree.** This holds even with the local determinant objects, their maps to the hull, the Galois groups and unit actions fixed. The localization isomorphisms in the third item compare objects. For a degree bound, the local maps to the hull need an additional compatibility. In the realified divisor model there is an exact test for that compatibility.

This gives a counterexample to deriving the volume restriction from the stated category of collections. A particular algorithm could give much more than an object of that category. The counterexample does not assert that an arbitrary collection is an image of the theta pilot.

## The data in the paper

Fix the initial data, columns, horizontal gluing and output hull. Let $H$ be the **line** given by the weighted, reference-corrected determinant of the hull at the positive power $M$ in (Ob3). Use the sign where a line associated to a region has degree equal to its signed log-volume up to a common positive normalization. In particular, enlarging the region increases the degree. Write $H_v$ for the corresponding local lines. We can take $M$ sufficiently divisible as in (Ob3-2). Keep all this data fixed throughout the test.

* [IUT III, pp. 129–131, (v)–(vi)](pdf/IUTch-III.pdf#page=129) identifies the elements of a subset and leaves points outside it separate. [Pages 134–135, (Ob5)](pdf/IUTch-III.pdf#page=134) discuss compatibility of this operation on the hull, its determinant and the log-volume. On the degree line with endpoint $b=\deg H$, the equivalence relation is the kernel of $t\mapsto\max(t,b)$.
* [Pages 141–142, (cQ3)](pdf/IUTch-III.pdf#page=141) specify a local object $L_v$ with the orbit under $\mathrm{Aut}(H_v)$ of a linear arrow $s_v:L_v\to H_v$, a global object $X$, and isomorphisms $L_v^{\mathrm{rlf}}\simeq X|_v$. Morphisms of collections have to respect the data. The list contains **no global structure arrow** $X\to H$ and no requirement that the $s_v$ be the localizations of one. In item 3 the PDF says *realification*. The repository's Markdown transcription previously read *realization*.
* [Pages 143–144](pdf/IUTch-III.pdf#page=143) use (cQ3) and (cQ4) in describing the closed loop before the final log-volume operation. [Step (xi-e)–(xi-f), p. 184](pdf/IUTch-III.pdf#page=184) needs the input reading to lie in the specified lower ray. This last assertion is stronger than the assertion that the two readings lie in one ordered group.

## An object with any prescribed global degree

In the local realification at the same base object, write $x,y$ for divisor coordinates in units related by the given local identification. In the additive notation of [Frd I, Theorem 5.2 and Proposition 5.3](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Geometry%20of%20Frobenioids%20I.pdf), a linear arrow over the identity has equation

$$
x+d=y+u,\qquad d\ge 0.
$$

Here $d$ is the effective divisor of the arrow. The realified rational functions $u$ run through the real span of the principal divisors. Locally this is the entire real line. At a finite place one nonzero valuation suffices, supplied by the split generator. At an infinite place use the radial coordinate. In particular $d=0$ and $u=x-y$ give an isomorphism. The inverse has parameter $-u$. Globally the product formula requires a realified principal divisor to have degree zero. [IUT II, Definition 4.9(ii)–(viii)](pdf/IUTch-II.pdf#page=155) · [Frd II, Example 5.6(iii)–(iv)](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Geometry%20of%20Frobenioids%20II.pdf#page=63)

Now take $L_v=H_v$ with the orbit of the identity at **every** place, before realification. Keep the original actions, base objects and all pullbacks. Take any global line $X$. For each $v$, choose the above isomorphism from the realification of $H_v$ to $X|_v$. Only finitely many coordinates need changing. This supplies all three items of (lc-gl). Even restricting the local objects to hull approximants as suggested on p. 141 permits the hull itself by [Remark 3.9.5(iv)](pdf/IUTch-III.pdf#page=128). The choices of $X$ have all real degrees by varying a single archimedean coefficient.

For $b<0$, take $\deg X=b/2$. Both degrees are negative, yet a global linear arrow $X\to H$ is impossible since its effective divisor would have degree $b/2<0$. This is a counterexample within the sign convention used in the proof. The number $b/2$ is a test degree, with no assertion that it equals the degree of the given input.

## Even a compatible arrow can cross the endpoint

One might retain morphisms and only ask for invariance after identifying endpoints of compatible arrows of collections. Here is a test involving one good finite place. It works **before** passing to the local realifications.

Choose a good place $v$ above a rational prime $p$ completely split in the normal closure of the number fields. There are infinitely many such primes by the completely split case of Chebotarev. Exclude the finite exceptional support. Use divisor coordinates in which $[v]$ localizes to one step at $v$. Equivalently use the inverse image of the positive local generator under the given realified localization isomorphism. Write $c=\deg[v]>0$. By [IUT I, Example 3.3(i)](pdf/IUTch-I.pdf#page=78) the splitting is given by $p$. The split version with units modulo torsion is in [IUT II, Definition 4.9(iv)](pdf/IUTch-II.pdf#page=156).

Take $X=H+[v]$ in additive notation. There is a linear arrow $f:H\to X$ with zero divisor $[v]$ and rational function parameter zero. At every place take the same local object $H_w$ for both collections.

| | Collection $A$ | Collection $B$ |
|---|---|---|
| Global object | $H$ | $X$ |
| Local structure map to $H_v$ | multiplication by $p$ | identity |
| Local identification at $v$ | original | isomorphism to $X|_v$ |
| Structure maps away from $v$ | identity | identity |

Take the orbit of each displayed structure map as required. The local part of $A\to B$ is multiplication by $p$ at $v$ and identity elsewhere. This respects the structure maps, including their orbits. Multiplication by the split element commutes with units and with the Galois action, and is compatible with pullback. For the localization square, write $h$ for the coordinate of $H_v$. The local endomorphism has $(d,u)=(1,1)$, the identification from $h$ to $h+1$ has $(0,-1)$, and the composite has $(1,0)$, exactly the restriction of $f$. The other squares commute by construction.

The two global degrees are $b$ and $b+c$. For the negative branch, take the common determinant power sufficiently divisible at the start so that $b<-c$. Dividing both readings by the common power preserves the strict crossing. The first collection has global line $H$ with a **nonidentity** local structure map. It must be distinguished from the collection of $H$ with the identity maps.

Thus a function on the underlying global lines which identifies the endpoints of all such arrows cannot give the lower-ray quotient. More generally, in the realified model every linear arrow lifts by putting its localizations ahead of local isomorphisms to the fixed target. The resulting function is constant since the degrees are totally ordered. This is a test of descent. A formal pair of categories can be retained without imposing this identification. In that case one must explain what information in the pair selects the lower ray.

## Keeping the component of the distinguished hull

Write $E$ for the effective divisor made of the local zero divisors of the $s_v$, transported into global coordinates. Work with finite support, which suffices for all the examples. Realification kills unit choices, and the localization isomorphisms have zero divisor. Set

$$
t(X,E)=\deg X+\deg E.
$$

For a compatible arrow from $(X,E)$ to $(Y,F)$ the global arrow $f$ has degree one in the Frobenius grading, since both structure arrows do. Its zero divisor satisfies $E=F+\mathrm{Div}(f)$. Thus $t$ is constant along arrows and along zigzags. In the example above both objects have $t=b+c$. The distinguished collection $(H,0)$ has $t=b$.

Conversely, in the realified divisor model, $t(X,E)=b$ implies $X+E-H$ is a realified principal divisor, by the number-field degree theorem. Use this as rational function parameter to obtain $X\to H$ with divisor $E$. Its localizations are the given arrows since, between fixed endpoints, the local divisor uniquely determines a linear arrow after realification. Consequently

$$
(X,E)\text{ is connected to }(H,0)
\quad\Longleftrightarrow\quad
\deg X+\deg E=b.
$$

Existence of *some* such lift of $X$ is equivalent to $\deg X\le b$. Necessity also applies to any compatible zigzag before realification. Sufficiency here is proved after realification and does not produce an IUT algorithm.

## Application to the marked input

[HullGluing.lean](lean/MochizukiABC/HullGluing.lean) uses the global realified Frobenioid of $F_{\mathrm{mod}}$ and the realified local models over fixed base objects. Its `Collection` records the normal form after transporting along the localization isomorphisms. The ordinary line with signed degree is dual to the repository's measured lattice divisor. For any positive common power $m$, any marked strip and any choices of base labels, `input_reading` and `hull_reading` give normalized degrees $-ma$ and $mR_{\mathrm{des}}$ on the *same datum*.

* `arbitrary_degree`, `negative_crossing` and `no_ray_descent` verify the failures above after realification.
* `component_iff` and `glues_iff` prove the exact obstruction and construct the global arrow when it vanishes.
* `input_isoLift_outside` proves that the all-isomorphism lift of the actual input always lies outside the distinguished component. It uses the fact that [the readings differ](lean/MochizukiABC/HullMetric.lean), regardless of their order.
* `input_component_iff_variant` proves that existence of a lift in the distinguished component is equivalent to `Corollary312Variant`. This is the designated packet calculation. The categorical test itself applies to any fixed hull determinant.

Mochizuki's [later description, pp. 154–156](https://www.kurims.kyoto-u.ac.jp/~motizuki/Essential%20Logical%20Structure%20of%20Inter-universal%20Teichmuller%20Theory.pdf#page=154) keeps the original gluing fixed and explains closure as reaching the same container. The test changes neither the gluing nor the hull. It isolates the extra work required for the claimed engulfment. An argument that uses only the existence of the displayed local-global collections loses the degree bound. An argument that retains local maps gluing to the distinguished target must obtain that compatibility from the earlier construction, or prove the required bound another way. No operation on the actual theta images is asserted to produce the auxiliary line $X$ in the counterexample.

## What does the full strip isomorphism do to the scale?

[IUT III, Remark 2.4.2(iii)–(vi)](markdown/IUTch-III.md?plain=1#L1842) allows different negative marks in one ordered Picard group. To test how much a *fixed* isomorphism tells us, take the repository's full `FRlfBlackStrip` over any initial datum $D$. Let $t<0$ be the normalized degree of the raw marked line in the standard model. For each $x<0$ use the same global category with identification to that model given by multiplying divisors by $t/x$. Leave all local data, including Galois actions, units and the local maps in **model coordinates**, unchanged. A line of ordinary normalized degree $x$ now represents the mark.

Every strip isomorphism $f$ between the presentations for $x$ and $y$ satisfies

$$
\frac{t}{y}\deg(fL)=\frac{t}{x}\deg(L),
\qquad
\deg(fL)=\frac{y}{x}\deg(L)
$$

for every line $L$, where degrees are measured before the identifications. This follows by applying degree to the commuting isomorphism with the common model. Such links exist with the identity on all local data. Taking the same link at each level of an integer-indexed sequence and shifting both sequences by one preserves the formula. In fact the squares commute in degree for *all* choices of the horizontal and vertical isomorphisms between these presentations. Fixing a link removes freedom to vary its multiplier, but gives no equation setting that multiplier to one.

Take $x=-|\log q|$. Let $R$ be the reading of the designated theta hull. In [`MarkedScale.lean`](lean/MochizukiABC/MarkedScale.lean), `linked_range` proves that the negative $y$ obtainable from holomorphic subregions, with every finite packet fixed and the input carried to the measured output up to isomorphism, are **exactly** those with $y\le R$. Indeed the archimedean radii can decrease the reading by any nonnegative amount. Thus even an entire lower ray strictly below $x$ supports such links. It is only a subfamily. The whole family contains $x$ precisely if $x\le R$. By `calibration_iff_variant`, asking that even one such link preserve ordinary degree on one line of nonzero degree is equivalent to that same comparison.

The construction changes the identification between a presentation and the model. All automorphisms in a single fixed presentation preserve degree. The calculation isolates the role of the identification in [Steps 4–8 of the later explanation](https://www.kurims.kyoto-u.ac.jp/~motizuki/Essential%20Logical%20Structure%20of%20Inter-universal%20Teichmuller%20Theory.pdf#page=151). It does not show that the six-arrow evaluation produces arbitrary identifications or that its full set of possible outputs omits $x$. The [local normalization of the input](RESEARCH_DIRECTIONS.md#what-the-prime-strip-isomorphism-preserves) is a separate question.
