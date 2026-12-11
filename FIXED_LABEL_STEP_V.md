# Testing Step (v) with the label and the place fixed

In [IUT IV, Theorem 1.10, Step (v)](pdf/IUTch-IV.pdf#page=27), a lattice estimate involving the maximal order is applied to possible images in a tensor of log-shells. The following calculation tests that passage. It uses one place, $j=1$, and the identity permutation of the labels. There are two levels of obstruction.

1. Multiplying actual principal-unit logarithms by the theta scalar can escape the intermediate lattice in the proof, even before any automorphism.
2. Allowing the action of the underlying local absolute Galois group **automorphisms** on the resulting tensor can make its holomorphic hull exceed the first explicit numerical upper bound on p. 28. One automorphism is used in both factors.

The second calculation concerns the bound **before** the relaxation using (R4). The resulting lower bound is smaller than that relaxation. Neither calculation refutes the final inequality of Theorem 1.10.

## The exact membership question

Write $L=K_{\underline v}$, $P=\log(1+\mathfrak m_L)=\log\mathcal O_L^\times$, $r=\underline q_{\underline v}$, and $F_g$ for the additive comparison induced via local reciprocity and logarithm by $g\in\mathrm{Aut}(G_L)$. Consider these sets in $L\otimes_{\mathbb Q_7} L$:

$$
S_0=\{x\otimes ry:x,y\in P\},\qquad
S_1=\bigcup_g(F_g\otimes F_g)S_0 .
$$

We show $S_0$ escapes the indicated intermediate lattice and the hull of $S_1$ exceeds the indicated component bound. Both sets fit the repository's designated-position model. Indeed $P\subseteq W=7^{-1}P$, $F_g$ preserves $W$, and the model allows factorwise lattice automorphisms after multiplication. Here are the separate questions for the papers.

* [III, Remark 1.2.2(i),(iii)](markdown/IUTch-III.md?plain=1#L750) gives the two inclusions $\mathcal O_L\subseteq W$ and $P\subseteq W$. The second comes from one log-link applied to units. [Proposition 3.5(ii)(a)](markdown/IUTch-III.md?plain=1#L2192) includes the tensors of such images. [Part (c)](markdown/IUTch-III.md?plain=1#L2222) and [Theorem 3.11(i)(b)](markdown/IUTch-III.md?plain=1#L3334) give a multiplicative action of the splitting monoid on the rational packet. Applying its generator to this tensor gives $S_0$. The [Introduction, pp. 17–18](markdown/IUTch-III.md?plain=1#L303) describes the pilot via an action on log-shells and the passage through the full log-Kummer correspondence. Is every such evaluation counted in the set of possible images of the **object** in Corollary 3.12? For instance, taking only the native fractional ideal and acting on integral inputs gives a different test. In this example the logarithms at issue are nonintegral.
* [I, Definition 4.1(iii)–(iv)](markdown/IUTch-I.md?plain=1#L2002) and [Definition 4.10](markdown/IUTch-I.md?plain=1#L2580) allow local equivalences in the underlying mono-analytic procession. [III, Theorem 3.11(i), (Ind1)](markdown/IUTch-III.md?plain=1#L3363) uses that procession. The comparisons below give representatives at the chosen place, extended by the identity elsewhere. They change the identification of the underlying group. They are **not** claimed to be elements of the fixed-group $\mathrm{Ism}$ of [(Ind2)](markdown/IUTch-II.md?plain=1#L818), or automorphisms of the original holomorphic curve. Does the union include their transports of the multiplied samples in a fixed target ring? A common change of coordinates transporting the target ring too would not give that conclusion.

Thus the calculation tests a specific assertion about the domain on which the argument is valid. An upper inclusion in $W$, on its own, cannot imply membership in the possible-image set. Conversely, the upper inclusion and preservation of $W$ are insufficient to deduce the printed component estimate, even for $S_1$.

## Initial theta data

Use $p=7$, $e=\ell=121060843$, $a=7^{15}$, $E:y^2=t(t-1)(t-a)$. Here $e$ denotes the absolute ramification index at 7 in $K$, as verified below. Both the moduli and tripodal fields are $\mathbb Q$. Take $F=\mathbb Q(i,E[15])$ and $K=F(E[\ell])$. For [I, Definition 3.1](markdown/IUTch-I.md?plain=1#L1188) and [IV, Theorem 1.10](markdown/IUTch-IV.md?plain=1#L473) the checks are as follows.

* The Legendre invariant is $256(a^2-a+1)^3/(a^2(a-1)^2)$. It is nonintegral at 7 and exceeds the [exceptional core values](lean/vendor/iut/Iut/Anabelian/CoreOfJ.lean). The prescribed Galois field $F$ has degree dividing $2\cdot48\cdot480$, prime to $\ell$. The full torsion levels give semistable reduction as in IV, Proposition 1.8(v).
* Mark all odd poles. The order at 7 is 30, and $a-1=2\cdot3^2\cdot19\cdot31\cdot2801\cdot159871$. The other odd pole orders are twice the respective multiplicities. No marked residue characteristic or pole order is divisible by $\ell$, including after base change to $F$. The Legendre discriminant gives good reduction at every other odd prime.
* At 5 the parameter reduces to 3 and the curve has four points. The Frobenius polynomial $X^2-2X+5$ has discriminant $-16$, a nonsquare since $\ell\equiv3\bmod4$. At 7 the nonzero Tate inertia transvection and its Frobenius conjugate have distinct fixed lines. Their powers generate $\mathrm{SL}_2(\mathbb F_\ell)$, and both lie in the subgroup over $F$ by the prime-to-$\ell$ degree. Choose the cover, cusp and section by aligning the local Tate quotients and their generators separately, as in the [split-prime construction](MIXED_PRIME_STEP_V.md#a-datum-for-the-arithmetic-hypotheses).
* Locally at 7 the split extension for multiplicative reduction is at most unramified quadratic. The prime-to-7 torsion over the maximal unramified extension is obtained from roots of the Tate period of order 30. Thus the ramification index is $15\ell/\gcd(15\ell,30)=\ell$, prime to 7. Write $v(7)=e$ for the integer valuation. We have $v(r)=15$ and normalized different $(e-1)/e$. The residue degree $f$ is even since $i\in L$ and $7\equiv3\bmod4$. Also $\mu_\ell\subset L$ implies $7^f\ge\ell+1$, hence $f>9$. Finally $\mu_7\not\subset L$ since $6\nmid e$.

## The missing valuation

Put $N=7^9$, $s=N-9e$. For $v(z)=m>0$,
$$
v(\log(1+z))=\min_{j\ge0}(7^j m-je).
$$
Indeed among all terms whose denominator has order $j$ at 7, the unique least valuation is that of the term numbered $7^j$. The consecutive differences of these least valuations are $6\cdot7^jm-e$. They change sign without vanishing, since $e$ is odd. The minimizing index is at most nine since $6N>e$. In particular a depth-one input gives $s$, the minimum for all nonzero logarithms.

No logarithm has order $N+15-e$. To check this, a minimizing index $j=0$ would give positive order. Index 1 would require $7m=N+15$, impossible modulo 7. For $j\ge2$, minimality requires $7^jm<7e/6$ whereas equality with the proposed order gives $7^jm=N+15+(j-1)e>7e/6$.

Consequently for any $y=\log(1+z)$ with $v(z)=1$,
$$
7^8ry\notin P,\qquad 7^9ry\in P\setminus7P.
$$
The positive assertion follows from $v(7^9ry)=N+15>e/6$, in the exponential convergence range. These tests are independent of the choice of root $r$.

For $I=\{0,1\}$, [IV, Propositions 1.2 and 1.4(iii)](markdown/IUTch-IV.md?plain=1#L157) give $a_i=\lceil e/5\rceil/e$ and the exponent
$$
\left\lfloor\frac{15}{e}-\frac{2(e-1)}e-2\frac{\lceil e/5\rceil}e\right\rfloor=-3.
$$
Take a logarithm $x$ of order $s$. It is primitive in the free $\mathbb Z_7$-lattice $P$ by minimality. If $x\otimes ry$ belonged to $7^{-3}(P\otimes_{\mathbb Z_7}P)$, applying a $\mathbb Z_7$-linear functional on $P$ taking $x$ to 1, extended rationally, would give $7^3ry\in P$, contrary to $7^8ry\notin P$. This is a failure of the proposed use of the lattice in Step (v). Proposition 1.4(iii) itself has a different source, the scaled maximal order.

## An actual local group automorphism

Let $d=ef$, $V=P/7P$. The logarithm identifies principal units with $P$, since no nontrivial 7-power root of unity lies in $L$. Thus $V$ has dimension $d$ over $\mathbb F_7$. Consider two subspaces.

* $A$ is the image in $V$ of $7^9rP$. This is defined since $v(7^9rP)\ge N+15>e/6$. Its dimension is at least $f$. Choose lifts of an $\mathbb F_7$-basis of the residue field, multiply each by a uniformizer and take the logarithms of one plus those products. Any linear combination with coefficients in $\{0,\ldots,6\}$, not all zero, is the logarithm of a depth-one unit, by multiplying the corresponding powers modulo $\mathfrak m_L^2$. The missing valuation test shows the resulting classes after multiplication by $7^9r$ are independent.
* $B$ consists of classes of elements of order strictly greater than $s$, including the zero class. It has codimension $f$. Reduction of the leading coefficient at order $s$ kills $7P$. On depth-one units the leading coefficient of the logarithm is a fixed nonzero scalar times the $7^9$-th power of the leading coefficient of $z$, surjective on the residue field.

Use the [Jannsen–Wingberg presentation, pp. 71–72](https://epub.uni-regensburg.de/26689/1/jannsen17.pdf#page=1) and the [functorial additive coordinates of Hoshi–Nishio, `1](https://www.kurims.kyoto-u.ac.jp/~yuichiro/rims1931revised.pdf#page=3). The image of wild inertia in the abelianization is the principal-unit group. The $d$ generators $x_1,\ldots,x_d$ give a basis modulo seventh powers. Indeed, each assignment of one of these generators to $1\in\mathbb F_7$ and the others, including $x_0,\sigma,\tau$, to zero respects the presentation. Commutators disappear and the exponent on $x_1$ is divisible by 7. These characters separate $d$ classes.

Since $d$ is even, the ordinary pairs $(x_3,x_4),\ldots,(x_{d-1},x_d)$ enter only via the product of their commutators. The [pair substitutions](FULL_MARKING_EXAMPLE.md#one-absolute-galois-automorphism-attains-the-full-local-hull) give continuous automorphisms of $G_L$ inducing independent shears and pair permutations. For the convention $[a,b]=aba^{-1}b^{-1}$ the two shears send $a$ to $ab$ or $b$ to $ba$. An adjacent exchange sends $(a,b),(c,d')$ to $(c,d'),(w^{-1}aw,w^{-1}bw)$ with $w=[c,d']$. These invertible substitutions preserve the product and the closed wild normal subgroup. Equivalently one can use inverse generators if the inverse-generator convention for commutators is used.

The span $H$ of the ordinary pairs in $V$ has codimension two. Any nonzero vector of $H$ spans $H$ under these operations. Subtracting a shear isolates a coordinate, and then the shears and exchanges give all coordinates. Since $f>2$, $A\cap H\ne0$ and $H\not\subseteq B$. There is therefore a group automorphism $g$ and a $y\in P$ for which $F_g(7^9ry)$ has valuation $s$. Additivity gives
$$
v(F_g(ry))=s-9e.
$$
Choose $x\in P$ so that $v(F_g(x))=s$, possible since $F_g(P)=P$. This uses a single comparison, without independent choices of maps on the two factors. It uses no change to the arithmetic input or to the label.

## The component estimate

In every field factor of $L\otimes_{\mathbb Q_7}L$ the order of the resulting tensor, normalized by $v(7)=e$, is $(2s-9e)/e$. A principal hull containing this tensor contains its entire integral span. Its packet-normalized log-volume is therefore at least
$$
(27-2N/e)\log 7>26\log 7.
$$
There is only one tuple over this prime because $F_{\mathrm{mod}}=\mathbb Q$. The first upper bound in [Step (v), p. 28](pdf/IUTch-IV.pdf#page=28) for the same capsule is
$$
\left(-15/e+2(e-1)/e+1\right)\log7+2(3+\log e)<26\log 7 .
$$
Indeed $e<4\cdot 7^9$ and $\exp(6)4^2<3^6\cdot16<7^5$. This strict comparison uses no numerical approximation of logarithms.

The later replacement of $2(3+\log e)$ by $8\log(552960\ell)$ gives a much larger allowance. The calculation gives no contradiction to that later inequality or to an average over the procession. In the [pinned local proof](lean/vendor/iut/Iut/Concrete/LocalConstruct/ShellBound.lean#L210) multiplication of the shell has its own exponent estimate. The [pinned capsule bound](lean/vendor/iut/Iut/Implication/LogVolumeBound.lean#L63) pays an extra small-prime term for the multiplying factor. That argument does not require the failed intermediate containment.

## What was checked

[LargeTameLog.lean](lean/MochizukiABC/LargeTameLog.lean) checks the finite arithmetic, the unique dominant term in the infinite series for the actual p-adic logarithm, the missing valuation and both sides of the primitivity test in any completion with these indices. It computes the floor and proves the failure of the factor inclusion. The primitive functional argument passing to the tensor is given above. `comparison_exceeds_bound` uses the [pair action theorem](lean/MochizukiABC/ProcessionGaloisSaturation.lean#L63) and the concrete Haar volume of a principal tensor ideal. It takes the reduction, source and target subspaces, dimension bounds, group lifts and inclusion of the transported samples as explicit hypotheses. The arithmetic realization, residue-space arguments and local presentation are given on paper. Identifying exactly which evaluations survive in the possible-image union of III is a separate issue from realizing the comparison maps.
