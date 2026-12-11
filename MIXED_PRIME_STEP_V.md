# A split prime where the two readings of Step (v) disagree

The question is which set IUT IV, Theorem 1.10, Step (v) bounds. With $p=7840081$ and $\ell=7$, its last local upper bound is **strictly below** the log-volume of any holomorphic hull containing even the elementary theta samples and their label permutations in a single packet. The conflict persists after both averages. The bound for the designated position survives this test.

This is a counterexample to applying Step (v) to the union in a fixed packet. Its scope depends on the order of operations in [IUT III, Corollary 3.12](markdown/IUTch-III.md?plain=1#L3756). It gives no counterexample to the global inequality of Theorem 1.10, to the numerical lower bound in Corollary 3.12 or to *abc*.

**Related work.** Toshihisa Urahigashi's [local non-containment note](https://doi.org/10.5281/zenodo.23166432) treats two multiplicative places with different orders. It explicitly separates membership and closure under the orbit in Section 4. His [November catalogue](https://aixiv.online/abs/2611.00098) also discusses mixed primes and averaging. The test here uses one good and one bad place, checks both averages and compares the concrete Lean packet volumes. A [separate calculation at 7](FIXED_LABEL_STEP_V.md) fixes the label throughout.

## The two operations

Let $A=\{0,\ldots,j\}$, $E=\mathbb V(F_{\mathrm{mod}})_p$ and $L_w=K_{\underline w}$ for the chosen section. The packet in [Step (iv)](markdown/IUTch-IV.md?plain=1#L613) is

$$
T=\bigotimes_{i\in A}\left(\bigoplus_{w\in E} L_w\right)
  =\bigoplus_{c\in E^A} T_c,\qquad
T_c=\bigotimes_{i\in A} L_{c_i}
$$

over $\mathbb Q_p$. Let $r_w$ be the designated $2\ell$-th root of the Tate period at a marked place and $1$ elsewhere. Write $s_j(c)$ for the inclusion of $r_{c_j}^{j^2}$ into $T_c$ with ones in the other positions. We test the following precise condition on a hull $U$.

> For every permutation $\tau$ of $A$ and every tuple $c$, the projection of $U$ onto $T_c$ contains the pullback of $s_j(c\circ\tau^{-1})$ by the tensor permutation $T_c\to T_{c\circ\tau^{-1}}$.

It suffices for the hull to contain the original samples and to transform naturally under all permutations as a subset of the unpointed packet. It is also enough to have these samples up to multiplication by a unit of the integral closure in $T_c$, since the hull is stable under such multiplication.

* **Union in one packet.** For a pointed region $B$ take the hull of $\bigcup_\tau \tau B$. If $B$ contains the original samples in its projections, this satisfies the condition. One global permutation acts on all tuples at once. Membership in the projected hull can be witnessed by a different element of this union for each projection.
* **Return to a pointed packet.** Keep the marked position with each image. Identify it with $j$ before taking the union, or compute a separate hull volume for each fixed position. The individual volumes are equal by reindexing. This does not imply that their common value is the volume of the hull of their union.

### What in the text bears on the condition?

1. [IUT I, Definition 4.10](markdown/IUTch-I.md?plain=1#L2580) uses all capsule-full arrows between successive capsules and specifies the morphism on each capsule. [Proposition 6.9(i)–(ii)](markdown/IUTch-I.md?plain=1#L3883) counts all $n$ possibilities at a position of an $n$-capsule, also after mono-analyticization. [IUT III, Introduction, (Ind1)](markdown/IUTch-III.md?plain=1#L218) explicitly includes permutations within the label sets. This is independent of the action of local Galois automorphisms.
2. [III, Proposition 3.1(ii)](markdown/IUTch-III.md?plain=1#L1915) inserts the pointed factor by tensoring with ones. [Proposition 3.2](markdown/IUTch-III.md?plain=1#L2041) keeps every other factor in the pointed summand. [Proposition 3.7(ii)](markdown/IUTch-III.md?plain=1#L2333) realizes the local fractional ideals there. The [theta divisor](markdown/IUTch-III.md?plain=1#L275) is supported at the marked places. In the native fractional-ideal realization the generator at a good place is a unit, and at a marked place it is $r_w^{j^2}$ up to a unit. The same samples occur when one multiplies the tensor of log-shells, since the factors contain $1$ by [Remark 1.2.2(i)](markdown/IUTch-III.md?plain=1#L750). There is no need to infer that every point of a log-shell is an actual Kummer image from an upper inclusion.
3. [III, Theorem 3.11(i)(a)–(b)](markdown/IUTch-III.md?plain=1#L3328) distinguishes the full packet from the pointed packet on which the splitting monoid acts. The [indeterminacies](markdown/IUTch-III.md?plain=1#L3363) apply to the collection of data. [Part (ii)](markdown/IUTch-III.md?plain=1#L3384) starts with the Kummer identifications before imposing (Ind1) and (Ind2). The proof of [Corollary 3.12, pp. 174–175](pdf/IUTch-III.pdf#page=174) places the unions in the **unpointed** packets and then takes their hulls. This is the textual reason to test the first operation. [Remark 3.9.5(i)](markdown/IUTch-III.md?plain=1#L2762) takes a principal region in the product of fields, so each projection really does constrain the hull.
4. The strongest reason to consider the second operation is the treatment of (Ind1) as a quotient and the emphasis on invariant log-volumes in [III, Step (x)](markdown/IUTch-III.md?plain=1#L3900). [IV, Step (v)](pdf/IUTch-IV.pdf#page=27) explicitly fixes the last position. An isomorphism class of pointed regions can carry an invariant number without defining a permutation-stable subset in the unpointed packet. The two calculations below distinguish these claims. To use that interpretation one must obtain the comparison of Step (xi-f) for the smaller, pointed construction. A lower bound for the full union does not supply it.

## A datum for the arithmetic hypotheses

Use $k=\mathbb Q(i)$, $\alpha=2800+9i$, $x=\alpha^{12}$ and
$$
E_x\colon y^2=t(t-1)(t-x),\qquad
J=256\frac{(x^2-x+1)^3}{x^2(x-1)^2}.
$$
The norm $p=N\alpha=7840081$ is prime. At $v=(\alpha)$ the order of $J$ is $-24$. At $u=(\bar\alpha)$ one has $x\equiv5600^{12}\equiv5272838\bmod p$, so the curve has good reduction. These unequal orders show $J\notin\mathbb Q$. Thus $F_{\mathrm{mod}}=\mathbb Q(J)=k$, and full rational 2-torsion gives $F_{\mathrm{tpd}}=k$.

Here are the checks against [I, Definition 3.1](markdown/IUTch-I.md?plain=1#L1188) and the [extra assumptions of IV, Theorem 1.10](markdown/IUTch-IV.md?plain=1#L473).

* Use the punctured curve over $F=k(E_x[15])=k(i,E_x[30])$. This is the specified Legendre field. It is Galois over $k$ of degree dividing $48\cdot480$ by the two torsion representations, so its degree is prime to seven. Full level 3 or 5 gives semistable reduction at every finite place by IV, Proposition 1.8(v), choosing the level prime to the residue characteristic.
* Mark every odd pole outside seven. At odd primes the only possibilities are $v$ and divisors of $x-1$. At the latter the numerator is a unit and the pole order is twice the order of $x-1$. The odd part of $N(x-1)$ is
$$
\begin{aligned}
&3^6\,5^2\,7^2\,13^2\cdot37\cdot61\cdot109\cdot137\cdot353\cdot373\cdot733\cdot809\\
&{}\cdot3037\cdot11677\cdot12889\cdot34141\cdot78401\cdot122501\cdot592393\\
&{}\cdot2857993\cdot5369713\cdot97325521 .
\end{aligned}
$$
Every odd valuation of $x-1$ is at most six. No marked pole order is divisible by seven, even after base change to $F$. At odd places away from these poles the Legendre discriminant is a unit. The two omitted residue characteristics are exactly the exceptions allowed by IV.
* At the degree-one prime over 17 with $i=4$ in the residue field, $x$ reduces to 4. The reduced curve has 16 points including infinity. Its Frobenius polynomial $X^2-2X+17$ has no root mod 7. At $v$ the reduction is split multiplicative since $-1$ is a square. Tate inertia gives a nontrivial transvection on $E_x[7]$ since $7\nmid24$. Its conjugate by Frobenius has a different fixed line. In the basis of these two lines their powers give all upper and lower elementary matrices, generating $\mathrm{SL}_2(\mathbb F_7)$. Both survive restriction to $F$ since their order is seven and the quotient has prime-to-seven order.
* Take $K=F(E_x[7])$. For the core condition use the [nonexceptional invariant criterion](lean/vendor/iut/Iut/Anabelian/CoreOfJ.lean) since all exceptional values are rational. Choose an order-seven quotient of the torsion space and a generator up to sign. At each marked prime choose a lift to $K$ aligning its Tate quotient and generator with these choices. This is possible separately at each prime by transitivity of $\mathrm{SL}_2$ on nonzero linear forms. Equivalently, extend any specified kernel vector and quotient lift to a basis and rescale the kernel vector to match the determinant. Complete the section arbitrarily elsewhere. This is the usual cyclic cover and cusp choice in [I, Definition 3.1(d)–(f)](markdown/IUTch-I.md?plain=1#L1220).

At $u$ the torsion extension is unramified. At $v$, over the maximal unramified extension of $\mathbb Q_p$, the 105-torsion field of the Tate curve is obtained by adjoining a 105th root of its period of order 24. Roots of unity and roots of units of this degree are unramified, so the ramification index is $105/\gcd(105,24)=35$. The normalized tame different exponent is $34/35$. The two places of $k$ have weight $1/2$ each. With $\mathrm{ord}_p(p)=1$ and $L=\log p$ this gives

$$
\mathrm{ord}_p(r_v)=12/7,\quad r_u=1,\quad
\log(\mathfrak d_p^K)=\tfrac{17}{35} L,\quad
\log(\mathfrak q_p)=12 L.
$$

Here $p$ is distinguished because of $v$, and $p>2^{12}3^3\cdot5\cdot2\cdot7=7741440$ so $\iota_p=0$. This removes any dependence on the coefficient of the small-prime correction.

## The component and both averages

Set $j=3$ and $c=(u,u,u,v)$. The transposition $(1\ 3)$ carries the sample from $(u,v,u,u)$ to $1\in T_c$. This even fixes the zero label. The projected hull contains the integral closure and has normalized log-volume at least zero. [Step (v), pp. 27–28](pdf/IUTch-IV.pdf#page=27) uses $\lambda=108/7$ and $\mathfrak d_I=34/35$. Its proposed upper bound is $(-108/7+34/35+1)L<0$. The automorphism in [Proposition 1.2](markdown/IUTch-IV.md?plain=1#L169) preserves a lattice **in the fixed tuple**. A permutation permits a source tuple with a different value of $\lambda$.

For general $j$, if any $c_i=u$, moving the distinguished factor to $i$ forces the same lower bound zero. On the all-$v$ tuple the native sample forces a lower bound $-j^2(12/7)L$. Indeed the integral span of the sample has this log-volume in the normalization of [III, Remark 3.1.1(ii)](markdown/IUTch-III.md?plain=1#L1942). The all-$v$ tuple has mass $2^{-(j+1)}$. In units of $L$ the bounds are

| $j$ | Lower bound from the samples | Step (v) upper bound |
|---|---:|---:|
| 1 | $-3/7$ | $39/35$ |
| 2 | $-6/7$ | $-34/35$ |
| 3 | $-27/28$ | $-167/35$ |
| Mean | $-3/4$ | $-54/35$ |

The last column is $(j+1)17/35-6j^2/7+1$. Even the relaxed bound in the [last line of Step (v)](pdf/IUTch-IV.pdf#page=29) is
$$
2\left(\frac{11}{7}\frac{17}{35}-2+\frac47\right)
=-\frac{326}{245}<-\frac34.
$$
Symmetrization preserves the average for a **single** choice of position. It cannot turn the average into an upper bound for the hull after taking the union. Even allowing just identity and $(1\ 3)$ for $j=3$ gives a lower bound $-(108/7)/4=-27/7>-167/35$ for that capsule, since both positions must be bad to incur a loss.

## Verification and limitations

* [MixedLegendre7.lean](lean/MochizukiABC/MixedLegendre7.lean) checks the Gaussian arithmetic, all prime factors, the finite-field test and the integer ramification calculation. The geometric and local-field arguments above are mathematical arguments on paper. The file does not construct the complete number-field datum in Lean.
* [MixedPrimeStepV.lean](lean/MochizukiABC/MixedPrimeStepV.lean) works on the concrete packet of an arbitrary `InitialThetaData` satisfying `MixedFiber`. `relabeled_of_natural_hull` gives the sample condition from naturality and native membership. `mixed_step_v_failure` proves both strict inequalities for any such hull. `literal_contains_relabeled` checks the condition in the project's all-label model using only the identity lattice maps. `mixed_capsule_separation` places the two actual capsule volumes on opposite sides of `capsuleBound`, using the existing `TowerArithmetic` hypothesis on the designated side.
* `identity_over_capsule_permutation` checks representatives over arbitrary label permutations in the capsule-full poly-isomorphism. The corresponding identification of the **set of outputs** in Corollary 3.12 is a textual and mathematical question. A morphism of capsules alone does not prove that the final evaluation includes its transports in one common union. Nor does the existence of a separately defined invariant volume show that the proof of Step (xi-f) works for that volume.

The local obstruction concerns the derivation of the upper bound, before summation over primes. There could be compensation at other primes. No assertion here needs the disputed comparison as an assumption.
