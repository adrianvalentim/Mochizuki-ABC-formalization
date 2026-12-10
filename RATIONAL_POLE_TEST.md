# A denominator test for rational j

Let $b$ be the odd part of the reduced denominator of a rational $j\ne0,1728$, and let $r$ be the product of the distinct primes dividing $b$ (the empty product is one). **If $b\le r^6$, every admissible initial datum with that invariant has a positive designated signed hull even before the (Ind2) gain.** In Lean the sign is $0<R-\mathrm{gap}(D)$. The same theorem gives one input for the third indeterminacy that recovers the exact marked pilot log-volume after every allowed transport in the repository's unit-induced Kummer model. The test is uniform in the initial field, auxiliary prime and admissible choice of marked places. A counterexample to the designated inequality at rational $j$ must therefore have $b>r^6$. That condition alone gives no counterexample. [Denominator test and single-prime corollary](lean/MochizukiABC/RationalPoleRadical.lean) · [Definition of simultaneous recovery](lean/MochizukiABC/CanonicalFamily.lean#L12)

## Why the odd denominator controls the sign

At an odd prime with denominator multiplicity $v>0$, torsion forces the ramification index to be a multiple of $d=3\ell/\gcd(3\ell,v)$. The resulting normalized local shell term, in units of $\log p$, is at least $1-1/d\ge1-v/(3\ell)$. This holds at unmarked primes and at $p=\ell$. Write $V=\log b$ and $L=\log r$. Summing gives a lower bound $M\ge L-V/(3\ell)$ for the finite shell mass. The sum of the marked pole costs is at most $V$. Under $V\le6L$, and since $\ell\ge5$,

$$
6(\ell+5)M\ \ge\ (\ell+5)(1-2/\ell)V\ \ge\ (\ell+1)V.
$$

This pays the finite cost in the three-point estimate. The archimedean terms give strict positivity. For example, a single odd divisor prime $P$ with $\mathrm{den}(j)\le P^6$ suffices, whatever multiplicities occur at the other primes. [Ramification and shell bound](lean/MochizukiABC/TorsionPoleOrder.lean) · [Three-point estimate](lean/MochizukiABC/RationalThreePoint.lean)

## An infinite family with prescribed depth at 43

Set $b_0=43^{6(7t+1)}$ and $A=432b_0$. For each $t\ge0$, Dirichlet’s theorem supplies arbitrarily large primes $P=A-1+A^2u$. Put $N=b_0(1+Au)$. Then $432N-1=P$, and the curve $y^2+xy=x^3-N$ has $j=-1/(NP)$. Since $N\le P$, the single-prime test proves global recovery for every initial datum realizing this invariant. Lean also constructs such data at every sufficiently large auxiliary prime for each chosen invariant. More generally, this existence theorem applies to **every rational $j$ outside the four exceptional core values with an odd denominator prime**, including every negative rational $j$ with such a prime. The prime threshold may depend on $j$. [Prime progression, realization and recovery](lean/MochizukiABC/RationalPoleRadical.lean)

The progression varies the original curve by a factor congruent to one modulo $432b_0$. It preserves its 43-adic depth and unit root conditions, as well as its reduction modulo three. Thus the earlier local calculation at seven still gives a marked tensor shortfall of at least $((462t-79)/42)\log43$ for $t\ge1$, while the denominator test pays the global cost even if the large prime is marked. The identification of the specific completion and Galois action at seven uses the arithmetic arguments in the example. The cofinite Lean realization makes a separate existence claim. Neither result identifies the cross-theater comparison in Step (xi-f), or supplies a suitable auxiliary prime in the IUT IV height-selection window. [Local calculation and the original fixed family](LOCAL_GALOIS_EXAMPLE.md) · [Open comparison](RESEARCH_DIRECTIONS.md)

A second family uses the field prescribed in IUT IV and marks every bad place. Its odd denominator contains a squarefree divisor $B$ with $\mathrm{den}(j)\le B^2$, so the same test certifies all of its members. [Full marking and local shortfall](FULL_MARKING_EXAMPLE.md)
