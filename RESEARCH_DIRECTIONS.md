# Two research directions for IUT III, Corollary 3.12

Step (xi) asks whether the log-volume of the input $q$-pilot belongs to the range of possible output log-volumes constructed from the $\Theta$-pilot. Lean proves that the repository’s designated-label version of this comparison implies classical $abc$. It also gives a counterexample to deriving the comparison from the fields of an abstract model of Theorem 3.11. That counterexample leaves open what the full arithmetic construction can establish. [Conditional reduction](lean/MochizukiABC/Reduction.lean#L26) · [Scope of the countermodel](lean/vendor/iut/Iut/WallEquiv/NonDerivable.lean#L95)

## 1. Recover the comparison from the published argument

In the 2012 preprint, Mochizuki describes two ways to compute the log-volume of the same $q$-pilot. The revised Step (xi-e) relates the possible outputs to the input via isomorphisms of prime-strips. Step (xi-f) concludes that the input volume lies among those possibilities. The research question is which property of those isomorphisms, together with the log-Kummer correspondence, forces this membership. [2012 preprint, pp. 120–121](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1758.pdf#page=121) · [Revised Step (xi-e)–(xi-f)](markdown/IUTch-III.md?plain=1#L3947)

A first task is to follow the input and output through the determinant, the hull and the vertical log-Kummer shift, keeping track of the arithmetic data before taking log-volumes. Identify the precise published result that preserves the input value, or bounds its change by the allowed indeterminacies. Then derive the claimed inclusion for genuine initial $\Theta$-data. Writing that implication as a lemma makes it possible to check where each hypothesis comes from. [IUT III, Remark 3.9.5(viii)–(ix)](markdown/IUTch-III.md?plain=1#L3024)

**What success would establish.** A derivation using the published premises would vindicate the disputed inference in Step (xi). To connect it to the checked proof of $abc$, the derivation must also justify the hull used by IUT IV. The repository proves that a bound using the designated label implies the bound using the union over all labels. The latter hull can have strictly larger volume, so proving membership there alone leaves the designated-label comparison open. [Comparison of the two readings](lean/vendor/iut/Iut/Concrete/Literal.lean#L114) · [Strict inequality for mixed places](lean/MochizukiABC/LabelVolume.lean#L138)

## 2. Complete the strategy with a new arithmetic estimate

A new theorem could give enough control for $abc$ even if the exact comparison in Step (xi) remains open. Let $\Delta(x,\ell)$ be the input log-volume minus the designated output hull’s log-volume for the Legendre curve attached to $x$ at auxiliary prime $\ell$. The repository expresses this difference in terms of the Tate degree, finite-prime log-shell contributions, archimedean terms and the gain from the second indeterminacy. Positive $\Delta$ measures how far the exact comparison falls short. [Exact deficit formula](lean/MochizukiABC/PilotDeficit.lean#L44)

The sufficient estimate has precise quantifiers. Fix a compactly bounded set $K$, a degree bound $d$ and any tolerance $t>0$. Find a threshold $H(K,d,t)$ such that every Legendre point $x$ in $K$ of degree at most $d$ and height $h(x)>H$ admits at least one prime $\ell$ in the IUT IV selection window satisfying

$$
\Delta(x,\ell) \le t\,h(x)(\ell+9).
$$

The threshold must work across the whole family, while the prime may depend on the point. Lean proves this estimate equivalent to the bounded-degree tripod height inequality on compactly bounded sets and proves that it implies classical rational $abc$. [Definition and implication to abc](lean/MochizukiABC/PilotDeficit.lean#L77) · [Height equivalence](lean/MochizukiABC/HeightComparison.lean#L126)

**Where to look.** Lean already proves exact comparison when the canonical height exceeds the sum of the log-different and log-conductor by at most $h(x)/(6\ell)$ at a selected prime. It therefore suffices to bound the deficit on points exceeding that threshold at **every** selected prime. The repository’s degree-two family is a test for any proposed estimate based only on the conductor, since it violates the corresponding Tate-degree bound at every selected prime. [Reduction to the remaining points](lean/MochizukiABC/ExactHeightRange.lean#L148) · [Degree-two obstruction](lean/MochizukiABC/TateConductorObstruction.lean#L51)

**What success would establish.** Proving the uniform estimate from independent arithmetic input would complete a route to $abc$ through Mochizuki’s pilot objects and volume comparison. The new theorem would supply the decisive step. Whether that step can also be recovered from the published papers would remain the question in direction 1.
