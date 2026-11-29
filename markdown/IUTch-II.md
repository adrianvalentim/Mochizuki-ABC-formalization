<!--
Inter-universal Teichmüller Theory II: Hodge-Arakelov-theoretic Evaluation
Shinichi Mochizuki. Version of 2020-12-23 from https://www.kurims.kyoto-u.ac.jp/~motizuki/papers-english.html
Converted from ../pdf/IUTch-II.pdf by OCR (Marker 2.2.0, accurate mode, Surya OCR 2.5).
Formulas are LaTeX. OCR can misread rare symbols: check exact wording in ../text/ or the PDF.
A "page N" comment marks the start of page N of the PDF. Figures are images in figures/IUTch-II/: every
captioned figure is cut from the PDF (pNNN-fig-X.Y.png); many are also transcribed above it as a table or LaTeX.
-->

<!-- page 1 -->
# INTER-UNIVERSAL TEICHMÜLLER THEORY II: HODGE-ARAKELOV-THEORETIC EVALUATION

SHINICHI MOCHIZUKI

December 2020

**ABSTRACT.** In the present paper, which is the second in a series of four papers, we study the **Kummer theory** surrounding the Hodge-Arakelov-theoretic evaluation — i.e., evaluation in the style of the **scheme-theoretic Hodge-Arakelov theory** established by the author in previous papers — of the [reciprocal of the  $l$ -th root of the] **theta function** at  **$l$ -torsion points** [strictly speaking, shifted by a suitable 2-torsion point], for  $l \geq 5$  a prime number. In the first paper of the series, we studied “*miniature models of conventional scheme theory*”, which we referred to as  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$ , that were associated to certain data, called *initial  $\Theta$ -data*, that includes an *elliptic curve*  $E_F$  over a *number field*  $F$ , together with a *prime number*  $l \geq 5$ . The underlying  $\Theta$ -Hodge theaters of these  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$  were *glued* to one another by means of “ *$\Theta$ -links*”, that identify the [reciprocal of the  $l$ -th root of the] *theta function* at primes of bad reduction of  $E_F$  in one  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  with  $[2l\text{-th roots of}]$  the  *$q$ -parameter* at primes of bad reduction of  $E_F$  in another  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$ . The theory developed in the present paper allows one to construct certain new versions of this “ $\Theta$ -link”. One such new version is the  $\Theta_{\text{gau}}^{\times \mu} \text{-link}$ , which is similar to the  $\Theta$ -link, but involves the *theta values at  $l$ -torsion points*, rather than the theta function itself. One important aspect of the constructions that underlie the  $\Theta_{\text{gau}}^{\times \mu} \text{-link}$  is the study of **multiradiality** properties, i.e., properties of the “*arithmetic holomorphic structure*” — or, more concretely, the *ring/scheme* structure — arising from *one*  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  that may be formulated in such a way as to make sense from the point of the arithmetic holomorphic structure of *another*  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  which is related to the original  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  by means of the [*non-scheme-theoretic*!]  $\Theta_{\text{gau}}^{\times \mu} \text{-link}$ . For instance, certain of the various *rigidity* properties of the *étale theta function* studied in an earlier paper by the author may be interpreted as *multiradiality* properties in the context of the theory of the present series of papers. Another important aspect of the constructions that underlie the  $\Theta_{\text{gau}}^{\times \mu} \text{-link}$  is the study of “**conjugate synchronization**” via the  $\mathbb{F}_l^{\times \pm} \text{-symmetry}$  of a  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$ . Conjugate synchronization refers to a certain system of isomorphisms — which are *free* of any *conjugacy indeterminacies*! — between copies of local absolute Galois groups at the various  $l$ -torsion points at which the theta function is evaluated. Conjugate synchronization plays an important role in the Kummer theory surrounding the evaluation of the theta function at  $l$ -torsion points and is applied in the study of **coricity** properties of [i.e., the study of objects left *invariant* by] the  $\Theta_{\text{gau}}^{\times \mu} \text{-link}$ . Global aspects of conjugate synchronization require the resolution, via results obtained in the first paper of the series, of certain technicalities involving **profinite conjugates** of tempered cuspidal inertia groups.

<!-- page 2 -->
## Contents:

### Introduction

- §1. Multiradial Mono-theta Environments
- §2. Galois-theoretic Theta Evaluation
- §3. Tempered Gaussian Frobenioids
- §4. Global Gaussian Frobenioids

## Introduction

In the following discussion, we shall continue to use the notation of the Introduction to the first paper of the present series of papers [cf. [IUTchI], §I1]. In particular, we assume that are given an *elliptic curve*  $E_F$  over a *number field*  $F$ , together with a *prime number*  $l \geq 5$ . In the present paper, which forms the second paper of the series, we study the **Kummer theory** surrounding the **Hodge-Arakelov-theoretic evaluation** [cf. Fig. I.1 below] — i.e., evaluation in the style of the *scheme-theoretic Hodge-Arakelov theory* of [HASurI], [HASurII] — of the *reciprocal of the  $l$ -th root of the theta function*

$$\underline{\Theta}_v \stackrel{\text{def}}{=} \left\{ \left( \sqrt{-1} \cdot \sum_{m \in \mathbb{Z}} q_v^{\frac{1}{2}(m+\frac{1}{2})^2} \right)^{-1} \cdot \left( \sum_{n \in \mathbb{Z}} (-1)^n \cdot q_v^{\frac{1}{2}(n+\frac{1}{2})^2} \cdot U_v^{n+\frac{1}{2}} \right) \right\}^{-\frac{1}{l}}$$

[cf. [EtTh], Proposition 1.4; [IUTchI], Example 3.2, (ii)] at  **$l$ -torsion points** [strictly speaking, shifted by a suitable 2-torsion point] in the context of the theory of  $\Theta^{\pm \text{ell}}$  **NF-Hodge theaters** developed in [IUTchI]. Here, relative to the notation of [IUTchI], §I1,  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ;  $q_v$  denotes the  $q$ -parameter at  $\underline{v}$  of the given *elliptic curve*  $E_F$  over a *number field*  $F$ ;  $U_v$  denotes the standard multiplicative coordinate on the Tate curve obtained by localizing  $E_F$  at  $\underline{v}$ . Let  $\underline{q} = \underline{q}_v$  be a  $2l$ -th root of  $q_v$ . Then these “**theta values** at  $l$ -torsion points” will, up to a factor given by a  $2l$ -th root of unity, turn out to be of the form [cf. Remark 2.5.1, (i)]

$$\begin{array}{ccc} & & \underline{q}_v^{j^2} \\ & & \\ \boxed{\begin{array}{c} [\text{Frobenius-like!}] \\ \text{Frobenioid-theoretic} \\ \text{theta function} \end{array}} & \text{Kummer} & \boxed{\begin{array}{c} [\text{étale-like!}] \\ \text{Galois-theoretic étale} \\ \text{theta function} \end{array}} \\ \text{evalu-} \downarrow & \text{ation} & \curvearrowright \text{evalu-} \downarrow \text{ation} \\ \\ \boxed{\begin{array}{c} [\text{Frobenius-like!}] \\ \text{Frobenioid-theoretic} \\ \text{theta values} \end{array}} & \text{Kummer} & \boxed{\begin{array}{c} [\text{étale-like!}] \\ \text{Galois-theoretic} \\ \text{theta values} \end{array}} \end{array}$$

![Fig. I.1 (picture of the figure from the PDF)](figures/IUTch-II/p002-fig-I.1.png)

Fig. I.1: The Kummer theory surrounding Hodge-Arakelov-theoretic evaluation

<!-- page 3 -->
— where  $\underline{j} \in \{0, 1, \dots, l^*\} \stackrel{\text{def}}{=} (l-1)/2$ , so  $\underline{j}$  is uniquely determined by its image  $j \in |\mathbb{F}_l| \stackrel{\text{def}}{=} \mathbb{F}_l/\{\pm 1\} = \{0\} \cup \mathbb{F}_l^*$  [cf. the notation of [IUTchI], §I1].

In order to understand the significance of *Kummer theory* in the context of Hodge-Arakelov-theoretic evaluation, it is important to recall the notions of “*Frobenius-like*” and “*étale-like*” mathematical structures [cf. the discussion of [IUTchI], §I1]. In the present series of papers, the Frobenius-like structures constituted by [the monoidal portions of] *Frobenioids* — i.e., more concretely, by various *monoids* — play the important role of allowing one to construct **gluing isomorphisms** such as the  **$\Theta$ -link** which lie **outside** the framework of **conventional scheme/ring theory** [cf. the discussion of [IUTchI], §I2]. Such gluing isomorphisms give rise to *Frobenius-pictures* [cf. the discussion of [IUTchI], §I1]. On the other hand, the étale-like structures constituted by various *Galois* and *arithmetic fundamental groups* give rise to the **canonical splittings** of such Frobenius-pictures furnished by corresponding *étale-pictures* [cf. the discussion of [IUTchI], §I1]. In [IUTchIII], **absolute anabelian geometry** will be applied to these Galois and arithmetic fundamental groups to obtain **descriptions** of **alien arithmetic holomorphic structures**, i.e., arithmetic holomorphic structures that lie on the opposite side of a  $\Theta$ -link from a given arithmetic holomorphic structure [cf. the discussion of [IUTchI], §I3]. Thus, in light of the *equally crucial* but *substantially different* roles played by Frobenius-like and étale-like structures in the present series of papers, it is of crucial importance to be able

to **relate** corresponding **Frobenius-like** and **étale-like** versions of various objects to one another.

This is the role played by **Kummer theory**. In particular, in the present paper, we shall study in detail the Kummer theory that relates Frobenius-like and étale-like versions of the **theta function** and its **theta values** at  $l$ -torsion points to one another [cf. Fig. I.1].

One important notion in the theory of the present paper is the notion of *multiradiality*. To understand this notion, let us recall the **étale-picture** discussed in [IUTchI], §I1 [cf. [IUTchI], Fig. I1.6]. In the context of the present paper, we shall be especially interested in the *étale-like version* of the *theta function* and its *theta values* constructed in each  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF}\text{-Hodge theater} (-)\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF}}$ ; thus, one can think of the étale-picture under consideration as consisting of the diagram given in Fig. I.2 below. As discussed earlier, we shall ultimately be interested in applying various *absolute anabelian reconstruction algorithms* to the various arithmetic fundamental groups that [implicitly] appear in such étale-pictures in order to obtain *descriptions of alien holomorphic structures*, i.e., descriptions of objects that arise on one “*spoke*” [i.e., “arrow emanating from the core”] that make sense from the point of view of “*another spoke*. In this context, it is natural to classify the various *algorithms* applied to the arithmetic fundamental groups lying in a *given spoke* as follows [cf. Example 1.7]:

- . We shall refer to an algorithm as **coric** if it in fact only depends on input data arising from the *mono-analytic core* of the étale-picture, i.e., the data that is *common to all spokes*.

<!-- page 4 -->
- · We shall refer to an algorithm as **uniradial** if it expresses the objects constructed from the given spoke in terms that only make sense within the given spoke.
- · We shall refer to an algorithm as **multiradial** if it expresses the objects constructed from the given spoke in terms of *corically constructed* objects, i.e., objects that make sense from the point of view of *other spokes*.

Thus, *multiradial* algorithms are compatible with **simultaneous execution** at *multiple spokes* [cf. Example 1.7, (v); Remark 1.9.1], while *uniradial* algorithms may only be consistently executed at a *single spoke*. Ultimately, in the present series of papers, we shall be interested — relative to the goal of obtaining “*descriptions of alien holomorphic structures*” — in the establishment of *multiradial* algorithms for constructing the *objects of interest*, e.g., [in the context of the present paper] the étale-like versions of the **theta functions** and the corresponding **theta values** discussed above. Typically, in order to obtain such multiradial algorithms, i.e., algorithms that make sense from the point of view of other spokes, it is necessary to allow for some sort of “**indeterminacy**” in the descriptions that appear in the algorithms of the objects constructed from the given spoke.

![Fig. I.2 (picture of the figure from the PDF)](figures/IUTch-II/p004-fig-I.2.png)

Fig. I.2: Étale-picture of étale-like versions of theta functions, theta values

Relative to the analogy between the inter-universal Teichmüller theory of the present series of papers and the classical theory of **holomorphic structures** on *Riemann surfaces* [cf. the discussion of [IUTchI], §I4], one may think of **coric** algorithms as corresponding to constructions that depend only on the *underlying real analytic structure* on the Riemann surface. Then **uniradial** algorithms correspond to constructions that *depend*, in an essential way, on the **holomorphic**

<!-- page 5 -->
*structure* of the given Riemann surface, while **multiradial** algorithms correspond to constructions of **holomorphic** objects associated to the Riemann surface which are *expressed* [perhaps by allowing for certain *indeterminacies*!] solely in terms of the *underlying real analytic structure of the Riemann surface* — cf. Fig. I.3 below; the discussion of Remark 1.9.2. Perhaps the most *fundamental motivating example* in this context is the description of “alien holomorphic structures” by means of the **Teichmüller deformations** reviewed at the beginning of [IUTchI], §I4, relative to “**unspecified/indeterminate**” *deformation data* [i.e., consisting of a nonzero square differential and a dilation factor]. Indeed, for instance, in the case of once-punctured elliptic curves, by applying well-known facts concerning Teichmüller mappings [cf., e.g., [Lehto], Chapter V, Theorem 6.3], it is not difficult to formulate the classical result that

*“the homotopy class of every orientation-preserving homeomorphism between pointed compact Riemann surfaces of genus one ‘lifts’ to a unique Teichmüller mapping”*

in terms of the “*multiradial formalism*” discussed in the present paper [cf. Example 1.7]. [We leave the routine details to the reader.]

| <i><u>abstract algorithms</u></i> | <i><u>inter-universal Teichmüller theory</u></i>                                            | <i><u>classical complex Teichmüller theory</u></i>                               |
|-----------------------------------|---------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------|
| <b>uniradial</b> algorithms       | arithmetic holomorphic structures                                                           | holomorphic structures                                                           |
| <b>multiradial</b> algorithms     | arithmetic holomorphic structures described in terms of underlying mono-analytic structures | holomorphic structures described in terms of underlying real analytic structures |
| <b>coric</b> algorithms           | underlying mono-analytic structures                                                         | underlying real analytic structures                                              |

![Fig. I.3 (picture of the figure from the PDF)](figures/IUTch-II/p005-fig-I.3.png)

Fig. I.3: Uniradiality, Multiradiality, and Coricity

One interesting aspect of the theory of the present series of papers may be seen in the set-theoretic function arising from the **theta values** considered above

$$\underline{j} \mapsto \underline{q}_{\underline{v}}^{j^2}$$

— a function that is reminiscent of the **Gaussian distribution**  $(\mathbb{R} \ni) x \mapsto e^{-x^2}$  on the real line. From this point of view, the passage from the *Frobenius-picture* to the canonical splittings of the *étale-picture* [cf. the discussion of [IUTchI],

<!-- page 6 -->
§I1], i.e., in effect, the *computation* of the  $\Theta$ -links that occur in the Frobenius-picture by means of the various *multiradial* algorithms that will be established in the present series of papers, may be thought of [cf. the diagram of Fig. I.2!] as a sort of **global arithmetic/Galois-theoretic** analogue of the computation of the **classical Gaussian integral**

$$\int_{-\infty}^{\infty} e^{-x^2} dx = \sqrt{\pi}$$

via the passage from **cartesian** coordinates, i.e., which correspond to the **Frobenius-picture**, to **polar** coordinates, i.e., which correspond to the **étale-picture** — cf. the discussion of Remark 1.12.5.

One way to understand the difference between coricity, multiradiality, and uniradiality at a *purely combinatorial level* is by considering the  $\mathbb{F}_l^{*-}$  and  $\mathbb{F}_l^{\times\pm}$ -symmetries discussed in [IUTchI], §I1 [cf. the discussion of Remark 4.7.4 of the present paper]. Indeed, at a purely combinatorial level, the  $\mathbb{F}_l^{*-}$ -symmetry may be thought of as consisting of the natural action of  $\mathbb{F}_l^{*-}$  on the set of *labels*  $|\mathbb{F}_l| = \{0\} \cup \mathbb{F}_l^{*-}$  [cf. the discussion of [IUTchI], §I1]. Here, the *label 0* corresponds to the *[mono-analytic] core*. Thus, the corresponding étale-picture consists of various *copies of  $|\mathbb{F}_l|$*  glued together along the *coric label 0* [cf. Fig. I.4 below]. In particular, the various actions of copies of  $\mathbb{F}_l^{*-}$  on corresponding copies of  $|\mathbb{F}_l|$  are “*compatible with simultaneous execution*” in the sense that they *commute with one another*. That is to say, at least at the level of labels, the  $\mathbb{F}_l^{*-}$ -symmetry is **multiradial**.

![Fig. I.4 (picture of the figure from the PDF)](figures/IUTch-II/p006-fig-I.4.png)

Fig. I.4: Étale-picture of  $\mathbb{F}_l^{*-}$ -symmetries

![Fig. I.5 (picture of the figure from the PDF)](figures/IUTch-II/p006-fig-I.5.png)

Fig. I.5: Étale-picture of  $\mathbb{F}_l^{\times\pm}$ -symmetries

<!-- page 7 -->
In a similar vein, at a purely combinatorial level, the  $\mathbb{F}_l^{\times\pm}$ -symmetry may be thought of as consisting of the natural action of  $\mathbb{F}_l^{\times\pm}$  on the set of *labels*  $\mathbb{F}_l$  [cf. the discussion of [IUTchI], §I1]. Here again, the *label 0* corresponds to the *[mono-analytic] core*. Thus, the corresponding étale-picture consists of various *copies of*  $\mathbb{F}_l$  glued together along the *coric label 0* [cf. Fig. I.5 above]. In particular, the various actions of copies of  $\mathbb{F}_l^{\times\pm}$  on corresponding copies of  $\mathbb{F}_l$  are “*incompatible with simultaneous execution*” in the sense that they clearly *fail to commute with one another*. That is to say, at least at the level of labels, the  $\mathbb{F}_l^{\times\pm}$ -symmetry is **uniradial**.

Since, ultimately, in the present series of papers, we shall be interested in the establishment of *multiradial algorithms*, “special care” will be necessary in order to obtain multiradial algorithms for constructing objects related to the *a priori* **uniradial**  $\mathbb{F}_l^{\times\pm}$ -symmetry [cf. the discussion of Remark 4.7.3 of the present paper; [IUTchIII], Remark 3.11.2, (i), (ii)]. The multiradiality of such algorithms will be closely related to the fact that the  $\mathbb{F}_l^{\times\pm}$ -symmetry is applied to relate the various *copies of local units modulo torsion*, i.e., “ $\mathcal{O}^{\times\mu}$ ” [cf. the notation of [IUTchI], §1] at various labels  $\in \mathbb{F}_l$  that lie in various spokes of the étale-picture [cf. the discussion of Remark 4.7.3, (ii)]. This contrasts with the way in which the *a priori* **multiradial**  $\mathbb{F}_l^*$ -symmetry will be applied, namely to treat various “**weighted volumes**” corresponding to the *local value groups* and *global realified Frobenioids* at various labels  $\in \mathbb{F}_l^*$  that lie in various spokes of the étale-picture [cf. the discussion of Remark 4.7.3, (iii)]. Relative to the analogy between the theory of the present series of papers and *p-adic Teichmüller theory* [cf. [IUTchI], §I4], various aspects of the  $\mathbb{F}_l^{\times\pm}$ -symmetry are reminiscent of the **additive monodromy over the ordinary locus** of the canonical curves that occur in *p-adic Teichmüller theory*; in a similar vein, various aspects of the  $\mathbb{F}_l^*$ -symmetry may be thought of as corresponding to the **multiplicative monodromy at the supersingular points** of the canonical curves that occur in *p-adic Teichmüller theory* — cf. the discussion of Remark 4.11.4, (iii); Fig. I.7 below.

Before discussing the theory of *multiradiality* in the context of the theory of *Hodge-Arakelov-theoretic evaluation theory* developed in the present paper, we pause to review the theory of **mono-theta environments** developed in [EtTh]. One starts with a *Tate curve* over a mixed-characteristic nonarchimedean local field. The *mono-theta environment* associated to such a curve is, roughly speaking, the *Kummer-theoretic data* that arises by extracting *N-th roots of the theta trivialization* of the ample line bundle associated to the origin over suitable tempered coverings of the curve [cf. [EtTh], Definition 2.13, (ii)]. Such mono-theta environments may be constructed *purely group-theoretically* from the *[arithmetic] tempered fundamental group* of the once-punctured elliptic curve determined by the given Tate curve [cf. [EtTh], Corollary 2.18], or, alternatively, *purely category-theoretically* from the *tempered Frobenioid* determined by the theory of line bundles and divisors over tempered coverings of the Tate curve [cf. [EtTh], Theorem 5.10, (iii)]. Indeed, the *isomorphism of mono-theta environments* between the mono-theta environments arising from these two constructions of mono-theta environments — i.e., from tempered fundamental groups, on the one hand, and from tempered Frobenioids, on the other [cf. Proposition 1.2 of the present paper] — may be thought of as a sort of **Kummer isomorphism** for **mono-theta environments** [cf. Proposition 3.4 of the present paper, as well as [IUTchIII], Proposition 2.1, (iii)]. One important consequence of the theory of [EtTh] asserts that mono-theta

<!-- page 8 -->
environments satisfy the following three **rigidity** properties:

- (a) **cyclotomic rigidity**,
- (b) **discrete rigidity**, and
- (c) **constant multiple rigidity**

— cf. the Introduction to [EtTh].

**Discrete rigidity** assures one that one may work with  **$\mathbb{Z}$ -translates** [where we write  $\mathbb{Z}$  for the copy of “ $\mathbb{Z}$ ” that acts as a group of covering transformations on the tempered coverings involved], as opposed to  $\widehat{\mathbb{Z}}$ -translates [i.e., where  $\widehat{\mathbb{Z}} \cong \widehat{\mathbb{Z}}$  denotes the profinite completion of  $\mathbb{Z}$ ], of the *theta function*, i.e., one need not contend with  $\widehat{\mathbb{Z}}$ -powers of canonical multiplicative coordinates [i.e., “ $U$ ”], or  $q$ -parameters [cf. Remark 3.6.5, (iii); [IUTchIII], Remark 2.1.1, (v)]. Although we will certainly “*use*” this discrete rigidity throughout the theory of the present series of papers, this property of mono-theta environments will not play a particularly prominent role in the theory of the present series of papers. The  $\widehat{\mathbb{Z}}$ -powers of “ $U$ ” and “ $q$ ” that would occur if one does not have discrete rigidity may be compared to the **PD-formal series** that are obtained, *a priori*, if one attempts to construct the *canonical parameters of  $p$ -adic Teichmüller theory* via formal integration. Indeed, PD-formal power series become necessary if one attempts to treat such canonical parameters as objects which admit *arbitrary  $\widehat{\mathcal{O}}$ -powers*, where  $\widehat{\mathcal{O}}$  denotes the completion of the local ring to which the canonical parameter belongs [cf. the discussion of Remark 3.6.5, (iii); Fig. I.6 below].

**Constant multiple rigidity** plays a somewhat more central role in the present series of papers, in particular in relation to the theory of the **log-link**, which we shall discuss in [IUTchIII] [cf. the discussion of Remark 1.12.2 of the present paper; [IUTchIII], Remark 1.2.3, (i); [IUTchIII], Proposition 3.5, (ii); [IUTchIII], Remark 3.11.2, (iii)]. Constant multiple rigidity asserts that the multiplicative monoid

$$\mathcal{O}_{\overline{F}_{\underline{v}}}^{\times} \cdot \underline{\Theta}_{\underline{v}}^{\mathbb{N}}$$

— which we shall refer to as the **theta monoid** — generated by the *reciprocal of the  $l$ -th root of the theta function* and the *group of units* of the ring of integers of the base field  $\overline{F}_{\underline{v}}$  [cf. the notation of [IUTchI], §I] admits a **canonical splitting**, up to  $2l$ -th roots of unity, that arises from **evaluation** at the  $[2]$ -*torsion point* corresponding to the **label**  $0 \in \mathbb{F}_l$  [cf. Corollary 1.12, (ii); Proposition 3.1, (i); Proposition 3.3, (i)]. Put another way, this canonical splitting is the splitting determined, up to  $2l$ -th roots of unity, by  $\underline{\Theta}_{\underline{v}} \in \mathcal{O}_{\overline{F}_{\underline{v}}}^{\times} \cdot \underline{\Theta}_{\underline{v}}^{\mathbb{N}}$ . The theta monoid of the above display, as well as the associated canonical splitting, may be *constructed algorithmically* from the mono-theta environment [cf. Proposition 3.1, (i)]. Relative to the analogy between the theory of the present series of papers and  $p$ -adic Teichmüller theory, these canonical splittings may be thought of as corresponding to the **canonical coordinates** of  $p$ -adic Teichmüller theory, i.e., more precisely, to the fact that such canonical coordinates are also completely determined *without any constant multiple indeterminacies* — cf. Fig. I.6 below; Remark 3.6.5, (iii); [IUTchIII], Remark 3.12.4, (i).

<!-- page 9 -->
| <u>Mono-theta-theoretic rigidity property</u><br><i>in inter-universal Teichmüller theory</i>                                       | <u>Corresponding phenomenon in</u><br><i>p-adic Teichmüller theory</i>                                                                                                                        |
|-------------------------------------------------------------------------------------------------------------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| <i>mono-theta-theoretic</i><br><b>constant</b><br><b>multiple</b><br><i>rigidity</i>                                                | <i>lack of constant multiple</i><br><i>indeterminacy of</i><br><b>canonical coordinates</b><br><i>on canonical curves</i>                                                                     |
| <i>mono-theta-theoretic</i><br><b>cyclotomic</b><br><i>rigidity</i>                                                                 | <i>lack of <math>\widehat{\mathbb{Z}}^\times</math>-power indeterminacy</i><br><b>of canonical coordinates</b><br><i>on canonical curves,</i><br><b>Kodaira-Spencer</b><br><b>isomorphism</b> |
| <b>multiradiality</b> <i>of</i><br><i>mono-theta-theoretic</i><br><b>constant multiple,</b><br><b>cyclotomic</b><br><i>rigidity</i> | <b>Frobenius-invariant</b><br><i>nature of</i><br><i>canonical coordinates</i>                                                                                                                |
| <i>mono-theta-theoretic</i><br><b>discrete</b><br><i>rigidity</i>                                                                   | <i>formal = “non-PD-formal”</i><br><i>nature of canonical coordinates</i><br><i>on canonical curves</i>                                                                                       |

![Fig. I.6 (picture of the figure from the PDF)](figures/IUTch-II/p009-fig-I.6.png)

Fig. I.6: Mono-theta-theoretic rigidity properties in inter-universal Teichmüller theory and corresponding phenomena in  $p$ -adic Teichmüller theory

**Cyclotomic rigidity** consists of a *rigidity isomorphism*, which may be *constructed algorithmically* from the mono-theta environment, between

- · the portion of the mono-theta environment — which we refer to as the **exterior cyclotome** — that arises from the roots of unity of the *base field* and
- · a certain copy of the once-Tate-twisted Galois module “ $\widehat{\mathbb{Z}}(1)$ ” — which we refer to as the **interior cyclotome** — that appears as a subquotient of the *geometric* tempered fundamental group

[cf. Definition 1.1, (ii); Remark 1.1.1; Proposition 1.3, (i)]. This rigidity is *remarkable* — as we shall see in our discussion below of the corresponding *multiradiality*

<!-- page 10 -->
property — in that unlike the “*conventional*” construction of such cyclotomic rigidity isomorphisms via *local class field theory* [cf. Proposition 1.3, (ii)], which requires one to use the *entire* monoid with Galois action  $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\triangleright}$ , the only portion of the monoid  $\mathcal{O}_{F_{\underline{v}}}^{\triangleright}$  that appears in this construction is the portion [i.e., the “exterior cyclotome”] corresponding to the *torsion subgroup*  $\mathcal{O}_{F_{\underline{v}}}^{\mu} \subseteq \mathcal{O}_{F_{\underline{v}}}^{\triangleright}$  [cf. the notation of [IUTchI], §I1]. This construction depends, in an essential way, on the *commutator structure of theta groups*, but constitutes a somewhat different approach to utilizing this commutator structure from the “classical approach” involving *irreducibility* of representations of theta groups [cf. Remark 3.6.5, (ii); the Introduction to [EtTh]]. One important aspect of this dependence on the commutator structure of the theta group is that the theory of cyclotomic rigidity yields an explanation for the importance of the special role played by the **first power** of [*the reciprocal of the  $l$ -th root of*] the **theta function** in the present series of papers [cf. Remark 3.6.4, (iii), (iv), (v); the Introduction to [EtTh]]. Relative to the analogy between the theory of the present series of papers and  $p$ -adic Teichmüller theory, monotheta-theoretic cyclotomic rigidity may be thought of as corresponding either to the fact that the *canonical coordinates of  $p$ -adic Teichmüller theory* are completely determined *without any  $\widehat{\mathbb{Z}}^\times$ -power indeterminacies* or [roughly equivalently] to the **Kodaira-Spencer isomorphism** of the canonical indigenous bundle — cf. Fig. I.6; Remark 3.6.5, (iii); Remark 4.11.4, (iii), (b).

The **theta monoid**

$$\mathcal{O}_{F_{\underline{v}}}^{\times} \cdot \underline{\Theta}_{\underline{v}}^{\mathbb{N}}$$

discussed above admits both **étale-like** and **Frobenius-like** [i.e., *Frobenioid-theoretic*] versions, which may be related to one another via a **Kummer isomorphism** [cf. Proposition 3.3, (i)]. The unit portion, together with its natural Galois action, of the Frobenioid-theoretic version of the theta monoid

$$G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\times}$$

forms the portion at  $\underline{v} \in \mathbb{V}^{\text{bad}}$  of the  $\mathcal{F}^{+\times}$ -prime-strip “ $\mathfrak{F}_{\text{mod}}^{+\times}$ ” that is *preserved, up to isomorphism, by the  $\Theta$ -link* [cf. the discussion of [IUTchI], §I1; [IUTchI], Theorem A, (ii)]. In the theory of the present paper, we shall introduce *modified versions of the  $\Theta$ -link of [IUTchI]* [cf. the discussion of the “ $\Theta^{\times\mu}$ -,  $\Theta_{\text{gau}}^{\times\mu}$ -links” below], which, unlike the  $\Theta$ -link of [IUTchI], *only preserve* [up to isomorphism] the  $\mathcal{F}^{+\times\mu}$ -prime-strips — i.e., which consist of the data

$$G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\times\mu} = \mathcal{O}_{F_{\underline{v}}}^{\times} / \mathcal{O}_{F_{\underline{v}}}^{\mu}$$

[cf. the notation of [IUTchI], §I1] at  $\underline{v} \in \mathbb{V}^{\text{bad}}$  — associated to the  $\mathcal{F}^{+\times}$ -prime-strips preserved [up to isomorphism] by the  $\Theta$ -link of [IUTchI]. Since this data is only preserved up to isomorphism, it follows that the topological group “ $G_{\underline{v}}$ ” must be regarded as being *only known up to isomorphism*, while the monoid  $\mathcal{O}_{F_{\underline{v}}}^{\times\mu}$  must be regarded as being *only known up to* [the automorphisms of this monoid determined by the natural action of]  $\widehat{\mathbb{Z}}^\times$ . That is to say, one must regard

the data  $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\times\mu}$  as *subject to*  $\text{Aut}(G_{\underline{v}})\text{-, } \widehat{\mathbb{Z}}^\times\text{-indeterminacies.}$ 

<!-- page 11 -->
These indeterminacies will play an important role in the theory of the present series of papers — cf. the indeterminacies “(Ind1)”, “(Ind2)” of [IUTchIII], Theorem 3.11, (i).

Now let us return to our discussion of the various mono-theta-theoretic rigidity properties. The *key observation* concerning these rigidity properties, as reviewed above, in the context of the  $\text{Aut}(G_{\underline{v}})$ -,  $\widehat{\mathbb{Z}}^\times$ -indeterminacies just discussed, is the following:

the **canonical splittings**, via “*evaluation at the zero section*”, of the *theta monoids*, together with the construction of the **mono-theta-theoretic cyclotomic rigidity isomorphism**, are **compatible** with, in the sense that they are *left unchanged* by, the  $\text{Aut}(G_{\underline{v}})$ -,  $\widehat{\mathbb{Z}}^\times$ -**indeterminacies** discussed above

— cf. Corollaries 1.10, 1.12; Proposition 3.4, (i). Indeed, this observation constitutes the *substantive content* of the **multiradiality** of mono-theta-theoretic constant multiple/cyclotomic rigidity [cf. Fig. I.6] and will play an important role in the statements and proofs of the *main results* of the present series of papers [cf. [IUTchIII], Theorem 2.2; [IUTchIII], Corollary 2.3; [IUTchIII], Theorem 3.11, (iii), (c); Step (ii) of the proof of [IUTchIII], Corollary 3.12]. At a *technical level*, this “key observation” simply amounts to the observation that the only portion of the monoid  $\mathcal{O}_{F_{\underline{v}}}^\times$  that is *relevant* to the construction of the *canonical splittings* and *cyclotomic rigidity isomorphism* under consideration is the *torsion subgroup*  $\mathcal{O}_{F_{\underline{v}}}^\mu$ , which [by definition!] *maps to the identity element* of  $\mathcal{O}_{F_{\underline{v}}}^{\times\mu}$ , hence is *immune* to the various *indeterminacies* under consideration. That is to say, the multiradiality of mono-theta-theoretic constant multiple/cyclotomic rigidity may be regarded as an essentially formal consequence of the **triviality** of the natural homomorphism

$$\mathcal{O}_{F_{\underline{v}}}^\mu \rightarrow \mathcal{O}_{F_{\underline{v}}}^{\times\mu}$$

[cf. Remark 1.10.2].

After discussing, in §1, the multiradiality theory surrounding the various rigidity properties of the mono-theta environment, we take up the task, in §2 and §3, of establishing the theory of **Hodge-Arakelov-theoretic evaluation**, i.e., of passing [for  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ]

$$\mathcal{O}_{F_{\underline{v}}}^\times \cdot \underline{\Theta}_{\underline{v}}^{\mathbb{N}} \rightsquigarrow \mathcal{O}_{F_{\underline{v}}}^\times \cdot \{q_{\underline{v}}^{j^2}\}_{\underline{j}=1, \dots, l^*}^{\mathbb{N}}$$

from **theta monoids** as discussed above [i.e., the monoids on the left-hand side of the above display] to **Gaussian monoids** [i.e., the monoids on the right-hand side of the above display] by means of the operation of “*evaluation*” at  **$l$ -torsion points**. Just as in the case of theta monoids, Gaussian monoids admit both *étale-like* versions, which constitute the main topic of §2, and *Frobenius-like* [i.e., *Frobenioid-theoretic*] versions, which constitute the main topic of §3. Moreover, as discussed at the beginning of the present Introduction, it is of crucial importance in the theory of the present series of papers to be able to *relate* these *étale-like* and *Frobenius-like* versions to one another via **Kummer theory**. One important observation in this

<!-- page 12 -->
context — which we shall refer to as the “*principle of Galois evaluation*” — is the following: it is essentially a *tautology* that

this requirement of **compatibility** with **Kummer theory** *forces* any sort of “*evaluation operation*” to arise from **restriction to Galois sections** of the [arithmetic] tempered fundamental groups involved

[i.e., Galois sections of the sort that arise from *rational points* such as  $l$ -torsion points!] — cf. the discussion of Remarks 1.12.4, 3.6.2. This tautology is interesting both in light of the history surrounding the *Section Conjecture* in anabelian geometry [cf. [IUTchI], §I5] and in light of the fact that the theory of [SemiAnbd] that is applied to prove [IUTchI], Theorem B — a result which plays an important role in the theory of §2 of the present paper! [cf. the discussion below] — may be thought of as a sort of “**Combinatorial Section Conjecture**”.

At this point, we remark that, unlike the theory of theta monoids discussed above, the theory of Gaussian monoids developed in the present paper does *not*, by itself, admit a *multiradial formulation* [cf. Remarks 2.9.1, (iii); 3.4.1, (ii); 3.7.1]. In order to obtain a multiradial formulation of the theory of Gaussian monoids — which is, in some sense, the *ultimate goal* of the present series of papers! — it will be necessary to *combine* the theory of the present paper with the theory of the **log-link** developed in [IUTchIII]. This will allow us to obtain a **multiradial formulation** of the theory of **Gaussian monoids** in [IUTchIII], Theorem 3.11.

One important aspect of the theory of Hodge-Arakelov-theoretic evaluation is the notion of **conjugate synchronization**. Conjugate synchronization refers to a collection of “*symmetrizing isomorphisms*” between the various *copies of the local absolute Galois group*  $G_{\underline{v}}$  associated to the *labels*  $\in \mathbb{F}_l$  at which one evaluates the theta function [cf. Corollaries 3.5, (i); 3.6, (i); 4.5, (iii); 4.6, (iii)]. We shall also use the term “conjugate synchronization” to refer to similar collections of “symmetrizing isomorphisms” for copies of various objects [such as the monoid  $\mathcal{O}_{F_{\underline{v}}}^{\geq}$ ] closely related to the absolute Galois group  $G_{\underline{v}}$ . With regard to the collections of isomorphisms between copies of  $G_{\underline{v}}$ , it is of *crucial importance* that these isomorphisms be *completely well-defined*, i.e., *without any conjugacy indeterminacies*! Indeed, if one allows conjugacy indeterminacies [i.e., put another way, if one allows oneself to work with *outer* isomorphisms, as opposed to isomorphisms], then one must sacrifice *either*

- · the distinct nature of **distinct labels**  $\in |\mathbb{F}_l|$  — which is necessary in order to keep track of the *distinct theta values* “ $\underline{q}^j$ ” for distinct  $\underline{j}$  — or
- · the crucial **compatibility** of étale-like and Frobenius-like versions of the symmetrizing isomorphisms with **Kummer theory**

— cf. the discussion of Remark 3.8.3, (ii); [IUTchIII], Remark 1.5.1; Step (vii) of the proof of [IUTchIII], Corollary 3.12. In this context, it is also of interest to observe that it follows from certain *elementary combinatorial considerations* that one must require that

<!-- page 13 -->
- · these symmetrizing isomorphisms arise from a **group action**, i.e., such as the  $\mathbb{F}_l^{\times \pm}$ -**symmetry**

— cf. the discussion of Remark 3.5.2. Moreover, since it will be of crucial importance to apply these symmetrizing isomorphisms, in [IUTchIII], §1 [cf., especially, [IUTchIII], Remark 1.3.2], in the context of the **log-link** — whose definition depends on the *local ring structures* at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  [cf. the discussion of [AbsTopIII], §I3] — it will be necessary to invoke the fact that

- · the symmetrizing isomorphisms at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  arise from conjugation operations within a certain **[arithmetic] tempered fundamental group** — namely, the tempered fundamental group of  $\underline{X}_{\underline{v}}$  [cf. the notation of [IUTchI], §I1] — that contains  $\Pi_{\underline{v}}$  as an open subgroup of finite index

— cf. the discussion of Remark 3.8.3, (ii). Here, we note that these “conjugation operations” related to the  $\mathbb{F}_l^{\times \pm}$ -symmetry may be applied to establish *conjugate synchronization* precisely because they arise from conjugation by elements of the *geometric* tempered fundamental group [cf. Remark 3.5.2, (iii)].

The *significance* of establishing **conjugate synchronization** — i.e., subject to the various requirements discussed above! — lies in the fact that the resulting symmetrizing isomorphisms allow one to

*construct the crucial coric  $\mathcal{F}^+ \times \mu$ -prime-strips*

— i.e., the  $\mathcal{F}^+ \times \mu$ -prime-strips that are preserved, up to isomorphism, by the *modified versions of the  $\Theta$ -link of [IUTchI]* [cf. the discussion of the “ $\Theta \times \mu$ -,  $\Theta_{\text{gau}}^ \times \mu$ -links” below] that are introduced in §4 of the present paper [cf. Corollary 4.10, (i), (iv); [IUTchIII], Theorem 1.5, (iii); the discussion of [IUTchIII], Remark 1.5.1, (i)].

In §4, the theory of conjugate synchronization established in §3 [cf. Corollaries 3.5, (i); 3.6, (i)] is extended so as to apply to *arbitrary  $\underline{v} \in \underline{\mathbb{V}}$* , i.e., not just  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  [cf. Corollaries 4.5, (iii); 4.6, (iii)]. In particular, in order to work with the theta value **labels**  $\in \mathbb{F}_l$  in the context of the  $\mathbb{F}_l^{\times \pm}$ -**symmetry**, i.e., which involves the action

$$\mathbb{F}_l^{\times \pm} \curvearrowright \mathbb{F}_l$$

on the labels  $\in \mathbb{F}_l$ , one must avail oneself of the **global portion** of the  $\Theta^{\pm \text{ell}}$ -Hodge theaters that appear. Indeed, this global portion allows one to *synchronize* the *a priori independent indeterminacies* with respect to the action of  $\{\pm 1\}$  on the various  $\underline{X}_{\underline{v}}$  [for  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ],  $\underline{X}_{\not \underline{v}}$  [for  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ ] — cf. the discussion of Remark 4.5.3, (iii). On the other hand, the copy of the arithmetic fundamental group of  $\underline{X}_K$  that constitutes this global portion of the  $\Theta^{\pm \text{ell}}$ -Hodge theater is *profinite*, i.e., it does not admit a “globally tempered version” whose localization at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  is naturally isomorphic to the corresponding tempered fundamental group at  $\underline{v}$ . One important consequence of this state of affairs is that

in order to apply the **global  $\pm$ -synchronization** afforded by the  $\Theta^{\pm \text{ell}}$ -Hodge theater in the context of the theory of *Hodge-Arakelov-theoretic evaluation* at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  relative to *labels*  $\in \mathbb{F}_l$  that correspond to conjugacy classes of cuspidal inertia groups of *tempered* fundamental groups at

<!-- page 14 -->
 $\underline{v} \in \mathbb{V}^{\text{bad}}$ , it is necessary to compute the **profinite conjugates** of such *tempered cuspidal inertia groups*

— cf. the discussion of [IUTchI], Remark 4.5.1, as well as Remarks 2.5.2 and 4.5.3, (iii), of the present paper, for more details. This is precisely what is achieved by the application of [IUTchI], Theorem B [i.e., in the form of [IUTchI], Corollary 2.5; cf. also [IUTchI], Remark 2.5.2] in §2 of the present paper.

As discussed above, the theory of Hodge-Arakelov-theoretic evaluation developed in §1, §2, §3 is *strictly local* [at  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ] in nature. Thus, in §4, we discuss the *essentially routine* extensions of this theory, e.g., of the theory of *Gaussian monoids*, to the “remaining portion” of the  $\Theta^{\pm \text{ell}}$ -*Hodge theater*, i.e., to  $\underline{v} \in \mathbb{V}^{\text{good}}$ , as well as to the case of *global realified Frobenioids* [cf. Corollaries 4.5, (iv), (v); 4.6, (iv), (v)]. We also discuss the corresponding complements, involving the theory of [IUTchI], §5, for  $\Theta\text{NF-}Hodge\text{ theaters}$  [cf. Corollaries 4.7, 4.8]. This leads naturally to the construction of *modified versions of the  $\Theta$ -link of [IUTchI]* [cf. Corollary 4.10, (iii)]. These modified versions may be described as follows:

- . The  $\Theta^{\times \mu}\text{-link}$  is essentially the same as the  $\Theta$ -link of [IUTchI], Theorem A, except that  $\mathcal{F}^{\text{l}}$ -prime-strips are replaced by  $\mathcal{F}^{\text{l}} \triangleright^{\times \mu}\text{-prime-strips}$  [cf. [IUTchI], Fig. I1.2] — i.e., roughly speaking, the various local “ $\mathcal{O}^{\times}$ ” are replaced by “ $\mathcal{O}^{\times \mu} = \mathcal{O}^{\times} / \mathcal{O}^{\mu}$ ”.
- . The  $\Theta_{\text{gau}}^{\times \mu}\text{-link}$  is essentially the same as the  $\Theta^{\times \mu}\text{-link}$ , except that the theta monoids that give rise to the  $\Theta^{\times \mu}\text{-link}$  are replaced, via composition with a certain isomorphism that arises from *Hodge-Arakelov-theoretic evaluation*, by **Gaussian monoids** [cf. the above discussion!] — i.e., roughly speaking, the various “ $\underline{\Theta}_{\underline{v}}$ ” at  $\underline{v} \in \mathbb{V}^{\text{bad}}$  are replaced by “ $\{\underline{q}_{\underline{v}}^{j^2}\}_{\underline{j}=1, \dots, l^*}$ ”.

The basic properties of the  $\Theta^{\times \mu}\text{-}$ ,  $\Theta_{\text{gau}}^{\times \mu}\text{-}$ links, including the corresponding *Frobenius*-and *étale-pictures*, are summarized in Theorems A, B below [cf. Corollaries 4.10, 4.11 for more details]. Relative to the analogy between the theory of the present series of papers and  $p$ -adic Teichmüller theory, the *passage from the  $\Theta^{\times \mu}\text{-}$ link to the  $\Theta_{\text{gau}}^{\times \mu}\text{-}$ link* via **Hodge-Arakelov-theoretic evaluation** may be thought of as corresponding to the passage

$$\mathcal{M}\mathcal{F}^{\nabla}\text{-objects} \rightsquigarrow \text{Galois representations}$$

in the case of the **canonical indigenous bundles** that occur in  $p$ -adic Teichmüller theory — cf. the discussion of Remark 4.11.4, (ii), (iii). In particular, the corresponding passage from the *Frobenius-picture* associated to the  $\Theta^{\times \mu}\text{-}$ link to the Frobenius-picture associated to the  $\Theta_{\text{gau}}^{\times \mu}\text{-}$ link — or, more properly, relative to the point of view of [IUTchIII] [cf. also the discussion of [IUTchI], §I4], from the *log-theta-lattice* arising from the  $\Theta^{\times \mu}\text{-}$ link to the log-theta-lattice arising from the  $\Theta_{\text{gau}}^{\times \mu}\text{-}$ link — corresponds [i.e., relative to the analogy with  $p$ -adic Teichmüller theory] to the passage

from thinking of **canonical liftings** as being determined by **canonical  $\mathcal{M}\mathcal{F}^{\nabla}\text{-objects}$**  to thinking of canonical liftings as being determined by **canonical Galois representations** [cf. Fig. I.7 below].

<!-- page 15 -->
In this context, it is of interest to note that this point of view is precisely the point of view taken in the absolute anabelian reconstruction theory developed in [CanLift], §3 [cf. Remark 4.11.4, (iii), (a)]. Finally, we observe that from this point of view, the important theory of **conjugate synchronization** *via the  $\mathbb{F}_l^{\times \pm}$ -symmetry* may be thought of as corresponding to the theory of the *deformation of the canonical Galois representation from “mod  $p^n$ ” to “mod  $p^{n+1}$ ”* [cf. Fig. I.7 below; the discussion of Remark 4.11.4, (iii), (d)].

| <u>Property related to</u><br><u>Hodge-Arakelov-theoretic</u><br><u>evaluation in inter-universal</u><br><u>Teichmüller theory</u>            | <u>Corresponding phenomenon</u><br><u>in</u><br><u>p-adic Teichmüller theory</u>                                                                                   |
|-----------------------------------------------------------------------------------------------------------------------------------------------|--------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| <i>passage from</i><br><b><math>\Theta^{\times \mu}</math>-link</b><br><i>to</i><br><b><math>\Theta_{\text{gau}}^{\times \mu}</math>-link</b> | <i>passage from</i><br><i>canonicality via <math>\mathcal{MF}^\nabla</math>-objects</i><br><i>to canonicality via</i><br><b>crystalline Galois representations</b> |
| <b><math>\mathbb{F}_l^{\times \pm}</math>, <math>\mathbb{F}_l^*</math></b><br><b>symmetries</b>                                               | <b>ordinary, supersingular monodromy</b><br><i>of canonical Galois representation</i>                                                                              |
| <b>conjugate</b><br><b>synchronization</b><br><i>via <math>\mathbb{F}_l^{\times \pm}</math>-symmetry</i>                                      | <b>deformation of</b><br><b>canonical Galois representation</b><br><i>from “mod <math>p^n</math>” to “mod <math>p^{n+1}</math>”</i>                                |

![Fig. I.7 (picture of the figure from the PDF)](figures/IUTch-II/p015-fig-I.7.png)

Fig. I.7: Properties related to Hodge-Arakelov-theoretic evaluation in inter-universal Teichmüller theory and corresponding phenomena in  $p$ -adic Teichmüller theory

Certain aspects of the various constructions discussed above are summarized in the following two results, i.e., *Theorems A, B*, which are abbreviated versions of Corollaries 4.10, 4.11, respectively. On the other hand, many important aspects — such as **multiradiality**! — of these constructions do not appear explicitly in Theorems A, B. The main reason for this is that it is difficult to formulate “*final results*” concerning such aspects as multiradiality in the absence of the framework that is to be developed in [IUTchIII].

**Theorem A. (Frobenius-pictures of  $\Theta^{\pm \text{ell}} \text{NF-Hodge Theaters}$ )** *Fix a collection of **initial  $\Theta$ -data**  $(\overline{F}/F, X_F, l, \underline{C}_K, \underline{V}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \underline{\epsilon})$  as in [IUTchI], Definition 3.1. Let  ${}^\dagger \mathcal{HT}^{\Theta^{\pm \text{ell}} \text{NF}}$ ;  ${}^\ddag \mathcal{HT}^{\Theta^{\pm \text{ell}} \text{NF}}$  be  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$  [relative to the given initial  $\Theta$ -data] — cf. [IUTchI], Definition 6.13, (i). Write  ${}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF}}$ ,*

<!-- page 16 -->
 ${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF}}$  for the associated  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$  — cf. [IUTchI], Definition 6.13, (ii). Then:

(i) **(Constant Prime-Strips)** By applying the symmetrizing isomorphisms, with respect to the  $\mathbb{F}_l^{\times \pm}$ -symmetry, of Corollary 4.6, (iii), to the data of the underlying  $\Theta^{\pm \text{ell}}$ -Hodge theater of  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  that is labeled by  $t \in \text{LabCusp}^\pm({}^\dagger \mathcal{D}_\prec)$ , one may construct, in a natural fashion, an  $\mathcal{F}^\perp$ -prime-strip

$${}^\dagger \mathfrak{F}_\Delta^\perp = ({}^\dagger \mathcal{C}_\Delta^\perp, \text{Prime}({}^\dagger \mathcal{C}_\Delta^\perp) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger \mathfrak{F}_\Delta^\perp, \{{}^\dagger \rho_{\Delta, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}})$$

that is equipped with a natural identification isomorphism of  $\mathcal{F}^\perp$ -prime-strips  ${}^\dagger \mathfrak{F}_\Delta^\perp \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{mod}}^\perp$  between  ${}^\dagger \mathfrak{F}_\Delta^\perp$  and the  $\mathcal{F}^\perp$ -prime-strip  ${}^\dagger \mathfrak{F}_{\text{mod}}^\perp$  of [IUTchI], Theorem A, (ii); this isomorphism induces a natural identification isomorphism of  $\mathcal{D}^\perp$ -prime-strips  ${}^\dagger \mathcal{D}_\Delta^\perp \xrightarrow{\sim} {}^\dagger \mathcal{D}_\prec^\perp$  between the  $\mathcal{D}^\perp$ -prime-strip  ${}^\dagger \mathcal{D}_\Delta^\perp$  associated to  ${}^\dagger \mathfrak{F}_\Delta^\perp$  and the  $\mathcal{D}^\perp$ -prime-strip  ${}^\dagger \mathcal{D}_\prec^\perp$  of [IUTchI], Theorem A, (iii).

(ii) **(Theta and Gaussian Prime-Strips)** By applying the constructions of Corollary 4.6, (iv), (v), to the underlying  $\Theta$ -bridge and  $\Theta^{\pm \text{ell}}$ -Hodge theater of  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$ , one may construct, in a natural fashion,  $\mathcal{F}^\perp$ -prime-strips

$$\begin{aligned} {}^\dagger \mathfrak{F}_{\text{env}}^\perp &= ({}^\dagger \mathcal{C}_{\text{env}}^\perp, \text{Prime}({}^\dagger \mathcal{C}_{\text{env}}^\perp) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger \mathfrak{F}_{\text{env}}^\perp, \{{}^\dagger \rho_{\text{env}, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}) \\ {}^\dagger \mathfrak{F}_{\text{gau}}^\perp &= ({}^\dagger \mathcal{C}_{\text{gau}}^\perp, \text{Prime}({}^\dagger \mathcal{C}_{\text{gau}}^\perp) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger \mathfrak{F}_{\text{gau}}^\perp, \{{}^\dagger \rho_{\text{gau}, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}) \end{aligned}$$

that are equipped with a natural identification isomorphism of  $\mathcal{F}^\perp$ -prime-strips  ${}^\dagger \mathfrak{F}_{\text{env}}^\perp \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{tht}}^\perp$  between  ${}^\dagger \mathfrak{F}_{\text{env}}^\perp$  and the  $\mathcal{F}^\perp$ -prime-strip  ${}^\dagger \mathfrak{F}_{\text{tht}}^\perp$  of [IUTchI], Theorem A, (ii), as well as an evaluation isomorphism

$${}^\dagger \mathfrak{F}_{\text{env}}^\perp \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{gau}}^\perp$$

of  $\mathcal{F}^\perp$ -prime-strips.

(iii)  **$(\Theta^{\times \mu}$ - and  $\Theta_{\text{gau}}^{\times \mu}$ -Links)** Write  ${}^\dagger \mathfrak{F}_\Delta^{\perp \rightarrow \mu}$  (respectively,  ${}^\dagger \mathfrak{F}_{\text{env}}^{\perp \rightarrow \mu}; {}^\dagger \mathfrak{F}_{\text{gau}}^{\perp \rightarrow \mu}$ ) for the  $\mathcal{F}^{\perp \rightarrow \mu}$ -prime-strip associated to the  $\mathcal{F}^\perp$ -prime-strip  ${}^\dagger \mathfrak{F}_\Delta^\perp$  (respectively,  ${}^\dagger \mathfrak{F}_{\text{env}}^\perp; {}^\dagger \mathfrak{F}_{\text{gau}}^\perp$ ). We shall refer to the full poly-isomorphism  ${}^\dagger \mathfrak{F}_{\text{env}}^{\perp \rightarrow \mu} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_\Delta^{\perp \rightarrow \mu}$  as the  $\Theta^{\times \mu}$ -link

$${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta^{\times \mu}} {}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$$

[cf. the “ $\Theta$ -link” of [IUTchI], Theorem A, (ii)] from  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  to  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$ , and to the full poly-isomorphism  ${}^\dagger \mathfrak{F}_{\text{gau}}^{\perp \rightarrow \mu} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_\Delta^{\perp \rightarrow \mu}$  — which may be regarded as being obtained from the full poly-isomorphism  ${}^\dagger \mathfrak{F}_{\text{env}}^{\perp \rightarrow \mu} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_\Delta^{\perp \rightarrow \mu}$  by composition with the inverse of the evaluation isomorphism of (ii) — as the  $\Theta_{\text{gau}}^{\times \mu}$ -link

$${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta_{\text{gau}}^{\times \mu}} {}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$$

from  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  to  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$ .

(iv) **(Coric  $\mathcal{F}^\perp \times \mu$ -Prime-Strips)** The definition of the unit portion of the theta and Gaussian monoids that appear in the construction of the  $\mathcal{F}^\perp$ -prime-strips  ${}^\dagger \mathfrak{F}_{\text{env}}^\perp, {}^\dagger \mathfrak{F}_{\text{gau}}^\perp$  of (ii) gives rise to natural isomorphisms

$${}^\dagger \mathfrak{F}_\Delta^{\perp \times \mu} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{env}}^{\perp \times \mu} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{gau}}^{\perp \times \mu}$$

<!-- page 17 -->
of the  $\mathcal{F}^{\perp \times \mu}$ -prime-strips associated to the  $\mathcal{F}^{\perp}$ -prime-strips  ${}^\dagger \mathfrak{F}_\Delta^{\perp}$ ,  ${}^\dagger \mathfrak{F}_{\text{env}}^{\perp}$ ,  ${}^\dagger \mathfrak{F}_{\text{gau}}^{\perp}$ . Moreover, by composing these natural isomorphisms with the poly-isomorphisms induced on the respective  $\mathcal{F}^{\perp \times \mu}$ -prime-strips by the  $\Theta^{\times \mu}$ - and  $\Theta_{\text{gau}}^{\times \mu}$ -links of (iii), one obtains a poly-isomorphism

$${}^\dagger \mathfrak{F}_\Delta^{\perp \times \mu} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_\Delta^{\perp \times \mu}$$

which coincides with the **full** poly-isomorphism between these two  $\mathcal{F}^{\perp \times \mu}$ -prime-strips — that is to say, “ $(-) \mathfrak{F}_\Delta^{\perp \times \mu}$ ” is an **invariant** of both the  $\Theta^{\times \mu}$ - and  $\Theta_{\text{gau}}^{\times \mu}$ -links. Finally, this full poly-isomorphism induces the **full** poly-isomorphism

$${}^\dagger \mathfrak{D}_\Delta^{\perp} \xrightarrow{\sim} {}^\dagger \mathfrak{D}_\Delta^{\perp}$$

between the associated  $\mathcal{D}^{\perp}$ -prime-strips; we shall refer to this poly-isomorphism as the  $\mathcal{D} - \Theta^{\pm \text{ell}} \text{NF} - \text{link}$  from  ${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D} - \Theta^{\pm \text{ell}} \text{NF}}$  to  ${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D} - \Theta^{\pm \text{ell}} \text{NF}}$ .

(v) (**Frobenius-pictures**) Let  $\{{}^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}\}_{n \in \mathbb{Z}}$  be a collection of distinct  $\Theta^{\pm \text{ell}} \text{NF} - \text{Hodge theaters}$  indexed by the integers. Then by applying the  $\Theta^{\times \mu}$ - and  $\Theta_{\text{gau}}^{\times \mu}$ -links of (iii), we obtain infinite chains

$$\begin{aligned} \dots & \xrightarrow{\Theta^{\times \mu}} (n-1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta^{\times \mu}} n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta^{\times \mu}} (n+1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta^{\times \mu}} \dots \\ \dots & \xrightarrow{\Theta_{\text{gau}}^{\times \mu}} (n-1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta_{\text{gau}}^{\times \mu}} n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta_{\text{gau}}^{\times \mu}} (n+1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta_{\text{gau}}^{\times \mu}} \dots \end{aligned}$$

of  $\Theta^{\times \mu} / \Theta_{\text{gau}}^{\times \mu} - \text{linked} \Theta^{\pm \text{ell}} \text{NF} - \text{Hodge theaters}$  — cf. Fig. I.8 below, in the case of the  $\Theta_{\text{gau}}^{\times \mu} - \text{link}$ . Either of these infinite chains may be represented symbolically as an oriented graph  $\vec{\Gamma}$ 

— i.e., where the arrows correspond to either the “ $\xrightarrow{\Theta^{\times \mu}} \text{'s}$ ” or the “ $\xrightarrow{\Theta_{\text{gau}}^{\times \mu}} \text{'s}$ ”, and the “ $\bullet$ ’s” correspond to the “ ${}^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$ ”. This oriented graph  $\vec{\Gamma}$  admits a natural action by  $\mathbb{Z}$  — i.e., a **translation symmetry** — but it does **not** admit arbitrary **permutation symmetries**. For instance,  $\vec{\Gamma}$  does not admit an automorphism that switches two adjacent vertices, but leaves the remaining vertices fixed.

$$\begin{array}{ccccccc}
 \dots & - - & \boxed{\begin{array}{c} n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \\ 1^2 \\ \vdots \\ (l^*)^2 \end{array}} & - - & \boxed{(n+1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \\ (n+1) \underline{q}_{\underline{v}} \rightsquigarrow n \underline{q}_{\underline{v}} & (n+1) \underline{q}_{\underline{v}} \rightsquigarrow (n+1) \underline{q}_{\underline{v}} & (l^*)^2} & - - & \dots \\
 & & & & & \\
 & & & & & \\
 & & & & & \\
 & & & & & \\
 & & & & & \\
 & & &| & & \\
 & & &| & & \\
 & & &| & & \\
 & & &| & &<|834|>
 \end{array}$$

$${}^n q _{\underline{v}} \left( \begin{array}{c} \vdots \\ \vdots \end{array} \right) \mapsto (n+1) \underline{q}_{\underline{v}}$$

![Fig. I.8 (picture of the figure from the PDF)](figures/IUTch-II/p017-fig-I.8.png)

Fig. I.8: Frobenius-picture associated to the  $\Theta_{\text{gau}}^{\times \mu} - \text{link}$ 

<!-- page 18 -->
**Theorem B. (Étale-pictures of Base- $\Theta^{\pm\text{ell}}\text{NF-Hodge Theaters}$ )** *Suppose that we are in the situation of Theorem A, (v).*

(i) Write

$$\dots \xrightarrow{\mathcal{D}} {}^n\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF}} \xrightarrow{\mathcal{D}} (n+1)\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF}} \xrightarrow{\mathcal{D}} \dots$$

— where  $n \in \mathbb{Z}$  — for the **infinite chain** of  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-linked } \mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  [cf. Theorem A, (iv), (v)] induced by either of the infinite chains of Theorem A, (v). Then this infinite chain induces a **chain of full poly-isomorphisms**

$$\dots \xrightarrow{\sim} {}^n\mathfrak{D}_\Delta^\top \xrightarrow{\sim} (n+1)\mathfrak{D}_\Delta^\top \xrightarrow{\sim} \dots$$

[cf. Theorem A, (iv)]. That is to say, “ ${}^{(-)}\mathfrak{D}_\Delta^\top$ ” forms a **constant invariant** — i.e., a “**mono-analytic core**” [cf. the discussion of [IUTchI], §I1] — of the above infinite chain.

(ii) If we regard each of the  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theaters of the chain of (i) as a **spoke** emanating from the mono-analytic core “ ${}^{(-)}\mathfrak{D}_\Delta^\top$ ” discussed in (i), then we obtain a **diagram** — i.e., an **étale-picture** of  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  — as in Fig. I.9 below [cf. the situation discussed in [IUTchI], Theorem A, (iii)]. Thus, each spoke may be thought of as a **distinct “arithmetic holomorphic structure”** on the mono-analytic core. Finally, [cf. the situation discussed in [IUTchI], Theorem A, (iii)] this diagram satisfies the important property of admitting **arbitrary permutation symmetries** among the spokes [i.e., the labels  $n \in \mathbb{Z}$  of the  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$ ].$ 

(iii) The constructions of (i) and (ii) are **compatible**, in the evident sense, with the constructions of [IUTchI], Theorem A, (iii), relative to the **natural identification isomorphisms**  ${}^{(-)}\mathfrak{D}_\Delta^\top \xrightarrow{\sim} {}^{(-)}\mathfrak{D}_>^\top$  [cf. Theorem A, (i)].

![Fig. I.9 (picture of the figure from the PDF)](figures/IUTch-II/p018-fig-I.9.png)

Fig. I.9: Étale-picture of  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$ 

<!-- page 19 -->
## **Acknowledgements:**

The research discussed in the present paper profited enormously from the generous support that the author received from the *Research Institute for Mathematical Sciences*, a Joint Usage/Research Center located in Kyoto University. At a personal level, I would like to thank *Fumiharu Kato*, *Akio Tamagawa*, *Go Yamashita*, *Mohamed Saidi*, *Yuichiro Hoshi*, *Ivan Fesenko*, *Fucheng Tan*, *Emmanuel Lepage*, *Arata Minamide*, and *Wojciech Porowski* for many stimulating discussions concerning the material presented in this paper. Also, I feel deeply indebted to *Go Yamashita*, *Mohamed Saidi*, and *Yuichiro Hoshi* for their meticulous reading of and numerous comments concerning the present paper. Finally, I would like to express my deep gratitude to *Ivan Fesenko* for his quite substantial efforts to disseminate — for instance, in the form of a survey that he wrote — the theory discussed in the present series of papers.

## **Notations and Conventions:**

We shall continue to use the “Notations and Conventions” of [IUTchI], §0.

<!-- page 20 -->
## Section 1: Multiradial Mono-theta Environments

In the present §1, we review the theory of **mono-theta environments** developed in [EtTh] and give a “**multiradial**” interpretation of this theory, which will be of substantial importance in the present series of papers. Roughly speaking, in the language of [AbsTopIII], §I3, this interpretation consists of the computation of which portion of the various objects constructed from the “*arithmetic holomorphic structures*” of various  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  may be **glued** together, in a fashion consistent with the constructions of the objects of interest, via a “**mono-analytic**” [i.e., “arithmetic real analytic”] **core**. Put another way, this computation may be thought of as the computation of

what **one** *arithmetic holomorphic structure* looks like from the point of view of a **distinct** *arithmetic holomorphic structure* that is only related to the original arithmetic holomorphic structure via the mono-analytic core.

In fact, this sort of computation forms one of the *central themes* of the present series of papers.

Let  $N \in \mathbb{N}_{\geq 1}$  be a positive integer;  $l$  an *odd* prime number;  $k$  an MLF of *odd residue characteristic*  $p \neq l$  that contains a *primitive 4l-th root of unity*;  $\bar{k}$  an algebraic closure of  $k$ ;

$$\underline{\underline{X}}_k$$

a *hyperbolic curve of type*  $(1, (\mathbb{Z}/l\mathbb{Z})^{\Theta})$  [cf. [EtTh], Definition 2.5, (i)] over  $k$  that admits a *stable model* over the ring of integers  $\mathcal{O}_k$  of  $k$ ;  $\underline{\underline{X}}_k \rightarrow C_k$  the  $k$ -core determined by  $\underline{\underline{X}}_k$  [cf. the discussion at the beginning of [EtTh], §2]. Write  $\Pi_{\underline{X}_k}^{\text{tp}}$  for the *tempered fundamental group* of  $\underline{\underline{X}}_k$ ;  $G_k \stackrel{\text{def}}{=} \text{Gal}(\bar{k}/k)$ ;  $\Delta_{\underline{X}_k}^{\text{tp}} \stackrel{\text{def}}{=} \text{Ker}(\Pi_{\underline{X}_k}^{\text{tp}} \rightarrow G_k) \subseteq \Pi_{\underline{X}_k}^{\text{tp}}$  for the *geometric tempered fundamental group* of  $\underline{\underline{X}}_k$ . We shall use similar notation for objects associated to  $C_k$ .

**Definition 1.1.** Let

$$\mathbb{M}^{\Theta}$$

be a *mod  $N$  mono-theta environment* [cf. [EtTh], Definition 2.13, (ii)] which is isomorphic to the *mod  $N$  model* mono-theta environment determined by  $\underline{\underline{X}}_k$ ; write

$$\Pi_{\mathbb{M}^{\Theta}}$$

for the *underlying topological group* of  $\mathbb{M}^{\Theta}$  [cf. [EtTh], Definition 2.13, (ii), (a)]. Then:

(i) There exist *functorial algorithms*

$$\mathbb{M}^{\Theta} \mapsto \Pi_{\underline{Y}}(\mathbb{M}^{\Theta}); \quad \mathbb{M}^{\Theta} \mapsto \Pi_{\underline{X}}(\mathbb{M}^{\Theta}); \quad \mathbb{M}^{\Theta} \mapsto G(\mathbb{M}^{\Theta}); \quad \mathbb{M}^{\Theta} \mapsto \Delta_{\mathbb{M}^{\Theta}};$$

$$\mathbb{M}^{\Theta} \mapsto \Delta_{\underline{Y}}(\mathbb{M}^{\Theta}); \quad \mathbb{M}^{\Theta} \mapsto \Delta_{\underline{X}}(\mathbb{M}^{\Theta}); \quad \mathbb{M}^{\Theta} \mapsto (l \cdot \Delta_{\Theta})(\mathbb{M}^{\Theta}); \quad \mathbb{M}^{\Theta} \mapsto \Pi_{\mu}(\mathbb{M}^{\Theta})$$

for constructing from  $\mathbb{M}^{\Theta}$  a quotient  $\Pi_{\mathbb{M}^{\Theta}} \rightarrow \Pi_{\underline{Y}}(\mathbb{M}^{\Theta})$  [cf. [EtTh], Corollary 2.18, (iii)]; a topological group  $\Pi_{\underline{X}}(\mathbb{M}^{\Theta})$  which is isomorphic to  $\Pi_{\underline{X}_k}^{\text{tp}}$  and contains  $\Pi_{\underline{Y}}(\mathbb{M}^{\Theta})$  as a normal open subgroup [cf. [EtTh], Corollary 2.18, (iii)]; a

<!-- page 21 -->
quotient  $\Pi_{\underline{X}}(\mathbb{M}^\Theta) \rightarrow G(\mathbb{M}^\Theta)$  corresponding to  $G_k$  [cf. [EtTh], Corollary 2.18, (i)], which may also be thought of as a quotient  $\Pi_{\mathbb{M}^\Theta} \rightarrow \Pi_{\underline{Y}}(\mathbb{M}^\Theta) \rightarrow G(\mathbb{M}^\Theta)$ ; a closed normal subgroup  $\Delta_{\mathbb{M}^\Theta} \stackrel{\text{def}}{=} \text{Ker}(\Pi_{\mathbb{M}^\Theta} \rightarrow G(\mathbb{M}^\Theta)) \subseteq \Pi_{\mathbb{M}^\Theta}$ ; a closed normal subgroup  $\Delta_{\underline{Y}}(\mathbb{M}^\Theta) \stackrel{\text{def}}{=} \text{Ker}(\Pi_{\underline{Y}}(\mathbb{M}^\Theta) \rightarrow G(\mathbb{M}^\Theta)) \subseteq \Pi_{\underline{Y}}(\mathbb{M}^\Theta)$ ; a closed normal subgroup  $\Delta_{\underline{X}}(\mathbb{M}^\Theta) \stackrel{\text{def}}{=} \text{Ker}(\Pi_{\underline{X}}(\mathbb{M}^\Theta) \rightarrow G(\mathbb{M}^\Theta)) \subseteq \Pi_{\underline{X}}(\mathbb{M}^\Theta)$  corresponding to  $\Delta_{\underline{X}}^{\text{tp}}$  [cf. [EtTh], Corollary 2.18, (i)]; a subquotient  $(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)$  of  $\Pi_{\underline{Y}}(\mathbb{M}^\Theta)$  which admits a natural  $\Pi_{\underline{X}}(\mathbb{M}^\Theta)$ -action [hence also a  $\Pi_{\underline{Y}}(\mathbb{M}^\Theta)$ -action, as well as, by composition, a  $\Pi_{\mathbb{M}^\Theta}$ -action] relative to which it is abstractly isomorphic to  $\hat{\mathbb{Z}}(1)$  [cf. [EtTh], Corollary 2.18, (i)]; a closed normal subgroup  $\Pi_\mu(\mathbb{M}^\Theta) \stackrel{\text{def}}{=} \text{Ker}(\Pi_{\mathbb{M}^\Theta} \rightarrow \Pi_{\underline{Y}}(\mathbb{M}^\Theta)) \subseteq \Pi_{\mathbb{M}^\Theta}$  [cf. [EtTh], Corollary 2.19, (i)] which admits a natural  $\Pi_{\underline{X}}(\mathbb{M}^\Theta)$ -action [hence also a  $\Pi_{\underline{Y}}(\mathbb{M}^\Theta)$ -action, as well as, by composition, a  $\Pi_{\mathbb{M}^\Theta}$ -action] relative to which it is abstractly isomorphic to  $(\mathbb{Z}/N\mathbb{Z})(1)$ . Also, we recall that the structure of  $\mathbb{M}^\Theta$  determines a *lifting* of the natural outer action of

$$(l \cdot \underline{\mathbb{Z}})(\mathbb{M}^\Theta) \stackrel{\text{def}}{=} \Pi_{\underline{X}}(\mathbb{M}^\Theta)/\Pi_{\underline{Y}}(\mathbb{M}^\Theta) \cong \Delta_{\underline{X}}(\mathbb{M}^\Theta)/\Delta_{\underline{Y}}(\mathbb{M}^\Theta)$$

on  $\Delta_{\underline{Y}}(\mathbb{M}^\Theta)$  to an outer action of  $(l \cdot \underline{\mathbb{Z}})(\mathbb{M}^\Theta)$  on  $\Delta_{\mathbb{M}^\Theta}$  [cf. [EtTh], Definition 2.13, (i), (ii), and the preceding discussion; [EtTh], Proposition 2.14, (i)].

(ii) We shall refer to  $(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)$  (respectively,  $\Pi_\mu(\mathbb{M}^\Theta)$ ) as the **interior** (respectively, **exterior**) **cyclotome** associated to  $\mathbb{M}^\Theta$ . By [EtTh], Corollary 2.19, (i), there is a *functorial algorithm* for constructing from  $\mathbb{M}^\Theta$  a **cyclotomic rigidity isomorphism**

$$(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta) \otimes (\mathbb{Z}/N\mathbb{Z}) \xrightarrow{\sim} \Pi_\mu(\mathbb{M}^\Theta)$$

between the reductions modulo  $N$  of the interior and exterior cyclotomes associated to  $\mathbb{M}^\Theta$ .

**Remark 1.1.1.** In light of its importance in the present series of papers, we pause to review the **mono-theta-theoretic cyclotomic rigidity isomorphism** of Definition 1.1, (ii), in more detail, as follows.

(i) First, we recall from [EtTh], Proposition 2.4 [cf. also the construction of the covering “ $Y^{\log} \rightarrow X^{\log}$ ” at the beginning of [EtTh], §1], that the topological group  $\Pi_{\underline{X}}(\mathbb{M}^\Theta)$  determines topological groups  $\Pi_Y(\mathbb{M}^\Theta)$ ,  $\Pi_{\underline{X}}(\mathbb{M}^\Theta)$ , and  $\Pi_C(\mathbb{M}^\Theta)$  — i.e., corresponding to the coverings “ $Y^{\log} \rightarrow \underline{X}^{\log} \rightarrow C^{\log}$ ” of the discussion preceding [EtTh], Definition 2.7 — all of which [together with  $\Pi_{\underline{X}}(\mathbb{M}^\Theta)$ ] may be regarded as *open subgroups* of  $\Pi_C(\mathbb{M}^\Theta)$ 

$$\Pi_Y(\mathbb{M}^\Theta) \subseteq \Pi_{\underline{X}}(\mathbb{M}^\Theta) \subseteq \Pi_C(\mathbb{M}^\Theta) (\supseteq \Pi_{\underline{X}}(\mathbb{M}^\Theta) \supseteq \Pi_{\underline{X}}(\mathbb{M}^\Theta))$$

that are equipped with compatible surjections to  $G(\mathbb{M}^\Theta)$ . Write

$$\Delta_Y(\mathbb{M}^\Theta) \subseteq \Delta_{\underline{X}}(\mathbb{M}^\Theta) \subseteq \Delta_C(\mathbb{M}^\Theta) (\supseteq \Delta_{\underline{X}}(\mathbb{M}^\Theta) \supseteq \Delta_{\underline{X}}(\mathbb{M}^\Theta))$$

for the respective kernels of these surjections. Moreover, the various topological groups of the above two displays are equipped with *subquotients* denoted by means

<!-- page 22 -->
of a *superscript* “ $\Theta$ ” or a *superscript* “ell” [cf. the discussion at the beginning of [EtTh], §1]. These subquotients are completely determined by the topological group structure of  $\Pi_C(\mathbb{M}^\Theta)$  [cf. the discussion at the beginning of [EtTh], §1; the proof of [EtTh], Proposition 1.8]. For instance, we observe that one may reconstruct from the topological group  $\Pi_{\underline{X}}(\mathbb{M}^\Theta)$  [cf. [EtTh], Corollary 2.18, (i)] the *quotient*

$$\Pi_{\mathbb{M}^\Theta} \rightarrow \Pi_{\underline{Y}}(\mathbb{M}^\Theta) \rightarrow \Pi_Y^{\text{ell}}(\mathbb{M}^\Theta)$$

[which isomorphic to  $\widehat{\mathbb{Z}}(1) \rtimes G_k$ , relative to the natural cyclotomic action of  $G_k$  on  $\widehat{\mathbb{Z}}(1)$ ] corresponding to the quotient “ $\Pi_Y^{\text{tp}} \rightarrow (\Pi_Y^{\text{tp}})^{\text{ell}}$ ” of the discussion at the beginning of [EtTh], §1.

(ii) Observe that any closed subgroup  $H \subseteq \Pi_{\underline{Y}}(\mathbb{M}^\Theta)$  determines, by forming the inverse image via the quotient  $\Pi_{\mathbb{M}^\Theta} \rightarrow \Pi_{\underline{Y}}(\mathbb{M}^\Theta)$ , a closed subgroup  $\Pi_{\mathbb{M}^\Theta}|_H \subseteq \Pi_{\mathbb{M}^\Theta}$ . On the other hand, by forming the quotient of  $\Pi_{\mathbb{M}^\Theta}$  by the restriction of the “*theta section portion*” of the *mono-theta environment*  $\mathbb{M}^\Theta$  [cf. [EtTh], Definition 2.13, (ii), (c)] to the subgroup  $\text{Ker}(\Pi_{\underline{Y}}(\mathbb{M}^\Theta) \rightarrow \Pi_{\underline{Y}}^\Theta(\mathbb{M}^\Theta)) \subseteq \Pi_{\underline{Y}}(\mathbb{M}^\Theta)$ , it makes sense to speak of the *quotient of*  $\Pi_{\mathbb{M}^\Theta}$ 

$$(\Pi_{\mathbb{M}^\Theta} \rightarrow) \Pi_{\mathbb{M}^\Theta}|_{\Pi_{\underline{Y}}^\Theta(\mathbb{M}^\Theta)} (\rightarrow \Pi_{\underline{Y}}^\Theta(\mathbb{M}^\Theta))$$

determined by the quotient  $\Pi_{\underline{Y}}(\mathbb{M}^\Theta) \rightarrow \Pi_{\underline{Y}}^\Theta(\mathbb{M}^\Theta)$  — cf. the discussion at the beginning of the proof of [EtTh], Corollary 2.19, (i). In particular, it makes sense to speak of the *subquotient of*  $\Pi_{\mathbb{M}^\Theta}$  determined by any closed subgroup — i.e., such as  $(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta) \subseteq \Pi_{\underline{Y}}^\Theta(\mathbb{M}^\Theta)$  — of  $\Pi_{\underline{Y}}^\Theta(\mathbb{M}^\Theta)$ .

(iii) In addition to the *subgroup*

$$\Pi_\mu(\mathbb{M}^\Theta) \hookrightarrow \Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$$

determined by the subgroup  $\Pi_\mu(\mathbb{M}^\Theta) \subseteq \Pi_{\mathbb{M}^\Theta}$  of Definition 1.1, (i), the “*theta section portion*” of the *mono-theta environment*  $\mathbb{M}^\Theta$  [cf. [EtTh], Definition 2.13, (ii), (c)] determines, by restriction, a *subgroup*

$$s^\Theta(\mathbb{M}^\Theta)|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)} \subseteq \Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$$

that maps isomorphically to  $(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)$  via the natural projection  $\Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)} \rightarrow (l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)$  [cf. the proof of [EtTh], Corollary 2.19, (i)]. On the other hand, by considering *liftings*  $\gamma$  of automorphisms of  $\Delta_{\underline{Y}}(\mathbb{M}^\Theta)$  determined by conjugation by elements of  $\Delta_{\underline{X}}(\mathbb{M}^\Theta)$  to automorphisms of  $\Pi_{\mathbb{M}^\Theta}$  that determine outer automorphisms of the sort that appear in the definition of a *mono-theta environment* [cf. [EtTh], Definition 2.13, (ii), (b)] and then forming the “*commutator  $\gamma(\beta) \cdot \beta^{-1}$ ”* of such liftings with arbitrary elements  $\beta \in \Delta_{\underline{Y}}(\mathbb{M}^\Theta)$  [cf. [EtTh], Proposition 2.14, (i)], one obtains a natural bilinear “**commutator map**”

$$[-, -] : (\Delta_{\underline{X}}(\mathbb{M}^\Theta)/\Delta_{\underline{Y}}(\mathbb{M}^\Theta)) \times \Delta_{\underline{Y}}^{\text{ell}}(\mathbb{M}^\Theta) \rightarrow \Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$$

— where we recall that  $(l \cdot \mathbb{Z}) \xrightarrow{\sim} \Delta_{\underline{X}}(\mathbb{M}^\Theta)/\Delta_{\underline{Y}}(\mathbb{M}^\Theta)$  is abstractly isomorphic to  $\mathbb{Z}$ , while  $\Delta_{\underline{Y}}^{\text{ell}}(\mathbb{M}^\Theta)$  is abstractly isomorphic to  $\widehat{\mathbb{Z}}$  — whose *image* determines a *subgroup*

$$s^{\text{alg}}(\mathbb{M}^\Theta)|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)} \subseteq \Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$$

<!-- page 23 -->
that maps isomorphically to  $(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)$  via the natural projection  $\Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)} \rightarrow (l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)$  [cf. the proof of [EtTh], Corollary 2.19, (i)]. The **mono-theta-theoretic cyclotomic rigidity isomorphism** of Definition 1.1, (ii), is then reconstructed [cf. [EtTh], Corollary 2.19, (i)] by forming the *difference* of the two sections  $s^\Theta(\mathbb{M}^\Theta)|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}, s^{\text{alg}}(\mathbb{M}^\Theta)|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$ .

(iv) Next, we observe that the mono-theta-theoretic cyclotomic rigidity isomorphism of Definition 1.1, (ii), admits a certain **symmetry** with respect to the group  $\Delta_C(\mathbb{M}^\Theta)/\Delta_{\underline{X}}(\mathbb{M}^\Theta) \cong \mathbb{F}_l^{\times \pm}$  [cf. [IUTchI], Definition 6.1, (v)], as follows. First of all, let us observe that the *natural conjugation action* of  $\Pi_{\underline{Y}}(\mathbb{M}^\Theta)$  on  $\Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$  *factors* through the natural surjection  $\Pi_{\underline{Y}}(\mathbb{M}^\Theta) \rightarrow G(\mathbb{M}^\Theta)$ . In particular, by applying the natural surjection  $\Pi_C(\mathbb{M}^\Theta) \rightarrow G(\mathbb{M}^\Theta)$ , one may regard  $\Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$  as being equipped with a “*naively defined*” *action by*  $\Pi_C(\mathbb{M}^\Theta)$ . On the other hand, let us recall from the discussion preceding [EtTh], Definition 2.13, that the “*model*” for  $\Pi_{\mathbb{M}^\Theta}$  is *originally constructed* as the subgroup

$$\Pi_\mu(\mathbb{M}^\Theta) \times \Pi_{\underline{Y}}(\mathbb{M}^\Theta) \subseteq \Pi_\mu(\mathbb{M}^\Theta) \times \Pi_C(\mathbb{M}^\Theta)$$

— where the semi-direct products are formed relative to the natural *cyclotomic action* of  $\Pi_C(\mathbb{M}^\Theta)$ . Here, the evident *subquotient*  $\Pi_\mu(\mathbb{M}^\Theta) \times (l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)$  of  $\Pi_\mu(\mathbb{M}^\Theta) \times \Pi_C(\mathbb{M}^\Theta)$  — i.e., which corresponds to the *subquotient*  $\Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$  of  $\Pi_{\mathbb{M}^\Theta}$  — is easily verified to be *stabilized* by the action via conjugation of  $\Pi_\mu(\mathbb{M}^\Theta) \times \Pi_C(\mathbb{M}^\Theta)$ . Moreover, one verifies easily that this conjugation action of  $\Pi_\mu(\mathbb{M}^\Theta) \times \Pi_C(\mathbb{M}^\Theta)$  *factors* through the natural quotient  $\Pi_\mu(\mathbb{M}^\Theta) \times \Pi_C(\mathbb{M}^\Theta) \rightarrow \Pi_C(\mathbb{M}^\Theta) \rightarrow G(\mathbb{M}^\Theta)$  and coincides with the action of  $G(\mathbb{M}^\Theta)$  via the *cyclotomic character*  $G(\mathbb{M}^\Theta) \rightarrow \hat{\mathbb{Z}}^\times$  on the *abelian profinite group*  $\Pi_\mu(\mathbb{M}^\Theta) \times (l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)$  [where we recall that  $\hat{\mathbb{Z}}^\times$  acts *tautologically* on any abelian profinite group]. That is to say, in summary, even if one is not equipped with the “*model embedding*”  $\Pi_{\mathbb{M}^\Theta} \hookrightarrow \Pi_\mu(\mathbb{M}^\Theta) \times \Pi_C(\mathbb{M}^\Theta)$ ,

the “*naively defined*” *action* of  $\Pi_C(\mathbb{M}^\Theta)$  on  $\Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$  is in fact a “*natural action*” in the sense that it necessarily **coincides** with the natural conjugation action arising from this “*model embedding*”.

Next, let us observe that the *inclusion*  $\Delta_{\underline{X}}(\mathbb{M}^\Theta) \subseteq \Delta_{\underline{X}}(\mathbb{M}^\Theta)$  induces *natural isomorphisms*

$$\Delta_{\underline{X}}(\mathbb{M}^\Theta)/\Delta_{\underline{Y}}(\mathbb{M}^\Theta) \xrightarrow{\sim} \Delta_{\underline{X}}(\mathbb{M}^\Theta)/\Delta_Y(\mathbb{M}^\Theta), \quad \Delta_{\underline{Y}}^{\text{ell}}(\mathbb{M}^\Theta) \xrightarrow{\sim} \Delta_Y^{\text{ell}}(\mathbb{M}^\Theta)$$

of subquotients of  $\Pi_C(\mathbb{M}^\Theta)$ , whose *codomains* are [unlike the *domains* of these isomorphisms!] *stabilized* by the conjugation action of  $\Pi_C(\mathbb{M}^\Theta)$ . In particular, by applying these natural isomorphisms, one may regard the “**commutator map**” of (iii) as a map

$$[-, -] : (\Delta_{\underline{X}}(\mathbb{M}^\Theta)/\Delta_Y(\mathbb{M}^\Theta)) \times \Delta_Y^{\text{ell}}(\mathbb{M}^\Theta) \rightarrow \Pi_{\mathbb{M}^\Theta}|_{(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$$

— i.e., a map for which both the *domain* and the *codomain* are equipped with **natural actions** by  $\Pi_C(\mathbb{M}^\Theta)$ . Now one verifies easily that this “commutator map” is **equivariant** with respect to these natural actions by  $\Pi_C(\mathbb{M}^\Theta)$ , and,

<!-- page 24 -->
moreover, that the various *subgroups* of  $\Pi_{\mathbb{M}^\Theta}|_{(\iota \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$  constructed in (iii) are **stabilized** by the natural action by  $\Pi_C(\mathbb{M}^\Theta)$ . In this context, it is also of interest to note that, in fact, it follows immediately from a similar argument to the argument concerning the *automorphisms* of a *mono-theta environment* given in the proof of [EtTh], Corollary 2.18, (iv), that up to *composition with automorphisms* of  $\Pi_{\mathbb{M}^\Theta}$  that differ from the *identity* automorphism by a *twisted homomorphism*  $\Pi_{\mathbb{M}^\Theta} \rightarrow \Pi_{\underline{Y}}(\mathbb{M}^\Theta) \rightarrow \Pi_Y^{\text{ell}}(\mathbb{M}^\Theta) \rightarrow \Pi_\mu(\mathbb{M}^\Theta)$  that arises from a *Kummer class* of a product of integral powers of “ $(\ddot{U})^2$ ” and “ $q_X^{\frac{1}{2}}$ ” [cf. [EtTh], Proposition 1.4, (ii)] — i.e., automorphisms that have *no effect* on the *construction* of the “**commutator map**” of the above display! — the “**model embedding**”  $\Pi_{\mathbb{M}^\Theta} \hookrightarrow \Pi_\mu(\mathbb{M}^\Theta) \times \Pi_C(\mathbb{M}^\Theta)$  may be **reconstructed algorithmically** from the mono-theta environment  $\mathbb{M}^\Theta$ . Thus, in summary,

the various constructions discussed in (iii) that underlie the **mono-theta-theoretic cyclotomic rigidity isomorphism** of Definition 1.1, (ii), are **stabilized** by the natural action by  $\Pi_C(\mathbb{M}^\Theta)$ , hence, in particular, by the natural action by  $(\Pi_C(\mathbb{M}^\Theta) \supseteq) \Delta_C(\mathbb{M}^\Theta) \rightarrow \Delta_C(\mathbb{M}^\Theta)/\Delta_{\underline{X}}(\mathbb{M}^\Theta) \cong \mathbb{F}_l^{\times \pm}$ .

Here, we remark that the fact that these constructions are stabilized by the action of  $\Delta_{\underline{X}}(\mathbb{M}^\Theta)$  is “*less interesting*” in the sense that the automorphisms of  $\Pi_{\underline{X}}(\mathbb{M}^\Theta)$  that arise from the conjugation action by  $\Delta_{\underline{X}}(\mathbb{M}^\Theta)$  *lift* [indeed, “*almost uniquely*”! — cf. [EtTh], Corollary 2.18, (iv)] to automorphisms of  $\mathbb{M}^\Theta$ , hence stabilize the constructions under consideration as a *consequence* of the *functoriality* of these constructions with respect to *automorphisms* [cf. [EtTh], Corollary 2.19, (i)]. It is for this reason that, in the present context, it is natural to regard the *symmetry properties of interest* as being symmetries with respect to the *quotient*  $\Delta_C(\mathbb{M}^\Theta) \rightarrow \Delta_C(\mathbb{M}^\Theta)/\Delta_{\underline{X}}(\mathbb{M}^\Theta) \cong \mathbb{F}_l^{\times \pm}$ . On the other hand, the approach of the above discussion via *model embeddings* to this **full symmetry** with respect to  $\mathbb{F}_l^{\times \pm}$  may also be regarded as being simply an *explicit computation*, in the case of this  $\mathbb{F}_l^{\times \pm}$ -symmetry, of the **functoriality** of the constructions under consideration with respect to **isomorphisms** [cf. [EtTh], Corollary 2.19, (i)].

(v) In the context of the discussion following the final display of (iv), it is perhaps of interest to recall that the **symmetries** of **mono-theta environments** relative to the conjugation action by  $\Delta_{\underline{X}}(\mathbb{M}^\Theta)$  are a consequence of the “*shift-ing automorphisms*” discussed in [EtTh], Proposition 2.14, (ii) [cf. the discussion of [EtTh], Remark 2.14.3]. That is to say, despite the fact that *the meromorphic function constituted by the **theta function** does not admit such symmetries*, the corresponding **mono-theta** environment *does* admit such symmetries. This is one important difference between the theory of *mono-theta* environments and the theory of *bi-theta environments* [cf. the discussion of [EtTh], Remark 2.14.3]. Alternatively, the existence of such symmetries may be regarded as

one of the **fundamental** differences between the **mono-theta-theoretic** approach to **cyclotomic rigidity** taken in [EtTh] and the approach to cyclotomic rigidity taken in [IUTchI], Example 5.1, (v), via **Kummer classes** of **rational functions**.

Put another way, this fundamental difference may be thought of as the difference between constructing a cyclotomic rigidity isomorphism from a **line bundle** —

<!-- page 25 -->
i.e., which, in general, admits *more symmetries* than a rational function — and constructing a cyclotomic rigidity isomorphism from a **rational function**. On the other hand, if one attempts to mimick the approach of [EtTh] [i.e., of constructing “*shifting automorphisms*” as in [EtTh], Proposition 2.14, (ii)] in the case of symmetries with respect to the *quotient*  $\Delta_C(\mathbb{M}^\Theta) \rightarrow \Delta_C(\mathbb{M}^\Theta)/\Delta_{\underline{X}}(\mathbb{M}^\Theta) \cong \mathbb{F}_l^{\times \pm}$ , then it is necessary to allow “*denominators of the form  $\frac{1}{l}$* ” when one works with the module  $\Pi_{\mathbb{M}^\Theta}|_{(\iota \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$ . In fact, however, when one computes the *commutator map*  $[-, -]$  considered in (iv), such terms with denominators *vanish*, as a consequence of the fact that  $\Pi_{\mathbb{M}^\Theta}|_{(\iota \cdot \Delta_\Theta)(\mathbb{M}^\Theta)}$  *commutes* with the elements of interest in the computation of this commutator map. It is precisely this state of affairs that allows one to construct an  $\mathbb{F}_l^{\times \pm}$ -**symmetric cyclotomic rigidity isomorphism** as discussed in (iv), that is to say, which, by itself, is somewhat *weaker* than the “full mono-theta environment” [i.e., which does *not* admit  $\mathbb{F}_l^{\times \pm}$ -symmetries unless one allows for *denominators* as discussed above!]. Thus, in summary, by comparison to the approach to cyclotomic rigidity taken in [EtTh], the slightly weaker approach discussed in (iv) may be thought of as corresponding to the difference between constructing a cyclotomic rigidity isomorphism from a **line bundle** and constructing a cyclotomic rigidity isomorphism from the **curvature**, or **first Chern class**, of the line bundle [cf. the discussion of Remark 3.6.5 below].]

One key property of mono-theta environments is that they may be constructed either *group-theoretically* from  $\Pi_{\underline{X}_k}^{\text{tp}}$  or *category-theoretically* from certain tempered Frobenioids related to  $\underline{\underline{X}}_k$ .

## **Proposition 1.2. (Group- and Frobenioid-theoretic Constructions of Mono-theta Environments)**

(i) *Let  $\Pi$  be a **topological group** isomorphic to  $\Pi_{\underline{X}_k}^{\text{tp}}$ . Then there exists a functorial group-theoretic algorithm*

$$\Pi \mapsto \mathbb{M}^\Theta(\Pi)$$

*for constructing from the topological group  $\Pi$  a  $\text{mod } N$  mono-theta environment “up to isomorphism” [cf. [EtTh], Corollary 2.18, (ii)] such that the composite of this algorithm with the algorithm  $\mathbb{M}^\Theta(\Pi) \mapsto \Pi_{\underline{X}}(\mathbb{M}^\Theta(\Pi))$  discussed in Definition 1.1, (i), admits a **functorial isomorphism**  $\Pi \xrightarrow{\sim} \Pi_{\underline{X}}(\mathbb{M}^\Theta(\Pi))$ . Here, the “*isomorphism indeterminacy*” of  $\mathbb{M}^\Theta(\Pi)$  is with respect to a group of “ $\mu_N$ -conjugacy classes” of automorphisms which is of order 1 (respectively, 2) if  $N$  is **odd** (respectively, **even**) [cf. [EtTh], Corollary 2.18, (iv)].*

(ii) *Let  $\mathcal{C}$  be a **category** equivalent to the tempered Frobenioid determined by  $\underline{\underline{X}}_k$  [i.e., the Frobenioid denoted “ $\mathcal{C}$ ” in the discussion at the beginning of [EtTh], §5; the Frobenioid denoted “ $\underline{\underline{\mathcal{F}}_v}$ ” in the discussion of [IUTchI], Example 3.2, (i)]. Thus,  $\mathcal{C}$  admits a natural Frobenioid structure over a **base category**  $\mathcal{D}$  equivalent to  $\mathcal{B}^{\text{temp}}(\Pi_{\underline{X}_k}^{\text{tp}})^0$  [cf. [FrdI], Corollary 4.11, (ii), (iv); [EtTh], Proposition 5.1]. Then there exists a **functorial algorithm***

$$\mathcal{C} \mapsto \mathbb{M}^\Theta(\mathcal{C})$$

<!-- page 26 -->
for constructing from the category  $\mathcal{C}$  a  $\text{mod} N$  **mono-theta environment** [cf. [EtTh], Theorem 5.10, (iii)] such that the composite of this algorithm with the algorithm  $\mathbb{M}^\Theta(\mathcal{C}) \mapsto \Pi_{\underline{X}}(\mathbb{M}^\Theta(\mathcal{C}))$  discussed in Definition 1.1, (i), admits a **functorial isomorphism**  $\mathcal{D} \xrightarrow{\sim} \mathcal{B}^{\text{temp}}(\Pi_{\underline{X}}(\mathbb{M}^\Theta(\mathcal{C})))^0$ .

*Proof.* The assertions of Proposition 1.2 follow immediately from the results of [EtTh] that are quoted in the statements of these assertions.  $\circ$ 

The *cyclotomic rigidity isomorphism* of Definition 1.1, (ii), that arises in the case of the mono-theta environment  $\mathbb{M}^\Theta(\mathcal{C})$  constructed from the tempered Frobenioid  $\mathcal{C}$  [cf. Proposition 1.2, (ii)] is *compatible* with a certain cyclotomic rigidity isomorphism that arises in the theory of [AbsTopIII] [cf. also [FrdII], Theorem 2.4, (ii)] in the following sense.

## **Proposition 1.3. (Compatibility of Cyclotomic Rigidity Isomorphisms)**

In the situation of Proposition 1.2, (ii):

(i) **(Mono-theta Environments Associated to Tempered Frobenioids)**  
For a suitable object  $S \in \text{Ob}(\mathcal{C})$  [cf. [EtTh], Lemma 5.9, (v)], whose image in  $\mathcal{D}$  we denote by  $S^{\text{bs}} \in \text{Ob}(\mathcal{D})$ , the **interior cyclotome**  $(l \cdot \Delta_\Theta)(\mathbb{M}^\Theta(\mathcal{C})) \otimes (\mathbb{Z}/N\mathbb{Z})$  corresponds to a certain **subquotient** of  $\text{Aut}(S^{\text{bs}})$ , which we denote by  $(l \cdot \Delta_\Theta)_S \otimes (\mathbb{Z}/N\mathbb{Z})$ , while the **exterior cyclotome**  $\Pi_\mu(\mathbb{M}^\Theta(\mathcal{C}))$  corresponds to the subgroup  $\mu_N(S) \subseteq \mathcal{O}^\times(S) \subseteq \text{Aut}(S)$ . In particular, the **cyclotomic rigidity isomorphism** of Definition 1.1, (ii), takes the form of an isomorphism

$$(l \cdot \Delta_\Theta)_S \otimes (\mathbb{Z}/N\mathbb{Z}) \xrightarrow{\sim} \mu_N(S) \quad (*^{\text{mono-} \Theta})$$

[cf. [EtTh], Proposition 5.5; [EtTh], Lemma 5.9, (v)].

(ii) **(MLF-Galois Pairs)** Relative to the formal correspondence between *p*-adic Frobenioids [such as the **base-field-theoretic hull**  $\mathcal{C}^{\text{bs-fld}}$  associated to  $\mathcal{C}$  — cf. [EtTh], Definition 3.6, (iv)] and “**MLF-Galois TM-pairs**” in the theory of [AbsTopIII] [cf. [AbsTopIII], Remark 3.1.1], “ $\mu_N(S)$ ” [cf. (i)] corresponds to “ $\mu_{\widehat{\mathbb{Z}}}(M_{\text{TM}}) \otimes (\mathbb{Z}/N\mathbb{Z})$ ” in the theory of [AbsTopIII], §3 [cf. [AbsTopIII], Definition 3.1, (v)], while “ $(l \cdot \Delta_\Theta)_S \otimes (\mathbb{Z}/N\mathbb{Z})$ ” [cf. (i)] corresponds to “ $\mu_{\widehat{\mathbb{Z}}}(\Pi_X) \otimes (\mathbb{Z}/N\mathbb{Z})$ ” in the theory of [AbsTopIII], §1 [cf. [AbsTopIII], Theorem 1.9, (b); [AbsTopIII], Remark 1.10.1, (ii); [IUTchI], Remark 3.1.2, (iii)]. In particular, by composing the inverse of the natural isomorphism “ $\mu_{\widehat{\mathbb{Z}}}(G_k) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\Pi_X)$ ” of [AbsTopIII], Corollary 1.10, (c), with the inverse of the natural isomorphism “ $\mu_{\widehat{\mathbb{Z}}}(M_{\text{TM}}) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(G)$ ” of [AbsTopIII], Remark 3.2.1, we obtain **another cyclotomic rigidity isomorphism**

$$(l \cdot \Delta_\Theta)_S \otimes (\mathbb{Z}/N\mathbb{Z}) \xrightarrow{\sim} \mu_N(S) \quad (*^{\text{bs-Gal}})$$

[cf. the various identifications/correspondences of notation discussed above].

(iii) **(Compatibility)** The cyclotomic rigidity isomorphisms  $(*^{\text{mono-} \Theta})$ ,  $(*^{\text{bs-Gal}})$  of [EtTh], [AbsTopIII] [cf. (i), (ii)] **coincide**.

<!-- page 27 -->
*Proof.* Assertions (i), (ii) follow immediately from the results and definitions of [EtTh], [AbsTopIII] that are quoted in the statements of these assertions. Assertion (iii) follows immediately from the fact that in the situation where the Frobenioid  $\mathcal{C}$  involved is not just “some abstract category”, but rather arises from familiar objects of scheme theory [cf. the theory of [EtTh], §1!], both isomorphisms (\*<sup>mono- $\Theta$</sup> ), (\*<sup>bs-Gal</sup>) *coincide with the conventional identification* between the cyclotomes involved that arises from *conventional scheme theory*.  $\circ$ 

**Proposition 1.4. (Étale Theta Functions of Standard Type)** *Let  $\Pi$  be as in Proposition 1.2, (i). Then there are **functorial group-theoretic algorithms** [cf. [EtTh], Corollary 2.18, (i)]*

$$\Pi \mapsto \Pi_{\underline{\underline{Y}}}(\Pi); \quad \Pi \mapsto (l \cdot \Delta_{\Theta})(\Pi)$$

*for constructing from  $\Pi$  the open subgroup  $\Pi_{\underline{\underline{Y}}}(\Pi) \subseteq \Pi$  corresponding to the tempered covering “ $\check{\underline{Y}}$ ” [cf. the discussion preceding [EtTh], Definition 2.7] and a certain subquotient  $(l \cdot \Delta_{\Theta})(\Pi)$  of  $\Pi$  [cf. the subquotient “ $(l \cdot \Delta_{\Theta})(\mathbb{M}^{\Theta})$ ” of Definition 1.1, (i)], as well as a functorial group-theoretic algorithm*

$$\Pi \mapsto \underline{\underline{\theta}}(\Pi) \subseteq H^1(\Pi_{\check{\underline{Y}}}(\Pi), (l \cdot \Delta_{\Theta})(\Pi))$$

— cf. the **constant multiple rigidity** property of [EtTh], Corollary 2.19, (iii)  
— for constructing from  $\Pi$  the set  $\underline{\underline{\theta}}(\Pi)$  of  $\mu_l$ -multiples [i.e., where  $\mu_l$  denotes the group of  $l$ -th roots of unity] of the reciprocal of the “ $(l \cdot \underline{\underline{Z}} \times \mu_2)$ -orbit  $\check{\eta}^{\Theta, l \cdot \underline{\underline{Z}} \times \mu_2}$  of an  $l$ -th root of the **étale theta function of standard type**” of [EtTh], Definition 2.7. In this context, we shall write

$$_{\infty} \underline{\underline{\theta}}(\Pi) \subseteq \varinjlim_J H^1(\Pi_{\check{\underline{Y}}}(\Pi)|_J, (l \cdot \Delta_{\Theta})(\Pi))$$

— where  $_{\infty} \underline{\underline{\theta}}(\Pi)$  denotes the subset of elements of the direct limit of cohomology modules in the display for which some [positive integer] **multiple** [i.e., some [positive integer] **power**, if one writes these modules “multiplicatively”] coincides, **up to torsion**, with an element of  $\underline{\underline{\theta}}(\Pi)$ ;  $J$  ranges over the finite index open subgroups of  $\Pi$ ; the notation “ $|_J$ ” denotes the fiber product “ $\times_{\Pi} J$ ”.

*Proof.* The assertions of Proposition 1.4 follow immediately from the results and definitions of [EtTh] that are quoted in the statements of these assertions.  $\circ$ 

**Remark 1.4.1.** Before proceeding, let us recall from [EtTh], §1, §2, the theory surrounding the “*étale theta functions of standard type*” that appeared in Proposition 1.4.

(i) Write

$$\underline{\underline{X}}_k \rightarrow \underline{X}_k \rightarrow \underline{C}_k$$

for the *hyperbolic orbicurves of type  $(1, l$ -tors)*,  $(1, l\text{-tors})_{\pm}$  determined by  $\underline{\underline{X}}_k$  [cf. [EtTh], Proposition 2.4]. Thus,  $\underline{X}_k$  has a unique *zero cusp* [i.e., the unique cusp fixed by the action of the Galois group  $\text{Gal}(\underline{X}_k/\underline{C}_k)$ ]. Write

$$\mu_{-} \in \underline{X}_k(k)$$

<!-- page 28 -->
for the *unique torsion point of order 2* whose closure in any stable model of  $\underline{X}_k$  over  $\mathcal{O}_k$  intersects the same irreducible component of the special fiber of the stable model as the zero cusp [cf. the discussion of [IUTchI], Example 4.4, (i)].

(ii) The *unique order two automorphism*  $\iota_{\underline{X}}$  of  $\underline{X}_k$  over  $k$  [cf. [EtTh], Remark 2.6.1] lies over an *order two automorphism*  $\iota_{\underline{X}}$  [cf. [EtTh], Remark 2.6.1] and corresponds at the level of *tempered fundamental groups* [cf., e.g., [SemiAnbd], Theorem 6.4] to the unique order two  $\Delta_{\underline{X}_k}^{\text{tp}}$ -outer automorphism of  $\Pi_{\underline{X}_k}^{\text{tp}}$  over  $G_k$ , which, by abuse of notation, we shall also denote by  $\iota_{\underline{X}}$ . Write

$$\ddot{\underline{Y}}_k \rightarrow \underline{Y}_k \rightarrow \underline{X}_k$$

for the tempered coverings of  $\underline{X}_k$  that correspond, respectively, to the open subgroups  $\Pi_{\dot{\underline{Y}}_k}^{\text{tp}} \stackrel{\text{def}}{=} \Pi_{\dot{\underline{Y}}}(\Pi_{\underline{X}_k}^{\text{tp}}) \subseteq \Pi_{\underline{X}_k}^{\text{tp}}$  [cf. Proposition 1.4],  $\Pi_{\underline{Y}_k}^{\text{tp}} \stackrel{\text{def}}{=} \Pi_{\underline{Y}}(\Pi_{\underline{X}_k}^{\text{tp}}) \stackrel{\text{def}}{=} \Pi_{\underline{Y}}(\mathbb{M}^\Theta(\Pi_{\underline{X}_k}^{\text{tp}})) \subseteq \Pi_{\underline{X}_k}^{\text{tp}}$  [cf. Definition 1.1, (i); Proposition 1.2, (i)]. Since  $k$  contains a *primitive 4l-th root of unity*, it follows from the definition of an “étale theta function of standard type” [cf. [EtTh], Definition 1.9, (ii); [EtTh], Definition 2.7] that *there exist rational points*

$$(\mu_-)_{\dot{\underline{Y}}} \in \ddot{\underline{Y}}_k(k), \quad (\mu_-)_{\underline{X}} \in \underline{X}_k(k)$$

*such that*  $(\mu_-)_{\dot{\underline{Y}}} \mapsto (\mu_-)_{\underline{X}} \mapsto \mu_-$ . Since  $\iota_{\underline{X}}$  *fixes*  $\mu_-$ , it follows immediately that  $\iota_{\underline{X}}$  *fixes the*  $\text{Gal}(\underline{X}_k/\underline{X}_k)$ -*orbit* of  $(\mu_-)_{\underline{X}}$ , hence [since  $\text{Aut}(\underline{X}_k) \cong \mathbb{Z}/2l\mathbb{Z}$ , where we recall that  $l \neq 2$  — cf. [EtTh], Remark 2.6.1] that  $\iota_{\underline{X}}$  *fixes*  $(\mu_-)_{\underline{X}}$ . One verifies immediately that this implies that there exists an *order two automorphism*  $\iota_{\dot{\underline{Y}}}$  of  $\ddot{\underline{Y}}_k$  lifting  $\iota_{\underline{X}}$  which is *uniquely determined up to*  $l \cdot \mathbb{Z}$ -*conjugacy and composition with an element*  $\in \text{Gal}(\ddot{\underline{Y}}_k/\underline{Y}_k)$  by the condition that it *fix* the  $\text{Gal}(\ddot{\underline{Y}}_k/\underline{Y}_k)$ -*orbit of some element* [which, by abuse of notation, we shall continue to denote by “ $(\mu_-)_{\dot{\underline{Y}}}$ ”] of the  $\text{Gal}(\ddot{\underline{Y}}_k/\underline{X}_k)$ -*orbit* of  $(\mu_-)_{\dot{\underline{Y}}}$ . Here, we think of  $l \cdot \mathbb{Z}$ ,  $\text{Gal}(\ddot{\underline{Y}}_k/\underline{Y}_k) (\cong \mathbb{Z}/2\mathbb{Z})$  as the subquotients appearing in the *natural exact sequence*

$$1 \rightarrow \text{Gal}(\ddot{\underline{Y}}_k/\underline{Y}_k) \rightarrow \text{Gal}(\ddot{\underline{Y}}_k/\underline{X}_k) \rightarrow l \cdot \mathbb{Z} \rightarrow 1$$

determined by the coverings  $\ddot{\underline{Y}}_k \rightarrow \underline{Y}_k \rightarrow \underline{X}_k$ . Again, by abuse of notation, we shall also denote by  $\iota_{\dot{\underline{Y}}}$  the corresponding  $\Delta_{\ddot{\underline{Y}}_k}^{\text{tp}} (= \Delta_{\underline{X}_k}^{\text{tp}} \cap \Pi_{\ddot{\underline{Y}}_k}^{\text{tp}})$ -outer automorphism of  $\Pi_{\ddot{\underline{Y}}_k}^{\text{tp}}$ . We shall refer to the various automorphisms  $\iota_{\underline{X}}$ ,  $\iota_{\dot{\underline{Y}}}$  as **inversion automorphisms** [cf. [EtTh], Proposition 1.5, (iii)]. Write

$$D_{\mu_-} \subseteq \Pi_{\ddot{\underline{Y}}_k}$$

for the *decomposition group* of  $(\mu_-)_{\dot{\underline{Y}}}$  [which is well-defined up to  $\Delta_{\ddot{\underline{Y}}_k}^{\text{tp}}$ -conjugacy] — so  $D_{\mu_-}$  is determined by  $\iota_{\dot{\underline{Y}}}$  up to  $\Delta_{\dot{\underline{Y}}_k}^{\text{tp}} (\stackrel{\text{def}}{=} \Delta_Y(\mathbb{M}^\Theta(\Pi_{\underline{X}_k}^{\text{tp}})))$ -*conjugacy* [cf. the notation of Remark 1.1.1, (i)]. We shall refer to either of the pairs

$$(\iota_{\dot{\underline{Y}}} \in \text{Aut}(\ddot{\underline{Y}}_k), (\mu_-)_{\dot{\underline{Y}}}); \quad (\iota_{\dot{\underline{Y}}} \in \text{Aut}(\Pi_{\ddot{\underline{Y}}_k}^{\text{tp}})/\text{Inn}(\Delta_{\ddot{\underline{Y}}_k}^{\text{tp}}), D_{\mu_-})$$

<!-- page 29 -->
as a **pointed inversion automorphism**. Again, we recall from [EtTh], Definition 1.9, (ii); [EtTh], Definition 2.7, that

*an “étale theta function of standard type” is defined precisely by the condition that its restriction to  $D_{\mu_-}$  be a **2l-th root of unity**.*

**Proposition 1.5. (Projective Systems of Mono-theta Environments)** *In the notation of the above discussion, let*

$$\mathbb{M}_*^\Theta = \{\dots \rightarrow \mathbb{M}_{M'}^\Theta \rightarrow \mathbb{M}_M^\Theta \rightarrow \dots\}$$

*be a **projective system of mono-theta environments** — where  $\mathbb{M}_M^\Theta$  is a mod  $M$  mono-theta environment [which is isomorphic to the mod  $M$  model mono-theta environment determined by  $\underline{X}_k$ ], and the index  $M$  of the projective system varies **multiplicatively** among the elements of  $\mathbb{N}_{\geq 1}$  [cf. [EtTh], Corollary 2.19, (ii), (iii)]. Then:*

*(i) Such a projective system is **uniquely determined, up to isomorphism, by  $\underline{X}_k$**  [cf. Remark 1.5.1 below; the **discrete rigidity** property of [EtTh], Corollary 2.19, (ii)].*

*(ii) The transition morphisms of the resulting projective system of topological groups  $\{\dots \rightarrow \Pi_{\underline{X}}(\mathbb{M}_{M'}^\Theta) \rightarrow \Pi_{\underline{X}}(\mathbb{M}_M^\Theta) \rightarrow \dots\}$  [cf. the notation of Definition 1.1, (i)] are all isomorphisms. Moreover, any isomorphism of topological groups  $\Pi_{\underline{X}}(\mathbb{M}_{M'}^\Theta) \xrightarrow{\sim} \Pi_{\underline{X}}(\mathbb{M}_M^\Theta)$ , where  $M$  divides  $M'$ , **lifts** to a morphism of mono-theta environments  $\mathbb{M}_{M'}^\Theta \rightarrow \mathbb{M}_M^\Theta$  [cf. [EtTh], Corollary 2.18, (iv)]. Thus, to simplify the notation, we shall **identify** these topological groups via these transition morphisms and denote the resulting topological group by the notation  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ . In particular, we have an **open subgroup**  $\Pi_{\check{Y}}(\mathbb{M}_*^\Theta) \subseteq \Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ , a **subquotient**  $(l \cdot \Delta_\Theta)(\mathbb{M}_*^\Theta)$  of  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ , and a **quotient**  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta) \rightarrow G(\mathbb{M}_*^\Theta)$  [cf. Definition 1.1, (i); Proposition 1.4].*

*(iii) The projective system of exterior cyclotomes  $\{\dots \rightarrow \Pi_\mu(\mathbb{M}_{M'}^\Theta) \rightarrow \Pi_\mu(\mathbb{M}_M^\Theta) \rightarrow \dots\}$  [cf. the notation of Definition 1.1, (i)] determines a projective limit **exterior cyclotome**  $\Pi_\mu(\mathbb{M}_*^\Theta)$  which is equipped with a uniquely determined **cyclotomic rigidity isomorphism***

$$(l \cdot \Delta_\Theta)(\mathbb{M}_*^\Theta) \xrightarrow{\sim} \Pi_\mu(\mathbb{M}_*^\Theta)$$

*[i.e., obtained by applying the cyclotomic rigidity isomorphisms of Definition 1.1, (ii), to the various members of the projective system  $\mathbb{M}_*^\Theta$ ]. In particular, [cf. Proposition 1.4] we obtain a **functorial algorithm***

$$\mathbb{M}_*^\Theta \mapsto \theta_{\underline{\text{env}}}(\mathbb{M}_*^\Theta) \subseteq H^1(\Pi_{\check{Y}}(\mathbb{M}_*^\Theta), \Pi_\mu(\mathbb{M}_*^\Theta))$$

— where one may think of the “env” as an abbreviation of the term “[mono-theta] **environment**” — for constructing from  $\mathbb{M}_*^\Theta$  an **exterior cyclotome version**

<!-- page 30 -->
 $\underline{\theta}_{\text{env}}(\mathbb{M}_*^\Theta)$  of  $\underline{\theta}(\Pi)$  [i.e., by transporting  $\underline{\theta}(\Pi)$  via the above cyclotomic rigidity isomorphism] — cf. [EtTh], Corollary 2.19, (iii). In this context, we shall write

$$\infty_{\underline{\text{env}}} \underline{\theta}(\mathbb{M}_*^\Theta) \subseteq \varinjlim_J H^1(\Pi_{\check{Y}}(\mathbb{M}_*^\Theta)|_J, \Pi_{\mu}(\mathbb{M}_*^\Theta))$$

— where  $\infty_{\underline{\text{env}}} \underline{\theta}(\mathbb{M}_*^\Theta)$  denotes the subset of elements of the direct limit of cohomology modules in the display for which some [positive integer] **multiple** [i.e., some [positive integer] **power**, if one writes these modules “multiplicatively”] coincides, **up to torsion**, with an element of  $\underline{\theta}_{\text{env}}(\mathbb{M}_*^\Theta)$ ;  $J$  ranges over the finite index open subgroups of  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ .

(iv) Suppose that  $\mathbb{M}_*^\Theta$  arises from a **tempered Frobenioid**  $\mathcal{C}$  [cf. Propositions 1.2, (ii); 1.3]. Then this construction of  $\underline{\theta}_{\text{env}}(\mathbb{M}_*^\Theta)$  [cf. (iii)] is **compatible** with the **Kummer-theoretic construction** of the étale theta function — i.e., by considering Galois actions on roots of the **Frobenioid-theoretic theta function** [cf. the theory of [EtTh], §5]. In particular, it is compatible with the **Kummer theory of the base-field-theoretic hull**  $\mathcal{C}^{\text{bs-fld}}$  [cf. [FrdII], Theorem 2.4; [AbsTopIII], Proposition 3.2, (ii); [AbsTopIII], Remark 3.1.1].

*Proof.* The assertions of Proposition 1.5 follow immediately from the results and definitions of [EtTh] [as well as [FrdII], [AbsTopIII]] that are quoted in the statements of these assertions.  $\circ$ 

**Remark 1.5.1.** We recall in passing that one important consequence of the *discrete rigidity* property established in [EtTh], Corollary 2.19, (ii) — which, in effect, allows one to restrict one’s attention to  $l \cdot \underline{\mathbb{Z}}\text{-translates}$  [i.e., as opposed to  $l \cdot \hat{\underline{\mathbb{Z}}}\text{-translates}$ ] of the usual theta function — is the resulting *compatibility* of projective systems of mono-theta environments [as in Proposition 1.5] with the **discrete structure** inherent in the various isomorphs of the monoid  $\mathbb{N}$  that appear in the structure of the *tempered Frobenioids* that arise in the theory [cf. [EtTh], Remark 2.19.4; [EtTh], Remark 5.10.4, (i), (ii)].

**Remark 1.5.2.** Note that, in the notation of Proposition 1.5, (iii), by considering “*tautological Kummer classes*” of elements of  $\Pi_{\mu}(\mathbb{M}_*^\Theta)$ , one obtains a natural  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ -*equivariant injection*

$$\Pi_{\mu}(\mathbb{M}_*^\Theta) \otimes \mathbb{Q}/\mathbb{Z} \hookrightarrow \varinjlim_J H^1(\Pi_{\check{Y}}(\mathbb{M}_*^\Theta)|_J, \Pi_{\mu}(\mathbb{M}_*^\Theta))$$

whose image is equal to the *torsion subgroup* of the codomain of the injection. Indeed, it follows immediately from the fact that  $\Pi_{\mu}(\mathbb{M}_*^\Theta)$  is torsion-free that the torsion subgroup of the codomain of the displayed injection may be identified with the torsion subgroup of

$$\varinjlim_J H^1(J_G, \Pi_{\mu}(\mathbb{M}_*^\Theta))$$

— where  $J$  ranges over the finite index open subgroups of  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ ; we write  $J_G$  for the image of  $J$  in  $G(\mathbb{M}_*^\Theta)$ . The desired conclusion thus follows immediately from

<!-- page 31 -->
the well-known Kummer theory of MLF's, i.e., the fact that the Kummer map  $(\Pi_{\mu}(\mathbb{M}_{*}^{\Theta}) \otimes \mathbb{Q}/\mathbb{Z})^J \rightarrow H^1(J_G, \Pi_{\mu}(\mathbb{M}_{*}^{\Theta}))$  [where the superscript “ $J$ ” denotes the submodule of  $J$ -invariants] is injective with image equal to the torsion subgroup of the codomain.

Before proceeding, we review a certain portion of the theory of [AbsTopII] that is relevant to the content of the present §1.

**Proposition 1.6. (Cores and Cuspidalizations)** *Let  $\Pi$  be as in Proposition 1.2, (i). Write  $\Delta \subseteq \Pi$  for the [group-theoretic! — cf., e.g., [AbsAnab], Lemma 1.3.8] subgroup corresponding to  $\Delta_{\underline{X}_k}^{\text{tp}}$ . Then:*

(i) **(Cores)** *There exists a **functorial group-theoretic algorithm** [cf. [AbsTopII], Corollary 3.3, (i); [AbsTopII], Remark 3.3.3]*

$$\Pi \mapsto \{(\Pi \subseteq \Pi_C(\Pi) \rightarrow \Pi/\Delta\}$$

*for constructing from  $\Pi$  a topological group  $\Pi_C(\Pi)$  equipped with an augmentation [i.e., a surjection]  $\Pi_C(\Pi) \rightarrow \Pi/\Delta$  — whose kernel we denote by  $\Delta_C(\Pi)$  — that contains  $\Pi$  as an open subgroup in a fashion that is compatible with the respective surjections to  $\Pi/\Delta$  and which satisfies the property that when  $\Pi = \Pi_{\underline{X}_k}^{\text{tp}}$ , the inclusion  $\Pi \subseteq \Pi_C(\Pi)$  may be naturally identified with the inclusion  $\Pi_{\underline{X}_k}^{\text{tp}} \subseteq \Pi_{C_k}^{\text{tp}}$ .*

(ii) **(Elliptic Cuspidalizations)** *Let  $N$  be a positive integer. Then there exists a **functorial group-theoretic algorithm** [cf. [AbsTopII], Corollary 3.3, (iii); [AbsTopII], Remark 3.3.3]*

$$\Pi \mapsto \{\Pi_{U_N}(\Pi) \rightarrow \Pi\}$$

*for constructing from  $\Pi$  a topological group  $\Pi_{U_N}(\Pi)$  equipped with a surjection  $\Pi_{U_N}(\Pi) \rightarrow \Pi$  [so the augmentation  $\Pi \rightarrow \Pi/\Delta$  determines, by composition, an augmentation  $\Pi_{U_N}(\Pi) \rightarrow \Pi/\Delta$ ] such that when  $\Pi = \Pi_{\underline{X}_k}^{\text{tp}}$ , the surjection  $\Pi_{U_N}(\Pi) \rightarrow \Pi$  may be naturally identified with a certain surjection — i.e., “elliptic cuspidalization” — that arises from a certain open immersion determined by the  $N$ -torsion points of a once-punctured elliptic curve that forms a double covering of  $C_k$  [cf. [AbsTopII], Corollary 3.3, (iii)].*

*Proof.* The assertions of Proposition 1.6 follow immediately from the results of [AbsTopII] that are quoted in the statements of these assertions [cf. also Remark 1.6.1 below].  $\circ$ 

**Remark 1.6.1.** We recall in passing that the construction of Proposition 1.6, (i), amounts, in effect, to the computation of various *centralizers of the image of various open subgroups of  $\Pi/\Delta$  in the outer automorphism groups of various open subgroups of  $\Delta$* . In a similar vein, the construction of Proposition 1.6, (ii), amounts to the computation of various *outer isomorphisms between various subquotients of*

<!-- page 32 -->
 $\Delta$  that are compatible with the outer actions of various open subgroups of  $\Pi/\Delta$ . More generally, although in Proposition 1.6, we restricted our attention to the construction of *cores* and *elliptic cuspidalizations*, an analogous result may be obtained for more general functorial group-theoretic algorithms involving “*chains of elementary operations*”, as discussed in [AbsTopI], §4 — e.g., for *Belyi cuspidalizations*, as discussed in [AbsTopII], Corollary 3.7.

Next, we proceed to discuss the “*multiradial*” interpretation of the theory of [EtTh] that is of interest in the context of the present series of papers. We begin by examining various examples of the sort of situation that gives rise to such an interpretation.

### **Example 1.7. Radial and Coric Data I: Generalities.**

(i) In the following discussion, we would like to consider a certain “*type of mathematical data*”, which we shall refer to as **radial data**. This notion of a “type of mathematical data” may be *formalized* — cf. [IUTchIV], §3, for more details. From the point of view of the present discussion, one may think of a “type of mathematical data” as the input or output data of a “functorial algorithm” [cf. the discussion of [IUTchI], Remark 3.2.1]. At a more concrete level, we shall assume that this “type of mathematical data” gives rise to a *category*

$$\mathcal{R}$$

— i.e., each of whose *objects* is a specific collection of radial data, and each of whose *morphisms* is an isomorphism. In the following discussion, we shall also consider another “type of mathematical data”, which we shall refer to as **coric data**. Write

$$\mathcal{C}$$

for the category obtained by considering specific collections of coric data and isomorphisms of collections of coric data. In addition, we shall assume that we are given a *functorial algorithm* — which we shall refer to as **radial** — whose *input data* consists of a collection of radial data, and whose *output data* consists of a collection of coric data. Thus, this functorial algorithm gives rise to a *functor*  $\Phi : \mathcal{R} \rightarrow \mathcal{C}$ . In the following discussion, we shall assume that this functor is *essentially surjective*. We shall refer to the category  $\mathcal{R}$  and the functor  $\Phi$  as *radial* and to the category  $\mathcal{C}$  as *coric*. Finally, if  $I$  is some *nonempty index set*, then we shall often consider collections

$$\{\Phi_i : \mathcal{R}_i \rightarrow \mathcal{C}\}_{i \in I}$$

of copies of  $\Phi$  and  $\mathcal{R}$ , such that the various copies of  $\Phi$  have the *same codomain*  $\mathcal{C}$  — cf. Fig. 1.1 below. Thus, one may think of each  $\mathcal{R}_i$  as the category of radial data *equipped with a label*  $i \in I$ , and isomorphisms of such data.

(ii) We shall refer to a triple  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  [or to the triple consisting of the corresponding “types of mathematical objects” and “functorial algorithm”] of the sort discussed in (i) as a **radial environment**. If  $\Phi$  is *full*, then we shall refer to the radial environment under consideration as **multiradial**. We shall refer to a radial environment which is not multiradial as **uniradial**. Suppose that the radial environment  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  under consideration is *uniradial*. Then an object of  $\mathcal{R}$  may, in general, *lose* a certain portion of its *rigidity* — i.e., may be subject to a

<!-- page 33 -->
certain **additional indeterminacy** — when it is mapped to  $\mathcal{C}$ . Put another way, in general, an object of  $\mathcal{C}$  is *imparted* with a certain **additional rigidity** — i.e., *loses* a certain portion of its *indeterminacy* — when one fixes a *lifting* of the object to  $\mathcal{R}$ . Thus, in summary,

the condition that  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  be multiradial may be thought of as a condition to the effect that the *application of the radial algorithm does not result in any loss of rigidity*.

Finally, we observe that, if  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  is an *arbitrary radial environment* such that *any two collections of radial data are isomorphic*, then one may define the associated **[tautological] multiradialization**

$$(\mathcal{R}^{\text{mtz}}, \mathcal{C}, \Phi^{\text{mtz}} : \mathcal{R}^{\text{mtz}} \rightarrow \mathcal{C})$$

of this radial environment as follows: A collection of *radial data*

$$(R, C, \alpha)$$

of this *multiradialization* consists of an object  $R$  of  $\mathcal{R}$ , an object  $C$  of  $\mathcal{C}$ , and the *full poly-isomorphism* [cf. [IUTchI], §0]  $\alpha : \Phi(R) \xrightarrow{\sim} C$ . An *isomorphism of collections of radial data*  $(R, C, \alpha) \xrightarrow{\sim} (R^*, C^*, \alpha^*)$  of the *multiradialization* consists of a pair of isomorphisms  $R \xrightarrow{\sim} R^*, C \xrightarrow{\sim} C^*$  [which are necessarily compatible with  $\alpha, \alpha^*$ ]. The *coric data* of the *multiradialization* is taken to be the coric data of the original radial environment  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$ . The **radial algorithm** of the *multiradialization* is taken to be the assignment

$$(R, C, \alpha) \mapsto C$$

— whose associated radial functor is clearly *full* [cf. our assumption that any two collections of radial data are *isomorphic*!] and *essentially surjective*, hence determines a **[tautologically!] multiradial environment**  $(\mathcal{R}^{\text{mtz}}, \mathcal{C}, \Phi^{\text{mtz}} : \mathcal{R}^{\text{mtz}} \rightarrow \mathcal{C})$ , together with a *natural functor*  $\mathcal{R} \rightarrow \mathcal{R}^{\text{mtz}}$  [i.e., given by the assignment  $R \mapsto (R, \Phi(R), \Phi(R) \xrightarrow{\sim} \Phi(R))$ ]. Indeed,

the **tautological multiradialization** of the given radial environment may be thought of as the result of “*forgetting, in a minimal possible fashion, the uniradiality*” of the original radial environment  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$ .

![Fig. 1.1 (picture of the figure from the PDF)](figures/IUTch-II/p033-fig-1.1.png)

Fig. 1.1: Radial functors valued in a single coric category

<!-- page 34 -->
(iii) In passing, we pause to observe that one way to think of the significance of the *multiradiality* of a radial environment  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  is as follows: Write

$$\mathcal{R} \times_{\mathcal{C}} \mathcal{R}$$

for the category whose *objects* are triples  $(R_1, R_2, \alpha)$  consisting of a pair of objects  $R_1, R_2$  of  $\mathcal{R}$  and an isomorphism  $\alpha : \Phi(R_1) \xrightarrow{\sim} \Phi(R_2)$  between the images of  $R_1, R_2$  via  $\Phi$ , and whose *morphisms* are the morphisms [in the evident sense] between such triples [cf. the discussion of the “*categorical fiber product*” given in [FrdI], §0]. Write  $\mathfrak{sw} : \mathcal{R} \times_{\mathcal{C}} \mathcal{R} \xrightarrow{\sim} \mathcal{R} \times_{\mathcal{C}} \mathcal{R}$  for the functor  $(R_1, R_2, \alpha) \mapsto (R_2, R_1, \alpha^{-1})$  obtained by *switching* the two factors of  $\mathcal{R}$ . Then

one formal consequence of the **multiradiality** of a radial environment  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  is the property that the **switching functor**  $\mathfrak{sw} : \mathcal{R} \times_{\mathcal{C}} \mathcal{R} \xrightarrow{\sim} \mathcal{R} \times_{\mathcal{C}} \mathcal{R}$  *preserves the isomorphism class* of objects of  $\mathcal{R} \times_{\mathcal{C}} \mathcal{R}$ .

Indeed, one verifies immediately that this multiradiality is, in fact, *equivalent* to the condition that every object  $(R_1, R_2, \alpha)$  of  $\mathcal{R} \times_{\mathcal{C}} \mathcal{R}$  be isomorphic to the object  $(R_1, R_1, \text{id} : \Phi(R_1) \xrightarrow{\sim} \Phi(R_1))$  [which is manifestly left unchanged by the switching functor].

(iv) Next, suppose that we are given another radial environment  $(\mathcal{R}^\dagger, \mathcal{C}^\dagger, \Phi^\dagger : \mathcal{R}^\dagger \rightarrow \mathcal{C}^\dagger)$ . We shall refer to the “type of mathematical object”/“functorial algorithm” that gives rise to  $\mathcal{R}^\dagger$  (respectively,  $\mathcal{C}^\dagger; \Phi^\dagger$ ) as *daggered radial data* (respectively, *daggered coric data*; the *daggered radial functorial algorithm*). Also, let us suppose that we are given a 1-commutative diagram

$$\begin{array}{ccc} \mathcal{R} & \xrightarrow{\Psi_{\mathcal{R}}} & \mathcal{R}^\dagger \\ \downarrow \Phi & & \downarrow \Phi^\dagger \\ \mathcal{C} & \xrightarrow{\Psi_{\mathcal{C}}} & \mathcal{C}^\dagger \end{array}$$

— where  $\Psi_{\mathcal{R}}$  and  $\Psi_{\mathcal{C}}$  arise from “functorial algorithms”. If  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  is *multiradial* (respectively, *uniradial*), then we shall refer to  $\Psi_{\mathcal{R}}$  as **multiradially defined** (respectively, **uniradially defined**), or [when there is no fear of confusion between  $\Phi$  and  $\Psi_{\mathcal{R}}$ ] as **multiradial** (respectively, **uniradial**). If  $\Psi_{\mathcal{R}}$  admits a 1-factorization  $\Xi_{\mathcal{R}} \circ \Phi$  for some  $\Xi_{\mathcal{R}} : \mathcal{C} \rightarrow \mathcal{R}^\dagger$  that arises from a functorial algorithm, then we shall say that  $\Psi_{\mathcal{R}}$  is **corically defined**, or [when there is no fear of confusion] **coric**. Thus, by considering the case where  $\mathcal{R} = \mathcal{C}$ ,  $\Phi = \text{id}_{\mathcal{R}}$ , *one may think of the notion of a corically defined  $\Psi_{\mathcal{R}}$  as a sort of special case of the notion of a multiradial  $\Psi_{\mathcal{R}}$* .

(v) Suppose that we are in the situation of (iv), and that  $\Psi_{\mathcal{R}}$  is **multiradially defined**. Then one way to think of the significance of the multiradiality of  $\Psi_{\mathcal{R}}$  is as follows:

The multiradiality of  $\Psi_{\mathcal{R}}$  renders it possible to consider the **simultaneous execution** of the functorial algorithm corresponding to  $\Psi_{\mathcal{R}}$  relative to various collections of radial input data indexed by the set  $I$  [cf. Fig. 1.1] in a fashion that is compatible with the **identification** of the **coric** portions [i.e., corresponding to  $\Phi$ ] of these collections of radial input data

<!-- page 35 -->
— cf. Remark 1.9.1 below for more on this point of view. That is to say, at a more technical level, if one implements this identification of the various coric portions by means of various *gluing isomorphisms in  $\mathcal{C}$* , then the multiradiality of  $\Psi_{\mathcal{R}}$  implies that one may *lift* these gluing isomorphisms in  $\mathcal{C}$  to gluing isomorphisms in  $\mathcal{R}$ ; one may then apply  $\Psi_{\mathcal{R}}$  to these gluing isomorphisms in  $\mathcal{R}$  to obtain gluing isomorphisms of the output data of  $\Psi_{\mathcal{R}}$ . Put another way, if one assumes instead that  $\Psi_{\mathcal{R}}$  is *uniradial*, then the output data of  $\Psi_{\mathcal{R}}$  depends, a priori, on the “*additional rigidity*” [cf. (ii)] of objects of  $\mathcal{R}$  relative to these images in  $\mathcal{C}$ ; thus, if one attempts to identify these images in  $\mathcal{C}$  via *arbitrary* gluing isomorphisms in  $\mathcal{C}$ , then one does not have any way to compute the effect of such gluing isomorphisms on the output data of  $\Psi_{\mathcal{R}}$ .

**Remark 1.7.1.** One way to understand the significance of the fullness condition in the definition of a *multiradial environment* is as a condition that allows one to execute a sort of **parallel transport** operation between “*fibers*” of the radial functor  $\Phi : \mathcal{R} \rightarrow \mathcal{C}$  [cf. the notation of Example 1.7, (iv)] — i.e., by *lifting* isomorphisms in  $\mathcal{C}$  to isomorphisms in  $\mathcal{R}$  [cf. the discussion of Example 1.7, (v)]. Here, it is perhaps of interest to make the tautological observation that, up to an **indeterminacy** arising from the extent that  $\Phi$  *fails to be faithful*, such liftings are unique. That is to say, whereas a **uniradial environment** may be thought of as a sort of abstraction of the geometric notion of a “**fibration** that is not equipped with a connection”,

a **multiradial environment** may be thought of as a sort of abstraction of the geometric notion of a “*fibration equipped with a connection*” — i.e., that allows one to execute parallel transport operations between the “fibers”.

Relative to this point of view, one may think of the **coric data** as the portion of the radial data of a multiradial environment that is **horizontal** with respect to the “connection structure”. We refer to Remarks 1.9.1, 1.9.2 below for more on the *significance of multiradiality*.

**Example 1.8. Radial and Coric Data II: Concrete Examples.** In this following, we consider various concrete examples of *multiradial environments*, many of which may, in fact, be understood as *special cases* of the notion of the *tautological multiradialization* associated to a suitable choice of radial environment, i.e., as discussed in Example 1.7, (ii).

(i) From the point of view of the theory to be developed in the remainder of the present §1, perhaps the most basic example of a radial environment is the following. We define a collection of *radial data*

$$(\Pi, G, \alpha)$$

to consist of a *topological group*  $\Pi$  isomorphic to  $\Pi_{\underline{X}_k}^{\text{tp}}$ , a *topological group*  $G$  isomorphic to  $G_k$ , and the *full poly-isomorphism* [cf. [IUTchI], §0] of topological groups  $\alpha : \Pi/\Delta \xrightarrow{\sim} G$ , where we write  $\Delta \subseteq \Pi$  for the [group-theoretic! — cf., e.g., [AbsAnab], Lemma 1.3.8] subgroup corresponding to  $\Delta_{\underline{X}_k}^{\text{tp}}$ . An *isomorphism*

<!-- page 36 -->
of *collections of radial data*  $(\Pi, G, \alpha) \xrightarrow{\sim} (\Pi^*, G^*, \alpha^*)$  is defined to be a pair of isomorphisms of topological groups  $\Pi \xrightarrow{\sim} \Pi^*, G \xrightarrow{\sim} G^*$  [which are necessarily compatible with  $\alpha, \alpha^*!$ ]. A collection of *coric data* is defined to be a topological group isomorphic to  $G_k$ ; an *isomorphism of collections of coric data* is defined to be an isomorphism of topological groups. The **radial algorithm** is the algorithm given by the assignment

$$(\Pi, G, \alpha) \mapsto G$$

— whose associated radial functor is *full* and *essentially surjective*, hence determines a *multiradial environment*. Note that this example may be thought of as a sort of formalization in the present context of the situation depicted in [IUTchI], Fig. 3.2, at  $\underline{v} \in \mathbb{V}^{\text{bad}}$  — cf. Fig. 1.2 below. Here, we recall that the topological group “ $G$ ” [which is isomorphic to  $G_k$ ] that appears in the center of Fig. 1.2 is regarded as being known *only up to isomorphism*, and that the various isomorphs of  $\Pi_{\underline{X}_k}$  that appear in the “*spokes*” of Fig. 1.2 may be regarded as various “**arithmetic holomorphic structures**” on “ $G$ ” [cf. [IUTchI], Remark 3.8.1, (iii)].

![Fig. 1.2 (picture of the figure from the PDF)](figures/IUTch-II/p036-fig-1.2.png)

Fig. 1.2: Different arithmetic holomorphic structures on a single coric  $G$ 

(ii) Recall the *functorial group-theoretic algorithm*

$$\Pi \mapsto (\Pi \curvearrowright M_{\text{TM}}(\Pi)) \quad (*_{\text{TM}})$$

of [AbsTopIII], §3 [cf., especially, the functors  $\kappa_{\mathfrak{A}_n}, \phi_{\mathfrak{A}_n}$  of [AbsTopIII], Definition 3.1, (vi); [AbsTopIII], Corollary 3.6, (ii); [IUTchI], Remark 3.1.2] that assigns to a topological group  $\Pi$  isomorphic to  $\Pi_{\underline{X}_k}^{\text{tp}}$  an MLF-Galois  $\text{TM}$ -pair, which we shall denote  $\Pi \curvearrowright M_{\text{TM}}(\Pi)$ , and which is isomorphic to the “*model*” *MLF-Galois*  $\text{TM}$ -pair determined by the natural action of  $\Pi_{\underline{X}_k}^{\text{tp}}$  on the ind-topological monoid  $\mathcal{O}_k^\triangleright$ . In fact, [the union with  $\{0\}$  of] the underlying ind-topological monoid  $M_{\text{TM}}(\Pi)$  is also equipped with a *natural ring structure* [cf. [AbsTopIII], Proposition 3.2, (iii)]. On the other hand, if one is willing to sacrifice this ring structure, then there exists a *functorial group-theoretic algorithm*

$$G \mapsto (G \curvearrowright \mathcal{O}^\triangleright(G)) \quad (*_{\triangleright})$$

[cf. [AbsTopIII], Proposition 5.8, (i)] that assigns to a topological group  $G$  isomorphic to  $G_k$  an MLF-Galois  $\text{TM}$ -pair, which we shall denote  $G \curvearrowright \mathcal{O}^\triangleright(G)$ , and which

<!-- page 37 -->
is isomorphic to the MLF-Galois TM-pair determined by the natural action of  $G_k$  on the ind-topological monoid  $\mathcal{O}_k^\triangleright$ . Moreover, by [AbsTopIII], Proposition 3.2, (iv) [cf. also Remark 1.11.1, (i), (a), below], there is a [uniquely determined] *functorial tautological isomorphism of MLF-Galois TM-pairs*

$$(\Pi \curvearrowright M_{\text{TM}}(\Pi)) \xrightarrow{\sim} (\Pi/\Delta \curvearrowright \mathcal{O}^\triangleright(\Pi/\Delta))|_{\Pi} \quad (*_{\text{TM}\triangleright})$$

— where  $\Delta \subseteq \Pi$  is as in (i), and the notation “ $|_{\Pi}$ ” denotes the restriction of the action of  $\Pi/\Delta$  to an action of  $\Pi$ . Then another important example of a radial environment is the following. We define a collection of *radial data*

$$(\Pi \curvearrowright M_{\text{TM}}(\Pi), G \curvearrowright \mathcal{O}^\triangleright(G), \alpha_\triangleright)$$

to consist of the *output data of the algorithm*  $(*_{\text{TM}})$  associated to a *topological group*  $\Pi$  isomorphic to  $\Pi_{\underline{X}_k}^{\text{tp}}$ , the *output data of the algorithm*  $(*_\triangleright)$  associated to a *topological group*  $G$  isomorphic to  $G_k$ , and the *poly-isomorphism* [cf. [IUTchI], §0] of MLF-Galois TM-pairs

$$\alpha_\triangleright : (\Pi \curvearrowright M_{\text{TM}}(\Pi)) \xrightarrow{\sim} (G \curvearrowright \mathcal{O}^\triangleright(G))|_{\Pi}$$

determined [in light of [AbsTopIII], Proposition 3.2, (iv)] by the composite of the natural surjection  $\Pi \twoheadrightarrow \Pi/\Delta$  with the full poly-isomorphism of topological groups  $\Pi/\Delta \xrightarrow{\sim} G$  [where  $\Delta \subseteq \Pi$  is as in (i)]. An *isomorphism of collections of radial data*  $(\Pi \curvearrowright M_{\text{TM}}(\Pi), G \curvearrowright \mathcal{O}^\triangleright(G), \alpha_\triangleright) \xrightarrow{\sim} (\Pi^* \curvearrowright M_{\text{TM}}(\Pi^*), G^* \curvearrowright \mathcal{O}^\triangleright(G^*), \alpha_\triangleright^*)$  is defined to be a pair of isomorphisms of MLF-Galois TM-pairs  $(\Pi \curvearrowright M_{\text{TM}}(\Pi)) \xrightarrow{\sim} (\Pi^* \curvearrowright M_{\text{TM}}(\Pi^*))$ ,  $(G \curvearrowright \mathcal{O}^\triangleright(G)) \xrightarrow{\sim} (G^* \curvearrowright \mathcal{O}^\triangleright(G^*))$  [which are necessarily compatible with  $\alpha_\triangleright$ ,  $\alpha_\triangleright^*!$ ]. A collection of *coric data* is defined to be the *output data of the algorithm*  $(*_\triangleright)$  for some topological group isomorphic to  $G_k$ ; an *isomorphism of collections of coric data* is defined to be the isomorphism between collections of output data of  $(*_\triangleright)$  associated to an isomorphism of topological groups. The **radial algorithm** is the algorithm given by the assignment

$$(\Pi \curvearrowright M_{\text{TM}}(\Pi), G \curvearrowright \mathcal{O}^\triangleright(G), \alpha_\triangleright) \mapsto (G \curvearrowright \mathcal{O}^\triangleright(G))$$

— whose associated radial functor is *full* and *essentially surjective*, hence determines a *multiradial environment*.

(iii) Let

$$\Gamma \subseteq \widehat{\mathbb{Z}}^\times$$

be a *closed subgroup* [cf. Remark 1.11.1, (i), (ii), below, for more on the significance of  $\Gamma$ ]. Then by considering the *subgroups of invertible elements* of the various ind-topological monoids that appeared in (ii), one obtains *functorial group-theoretic algorithms*

$$\Pi \mapsto (\Pi \curvearrowright M_{\text{TM}}^\times(\Pi)); \quad G \mapsto (G \curvearrowright \mathcal{O}^\times(G)) \quad (*_\times)$$

defined, respectively, on topological groups  $\Pi$  isomorphic to  $\Pi_{\underline{X}_k}^{\text{tp}}$  and  $G$  isomorphic to  $G_k$ . Here, we note that we may think of  $\Gamma$  as acting on the output data of the

<!-- page 38 -->
second algorithm of  $(*_{\times})$  by means of the trivial action on  $G$  and the natural action of  $\widehat{\mathbb{Z}}^\times$  on  $\mathcal{O}^\times(G)$ . Then one obtains another example of a radial environment as follows. We define a collection of *radial data*

$$(\Pi \curvearrowright M_{\mathbb{TM}}^\times(\Pi), G \curvearrowright \mathcal{O}^\times(G), \alpha_{\times})$$

to consist of the *output data of the first algorithm of  $(*_{\times})$*  associated to a *topological group*  $\Pi$  isomorphic to  $\Pi_{\underline{\underline{X}}_k}^{\text{tp}}$ , the *output data of the second algorithm of  $(*_{\times})$*  associated to a *topological group*  $G$  isomorphic to  $G_k$ , and the *poly-isomorphism* [cf. [IUTchI], §0] of ind-topological modules equipped with topological group actions

$$\alpha_{\times} : (\Pi \curvearrowright M_{\mathbb{TM}}^\times(\Pi)) \xrightarrow{\sim} (G \curvearrowright \mathcal{O}^\times(G))|_{\Pi}$$

determined by the  $\Gamma$ -*orbit* of the poly-isomorphism “ $\alpha_{\triangleright}|_{\times}$ ” induced by the poly-isomorphism  $\alpha_{\triangleright}$  of (ii). An *isomorphism of collections of radial data*  $(\Pi \curvearrowright M_{\mathbb{TM}}^\times(\Pi), G \curvearrowright \mathcal{O}^\times(G), \alpha_{\times}) \xrightarrow{\sim} (\Pi^* \curvearrowright M_{\mathbb{TM}}^\times(\Pi^*), G^* \curvearrowright \mathcal{O}^\times(G^*), \alpha_{\times}^*)$  is defined to consist of the isomorphism of ind-topological modules equipped with topological group actions  $(\Pi \curvearrowright M_{\mathbb{TM}}^\times(\Pi)) \xrightarrow{\sim} (\Pi^* \curvearrowright M_{\mathbb{TM}}^\times(\Pi^*))$  induced by an isomorphism of topological groups  $\Pi \xrightarrow{\sim} \Pi^*$ , together with a  $\Gamma$ -*multiple* of the isomorphism of ind-topological modules equipped with topological group actions  $(G \curvearrowright \mathcal{O}^\times(G)) \xrightarrow{\sim} (G^* \curvearrowright \mathcal{O}^\times(G^*))$  induced by an isomorphism of topological groups  $G \xrightarrow{\sim} G^*$  [so one verifies immediately that these isomorphisms are compatible with  $\alpha_{\times}, \alpha_{\times}^*$  in the evident sense]. A collection of *coric data* is defined to be the *output data of the second algorithm of  $(*_{\times})$*  for some topological group isomorphic to  $G_k$ ; an *isomorphism of collections of coric data* is defined to be a  $\Gamma$ -*multiple* of the isomorphism between collections of output data of  $(*_{\times})$  associated to an isomorphism of topological groups. The **radial algorithm** is the algorithm given by the assignment

$$(\Pi \curvearrowright M_{\mathbb{TM}}^\times(\Pi), G \curvearrowright \mathcal{O}^\times(G), \alpha_{\times}) \mapsto (G \curvearrowright \mathcal{O}^\times(G))$$

— whose associated radial functor is *full* and *essentially surjective*, hence determines a *multiradial environment*.

(iv) By considering the *subgroups of torsion elements* of the various ind-topological monoids that appeared in (ii) and (iii), one obtains *functorial group-theoretic algorithms*

$$\Pi \mapsto (\Pi \curvearrowright M_{\mathbb{TM}}^\mu(\Pi)); \quad G \mapsto (G \curvearrowright \mathcal{O}^\mu(G)) \quad (*_{\mu})$$

defined, respectively, on topological groups  $\Pi$  isomorphic to  $\Pi_{\underline{\underline{X}}_k}^{\text{tp}}$  and  $G$  isomorphic to  $G_k$  — i.e., a “*cyclotomic version*” of the algorithms of  $(*_{\times})$  [cf. (iii)]. Moreover, by forming the quotients  $M_{\mathbb{TM}}^{\times\mu}(-) \stackrel{\text{def}}{=} M_{\mathbb{TM}}^\times(-)/M_{\mathbb{TM}}^\mu(-)$ ,  $\mathcal{O}^{\times\mu}(-) \stackrel{\text{def}}{=} \mathcal{O}^\times(-)/\mathcal{O}^\mu(-)$ , one obtains *functorial group-theoretic algorithms*

$$\Pi \mapsto (\Pi \curvearrowright M_{\mathbb{TM}}^{\times\mu}(\Pi)); \quad G \mapsto (G \curvearrowright \mathcal{O}^{\times\mu}(G)) \quad (*_{\times\mu})$$

defined, respectively, on topological groups  $\Pi$  isomorphic to  $\Pi_{\underline{\underline{X}}_k}^{\text{tp}}$  and  $G$  isomorphic to  $G_k$  — i.e., a “*co-cyclotomic version*” of the algorithms of  $(*_{\times})$  [cf. (iii)]. Now one verifies easily that

<!-- page 39 -->
by replacing the symbol “ $\times$ ” in (iii) by the symbol “ $\mu$ ” or, alternatively, by the symbol “ $\times\mu$ ”,

one obtains, respectively, “*cyclotomic*” and “*co-cyclotomic*” versions of the example treated in (iii). In the case of “ $\times\mu$ ”, let us write

$$\mathrm{Ism}(G)$$

for the **compact** *topological group* of  **$G$ -isometries** of  $\mathcal{O}^{\times\mu}(G)$ , i.e.,  $G$ -equivariant automorphisms of the ind-topological module  $\mathcal{O}^{\times\mu}(G)$  that, for each open subgroup  $H \subseteq G$ , *preserve* the “lattice” in  $\mathcal{O}^{\times\mu}(G)^H$  determined by the *image* of  $\mathcal{O}^{\times}(G)^H$  [i.e., where the superscript “ $H$ ” denotes the submodule of  $H$ -invariants]. Let

$$\Gamma^{\times\mu} \subseteq \mathrm{Ism}(-)$$

be a *closed subgroup*, i.e., a collection of closed subgroups of each  $\mathrm{Ism}(G)$  that is preserved by arbitrary isomorphisms of topological groups  $G_1 \xrightarrow{\sim} G_2$ . Then one verifies easily that, in the “*co-cyclotomic*” version discussed above of the example treated in (iii),

one may replace the “ $\Gamma$ ” in (iii) by such a “ $\Gamma^{\times\mu}$ ”.

Finally, we observe that one example of such a “ $\Gamma^{\times\mu}$ ” — which we shall denote by means of the notation

$$\mathrm{Ism}$$

— is the case where one takes  $\Gamma^{\times\mu}$  to be the entire group “ $\mathrm{Ism}(-)$ ”; another example of such a “ $\Gamma^{\times\mu}$ ” is the image  $\mathrm{Im}(\widehat{\mathbb{Z}}^\times)$  of the natural homomorphism  $\widehat{\mathbb{Z}}^\times \rightarrow \mathbb{Z}_p^\times \hookrightarrow \mathrm{Ism}$ .

(v) Another example of a radial environment may be obtained as follows. We define a collection of *radial data*

$$(\Pi \curvearrowright M_{\mathrm{TM}}^\mu(\Pi), G \curvearrowright \mathcal{O}^{\times\mu}(G), \alpha_{\mu, \times\mu})$$

to consist of the *output data of the first algorithm* of  $(*_\mu)$  associated to a *topological group*  $\Pi$  isomorphic to  $\Pi_{\underline{X}}^\mathrm{tp}$ , the *output data of the second algorithm* of  $(*_{\times\mu})$  associated to a *topological group*  $G$  isomorphic to  $G_k$ , and the *poly-morphism* [cf. [IUTchI], §0] of ind-topological modules equipped with topological group actions

$$\alpha_{\mu, \times\mu} : (\Pi \curvearrowright M_{\mathrm{TM}}^\mu(\Pi)) \rightarrow (G \curvearrowright \mathcal{O}^{\times\mu}(G))|_{\Pi}$$

determined by the full poly-isomorphism  $\Pi/\Delta \xrightarrow{\sim} G$  [cf. (i)] and the **trivial** homomorphism  $M_{\mathrm{TM}}^\mu(\Pi) \rightarrow \mathcal{O}^{\times\mu}(G)$  — i.e., the composite of the natural homomorphisms  $M_{\mathrm{TM}}^\mu(\Pi) \subseteq M_{\mathrm{TM}}^\times(\Pi) \xrightarrow{\sim} \mathcal{O}^{\times}(G) \twoheadrightarrow \mathcal{O}^{\times\mu}(G)$  [where the “ $\xrightarrow{\sim}$ ” arises from the poly-isomorphism  $\alpha_{\times}$  of (iii)]. An *isomorphism of collections of radial data*  $(\Pi \curvearrowright M_{\mathrm{TM}}^\mu(\Pi), G \curvearrowright \mathcal{O}^{\times\mu}(G), \alpha_{\mu, \times\mu}) \xrightarrow{\sim} (\Pi^* \curvearrowright M_{\mathrm{TM}}^\mu(\Pi^*), G^* \curvearrowright \mathcal{O}^{\times\mu}(G^*), \alpha_{\mu, \times\mu}^*)$  is defined to consist of the isomorphism of ind-topological modules equipped with topological group actions  $(\Pi \curvearrowright M_{\mathrm{TM}}^\mu(\Pi)) \xrightarrow{\sim} (\Pi^* \curvearrowright M_{\mathrm{TM}}^\mu(\Pi^*))$  induced by an isomorphism of topological groups  $\Pi \xrightarrow{\sim} \Pi^*$ , together with a  $\Gamma^{\times\mu}$ -*multiple* of the isomorphism of ind-topological modules equipped with topological group actions

<!-- page 40 -->
 $(G \curvearrowright \mathcal{O}^{\times \mu}(G)) \xrightarrow{\sim} (G^* \curvearrowright \mathcal{O}^{\times \mu}(G^*))$  induced by an isomorphism of topological groups  $G \xrightarrow{\sim} G^*$  [so one verifies immediately that these isomorphisms are compatible with  $\alpha_{\mu, \times \mu}, \alpha_{\mu, \times \mu}^*$  in the evident sense]. A collection of *coric data* is defined to be the *output data of the second algorithm of  $(*_{\times \mu})$*  for some topological group isomorphic to  $G_k$ ; an *isomorphism of collections of coric data* is defined to be a  $\Gamma^{\times \mu}$ -multiple of the isomorphism between collections of output data of  $(*_{\times \mu})$  associated to an isomorphism of topological groups. [That is to say, the definition of the coric data is the same as in the “*co-cyclotomic*” version discussed in (iv).] The **radial algorithm** is the algorithm given by the assignment

$$(\Pi \curvearrowright M_{\text{TM}}^{\mu}(\Pi), G \curvearrowright \mathcal{O}^{\times \mu}(G), \alpha_{\mu, \times \mu}) \mapsto (G \curvearrowright \mathcal{O}^{\times \mu}(G))$$

— whose associated radial functor is *full* and *essentially surjective*, hence determines a *multiradial environment*.

(vi) By replacing the notation “ $M_{\text{TM}}^{\mu}(\Pi)$ ” in the discussion of (v) by the notation “ $\Pi_{\mu}(\mathbb{M}_{*}^{\Theta}(\Pi)) \otimes \mathbb{Q}/\mathbb{Z}$ ” [cf. Propositions 1.2, (i); 1.5, (i), (iii)], one verifies immediately that one obtains an “*exterior-cyclotomic version*” of the *multiradial environment* constructed in (v).

(vii) In the discussion to follow, we shall also consider the *functorial group-theoretic algorithms*

$$\Pi \mapsto (\Pi \curvearrowright M_{\text{TM}}^{\text{gp}}(\Pi)); \quad G \mapsto (G \curvearrowright \mathcal{O}^{\text{gp}}(G)) \quad (*_{\text{gp}})$$

obtained by passing to the respective *groupifications* of the monoids  $M_{\text{TM}}(\Pi), \mathcal{O}^{\triangleright}(G)$ , as well as the *functorial group-theoretic algorithms*

$$\Pi \mapsto (\Pi \curvearrowright M_{\text{TM}}^{\widehat{\text{gp}}}(\Pi)); \quad G \mapsto (G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G)) \quad (*_{\widehat{\text{gp}}})$$

obtained by passing to the respective inductive limits of the *profinite completions* of  $M_{\text{TM}}^{\text{gp}}(\Pi)^J, \mathcal{O}^{\text{gp}}(G)^J$  [i.e., where the superscript “ $J$ ” denotes the submodule of  $J$ -invariants], as  $J$  ranges over the open subgroups of  $\Pi$  or  $G$ . Thus, there is a *natural action* of  $\Gamma$  on the underlying ind-topological modules of  $M_{\text{TM}}^{\widehat{\text{gp}}}(\Pi), \mathcal{O}^{\widehat{\text{gp}}}(G)$ ; by considering the  $\Gamma$ -*orbit* of the poly-isomorphism induced by the poly-isomorphism  $\alpha_{\triangleright}$  of (ii), one obtains a *poly-isomorphism*

$$\alpha_{\widehat{\text{gp}}} : (\Pi \curvearrowright M_{\text{TM}}^{\widehat{\text{gp}}}(\Pi)) \xrightarrow{\sim} (G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G))|_{\Pi}$$

that is *compatible* [in the evident sense] with the poly-isomorphism  $\alpha_{\times}$  of (iii).

(viii) The following example of a radial environment is another variant of the example of (iii). We define a collection of *radial data*

$$(\Pi \curvearrowright M_{\text{TM}}(\Pi), G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G), \alpha_{\triangleright, \times \mu})$$

to consist of the *output data of the algorithm of  $(*_{\text{TM}})$*  associated to a *topological group*  $\Pi$  isomorphic to  $\Pi_X^{\text{tp}}$ , the *output data of the second algorithm of  $(*_{\widehat{\text{gp}}})$* 

<!-- page 41 -->
[cf. (vii)] associated to a *topological group*  $G$  isomorphic to  $G_k$ , and the following *diagram*  $\alpha_{\triangleright, \times \mu}$  of *poly-morphisms* of ind-topological monoids equipped with topological group actions

$$\begin{aligned} (\Pi \curvearrowright M_{\text{TM}}(\Pi)) & \hookrightarrow (\Pi \curvearrowright M_{\text{TM}}^{\widehat{\text{gp}}}(\Pi)) \\ & \xrightarrow{\sim} (G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G))|_{\Pi} & \hookrightarrow (G \curvearrowright \mathcal{O}^{\times}(G))|_{\Pi} \\ & & \rightarrow (G \curvearrowright \mathcal{O}^{\times \mu}(G))|_{\Pi} \end{aligned}$$

— where the “ $\hookrightarrow$ ” denotes the natural inclusion; the “ $\xrightarrow{\sim}$ ” denotes the poly-isomorphism  $\alpha_{\widehat{\text{gp}}}$  of (vii); the “ $\hookrightarrow$ ” denotes the natural inclusion; the “ $\rightarrow$ ” denotes the natural surjection. An *isomorphism of collections of radial data*  $(\Pi \curvearrowright M_{\text{TM}}(\Pi), G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G), \alpha_{\triangleright, \times \mu}) \xrightarrow{\sim} (\Pi^* \curvearrowright M_{\text{TM}}(\Pi^*), G^* \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G^*), \alpha_{\triangleright, \times \mu}^*)$  is defined to consist of the isomorphism of ind-topological monoids equipped with topological group actions  $(\Pi \curvearrowright M_{\text{TM}}(\Pi)) \xrightarrow{\sim} (\Pi^* \curvearrowright M_{\text{TM}}(\Pi^*))$  induced by an isomorphism of topological groups  $\Pi \xrightarrow{\sim} \Pi^*$ , together with a  $\Gamma$ -*multiple* of the isomorphism of ind-topological modules equipped with topological group actions  $(G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G)) \xrightarrow{\sim} (G^* \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G^*))$  induced by an isomorphism of topological groups  $G \xrightarrow{\sim} G^*$  [so one verifies immediately that these isomorphisms are compatible with  $\alpha_{\triangleright, \times \mu}, \alpha_{\triangleright, \times \mu}^*$  in the evident sense]; here, we note that any such isomorphism  $(G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G)) \xrightarrow{\sim} (G^* \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G^*))$  induces isomorphisms  $(G \curvearrowright \mathcal{O}^{\times}(G)) \xrightarrow{\sim} (G^* \curvearrowright \mathcal{O}^{\times}(G^*)), (G \curvearrowright \mathcal{O}^{\times \mu}(G)) \xrightarrow{\sim} (G^* \curvearrowright \mathcal{O}^{\times \mu}(G^*))$  in a fashion compatible with  $\alpha_{\triangleright, \times \mu}, \alpha_{\triangleright, \times \mu}^*$ . The definition of *coric data* and *isomorphisms of collections of coric data* is the same as in (v) [i.e., where one takes “ $\Gamma^{\times \mu}$ ” to be the image  $\text{Im}(\Gamma)$  of  $\Gamma \subseteq \widehat{\mathbb{Z}}^{\times}$ ]. The **radial algorithm** is the algorithm given by the assignment

$$(\Pi \curvearrowright M_{\text{TM}}(\Pi), G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G), \alpha_{\triangleright, \times \mu}) \mapsto (G \curvearrowright \mathcal{O}^{\times \mu}(G))$$

— whose associated radial functor is *full* and *essentially surjective*, hence determines a *multiradial environment*.

(ix) Note that if  $G$  is a topological group isomorphic to  $G_k$ , then, in addition to  $G \curvearrowright \mathcal{O}^{\times}(G), G \curvearrowright \mathcal{O}^{\times \mu}(G)$ , one may also construct the *log-shell*  $\mathcal{I}(G) \subseteq \mathcal{O}^{\times \mu}(G)$  [i.e.,  $p^{-1}$  times the image of the  $G$ -invariants of  $\mathcal{O}^{\times}(G)$  in  $\mathcal{O}^{\times \mu}(G)$  — cf. [AbsTopIII], Proposition 5.8, (ii)]. In particular, if one replaces the notation “ $G \curvearrowright \mathcal{O}^{\times \mu}(G)$ ” in the discussion of (v), (vi), and (viii) by the notation “ $(G \curvearrowright \mathcal{O}^{\times \mu}(G), \mathcal{I}(G) \subseteq \mathcal{O}^{\times \mu}(G))$ ” [i.e., “ $G \curvearrowright \mathcal{O}^{\times \mu}(G)$  equipped with its associated log-shell”], then one verifies immediately that one obtains a “*log-shell version*” of the *multiradial environments* constructed in (v), (vi), and (viii).

**Remark 1.8.1.** In the context of the various examples given in Example 1.8, (iii), (iv), (v), (vi), (vii), (viii), and (ix), it is useful to note that

*no automorphism of  $\mathcal{O}^{\times \mu}(G)$  induced by an element of  $\text{Aut}(G)$  [e.g., an element of  $G$ , regarded as an inner automorphism of  $G$ ] coincides with an automorphism of  $\mathcal{O}^{\times \mu}(G)$  induced by an element of  $\Gamma$  that has nontrivial image in  $\mathbb{Z}_p^{\times}$ .*

<!-- page 42 -->
Indeed, this follows immediately by observing that the composite with the  $p$ -adic logarithm of the *cyclotomic character* of  $G$  determines [in light of the definition of  $\mathcal{O}^\times(G)$ , in terms of abelianizations of open subgroups of  $G$  — cf. [AbsTopIII], Proposition 5.8, (i)] a natural surjection  $\mathcal{O}^\times \mu(G) \rightarrow \mathbb{Q}_p$ , which [cf., e.g., [AbsAnab], Proposition 1.2.1, (vi)] is  $\text{Aut}(G)$ -equivariant, relative to the *trivial* action of  $\text{Aut}(G)$  on  $\mathbb{Q}_p$ , and  $\Gamma$ -equivariant, relative to the *natural* action of  $\Gamma \subseteq \widehat{\mathbb{Z}}^\times$  [via the natural surjection  $\widehat{\mathbb{Z}}^\times \rightarrow \mathbb{Z}_p^\times$ ] on  $\mathbb{Q}_p$ .

### Example 1.9. Radial and Coric Data III: Graphs of Functorial Group-theoretic Algorithms.

(i) Let  $\mathcal{E}$  and  $\mathcal{F}$  be *categories* that arise from “types of mathematical data” [cf. the discussion of Example 1.7, (i)];  $\Xi : \mathcal{E} \rightarrow \mathcal{F}$  a *functor* that arises from a “functorial algorithm” [cf. the discussion of Example 1.7, (i)]. Then one may define a new *category*  $\mathcal{G}$  — that also arises from a “type of mathematical data” — as follows: the *objects* of  $\mathcal{G}$  are pairs  $(E, \Xi(E))$ , where  $E \in \text{Ob}(\mathcal{E})$ , and  $\Xi(E) \in \text{Ob}(\mathcal{F})$  is the image of  $E$  via  $\Xi$ ; the *morphisms* of  $\mathcal{G}$  are the pairs of arrows  $(f : E \rightarrow E', \Xi(f) : \Xi(E) \rightarrow \Xi(E'))$ . We shall refer to  $\mathcal{G}$  [or the “type of mathematical data” that gives rise to  $\mathcal{G}$ ] as the *graph of*  $\Xi$ . Note that this construction was applied, in effect, in the discussion of the various radial environments constructed in Example 1.8. Finally, we observe that we have *natural functors*  $\mathcal{E} \rightarrow \mathcal{G}$  [given by  $E \mapsto (E, \Xi(E))$ ],  $\mathcal{G} \rightarrow \mathcal{E}$  [given by  $(E, \Xi(E)) \mapsto E$ ],  $\mathcal{G} \rightarrow \mathcal{F}$  [given by  $(E, \Xi(E)) \mapsto \Xi(E)$ ].

(ii) In the notation of (i), suppose that  $\mathcal{E}$  is the category of topological groups isomorphic to  $\Pi_{X_k}^{\text{tp}}$  and isomorphisms of topological groups, and that  $\Xi$  is some “*functorial group-theoretic algorithm*” [whose input data consists of a topological group isomorphic to  $\Pi_{X_k}^{\text{tp}}$ ]. Let  $(\mathcal{R}, \mathcal{C}, \Phi)$  be the *radial environment* of Example 1.8, (i). Then composing the functor  $\mathcal{R} \rightarrow \mathcal{E}$  given by the assignment  $(\Pi, G, \alpha) \mapsto \Pi$  with  $\Xi : \mathcal{E} \rightarrow \mathcal{F}$  yields a functor  $\mathcal{R} \rightarrow \mathcal{F}$ , whose *graph* we denote by  $\mathcal{R}^\dagger$ . Thus, by considering the natural functors  $\Psi_{\mathcal{R}} : \mathcal{R} \rightarrow \mathcal{R}^\dagger$  [cf. (i)],  $\mathcal{R}^\dagger \rightarrow \mathcal{R} \rightarrow \mathcal{C}$ , and taking  $\mathcal{C}^\dagger \stackrel{\text{def}}{=} \mathcal{C}$ , we obtain a *diagram* as in the display of Example 1.7, (iv). Since  $(\mathcal{R}, \mathcal{C}, \Phi)$  is a *multiradial environment*, it thus follows that  $\Psi_{\mathcal{R}}$  is *multiradially defined* [cf. Example 1.7, (iv)]. That is to say, by using the radial environment of Example 1.8, (i), one concludes that

any “*functorial group-theoretic algorithm*” whose input data consists of a topological group isomorphic to  $\Pi_{X_k}^{\text{tp}}$  gives rise — in a *tautological* fashion [cf. the discussion of *tautological multiradializations* in Example 1.7, (ii)] — to a *multiradially defined* functor.

This approach will be discussed further in Remark 1.9.1 below.

(iii) On the other hand, one may also construct a *radial environment* as follows. We define a collection of *radial data* to be a topological group  $\Pi$  isomorphic to  $\Pi_{X_k}^{\text{tp}}$ , and an *isomorphism of collections of radial data* to be an isomorphism of topological groups. The definitions of *coric data* and *isomorphisms of collections of coric data* are the same as in Example 1.8, (i). The *radial functor*  $\Phi : \mathcal{R} \rightarrow \mathcal{C}$  is defined via the assignment  $\Pi \mapsto \Pi/\Delta$  [cf. the notation of Example 1.8, (i)]. Thus,  $\Phi$  *fails to be full*

<!-- page 43 -->
[cf., e.g., [AbsTopIII], §I3; [AbsTopIII], Remark 1.9.1]. That is to say,  $(\mathcal{R}, \mathcal{C}, \Phi)$  is a *uniradial environment*. Now suppose that  $\Xi : \mathcal{E} \rightarrow \mathcal{F}$  is as in (ii). Then since  $\mathcal{R}$  may be identified with  $\mathcal{E}$ , the graph of  $\Xi : \mathcal{R} = \mathcal{E} \rightarrow \mathcal{F}$  yields a category  $\mathcal{R}^\dagger$  equipped with natural functors  $\Psi_{\mathcal{R}} : \mathcal{R} \rightarrow \mathcal{R}^\dagger$ ,  $\Phi^\dagger : \mathcal{R}^\dagger \rightarrow \mathcal{R} \rightarrow \mathcal{C}^\dagger \stackrel{\text{def}}{=} \mathcal{C}$ . In particular, we obtain a *diagram* as in the display of Example 1.7, (iv). Since  $(\mathcal{R}, \mathcal{C}, \Phi)$  is a *uniradial environment*, it thus follows that  $\Psi_{\mathcal{R}}$  is *uniradially defined* [cf. Example 1.7, (iv)]. That is to say, by using the radial environment just defined, one concludes that

any “*functorial group-theoretic algorithm*” whose input data consists of a topological group isomorphic to  $\Pi_{\underline{\underline{X}}_k}^{\text{tp}}$  also gives rise — in a *tautological* fashion — to a *uniradially defined* functor.

This approach will be discussed further in Remark 1.9.1 below.

(iv) Let  $\Pi$  be a topological group isomorphic to  $\Pi_{\underline{\underline{X}}_k}^{\text{tp}}$ ;  $\Delta \subseteq \Pi$  the subgroup of Example 1.8, (i). Recall the isomorphism “ $\mu_{\widehat{\mathcal{Z}}}(G_k) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(\Pi_X)$ ” of [AbsTopIII], Corollary 1.10, (c), which is constructed by means of a “*functorial group-theoretic algorithm*”. The inverse of this isomorphism yields a *cyclotomic rigidity isomorphism*

$$(l \cdot \Delta_{\Theta})(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(\Pi/\Delta)$$

[cf. the discussion of Proposition 1.3, (ii)] — where we write “ $(l \cdot \Delta_{\Theta})(\Pi)$ ” for the [group-theoretic!] subquotient of  $\Pi$  discussed in [EtTh], Corollary 2.18, (i). Thus, in summary, one has a “*functorial group-theoretic algorithm*” whose *input data* consists of the topological group  $\Pi$ , and whose *output data* may be thought of as consisting of  $\Pi$ , the two topological  $\Pi$ -modules “ $(l \cdot \Delta_{\Theta})(\Pi)$ ”, “ $\mu_{\widehat{\mathcal{Z}}}(\Pi/\Delta)$ ”, and the above isomorphism of  $\Pi$ -modules  $(l \cdot \Delta_{\Theta})(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(\Pi/\Delta)$ . Thus, if one takes this “*functorial group-theoretic algorithm*” to be the algorithm that gives rise to the functor  $\Xi$  in the discussion of (ii) and (iii), then one concludes that the above cyclotomic rigidity isomorphism  $(l \cdot \Delta_{\Theta})(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(\Pi/\Delta)$  may be thought of as giving rise to either

- (a) a *multiradially defined* functor, via the approach of (ii), or
- (b) a *uniradially defined* functor, via the approach of (iii).

On the other hand, there is also another way to obtain a *multiradially defined* functor from this cyclotomic rigidity isomorphism, as follows. Let  $(\mathcal{R}, \mathcal{C}, \Phi)$  be the *multiradial environment* of Example 1.8, (i). Now define a collection of *daggered radial data*

$$(\Pi, G, \alpha, (l \cdot \Delta_{\Theta})(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(G))$$

to consist of *radial data*  $(\Pi, G, \alpha)$  as in Example 1.8, (i), together with the *poly-isomorphism*  $(l \cdot \Delta_{\Theta})(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(G)$  obtained by composing the above cyclotomic rigidity isomorphism “ $(l \cdot \Delta_{\Theta})(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(\Pi/\Delta)$ ” with the poly-isomorphism  $\mu_{\widehat{\mathcal{Z}}}(\Pi/\Delta) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(G)$  induced by the poly-isomorphism  $\alpha : \Pi/\Delta \xrightarrow{\sim} G$ . Thus, the poly-isomorphism  $(l \cdot \Delta_{\Theta})(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathcal{Z}}}(G)$  consists not of a single isomorphism of topological modules, but rather of an *Aut(G)-orbit* — or, more precisely, a  $\Gamma$ -*orbit*, where  $\Gamma \subseteq \widehat{\mathcal{Z}}^\times$  is the image of  $\text{Aut}(G)$  via the cyclotomic character on  $\text{Aut}(G)$  [cf. [AbsAnab], Proposition 1.2.1, (vi)] — of isomorphisms of topological modules. An

<!-- page 44 -->
*isomorphism of collections of daggered radial data* is defined to be an isomorphism between the underlying collections of radial data [which is necessarily compatible with the poly-isomorphism of topological modules that constitutes the final member of the collections of daggered radial data in question]. Thus, if we take  $\mathcal{C}^\dagger \stackrel{\text{def}}{=} \mathcal{C}$ , then the “functorial group-theoretic algorithm” that gives rise to the cyclotomic rigidity isomorphism “ $(l \cdot \Delta_\Theta)(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\Pi/\Delta)$ ” yields a *functor*  $\Psi_{\mathcal{R}} : \mathcal{R} \rightarrow \mathcal{R}^\dagger$  [that arises from a “functorial algorithm”], together with a *diagram* as in the display of Example 1.7, (iv). That is to say,

- (c) this *multiradially defined* functor  $\Psi_{\mathcal{R}} : \mathcal{R} \rightarrow \mathcal{R}^\dagger$  yields an alternative [i.e., relative to (a)] multiradial approach to representing the “functorial group-theoretic algorithm” that gives rise to the cyclotomic rigidity isomorphism “ $(l \cdot \Delta_\Theta)(\Pi) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\Pi/\Delta)$ ”.

This is the approach taken in Corollary 1.11, (b), below.

**Remark 1.9.1.** In general, the portion of the “functorial group-theoretic algorithm” that appears in the discussion of Example 1.9, (ii), (iii), and (iv), which involves the quotient  $\Pi/\Delta$  of  $\Pi$  will depend not only on the structure of the abstract topological group underlying  $\Pi/\Delta$ , but also on the structure of  $\Pi/\Delta$  as a *quotient* of  $\Pi$  — i.e., from the point of view of the discussion of Example 1.8, (i), on the “*arithmetic holomorphic structure*” on the topological group  $\Pi/\Delta$  determined by this quotient structure. In fact, the *original motivation* for the introduction of the “*multiradial terminology*” of Example 1.7 was precisely to study the extent to which such “functorial group-theoretic algorithms” could be formulated in such a way as to **compute**

*which* portions of the output data of such algorithms *do indeed depend* in an essential way on the “**arithmetic holomorphic structure**” and *which portions* are “**mono-analytic**” [cf. [AbsTopIII], §I3], i.e., depend only on the structure of the topological group  $\Pi/\Delta$  [which one thinks of as a sort of “underlying arithmetic real analytic structure” of the “arithmetic holomorphic structures” involved].

From this point of view, the *tautological* approach of Example 1.9, (ii) [i.e., Example 1.9, (iv), (a)], may be thought of as expressing the idea that if one thinks of each of the quotients “ $\Pi/\Delta$ ” in the “*spokes*” of Fig. 1.2 as being equipped with a *fixed* “*arithmetic holomorphic structure*” and hence only related to the coric “*G*” via some indeterminate isomorphism of topological groups, then one obtains a *multiradially defined functor*, i.e., a functor that is *tautologically compatible* with mono-analytic deformations of the various “arithmetic holomorphic structures” that one might impose on the coric “*G*”. Put another way, this multiradially defined algorithm is an algorithm that is *tautologically compatible* with **simultaneous execution on multiple spokes** of Fig. 1.2. By contrast, the *tautological* approach of Example 1.9, (iii) [i.e., Example 1.9, (iv), (b)], may be thought of as expressing the idea that if one tries to *identify* the various quotients “ $\Pi/\Delta$ ” in the “*spokes*” of Fig. 1.2 via arbitrary mono-analytic isomorphisms, then one only obtains a *uniradially defined functor*, i.e., a functor that *fails to be compatible* with mono-analytic identifications [i.e., gluing isomorphisms] of the various “arithmetic holomorphic structures” on the coric “*G*”. Put another way, this uniradially defined algorithm is an algorithm

<!-- page 45 -->
that *can only be consistently executed on* **one spoke at a time**. Finally, the approach of Example 1.9, (iv), (c), expresses the idea that, in the case of the particular cyclotomic rigidity isomorphism under consideration, if one *weakens the rigidity* of this isomorphism by working with this isomorphism up to a *certain indeterminacy*, then one may construct a *multiradially defined functor*, i.e., a functor that is indeed *compatible* with mono-analytic identifications [i.e., gluing isomorphisms] of the various “arithmetic holomorphic structures” on the coric “ $G$ ”, albeit up to a certain *specified indeterminacy*. Thus, the multiradiality obtained in Example 1.9, (iv), (c), depends, in an essential way, on the *content* of the “functorial group-theoretic algorithm” involved. This approach taken in Example 1.9, (iv), (c), is *representative of the approach taken in Corollaries 1.10, 1.11, and 1.12 below*, which may be thought of as “**computations**” of the “**certain indeterminacy**” that one must allow in order to construct a multiradially defined functor as in Example 1.9, (iv), (c).

### **Remark 1.9.2.**

(i) One way to summarize the discussion of Remark 1.9.1 is as follows. If **uniradially defined** functors correspond to constructions that depend, in a strict sense, on the “*arithmetic holomorphic structure*”, while **corically defined** functors correspond to constructions that only depend on the underlying *mono-analytic structure* [i.e., “arithmetic real analytic structure”], then **multiradially defined** functors correspond to constructions that depend on the “*arithmetic holomorphic structure*”, but only in a fashion that is

**compatible** *with a given description of how this arithmetic holomorphic structure is related to — e.g., “**embedded in**” — the underlying mono-analytic structure*.

For instance, in the various *multiradial environments* of Example 1.8, this description of the relation to the underlying mono-analytic structure is given, at a concrete level, by the various poly-morphisms [or diagrams of poly-morphisms] “ $\alpha(-)$ ” that appear in the radial data of these multiradial environments. This point of view is summarized in Fig. 1.3 below.

(ii) From the point of view of the analogy with *connections* discussed in Remark 1.7.1, one may think of a *multiradial environment* as a structure that allows one to execute **parallel transport** operations between **distinct** *arithmetic holomorphic structures*, i.e., to describe what **one** *arithmetic holomorphic structure* looks like from the point of view of a **distinct** *arithmetic holomorphic structure* that is only related to the original arithmetic holomorphic structure via the mono-analytic core.

(iii) From the point of view of the analogy with *connections* discussed in Remark 1.7.1, it is also interesting to observe that one may think of the different approaches to multiradiality discussed in Example 1.9, (iv), (a), (c), as being roughly analogous to the phenomenon of **distinct connection structures** *on a single fibration*. Moreover, of these different approaches, the *tautological*, “*general non-sense*” approach of Example 1.9, (iv), (a), is, in some sense, [not surprisingly!] the “*least interesting*” [although it will at times be of use in the theory of the present series of papers!]. This sort of “general nonsense” approach is reminiscent of the

<!-- page 46 -->
*tautological* approach to constructing connections that occurs in the *p-adic theory of the crystalline site*, i.e., by simply forming the tensor product with

the ring of functions of the PD-envelope along the diagonal of the fiber product of two copies of the space under consideration.

From the point of view of the issue of “describing what one arithmetic holomorphic structure looks like from the point of view of another” [cf. (ii)], the “tautological” approach is not very interesting precisely because it involves working, in effect, with

the “tautological” collection of **“labels of all possible arithmetic holomorphic structures”** — i.e., corresponding to the various choices of **one particular arrow** among the arrows that constitute the poly-morphism denoted “ $\alpha$ ” in Example 1.8, (i) — without describing in *further, more explicit terms* what these various “alien” arithmetic holomorphic structures look like relative to structures determined by a given arithmetic holomorphic structure.

By contrast, the “*non-tautological*” approach to multiradiality of Example 1.9, (iv), (c), by means of the **explicit computation of indeterminacies** is much more interesting in that it yields a *more detailed, explicit description* of a structure [e.g., a cyclotomic rigidity isomorphism] associated to an “alien” arithmetic holomorphic structure in terms of the structure associated to a given arithmetic holomorphic structure.

| <u><i>abstract general nonsense</i></u> | <u><i>inter-universal Teichmüller theory</i></u>                                            | <u><i>classical complex Teichmüller theory</i></u>                               |
|-----------------------------------------|---------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------|
| <b>uniradially</b> defined functors     | arithmetic holomorphic structures                                                           | holomorphic structures                                                           |
| <b>multiradially</b> defined functors   | arithmetic holomorphic structures described in terms of underlying mono-analytic structures | holomorphic structures described in terms of underlying real analytic structures |
| <b>corically</b> defined functors       | underlying mono-analytic structures                                                         | underlying real analytic structures                                              |

![Fig. 1.3 (picture of the figure from the PDF)](figures/IUTch-II/p046-fig-1.3.png)

Fig. 1.3: Uniradiality, Multiradiality, and Coricity

We now proceed to discuss our *main results* concerning *multiradiality*.

**Corollary 1.10.** (Multiradial Mono-theta Cyclotomic Rigidity Isomorphisms) *Write  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  — i.e., in the notation of Example 1.8, (v),*

<!-- page 47 -->
(vi),

$$(\Pi \curvearrowright \Pi_{\mu}(\mathbb{M}_{*}^{\Theta}(\Pi))) \otimes \mathbb{Q}/\mathbb{Z}, G \curvearrowright \mathcal{O}^{\times \mu}(G), \alpha_{\mu, \times \mu} \mapsto (G \curvearrowright \mathcal{O}^{\times \mu}(G))$$

— for the **multiradial environment** constituted by the **exterior-cyclotomic version** [cf. Example 1.8, (vi)] of the multiradial environment discussed in Example 1.8, (v). Consider the **cyclotomic rigidity isomorphism**

$$(l \cdot \Delta_{\Theta})(\Pi) \xrightarrow{\sim} \Pi_{\mu}(\mathbb{M}_{*}^{\Theta}(\Pi)) \quad (*_{\Pi}^{\text{mono-} \Theta})$$

[where we identify  $(l \cdot \Delta_{\Theta})(\mathbb{M}_{*}^{\Theta}(\Pi))$  with  $(l \cdot \Delta_{\Theta})(\Pi)$  — cf. Proposition 1.4] obtained by composing the functorial algorithm  $\Pi \mapsto \mathbb{M}_{*}^{\Theta}(\Pi)$  of Proposition 1.2, (i) [cf. also Proposition 1.5, (i)], with the functorial algorithm for constructing a cyclotomic rigidity isomorphism of Proposition 1.5, (iii). Then the data consisting of the topological group  $\Pi$ , the topological  $\Pi$ -modules constituted by the domain and codomain of  $(*_{\Pi}^{\text{mono-} \Theta})$ , and the isomorphism  $(*_{\Pi}^{\text{mono-} \Theta})$  determines a functor  $\mathcal{R} \rightarrow \mathcal{F}$  [i.e., where  $\mathcal{F}$  denotes the category defined in the evident way so as to accommodate the data just listed] which arises from a functorial algorithm in the topological group  $\Pi$ ; denote the corresponding **graph** [cf. Example 1.9, (i)] by  $\mathcal{R}^{\dagger}$ . In particular, the resulting natural functor  $\Psi_{\mathcal{R}} : \mathcal{R} \rightarrow \mathcal{R}^{\dagger}$  [cf. Example 1.9, (i)] is **multiradially defined**.

*Proof.* The various assertions of Corollary 1.10 follow immediately from the definitions involved.  $\circ$ 

**Remark 1.10.1.** We recall in passing that the domain and codomain of the isomorphism  $(*_{\Pi}^{\text{mono-} \Theta})$  of Corollary 1.10, as well as the isomorphism  $(*_{\Pi}^{\text{mono-} \Theta})$  itself, are constructed from various *subquotients of* [the projective system of topological groups]  $\Delta_{\mathbb{M}_{*}^{\Theta}(\Pi)}$  which are completely determined by the structure of  $\Delta_{\mathbb{M}_{*}^{\Theta}(\Pi)}$  as a projective system of *topological groups*, the subgroups of  $\Delta_{\mathbb{M}_{*}^{\Theta}(\Pi)}$  determined by the *images of the “theta section” portions* of the system of mono-theta environments  $\mathbb{M}_{*}^{\Theta}(\Pi)$ , and the *images* [arising from the natural outer actions involved — cf. Definition 1.1, (i)] of  $(l \cdot \mathbb{Z})(\mathbb{M}_{*}^{\Theta}(\Pi))$  and  $G(\mathbb{M}_{*}^{\Theta}(\Pi))$  in  $\text{Out}(\Delta_{\mathbb{M}_{*}^{\Theta}(\Pi)})$ . Indeed, the algorithms described in the proofs of [EtTh], Corollary 2.18, (i), (iii); [EtTh], Corollary 2.19, (i), for constructing the various subquotients of  $\Delta_{\mathbb{M}_{*}^{\Theta}(\Pi)}$  corresponding to the domain and codomain of  $(*_{\Pi}^{\text{mono-} \Theta})$ , as well as to the graph of the isomorphism  $(*_{\Pi}^{\text{mono-} \Theta})$  itself, depend only on the structure of the projective system of topological groups  $\Delta_{\mathbb{M}_{*}^{\Theta}(\Pi)}$  [cf., e.g., [EtTh], Proposition 2.11, (i)], the subgroups of  $\Delta_{\mathbb{M}_{*}^{\Theta}(\Pi)}$  determined by the images of the “theta section” portions of the system of mono-theta environments  $\mathbb{M}_{*}^{\Theta}(\Pi)$  [cf. [EtTh], Definition 2.13, (ii), (c)], and the construction of the group  $\Delta_C(\Pi)$  [which was reviewed in Proposition 1.6, (i)] containing  $(\Delta_{\mathbb{M}_{*}^{\Theta}(\Pi)} \twoheadrightarrow) \Delta_{\underline{Y}}(\mathbb{M}_{*}^{\Theta}(\Pi)) \subseteq \Delta_{\underline{X}}(\mathbb{M}_{*}^{\Theta}(\Pi)) \cong \Delta$ , which is used to construct the various subquotients that appear in the crucial [EtTh], Proposition 2.12; [EtTh], Proposition 2.14, (i).

**Remark 1.10.2.** In words, the content of Corollary 1.10 may be understood as follows:

<!-- page 48 -->
Since  $\mathcal{O}^{\times\mu}(G)$  is constructed by forming the quotient of  $\mathcal{O}^\times(G)$  by the roots of unity [i.e.,  $\mathcal{O}^\mu(G)$ ] — recall the **triviality** of the homomorphism  $\Pi_\mu(\mathbb{M}_*^\Theta(\Pi)) \otimes \mathbb{Q}/\mathbb{Z} \rightarrow \mathcal{O}^{\times\mu}(G)$  [cf. Example 1.8, (v), (vi)]! — any rigidification of the **cyclotome**  $\Pi_\mu(\mathbb{M}_*^\Theta(\Pi))$  that depends *only* on the structure of the **mono-theta-environment**  $\mathbb{M}_*^\Theta(\Pi)$  will be **tautologically compatible** with the **coricity** of  $\mathcal{O}^{\times\mu}(G)$ , i.e., with the “*sharing of  $\mathcal{O}^{\times\mu}(G)$ ” by distinct arithmetic holomorphic structures* [cf. the discussion of Remark 1.9.1; Fig. 1.4 below].

This contrasts sharply with the situation to be considered in Corollary 1.11 below — cf. Remarks 1.11.3, 1.11.4, below. A similar statement may be made concerning the **subquotient**  $(l \cdot \Delta_\Theta)(\Pi)$  of  $\Delta \subseteq \Pi$ , which maps **trivially** to  $\Pi/\Delta \xrightarrow{\sim} G$ .

$$\begin{array}{ccccc}
 & & i\Pi & & \\
 & & \downarrow & & \\
 \dots & & & & \dots \\
 i'\Pi & \longrightarrow & \boxed{G \curvearrowright \mathcal{O}^{\times\mu}(G) \curvearrowright \Gamma^{\times\mu}} & \longleftarrow & i''\Pi \\
 & & & & \\
 \dots & & & & \dots \\
 & & i'''\Pi & &
 \end{array}$$

![Fig. 1.4 (picture of the figure from the PDF)](figures/IUTch-II/p048-fig-1.4.png)

Fig. 1.4: A single coric pair  $G \curvearrowright \mathcal{O}^{\times\mu}(G)$ , regarded up to the action of  $\Gamma^{\times\mu}$ 

**Remark 1.10.3.** In the context of Corollary 1.10, it is useful to recall the following [cf. the discussion of [EtTh], Remark 1.10.4, (ii)]. Although at first glance, it might appear as though it might be possible to develop a similar theory to the theory developed in the present series of papers based on a **more general sort of meromorphic function** *than the theta function*, it is by no means clear that such a more general meromorphic function satisfies the crucial **cyclotomic rigidity, discrete rigidity, and constant multiple rigidity** properties studied in [EtTh]. Of these properties, the cyclotomic rigidity property, which forms the basis of Corollary 1.10, depends most explicitly [cf. [EtTh], Remark 2.19.2] on the structure of the *theta quotient*  $1 \rightarrow \Delta_\Theta \rightarrow \Delta_X^\Theta \rightarrow \Delta_X^{\text{ell}} \rightarrow 1$  reviewed in [IUTchI], Remark 3.1.2, (iii) [cf. also the discussion of Remark 1.1.1 of the present paper], i.e., which corresponds to the “*theta group*” in more classical treatments of the theta function. Since the theta function is, roughly speaking, essentially characterized among meromorphic functions by the property that it satisfies the “**theta symmetries**” arising from the theta group, it is thus difficult to see how to generalize the theory of the present series of papers so as to treat more general meromorphic functions than the theta function [cf. Remark 1.1.1, (v); [IUTchIII], Remark 2.3.3, for a more detailed discussion of related issues]. Also, in this context, it is useful to recall that unlike the theta function itself, which is strictly *local* in nature [i.e., in the sense that it is only defined, *a priori*, at  $\underline{v} \in \underline{V}^{\text{bad}}$ ], the theta quotient  $\Delta_X^\Theta$ , hence, in particular, the subquotient  $\Delta_\Theta$ , is defined *globally* [cf. the discussion of [IUTchI], Remark 3.1.2] over the various number fields involved,

<!-- page 49 -->
hence may be applied to the execution of various global anabelian reconstruction algorithms via the “ $\Theta$ -approach” [cf. [IUTchI], Remark 3.1.2].

**Corollary 1.11. (Multiradial MLF-Galois Pair Cyclotomic Rigidity Isomorphisms with Indeterminacies)** *Write  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  — i.e., in the notation of Example 1.8, (viii),*

$$(\Pi \curvearrowright M_{\mathbb{TM}}(\Pi), G \curvearrowright \mathcal{O}^{\widehat{\text{gp}}}(G), \alpha_{\triangleright, \times \mu}) \mapsto (G \curvearrowright \mathcal{O}^{\times \mu}(G))$$

— for the **multiradial environment** discussed in Example 1.8, (viii). Consider

(a) the  $\Gamma$ -orbit [where we recall that  $\Gamma \subseteq \widehat{\mathbb{Z}}^\times$  is a closed subgroup]

$$\mu_{\widehat{\mathbb{Z}}}(G) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\mathcal{O}^{\times}(G)) \stackrel{\text{def}}{=} \text{Hom}(\mathbb{Q}/\mathbb{Z}, \mathcal{O}^{\times}(G)) \quad (*_{G, \triangleright}^{\text{bs-Gal}})$$

of the **cyclotomic rigidity isomorphism** obtained by applying to the MLF-Galois pair determined by  $G \curvearrowright \mathcal{O}^{\triangleright}(G)$  the algorithm applied to construct [the inverse of] the isomorphism “ $\mu_{\widehat{\mathbb{Z}}}(M_{\mathbb{TM}}) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(G)$ ” in [AbsTopIII], Remark 3.2.1 [cf. the discussion of Proposition 1.3, (ii)]; and

(b) the  $\text{Aut}(G)$ -orbit [where we recall from [AbsAnab], Proposition 1.2.1, (vi), that  $\text{Aut}(G)$  admits a natural cyclotomic character] of isomorphisms

$$\mu_{\widehat{\mathbb{Z}}}(G) \xrightarrow{\sim} (l \cdot \Delta_{\Theta})(\Pi) \quad (*_{G, \Pi}^{\text{bs-Gal}})$$

obtained by composing the poly-isomorphism induced by applying “ $\mu_{\widehat{\mathbb{Z}}}(-)$ ” to the [inverse of the] **full poly-isomorphism** of topological groups  $\alpha : \Pi/\Delta \xrightarrow{\sim} G$  [cf. Example 1.8, (i)] with the **natural isomorphism** “ $\mu_{\widehat{\mathbb{Z}}}(G_k) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\Pi_X)$ ” of [AbsTopIII], Corollary 1.10, (c) [cf. the discussion of Proposition 1.3, (ii)].

Then the data consisting of the triple  $(\Pi, G, \alpha)$  [cf. Example 1.8, (i)], the topological  $G$ -modules constituted by the domain and codomain of  $(*_{G, \triangleright}^{\text{bs-Gal}})$ , the topological  $\Pi$ -module constituted by the codomain of  $(*_{G, \Pi}^{\text{bs-Gal}})$ , and the poly-isomorphisms  $(*_{G, \triangleright}^{\text{bs-Gal}})$  and  $(*_{G, \Pi}^{\text{bs-Gal}})$  determines a functor  $\mathcal{R} \rightarrow \mathcal{F}$  which arises from a functorial algorithm in the triple  $(\Pi, G, \alpha)$ ; denote the corresponding **graph** [cf. Example 1.9, (i)] by  $\mathcal{R}^{\dagger}$ . In particular, the resulting natural functor  $\Psi_{\mathcal{R}} : \mathcal{R} \rightarrow \mathcal{R}^{\dagger}$  [cf. Example 1.9, (i)] is **multiradially defined**.

*Proof.* The various assertions of Corollary 1.11 follow immediately from the definitions involved.  $\circ$ 

### **Remark 1.11.1.**

(i) In the context of Corollary 1.11, it is useful to recall that:

- (a) the group of automorphisms of the underlying ind-topological monoid equipped with a topological group action — i.e., in the terminology of [AbsTopIII], Definition 3.1, (ii), *MLF-Galois  $\mathbb{TM}$ -pair* — of

$$G \curvearrowright \mathcal{O}^{\triangleright}(G)$$

<!-- page 50 -->
maps *bijectively* [i.e., by forgetting “ $\mathcal{O}^\triangleright(G)$ ”] onto the group of automorphisms of the topological group  $G$  [cf. [AbsTopIII], Proposition 3.2, (iv)];

- (b) the group of automorphisms of the underlying ind-topological module equipped with a topological group action — i.e., in the terminology of [AbsTopIII], Definition 3.1, (ii), *MLF-Galois*  $\mathbb{TCG}$ -pair — of

$$G \curvearrowright \mathcal{O}^\times(G)$$

maps *surjectively* [i.e., by forgetting “ $\mathcal{O}^\times(G)$ ”] onto the group of automorphisms of the topological group  $G$ , with *kernel* given by the  $[G$ -linear] automorphisms of [the underlying ind-topological module of]  $\mathcal{O}^\times(G)$  determined by the *natural action of*  $\widehat{\mathbb{Z}}^\times$  [cf. [AbsTopIII], Proposition 3.3, (ii)].

Also, we observe that by the same proof involving the Kummer map as that given for (b) in [AbsTopIII], Proposition 3.3, (ii), it follows that

- (c) the group of automorphisms of the underlying ind-topological module equipped with a topological group action of

$$G \curvearrowright \mathcal{O}^{\widehat{\text{sp}}}(G)$$

maps *surjectively* [i.e., by forgetting “ $\mathcal{O}^{\widehat{\text{sp}}}(G)$ ”] onto the group of automorphisms of the topological group  $G$ , with *kernel* given by the  $[G$ -linear] automorphisms of [the underlying ind-topological module of]  $\mathcal{O}^{\widehat{\text{sp}}}(G)$  determined by the *natural action of*  $\widehat{\mathbb{Z}}^\times$  [or, equivalently, maps *bijectively* onto the group of automorphisms of the underlying ind-topological module equipped with a topological group action of  $G \curvearrowright \mathcal{O}^\times(G)$  — cf. (b)].

On the other hand, one verifies immediately that

- (d) the underlying ind-topological module of  $\mathcal{O}^{\times\mu}(G)$  is *divisible*, hence admits a *natural action by*  $\mathbb{Q}_p$ .

In particular, if, in (b), one replaces “ $\mathcal{O}^\times$ ” by “ $\mathcal{O}^{\times\mu}$ ”, then the resulting description of the kernel is *false*.

(ii) In the present series of papers, we shall primarily be interested in Corollary 1.11 in the case where

$$\Gamma = \widehat{\mathbb{Z}}^\times.$$

That is to say, allowing for a  $\Gamma (= \widehat{\mathbb{Z}}^\times)$ -*multiple indeterminacy* corresponds precisely to working, in the case of  $G \curvearrowright \mathcal{O}^\times(G)$ , with the *underlying ind-topological module equipped with topological group action* [cf. (i), (b)].

### **Remark 1.11.2.**

(i) Observe that, in the context of the discussion of Remark 1.11.1, (i), (b), the natural action of  $\widehat{\mathbb{Z}}^\times$  on [the underlying ind-topological module equipped with a topological group action of]  $G \curvearrowright \mathcal{O}^\times(G)$  is compatible with pull-back via the composite of the natural surjection  $\Pi \rightarrow \Pi/\Delta$  with any isomorphism  $\Pi/\Delta \xrightarrow{\sim} G$  [cf.

<!-- page 51 -->
the notation of Example 1.8]. That is to say, one has a *natural action of  $\widehat{\mathbb{Z}}^\times$  on* [the underlying ind-topological module equipped with a topological group action of] the *resulting pair  $\Pi \curvearrowright \mathcal{O}^\times(G)$* . Observe, moreover, that this action of  $\widehat{\mathbb{Z}}^\times$  fails to be compatible with the ring structure on  $\mathcal{O}^\times(G) \otimes \mathbb{Q}$  [i.e., the ring structure determined by applying the  $p$ -adic logarithm]. That is to say, even though this ring structure on “ $\mathcal{O}^\times$ ” may [unlike the case with  $G$ !] be reconstructed from the topological group  $\Pi$  [cf. [AbsTopIII], Theorem 1.9], the *natural action of  $\widehat{\mathbb{Z}}^\times$  on  $\Pi \curvearrowright \mathcal{O}^\times(G)$  fails to preserve the ring structure reconstructed from  $\Pi$* .

(ii) The observations of (i) are of interest in the context of understanding our adoption of “ $G$ ” as **opposed to** “ $\Pi$ ” in the construction of the “ $\Theta$ -link” between distinct  $\Theta$ -Hodge theaters given in [IUTchI], Corollary 3.7. That is to say, even if one tries to “force a preservation of arithmetic holomorphic structures” between distinct  $\Theta$ -Hodge theaters by working with “ $\Pi \curvearrowright \mathcal{O}^\times(G)$ ” instead of “ $G \curvearrowright \mathcal{O}^\times(G)$ ”, this does not result in the establishment of a consistent common arithmetic holomorphic structure for distinct  $\Theta$ -Hodge theaters, since the establishment of such a consistent common arithmetic holomorphic structure is already *obstructed* by the fact that distinct  $\Theta$ -Hodge theaters only share a common “ $\mathcal{O}^\times$ ” [cf. [IUTchI], Corollary 3.7, (iii)] — on which  $\widehat{\mathbb{Z}}^\times$  acts [cf. (i)] — i.e., as opposed to a common “ $\mathcal{O}^\triangleright$ ”. Here, we recall that the *establishment of a common “ $\mathcal{O}^\triangleright$ ” is obstructed, in a quite essential manner, by the “valuative portion  $\overset{\dagger}{\underline{\Theta}}_v \mapsto \overset{\dagger}{q}_v$ ” of the  $\Theta$ -link* [cf. [IUTchI], Remark 3.8.1, (i)].

### **Remark 1.11.3.**

(i) In some sense, the starting point of any discussion of radial environments is the description of the *radial functor*, i.e., the *specification of “which portion of the radial data one takes for one’s coric data”*. From the point of view of the theory of [IUTchI], §3 [cf., especially, the portion at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  of [IUTchI], Corollaries 3.7, 3.9], the coric data should, in particular, include the *quotient  $\Pi \twoheadrightarrow \Pi/\Delta \cong G$*  of the topological group  $\Pi$  isomorphic to  $\prod_{\underline{X}_k}^{\text{tp}}$  that appears in a  $\Theta$ -Hodge theater. On the other hand, in [IUTchIII], we shall ultimately be interested in applying the theory of [AbsTopIII], §3, §5, in which various objects [such as “ $\Pi \curvearrowright M_{\text{TM}}(\Pi)$ ”, “ $G \curvearrowright \mathcal{O}^\triangleright(G)$ ”, “ $G \curvearrowright \mathcal{O}^\times(G)$ ”, etc.] are *constructed group-theoretically* from  $\Pi$  or  $G$ . One important aspect of the theory of [AbsTopIII], §3, §5, is that after these objects are constructed group-theoretically from  $\Pi$  or  $G$ , one then proceeds to **forget the “anabelian structure”** of these objects, i.e., one forgets the data consisting of the way in which these objects [such as MLF-Galois TM-pairs, MLF-Galois TCG-pairs, etc.] are constructed from  $\Pi$  or  $G$ . From the point of view of the issue of “specification of coric data”, if one takes, for instance, “ $G$ ” to be a part of one’s coric data, then any objects constructed group-theoretically from  $G$  may also be regarded naturally as constituting a portion of the coric data — so long as one regards these objects as *being equipped with the corresponding “anabelian structures”* [i.e., the data that specifies the way in which they were constructed group-theoretically from  $G$ ]. On the other hand, once one *forgets* these anabelian structures, it is no longer the case that such an object may also be regarded naturally as constituting a portion of the coric data. That is to say, once one forgets the anabelian structure of such an object, it is necessary to **specify explicitly** that such an object is to

<!-- page 52 -->
be regarded as a portion of the coric data, i.e., as a portion of the radial data that is to be *subject to the “gluing”, or “identification”*, discussed in Example 1.7, (v).

(ii) In light of the “*coricity of  $\mathcal{O}^\times$* ” given in [IUTchI], Corollary 3.7, (iii), in addition to “ $G$ ”, it is possible to take the underlying MLF-Galois  $\mathbb{TCG}$ -pair of “ $G \curvearrowright \mathcal{O}^\times(G)$ ” to be part of one’s coric data. By applying Remark 1.11.1, (i), (b), it follows that this amounts to working with “ $G \curvearrowright \mathcal{O}^\times(G)$ ” *up to an  $(\mathrm{Aut}(G), \Gamma (= \widehat{\mathbb{Z}}^\times) ) -indeterminacy$*  — where we recall from Remark 1.8.1 that the  $p$ -adic portion of the  $\Gamma$ -indeterminacy *cannot be subsumed* into the  $\mathrm{Aut}(G)$ -indeterminacy [i.e., which arises from the fact that  $G$  is only known up to isomorphism as a topological group]. This situation is precisely the situation formulated in Example 1.8, (iii). On the other hand, as we saw already in Corollary 1.10 [cf. Remark 1.10.2], and as we shall see again in Corollary 1.12 below, in order to construct certain multiradially defined functors that will be of substantial importance in the development of the theory of the present series of papers, it is necessary to *form the quotient of “ $\mathcal{O}^\times(-)$ ” by its torsion subgroup “ $\mathcal{O}^\mu(-)$ ”*, i.e., to work with “ $\mathcal{O}^\times^\mu(-)$ ”, rather than “ $\mathcal{O}^\times(-)$ ”. Here, we note [cf. Example 1.8, (ix); Remark 1.11.1, (i), (d)] that one does *not* wish here to work *solely* with the underlying ind-topological module equipped with topological group action determined by “ $G \curvearrowright \mathcal{O}^\times^\mu(G)$ ”. On the other hand, by applying [IUTchI], Corollary 3.7, (iii), together with Remark 1.11.1, (i), (b), one concludes that it is possible

*to glue together, in a consistent fashion, the various “ $G \curvearrowright \mathcal{O}^\times^\mu(G)$ ” [cf. Fig. 1.4] arising from distinct  $\Theta$ -Hodge theaters up to an  $(\mathrm{Aut}(G), \Gamma (= \widehat{\mathbb{Z}}^\times) ) -indeterminacy$* 

[where again we recall from Remark 1.8.1 that the  $p$ -adic portion of the  $\Gamma$ -indeterminacy *cannot be subsumed* into the  $\mathrm{Aut}(G)$ -indeterminacy]. This sort of situation is formulated in the radial environments of Example 1.8, (v), (vi), (viii), (ix) [i.e., where one takes “ $\Gamma^\times^\mu$ ” to be the image  $\mathrm{Im}(\Gamma)$  of  $\Gamma$ ]. One important point in this context is that even if one takes “ $G \curvearrowright \mathcal{O}^\times^\mu(G)$ ” [i.e., as opposed to “ $G \curvearrowright \mathcal{O}^\triangleright(G)$ ”, “ $G \curvearrowright \mathcal{O}^{\widehat{\mathrm{gp}}}(G)$ ”, or “ $G \curvearrowright \mathcal{O}^\times(G)$ ”] as one’s coric data, the condition of *compatibility* with respect to the natural maps

$$\mathcal{O}^{\widehat{\mathrm{gp}}}(G) \leftarrow \mathcal{O}^\times(G) \twoheadrightarrow \mathcal{O}^\times^\mu(G)$$

[cf. Example 1.8, (viii)] implies that

*the  $(\mathrm{Aut}(G), \Gamma (= \widehat{\mathbb{Z}}^\times) ) -indeterminacy$  on “ $G \curvearrowright \mathcal{O}^\times^\mu(G)$ ” **induces** a  $(\mathrm{Aut}(G), \Gamma (= \widehat{\mathbb{Z}}^\times) ) -indeterminacy$  on “ $G \curvearrowright \mathcal{O}^\times(G)$ ” and “ $G \curvearrowright \mathcal{O}^{\widehat{\mathrm{gp}}}(G)$ ”*

— where one may think of the “ $\Gamma$ -indeterminacy on  $\mathcal{O}^{\widehat{\mathrm{gp}}}(G)$ ” as representing the “ $\Gamma$ -indeterminacy in the specification of the submonoid  $\mathcal{O}^\triangleright(G) \subseteq \mathcal{O}^{\widehat{\mathrm{gp}}}(G)$ ”. It is precisely these indeterminacies that induce the indeterminacies — i.e., “*orbits*” — that appear in Corollary 1.11, (a), (b), in sharp contrast to the “*strict cyclotomic rigidity*” [i.e., without any indeterminacies] of Corollary 1.10 [cf. Remark 1.10.2].

(iii) Note that the algorithms applied to construct cyclotomic rigidity isomorphisms in Corollaries 1.10 and 1.11, (a), are obtained by *composing* with a

<!-- page 53 -->
group-theoretic construction algorithm an algorithm whose *input data* is “**post-anabelian**” — i.e., consists of a type of mathematical object that arises *upon forgetting the anabelian structure* determined by the group-theoretic construction algorithm. More concretely, this post-anabelian input data consists of a *system of mono-theta environments* in the case of Corollary 1.10 and of an *MLF-Galois* TM-pair in the case of Corollary 1.11, (a). As discussed in (ii), the indeterminacies that act on this post-anabelian input data induce the indeterminacies — i.e., “*orbits*” — that appear in Corollary 1.11, (a), (b). Put another way,

- (a) the indeterminacies — i.e., “*orbits*” — that appear in Corollary 1.11, (a), (b), are a consequence of the highly **nontrivial** relationship [cf. the discussion of (ii)] between the *input data* “ $\mathcal{O}^\triangleright(-)$ ” of the cyclotomic rigidity algorithm involved and the *coric data* “ $\mathcal{O}^\times\mu(-)$ ”.

By contrast,

- (b) the “strict cyclotomic rigidity” asserted in Corollary 1.10 is a consequence [cf. Remark 1.10.2] of the **triviality** of the homomorphism that relates the **cyclotomic portion** of “ $\mathcal{O}^\triangleright(-)$ ” — which is the **only portion** of “ $\mathcal{O}^\triangleright(-)$ ” that appears in a **mono-theta environment** — to the *coric data* “ $\mathcal{O}^\times\mu(-)$ ”.

Here, it is important to note that although frequently in discussions of various “reconstruction algorithms” [such as group-theoretic reconstruction algorithms], emphasis is placed on the *existence of “some” reconstruction algorithm*, the present discussion of the **multiradiality** of cyclotomic rigidity isomorphisms in the context of Corollaries 1.10, 1.11 yields an important example of the phenomenon that sometimes not only the *existence of “some” reconstruction algorithm*, but also the **content** of the reconstruction algorithm [cf. the discussion of [IUTchIV], Example 3.5] is of crucial importance in the development of the theory.

(iv) Here, we note in passing that one may *eliminate the (Aut(G), \Gamma)-indeterminacy* of Corollary 1.11, (a), (b), by working, in the fashion of Example 1.9, (iv), (b), with **uniradially defined** functors [that is to say, in the case of Corollary 1.11, (a), (b), replacing “ $G \curvearrowright \mathcal{O}^\triangleright(G)$ ” by “ $\Pi \curvearrowright M_{\text{TM}}(\Pi)$ ” and “ $G$ ” by “ $\Pi/\Delta$ ” and working with the *uniradial environment* corresponding to the assignment

$$(\Pi \curvearrowright M_{\text{TM}}(\Pi)) \mapsto (\Pi/\Delta \curvearrowright M_{\text{TM}}^{\times\mu}(\Pi))$$

— i.e., for which the definition of the *coric data* coincides with the definition of the coric data of the multiradial environment in the statement of Corollary 1.11].

(v) The reason [cf. the discussion of (iii)] that we wish to consider cyclotomic rigidity algorithms whose input data is **post-anabelian** is that we wish to be able to apply the same algorithms to input data that does not necessarily arise from a group-theoretic construction algorithm — e.g., to **input data** that arises from the [divisor and rational function] **monoid** portion of a Frobenioid, as in Proposition 1.3. In the context of Proposition 1.3, the exterior cyclotome of the mono-theta environment that appears in Corollary 1.10 and the cyclotome arising from “ $\mathcal{O}^\triangleright(-)$ ” that appears in Corollary 1.11, (a), both correspond to the *same cyclotome* “ $\mu_N(S)$ ” [which arises from the monoid portion of the Frobenioid involved]. On the other hand, at the level of *construction algorithms*, in order to relate the exterior cyclotome “ $\Pi_\mu(M_*^\Theta(\Pi))$ ” of Corollary 1.10 to the cyclotome “ $\mu_{\mathbb{Z}}(\mathcal{O}^\times(G))$ ” of Corollary

<!-- page 54 -->
1.11, (a), it is necessary [cf. Proposition 1.3, (iii)] to pass through the cyclotome “ $(l \cdot \Delta_\Theta)(\Pi)$ ” by applying the cyclotomic rigidity isomorphisms of Corollaries 1.10, 1.11 — which, in the case of Corollary 1.11, results in various *indeterminacies*. Put another way, the Frobenioid-theoretic identification [i.e., via “ $\mu_N(S)$ ”] of Proposition 1.3 between the cyclotomes “ $\Pi_\mu(\mathbb{M}_*^\Theta(\Pi))$ ”, “ $\mu_{\mathbb{Z}}(\mathcal{O}^\times(G))$ ” of Corollaries 1.10; 1.11, (a), may be thought of either as being only **uniradially defined** [cf. (iv)], or as **multiradially defined**, but only up to certain *indeterminacies*.

#### **Remark 1.11.4.**

(i) One way to understand the significance of the cyclotomic rigidity isomorphism obtained in Corollary 1.10 — i.e., of the **triviality** of the homomorphism that relates the *cyclotomic portion of* “ $\mathcal{O}^\triangleright(-)$ ” to the *coric data* “ $\mathcal{O}^\times\mu(-)$ ” [cf. Remark 1.11.3, (iii), (b)] — relative to the cyclotomic rigidity isomorphism of Corollary 1.11, which involves substantial indeterminacies arising from the highly **nontrivial** relationship between the *input data* “ $\mathcal{O}^\triangleright(-)$ ” of the cyclotomic rigidity algorithm involved and the *coric data* “ $\mathcal{O}^\times\mu(-)$ ” [cf. Remark 1.11.3, (iii), (a)], is as a sort of

**splitting, or decoupling,** that serves to separate the “**purely radial data**” that appears in the cyclotomic rigidity isomorphism of Corollary 1.10 from the “**purely coric data**” constituted by “ $\mathcal{O}^\times\mu(-)$ ”.

This point of view is discussed further in Remark 1.12.2, (vi), below.

(ii) From the point of view of the discussion of Remark 1.9.2, (iii), the “purely radial data” that appears in the cyclotomic rigidity isomorphism of Corollary 1.10 depends on the tautological collection of “**labels of all possible arithmetic holomorphic structures**”. That is to say, the algorithms of Corollary 1.10 do not give rise to a “*detailed, explicit description*” of these labels in terms of the “purely coric data  $\mathcal{O}^\times\mu(-)$ ”. On the other hand, one may also consider a *modified version* of Corollary 1.10 in which

- (\*) one replaces “ $\mathcal{O}^\times\mu(-)$ ” by “ $\mathcal{O}^\times(-)$ ” [i.e., so that the crucial *triviality* discussed in Remark 1.11.3, (iii), (b), no longer holds!] and applies the **tautological approach** discussed in Example 1.9, (iv), (a), to constructing the cyclotomic rigidity isomorphism [without indeterminacies!] under consideration.

If one works with this modified version (\*), then the codomain of the cyclotomic rigidity isomorphism under consideration may be thought of as the submodule “ $\mathcal{O}^\mu(-)$ ” of the “*purely coric data*  $\mathcal{O}^\times(-)$ ”, equipped with a “*certain rigidity*” that **depends** on the choice of an element of the collection of “**labels of all possible arithmetic holomorphic structures**”. That is to say, whereas Corollary 1.10 has the *drawback* of being “*not entirely free of label-dependence*”, the significance of Corollary 1.10 [as stated!] relative to the tautological modified version (\*) lies in the fact that the **label-dependence** inherent in Corollary 1.10 is **confined** to the “**purely radial component**” of the *splitting, or decoupling,* discussed in (i) — i.e., unlike the case with (\*), the algorithms of Corollary 1.10 yield a “**purely coric component**” that is **free of such** “*unwanted*” **label-dependent data**. Thus, in summary, unlike the case with (\*), the algorithms of Corollary 1.10 yield output data equipped with a **splitting, or decoupling,** into **label-dependent** [i.e., “purely radial”] and **label-independent** [i.e. “purely coric”] components.

<!-- page 55 -->
**Remark 1.11.5.** Suppose that we are in the situation of Corollary 1.11.

(i) Recall the *natural surjection*

$$H^1(G, \mu_{\widehat{\mathbb{Z}}}(G)) \rightarrow \widehat{\mathbb{Z}}$$

— which is constructed via a *functorial group-theoretic algorithm* in [AbsTopIII], Corollary 1.10, (b). That is to say, when  $G = G_k$ , this surjection is the surjection determined by the valuation of  $k$  on the image of the natural Kummer map

$$k^\times \hookrightarrow H^1(G_k, \mu_{\widehat{\mathbb{Z}}}(G_k))$$

— where we recall that the image of this Kummer map is equal to the inverse image of  $\mathbb{Z} \subseteq \widehat{\mathbb{Z}}$  via the surjection under consideration. In particular, the existence of this functorial group-theoretic algorithm implies that the data consisting of this *natural surjection* — hence, in particular, its **kernel**, i.e., “ $\mathcal{O}_k^\times$ ” — may be formulated as a **corically**, hence, in particular, as a **multiradially** [cf. Example 1.7, (iv)], **defined** functor. [We leave the routine details to the reader.]

(ii) On the other hand, if one applies the isomorphisms  $(*_{G, \triangleright}^{\text{bs-Gal}})$  [cf. also the poly-isomorphism  $\alpha_{\triangleright}$  of Example 1.8, (ii)] and  $(*_{G, \Pi}^{\text{bs-Gal}})$ , of Corollary 1.11, then the natural surjection of (i) gives rise to *natural surjections*

$$H^1(G, \mu_{\widehat{\mathbb{Z}}}(M_{\mathbb{TM}}(\Pi))) \rightarrow \widehat{\mathbb{Z}}; \quad H^1(G, (l \cdot \Delta_\Theta)(\Pi)) \rightarrow \widehat{\mathbb{Z}}$$

— which yield data that may be formulated either as a **uniradially defined** functor [cf. Remark 1.11.3, (iv)] or, when considered up to a  $\widehat{\mathbb{Z}}^\times$ -indeterminacy, as a **multiradially defined** functor [cf. Corollary 1.11]. In particular, the *kernels* of these natural surjections yield data that may be formulated as a **multiradially defined** functor. [We leave the routine details to the reader.]

**Remark 1.11.6.** The importance of *cyclotomic rigidity* in the theory of the present series of papers is interesting in light of the analogy between the ideas of the present series of papers and the *p-adic Teichmüller theory* of [pTeich] [cf. the discussion of [AbsTopIII], §I5]. Indeed, the proof of a fundamental *absolute p-adic anabelian* result concerning the *canonical curves* that arise in the theory of [pTeich] [cf. [CanLift], Theorem 3.6] depends, in an essential way, on a certain *cyclotomic rigidity* result proven in an earlier paper [cf. [AbsAnab], Lemma 2.5, (ii)]. In this context, we observe that one important theme that appears both in the present series of papers and in the theory of [CanLift], §3, is the idea that *cyclotomes should be thought of as the “skeleta of arithmetic holomorphic structures”* — cf. the relation of  $\mathbb{S}^1$  to  $\mathbb{C}^\times$  in the complex archimedean theory.

We are now ready to discuss the *main result* of the present §1.

**Corollary 1.12. (Multiradial Constant Multiple Rigidity)** Write  $(\mathcal{R}, \mathcal{C}, \Phi : \mathcal{R} \rightarrow \mathcal{C})$  — i.e., in the notation of Example 1.8, (v), (vi),

$$(\Pi \curvearrowright \Pi_\mu(\mathbb{M}_*^\Theta(\Pi)) \otimes \mathbb{Q}/\mathbb{Z}, G \curvearrowright \mathcal{O}^{\times \mu}(G), \alpha_{\mu, \times \mu}) \mapsto (G \curvearrowright \mathcal{O}^{\times \mu}(G))$$

<!-- page 56 -->
— for the **multiradial environment** discussed in Example 1.8, (v), (vi), where we take  $\Gamma \times \mu \stackrel{\text{def}}{=} \text{Ism}$ . Consider the **functorial algorithm** that associates to

$$\begin{array}{ccccc} & & \Pi & & \\ & & & \text{the following commutative diagram } (\dagger_{\times \theta})(\Pi) & \\ M_{\text{TM}}^\times(\Pi) & \cup & M_{\text{TM}}^\times \cdot \infty_{\underline{\underline{\theta}}}(\Pi) & \hookrightarrow & \varinjlim_J H^1(\Pi_{\underline{\underline{\dot{Y}}}}(\Pi)|_J, (l \cdot \Delta_{\Theta})(\Pi)) \\ & & \downarrow & & \downarrow \\ M_{\text{TM}}^\times(\mathbb{M}_*^{\Theta}(\Pi)) & \cup & M_{\text{TM}}^\times \cdot \infty_{\underline{\underline{\text{env}}}}(\mathbb{M}_*^{\Theta}(\Pi)) & \hookrightarrow & \varinjlim_J H^1(\Pi_{\underline{\underline{\dot{Y}}}}(\mathbb{M}_*^{\Theta}(\Pi)))|_J, \Pi_{\mu}(\mathbb{M}_*^{\Theta}(\Pi))) \end{array}$$

— where

- (a)  $J$  ranges over the finite index open subgroups of  $\Pi$ ; “ $|_J$ ” denotes the fiber product “ $\times_{\Pi} J$ ”;
- (b) the right-hand vertical arrow is the isomorphism of modules induced by the **cyclotomic rigidity isomorphism** obtained via the functorial algorithm of Corollary 1.10;
- (c) we recall that it follows from the definitions [cf. Example 1.8, (ii), (iii); [AbsTopIII], Definition 3.1, (vi); [IUTchI], Remark 3.1.2] that one has a natural inclusion  $M_{\text{TM}}^\times(\Pi) \hookrightarrow \varinjlim_J H^1(J, (l \cdot \Delta_{\Theta})(\Pi))$ , hence a natural inclusion of  $M_{\text{TM}}^\times(\Pi)$  into the inductive limit of the first line;
- (d) we define  $M_{\text{TM}}^\times(\mathbb{M}_*^{\Theta}(\Pi))$  and the left-hand vertical arrow to be the submodule and bijection induced by the cyclotomic rigidity isomorphism of (b);
- (e) we define  $M_{\text{TM}}^\times \cdot \infty_{\underline{\underline{\theta}}}(\Pi) \stackrel{\text{def}}{=} M_{\text{TM}}^\times(\Pi) \cdot \infty_{\underline{\underline{\theta}}}(\Pi)$ ; here,  $\infty_{\underline{\underline{\theta}}}(\Pi)$  is obtained via the functorial algorithm of Proposition 1.4, applied to  $\Pi$ , and the “.” is to be understood as being taken with respect to the module structure [i.e., which is usually denoted **additively!**] of the ambient cohomology module;
- (f) we define  $M_{\text{TM}}^\times \cdot \infty_{\underline{\underline{\text{env}}}}(\mathbb{M}_*^{\Theta}(\Pi)) \stackrel{\text{def}}{=} M_{\text{TM}}^\times(\mathbb{M}_*^{\Theta}(\Pi)) \cdot \infty_{\underline{\underline{\text{env}}}}(\mathbb{M}_*^{\Theta}(\Pi))$ ; here,  $\infty_{\underline{\underline{\text{env}}}}(\mathbb{M}_*^{\Theta}(\Pi))$  is obtained via the functorial algorithm of Proposition 1.5, (iii), applied to  $\mathbb{M}_*^{\Theta}(\Pi)$  [cf. Propositions 1.2, (i); 1.5, (i)]; the “.” is as in (e);
- (g) the horizontal arrows “ $\hookrightarrow$ ” are the natural inclusions.

Also, let us write  $M_{\text{TM}}^\times \mu(-) \stackrel{\text{def}}{=} M_{\text{TM}}^\times(-)/M_{\text{TM}}^\mu(-)$ , where  $M_{\text{TM}}^\mu(-) \subseteq M_{\text{TM}}^\times(-)$  denotes the submodule of torsion elements. Then:

- (i) There is a **functorial group-theoretic algorithm**

$$\Pi \mapsto \{(\iota, D)\}(\Pi)$$

that assigns to the topological group  $\Pi$  a collection of pairs  $(\iota, D)$  — where  $\Delta_{\underline{\underline{\dot{Y}}}}(\Pi) \stackrel{\text{def}}{=} \Pi_{\underline{\underline{\dot{Y}}}}(\Pi) \cap \Delta$ ,  $\iota$  is a  $\Delta_{\underline{\underline{\dot{Y}}}}(\Pi)$ -outer automorphism of  $\Pi_{\underline{\underline{\dot{Y}}}}(\Pi)$  [cf. Proposition 1.4], and

<!-- page 57 -->
[by abuse of notation]  $D \subseteq \Pi_{\underline{Y}}(\Pi)$  is a  $\Delta_{\underline{Y}}(\Pi)$ -conjugacy class of closed subgroups — with the property that when  $\Pi = \Pi_{\underline{X}_k}^{\text{tp}}$ , the resulting collection of pairs coincides with the collection of “pointed inversion automorphisms” of Remark 1.4.1, (ii). Here, each pair  $(\iota, D)$  will be referred to as a **pointed inversion automorphism**. If  $(\iota, D)$  is a pointed inversion automorphism, and  $\iota$  induces an “**action up to torsion**” on some subset “ $(-)$ ” of an abelian group [i.e., an action on the image of this subset in the quotient of the abelian group by its torsion subgroup], then we shall denote by a superscript “ $\iota$ ” on “ $(-)$ ” the subset of  $\iota$ -invariants with respect to this “action up to torsion”, i.e., the subset of “ $(-)$ ” that consists precisely of those elements of “ $(-)$ ” whose images in the quotient of the abelian group by its torsion subgroup are **fixed** by the induced action of  $\iota$ .

(ii) Let  $(\iota, D)$  be a pointed inversion automorphism associated to  $\Pi$  [cf. (i)]. Then **restriction** to the subgroup  $D \subseteq \Pi_{\underline{Y}}(\Pi)$  determines [the horizontal arrows in] a **commutative diagram**

$$\begin{array}{ccccc} \{M_{\text{TM}}^{\times} \cdot \infty_{\underline{\theta}}(\Pi)\}^{\iota} & \longrightarrow & M_{\text{TM}}^{\times}(\Pi) & \left( \subseteq \varinjlim_J H^1(J, (l \cdot \Delta_{\Theta})(\Pi)) \right) \\ \downarrow & & \downarrow & \\ \{M_{\text{TM}}^{\times} \cdot \infty_{\underline{\theta}}_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi))\}^{\iota} & \longrightarrow & M_{\text{TM}}^{\times}(\mathbb{M}_*^{\Theta}(\Pi)) & \left( \subseteq \varinjlim_J H^1(J, \Pi_{\mu}(\mathbb{M}_*^{\Theta}(\Pi))) \right) \end{array}$$

— where  $J$  ranges over the finite index open subgroups of  $\Pi$  [cf. (a)]; the vertical arrows are the isomorphisms induced by the cyclotomic rigidity isomorphism of Corollary 1.10 [cf. (b)]. Here, the inverse images of the submodules of torsion elements — i.e., [up to various natural isomorphisms] the submodules “ $M_{\text{TM}}^{\mu}(-)$ ” — via the upper and lower horizontal arrows are given, respectively, by  $\infty_{\underline{\theta}}(\Pi)^{\iota}$  and  $\infty_{\underline{\theta}}_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi))^{\iota}$ . In particular, we obtain a functorial algorithm [in the topological group  $\Pi$ ] for constructing **splittings**

$$\begin{aligned} M_{\text{TM}}^{\times \mu}(\Pi) \times \{\infty_{\underline{\theta}}(\Pi)^{\iota} / M_{\text{TM}}^{\mu}(\Pi)\}; \\ M_{\text{TM}}^{\times \mu}(\mathbb{M}_*^{\Theta}(\Pi)) \times \{\infty_{\underline{\theta}}_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi))^{\iota} / M_{\text{TM}}^{\mu}(\mathbb{M}_*^{\Theta}(\Pi))\} \end{aligned} \quad (\dagger_{\mu\theta})(\Pi)$$

— i.e., direct product decompositions inside the quotients of the inductive limits on the right-hand side of the diagram  $(\dagger_{\times\theta})(\Pi)$  by “ $M_{\text{TM}}^{\mu}(-)$ ” — of the respective images of  $\{M_{\text{TM}}^{\times} \cdot \infty_{\underline{\theta}}(\Pi)\}^{\iota}$ ,  $\{M_{\text{TM}}^{\times} \cdot \infty_{\underline{\theta}}_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi))\}^{\iota}$  in these quotients.

(iii) Consider the assignment that associates to the data

$$(\Pi \curvearrowright \Pi_{\mu}(\mathbb{M}_*^{\Theta}(\Pi)) \otimes \mathbb{Q}/\mathbb{Z}, G \curvearrowright \mathcal{O}^{\times \mu}(G), \alpha_{\mu, \times \mu})$$

the data consisting of

- ·  $\mathbb{M}_*^{\Theta}(\Pi)$  — i.e., the **projective systems of mono-theta environments** of Propositions 1.2, (i); 1.5, (i);
- ·  $(\dagger_{\times\theta})(\Pi)$  — i.e., “**subsets**”;
- ·  $(\dagger_{\mu\theta})(\Pi)$  — i.e., “**splittings**”;

<!-- page 58 -->
· the **diagram**

$$\begin{array}{cccc} \Pi_{\mu}(\mathbb{M}_{*}^{\Theta}(\Pi)) \otimes \mathbb{Q}/\mathbb{Z} & \xrightarrow{\sim} & M_{\text{TM}}^{\mu}(\mathbb{M}_{*}^{\Theta}(\Pi)) & \xrightarrow{\sim} & M_{\text{TM}}^{\mu}(\Pi) \\ & & \rightarrow & & M_{\text{TM}}^{\times \mu}(\Pi) \xrightarrow{\sim} \mathcal{O}^{\times \mu}(G) \end{array} \quad (\dagger_{\mu, \times \mu})$$

— where the first “ $\xrightarrow{\sim}$ ” is the isomorphism determined by the injection of Remark 1.5.2; the second “ $\xrightarrow{\sim}$ ” is the isomorphism determined by the vertical arrows of  $(\dagger_{\times \theta})(\Pi)$ ; the “ $\rightarrow$ ” is the **trivial** homomorphism; the final “ $\xrightarrow{\sim}$ ” denotes the **poly-isomorphism** induced by the poly-isomorphism “ $\alpha_{\times}$ ” of Example 1.8, (iii) [cf. also the discussion of “ $\Gamma^{\times \mu}$ ” in Example 1.8, (iv)].

Then this assignment determines a functor  $\mathcal{R} \rightarrow \mathcal{F}$  which arises from a functorial algorithm; denote the corresponding **graph** [cf. Example 1.9, (i)] by  $\mathcal{R}^{\dagger}$ . In particular, the resulting natural functor  $\Psi_{\mathcal{R}} : \mathcal{R} \rightarrow \mathcal{R}^{\dagger}$  [cf. Example 1.9, (i)] is **multiradially defined**.

*Proof.* Assertion (i) follows immediately from the discussion of Remark 1.4.1 and the references quoted in this discussion. Assertion (ii) follows immediately from the structure of the objects under consideration, as described in [EtTh], Proposition 1.5, (ii), (iii) [cf. also the proofs of [EtTh], Theorems 1.6, 1.10]. Finally, the *multiradiality* of assertion (iii) follows immediately from the *characteristic* nature of the various torsion submodules “ $M_{\text{TM}}^{\mu}(-)$ ” that appear [cf. the discussion of Remark 1.10.2; the discussion of Remark 1.12.2 below]. ○

**Remark 1.12.1.** One verifies immediately that Corollaries 1.10, 1.11, and 1.12 admit “*log-shell versions*” [cf. Example 1.8, (ix)]. The various interpretations of these corollaries discussed in the remarks following the corollaries also apply to such “log-shell versions”.

### **Remark 1.12.2.**

(i) Modulo the multiradiality of the cyclotomic rigidity isomorphism of Corollary 1.10 [cf. Corollary 1.12, (b)], the essential content of the multiradiality of Corollary 1.12 lies in

the functorial group-theoretic algorithm implicit in the proof of [EtTh], Theorem 1.10, (i), for constructing  $\underline{\theta}(\Pi)$  up to a  **$\mu_{2l}$ -indeterminacy** — i.e., as opposed to only up to a “ $\mathcal{O}_k^{\times}$ -indeterminacy”, as is done in the proof of [EtTh], Theorem 1.6, (iii) — together with the [elementary] observation that the submodule of [any isomorph of]  $\mathcal{O}_k^{\times}$  constituted by the  $2l$ -torsion is *characteristic* [cf. the proof of Corollary 1.12, (iii)].

That is to say, it is this “essential content” that implies that the crucial splittings  $(\dagger_{\mu \theta})(\Pi)$  are **compatible with gluing** together the various collections of coric data “ $(G \curvearrowright \mathcal{O}^{\times \mu}(G))$ ” that arise from distinct arithmetic holomorphic structures.

(ii) Here, we recall in passing [cf. also the discussion of Remark 1.4.1] that the functorial group-theoretic algorithm implicit in the proof of [EtTh], Theorem 1.10, (i), for constructing  $\underline{\theta}(\Pi)$  up to a  **$\mu_{2l}$ -indeterminacy** consists of

<!-- page 59 -->
*normalizing* the étale theta functions under consideration by requiring that their **values** at points [cf. also the discussion of Remark 1.12.4 below] lying over the 2-torsion point “ $\mu_-$ ” of [IUTchI], Example 4.4, (i), be  $\in \mu_{2l}$ 

— i.e., of considering étale theta functions “*of standard type*” [cf. [EtTh], Definition 1.9, (ii); [EtTh], Theorem 1.10, (i); [EtTh], Definition 2.7]. Also, we recall from the proof of [EtTh], Theorem 1.10, (i), that the decomposition groups  $\subseteq \Pi$  corresponding to these points lying over the 2-torsion point “ $\mu_-$ ” are reconstructed by applying, among other tools, the *elliptic cuspidalizations* reviewed in Proposition 1.6, (ii) [cf. also the discussion of Corollary 2.4, (ii), (b), below].

(iii) By contrast, if, in the context of the discussion of (i), the normalization reviewed in (ii) consisted of the requirement that certain values of the étale theta function be equal, for instance, to

$$2 \stackrel{\text{def}}{=} 1 + 1 \in \mathcal{O}_k^\times \subseteq (k^\times)^\wedge$$

[where we recall that the residue characteristic of  $k$  is assumed to be *odd* — cf. [IUTchI], Definition 3.1, (b)], i.e., an element of  $(k^\times)^\wedge$  whose construction depends, in an essential way, on the *ring structure* relative to some specific  $\Theta^{\pm \text{ell}} \text{NF-Hodge}$  theater — i.e., some specific *arithmetic holomorphic structure* — then the normalization would **fail** to give rise to a **multiradially defined functor**, although [cf. [AbsTopIII], Corollary 1.10, (h); [IUTchI], Remark 3.1.2] it would nonetheless give rise to a **uniradially defined** functor [cf. the discussion of Example 1.9, (iv), (b); Remark 1.11.5, (ii)].

(iv) From the point of view of the further development of the theory of the present series of papers, the significance of obtaining “*splittings up to a  $\mu$ -indeterminacy*” may be summarized as follows. Ultimately, we shall be interested, in [IUTchIII], in applying the theory of *log-shells* developed in [AbsTopIII] [cf. Remark 1.12.1]. From the point of view of log-shells, which may be thought of as being contained in  $\mathcal{O}^{\times \mu}(G)$ , an indeterminacy up to *some larger subgroup* of  $\mathcal{O}_k^\times$  — such as, for instance, the subgroup generated by  $2 = 1 + 1$ , together with its  $\text{Aut}(G)$ -conjugates [cf. the discussion of (iii)] — would imply that

one may only work, in an inconsistent fashion, with [for instance, the image of the log-shell in] the **quotient** of  $\mathcal{O}^{\times \mu}(G)$  by such a larger subgroup

— a situation which is unacceptable from the point of view of the further development of the theory of the present series of papers.

(v) The discussion in (i), (ii), and (iii) above of the **multiradiality** of the crucial splittings  $(\dagger_{\mu\theta})(\Pi)$  of Corollary 1.12, (ii), yields another important example [cf. Remark 1.11.3, (iii)] of the phenomenon that sometimes not only the *existence of a single reconstruction algorithm*, but also the **content** of the reconstruction algorithm is of crucial importance in the development of the theory. Similar ideas, relative to the point of view of the theory of [EtTh], may also be seen in the discussion of [EtTh], Remarks 1.10.2, 1.10.4.

(vi) In general, multiradiality amounts to a sort of “*surjectivity*” [cf. the definition of a multiradial environment via a “*fullness*” condition in Example 1.7, (ii);

<!-- page 60 -->
the discussion of Example 1.7, (v)] of the radial data onto the coric data. From this point of view, the content of the multiradiality of the splittings  $(\dagger_{\mu\theta})(\Pi)$  of Corollary 1.12, (ii), may be thought of as consisting of a **splitting** of this “*surjection of radial data onto coric data*” into

- (a) a “**purely radial component**” constituted by  $\{\infty_{\underline{\theta}}(\Pi)'/M_{\text{TM}}^{\mu}(\Pi)\}$ ,  $\{\infty_{\underline{\text{env}}}(\mathbb{M}_*^{\Theta}(\Pi))'/M_{\text{TM}}^{\mu}(\mathbb{M}_*^{\Theta}(\Pi))\}$  and

- (b) a “**purely coric component**” constituted by  $M_{\text{TM}}^{\times\mu}(\Pi)$ ,  $M_{\text{TM}}^{\times\mu}(\mathbb{M}_*^{\Theta}(\Pi))$

[cf. the discussion of Remark 1.11.4].

**Remark 1.12.3.** From the point of view of the discussion of Remark 1.11.3, it is useful to note that the subsets  $M_{\text{TM}}^{\times} \cdot \infty_{\underline{\theta}}(\Pi)$ ,  $M_{\text{TM}}^{\times} \cdot \infty_{\underline{\text{env}}}(\mathbb{M}_*^{\Theta}(\Pi))$  that appear in Corollary 1.12 may be thought of as [“roots” of] the images, via the **Kummer map**, of a certain generating subset of the monoid of rational functions “ $\mathcal{O}_{\mathcal{C}_{\underline{v}}}^{\nabla}(-)$ ” defined in [IUTchI], Example 3.2, (v), which is used to construct the underlying Frobenioid of the *split Frobenioid* “ $\mathcal{F}_{\underline{v}}^{\Theta}$ ” — cf. also the discussion of Kummer classes in [EtTh], Proposition 5.2, (iii). Here, the *splittings*  $(\dagger_{\mu\theta})(\Pi)$  of Corollary 1.12, (ii), correspond to the splitting data of this split Frobenioid  $\mathcal{F}_{\underline{v}}^{\Theta}$ . Put another way,

*this monoidal data that gives rise to the split Frobenioid*

$$\mathcal{F}_{\underline{v}}^{\Theta}$$

*may be thought of as the result of forgetting the “anabelian structure” of  $M_{\text{TM}}^{\times} \cdot \infty_{\underline{\theta}}(\Pi)$ ,  $M_{\text{TM}}^{\times} \cdot \infty_{\underline{\text{env}}}(\mathbb{M}_*^{\Theta}(\Pi))$ , and  $(\dagger_{\mu\theta})(\Pi)$* 

— cf. the discussion of Remark 1.11.3, (i), (ii); the theory of §3 below, especially, Proposition 3.4. In particular, the specification of *coric data* “ $(G \curvearrowright \mathcal{O}^{\times\mu}(G))$ ” in the multiradial environment that appears in Corollary 1.12 arises naturally from the point of view of applying the “*coricity of  $\mathcal{O}^{\times}$* ” given in [IUTchI], Corollary 3.7, (iii), as in the discussion of Remark 1.11.3, (ii). Finally, we recall from the discussion of Remark 1.11.3, (ii), that this specification of coric data “ $(G \curvearrowright \mathcal{O}^{\times\mu}(G))$ ” has the effect of **inducing**, in particular, an  $(\text{Aut}(G), \text{Im}(\widehat{\mathbb{Z}}^{\times}) (\subseteq \text{Ism}))$ -*indeterminacy on “ $G \curvearrowright \mathcal{O}^{\times\mu}(G)$ ”* [cf. Corollary 1.12, (iii)].

**Remark 1.12.4.** The fact that the “*theta evaluation*” functorial algorithm of Corollary 1.12, (ii), given by **restriction** to the decomposition groups associated to the point “ $\mu_{-}$ ” involves only the topological group “ $\Pi$ ” as input data will be of *crucial importance* when we combine the theory developed in the present paper with the theory of log-shells [cf. [AbsTopIII]] in [IUTchIII]. At this point, it is useful to stop and consider to what extent this sort of “*group-theoretic evaluation algorithm*” is an inevitable consequence of various natural conditions. To this end, let us suppose that we are given **some** “*mysterious evaluation algorithm*”

$$(\text{abstract theta function}) \mapsto (\text{theta values})$$

— i.e., which is not necessarily given by restriction to the decomposition group associated to a closed point. Then [cf. [EtTh], Remark 1.10.4; the theory of the

<!-- page 61 -->
“**log-wall**”, as discussed in [AbsTopIII], §I4] it is natural to require [cf., especially, the point of view of the discussion of Remark 1.12.3] that this algorithm be

**compatible** *with the operation of forming **Kummer classes** by extracting  $N$ -th roots of the “abstract theta function” and the “theta values”.*

In particular, it is natural to require that this algorithm extend to *coverings* [e.g., Galois coverings] on both the input and output data of the algorithm. But then the natural requirement of **functoriality** with respect to the Galois groups on either side leads one [cf. Fig. 1.5 below], in effect, to the *conclusion* — which we shall refer to as the *principle of Galois evaluation* — that

the “**mysterious evaluation algorithm**” under consideration in fact arises from a **section**  $G \rightarrow \Pi_{\underline{\underline{Y}}}(\Pi)$  of the natural surjection  $\Pi_{\underline{\underline{Y}}}(\Pi) \twoheadrightarrow G$ .

Moreover, by the “*Section Conjecture*” of anabelian geometry, one expects that such [continuous] sections  $G \rightarrow \Pi_{\underline{\underline{Y}}}(\Pi)$  necessarily arise from *geometric points*. [Here, we pause to observe that this relation to the “Section Conjecture” is interesting in light of the discussion of [IUTchI], Example 4.5, (i); [IUTchI], Remark 2.5.1.] In this context, it is useful to recall that from the point of view of the theory of [AbsTopIII] [cf., e.g., the discussion of [AbsTopIII], §I5], the *group-theoreticity* of the evaluation algorithm may be thought of as a sort of abstract analogue of the condition, in the  $p$ -adic theory, that an operation involving various Frobenius crystals be *compatible with the **Frobenius crystal** structures* [i.e., connection and Frobenius action] on the input and output data of the operation.

![Fig. 1.5 (picture of the figure from the PDF)](figures/IUTch-II/p061-fig-1.5.png)

Fig. 1.5: Theta evaluation and Galois functoriality

### **Remark 1.12.5.**

(i) Recall that the *scheme-theoretic Hodge-Arakelov theory* reviewed in [HASurI], [HASurII] may be thought of as a sort of *scheme-theoretic version* of the well-known classical computation of the **Gaussian integral**

$$\int_{-\infty}^{\infty} e^{-x^2} dx = \sqrt{\pi}$$

— i.e., by thinking of the square of this integral as an integral over the *cartesian plane*  $\mathbb{R}^2$ , which may be computed easily by applying a coordinate transformation into *polar coordinates*. That is to say [cf. the left-hand and middle columns of Fig. 1.6 below], the main theorem of scheme-theoretic Hodge-Arakelov theory is a certain *comparison isomorphism* [cf. [HASurI], Theorem A] between a “*de Rham side*” —

<!-- page 62 -->
which consists of certain sections of an ample line bundle on the universal extension of an elliptic curve — and an “*étale side*” — which consists of arbitrary functions on the set of  $l$ -torsion points of the elliptic curve [where  $l$  is, say, some odd prime number]. Here, the module on the de Rham side is equipped with a natural *Hodge filtration*, while the module on the étale side is equipped with a natural *Galois action* by  $GL_2(\mathbb{F}_l)$ . The *ordered, “step-like” structure* of the Hodge filtration is reminiscent of the cartesian structure of the plane  $\mathbb{R}^2$ , i.e., regarded as an ordered collection [parametrized by one factor of  $\mathbb{R}^2$ ] of lines [corresponding to the other factor of  $\mathbb{R}^2$ ]. On the other hand, the  $GL_2(\mathbb{F}_l)$ -symmetry of the étale side is reminiscent of the *rotational symmetry* of the representation of the Gaussian integral on the plane via polar coordinates. Moreover, the function “ $e^{-x^2}$ ” itself appears in the *Gaussian poles* that appear in the de Rham side [cf. [HASurI], §1.1], while the “ $\sqrt{\pi}$ ” may be thought of as corresponding to the [negative] *tensor powers of the sheaf “ $\omega$ ”* of invariant differentials on the elliptic curve that appear in the subquotients of the Hodge filtration, which give rise to a Kodaira-Spencer isomorphism [cf. [HASurII], Theorems 2.8, 2.10] between  $\omega^{\otimes 2}$  and the restriction to the base scheme of the sheaf of logarithmic differentials on the moduli stack of elliptic curves — i.e., between  $\omega$  and the “*square root*” of this sheaf of logarithmic differentials. Finally, we recall that this relationship between the theory of [HASurI], [HASurII] and the classical Gaussian integral may be seen more *explicitly* when this theory is restricted to the archimedean primes of a number field via the “*Hermite model*” [cf. [HASurI], §1.1].

| <i>classical Gaussian integral</i> | <i>scheme-theoretic Hodge-Arakelov theory</i> | <i>inter-universal Teichmüller theory</i>    |
|------------------------------------|-----------------------------------------------|----------------------------------------------|
| cartesian coordinates              | de Rham side, Hodge filtration                | Frobenius-like structures, Frobenius-picture |
| polar coordinates                  | étale side, Galois action on torsion points   | étale-like structures, étale-picture         |

![Fig. 1.6 (picture of the figure from the PDF)](figures/IUTch-II/p062-fig-1.6.png)

Fig. 1.6: Analogy with the classical Gaussian integral

(ii) Just as the theory of [HASurI], [HASurII] may be thought of as a *scheme-theoretic* version of the classical theory of the Gaussian integral,

*the “inter-universal Teichmüller theory” developed in the present series of papers may be thought of as a sort of global arithmetic/Galois-theoretic version of the classical Gaussian integral*

— cf. the right-hand column of Fig. 1.6. Indeed, the **ordered, “step-like”** nature of the cartesian representation of the Gaussian integral on the plane is reminiscent of the structure of the **Frobenius-picture** discussed in [IUTchI], Corollary 3.8; [IUTchI], Remark 3.8.1 — i.e., in particular, of the notion of a *Frobenius-like* mathematical structure that appears in the discussion of [FrdI], Introduction.

<!-- page 63 -->
On the other hand, the *rotational symmetry* of the representation of the Gaussian integral on the plane via polar coordinates is reminiscent of the *étale-picture* discussed in [IUTchI], Corollary 3.9, and the following remarks — i.e., in particular, of the notion of an *étale-like* mathematical structure that appears in the discussion of [FrdI], Introduction. The étale-picture that arises from the multiradially defined functor of Corollary 1.12 is depicted in Fig. 1.7 below [where we recall the notation of Proposition 1.4; Example 1.8, (iv)]. From the point of view of the classical series representation of a theta function — i.e., roughly speaking, the series “ $\sum_{n \in \mathbb{Z}} q^{n^2} \cdot U^n$ ” [cf. [EtTh], Proposition 1.4] —

*this étale-picture of various copies of the Gaussian function “ $q^{n^2}$ ” defined on spokes emanating from a single common core*

![Fig. 1.7 (picture of the figure from the PDF)](figures/IUTch-II/p063-fig-1.7.png)

Fig. 1.7: Multiradial étale theta functions

[cf. also the point of view of Remark 1.12.2, (vi)] is highly reminiscent of the polar coordinate representation of the Gaussian integral on the plane. In this context, it is also of interest to observe that the **coordinate transformation**

$$e^{-r^2} \rightsquigarrow u$$

that appears in the *radial portion* of the integrand of the Gaussian integral that arises from the *transformation* from cartesian to polar coordinates

$$\begin{aligned} 2 \cdot (\int e^{-x^2} dx)^2 &= 2 \cdot \int \int e^{-x^2 - y^2} dx dy = \int \int e^{-r^2} \cdot 2r dr d\theta \\ &= \int \int d(e^{-r^2}) d\theta = \int \int du d\theta \end{aligned}$$

is *formally reminiscent* of the  **$\Theta$ -link** “ ${}^\dagger\underline{\Theta}_v \mapsto {}^\dagger\underline{q}_v$ ” [cf. [IUTchI], Remark 3.8.1, (i)], various versions of which play a *central role* in the theory of the present series of papers.

(iii) Just as the equivalence between cartesian and polar representations of the classical Gaussian integral is used effectively to compute the value of this Gaussian integral, the relationship between the *Frobenius-* and *étale-pictures* will play a **central role** [cf., especially, the computations of [IUTchIII], §3; [IUTchIV], §1] in the theory of the present series of papers.

<!-- page 64 -->
## Section 2: Galois-theoretic Theta Evaluation

In the present §2, we develop the theory of *group-theoretic algorithms* surrounding the **Hodge-Arakelov-theoretic evaluation** of the *étale theta function on  $l$ -torsion points*. At a more technical level, this theory depends on a careful analysis of the issue of **conjugate synchronization** [cf. Remark 2.6.1] — i.e., of synchronizing conjugates of various copies of objects associated to the absolute Galois group of the base field that occur at the evaluation points — as well as on the computation, via the theory of [IUTchI], §2, of various **conjugacy indeterminacies** [cf. Corollaries 2.4, 2.5] that arise from the consideration of certain closed subgroups of various topological groups. In fact, these various technical issues arise, ultimately, as a consequence of the requirement of performing the Hodge-Arakelov-theoretic evaluation in question with respect to a **single basepoint** [cf. the discussions of Remark 1.12.4; [IUTchI], Remark 6.12.6]. This Hodge-Arakelov-theoretic evaluation will play a *central role* in the theory developed in the present series of papers.

In the present §2, we shall work mainly with the *local portion* at  $\underline{v} \in \mathbb{V}^{\text{bad}}$  of the various mathematical objects considered in [IUTchI], §3, §4, §5, §6. In fact, however, many of the constructions carried out in the present §2 will be *valid for strictly local data* [as in §1], i.e., that does not necessarily arise from global data over a number field. Nevertheless, in order to keep the notation simple from the point of view of discussing the *compatibility* of the theory of the present §2 with the theory of [IUTchI], we shall carry out the discussion of the present §2 only for the localized objects that arise from the theory of [IUTchI], §3, §4, §5, §6, leaving the routine details of a corresponding purely local theory to the interested reader.

**Proposition 2.1.** (Review of Certain Tempered Coverings) *Let  $\underline{v} \in \mathbb{V}^{\text{bad}}$ . Write*

$$\begin{array}{ccccc} \Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} & \longrightarrow & \Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} & \longrightarrow & \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}} = \Pi_{\underline{v}} \\ \downarrow & & \downarrow & & \downarrow \\ \Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} & \longrightarrow & \Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} & \longrightarrow & \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}} \end{array}$$

for the diagram of **open injections of topological groups** arising from the theory of [EtTh], §2 — where

- (a)  $\Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}, \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}$  are the tempered fundamental groups determined by the hyperbolic [orbi]curves  $\underline{X}_{\underline{v}}, \underline{X}_{\underline{v}}$  of [IUTchI], Definition 3.1, (e);
- (b)  $\Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} \subseteq \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}, \Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} \subseteq \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}$  are the open subgroups corresponding to the tempered coverings  $\underline{Y}_{\underline{v}} \rightarrow \underline{X}_{\underline{v}}, Y_{\underline{v}} \rightarrow \underline{X}_{\underline{v}}$  determined by the objects “ $\underline{Y}^{\text{log}}$ ”, “ $Y^{\text{log}}$ ” in the discussion preceding [EtTh], Definition 2.7;
- (c)  $\Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} \subseteq \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}$  is the open subgroup determined by the tempered covering  $\ddot{\underline{Y}}_{\underline{v}} \rightarrow \underline{X}_{\underline{v}}$  of [IUTchI], Example 3.2, (ii);  $\Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} \subseteq \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}$  is the open subgroup

<!-- page 65 -->
corresponding to the tempered covering  $\ddot{Y}_v \rightarrow \underline{X}_v$  determined by the object “ $\ddot{Y}^{\log}$ ” in the discussion preceding [EtTh], Lemma 1.2;

(d) the arrows are the natural inclusions, and both squares are **cartesian**.

Then this diagram may be reconstructed via a **functorial group-theoretic algorithm** [cf. [EtTh], Proposition 2.4] from the [temp-slim! — cf., e.g., [SemiAnbd], Example 3.10] topological group  $\Pi_{\underline{\underline{v}}}^{\text{tp}}$ .

*Proof.* The assertions of Proposition 2.1 follow immediately from the results of [EtTh], [SemiAnbd] that are quoted in the statements of these assertions.  $\circ$ 

**Remark 2.1.1.** In the notation of Proposition 2.1:

(i) Recall that the *special fiber* of any model of  $\ddot{Y}_v$  that arises from a stable model of  $\underline{X}_v$  consists of a **chain** of copies of the **projective line** joined together at the points “0”, “ $\infty$ ” [cf. the discussion preceding [EtTh], Proposition 1.1]. The set of irreducible components of this special fiber may be thought of as a **torsor** over the group  $\underline{\mathbb{Z}}$ . Moreover, the *natural action* of  $\text{Gal}(\\ddot{Y}_v/Y_v) \cong \{\pm 1\}$  on  $\ddot{Y}_v$  fixes each of the irreducible components of the special fiber of  $\ddot{Y}_v$  and fits into an *exact sequence*  $1 \rightarrow \text{Gal}(\\ddot{Y}_v/Y_v) \rightarrow \text{Gal}(\\ddot{Y}_v/\underline{X}_v) \rightarrow \text{Gal}(Y_v/\underline{X}_v) \rightarrow 1$ , where  $\text{Gal}(Y_v/\underline{X}_v)$  may be identified with the subgroup  $l \cdot \underline{\mathbb{Z}} \subseteq \underline{\mathbb{Z}}$ . Since the degree  $l$  covering  $\underline{X}_v \rightarrow \underline{X}_v$  is *totally ramified at the cusps*, it thus follows that each of the maps

$$\Gamma_{\underline{\underline{Y}}} \rightarrow \Gamma_{\underline{\underline{Y}}}; \quad \Gamma_{\check{Y}} \rightarrow \Gamma_Y; \quad \Gamma_{\check{\underline{Y}}} \rightarrow \Gamma_{\check{Y}}; \quad \Gamma_{\underline{Y}} \rightarrow \Gamma_Y; \quad \Gamma_{\underline{\underline{X}}} \rightarrow \Gamma_{\underline{X}}$$

on dual graphs associated to the special fibers of stable models [where we omit the various subscript “ $\underline{v}$ ’s” in order to simplify the notation] determined by the various coverings discussed in Proposition 2.1 induces a *bijection on vertices*.

(ii) Let  $\iota_{\underline{X}}, \iota_{\underline{X}}, \iota_{\check{Y}}$  be as in Remark 1.4.1, where we take “ $\underline{X}_k$ ” to be  $\underline{X}_v$ . Write  $\iota_{\check{Y}}$  for the automorphism of  $\ddot{Y}_v$  induced by  $\iota_{\check{\underline{Y}}}$ ;

$$\Gamma_{\underline{X}}^{\blacktriangleup} \subseteq \Gamma_{\underline{X}}$$

for the *unique connected subgraph* of  $\Gamma_{\underline{X}}$  which is a *tree* that is *stabilized* by  $\iota_{\underline{X}}$  and contains *every vertex* of  $\Gamma_{\underline{X}}$ ;

$$\Gamma_{\underline{X}}^{\bullet} \subseteq \Gamma_{\underline{X}}^{\blacktriangleup}$$

for the *unique connected subgraph* of  $\Gamma_{\underline{X}}$  *stabilized* by  $\iota_{\underline{X}}$  that contains *precisely one vertex* and *no edges*. Thus, if one thinks of the vertices of  $\Gamma_{\underline{X}}$  as being labeled by elements  $\in$ 

$$\{-l^*, -l^* + 1, \dots, -1, 0, 1, \dots, l^* - 1, l^*\}$$

— where the vertex labeled 0 is fixed by  $\iota_{\underline{X}}$  — then  $\Gamma_{\underline{X}}^{\blacktriangleup}$  is obtained from  $\Gamma_{\underline{X}}$  by eliminating the *unique edge* joining the vertices with labels  $\pm l^*$ ;  $\Gamma_{\underline{X}}^{\bullet}$  consists of the *unique vertex* 0 and no edges. In particular, by taking appropriate *connected*

<!-- page 66 -->
components of inverse images, one concludes [cf. (i)] that  $\Gamma_{\underline{X}}^{\blacktriangleleft}$  determines *finite, connected subgraphs*

$$\Gamma_{\underline{X}}^{\blacklozenge} \subseteq \Gamma_{\underline{X}}^{\blacktriangleleft} \subseteq \Gamma_{\underline{X}}, \quad \Gamma_{\check{Y}}^{\blacklozenge} \subseteq \Gamma_{\check{Y}}^{\blacktriangleleft} \subseteq \Gamma_{\check{Y}}, \quad \Gamma_{\check{Y}}^{\blacklozenge} \subseteq \Gamma_{\check{Y}}^{\blacktriangleleft} \subseteq \Gamma_{\check{Y}}$$

of the dual graphs corresponding to  $\underline{X}_{\check{v}}, \check{Y}_{\check{v}}, \check{Y}_{\check{v}}$  which are *stabilized* by the respective “*inversion automorphisms*”  $\iota_{\underline{X}}, \iota_{\check{Y}}, \iota_{\check{Y}}$ . Here, each subgraph  $\Gamma_{(-)}^{\bullet}$  consists of *precisely one vertex* and no edges, while the set of vertices of each subgraph  $\Gamma_{(-)}^{\blacktriangleleft}$  maps *bijectively* to the set of vertices of  $\Gamma_{\underline{X}}^{\blacktriangleleft}$ . In fact, [although we shall not use this fact in the present series of papers] it is not difficult to verify, by considering the *divisibility at the edges* [i.e., *nodes*] of the *divisor of poles of the theta function* [cf. [EtTh], Proposition 1.4, (i)], that

each subgraph  $\Gamma_{(-)}^{\blacktriangleleft}$  maps *isomorphically* to  $\Gamma_{\underline{X}}^{\blacktriangleleft}$ .

**Proposition 2.2. (Decomposition Groups Associated to Subgraphs)** *In the notation of Proposition 2.1, write*

$$\Pi_{\check{v}\bullet} \subseteq \Pi_{\check{v}\blacktriangleleft} \subseteq \Pi_{\check{v}}$$

for the **decomposition groups** determined, respectively, by the subgraphs  $\Gamma_{\underline{X}}^{\blacklozenge}$  and  $\Gamma_{\underline{X}}^{\blacktriangleleft}$  — i.e., more precisely, the group “ $\Pi_{X, \mathbb{H}}^{\text{tp}}$ ” of [IUTchI], Corollary 2.3, (iii), where we take “ $X$ ” to be  $\underline{X}_{\check{v}}$ , “ $\mathbb{H}$ ” to be  $\Gamma_{\underline{X}}^{\blacklozenge}$  or  $\Gamma_{\underline{X}}^{\blacktriangleleft}$ , “ $\Sigma$ ” to be  $\{l\}$ , and “ $\hat{\Sigma}$ ” to be  $\mathfrak{Primes}$ . Thus,  $\Pi_{\check{v}\blacktriangleleft}$  is well-defined up to  $\Pi_{\check{v}}$ -conjugacy; once one fixes  $\Pi_{\check{v}\blacktriangleleft}$ , then the subgroup  $\Pi_{\check{v}\bullet} \subseteq \Pi_{\check{v}\blacktriangleleft}$  is well-defined up to  $\Pi_{\check{v}}\blacktriangleleft$ -conjugacy [cf. Remark 2.2.1 below];  $\Pi_{\check{v}\blacktriangleleft} \subseteq \Pi_{Y_{\check{v}}^{\text{tp}}} \cap \Pi_{\check{v}} = \Pi_{\check{Y}_{\check{v}}^{\text{tp}}}$ . Note, moreover, that we may assume that  $\Pi_{\check{v}\bullet}$ ,  $\Pi_{\check{v}\blacktriangleleft}$ , and  $\iota \stackrel{\text{def}}{=} \iota_{\check{Y}}$  [cf. Remarks 1.4.1, (ii); 2.1.1, (ii)] have been chosen so that some representative of  $\iota$  **stabilizes**  $\Pi_{\check{v}\bullet}$  and  $\Pi_{\check{v}\blacktriangleleft}$ . Then:

(i) The collection of data  $(\Pi_{\check{v}\bullet} \subseteq \Pi_{\check{v}\blacktriangleleft} \subseteq \Pi_{\check{v}}, \iota)$ , regarded up to  $\Pi_{\check{v}}$ -conjugacy, may be reconstructed via a **functorial group-theoretic algorithm** from the topological group  $\Pi_{\check{v}}$ .

(ii) The **functorial group-theoretic algorithms**

$$\Pi_{\check{v}} \mapsto \underline{\theta}(\Pi_{\check{v}}) \subseteq \infty \underline{\theta}(\Pi_{\check{v}}) \subseteq \lim_{J'} H^1(\Pi_{\check{Y}}(\Pi_{\check{v}})|_J, (l \cdot \Delta_{\Theta})(\Pi_{\check{v}}))$$

of Proposition 1.4 [i.e., where we take “ $\Pi$ ” to be  $\Pi_{\check{v}}$ ], together with the condition of **invariance** with respect to  $\iota$  [cf. [EtTh], Proposition 1.4, (ii); the proof of [EtTh], Theorem 1.6, (iii)], determines a **specific**  $\mu_{2l}$ - (respectively,  $\mu (= M_{\mathbb{TM}}^{\mu}(\Pi_{\check{v}}))$ -) **orbit**

$$\underline{\theta}^t(\Pi_{\check{v}}) \subseteq \underline{\theta}(\Pi_{\check{v}}) \quad (\text{respectively,} \quad \infty \underline{\theta}^t(\Pi_{\check{v}}) \subseteq \infty \underline{\theta}(\Pi_{\check{v}}))$$

within the unique  $\{(l \cdot \underline{\mathbb{Z}}) \times \mu_{2l}\}$ - (respectively, each  $\{(l \cdot \underline{\mathbb{Z}}) \times \mu\}$ -) orbit contained in the set  $\underline{\theta}(\Pi_{\check{v}})$  (respectively,  $\infty \underline{\theta}(\Pi_{\check{v}})$ ) [cf. Proposition 1.4; Corollary 1.12, (ii)].

<!-- page 67 -->
*Proof.* Assertion (i) follows immediately from the fact that dual graphs of stable models may be *reconstructed via a functorial group-theoretic algorithm* from the corresponding tempered fundamental group [cf., e.g., [SemiAnbd], Corollary 3.11, or, alternatively, [AbsTopI], Theorem 2.14, (i)]. Assertion (ii) follows immediately from the results of [EtTh] that are quoted in the statements of assertion (ii).  $\circ$ 

**Remark 2.2.1.** In the notation of Proposition 2.2, we recall that since the subgroup  $\Pi_{\underline{v}\blacktriangleup} \subseteq \Pi_{\underline{v}}$  is *commensurably terminal* [cf. [IUTchI], Corollary 2.3, (iv)], it follows that even when this subgroup is subject to a  $\Pi_{\underline{v}}$ -conjugacy indeterminacy, the indeterminacy induced on any specific  $\Pi_{\underline{v}}$ -conjugate of this subgroup  $\Pi_{\underline{v}\blacktriangleup}$  is an indeterminacy with respect to *inner automorphisms* [i.e., of the specific  $\Pi_{\underline{v}}$ -conjugate of  $\Pi_{\underline{v}\blacktriangleup}$ ].

### Definition 2.3.

(i) In the notation of Proposition 2.2; [IUTchI], Definition 3.1, (e); [IUTchI], Remark 3.1.1: Write  $\Delta_{\underline{v}} \stackrel{\text{def}}{=} \Delta_{\underline{X}_{\underline{v}}}^{\text{tp}}$ ,  $\Delta_{\underline{v}}^\pm \stackrel{\text{def}}{=} \Delta_{\underline{X}_{\underline{v}}}^{\text{tp}}$ ,  $\Pi_{\underline{v}}^\pm \stackrel{\text{def}}{=} \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}$ ,  $\Delta_{\underline{v}}^{\text{cor}} \stackrel{\text{def}}{=} \Delta_{C_{\underline{v}}}^{\text{tp}}$ ,  $\Pi_{\underline{v}}^{\text{cor}} \stackrel{\text{def}}{=} \Pi_{C_{\underline{v}}}^{\text{tp}}$ ; denote the respective profinite completions by means of a “ $\wedge$ ”. Thus, we have *natural diagrams of outer inclusions* of topological groups

$$\begin{array}{ccccccc} \Delta_{\underline{v}} & \longrightarrow & \Delta_{\underline{v}}^\pm & \longrightarrow & \Delta_{\underline{v}}^{\text{cor}} & & \widehat{\Delta}_{\underline{v}} \longrightarrow & \widehat{\Delta}_{\underline{v}}^\pm \longrightarrow & \widehat{\Delta}_{\underline{v}}^{\text{cor}} \\ \downarrow & & \downarrow & & \downarrow & & \downarrow & & \downarrow \\ \Pi_{\underline{v}} & \longrightarrow & \Pi_{\underline{v}}^\pm & \longrightarrow & \Pi_{\underline{v}}^{\text{cor}} & & \widehat{\Pi}_{\underline{v}} \longrightarrow & \widehat{\Pi}_{\underline{v}}^\pm \longrightarrow & \widehat{\Pi}_{\underline{v}}^{\text{cor}} \end{array}$$

— where the left-hand diagram admits a *natural outer inclusion* into the right-hand diagram, in the evident fashion. Here, we recall that  $\widehat{\Delta}_{\underline{v}}$  includes as a normal open subgroup of  $\widehat{\Delta}_{\underline{v}}^\pm$  of index  $l$  [cf. [EtTh], Proposition 2.2, (ii); [EtTh], Remark 2.6.1], that  $\widehat{\Delta}_{\underline{v}}^\pm$  includes as a normal open subgroup of  $\widehat{\Delta}_{\underline{v}}^{\text{cor}}$  of index  $2l$  [cf. the discussion preceding [EtTh], Definition 2.1], and that  $\Pi_{\underline{v}}^\pm$  and  $\Pi_{\underline{v}}^{\text{cor}}$  may be reconstructed *group-theoretically* from  $\Pi_{\underline{v}}$  [cf. [EtTh], Proposition 2.4]. We shall use these diagrams to regard the various groups appearing in the diagrams as subgroups, well-defined up to  $\widehat{\Pi}_{\underline{v}}^{\text{cor}}$ -conjugacy, of  $\widehat{\Pi}_{\underline{v}}^{\text{cor}}$ . Recall the collection of data  $(\Pi_{\underline{v}\bullet} \subseteq \Pi_{\underline{v}\blacktriangleup} \subseteq \Pi_{\underline{v}}, \iota)$ , well-defined up to  $\Pi_{\underline{v}}$ -conjugacy, of Proposition 2.2, (i). Write

$$\Pi_{\underline{v}\bullet}^\pm \stackrel{\text{def}}{=} N_{\Pi_{\underline{v}}^\pm(\Pi_{\underline{v}\bullet})} \subseteq \Pi_{\underline{v}\blacktriangleup}^\pm \stackrel{\text{def}}{=} N_{\Pi_{\underline{v}}^\pm(\Pi_{\underline{v}\blacktriangleup})} \subseteq \Pi_{\underline{v}}^\pm$$

[cf. Remark 2.1.1, (ii); [IUTchI], Corollary 2.3, (iv)] — so we have natural isomorphisms

$$\Pi_{\underline{v}\bullet}^\pm/\Pi_{\underline{v}\bullet} \xrightarrow{\sim} \Pi_{\underline{v}\blacktriangleup}^\pm/\Pi_{\underline{v}\blacktriangleup} \xrightarrow{\sim} \Pi_{\underline{v}}^\pm/\Pi_{\underline{v}} \xrightarrow{\sim} \widehat{\Delta}_{\underline{v}}^\pm/\widehat{\Delta}_{\underline{v}} \xrightarrow{\sim} \text{Gal}(\underline{X}_{\underline{v}}/\underline{X}_{\underline{v}}) (\cong \mathbb{Z}/l\mathbb{Z})$$

and equalities  $\Pi_{\underline{v}}^\pm \cap \Pi_{\underline{v}} = \Pi_{\underline{v}\bullet}$ ,  $\Pi_{\underline{v}}^\pm \cap \Pi_{\underline{v}} = \Pi_{\underline{v}\blacktriangleup}$  [cf. [IUTchI], Corollary 2.3, (iv)].

(ii) Let  $\Pi_{\underline{\subset}}$ ,  $\Pi_{\underline{\subseteq}}$  be any of the topological groups  $\Pi_{\underline{v}}$ ,  $\Pi_{\underline{v}}^\pm$ ,  $\Pi_{\underline{v}}^{\text{cor}}$ ,  $\widehat{\Pi}_{\underline{v}}$ ,  $\widehat{\Pi}_{\underline{v}}^\pm$ ,  $\widehat{\Pi}_{\underline{v}}^{\text{cor}}$  of (i); suppose that  $\Pi_{\underline{\subseteq}} \subseteq \Pi_{\underline{\subset}}$  relative to one of the *natural outer inclusions* discussed

<!-- page 68 -->
in (i). Then we recall that the *cuspidal inertia groups of  $\Pi_{\supseteq}$*  may be reconstructed *group-theoretically* from the topological group  $\Pi_{\supseteq}$  via the algorithms of [AbsTopI], Lemma 4.5 [cf. also [IUTchI], Remark 1.2.2, (ii)]; [AbsTopI], Proposition 4.10, (vi), and that the *cuspidal inertia groups of  $\Pi_{\subseteq}$*  may be obtained as the intersections with  $\Pi_{\subseteq}$  of those cuspidal inertia groups of  $\Pi_{\supseteq}$  that contain a finite index subgroup that lies inside  $\Pi_{\subseteq}$  [cf. [IUTchI], Corollary 2.5; [IUTchI], Remark 2.5.2], while the *cuspidal inertia groups of  $\Pi_{\supseteq}$*  may be obtained as the  $\Pi_{\supseteq}$ -conjugates of the *commensurators* [or, alternatively, the *normalizers*] in  $\Pi_{\supseteq}$  of the cuspidal inertia groups of  $\Pi_{\subseteq}$  [cf. [CombGC], Proposition 1.2, (ii)].

(iii) Let  $\Pi_{\subseteq}$  be any of the topological groups  $\Pi_{\underline{v}}$ ,  $\Pi_{\underline{v}}^{\pm}$ ,  $\widehat{\Pi}_{\underline{v}}$ ,  $\widehat{\Pi}_{\underline{v}}^{\pm}$  of (i); if  $\Pi_{\subseteq}$  is equal to  $\Pi_{\underline{v}}$  or  $\Pi_{\underline{v}}^{\pm}$ , then set  $\Pi_{\supseteq} \stackrel{\text{def}}{=} \Pi_{\underline{v}}^{\pm}$ ; if  $\Pi_{\subseteq}$  is equal to  $\widehat{\Pi}_{\underline{v}}$  or  $\widehat{\Pi}_{\underline{v}}^{\pm}$ , then set  $\Pi_{\supseteq} \stackrel{\text{def}}{=} \widehat{\Pi}_{\underline{v}}^{\pm}$ . Thus,  $\Pi_{\subseteq} \subseteq \Pi_{\supseteq}$ . Then [cf. [IUTchI], Definition 6.1, (iii)] we define a  $\pm$ -label class of cusps of  $\Pi_{\subseteq}$  to be the set of  $\Pi_{\subseteq}$ -conjugacy classes of cuspidal inertia subgroups of  $\Pi_{\subseteq}$  whose commensurators in  $\Pi_{\supseteq}$  [cf. the discussion of (ii)] determine a single  $\Pi_{\supseteq}$ -conjugacy class of subgroups in  $\Pi_{\supseteq}$ . [Here, we remark in passing that since the inclusion  $\Pi_{\subseteq} \subseteq \Pi_{\supseteq}$  corresponds to a *totally ramified* covering of curves, it is not difficult to verify that such a set of  $\Pi_{\subseteq}$ -conjugacy classes is, in fact, of cardinality *one*.] Write

$$\text{LabCusp}^{\pm}(\Pi_{\subseteq})$$

for the *set of  $\pm$ -label classes of cusps of  $\Pi_{\subseteq}$* . Thus, when  $\Pi_{\subseteq} = \Pi_{\underline{v}}$ , if we set  ${}^{\dagger}\mathcal{D}_{\underline{v}} \stackrel{\text{def}}{=} \mathcal{B}^{\text{temp}}(\Pi_{\subseteq})^0$ , then the set  $\text{LabCusp}^{\pm}(\Pi_{\subseteq})$  may be *naturally identified* with the set  $\text{LabCusp}^{\pm}({}^{\dagger}\mathcal{D}_{\underline{v}})$  of [IUTchI], Definition 6.1, (iii). In particular,  $\text{LabCusp}^{\pm}(\Pi_{\underline{v}}) = \text{LabCusp}^{\pm}({}^{\dagger}\mathcal{D}_{\underline{v}})$  admits a *natural action by  $\mathbb{F}_l^{\times}$* , as well as a *zero element*

$${}^{\dagger}\underline{\eta}_{\underline{v}}^0 \in \text{LabCusp}^{\pm}(\Pi_{\underline{v}}) = \text{LabCusp}^{\pm}({}^{\dagger}\mathcal{D}_{\underline{v}})$$

and a  $\pm$ -canonical element

$${}^{\dagger}\underline{\eta}_{\underline{v}}^{\pm} \in \text{LabCusp}^{\pm}(\Pi_{\underline{v}}) = \text{LabCusp}^{\pm}({}^{\dagger}\mathcal{D}_{\underline{v}})$$

— well-defined up to multiplication by  $\pm 1$ , which may be constructed solely from  ${}^{\dagger}\mathcal{D}_{\underline{v}}$  [cf. [IUTchI], Definition 6.1, (iii)].

(iv) Let  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{v}})$ . Then  $t$  determines a *unique vertex* of  $\Gamma_{\underline{X}}^{\blacktriangleleft}$  [cf. [CombGC], Proposition 1.5, (i)]. Write  $\Gamma_{\underline{X}}^{\blacklozenge,t} \subseteq \Gamma_{\underline{X}}^{\blacktriangleleft}$  for the connected subgraph with no edges whose *unique vertex* is the vertex determined by  $t$ . Then just as in the case of  $\Gamma_{\underline{X}}^{\blacklozenge}$  [i.e., the case where  $t$  is the *zero element*] discussed in Proposition 2.2, the subgraph  $\Gamma_{\underline{X}}^{\blacklozenge,t}$  determines — via a *functorial group-theoretic algorithm* — a *decomposition group*

$$\Pi_{\underline{v} \bullet t} \subseteq \Pi_{\underline{v} \blacktriangleright} \subseteq \Pi_{\underline{v}}$$

— which is well-defined up to  $\Pi_{\underline{v} \blacktriangleright}$ -conjugacy. Finally, we shall write  $\Pi_{\underline{v} \bullet t}^{\pm} \stackrel{\text{def}}{=} N_{\Pi_{\underline{v}}^{\pm}(\Pi_{\underline{v} \bullet t})}$  [cf. (i)]; thus, we have a natural isomorphism  $\Pi_{\underline{v} \bullet t}^{\pm} / \Pi_{\underline{v} \bullet t} \xrightarrow{\sim} \text{Gal}(\underline{X}_{\underline{v}} / \underline{X}_{\underline{v}})$ .

<!-- page 69 -->
(v) Let  $\Pi_{\subseteq}$  be either of the topological groups  $\Pi_{\underline{v}}^{\pm}$ ,  $\hat{\Pi}_{\underline{v}}^{\pm}$  of (i); if  $\Pi_{\subseteq} = \Pi_{\underline{v}}^{\pm}$ , then set  $\Pi_{\supseteq} \stackrel{\text{def}}{=} \Pi_{\underline{v}}^{\text{cor}}$ ; if  $\Pi_{\subseteq} = \hat{\Pi}_{\underline{v}}^{\pm}$ , then set  $\Pi_{\supseteq} \stackrel{\text{def}}{=} \hat{\Pi}_{\underline{v}}^{\text{cor}}$ . Then one verifies immediately that the images [via the natural outer injection  $\Pi_{\underline{v}} \hookrightarrow \Pi_{\subseteq}$ ] in  $\text{LabCusp}^{\pm}(\Pi_{\subseteq})$  of the various structures on  $\text{LabCusp}^{\pm}(\Pi_{\underline{v}})$  reviewed in (iii) determine [in the notation and terminology of [IUTchI], Definition 6.1, (i)] a *natural  $\mathbb{F}_l^{\pm}$ -torsor structure* on  $\text{LabCusp}^{\pm}(\Pi_{\subseteq})$ . Moreover, the natural action of  $\Pi_{\supseteq}/\Pi_{\subseteq}$  on  $\Pi_{\subseteq}$  preserves this  $\mathbb{F}_l^{\pm}$ -torsor structure, hence determines a *natural outer isomorphism*

$$\Pi_{\supseteq}/\Pi_{\subseteq} \xrightarrow{\sim} \mathbb{F}_l^{\times \pm}$$

[cf. [IUTchI], Definition 6.1, (i)].

**Remark 2.3.1.** In the situation of (iii), suppose that the inclusion  $\Pi_{\subseteq} \subseteq \Pi_{\supseteq}$  is *strict*. Then one verifies immediately that if  $I \subseteq \Pi_{\supseteq}$  is a cuspidal inertia group of  $\Pi_{\supseteq}$ , then the cuspidal inertia group  $I \cap \Pi_{\subseteq} \subseteq \Pi_{\subseteq}$  of  $\Pi_{\subseteq}$  satisfies

$$I \cap \Pi_{\subseteq} = I^l$$

— where the superscript  $l$  is relative to the group operation on  $I$ , written *multiplicatively*. In particular, [even though  $\Pi_{\underline{v}}$  (respectively,  $\hat{\Pi}_{\underline{v}}$ ) fails to be normal in  $\Pi_{\underline{v}}^{\text{cor}}$  (respectively,  $\hat{\Pi}_{\underline{v}}^{\text{cor}}$ )] it follows — since  $\Pi_{\underline{v}}^{\pm}$  (respectively,  $\hat{\Pi}_{\underline{v}}^{\pm}$ ) is *normal* in  $\Pi_{\underline{v}}^{\text{cor}}$  (respectively,  $\hat{\Pi}_{\underline{v}}^{\text{cor}}$ ) — that the *cuspidal inertia groups* of  $\Pi_{\underline{v}}$  (respectively,  $\hat{\Pi}_{\underline{v}}$ ) are *permuted by the conjugation action* of  $\Pi_{\underline{v}}^{\text{cor}}$  (respectively,  $\hat{\Pi}_{\underline{v}}^{\text{cor}}$ ).

The *theta evaluation algorithm* discussed in the following Corollaries 2.4, 2.5, 2.8, and 2.9 is *central* to the theory of the present §2, and, indeed, of the present series of papers.

**Corollary 2.4.** ( $\mathbb{F}_l^{\times \pm}$ -Symmetric Two-torsion Translates of Cusps) *In the notation of Definition 2.3: Let  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{v}})$ ;  $\Box \in \{\bullet t, \triangleright\}$ . Write*

$$\begin{aligned} \Delta_{\underline{v}\Box} &\stackrel{\text{def}}{=} \Delta_{\underline{v}} \cap \Pi_{\underline{v}\Box}, \quad \Delta_{\underline{v}\Box}^{\pm} \stackrel{\text{def}}{=} \Delta_{\underline{v}}^{\pm} \cap \Pi_{\underline{v}\Box}^{\pm} \\ \Pi_{\underline{v}\Box}^{\text{def}} &\stackrel{\text{def}}{=} \Pi_{\underline{v}\Box} \cap \Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}}, \quad \Delta_{\underline{v}\Box}^{\text{def}} \stackrel{\text{def}}{=} \Delta_{\underline{v}} \cap \Pi_{\underline{Y}_{\underline{v}}}^{\text{tp}} \end{aligned}$$

— so we have

$$\begin{aligned} [\Pi_{\underline{v}\Box} : \Pi_{\underline{Y}_{\Box}}] &= [\Delta_{\underline{v}\Box} : \Delta_{\underline{Y}_{\Box}}] = 2, \quad [\Pi_{\underline{v}\Box}^{\pm} : \Pi_{\underline{Y}_{\Box}}] = [\Delta_{\underline{v}\Box}^{\pm} : \Delta_{\underline{Y}_{\Box}}] = l \\ [\Pi_{\underline{v}\Box}^{\pm} : \Pi_{\underline{Y}_{\Box}}] &= [\Delta_{\underline{v}\Box}^{\pm} : \Delta_{\underline{Y}_{\Box}}] = 2l \end{aligned}$$

[cf. Definition 2.3, (i), (iv)].

(i) **(Inclusions and Conjugates)** Let  $I_t \subseteq \Pi_{\underline{v}}$  be a cuspidal inertia group that belongs to the class determined by  $t$  such that  $I_t \subseteq \Delta_{\underline{v}\Box}$ . Consider the  $\hat{\Pi}_{\underline{v}}^{\pm}$ -conjugacy stable] sets of subgroups of  $\hat{\Pi}_{\underline{v}}^{\pm}$ 

$$\{I_t^{\gamma_1}\}_{\gamma_1 \in \hat{\Pi}_{\underline{v}}^{\pm}} = \{I_t^{\gamma_1}\}_{\gamma_1 \in \hat{\Delta}_{\underline{v}}^{\pm}}$$

<!-- page 70 -->
$$\{\Pi_{\underline{v}\square}^{\gamma_2}\}_{\gamma_2 \in \widehat{\Pi}_{\underline{v}}^{\pm}} = \{\Pi_{\underline{v}\square}^{\gamma_2}\}_{\gamma_2 \in \widehat{\Delta}_{\underline{v}}^{\pm}}; \quad \{(\Pi_{\underline{v}\square}^{\pm})^{\gamma_3}\}_{\gamma_3 \in \widehat{\Pi}_{\underline{v}}^{\pm}} = \{(\Pi_{\underline{v}\square}^{\pm})^{\gamma_3}\}_{\gamma_3 \in \widehat{\Delta}_{\underline{v}}^{\pm}}$$

— where the superscript “ $\gamma$ ’s” denotes conjugation [i.e., “ $(-) \mapsto \gamma \cdot (-) \cdot \gamma^{-1}$ ”] by  $\gamma$ . Then for  $\gamma, \gamma' \in \widehat{\Delta}_{\underline{v}}^{\pm}$ , the following three conditions are **equivalent**:

$$(a) \ \gamma' \in \Delta_{\underline{v}\square}^{\pm}; \quad (b) \ I_t^{\gamma \cdot \gamma'} \subseteq \Pi_{\underline{v}\square}^{\gamma}; \quad (c) \ I_t^{\gamma \cdot \gamma'} \subseteq (\Pi_{\underline{v}\square}^{\pm})^{\gamma}.$$

(ii) **(Two-torsion Translates of Cusps)** In the situation of (i), if we write  $\delta \stackrel{\text{def}}{=} \gamma \cdot \gamma' \in \widehat{\Delta}_{\underline{v}}^{\pm}$ , then any inclusion

$$I_t^{\delta} = I_t^{\gamma \cdot \gamma'} \subseteq \Pi_{\underline{v}\square}^{\gamma} = \Pi_{\underline{v}\square}^{\delta}$$

as in (i) **completely determines the following data**:

- (a) **a decomposition group**  $D_t^{\delta} \stackrel{\text{def}}{=} N_{\Pi_{\underline{v}}^{\delta}}(I_t^{\delta}) \subseteq \Pi_{\underline{v}\square}^{\delta}$  corresponding to the inertia group  $I_t^{\delta}$ ;
- (b) **a decomposition group**  $D_{\mu_{-}}^{\delta} \subseteq \Pi_{\underline{v}\blacktriangle}^{\delta}$ , well-defined up to  $(\Pi_{\underline{v}\blacktriangle}^{\pm})^{\delta-}$  [or, equivalently,  $(\Delta_{\underline{v}\blacktriangle}^{\pm})^{\delta-}$ ] conjugacy, corresponding to the torsion point “ $\mu_{-}$ ” of Remark 1.4.1, (i), (ii), via the algorithms of [SemiAnbd], Theorem 6.8, (iii) [concerning the group-theoreticity of the decomposition groups of torsion points], and [SemiAnbd], Corollary 3.11 [concerning the dual semi-graphs of the special fibers of stable models], applied to  $\Delta_{\underline{v}}^{\delta} \subseteq \Pi_{\underline{v}}^{\delta}$ ;
- (c) **a decomposition group**  $D_{t, \mu_{-}}^{\delta} \subseteq \Pi_{\underline{v}\square}^{\delta}$ , well-defined up to  $(\Pi_{\underline{v}\square}^{\pm})^{\delta-}$  [or, equivalently,  $(\Delta_{\underline{v}\square}^{\pm})^{\delta-}$ ] conjugacy — i.e., the image of an **evaluation section** [cf. [IUTchI], Example 4.4, (i)] — corresponding to the “ $\mu_{-}$ -translate of the cusp that gives rise to  $I_t^{\delta}$ ”, via the algorithm of [SemiAnbd], Theorem 6.8, (iii) [concerning the group-theoreticity of the decomposition groups of translates by torsion points of the cusps].

Moreover, the construction of the above data is **compatible with conjugation** by arbitrary  $\delta \in \widehat{\Delta}_{\underline{v}}^{\pm}$ , as well as with the natural inclusion  $\Pi_{\underline{v} \bullet t} \subseteq \Pi_{\underline{v} \blacktriangle}$  of Definition 2.3, (iv), as one varies  $\square \in \{\bullet t, \blacktriangle\}$ .

(iii)  **$(\mathbb{F}_l^{\times \pm}$ -Symmetry)** Suppose that  $\square = \bullet t$ . Then the construction of the data of (ii), (a), (c), is **compatible with conjugation** by arbitrary  $\delta \in \widehat{\Pi}_{\underline{v}}^{\text{cor}}$  [cf. Remark 2.3.1]. Here, we recall from Definition 2.3, (v), that we have natural outer isomorphisms  $\widehat{\Delta}_{\underline{v}}^{\text{cor}} / \widehat{\Delta}_{\underline{v}}^{\pm} \xrightarrow{\sim} \widehat{\Pi}_{\underline{v}}^{\text{cor}} / \widehat{\Pi}_{\underline{v}}^{\pm} \xrightarrow{\sim} \mathbb{F}_l^{\times \pm}$ .

*Proof.* First, we consider assertion (i). The implications (a)  $\Longrightarrow$  (b) and (b)  $\Longrightarrow$  (c) are immediate from the definitions [cf. also Remark 2.3.1]. Thus, it suffices to verify that (c)  $\Longrightarrow$  (a), i.e., that the condition  $I_t^{\gamma \cdot \gamma'} \subseteq (\Pi_{\underline{v}\square}^{\pm})^{\gamma}$  implies that  $\gamma' \in \Delta_{\underline{v}\square}^{\pm}$ ; we may assume without loss of generality that  $\gamma = 1$ . Then by [IUTchI], Corollary 2.5 [cf. also [IUTchI], Remark 2.5.2], the inclusion  $I_t^{\gamma'} \subseteq \Pi_{\underline{v}\square}^{\pm} \subseteq \Pi_{\underline{v}}^{\pm}$  implies that  $\gamma' \in \Delta_{\underline{v}}^{\pm}$ . Now, by applying the equivalence of [IUTchI], Corollary 2.3, (vi) [cf.

<!-- page 71 -->
also [CombGC], Proposition 1.2, (ii)], to the various finite index open subgroups of  $\Delta_{\underline{v}}^{\pm}$ , it follows that  $\gamma' \in \widehat{\Delta}_{\underline{v}}^{\pm} —$  where we use the notation “ $\wedge$ ” to denote the *closure* in  $\widehat{\Delta}_{\underline{v}}^{\pm}$  [cf. Proposition 2.2; Definition 2.3, (iv); [IUTchI], Corollary 2.3, (ii)] — hence that  $\gamma' \in \Delta_{\underline{v}}^{\pm} = \widehat{\Delta}_{\underline{v}}^{\pm} \cap \Delta_{\underline{v}}^{\pm}$  [cf. [IUTchI], Corollary 2.3, (v)]. This completes the proof of assertion (i). Assertions (ii) and (iii) follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

**Remark 2.4.1.** Note that by applying [IUTchI], Proposition 2.4, (i) [cf. the proof of [IUTchI], Corollary 2.5; [IUTchI], Remark 2.5.2], one may replace “ $I_t$ ” in Corollary 2.4 by its *maximal pro-l' subgroup* for any  $l' \in \mathfrak{Primes} \setminus \{p_{\underline{v}}\}$ . The use of such maximal pro-l' subgroups sometimes results in a simplification of arguments involving intersections with other closed subgroups, since every closed subgroup of such a maximal pro-l' subgroup is either *open* or *trivial*.

**Corollary 2.5. (Group-theoretic Theta Evaluation)** *In the notation of Corollary 2.4:*

(i) **(Restriction of Subquotients to Subgraphs)** *Write*

$$(l \cdot \Delta_{\Theta})(\Pi_{\underline{v}\blacktriangleleft})$$

*for the subquotient of  $\Pi_{\underline{v}\blacktriangleleft}$  determined by the subquotient  $(l \cdot \Delta_{\Theta})(\Pi_{\underline{v}})$  of  $\Pi_{\underline{v}}$ . Then the inclusion  $\Pi_{\underline{v}\blacktriangleleft} \hookrightarrow \Pi_{\underline{v}}$  induces an isomorphism  $(l \cdot \Delta_{\Theta})(\Pi_{\underline{v}\blacktriangleleft}) \xrightarrow{\sim} (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}})$ . Write*

$$\Pi_{\underline{v}} \rightarrow G_{\underline{v}}(\Pi_{\underline{v}}), \quad \Pi_{\underline{v}\blacktriangleleft} \rightarrow G_{\underline{v}}(\Pi_{\underline{v}\blacktriangleleft})$$

*for the quotients determined by the natural surjection  $\Pi_{\underline{v}} \rightarrow G_{\underline{v}}$ . Then there exists a **functorial group-theoretic algorithm** for constructing these quotients from the topological group  $\Pi_{\underline{v}}$  [cf., e.g., [AbsAnab], Lemma 1.3.8, as well as Proposition 2.2, (i); Corollary 2.4 of the present paper].*

(ii) **(Restriction of Étale Theta Functions to Subgraphs and Evaluation Points)** *Let*

$$I_t^{\delta} = I_t^{\gamma \cdot \gamma'} \subseteq \Pi_{\underline{v}\blacktriangleleft}^{\delta} \subseteq \Pi_{\underline{v}\blacktriangleleft}^{\gamma} = \Pi_{\underline{v}\blacktriangleleft}^{\delta}$$

*be an inclusion as in Corollary 2.4, (ii) [where we take  $\square \stackrel{\text{def}}{=} \blacktriangleright$ ]. Then **restriction of the  $\iota^{\gamma}$ -invariant sets  $\underline{\theta}^{\iota}(\Pi_{\underline{v}}^{\gamma})$ ,  $\infty_{\underline{\Theta}}^{\theta}(\Pi_{\underline{v}}^{\gamma})$  of Proposition 2.2, (ii), to the subgroup  $\Pi_{\underline{v}\blacktriangleleft}^{\gamma} \subseteq \Pi_{\underline{Y}}^{\gamma}(\Pi_{\underline{v}}^{\gamma})$  ( $\subseteq \Pi_{\underline{v}}^{\gamma}$ ) yields  $\mu_{2\iota-}$ ,  $\mu$ -orbits of elements***

$$\underline{\theta}^{\iota}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \subseteq \infty_{\underline{\Theta}}^{\theta}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \subseteq \lim_{\hat{J}} H^1(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}|_{\hat{J}}, (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}))$$

— where  $\hat{J} \subseteq \widehat{\Pi}_{\underline{v}}$  ranges over the open subgroups of  $\widehat{\Pi}_{\underline{v}}$  — which, upon further **restriction** to the decomposition groups  $D_{t,\mu_{-}}^{\delta}$  of Corollary 2.4, (ii), (c), yield  $\mu_{2\iota-}$ ,  $\mu$ -orbits of elements

$$\underline{\theta}^{\iota}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \subseteq \infty_{\underline{\Theta}}^{\theta}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \subseteq \lim_{J_G} H^1(G_{\underline{v}}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})|_{J_G}, (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}))$$

<!-- page 72 -->
for each  $t \in \text{LabCusp}^\pm(\Pi_{\underline{v}}^\gamma) \xrightarrow{\sim} \text{LabCusp}^\pm(\Pi_{\underline{v}})$  — where  $J_G \subseteq G_{\underline{v}}(\Pi_{\underline{v}^\blacktriangleup}^\gamma)$  ranges over the open subgroups of  $G_{\underline{v}}(\Pi_{\underline{v}^\blacktriangleup}^\gamma)$ ; the “ $\xrightarrow{\sim}$ ” is induced by conjugation by  $\gamma$ . Moreover, the sets  $\underline{\theta}^t(\Pi_{\underline{v}^\blacktriangleup}^\gamma)$ ,  $\infty\underline{\theta}^t(\Pi_{\underline{v}^\blacktriangleup}^\gamma)$  depend only on the **label**  $|t| \in |\mathbb{F}_l|$  determined by  $t$  [cf. Definition 2.3, (iii); [IUTchI], Example 4.4, (i); [IUTchI], Definition 6.1, (iii)]. Thus, we shall write  $\underline{\theta}^{|t|}(\Pi_{\underline{v}^\blacktriangleup}^\gamma) \stackrel{\text{def}}{=} \underline{\theta}^t(\Pi_{\underline{v}^\blacktriangleup}^\gamma)$ ,  $\infty\underline{\theta}^{|t|}(\Pi_{\underline{v}^\blacktriangleup}^\gamma) \stackrel{\text{def}}{=} \infty\underline{\theta}^t(\Pi_{\underline{v}^\blacktriangleup}^\gamma)$ .

(iii) **(Functorial Group-theoretic Evaluation Algorithm)** If one starts with an arbitrary  $\widehat{\Delta}_v^\pm$ -conjugate  $\Pi_{\underline{v}^\blacktriangleup}^\gamma$  of  $\Pi_{\underline{v}^\blacktriangleup}$ , and one considers, as  $t$  ranges over the elements of  $\text{LabCusp}^\pm(\Pi_{\underline{v}}^\gamma) \xrightarrow{\sim} \text{LabCusp}^\pm(\Pi_{\underline{v}})$  [where the “ $\xrightarrow{\sim}$ ” is induced by conjugation by  $\gamma$ ], the resulting  $\mu_{2l-}$ ,  $\mu$ -orbits  $\underline{\theta}^{|t|}(\Pi_{\underline{v}^\blacktriangleup}^\gamma)$ ,  $\infty\underline{\theta}^{|t|}(\Pi_{\underline{v}^\blacktriangleup}^\gamma)$  arising from an arbitrary  $\widehat{\Delta}_v^\pm$ -conjugate  $I_t^\delta$  of  $I_t$  that is contained in  $\Pi_{\underline{v}^\blacktriangleup}^\gamma$  [cf. (ii)], then one obtains a **group-theoretic algorithm** for constructing the collections of  $\mu_{2l-}$ ,  $\mu$ -orbits

$$\{\underline{\theta}^{|t|}(\Pi_{\underline{v}^\blacktriangleup}^\gamma)\}|_{|t| \in |\mathbb{F}_l|}; \quad \{\infty\underline{\theta}^{|t|}(\Pi_{\underline{v}^\blacktriangleup}^\gamma)\}|_{|t| \in |\mathbb{F}_l|}$$

which is **functorial** in the topological group  $\Pi_{\underline{v}}$  and, moreover, **compatible** with the **independent conjugacy actions** of  $\widehat{\Delta}_v^\pm$  on the sets  $\{I_t^{\gamma_1}\}_{\gamma_1 \in \widehat{\Pi}_v^\pm} = \{I_t^{\gamma_1}\}_{\gamma_1 \in \widehat{\Delta}_v^\pm}$  and  $\{\Pi_{\underline{v}^\blacktriangleup}^{\gamma_2}\}_{\gamma_2 \in \widehat{\Pi}_v^\pm} = \{\Pi_{\underline{v}^\blacktriangleup}^{\gamma_2}\}_{\gamma_2 \in \widehat{\Delta}_v^\pm}$  [cf. the sets of Corollary 2.4, (i); Remark 2.2.1].

*Proof.* Assertions (i), (ii), and (iii) follow immediately from the definitions and the references quoted in the statements of these assertions. Here, in assertion (i), we observe that the fact that the inclusion  $\Pi_{\underline{v}^\blacktriangleup} \hookrightarrow \Pi_{\underline{v}}$  induces an *isomorphism*  $(l \cdot \Delta_\Theta)(\Pi_{\underline{v}^\blacktriangleup}) \xrightarrow{\sim} (l \cdot \Delta_\Theta)(\Pi_{\underline{v}})$  follows immediately by considering the *cuspidal inertia groups* involved.  $\circ$ 

### **Remark 2.5.1.**

(i) Recall from the discussion of [IUTchI], Example 4.4, (i), that relative to the “standard” *cyclotomic rigidity isomorphism* (\*<sup>bs-Gal</sup>) of Proposition 1.3, (ii), and the resulting *Kummer map*

$$K_{\underline{v}}^\times \hookrightarrow H^1(G_{\underline{v}}(\Pi_{\underline{v}^\blacktriangleup}), (l \cdot \Delta_\Theta)(\Pi_{\underline{v}^\blacktriangleup}))$$

[i.e., we take “ $\delta$ ” in Corollary 2.5, (ii), to be the identity — without loss of generality, in light of Remark 2.2.1], it follows immediately from the *definition of the connected subgraph* “ $\Gamma_{\underline{X}}^\bullet$ ” in Remark 2.1.1, (ii) [cf. also [IUTchI], Corollary 2.3, (vi)], that, for  $j \in |\mathbb{F}_l|$ , the set  $\underline{\theta}^j(\Pi_{\underline{v}^\blacktriangleup})$  consists of precisely the  $\mu_{2l-}$ -orbit of the “**theta value**”

$$\underline{q}_v^{j^2}$$

[cf. [IUTchI], Example 3.2, (iv); [EtTh], Proposition 1.4, (ii)] — where the “ $\underline{j}$ ” in the exponent denotes the element  $\in \{0, 1, \dots, l^*\}$  determined by the given element  $j \in |\mathbb{F}_l|$ .

<!-- page 73 -->
(ii) Note that [the reciprocals of the  $l$ -th powers of] the theta values discussed in (i) are *somewhat unusual* among the various values

$$\ddot{\Theta}(c)$$

— where  $c \in K_{\underline{v}}$  — attained by the theta series

$$\ddot{\Theta} = \ddot{\Theta}(\ddot{U}) \stackrel{\text{def}}{=} q_X^{-\frac{1}{8}} \cdot \sum_{n \in \mathbb{Z}} (-1)^n \cdot q_X^{\frac{1}{2}(n+\frac{1}{2})^2} \cdot \ddot{U}^{2n+1}$$

discussed in [EtTh], Proposition 1.4 [cf. the notation of *loc. cit.*] in that they satisfy the following *crucial property* [cf. the discussion of Remark 1.12.2]:

the **ratio**  $\ddot{\Theta}(c)/\ddot{\Theta}(c')$  is a **root of unity**, for any  $c' \in K_{\underline{v}}$  [corresponding to a point of  $\ddot{Y}_{\underline{v}}$ ] that occurs as the result of applying an automorphism of  $\Pi_{\underline{v}}$  to [the point of  $\ddot{Y}_{\underline{v}}$  that corresponds to]  $c$  such that  $c'/c$  is a *unit*.

That is to say, the reciprocals of the  $l$ -th powers of the theta values discussed in (i) correspond to the values  $\ddot{\Theta}(\pm\sqrt{-1} \cdot q_X^{\frac{j}{2}})$ , where  $\underline{j} \in \{0, 1, \dots, l^*\}$ , i.e., the values at points separated by *periods* [i.e., the “ $q_X^{\frac{j}{2}}$ ”] from the point “ $\pm\sqrt{-1}$ ”. These values may be computed easily from the “*functional equations*” given in [EtTh], Proposition 1.4, (ii).

(iii) Note that, in the context of the  $\mathbb{F}_l^{\times \pm}$ -**symmetry** discussed in Corollary 2.4, (iii),

the various  $\mu_{2l}$ -*multiple indeterminacies* that occur, for various  $j \in |\mathbb{F}_l|$ , in the  $\mu_{2l}$ -orbit  $\underline{\theta}^j(\Pi_{\underline{v} \blacktriangleright})$  are **independent**.

That is to say, these indeterminacies are **not** “*synchronized*” so as to arise from a *single indeterminacy* that is independent of  $j$ . Indeed, each of these  $\mu_{2l}$ -multiple indeterminacies arises as a consequence of the action of  $(\Delta_{\underline{v} \bullet t}^{\pm}/\Delta_{\underline{v} \ddot{\bullet} t})^{\delta}$ , where we recall from Corollary 2.4 that  $[\Delta_{\underline{v} \bullet t}^{\pm} : \Delta_{\underline{v} \ddot{\bullet} t}] = 2l$ , on the *decomposition groups* “ $D_{t, \mu_-}^{\delta} \subseteq \Pi_{\underline{v} \blacktriangleright}^{\delta}$ ” of Corollary 2.4, (ii), (c), hence is *induced* by the  $\hat{\Delta}_{\underline{v}}^{\pm}$ -**outer** nature of the action of  $\hat{\Delta}_{\underline{v}}^{\text{cor}}/\hat{\Delta}_{\underline{v}}^{\pm} \xrightarrow{\sim} \mathbb{F}_l^{\times \pm}$  that appears in Corollary 2.4, (iii) — cf. the discussion of Remarks 2.5.2, 2.6.2 below.

### **Remark 2.5.2.**

(i) If one thinks of the

“*set*  $\{I_t^{\gamma_1}\}_{\gamma_1 \in \hat{\Pi}_{\underline{v}}^{\pm}} = \{I_t^{\gamma_1}\}_{\gamma_1 \in \hat{\Delta}_{\underline{v}}^{\pm}}$  regarded up to  $\hat{\Delta}_{\underline{v}}^{\pm}$ -conjugacy”  
(respectively, “*set*  $\{\Pi_{\underline{v} \blacktriangleright}^{\gamma_2}\}_{\gamma_2 \in \hat{\Pi}_{\underline{v}}^{\pm}} = \{\Pi_{\underline{v} \blacktriangleright}^{\gamma_2}\}_{\gamma_2 \in \hat{\Delta}_{\underline{v}}^{\pm}}$  regarded up to  $\hat{\Delta}_{\underline{v}}^{\pm}$ -conjugacy”)

[cf. Corollary 2.5, (iii)] as a sort of **quotient** by  $\hat{\Delta}_{\underline{v}}^{\pm}$ , then one may think of the various *inclusion morphisms*  $I_t^{\gamma_1} \hookrightarrow \Pi_{\underline{v} \blacktriangleright}^{\gamma_2}$  as a sort of *morphism between quotients*

$$\left( \hat{\Delta}_{\underline{v}}^{\pm} \curvearrowright \{I_t^{\gamma_1}\}_{\gamma_1 \in \hat{\Delta}_{\underline{v}}^{\pm}} \right) / \hat{\Delta}_{\underline{v}}^{\pm} \rightarrow \left( \hat{\Delta}_{\underline{v}}^{\pm} \curvearrowright \{\Pi_{\underline{v} \blacktriangleright}^{\gamma_2}\}_{\gamma_2 \in \hat{\Delta}_{\underline{v}}^{\pm}} \right) / \hat{\Delta}_{\underline{v}}^{\pm}$$

<!-- page 74 -->
which induces a morphism between quotients

$$\left( \widehat{\Delta}_{\underline{v}}^{\pm} \curvearrowright \{D_{t,\mu_-}^{\gamma_1}\}_{\gamma_1 \in \widehat{\Delta}_{\underline{v}}^{\pm}} \right) / \widehat{\Delta}_{\underline{v}}^{\pm} \rightarrow \left( \widehat{\Delta}_{\underline{v}}^{\pm} \curvearrowright \{\Pi_{\underline{v} \triangleright}^{\gamma_2}\}_{\gamma_2 \in \widehat{\Delta}_{\underline{v}}^{\pm}} \right) / \widehat{\Delta}_{\underline{v}}^{\pm}$$

— cf. Corollary 2.4, (ii); the discussion of [IUTchI], Remark 4.5.1, (i), (iii). Since all of the inclusions involved occur within a single “**ambient container**” — namely,  $\widehat{\Pi}_{\underline{v}}^{\pm}$ , regarded up to  $\widehat{\Pi}_{\underline{v}}^{\pm}$ -conjugacy — the *evaluation algorithm* discussed in Corollary 2.5, (iii), may be thought of as a sort of “**nested**” version of the principle of “**Galois evaluation**” discussed in Remark 1.12.4. Here, we note that unlike the situation discussed in Remark 1.12.4, in which the subgroup  $\Pi_{\underline{\dot{v}}}(\Pi) \subseteq \Pi$  is *normal*, the subgroups  $\Pi_{\underline{v} \triangleright}, \Pi_{\underline{v} \triangleright} \subseteq \widehat{\Pi}_{\underline{v}}^{\pm}$  are *far from being normal*!

(ii) In the notation of [IUTchI], Definition 3.1, (d) [cf. also the notation of [IUTchI], Definition 6.1, (v)], write

$$\Pi^{\odot \pm} \stackrel{\text{def}}{=} \Pi_{\underline{X}_K}; \quad \Delta^{\odot \pm} \stackrel{\text{def}}{=} \Delta_{\underline{X}}$$

— so  $\Delta^{\odot \pm}$  may be naturally identified, up to inner automorphism, with  $\widehat{\Delta}_{\underline{v}}^{\pm}$ . Then note that unlike the *tempered fundamental groups*  $\Delta_{\underline{v}}$ ,  $\Delta_{\underline{v}}^{\pm}$ ,  $\Delta_{\underline{v} \triangleright}$ ,  $\Delta_{\underline{v} \triangleright}$  or the *local Galois groups*  $\Pi_{\underline{v}}/\Delta_{\underline{v}}$ ,  $\Pi_{\underline{v}}^{\pm}/\Delta_{\underline{v}}^{\pm}$ ,  $\Pi_{\underline{v} \triangleright}/\Delta_{\underline{v} \triangleright}$ ,  $\Pi_{\underline{v} \triangleright}/\Delta_{\underline{v} \triangleright}$  — all of which *depend*, in a quite essential way, on  $\underline{v}$  — the topological group  $\Delta^{\odot \pm} \cong \widehat{\Delta}_{\underline{v}}^{\pm}$  is **independent** of  $\underline{v}$  and, moreover, may be recovered directly from the **global portion** “ ${}^\dagger \mathcal{D}^{\odot \pm}$ ” of a  $\mathcal{D}$ - $\Theta^{\text{ell}}$ -bridge [cf. [IUTchI], Definition 6.4, (ii); [AbsAnab], Lemma 1.1.4, (i)]. On the other hand,  $\Delta^{\odot \pm} \cong \widehat{\Delta}_{\underline{v}}^{\pm}$  also serves as an “**ambient container**” for the  $\widehat{\Delta}_{\underline{v}}^{\pm}$ -conjugates of both  $I_t$  and  $\Delta_{\underline{v} \triangleright}$ . That is to say,

 $\Delta^{\odot \pm}$  ( $\cong \widehat{\Delta}_{\underline{v}}^{\pm}$ ) serves as a sort of “**common bridge**” between **local** data [such as  $\Delta_{\underline{v} \triangleright}$ ] and **global** data such as the **labels**

$$t \in \text{LabCusp}^{\pm}(\Pi^{\odot \pm}) \quad (\xrightarrow{\sim} \text{LabCusp}^{\pm}(\Pi_{\underline{v}}^{\gamma}) xrightarrow{\sim} \text{LabCusp}^{\pm}(\Pi_{\underline{v}}))$$

[where we write  $\text{LabCusp}^{\pm}(\Pi^{\odot \pm}) \stackrel{\text{def}}{=} \text{LabCusp}^{\pm}(\mathcal{B}(\Pi^{\odot \pm})^0)$  — cf. [IUTchI], Definition 6.1, (vi)], in the form of conjugacy classes of  $I_t$ .

(iii) On the other hand, if, in the discussion of (ii), one passes — as in the theory of [IUTchI], §6 — between **distinct**  $\underline{v}$  via this “global bridge”  $\Delta^{\odot \pm}$ , then one must take into account the fact that, unlike the labels  $t$  [i.e., conjugacy classes of  $I_t$ ], the groups  $\Pi_{\underline{v} \triangleright}$  *do not admit globalizations or extensions to multiple  $\underline{v}$ ’s*. This is precisely the reason for

the **independence** of the  $\widehat{\Delta}_{\underline{v}}^{\pm}$  ( $\cong \Delta^{\odot \pm}$ )- [or, equivalently,  $\widehat{\Pi}_{\underline{v}}^{\pm}$ -] conjugacy indeterminacies that act on the conjugates of  $I_t$  and  $\Pi_{\underline{v} \triangleright}$ 

[cf. the “*quotient interpretation*” of (i) above; the statement of Corollary 2.5, (iii)]. Here, we observe that since [in the notation of [IUTchI], Definition 3.1] neither of the natural surjections  $\widehat{\Pi}_{\underline{v}}^{\pm} \rightarrow G_{\underline{v}}$ ,  $\Pi^{\odot \pm} \rightarrow G_K$  admits a section that *simultaneously*

<!-- page 75 -->
*normalizes* the subgroups  $I_t$ , as  $t$  ranges over the elements of  $\text{LabCusp}^\pm(\Pi^{\odot\pm}) \xrightarrow{\sim} \text{LabCusp}^\pm(\Pi_{\underline{v}}) \xrightarrow{\sim} \text{LabCusp}^\pm(\Pi_{\underline{v}})$  [cf., e.g., [AbsSect], Theorem 1.3, (ii); [pGC], Theorem C], it follows that any  $G_{\underline{v}}$ - (respectively,  $G_K$ -) conjugacy indeterminacy necessarily results in a  $\hat{\Delta}_{\underline{v}}^\pm \cong \Delta^{\odot\pm}$ -conjugacy indeterminacy acting on the various  $I_t$ , i.e.,

$$G_{\underline{v}}\text{-conjugacy indeterminacy} \implies \hat{\Delta}_{\underline{v}}^\pm\text{-conjugacy indeterminacy,}$$

$$G_K\text{-conjugacy indeterminacy} \implies \Delta^{\odot\pm}\text{-conjugacy indeterminacy.}$$

Since, moreover, the natural surjection  $\hat{\Delta}_{\underline{v}}^{\text{cor}} \rightarrow \hat{\Delta}_{\underline{v}}^{\text{cor}}/\hat{\Delta}_{\underline{v}}^\pm$  does not admit a splitting, it follows that the  $\hat{\Delta}_{\underline{v}}^\pm\text{-outer action}$  of  $\hat{\Delta}_{\underline{v}}^{\text{cor}}/\hat{\Delta}_{\underline{v}}^\pm \xrightarrow{\sim} \mathbb{F}_l^{\times\pm}$  of Corollary 2.4, (iii), induces

**independent**  $\hat{\Delta}_{\underline{v}}^\pm \cong \Delta^{\odot\pm}\text{-conjugacy indeterminacies on the subgroups } I_t$ ,  
for distinct  $t$ .

In a similar vein, since  $G_{\underline{v}}$  does not determine a direct summand of  $G_K$  — cf. [NSW], Corollary 12.1.3; the phenomenon of the *non-splitting of “prime decomposition trees”* discussed in [IUTchI], Remark 4.3.1, (ii) — it follows that any  $G_K$ -conjugacy indeterminacy [which, as just discussed, gives rise to  $\Delta^{\odot\pm}$ -conjugacy indeterminacy] induces *independent*  $G_{\underline{v}}$ -conjugacy indeterminacies on the various  $G_K$ -conjugates of  $G_{\underline{v}}$  [hence also, as just discussed, independent  $\hat{\Delta}_{\underline{v}}^\pm$ -conjugacy indeterminacies] — i.e.,

$$G_K\text{-conjugacy indeterminacy} \implies \mathbf{independent} G_{\underline{v}}\text{-conjugacy indeterminacies}$$

— cf. the discussion of [IUTchI], Remark 4.5.1, (iii).

(iv) One way to visualize the *independent conjugacy indeterminacies* of the discussion of (iii) above is via the illustration given in Fig. 2.1 below.

![Fig. 2.1 (picture of the figure from the PDF)](figures/IUTch-II/p075-fig-2.1.png)

Fig. 2.1: Independent conjugacy indeterminacies

That is to say, one thinks of the upper and lower lines of Fig. 2.1 as being equipped with **independent** actions by groups of horizontal translations [i.e., each of which is isomorphic to  $\mathbb{Z}$ ]; one thinks of each of the “o’s” in the upper line as representing a  $\Delta^{\odot\pm} \cong \hat{\Delta}_{\underline{v}}^\pm$ -conjugate of  $I_t$  and of each of the “• → •’s” in the lower line as representing a  $\Delta^{\odot\pm} \cong \hat{\Delta}_{\underline{v}}^\pm$ -conjugate of  $\Pi_{\underline{v}\blacktriangleleft}$ . Thus, since the translation actions on the upper and lower lines are *not synchronized with one another* [cf. the discussion of (iii)],

there is *no way to* **separate** — i.e., in a fashion that is *compatible with the indeterminacy arising from both translation actions* — the inclusion of a “o” into a “• → •” as the **left-hand** “•” from the inclusion of the same “o” into some “• → •” as the **right-hand** “•”.

<!-- page 76 -->
**Corollary 2.6. (Splittings Defined on Subgraphs)** *In the notation of Corollary 2.5, (ii):*

(i) (“ $M_{\text{TM}}^{\times}$ ” Defined on Subgraphs) *The  $\gamma$ -conjugate of the quotient  $\Pi_{\underline{v}\blacktriangleleft} \rightarrow G_{\underline{v}}(\Pi_{\underline{v}\blacktriangleleft})$  of Corollary 2.5, (i), determines subsets*

$$\left( \varinjlim_{J_G} H^1(J_G, (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})) \supseteq \right) M_{\text{TM}}^{\times}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \subseteq \lim_{\widehat{J}} H^1(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}|_{\widehat{J}}, (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})),$$

$$M_{\text{TM}}^{\times} \cdot \underline{\theta}^{\epsilon}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \subseteq M_{\text{TM}}^{\times} \cdot \infty \underline{\theta}^{\epsilon}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \subseteq \lim_{\widehat{J}} H^1(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}|_{\widehat{J}}, (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}))$$

— where  $J_G \subseteq G_{\underline{v}}(\Pi_{\underline{v}\blacktriangleleft})$ ,  $\widehat{J} \subseteq \widehat{\Pi}_{\underline{v}}$  range over the open subgroups of  $G_{\underline{v}}(\Pi_{\underline{v}\blacktriangleleft})$ ,  $\widehat{\Pi}_{\underline{v}}$ , respectively;  $M_{\text{TM}}^{\times} \cdot \underline{\theta}^{\epsilon}(-) \stackrel{\text{def}}{=} M_{\text{TM}}^{\times}(-) \cdot \underline{\theta}^{\epsilon}(-)$ ,  $M_{\text{TM}}^{\times} \cdot \infty \underline{\theta}^{\epsilon}(-) \stackrel{\text{def}}{=} M_{\text{TM}}^{\times}(-) \cdot \infty \underline{\theta}^{\epsilon}(-)$  — which are **compatible**, relative to the **first restriction** operation discussed in Corollary 2.5, (ii), with the corresponding subsets “ $M_{\text{TM}}^{\times}(-)$ ”, “ $M_{\text{TM}}^{\times} \cdot \underline{\theta}^{\epsilon}(-)$ ”, “ $M_{\text{TM}}^{\times} \cdot \infty \underline{\theta}^{\epsilon}(-)$ ” of Proposition 1.4 and Corollary 1.12 [cf. Corollary 1.12, (a), (c), (e); Corollary 1.12, (i); Remark 1.11.5, (i), (ii)]. Also, [cf. Corollary 1.12] let us write

$$M_{\text{TM}}^{\times \mu}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \stackrel{\text{def}}{=} M_{\text{TM}}^{\times}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})/M_{\text{TM}}^{\mu}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})$$

— where  $M_{\text{TM}}^{\mu}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \subseteq M_{\text{TM}}^{\times}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})$  denotes the submodule of torsion elements.

(ii) (Splittings at Zero-labeled Evaluation Points) *In the situation of Corollary 2.5, (ii), suppose that  $t$  is taken to be the zero element. Then the set  $\underline{\theta}^{\epsilon}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})$  (respectively,  $\infty \underline{\theta}^{\epsilon}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})$ ) is equal to the  $\mu_{2l-}$  (respectively,  $\mu_{-}$ ) orbit of the **identity** element [i.e., the zero element of cohomology module in question, if one denotes the module structure additively]. In particular, if one considers the quotient of the diagram of the first display of (i) by  $M_{\text{TM}}^{\mu}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})$ , then restriction to the decomposition groups  $D_{t,\mu_{-}}^{\delta}$  of Corollary 2.4, (ii), (c), determines splittings*

$$M_{\text{TM}}^{\times \mu}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma}) \times \{\infty \underline{\theta}^{\epsilon}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})/M_{\text{TM}}^{\mu}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})\}$$

of  $M_{\text{TM}}^{\times} \cdot \infty \underline{\theta}^{\epsilon}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})/M_{\text{TM}}^{\mu}(\Pi_{\underline{v}\blacktriangleleft}^{\gamma})$  which are **compatible**, relative to the **first restriction** operation discussed in Corollary 2.5, (ii), with the **splittings** of Corollary 1.12, (ii).

*Proof.* Assertions (i) and (ii) follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

### **Remark 2.6.1.**

(i) One of the most *central* properties, from the point of view of the theory of the present series of papers, of the *evaluation algorithm* of Corollary 2.5, (iii), consists of the observation that this algorithm is performed

relative to a **single basepoint** — i.e., from a more *geometric* point of view, relative to the “fundamental group”  $\Pi_{\underline{v}\blacktriangleleft}^{\gamma}$  corresponding to the **connected** subgraph  $\Gamma_{\underline{\underline{X}}}^{\blacktriangleleft} \subseteq \Gamma_{\underline{\underline{X}}}$  [cf. Remark 2.1.1, (ii)].

<!-- page 77 -->
In particular, despite the fact that we are ultimately interested in [not a single, but rather] a *plurality* of theta values, associated to the various  $|t| \in |\mathbb{F}_l|$ , these theta values

$$\underline{\theta}^{|t|}(\Pi_{\underline{v}}^{\gamma})_{\bullet} \subseteq H^1(G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})_{\bullet}), (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}}^{\gamma})_{\bullet})$$

for various  $|t| \in |\mathbb{F}_l|$  are all computed relative to the **single copy** [i.e., which is *independent* of  $|t|!$ ] of the Galois group  $G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})_{\bullet}$  and the **single cyclotome**  $(l \cdot \Delta_{\Theta})(\Pi_{\underline{v}}^{\gamma})_{\bullet}$  [i.e., which is *independent* of  $|t|!$ ] arising from  $\Pi_{\underline{v}}^{\gamma}|_{\bullet}$  — i.e., arising from the “single basepoint” under consideration. We shall refer to this phenomenon by the term **conjugate synchronization**. This conjugate synchronization is necessary in order to perform **Kummer theory** [cf. the discussion of *Galois evaluation* in Remark 1.12.4], as we shall do in §3.

(ii) Put another way, the significance of conjugate synchronization in the context of Kummer theory — especially, in the context of the theory of **Gaussian Frobenioids**, to be developed in §3 below — may be understood as arising from the requirement that the *collection of theta values*, for  $|t| \in \mathbb{F}_l^*$ , be treated as

a **single unified entity**, whose Kummer theory may be described by considering the action of a **single Galois group** in the context of the *simultaneous extraction of  $N$ -th roots* of all theta values, relative to a **single cyclotome** [i.e., copy of the module of  $N$ -th roots of unity] that acts *simultaneously* on the  $N$ -th roots of all of the theta values, and in a fashion that is *compatible with the Kummer theory of the “base field”* [i.e., arising from the quotient  $\Pi_{\underline{v}}^{\gamma}|_{\bullet} \rightarrow G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})_{\bullet}$ ].

This point of view may only be realized by means of a “**single basepoint**” of a suitable category of coverings of a geometric object that consists of a **single connected component** [cf. the discussion of *Galois evaluation* in Remark 1.12.4; the discussion of [EtTh], Remark 1.10.4]. Also, we recall [cf. the discussion of *Galois evaluation* in Remark 1.12.4] that this “*Kummer-theoretic representation*” of the [“Frobenioid-theoretic”] monoid generated by the [“Frobenioid-theoretic”] theta function satisfies the crucial property of being compatible [unlike the various ring structures involved!] with the “**log-wall**” [cf. the theory of [AbsTopIII]]. This crucial property will play a fundamental role in the theory to be developed in [IUTchIII].

### **Remark 2.6.2.**

(i) In the context of the discussion of conjugate synchronization in Remark 2.6.1, it is useful to recall the theory of  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -*Hodge theaters*

$${}^{\dagger}\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}}} = ({}^{\dagger}\mathfrak{D}_{\prec} \xleftarrow{{}^{\dagger}\phi_{\pm}^{\Theta^{\pm}}} {}^{\dagger}\mathfrak{D}_T \xrightarrow{{}^{\dagger}\phi_{\pm}^{\Theta^{\text{ell}}}} {}^{\dagger}\mathcal{D}^{\odot \pm})$$

[cf. [IUTchI], Definition 6.4, (iii)] developed in [IUTchI], §6. That is to say, from the point of view of the theory of  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -Hodge theaters, it is natural to think

- (a) of the *topological group*  $\Pi_{\underline{v}}$  that appears in Corollaries 2.4, 2.5, and 2.6 as the tempered fundamental group of  ${}^{\dagger}\mathcal{D}_{\prec, \underline{v}}$ ,

<!-- page 78 -->
(b) of the *topological group*  $\widehat{\Pi}_v^\pm$  that appears in Corollaries 2.4, 2.5, and 2.6 as the *commensurator of the closure* of  $\Pi_v$  [i.e., relative to the interpretation of (a)] inside the profinite fundamental group of  ${}^\dagger\mathcal{D}^{\otimes\pm}$  relative to the composite poly-morphism

$${}^\dagger\mathcal{D}_{\succ, v} \xrightarrow{({}^\dagger\phi_{v_0}^{\otimes\pm})^{-1}} {}^\dagger\mathcal{D}_{v_0} \xrightarrow{{}^\dagger\phi_{v_0}^{\otimes\text{ell}}} {}^\dagger\mathcal{D}^{\otimes\pm}$$

determined by the portions of  ${}^\dagger\phi_\pm^{\otimes\pm}$ ,  ${}^\dagger\phi_\pm^{\otimes\text{ell}}$  labeled by  $0 \in T$ ,  $v \in \mathbb{V}$  [cf. the discussions of [IUTchI], Examples 6.2, (i); 6.3, (i)], and

(c) of the  $\widehat{\Delta}_v^\pm$ -outer action of  $\widehat{\Delta}_v^{\text{cor}}/\widehat{\Delta}_v^\pm \xrightarrow{\sim} \mathbb{F}_l^{\times\pm}$  that appears in Corollary 2.4, (iii), as corresponding to the  $\mathbb{F}_l^{\times\pm}$ -symmetry of [IUTchI], Proposition 6.8, (i).

Relative to the interpretation of (a), (b), and (c), one has the following *fundamental observation* concerning the discussion of Remark 2.6.1:

the **single basepoint** that underlies the *conjugate synchronization* discussed in Remark 2.6.1 is *compatible* with the **single basepoint** that underlies the *label synchronization* discussed in [IUTchI], Remark 6.12.4.

That is to say, both of these basepoints may be thought of as arising from a *single basepoint* that gives rise to the various topological groups  $\Pi_v$ ,  $\widehat{\Pi}_v^\pm$ , etc. that appear in Corollaries 2.4, 2.5, and 2.6. In particular,

the **conjugate synchronization** discussed in Remark 2.6.1 is **compatible** with the  $\mathbb{F}_l^{\times\pm}$ -symmetry of [IUTchI], Proposition 6.8, (i) [cf. also Remark 3.8.3 below].

Indeed, this compatibility is essentially the content of Corollary 2.4, (iii) [cf. (c) above].

(ii) Note that the compatibility of basepoints discussed in (i) *contrasts sharply* with the *incompatibility* of the conjugate synchronization basepoint of Remark 2.6.1 with the  $\mathbb{F}_l^*$ -symmetry of [IUTchI], Proposition 4.9, (i), in the case of  $\mathcal{D}\text{-}\Theta\text{NF}\text{-}\text{Hodge theaters}$ . At a more concrete level, this difference between  $\mathbb{F}_l^{\times\pm}$ - and  $\mathbb{F}_l^*$ -symmetries may be understood as a consequence of the fact that whereas the  $\mathbb{F}_l^{\times\pm}$ -symmetry is defined relative to a **single copy** of a local geometric object at  $v$  — i.e., “ $\widehat{\Pi}_v^\pm$ ” [cf. (a), (b), (c) above] — the  $\mathbb{F}_l^*$ -symmetry involves **permuting multiple copies** of local geometric objects in such a way that one may only identify these multiple copies with one another at the expense of allowing the phenomenon of “**label crushing**” [cf. the discussions of [IUTchI], Remark 4.9.2, (i), (ii); 6.12.6, (i), (ii), (iii)].

(iii) Another important property of the  $\mathbb{F}_l^{\times\pm}$ -symmetry — which is not satisfied by the  $\mathbb{F}_l^*$ -symmetry! — is that the  $\mathbb{F}_l^{\times\pm}$ -symmetry allows **comparison** with the *label zero* [cf. the discussion of [IUTchI], Remark 6.12.5], hence, in particular, comparison with the copies of “ $\mathcal{O}_k^\times$ ” [cf. the discussion of Remark 1.12.2] that occur in the *splittings* of Corollary 1.12, (ii), that give rise to the crucial *constant multiple rigidity of the étale theta function*. This important property is precisely the content of Corollary 2.6.

<!-- page 79 -->
## **Remark 2.6.3.**

(i) The discussion of *independent conjugacy indeterminacies* in Remark 2.5.2 and of “*single basepoints*” that are compatible with the  $\mathbb{F}_l^{\times \pm}$ -symmetry of [IUTchI], §6, in Remarks 2.6.1, 2.6.2 imply rather **severe restrictions** concerning the **subgraph** “ $\Gamma_{\check{Y}}^\bullet \subseteq \Gamma_{\check{Y}}$ ” of Remark 2.1.1, (ii). That is to say, suppose that one attempts to develop the theory of the present §2 for *another subgraph*  $\Gamma'$  of the graph  $\Gamma_{\check{Y}}$ . Recall from the discussion of Remark 2.1.1, (i), that the graph  $\Gamma_{\check{Y}}$  may be thought of as a “*copy of the real line*  $\mathbb{R}$ ”, in which the integers  $\mathbb{Z} \subseteq \mathbb{R}$  are taken to be the *vertices*, and the line segments joining the integers are taken to be the *edges*. Then the discussion of “**single basepoints**” [cf. Remark 2.6.1] implies, first of all, that

(a) this subgraph  $\Gamma'$  must be **connected**.

Since, moreover, one wishes to consider the crucial **splittings** of Corollary 2.6, (ii) [cf. Remark 2.6.2, (iii)], it follows that

(b) this subgraph  $\Gamma'$  must **contain** the vertex of  $\Gamma_{\check{Y}}$  labeled “0”.

The conditions (a) and (b) already impose substantial restrictions on  $\Gamma'$  and hence on the *collection of values of the étale theta function* that may arise by restricting to the  $\mu_-$ -translates of the cusps that lie in  $\Gamma'$  [cf. Remark 2.5.1, (ii)] — i.e., on the collection of

$$\underline{q}^{j^2} =_v$$

obtained by allowing  $\underline{j} \in \mathbb{Z}$  to range [relative to the identification of the vertices of  $\Gamma_{\check{Y}}$  with the *integral points of the real line*] over the “vertices” of  $\Gamma'$  [cf. Remark 2.5.1, (i)].

(ii) By abuse of notation, let us write “ $\underline{j} \in \Gamma'$ ” for “vertices”  $\underline{j} \in \mathbb{Z}$  that lie in  $\Gamma'$ . Also, for simplicity, let us assume that the subgraph  $\Gamma'$  is *finite* [cf. (iii) below]. Then ultimately, in the theory of [IUTchIV], when we consider various **height inequalities**, we shall be concerned with the issue of **maximizing** the quantity

$$\|\Gamma'\| \stackrel{\text{def}}{=} |\Gamma'|^{-1} \cdot \sum_{j \in \mathbb{F}_l^*} \min_{\underline{j} \in j \cap \Gamma'} \{ \underline{j}^2 \}$$

— where we write  $|\Gamma'|$  for the *cardinality* of the image in  $\mathbb{F}_l^*$  of the nonzero elements of  $\Gamma'$ ; we regard the “min” over an empty set as being equal to *zero*; we think of the various  $j \in \mathbb{F}_l^*$  as corresponding to the *subsets of*  $\mathbb{Z}$  determined by the fibers of the natural projection  $\mathbb{Z} \rightarrow |\mathbb{F}_l|$  ( $\supseteq \mathbb{F}_l^*$ ). Here, we observe that

(c) the set of “ $\underline{j}$ ’s” that occur in the “min” ranging over “ $\underline{j}$ ” [i.e., not over “ $j$ ”!] that appears in the definition of  $\|\Gamma'\|$  is always equal to a **fiber** of the restriction to the set of vertices of  $\Gamma'$  of the **natural projection**  $\mathbb{Z} \rightarrow |\mathbb{F}_l|$ .

In fact, this observation (c) is, in essence, a consequence of the phenomenon discussed in Remark 2.5.2 of **independent conjugacy indeterminacies** [cf., especially, Remark 2.5.2, (iv)] — i.e., roughly speaking, that

<!-- page 80 -->
one cannot restrict the étale theta function to “**one**  $\underline{j} \in \Gamma'$ ” without *also* restricting the étale theta function to the various “**other**  $\underline{j} \in \Gamma'$ ” that lie in the **same fiber** over  $|\mathbb{F}_l|$ .

Next, let us make the [easily verified — cf. (a), (b)!] observation that if one thinks of  $||\Gamma'||$  *as a function of*  $|\Gamma'|$ , then as  $|\Gamma'|$  ranges over the positive integers, it holds that

(d) the function of  $|\Gamma'|$  constituted by  $||\Gamma'||$  — which may be thought of as a sort of *average* — is a **monotone increasing** [but not strictly increasing!] function of  $|\Gamma'|$  valued in the positive rational numbers which attains its **maximum** when  $|\Gamma'| = l^*$  and is **constant** for  $|\Gamma'| \geq l^*$ .

Now it follows formally from (d) that, as  $|\Gamma'|$  ranges over the positive integers, the quantity  $||\Gamma'||$  attains its *maximum* when  $|\Gamma'| = l^*$  — hence, in particular, when  $\Gamma'$  is taken to be  $\Gamma_{\check{Y}}^{\blacktriangleleft}$ . Thus, from the point of view of the issue of maximizing this quantity  $||\Gamma'||$ , there is “*no loss of generality*” in assuming that  $\Gamma' = \Gamma_{\check{Y}}^{\blacktriangleleft}$  [cf. also the discussion of (iv) below].

(iii) Although in the discussion of (ii) above we assumed that  $\Gamma'$  is *finite*, this assumption does not in fact result in any loss of generality. Indeed, one verifies immediately that  $||\Gamma'||$  is *defined, finite*, and satisfies the evident analogue of (d) even for *infinite*  $\Gamma'$ . Thus, the case of infinite  $\Gamma'$  may be excluded without loss of generality.

(iv) Ultimately, in §4 of the present paper, we shall be concerned with the issue of **globalizing**, via the construction of various *global realified Frobenioids*, the monoids determined by the *theta values* at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  that appear in the present §2. This globalization will be achieved, in effect, by imposing the condition that the **product formula** be satisfied. On the other hand, the *indeterminacies* discussed in (ii) above [cf., especially, (ii), (c)] that arise when a fiber of  $\Gamma'$  over  $|\mathbb{F}_l|$  contains *more than one element* are easily seen to be *fundamentally incompatible* with the product formula. In particular, from the point of view of the issue of maximizing the quantity  $||\Gamma'||$ , in fact the *only choice* for  $\Gamma'$  that is compatible with the “globalization via the product formula” to be performed in §4 is  $\Gamma_{\check{Y}}^{\blacktriangleleft}$ .

(v) One may summarize the discussion of (i), (ii), (iii), and (iv) as follows:

the *collection of values* “ $\underline{q} \stackrel{j^2}{=} \underline{v}$ ” of the étale theta function determined by the subgraph  $\Gamma_{\check{Y}}^{\blacktriangleleft}$  is of a **highly distinguished** nature

— and, indeed, is *essentially determined* [cf. the discussion at the end of (ii); the discussion of (iv)] by the requirement of **maximizing** the quantity “ $||\Gamma'||$ ” in a fashion compatible with the **global product formula**, together with various *qualitative considerations* that arise from Corollaries 2.4, 2.5, 2.6; the discussion of Remarks 2.5.1, 2.5.2, 2.6.1, 2.6.2.

**Definition 2.7.** In the notation of Definition 2.3: Let

$$\mathbb{M}_*^\Theta = \{\dots \rightarrow \mathbb{M}_{M'}^\Theta \rightarrow \mathbb{M}_M^\Theta \rightarrow \dots\}$$

<!-- page 81 -->
be a *projective system of mono-theta environments* as in Proposition 1.5, such that  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta) \cong \Pi_{\underline{v}}$ .

(i) Write

$$\Pi_{\mathbb{M}_*^\Theta}$$

for the *inverse limit* of the induced projective system of topological groups  $\{\dots \rightarrow \Pi_{\mathbb{M}_*^\Theta} \rightarrow \Pi_{\mathbb{M}_*^\Theta} \rightarrow \dots\}$  [cf. the notation discussed at the beginning of Definition 1.1]. Thus, [in the notation of Proposition 1.5] we have a *natural homomorphism of topological groups*

$$\Pi_{\mathbb{M}_*^\Theta} \rightarrow \Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$$

whose *kernel* may be identified with the *exterior cyclotome*  $\Pi_\mu(\mathbb{M}_*^\Theta)$ , and whose *image* is the subgroup of  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta) \cong \Pi_{\underline{v}}$  determined by  $\Pi_{\underline{v}}^{\text{tp}}$ .

(ii) Write

$$\Pi_{\mathbb{M}_*^\Theta_{\blacktriangleleft}} \subseteq \Pi_{\mathbb{M}_*^\Theta_{\blacktriangleright}} \subseteq \Pi_{\mathbb{M}_*^\Theta}$$

for the respective *inverse images* of  $\Pi_{\underline{v}\blacktriangleleft} \subseteq \Pi_{\underline{v}\blacktriangleright} \subseteq \Pi_{\underline{v}} \cong \Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$  in  $\Pi_{\mathbb{M}_*^\Theta}$ ;

$$\Pi_\mu(\mathbb{M}_*^\Theta_{\blacktriangleleft}), \quad (l \cdot \Delta_\Theta)(\mathbb{M}_*^\Theta_{\blacktriangleleft}), \quad \Pi_{\underline{v}\blacktriangleleft}(\mathbb{M}_*^\Theta_{\blacktriangleleft}), \quad G_{\underline{v}}(\mathbb{M}_*^\Theta_{\blacktriangleleft})$$

for the *subquotients* of  $\Pi_{\mathbb{M}_*^\Theta_{\blacktriangleleft}}$  determined by the subquotient  $\Pi_\mu(\mathbb{M}_*^\Theta)$  of  $\Pi_{\mathbb{M}_*^\Theta}$  and the subquotients  $(l \cdot \Delta_\Theta)(\Pi_{\underline{X}}(\mathbb{M}_*^\Theta))$  [cf. Proposition 1.4],  $\Pi_{\underline{v}\blacktriangleleft}$ , and  $G_{\underline{v}}(\Pi_{\underline{X}}(\mathbb{M}_*^\Theta))$  [cf. Corollary 2.5, (i)] of  $\Pi_{\underline{v}} \cong \Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ . Thus, we obtain a **cyclotomic rigidity isomorphism**

$$(l \cdot \Delta_\Theta)(\mathbb{M}_*^\Theta_{\blacktriangleleft}) \xrightarrow{\sim} \Pi_\mu(\mathbb{M}_*^\Theta_{\blacktriangleleft})$$

— i.e., by *restricting* the cyclotomic rigidity isomorphism  $(l \cdot \Delta_\Theta)(\mathbb{M}_*^\Theta) \xrightarrow{\sim} \Pi_\mu(\mathbb{M}_*^\Theta)$  of Proposition 1.5, (iii), to  $\Pi_{\mathbb{M}_*^\Theta_{\blacktriangleleft}}$ .

**Corollary 2.8. (Mono-theta-theoretic Theta Evaluation)** *In the notation of Definition 2.7: Suppose that we are in the situation of Proposition 2.2, (ii); Corollary 2.5, (ii); to simplify notation, we assume that  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta) = \Pi_{\underline{v}}$ , and we use the notation for objects constructed from “ $\Pi_{\underline{v}}$ ” to denote the corresponding objects constructed from  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ . Also, let us write*

$$(\mathbb{M}_*^\Theta)^\gamma$$

*for the projective system of mono-theta environments obtained via transport of structure from the isomorphism  $\Pi_{\underline{v}} \xrightarrow{\sim} \Pi_{\underline{v}}^\gamma$  determined by conjugation by  $\gamma$ .*

(i) **(Restriction of Étale Theta Functions to Subgraphs and Evaluation Points)** *In the situation of Proposition 2.2, (ii); Corollary 2.5, (ii), let us apply the cyclotomic rigidity isomorphisms*

$$(l \cdot \Delta_\Theta)((\mathbb{M}_*^\Theta_{\blacktriangleleft})^\gamma) \xrightarrow{\sim} \Pi_\mu((\mathbb{M}_*^\Theta_{\blacktriangleleft})^\gamma); \quad (l \cdot \Delta_\Theta)((\mathbb{M}_*^\Theta)^\gamma) \xrightarrow{\sim} \Pi_\mu((\mathbb{M}_*^\Theta)^\gamma)$$

<!-- page 82 -->
[cf. Definition 2.7, (ii), applied to  $(\mathbb{M}_*^\Theta)^\gamma$ ] to **replace** “ $(l \cdot \Delta_\Theta)(-)$ ” by “ $\Pi_\mu(-)$ ”. Then the  $\iota^\gamma$ -invariant subsets  $\underline{\theta}^\iota(\Pi_v^\gamma) \subseteq \underline{\theta}(\Pi_v^\gamma)$ ,  $\infty_{\underline{\theta}}^\iota(\Pi_v^\gamma) \subseteq \infty_{\underline{\theta}}(\Pi_v^\gamma)$  [cf. Proposition 2.2, (ii); Corollary 2.5, (ii)] determine  $\iota^\gamma$ -invariant subsets

$$\underline{\theta}_{\text{env}}^\iota((\mathbb{M}_*^\Theta)^\gamma) \subseteq \underline{\theta}_{\text{env}}^\iota((\mathbb{M}_*^\Theta)^\gamma); \quad \infty_{\underline{\theta}}^\iota(\mathbb{M}_*^\Theta)^\gamma \subseteq \infty_{\underline{\theta}}_{\text{env}}^\iota((\mathbb{M}_*^\Theta)^\gamma)$$

[cf. Proposition 1.5, (iii), applied to  $(\mathbb{M}_*^\Theta)^\gamma$ ]; **restriction** of these subsets  $\underline{\theta}_{\text{env}}^\iota((\mathbb{M}_*^\Theta)^\gamma)$ ,  $\infty_{\underline{\theta}}_{\text{env}}^\iota((\mathbb{M}_*^\Theta)^\gamma)$  to  $\Pi_{v}^{\blacktriangleleft}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$  yields  $\mu_{2l-}$ ,  $\mu$ -orbits of elements

$$\underline{\theta}_{\text{env}}^\iota((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma) \subseteq \infty_{\underline{\theta}}_{\text{env}}^\iota((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma) \subseteq \lim_{\hat{J}} H^1(\Pi_{v}^{\blacktriangleleft}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)|_{\hat{J}}, \Pi_\mu((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma))$$

— where  $\hat{J} \subseteq \hat{\Pi}_v$  ranges over the open subgroups of  $\hat{\Pi}_v$  — which, upon further **restriction** to the decomposition groups  $D_{t, \mu-}^\delta$  of Corollary 2.4, (ii), (c), yield  $\mu_{2l-}$ ,  $\mu$ -orbits of elements

$$\underline{\theta}_{\text{env}}^t((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma) \subseteq \infty_{\underline{\theta}}_{\text{env}}^t((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma) \subseteq \lim_{J_G} H^1(G_v((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)|_{J_G}, \Pi_\mu((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma))$$

for each  $t \in \text{LabCusp}^\pm(\Pi_v^\gamma) \xrightarrow{\sim} \text{LabCusp}^\pm(\Pi_v)$  — where  $J_G \subseteq G_v((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$  ranges over the open subgroups of  $G_v((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$ ; the “ $\xrightarrow{\sim}$ ” is induced by conjugation by  $\gamma$ . Moreover, the sets  $\underline{\theta}_{\text{env}}^t((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$ ,  $\infty_{\underline{\theta}}_{\text{env}}^t((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$  depend only on the label  $|t| \in |\mathbb{F}_l|$  determined by  $t$  [cf. Corollary 2.5, (ii)]. Thus, we shall write  $\underline{\theta}_{\text{env}}^{|t|}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma) \stackrel{\text{def}}{=} \underline{\theta}_{\text{env}}^t((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$ ,  $\infty_{\underline{\theta}}_{\text{env}}^{|t|}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma) \stackrel{\text{def}}{=} \infty_{\underline{\theta}}_{\text{env}}^t((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$ .

(ii) (Functorial Group-theoretic Evaluation Algorithm) If one starts with an arbitrary  $\hat{\Delta}_v^\pm$ -conjugate  $\Pi_{v}^{\blacktriangleleft}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$  of  $\Pi_{v}^{\blacktriangleleft}(\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)$ , and one considers, as  $t$  ranges over the elements of  $\text{LabCusp}^\pm(\Pi_v^\gamma) \xrightarrow{\sim} \text{LabCusp}^\pm(\Pi_v)$  [where the “ $\xrightarrow{\sim}$ ” is induced by conjugation by  $\gamma$ ], the resulting  $\mu_{2l-}$ ,  $\mu$ -orbits  $\underline{\theta}_{\text{env}}^{|t|}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$ ,  $\infty_{\underline{\theta}}_{\text{env}}^{|t|}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$  arising from an arbitrary  $\hat{\Delta}_v^\pm$ -conjugate  $I_t^\delta$  of  $I_t$  that is contained in  $\Pi_{v}^{\blacktriangleleft}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)$  [cf. (i)], then one obtains an algorithm for constructing the collections of  $\mu_{2l-}$ ,  $\mu$ -orbits

$$\{\underline{\theta}_{\text{env}}^{|t|}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)\}|_{|t| \in |\mathbb{F}_l|}; \quad \{\infty_{\underline{\theta}}_{\text{env}}^{|t|}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma)\}|_{|t| \in |\mathbb{F}_l|}$$

which is **functorial** in the projective system of mono-theta environments  $\mathbb{M}_*^\Theta$  and, moreover, **compatible** with the independent conjugacy actions of  $\hat{\Delta}_v^\pm$  on the sets  $\{I_t^{\gamma_1}\}_{\gamma_1 \in \hat{\Pi}_v^\pm} = \{I_t^{\gamma_1}\}_{\gamma_1 \in \hat{\Delta}_v^\pm}$  and  $\{\Pi_{v}^{\blacktriangleleft}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma_2)\}_{\gamma_2 \in \hat{\Pi}_v^\pm} = \{\Pi_{v}^{\blacktriangleleft}((\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma_2)\}_{\gamma_2 \in \hat{\Delta}_v^\pm}$  [cf. the sets of Corollary 2.4, (i); Remark 2.2.1].

(iii) (Splittings at Zero-labeled Evaluation Points) In the situation of (i), suppose that  $t$  is taken to be the zero element. Then, by applying the cyclotomic rigidity isomorphisms of (i) to replace “ $(l \cdot \Delta_\Theta)(-)$ ” by “ $\Pi_\mu(-)$ ” — an operation that, when applied to “ $M_{\text{TM}}^{??}(-)$ ” [where “??”  $\in \{\times, \mu, \times\mu\}$ ], we shall denote by replacing the notation “ $\Pi_{v}^{\blacktriangleleft}^\gamma$ ” by “ $(\mathbb{M}_{*}^{\blacktriangleleft}^\Theta)^\gamma$ ” — in Corollary 2.6, (ii), the

<!-- page 83 -->
*second restriction operation discussed in (i) determines **splittings** [cf. Corollary 2.6, (ii)]*

$$M_{\text{TM}}^{\times \mu}((\mathbb{M}_{*\downarrow}^\Theta)^\gamma) \times \{\infty_{\text{env}}^\theta((\mathbb{M}_{*\downarrow}^\Theta)^\gamma)/M_{\text{TM}}^\mu((\mathbb{M}_{*\downarrow}^\Theta)^\gamma)\}$$

of  $M_{\text{TM}}^\times \cdot \infty_{\text{env}}^\theta((\mathbb{M}_{*\downarrow}^\Theta)^\gamma)/M_{\text{TM}}^\mu((\mathbb{M}_{*\downarrow}^\Theta)^\gamma)$  which are **compatible**, relative to the first restriction operation discussed in (i), with the splittings of Corollary 1.12, (ii) [i.e., relative to any isomorphism  $\mathbb{M}_*^\Theta \xrightarrow{\sim} \mathbb{M}_*^\Theta(\Pi_{\underline{v}})$  — cf. Proposition 1.2, (i); Proposition 1.5, (i); Remarks 2.8.1, 2.8.2 below].

*Proof.* Assertions (i), (ii), and (iii) follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

**Remark 2.8.1.** One may regard Corollaries 2.5, 2.6 as a special case of Corollary 2.8, i.e., the case where the projective system of mono-theta environments  $\mathbb{M}_*^\Theta$  arises from the topological group  $\Pi_{\underline{v}}$  by applying the *functorial group-theoretic algorithm* of Proposition 1.2, (i) [cf. also Proposition 1.5, (i)].

**Remark 2.8.2.** The significance of the **mono-theta-theoretic** version of Corollaries 2.5, 2.6 constituted by Corollary 2.8 lies in the fact that this mono-theta-theoretic version allows one to relate the **group-theoretic** *theta evaluation theory* of the present §2 to the theory of **Frobenioid-theoretic** *theta functions* associated to *tempered Frobenioids* [cf. [EtTh], §5], i.e., by considering the case where  $\mathbb{M}_*^\Theta$  arises from a tempered Frobenioid [cf. Proposition 1.2, (ii)]. For instance, by considering the case where  $\mathbb{M}_*^\Theta$  arises from a tempered Frobenioid, one may treat the *Frobenioid-theoretic cyclotomes* [i.e., cyclotomes that arise from the *units* of the Frobenioid] of Proposition 1.3, (i), in the context of the theory of the present §2.

**Remark 2.8.3.**

(i) The use of the **archimedean** *line segment*  $\Gamma_{\underline{X}}^\bullet \subseteq \Gamma_{\underline{X}}$  [cf. Remark 2.1.1, (ii)] to single out the elements  $\in \{-l^*, -l^* + 1, \dots, -1, 0, 1, \dots, l^* - 1, l^*\}$  — i.e., the elements with *absolute value*  $\leq l^*$  — within the **nonarchimedean** *congruence classes modulo  $l$*  constituted by an element  $\in \mathbb{F}_l^*$  is reminiscent of the computation of the *set of global sections* of an arithmetic line bundle on a number field [cf., e.g., [Szp], pp. 13-14], as well as of the *arithmetic* inherent in the *graph theory* associated to the loop  $\Gamma_{\underline{X}}$  [cf. [SemiAnbd], Remark 1.5.1].

(ii) The sort of argument discussed in (i) involving the **connected**, “*archimedean*” *line segment*  $\Gamma_{\underline{X}}^\bullet \subseteq \Gamma_{\underline{X}}$  [cf. Remark 2.6.1 for more on the importance of this *connectedness*] depends, in an essential way, on the *discreteness* of  $\underline{\mathbb{Z}}$  ( $\cong \mathbb{Z}$ ). Put another way, this sort of argument may be thought of as an application of the **discrete rigidity** that forms one of the central themes of [EtTh]. Note, moreover, that in the context of Corollary 2.8, this application of discrete rigidity is closely related to the application of **cyclotomic rigidity**. This is perhaps not so surprising, since *discrete rigidity* — in the form of the discreteness of *squares of elements* of  $\underline{\mathbb{Z}}$ , i.e., in effect, the quotient of  $\underline{\mathbb{Z}}$  by the action of  $\{\pm 1\}$  — may be thought of as a sort of **dual** property to the *cyclotomic rigidity* of “ $(l \cdot \Delta_\Theta)(-)$ ”. Indeed, one

<!-- page 84 -->
may think of this duality as being embodied in the very *structure* and *values* of the étale theta function [cf. [EtTh], Proposition 1.4, (ii), (iii); [EtTh], Proposition 1.5, (ii)].

In a similar vein, one may also consider the theory of group-theoretic theta evaluation developed in the present §2 in the context of the *natural isomorphism* “ $\mu_{\widehat{\mathbb{Z}}}(G_k) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\Pi_X)$ ” of [AbsTopIII], Corollary 1.10, (c) [cf. also Proposition 1.3, (ii); Corollary 1.11, (b)].

## **Corollary 2.9. (Theta Evaluation via Base-field-theoretic Cyclotomes)**

*Suppose that we are in the situation of Proposition 2.2, (ii); Corollary 2.5, (ii). Also, let us write*

$$\mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}(\Pi_{\underline{v}})) \xrightarrow{\sim} (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}}); \quad \mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})) \xrightarrow{\sim} (l \cdot \Delta_{\Theta})(\Pi_{\underline{v}}^{\gamma})$$

*for the cyclotomic rigidity isomorphisms determined by the natural isomorphism “ $\mu_{\widehat{\mathbb{Z}}}(G_k) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\Pi_X)$ ” of [AbsTopIII], Corollary 1.10, (c) [cf. also Proposition 1.3, (ii); Corollary 1.11, (b)] and its restriction to  $\Pi_{\underline{v}}^{\gamma}$  [cf. Corollary 2.5, (i)].*

**(i) (Restriction of Étale Theta Functions to Subgraphs and Evaluation Points)** *In the situation of Proposition 2.2, (ii); Corollary 2.5, (ii), let us apply the above cyclotomic rigidity isomorphisms to replace “ $(l \cdot \Delta_{\Theta})(-)$ ” by “ $\mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}(-))$ ”. Then the  $\iota^{\gamma}$ -invariant subsets  $\underline{\theta}^{\iota}(\Pi_{\underline{v}}^{\gamma}) \subseteq \underline{\theta}(\Pi_{\underline{v}}^{\gamma})$ ,  $\infty \underline{\theta}^{\iota}(\Pi_{\underline{v}}^{\gamma}) \subseteq \infty \underline{\theta}(\Pi_{\underline{v}}^{\gamma})$  [cf. Proposition 2.2, (ii); Corollary 2.5, (ii)] determine  $\iota^{\gamma}$ -invariant subsets*

$$\underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma}) \subseteq \underline{\theta}_{\text{bs}}(\Pi_{\underline{v}}^{\gamma}); \quad \infty \underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma}) \subseteq \infty \underline{\theta}_{\text{bs}}(\Pi_{\underline{v}}^{\gamma})$$

— where one may think of the “bs” as an abbreviation of the term “**base-field-theoretic**”; restriction of these subsets  $\underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma})$ ,  $\infty \underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma})$  to  $\Pi_{\underline{v}}^{\gamma}$  yields  $\mu_{2l-}$ ,  $\mu$ -orbits of elements

$$\underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma}) \subseteq \infty \underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma}) \subseteq \lim_{\widehat{J}} H^1(\Pi_{\underline{v}}^{\gamma}|_{\widehat{J}}, \mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})))$$

— where  $\widehat{J} \subseteq \widehat{\Pi}_{\underline{v}}$  ranges over the open subgroups of  $\widehat{\Pi}_{\underline{v}}$  — which, upon further restriction to the decomposition groups  $D_{t, \mu-}^{\delta}$  of Corollary 2.4, (ii), (c), yield  $\mu_{2l-}$ ,  $\mu$ -orbits of elements

$$\underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma}) \subseteq \infty \underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma}) \subseteq \lim_{J_G} H^1(G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})|_{J_G}, \mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})))$$

for each  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{v}}^{\gamma}) \xrightarrow{\sim} \text{LabCusp}^{\pm}(\Pi_{\underline{v}})$  — where  $J_G \subseteq G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})$  ranges over the open subgroups of  $G_{\underline{v}}(\Pi_{\underline{v}}^{\gamma})$ ; the “ $\xrightarrow{\sim}$ ” is induced by conjugation by  $\gamma$ . Moreover, the sets  $\underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma})$ ,  $\infty \underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma})$  depend only on the label  $|t| \in |\mathbb{F}_l|$  determined by  $t$  [cf. Corollary 2.5, (ii)]. Thus, we shall write  $\underline{\theta}_{\text{bs}}^{|t|}(\Pi_{\underline{v}}^{\gamma}) \stackrel{\text{def}}{=} \underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma})$ ,  $\infty \underline{\theta}_{\text{bs}}^{|t|}(\Pi_{\underline{v}}^{\gamma}) \stackrel{\text{def}}{=} \infty \underline{\theta}_{\text{bs}}^{\iota}(\Pi_{\underline{v}}^{\gamma})$ .

<!-- page 85 -->
(ii) **(Functorial Group-theoretic Evaluation Algorithm)** *If one starts with an arbitrary  $\widehat{\Delta}_v^\pm$ -conjugate  $\Pi_{v\blacktriangleleft}^\gamma$  of  $\Pi_{v\blacktriangleleft}^\circ$ , and one considers, as  $t$  ranges over the elements of  $\text{LabCusp}^\pm(\Pi_v^\gamma) \xrightarrow{\sim} \text{LabCusp}^\pm(\Pi_v)$  [where the “ $\xrightarrow{\sim}$ ” is induced by conjugation by  $\gamma$ ], the resulting  $\mu_{2l}^-$ ,  $\mu$ -orbits  $\theta_{\text{bs}}^{|t|}(\Pi_{v\blacktriangleleft}^\gamma)$ ,  $\infty_{\text{bs}}^{|t|}(\Pi_{v\blacktriangleleft}^\gamma)$  arising from an arbitrary  $\widehat{\Delta}_v^\pm$ -conjugate  $I_t^\delta$  of  $I_t$  that is contained in  $\Pi_{v\blacktriangleleft}^\gamma$  [cf. (i)], then one obtains an algorithm for constructing the collections of  $\mu_{2l}^-$ ,  $\mu$ -orbits*

$$\{\theta_{\text{bs}}^{|t|}(\Pi_{v\blacktriangleleft}^\gamma)\}|_{t| \in |\mathbb{F}_l|}; \quad \{\infty_{\text{bs}}^{|t|}(\Pi_{v\blacktriangleleft}^\gamma)\}|_{t| \in |\mathbb{F}_l|}$$

*which is functorial in the topological group  $\Pi_v$  and, moreover, compatible with the independent conjugacy actions of  $\widehat{\Delta}_v^\pm$  on the sets  $\{I_t^{\gamma_1}\}_{\gamma_1 \in \widehat{\Pi}_v^\pm} = \{I_t^{\gamma_1}\}_{\gamma_1 \in \widehat{\Delta}_v^\pm}$  and  $\{\Pi_{v\blacktriangleleft}^{\gamma_2}\}_{\gamma_2 \in \widehat{\Pi}_v^\pm} = \{\Pi_{v\blacktriangleleft}^{\gamma_2}\}_{\gamma_2 \in \widehat{\Delta}_v^\pm}$  [cf. the sets of Corollary 2.4, (i); Remark 2.2.1].*

(iii) **(Splittings at Zero-labeled Evaluation Points)** *In the situation of (i), suppose that  $t$  is taken to be the zero element. Then, by applying the cyclotomic rigidity isomorphisms reviewed above to replace “ $(l \cdot \Delta_\Theta)(-)$ ” by “ $\mu_{\widehat{\mathbb{Z}}}(G_v(-))$ ” — an operation that, when applied to “ $M_{\text{TM}}^{??}(-)$ ” [where “??”  $\in \{\times, \mu, \times \mu\}$ ], we shall denote by means of a subscript ‘bs” — in Corollary 2.6, (ii), the second restriction operation discussed in (i) determines splittings [cf. Corollary 2.6, (ii)]*

$$M_{\text{TM}}^{\times \mu}(\Pi_{v\blacktriangleleft}^\gamma)_{\text{bs}} \times \{\infty_{\text{bs}}^{|t|}(\Pi_{v\blacktriangleleft}^\gamma)/M_{\text{TM}}^\mu(\Pi_{v\blacktriangleleft}^\gamma)_{\text{bs}}\}$$

*of  $M_{\text{TM}}^\times \cdot \infty_{\text{bs}}^{|t|}(\Pi_{v\blacktriangleleft}^\gamma)/M_{\text{TM}}^\mu(\Pi_{v\blacktriangleleft}^\gamma)_{\text{bs}}$  which are compatible, relative to the first restriction operation discussed in (i) and the cyclotomic rigidity isomorphisms reviewed above, with the splittings of Corollary 1.12, (ii).*

*Proof.* Assertions (i), (ii), and (iii) follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

### **Remark 2.9.1.**

(i) Let us recall that [the cyclotomic rigidity isomorphisms involving] the cyclotomes “ $\Pi_\mu(-)$ ” that appear in Corollary 2.8 admit a **multiradial** formulation [cf. Corollary 1.10]. By contrast, at least relative to the point of view of Remark 1.11.3, (iv), [the cyclotomic rigidity isomorphisms involving] the cyclotomes “ $\mu_{\widehat{\mathbb{Z}}}(G_v(-))$ ” that appear in Corollary 2.9 only admit a **uniradial** formulation — i.e., unless one is willing to *sacrifice the crucial cyclotomic rigidity* under consideration as in the formulation of Corollary 1.11.

(ii) On the other hand, the use of [the cyclotomic rigidity isomorphisms involving] the cyclotomes “ $\mu_{\widehat{\mathbb{Z}}}(G_v(-))$ ” has the crucial advantage that it allows one to apply the [not *multiradially* (!), but rather] **uniradially defined** *natural surjection*

$$H^1(G_v(-), \mu_{\widehat{\mathbb{Z}}}(G_v(-))) \twoheadrightarrow \widehat{\mathbb{Z}}$$

of Remark 1.11.5, (i), (ii).

<!-- page 86 -->
(iii) One immediate consequence of the discussion of (i) is the observation that, at least relative to the point of view of Remark 1.11.3, (iv), the *algorithms* of Corollary 2.9, (ii), (iii), only give rise to a **uniradially defined** functor. On the other hand, one important consequence of the theory to be developed in [IUTchIII] is the result that,

by applying the theory of *log-shells* [cf. [AbsTopIII]], one may modify these algorithms in such a way as to obtain algorithms that [yield functors which] are *manifestly* **multiradially defined**

— albeit at the cost of allowing for certain [relatively mild!] **indeterminacies**.

<!-- page 87 -->
### Section 3: Tempered Gaussian Frobenioids

In the present §3, we relate the theory of group-theoretic algorithms surrounding the **Hodge-Arakelov-theoretic evaluation** of the *étale theta function on  $l$ -torsion points* developed in §1, §2 to the local portion at bad primes [i.e., at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ] of the various *Frobenioids* considered in [IUTchI], §3, §4, §5, §6. In particular, we shall discuss how the various **multiradial** formulations developed in §1 and the theory of **conjugate synchronization** developed in §2 may be applied in the context of the “**tempered Gaussian Frobenioids**” that arise from the Hodge-Arakelov-theoretic evaluation of the *étale theta function on  $l$ -torsion points*.

In the present §3, we shall continue to use the notation of §2. In particular, our discussion concerns the *local portion* at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  of the various mathematical objects considered in [IUTchI], §3, §4, §5, §6.

**Proposition 3.1. (Mono-theta-theoretic Theta Monoids)** *Let*

$$\mathbb{M}_*^\Theta = \{ \dots \rightarrow \mathbb{M}_M^\Theta, \rightarrow \mathbb{M}_M^\Theta \rightarrow \dots \}$$

*be a projective system of mono-theta environments [cf. Proposition 1.5, Corollary 2.8] such that  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta) \cong \Pi_{\underline{v}}$ . In the following, to simplify the notation, we shall denote a “ $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ ” in parenthesis by means of the abbreviated notation “ $\mathbb{M}_*^\Theta$ ”.*

(i) **(Split Theta Monoids)** *By applying the constructions of Proposition 1.5, (iii); Corollary 2.8, (i) [cf. also Corollary 1.12, (d)], one obtains a **functorial algorithm***

$$\begin{aligned} \mathbb{M}_*^\Theta &\mapsto \left\{ M_{\text{TM}}^\times(\mathbb{M}_*^\Theta), \theta_{\text{env}}^\iota(\mathbb{M}_*^\Theta), \infty_{\text{env}}^\iota(\mathbb{M}_*^\Theta), \right. \\ &\quad \left. M_{\text{TM}}^\times \cdot \infty_{\text{env}}^\iota(\mathbb{M}_*^\Theta) \subseteq \lim_J H^1(\Pi_{\check{Y}}(\mathbb{M}_*^\Theta)|_J, \Pi_{\mu}(\mathbb{M}_*^\Theta)) \right\}_\iota \end{aligned}$$

— where  $J$  ranges over the finite index open subgroups of  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ , and  $\iota$  ranges over the inversion automorphisms of Proposition 2.2, (i) — for constructing various subsets of the direct limit of cohomology modules in the above display; this collection of subsets is equipped with a natural **conjugation action** by  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ . In particular, one obtains a **functorial algorithm** for constructing the data

$$\begin{aligned} \Psi_{\text{env}}(\mathbb{M}_*^\Theta) &\stackrel{\text{def}}{=} \left\{ \Psi_{\text{env}}^\iota(\mathbb{M}_*^\Theta) = M_{\text{TM}}^\times(\mathbb{M}_*^\Theta) \cdot \theta_{\text{env}}^\iota(\mathbb{M}_*^\Theta)^{\mathbb{N}} \right\}_\iota; \\ \infty \Psi_{\text{env}}(\mathbb{M}_*^\Theta) &\stackrel{\text{def}}{=} \left\{ \infty \Psi_{\text{env}}^\iota(\mathbb{M}_*^\Theta) = M_{\text{TM}}^\times(\mathbb{M}_*^\Theta) \cdot \infty_{\text{env}}^\iota(\mathbb{M}_*^\Theta)^{\mathbb{N}} \right\}_\iota \end{aligned}$$

consisting of the **submonoids**  $\{\Psi_{\text{env}}^\iota(\mathbb{M}_*^\Theta)\}_\iota$ ,  $\{\infty \Psi_{\text{env}}^\iota(\mathbb{M}_*^\Theta)\}_\iota$  [of the direct limit of cohomology modules in the first display of the present (i)] generated, respectively, by the subsets “ $M_{\text{TM}}^\times \cdot \theta_{\text{env}}^\iota(\mathbb{M}_*^\Theta)$ ”, “ $M_{\text{TM}}^\times \cdot \infty_{\text{env}}^\iota(\mathbb{M}_*^\Theta)$ ”, as well as a **functorial algorithm** for constructing the **splittings** up to torsion determined by the subsets “ $M_{\text{TM}}^\times(\mathbb{M}_*^\Theta)$ ”, “ $\theta_{\text{env}}^\iota(\mathbb{M}_*^\Theta)$ ”, “ $\infty_{\text{env}}^\iota(\mathbb{M}_*^\Theta)$ ” [cf. Corollary 2.8, (iii)]. We shall refer to each  $\Psi_{\text{env}}^\iota(\mathbb{M}_*^\Theta)$ ,  $\infty \Psi_{\text{env}}^\iota(\mathbb{M}_*^\Theta)$  as a **theta monoid**.

<!-- page 88 -->
**(ii) (Constant Monoids)** *By applying the cyclotomic rigidity isomorphisms of Corollaries 2.8, (i); 2.9, and considering the inverse image of  $\mathbb{Z} \subseteq \widehat{\mathbb{Z}}$  via the surjection of Remark 1.11.5, (i), applied to  $G_{\underline{v}}(\mathbb{M}_*^{\Theta}) (= G_{\underline{v}}(\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta})))$  [cf. the notation of Corollary 2.5, (i)], one obtains a **functorial algorithm***

$$\mathbb{M}_*^{\Theta} \mapsto \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta}) \stackrel{\text{def}}{=} M_{\text{TM}}(\mathbb{M}_*^{\Theta}) \subseteq \varinjlim_J H^1(\Pi_{\dot{Y}}(\mathbb{M}_*^{\Theta})|_J, \Pi_{\mu}(\mathbb{M}_*^{\Theta}))$$

[where  $J$  is as in (i)] for constructing a “monoid of constants” — i.e., which is naturally isomorphic to  $\mathcal{O}_{F_{\underline{v}}}^{\geq}$  [cf. Example 1.8, (ii)] — equipped with a natural conjugation action by  $\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta})$ . We shall refer to  $\Psi_{\text{cns}}(\mathbb{M}_*^{\Theta})$  as a **constant monoid**.

*Proof.* Assertions (i) and (ii) follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

Before proceeding, we pause to review the theory of *tempered Frobenioids* discussed in [IUTchI], Example 3.2.

**Example 3.2. Theta Monoids Constructed from Tempered Frobenioids.** In the situation of [IUTchI], Example 3.2:

(i) Recall the *tempered Frobenioid*  $\underline{\mathcal{F}}_{\underline{v}}$  of [IUTchI], Example 3.2, (i), (ii), (v) [cf. also [IUTchI], Remark 3.2.3, (i), (ii)]. Then, in the notation of *loc. cit.*, the choice of a *Frobenioid-theoretic theta function*

$$\underline{\Theta}_{\underline{v}} \in \mathcal{O}^\times(\mathbb{T}_{\dot{Y}}^{\dot{+}})$$

— i.e., among the  $\mu_{2l}(\mathbb{T}_{\dot{Y}}^{\dot{+}})$ -*multiples* of the  $\text{Aut}_{\mathcal{D}_{\underline{v}}}(\dot{Y}_{\underline{v}})$ -*conjugates* of  $\underline{\Theta}_{\underline{v}}$  — determines a *monoid*  $\mathcal{O}_{\mathcal{C}_{\Theta}}^{\geq}(-)$  on  $\mathcal{D}_{\underline{v}}^{\Theta}$ . Now suppose, for simplicity, that the topological group  $\Pi_{\underline{v}}$  arises from a *basepoint*, i.e., more concretely, from a “*universal covering pro-object*”  $A_{\infty}^{\Theta}$  of  $\mathcal{D}_{\underline{v}}$  [i.e., a pro-object determined by a cofinal projective system of Galois objects of  $\mathcal{D}_{\underline{v}}$ ]. Then by evaluating  $\mathcal{O}_{\mathcal{C}_{\Theta}}^{\geq}(-)$  on [the “universal covering pro-object” of  $\mathcal{D}_{\underline{v}}^{\Theta}$  determined by]  $A_{\infty}^{\Theta}$ , we obtain *submonoids* [in the usual sense]

$$\begin{aligned} \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \text{id}} & \stackrel{\text{def}}{=} \mathcal{O}_{\mathcal{C}_{\Theta}}^{\geq}(A_{\infty}^{\Theta}) = \mathcal{O}_{\mathcal{C}_{\Theta}}^{\times}(A_{\infty}^{\Theta}) \cdot \underline{\Theta}_{\underline{v}}^{\mathbb{N}}|_{A_{\infty}^{\Theta}} \\ & \subseteq \infty \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \text{id}} \stackrel{\text{def}}{=} \mathcal{O}_{\mathcal{C}_{\Theta}}^{\times}(A_{\infty}^{\Theta}) \cdot \underline{\Theta}_{\underline{v}}^{\mathbb{Q} \geq 0}|_{A_{\infty}^{\Theta}} \subseteq \mathcal{O}^\times(\mathbb{T}_{A_{\infty}^{\Theta}}^{\dot{+}}) \end{aligned}$$

— where the superscript “ $\mathbb{Q} \geq 0$ ” denotes the set of elements for which some [positive integer] *power* is equal to a [positive integer] power of  $\underline{\Theta}_{\underline{v}}|_{A_{\infty}^{\Theta}}$ . In a similar vein, by considering [cf. [IUTchI], Remark 3.2.3, (i)] the various *conjugates*  $\underline{\Theta}_{\underline{v}}^{\alpha}$  of  $\underline{\Theta}_{\underline{v}}$ , for  $\alpha \in \text{Aut}_{\mathcal{D}_{\underline{v}}}(\dot{Y}_{\underline{v}})$ , we also obtain submonoids  $\Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \alpha} \subseteq \infty \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \alpha} \subseteq \mathcal{O}^\times(\mathbb{T}_{A_{\infty}^{\Theta}}^{\dot{+}})$ .

<!-- page 89 -->
Moreover, one has a *natural surjection*  $\Pi_{\underline{v}} \rightarrow \mathrm{Aut}_{\mathcal{D}_{\underline{v}}}(\check{\underline{Y}}_{\underline{v}})$ , as well as a *natural conjugation action* of  $\Pi_{\underline{v}}$  on the *collections of submonoids*

$$\Psi_{\mathcal{F}_{\underline{v}}^{\Theta}} \stackrel{\text{def}}{=} \left\{ \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \alpha} \right\}_{\alpha \in \Pi_{\underline{v}}}; \quad \infty \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}} \stackrel{\text{def}}{=} \left\{ \infty \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \alpha} \right\}_{\alpha \in \Pi_{\underline{v}}}$$

— i.e., where, by abuse of notation, we think of the subscripted “ $\alpha$ ’s” as denoting the image of “ $\alpha$ ” via the surjection  $\Pi_{\underline{v}} \rightarrow \mathrm{Aut}_{\mathcal{D}_{\underline{v}}}(\check{\underline{Y}}_{\underline{v}})$ . Also, we recall from *loc. cit.* that  $\underline{\Theta}_{\underline{v}}^{\mathbb{Q} \geq 0} |_{A_{\Theta}}$  determines *characteristic splittings*, up to torsion, of the monoids  $\Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \alpha}$  [cf. the “ $\tau_{\underline{v}}^{\Theta}$ ” of [IUTchI], Example 3.2, (v)],  $\infty \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \alpha}$  which are *compatible* with the action of  $\Pi_{\underline{v}}$ . Finally, we recall that the **collection of data**

$$\Pi_{\underline{v}} \curvearrowright \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}} = \left\{ \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \alpha} \right\}_{\alpha \in \Pi_{\underline{v}}}, \quad \infty \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}} = \left\{ \infty \Psi_{\mathcal{F}_{\underline{v}}^{\Theta}, \alpha} \right\}_{\alpha \in \Pi_{\underline{v}}}$$

— i.e., consisting of two collections of submonoids of the group of units [namely,  $\mathcal{O}^{\times}(\mathbb{T}_{A_{\Theta}}^{\div})$ ] associated to the birationalization of a certain characteristic pro-object of  $\underline{\mathcal{F}}_{\underline{v}}$ , equipped with the conjugation action by an automorphism group of a certain characteristic pro-object of  $\mathcal{D}_{\underline{v}}$  — as well as the **characteristic splittings**, up to torsion, just discussed, may be **reconstructed category-theoretically** from  $\underline{\mathcal{F}}_{\underline{v}}$  [cf. [IUTchI], Example 3.2, (vi), (e)], up to an indeterminacy arising from the **inner automorphisms** of  $\Pi_{\underline{v}}$ .

(ii) In a similar, but somewhat simpler, vein, the Frobenioid structure on the subcategory  $\mathcal{C}_{\underline{v}} \subseteq \underline{\mathcal{F}}_{\underline{v}}$  — i.e., the “*base-field-theoretic hull*” of the tempered Frobenioid  $\underline{\mathcal{F}}_{\underline{v}}$  [cf. [IUTchI], Example 3.2, (iii)] — determines, via the general theory of Frobenioids [cf. [FrdI], Proposition 2.2], a *monoid*  $\mathcal{O}_{\mathcal{C}_{\underline{v}}}^{\triangleright}(-)$  on  $\mathcal{D}_{\underline{v}}$ . Then by evaluating  $\mathcal{O}_{\mathcal{C}_{\underline{v}}}^{\triangleright}(-)$  on  $A_{\Theta}^{\Theta}$ , we obtain a *monoid* [in the usual sense]

$$\Psi_{\mathcal{C}_{\underline{v}}} \stackrel{\text{def}}{=} \mathcal{O}_{\mathcal{C}_{\underline{v}}}^{\triangleright}(A_{\Theta}^{\Theta})$$

which is equipped with a *natural action* by  $\Pi_{\underline{v}}$ . Finally, we recall that the **collection of data**

$$\Pi_{\underline{v}} \curvearrowright \Psi_{\mathcal{C}_{\underline{v}}}$$

— i.e., consisting of a submonoid of the group of units [namely,  $\mathcal{O}^{\times}(\mathbb{T}_{A_{\Theta}}^{\div})$ ] associated to the birationalization of a certain characteristic pro-object of  $\underline{\mathcal{F}}_{\underline{v}}$ , equipped with the conjugation action by an automorphism group of a certain characteristic pro-object of  $\mathcal{D}_{\underline{v}}$  — may be **reconstructed category-theoretically** from  $\underline{\mathcal{F}}_{\underline{v}}$  [cf. [IUTchI], Example 3.2, (iii); [IUTchI], Example 3.2, (vi), (d); [FrdI], Theorem 3.4, (iv); [FrdII], Theorem 1.2, (i); [FrdII], Example 1.3, (i)], up to an indeterminacy arising from the **inner automorphisms** of  $\Pi_{\underline{v}}$ .

**Proposition 3.3. (Frobenioid-theoretic Theta Monoids)** *Suppose, in the situation of Proposition 3.1, that  $\mathbb{M}_*^{\Theta}$  arises [cf. Proposition 1.2, (ii)] from a **tempered Frobenioid**  $^{\dagger} \underline{\mathcal{F}}_{\underline{v}}$  — i.e.,*

$$\mathbb{M}_*^{\Theta} = \mathbb{M}_*^{\Theta}(\overset{\dagger} \underline{\mathcal{F}}_{\underline{v}})$$

<!-- page 90 -->
— that appears in a  $\Theta$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^\Theta = (\{{}^\dagger\underline{\mathcal{F}}_w\}_{w \in \mathbb{V}}, {}^\dagger\mathfrak{F}_{\text{mod}}^!)$  [cf. [IUTchI], Definition 3.6] — cf., for instance, the Frobenioid “ $\underline{\mathcal{F}}_v$ ” of [IUTchI], Example 3.2, (i). Observe that by applying the category-theoretic constructions of Example 3.2, (i), (ii), to  ${}^\dagger\underline{\mathcal{F}}_v$ , one obtains data

$$\begin{aligned} \Pi_{\underline{X}}(\mathbb{M}_*^\Theta) & \curvearrowright \Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta = \left\{ \Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta, \alpha \right\}_{\alpha \in \Pi_{\underline{X}}(\mathbb{M}_*^\Theta)}, \quad \infty\Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta = \left\{ \infty\Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta, \alpha \right\}_{\alpha \in \Pi_{\underline{X}}(\mathbb{M}_*^\Theta)}; \\ \Pi_{\underline{X}}(\mathbb{M}_*^\Theta) & \curvearrowright \Psi_+^{\dagger}\mathcal{C}_{\underline{v}} \end{aligned}$$

as well as splittings, up to torsion, of each of the monoids  $\Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta, \alpha, \infty\Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta, \alpha$ .

(i) (**Split Theta Monoids**) By forming **Kummer classes** relative to the Frobenioid structure of  ${}^\dagger\underline{\mathcal{F}}_v$  — i.e., in essence, by considering the Galois cohomology classes that arise when one extracts  $N$ -th roots of unity for  $N \in \mathbb{N}_{\geq 1}$  [cf. [FrdII], Definition 2.1, (ii); [IUTchI], Remark 3.2.3, (ii); the discussion of [EtTh], §5] — and applying the description given in Proposition 1.3, (i), of the **exterior cyclotome** of a mono-theta environment that arises from a tempered Frobenioid, one obtains, for a suitable **bijection** of  $l \cdot \underline{\mathbb{Z}}$ -torsors between [Gal( $\dot{Y}_v/\underline{Y}_v$ )-orbits of] “ $\iota$ ” as in Proposition 2.2, (i), and images of “ $\alpha$ ” via the natural surjection  $\Pi_{\underline{v}} \rightarrow l \cdot \underline{\mathbb{Z}}$ , collections of **isomorphisms of monoids**

$$\Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta, \alpha \xrightarrow{\sim} \Psi_{\text{env}}^l(\mathbb{M}_*^\Theta); \quad \infty\Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta, \alpha \xrightarrow{\sim} \infty\Psi_{\text{env}}^l(\mathbb{M}_*^\Theta)$$

— each of which is **well-defined** up to composition with an inner automorphism [cf. the discussion of Example 3.2, (i)] and **compatible** with both the respective **conjugation actions** by  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$  and the **splittings** up to torsion on the monoids under consideration. We shall denote these collections of isomorphisms by means of the notation

$$\Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta \xrightarrow{\sim} \Psi_{\text{env}}(\mathbb{M}_*^\Theta); \quad \infty\Psi_+^{\dagger}\mathcal{F}_{\underline{v}}^\Theta \xrightarrow{\sim} \infty\Psi_{\text{env}}(\mathbb{M}_*^\Theta)$$

[cf. the notation of Proposition 3.1, (i); Example 3.2, (i)].

(ii) (**Constant Monoids**) By forming **Kummer classes** relative to the Frobenioid structure of  ${}^\dagger\underline{\mathcal{F}}_v$  — i.e., in essence, by considering the Galois cohomology classes that arise when one extracts  $N$ -th roots of unity for  $N \in \mathbb{N}_{\geq 1}$  [cf. [FrdII], Definition 2.1, (ii); [IUTchI], Remark 3.2.3, (ii); [FrdII], Theorem 2.4] — and applying the description given in Proposition 1.3, (i), of the **exterior cyclotome** of a mono-theta environment that arises from a tempered Frobenioid, one obtains an **isomorphism of monoids**

$$\Psi_+^{\dagger}\mathcal{C}_{\underline{v}} \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)$$

— which is **well-defined** up to composition with an inner automorphism [cf. the discussion of Example 3.2, (ii)] and **compatible** with the respective **conjugation actions** by  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ .

*Proof.* Assertions (i) and (ii) follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

<!-- page 91 -->
**Proposition 3.4. (Group-theoretic Theta Monoids)** *Let  ${}^{\dagger}\underline{\mathcal{F}}_v$  be a tempered Frobenioid as in Proposition 3.3. Consider the full poly-isomorphism*

$$\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}) \xrightarrow{\sim} \mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)$$

— where  $\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})$  is the projective system of mono-theta environments arising from the algorithm of Proposition 1.2, (i) [cf. also Proposition 1.5, (i)] — of **projective systems of mono-theta environments**.

(i) **(Multiradiality of Split Theta Monoids)** *Each isomorphism of projective systems of mono-theta environments  $\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}) \xrightarrow{\sim} \mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)$  induces compatible [in the evident sense] collections of isomorphisms*

$$\begin{array}{ccccccc} \Pi_{\underline{v}} \xrightarrow{\sim} \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) & \xrightarrow{\sim} & \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)) & = & \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)) \\ & \nearrow & & & \nearrow \\ \infty \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) & \xrightarrow{\sim} & \infty \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)) & \xrightarrow{\sim} & \infty \Psi_{\dagger}\mathcal{F}_{\underline{v}}^{\Theta}; \\ & \cup & & & \cup \\ \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) & \xrightarrow{\sim} & \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)) & \xrightarrow{\sim} & \Psi_{\dagger}\mathcal{F}_{\underline{v}}^{\Theta} \end{array}$$

and

$$\begin{array}{ccccccc} G_{\underline{v}} \xrightarrow{\sim} G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) & \xrightarrow{\sim} & G_{\underline{v}}(\mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)) & = & G_{\underline{v}}(\mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)) \\ & \nearrow & & & \nearrow \\ \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}))^{\times} & \xrightarrow{\sim} & \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v))^{\times} & \xrightarrow{\sim} & (\Psi_{\dagger}\mathcal{F}_{\underline{v}}^{\Theta})^{\times} \end{array}$$

— where the upper horizontal isomorphisms in each diagram are isomorphisms of topological groups; the lower/middle horizontal isomorphisms in each diagram are isomorphisms of [ind-topological] monoids; the lower/middle horizontal isomorphisms in the first diagram are compatible with the respective **splittings** up to torsion; the left-hand square in each diagram arises from the **functoriality** of the algorithms involved, relative to isomorphisms of projective systems of mono-theta environments; the right-hand square in each diagram arises from the **inverses** of the isomorphisms of the second display of Proposition 3.3, (i); the superscript “ $\times$ ” denotes the submonoid of units; the notation “ $G_{\underline{v}}(-)$ ” is as in Proposition 3.1, (ii). Finally, if we write  $(\Psi_{\dagger}\mathcal{F}_{\underline{v}}^{\Theta})^{\times}\mu$  for the ind-topological monoid obtained by forming the quotient of  $(\Psi_{\dagger}\mathcal{F}_{\underline{v}}^{\Theta})^{\times}$  by its torsion subgroup, then the **functorial algorithms**

$$\Pi_{\underline{v}} \mapsto \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})); \quad \Pi_{\underline{v}} \mapsto \infty \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}))$$

— where we think of  $\Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}))$ ,  $\infty \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}))$  as being equipped with their natural  $\Pi_{\underline{v}}$ -actions and splittings up to torsion [cf. Proposition 3.1, (i)] — obtained by composing the algorithms of Propositions 1.2, (i); 3.1, (i), are **compatible**, relative to the above displayed diagrams, with **arbitrary automorphisms** of [the underlying pair, consisting of an ind-topological monoid equipped with the action of a topological group, determined by] the pair

$$G_{\underline{v}}(\mathbb{M}_*^{\Theta}({}^{\dagger}\underline{\mathcal{F}}_v)) \curvearrowright (\Psi_{\dagger}\mathcal{F}_{\underline{v}}^{\Theta})^{\times\mu}$$

<!-- page 92 -->
which arise as Ism-multiples of automorphisms induced by automorphisms of [the underlying pair, consisting of an ind-topological monoid equipped with the action of a topological group, determined by] the pair  $G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) \curvearrowright (\Psi_{\dagger \mathcal{F}_{\underline{v}}^{\Theta}})^{\times}$  [cf. Example 1.8, (iv); Remark 1.8.1; Remark 1.11.1, (i), (b)] — in the sense that the natural functor “ $\Psi_{\mathcal{R}}$ ” of Corollary 1.12, (iii), is **multiradially defined**.

(ii) **(Uniradiality of Constant Monoids)** *Each isomorphism of projective systems of mono-theta environments  $\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}) \xrightarrow{\sim} \mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})$  induces compatible collections of isomorphisms*

$$\begin{array}{ccccccc} \Pi_{\underline{v}} & \xrightarrow{\sim} & \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) & \xrightarrow{\sim} & \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) & = & \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) \\ & & & & & & \\ & & & & & & \\ & & & & & & \\ & & & & & & \\ & & & & & & \\ & & & & &<|34|>| \end{array}$$
 $\Psi_{\text{cns}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) \xrightarrow{\sim} \Psi_{\dagger \mathcal{C}_{\underline{v}}}$ 

and

$$\begin{array}{ccccccc} G_{\underline{v}} & \xrightarrow{\sim} & G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) & \xrightarrow{\sim} & G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) & = & G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) \\ & & & & & & \\ & & & & & & \\ & & & & & & \\ & & & & &| \end{array}$$
 $\Psi_{\text{cns}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}))^{\times} \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}}))^{\times} \xrightarrow{\sim} (\Psi_{\dagger \mathcal{C}_{\underline{v}}})^{\times}$ 

— where the upper horizontal isomorphisms in each diagram are isomorphisms of topological groups; the lower horizontal isomorphisms in each diagram are isomorphisms of [ind-topological] monoids; the second diagram may be **naturally identified** with the second displayed commutative diagram of (i); the left-hand square in each diagram arises from the **functoriality** of the algorithms involved, relative to isomorphisms of projective systems of mono-theta environments; the right-hand square in each diagram arises from the **inverse** of the displayed isomorphism of Proposition 3.3, (ii); the superscript “ $\times$ ” denotes the submonoid of units; the notation “ $G_{\underline{v}}(-)$ ” is as in Proposition 3.1, (ii). Finally, if we write  $(\Psi_{\dagger \mathcal{C}_{\underline{v}}})^{\times \mu}$  for the ind-topological monoid obtained by forming the quotient of  $(\Psi_{\dagger \mathcal{C}_{\underline{v}}})^{\times}$  by its torsion subgroup, then the **functorial algorithm**

$$\Pi_{\underline{v}} \mapsto \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}))$$

— where we think of  $\Psi_{\text{cns}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}))$  as being equipped with its natural  $\Pi_{\underline{v}}$ -action [cf. Proposition 3.1, (ii)] — obtained by composing the algorithms of Proposition 1.2, (i); 3.1, (ii), depends on the **cyclotomic rigidity isomorphism** of Corollary 1.11, (b) [cf. Remark 1.11.5, (ii); the use of the surjection of Remark 1.11.5, (i), in the algorithm of Proposition 3.1, (ii)], hence **fails to be compatible**, relative to the above displayed diagrams, with **automorphisms** of [the underlying pair, consisting of an ind-topological monoid equipped with the action of a topological group, determined by] the pair

$$G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) \curvearrowright (\Psi_{\dagger \mathcal{C}_{\underline{v}}})^{\times \mu}$$

which arise from automorphisms of [the underlying pair, consisting of an ind-topological monoid equipped with the action of a topological group, determined by]

<!-- page 93 -->
the pair  $G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) \curvearrowright (\Psi_{\dagger \underline{\mathcal{F}}_{\underline{v}}})^{\times}$  [cf. Remarks 1.11.1, (i), (b); 1.8.1] — in the sense that this algorithm, as given, only admits a **uniradial** formulation [cf. Remarks 1.11.3, (iv); 1.11.5, (ii)].

*Proof.* Assertions (i) and (ii) follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

### Remark 3.4.1.

(i) Note that the pairs

$$“G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) \curvearrowright (\Psi_{\dagger \underline{\mathcal{F}}_{\underline{v}}}^)^{\times \mu}” \text{ and } “G_{\underline{v}}(\mathbb{M}_*^{\Theta}(\dagger \underline{\mathcal{F}}_{\underline{v}})) \curvearrowright (\Psi_{\dagger \underline{\mathcal{F}}_{\underline{v}}})^{\times \mu}”$$

that appear in Proposition 3.4, (i), (ii), correspond to the pair “ $G \curvearrowright \mathcal{O}^{\times \mu}(G)$ ” that appears in the discussion of Remark 1.11.3, (ii) — i.e., the data that arises by replacing the “ $\mathcal{O}^{\times}$ ” that appears in the  $\Theta$ -link of [IUTchI], Corollary 3.7, (iii), by “ $\mathcal{O}^{\times \mu}$ ”. That is to say, from the point of view of the present series of papers, the *significance* of Proposition 3.4 lies in the point of view that

the **multiradiality** (respectively, **uniradiality**) asserted in Proposition 3.4, (i) (respectively, (ii)), may be thought of as a statement of the **compatibility** (respectively, **incompatibility**) of the algorithm in question with the “ $\mathcal{O}^{\times \mu}$ -version” of the  $\Theta$ -link of [IUTchI], Corollary 3.7, (iii).

(ii) One important consequence of the theory to be developed in [IUTchIII] [cf. Remark 2.9.1, (iii)] is the result that,

by applying the theory of *log-shells* [cf. [AbsTopIII]], one may construct certain algorithms related to the algorithm of Proposition 3.4, (ii), that [yield functors which] are *manifestly* **multiradially defined**

— albeit at the cost of allowing for certain [relatively mild!] **indeterminacies**.

The following two corollaries will play a fundamental role in the present series of papers.

**Corollary 3.5. (Mono-theta-theoretic Gaussian Monoids)** *Let  $\mathbb{M}_*^{\Theta}$  be as in Proposition 3.1 [cf. also Corollary 2.8, in the case where  $\gamma = 1$ ; Remark 3.5.1 below]. For  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}))$ , we shall denote copies labeled by  $t$  of various objects functorially constructed from  $\mathbb{M}_*^{\Theta}$  by means of a **subscript** “ $t$ ”. Also, we shall write*

$$\begin{aligned} \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}) &\subseteq \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}) \subseteq \Pi_C(\mathbb{M}_*^{\Theta}) \\ \Delta_{\underline{X}}(\mathbb{M}_*^{\Theta}) &\subseteq \Delta_{\underline{X}}(\mathbb{M}_*^{\Theta}) \subseteq \Delta_C(\mathbb{M}_*^{\Theta}) \end{aligned}$$

for the inclusions — which may be functorially constructed from  $\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta})$  — corresponding to the inclusions  $\Pi_{\underline{v}} \subseteq \Pi_{\underline{v}}^{\pm} \subseteq \Pi_{\underline{v}}^{\text{cor}}$ ,  $\Delta_{\underline{v}} \subseteq \Delta_{\underline{v}}^{\pm} \subseteq \Delta_{\underline{v}}^{\text{cor}}$  of Definition 2.3, (i).

<!-- page 94 -->
(i) **(Labels,  $\mathbb{F}_l^{\times\pm}$ -Symmetries, and Conjugate Synchronization)** If we think of the **cuspidal inertia groups**  $\subseteq \Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$  corresponding to  $t$  as subgroups of cuspidal inertia groups of  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$  [cf. Remark 2.3.1], then the  $\Delta_{\underline{X}}(\mathbb{M}_*^\Theta)$ -outer action of  $\mathbb{F}_l^{\times\pm} \cong \Delta_C(\mathbb{M}_*^\Theta)/\Delta_{\underline{X}}(\mathbb{M}_*^\Theta)$  on  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$  [cf. Corollary 2.4, (iii); Remark 1.1.1, (iv), or, alternatively, when applicable, Proposition 1.3, (ii), (iii)] induces **isomorphisms** between the pairs

$$G_{\underline{v}}(\mathbb{M}_{*\blacktriangleleft}^\Theta)_t \curvearrowright \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_t$$

— consisting of a **labeled** ind-topological monoid equipped with the action of a **labeled** topological group [cf. Proposition 3.1, (ii)] — for **distinct**  $t \in \text{LabCusp}^\pm(\Pi_{\underline{X}}(\mathbb{M}_*^\Theta))$ . We shall refer to these isomorphisms as  $[\mathbb{F}_l^{\times\pm}\text{-symmetrizing isomorphisms}]$  [cf. Remark 3.5.2 below]. We shall denote by means of a subscript “ $|t| \in |\mathbb{F}_l|$ ” the result of identifying copies labeled by  $t$ ,  $-t$  via a suitable symmetrizing isomorphism. We shall denote by means of a subscript “ $\langle |\mathbb{F}_l| \rangle$ ” (respectively, “ $\langle \mathbb{F}_l^* \rangle$ ”) the **diagonal embedding**, determined by suitable symmetrizing isomorphisms, inside the direct product of copies labeled by  $|t| \in |\mathbb{F}_l|$  (respectively,  $|t| \in \mathbb{F}_l^*$ ). In particular, by **restricting** the monoid  $\Psi_{\text{cns}}(\mathbb{M}_*^\Theta)$  of Proposition 3.1, (ii), via the restriction operations [i.e., to “ $\Pi_{\mathbb{M}_{*\blacktriangleleft}^\Theta}$ ” and “ $D_{t,\mu_-}^\delta$ ”] described in detail in Corollary 2.8, (i), (ii), one obtains a collection of **compatible morphisms**

$$\begin{array}{cccc} \left( \Pi_{\underline{X}}(\mathbb{M}_*^\Theta) \leftrightarrow \right) & \Pi_{\underline{v}\blacktriangleleft}(\mathbb{M}_{*\blacktriangleleft}^\Theta) & \rightarrow & G_{\underline{v}}(\mathbb{M}_{*\blacktriangleleft}^\Theta)_{\langle |\mathbb{F}_l| \rangle} \\ & \curvearrowright & & \curvearrowright \\ & & & \Psi_{\text{cns}}(\mathbb{M}_*^\Theta) \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_{\langle |\mathbb{F}_l| \rangle} \end{array}$$

— where the notation “ $\curvearrowright$ ” denotes the natural actions; the bottom horizontal arrow is an isomorphism of monoids — which are **compatible** with the various **symmetrizing isomorphisms** and **well-defined up to composition** with an inner **automorphism** of  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$  [i.e., up to composition with the conjugation action by  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$  on the pair  $\Pi_{\underline{v}\blacktriangleleft}(\mathbb{M}_{*\blacktriangleleft}^\Theta) \curvearrowright \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)$ ]. Put another way, this inner automorphism indeterminacy — which, **a priori**, depends on the index  $|t|$  — is, in fact, **independent** of  $|t| \in |\mathbb{F}_l|$ .

(ii) **(Gaussian Monoids)** We shall refer to an element of the set

$$\theta_{\text{env}}^{\mathbb{F}_l^*}(\mathbb{M}_{*\blacktriangleleft}^\Theta) \stackrel{\text{def}}{=} \prod_{|t| \in \mathbb{F}_l^*} \theta_{\text{env}}^{|t|}(\mathbb{M}_{*\blacktriangleleft}^\Theta) \subseteq \prod_{|t| \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_{|t|}$$

[cf. the notation of Corollary 2.8, (i), (ii)] — which is of **cardinality**  $(2l)^{l^*}$  — as a **value-profile**. Then by applying [the various objects constructed from] the **symmetrizing isomorphisms** of (i), together with the functorial algorithm [for restricting elements of  $\theta_{\text{env}}^\ell(\mathbb{M}_*^\Theta)$ ,  $\infty\theta_{\text{env}}^\ell(\mathbb{M}_*^\Theta)$ ] of Corollary 2.8, (i), (ii), one obtains a **functorial algorithm** for constructing two collections of **submonoids**

$$\begin{aligned} \mathbb{M}_*^\Theta & \mapsto \\ \Psi_{\text{gau}}(\mathbb{M}_*^\Theta) & \stackrel{\text{def}}{=} \left\{ \Psi_\xi(\mathbb{M}_*^\Theta) \stackrel{\text{def}}{=} \Psi_{\text{cns}}^\times(\mathbb{M}_*^\Theta)_{\langle \mathbb{F}_l^* \rangle} \cdot \xi^{\mathbb{N}} \subseteq \prod_{|t| \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_{|t|} \right\}_\xi, \\ \infty\Psi_{\text{gau}}(\mathbb{M}_*^\Theta) & \stackrel{\text{def}}{=} \left\{ \infty\Psi_\xi(\mathbb{M}_*^\Theta) \stackrel{\text{def}}{=} \Psi_{\text{cns}}^\times(\mathbb{M}_*^\Theta)_{\langle \mathbb{F}_l^* \rangle} \cdot \xi^{\mathbb{Q} \geq 0} \subseteq \prod_{|t| \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_{|t|} \right\}_\xi \end{aligned}$$

<!-- page 95 -->
— where the superscript “ $\times$ ” denotes the submonoid of units;  $\xi$  ranges over the **value-profiles**; “ $\xi^{\mathbb{Q} \geq 0}$ ” denotes the submonoid generated by the  $N$ -th roots [for  $N \in \mathbb{N}_{\geq 1}$ ] of  $\xi$  [which are **uniquely determined**, up to multiplication by an element of the  $N$ -torsion subgroup of  $\Psi_{\text{cns}}^{(\times)}(\mathbb{M}_*^{\Theta})_{\langle \mathbb{F}_l^* \rangle}!$ ] that arise by restricting elements of  $\infty\theta_{\text{env}}^l(\mathbb{M}_*^{\Theta})$ ; each  $\Psi_{\xi}(\mathbb{M}_*^{\Theta})$  is equipped with a **natural action** by  $G_{\underline{v}}(\mathbb{M}_{*\blacktriangleleft}^{\Theta})_{\langle \mathbb{F}_l^* \rangle}$ . We shall refer to each  $\Psi_{\xi}(\mathbb{M}_*^{\Theta})$  or  $\infty\Psi_{\xi}(\mathbb{M}_*^{\Theta})$  as a **Gaussian monoid**. Here, the submonoid  $\Psi_{2l\cdot\xi}(\mathbb{M}_*^{\Theta}) \subseteq \Psi_{\xi}(\mathbb{M}_*^{\Theta})$  generated by  $\Psi_{\text{cns}}^{(\times)}(\mathbb{M}_*^{\Theta})_{\langle \mathbb{F}_l^* \rangle}$  and  $\xi^{2l\cdot\mathbb{N}}$  is **independent** of the value-profiles  $\xi$ . Finally, the **restriction** operations described in detail in Corollary 2.8, (i), (ii), determine a collection of **compatible** [in the evident sense] **morphisms** [cf. Remark 3.6.1 below]

$$\begin{array}{ccccc}
 \left( \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}) \leftrightarrow \right) & \Pi_{\underline{v}\blacktriangleleft}(\mathbb{M}_{*\blacktriangleleft}^{\Theta}) & \leftarrow --& \{G_{\underline{v}}(\mathbb{M}_{*\blacktriangleleft}^{\Theta})|_t\}|_{|t| \in \mathbb{F}_l^*} & & \\
 & & & & \uparrow \quad \quad \quad \uparrow \\
 & \infty\Psi_{\text{env}}^l(\mathbb{M}_*^{\Theta}) & \rightarrow & \infty\Psi_{\xi}(\mathbb{M}_*^{\Theta}) & \\
 & \cup & & \cup & \\
 & \Psi_{\text{env}}^l(\mathbb{M}_*^{\Theta}) & \rightarrow & \Psi_{\xi}(\mathbb{M}_*^{\Theta}) &
 \end{array}$$

— where the “ $\leftarrow --&$ ” in the first line denotes the **compatibility** of the action [denoted by the second “ $\uparrow$ ” in the second line] of  $G_{\underline{v}}(\mathbb{M}_{*\blacktriangleleft}^{\Theta})|_t$  on the factor labeled “ $|t|$ ” of the direct product containing  $\infty\Psi_{\xi}(\mathbb{M}_*^{\Theta})$  [cf. the definition of  $\infty\Psi_{\xi}(\mathbb{M}_*^{\Theta})$ ] with the **inclusions**  $G_{\underline{v}}(\mathbb{M}_*^{\Theta}) \hookrightarrow \Pi_{\underline{v}\blacktriangleleft}(\mathbb{M}_{*\blacktriangleleft}^{\Theta})$  determined by the various choices of the “ $D_{t,\mu_-}^{\delta}$ ” [cf. Corollary 2.8, (i), (ii)] that gave rise to the value-profiles  $\xi$ ; the first “ $\uparrow$ ” in the second line denotes the natural action; the lower/middle horizontal arrows are isomorphisms of monoids — which is **well-defined up to composition** with a (n) [single!] **inner automorphism** of  $\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta})$  and **compatible** [in the evident sense] with the equalities of submonoids  $\Psi_{2l\cdot\xi_1}(\mathbb{M}_*^{\Theta}) = \Psi_{2l\cdot\xi_2}(\mathbb{M}_*^{\Theta})$  for distinct value-profiles  $\xi_1, \xi_2$ . For simplicity, we shall use the notation

$$\Psi_{\text{env}}(\mathbb{M}_*^{\Theta}) \rightarrow \Psi_{\text{gau}}(\mathbb{M}_*^{\Theta}); \quad \infty\Psi_{\text{env}}(\mathbb{M}_*^{\Theta}) \rightarrow \infty\Psi_{\text{gau}}(\mathbb{M}_*^{\Theta})$$

to denote these collections of compatible morphisms induced by restriction.

(iii) **(Constant Monoids and Splittings)** Denote the zero element of  $|\mathbb{F}_l|$  by  $0 \in |\mathbb{F}_l|$ . Then [in the notation of (i)] the diagonal submonoid  $\Psi_{\text{cns}}(\mathbb{M}_*^{\Theta})_{\langle |\mathbb{F}_l| \rangle}$  determines — i.e., may be thought of as the **graph** of — an **isomorphism of monoids**

$$\Psi_{\text{cns}}(\mathbb{M}_*^{\Theta})_0 \rightarrow \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta})_{\langle \mathbb{F}_l^* \rangle}$$

that is **compatible** with the respective labeled  $G_{\underline{v}}(\mathbb{M}_{*\blacktriangleleft}^{\Theta})$ -actions. Moreover, the **restriction** operations to **zero-labeled evaluation points** described in detail in Corollary 2.8, (i), (ii), (iii), determine a **splitting** up to torsion of each of the Gaussian monoids

$$\Psi_{\xi}(\mathbb{M}_*^{\Theta}) = \Psi_{\text{cns}}^{(\times)}(\mathbb{M}_*^{\Theta})_{\langle \mathbb{F}_l^* \rangle} \cdot \xi^{\mathbb{N}}, \quad \infty\Psi_{\xi}(\mathbb{M}_*^{\Theta}) = \Psi_{\text{cns}}^{(\times)}(\mathbb{M}_*^{\Theta})_{\langle \mathbb{F}_l^* \rangle} \cdot \xi^{\mathbb{Q} \geq 0}$$

[cf. the definition of  $\Psi_{\xi}(\mathbb{M}_*^{\Theta}), \infty\Psi_{\xi}(\mathbb{M}_*^{\Theta})$  in (ii)] which is **compatible**, relative to the **restriction isomorphisms** of the third display of (ii), with the splittings up to torsion of Proposition 3.1, (i).

<!-- page 96 -->
*Proof.* The various assertions of Corollary 3.5 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

### **Remark 3.5.1.**

(i) Note that in Corollary 3.5, unlike the situation of Corollary 2.8, we took  $\gamma$  to be  $= 1$ . This was done primarily to *simplify the notation* and does not result in any substantive loss of generality. Indeed, one may always simply take the “ $\mathbb{M}_*^\Theta$ ” of Corollary 3.5 to be the “ $(\mathbb{M}_*^\Theta)^\gamma$ ” of Corollary 2.8. Alternatively, one may observe that the “ $\delta$ ” that appears in the “ $D_{t,\mu_-}^\delta$ ” that occurs in the various restriction operations invoked in Corollary 3.5 [cf. Corollary 2.8, (i), (ii)] is *arbitrary*, i.e., it is subject to the *independent conjugation indeterminacies* discussed in Corollary 2.5, (iii); Remark 2.5.2.

(ii) In the present context, it is useful to recall that from the point of view of the discussion of [IUTchI], Remark 3.2.3, (i), the various  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ -**conjugacy indeterminacies** that appear in Corollary 3.5 are applied, in the context of the theory of the present series of papers, to **identify** the various  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ -*conjugates* of  $\Pi_{\underline{v}\blacktriangleleft}(\mathbb{M}_{*\blacktriangleleft.}^\Theta)$  [or, alternatively, “ $\iota$ ’s”] with one another.

**Remark 3.5.2.** Before proceeding, it is useful to pause to consider the significance of the **symmetrizing isomorphisms** of Corollary 3.5, (i).

(i) We begin by discussing a simple **combinatorial model** of the phenomenon of interest. Consider the *totally ordered set*  $E = \{0, 1\}$  whose ordering is completely determined by the *inequality*

$$0 < 1$$

— which we shall denote, in the following discussion, by the notation “ $\prec$ ”. Then one may consider *labeled copies*

$$\prec_0, \quad \prec_1$$

of  $\prec$ . Now suppose that one attempts to *identify* these labeled copies  $\prec_0, \prec_1$  by simply **forgetting the labels**. This amounts, in effect, to sending the *two distinct subscripted labels*

$$E \ni 0, 1 \mapsto *$$

to a *single point* “ $*$ ”. In particular, this **naive approach** to identifying the labeled copies  $\prec_0, \prec_1$  **fails** to be **compatible** — in a sense that we shall examine in more detail in the discussion to follow — with operations that require one to **distinguish** the two labels  $0, 1 \in E$ . Now if, to avoid confusion, one writes  $S$  for the underlying set of  $E$  [i.e., obtained from  $E$  by *forgetting the ordering* on  $E$ ], then one has a *natural Aut(S)-orbit of bijections*

$$E \xrightarrow{\sim} S \curvearrowright \text{Aut}(S)$$

— where  $\text{Aut}(S) \cong \mathbb{Z}/2\mathbb{Z}$ . Next, let us suppose that we are given an object  $F(\prec)$  *functorially constructed* from [the “totally ordered set of cardinality two”]  $\prec$ . Then

<!-- page 97 -->
any “**factorization**” of the functorial construction  $F(-)$  [i.e., on “totally ordered sets of cardinality two”] through a functorial construction

$$F^{\text{sym}}(S) \curvearrowright \text{Aut}(S)$$

on *unordered sets of cardinality two* [i.e., relative to the “forgetful functor” that associates to an ordered set the underlying unordered set] may be thought of as a collection of “**symmetrizing isomorphisms**” [cf. the discussion of (ii) below; Corollary 3.5, (i)], or, alternatively, as “**descent data**” for  $F(-)$  from  $E$  to the “**orbiset quotient**” of  $S$  by  $\text{Aut}(S)$ . Moreover, this “descent data” satisfies the crucial property that it allows one to perform this “descent to the orbiset quotient” in such a way that one is

*never required to **violate** the **bijective** relationship — albeit via an **in-determinate** bijection! — between  $E$  and  $S$ .*

By contrast, the “naive approach” discussed above may be thought of as corresponding to working with the “**coarse set-theoretic quotient**”  $Q$  of  $S$  by  $\text{Aut}(S)$  — which we shall think of as consisting of a single point  $* \stackrel{\text{def}}{=} \{0, 1\} \in Q = \{*\}$ . Now suppose, for instance, in the case  $F(\prec) \stackrel{\text{def}}{=} \prec$ , that one attempts to regard  $F(\prec)_{(-)} \stackrel{\text{def}}{=} \prec_{(-)}$  [where  $(-) \in S$ ] as an object “*pulled back*” from a copy  $\prec_Q$  [i.e., “ $0_Q < 1_Q$ ”] of  $\prec$  over  $Q$ . On the other hand, if one wishes to relate each point  $s \in S$  to one or more points  $\in E_Q \stackrel{\text{def}}{=} \{0_Q, 1_Q\}$  via an  $\text{Aut}(S)$ -*equivariant* assignment in such a way that every point of  $E_Q$  appears in the image of this assignment, then one has no choice but to assign to each point  $s \in S$  the collection of *all points*  $\in E_Q$ . Put another way, one must contend with an **independent indeterminacy**

$$s \mapsto 0_Q? 1_Q?$$

for each  $s \in S$  — i.e., if we write  $S = \{0_S, 1_S\}$ , then these indeterminacies give rise to a total of 4 *possibilities*

$$0_S \mapsto 0_Q? 1_Q?$$

$$1_S \mapsto 0_Q? 1_Q?$$

for the desired *assignment*, certain of which [i.e.,  $0_S, 1_S \mapsto 0_Q$  and  $0_S, 1_S \mapsto 1_Q$ ] **fail** to be **bijective**. Here, it is useful to note that to *synchronize* these indeterminacies amounts, *tautologically*, to the requirement of an “automorphism of  $\prec_Q$  that induces the unique nontrivial automorphism of the set  $E_Q = \{0_Q, 1_Q\}$ ”. On the other hand, by the *definition* of an “inequality”, it is a *tautology* that such an automorphism of  $\prec_Q$  *cannot exist*. Finally, in this context, it is useful to recall that this difference between “*crushing the set  $E$  to a single point*” and “*symmetrizing without violating the bijective relationship to  $E$* ” is precisely the topic of the discussion of [IUTchI], Remark 4.9.2, (i); [IUTchI], Remark 6.12.4, (i) — cf., especially, [IUTchI], Fig. 4.5.

(ii) The starting point of the theory surrounding the symmetrizing isomorphisms of Corollary 3.5, (i), is the *connectedness* — or “**single basepoint**” — observed in the discussion of Remark 2.6.1, (i), together with the compatibility of this connectedness with a certain  $\mathbb{F}_l^{\times \pm}$ -**symmetry**, as discussed in Remark 2.6.2,

<!-- page 98 -->
(i). These symmetrizing isomorphisms may be applied to labeled copies of various objects constructed from  $\mathbb{M}_*^\Theta$  — e.g.,  $\Psi_{\text{cns}}(\mathbb{M}_*^\Theta)$ ,  $G_{\underline{v}}(\mathbb{M}_*^\Theta)$ ,  $\Pi_{\mu}(\mathbb{M}_*^\Theta)$  — cf. the discussion of “*conjugate synchronization*” in Remark 2.6.1, (i). Note that in the *absence* of the  $\mathbb{F}_l^{\times \pm}$ -symmetry involved, the “single basepoint” under consideration has a **rigidifying** effect *not only* on the various *conjugates* involved, but *also* on the *labels* under consideration. That is to say, *a priori*, it is quite possible that

*the desired rigidity of the conjugates involved **depends** on the rigidity of the labels under consideration.*

Indeed, this is precisely what happens when the data that one wishes to synchronize — i.e., such as monoids, absolute Galois groups, or cyclotomes — consists, for instance, of an *arrow from one label to another*, as was [essentially] the case in the discussion of the combinatorial model of (i). Put another way,

*the significance of the  $\mathbb{F}_l^{\times \pm}$ -symmetry under consideration lies precisely in the observation that this symmetry serves to **eliminate** this **unwanted** “a priori” possibility.*

This is in some sense the *central principle* illustrated by the combinatorial model of (i). Put in other words, this “central principle” discussed in (i) may be summarized, in the situation of Corollary 3.5, as follows: the  $\mathbb{F}_l^{\times \pm}$ -symmetry under consideration allows one to construct

(a) **symmetrizing isomorphisms** [cf. Corollary 3.5, (i)]

in a fashion that is *compatible* with maintaining a

(b) **bijective** link with the set of **labels**  $\text{LabCusp}^\pm(\Pi_{\underline{X}}(\mathbb{M}_*^\Theta))$ 

— which is necessary in order to construct the **Gaussian monoids** [i.e., which involve *distinct* values at *distinct labels*!] in Corollary 3.5, (ii) — all relative to

(c) a **single basepoint** [i.e., which gives rise to the *single* topological group  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$  — cf. the discussion of Remark 2.6.2, (i)]

— which is necessary in order to establish **conjugate synchronization**.

(iii) In the context of Corollary 3.5, (i), one essential aspect of the  $\mathbb{F}_l^{\times \pm}$ -symmetry under consideration is that this symmetry arises from a  $\Delta_{\underline{X}}(\mathbb{M}_*^\Theta)$ -*outer action* of  $\Delta_C(\mathbb{M}_*^\Theta)/\Delta_{\underline{X}}(\mathbb{M}_*^\Theta) \xrightarrow{\sim} \mathbb{F}_l^{\times \pm}$  [cf. the discussion of Remark 2.6.2, (i)]. That is to say, the fact that this action may be formulated entirely in terms of conjugation by elements of **geometric** [i.e., “ $\Delta$ ”] fundamental groups — that is to say, as opposed to *arithmetic* [i.e., “ $\Pi$ ”] fundamental groups — plays a *crucial role* in establishing the **conjugate synchronization** of the various copies of “ $G_{\underline{v}}(\mathbb{M}_*^\Theta)$ ” [and objects constructed from “ $G_{\underline{v}}(\mathbb{M}_*^\Theta)$ ”] under consideration [cf. the discussion of [IUTchI], Remark 6.12.6, (ii)].

(iv) If one thinks of the  $\mathbb{F}_l^{\times \pm}$ -symmetries that appear in the conjugate synchronization of Corollary 3.5, (i), as “*connecting*” the various copies of objects at distinct evaluation points, then it is perhaps natural to regard the “**conjugate synchronization via symmetry**” of Corollary 3.5, (i), as a sort of **nonarchimedean** version of the “**conjugate synchronization via connectedness**” discussed in Remark 2.6.1, (i), which may be thought of as being based on the “**archimedean**”

<!-- page 99 -->
connectedness of the subgraph  $\Gamma_{\underline{X}}^{\blacktriangleup} \subseteq \Gamma_{\underline{X}}$  [cf. the discussion of Remarks 2.6.1, (i); 2.8.3].

(v) In §4 below, we shall generalize the ideas discussed in the present Remark 3.5.2 concerning conjugate synchronization in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$  to the **global** portion, as well as to the portion at **good**  $\underline{v} \in \mathbb{V}^{\text{good}}$ , of a  $\mathcal{D}\text{-}\Theta^{\pm \text{ell}}$ -Hodge theater [cf. the discussions of Remark 2.6.2, (i); Remark 3.8.2 below].

**Remark 3.5.3.** The delicacy and subtlety of the theory surrounding Corollary 3.5, (i), may be thought of as a consequence of the requirement of *simultaneously satisfying* the conditions (a), (b), (c) discussed in Remark 3.5.2, (ii). On the other hand, if one is willing to eliminate condition (c) from one's arguments, then one may obtain *symmetrizing isomorphisms* by simply applying the *functors* of [IUTchI], Proposition 6.8, (i), (ii), (iii); [IUTchI], Proposition 6.9, (i), (ii) — i.e., by passing to  $\mathcal{D}\text{-}\Theta^{\text{ell}}$ -bridges or [holomorphic or mono-analytic] *capsules* or *processions*. Here, we observe that this “**multi-basepoint**” approach to constructing symmetrizing isomorphisms is **compatible** with the single basepoint  $\mathbb{F}_l^{\times \pm}$ -symmetric approach of Corollary 3.5, (i), relative to the evident “*forgetful functors*”. We leave the routine details to the reader.

**Corollary 3.6. (Frobenioid-theoretic Gaussian Monoids)** *Suppose that we are in the situation of Proposition 3.3, i.e., that*

$$\mathbb{M}_*^{\Theta} = \mathbb{M}_*^{\Theta}(\uparrow \underline{\mathcal{F}}_{\underline{v}})$$

— where  $\uparrow \underline{\mathcal{F}}_{\underline{v}}$  is a **tempered Frobenioid**. We continue to use the conventions introduced in Corollary 3.5 concerning subscripted labels.

(i) **(Labels,  $\mathbb{F}_l^{\times \pm}$ -Symmetries, and Conjugate Synchronization)** *The isomorphism of Proposition 3.3, (ii) [or, alternatively, Proposition 1.3, (ii), (iii)], determines, for each  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}))$ , a collection of **compatible morphisms***

$$\begin{array}{ccccc} \left( \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta})_t \rightarrow \right) & G_{\underline{v}}(\mathbb{M}_*^{\Theta})_t & \xrightarrow{\sim} & G_{\underline{v}}(\mathbb{M}_{*\blacktriangle}^{\Theta})_t \\ & \curvearrowright & & \curvearrowright \\ & (\Psi_{\uparrow \underline{\mathcal{F}}_{\underline{v}}})_t & \xrightarrow{\sim} & \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta})_t \end{array}$$

— which are **well-defined** up to composition with an inner automorphism of  $\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta})$  which is **independent** of  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}))$  — as well as  $[\mathbb{F}_l^{\times \pm}\text{-symmetrizing isomorphisms, induced by the } \Delta_{\underline{X}}(\mathbb{M}_*^{\Theta})\text{-outer action of } \mathbb{F}_l^{\times \pm} \cong \Delta_C(\mathbb{M}_*^{\Theta})/\Delta_{\underline{X}}(\mathbb{M}_*^{\Theta}) \text{ on } \Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}) \text{] cf. Corollary 3.5, (i); Remark 1.1.1, (iv), or, alternatively, Proposition 1.3, (ii), (iii)], between the data indexed by distinct  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{X}}(\mathbb{M}_*^{\Theta}))$ .$ 

(ii) **(Gaussian Monoids)** *For each value-profile  $\xi$  [cf. Corollary 3.5, (ii)], write*

$$\Psi_{\mathcal{F}_{\xi}}(\uparrow \underline{\mathcal{F}}_{\underline{v}}) \subseteq \infty \Psi_{\mathcal{F}_{\xi}}(\uparrow \underline{\mathcal{F}}_{\underline{v}}) \subseteq \prod_{|t| \in \mathbb{F}_l^*} (\Psi_{\uparrow \underline{\mathcal{F}}_{\underline{v}}})_{|t|}$$

<!-- page 100 -->
for the **submonoids** determined, respectively, via the isomorphisms  $(\Psi_{\dagger C_v})|_{t|} \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta})|_{t|}$  of (i), by the monoids  $\Psi_{\xi}(\mathbb{M}_*^{\Theta}), \infty \Psi_{\xi}(\mathbb{M}_*^{\Theta})$  of Corollary 3.5, (ii), and

$$\Psi_{\mathcal{F}_{\text{gau}}}(\overset{\dagger}{\underline{\mathcal{F}_v}}) \stackrel{\text{def}}{=} \left\{ \Psi_{\mathcal{F}_{\xi}}(\overset{\dagger}{\underline{\mathcal{F}_v}}) \right\}_{\xi}, \quad \infty \Psi_{\mathcal{F}_{\text{gau}}}(\overset{\dagger}{\underline{\mathcal{F}_v}}) \stackrel{\text{def}}{=} \left\{ \infty \Psi_{\mathcal{F}_{\xi}}(\overset{\dagger}{\underline{\mathcal{F}_v}}) \right\}_{\xi}$$

— where  $\xi$  ranges over the value-profiles. Thus, each monoid  $\Psi_{\mathcal{F}_{\xi}}(\overset{\dagger}{\underline{\mathcal{F}_v}})$  is equipped with a natural action by  $G_{\underline{v}}(\mathbb{M}_*^{\Theta})_{\langle \mathbb{F}_l^* \rangle}$ . Then by composing the **Kummer isomorphisms** discussed in (i) above and Proposition 3.3, (i), (ii), with the restriction isomorphisms of Corollary 3.5, (ii), one obtains a diagram of compatible morphisms

$$\begin{array}{ccccccccc} \Pi_{\underline{v} \triangleright} (\mathbb{M}_{* \triangleright}^{\Theta}) & = & \Pi_{\underline{v} \triangleright} (\mathbb{M}_{* \triangleright}^{\Theta}) & \leftarrow \text{--} & \{G_{\underline{v}}(\mathbb{M}_{* \triangleright}^{\Theta})|_{t|}\}_{|t| \in \mathbb{F}_l^*} & \xrightarrow{\sim} & \{G_{\underline{v}}(\mathbb{M}_*^{\Theta})|_{t|}\}_{|t| \in \mathbb{F}_l^*} \\ & & & & & & \\ & & & & & & \\ & & & & & & \\ & & & & & & \\ & & & & & & \\ & & & & &| &| \\ \infty \Psi_{\dagger \mathcal{F}_{\underline{v}}^{\Theta}, \alpha} & \xrightarrow{\sim} & \infty \Psi_{\text{env}}^\iota (\mathbb{M}_*^{\Theta}) & \xrightarrow{\sim} & \infty \Psi_{\xi} (\mathbb{M}_*^{\Theta}) & \xrightarrow{\sim} & \infty \Psi_{\mathcal{F}_{\xi}}(\overset{\dagger}{\underline{\mathcal{F}_v}}) \\ & & & & & & \\ & & & & & & \\ & & & & &| &| \\ & & & &| &| &| \end{array}$$

— where the “ $\leftarrow$ ” in the first line [cf. also the second and third “ $\curvearrowright$ ” in the second line] is as in Corollary 3.5, (ii); we recall the natural inclusion  $\Pi_{\underline{v} \triangleright} (\mathbb{M}_{* \triangleright}^{\Theta}) \hookrightarrow \Pi_{\underline{X}} (\mathbb{M}_*^{\Theta})$  — which is **well-defined** up to composition with a (n) [single!] **inner automorphism** of  $\Pi_{\underline{X}} (\mathbb{M}_*^{\Theta})$  and **compatible** [in the evident sense] with the equalities of submonoids involving “ $\Psi_{2l.\xi}(-)$ ” [cf. Corollary 3.5, (ii)]. For simplicity, we shall use the notation

$$\begin{array}{ccccccccc} \Psi_{\dagger \mathcal{F}_{\underline{v}}^{\Theta}} & \xrightarrow{\sim} & \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}) & \xrightarrow{\sim} & \Psi_{\text{gau}}(\mathbb{M}_*^{\Theta}) & \xrightarrow{\sim} & \Psi_{\mathcal{F}_{\text{gau}}}(\overset{\dagger}{\underline{\mathcal{F}_v}}); \\ & & & & & & \\ \infty \Psi_{\dagger \mathcal{F}_{\underline{v}}^{\Theta}} & \xrightarrow{\sim} & \infty \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}) & \xrightarrow{\sim} & \infty \Psi_{\text{gau}}(\mathbb{M}_*^{\Theta}) & \xrightarrow{\sim} & \infty \Psi_{\mathcal{F}_{\text{gau}}}(\overset{\dagger}{\underline{\mathcal{F}_v}}) \end{array}$$

to denote these collections of compatible morphisms.

(iii) **(Constant Monoids and Splittings)** Relative to the notational conventions adopted thus far [cf. also Corollary 3.5, (iii)], the diagonal submonoid  $(\Psi_{\dagger C_v})_{\langle \mathbb{F}_l^* \rangle}$  determines — i.e., may be thought of as the **graph** of — an **isomorphism of monoids**

$$(\Psi_{\dagger C_v})_0 \xrightarrow{\sim} (\Psi_{\dagger C_v})_{\langle \mathbb{F}_l^* \rangle}$$

that is **compatible** with the respective labeled  $G_{\underline{v}}(\mathbb{M}_*^{\Theta})$ -actions. Moreover, the splittings of Corollary 3.5, (iii), determine **splittings** up to torsion of each of the [“Frobenioid-theoretic”] Gaussian monoids

$$\Psi_{\mathcal{F}_{\xi}}(\overset{\dagger}{\underline{\mathcal{F}_v}}) = (\Psi_{\dagger C_v}^{\times})_{\langle \mathbb{F}_l^* \rangle} \cdot \text{Im}(\xi)^{\mathbb{N}}, \quad \infty \Psi_{\mathcal{F}_{\xi}}(\overset{\dagger}{\underline{\mathcal{F}_v}}) = (\Psi_{\dagger C_v}^{\times})_{\langle \mathbb{F}_l^* \rangle} \cdot \text{Im}(\xi)^{\mathbb{Q} \geq 0}$$

— where “ $\text{Im}(\xi)$ ” denotes the image of  $\xi$  via the isomorphisms discussed in (ii) — which are **compatible**, relative to the various **isomorphisms** of the third display

<!-- page 101 -->
of (ii), with the splittings up to torsion of Proposition 3.1, (i); Proposition 3.3, (i); Corollary 3.5, (iii).

*Proof.* The various assertions of Corollary 3.6 follow immediately from the definitions and the references quoted in the statements of these assertions. ○

**Remark 3.6.1.** The “*Galois compatibility*” denoted by the “ $\leftrightarrow$ ” in the third display of Corollaries 3.5, (ii); 3.6, (ii) — involving the monoids “ $\infty\Psi$ ” [i.e., not just the monoids “ $\Psi$ ”!] — corresponds precisely to the “*Galois functoriality*” [cf. Fig. 1.5] of the discussion of Remark 1.12.4.

**Remark 3.6.2.** The **diagram** in the third display of Corollary 3.6, (ii) — which may be thought of as a sort of concrete realization of the principle of **Galois evaluation** discussed in Remark 1.12.4 [cf. also Remark 3.6.1] — will play a *central role* in the theory of the present series of papers. Thus, it is of interest to pause here to discuss various aspects of the significance of this diagram.

![Fig. 3.1 (picture of the figure from the PDF)](figures/IUTch-II/p101-fig-3.1.png)

Fig. 3.1: Kummer theory and Galois evaluation

(i) The left-hand, central, and right-hand portions of this diagram are summarized, at a more conceptual level, in Fig. 3.1 above — that is to say, if one thinks of the mono-theta environments “ $\mathbb{M}_*^\Theta$ ” involved as arising *group-theoretically* [i.e., from *étale-like* objects, which is, of course, always the case *up to isomorphism*! — cf. the situation discussed in Corollary 3.7, (i), below], then these portions correspond, respectively, to the arrows “ $\implies$ ”, “ $\downarrow$ ”, and “ $\Leftarrow$ ” in Fig. 3.1. Here, we note that the final operation of “*forgetting*” [i.e., “ $\Leftarrow$ ”] may be thought of as the operation of *forgetting the group-theoretic* — i.e., “*anabelian*” — *construction* of the Gaussian monoids, so as to obtain “abstract monoids stripped of any information concerning the group-theoretic algorithms used to construct them” — which we refer to as “**post-anabelian**” [cf. the discussion of Remark 1.11.3, (iii); Corollary 3.7, (i), below; the constructions of Definition 3.8 below]. On the other hand, the composite of the arrows “ $\implies$ ” and “ $\downarrow$ ” may be thought of as a sort of

**comparison isomorphism between “Frobenius-like”** [i.e., “*Frobenioid-theoretic*”] and “*étale-like*” [i.e., “*group-theoretic*”] structures

<!-- page 102 -->
— cf. the discussion of [FrdI], Introduction; [IUTchI], Corollaries 3.8, 3.9. In this context, it is useful to recall that the *comparison isomorphism* of the “classical” scheme-theoretic version of Hodge-Arakelov theory [cf. [HASurI], Theorem A] is obtained precisely by **evaluating theta functions** and *their derivatives at certain torsion points* of an elliptic curve.

(ii) The existence of both “Frobenius-like” and “étale-like” structures in the theory of the present series of papers, together with the somewhat complicated theory of *comparison isomorphisms* as discussed above in (i), prompts the following question:

What are the various **merits** and **demerits** of “*Frobenius-like*” and “*étale-like*” structures that require one to avail oneself of *both types of structure* in the theory of the present series of papers [cf. Fig. 3.2 below]?

On the one hand, unlike Frobenius-like structures, étale-like structures — in the form of *étale or tempered fundamental groups* [such as Galois groups] — have the *crucial advantage* of being *functorial* or *invariant* with respect to various **non-ring/scheme-theoretic filters** between distinct ring/scheme theories. In the context of the present series of papers, the main examples of this phenomenon consist of the  **$\Theta$ -link** [cf., e.g., [IUTchI], Corollary 3.7] and the **log-wall** [cf. [AbsTopIII], §I1, §I4; this theory will be incorporated into the present series of papers in [IUTchIII]]. Another important characteristic of the étale-like structures constituted by étale or tempered fundamental group is their “*remarkable rigidity*” — a property that is exhibited explicitly [cf., e.g., the theory of [EtTh]; [AbsTopIII]] by various **anabelian algorithms** that may be applied to construct, in a “purely group-theoretic fashion”, various structures motivated by **conventional scheme theory**. By contrast, the Frobenius-like structures constituted by various *abstract monoids* — which typically give rise to various *Frobenioids* — satisfy the *crucial property* of **not** being subject to such rigidifying anabelian algorithms that relate various étale-like structures to conventional scheme theory. It is precisely this property of such abstract monoids that allows one to *use these abstract monoids to construct such non-scheme-theoretic filters* as the  $\Theta$ -link [cf. [IUTchI], Corollary 3.7] or the **log-wall** of the theory of [AbsTopIII]. Here, it is interesting to observe that

these merits/demerits of étale-like and Frobenius-like structures play somewhat **complementary roles** with respect to **binding/not binding** the structures under consideration to **conventional scheme theory**.

Finally, we note that **Kummer theory** serves the crucial role [cf. the discussion of (i)] of relating [via various *comparison isomorphisms* — cf. (i)] — within a given **Hodge theater** — potentially non-scheme-theoretic Frobenius-like structures to étale-like structures which are subject to anabelian rigidifications that bind them to conventional scheme theory.

(iii) If one composes the correspondence “ $\underline{q} \mapsto \underline{\Theta}$ ” [cf. the discussion of [IUTchI], Remark 3.8.1, (i)] constituted by the  $\Theta$ -link — i.e., which relates the “ $(n + 1)$ -th generation  $q$ -parameter” to the “ $n$ -th generation  $\Theta$ -function” — with the composite of the arrows “ $\Longrightarrow$ ”, “ $\Downarrow$ ”, and “ $\Leftarrow$ ” of Fig. 3.1, then one obtains a

<!-- page 103 -->
correspondence

$$\underline{q}_v \mapsto \left\{ \underline{q}_v^{j^2} \right\}_{1 \leq j \leq l^*}$$

[cf. Remark 2.5.1, (i)]. In fact, in the theory of the present series of papers, it is ultimately this “modified version of the  $\Theta$ -link” — i.e., which takes into account the *Hodge-Arakelov-theoretic evaluation theory* developed so far in §2 and the present §3 — that will be of interest to us. The theory of this “modified version of the  $\Theta$ -link” will constitute one of the main topics treated in §4 below. Here, we observe that the above correspondence may be thought of as a sort of **“abstract, combinatorial Frobenius lifting”** — i.e., as a sort of **“homotopy”** between

- · the **identity**  $\underline{q}_v \mapsto \underline{q}_v$  [i.e., which corresponds to “*characteristic zero”*]

and

- · the **purely monoid-theoretic/highly non-scheme-theoretic** correspondence  $\underline{q}_v \mapsto \underline{q}_v^{(l^*)^2}$  [i.e., which corresponds to the “*positive characteristic Frobenius morphism”*].

Moreover, we recall [cf. the discussion of Remark 2.6.3] that the collection of exponents  $\{j^2\}_{1 \leq j \leq l^*}$  that appear in this “abstract, combinatorial Frobenius lifting” is **highly distinguished** — hence, in particular, *far from arbitrary!*

| <i>étale-like structures</i>                                                                               | <i>Frobenius-like structures</i>                                                                                                            |
|------------------------------------------------------------------------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------------------|
| functoriality/invariance<br>with respect to<br><b>log-wall, <math>\Theta</math>-link</b>                   | —                                                                                                                                           |
| rigidified relationship via<br><b>Kummer theory<br/>+ anabelian geom.<br/>to conventional arith. geom.</b> | —                                                                                                                                           |
| —                                                                                                          | lack of rigidification allows construction<br>of <b>non-scheme-theoretic filters</b> ,<br>such as <b>log-wall, <math>\Theta</math>-link</b> |

![Fig. 3.2 (picture of the figure from the PDF)](figures/IUTch-II/p103-fig-3.2.png)

Fig. 3.2: Étale-like versus Frobenius-like structures

(iv) In the context of the discussion of (i), it is of interest to recall that various “*Grothendieck Conjecture-type results*” in anabelian geometry [e.g., over  $p$ -adic local fields and finite fields] — i.e., which may be thought of as *comparison isomorphisms* between *polynomial-function-theoretic* and *group-theoretic* collections of morphisms — are obtained precisely by combining various considerations particular

<!-- page 104 -->
to the situation of interest with the “**Galois evaluation**” via **Kummer theory** of polynomial functions or differential forms at various rational points — cf. the theory of [pGC]; [Cusp], §2.

**Remark 3.6.3.** Before proceeding, we make some observations concerning **basepoints** in the context of the “**non-ring/scheme-theoretic filters**” discussed in Remark 3.6.2.

(i) First, let us recall from the elementary theory of *étale fundamental groups* that the *fiber functor* associated to a **basepoint** is defined by considering the points of a finite étale covering valued in some separably closed field that lie over a fixed point [valued in the same separably closed field] of the base scheme over which the covering is given. Thus, for instance, when this base scheme is the spectrum of a field, the finite set of points associated by the fiber functor to a finite étale covering is obtained by considering the various *ring homomorphisms* from this field into some separably closed field. In particular, it follows that

the conventional scheme-theoretic definition of a **basepoint** [in the form of a *fiber functor*] depends, in an *essential* fashion, on the **ring/scheme structure** of the rings or schemes under consideration.

One immediate consequence of these elementary considerations — which is of *central importance* in the theory of the present series of papers — is the following *observation* concerning the “*non-ring/scheme-theoretic filters*” discussed in Remark 3.6.2, which relate *one ring to another* in a fashion that is **incompatible** with the *respective ring structures*:

The **distinct ring structures** on either side of one of the “*non-ring/scheme-theoretic filters*” discussed in Remark 3.6.2 — i.e., the **log-wall** of [AbsTopIII] and the  **$\Theta$ -link** of [IUTchI], Corollary 3.7 — give rise to **distinct, unrelated basepoints** [cf. the discussion of [AbsTopIII], Remark 3.7.7, (i)].

In some sense, the above discussion may be thought of as an “expanded, leisurely version” of an observation made at the beginning of the discussion of [AbsTopIII], Remark 3.7.7, (i).

(ii) The observations of (i) also apply to the “ *$N$ -th power morphisms*” [where  $N > 1$ ] — i.e., “*morphisms of Frobenius type*” — that appear in the theory of Frobenioids [cf. [FrdI], [FrdII], [EtTh]]. That is to say, in the context of the tempered Frobenioids that appear in the theory of [EtTh], §5, such “morphisms of Frobenius type” [i.e., “ $N$ -th power morphisms” regarded as morphisms contained in the underlying categories associated to these tempered Frobenioids] induce “ $N$ -th power morphisms” between various monoids [arising from the Frobenioid structure] isomorphic to  $\mathcal{O}_{K_{\underline{v}}}^>$ . In particular,

these  $N$ -th power morphisms of monoids **fail** [since  $N > 1$ ] to *preserve the ring structure of  $K_{\underline{v}}$* , hence give rise to **distinct, unrelated basepoints** on the domain and codomain objects of the original “morphism of Frobenius type” [cf. the discussion of (i)].

<!-- page 105 -->
On the other hand, let us *observe* that unlike the situations considered in the discussion of (i), the considerations of the present discussion involving  $N$ -th power morphisms take place in a fashion that is **compatible** *with the projection functor to the base category of the Frobenioid*. One important consequence of this last observation is that unlike the situations discussed in (i) involving the **log-wall** and the  $\Theta$ -link in which one must consider **arbitrary isomorphisms of topological groups** between the étale [or tempered] fundamental groups that arise in the domain and the codomain of the operation under consideration,

in the situation of the present discussion of  $N$ -th power morphisms, the “distinct, unrelated basepoints” that arise only give rise to **inner automorphisms** of the topological group determined by [i.e., roughly speaking, the “fundamental group” of] the base category.

This phenomenon may be thought of as a reflection of the fact that the application of an  $N$ -th power morphism is somewhat “*milder*” than the **log-wall** or  $\Theta$ -link considered in (i) in that it only involves an operation — i.e., raising to the  $N$ -th power — that is “**algebraic**”, in the sense that it is defined with respect to the ring structure of the ring [e.g.,  $K_v$ ] involved. This somewhat “milder nature” of an  $N$ -th power morphism allows one to consider  $N$ -th power morphisms within a **single category** [namely, the tempered Frobenioid under consideration] which can be defined in terms of [formal] flat  $\mathcal{O}_{K_v}$ -schemes [cf. the point of view of [EtTh], §1]. By contrast, the operation inherent in the **log-wall** or  $\Theta$ -link considered in (i) is much more **drastic** and **arithmetic** [i.e., “non-algebraic”] in nature, and it is *difficult to see how to fit such an operation into a single category* that somehow “extends” the tempered Frobenioid under consideration in a fashion that “lies over” the same base category as the tempered Frobenioid — cf., e.g., Remark 1.11.2, (ii), in the case of the  $\Theta$ -link; the discussion of [AbsTopIII], Remark 3.7.7, in the case of the **log-wall**. Put another way,

the *highly nontrivial* study of the mathematical structures “**generated by the log-wall and  $\Theta$ -link**” is, in some sense, one of the **main themes** of the theory of the present series of papers

— cf., especially, the theory of [IUTchIII]!

**Remark 3.6.4.** Since the theory of **mono-theta environments** developed in [EtTh] plays a *fundamental role* in the theory of the present paper — cf., e.g., Corollaries 1.12, 2.8, 3.5, 3.6 — it is of interest to pause to review the relationship of the theory of [EtTh] to the theory developed so far in the present paper.

(i) The various remarks following [EtTh], Corollary 5.12, discuss the significance of the various *rigidity properties* of a mono-theta environment that are verified in [EtTh]. The logical starting point of this discussion is the situation considered in [EtTh], Remarks 5.12.1, 5.12.2, consisting of an abstract *category* which is only known up to isomorphism [i.e., up to an indeterminate equivalence of categories], and in which each of the *objects* is only known up to *isomorphism*. The main example of such a category, in the context of the theory of [EtTh], is a *tempered Frobenioid* of the sort considered in Propositions 3.3, 3.4; Corollary 3.6. The situation of [EtTh], Remarks 5.12.1, 5.12.2, in which each of the objects in the category

<!-- page 106 -->
is only known up to isomorphism, *contrasts sharply* with the notion of a *system*, or *tower*, of *[specific!] coverings* — e.g., of the sort that appears in *Kummer theory*, in which the coverings are related by *[specific!] N-th power morphisms*. Indeed, the various rigidity properties verified in [EtTh] are of interest precisely because

they yield effective **reconstruction algorithms** for reconstructing the various structures of interest in a fashion that is **invariant** with respect to the *indeterminacies* that arise from a situation in which *each of the objects in the category is only known up to isomorphism*.

This prompts the following question:

What is the **fundamental reason**, in the context of the theory of the present series of papers, that one must work under the assumption that each of the objects in the category is **only known up to isomorphism**, thus requiring one to avail oneself of the **rigidity theory** of [EtTh]?

To understand the answer to this question, let us first observe that *Kummer towers involving [specific!] N-th power morphisms* are constructed by using the **multiplicative** structure of the “rational functions” [such as the  $p_v$ -adic local field  $K_v$ ] under consideration. That is to say, the  $N$ -th power morphisms are compatible with the multiplicative structure, but **not** the **additive** structure of such rational functions. On the other hand, ultimately,

when, in [IUTchIII], we consider the theory of the **log-wall** [cf. [AbsTopIII]], it will be of crucial importance to consider, within each Hodge theater, the **ring** structure [i.e., *both* the multiplicative and additive structures] of the fields  $K_v$ .

That is to say, without the ring structure on  $K_v$ , one cannot even define the  $p_v$ -adic logarithm! Put another way, the  $N$ -th power morphisms that appear in a Kummer tower may be thought of as “*Frobenius morphisms of a sort*” that relate *distinct ring structures* — i.e., since the  $N$ -th power morphism *fails to be compatible with addition*! In particular, the distinct ring structures that exist in the domain and codomain of such a “Frobenius morphism” necessarily give rise to **distinct, unrelated basepoints** [cf. the discussion of Remark 3.6.3, (ii)] — i.e., at an abstract category-theoretic level, to objects which are only known *up to isomorphism*! This is what requires one to contend with the indeterminacies discussed in [EtTh], Remarks 5.12.1, 5.12.2.

(ii) The theory of [EtTh] may be summarized as asserting that one may reconstruct various structures of interest from a *mono-theta environment* without sacrificing certain fundamental *rigidity properties*, even in a situation subject to certain *indeterminacies* [cf. (i)]. Moreover, mono-theta environments serve as a sort of **bridge** [cf. [EtTh], Remark 5.10.1] between *tempered Frobenioids* — i.e., “*Frobenius-like structures*” [cf. Remark 3.6.2] — as in Propositions 3.3, 3.4; Corollary 3.6, on the one hand, and *tempered fundamental groups* [cf. Proposition 3.4] — i.e., “*étale-like structures* [cf. Remark 3.6.2] — on the other.

(iii) One central feature of the theory of [EtTh] is an explanation of the special role played by the **first power** of the [reciprocal of the  $l$ -th root of the] *theta function*, a role which is reflected in the theory of **cyclotomic rigidity** developed

<!-- page 107 -->
in [EtTh] [cf. [EtTh], Introduction]. Note that the operation of **Galois evaluation** is necessarily **linear** [cf. the discussion of Remark 1.12.4]. This linearity may be seen in the linearity of the arrows “ $\implies$ ”, “ $\downarrow$ ”, and “ $\Leftarrow$ ” of Fig. 3.1. In particular, these arrows are *compatible with the ring structure on the constants* [i.e., “ $K_{\underline{v}}$ ”] — a property that will be of crucial importance when, in [IUTchIII], we consider the theory of the **log-wall** [cf. the discussion of (i) above]. Moreover, this linearity property of the operation of Galois evaluation implies that

the **first power of the theta values** of the [reciprocal of the  $l$ -th root of the] theta function “inherits”, so to speak, the *special role* played by the first power of the [reciprocal of the  $l$ -th root of the] theta function.

This observation is interesting in light of the discussions of Remarks 2.6.3; 3.6.2, (iii).

(iv) In the context of (iii), we note that the various *theta monoids* discussed in Propositions 3.1, 3.3, as well as the various *Gaussian monoids* discussed in Corollaries 3.5, 3.6, involve **arbitrary powers/roots** of the [reciprocal of the  $l$ -th root of the] theta function. Nevertheless, it is important to remember that

in order to apply the  **$\Theta$ -link** — which requires one to work with “**Frobenius-like structures**” [cf. the discussion of Remark 3.6.2, (ii)] — it is necessary to consider the operation of *Galois evaluation* summarized in Fig. 3.1 applied to the **first power** of the [reciprocal of the  $l$ -th root of the] Frobenioid-theoretic theta function in order to avail oneself of the **cyclotomic rigidity** furnished by the *delicate bridge* constituted by the *mono-theta environment*

— cf. (ii) above. That is to say, the “**narrow bridge**” afforded by the mono-theta environment between the worlds of “Frobenius-like” and “étale-like” structures may only be crossed by the **first power** of the [reciprocal of the  $l$ -th root of the] theta function and its theta values. Put another way,

from the point of view of the **étale-like portion** [i.e., “group-theoretic” portion] of the operation of *Galois evaluation* summarized in Fig. 3.1, the  **$N$ -th power** of the [reciprocal of the  $l$ -th root of the] Frobenioid-theoretic theta function, for  $N > 1$ , is **only defined as the  $N$ -th power** “ $(-)^N$ ” of the first power of the [reciprocal of the  $l$ -th root of the] Frobenioid-theoretic theta function.

That is to say, from the point of view of the étale-like portion of the operation of Galois evaluation summarized in Fig. 3.1, the  **$N$ -th power** of the [reciprocal of the  $l$ -th root of the] Frobenioid-theoretic theta function, for  $N > 1$  — hence, in particular, the  **$\Theta$ -link** — **may only be calculated by forming the  $N$ -th power** “ $(-)^N$ ” of the *first power* of the [reciprocal of the  $l$ -th root of the] Frobenioid-theoretic theta function.

(v) The necessity of working with “Frobenius-like structures” [cf. the discussion of (iv)] may also be thought of as the necessity of working with the various **post-anabelian** monoids arising from the group-theoretic “anabelian” algorithms that appear in the operation of Galois evaluation [cf. the discussion of Remark 3.6.2,

<!-- page 108 -->
(i)]. In the context of this observation, it is useful to recall that from the point of view of the theory of §1,

the “**narrow bridge**” furnished by [for instance, the *cyclotomic rigidity* of] a mono-theta environment satisfies the crucial property of **multiradiality** [cf. Corollaries 1.10, 1.12] — i.e., of being “**horizontal**” with respect to the “**connection structure**” determined by the formulation of this multiradiality [cf. the point of view discussed in Remarks 1.7.1, 1.9.2].

Put another way, to work with powers *other than the first power* of the [reciprocal of the  $l$ -th root of the] theta function or its theta values gives rise to structures which are “**not horizontal**” with respect to this “connection structure”. This point of view is consistent with the point of view of Remark 3.6.5, (iii), below. A similar observation concerning *multiradiality* will also apply to the “multiradial versions of the Gaussian monoids” that will be constructed in [IUTchIII] [cf. Remark 3.7.1 below].

**Remark 3.6.5.** In light of the central role played by **mono-theta-theoretic cyclotomic rigidity** in the discussion of Remark 3.6.4, we pause to make some observations — of a somewhat more philosophical nature — concerning this topic.

(i) First of all, we observe that

a **cyclotome** may be thought of as a sort of “**skeleton of the arithmetic holomorphic structure**” under consideration

— cf. the discussion of Remark 1.11.6. Indeed, this point of view may be thought of as being motivated by the situation at *archimedean primes*, where the circle “ $\mathbb{S}^1$ ” may be thought of as a sort of “representative skeleton of  $\mathbb{C}^\times$ ”. This point of view will play a central role in the remainder of the discussion of the present Remark 3.6.5, as well as in the discussion of Remark 3.8.3 below.

(ii) In the theory of [EtTh],

(a) the **commutator structure**  $[-, -]$  *of the theta group* plays a central role in the theory of **mono-theta-theoretic cyclotomic rigidity**

— cf. [EtTh], Introduction; [EtTh], Remark 2.19.2. On the other hand, in the classical theory of algebraic theta functions

(b) the **commutator structure**  $[-, -]$  *of the theta group* plays a central role in the theory via the observation that this commutator structure implies the **irreducibility** of certain representations of the theta group.

At first glance, these two applications (a), (b) of the commutator structure  $[-, -]$  of the theta group may appear to be unrelated. In fact, however, they may both be understood as examples of the following phenomenon:

(c) the **commutator structure**  $[-, -]$  *of the theta group* may be thought of as a sort of concrete embodiment of the “**coherence of holomorphic structures**”.

<!-- page 109 -->
Indeed, as discussed in [EtTh], Introduction, from the point of view of the scheme-theoretic Hodge-Arakelov theory of [HASurI], [HASurII], the irreducible representations that appear in the classical theory of algebraic theta functions as submodules of the module of all set-theoretic functions on the  $l$ -torsion points of an elliptic curve [cf. (b)] may be thought of, for instance, when  $l$  is *large*, as discrete analogues of the *submodule of “holomorphic functions” within the module of all real analytic functions*. On the other hand, if one thinks of cyclotomes as “*skeleta of arithmetic holomorphic structures*” [cf. (i)], then the theory of **conjugate synchronization** [cf. Remark 3.5.2, as well as Remark 3.8.3 below] — applied, for instance, in the case of *cyclotomes* — may be thought of as a sort of “discretely parametrized” [in the sense that it is indexed by torsion points] **coherence of arithmetic holomorphic structures**, which is obtained by working with the *connected* subgraph  $\Gamma_{\underline{X}} \subseteq \Gamma_{\underline{X}}$  [cf. Remark 2.6.1, (i)]. In this context, mono-theta-theoretic cyclotomic rigidity [cf. (a)] may be thought of as a sort of “continuously parametrized version” [i.e., supported on  $\dot{Y}_{\underline{v}}$ , as opposed to a finite set of torsion points] of this *coherence of arithmetic holomorphic structures*. Finally, we recall that the interaction — i.e., via *restriction* operations — between these “discrete” and “continuous” versions of the “coherence of arithmetic holomorphic structures” plays a central role in the theory of *Galois evaluation* given in Corollaries 2.8, (i); 3.5, (ii); 3.6, (ii).

(iii) If one thinks of cyclotomes at *localizations* [say, at  $\underline{v} \in \overline{V}^{\text{bad}}$ ] of a number field [i.e.,  $K$ ] as **local skeleta** of the arithmetic holomorphic structure [cf. (i)], then

the **mono-theta-theoretic cyclotomic rigidity** may be thought of as a sort of “**local uniformization**” of a number field [cf. the *exterior cyclotome* of a mono-theta environment that arises from a tempered Frobenioid, as in Proposition 1.3, (i)] via a local portion [cf. the *interior cyclotome* in the situation of Proposition 1.3, (i)] of the geometric tempered fundamental group  $\Delta_{\underline{v}}$  associated to a certain covering of the once-punctured elliptic curve  $X_F$  [cf. Definition 2.3, (i); [IUTchI], Definition 3.1, (e)].

Since the cyclotomic rigidity isomorphism arising from mono-theta-theoretic cyclotomic rigidity may be thought of as the “*cyclotomic portion*” of the *theta function*, mono-theta-theoretic cyclotomic rigidity may be interpreted as the statement that the theta function constructed from a mono-theta environment is free of any  $\widehat{\mathbb{Z}}^\times$ -power *indeterminacies*. Moreover, if one takes this point of view, then

**constant multiple rigidity** may be thought of as the statement that the above “*local uniformization*” is sufficiently rigid as to be free of any *constant multiple indeterminacies*.

Here, it is useful to recall that the once-punctured elliptic curve  $X_F$  on the number field  $F$  that occurs in the theory of the present series of papers may be thought of as being analogous to the **nilpotent ordinary indigenous bundles** on a hyperbolic curve in positive characteristic in  $p$ -adic Teichmüller theory [cf. the discussion of [AbsTopIII], §I5]. That it to say, from this point of view, the “local uniformizations” of the above discussion may be thought of as corresponding to the **local uniformizations via canonical coordinates** of  $p$ -adic Teichmüller theory [cf., e.g., [pTeich], §0.9], which are also “sufficiently rigid” as to be free of any  $\widehat{\mathbb{Z}}^\times$ -power or *constant multiple indeterminacies*. Here, mono-theta-theoretic cyclotomic rigidity may be thought of as corresponding to the **Kodaira-Spencer isomorphism**

<!-- page 110 -->
[associated to the Hodge section of the canonical indigenous bundle], which, in some sense, may be thought of as the “*skeleton*” of the local uniformizations of  $p$ -adic Teichmüller theory. Also, it is useful to recall in this context that the canonical coordinates of  $p$ -adic Teichmüller theory are constructed by considering *invariants* with respect to certain *canonical Frobenius liftings*. Put another way, the technique of considering *Frobenius-invariants* allows one to pass, in a *canonical* way, from objects defined *modulo*  $p$  to objects defined *modulo higher powers of*  $p$ . Since the various  $\Theta$ -links of the Frobenius-picture may be regarded as corresponding to the various *transitions from “mod  $p^n$  to mod  $p^{n+1}$ ”* [where  $n \in \mathbb{N}$ ] in the theory of Witt vectors [cf. the discussion of [IUTchI], §I4; [IUTchIII], Remark 1.4.1, (iii)], it is natural to regard, in the context of the *canonical splittings* furnished by the *étale-picture* [cf. the discussion of [IUTchI], §I1],

the **multiradiality** of the formulation of *mono-theta-theoretic cyclotomic rigidity* and *constant multiple rigidity* given in Corollary 1.12 as corresponding to the **Frobenius-invariant** nature of the *canonical coordinates* of  $p$ -adic Teichmüller theory.

Finally, in this context, we observe that it is perhaps natural to think of the **discrete rigidity** of the theory of [EtTh] as corresponding to the fact that the *canonical coordinates* of  $p$ -adic Teichmüller theory, which *a priori* may only be constructed as **PD-formal power series**, may in fact be constructed as **power series** *in the usual sense*, i.e., elements of the completion  $\widehat{\mathcal{O}}$  of the local ring at the point under consideration. Indeed, the discrete rigidity of [EtTh] implies that one may restrict oneself to working with the *usual* theta function, canonical multiplicative coordinates [i.e., “ $U$ ”], and  $q$ -parameters on appropriate tempered coverings of the Tate curve, all of which, like the power series arising from canonical parameters in  $p$ -adic Teichmüller theory, give rise to “*functions on suitable formal schemes*” in the sense of classical scheme theory. By contrast, if this discrete rigidity were to *fail*, then one would be obliged to work in an “*a priori profinite*” framework that involves, for instance,  $\widehat{\mathbb{Z}}$ -powers of “ $U$ ” and “ $q$ ” [cf. [EtTh], Remarks 1.6.4, 2.19.4]. Such  $\widehat{\mathbb{Z}}$ -powers appear naturally in the  $\widehat{\mathbb{Z}}$ -modules that arise [e.g., as cohomology modules] in the Kummer theory of the theta function and may be thought of as corresponding to PD-formal power series in the sense that *arbitrary  $\widehat{\mathcal{O}}$ -powers of canonical parameters* [say, for simplicity, at *non-cuspidal* ordinary points of a canonical curve], which arise naturally when one considers such parameters *additively* [cf. the discussion of “*canonical affine coordinates*” in [pOrd], Chapter III], cannot be defined if one restricts oneself to working with conventional power series — i.e., such  $\widehat{\mathcal{O}}$ -powers may only be defined if one allows oneself to work with *PD-formal power series*.

## **Corollary 3.7. (Group-theoretic Gaussian Monoids and Uniradiality)**

*Suppose that we are in the situation of Proposition 3.4, i.e., in the following, we consider the full poly-isomorphism*

$$\mathbb{M}_*^\Theta(\Pi_{\underline{v}}) \xrightarrow{\sim} \mathbb{M}_*^\Theta(\overset{\dagger}{\underline{\mathcal{F}}_v})$$

— where  $\mathbb{M}_*^\Theta(\Pi_{\underline{v}})$  is the projective system of mono-theta environments arising from the algorithm of Proposition 1.2, (i) [cf. also Proposition 1.5, (i)];  $\overset{\dagger}{\underline{\mathcal{F}}_v}$  is a **tempered Frobenioid** as in Proposition 3.3 — of **projective systems of mono-theta environments**. When “ $\mathbb{M}_*^\Theta$ ” is taken to be  $\mathbb{M}_*^\Theta(\overset{\dagger}{\underline{\mathcal{F}}_v})$ , we shall denote the

<!-- page 111 -->
resulting “ $\mathbb{M}_{*\downarrow}^{\Theta}$ ” by  $\mathbb{M}_{*\downarrow}^{\Theta}(\uparrow \underline{\mathcal{F}}_v)$  [cf. Definition 2.7, (ii)]. When “ $\mathbb{M}_{*}^{\Theta}$ ” is taken to be  $\mathbb{M}_{*}^{\Theta}(\Pi_v)$ , we shall identify  $\Pi_v\downarrow(\mathbb{M}_{*\downarrow}^{\Theta})$  and  $G_v(\mathbb{M}_{*\downarrow}^{\Theta})$  [cf. Definition 2.7, (ii)] with  $\Pi_v\downarrow$  and  $G_v(\Pi_v\downarrow)$  [cf. Corollary 2.5, (i)], respectively, via the tautological isomorphisms  $\Pi_v\downarrow(\mathbb{M}_{*\downarrow}^{\Theta}) \xrightarrow{\sim} \Pi_v\downarrow$ ,  $G_v(\mathbb{M}_{*\downarrow}^{\Theta}) \xrightarrow{\sim} G_v(\Pi_v\downarrow)$ . Finally, we shall follow the notational conventions of Corollaries 3.5, 3.6 with regard to the subscripts “ $|t|$ ”, for  $|t| \in |\mathbb{F}_l|$ , and “ $\langle \mathbb{F}_l^* \rangle$ ”.

(i) (From Group-theoretic to Post-anabelian Gaussian Monoids) *Each isomorphism of projective systems of mono-theta environments  $\mathbb{M}_{*}^{\Theta}(\Pi_v) \xrightarrow{\sim} \mathbb{M}_{*}^{\Theta}(\uparrow \underline{\mathcal{F}}_v)$  induces compatible [in the evident sense] collections of isomorphisms*

$$\begin{array}{ccccc}
 \Pi_v\downarrow & \leftarrow - - & \{G_v(\Pi_v\downarrow)|_t\}|_{t| \in \mathbb{F}_l^*} & & \\
 \uparrow & & \uparrow & & \\
 \infty \Psi_{\text{env}}^\iota(\mathbb{M}_{*}^{\Theta}(\Pi_v)) & \xrightarrow{\sim} & \infty \Psi_{\xi}(\mathbb{M}_{*}^{\Theta}(\Pi_v)) & & \\
 \cup & & \cup & & \\
 \Psi_{\text{env}}^\iota(\mathbb{M}_{*}^{\Theta}(\Pi_v)) & \xrightarrow{\sim} & \Psi_{\xi}(\mathbb{M}_{*}^{\Theta}(\Pi_v)) & & \\
 & & & & \\
 & \xrightarrow{\sim} & \{G_v(\mathbb{M}_{*\downarrow}^{\Theta}(\uparrow \underline{\mathcal{F}}_v))|_{t|}\}_{t| \in \mathbb{F}_l^*} & \xrightarrow{\sim} & \{G_v(\mathbb{M}_{*}^{\Theta}(\uparrow \underline{\mathcal{F}}_v))|_{t|}\}_{t| \in \mathbb{F}_l^*} \\
 & & \uparrow & & \uparrow \\
 & \xrightarrow{\sim} & \infty \Psi_{\xi}(\mathbb{M}_{*}^{\Theta}(\uparrow \underline{\mathcal{F}}_v)) & \xrightarrow{\sim} & \infty \Psi_{\mathcal{F}_{\xi}}(\uparrow \underline{\mathcal{F}}_v) \\
 & & \cup & & \cup \\
 & & \uparrow & & \uparrow \\
 & \xrightarrow{\sim} & \Psi_{\xi}(\mathbb{M}_{*}^{\Theta}(\uparrow \underline{\mathcal{F}}_v)) & \xrightarrow{\sim} & \Psi_{\mathcal{F}_{\xi}}(\uparrow \underline{\mathcal{F}}_v)
 \end{array}$$

and

$$\begin{array}{ccccc}
 G_v(\Pi_v\downarrow) & \xrightarrow{\sim} & G_v(\Pi_v\downarrow)_{\langle \mathbb{F}_l^* \rangle} & & \\
 \uparrow & & \uparrow & & \\
 \Psi_{\text{env}}^\iota(\mathbb{M}_{*}^{\Theta}(\Pi_v))^{\times} & \xrightarrow{\sim} & \Psi_{\xi}(\mathbb{M}_{*}^{\Theta}(\Pi_v))^{\times} & & \\
 & & & & \\
 & \xrightarrow{\sim} & G_v(\mathbb{M}_{*\downarrow}^{\Theta}(\uparrow \underline{\mathcal{F}}_v))_{\langle \mathbb{F}_l^* \rangle} & \xrightarrow{\sim} & G_v(\mathbb{M}_{*}^{\Theta}(\uparrow \underline{\mathcal{F}}_v))_{\langle \mathbb{F}_l^* \rangle} \\
 & & \uparrow & & \uparrow \\
 & \xrightarrow{\sim} & \Psi_{\xi}(\mathbb{M}_{*}^{\Theta}(\uparrow \underline{\mathcal{F}}_v))^{\times} & \xrightarrow{\sim} & \Psi_{\mathcal{F}_{\xi}}(\uparrow \underline{\mathcal{F}}_v)^{\times}
 \end{array}$$

— where the **upper left-hand portion** of the first display [involving “ $\leftarrow$ ”] is obtained by applying the third display [involving “ $\leftarrow$ ”] of Corollary 3.5, (ii), in the case where “ $\mathbb{M}_{*}^{\Theta}$ ” is taken to be  $\mathbb{M}_{*}^{\Theta}(\Pi_v)$ ; the isomorphisms that relate the upper left-hand portion of the first display to the lower right-hand portion of the first display arise from the **functoriality** of the algorithms involved, relative to isomorphisms of projective systems of mono-theta environments; the **lower right-hand portion** of the first display is obtained by applying the right-hand portion

<!-- page 112 -->
of the third display of Corollary 3.6, (ii), in the case where “ $\mathbb{M}_*^\Theta$ ” is taken to be  $\mathbb{M}_*^\Theta(\overset{\dagger}{\underline{\mathcal{F}}_v})$ ; the **second display** is obtained from the first display by considering the **units** [denoted by means of a superscript “ $\times$ ”].

(ii) (Uniradiality of Gaussian Monoids) If we write  $\Psi_{\mathcal{F}_\xi}(\overset{\dagger}{\underline{\mathcal{F}}_v})^{\times \mu}$  for the ind-topological monoid obtained by forming the quotient of  $\Psi_{\mathcal{F}_\xi}(\overset{\dagger}{\underline{\mathcal{F}}_v})^{\times}$  by its torsion subgroup, then the **functorial algorithms**

$$\Pi_{\underline{v}} \mapsto \Psi_{\text{gau}}(\mathbb{M}_*^\Theta(\Pi_{\underline{v}})); \quad \Pi_{\underline{v}} \mapsto \infty \Psi_{\text{gau}}(\mathbb{M}_*^\Theta(\Pi_{\underline{v}}))$$

— where we think of  $\Psi_{\text{gau}}(\mathbb{M}_*^\Theta(\Pi_{\underline{v}})), \infty \Psi_{\text{gau}}(\mathbb{M}_*^\Theta(\Pi_{\underline{v}}))$  as being equipped with their natural **splittings** up to torsion [cf. Corollary 3.5, (iii)] and, in the case of  $\Psi_{\text{gau}}(\mathbb{M}_*^\Theta(\Pi_{\underline{v}}))$ , the natural  $G_{\underline{v}}(\Pi_{\underline{v}} \triangleright)$ -action [cf. Corollary 3.5, (ii)] — obtained by composing the algorithms of Proposition 1.2, (i); Corollary 3.5, (ii), (iii), depend on the **cyclotomic rigidity isomorphism** of Corollary 1.11, (b) [cf. Remark 1.11.5, (ii); the use of the surjection of Remark 1.11.5, (i), in the algorithms of Proposition 3.1, (ii), and Corollary 3.5, (ii)], hence **fail to be compatible**, relative to the displayed diagrams of (i), with **automorphisms** of [the underlying pair, consisting of an ind-topological monoid equipped with the action of a topological group, determined by] the pair

$$G_{\underline{v}}(\mathbb{M}_*^\Theta(\overset{\dagger}{\underline{\mathcal{F}}_v}))_{\langle \mathbb{F}_l^* \rangle} \curvearrowright \Psi_{\mathcal{F}_\xi}(\overset{\dagger}{\underline{\mathcal{F}}_v})^{\times \mu}$$

which arise from automorphisms of [the underlying pair, consisting of an ind-topological monoid equipped with the action of a topological group, determined by] the pair  $G_{\underline{v}}(\mathbb{M}_*^\Theta(\overset{\dagger}{\underline{\mathcal{F}}_v}))_{\langle \mathbb{F}_l^* \rangle} \curvearrowright \Psi_{\mathcal{F}_\xi}(\overset{\dagger}{\underline{\mathcal{F}}_v})^{\times}$  [cf. Remarks 1.11.1, (i), (b); 1.8.1] — in the sense that this algorithm, as given, only admits a **uniradial** formulation [cf. Remarks 1.11.3, (iv); 1.11.5, (ii)].

*Proof.* The various assertions of Corollary 3.7 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

**Remark 3.7.1.** One *central* consequence of the theory to be developed in [IUTchIII] [cf. Remarks 2.9.1, (iii); 3.4.1, (ii)] is the result that,

by applying the theory of *log-shells* [cf. [AbsTopIII]], one may modify the algorithms of Corollary 3.7, (ii), in such a way as to obtain algorithms for computing the **Gaussian monoids** that [yield functors which] are *manifestly multiradially defined*

— albeit at the cost of allowing for certain [relatively mild!] **indeterminacies**.

The following definition in some sense *summarizes* the theory of the present §3.

**Definition 3.8.** Many of the “*monoids equipped with a Galois action*” that appear in the discussion of the present §3 may be thought of as giving rise to *Frobenioids*, as follows.

<!-- page 113 -->
(i) Each of the monoids equipped with a  $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta)$ -action

$$\Pi_{\underline{X}}(\mathbb{M}_*^\Theta) \curvearrowright \Psi_{\text{cns}}(\mathbb{M}_*^\Theta); \quad \Pi_{\underline{X}}(\mathbb{M}_*^\Theta) \curvearrowright \Psi_{\dagger \mathcal{C}_{\underline{v}}}$$

of Propositions 3.1, (ii); 3.3, (ii), gives rise to a  $p_{\underline{v}}$ -adic Frobenioid of monoid type  $\mathbb{Z}$  [cf. [FrdII], Example 1.1, (ii)]

$$\mathcal{F}_{\text{cns}}(\mathbb{M}_*^\Theta); \quad \mathcal{F}_{\dagger \mathcal{C}_{\underline{v}}}$$

whose *divisor monoid* associates to every object of  $\mathcal{B}^{\text{temp}}(\Pi_{\underline{X}}(\mathbb{M}_*^\Theta))^0$  a monoid isomorphic to  $\mathbb{Q}_{\geq 0}$ . It follows immediately from the construction of the data “ $\Pi_{\underline{X}}(\mathbb{M}_*^\Theta) \curvearrowright \Psi_{\dagger \mathcal{C}_{\underline{v}}}$ ” [cf. Example 3.2, (ii)] that one has a *tautological isomorphism of Frobenioids*

$${}^{\dagger} \mathcal{C}_{\underline{v}} \rightsquigarrow \mathcal{F}_{\dagger \mathcal{C}_{\underline{v}}}$$

[cf. the discussion of [IUTchI], Example 3.2, (iii), (iv)], which we shall use to *identify* these two Frobenioids. Thus, the isomorphism of monoids of Proposition 3.3, (ii), may be interpreted as an *isomorphism of Frobenioids*

$${}^{\dagger} \mathcal{C}_{\underline{v}} \rightsquigarrow \mathcal{F}_{\text{cns}}(\mathbb{M}_*^\Theta)$$

— which also admits [indeed, induces] a “*mono-analytic version*”  ${}^{\dagger} \mathcal{C}_{\underline{v}}^+ \rightsquigarrow \mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta)$  [cf. the category “ $\mathcal{C}_{\underline{v}}^+$ ” of [IUTchI], Example 3.2, (iv)]. This mono-analytic version admits a “*labeled version*” [cf. Remark 3.8.1 below]

$$({}^{\dagger} \mathcal{C}_{\underline{v}}^+)|_t| \rightsquigarrow (\mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta))|_t|$$

— cf. Corollary 3.6, (i). Finally, one has *Frobenioid-theoretic interpretations*

$$\begin{aligned} (\mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta))_{\langle |\mathbb{F}_l| \rangle}; \quad (\mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta))_0 &\xrightarrow{\sim} (\mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta))_{\langle \mathbb{F}_l^* \rangle} \\ ({}^{\dagger} \mathcal{C}_{\underline{v}}^+)_{\langle |\mathbb{F}_l| \rangle}; \quad ({}^{\dagger} \mathcal{C}_{\underline{v}}^+)_0 &\xrightarrow{\sim} ({}^{\dagger} \mathcal{C}_{\underline{v}}^+)_{\langle \mathbb{F}_l^* \rangle} \end{aligned}$$

of the constructions of Corollary 3.5, (iii); 3.6, (iii).

(ii) Each of the monoids equipped with a topological group action

$$\begin{aligned} G_{\underline{v}}(\mathbb{M}_{*\blacktriangle}^{\Theta})_{\blacktriangle} &\\curvearrowright \Psi_{\text{env}}^l(\mathbb{M}_*^\Theta); \quad G_{\underline{v}}(\mathbb{M}_{*\blacktriangle}^{\Theta})_{\blacktriangle} \curvearrowright \Psi_{\dagger \mathcal{F}_{\underline{v}}^\Theta, \alpha} \\ G_{\underline{v}}(\mathbb{M}_{*\blacktriangle}^{\Theta})_{\langle \mathbb{F}_l^* \rangle} &\\curvearrowright \Psi_{\xi}(\mathbb{M}_*^\Theta); \quad G_{\underline{v}}(\mathbb{M}_*^\Theta)_{\langle \mathbb{F}_l^* \rangle} \curvearrowright \Psi_{\mathcal{F}_{\xi}({}^{\dagger} \mathcal{F}_{\underline{v}})} \end{aligned}$$

[cf. Proposition 3.1, (i); Proposition 3.3, (i); Corollary 3.5, (ii); Corollary 3.6, (ii)] gives rise to a  $p_{\underline{v}}$ -adic Frobenioid of monoid type  $\mathbb{Z}$  [cf. [FrdII], Example 1.1, (ii)]

$$\mathcal{F}_{\text{env}}^l(\mathbb{M}_*^\Theta); \quad \mathcal{F}_{\dagger \mathcal{F}_{\underline{v}}^\Theta, \alpha}; \quad \mathcal{F}_{\xi}(\mathbb{M}_*^\Theta); \quad \mathcal{F}_{\mathcal{F}_{\xi}({}^{\dagger} \mathcal{F}_{\underline{v}})}$$

whose *divisor monoid* associates to every object of  $\mathcal{B}^{\text{temp}}(G_{\underline{v}}(-))^0$  [where “ $(-)$ ” is  $\mathbb{M}_{*\blacktriangle}^{\Theta}$  or  $\mathbb{M}_*^\Theta$ ] a monoid isomorphic to  $\mathbb{N}$ . Moreover, each of these Frobenioids is

<!-- page 114 -->
equipped with a collection of *splittings* [cf. Proposition 3.1, (i); Proposition 3.3, (i); Corollary 3.5, (iii); Corollary 3.6, (iii)]. Also, we shall write

$$\begin{aligned} \mathcal{F}_{\text{env}}(\mathbb{M}_*^\Theta) & \stackrel{\text{def}}{=} \left\{ \mathcal{F}_{\text{env}}^l(\mathbb{M}_*^\Theta) \right\}_l; \quad \mathcal{F}_\dagger_{\mathcal{F}_v^\Theta} \stackrel{\text{def}}{=} \left\{ \mathcal{F}_\dagger_{\mathcal{F}_v^\Theta, \alpha} \right\}_\alpha \\ \mathcal{F}_{\text{gau}}(\mathbb{M}_*^\Theta) & \stackrel{\text{def}}{=} \left\{ \mathcal{F}_\xi(\mathbb{M}_*^\Theta) \right\}_\xi; \quad \mathcal{F}_{\mathcal{F}_{\text{gau}}^{(\dagger \mathcal{F}_v)}} \stackrel{\text{def}}{=} \left\{ \mathcal{F}_{\mathcal{F}_\xi(\dagger \mathcal{F}_v)} \right\}_\xi \end{aligned}$$

[cf. the notation of Proposition 3.1, (i); Proposition 3.3, (i); Corollary 3.5, (ii); Corollary 3.6, (ii)]. It follows immediately from the construction of the data “ $G_v(\mathbb{M}_*^\Theta) \curvearrowright \Psi_\dagger_{\mathcal{F}_v^\Theta, \alpha}$ ” [cf. Example 3.2, (i)] that one has a *tautological isomorphism of Frobenioids*

$${}^\dagger \mathcal{C}_v^\Theta \xrightarrow{\sim} \mathcal{F}_\dagger_{\mathcal{F}_v^\Theta, \alpha}$$

which is *compatible* with the associated *splittings* [cf. the discussion of [IUTchI], Example 3.2, (v)], and which we shall use to *identify* these two split Frobenioids. Thus, the isomorphisms of monoids in the bottom line of the third display of Corollary 3.6, (ii), may be interpreted as *isomorphisms of split Frobenioids*

$$\mathcal{F}_\dagger_{\mathcal{F}_v^\Theta, \alpha} \xrightarrow{\sim} \mathcal{F}_{\text{env}}^l(\mathbb{M}_*^\Theta) \xrightarrow{\sim} \mathcal{F}_\xi(\mathbb{M}_*^\Theta) \xrightarrow{\sim} \mathcal{F}_{\mathcal{F}_\xi(\dagger \mathcal{F}_v)}$$

[cf. Proposition 3.3, (i); Corollary 3.5, (iii); Corollary 3.6, (iii)] which are *compatible* with the subcategories

$$\mathcal{F}_{2l.\xi}(\mathbb{M}_*^\Theta) \subseteq \mathcal{F}_\xi(\mathbb{M}_*^\Theta); \quad \mathcal{F}_{\mathcal{F}_{2l.\xi}(\dagger \mathcal{F}_v)} \subseteq \mathcal{F}_{\mathcal{F}_\xi(\dagger \mathcal{F}_v)}$$

determined by the submonoids “ $\Psi_{2l.\xi}(-)$ ” [cf. Corollaries 3.5, (ii); 3.6, (ii)] and which yield *isomorphisms of collections of split Frobenioids*

$$\mathcal{F}_\dagger_{\mathcal{F}_v^\Theta} \xrightarrow{\sim} \mathcal{F}_{\text{env}}(\mathbb{M}_*^\Theta) \xrightarrow{\sim} \mathcal{F}_{\text{gau}}(\mathbb{M}_*^\Theta) \xrightarrow{\sim} \mathcal{F}_{\mathcal{F}_{\text{gau}}^{(\dagger \mathcal{F}_v)}}$$

[cf. the fourth display of Corollary 3.6, (ii)].

(iii) The *direct products* in which the submonoids  $\Psi_\xi(\mathbb{M}_*^\Theta)$  and  $\Psi_{\mathcal{F}_\xi(\dagger \mathcal{F}_v)}$  are constructed [cf. the second display of Corollary 3.5, (ii); the first display of Corollary 3.6, (ii)] determine *natural embeddings of categories* [cf. Remark 3.8.1 below]

$$\mathcal{F}_\xi(\mathbb{M}_*^\Theta) \hookrightarrow \prod_{|t| \in \mathbb{F}_l^*} \mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta)|_t; \quad \mathcal{F}_{\mathcal{F}_\xi(\dagger \mathcal{F}_v)} \hookrightarrow \prod_{|t| \in \mathbb{F}_l^*} ({}^\dagger \mathcal{C}_v^+)|_t$$

which *coincide* on the subcategories  $\mathcal{F}_{2l.\xi}(\mathbb{M}_*^\Theta) \subseteq \mathcal{F}_\xi(\mathbb{M}_*^\Theta)$ ,  $\mathcal{F}_{\mathcal{F}_{2l.\xi}(\dagger \mathcal{F}_v)} \subseteq \mathcal{F}_{\mathcal{F}_\xi(\dagger \mathcal{F}_v)}$ . We shall write [cf. Remark 3.8.1 below]

$$\begin{aligned} \mathcal{F}_{\text{gau}}(\mathbb{M}_*^\Theta) & \hookrightarrow \mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta)_{\mathbb{F}_l^*} \stackrel{\text{def}}{=} \prod_{|t| \in \mathbb{F}_l^*} \mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta)|_t \\ \mathcal{F}_{\mathcal{F}_{\text{gau}}^{(\dagger \mathcal{F}_v)}} & \hookrightarrow ({}^\dagger \mathcal{C}_v^+)_{\mathbb{F}_l^*} \stackrel{\text{def}}{=} \prod_{|t| \in \mathbb{F}_l^*} ({}^\dagger \mathcal{C}_v^+)|_t \end{aligned}$$

<!-- page 115 -->
for the *collections of embeddings of categories* obtained by allowing  $\xi$  to vary. These embeddings may be thought of as “**Gaussian distributions**” and are depicted in Fig. 3.3 below. In this context, it is useful to observe that we also have *natural diagonal embeddings of categories*, i.e., “**constant distributions**” [cf. Remark 3.8.1 below]

$$\begin{aligned} \mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta) &\xrightarrow{\sim} \mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta)_{\langle \mathbb{F}_l^* \rangle} \hookrightarrow \mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta)_{\mathbb{F}_l^*} = \prod_{|t| \in \mathbb{F}_l^*} \mathcal{F}_{\text{cns}}^+(\mathbb{M}_*^\Theta)|_t \\ {}^\dagger \mathcal{C}_{\underline{v}}^+ &\xrightarrow{\sim} ({}^\dagger \mathcal{C}_{\underline{v}}^+)_{\langle \mathbb{F}_l^* \rangle} \hookrightarrow ({}^\dagger \mathcal{C}_{\underline{v}}^+)_{\mathbb{F}_l^*} = \prod_{|t| \in \mathbb{F}_l^*} ({}^\dagger \mathcal{C}_{\underline{v}}^+)|_t \end{aligned}$$

— where the “ $\xrightarrow{\sim}$ ’s” denote the tautological isomorphisms — cf. the discussion [and notational conventions!] of [IUTchI], Example 5.4, (i); [IUTchI], Fig. 5.1.

![Fig. 3.3 (picture of the figure from the PDF)](figures/IUTch-II/p115-fig-3.3.png)

Fig. 3.3: Gaussian distribution

**Remark 3.8.1.** In the present series of papers, we follow the convention [cf. [IUTchI], §0] that an “isomorphism of categories” is to be understood as an isomorphism class of equivalences of categories. On the other hand, in the context of the discussion of Frobenioids in Definition 3.8, in order to obtain a *precise “Frobenioid-theoretic translation”* of the results obtained so far [in the language of monoids] that involve the phenomenon of **conjugate synchronization** [cf. Remark 3.5.2; the discussion of Remark 3.8.3 below], one is obliged to consider the various Frobenioids indexed by a subscript “ $|t| \in |\mathbb{F}_l|$ ” as being determined up to an *isomorphism of the identity functor* — i.e., corresponding to an “*inner automorphism*” in the context of Corollaries 3.5, (i); 3.6, (i) — which is **independent** of  $|t| \in |\mathbb{F}_l|$ . In particular, when there is a danger of confusion, perhaps the simplest approach is to resort to the original “*monoid-theoretic formulations*” of Corollaries 3.5, 3.6.

<!-- page 116 -->
**Remark 3.8.2.** At this point, it is of interest to pause to discuss the relationship between the theory of the present §3 and the theories of  $\mathbb{F}_l^{\times \pm}$ -symmetry [cf. [IUTchI], §6] and  $\mathbb{F}_l^*$ -symmetry [cf. [IUTchI], §4, §5] developed in [IUTchI].]

(i) First of all, the construction algorithms for the **Gaussian monoids** discussed in Corollaries 3.5, (ii); 3.6, (ii), as well as for the closely relating **splittings** discussed in Corollaries 3.5, (iii); 3.6, (iii), involve **restriction** to the decomposition groups of torsion points indexed [via a functorial algorithm] by *profinite conjugacy classes of cusps* [cf. Corollary 2.4, (ii)] which are subject to a certain  $\mathbb{F}_l^{\times \pm}$ -symmetry [cf. Corollary 2.4, (iii)]. This  $\mathbb{F}_l^{\times \pm}$ -symmetry may be thought of as the restriction, to the portion labeled by the valuation  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  under consideration, of the  $\mathbb{F}_l^{\times \pm}$ -symmetry [cf. [IUTchI], Proposition 6.8, (i)] associated to a  $\mathcal{D}\text{-}\Theta^{\pm \text{ell}}$ -Hodge theater [cf. Remark 2.6.2, (i)]. From the point of view of the issue of “*which portion of the original once-punctured elliptic curve over a number field  $X_F$*  [cf. [IUTchI], Definition 3.1] is involved”, this theory of split Gaussian monoids revolves around various *labeled* [i.e., by elements of copies of  $\mathbb{F}_l$  or  $|\mathbb{F}_l|$ ] *copies of the local Frobenioids at  $\underline{v}$  of the mono-analyticizations of the  $\mathcal{F}$ -prime-strips* that appear in a  $\mathcal{D}\text{-}\Theta^{\pm \text{ell}}$ -Hodge theater — cf. the various **natural embeddings** discussed in Definition 3.8, (iii) — i.e., more concretely, copies of the portion of the pair “ $G_{\underline{v}}(\Pi_{\underline{v}}) \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\geq}$ ” determined by a certain submonoid of  $\mathcal{O}_{F_{\underline{v}}}^{\geq}$ . Finally, we recall that after one executes these construction algorithms for split Gaussian monoids and observes the  $\mathbb{F}_l^{\times \pm}$ -symmetry discussed above, one may then form *holomorphic or mono-analytic processions*, indexed by subsets of  $|\mathbb{F}_l|$ , as discussed in [IUTchI], Proposition 6.9, (i), (ii).

(ii) On the other hand, by applying the algorithm of [IUTchI], Proposition 6.7, one may pass to the local portion at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  of a  $\mathcal{D}\text{-}\Theta\text{NF-Hodge theater}$ . At the level of *labels*, this amounts to *removing the label  $0 \in |\mathbb{F}_l|$  and identifying this label with the complement of  $0$  in  $|\mathbb{F}_l|$* , i.e., with  $\mathbb{F}_l^*$  — cf. the *assignment*

$$“0, \succ \mapsto >”$$

of  $\mathcal{D}$ -prime-strips discussed in [IUTchI], Proposition 6.7. At the level of *local Frobenioids* at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  [i.e., copies of the pair “ $\Pi_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\geq}$ ”] corresponding to these labels, this assignment may be thought of as corresponding to the *isomorphisms of monoids* “ $\Psi_{\text{cns}}(\mathbb{M}_*^{\Theta})_0 \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta})_{\langle \mathbb{F}_l^* \rangle}$ ” and “ $(\Psi_{\dagger \mathcal{C}_{\underline{v}}})_0 \xrightarrow{\sim} (\Psi_{\dagger \mathcal{C}_{\underline{v}}})_{\langle \mathbb{F}_l^* \rangle}$ ” discussed in the first displays of Corollaries 3.5, (iii); 3.6, (iii). This newly obtained situation involving the local portion at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  of a  $\mathcal{D}\text{-}\Theta\text{NF-Hodge theater}$  admits an  $\mathbb{F}_l^*$ -symmetry [cf. [IUTchI], Proposition 4.9, (i)] — cf. the discussion of the  $\mathbb{F}_l^{\times \pm}$ -symmetry in the situation of (i). As we shall see in §4 below, at least at the level of **value groups**, this newly obtained situation involving  $\mathbb{F}_l^*$ -symmetries is well-suited to relating the theory of the present §3 at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  to the **valuations**  $\in \underline{\mathbb{V}}^{\text{good}}$ , as well as to the **global theory** of [IUTchI], §5. This global theory satisfies the crucial property that it allows one to *relate the multiplicative and additive structures of a global number field* [cf. the discussion of [IUTchI], Remark 4.3.2; [IUTchI], Remark 6.12.5, (ii)]. Finally, starting from this newly obtained situation, one may proceed to form *holomorphic or mono-analytic processions*, indexed by subsets of  $\mathbb{F}_l^*$ , as discussed in [IUTchI], Proposition 4.11, (i), (ii), which are **compatible** [cf. [IUTchI], Proposition 6.9, (iii)] *with the “ $|\mathbb{F}_l|$ -processions”* discussed in (i).

<!-- page 117 -->
**Remark 3.8.3.** One central theme of the theory of the present §3 is the **application** of the phenomenon of **conjugate synchronization** [cf. Remark 3.5.2], which plays a fundamental role in the theory of the group-theoretic version of Hodge-Arakelov-theoretic evaluation of the theta function developed in §2. Thus, it is of interest to pause to discuss *precisely what was gained* in the present §3 by applying the conjugate synchronization obtained in §2.

(i) We begin our discussion by reviewing the following *direct technical consequences* of the conjugate synchronization discussed in Remark 3.5.2:

(a) the isomorphisms of monoids

$$\Psi_{\text{cns}}(\mathbb{M}_*^\Theta)|_{t_1|} \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)|_{t_2|}; \quad (\Psi_{\dagger \mathcal{C}_v})|_{t_1|} \xrightarrow{\sim} (\Psi_{\dagger \mathcal{C}_v})|_{t_2|}; \quad (\Psi_{\dagger \mathcal{C}_v})|_{t_1|} \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)|_{t_1|}$$

— where  $|t|, |t_1|, |t_2| \in |\mathbb{F}_l|$ ; the third isomorphism is well-defined up to an inner automorphism indeterminacy that is **independent of**  $|t|$  — discussed in Corollaries 3.5, (i); 3.6, (i);

(b) the construction of well-defined **diagonal submonoids**

$$\Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_{\langle |\mathbb{F}_l| \rangle} \subseteq \prod_{|t| \in |\mathbb{F}_l|} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)|_t|; \quad \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_{\langle \mathbb{F}_l^* \rangle} \subseteq \prod_{|t| \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)|_t|$$

in Corollary 3.5, (i), and the corresponding *diagonal embeddings of categories* — i.e., “*constant distributions*” — discussed in Definition 3.8, (iii);

(c) the well-defined **isomorphisms of monoids**

$$\Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_0 \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{M}_*^\Theta)_{\langle \mathbb{F}_l^* \rangle}; \quad (\Psi_{\dagger \mathcal{C}_v})_0 \xrightarrow{\sim} (\Psi_{\dagger \mathcal{C}_v})_{\langle \mathbb{F}_l^* \rangle}$$

of Corollaries 3.5, (iii); 3.6, (iii);

(d) the restriction to the **units** of the [composite] isomorphism of monoids

$$\Psi_{\dagger \mathcal{F}_v^\Theta, \alpha} \xrightarrow{\sim} \Psi_{\mathcal{F}_\xi}(\dagger \underline{\mathcal{F}_v})$$

that appears in the third display of Corollary 3.6, (ii) [cf. also Fig. 3.1; the discussion of Remark 3.6.2, (i)].

Here, we observe that (b) and (c) may be thought of as *formal consequences* of (a), while (d) may be thought of as an *alternate formulation* of the portion of (a) concerning the units in the case of  $|t| \in \mathbb{F}_l^*$ . Moreover, as discussed in Remark 3.6.2, (iii), ultimately, in the present series of papers, we shall be interested in composing the  **$\Theta$ -link** with the composite of the arrows “ $\implies$ ”, “ $\downarrow$ ”, and “ $\Leftarrow$ ” of Fig. 3.1 — i.e., with the isomorphism of monoids that appears in the display of (d). Indeed, from the point of view of the theory of the present series of papers,

our *main application* [cf. §4 below] of the **conjugate synchronization** discussed in Remark 3.5.2 will consist precisely of the **isomorphism of units** of (d), in the context of composition with the  **$\Theta$ -link** — cf. the “**coricity of**  $\mathcal{O}^\times$ ” given in [IUTchI], Corollary 3.7, (iii).

<!-- page 118 -->
Finally, in this context, we recall that the *isomorphisms of monoids* that appear in the  $\Theta$ -link or in the third display of Corollary 3.6, (ii), only make sense if one works with **post-anabelian** *abstract monoids/Frobenioids* — i.e., with “*Frobenius-like*” *structures* [cf. the discussion of Remark 3.6.2, (i), (ii)].

(ii) In [IUTchIII], it will be of central importance to consider the theory of the present paper in the context of the **log-wall** [i.e., the situation considered in [AbsTopIII]]. In the context of the **log-wall**, it will be of fundamental importance to construct versions of the various *Frobenioid-theoretic theta and Gaussian monoids* that appeared in the discussion at the end of (i) that are capable of “*penetrating the log-wall*” [cf. the discussion of [AbsTopIII], §I4] — i.e., to construct *étale-like* versions of these *Frobenioid-theoretic theta and Gaussian monoids*, by availing oneself of the *right-hand portion* of Fig. 3.1. Now to pass from these Frobenioid-theoretic monoids to their étale-like counterparts, one must apply **Kummer theory** — cf. the arrow “ $\implies$ ” of Fig. 3.1. Moreover, in order to apply Kummer theory, one must avail oneself of the **cyclotomes** contained in [i.e., the torsion subgroups of] the various groups of units of the relevant monoids. It is at this point that it is necessary to apply, in the fashion discussed in (i), the **conjugate synchronization** discussed in Remark 3.5.2 in an *essential way*. That is to say, if one is in a situation in which one cannot avail oneself of this conjugate synchronization, then it follows from the **distinct, unrelated** nature of the **basepoints** on either side of the **log-wall** [cf. the discussion of Remark 3.6.3, (i)] that

one may only construct *diagonal embeddings* of either submonoids of *Galois-invariants* or sets of *Galois-orbits* of the various *constant monoids* [i.e., “ $\Psi_{\text{cns}}$ ”] involved.

On the other hand, such Galois-invariants or Galois-orbits are clearly *insufficient* for conducting *Kummer theory* [cf. [IUTchIII], Remark 1.5.1, (ii), for a discussion of a related topic]. Moreover, the operation of passing to sets of Galois-orbits *fails to be compatible with the ring structure* — e.g., the **additive structure** — on [the formal union with “ $\{0\}$ ” of] the various constant monoids. Such an incompatibility is unacceptable in the context of the theory of the present series of papers since it is impossible to develop the theory of the **log-wall** [cf. [AbsTopIII]; [IUTchIII]] without applying the ring structure within each Hodge theater [cf. the discussion of Remark 3.6.4, (i)].

(iii) As discussed at the beginning of §1, the problem of giving an **explicit description** of what **one** *arithmetic holomorphic structure* looks like from the point of view of a **distinct** *arithmetic holomorphic structure* that is only related to the original arithmetic holomorphic structure via some mono-analytic core is one of the central themes of the theory of the present series of papers. The phenomenon of *conjugate synchronization* as discussed in (i) and (ii) above, as well as the closely related phenomenon of *mono-theta-theoretic cyclotomic rigidity* [cf. the discussion of Remark 3.6.5, (ii)], may be thought of as particular instances of this general theme. Indeed, from the point of view of classical discussions of scheme-theoretic arithmetic geometry,

*the “natural isomorphisms” that exist between various cyclotomes that appear in a discussion are typically taken for granted*

<!-- page 119 -->
— i.e., typically no attention is given to the issue of devising *explicit, intrinsic reconstruction algorithms* for these “natural isomorphisms” between cyclotomes.

<!-- page 120 -->
## Section 4: Global Gaussian Frobenioids

In the present §4, we generalize the theory of **Gaussian monoids**, developed in §3 in the case of *bad  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$* , first to the case of **nonarchimedean** and **archimedean good  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$**  and then to the **global** case. One important feature of these generalizations, especially in the global case, is the theme of *compatibility* with the theory of  $\Theta\text{NF-}$  (respectively,  $\Theta^{\pm\text{ell-}}$ ) **Hodge theaters** — and, in particular, the  $\mathbb{F}_l^{*-}$  (respectively,  $\mathbb{F}_l^{\times \pm}$ ) **symmetries** of such Hodge theaters — developed in [IUTchI], §4, §5 (respectively, [IUTchI], §6).

In the following discussion, we assume that we have been given *initial  $\Theta$ -data* as in [IUTchI], Definition 3.1. We begin our discussion by considering *good nonarchimedean  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$* .

**Proposition 4.1. (Group-theoretic Gaussian Monoids at Good Nonarchimedean Primes)** *Let  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$ . In the notation of [IUTchI], Definition 3.1, (e), (f), write*

$$\Pi_{\underline{v}} \stackrel{\text{def}}{=} \Pi_{\underline{X}_{\underline{v}}} \subseteq \Pi_{\underline{v}}^\pm \stackrel{\text{def}}{=} \Pi_{\underline{X}_{\underline{v}}} \subseteq \Pi_{\underline{v}}^{\text{cor}} \stackrel{\text{def}}{=} \Pi_{C_{\underline{v}}}$$

[cf. Definition 2.3, (i), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ] — so  $\Pi_{\underline{v}}^\pm/\Pi_{\underline{v}} \cong \mathbb{Z}/l\mathbb{Z}$  [cf. the discussion preceding [IUTchI], Definition 1.1],  $\Pi_{\underline{v}}^{\text{cor}}/\Pi_{\underline{v}}^\pm \cong \mathbb{F}_l^{\times \pm}$ ;

$$\Pi_{\underline{v}} \twoheadrightarrow G_{\underline{v}}(\Pi_{\underline{v}}), \quad \Pi_{\underline{v}}^\pm \twoheadrightarrow G_{\underline{v}}(\Pi_{\underline{v}}^\pm), \quad \Pi_{\underline{v}}^{\text{cor}} \twoheadrightarrow G_{\underline{v}}(\Pi_{\underline{v}}^{\text{cor}})$$

for the quotients — which admit natural isomorphisms  $G_{\underline{v}}(\Pi_{\underline{v}}) \xrightarrow{\sim} G_{\underline{v}}(\Pi_{\underline{v}}^\pm) \xrightarrow{\sim} G_{\underline{v}}(\Pi_{\underline{v}}^{\text{cor}}) \xrightarrow{\sim} G_{\underline{v}}$  — determined by the natural surjections to  $G_{\underline{v}}; \Delta_{\underline{v}}, \Delta_{\underline{v}}^\pm, \Delta_{\underline{v}}^{\text{cor}}$  for the respective kernels of these quotients. Also, we recall that  $\Pi_{\underline{v}}^\pm, \Pi_{\underline{v}}^{\text{cor}}, G_{\underline{v}}(\Pi_{\underline{v}}), G_{\underline{v}}(\Pi_{\underline{v}}^\pm),$  and  $G_{\underline{v}}(\Pi_{\underline{v}}^{\text{cor}})$  may be **reconstructed algorithmically** [cf. [IUTchI], Corollary 1.2, and its proof; [AbsAnab], Lemma 1.3.8] from the topological group  $\Pi_{\underline{v}}$ .

(i) **(Constant Monoids)** *The functorial group-theoretic algorithm of [AbsTopIII], Corollary 1.10, (b) [cf. also the discussion of Remark 1.11.5, (i), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ; the discussion of “ $\mathbb{M}_v(-)$ ” in [IUTchI], Definition 5.2, (v)] yields a **functorial group-theoretic algorithm** in the topological group  $G_{\underline{v}}$  for constructing the **ind-topological submonoid** [which is naturally isomorphic to  $\mathcal{O}_{F_{\underline{v}}}^{\geq}$ ]*

$$\Psi_{\text{cns}}(G_{\underline{v}}) \subseteq \varinjlim_J H^1(J, \mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}))$$

— where  $J$  ranges over the open subgroups of  $G_{\underline{v}}; \mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}})$  is as in [AbsTopIII], Corollary 1.10, (b) — equipped with its natural  $G_{\underline{v}}$ -action. In particular, we obtain a functorial group-theoretic algorithm in the topological group  $\Pi_{\underline{v}}$  for constructing the ind-topological submonoid

$$\begin{aligned} \Psi_{\text{cns}}(\Pi_{\underline{v}}) & \stackrel{\text{def}}{=} \Psi_{\text{cns}}(G_{\underline{v}}(\Pi_{\underline{v}})) \subseteq \varinjlim_J H^1(G_{\underline{v}}(\Pi_{\underline{v}})|_J, \mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}(\Pi_{\underline{v}}))) \\ & \subseteq \varinjlim_J H^1(\Pi_{\underline{v}}^\pm|_J, \mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}(\Pi_{\underline{v}}))) \subseteq \varinjlim_J H^1(\Pi_{\underline{v}}|_J, \mu_{\widehat{\mathbb{Z}}}(G_{\underline{v}}(\Pi_{\underline{v}}))) \end{aligned}$$

<!-- page 121 -->
— where  $J$  ranges over the open subgroups of  $G_{\underline{v}}(\Pi_{\underline{v}})$  — equipped with its natural  $G_{\underline{v}}(\Pi_{\underline{v}})$ -action [cf. Proposition 3.1, (ii), in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ].

(ii) **(Mono-analytic Semi-simplifications)** The functorial algorithm discussed in [IUTchI], Example 3.5, (iii), for constructing “ $(\mathbb{R}_{\geq 0}^+)_{\underline{v}}$ ” [cf. also [AbsTopIII], Proposition 5.8, (iii)] yields a **functorial group-theoretic algorithm** in the topological group  $G_{\underline{v}}$  for constructing a **topological monoid**  $\mathbb{R}_{\geq 0}(G_{\underline{v}})$  equipped with a **natural isomorphism**

$$\Psi_{\text{cns}}^{\mathbb{R}}(G_{\underline{v}}) \stackrel{\text{def}}{=} (\Psi_{\text{cns}}(G_{\underline{v}})/\Psi_{\text{cns}}(G_{\underline{v}})^{\times})^{\text{rlf}} \quad \xrightarrow{\sim} \mathbb{R}_{\geq 0}(G_{\underline{v}})$$

— where the superscript “ $\times$ ” denotes the submonoid of units; the superscript “rlf” denotes the realification [which is isomorphic to  $\mathbb{R}_{\geq 0}$ ] of the monoid in parentheses [which is isomorphic to  $\mathbb{Q}_{\geq 0}$ ] — and a **distinguished element**

$$\log^{G_{\underline{v}}}(p_{\underline{v}}) \in \mathbb{R}_{\geq 0}(G_{\underline{v}})$$

— i.e., the element “ $\log_{\Phi}^{\mathcal{D}}(p_{\underline{v}})$ ” of [IUTchI], Example 3.5, (iii). Write

$$\Psi_{\text{cns}}^{\text{ss}}(G_{\underline{v}}) \stackrel{\text{def}}{=} \Psi_{\text{cns}}(G_{\underline{v}})^{\times} \times \mathbb{R}_{\geq 0}(G_{\underline{v}})$$

— which we shall think of as a sort of “**semi-simplified version**” of  $\Psi_{\text{cns}}(G_{\underline{v}})$ . Also, just as in (i), we shall abbreviate notation that denotes a dependence on “ $G_{\underline{v}}(\Pi_{\underline{v}})$ ” [e.g., a “ $G_{\underline{v}}(\Pi_{\underline{v}})$ ” in parentheses] by means of notation that denotes a dependence on “ $\Pi_{\underline{v}}$ ”.

(iii) **(Labels,  $\mathbb{F}_l^{\times \pm}$ -Symmetries, and Conjugate Synchronization)** Let  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{v}}) \stackrel{\text{def}}{=} \text{LabCusp}^{\pm}(\mathcal{B}(\Pi_{\underline{v}})^0)$  [cf. [IUTchI], Definition 6.1, (iii)]. In the following, we shall use analogous conventions to the conventions introduced in Corollary 3.5 concerning **subscripted labels**. Then if we think of the **cuspidal inertia groups**  $\subseteq \Pi_{\underline{v}}$  corresponding to  $t$  as subgroups of cuspidal inertia groups of  $\Pi_{\underline{v}}^\pm$  [cf. Remark 2.3.1, in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ], then the  $\Delta_{\underline{v}}^\pm$ -outer action of  $\mathbb{F}_l^{\times \pm} \cong \Delta_{\underline{v}}^{\text{cor}}/\Delta_{\underline{v}}^\pm$  on  $\Pi_{\underline{v}}^\pm$  [cf. Corollary 2.4, (iii), in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ] induces **isomorphisms** between the pairs

$$G_{\underline{v}}(\Pi_{\underline{v}})_t \curvearrowright \Psi_{\text{cns}}(\Pi_{\underline{v}})_t$$

— consisting of a **labeled ind-topological monoid** equipped with the action of a **labeled topological group** — for **distinct**  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{v}})$ . We shall refer to these isomorphisms as  $[\mathbb{F}_l^{\times \pm}\text{-}]$ **symmetrizing isomorphisms** [cf. Remark 3.5.2, in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ]. These symmetrizing isomorphisms determine **diagonal submonoids**

$$\Psi_{\text{cns}}(\Pi_{\underline{v}})_{\langle |\mathbb{F}_l| \rangle} \subseteq \prod_{|t| \in |\mathbb{F}_l|} \Psi_{\text{cns}}(\Pi_{\underline{v}})_{|t|}; \quad \Psi_{\text{cns}}(\Pi_{\underline{v}})_{\langle \mathbb{F}_l^* \rangle} \subseteq \prod_{|t| \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\Pi_{\underline{v}})_{|t|}$$

of the respective product monoids compatible with the respective actions by subscripted versions of  $G_{\underline{v}}(\Pi_{\underline{v}})$  [cf. the discussion of Corollary 3.5, (i), in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ], as well as an **isomorphism of ind-topological monoids**

$$\Psi_{\text{cns}}(\Pi_{\underline{v}})_0 \xrightarrow{\sim} \Psi_{\text{cns}}(\Pi_{\underline{v}})_{\langle \mathbb{F}_l^* \rangle}$$

<!-- page 122 -->
compatible with the respective actions by subscripted versions of  $G_{\underline{v}}(\Pi_{\underline{v}})$  [cf. Corollary 3.5, (iii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ].

(iv) **(Theta and Gaussian Monoids)** Relative to the notational conventions discussed at the end of (ii), let us write

$$\Psi_{\text{env}}(\Pi_{\underline{v}}) \stackrel{\text{def}}{=} \Psi_{\text{cns}}(\Pi_{\underline{v}})^{\times} \times \left\{ \mathbb{R}_{\geq 0} \cdot \log^{\Pi_{\underline{v}}}(p_{\underline{v}}) \cdot \log^{\Pi_{\underline{v}}}(\underline{\Theta}) \right\}$$

— where the notation “ $\log^{\Pi_{\underline{v}}}(p_{\underline{v}}) \cdot \log^{\Pi_{\underline{v}}}(\underline{\Theta})$ ” is to be understood as a **formal symbol** [cf. the discussion of [IUTchI], Example 3.3, (ii)] — and

$$\begin{aligned} \Psi_{\text{gau}}(\Pi_{\underline{v}}) &\stackrel{\text{def}}{=} \Psi_{\text{cns}}(\Pi_{\underline{v}})_{\langle \mathbb{F}_l^* \rangle}^{\times} \times \left\{ \mathbb{R}_{\geq 0} \cdot \left( \dots, j^2 \cdot \log^{\Pi_{\underline{v}}}(p_{\underline{v}}), \dots \right) \right\} \\ &\subseteq \prod_{j \in \mathbb{F}_l^*} \Psi_{\text{cns}}^{\text{ss}}(\Pi_{\underline{v}})_j = \prod_{j \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\Pi_{\underline{v}})_j^{\times} \times \mathbb{R}_{\geq 0}(\Pi_{\underline{v}})_j \end{aligned}$$

— where, by abuse of notation, we also write “ $j$ ” for the natural number  $\in \{1, \dots, l^*\}$  determined by an element  $j \in \mathbb{F}_l^*$ . In particular, [cf. (i), (ii), (iii)] we obtain a **functorial group-theoretic algorithm** in the topological group  $\Pi_{\underline{v}}$  for constructing the **theta monoid**  $\Psi_{\text{env}}(\Pi_{\underline{v}})$  and the **Gaussian monoid**  $\Psi_{\text{gau}}(\Pi_{\underline{v}})$ , equipped with their [evident] natural  $G_{\underline{v}}(\Pi_{\underline{v}})$ -actions and splittings, as well as the **formal evaluation isomorphism** [cf. Corollary 3.5, (ii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ]

$$\begin{aligned} \Psi_{\text{env}}(\Pi_{\underline{v}}) &\xrightarrow{\sim} \Psi_{\text{gau}}(\Pi_{\underline{v}}) \\ \log^{\Pi_{\underline{v}}}(p_{\underline{v}}) \cdot \log^{\Pi_{\underline{v}}}(\underline{\Theta}) &\mapsto \left( \dots, j^2 \cdot \log^{\Pi_{\underline{v}}}(p_{\underline{v}}), \dots \right) \end{aligned}$$

— which restricts to the identity on the respective copies of “ $\Psi_{\text{cns}}(\Pi_{\underline{v}})^{\times}$ ” and is **compatible** with the respective natural actions of  $G_{\underline{v}}(\Pi_{\underline{v}})$  as well as with the natural splittings on the domain and codomain.

*Proof.* The various assertions of Proposition 4.1 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

### **Remark 4.1.1.**

(i) Proposition 4.1 may be thought of as a sort of “**easy**” **formal generalization** of much of the theory of §2, §3 — more precisely, the portion constituted by Proposition 3.1 and Corollaries 2.4, 3.5 — to the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$ . By comparison to the corresponding portion of the theory of §2, §3, this generalization is somewhat **tautological** and, for the most part, “vacuous”. As we shall see later, the reason for considering this formal generalization to  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$  is that it allows one to “**globalize**” the theory of §2, §3, i.e., by gluing together the theories at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  and  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ .

(ii) The symmetrizing isomorphisms of Proposition 4.1, (iii), constitute the analogue at  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$  of the **conjugate synchronization** at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  discussed in Corollary 3.5, (i); Remark 3.5.2. In this context, it is perhaps most

<!-- page 123 -->
natural to think of the “*copies of  $G_{\underline{v}}(\Pi_{\underline{v}})$  labeled by  $t \in \text{LabCusp}^{\pm}(\Pi_{\underline{v}})$* ” as the quotients

$$D_t/I_t$$

— where  $I_t$  is a **cuspidal inertia group**  $\subseteq \Pi_{\underline{v}}$  corresponding to  $t$ ;  $D_t$  is the corresponding **decomposition group**  $\subseteq \Pi_{\underline{v}}$  [i.e., the *normalizer*, or, equivalently, the commensurator, of  $I_t$  in  $\Pi_{\underline{v}}$  — cf., e.g., [AbsSect], Theorem 1.3, (ii)]; we think of  $D_t/I_t$  as being equipped with the isomorphism  $D_t/I_t \xrightarrow{\sim} G_{\underline{v}}(\Pi_{\underline{v}})$  induced by the natural surjection  $\Pi_{\underline{v}} \rightarrow G_{\underline{v}}(\Pi_{\underline{v}})$ .

(iii) One may also formulate an easy *tautological* formal analogue at  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \bigcap \underline{\mathbb{V}}^{\text{non}}$  of the *multiradiality* and *uniradiality* assertions of Proposition 3.4, Corollary 3.7 at  $\underline{v} \in \underline{\mathbb{V}}$ . For instance,

- (a) the construction of the monoids  $\Psi_{\text{cns}}(\Pi_{\underline{v}})$  [cf. Proposition 4.1, (i)] is **uniradial** [cf. Proposition 3.4, (ii)], while
- (b) the construction of the monoids  $\Psi_{\text{cns}}^{\text{ss}}(\Pi_{\underline{v}})$ ,  $\Psi_{\text{env}}(\Pi_{\underline{v}})$ , and  $\Psi_{\text{gau}}(\Pi_{\underline{v}})$  [cf. Proposition 4.1, (ii), (iv)], as well as of the isomorphism  $\Psi_{\text{env}}(\Pi_{\underline{v}}) \xrightarrow{\sim} \Psi_{\text{gau}}(\Pi_{\underline{v}})$  [cf. Proposition 4.1, (iv)], is **multiradial**.

We leave the routine details to the reader. Ultimately, in the present series of papers [cf., especially, the theory of [IUTchIII]], we shall be interested in a **global analogue** of the theory of multiradiality and uniradiality developed in §1, §3 at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . This global analogue will “specialize” to the theory of §1, §3 at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  and to the formal analogue just discussed [i.e., (a), (b)] at  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \bigcap \underline{\mathbb{V}}^{\text{non}}$ .

**Proposition 4.2. (Frobenioid-theoretic Gaussian Monoids at Good Nonarchimedean Primes)** *We continue to use the notation of Proposition 4.1. Let  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$  be a  $p_{\underline{v}}$ -adic Frobenioid that appears in a  $\Theta$ -Hodge theater  ${}^{\dagger}\mathcal{H}\mathcal{T}^{\Theta} = (\{{}^{\dagger}\underline{\mathcal{F}}_{\underline{w}}\}_{\underline{w} \in \underline{\mathbb{V}}}, {}^{\dagger}\mathfrak{F}_{\text{mod}}^{|\dagger|})$  [cf. [IUTchI], Definition 3.6] — cf., for instance, the Frobenioid “ $\underline{\mathcal{F}}_{\underline{v}} = C_{\underline{v}}$ ” of [IUTchI], Example 3.3, (i); here, we assume [for simplicity] that the base category of  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$  is equal to  $\mathcal{B}^{\text{temp}}({}^{\dagger}\Pi_{\underline{v}})^0$ , and we denote by means of a “ ${}^{\dagger}$ ” the various topological groups associated to  ${}^{\dagger}\Pi_{\underline{v}}$  that correspond to the topological groups associated to  $\Pi_{\underline{v}}$  in Proposition 4.1. Write*

$$G_{\underline{v}}({}^{\dagger}\Pi_{\underline{v}}) \curvearrowright \Psi_{\{}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}}$$

for the ind-topological monoid  $\Psi_{\{}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}}$  equipped with a continuous  $G_{\underline{v}}({}^{\dagger}\Pi_{\underline{v}})$ -action determined, up to **inner automorphism** [i.e., up to an automorphism arising from an element of  ${}^{\dagger}\Pi_{\underline{v}}$ ], by  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$  [cf. the construction of “ $\Psi_{\mathcal{C}_{\underline{v}}}$ ” in Example 3.2, (ii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ; the discussion of “ ${}^{\text{ad}} \mathbb{M}_v$ ” in [IUTchI], Definition 5.2, (vi); the discussion of [AbsTopIII], Remark 3.1.1] and

$${}^{\dagger}G_{\underline{v}} \curvearrowright \Psi_{\{}^{\dagger}\mathcal{F}_{\underline{v}}^{+}}$$

for the ind-topological monoid  $\Psi_{\{}^{\dagger}\mathcal{F}_{\underline{v}}^{+}}$  equipped with a continuous  ${}^{\dagger}G_{\underline{v}}$ -action determined, up to **inner automorphism** [i.e., up to an automorphism arising from an

<!-- page 124 -->
element of  ${}^\dagger G_{\underline{v}}$ ], by the portion indexed by  $\underline{v}$  of the  $\mathcal{F}^+$ -prime-strip  $\{{}^\dagger \mathcal{F}_{\underline{w}}^+\}_{w \in \underline{\mathbb{V}}}$  determined by the  $\Theta$ -Hodge theater  ${}^\dagger \mathcal{H} \mathcal{T}^\Theta$  [cf. [IUTchI], Definition 3.6; [IUTchI], Definition 5.2, (ii)].

(i) (Constant Monoids) *There exists a unique  $G_{\underline{v}}({}^\dagger \Pi_{\underline{v}})$ -equivariant isomorphism of monoids* [cf. Proposition 3.3, (ii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ; the discussion of “ ${}^\dagger \mathbb{M}_v$ ” in [IUTchI], Definition 5.2, (vi)]

$$\Psi_{{}^\dagger \underline{\mathcal{F}}_{\underline{v}}}^+ \xrightarrow{\sim} \Psi_{\text{cns}}({}^\dagger \Pi_{\underline{v}})$$

— cf. Remark 1.11.1, (i), (a); [AbsTopIII], Proposition 3.2, (iv).

(ii) (Mono-analytic Semi-simplifications) *There exists a unique  ${}^\dagger G_{\underline{v}}$ -equivariant  $\hat{\mathbb{Z}}^\times$ -orbit of isomorphisms of topological groups*

$$\Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^\times \xrightarrow{\sim} \Psi_{\text{cns}}({}^\dagger G_{\underline{v}})^\times$$

— cf. Remark 1.11.1, (i), (b); [AbsTopIII], Proposition 3.3, (ii) — as well as a unique isomorphism of monoids

$$\Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^{\mathbb{R}} \stackrel{\text{def}}{=} (\Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+} / \Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^\times)^{\text{rlf}} \xrightarrow{\sim} \Psi_{\text{cns}}^{\mathbb{R}}({}^\dagger G_{\underline{v}})$$

that maps the distinguished element of  $\Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^{\mathbb{R}}$  determined by the unique generator of  $\Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+} / \Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^\times$  to the distinguished element of  $\Psi_{\text{cns}}^{\mathbb{R}}({}^\dagger G_{\underline{v}})$  determined by  $\log^{{}^\dagger G_{\underline{v}}}(p_{\underline{v}}) \in \mathbb{R}_{\geq 0}({}^\dagger G_{\underline{v}})$  [cf. Proposition 4.1, (ii)]. In particular, one may define a “semi-simplified version”  $\Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^{\text{ss}} \stackrel{\text{def}}{=} \Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^\times \times \Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^{\mathbb{R}}$  of  $\Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}$ ; the isomorphisms discussed above determine a natural poly-isomorphism of ind-topological monoids

$$\Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^{\text{ss}} \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}}({}^\dagger G_{\underline{v}})$$

[cf. Proposition 4.1, (ii)] that is compatible with the natural splittings on the domain and codomain. Write  $\Psi_{{}^\dagger \underline{\mathcal{F}}_{\underline{v}}}^{\text{ss}} \stackrel{\text{def}}{=} \Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^{\text{ss}}$ ; thus, it follows from the definitions [cf. also the unique isomorphism of (i)] that we have a natural isomorphism [i.e., as opposed to a poly-isomorphism!]  $\Psi_{{}^\dagger \underline{\mathcal{F}}_{\underline{v}}}^{\text{ss}} \xrightarrow{\sim} \Psi_{{}^\dagger \mathcal{F}_{\underline{v}}^+}^{\text{ss}}$ .

(iii) (Labels,  $\mathbb{F}_l^{\times \pm}$ -Symmetries, and Conjugate Synchronization) *The isomorphism of (i) determines, for each  $t \in \text{LabCusp}^\pm({}^\dagger \Pi_{\underline{v}})$ , a collection of compatible isomorphisms*

$$(\Psi_{{}^\dagger \underline{\mathcal{F}}_{\underline{v}})} )_t \xrightarrow{\sim} \Psi_{\text{cns}}({}^\dagger \Pi_{\underline{v}})_t$$

— which are well-defined up to composition with an inner automorphism of  ${}^\dagger \Pi_{\underline{v}}$  which is independent of  $t \in \text{LabCusp}^\pm({}^\dagger \Pi_{\underline{v}})$  [cf. Corollary 3.6, (i), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ] — as well as  $[\mathbb{F}_l^{\times \pm}\text{-symmetrizing isomorphisms, induced by}$ 

<!-- page 125 -->
the  ${}^\dagger\Delta_{\underline{v}}^{\pm}$ -outer action of  $\mathbb{F}_l^{\times \pm} \cong {}^\dagger\Delta_{\underline{v}}^{\text{cor}}/{}^\dagger\Delta_{\underline{v}}^{\pm}$  on  ${}^\dagger\Pi_{\underline{v}}^{\pm}$  [cf. Corollary 2.4, (iii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ], between the data indexed by distinct  $t \in \text{LabCusp}^{\pm}({}^\dagger\Pi_{\underline{v}})$ . Moreover, these symmetrizing isomorphisms determine [various diagonal submonoids, as well as] an isomorphism of ind-topological monoids

$$(\Psi_{\dagger \underline{\mathcal{F}}_{\underline{v}}})_0 \xrightarrow{\sim} (\Psi_{\dagger \underline{\mathcal{F}}_{\underline{v}}})_{\langle \mathbb{F}_l^* \rangle}$$

compatible with the respective actions by subscripted versions of  $G_{\underline{v}}({}^\dagger\Pi_{\underline{v}})$  [cf. Corollary 3.6, (iii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ].

(iv) (Theta and Gaussian Monoids) Write

$$\Psi_{\dagger \mathcal{F}_{\underline{v}}^{\Theta}}, \quad \Psi_{\mathcal{F}_{\text{gau}}}({}^\dagger \underline{\mathcal{F}}_{\underline{v}})$$

for the monoids equipped with  $G_{\underline{v}}({}^\dagger\Pi_{\underline{v}})$ -actions and natural splittings determined, respectively — via the isomorphisms of (i), (ii), and (iii) — by the monoids  $\Psi_{\text{env}}({}^\dagger\Pi_{\underline{v}})$ ,  $\Psi_{\text{gau}}({}^\dagger\Pi_{\underline{v}})$ , Galois actions, and splittings of Proposition 4.1, (iv). Then the definition of the various monoids involved, together with the formal evaluation isomorphism of Proposition 4.1, (iv), gives rise to a collection of natural isomorphisms [cf. Corollary 3.6, (ii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ]

$$\Psi_{\dagger \mathcal{F}_{\underline{v}}^{\Theta}} \xrightarrow{\sim} \Psi_{\text{env}}({}^\dagger\Pi_{\underline{v}}) \xrightarrow{\sim} \Psi_{\text{gau}}({}^\dagger\Pi_{\underline{v}}) \xrightarrow{\sim} \Psi_{\mathcal{F}_{\text{gau}}}({}^\dagger \underline{\mathcal{F}}_{\underline{v}})$$

— which restrict to the identity or to the [restriction to “ $(-)^\times$ ” of the] isomorphism of (i) [or its inverse] on the various copies of  $\Psi_{\dagger \underline{\mathcal{F}}_{\underline{v}}}^\times$ , “ $\Psi_{\text{cns}}({}^\dagger\Pi_{\underline{v}})^\times$ ” and are compatible with the various natural actions of  $G_{\underline{v}}({}^\dagger\Pi_{\underline{v}})$  and natural splittings.

*Proof.* The various assertions of Proposition 4.2 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

### Remark 4.2.1.

(i) In the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  treated in §3, we did not discuss an analogue of the “**mono-analytic semi-simplification**”  $\Psi_{\text{cns}}^{\text{ss}}({}^\dagger G_{\underline{v}})$  of Proposition 4.1, (ii). On the other hand, one verifies immediately that one may define, in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  — via the same *group-theoretic algorithms* as those applied in Proposition 4.1, (i), (ii) — ind-topological monoids  $\Psi_{\text{cns}}^{\text{ss}}({}^\dagger G_{\underline{v}})$ ,  $\mathbb{R}_{\geq 0}({}^\dagger G_{\underline{v}})$  equipped with natural  ${}^\dagger G_{\underline{v}}$ -actions, a natural isomorphism [i.e., as in the first display of Proposition 4.1, (ii)], a distinguished element  $\log^{\dagger G_{\underline{v}}}(p_{\underline{v}}) \in \mathbb{R}_{\geq 0}({}^\dagger G_{\underline{v}})$ , and a tautological splitting

$$\Psi_{\text{cns}}^{\text{ss}}({}^\dagger G_{\underline{v}}) = \Psi_{\text{cns}}^{\text{ss}}({}^\dagger G_{\underline{v}})^\times \times \mathbb{R}_{\geq 0}({}^\dagger G_{\underline{v}})$$

[cf. Proposition 4.1, (ii)]. Moreover, if we write

$$\Psi_{\text{cns}}(\Pi_{\underline{v}}) \stackrel{\text{def}}{=} \Psi_{\text{cns}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}}))$$

<!-- page 126 -->
— where the latter “ $\Psi_{\text{cns}}(-)$ ” is as in Proposition 3.1, (ii) — then, by applying the *cyclotomic rigidity isomorphisms* of Definition 1.1, (ii), and the discussion at the beginning of Corollary 2.9, one obtains a *functorial group-theoretic* [i.e., in the topological group  $\Pi_{\underline{v}}] \Pi_{\underline{v}}$ -equivariant isomorphism

$$\Psi_{\text{cns}}(\Pi_{\underline{v}})^{\times} \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}}(G_{\underline{v}}(\Pi_{\underline{v}}))^{\times}$$

— cf. the discussion of “ $\Psi_{\text{cns}}^{\text{ss}}(-)$ ” in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$  in Proposition 4.1, (ii). Finally, we observe that, relative to the above notation, one has analogues of “ $\Psi_{\dagger \mathcal{F}_{\underline{v}}^+}^{\text{ss}}$ ” and of Proposition 4.2, (i), (ii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . We leave the routine details to the reader.

(ii) Note that in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$ , the monoids  $\Psi_{\text{env}}(\Pi_{\underline{v}})$ ,  $\Psi_{\text{gau}}(\Pi_{\underline{v}})$  of Proposition 4.1, (iv), are already *divisible*. Thus, it is natural, in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$ , to simply set

$$\begin{aligned} \infty \Psi_{\text{env}}(\Pi_{\underline{v}}) &\stackrel{\text{def}}{=} \Psi_{\text{env}}(\Pi_{\underline{v}}); & \infty \Psi_{\text{gau}}(\Pi_{\underline{v}}) &\stackrel{\text{def}}{=} \Psi_{\text{gau}}(\Pi_{\underline{v}}) \\ \infty \Psi_{\dagger \mathcal{F}_{\underline{v}}^\Theta} &\stackrel{\text{def}}{=} \Psi_{\dagger \mathcal{F}_{\underline{v}}^\Theta}; & \infty \Psi_{\mathcal{F}_{\text{gau}}}(\dagger \underline{\mathcal{F}}_{\underline{v}}) &\stackrel{\text{def}}{=} \Psi_{\mathcal{F}_{\text{gau}}}(\dagger \underline{\mathcal{F}}_{\underline{v}}) \end{aligned}$$

— cf. the various monoids “ $\infty \Psi(-)$ ” that appeared in the discussion of §3.

(iii) In the situation of (ii), if one regards the pairs  $G_{\underline{v}}(\Pi_{\underline{v}}) \curvearrowright \Psi_{\text{env}}(\Pi_{\underline{v}})$ ,  $G_{\underline{v}}(\Pi_{\underline{v}}) \curvearrowright \Psi_{\text{gau}}(\Pi_{\underline{v}})$ ,  $G_{\underline{v}}(\Pi_{\underline{v}}) \curvearrowright \infty \Psi_{\text{env}}(\Pi_{\underline{v}})$ ,  $G_{\underline{v}}(\Pi_{\underline{v}}) \curvearrowright \infty \Psi_{\text{gau}}(\Pi_{\underline{v}})$  up to an *indeterminacy* with respect to  $\Pi_{\underline{v}}$ -inner automorphisms, then one obtains data which we shall denote by means of the notation

$$\Psi_{\text{env}}(\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0), \quad \Psi_{\text{gau}}(\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0), \quad \infty \Psi_{\text{env}}(\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0), \quad \infty \Psi_{\text{gau}}(\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0)$$

— i.e., since  $\Pi_{\underline{v}}$  may only be reconstructed from  $\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0$  up to an inner automorphism indeterminacy [cf. the discussion of [IUTchI], §0].

(iv) Suppose that  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . Then the above discussion motivates the following notational conventions. First, let us write

$$\begin{aligned} \Psi_{\text{env}}(\Pi_{\underline{v}}) &\stackrel{\text{def}}{=} \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})), & \Psi_{\text{gau}}(\Pi_{\underline{v}}) &\stackrel{\text{def}}{=} \Psi_{\text{gau}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) \\ \infty \Psi_{\text{env}}(\Pi_{\underline{v}}) &\stackrel{\text{def}}{=} \infty \Psi_{\text{env}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})), & \infty \Psi_{\text{gau}}(\Pi_{\underline{v}}) &\stackrel{\text{def}}{=} \infty \Psi_{\text{gau}}(\mathbb{M}_*^{\Theta}(\Pi_{\underline{v}})) \end{aligned}$$

— cf. (ii) above; the notation of Corollary 3.5, (ii). When these monoids equipped with various topological group actions are considered only up to a  $\Pi_{\underline{v}}$ -inner automorphism indeterminacy, we shall denote the resulting data by means of the notation

$$\Psi_{\text{env}}(\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0), \quad \Psi_{\text{gau}}(\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0), \quad \infty \Psi_{\text{env}}(\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0), \quad \infty \Psi_{\text{gau}}(\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0)$$

— cf. (iii) above.

Next, we consider [good] archimedean  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}} (\subseteq \underline{\mathbb{V}}^{\text{good}})$ .

<!-- page 127 -->
**Proposition 4.3.** (Aut-holomorphic-space-theoretic Gaussian Monoids at Archimedean Primes) *Let  $\underline{v} \in \mathbb{V}^{\text{arc}} (\subseteq \mathbb{V}^{\text{good}})$ . Recall the Aut-holomorphic orbispaces of [IUTchI], Example 3.4, (i),*

$$\mathbb{U}_{\underline{v}} \stackrel{\text{def}}{=} \mathbb{X}_{\underline{v}} \rightarrow \mathbb{U}_{\underline{v}}^{\pm} \stackrel{\text{def}}{=} \mathbb{X}_{\underline{v}} \rightarrow \mathbb{U}_{\underline{v}}^{\text{cor}} \stackrel{\text{def}}{=} \mathbb{C}_{\underline{v}}$$

— so  $\text{Gal}(\mathbb{U}_{\underline{v}}/\mathbb{U}_{\underline{v}}^{\pm}) \cong \mathbb{Z}/l\mathbb{Z}$  [cf. the discussion preceding [IUTchI], Definition 1.1],  $\text{Gal}(\mathbb{U}_{\underline{v}}^{\pm}/\mathbb{U}_{\underline{v}}^{\text{cor}}) \cong \mathbb{F}_l^{\times \pm}$ ; we shall apply the notation “ $\overline{\mathcal{A}}_{\square}$ ”, “ $\mathcal{A}_{\square}$ ” of [IUTchI], Example 3.4, (i), to these Aut-holomorphic orbispaces. Also, we shall write  $\mathcal{A}_{\square}^{\nabla} \subseteq \mathcal{A}_{\square} \subseteq \overline{\mathcal{A}}_{\square}$  for the topological monoid of nonzero elements of absolute value  $\leq 1$  of the complex archimedean field  $\overline{\mathcal{A}}_{\square}$  [cf. the slightly different notation of [AbsTopIII], Corollary 4.5, (ii)]. Finally, we recall the object  $\mathcal{D}_{\underline{v}}^{\perp}$  of the category “ $\mathbb{TM}^{\perp}$ ” of split topological monoids discussed in [IUTchI], Example 3.4, (ii); we shall write  $\mathcal{D}_{\underline{v}}^{\perp}(\mathbb{U}_{\underline{v}})$  when we wish to regard  $\mathcal{D}_{\underline{v}}^{\perp}$  as an object algorithmically constructed from  $\mathbb{U}_{\underline{v}}$ .

(i) (Constant Monoids) *There is a functorial algorithm in the Aut-holomorphic space  $\mathbb{U}_{\underline{v}}$  for constructing the topological monoid*

$$\Psi_{\text{cns}}(\mathbb{U}_{\underline{v}}) \stackrel{\text{def}}{=} \mathcal{A}_{\mathbb{U}_{\underline{v}}}^{\nabla}$$

— cf. [IUTchI], Example 3.4, (i); the discussion of “ $\mathbb{M}_v(-)$ ” in [IUTchI], Definition 5.2, (vii); [AbsTopIII], Definition 4.1, (i); [AbsTopIII], Corollary 2.7, (e). Moreover, if we write  $\Psi_{\text{cns}}(\mathcal{D}_{\underline{v}}^{\perp})$  for the underlying topological monoid of  $\mathcal{D}_{\underline{v}}^{\perp}$ , then we have a tautological isomorphism of topological monoids

$$\Psi_{\text{cns}}(\mathbb{U}_{\underline{v}}) \xrightarrow{\sim} \Psi_{\text{cns}}(\mathcal{D}_{\underline{v}}^{\perp}(\mathbb{U}_{\underline{v}}))$$

[cf. [IUTchI], Example 3.4, (ii)] — which we shall use to identify these two topological monoids.

(ii) (Mono-analytic Semi-simplifications) *The functorial algorithm discussed in [IUTchI], Example 3.5, (iii), for constructing “ $(\mathbb{R}_{\geq 0}^{\perp})_{\underline{v}}$ ” [cf. also [AbsTopIII], Proposition 5.8, (vi)] yields a functorial algorithm in the object  $\mathcal{D}_{\underline{v}}^{\perp}$  of  $\mathbb{TM}^{\perp}$  for constructing a topological monoid  $\mathbb{R}_{\geq 0}(\mathcal{D}_{\underline{v}}^{\perp})$  equipped with a distinguished element*

$$\log^{\mathcal{D}_{\underline{v}}^{\perp}}(p_{\underline{v}}) \in \mathbb{R}_{\geq 0}(\mathcal{D}_{\underline{v}}^{\perp})$$

— i.e., the element “ $\log_{\Phi}^{\mathcal{D}}(p_{\underline{v}})$ ” of [IUTchI], Example 3.5, (iii). Write

$$\Psi_{\text{cns}}^{\text{ss}}(\mathcal{D}_{\underline{v}}^{\perp}) \stackrel{\text{def}}{=} \Psi_{\text{cns}}(\mathcal{D}_{\underline{v}}^{\perp})^{\times} \times \mathbb{R}_{\geq 0}(\mathcal{D}_{\underline{v}}^{\perp})$$

— where the superscript “ $\times$ ” denotes the submonoid of units — which we shall think of as a sort of “semi-simplified version” of  $\Psi_{\text{cns}}(\mathcal{D}_{\underline{v}}^{\perp})$ . We shall abbreviate notation that denotes a dependence on “ $\mathcal{D}_{\underline{v}}^{\perp}(\mathbb{U}_{\underline{v}})$ ” [e.g., a “ $\mathcal{D}_{\underline{v}}^{\perp}(\mathbb{U}_{\underline{v}})$ ” in parentheses] by means of notation that denotes a dependence on “ $\mathbb{U}_{\underline{v}}$ ”. Finally, there is a functorial algorithm in the Aut-holomorphic space  $\mathbb{U}_{\underline{v}}$  for constructing the natural isomorphism [which arises immediately from the definitions]

$$\Psi_{\text{cns}}^{\mathbb{R}}(\mathbb{U}_{\underline{v}}) \stackrel{\text{def}}{=} \Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})/\Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})^{\times} \xrightarrow{\sim} \mathbb{R}_{\geq 0}(\mathbb{U}_{\underline{v}})$$

<!-- page 128 -->
— cf. [IUTchI], Example 3.4, (i).

**(iii) (Labels,  $\mathbb{F}_l^{\times\pm}$ -Symmetries, and Conjugate Synchronization)** Let  $t \in \text{LabCusp}^\pm(\mathbb{U}_{\underline{v}})$  [cf. [IUTchI], Definition 6.1, (iii)]. In the following, we shall use analogous conventions to the conventions introduced in Corollary 3.5 concerning **subscripted labels**. Then the action of  $\mathbb{F}_l^{\times\pm} \cong \text{Gal}(\mathbb{U}_{\underline{v}}^\pm/\mathbb{U}_{\underline{v}}^{\text{cor}})$  on the various  $\text{Gal}(\mathbb{U}_{\underline{v}}/\mathbb{U}_{\underline{v}}^\pm)$ -orbits of cusps of  $\mathbb{U}_{\underline{v}}$  [cf. the definition of “LabCusp<sup>±</sup>(−)” in [IUTchI], Definition 6.1, (iii)] induces **isomorphisms** between the labeled topological monoids

$$\Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})_t$$

for **distinct**  $t \in \text{LabCusp}^\pm(\mathbb{U}_{\underline{v}})$ . We shall refer to these isomorphisms as  $[\mathbb{F}_l^{\times\pm}\text{-symmetrizing isomorphisms}]$  [cf. Remark 3.5.2, in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ]. These symmetrizing isomorphisms determine **diagonal submonoids**

$$\Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})_{\langle \mathbb{F}_l^l \rangle} \subseteq \prod_{|t| \in |\mathbb{F}_l|} \Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})|_{|t|}; \quad \Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})_{\langle \mathbb{F}_l^* \rangle} \subseteq \prod_{|t| \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})|_{|t|}$$

of the respective product monoids [cf. the discussion of Corollary 3.5, (i), in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ], as well as an **isomorphism of topological monoids**

$$\Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})_0 \xrightarrow{\sim} \Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})_{\langle \mathbb{F}_l^* \rangle}$$

[cf. Corollary 3.5, (iii), in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ].

**(iv) (Theta and Gaussian Monoids)** Relative to the notational conventions discussed in (ii), let us write

$$\Psi_{\text{env}}(\mathbb{U}_{\underline{v}}) \stackrel{\text{def}}{=} \Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})^{\times} \times \left\{ \mathbb{R}_{\geq 0} \cdot \log^{\mathbb{U}_{\underline{v}}}(p_{\underline{v}}) \cdot \log^{\mathbb{U}_{\underline{v}}}(\underline{\Theta}) \right\}$$

— where the notation “ $\log^{\mathbb{U}_{\underline{v}}}(p_{\underline{v}}) \cdot \log^{\mathbb{U}_{\underline{v}}}(\underline{\Theta})$ ” is to be understood as a **formal symbol** [cf. the discussion of [IUTchI], Example 3.4, (iii)] — and

$$\begin{aligned} \Psi_{\text{gau}}(\mathbb{U}_{\underline{v}}) & \stackrel{\text{def}}{=} \Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})_{\langle \mathbb{F}_l^* \rangle}^{\times} \times \left\{ \mathbb{R}_{\geq 0} \cdot \left( \dots, j^2 \cdot \log^{\mathbb{U}_{\underline{v}}}(p_{\underline{v}}), \dots \right) \right\} \\ & \subseteq \prod_{j \in \mathbb{F}_l^*} \Psi_{\text{cns}}^{\text{ss}}(\mathbb{U}_{\underline{v}})_j = \prod_{j \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\mathbb{U}_{\underline{v}})_j^{\times} \times \mathbb{R}_{\geq 0}(\mathbb{U}_{\underline{v}})_j \end{aligned}$$

— where, by abuse of notation, we also write “ $j$ ” for the natural number  $\in \{1, \dots, l^*\}$  determined by an element  $j \in \mathbb{F}_l^*}$ . In particular, [cf. (i), (ii), (iii)] we obtain a **functorial algorithm** in the Aut-holomorphic space  $\mathbb{U}_{\underline{v}}$  for constructing the **theta monoid**  $\Psi_{\text{env}}(\mathbb{U}_{\underline{v}})$  and the **Gaussian monoid**  $\Psi_{\text{gau}}(\mathbb{U}_{\underline{v}})$ , equipped with their [evident] natural **splittings**, as well as the **formal evaluation isomorphism** [cf. Corollary 3.5, (ii), in the case of  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ]

$$\begin{aligned} \Psi_{\text{env}}(\mathbb{U}_{\underline{v}}) & \xrightarrow{\sim} \Psi_{\text{gau}}(\mathbb{U}_{\underline{v}}) \\ \log^{\mathbb{U}_{\underline{v}}}(p_{\underline{v}}) \cdot \log^{\mathbb{U}_{\underline{v}}}(\underline{\Theta}) & \mapsto \left( \dots, j^2 \cdot \log^{\mathbb{U}_{\underline{v}}}(p_{\underline{v}}), \dots \right) \end{aligned}$$

<!-- page 129 -->
— which restricts to the identity on the respective copies of “ $\Psi_{\text{cns}}(\mathbb{U}_v)^\times$ ” and is **compatible** with the natural splittings on the domain and codomain.

*Proof.* The various assertions of Proposition 4.3 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

**Remark 4.3.1.** Analogous observations to the observations made in Remark 4.1.1, (i), (ii), (iii), may be made in the present case of  $\underline{v} \in \mathbb{V}^{\text{arc}}$ . We leave the routine details to the reader. In this context, we note that the *cuspidal decomposition groups* that appear in the discussion of Remark 4.1.1, (ii), may be thought of as corresponding to the “ $\mathcal{A}_p$ ” that appear in [AbsTopIII], Corollary 2.7, (e) — i.e., in the construction of  $\overline{\mathcal{A}}_{\mathbb{U}_v}$  — in the case of points  $p$  that belong to “*sufficiently small*” *neighborhoods of the cusps* that correspond to an element  $t \in \text{LabCusp}^\pm(\mathbb{U}_v)$ .

**Proposition 4.4. (Frobenioid-theoretic Gaussian Monoids at Archimedean Primes)** *We continue to use the notation of Proposition 4.3. Let  ${}^\dagger \underline{\mathcal{F}}_v = ({}^\dagger \mathcal{C}_v, {}^\dagger \mathcal{D}_v, {}^\dagger \kappa_v)$  be the collection of data indexed by  $\underline{v} \in \mathbb{V}^{\text{arc}}$  of a  $\Theta$ -Hodge theater  ${}^\dagger \mathcal{H} \mathcal{T}^\Theta = (\{{}^\dagger \underline{\mathcal{F}}_w\}_{w \in \mathbb{V}}, {}^\dagger \mathfrak{F}^{\text{lt}}_{\text{mod}})$  [cf. [IUTchI], Definition 3.6; [IUTchI], Example 3.4, (i)]. Write  ${}^\dagger \mathcal{F}_v^+ = ({}^\dagger \mathcal{C}_v^+, {}^\dagger \mathcal{D}_v^+, {}^\dagger \tau_v^+)$  for the data indexed by  $\underline{v}$  [cf. the discussion of [IUTchI], Example 3.4, (ii)] of the  $\mathcal{F}^+$ -prime-strip determined by the  $\Theta$ -Hodge theater  ${}^\dagger \mathcal{H} \mathcal{T}^\Theta$  [cf. [IUTchI], Definition 3.6; [IUTchI], Definition 5.2, (ii)]. Also, let us write  ${}^\dagger \mathbb{U}_v \stackrel{\text{def}}{=} {}^\dagger \mathcal{D}_v$  and  ${}^\dagger \mathbb{U}_v^\pm, {}^\dagger \mathbb{U}_v^{\text{cor}}$  for the Aut-holomorphic orbispaces associated to  ${}^\dagger \mathbb{U}_v$  that correspond to “ $\mathbb{U}_v^\pm$ ”, “ $\mathbb{U}_v^{\text{cor}}$ ”, respectively [cf. the discussion of [IUTchI], Definition 6.1, (ii)].*

(i) **(Constant Monoids)** *In the notation of [IUTchI], Definition 3.6; [IUTchI], Example 3.4, (i) [cf. also the discussion of “ ${}^\dagger \mathbb{M}_v$ ” in [IUTchI], Definition 5.2, (viii)], the **Kummer structure***

$${}^\dagger \kappa_v : \Psi_{{}^\dagger \underline{\mathcal{F}}_v} \stackrel{\text{def}}{=} \mathcal{O}^\triangleright({}^\dagger \mathcal{C}_v) \hookrightarrow \mathcal{A}_{{}^\dagger \mathcal{D}_v}$$

*on the category  ${}^\dagger \mathcal{C}_v$ , together with the tautological equality  ${}^\dagger \mathcal{D}_v = {}^\dagger \mathbb{U}_v$  of Aut-holomorphic spaces, determine a **unique isomorphism***

$$\Psi_{{}^\dagger \underline{\mathcal{F}}_v} \xrightarrow{\sim} \Psi_{\text{cns}}({}^\dagger \mathbb{U}_v)$$

*of topological monoids.*

(ii) **(Mono-analytic Semi-simplifications)** *Write  $\Psi_{{}^\dagger \mathcal{F}_v^+} \stackrel{\text{def}}{=} \mathcal{O}^\triangleright({}^\dagger \mathcal{C}_v^+)$  [cf. [IUTchI], Example 3.4, (ii)]. Then there exists a **unique  $\{\pm 1\}$ -orbit of isomorphisms of topological groups***

$$\Psi_{{}^\dagger \mathcal{F}_v^+}^\times \xrightarrow{\sim} \Psi_{\text{cns}}({}^\dagger \mathcal{D}_v^+)^\times$$

*as well as a **unique isomorphism of monoids***

$$\Psi_{{}^\dagger \mathcal{F}_v^+}^\mathbb{R} \stackrel{\text{def}}{=} \Psi_{{}^\dagger \mathcal{F}_v^+} / \Psi_{{}^\dagger \mathcal{F}_v^+}^\times \xrightarrow{\sim} \Psi_{\text{cns}}({}^\dagger \mathcal{D}_v^+) \stackrel{\text{def}}{=} \mathbb{R}_{\geq 0}({}^\dagger \mathcal{D}_v^+)$$

<!-- page 130 -->
that maps the **distinguished element** of  $\Psi_{\dagger \mathcal{F}_v^\perp}^{\mathbb{R}}$  determined by  $p_v = e = 2.71828 \dots$  [i.e., the element of the complex archimedean field that gives rise to  $\Psi_{\dagger \underline{\mathcal{F}}_v}$  whose natural logarithm is equal to 1] to the distinguished element of  $\Psi_{\text{cns}}^{\mathbb{R}}(\dagger \mathcal{D}_v^\perp)$  determined by  $\log^{\dagger} \mathcal{D}_v^\perp(p_v) \in \mathbb{R}_{\geq 0}(\dagger \mathcal{D}_v^\perp)$  [cf. the first display of Proposition 4.3, (ii)]. In particular, if we write  $\Psi_{\dagger \mathcal{F}_v^\perp}^{\text{ss}} \stackrel{\text{def}}{=} \Psi_{\dagger \mathcal{F}_v^\perp}^\times \times \Psi_{\dagger \mathcal{F}_v^\perp}^{\mathbb{R}}$  for the “**semi-simplified version**” of  $\Psi_{\dagger \mathcal{F}_v^\perp}$ , then the former distinguished element, together with the poly-isomorphism of the first display of the present (ii), determine a natural poly-isomorphism of topological monoids

$$\Psi_{\dagger \mathcal{F}_v^\perp}^{\text{ss}} \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}}(\dagger \mathcal{D}_v^\perp)$$

[cf. Proposition 4.3, (ii)] that is compatible with the natural splittings on the domain and codomain. Write  $\Psi_{\dagger \underline{\mathcal{F}}_v}^{\text{ss}} \stackrel{\text{def}}{=} \Psi_{\dagger \mathcal{F}_v^\perp}^{\text{ss}}$ ; thus, it follows from the definitions that we have a natural isomorphism  $\Psi_{\dagger \underline{\mathcal{F}}_v}^{\text{ss}} \xrightarrow{\sim} \Psi_{\dagger \mathcal{F}_v^\perp}^{\text{ss}}$ .

(iii) (**Labels,  $\mathbb{F}_l^{\times \pm}$ -Symmetries, and Conjugate Synchronization**) The isomorphism of (i) determines, for each  $t \in \text{LabCusp}^\pm(\dagger \mathbb{U}_v)$ , a collection of **compatible isomorphisms**

$$(\Psi_{\dagger \underline{\mathcal{F}}_v})_t \xrightarrow{\sim} \Psi_{\text{cns}}(\dagger \mathbb{U}_v)_t$$

[cf. Corollary 3.6, (i), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ], as well as  $[\mathbb{F}_l^{\times \pm}\text{-symmetrizing isomorphisms, induced by the action of } \mathbb{F}_l^{\times \pm} \cong \text{Gal}(\dagger \mathbb{U}_v^\pm/\dagger \mathbb{U}_v^{\text{cor}})$  on the various  $\text{Gal}(\dagger \mathbb{U}_v/\dagger \mathbb{U}_v^\pm)\text{-orbits of cusps of } \dagger \mathbb{U}_v$  [cf. the definition of “LabCusp}^\pm(-)” in [IUTchI], Definition 6.1, (iii)], between the data indexed by distinct  $t \in \text{LabCusp}^\pm(\dagger \mathbb{U}_v)$ . Moreover, these symmetrizing isomorphisms determine [various diagonal submonoids, as well as] an isomorphism of topological monoids

$$(\Psi_{\dagger \underline{\mathcal{F}}_v})_0 \xrightarrow{\sim} (\Psi_{\dagger \underline{\mathcal{F}}_v})_{\langle \mathbb{F}_l^* \rangle}$$

[cf. Corollary 3.6, (iii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ].

(iv) (**Theta and Gaussian Monoids**) Write

$$\Psi_{\dagger \mathcal{F}_v^\Theta}, \quad \Psi_{\mathcal{F}_{\text{gau}}}(\dagger \underline{\mathcal{F}}_v)$$

for the **topological monoids** equipped with natural splittings determined, respectively — via the isomorphisms of (i), (ii), and (iii) — by the monoids  $\Psi_{\text{env}}(\dagger \mathbb{U}_v)$ ,  $\Psi_{\text{gau}}(\dagger \mathbb{U}_v)$  and splittings of Proposition 4.3, (iv). Then the definition of the various monoids involved, together with the formal evaluation isomorphism of Proposition 4.3, (iv), gives rise to a collection of **natural isomorphisms** [cf. Corollary 3.6, (ii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ]

$$\Psi_{\dagger \mathcal{F}_v^\Theta} \xrightarrow{\sim} \Psi_{\text{env}}(\dagger \mathbb{U}_v) \xrightarrow{\sim} \Psi_{\text{gau}}(\dagger \mathbb{U}_v) \xrightarrow{\sim} \Psi_{\mathcal{F}_{\text{gau}}}(\dagger \underline{\mathcal{F}}_v)$$

<!-- page 131 -->
— which restrict to the identity or to the [restriction to “ $(-)^\times$ ” of the] isomorphism of (i) [or its inverse] on the various copies of  $\Psi_{\dagger \underline{\mathcal{F}}}^\times$ , “ $\Psi_{\text{cns}}(\dagger \underline{\mathbb{U}_v})^\times$ ” and are **compatible** with the various natural splittings.

*Proof.* The various assertions of Proposition 4.4 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

**Remark 4.4.1.** In the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , one verifies immediately that one can make a remark analogous to Remark 4.2.1, (ii).

**Corollary 4.5.** (Group-theoretic Monoids Associated to Base- $\Theta^{\pm \text{ell}}$ -Hodge Theaters) *Let*

$${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}}} = ({}^\dagger \mathfrak{D}_{\succ} \xleftarrow{{}^\dagger \phi_{\pm}^{\Theta^{\pm}}} {}^\dagger \mathfrak{D}_T \xrightarrow{{}^\dagger \phi_{\pm}^{\Theta^{\text{ell}}}} {}^\dagger \mathcal{D}^{\odot \pm})$$

be a  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -**Hodge theater** [relative to the given initial  $\Theta$ -data — cf. [IUTchI], Definition 6.4, (iii)] and

$${}^\dagger \mathfrak{D} = \{{}^\dagger \mathcal{D}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$$

a  $\mathcal{D}$ -prime-strip; here, we assume [for simplicity] that  ${}^\dagger \mathcal{D}_{\underline{v}} = \mathcal{B}^{\text{temp}}({}^\dagger \Pi_{\underline{v}})^0$  for  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ . Also, we shall denote the  $\mathcal{D}^\perp$ -prime-strip associated to — i.e., the mono-analyticization of — a  $\mathcal{D}$ -prime-strip [cf. [IUTchI], Definition 4.1, (iv)] by means of a superscript “ $+$ ” and assume [for simplicity] that  ${}^\dagger \mathcal{D}_{\underline{v}}^+ = \mathcal{B}^{\text{temp}}({}^\dagger G_{\underline{v}})^0$  for  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ .

(i) (**Constant Monoids**) *There is a functorial algorithm in the  $\mathcal{D}$ -prime-strip  ${}^\dagger \mathfrak{D}$  for constructing the assignment  $\Psi_{\text{cns}}({}^\dagger \mathfrak{D})$  given by*

$$\begin{aligned} \underline{\mathbb{V}}^{\text{non}} \ni \underline{v} &\mapsto \Psi_{\text{cns}}({}^\dagger \mathfrak{D})_{\underline{v}} \stackrel{\text{def}}{=} \{G_{\underline{v}}({}^\dagger \Pi_{\underline{v}}) \curvearrowright \Psi_{\text{cns}}({}^\dagger \Pi_{\underline{v}})\} \\ \underline{\mathbb{V}}^{\text{arc}} \ni \underline{v} &\mapsto \Psi_{\text{cns}}({}^\dagger \mathfrak{D})_{\underline{v}} \stackrel{\text{def}}{=} \Psi_{\text{cns}}({}^\dagger \mathcal{D}_{\underline{v}}) \end{aligned}$$

— where the data in brackets “ $\{-\}$ ” is to be regarded as being well-defined only up to a  ${}^\dagger \Pi_{\underline{v}}$ -conjugacy indeterminacy — cf. Remark 4.2.1, (i), and Propositions 3.1, (ii); 4.1, (i); 4.3, (i).

(ii) (**Mono-analytic Semi-simplifications**) *There is a functorial algorithm in the  $\mathcal{D}^\perp$ -prime-strip  ${}^\dagger \mathfrak{D}^\perp$  for constructing the assignment  $\Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{D}^\perp)$  given by*

$$\begin{aligned} \underline{\mathbb{V}}^{\text{non}} \ni \underline{v} &\mapsto \Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{D}^\perp)_{\underline{v}} \stackrel{\text{def}}{=} \{{}^\dagger G_{\underline{v}} \curvearrowright \Psi_{\text{cns}}^{\text{ss}}({}^\dagger G_{\underline{v}})\} \\ \underline{\mathbb{V}}^{\text{arc}} \ni \underline{v} &\mapsto \Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{D}^\perp)_{\underline{v}} \stackrel{\text{def}}{=} \Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathcal{D}_{\underline{v}}^+) \end{aligned}$$

— where the data in brackets “ $\{-\}$ ” is to be regarded as being well-defined only up to a  ${}^\dagger G_{\underline{v}}$ -conjugacy indeterminacy; each “ $\Psi_{\text{cns}}^{\text{ss}}(-)$ ” is equipped with a splitting, i.e., a direct product decomposition

$$\Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{D}^\perp)_{\underline{v}} = \Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{D}^\perp)_{\underline{v}}^\times \times \mathbb{R}_{\geq 0}({}^\dagger \mathfrak{D}^\perp)_{\underline{v}}$$

<!-- page 132 -->
as the product of the submonoid of units and a submonoid with no nontrivial units [each of which is equipped with the action of a topological group when  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ]; each submonoid  $\mathbb{R}_{\geq 0}(\overset{\dagger}{\mathfrak{D}}^\perp)_{\underline{v}}$  is equipped with a **distinguished element**

$$\log^{\dagger \mathfrak{D}^\perp}(p_{\underline{v}}) \in \mathbb{R}_{\geq 0}(\overset{\dagger}{\mathfrak{D}}^\perp)_{\underline{v}}$$

— cf. Remark 4.2.1, (i); Propositions 4.1, (ii), and 4.3, (ii). Here, if we regard  $\overset{\dagger}{\mathfrak{D}}^\perp$  as an object functorially constructed from  $\overset{\dagger}{\mathfrak{D}}$ , then there is a **functorial algorithm** in the  $\mathcal{D}$ -prime-strip  $\overset{\dagger}{\mathfrak{D}}$  for constructing isomorphisms [of ind-topological abelian groups, equipped with the action of a topological group when  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ]

$$\Psi_{\text{cns}}(\overset{\dagger}{\mathfrak{D}})_{\underline{v}}^{\times} \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}}(\overset{\dagger}{\mathfrak{D}}^\perp)_{\underline{v}}^{\times}$$

for each  $\underline{v} \in \underline{\mathbb{V}}$  — cf. Remark 4.2.1, (i); Propositions 4.1, (i), (ii), and 4.3, (i), (ii). Finally, there is a **functorial algorithm** in the  $\mathcal{D}^\perp$ -prime-strip  $\overset{\dagger}{\mathfrak{D}}^\perp$  for constructing a Frobenioid

$$\mathcal{D}^\perp(\overset{\dagger}{\mathfrak{D}}^\perp)$$

[cf. the Frobenioid “ $\mathcal{D}_{\text{mod}}^\perp$ ” of [IUTchI], Example 3.5, (iii)] isomorphic to the Frobenioid “ $\mathcal{C}_{\text{mod}}^\perp$ ” of [IUTchI], Example 3.5, (i), equipped with a bijection

$$\text{Prime}(\mathcal{D}^\perp(\overset{\dagger}{\mathfrak{D}}^\perp)) \xrightarrow{\sim} \underline{\mathbb{V}}$$

— where we write “Prime(−)” for the set of primes associated to the divisor monoid of the Frobenioid in parentheses [cf. the discussion of [IUTchI], Example 3.5, (i)] — and, for each  $\underline{v} \in \underline{\mathbb{V}}$ , an **isomorphism of topological monoids**  $\overset{\dagger}\rho_{\mathcal{D}^\perp, \underline{v}} : \Phi_{\mathcal{D}^\perp(\overset{\dagger}{\mathfrak{D}}^\perp), \underline{v}} \xrightarrow{\sim} \mathbb{R}_{\geq 0}(\overset{\dagger}{\mathfrak{D}}^\perp)_{\underline{v}}$ , where we write “ $\Phi_{\mathcal{D}^\perp(\overset{\dagger}{\mathfrak{D}}^\perp), \underline{v}}$ ” for the submonoid [isomorphic to  $\mathbb{R}_{\geq 0}$ ] of the divisor monoid of  $\mathcal{D}^\perp(\overset{\dagger}{\mathfrak{D}}^\perp)$  associated to  $\underline{v}$  [cf. the isomorphism “ $\rho_{\underline{v}}^\mathcal{D}$ ” of [IUTchI], Example 3.5, (iii)].

(iii) (Labels,  $\mathbb{F}_l^{\times \pm}$ -Symmetries, and Conjugate Synchronization) Write

$$\overset{\dagger}\zeta_\prec : \text{LabCusp}^\pm(\overset{\dagger}{\mathfrak{D}}_\prec) \xrightarrow{\sim} T$$

for the bijection  $\overset{\dagger}\zeta_\pm \circ \overset{\dagger}\zeta_0^{\Theta^{\text{ell}}} \circ (\overset{\dagger}\zeta_0^{\Theta^\pm})^{-1}$  arising from the bijections discussed in [IUTchI], Proposition 6.5, (i), (ii), (iii). Let  $t \in \text{LabCusp}^\pm(\overset{\dagger}{\mathfrak{D}}_\prec)$ . In the following, we shall use analogous conventions to the conventions introduced in Corollary 3.5 concerning **subscripted labels**. Then the various **local  $\mathbb{F}_l^{\times \pm}$ -actions** discussed in Corollary 3.5, (i), and Propositions 4.1, (iii); 4.3, (iii), induce **isomorphisms** between the labeled data

$$\Psi_{\text{cns}}(\overset{\dagger}{\mathfrak{D}}_\prec)_t$$

[cf. (i)] for **distinct**  $t \in \text{LabCusp}^\pm(\overset{\dagger}{\mathfrak{D}}_\prec)$ . We shall refer to these isomorphisms as  $[\mathbb{F}_l^{\times \pm}]$ -symmetrizing isomorphisms. These symmetrizing isomorphisms are **compatible**, relative to  $\overset{\dagger}\zeta_\prec$ , with the  $\mathbb{F}_l^{\times \pm}$ -symmetry of the associated  $\mathcal{D}$ - $\Theta^{\text{ell}}$ -bridge [cf. [IUTchI], Proposition 6.8, (i)] and determine **diagonal submonoids**

$$\Psi_{\text{cns}}(\overset{\dagger}{\mathfrak{D}}_\prec)_{\langle |\mathbb{F}_l| \rangle} \subseteq \prod_{|t| \in |\mathbb{F}_l|} \Psi_{\text{cns}}(\overset{\dagger}{\mathfrak{D}}_\prec)_{|t|}; \quad \Psi_{\text{cns}}(\overset{\dagger}{\mathfrak{D}}_\prec)_{\langle \mathbb{F}_l^* \rangle} \subseteq \prod_{|t| \in \mathbb{F}_l^*} \Psi_{\text{cns}}(\overset{\dagger}{\mathfrak{D}}_\prec)_{|t|}$$

<!-- page 133 -->
— where the “ $\subseteq$ ’s” denote the various **local** inclusions of diagonal submonoids of Corollary 3.5, (i), and Propositions 4.1, (iii); 4.3, (iii) — as well as an **isomorphism**

$$\Psi_{\text{cns}}(\dagger \mathfrak{D}_\prec)_0 \xrightarrow{\sim} \Psi_{\text{cns}}(\dagger \mathfrak{D}_\prec)_{\langle \mathbb{F}_l^* \rangle}$$

constituted by the various corresponding **local** isomorphisms of Corollary 3.5, (iii), and Propositions 4.1, (iii); 4.3, (iii).

(iv) **(Local Theta and Gaussian Monoids)** *There is a functorial algorithm in the  $\mathcal{D}$ -prime-strip  $\dagger \mathfrak{D}_\prec$  for constructing assignments  $\Psi_{\text{env}}(\dagger \mathfrak{D}_\prec), \Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec), \infty \Psi_{\text{env}}(\dagger \mathfrak{D}_\prec), \infty \Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec)$* 

$$\begin{aligned} \underline{\mathbb{V}} \ni \underline{v} &\mapsto \Psi_{\text{env}}(\dagger \mathfrak{D}_\prec)_{\underline{v}} \stackrel{\text{def}}{=} \Psi_{\text{env}}(\dagger \mathcal{D}_{\prec, \underline{v}}); \quad \underline{\mathbb{V}} \ni \underline{v} &\mapsto \Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec)_{\underline{v}} \stackrel{\text{def}}{=} \Psi_{\text{gau}}(\dagger \mathcal{D}_{\prec, \underline{v}}) \\ \underline{\mathbb{V}} \ni \underline{v} &\mapsto \infty \Psi_{\text{env}}(\dagger \mathfrak{D}_\prec)_{\underline{v}} \stackrel{\text{def}}{=} \infty \Psi_{\text{env}}(\dagger \mathcal{D}_{\prec, \underline{v}}) \\ \underline{\mathbb{V}} \ni \underline{v} &\mapsto \infty \Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec)_{\underline{v}} \stackrel{\text{def}}{=} \infty \Psi_{\text{gau}}(\dagger \mathcal{D}_{\prec, \underline{v}}) \end{aligned}$$

— where the various **local** data are equipped with actions by **topological groups** when  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$  and **splittings** [for all  $\underline{v} \in \underline{\mathbb{V}}$ ], as described in detail in Corollary 3.5, (ii), (iii), and Propositions 4.1, (iv); 4.3, (iv) [cf. also Remarks 4.2.1, (ii), (iii), (iv); 4.4.1] — as well as compatible **evaluation isomorphisms**

$$\Psi_{\text{env}}(\dagger \mathfrak{D}_\prec) \xrightarrow{\sim} \Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec); \quad \infty \Psi_{\text{env}}(\dagger \mathfrak{D}_\prec) \xrightarrow{\sim} \infty \Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec)$$

as described in detail in Corollary 3.5, (ii), and Propositions 4.1, (iv); 4.3, (iv).

(v) **(Global Realified Theta and Gaussian Frobenioids)** *There is a functorial algorithm in the  $\mathcal{D}^\perp$ -prime-strip  $\dagger \mathfrak{D}_\prec^\perp$  for constructing a Frobenioid*

$$\mathcal{D}_{\text{env}}^{\perp} (\dagger \mathfrak{D}_\prec^\perp)$$

— namely, as a copy of the Frobenioid “ $\mathcal{D}^{\perp} (\dagger \mathfrak{D}_\prec^\perp)$ ” of (ii) above, multiplied by a **formal symbol** “ $\log^{\dagger \mathfrak{D}_\prec^\perp} (\underline{\Theta})$ ” [cf. the constructions of Propositions 4.1, (iv), and 4.3, (iv), as well as of [IUTchI], Example 3.5, (ii)] — isomorphic to the Frobenioid “ $\mathcal{C}_{\text{mod}}^{\perp}$ ” of [IUTchI], Example 3.5, (i), equipped with a **bijection**  $\text{Prime}(\mathcal{D}_{\text{env}}^{\perp} (\dagger \mathfrak{D}_\prec^\perp)) \xrightarrow{\sim} \underline{\mathbb{V}}$  [cf. (ii) above] and, for each  $\underline{v} \in \underline{\mathbb{V}}$ , an **isomorphism of topological monoids**

$$\Phi_{\mathcal{D}_{\text{env}}^{\perp} (\dagger \mathfrak{D}_\prec^\perp), \underline{v}} \xrightarrow{\sim} \Psi_{\text{env}}(\dagger \mathfrak{D}_\prec^\perp)_{\underline{v}}^{\mathbb{R}}$$

— where we write “ $\Phi_{\mathcal{D}_{\text{env}}^{\perp} (\dagger \mathfrak{D}_\prec^\perp), \underline{v}}$ ” for the submonoid [isomorphic to  $\mathbb{R}_{\geq 0}$ ] of the divisor monoid of  $\mathcal{D}_{\text{env}}^{\perp} (\dagger \mathfrak{D}_\prec^\perp)$  associated to  $\underline{v}$ ; we write  $\Psi_{\text{env}}(\dagger \mathfrak{D}_\prec^\perp)_{\underline{v}}^{\mathbb{R}}$  for the data [which, as is easily verified, is **completely determined** by  $\dagger \mathfrak{D}_\prec^\perp$  — cf. Propositions 4.1, (ii), (iv), and 4.3, (ii), (iv), as well as the evident analogues of these results at bad primes, i.e., in the spirit of Remark 4.2.1, (i)] obtained from  $\Psi_{\text{env}}(\dagger \mathfrak{D}_\prec^\perp)_{\underline{v}}$  [cf. (iv) above] by replacing the ind-topological monoid portion of  $\Psi_{\text{env}}(\dagger \mathfrak{D}_\prec^\perp)_{\underline{v}}$  by the realification of the quotient of this ind-topological monoid by its submonoid of units. There is a **functorial algorithm** in the  $\mathcal{D}^\perp$ -prime-strip  $\dagger \mathfrak{D}_\prec^\perp$  for constructing a subcategory, equipped with a Frobenioid structure,

$$\mathcal{D}_{\text{gau}}^{\perp} (\dagger \mathfrak{D}_\prec^\perp) \subseteq \prod_{j \in \mathbb{F}_l^*} \mathcal{D}^{\perp} (\dagger \mathfrak{D}_\prec^\perp)_j$$

<!-- page 134 -->
— [cf. Remark 4.5.2, (i), below concerning the subscript “*j’s*”] whose divisor and rational function monoids are determined [relative to the divisor and rational function monoids of each factor in the product category of the display] by the “vector of ratios”

$$(\dots, j^2, \dots)$$

whose components are indexed by  $j \in \mathbb{F}_l^*$  [cf. Remark 4.5.4 below; the notational conventions of Propositions 4.1, (iv); 4.3, (iv)] — equipped with a bijection  $\text{Prime}(\mathcal{D}_{\text{gau}}^{\mathbb{I}^+}(\dagger \mathfrak{D}_\prec^{\mathbb{I}})) \xrightarrow{\sim} \underline{\mathbb{V}}$  [cf. (ii) above] and, for each  $\underline{v} \in \underline{\mathbb{V}}$ , an isomorphism of topological monoids

$$\Phi_{\mathcal{D}_{\text{gau}}^{\mathbb{I}^+}(\dagger \mathfrak{D}_\prec^{\mathbb{I}}), \underline{v}} \xrightarrow{\sim} \Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec^{\mathbb{I}})_{\underline{v}}^{\mathbb{R}}$$

— where we write “ $\Phi_{\mathcal{D}_{\text{gau}}^{\mathbb{I}^+}(\dagger \mathfrak{D}_\prec^{\mathbb{I}}), \underline{v}}$ ” for the submonoid [isomorphic to  $\mathbb{R}_{\geq 0}$ ] of the divisor monoid of  $\mathcal{D}_{\text{gau}}^{\mathbb{I}^+}(\dagger \mathfrak{D}_\prec^{\mathbb{I}})$  associated to  $\underline{v}$ ; we write  $\Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec^{\mathbb{I}})_{\underline{v}}^{\mathbb{R}}$  for the data [which, as is easily verified, is completely determined by  $\dagger \mathfrak{D}_\prec^{\mathbb{I}}$  — cf. Propositions 4.1, (ii), (iv), and 4.3, (ii), (iv), as well as the evident analogues of these results at bad primes, i.e., in the spirit of Remark 4.2.1, (i)] obtained from  $\Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec^{\mathbb{I}})_{\underline{v}}$  [cf. (iv) above] by replacing the ind-topological monoid portion of  $\Psi_{\text{gau}}(\dagger \mathfrak{D}_\prec^{\mathbb{I}})_{\underline{v}}$  by the realification of the quotient of this ind-topological monoid by its submonoid of units. Finally, there is a functorial algorithm in the  $\mathcal{D}^+$ -prime-strip  $\dagger \mathfrak{D}_\prec^{\mathbb{I}}$  for constructing a global formal evaluation isomorphism of Frobenioids

$$\mathcal{D}_{\text{env}}^{\mathbb{I}^+}(\dagger \mathfrak{D}_\prec^{\mathbb{I}}) \xrightarrow{\sim} \mathcal{D}_{\text{gau}}^{\mathbb{I}^+}(\dagger \mathfrak{D}_\prec^{\mathbb{I}})$$

which is compatible, relative to the bijections and local isomorphisms of topological monoids associated to these Frobenioids, with the local evaluation isomorphisms of (iv) above.

*Proof.* The various assertions of Corollary 4.5 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

### **Remark 4.5.1.**

(i) Just as was done in Definition 3.8, one may interpret the various collections of monoids constructed in Corollary 4.5, (i), (iv) as collections of Frobenioids. That is to say, the collection of monoids discussed in Corollary 4.5, (i), gives rise to an  $\mathcal{F}$ -prime-strip, hence also to an associated  $\mathcal{F}^+$ -prime-strip. In a similar vein, the theta and Gaussian monoids of Corollary 4.5, (iv), give rise to a well-defined  $\mathcal{F}^+$ -prime-strip — up to an *indeterminacy*, at the  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  [corresponding to the various 2*l*-th roots of the square of the theta function and “value-profiles”], relative to automorphisms of the split Frobenioid at such  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  that induce the identity automorphism on the subcategory of isometries [cf. [FrdI], Theorem 5.1, (iii)] of the underlying category of the split Frobenioid — cf. Remark 4.10.1 below. On the other hand, as discussed in Remark 3.8.1, this Frobenioid-theoretic formulation is — by comparison to the original monoid-theoretic formulation — *technically ill-suited to discussions of conjugate synchronization*.

<!-- page 135 -->
(ii) On the other hand, such technical complications do not occur if one restricts oneself to discussions of **realifications** — cf., e.g., the objects “ $\mathbb{R}_{\geq 0}(\dagger \mathfrak{D}^+)_{\underline{v}}$ ”, “ $\mathcal{D}^+(\dagger \mathfrak{D}^+)$ ” discussed in Corollary 4.5, (ii). In general, Frobenioid-theoretic formulations are typically *technically easier* to work with than monoid-theoretic formulations when the associated “*Picard groups  $Pic_{\Phi}(-)$* ” [cf. [FrdI], Theorem 5.1; [FrdI], Theorem 6.4, (i); [IUTchI], Remark 3.1.5] contain *nontorsion* elements — i.e., at a more intuitive level, when there is a *nontrivial notion of the “degree” of a line bundle*. Examples of such Frobenioids include global arithmetic Frobenioids such as the Frobenioid “ $\mathcal{D}^+(\dagger \mathfrak{D}^+)$ ” of Corollary 4.5, (ii), as well as the *tempered Frobenioids* that appeared in Propositions 3.3 and 3.4; Corollary 3.6.

### **Remark 4.5.2.**

(i) One may also construct **symmetrizing isomorphisms** as in Corollary 4.5, (iii), for versions *labeled* by  $t \in \text{LabCusp}^{\pm}(\dagger \mathfrak{D}_{\prec} \text{ of the semi-simplifications } \Psi_{\text{cns}}^{\text{ss}}(\dagger \mathfrak{D}_{\prec} \text{), equipped with } \text{splittings and distinguished elements, and the global realified Frobenioids } \mathcal{D}^+(\dagger \mathfrak{D}_{\prec} \text{), equipped with bijections and local isomorphisms of topological monoids, as discussed in Corollary 4.5, (iii). We leave the routine details to the reader.}$ 

(ii) Just as was discussed in Remark 3.5.3, one may also consider “**multi-basepoint**” versions of the *symmetrizing isomorphisms* of Corollary 4.5, (iii) [cf. also the discussion of (i) above] — i.e., by passing to  $\mathcal{D}-\Theta^{\text{ell}}$ -bridges or [holomorphic or mono-analytic] *capsules* or *processions* [cf. [IUTchI], Proposition 6.8, (i), (ii), (iii); [IUTchI], Proposition 6.9, (i), (ii)]. We leave the routine details to the reader.

**Remark 4.5.3.** Before proceeding, we pause to review the *significance* of the  $\mathbb{F}_l^{\times \pm}$ -symmetry that gives rise to the *symmetrizing isomorphisms* of Corollary 4.5, (iii) [cf. Remark 3.5.2].

(i) First, we recall that the crucial **conjugate synchronization** established in Corollaries 3.5, (i); 4.5, (iii) [cf. also Propositions 4.1, (iii); 4.3, (iii)], is possible in the case of the  $\mathbb{F}_l^{\times \pm}$ -symmetry — but *not* in the case of the  $\mathbb{F}_l^*$ -symmetry! — precisely because of the **connectedness**, at each  $\underline{v} \in \underline{\mathbb{V}}$ , of the local components involved — cf. the discussion of Remarks 2.6.1, (i); 2.6.2, (i); 3.5.2, (ii), as well as [IUTchI], Remark 6.12.4, (i), (ii). Here, we note in passing that although these remarks essentially only concern  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , similar [but, in some sense, easier!] remarks hold at  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ . A related property of the  $\mathbb{F}_l^{\times \pm}$ -symmetry — which, again, is not satisfied by the  $\mathbb{F}_l^*$ -symmetry! — is the “**geometric**” nature of the automorphisms that give rise to this symmetry [cf. Remark 3.5.2, (iii)].

(ii) One way to understand the significance of the “*single basepoint*” symmetrizing isomorphisms arising from the  $\mathbb{F}_l^{\times \pm}$ -symmetry is to *compare* these symmetrizing isomorphisms with the symmetrizing isomorphisms that arise from the various “*multi-basepoint*” [i.e., “multi-connected component”] symmetries discussed in Remarks 3.5.3; 4.5.2, (ii). That is to say:

- (a) By comparison to the symmetries that arise from **mono-analytic capsules/processions**: the ring structure — i.e., “*arithmetic holomorphic*

<!-- page 136 -->
*structure”* — that remains intact in the case of the symmetrizing isomorphisms of Corollary 4.5, (iii), will play an essential role in the theory of the **log**-wall [cf. the discussion of Remark 3.6.4, (i)], which we shall apply in [IUTchIII].

- (b) By comparison to the symmetries that arise from **holomorphic capsules/processions**: the “*single basepoint*” that remains intact in the case of the symmetrizing isomorphisms of Corollary 4.5, (iii), is used not only to establish *conjugate synchronization*, but also to maintain a *bijective link* with the set of labels in “LabCusp<sup>±</sup>(−)” [cf. the discussion of Remark 3.5.2]. Both conjugate synchronization and the bijective link with the set of labels play *crucial roles* in the theory of *Galois-theoretic theta evaluation* developed in §3 [cf. the various remarks following Corollaries 3.5, 3.6; Remark 3.8.3].
- (c) By comparison to the symmetries that arise from the  $\mathbb{F}_l^{\times\pm}$ -symmetries of  **$\mathcal{D}\text{-}\Theta^{\text{ell}}$ -bridges**: Although the structure of a  **$\mathcal{D}\text{-}\Theta^{\text{ell}}$** -bridge allows one to maintain a *bijective link* with the set of labels in “LabCusp<sup>±</sup>(−)” [cf. the discussion of [IUTchI], Remark 4.9.2, (i); [IUTchI], Remark 6.12.4, (i)], the *multi-basepoint* nature of the  $\mathbb{F}_l^{\times\pm}$ -symmetries of  **$\mathcal{D}\text{-}\Theta^{\text{ell}}$** -bridges does *not* allow one to establish *conjugate synchronization* [cf. (b)].

(iii) Note that in order to *glue together* the various *local  $\mathbb{F}_l^{\times\pm}$ -symmetries* of Corollary 3.5, (i), and Propositions 4.1, (iii); 4.3, (iii), so as to obtain the **global  $\mathbb{F}_l^{\times\pm}$ -symmetry** of Corollary 4.5, (iii), it is necessary to make use of the *global portion* “ ${}^\dagger\mathcal{D}^{\odot\pm}$ ” of the  **$\mathcal{D}\text{-}\Theta^{\pm\text{ell}}$** -Hodge theater under consideration — i.e., by applying the theory of [IUTchI], Proposition 6.5 [cf. also [IUTchI], Remark 6.12.4, (iii)]. That is to say, the **global portion** of the  **$\mathcal{D}\text{-}\Theta^{\pm\text{ell}}$** -Hodge theater under consideration plays, in particular, the role of

**synchronizing** the  $\pm$ -indeterminacies at each  $\underline{v} \in \underline{\mathbb{V}}$ .

Indeed, in some sense, this is precisely the content of [IUTchI], Proposition 6.5. In particular, the essential role played in this context by “ ${}^\dagger\mathcal{D}^{\odot\pm}$ ” in synchronizing, or coordinating, the various local  $\pm$ -indeterminacies is one important underlying cause for the **profinite conjugacy indeterminacies** — i.e., “ $\widehat{\Delta}$ ”-conjugacy indeterminacies — that occur in Corollaries 2.4, 2.5 — cf. the discussion of Remark 2.5.2. Thus, in summary, these local  $\pm$ -indeterminacies constitute one important reason for the need to apply the “complements on tempered coverings” developed in [IUTchI], §2, in the proof of Corollary 2.4 of the present paper.

**Remark 4.5.4.** In the situation of Corollary 4.5, (v), we remark that the Frobenioid  $\mathcal{D}_{\text{gau}}^{\text{l}t} ({}^\dagger\mathfrak{D}_{\prec}^t)$  may be thought of as a sort of “*weighted diagonal*”, relative to the weights determined by the vector “ $(\dots, j^2, \dots)$ ”. That is to say, at a more concrete level, the *divisor monoid* (respectively, *rational function monoid*) of this Frobenioid consists of elements of the form

$$(1^2 \cdot \phi, 2^2 \cdot \phi, \dots, j^2 \cdot \phi, \dots) \quad (\text{respectively, } (1^2 \cdot \beta, 2^2 \cdot \beta, \dots, j^2 \cdot \beta, \dots))$$

— where  $\phi$  (respectively,  $\beta$ ) is an element of the divisor monoid (respectively, rational function monoid) associated to the Frobenioid  $\mathcal{D}^{\text{l}t} ({}^\dagger\mathfrak{D}_{\prec}^t)$ .

<!-- page 137 -->
**Corollary 4.6. (Frobenioid-theoretic Monoids Associated to  $\Theta^{\pm\text{ell}}$ -Hodge Theaters)** *Let*

$${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm\text{ell}}} = ({}^\dagger \mathfrak{F}_> \xrightarrow{{}^\dagger \psi_{\pm}^{\Theta^{\pm}}} {}^\dagger \mathfrak{F}_T \xrightarrow{{}^\dagger \psi_{\pm}^{\Theta^{\text{ell}}}} {}^\dagger \mathcal{D}^{\odot \pm})$$

be a  $\Theta^{\pm\text{ell}}$ -**Hodge theater** [relative to the given initial  $\Theta$ -data — cf. [IUTchI], Definition 6.11, (iii)] and

$${}^\dagger \mathfrak{F} = \{{}^\dagger \mathcal{F}_{\underline{v}}\}_{v \in \underline{\mathbb{V}}}$$

an  $\mathcal{F}$ -prime-strip; here, we assume [for simplicity] that the  $\mathcal{D}$ - $\Theta^{\pm\text{ell}}$ -Hodge theater associated to  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm\text{ell}}}$  [cf. [IUTchI], Definition 6.11, (iii)] is the  $\mathcal{D}$ - $\Theta^{\pm\text{ell}}$ -Hodge theater  ${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D} - \Theta^{\pm\text{ell}}}$  of Corollary 4.5, and that the  $\mathcal{D}$ -prime-strip associated to  ${}^\dagger \mathfrak{F}$  [cf. [IUTchI], Remark 5.2.1, (i)] is the  $\mathcal{D}$ -prime-strip  ${}^\dagger \mathfrak{D}$  of Corollary 4.5. Also, we shall denote the  $\mathcal{F}^\perp$ -prime-strip associated to — i.e., the mono-analyticization of — an  $\mathcal{F}$ -prime-strip [cf. [IUTchI], Definition 5.2.1, (ii)] by means of a superscript “ $\uparrow$ ”.

(i) **(Constant Monoids)** *There is a functorial algorithm in the  $\mathcal{F}$ -prime-strip  ${}^\dagger \mathfrak{F}$  for constructing the assignment  $\Psi_{\text{cns}}({}^\dagger \mathfrak{F})$  given by*

$$\begin{aligned} \underline{\mathbb{V}}^{\text{non}} \ni \underline{v} &\mapsto \Psi_{\text{cns}}({}^\dagger \mathfrak{F})_{\underline{v}} \stackrel{\text{def}}{=} \left\{ G_{\underline{v}}({}^\dagger \Pi_{\underline{v}}) \curvearrowright \Psi_{{}^\dagger \mathcal{F}_{\underline{v}}} \right\} \\ \underline{\mathbb{V}}^{\text{arc}} \ni \underline{v} &\mapsto \Psi_{\text{cns}}({}^\dagger \mathfrak{F})_{\underline{v}} \stackrel{\text{def}}{=} \Psi_{{}^\dagger \mathcal{F}_{\underline{v}}} \end{aligned}$$

— where the data in brackets “ $\{-\}$ ” is to be regarded as being well-defined only up to a  ${}^\dagger \Pi_{\underline{v}}$ -conjugacy indeterminacy — cf. [IUTchI], Definition 5.2, (i); Propositions 3.3, (ii) [i.e., where we take “ ${}^\dagger \mathcal{C}_{\underline{v}}$ ” to be  ${}^\dagger \mathcal{F}_{\underline{v}}$ ]; 4.2, (i); 4.4, (i). We shall write

$$\Psi_{\text{cns}}({}^\dagger \mathfrak{F}) \xrightarrow{\sim} \Psi_{\text{cns}}({}^\dagger \mathfrak{D})$$

for the collection of **isomorphisms** of data indexed by  $\underline{v} \in \underline{\mathbb{V}}$  determined by the “**Kummer-theoretic**” isomorphisms of Propositions 3.3, (ii) [i.e., where we take “ ${}^\dagger \mathcal{C}_{\underline{v}}$ ” to be  ${}^\dagger \mathcal{F}_{\underline{v}}$  and apply the conventions discussed in Remark 4.2.1., (i); cf. also Proposition 1.3, (ii), (iii)]; 4.2, (i); 4.4, (i).

(ii) **(Mono-analytic Semi-simplifications)** *There is a functorial algorithm in the  $\mathcal{F}^\perp$ -prime-strip  ${}^\dagger \mathfrak{F}^\perp$  for constructing the assignment  $\Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{F}^\perp)$  given by*

$$\underline{\mathbb{V}} \ni \underline{v} \mapsto \Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{F}^\perp)_{\underline{v}} \stackrel{\text{def}}{=} \Psi_{{}^\dagger \mathcal{F}^\perp_{\underline{v}}}^{\text{ss}}$$

— where we regard each “ $\Psi_{{}^\dagger \mathcal{F}^\perp_{\underline{v}}}^{\text{ss}}$ ” as being equipped with its natural splitting and, when  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , its associated distinguished element; for  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , “ $\Psi_{{}^\dagger \mathcal{F}^\perp_{\underline{v}}}^{\text{ss}}$ ” is to be regarded as being well-defined only up to a  ${}^\dagger G_{\underline{v}}$ -conjugacy indeterminacy — cf. Remark 4.2.1, (i), and Propositions 4.2, (ii); 4.4, (ii). We shall write

$$\Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{F}^\perp) \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}}({}^\dagger \mathfrak{D}^\perp)$$

for the collection of **isomorphisms** of data indexed by  $\underline{v} \in \underline{\mathbb{V}}$  determined by the “**Kummer-theoretic**” isomorphisms of Propositions 4.2, (ii); 4.4, (ii) — cf. also Remark 4.2.1, (i); Corollary 4.5, (ii). Now recall the  $\mathcal{F}^\perp$ -prime-strip

$${}^\dagger \mathfrak{F}^\perp = ({}^\dagger \mathcal{C}^\perp, \text{Prime}({}^\dagger \mathcal{C}^\perp) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger \mathfrak{F}^\perp, \{{}^\dagger \rho_{\underline{v}}\}_{v \in \underline{\mathbb{V}}})$$

<!-- page 138 -->
associated to  ${}^\dagger\mathfrak{F}$  in [IUTchI], Remark 5.2.1, (ii). Then, in the notation of Corollary 4.5, (ii); [IUTchI], Remark 5.2.1, (ii), there is an **isomorphism of Frobenioids**

$${}^\dagger\mathcal{C}^{l^\perp} \xrightarrow{\sim} \mathcal{D}^{l^\perp} ({}^\dagger\mathfrak{D}^{l^\perp})$$

that is **uniquely determined** by the condition that it be **compatible** with the respective **bijections**  $\text{Prime}(-) \xrightarrow{\sim} \underline{\vee}$  and **local isomorphisms of topological monoids** for each  $\underline{v} \in \underline{\vee}$ , relative to the above collection of isomorphisms  $\Psi_{\text{cns}}^{\text{ss}} ({}^\dagger\mathfrak{F}^{l^\perp}) \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}} ({}^\dagger\mathfrak{D}^{l^\perp})$ . Finally, there is a **functorial algorithm** for constructing from the  $\mathcal{F}^{l^\perp}$ -prime-strip  ${}^\dagger\mathfrak{F}^{l^\perp}$  [recalled above] the isomorphism  ${}^\dagger\mathcal{C}^{l^\perp} \xrightarrow{\sim} \mathcal{D}^{l^\perp} ({}^\dagger\mathfrak{D}^{l^\perp})$  [of the preceding display] and the [necessarily compatible] collection of isomorphisms  $\Psi_{\text{cns}}^{\text{ss}} ({}^\dagger\mathfrak{F}^{l^\perp}) \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}} ({}^\dagger\mathfrak{D}^{l^\perp})$  [cf. Remark 4.6.1 below].

(iii) **(Labels,  $\mathbb{F}_l^{\times \pm}$ -Symmetries, and Conjugate Synchronization)** In the notation of Corollary 4.5, (iii), the collection of isomorphisms of (i) determines, for each  $t \in \text{LabCusp}^\pm ({}^\dagger\mathfrak{D}_\prec)$ , a collection of **compatible isomorphisms**

$$\Psi_{\text{cns}} ({}^\dagger\mathfrak{F}_\prec)_t \xrightarrow{\sim} \Psi_{\text{cns}} ({}^\dagger\mathfrak{D}_\prec)_t$$

— where the  ${}^\dagger\Pi_{\underline{v}}$ -conjugacy indeterminacy at each  $\underline{v} \in \underline{\vee}^{\text{non}}$  [cf. (i)] is **independent** of  $t \in \text{LabCusp}^\pm ({}^\dagger\mathfrak{D}_\prec)$  — as well as  $[\mathbb{F}_l^{\times \pm}]$ -symmetrizing isomorphisms, induced by the various **local  $\mathbb{F}_l^{\times \pm}$ -actions** discussed in Corollary 3.6, (i), and Propositions 4.2, (iii); 4.4, (iii), between the data indexed by distinct  $t \in \text{LabCusp}^\pm ({}^\dagger\mathfrak{D}_\prec)$ . Moreover, these symmetrizing isomorphisms are **compatible**, relative to  ${}^\dagger\zeta_\prec$  [cf. Corollary 4.5, (iii)], with the  $\mathbb{F}_l^{\times \pm}$ -symmetry of the associated  $\mathcal{D}$ - $\Theta^{\text{ell}}$ -bridge [cf. [IUTchI], Proposition 6.8, (i)] and determine [various diagonal submonoids, as well as] an isomorphism

$$\Psi_{\text{cns}} ({}^\dagger\mathfrak{F}_\prec)_0 \xrightarrow{\sim} \Psi_{\text{cns}} ({}^\dagger\mathfrak{F}_\prec)_{\langle \mathbb{F}_l^* \rangle}$$

constituted by the various corresponding **local isomorphisms** of Corollary 3.6, (iii), and Propositions 4.2, (iii); 4.4, (iii).

(iv) **(Local Theta and Gaussian Monoids)** Let

$$({}^\dagger\mathfrak{F}_J \xrightarrow{{}^\dagger\psi_*^\Theta} {}^\dagger\mathfrak{F}_\prec \dashrightarrow {}^\dagger\mathcal{H}\mathcal{T}^\Theta)$$

be a  $\Theta$ -bridge [relative to the given initial  $\Theta$ -data — cf. [IUTchI], Definition 5.5, (ii)] which is **glued** to the  $\Theta^\pm$ -bridge associated to the  $\Theta^{\pm\text{ell}}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}}$  via the functorial algorithm of [IUTchI], Proposition 6.7 [so  $J = T^*$ ] — cf. the discussion of [IUTchI], Remark 6.12.2, (i). Then there is a **functorial algorithm** in the  $\Theta$ -bridge of the above display, equipped with its **gluing** to the  $\Theta^\pm$ -bridge associated to  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}}$ , for constructing assignments  $\Psi_{\mathcal{F}_{\text{env}}} ({}^\dagger\mathcal{H}\mathcal{T}^\Theta)$ ,  $\Psi_{\mathcal{F}_{\text{gau}}} ({}^\dagger\mathcal{H}\mathcal{T}^\Theta)$ ,  $\infty\Psi_{\mathcal{F}_{\text{env}}} ({}^\dagger\mathcal{H}\mathcal{T}^\Theta)$ ,  $\infty\Psi_{\mathcal{F}_{\text{gau}}} ({}^\dagger\mathcal{H}\mathcal{T}^\Theta)$  [where we make a slight abuse of the notation “ ${}^\dagger\mathcal{H}\mathcal{T}^\Theta$ ”]

$$\begin{aligned} \underline{\vee} \ni \underline{v} &\mapsto \Psi_{\mathcal{F}_{\text{env}}} ({}^\dagger\mathcal{H}\mathcal{T}^\Theta)_{\underline{v}} \stackrel{\text{def}}{=} \Psi_{\mathcal{F}_{\underline{v}}}^\dagger; \quad \underline{\vee} \ni \underline{v} \mapsto \Psi_{\mathcal{F}_{\text{gau}}} ({}^\dagger\mathcal{H}\mathcal{T}^\Theta)_{\underline{v}} \stackrel{\text{def}}{=} \Psi_{\mathcal{F}_{\text{gau}}} ({}^\dagger\underline{\mathcal{F}}_{\underline{v}}) \\ \underline{\vee} \ni \underline{v} &\mapsto \infty\Psi_{\mathcal{F}_{\text{env}}} ({}^\dagger\mathcal{H}\mathcal{T}^\Theta)_{\underline{v}} \stackrel{\text{def}}{=} \infty\Psi_{\mathcal{F}_{\underline{v}}}^\dagger \\ \underline{\vee} \ni \underline{v} &\mapsto \infty\Psi_{\mathcal{F}_{\text{gau}}} ({}^\dagger\mathcal{H}\mathcal{T}^\Theta)_{\underline{v}} \stackrel{\text{def}}{=} \infty\Psi_{\mathcal{F}_{\text{gau}}} ({}^\dagger\underline{\mathcal{F}}_{\underline{v}}) \end{aligned}$$

<!-- page 139 -->
— where the various **local** data are equipped with actions by **topological groups** when  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$  and **splittings** [for all  $\underline{v} \in \underline{\mathbb{V}}$ ], as described in detail in Corollary 3.6, (ii), (iii), and Propositions 4.2, (iv); 4.4, (iv) [cf. also Remarks 4.2.1, (ii); 4.4.1] — as well as compatible **evaluation isomorphisms**

$$\begin{aligned} \Psi_{\mathcal{F}_{\text{env}}}(\dagger \mathcal{H} \mathcal{T}^\Theta) &\xrightarrow{\sim} \Psi_{\text{env}}(\dagger \mathfrak{D}_>) \xrightarrow{\sim} \Psi_{\text{gau}}(\dagger \mathfrak{D}_>) \xrightarrow{\sim} \Psi_{\mathcal{F}_{\text{gau}}}(\dagger \mathcal{H} \mathcal{T}^\Theta); \\ \infty \Psi_{\mathcal{F}_{\text{env}}}(\dagger \mathcal{H} \mathcal{T}^\Theta) &\xrightarrow{\sim} \infty \Psi_{\text{env}}(\dagger \mathfrak{D}_>) \xrightarrow{\sim} \infty \Psi_{\text{gau}}(\dagger \mathfrak{D}_>) \xrightarrow{\sim} \infty \Psi_{\mathcal{F}_{\text{gau}}}(\dagger \mathcal{H} \mathcal{T}^\Theta) \end{aligned}$$

as described in detail in Corollary 3.6, (ii) [cf. also Remark 4.2.1, (iv); the left-hand portion of the first display of Proposition 3.4, (i); the first display of Proposition 3.7, (i)], and Propositions 4.2, (iv); 4.4, (iv) [cf. also Corollary 4.5, (iv)].

(v) **(Global Realified Theta and Gaussian Frobenioids)** By applying — i.e., in the fashion of the constructions of Propositions 4.2, (iv); 4.4, (iv) — both labeled [as in (iii) — cf. Remark 4.6.2, (ii), below] and non-labeled versions of the isomorphism “ ${}^\ddagger \mathcal{C}^{\vdash} \xrightarrow{\sim} \mathcal{D}^{\vdash} ({}^\ddagger \mathfrak{D}^{\vdash})$ ” of (ii) to the global Frobenioids “ $\mathcal{D}_{\text{env}}^{\vdash} ({}^\ddagger \mathfrak{D}_{\succ}^\vdash)$ ”, “ $\mathcal{D}_{\text{gau}}^{\vdash} ({}^\ddagger \mathfrak{D}_{\succ}^\vdash)$ ” constructed in Corollary 4.5, (v), one obtains a **functorial algorithm** in the  $\Theta$ -bridge of the first display of (iv), equipped with its gluing to the  $\Theta^\pm$ -bridge associated to  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^\pm \text{ell}}$ , for constructing **Frobenioids**

$$\mathcal{C}_{\text{env}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta), \quad \mathcal{C}_{\text{gau}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$$

— where again we make a slight abuse of the notation “ ${}^\dagger \mathcal{H} \mathcal{T}^\Theta$ ”; we note in passing that the construction of “ $\mathcal{C}_{\text{env}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$ ” is essentially similar to the construction of “ $\mathcal{C}_{\text{tht}}^{\vdash}$ ” in [IUTchI], Example 3.5, (ii) — together with **bijections**  $\text{Prime}(\mathcal{C}_{\text{env}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta)) \xrightarrow{\sim} \underline{\mathbb{V}}$ ,  $\text{Prime}(\mathcal{C}_{\text{gau}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta)) \xrightarrow{\sim} \underline{\mathbb{V}}$  and **isomorphisms of topological monoids**

$$\Phi_{\mathcal{C}_{\text{env}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta), \underline{v}} \xrightarrow{\sim} \Psi_{\mathcal{F}_{\text{env}}} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta)_{\underline{v}}^{\mathbb{R}}; \quad \Phi_{\mathcal{C}_{\text{gau}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta), \underline{v}} \xrightarrow{\sim} \Psi_{\mathcal{F}_{\text{gau}}} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta)_{\underline{v}}^{\mathbb{R}}$$

[cf. the notational conventions of Corollary 4.5, (v)] for each  $\underline{v} \in \underline{\mathbb{V}}$ , as well as **evaluation isomorphisms**

$$\mathcal{C}_{\text{env}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta) \xrightarrow{\sim} \mathcal{D}_{\text{env}}^{\vdash} ({}^\dagger \mathfrak{D}_>^{\vdash}) \xrightarrow{\sim} \mathcal{D}_{\text{gau}}^{\vdash} ({}^\dagger \mathfrak{D}_>^{\vdash}) \xrightarrow{\sim} \mathcal{C}_{\text{gau}}^{\vdash} ({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$$

— i.e., in the fashion of the constructions of Propositions 4.2, (iv); 4.4, (iv), by “conjugating” the evaluation isomorphism of Corollary 4.5, (v), by the isomorphism “ ${}^\ddagger \mathcal{C}^{\vdash} \xrightarrow{\sim} \mathcal{D}^{\vdash} ({}^\ddagger \mathfrak{D}^{\vdash})$ ” of (ii) — which are **compatible**, relative to the **local isomorphisms of topological monoids** for each  $\underline{v} \in \underline{\mathbb{V}}$  discussed above, with the **local evaluation isomorphisms** of (iv).

*Proof.* The various assertions of Corollary 4.6 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

**Remark 4.6.1.** One verifies easily that, in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , the poly-isomorphism  $\Psi_{\dagger \mathcal{F}_{\underline{v}}^+}^{\text{ss}} \xrightarrow{\sim} \Psi_{\text{css}}^{\text{ss}} ({}^\dagger G_{\underline{v}})$  of Proposition 4.2, (ii) [cf. also Remark 4.2.1, (i)], may be *reconstructed algorithmically* from  ${}^\dagger \mathcal{F}_{\underline{v}}^+$ . By contrast, in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , it is *not possible* to reconstruct algorithmically [the non-unit portion of]

<!-- page 140 -->
the corresponding poly-isomorphism  $\Psi_{\dagger\mathcal{F}_v^+}^{\text{ss}} \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}}(\mathcal{D}_v^+)$  of Proposition 4.4, (ii), from  ${}^\dagger\mathcal{F}_v^+$ . That is to say, in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , the *distinguished element* of  $\Psi_{\dagger\mathcal{F}_v^+}^{\text{ss}}$  [i.e., of  $\Psi_{\dagger\mathcal{F}_v^+}^{\mathbb{R}}$ ] is *not preserved* by arbitrary automorphisms of  ${}^\dagger\mathcal{F}_v^+$ . On the other hand, in the context of Corollary 4.6, (ii), if one reconstructs both  $\Psi_{\text{cns}}^{\text{ss}}({}^\dagger\mathfrak{F}^+) \xrightarrow{\sim} \Psi_{\text{cns}}^{\text{ss}}({}^\dagger\mathfrak{D}^+)$  and  ${}^\dagger\mathcal{C}^{|\perp|} \xrightarrow{\sim} \mathcal{D}^{|\perp|}({}^\dagger\mathfrak{D}^+)$  in a *compatible* fashion, then the distinguished elements at  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$  may be computed [in the evident fashion] from the distinguished elements at  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , together with the *structure of the global Frobenioids*  ${}^\dagger\mathcal{C}^{|\perp|}$ ,  $\mathcal{D}^{|\perp|}({}^\dagger\mathfrak{D}^+)$ , i.e., by thinking of these global Frobenioids as “*devices for currency exchange*” between the various “*local currencies*” constituted by the divisor monoids at the various  $\underline{v} \in \underline{\mathbb{V}}$  [cf. [IUTchI], Remark 3.5.1, (ii)].

### Remark 4.6.2.

(i) Similar observations to the observations made in Remark 4.5.1, (i), concerning the content of Corollary 4.5, (i), (iv), may be made in the case of Corollary 4.6, (i), (iv).

(ii) Similar observations to the observations made in Remark 4.5.2, (i), (ii), concerning the content of Corollary 4.5, (iii), may be made in the case of Corollary 4.6, (iii).

### Corollary 4.7. (Group-theoretic Monoids Associated to Base- $\Theta$ NF-Hodge Theaters) *Let*

$${}^\dagger\mathcal{HT}^{\mathcal{D}-\Theta\text{NF}} = ({}^\dagger\mathcal{D}^\odot \xleftarrow{{}^\dagger\phi_*^{\text{NF}}} {}^\dagger\mathfrak{D}_J \xrightarrow{{}^\dagger\phi_*^\odot} {}^\dagger\mathfrak{D}_>)$$

be a  $\mathcal{D}-\Theta\text{NF-Hodge theater}$  [cf. [IUTchI], Definition 4.6, (iii)] which is glued to the  $\mathcal{D}-\Theta^{\pm\text{ell}}$ -Hodge theater  ${}^\dagger\mathcal{HT}^{\mathcal{D}-\Theta^{\pm\text{ell}}}$  of Corollary 4.5 via the functorial algorithm of [IUTchI], Proposition 6.7 [so  $J = T^*$ ] — cf. the discussion of [IUTchI], Remark 6.12.2, (i), (ii).

(i) (Non-realified Global Structures) *There is a functorial algorithm in the category  ${}^\dagger\mathcal{D}^\odot$  for constructing the morphism*

$${}^\dagger\mathcal{D}^\odot \rightarrow {}^\dagger\mathcal{D}^*$$

[i.e., a “category-theoretic version” of the natural morphism of hyperbolic orbicurves  $\underline{\mathcal{C}}_K \rightarrow C_{F_{\text{mod}}}$ ] of [IUTchI], Example 5.1, (i), the monoid/field/pseudo-monoid equipped with natural  $\pi_1({}^\dagger\mathcal{D}^*)-/(\pi_1^{\text{rat}}({}^\dagger\mathcal{D}^*) \rightarrow \pi_1^{\kappa\text{-sol}}({}^\dagger\mathcal{D}^*)\text{-actions}$ 

$$\pi_1({}^\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}^*({}^\dagger\mathcal{D}^\odot), \quad \pi_1({}^\dagger\mathcal{D}^*) \curvearrowright \overline{\mathbb{M}}^*({}^\dagger\mathcal{D}^\odot), \quad \pi_1^{\kappa\text{-sol}}({}^\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\infty^\kappa}^*({}^\dagger\mathcal{D}^\odot)$$

— which are well-defined up to  $\pi_1({}^\dagger\mathcal{D}^*)-/\pi_1^{\kappa\text{-sol}}({}^\dagger\mathcal{D}^*)\text{-conjugacy indeterminacies}$  — of [IUTchI], Example 5.1, (i), the submonoids/subfield/subset of  $\pi_1({}^\dagger\mathcal{D}^*)-/\pi_1^{\text{rat}/\kappa\text{-sol}}({}^\dagger\mathcal{D}^*)-/\pi_1^{\kappa\text{-sol}}({}^\dagger\mathcal{D}^*)\text{-invariants}$ 

$$\mathbb{M}_{\text{mod}}^*({}^\dagger\mathcal{D}^\odot) \subseteq (\pi_1^{\kappa\text{-sol}}({}^\dagger\mathcal{D}^*) \curvearrowright) \mathbb{M}_{\text{sol}}^*({}^\dagger\mathcal{D}^\odot) \subseteq \mathbb{M}^*({}^\dagger\mathcal{D}^\odot),$$

<!-- page 141 -->
$$\overline{\mathbb{M}}_{\text{mod}}^*(\dagger\mathcal{D}^\circ) \subseteq \overline{\mathbb{M}}^*(\dagger\mathcal{D}^\circ), \quad \mathbb{M}_\kappa^*(\dagger\mathcal{D}^\circ) \subseteq \mathbb{M}_{\infty\kappa}^*(\dagger\mathcal{D}^\circ)$$

[cf. [IUTchI], Example 5.1, (i)], the [“corresponding”] **Frobenioids**

$$\mathcal{F}_{\text{mod}}^*(\dagger\mathcal{D}^\circ) \subseteq \mathcal{F}^*(\dagger\mathcal{D}^\circ) \leftarrow \mathcal{F}^\circ(\dagger\mathcal{D}^\circ)$$

— where we write  $\mathcal{F}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)$ ,  $\mathcal{F}^\circ(\dagger\mathcal{D}^\circ)$  for the categories “ $\dagger\mathcal{F}_{\text{mod}}^*$ ”, “ $\dagger\mathcal{F}^\circ$ ” obtained in [IUTchI], Example 5.1, (iii), by taking the “ $\dagger\mathcal{F}^*$ ” of loc. cit. to be  $\mathcal{F}^*(\dagger\mathcal{D}^\circ)$ , and, by abuse of notation, we regard the Frobenioid  $\mathcal{F}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)$  as being equipped with a natural **bijection**

$$\text{Prime}(\mathcal{F}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)) \xrightarrow{\sim} \underline{\vee}$$

[cf. the final portion of [IUTchI], Example 5.1, (v)] — of [IUTchI], Example 5.1, (ii), (iii), and the natural **realification functor**

$$\mathcal{F}_{\text{mod}}^*(\dagger\mathcal{D}^\circ) \rightarrow \mathcal{F}_{\text{mod}}^*\mathbb{R}(\dagger\mathcal{D}^\circ)$$

[cf. [IUTchI], Example 5.1, (vii); [FrdI], Proposition 5.3].

(ii) **(Labels and  $\mathbb{F}_l^*$ -Symmetry)** Recall the bijection

$$\dagger\zeta_* : \text{LabCusp}(\dagger\mathcal{D}^\circ) \xrightarrow{\sim} J \quad (\xrightarrow{\sim} \mathbb{F}_l^*)$$

of [IUTchI], Proposition 4.7, (iii). In the following, we shall use analogous conventions to the conventions applied in Corollary 4.5 concerning **subscripted labels**. Let  $j \in \text{LabCusp}(\dagger\mathcal{D}^\circ)$ . Then there is a **functorial algorithm** in the category  $\dagger\mathcal{D}^\circ$  for constructing an  **$\mathcal{F}$ -prime-strip**

$$\mathcal{F}^\circ(\dagger\mathcal{D}^\circ)|_j$$

— which is well-defined up to **isomorphism** — from  $\mathcal{F}^\circ(\dagger\mathcal{D}^\circ)$  [cf. [IUTchI], Example 5.4, (iv), where we take the “ $\delta$ ” of loc. cit. to be  $j$ ]. Moreover, the natural poly-action of  $\mathbb{F}_l^*$  on  $\dagger\mathcal{D}^\circ$  [cf. [IUTchI], Example 4.3, (iv)] induces **isomorphisms** between the **labeled** data

$$\begin{aligned} & \mathcal{F}^\circ(\dagger\mathcal{D}^\circ)|_j, \quad \mathbb{M}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)_j, \quad \overline{\mathbb{M}}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)_j, \\ & \{\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\text{sol}}^*(\dagger\mathcal{D}^\circ)\}_j, \quad \{\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\infty\kappa}^*(\dagger\mathcal{D}^\circ)\}_j, \\ & \mathcal{F}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)_j \rightarrow \mathcal{F}_{\text{mod}}^*\mathbb{R}(\dagger\mathcal{D}^\circ)_j \end{aligned}$$

[cf. (i)] for **distinct**  $j \in \text{LabCusp}(\dagger\mathcal{D}^\circ)$  [cf. Remark 4.7.2 below]. We shall refer to these isomorphisms as  $[\mathbb{F}_l^*\text{-}]$ **symmetrizing isomorphisms**. Here, the objects equipped with  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*) (\rightarrow \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*))$ -actions are to be regarded as being subject to **independent**  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger\mathcal{D}^\circ)$ -**conjugacy indeterminacies** for **distinct**  $j$ , together with a **single**  $(\pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \rightarrow) \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*)$ -**conjugacy indeterminacy** that is **independent** of  $j$  [cf. the discussion of the final portion of [IUTchI], Example 5.1, (i)]. These symmetrizing isomorphisms are **compatible**, relative to  $\dagger\zeta_*$ , with the  $\mathbb{F}_l^*$ -**symmetry** of the associated  $\mathcal{D}$ -NF-bridge [cf. [IUTchI], Proposition

<!-- page 142 -->
4.9, (i)] and determine diagonal  $\mathcal{F}$ -prime-strips/submonoids/subrings/sub-pseudo-monoids [equipped with a group action subject to conjugacy indeterminacies as described above]/subcategories [cf. Remark 4.7.2 below]

$$(-)_{\langle \mathbb{F}_l^* \rangle} \subseteq \prod_{j \in \mathbb{F}_l^*} (-)_j$$

— where “ $(-) \dots$ ” may be taken to be  $\mathcal{F}^\circ(\dagger \mathcal{D}^\circ)|_{\dots}$  [cf. the discussion of [IUTchI], Example 5.4, (i)],  $\mathbb{M}_{\text{mod}}^\circ(\dagger \mathcal{D}^\circ)|_{\dots}$ ,  $\overline{\mathbb{M}}_{\text{mod}}^\circ(\dagger \mathcal{D}^\circ)|_{\dots}$ ,  $\{\pi_1^{\kappa\text{-sol}}(\dagger \mathcal{D}^*) \curvearrowright \mathbb{M}_{\text{sol}}^\circ(\dagger \mathcal{D}^\circ)\}|_{\dots}$ ,  $\{\pi_1^{\kappa\text{-sol}}(\dagger \mathcal{D}^*) \curvearrowright \mathbb{M}_{\infty\kappa}^\circ(\dagger \mathcal{D}^\circ)\}|_{\dots}$ ,  $\mathcal{F}_{\text{mod}}^\circ(\dagger \mathcal{D}^\circ)|_{\dots}$ , or  $\mathcal{F}_{\text{mod}}^\circ(\dagger \mathcal{D}^\circ)|_{\dots}$  [cf. the discussion of [IUTchI], Example 5.1, (vii)]. [Here, the notion of a “diagonal  $\mathcal{F}$ -prime-strip”, of a “diagonal sub-pseudo-monoid equipped with a group action subject to conjugacy indeterminacies as described above”, or of a “diagonal subcategory” is to be understood in a **purely formal** sense, i.e., as a purely formal notational shorthand for the  $\mathbb{F}_l^*$ -symmetrizing isomorphisms discussed above.]

(iii) (Localization Functors and Realified Global Structures) Let  $j \in \text{LabCusp}(\dagger \mathcal{D}^\circ)$ . For simplicity, write  $\dagger \mathfrak{D}_j = \{\dagger \mathcal{D}_{\underline{v}_j}\}_{\underline{v} \in \underline{\mathbb{V}}}$ ,  $\dagger \mathfrak{D}_j^\perp = \{\dagger \mathcal{D}_{\underline{v}_j}^\perp\}_{\underline{v} \in \underline{\mathbb{V}}}$  for the  $\mathcal{D}$ -,  $\mathcal{D}^\perp$ -prime-strips associated [cf. [IUTchI], Definition 4.1, (iv); [IUTchI], Remark 5.2.1, (i)] to the  $\mathcal{F}$ -prime-strip  $\mathcal{F}^\circ(\dagger \mathcal{D}^\circ)|_j$ . Then there is a **functorial algorithm** in the category  $\dagger \mathcal{D}^\circ$  for constructing [1-]compatible collections of “localization” functors/poly-morphisms [up to isomorphism]

$$\begin{aligned} \mathcal{F}_{\text{mod}}^\circ(\dagger \mathcal{D}^\circ)_j &\rightarrow \mathcal{F}^\circ(\dagger \mathcal{D}^\circ)|_j, \quad \mathcal{F}_{\text{mod}}^\circ(\dagger \mathcal{D}^\circ)_j \rightarrow (\mathcal{F}^\circ(\dagger \mathcal{D}^\circ)|_j)^\mathbb{R} \\ \left\{ \{\pi_1^{\kappa\text{-sol}}(\dagger \mathcal{D}^*) \curvearrowright \mathbb{M}_{\infty\kappa}^\circ(\dagger \mathcal{D}^\circ)\}_j &\rightarrow \mathbb{M}_{\infty\kappa v}(\dagger \mathcal{D}_{\underline{v}_j}) \subseteq \mathbb{M}_{\infty\kappa \times v}(\dagger \mathcal{D}_{\underline{v}_j}) \right\}_{\underline{v} \in \underline{\mathbb{V}}} \end{aligned}$$

— where the superscript “ $\mathbb{R}$ ” denotes the **realification** — as in the discussion of [IUTchI], Example 5.4, (iv), (vi) [cf. also [IUTchI], Definition 5.2, (v), (vii)], together with a natural isomorphism of Frobenioids

$$\mathcal{D}^\perp(\dagger \mathfrak{D}_j^\perp) \xrightarrow{\sim} \mathcal{F}_{\text{mod}}^\circ(\dagger \mathcal{D}^\circ)_j$$

[cf. the notation of Corollary 4.5, (ii)] and, for each  $\underline{v} \in \underline{\mathbb{V}}$ , a natural isomorphism of topological monoids

$$\mathbb{R}_{\geq 0}(\dagger \mathfrak{D}_j^\perp)_{\underline{v}} \xrightarrow{\sim} \Psi_{(\mathcal{F}^\circ(\dagger \mathcal{D}^\circ)|_j)^\mathbb{R}, \underline{v}}$$

— where “ $\Psi_{(\mathcal{F}^\circ(\dagger \mathcal{D}^\circ)|_j)^\mathbb{R}, \underline{v}}$ ” denotes the **divisor monoid** associated to the Frobenioid that constitutes  $(\mathcal{F}^\circ(\dagger \mathcal{D}^\circ)|_j)^\mathbb{R}$  at  $\underline{v}$  — which are **compatible** [cf. Remark 4.7.1 below] with the respective **bijections** involving “Prime $(-)$ ” and the respective **local isomorphisms of topological monoids** [cf. the arrow  $\mathcal{F}_{\text{mod}}^\circ(\dagger \mathcal{D}^\circ)_j \rightarrow (\mathcal{F}^\circ(\dagger \mathcal{D}^\circ)|_j)^\mathbb{R}$  discussed above; Corollary 4.5, (ii)]. Finally, all of these structures are **compatible** with the respective  $\mathbb{F}_l^*$ -symmetrizing isomorphisms [cf. (ii)].

*Proof.* The various assertions of Corollary 4.7 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

<!-- page 143 -->
**Remark 4.7.1.** Similar observations to the observations made in Remark 4.5.2, (i), (ii), concerning the  $\mathbb{F}_l^{\times\pm}$ -symmetrizing isomorphisms of Corollary 4.5, (iii), may be made in the case of the  $\mathbb{F}_l^*$ -symmetrizing isomorphisms of Corollary 4.7, (ii).

**Remark 4.7.2.** In the context of Corollary 4.7, (ii), we recall from Remarks 3.5.2, (iii); 4.5.3, (i), that unlike the case with  $\mathbb{F}_l^{\times\pm}$ -symmetry, in the case of  $\mathbb{F}_l^*$ -symmetry, it is **not** possible to establish the sort of **conjugate synchronization** given in Corollary 4.5, (iii), since the  $\mathbb{F}_l^*$ -symmetry involves — i.e., more precisely, arises from *conjugation by elements with nontrivial image* in — the **arithmetic** portion [i.e., the absolute Galois group of the base field] of the global arithmetic fundamental groups involved [cf. the discussion of how “ $G_K$ -conjugacy indeterminacies give rise to  $G_v$ -conjugacy indeterminacies” in Remark 2.5.2, (iii)]. It is precisely this state of affairs that obliges us, in Corollary 4.7, (ii), to work with

- (a)  **$\mathcal{F}$ -prime-strips**, as opposed to the corresponding *ind-topological monoids with Galois actions* as in Corollary 4.5, (iii), and with
- (b) the various objects introduced in Corollary 4.7, (i), that are equipped with **sub-/super-scripts**

“mod”, “sol”, “ $\kappa$ -sol”, or “ $\infty\kappa$ ”

— corresponding to “ $F_{\text{mod}}$ ”, “ $F_{\text{sol}}$ ”, “ $\pi_1^{\kappa\text{-sol}}(-)$ ”, or “ $\infty\kappa$ -coric rational functions” — **or** [as in the case of “ $\pi_1^{\text{rat}/\kappa\text{-sol}}(-)$ ”] are only defined up to **certain conjugacy indeterminacies**, as opposed to the objects not equipped with such subscripts or not subject to such conjugacy indeterminacies.

That is to say, both (a) and (b) allow one to *ignore* the various *independent* — i.e., *non-synchronizable* — *conjugacy indeterminacies* that occur at the various distinct labels as a consequence of the **single basepoint** with respect to which one considers both the *labels* and the *labeled objects* [cf. the discussion of Remark 3.5.2, (ii)]. Here, it is also useful to observe that by working with the various objects introduced in Corollary 4.7, (i), that are equipped with a *sub-/super-script* “mod”, “sol”, or “ $\kappa$ -sol” — i.e., on which the various conjugacy indeterminacies involved act in a *synchronized* fashion — one may construct the various *diagonal subcategories* associated to the corresponding *Frobenioids* in a fashion in which one is not obliged to contend with the technical subtleties that arise from independent conjugacy indeterminacies at distinct labels [cf. the discussion of “Galois-invariants/Galois-orbits” in Remark 3.8.3, (ii)]. In [IUTchIII], the **ring structure** on these objects equipped with a subscript “mod” will be applied as a sort of **translation apparatus** between “ $\boxplus$ -line bundles” [i.e., arithmetic line bundles thought of as *additive modules* with additional structure] and “ $\boxtimes$ -line bundles” [i.e., arithmetic line bundles thought of “multiplicatively” or “idélically”, as in the theory of Frobenioids] — cf. [AbsTopIII], Definition 5.3, (i), (ii).

**Remark 4.7.3.** At this point, it is of interest to review the significance of the  $\mathbb{F}_l^{\times\pm}$ - and  $\mathbb{F}_l^*$ -symmetries in the context of the theory of the present §4.

(i) First, we recall that, in the context of the present series of papers, the “ $\mathbb{F}_l$ ” that appears in the notation “ $\mathbb{F}_l^{\times\pm}$ ” and “ $\mathbb{F}_l^*$ ” is to be thought of — since  $l$  is

<!-- page 144 -->
“*large*” — as a sort of **finite approximation** of the ring of rational integers  $\mathbb{Z}$  [cf. the discussion of [IUTchI], Remark 6.12.3, (i)]. That is to say, the  $\mathbb{F}_l^{\times\pm}$ -symmetry corresponds to the **additive** structure of  $\mathbb{Z}$ , while the  $\mathbb{F}_l^*$ -symmetry corresponds to the **multiplicative** structure of  $\mathbb{Z}$ . Since the “ $\mathbb{F}_l$ ” under consideration arises from the torsion points of an elliptic curve, it is natural — especially in light of the central role played in the present series of papers by  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  — to think of the “ $\mathbb{Z}$ ” under consideration as the Galois group “ $\underline{\mathbb{Z}}$ ” of the *universal combinatorial covering of the Tate curves* that appear at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  [cf. the discussion at the beginning of [EtTh], §1]. In particular, in light of the theory of Tate curves, it is natural to think of this “ $\mathbb{Z}$ ” as representing a sort of universal version of the **value group** associated to a local field that occurs at a  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , and to think of the element  $0 \in \mathbb{Z}$  — hence, the **label**

$$0 \in |\mathbb{F}_l|$$

— as representing the **units**.

(ii) Perhaps the most fundamental difference between the  $\mathbb{F}_l^{\times\pm}$ - and  $\mathbb{F}_l^*$ -symmetries lies in the fact that the  $\mathbb{F}_l^{\times\pm}$ -symmetry involves the **zero label**  $0 \in |\mathbb{F}_l|$  [cf. the discussion of [IUTchI], Remark 6.12.5]. In particular, the  $\mathbb{F}_l^{\times\pm}$ -symmetry is suited to application to the “*units*” — i.e., to the various local “ $\mathcal{O}^\times$ ” and “ $\mathcal{O}^\times\mu$ ” that appear in the theory. At a more technical level, this relationship between the  $\mathbb{F}_l^{\times\pm}$ -symmetry and “ $\mathcal{O}^\times$ ” may be seen in the theory of §3 [cf. also Corollaries 4.5, (iii); 4.6, (iii)]. That is to say, in §3 [cf. the discussion of Remark 3.8.3], the  $\mathbb{F}_l^{\times\pm}$ -symmetry is applied precisely to establish **conjugate synchronization**, which, in turn, will be applied eventually to establish the crucial **coricity of “ $\mathcal{O}^\times\mu$ ”** in the context of the  $\Theta_{\text{gau}}^\times\mu$ -link [cf. Corollary 4.10, (iv), below]. Here, let us observe that the conjugate synchronization, established by means of the  $\mathbb{F}_l^{\times\pm}$ -symmetry, of copies of the absolute Galois group of the local base field at various  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$  is a very delicate property that *depends quite essentially on the “arithmetic holomorphic structure” of the Hodge theaters under consideration*. That is to say, from the point of view of the theory of §1, conjugate synchronization in one Hodge theater *fails to be compatible* with conjugate synchronization in another Hodge theater with a *distinct* arithmetic holomorphic structure. Put another way, from the point of view of the theory of §1, conjugate synchronization can only be naturally formulated in a **uniradial** fashion. This uniradiality may also be seen at a *purely combinatorial level*, as we shall discuss in Remark 4.7.4 below. On the other hand, if one passes to *mono-analyticizations* — e.g., to **mono-analytic processions** — then the *mono-analytic “ $\mathcal{O}^\times\mu$ ”* that appears in the  $\Theta_{\text{gau}}^\times\mu$ -link [cf. Corollary 4.10, (iv), below] is, by contrast, **coric**. That is to say, by relating the *zero label*, which is common to *distinct arithmetic holomorphic structures*, to the various *nonzero labels*, which belong to a *single fixed arithmetic holomorphic structure*, the condition of invariance with respect to the  $\mathbb{F}_l^{\times\pm}$ -symmetry may — e.g., in the case of the *mono-analytic “ $\mathcal{O}^\times\mu$ ”* — amount to a condition of **coricity**. In particular, in the case of the *mono-analytic “ $\mathcal{O}^\times\mu$ ”*,

the  $\mathbb{F}_l^{\times\pm}$ -symmetry plays the role of establishing the **coric pieces** — i.e., components which are “**uniform**” with respect to *all of the distinct arithmetic holomorphic structures* involved — of the **apparatus** to be established in the present series of papers.

<!-- page 145 -->
This **dual role** — i.e., consisting of both **uniradial** and **coric** aspects — played by the  $\mathbb{F}_l^{\times\pm}$ -symmetry is to be considered in contrast to the **strictly multiradial** role [cf. (iii) below] played by the  $\mathbb{F}_l^*$ -symmetry. Also, in this context, we observe that the *symmetrization*, effected by the  $\mathbb{F}_l^{\times\pm}$ -symmetry, between *zero* and *nonzero labels* may be thought of, from the point of view of (i), as a symmetrization between [local] **units** and **value groups** and, hence, in particular, is *reminiscent* of the **intertwining** of units and value groups effected by the **log-link** [cf. [IUTchIII], Remark 3.12.2, (i), (ii)], as well as of the *crucial compatibility* between the  $\mathbb{F}_l^{\times\pm}$ -symmetrizing isomorphisms [i.e., that give rise to the *conjugate synchronization*] and the **log-link** [cf. [IUTchIII], Remark 1.3.2].

(iii) The significance of the  $\mathbb{F}_l^*$ -symmetry lies, in a word, in the fact that it allows one to **separate the zero label** from the nonzero labels. From the point of view of the theory of the present series of papers, this property makes the  $\mathbb{F}_l^*$ -symmetry well-suited for the *construction/description of the internal structure of the Gaussian monoids*, which are, in effect, “distributions” or “functions” of a parameter  $j \in \mathbb{F}_l^*$  [cf. Corollaries 4.5, (iv), (v); 4.6, (iv), (v)]. Here, we note that this separation of the zero label — which parametrizes *coric data* that is *common to distinct arithmetic holomorphic structures* — from the nonzero labels — which parametrize the components of the Gaussian monoid associated to a *particular arithmetic holomorphic structure* — is crucial from the point of view of *describing the Gaussian monoid* associated to a particular arithmetic holomorphic structure in terms that may be understood from the point of view of some “*alien*” arithmetic holomorphic structure. Put another way, from the point of view of the theory of §1, the  $\mathbb{F}_l^*$ -symmetry admits a natural **multiradial** formulation. This multiradiality may also be seen at a *purely combinatorial level*, as we shall discuss in Remark 4.7.4 below. In this context, it is important to note that if one thinks of the **coric constant distribution**, labeled by zero, as embedded via the *diagonal embedding* into the various products parametrized by  $j \in \mathbb{F}_l^*$  that appear in the construction of the Gaussian monoids [cf. the isomorphisms that appear in the final displays of Corollaries 4.5, (iii); 4.6, (iii)], then it is natural to think of the *volumes* computed at each  $j \in \mathbb{F}_l^*$  as being assigned a **weight**  $1/l^*$  — i.e., so that the diagonal embedding of the constant distribution is compatible with taking the *constant distribution* to be of **weight** 1 [cf. the discussion of [IUTchI], Remark 5.4.2]. Put another way, from the point of view of “*computation of weighted volumes*”, the various **nonzero**  $j \in \mathbb{F}_l^*$  are “**subordinate**” to  $0 \in |\mathbb{F}_l|$  — i.e.,  $\mathbb{F}_l^* \ni j \ll 0$ . In particular, to *symmetrize*, in the context of the internal structure of the Gaussian monoids, the zero and nonzero labels [i.e., as in the case of the  $\mathbb{F}_l^{\times\pm}$ -symmetry!] amounts to allowing a relation

$$“0 \ll 0”$$

— which is *absurd* [i.e., in the sense that it *fails to be compatible* with weighted volume computations]!

#### **Remark 4.7.4.**

(i) One way to understand the underlying **combinatorial structure** of the **uniradiality** of the  $\mathbb{F}_l^{\times\pm}$ -symmetry and the **multiradiality** of the  $\mathbb{F}_l^*$ -symmetry [cf. the discussion of Remark 4.7.3, (ii), (iii)] is to consider these symmetries — which

<!-- page 146 -->
are defined relative to some given *arithmetic holomorphic structure* [or, at a more technical level, some given  $\Theta^{\pm\text{ell}}NF\text{-}Hodge\text{ theater}$  — cf. [IUTchI], Definition 6.13, (i)] — in the context of the **étale-pictures** that arise from each of these symmetries [cf. [IUTchI], Corollaries 4.12, 6.10]. In the case of the  $\mathbb{F}_l^{\times\pm}$  (respectively,  $\mathbb{F}_l^{*-}$ ) symmetry, this étale-picture consists of a collection of copies of  $\mathbb{F}_l$  (respectively,  $|\mathbb{F}_l| = \mathbb{F}_l^* \cup \{0\}$ ), each copy corresponding to a *single arithmetic holomorphic structure*, which are *glued together* at the *coric label*  $0 \in \mathbb{F}_l$  (respectively,  $0 \in |\mathbb{F}_l|$ ). In Fig. 4.1 (respectively, 4.2) below, an illustration is given of such an étale-picture, in which the notation “ $\pm$ ” (respectively, “ $*$ ”) is used to denote the various elements of  $\mathbb{F}_l \setminus \{0\}$  (respectively,  $\mathbb{F}_l^{*-}$ ) in each copy of  $\mathbb{F}_l$  (respectively,  $|\mathbb{F}_l|$ ). Moreover, on each copy of  $\mathbb{F}_l$  (respectively,  $|\mathbb{F}_l|$ ) — labeled, say, by some *spoke*  $\alpha$  [corresponding to a single arithmetic holomorphic structure] — one has a natural action of a “corresponding copy” of  $\mathbb{F}_l^{\times\pm}$  (respectively,  $\mathbb{F}_l^{*-}$ ).

(ii) The fundamental difference between the simple combinatorial models of the étale-pictures considered in (i) lies in the fact that whereas

- (a) in the case of the  $\mathbb{F}_l^{\times\pm}$ -symmetry, the  $\mathbb{F}_l^{\times\pm}$ -actions on distinct spokes **fail to commute** with one another,
- (b) in the case of the  $\mathbb{F}_l^{*-}$ -symmetry, the  $\mathbb{F}_l^{*-}$ -actions on distinct spokes **commute** with one another and, moreover, are **compatible** with the **permutations of spokes** discussed in [IUTchI], Corollary 4.12, (iii).

Indeed, the noncommutativity, or “*incompatibility with simultaneous execution at distinct spokes*” [cf. Remark 1.9.1], of (a) is a direct consequence of the *inclusion of the zero label* in the  $\mathbb{F}_l^{\times\pm}$ -symmetry and may be thought of as a sort of **prototypical combinatorial representation** of the phenomenon of **uniradiality**. By contrast, the commutativity, or “*compatibility with simultaneous execution at distinct spokes*” [cf. Remark 1.9.1], of (b) is a direct consequence of the *exclusion of the zero label* from the  $\mathbb{F}_l^{*-}$ -symmetry and may be thought of as a sort of prototypical combinatorial representation of the phenomenon of **multiradiality**. Note that in the case of the  $\mathbb{F}_l^{\times\pm}$ -symmetry, it is also a direct consequence of the inclusion of the zero label that the condition of *invariance* with respect to the  $\mathbb{F}_l^{\times\pm}$ -actions on all of the spokes may be thought of as a condition of “*uniformity*” among the elements of the copies of  $\mathbb{F}_l$  at the various spokes, hence as a sort of *coricity* [cf. the discussion of Remark 4.7.3, (ii)].

![Fig. 4.1 (picture of the figure from the PDF)](figures/IUTch-II/p146-fig-4.1.png)

Fig. 4.1: Étale-picture of  $\mathbb{F}_l^{\times\pm}$ -symmetries

<!-- page 147 -->
![Fig. 4.2 (picture of the figure from the PDF)](figures/IUTch-II/p147-fig-4.2.png)

Fig. 4.2: Étale-picture of  $\mathbb{F}_l^*$ -symmetries

(iii) Although the combinatorial versions of uniradiality and multiradiality discussed in (ii) above are not formulated in terms of the formalism of *uniradial* and *multiradial environments* developed in §1 [cf. Example 1.7, (ii)], it is not difficult to produce such a formulation. For instance, one may take the *coric data* to consist of objects of the form “ $0_\alpha$ ” — i.e., the zero label, subscripted by the label  $\alpha$  associated to some spoke. For any two spokes  $\alpha, \beta$ , we define the set of arrows

$$0_\alpha \rightarrow 0_\beta$$

to consist of precisely one element  $(\alpha, \beta)$ . We then take, in the case of the  $\mathbb{F}_l^{\times \pm}$ - (respectively,  $\mathbb{F}_l^*$ -) symmetry, the *radial data* to consist of a copy  $(\mathbb{F}_l)_\alpha$  (respectively,  $|\mathbb{F}_l|_\alpha$ ) of  $\mathbb{F}_l$  (respectively,  $|\mathbb{F}_l|$ ) subscripted by the label  $\alpha$  associated to some spoke. For any two spokes  $\alpha, \beta$ , we define the set of arrows

$$(\mathbb{F}_l)_\alpha \rightarrow (\mathbb{F}_l)_\beta \quad (\text{respectively, } |\mathbb{F}_l|_\alpha \rightarrow |\mathbb{F}_l|_\beta)$$

to consist of *precisely one element* if the actions  $(\mathbb{F}_l^{\times \pm})_\gamma \curvearrowright (\mathbb{F}_l)_\gamma$  (respectively,  $(\mathbb{F}_l^*)_\gamma \curvearrowright (|\mathbb{F}_l|)_\gamma$ ), for  $\gamma = \alpha, \beta$ , determine an action of

$$(\mathbb{F}_l^{\times \pm})_\alpha \times (\mathbb{F}_l^{\times \pm})_\beta \quad (\text{respectively, } (\mathbb{F}_l^*)_\alpha \times (\mathbb{F}_l^*)_\beta)$$

on the co-product  $(\mathbb{F}_l)_\alpha \amalg_0 (\mathbb{F}_l)_\beta$  (respectively,  $(|\mathbb{F}_l|)_\alpha \amalg_0 (|\mathbb{F}_l|)_\beta$ ) obtained by *identifying* the respective zero labels  $0_\alpha, 0_\beta$ , and to equal the *empty set* if such an action does not exist. Then one has a natural *radial functor*  $(\mathbb{F}_l)_\alpha \mapsto 0_\alpha$  (respectively,  $|\mathbb{F}_l|_\alpha \mapsto 0_\alpha$ ) that associates coric data to radial data. Moreover, the resulting *radial environment* is easily seen to be *uniradial* (respectively, *multiradial*). We leave the routine details to the reader. Finally, we note in passing that the formulation involving products given above is reminiscent both of the discussion of the *switching functor* in Example 1.7, (iii), and of the discussion of *parallel transport via connections* in Remark 1.7.1.

**Remark 4.7.5.** In the context of the discussion of the combinatorial models of the  $\mathbb{F}_l^{\times \pm}$ - and  $\mathbb{F}_l^*$ -symmetries in Remark 4.7.4, it is useful to recall that the  $\mathbb{F}_l^{\times \pm}$ - and  $\mathbb{F}_l^*$ -symmetries correspond, respectively, to the *additive* and *multiplicative* structures of the field  $\mathbb{F}_l$  — which [cf. Remark 4.7.3, (i)] we wish to think of as a sort of *finite approximation of the ring  $\mathbb{Z}$* . That is to say, from the point of view of the theory of the present series of papers,

- (a) the  $\mathbb{F}_l^{\times \pm}$ - and  $\mathbb{F}_l^*$ -symmetries correspond, respectively, to the *two combinatorial dimensions* — i.e., *addition* and *multiplication* — of a ring [cf. the discussion of [AbsTopIII], §I3].

<!-- page 148 -->
Moreover, in the context of the discussion of Remark 4.7.3, (i), concerning *units* and *value groups*, it is useful to recall that these two combinatorial dimensions may be thought of as corresponding to

- (b) the *units* and *value group* of a mixed-characteristic nonarchimedean or complex archimedean local field [cf. the discussion of [AbsTopIII], §I3]

or, alternatively, to

- (c) the *two cohomological dimensions* of the absolute Galois group of a mixed-characteristic nonarchimedean local field or the *two underlying real dimensions* of a complex archimedean local field [cf. the discussion of [AbsTopIII], §I3].

Finally, the *hierarchical structure* of these two dimensions — i.e., the way in which “*one dimension [i.e., multiplication] is piled on top of the other [i.e., addition]*” — is reflected in the

- (d) *subordination structure* “ $\ll$ ”, relative to the computation of weighted volumes, of *nonzero labels* with respect to the *zero label* [cf. the discussion of Remark 4.7.3, (iii)].

as well as in the fact that

- (e) the  $\mathbb{F}_l^{\times \pm}$ -symmetry arises from the conjugation action of the *geometric fundamental group* [cf. Remarks 3.5.2, (iii); 4.5.3, (i)], whereas the  $\mathbb{F}_l^*$ -symmetry arises from the conjugation action of the *absolute Galois group of the global base field* [cf. Remark 4.7.2]

— i.e., where we recall that the *arithmetic fundamental groups* involved may be thought of as having a natural *hierarchical structure* constituted by their *extension structure* [corresponding to the natural outer action of the absolute Galois group of the base field on the geometric fundamental group].

**Remark 4.7.6.** One important observation in the context of Corollary 4.7, (i), is that it makes sense to consider **non-realified global Frobenioids** [corresponding, e.g., to “ $F_{\text{mod}}$ ”] *only* in the case of the  $\mathbb{F}_l^*$ -symmetry. Indeed, in order to consider the field “ $F_{\text{mod}}$ ” from an *anabelian*, or *Galois-theoretic*, point of view, it is necessary to consider the *full profinite group*  $\Pi_{C_F}$  — i.e., not just the open subgroups  $\Pi_{\underline{C}_K}$ ,  $\Pi_{\underline{X}_K}$  of  $\Pi_{C_F}$  which give rise, respectively, to the global portions of the  $\mathbb{F}_l^*$ - and  $\mathbb{F}_l^{\times \pm}$ -symmetries [cf. [IUTchI], Definition 4.1, (v); [IUTchI], Definition 6.1, (v)]. On the other hand, to work with the *abstract topological group*  $\Pi_{C_F}$  means that the subgroups  $\Pi_{\underline{C}_K}$ ,  $\Pi_{\underline{X}_K}$  of  $\Pi_{C_F}$  are *only well-defined up to  $\Pi_{C_F}$ -conjugacy*. That is to say, in this context, the subgroups  $\Pi_{\underline{C}_K}$ ,  $\Pi_{\underline{X}_K}$  are only well-defined up to automorphisms arising from their *normalizers* in  $\Pi_{C_F}$  [cf. the discussion of [IUTchI], Remark 6.12.6, (iii), (iv)]. In particular, in the present context, one is obliged to regard these groups  $\Pi_{\underline{C}_K}$ ,  $\Pi_{\underline{X}_K}$  as being subject to indeterminacies arising from the natural  $\mathbb{F}_l^*$ -poly-actions [i.e., actions by a group that surjects naturally onto  $\mathbb{F}_l^*$  — cf. [IUTchI], Example 4.3, (iv)] on these groups — that is to say, subject to indeterminacies arising from the natural  $\mathbb{F}_l^*$ -symmetries of these groups. Here, it is important to note that one cannot simply “form the quotient by the indeterminacy constituted by these  $\mathbb{F}_l^*$ -symmetries” since this would give

<!-- page 149 -->
rise to “**label-crushing**”, i.e., to identifying to a single point the *distinct labels*  $j \in \mathbb{F}_l^*$ , which play a crucial role in the construction of the *Gaussian monoids* [cf. the discussion of [IUTchI], Remark 4.7.1]. But then the  $\mathbb{F}_l^*$ -symmetries of  $\Pi_{\mathcal{C}_K}$ ,  $\Pi_{\underline{X}_K}$  that one must contend with necessarily involve *conjugation by elements of the absolute Galois groups of the global base fields* involved, hence are *fundamentally incompatible* with the establishment of *conjugate synchronization* [cf. the discussion of Remark 4.7.2]. That is to say, just as it is necessary to

- (a) **isolate** the  $\mathbb{F}_l^{\times \pm}$ -**symmetry** from the  $\mathbb{F}_l^*$ -symmetry in order to establish **conjugate synchronization** [cf. the discussion of Remark 4.7.2],

it is also necessary to

- (b) **isolate** the  $\mathbb{F}_l^*$ -**symmetry** from the  $\mathbb{F}_l^{\times \pm}$ -symmetry in order to work with **Galois-theoretic** representations of the **global base field**  $F_{\text{mod}}$ .

Indeed, in this context, it is useful to recall that one of the fundamental themes of the theory of the present series of papers consists precisely of the **dismantling** of the two [*a priori intertwined!*] *combinatorial dimensions of a ring* [cf. Remarks 4.7.3, 4.7.5; [AbsTopIII], §I3].

**Remark 4.7.7.** The theory of “*tempered versus profinite conjugates*” developed in [IUTchI], §2, is applied in the proof of Corollary 2.4, (i), in a setting which ultimately [cf. Remark 2.6.2, (i); Corollary 4.5, (iii)] is seen to amount to a certain local portion [at  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ] of a  $[\mathcal{D}-]\Theta^{\pm \text{ell}}$ -**Hodge theater** — i.e., a setting in which one considers the  $\mathbb{F}_l^{\times \pm}$ -**symmetry**. On the other hand, in [IUTchI], Remark 4.5.1, (iii), a discussion is given in which this theory of “*tempered versus profinite conjugates*” developed in [IUTchI], §2, is applied in a setting which constitutes a certain local portion [at  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ] of a  $[\mathcal{D}-]\Theta\text{NF-Hodge theater}$ . In this context, it is useful to note that the point of view of this discussion given in [IUTchI], Remark 4.5.1, (iii), may be regarded as “*implicit*” in the point of view of the theory of the present §4 in the following sense: The *profinite conjugacy indeterminacies* that occur in an  $[\mathcal{D}-]\Theta\text{NF-Hodge theater}$  [cf. [IUTchI], Remark 4.5.1, (iii)] are linked via the *gluing operation* discussed in [IUTchI], Remark 6.12.2, (i), (ii) — cf. Corollaries 4.6, (iv); 4.7 — to the *profinite conjugacy indeterminacies* that occur in an  $[\mathcal{D}-]\Theta^{\pm \text{ell}}$ -Hodge theater [cf. Remarks 2.5.2, (ii), (iii); 2.6.2, (i); 4.5.3, (iii)], i.e., to the profinite conjugacy indeterminacies that are “*resolved*” in the proof of Corollary 2.4, (i), by applying the theory of [IUTchI], §2.

**Corollary 4.8.** (**Frobenioid-theoretic Monoids Associated to  $\Theta\text{NF-Hodge Theaters}$** ) *Let*

$${}^\dagger \mathcal{H} \mathcal{T}^{\Theta \text{NF}} = ({}^\dagger \mathcal{F}^\otimes \quad \leftarrow \text{--} \quad {}^\dagger \mathcal{F}^\odot \quad \overset{{}^\dagger \psi_{\ast}^{\text{NF}}}{\longleftarrow} \quad {}^\dagger \mathfrak{F}_J \quad \overset{{}^\dagger \psi_{\ast}^\odot}{\longrightarrow} \quad {}^\dagger \mathfrak{F}_> \quad \rightarrow \quad {}^\dagger \mathcal{H} \mathcal{T}^\odot)$$

*be a  $\Theta\text{NF-Hodge theater}$  [cf. [IUTchI], Definition 5.5, (iii)] which lifts the  $\mathcal{D}\text{-}\Theta\text{NF-Hodge theater} {}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$  of Corollary 4.7 and is **glued** to the  $\Theta^{\pm \text{ell}}$ -**Hodge theater} {}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}}} of Corollary 4.6 via the functorial algorithm of [IUTchI], Proposition 6.7 [so  $J = T^*$ ] — cf. the discussion of [IUTchI], Remark 6.12.2, (i), (ii).***

<!-- page 150 -->
(i) **(Non-realified Global Structures)** *There is a functorial algorithm in the category  ${}^\dagger\mathcal{F}^\circ$  [or in the category  ${}^\dagger\mathcal{F}^*$ ] — cf. the discussion of [IUTchI], Example 5.1, (v), (vi), concerning isomorphisms of cyclotomes and related Kummer maps — for constructing Kummer isomorphisms of pseudo-monoids [the first two of which are equipped with group actions and well-defined up to a single conjugacy indeterminacy]*

$$\left\{ \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright {}^\dagger\mathbb{M}_{\infty\kappa}^* \right\} \xrightarrow{\sim} \left\{ \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\infty\kappa}^*(\dagger\mathcal{D}^\circ) \right\}, \quad {}^\dagger\mathbb{M}_\kappa^* \xrightarrow{\sim} \mathbb{M}_\kappa^*(\dagger\mathcal{D}^\circ)$$

and, hence, by **restricting Kummer classes** as in the discussion of [IUTchI], Example 5.1, (v), natural “**Kummer-theoretic**” isomorphisms

$$\begin{aligned} \left\{ \pi_1(\dagger\mathcal{D}^*) \curvearrowright {}^\dagger\mathbb{M}^* \right\} &\xrightarrow{\sim} \left\{ \pi_1(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}^*(\dagger\mathcal{D}^\circ) \right\} \\ \left\{ \pi_1(\dagger\mathcal{D}^*) \curvearrowright {}^\dagger\overline{\mathbb{M}}^* \right\} &\xrightarrow{\sim} \left\{ \pi_1(\dagger\mathcal{D}^*) \curvearrowright \overline{\mathbb{M}}^*(\dagger\mathcal{D}^\circ) \right\} \\ \left\{ \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright {}^\dagger\mathbb{M}_{\text{sol}}^* \right\} &\xrightarrow{\sim} \left\{ \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\text{sol}}^*(\dagger\mathcal{D}^\circ) \right\} \\ {}^\dagger\mathbb{M}_{\text{mod}}^* &\xrightarrow{\sim} \mathbb{M}_{\text{mod}}^*(\dagger\mathcal{D}^\circ), \quad {}^\dagger\overline{\mathbb{M}}_{\text{mod}}^* \xrightarrow{\sim} \overline{\mathbb{M}}_{\text{mod}}^*(\dagger\mathcal{D}^\circ) \end{aligned}$$

— which may be interpreted as a **compatible collection of isomorphisms of Frobenioids**

$$\begin{aligned} {}^\dagger\mathcal{F}^\circ &\xrightarrow{\sim} \mathcal{F}^\circ(\dagger\mathcal{D}^\circ), \quad {}^\dagger\mathcal{F}^* \xrightarrow{\sim} \mathcal{F}^*(\dagger\mathcal{D}^\circ) \\ {}^\dagger\mathcal{F}_{\text{mod}}^* &\xrightarrow{\sim} \mathcal{F}_{\text{mod}}^*(\dagger\mathcal{D}^\circ), \quad {}^\dagger\mathcal{F}_{\text{mod}}^*\mathbb{R} \xrightarrow{\sim} \mathcal{F}_{\text{mod}}^*\mathbb{R}(\dagger\mathcal{D}^\circ) \end{aligned}$$

[cf. the discussion of [IUTchI], Example 5.1, (ii), (iii)].

(ii) **(Labels and  $\mathbb{F}_l^*$ -Symmetry)** *In the notation of Corollary 4.7, (ii), the collection of isomorphisms of Corollary 4.6, (i) [applied to the  $\mathcal{F}$ -prime-strips of the capsule  ${}^\dagger\mathfrak{F}_J$ ; cf. also the discussion of [IUTchI], Example 5.4, (iv)], together with the isomorphisms of (i) above, determine, for each  $j \in \text{LabCusp}(\dagger\mathcal{D}^\circ)$  ( $\xrightarrow{\sim} J$ ) [cf. the bijection  ${}^\dagger\zeta_*$  of Corollary 4.7, (ii)], a collection of isomorphisms*

$$\begin{aligned} {}^\dagger\mathfrak{F}_j &\xrightarrow{\sim} {}^\dagger\mathcal{F}^\circ|_j \xrightarrow{\sim} \mathcal{F}^\circ(\dagger\mathcal{D}^\circ)|_j \\ ({}^\dagger\mathbb{M}_{\text{mod}}^*)_j &\xrightarrow{\sim} \mathbb{M}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)_j, \quad ({}^\dagger\overline{\mathbb{M}}_{\text{mod}}^*)_j \xrightarrow{\sim} \overline{\mathbb{M}}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)_j \\ \{ \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright {}^\dagger\mathbb{M}_{\text{sol}}^* \}_j &\xrightarrow{\sim} \{ \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\text{sol}}^*(\dagger\mathcal{D}^\circ) \}_j \\ \{ \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright {}^\dagger\mathbb{M}_{\infty\kappa}^* \}_j &\xrightarrow{\sim} \{ \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\infty\kappa}^*(\dagger\mathcal{D}^\circ) \}_j \\ ({}^\dagger\mathcal{F}_{\text{mod}}^*)_j &\xrightarrow{\sim} \mathcal{F}_{\text{mod}}^*(\dagger\mathcal{D}^\circ)_j, \quad ({}^\dagger\mathcal{F}_{\text{mod}}^*\mathbb{R})_j \xrightarrow{\sim} \mathcal{F}_{\text{mod}}^*\mathbb{R}(\dagger\mathcal{D}^\circ)_j \end{aligned}$$

as well as  $[\mathbb{F}_l^*\text{-symmetrizing isomorphisms, induced by the natural poly-action of } \mathbb{F}_l^* \text{ on } {}^\dagger\mathcal{F}^\circ$  [cf. [IUTchI], Example 4.3, (iv); [IUTchI], Corollary 5.3, (i)], between the data indexed by distinct  $j \in \text{LabCusp}(\dagger\mathcal{D}^\circ)$ . Here, [just as in Corollary 4.7, (ii)] the objects equipped with  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*) (\rightarrow \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*))$ -actions are to be regarded as being subject to **independent  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger\mathcal{D}^\circ)$ -conjugacy indeterminacies for distinct }  $j$ , together with a single  $(\pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \rightarrow) \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*)$ -conjugacy**

<!-- page 151 -->
**indeterminacy that is independent of  $j$**  [cf. the discussion of the final portion of [IUTchI], Example 5.1, (i)]. Moreover, these symmetrizing isomorphisms are **compatible**, relative to  ${}^\dagger\zeta_*$  [cf. Corollary 4.7, (ii)], with the  $\mathbb{F}_l^*$ -symmetry of the associated NF-bridge [cf. [IUTchI], Proposition 4.9, (i); [IUTchI], Corollary 5.6, (ii)] and determine various **diagonal  $\mathcal{F}$ -prime-strips/submonoids/subrings/subpseudo-monoids** [equipped with a group action subject to conjugacy indeterminacies as described above]/**subcategories**

$$(-)_{\langle \mathbb{F}_l^* \rangle} \subseteq \prod_{j \in \mathbb{F}_l^*} (-)_j$$

[i.e., relative to the conventions discussed in Corollary 4.7, (ii); cf. also Remark 4.7.2].

(iii) **(Localization Functors and Realified Global Structures)** Let  $j \in \text{LabCusp}({}^\dagger\mathcal{D}^\otimes)$ . In the following, objects associated to an  $\mathcal{F}$ -prime-strip labeled by  $j$  at an element  $v \in \mathbb{V}_{\text{mod}}$  will be denoted by means of a label “ $v_j$ ”. Then there is a **functorial algorithm** in the NF-bridge  $({}^\dagger\mathfrak{F}_J \rightarrow {}^\dagger\mathcal{F}^\otimes \dashrightarrow {}^\dagger\mathcal{F}^\otimes)$  for constructing mutually [1-]compatible collections of “localization” functors/poly-morphisms [up to isomorphism]

$$\begin{aligned} ({}^\dagger\mathcal{F}_{\text{mod}}^*)_j &\rightarrow {}^\dagger\mathfrak{F}_j, \quad ({}^\dagger\mathcal{F}_{\text{mod}}^{\otimes \mathbb{R}})_j \rightarrow {}^\dagger\mathfrak{F}_j^{\mathbb{R}} \\ \left\{ \pi_1^{\kappa\text{-sol}}({}^\dagger\mathcal{D}^\otimes) &\right. \curvearrowright {}^\dagger\mathbb{M}_{\infty^\otimes}^\otimes \}_j &\rightarrow {}^\dagger\mathbb{M}_{\infty^\otimes \kappa v_j} \subseteq {}^\dagger\mathbb{M}_{\infty^\otimes \kappa \times v_j} \left. \right\}_{v \in \mathbb{V}} \end{aligned}$$

as in the discussion of [IUTchI], Example 5.4, (iv), (vi) [cf. also [IUTchI], Definition 5.2, (vi), (viii)] — which are **compatible**, relative to the various [Kummer/“Kummer-theoretic”] isomorphisms of (i), (ii) [cf. also [IUTchI], Definition 5.2, (vi), (viii)], with the collections of functors/poly-morphisms of Corollary 4.7, (iii) — together with a natural isomorphism of Frobenioids

$${}^\dagger\mathcal{C}_j^{\text{ll}} \xrightarrow{\sim} ({}^\dagger\mathcal{F}_{\text{mod}}^{\otimes \mathbb{R}})_j$$

[cf. the notation of Corollary 4.6, (ii); [IUTchI], Remark 5.2.1, (ii), applied to the  $\mathcal{F}$ -prime-strip  ${}^\dagger\mathfrak{F}_j$ ] which is **compatible** [cf. Remark 4.8.3 below] with the respective **bijections** involving “Prime(-)”, the respective **local isomorphisms of topological monoids** [cf. the arrow  $({}^\dagger\mathcal{F}_{\text{mod}}^{\otimes \mathbb{R}})_j \rightarrow {}^\dagger\mathfrak{F}_j^{\mathbb{R}}$  discussed above; [IUTchI], Remark 5.2.1, (ii)], the isomorphisms of Corollary 4.7, (iii), and the various [“Kummer-theoretic”] isomorphisms of (i), (ii) [cf. also Corollary 4.6, (ii)]. Finally, all of these structures are **compatible** with the respective  $\mathbb{F}_l^*$ -symmetrizing isomorphisms [cf. (ii)].

*Proof.* The various assertions of Corollary 4.8 follow immediately from the definitions and the references quoted in the statements of these assertions.  $\circ$ 

### **Remark 4.8.1.**

(i) The Frobenioid  $\mathcal{C}_{\text{gau}}^{\text{ll}}({}^\dagger\mathcal{H}\mathcal{T}^\otimes)$  of Corollary 4.6, (v), is constructed as a subcategory of a product over  $j \in \mathbb{F}_l^*$  of copies  ${}^\dagger\mathcal{C}_j^{\text{ll}}$  of the category  ${}^\dagger\mathcal{C}^{\text{ll}}$ . In particular,

<!-- page 152 -->
one may apply the *isomorphism*  ${}^\dagger\mathcal{C}_j^{l^+} \xrightarrow{\sim} ({}^\dagger\mathcal{F}_{\text{mod}}^{\otimes \mathbb{R}})_j$  of Corollary 4.8, (iii), to regard this Frobenioid  $\mathcal{C}_{\text{gau}}^{l^+}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)$  as a subcategory

$$\mathcal{C}_{\text{gau}}^{l^+}({}^\dagger\mathcal{H}\mathcal{T}^\Theta) \hookrightarrow \prod_{j \in \mathbb{F}_l^*} ({}^\dagger\mathcal{F}_{\text{mod}}^{\otimes \mathbb{R}})_j$$

of the product over  $j \in \mathbb{F}_l^*$  of the  $({}^\dagger\mathcal{F}_{\text{mod}}^{\otimes \mathbb{R}})_j$ .

(ii) In a similar vein, the local data at  $\underline{v} \in \underline{\mathbb{V}}$  of the objects  $\Psi_{\mathcal{F}_{\text{gau}}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)$  constructed in Corollary 4.6, (iv), gives rise to [the local data at  $\underline{v}$  of an  $\mathcal{F}^+$ -prime-strip, i.e., in particular, to] *split Frobenioids*  $\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)_{\underline{v}}$  [cf. Definition 3.8, (ii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ]. Write  $\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)$  for the  $\mathcal{F}^+$ -prime-strip determined by this local data  $\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)_{\underline{v}}$  at  $\underline{v}$ , for  $\underline{v} \in \underline{\mathbb{V}}$ , and

$$\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)^\mathbb{R}$$

for the object obtained by forming, at each  $\underline{v} \in \underline{\mathbb{V}}$ , the *realification* of the underlying Frobenioid of  $\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)$  at  $\underline{v}$ . Then it follows from the construction discussed in Corollary 4.6, (iv), that one may think of the realified Frobenioid, at each  $\underline{v} \in \underline{\mathbb{V}}$ , of  $\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)^\mathbb{R}$  as being naturally [“poly-”]embedded

$$\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)^\mathbb{R} \hookrightarrow \prod_{j \in \mathbb{F}_l^*} ({}^\dagger\mathfrak{F}_j^\mathbb{R})_j$$

[where we use this notation to denote the collection of [“poly-”]embeddings indexed by  $\underline{v} \in \underline{\mathbb{V}}$ ] in the product of copies of realifications of [the underlying Frobenioids of] the  $\mathcal{F}$ -prime-strip  ${}^\dagger\mathfrak{F}_j$  labeled by  $j \in \mathbb{F}_l^*$ . Moreover, by applying the *full poly-isomorphisms*  $({}^\dagger\mathfrak{F}_j)_j \xrightarrow{\sim} {}^\dagger\mathfrak{F}_j$  — which are *tautologically* compatible with the labels  $j \in \mathbb{F}_l^*$ ! — we may think of  $\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)^\mathbb{R}$  as being naturally [“poly-”]embedded

$$\mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)^\mathbb{R} \hookrightarrow \prod_{j \in \mathbb{F}_l^*} {}^\dagger\mathfrak{F}_j^\mathbb{R}$$

[where we use this notation to denote the collection of [“poly-”]embeddings indexed by  $\underline{v} \in \underline{\mathbb{V}}$ ] in the product associated to the realifications of [the underlying Frobenioids of] the  $\mathcal{F}$ -prime-strips  ${}^\dagger\mathfrak{F}_j$ .

(iii) Thus, by applying the various [“poly-”]embeddings considered in (i), (ii), one may think of the “*realified localization*” *functors*

$$({}^\dagger\mathcal{F}_{\text{mod}}^{\otimes \mathbb{R}})_j \rightarrow {}^\dagger\mathfrak{F}_j^\mathbb{R}$$

of Corollary 4.8, (iii), as inducing a “*realified localization*” *functor* [up to isomorphism]

$$\mathcal{C}_{\text{gau}}^{l^+}({}^\dagger\mathcal{H}\mathcal{T}^\Theta) \rightarrow \mathcal{F}_{\text{gau}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)^\mathbb{R}$$

— which [as one verifies immediately] is *compatible* [cf. the various compatibilities discussed in Corollary 4.8, (iii)] with the realified localization isomorphisms  $\Phi_{\mathcal{C}_{\text{gau}}^{l^+}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)_{\underline{v}}} \xrightarrow{\sim} \Psi_{\mathcal{F}_{\text{gau}}}({}^\dagger\mathcal{H}\mathcal{T}^\Theta)_{\underline{v}}^\mathbb{R}$ , for  $\underline{v} \in \underline{\mathbb{V}}$ , considered in Corollary 4.6, (v).

<!-- page 153 -->
## **Remark 4.8.2.**

(i) The realified localization functor discussed in Remark 4.8.1, (iii), only concerns the **realification** of the Frobenioid-theoretic version  $\mathcal{F}_{\text{gau}}^{(\dagger) \mathcal{HT}^\Theta}$  of the **Gaussian monoids**. The **unit** portion of the Gaussian monoids will be used, in the context of the theory involving the **log**-wall that will be developed in [IUTchIII], not in its capacity as a “*multiplicative object*”, but rather — i.e., by applying the operation “**log**” to the units at the various  $\underline{v} \in \underline{\mathbb{V}}$ , as in the theory of [AbsTopIII] — as an “**additive object**”. In this theory, the *non-realified* global Frobenioids of Corollary 4.8, (i), will appear in the context of localization functors/morphisms — i.e., as a sort of **translation apparatus** between  $\boxtimes$ - and  $\boxplus$ -line **bundles** [cf. the discussion of Remark 4.7.2] — that relate these *[multiplicative!] non-realified global Frobenioids* to the *[additive!] images via “**log**” of the units*. Note that this sort of construction — i.e., in which the localization operations involving *units* and *value groups* differ by a *shift* via the operation “**log**” — *depends, in an essential way* [cf. the discussion of Remark 1.12.2, (iv)], on the **natural splittings** with which the Gaussian monoids are equipped [cf. Corollary 4.6, (iv)].

(ii) In the context of (i), it is useful to observe that, although the *non-realified global Frobenioids* of Corollary 4.8, (i), may only be considered in the context of the  $\mathbb{F}_l^*$ -symmetry [cf. the discussion of Remark 4.7.6], this does not yield any obstacles, relative to the discussion in (i) of Gaussian monoids, since *Gaussian monoids* are most naturally considered as “*functions*” of a parameter  $j \in \mathbb{F}_l^*$  [cf. the discussion of Remark 4.7.3, (iii)].

(iii) From the point of view of the analogy of the theory of the present series of papers with *p-adic Teichmüller theory* [cf. the discussion of [AbsTopIII], §I5], it is of interest to note that the construction discussed in (i) involving the use of the natural splittings of Gaussian monoids to consider “**log-shifted units**” together with “*non-log-shifted value groups*” may be thought of as corresponding to the situation that frequently occurs in *p-adic Teichmüller theory* in which an *indigenous bundle*  $(\mathcal{E}, \nabla_{\mathcal{E}})$  equipped with a *Hodge filtration*  $0 \rightarrow \omega \rightarrow \mathcal{E} \rightarrow \tau \rightarrow 0$  on a hyperbolic curve in positive characteristic is represented, in the context of local Frobenius liftings modulo higher powers of  $p$ , as a *direct sum*

$$\Phi^* \tau \oplus \omega$$

— where  $\Phi$  denotes the *Frobenius morphism* on the curve, which, as may be recalled from the discussion of [AbsTopIII], §I5, corresponds, relative to the analogy under consideration, to the operation “**log**” studied in [AbsTopIII].

**Remark 4.8.3.** Similar observations to the observations made in Remark 4.5.2, (i), (ii), concerning the  $\mathbb{F}_l^{\times \pm}$ -symmetrizing isomorphisms of Corollary 4.5, (iii), may be made in the case of the  $\mathbb{F}_l^*$ -symmetrizing isomorphisms of Corollary 4.8, (ii).

## **Definition 4.9.**

(i) Let  $\mathcal{C}$  be an *arbitrary Frobenioid*. Write  $\mathcal{D}$  for the *base category* of  $\mathcal{C}$ . Suppose that  $\mathcal{D}$  is isomorphic to the category of *connected finite étale coverings*

<!-- page 154 -->
of the spectrum of an *MLF* or a *CAF*. Let  $A$  be a “*universal covering pro-object*” of  $\mathcal{D}$  [cf. the discussion of Example 3.2, (i), (ii)]. Write  $G \stackrel{\text{def}}{=} \text{Aut}(A)$  [so  $G$  is isomorphic to the absolute Galois group of an MLF or a CAF]. Now by evaluating the monoid “ $\mathcal{O}^\triangleright(-)$ ” on  $\mathcal{D}$  that arises from the general theory of Frobenioids [cf. [FrdI], Proposition 2.2] at  $A$ , we thus obtain a *monoid* [in the usual sense] equipped with a *natural action* by  $G$ 

$$G \curvearrowright \mathcal{O}^\triangleright(A)$$

[cf. the discussion of Example 3.2, (ii)]. If  $N$  is a positive integer, then we shall write

$$\mu_N(A) \subseteq \mathcal{O}^\mu(A) \subseteq \mathcal{O}^\times(A)$$

for the subgroups of  *$N$ -torsion elements* [cf. [FrdII], Definition 2.1, (i)] and *torsion elements of arbitrary order*;

$$\mathcal{O}^\times(A) \twoheadrightarrow \mathcal{O}^{\times\mu_N}(A) \twoheadrightarrow \mathcal{O}^{\times\mu}(A)$$

for the respective quotients of the submonoid of units  $\mathcal{O}^\times(A) \subseteq \mathcal{O}^\triangleright(A)$  by  $\mu_N(A)$ ,  $\mathcal{O}^\mu(A)$ . Thus,  $\mathcal{O}^\triangleright(A)$ ,  $\mathcal{O}^\times(A)$ ,  $\mathcal{O}^{\times\mu_N}(A)$ ,  $\mathcal{O}^{\times\mu}(A)$ ,  $\mu_N(A)$ , and  $\mathcal{O}^\mu(A)$  are all equipped with *natural  $G$ -actions*. Next, let us suppose that  $G$  is *nontrivial* [i.e., arises from an MLF]. Recall the *group-theoretic algorithms* “ $G \mapsto (G \curvearrowright \mathcal{O}^\times(G))$ ” and “ $G \mapsto (G \curvearrowright \mathcal{O}^{\times\mu}(G))$ ” discussed in Example 1.8, (iii), (iv). We define a  $\times$ -Kummer structure (respectively,  $\times\mu$ -Kummer structure) on  $\mathcal{C}$  to be a  $\widehat{\mathbb{Z}}^\times$ -(respectively, Ism- [cf. Example 1.8, (iv)]) **orbit** of isomorphisms

$$\kappa^\times : \mathcal{O}^\times(G) \xrightarrow{\sim} \mathcal{O}^\times(A) \quad (\text{respectively, } \kappa^{\times\mu} : \mathcal{O}^{\times\mu}(G) \xrightarrow{\sim} \mathcal{O}^{\times\mu}(A))$$

of ind-topological  $G$ -modules. Note that since any two “universal covering pro-objects” of  $\mathcal{D}$  are *isomorphic*, it follows immediately that the definition of a  $\times$ -(respectively,  $\times\mu$ -) Kummer structure is *independent* of the choice of  $A$ . Next, let us recall from Remark 1.11.1, (b), that

any  $\times$ -**Kummer structure** on  $\mathcal{C}$  is **unique**.

In the case of  $\times\mu$ -Kummer structures, let us observe that a  $\times\mu$ -Kummer structure  $\kappa^{\times\mu}$  on  $\mathcal{C}$  determines, for each open subgroup  $H \subseteq G$ , a submodule

$$\mathcal{I}_H^\kappa(A) \stackrel{\text{def}}{=} \text{Im}(\mathcal{O}^\times(G)^H) \subseteq \mathcal{O}^{\times\mu}(A)$$

— namely, the image via  $\kappa^{\times\mu}$  of the image of  $\mathcal{O}^\times(G)^H$  in  $\mathcal{O}^{\times\mu}(G)^H$  [where the superscript “ $H$ ’s” denote the submodules of  $H$ -invariants]. Conversely, it is essentially a *tautology* [cf. the definition of “Ism” given in Example 1.8, (iv)!] that the  $\times\mu$ -Kummer structure  $\kappa^{\times\mu}$  on  $\mathcal{C}$  is *completely determined* by the submodules  $\{\mathcal{I}_H^\kappa(A) \subseteq \mathcal{O}^{\times\mu}(A)\}_H$  [where  $H$  ranges over the open subgroups of  $G$ ], namely, as the *unique Ism-orbit of  $G$ -equivariant isomorphisms*  $\mathcal{O}^{\times\mu}(G) \xrightarrow{\sim} \mathcal{O}^{\times\mu}(A)$  that maps  $\mathcal{O}^\times(G)^H$  onto  $\mathcal{I}_H^\kappa(A)$  for each open subgroup  $H \subseteq G$ . That is to say,

a  $\times\mu$ -**Kummer structure**  $\kappa^{\times\mu}$  on  $\mathcal{C}$  may be thought of as — i.e., in the sense that it determines and is uniquely determined by — the **collection of submodules**  $\{\mathcal{I}_H^\kappa(A) \subseteq \mathcal{O}^{\times\mu}(A)\}_H$  [where  $H$  ranges over the open subgroups of  $G$ ].

<!-- page 155 -->
Finally, we shall refer to as a  $[\times-, \times\mu-]$ Kummer Frobenioid any Frobenioid equipped with a  $[\times-, \times\mu-]$ Kummer structure. We shall refer to as a *split- $[\times-, \times\mu-]$ Kummer Frobenioid* any split Frobenioid equipped with a  $[\times-, \times\mu-]$ Kummer structure.

(ii) Let

$${}^\dagger \mathfrak{F}^+ = \{{}^\dagger \mathcal{F}_v^+\}_{v \in \underline{\mathbb{V}}}$$

be an  $\mathcal{F}^+$ -prime-strip;  $\underline{w} \in \underline{\mathbb{V}}^{\text{bad}}$ . Write  ${}^\dagger \mathfrak{D}^+ = \{{}^\dagger \mathcal{D}_v^+\}_{v \in \underline{\mathbb{V}}}$  for the  $\mathcal{D}^+$ -prime-strip associated to  ${}^\dagger \mathfrak{F}^+$  [cf. [IUTchI], Remark 5.2.1, (i)]. Thus,  ${}^\dagger \mathcal{F}_w^+$  is a *split Frobenioid* [cf. [IUTchI], Definition 5.2, (ii), (a); [IUTchI], Example 3.2, (v)], with base category  ${}^\dagger \mathcal{D}_w^+$ . Let  ${}^\dagger A$  be a “universal covering pro-object” of  ${}^\dagger \mathcal{D}_w^+$  [cf. the discussion of (i)]. Write  ${}^\dagger G \stackrel{\text{def}}{=} \text{Aut}({}^\dagger A)$  [so  ${}^\dagger G$  is a profinite group isomorphic to  $G_w$ ]. Then the *2l-torsion subgroup*  $\mu_{2l}({}^\dagger A) \subseteq \mathcal{O}^\times({}^\dagger A)$  of the submonoid of units  $\mathcal{O}^\times({}^\dagger A) \subseteq \mathcal{O}^\triangleright({}^\dagger A)$  of  $\mathcal{O}^\triangleright({}^\dagger A)$ , together with the images of the *splittings* with which  ${}^\dagger \mathcal{F}_w^+$  is equipped, generate a *submonoid*  $\mathcal{O}^\perp({}^\dagger A) \subseteq \mathcal{O}^\triangleright({}^\dagger A)$ , whose quotient by  $\mu_{2l}({}^\dagger A)$  we denote by

$$\mathcal{O}^\triangleright({}^\dagger A) \supseteq \mathcal{O}^\perp({}^\dagger A) \rightarrow \mathcal{O}^\blacktriangle({}^\dagger A) \stackrel{\text{def}}{=} \mathcal{O}^\perp({}^\dagger A) / \mu_{2l}({}^\dagger A)$$

[so we have a natural isomorphism  $\mathcal{O}^\triangleright({}^\dagger A) / \mathcal{O}^\times({}^\dagger A) \xrightarrow{\sim} \mathcal{O}^\blacktriangle({}^\dagger A)$ ]. Write

$$\mathcal{O}^\blacktriangle \times \mu({}^\dagger A) \stackrel{\text{def}}{=} \mathcal{O}^\blacktriangle({}^\dagger A) \times \mathcal{O}^\times \mu({}^\dagger A)$$

for the direct product monoid. Thus, the monoids  $\mathcal{O}^\triangleright({}^\dagger A)$ ,  $\mathcal{O}^\perp({}^\dagger A)$ ,  $\mathcal{O}^\blacktriangle({}^\dagger A)$ ,  $\mathcal{O}^\times({}^\dagger A)$ ,  $\mathcal{O}^\times \mu({}^\dagger A)$ ,  $\mathcal{O}^\mu({}^\dagger A)$ , and  $\mathcal{O}^\blacktriangle \times \mu({}^\dagger A)$  are all equipped with *natural  ${}^\dagger G$ -actions*. Next, we consider the *group-theoretic algorithms* “ $G \mapsto (G \curvearrowright \mathcal{O}^\times(G))$ ” and “ $G \mapsto (G \curvearrowright \mathcal{O}^\times \mu(G))$ ” discussed in Example 1.8, (iii), (iv). If we apply the first of these algorithms to  ${}^\dagger G$ , then it follows from Remark 1.11.1, (b), that there exists a **unique  $\widehat{\mathbb{Z}}^\times$ -orbit** of *isomorphisms*

$${}^\dagger \kappa_w^{\perp \times} : \mathcal{O}^\times({}^\dagger G) \xrightarrow{\sim} \mathcal{O}^\times({}^\dagger A)$$

of ind-topological modules equipped with  ${}^\dagger G$ -actions. Moreover,  ${}^\dagger \kappa_w^{\perp \times}$  induces an **Ism-orbit** [cf. Example 1.8, (iv)] of isomorphisms

$${}^\dagger \kappa_w^{\perp \times \mu} : \mathcal{O}^\times \mu({}^\dagger G) \xrightarrow{\sim} \mathcal{O}^\times \mu({}^\dagger A)$$

— i.e., by forming the quotient by “ $\mathcal{O}^\mu(-)$ ”.

(iii) In the notation of (ii), the [rational function monoid determined by the groupification of the] monoid with  ${}^\dagger G$ -action  $\mathcal{O}^\blacktriangle \times \mu({}^\dagger A)$ , together with the divisor monoid of [the underlying Frobenioid of]  ${}^\dagger \mathcal{F}_w^+$ , determines a “*model Frobenioid*” [cf. [FrdI], Theorem 5.2, (ii)] equipped with a *splitting*, i.e., the splitting arising from the definition of  $\mathcal{O}^\blacktriangle \times \mu({}^\dagger A)$  as a direct product. Thus, the  ${}^\dagger G$ -module obtained by evaluating at  ${}^\dagger A$  the group of units “ $\mathcal{O}^\times(-)$ ” (respectively, the monoid “ $\mathcal{O}^\triangleright(-)$ ”) associated to this Frobenioid may be naturally identified with  $\mathcal{O}^\times \mu({}^\dagger A)$  (respectively,  $\mathcal{O}^\blacktriangle \times \mu({}^\dagger A)$ ). In particular, the Ism-orbit of isomorphisms  ${}^\dagger \kappa_w^{\perp \times \mu}$  determines a  $\times \mu$ -Kummer structure on this Frobenioid. We shall write

$${}^\dagger \mathcal{F}_w^+ \blacktriangle \times \mu$$

<!-- page 156 -->
for the resulting *split-Kummer Frobenioid* and — by abuse of notation! —

$${}^\dagger \mathcal{F}_{\underline{w}}^+$$

for the *split-Kummer Frobenioid* determined by the split Frobenioid  ${}^\dagger \mathcal{F}_{\underline{w}}^+$  equipped with the  $\times$ -Kummer structure determined by  ${}^\dagger \kappa_{\underline{w}}^{\perp \times}$ . Here, we remark that the primary justification for this abuse of notation lies in the *uniqueness* of  $\times$ -Kummer structures discussed in (i) above.

(iv) Let  ${}^\dagger \mathfrak{F}^\perp$  be as in (ii);  $\underline{w} \in \mathbb{V}^{\text{good}} \cap \mathbb{V}^{\text{non}}$ . Thus,  ${}^\dagger \mathcal{F}_{\underline{w}}^+$  is a *split Frobenioid* [cf. [IUTchI], Definition 5.2, (ii), (a); [IUTchI], Example 3.3, (i)], with base category  ${}^\dagger \mathcal{D}_{\underline{w}}^+$ . Let  ${}^\dagger A$  be a “*universal covering pro-object*” of  ${}^\dagger \mathcal{D}_{\underline{w}}^+$  [cf. the discussion of (i)]. Write  ${}^\dagger G \stackrel{\text{def}}{=} \text{Aut}({}^\dagger A)$  [so  ${}^\dagger G$  is a profinite group isomorphic to  $G_{\underline{w}}$ ]. Then the image of the *splitting* with which  ${}^\dagger \mathcal{F}_{\underline{w}}^+$  is equipped determines a *submonoid*  $\mathcal{O}^\perp({}^\dagger A) \subseteq \mathcal{O}^\triangleright({}^\dagger A)$ . Write  $\mathcal{O}^\blacktriangleup({}^\dagger A) \stackrel{\text{def}}{=} \mathcal{O}^\perp({}^\dagger A)$ ,

$$\mathcal{O}^\blacktriangleup \times \mu({}^\dagger A) \stackrel{\text{def}}{=} \mathcal{O}^\blacktriangleup({}^\dagger A) \times \mathcal{O}^{\times \mu({}^\dagger A)}$$

for the direct product monoid. Thus, the monoids  $\mathcal{O}^\triangleright({}^\dagger A)$ ,  $\mathcal{O}^\perp({}^\dagger A)$ ,  $\mathcal{O}^\blacktriangleup({}^\dagger A)$ ,  $\mathcal{O}^\times({}^\dagger A)$ ,  $\mathcal{O}^{\times \mu({}^\dagger A)}$ ,  $\mathcal{O}^\mu({}^\dagger A)$ , and  $\mathcal{O}^\blacktriangleup \times \mu({}^\dagger A)$  are all equipped with *natural  ${}^\dagger G$ -actions*. Next, we consider the *group-theoretic algorithms* “ $G \mapsto (G \curvearrowright \mathcal{O}^\times(G))$ ” and “ $G \mapsto (G \curvearrowright \mathcal{O}^{\times \mu(G)})$ ” discussed in Example 1.8, (iii), (iv). If we apply the first of these algorithms to  ${}^\dagger G$ , then it follows from Remark 1.11.1, (b), that there exists a **unique  $\widehat{\mathbb{Z}}^\times$ -orbit** of isomorphisms

$${}^\dagger \kappa_{\underline{w}}^{\perp \times} : \mathcal{O}^\times({}^\dagger G) \xrightarrow{\sim} \mathcal{O}^\times({}^\dagger A)$$

of ind-topological modules equipped with  ${}^\dagger G$ -actions. Moreover,  ${}^\dagger \kappa_{\underline{w}}^{\perp \times}$  induces an Ism-orbit [cf. Example 1.8, (iv)] of isomorphisms

$${}^\dagger \kappa_{\underline{w}}^{\perp \times \mu} : \mathcal{O}^{\times \mu({}^\dagger G)} \xrightarrow{\sim} \mathcal{O}^{\times \mu({}^\dagger A)}$$

— i.e., by forming the quotient by “ $\mathcal{O}^\mu(-)$ ”. The [rational function monoid determined by the groupification of the] monoid with  ${}^\dagger G$ -action  $\mathcal{O}^\blacktriangleup \times \mu({}^\dagger A)$ , together with the divisor monoid of [the underlying Frobenioid of]  ${}^\dagger \mathcal{F}_{\underline{w}}^+$ , determines a “*model Frobenioid*” [cf. [FrdI], Theorem 5.2, (ii)] equipped with a *splitting*, i.e., the splitting arising from the definition of  $\mathcal{O}^\blacktriangleup \times \mu({}^\dagger A)$  as a direct product. Thus, the  ${}^\dagger G$ -module obtained by evaluating at  ${}^\dagger A$  the group of units “ $\mathcal{O}^\times(-)$ ” (respectively, the monoid “ $\mathcal{O}^\triangleright(-)$ ”) associated to this Frobenioid may be naturally identified with  $\mathcal{O}^{\times \mu({}^\dagger A)}$  (respectively,  $\mathcal{O}^\blacktriangleup \times \mu({}^\dagger A)$ ). In particular, the Ism-orbit of isomorphisms  ${}^\dagger \kappa_{\underline{w}}^{\perp \times \mu}$  determines a  $\times \mu$ -Kummer structure on this Frobenioid. We shall write

$${}^\dagger \mathcal{F}_{\underline{w}}^+ \blacktriangle \times \mu$$

for the resulting *split-Kummer Frobenioid* and — by abuse of notation! [cf. the discussion of (iii) above] —

$${}^\dagger \mathcal{F}_{\underline{w}}^+$$

<!-- page 157 -->
for the *split-Kummer Frobenioid* determined by the split Frobenioid  ${}^\dagger \mathcal{F}_w^+$  equipped with the  $\times$ -Kummer structure determined by  ${}^\dagger \kappa_w^+ \times$ .

(v) Let  ${}^\dagger \mathfrak{F}^+$  be as in (ii);  $\underline{w} \in \underline{\mathbb{V}}^{\text{arc}}$ . Then we shall write

$${}^\dagger \mathcal{F}_w^+ \triangleright \times \mu$$

for the collection of data obtained by replacing the *split Frobenioid* that appears in the collection of data  ${}^\dagger \mathcal{F}_w^+$  [cf. [IUTchI], Definition 5.2, (ii), (b); [IUTchI], Example 3.4, (ii)] by the *inductive system*, indexed by any [“multiplicatively”] *cofinal* subset of the multiplicative monoid  $\mathbb{N}_{\geq 1}$ , of *split Frobenioids* obtained [in the evident fashion] from  ${}^\dagger \mathcal{F}_w^+$  by forming the *quotients by the  $N$ -torsion*, for  $N \in \mathbb{N}_{\geq 1}$ . Here, we identify [in the evident fashion] the inductive systems arising from distinct cofinal subsets of  $\mathbb{N}_{\geq 1}$ . Thus, [cf. the notation of (i)] the *units* of the split Frobenioids of this inductive system give rise to an inductive system

$$\dots \rightarrow \mathcal{O}^{\times \mu_N}(A) \rightarrow \dots \rightarrow \mathcal{O}^{\times \mu_{N \cdot N'}}(A) \rightarrow \dots$$

[where  $N, N' \in \mathbb{N}_{\geq 1}$ ]. Now recall that  ${}^\dagger \mathcal{D}_w^+$  is an *object of the category  $\mathbb{TM}^+$*  [cf. [IUTchI], Definition 4.1, (iii), (b)]. In particular, the *units*  $({}^\dagger \mathcal{D}_w^+)^\times$  of this object of  $\mathbb{TM}^+$  form a *topological group* [noncanonically isomorphic to  $\mathbb{S}^1$ ], which we think of as being related to the above inductive system of units via a *system of compatible surjections*

$$({}^\dagger \mathcal{D}_w^+)^\times \rightarrow \mathcal{O}^{\times \mu_N}(A)$$

[i.e., where the kernel of the displayed surjection is the subgroup of  $N$ -torsion]. This system of compatible surjections is well-defined up to an *indeterminacy* given by composition with the unique nontrivial automorphism of  $({}^\dagger \mathcal{D}_w^+)^\times$ . When considered up to this indeterminacy, this system of compatible surjections may be thought of as a sort of *Kummer structure* on  ${}^\dagger \mathcal{F}_w^+ \triangleright \times \mu$  [which may be algorithmically reconstructed from the collection of data  ${}^\dagger \mathcal{F}_w^+ \triangleright \times \mu$ ].

(vi) Write

$${}^\dagger \mathfrak{F}^+ \triangleright \times \mu = \{{}^\dagger \mathcal{F}_v^+ \triangleright \times \mu\}_{v \in \underline{\mathbb{V}}}$$

for the collection of data indexed by  $\underline{\mathbb{V}}$  obtained as follows: (a) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , then we take  ${}^\dagger \mathcal{F}_v^+ \triangleright \times \mu$  to be the *split-Kummer Frobenioid* constructed in (iii); (b) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$ , then we take  ${}^\dagger \mathcal{F}_v^+ \triangleright \times \mu$  to be the *split-Kummer Frobenioid* constructed in (iv); (c) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , then we take  ${}^\dagger \mathcal{F}_v^+ \triangleright \times \mu$  to be the *collection of data* constructed in (v). Moreover, by replacing the various split Frobenioids of  ${}^\dagger \mathfrak{F}^+$  (respectively,  ${}^\dagger \mathfrak{F}^+ \triangleright \times \mu$ ) with the split Frobenioids — i.e., equipped with *trivial splittings*! — obtained by considering the subcategories [of the underlying categories associated to these Frobenioids] determined by the *isometries* [i.e., roughly speaking, the “*units*” — cf. [FrdI], Theorem 5.1, (iii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ; [FrdII], Example 3.3, (iii), in the case of  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ ], one obtains a collection of data

$${}^\dagger \mathfrak{F}^+ \times = \{{}^\dagger \mathcal{F}_v^+ \times\}_{\underline{v} \in \underline{\mathbb{V}}} \quad (\text{respectively, } {}^\dagger \mathfrak{F}^+ \times \mu = \{{}^\dagger \mathcal{F}_v^+ \times \mu\}_{\underline{v} \in \underline{\mathbb{V}}})$$

indexed by  $\underline{\mathbb{V}}$ . Thus, for each  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ,  ${}^\dagger \mathcal{F}_v^+ \times$  (respectively,  ${}^\dagger \mathcal{F}_v^+ \times \mu$ ) is a *split- $\times$*  (respectively, *split- $\times$*   $\mu$ -) *Kummer Frobenioid*.

<!-- page 158 -->
(vii) Let  $\vdash\Box \in \{\vdash\times, \vdash\times\mu, \vdash\triangleright\times\mu\}$ . Then we define an  $\mathcal{F}^{\vdash\Box}$ -prime-strip to be a collection of data

$${}^*\mathfrak{F}^{\vdash\Box} = \{{}^*\mathcal{F}_{\underline{v}}^{\vdash\Box}\}_{\underline{v}\in\underline{\mathbb{V}}}$$

such that for each  $\underline{v}\in\underline{\mathbb{V}}$ ,  ${}^*\mathcal{F}_{\underline{v}}^{\vdash\Box}$  is a collection of data that is isomorphic to  ${}^\dagger\mathcal{F}_{\underline{v}}^{\vdash\Box}$  [cf. (vi)]. A *morphism of  $\mathcal{F}^{\vdash\Box}$ -prime-strips* is defined to be a collection of isomorphisms, indexed by  $\underline{\mathbb{V}}$ , between the various constituent objects of the prime-strips [cf. [IUTchI], Definition 5.2, (iii)]].

(viii) We define an  $\mathcal{F}^{\vdash\triangleright\times\mu}$ -prime-strip to be a collection of data

$${}^*\mathfrak{F}^{\vdash\triangleright\times\mu} = ({}^*\mathcal{C}^{\vdash},\text{ Prime}({}^*\mathcal{C}^{\vdash}) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^*\mathfrak{F}^{\vdash\triangleright\times\mu}, \{{}^*\rho_{\underline{v}}\}_{\underline{v}\in\underline{\mathbb{V}}})$$

satisfying the conditions (a), (b), (c), (d), (e), (f) of [IUTchI], Definition 5.2, (iv), for an  $\mathcal{F}^{\vdash}$ -prime-strip, where the portion of the collection of data constituted by an  $\mathcal{F}^{\vdash}$ -prime-strip is replaced by an  $\mathcal{F}^{\vdash\triangleright\times\mu}$ -prime-strip. Thus, relative to the notation of the above display [cf. also (ii), (iii)], the *generators* of the monoids “ $\mathcal{O}^{\triangleright}(-)$ ” [each of which is abstractly isomorphic to  $\mathbb{N}$ ] of the data at  $\underline{v}\in\underline{\mathbb{V}}^{\text{bad}} (\neq\emptyset)$  [cf. [IUTchI], Definition 3.1, (b)] of  ${}^*\mathfrak{F}^{\vdash\triangleright\times\mu} = \{{}^*\mathcal{F}_{\underline{w}}^{\vdash\triangleright\times\mu}\}_{\underline{w}\in\underline{\mathbb{V}}}$ , together with the  $\{{}^*\rho_{\underline{w}}\}_{\underline{w}\in\underline{\mathbb{V}}}$ , determine a well-defined object, up to isomorphism, of the global realified Frobenioid  ${}^*\mathcal{C}^{\vdash}$  of *negative “arithmetic degree”* [cf. [FrdI], Example 6.3; [FrdI], Theorem 6.4, (i), (ii)], which we refer to as the *pilot object* associated to the  $\mathcal{F}^{\vdash\triangleright\times\mu}$ -prime-strip  ${}^*\mathfrak{F}^{\vdash\triangleright\times\mu}$ . A *morphism of  $\mathcal{F}^{\vdash\triangleright\times\mu}$ -prime-strips* is defined to be an isomorphism between collections of data as discussed above.

We conclude the present paper with the following two results, which may be thought of as *enhanced versions* of [IUTchI], Corollaries 3.7, 3.8, 3.9 — i.e., versions that reflect the various enhancements made to the theory in [IUTchI], §4, §5, §6, as well as in the present paper.

**Corollary 4.10. (Frobenius-pictures of  $\Theta^{\pm\text{ell}}\text{NF-Hodge Theaters}$ )** *Fix a collection of initial  $\Theta$ -data  $(\overline{F}/F, X_F, l, \underline{C}_K, \underline{\mathbb{V}}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \underline{\epsilon})$  as in [IUTchI], Definition 3.1. Let*

$${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}; \quad {}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$$

be  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  [relative to the given initial  $\Theta$ -data] — cf. [IUTchI], Definition 6.13, (i). Write  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF}}$ ,  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF}}$  for the associated  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  — cf. [IUTchI], Definition 6.13, (ii). Then:

(i) **(Constant Prime-Strips)** *Let us apply the constructions of Corollary 4.6, (i), (iii), to the underlying  $\Theta^{\pm\text{ell}}$ -Hodge theater of  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$ . Then, for each  $t \in \text{LabCusp}^{\pm}({}^\dagger\mathfrak{D}_{\succ})$ , the collection of data  $\Psi_{\text{cns}}({}^\dagger\mathfrak{F}_{\succ})_t$  determines, in a natural way, an  $\mathcal{F}$ -prime-strip [cf. Remark 4.6.2, (i)]. Let us identify the collections of data*

$$\Psi_{\text{cns}}({}^\dagger\mathfrak{F}_{\succ})_0 \text{ and } \Psi_{\text{cns}}({}^\dagger\mathfrak{F}_{\succ})_{\langle\mathbb{F}_l^*\rangle}$$

*via the isomorphism of the second display of Corollary 4.6, (iii), and denote by*

$${}^\dagger\mathfrak{F}_{\Delta}^{\vdash} = ({}^\dagger\mathcal{C}_{\Delta}^{\vdash}, \text{ Prime}({}^\dagger\mathcal{C}_{\Delta}^{\vdash}) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger\mathfrak{F}_{\Delta}^{\vdash}, \{{}^\dagger\rho_{\Delta, \underline{v}}\}_{\underline{v}\in\underline{\mathbb{V}}})$$

<!-- page 159 -->
the resulting  $\mathcal{F}^{\|+}$ -**prime-strip** determined by the constructions discussed in [IUTchI], Remark 5.2.1, (ii) [which, as is easily verified, are **compatible** with the  $\mathbb{F}_l^{\times \pm}$ -symmetrizing isomorphisms of Corollary 4.6, (iii)]. Thus, [it follows immediately from the constructions involved that] one has a **natural identification isomorphism** of  $\mathcal{F}^{\|+}$ -prime-strips  ${}^\dagger \mathfrak{F}_\Delta^{\|} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{mod}}^{\|}$  between  ${}^\dagger \mathfrak{F}_\Delta^{\|}$  and the collection of data  ${}^\dagger \mathfrak{F}_{\text{mod}}^{\|}$  associated to the underlying  $\Theta$ -Hodge theater of  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  [cf. [IUTchI], Definition 3.6, (c)] — cf. the discussion of the assignment

$$“0, \succ \mapsto >”$$

in Remark 3.8.2, (ii).

(ii) (**Theta and Gaussian Prime-Strips**) Let us apply the constructions of Corollary 4.6, (iv), (v), to the underlying  $\Theta$ -bridge and  $\Theta^{\pm \text{ell}}$ -Hodge theater of  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$ . Then the collection of data  $\Psi_{\mathcal{F}_{\text{env}}}({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$  [cf. Corollary 4.6, (iv)], the global realified Frobenioid  ${}^\dagger \mathcal{C}_{\text{env}}^{\|} \stackrel{\text{def}}{=} \mathcal{C}_{\text{env}}^{\|}({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$  [cf. Corollary 4.6, (v)], and the local isomorphisms  $\Phi_{\mathcal{C}_{\text{env}}^{\|}({}^\dagger \mathcal{H} \mathcal{T}^\Theta), \underline{v}} \xrightarrow{\sim} \Psi_{\mathcal{F}_{\text{env}}}({}^\dagger \mathcal{H} \mathcal{T}^\Theta)_{\underline{v}}^{\mathbb{R}}$  for  $\underline{v} \in \underline{\mathbb{V}}$  [cf. Corollary 4.6, (v)] give rise, in a natural fashion, to an  $\mathcal{F}^{\|+}$ -prime-strip

$${}^\dagger \mathfrak{F}_{\text{env}}^{\|} = ({}^\dagger \mathcal{C}_{\text{env}}^{\|}, \text{Prime}({}^\dagger \mathcal{C}_{\text{env}}^{\|}) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger \mathfrak{F}_{\text{env}}^{\|}, \{{}^\dagger \rho_{\text{env}, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}})$$

[so, in particular,  ${}^\dagger \mathfrak{F}_{\text{env}}^{\|}$  is the  $\mathcal{F}^{\|+}$ -prime-strip determined by  $\Psi_{\mathcal{F}_{\text{env}}}({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$  — cf. Remark 4.6.2, (i); Remark 4.10.1 below]. Thus, [it follows immediately from the constructions involved that] there is a **natural identification isomorphism** of  $\mathcal{F}^{\|+}$ -prime-strips  ${}^\dagger \mathfrak{F}_{\text{env}}^{\|} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{tht}}^{\|}$  between  ${}^\dagger \mathfrak{F}_{\text{env}}^{\|}$  and the collection of data  ${}^\dagger \mathfrak{F}_{\text{tht}}^{\|}$  associated to the underlying  $\Theta$ -Hodge theater of  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  [cf. [IUTchI], Definition 3.6, (c)]. In a similar vein, the collection of data  $\Psi_{\mathcal{F}_{\text{gau}}}({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$  [cf. Corollary 4.6, (iv)], the global realified Frobenioid  ${}^\dagger \mathcal{C}_{\text{gau}}^{\|} \stackrel{\text{def}}{=} \mathcal{C}_{\text{gau}}^{\|}({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$  [cf. Corollary 4.6, (v)], and the local isomorphisms  $\Phi_{\mathcal{C}_{\text{gau}}^{\|}({}^\dagger \mathcal{H} \mathcal{T}^\Theta), \underline{v}} \xrightarrow{\sim} \Psi_{\mathcal{F}_{\text{gau}}}({}^\dagger \mathcal{H} \mathcal{T}^\Theta)_{\underline{v}}^{\mathbb{R}}$  for  $\underline{v} \in \underline{\mathbb{V}}$  [cf. Corollary 4.6, (v)] give rise, in a natural fashion, to an  $\mathcal{F}^{\|+}$ -prime-strip

$${}^\dagger \mathfrak{F}_{\text{gau}}^{\|} = ({}^\dagger \mathcal{C}_{\text{gau}}^{\|}, \text{Prime}({}^\dagger \mathcal{C}_{\text{gau}}^{\|}) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger \mathfrak{F}_{\text{gau}}^{\|}, \{{}^\dagger \rho_{\text{gau}, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}})$$

[so, in particular,  ${}^\dagger \mathfrak{F}_{\text{gau}}^{\|}$  is the  $\mathcal{F}^{\|+}$ -prime-strip determined by  $\Psi_{\mathcal{F}_{\text{gau}}}({}^\dagger \mathcal{H} \mathcal{T}^\Theta)$  — cf. Remark 4.6.2, (i); Remark 4.10.1 below]. Finally, the evaluation isomorphisms of Corollary 4.6, (iv), (v), determine an **evaluation isomorphism**

$${}^\dagger \mathfrak{F}_{\text{env}}^{\|} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{gau}}^{\|}$$

of  $\mathcal{F}^{\|+}$ -prime-strips.

(iii) ( $\Theta^{\times \mu}$ - and  $\Theta_{\text{gau}}^{\times \mu}$ -Links) Write  ${}^\dagger \mathfrak{F}_\Delta^{\| \rightarrow \times \mu}$  (respectively,  ${}^\dagger \mathfrak{F}_{\text{env}}^{\| \rightarrow \times \mu}, {}^\dagger \mathfrak{F}_{\text{gau}}^{\| \rightarrow \times \mu}$ ) for the  $\mathcal{F}^{\| \rightarrow \times \mu}$ -prime-strip associated to the  $\mathcal{F}^{\|+}$ -prime-strip  ${}^\dagger \mathfrak{F}_\Delta^{\|}$  (respectively,  ${}^\dagger \mathfrak{F}_{\text{env}}^{\|}; {}^\dagger \mathfrak{F}_{\text{gau}}^{\|}$ ) [cf. Definition 4.9, (viii); the functorial algorithm described in Definition 4.9, (vi)]. Then the functoriality of this algorithm induces maps

$$\begin{aligned} \text{Isom}_{\mathcal{F}^{\|+}}({}^\dagger \mathfrak{F}_{\text{env}}^{\|}, {}^\dagger \mathfrak{F}_\Delta^{\|}) &\rightarrow \text{Isom}_{\mathcal{F}^{\|} \rightarrow \times \mu}({}^\dagger \mathfrak{F}_{\text{env}}^{\|} \rightarrow \times \mu, {}^\dagger \mathfrak{F}_\Delta^{\|} \rightarrow \times \mu) \\ \text{Isom}_{\mathcal{F}^{\|+}}({}^\dagger \mathfrak{F}_{\text{gau}}^{\|}, {}^\dagger \mathfrak{F}_\Delta^{\|}) &\rightarrow \text{Isom}_{\mathcal{F}^{\|} \rightarrow \times \mu}({}^\dagger \mathfrak{F}_{\text{gau}}^{\|} \rightarrow \times \mu, {}^\dagger \mathfrak{F}_\Delta^{\|} \rightarrow \times \mu) \end{aligned}$$

<!-- page 160 -->
from [nonempty!] sets of isomorphisms of  $\mathcal{F}^{|\perp}$ -prime-strips to [nonempty!] sets of isomorphisms of  $\mathcal{F}^{|\perp} \rightarrow \mu$ -prime-strips. Here, the second map may be regarded as being obtained from the first map via **composition** [in the case of the domain “ $\mathrm{Isom}_{\mathcal{F}^{|\perp}}(-, -)$ ”] with the **evaluation isomorphism**  ${}^\dagger \mathfrak{F}_{\mathrm{env}}^{|\perp} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\mathrm{gau}}^{|\perp}$  of (ii) and **composition** [in the case of the codomain “ $\mathrm{Isom}_{\mathcal{F}^{|\perp} \rightarrow \mu}(-, -)$ ”] with the isomorphism  ${}^\dagger \mathfrak{F}_{\mathrm{env}}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\mathrm{gau}}^{|\perp} \rightarrow \mu$  functorially obtained from this isomorphism of (ii). We shall refer to the full poly-isomorphism  ${}^\dagger \mathfrak{F}_{\mathrm{env}}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\Delta}^{|\perp} \rightarrow \mu$  as the  $\Theta \times \mu$ -link

$${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \mathrm{ell}} \mathrm{NF}} \xrightarrow{\Theta \times \mu} {}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \mathrm{ell}} \mathrm{NF}}$$

[cf. the “ $\Theta$ -link” of [IUTchI], Corollary 3.7, (i)] from  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \mathrm{ell}} \mathrm{NF}}$  to  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \mathrm{ell}} \mathrm{NF}}$ , and to the full poly-isomorphism  ${}^\dagger \mathfrak{F}_{\mathrm{gau}}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\Delta}^{|\perp} \rightarrow \mu$  as the  $\Theta \times \mu$ -link

$${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \mathrm{ell}} \mathrm{NF}} \xrightarrow{\Theta_{\mathrm{gau}} \times \mu} {}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \mathrm{ell}} \mathrm{NF}}$$

from  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \mathrm{ell}} \mathrm{NF}}$  to  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \mathrm{ell}} \mathrm{NF}}$ .

(iv) (Coric  $\mathcal{F}^{|\perp} \times \mu$ -Prime-Strips) The definition of the **unit portion** of the **theta** and **Gaussian monoids** involved [cf. Corollary 3.5, (ii); Corollary 3.6, (ii); Proposition 4.1, (iv); Proposition 4.2, (iv); Proposition 4.3, (iv); Proposition 4.4, (iv)] gives rise to **natural isomorphisms**

$${}^\dagger \mathfrak{F}_{\Delta}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\mathrm{env}}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\mathrm{gau}}^{|\perp}$$

— where we write  ${}^\dagger \mathfrak{F}_{\Delta}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\mathrm{env}}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\mathrm{gau}}^{|\perp}$  for the  $\mathcal{F}^{|\perp} \times \mu$ -prime-strips associated to the  $\mathcal{F}^{|\perp}$ -prime-strips  ${}^\dagger \mathfrak{F}_{\Delta}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\mathrm{env}}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\mathrm{gau}}^{|\perp}$ , respectively [cf. the functorial algorithm described in Definition 4.9, (vi)]. Moreover, by composing these natural isomorphisms with the poly-isomorphisms induced on the respective  $\mathcal{F}^{|\perp} \times \mu$ -prime-strips by the  $\Theta \times \mu$ - and  $\Theta \times \mu$ -links of (iii), one obtains a poly-isomorphism

$${}^\dagger \mathfrak{F}_{\Delta}^{|\perp} \rightarrow {}^\dagger \mathfrak{F}_{\Delta}^{|\perp}$$

which coincides with the **full** poly-isomorphism between these two  $\mathcal{F}^{|\perp} \times \mu$ -prime-strips — that is to say, “ $(-) \mathfrak{F}_{\Delta}^{|\perp} \rightarrow \mu$ ” is an **invariant** of both the  $\Theta \times \mu$ - and  $\Theta_{\mathrm{gau}} \times \mu$ -links. Finally, this full poly-isomorphism induces [cf. Definition 4.9, (vii); [IUTchI], Remark 5.2.1, (i)] the **full** poly-isomorphism

$${}^\dagger \mathfrak{D}_{\Delta}^{|\perp} \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{\Delta}^{|\perp}$$

between the associated  $\mathcal{D}^{|\perp}$ -prime-strips; we shall refer to this poly-isomorphism as the  $\mathcal{D} - \Theta^{\pm \mathrm{ell}} \mathrm{NF}$ -link from  ${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D} - \Theta^{\pm \mathrm{ell}} \mathrm{NF}}$  to  ${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D} - \Theta^{\pm \mathrm{ell}} \mathrm{NF}}$ .

(v) (Coric Global Realified Frobenioids) The full poly-isomorphism  ${}^\dagger \mathfrak{D}_{\Delta}^{|\perp} \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{\Delta}^{|\perp}$  of (iv) induces [cf. Corollary 4.5, (ii)] an isomorphism of collections of data

$$\begin{aligned} & (\mathcal{D}^{|\perp} ({}^\dagger \mathfrak{D}_{\Delta}^{|\perp}), \mathrm{Prime}(\mathcal{D}^{|\perp} ({}^\dagger \mathfrak{D}_{\Delta}^{|\perp}))) \xrightarrow{\sim} \mathbb{V}, \{{}^\dagger \rho_{\mathcal{D}^{|\perp}, \mathbb{V}}\}_{\mathbb{V} \in \mathbb{V}}) \\ & \xrightarrow{\sim} (\mathcal{D}^{|\perp} ({}^\dagger \mathfrak{D}_{\Delta}^{|\perp}), \mathrm{Prime}(\mathcal{D}^{|\perp} ({}^\dagger \mathfrak{D}_{\Delta}^{|\perp}))) \xrightarrow{\sim} \mathbb{V}, \{{}^\dagger \rho_{\mathcal{D}^{|\perp}, \mathbb{V}}\}_{\mathbb{V} \in \mathbb{V}}) \end{aligned}$$

<!-- page 161 -->
— *i.e., consisting of a Frobenioid, a bijection, and a collection of isomorphisms of topological monoids indexed by  $\underline{\mathbb{V}}$ . Moreover, this isomorphism of collections of data is compatible, relative to the  $\Theta^{\times \mu}$ - and  $\Theta_{\text{gau}}^{\times \mu}$ -links of (iii), with the  $\mathbb{R}_{>0}$ -orbits of the isomorphisms of collections of data*

$$\begin{aligned} (\dagger \mathcal{C}_\Delta^{\text{l}}, \text{Prime}(\dagger \mathcal{C}_\Delta^{\text{l}}) &\xrightarrow{\sim} \underline{\mathbb{V}}, \{\dagger \rho_{\Delta, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}) \\ &\xrightarrow{\sim} (\mathcal{D}^{\text{l}}(\dagger \mathfrak{D}_\Delta^{\text{l}}), \text{Prime}(\mathcal{D}^{\text{l}}(\dagger \mathfrak{D}_\Delta^{\text{l}})) \xrightarrow{\sim} \underline{\mathbb{V}}, \{\dagger \rho_{\mathcal{D}^{\text{l}}, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}) \end{aligned}$$

$$\begin{aligned} (\dagger \mathcal{C}_\Delta^{\text{l}}, \text{Prime}(\dagger \mathcal{C}_\Delta^{\text{l}}) &\xrightarrow{\sim} \underline{\mathbb{V}}, \{\dagger \rho_{\Delta, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}) \\ &\xrightarrow{\sim} (\mathcal{D}^{\text{l}}(\dagger \mathfrak{D}_\Delta^{\text{l}}), \text{Prime}(\mathcal{D}^{\text{l}}(\dagger \mathfrak{D}_\Delta^{\text{l}})) \xrightarrow{\sim} \underline{\mathbb{V}}, \{\dagger \rho_{\mathcal{D}^{\text{l}}, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}) \end{aligned}$$

obtained by applying the functorial algorithm discussed in the final portion of Corollary 4.6, (ii). Here, the “ $\mathbb{R}_{>0}$ -orbits” are defined relative to the **natural  $\mathbb{R}_{>0}$ -actions** on the Frobenioids involved obtained by multiplying the “arithmetic degrees” by a given element  $\in \mathbb{R}_{>0}$  [cf. [FrdI], Example 6.3; [FrdI], Theorem 6.4, (ii); [IUTchI], Remark 3.1.5].

(vi) (Frobenius-pictures) Let  $\{^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}\}_{n \in \mathbb{Z}}$  be a collection of distinct  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$  indexed by the integers. Then by applying the  $\Theta^{\times \mu}$ - and  $\Theta_{\text{gau}}^{\times \mu}$ -links of (iii), we obtain infinite chains

$$\begin{aligned} \dots &\xrightarrow{\Theta^{\times \mu}} (n-1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta^{\times \mu}} n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta^{\times \mu}} (n+1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta^{\times \mu}} \dots \\ \dots &\xrightarrow{\Theta_{\text{gau}}^{\times \mu}} (n-1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta_{\text{gau}}^{\times \mu}} n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta_{\text{gau}}^{\times \mu}} (n+1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta_{\text{gau}}^{\times \mu}} \dots \end{aligned}$$

of  $\Theta^{\times \mu} / \Theta_{\text{gau}}^{\times \mu}$ -linked  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$ . Either of these infinite chains may be represented symbolically as an **oriented graph**  $\vec{\Gamma}$  [cf. [AbsTopIII], §0]

![Figure on page 161](figures/IUTch-II/p161-diagram-9.jpeg)

— *i.e., where the arrows correspond to either the “ $\xrightarrow{\Theta^{\times \mu}} 's$ ” or the “ $\xrightarrow{\Theta_{\text{gau}}^{\times \mu}} 's$ ”, and the “•’s” correspond to the “ ${}^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$ ”. This oriented graph  $\vec{\Gamma}$  admits a natural action by  $\mathbb{Z}$  — i.e., a **translation symmetry** — but it does not admit arbitrary permutation symmetries. For instance,  $\vec{\Gamma}$  does not admit an automorphism that switches two adjacent vertices, but leaves the remaining vertices fixed — cf. the discussion of [IUTchI], Corollary 3.8; [IUTchI], Remark 3.8.1.*

*Proof.* The various assertions of Corollary 4.10 follow immediately from the definitions and the references quoted in the statements of these assertions. ○

**Remark 4.10.1.** Strictly speaking [cf. Remark 4.6.2, (i)], the  $\mathcal{F}^{\text{l}}$ -prime-strips constructed, in Corollary 4.10, (ii), from the theta and Gaussian monoids of Corollary 4.6, (iv), are only well-defined up to an *indeterminacy*, at the  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , relative to *automorphisms of the split Frobenioid* at such  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  that induce the identity automorphism on the associated  $\mathcal{F}^{\text{l}} \times$ -prime-strip. On the other hand, such

<!-- page 162 -->
indeterminacies may, in essence, be ignored, since they are “*absorbed*” in the *full poly-isomorphisms* that appear in the  $\Theta^{\times\mu}-$  and  $\Theta_{\text{gau}}^{\times\mu}\text{-links}$  of Corollary 4.10, (iii).

### **Remark 4.10.2.**

(i) Although both the  $\Theta^{\times\mu}-$  and  $\Theta_{\text{gau}}^{\times\mu}\text{-links}$  are treated, in essence, on an equal footing in Corollary 4.10, in the remainder of the present series of papers, we shall ultimately mainly be interested in [a further enhanced version of] the  $\Theta_{\text{gau}}^{\times\mu}\text{-link}$ . On the other hand, the *significance* of the  $\Theta^{\times\mu}\text{-link}$  lies in the fact that it is precisely by thinking of [a further enhanced version of] the  $\Theta_{\text{gau}}^{\times\mu}\text{-link}$  as an object that is constructed as the *composite* of the  $\Theta^{\times\mu}\text{-link}$  with the operation of *Galois evaluation* that one may establish the crucial **multiradiality** properties discussed in [IUTchIII], Theorem 3.11.

(ii) At  $\underline{v} \in \mathbb{V}^{\text{bad}}$ , the  $\Theta^{\times\mu}\text{-link}$  may be thought of as a sort of *equivalence* between the *split theta monoids* of Proposition 3.1, (i) [cf. also Corollary 1.12, (ii)] and certain submonoids of the *constant monoids* of Proposition 3.1, (ii), equipped with the *splittings* that arise from the  $q$ -parameter “ $\underline{q}$ ” [cf. the discussion of “ $\tau_{\underline{v}}^+$ ” in [IUTchI], Example 3.2, (iv)]. On the other hand, it is important to note in this context that unlike the case with the *splittings* that occur in the case of the *theta monoids*, the splittings that occur in the case of the *constant monoids* do **not** arise from the operation of **Galois evaluation** — i.e., from a *splitting* “ $H \hookrightarrow G_{\underline{v}}$ ” at the *level of Galois groups* of some surjection  $G_{\underline{v}} \twoheadrightarrow H$ . In particular, the splittings in the case of the constant monoids do **not** *admit a natural multiradial formulation* [cf. Remark 1.11.5; Proposition 3.4, (ii)], as in the case of the theta monoids [cf. Corollary 1.12, (iii)], that allows one to *decouple* the monoids into “*purely radial*” and “*purely coric*” components [cf. discussion of Remarks 1.11.4, (i); 1.12.2, (vi)].

### **Remark 4.10.3.**

(i) The “*coricity of  $\mathcal{F}^+ \times \mu$ -prime-strips*”

$${}^\dagger \mathfrak{F}_\Delta^+ \times \mu \quad \xrightarrow{\sim} \quad {}^\ddagger \mathfrak{F}_\Delta^+ \times \mu$$

discussed in Corollary 4.10, (iv), amounts, in essence, to the “*coricity of  $\mathcal{D}^+$ -prime-strips*”  ${}^\dagger \mathfrak{D}_\Delta^+ \xrightarrow{\sim} {}^\ddagger \mathfrak{D}_\Delta^+$  [cf. Corollary 4.10, (iv)], together with the “*coricity of [various quotients by torsion of] the units  $\mathcal{O}^\times(-)$* ” of the Frobenioids involved — cf. [IUTchI], Corollary 3.7, (ii), (iii). In [IUTchIII], this **coricity of the units** will play a *central role* when we apply the theory of the **log-wall** [cf. [AbsTopIII]]. In particular, this coricity of the units will allow us to *compare* **volumes** on either side of the  $\Theta^{\times\mu}-$ ,  $\Theta_{\text{gau}}^{\times\mu}\text{-links}$ .

(ii) Unlike the units [cf. the discussion of (i)!], the “*divisor monoid*”, or “*value group*”, portion of the Frobenioids involved is *by no means preserved by the  $\Theta^{\times\mu}-$ ,  $\Theta_{\text{gau}}^{\times\mu}\text{-links}$* ! Indeed, this “value group” portion of the  $\Theta^{\times\mu}-$ ,  $\Theta_{\text{gau}}^{\times\mu}\text{-links}$  may be thought of as a sort of “*Frobenius morphism*” — cf. the discussion of Remark 3.6.2, (iii), as well as Remark 4.11.1 below. Alternatively, from the point of view of the analogy between [complex or  $p$ -adic] Teichmüller theory and the theory of

<!-- page 163 -->
the present series of papers, this portion of the  $\Theta^{\times\mu}-$ ,  $\Theta_{\text{gau}}^{\times\mu}\text{-links}$  may be thought of as a sort of *Teichmüller deformation* [cf. the discussion of [IUTchI], Remark 3.9.3, (ii)]. Indeed, the computation of the **“volume distortion”** arising from this **“arithmetic Teichmüller deformation”** may, in some sense, be regarded as the *ultimate goal* of the present series of papers.

(iii) In the context of the discussion of (ii), it is interesting to note that if one restricts the value group portion of the  $\Theta_{\text{gau}}^{\times\mu}\text{-link}$  — i.e.,

$$\underline{q} \mapsto \left\{ \underline{q}^{j^2} \right\}_{1 \leq j \leq l^*}$$

[cf. Remark 3.6.2, (iii)] — to the label  $j = 1$ , then the resulting correspondence

$$\underline{q} \mapsto \underline{q}$$

may be naturally identified with the “*identity*” — cf. the discussion of Remark 3.6.2, (iii). Put another way, the *restriction to the label  $j = 1$  of the Gaussian distribution* may be identified, for instance at the level of *realifications*, with the *pivotal distribution* discussed in [IUTchI], Example 5.4, (vii). On the other hand, in this context, it is important to observe that the operation of restriction to various *proper subsets* of the set of all labels  $|\mathbb{F}_l|$  *fails*, in general, *to be compatible* with the **crucial**  $\mathbb{F}_l^{\times\pm}\text{-}$  and  $\mathbb{F}_l^*\text{-}$ **symmetries** of Corollaries 4.5, (iii); 4.6, (iii); 4.7, (ii); 4.8, (ii) [cf. also the discussion of Remark 2.6.3].

![Fig. 4.3 (picture of the figure from the PDF)](figures/IUTch-II/p163-fig-4.3.png)

Fig. 4.3: Étale-picture of  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF}\text{-}$ Hodge Theaters

**Corollary 4.11.** (Étale-pictures of Base- $\Theta^{\pm\text{ell}}\text{NF}\text{-}$ Hodge Theaters) *Sup-pose that we are in the situation of Corollary 4.10, (vi).*

(i) Write

$$\dots \xrightarrow{\mathcal{D}} {}^n\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF}} \xrightarrow{\mathcal{D}} (n+1)\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF}} \xrightarrow{\mathcal{D}} \dots$$

<!-- page 164 -->
— where  $n \in \mathbb{Z}$  — for the **infinite chain** of  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF-linked } \mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  [cf. Corollary 4.10, (iv), (vi)] induced by either of the infinite chains of Corollary 4.10, (vi). Then this infinite chain induces a **chain of full poly-isomorphisms**

$$\dots \xrightarrow{\sim} {}^n\mathfrak{D}_\Delta^+ \xrightarrow{\sim} {}^{(n+1)}\mathfrak{D}_\Delta^+ \xrightarrow{\sim} \dots$$

[cf. Corollary 4.10, (iv)]. That is to say, “ ${}^{(-)}\mathfrak{D}_\Delta^+$ ” forms a **constant invariant** [cf. the discussion of [IUTchI], Remark 3.8.1, (ii)] — i.e., a **mono-analytic core** [cf. the situation discussed in [IUTchI], Remark 3.9.1] — of the above infinite chain.

(ii) If we regard each of the  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF-Hodge theaters of the chain of (i) as a spoke emanating from the mono-analytic core “ ${}^{(-)}\mathfrak{D}_\Delta^+$ ” discussed in (i), then we obtain a **diagram** — i.e., an **étale-picture** of  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  — as in Fig. 4.3 above [cf. the situation discussed in [IUTchI], Corollaries 4.12, 6.10]. Thus, each spoke may be thought of as a **distinct “arithmetic holomorphic structure”** on the mono-analytic core. Finally, [cf. the situation discussed in [IUTchI], Corollaries 4.12, 6.10] this diagram satisfies the important property of admitting **arbitrary permutation symmetries** among the spokes [i.e., the labels  $n \in \mathbb{Z}$  of the  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$ ].$ 

(iii) The constructions of (i) and (ii) are **compatible**, in the evident sense, with the constructions of [IUTchI], Corollaries 4.12, 6.10, relative to the **natural identification isomorphisms** “ ${}^{(-)}\mathfrak{D}_\Delta^+ \xrightarrow{\sim} {}^{(-)}\mathfrak{D}_>^+$ ” [cf. Corollary 4.10, (i); the discussion preceding [IUTchI], Example 5.4] and the operation of passing to the underlying  $\mathcal{D}\text{-}\Theta\text{NF-}$  [in the case of [IUTchI], Corollary 4.12] and  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{-Hodge theaters}$  [in the case of [IUTchI], Corollary 6.10].

*Proof.* The various assertions of Corollary 4.11 follow immediately from the definitions and the references quoted in the statements of these assertions. ○

**Remark 4.11.1.** The  $\Theta_{\text{gau}}^{\times\mu}\text{-link}$  of Corollary 4.10, (iii), may be thought of, roughly, as a sort of *transformation*

$$\underline{q} \mapsto \underline{q} \begin{pmatrix} 1^2 \\ \vdots \\ (l^*)^2 \end{pmatrix}$$

— cf. the discussion of Remark 3.6.2, (iii). From this point of view, the infinite chain of the **Frobenius-picture** discussed in Corollary 4.10, (vi), may be represented as an *infinite iteration*

$$\underline{q} \mapsto \begin{pmatrix} \begin{pmatrix} 1^2 \\ \vdots \\ (l^*)^2 \end{pmatrix} \end{pmatrix} \begin{pmatrix} 1^2 \\ \vdots \\ (l^*)^2 \end{pmatrix} \dots$$

<!-- page 165 -->
of this transformation. By contrast, the associated **étale-picture** discussed in Corollary 4.11 corresponds to a sort of *commutativity* involving these “theta exponents”

$$\underline{q} \mapsto \underline{q} \begin{pmatrix} 1^2 \\ \vdots \\ (l^*)^2 \end{pmatrix} \cdot \begin{pmatrix} 1^2 \\ \vdots \\ (l^*)^2 \end{pmatrix} \cdot \begin{pmatrix} 1^2 \\ \vdots \\ (l^*)^2 \end{pmatrix} \dots$$

— cf. the “*arbitrary permutation symmetries*” discussed in Corollary 4.11, (ii). In this context, it is useful to recall the analogy between the **classical Gaussian integral** and the theory of the present series of papers [cf. Remark 1.12.5] — an analogy in which the “*order-conscious*” **Frobenius-picture** corresponds to the **cartesian coordinate** representation of the Gaussian integral, while the “*permutation-symmetric*” **étale-picture** corresponds to the **polar coordinate** representation of the Gaussian integral. Finally, from the point of view of the discussion of Remark 4.7.4, the *l-torsion* that occurs as the index set of the various “ $\underline{q}^{j^2}$ ’s” that appear in the Gaussian monoid of each  $\Theta^{\pm \text{ell}}$ NF-Hodge theater may be thought of as a sort of **multiradial combinatorial representation** of the distinct “**arithmetic holomorphic structures**” corresponding to the various  $\Theta^{\pm \text{ell}}$ NF-Hodge theaters.

**Remark 4.11.2.** At this point, we pause to review the theory developed so far in the present series of papers.

(i) The notion of a  $\Theta^{\pm \text{ell}}$ *NF-Hodge theater* [cf. [IUTchI], Definition 6.13, (i)] is intended as a *model of* **conventional scheme-theoretic arithmetic geometry** — i.e., more precisely, of the conventional scheme-theoretic arithmetic geometry surrounding the *theta function* at primes of bad reduction  $\in \underline{\mathbb{V}}^{\text{bad}}$  of the elliptic curve over a number field under consideration. At a more technical level, a  $\Theta^{\pm \text{ell}}$ NF-Hodge theater may be thought of as an apparatus that allows one to construct a sort of **bridge** between the **number field** and **theta functions** [at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ] under consideration. From a more concrete point of view, this bridge is realized by the **Gaussian distribution** — i.e., a globalized version of the *theta values*

$$\left\{ \underline{q}_{\underline{v}}^{j^2} \right\}_{1 \leq j \leq l^*}$$

*at l-torsion points* [cf. Remark 3.6.2, (iii)]. Here, we remark that the term “Gaussian distribution” is intended as an intuitive expression that includes the more technical notions of “Gaussian monoids” and “Gaussian Frobenioids”. The Gaussian distribution also plays the *crucial role* of allowing the construction of the [*non-scheme/ring-theoretic!*]  $\Theta_{\text{gau}}^{\times \mu}$ -**link** between distinct  $\Theta^{\pm \text{ell}}$ NF-Hodge theaters [cf. Corollary 4.10, (iii)] — i.e., between **distinct** *models of conventional scheme-theoretic arithmetic geometry*.

(ii) Within a single  $\Theta^{\pm \text{ell}}$ NF-Hodge theater, the theory of étale and Frobenioid-theoretic **theta functions** developed in [EtTh] is applied to construct a *single connected geometric* “*Kummer theory-compatible theater for evaluation of the theta function*”, whose *étale-theoretic realization* admits a **multiradial formulation** [cf. the theory of §1, especially Corollary 1.12], and whose connectedness allows one to establish **conjugate synchronization** [cf. the discussion of Remark 2.6.1]

<!-- page 166 -->
between the various copies of the absolute Galois group of the base field at the various  $l$ -torsion points at which the theta function is evaluated. Moreover, this conjugate synchronization satisfies the crucial property of *compatibility* with the  $\mathbb{F}_l^{\times\pm}\text{-symmetry}$  [cf. the discussion of Remark 3.5.2, as well as Corollaries 4.5, (iii); 4.6, (iii)] of the underlying  $\mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridge}$  [cf. [IUTchI], Proposition 6.8, (i)] of the  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater under consideration. Conjugate synchronization plays an essential role in establishing the **coricity of the units** [cf. Corollary 4.10, (iv)] in a fashion which is *compatible* with both the *étale-theoretic* — i.e., “**an-abelian**” — and *abstract monoid/Frobenioid-theoretic* — i.e., “**post-anabelian**” — representations of the *Gaussian monoids* [cf. the discussion of Remark 3.8.3]. Here, we recall that the “post-anabelian” representation of the Gaussian monoids is necessary to construct the  $\Theta_{\text{gau}}^{\times\mu}\text{-link}$  of Corollary 4.10, (iii) [cf. Remarks 3.6.2, (ii); 3.8.3, (i)]. On the other hand, the “anabelian” representation of the Gaussian monoids will play an essential role when we apply the theory of the **log-wall** [cf. [AbsTopIII]] in [IUTchIII] [cf. Remark 3.8.3, (ii)]. Another important aspect of the theory of Gaussian distributions, at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , is the **canonical splittings** of the monoids involved into “**unit**” and “**value group**” components. These splittings may be thought of, in the context of the  $\Theta_{\text{gau}}^{\times\mu}\text{-link}$ , as corresponding to the “**non-deformed**” [cf. the “coricity of the units”] and “**Teichmüller-dilated**” [cf. the “value group” portion of the Gaussian distribution] real dimensions that appear in classical complex Teichmüller theory [cf. the discussion of Remark 4.10.3, (i), (ii)]. Finally, these splittings will play a crucial role in the theory of **log-shells** [cf. [AbsTopIII]], which we shall apply in [IUTchIII].$ 

(iii) By contrast, the **number fields** that appear in the underlying  $\Theta\text{NF-Hodge theater}$  of the  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  under consideration [cf. the theory of [IUTchI], §5] will ultimately, in [IUTchIII], in the context of **log-shells**, play the role of *relating* — via the **ring structure** of these number fields —  **$\boxtimes$ -line bundles** [i.e., “idèlic” or “Frobenioid-theoretic” line bundles] to “ **$\boxplus$ -line bundles**” [i.e., line bundles thought of as *modules*] — cf. the discussion of Remark 4.7.2. Such relationships are only possible if one considers **all** of the **primes** of the number fields involved [cf. [AbsTopIII], Remark 5.10.2, (iv)]. Constructions associated to these number fields satisfy the property of being compatible with the  $\mathbb{F}_l^*\text{-symmetry}$  [cf. [IUTchI], Proposition 4.9, (i)] of the underlying NF-bridge of the  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  under consideration. Unlike the  $\mathbb{F}_l^{\times\pm}\text{-symmetry}$  discussed in (ii), which is *combinatorially* **uniradial** in nature and may be thought of, in the context of the *splittings* discussed in (ii), as being associated with the “*units*”, the  $\mathbb{F}_l^*\text{-symmetry}$  is *combinatorially* **multiradial** in nature and may be thought of, in the context of the *splittings* discussed in (ii), as being associated with the “*value groups*” [cf. the discussion of Remarks 4.7.3, 4.7.4, 4.7.5]. On the other hand, [cf. the discussion of (ii)] the  $\mathbb{F}_l^{\times\pm}\text{-symmetry}$  satisfies the crucial property of being *compatible with* **conjugate synchronization** — a property which may only be established after one isolates the prime-strips under consideration from the **conjugacy indeterminacies** *inherent in the global structure of the absolute Galois group of a number field* [cf. Remark 4.7.2]. Put another way, conjugate synchronization may only be established once the prime-strips under consideration are treated as objects which are **free** of any **combinatorial constraints** arising from the “**prime-trees**” associated to a number field [cf. the discussion of [IUTchI], Remark 4.3.1]. On the other hand, one important property shared by both the  $\mathbb{F}_l^{\times\pm}\text{-}$  and  $\mathbb{F}_l^*\text{-symmetries}$  is the

<!-- page 167 -->
**connectedness** of the global objects that appear in the  $[\Theta^{\text{ell}}-/\text{NF-bridges of}]$  these symmetries. This connectedness plays an essential role in the bookkeeping operations involving the **labels** of the evaluation points [cf. the discussion of Remarks 3.5.2 and 4.5.3, (iii), as well as [IUTchI], Remark 4.9.2, (i)]. In particular, such bookkeeping operations cannot be implemented if, for instance, instead of working with a *global number field*, one attempts to take as one’s “global objects” *formal products* of the local objects at the various primes of the number field under consideration [cf. the discussion of [AbsTopIII], Remark 3.7.6, (v)]. Finally, we recall that the essential role played by these “global bookkeeping operations” gives rise, in light of the **profinite** nature of the global geometric étale fundamental groups involved, to a situation in which one must apply the “complements on tempered coverings” developed in [IUTchI], §2 [cf. Remark 4.5.3, (iii)].

(iv) One way to summarize the above discussion is as follows. The *bridge* constituted by the *Gaussian distribution* of a  $\Theta^{\pm\text{ell}}$NF-Hodge theater between *theta functions* and *number fields* may be thought of as being constructed by **dismantling** those aspects of the “**characteristic topography**” of the theta functions and number fields involved that constitute an *obstruction* to relating theta functions to number fields. In the case of theta functions, the main obstruction to constructing such a link to the number field under consideration is constituted by the **geometric dimension** of the tempered coverings of elliptic curves [at  $\underline{v} \in \overline{\mathbb{V}}^{\text{bad}}$ ] on which the theta functions are defined. This obstruction is resolved by means of the operation of **evaluation** at the *l-torsion points*. Thus, from the point of view of the scheme-theoretic Hodge-Arakelov theory of [HASurI], [HASurII], one may think of these *l-torsion points* as a sort of “*rough finite approximation*” of the tempered coverings of elliptic curves under consideration [cf. the discussion of [HASurI], §1.3.4]. By contrast, in the case of number fields, the main obstruction to constructing such a link to the theta functions under consideration is the “**prime-trees**” arising from the global structure of the number field, which give rise to the *conjugacy indeterminacies* that obstruct the establishment of **conjugate synchronization** [cf. the discussion of (iii) above]. This obstruction is resolved by dismantling the global prime-tree structure of the number fields involved by working with various **prime-strips** labeled by elements  $\in \mathbb{F}_l^*$  [cf. the discussion of [IUTchI], Remark 4.3.1]. Thus, one may think of these collections of prime-strips labeled by elements  $\in \mathbb{F}_l^*$  as “*rough finite approximations*” of the infinite prime-trees associated to the number fields involved. At a more **combinatorial level** [cf. the discussion of Remark 4.7.5], this dismantling process may be thought of as the process of dismantling the **ring structure** of  $\mathbb{F}_l$  — which we think of as a “*rough finite approximation*” of  $\mathbb{Z}$  [cf. [IUTchI], Remark 6.12.3, (i)] — into its **additive** and **multiplicative** components, which correspond, respectively, to the  $\mathbb{F}_l^{\times\pm}$ - and  $\mathbb{F}_l^*$ -symmetries.$ 

**Remark 4.11.3.** In the context of the discussion of Remark 4.11.2, it is interesting to observe that, whereas, from the point of view of the *combinatorics of the  $\mathbb{F}_l^{\times\pm}$ - and  $\mathbb{F}_l^*$ -symmetries*, one has correspondences

$$\Theta^{\text{ell}} \leftrightarrow \boxplus, \quad \text{NF} \leftrightarrow \boxtimes$$

— i.e., the  $\Theta^{\text{ell}}$ -bridge corresponds to the *additive  $\mathbb{F}_l^{\times\pm}$ -symmetry*, while the NF-bridge corresponds to the *multiplicative  $\mathbb{F}_l^*$ -symmetry* — at the level of *line bundles*,

<!-- page 168 -->
one has correspondences

$$\Theta^{\text{ell}} \leftrightarrow \boxtimes, \quad \text{NF} \leftrightarrow \boxplus$$

— i.e., the arithmetic line bundles under consideration are treated *multiplicatively*, via monoids or Frobenioids, in the context of the  $\Theta^{\text{ell}}$ -bridge, while the equivalence of such  $\boxtimes$ -line bundles with  $\boxplus$ -line bundles may only be realized in the context of the *global ring structure* of the number fields associated, via the theory of [IUTchI], §5, to the NF-bridge. This “**juggling of  $\boxplus$  and  $\boxtimes$** ” is reminiscent of the theory of the **log-wall** developed in [AbsTopIII] [cf., e.g., the discussion of [AbsTopIII], §I3] and, indeed, may be thought of as a sort of **combinatorial counterpart** to the “juggling of  $\boxplus$  and  $\boxtimes$ ” that occurs in the theory of the **log-wall**.

#### **Remark 4.11.4.**

(i) From the point of view of *scheme-theoretic Hodge-Arakelov theory*, the  $l$ -torsion points of an elliptic curve may be thought of as a “*rough finite approximation*” of the two real dimensions of the underlying real analytic manifold of a one-dimensional complex torus [cf. the discussion of [HASurI], §1.3.4]. In scheme-theoretic Hodge-Arakelov theory, one considers spaces of functions on these  $l$ -torsion points. The two dimensions mentioned above then correspond to a “holomorphic dimension” and a “one-dimensional deformation of this holomorphic dimension” [cf. the discussion of [HASurI], §1.4.2]. In the context of the theory of the present series of papers, we work, in effect, with an elliptic curve which is isogenous to the given elliptic curve via an isogeny of degree  $l$  — i.e., with “ $\underline{X}$ ” as opposed to “ $X$ ” — so that we may neglect the “holomorphic dimension” mentioned above and concentrate instead on the *deformations* of this “holomorphic dimension” [cf. the discussion of the Introduction to [EtTh]]. In particular, the various *possible values* at the various  $l$ -torsion points at which the theta function is evaluated in the theory of the present series of papers may be thought of as various *possible deformations* of the holomorphic structure, while the *specific values of the theta function* may be thought of as a *specific deformation* of the holomorphic structure. Here, we note that the parameter “ $0 \neq t \in \text{LabCusp}^\pm(-)$ ” that indexes these values — which, like the *tangent space* to the original elliptic curve, is *linear* which respect to the group structure of the elliptic curve — descends naturally [especially in the context of  $\Theta\text{NF-Hodge theater}!$ ] to the parameter “ $j \in \mathbb{F}_l^*$ ” — which may be thought of as the “square  $(\mathbb{F}_l^\times)^2$ ” of  $\mathbb{F}_l^\times$ , hence, like the *square of the tangent space* of the elliptic curve, which is naturally isomorphic to the *tangent space to the moduli space of elliptic curves* at the point determined by the elliptic curve in question, is *quadratic* in its dependence on the linear group structure of the elliptic curve. Finally, this point of view concerning the values of the theta function is reminiscent of the point of view of Remark 3.6.2, (iii), in which we observe that, in the context of the  $\Theta_{\text{gau}}^{\times \mu}$ -link, these values of the theta function may be thought of as a sort of “*deformation between the identity and a Frobenius morphism*”. The theta function involved may then be thought of as a sort of *continuous version* [i.e., as opposed to a “rough finite approximation”] of such a deformation.

(ii) From the point of view of the analogy between the theory of the present series of papers and *p-adic Teichmüller theory* [cf. [AbsTopIII], §I5], the portion of

<!-- page 169 -->
the infinite chain of  $\Theta^{\times\mu}$ -links of Corollary 4.10, (vi), parametrized by  $n \leq 0$ 

$$\dots \xrightarrow{\Theta^{\times\mu}} (n-1) \mathcal{H}T \Theta^{\pm \text{ell} \text{lNF}} \xrightarrow{\Theta^{\times\mu}} n \mathcal{H}T \Theta^{\pm \text{ell} \text{lNF}} \xrightarrow{\Theta^{\times\mu}} \dots \xrightarrow{\Theta^{\times\mu}} 0 \mathcal{H}T \Theta^{\pm \text{ell} \text{lNF}}$$

may be thought of as corresponding to the **canonical liftings** of  $p$ -adic Teichmüller theory. That is to say, each  $\Theta^{\pm \text{ell} \text{lNF}}$ -Hodge theater — which one may think of as representing the *conventional scheme theory* surrounding the *given number field equipped with an elliptic curve* — corresponds to a **hyperbolic curve** in positive characteristic equipped with a nilpotent ordinary **indigenous bundle** [cf. the discussion of [AbsTopIII], §I5]. The theta functions that give rise to the  $\Theta^{\times\mu}$ -links may be thought of as specifying the *specific canonical deformation* [cf. the discussion of (i)] that gives rise to this “canonical lifting”. The **canonical Frobenius lifting** on this canonical lifting may be thought of as corresponding to the theory to be developed in [IUTchIII]. From this point of view, the passage

### theta functions, number fields $\rightsquigarrow$ Gaussian distributions

[cf. the discussion of Remark 4.11.2] effected in the theory of the present series of papers presented thus far — i.e., at a more concrete level, the passage, via **Hodge-Arakelov-theoretic evaluation**, from the above semi-infinite chain to the corresponding semi-infinite chain

$$\dots \xrightarrow{\Theta_{\text{gau}}^{\times\mu}} (n-1) \mathcal{H}T \Theta^{\pm \text{ell} \text{lNF}} \xrightarrow{\Theta_{\text{gau}}^{\times\mu}} n \mathcal{H}T \Theta^{\pm \text{ell} \text{lNF}} \xrightarrow{\Theta_{\text{gau}}^{\times\mu}} \dots \xrightarrow{\Theta_{\text{gau}}^{\times\mu}} 0 \mathcal{H}T \Theta^{\pm \text{ell} \text{lNF}}$$

of  $\Theta_{\text{gau}}^{\times\mu}$ -links — may be thought of as corresponding to the passage

### $\mathcal{M}F^{\nabla}$ -objects $\rightsquigarrow$ Galois representations

in the case of the **canonical indigenous bundles** that occur in  $p$ -adic Teichmüller theory — cf. the discussion of [ $p$ Teich], Introduction, §1.3, §1.7; the discussion in [HASurI], §1.3, §1.4, of the relationship between such canonical indigenous bundles in the case of the moduli stack of elliptic curves and the *scheme-theoretic Hodge-Arakelov theory* of [HASurI], [HASurII]. Put another way, it corresponds to the passage from thinking of the “canonical lifting” as a curve equipped with the  $\mathcal{M}F^{\nabla}$ -object constituted by a *canonical Frobenius-invariant indigenous bundle* to thinking of the “canonical lifting” as a curve equipped with a *canonical Galois representation*, i.e., a canonical crystalline representation [that is to say, a representation that happens to arise from an  $\mathcal{M}F^{\nabla}$ -object] of the arithmetic fundamental group of the generic fiber of the curve into  $PGL_2(\mathbb{Z}_p)$ .

(iii) The analogy between the theory of the present series of papers and  $p$ -adic Teichmüller theory may also be seen, at a more *technical* level, in the following correspondences between various aspects of the theory presented thus far in the present series of papers and various aspects of the theory of [CanLift], §3 [cf. also Remark 4.11.5 below]:

- (a) The discussion of (ii) above is reminiscent of the important role played by the **canonical Galois representation** in the *absolute  $p$ -adic anabelian* theory of [CanLift], §3 [cf. the proof of [CanLift], Lemma 3.5].

<!-- page 170 -->
(b) In light of the important role played, in the present series of papers, by **mono-theta-theoretic cyclotomic rigidity** [which was reviewed in Definition 1.1, (ii); Remark 1.1.1], it is perhaps of interest to recall [cf. Remark 1.11.6] the important role played by *cyclotomic rigidity isomorphisms* in the theory of [CanLift], §3, via the theory of [AbsAnab], §2 [cf., especially, [AbsAnab], Lemmas 2.5, 2.6]. On the other hand, at the level of direct correspondences between the theory of the present series of papers and  $p$ -adic Teichmüller theory, it is perhaps better to think of mono-theta-theoretic cyclotomic rigidity as corresponding to the **local uniformizations** arising from the canonical indigenous bundle [cf. the discussion of Remark 3.6.5, (iii)].

(c) The important role played, in the present series of papers, by the “two-dimensional symmetry” constituted by the  $\mathbb{F}_l^{\times\pm}$ - and  $\mathbb{F}_l^*$ -symmetries — whose two-dimensionality may be thought of as corresponding to the *two real dimensions of the complex upper half-plane* [cf. the discussion of [IUTchI], Remark 6.12.3, (iii)] — is reminiscent of the important role played in the theory of [CanLift], §3, in effect, by the *vanishing* of the zero-th group cohomology module

$$H^0(\mathrm{Ad}(-))$$

of the canonical Galois representation associated to the canonical indigenous bundle — cf. the various *geometric conditions* over the ordinary locus and at the supersingular points of the mod  $p$  representations considered in [CanLift], Lemma 3.2. That is to say, the  $\mathbb{F}_l^{\times\pm}$ -symmetry may be regarded as corresponding to the **unipotent monodromy** over the **ordinary locus**

$$\left\{ \begin{pmatrix} 1 & * \\ 0 & 1 \end{pmatrix} \right\} \xrightarrow{\sim} \mathbb{F}_p$$

— which is isomorphic to the *additive* group underlying  $\mathbb{F}_p$  — while the  $\mathbb{F}_l^*$ -symmetry may be regarded as corresponding to the **toral monodromy** at the **supersingular points**

$$\left\{ \begin{pmatrix} * & 0 \\ 0 & *^{-1} \end{pmatrix} \right\} \xrightarrow{\sim} \mathbb{F}_p^{\times}$$

— which is isomorphic to the *multiplicative* group  $\mathbb{F}_p^{\times}$  and arises from extracting a  $(p-1)$ -th root of the Hasse invariant. Moreover, the “intuitive, conventional” nature of the theory over any single connected component of the ordinary locus — a theory which allows one, for instance, to construct  $q$ -parameters — is reminiscent of the *uniradial* nature of the  $\mathbb{F}_l^{\times\pm}$ -symmetry, while the fact that supersingular points lie *simultaneously* on irreducible components obtained as closures of distinct connected components of the ordinary locus is reminiscent of the *multiradiality* — i.e., compatibility with *simultaneous execution* in distinct Hodge theaters —

<!-- page 171 -->
of the  $\mathbb{F}_l^*$ -symmetry [cf. the discussion of Remark 4.7.4]. The above discussion is summarized, at the level of keywords, in Fig. 4.4 below.

| $\mathbb{F}_l^{\times \pm}$ -symmetry    | $\mathbb{F}_l^*$ -symmetry                   |
|------------------------------------------|----------------------------------------------|
| additive                                 | multiplicative                               |
| uniradial                                | multiradial                                  |
| <i>monodromy over the ordinary locus</i> | <i>monodromy at the supersingular points</i> |

![Fig. 4.4 (picture of the figure from the PDF)](figures/IUTch-II/p171-fig-4.4.png)

Fig. 4.4: Correspondence of symmetries with  $p$ -adic Teichmüller theory

(d) The important role played, in the present series of papers, by **conjugate synchronization** at the various evaluation points of the theta function — which gives rise, in the form of the **Gaussian distribution**, to the *links* between the various  $\Theta^{\pm \text{ell}}$ NF-Hodge theaters in the second semi-infinite chain that appeared in the discussion of (ii) — is reminiscent of the important role played in the theory of [CanLift], §3, by the description given in [CanLift], Lemma 3.4, of the first group cohomology module

$$H^1(\text{Ad}(-))$$

of the canonical Galois representation associated to the canonical indigenous bundle — whose “slope  $-1$  portion” may be thought of as governing the “*links*” between the “mod  $p^n$ ” and “mod  $p^{n+1}$ ” portions of the canonical Galois representation, as it is considered in the proof of [CanLift], Lemma 3.5. Here, we note that this description may be summarized, in effect, as asserting that the slope  $-1$  portion in question is, up to tensor product with an unramified Galois representation, isomorphic to a *direct product of  $3g - 3 + r$  copies of  $\mathbb{F}_p(-1)$*  [where the “ $(-1)$ ” denotes a Tate twist] — a situation that is reminiscent of the  $l^*$  *synchronized copies of cyclotomes* that occur in the context of the evaluation of the theta function considered in the present series of papers. Moreover, the **deformations of the canonical Galois representation** parametrized by this module “ $H^1(\text{Ad}(-))$ ” may be thought of as corresponding, in the theory of the present series of papers, to the “*independent  $\text{Aut}(G_{\bar{v}})$ -indeterminacies*” [i.e., for  $\bar{v} \in \mathbb{V}^{\text{non}}$ ] that occur at each label  $\in \mathbb{F}_l^*$  when one consider *multiradial representations of Gaussian monoids* — cf. the theory of [IUTchIII], §3; [IUTchIII], Remark 3.12.4, (iii).

[Here, we note that, in fact, the various “ $-1$ ’s” in (d) should be replaced by “ $1$ ’s” — cf. Remark 4.11.5 below.] Finally, we observe, with regard to (d), that the

<!-- page 172 -->
description in question that appears in [CanLift], Lemma 3.4, may be thought of as a reflection of the **ordinarity** [i.e., as opposed to just *admissibility*] of the positive characteristic nilpotent indigenous bundle under consideration, hence is reminiscent of the discussion of [AbsTopIII], Remark 5.10.3, (ii), of the correspondence between ordinarity in  $p$ -adic Teichmüller theory and the theory of the **étale theta function** developed in [EtTh].

**Remark 4.11.5.** We take this opportunity to correct a few notational errors in the statement of the condition  $(\dagger_M)$  of [CanLift], Lemma 3.4, which, however, *do not affect the proof* of this lemma in any substantive way. The subquotient “ $\mathbb{G}^2(M)$ ” (respectively, “ $\mathbb{G}^{-1}$ ”) should have been denoted “ $\mathbb{G}^{-2}(M)$ ” (respectively, “ $\mathbb{G}^1$ ”). The subquotient  $\mathbb{G}^{-2}(M)$  (respectively,  $\mathbb{G}^1$ ) is isomorphic to the tensor product of an unramified module with a Tate twist  $\mathbb{F}_p(-2)$  (respectively,  $\mathbb{F}_p(1)$ ). That is to say, there is a *sign error* in the Tate twists stated in  $(\dagger_M)$ . Finally, in order to obtain the desired *dimensions* over  $\mathbb{F}_p$ , one must replace the cohomology module

$$“M \stackrel{\text{def}}{=} H^1(\Delta_{X^{\log}}, \text{Ad}(V_{\mathbb{F}_p}))”$$

by the submodule of this module consisting of elements whose restriction to each of the cuspidal inertia groups of  $\Delta_{X^{\log}}$  is *upper triangular* with respect to the filtration determined by the *nilpotent monodromy* action on  $V_{\mathbb{F}_p}$  [i.e., by the cuspidal inertia group in question]. That is to say, an elementary computation shows that the operation of restriction to this submodule has the effect of *lowering* the dimension of  $\mathbb{G}^{-2}(M)$  from  $3g - 3 + 2r$  to  $3g - 3 + r$ , as desired.

<!-- page 173 -->
## Bibliography

[Lehto] O. Lehto, *Univalent Functions and Teichmüller Spaces, Graduate Texts in Mathematics* **109**, Springer-Verlag (1987).

[pOrd] S. Mochizuki, A Theory of Ordinary  $p$ -adic Curves, *Publ. Res. Inst. Math. Sci.* **32** (1996), pp. 957-1151.

[pTeich] S. Mochizuki, *Foundations of  $p$ -adic Teichmüller Theory, AMS/IP Studies in Advanced Mathematics* **11**, American Mathematical Society/International Press (1999).

[pGC] S. Mochizuki, The Local Pro- $p$  Anabelian Geometry of Curves, *Invent. Math.* **138** (1999), pp. 319-423.

[HASurI] S. Mochizuki, A Survey of the Hodge-Arakelov Theory of Elliptic Curves I, *Arithmetic Fundamental Groups and Noncommutative Algebra, Proceedings of Symposia in Pure Mathematics* **70**, American Mathematical Society (2002), pp. 533-569.

[HASurII] S. Mochizuki, A Survey of the Hodge-Arakelov Theory of Elliptic Curves II, *Algebraic Geometry 2000, Azumino, Adv. Stud. Pure Math.* **36**, Math. Soc. Japan (2002), pp. 81-114.

[AbsAnab] S. Mochizuki, The Absolute Anabelian Geometry of Hyperbolic Curves, *Galois Theory and Modular Forms, Kluwer Academic Publishers* (2004), pp. 77-122.

[CanLift] S. Mochizuki, The Absolute Anabelian Geometry of Canonical Curves, *Kazuya Kato's fiftieth birthday, Doc. Math. 2003, Extra Vol.,* pp. 609-640.

[AbsSect] S. Mochizuki, Galois Sections in Absolute Anabelian Geometry, *Nagoya Math. J.* **179** (2005), pp. 17-45.

[SemiAnbd] S. Mochizuki, Semi-graphs of Anabelioids, *Publ. Res. Inst. Math. Sci.* **42** (2006), pp. 221-322.

[CombGC] S. Mochizuki, A combinatorial version of the Grothendieck conjecture, *Tohoku Math. J.* **59** (2007), pp. 455-479.

[Cusp] S. Mochizuki, Absolute anabelian cuspidalizations of proper hyperbolic curves, *J. Math. Kyoto Univ.* **47** (2007), pp. 451-539.

[FrdI] S. Mochizuki, The Geometry of Frobenioids I: The General Theory, *Kyushu J. Math.* **62** (2008), pp. 293-400.

[FrdII] S. Mochizuki, The Geometry of Frobenioids II: Poly-Frobenioids, *Kyushu J. Math.* **62** (2008), pp. 401-460.

[EtTh] S. Mochizuki, The Étale Theta Function and its Frobenioid-theoretic Manifestations, *Publ. Res. Inst. Math. Sci.* **45** (2009), pp. 227-349.

[AbsTopI] S. Mochizuki, Topics in Absolute Anabelian Geometry I: Generalities, *J. Math. Sci. Univ. Tokyo* **19** (2012), pp. 139-242.

[AbsTopII] S. Mochizuki, Topics in Absolute Anabelian Geometry II: Decomposition Groups and Endomorphisms, *J. Math. Sci. Univ. Tokyo* **20** (2013), pp. 171-269.

<!-- page 174 -->
[AbsTopIII] S. Mochizuki, Topics in Absolute Anabelian Geometry III: Global Reconstruction Algorithms, *J. Math. Sci. Univ. Tokyo* **22** (2015), pp. 939-1156.

[IUTchI] S. Mochizuki, *Inter-universal Teichmüller Theory I: Construction of Hodge Theaters*, RIMS Preprint **1756** (August 2012), to appear in *Publ. Res. Inst. Math. Sci.*

[IUTchIII] S. Mochizuki, *Inter-universal Teichmüller Theory III: Canonical Splittings of the Log-theta-lattice*, RIMS Preprint **1758** (August 2012), to appear in *Publ. Res. Inst. Math. Sci.*

[IUTchIV] S. Mochizuki, *Inter-universal Teichmüller Theory IV: Log-volume Computations and Set-theoretic Foundations*, RIMS Preprint **1759** (August 2012), to appear in *Publ. Res. Inst. Math. Sci.*

[NSW] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of number fields*, Grundlehren der Mathematischen Wissenschaften **323**, Springer-Verlag (2000).

[Szp] L. Szpiro, *Degrés, intersections, hauteurs in Astérisque* **127** (1985), pp. 11-28.

Updated versions of preprints are available at the following webpage:

<http://www.kurims.kyoto-u.ac.jp/~motizuki/papers-english.html>