<!--
Inter-universal Teichmüller Theory I: Construction of Hodge Theaters
Shinichi Mochizuki. Version of 2020-05-18 from https://www.kurims.kyoto-u.ac.jp/~motizuki/papers-english.html
Converted from ../pdf/IUTch-I.pdf by OCR (Marker 2.2.0, accurate mode, Surya OCR 2.5).
Formulas are LaTeX. OCR can misread rare symbols: check exact wording in ../text/ or the PDF.
A "page N" comment marks the start of page N of the PDF. Figures are images in figures/IUTch-I/: every
captioned figure is cut from the PDF (pNNN-fig-X.Y.png); many are also transcribed above it as a table or LaTeX.
-->

<!-- page 1 -->
# INTER-UNIVERSAL TEICHMÜLLER THEORY I: CONSTRUCTION OF HODGE THEATERS

SHINICHI MOCHIZUKI

May 2020

**ABSTRACT.** The present paper is the first in a series of four papers, the goal of which is to establish an *arithmetic* version of *Teichmüller theory* for **number fields** equipped with an **elliptic curve** — which we refer to as “**inter-universal Teichmüller theory**” — by applying the theory of *semi-graphs of anabelioids, Frobenioids, the étale theta function, and log-shells* developed in earlier papers by the author. We begin by fixing what we call “*initial  $\Theta$ -data*”, which consists of an *elliptic curve*  $E_F$  over a *number field*  $F$ , and a *prime number*  $l \geq 5$ , as well as some other technical data satisfying certain technical properties. This data determines various *hyperbolic orbicurves* that are related via finite étale coverings to the once-punctured elliptic curve  $X_F$  determined by  $E_F$ . These finite étale coverings admit various *symmetry properties* arising from the **additive** and **multiplicative** structures on the ring  $\mathbb{F}_l = \mathbb{Z}/l\mathbb{Z}$  acting on the  *$l$ -torsion points* of the elliptic curve. We then construct “ $\Theta^{\pm \text{ell}}$ NF-Hodge theaters” associated to the given  $\Theta$ -data. These  $\Theta^{\pm \text{ell}}$ NF-Hodge theaters may be thought of as *miniature models of conventional scheme theory* in which the **two underlying combinatorial dimensions** of a number field — which may be thought of as corresponding to the **additive** and **multiplicative** structures of a ring or, alternatively, to the **group of units** and **value group** of a local field associated to the number field — are, in some sense, “**dismantled**” or “**disentangled**” from one another. All  $\Theta^{\pm \text{ell}}$ NF-Hodge theaters are isomorphic to one another, but may also be related to one another by means of a “ **$\Theta$ -link**”, which relates certain *Frobenioid-theoretic* portions of one  $\Theta^{\pm \text{ell}}$ NF-Hodge theater to another in a fashion that is **not compatible with the respective conventional ring/scheme theory structures**. In particular, it is a *highly nontrivial problem to relate the ring structures* on either side of the  $\Theta$ -link to one another. This will be achieved, up to certain “*relatively mild indeterminacies*”, in future papers in the series by applying the **absolute anabelian geometry** developed in earlier papers by the author. The resulting *description of an “alien ring structure”* [associated, say, to the *domain* of the  $\Theta$ -link] in terms of a given ring structure [associated, say, to the *codomain* of the  $\Theta$ -link] will be applied in the final paper of the series to obtain results in *diophantine geometry*. Finally, we discuss certain technical results concerning **profinite conjugates** of decomposition and inertia groups in the **tempered fundamental group** of a  $p$ -adic hyperbolic curve that will be of use in the development of the theory of the present series of papers, but are also of independent interest.

## Contents:

### Introduction

### §0. Notations and Conventions

### §1. Complements on Coverings of Punctured Elliptic Curves

<!-- page 2 -->
- §2. Complements on Tempered Coverings
- §3. Chains of  $\Theta$ -Hodge Theaters
- §4. Multiplicative Combinatorial Teichmüller Theory
- §5.  $\Theta$ NF-Hodge Theaters
- §6. Additive Combinatorial Teichmüller Theory

## Introduction

- §I1. Summary of Main Results
- §I2. Gluing Together Models of Conventional Scheme Theory
- §I3. Basepoints and Inter-universality
- §I4. Relation to Complex and  $p$ -adic Teichmüller Theory
- §I5. Other Galois-theoretic Approaches to Diophantine Geometry Acknowledgements

### §I1. Summary of Main Results

The present paper is the first in a series of four papers, the goal of which is to establish an **arithmetic** version of **Teichmüller theory** for **number fields** equipped with an **elliptic curve**, by applying the theory of *semi-graphs of anabelioids*, *Frobenioids*, the *étale theta function*, and *log-shells* developed in [SemiAnbd], [FrdI], [FrdII], [EtTh], and [AbsTopIII] [cf., especially, [EtTh] and [AbsTopIII]]. Unlike many mathematical papers, which are devoted to verifying properties of mathematical objects that are either well-known or easily constructed from well-known mathematical objects, in the present series of papers, most of our efforts will be devoted to **constructing** *new mathematical objects*. It is only in the final portion of the third paper in the series, i.e., [IUTchIII], that we turn to the task of *proving properties of interest* concerning the mathematical objects constructed. In the fourth paper of the series, i.e., [IUTchIV], we show that these properties may be combined with certain elementary computations to obtain *diophantine results* concerning elliptic curves over number fields.

We refer to §0 below for more on the *notations* and *conventions* applied in the present series of papers. The starting point of our constructions is a collection of **initial  $\Theta$ -data** [cf. Definition 3.1]. Roughly speaking, this data consists, essentially, of

- · an **elliptic curve**  $E_F$  over a **number field**  $F$ ,
- · an **algebraic closure**  $\overline{F}$  of  $F$ ,
- · a **prime number**  $l \geq 5$ ,
- · a *collection of* **valuations**  $\mathbb{V}$  of a certain subfield  $K \subseteq \overline{F}$ , and
- · a *collection of* **valuations**  $\mathbb{V}_{\text{mod}}^{\text{bad}}$  of a certain subfield  $F_{\text{mod}} \subseteq F$

that satisfy certain technical conditions — we refer to Definition 3.1 for more details. Here, we write  $F_{\text{mod}} \subseteq F$  for the *field of moduli* of  $E_F$ ,  $K \subseteq \overline{F}$  for the extension field of  $F$  determined by the  *$l$ -torsion points* of  $E_F$ ,  $X_F \subseteq E_F$  for the *once-punctured elliptic curve* obtained by removing the origin from  $E_F$ , and  $X_F \rightarrow C_F$  for the *hyperbolic orbicurve* obtained by forming the stack-theoretic quotient of  $X_F$  by the

<!-- page 3 -->
natural action of  $\{\pm 1\}$ . Then  $F$  is assumed to be *Galois* over  $F_{\text{mod}}$ ,  $\text{Gal}(K/F)$  is assumed to be isomorphic to a subgroup of  $GL_2(\mathbb{F}_l)$  that *contains*  $SL_2(\mathbb{F}_l)$ ,  $E_F$  is assumed to have *stable reduction* at all of the nonarchimedean valuations of  $F$ ,  $C_K \stackrel{\text{def}}{=} C_F \times_F K$  is assumed to be a *K-core* [cf. [CanLift], Remark 2.1.1],  $\underline{\mathbb{V}}$  is assumed to be a collection of valuations of  $K$  such that the natural inclusion  $F_{\text{mod}} \subseteq F \subseteq K$  induces a *bijection*  $\underline{\mathbb{V}} \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$  between  $\underline{\mathbb{V}}$  and the set  $\mathbb{V}_{\text{mod}}$  of all valuations of the number field  $F_{\text{mod}}$ , and

$$\mathbb{V}_{\text{mod}}^{\text{bad}} \subseteq \mathbb{V}_{\text{mod}}$$

is assumed to be some *nonempty set* of nonarchimedean valuations of *odd* residue characteristic over which  $E_F$  has *bad [i.e., multiplicative] reduction* — i.e., roughly speaking, the *subset* of the set of valuations where  $E_F$  has bad multiplicative reduction that will be “*of interest*” to us in the context of the theory of the present series of papers. Then we shall write  $\underline{\mathbb{V}}^{\text{bad}} \stackrel{\text{def}}{=} \mathbb{V}_{\text{mod}}^{\text{bad}} \times_{\mathbb{V}_{\text{mod}}} \underline{\mathbb{V}} \subseteq \underline{\mathbb{V}}$ ,  $\mathbb{V}_{\text{mod}}^{\text{good}} \stackrel{\text{def}}{=} \mathbb{V}_{\text{mod}} \setminus \mathbb{V}_{\text{mod}}^{\text{bad}}$ ,  $\underline{\mathbb{V}}^{\text{good}} \stackrel{\text{def}}{=} \underline{\mathbb{V}} \setminus \mathbb{V}^{\text{bad}}$ . Also, we shall apply the superscripts “non” and “arc” to  $\underline{\mathbb{V}}$ ,  $\mathbb{V}_{\text{mod}}$  to denote the subsets of *nonarchimedean* and *archimedean* valuations, respectively.

This data determines, up to  $K$ -isomorphism [cf. Remark 3.1.3], a **finite étale covering**  $\underline{C}_K \rightarrow C_K$  of degree  $l$  such that the base-changed covering

$$\underline{X}_K \stackrel{\text{def}}{=} \underline{C}_K \times_{C_F} X_F \rightarrow X_K \stackrel{\text{def}}{=} X_F \times_F K$$

arises from a *rank one quotient*  $E_K[l] \twoheadrightarrow Q \ (\cong \mathbb{Z}/l\mathbb{Z})$  of the module  $E_K[l]$  of  $l$ -torsion points of  $E_K(K)$  [where we write  $E_K \stackrel{\text{def}}{=} E_F \times_F K$ ] which, at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , restricts to the quotient arising from *coverings of the dual graph of the special fiber*. Moreover, the above data also determines a **cusp**

$$\underline{\epsilon}$$

of  $\underline{C}_K$  which, at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , corresponds to the *canonical generator*, up to  $\pm 1$ , of  $Q$  [i.e., the generator determined by the unique *loop* of the dual graph of the special fiber]. Furthermore, at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , one obtains a natural finite étale covering of degree  $l$ 

$$\underline{X}_{\underline{v}} \rightarrow \underline{X}_{\underline{v}} \stackrel{\text{def}}{=} \underline{X}_K \times_K K_{\underline{v}} \ (\rightarrow \underline{C}_{\underline{v}} \stackrel{\text{def}}{=} \underline{C}_K \times_K K_{\underline{v}})$$

by extracting  $l$ -th roots of the theta function; at  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ , one obtains a natural finite étale covering of degree  $l$ 

$$\underline{X}_{\overrightarrow{\underline{v}}} \rightarrow \underline{X}_{\underline{v}} \stackrel{\text{def}}{=} \underline{X}_K \times_K K_{\underline{v}} \ (\rightarrow \underline{C}_{\underline{v}} \stackrel{\text{def}}{=} \underline{C}_K \times_K K_{\underline{v}})$$

determined by  $\underline{\epsilon}$ . More details on the structure of the coverings  $\underline{C}_K$ ,  $\underline{X}_K$ ,  $\underline{X}_{\underline{v}}$  [for  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ],  $\underline{X}_{\overrightarrow{\underline{v}}}$  [for  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ ] may be found in [EtTh], §2, as well as in §1 of the present paper.

In this situation, the objects

$$l^* \stackrel{\text{def}}{=} (l-1)/2; \quad l^{\pm} \stackrel{\text{def}}{=} (l+1)/2; \quad \mathbb{F}_l^* \stackrel{\text{def}}{=} \mathbb{F}_l^{\times} / \{\pm 1\}; \quad \mathbb{F}_l^{\times \pm} \stackrel{\text{def}}{=} \mathbb{F}_l \rtimes \{\pm 1\}$$

<!-- page 4 -->
[cf. the discussion at the beginning of §4; Definitions 6.1, 6.4] will play an important role in the discussion to follow. The natural action of the stabilizer in  $\text{Gal}(K/F)$  of the quotient  $E_K[l] \rightarrow Q$  on  $Q$  determines a *natural poly-action* of  $\mathbb{F}_l^*$  on  $\underline{C}_K$ , i.e., a natural isomorphism of  $\mathbb{F}_l^*$  with some *subquotient* of  $\text{Aut}(\underline{C}_K)$  [cf. Example 4.3, (iv)]. The  $\mathbb{F}_l^*$ -**symmetry** constituted by this poly-action of  $\mathbb{F}_l^*$  may be thought of as being essentially **arithmetic** in nature, in the sense that the subquotient of  $\text{Aut}(\underline{C}_K)$  that gives rise to this poly-action of  $\mathbb{F}_l^*$  is induced, via the natural map  $\text{Aut}(\underline{C}_K) \rightarrow \text{Aut}(K)$ , by a subquotient of  $\text{Gal}(K/F) \subseteq \text{Aut}(K)$ . In a similar vein, the natural action of the automorphisms of the scheme  $\underline{X}_K$  on the *cusps* of  $\underline{X}_K$  determines a *natural poly-action* of  $\mathbb{F}_l^{\times \pm}$  on  $\underline{X}_K$ , i.e., a natural isomorphism of  $\mathbb{F}_l^{\times \pm}$  with some *subquotient* of  $\text{Aut}(\underline{X}_K)$  [cf. Definition 6.1, (v)]. The  $\mathbb{F}_l^{\times \pm}$ -**symmetry** constituted by this poly-action of  $\mathbb{F}_l^{\times \pm}$  may be thought of as being essentially **geometric** in nature, in the sense that the subgroup  $\text{Aut}_K(\underline{X}_K) \subseteq \text{Aut}(\underline{X}_K)$  [i.e., of  $K$ -linear automorphisms] maps *isomorphically* onto the subquotient of  $\text{Aut}(\underline{X}_K)$  that gives rise to this poly-action of  $\mathbb{F}_l^{\times \pm}$ . On the other hand, the **global**  $\mathbb{F}_l^*$ -*symmetry* of  $\underline{C}_K$  only extends to a “ $\{1\}$ -symmetry” [i.e., in essence, fails to extend!] of the *local* coverings  $\underline{X}_{\underline{v}}$  [for  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ] and  $\underline{X}_{\overline{v}}$  [for  $\underline{v} \in \mathbb{V}^{\text{good}}$ ], while the **global**  $\mathbb{F}_l^{\times \pm}$ -*symmetry* of  $\underline{X}_K$  only extends to a “ $\{\pm 1\}$ -symmetry” [i.e., in essence, fails to extend!] of the *local* coverings  $\underline{X}_{\underline{v}}$  [for  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ] and  $\underline{X}_{\overline{v}}$  [for  $\underline{v} \in \mathbb{V}^{\text{good}}$ ] — cf. Fig. I1.1 below.

$$\begin{array}{ccc}
& \overset{\{\pm 1\}}{\cup} & \{\underline{X}_{\underline{v}} \text{ or } \underline{X}_{\overline{v}}\}_{\underline{v} \in \mathbb{V}} \\
& \diagup & \diagdown \\
\mathbb{F}_l^{\times \pm} & \underline{X}_K & \underline{C}_K \quad \overset{\mathbb{F}_l^*}{\cup}
\end{array}$$

![Fig. I1.1 (picture of the figure from the PDF)](figures/IUTch-I/p004-fig-I1.1.png)

Fig. I1.1: Symmetries of coverings of  $X_F$ 

We shall write  $\Pi_{\underline{v}}$  for the *tempered fundamental group* of  $\underline{X}_{\underline{v}}$ , when  $\underline{v} \in \mathbb{V}^{\text{bad}}$  [cf. Definition 3.1, (e)]; we shall write  $\Pi_{\overline{v}}$  for the *étale fundamental group* of  $\underline{X}_{\overline{v}}$ , when  $\underline{v} \in \mathbb{V}^{\text{good}}$  [cf. Definition 3.1, (f)]. Also, for  $\underline{v} \in \mathbb{V}^{\text{non}}$ , we shall write  $\Pi_{\underline{v}} \rightarrow G_{\underline{v}}$  for the quotient determined by the *absolute Galois group* of the base field  $K_{\underline{v}}$ . Often, in the present series of papers, we shall consider various types of collections of data — which we shall refer to as “**prime-strips**” — indexed by  $\underline{v} \in \mathbb{V} \ (\xrightarrow{\sim} \mathbb{V}^{\text{mod}})$  that are isomorphic to certain data that arise naturally from  $\underline{X}_{\underline{v}}$  [when  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ] or  $\underline{X}_{\overline{v}}$  [when  $\underline{v} \in \mathbb{V}^{\text{good}}$ ]. The main types of prime-strips that will be considered in the present series of papers are summarized in Fig. I1.2 below.

Perhaps the most basic kind of prime-strip is a  **$\mathcal{D}$ -prime-strip**. When  $\underline{v} \in \mathbb{V}^{\text{non}}$ , the portion of a  **$\mathcal{D}$ -prime-strip** labeled by  $\underline{v}$  is given by a category equivalent to [the full subcategory determined by the connected objects of] the category of *tempered coverings* of  $\underline{X}_{\underline{v}}$  [when  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ] or *finite étale coverings* of  $\underline{X}_{\overline{v}}$  [when  $\underline{v} \in \mathbb{V}^{\text{good}}$ ]. When  $\underline{v} \in \mathbb{V}^{\text{arc}}$ , an analogous definition may be obtained by applying the theory of *Aut-holomorphic orbispaces* developed in [AbsTopIII], §2. One variant of the notion of a  **$\mathcal{D}$ -prime-strip** is the notion of a  **$\mathcal{D}^\perp$ -prime-strip**. When  $\underline{v} \in \mathbb{V}^{\text{non}}$ , the portion of a  **$\mathcal{D}^\perp$ -prime-strip** labeled by  $\underline{v}$  is given by a category equivalent to [the full subcategory determined by the connected objects of] the Galois category

<!-- page 5 -->
associated to  $G_{\underline{v}}$ ; when  $\underline{v} \in \mathbb{V}^{\text{arc}}$ , an analogous definition may be given. In some sense,  $\mathcal{D}$ -prime-strips may be thought of as abstractions of the “**local arithmetic holomorphic structure**” of [copies of]  $F_{\text{mod}}$  [which we regard as equipped with the once-punctured elliptic curve  $X_F$ ] — cf. the discussion of [AbsTopIII], §I3. On the other hand,  $\mathcal{D}^+$ -prime-strips may be thought of as “**mono-analyticizations**” [i.e., roughly speaking, the arithmetic version of the underlying real analytic structure associated to a holomorphic structure] of  $\mathcal{D}$ -prime-strips — cf. the discussion of [AbsTopIII], §I3. Throughout the present series of papers, we shall use the notation

 $\vdash$ 

to denote *mono-analytic* structures.

Next, we recall the notion of a *Frobenioid* over a *base category* [cf. [FrdI] for more details]. Roughly speaking, a **Frobenioid** [typically denoted “ $\mathcal{F}$ ”] may be thought of as a category-theoretic abstraction of the notion of a category of line bundles or monoids of divisors over a **base category** [typically denoted “ $\mathcal{D}$ ”] of topological localizations [i.e., in the spirit of a “*topos*”] such as a *Galois category*. In addition to  $\mathcal{D}$ - and  $\mathcal{D}^+$ -prime-strips, we shall also consider various types of prime-strips that arise from considering various natural Frobenioids — i.e., more concretely, various natural *monoids equipped with a Galois action* — at  $\underline{v} \in \mathbb{V}$ . Perhaps the most basic type of prime-strip arising from such a natural monoid is an  **$\mathcal{F}$ -prime-strip**. Suppose, for simplicity, that  $\underline{v} \in \mathbb{V}^{\text{bad}}$ . Then  $\underline{v}$  and  $\bar{F}$  determine, up to conjugacy, an *algebraic closure*  $\bar{F}_{\underline{v}}$  of  $K_{\underline{v}}$ . Write

- •  $\mathcal{O}_{\bar{F}_{\underline{v}}}$  for the ring of integers of  $\bar{F}_{\underline{v}}$ ;
- •  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\triangleright} \subseteq \mathcal{O}_{\bar{F}_{\underline{v}}}$  for the multiplicative monoid of nonzero integers;
- •  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\times} \subseteq \mathcal{O}_{\bar{F}_{\underline{v}}}$  for the multiplicative monoid of units;
- •  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\mu} \subseteq \mathcal{O}_{\bar{F}_{\underline{v}}}$  for the multiplicative monoid of roots of unity;
- •  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\mu 2l} \subseteq \mathcal{O}_{\bar{F}_{\underline{v}}}$  for the multiplicative monoid of  $2l$ -th roots of unity;
- •  $\underline{q}_{\underline{v}} \in \mathcal{O}_{\bar{F}_{\underline{v}}}$  for a  $2l$ -th root of the  $q$ -parameter of  $E_F$  at  $\underline{v}$ .

Thus,  $\mathcal{O}_{\bar{F}_{\underline{v}}}$ ,  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\triangleright}$ ,  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\times}$ ,  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\mu}$ , and  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\mu 2l}$  are equipped with *natural  $G_{\underline{v}}$ -actions*. The portion of an  $\mathcal{F}$ -prime-strip labeled by  $\underline{v}$  is given by data isomorphic to the monoid  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\triangleright}$ , equipped with its natural  $\Pi_{\underline{v}} (\rightarrow G_{\underline{v}})$ -action [cf. Fig. I1.2]. There are various *mono-analytic* versions of the notion of an  $\mathcal{F}$ -prime-strip; perhaps the most basic is the notion of an  **$\mathcal{F}^+$ -prime-strip**. The portion of an  $\mathcal{F}^+$ -prime-strip labeled by  $\underline{v}$  is given by data isomorphic to the monoid  $\mathcal{O}_{\bar{F}_{\underline{v}}}^{\times} \times \underline{q}_{\underline{v}}^{\mathbb{N}}$ , equipped with its natural  $G_{\underline{v}}$ -action [cf. Fig. I1.2]. Often we shall regard these various mono-analytic versions of an  $\mathcal{F}$ -prime-strip as being equipped with an additional **global realified Frobenioid**, which, at a concrete level, corresponds, essentially, to considering various *arithmetic degrees*  $\in \mathbb{R}$  at  $\underline{v} \in \mathbb{V} \ (\xrightarrow{\sim} \mathbb{V}_{\text{mod}})$  that are related to one another by means of the *product formula*. Throughout the present series of papers, we shall use the notation

<!-- page 6 -->
to denote such prime-strips.

| <u>Type of prime-strip</u>                         | <u>Model at <math>v \in \mathbb{V}^{\text{bad}}</math></u>                                                                                                                                  | <u>Reference</u> |
|----------------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|------------------|
| $\mathcal{D}$                                      | $\Pi_{\underline{v}}$                                                                                                                                                                       | I, 4.1, (i)      |
| $\mathcal{D}^\perp$                                | $G_{\underline{v}}$                                                                                                                                                                         | I, 4.1, (iii)    |
| $\mathcal{F}$                                      | $\Pi_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\nabla}$                                                                                                             | I, 5.2, (i)      |
| $\mathcal{F}^\perp$                                | $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\times} \times \underline{q}_{\underline{v}}^{\mathbb{N}}$                                                             | I, 5.2, (ii)     |
| $\mathcal{F}^\perp \times$                         | $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\times}$                                                                                                               | II, 4.9, (vii)   |
| $\mathcal{F}^\perp \times \mu$                     | $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\times \mu} \stackrel{\text{def}}{=} \mathcal{O}_{F_{\underline{v}}}^{\times} / \mathcal{O}_{F_{\underline{v}}}^{\mu}$ | II, 4.9, (vii)   |
| $\mathcal{F}^\perp \blacktriangleright \times \mu$ | $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\times \mu} \times \underline{q}_{\underline{v}}^{\mathbb{N}}$                                                         | II, 4.9, (vii)   |
| $\mathcal{F}^\perp \blacktriangleright$            | $G_{\underline{v}} \curvearrowright \underline{q}_{\underline{v}}^{\mathbb{N}}$                                                                                                             | III, 2.4, (ii)   |
| $\mathcal{F}^\perp \perp$                          | $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\mu_{2l}} \times \underline{q}_{\underline{v}}^{\mathbb{N}}$                                                           | III, 2.4, (ii)   |

$$\mathcal{F}^{\|\dots\} = \mathcal{F}^{\perp\dots} + \left\{ \text{global realified Frobenioid associated to } F_{\text{mod}} \right\}$$

![Fig. I1.2 (picture of the figure from the PDF)](figures/IUTch-I/p006-fig-I1.2.png)

Fig. I1.2: Types of prime-strips

In some sense, the main goal of the present paper may be thought of as the *construction of  $\Theta^{\pm \text{ell}}$*  **NF-Hodge theaters** [cf. Definition 6.13, (i)]

$${}^\dagger \mathcal{H} \mathcal{T} \Theta^{\pm \text{ell}} \text{NF}$$

— which may be thought of as “*miniature models of conventional scheme theory*” — given, roughly speaking, by **systems of Frobenioids**. To any such

<!-- page 7 -->
 $\Theta^{\pm \text{ell}} \text{NF-Hodge theater} {}^\dagger \mathcal{HT}^{\Theta^{\pm \text{ell}} \text{NF}}$ , one may associate a  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  [cf. Definition 6.13, (ii)]

$${}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF}}$$

— i.e., the associated **system of base categories**.

One may think of a  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater} {}^\dagger \mathcal{HT}^{\Theta^{\pm \text{ell}} \text{NF}}$  as the result of **gluing together** a  $\Theta^{\pm \text{ell}} \text{-Hodge theater} {}^\dagger \mathcal{HT}^{\Theta^{\pm \text{ell}} \text{NF}}$  to a  $\Theta \text{NF-Hodge theater} {}^\dagger \mathcal{HT}^{\Theta \text{NF}}$  [cf. Remark 6.12.2, (ii)]. In a similar vein, one may think of a  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF}}$  as the result of gluing together a  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF}}$  to a  $\mathcal{D}-\Theta \text{NF-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta \text{NF}}$ . A  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF}}$  may be thought of as a **bookkeeping device** that allows one to keep track of the action of the  $\mathbb{F}_l^{\times \pm} \text{-symmetry}$  on the **labels**

$$(-l^* < \dots < -1 < 0 < 1 < \dots < l^*)$$

— which we think of as elements  $\in \mathbb{F}_l$  — in the context of the [orbi]curves  $\underline{X}_K$ ,  $\underline{X}_{\underline{v}}$  [for  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ], and  $\underline{X}_{\overrightarrow{\underline{v}}}$  [for  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ ]. The  $\mathbb{F}_l^{\times \pm} \text{-symmetry}$  is represented in a  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF}}$  by a category equivalent to [the full subcategory determined by the connected objects of] the Galois category of finite étale coverings of  $\underline{X}_K$ . On the other hand, each of the *labels* referred to above is represented in a  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta^{\pm \text{ell}} \text{NF}}$  by a  **$\mathcal{D} \text{-prime-strip}$** . In a similar vein, a  $\mathcal{D}-\Theta \text{NF-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta \text{NF}}$  may be thought of as a bookkeeping device that allows one to keep track of the action of the  $\mathbb{F}_l^* \text{-symmetry}$  on the **labels**

$$(1 < \dots < l^*)$$

— which we think of as elements  $\in \mathbb{F}_l^*$  — in the context of the orbicurves  $\underline{C}_K$ ,  $\underline{X}_{\underline{v}}$  [for  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ], and  $\underline{X}_{\overrightarrow{\underline{v}}}$  [for  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ ]. The  $\mathbb{F}_l^* \text{-symmetry}$  is represented in a  $\mathcal{D}-\Theta \text{NF-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta \text{NF}}$  by a category equivalent to [the full subcategory determined by the connected objects of] the Galois category of finite étale coverings of  $\underline{C}_K$ . On the other hand, each of the *labels* referred to above is represented in a  $\mathcal{D}-\Theta \text{NF-Hodge theater} {}^\dagger \mathcal{HT}^{\mathcal{D}-\Theta \text{NF}}$  by a  **$\mathcal{D} \text{-prime-strip}$** . The *combinatorial structure* of  $\mathcal{D}-\Theta \text{NF-}$  and  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{-Hodge theaters}$  summarized above [cf. also Fig. II.3 below] is one of the *main topics* of the present paper and is discussed in detail in §4 and §6. The left-hand portion of Fig. II.3 corresponds to the  $\mathcal{D}-\Theta^{\pm \text{ell}} \text{-Hodge theater}$ ; the right-hand portion of Fig. II.3 corresponds to the  $\mathcal{D}-\Theta \text{NF-Hodge theater}$ ; these left-hand and right-hand portions are glued together by *identifying  $\mathcal{D} \text{-prime-strips}$*  in such a way that the labels  $0 \neq \pm t \in \mathbb{F}_l$  on the left are identified with the corresponding label  $j \in \mathbb{F}_l^*$  on the right [cf. Proposition 6.7; Remark 6.12.2; Fig. 6.5].

In this context, we remark that many of the constructions of [AbsTopIII] were intended as **prototypes** for constructions of the present series of papers. For instance, the *global theory* of [AbsTopIII], §5, was intended as a sort of simplified prototype for the  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$  of the present paper, i.e., *except with the various label bookkeeping devices deleted*. The various *panalocal* objects of [AbsTopIII], §5, were intended as prototypes for the various types of *prime-strips* that

<!-- page 8 -->
appear in the present series of papers. Perhaps most importantly, the theory of the *log-Frobenius functor* and *log-shells* developed in [AbsTopIII], §3, §4, §5, was intended as a prototype for the theory of the **log**-link that is developed in [IUTchIII]. In particular, although most of the main **ideas** and **techniques** of [AbsTopIII], §3, §4, §5, will play an important role in the present series of papers, many of the constructions performed in [AbsTopIII], §3, §4, §5, will **not** be applied in a **direct**, **literal** sense in the present series of papers.

The  $\mathbb{F}_l^{\times\pm}$ -symmetry has the advantage that, being *geometric* in nature, it allows one to *permute* various copies of “ $G_{\underline{v}}$ ” [where  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ] associated to distinct *labels*  $\in \mathbb{F}_l$  without inducing *conjugacy indeterminacies*. This phenomenon, which we shall refer to as **conjugate synchronization**, will play a key role in the **Kummer theory** surrounding the *Hodge-Arakelov-theoretic evaluation of the theta function at  $l$ -torsion points* that is developed in [IUTchII]— cf. the discussion of Remark 6.12.6; [IUTchII], Remark 3.5.2, (ii), (iii); [IUTchII], Remark 4.5.3, (i). By contrast, the  $\mathbb{F}_l^*$ -symmetry is more suited to situations in which one must *descend* from  $K$  to  $F_{\text{mod}}$ . In the present series of papers, the most important such situation involves the **Kummer theory** surrounding the **reconstruction** of the **number field**  $F_{\text{mod}}$  from the étale fundamental group of  $\underline{C}_K$  — cf. the discussion of Remark 6.12.6; [IUTchII], Remark 4.7.6. This reconstruction will be discussed in Example 5.1 of the present paper. Here, we note that such situations necessarily induce *global Galois permutations* of the various copies of “ $G_{\underline{v}}$ ” [where  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ] associated to distinct *labels*  $\in \mathbb{F}_l^*$  that are *only well-defined up to conjugacy indeterminacies*. In particular, the  $\mathbb{F}_l^*$ -symmetry is ill-suited to situations, such as those that appear in the theory of *Hodge-Arakelov-theoretic evaluation* that is developed in [IUTchII], that require one to establish *conjugate synchronization*.

$$\begin{array}{ccc}
\{\hat{\pm 1}\} & \begin{pmatrix} -l^* < \dots < -1 < 0 \\ < 1 < \dots < l^* \end{pmatrix} & \Rightarrow \quad \begin{bmatrix} 1 < \dots \\ < l^* \end{bmatrix} & \Leftarrow \quad \begin{pmatrix} 1 < \dots \\ < l^* \end{pmatrix} \\
\downarrow & & \downarrow \\
\pm & \rightarrow & \pm \\
\uparrow & \hat{\mathbb{F}_l^{\times\pm}} & \downarrow \\
\pm & \leftarrow & \pm
\end{array} \quad
\begin{array}{ccc}
* & \rightarrow & * \\
\uparrow & \hat{\mathbb{F}_l^*} & \downarrow \\
* & \leftarrow & *
\end{array}$$

![Fig. I1.3 (picture of the figure from the PDF)](figures/IUTch-I/p008-fig-I1.3.png)

Fig. I1.3: The combinatorial structure of a  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  [cf. Figs. 4.4, 4.7, 6.1, 6.3, 6.5 for more details]

Ultimately, when, in [IUTchIV], we consider *diophantine applications* of the theory developed in the present series of papers, we will take the prime number  $l$  to be “*large*”, i.e., roughly of the order of the *square root of the height* of the elliptic curve  $E_F$  [cf. [IUTchIV], Corollary 2.2, (ii), (C1)]. When  $l$  is regarded as large, the arithmetic of the finite field  $\mathbb{F}_l$  “tends to approximate” the arithmetic of the ring of rational integers  $\mathbb{Z}$ . That is to say, the decomposition that occurs in a  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  into the “*additive*” [i.e.,  $\mathbb{F}_l^{\times\pm}$ -] and “*multiplicative*” [i.e.,  $\mathbb{F}_l^*$ -] symmetries of the *ring*  $\mathbb{F}_l$  may be regarded as a sort of rough, approximate approach to the issue of “**disentangling**” the **multiplicative** and **additive** structures, i.e., “dismantling” the “**two underlying combinatorial dimensions**” [cf.

<!-- page 9 -->
the discussion of [AbsTopIII], §I3], of the **ring**  $\mathbb{Z}$  — cf. the discussion of Remarks 6.12.3, 6.12.6.

Alternatively, this decomposition into additive and multiplicative symmetries in the theory of  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  may be compared to groups of **additive** and **multiplicative symmetries** of the **upper half-plane** [cf. Fig. II.4 below]. Here, the “**cuspidal**” geometry expressed by the additive symmetries of the upper half-plane admits a natural “associated coordinate”, namely, the classical  **$q$ -parameter**, which is reminiscent of the way in which the  $\mathbb{F}_l^{\times\pm}$ -symmetry is well-adapted to the **Kummer theory** surrounding the *Hodge-Arakelov-theoretic evaluation of the theta function at  $l$ -torsion points* [cf. the above discussion]. By contrast, the “**toral**”, or “**nodal**” [cf. the classical theory of the structure of *Hecke correspondences* modulo  $p$ ], geometry expressed by the multiplicative symmetries of the upper half-plane admits a natural “associated coordinate”, namely, the classical biholomorphic isomorphism of the upper half-plane with the **unit disc**, which is reminiscent of the way in which the  $\mathbb{F}_l^*$ -symmetry is well-adapted to the **Kummer theory** surrounding the **number field**  $F_{\text{mod}}$  [cf. the above discussion]. For more details, we refer to the discussion of Remark 6.12.3, (iii).

From the point of view of the *scheme-theoretic* Hodge-Arakelov theory developed in [HASurI], [HASurII], the theory of the *combinatorial structure* of a  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  — and, indeed, the theory of the present series of papers! — may be regarded as a sort of

**solution** to the problem of constructing “**global multiplicative subspaces**” and “**global canonical generators**” [cf. the *quotient* “ $Q$ ” and the *cusp* “ $\epsilon$ ” that appear in the above discussion!]

— the *nonexistence* of which in a “naive, scheme-theoretic sense” constitutes the *main obstruction* to applying the theory of [HASurI], [HASurII] to diophantine geometry [cf. the discussion of Remark 4.3.1]. Indeed, **prime-strips** may be thought of as “**local analytic sections**” of the natural morphism  $\text{Spec}(K) \rightarrow \text{Spec}(F_{\text{mod}})$ . Thus, it is precisely by working with such “local analytic sections” — i.e., more concretely, by working with the collection of valuations  $\underline{\mathbb{V}}$ , as opposed to the set of *all* valuations of  $K$  — that one can, in some sense, “*simulate*” the notions of a “*global multiplicative subspace*” or a “*global canonical generator*”. On the other hand, such “simulated global objects” may only be achieved at the cost of

“**dismantling**”, or performing “**surgery**” on, the **global prime structure** of the number fields involved [cf. the discussion of Remark 4.3.1]

— a quite *drastic* operation, which has the effect of precipitating *numerous technical difficulties*, whose resolution, via the theory of *semi-graphs of anabelioids*, *Frobenioids*, the *étale theta function*, and *log-shells* developed in [SemiAnbd], [FrdI], [FrdII], [EtTh], and [AbsTopIII], constitutes the bulk of the theory of the present series of papers! From the point of view of “performing surgery on the global prime structure of a number field”, the **labels**  $\in \mathbb{F}_l^*$  that appear in the “**arithmetic**”  $\mathbb{F}_l^*$ -symmetry may be thought of as a sort of “**miniature finite approximation**” of this global prime structure, in the spirit of the idea of “*Hodge theory at finite resolution*” discussed in [HASurI], §1.3.4. On the other hand, the **labels**  $\in \mathbb{F}_l$  that appear in the “**geometric**”  $\mathbb{F}_l^{\times\pm}$ -symmetry may be thought of as a sort

<!-- page 10 -->
of “**miniature finite approximation**” of the natural tempered  $\mathbb{Z}$ -coverings [i.e., tempered coverings with Galois group  $\mathbb{Z}$ ] of the Tate curves determined by  $E_F$  at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , again in the spirit of the idea of “Hodge theory at finite resolution” discussed in [HASurI], §1.3.4.

|                                                                     | <i>Classical<br/>upper half-plane</i>                                                                                                                                                                                                        | $\Theta^{\pm \text{ell}} NF\text{-Hodge theatersin inter-universalTeichmüller theory}$                                                                   |
|---------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------|
| <b>Additive<br/>symmetry</b>                                        | $z \mapsto z + a,$<br>$z \mapsto -\bar{z} + a \quad (a \in \mathbb{R})$                                                                                                                                                                      | $\mathbb{F}_l^{\times \pm}\text{-}$<br><b>symmetry</b>                                                                                                   |
| “ <b>Functions</b> ” assoc’d<br>to add. symm.                       | $q \stackrel{\text{def}}{=} e^{2\pi i z}$                                                                                                                                                                                                    | <b>theta fn.</b> evaluated at<br><b><math>l</math>-tors.</b> [cf. I, 6.12.6, (ii)]                                                                       |
| <b>Basepoint</b> assoc’d<br>to add. symm.                           | <i>single cusp</i><br>at infinity                                                                                                                                                                                                            | $\underline{\mathbb{V}}^{\pm}$<br>[cf. I, 6.1, (v)]                                                                                                      |
| <b>Combinatorial<br/>prototype</b> assoc’d<br>to add. symm.         | <b>cusp</b>                                                                                                                                                                                                                                  | <b>cusp</b>                                                                                                                                              |
| <b>Multiplicative<br/>symmetry</b>                                  | $z \mapsto \frac{z \cdot \cos(t) - \sin(t)}{z \cdot \sin(t) + \cos(t)},$<br>$z \mapsto \frac{\bar{z} \cdot \cos(t) + \sin(t)}{\bar{z} \cdot \sin(t) - \cos(t)} \quad (t \in \mathbb{R})$                                                     | $\mathbb{F}_l^*\text{-}$<br><b>symmetry</b>                                                                                                              |
| “ <b>Functions</b> ”<br>assoc’d to<br><i>mult. symm.</i>            | $w \stackrel{\text{def}}{=} \frac{z-i}{z+i}$                                                                                                                                                                                                 | elements of the<br><b>number field</b> $F_{\text{mod}}$<br>[cf. I, 6.12.6, (iii)]                                                                        |
| <b>Basepoints</b> assoc’d<br>to <i>mult. symm.</i>                  | $\left( \begin{matrix} \cos(t) & -\sin(t) \\ \sin(t) & \cos(t) \end{matrix} \right), \left( \begin{matrix} \cos(t) & \sin(t) \\ \sin(t) & -\cos(t) \end{matrix} \right)$<br>$\curvearrowright \{ \text{entire boundary of } \mathfrak{H} \}$ | $\mathbb{F}_l^* \curvearrowright \underline{\mathbb{V}}^{\text{Bor}} = \mathbb{F}_l^* \cdot \underline{\mathbb{V}}^{\pm \text{un}}$<br>[cf. I, 4.3, (i)] |
| <b>Combinatorial<br/>prototype</b> assoc’d<br>to <i>mult. symm.</i> | <b>nodes</b> of mod $p$<br>Hecke correspondence<br>[cf. II, 4.11.4, (iii), (c)]                                                                                                                                                              | <b>nodes</b> of mod $p$<br>Hecke correspondence<br>[cf. II, 4.11.4, (iii), (c)]                                                                          |

![Fig. I1.4 (picture of the figure from the PDF)](figures/IUTch-I/p010-fig-I1.4.png)

Fig. I1.4: Comparison of  $\mathbb{F}_l^{\times \pm}$ ,  $\mathbb{F}_l^*$ -symmetries  
with the geometry of the upper half-plane

<!-- page 11 -->
As discussed above in our explanation of the models at  $\underline{v} \in \mathbb{V}^{\text{bad}}$  for  $\mathcal{F}^{\perp}$ -prime-strips, by considering the  $2l$ -th roots of the  **$q$ -parameters** of the elliptic curve  $E_F$  at  $\underline{v} \in \mathbb{V}^{\text{bad}}$ , and, roughly speaking, extending to  $\underline{v} \in \mathbb{V}^{\text{good}}$  in such a way as to satisfy the *product formula*, one may construct a natural  **$\mathcal{F}^{\perp}$ -prime-strip** “ $\mathfrak{F}_{\text{mod}}^{\perp}$ ” [cf. Example 3.5, (ii); Definition 5.2, (iv)]. This construction admits an *abstract, algorithmic formulation* that allows one to apply it to the underlying “ $\Theta$ -Hodge theater” of an arbitrary  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater} {}^{\dagger} \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  so as to obtain an  $\mathcal{F}^{\perp}$ -prime-strip

$${}^{\dagger} \mathfrak{F}_{\text{mod}}^{\perp}$$

[cf. Definitions 3.6, (c); 5.2, (iv)]. On the other hand, by *formally replacing* the  $2l$ -th roots of the  $q$ -parameters that appear in this construction by the *reciprocal of the  $l$ -th root of the Frobenioid-theoretic* **theta function**, which we shall denote “ $\underline{\Theta}_{\underline{v}}$ ” [for  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ], studied in [EtTh] [cf. also Example 3.2, (ii), of the present paper], one obtains an *abstract, algorithmic formulation* for the construction of an  $\mathcal{F}^{\perp}$ -prime-strip

$${}^{\dagger} \mathfrak{F}_{\text{tht}}^{\perp}$$

[cf. Definitions 3.6, (c); 5.2, (iv)] from [the underlying  $\Theta$ -Hodge theater of] the  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater} {}^{\dagger} \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$ .

Now let  ${}^{\dagger} \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  be *another*  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  [relative to the given initial  $\Theta$ -data]. Then we shall refer to the “full poly-isomorphism” of [i.e., the collection of all isomorphisms between]  $\mathcal{F}^{\perp}$ -prime-strips

$${}^{\dagger} \mathfrak{F}_{\text{tht}}^{\perp} \xrightarrow{\sim} {}^{\dagger} \mathfrak{F}_{\text{mod}}^{\perp}$$

as the  **$\Theta$ -link** from [the underlying  $\Theta$ -Hodge theater of]  ${}^{\dagger} \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  to [the underlying  $\Theta$ -Hodge theater of]  ${}^{\dagger} \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  [cf. Corollary 3.7, (i); Definition 5.2, (iv)]. One fundamental property of the  $\Theta$ -link is the property that it induces a collection of isomorphisms [in fact, the full poly-isomorphism] between the  $\mathcal{F}^{\perp \times}$ -prime-strips

$${}^{\dagger} \mathfrak{F}_{\text{mod}}^{\perp \times} \xrightarrow{\sim} {}^{\dagger} \mathfrak{F}_{\text{mod}}^{\perp \times}$$

associated to  ${}^{\dagger} \mathfrak{F}_{\text{mod}}^{\perp}$  and  ${}^{\dagger} \mathfrak{F}_{\text{mod}}^{\perp}$  [cf. Corollary 3.7, (ii), (iii); [IUTchII], Definition 4.9, (vii)].

Now let  $\{{}^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}\}_{n \in \mathbb{Z}}$  be a *collection of distinct*  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$  [relative to the given initial  $\Theta$ -data] indexed by the integers. Thus, by applying the constructions just discussed, we obtain an **infinite chain**

$$\dots \xrightarrow{\Theta} (n-1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta} {}^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta} (n+1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta} \dots$$

of  **$\Theta$ -linked  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$**  [cf. Corollary 3.8], which will be referred to as the **Frobenius-picture** [associated to the  $\Theta$ -link]. One fundamental property of this Frobenius-picture is the property that it *fails to admit* **permutation automorphisms** that switch adjacent indices  $n$ ,  $n + 1$ , but leave the remaining indices  $\in \mathbb{Z}$  fixed [cf. Corollary 3.8]. Roughly speaking, the  $\Theta$ -link  ${}^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}} \xrightarrow{\Theta} (n+1) \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  may be thought of as a *formal correspondence*

$${}^n \underline{\Theta}_{\underline{v}} \mapsto (n+1) \underline{q}_{\underline{v}}$$

<!-- page 12 -->
[cf. Remark 3.8.1, (i)], which is depicted in Fig. I1.5 below.

In fact, the  $\Theta$ -link discussed in the present paper is only a **simplified version** of the “ $\Theta$ -link” that will ultimately play a central role in the present series of papers. The construction of the version of the  $\Theta$ -link that we shall ultimately be interested in is quite *technically involved* and, indeed, occupies the greater part of the theory to be developed in [IUTchII], [IUTchIII]. On the other hand, the simplified version discussed in the present paper is of interest in that it allows one to give a relatively straightforward introduction to many of the important **qualitative properties** of the  $\Theta$ -link — such as the *Frobenius-picture* discussed above and the *étale-picture* to be discussed below — that will continue to be of *central importance* in the case of the versions of the  $\Theta$ -link that will be developed in [IUTchII], [IUTchIII].

![Fig. I1.5 (picture of the figure from the PDF)](figures/IUTch-I/p012-fig-I1.5.png)

Fig. I1.5: Frobenius-picture associated to the  $\Theta$ -link

Now let us return to our discussion of the *Frobenius-picture* associated to the  $\Theta$ -link. The  $\mathcal{D}^+$ -prime-strip associated to the  $\mathcal{F}^+\times$ -prime-strip  ${}^1\mathfrak{F}_{\text{mod}}^\times$  may, in fact, be naturally identified with the  $\mathcal{D}^+$ -prime-strip  ${}^1\mathfrak{D}_>$  associated to a certain  $\mathcal{F}$ -prime-strip  ${}^1\mathfrak{F}_>$  [cf. the discussion preceding Example 5.4] that arises from the  $\Theta$ -Hodge theater underlying the  $\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theater  ${}^1\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$ . The  $\mathcal{D}$ -prime-strip  ${}^1\mathfrak{D}_>$  associated to the  $\mathcal{F}$ -prime-strip  ${}^1\mathfrak{F}_>$  is precisely the  $\mathcal{D}$ -prime-strip depicted as “ $[1 < \dots < l^*]$ ” in Fig. I1.3. Thus, the Frobenius-picture discussed above induces an infinite chain of full poly-isomorphisms

$$\dots \xrightarrow{\sim} ({}^{n-1})\mathfrak{D}_> \xrightarrow{\sim} {}^n\mathfrak{D}_> \xrightarrow{\sim} ({}^{n+1})\mathfrak{D}_> \xrightarrow{\sim} \dots$$

of  $\mathcal{D}^+$ -prime-strips. That is to say, when regarded up to isomorphism, the  $\mathcal{D}^+$ -prime-strip “ $(-)\mathfrak{D}_>$ ” may be regarded as an **invariant** — i.e., a “**mono-analytic core**” — of the various  $\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theaters that occur in the Frobenius-picture [cf. Corollaries 4.12, (ii); 6.10, (ii)]. Unlike the case with the Frobenius-picture, the *relationships* of the various  $\mathcal{D}$ - $\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theaters  ${}^n\mathcal{H}\mathcal{T}^{\mathcal{D} - \Theta^{\pm\text{ell}}\text{NF}}$  to this mono-analytic core — relationships that are depicted by *spokes* in Fig. I1.6 below — are compatible with **arbitrary permutation symmetries** among the spokes [i.e., among the labels  $n \in \mathbb{Z}$  of the  $\mathcal{D}$ - $\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theaters] — cf. Corollaries 4.12, (iii); 6.10, (iii), (iv). The diagram depicted in Fig. I1.6 below will be referred to as the **étale-picture**.

Thus, the étale-picture may, in some sense, be regarded as a collection of **canonical splittings** of the Frobenius-picture. The existence of such splittings suggests that

<!-- page 13 -->
by applying various results from **absolute anabelian geometry** to the various tempered and étale fundamental groups that constitute each  $\mathcal{D}-\Theta^{\pm \text{ell}}\text{NF-Hodge theater in the étale-picture, one may obtain **algorithmic descriptions** of — i.e., roughly speaking, one may take a “**glimpse**” inside — the **conventional scheme theory** of one  $\Theta^{\pm \text{ell}}\text{NF-Hodge theater } {}^m\mathcal{HT}^{\Theta^{\pm \text{ell}}\text{NF}}$  in terms of the conventional scheme theory associated to another  $\Theta^{\pm \text{ell}}\text{NF-Hodge theater } {}^n\mathcal{HT}^{\Theta^{\pm \text{ell}}\text{NF}}$  [i.e., where  $n \neq m$ ].$ 

Indeed, this point of view constitutes one of the *main themes* of the theory developed in the present series of papers and will be of particular importance in our treatment in [IUTchIII] of the main results of the theory.

![Fig. I1.6 (picture of the figure from the PDF)](figures/IUTch-I/p013-fig-I1.6.png)

Fig. I1.6: Étale-picture of  $\mathcal{D}-\Theta^{\pm \text{ell}}\text{NF-Hodge theaters}$ 

Before proceeding, we recall the “heuristic” notions of **Frobenius-like** — i.e., “*order-conscious*” — and **étale-like** — i.e., “*indifferent to order*” — *mathematical structures* discussed in [FrdI], §I4. These notions will play a *key role* in the theory developed in the present series of papers. In particular, the terms “Frobenius-picture” and “étale-picture” introduced above are motivated by these notions.

The *main result* of the present paper may be summarized as follows.

**Theorem A.** ( $\mathbb{F}_l^{\times \pm} / \mathbb{F}_l^*$ -Symmetries,  $\Theta$ -Links, and Frobenius-/Étale-Pictures Associated to  $\Theta^{\pm \text{ell}}\text{NF-Hodge Theaters}$ ) Fix a collection of initial  $\Theta$ -data [cf. Definition 3.1], which determines, in particular, data  $(E_F, \bar{F}, l, \mathbb{V})$  as in the above discussion. Then one may construct a  $\Theta^{\pm \text{ell}}\text{NF-Hodge theater}$  [cf. Definition 6.13, (i)]

$${}^\dagger\mathcal{HT}^{\Theta^{\pm \text{ell}}\text{NF}}$$

— in essence, a system of Frobenioids — associated to this initial  $\Theta$ -data, as well as an associated  $\mathcal{D}-\Theta^{\pm \text{ell}}\text{NF-Hodge theater} {}^\dagger\mathcal{HT}^{\mathcal{D}-\Theta^{\pm \text{ell}}\text{NF}}$  [cf. Definition 6.13, (ii)]

<!-- page 14 -->
— in essence, the system of base categories associated to the system of Frobenioids  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$ .

(i) ( $\mathbb{F}_l^{\times\pm}$ - and  $\mathbb{F}_l^*$ -Symmetries) The  $\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$  may be obtained as the result of **gluing** together a  $\Theta^{\pm\text{ell}}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}}$  to a  $\Theta\text{NF}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta\text{NF}}$  [cf. Remark 6.12.2, (ii)]; a similar statement holds for the  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{NF}}$ . The **global portion** of a  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta^{\pm\text{ell}}}$  consists of a category equivalent to [the full subcategory determined by the connected objects of] the Galois category of finite étale coverings of the [orbi]curve  $\underline{X}_K$ . This global portion is equipped with an  $\mathbb{F}_l^{\times\pm}$ -symmetry, i.e., a poly-action by  $\mathbb{F}_l^{\times\pm}$  on the labels

$$(-l^* < \dots < -1 < 0 < 1 < \dots < l^*)$$

— which we think of as elements  $\in \mathbb{F}_l$  — each of which is represented in the  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta^{\pm\text{ell}}}$  by a  **$\mathcal{D}$ -prime-strip** [cf. Fig. I1.3]. The **global portion** of a  $\mathcal{D}\text{-}\Theta\text{NF}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$  consists of a category equivalent to [the full subcategory determined by the connected objects of] the Galois category of finite étale coverings of the orbicurve  $\underline{C}_K$ . This global portion is equipped with an  $\mathbb{F}_l^*$ -symmetry, i.e., a poly-action by  $\mathbb{F}_l^*$  on the labels

$$(1 < \dots < l^*)$$

— which we think of as elements  $\in \mathbb{F}_l^*$  — each of which is represented in the  $\mathcal{D}\text{-}\Theta\text{NF}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$  by a  **$\mathcal{D}$ -prime-strip** [cf. Fig. I1.3]. The  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta^{\pm\text{ell}}}$  is glued to the  $\mathcal{D}\text{-}\Theta\text{NF}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$  by **identifying  $\mathcal{D}$ -prime-strips** in such a way that the labels  $0 \neq \pm t \in \mathbb{F}_l$  that arise in the  $\mathbb{F}_l^{\times\pm}$ -symmetry are identified with the corresponding label  $j \in \mathbb{F}_l^*$  that arises in the  $\mathbb{F}_l^*$ -symmetry [cf. Proposition 6.7; Remark 6.12.2; Fig. 6.5].

(ii) ( $\Theta$ -links) By considering the  $2l$ -th roots of the  **$q$ -parameters** “ $\underline{q}_v$ ” of the elliptic curve  $E_F$  at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  and extending to other  $\underline{v} \in \underline{\mathbb{V}}$  in such a way as to satisfy the **product formula**, one may construct a natural  **$\mathcal{F}^{|\perp}$ -prime-strip**  ${}^\dagger\mathfrak{F}_{\text{mod}}^{|\perp}$  associated to the  $\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$  [cf. Definitions 3.6, (c); 5.2, (iv)]. In a similar vein, by considering the reciprocal of the  $l$ -th root of the Frobenioid-theoretic **theta function** “ $\underline{\Theta}_v$ ” associated to the elliptic curve  $E_F$  at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  and extending to other  $\underline{v} \in \underline{\mathbb{V}}$  in such a way as to satisfy the **product formula**, one may construct a natural  **$\mathcal{F}^{|\perp}$ -prime-strip**  ${}^\dagger\mathfrak{F}_{\text{tht}}^{|\perp}$  associated to the  $\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$  [cf. Definitions 3.6, (c); 5.2, (iv)]. Now let  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$  be **another  $\Theta^{\pm\text{ell}}\text{NF}$ -Hodge theater** [relative to the given initial  $\Theta$ -data]. Then we shall refer to the “full poly-isomorphism” of [i.e., the collection of all isomorphisms between]  **$\mathcal{F}^{|\perp}$ -prime-strips**

$${}^\dagger\mathfrak{F}_{\text{tht}}^{|\perp} \xrightarrow{\sim} {}^\dagger\mathfrak{F}_{\text{mod}}^{|\perp}$$

as the  **$\Theta$ -link** from [the underlying  $\Theta$ -Hodge theater of]  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$  to [the underlying  $\Theta$ -Hodge theater of]  ${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$  [cf. Corollary 3.7, (i); Definition 5.2, (iv)]. The  $\Theta$ -link induces the full poly-isomorphism between the  **$\mathcal{F}^{|\perp}$ -prime-strips**

$${}^\dagger\mathfrak{F}_{\text{mod}}^{|\perp \times} \xrightarrow{\sim} {}^\dagger\mathfrak{F}_{\text{mod}}^{|\perp \times}$$

<!-- page 15 -->
associated to  ${}^\dagger\mathfrak{F}_{\text{mod}}^{\text{lt}}$  and  ${}^\dagger\mathfrak{F}_{\text{mod}}^{\text{lt}}$  [cf. Corollary 3.7, (ii), (iii); [IUTchII], Definition 4.9, (vii)].

(iii) **(Frobenius-/Étale-Pictures)** Let  $\{{}^n\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}\}_{n \in \mathbb{Z}}$  be a collection of distinct  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  [relative to the given initial  $\Theta$ -data] indexed by the integers. Then the infinite chain

$$\dots \xrightarrow{\Theta} (n-1) \mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}} \xrightarrow{\Theta} {}^n\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}} \xrightarrow{\Theta} (n+1) \mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}} \xrightarrow{\Theta} \dots$$

of  $\Theta$ -linked  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  will be referred to as the **Frobenius-picture** [associated to the  $\Theta$ -link] — cf. Fig. I1.5; Corollary 3.8. The Frobenius-picture fails to admit permutation automorphisms that switch adjacent indices  $n$ ,  $n + 1$ , but leave the remaining indices  $\in \mathbb{Z}$  fixed. The Frobenius-picture induces an infinite chain of full poly-isomorphisms

$$\dots \xrightarrow{\sim} (n-1) \mathfrak{D}_>^\perp \xrightarrow{\sim} {}^n\mathfrak{D}_>^\perp \xrightarrow{\sim} (n+1) \mathfrak{D}_>^\perp \xrightarrow{\sim} \dots$$

between the various  $\mathcal{D}^\perp$ -prime-strips  ${}^n\mathfrak{D}_>^\perp$ , i.e., in essence, the  $\mathcal{D}^\perp$ -prime-strips associated to the  $\mathcal{F}^{\perp \times}$ -prime-strips  ${}^n\mathfrak{F}_{\text{mod}}^{\perp \times}$ . The relationships of the various  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theaters} {}^n\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF}}$  to the “**mono-analytic core**” constituted by the  $\mathcal{D}^\perp$ -prime-strip “ $(-) \mathfrak{D}_>^\perp$ ” regarded up to isomorphism — relationships that are depicted by **spokes** in Fig. I1.6 — are compatible with arbitrary permutation symmetries among the spokes, i.e., among the labels  $n \in \mathbb{Z}$  of the  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  [cf. Corollaries 4.12, (ii), 6.10, (i)]. The diagram depicted in Fig. I1.6 will be referred to as the **étale-picture**.

In addition to the main result discussed above, we also prove a certain *technical result* concerning **tempered fundamental groups** — cf. Theorem B below — that will be of use in our development of the theory of *Hodge-Arakelov-theoretic evaluation* in [IUTchII]. This result is essentially a routine application of the theory of *maximal compact subgroups* of tempered fundamental groups developed in [SemiAnbd] [cf., especially, [SemiAnbd], Theorems 3.7, 5.4, as well as Remark 2.5.3, (ii), of the present paper]. Here, we recall that this theory of [SemiAnbd] may be thought of as a sort of “**Combinatorial Section Conjecture**” [cf. Remark 2.5.1 of the present paper; [IUTchII], Remark 1.12.4] — a point of view that is of particular interest in light of the *historical remarks* made in §I5 below. Moreover, Theorem B is of interest *independently of the theory of the present series of papers* in that it yields, for instance, a *new proof* of the *normal terminality* of the tempered fundamental group in its profinite completion, a result originally obtained in [André], Lemma 3.2.1, by means of other techniques [cf. Remark 2.4.1]. This new proof is of interest in that, unlike the techniques of [André], which are only available in the *profinite* case, this new proof [cf. Proposition 2.4, (iii)] holds in the case of **pro- $\widehat{\Sigma}$ -completions**, for more general  $\widehat{\Sigma}$  [i.e., not just the case of  $\widehat{\Sigma} = \mathfrak{P}\text{times}$ ].

**Theorem B. (Profinite Conjugates of Tempered Decomposition and Inertia Groups)** *Let  $k$  be a mixed-characteristic [nonarchimedean] local field,  $X$  a hyperbolic curve over  $k$ . Write*

$$\Pi_X^{\text{tp}}$$

<!-- page 16 -->
for the **tempered fundamental group**  $\pi_1^{\text{tp}}(X)$  [relative to a suitable basepoint] of  $X$  [cf. [André], §4; [SemiAnbd], Example 3.10];  $\hat{\Pi}_X$  for the **étale fundamental group** [relative to a suitable basepoint] of  $X$ . Thus, we have a **natural inclusion**

$$\Pi_X^{\text{tp}} \hookrightarrow \hat{\Pi}_X$$

which allows one to identify  $\hat{\Pi}_X$  with the profinite completion of  $\Pi_X^{\text{tp}}$ . Then every **decomposition group** in  $\hat{\Pi}_X$  (respectively, **inertia group** in  $\hat{\Pi}_X$ ) associated to a closed point or cusp of  $X$  (respectively, to a cusp of  $X$ ) is contained in  $\Pi_X^{\text{tp}}$  if and only if it is a decomposition group in  $\Pi_X^{\text{tp}}$  (respectively, inertia group in  $\Pi_X^{\text{tp}}$ ) associated to a closed point or cusp of  $X$  (respectively, to a cusp of  $X$ ). Moreover, a  $\hat{\Pi}_X$ -conjugate of  $\Pi_X^{\text{tp}}$  contains a decomposition group in  $\Pi_X^{\text{tp}}$  (respectively, inertia group in  $\Pi_X^{\text{tp}}$ ) associated to a closed point or cusp of  $X$  (respectively, to a cusp of  $X$ ) if and only if it is equal to  $\Pi_X^{\text{tp}}$ .

Theorem B is [essentially] given as Corollary 2.5 [cf. also Remark 2.5.2] in §2. Here, we note that although, in the statement of Corollary 2.5, the hyperbolic curve  $X$  is assumed to admit *stable reduction* over the ring of integers  $\mathcal{O}_k$  of  $k$ , one verifies immediately [by applying Proposition 2.4, (iii)] that this assumption is, in fact, *unnecessary*.

Finally, we remark that one *important reason* for the need to apply Theorem B in the context of the theory of  $\Theta^{\pm \text{ell}}\text{NF-Hodge theaters}$  summarized in Theorem A is the following. The  $\mathbb{F}_l^{\times \pm}$ -**symmetry**, which will play a crucial role in the theory of the present series of papers [cf., especially, [IUTchII], [IUTchIII]], depends, in an essential way, on the *synchronization of the  $\pm$ -indeterminacies* that occur locally at each  $\underline{v} \in \underline{\mathbb{V}}$  [cf. Fig. I1.1]. Such a synchronization may only be obtained by making use of the *global portion* of the  $\Theta^{\pm \text{ell}}\text{-Hodge theater}$  under consideration. On the other hand, in order to avail oneself of such **global  $\pm$ -synchronizations** [cf. Remark 6.12.4, (iii)], it is necessary to regard the various **labels** of the  $\mathbb{F}_l^{\times \pm}$ -symmetry

$$(-l^* < \dots < -1 < 0 < 1 < \dots < l^*)$$

as conjugacy classes of inertia groups of the [necessarily] *profinite* geometric étale fundamental group of  $\underline{X}_K$ . That is to say, in order to relate such *global profinite conjugacy classes* to the corresponding *tempered conjugacy classes* [i.e., conjugacy classes with respect to the geometric *tempered* fundamental group] of inertia groups at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  [i.e., where the crucial *Hodge-Arakelov-theoretic evaluation* is to be performed!], it is necessary to apply Theorem B — cf. the discussion of Remark 4.5.1; [IUTchII], Remark 2.5.2, for more details.

## §I2. Gluing Together Models of Conventional Scheme Theory

As discussed in §I1, the system of Frobenioids constituted by a  $\Theta^{\pm \text{ell}}\text{NF-Hodge theater}$  is intended to be a sort of miniature model of **conventional scheme theory**. One then **glues** multiple  $\Theta^{\pm \text{ell}}\text{NF-Hodge theaters} \{^n \mathcal{H}T^{\Theta^{\pm \text{ell}}\text{NF}}\}_{n \in \mathbb{Z}}$  together

<!-- page 17 -->
by means of the full poly-isomorphisms between the “*subsystems of Frobenioids*” constituted by certain  $\mathcal{F}^{\||}$ -prime-strips

$${}^\dagger \mathfrak{F}_{\text{tht}}^{\||} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{mod}}^{\||}$$

to form the **Frobenius-picture**. One fundamental observation in this context is the following:

these gluing isomorphisms — i.e., in essence, the correspondences

$${}^n \underline{\underline{\Theta}}_v \mapsto (n+1) \underline{\underline{q}}_v$$

— and hence the geometry of the resulting Frobenius-picture *lie outside the framework of conventional scheme theory in the sense that they do not arise from ring homomorphisms!*

In particular, although each particular model  ${}^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  of conventional scheme theory is constructed within the framework of conventional scheme theory, the relationship between the *distinct* [albeit abstractly isomorphic, as  $\Theta^{\pm \text{ell}} \text{NF}$ -Hodge theaters!] conventional scheme theories represented by, for instance, neighboring  $\Theta^{\pm \text{ell}} \text{NF}$ -Hodge theaters  ${}^n \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$ ,  ${}^{n+1} \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$  *cannot be expressed scheme-theoretically*. In this context, it is also important to note that such gluing operations are possible precisely because of the **relatively simple structure** — for instance, by comparison to the structure of a *ring*! — of the **Frobenius-like structures** constituted by the Frobenioids that appear in the various  $\mathcal{F}^{\||}$ -prime-strips involved, i.e., in essence, collections of **monoids** isomorphic to  $\mathbb{N}$  or  $\mathbb{R}_{\geq 0}$  [cf. Fig. I1.2].

![Fig. I2.1 (picture of the figure from the PDF)](figures/IUTch-I/p017-fig-I2.1.png)

Fig. I2.1: Depiction of Frobenius- and étale-pictures of  $\Theta^{\pm \text{ell}} \text{NF}$ -Hodge theaters via glued topological surfaces

<!-- page 18 -->
If one thinks of the geometry of “*conventional scheme theory*” as being analogous to the geometry of “*Euclidean space*”, then the geometry represented by the *Frobenius-picture* corresponds to a “*topological manifold*”, i.e., which is obtained by gluing together various portions of Euclidean space, but which is *not homeomorphic* to Euclidean space. This point of view is illustrated in Fig. I2.1 above, where the various  $\Theta^{\pm \text{ell}}$  **NF-Hodge theaters** in the *Frobenius-picture* are depicted as [*two-dimensional!* — cf. the discussion of §I1] **twice-punctured topological surfaces of genus one**, glued together along **tubular neighborhoods of cycles**, which correspond to the [*one-dimensional!* — cf. the discussion of §I1] **mono-analytic** data that appears in the isomorphism that constitutes the  **$\Theta$ -link**. The permutation symmetries in the étale-picture [cf. the discussion of §I1] are depicted in Fig. I2.1 as the **anti-holomorphic reflection** [cf. the discussion of **multiradiality** in [IUTchII], Introduction!] around a gluing cycle between topological surfaces.

Another elementary example that illustrates the *spirit* of the gluing operations discussed in the present series of papers is the following. For  $i = 0, 1$ , let  $\mathbb{R}_i$  be a copy of the *real line*;  $I_i \subseteq \mathbb{R}_i$  the *closed unit interval* [i.e., corresponding to  $[0, 1] \subseteq \mathbb{R}$ ]. Write  $C_0 \subseteq I_0$  for the *Cantor set* and

$$\phi : C_0 \xrightarrow{\sim} I_1$$

for the *bijection* arising from the **Cantor function**. Then if one thinks of  $\mathbb{R}_0$  and  $\mathbb{R}_1$  as being **glued** to one another by means of  $\phi$ , then it is a *highly nontrivial* problem

to describe *structures naturally associated to the “alien” ring structure* of  $\mathbb{R}_0$  — such as, for instance, the subset of **algebraic numbers**  $\in \mathbb{R}_0$  — in terms that only require the use of the ring structure of  $\mathbb{R}_1$ .

A slightly less elementary example that illustrates the *spirit* of the gluing operations discussed in the present series of papers is the following. This example is *technically* much closer to the theory of the present series of papers than the examples involving topological surfaces and Cantor sets given above. For simplicity, let us write

$$G \curvearrowright \mathcal{O}^\times, \quad G \curvearrowright \mathcal{O}^\triangleright$$

for the pairs “ $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^\times$ ”, “ $G_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^\triangleright$ ” [cf. the notation of the discussion surrounding Fig. II.2]. Recall from [AbsTopIII], Proposition 3.2, (iv), that the operation

$$(G \curvearrowright \mathcal{O}^\triangleright) \mapsto G$$

of “forgetting  $\mathcal{O}^\triangleright$ ” determines a **bijection** from the *group of automorphisms* of the pair  $G \curvearrowright \mathcal{O}^\triangleright$  — i.e., thought of as an abstract ind-topological monoid equipped with a continuous action by an abstract topological group — to the group of automorphisms of the topological group  $G$ . By contrast, we recall from [AbsTopIII], Proposition 3.3, (ii), that the operation

$$(G \curvearrowright \mathcal{O}^\times) \mapsto G$$

of “forgetting  $\mathcal{O}^\times$ ” only determines a **surjection** from the *group of automorphisms* of the pair  $G \curvearrowright \mathcal{O}^\times$  — i.e., thought of as an abstract ind-topological monoid

<!-- page 19 -->
equipped with a continuous action by an abstract topological group — to the group of automorphisms of the topological group  $G$ ; that is to say, the *kernel* of this surjection is given by the **natural action** of  $\widehat{\mathbb{Z}}^\times$  on  $\mathcal{O}^\times$ . In particular, if one works with *two copies*  $G_i \curvearrowright \mathcal{O}_i^\triangleright$ , where  $i = 0, 1$ , of  $G \curvearrowright \mathcal{O}^\triangleright$ , which one thinks of as being **glued** to one another by means of an **indeterminate isomorphism**

$$(G_0 \curvearrowright \mathcal{O}_0^\times) \xrightarrow{\sim} (G_1 \curvearrowright \mathcal{O}_1^\times)$$

[i.e., where one thinks of each  $(G_i \curvearrowright \mathcal{O}_i^\times)$ , for  $i = 0, 1$ , as an abstract ind-topological monoid equipped with a continuous action by an abstract topological group], then, in general, it is a *highly nontrivial* problem

to describe *structures naturally associated to*  $(G_0 \curvearrowright \mathcal{O}_0^\triangleright)$  in terms that only require the use of  $(G_1 \curvearrowright \mathcal{O}_1^\triangleright)$ .

One such structure which is of interest in the context of the present series of papers [cf., especially, the theory of [IUTchII], §1] is the natural **cyclotomic rigidity isomorphism** between the group of torsion elements of  $\mathcal{O}_0^\triangleright$  and an analogous group of torsion elements naturally associated to  $G_0$  — i.e., a structure that is manifestly **not preserved** by the natural action of  $\widehat{\mathbb{Z}}^\times$  on  $\mathcal{O}_0^\times$ !

In the context of the above discussion of Fig. I2.1, it is of interest to note the important role played by **Kummer theory** in the present series of papers [cf. the Introductions to [IUTchII], [IUTchIII]]. From the point of view of Fig. I2.1, this role corresponds to the *precise specification* of the gluing cycle within each twice-punctured genus one surface in the illustration. Of course, such a precise specification *depends* on the twice-punctured genus one surface under consideration, i.e., the *same* gluing cycle is subject to *quite different “precise specifications”*, relative to the twice-punctured genus one surface on the *left* and the twice-punctured genus one surface on the *right*. This state of affairs corresponds to the *quite different Kummer theories* to which the monoids/Frobenioids that appear in the  $\Theta$ -link are subject, relative to the  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  in the *domain* of the  $\Theta$ -link and the  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  in the *codomain* of the  $\Theta$ -link. At first glance, it might appear that the use of *Kummer theory*, i.e., of the correspondence determined by constructing *Kummer classes*, to achieve this precise specification of the relevant monoids/Frobenioids within each  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  is somewhat *arbitrary*, i.e., that one could perhaps use other correspondences [i.e., correspondences not determined by Kummer classes] to achieve such a precise specification. In fact, however, the **rigidity** of the relevant local and global monoids equipped with Galois actions [cf. Corollary 5.3, (i), (ii), (iv)] implies that, if one imposes the natural condition of **Galois-compatibility**, then

the correspondence furnished by **Kummer theory** is the only acceptable choice for constructing the required “**precise specification** of the relevant monoids/Frobenioids within each  $\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$ ”

— cf. also the discussion of [IUTchII], Remark 3.6.2, (ii).

The construction of the Frobenius-picture described in §I1 is given in the present paper. More elaborate versions of this Frobenius-picture will be discussed in [IUTchII], [IUTchIII]. Once one constructs the Frobenius-picture, one *natural*

<!-- page 20 -->
*and fundamental problem*, which will, in fact, be one of the *main themes* of the present series of papers, is the problem of

*describing an alien “arithmetic holomorphic structure”* [i.e., an alien “conventional scheme theory”] corresponding to some  ${}^m\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$  in terms of a “known arithmetic holomorphic structure” corresponding to  ${}^n\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}\text{NF}}$  [where  $n \neq m$ ]

— a problem, which, as discussed in §I1, will be approached, in the final portion of [IUTchIII], by applying various results from **absolute anabelian geometry** [i.e., more explicitly, the theory of [SemiAnbd], [EtTh], and [AbsTopIII]] to the various tempered and étale fundamental groups that appear in the **étale-picture**.

The relevance to this problem of the extensive theory of “*reconstruction of ring/scheme structures*” provided by absolute anabelian geometry is evident from the statement of the problem. On the other hand, in this context, it is of interest to note that, unlike conventional anabelian geometry, which typically centers on the goal of *reconstructing a “known scheme-theoretic object”*, in the present series of papers, we wish to apply techniques and results from anabelian geometry in order to analyze the structure of an **unknown, essentially non-scheme-theoretic object**, namely, the **Frobenius-picture**, as described above. Put another way, relative to the point of view that “*Galois groups are arithmetic tangent bundles*” [cf. the theory of the *arithmetic Kodaira-Spencer morphism* in [HASurI]], one may think of conventional anabelian geometry as corresponding to the *computation of the automorphisms of a scheme* as

$$H^0(\text{arithmetic tangent bundle})$$

and of the application of absolute anabelian geometry to the analysis of the Frobenius-picture, i.e., to the solution of the problem discussed above, as corresponding to the computation of

$$H^1(\text{arithmetic tangent bundle})$$

— i.e., the *computation of “deformations of the arithmetic holomorphic structure”* of a number field equipped with an elliptic curve.

In the context of the above discussion, we remark that the word “*Hodge*” in the term “*Hodge theater*” was intended as a reference to the use of the word “*Hodge*” in such classical terminology as “*variation of Hodge structure*” [cf. also the discussion of *Hodge filtrations* in [AbsTopIII], §I5], for instance, in discussions of *Torelli maps* [the most fundamental special case of which arises from the tautological family of one-dimensional complex tori parametrized by the upper half-plane!], where a “*Hodge structure*” corresponds precisely to the *specification of a particular holomorphic structure* in a situation in which one considers variations of the holomorphic structure on a fixed underlying real analytic structure. That is to say, later, in [IUTchIII], we shall see that the position occupied by a “*Hodge theater*” within a much larger framework that will be referred to as the “*log-theta-lattice*” [cf. the discussion of §I4 below] corresponds precisely to the **specification of a particular arithmetic holomorphic structure** in a situation in which such arithmetic holomorphic structures are **subject to deformation**.

<!-- page 21 -->
### §I3. Basepoints and Inter-universality

As discussed in §I2, the present series of papers is concerned with considering “*deformations of the arithmetic holomorphic structure*” of a number field — i.e., so to speak, with performing “**surgery on the number field**”. At a more concrete level, this means that one must consider situations in which *two distinct “theaters” for conventional ring/scheme theory* — i.e., two distinct  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  — are related to one another by means of a “*correspondence*”, or “*filter*”, that **fails** to be compatible with the respective **ring structures**. In the discussion so far of the portion of the theory developed in the present paper, the main example of such a “filter” is given by the  **$\Theta$ -link**. As mentioned earlier, more elaborate versions of the  $\Theta$ -link will be discussed in [IUTchII], [IUTchIII]. The other main example of such a non-ring/scheme-theoretic “filter” in the present series of papers is the **log-link**, which we shall discuss in [IUTchIII] [cf. also the theory of [AbsTopIII]].

One important aspect of such non-ring/scheme-theoretic filters is the property that they are **incompatible** with various constructions that depend on the **ring structure** of the theaters that constitute the domain and codomain of such a filter. From the point of view of the present series of papers, perhaps the most important example of such a construction is given by the various **étale fundamental groups** — e.g., **Galois groups** — that appear in these theaters. Indeed, these groups are defined, essentially, as **automorphism groups** of some separably closed **field**, i.e., the field that arises in the definition of the *fiber functor* associated to the **basepoint** determined by a *geometric point* that is used to define the étale fundamental group — cf. the discussion of [IUTchII], Remark 3.6.3, (i); [IUTchIII], Remark 1.2.4, (i); [AbsTopIII], Remark 3.7.7, (i). In particular, unlike the case with ring homomorphisms or morphisms of schemes with respect to which the étale fundamental group satisfies well-known *functoriality* properties, in the case of non-ring/scheme-theoretic filters, the only “*type of mathematical object*” that makes sense *simultaneously* in both the domain and codomain theaters of the filter is the notion of a *topological group*. In particular, the only data that can be considered in relating étale fundamental groups on either side of a filter is the **étale-like structure** constituted by the underlying **abstract topological group** associated to such an étale fundamental group, i.e., devoid of any *auxiliary data* arising from the construction of the group “*as an étale fundamental group associated to a basepoint determined by a geometric point of a scheme*”. It is this fundamental aspect of the theory of the present series of papers — i.e.,

of relating the distinct *set-theoretic universes* associated to the distinct fiber functors/basepoints on either side of such a non-ring/scheme-theoretic filter

— that we refer to as **inter-universal**. This inter-universal aspect of the theory manifestly leads to the issue of considering

the extent to which one can understand *various ring/scheme structures* by considering only the underlying **abstract topological group** of some étale fundamental group arising from such a ring/scheme structure

— i.e., in other words, of considering the **absolute anabelian geometry** [cf. the Introductions to [AbsTopI], [AbsTopII], [AbsTopIII]] of the rings/schemes under consideration.

<!-- page 22 -->
At this point, the careful reader will note that the above discussion of the inter-universal aspects of the theory of the present series of papers depends, in an essential way, on the issue of *distinguishing different “types of mathematical objects”* and hence, in particular, on the *notion of a “type of mathematical object”*. This notion may be formalized via the language of “**species**”, which we develop in the final portion of [IUTchIV].

Another important “*inter-universal*” phenomenon in the present series of papers — i.e., phenomenon which, like the absolute anabelian aspects discussed above, arises from a “*deep sensitivity to particular choices of basepoints*” — is the phenomenon of **conjugate synchronization**, i.e., of synchronization between conjugacy indeterminacies of distinct copies of various local Galois groups, which, as was mentioned in §I1, will play an important role in the theory of [IUTchII], [IUTchIII]. The various **rigidity properties** of the *étale theta function* established in [EtTh] constitute yet another inter-universal phenomenon that will play an important role in theory of [IUTchII], [IUTchIII].

#### §I4. Relation to Complex and $p$ -adic Teichmüller Theory

In order to understand the sense in which the theory of the present series of papers may be thought of as a sort of “*Teichmüller theory*” of number fields equipped with an elliptic curve, it is useful to recall certain basic, well-known facts concerning the **classical complex Teichmüller theory** of Riemann surfaces of finite type [cf., e.g., [Lehto], Chapter V, §8]. Although such a Riemann surface is **one-dimensional** from a *complex, holomorphic* point of view, this single complex dimension may be thought of consisting of **two underlying real analytic dimensions**. Relative to a suitable canonical holomorphic coordinate  $z = x + iy$  on the Riemann surface, the **Teichmüller deformation** may be written in the form

$$z \mapsto \zeta = \xi + i\eta = Kx + iy$$

— where  $1 < K < \infty$  is the *dilation* factor associated to the deformation. That is to say, the Teichmüller deformation consists of **dilating one** of the two underlying real analytic dimensions, while keeping the **other dimension fixed**. Moreover, the theory of such Teichmüller deformations may be *summarized* as consisting of

*the explicit description of a varying holomorphic structure within a fixed real analytic “container”*

— i.e., the underlying real analytic surface associated to the given Riemann surface.

On the other hand, as discussed in [AbsTopIII], §I3, one may think of the **ring structure** of a *number field*  $F$  as a **single “arithmetic holomorphic dimension”**, which, in fact, consists of **two underlying “combinatorial dimensions”**, corresponding to

- · its **additive structure** “ $\boxplus$ ” and its **multiplicative structure** “ $\boxtimes$ ”.

When, for simplicity, the number field  $F$  is *totally imaginary*, one may think of these two combinatorial dimensions as corresponding to the

<!-- page 23 -->
- • **two cohomological dimensions** of the *absolute Galois group*  $G_F$  of  $F$ .

A similar statement holds in the case of the absolute Galois group  $G_k$  of a **nonarchimedean local field**  $k$ . In the case of **complex archimedean fields**  $k$  [i.e., topological fields isomorphic to the field of complex numbers equipped with its usual topology], the two combinatorial dimensions of  $k$  may also be thought of as corresponding to the

- • **two underlying topological/real dimensions** of  $k$ .

Alternatively, in both the nonarchimedean and archimedean cases, one may think of the two underlying combinatorial dimensions of  $k$  as corresponding to the

- • **group of units**  $\mathcal{O}_k^\times$  and **value group**  $k^\times / \mathcal{O}_k^\times$  of  $k$ .

Indeed, in the nonarchimedean case, local class field theory implies that this last point of view is consistent with the interpretation of the two underlying combinatorial dimensions via cohomological dimension; in the archimedean case, the consistency of this last point of view with the interpretation of the two underlying combinatorial dimensions via topological/real dimension is immediate from the definitions.

This last interpretation in terms of groups of units and value groups is of particular relevance in the context of the theory of the present series of papers. That is to say, one may think of the  **$\Theta$ -link**

$$\begin{aligned} {}^\dagger \mathfrak{F}_{\text{tht}}^{|\perp} &\xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{mod}}^{|\perp} \\ \{ {}^\dagger \underline{\Theta}_v &\mapsto {}^\dagger \underline{q}_v \}_{v \in \mathbb{V}^{\text{bad}}} \end{aligned}$$

— which, as discussed in §I1, induces a *full poly-isomorphism*

$$\begin{aligned} {}^\dagger \mathfrak{F}_{\text{mod}}^{|\perp \times} &\xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\text{mod}}^{|\perp \times} \\ \{ \mathcal{O}_{F_v}^\times &\xrightarrow{\sim} \mathcal{O}_{F_v}^\times \}_{v \in \mathbb{V}^{\text{bad}}} \end{aligned}$$

— as a sort of “**Teichmüller deformation** relative to a  **$\Theta$ -dilation**”, i.e., a deformation of the **ring structure** of the number field equipped with an elliptic curve constituted by the given *initial  $\Theta$ -data* in which one **dilates** the underlying combinatorial dimension corresponding to the local **value groups** relative to a “ **$\Theta$ -factor**”, while one leaves **fixed**, up to isomorphism, the underlying combinatorial dimension corresponding to the local **groups of units** [cf. Remark 3.9.3]. This point of view is reminiscent of the discussion in §I1 of “**disentangling/dismantling**” of *various structures associated to a number field*.

In [IUTchIII], we shall consider *two-dimensional diagrams* of  $\Theta^{\pm \text{ell}} \text{NF-Hodge theaters}$  which we shall refer to as **log-theta-lattices**. The two dimensions of such diagrams correspond precisely to the *two underlying combinatorial dimensions of a ring*. Of these two dimensions, the “theta dimension” consists of the *Frobenius-picture* associated to [more elaborate versions of] the  **$\Theta$ -link**. Many of the important properties that involve this “theta dimension” are consequences of the theory of [FrdI], [FrdII], [EtTh]. On the other hand, the “log dimension” consists of iterated copies of the **log-link**, i.e., diagrams of the sort that are studied in [AbsTopIII].

<!-- page 24 -->
That is to say, whereas the “theta dimension” corresponds to “*deformations of the arithmetic holomorphic structure*” of the given number field equipped with an elliptic curve, this “log dimension” corresponds to “*rotations of the two underlying combinatorial dimensions*” of a ring that leave the arithmetic holomorphic structure *fixed* — cf. the discussion of the “**juggling of  $\boxplus$ ,  $\boxtimes$  induced by log**” in [AbsTopIII], §I3. The *ultimate conclusion* of the theory of [IUTchIII] is that

the “*a priori unbounded deformations*” of the arithmetic holomorphic structure given by the  $\Theta$ -link in fact admit **canonical bounds**, which may be thought of as a sort of reflection of the “**hyperbolicity**” of the given number field equipped with an elliptic curve

— cf. [IUTchIII], Corollary 3.12. Such canonical bounds may be thought of as analogues for a number field of canonical bounds that arise from **differentiating Frobenius liftings** in the context of  $p$ -adic hyperbolic curves — cf. the discussion in the final portion of [AbsTopIII], §I5. Moreover, such canonical bounds are obtained in [IUTchIII] as a consequence of

*the explicit description of a **varying arithmetic holomorphic structure** within a **fixed mono-analytic** “**container**”*

— cf. the discussion of §I2! — furnished by [IUTchIII], Theorem 3.11 [cf. also the discussion of [IUTchIII], Remarks 3.12.2, 3.12.3, 3.12.4], i.e., a situation that is *entirely formally analogous* to the summary of complex Teichmüller theory given above.

The significance of the log-theta-lattice is best understood in the context of the analogy between the **inter-universal Teichmüller theory** developed in the present series of papers and the  **$p$ -adic Teichmüller theory** of [ $p\text{Ord}$ ], [ $p\text{Teich}$ ]. Here, we recall for the convenience of the reader that the  $p$ -adic Teichmüller theory of [ $p\text{Ord}$ ], [ $p\text{Teich}$ ] may be summarized, [very!] roughly speaking, as a sort of **generalization**, to the case of “**quite general**”  **$p$ -adic hyperbolic curves**, of the classical  $p$ -adic theory surrounding the **canonical representation**

$$\pi_1(\mathbb{P}^1 \setminus \{0, 1, \infty\})_{\mathbb{Q}_p} \rightarrow \pi_1((\mathcal{M}_{\text{ell}})_{\mathbb{Q}_p}) \rightarrow PGL_2(\mathbb{Z}_p)$$

— where the “ $\pi_1(-)$ ’s” denote the *étale fundamental group*, relative to a suitable basepoint;  $(\mathcal{M}_{\text{ell}})_{\mathbb{Q}_p}$  denotes the *moduli stack of elliptic curves* over  $\mathbb{Q}_p$ ; the first arrow denotes the morphism induced by the elliptic curve over the projective line minus three points determined by the classical *Legendre form* of the Weierstrass equation; the second arrow is the representation determined by the  *$p$ -power torsion points* of the *tautological elliptic curve* over  $(\mathcal{M}_{\text{ell}})_{\mathbb{Q}_p}$ . In particular, the reader who is familiar with the theory of the classical representation of the above display, but not with the theory of [ $p\text{Ord}$ ], [ $p\text{Teich}$ ], may nevertheless appreciate, to a substantial degree, the analogy between the *inter-universal Teichmüller theory* developed in the present series of papers and the  *$p$ -adic Teichmüller theory* of [ $p\text{Ord}$ ], [ $p\text{Teich}$ ] by

thinking in terms of the  
*well-known classical properties of this classical representation.*

In some sense, the *gap* between the “quite general”  $p$ -adic hyperbolic curves that appear in  $p$ -adic Teichmüller theory and the classical case of  $(\mathbb{P}^1 \setminus \{0, 1, \infty\})_{\mathbb{Q}_p}$  may

<!-- page 25 -->
be thought of, roughly speaking, as corresponding, relative to the analogy with the theory of the present series of papers, to the gap between **arbitrary number fields** and the **rational number field**  $\mathbb{Q}$ . This point of view is especially interesting in the context of the discussion of §I5 below.

The analogy between the **inter-universal Teichmüller theory** developed in the present series of papers and the  **$p$ -adic Teichmüller theory** of  $[p\text{Ord}]$ ,  $[p\text{Teich}]$  is described to a substantial degree in the discussion of [AbsTopIII], §I5, i.e., where the “*future Teichmüller-like extension of the mono-anabelian theory*” may be understood as referring precisely to the inter-universal Teichmüller theory developed in the present series of papers. The starting point of this analogy is the correspondence between a *number field equipped with a [once-punctured] elliptic curve* [in the present series of papers] and a *hyperbolic curve over a positive characteristic perfect field equipped with a nilpotent ordinary indigenous bundle* [in  $p$ -adic Teichmüller theory] — cf. Fig. I4.1 below. That is to say, in this analogy, the *number field* — which may be regarded as being equipped with a *finite collection of “exceptional” valuations*, namely, in the notation of §I1, the valuations lying over  $\mathbb{V}^{\text{bad}}_{\text{mod}}$  — corresponds to the *hyperbolic curve over a positive characteristic perfect field* — which may be thought of as a *one-dimensional function field* over a positive characteristic perfect field, equipped with a *finite collection of “exceptional” valuations*, namely, the valuations corresponding to the cusps of the curve.

On the other hand, the *[once-punctured] elliptic curve* in the present series of papers corresponds to the *nilpotent ordinary indigenous bundle* in  $p$ -adic Teichmüller theory. Here, we recall that an indigenous bundle may be thought of as a sort of “*virtual analogue*” of the first cohomology group of the tautological elliptic curve over the moduli stack of elliptic curves. Indeed, the canonical indigenous bundle over the moduli stack of elliptic curves arises precisely as the first de Rham cohomology module of this tautological elliptic curve. Put another way, from the point of view of *fundamental groups*, an indigenous bundle may be thought of as a sort of “*virtual analogue*” of the **abelianized fundamental group** of the tautological elliptic curve over the moduli stack of elliptic curves. By contrast, in the present series of papers, it is of crucial importance to use the **entire nonabelian profinite étale fundamental group** — i.e., not just its abelizanization! — of the given once-punctured elliptic curve over a number field. Indeed, only by working with the entire profinite étale fundamental group can one avail oneself of the crucial **absolute anabelian theory** developed in [EtTh], [AbsTopIII] [cf. the discussion of §I3]. This state of affairs prompts the following question:

To what extent can one extend the indigenous bundles that appear in *classical complex* and  *$p$ -adic Teichmüller theory* to objects that serve as “*virtual analogues*” of the **entire nonabelian fundamental group** of the tautological once-punctured elliptic curve over the moduli stack of [once-punctured] elliptic curves?

Although this question lies beyond the scope of the present series of papers, it is

<!-- page 26 -->
the hope of the author that this question may be addressed in a future paper.

| <i>Inter-universal Teichmüller theory</i>                                                                             | <i>p-adic Teichmüller theory</i>                                                                                                |
|-----------------------------------------------------------------------------------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------|
| <b>number field</b><br>$F$                                                                                            | <b>hyperbolic curve <math>C</math> over a positive characteristic perfect field</b>                                             |
| <b>[once-punctured] elliptic curve</b><br>$X$ over $F$                                                                | <b>nilpotent ordinary indigenous bundle</b><br>$P$ over $C$                                                                     |
| <b><math>\Theta</math>-link arrows of the log-theta-lattice</b>                                                       | <b>mixed characteristic extension</b><br>structure of a ring of <i>Witt vectors</i>                                             |
| <b>log-link arrows of the log-theta-lattice</b>                                                                       | the <b>Frobenius morphism</b> in <i>positive characteristic</i>                                                                 |
| the entire <b>log-theta-lattice</b>                                                                                   | the resulting <b>canonical lifting</b> + <b>canonical Frobenius action; canonical Frobenius lifting</b> over the ordinary locus |
| relatively straightforward <i>original construction of log-theta-lattice</i>                                          | relatively straightforward <i>original construction of canonical liftings</i>                                                   |
| highly nontrivial <i>description of alien arithmetic holomorphic structure</i> via <i>absolute anabelian geometry</i> | highly nontrivial <i>absolute anabelian reconstruction of canonical liftings</i>                                                |

![Fig. I4.1 (picture of the figure from the PDF)](figures/IUTch-I/p026-fig-I4.1.png)

Fig. I4.1: Correspondence between inter-universal Teichmüller theory and *p*-adic Teichmüller theory

Now let us return to our discussion of the log-theta-lattice, which, as discussed above, consists of two types of arrows, namely,  **$\Theta$ -link** arrows and **log-link** arrows. As discussed in [IUTchIII], Remark 1.4.1, (iii) — cf. also Fig. I4.1 above, as well as Remark 3.9.3, (i), of the present paper — the  $\Theta$ -link arrows correspond to the “*transition from  $p^n\mathbb{Z}/p^{n+1}\mathbb{Z}$  to  $p^{n-1}\mathbb{Z}/p^n\mathbb{Z}$* ”, i.e., the **mixed characteristic extension** *structure of a ring of Witt vectors*, while the **log-link** arrows, i.e.,

<!-- page 27 -->
the portion of theory that is developed in detail in [AbsTopIII], and which will be incorporated into the theory of the present series of papers in [IUTchIII], correspond to the **Frobenius morphism** *in positive characteristic*. As we shall see in [IUTchIII], these two types of arrows *fail to commute* [cf. [IUTchIII], Remark 1.4.1, (i)]. This noncommutativity, or “**intertwining**”, of the  $\Theta$ -link and **log**-link arrows of the log-theta-lattice may be thought of as the analogue, in the context of the theory of the present series of papers, of the well-known “intertwining between the mixed characteristic extension structure of a ring of Witt vectors and the Frobenius morphism in positive characteristic” that appears in the classical  $p$ -adic theory. In particular, taken as a whole, the log-theta-lattice in the theory of the present series of papers may be thought of as an analogue, for number fields equipped with a [once-punctured] elliptic curve, of the **canonical lifting**, *equipped with a canonical Frobenius action* — hence also the **canonical Frobenius lifting** over the ordinary locus of the curve — associated to a positive characteristic hyperbolic curve equipped with a nilpotent ordinary indigenous bundle in  $p$ -adic Teichmüller theory [cf. Fig. I4.1 above; the discussion of [IUTchIII], Remarks 3.12.3, 3.12.4].

Finally, we observe that it is of particular interest in the context of the present discussion that a theory is developed in [CanLift], §3, that yields an **absolute anabelian reconstruction** *for the canonical liftings of  $p$ -adic Teichmüller theory*. That is to say, whereas the *original construction* of such canonical liftings given in [pOrd], §3, is *relatively straightforward*, the *anabelian reconstruction* given in [CanLift], §3, of, for instance, the canonical lifting modulo  $p^2$  of the logarithmic special fiber consists of a *highly nontrivial anabelian argument*. This state of affairs is strongly reminiscent of the stark contrast between the *relatively straightforward* construction of the log-theta-lattice given in the present series of papers and the description of an “alien arithmetic holomorphic structure” given in [IUTchIII], Theorem 3.11 [cf. the discussion in the earlier portion of the present §I4], which is achieved by applying *highly nontrivial results in absolute anabelian geometry* — cf. Fig. I4.1 above. In this context, we observe that the *absolute anabelian theory* of [AbsTopIII], §1, which plays a central role in the theory surrounding [IUTchIII], Theorem 3.11, corresponds, in the theory of [CanLift], §3, to the *absolute anabelian reconstruction of the logarithmic special fiber* given in [AbsAnab], §2 [i.e., in essence, the theory of absolute anabelian geometry over finite fields developed in [Tama1]; cf. also [Cusp], §2]. Moreover, just as the absolute anabelian theory of [AbsTopIII], §1, follows essentially by combining a version of “*Uchida’s Lemma*” [cf. [AbsTopIII], Proposition 1.3] with the theory of *Belyi cuspidalization* — i.e.,

$$[\text{AbsTopIII}], \text{§1} = \text{Uchida Lem.} + \text{Belyi cuspidalization}$$

— the absolute anabelian geometry over finite fields of [Tama1], [Cusp], follows essentially by combining a version of “*Uchida’s Lemma*” with an application [to the counting of rational points] of the *Lefschetz trace formula for [powers of] the Frobenius morphism on a curve over a finite field* — i.e.,

$$[\text{Tama1}], [\text{Cusp}] = \text{Uchida Lem.} + \text{Lefschetz trace formula for Frob.}$$

— cf. the discussion of [AbsTopIII], §I5. That is to say, it is perhaps worthy of note that in the analogy between the inter-universal Teichmüller theory developed in the present series of papers and the  $p$ -adic Teichmüller theory of [pOrd], [pTeich], [CanLift], the application of the theory of Belyi cuspidalization over number fields

<!-- page 28 -->
and mixed characteristic local fields may be thought of as corresponding to the Lefschetz trace formula for [powers of] the Frobenius morphism on a curve over a finite field, i.e.,

**Belyi cuspidalization**  $\longleftrightarrow$  **Lefschetz trace formula for Frobenius**

[Here, we note in passing that this correspondence may be related to the correspondence discussed in [AbsTopIII], §I5, between Belyi cuspidalization and the Verschiebung on positive characteristic indigenous bundles by considering the geometry of Hecke correspondences modulo  $p$ , i.e., in essence, graphs of the Frobenius morphism in characteristic  $p!$ ] It is the hope of the author that these analogies and correspondences might serve to stimulate further developments in the theory.

## §I5. Other Galois-theoretic Approaches to Diophantine Geometry

The notion of **anabelian geometry** dates back to a famous “*letter to Faltings*” [cf. [Groth]], written by Grothendieck in response to Faltings’ work on the *Mordell Conjecture* [cf. [Falt]]. Anabelian geometry was apparently originally conceived by Grothendieck as a new approach to obtaining results in **diophantine geometry** such as the Mordell Conjecture. At the time of writing, the author is not aware of any expositions by Grothendieck that expose this approach in detail. Nevertheless, it appears that the thrust of this approach revolves around applying the *Section Conjecture* for hyperbolic curves over number fields to obtain a contradiction by applying this Section Conjecture to the “*limit section*” of the Galois sections associated to any *infinite sequence of rational points* of a proper hyperbolic curve over a number field [cf. [MNT], §4.1(B), for more details]. On the other hand, to the knowledge of the author, at least at the time of writing, it does not appear that any rigorous argument has been obtained either by Grothendieck or by other mathematicians for deriving a new proof of the Mordell Conjecture from the [as yet unproven] Section Conjecture for hyperbolic curves over number fields. Nevertheless, one result that has been obtained is a new proof by M. Kim [cf. [Kim]] of *Siegel’s theorem* concerning  $\mathbb{Q}$ -rational points of the projective line minus three points — a proof which proceeds by obtaining certain bounds on the cardinality of the set of Galois sections, *without* applying the Section Conjecture or any other results from anabelian geometry.

In light of the historical background just discussed, the theory exposed in the present series of papers — which yields, in particular, a method for applying results in **absolute anabelian geometry** to obtain **diophantine results** such as those given in [IUTchIV] — occupies a *somewhat curious position*, relative to the historical development of the mathematical ideas involved. That is to say, at a purely formal level, the implication

$$\text{anabelian geometry} \implies \text{diophantine results}$$

at first glance looks something like a “*confirmation*” of Grothendieck’s original intuition. On the other hand, closer inspection reveals that the approach of the theory of the present series of papers — that is to say, the **precise content** of the *relationship between anabelian geometry and diophantine geometry* established in

<!-- page 29 -->
the present series of papers — *differs quite fundamentally* from the sort of approach that was apparently envisioned by Grothendieck.

Perhaps the most characteristic aspect of this difference lies in the central role played by **anabelian geometry over  $p$ -adic fields** in the present series of papers. That is to say, unlike the case with number fields, one central feature of anabelian geometry over  $p$ -adic fields is the *fundamental gap* between **relative** and **absolute** results [cf., e.g., [AbsTopI], Introduction]. This fundamental gap is closely related to the notion of an “**arithmetic Teichmüller theory for number fields**” [cf. the discussion of §I4 of the present paper; [AbsTopIII], §I3, §I5] — i.e., a theory of deformations *not* for the “arithmetic holomorphic structure” of a hyperbolic *curve* over a number field, but rather for the “arithmetic holomorphic structure” of the *number field itself*! To the knowledge of the author, there does not exist any mention of such ideas [i.e., relative vs. absolute  $p$ -adic anabelian geometry; the notion of an arithmetic Teichmüller theory for number fields] in the works of Grothendieck.

As discussed in §I4, one fundamental theme of the theory of the present series of papers is the issue of the

*explicit description of the relationship between the **additive** structure and the **multiplicative** structure of a ring/number field/local field.*

Relative to the above discussion of the relationship between anabelian geometry and diophantine geometry, it is of interest to note that this issue of understanding/describing the relationship between *addition* and *multiplication* is, on the one hand, a central theme in the *proofs* of various results in *anabelian geometry* [cf., e.g., [Tama1], [pGC], [AbsTopIII]] and, on the other hand, a central aspect of the *diophantine results* obtained in [IUTchIV].

From a historical point of view, it is also of interest to note that results from absolute anabelian geometry are applied in the present series of papers in the context of the **canonical splittings** of the *Frobenius-picture* that arise by considering the *étale-picture* [cf. the discussion in §I1 preceding Theorem A]. This state of affairs is reminiscent — relative to the point of view that the Grothendieck Conjecture constitutes a sort of “*anabelian version*” of the *Tate Conjecture* for abelian varieties [cf. the discussion of [MNT], §1.2] — of the role played by the Tate Conjecture for abelian varieties in obtaining the *diophantine results* of [Falt], namely, by means of the various **semi-simplicity** properties of the Tate module that arise as formal consequences of the Tate Conjecture. That is to say, such semi-simplicity properties may also be thought of as “*canonical splittings*” that arise from Galois-theoretic considerations [cf. the discussion of “canonical splittings” in the final portion of [CombCusp], Introduction].

Certain aspects of the relationship between the inter-universal Teichmüller theory of the present series of papers and other Galois-theoretic approaches to diophantine geometry are best understood in the context of the **analogy**, discussed in §I4, between inter-universal Teichmüller theory and  **$p$ -adic Teichmüller theory**. One way to think of the starting point of  $p$ -adic Teichmüller is as an attempt to construct a  *$p$ -adic analogue* of the theory of the action of  $SL_2(\mathbb{Z})$  on the *upper half-plane*, i.e., of the natural embedding

$$\rho_{\mathbb{R}} : SL_2(\mathbb{Z}) \hookrightarrow SL_2(\mathbb{R})$$

<!-- page 30 -->
of  $SL_2(\mathbb{Z})$  as a discrete subgroup. This leads naturally to consideration of the *representation*

$$\rho_{\widehat{\mathbb{Z}}} = \prod_p \rho_{\mathbb{Z}_p} : SL_2(\mathbb{Z})^\wedge \rightarrow SL_2(\widehat{\mathbb{Z}}) = \prod_{p \in \mathfrak{Primes}} SL_2(\mathbb{Z}_p)$$

— where we write  $SL_2(\mathbb{Z})^\wedge$  for the *profinite completion* of  $SL_2(\mathbb{Z})$ . If one thinks of  $SL_2(\mathbb{Z})^\wedge$  as the *geometric étale fundamental group* of the *moduli stack of elliptic curves* over a field of characteristic zero, then the  $p$ -adic Teichmüller theory of  $[p\text{Ord}]$ ,  $[p\text{Teich}]$  does indeed constitute a generalization of  $\rho_{\mathbb{Z}_p}$  to more general  $p$ -adic hyperbolic curves.

From a **representation-theoretic** point of view, the next natural direction in which to further develop the theory of  $[p\text{Ord}]$ ,  $[p\text{Teich}]$  consists of attempting to generalize the theory of representations into  $SL_2(\mathbb{Z}_p)$  obtained in  $[p\text{Ord}]$ ,  $[p\text{Teich}]$  to a theory concerning representations into  $SL_n(\mathbb{Z}_p)$  for *arbitrary*  $n \geq 2$ . This is precisely the motivation that lies, for instance, behind the work of Joshi and Pauly [cf. [JP]].

On the other hand, unlike the *original motivating representation*  $\rho_{\mathbb{R}}$ , the representation  $\rho_{\widehat{\mathbb{Z}}}$  is *far from injective*, i.e., put another way, the so-called *Congruence Subgroup Property* fails to hold in the case of  $SL_2$ . This failure of injectivity means that working with

 $\rho_{\widehat{\mathbb{Z}}}$  *only allows one to access a relatively limited portion of  $SL_2(\mathbb{Z})^\wedge$* .

From this point of view, a more natural direction in which to further develop the theory of  $[p\text{Ord}]$ ,  $[p\text{Teich}]$  is to consider the “**anabelian version**”

$$\rho_{\Delta} : SL_2(\mathbb{Z})^\wedge \rightarrow \text{Out}(\Delta_{1,1})$$

of  $\rho_{\widehat{\mathbb{Z}}}$  — i.e., the natural outer representation on the *geometric étale fundamental group*  $\Delta_{1,1}$  of the tautological family of *once-punctured elliptic curves* over the moduli stack of elliptic curves over a field of characteristic zero. Indeed, unlike the case with  $\rho_{\widehat{\mathbb{Z}}}$ , one knows [cf. [Asada]] that  $\rho_{\Delta}$  is **injective**. Thus, the “**arithmetic Teichmüller theory for number fields equipped with a [once-punctured] elliptic curve**” constituted by the inter-universal Teichmüller theory developed in the present series of papers may [cf. the discussion of §I4!] be regarded as a realization of this sort of “anabelian” approach to further developing the  $p$ -adic Teichmüller theory of  $[p\text{Ord}]$ ,  $[p\text{Teich}]$ .

In the context of these two distinct possible directions for the further development of the  $p$ -adic Teichmüller theory of  $[p\text{Ord}]$ ,  $[p\text{Teich}]$ , it is of interest to recall the following elementary fact:

If  $G$  is a *free pro- $p$  group* of rank  $\geq 2$ , then a [continuous] *representation*

$$\rho_G : G \rightarrow GL_n(\mathbb{Q}_p)$$

*can never be injective!*

Indeed, assume that  $\rho_G$  is injective and write  $\dots \subseteq H_j \subseteq \dots \subseteq \text{Im}(\rho_G) \subseteq GL_n(\mathbb{Q}_p)$  for an exhaustive sequence of open normal subgroups of the image of  $\rho_G$ . Then since

<!-- page 31 -->
the  $H_j$  are closed subgroups of  $GL_n(\mathbb{Q}_p)$ , hence  $p$ -adic Lie groups, it follows that the  $\mathbb{Q}_p$ -dimension  $\dim(H_j^{ab} \otimes \mathbb{Q}_p)$  of the tensor product with  $\mathbb{Q}_p$  of the abelianization of  $H_j$  may be computed at the level of *Lie algebras*, hence is bounded by the  $\mathbb{Q}_p$ -dimension of the  $p$ -adic Lie group  $GL_n(\mathbb{Q}_p)$ , i.e., we have  $\dim(H_j^{ab} \otimes \mathbb{Q}_p) \leq n^2$ , in contradiction to the well-known fact since  $G \cong \text{Im}(\rho_G)$  is *free pro-p of rank  $\geq 2$* , it holds that  $\dim(H_j^{ab} \otimes \mathbb{Q}_p) \rightarrow \infty$  as  $j \rightarrow \infty$ . Note, moreover, that

this sort of argument, i.e., concerning the **asymptotic behavior** of the **abelianizations** — or, more generally, of the **Lie algebras** associated to the pro-algebraic groups determined by associated Tannakian categories of representations — of **open subgroups**, is **characteristic** of the sort of proofs that typically occur in **anabelian geometry** [cf., e.g., the proofs of [Tama1], [pGC], [CombGC], as well as [Cusp], §3!].

That is to say, the above argument to the effect that  $\rho_G$  can never be injective is a typical instance of the more general phenomenon that

so long as one restricts oneself to **representation theory** into  $GL_n(\mathbb{Q}_p)$  [or even more general groups that arise as groups of  $\mathbb{Q}_p$ -valued points of pro-algebraic groups], one can never access the sort of **asymptotic phenomena** that form the “**technical core**” [cf., e.g., the proofs of [Tama1], [pGC], [CombGC], as well as [Cusp], §3!] of various important results in anabelian geometry.

Put another way, the two “directions” discussed above — i.e., **representation-theoretic** and **anabelian** — appear to be **essentially mutually alien** to one another.

In this context, it is of interest to observe that the *diophantine results* derived in [IUTchIV] from the inter-universal Teichmüller theory developed in the present series of papers concern essentially **asymptotic behavior**, i.e., they do not concern properties of “a specific rational point over a specific number field”, but rather properties of the asymptotic behavior of “*varying rational points over varying number fields*”. One important aspect of this asymptotic nature of the diophantine results derived in [IUTchIV] is that there are **no distinguished number fields** that occur in the theory, i.e., the theory — being *essentially asymptotic* in nature! — is “invariant” with respect to the operation of passing to finite extensions of the number field involved [which, from the point of view of the *absolute Galois group*  $G_{\mathbb{Q}}$  of  $\mathbb{Q}$ , corresponds precisely to the operation of passing to *smaller and smaller open subgroups*, as in the above discussion!]. This contrasts sharply with the “*representation-theoretic approach to diophantine geometry*” constituted by such works as [Wiles], where *specific rational points over the specific number field*  $\mathbb{Q}$  — or, for instance, in generalizations of [Wiles] involving Shimura varieties, over *specific number fields* characteristically associated to the Shimura varieties involved — play a central role.

## Acknowledgements:

The research discussed in the present paper profited enormously from the generous support that the author received from the *Research Institute for Mathematical*

<!-- page 32 -->
*Sciences*, a Joint Usage/Research Center located in Kyoto University. At a personal level, I would like to thank *Fumiharu Kato*, *Akio Tamagawa*, *Go Yamashita*, *Mohamed Saïdi*, *Yuichiro Hoshi*, *Ivan Fesenko*, *Fucheng Tan*, *Emmanuel Lepage*, *Arata Minamide*, and *Wojciech Porowski* for many stimulating discussions concerning the material presented in this paper. In particular, I would like to thank *Emmanuel Lepage* for his stimulating comments [summarized in Remark 2.5.3] on [SemiAnbd]. Also, I feel deeply indebted to *Go Yamashita*, *Mohamed Saïdi*, and *Yuichiro Hoshi* for their meticulous reading of and numerous comments concerning the present paper. In particular, the introduction of the theory of  $\kappa$ -coric functions was motivated by various stimulating discussions with *Yuichiro Hoshi*. Finally, I would like to express my deep gratitude to *Ivan Fesenko* for his quite substantial efforts to disseminate — for instance, in the form of a survey that he wrote — the theory discussed in the present series of papers.

<!-- page 33 -->
## Section 0: Notations and Conventions

### Monoids and Categories:

We shall use the notation and terminology concerning *monoids* and *categories* of [FrdI], §0.

We shall refer to a topological space  $P$  equipped with a continuous map

$$P \times P \supseteq S \rightarrow P$$

as a *topological pseudo-monoid* if there exists a topological abelian group  $M$  [whose group operation will be written *multiplicatively*] and an embedding of topological spaces  $\iota : P \hookrightarrow M$  such that  $S = \{(a, b) \in P \times P \mid \iota(a) \cdot \iota(b) \in \iota(P) \subseteq M\}$ , and the map  $S \rightarrow P$  is obtained by restricting the group operation  $M \times M \rightarrow M$  on  $M$  to  $P$  by means of  $\iota$ . Here, if  $M$  is equipped with the *discrete topology*, then we shall refer to the resulting  $P$  simply as a *pseudo-monoid*. In particular, every topological pseudo-monoid determines, in an evident fashion, an underlying pseudo-monoid. Let  $P$  be a *pseudo-monoid*. Then we shall say that the pseudo-monoid  $P$  is *divisible* if  $M$  and  $\iota$  may be taken such that for each positive integer  $n$ , every element of  $M$  admits an  $n$ -th root in  $M$ , and, moreover, an element  $a \in M$  lies in  $\iota(P)$  if and only if  $a^n$  lies in  $\iota(P)$ . We shall say that the pseudo-monoid  $P$  is *cyclotomic* if  $M$  and  $\iota$  may be taken such that the subgroup  $\mu_M \subseteq M$  of torsion elements of  $M$  is isomorphic to the group  $\mathbb{Q}/\mathbb{Z}$ ,  $\mu_M \subseteq \iota(P)$ , and  $\mu_M \cdot \iota(P) \subseteq \iota(P)$ .

We shall refer to an isomorphic copy of some object as an *isomorph* of the object.

If  $\mathcal{C}$  and  $\mathcal{D}$  are *categories*, then we shall refer to as an *isomorphism*  $\mathcal{C} \rightarrow \mathcal{D}$  any isomorphism class of equivalences of categories  $\mathcal{C} \rightarrow \mathcal{D}$ . [Note that this terminology *differs* from the standard terminology of category theory, but will be *natural in the context of the theory of the present series of papers*.] Thus, from the point of view of “*coarsifications of 2-categories of 1-categories*” [cf. [FrdI], Appendix, Definition A.1, (ii)], an “*isomorphism*  $\mathcal{C} \rightarrow \mathcal{D}$ ” is precisely an “*isomorphism in the usual sense*” of the [1-]category constituted by the coarsification of the 2-category of all small 1-categories relative to a suitable universe with respect to which  $\mathcal{C}$  and  $\mathcal{D}$  are small.

Let  $\mathcal{C}$  be a *category*;  $A, B \in \text{Ob}(\mathcal{C})$ . Then we define a *poly-morphism*  $A \rightarrow B$  to be a collection of morphisms  $A \rightarrow B$  [i.e., a subset of the set of morphisms  $A \rightarrow B$ ]; if all of the morphisms in the collection are isomorphisms, then we shall refer to the poly-morphism as a *poly-isomorphism*; if  $A = B$ , then we shall refer to a poly-isomorphism  $A \xrightarrow{\sim} B$  as a *poly-automorphism*. We define the *full poly-isomorphism*  $A \xrightarrow{\sim} B$  to be the poly-morphism given by the collection of all isomorphisms  $A \xrightarrow{\sim} B$ . The composite of a poly-morphism  $\{f_i : A \rightarrow B\}_{i \in I}$  with a poly-morphism  $\{g_j : B \rightarrow C\}_{j \in J}$  is defined to be the poly-morphism given by the *set* [i.e., where “multiplicities” are ignored]  $\{g_j \circ f_i : A \rightarrow C\}_{(i,j) \in I \times J}$ .

Let  $\mathcal{C}$  be a *category*. We define a *capsule of objects of  $\mathcal{C}$*  to be a finite collection  $\{A_j\}_{j \in J}$  [i.e., where  $J$  is a finite index set] of objects  $A_j$  of  $\mathcal{C}$ ; if  $|J|$  denotes the

<!-- page 34 -->
cardinality of  $J$ , then we shall refer to a capsule with index set  $J$  as a  $|J|$ -capsule; also, we shall write  $\pi_0(\{A_j\}_{j \in J}) \stackrel{\text{def}}{=} J$ . A *morphism of capsules of objects of  $\mathcal{C}$* 

$$\{A_j\}_{j \in J} \rightarrow \{A'_{j'}\}_{j' \in J'}$$

is defined to consist of an injection  $\iota : J \hookrightarrow J'$ , together with, for each  $j \in J$ , a morphism  $A_j \rightarrow A'_{\iota(j)}$  of objects of  $\mathcal{C}$ . Thus, the capsules of objects of  $\mathcal{C}$  form a *category Capsule( $\mathcal{C}$ )*. A *capsule-full poly-morphism*

$$\{A_j\}_{j \in J} \rightarrow \{A'_{j'}\}_{j' \in J'}$$

between two objects of  $\text{Capsule}(\mathcal{C})$  is defined to be the poly-morphism associated to some [fixed] *injection*  $\iota : J \hookrightarrow J'$  which consists of the set of morphisms of  $\text{Capsule}(\mathcal{C})$  given by collections of *[arbitrary] isomorphisms*  $A_j \xrightarrow{\sim} A'_{\iota(j)}$ , for  $j \in J$ . A *capsule-full poly-isomorphism* is a capsule-full poly-morphism for which the associated injection between index sets is a *bijection*.

If  $X$  is a *connected noetherian algebraic stack* which is *generically scheme-like* [cf. [Cusp], §0], then we shall write

$$\mathcal{B}(X)$$

for the *category of finite étale coverings* of  $X$  [and morphisms over  $X$ ]; if  $A$  is a *noetherian [commutative] ring [with unity]*, then we shall write  $\mathcal{B}(A) \stackrel{\text{def}}{=} \mathcal{B}(\text{Spec}(A))$ . Thus, [cf. [FrdI], §0] the subcategory of connected objects  $\mathcal{B}(X)^0 \subseteq \mathcal{B}(X)$  may be thought of as the subcategory of *connected finite étale coverings* of  $X$  [and morphisms over  $X$ ].

Let  $\Pi$  be a *topological group*. Then let us write

$$\mathcal{B}^{\text{temp}}(\Pi)$$

for the *category whose objects are countable* [i.e., of cardinality  $\leq$  the cardinality of the set of natural numbers], *discrete* sets equipped with a continuous  $\Pi$ -action, and whose *morphisms* are morphisms of  $\Pi$ -sets [cf. [SemiAnbd], §3]. If  $\Pi$  may be written as an inverse limit of an inverse system of surjections of countable discrete topological groups, then we shall say that  $\Pi$  is *tempered* [cf. [SemiAnbd], Definition 3.1, (i)]. A category  $\mathcal{C}$  equivalent to a category of the form  $\mathcal{B}^{\text{temp}}(\Pi)$ , where  $\Pi$  is a tempered topological group, is called a *connected temperoid* [cf. [SemiAnbd], Definition 3.1, (ii)]. Thus, if  $\mathcal{C}$  is a connected temperoid, then  $\mathcal{C}$  is naturally equivalent to  $(\mathcal{C}^0)^\top$  [cf. [FrdI], §0]. Moreover, if  $\Pi$  is *Galois-countable* [cf. Remark 2.5.3, (i), (T1)], then one can *reconstruct* [cf. Remark 2.5.3, (i), (T5)] the *topological group*  $\Pi$ , up to inner automorphism, *category-theoretically from*  $\mathcal{B}^{\text{temp}}(\Pi)$  or  $\mathcal{B}^{\text{temp}}(\Pi)^0$  [i.e., the subcategory of connected objects of  $\mathcal{B}^{\text{temp}}(\Pi)$ ]; in particular, for any *Galois-countable* [cf. Remark 2.5.3, (i), (T1)] connected temperoid  $\mathcal{C}$ , it makes sense to write

$$\pi_1(\mathcal{C}), \quad \pi_1(\mathcal{C}^0)$$

for the *topological groups*, up to inner automorphism, obtained by applying this reconstruction algorithm [cf. Remark 2.5.3, (i), (T5)].

<!-- page 35 -->
In this context, if  $\mathcal{C}_1, \mathcal{C}_2$  are *connected temperoids*, then it is natural to define a *morphism*

$$\mathcal{C}_1 \rightarrow \mathcal{C}_2$$

to be an isomorphism class of functors  $\mathcal{C}_2 \rightarrow \mathcal{C}_1$  that preserves finite limits and countable colimits. [Note that this differs — but only slightly! — from the definition given in [SemiAnbd], Definition 3.1, (iii). This difference does not, however, have any effect on the applicability of results of [SemiAnbd] in the context of the present series of papers.] In a similar vein, we define a *morphism*

$$\mathcal{C}_1^0 \rightarrow \mathcal{C}_2^0$$

to be a morphism  $(\mathcal{C}_1^0)^\top \rightarrow (\mathcal{C}_2^0)^\top$  [where we recall that we have natural equivalences of categories  $\mathcal{C}_i \xrightarrow{\sim} (\mathcal{C}_i^0)^\top$  for  $i = 1, 2$ ]. One verifies immediately that an “*isomorphism*” relative to this terminology is equivalent to an “*isomorphism of categories*” in the sense defined at the beginning of the present discussion of “**Monoids and Categories**”. Finally, if  $\Pi_1, \Pi_2$  are *Galois-countable* [cf. Remark 2.5.3, (i), (T1)] tempered topological groups, then we recall that there is a *natural bijective correspondence* between

- (a) the set of continuous outer homomorphisms  $\Pi_1 \rightarrow \Pi_2$ ,
- (b) the set of morphisms  $\mathcal{B}^{\text{temp}}(\Pi_1) \rightarrow \mathcal{B}^{\text{temp}}(\Pi_2)$ , and
- (c) the set of morphisms  $\mathcal{B}^{\text{temp}}(\Pi_1)^0 \rightarrow \mathcal{B}^{\text{temp}}(\Pi_2)^0$

— cf. Remark 2.5.3, (ii), (E7); [SemiAnbd], Proposition 3.2.

Suppose that for  $i = 1, 2$ ,  $\mathcal{C}_i$  and  $\mathcal{C}'_i$  are *categories*. Then we shall say that two isomorphism classes of functors  $\phi : \mathcal{C}_1 \rightarrow \mathcal{C}_2$ ,  $\phi' : \mathcal{C}'_1 \rightarrow \mathcal{C}'_2$  are *abstractly equivalent* if, for  $i = 1, 2$ , there exist isomorphisms  $\alpha_i : \mathcal{C}_i \xrightarrow{\sim} \mathcal{C}'_i$  such that  $\phi' \circ \alpha_1 = \alpha_2 \circ \phi$ . We shall also apply this terminology to morphisms between [connected] temperoids, as well as to morphisms between subcategories of connected objects of [connected] temperoids.

## Numbers:

We shall use the abbreviations NF (“number field”), MLF (“mixed-characteristic [nonarchimedean] local field”), CAF (“complex archimedean field”), as defined in [AbsTopI], §0; [AbsTopIII], §0. We shall denote the *set of prime numbers* by **Primes**.

Let  $F$  be a *number field* [i.e., a finite extension of the field of rational numbers]. Then we shall write

$$\mathbb{V}(F) = \mathbb{V}(F)^{\text{arc}} \bigcup \mathbb{V}(F)^{\text{non}}$$

for the set of *valuations* of  $F$ , that is to say, the union of the sets of *archimedean* [i.e.,  $\mathbb{V}(F)^{\text{arc}}$ ] and *nonarchimedean* [i.e.,  $\mathbb{V}(F)^{\text{non}}$ ] valuations of  $F$ . Here, we note that this terminology “valuation”, as it is applied in the present series of papers, corresponds to such terminology as “*place*” or “*absolute value*” in the work of other authors. Let  $v \in \mathbb{V}(F)$ . Then we shall write  $F_v$  for the *completion* of  $F$  at  $v$  and say that an element of  $F$  or  $F_v$  is *integral* [at  $v$ ] if it is *of norm*  $\leq 1$  with respect to the valuation  $v$ ; if, moreover,  $L$  is any [possibly infinite] *Galois extension* of  $F$ ,

<!-- page 36 -->
then, by a slight abuse of notation, we shall write  $L_v$  for the *completion* of  $L$  at some valuation  $\in \mathbb{V}(L)$  that lies over  $v$ . If  $v \in \mathbb{V}(F)^{\text{non}}$ , then we shall write  $p_v$  for the *residue characteristic* of  $v$ . If  $v \in \mathbb{V}(F)^{\text{arc}}$ , then we shall write  $p_v \in F_v$  for the unique positive real element of  $F_v$  whose *natural logarithm* is equal to 1 [i.e., “ $e = 2.71828 \dots$ ”]. By passing to appropriate *projective* or *inductive* limits, we shall also apply the notation “ $\mathbb{V}(F)$ ”, “ $F_v$ ”, “ $p_v$ ” in situations where “ $F$ ” is an *infinite extension* of  $\mathbb{Q}$ .

### **Curves:**

We shall use the terms *hyperbolic curve*, *cusp*, *stable log curve*, and *smooth log curve* as they are defined in [SemiAnbd], §0. We shall use the term *hyperbolic orbicurve* as it is defined in [Cusp], §0.

<!-- page 37 -->
## Section 1: Complements on Coverings of Punctured Elliptic Curves

In the present §1, we discuss certain routine complements — which will be of use in the present series of papers — to the theory of *coverings of once-punctured elliptic curves*, as developed in [EtTh], §2.

Let  $l \geq 5$  be an *integer prime to 6*;  $X$  a *hyperbolic curve of type  $(1, 1)$*  over a *field  $k$  of characteristic zero*;  $\underline{C}$  a *hyperbolic orbicurve of type  $(1, l\text{-tors})_\pm$*  [cf. [EtTh], Definition 2.1] over  $k$ , whose  $k\text{-core} C$  [cf. [CanLift], Remark 2.1.1; [EtTh], the discussion at the beginning of §2] also forms a  $k\text{-core}$  of  $X$ . Thus,  $\underline{C}$  determines, up to  $k$ -isomorphism, a *hyperbolic orbicurve  $\underline{X} \stackrel{\text{def}}{=} \underline{C} \times_C X$  of type  $(1, l\text{-tors})$*  [cf. [EtTh], Definition 2.1] over  $k$ . Moreover, if we write  $G_k$  for the *absolute Galois group of  $k$*  [relative to an appropriate choice of basepoint],  $\Pi_{(-)}$  for the *arithmetic fundamental group* of a geometrically connected, geometrically normal, generically scheme-like  $k$ -algebraic stack of finite type “ $(-)$ ” [i.e., the étale fundamental group  $\pi_1((-))$ ], and  $\Delta_{(-)}$  for the *geometric fundamental group* of “ $(-)$ ” [i.e., the kernel of the natural surjection  $\Pi_{(-)} \rightarrow G_k$ ], then we obtain *natural cartesian diagrams*

$$\begin{array}{ccccccc} \underline{X} & \rightarrow & X & & \Pi_{\underline{X}} & \rightarrow & \Pi_X & & \Delta_{\underline{X}} & \rightarrow & \Delta_X \\ \downarrow & & \downarrow & & \downarrow & & \downarrow & & \downarrow & & \downarrow \\ \underline{C} & \rightarrow & C & & \Pi_{\underline{C}} & \rightarrow & \Pi_C & & \Delta_{\underline{C}} & \rightarrow & \Delta_C \end{array}$$

of finite étale coverings of hyperbolic orbicurves and open immersions of profinite groups. Finally, let us make the following assumption:

(\*) The natural action of  $G_k$  on  $\Delta_X^{ab} \otimes (\mathbb{Z}/l\mathbb{Z})$  [where the superscript “ab” denotes the abelianization] is *trivial*.

Next, let  $\underline{\epsilon}$  be a *nonzero cusp* of  $\underline{C}$  — i.e., a cusp that arises from a *nonzero element* of the quotient “ $Q$ ” that appears in the definition of a “hyperbolic orbicurve of type  $(1, l\text{-tors})_\pm$ ” given in [EtTh], Definition 2.1. Write  $\underline{\epsilon}^0$  for the unique “*zero cusp*” [i.e., “non-nonzero cusp”] of  $\underline{X}$ ;  $\underline{\epsilon}', \underline{\epsilon}''$  for the two cusps of  $\underline{X}$  that lie over  $\underline{\epsilon}$ ; and

$$\Delta_{\underline{X}} \rightarrow \Delta_{\underline{X}}^{ab} \otimes (\mathbb{Z}/l\mathbb{Z}) \rightarrow \Delta_{\underline{\epsilon}}$$

for the quotient of  $\Delta_X^{ab} \otimes (\mathbb{Z}/l\mathbb{Z})$  by the images of the *inertia groups of all nonzero cusps  $\neq \underline{\epsilon}', \underline{\epsilon}''$  of  $\underline{X}$* . Thus, we obtain a *natural exact sequence*

$$0 \rightarrow I_{\underline{\epsilon}'} \times I_{\underline{\epsilon}''} \rightarrow \Delta_{\underline{\epsilon}} \rightarrow \Delta_{\underline{E}} \otimes (\mathbb{Z}/l\mathbb{Z}) \rightarrow 0$$

— where we write  $\underline{E}$  for the genus one compactification of  $\underline{X}$ , and  $I_{\underline{\epsilon}'}, I_{\underline{\epsilon}''}$  for the respective images in  $\Delta_{\underline{\epsilon}}$  of the inertia groups of the cusps  $\underline{\epsilon}', \underline{\epsilon}''$  [so we have *noncanonical isomorphisms  $I_{\underline{\epsilon}'} \cong \mathbb{Z}/l\mathbb{Z} \cong I_{\underline{\epsilon}''}$* ].

Next, let us observe that  $G_k, \text{Gal}(\underline{X}/\underline{C}) (\cong \mathbb{Z}/2\mathbb{Z})$  act naturally on the above exact sequence. Write  $\iota \in \text{Gal}(\underline{X}/\underline{C})$  for the unique nontrivial element. Then  $\iota$  induces an isomorphism  $I_{\underline{\epsilon}'} \cong I_{\underline{\epsilon}''}$ ; if we use this isomorphism to identify  $I_{\underline{\epsilon}'}, I_{\underline{\epsilon}''}$ , then one verifies immediately that  $\iota$  acts on the term “ $I_{\underline{\epsilon}'} \times I_{\underline{\epsilon}''}$ ” of the above exact sequence by *switching the two factors*. Moreover, one verifies immediately that  $\iota$ 

<!-- page 38 -->
acts on  $\Delta_{\underline{E}} \otimes (\mathbb{Z}/l\mathbb{Z})$  via multiplication by  $-1$ . In particular, since  $l$  is *odd*, it follows that the action by  $\iota$  on  $\Delta_{\underline{\epsilon}}$  determines a *decomposition into eigenspaces*

$$\Delta_{\underline{\epsilon}} \xrightarrow{\sim} \Delta_{\underline{\epsilon}}^+ \times \Delta_{\underline{\epsilon}}^-$$

— i.e., where  $\iota$  acts on  $\Delta_{\underline{\epsilon}}^+$  (respectively,  $\Delta_{\underline{\epsilon}}^-$ ) by multiplication by  $+1$  (respectively,  $-1$ ). Moreover, the natural composite maps

$$I_{\underline{\epsilon}'} \hookrightarrow \Delta_{\underline{\epsilon}} \twoheadrightarrow \Delta_{\underline{\epsilon}}^+; \quad I_{\underline{\epsilon}''} \hookrightarrow \Delta_{\underline{\epsilon}} \twoheadrightarrow \Delta_{\underline{\epsilon}}^+$$

determine *isomorphisms*  $I_{\underline{\epsilon}'} \xrightarrow{\sim} \Delta_{\underline{\epsilon}}^+$ ,  $I_{\underline{\epsilon}''} \xrightarrow{\sim} \Delta_{\underline{\epsilon}}^+$ . Since the natural action of  $G_k$  on  $\Delta_{\underline{\epsilon}}$  clearly *commutes* with the action of  $\iota$ , we thus conclude that the quotient  $\Delta_{\underline{X}} \twoheadrightarrow \Delta_{\underline{\epsilon}} \twoheadrightarrow \Delta_{\underline{\epsilon}}^+$  determines quotients

$$\Pi_{\underline{X}} \twoheadrightarrow J_{\underline{X}}; \quad \Pi_{\underline{C}} \twoheadrightarrow J_{\underline{C}}$$

— where the surjections  $\Pi_{\underline{X}} \twoheadrightarrow G_k$ ,  $\Pi_{\underline{C}} \twoheadrightarrow G_k$  induce natural exact sequences  $1 \rightarrow \Delta_{\underline{\epsilon}}^+ \rightarrow J_{\underline{X}} \rightarrow G_k \rightarrow 1$ ,  $1 \rightarrow \Delta_{\underline{\epsilon}}^+ \times \text{Gal}(\underline{X}/\underline{C}) \rightarrow J_{\underline{C}} \rightarrow G_k \rightarrow 1$ ; we have a natural inclusion  $J_{\underline{X}} \hookrightarrow J_{\underline{C}}$ .

Next, let us consider the cusp “ $2\underline{\epsilon}$ ” of  $\underline{C}$  — i.e., the cusp whose inverse images in  $\underline{X}$  correspond to the points of  $\underline{E}$  obtained by multiplying  $\underline{\epsilon}'$ ,  $\underline{\epsilon}''$  by 2, relative to the group law of the elliptic curve determined by the pair  $(\underline{X}, \underline{\epsilon}^0)$ . Since  $2 \neq \pm 1 \pmod{l}$  [a consequence of our assumption that  $l \geq 5$ ], it follows that the *decomposition group* associated to this cusp “ $2\underline{\epsilon}$ ” determines a *section*

$$\sigma : G_k \rightarrow J_{\underline{C}}$$

of the natural surjection  $J_{\underline{C}} \twoheadrightarrow G_k$ . Here, we note that although, a priori,  $\sigma$  is only determined by  $2\underline{\epsilon}$  up to composition with an inner automorphism of  $J_{\underline{C}}$  determined by an element of  $\Delta_{\underline{\epsilon}}^+ \times \text{Gal}(\underline{X}/\underline{C})$ , in fact, since [in light of the assumption (\*)] the natural [outer] action of  $G_k$  on  $\Delta_{\underline{\epsilon}}^+ \times \text{Gal}(\underline{X}/\underline{C})$  is *trivial*, we conclude that  $\sigma$  is *completely determined* by  $2\underline{\epsilon}$ , and that the subgroup  $\text{Im}(\sigma) \subseteq J_{\underline{C}}$  determined by the image of  $\sigma$  is *normal* in  $J_{\underline{C}}$ . Moreover, by considering the decomposition groups associated to the cusps of  $\underline{X}$  lying over  $2\underline{\epsilon}$ , we conclude that  $\text{Im}(\sigma)$  lies inside the subgroup  $J_{\underline{X}} \subseteq J_{\underline{C}}$ . Thus, the subgroups  $\text{Im}(\sigma) \subseteq J_{\underline{X}}$ ,  $\text{Im}(\sigma) \times \text{Gal}(\underline{X}/\underline{C}) \subseteq J_{\underline{C}}$  determine [the horizontal arrows in] *cartesian diagrams*

$$\begin{array}{ccccccc} \underline{X} & \rightarrow & \underline{X} & \Pi_{\underline{X}} & \rightarrow & \Pi_{\underline{X}} & \Delta_{\underline{X}} & \rightarrow & \Delta_{\underline{X}} \\ \downarrow & & \downarrow & \downarrow & & \downarrow & \downarrow & & \downarrow \\ \underline{C} & \rightarrow & \underline{C} & \Pi_{\underline{C}} & \rightarrow & \Pi_{\underline{C}} & \Delta_{\underline{C}} & \rightarrow & \Delta_{\underline{C}} \end{array}$$

of *finite étale cyclic coverings* of hyperbolic orbicurves and open immersions [with normal image] of profinite groups; we have  $\text{Gal}(\underline{C}/\underline{C}) \cong \mathbb{Z}/l\mathbb{Z}$ ,  $\text{Gal}(\underline{X}/\underline{C}) \cong \mathbb{Z}/2\mathbb{Z}$ , and  $\text{Gal}(\underline{X}/\underline{C}) \xrightarrow{\sim} \text{Gal}(\underline{X}/\underline{C}) \times \text{Gal}(\underline{C}/\underline{C}) \cong \mathbb{Z}/2l\mathbb{Z}$ .

**Definition 1.1.** We shall refer to a hyperbolic orbicurve over  $k$  that arises, up to isomorphism, as the hyperbolic orbicurve  $\underline{X}$  (respectively,  $\underline{C}$ ) constructed above for some choice of  $l$ ,  $\underline{\epsilon}$  as being *of type  $(1, l\text{-tors})$*  (respectively,  $(1, l\text{-tors})_{\pm}$ ).

<!-- page 39 -->
**Remark 1.1.1.** The arrow “ $\rightarrow$ ” in the notation “ $\underline{X}$ ”, “ $\underline{C}$ ”, “ $(1, l\text{-tors})\pm$ ”, “ $(1, l\text{-tors})\pm$ ” may be thought of as denoting the “*archimedean, ordered labels* 1, 2, ...” — i.e., determined by the *choice of  $\underline{\epsilon}!$*  — on the  $\{\pm 1\}$ -orbits of elements of the quotient “ $Q$ ” that appears in the definition of a “hyperbolic orbicurve of type  $(1, l\text{-tors})\pm$ ” given in [EtTh], Definition 2.1.

**Remark 1.1.2.** We observe that  $\underline{X}$ ,  $\underline{C}$  are *completely determined, up to  $k$ -isomorphism, by the data  $(X/k, \underline{C}, \underline{\epsilon})$* .

**Corollary 1.2. (Characteristic Nature of Coverings)** *Suppose that  $k$  is an NF or an MLF. Then there exists a **functorial group-theoretic algorithm** [cf. [AbsTopIII], Remark 1.9.8, for more on the meaning of this terminology] to reconstruct*

$$\Pi_{\underline{X}}, \Pi_{\underline{C}}, \Pi_{\underline{C}} \text{ (respectively, } \Pi_{\underline{C}})$$

*together with the conjugacy classes of the decomposition group(s) determined by the set(s) of cusps  $\{\underline{\epsilon}', \underline{\epsilon}''\}; \{\underline{\epsilon}\}$  (respectively,  $\{\underline{\epsilon}\}$ ) from  $\Pi_{\underline{X}}$  (respectively,  $\Pi_{\underline{C}}$ ). Here, the asserted functoriality is with respect to isomorphisms of topological groups; we reconstruct  $\Pi_{\underline{X}}, \Pi_{\underline{C}}, \Pi_{\underline{C}}$  (respectively,  $\Pi_{\underline{C}}$ ) as a subgroup of  $\text{Aut}(\Pi_{\underline{X}})$  (respectively,  $\text{Aut}(\Pi_{\underline{C}})$ ).*

*Proof.* For simplicity, we consider the non-resp'd case; the resp'd case is entirely similar [but slightly easier]. The argument is similar to the arguments applied in [EtTh], Proposition 1.8; [EtTh], Proposition 2.4. First, we recall that  $\Pi_{\underline{X}}$ ,  $\Pi_{\underline{X}}$ , and  $\Pi_{\underline{C}}$  are *slim* [cf., e.g., [AbsTopI], Proposition 2.3, (ii)], hence *embed naturally* into  $\text{Aut}(\Pi_{\underline{X}})$ , and that one may recover the subgroup  $\Delta_{\underline{X}} \subseteq \Pi_{\underline{X}}$  via the algorithms of [AbsTopI], Theorem 2.6, (v), (vi). Next, we recall that the algorithms of [AbsTopII], Corollary 3.3, (i), (ii) — which are applicable in light of [AbsTopI], Example 4.8 — allow one to reconstruct  $\Pi_{\underline{C}}$  [together with the natural inclusion  $\Pi_{\underline{X}} \hookrightarrow \Pi_{\underline{C}}$ ], as well as the subgroups  $\Delta_{\underline{X}} \subseteq \Delta_{\underline{C}} \subseteq \Pi_{\underline{C}}$ . In particular,  $l$  may be recovered via the formula  $l^2 = [\Delta_{\underline{X}} : \Delta_{\underline{X}}] \cdot [\Delta_{\underline{X}} : \Delta_{\underline{X}}] = [\Delta_{\underline{X}} : \Delta_{\underline{X}}] = [\Delta_{\underline{C}} : \Delta_{\underline{X}}]/2$ . Next, let us set  $H \stackrel{\text{def}}{=} \text{Ker}(\Delta_{\underline{X}} \rightarrow \Delta_{\underline{X}}^{\text{ab}} \otimes (\mathbb{Z}/l\mathbb{Z}))$ . Then  $\Pi_{\underline{X}} \subseteq \Pi_{\underline{C}}$  may be recovered via the [easily verified] equality of subgroups  $\Pi_{\underline{X}} = \Pi_{\underline{X}} \cdot H$ . The conjugacy classes of the decomposition groups of  $\underline{\epsilon}^0$ ,  $\underline{\epsilon}'$ ,  $\underline{\epsilon}''$  in  $\Pi_{\underline{X}}$  may be recovered as the *decomposition groups of cusps* [cf. [AbsTopI], Lemma 4.5, as well as Remark 1.2.2, (ii), below] whose image in  $\text{Gal}(\underline{X}/\underline{X}) = \Pi_{\underline{X}}/\Pi_{\underline{X}}$  is *nontrivial*. Next, to reconstruct  $\Pi_{\underline{C}} \subseteq \Pi_{\underline{C}}$ , it suffices to reconstruct the *splitting* of the surjection  $\text{Gal}(\underline{X}/C) = \Pi_{\underline{C}}/\Pi_{\underline{X}} \rightarrow \Pi_{\underline{C}}/\Pi_{\underline{X}} = \text{Gal}(X/C)$  determined by  $\text{Gal}(\underline{X}/C) = \Pi_{\underline{C}}/\Pi_{\underline{X}}$ ; but [since  $l$  is *prime to 3!*] this splitting may be characterized [group-theoretically!] as the unique splitting that stabilizes the collection of conjugacy classes of subgroups of  $\Pi_{\underline{X}}$  determined by the decomposition groups of  $\underline{\epsilon}^0$ ,  $\underline{\epsilon}'$ ,  $\underline{\epsilon}''$ . Now  $\Pi_{\underline{C}} \subseteq \Pi_{\underline{C}}$  may be reconstructed by applying the observation that  $(\mathbb{Z}/2\mathbb{Z} \cong) \text{Gal}(\underline{X}/\underline{C}) \subseteq \text{Gal}(\underline{X}/C)$  ( $\cong \mathbb{Z}/2l\mathbb{Z}$ ) is the *unique maximal subgroup of odd index*. Finally, the conjugacy classes of the decomposition groups of  $\underline{\epsilon}'$ ,  $\underline{\epsilon}''$  in  $\Pi_{\underline{X}}$  may be recovered as the *decomposition groups of cusps* [cf. [AbsTopI], Lemma 4.5, as well as Remark 1.2.2, (ii), below] whose image in  $\text{Gal}(\underline{X}/\underline{X}) = \Pi_{\underline{X}}/\Pi_{\underline{X}}$  is *nontrivial*, but which are *not fixed* [up to

<!-- page 40 -->
conjugacy] by the outer action of  $\text{Gal}(\underline{X}/\underline{C}) = \Pi_{\underline{C}}/\Pi_{\underline{X}}$  on  $\Pi_{\underline{X}}$ . This completes the proof of Corollary 1.2.  $\circ$ 

**Remark 1.2.1.** It follows immediately from Corollary 1.2 that

$$\text{Aut}_k(\underline{X}) = \text{Gal}(\underline{X}/\underline{C}) (\cong \mathbb{Z}/2l\mathbb{Z}); \quad \text{Aut}_k(\underline{C}) = \text{Gal}(\underline{C}/\underline{C}) (\cong \mathbb{Z}/l\mathbb{Z})$$

[cf. [EtTh], Remark 2.6.1].

**Remark 1.2.2.** The group-theoretic algorithm for reconstructing the *decomposition groups of cusps* given [AbsTopI], Lemma 4.5 — which is based on the argument given in the proof of [AbsAnab], Lemma 1.3.9 — contains *some minor, inessential inaccuracies*. In light of the *importance* of this group-theoretic algorithm for the theory of the present series of papers, we thus pause to discuss how these inaccuracies may be amended.

(i) The final portion [beginning with the *third sentence*] of the *second paragraph* of the proof of [AbsAnab], Lemma 1.3.9, should be replaced by the following text:

Since  $r_i$  may be recovered group-theoretically, given any finite étale coverings

$$Z_i \rightarrow V_i \rightarrow X_i$$

such that  $Z_i$  is *cyclic* [hence *Galois*], of degree a *power of  $l$* , over  $V_i$ , one may determine group-theoretically whether or not  $Z_i \rightarrow V_i$  is *totally ramified* [i.e., at some point of  $Z_i$ ], since this condition is easily verified to be equivalent to the condition that the covering  $Z_i \rightarrow V_i$  admit a *factorization*  $Z_i \rightarrow W_i \rightarrow V_i$ , where  $W_i \rightarrow V_i$  is finite étale of degree  $l$ , and  $r_{W_i} < l \cdot r_{V_i}$ . Moreover, this group-theoreticity of the condition that a cyclic covering be *totally ramified* extends immediately to the case of *pro- $l$*  cyclic coverings  $Z_i \rightarrow V_i$ . Thus, by Lemma 1.3.7, we conclude that the *inertia groups of cusps in  $(\Delta_{X_i})^{(l)}$*  [i.e., the maximal pro- $l$  quotient of  $\Delta_{X_i}$ ] may be characterized [*group-theoretically!*] as the maximal subgroups of  $(\Delta_{X_i})^{(l)}$  that correspond to [profinite] coverings satisfying this condition.

(ii) The final portion [beginning with the *third sentence*] of the statement of [AbsTopI], Lemma 4.5, (iv), should be replaced by the following text:

*Then the decomposition groups of cusps  $\subseteq H^*$  may be characterized [“**group-theoretically**”] as the maximal closed subgroups  $I \subseteq H^*$  isomorphic to  $\mathbb{Z}_l$  which satisfy the following condition: We have*

$$d_{\chi_G^{\text{cyclo}}}((I^l \cdot J)^{\text{ab}} \otimes \mathbb{Q}_l) + 1 < l \cdot \{d_{\chi_G^{\text{cyclo}}}((I \cdot J)^{\text{ab}} \otimes \mathbb{Q}_l) + 1\}$$

[i.e., “the covering of curves corresponding to  $J \subseteq I \cdot J$  is **totally ramified** at some cusp”] for every characteristic open subgroup  $J \subseteq H^*$  such that  $J \neq I \cdot J$ .

**Remark 1.2.3.** The minor, inessential inaccuracies in the group-theoretic algorithms of [AbsAnab], Lemma 1.3.9; [AbsTopI], Lemma 4.5, that were discussed

<!-- page 41 -->
in Remark 1.2.2 are closely related to certain *minor, inessential inaccuracies* in the theory of [CombGC]. Thus, it is of interest, in the context of the discussion of Remark 1.2.2, to pause to discuss how these inaccuracies may be amended. These inaccuracies arise in the arguments applied in [CombGC], Definition 1.4, (v), (vi), and [CombGC], Remarks 1.4.2, 1.4.3, and 1.4.4, to prove [CombGC], Theorem 1.6. These arguments are formulated in a somewhat confusing way and should be modified as follows:

(i) First of all, we remark that in [CombGC], as well as in the following discussion, a “*Galois*” finite étale covering is to be understood as being *connected*.

(ii) In the *second sentence* of [CombGC], Definition 1.4, (v), the *cuspidal* and *nodal* cases of the notion of a *purely totally ramified* covering are in fact *unnecessary* and *may be deleted*. Also, the terminology introduced in [CombGC], Definition 1.4, (vi), concerning finite étale coverings that *descend* is *unnecessary* and *may be deleted*.

(iii) The text of [CombGC], Remark 1.4.2, should be replaced by the following text:

Let  $\mathcal{G}' \rightarrow \mathcal{G}$  be a Galois finite étale covering of degree a *positive power of  $l$* , where  $\mathcal{G}$  is of pro- $\Sigma$  PSC-type,  $\Sigma = \{l\}$ . Then one verifies immediately that, if we assume further that the covering  $\mathcal{G}' \rightarrow \mathcal{G}$  is *cyclic*, then  $\mathcal{G}' \rightarrow \mathcal{G}$  is *cuspidally totally ramified* if and only if the inequality

$$\underline{r}(\mathcal{G}'') < l \cdot \underline{r}(\mathcal{G})$$

— where we write  $\mathcal{G}' \rightarrow \mathcal{G}'' \rightarrow \mathcal{G}$  for the *unique* [up to isomorphism] *factorization* of the finite étale covering  $\mathcal{G}' \rightarrow \mathcal{G}$  as a composite of finite étale coverings such that  $\mathcal{G}'' \rightarrow \mathcal{G}$  is of degree  $l$  — is satisfied. Suppose further that  $\mathcal{G}' \rightarrow \mathcal{G}$  is a [*not necessarily cyclic!*]  $\Pi_{\mathcal{G}}^{\text{unr}}$ -covering [so  $\underline{n}(\mathcal{G}') = \deg(\mathcal{G}'/\mathcal{G}) \cdot \underline{n}(\mathcal{G})$ ]. Then one verifies immediately that  $\mathcal{G}' \rightarrow \mathcal{G}$  is *verticially purely totally ramified* if and only if the equality

$$\underline{i}(\mathcal{G}') = \deg(\mathcal{G}'/\mathcal{G}) \cdot (\underline{i}(\mathcal{G}) - 1) + 1$$

is satisfied. Also, we observe that this last inequality is equivalent to the following equality involving the expression “ $\underline{i}(\dots) - \underline{n}(\dots)$ ” [cf. Remark 1.1.3]:

$$\underline{i}(\mathcal{G}') - \underline{n}(\mathcal{G}') = \deg(\mathcal{G}'/\mathcal{G}) \cdot (\underline{i}(\mathcal{G}) - \underline{n}(\mathcal{G}) - 1) + 1$$

(iv) The text of [CombGC], Remark 1.4.3, should be replaced by the following text:

Suppose that  $\mathcal{G}$  is of pro- $\Sigma$  PSC-type,  $\Sigma = \{l\}$ . Then one verifies immediately that the *cuspidal edge-like subgroups* of  $\Pi_{\mathcal{G}}$  may be *characterized* as the *maximal* [cf. Proposition 1.2, (i)] closed subgroups  $A \subseteq \Pi_{\mathcal{G}}$  isomorphic to  $\mathbb{Z}_l$  which satisfy the following *condition*:

for every characteristic open subgroup  $\Pi_{\mathcal{G}'} \subseteq \Pi_{\mathcal{G}}$ , if we write  $\mathcal{G}' \rightarrow \mathcal{G}'' \rightarrow \mathcal{G}$  for the finite étale coverings corresponding to

<!-- page 42 -->
 $\Pi_{\mathcal{G}'} \subseteq \Pi_{\mathcal{G}''} \stackrel{\text{def}}{=} A \cdot \Pi_{\mathcal{G}'} \subseteq \Pi_{\mathcal{G}}$ , then the *cyclic* finite étale covering  $\mathcal{G}' \rightarrow \mathcal{G}''$  is *cuspidally totally ramified*.

[Indeed, the *necessity* of this *characterization* is immediate from the definitions; the *sufficiency* of this *characterization* follows by observing that since the set of cusps of a finite étale covering of  $\mathcal{G}$  is always *finite*, the above *condition* implies that there exists a *compatible system of cusps* of the various  $\mathcal{G}'$  that arise, each of which is *stabilized* by the action of  $A$ .] On the other hand, in order to characterize the *unramified vertical subgroups* of  $\Pi_{\mathcal{G}}^{\text{unr}}$ , it suffices — by considering *stabilizers* of *vertices* of underlying semi-graphs of finite étale  $\Pi_{\mathcal{G}}^{\text{unr}}$ -coverings of  $\mathcal{G}$  — to give a *functorial characterization* of the *set of vertices* of  $\mathcal{G}$  [i.e., which may also be applied to finite étale  $\Pi_{\mathcal{G}}^{\text{unr}}$ -coverings of  $\mathcal{G}$ ]. This may be done, for *sturdy*  $\mathcal{G}$ , as follows. Write  $M_{\mathcal{G}}^{\text{unr}}$  for the *abelianization* of  $\Pi_{\mathcal{G}}^{\text{unr}}$ . For each vertex  $v$  of the underlying semi-graph  $\mathbb{G}$  of  $\mathcal{G}$ , write  $M_{\mathcal{G}}^{\text{unr}}[v] \subseteq M_{\mathcal{G}}^{\text{unr}}$  for the image of the  $\Pi_{\mathcal{G}}^{\text{unr}}$ -conjugacy class of unramified vertical subgroups of  $\Pi_{\mathcal{G}}^{\text{unr}}$  associated to  $v$ . Then one verifies immediately, by *constructing suitable abelian  $\Pi_{\mathcal{G}}^{\text{unr}}$ -coverings* of  $\mathcal{G}$  via suitable *gluing* operations [i.e., as in the proof of Proposition 1.2], that the inclusions  $M_{\mathcal{G}}^{\text{unr}}[v] \subseteq M_{\mathcal{G}}^{\text{unr}}$  determine a *split injection*

$$\bigoplus_v M_{\mathcal{G}}^{\text{unr}}[v] \hookrightarrow M_{\mathcal{G}}^{\text{unr}}$$

[where  $v$  ranges over the vertices of  $\mathbb{G}$ ], whose image we denote by  $M_{\mathcal{G}}^{\text{unr-vert}} \subseteq M_{\mathcal{G}}^{\text{unr}}$ . Now we consider *elementary abelian quotients*

$$\phi : M_{\mathcal{G}}^{\text{unr}} \rightarrow Q$$

— i.e., where  $Q$  is an *elementary abelian group*. We *identify* such quotients whenever their *kernels coincide* and *order* such quotients by means of the relation of “*domination*” [i.e., inclusion of kernels]. Then one verifies immediately that such a quotient  $\phi : M_{\mathcal{G}}^{\text{unr}} \rightarrow Q$  corresponds to a *verticially purely totally ramified* covering of  $\mathcal{G}$  if and only if there exists a vertex  $v$  of  $\mathbb{G}$  such that  $\phi(M_{\mathcal{G}}^{\text{unr}}[v]) = Q$ ,  $\phi(M_{\mathcal{G}}^{\text{unr}}[v']) = 0$  for all vertices  $v' \neq v$  of  $\mathbb{G}$ . In particular, one concludes immediately that

the elementary abelian quotients  $\phi : M_{\mathcal{G}}^{\text{unr}} \rightarrow Q$  whose restriction to  $M_{\mathcal{G}}^{\text{unr-vert}}$  surjects onto  $Q$  and has the same kernel as the quotient

$$M_{\mathcal{G}}^{\text{unr-vert}} \rightarrow M_{\mathcal{G}}^{\text{unr}}[v] \rightarrow M_{\mathcal{G}}^{\text{unr}}[v] \otimes \mathbb{F}_l$$

— where the first “ $\rightarrow$ ” is the natural projection; the second “ $\rightarrow$ ” is given by reduction modulo  $l$  — may be characterized as the *maximal quotients* [i.e., relative to the relation of domination] among those elementary abelian quotients of  $M_{\mathcal{G}}^{\text{unr}}$  that correspond to *verticially purely totally ramified* coverings of  $\mathcal{G}$ .

Thus, since  $\mathcal{G}$  is *sturdy*, the *set of vertices* of  $\mathcal{G}$  may be characterized as the *set of [nontrivial!] quotients*  $M_{\mathcal{G}}^{\text{unr-vert}} \rightarrow M_{\mathcal{G}}^{\text{unr}}[v] \otimes \mathbb{F}_l$ .

<!-- page 43 -->
(v) The text of [CombGC], Remark 1.4.4, should be replaced by the following text:

Suppose that  $\mathcal{G}$  is of pro- $\Sigma$  PSC-type, where  $\Sigma = \{l\}$ , and that  $\mathcal{G}$  is *noncuspidal*. Then, in the spirit of the *cuspidal* portion of Remark 1.4.3, we observe the following: One verifies immediately that the *nodal edge-like subgroups* of  $\Pi_{\mathcal{G}}$  may be *characterized* as the *maximal* [cf. Proposition 1.2, (i)] closed subgroups  $A \subseteq \Pi_{\mathcal{G}}$  isomorphic to  $\mathbb{Z}_l$  which satisfy the following *condition*:

for every characteristic open subgroup  $\Pi_{\mathcal{G}'} \subseteq \Pi_{\mathcal{G}}$ , if we write  $\mathcal{G}' \rightarrow \mathcal{G}'' \rightarrow \mathcal{G}$  for the finite étale coverings corresponding to  $\Pi_{\mathcal{G}'} \subseteq \Pi_{\mathcal{G}''} \stackrel{\text{def}}{=} A \cdot \Pi_{\mathcal{G}'} \subseteq \Pi_{\mathcal{G}}$ , then the *cyclic* finite étale covering  $\mathcal{G}' \rightarrow \mathcal{G}''$  is *nodally totally ramified*.

Here, we note further that [one verifies immediately that] the finite étale covering  $\mathcal{G}' \rightarrow \mathcal{G}''$  is *nodally totally ramified* if and only if it is *module-wise nodal*.

(vi) The text of the *second paragraph* of the proof of [CombGC], Theorem 1.6, should be replaced by the following text [which may be thought as being appended to the end of the *first paragraph* of the proof of [CombGC], Theorem 1.6]:

Then the fact that  $\alpha$  is *group-theoretically cuspidal* follows formally from the characterization of *cuspidal edge-like subgroups* given in Remark 1.4.3 and the characterization of *cuspidally totally ramified cyclic* finite étale coverings given in Remark 1.4.2.

(vii) The text of the *final paragraph* of the proof of [CombGC], Theorem 1.6, should be replaced by the following text [which may be thought of as a sort of “*easy version*” of the argument given in the proof of the implication “(iii)  $\implies$  (i)” of [CbTpII], Proposition 1.5]:

Finally, we consider assertion (iii). *Sufficiency* is immediate. On the other hand, *necessity* follows formally from the characterization of *unramified vertical subgroups* given in Remark 1.4.3 and the characterization of *verticially purely totally ramified* finite étale coverings given in Remark 1.4.2.

<!-- page 44 -->
## Section 2: Complements on Tempered Coverings

In the present §2, we discuss certain routine complements — which will be of use in the present series of papers — to the theory of *tempered coverings of graphs of anabelioids*, as developed in [SemiAnbd], §3 [cf. also the closely related theory of [CombGC]].

Let  $\Sigma, \hat{\Sigma}$  be *nonempty sets of prime numbers* such that  $\Sigma \subseteq \hat{\Sigma}$ ;

$$\mathcal{G}$$

a *semi-graph of anabelioids of pro- $\Sigma$  PSC-type* [cf. [CombGC], Definition 1.1, (i)], whose underlying semi-graph we denote by  $\mathbb{G}$ . Write  $\Pi_{\mathcal{G}}^{\text{tp}}$  for the *tempered fundamental group* of  $\mathcal{G}$  [cf. the discussion preceding [SemiAnbd], Proposition 3.6, as well as Remark 2.5.3, (i), (T6), of the present paper] and  $\hat{\Pi}_{\mathcal{G}}$  for the *pro- $\hat{\Sigma}$*  [i.e., maximal pro- $\hat{\Sigma}$  quotient of the profinite] *fundamental group* of  $\mathcal{G}$  [cf. the discussion preceding [SemiAnbd], Definition 2.2] — both taken with respect to appropriate choices of basepoints. Thus, since discrete free groups of finite rank inject into their pro- $l$  completions for any prime number  $l$  [cf., e.g., [RZ], Proposition 3.3.15], it follows that we have a *natural injection* [cf. [SemiAnbd], Proposition 3.6, (iii), as well as Remark 2.5.3, (ii), (E7), of the present paper, when  $\hat{\Sigma} = \mathfrak{Primes}$ ; the proof in the case of arbitrary  $\hat{\Sigma}$  is entirely similar]

$$\Pi_{\mathcal{G}}^{\text{tp}} \hookrightarrow \hat{\Pi}_{\mathcal{G}}$$

that we shall use to regard  $\Pi_{\mathcal{G}}^{\text{tp}}$  as a *subgroup* of  $\hat{\Pi}_{\mathcal{G}}$  and  $\hat{\Pi}_{\mathcal{G}}$  as the *pro- $\hat{\Sigma}$  completion* of  $\Pi_{\mathcal{G}}^{\text{tp}}$ .

Next, let

$$\mathcal{H}$$

be the semi-graph of anabelioids associated to a **connected** *sub-semi-graph*  $\mathbb{H} \subseteq \mathbb{G}$ . One verifies immediately that the *restriction* of  $\mathcal{H}$  to the *maximal subgraph* [cf. the discussion at the beginning of [SemiAnbd], §1] of  $\mathbb{H}$  *coincides* with the restriction to the maximal subgraph of the underlying semi-graph of some semi-graph of anabelioids of pro- $\Sigma$  PSC-type. That is to say, roughly speaking, up to the possible omission of some of the cuspidal edges,  $\mathcal{H}$  “is” a semi-graph of anabelioids of pro- $\Sigma$  PSC-type. In particular, since the omission of cuspidal edges clearly does not affect either the tempered or pro- $\hat{\Sigma}$  fundamental groups, we shall apply the notation introduced above for “ $\mathcal{G}$ ” to  $\mathcal{H}$ . We thus obtain a *natural commutative diagram*

$$\begin{array}{ccc} \Pi_{\mathcal{H}}^{\text{tp}} & \longrightarrow & \hat{\Pi}_{\mathcal{H}} \\ \downarrow & & \downarrow \\ \Pi_{\mathcal{G}}^{\text{tp}} & \longrightarrow & \hat{\Pi}_{\mathcal{G}} \end{array}$$

of *[outer] inclusions* [cf. [SemiAnbd], Proposition 2.5, (i), when  $\hat{\Sigma} = \mathfrak{Primes}$ ; in light of the well-known structure of fundamental groups of hyperbolic Riemann surfaces of finite type, a similar proof may be given in the case of arbitrary  $\hat{\Sigma}$ , i.e.,

<!-- page 45 -->
by considering successive composites of finite étale Galois coverings that restrict to *trivial coverings* over the closed edges and finite étale abelian [Galois] coverings obtained by *gluing* together suitable *abelian coverings*] of topological groups, which we shall use to regard all of the groups in the diagram as subgroups of  $\hat{\Pi}_{\mathcal{G}}$ . In particular, one may think of  $\Pi_{\mathcal{H}}^{\text{tp}}$  (respectively,  $\hat{\Pi}_{\mathcal{H}}$ ) as the *decomposition subgroup* in  $\Pi_{\mathcal{G}}^{\text{tp}}$  (respectively,  $\hat{\Pi}_{\mathcal{G}}$ ) [which is well-defined up to  $\Pi_{\mathcal{G}}^{\text{tp}}$ - (respectively,  $\hat{\Pi}_{\mathcal{G}}$ -)conjugacy] associated to the sub-semi-graph  $\mathcal{H}$ .

The following result is the *central technical result* underlying the theory of the present §2.

**Proposition 2.1. (Profinite Conjugates of Nontrivial Compact Subgroups)** *In the notation of the above discussion, let  $\Lambda \subseteq \Pi_{\mathcal{G}}^{\text{tp}}$  be a nontrivial compact subgroup,  $\gamma \in \hat{\Pi}_{\mathcal{G}}$  an element such that  $\gamma \cdot \Lambda \cdot \gamma^{-1} \subseteq \Pi_{\mathcal{G}}^{\text{tp}}$  [or, equivalently,  $\Lambda \subseteq \gamma^{-1} \cdot \Pi_{\mathcal{G}}^{\text{tp}} \cdot \gamma$ ]. Then  $\gamma \in \Pi_{\mathcal{G}}^{\text{tp}}$ .*

*Proof.* Write  $\hat{\Gamma}$  for the “pro- $\hat{\Sigma}$  semi-graph” associated to the *universal pro- $\hat{\Sigma}$  étale covering* of  $\mathcal{G}$  [i.e., the covering corresponding to the subgroup  $\{1\} \subseteq \hat{\Pi}_{\mathcal{G}}$ ];  $\Gamma^{\text{tp}}$  for the “pro-semi-graph” associated to the *universal tempered covering* of  $\mathcal{G}$  [i.e., the covering corresponding to the subgroup  $\{1\} \subseteq \Pi_{\mathcal{G}}^{\text{tp}}$ ]. Thus, we have a natural dense map  $\Gamma^{\text{tp}} \rightarrow \hat{\Gamma}$ . Let us refer to a [“pro-”]vertex of  $\hat{\Gamma}$  that occurs as the image of a [“pro-”]vertex of  $\Gamma^{\text{tp}}$  as *tempered*. Since  $\Lambda, \gamma \cdot \Lambda \cdot \gamma^{-1}$  are *compact* subgroups of  $\Pi_{\mathcal{G}}^{\text{tp}}$ , it follows from [SemiAnbd], Theorem 3.7, (iii) [cf. also [SemiAnbd], Example 3.10, as well as Remark 2.5.3, (ii), (E7), of the present paper], that there exist *verticial subgroups*  $\Lambda', \Lambda'' \subseteq \Pi_{\mathcal{G}}^{\text{tp}}$  such that  $\Lambda \subseteq \Lambda', \gamma \cdot \Lambda \cdot \gamma^{-1} \subseteq \Lambda''$ . Thus,  $\Lambda', \Lambda''$  correspond to *tempered vertices*  $v', v''$  of  $\hat{\Gamma}$ ;  $\{1\} \neq \gamma \cdot \Lambda \cdot \gamma^{-1} \subseteq \gamma \cdot \Lambda' \cdot \gamma^{-1}$ , so  $(\gamma \cdot \Lambda' \cdot \gamma^{-1}) \cap \Lambda'' \neq \{1\}$ . Since  $\Lambda'', \gamma \cdot \Lambda' \cdot \gamma^{-1}$  are both vertical subgroups of  $\hat{\Pi}_{\mathcal{G}}$ , it thus follows either from [AbsTopII], Proposition 1.3, (iv), or from [NodNon], Proposition 3.9, (i), that the corresponding vertices  $v'', (v')^{\gamma}$  of  $\hat{\Gamma}$  are either *equal* or *adjacent*. In particular, since  $v''$  is *tempered*, we thus conclude that  $(v')^{\gamma}$  is *tempered*. Thus,  $v', (v')^{\gamma}$  are tempered, so  $\gamma \in \Pi_{\mathcal{G}}^{\text{tp}}$ , as desired.  $\circ$ 

Next, relative to the notation “ $C$ ”, “ $N$ ” and related terminology concerning *commensurators* and *normalizers* discussed, for instance, in [SemiAnbd], §0; [CombGC], §0, we have the following result.

**Proposition 2.2. (Commensurators of Decomposition Subgroups Associated to Sub-semi-graphs)** *In the notation of the above discussion,  $\hat{\Pi}_{\mathcal{H}}$  (respectively,  $\Pi_{\mathcal{H}}^{\text{tp}}$ ) is commensurably terminal in  $\hat{\Pi}_{\mathcal{G}}$  (respectively,  $\hat{\Pi}_{\mathcal{G}}$  [hence, also in  $\Pi_{\mathcal{G}}^{\text{tp}}$ ]). In particular,  $\Pi_{\mathcal{G}}^{\text{tp}}$  is commensurably terminal in  $\hat{\Pi}_{\mathcal{G}}$ .*

*Proof.* First, let us observe that by allowing, in Proposition 2.1,  $\Lambda$  to range over the open subgroups of any vertical [hence, in particular, *nontrivial compact!*] subgroup of  $\Pi_{\mathcal{G}}^{\text{tp}}$ , we conclude from Proposition 2.1 that

$$\Pi_{\mathcal{G}}^{\text{tp}} \text{ is commensurably terminal in } \hat{\Pi}_{\mathcal{G}}$$

<!-- page 46 -->
— cf. Remark 2.2.2 below. In particular, by applying this fact to  $\mathcal{H}$  [cf. the discussion preceding Proposition 2.1], we conclude that  $\Pi_{\mathcal{H}}^{\text{tp}}$  is *commensurably terminal* in  $\widehat{\Pi}_{\mathcal{H}}$ . Next, let us observe that it is immediate from the definitions that

$$\Pi_{\mathcal{H}}^{\text{tp}} \subseteq C_{\Pi_{\mathcal{G}}^{\text{tp}}}(\Pi_{\mathcal{H}}^{\text{tp}}) \subseteq C_{\widehat{\Pi}_{\mathcal{G}}}(\Pi_{\mathcal{H}}^{\text{tp}}) \subseteq C_{\widehat{\Pi}_{\mathcal{G}}}(\widehat{\Pi}_{\mathcal{H}})$$

[where we think of  $\widehat{\Pi}_{\mathcal{H}}$ ,  $\widehat{\Pi}_{\mathcal{G}}$ , respectively, as the pro- $\widehat{\Sigma}$  completions of  $\Pi_{\mathcal{H}}^{\text{tp}}$ ,  $\Pi_{\mathcal{G}}^{\text{tp}}$ ]. On the other hand, by the evident pro- $\widehat{\Sigma}$  analogue of [SemiAnbd], Corollary 2.7, (i) [cf. also the argument involving *gluing of abelian coverings* in the discussion preceding Proposition 2.1], we have  $C_{\widehat{\Pi}_{\mathcal{G}}}(\widehat{\Pi}_{\mathcal{H}}) = \widehat{\Pi}_{\mathcal{H}}$ . Thus, by the *commensurable terminality* of  $\Pi_{\mathcal{H}}^{\text{tp}}$  in  $\widehat{\Pi}_{\mathcal{H}}$ , we conclude that

$$\Pi_{\mathcal{H}}^{\text{tp}} \subseteq C_{\widehat{\Pi}_{\mathcal{G}}}(\Pi_{\mathcal{H}}^{\text{tp}}) \subseteq C_{\widehat{\Pi}_{\mathcal{H}}}(\Pi_{\mathcal{H}}^{\text{tp}}) = \Pi_{\mathcal{H}}^{\text{tp}}$$

— as desired.  $\circ$ 

**Remark 2.2.1.** It follows immediately from the theory of [SemiAnbd] [cf., e.g., [SemiAnbd], Corollary 2.7, (i)] that, in fact, Propositions 2.1 and 2.2 can be proven for much more general semi-graphs of anabelioids  $\mathcal{G}$  than the sort of  $\mathcal{G}$  that appears in the above discussion. We leave the routine details of such generalizations to the interested reader.

**Remark 2.2.2.** Recall that when  $\widehat{\Sigma} = \mathfrak{Primes}$ , the fact that

$$\Pi_{\mathcal{G}}^{\text{tp}} \text{ is } \text{normally terminal} \text{ in } \widehat{\Pi}_{\mathcal{G}}$$

may also be derived from the fact that any nonabelian finitely generated free group is *normally terminal* [cf. [André], Lemma 3.2.1; [SemiAnbd], Lemma 6.1, (i)] in its profinite completion. In particular, the proof of the commensurable terminality of  $\Pi_{\mathcal{G}}^{\text{tp}}$  in  $\widehat{\Pi}_{\mathcal{G}}$  that is given in the proof of Proposition 2.2 may be thought of as a *new proof* of this normal terminality that *does not require one to invoke* [André], Lemma 3.2.1, which is essentially an immediate consequence of the rather difficult *conjugacy separability* result given in [Stb1], Theorem 1. This relation of Proposition 2.1 to the theory of [Stb1] is interesting in light of the *discrete analogue* given in Theorem 2.6 below of [the “tempered version of Theorem 2.6” constituted by] Proposition 2.4 [which is essentially a formal consequence of Proposition 2.1].

Now let  $k$  be an *MLF*,  $\bar{k}$  an algebraic closure of  $k$ ,  $G_k \stackrel{\text{def}}{=} \text{Gal}(\bar{k}/k)$ ,  $X$  a *hyperbolic curve* over  $k$  that admits *stable reduction* over the ring of integers  $\mathcal{O}_k$  of  $k$ . Write

$$\Pi_X^{\text{tp}}, \quad \Delta_X^{\text{tp}}$$

for the respective “ $\widehat{\Sigma}$ -tempered” quotients of the *tempered fundamental groups*  $\pi_1^{\text{tp}}(X)$ ,  $\pi_1^{\text{tp}}(X_{\bar{k}})$  [relative to suitable basepoints] of  $X$ ,  $X_{\bar{k}} \stackrel{\text{def}}{=} X \times_k \bar{k}$  [cf. [André], §4; [SemiAnbd], Example 3.10]. That is to say,  $\pi_1^{\text{tp}}(X_{\bar{k}}) \rightarrow \Delta_X^{\text{tp}}$  is the quotient determined by the intersection of the kernels of all continuous surjections of  $\pi_1^{\text{tp}}(X_{\bar{k}})$  onto extensions of a finite group of order a product [possibly with multiplicities] of primes

<!-- page 47 -->
 $\in \widehat{\Sigma}$  by a discrete free group of finite rank;  $\pi_1^{\text{tp}}(X) \rightarrow \Pi_X^{\text{tp}}$  is the quotient of  $\pi_1^{\text{tp}}(X)$  determined by the kernel of the quotient of  $\pi_1^{\text{tp}}(X_{\bar{k}}) \rightarrow \Delta_X^{\text{tp}}$ . Write  $\widehat{\Delta}_X$  for the *pro- $\widehat{\Sigma}$*  [i.e., maximal pro- $\widehat{\Sigma}$  quotient of the profinite] *fundamental group* of  $X_{\bar{k}}$ ;  $\widehat{\Pi}_X$  for the quotient of the profinite fundamental group of  $X$  by the subgroup of the profinite fundamental group of  $X_{\bar{k}}$  that determines the quotient  $\widehat{\Delta}_X$ . Thus, since discrete free groups of finite rank inject into their pro- $l$  completions for any prime number  $l$  [cf., e.g., [RZ], Proposition 3.3.15], we have *natural inclusions*

$$\Pi_X^{\text{tp}} \hookrightarrow \widehat{\Pi}_X, \quad \Delta_X^{\text{tp}} \hookrightarrow \widehat{\Delta}_X$$

[cf., e.g., [SemiAnbd], Proposition 3.6, (iii), as well as Remark 2.5.3, (ii), (E7), of the present paper, when  $\widehat{\Sigma} = \mathfrak{Primes}$ ];  $\widehat{\Delta}_X$  may be identified with the *pro- $\widehat{\Sigma}$  completion* of  $\Delta_X^{\text{tp}}$ ;  $\widehat{\Pi}_X$  is generated by the images of  $\Pi_X^{\text{tp}}$  and  $\widehat{\Delta}_X$ .

Now suppose that the **residue characteristic**  $p$  of  $k$  is **not contained** in  $\Sigma$ ; that the semi-graph of anabelioids  $\mathcal{G}$  of the above discussion is the *pro- $\Sigma$  semi-graph of anabelioids associated to the geometric special fiber of the stable model  $\mathcal{X}$  of  $X$  over  $\mathcal{O}_k$*  [cf., e.g., [SemiAnbd], Example 3.10]; and that the *sub-semi-graph*  $\mathbb{H} \subseteq \mathbb{G}$  is *stabilized* by the natural action of  $G_k$  on  $\mathbb{G}$ . Thus, we have *natural surjections*

$$\Delta_X^{\text{tp}} \twoheadrightarrow \Pi_{\mathcal{G}}^{\text{tp}}; \quad \widehat{\Delta}_X \twoheadrightarrow \widehat{\Pi}_{\mathcal{G}}$$

of topological groups.

**Corollary 2.3. (Subgroups of Tempered Fundamental Groups Associated to Sub-semi-graphs)** *In the notation of the above discussion:*

(i) *The closed subgroups*

$$\Delta_{X, \mathbb{H}}^{\text{tp}} \stackrel{\text{def}}{=} \Delta_X^{\text{tp}} \times_{\Pi_{\mathcal{G}}^{\text{tp}}} \Pi_{\mathcal{H}}^{\text{tp}} \subseteq \Delta_X^{\text{tp}}; \quad \widehat{\Delta}_{X, \mathbb{H}} \stackrel{\text{def}}{=} \widehat{\Delta}_X \times_{\widehat{\Pi}_{\mathcal{G}}} \widehat{\Pi}_{\mathcal{H}} \subseteq \widehat{\Delta}_X$$

*are commensurably terminal. In particular, the natural outer actions of  $G_k$  on  $\Delta_X^{\text{tp}}$ ,  $\widehat{\Delta}_X$  determine natural outer actions of  $G_k$  on  $\Delta_{X, \mathbb{H}}^{\text{tp}}$ ,  $\widehat{\Delta}_{X, \mathbb{H}}$ .*

(ii) *The closure of  $\Delta_{X, \mathbb{H}}^{\text{tp}} \subseteq \Delta_X^{\text{tp}} \subseteq \widehat{\Delta}_X$  in  $\widehat{\Delta}_X$  is equal to  $\widehat{\Delta}_{X, \mathbb{H}}$ .*

(iii) *Suppose that [at least] one of the following conditions holds: (a)  $\widehat{\Sigma}$  contains a prime number  $l \notin \Sigma \cup \{p\}$ ; (b)  $\widehat{\Sigma} = \mathfrak{Primes}$ . Then  $\widehat{\Delta}_{X, \mathbb{H}}$  is slim. In particular, the natural outer actions of  $G_k$  on  $\Delta_{X, \mathbb{H}}^{\text{tp}}$ ,  $\widehat{\Delta}_{X, \mathbb{H}}$  [cf. (i)] determine natural exact sequences of center-free topological groups [cf. (ii); the slimness of  $\widehat{\Delta}_{X, \mathbb{H}}$ ; [AbsAnab], Theorem 1.1.1, (ii)]*

$$1 \rightarrow \Delta_{X, \mathbb{H}}^{\text{tp}} \rightarrow \Pi_{X, \mathbb{H}}^{\text{tp}} \rightarrow G_k \rightarrow 1$$

$$1 \rightarrow \widehat{\Delta}_{X, \mathbb{H}} \rightarrow \widehat{\Pi}_{X, \mathbb{H}} \rightarrow G_k \rightarrow 1$$

— where  $\Pi_{X, \mathbb{H}}^{\text{tp}}$ ,  $\widehat{\Pi}_{X, \mathbb{H}}$  are **defined** so as to render the sequences exact.

(iv) *Suppose that the hypothesis of (iii) holds. Then the images of the natural inclusions  $\Pi_{X, \mathbb{H}}^{\text{tp}} \hookrightarrow \Pi_X^{\text{tp}}$ ,  $\widehat{\Pi}_{X, \mathbb{H}} \hookrightarrow \widehat{\Pi}_X$  are commensurably terminal.*

<!-- page 48 -->
(v) We have:  $\widehat{\Delta}_{X, \mathbb{H}} \cap \Delta_X^{\text{tp}} = \Delta_{X, \mathbb{H}}^{\text{tp}} \subseteq \widehat{\Delta}_X$ .

(vi) Let

$$I_x \subseteq \Delta_X^{\text{tp}} \text{ (respectively, } I_x \subseteq \widehat{\Delta}_X \text{)}$$

be an **inertia group** associated to a cusp  $x$  of  $X$ . Write  $\xi$  for the cusp of the stable model  $\mathcal{X}$  corresponding to  $x$ . Then the following conditions are equivalent:

- (a)  $I_x$  lies in a  $\Delta_X^{\text{tp}}$ - (respectively,  $\widehat{\Delta}_X$ -) conjugate of  $\Delta_{X, \mathbb{H}}^{\text{tp}}$  (respectively,  $\widehat{\Delta}_{X, \mathbb{H}}$ );
- (b)  $\xi$  meets an irreducible component of the special fiber of  $\mathcal{X}$  that is **contained** in  $\mathbb{H}$ .

*Proof.* Assertion (i) follows immediately from Proposition 2.2. Assertion (ii) follows immediately from the definitions of the various tempered fundamental groups involved, together with the following elementary *observation*: If  $G \rightarrow F$  is a surjection of finitely generated free discrete groups, which induces a surjection  $\widehat{G} \rightarrow \widehat{F}$  between the respective pro- $\widehat{\Sigma}$  completions [so, since discrete free groups of finite rank inject into their pro- $l$  completions for any prime number  $l$  [cf., e.g., [RZ], Proposition 3.3.15]], we think of  $G$  and  $F$  as subgroups of  $\widehat{G}$  and  $\widehat{F}$ , respectively], then  $H \stackrel{\text{def}}{=} \text{Ker}(G \rightarrow F)$  is *dense* in  $\widehat{H} \stackrel{\text{def}}{=} \text{Ker}(\widehat{G} \rightarrow \widehat{F})$ , relative to the pro- $\widehat{\Sigma}$  topology of  $\widehat{G}$ . Indeed, let  $\iota : F \hookrightarrow G$  be a *section* of the given surjection  $G \rightarrow F$  [which exists since  $F$  is *free*]. Then if  $\{g_i\}_{i \in \mathbb{N}}$  is a sequence of elements of  $G$  that converges, in the pro- $\widehat{\Sigma}$  topology of  $\widehat{G}$ , to a given element  $h \in \widehat{H}$ , and maps to a sequence of elements  $\{f_i\}_{i \in \mathbb{N}}$  of  $F$  [which necessarily converges, in the pro- $\widehat{\Sigma}$  topology of  $\widehat{F}$ , to the *identity element*  $1 \in \widehat{F}$ ], then one verifies immediately that  $\{g_i \cdot \iota(f_i)^{-1}\}_{i \in \mathbb{N}}$  is a sequence of elements of  $H$  that converges, in the pro- $\widehat{\Sigma}$  topology of  $\widehat{G}$ , to  $h$ . This completes the proof of the *observation* and hence of assertion (ii).

Next, we consider assertion (iii). In the following, we give, in effect, *two distinct proofs* of the slimness of  $\widehat{\Delta}_{X, \mathbb{H}}$ : one is *elementary*, but requires one to assume that *condition (a)* holds; the other *depends on the highly nontrivial theory of [Tama2]* and requires one to assume that *condition (b)* holds. If condition (a) holds, then let us set  $\Sigma^* \stackrel{\text{def}}{=} \Sigma \cup \{l\}$ . If condition (b) holds, but condition (a) does not hold [so  $\widehat{\Sigma} = \mathfrak{Primes} = \Sigma \cup \{p\}$ ], then let us set  $\Sigma^* \stackrel{\text{def}}{=} \Sigma$ . Thus, in either case,  $p \notin \Sigma^*$ , and  $\Sigma \subseteq \Sigma^* \subseteq \widehat{\Sigma}$ .

Let  $J \subseteq \widehat{\Delta}_X$  be a *normal open subgroup*. Write  $J_{\mathbb{H}} \stackrel{\text{def}}{=} J \cap \widehat{\Delta}_{X, \mathbb{H}}$ ;  $J \rightarrow J^*$  for the *maximal pro- $\Sigma^*$  quotient*;  $J_{\mathbb{H}}^* \subseteq J^*$  for the image of  $J_{\mathbb{H}}$  in  $J^*$ . Now suppose that  $\alpha \in \widehat{\Delta}_{X, \mathbb{H}}$  *commutes* with  $J_{\mathbb{H}}$ . Let  $v$  be a vertex of the dual graph of the geometric special fiber of a stable model  $\mathcal{X}_J$  of the covering  $X_J$  of  $X_{\bar{k}}$  determined by  $J$ . Write  $J_v \subseteq J$  for the decomposition group [well-defined up to conjugation in  $J$ ] associated to  $v$ ;  $J_v^* \subseteq J^*$  for the image of  $J_v$  in  $J^*$ . Then let us observe that

- (†) there exists an open subgroup  $J_0 \subseteq \widehat{\Delta}_X$  which is *independent* of  $J$ ,  $v$ , and  $\alpha$  such that if  $J \subseteq J_0$ , then for arbitrary  $v$  [and  $\alpha$ ] as above, it holds that  $J_v^* \cap J_{\mathbb{H}}^* (\subseteq J^*)$  is *infinite* and *nonabelian*.

Indeed, suppose that condition (a) holds. Now it follows immediately from the definitions that the image of the homomorphism  $J_v \subseteq J \subseteq \widehat{\Delta}_X \rightarrow \widehat{\Pi}_G$  is *pro- $\Sigma$* ; in

<!-- page 49 -->
particular, since  $l \notin \Sigma$ , and  $\mathrm{Ker}(J_v \subseteq J \subseteq \widehat{\Delta}_X \rightarrow \widehat{\Pi}_G) \subseteq J_v \cap J_{\mathbb{H}}$ , it follows that  $J_v \cap J_{\mathbb{H}}$ , hence also  $J_v^* \cap J_{\mathbb{H}}^*$ , *surjects* onto the *maximal pro-l quotient* of  $J_v$ , which is isomorphic to the pro-l completion of the fundamental group of a hyperbolic Riemann surface, hence [as is well-known] is *infinite* and *nonabelian* [so we may take  $J_0 \stackrel{\text{def}}{=} \widehat{\Delta}_X$ ]. Now suppose that condition (b) holds, but condition (a) does *not* hold. Then it follows immediately from [Tama2], Theorem 0.2, (v), that, for an appropriate choice of  $J_0$ , if  $J \subseteq J_0$ , then every  $v$  corresponds to an irreducible component that either maps to a point in  $\mathcal{X}$  or contains a node that maps to a smooth point of  $\mathcal{X}$ . In particular, it follows that for every choice of  $v$ , there exists at least one *pro- $\Sigma$ , torsion-free, pro-cyclic subgroup*  $F \subseteq J_v$  that *lies in*  $\mathrm{Ker}(J_v \subseteq J \subseteq \widehat{\Delta}_X \rightarrow \widehat{\Pi}_G) \subseteq J_v \cap J_{\mathbb{H}}$  and, moreover, *maps injectively into*  $J^*$ . Thus, we obtain an injection  $F \hookrightarrow J_v^* \cap J_{\mathbb{H}}^*$ ; a similar statement holds when  $F$  is replaced by any  $J_v$ -conjugate of  $F$ . Moreover, it follows from the well-known structure of the pro- $\Sigma$  completion of the fundamental group of a hyperbolic Riemann surface [such as  $J_v^*$ ] that the image of the  $J_v$ -conjugates of such a group  $F$  *topologically generate* a closed subgroup of  $J_v^* \cap J_{\mathbb{H}}^*$  which is *infinite* and *nonabelian*. This completes the proof of (†).

Next, let us observe that it follows by applying either [AbsTopII], Proposition 1.3, (iv), or [NodNon], Proposition 3.9, (i), to the various  $\widehat{\Delta}_X$ -conjugates in  $J^*$  of  $J_v^* \cap J_{\mathbb{H}}^*$  as in (†) that the fact that  $\alpha$  *commutes* with  $J_v^* \cap J_{\mathbb{H}}^*$  implies that  $\alpha$  *fixes*  $v$ . If condition (a) holds, then the fact that conjugation by  $\alpha$  on the *maximal pro-l quotient* of  $J_v$  [which, as we saw above, is a quotient of  $J_v^* \cap J_{\mathbb{H}}^*$ ] is *trivial* implies [cf. the argument concerning the inertia group “ $I_v \subseteq D_v$ ” in the latter portion of the proof of [SemiAnbd], Corollary 3.11] that  $\alpha$  not only fixes  $v$ , but also *acts trivially on the irreducible component of the special fiber of*  $\mathcal{X}_J$  *determined by*  $v$ ; since  $v$  as in (†) is *arbitrary*, we thus conclude that  $\alpha$  acts on the *abelianization*  $(J^*)^{\text{ab}}$  of  $J^*$  as a *unipotent* automorphism of *finite order*, hence that  $\alpha$  acts *trivially* on  $(J^*)^{\text{ab}}$ ; since  $J$  as in (†) is *arbitrary*, we thus conclude [cf., e.g., the proof of [Config], Proposition 1.4] that  $\alpha$  is the *identity element*, as desired. Now suppose that condition (b) holds, but condition (a) does *not* hold. Then since  $J$  and  $v$  as in (†) are *arbitrary*, we thus conclude again from [Tama2], Theorem 0.2, (v), that  $\alpha$  fixes not only  $v$ , but also *every closed point* on the irreducible component of the special fiber of  $\mathcal{X}_J$  determined by  $v$ , hence that  $\alpha$  *acts trivially on this irreducible component*. Again since  $J$  and  $v$  as in (†) are *arbitrary*, we thus conclude that  $\alpha$  is the *identity element*, as desired. This completes the proof of assertion (iii). In light of the exact sequences of assertion (iii), assertion (iv) follows immediately from assertion (i). Assertion (vi) follows immediately from a similar argument to the argument applied in the proof of [CombGC], Proposition 1.5, (i), by passing to pro- $\Sigma$  completions.

Finally, it follows immediately from the definitions of the various tempered fundamental groups involved that to verify assertion (v), it suffices to verify the following analogue of assertion (v) for a *nonabelian finitely generated free discrete group*  $G$ : for any finitely generated subgroup  $F \subseteq G$ , if we use the notation “ $\wedge$ ” to denote the pro- $\widehat{\Sigma}$  completion, then  $\widehat{F} \cap G = F$ . But to verify this assertion concerning  $G$ , it follows immediately from [SemiAnbd], Corollary 1.6, (ii), that we may assume without loss of generality that the inclusion  $F \subseteq G$  admits a *splitting*  $G \rightarrow F$  [i.e., such that the composite  $F \hookrightarrow G \rightarrow F$  is the identity on  $F$ ], in which

<!-- page 50 -->
case the desired equality “ $\widehat{F} \cap G = F$ ” follows immediately. This completes the proof of assertion (v), and hence of Corollary 2.3.  $\circ$ 

Next, we observe the following *arithmetic analogue* of Proposition 2.1.

**Proposition 2.4. (Profinite Conjugates of Nontrivial Arithmetic Compact Subgroups)** *In the notation of the above discussion:*

(i) *Let  $\Lambda \subseteq \Delta_X^{\text{tp}}$  be a **nontrivial pro- $\Sigma$  compact subgroup**,  $\gamma \in \widehat{\Pi}_X$  an element such that  $\gamma \cdot \Lambda \cdot \gamma^{-1} \subseteq \Delta_X^{\text{tp}}$  [or, equivalently,  $\Lambda \subseteq \gamma^{-1} \cdot \Delta_X^{\text{tp}} \cdot \gamma$ ]. Then  $\gamma \in \Pi_X^{\text{tp}}$ .*

(ii) *Suppose that  $\widehat{\Sigma} = \mathfrak{Primes}$ . Let  $\Lambda \subseteq \Pi_X^{\text{tp}}$  be a [nontrivial] **compact subgroup** whose image in  $G_k$  is **open**,  $\gamma \in \widehat{\Pi}_X$  an element such that  $\gamma \cdot \Lambda \cdot \gamma^{-1} \subseteq \Pi_X^{\text{tp}}$  [or, equivalently,  $\Lambda \subseteq \gamma^{-1} \cdot \Pi_X^{\text{tp}} \cdot \gamma$ ]. Then  $\gamma \in \Pi_X^{\text{tp}}$ .*

(iii)  $\Delta_X^{\text{tp}}$  (respectively,  $\Pi_X^{\text{tp}}$ ) is **commensurably terminal** in  $\widehat{\Delta}_X$  (respectively,  $\widehat{\Pi}_X$ ).

*Proof.* First, we consider assertion (i). We begin by *observing* that since [as is well-known — cf., e.g., [Config], Remark 1.2.2]  $\widehat{\Delta}_X$  is *strongly torsion-free*, it follows that there exists a finite index characteristic open subgroup  $J \subseteq \Delta_X^{\text{tp}}$  such that, if we write  $\mathcal{G}_J$  for the *pro- $\Sigma$  semi-graph of anabelioids* associated to the special fiber of the stable model [i.e., over the ring of integers  $\mathcal{O}_{\bar{k}}$  of  $\bar{k}$ ] of the finite étale covering of  $X \times_k \bar{k}$  determined by  $J$ , then  $J \cap \Lambda$  has *nontrivial image* in the *pro- $\Sigma$  completion of the abelianization* of  $J$ , hence in  $\Pi_{\mathcal{G}_J}^{\text{tp}}$  [since, as is well-known, our assumption that  $p \notin \Sigma$  implies that the surjection  $J \rightarrow \Pi_{\mathcal{G}_J}^{\text{tp}}$  induces an isomorphism between the pro- $\Sigma$  completions of the respective abelianizations]. Since the quotient  $\Pi_X^{\text{tp}}$  *surjects* onto  $G_k$ , and  $J$  is open of finite index in  $\Delta_X^{\text{tp}}$ , we may assume without loss of generality that  $\gamma$  lies in the closure  $\widehat{J}$  of  $J$  in  $\widehat{\Pi}_X$ . Since  $J \cap \Lambda$  has *nontrivial image* in  $\Pi_{\mathcal{G}_J}^{\text{tp}}$ , it thus follows from Proposition 2.1 [applied to  $\mathcal{G}_J$ ] that the image of  $\gamma$  via the natural surjection on pro- $\widehat{\Sigma}$  completions  $\widehat{J} \rightarrow \widehat{\Pi}_{\mathcal{G}_J}$  lies in  $\Pi_{\mathcal{G}_J}^{\text{tp}}$ . Since, by allowing  $J$  to *vary*,  $\Pi_X^{\text{tp}}$  (respectively,  $\widehat{\Pi}_X$ ) may be written as an inverse limit of the topological groups  $\Pi_X^{\text{tp}}/\text{Ker}(J \rightarrow \Pi_{\mathcal{G}_J}^{\text{tp}})$  (respectively,  $\widehat{\Pi}_X/\text{Ker}(\widehat{J} \rightarrow \widehat{\Pi}_{\mathcal{G}_J})$ ), we thus conclude that [the original]  $\gamma$  lies in  $\Pi_X^{\text{tp}}$ , as desired.

Next, we consider assertion (ii). First, let us *observe* that it follows from a similar argument to the argument applied to prove Proposition 2.1 — where, instead of applying [SemiAnbd], Theorem 3.7, (iii), we apply its *arithmetic analogue*, namely, [SemiAnbd], Theorem 5.4, (ii); [SemiAnbd], Example 5.6 [cf. also Remark 2.5.3, (ii), (E5), (E7), of the present paper] — that the image of  $\gamma$  in  $\widehat{\Pi}_X/\text{Ker}(\widehat{\Delta}_X \rightarrow \widehat{\Pi}_{\mathcal{G}^*})$  lies in  $\Pi_X^{\text{tp}}/\text{Ker}(\Delta_X^{\text{tp}} \rightarrow \Pi_{\mathcal{G}^*}^{\text{tp}})$ , where [by invoking the hypothesis that  $\widehat{\Sigma} = \mathfrak{Primes}$ ] we take  $\mathcal{G}^*$  to be a *semi-graph of anabelioids* as in [SemiAnbd], Example 5.6, i.e., the semi-graph of anabelioids whose finite étale coverings correspond to *arbitrary admissible coverings* of the geometric special fiber of the stable model  $\mathcal{X}$ . Here, we note that when one applies either [AbsTopII], Proposition 1.3, (iv), or [NodNon],

<!-- page 51 -->
Proposition 3.9, (i) — after, say, restricting the outer action of  $G_k$  on  $\Pi_{\mathcal{G}^*}^{\text{tp}}$  to a closed pro- $\Sigma$  subgroup of the inertia group  $I_k$  of  $G_k$  that maps isomorphically onto the maximal pro- $\Sigma$  quotient of  $I_k$  — to the vertices “ $v''$ ”, “ $(v')^\gamma$ ”, one may only conclude that these two vertices either *coincide*, are *adjacent*, or *admit a common adjacent vertex*; but this is still sufficient to conclude the *temperedness* of “ $(v')^\gamma$ ” from that of “ $v''$ ”. Now [just as in the proof of assertion (i)] by applying [the evident analogue of] this *observation* to the quotients  $\Pi_X^{\text{tp}} \rightarrow \Pi_X^{\text{tp}}/\text{Ker}(J \rightarrow \Pi_{\mathcal{G}_J^*}^{\text{tp}})$  — where  $J \subseteq \Delta_X^{\text{tp}}$  is a finite index characteristic open subgroup, and  $\mathcal{G}_J^*$  is the *semi-graph of anabelioids* whose finite étale coverings correspond to *arbitrary admissible coverings* of the special fiber of the stable model over  $\mathcal{O}_{\bar{k}}$  of the finite étale covering of  $X \times_k \bar{k}$  determined by  $J$  — we conclude that  $\gamma \in \Pi_X^{\text{tp}}$ , as desired.

Finally, we consider assertion (iii). Just as in the proof of Proposition 2.2, the commensurable terminality of  $\Delta_X^{\text{tp}}$  in  $\widehat{\Delta}_X$  follows immediately from assertion (i), by allowing, in assertion (i),  $\Lambda$  to range over the open subgroups of a pro- $\Sigma$  Sylow subgroup of a decomposition group  $\subseteq \Delta_X^{\text{tp}}$  associated to an irreducible component of the special fiber of  $\mathcal{X}$ . The commensurable terminality of  $\Pi_X^{\text{tp}}$  in  $\widehat{\Pi}_X$  then follows immediately from the commensurable terminality of  $\Delta_X^{\text{tp}}$  in  $\widehat{\Delta}_X$ .  $\circ$ 

**Remark 2.4.1.** Thus, when  $\widehat{\Sigma} = \mathfrak{Primes}$ , the proof given above of Proposition 2.4, (iii), yields a *new proof* of [André], Corollary 6.2.2 [cf. also [SemiAnbd], Lemma 6.1, (ii), (iii)] which is *independent* of [André], Lemma 3.2.1, hence also of [Stb1], Theorem 1 [cf. the discussion of Remark 2.2.2].

**Corollary 2.5. (Profinite Conjugates of Tempered Decomposition and Inertia Groups)** *In the notation of the above discussion, suppose further that  $\widehat{\Sigma} = \mathfrak{Primes}$ . Then every decomposition group in  $\widehat{\Pi}_X$  (respectively, inertia group in  $\widehat{\Pi}_X$ ) associated to a closed point or cusp of  $X$  (respectively, to a cusp of  $X$ ) is contained in  $\Pi_X^{\text{tp}}$  if and only if it is a decomposition group in  $\Pi_X^{\text{tp}}$  (respectively, inertia group in  $\Pi_X^{\text{tp}}$ ) associated to a closed point or cusp of  $X$  (respectively, to a cusp of  $X$ ). Moreover, a  $\widehat{\Pi}_X$ -conjugate of  $\Pi_X^{\text{tp}}$  contains a decomposition group in  $\Pi_X^{\text{tp}}$  (respectively, inertia group in  $\Pi_X^{\text{tp}}$ ) associated to a closed point or cusp of  $X$  (respectively, to a cusp of  $X$ ) if and only if it is equal to  $\Pi_X^{\text{tp}}$ .*

*Proof.* Let  $D_x \subseteq \Pi_X^{\text{tp}}$  be the decomposition group in  $\Pi_X^{\text{tp}}$  associated to a closed point or cusp  $x$  of  $X$ ;  $I_x \stackrel{\text{def}}{=} D_x \cap \Delta_X^{\text{tp}}$ . Then the decomposition groups of  $\widehat{\Pi}_X$  associated to  $x$  are precisely the  $\widehat{\Pi}_X$ -conjugates of  $D_x$ ; the decomposition groups of  $\Pi_X^{\text{tp}}$  associated to  $x$  are precisely the  $\Pi_X^{\text{tp}}$ -conjugates of  $D_x$ . Since  $D_x$  is compact and surjects onto an open subgroup of  $G_k$ , it thus follows from Proposition 2.4, (ii), that a  $\widehat{\Pi}_X$ -conjugate of  $D_x$  is contained in  $\Pi_X^{\text{tp}}$  if and only if it is, in fact, a  $\Pi_X^{\text{tp}}$ -conjugate of  $D_x$ , and that a  $\widehat{\Pi}_X$ -conjugate of  $\Pi_X^{\text{tp}}$  contains  $D_x$  if and only if it is, in fact, equal to  $\Pi_X^{\text{tp}}$ . In a similar vein, when  $x$  is a cusp of  $X$  [so  $I_x \cong \widehat{\mathbb{Z}}$ ], it follows — i.e., by applying Proposition 2.4, (i), to the unique maximal pro- $\Sigma$  subgroup of  $I_x$  — that a  $\widehat{\Pi}_X$ -conjugate of  $I_x$  is contained in  $\Pi_X^{\text{tp}}$  if and only if it is, in fact, a  $\Pi_X^{\text{tp}}$ -conjugate of  $I_x$ , and that a  $\widehat{\Pi}_X$ -conjugate of  $\Pi_X^{\text{tp}}$  contains  $I_x$  if and only if it is, in fact, equal to  $\Pi_X^{\text{tp}}$ . This completes the proof of Corollary 2.5.  $\circ$ 

<!-- page 52 -->
**Remark 2.5.1.** The content of Corollary 2.5 may be regarded as a sort of [very weak!] version of the “*Section Conjecture*” of anabelian geometry — i.e., as the assertion that certain sections of the tempered fundamental group [namely, those that arise from geometric sections of the profinite fundamental group] are geometric as sections of the tempered fundamental group. This point of view is reminiscent of the point of view of [SemiAnbd], Remark 6.9.1. Perhaps one way of summarizing this circle of ideas is to state that one may think of

- (i) the *classification of maximal compact subgroups of tempered fundamental groups* given in [SemiAnbd], Theorem 3.7, (iv); [SemiAnbd], Theorem 5.4, (ii) [cf. also Remark 2.5.3, (ii), (E5), (E7), of the present paper], or, for that matter,
- (ii) the more elementary fact that “*any finite group acting on a tree [without inversion] fixes at least one vertex*” [cf. [SemiAnbd], Lemma 1.8, (ii)] from which these results of [SemiAnbd] are derived

as a sort of **combinatorial version of the Section Conjecture**.

**Remark 2.5.2.** Ultimately, when we apply Corollary 2.5 in [IUTchII], it will only be necessary to apply the portion of Corollary 2.5 that concerns *inertia groups of cusps*, i.e., the portion whose proof only requires the use of Proposition 2.4, (i), which is essentially an immediate consequence of Proposition 2.1. That is to say, the theory developed in [IUTchII] [and indeed throughout the present series of papers] will never require the application of Proposition 2.4, (ii), i.e., whose proof depends on a slightly more complicated version of the proof of Proposition 2.1.

**Remark 2.5.3.** In light of the importance of the theory of [SemiAnbd] in the present §2, we pause to discuss certain minor oversights on the part of the author in the exposition of [SemiAnbd].

(i) Certain pathologies occur in the theory of tempered fundamental groups if one does not impose suitable *countability* hypotheses. In order to discuss these countability hypotheses, it will be convenient to introduce some *terminology* as follows:

- (T1) We shall say that a tempered group is *Galois-countable* if its topology admits a countable basis. We shall say that a connected temperoid is *Galois-countable* if it arises from a Galois-countable tempered group. We shall say that a temperoid is *Galois-countable* if it arises from a collection of Galois-countable connected temperoids. We shall say that a connected quasi-temperoid is *Galois-countable* if it arises from a Galois-countable connected temperoid. We shall say that a quasi-temperoid is *Galois-countable* if it arises from a collection of Galois-countable connected quasi-temperoids.
- (T2) We shall say that a semi-graph of anabelioids  $\mathcal{G}$  is *Galois-countable* if it is countable, and, moreover, admits a countable collection of finite étale coverings  $\{\mathcal{G}_i \rightarrow \mathcal{G}\}_{i \in I}$  such that for any finite étale covering  $\mathcal{H} \rightarrow \mathcal{G}$ , there exists an  $i \in I$  such that the base-changed covering  $\mathcal{H} \times_{\mathcal{G}} \mathcal{G}_i \rightarrow \mathcal{G}_i$  *splits* over the constituent anabelioid associated to each component of [the underlying semi-graph of]  $\mathcal{G}_i$ .

<!-- page 53 -->
(T3) We shall say that a semi-graph of anabelioids  $\mathcal{G}$  is *strictly coherent* if it is coherent [cf. [SemiAnbd], Definition 2.3, (iii)], and, moreover, each of the profinite groups associated to components  $c$  of [the underlying semi-graph of]  $\mathcal{G}$  [cf. the final sentence of [SemiAnbd], Definition 2.3, (iii)] is *topologically generated by  $N$  generators*, for some positive integer  $N$  that is *independent* of  $c$ . In particular, it follows that if  $\mathcal{G}$  is *finite* and *coherent*, then it is *strictly coherent*.

(T4) One verifies immediately that every *strictly coherent*, countable semi-graph of anabelioids is *Galois-countable*.

(T5) One verifies immediately that if, in [SemiAnbd], Remark 3.2.1, one assumes in addition that the temperoid  $\mathcal{X}$  is *Galois-countable*, then it follows that its associated *tempered fundamental group*  $\pi_1^{\text{temp}}(\mathcal{X})$  is *well-defined* and *Galois-countable*.

(T6) One verifies immediately that if, in the discussion of the paragraph preceding [SemiAnbd], Proposition 3.6, one assumes in addition that the semi-graph of anabelioids  $\mathcal{G}$  is *Galois-countable*, then it follows that its associated *tempered fundamental group*  $\pi_1^{\text{temp}}(\mathcal{G})$  and *temperoid  $\mathcal{B}^{\text{temp}}(\mathcal{G})$*  are *well-defined* and *Galois-countable*.

Here, we note that, in (T5) and (T6), the *Galois-countability* assumption is necessary in order to ensure that the index sets of “*universal covering pro-objects*” implicit in the definition of the *tempered fundamental group* may to be taken to be *countable*. This countability of the index sets involved implies that the various objects that constitute such a universal covering pro-object admit a *compatible system of basepoints*, i.e., that the *obstruction* to the existence of such a compatible system — which may be thought of as an element of a sort of “nonabelian  $\mathbb{R}^1 \lim$ ” — *vanishes*. In order to define the tempered fundamental group in an intrinsically meaningful fashion, it is necessary to know the existence of such a compatible system of basepoints.

(ii) The *effects* of the *omission* of *Galois-countability hypotheses* in [SemiAnbd], §3 [cf. the discussion of (i)], on the remainder of [SemiAnbd], as well as on subsequent papers of the author, may be summarized as follows:

(E1) First of all, we observe that all topological subquotients of *absolute Galois groups of fields of countable cardinality* are *Galois-countable*.

(E2) Also, we observe that if  $k$  is a field whose absolute Galois group is *Galois-countable*, and  $U$  is a nonempty open subscheme of a connected proper  $k$ -scheme  $X$  that arises as the underlying scheme of a log scheme that is log smooth over  $k$  [where we regard  $\text{Spec}(k)$  as equipped with the trivial log structure], and whose interior is equal to  $U$ , then the *tamely ramified arithmetic fundamental group* of  $U$  [i.e., that arises by considering finite étale coverings of  $U$  with *tame ramification* over the divisors that lie in the complement of  $U$  in  $X$ ] is itself *Galois-countable* [cf., e.g., [AbsTopI], Proposition 2.2].

(E3) Next, we observe, with regard to [SemiAnbd], Examples 2.10, 3.10, and 5.6, that the tempered groups and temperoids that appear in these Examples are *Galois-countable* [cf. (E1), (E2)], while the semi-graphs of

<!-- page 54 -->
anabelioids that appear in these Examples are *strictly coherent* [cf. item (T3) of (i)], hence [cf. item (T4) of (i)] *Galois-countable*. In particular, there is *no effect* on the theory of objects discussed in these Examples.

- (E4) It follows immediately from (E3) that there is *no effect* on [SemiAnbd], §6.
- (E5) It follows immediately from items (T3), (T4) of (i), together with the assumptions of *finiteness* and *coherence* in the discussion of the paragraph immediately preceding [SemiAnbd], Definition 4.2, the assumption of *coherence* in [SemiAnbd], Definition 5.1, (i), and the assumption of [SemiAnbd], Definition 5.1, (i), (d), that there is *no effect* on [SemiAnbd], §4, §5. [Here, we note that since the notion of a *tempered covering* of a semi-graph of anabelioids is only defined in the case where the semi-graph of anabelioids is *countable*, it is implicit in [SemiAnbd], Proposition 5.2, and [SemiAnbd], Definition 5.3, that the semi-graphs of anabelioids under consideration are *countable*.]
- (E6) There is *no effect* on [SemiAnbd], §1, §2, or the Appendix of [SemiAnbd], since *tempered fundamental groups* are *never discussed* in these portions of [SemiAnbd].
- (E7) In the Definitions/Propositions/Theorems/Corollaries of [SemiAnbd] that are numbered 3.2, 3.3, 3.4, 3.5, 3.6, 3.7, 3.8, 3.9, one must assume that all tempered groups, temperoids, and semi-graphs of anabelioids that appear are *Galois-countable*. On the other hand, it follows immediately from (E1), (E2), and (E3) that there is *no effect* on the remaining portions of [SemiAnbd], §3.
- (E8) In [QuCnf] and [FrdII], one must assume that all tempered groups and [quasi-]temperoids that appear are *Galois-countable*.
- (E9) There is *no effect* on any papers of the author other than [SemiAnbd] and the papers discussed in (E8).

(iii) The *assertion* stated in the second display of [SemiAnbd], Remark 2.4.2, is *false* as stated. [The automorphisms of the semi-graphs of anabelioids in [SemiAnbd], Example 2.10, that arise from “*Dehn twists*” constitute a well-known counterexample to this *assertion*.] This *assertion* should be replaced by the following slightly modified version of this *assertion*:

The isomorphism classes of the  $\phi_v$  completely determine the isomorphism class of each of the  $\phi_e$ , as well as each isomorphism  $\phi_b$ , up to composition with an automorphism of the composite 1-morphism of anabelioids  $\mathcal{G}_e \rightarrow \mathcal{H}_f \rightarrow \mathcal{H}_w$  that arises from an automorphism of the 1-morphism of anabelioids  $\mathcal{G}_e \rightarrow \mathcal{H}_f$ .

Also, in the *discussion* following this *assertion* [as well as the various places where this *discussion* is applied, i.e., [SemiAnbd], Remark 3.5.2; the second paragraph of [SemiAnbd], §4; [SemiAnbd], Definition 5.1, (iv)], it is necessary to assume further that the semi-graphs of anabelioids that appear satisfy the condition that *every edge abuts to at least one vertex*.

<!-- page 55 -->
(iv) The phrase “is *Galois*” at the end of the first sentence of the proof of [SemiAnbd], Proposition 3.2, should read “is a countable coproduct of *Galois* objects”.

(v) In the first sentence of [SemiAnbd], Definition 3.5, (ii), the phrase “Suppose that” should read “Suppose that each connected component of”; the phrase “*splits* the restriction of” should read “*splits* the restriction of this connected component of”.

(vi) In order to carry out the argument stated in the proof of [SemiAnbd], Proposition 5.2, (i), it is necessary to *strengthen* the conditions (c) and (d) of [SemiAnbd], Definition 5.1, (i), as follows. This strengthening of the conditions (c) and (d) of [SemiAnbd], Definition 5.1, (i), has *no effect* either on the remainder of [SemiAnbd] or on subsequent papers of the author. Suppose that  $\mathcal{G}$  is as in [SemiAnbd], Definition 5.1, (i). Then we begin by making the following *observation*:

(O1) Suppose that  $\mathcal{G}$  is *finite*. Then  $\mathcal{G}$  admits a *cofinal, countable* collection of *connected finite étale Galois coverings*  $\{\mathcal{G}^i \rightarrow \mathcal{G}\}_{i \in I}$ , each of which is *characteristic* [i.e., any pull-back of the covering via an element of  $\text{Aut}(\mathcal{G})$ ] is isomorphic to the original covering]. [For instance, one verifies immediately, by applying the *finiteness* and *coherence* of  $\mathcal{G}$ , that such a collection of coverings may be obtained by considering, for  $n$  a positive integer, the *composite* of all connected finite étale Galois coverings of degree  $\leq n$ .] We may assume, without loss of generality, that this collection of coverings arises from a *projective system*, which we denote by  $\tilde{\mathcal{G}}$ . Thus, we obtain a *natural exact sequence*

$$1 \longrightarrow \text{Gal}(\tilde{\mathcal{G}}/\mathcal{G}) \longrightarrow \text{Aut}(\tilde{\mathcal{G}}/\mathcal{G}) \longrightarrow \text{Aut}(\mathcal{G}) \longrightarrow 1$$

— where we write “ $\text{Aut}(\tilde{\mathcal{G}}/\mathcal{G})$ ” for the group of pairs of *compatible* automorphisms of  $\tilde{\mathcal{G}}$  and  $\mathcal{G}$ .

This observation (O1) has the following immediate consequence:

(O2) Suppose that we are in the situation of (O1). Consider, for  $i \in I$ , the *finite index normal subgroup*

$$\text{Aut}^i(\tilde{\mathcal{G}}/\mathcal{G}) \subseteq \text{Aut}(\tilde{\mathcal{G}}/\mathcal{G})$$

of elements of  $\text{Aut}(\tilde{\mathcal{G}}/\mathcal{G})$  that induce the *identity* automorphism on the underlying semi-graph  $\mathbb{G}^i$  of  $\mathcal{G}^i$ , as well as on  $\text{Gal}(\mathcal{G}^i/\mathcal{G})$ . Then one verifies immediately [from the definition of a *semi-graph of anabelioids*; cf. also [SemiAnbd], Proposition 2.5, (i)] that the intersection of the  $\text{Aut}^i(\tilde{\mathcal{G}}/\mathcal{G})$ , for  $i \in I$ , is  $= \{1\}$ . Thus, the  $\text{Aut}^i(\tilde{\mathcal{G}}/\mathcal{G})$ , for  $i \in I$ , determine a *natural profinite topology* on  $\text{Aut}(\tilde{\mathcal{G}}/\mathcal{G})$  and hence also on the quotient  $\text{Aut}(\mathcal{G})$ , which is easily seen to be compatible with the profinite topology on  $\text{Gal}(\tilde{\mathcal{G}}/\mathcal{G})$  and, moreover, *independent* of the choice of  $\tilde{\mathcal{G}}$ .

The *new version* of the condition (c) of [SemiAnbd], Definition 5.1, (i), that we wish to consider is the following:

(c<sup>new</sup>) The action of  $H$  on  $\mathbb{G}$  is trivial; the resulting homomorphism  $H \rightarrow \text{Aut}(\mathcal{G}[c])$ , where  $c$  ranges over the *components* [i.e., vertices and edges]

<!-- page 56 -->
of  $\mathbb{G}$ , is *continuous* [i.e., relative to the natural profinite group topology defined in (O2) on  $\text{Aut}(\mathcal{G}[c])$ ].

It is immediate that  $(c^{\text{new}})$  implies (c). Moreover, we observe in passing that:

(O3) In fact, since  $H$  is *topologically finitely generated* [cf. [SemiAnbd], Definition 5.1, (i), (a)], it holds [cf. [NS], Theorem 1.1] that *every finite index subgroup of  $H$  is open in  $H$* . Thus, the conditions (c) and  $(c^{\text{new}})$  in fact *hold automatically*.

The *new version* of the condition (d) of [SemiAnbd], Definition 5.1, (i), that we wish to consider is the following:

 $(d^{\text{new}})$  There is a *finite* set  $C^*$  of *components* [i.e., vertices and edges] of  $\mathbb{G}$  such that for every component  $c$  of  $\mathbb{G}$ , there exists a  $c^* \in C^*$  and an *isomorphism* of semi-graphs of anabelioids  $\mathcal{G}[c] \xrightarrow{\sim} \mathcal{G}[c^*]$  that is *compatible* with the action of  $H$  on both sides.

It is immediate that  $(d^{\text{new}})$  implies (d). The reason that, in the context of the proof of [SemiAnbd], Proposition 5.2, (i), it is necessary to consider the *stronger conditions*  $(c^{\text{new}})$  and  $(d^{\text{new}})$  is as follows. It suffices to show that, given a *connected finite étale covering*  $\mathcal{G}' \rightarrow \mathcal{G}$ , after possibly replacing  $H$  by an open subgroup of  $H$ , the action of  $H$  on  $\mathcal{G}$  *lifts* to an action on  $\mathcal{G}'$  that satisfies the conditions of [SemiAnbd], Definition 5.1, (i). Such a lifting of the action of  $H$  on  $\mathcal{G}$  to an action on the portion of  $\mathcal{G}'$  that lies over the *vertices* of  $\mathbb{G}$  follows in a straightforward manner from the *original* conditions (a), (b), (c), and (d). On the other hand, in order to conclude that such a lifting is [after possibly replacing  $H$  by an open subgroup of  $H$ ] *compatible with the gluing conditions* arising from the structure of  $\mathcal{G}'$  over the *edges* of  $\mathbb{G}$ , it is necessary to assume further that the “*component-wise versions*  $(c^{\text{new}})$ ,  $(d^{\text{new}})$ ” of the original “*vertex-wise conditions* (c), (d)” hold. This issue is closely related to the issue discussed in (iii) above.

Finally, we observe that Proposition 2.4, Corollary 2.5 admit the following *discrete analogues*, which may be regarded as generalizations of [André], Lemma 3.2.1 [cf. Theorem 2.6 below in the case where  $H = F = G$  is free]; [EtTh], Lemma 2.17, (i).

**Theorem 2.6. (Profinite Conjugates of Discrete Subgroups)** *Let  $F$  be a group that contains a subgroup of finite index  $G \subseteq F$  such that  $G$  is either a **free discrete group of finite rank** or an **orientable surface group** [i.e., a fundamental group of a compact orientable topological surface of genus  $\geq 2$ ];  $H \subseteq F$  an infinite subgroup. Since  $F$  is residually finite [cf., e.g., [Config], Proposition 7.1, (ii)], we shall write  $H, G \subseteq F \subseteq \widehat{F}$ , where  $\widehat{F}$  denotes the **profinite completion** of  $F$ . Let  $\gamma \in \widehat{F}$  be an element such that*

$$\gamma \cdot H \cdot \gamma^{-1} \subseteq F \quad [\text{or, equivalently, } H \subseteq \gamma^{-1} \cdot F \cdot \gamma].$$

Write  $H_G \stackrel{\text{def}}{=} H \cap G$ . Then  $\gamma \in F \cdot N_{\widehat{F}}(H_G)$ , i.e.,  $\gamma \cdot H_G \cdot \gamma^{-1} = \delta \cdot H_G \cdot \delta^{-1}$ , for some  $\delta \in F$ . If, moreover,  $H_G$  is **nonabelian**, then  $\gamma \in F$ .

*Proof.* Let us first consider the case where  $H_G$  is *abelian*. In this case, it follows from Lemma 2.7, (iv), below, that  $H_G$  is *cyclic*. Thus, by applying Lemma 2.7,

<!-- page 57 -->
(ii), it follows that by replacing  $G$  by an appropriate finite index subgroup of  $G$ , we may assume that the natural composite homomorphism  $H_G \hookrightarrow G \rightarrow G^{\text{ab}}$  is a *split injection*. In particular, by Lemma 2.7, (v), we conclude that  $N_{\widehat{G}}(H_G) = \widehat{H}_G$ , where we write  $\widehat{H}_G$  for the closure of  $H_G$  in the profinite completion  $\widehat{G}$  of  $G$ . Next, let us observe that by multiplying  $\gamma$  on the left by an appropriate element of  $F$ , we may assume that  $\gamma \in \widehat{G}$ . Thus, we have  $\gamma \cdot H_G \cdot \gamma^{-1} \subseteq F \cap \widehat{G} = G$ . Next, let us recall that  $G$  is *conjugacy separable*. Indeed, this is precisely the content of [Stb1], Theorem 1, when  $G$  is *free*; [Stb2], Theorem 3.3, when  $G$  is an *orientable surface group*. Since  $G$  is conjugacy separable, it follows that  $\gamma \cdot H_G \cdot \gamma^{-1} = \epsilon \cdot H_G \cdot \epsilon^{-1}$  for some  $\epsilon \in G$ , so  $\gamma \in G \cdot N_{\widehat{G}}(H_G) = G \cdot \widehat{H}_G \subseteq F \cdot N_{\widehat{F}}(H_G)$ , as desired. This completes the proof of Theorem 2.6 when  $H_G$  is *abelian*.

Thus, let us assume for the remainder of the proof of Theorem 2.6 that  $H_G$  is *nonabelian*. Then, by applying Lemma 2.7, (iii), it follows that, after replacing  $G$  by an appropriate finite index subgroup of  $G$ , we may assume that there exist elements  $x, y \in H_G$  that generate a *free abelian subgroup of rank two*  $M \subseteq G^{\text{ab}}$  such that the injection  $M \hookrightarrow G^{\text{ab}}$  *splits*. Write  $H_x, H_y \subseteq H_G$  for the subgroups generated, respectively, by  $x$  and  $y$ ;  $\widehat{H}_x, \widehat{H}_y \subseteq \widehat{G}$  for the respective closures of  $H_x, H_y$ . Then by Lemma 2.7, (v), we conclude that  $N_{\widehat{G}}(H_x) = \widehat{H}_x$ ,  $N_{\widehat{G}}(H_y) = \widehat{H}_y$ . Next, let us observe that by multiplying  $\gamma$  on the left by an appropriate element of  $F$ , we may assume that  $\gamma \in \widehat{G}$ . Thus, we have  $\gamma \cdot H_G \cdot \gamma^{-1} \subseteq F \cap \widehat{G} = G$ . In particular, by applying the portion of Theorem 2.6 that has already been proven to the subgroups  $H_x, H_y \subseteq G$ , we conclude that  $\gamma \in G \cdot N_{\widehat{G}}(H_x) = G \cdot \widehat{H}_x$ ,  $\gamma \in G \cdot N_{\widehat{G}}(H_y) = G \cdot \widehat{H}_y$ . Thus, by projecting to  $\widehat{G}^{\text{ab}}$ , and applying the fact that  $M$  is of *rank two*, we conclude that  $\gamma \in G$ , as desired. This completes the proof of Theorem 2.6.  $\circ$ 

**Remark 2.6.1.** Note that in the situation of Theorem 2.6, if  $H_G$  is *abelian*, then — unlike the tempered case discussed in Proposition 2.4! — it is *not necessarily* the case that  $F = \gamma^{-1} \cdot F \cdot \gamma$ .

**Lemma 2.7. (Well-known Properties of Free Groups and Orientable Surface Groups)** *Let  $G$  be a group as in Theorem 2.6. Write  $\widehat{G}$  for the profinite completion of  $G$ . Then:*

- (i) *Any subgroup of  $G$  generated by two elements of  $G$  is **free**.*
- (ii) *Let  $x \in G$  be an element  $\neq 1$ . Then there exists a finite index subgroup  $G_1 \subseteq G$  such that  $x \in G_1$ , and  $x$  has **nontrivial image** in the abelianization  $G_1^{\text{ab}}$  of  $G_1$ .*
- (iii) *Let  $x, y \in G$  be **noncommuting** elements of  $G$ . Then there exists a finite index subgroup  $G_1 \subseteq G$  and a positive integer  $n$  such that  $x^n, y^n \in G_1$ , and the images of  $x^n$  and  $y^n$  in the abelianization  $G_1^{\text{ab}}$  of  $G_1$  generate a **free abelian subgroup of rank two**.*
- (iv) *Any abelian subgroup of  $G$  is **cyclic**.*
- (v) *Let  $\widehat{T} \subseteq \widehat{G}$  be a closed subgroup such that there exists a continuous surjection of topological groups  $\widehat{G} \rightarrow \widehat{\mathbb{Z}}$  that induces an isomorphism  $\widehat{T} \xrightarrow{\sim} \widehat{\mathbb{Z}}$ . Then  $\widehat{T}$  is **normally terminal** in  $\widehat{G}$ .*

<!-- page 58 -->
(vi) *Suppose that  $G$  is **nonabelian**. Write  $\hat{N} \subseteq \hat{G}$  for the kernel of the natural surjection  $\hat{G} \rightarrow \hat{G}^{\text{ab}}$  to the abelianization  $\hat{G}^{\text{ab}}$  of  $\hat{G}$ . Then the **centralizer**  $Z_{\hat{G}}(\hat{N})$  of  $\hat{N}$  in  $\hat{G}$  is **trivial**.*

(vii) *In the notation of (vi), let  $\alpha$  be an automorphism of the profinite group  $\hat{G}$  that preserves and restricts to the identity on the subgroup  $\hat{N}$ . Then  $\alpha$  is the **identity automorphism** of  $\hat{G}$ .*

*Proof.* First, we consider assertion (i). If  $G$  is *free*, then assertion (i) follows from the well-known fact that any subgroup of a free group is free. If  $G$  is an *orientable surface group*, then assertion (i) follows immediately — i.e., by considering the *noncompact* covering of a compact surface that corresponds to an *infinite index* subgroup of  $G$  of the sort discussed in assertion (i) — from a classical result concerning the *fundamental group of a noncompact surface* due to *Johansson* [cf. [Stl], p. 142; the discussion preceding [FRS], Theorem A1]. This completes the proof of assertion (i). Next, we consider assertion (ii). Since  $G$  is *residually finite* [cf., e.g., [Config], Proposition 7.1, (ii)], it follows that there exists a finite index normal subgroup  $G_0 \subseteq G$  such that  $x \notin G_0$ . Thus, it suffices to take  $G_1$  to be the subgroup of  $G$  generated by  $G_0$  and  $x$ . This completes the proof of assertion (ii).

Next, we consider assertion (iii). By applying assertion (i) to the subgroup  $J$  of  $G$  generated by  $x$  and  $y$ , it follows from the fact that  $x$  and  $y$  are *noncommuting* elements of  $G$  that  $J$  is a *free group of rank 2*, hence that  $x^a \cdot y^b \neq 1$ , for all  $(a, b) \in \mathbb{Z} \times \mathbb{Z}$  such that  $(a, b) \neq (0, 0)$ . Next, let us recall the well-known fact that the abelianization of any finite index subgroup of  $G$  is *torsion-free*. Thus, by applying assertion (ii) to  $x$  and  $y$ , we conclude that there exists a finite index subgroup  $G_0 \subseteq G$  and a positive integer  $m$  such that  $x^m, y^m \in G_0$ , and  $x^m$  and  $y^m$  have *nontrivial image* in the abelianization  $G_0^{\text{ab}}$  of  $G_0$ . Now suppose that  $x^{ma} \cdot y^{mb}$  lies in the *kernel* of the natural surjection  $G_0 \rightarrow G_0^{\text{ab}}$  for some  $(a, b) \in \mathbb{Z} \times \mathbb{Z}$  such that  $(a, b) \neq (0, 0)$ . Since  $G$  is *residually finite*, and [as we observed above]  $x^{ma} \cdot y^{mb} \neq 1$ , it follows, by applying assertion (ii) to  $G_0$ , that there exists a finite index subgroup  $G_1 \subseteq G_0$  and a positive integer  $n$  that is divisible by  $m$  such that  $x^n, y^n, x^{ma} \cdot y^{mb} \in G_1$ , and the image of  $x^{ma} \cdot y^{mb}$  in  $G_1^{\text{ab}}$  is *nontrivial*. Since  $G_1^{\text{ab}}$  is *torsion-free*, it thus follows that the image of  $x^{na} \cdot y^{nb}$  in  $G_1^{\text{ab}}$  is *nontrivial*. On the other hand, by considering the natural homomorphism  $G_1^{\text{ab}} \rightarrow G_0^{\text{ab}}$ , we thus conclude that the images of  $x^n$  and  $y^n$  in  $G_1^{\text{ab}}$  generate a *free abelian subgroup of rank two*, as desired. This completes the proof of assertion (iii).

Next, we consider assertion (iv). By assertion (i), it follows that any abelian subgroup of  $G$  generated by two elements is *free*, hence *cyclic*. In particular, we conclude that any abelian subgroup  $J$  of  $G$  is equal to the union of the groups that appear in some chain  $G_1 \subseteq G_2 \subseteq \dots \subseteq G$  of cyclic subgroups of  $G$ . On the other hand, by applying assertion (ii) to some generator of  $G_1$ , it follows that there exists a finite index subgroup  $G_0$  and a positive integer  $n$  such that  $G_j^n \subseteq G_0$  for all  $j = 1, 2, \dots$ , and, moreover,  $G_1^n$  has *nontrivial image* in  $G_0^{\text{ab}}$ . Thus, by considering the image in [the finitely generated abelian group]  $G_0^{\text{ab}}$  of the chain of cyclic subgroups  $G_1^n \subseteq G_2^n \subseteq \dots$ , we conclude that this chain, hence also the original chain  $G_1 \subseteq G_2 \subseteq \dots$ , must *terminate*. Thus,  $J$  is *cyclic*, as desired. This completes the proof of assertion (iv).

<!-- page 59 -->
Next, we consider assertion (v). By considering the surjection  $\hat{G} \rightarrow \hat{\mathbb{Z}}$ , we conclude immediately that the normalizer  $N_{\hat{G}}(\hat{T})$  of  $\hat{T}$  in  $\hat{G}$  is equal to the centralizer  $Z_{\hat{G}}(\hat{T})$  of  $\hat{T}$  in  $\hat{G}$ . If  $Z_{\hat{G}}(\hat{T}) \neq \hat{T}$ , then it follows immediately that, for some prime number  $l$ , there exists a closed [abelian] subgroup  $\hat{T}_1 \subseteq Z_{\hat{G}}(\hat{T})$  containing the pro- $l$  portion of  $\hat{T}$  such that there exists a continuous surjection  $\mathbb{Z}_l \times \mathbb{Z}_l \rightarrow \hat{T}_1$  whose kernel lies in  $l \cdot (\mathbb{Z}_l \times \mathbb{Z}_l)$ . In particular, one computes easily that the  *$l$ -cohomological dimension* of  $\hat{T}_1$  is  $\geq 2$ . On the other hand, since  $\hat{T}_1$  is of *infinite index* in  $\hat{G}$ , it follows immediately that there exists an open subgroup  $\hat{G}_1 \subseteq \hat{G}$  of  $\hat{G}$  such that  $\hat{T}_1 \subseteq \hat{G}_1$ , and, moreover, there exists a continuous surjection  $\phi : \hat{G}_1 \rightarrow \mathbb{Z}_l$  whose kernel  $\text{Ker}(\phi)$  contains  $\hat{T}_1$ . In particular, since the cohomology of  $\hat{T}_1$  may be computed as the direct limit of the cohomologies of open subgroups of  $\hat{G}$  containing  $\hat{T}_1$ , it follows immediately from the existence of  $\phi$ , together with the well-known structure of the cohomology of open subgroups of  $\hat{G}$ , that the  *$l$ -cohomological dimension* of  $\hat{T}_1$  is 1, a contradiction. This completes the proof of assertion (v).

Next, we consider assertion (vi). Write  $N \subseteq G$  for the kernel of the natural surjection  $G \rightarrow G^{\text{ab}}$  to the abelianization  $G^{\text{ab}}$  of  $G$ . It follows immediately from the “*tautological universal property*” of a free group or an orientable surface group [i.e., regarded as the quotient of a free group by a single relation] that  $N$  is *not cyclic*, hence by assertion (iv), that  $N$  is *nonabelian*. Thus, by assertion (iii), there exist a finite index subgroup  $G_1 \subseteq G$  equipped with a surjection  $\beta : G_1 \rightarrow \mathbb{Z} \times \mathbb{Z}$  and elements  $x, y \in N \cap G_1$  such that  $\beta(x) = (1, 0)$  and  $\beta(y) = (0, 1)$ . In particular, it follows from assertion (v) that the closed subgroups  $\hat{T}_x, \hat{T}_y \subseteq \hat{G}$  topologically generated by  $x$  and  $y$ , respectively, are *normally terminal* in the profinite completion  $\hat{G}_1 \subseteq \hat{G}$  of  $G_1$ . But this implies formally that  $Z_{\hat{G}}(\hat{N}) \cap \hat{G}_1 \subseteq Z_{\hat{G}_1}(\hat{T}_x) \cap Z_{\hat{G}_1}(\hat{T}_y) \subseteq \hat{T}_x \cap \hat{T}_y = \{1\}$  [where the last equality follows from the existence of the surjection  $\hat{G}_1 \rightarrow \hat{\mathbb{Z}} \times \hat{\mathbb{Z}}$  induced by  $\beta$ ]. Since [as is well-known] the abelianizations of all open subgroups of  $\hat{G}$  are *torsion-free*, we thus conclude that  $Z_{\hat{G}}(\hat{N}) = \{1\}$ , as desired. This completes the proof of assertion (vi). Finally, we consider assertion (vii). If  $x \in \hat{G}$ ,  $y \in \hat{N}$  [so  $x \cdot y \cdot x^{-1} \in \hat{N}$ ], then  $x \cdot y \cdot x^{-1} = \alpha(x \cdot y \cdot x^{-1}) = \alpha(x) \cdot \alpha(y) \cdot \alpha(x)^{-1} = \alpha(x) \cdot y \cdot \alpha(x)^{-1}$ . We thus conclude from assertion (vi) that  $\alpha(x) \cdot x^{-1} \in Z_{\hat{G}}(\hat{N}) = \{1\}$ , i.e., that  $\alpha(x) = x$ . This completes the proof of assertion (vii).  $\circ$ 

**Corollary 2.8. (Subgroups of Topological Fundamental Groups of Complex Hyperbolic Curves)** *Let  $Z$  be a hyperbolic curve over  $\mathbb{C}$ . Write  $\Pi_Z$  for the usual topological fundamental group of  $Z$ ;  $\hat{\Pi}_Z$  for the profinite completion of  $\Pi_Z$ . Let  $H \subseteq \Pi_Z$  be an infinite subgroup [such as a **cuspidal inertia group**!];  $\gamma \in \hat{\Pi}_Z$  an element such that*

$$\gamma \cdot H \cdot \gamma^{-1} \subseteq \Pi_Z \quad [\text{or, equivalently, } H \subseteq \gamma^{-1} \cdot \Pi_Z \cdot \gamma].$$

*Then  $\gamma \in \Pi_Z \cdot N_{\hat{\Pi}_Z}(H)$ , i.e.,  $\gamma \cdot H \cdot \gamma^{-1} = \delta \cdot H \cdot \delta^{-1}$ , for some  $\delta \in \Pi_Z$ . If, moreover,  $H$  is **nonabelian**, then  $\gamma \in \Pi_Z$ .*

**Remark 2.8.1.** Corollary 2.8 is an immediate consequence of Theorem 2.6. In fact, in the present series of papers, we shall only apply Corollary 2.8 in the case

<!-- page 60 -->
where  $Z$  is *non-proper*, and  $H$  is a *cuspidal inertia group*. In this case, the proof of Theorem 2.6 may be simplified somewhat, but we chose to include the general version given here, for the sake of completeness.

<!-- page 61 -->
### Section 3: Chains of $\Theta$ -Hodge Theaters

In the present §3, we construct *chains of “ $\Theta$ -Hodge theaters”*. Each “ $\Theta$ -Hodge theater” is to be thought of as a sort of **miniature model of the conventional scheme-theoretic arithmetic geometry** that surrounds the **theta function**. This miniature model is formulated via the theory of *Frobenioids* [cf. [FrdI]; [FrdII]; [EtTh], §3, §4, §5]. On the other hand, the *link* [cf. Corollary 3.7, (i)] between adjacent members of such chains is *purely Frobenioid-theoretic*, i.e., it lies outside the framework of ring theory/scheme theory. It is these chains of  $\Theta$ -Hodge theaters that form the *starting point* of the theory of the present series of papers.

**Definition 3.1.** We shall refer to as *initial  $\Theta$ -data* any collection of data

$$(\bar{F}/F, X_F, l, \underline{C}_K, \underline{\mathbb{V}}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \underline{\epsilon})$$

that satisfies the following conditions:

- (a)  $F$  is a *number field* such that  $\sqrt{-1} \in F$ ;  $\bar{F}$  is an *algebraic closure* of  $F$ . Write  $G_F \stackrel{\text{def}}{=} \text{Gal}(\bar{F}/F)$ .
- (b)  $X_F$  is a *once-punctured elliptic curve* [i.e., a hyperbolic curve of type  $(1, 1)$ ] over  $F$  that admits *stable reduction* over all  $v \in \mathbb{V}(F)^{\text{non}}$ . Write  $E_F$  for the *elliptic curve* over  $F$  determined by  $X_F$  [so  $X_F \subseteq E_F$ ];

$$X_F \rightarrow C_F$$

for the *hyperbolic orbicurve* [cf. §0] over  $F$  obtained by forming the stack-theoretic quotient of  $X_F$  by the unique  $F$ -involution [i.e., automorphism of order two] “ $-1$ ” of  $X_F$ ;  $F_{\text{mod}} \subseteq F$  for the *field of moduli* [cf., e.g., [AbsTopIII], Definition 5.1, (ii)] of  $X_F$ ;  $F_{\text{sol}} \subseteq \bar{F}$  for the *maximal solvable extension* of  $F_{\text{mod}}$  in  $\bar{F}$ ;  $\mathbb{V}_{\text{mod}} \stackrel{\text{def}}{=} \mathbb{V}(F_{\text{mod}})$ . Then

$$\mathbb{V}_{\text{mod}}^{\text{bad}} \subseteq \mathbb{V}_{\text{mod}}$$

is a *nonempty set* of nonarchimedean valuations of  $F_{\text{mod}}$  of *odd* residue characteristic such that  $X_F$  has *bad [i.e., multiplicative] reduction* at the elements of  $\mathbb{V}(F)$  that lie over  $\mathbb{V}_{\text{mod}}^{\text{bad}} \subseteq \mathbb{V}_{\text{mod}}$ . Write  $\mathbb{V}_{\text{mod}}^{\text{good}} \stackrel{\text{def}}{=} \mathbb{V}_{\text{mod}} \setminus \mathbb{V}_{\text{mod}}^{\text{bad}}$  [where we note that  $X_F$  may in fact have *bad* reduction at some of the elements of  $\mathbb{V}(F)$  that lie over  $\mathbb{V}_{\text{mod}}^{\text{good}} \subseteq \mathbb{V}_{\text{mod}}!$ ];  $\mathbb{V}(F)^{\square} \stackrel{\text{def}}{=} \mathbb{V}_{\text{mod}}^{\square} \times_{\mathbb{V}_{\text{mod}}} \mathbb{V}(F)$  for  $\square \in \{\text{bad, good}\}$ ;

$$\begin{aligned} \Pi_{X_F} &\stackrel{\text{def}}{=} \pi_1(X_F) \subseteq \Pi_{C_F} \stackrel{\text{def}}{=} \pi_1(C_F) \\ \Delta_X &\stackrel{\text{def}}{=} \pi_1(X_F \times_F \bar{F}) \subseteq \Delta_C \stackrel{\text{def}}{=} \pi_1(C_F \times_F \bar{F}) \end{aligned}$$

for the *étale fundamental groups* [relative to appropriate choices of base-points] of  $X_F$ ,  $C_F$ ,  $X_F \times_F \bar{F}$ ,  $C_F \times_F \bar{F}$ . [Thus, we have *natural exact sequences*  $1 \rightarrow \Delta_{(-)} \rightarrow \Pi_{(-)F} \rightarrow G_F \rightarrow 1$  for “ $(-)$ ” taken to be either “ $X$ ” or “ $C$ ”.] Here, we suppose further that the field extension  $F/F_{\text{mod}}$ 

<!-- page 62 -->
is *Galois* of degree *prime to*  $l$ , and that the  $2 \cdot 3$ -torsion points of  $E_F$  are *rational* over  $F$ .

(c)  $l$  is a *prime number*  $\geq 5$  such that the image of the outer homomorphism

$$G_F \rightarrow GL_2(\mathbb{F}_l)$$

determined by the  $l$ -torsion points of  $E_F$  contains the subgroup  $SL_2(\mathbb{F}_l) \subseteq GL_2(\mathbb{F}_l)$ ; write  $K \subseteq \overline{F}$  for the finite Galois extension of  $F$  determined by the kernel of this homomorphism. Also, we suppose that  $l$  is *prime* to the [residue characteristics of the] elements of  $\mathbb{V}_{\text{mod}}^{\text{bad}}$ , as well as to the *orders of the  $q$ -parameters* of  $E_F$  [i.e., in the terminology of [GenEll], Definition 3.3, the “local heights” of  $E_F$ ] at the primes of  $\mathbb{V}(F)^{\text{bad}}$ .

(d)  $\underline{C}_K$  is a *hyperbolic orbicurve of type  $(1, l\text{-tors})_\pm$*  [cf. [EtTh], Definition 2.1] over  $K$ , with  $K$ -core [cf. [CanLift], Remark 2.1.1; [EtTh], the discussion at the beginning of §2] given by  $C_K \stackrel{\text{def}}{=} C_F \times_F K$ . [Thus, by (c), it follows that  $\underline{C}_K$  is *completely determined*, up to isomorphism over  $F$ , by  $C_F$ .] In particular,  $\underline{C}_K$  determines, up to  $K$ -isomorphism, a *hyperbolic orbicurve  $\underline{X}_K$  of type  $(1, l\text{-tors})$*  [cf. [EtTh], Definition 2.1] over  $K$ , together with *natural cartesian diagrams*

$$\begin{array}{ccccccccc} \underline{X}_K & \rightarrow & X_F & & \Pi_{\underline{X}_K} & \rightarrow & \Pi_{X_F} & & \Delta_{\underline{X}} & \rightarrow & \Delta_X \\ \downarrow & & \downarrow & & \downarrow & & \downarrow & & \downarrow & & \downarrow \\ \underline{C}_K & \rightarrow & C_F & & \Pi_{\underline{C}_K} & \rightarrow & \Pi_{C_F} & & \Delta_{\underline{C}} & \rightarrow & \Delta_C \end{array}$$

of finite étale coverings of hyperbolic orbicurves and corresponding open immersions of profinite groups. Finally, we recall from [EtTh], Proposition 2.2, that  $\Delta_{\underline{C}}$  admits *uniquely determined* open subgroups  $\Delta_{\underline{X}} \subseteq \Delta_{\underline{C}} \subseteq \Delta_{\underline{C}}$ , which may be thought of as corresponding to finite étale coverings of  $\underline{C}_{\overline{F}} \stackrel{\text{def}}{=} \underline{C} \times_F \overline{F}$  by *hyperbolic orbicurves  $\underline{X}_{\overline{F}}$ ,  $\underline{C}_{\overline{F}}$  of type  $(1, l\text{-tors}^\Theta)$ ,  $(1, l\text{-tors}^\Theta)_\pm$* , respectively [cf. [EtTh], Definition 2.3].

(e)  $\underline{\mathbb{V}} \subseteq \mathbb{V}(K)$  is a subset that induces a *natural bijection*

$$\underline{\mathbb{V}} \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$$

— i.e., a *section* of the natural surjection  $\mathbb{V}(K) \rightarrow \mathbb{V}_{\text{mod}}$ . Write  $\underline{\mathbb{V}}^{\text{non}} \stackrel{\text{def}}{=} \underline{\mathbb{V}} \cap \mathbb{V}(K)^{\text{non}}$ ,  $\underline{\mathbb{V}}^{\text{arc}} \stackrel{\text{def}}{=} \underline{\mathbb{V}} \cap \mathbb{V}(K)^{\text{arc}}$ ,  $\underline{\mathbb{V}}^{\text{good}} \stackrel{\text{def}}{=} \underline{\mathbb{V}} \cap \mathbb{V}(K)^{\text{good}}$ ,  $\underline{\mathbb{V}}^{\text{bad}} \stackrel{\text{def}}{=} \underline{\mathbb{V}} \cap \mathbb{V}(K)^{\text{bad}}$ . For each  $\underline{v} \in \mathbb{V}(K)$ , we shall use the *subscript  $\underline{v}$*  to denote the result of base-changing hyperbolic orbicurves over  $F$  or  $K$  to  $K_{\underline{v}}$ . Thus, for each  $\underline{v} \in \mathbb{V}(K)$  lying under a  $\bar{v} \in \mathbb{V}(\overline{F})$ , we have *natural cartesian diagrams*

$$\begin{array}{ccccccccc} \underline{X}_{\bar{v}} & \rightarrow & \underline{X}_{\underline{v}} & \rightarrow & X_{\underline{v}} & & \Delta_{\underline{X}} & \rightarrow & \Pi_{\underline{X}_{\bar{v}}} & \rightarrow & \Pi_{\underline{X}_{\underline{v}}} \\ \downarrow & & \downarrow & & \downarrow & & \downarrow & & \downarrow & & \downarrow \\ \underline{C}_{\bar{v}} & \rightarrow & \underline{C}_{\underline{v}} & \rightarrow & C_{\underline{v}} & & \Delta_{\underline{C}} & \rightarrow & \Pi_{\underline{C}_{\bar{v}}} & \rightarrow & \Pi_{\underline{C}_{\underline{v}}} \end{array}$$

of profinite étale coverings of hyperbolic orbicurves and corresponding injections of profinite groups [i.e., *étale fundamental groups*]. Here, the

<!-- page 63 -->
*subscript  $\bar{v}$*  denotes base-change with respect to  $\bar{F} \hookrightarrow \bar{F}_{\bar{v}}$ ; the various profinite groups “ $\Pi_{(-)}$ ” admit *natural outer surjections* onto the decomposition group  $G_{\bar{v}} \subseteq G_K \stackrel{\text{def}}{=} \text{Gal}(\bar{F}/K)$  determined, up to  $G_K$ -conjugacy, by  $\bar{v}$ . If  $\bar{v} \in \mathbb{V}^{\text{bad}}$ , then we assume further that the hyperbolic orbicurve  $\underline{C}_{\bar{v}}$  is of type  $(1, \mathbb{Z}/l\mathbb{Z})_{\pm}$  [cf. [EtTh], Definition 2.5, (i)]. [Here, we note that it follows from the portion of (b) concerning 2-torsion points that the base field  $K_{\bar{v}}$  satisfies the assumption “ $K = \ddot{K}$ ” of [EtTh], Definition 2.5, (i).] Finally, we observe that when  $\bar{v} \in \mathbb{V}^{\text{bad}}$ , it follows from the theory of [EtTh], §2 — i.e., roughly speaking, “by extracting an  $l$ -th root of the theta function” — that  $\underline{X}_{\bar{v}}, \underline{C}_{\bar{v}}$  admit natural models

$$\underline{X}_{\bar{v}}, \quad \underline{C}_{\bar{v}}$$

over  $K_{\bar{v}}$ , which are hyperbolic orbicurves of type  $(1, (\mathbb{Z}/l\mathbb{Z})^{\Theta}), (1, (\mathbb{Z}/l\mathbb{Z})^{\Theta})_{\pm}$ , respectively [cf. [EtTh], Definition 2.5, (i)]; these models determine open subgroups  $\Pi_{\underline{X}_{\bar{v}}} \subseteq \Pi_{\underline{C}_{\bar{v}}} \subseteq \Pi_{\underline{C}_{\bar{v}}}$ . If  $\bar{v} \in \mathbb{V}^{\text{bad}}$ , then, relative to the notation of Remark 3.1.1 below, we shall write  $\Pi_{\bar{v}} \stackrel{\text{def}}{=} \Pi_{\underline{X}_{\bar{v}}}^{\text{tp}}$ .

(f)  $\underline{\epsilon}$  is a cusp of the hyperbolic orbicurve  $\underline{C}_K$  [cf. (d)] that arises from a nonzero element of the quotient “ $Q$ ” that appears in the definition of a “hyperbolic orbicurve of type  $(1, l\text{-tors})_{\pm}$ ” given in [EtTh], Definition 2.1. If  $\bar{v} \in \mathbb{V}$ , then let us write  $\underline{\epsilon}_{\bar{v}}$  for the cusp of  $\underline{C}_{\bar{v}}$  determined by  $\underline{\epsilon}$ . If  $\bar{v} \in \mathbb{V}^{\text{bad}}$ , then we assume that  $\underline{\epsilon}_{\bar{v}}$  is the cusp that arises from the canonical generator [up to sign] “ $\pm 1$ ” of the quotient “ $\widehat{\mathbb{Z}}$ ” that appears in the definition of a “hyperbolic orbicurve of type  $(1, \mathbb{Z}/l\mathbb{Z})_{\pm}$ ” given in [EtTh], Definition 2.5, (i). Thus, the data  $(X_K \stackrel{\text{def}}{=} X_F \times_F K, \underline{C}_K, \underline{\epsilon})$  determines hyperbolic orbicurves

$$\underline{X}_{\rightarrow K}, \quad \underline{C}_{\rightarrow K}$$

of type  $(1, l\text{-tors}), (1, l\text{-tors})_{\pm}$ , respectively [cf. Definition 1.1, Remark 1.1.2], as well as open subgroups  $\Pi_{\underline{X}_{\rightarrow K}} \subseteq \Pi_{\underline{C}_{\rightarrow K}} \subseteq \Pi_{\underline{C}_{\rightarrow K}}, \Delta_{\underline{X}_{\rightarrow K}} \subseteq \Delta_{\underline{C}_{\rightarrow K}} \subseteq \Delta_{\underline{C}_{\rightarrow K}}$ , and, for  $\bar{v} \in \mathbb{V}^{\text{good}}$ ,  $\Pi_{\underline{X}_{\bar{v}}} \subseteq \Pi_{\underline{C}_{\bar{v}}} \subseteq \Pi_{\underline{C}_{\bar{v}}}$ . If  $\bar{v} \in \mathbb{V}^{\text{good}}$ , then we shall write  $\Pi_{\bar{v}} \stackrel{\text{def}}{=} \Pi_{\underline{X}_{\bar{v}}}$ .

**Remark 3.1.1.** Relative to the notation of Definition 3.1, (e), suppose that  $\bar{v} \in \mathbb{V}^{\text{non}}$ . Then in addition to the various profinite groups  $\Pi_{(-)_{\bar{v}}}, \Delta_{(-)}$ , one also has corresponding tempered fundamental groups

$$\Pi_{(-)_{\bar{v}}}^{\text{tp}}; \quad \Delta_{(-)_{\bar{v}}}^{\text{tp}}$$

[cf. [André], §4; [SemiAnbd], Example 3.10], whose profinite completions may be identified with  $\Pi_{(-)_{\bar{v}}}, \Delta_{(-)}$ . Here, we note that unlike “ $\Delta_{(-)}$ ”, the topological group  $\Delta_{(-)_{\bar{v}}}^{\text{tp}}$  depends, a priori, on  $\bar{v}$ .

<!-- page 64 -->
## **Remark 3.1.2.**

(i) Observe that the open subgroup  $\Pi_{\underline{X}_K} \subseteq \Pi_{\underline{C}_K}$  may be *constructed group-theoretically from the topological group*  $\Pi_{\underline{C}_K}$ . Indeed, it follows immediately from the construction of the coverings “ $\underline{X}$ ”, “ $\underline{C}$ ” in the discussion at the beginning of [EtTh], §2 [cf. also [AbsAnab], Lemma 1.1.4, (i)], that the closed subgroup  $\Delta_{\underline{X}} \subseteq \Pi_{\underline{C}_K}$  may be characterized by a rather simple explicit algorithm. Since the decomposition groups of  $\Pi_{\underline{C}_K}$  at the *nonzero cusps* — i.e., the cusps whose inertia groups are contained in  $\Delta_{\underline{X}}$  [cf. the discussion at the beginning of §1] — are also *group-theoretic* [cf., e.g., [AbsTopI], Lemma 4.5, as well as Remark 1.2.2, (ii), of the present paper], the above observation follows immediately from the easily verified fact that the image of any of these decomposition groups associated to nonzero cusps coincides with the image of  $\Pi_{\underline{X}_K}$  in  $\Pi_{\underline{C}_K}/\Delta_{\underline{X}}$ .

(ii) In light of the observation of (i), it makes sense to adopt the following convention:

Instead of applying the *group-theoretic reconstruction algorithm* of [AbsTopIII], Theorem 1.9 [cf. also the discussion of [AbsTopIII], Remark 2.8.3], directly to  $\Pi_{\underline{C}_K}$  [or topological groups isomorphic to  $\Pi_{\underline{C}_K}$ ], we shall apply this reconstruction algorithm to the *open subgroup*  $\Pi_{\underline{X}_K} \subseteq \Pi_{\underline{C}_K}$  to reconstruct the *function field of*  $\underline{X}_K$ , equipped with its *natural Gal*( $\underline{X}_K/\underline{C}_K$ )  $\cong \Pi_{\underline{C}_K}/\Pi_{\underline{X}_K}\text{-action}$ .

In this context, we shall refer to this approach of applying [AbsTopIII], Theorem 1.9, as the  **$\Theta$ -approach** to [AbsTopIII], Theorem 1.9. Note that, for  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$  (respectively,  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ), one may also adopt a “ $\Theta$ -approach” to applying [AbsTopIII], Theorem 1.9, to  $\Pi_{\underline{C}_v}$  or [by applying Corollary 1.2]  $\Pi_{\underline{X}_{\underline{v}}}, \Pi_{\underline{C}_{\underline{v}}}$  (respectively, to  $\Pi_{\underline{C}_v}^{\text{tp}}$  or [by applying [EtTh], Proposition 2.4]  $\Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}$ ). In the present series of papers, we shall always think of [AbsTopIII], Theorem 1.9 [as well as the other results of [AbsTopIII] that arise as consequences of [AbsTopIII], Theorem 1.9] as being applied to [isomorphs of]  $\Pi_{\underline{C}_K}$  or, for  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$  (respectively,  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ),  $\Pi_{\underline{C}_v}, \Pi_{\underline{X}_{\underline{v}}}, \Pi_{\underline{C}_{\underline{v}}}$  (respectively,  $\Pi_{\underline{C}_v}^{\text{tp}}, \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}$ ) via the “ $\Theta$ -approach” [cf. also Remark 3.4.3, (i), below].

(iii) Recall from the discussion at the beginning of [EtTh], §2, the *tautological extension*

$$1 \rightarrow \Delta_{\Theta} \rightarrow \Delta_X^{\Theta} \rightarrow \Delta_X^{\text{ell}} \rightarrow 1$$

— where  $\Delta_{\Theta} \stackrel{\text{def}}{=} [\Delta_X, \Delta_X]/[\Delta_X, [\Delta_X, \Delta_X]]; \Delta_X^{\Theta} \stackrel{\text{def}}{=} \Delta_X/[\Delta_X, [\Delta_X, \Delta_X]]; \Delta_X^{\text{ell}} \stackrel{\text{def}}{=} \Delta_X^{\text{ab}}$ . The extension class  $\in H^2(\Delta_X^{\text{ell}}, \Delta_{\Theta})$  of this extension determines a *tautological isomorphism*

$$M_X \xrightarrow{\sim} \Delta_{\Theta}$$

— where we recall from [AbsTopIII], Theorem 1.9, (b), that the module “ $M_X$ ” of [AbsTopIII], Theorem 1.9, (b) [cf. also [AbsTopIII], Proposition 1.4, (ii); [AbsTopIII], Remark 1.10.1, (ii)], may be *naturally identified* with  $\text{Hom}(H^2(\Delta_X^{\text{ell}}, \hat{\mathbb{Z}}), \hat{\mathbb{Z}})$ . In particular, we obtain a *tautological isomorphism*

$$M_{\underline{X}} \xrightarrow{\sim} (l \cdot \Delta_{\Theta})$$

<!-- page 65 -->
[i.e., since  $[\Delta_X : \Delta_{\underline{X}}] = l$ ]. In particular, we observe that if we write  $\Pi_{C_{F_{\text{mod}}}}$  for the étale fundamental group of the orbicurve  $C_{F_{\text{mod}}}$  discussed in Remark 3.1.7, (i), below, then  $M_{\underline{X}} \xrightarrow{\sim} (l \cdot \Delta_{\Theta})$  may be regarded as a *characteristic subquotient* of  $\Pi_{C_{F_{\text{mod}}}}$ , hence admits a *natural conjugation action* by  $\Pi_{C_{F_{\text{mod}}}}$ . From the point of view of the theory of the present series of papers, the **significance** of the “ $\Theta$ -approach” lies precisely in the existence of this tautological isomorphism  $M_{\underline{X}} \xrightarrow{\sim} (l \cdot \Delta_{\Theta})$ , which will be applied in [IUTchII] at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . That is to say, the  $\Theta$ -approach involves applying the reconstruction algorithm of [AbsTopIII], Theorem 1.9, via the cyclotome  $M_{\underline{X}}$ , which may be identified, via the above tautological isomorphism, with the cyclotome  $(l \cdot \Delta_{\Theta})$ , which plays a central role in the theory of [EtTh] — cf., especially, the discussion of “*cyclotomic rigidity*” in [EtTh], Corollary 2.19, (i).

(iv) If one thinks of the prime number  $l$  as being “*large*”, then the role played by the covering  $\underline{X}$  in the above discussion of the “ $\Theta$ -approach” is reminiscent of the role played by the *universal covering of a complex elliptic curve by the complex plane* in the holomorphic reconstruction theory of [AbsTopIII], §2 [cf., e.g., [AbsTopIII], Propositions 2.5, 2.6].

**Remark 3.1.3.** Since  $\mathbb{V}_{\text{mod}}^{\text{bad}} \neq \emptyset$  [cf. Definition 3.1, (b)], it follows immediately from Definition 3.1, (d), (e), (f), that the data  $(\overline{F}/F, X_F, l, \underline{C}_K, \underline{\mathbb{V}}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \epsilon)$  is, in fact, *completely determined* by the data  $(\overline{F}/F, X_F, \underline{C}_K, \underline{\mathbb{V}}, \mathbb{V}_{\text{mod}}^{\text{bad}})$ , and that  $\underline{C}_K$  is *completely determined up to  $K$ -isomorphism* by the data  $(\overline{F}/F, X_F, l, \underline{\mathbb{V}})$ . Finally, we remark that for given data  $(X_F, l, \mathbb{V}_{\text{mod}}^{\text{bad}})$ , distinct choices of “ $\underline{\mathbb{V}}$ ” will not affect the theory in any significant way.

**Remark 3.1.4.** It follows immediately from the definitions that at each  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  [which is necessarily *prime to  $l$*  — cf. Definition 3.1, (c)] (respectively, each  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$  which is *prime to  $l$* ; each  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$ ),  $\underline{X}_{\underline{v}}$  (respectively,  $\underline{X}_{\underline{v}}; \underline{X}_{\underline{v}}$ ) admits a *stable model* over the ring of integers of  $K_{\underline{v}}$ .

**Remark 3.1.5.** Note that since the 3-torsion points of  $E_F$  are *rational* over  $F$ , and  $F$  is *Galois* over  $F_{\text{mod}}$  [cf. Definition 3.1, (b)], it follows [cf., e.g., [IUTchIV], Proposition 1.8, (iv)] that  $K$  is *Galois* over  $F_{\text{mod}}$ . In addition to working with the *field*  $F_{\text{mod}}$  and various extensions of  $F_{\text{mod}}$  contained in  $\overline{F}$ , we shall also have occasion to work with the *algebraic stack*

$$S_{\text{mod}} \stackrel{\text{def}}{=} \text{Spec}(\mathcal{O}_K) // \text{Gal}(K/F_{\text{mod}})$$

obtained by forming the *stack-theoretic quotient* [i.e., “//”] of the spectrum of the ring of integers  $\mathcal{O}_K$  of  $K$  by the Galois group  $\text{Gal}(K/F_{\text{mod}})$ . Thus, any finite extension  $L \subseteq \overline{F}$  of  $F_{\text{mod}}$  in  $\overline{F}$  determines, by forming the integral closure of  $S_{\text{mod}}$  in  $L$ , an algebraic stack  $S_{\text{mod},L}$  over  $S_{\text{mod}}$ . In particular, by considering *arithmetic line bundles* over such  $S_{\text{mod},L}$ , one may associate to any finite quotient  $\text{Gal}(\overline{F}/F_{\text{mod}}) \rightarrow Q$  a *Frobenioid* via [the easily verified “*stack-theoretic version*” of] the construction of [FrdI], Example 6.3. One verifies immediately that an appropriate analogue of [FrdI], Theorem 6.4, holds for such stack-theoretic versions of the Frobenioids constructed in [FrdI], Example 6.3. Also, we observe that upon passing to either the

<!-- page 66 -->
*perfection* or the *realification*, such stack-theoretic versions become *naturally isomorphic* to the non-stack-theoretic versions [i.e., of [FrdI], Example 6.3, as stated].

**Remark 3.1.6.** In light of the important role played by the various orbicurves constructed in [EtTh], §2, in the present series of papers, we take the opportunity to correct an unfortunate — albeit in fact *irrelevant*! — error in [EtTh]. In the discussion preceding [EtTh], Definition 2.1, one must in fact assume that the integer  $l$  is *odd* in order for the quotient  $\overline{\Delta}_X$  to be *well-defined*. Since, ultimately, in [EtTh] [cf. the discussion following [EtTh], Remark 5.7.1], as well as in the present series of papers, this is the only case that is of interest, this oversight does not affect either the present series of papers or the bulk of the remainder of [EtTh]. Indeed, the only places in [EtTh] where the case of *even*  $l$  is used are [EtTh], Remark 2.2.1, and the application of [EtTh], Remark 2.2.1, in the proof of [EtTh], Proposition 2.12, for the orbicurves “ $\underline{C}$ ”. Thus, [EtTh], Remark 2.2.1, must be *deleted*; in [EtTh], Proposition 2.12, one must in fact *exclude* the case where the orbicurve under consideration is “ $\underline{C}$ ”. On the other hand, this theory involving [EtTh], Proposition 2.12 [cf., especially, [EtTh], Corollaries 2.18, 2.19] is only applied *after* the discussion following [EtTh], Remark 5.7.1, i.e., which only treats the curves “ $\underline{X}$ ”. That is to say, ultimately, in [EtTh], as well as in the present series of papers, one is only interested in the curves “ $\underline{X}$ ”, whose treatment only requires the case of *odd*  $l$ .

## **Remark 3.1.7.**

(i) Observe that it follows immediately from the definition of  $F_{\text{mod}}$  and the *K-coricity* of  $C_K$  [cf. Definition 3.1, (b), (d)] that  $C_F$  admits a *unique* [up to unique isomorphism] *model*

$$C_{F_{\text{mod}}}$$

over  $F_{\text{mod}}$ . If  $v \in \mathbb{V}_{\text{mod}}$ , then we shall write  $C_v$  for the result of base-changing this model to  $(F_{\text{mod}})_v$ . When applying the *group-theoretic reconstruction algorithm* of [AbsTopIII], Theorem 1.9 [cf. Remark 3.1.2, (ii)], it will frequently be useful to consider certain **special types of rational functions** on  $C_{F_{\text{mod}}}$  and  $C_v$ , as follows. Let  $L$  be a *field* which is equal either to  $F_{\text{mod}}$  or to  $(F_{\text{mod}})_v$  for some  $v \in \mathbb{V}_{\text{mod}}$ . Write  $C_L$  for the model just discussed of  $C_F$  over  $L$ . Thus, one verifies immediately that the *coarse space*  $|C_L|$  associated to the algebraic stack  $C_L$  is isomorphic to the **affine line** over  $L$ . Now suppose that we are given an *algebraic closure*  $\overline{L}_C$  of the *function field*  $L_C$  of  $C_L$ . Write  $\overline{L}$  for the algebraic closure of  $L$  determined by  $\overline{L}_C$ . We shall refer to a closed point of the proper smooth curve determined by some finite subextension  $\subseteq \overline{L}_C$  of  $L_C$  as a *critical point* if it maps to a closed point of the [proper smooth] compactification  $|C_L|^{\text{cpt}}$  of  $|C_L|$  that arises from one of the *2-torsion points* of  $E_F$ ; we shall refer to a critical point which does *not* map to the closed point of  $|C_L|^{\text{cpt}}$  that arises from the unique *cusp* of  $C_L$  as *strictly critical*. Thus, as one might imagine from the *central importance of 2-torsion points in the elementary theory of elliptic curves*, the strictly critical points of  $|C_L|^{\text{cpt}}$  may be thought of as the “**most fundamental/canonical non-cuspidal points**” of  $|C_L|^{\text{cpt}}$ . We shall refer to a rational function  $f \in L_C$  on  $C_L$  as  *$\kappa$ -coric* — where we think of the  $\kappa$  as standing for “**Kummer**” — if

<!-- page 67 -->
- · whenever  $f \notin L$ , it holds that, over  $\bar{L}$ ,  $f$  has *precisely one pole* [of unrestricted order], but *at least two distinct zeroes*;
- · the divisor of *zeroes and poles* of  $f$  is *defined over a number field* and *avoids the critical points*;
- ·  $f$  restricts to a *root of unity* at *every strictly critical* point of  $|C_L|^{cpt}$ .

Thus, the first displayed condition, taken together with the latter portion of the second displayed condition, may be understood as the condition that *there exist a unique non-critical  $L$ -rational point* of  $|C_L|^{cpt}$  with respect to which [i.e., if one takes this  $L$ -rational point to be the “point at infinity”]  $f$  may be thought of as a **polynomial** on the **affine line** over  $L$  with *non-critical zeroes*. In particular, it follows from the first displayed condition that, whenever  $f \notin L$ , it is *never* the case that *both*  $f$  and  $f^{-1}$  are  $\kappa$ -coric. By contrast, the third displayed condition may be understood as the condition that *restriction to the strictly critical* points determines a sort of **canonical splitting up to roots of unity** [which will play an *important role* in the present series of papers — cf., e.g., the discussion of Example 5.1, (v); Definition 5.2, (vi), (viii); Remark 5.2.3, below] of the set of nonzero constant [i.e.,  $L$ -] multiples of  $\kappa$ -coric functions into a direct product, up to roots of unity, of the set of  $\kappa$ -coric functions and the set of nonzero elements of  $L$ . In particular, it follows from the third displayed condition that if  $c \in L$  and  $f \in L_C$  are such that *both*  $f$  and  $c \cdot f$  are  $\kappa$ -coric, then  $c$  is a *root of unity*.

(ii) We maintain the notation of (i). Let  $L^\square$  be an *intermediate field* between  $L$  and  $\bar{L}$  that is *solvably closed* [cf. [GlSol], Definition 1, (i)], i.e., has no nontrivial abelian extensions. Observe that, since  $|C_L|^{cpt}$  has *precisely 4 critical points*, it follows immediately from the **elementary theory of polynomial functions on the affine line over  $L$**  [i.e., the complement in  $|C_L|^{cpt}$  of some  $L$ -rational point  $|C_L|^{cpt}$ ] that there exists a  $\kappa$ -coric  $f_{\text{sol}} \in L_C$  [i.e., a rational function on the affine line over  $L$ ] of degree 4. In particular, it follows immediately *from the elementary theory of polynomial functions on the affine line* [i.e.,  $|C_L|$ ] over  $L$  [together with “Hensel’s lemma” — cf., e.g., the method of proof of [AbsTopII], Lemma 2.1] (respectively, from the existence of  $f_{\text{sol}}$  [together with the well-known fact that the *symmetric group on 4 letters* is solvable]) that

every element of  $L$  (respectively,  $L^\square$ ) appears as a value of some  $\kappa$ -coric rational function on  $C_L$  at some  $L$ - (respectively,  $L^{\square-}$ ) valued point of  $C_L$  that is *not critical*.

If  $L = F_{\text{mod}}$ , then write  $\mathcal{U}_L$  for the group  $\bar{L}^\times$  of nonzero elements of  $\bar{L}$ ; if  $L = (F_{\text{mod}})_v$  for some  $v \in \mathbb{V}_{\text{mod}}$ , then write  $\mathcal{U}_{\bar{L}}$  for the group of units [i.e., relative to the unique valuation on  $\bar{L}$  that extends  $v$ ] of  $\bar{L}$ . We shall say that an element  $f \in \bar{L}_C$  is  $\infty\kappa$ -coric if there exists a positive integer  $n$  such that  $f^n$  is a  $\kappa$ -coric element of  $L_C$ ; we shall say that an element  $f \in \bar{L}_C$  is  $\infty\kappa\times$ -coric if there exists an element  $c \in \mathcal{U}_L$  such that  $c \cdot f \in \bar{L}_C$  is  $\infty\kappa$ -coric. Thus, an element  $f \in L_C$  is  $\kappa$ -coric if and only if it is  $\infty\kappa$ -coric. Also, one verifies immediately that

an  $\infty\kappa\times$ -coric element  $f \in \bar{L}_C$  is  $\infty\kappa$ -coric if and only if it restricts to a *root of unity* at *some* [or, equivalently, *every*] *strictly critical* point of the proper smooth curve determined by some finite subextension  $\subseteq \bar{L}_C$  of the function field  $L_C$  that contains  $f$ .

<!-- page 68 -->
Finally, one verifies immediately that the operation of multiplication determines a structure of *pseudo-monoid* [cf. §0] on the sets of  $\kappa$ -,  $\infty\kappa$ -, and  $\infty\kappa\times$ -coric rational functions; moreover, in the case of  $\infty\kappa$ - and  $\infty\kappa\times$ -coric rational functions, the resulting pseudo-monoid is *divisible* and *cyclotomic*. These pseudo-monoids will be of use in discussions concerning the **Kummer theory** of rational functions on  $C_L$  [cf. Example 5.1, (i), (v); Definition 5.2, (v), (vi), (vii), (viii), below].

(iii) We maintain the notation of (i) and (ii) and assume further that  $L = F_{\text{mod}}$ ,  $\bar{L} = \overline{F}$ . We shall say that an element  $f \in \bar{L}_C$  is  $\kappa$ -solvable if it is an  $F_{\text{sol}}^\times$ -multiple [cf. Definition 3.1, (b)] of a  $\infty\kappa$ -coric element of  $\bar{L}_C$ . Thus, one verifies immediately that an element  $f \in \bar{L}_C$  is  $\kappa$ -solvable if and only if there exists a positive integer  $n$  such that  $f^n$  is a  $\infty\kappa\times$ -coric element of  $F_{\text{sol}} \cdot L_C$ . Write  $F(\mu_l) \subseteq K$  for the subextension of  $K$  generated by the  $l$ -th roots of unity;  $L_C(\kappa\text{-sol}) \subseteq \bar{L}_C$  for the subfield of  $\bar{L}_C$  generated by the  $\kappa$ -solvable elements of  $\bar{L}_C$ ;  $L_C(\underline{C}_K) \subseteq \bar{L}_C$  for the subfield of  $\bar{L}_C$  generated over  $L_C$  by the images of the  $F(\mu_l) \cdot L_C$ -linear embeddings into  $\bar{L}_C$  of the *function field* of  $\underline{C}_K$ . Thus, the fact that the extension  $F/F_{\text{mod}}$  is *Galois* of degree *prime to*  $l$  [cf. Definition 3.1, (b)] implies that

the subgroup  $\text{Gal}(K/F(\mu_l)) \subseteq \text{Gal}(K/F_{\text{mod}})$  is *normal* and may be characterized as the **unique subgroup** of  $\text{Gal}(K/F_{\text{mod}})$  that is [abstractly] **isomorphic to**  $SL_2(\mathbb{F}_l)$ 

[cf. Remark 3.1.5; [GenEll], Lemma 3.1, (i)]. Moreover, we observe that it follows immediately from the well-known fact that the finite group  $SL_2(\mathbb{F}_l)$  is *perfect* [cf. Definition 3.1, (c); [GenEll], Lemma 3.1, (ii)], together with the definition of the term “ $\infty\kappa\times$ -coric” [cf., especially, the fact that the *zeroes and poles avoid the critical points*!], that

the subfields  $L_C(\underline{C}_K) \subseteq \bar{L}_C \supseteq F(\mu_l) \cdot L_C(\kappa\text{-sol})$  are **linearly disjoint** over  $F(\mu_l) \cdot L_C$ .

In particular, it follows that there is a *natural isomorphism*

$$\text{Gal}(L_C(\underline{C}_K)/F(\mu_l) \cdot L_C) \xrightarrow{\sim} \text{Gal}(L_C(\underline{C}_K) \cdot L_C(\kappa\text{-sol})/F(\mu_l) \cdot L_C(\kappa\text{-sol}))$$

— i.e., one may regard  $\text{Gal}(L_C(\underline{C}_K)/F(\mu_l) \cdot L_C)$  as being equipped with an *action on*  $L_C(\underline{C}_K) \cdot L_C(\kappa\text{-sol})$  that *restricts to the trivial action* on  $F(\mu_l) \cdot L_C(\kappa\text{-sol})$ .

(iv) We maintain the notation of (iii). In the following, we shall write “ $\text{Out}(-)$ ” for the group of outer automorphisms of the topological group in parentheses. Consider the *tautological exact sequence of Galois groups*

$$1 \rightarrow \text{Gal}(\bar{L}_C/L_C(\kappa\text{-sol})) \rightarrow \text{Gal}(\bar{L}_C/L_C) \rightarrow \text{Gal}(L_C(\kappa\text{-sol})/L_C) \rightarrow 1$$

[cf. the discussion of (iii)]. Let us refer to a subgroup of  $\text{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))$  as a  $\kappa$ -sol-open subgroup if it is the intersection with  $\text{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))$  of a normal open subgroup of  $\text{Gal}(\bar{L}_C/L_C)$ . Thus, the subgroups

$$\begin{aligned} \text{Aut}^{\kappa\text{-sol}}(\text{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))) &\subseteq \text{Aut}(\text{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))) \\ \text{Out}^{\kappa\text{-sol}}(\text{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))) &\subseteq \text{Out}(\text{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))) \end{aligned}$$

<!-- page 69 -->
of automorphisms/outer automorphisms of the topological group  $\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))$  that preserve each  $\kappa$ -sol-open subgroup — i.e., of “ $\kappa$ -sol-automorphisms/ $\kappa$ -sol-outer automorphisms” — admit *natural compatible homomorphisms*

$$\begin{aligned} \mathrm{Aut}^{\kappa\text{-sol}}(\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))) &\rightarrow \mathrm{Aut}(Q) \\ \mathrm{Out}^{\kappa\text{-sol}}(\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))) &\rightarrow \mathrm{Out}(Q) \end{aligned}$$

for each quotient  $\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol})) \rightarrow Q$  by a  $\kappa$ -sol-open subgroup. The kernels of these natural homomorphisms [for varying “ $Q$ ”] determine *natural profinite topologies* on  $\mathrm{Aut}^{\kappa\text{-sol}}(\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))), \mathrm{Out}^{\kappa\text{-sol}}(\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))),$  with respect to which each arrow of the *commutative diagram of homomorphisms*

$$\begin{array}{ccc} \mathrm{Gal}(\bar{L}_C/L_C) & \longrightarrow & \mathrm{Aut}^{\kappa\text{-sol}}(\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))) \\ \downarrow & & \downarrow \\ \mathrm{Gal}(L_C(\kappa\text{-sol})/L_C) & \longrightarrow & \mathrm{Out}^{\kappa\text{-sol}}(\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))) \end{array}$$

that arises, via conjugation, from the *exact sequence* considered above is *continuous*. Finally, we observe that

 $\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))$  is **center-free**; in particular, the above commutative diagram of homomorphisms of topological groups is **cartesian**.

Indeed, let us first observe that it follows immediately from the definitions that  $\mathrm{Gal}(\bar{F} \cdot L_C(\kappa\text{-sol})/\bar{F} \cdot L_C)$  is *abelian*. Thus, it follows formally, by applying Lemma 2.7, (vi), (vii), to the *geometric fundamental groups* of the various *genus zero affine hyperbolic curves* whose *function field* is equal to  $L_C$ , that the *conjugacy action* by any element  $\alpha$  in the *center* of  $\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))$  on such a [center-free] geometric fundamental group is *trivial* and hence, by [the special case that was already known to *Belyi* of] the *Galois injectivity* result discussed in [NodNon], Theorem C, that  $\alpha$  is the identity element of  $\mathrm{Gal}(\bar{L}_C/L_C(\kappa\text{-sol}))$ , as desired.

Given *initial  $\Theta$ -data* as in Definition 3.1, the theory of Frobenioids given in [FrdI], [FrdII], [EtTh] allows one to construct various *associated Frobenioids*, as follows.

**Example 3.2. Frobenioids at Bad Nonarchimedean Primes.** Let  $\underline{v} \in \mathbb{V}^{\mathrm{bad}} = \mathbb{V} \cap \mathbb{V}(K)^{\mathrm{bad}}$ . The theory of the “*Frobenioid-theoretic theta function*” discussed in [EtTh], §5, may be thought of as a sort of *formal, category-theoretic* way to formulate various *elementary classical facts* [which are reviewed in [EtTh], §1] concerning the theory of the *line bundles* and *divisors* related to the *classical theta function* on a *Tate curve* over an MLF. We give a brief review of this theory of [EtTh], §5, as follows:

(i) By the theory of [EtTh], the hyperbolic curve  $\underline{X}_{\underline{v}}$  determines a *tempered Frobenioid*

$$\underline{=}_{\underline{v}}$$

<!-- page 70 -->
[i.e., the Frobenioid denoted “ $\mathcal{C}$ ” in the discussion at the beginning of [EtTh], §5; cf. also the discussion of Remark 3.2.4 below] over a *base category*

$$\mathcal{D}_{\underline{v}}$$

[i.e., the category denoted “ $\mathcal{D}$ ” in the discussion at the beginning of [EtTh], §5]. We recall from the theory of [EtTh] that  $\mathcal{D}_{\underline{v}}$  may be thought of as the *category of connected tempered coverings* — i.e., “ $\mathcal{B}^{\text{temp}}(\underline{X}_{\underline{v}})^0$ ” in the notation of [EtTh], Example 3.9 — of the hyperbolic curve  $\underline{X}_{\underline{v}}$ . In the following, we shall write

$$\mathcal{D}_{\underline{v}}^+ \stackrel{\text{def}}{=} \mathcal{B}(K_{\underline{v}})^0$$

[cf. the notational conventions concerning categories discussed in §0]. Also, we observe that  $\mathcal{D}_{\underline{v}}^+$  may be naturally regarded [by pulling back finite étale coverings via the structure morphism  $\underline{X}_{\underline{v}} \rightarrow \text{Spec}(K_{\underline{v}})$ ] as a *full subcategory*

$$\mathcal{D}_{\underline{v}}^+ \subseteq \mathcal{D}_{\underline{v}}$$

of  $\mathcal{D}_{\underline{v}}$ , and that we have a *natural functor*  $\mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}_{\underline{v}}^+$ , which is *left-adjoint* to the natural inclusion functor  $\mathcal{D}_{\underline{v}}^+ \hookrightarrow \mathcal{D}_{\underline{v}}$  [cf. [FrdII], Example 1.3, (ii)]. If  $(-)$  is an object of  $\mathcal{D}_{\underline{v}}$ , then we shall denote by “ $\mathbb{T}_{(-)}$ ” the *Frobenius-trivial object* [a notion which is *category-theoretic* — cf. [FrdI], Definition 1.2, (iv); [FrdI], Corollary 4.11, (iv); [EtTh], Proposition 5.1] of  $\underline{\mathcal{F}}_{\underline{v}}$  [which is completely determined up to isomorphism] that lies over “ $(-)$ ”.

(ii) Next, let us recall [cf. [EtTh], Proposition 5.1; [FrdI], Corollary 4.10] that the *birationalization*

$$\underline{\mathcal{F}}_{\underline{v}}^\div \stackrel{\text{def}}{=} \underline{\mathcal{F}}_{\underline{v}}^{\text{birat}}$$

may be *reconstructed category-theoretically from*  $\underline{\mathcal{F}}_{\underline{v}}$  [cf. Remark 3.2.1 below]. Write

$$\ddot{\underline{Y}}_{\underline{v}} \rightarrow \underline{X}_{\underline{v}}$$

for the tempered covering determined by the object “ $\ddot{\underline{Y}}_{\underline{v}}$ ” in the discussion at the beginning of [EtTh], §5. Thus, we may think of  $\ddot{\underline{Y}}_{\underline{v}}$  as an object of  $\mathcal{D}_{\underline{v}}$  [cf. the object “ $A_{\circlearrowleft}^{\text{bs}}$ ” of [EtTh], §5, in the “double underline case”]. Then let us recall the “*Frobenioid-theoretic  $l$ -th root of the theta function*”, which is *normalized* so as to attain the value 1 at the point “ $\sqrt{-1}$ ” [cf. [EtTh], Theorem 5.7]; we shall denote the *reciprocal* of [i.e., “1 over”] this theta function by

$$\underline{\Theta}_{\underline{v}} \in \mathcal{O}^\times(\mathbb{T}_{\ddot{\underline{Y}}_{\underline{v}}}^\div)$$

— where we use the superscript “ $\div$ ” to denote the image in  $\underline{\mathcal{F}}_{\underline{v}}^\div$  of an object of  $\underline{\mathcal{F}}_{\underline{v}}$ . Here, we recall that  $\underline{\Theta}_{\underline{v}}$  is *completely determined* up to multiplication by a  $2l$ -th root of unity [i.e., an element of  $\mu_{2l}(\mathbb{T}_{\ddot{\underline{Y}}_{\underline{v}}}^\div)$ ] and the *action of the group of automorphisms*

<!-- page 71 -->
 $l \cdot \underline{\mathbb{Z}} \subseteq \text{Aut}(\mathbb{T}_{\underline{Y}_v})$  [i.e., we write  $\underline{\mathbb{Z}}$  for the group denoted “ $\underline{\mathbb{Z}}$ ” in [EtTh], Theorem 5.7; cf. also the discussion preceding [EtTh], Definition 1.9]. Moreover, we recall from the theory of [EtTh], §5 [cf. the discussion at the beginning of [EtTh], §5; [EtTh], Theorem 5.7] that

 $\mathbb{T}_{\underline{Y}_v}$  [regarded up to isomorphism] and  
 $\underline{\Theta}_v$  [regarded up to the  $\mu_{2l}(\mathbb{T}_{\underline{Y}_v}^\div)$ ,  $l \cdot \underline{\mathbb{Z}}$  indeterminacies discussed above]

may be *reconstructed category-theoretically from*  $\underline{\mathcal{F}}_v$  [cf. Remark 3.2.1 below].

(iii) Next, we recall from [EtTh], Corollary 3.8, (ii) [cf. also [EtTh], Proposition 5.1], that the  $p_v$ -adic Frobenioid constituted by the “base-field-theoretic hull” [cf. [EtTh], Remark 3.6.2]

$$\mathcal{C}_v \subseteq \underline{\mathcal{F}}_v$$

[i.e., we write  $\mathcal{C}_v$  for the subcategory “ $\mathcal{C}^{\text{bs-fld}}$ ” of [EtTh], Definition 3.6, (iv)] may be *reconstructed category-theoretically from*  $\underline{\mathcal{F}}_v$  [cf. Remark 3.2.1 below].

(iv) Write  $q_v$  for the  $q$ -parameter of the elliptic curve  $E_v$  over  $K_v$ . Thus, we may think of  $q_v$  as an element  $q_v \in \mathcal{O}^{\triangleright}(\mathbb{T}_{\underline{X}_v}) (\cong \mathcal{O}_{K_v}^{\triangleright})$ . Note that it follows from our assumption concerning 2-torsion [cf. Definition 3.1, (b)], together with the definition of “ $K$ ” [cf. Definition 3.1, (c)], that  $q_v$  admits a  $2l$ -th root in  $\mathcal{O}^{\triangleright}(\mathbb{T}_{\underline{X}_v}) (\cong \mathcal{O}_{K_v}^{\triangleright})$ . Then one computes immediately from the final formula of [EtTh], Proposition 1.4, (ii), that the value of  $\underline{\Theta}_v$  at  $\sqrt{-q_v}$  is equal to

$$\underline{q}_v \stackrel{\text{def}}{=} q_v^{1/2l} \in \mathcal{O}^{\triangleright}(\mathbb{T}_{\underline{X}_v})$$

— where the notation “ $q_v^{1/2l}$ ” [hence also  $\underline{q}_v$ ] is *completely determined up to a  $\mu_{2l}(\mathbb{T}_{\underline{X}_v})$ -multiple*. Write  $\Phi_{\mathcal{C}_v}$  for the *divisor monoid* [cf. [FrdI], Definition 1.1, (iv)] of the  $p_v$ -adic Frobenioid  $\mathcal{C}_v$ . Then the image of  $\underline{q}_v$  determines a *constant section* [i.e., a sub-monoid on  $\mathcal{D}_v$  isomorphic to  $\mathbb{N}$ ] “ $\log_{\Phi}(\underline{q}_v)$ ” of  $\Phi_{\mathcal{C}_v}$ . Moreover, the resulting submonoid [cf. Remark 3.2.2 below]

$$\Phi_{\mathcal{C}_v^+} \stackrel{\text{def}}{=} \mathbb{N} \cdot \log_{\Phi}(\underline{q}_v)|_{\mathcal{D}_v^+} \subseteq \Phi_{\mathcal{C}_v}|_{\mathcal{D}_v^+}$$

determines a  $p_v$ -adic Frobenioid with base category given by  $\mathcal{D}_v^+}$  [cf. [FrdII], Example 1.1, (ii)]

$$\mathcal{C}_v^+ \quad (\subseteq \mathcal{C}_v \subseteq \underline{\mathcal{F}}_v \rightarrow \underline{\mathcal{F}}_v^\div)$$

— which may be thought of as a subcategory of  $\mathcal{C}_v$ . Also, we observe that [since the  $q$ -parameter  $\underline{q}_v \in K_v$ , it follows that]  $\underline{q}_v$  determines a  $\mu_{2l}(-)$ -orbit of *characteristic splittings* [cf. [FrdI], Definition 2.3]

$$\tau_v^+$$

<!-- page 72 -->
on  $\mathcal{C}_v^+$ .

(v) Next, let us recall that the *base field* of  $\check{Y}_v$  is equal to  $K_v$  [cf. the discussion of Definition 3.1, (e)]. Write

$$\mathcal{D}_v^\Theta \subseteq (\mathcal{D}_v)_{\check{Y}_v}$$

for the *full subcategory* of the category  $(\mathcal{D}_v)_{\check{Y}_v}$  [cf. the notational conventions concerning categories discussed in §0] determined by the *products* in  $\mathcal{D}_v$  of  $\check{Y}_v$  with objects of  $\mathcal{D}_v^+$ . Thus, one verifies immediately that “forming the product with  $\check{Y}_v$ ” determines a *natural equivalence of categories*  $\mathcal{D}_v^+ \xrightarrow{\sim} \mathcal{D}_v^\Theta$ . Moreover, for  $A^\Theta \in \text{Ob}(\mathcal{D}_v^\Theta)$ , the assignment

$$A^\Theta \mapsto \mathcal{O}^\times(\mathbb{T}_{A^\Theta}) \cdot (\underline{\Theta}_v^\mathbb{N}|_{\mathbb{T}_{A^\Theta}}) \subseteq \mathcal{O}^\times(\mathbb{T}_{A^\Theta}^\div)$$

determines a *monoid*  $\mathcal{O}_{C_v^\Theta}^\triangleright(-)$  on  $\mathcal{D}_v^\Theta$  [in the sense of [FrdI], Definition 1.1, (ii)]; write  $\mathcal{O}_{C_v^\Theta}^\times(-) \subseteq \mathcal{O}_{C_v^\Theta}^\triangleright(-)$  for the submonoid determined by the invertible elements. Next, let us observe that, relative to the natural equivalence of categories  $\mathcal{D}_v^+ \xrightarrow{\sim} \mathcal{D}_v^\Theta$  — which we think of as mapping  $\text{Ob}(\mathcal{D}_v^+) \ni A \mapsto A^\Theta \stackrel{\text{def}}{=} \check{Y}_v \times A \in \text{Ob}(\mathcal{D}_v^\Theta)$  — we have *natural isomorphisms*

$$\mathcal{O}_{C_v^+}^\triangleright(-) \xrightarrow{\sim} \mathcal{O}_{C_v^\Theta}^\triangleright(-); \quad \mathcal{O}_{C_v^+}^\times(-) \xrightarrow{\sim} \mathcal{O}_{C_v^\Theta}^\times(-)$$

[where  $\mathcal{O}_{C_v^+}^\triangleright(-)$ ,  $\mathcal{O}_{C_v^+}^\times(-)$  are the monoids associated to the Frobenioid  $\mathcal{C}_v^+$  as in [FrdI], Proposition 2.2] which are *compatible* with the assignment

$$\underline{q}_v|_{\mathbb{T}_A} \mapsto \underline{\Theta}_v|_{\mathbb{T}_{A^\Theta}}$$

and the natural isomorphism [i.e., induced by the natural projection  $A^\Theta = \check{Y}_v \times A \rightarrow A$ ]  $\mathcal{O}^\times(\mathbb{T}_A) \xrightarrow{\sim} \mathcal{O}^\times(\mathbb{T}_{A^\Theta})$ . In particular, we conclude that the monoid  $\mathcal{O}_{C_v^\Theta}^\triangleright(-)$  determines — in a fashion consistent with the notation of [FrdI], Proposition 2.2! — a  *$p_v$ -adic Frobenioid* with *base category* given by  $\mathcal{D}_v^\Theta$  [cf. [FrdII], Example 1.1, (ii)]

$$\mathcal{C}_v^\Theta \quad (\subseteq \underline{\mathcal{F}}_v^\div)$$

— which may be thought of as a subcategory of  $\underline{\mathcal{F}}_v^\div$ , and which is equipped with a  $\mu_{2l}(-)$ -orbit of *characteristic splittings* [cf. [FrdI], Definition 2.3]

$$\tau_v^\Theta$$

determined by  $\underline{\Theta}_v$ . Moreover, we have a *natural equivalence of categories*

$$\mathcal{C}_v^+ \xrightarrow{\sim} \mathcal{C}_v^\Theta$$

<!-- page 73 -->
that maps  $\tau_v^+$  to  $\tau_v^\Theta$ . This fact may be stated more succinctly by writing

$$\mathcal{F}_v^+ \xrightarrow{\sim} \mathcal{F}_v^\Theta$$

— where we write  $\mathcal{F}_v^+ \stackrel{\text{def}}{=} (\mathcal{C}_v^+, \tau_v^+)$ ;  $\mathcal{F}_v^\Theta \stackrel{\text{def}}{=} (\mathcal{C}_v^\Theta, \tau_v^\Theta)$ . In the following, we shall refer to a pair such as  $\mathcal{F}_v^+$  or  $\mathcal{F}_v^\Theta$  consisting of a Frobenioid equipped with a collection of characteristic splittings as a *split Frobenioid*.

(vi) Here, it is useful to recall [cf. Remark 3.2.1 below] that:

- (a) the subcategory  $\mathcal{D}_v^+ \subseteq \mathcal{D}_v$  may be *reconstructed category-theoretically from  $\mathcal{D}_v$*  [cf. [AbsAnab], Lemma 1.3.8];
- (b) the category  $\mathcal{D}_v^\Theta$  may be *reconstructed category-theoretically from  $\mathcal{D}_v$*  [cf. (a); the discussion at the beginning of [EtTh], §5];
- (c) the category  $\mathcal{D}_v^+$  (respectively,  $\mathcal{D}_v^\Theta$ ) may be *reconstructed category-theoretically from  $\mathcal{C}_v^+$*  (respectively,  $\mathcal{C}_v^\Theta$ ) [cf. [FrdI], Theorem 3.4, (v); [FrdII], Theorem 1.2, (i); [FrdII], Example 1.3, (i); [AbsAnab], Theorem 1.1.1, (ii)];
- (d) the category  $\mathcal{D}_v$  may be *reconstructed category-theoretically either from  $\underline{\mathcal{F}}_v$*  [cf. [EtTh], Theorem 4.4; [EtTh], Proposition 5.1] or from  $\mathcal{C}_v$  [cf. [FrdI], Theorem 3.4, (v); [FrdII], Theorem 1.2, (i); [FrdII], Example 1.3, (i); [SemiAnbd], Example 3.10; [SemiAnbd], Remark 3.4.1].

Next, let us observe that by (b), (d), together with the discussion of (ii) concerning the *category-theoreticity* of  $\underline{\Theta}_v$ , it follows [cf. Remark 3.2.1 below] that

- (e) one may *reconstruct the split Frobenioid  $\mathcal{F}_v^\Theta$*  [up to the  $l \cdot \underline{\mathbb{Z}}$  indeterminacy in  $\underline{\Theta}_v$  discussed in (ii); cf. also Remark 3.2.3 below] *category-theoretically from  $\underline{\mathcal{F}}_v$*  [cf. [FrdI], Theorem 3.4, (i), (v); [EtTh], Proposition 5.1].

Next, let us recall that the *values of  $\underline{\Theta}_v$*  may be computed by restricting the corresponding *Kummer class*, i.e., the “*étale theta function*” [cf. [EtTh], Proposition 1.4, (iii); the proof of [EtTh], Theorem 1.10, (ii); the proof of [EtTh], Theorem 5.7], which may be reconstructed *category-theoretically* from  $\mathcal{D}_v$  [cf. [EtTh], Corollary 2.8, (i)]. Thus, by applying the *isomorphisms of cyclotomes* of [AbsTopIII], Corollary 1.10, (c); [AbsTopIII], Remark 3.2.1 [cf. also [AbsTopIII], Remark 3.1.1], to these Kummer classes, one concludes from (a), (d) that

- (f) one may *reconstruct the split Frobenioid  $\mathcal{F}_v^+$  category-theoretically from  $\mathcal{C}_v$* , hence also [cf. (iii)] from  $\underline{\mathcal{F}}_v$  [cf. Remark 3.2.1 below].

### **Remark 3.2.1.**

(i) In [FrdI], [FrdII], and [EtTh] [cf. [EtTh], Remark 5.1.1], the phrase “*reconstructed category-theoretically*” is interpreted as meaning “*preserved by equivalences of categories*”. From the point of view of the theory of [AbsTopIII] — i.e., the discussion of “*mono-anabelian*” versus “*bi-anabelian*” geometry [cf. [AbsTopIII], §I2,

<!-- page 74 -->
(Q2)] — this sort of definition is “bi-anabelian” in nature. In fact, it is not difficult to verify that the techniques of [FrdI], [FrdII], and [EtTh] all result in *explicit reconstruction algorithms*, whose *input data* consists solely of the category structure of the given category, of a “*mono-anabelian*” nature that *do not require the use of some fixed reference model that arises from scheme theory* [cf. the discussion of [AbsTopIII], §I4]. For more on the *foundational aspects* of such “mono-anabelian reconstruction algorithms”, we refer to the discussion of [IUTchIV], Example 3.5.

(ii) One reason that we do not develop in detail here a “mono-anabelian approach to the geometry of categories” along the lines of [AbsTopIII] is that, unlike the case with the mono-anabelian theory of [AbsTopIII], which plays a *quite essential role* in the theory of the present series of papers, much of the category-theoretic reconstruction theory of [FrdI], [FrdII], and [EtTh] is *not of essential importance* in the development of the theory of the present series of papers. That is to say, for instance, instead of quoting results to the effect that the base categories or divisor monoids of various Frobenioids may be reconstructed category-theoretically, one could instead simply work with the data consisting of “the category constituted by the Frobenioid equipped with its pre-Frobenioid structure” [cf. [FrdI], Definition 1.1, (iv)]. Nevertheless, we chose to apply the theory of [FrdI], [FrdII], and [EtTh] partly because it *simplifies the exposition* [i.e., reduces the number of auxiliary structures that one must carry around], but more importantly because it renders explicit precisely which structures arising from scheme-theory are “*categorically intrinsic*” and which merely amount to “*arbitrary, non-intrinsic choices*” which, when formulated intrinsically, correspond to various “*indeterminacies*”. This explicitness is of particular importance with respect to phenomena related to the *unit-linear Frobenius functor* [cf. [FrdI], Proposition 2.5] and the *Frobenioid-theoretic indeterminacies* studied in [EtTh], §5.

**Remark 3.2.2.** Although the submonoid  $\Phi_{\mathcal{C}_v^+}$  is not “absolutely primitive” in the sense of [FrdII], Example 1.1, (ii), it is “very close to being absolutely primitive”, in the sense that [as is easily verified] there exists a positive integer  $N$  such that  $N \cdot \Phi_{\mathcal{C}_v^+}$  is *absolutely primitive*. This proximity to absolute primitiveness may also be seen in the existence of the *characteristic splittings*  $\tau_v^+$ .

## **Remark 3.2.3.**

(i) Let  $\alpha \in \mathrm{Aut}_{\mathcal{D}_v}(\check{\mathbb{Y}}_v)$ . Then observe that  $\alpha$  determines, in a natural way, an *automorphism*  $\alpha_{\mathcal{D}}$  of the functor  $\mathcal{D}_v^+ \rightarrow \mathcal{D}_v$  obtained by composing the equivalence of categories  $\mathcal{D}_v^+ \xrightarrow{\sim} \mathcal{D}_v^\Theta$  [i.e., which maps  $\mathrm{Ob}(\mathcal{D}_v^+) \ni A \mapsto A^\Theta \in \mathrm{Ob}(\mathcal{D}_v^\Theta)$ ] discussed in Example 3.2, (v), with the natural functor  $\mathcal{D}_v^\Theta \subseteq (\mathcal{D}_v)_{\check{\mathbb{Y}}_v} \rightarrow \mathcal{D}_v$ . Moreover,  $\alpha_{\mathcal{D}}$  induces, in a natural way, an *isomorphism*  $\alpha_{\mathcal{O}^\triangleright}$  of the monoid  $\mathcal{O}_{\mathcal{C}_v^\Theta}^\triangleright(-)$  on  $\mathcal{D}_v^\Theta$  associated to  $\underline{\Theta}_v$  in Example 3.2, (v), onto the *corresponding monoid* on  $\mathcal{D}_v^\Theta$  associated to the  $\alpha$ -conjugate  $\underline{\Theta}_v^\alpha$  of  $\underline{\Theta}_v$ . Thus, it follows immediately from the discussion of Example 3.2, (v), that

 $\alpha_{\mathcal{O}^\triangleright}$  — hence also  $\alpha$  — induces an isomorphism of the *split Frobenioid*

<!-- page 75 -->
 $\mathcal{F}_v^\Theta$  associated to  $\underline{\Theta}_v$  onto the *split Frobenioid*  $\mathcal{F}_v^{\Theta^\alpha}$  associated to  $\underline{\Theta}_v^\alpha$  which lies over the *identity functor* on  $\mathcal{D}_v^\Theta$ .

In particular, the expression “ $\mathcal{F}_v^\Theta$ , regarded up to the  $l \cdot \underline{\mathbb{Z}}$  indeterminacy in  $\underline{\Theta}_v$  discussed in Example 3.2, (ii)” may be understood as referring to the various split Frobenioids “ $\mathcal{F}_v^{\Theta^\alpha}$ ”, as  $\alpha$  ranges over the elements of  $\text{Aut}_{\mathcal{D}_v}(\check{Y}_v)$ , relative to the identifications given by these isomorphisms of split Frobenioids induced by the various elements of  $\text{Aut}_{\mathcal{D}_v}(\check{Y}_v)$ .

(ii) Suppose that  $A \in \text{Ob}(\mathcal{D}_v)$  lies in the image of the natural functor  $\mathcal{D}_v^\Theta \subseteq (\mathcal{D}_v)_{\check{Y}_v} \rightarrow \mathcal{D}_v$ , and that  $\psi : B \rightarrow \mathbb{T}_A$  is a linear morphism in the Frobenioid  $\underline{\mathcal{F}}_v$ . Then  $\psi$  induces an injective homomorphism

$$\mathcal{O}^\times(\mathbb{T}_A^\div) \hookrightarrow \mathcal{O}^\times(B^\div)$$

[cf. [FrdI], Proposition 1.11, (iv)]. In particular, one may pull-back sections of the *monoid*  $\mathcal{O}_{C_v^\Theta}^\triangleright(-)$  on  $\mathcal{D}_v^\Theta$  of Example 3.2, (v), to  $B$ . Such pull-backs are useful, for instance, when one considers the *roots of*  $\underline{\Theta}_v$ , as in the theory of [EtTh], §5.

**Remark 3.2.4.** Before proceeding, we pause to discuss certain minor oversights on the part of the author in the discussion of the theory of *tempered Frobenioids* in [EtTh], §3, §4. Let  $\mathbf{3}_\infty^{\log}$  be as in the discussion at the beginning of [EtTh], §3. Here, we recall that  $\mathbf{3}_\infty^{\log}$  is obtained as the “*universal combinatorial covering*” of the formal log scheme associated to a stable log curve with split special fiber over the ring of integers of a finite extension of an MLF of residue characteristic  $p$  [cf. *loc. cit.* for more details]; we write  $Z^{\log}$  for the generic fiber of the stable log curve under consideration.

(i) First, let us consider the following conditions on a nonzero meromorphic function  $f$  on  $\mathbf{3}_\infty^{\log}$ :

- (a) For every  $N \in \mathbb{N}_{\geq 1}$ , it holds that  $f$  admits an  $N$ -th root over some tempered covering of  $Z^{\log}$ .
- (b) For every  $N \in \mathbb{N}_{\geq 1}$  which is *prime to*  $p$ , it holds that  $f$  admits an  $N$ -th root over some tempered covering of  $Z^{\log}$ .
- (c) The divisor of zeroes and poles of  $f$  is a *log-divisor*.

It is immediate that (a) implies (b). Moreover, one verifies immediately, by considering the ramification divisors of the tempered coverings that arise from extracting roots of  $f$ , that (b) implies (c). When  $N$  is *prime to*  $p$ , if  $f$  satisfies (c), then it follows immediately from the theory of *admissible coverings* [cf., e.g., [PrfGC], §2, §8] that there exists a *finite* log étale covering  $Y^{\log} \rightarrow Z^{\log}$  whose pull-back  $Y_\infty^{\log} \rightarrow Z_\infty^{\log}$  to the generic fiber  $Z_\infty^{\log}$  of  $\mathbf{3}_\infty^{\log}$  is sufficient

(R1) to annihilate all ramification over the cusps or special fiber of  $\mathbf{3}_\infty^{\log}$  that might arise from extracting an  $N$ -th root of  $f$ , as well as

<!-- page 76 -->
(R2) to split all extensions of the function fields of irreducible components of the special fiber of  $3_{\infty}^{\log}$  that might arise from extracting an  $N$ -th root of  $f$ .

That is to say, in this situation, it follows that  $f$  admits an  $N$ -th root over the tempered covering of  $Z^{\log}$  given by the “universal combinatorial covering” of  $Y^{\log}$ . In particular, it follows that (c) implies (b). Thus, in summary, we have:

$$(a) \implies (b) \iff (c).$$

On the other hand, unfortunately, it is not clear to the author at the time of writing *whether or not (c) [or (b)] implies (a)*.

(ii) Observe that it follows from the theory of [EtTh], §1 [cf., especially, [EtTh], Proposition 1.3] that the *theta function* that forms the main topic of interest of [EtTh] *satisfies condition (a)* of (i).

(iii) In [EtTh], Definition 3.1, (ii), a meromorphic function  $f$  as in (i) is defined to be “*log-meromorphic*” if it satisfies condition (c) of (i). On the other hand, in the proof of [EtTh], Proposition 4.2, (iii), it is necessary to use property (a) of (i) — i.e., despite the fact that, as remarked in (i), it is not clear whether or not property (c) implies property (a). The author apologizes for any confusion caused by this oversight on his part.

(iv) The problem pointed out in (iii) may be remedied — at least *from the point of view of the theory of [EtTh]* — via either of the following two approaches:

(A) One may modify [EtTh], Definition 3.1, (ii), by taking the definition of a “*log-meromorphic*” function to be a function that satisfies condition (a) [i.e., as opposed to condition (c)] of (i). [In light of the content of this modified definition, perhaps a better term for this class of meromorphic functions would be “*tempered-meromorphic*”.] Then the remainder of the text of [EtTh] goes through without change.

(B) One may modify [EtTh], Definition 4.1, (i), by assuming that the meromorphic function “ $f \in \mathcal{O}^\times(A^{\text{birat}})$ ” of [EtTh], Definition 4.1, (i), satisfies the following “Frobenioid-theoretic version” of condition (a):

(d) For every  $N \in \mathbb{N}_{\geq 1}$ , there exists a linear morphism  $A' \rightarrow A$  in  $\mathcal{C}$  such that the pull-back of  $f$  to  $A'$  admits an  $N$ -th root.

[Here, we recall that, as discussed in (ii), the Frobenioid-theoretic theta functions that appear in [EtTh] satisfy (d).] Note that since the rational function monoid of the Frobenioid  $\mathcal{C}$ , as well as the linear morphisms of  $\mathcal{C}$ , are *category-theoretic* [cf. [FrdI], Theorem 3.4, (iii), (v); [FrdI], Corollary 4.10], this condition (d) is *category-theoretic*. Thus, if one modifies [EtTh], Definition 4.1, (i), in this way, then the remainder of the text of [EtTh] goes through without change, except that one must replace the reference to the definition of “log-meromorphic” [i.e., [EtTh], Definition 3.1, (ii)] that occurs in the proof of [EtTh], Proposition 4.2, (iii), by a reference to condition (d) [i.e., in the modified version of [EtTh], Definition 4.1, (i)].

(v) In the discussion of (iv), we note that the approach of (A) results in a slightly different definition of the notion of a “*tempered Frobenioid*” from the original

<!-- page 77 -->
definition given in [EtTh]. Put another way, the approach of (B) has the advantage that it does *not* result in any modification of the definition of the notion of a “*tempered Frobenioid*”; that is to say, the approach of (B) only results in a slight reduction in the range of applicability of the theory of [EtTh], §4, which is essentially *irrelevant* from the point of view of the present series of papers, since [cf. (ii)] *theta functions* lie within this reduced range of applicability. On the other hand, the approach of (A) has the advantage that one may consider the *Kummer theory of arbitrary rational functions* of the tempered Frobenioid *without imposing any further hypotheses*. Thus, for the sake of simplicity, in the present series of papers, we shall interpret the notion of a “*tempered Frobenioid*” via the approach of (A).

(vi) Strictly speaking, the definition of the monoid “ $\Phi_W^{\text{ell}}$ ” given in [EtTh], Example 3.9, (iii), leads to certain technical difficulties, which are, in fact, *entirely irrelevant* to the theory of [EtTh]. These technical difficulties may be averted by making the following slight modifications to the text of [EtTh], Example 3.9, as follows:

1. (1) In the discussion following the first display of [EtTh], Example 3.9, (i), the phrase “ $Y^{\log}$  is of *genus 1*” should be replaced by the phrase “ $Y^{\log}$  is of *genus 1* and has either *precisely one cusp* or *precisely two cusps* whose difference is a 2-torsion element of the underlying elliptic curve”.

1. (2) In the discussion following the first display of [EtTh], Example 3.9, (i), the phrase

the lower arrow of the diagram to be “ $\dot{X}^{\log} \rightarrow \dot{C}^{\log}$ ,”

should be replaced by the phrase

the lower arrow of the diagram to be “ $\dot{X}^{\log} \rightarrow \dot{C}^{\log}$ ”.

1. (3) In the discussion following the first display of [EtTh], Example 3.9, (ii), the phrase “*unramified over the cusps* of ...” should be replaced by the phrase “*unramified over the cusps* as well as *over the generic points* of the irreducible components of the special fibers of the stable models of ...”. Also, the phrase “*tempered coverings* of the underlying ...” should be replaced by the phrase “*tempered admissible coverings* of the underlying ...”.

In a word, the thrust of both the original text and the slight modifications just discussed is that the monoid “ $\Phi_W^{\text{ell}}$ ” is to be defined to be just large enough to include precisely those divisors which are necessary in order to treat the *theta functions* that appear in [EtTh].

**Example 3.3. Frobenioids at Good Nonarchimedean Primes.** Let  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$ . Then:

(i) Write

$$\mathcal{D}_{\underline{v}} \stackrel{\text{def}}{=} \mathcal{B}(\underline{X}_{\underline{v}})^0; \quad \mathcal{D}_{\underline{v}}^\perp \stackrel{\text{def}}{=} \mathcal{B}(K_{\underline{v}})^0$$

<!-- page 78 -->
[cf. §0]. Thus,  $\mathcal{D}_{\underline{v}}^+$  may be naturally regarded [by pulling back finite étale coverings via the structure morphism  $\underline{X}_{\gamma_{\underline{v}}} \rightarrow \text{Spec}(K_{\underline{v}})$ ] as a *full subcategory*

$$\mathcal{D}_{\underline{v}}^+ \subseteq \mathcal{D}_{\underline{v}}$$

of  $\mathcal{D}_{\underline{v}}$ , and we have a *natural functor*  $\mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}_{\underline{v}}^+$ , which is *left-adjoint* to the natural inclusion functor  $\mathcal{D}_{\underline{v}}^+ \hookrightarrow \mathcal{D}_{\underline{v}}$  [cf. [FrdII], Example 1.3, (ii)]. For  $\text{Spec}(L) \in \text{Ob}(\mathcal{D}_{\underline{v}}^+)$  [i.e.,  $L$  is a finite separable extension of  $K_{\underline{v}}$ ], write  $\text{ord}(\mathcal{O}_L^\nabla) \stackrel{\text{def}}{=} \mathcal{O}_L^\nabla / \mathcal{O}_L^\times$  as in [FrdII], Example 1.1, (i). Thus, the assignment [cf. §0]

$$\Phi_{\mathcal{C}_{\underline{v}}} : \text{Spec}(L) \mapsto \text{ord}(\mathcal{O}_L^\nabla)^{\text{pf}}$$

determines a *monoid*  $\Phi_{\mathcal{C}_{\underline{v}}}$  on  $[\mathcal{D}_{\underline{v}}^+,$  hence, by pull-back via the natural functor  $\mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}_{\underline{v}}^+,$  on]  $\mathcal{D}_{\underline{v}}$ ; the assignment

$$\Phi_{\mathcal{C}_{\underline{v}}^+} : \text{Spec}(L) \mapsto \text{ord}(\mathbb{Z}_{p_{\underline{v}}}^>) (\subseteq \text{ord}(\mathcal{O}_L^\nabla)^{\text{pf}})$$

determines an *absolutely primitive* [cf. [FrdII], Example 1.1, (ii)] *submonoid*  $\Phi_{\mathcal{C}_{\underline{v}}^+} \subseteq \Phi_{\mathcal{C}_{\underline{v}}}|_{\mathcal{D}_{\underline{v}}^+}$  on  $\mathcal{D}_{\underline{v}}^+$ ; these monoids  $\Phi_{\mathcal{C}_{\underline{v}}^+}, \Phi_{\mathcal{C}_{\underline{v}}}$  determine  $p_{\underline{v}}$ -adic Frobenioids

$$\mathcal{C}_{\underline{v}}^+ \subseteq \mathcal{C}_{\underline{v}}$$

[cf. [FrdII], Example 1.1, (ii), where we take “ $\Lambda$ ” to be  $\mathbb{Z}$ ], whose *base categories* are given by  $\mathcal{D}_{\underline{v}}^+, \mathcal{D}_{\underline{v}}$  [in a fashion compatible with the natural inclusion  $\mathcal{D}_{\underline{v}}^+ \subseteq \mathcal{D}_{\underline{v}}$ ], respectively. Also, we shall write

$$\underline{\mathcal{F}}_{\underline{v}} \stackrel{\text{def}}{=} \mathcal{C}_{\underline{v}}$$

[cf. the notation of Example 3.2, (i)]. Finally, let us observe that the element  $p_{\underline{v}} \in \mathbb{Z}_{p_{\underline{v}}}^> \subseteq \mathcal{O}_{K_{\underline{v}}}^>$  determines a *characteristic splitting*

$$\tau_{\underline{v}}^+$$

on  $\mathcal{C}_{\underline{v}}^+$  [cf. [FrdII], Theorem 1.2, (v)]. Write  $\mathcal{F}_{\underline{v}}^+ \stackrel{\text{def}}{=} (\mathcal{C}_{\underline{v}}^+, \tau_{\underline{v}}^+)$  for the resulting *split Frobenioid*.

(ii) Next, let us write  $\log(p_{\underline{v}})$  for the element  $p_{\underline{v}}$  of (i) *considered additively* and consider the monoid on  $\mathcal{D}_{\underline{v}}^+$ 

$$\mathcal{O}_{\mathcal{C}_{\underline{v}}^+}^\nabla(-) = \mathcal{O}_{\mathcal{C}_{\underline{v}}^+}^\times(-) \times (\mathbb{N} \cdot \log(p_{\underline{v}}))$$

associated to  $\mathcal{C}_{\underline{v}}^+$  [cf. [FrdI], Proposition 2.2]. By replacing “ $\log(p_{\underline{v}})$ ” by the *formal symbol* “ $\log(p_{\underline{v}}) \cdot \log(\underline{\Theta}) = \log(p_{\underline{v}}^{\log(\underline{\Theta})})$ ”, we obtain a monoid

$$\mathcal{O}_{\mathcal{C}_{\underline{v}}^\Theta}^\nabla(-) \stackrel{\text{def}}{=} \mathcal{O}_{\mathcal{C}_{\underline{v}}^\Theta}^\times(-) \times (\mathbb{N} \cdot \log(p_{\underline{v}}) \cdot \log(\underline{\Theta}))$$

<!-- page 79 -->
[i.e., where  $\mathcal{O}_{\mathcal{C}_v^\Theta}^\times(-) \stackrel{\text{def}}{=} \mathcal{O}_{\mathcal{C}_v^+}^\times(-)$ ], which is *naturally isomorphic* to  $\mathcal{O}_{\mathcal{C}_v^+}^\nabla$  and which arises as the monoid “ $\mathcal{O}^\nabla(-)$ ” of [FrdI], Proposition 2.2, associated to some  $p_v$ -adic Frobenioid  $\mathcal{C}_v^\Theta$  with base category  $\mathcal{D}_v^\Theta \stackrel{\text{def}}{=} \mathcal{D}_v^+$  equipped with a *characteristic splitting*  $\tau_v^\Theta$  determined by  $\log(p_v) \cdot \log(\underline{\Theta})$ . In particular, we have a *natural equivalence*

$$\mathcal{F}_v^+ \xrightarrow{\sim} \mathcal{F}_v^\Theta$$

— where  $\mathcal{F}_v^\Theta \stackrel{\text{def}}{=} (\mathcal{C}_v^\Theta, \tau_v^\Theta)$  — of *split Frobenioids*.

(iii) Here, it is useful to recall that

- (a) the subcategory  $\mathcal{D}_v^+ \subseteq \mathcal{D}_v$  may be *reconstructed category-theoretically from  $\mathcal{D}_v$*  [cf. [AbsAnab], Lemma 1.3.8];
- (b) the category  $\mathcal{D}_v^+$  (respectively,  $\mathcal{D}_v^\Theta$ ) may be *reconstructed category-theoretically from  $\mathcal{C}_v^+$*  (respectively,  $\mathcal{C}_v^\Theta$ ) [cf. [FrdI], Theorem 3.4, (v); [FrdII], Theorem 1.2, (i); [FrdII], Example 1.3, (i); [AbsAnab], Theorem 1.1.1, (ii)];
- (c) the category  $\mathcal{D}_v$  may be *reconstructed category-theoretically from  $\underline{\mathcal{F}}_v = \mathcal{C}_v$*  [cf. [FrdI], Theorem 3.4, (v); [FrdII], Theorem 1.2, (i); [FrdII], Example 1.3, (i); [AbsAnab], Lemma 1.3.1].

Note that it follows immediately from the *category-theoreticity of the divisor monoid*  $\Phi_{\mathcal{C}_v}$  [cf. [FrdI], Corollary 4.11, (iii); [FrdII], Theorem 1.2, (i)], together with (a), (c), and the definition of  $\mathcal{C}_v^+$  [cf. also [AbsAnab], Proposition 1.2.1, (v)], that

- (d)  $\mathcal{C}_v^+$  may be *reconstructed category-theoretically from  $\underline{\mathcal{F}}_v$* .

Finally, by applying the *algorithmically constructed field structure* on the image of the *Kummer map* of [AbsTopIII], Proposition 3.2, (iii) [cf. Remark 3.1.2; Remark 3.3.2 below], it follows that one may construct the element “ $p_v$ ” of  $\mathcal{O}_{K_v}^\nabla$  category-theoretically from  $\underline{\mathcal{F}}_v$ , hence that the characteristic splitting  $\tau_v^+$  may be *reconstructed category-theoretically from  $\underline{\mathcal{F}}_v$* . [Here, we recall that the curve  $X_F$  is “*of strictly Belyi type*” — cf. [AbsTopIII], Remark 2.8.3.] In particular,

- (e) one may *reconstruct the split Frobenioids  $\mathcal{F}_v^+, \mathcal{F}_v^\Theta$  category-theoretically from  $\underline{\mathcal{F}}_v$* .

**Remark 3.3.1.** A similar remark to Remark 3.2.1 [i.e., concerning the phrase “*reconstructed category-theoretically*”] applies to the Frobenioids  $\mathcal{C}_v, \mathcal{C}_v^+$  constructed in Example 3.3.

**Remark 3.3.2.** Note that the  $p_v$ -adic Frobenioid  $\mathcal{C}_v$  (respectively,  $\mathcal{C}_v^+$ ) of Example 3.3, (i), consists of *essentially the same data* as an “*MLF-Galois  $\mathbb{TM}$ -pair of strictly Belyi type*” (respectively, “*MLF-Galois  $\mathbb{TM}$ -pair of mono-analytic type*”), in the sense of [AbsTopIII], Definition 3.1, (ii) [cf. [AbsTopIII], Remark 3.1.1]. A similar

<!-- page 80 -->
remark applies to the  $p_{\underline{v}}$ -adic Frobenioid  $\mathcal{C}_{\underline{v}}$  (respectively,  $\mathcal{C}_{\underline{v}}^+$ ) of Example 3.2, (iii), (iv) [cf. [AbsTopIII], Remark 3.1.3].

**Example 3.4. Frobenioids at Archimedean Primes.** Let  $\underline{v} \in \mathbb{V}^{\text{arc}}$ . Then:

(i) Write

$$\mathbb{X}_{\underline{v}}, \mathbb{C}_{\underline{v}}, \mathbb{X}_{\underline{v}}, \mathbb{C}_{\underline{v}}, \mathbb{X}_{\overrightarrow{\underline{v}}}, \mathbb{C}_{\overrightarrow{\underline{v}}}$$

for the *Aut-holomorphic orbispaces* [cf. [AbsTopIII], Definition 2.1, (i); [AbsTopIII], Remark 2.1.1] determined, respectively, by the hyperbolic orbicurves  $X_K, C_K, \underline{X}_K, \underline{C}_K, \underline{X}_{\overrightarrow{K}}, \underline{C}_{\overrightarrow{K}}$  at  $\underline{v}$ . Thus, for  $\square \in \{\mathbb{X}_{\underline{v}}, \mathbb{C}_{\underline{v}}, \mathbb{X}_{\underline{v}}, \mathbb{C}_{\underline{v}}, \mathbb{X}_{\overrightarrow{\underline{v}}}, \mathbb{C}_{\overrightarrow{\underline{v}}}\}$ , we have a *complex archimedean topological field* [i.e., a “CAF” — cf. §0]

$$\overline{\mathcal{A}}_{\square}$$

[cf. [AbsTopIII], Definition 4.1, (i)] which may be *algorithmically constructed from*  $\square$ ; write  $\mathcal{A}_{\square} \stackrel{\text{def}}{=} \overline{\mathcal{A}}_{\square} \setminus \{0\}$  [cf. Remark 3.4.3, (i), below]. Next, let us write

$$\mathcal{D}_{\underline{v}} \stackrel{\text{def}}{=} \mathbb{X}_{\overrightarrow{\underline{v}}}$$

and

$$\mathcal{C}_{\underline{v}}$$

for the *archimedean Frobenioid* as in [FrdII], Example 3.3, (ii) [i.e., “ $\mathcal{C}$ ” of *loc. cit.*], where we take the *base category* [i.e., “ $\mathcal{D}$ ” of *loc. cit.*] to be the one-morphism category determined by  $\text{Spec}(K_{\underline{v}})$ . Thus, the *linear morphisms* among the pseudo-terminal objects of  $\mathcal{C}$  determine *unique isomorphisms* [cf. [FrdI], Definition 1.3, (iii), (c)] among the respective *topological monoids* “ $\mathcal{O}^{\triangleright}(-)$ ” — where we recall [cf. [FrdI], Theorem 3.4, (iii); [FrdII], Theorem 3.6, (i), (vii)] that these topological monoids may be *reconstructed category-theoretically* from  $\mathcal{C}$ . In particular, it makes sense to write “ $\mathcal{O}^{\triangleright}(\mathcal{C}_{\underline{v}})$ ”, “ $\mathcal{O}^{\times}(\mathcal{C}_{\underline{v}}) \subseteq \mathcal{O}^{\triangleright}(\mathcal{C}_{\underline{v}})$ ”. Moreover, we observe that, by construction, there is a *natural isomorphism*

$$\mathcal{O}^{\triangleright}(\mathcal{C}_{\underline{v}}) \xrightarrow{\sim} \mathcal{O}_{K_{\underline{v}}}^{\triangleright}$$

of *topological monoids*. Thus, one may also think of  $\mathcal{C}_{\underline{v}}$  as a “*Frobenioid-theoretic representation*” of the topological monoid  $\mathcal{O}_{K_{\underline{v}}}^{\triangleright}$  [cf. [AbsTopIII], Remark 4.1.1]. Observe that there is a *natural topological isomorphism*  $K_{\underline{v}} \xrightarrow{\sim} \overline{\mathcal{A}}_{\mathcal{D}_{\underline{v}}}$ , which may be restricted to  $\mathcal{O}_{K_{\underline{v}}}^{\triangleright}$  to obtain an *inclusion of topological monoids*

$$\kappa_{\underline{v}} : \mathcal{O}^{\triangleright}(\mathcal{C}_{\underline{v}}) \hookrightarrow \mathcal{A}_{\mathcal{D}_{\underline{v}}}$$

— which we shall refer to as the *Kummer structure* on  $\mathcal{C}_{\underline{v}}$  [cf. Remark 3.4.2 below]. Write

$$\underline{\mathcal{F}}_{\underline{v}} \stackrel{\text{def}}{=} (\mathcal{C}_{\underline{v}}, \mathcal{D}_{\underline{v}}, \kappa_{\underline{v}})$$

[cf. Example 3.2, (i); Example 3.3, (i)].

<!-- page 81 -->
(ii) Next, recall the category  $\mathbb{TM}^\perp$  of “*split topological monoids*” of [AbsTopIII], Definition 5.6, (i) — i.e., the category whose *objects*  $(C, \vec{C})$  consist of a topological monoid  $C$  isomorphic to  $\mathcal{O}_C^\nabla$  and a topological submonoid  $\vec{C} \subseteq C$  [necessarily isomorphic to  $\mathbb{R}_{\geq 0}$ ] such that the natural inclusions  $C^\times \hookrightarrow C$  [where  $C^\times$ , which is necessarily isomorphic to  $\mathbb{S}^1$ , denotes the topological submonoid of *invertible elements*],  $\vec{C} \hookrightarrow C$  determine an isomorphism  $C^\times \times \vec{C} \xrightarrow{\sim} C$  of topological monoids, and whose *morphisms*  $(C_1, \vec{C}_1) \rightarrow (C_2, \vec{C}_2)$  are isomorphisms of topological monoids  $C_1 \xrightarrow{\sim} C_2$  that induce isomorphisms  $\vec{C}_1 \xrightarrow{\sim} \vec{C}_2$ . Note that the CAF’s  $K_{\underline{v}}, \overline{\mathcal{A}}_{\mathcal{D}_{\underline{v}}}$  determine, in a natural way, objects of  $\mathbb{TM}^\perp$ . Write

$$\tau_{\underline{v}}^\perp$$

for the resulting *characteristic splitting* of the Frobenioid  $\mathcal{C}_{\underline{v}}^+ \stackrel{\text{def}}{=} \mathcal{C}_{\underline{v}}$ , i.e., so that we may think of the pair  $(\mathcal{O}^\nabla(\mathcal{C}_{\underline{v}}^+), \tau_{\underline{v}}^+)$  as the object of  $\mathbb{TM}^\perp$  determined by  $K_{\underline{v}}$ ;

$$\mathcal{D}_{\underline{v}}^+$$

for the object of  $\mathbb{TM}^\perp$  determined by  $\overline{\mathcal{A}}_{\mathcal{D}_{\underline{v}}}$ ;

$$\mathcal{F}_{\underline{v}}^+ \stackrel{\text{def}}{=} (\mathcal{C}_{\underline{v}}^+, \mathcal{D}_{\underline{v}}^+, \tau_{\underline{v}}^+)$$

for the [ordered] *triple* consisting of  $\mathcal{C}_{\underline{v}}^+, \mathcal{D}_{\underline{v}}^+$ , and  $\tau_{\underline{v}}^+$ . Thus, the object  $(\mathcal{O}^\nabla(\mathcal{C}_{\underline{v}}^+), \tau_{\underline{v}}^+)$  of  $\mathbb{TM}^\perp$  is *isomorphic* to  $\mathcal{D}_{\underline{v}}^+$ . Moreover,  $\mathcal{C}_{\underline{v}}^+$  (respectively,  $\mathcal{D}_{\underline{v}}^+; \mathcal{F}_{\underline{v}}^+$ ) may be *algorithmically reconstructed* from  $\underline{\mathcal{F}}_{\underline{v}}$  (respectively,  $\mathcal{D}_{\underline{v}}; \underline{\mathcal{F}}_{\underline{v}}$ ).

(iii) Next, let us observe that  $p_{\underline{v}} \in K_{\underline{v}}$  [cf. §0] may be thought of as a(n) [non-identity] element of the *noncompact factor*  $\Phi_{\mathcal{C}_{\underline{v}}^+}$  [i.e., the factor denoted by a “ $\rightarrow$ ” in the definition of  $\mathbb{TM}^\perp$ ] of the object  $(\mathcal{O}^\nabla(\mathcal{C}_{\underline{v}}^+), \tau_{\underline{v}}^+)$  of  $\mathbb{TM}^\perp$ . This noncompact factor  $\Phi_{\mathcal{C}_{\underline{v}}^+}$  is isomorphic, as a topological monoid, to  $\mathbb{R}_{\geq 0}$ ; let us write  $\Phi_{\mathcal{C}_{\underline{v}}^+}$  *additively* and denote by  $\log(p_{\underline{v}})$  the element of  $\Phi_{\mathcal{C}_{\underline{v}}^+}$  determined by  $p_{\underline{v}}$ . Thus, relative to the natural action [by multiplication!] of  $\mathbb{R}_{\geq 0}$  on  $\Phi_{\mathcal{C}_{\underline{v}}^+}$ , it follows that  $\log(p_{\underline{v}})$  is a *generator* of  $\Phi_{\mathcal{C}_{\underline{v}}^+}$ . In particular, we may form a *new topological monoid*

$$\Phi_{\mathcal{C}_{\underline{v}}^\Theta} \stackrel{\text{def}}{=} \mathbb{R}_{\geq 0} \cdot \log(p_{\underline{v}}) \cdot \log(\underline{\Theta})$$

isomorphic to  $\mathbb{R}_{\geq 0}$  that is generated by a *formal symbol* “ $\log(p_{\underline{v}}) \cdot \log(\underline{\Theta}) = \log(p_{\underline{v}}^{\log(\underline{\Theta})})$ ”. Moreover, if we denote by  $\mathcal{O}_{\mathcal{C}_{\underline{v}}^+}^\times$  the *compact factor* of the object  $(\mathcal{O}^\nabla(\mathcal{C}_{\underline{v}}^+), \tau_{\underline{v}}^+)$  of  $\mathbb{TM}^\perp$ , and set  $\mathcal{O}_{\mathcal{C}_{\underline{v}}^\Theta}^\times \stackrel{\text{def}}{=} \mathcal{O}_{\mathcal{C}_{\underline{v}}^+}^\times$ , then we obtain a *new split Frobenioid*  $(\mathcal{C}_{\underline{v}}^\Theta, \tau_{\underline{v}}^\Theta)$ , isomorphic to  $(\mathcal{C}_{\underline{v}}^+, \tau_{\underline{v}}^+)$ , such that

$$\mathcal{O}^\nabla(\mathcal{C}_{\underline{v}}^\Theta) = \mathcal{O}_{\mathcal{C}_{\underline{v}}^\Theta}^\times \times \Phi_{\mathcal{C}_{\underline{v}}^\Theta}$$

<!-- page 82 -->
— where we note that this equality gives rise to a *natural isomorphism of split Frobenioids*  $(\mathcal{C}_v^+, \tau_v^+) \xrightarrow{\sim} (\mathcal{C}_v^\Theta, \tau_v^\Theta)$ , obtained by “forgetting the formal symbol  $\log(\underline{\Theta})$ ”. In particular, we thus obtain a *natural isomorphism*

$$\mathcal{F}_v^+ \xrightarrow{\sim} \mathcal{F}_v^\Theta$$

— where we write  $\mathcal{F}_v^\Theta \stackrel{\text{def}}{=} (\mathcal{C}_v^\Theta, \mathcal{D}_v^\Theta, \tau_v^\Theta)$  for the [ordered] *triple* consisting of  $\mathcal{C}_v^\Theta$ ,  $\mathcal{D}_v^\Theta \stackrel{\text{def}}{=} \mathcal{D}_v^+, \tau_v^\Theta$ . Finally, we observe that  $\mathcal{F}_v^\Theta$  may be *algorithmically reconstructed* from  $\underline{\mathcal{F}}_v$ .

**Remark 3.4.1.** A similar remark to Remark 3.2.1 [i.e., concerning the phrase “*reconstructed category-theoretically*”] applies to the phrase “*algorithmically reconstructed*” that was applied in the discussion of Example 3.4.

**Remark 3.4.2.** One way to think of the *Kummer structure*

$$\kappa_v : \mathcal{O}^\triangleright(\mathcal{C}_v) \hookrightarrow \mathcal{A}_{\mathcal{D}_v}$$

discussed in Example 3.4, (i), is as follows. In the terminology of [AbsTopIII], Definition 2.1, (i), (iv), the structure of CAF on  $\overline{\mathcal{A}}_{\mathcal{D}_v}$  determines, via pull-back by  $\kappa_v$ , an Aut-*holomorphic structure* on the *groupification*  $\mathcal{O}^\triangleright(\mathcal{C}_v)^{\text{gp}}$  of  $\mathcal{O}^\triangleright(\mathcal{C}_v)$ , together with a [tautological!] *co-holomorphicization*  $\mathcal{O}^\triangleright(\mathcal{C}_v)^{\text{gp}} \rightarrow \mathcal{A}_{\mathcal{D}_v}$ . Conversely, if one starts with this Aut-holomorphic structure on [the groupification of] the topological monoid  $\mathcal{O}^\triangleright(\mathcal{C}_v)$ , together with the co-holomorphicization  $\mathcal{O}^\triangleright(\mathcal{C}_v)^{\text{gp}} \rightarrow \mathcal{A}_{\mathcal{D}_v}$ , then one verifies immediately that one may recover the *inclusion of topological monoids*  $\kappa_v$ . [Indeed, this follows immediately from [AbsTopIII], Corollary 2.3, together with the elementary fact that every holomorphic automorphism of the complex Lie group  $\mathbb{C}^\times$  that preserves the submonoid of elements of norm  $\leq 1$  is equal to the *identity*.] That is to say, in summary,

the **Kummer structure**  $\kappa_v$  is completely **equivalent** to the collection of data consisting of the **Aut-holomorphic structure** [induced by  $\kappa_v$ ] on the *groupification*  $\mathcal{O}^\triangleright(\mathcal{C}_v)^{\text{gp}}$  of  $\mathcal{O}^\triangleright(\mathcal{C}_v)$ , together with the **co-holomorphicization** [induced by  $\kappa_v$ ]  $\mathcal{O}^\triangleright(\mathcal{C}_v)^{\text{gp}} \rightarrow \mathcal{A}_{\mathcal{D}_v}$ .

The significance of thinking of Kummer structures in this way lies in the *observation* that [unlike inclusions of topological monoids!]

the **co-holomorphicization** induced by  $\kappa_v$  is **compatible** with the **log-arithm** operation discussed in [AbsTopIII], Corollary 4.5.

Indeed, this observation may be thought of as a rough summary of a substantial portion of the content of [AbsTopIII], Corollary 4.5. Put another way, thinking of Kummer structures in terms of co-holomorphicizations allows one to *separate* out the portion of the structures involved that is *not compatible* with this logarithm operation — i.e., the *monoid* structures! — from the portion of the structures involved that is *compatible* with this logarithm operation — i.e., the tautological *co-holomorphicization*.

<!-- page 83 -->
## **Remark 3.4.3.**

(i) In the notation of Example 3.4, write  $\mathcal{A}_\square^\times \subseteq \overline{\mathcal{A}}_\square$  for the topological group of *units* [i.e., of elements of norm 1] of the CAF  $\overline{\mathcal{A}}_\square$  [so  $\mathcal{A}_\square^\times$  is noncanonically isomorphic to the unit circle  $\mathbb{S}^1$ ];  $\mathcal{A}_\square^\mu \subseteq \mathcal{A}_\square^\times$  for the subgroup of *torsion elements* [so  $\mathcal{A}_\square^\mu$  is noncanonically isomorphic to  $\mathbb{Q}/\mathbb{Z}$ ];  $\underline{\mathbb{E}}_v$  for the *Aut-holomorphic space* [cf. [AbsTopIII], Definition 2.1, (i)] determined by the *elliptic curve* obtained by *compactifying*  $\underline{X}_K$  at  $v$ . Now recall from the *construction* of “ $\overline{\mathcal{A}}_\square$ ” in [AbsTopIII], Corollary 2.7 [cf. also [AbsTopIII], Definition 4.1, (i)] via the technique of “**holomorphic elliptic cuspidalization**”, that one has a *natural isomorphism of CAF’s*

$$\overline{\mathcal{A}}_{\underline{X}_v} = \overline{\mathcal{A}}_{\mathcal{D}_v} \xrightarrow{\sim} \overline{\mathcal{A}}_{\underline{X}_v}$$

— which may be used to “*identify*”  $\overline{\mathcal{A}}_{\underline{X}_v} = \overline{\mathcal{A}}_{\mathcal{D}_v}$  with  $\overline{\mathcal{A}}_{\underline{X}_v}$ . Indeed, thinking of “ $\overline{\mathcal{A}}_{\underline{X}_v} = \overline{\mathcal{A}}_{\mathcal{D}_v}$ ” as “ $\overline{\mathcal{A}}_{\underline{X}_v}$ ” is natural from the point of view of the “ **$\Theta$ -approach**” discussed in Remark 3.1.2, (ii). Moreover, by allowing  $\mathcal{A}_{\underline{X}_v}^\times$  to “act” [cf. the algorithm discussed in [AbsTopIII], Corollary 2.7, (e)] on points in a *sufficiently small neighborhood* of [but *not equal to*!] a given point “ $x$ ” of  $\underline{\mathbb{E}}_v$ , one may regard the “circle”  $\mathcal{A}_{\underline{X}_v}^\times$  as a *deformation retract* of the complement of  $x$  in a suitable small neighborhood of  $x$  in  $\underline{\mathbb{E}}_v$ . In particular,

from the point of view of the “ **$\Theta$ -approach**” discussed in Remark 3.1.2, (ii), it is natural to think of “ $\overline{\mathcal{A}}_{\underline{X}_v} = \overline{\mathcal{A}}_{\mathcal{D}_v}$ ” as “ $\overline{\mathcal{A}}_{\underline{X}_v}$ ” and to regard

$$\mathrm{Hom}(\mathbb{Q}/\mathbb{Z}, \mathcal{A}_{\underline{X}_v}^\mu) = \mathrm{Hom}(\mathbb{Q}/\mathbb{Z}, \mathcal{A}_{\underline{X}_v}^\times)$$

[a profinite group which is noncanonically isomorphic to  $\widehat{\mathbb{Z}}$ ] as the result of identifying the **cuspidal inertia groups** of the various points “ $x$ ” of  $\underline{\mathbb{E}}_v$ 

— cf. discussion of the cuspidal inertia groups “ $I_x$ ” in [AbsTopIII], Proposition 1.4, (i), (ii). Indeed, this *interpretation of*  $\overline{\mathcal{A}}_{\underline{X}_v} = \overline{\mathcal{A}}_{\mathcal{D}_v}$  *via cuspidal inertia groups* may be thought of as a sort of *archimedean version* of the “ **$\Theta$ -approach**” discussed in Remark 3.1.2, (ii).

(ii) We observe that just as the theory of *elliptic cuspidalization* [cf. [AbsTopII], Example 3.2; [AbsTopII], Corollaries 3.3, 3.4] admits a straightforward *holomorphic analogue*, i.e., the theory of “*holomorphic elliptic cuspidalization*” [cf. [AbsTopIII], Corollary 2.7] referred to in (i) above, the theory of **Belyi cuspidalization** [cf. [AbsTopII], Example 3.6; [AbsTopII], Corollaries 3.7, 3.8; [AbsTopIII], Remark 2.8.3] admits a straightforward *holomorphic analogue*, i.e., a theory of “**holomorphic Belyi cuspidalization**”. We leave the routine details to the reader. Here, we observe that one immediate consequence of such “holomorphic Belyi cuspidalizations” may be stated as follows:

the set of **NF-points** [i.e., points defined over a *number field*] of the underlying topological space of the Aut-holomorphic space  $\mathcal{D}_v$  may be **reconstructed** via a **functorial algorithm** from the [abstract] Aut-holomorphic space  $\mathcal{D}_v$ .

<!-- page 84 -->
## **Example 3.5. Global Realified Frobenioids.**

(i) Write

$$\mathcal{C}_{\text{mod}}^{\text{l}^+}$$

for the *realification* [cf. [FrdI], Theorem 6.4, (ii)] of the *Frobenioid* of [FrdI], Example 6.3 [cf. also Remark 3.1.5 of the present paper], associated to the *number field*  $F_{\text{mod}}$  and the *trivial Galois extension* [i.e., the Galois extension of degree 1] of  $F_{\text{mod}}$  [so the base category of  $\mathcal{C}_{\text{mod}}^{\text{l}^+}$  is, in the terminology of [FrdI], equivalent to a *one-morphism category*]. Thus, the *divisor monoid*  $\Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}}$  of  $\mathcal{C}_{\text{mod}}^{\text{l}^+}$  may be thought of as a single abstract monoid, whose *set of primes*, which we denote  $\text{Prime}(\mathcal{C}_{\text{mod}}^{\text{l}^+})$  [cf. [FrdI], §0], is in *natural bijective correspondence* with  $\mathbb{V}_{\text{mod}}$  [cf. the discussion of [FrdI], Example 6.3]. Moreover, the submonoid  $\Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}, v}$  of  $\Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}}$  corresponding to  $v \in \mathbb{V}_{\text{mod}}$  is *naturally isomorphic* to  $\text{ord}(\mathcal{O}_{(F_{\text{mod}})_v}^{\triangleright})^{\text{pf}} \otimes \mathbb{R}_{\geq 0} (\cong \mathbb{R}_{\geq 0})$  [i.e., to  $\text{ord}(\mathcal{O}_{(F_{\text{mod}})_v}^{\triangleright}) (\cong \mathbb{R}_{\geq 0})$  if  $v \in \mathbb{V}_{\text{mod}}^{\text{arc}}$ ]. In particular,  $p_v$  determines an element  $\log_{\text{mod}}^{\downarrow}(p_v) \in \Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}, v}$ . Write  $\underline{v} \in \mathbb{V}$  for the element of  $\mathbb{V}$  that corresponds to  $v$ . Then observe that regardless of whether  $\underline{v}$  belongs to  $\mathbb{V}^{\text{bad}}, \mathbb{V}^{\text{good}} \cap \mathbb{V}^{\text{non}}$ , or  $\mathbb{V}^{\text{arc}}$ , the *realification*  $\Phi_{\mathcal{C}_{\underline{v}}^{\text{rlf}}}^{\text{rlf}}$  of the divisor monoid  $\Phi_{\mathcal{C}_{\underline{v}}^{\text{rlf}}}^{\text{rlf}}$  of  $\mathcal{C}_{\underline{v}}^{\text{l}^+}$  [which, as is easily verified, is a *constant monoid* over the corresponding base category] may be regarded as a *single abstract monoid* isomorphic to  $\mathbb{R}_{\geq 0}$ . Write  $\log_{\Phi}(p_{\underline{v}}) \in \Phi_{\mathcal{C}_{\underline{v}}^{\text{rlf}}}^{\text{rlf}}$  for the element defined by  $p_{\underline{v}}$  and

$$\mathcal{C}_{\rho_{\underline{v}}} : \mathcal{C}_{\text{mod}}^{\text{l}^+} \rightarrow (\mathcal{C}_{\underline{v}}^{\text{l}^+})^{\text{rlf}}$$

for the *natural restriction functor* [cf. the theory of poly-Frobenioids developed in [FrdII], §5] to the *realification* of the Frobenioid  $\mathcal{C}_{\underline{v}}^{\text{l}^+}$  [cf. [FrdI], Proposition 5.3]. Thus, one verifies immediately that  $\mathcal{C}_{\rho_{\underline{v}}}$  is determined, up to isomorphism, by the *isomorphism of topological monoids* [which are isomorphic to  $\mathbb{R}_{\geq 0}$ ]

$$\rho_{\underline{v}} : \Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}, v} \xrightarrow{\sim} \Phi_{\mathcal{C}_{\underline{v}}^{\text{rlf}}}^{\text{rlf}}$$

induced by  $\mathcal{C}_{\rho_{\underline{v}}}$  — which, by considering the natural “*volume interpretations*” of the arithmetic divisors involved, is easily computed to be given by the assignment  $\log_{\text{mod}}^{\downarrow}(p_v) \mapsto \frac{1}{[K_{\underline{v}} : (F_{\text{mod}})_v]} \log_{\Phi}(p_{\underline{v}})$ .

(ii) In a similar vein, one may construct a “ $\Theta$ -version” [i.e., as in Examples 3.2, (v); 3.3, (ii); 3.4, (iii)] of the various data constructed in (i). That is to say, we set

$$\Phi_{\mathcal{C}_{\text{tht}}^{\text{l}^+}} \stackrel{\text{def}}{=} \Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}} \cdot \log(\underline{\Theta})$$

— i.e., an isomorphic copy of  $\Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}}$  generated by a *formal symbol*  $\log(\underline{\Theta})$ . This monoid  $\Phi_{\mathcal{C}_{\text{tht}}^{\text{l}^+}}$  thus determines a *Frobenioid*  $\mathcal{C}_{\text{tht}}^{\text{l}^+}$ , equipped with a *natural equivalence of categories*  $\mathcal{C}_{\text{mod}}^{\text{l}^+} \xrightarrow{\sim} \mathcal{C}_{\text{tht}}^{\text{l}^+}$  and a *natural bijection*  $\text{Prime}(\mathcal{C}_{\text{tht}}^{\text{l}^+}) \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$ . For  $v \in \mathbb{V}_{\text{mod}}$ , the element  $\log_{\text{mod}}^{\downarrow}(p_v)$  of the submonoid  $\Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}, v} \subseteq \Phi_{\mathcal{C}_{\text{mod}}^{\text{l}^+}}$  thus determines an element  $\log_{\text{mod}}^{\downarrow}(p_v) \cdot \log(\underline{\Theta})$  of a submonoid  $\Phi_{\mathcal{C}_{\text{tht}}^{\text{l}^+}, v} \subseteq \Phi_{\mathcal{C}_{\text{tht}}^{\text{l}^+}}$ . Write  $\underline{v} \in \mathbb{V}$  for the element of  $\mathbb{V}$  that corresponds to  $v$ . Then the *realification*  $\Phi_{\mathcal{C}_{\underline{v}}^{\text{rlf}}}^{\text{rlf}}$  of the divisor monoid  $\Phi_{\mathcal{C}_{\underline{v}}^{\text{rlf}}}^{\text{rlf}}$  of  $\mathcal{C}_{\underline{v}}^{\text{l}^+}$  [which, as is easily verified, is a *constant monoid* over the corresponding

<!-- page 85 -->
base category] may be regarded as a *single abstract monoid* isomorphic to  $\mathbb{R}_{\geq 0}$ . Write

$$\mathcal{C}_{\rho_{\underline{v}}^{\Theta}} : \mathcal{C}_{\text{tht}}^{\vdash} \rightarrow (\mathcal{C}_{\underline{v}}^{\Theta})^{\text{rlf}}$$

for the *natural restriction functor* [cf. (i) above; the theory of poly-Frobenioids developed in [FrdII], §5] to the *realification* of the Frobenioid  $\mathcal{C}_{\underline{v}}^{\Theta}$  [cf. [FrdI], Proposition 5.3]. Thus, one verifies immediately that  $\mathcal{C}_{\rho_{\underline{v}}^{\Theta}}$  is determined, up to isomorphism, by the *isomorphism of topological monoids* [which are isomorphic to  $\mathbb{R}_{\geq 0}$ ]

$$\rho_{\underline{v}}^{\Theta} : \Phi_{\mathcal{C}_{\text{tht}}^{\vdash}, v} \xrightarrow{\sim} \Phi_{\mathcal{C}_{\underline{v}}^{\Theta}}^{\text{rlf}}$$

induced by  $\mathcal{C}_{\rho_{\underline{v}}^{\Theta}}$ . If  $\underline{v} \in \mathbb{V}^{\text{good}}$ , then write  $\log_{\Phi}(p_{\underline{v}}) \cdot \log(\underline{\Theta}) \in \Phi_{\mathcal{C}_{\underline{v}}^{\Theta}}^{\text{rlf}}$  for the element determined by  $\log_{\Phi}(p_{\underline{v}})$ ; thus, [cf. (i)]  $\rho_{\underline{v}}^{\Theta}$  is given by the assignment  $\log_{\text{mod}}^{\vdash}(p_v) \cdot \log(\underline{\Theta}) \mapsto \frac{1}{[K_{\underline{v}}:(F_{\text{mod}})_v]} \log_{\Phi}(p_{\underline{v}}) \cdot \log(\underline{\Theta})$ . On the other hand, if  $\underline{v} \in \mathbb{V}^{\text{bad}}$ , then let us write

$$\log_{\Phi}(\underline{\Theta}_{\underline{v}}) \in \Phi_{\mathcal{C}_{\underline{v}}^{\Theta}}^{\text{rlf}}$$

for the element determined by  $\underline{\Theta}_{\underline{v}}$  [cf. Example 3.2, (v)] and  $\log_{\Phi}(p_{\underline{v}})$  for the constant section of  $\Phi_{\mathcal{C}_{\underline{v}}}^{\Theta}$  determined by  $p_{\underline{v}}$  [cf. the notation “ $\log_{\Phi}(\underline{q}_{\underline{v}})$ ” of Example 3.2, (iv)]; in particular, it makes sense to write  $\log_{\Phi}(p_{\underline{v}})/\log_{\Phi}(\underline{q}_{\underline{v}}) \in \mathbb{Q}_{>0}$ ; thus, [cf. (i)]  $\rho_{\underline{v}}^{\Theta}$  is given by the assignment

$$\log_{\text{mod}}^{\vdash}(p_v) \cdot \log(\underline{\Theta}) \mapsto \frac{\log_{\Phi}(p_{\underline{v}})}{[K_{\underline{v}}:(F_{\text{mod}})_v]} \cdot \frac{\log_{\Phi}(\underline{\Theta}_{\underline{v}})}{\log_{\Phi}(\underline{q}_{\underline{v}})}$$

— cf. Remark 3.5.1, (i), below. Note that, for arbitrary  $\underline{v} \in \mathbb{V}$ , the various  $\rho_{\underline{v}}$ ,  $\rho_{\underline{v}}^{\Theta}$  are *compatible* with the *natural isomorphisms*  $\mathcal{C}_{\text{mod}}^{\vdash} \xrightarrow{\sim} \mathcal{C}_{\text{tht}}^{\vdash}$ ,  $\mathcal{C}_{\underline{v}}^{\vdash} \xrightarrow{\sim} \mathcal{C}_{\underline{v}}^{\Theta}$  [cf. §0]. This fact may be expressed as a *natural isomorphism between collections of data* [consisting of a category, a bijection of sets, a collection of data indexed by  $\mathbb{V}$ , and a collection of isomorphisms indexed by  $\mathbb{V}$ ]

$$\mathfrak{F}_{\text{mod}}^{\vdash} \xrightarrow{\sim} \mathfrak{F}_{\text{tht}}^{\vdash}$$

— where we write

$$\begin{aligned} \mathfrak{F}_{\text{mod}}^{\vdash} &\stackrel{\text{def}}{=} (\mathcal{C}_{\text{mod}}^{\vdash}, \text{Prime}(\mathcal{C}_{\text{mod}}^{\vdash}) \xrightarrow{\sim} \mathbb{V}, \{\mathcal{F}_{\underline{v}}^{\vdash}\}_{\underline{v} \in \mathbb{V}}, \{\rho_{\underline{v}}\}_{\underline{v} \in \mathbb{V}}) \\ \mathfrak{F}_{\text{tht}}^{\vdash} &\stackrel{\text{def}}{=} (\mathcal{C}_{\text{tht}}^{\vdash}, \text{Prime}(\mathcal{C}_{\text{tht}}^{\vdash}) \xrightarrow{\sim} \mathbb{V}, \{\mathcal{F}_{\underline{v}}^{\Theta}\}_{\underline{v} \in \mathbb{V}}, \{\rho_{\underline{v}}^{\Theta}\}_{\underline{v} \in \mathbb{V}}) \end{aligned}$$

[and we apply the natural bijection  $\mathbb{V} \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$ ]; cf. Remark 3.5.2 below.

(iii) One may also construct a “ $\mathcal{D}$ -version” — which, from the point of view of the theory of [AbsTopIII], one may also think of as a “*log-shell version*” — of the various data constructed in (i), (ii). To this end, we write

$$\mathcal{D}_{\text{mod}}^{\vdash}$$

<!-- page 86 -->
for a [i.e., another] copy of  $\mathcal{C}_{\text{mod}}^{\text{lt}}$ . Thus, one may associate to  $\mathcal{D}_{\text{mod}}^{\text{lt}}$  various objects  $\Phi_{\mathcal{D}_{\text{mod}}^{\text{lt}}}$ ,  $\text{Prime}(\mathcal{D}_{\text{mod}}^{\text{lt}}) \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$ ,  $\log_{\text{mod}}^{\mathcal{D}}(p_v) \in \Phi_{\mathcal{D}_{\text{mod}}^{\text{lt}}}, v \subseteq \Phi_{\mathcal{D}_{\text{mod}}^{\text{lt}}}$  [for  $v \in \mathbb{V}_{\text{mod}}$ ] that map to the corresponding objects associated to  $\mathcal{C}_{\text{mod}}^{\text{lt}}$  under the *tautological equivalence of categories*  $\mathcal{C}_{\text{mod}}^{\text{lt}} \xrightarrow{\sim} \mathcal{D}_{\text{mod}}^{\text{lt}}$ . Write  $\underline{v} \in \underline{\mathbb{V}}$  for the element of  $\underline{\mathbb{V}}$  that corresponds to  $v$ . Next, suppose that  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ; then let us recall from [AbsTopIII], Proposition 5.8, (iii), that [since the profinite group associated to  $\mathcal{D}_{\underline{v}}^+$  is the absolute Galois group of an MLF] one may *construct algorithmically* from  $\mathcal{D}_{\underline{v}}^+$  a *topological monoid* isomorphic to  $\mathbb{R}_{\geq 0}$ 

$$(\mathbb{R}_{\geq 0}^+)_{\underline{v}}$$

[i.e., the topological monoid determined by the nonnegative elements of the ordered topological group “ $\mathbb{R}_{\text{non}}(G)$ ” of *loc. cit.*] equipped with a *distinguished* “*Frobenius element*”  $\in (\mathbb{R}_{\geq 0}^+)_{\underline{v}}$ ; if  $e_{\underline{v}}$  is the *absolute ramification index* of the MLF  $K_{\underline{v}}$ , then we shall write  $\log_{\Phi}^{\mathcal{D}}(p_{\underline{v}}) \in (\mathbb{R}_{\geq 0}^+)_{\underline{v}}$  for the result of multiplying this Frobenius element by [the positive real number]  $e_{\underline{v}}$ . Next, suppose that  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ ; then let us recall from [AbsTopIII], Proposition 5.8, (vi), that [since, by definition,  $\mathcal{D}_{\underline{v}}^+ \in \text{Ob}(\text{TM}^+)$ ] one may *construct algorithmically* from  $\mathcal{D}_{\underline{v}}^+$  a *topological monoid* isomorphic to  $\mathbb{R}_{\geq 0}$ 

$$(\mathbb{R}_{\geq 0}^+)_{\underline{v}}$$

[i.e., the topological monoid determined by the nonnegative elements of the ordered topological group “ $\mathbb{R}_{\text{arc}}(G)$ ” of *loc. cit.*] equipped with a *distinguished* “*Frobenius element*”  $\in (\mathbb{R}_{\geq 0}^+)_{\underline{v}}$ ; we shall write  $\log_{\Phi}^{\mathcal{D}}(p_{\underline{v}}) \in (\mathbb{R}_{\geq 0}^+)_{\underline{v}}$  for the result of dividing this Frobenius element by [the positive real number]  $2\pi$ . In particular, for every  $\underline{v} \in \underline{\mathbb{V}}$ , we obtain a uniquely determined *isomorphism of topological monoids* [which are isomorphic to  $\mathbb{R}_{\geq 0}$ ]

$$\rho_{\underline{v}}^{\mathcal{D}} : \Phi_{\mathcal{D}_{\text{mod}}^{\text{lt}}}, v \xrightarrow{\sim} (\mathbb{R}_{\geq 0}^+)_{\underline{v}}$$

by assigning  $\log_{\text{mod}}^{\mathcal{D}}(p_v) \mapsto \frac{1}{[K_{\underline{v}}:(F_{\text{mod}})_v]} \log_{\Phi}^{\mathcal{D}}(p_{\underline{v}})$ . Thus, we obtain *data* [consisting of a Frobenioid, a bijection of sets, a collection of data indexed by  $\underline{\mathbb{V}}$ , and a collection of isomorphisms indexed by  $\underline{\mathbb{V}}$ ]

$$\mathfrak{F}_{\mathcal{D}}^{\text{lt}} \stackrel{\text{def}}{=} (\mathcal{D}_{\text{mod}}^{\text{lt}}, \text{Prime}(\mathcal{D}_{\text{mod}}^{\text{lt}}) \xrightarrow{\sim} \underline{\mathbb{V}}, \{\mathcal{D}_{\underline{v}}^+\}_{\underline{v} \in \underline{\mathbb{V}}}, \{\rho_{\underline{v}}^{\mathcal{D}}\\}_{\underline{v} \in \underline{\mathbb{V}}})$$

[where we apply the natural bijection  $\underline{\mathbb{V}} \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$ ], which, by [AbsTopIII], Proposition 5.8, (iii), (vi), may be *reconstructed algorithmically* from the *data*  $\{\mathcal{D}_{\underline{v}}^+\}_{\underline{v} \in \underline{\mathbb{V}}}$ .

### **Remark 3.5.1.**

(i) The formal symbol “ $\log(\underline{\Theta})$ ” may be thought of as the result of *identifying* the various formal quotients “ $\log_{\Phi}(\underline{\Theta}_{\underline{v}})/\log_{\Phi}(\underline{q}_{\underline{v}})$ ”, as  $\underline{v}$  varies over the elements of  $\underline{\mathbb{V}}^{\text{bad}}$ .

(ii) The global Frobenioids  $\mathcal{C}_{\text{mod}}^{\text{lt}}$ ,  $\mathcal{C}_{\text{tht}}^{\text{lt}}$  of Example 3.5 may be thought of as “*devices for currency exchange*” between the various “*local currencies*” constituted by the divisor monoids at the various  $\underline{v} \in \underline{\mathbb{V}}$ .

<!-- page 87 -->
(iii) One may also formulate the data contained in  $\mathfrak{F}_{\text{mod}}^{\|+}$ ,  $\mathfrak{F}_{\text{tht}}^{\|+}$  via the language of *poly-Frobenioids* as developed in [FrdII], §5, but we shall not pursue this topic in the present series of papers.

**Remark 3.5.2.** In Example 3.5, as well as in the following discussion, we shall often speak of “*isomorphisms of collections of data*”, relative to the following conventions.

(i) Such isomorphisms are always assumed to satisfy various *evident compatibility conditions*, relative to the various relationships stipulated between the various constituent data, whose explicit mention we shall omit for the sake of simplicity.

(ii) In situations where the collections of data consist partially of various *categories*, the portion of the “*isomorphism of collections of data*” involving corresponding categories is to be understood as an *isomorphism class of equivalences of categories* [cf. §0].

**Definition 3.6.** Fix a collection of *initial  $\Theta$ -data*  $(\overline{F}/F, X_F, l, \underline{C}_K, \underline{\mathbb{V}}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \underline{\epsilon})$  as in Definition 3.1. In the following, we shall use the various notations introduced in Definition 3.1 for various objects associated to this initial  $\Theta$ -data. Then we define a  *$\Theta$ -Hodge theater* [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^{\dagger}\mathcal{H}\mathcal{T}^{\Theta} = (\{{}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}\})_{\underline{v} \in \mathbb{V}}, {}^{\dagger}\mathfrak{F}_{\text{mod}}^{\|+})$$

that satisfies the following conditions:

- (a) If  $\underline{v} \in \mathbb{V}^{\text{non}}$ , then  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$  is a *category* which admits an equivalence of categories  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}} \xrightarrow{\sim} \underline{\mathcal{F}}_{\underline{v}}$  [where  $\underline{\mathcal{F}}_{\underline{v}}$  is as in Examples 3.2, (i); 3.3, (i)]. In particular,  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$  admits a natural *Frobenioid structure* [cf. [FrdI], Corollary 4.11, (iv)], which may be *constructed solely from the category-theoretic structure of  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$* . Write  ${}^{\dagger}\mathcal{D}_{\underline{v}}, {}^{\dagger}\mathcal{D}_{\underline{v}}^+, {}^{\dagger}\mathcal{D}_{\underline{v}}^{\Theta}, {}^{\dagger}\mathcal{F}_{\underline{v}}^+, {}^{\dagger}\mathcal{F}_{\underline{v}}^{\Theta}$  for the objects *constructed category-theoretically from  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$*  that correspond to the objects without a “ ${}^{\dagger}$ ” discussed in Examples 3.2, 3.3 [cf., especially, Examples 3.2, (vi); 3.3, (iii)].
- (b) If  $\underline{v} \in \mathbb{V}^{\text{arc}}$ , then  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$  is a *collection of data*  $({}^{\dagger}\mathcal{C}_{\underline{v}}, {}^{\dagger}\mathcal{D}_{\underline{v}}, {}^{\dagger}\kappa_{\underline{v}})$  — where  ${}^{\dagger}\mathcal{C}_{\underline{v}}$  is a *category* equivalent to the category  $\mathcal{C}_{\underline{v}}$  of Example 3.4, (i);  ${}^{\dagger}\mathcal{D}_{\underline{v}}$  is an *Aut-holomorphic orbispace*; and  ${}^{\dagger}\kappa_{\underline{v}} : \mathcal{O}^{\triangleright}({}^{\dagger}\mathcal{C}_{\underline{v}}) \hookrightarrow \mathcal{A}_{{}^{\dagger}\mathcal{D}_{\underline{v}}}$  is an inclusion of topological monoids, which we shall refer to as the *Kümmer structure* on  ${}^{\dagger}\mathcal{C}_{\underline{v}}$  — such that there exists an isomorphism of collections of data  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}} \xrightarrow{\sim} \underline{\mathcal{F}}_{\underline{v}}$  [where  $\underline{\mathcal{F}}_{\underline{v}}$  is as in Example 3.4, (i)]. Write  ${}^{\dagger}\mathcal{D}_{\underline{v}}^+, {}^{\dagger}\mathcal{D}_{\underline{v}}^{\Theta}, {}^{\dagger}\mathcal{F}_{\underline{v}}^+, {}^{\dagger}\mathcal{F}_{\underline{v}}^{\Theta}$  for the objects *constructed algorithmically from  ${}^{\dagger}\underline{\mathcal{F}}_{\underline{v}}$*  that correspond to the objects without a “ ${}^{\dagger}$ ” discussed in Example 3.4, (ii), (iii).
- (c)  ${}^{\dagger}\mathfrak{F}_{\text{mod}}^{\|+}$  is a *collection of data*

$$({}^{\dagger}\mathcal{C}_{\text{mod}}^{\|+}, \text{Prime}({}^{\dagger}\mathcal{C}_{\text{mod}}^{\|+}) \xrightarrow{\sim} \underline{\mathbb{V}}, \{{}^{\dagger}\mathcal{F}_{\underline{v}}^+\}_{\underline{v} \in \mathbb{V}}, \{{}^{\dagger}\rho_{\underline{v}}\}_{\underline{v} \in \mathbb{V}})$$

<!-- page 88 -->
— where  ${}^\dagger\mathcal{C}_{\text{mod}}^{\|^+}$  is a *category* which admits an equivalence of categories  ${}^\dagger\mathcal{C}_{\text{mod}}^{\|^+} \xrightarrow{\sim} \mathcal{C}_{\text{mod}}^{\|^+}$  [which implies that  ${}^\dagger\mathcal{C}_{\text{mod}}^{\|^+}$  admits a natural category-theoretically constructible *Frobenioid structure* — cf. [FrdI], Corollary 4.11, (iv); [FrdI], Theorem 6.4, (i)];  $\text{Prime}({}^\dagger\mathcal{C}_{\text{mod}}^{\|^+}) \xrightarrow{\sim} \mathbb{V}$  is a bijection of sets, where we write  $\text{Prime}({}^\dagger\mathcal{C}_{\text{mod}}^{\|^+})$  for the set of primes constructed from the category  ${}^\dagger\mathcal{C}_{\text{mod}}^{\|^+}$  [cf. [FrdI], Theorem 6.4, (iii)];  ${}^\dagger\mathcal{F}_{\underline{v}}^{\|^+}$  is as discussed in (a), (b) above;  ${}^\dagger\rho_{\underline{v}} : \Phi_{{}^\dagger\mathcal{C}_{\text{mod}}^{\|^+}, v} \xrightarrow{\sim} \Phi_{{}^\dagger\mathcal{C}_{\underline{v}}^{\|^+}}^{\text{rf}}$  [where we use notation as in the discussion of Example 3.5, (i)] is an *isomorphism of topological monoids*. Moreover, we require that there exist an *isomorphism of collections of data*  ${}^\dagger\mathfrak{F}_{\text{mod}}^{\|^+} \xrightarrow{\sim} \mathfrak{F}_{\text{mod}}^{\|^+}$  [where  $\mathfrak{F}_{\text{mod}}^{\|^+}$  is as in Example 3.5, (ii)]. Write  ${}^\dagger\mathfrak{F}_{\text{tht}}^{\|^+}, {}^\dagger\mathfrak{F}_{\mathcal{D}}^{\|^+}$  for the objects *constructed algorithmically from*  ${}^\dagger\mathfrak{F}_{\text{mod}}^{\|^+}$  that correspond to the objects without a “ ${}^\dagger$ ” discussed in Example 3.5, (ii), (iii).

**Remark 3.6.1.** When we discuss various collections of  $\Theta$ -Hodge theaters, labeled by some symbol “ $\square$ ” in place of a “ ${}^\dagger$ ”, we shall apply the notation of Definition 3.6 with “ ${}^\dagger$ ” replaced by “ $\square$ ” to denote the various objects associated to the  $\Theta$ -Hodge theater labeled by “ $\square$ ”.

**Remark 3.6.2.** If  ${}^\dagger\mathcal{H}\mathcal{T}^\Theta$  and  ${}^\dagger\mathcal{H}\mathcal{T}^\Theta$  are  $\Theta$ -Hodge theaters, then there is an evident notion of *isomorphism of  $\Theta$ -Hodge theaters*  ${}^\dagger\mathcal{H}\mathcal{T}^\Theta \xrightarrow{\sim} {}^\dagger\mathcal{H}\mathcal{T}^\Theta$  [cf. Remark 3.5.2]. We leave the routine details to the interested reader.

**Corollary 3.7. ( $\Theta$ -Links Between  $\Theta$ -Hodge Theaters)** *Fix a collection of initial  $\Theta$ -data  $(\overline{F}/F, X_F, l, \underline{C}_K, \mathbb{V}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \underline{\epsilon})$  as in Definition 3.1. Let*

$${}^\dagger\mathcal{H}\mathcal{T}^\Theta = (\{{}^\dagger\underline{\mathcal{F}}_{\underline{v}}\})_{v \in \mathbb{V}}, {}^\dagger\mathfrak{F}_{\text{mod}}^{\|^+}; \quad {}^\dagger\mathcal{H}\mathcal{T}^\Theta = (\{{}^\dagger\underline{\mathcal{F}}_{\underline{v}}\})_{v \in \mathbb{V}}, {}^\dagger\mathfrak{F}_{\text{mod}}^{\|^+})$$

be  $\Theta$ -Hodge theaters [relative to the given initial  $\Theta$ -data]. Then:

(i) **( $\Theta$ -Link)** The full poly-isomorphism [cf. §0] between collections of data [cf. Remark 3.5.2]

$${}^\dagger\mathfrak{F}_{\text{tht}}^{\|^+} \xrightarrow{\sim} {}^\dagger\mathfrak{F}_{\text{mod}}^{\|^+}$$

is nonempty [cf. Remark 3.7.1 below]. We shall refer to this full poly-isomorphism as the  $\Theta$ -link

$${}^\dagger\mathcal{H}\mathcal{T}^\Theta \xrightarrow{\Theta} {}^\dagger\mathcal{H}\mathcal{T}^\Theta$$

from  ${}^\dagger\mathcal{H}\mathcal{T}^\Theta$  to  ${}^\dagger\mathcal{H}\mathcal{T}^\Theta$ .

(ii) **(Preservation of “ $\mathcal{D}^+$ ”)** Let  $\underline{v} \in \mathbb{V}$ . Recall the tautological isomorphisms  $\square\mathcal{D}_{\underline{v}}^{\|^+} \xrightarrow{\sim} \square\mathcal{D}_{\underline{v}}^{\Theta}$  for  $\square = {}^\dagger, {}^\dagger —$  i.e., which arise from the definitions when  $\underline{v} \in \mathbb{V}^{\text{good}}$  [cf. Examples 3.3, (ii); 3.4, (iii)], and which arise from a natural product functor [cf. Example 3.2, (v)] when  $\underline{v} \in \mathbb{V}^{\text{bad}}$ . Then we obtain a composite [full] poly-isomorphism

$${}^\dagger\mathcal{D}_{\underline{v}}^{\|^+} \xrightarrow{\sim} {}^\dagger\mathcal{D}_{\underline{v}}^{\Theta} \xrightarrow{\sim} {}^\dagger\mathcal{D}_{\underline{v}}^{\|^+}$$

by composing the tautological isomorphism just mentioned with the poly-isomorphism induced by the  $\Theta$ -link poly-isomorphism of (i).

<!-- page 89 -->
(iii) **(Preservation of “ $\mathcal{O}^\times$ ”)** Let  $\underline{v} \in \underline{\mathbb{V}}$ . Recall the **tautological isomorphisms**  $\mathcal{O}_{\square C_{\underline{v}}^+}^\times \xrightarrow{\sim} \mathcal{O}_{\square C_{\underline{v}}^\Theta}^\times$  [where we omit the notation “ $(-)$ ”] for  $\square = \dagger, \dfrac{\dagger}{-}$  — i.e., which arise from the definitions when  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$  [cf. Examples 3.3, (ii); 3.4, (iii)], and which are induced by the natural product functor [cf. Example 3.2, (v)] when  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . Then, relative to the corresponding composite isomorphism of (ii), we obtain a composite [full] poly-isomorphism

$$\mathcal{O}_{\dagger C_{\underline{v}}^+}^\times \xrightarrow{\sim} \mathcal{O}_{\dagger C_{\underline{v}}^\Theta}^\times \xrightarrow{\sim} \mathcal{O}_{\dfrac{\dagger}{-} C_{\underline{v}}^+}^\times$$

by composing the tautological isomorphism just mentioned with the poly-isomorphism induced by the  $\Theta$ -link **poly-isomorphism** of (i).

*Proof.* The various assertions of Corollary 3.7 follow immediately from the definitions and the discussion of Examples 3.2, 3.3, 3.4, and 3.5.  $\circ$ 

**Remark 3.7.1.** One verifies immediately that there exist *many distinct isomorphisms*  $\dagger \mathfrak{F}_{\text{tht}}^{|\perp|} \xrightarrow{\sim} \dfrac{\dagger}{-} \mathfrak{F}_{\text{mod}}^{|\perp|}$  as in Corollary 3.7, (i), *none* of which is conferred a “*distinguished*” status, i.e., in the fashion of the “*natural isomorphism*  $\mathfrak{F}_{\text{mod}}^{|\perp|} \xrightarrow{\sim} \mathfrak{F}_{\text{tht}}^{|\perp|}$ ” discussed in Example 3.5, (ii).

The following result follows formally from Corollary 3.7.

**Corollary 3.8. (Frobenius-pictures of  $\Theta$ -Hodge Theaters)** Fix a collection of initial  $\Theta$ -data as in Corollary 3.7. Let  $\{^n\mathcal{H}T^\Theta\}_{n \in \mathbb{Z}}$  be a **collection of distinct  $\Theta$ -Hodge theaters** indexed by the integers. Then by applying Corollary 3.7, (i), with  $\dagger \mathcal{H}T^\Theta \stackrel{\text{def}}{=} ^n\mathcal{H}T^\Theta$ ,  $\dfrac{\dagger}{-} \mathcal{H}T^\Theta \stackrel{\text{def}}{=} (n+1)\mathcal{H}T^\Theta$ , we obtain an **infinite chain**

$$\dots \xrightarrow{\Theta} (n-1)\mathcal{H}T^\Theta \xrightarrow{\Theta} ^n\mathcal{H}T^\Theta \xrightarrow{\Theta} (n+1)\mathcal{H}T^\Theta \xrightarrow{\Theta} \dots$$

of  $\Theta$ -linked  $\Theta$ -Hodge theaters. This infinite chain may be represented symbolically as an **oriented graph**  $\vec{\Gamma}$  [cf. [AbsTopIII], §0]

![Figure on page 89](figures/IUTch-I/p089-diagram-11.jpeg)

— i.e., where the arrows correspond to the “ $\xrightarrow{\Theta}$ ’s”, and the “•’s” correspond to the “ $^n\mathcal{H}T^\Theta$ ”. This oriented graph  $\vec{\Gamma}$  admits a natural action by  $\mathbb{Z}$  — i.e., a **translation symmetry** — but it does **not** admit arbitrary **permutation symmetries**. For instance,  $\vec{\Gamma}$  does not admit an automorphism that switches two adjacent vertices, but leaves the remaining vertices fixed. Put another way, from the point of view of the discussion of [FrdI], §I4, the mathematical structure constituted by this infinite chain is “**Frobenius-like**”, or “**order-conscious**”. It is for this reason that we shall refer to this infinite chain in the following discussion as the **Frobenius-picture**.

<!-- page 90 -->
## **Remark 3.8.1.**

(i) Perhaps the central defining aspect of the Frobenius-picture is the fact that the  $\Theta$ -link maps

$${}^n\underline{\Theta}_{\underline{v}} \mapsto {}^{(n+1)}q_{\underline{v}}$$

[i.e., where  $\underline{v} \in \mathbb{V}^{\text{bad}}$  — cf. the discussion of Example 3.2, (v)]. From this point of view, the Frobenius-picture may be depicted as in Fig. 3.1 below — i.e., each box is a  $\Theta$ -Hodge theater; the “ $\sim$ ” may be thought of as denoting the scheme theory that lies between “ $q$ ” and “ $\underline{\Theta}_{\underline{v}}$ ”; the “- - - -” denotes the  $\Theta$ -link.

![Fig. 3.1 (picture of the figure from the PDF)](figures/IUTch-I/p090-fig-3.1.png)

Fig. 3.1: Frobenius-picture of  $\Theta$ -Hodge theaters

(ii) It is perhaps not surprising [cf. the theory of [FrdI]] that the Frobenius-picture involves, in an essential way, the *divisor monoid* portion [i.e., “ $\underline{q}_{\underline{v}}$ ” and “ $\underline{\Theta}_{\underline{v}}$ ”] of the various Frobenioids that appear in a  $\Theta$ -Hodge theater. Put another way,

it is as if the “*Frobenius-like nature*” of the divisor monoid portion of the Frobenioids involved *induces the “*Frobenius-like nature*” of the Frobenius-picture.*

By contrast, *observe* that for  $\underline{v} \in \mathbb{V}$ , the isomorphisms

$$\dots \xrightarrow{\sim} {}^n\mathcal{D}_{\underline{v}}^+ \xrightarrow{\sim} ({}^{n+1})\mathcal{D}_{\underline{v}}^+ \xrightarrow{\sim} \dots$$

of Corollary 3.7, (ii), imply that if one thinks of the various  ${}^{(-)}\mathcal{D}_{\underline{v}}^+$  as being only known *up to isomorphism*, then

*one may regard  ${}^{(-)}\mathcal{D}_{\underline{v}}^+$  as a sort of **constant invariant** of the various  $\Theta$ -Hodge theaters that constitute the Frobenius-picture*

— cf. Remark 3.9.1 below. This *observation* is the starting point of the theory of the *étale-picture* [cf. Corollary 3.9, (i), below]. Note that by Corollary 3.7, (iii), we also obtain isomorphisms

$$\dots \xrightarrow{\sim} \mathcal{O}_n^{\times} \mathcal{C}_{\underline{v}}^+ \xrightarrow{\sim} \mathcal{O}_{({}^{n+1})\mathcal{C}_{\underline{v}}^+}^{\times} \xrightarrow{\sim} \dots$$

lying over the isomorphisms involving the “ ${}^{(-)}\mathcal{D}_{\underline{v}}^+$ ” discussed above.

(iii) In the situation of (ii), suppose that  $\underline{v} \in \mathbb{V}^{\text{non}}$ . Then  ${}^{(-)}\mathcal{D}_{\underline{v}}^+$  is simply the category of connected objects of the Galois category associated to the profinite group  $G_{\underline{v}}$ . That is to say, one may think of  ${}^{(-)}\mathcal{D}_{\underline{v}}^+$  as representing “ $G_{\underline{v}}$  up to

<!-- page 91 -->
*isomorphism”.* Then each  ${}^n\mathcal{D}_{\underline{v}}$  represents an “*isomorph of the topological group*  $\Pi_{\underline{v}}$ , **labeled** by  $n$ , which is regarded as an extension of some isomorph of  $G_{\underline{v}}$  that is **independent** of  $n$ ”. In particular, the quotients corresponding to  $G_{\underline{v}}$  of the copies of  $\Pi_{\underline{v}}$  that arise from  ${}^n\mathcal{H}\mathcal{T}^\Theta$  for different  $n$  are only related to one another via some *indeterminate* isomorphism. Thus, from the point of view of the theory of [AbsTopIII] [cf. [AbsTopIII], §I3; [AbsTopIII], Remark 5.10.2, (ii)], each  $\Pi_{\underline{v}}$  gives rise to a *well-defined ring structure* — i.e., a “*holomorphic structure*” — which is *obliterated* by the indeterminate isomorphism between the quotient isomorphs of  $G_{\underline{v}}$  arising from  ${}^n\mathcal{H}\mathcal{T}^\Theta$  for distinct  $n$ .

(iv) In the situation of (ii), suppose that  $\underline{v} \in \mathbb{V}^{\text{arc}}$ . Then  ${}^{(-)}\mathcal{D}_{\underline{v}}^+$  is an object of  $\text{TM}^+$ ; each  ${}^n\mathcal{D}_{\underline{v}}$  represents an “*isomorph of the Aut-holomorphic orbispace*  $\mathbb{X}_{\underline{v}}$ , **labeled** by  $n$ , whose associated [complex archimedean] topological field  $\overline{\mathcal{A}}_{\mathbb{X}_{\underline{v}}}$  gives rise to an isomorph of  $\mathcal{D}_{\underline{v}}^+$  that is **independent** of  $n$ ”. In particular, the various isomorphs of  $\mathcal{D}_{\underline{v}}^+$  associated to the copies of  $\mathbb{X}_{\underline{v}}$  that arise from  ${}^n\mathcal{H}\mathcal{T}^\Theta$  for different  $n$  are only related to one another via some *indeterminate* isomorphism. Thus, from the point of view of the theory of [AbsTopIII] [cf. [AbsTopIII], §I3; [AbsTopIII], Remark 5.10.2, (ii)], each  $\mathbb{X}_{\underline{v}}$  gives rise to a *well-defined ring structure* — i.e., a “*holomorphic structure*” — which is *obliterated* by the indeterminate isomorphism between the isomorphs of  $\mathcal{D}_{\underline{v}}^+$  arising from  ${}^n\mathcal{H}\mathcal{T}^\Theta$  for distinct  $n$ .

The discussion of Remark 3.8.1, (iii), (iv), may be summarized as follows.

**Corollary 3.9.** (Étale-pictures of  $\Theta$ -Hodge Theaters) *In the situation of Corollary 3.8, let  $\underline{v} \in \mathbb{V}$ . Then:*

![Fig. 3.2 (picture of the figure from the PDF)](figures/IUTch-I/p091-fig-3.2.png)

Fig. 3.2: Étale-picture of  $\Theta$ -Hodge theaters

<!-- page 92 -->
![Fig. 3.3 (picture of the figure from the PDF)](figures/IUTch-I/p092-fig-3.3.png)

Fig. 3.3: Étale-picture plus units

(i) We have a **diagram** as in Fig. 3.2 above, which we refer to as the **étale-picture**. Here, each horizontal and vertical “— —” denotes the relationship between  ${}^{(-)}\mathcal{D}_{\underline{v}}$  and  $\mathcal{D}_{\underline{v}}^+$  — i.e., an extension of topological groups when  $\underline{v} \in \mathbb{V}^{\text{non}}$ , or the underlying object of  $\mathbb{TM}^+$  arising from the associated topological field when  $\underline{v} \in \mathbb{V}^{\text{arc}}$  — discussed in Remark 3.8.1, (iii), (iv). The étale-picture [unlike the Frobenius-picture!] admits **arbitrary permutation symmetries** among the labels  $n \in \mathbb{Z}$  corresponding to the various  $\Theta$ -Hodge theaters. Put another way, the étale-picture may be thought of as a sort of **canonical splitting** of the Frobenius-picture.

(ii) In a similar vein, we have a **diagram** as in Fig. 3.3 above, obtained by replacing the “ $\mathcal{D}_{\underline{v}}^+$ ” in the middle of Fig. 3.2 by “ $\mathcal{D}_{\underline{v}}^+ \curvearrowright \mathcal{O}_{C_{\underline{v}}^+}^\times$ ”. Here, each horizontal and vertical “— —” denotes the relationship between  ${}^{(-)}\mathcal{D}_{\underline{v}}$  and  $\mathcal{D}_{\underline{v}}^+$  discussed in (i); when  $\underline{v} \in \mathbb{V}^{\text{non}}$ , the notation “ $\mathcal{D}_{\underline{v}}^+ \curvearrowright \mathcal{O}_{C_{\underline{v}}^+}^\times$ ” denotes an isomorph of the pair consisting of the category  $\mathcal{D}_{\underline{v}}^+$  together with the group-like monoid  $\mathcal{O}_{C_{\underline{v}}^+}^\times$  on  $\mathcal{D}_{\underline{v}}^+$ ; when  $\underline{v} \in \mathbb{V}^{\text{arc}}$ , the notation “ $\mathcal{D}_{\underline{v}}^+ \curvearrowright \mathcal{O}_{C_{\underline{v}}^+}^\times$ ” denotes an isomorph of the pair consisting of the object  $\mathcal{D}_{\underline{v}}^+ \in \text{Ob}(\mathbb{TM}^+)$  and the topological group  $\mathcal{O}_{C_{\underline{v}}^+}^\times$  [which is isomorphic — but not canonically! — to the compact factor of  $\mathcal{D}_{\underline{v}}^+$ ]. Just as in the case of (i), this diagram admits **arbitrary permutation symmetries** among the labels  $n \in \mathbb{Z}$  corresponding to the various  $\Theta$ -Hodge theaters.

**Remark 3.9.1.** If one formulates things relative to the language of [AbsTopIII], Definition 3.5, then  ${}^{(-)}\mathcal{D}_{\underline{v}}^+$  constitutes a **core**. Relative to the theory of [AbsTopIII], §5, this core is essentially the **mono-analytic core** discussed in [AbsTopIII], §13; [AbsTopIII], Remark 5.10.2, (ii). Indeed, the symbol “ $\vdash$ ” is intended — both in [AbsTopIII] and in the present series of papers! — as an abbreviation for the term “*mono-analytic*”.

<!-- page 93 -->
**Remark 3.9.2.** Whereas the *étale-picture* of Corollary 3.9, (i), will remain valid throughout the development of the remainder of the theory of the present series of papers, the local units “ $\mathcal{O}_{\mathcal{C}_v^+}^\times$ ” that appear in Corollary 3.9, (ii), will ultimately *cease to be a constant invariant* of various enhanced versions of the Frobenius-picture that will arise in the theory of [IUTchIII]. In a word, these enhancements revolve around the incorporation into each Hodge theater of the “*rotation of addition* [i.e.,  $\boxplus$ ]” and “*multiplication* [i.e.,  $\boxtimes$ ]” in the style of the theory of [AbsTopIII].

## **Remark 3.9.3.**

(i) As discussed in [AbsTopIII], §I3; [AbsTopIII], Remark 5.10.2, (ii), the “*mono-analytic core*”  $\{\mathcal{D}_v^+\}_{v \in \mathbb{V}}$  may be thought of as a sort of **fixed underlying real-analytic surface** associated to a number field on which various *holomorphic structures* are imposed. Then the Frobenius-picture in its entirety may be thought of as a sort of **global arithmetic analogue** of the notion of a **Teichmüller geodesic** in *classical complex Teichmüller theory* or, alternatively, as a global arithmetic analogue of the **canonical liftings** of *p-adic Teichmüller theory* [cf. the discussion of [AbsTopIII], §I5].

(ii) Recall that in classical complex Teichmüller theory, **one** of the **two** real dimensions of the surface is **dilated** as one moves along a Teichmüller geodesic, while the **other** of the two real dimensions is **held fixed**. In the case of the Frobenius-picture of Corollary 3.8, the **local units** “ $\mathcal{O}^\times$ ” correspond to the dimension that is **held fixed**, while the **local value groups** are subject to “ $\Theta$ -dilations” as one moves along the diagram constituted by the Frobenius-picture. Note that in order to construct such a mathematical structure in which the local units and local value groups are treated **independently**, it is of crucial importance to avail oneself of the various **characteristic splittings** that appear in the split Frobenioids of Examples 3.2, 3.3, 3.4. Here, we note in passing that, in the case of Example 3.2, this splitting corresponds to the “**constant multiple rigidity**” of the *étale theta function*, which forms a central theme of the theory of [EtTh].

(iii) In classical complex Teichmüller theory, the two real dimensions of the surface that are treated independently of one another correspond to the **real** and **imaginary** parts of the coordinate obtained by locally integrating the square root of a given square differential. In particular, it is of crucial importance in classical complex Teichmüller theory that these real and imaginary parts *not be* “*subject to confusion with one another*”. In the case of the square root of a square differential, the only indeterminacy that arises is indeterminacy with respect to *multiplication by -1*, an operation that satisfies the *crucial property of preserving the real and imaginary parts of a complex number*. By contrast, it is interesting to note that

if, for  $n \geq 3$ , one attempts to construct Teichmüller deformations in the fashion of classical complex Teichmüller theory by means of coordinates obtained by *locally integrating the  $n$ -th root of a given section of the  $n$ -th tensor power of the sheaf of differentials*, then one must contend with an indeterminacy with respect to *multiplication by an  $n$ -th root of unity*, an operation that results in an *essential confusion between the real and imaginary parts of a complex number*.

<!-- page 94 -->
(iv) Whereas linear movement along the oriented graph  $\bar{\Gamma}$  of Corollary 3.8 corresponds to the *linear flow* along a Teichmüller geodesic, the “*rotation of addition* [i.e., ‘ $\boxplus$ ’] and *multiplication* [i.e., ‘ $\boxtimes$ ’]” in the style of the theory of [AbsTopIII] — which will be incorporated into the theory of the present series of papers in [IUTchIII] [cf. Remark 3.9.2] — corresponds to *rotations around a fixed point* in the complex geometry arising from Teichmüller theory [cf., e.g., the discussion of [AbsTopIII], §I3; the hyperbolic geometry of the upper half-plane, regarded as the “Teichmüller space” of compact Riemann surfaces of genus 1]. Alternatively, in the analogy with  $p$ -adic Teichmüller theory, this “rotation of  $\boxplus$  and  $\boxtimes$ ” corresponds to the *Frobenius morphism in positive characteristic* — cf. the discussion of [AbsTopIII], §I5.

**Remark 3.9.4.** At first glance, the assignment “ ${}^n\underline{\Theta}_v \mapsto (^{n+1})q_{\underline{v}}$ ” [cf. Remark 3.8.1, (i)] may strike the reader as being nothing more than a “*conventional evaluation map*” [i.e., of the theta function at a torsion point — cf. the discussion of Example 3.2, (iv)]. Although we shall ultimately be interested, in the theory of the present series of papers, in such “*Hodge-Arakelov-style evaluation maps*” [within a fixed Hodge theater!] of the theta function at torsion points [cf. the theory of [IUTchII]], the  $\Theta$ -link considered here *differs quite fundamentally* from such conventional evaluation maps in the following respect:

*the value  ${}^n\underline{q}_v$  belongs to a **distinct scheme theory** — i.e., the scheme theory represented by the distinct  $\Theta$ -Hodge theater  $(^{n+1})\mathcal{HT}^\Theta$  — from the **base**  ${}^n\underline{q}_{\underline{v}}$  [which belongs to the scheme theory represented by the  $\Theta$ -Hodge theater  ${}^n\mathcal{HT}^\Theta$ ] over which the theta function  ${}^n\underline{\Theta}_v$  is constructed.*

The distinctness of the ring/scheme theories of distinct  $\Theta$ -Hodge theaters may be seen, for instance, in the *indeterminacy* of the isomorphism between the associated isomorphs of  $\mathcal{D}_v^+$ , an indeterminacy which has the effect of *obliterating* the ring structure — i.e., the “*arithmetic holomorphic structure*” — associated to  ${}^n\mathcal{D}_v$  for distinct  $n$  [cf. the discussion of Remark 3.8.1, (iii), (iv)].

<!-- page 95 -->
## Section 4: Multiplicative Combinatorial Teichmüller Theory

In the present §4, we begin to prepare for the construction of the various “enhancements” to the  $\Theta$ -Hodge theaters of §3 that will be made in §5. More precisely, in the present §4, we discuss the *combinatorial aspects* of the “ $\mathcal{D}$ ” — i.e., in the terminology of the theory of Frobenioids, the “*base category*” — *portion* of the notions to be introduced in §5 below. In a word, these combinatorial aspects revolve around the “**functorial dynamics**” *imposed upon the various number fields and local fields involved by the “labels”*

$$\in \mathbb{F}_l^* \stackrel{\text{def}}{=} \mathbb{F}_l^\times / \{\pm 1\}$$

— where we note that the set  $\mathbb{F}_l^*$  is of *cardinality  $l^* \stackrel{\text{def}}{=} (l-1)/2$*  — of the  $l$ -torsion points at which we intend to conduct, in [IUTchII], the “*Hodge-Arakelov-theoretic evaluation*” of the étale theta function studied in [EtTh] [cf. Remarks 4.3.1; 4.3.2; 4.5.1, (v); 4.9.1, (i)].

In the following, we fix a collection of *initial  $\Theta$ -data*

$$(\overline{F}/F, X_F, l, \underline{C}_K, \underline{\mathbb{V}}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \underline{\epsilon})$$

as in Definition 3.1; also, we shall use the various notations introduced in Definition 3.1 for various objects associated to this initial  $\Theta$ -data.

### Definition 4.1.

(i) We define a *holomorphic base-prime-strip*, or  $\mathcal{D}$ -prime-strip, [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^\dagger \mathfrak{D} = \{{}^\dagger \mathcal{D}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$$

that satisfies the following conditions: (a) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , then  ${}^\dagger \mathcal{D}_{\underline{v}}$  is a *category* which admits an equivalence of categories  ${}^\dagger \mathcal{D}_{\underline{v}} \xrightarrow{\sim} \mathcal{D}_{\underline{v}}$  [where  $\mathcal{D}_{\underline{v}}$  is as in Examples 3.2, (i); 3.3, (i)]; (b) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , then  ${}^\dagger \mathcal{D}_{\underline{v}}$  is an Aut-*holomorphic orbispace* such that there exists an isomorphism of Aut-holomorphic orbispaces  ${}^\dagger \mathcal{D}_{\underline{v}} \xrightarrow{\sim} \mathcal{D}_{\underline{v}}$  [where  $\mathcal{D}_{\underline{v}}$  is as in Example 3.4, (i)]. Observe that if  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , then  $\pi_1({}^\dagger \mathcal{D}_{\underline{v}})$  determines, in a functorial fashion, a *topological* [in fact, *profinite* if  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ ] group corresponding to “ $\underline{C}_{\underline{v}}$ ” [cf. Corollary 1.2 if  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ ; [EtTh], Proposition 2.4, if  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ], which contains  $\pi_1({}^\dagger \mathcal{D}_{\underline{v}})$  as an open subgroup; thus, if we write  ${}^\dagger \mathcal{D}_{\underline{v}}$  for  $\mathcal{B}(-)^0$  of this topological group, then we obtain a *natural morphism*  ${}^\dagger \mathcal{D}_{\underline{v}} \rightarrow {}^\dagger \mathcal{D}_{\underline{v}}$  [cf. §0]. In a similar vein, if  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , then since  $\underline{X}_{\underline{v}}$  admits a  $K_{\underline{v}}$ -core, a routine translation into the “language of Aut-holomorphic orbispaces” of the argument given in the proof of Corollary 1.2 [cf. also [AbsTopIII], Corollary 2.4] reveals that  ${}^\dagger \mathcal{D}_{\underline{v}}$  determines, in a functorial fashion, an Aut-holomorphic orbispace  ${}^\dagger \mathcal{D}_{\underline{v}}$  corresponding to “ $\underline{C}_{\underline{v}}$ ”, together with a *natural morphism*  ${}^\dagger \mathcal{D}_{\underline{v}} \rightarrow {}^\dagger \mathcal{D}_{\underline{v}}$  of Aut-holomorphic orbispaces. Thus, in summary, one obtains a collection of data

$${}^\dagger \underline{\mathcal{D}} = \{{}^\dagger \mathcal{D}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$$

<!-- page 96 -->
completely determined by  ${}^\dagger\mathfrak{D}$ .

(ii) Suppose that we are in the situation of (i). Then observe that by applying the *group-theoretic algorithm* of [AbsTopI], Lemma 4.5 [cf., especially, [AbsTopI], Lemma 4.5, (v), as well as Remark 1.2.2, (ii), of the present paper], to construct the set of conjugacy classes of cuspidal decomposition groups of the topological group  $\pi_1({}^\dagger\mathcal{D}_v)$  when  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , or by considering  $\pi_0(-)$  of a cofinal collection of “neighborhoods of infinity” [i.e., complements of compact subsets] of the underlying topological space of  ${}^\dagger\mathcal{D}_v$  when  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , it makes sense to speak of the *set of cusps* of  ${}^\dagger\mathcal{D}_v$ ; a similar observation applies to  ${}^\dagger\underline{\mathcal{D}_v}$ , for  $\underline{v} \in \underline{\mathbb{V}}$ . If  $\underline{v} \in \underline{\mathbb{V}}$ , then we define a *label class of cusps* of  ${}^\dagger\mathcal{D}_v$  to be the set of cusps of  ${}^\dagger\mathcal{D}_v$  that lie over a single “nonzero cusp” [i.e., a cusp that arises from a *nonzero element* of the quotient “ $Q$ ” that appears in the definition of a “hyperbolic orbicurve of type  $(1, l\text{-tors})_\pm$ ” given in [EtTh], Definition 2.1] of  ${}^\dagger\underline{\mathcal{D}_v}$ ; write

$$\text{LabCusp}({}^\dagger\mathcal{D}_v)$$

for the *set of label classes of cusps* of  ${}^\dagger\mathcal{D}_v$ . Thus, for each  $\underline{v} \in \underline{\mathbb{V}}$ ,  $\text{LabCusp}({}^\dagger\mathcal{D}_v)$  admits a natural  $\mathbb{F}_l^*$ -torsor structure [i.e., which arises from the natural action of  $\mathbb{F}_l^\times$  on the quotient “ $Q$ ” of [EtTh], Definition 2.1]. Moreover, [for any  $\underline{v} \in \underline{\mathbb{V}}!$ ] one may construct, solely from  ${}^\dagger\mathcal{D}_v$ , a *canonical element*

$${}^\dagger\eta_{\underline{v}} \in \text{LabCusp}({}^\dagger\mathcal{D}_v)$$

determined by “ $\underline{\epsilon}_v$ ” [cf. the notation of Definition 3.1, (f)]. [Indeed, this follows from [EtTh], Corollary 2.9, for  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , from Corollary 1.2 for  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}} \cap \underline{\mathbb{V}}^{\text{non}}$ , and from the evident translation into the “language of Aut-holomorphic orbispaces” of Corollary 1.2 for  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ .]

(iii) We define a *mono-analytic base-prime-strip*, or  $\mathcal{D}^+$ -prime-strip, [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^\dagger\mathfrak{D}^+ = \{{}^\dagger\mathcal{D}_v^+\}_{v \in \underline{\mathbb{V}}}$$

that satisfies the following conditions: (a) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , then  ${}^\dagger\mathcal{D}_v^+$  is a *category* which admits an equivalence of categories  ${}^\dagger\mathcal{D}_v^+ \xrightarrow{\sim} \mathcal{D}_v^+$  [where  $\mathcal{D}_v^+$  is as in Examples 3.2, (i); 3.3, (i)]; (b) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , then  ${}^\dagger\mathcal{D}_v^+$  is an object of the category  $\mathbb{TM}^+$  [so, if  $\mathcal{D}_v^+$  is as in Example 3.4, (ii), then there exists an isomorphism  ${}^\dagger\mathcal{D}_v^+ \xrightarrow{\sim} \mathcal{D}_v^+$  in  $\mathbb{TM}^+$ ].

(iv) A *morphism of  $\mathcal{D}$ - (respectively,  $\mathcal{D}^+$ -) prime-strips* is defined to be a collection of morphisms, indexed by  $\underline{\mathbb{V}}$ , between the various constituent objects of the prime-strips. Following the conventions of §0, one thus has a notion of *capsules of  $\mathcal{D}$ - (respectively,  $\mathcal{D}^+$ -) and morphisms of capsules of  $\mathcal{D}$ - (respectively,  $\mathcal{D}^+$ -) prime-strips*. Note that to any  $\mathcal{D}$ -prime-strip  ${}^\dagger\mathfrak{D}$ , one may associate, in a natural way, a  $\mathcal{D}^+$ -prime-strip  ${}^\dagger\mathfrak{D}^+$  — which we shall refer to as the *mono-analyticization* of  ${}^\dagger\mathfrak{D}$  — by considering appropriate subcategories at the *nonarchimedean primes* [cf. Examples 3.2, (i), (vi); 3.3, (i), (iii)], or by applying the construction of Example 3.4, (ii), at the *archimedean primes*.

<!-- page 97 -->
(v) Write

$$\mathcal{D}^\circ \stackrel{\text{def}}{=} \mathcal{B}(\underline{C}_K)^0$$

[cf. §0]. Then recall from [AbsTopIII], Theorem 1.9 [cf. Remark 3.1.2], that there exists a *group-theoretic algorithm* for reconstructing, from  $\pi_1(\mathcal{D}^\circ)$  [cf. §0], the algebraic closure “ $\overline{F}$ ” of the base field “ $K$ ”, hence also the *set of valuations* “ $\mathbb{V}(\overline{F})$ ” [e.g., as a collection of topologies on  $\overline{F}$  — cf., e.g., [AbsTopIII], Corollary 2.8]. Moreover, for  $\underline{w} \in \mathbb{V}(K)^{\text{arc}}$ , let us recall [cf. Remark 3.1.2; [AbsTopIII], Corollaries 2.8, 2.9] that one may *reconstruct group-theoretically*, from  $\pi_1(\mathcal{D}^\circ)$ , the Aut-*holomorphic orbispace*  $\underline{\mathbb{C}}_w$  associated to  $\underline{C}_w$ . Let  ${}^\dagger\mathcal{D}^\circ$  be a category equivalent to  $\mathcal{D}^\circ$ . Then let us write

$$\overline{\mathbb{V}}({}^\dagger\mathcal{D}^\circ)$$

for the set of valuations [i.e., “ $\mathbb{V}(\overline{F})$ ”], equipped with its natural  $\pi_1({}^\dagger\mathcal{D}^\circ)$ -action,

$$\mathbb{V}({}^\dagger\mathcal{D}^\circ) \stackrel{\text{def}}{=} \overline{\mathbb{V}}({}^\dagger\mathcal{D}^\circ)/\pi_1({}^\dagger\mathcal{D}^\circ)$$

for the quotient of  $\overline{\mathbb{V}}({}^\dagger\mathcal{D}^\circ)$  by  $\pi_1({}^\dagger\mathcal{D}^\circ)$  [i.e., “ $\mathbb{V}(K)$ ”], and, for  $\underline{w} \in \mathbb{V}({}^\dagger\mathcal{D}^\circ)^{\text{arc}}$ ,

$$\underline{\mathbb{C}}({}^\dagger\mathcal{D}^\circ, \underline{w})$$

[i.e., “ $\underline{\mathbb{C}}_w$ ” — cf. the discussion of [AbsTopIII], Definition 5.1, (ii)] for the Aut-holomorphic orbispace obtained by applying these group-theoretic reconstruction algorithms to  $\pi_1({}^\dagger\mathcal{D}^\circ)$ . Now if  $\mathbb{U}$  is an arbitrary Aut-*holomorphic orbispace*, then let us define a *morphism*

$$\mathbb{U} \rightarrow {}^\dagger\mathcal{D}^\circ$$

to be a morphism of Aut-holomorphic orbispaces [cf. [AbsTopIII], Definition 2.1, (ii)]  $\mathbb{U} \rightarrow \underline{\mathbb{C}}({}^\dagger\mathcal{D}^\circ, \underline{w})$  for some  $\underline{w} \in \mathbb{V}({}^\dagger\mathcal{D}^\circ)^{\text{arc}}$ . Thus, it makes sense to speak of the pre-composite (respectively, post-composite) of such a morphism  $\mathbb{U} \rightarrow {}^\dagger\mathcal{D}^\circ$  with a morphism of Aut-holomorphic orbispaces (respectively, with an isomorphism [cf. §0]  ${}^\dagger\mathcal{D}^\circ \xrightarrow{\sim} {}^\dagger\mathcal{D}^\circ$  [i.e., where  ${}^\dagger\mathcal{D}^\circ$  is a category equivalent to  $\mathcal{D}^\circ$ ]). Finally, just as in the discussion of (ii) in the case of “ $\underline{v} \in \mathbb{V}^{\text{good}} \cap \mathbb{V}^{\text{non}}$ ”, we may apply [AbsTopI], Lemma 4.5 [cf. also Remark 1.2.2, (ii), of the present paper], to conclude that it makes sense to speak of the *set of cusps* of  ${}^\dagger\mathcal{D}^\circ$ , as well as the *set of label classes of cusps*

$$\text{LabCusp}({}^\dagger\mathcal{D}^\circ)$$

of  ${}^\dagger\mathcal{D}^\circ$ , which admits a natural  $\mathbb{F}_l^*$ -*torsor structure*.

(vi) Let  ${}^\dagger\mathcal{D}^\circ$  be a category equivalent to  $\mathcal{D}^\circ$ ,  ${}^\dagger\mathfrak{D} = \{{}^\dagger\mathcal{D}_v\}_{v \in \mathbb{V}}$  a  $\mathcal{D}$ -*prime-strip*. If  $\underline{v} \in \mathbb{V}$ , then we define a *poly-morphism*  ${}^\dagger\mathcal{D}_v \rightarrow {}^\dagger\mathcal{D}^\circ$  to be a collection of morphisms  ${}^\dagger\mathcal{D}_v \rightarrow {}^\dagger\mathcal{D}^\circ$  [cf. §0 when  $\underline{v} \in \mathbb{V}^{\text{non}}$ ; (v) when  $\underline{v} \in \mathbb{V}^{\text{arc}}$ ]. We define a *poly-morphism*

$${}^\dagger\mathfrak{D} \rightarrow {}^\dagger\mathcal{D}^\circ$$

to be a collection of poly-morphisms  $\{{}^\dagger\mathcal{D}_v \rightarrow {}^\dagger\mathcal{D}^\circ\}_{v \in \mathbb{V}}$ . Finally, if  $\{{}^e\mathfrak{D}\}_{e \in E}$  is a *capsule of  $\mathcal{D}$ -prime-strips*, then we define a *poly-morphism*

$$\{{}^e\mathfrak{D}\}_{e \in E} \rightarrow {}^\dagger\mathcal{D}^\circ \text{ (respectively, } \{{}^e\mathfrak{D}\}_{e \in E} \rightarrow {}^\dagger\mathfrak{D} \text{)}$$

<!-- page 98 -->
to be a collection of poly-morphisms  $\{{}^e\mathfrak{D} \rightarrow {}^\dagger\mathcal{D}^\circ\}_{e \in E}$  (respectively,  $\{{}^e\mathfrak{D} \rightarrow {}^\dagger\mathfrak{D}\}_{e \in E}$ ).

The following result follows immediately from the discussion of Definition 4.1, (ii).

**Proposition 4.2. (The Set of Label Classes of Cusps of a Base-Prime-Strip)** *Let  ${}^\dagger\mathfrak{D} = \{{}^\dagger\mathcal{D}_{\underline{v}}\}_{\underline{v} \in \mathbb{V}}$  be a  $\mathcal{D}$ -prime-strip. Then for any  $\underline{v}, \underline{w} \in \mathbb{V}$ , there exist bijections*

$$\text{LabCusp}({}^\dagger\mathcal{D}_{\underline{v}}) \xrightarrow{\sim} \text{LabCusp}({}^\dagger\mathcal{D}_{\underline{w}})$$

*that are uniquely determined by the condition that they be compatible with the assignments  ${}^\dagger\eta_{\underline{v}} \mapsto {}^\dagger\eta_{\underline{w}}$  [cf. Definition 4.1, (ii)], as well as with the  $\mathbb{F}_l^*$ -torsor structures on either side. In particular, these bijections are preserved by arbitrary isomorphisms of  $\mathcal{D}$ -prime-strips. Thus, by identifying the various “LabCusp( ${}^\dagger\mathcal{D}_{\underline{v}}$ )” via these bijections, it makes sense to write  $\text{LabCusp}({}^\dagger\mathfrak{D})$ . Finally,  $\text{LabCusp}({}^\dagger\mathfrak{D})$  is equipped with a canonical element, arising from the  ${}^\dagger\eta_{\underline{v}}$  [for  $\underline{v} \in \mathbb{V}$ ], as well as a natural  $\mathbb{F}_l^*$ -torsor structure; in particular, this canonical element and  $\mathbb{F}_l^*$ -torsor structure determine a natural bijection*

$$\text{LabCusp}({}^\dagger\mathfrak{D}) \xrightarrow{\sim} \mathbb{F}_l^*$$

*that is preserved by isomorphisms of  $\mathcal{D}$ -prime-strips.*

**Remark 4.2.1.** Note that if, in Examples 3.3, 3.4 — i.e., at  $\underline{v} \in \mathbb{V}^{\text{good}}$  — one defines “ $\mathcal{D}_{\underline{v}}$ ” by means of “ $\underline{\mathcal{C}}_{\underline{v}}$ ” instead of “ $\underline{X}_{\underline{v}}$ ”, then there does not exist a system of bijections as in Proposition 4.2. Indeed, by the *Tchebotarev density theorem* [cf., e.g., [Lang], Chapter VIII, §4, Theorem 10], it follows immediately that there exist  $\underline{v} \in \mathbb{V}$  such that, for a suitable embedding  $\text{Gal}(K/F) \hookrightarrow GL_2(\mathbb{F}_l)$ , the decomposition subgroup in  $\text{Gal}(K/F) \hookrightarrow GL_2(\mathbb{F}_l)$  determined [up to conjugation] by  $\underline{v}$  is equal to the *subgroup of diagonal matrices* with determinant 1. Thus, if  ${}^\dagger\mathfrak{D} = \{{}^\dagger\mathcal{D}_{\underline{v}}\}_{\underline{v} \in \mathbb{V}}$ ,  ${}^\dagger\mathfrak{D} = \{{}^\dagger\mathcal{D}_{\underline{v}}\}_{\underline{v} \in \mathbb{V}}$  are as in Definition 4.1, (i), then for such a  $\underline{v}$ , the automorphism group of  ${}^\dagger\mathcal{D}_{\underline{v}}$  acts *transitively* on the set of label classes of cusps of  ${}^\dagger\mathcal{D}_{\underline{v}}$ , while the automorphism group of  ${}^\dagger\mathcal{D}_{\underline{w}}$  acts *trivially* [by [EtTh], Corollary 2.9] on the set of label classes of cusps of  ${}^\dagger\mathcal{D}_{\underline{w}}$  for any  $\underline{w} \in \mathbb{V}^{\text{bad}}$ .

**Example 4.3. Model Base-NF-Bridges.** In the following, we construct the “*models*” for the notion of a “base-NF-bridge” [cf. Definition 4.6, (i), below].

(i) Write

$$\text{Aut}_{\epsilon}(\underline{\mathcal{C}}_K) \subseteq \text{Aut}(\underline{\mathcal{C}}_K) \cong \text{Out}(\Pi_{\underline{\mathcal{C}}_K}) \cong \text{Aut}(\mathcal{D}^\circ)$$

— where the first “ $\cong$ ” follows, for instance, from [AbsTopIII], Theorem 1.9 — for the subgroup of elements which *fix the cusp  $\epsilon$* . Now let us recall that the profinite group  $\Delta_X$  may be *reconstructed group-theoretically* from  $\Pi_{\underline{\mathcal{C}}_K}$  [cf. [AbsTopII], Corollary 3.3, (i), (ii); [AbsTopII], Remark 3.3.2; [AbsTopI], Example 4.8]. Since

<!-- page 99 -->
inner automorphisms of  $\Pi_{\underline{C}_K}$  clearly act *by multiplication by*  $\pm 1$  on the  $l$ -torsion points of  $E_{\bar{F}}$  [i.e., on  $\Delta_X^{ab} \otimes \mathbb{F}_l$ ], we obtain a natural homomorphism  $\text{Out}(\Pi_{\underline{C}_K}) \rightarrow \text{Aut}(\Delta_X^{ab} \otimes \mathbb{F}_l)/\{\pm 1\}$ . Thus, it follows immediately from the discussion of the notation “ $K$ ”, “ $\underline{C}_K$ ”, and “ $\epsilon$ ” in Definition 3.1, (c), (d), (f) [cf. also Remark 3.1.5; the discussion preceding [EtTh], Definition 2.1; the discussion of [EtTh], Remark 2.6.1], that, relative to an isomorphism  $\text{Aut}(\Delta_X^{ab} \otimes \mathbb{F}_l)/\{\pm 1\} \xrightarrow{\sim} GL_2(\mathbb{F}_l)/\{\pm 1\}$  arising from a suitable choice of *basis* for  $\Delta_X^{ab} \otimes \mathbb{F}_l$ , if we write  $\text{Im}(G_{F_{\text{mod}}}) \subseteq GL_2(\mathbb{F}_l)/\{\pm 1\}$  for the *image* of the *natural action* [i.e., modulo  $\{\pm 1\}$ ] of  $G_{F_{\text{mod}}} \stackrel{\text{def}}{=} \text{Gal}(\bar{F}/F_{\text{mod}})$  on the  $l$ -torsion points of  $E_F$  [cf. the homomorphism of the display of Definition 3.1, (c); the model “ $C_{F_{\text{mod}}}$ ” discussed in Remark 3.1.7], then the images of the groups  $\text{Aut}_{\epsilon}(\underline{C}_K)$ ,  $\text{Aut}(\underline{C}_K)$  may be identified with the subgroups consisting of elements of the form

$$\left\{ \begin{pmatrix} * & * \\ 0 & \pm 1 \end{pmatrix} \right\} \subseteq \left\{ \begin{pmatrix} * & * \\ 0 & * \end{pmatrix} \right\} \subseteq \text{Im}(G_{F_{\text{mod}}}) \quad \left( \supseteq SL_2(\mathbb{F}_l)/\{\pm 1\} \right)$$

— i.e., “*semi-unipotent, up to*  $\pm 1$ ” and “*Borel*” subgroups — of  $\text{Im}(G_{F_{\text{mod}}}) \subseteq GL_2(\mathbb{F}_l)/\{\pm 1\}$ . Write

$$\text{Aut}_{\epsilon}^{SL}(\underline{C}_K) \subseteq \text{Aut}_{\epsilon}(\underline{C}_K), \quad \text{Aut}^{SL}(\underline{C}_K) \subseteq \text{Aut}(\underline{C}_K)$$

for the respective subgroups of elements that *act trivially* on the subfield  $F(\mu_l) \subseteq K$  [cf. Remark 3.1.7, (iii)] and

$$\underline{\mathbb{V}}^{\pm \text{un}} \stackrel{\text{def}}{=} \text{Aut}_{\epsilon}(\underline{C}_K) \cdot \underline{\mathbb{V}} \subseteq \underline{\mathbb{V}}^{\text{Bor}} \stackrel{\text{def}}{=} \text{Aut}(\underline{C}_K) \cdot \underline{\mathbb{V}} \subseteq \mathbb{V}(K)$$

for the resulting subsets of  $\mathbb{V}(K)$ . Thus, one verifies immediately that the subgroup  $\text{Aut}_{\epsilon}(\underline{C}_K) \subseteq \text{Aut}(\underline{C}_K)$  is *normal*, and that we have *natural isomorphisms*

$$\text{Aut}^{SL}(\underline{C}_K)/\text{Aut}_{\epsilon}^{SL}(\underline{C}_K) \xrightarrow{\sim} \text{Aut}(\underline{C}_K)/\text{Aut}_{\epsilon}(\underline{C}_K) \xrightarrow{\sim} \mathbb{F}_l^*$$

— so we may think of  $\underline{\mathbb{V}}^{\text{Bor}}$  as the  $\mathbb{F}_l^*$ -orbit of  $\underline{\mathbb{V}}^{\pm \text{un}}$ . Also, we observe that [in light of the above discussion] it follows immediately that there exists a *group-theoretic algorithm* for reconstructing, from  $\pi_1(\mathcal{D}^{\circ})$  [i.e., an isomorph of  $\Pi_{\underline{C}_K}$ ] the subgroup

$$\text{Aut}_{\epsilon}(\mathcal{D}^{\circ}) \subseteq \text{Aut}(\mathcal{D}^{\circ})$$

determined by  $\text{Aut}_{\epsilon}(\underline{C}_K)$ .

(ii) Let  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ . Then the natural restriction functor on finite étale coverings arising from the natural composite morphism  $\underline{X}_{\underline{v}} \rightarrow \underline{C}_{\underline{v}} \rightarrow \underline{C}_K$  if  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$  (respectively,  $\underline{X}_{\underline{v}} \rightarrow \underline{C}_{\underline{v}} \rightarrow \underline{C}_K$  if  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ) determines [cf. Examples 3.2, (i); 3.3, (i)] a *natural morphism*  $\phi_{\bullet, \underline{v}}^{\text{NF}} : \mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}^{\circ}$  [cf. §0 for the definition of the term “morphism”]. Write

$$\phi_{\underline{v}}^{\text{NF}} : \mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}^{\circ}$$

for the *poly-morphism* given by the collection of morphisms  $\mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}^{\circ}$  of the form

$$\beta \circ \phi_{\bullet, \underline{v}}^{\text{NF}} \circ \alpha$$

<!-- page 100 -->
— where  $\alpha \in \text{Aut}(\mathcal{D}_{\underline{v}}) \cong \text{Aut}(\underline{X}_{\gamma_{\underline{v}}})$  (respectively,  $\alpha \in \text{Aut}(\mathcal{D}_{\underline{v}}) \cong \text{Aut}(\underline{X}_{\underline{v}})$ );  $\beta \in \text{Aut}_{\underline{\epsilon}}(\mathcal{D}^{\circ}) \cong \text{Aut}_{\underline{\epsilon}}(\underline{C}_K)$  [cf., e.g., [AbsTopIII], Theorem 1.9].

(iii) Let  $\underline{v} \in \overline{\mathbb{V}}^{\text{arc}}$ . Thus, [cf. Example 3.4, (i)] we have a *tautological morphism*  $\mathcal{D}_{\underline{v}} = \overline{\mathbb{X}}_{\gamma_{\underline{v}}} \rightarrow \underline{\mathbb{C}}_{\underline{v}} \xrightarrow{\sim} \underline{\mathbb{C}}(\mathcal{D}^{\circ}, \underline{v})$ , hence a morphism  $\phi_{\bullet, \underline{v}}^{\text{NF}} : \mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}^{\circ}$  [cf. Definition 4.1, (v)]. Write

$$\phi_{\underline{v}}^{\text{NF}} : \mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}^{\circ}$$

for the *poly-morphism* given by the collection of morphisms  $\mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}^{\circ}$  of the form

$$\beta \circ \phi_{\bullet, \underline{v}}^{\text{NF}} \circ \alpha$$

— where  $\alpha \in \text{Aut}(\mathcal{D}_{\underline{v}}) \cong \text{Aut}(\overline{\mathbb{X}}_{\gamma_{\underline{v}}})$  [cf. [AbsTopIII], Corollary 2.3];  $\beta \in \text{Aut}_{\underline{\epsilon}}(\mathcal{D}^{\circ}) \cong \text{Aut}_{\underline{\epsilon}}(\underline{C}_K)$ .

(iv) For each  $j \in \mathbb{F}_l^*,$  let

$$\mathfrak{D}_j = \{\mathcal{D}_{\underline{v}_j}\}_{\underline{v} \in \underline{\mathbb{V}}}$$

— where we use the notation  $\underline{v}_j$  to denote the pair  $(j, \underline{v})$  — be a *copy* of the “tautological  $\mathcal{D}$ -prime-strip”  $\{\mathcal{D}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$ . Let us denote by

$$\phi_1^{\text{NF}} : \mathfrak{D}_1 \rightarrow \mathcal{D}^{\circ}$$

[where, by abuse of notation, we write “1” for the element of  $\mathbb{F}_l^*$  determined by 1] the *poly-morphism* determined by the collection  $\{\phi_{\underline{v}_1}^{\text{NF}} : \mathcal{D}_{\underline{v}_1} \rightarrow \mathcal{D}^{\circ}\}_{\underline{v} \in \underline{\mathbb{V}}}$  of copies of the poly-morphisms  $\phi_{\underline{v}}^{\text{NF}}$  constructed in (ii), (iii). Note that  $\phi_1^{\text{NF}}$  is *stabilized by the action of*  $\text{Aut}_{\underline{\epsilon}}(\underline{C}_K)$  *on*  $\mathcal{D}^{\circ}$ . Thus, it makes sense to consider, for arbitrary  $j \in \mathbb{F}_l^*,$  the *poly-morphism*

$$\phi_j^{\text{NF}} : \mathfrak{D}_j \rightarrow \mathcal{D}^{\circ}$$

obtained [via any isomorphism  $\mathfrak{D}_1 \cong \mathfrak{D}_j$ ] by *post-composing with the “poly-action”* [i.e., action via poly-automorphisms — cf. (i)] of  $j \in \mathbb{F}_l^*$  on  $\mathcal{D}^{\circ}$ . Let us write

$$\mathfrak{D}_* \stackrel{\text{def}}{=} \{\mathfrak{D}_j\}_{j \in \mathbb{F}_l^*}$$

for the *capsule of  $\mathcal{D}$ -prime-strips* indexed by  $j \in \mathbb{F}_l^*$  [cf. Definition 4.1, (iv)] and denote by

$$\phi_*^{\text{NF}} : \mathfrak{D}_* \rightarrow \mathcal{D}^{\circ}$$

the *poly-morphism* given by the collection of poly-morphisms  $\{\phi_j^{\text{NF}}\}_{j \in \mathbb{F}_l^*}$ . Thus,  $\phi_*^{\text{NF}}$  is *equivariant* with respect to the *natural poly-action of*  $\mathbb{F}_l^*$  *on*  $\mathcal{D}^{\circ}$  and the *natural permutation poly-action of*  $\mathbb{F}_l^*$ , via capsule-full [cf. §0] poly-automorphisms, on the constituents of the capsule  $\mathfrak{D}_*$ . In particular, we obtain a *natural poly-action of*  $\mathbb{F}_l^*$  on the collection of data  $(\mathfrak{D}_*, \mathcal{D}^{\circ}, \phi_*^{\text{NF}})$ .

<!-- page 101 -->
## **Remark 4.3.1.**

(i) Suppose, for simplicity, in the following discussion that  $F = F_{\text{mod}}$ . Note that the morphism of schemes  $\text{Spec}(K) \rightarrow \text{Spec}(F)$  [or, equivalently, the homomorphism of rings  $F \hookrightarrow K$ ] *does not admit a section*. This nonexistence of a section is closely related to the *nonexistence of a “global multiplicative subspace”* of the sort discussed in [HASurII], Remark 3.7. In the context of *loc. cit.*, this nonexistence of a “global multiplicative subspace” may be thought of as a concrete way of representing the *principal obstruction* to applying the scheme-theoretic Hodge-Arakelov theory of [HASurI], [HASurII] to diophantine geometry. From this point of view, if one thinks of the ring structure of  $F$ ,  $K$  as a sort of “*arithmetic holomorphic structure*” [cf. [AbsTopIII], Remark 5.10.2, (ii)], then one may think of the  $[\mathcal{D}-]$ prime-strips that appear in the discussion of Example 4.3 as defining, via the arrows  $\phi_j^{\text{NF}}$  of Example 4.3, (iv),

“*arithmetic collections of local analytic sections*” of  $\text{Spec}(K) \rightarrow \text{Spec}(F)$ 

— cf. Fig. 4.1 below, where each “ $\cdot - \cdot - \dots - \cdot$ ” represents a  $[\mathcal{D}-]$ prime-strip. In fact, if, for the sake of brevity, we abbreviate the phrase “collection of local analytic” by the term “*local-analytic*”, then each of these sections may be thought of as yielding not only an “**arithmetic local-analytic global multiplicative subspace**”, but also an “**arithmetic local-analytic global canonical generator**” [i.e., up to multiplication by  $\pm 1$ , of the quotient of the module of  $l$ -torsion points of the elliptic curve in question by the “arithmetic local-analytic global multiplicative subspace”]. We refer to Remark 4.9.1, (i), below, for more on this point of view.

![Fig. 4.1 (picture of the figure from the PDF)](figures/IUTch-I/p101-fig-4.1.png)

Fig. 4.1: Prime-strips as “sections” of  $\text{Spec}(K) \rightarrow \text{Spec}(F)$ 

(ii) The way in which these “*arithmetic local-analytic sections*” constituted by the  $[\mathcal{D}-]$ prime-strips *fail to be [globally] “arithmetically holomorphic”* may be understood from several closely related points of view. The first point of view was already noted above in (i) — namely:

(a) these sections *fail* to extend to *ring homomorphisms*  $K \rightarrow F$ .

The second point of view involves the classical phenomenon of *decomposition of primes* in extensions of number fields. The decomposition of primes in extensions

<!-- page 102 -->
of number fields may be represented by a *tree*, as in Fig. 4.2, below. If one thinks of the tree in large parentheses of Fig. 4.2 as representing the decomposition of primes over a prime  $v$  of  $F$  in extensions of  $F$  [such as  $K!$ ], then the “arithmetic local-analytic sections” constituted by the  $\mathcal{D}$ -prime-strips may be thought of as

- (b) an isomorphism, or identification, between  $v$  [i.e., a prime of  $F$ ] and  $v'$  [i.e., a prime of  $K$ ] which [manifestly — cf., e.g., [NSW], Theorem 12.2.5] fails to extend to an *isomorphism between the respective prime decomposition trees* over  $v$  and  $v'$ .

If one thinks of the relation “ $\in$ ” between sets in axiomatic set theory as determining a “*tree*”, then

the point of view of (b) is *reminiscent* of the point of view of [IUTchIV], §3, where one is concerned with *constructing some sort of artificial solution to the “membership equation  $a \in a$ ”* [cf. the discussion of [IUTchIV], Remark 3.3.1, (i)].

The third point of view consists of the observation that although the “arithmetic local-analytic sections” constituted by the  $\mathcal{D}$ -prime-strips involve isomorphisms of the various *local absolute Galois groups*,

- (c) these isomorphisms of local absolute Galois groups fail to extend to a *section of global absolute Galois groups  $G_F \rightarrow G_K$*  [i.e., a section of the natural inclusion  $G_K \hookrightarrow G_F$ ].

Here, we note that in fact, by the *Neukirch-Uchida theorem* [cf. [NSW], Chapter XII, §2], one may think of (a) and (c) as *essentially equivalent*. Moreover, (b) is *closely related* to this equivalence, in the sense that the proof [cf., e.g., [NSW], Chapter XII, §2] of the Neukirch-Uchida theorem *depends in an essential fashion* on a careful analysis of the *prime decomposition trees* of the number fields involved.

$$\begin{pmatrix} \dots \\ \vee/ \quad \dots \quad \dots \\ v' \quad v'' \quad v''' \\ \setminus \quad | \quad / \\ \hline v \end{pmatrix} \supseteq \begin{pmatrix} \dots \\ \vee/ \\ v' \end{pmatrix}$$

![Fig. 4.2 (picture of the figure from the PDF)](figures/IUTch-I/p102-fig-4.2.png)

Fig. 4.2: Prime decomposition trees

(iii) In some sense, understanding more precisely the content of the failure of these “arithmetic local-analytic sections” constituted by the  $\mathcal{D}$ -prime-strips to be “arithmetically holomorphic” is a *central theme* of the theory of the present series of papers — a theme which is very much in line with the *spirit of classical complex Teichmüller theory*.

**Remark 4.3.2.** The *incompatibility* of the “arithmetic local-analytic sections” of Remark 4.3.1, (i), with *global prime distributions* and *global absolute Galois groups* [cf. the discussion of Remark 4.3.1, (ii)] is precisely the technical obstacle that

<!-- page 103 -->
will necessitate the application — in [IUTchIII] — of the *absolute p-adic mono-anabelian geometry* developed in [AbsTopIII], in the form of “*panalocalization along the various prime-strips*” [cf. [IUTchIII] for more details]. Indeed,

the mono-anabelian theory developed in [AbsTopIII] represents the *culmination* of earlier research of the author during the years 2000 to 2007 concerning **absolute p-adic anabelian geometry** — research that was motivated precisely by the goal of *developing a geometry* that would allow one to work with the “arithmetic local-analytic sections” constituted by the prime-strips, so as to overcome the principal technical obstruction to applying the Hodge-Arakelov theory of [HASurI], [HASurII] [cf. Remark 4.3.1, (i)].

Note that the “desired geometry” in question will also be subject to other requirements. For instance, in [IUTchIII] [cf. also [IUTchII], §4], we shall make essential use of the *global arithmetic — i.e., the ring structure and absolute Galois groups — of number fields*. As observed above in Remark 4.3.1, (ii), these global arithmetic structures are *not compatible* with the “arithmetic local-analytic sections” constituted by the prime-strips. In particular, this state of affairs imposes the further requirement that the “geometry” in question be *compatible with globalization*, i.e., that it give rise to the global arithmetic of the number fields in question in a fashion that is *independent of the various local geometries* that appear in the “arithmetic local-analytic sections” constituted by the prime-strips, but nevertheless admits *localization operations* to these various local geometries [cf. Fig. 4.3; the discussion of [IUTchII], Remark 4.11.2, (iii); [AbsTopIII], Remark 3.7.6, (iii), (v)].

![Fig. 4.3 (picture of the figure from the PDF)](figures/IUTch-I/p103-fig-4.3.png)

Fig. 4.3: Globalizability

Finally, in order for the “desired geometry” to be applicable to the theory developed in the present series of papers, it is necessary for it to be based on “*étale-like structures*”, so as to give rise to *canonical splittings*, as in the *étale-picture* discussed in Corollary 3.9, (i). Thus, in summary, the requirements that we wish to impose on the “desired geometry” are the following:

- (a) **local independence** of global structures,
- (b) **globalizability**, in a fashion that is **independent** of local structures,
- (c) the property of being based on **étale-like structures**.

Note, in particular, that properties (a), (b) at first glance *almost appear to contradict one another*. In particular, the simultaneous realization of (a), (b) is *highly*

<!-- page 104 -->
*nontrivial.* For instance, in the case of a function field of dimension one over a base field, the simultaneous realization of properties (a), (b) appears to require that one restrict oneself essentially to working with structures that *descend to the base field*! It is thus a *highly nontrivial consequence* of the theory of [AbsTopIII] that the *mono-anabelian geometry* of [AbsTopIII] does indeed satisfy all of these requirements (a), (b), (c) [cf. the discussion of [AbsTopIII], §I1].

### Remark 4.3.3.

(i) One important theme of [AbsTopIII] is the analogy between the **mono-anabelian theory** of [AbsTopIII] and the theory of *Frobenius-invariant indigenous bundles* of the sort that appear in  $p$ -adic Teichmüller theory [cf. [AbsTopIII], §I5]. In fact, [although this point of view is not mentioned in [AbsTopIII]] one may “*compose*” this analogy with the analogy between the  $p$ -adic and complex theories discussed in [ $p\text{Ord}$ ], Introduction; [ $p\text{Teich}$ ], Introduction, §0, and consider the analogy between the mono-anabelian theory of [AbsTopIII] and the **classical geometry of the upper half-plane  $\mathfrak{H}$** . In addition to being *more elementary* than the  $p$ -adic theory, this analogy with the classical geometry of the upper half-plane  $\mathfrak{H}$  also has the virtue that

since it revolves around the **canonical Kähler metric** — i.e., the **Poincaré metric** — on the upper half-plane, it renders more transparent the relationship between the theory of the present series of papers and *classical Arakelov theory* [which also revolves, to a substantial extent, around Kähler metrics at the archimedean primes].

(ii) The essential content of the mono-anabelian theory of [AbsTopIII] may be summarized by the diagram

$$\Pi \curvearrowright \bar{k}^{\times} \xrightarrow{\log} \bar{k} \curvearrowright \Pi \quad (*)$$

— where  $k$  is a finite extension of  $\mathbb{Q}_p$ ;  $\bar{k}$  is an algebraic closure of  $k$ ;  $\Pi$  is the arithmetic fundamental group of a hyperbolic orbicurve over  $k$ ;  $\log$  is the  $p$ -adic logarithm [cf. [AbsTopIII], §I1]. On the other hand, if  $(\mathcal{E}, \nabla_{\mathcal{E}})$  denotes the “*tautological indigenous bundle*” on  $\mathfrak{H}$  [i.e., the first de Rham cohomology of the tautological elliptic curve over  $\mathfrak{H}$ ], then one has a natural *Hodge filtration*  $0 \rightarrow \omega \rightarrow \mathcal{E} \rightarrow \tau \rightarrow 0$  [where  $\omega, \tau \stackrel{\text{def}}{=} \omega^{-1}$  are holomorphic line bundles on  $\mathfrak{H}$ ], together with a natural *complex conjugation operation*  $\iota_{\mathcal{E}} : \mathcal{E} \rightarrow \mathcal{E}$ . The composite

$$\omega \hookrightarrow \mathcal{E} \xrightarrow{\iota_{\mathcal{E}}} \mathcal{E} \twoheadrightarrow \tau$$

then determines an *Hermitian metric*  $|-|_{\omega}$  on  $\omega$ . For any trivializing section  $f$  of  $\omega$ , the  $(1, 1)$ -form

$$\kappa_{\mathfrak{H}} \stackrel{\text{def}}{=} \frac{1}{2\pi i} \partial \bar{\partial} \log(|f|_{\omega}^2)$$

is the **canonical Kähler metric** [i.e., Poincaré metric] on  $\mathfrak{H}$ . Then one can already identify various *formal similarities* between  $\kappa_{\mathfrak{H}}$  and the diagram (\*) reviewed above: Indeed, at a purely formal [but by no means coincidental!] level, the “log” that

<!-- page 105 -->
appears in the definition of  $\kappa_{\mathfrak{H}}$  is reminiscent of the “log-Frobenius operation” **log**. At a less formal level, the “Galois group”  $\Pi$  is reminiscent — cf. the point of view that “*Galois groups are arithmetic tangent bundles*”, a point of view that underlies the theory of the *arithmetic Kodaira-Spencer morphism* discussed in [HASurI]! — of  $\partial$ . If one thinks of *complex conjugation* as a sort of “*archimedean Frobenius*” [cf. [pTeich], Introduction, §0], then  $\bar{\partial}$  is reminiscent of the “Galois group”  $\Pi$  operating on the *opposite side* [cf.  $\iota_{\mathcal{E}}$ ] of the log-Frobenius operation **log**. The Hodge filtration of  $\mathcal{E}$  corresponds to the *ring structures* of the copies of  $\bar{k}$  on either side of **log** [cf. the discussion of [AbsTopIII], Remark 3.7.2]. Finally, perhaps most importantly from the point of view of the theory of the present series of papers:

the fact that *log-shells* play the role in the theory of [AbsTopIII] of “*canonical rigid integral structures*” [cf. [AbsTopIII], §I1] — i.e., “*canonical standard units of volume*” — is reminiscent of the fact that the Kähler metric  $\kappa_{\mathfrak{H}}$  also plays the role of *determining a canonical notion of volume* on  $\mathfrak{H}$ .

(iii) From the point of view of the analogy discussed in (ii), property (a) of Remark 4.3.2 may be thought of as corresponding to the **local representability** *via the [positive] (1, 1)-form  $\kappa_{\mathfrak{H}}$*  — on, say, a compact quotient  $S$  of  $\mathfrak{H}$  — of the [positive] **global degree** of [the result of descending to  $S$ ] the line bundle  $\omega$ ; property (b) of Remark 4.3.2 may be thought of as corresponding to the fact that this (1, 1)-form  $\kappa_{\mathfrak{H}}$  that gives rise to a local representation on  $S$  of the notion of a positive global degree not only exists locally on  $S$ , but also admits a **canonical global extension** to the entire Riemann surface  $S$  which may be related to the **algebraic theory** [i.e., of algebraic rational functions on  $S$ ].

(iv) The analogy discussed in (ii) may be summarized as follows:

| <i>mono-anabelian theory</i>                                                   | <i>geometry of the upper-half plane <math>\mathfrak{H}</math></i>                     |
|--------------------------------------------------------------------------------|---------------------------------------------------------------------------------------|
| the Galois group $\Pi$                                                         | the differential operator $\partial$                                                  |
| the Galois group $\Pi$<br>on the opposite side of <b>log</b>                   | the differential operator<br>$\bar{\partial}$                                         |
| the ring structures of the copies<br>of $\bar{k}$ on either side of <b>log</b> | the Hodge filtration of $\mathcal{E}$ ,<br>$\iota_{\mathcal{E}},   -  _{\mathcal{E}}$ |
| log-shells as<br><i>canonical units of volume</i>                              | the <i>canonical Kähler volume</i><br>$\kappa_{\mathfrak{H}}$                         |

**Example 4.4. Model Base- $\Theta$ -Bridges.** In the following, we construct the “*models*” for the notion of a “base- $\Theta$ -bridge” [cf. Definition 4.6, (ii), below]. We continue to use the notation of Example 4.3.

(i) Let  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . Recall that there is a *natural bijection* between the set

$$|\mathbb{F}_l| \stackrel{\text{def}}{=} \mathbb{F}_l/\{\pm 1\} = 0 \bigcup \mathbb{F}_l^*$$

<!-- page 106 -->
[i.e., the set of  $\{\pm 1\}$ -orbits of  $\mathbb{F}_l$ ] and the set of *cusps* of the hyperbolic orbicurve  $\underline{C}_v$  [cf. [EtTh], Corollary 2.9]. Thus, [by considering fibers over  $\underline{C}_v$ ] we obtain *labels*  $\in |\mathbb{F}_l|$  of various collections of cusps of  $\underline{X}_v, \underline{X}_{\underline{v}}$ . Write

$$\mu_- \in \underline{X}_v(K_{\underline{v}})$$

for the *unique torsion point of order 2* whose closure in any stable model of  $\underline{X}_v$  over  $\mathcal{O}_{K_{\underline{v}}}$  intersects the same irreducible component of the special fiber of the stable model as the [unique] cusp labeled  $0 \in |\mathbb{F}_l|$ . Now observe that it makes sense to speak of the points  $\in \underline{X}_v(K_{\underline{v}})$  obtained as  $\mu_-$ -translates of the cusps, relative to the group scheme structure of the elliptic curve determined by  $\underline{X}_v$  [i.e., whose origin is given by the cusp labeled  $0 \in |\mathbb{F}_l|$ .]. We shall refer to these  $\mu_-$ -translates of the cusps with labels  $\in |\mathbb{F}_l|$  as the **evaluation points** of  $\underline{X}_v$ . Note that the **value** of the **theta function** “ $\underline{\Theta}_{\underline{v}}$ ” of Example 3.2, (ii), at a point lying over an evaluation point arising from a cusp with label  $j \in |\mathbb{F}_l|$  is contained in the  $\mu_{2l}$ -orbit of

$$\{ \underline{q}_{\underline{v}}^{\underline{j}^2} \} \underline{j} \equiv j$$

[cf. Example 3.2, (iv); [EtTh], Proposition 1.4, (ii)] — where  $\underline{j}$  ranges over the elements of  $\mathbb{Z}$  that map to  $j \in |\mathbb{F}_l|$ . In particular, it follows immediately from the *definition* of the covering  $\underline{X}_v \rightarrow \underline{X}_{\underline{v}}$  [i.e., by considering  $l$ -th roots of the theta function! — cf. [EtTh], Definition 2.5, (i)] that the points of  $\underline{X}_{\underline{v}}$  that lie over evaluation points of  $\underline{X}_v$  are *all defined over*  $K_{\underline{v}}$ . We shall refer to the points  $\in \underline{X}_{\underline{v}}(K_{\underline{v}})$  that lie over the evaluation points of  $\underline{X}_{\underline{v}}$  as the *evaluation points* of  $\underline{X}_{\underline{v}}$  and to the various sections

$$G_{\underline{v}} \rightarrow \Pi_{\underline{v}} = \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}}$$

of the natural surjection  $\Pi_{\underline{v}} \twoheadrightarrow G_{\underline{v}}$  that arise from the evaluation points as the **evaluation sections** of  $\Pi_{\underline{v}} \twoheadrightarrow G_{\underline{v}}$ . Thus, each evaluation section has an associated **label**  $\in |\mathbb{F}_l|$ . Note that there is a *group-theoretic algorithm* for constructing the evaluation sections from [isomorphs of] the *topological group*  $\Pi_{\underline{v}}$ . Indeed, this follows immediately from [the proofs of] [EtTh], Corollary 2.9 [concerning the *group-theoreticity of the labels*]; [EtTh], Proposition 2.4 [concerning the *group-theoreticity of*  $\Pi_{\underline{C}_{\underline{v}}}, \Pi_{\underline{X}_{\underline{v}}}$ ]; [SemiAnbd], Corollary 3.11 [concerning the dual semi-graphs of the special fibers of stable models], applied to  $\Delta_{\underline{X}_{\underline{v}}}^{\text{tp}} \subseteq \Pi_{\underline{X}_{\underline{v}}}^{\text{tp}} = \Pi_{\underline{v}}$ ; [SemiAnbd], Theorem 6.8, (iii) [concerning the *group-theoreticity of the decomposition groups of*  $\mu_-$ -translates of the cusps].

(ii) We continue to suppose that  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . Let

$$\mathfrak{D}_> = \{\mathcal{D}_{>, \underline{w}}\}_{\underline{w} \in \underline{\mathbb{V}}}$$

be a *copy* of the “*tautological  $\mathcal{D}$ -prime-strip*”  $\{\mathcal{D}_{\underline{w}}\}_{\underline{w} \in \underline{\mathbb{V}}}$ . For each  $j \in \mathbb{F}_l^*$ , write

$$\phi_{\underline{v}_j}^{\Theta} : \mathcal{D}_{\underline{v}_j} \rightarrow \mathcal{D}_{>, \underline{v}}$$

<!-- page 107 -->
for the *poly-morphism* given by the collection of morphisms [cf. §0] obtained by composing with arbitrary *isomorphisms*  $\mathcal{D}_{\underline{v}_j} \xrightarrow{\sim} \mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0$ ,  $\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0 \xrightarrow{\sim} \mathcal{D}_{>, \underline{v}}$  the various morphisms  $\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0 \rightarrow \mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0$  that arise [i.e., via composition with the natural surjection  $\Pi_{\underline{v}} \twoheadrightarrow G_{\underline{v}}$ ] from the *evaluation sections labeled  $j$* . Now if  $\mathcal{C}$  is any isomorph of  $\mathcal{B}^{\text{temp}}(\Pi_{\underline{v}})^0$ , then let us write

$$\pi_1^{\text{geo}}(\mathcal{C}) \subseteq \pi_1(\mathcal{C})$$

for the subgroup corresponding to  $\Delta_{\underline{v}_j}^{\text{tp}} \subseteq \Pi_{\underline{v}_j}^{\text{tp}} = \Pi_{\underline{v}_j}$ , a subgroup which we recall may be *reconstructed group-theoretically* [cf., e.g., [AbsTopI], Theorem 2.6, (v); [AbsTopI], Proposition 4.10, (i)]. Then we observe that for each constituent morphism  $\mathcal{D}_{\underline{v}_j} \rightarrow \mathcal{D}_{>, \underline{v}}$  of the poly-morphism  $\phi_{\underline{v}_j}^{\Theta}$ , the induced homomorphism  $\pi_1(\mathcal{D}_{\underline{v}_j}) \rightarrow \pi_1(\mathcal{D}_{>, \underline{v}})$  [well-defined, up to composition with an inner automorphism] is *compatible with the respective outer actions* [of the domain and codomain of this homomorphism] on  $\pi_1^{\text{geo}}(\mathcal{D}_{\underline{v}_j})$ ,  $\pi_1^{\text{geo}}(\mathcal{D}_{>, \underline{v}})$  for some [not necessarily unique, but determined up to *finite ambiguity* — cf. [SemiAnbd], Theorem 6.4!] outer isomorphism  $\pi_1^{\text{geo}}(\mathcal{D}_{\underline{v}_j}) \xrightarrow{\sim} \pi_1^{\text{geo}}(\mathcal{D}_{>, \underline{v}})$ . We shall refer to this fact by saying that “ $\phi_{\underline{v}_j}^{\Theta}$  is *compatible with the outer actions on the respective geometric [tempered] fundamental groups*”.

(iii) Let  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ . For each  $j \in \mathbb{F}_l^*$ , write

$$\phi_{\underline{v}_j}^{\Theta} : \mathcal{D}_{\underline{v}_j} \xrightarrow{\sim} \mathcal{D}_{>, \underline{v}}$$

for the *full poly-isomorphism* [cf. §0].

(iv) For each  $j \in \mathbb{F}_l^*$ , write

$$\phi_j^{\Theta} : \mathcal{D}_j \rightarrow \mathcal{D}_>$$

for the *poly-morphism* determined by the collection  $\{\phi_{\underline{v}_j}^{\Theta} : \mathcal{D}_{\underline{v}_j} \rightarrow \mathcal{D}_{>, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$  and

$$\phi_*^{\Theta} : \mathcal{D}_* \rightarrow \mathcal{D}_>$$

for the *poly-morphism*  $\{\phi_j^{\Theta}\}_{j \in \mathbb{F}_l^*}$ . Thus, whereas the capsule  $\mathcal{D}_*$  admits a *natural permutation poly-action by*  $\mathbb{F}_l^*$ , the “labels” — i.e., in effect, elements of  $\text{LabCusp}(\mathcal{D}_>)$  [cf. Proposition 4.2] — determined by the various collections of *evaluation sections* corresponding to a given  $j \in \mathbb{F}_l^*$  are *held fixed by arbitrary automorphisms of*  $\mathcal{D}_>$  [cf. Proposition 4.2].

**Example 4.5. Transport of Label Classes of Cusps via Model Base-Bridges.** We continue to use the notation of Examples 4.3, 4.4.

(i) Let  $j \in \mathbb{F}_l^*$ ,  $\underline{v} \in \underline{\mathbb{V}}$ . Recall from Example 4.3, (iv), that the data of the arrow  $\phi_j^{\text{NF}} : \mathcal{D}_j \rightarrow \mathcal{D}^{\odot}$  at  $\underline{v}$  consists of an arrow  $\phi_{\underline{v}_j}^{\text{NF}} : \mathcal{D}_{\underline{v}_j} \rightarrow \mathcal{D}^{\odot}$ . If  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , then  $\phi_{\underline{v}_j}^{\text{NF}}$  induces various outer homomorphisms  $\pi_1(\mathcal{D}_{\underline{v}_j}) \rightarrow \pi_1(\mathcal{D}^{\odot})$ ; thus,

<!-- page 108 -->
by considering *cuspidal inertia groups* of  $\pi_1(\mathcal{D}^\circledast)$  whose unique index  $l$  subgroup is *contained in the image* of this homomorphism [cf. Corollary 2.5 when  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ; the discussion of Remark 4.5.1 below],

we conclude that these homomorphisms induce a *natural isomorphism* of  $\mathbb{F}_l^*$ -torsors  $\text{LabCusp}(\mathcal{D}^\circledast) \xrightarrow{\sim} \text{LabCusp}(\mathcal{D}_{\underline{v}_j})$ . In a similar vein, if  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , then it follows from Definition 4.1, (v), that  $\phi_{\underline{v}_j}^{\text{NF}}$  consists of certain morphisms of Aut-holomorphic orbispaces which induce various outer homomorphisms  $\pi_1(\mathcal{D}_{\underline{v}_j}) \rightarrow \pi_1(\mathcal{D}^\circledast)$  from the [discrete] topological fundamental group  $\pi_1(\mathcal{D}_{\underline{v}_j})$  to the profinite group  $\pi_1(\mathcal{D}^\circledast)$ ; thus,

by considering the *closures in*  $\pi_1(\mathcal{D}^\circledast)$  *of the images of cuspidal inertia groups* of  $\pi_1(\mathcal{D}_{\underline{v}_j})$  [cf. the discussion of Remark 4.5.1 below],

we conclude that these homomorphisms induce a *natural isomorphism* of  $\mathbb{F}_l^*$ -torsors  $\text{LabCusp}(\mathcal{D}^\circledast) \xrightarrow{\sim} \text{LabCusp}(\mathcal{D}_{\underline{v}_j})$ . Now let us observe that it follows immediately from the definitions that, as one allows  $\underline{v}$  to *vary*, these isomorphisms of  $\mathbb{F}_l^*$ -torsors  $\text{LabCusp}(\mathcal{D}^\circledast) \xrightarrow{\sim} \text{LabCusp}(\mathcal{D}_{\underline{v}_j})$  are compatible with the natural bijections in the first display of Proposition 4.2, hence determine an isomorphism of  $\mathbb{F}_l^*$ -torsors  $\text{LabCusp}(\mathcal{D}^\circledast) \xrightarrow{\sim} \text{LabCusp}(\mathfrak{D}_j)$ . Next, let us note that the data of the arrow  $\phi_j^\Theta : \mathfrak{D}_j \rightarrow \mathfrak{D}_>$  at the various  $\underline{v} \in \underline{\mathbb{V}}$  determines an isomorphism of  $\mathbb{F}_l^*$ -torsors  $\text{LabCusp}(\mathfrak{D}_j) \xrightarrow{\sim} \text{LabCusp}(\mathfrak{D}_>)$  [which may be *composed* with the previous isomorphism of  $\mathbb{F}_l^*$ -torsors  $\text{LabCusp}(\mathcal{D}^\circledast) \xrightarrow{\sim} \text{LabCusp}(\mathfrak{D}_j)$ ]. Indeed, this is immediate from the definitions when  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ ; when  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , it follows immediately from the discussion of Example 4.4, (ii).

(ii) The discussion of (i) may be summarized as follows:

for each  $j \in \mathbb{F}_l^*$ , *restriction* at the various  $\underline{v} \in \underline{\mathbb{V}}$  via  $\phi_j^{\text{NF}}$ ,  $\phi_j^\Theta$  determines an *isomorphism* of  $\mathbb{F}_l^*$ -torsors

$$\phi_j^{\text{LC}} : \text{LabCusp}(\mathcal{D}^\circledast) \xrightarrow{\sim} \text{LabCusp}(\mathfrak{D}_>)$$

such that  $\phi_j^{\text{LC}}$  is obtained from  $\phi_1^{\text{LC}}$  by composing with the action by  $j \in \mathbb{F}_l^*$ .

Write  $[\underline{e}] \in \text{LabCusp}(\mathcal{D}^\circledast)$  for the element determined by  $\underline{e}$ . Then we observe that

$$\phi_j^{\text{LC}}([\underline{e}]) \mapsto j; \quad \phi_1^{\text{LC}}(j \cdot [\underline{e}]) \mapsto j$$

via the *natural bijection*  $\text{LabCusp}(\mathfrak{D}_>) \xrightarrow{\sim} \mathbb{F}_l^*$  of Proposition 4.2. In particular, the element  $[\underline{e}] \in \text{LabCusp}(\mathcal{D}^\circledast)$  may be *characterized* as the *unique element*  $\eta \in \text{LabCusp}(\mathcal{D}^\circledast)$  such that *evaluation* at  $\eta$  yields the assignment  $\phi_j^{\text{LC}} \mapsto j$ .

#### **Remark 4.5.1.**

(i) Let  $G$  be a group. If  $H \subseteq G$  is a subgroup,  $g \in G$ , then we shall write  $H^g \stackrel{\text{def}}{=} g \cdot H \cdot g^{-1}$ . Let  $J \subseteq H \subseteq G$  be subgroups. Suppose further that each of the

<!-- page 109 -->
subgroups  $J, H$  of  $G$  is *only known up to conjugacy in  $G$* . Put another way, we suppose that we are in a situation in which there are **independent  $G$ -conjugacy indeterminacies** in the specification of the subgroups  $J$  and  $H$ . Thus, for instance, there is *no natural way* to distinguish the given inclusion  $\iota : J \hookrightarrow H$  from its  $\gamma$ -conjugate  $\iota^\gamma : J^\gamma \hookrightarrow H^\gamma$ , for  $\gamma \in G$ . Moreover, it may happen to be the case that for some  $g \in G$ , not only  $J$ , but also  $J^g \subseteq H$  [or, equivalently  $J \subseteq H^{g^{-1}}$ ]. Here, the subgroups  $J, J^g$  of  $H$  are *not necessarily conjugate in  $H$* ; indeed, the abstract pairs of a group and a subgroup given by  $(H, J)$  and  $(H, J^g)$  *need not be isomorphic* [i.e., it is not even necessarily the case that there exists an automorphism of  $H$  that maps  $J$  onto  $J^g$ ]. In particular, the existence of the independent  $G$ -conjugacy indeterminacies in the specification of  $J$  and  $H$  means that *one cannot specify the inclusion  $\iota : J \hookrightarrow H$  independently of the inclusion  $\zeta : J \hookrightarrow H^{g^{-1}}$*  [i.e., arising from  $J^g \subseteq H$ ]. One way to express this state of affairs is as follows. Write “  $\xrightarrow{\text{out}}$  ” for the outer homomorphism determined by an injective homomorphism between groups. Then the collection of **factorizations**  $J \xrightarrow{\text{out}} H \xrightarrow{\text{out}} G$  of the natural “outer” inclusion  $J \xrightarrow{\text{out}} G$  through some  $G$ -conjugate of  $H$  — i.e., put another way,

the collection of **outer homomorphisms**

$$J \xrightarrow{\text{out}} H$$

that are **compatible** with the “**structure morphisms**”  $J \xrightarrow{\text{out}} G$ ,  $H \xrightarrow{\text{out}} G$  determined by the natural inclusions

— is **well-defined**, in a fashion that is *compatible with independent  $G$ -conjugacy indeterminacies in the specification of  $J$  and  $H$* . That is to say, this collection of outer homomorphisms amounts to the collection of inclusions  $J^{g_1} \hookrightarrow H^{g_2}$ , for  $g_1, g_2 \in G$ . By contrast, to specify the inclusion  $\iota : J \hookrightarrow H$  [together with, say, its  $G$ -conjugates  $\{\iota^\gamma\}_{\gamma \in G}$ ] *independently* of the inclusion  $\zeta : J \hookrightarrow H^{g^{-1}}$  [and its  $G$ -conjugates  $\{\zeta^\gamma\}_{\gamma \in G}$ ] amounts to the imposition of a **partial synchronization** — *i.e., a **partial deactivation** — of the [a priori!] independent  $G$ -conjugacy indeterminacies in the specification of  $J$  and  $H$* . Moreover, such a “partial deactivation” can only be effected at the cost of introducing certain **arbitrary choices** into the construction under consideration.

(ii) Relative to the *factorizations* considered in (i), we make the following observation. Given a  $G$ -conjugate  $H^*$  of  $H$  and a subgroup  $I \subseteq H^*$ , the condition on  $I$  that

$$(* \subseteq) I \text{ be a } G\text{-conjugate of } J$$

is a condition that is *independent* of the datum  $H^*$ , while the condition on  $I$  that

$$(* \cong) I \text{ be a } G\text{-conjugate of } J \text{ such that } (H^*, I) \cong (H, J)$$

[where the “ $\cong$ ” denotes an isomorphism of pairs consisting of a group and a subgroup — cf. the discussion of (i)] is a condition that *depends*, in an essential fashion, on the datum  $H^*$ . Here,  $(* \subseteq)$  is precisely the condition that one must impose when one considers *arbitrary factorizations* as in (i), while  $(* \cong)$  is the condition that one must impose when one wishes to restrict one’s attention to factorizations whose

<!-- page 110 -->
first arrow gives rise to a pair isomorphic to the pair determined by  $\iota$ . That is to say, the *dependence* of  $(*^{\cong})$  on the datum  $H^*$  may be regarded as an explicit formulation of the necessity for the “*imposition of a partial synchronization*” as discussed in (i), while the corresponding *independence*, exhibited by  $(*^{\leq})$ , of the datum  $H^*$  may be regarded as an explicit formulation of the *lack* of such a necessity when one considers arbitrary factorizations as in (i). Finally, we note that by reversing the direction of the inclusion “ $\subseteq$ ”, one may consider a subgroup  $I \subseteq G$  that *contains* a given  $G$ -conjugate  $J^*$  of  $J$ , i.e.,  $I \supseteq J^*$ ; then analogous observations may be made concerning the condition  $(*^{\leq})$  on  $I$  that  $I$  be a  $G$ -conjugate of  $H$ .

(iii) The abstract situation described in (i) occurs in the discussion of Example 4.5, (i), at  $\underline{v} \in \mathbb{V}^{\text{bad}}$ . That is to say, the group “ $G$ ” (respectively, “ $H$ ”; “ $J$ ”) of (i) corresponds to the group  $\pi_1(\mathcal{D}^{\circ})$  (respectively, the image of  $\pi_1(\mathcal{D}_{\underline{v}_j})$  in  $\pi_1(\mathcal{D}^{\circ})$ ; the unique index  $l$  open subgroup of a cuspidal inertia group of  $\pi_1(\mathcal{D}^{\circ})$ ) of Example 4.5, (i). Here, we recall that the homomorphism  $\pi_1(\mathcal{D}_{\underline{v}_j}) \rightarrow \pi_1(\mathcal{D}^{\circ})$  is only known up to composition with an inner automorphism — i.e., up to  $\pi_1(\mathcal{D}^{\circ})$ -conjugacy; a cuspidal inertia group of  $\pi_1(\mathcal{D}^{\circ})$  is also only determined by an element  $\in \text{LabCusp}(\mathcal{D}^{\circ})$  up to  $\pi_1(\mathcal{D}^{\circ})$ -conjugacy. Moreover, it is immediate from the construction of the “*model  $\mathcal{D}$ -NF-bridges*” of Example 4.3 [cf. also Definition 4.6, (i), below] that *there is no natural way to synchronize these indeterminacies*. Indeed, from the point of view of the discussion of Remark 4.3.1, (ii), by considering the actions of the absolute Galois groups of the local and global base fields involved on the cuspidal inertia groups that appear, one sees that such a synchronization would amount, roughly speaking, to a *Galois-equivariant splitting* [i.e., relative to the global absolute Galois groups that appear] of the “*prime decomposition trees*” of Remark 4.3.1, (ii) — which is absurd [cf. [IUTchII], Remark 2.5.2, (iii), for a more detailed discussion of this sort of phenomenon]. This phenomenon of the “non-synchronizability” of indeterminacies arising from local and global absolute Galois groups is reminiscent of the discussion of [EtTh], Remark 2.16.2. On the other hand, by Corollary 2.5, one concludes in the present situation the *highly nontrivial* fact that

a **factorization** “ $J \hookrightarrow H \hookrightarrow G$ ” is **uniquely determined** by the composite  $J \hookrightarrow G$ , i.e., by the  $G$ -conjugate of  $J$  that one starts with, **without** resorting to any *a priori* “**synchronization of indeterminacies**”.

(iv) A similar situation to the situation of (iii) occurs in the discussion of Example 4.5, (i), at  $\underline{v} \in \mathbb{V}^{\text{arc}}$ . That is to say, in this case, the group “ $G$ ” (respectively, “ $H$ ”; “ $J$ ”) of (i) corresponds to the group  $\pi_1(\mathcal{D}^{\circ})$  (respectively, the image of  $\pi_1(\mathcal{D}_{\underline{v}_j})$  in  $\pi_1(\mathcal{D}^{\circ})$ ; a cuspidal inertia group of  $\pi_1(\mathcal{D}_{\underline{v}_j})$ ) of Example 4.5, (i). In this case, although it does not hold that a *factorization* “ $J \hookrightarrow H \hookrightarrow G$ ” is *uniquely determined* by the composite  $J \hookrightarrow G$ , i.e., by the  $G$ -conjugate of  $J$  that one starts with [cf. Remark 2.6.1], it does nevertheless hold, by Corollary 2.8, that the  $H$ -conjugacy class of the image of  $J$  via the arrow  $J \hookrightarrow H$  that occurs in such a factorization is *uniquely determined*.

(v) The property observed at  $\underline{v} \in \mathbb{V}^{\text{arc}}$  in (iv) is somewhat *weaker* than the *rather strong* property observed at  $\underline{v} \in \mathbb{V}^{\text{bad}}$  in (iii). In the present series of papers, however, we shall only be concerned with such subtle factorization properties at  $\underline{v} \in \mathbb{V}^{\text{bad}}$ , where we wish to develop, in [IUTchII], the theory of “*Hodge*

<!-- page 111 -->
*Arakelov-theoretic evaluation*” by restricting certain cohomology classes via an arrow “ $J \hookrightarrow H$ ” appearing in a *factorization* “ $J \hookrightarrow H \hookrightarrow G$ ” of the sort discussed in (i). In fact, in the context of the theory of Hodge-Arakelov-theoretic evaluation that will be developed in [IUTchII], a slightly modified version of the phenomenon discussed in (iii) — which involves the “*additive*” version to be developed in §6 of the “multiplicative” theory developed in the present §4 — will be of central importance.

### Definition 4.6.

(i) We define a *base-NF-bridge*, or  $\mathcal{D}$ -NF-bridge, [relative to the given initial  $\Theta$ -data] to be a poly-morphism

$${}^\dagger \mathfrak{D}_J \xrightarrow{{}^\dagger \phi_*^{\text{NF}}} {}^\dagger \mathcal{D}^\odot$$

— where  ${}^\dagger \mathcal{D}^\odot$  is a *category equivalent to*  $\mathcal{D}^\odot$ ;  ${}^\dagger \mathfrak{D}_J = \{{}^\dagger \mathfrak{D}_j\}_{j \in J}$  is a *capsule of  $\mathcal{D}$ -prime-strips*, indexed by a finite index set  $J$  — such that there exist isomorphisms  $\mathcal{D}^\odot \xrightarrow{\sim} {}^\dagger \mathcal{D}^\odot$ ,  $\mathfrak{D}_* \xrightarrow{\sim} {}^\dagger \mathfrak{D}_J$ , conjugation by which maps  $\phi_*^{\text{NF}} \mapsto {}^\dagger \phi_*^{\text{NF}}$ . We define a(n) [*iso/morphism of  $\mathcal{D}$ -NF-bridges*

$$({}^\dagger \mathfrak{D}_J \xrightarrow{{}^\dagger \phi_*^{\text{NF}}} {}^\dagger \mathcal{D}^\odot) \rightarrow ({}^\dagger \mathfrak{D}_{J'} \xrightarrow{{}^\dagger \phi_*^{\text{NF}}} {}^\dagger \mathcal{D}^\odot)$$

to be a pair of poly-morphisms

$${}^\dagger \mathfrak{D}_J \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{J'}; \quad {}^\dagger \mathcal{D}^\odot \xrightarrow{\sim} {}^\dagger \mathcal{D}^\odot$$

— where  ${}^\dagger \mathfrak{D}_J \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{J'}$  is a *capsule-full poly-isomorphism* [cf. §0];  ${}^\dagger \mathcal{D}^\odot \rightarrow {}^\dagger \mathcal{D}^\odot$  is a poly-morphism which is an  $\text{Aut}_\epsilon({}^\dagger \mathcal{D}^\odot)$ - [or, equivalently,  $\text{Aut}_\epsilon({}^\dagger \mathcal{D}^\odot)$ -] *orbit* [cf. the discussion of Example 4.3, (i)] of isomorphisms — which are *compatible* with  ${}^\dagger \phi_*^{\text{NF}}$ ,  ${}^\dagger \phi_*^{\text{NF}}$ . There is an evident notion of composition of morphisms of  $\mathcal{D}$ -NF-bridges.

(ii) We define a *base- $\Theta$ -bridge*, or  $\mathcal{D}$ - $\Theta$ -bridge, [relative to the given initial  $\Theta$ -data] to be a poly-morphism

$${}^\dagger \mathfrak{D}_J \xrightarrow{{}^\dagger \phi_*^\odot} {}^\dagger \mathfrak{D}_>$$

— where  ${}^\dagger \mathfrak{D}_>$  is a  $\mathcal{D}$ -prime-strip;  ${}^\dagger \mathfrak{D}_J = \{{}^\dagger \mathfrak{D}_j\}_{j \in J}$  is a *capsule of  $\mathcal{D}$ -prime-strips*, indexed by a finite index set  $J$  — such that there exist isomorphisms  $\mathfrak{D}_> \xrightarrow{\sim} {}^\dagger \mathfrak{D}_>$ ,  $\mathfrak{D}_* \xrightarrow{\sim} {}^\dagger \mathfrak{D}_J$ , conjugation by which maps  $\phi_*^\odot \mapsto {}^\dagger \phi_*^\odot$ . We define a(n) [*iso/morphism of  $\mathcal{D}$ - $\Theta$ -bridges*

$$({}^\dagger \mathfrak{D}_J \xrightarrow{{}^\dagger \phi_*^\odot} {}^\dagger \mathfrak{D}_>) \rightarrow ({}^\dagger \mathfrak{D}_{J'} \xrightarrow{{}^\dagger \phi_*^\odot} {}^\dagger \mathfrak{D}_>)$$

to be a pair of poly-morphisms

$${}^\dagger \mathfrak{D}_J \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{J'}; \quad {}^\dagger \mathfrak{D}_> \xrightarrow{\sim} {}^\dagger \mathfrak{D}_>$$

— where  ${}^\dagger \mathfrak{D}_J \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{J'}$  is a *capsule-full poly-isomorphism*;  ${}^\dagger \mathfrak{D}_> \xrightarrow{\sim} {}^\dagger \mathfrak{D}_>$  is the *full poly-isomorphism* — which are *compatible* with  ${}^\dagger \phi_*^\odot$ ,  ${}^\dagger \phi_*^\odot$ . There is an evident notion of composition of morphisms of  $\mathcal{D}$ - $\Theta$ -bridges.

<!-- page 112 -->
(iii) We define a *base- $\Theta$ NF-Hodge theater*, or  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theater}$ , [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}} = ({}^\dagger\mathcal{D}^\odot \xleftarrow{{}^\dagger\phi_*^{\text{NF}}} {}^\dagger\mathfrak{D}_J \xrightarrow{{}^\dagger\phi_*^\odot} {}^\dagger\mathfrak{D}_>)$$

— where  ${}^\dagger\phi_*^{\text{NF}}$  is a  $\mathcal{D}\text{-NF}\text{-bridge}$ ;  ${}^\dagger\phi_*^\odot$  is a  $\mathcal{D}\text{-}\Theta\text{-bridge}$  — such that there exist isomorphisms

$$\mathcal{D}^\odot \xrightarrow{\sim} {}^\dagger\mathcal{D}^\odot; \quad \mathfrak{D}_* \xrightarrow{\sim} {}^\dagger\mathfrak{D}_J; \quad \mathfrak{D}_> \xrightarrow{\sim} {}^\dagger\mathfrak{D}_>$$

conjugation by which maps  $\phi_*^{\text{NF}} \mapsto {}^\dagger\phi_*^{\text{NF}}$ ,  $\phi_*^\odot \mapsto {}^\dagger\phi_*^\odot$ . A(n) *[iso]morphism of  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theaters}$*  is defined to be a pair of morphisms between the respective associated  $\mathcal{D}\text{-NF}\text{-}$  and  $\mathcal{D}\text{-}\Theta\text{-bridges}$  that are *compatible* with one another in the sense that they induce the *same bijection* between the index sets of the respective capsules of  $\mathcal{D}\text{-prime}\text{-strips}$ . There is an evident notion of composition of morphisms of  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theaters}$ .

**Proposition 4.7.** (Transport of Label Classes of Cusps via Base-Bridges) *Let*

$${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}} = ({}^\dagger\mathcal{D}^\odot \xleftarrow{{}^\dagger\phi_*^{\text{NF}}} {}^\dagger\mathfrak{D}_J \xrightarrow{{}^\dagger\phi_*^\odot} {}^\dagger\mathfrak{D}_>)$$

be a  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theater}$  [relative to the given initial  $\Theta$ -data]. Then:

(i) The structure at the various  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  of the  $\mathcal{D}\text{-}\Theta\text{-bridge} {}^\dagger\phi_*^\odot$  [i.e., involving evaluation sections — cf. Example 4.4, (i), (ii); Definition 4.6, (ii)] determines a bijection

$${}^\dagger\chi : \pi_0({}^\dagger\mathfrak{D}_J) = J \xrightarrow{\sim} \mathbb{F}_l^*$$

— i.e., determines labels  $\in \mathbb{F}_l^*$  for the constituent  $\mathcal{D}\text{-prime}\text{-strips}$  of the capsule  ${}^\dagger\mathfrak{D}_J$ .

(ii) For each  $j \in J$ , restriction at the various  $\underline{v} \in \underline{\mathbb{V}}$  [cf. Example 4.5] via the portion of  ${}^\dagger\phi_*^{\text{NF}}$ ,  ${}^\dagger\phi_*^\odot$  indexed by  $j$  determines an isomorphism of  $\mathbb{F}_l^*\text{-torsors}$ 

$${}^\dagger\phi_j^{\text{LC}} : \text{LabCusp}({}^\dagger\mathcal{D}^\odot) \xrightarrow{\sim} \text{LabCusp}({}^\dagger\mathfrak{D}_>)$$

such that  ${}^\dagger\phi_j^{\text{LC}}$  is obtained from  ${}^\dagger\phi_1^{\text{LC}}$  [where, by abuse of notation, we write “ $1 \in J$ ” for the element of  $J$  that maps via  ${}^\dagger\chi$  to the image of 1 in  $\mathbb{F}_l^*$ ] by composing with the action by  ${}^\dagger\chi(j) \in \mathbb{F}_l^*$ .

(iii) There exists a unique element

$$[\{}^\dagger\epsilon] \in \text{LabCusp}({}^\dagger\mathcal{D}^\odot)$$

such that for each  $j \in J$ , the natural bijection  $\text{LabCusp}({}^\dagger\mathfrak{D}_>) \xrightarrow{\sim} \mathbb{F}_l^*$  of the second display of Proposition 4.2 maps  ${}^\dagger\phi_j^{\text{LC}}([\{}^\dagger\epsilon]) = {}^\dagger\phi_1^{\text{LC}}({}^\dagger\chi(j) \cdot [\{}^\dagger\epsilon]) \mapsto {}^\dagger\chi(j)$ . In particular, the element  $[\{}^\dagger\epsilon]$  determines an isomorphism of  $\mathbb{F}_l^*\text{-torsors}$ 

$${}^\dagger\zeta_* : \text{LabCusp}({}^\dagger\mathcal{D}^\odot) \xrightarrow{\sim} J \quad (\xrightarrow{\sim} \mathbb{F}_l^*)$$

<!-- page 113 -->
[where the bijection in parentheses is the bijection  ${}^\dagger\chi$  of (i)] between “**global cusps**” [i.e., “ ${}^\dagger\chi(j) \cdot [{}^\dagger\epsilon]$ ”] and **capsule indices** [i.e.,  $j \in J \xrightarrow{\sim} \mathbb{F}_l^*$ ]. Finally, when considered up to composition with multiplication by an element of  $\mathbb{F}_l^*$ , the bijection  ${}^\dagger\zeta_*$  is **independent** of the choice of  ${}^\dagger\phi_*^{\text{NF}}$  within the  $\mathbb{F}_l^*$ -orbit of  ${}^\dagger\phi_*^{\text{NF}}$  relative to the natural poly-action of  $\mathbb{F}_l^*$  on  ${}^\dagger\mathcal{D}^\odot$  [cf. Example 4.3, (iv); Fig. 4.4 below].

*Proof.* Assertion (i) follows immediately from the definitions [cf. Example 4.4, (i), (ii), (iv); Definition 4.6], together with the bijection of the second display of Proposition 4.2. Assertions (ii) and (iii) follow immediately from the *intrinsic nature* of the constructions of Example 4.5.  $\circ$ 

**Remark 4.7.1.** The significance of the natural bijection  ${}^\dagger\zeta_*$  of Proposition 4.7, (iii), lies in the following observation: Suppose that one wishes to work with the *global data*  ${}^\dagger\mathcal{D}^\odot$  in a fashion that is *independent* of the *local data* [i.e., “prime-strip data”]  ${}^\dagger\mathfrak{D}_>$ ,  ${}^\dagger\mathfrak{D}_J$  [cf. Remark 4.3.2, (b)]. Then

by replacing the *capsule index set*  $J$  by the *set of global label classes of cusps*  $\text{LabCusp}({}^\dagger\mathcal{D}^\odot)$  via  ${}^\dagger\zeta_*$ , one obtains an object — i.e.,  $\text{LabCusp}({}^\dagger\mathcal{D}^\odot)$  — constructed via [i.e., “native to”] the *global data* that is **immune** to the “**collapsing**” of  $J \xrightarrow{\sim} \mathbb{F}_l^*$  — i.e., of  $\mathbb{F}_l^*$ -orbits of  $\underline{\mathbb{V}}^{\pm\text{un}}$  — even at primes  $\underline{v} \in \underline{\mathbb{V}}$  of the sort discussed in Remark 4.2.1!

That is to say, this “collapsing” of [i.e., failure of  $\mathbb{F}_l^*$  to act *freely* on]  $\mathbb{F}_l^*$ -orbits of  $\underline{\mathbb{V}}^{\pm\text{un}}$  is a *characteristically global* consequence of the *global prime decomposition trees* discussed in Remark 4.3.1, (ii) [cf. the example discussed in Remark 4.2.1]. We refer to Remark 4.9.3, (ii), below for a discussion of a closely related phenomenon.

### **Remark 4.7.2.**

(i) At the level of *labels* [cf. the content of Proposition 4.7], the structure of a  $\mathcal{D}\text{-}\Theta\text{NF}\text{-}Hodge$  theater may be summarized via the diagram of Fig. 4.4 below — i.e., where the expression “ $[1 < 2 < \dots < (l^* - 1) < l^*]$ ” corresponds to  ${}^\dagger\mathfrak{D}_>$ ; the expression “ $(1 \ 2 \ \dots \ l^* - 1 \ l^*)$ ” corresponds to  ${}^\dagger\mathfrak{D}_J$ ; the lower right-hand “ $\mathbb{F}_l^*$ -cycle of \*’s” corresponds to  ${}^\dagger\mathcal{D}^\odot$ ; the “ $\uparrow$ ” corresponds to the associated  $\mathcal{D}\text{-}\Theta\text{-bridge}$ ; the “ $\Rightarrow$ ” corresponds to the associated  $\mathcal{D}\text{-}NF\text{-bridge}$ ; the “/\*’s” denote  $\mathcal{D}\text{-prime-strips}$ .

(ii) Note that the labels arising from  ${}^\dagger\mathfrak{D}_>$  correspond, ultimately, to various **irreducible components** in the special fiber of a certain tempered covering of a [“**geometric**”!] **Tate curve** [a special fiber which consists of a *chain of copies of the projective line* — cf. [EtTh], Corollary 2.9]. In particular, these labels are obtained by *counting* — in an intuitive, *archimedean, additive* fashion — the number of irreducible components between a given irreducible component and the “origin”. That is to say, the portion of the diagram of Fig. 4.4 corresponding to  ${}^\dagger\mathfrak{D}_>$  may be described by the following terms:

**geometric, additive, archimedean,** hence **Frobenius-like** [cf. Corollary 3.8].

<!-- page 114 -->
By contrast, the various “\*’s” in the portion of the diagram of Fig. 4.4 corresponding to  ${}^\dagger\mathcal{D}^\odot$  arise, ultimately, from various **primes** of an [“**arithmetic**”!] **number field**. These primes are permuted by the *multiplicative group*  $\mathbb{F}_l^* = \mathbb{F}_l^\times / \{\pm 1\}$ , in a *cyclic* — i.e., *nonarchimedean* — fashion. Thus, the portion of the diagram of Fig. 4.4 corresponding to  ${}^\dagger\mathcal{D}^\odot$  may be described by the following terms:

**arithmetic, multiplicative, nonarchimedean**, hence **étale-like** [cf. the discussion of Remark 4.3.2].

That is to say, the portions of the diagram of Fig. 4.4 corresponding to  ${}^\dagger\mathfrak{D}_>$ ,  ${}^\dagger\mathcal{D}^\odot$  *differ quite fundamentally in structure*. In particular, it is not surprising that the only “common ground” of these two fundamentally structurally different portions consists of an *underlying set of cardinality*  $l^*$  [i.e., the portion of the diagram of Fig. 4.4 corresponding to  ${}^\dagger\mathfrak{D}_J$ ].

(iii) The bijection  ${}^\dagger\zeta_*$  — or, perhaps more appropriately, its inverse

$$({}^\dagger\zeta_*)^{-1} : J \xrightarrow{\sim} \text{LabCusp}({}^\dagger\mathcal{D}^\odot)$$

— may be thought of as relating *arithmetic* [i.e., if one thinks of the elements of the capsule index set  $J$  as *collections of primes of a number field*] to *geometry* [i.e., if one thinks of the elements of  $\text{LabCusp}({}^\dagger\mathcal{D}^\odot)$  as corresponding to the [geometric!] *cusps* of the hyperbolic orbicurve]. From this point of view,

 $({}^\dagger\zeta_*)^{-1}$  may be thought of as a sort of “**combinatorial Kodaira-Spencer morphism**” [cf. the point of view of [HASurI], §1.4].

We refer to Remark 4.9.2, (iv), below, for another way to think about  ${}^\dagger\zeta_*$ .

$$[1 < 2 < \dots < j < \dots < (l^* - 1) < l^*]$$

$$\mathfrak{D}_> = /^*$$

$$\begin{array}{ccccccccc} & & \uparrow & \phi_*^\odot & & & & & & & & \\ (1 & & & & & & * & \longrightarrow & * & & & & \\ /^* & 2 & & & & \nearrow & & & & & & \searrow & \\ & & & \phi_*^{\text{NF}} & * & & \mathbb{F}_l^* \cap & & * & & & & \\ /^* & \ddots & & & \Rightarrow & \uparrow & & \mathcal{D}^\odot = & & \downarrow & & & \\ & & l^* - 1 & & & & * & \mathcal{B}(\underline{C}_K)^0 & & * & & & \\ \mathfrak{D}_J & /^* & l^* ) & & & \nearrow & & & & & \searrow & & \\ & & /^* & & & & * & \dots & * & & & & \end{array}$$

![Fig. 4.4 (picture of the figure from the PDF)](figures/IUTch-I/p114-fig-4.4.png)

Fig. 4.4: The combinatorial structure of a  $\mathcal{D}$ - $\Theta\text{NF}$ -Hodge theater

The following result follows immediately from the definitions.

<!-- page 115 -->
**Proposition 4.8. (First Properties of Base-NF-Bridges, Base- $\Theta$ -Bridges, and Base- $\Theta$ NF-Hodge Theaters)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) *The set of isomorphisms between two  $\mathcal{D}$ -NF-bridges forms an  $\mathbb{F}_l^*$ -torsor.*

(ii) *The set of isomorphisms between two  $\mathcal{D}$ - $\Theta$ -bridges (respectively, two  $\mathcal{D}$ - $\Theta$ NF-Hodge theaters) is of cardinality one.*

(iii) *Given a  $\mathcal{D}$ -NF-bridge and a  $\mathcal{D}$ - $\Theta$ -bridge, the set of capsule-full poly-isomorphisms between the respective capsules of  $\mathcal{D}$ -prime-strips which allow one to glue the given  $\mathcal{D}$ -NF- and  $\mathcal{D}$ - $\Theta$ -bridges together to form a  $\mathcal{D}$ - $\Theta$ NF-Hodge theater forms an  $\mathbb{F}_l^*$ -torsor.*

(iv) *Given a  $\mathcal{D}$ -NF-bridge, there exists a [relatively simple — cf. the discussion of Examples 4.4, (i), (ii), (iii); 4.5, (i), (ii)] **functorial algorithm** for constructing, up to an  $\mathbb{F}_l^*$ -indeterminacy [cf. (i), (iii)], from the given  $\mathcal{D}$ -NF-bridge a  $\mathcal{D}$ - $\Theta$ NF-Hodge theater whose underlying  $\mathcal{D}$ -NF-bridge is the given  $\mathcal{D}$ -NF-bridge.*

**Proposition 4.9. (Symmetries arising from Forgetful Functors)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) **(Base-NF-Bridges)** *The operation of associating to a  $\mathcal{D}$ - $\Theta$ NF-Hodge theater the underlying  $\mathcal{D}$ -NF-bridge of the  $\mathcal{D}$ - $\Theta$ NF-Hodge theater determines a **natural functor***

| category of<br>$\mathcal{D}$ - $\Theta$ NF-Hodge theaters<br>and isomorphisms of<br>$\mathcal{D}$ - $\Theta$ NF-Hodge theaters | $\rightarrow$ | category of<br>$\mathcal{D}$ -NF-bridges<br>and isomorphisms of<br>$\mathcal{D}$ -NF-bridges         |
|--------------------------------------------------------------------------------------------------------------------------------|---------------|------------------------------------------------------------------------------------------------------|
| ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta\text{NF}}$                                                               | $\mapsto$     | $({}^\dagger\mathcal{D}^{\odot} \xleftarrow{{}^\dagger\phi_*^{\text{NF}}} {}^\dagger\mathfrak{D}_J)$ |

whose output data admits an  $\mathbb{F}_l^*$ -symmetry which acts **simply transitively** on the index set [i.e., “ $J$ ”] of the underlying capsule of  $\mathcal{D}$ -prime-strips [i.e., “ ${}^\dagger\mathfrak{D}_J$ ”] of this output data.

(ii) **(Holomorphic Capsules)** *The operation of associating to a  $\mathcal{D}$ - $\Theta$ NF-Hodge theater the underlying capsule of  $\mathcal{D}$ -prime-strips of the  $\mathcal{D}$ - $\Theta$ NF-Hodge theater determines a **natural functor***

| category of<br>$\mathcal{D}$ - $\Theta$ NF-Hodge theaters<br>and isomorphisms of<br>$\mathcal{D}$ - $\Theta$ NF-Hodge theaters | $\rightarrow$ | category of $l^*$ -capsules<br>of $\mathcal{D}$ -prime-strips<br>and capsule-full poly-<br>isomorphisms of $l^*$ -capsules |
|--------------------------------------------------------------------------------------------------------------------------------|---------------|----------------------------------------------------------------------------------------------------------------------------|
| ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta\text{NF}}$                                                               | $\mapsto$     | ${}^\dagger\mathfrak{D}_J$                                                                                                 |

<!-- page 116 -->
whose output data admits an  $\mathfrak{S}_{l^*}$ -symmetry [where we write  $\mathfrak{S}_{l^*}$  for the symmetric group on  $l^*$  letters] which acts **transitively** on the index set [i.e., “ $J$ ”] of this output data. Thus, this functor may be thought of as an operation that consists of **forgetting the labels**  $\in \mathbb{F}_l^*$  [i.e., forgetting the bijection  $J \xrightarrow{\sim} \mathbb{F}_l^*$  of Proposition 4.7, (i)]. In particular, if one is only given this output data  ${}^\dagger \mathfrak{D}_J$  up to isomorphism, then there is a total of precisely  $l^*$  **possibilities** for the element  $\in \mathbb{F}_l^*$  to which a given index  $j \in J$  corresponds [cf. Proposition 4.7, (i)], prior to the application of this functor.

(iii) (Mono-analytic Capsules) By composing the functor of (ii) with the **mono-analyticization** operation discussed in Definition 4.1, (iv), one obtains a natural functor

$$\begin{array}{ccc} \text{category of} \\ \mathcal{D}\text{-}\Theta\text{NF-Hodge theaters} \\ \text{and isomorphisms of} \\ \mathcal{D}\text{-}\Theta\text{NF-Hodge theaters} & \rightarrow & \text{category of } l^*\text{-capsules} \\ & & \text{of } \mathcal{D}^\perp\text{-prime-strips} \\ & & \text{and capsule-full poly-} \\ & & \text{isomorphisms of } l^*\text{-capsules} \end{array}$$

$${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}} \mapsto {}^\dagger \mathfrak{D}_J^\perp$$

whose output data satisfies the same symmetry properties with respect to labels as the output data of the functor of (ii).

*Proof.* Assertions (i), (ii), (iii) follow immediately from the definitions [cf. also Proposition 4.8, (i), in the case of assertion (i)].  $\circ$ 

### Remark 4.9.1.

(i) Ultimately, in the theory of the present series of papers [cf., especially, [IUTchII], §2], we shall be interested in

**evaluating the étale theta function** of [EtTh] — i.e., in the spirit of the **Hodge-Arakelov theory** of [HASurI], [HASurII] — at the various  $\mathcal{D}$ -prime-strips of  ${}^\dagger \mathfrak{D}_J$ , in the fashion stipulated by the **labels** discussed in Proposition 4.7, (i).

These values of the étale theta function will be used to construct various *arithmetic line bundles*. We shall be interested in computing the *arithmetic degrees* — in the form of various “*log-volumes*” — of these arithmetic line bundles. In order to compute these *global* log-volumes, it is necessary to be able to *compare* the log-volumes that arise at  $\mathcal{D}$ -prime-strips with *different labels*. It is for this reason that the *non-labeled* output data of the functors of Proposition 4.9, (i), (ii), (iii) [cf. also Proposition 4.11, (i), (ii), below], are of *crucial importance* in the theory of the present series of papers. That is to say,

the **non-labeled** output data of the functors of Proposition 4.9, (i), (ii), (iii) [cf. also Proposition 4.11, (i), (ii), below] — which allow one to consider **isomorphisms** between the  $\mathcal{D}$ -prime-strips that were originally

<!-- page 117 -->
assigned **different labels** — make possible the **comparison** of objects [e.g., log-volumes] constructed relative to different labels.

In Proposition 4.11, (i), (ii), below, we shall see that by considering “*processions*”, one may perform such comparisons in a fashion that *minimizes the label indeterminacy* that arises.

(ii) Since the  $\mathbb{F}_l^*$ -symmetry that appears in Proposition 4.9, (i), is *transitive*, it follows that one may use this action to perform **comparisons** as discussed in (i). This prompts the question:

What is the difference between this  $\mathbb{F}_l^*$ -**symmetry** and the  $\mathfrak{S}_{l^*}$ -**symmetry** of the output data of the functors of Proposition 4.9, (ii), (iii)?

In a word, restricting to the  $\mathbb{F}_l^*$ -symmetry of Proposition 4.9, (i), amounts to the *imposition of a “cyclic structure”* on the index set  $J$  [i.e., a structure of  $\mathbb{F}_l^*$ -torsor on  $J$ ]. Thus, relative to the issue of *comparability* raised in (i), this  $\mathbb{F}_l^*$ -symmetry allows *comparison* between — i.e., involves *isomorphisms* between the non-labeled  $\mathcal{D}$ -prime-strips corresponding to — distinct members of this index set  $J$ , *without disturbing the cyclic structure* on  $J$ . This cyclic structure may be thought of as a sort of *combinatorial manifestation* of the link to the **global object**  ${}^\dagger\mathcal{D}^\circ$  that appears in a  $\mathcal{D}$ -NF-bridge. On the other hand,

in order to **compare** these  $\mathcal{D}$ -prime-strips indexed by  $J$  “**in the absolute**” to  $\mathcal{D}$ -prime-strips that have nothing to do with  $J$ , it is necessary to “**forget the cyclic structure on  $J$** ”.

This is precisely what is achieved by considering the functors of Proposition 4.9, (ii), (iii), i.e., by working with the “full  $\mathfrak{S}_{l^*}$ -symmetry”.

#### **Remark 4.9.2.**

(i) The various elements of the index set of the capsule of  $\mathcal{D}$ -prime-strips of a  $\mathcal{D}$ -NF-bridge are *synchronized* in their correspondence with the labels “1, 2, ...,  $l^*$ ”, in the sense that this correspondence is completely determined up to composition with the action of an element of  $\mathbb{F}_l^*$ . In particular, this correspondence is always **bijective**.

One may regard this phenomenon of **synchronization**, or *cohesion*, as an *important consequence* of the fact that the number field in question is represented in the  $\mathcal{D}$ -NF-bridge via a **single copy** [i.e., as opposed to a *capsule* whose index set is of cardinality  $\geq 2$ ] of  $\mathcal{D}^\circ$ .

Indeed, consider a situation in which *each*  $\mathcal{D}$ -prime-strip in the capsule  ${}^\dagger\mathfrak{D}_J$  is equipped with its own “*independent globalization*”, i.e., copy of  $\mathcal{D}^\circ$ , to which it is related by a copy of “ $\phi_j^{\text{NF}}$ ”, which [in order not to invalidate the *comparability of distinct labels* — cf. Remark 4.9.1, (i)] is regarded as being known *only up to composition with the action of an element of  $\mathbb{F}_l^*$* . Then if one thinks of the [manifestly *mutually disjoint* — cf. Definition 3.1, (f); Example 4.3, (i)]  $\mathbb{F}_l^*$ -translates of  $\underline{\mathbb{V}}^{\pm\text{un}} \cap \mathbb{V}(K)^{\text{bad}}$  [whose union is equal to  $\underline{\mathbb{V}}^{\text{Bor}} \cap \mathbb{V}(K)^{\text{bad}}$ ] as being *labeled* by the elements of  $\mathbb{F}_l^*$ , then *each*  $\mathcal{D}$ -prime-strip in the capsule  ${}^\dagger\mathfrak{D}_J$  — i.e., each “•” in Fig. 4.5 below — is subject, as depicted in Fig. 4.5, to an *independent indeterminacy*

<!-- page 118 -->
concerning the label  $\in \mathbb{F}_l^*$  to which it is associated. In particular, the *set of all possibilities for each association* includes correspondences between the index set  $J$  of the capsule  ${}^\dagger \mathfrak{D}_J$  and the set of labels  $\mathbb{F}_l^*$  which **fail to be bijective**. Moreover, although  $\mathbb{F}_l^*$  arises essentially as a subquotient of a Galois group of extensions of number fields [cf. the *faithful poly-action* of  $\mathbb{F}_l^*$  on primes of  $\mathbb{V}(K)$ ], the fact that it also acts *faithfully* on conjugates of the cusp  $\in$  [cf. Example 4.3, (i)] implies that “*working with elements of  $\mathbb{V}(K)$  up to  $\mathbb{F}_l^*$ -indeterminacy*” may only be done *at the expense of “working with conjugates of the cusp  $\in$  up to  $\mathbb{F}_l^*$ -indeterminacy”*. That is to say, “*working with nonsynchronized labels*” is *inconsistent* with the construction of the *crucial bijection*  ${}^\dagger \zeta_*$  in Proposition 4.7, (iii).

$$\begin{array}{cccccc} \bullet & \mapsto & 1? & 2? & 3? & \cdots & l^*? \\ \bullet & \mapsto & 1? & 2? & 3? & \cdots & l^*? \\ \vdots & & & & \vdots & & \\ \bullet & \mapsto & 1? & 2? & 3? & \cdots & l^*? \end{array}$$

![Fig. 4.5 (picture of the figure from the PDF)](figures/IUTch-I/p118-fig-4.5.png)

Fig. 4.5: Nonsynchronized labels

(ii) In the context of the discussion of (i), we observe that the “*single copy*” of  $\mathcal{D}^\odot$  may also be thought of as a “**single connected component**”, hence — from the point of view of *Galois categories* — as a “**single basepoint**”.

(iii) In the context of the discussion of (i), it is interesting to note that since the natural action of  $\mathbb{F}_l^*$  on  $\mathbb{F}_l^*$  is *transitive*, one obtains the same “set of all possibilities for each association”, regardless of whether one considers independent  $\mathbb{F}_l^*$ -*indeterminacies* at each index of  $J$  or independent  $\mathfrak{S}_{l*}$ -*indeterminacies* at each index of  $J$  [cf. the discussion of Remark 4.9.1, (ii)].

(iv) The **synchronized indeterminacy** [cf. (i)] exhibited by a  $\mathcal{D}$ -NF-bridge — i.e., at a more concrete level, the *crucial bijection*  ${}^\dagger \zeta_*$  of Proposition 4.7, (iii) — may be thought of as a sort of **combinatorial model** of the notion of a “**holomorphic structure**”. By contrast, the **nonsynchronized indeterminacies** discussed in (i) may be thought of as a sort of combinatorial model of the notion of a “**real analytic structure**”. Moreover, we observe that the theme of the above discussion — in which one considers

“*how a given combinatorial holomorphic structure is ‘embedded’ within its underlying combinatorial real analytic structure*”

— is very much in line with the *spirit of classical complex Teichmüller theory*.

(v) From the point of view discussed in (iv), the *main results* of the “**multiplicative combinatorial Teichmüller theory**” developed in the present §4 may be summarized as follows:

- (a) *globalizability of labels*, in a fashion that is *independent of local structures* [cf. Remark 4.3.2, (b); Proposition 4.7, (iii)];
- (b) *comparability of distinct labels* [cf. Proposition 4.9; Remark 4.9.1, (i)];
- (c) *absolute comparability* [cf. Proposition 4.9, (ii), (iii); Remark 4.9.1, (ii)];

<!-- page 119 -->
(d) *minimization of label indeterminacy — without sacrificing the symmetry necessary to perform comparisons! — via processions* [cf. Proposition 4.11, (i), (ii), below].

## **Remark 4.9.3.**

(i) Ultimately, in the theory of the present series of papers [cf. [IUTchIII]], we would like to apply the *mono-anabelian theory* of [AbsTopIII] to the various local and global arithmetic fundamental groups [i.e., isomorphs of  $\Pi_{\underline{C}_K}$ ,  $\Pi_{\underline{v}}$  for  $\underline{v} \in \mathbb{V}^{\text{non}}$ ] that appear in a  $\mathcal{D}\text{-}\Theta\text{NF}\text{-}\text{Hodge}$  theater [cf. the discussion of Remark 4.3.2]. To do this, it is of essential importance to have available not only the absolute Galois groups of the various local and global base fields involved, but also the *geometric fundamental groups* that lie inside the isomorphs of  $\Pi_{\underline{C}_K}$ ,  $\Pi_{\underline{v}}$  involved. Indeed, in the theory of [AbsTopIII], it is precisely the outer Galois action of the absolute Galois group of the base field on the geometric fundamental group that allows one to reconstruct the *ring structures group-theoretically* in a fashion that is compatible with *localization/globalization* operations as shown in Fig. 4.3. Here, we pause to recall that in [AbsTopIII], Remark 5.10.3, (i), one may find a discussion of the analogy between this phenomenon of **“entrusting of arithmetic moduli”** [to the outer Galois action on the geometric fundamental group] and the **Kodaira-Spencer isomorphism of an indigenous bundle** — an analogy that is reminiscent of the discussion of Remark 4.7.2, (iii).

(ii) Next, let us observe that the state of affairs discussed in (i) has important implications concerning the *circumstances that necessitate the use of “ $\underline{X}_{\underline{v}}$ ”* [i.e., as opposed to “ $\underline{C}_{\underline{v}}$ ”] in the definition of “ $\underline{\mathcal{D}_{\underline{v}}}$ ” in Examples 3.3, 3.4 [cf. Remark 4.2.1]. Indeed, *localization/globalization* operations as shown in Fig. 4.3 give rise, when applied to the various geometric fundamental groups involved, to various *bijections* between local and global *sets of label classes of cusps*. Now suppose that *one uses “ $\underline{C}_{\underline{v}}$ ” instead of “ $\underline{X}_{\underline{v}}$ ”* in the definition of “ $\underline{\mathcal{D}_{\underline{v}}}$ ” in Examples 3.3, 3.4. Then the existence of  $\underline{v} \in \mathbb{V}$  of the sort discussed in Remark 4.2.1, together with the condition of *compatibility with localization/globalization* operations as shown in Fig. 4.3 — where we take, for instance,

$$\begin{aligned} (v \text{ of Fig. 4.3}) & \stackrel{\text{def}}{=} (\underline{v} \text{ of Remark 4.2.1}) \\ (v' \text{ of Fig. 4.3}) & \stackrel{\text{def}}{=} (\underline{w} \text{ of Remark 4.2.1}) \end{aligned}$$

— imply that, at a combinatorial level, one is led, in effect, to a situation of the sort discussed in Remark 4.9.2, (i), i.e., a situation involving **nonsynchronized labels** [cf. Fig. 4.5], which, as discussed in Remark 4.9.2, (i), is *incompatible* with the construction of the *crucial bijection*  ${}^\dagger\zeta$  of Proposition 4.7, (iii), an object which will play an important role in the theory of the present series of papers.

**Definition 4.10.** Let  $\mathcal{C}$  be a *category*,  $n$  a positive integer. Then we shall refer to as a *procession of length  $n$* , or  *$n$ -procession*, of  $\mathcal{C}$  any diagram of the form

$$P_1 \hookrightarrow P_2 \hookrightarrow \dots \hookrightarrow P_n$$

<!-- page 120 -->
— where each  $P_j$  [for  $j = 1, \dots, n$ ] is a  $j$ -capsule [cf. §0] of objects of  $\mathcal{C}$ ; each arrow  $P_j \hookrightarrow P_{j+1}$  [for  $j = 1, \dots, n-1$ ] denotes the collection of *all capsule-full poly-morphisms* [cf. §0] from  $P_j$  to  $P_{j+1}$ . A *morphism* from an  $n$ -procession of  $\mathcal{C}$  to an  $m$ -procession of  $\mathcal{C}$ 

$$(P_1 \hookrightarrow \dots \hookrightarrow P_n) \rightarrow (Q_1 \hookrightarrow \dots \hookrightarrow Q_m)$$

consists of an *order-preserving injection*  $\iota : \{1, \dots, n\} \hookrightarrow \{1, \dots, m\}$  [so  $n \leq m$ ], together with a capsule-full poly-morphism  $P_j \hookrightarrow Q_{\iota(j)}$  for each  $j = 1, \dots, n$ .

$$/^* \hookrightarrow /^*/^* \hookrightarrow /^*/^*/^* \hookrightarrow \dots \hookrightarrow (/^* \dots /^*)$$

![Fig. 4.6 (picture of the figure from the PDF)](figures/IUTch-I/p120-fig-4.6.png)

Fig. 4.6: An  $l^*$ -procession of  $\mathcal{D}$ -prime-strips

**Proposition 4.11. (Processions of Base-Prime-Strips)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) **(Holomorphic Processions)** *Given a  $\mathcal{D}\text{-}\Theta\text{-bridge} {}^\dagger\phi_*^\Theta : {}^\dagger\mathfrak{D}_J \rightarrow {}^\dagger\mathfrak{D}_>$  [cf. Definition 4.6, (ii)], with underlying capsule of  $\mathcal{D}$ -prime-strips  ${}^\dagger\mathfrak{D}_J$ , denote by  $\text{Prc}({}^\dagger\mathfrak{D}_J)$  the  $l^*$ -**procession of  $\mathcal{D}$ -prime-strips** [cf. Fig. 4.6, where each “/\*” denotes a  $\mathcal{D}$ -prime-strip] determined by considering the [“sub”]capsules of  ${}^\dagger\mathfrak{D}_J$  corresponding to the subsets  $\mathbb{S}_1^* \subseteq \dots \subseteq \mathbb{S}_j^* \stackrel{\text{def}}{=} \{1, 2, \dots, j\} \subseteq \dots \subseteq \mathbb{S}_{l^*}^* \stackrel{\text{def}}{=} \mathbb{F}_l^*$  [where, by abuse of notation, we use the notation for positive integers to denote the images of these positive integers in  $\mathbb{F}_l^*$ ], relative to the bijection  ${}^\dagger\chi : J \xrightarrow{\sim} \mathbb{F}_l^*$  of Proposition 4.7, (i). Then the assignment  ${}^\dagger\phi_*^\Theta \mapsto \text{Prc}({}^\dagger\mathfrak{D}_J)$  determines a **natural functor***

$$\begin{array}{ccc} \text{category of} \\ \mathcal{D}\text{-}\Theta\text{-bridges} \\ \text{and isomorphisms of} \\ \mathcal{D}\text{-}\Theta\text{-bridges} & \rightarrow & \text{category of processions} \\ & & \text{of } \mathcal{D}\text{-prime-strips} \\ & & \text{and morphisms of} \\ & & \text{processions} \\ {}^\dagger\phi_*^\Theta & \mapsto & \text{Prc}({}^\dagger\mathfrak{D}_J) \end{array}$$

whose output data satisfies the following property: for each  $n \in \{1, \dots, l^*\}$ , there are precisely  **$n$  possibilities** for the element  $\in \mathbb{F}_l^*$  to which a given index of the index set of the  $n$ -capsule that appears in the procession constituted by this output data corresponds, prior to the application of this functor. That is to say, by taking the product, over elements of  $\mathbb{F}_l^*$ , of cardinalities of “sets of possibilities”, one concludes that

by considering **processions** — i.e., the functor discussed above, possibly pre-composed with the functor  ${}^\dagger\mathcal{HT}^{\mathcal{D}\text{-}\Theta\text{NF}} \mapsto {}^\dagger\phi_*^\Theta$  that associates to a  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge}$  theater its associated  $\mathcal{D}\text{-}\Theta\text{-bridge}$  — the indeterminacy consisting of  $(l^*)^{(l^*)}$  possibilities that arises in Proposition 4.9, (ii), is **reduced to an indeterminacy consisting of a total of  $l^*!$  possibilities**.

(ii) **(Mono-analytic Processions)** *By composing the functor of (i) with the mono-analyticization operation discussed in Definition 4.1, (iv), one obtains a*

<!-- page 121 -->
## **natural functor**

$$\begin{array}{ccc}
 \boxed{\text{category of} \\
 \mathcal{D}\text{-}\Theta\text{-bridges} \\
 \text{and isomorphisms of} \\
 \mathcal{D}\text{-}\Theta\text{-bridges}} & \rightarrow & \boxed{\text{category of processions} \\
 \text{of } \mathcal{D}^\perp\text{-prime-strips} \\
 \text{and morphisms of} \\
 \text{processions}} \\
 \uparrow \phi_*^\Theta & \mapsto & \text{Prc}(\uparrow \mathfrak{D}_J^\perp)
 \end{array}$$

*whose output data satisfies the same indeterminacy properties with respect to labels as the output data of the functor of (i).*

*Proof.* Assertions (i), (ii) follow immediately from the definitions.  $\circ$ 

The following result is an immediate consequence of our discussion.

**Corollary 4.12. (Étale-pictures of Base- $\Theta$ NF-Hodge Theaters)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) *Consider the [composite] functor*

$$\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}} \mapsto \uparrow \mathfrak{D}_> \mapsto \uparrow \mathfrak{D}_>^\perp$$

— from the category of  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theaters and isomorphisms of } \mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theaters}$  [cf. Definition 4.6, (iii)] to the category of  $\mathcal{D}^\perp\text{-prime-strips and isomorphisms of } \mathcal{D}^\perp\text{-prime-strips}$  — obtained by assigning to the  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theater} \uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$  the **mono-analyticization** [cf. Definition 4.1, (iv)]  $\uparrow \mathfrak{D}_>^\perp$  of the  $\mathcal{D}\text{-prime-strip} \uparrow \mathfrak{D}_>$  that appears as the codomain of the **underlying  $\mathcal{D}\text{-}\Theta\text{-bridge}$**  [cf. Definition 4.6, (ii)] of  $\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$ . If  $\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$ ,  $\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$  are  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theaters}$ , then we define the **base- $\Theta$ NF-, or  $\mathcal{D}\text{-}\Theta\text{NF}\text{-, link}$** 

$$\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}} \xrightarrow{\mathcal{D}} \uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$$

from  $\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$  to  $\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$  to be the **full poly-isomorphism**

$$\uparrow \mathfrak{D}_>^\perp \xrightarrow{\sim} \uparrow \mathfrak{D}_>^\perp$$

between the  $\mathcal{D}^\perp\text{-prime-strips}$  obtained by applying the functor discussed above to  $\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$ ,  $\uparrow \mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}}$ .

(ii) *If*

$$\dots \xrightarrow{\mathcal{D}} (n-1)\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}} \xrightarrow{\mathcal{D}} {}^n\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}} \xrightarrow{\mathcal{D}} (n+1)\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta\text{NF}} \xrightarrow{\mathcal{D}} \dots$$

[where  $n \in \mathbb{Z}$ ] is an **infinite chain** of  $\mathcal{D}\text{-}\Theta\text{NF}\text{-linked } \mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theaters}$  [cf. the situation discussed in Corollary 3.8], then we obtain a resulting **chain of full poly-isomorphisms**

$$\dots \xrightarrow{\sim} {}^n\mathfrak{D}_>^\perp \xrightarrow{\sim} (n+1)\mathfrak{D}_>^\perp \xrightarrow{\sim} \dots$$

<!-- page 122 -->
[cf. the situation discussed in Remark 3.8.1, (ii)] between the  $\mathcal{D}^+$ -prime-strips obtained by applying the functor of (i). That is to say, the output data of the functor of (i) forms a **constant invariant** [cf. the discussion of Remark 3.8.1, (ii)] — i.e., a **mono-analytic core** [cf. the situation discussed in Remark 3.9.1] — of the above infinite chain.

(iii) If we regard each of the  $\mathcal{D}\text{-}\Theta\text{NF}\text{-}\text{Hodge}$  theaters of the chain of (ii) as a **spoke** emanating from the mono-analytic core discussed in (ii), then we obtain a **diagram** — i.e., an **étale-picture of  $\mathcal{D}\text{-}\Theta\text{NF}\text{-}\text{Hodge}$  theaters** — as in Fig. 4.7 below [cf. the situation discussed in Corollary 3.9, (i)]. In Fig. 4.7, “ $>^+$ ” denotes the mono-analytic core; “ $/^* \hookrightarrow /^*/^* \hookrightarrow \dots$ ” denotes the “holomorphic” processes of Proposition 4.11, (i), together with the remaining [“holomorphic”] data of the corresponding  $\mathcal{D}\text{-}\Theta\text{NF}\text{-}\text{Hodge}$  theater. Finally, [cf. the situation discussed in Corollary 3.9, (i)] this diagram satisfies the important property of admitting **arbitrary permutation symmetries** among the spokes [i.e., among the labels  $n \in \mathbb{Z}$  of the  $\mathcal{D}\text{-}\Theta\text{NF}\text{-}\text{Hodge}$  theaters].

![Fig. 4.7 (picture of the figure from the PDF)](figures/IUTch-I/p122-fig-4.7.png)

Fig. 4.7: Étale-picture of  $\mathcal{D}\text{-}\Theta\text{NF}\text{-}\text{Hodge}$  theaters

<!-- page 123 -->
### Section 5: $\Theta$ NF-Hodge Theaters

In the present §5, we continue our discussion of various “enhancements” to the  $\Theta$ -Hodge theaters of §3. Namely, we define the notion of a  **$\Theta$ NF-Hodge theater** [cf. Definition 5.5, (iii)] and observe that these  $\Theta$ NF-Hodge theaters satisfy the **same “functorial dynamics”** [cf. Corollary 5.6; Remark 5.6.1] as the base- $\Theta$ NF-Hodge theaters discussed in §4.

Let

$${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta \text{NF}} = ({}^\dagger \mathcal{D}^\circledast \xrightarrow{{}^\dagger \phi_*^{\text{NF}}} {}^\dagger \mathfrak{D}_J \xrightarrow{{}^\dagger \phi_*^\circledast} {}^\dagger \mathfrak{D}_>)$$

be a  $\mathcal{D}-\Theta \text{NF-Hodge theater}$  [cf. Definition 4.6], relative to a fixed collection of *initial*  $\Theta$ -data  $(\overline{F}/F, X_F, l, \underline{C}_K, \underline{V}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \epsilon)$  as in Definition 3.1.

#### Example 5.1. Global Frobenioids.

(i) By applying the *anabelian result* of [AbsTopIII], Theorem 1.9, via the “ $\Theta$ -approach” discussed in Remark 3.1.2, to  $\pi_1({}^\dagger \mathcal{D}^\circledast)$ , we may construct *group-theoretically* from  $\pi_1({}^\dagger \mathcal{D}^\circledast)$  an isomorph of “ $\overline{F}^\times$ ” — which we shall denote

$$\mathbb{M}^*({}^\dagger \mathcal{D}^\circledast)$$

— equipped with its *natural*  $\pi_1({}^\dagger \mathcal{D}^\circledast)$ -*action*. Here, we recall that this construction includes a reconstruction of the *field structure* on  $\overline{\mathbb{M}}^*({}^\dagger \mathcal{D}^\circledast) \stackrel{\text{def}}{=} \mathbb{M}^*({}^\dagger \mathcal{D}^\circledast) \cup \{0\}$ . Next, let us recall [cf. Remark 3.1.7, (i)] the *unique model*  $C_{F_{\text{mod}}}$  of the  $F$ -core  $C_F$  over  $F_{\text{mod}}$ . Observe that one may construct *group-theoretically* from  $\pi_1({}^\dagger \mathcal{D}^\circledast)$ , in a functorial fashion, a *profinite group* corresponding to “ $C_{F_{\text{mod}}}$ ” [cf. the algorithms of [AbsTopII], Corollary 3.3, (i), which are applicable in light of [AbsTopI], Example 4.8], which contains  $\pi_1({}^\dagger \mathcal{D}^\circledast)$  as an *open subgroup*; write  ${}^\dagger \mathcal{D}^*$  for  $\mathcal{B}(-)^0$  of this profinite group, so we obtain a *natural morphism*

$${}^\dagger \mathcal{D}^\circledast \rightarrow {}^\dagger \mathcal{D}^*$$

— i.e., a “category-theoretic version” of the natural morphism of hyperbolic orbicurves  $\underline{C}_K \rightarrow C_{F_{\text{mod}}}$  — together with a *natural extension* of the action of  $\pi_1({}^\dagger \mathcal{D}^\circledast)$  on  $\mathbb{M}^*({}^\dagger \mathcal{D}^\circledast)$  to  $\pi_1({}^\dagger \mathcal{D}^*)$ . In particular, by taking  $\pi_1({}^\dagger \mathcal{D}^*)$ -*invariants*, we obtain a submonoid/subfield

$$\mathbb{M}_{\text{mod}}^*({}^\dagger \mathcal{D}^\circledast) \subseteq \mathbb{M}^*({}^\dagger \mathcal{D}^\circledast), \quad \overline{\mathbb{M}}_{\text{mod}}^*({}^\dagger \mathcal{D}^\circledast) \subseteq \overline{\mathbb{M}}^*({}^\dagger \mathcal{D}^\circledast)$$

corresponding to  $F_{\text{mod}}^\times \subseteq \overline{F}^\times$ ,  $F_{\text{mod}} \subseteq \overline{F}$ . In a similar vein, by applying [AbsTopIII], Theorem 1.9 — cf., especially, the construction of the *Belyi cuspidalizations* of [AbsTopIII], Theorem 1.9, (a), and of the *field* “ $K_{Z_{\text{NF}}}^\times \cup \{0\}$ ” of [AbsTopIII], Theorem 1.9, (d), (e) — we conclude that we may construct *group-theoretically* from  $\pi_1({}^\dagger \mathcal{D}^\circledast)$ , in a functorial fashion, an isomorph

$$\pi_1^{\text{rat}}({}^\dagger \mathcal{D}^*) \quad (\Rightarrow \pi_1({}^\dagger \mathcal{D}^*))$$

<!-- page 124 -->
of the *absolute Galois group of the function field of  $C_{F_{\text{mod}}}$*  [i.e., equipped with its natural surjection to  $\pi_1(\dagger\mathcal{D}^*)$  and well-defined up to inner automorphisms determined by elements of the kernel of this natural surjection], as well as isomorphs of the *pseudo-monoids of  $\kappa$ -,  $\infty\kappa$ -, and  $\infty\kappa\times$ -coric rational functions* associated to  $C_{F_{\text{mod}}}$  [cf. the discussion of Remark 3.1.7, (i), (ii); [AbsTopII], Corollary 3.3, (iii), which is applicable in light of [AbsTopI], Example 4.8] — which we shall denote

$$\mathbb{M}_\kappa^\oplus(\dagger\mathcal{D}^\circledast), \quad \mathbb{M}_{\infty\kappa}^\oplus(\dagger\mathcal{D}^\circledast), \quad \mathbb{M}_{\infty\kappa\times}^\oplus(\dagger\mathcal{D}^\circledast)$$

— equipped with their *natural  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ -actions*. Thus,  $\mathbb{M}_\kappa^\oplus(\dagger\mathcal{D}^\circledast)$  may be identified with the subset of  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ -invariants of  $\mathbb{M}_{\infty\kappa}^\oplus(\dagger\mathcal{D}^\circledast)$ , and  $\mathbb{M}^\oplus(\dagger\mathcal{D}^\circledast)$  may be identified with a certain subset [i.e., indeed, a certain “sub-pseudo-monoid”!] of  $\mathbb{M}_{\infty\kappa\times}^\oplus(\dagger\mathcal{D}^\circledast)$ . Next, let us observe that it also follows from the *group-theoretic* constructions recalled above that one may reconstruct the quotients of  $\pi_1(\dagger\mathcal{D}^\circledast)$ ,  $\pi_1(\dagger\mathcal{D}^*)$  that correspond, respectively, to the *absolute Galois groups of  $K$ ,  $F_{\text{mod}}$* . Thus, by forming the quotient of  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$  by the *intersection* of the *kernel* of the action of  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$  on  $\mathbb{M}_{\infty\kappa}^\oplus(\dagger\mathcal{D}^\circledast)$  with the inverse image in  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$  of the kernel of the *maximal solvable quotient* of [the quotient of  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$  that corresponds to] the absolute Galois group of  $F_{\text{mod}}$ , we obtain a *group-theoretic* construction for a *quotient*

$$\pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \rightarrow \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*)$$

— whose *kernel* we denote by  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger\mathcal{D}^*)$  — that corresponds to the *quotient* “ $\text{Gal}(\bar{L}_C/L_C) \rightarrow \text{Gal}(L_C(\kappa\text{-sol})/L_C)$ ” of Remark 3.1.7, (iv), as well as *pseudo-monoids* equipped with *natural  $\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*)$ -actions*

$$\mathbb{M}_{\infty\kappa}^\oplus(\dagger\mathcal{D}^\circledast), \quad \mathbb{M}_{\kappa\text{-sol}}^\oplus(\dagger\mathcal{D}^\circledast), \quad \mathbb{M}_{\text{sol}}^\oplus(\dagger\mathcal{D}^\circledast)$$

— where  $\mathbb{M}_{\kappa\text{-sol}}^\oplus(\dagger\mathcal{D}^\circledast)$ ,  $\mathbb{M}_{\text{sol}}^\oplus(\dagger\mathcal{D}^\circledast)$  denote the respective subsets of  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger\mathcal{D}^*)$ -invariants of  $\mathbb{M}_{\infty\kappa\times}^\oplus(\dagger\mathcal{D}^\circledast)$ ,  $\mathbb{M}^\oplus(\dagger\mathcal{D}^\circledast)$ . Moreover, by applying the *characterization of the subgroup* “ $\text{Gal}(K/F(\boldsymbol{\mu}_l)) \subseteq \text{Gal}(K/F_{\text{mod}})$ ” given in Remark 3.1.7, (iii), we obtain a *group-theoretic* construction for *subgroups*

$$\text{Aut}_\epsilon^{SL}(\dagger\mathcal{D}^\circledast) \subseteq \text{Aut}^{SL}(\dagger\mathcal{D}^\circledast) \subseteq \text{Aut}(\dagger\mathcal{D}^\circledast)$$

that correspond to the *subgroups* “ $\text{Aut}_\epsilon^{SL}(\underline{C}_K) \subseteq \text{Aut}^{SL}(\underline{C}_K) \subseteq \text{Aut}(\underline{C}_K)$ ” of Example 4.3, (i), hence induce *natural isomorphisms*

$$\text{Aut}^{SL}(\dagger\mathcal{D}^\circledast)/\text{Aut}_\epsilon^{SL}(\dagger\mathcal{D}^\circledast) \xrightarrow{\sim} \text{Aut}(\dagger\mathcal{D}^\circledast)/\text{Aut}_\epsilon(\dagger\mathcal{D}^\circledast) \xrightarrow{\sim} \mathbb{F}_l^*$$

— i.e., which, in the spirit of Example 4.3, (iv), may be thought of as a *poly-action of  $\mathbb{F}_l^*$  on  $\dagger\mathcal{D}^\circledast$* . Finally, we observe that although this poly-action of  $\mathbb{F}_l^*$  on  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$  is *only well-defined up to conjugation* by elements of the subgroup

$$\pi_1^{\text{rat}}(\dagger\mathcal{D}^\circledast) \stackrel{\text{def}}{=} \pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \times_{\pi_1(\dagger\mathcal{D}^*)} \pi_1(\dagger\mathcal{D}^\circledast)$$

of  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ , it follows formally from the **linear disjointness** property discussed in Remark 3.1.7, (iii), that, by regarding this poly-action of  $\mathbb{F}_l^*$  as arising from the *action of elements of  $\text{Aut}^{SL}(\dagger\mathcal{D}^\circledast)$* , one may conclude that, if we write  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger\mathcal{D}^\circledast) \stackrel{\text{def}}{=} \pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger\mathcal{D}^*) \cap \pi_1^{\text{rat}}(\dagger\mathcal{D}^\circledast)$ , then

<!-- page 125 -->
the resulting **poly-action** of  $\mathbb{F}_l^*$  on  $\pi_1^{\text{rat}}(\dagger \mathcal{D}^*)$  is, in fact, **well-defined up to  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger \mathcal{D}^*)$ -conjugacy indeterminacies**, hence, in particular, that the induced poly-action on [the *domain*, *codomain*, and *arrow* that constitute] the “ $\kappa$ -sol-outer representation”

$$\pi_1^{\kappa\text{-sol}}(\dagger \mathcal{D}^*) \rightarrow \text{Out}^{\kappa\text{-sol}}(\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger \mathcal{D}^*))$$

— i.e., which may be associated to and is, in fact, *equivalent* to the exact sequence  $1 \rightarrow \pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger \mathcal{D}^*) \rightarrow \pi_1^{\text{rat}}(\dagger \mathcal{D}^*) \rightarrow \pi_1^{\kappa\text{-sol}}(\dagger \mathcal{D}^*) \rightarrow 1$ , regarded up to  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger \mathcal{D}^*)$ -conjugacy indeterminacies [cf. the discussion of Remark 3.1.7, (iv)] — is, in fact, **well-defined without any conjugacy indeterminacies**, and, moreover, equal to the **trivial action**.

We shall refer to this phenomenon [cf. also Remark 5.1.5 below] as the phenomenon of  $\kappa$ -sol-conjugate synchronization.

(ii) Next, let us recall [cf. Definition 4.1, (v)] that the field structure on  $\overline{\mathbb{M}}^*(\dagger \mathcal{D}^*)$  [i.e., “ $\overline{F}$ ”] allows one to reconstruct *group-theoretically* from  $\pi_1(\dagger \mathcal{D}^*)$  the *set of valuations*  $\overline{\mathbb{V}}(\dagger \mathcal{D}^*)$  [i.e., “ $\mathbb{V}(\overline{F})$ ”] on  $\overline{\mathbb{M}}^*(\dagger \mathcal{D}^*)$  equipped with its natural  $\pi_1(\dagger \mathcal{D}^*)$ -action, hence also the *monoid* on  $\dagger \mathcal{D}^*$  [i.e., in the sense of [FrdI], Definition 1.1, (ii)]

$$\Phi^*(\dagger \mathcal{D}^*)(-)$$

that associates to an object  $A \in \text{Ob}(\dagger \mathcal{D}^*)$  the *monoid*  $\Phi^*(\dagger \mathcal{D}^*)(A)$  of “*stack-theoretic*” [cf. Remark 3.1.5] *arithmetic divisors* on the corresponding subfield  $\overline{\mathbb{M}}^*(\dagger \mathcal{D}^*)^A \subseteq \overline{\mathbb{M}}^*(\dagger \mathcal{D}^*)$  [i.e., the monoid denoted “ $\Phi(-)$ ” in [FrdI], Example 6.3; cf. also Remark 3.1.5 of the present paper], together with the natural morphism of monoids  $\mathbb{M}^*(\dagger \mathcal{D}^*)^A \rightarrow \Phi^*(\dagger \mathcal{D}^*)(A)^{\text{gp}}$  [cf. the discussion of [FrdI], Example 6.3; Remark 3.1.5 of the present paper]. As discussed in [FrdI], Example 6.3 [cf. also Remark 3.1.5 of the present paper], this data determines, by applying [FrdI], Theorem 5.2, (ii), a *model Frobenioid*

$$\mathcal{F}^*(\dagger \mathcal{D}^*)$$

over the base category  $\dagger \mathcal{D}^*$ .

(iii) Let  $\dagger \mathcal{F}^*$  be any *category* equivalent to  $\mathcal{F}^*(\dagger \mathcal{D}^*)$ . Thus,  $\dagger \mathcal{F}^*$  is equipped with a *natural Frobenioid structure* [cf. [FrdI], Corollary 4.11; [FrdI], Theorem 6.4, (i); Remark 3.1.5 of the present paper]; write  $\text{Base}(\dagger \mathcal{F}^*)$  for the *base category* of this Frobenioid. Suppose further that we have been given a *morphism*

$$\dagger \mathcal{D}^* \rightarrow \text{Base}(\dagger \mathcal{F}^*)$$

which is *abstractly equivalent* [cf. §0] to the natural morphism  $\dagger \mathcal{D}^* \rightarrow \dagger \mathcal{D}^*$  [cf. (i)]. In the following discussion, we shall use the resulting [*uniquely determined*, in light of the *F-coricity* of  $C_F$ , together with [AbsTopIII], Theorem 1.9!] isomorphism  $\text{Base}(\dagger \mathcal{F}^*) \xrightarrow{\sim} \dagger \mathcal{D}^*$  to *identify*  $\text{Base}(\dagger \mathcal{F}^*)$  with  $\dagger \mathcal{D}^*$ . Let us denote by

$$\dagger \mathcal{F}^* \stackrel{\text{def}}{=} \dagger \mathcal{F}^*|_{\dagger \mathcal{D}^*} (\rightarrow \dagger \mathcal{F}^*)$$

<!-- page 126 -->
the *restriction* of  ${}^\dagger\mathcal{F}^*$  to  ${}^\dagger\mathcal{D}^\circ$  via the natural morphism  ${}^\dagger\mathcal{D}^\circ \rightarrow {}^\dagger\mathcal{D}^*$  and by

$${}^\dagger\mathcal{F}_{\text{mod}}^* \stackrel{\text{def}}{=} {}^\dagger\mathcal{F}^*|_{\text{terminal objects}} (\subseteq {}^\dagger\mathcal{F}^*)$$

the *restriction* of  ${}^\dagger\mathcal{F}^*$  to the full subcategory of  ${}^\dagger\mathcal{D}^*$  determined by the terminal objects [i.e., “ $C_{F_{\text{mod}}}$ ”] of  ${}^\dagger\mathcal{D}^*$ . Thus, when the data denoted here by the label “ ${}^\dagger$ ” arises [in the evident sense] from data as discussed in Definition 3.1, the Frobenioid  ${}^\dagger\mathcal{F}_{\text{mod}}^*$  may be thought of as the Frobenioid of *arithmetic line bundles on the stack* “ $S_{\text{mod}}$ ” of Remark 3.1.5.

(iv) We continue to use the notation of (iii). We shall denote by a superscript “birat” the *birationalizations* [which are *category-theoretic* — cf. [FrdI], Corollary 4.10; [FrdI], Theorem 6.4, (i); Remark 3.1.5 of the present paper] of the Frobenioids  ${}^\dagger\mathcal{F}^\circ$ ,  ${}^\dagger\mathcal{F}^*$ ,  ${}^\dagger\mathcal{F}_{\text{mod}}^*$ ; we shall also use this superscript to denote the images of objects and morphisms of these Frobenioids in their birationalizations. Thus, if  $A \in \text{Ob}({\}^\dagger\mathcal{F}^*)$ , then  $\mathcal{O}^\times(A^{\text{birat}})$  may be naturally identified with the multiplicative group of nonzero elements of the number field [i.e., finite extension of  $F_{\text{mod}}$ ] corresponding to  $A$ . In particular, by allowing  $A$  to *vary* among the *Frobenius-trivial objects* [a notion which is *category-theoretic* — cf. [FrdI], Definition 1.2, (iv); [FrdI], Corollary 4.11, (iv); [FrdI], Theorem 6.4, (i); Remark 3.1.5 of the present paper] of  ${}^\dagger\mathcal{F}^*$  that lie over *Galois objects* of  ${}^\dagger\mathcal{D}^*$ , we obtain a *pair* [i.e., consisting of a topological group acting continuously on a discrete abelian group]

$$\pi_1({\}^\dagger\mathcal{D}^*) \curvearrowright \tilde{\mathcal{O}}^{*\times}$$

— which we consider up to the action by the “*inner automorphisms of the pair*” arising from conjugation by  $\pi_1({\}^\dagger\mathcal{D}^*)$ . Write  $\Phi_{\dagger\mathcal{F}^*}$  for the *divisor monoid* of the Frobenioid  ${}^\dagger\mathcal{F}^*$  [which is *category-theoretic* — cf. [FrdI], Corollary 4.11, (iii); [FrdI], Theorem 6.4, (i); Remark 3.1.5 of the present paper]. Thus, for each  $\mathfrak{p} \in \text{Prime}(\Phi_{\dagger\mathcal{F}^*}(A))$  [where we use the notation “Prime(−)” as in [FrdI], §0], the natural homomorphism  $\mathcal{O}^\times(A^{\text{birat}}) \rightarrow \Phi_{\dagger\mathcal{F}^*}(A)^{\text{gp}}$  [cf. [FrdI], Proposition 4.4, (iii)] determines — i.e., by taking the inverse image via this homomorphism of [the union with  $\{0\}$  of] the subset of  $\Phi_{\dagger\mathcal{F}^*}(A)$  constituted by  $\mathfrak{p}$  — a *submonoid*  $\mathcal{O}_{\mathfrak{p}}^\triangleright \subseteq \mathcal{O}^\times(A^{\text{birat}})$ . That is to say, in more intuitive terms, this submonoid is the submonoid of integral elements of  $\mathcal{O}^\times(A^{\text{birat}})$  with respect to the valuation determined by  $\mathfrak{p}$  of the number field corresponding to  $A$ . Write  $\mathcal{O}_{\mathfrak{p}}^\times \subseteq \mathcal{O}_{\mathfrak{p}}^\triangleright$  for the submonoid of *invertible elements*. Thus, by allowing  $A$  to *vary* among the *Frobenius-trivial objects* of  ${}^\dagger\mathcal{F}^*$  that lie over *Galois objects* of  ${}^\dagger\mathcal{D}^*$  and considering the way in which the natural action of  $\text{Aut}_{\dagger\mathcal{F}^*}(A)$  on  $\mathcal{O}^\times(A^{\text{birat}})$  *permutes* the various submonoids  $\mathcal{O}_{\mathfrak{p}}^\triangleright$ , it follows that for each  $\mathfrak{p}_0 \in \text{Prime}(\Phi_{\dagger\mathcal{F}^*}(A_0))$ , where  $A_0 \in \text{Ob}({\}^\dagger\mathcal{F}^*)$  lies over a *terminal object* of  ${}^\dagger\mathcal{D}^*$ , we obtain a *closed subgroup* [well-defined up to conjugation]

$$\Pi_{\mathfrak{p}_0} \subseteq \pi_1({\}^\dagger\mathcal{D}^*)$$

by considering the elements of  $\text{Aut}_{\dagger\mathcal{F}^*}(A)$  that *fix* the submonoid  $\mathcal{O}_{\mathfrak{p}}^\triangleright$ , for some system of  $\mathfrak{p}$ ’s lying over  $\mathfrak{p}_0$ . That is to say, in more intuitive terms, the subgroup  $\Pi_{\mathfrak{p}_0}$  is simply the *decomposition group* associated to some  $v \in \mathbb{V}_{\text{mod}}$ . In particular, it follows that  $\mathfrak{p}_0$  is *nonarchimedean* if and only if the  $p$ -cohomological dimension of  $\Pi_{\mathfrak{p}_0}$  is equal to  $2 + 1 = 3$  for infinitely many prime numbers  $p$  [cf., e.g., [NSW], Theorem 7.1.8, (i)].

<!-- page 127 -->
(v) We continue to use the notation of (iv). Let us write

$$\pi_1(\dagger\mathcal{D}^*) \curvearrowright \dagger\mathbb{M}^*, \quad \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*) \curvearrowright \dagger\mathbb{M}_{\text{sol}}^*, \quad \dagger\mathbb{M}_{\text{mod}}^*$$

for the pair  $\pi_1(\dagger\mathcal{D}^*) \curvearrowright \tilde{\mathcal{O}}^{*\times}$  discussed in (iv) and its respective subsets [i.e.,  $\dagger\mathbb{M}_{\text{sol}}^*, \dagger\mathbb{M}_{\text{mod}}^*$ ] of  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger\mathcal{D}^*)$ -,  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ -invariants. We shall refer to a pair [i.e., consisting of a *pseudo-monoid* equipped with a continuous action by  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ ]

$$\pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \curvearrowright \dagger\mathbb{M}_{\infty\kappa}^* \quad (\text{respectively, } \pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \curvearrowright \dagger\mathbb{M}_{\infty\kappa\times}^*)$$

as an  $\infty\kappa\text{-coric}$  (respectively,  $\infty\kappa\times\text{-coric}$ ) *structure* on  $\dagger\mathcal{F}^*$  if it is isomorphic [i.e., as a pair consisting of a *pseudo-monoid* equipped with a continuous action by  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ ] to the pair

$$\pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\infty\kappa}^*(\dagger\mathcal{D}^\circ) \quad (\text{respectively, } \pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \curvearrowright \mathbb{M}_{\infty\kappa\times}^*(\dagger\mathcal{D}^\circ))$$

of (i). Thus, the  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ -*action* that appears in an  $\infty\kappa$ -coric (respectively,  $\infty\kappa\times$ -coric) structure necessarily *factors* (respectively, *does not factor*) through the natural surjection  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*) \rightarrow \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*)$  of (i). Suppose that we have been given an  $\infty\kappa$ -coric (respectively,  $\infty\kappa\times$ -coric) *structure* on  $\dagger\mathcal{F}^*$ . If “ $(-)$ ” is a [commutative] *monoid*, then let us write

$$\mu_{\widehat{\mathbb{Z}}}((-)) \stackrel{\text{def}}{=} \text{Hom}(\mathbb{Q}/\mathbb{Z}, (-))$$

[cf. [AbsTopIII], Definition 3.1, (v); [AbsTopIII], Definition 5.1, (v)]; note that this notational convention also makes sense if “ $(-)$ ” is a *cyclotomic pseudo-monoid* [cf. §0]. Also, let us write  $\mu_{\widehat{\mathbb{Z}}}^\Theta(\pi_1(\dagger\mathcal{D}^\circ))$  for the *cyclotome* “ $\mu_{\widehat{\mathbb{Z}}}(\Pi_{(-)})$ ” of [AbsTopIII], Theorem 1.9, which we think of as being applied “*via the  $\Theta$ -approach*” [cf. Remark 3.1.2] to  $\pi_1(\dagger\mathcal{D}^\circ)$ . Then let us *observe* that  $\mathbb{M}_{\infty\kappa}^*(\dagger\mathcal{D}^\circ)$  (respectively,  $\mathbb{M}_{\infty\kappa\times}^*(\dagger\mathcal{D}^\circ)$ ) is, in effect, *constructed* [cf. [AbsTopIII], Theorem 1.9, (d)] as a *subset* of

$$\lim_{H \uparrow} H^1(H, \mu_{\widehat{\mathbb{Z}}}^\Theta(\pi_1(\dagger\mathcal{D}^\circ)))$$

— where  $H$  ranges over the open subgroups of  $\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*)$  (respectively,  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ ). On the other hand, consideration of *Kummer classes* [i.e., of the action of  $\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*)$  (respectively,  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ ) on  $N$ -th roots of elements, for positive integers  $N$ ] yields a *natural injection* of  $\dagger\mathbb{M}_{\infty\kappa}^*$  (respectively,  $\dagger\mathbb{M}_{\infty\kappa\times}^*$ ) into

$$\lim_{H \uparrow} H^1(H, \mu_{\widehat{\mathbb{Z}}}^(\dagger\mathbb{M}_{\infty\kappa}^*)) \quad (\text{respectively, } \lim_{H \uparrow} H^1(H, \mu_{\widehat{\mathbb{Z}}}^(\dagger\mathbb{M}_{\infty\kappa\times}^*)))$$

— where  $H$  ranges over the open subgroups of  $\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^*)$  (respectively,  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^*)$ ), and we observe that the asserted *injectivity* follows immediately from the corresponding injectivity in the case of  $\mathbb{M}_{\infty\kappa}^*(\dagger\mathcal{D}^\circ)$  (respectively,  $\mathbb{M}_{\infty\kappa\times}^*(\dagger\mathcal{D}^\circ)$ ). In particular, it follows immediately, by considering *divisors of zeroes and poles* [cf. the definition of a “ $\kappa$ -coric function” given in Remark 3.1.7, (i)] associated to Kummer classes of rational functions as in [AbsTopIII], Proposition 1.6, (iii), from the elementary observation that, relative to the natural inclusion  $\mathbb{Q} \hookrightarrow \widehat{\mathbb{Z}} \otimes \mathbb{Q}$ ,

$$\mathbb{Q}_{>0} \bigcap \widehat{\mathbb{Z}}^x = \{1\}$$

<!-- page 128 -->
that there exists a **unique isomorphism of cyclotomes**

$$\mu_{\mathbb{Z}}^{\circ}(\pi_1(\dagger \mathcal{D}^{\circ})) \xrightarrow{\sim} \mu_{\mathbb{Z}}(\dagger \mathbb{M}_{\infty\kappa}^{\ast}) \quad (\text{respectively, } \mu_{\mathbb{Z}}^{\circ}(\pi_1(\dagger \mathcal{D}^{\circ})) \xrightarrow{\sim} \mu_{\mathbb{Z}}(\dagger \mathbb{M}_{\infty\kappa\times}^{\ast}))$$

such that the resulting isomorphism between direct limits of cohomology modules as considered above induces an **isomorphism**

$$\mathbb{M}_{\infty\kappa}^{\ast}(\dagger \mathcal{D}^{\circ}) \xrightarrow{\sim} \dagger \mathbb{M}_{\infty\kappa}^{\ast} \quad (\text{respectively, } \mathbb{M}_{\infty\kappa\times}^{\ast}(\dagger \mathcal{D}^{\circ}) \xrightarrow{\sim} \dagger \mathbb{M}_{\infty\kappa\times}^{\ast})$$

[i.e., of *pseudo-monoids* equipped with continuous actions by  $\pi_1^{\text{rat}}(\dagger \mathcal{D}^{\ast})$ ]. In a similar vein, it follows immediately from the theory summarized in [AbsTopIII], Theorem 1.9, (d), that there exists a **unique isomorphism of cyclotomes**

$$\mu_{\mathbb{Z}}^{\circ}(\pi_1(\dagger \mathcal{D}^{\circ})) \xrightarrow{\sim} \mu_{\mathbb{Z}}(\dagger \mathbb{M}^{\ast})$$

such that the resulting isomorphism between direct limits of cohomology modules induces **isomorphisms**

$$\mathbb{M}^{\ast}(\dagger \mathcal{D}^{\circ}) \xrightarrow{\sim} \dagger \mathbb{M}^{\ast}, \quad \mathbb{M}_{\text{sol}}^{\ast}(\dagger \mathcal{D}^{\circ}) \xrightarrow{\sim} \dagger \mathbb{M}_{\text{sol}}^{\ast}, \quad \mathbb{M}_{\text{mod}}^{\ast}(\dagger \mathcal{D}^{\circ}) \xrightarrow{\sim} \dagger \mathbb{M}_{\text{mod}}^{\ast}$$

[i.e., of monoids equipped with continuous actions by  $\pi_1(\dagger \mathcal{D}^{\ast})$ ] in a fashion that is *compatible* with the *integral submonoids* “ $\mathcal{O}_{\text{p}}^{\triangleright}$ ” [cf. the discussion of (iv)], relative to the *ring structure* constructed in [AbsTopIII], Theorem 1.9, (e), on the *domains* of these isomorphisms. In particular, it follows immediately from the above discussion that

 $\dagger \mathcal{F}^{\ast}$  always admits an  $\infty\kappa$ -coric (respectively,  $\infty\kappa\times$ -coric) structure, which is, moreover, *unique* up to a *uniquely determined isomorphism* [i.e., of *pseudo-monoids* equipped with continuous actions by  $\pi_1^{\text{rat}}(\dagger \mathcal{D}^{\ast})$ ].

Thus, in the following, we shall regard, *without further notice*, this uniquely determined  $\infty\kappa$ -coric (respectively,  $\infty\kappa\times$ -coric) structure on  $\dagger \mathcal{F}^{\ast}$  as a collection of data that is *naturally associated to*  $\dagger \mathcal{F}^{\ast}$ . Here, we observe that the various isomorphisms of the last few displays allow one to regard the pseudo-monoids  $\dagger \mathbb{M}_{\infty\kappa}^{\ast}$ ,  $\dagger \mathbb{M}_{\infty\kappa\times}^{\ast}$  as being *related to the Frobenioid  $\dagger \mathcal{F}^{\ast}$*  via  $\dagger \mathbb{M}^{\ast}$  [cf. the definition of  $\dagger \mathbb{M}^{\ast}$  at the beginning of the present (v)] and the morphisms

$$\dagger \mathbb{M}_{\infty\kappa}^{\ast} \hookrightarrow \dagger \mathbb{M}_{\infty\kappa\times}^{\ast}, \quad (\dagger \mathbb{M}_{\infty\kappa}^{\ast})^{\times} \hookrightarrow (\dagger \mathbb{M}_{\infty\kappa\times}^{\ast})^{\times} \xrightarrow{\sim} \dagger \mathbb{M}^{\ast}$$

induced by the various isomorphisms of the last few displays, together with the corresponding inclusions/equalities

$$\begin{aligned} \mathbb{M}_{\infty\kappa}^{\ast}(\dagger \mathcal{D}^{\circ}) &\subseteq \mathbb{M}_{\infty\kappa\times}^{\ast}(\dagger \mathcal{D}^{\circ}), \\ (\mathbb{M}_{\infty\kappa}^{\ast}(\dagger \mathcal{D}^{\circ}))^{\times} &\subseteq (\mathbb{M}_{\infty\kappa\times}^{\ast}(\dagger \mathcal{D}^{\circ}))^{\times} = \mathbb{M}^{\ast}(\dagger \mathcal{D}^{\circ}) \end{aligned}$$

— where we use the superscript “ $\times$ ” to denote the subset of invertible elements of a pseudo-monoid [cf. the discussion of the initial portion of (i)]. Also, we shall write

$$\dagger \mathbb{M}_{\kappa}^{\ast} \subseteq \dagger \mathbb{M}_{\infty\kappa}^{\ast}, \quad \dagger \mathbb{M}_{\kappa\text{-sol}}^{\ast} \subseteq \dagger \mathbb{M}_{\infty\kappa\times}^{\ast}$$

<!-- page 129 -->
for the respective “sub-pseudo-monoids” of  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^\circledast)$ ,  $\pi_1^{\text{rat}/\kappa\text{-sol}}(\dagger\mathcal{D}^\circledast)$ -*invariants*. In this context, we observe further that it follows immediately from the discussion of Remark 3.1.7, (i), (ii), (iii) [cf. also [AbsTopII], Corollary 3.3, (iii), which is applicable in light of [AbsTopI], Example 4.8], and the theory summarized in [AbsTopIII], Theorem 1.9 [cf., especially, [AbsTopIII], Theorem 1.9, (a), (d), (e)], that

any  $\infty\kappa$ -coric structure  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^\circledast) \curvearrowright {}^\dagger\mathbb{M}_{\infty\kappa}^\circledast$  on  ${}^\dagger\mathcal{F}^\circledast$  determines an associated  $\infty\kappa$ -coric structure

$$\pi_1^{\text{rat}}(\dagger\mathcal{D}^\circledast) \curvearrowright {}^\dagger\mathbb{M}_{\infty\kappa}^\circledast \subseteq {}^\dagger\mathbb{M}_{\infty\kappa^\times}^\circledast$$

by considering the subset of elements for which the **restriction** of the associated **Kummer class** [as in the above discussion] to some [or, equivalently, every] subgroup of  $\pi_1^{\text{rat}}(\dagger\mathcal{D}^\circledast)$  that corresponds to an open subgroup of the **decomposition group** of some **strictly critical** point of  $C_{F_{\text{mod}}}$  is a **torsion element** [i.e., corresponds to a root of unity],

and, moreover, that

the operation of **restricting Kummer classes** [as in the above discussion] arising from  ${}^\dagger\mathbb{M}_\kappa^\circledast \subseteq {}^\dagger\mathbb{M}_{\infty\kappa}^\circledast$  to subgroups of  $\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^\circledast)$  that correspond to **decomposition groups** of **non-critical**  $F_{\text{mod}}$ ,  $F_{\text{sol}}$ -valued points of  $C_{F_{\text{mod}}}$  yields a functorial algorithm for **reconstructing** the *monoids with  $\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^\circledast)$ -action  ${}^\dagger\mathbb{M}_{\text{mod}}^\circ$ ,  ${}^\dagger\mathbb{M}_{\text{sol}}^\circ$* , together with the **field structure** — and hence, in particular, the topologies determined by the **valuations** — on the union of  ${}^\dagger\mathbb{M}_{\text{mod}}^\circ$ ,  ${}^\dagger\mathbb{M}_{\text{sol}}^\circ$  with  $\{0\}$ , from the  $\infty\kappa$ -coric structure associated to  ${}^\dagger\mathcal{F}^\circledast$ .

A similar statement to the statement of the last display holds, if one makes the following substitutions:

$$\begin{aligned} “\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^\circledast)” &\rightsquigarrow “\pi_1^{\text{rat}}(\dagger\mathcal{D}^\circledast)”; \\ “F_{\text{mod}}, F_{\text{sol}}” &\rightsquigarrow “\bar{F}”; \quad “{}^\dagger\mathbb{M}_{\text{mod}}^\circ, {}^\dagger\mathbb{M}_{\text{sol}}^\circ” \rightsquigarrow “{}^\dagger\mathbb{M}^\circledast”. \end{aligned}$$

In particular, we obtain a purely *category-theoretic* construction, from the *category*  ${}^\dagger\mathcal{F}^\circledast$ , of the *natural bijection*

$$\text{Prime}({\}^\dagger\mathcal{F}_{\text{mod}}^\circ) \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$$

— where we write  $\text{Prime}({\}^\dagger\mathcal{F}_{\text{mod}}^\circ)$  for the *set of primes* [cf. [FrdI], §0] of the divisor monoid of  ${}^\dagger\mathcal{F}_{\text{mod}}^\circ$ ; we think of  $\mathbb{V}_{\text{mod}}$  as the set of  $\pi_1({\}^\dagger\mathcal{D}^\circledast)$ -*orbits* of  $\bar{\mathbb{V}}({\}^\dagger\mathcal{D}^\circledast)$ . Now, in the notation of the discussion of (iv), suppose that  $\mathfrak{p}$  is *nonarchimedean* [i.e., lies over a nonarchimedean  $\mathfrak{p}_0$ ]. Thus,  $\mathfrak{p}$  determines a *valuation*, hence, in particular, a *topology* on the ring  $\{0\} \cup \mathcal{O}^\times(A^{\text{birat}})$ . Write  $\mathcal{O}_{\mathfrak{p}}^\times$ ,  $\mathcal{O}_{\mathfrak{p}}^\triangleright$  for the respective *completions*, with respect to this topology, of the monoids  $\mathcal{O}_{\mathfrak{p}}^\times$ ,  $\mathcal{O}_{\mathfrak{p}}^\triangleright$ . Then  $\mathcal{O}_{\mathfrak{p}}^\triangleright$  may be identified with the multiplicative monoid of nonzero integral elements of the completion of the number field corresponding to  $A$  at the prime of this number field determined by  $\mathfrak{p}$ . Thus, again by allowing  $A$  to *vary* and considering the resulting *system of ind-topological monoids* “ $\mathcal{O}_{\mathfrak{p}}^\triangleright$ ”, we obtain a construction, for *nonarchimedean*  $\mathfrak{p}_0$ , of the *pair* [i.e., consisting of a topological group acting continuously on an ind-topological monoid]

<!-- page 130 -->
$$\Pi_{p_0} \curvearrowright \tilde{\mathcal{O}}_{p_0}^{\succeq}$$

— which [since  $\Pi_{p_0}$  is *commensurably terminal* in  $\pi_1(\dagger \mathcal{D}^*)$ ] — cf., e.g., [AbsAnab], Theorem 1.1.1, (i)] we consider up to the action by the “*inner automorphisms of the pair*” arising from conjugation by  $\Pi_{p_0}$ . In the language of [AbsTopIII], §3, this pair is an “*MLF-Galois TM-pair of strictly Belyi type*” [cf. [AbsTopIII], Definition 3.1, (ii); [AbsTopIII], Remark 3.1.3].

(vi) Before proceeding, we observe that the discussion of (iv), (v) concerning  $\dagger \mathcal{F}^*$ ,  $\dagger \mathcal{D}^*$  may also be carried out for  $\dagger \mathcal{F}^\odot$ ,  $\dagger \mathcal{D}^\odot$ . We leave the routine details to the reader.

(vii) Next, let us consider the *index set*  $J$  of the capsule of  $\mathcal{D}$ -prime-strips  $\dagger \mathfrak{D}_J$ . For  $j \in J$ , write  $\underline{\mathbb{V}}_j \stackrel{\text{def}}{=} \{\underline{v}_j\}_{\underline{v} \in \mathbb{V}}$ . Thus, we have a *natural bijection*  $\underline{\mathbb{V}}_j \xrightarrow{\sim} \underline{\mathbb{V}}$ , i.e., given by sending  $\underline{v}_j \mapsto \underline{v}$ . These bijections determine a “*diagonal subset*”

$$\underline{\mathbb{V}}_{\langle J \rangle} \subseteq \underline{\mathbb{V}}_J \stackrel{\text{def}}{=} \prod_{j \in J} \underline{\mathbb{V}}_j$$

— which also admits a *natural bijection*  $\underline{\mathbb{V}}_{\langle J \rangle} \xrightarrow{\sim} \underline{\mathbb{V}}$ . Thus, we obtain *natural bijections*

$$\underline{\mathbb{V}}_{\langle J \rangle} \xrightarrow{\sim} \underline{\mathbb{V}}_j \xrightarrow{\sim} \text{Prime}(\dagger \mathcal{F}_{\text{mod}}^*) \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$$

for  $j \in J$ . Write

$$\begin{aligned} \dagger \mathcal{F}_{\langle J \rangle}^* &\stackrel{\text{def}}{=} \{\dagger \mathcal{F}_{\text{mod}}^*, \underline{\mathbb{V}}_{\langle J \rangle} \xrightarrow{\sim} \text{Prime}(\dagger \mathcal{F}_{\text{mod}}^*)\} \\ \dagger \mathcal{F}_j^* &\stackrel{\text{def}}{=} \{\dagger \mathcal{F}_{\text{mod}}^*, \underline{\mathbb{V}}_j \xrightarrow{\sim} \text{Prime}(\dagger \mathcal{F}_{\text{mod}}^*)\} \end{aligned}$$

for  $j \in J$ . That is to say, we think of  $\dagger \mathcal{F}_j^*$  as a copy of  $\dagger \mathcal{F}_{\text{mod}}^*$  “*situated on*” the constituent labeled  $j$  of the capsule  $\dagger \mathfrak{D}_J$ ; we think of  $\dagger \mathcal{F}_{\langle J \rangle}^*$  as a copy of  $\dagger \mathcal{F}_{\text{mod}}^*$  “*situated in a diagonal fashion on*” all the constituents of the capsule  $\dagger \mathfrak{D}_J$ . Thus, we have a *natural embedding of categories*

$$\dagger \mathcal{F}_{\langle J \rangle}^* \hookrightarrow \dagger \mathcal{F}_J^* \stackrel{\text{def}}{=} \prod_{j \in J} \dagger \mathcal{F}_j^*$$

— where, by abuse of notation, we write  $\dagger \mathcal{F}_{\langle J \rangle}^*$  for the *underlying category* of [i.e., the first member of the pair]  $\dagger \mathcal{F}_{\langle J \rangle}^*$ . Here, we remark that we do *not* regard the category  $\dagger \mathcal{F}_J^*$  as being *equipped with a Frobenioid structure*. Write

$$\dagger \mathcal{F}_j^{\otimes \mathbb{R}}; \quad \dagger \mathcal{F}_{\langle J \rangle}^{\otimes \mathbb{R}}; \quad \dagger \mathcal{F}_J^{\otimes \mathbb{R}} \stackrel{\text{def}}{=} \prod_{j \in J} \dagger \mathcal{F}_j^{\otimes \mathbb{R}}$$

for the respective *realifications* [or product of the underlying categories of the realifications] of the corresponding Frobenioids whose notation does not contain a superscript “ $\mathbb{R}$ ”. [Here, we recall that the theory of realifications of Frobenioids is discussed in [FrdI], Proposition 5.3.]

<!-- page 131 -->
![Fig. 5.1 (picture of the figure from the PDF)](figures/IUTch-I/p131-fig-5.1.png)

Fig. 5.1: Constant distribution

**Remark 5.1.1.** Thus,  ${}^\dagger \mathcal{F}_{\langle J \rangle}^*$  may be thought of as the Frobenioid associated to *divisors on  $\mathbb{V}_J$*  [i.e., finite formal sums of elements of this set with coefficients in  $\mathbb{Z}$  or  $\mathbb{R}$ ] whose dependence on  $j \in J$  is *constant* — that is to say, divisors corresponding to “*constant distributions*” on  $\mathbb{V}_J$ . Such constant distributions are depicted in Fig. 5.1 above. On the other hand, the product of [underlying categories of] Frobenioids  ${}^\dagger \mathcal{F}_J^*$  may be thought of as a sort of category of “*arbitrary distributions*” on  $\mathbb{V}_J$ , i.e., divisors on  $\mathbb{V}_J$  whose dependence on  $j \in J$  is *arbitrary*.

**Remark 5.1.2.** The constructions of Example 5.1 manifestly only require the  $\mathcal{D}$ -NF-bridge portion  ${}^\dagger \phi_*^{\text{NF}}$  of the  $\mathcal{D}$ - $\Theta\text{NF}$ -Hodge theater  ${}^\dagger \mathcal{HT}^{\mathcal{D} - \Theta\text{NF}}$ .

**Remark 5.1.3.** In the context of the discussion of Example 5.1, (v), (vi), we note that unlike the case with  ${}^\dagger \mathcal{F}^\circ$ ,  ${}^\dagger \mathcal{F}^*$ ,  ${}^\dagger \mathbb{M}^*$ ,  ${}^\dagger \mathbb{M}_{\text{sol}}^*$ ,  ${}^\dagger \mathbb{M}_{\infty \kappa}^*$ ,  ${}^\dagger \mathbb{M}_{\infty \kappa \times}^*$ , or  ${}^\dagger \mathbb{M}_{\kappa\text{-sol}}^*$ , one cannot perform *Kummer theory* [cf. [FrdII], Definition 2.1, (ii)] with  ${}^\dagger \mathcal{F}_{\text{mod}}^*$ ,  ${}^\dagger \mathbb{M}_{\text{mod}}^*$ , or  ${}^\dagger \mathbb{M}_\kappa^*$ . [That is to say, in more concrete terms, [unlike the case with  $\bar{F}^\times$ ,  $F_{\text{sol}}^\times$ , or  $\infty \kappa / \infty \kappa \times$ -coric rational functions] it is *not necessarily* the case that elements of  $F_{\text{mod}}^\times$  or  $\kappa$ -coric rational functions *admit  $N$ -th roots*, for  $N$  a nonnegative integer!] The fact that one *can* perform Kummer theory with  ${}^\dagger \mathcal{F}^\circ$ ,  ${}^\dagger \mathcal{F}^*$ , or  ${}^\dagger \mathbb{M}^*$  implies that  ${}^\dagger \mathbb{M}^*$  equipped with its natural  $\pi_1({}^\dagger \mathcal{D}^\circ)$ -action, as well as the “birational monoid portions” of  ${}^\dagger \mathcal{F}^\circ$  or  ${}^\dagger \mathcal{F}^*$ , satisfy various *strong rigidity properties* [cf. Corollary 5.3, (i), below]. For instance, these rigidity properties allow one to recover the *additive structure* on [the union with  $\{0\}$  of]  ${}^\dagger \mathbb{M}^*$  equipped with its natural  $\pi_1({}^\dagger \mathcal{D}^\circ)$ -action [cf. the discussion of Example 5.1, (v), (vi)]. That is to say,

the **additive structure** — or, equivalently, **ring/field structure** — on [the union with  $\{0\}$  of] the “birational monoid portion” of  ${}^\dagger \mathcal{F}_{\text{mod}}^*$  may only be recovered if one is given the *additional datum consisting of the natural embedding*  ${}^\dagger \mathcal{F}_{\text{mod}}^* \hookrightarrow {}^\dagger \mathcal{F}^*$  [cf. Example 5.1, (iii)].

<!-- page 132 -->
Put another way, if one only considers the category  ${}^\dagger\mathcal{F}_{\text{mod}}^*$  *without* the embedding  ${}^\dagger\mathcal{F}_{\text{mod}}^* \hookrightarrow {}^\dagger\mathcal{F}^*$ , then  ${}^\dagger\mathcal{F}_{\text{mod}}^*$  is subject to a “**Kummer black-out**” — one consequence of which is that there is no way to recover the additive structure on the “birational monoid portion” of  ${}^\dagger\mathcal{F}_{\text{mod}}^*$  [cf. also Remark 5.1.5 below]. In subsequent discussions, we shall refer to these observations concerning  ${}^\dagger\mathcal{F}^\circ$ ,  ${}^\dagger\mathcal{F}^*$ ,  ${}^\dagger\mathcal{M}^*$ ,  ${}^\dagger\mathcal{M}_{\text{sol}}^*$ ,  ${}^\dagger\mathcal{M}_{\infty\kappa}^*$ ,  ${}^\dagger\mathcal{M}_{\infty\kappa\times}^*$ ,  ${}^\dagger\mathcal{M}_{\kappa\text{-sol}}^*$ ,  ${}^\dagger\mathcal{F}_{\text{mod}}^*$ ,  ${}^\dagger\mathcal{M}_{\text{mod}}^*$ , and  ${}^\dagger\mathcal{M}_\kappa^*$  by saying that  ${}^\dagger\mathcal{F}^\circ$ ,  ${}^\dagger\mathcal{F}^*$ ,  ${}^\dagger\mathcal{M}^*$ ,  ${}^\dagger\mathcal{M}_{\text{sol}}^*$ ,  ${}^\dagger\mathcal{M}_{\infty\kappa}^*$ ,  ${}^\dagger\mathcal{M}_{\infty\kappa\times}^*$ , and  ${}^\dagger\mathcal{M}_{\kappa\text{-sol}}^*$  are **Kummer-ready**, whereas  ${}^\dagger\mathcal{F}_{\text{mod}}^*$ ,  ${}^\dagger\mathcal{M}_{\text{mod}}^*$ , and  ${}^\dagger\mathcal{M}_\kappa^*$  are **Kummer-blind**. In particular, the various copies of [and products of copies of]  ${}^\dagger\mathcal{F}_{\text{mod}}^*$  — i.e.,  ${}^\dagger\mathcal{F}_j^*$ ,  ${}^\dagger\mathcal{F}_{\langle J\rangle}^*$ ,  ${}^\dagger\mathcal{F}_J^*$  — considered in Example 5.1, (vii), are also *Kummer-blind*.

**Remark 5.1.4.** The various *functorial reconstruction algorithms for number fields* discussed in Example 5.1 are based on the technique of **Belyi cuspidalization**, as applied in the theory of [AbsTopIII], §1. At a more concrete level, this theory of [AbsTopIII], §1, may be thought of revolving around the point of view that

*elements of number fields may be expressed geometrically by means of Belyi maps.*

Moreover, if one thinks of such elements of number fields as “*analytic functions*”, then the remainder of the theory of [AbsTopIII] [cf., especially, [AbsTopIII], §5] may be thought of as a sort of theory of

“**analytic continuation**” of the “*analytic functions*” constituted by elements of number fields in the context of the various **logarithm maps** at the various localizations of these number fields.

This point of view is very much in line with the points of view discussed in Remarks 4.3.2, 4.3.3. Moreover, the geometric representation of elements of number fields via **Belyi maps** [i.e., whose existence may be regarded as a reflection of the *hyperbolic* nature of the projective line minus three points] is reminiscent of — indeed, may perhaps be regarded as an *arithmetic analogue* of — the “categories of **hyperbolic analytic continuations**”, i.e., of copies of the **upper half-plane** regarded as equipped with their natural **hyperbolic metrics**, discussed in the “Motivating Example” given in the Introduction to [GeoAnbd]. Here, it is perhaps of interest to note that the *inequalities* “ $\leq 1$ ” satisfied by the *derivatives* [i.e., with respect to the respective Poincaré metrics] of the holomorphic maps that appear in this “Motivating Example” in [GeoAnbd] are reminiscent of the *monotonically decreasing* nature of the various “*degrees*” — i.e., over  $\mathbb{Q}$  of the *ramification locus* of the endomorphisms of the projective line over  $\mathbb{Q}$  — that appear in the construction of Belyi maps [where we recall that this monotonic decreasing of degrees is the key observation that allows one to obtain Belyi maps which are *unramified* over the projective line minus three points].

**Remark 5.1.5.** Although the phenomenon of  $\kappa$ -sol-conjugate synchronization discussed in the final portion of Example 5.1, (i), will *not play as central a role* in the present series of papers as the *conjugate synchronization of local Galois groups* that will be discussed in [IUTchII], [IUTchIII], it has the following *interesting consequence*:

<!-- page 133 -->
### The Kummer theory of

“ $(\pi_1^{\text{rat}}(\dagger\mathcal{D}^\circledast) \twoheadrightarrow) \pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^\circledast) \curvearrowright {}^\dagger\mathbb{M}_{\infty^\kappa}^\circledast$ ”, “ ${}^\dagger\mathbb{M}_{\text{mod}}^\circledast$ ”, “ $\pi_1^{\kappa\text{-sol}}(\dagger\mathcal{D}^\circledast) \curvearrowright {}^\dagger\mathbb{M}_{\text{sol}}^\circledast$ ”  
— i.e., of the *abstract analogues* of “ $_{\infty}\kappa\text{-coric functions}$ ”, “ $F_{\text{mod}}^\times$ ”, and “ $F_{\text{sol}}^\times$ ” as in Remark 3.1.7, (iii) — that was discussed in Example 5.1, (v), may be performed in a fashion that is **compatible without any conjugacy indeterminacies** with the **poly-action** of  $(\text{Aut}^{SL}(\dagger\mathcal{D}^\circledast) \twoheadrightarrow) \mathbb{F}_l^*$ .

Here, we pause, however, to make the following *observation*: At first glance, it may appear as though the analogue obtained by Uchida of the Neukirch-Uchida theorem for *maximal solvable quotients* of absolute Galois groups of number fields [reviewed, for instance, in [GlSol], §3] — or, perhaps, some future *mono-anabelian* version of this result of Uchida — may be applied, in the context of the “ $\kappa$ -sol-Kummer theory” just discussed, to **reconstruct the ring structure** on the number fields involved [i.e., in the fashion of Example 5.1, (v)]. In fact, however,

such a “**solvable-Uchida-type**” reconstruction is, in effect, **meaningless** from the point of view of the theory of the present series of papers since it is **fundamentally incompatible** with the **localization** operations that occur in the structure of a  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge theater}$  — cf. the discussion of Remarks 4.3.1, 4.3.2.

Indeed, such a compatibility with localization would imply that the reconstruction of the ring structure may somehow be “*restricted*” to the absolute Galois groups of completions at nonarchimedean primes of a number field, i.e., in *contradiction* to the well-known fact that absolute Galois groups of such completions at nonarchimedean primes admit automorphisms that *do not arise from field automorphisms* [cf., e.g., [NSW], the Closing Remark preceding Theorem 12.2.7]. Finally, we note that this *incompatibility* of “solvable-Uchida-type” reconstructions of ring structures with the theory of the present series of papers is also interesting in the context of the point of view discussed in Remark 5.1.4: Suppose, for instance, that it was the case that the *outer action of the absolute Galois group of a number field* on the geometric fundamental group of a hyperbolic curve over the number field in fact *factors* through the *maximal solvable quotient* of the absolute Galois group. Then it is conceivable that some sort of version of the mono-anabelian theory of [AbsTopIII], §1, for *extensions* of such a maximal solvable quotient by the geometric fundamental group under consideration could be applied in the theory of the present series of papers to give a *reconstruction of the ring structure* of a number field that only requires the use of such *extensions* and is, moreover, *compatible* with the localization operations that occur in the various types of “*Hodge theaters*” that appear in the theory of the present series of papers — a state of affairs that would be **fundamentally at odds** with a *quite essential portion* of the “**spirit**” of the theory of the present series of papers, namely, the point of view of “**dismantling the two underlying combinatorial dimensions of a ring**”. In fact, however,

the outer action referred to above does **not** admit such a “**solvable factorization**”.

Indeed, the nonexistence of such a “solvable factorization” is a formal consequence of the the *Galois injectivity* result discussed in [NodNon], Theorem C — a result that depends, in an essential way, on the theory of *Belyi maps*. Put another way,

<!-- page 134 -->
**Belyi maps** not only play the role of allowing one to perform the sort of “**arithmetic analytic continuation via Belyi cuspidalizations**” [i.e., discussed in Remark 5.1.4] that is of central importance in the theory of the present series of papers, but also play the role of assuring one that such “arithmetic analytic continuations” **cannot be extended** to the case of *extensions* associated to “**solvable factorizations**” of outer actions of the sort just discussed.

### Definition 5.2.

(i) We define a *holomorphic Frobenioid-prime-strip*, or  *$\mathcal{F}$ -prime-strip*, [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^\dagger \mathfrak{F} = \{{}^\dagger \mathcal{F}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$$

that satisfies the following conditions: (a) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , then  ${}^\dagger \mathcal{F}_{\underline{v}}$  is a *category*  ${}^\dagger \mathcal{C}_{\underline{v}}$  which admits an equivalence of categories  ${}^\dagger \mathcal{C}_{\underline{v}} \xrightarrow{\sim} \mathcal{C}_{\underline{v}}$  [where  $\mathcal{C}_{\underline{v}}$  is as in Examples 3.2, (iii); 3.3, (i)]; (b) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , then  ${}^\dagger \mathcal{F}_{\underline{v}} = ({}^\dagger \mathcal{C}_{\underline{v}}, {}^\dagger \mathcal{D}_{\underline{v}}, {}^\dagger \kappa_{\underline{v}})$  is a *collection of data* consisting of a category, an Aut-holomorphic orbispace, and a Kummer structure such that there exists an isomorphism of collections of data  ${}^\dagger \mathcal{F}_{\underline{v}} \xrightarrow{\sim} \underline{\mathcal{F}}_{\underline{v}} = (\mathcal{C}_{\underline{v}}, \mathcal{D}_{\underline{v}}, \kappa_{\underline{v}})$  [where  $\underline{\mathcal{F}}_{\underline{v}}$  is as in Example 3.4, (i)].

(ii) We define a *mono-analytic Frobenioid-prime-strip*, or  $\mathcal{F}^+$ -prime-strip, [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^\dagger \mathfrak{F}^+ = \{{}^\dagger \mathcal{F}_{\underline{v}}^+\}_{\underline{v} \in \underline{\mathbb{V}}}$$

that satisfies the following conditions: (a) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ , then  ${}^\dagger \mathcal{F}_{\underline{v}}^+$  is a *split Frobenioid*, whose underlying Frobenioid we denote by  ${}^\dagger \mathcal{C}_{\underline{v}}^+$ , which admits an isomorphism  ${}^\dagger \mathcal{F}_{\underline{v}}^+ \xrightarrow{\sim} \mathcal{F}_{\underline{v}}^+$  [where  $\mathcal{F}_{\underline{v}}^+$  is as in Examples 3.2, (v); 3.3, (i)]; (b) if  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , then  ${}^\dagger \mathcal{F}_{\underline{v}}^+$  is a triple of data, consisting of a Frobenioid  ${}^\dagger \mathcal{C}_{\underline{v}}^+$ , an object of  $\mathbb{TM}^+$ , and a splitting of the Frobenioid, such that there exists an isomorphism of collections of data  ${}^\dagger \mathcal{F}_{\underline{v}}^+ \xrightarrow{\sim} \mathcal{F}_{\underline{v}}^+$  [where  $\mathcal{F}_{\underline{v}}^+$  is as in Example 3.4, (ii)].

(iii) A *morphism of  $\mathcal{F}$ - (respectively,  $\mathcal{F}^+$ -) prime-strips* is defined to be a collection of isomorphisms, indexed by  $\underline{\mathbb{V}}$ , between the various constituent objects of the prime-strips. Following the conventions of §0, one thus has notions of *capsules of  $\mathcal{F}$ - (respectively,  $\mathcal{F}^+$ -) and morphisms of capsules of  $\mathcal{F}$ - (respectively,  $\mathcal{F}^+$ -) prime-strips*.

(iv) We define a *globally realified mono-analytic Frobenioid-prime-strip*, or  $\mathcal{F}^{\||}$ -prime-strip, [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^\dagger \mathfrak{F}^{\||} = ({}^\dagger \mathcal{C}^{\||}, \text{Prime}({}^\dagger \mathcal{C}^{\||}) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger \mathfrak{F}^+, \{{}^\dagger \rho_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}})$$

that satisfies the following conditions: (a)  ${}^\dagger \mathcal{C}^{\||}$  is a category [which is, in fact, equipped with a Frobenioid structure] that is isomorphic to the category  $\mathcal{C}_{\text{mod}}^{\||}$  of

<!-- page 135 -->
Example 3.5, (i); (b) “Prime(−)” is defined as in the discussion of Example 3.5, (i); (c)  $\text{Prime}(\dagger\mathcal{C}^{\perp}) \xrightarrow{\sim} \mathbb{V}$  is a bijection of sets; (d)  ${}^{\dagger}\mathfrak{F}^{\perp} = \{{}^{\dagger}\mathcal{F}_{\underline{v}}^{\perp}\}_{\underline{v} \in \mathbb{V}}$  is an  $\mathcal{F}^{\perp}$ -prime-strip; (e)  ${}^{\dagger}\rho_{\underline{v}} : \Phi_{\dagger\mathcal{C}^{\perp}, v} \xrightarrow{\sim} \Phi_{\dagger\mathcal{C}_{\underline{v}}^{\perp}}^{\text{rlf}}$ , where “ $\Phi_{\dagger\mathcal{C}^{\perp}, v}$ ” and “ $\Phi_{\dagger\mathcal{C}_{\underline{v}}^{\perp}}^{\text{rlf}}$ ” are defined as in the discussion of Example 3.5, (i), is an isomorphism of topological monoids [both of which are, in fact, isomorphic to  $\mathbb{R}_{\geq 0}$ ]; (f) the collection of data in the above display is *isomorphic to the collection of data*  $\mathfrak{F}_{\text{mod}}^{\perp}$  of Example 3.5, (ii). A *morphism of  $\mathcal{F}^{\perp}$ -prime-strips* is defined to be an isomorphism between collections of data as discussed above. Following the conventions of §0, one thus has notions of *capsules of  $\mathcal{F}^{\perp}$ -prime-strips* and *morphisms of capsules of  $\mathcal{F}^{\perp}$ -prime-strips*.

(v) Let  ${}^{\dagger}\mathfrak{D} = \{{}^{\dagger}\mathcal{D}_{\underline{w}}\}_{\underline{w} \in \mathbb{V}}$  be a  $\mathcal{D}$ -prime-strip,  $\underline{v} \in \mathbb{V}^{\text{non}}$ . Write  $v \in \mathbb{V}_{\text{mod}}$  for the valuation determined by  $\underline{v}$ . Then [cf. the discussion of Example 5.1, (i); Remark 3.1.7, (i)] one may construct *group-theoretically* from  $\pi_1({}^{\dagger}\mathcal{D}_{\underline{v}})$ , in a functorial fashion, a *profinite group* corresponding to “ $C_v$ ” [cf. the algorithms of [AbsTopII], Corollary 3.3, (i), which are applicable in light of [AbsTopI], Example 4.8; [AbsTopIII], Theorem 1.9], which contains  $\pi_1({}^{\dagger}\mathcal{D}_{\underline{v}})$  as an *open subgroup*; we write  ${}^{\dagger}\mathcal{D}_v$  for  $\mathcal{B}(-)^0$  of this profinite group, so we obtain a *natural morphism*

$${}^{\dagger}\mathcal{D}_{\underline{v}} \rightarrow {}^{\dagger}\mathcal{D}_v$$

— i.e., a “category-theoretic version” of the natural morphism of hyperbolic orbicurves  $\underline{X}_{\underline{v}} = \underline{X}_K \times_K K_{\underline{v}} \rightarrow C_v$  if  $\underline{v} \in \mathbb{V}^{\text{bad}}$ , or  $\underline{X}_{\overrightarrow{v}} = \underline{X}_{\overrightarrow{K}} \times_K K_{\underline{v}} \rightarrow C_v$  if  $\underline{v} \in \mathbb{V}^{\text{good}}$ . Next, let us observe [cf. Remark 3.1.7, (i); the construction of the *Belyi cuspidalizations* of [AbsTopIII], Theorem 1.9, (a), and of the *field* “ $K_{Z_{\text{NF}}}^{\times}$ ” of [AbsTopIII], Theorem 1.9, (d), (e)] that one may construct *group-theoretically* from  $\pi_1({}^{\dagger}\mathcal{D}_{\underline{v}})$ , in a functorial fashion, an isomorphism

$$\pi_1^{\text{rat}}({}^{\dagger}\mathcal{D}_v) \quad (\rightarrow \pi_1({}^{\dagger}\mathcal{D}_v))$$

of the *étale fundamental group* [i.e., equipped with its natural surjection to  $\pi_1({}^{\dagger}\mathcal{D}_v)$ ] and well-defined up to inner automorphisms determined by elements of the kernel of this natural surjection] of the scheme obtained by *base-changing to  $(F_{\text{mod}})_v$  the generic point of  $C_{F_{\text{mod}}}$* . Next, let us recall [cf. [AbsTopIII], Corollary 1.10, (b), (c), (d), (d')] that one may construct *group-theoretically* from  $\pi_1({}^{\dagger}\mathcal{D}_{\underline{v}})$ , in a functorial fashion, an *ind-topological monoid* [which is naturally isomorphic to  $\mathcal{O}_{F_{\underline{v}}}^{\geq}$ ]

$$\mathbb{M}_v({}^{\dagger}\mathcal{D}_{\underline{v}})$$

equipped with its natural  $\pi_1({}^{\dagger}\mathcal{D}_v)$ -action, as well as isomorphs of the *pseudomonoids of  $\kappa$ -,  $\infty\kappa$ -, and  $\infty\kappa \times$ -coric rational functions* associated to  $C_v$  [cf. the discussion of Remark 3.1.7, (i), (ii); [AbsTopII], Corollary 3.3, (iii), which is applicable in light of [AbsTopI], Example 4.8; [AbsTopIII], Theorem 1.9, (a), (d), (e); [AbsTopIII], Corollary 1.10, (d), (d')] — which we shall denote

$$\mathbb{M}_{\kappa v}({}^{\dagger}\mathcal{D}_{\underline{v}}), \quad \mathbb{M}_{\infty\kappa v}({}^{\dagger}\mathcal{D}_{\underline{v}}), \quad \mathbb{M}_{\infty\kappa \times v}({}^{\dagger}\mathcal{D}_{\underline{v}})$$

— equipped with their *natural  $\pi_1^{\text{rat}}({}^{\dagger}\mathcal{D}_v)$ -actions*. Thus,  $\mathbb{M}_{\kappa v}({}^{\dagger}\mathcal{D}_{\underline{v}})$  may be identified with the subset of  $\pi_1^{\text{rat}}({}^{\dagger}\mathcal{D}_v)$ -*invariants* of  $\mathbb{M}_{\infty\kappa v}({}^{\dagger}\mathcal{D}_{\underline{v}})$ , and [if we use the

<!-- page 136 -->
superscript “ $\times$ ” to denote the subset of invertible elements of a pseudo-monoid, then]  $\mathbb{M}_v^{(\dagger \mathcal{D}_{\underline{v}})} \times$  may be identified with  $\mathbb{M}_{\infty \kappa \times v}^{(\dagger \mathcal{D}_{\underline{v}})} \times$ .

(vi) We continue to use the notation of (v). Suppose further that  ${}^\dagger \mathfrak{F} = \{\{}^\dagger \mathcal{F}_{\underline{w}}\}_{\underline{w} \in \mathbb{V}}$  is an  $\mathcal{F}$ -prime-strip whose associated  $\mathcal{D}$ -prime-strip [cf. Remark 5.2.1, (i), below] is equal to  ${}^\dagger \mathfrak{D} = \{\{}^\dagger \mathcal{D}_{\underline{w}}\}_{\underline{w} \in \mathbb{V}}$ . Let

$$\pi_1({}^\dagger \mathcal{D}_v) \curvearrowright {}^\dagger \mathbb{M}_v$$

be an *ind-topological monoid* equipped with a continuous action by  $\pi_1({}^\dagger \mathcal{D}_v)$  that is *isomorphic* [i.e., as an ind-topological monoid equipped with a continuous action by  $\pi_1({}^\dagger \mathcal{D}_v)$ ] to the pair  $\pi_1({}^\dagger \mathcal{D}_v) \curvearrowright \mathbb{M}_v({}^\dagger \mathcal{D}_{\underline{v}})$  constructed in (v). One may regard such a pair  $\pi_1({}^\dagger \mathcal{D}_v) \curvearrowright {}^\dagger \mathbb{M}_v$  as being *related to the Frobenioid  ${}^\dagger \mathcal{F}_{\underline{v}}$*  [cf. (i), (a)] via the *unique isomorphism* corresponding to the *identity automorphism* of  ${}^\dagger \mathfrak{D} = \{\{}^\dagger \mathcal{D}_{\underline{w}}\}_{\underline{w} \in \mathbb{V}}$  [cf. Corollary 5.3, (ii), below] between  ${}^\dagger \mathcal{F}_{\underline{v}}$  and the  $p_{\underline{v}}$ -adic Frobenioid determined [cf. Remark 3.3.2] by the pair

$$\pi_1({}^\dagger \mathcal{D}_{\underline{v}}) \curvearrowright {}^\dagger \mathbb{M}_v$$

obtained by *restricting* the action of the pair  $\pi_1({}^\dagger \mathcal{D}_v) \curvearrowright {}^\dagger \mathbb{M}_v$  to the *open subgroup*  $\pi_1({}^\dagger \mathcal{D}_{\underline{v}}) \subseteq \pi_1({}^\dagger \mathcal{D}_v)$  [cf. (v)]. We shall refer to a pair [i.e., consisting of a *pseudo-monoid* equipped with a continuous action by  $\pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v)$ ]

$$\pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v) \curvearrowright {}^\dagger \mathbb{M}_{\infty \kappa v} \quad (\text{respectively, } \pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v) \curvearrowright {}^\dagger \mathbb{M}_{\infty \kappa \times v})$$

as an  $\infty \kappa$ -coric (respectively,  $\infty \kappa \times$ -coric) *structure* on  ${}^\dagger \mathcal{F}_{\underline{v}}$  if it is isomorphic [i.e., as a pair consisting of a *pseudo-monoid* equipped with a continuous action by  $\pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v)$ ] to the pair

$$\pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v) \curvearrowright \mathbb{M}_{\infty \kappa v}({}^\dagger \mathcal{D}_{\underline{v}}) \quad (\text{respectively, } \pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v) \curvearrowright \mathbb{M}_{\infty \kappa \times v}({}^\dagger \mathcal{D}_{\underline{v}}))$$

of (v). Suppose that we have been given such an  $\infty \kappa$ -coric (respectively,  $\infty \kappa \times$ -coric) *structure* on  ${}^\dagger \mathcal{F}_{\underline{v}}$ . In the following, we shall use the notational convention “ $\boldsymbol{\mu}_{\widehat{\mathbb{Z}}}((-))$ ” introduced in Example 5.1, (v). Also, let us write  $\boldsymbol{\mu}_{\widehat{\mathbb{Z}}}^{\Theta}(\pi_1({}^\dagger \mathcal{D}_{\underline{v}}))$  for the *cyclotome* “ $\boldsymbol{\mu}_{\widehat{\mathbb{Z}}}(\Pi(-))$ ” of [AbsTopIII], Theorem 1.9, which we think of as being applied “*via the  $\Theta$ -approach*” [cf. Remark 3.1.2] to  $\pi_1({}^\dagger \mathcal{D}_{\underline{v}})$ . Then let us *observe* that  $\mathbb{M}_{\infty \kappa v}({}^\dagger \mathcal{D}_{\underline{v}})$  (respectively,  $\mathbb{M}_{\infty \kappa \times v}({}^\dagger \mathcal{D}_{\underline{v}})$ ) is, in effect, *constructed* [cf. [AbsTopIII], Theorem 1.9, (d)] as a *subset* of

$$\lim_{H \rightarrow} H^1(H, \boldsymbol{\mu}_{\widehat{\mathbb{Z}}}^{\Theta}(\pi_1({}^\dagger \mathcal{D}_{\underline{v}})))$$

— where  $H$  ranges over the open subgroups of  $\pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v)$ . On the other hand, consideration of *Kummer classes* [i.e., of the action of  $\pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v)$  on  $N$ -th roots of elements, for positive integers  $N$ ] yields a *natural injection* of  ${}^\dagger \mathbb{M}_{\infty \kappa v}$  (respectively,  ${}^\dagger \mathbb{M}_{\infty \kappa \times v}$ ) into

$$\lim_{H \rightarrow} H^1(H, \boldsymbol{\mu}_{\widehat{\mathbb{Z}}}({}^\dagger \mathbb{M}_{\infty \kappa v})) \quad (\text{respectively, } \lim_{H \rightarrow} H^1(H, \boldsymbol{\mu}_{\widehat{\mathbb{Z}}}({}^\dagger \mathbb{M}_{\infty \kappa \times v})))$$

— where  $H$  ranges over the open subgroups of  $\pi_1^{\text{rat}}({}^\dagger \mathcal{D}_v)$ , and we observe that the asserted *injectivity* follows immediately from the corresponding injectivity in the

<!-- page 137 -->
case of  $\mathbb{M}_{\infty\kappa v}(\dagger\mathcal{D}_v)$  (respectively,  $\mathbb{M}_{\infty\kappa\times v}(\dagger\mathcal{D}_v)$ ). In particular, it follows immediately [cf. the discussion of Example 5.1, (v)], by considering *divisors of zeroes and poles* [cf. the definition of a “ $\kappa$ -coric function” given in Remark 3.1.7, (i)] associated to Kummer classes of rational functions as in [AbsTopIII], Proposition 1.6, (iii), from the elementary observation that, relative to the natural inclusion  $\mathbb{Q} \hookrightarrow \widehat{\mathbb{Z}} \otimes \mathbb{Q}$ ,

$$\mathbb{Q}_{>0} \bigcap \widehat{\mathbb{Z}}^\times = \{1\}$$

that there exists a **unique isomorphism of cyclotomes**

$$\mu_{\widehat{\mathbb{Z}}}^\Theta(\pi_1(\dagger\mathcal{D}_v)) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}^{(\dagger}\mathbb{M}_{\infty\kappa v}) \quad (\text{respectively, } \mu_{\widehat{\mathbb{Z}}}^\Theta(\pi_1(\dagger\mathcal{D}_v)) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}^{(\dagger}\mathbb{M}_{\infty\kappa\times v}))$$

such that the resulting isomorphism between direct limits of cohomology modules as considered above induces an **isomorphism**

$$\mathbb{M}_{\infty\kappa v}(\dagger\mathcal{D}_v) \xrightarrow{\sim} {}^{\dagger}\mathbb{M}_{\infty\kappa v} \quad (\text{respectively, } \mathbb{M}_{\infty\kappa\times v}(\dagger\mathcal{D}_v) \xrightarrow{\sim} {}^{\dagger}\mathbb{M}_{\infty\kappa\times v})$$

[i.e., of *pseudo-monoids* equipped with continuous actions by  $\pi_1^{\text{rat}}(\dagger\mathcal{D}_v)$ ]. In a similar vein, it follows immediately from the theory summarized in [AbsTopIII], Corollary 1.10, (d), (d'), that there exists a **unique isomorphism of cyclotomes**

$$\mu_{\widehat{\mathbb{Z}}}^\Theta(\pi_1(\dagger\mathcal{D}_v)) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}^{(\dagger}\mathbb{M}_v)$$

such that the resulting isomorphism between direct limits of cohomology modules induces an **isomorphism**

$$\mathbb{M}_v(\dagger\mathcal{D}_v) \xrightarrow{\sim} {}^{\dagger}\mathbb{M}_v$$

[i.e., of monoids equipped with continuous actions by  $\pi_1(\dagger\mathcal{D}_v)$ ]. In particular, it follows immediately from the above discussion that

 ${}^{\dagger}\mathcal{F}_v$  always admits an  $\infty\kappa$ -coric (respectively,  $\infty\kappa\times$ -coric) structure, which is, moreover, *unique* up to a *uniquely determined isomorphism* [i.e., of *pseudo-monoids* equipped with continuous actions by  $\pi_1^{\text{rat}}(\dagger\mathcal{D}_v)$ ].

Thus, in the following, we shall regard, *without further notice*, this uniquely determined  $\infty\kappa$ -coric (respectively,  $\infty\kappa\times$ -coric) structure on  ${}^{\dagger}\mathcal{F}_v$  as a collection of data that is *naturally associated to*  ${}^{\dagger}\mathcal{F}_v$ . Here, we observe that the various isomorphisms of the last few displays allow one to regard the pseudo-monoids  ${}^{\dagger}\mathbb{M}_{\infty\kappa v}$ ,  ${}^{\dagger}\mathbb{M}_{\infty\kappa\times v}$  as being *related to the Frobenioid*  ${}^{\dagger}\mathcal{F}_v$  via  ${}^{\dagger}\mathbb{M}_v$  [cf. the discussion at the beginning of the present (vi) concerning the relationship between  ${}^{\dagger}\mathbb{M}_v$  and  ${}^{\dagger}\mathcal{F}_v$ ] and the morphisms

$${}^{\dagger}\mathbb{M}_{\infty\kappa v} \hookrightarrow {}^{\dagger}\mathbb{M}_{\infty\kappa\times v}, \quad {}^{\dagger}\mathbb{M}_{\infty\kappa v}^{\times} \hookrightarrow {}^{\dagger}\mathbb{M}_{\infty\kappa\times v}^{\times} \xrightarrow{\sim} {}^{\dagger}\mathbb{M}_v^{\times}$$

induced by the various isomorphisms of the last few displays, together with the corresponding inclusions/equalities

$$\mathbb{M}_{\infty\kappa v}(\dagger\mathcal{D}_v) \subseteq \mathbb{M}_{\infty\kappa\times v}(\dagger\mathcal{D}_v),$$

$$\mathbb{M}_{\infty\kappa v}(\dagger\mathcal{D}_v)^{\times} \subseteq \mathbb{M}_{\infty\kappa\times v}(\dagger\mathcal{D}_v)^{\times} = \mathbb{M}_v(\dagger\mathcal{D}_v)^{\times}$$

<!-- page 138 -->
[cf. the discussion at the end of (v)]. Also, we shall write

$${}^\dagger\mathbb{M}_{\kappa v} \subseteq {}^\dagger\mathbb{M}_{\infty \kappa v}$$

for the “sub-pseudo-monoid” of  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v)$ -*invariants*. In this context, we observe further that it follows immediately from the discussion of Remark 3.1.7, (i), (ii) [cf. also [AbsTopII], Corollary 3.3, (iii), which is applicable in light of [AbsTopI], Example 4.8], and the theory summarized in [AbsTopIII], Theorem 1.9 [cf., especially, [AbsTopIII], Theorem 1.9, (a), (d), (e)], and [AbsTopIII], Corollary 1.10, (h), that

any  $\infty \kappa \times$ -coric structure  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v) \curvearrowright {}^\dagger\mathbb{M}_{\infty \kappa \times v}$  on  ${}^\dagger\mathcal{F}_{\underline{v}}$  determines an associated  $\infty \kappa$ -coric structure

$$\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v) \curvearrowright {}^\dagger\mathbb{M}_{\infty \kappa v} \subseteq {}^\dagger\mathbb{M}_{\infty \kappa \times v}$$

by considering the subset of elements for which the **restriction** of the associated **Kummer class** [as in the above discussion] to some [or, equivalently, every — cf. Remark 5.2.3 below] subgroup of  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v)$  that corresponds to an open subgroup of the **decomposition group** of some **strictly critical** point of  $C_v$  determines a **torsion element**  $\in {}^\dagger\mathbb{M}_v^\times \xrightarrow{{}^\dagger\mathbb{M}_{\infty \kappa \times v}^\times}$  [i.e., corresponds to a root of unity],

and, moreover, that

the operation of **restricting Kummer classes** [as in the above discussion] arising from  ${}^\dagger\mathbb{M}_{\kappa v} \subseteq {}^\dagger\mathbb{M}_{\infty \kappa v}$  to subgroups of  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v)$  that correspond to **decomposition groups** of **non-critical**  $(F_{\text{mod}})_v$ -valued points of  $C_v$  yields a functorial algorithm for **reconstructing** the *submonoid* of  $\pi_1({}^\dagger\mathcal{D}_v)$ -*invariants* of  ${}^\dagger\mathbb{M}_v^{\text{gp}}$  [where the superscript “gp” denotes the groupification], together with the **ind-topological field** structure on the union of this monoid with  $\{0\}$ , from the  $\infty \kappa$ -coric structure  ${}^\dagger\mathbb{M}_{\infty \kappa v}$  associated to  ${}^\dagger\mathcal{F}_{\underline{v}}$ .

A similar statement to the statement of the last display holds, if one replaces the phrase “ $(F_{\text{mod}})_v$ -valued points” by the phrase “ $\overline{F}_{\underline{v}}$ -valued points” and the phrase “*submonoid* of  $\pi_1({}^\dagger\mathcal{D}_v)$ -invariants of  ${}^\dagger\mathbb{M}_v^{\text{gp}}$ ” by the phrase “*pair*  $\pi_1({}^\dagger\mathcal{D}_v) \curvearrowright {}^\dagger\mathbb{M}_v^{\text{gp}}$ ”.

(vii) Let  ${}^\dagger\mathfrak{D} = \{{}^\dagger\mathcal{D}_{\underline{w}}\}_{\underline{w} \in \mathbb{V}}$  be a  $\mathcal{D}$ -prime-strip,  $\underline{v} \in \mathbb{V}^{\text{arc}}$ . Write  $v \in \mathbb{V}_{\text{mod}}$  for the valuation determined by  $\underline{v}$ . Then [cf. the discussion of Example 5.1, (i); Remark 3.1.7, (i)] one may construct *algorithmically* from the Aut-holomorphic space  ${}^\dagger\mathcal{D}_{\underline{v}}$ , in a functorial fashion, an Aut-holomorphic orbispace  ${}^\dagger\mathcal{D}_v$  corresponding to “ $C_v$ ” [cf. the algorithms of [AbsTopIII], Corollary 2.7, (a)], together with a *natural morphism*

$${}^\dagger\mathcal{D}_{\underline{v}} \rightarrow {}^\dagger\mathcal{D}_v$$

— i.e., an “Aut-holomorphic orbispace version” of the natural morphism of hyperbolic orbicurves  $\overline{X}_{\underline{v}} \stackrel{\text{def}}{=} \overline{X}_K \times_K K_{\underline{v}} \rightarrow C_v \times_{(F_{\text{mod}})_v} K_{\underline{v}}$ . Here, we observe [cf. the fact that  $C_K$  is a  $\bar{K}$ -core; [AbsTopIII], Corollary 2.3] that one has a *natural isomorphism*

$$\text{Aut}({}^\dagger\mathcal{D}_v) \xrightarrow{\sim} \text{Gal}(K_{\underline{v}}/(F_{\text{mod}})_v) (\hookrightarrow \mathbb{Z}/2\mathbb{Z})$$

<!-- page 139 -->
— i.e., obtained by considering whether an automorphism of  ${}^\dagger\mathcal{D}_v$  is *holomorphic* or *anti-holomorphic* — from the group of automorphisms of the Aut-holomorphic orbispace  ${}^\dagger\mathcal{D}_v$  onto the Galois group  $\text{Gal}(K_{\underline{v}}/(F_{\text{mod}})_v)$ . Write

$${}^\dagger\mathcal{D}_v^{\text{rat}} \rightarrow {}^\dagger\mathcal{D}_v$$

for the projective system of Aut-holomorphic orbispaces that arise as *universal covering spaces* of “*co-finite*” open sub-orbispaces of  ${}^\dagger\mathcal{D}_v$  [i.e., open sub-orbispaces determined by forming complements of finite sets of points of the underlying topological orbispace of  ${}^\dagger\mathcal{D}_v$ ] that contain *every strictly critical point* [cf. Remark 3.1.7, (i)], as well as every point that is *not an NF-point* [cf. Remark 3.4.3, (ii)], of  ${}^\dagger\mathcal{D}_v$ . Thus,  ${}^\dagger\mathcal{D}_v^{\text{rat}}$  is *well-defined* up to the action of *deck transformations* over  ${}^\dagger\mathcal{D}_v$  [cf. the *countability* of the set of *NF-points* of  ${}^\dagger\mathcal{D}_v$ ; the discussion of *compatible systems of basepoints* at the end of Remark 2.5.3, (i)]. Next, let us recall the *complex archimedean topological field*  $\bar{\mathcal{A}}_{{}^\dagger\mathcal{D}_v}$  [cf. the discussion of Example 3.4, (i), as well as Definition 3.6, (b); the discussion of (i) of the present Definition 5.2]. Write  $\text{Aut}(\bar{\mathcal{A}}_{{}^\dagger\mathcal{D}_v})$  for the group of automorphisms ( $\cong \mathbb{Z}/2\mathbb{Z}$ ) of the topological field  $\bar{\mathcal{A}}_{{}^\dagger\mathcal{D}_v}$ . Observe that it follows immediately from the construction of  $\bar{\mathcal{A}}_{{}^\dagger\mathcal{D}_v}$  in [AbsTopIII], Corollary 2.7, (e), that  $\bar{\mathcal{A}}_{{}^\dagger\mathcal{D}_v}$  is equipped with a *natural Aut-holomorphic structure* [cf. [AbsTopIII], Definition 4.1, (i)], as well as with a *tautological co-holomorphicization* [cf. [AbsTopIII], Definition 2.1, (iv); [AbsTopIII], Proposition 2.6, (a)] with  ${}^\dagger\mathcal{D}_v$ . Write

$$\mathbb{M}_v({}^\dagger\mathcal{D}_v) \subseteq \bar{\mathcal{A}}_{{}^\dagger\mathcal{D}_v}$$

for the topological submonoid consisting of nonzero elements of norm  $\leq 1$  [i.e., “ $\mathcal{O}_{\mathbb{C}}^\geq$ ”]. Thus,  $\bar{\mathcal{A}}_{{}^\dagger\mathcal{D}_v}$  may be identified with the union with  $\{0\}$  of the groupification  $\mathbb{M}_v({}^\dagger\mathcal{D}_v)^{\text{sp}}$ . Moreover, the *pseudo-monoids of  $\kappa$ -,  $\infty\kappa$ -, and  $\infty\kappa\times$ -coric rational functions* associated to  $C_v$  [cf. the discussion of Remark 3.1.7, (i), (ii)] may be represented, via *algorithmic constructions* [cf. [AbsTopIII], Corollary 2.7, (b)], as pseudo-monoids of “*meromorphic functions*”

$$\mathbb{M}_{\kappa v}({}^\dagger\mathcal{D}_v), \quad \mathbb{M}_{\infty\kappa v}({}^\dagger\mathcal{D}_v), \quad \mathbb{M}_{\infty\kappa\times v}({}^\dagger\mathcal{D}_v)$$

— i.e., as sets of morphisms of Aut-holomorphic orbispaces from [some constituent of the projective system]  ${}^\dagger\mathcal{D}_v^{\text{rat}}$  to  $\mathbb{M}_v({}^\dagger\mathcal{D}_v)^{\text{sp}}$  that are *compatible* with the *tautological co-holomorphicization* just discussed and, moreover, satisfy conditions corresponding to the conditions of the final display of Remark 3.1.7, (i). Here,  $\mathbb{M}_{\kappa v}({}^\dagger\mathcal{D}_v)$  may be identified with the subset of elements of  $\mathbb{M}_{\infty\kappa v}({}^\dagger\mathcal{D}_v)$  that *descend* to some co-finite open sub-orbispace of  ${}^\dagger\mathcal{D}_v$  and, moreover, are *equivariant* with respect to the unique embedding  $\text{Aut}({}^\dagger\mathcal{D}_v) \hookrightarrow \text{Aut}(\bar{\mathcal{A}}_{{}^\dagger\mathcal{D}_v})$ ; [if we use the superscript “ $\times$ ” to denote the subset of invertible elements of a pseudo-monoid, then]  $\mathbb{M}_v({}^\dagger\mathcal{D}_v)^\times$  may be identified with  $\mathbb{M}_{\infty\kappa\times v}({}^\dagger\mathcal{D}_v)^\times$ ; we observe that both  $\mathbb{M}_v({}^\dagger\mathcal{D}_v)^\times$  and  $\mathbb{M}_{\infty\kappa\times v}({}^\dagger\mathcal{D}_v)^\times$  are isomorphic, as abstract topological monoids, to  $\mathbb{S}^1$  [i.e., “ $\mathcal{O}_{\mathbb{C}}^\times$ ”].

(viii) We continue to use the notation of (vii). Suppose further that  ${}^\dagger\mathfrak{F} = \{{}^\dagger\mathcal{F}_{\underline{w}}\}_{\underline{w} \in \mathbb{V}}$  is an  *$\mathcal{F}$ -prime-strip* whose associated  *$\mathcal{D}$ -prime-strip* [cf. Remark 5.2.1, (i), below] is equal to  ${}^\dagger\mathfrak{D} = \{{}^\dagger\mathcal{D}_{\underline{w}}\}_{\underline{w} \in \mathbb{V}}$ . Write

$${}^\dagger\mathbb{M}_v$$

<!-- page 140 -->
for the *topological monoid* [i.e., “ $\mathcal{O}^\triangleright(\overset{\dagger}{\mathcal{C}}_v)$ ” — cf. the discussion of Example 3.4, (i); Definition 3.6, (b)] that appears as the *domain* of the *Kummer structure* portion of the data that constitutes  $\overset{\dagger}{\mathcal{F}}_v$  [cf. (i) of the present Definition 5.2]. Thus, the **Kummer structure** portion of  $\overset{\dagger}{\mathcal{F}}_v$  may be regarded as an **isomorphism of topological monoids**

$$\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v) \xrightarrow{\sim} \overset{\dagger}{\mathbb{M}}_v$$

[both of which are abstractly isomorphic to  $\mathcal{O}_{\mathbb{C}}^\triangleright$ ]. In particular, the Kummer structure determines an isomorphism of topological groups  $\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)^{\text{gp}} \xrightarrow{\sim} \overset{\dagger}{\mathbb{M}}_v^{\text{gp}}$  [both of which are abstractly isomorphic to  $\mathbb{C}^\times$ ], hence also a *natural action* of  $\text{Aut}(\overline{\mathcal{A}}_{\overset{\dagger}{\mathcal{D}}_v})$  on  $\overset{\dagger}{\mathbb{M}}_v^{\text{gp}}$ . Next, let us observe that the *pseudo-monoid of  $\infty\kappa$ - (respectively,  $\infty\kappa\times$ -) coric rational functions* associated to  $C_v$  [cf. the discussion of Remark 3.1.7, (i), (ii)] may be represented, via *algorithmic constructions* [cf. [AbsTopIII], Corollary 2.7, (b)], as the pseudo-monoid of “*meromorphic functions*”

$$\overset{\dagger}{\mathbb{M}}_{\infty\kappa v} \quad (\text{respectively, } \overset{\dagger}{\mathbb{M}}_{\infty\kappa\times v})$$

by considering the set of maps from [some constituent of the projective system]  $\overset{\dagger}{\mathcal{D}}_v^{\text{rat}}$  to

$$\overset{\dagger}{\mathbb{M}}_v^{\text{gp}}$$

that satisfy the following condition: the map from [some constituent of the projective system]  $\overset{\dagger}{\mathcal{D}}_v^{\text{rat}}$  to  $\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)^{\text{gp}}$  obtained by *composing* the given map with the inverse of [the result of applying “gp” to] the **Kummer structure isomorphism**  $\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v) \xrightarrow{\sim} \overset{\dagger}{\mathbb{M}}_v$  determines an element of the pseudo-monoid  $\mathbb{M}_{\infty\kappa v}(\overset{\dagger}{\mathcal{D}}_v)$  (respectively,  $\mathbb{M}_{\infty\kappa\times v}(\overset{\dagger}{\mathcal{D}}_v)$ ) discussed in (vii) above. We shall refer to

$$\overset{\dagger}{\mathbb{M}}_{\infty\kappa v} \quad (\text{respectively, } \overset{\dagger}{\mathbb{M}}_{\infty\kappa\times v})$$

as the [uniquely determined]  $\infty\kappa$ -coric (respectively,  $\infty\kappa\times$ -coric) structure on  $\overset{\dagger}{\mathcal{F}}_v$  and write

$$\overset{\dagger}{\mathbb{M}}_{\kappa v} \subseteq \overset{\dagger}{\mathbb{M}}_{\infty\kappa v}$$

for the subset of elements that *descend* to some co-finite open sub-orbispace of  $\overset{\dagger}{\mathcal{D}}_v$  and, moreover, are *equivariant* with respect to the unique embedding  $\text{Aut}(\overset{\dagger}{\mathcal{D}}_v) \hookrightarrow \text{Aut}(\overline{\mathcal{A}}_{\overset{\dagger}{\mathcal{D}}_v})$ . In the following, we shall use the notational convention “ $\mu_{\widehat{\mathbb{Z}}}((-))$ ” introduced in Example 5.1, (v). Also, let us write

$$\begin{aligned} \mu_{\widehat{\mathbb{Z}}}^{\Theta}(\overset{\dagger}{\mathcal{D}}_v) &\stackrel{\text{def}}{=} \text{Hom}(\mathbb{Q}/\mathbb{Z}, \mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)^{\text{gp}}) \\ &= \text{Hom}(\mathbb{Q}/\mathbb{Z}, \mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)^{\mu}) = \text{Hom}(\mathbb{Q}/\mathbb{Z}, \mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)^\times) \end{aligned}$$

— where  $\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)^\times \subseteq \mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)$  denotes the topological group of *units* of  $\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)$ ;  $\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)^{\mu} \subseteq \mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_v)^\times$  denotes the subgroup of *torsion elements*; we observe that the *Kummer structure isomorphism* discussed above induces a natural “**Kummer structure cyclotomic isomorphism**”  $\mu_{\widehat{\mathbb{Z}}}^{\Theta}(\overset{\dagger}{\mathcal{D}}_v) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\overset{\dagger}{\mathbb{M}}_v)$  [of profinite groups abstractly isomorphic to  $\widehat{\mathbb{Z}}$ ]; the superscript “ $\Theta$ ” may be thought of as expressing the fact that we wish to apply to “ $\mu_{\widehat{\mathbb{Z}}}^{\Theta}(-)$ ” the *interpretation via the archimedean version of the  $\Theta$ -approach*, i.e., the interpretation in terms of **cuspidal inertia**

<!-- page 141 -->
**groups**, discussed in Remark 3.4.3, (i). In this context, we observe that these cuspidal inertia groups may be interpreted as profinite completions of *subgroups* of the *group of deck transformations*

$$\pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v)$$

determined, up to inner automorphism, by the projective system of covering spaces  $\overset{\dagger}{\mathcal{D}}_v^{\text{rat}} \rightarrow \overset{\dagger}{\mathcal{D}}_v$ . Here, we observe that the pseudo-monoids  $\mathbb{M}_{\infty \kappa v}(\overset{\dagger}{\mathcal{D}}_{\underline{v}})$ ,  $\overset{\dagger}{\mathbb{M}}_{\infty \kappa v}$  (respectively,  $\mathbb{M}_{\infty \kappa \times v}(\overset{\dagger}{\mathcal{D}}_{\underline{v}})$ ,  $\overset{\dagger}{\mathbb{M}}_{\infty \kappa \times v}$ ) admit *natural  $\pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v)$ -actions* in such a way that each of the *pairs*

$$\begin{aligned} \pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v) &\\curvearrowright \mathbb{M}_{\infty \kappa v}(\overset{\dagger}{\mathcal{D}}_{\underline{v}}), \quad \pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v) \curvearrowright \overset{\dagger}{\mathbb{M}}_{\infty \kappa v} \\ (\text{respectively, } \pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v) \curvearrowright \mathbb{M}_{\infty \kappa \times v}(\overset{\dagger}{\mathcal{D}}_{\underline{v}}), \quad \pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v) \curvearrowright \overset{\dagger}{\mathbb{M}}_{\infty \kappa \times v}) \end{aligned}$$

is well-defined up to  $\pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v)$ -conjugacy. Next, let us observe that by considering the action of the various *cuspidal inertia groups* just discussed on elements of the *pseudo-monoid*  $\overset{\dagger}{\mathbb{M}}_{\infty \kappa v}$  (respectively,  $\overset{\dagger}{\mathbb{M}}_{\infty \kappa \times v}$ ) — i.e., in effect, by considering, in the fashion of [AbsTopIII], Proposition 1.6, (iii), “*local Kummer classes*” at the points that give rise to these cuspidal inertia groups — we obtain various  $\mathbb{Q}$ -multiples — i.e., corresponding to the *order of zeroes or poles* at the point that gives rise to the cuspidal inertia group under consideration — of the Kummer structure cyclotomic isomorphism  $\mu_{\mathbb{Z}}^{\Theta}(\overset{\dagger}{\mathcal{D}}_{\underline{v}}) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\overset{\dagger}{\mathbb{M}}_v)$  discussed above. In particular, relative to the *natural identification* [cf. the various definitions involved!] of  $\mu_{\widehat{\mathbb{Z}}}(\overset{\dagger}{\mathbb{M}}_v)$  with  $\mu_{\mathbb{Z}}(\overset{\dagger}{\mathbb{M}}_{\infty \kappa v})$  (respectively,  $\mu_{\mathbb{Z}}(\overset{\dagger}{\mathbb{M}}_{\infty \kappa \times v})$ ), it follows immediately [cf. the discussion of Example 5.1, (v)], by considering [i.e., in the fashion just discussed] *divisors of zeroes and poles* [cf. the definition of a “ $\kappa$ -coric function” given in Remark 3.1.7, (i)] of meromorphic functions, from the elementary observation that, relative to the natural inclusion  $\mathbb{Q} \hookrightarrow \widehat{\mathbb{Z}} \otimes \mathbb{Q}$ ,

$$\mathbb{Q}_{>0} \bigcap \widehat{\mathbb{Z}}^\times = \{1\}$$

that one may *algorithmically reconstruct* the **Kummer structure cyclotomic isomorphism**

$$\mu_{\mathbb{Z}}^{\Theta}(\overset{\dagger}{\mathcal{D}}_{\underline{v}}) \xrightarrow{\sim} \mu_{\mathbb{Z}}(\overset{\dagger}{\mathbb{M}}_{\infty \kappa v}) \quad (\text{respectively, } \mu_{\mathbb{Z}}^{\Theta}(\overset{\dagger}{\mathcal{D}}_{\underline{v}}) \xrightarrow{\sim} \mu_{\widehat{\mathbb{Z}}}(\overset{\dagger}{\mathbb{M}}_{\infty \kappa \times v}))$$

— hence also the **Kummer structure isomorphism**  $\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_{\underline{v}})^{\mu} \xrightarrow{\sim} \overset{\dagger}{\mathbb{M}}_{\infty \kappa v}^{\mu}$  (respectively,  $\mathbb{M}_v(\overset{\dagger}{\mathcal{D}}_{\underline{v}})^{\mu} \xrightarrow{\sim} \overset{\dagger}{\mathbb{M}}_{\infty \kappa \times v}^{\mu}$ ) [where the superscript “ $\mu$ ’s” denote the subgroups of *torsion elements*] — from

the **projective system of coverings of Aut-holomorphic orbispaces**  $\overset{\dagger}{\mathcal{D}}_v^{\text{rat}} \rightarrow \overset{\dagger}{\mathcal{D}}_v$ , together with the **abstract pseudo-monoid** with  $\pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v)$ -action  $\pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v) \curvearrowright \overset{\dagger}{\mathbb{M}}_{\infty \kappa v}$  (respectively,  $\pi_1^{\text{rat}}(\overset{\dagger}{\mathcal{D}}_v) \curvearrowright \overset{\dagger}{\mathbb{M}}_{\infty \kappa \times v}$ ).

Since, moreover, a *rational algebraic function* is *completely determined* by its *divisor of zeroes and poles* together with its *value at a single point*, we thus conclude that one may *algorithmically reconstruct* the **isomorphism(s) of pseudo-monoids**

<!-- page 142 -->
determined by the **Kummer structure** on  ${}^\dagger\mathcal{F}_v$  [i.e., by the *Kummer structure isomorphism*  $\mathbb{M}_v({}^\dagger\mathcal{D}_v) \xrightarrow{\sim} {}^\dagger\mathbb{M}_v$  discussed above]

$$\begin{aligned} \mathbb{M}_{\kappa v}({}^\dagger\mathcal{D}_v) &\xrightarrow{\sim} {}^\dagger\mathbb{M}_{\kappa v}, \quad \mathbb{M}_{\infty \kappa v}({}^\dagger\mathcal{D}_v) \xrightarrow{\sim} {}^\dagger\mathbb{M}_{\infty \kappa v} \\ &(\text{respectively, } \mathbb{M}_{\infty \kappa \times v}({}^\dagger\mathcal{D}_v) \xrightarrow{\sim} {}^\dagger\mathbb{M}_{\infty \kappa \times v}) \end{aligned}$$

from

the **projective system of coverings of Aut-holomorphic orbispaces**  ${}^\dagger\mathcal{D}_v^{\text{rat}} \rightarrow {}^\dagger\mathcal{D}_v$ , together with the **abstract pseudo-monoid** with  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v)$ -action  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v) \curvearrowright {}^\dagger\mathbb{M}_{\infty \kappa v}$  (respectively,  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v) \curvearrowright {}^\dagger\mathbb{M}_{\infty \kappa \times v}$ ) and the collection of **splittings**

$${}^\dagger\mathbb{M}_{\infty \kappa v} \twoheadrightarrow {}^\dagger\mathbb{M}_{\infty \kappa v}^{\mu} \text{ (respectively, } {}^\dagger\mathbb{M}_{\infty \kappa \times v} \twoheadrightarrow {}^\dagger\mathbb{M}_{\infty \kappa \times v}^{\times} \text{)}$$

— where the superscript “ $\mu$ ” (respectively, “ $\times$ ”) denotes the subgroup of *torsion elements* (respectively, the topological group of *units*, which contains the subgroup of *torsion elements* as a *dense* subgroup) of  ${}^\dagger\mathbb{M}_{\infty \kappa v}$  (respectively,  ${}^\dagger\mathbb{M}_{\infty \kappa \times v}$ ) — determined [and parametrized], via the operation of **restriction**, by the collection of **systems of strictly critical points** of  ${}^\dagger\mathcal{D}_v^{\text{rat}} \rightarrow {}^\dagger\mathcal{D}_v$  [i.e., systems of points lying over some strictly critical point of  ${}^\dagger\mathcal{D}_v$ ].

In this context, we observe further that it follows immediately from the discussion of Remark 3.1.7, (ii) [cf. also [AbsTopIII], Corollary 2.7, (b)], that

the  $\infty\kappa$ -coric structure

$${}^\dagger\mathbb{M}_{\infty \kappa v} \subseteq {}^\dagger\mathbb{M}_{\infty \kappa \times v}$$

on  ${}^\dagger\mathcal{F}_v$  may be constructed from the  $\infty\kappa\times$ -coric structure  ${}^\dagger\mathbb{M}_{\infty \kappa \times v}$  on  ${}^\dagger\mathcal{F}_v$  by considering the subset of elements for which the **restriction** to some [or, equivalently, every] **system of strictly critical points** of  ${}^\dagger\mathcal{D}_v^{\text{rat}} \rightarrow {}^\dagger\mathcal{D}_v$  is a **torsion element**  $\in {}^\dagger\mathbb{M}_v^{\times} \xrightarrow{\sim} {}^\dagger\mathbb{M}_{\infty \kappa \times v}^{\times}$  [i.e., corresponds to a root of unity],

and, moreover, that

the operation of **restricting** elements of  ${}^\dagger\mathbb{M}_{\kappa v} \subseteq {}^\dagger\mathbb{M}_{\infty \kappa v}$  to systems of points of  ${}^\dagger\mathcal{D}_v^{\text{rat}}$  that lie over *Aut({}^\dagger\mathcal{D}\_v)\text{-invariant non-critical* points of  ${}^\dagger\mathcal{D}_v$  yields a functorial algorithm for **reconstructing** the *submonoid of Aut({}^\dagger\mathcal{D}\_v)\text{-invariants of }{}^\dagger\mathbb{M}\_v^{\text{gp}}* [where the superscript “gp” denotes the groupification], together with the **topological field** structure on the union of this monoid with  $\{0\}$ , from the  $\infty\kappa$ -coric structure  ${}^\dagger\mathbb{M}_{\infty \kappa v}$  associated to  ${}^\dagger\mathcal{F}_v$ .

A similar statement to the statement of the last display holds if one replaces the phrase “*Aut({}^\dagger\mathcal{D}\_v)\text{-invariant}*” by the phrase “*arbitrary*” and the phrase “*submonoid of Aut({}^\dagger\mathcal{D}\_v)\text{-invariants of }{}^\dagger\mathbb{M}\_v^{\text{gp}}*” by the phrase “*monoid  ${}^\dagger\mathbb{M}_v^{\text{gp}}$* ”.

<!-- page 143 -->
## **Remark 5.2.1.**

(i) Note that it follows immediately from Definitions 4.1, (i), (iii); 5.2, (i), (ii); Examples 3.2, (vi), (c), (d); 3.3, (iii), (b), (c), that there exists a *functorial algorithm* for constructing  $\mathcal{D}^-$  (respectively,  $\mathcal{D}^\perp$ -) *prime-strips* from  $\mathcal{F}^-$  (respectively,  $\mathcal{F}^\perp$ -) *prime-strips*.

(ii) In a similar vein, it follows immediately from Definition 5.2, (i), (ii); Examples 3.2, (vi), (f); 3.3, (iii), (e); 3.4, (i), (ii), that there exists a *functorial algorithm* for constructing from an  $\mathcal{F}$ -prime-strip  ${}^\dagger \mathfrak{F} = \{{}^\dagger \mathcal{F}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$  an  $\mathcal{F}^\perp$ -prime-strip  ${}^\dagger \mathfrak{F}^\perp$ 

$${}^\dagger \mathfrak{F} \mapsto {}^\dagger \mathfrak{F}^\perp = \{{}^\dagger \mathcal{F}_{\underline{v}}^\perp\}_{\underline{v} \in \underline{\mathbb{V}}}$$

— which we shall refer to as the *mono-analyticization* of  ${}^\dagger \mathfrak{F}$ . Next, let us recall from the discussion of Example 3.5, (i), the relatively *simple structure* of the category “ $\mathcal{C}_{\text{mod}}^\perp$ ”, i.e., which may be summarized, roughly speaking, as a collection, indexed by  $\underline{\mathbb{V}} \xrightarrow{\sim} \mathbb{V}_{\text{mod}}$ , of copies of the topological monoid  $\mathbb{R}_{\geq 0}$ , which are related to one another by a “product formula”. In particular, it follows immediately [cf. Definition 5.2, (i)] from the *rigidity* of the *divisor monoids* associated to the *Frobenioids* that appear at each of the components at  $\underline{v} \in \underline{\mathbb{V}}$  of an  $\mathcal{F}$ -prime-strip [cf., especially, the *topological field structure* of the field “ $\overline{\mathcal{A}}_{\mathcal{D}_{\underline{v}}}$ ” of Example 3.4, (i)!] that one may also construct from the  $\mathcal{F}$ -prime-strip  ${}^\dagger \mathfrak{F}$ , via a *functorial algorithm* [cf. the constructions of Example 3.5, (i), (ii)], a collection of data

$${}^\dagger \mathfrak{F} \mapsto {}^\dagger \mathfrak{F}^\perp \stackrel{\text{def}}{=} ({}^\dagger \mathcal{C}^\perp, \text{Prime}({}^\dagger \mathcal{C}^\perp) \xrightarrow{\sim} \underline{\mathbb{V}}, {}^\dagger \mathfrak{F}^\perp, \{{}^\dagger \rho_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}})$$

— i.e., consisting of a category [which is, in fact, equipped with a Frobenioid structure], a bijection, the  $\mathcal{F}^\perp$ -prime-strip  ${}^\dagger \mathfrak{F}^\perp$ , and an isomorphism of topological monoids associated to  ${}^\dagger \mathcal{C}^\perp$  and  ${}^\dagger \mathfrak{F}^\perp$ , respectively, at each  $\underline{v} \in \underline{\mathbb{V}}$  — which is isomorphic to the collection of data  $\mathfrak{F}_{\text{mod}}^\perp$  of Example 3.5, (ii), i.e., which forms an  $\mathcal{F}^\perp$ -prime-strip [cf. Definition 5.2, (iv)].

**Remark 5.2.2.** Thus, from the point of view of the discussion of Remark 5.1.3,  $\mathcal{F}$ -prime-strips are *Kummer-ready* [i.e., at  $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$  — cf. the theory of [FrdII], §2], whereas  $\mathcal{F}^\perp$ -prime-strips are *Kummer-blind*.

**Remark 5.2.3.** In the context of the construction of  $\infty\kappa$ -coric structures from  $\infty\kappa\times$ -coric structures in Definition 5.2, (vi), we make the following observation. When  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , it is natural to take the *decomposition groups* corresponding to *strictly critical* points [i.e., to which one restricts the Kummer classes under consideration] to be decomposition groups that correspond to the point of  $C_v$  that arises as the *image* of the **zero-labeled evaluation points** [i.e., evaluation points corresponding to the label  $0 \in |\mathbb{F}_l|$  — cf. the discussion of Example 4.4, (i)]. In the notation of Example 4.4, (i), this point of  $C_v$  may also be described simply as the point that arises as the image of the point “ $\mu_-$ ”.

**Corollary 5.3. (Isomorphisms of Global Frobenioids, Frobenioid-Prime-Strips, and Tempered Frobenioids)** *Relative to a fixed collection of initial  $\Theta$ -data:*

<!-- page 144 -->
(i) For  $i = 1, 2$ , let  ${}^i\mathcal{F}^*$  (respectively,  ${}^i\mathcal{F}^\circ$ ) be a **category** which is equivalent to the category  ${}^\dagger\mathcal{F}^*$  (respectively,  ${}^\dagger\mathcal{F}^\circ$ ) of Example 5.1, (iii). Thus,  ${}^i\mathcal{F}^*$  (respectively,  ${}^i\mathcal{F}^\circ$ ) is equipped with a **natural Frobenioid structure** [cf. [FrdI], Corollary 4.11; [FrdI], Theorem 6.4, (i); Remark 3.1.5 of the present paper]. Write  $\text{Base}({}^i\mathcal{F}^*)$  (respectively,  $\text{Base}({}^i\mathcal{F}^\circ)$ ) for the base category of this Frobenioid. Then the natural map

$$\begin{aligned} \text{Isom}({}^1\mathcal{F}^*, {}^2\mathcal{F}^*) &\rightarrow \text{Isom}(\text{Base}({}^1\mathcal{F}^*), \text{Base}({}^2\mathcal{F}^*)) \\ \text{(respectively, } \text{Isom}({}^1\mathcal{F}^\circ, {}^2\mathcal{F}^\circ) &\rightarrow \text{Isom}(\text{Base}({}^1\mathcal{F}^\circ), \text{Base}({}^2\mathcal{F}^\circ))) \end{aligned}$$

[cf. [FrdI], Corollary 4.11; [FrdI], Theorem 6.4, (i); Remark 3.1.5 of the present paper] is **bijective**.

(ii) For  $i = 1, 2$ , let  ${}^i\mathfrak{F}$  be an  $\mathcal{F}$ -prime-strip;  ${}^i\mathfrak{D}$  the  $\mathcal{D}$ -prime-strip associated to  ${}^i\mathfrak{F}$  [cf. Remark 5.2.1, (i)]. Then the natural map

$$\text{Isom}({}^1\mathfrak{F}, {}^2\mathfrak{F}) \rightarrow \text{Isom}({}^1\mathfrak{D}, {}^2\mathfrak{D})$$

[cf. Remark 5.2.1, (i)] is **bijective**.

(iii) For  $i = 1, 2$ , let  ${}^i\mathfrak{F}^+$  be an  $\mathcal{F}^+$ -prime-strip;  ${}^i\mathfrak{D}^+$  the  $\mathcal{D}^+$ -prime-strip associated to  ${}^i\mathfrak{F}^+$  [cf. Remark 5.2.1, (i)]. Then the natural map

$$\text{Isom}({}^1\mathfrak{F}^+, {}^2\mathfrak{F}^+) \rightarrow \text{Isom}({}^1\mathfrak{D}^+, {}^2\mathfrak{D}^+)$$

[cf. Remark 5.2.1, (i)] is **surjective**.

(iv) Let  $\underline{v} \in \mathbb{V}^{\text{bad}}$ . Recall the category  $\underline{\mathcal{F}}_v$  of Example 3.2, (i). Thus,  $\underline{\mathcal{F}}_v$  is equipped with a **natural Frobenioid structure** [cf. [FrdI], Corollary 4.11; [EtTh], Proposition 5.1], with base category  $\mathcal{D}_v$ . Then the natural homomorphism  $\text{Aut}(\underline{\mathcal{F}}_v) \rightarrow \text{Aut}(\mathcal{D}_v)$  [cf. Example 3.2, (vi), (d)] is **bijective**.

*Proof.* Assertion (i) follows immediately from the *category-theoreticity* of the “isomorphism  $\mathbb{M}^*({}^\dagger\mathcal{D}^\circ) \xrightarrow{\sim} {}^\dagger\mathbb{M}^*$ ” of Example 5.1, (v) [cf. also the surrounding discussion; Example 5.1, (vi)]. [Here, we note in passing that this argument is entirely similar to the technique applied to the proof of the equivalence “ $\mathfrak{Th}_{\mathbb{T}}^\circ \xrightarrow{\sim} \mathbb{EA}^\circ$ ” of [AbsTopIII], Corollary 5.2, (iv).] Assertion (ii) (respectively, (iii)) follows immediately from [AbsTopIII], Proposition 3.2, (iv); [AbsTopIII], Proposition 4.2, (i) [cf. also [AbsTopIII], Remarks 3.1.1, 4.1.1; the discussion of Definition 5.2, (vi), (viii), of the present paper] (respectively, [AbsTopIII], Proposition 5.8, (ii), (v)).

Finally, we consider assertion (iv). First, we recall that since automorphisms of  $\mathcal{D}_v = \mathcal{B}^{\text{temp}}(\underline{X}_v)^0$  necessarily arise from *automorphisms of the scheme*  $\underline{X}_v$  [cf. [AbsTopIII], Theorem 1.9; [AbsTopIII], Remark 1.9.1], *surjectivity* follows immediately from the construction of  $\underline{\mathcal{F}}_v$ . Thus, it remains to verify *injectivity*. To this end, let  $\alpha \in \text{Ker}(\text{Aut}(\underline{\mathcal{F}}_v) \rightarrow \text{Aut}(\mathcal{D}_v))$ . For simplicity, we suppose [without loss of generality] that  $\alpha$  lies over the identity self-equivalence of  $\mathcal{D}_v$ . Then I *claim* that to show that  $\alpha$  is [isomorphic to — cf. §0] the *identity self-equivalence* of  $\underline{\mathcal{F}}_v$ , it suffices to verify that

 $\alpha$  induces [cf. [FrdI], Corollary 4.11; [EtTh], Proposition 5.1] the *identity* on the *rational function* and *divisor monoids* of  $\underline{\mathcal{F}}_v$ .

<!-- page 145 -->
Indeed, recall that since  $\underline{\mathcal{F}}_v$  is a *Frobenioid of model type* [cf. [EtTh], Definition 3.6, (ii)], it follows from [FrdI], Corollary 5.7, (i), (iv), that  $\alpha$  preserves *base-Frobenius pairs*. Thus, once one shows that  $\alpha$  induces the *identity* on the *rational function* and *divisor monoids* of  $\underline{\mathcal{F}}_v$ , it follows, by arguing as in the construction of the equivalence of categories given in the proof of [FrdI], Theorem 5.2, (iv), that the various *units* obtained in [FrdI], Proposition 5.6, determine [cf. Remark 5.3.3 below; the argument of the first paragraph of the proof of [FrdI], Proposition 5.6] an *isomorphism* between  $\alpha$  and the *identity self-equivalence* of  $\underline{\mathcal{F}}_v$ , as desired.

Thus, we proceed to show that  $\alpha$  induces the *identity* on the *rational function* and *divisor monoids* of  $\underline{\mathcal{F}}_v$ , as follows. In light of the *category-theoreticity* [cf. [EtTh], Theorem 5.6] of the *cyclotomic rigidity isomorphism* of [EtTh], Proposition 5.5, the fact that  $\alpha$  induces the *identity* on the rational function monoid follows immediately from the *naturality of the Kummer map* [cf. the discussion of Remark 3.2.4; [FrdII], Definition 2.1, (ii)], which is *injective* by [EtTh], Proposition 3.2, (iii) — cf. the argument of [EtTh], Theorem 5.7, applied to verify the category-theoreticity of the Frobenioid-theoretic theta function. Next, we consider the effect of  $\alpha$  on the divisor monoid of  $\underline{\mathcal{F}}_v$ . To this end, let us first recall that  $\alpha$  preserves *cuspidal* and *non-cuspidal* elements of the monoids that appear in this divisor monoid [cf. Remark 3.2.4, (vi); [EtTh], Proposition 5.3, (i)]. In particular, by considering the non-cuspidal portion of the divisor of the Frobenioid-theoretic theta function and its conjugates [each of which is preserved by  $\alpha$ , since  $\alpha$  has already been shown to induce the identity on the rational function monoid of  $\underline{\mathcal{F}}_v$ ], we conclude that  $\alpha$  induces the *identity* on the *non-cuspidal* elements of the monoids that appear in the divisor monoid of  $\underline{\mathcal{F}}_v$  [cf. [EtTh], Proposition 5.3, (v), (vi), for a discussion of closely related facts]. In a similar vein, since any divisor of degree zero on an elliptic curve that is supported on the *torsion points* of the elliptic curve admits a positive multiple which is *principal*, it follows by considering the cuspidal portions of divisors of appropriate rational functions [each of which is preserved by  $\alpha$ , since  $\alpha$  has already been shown to induce the identity on the rational function monoid of  $\underline{\mathcal{F}}_v$ ] that  $\alpha$  also induces the *identity* on the *cuspidal* elements of the monoids that appear in the divisor monoid of  $\underline{\mathcal{F}}_v$ . This completes the proof of assertion (iv).  $\circ$ 

### **Remark 5.3.1.**

(i) In the situation of Corollary 5.3, (ii), let

$$\phi : {}^1\mathfrak{D} \rightarrow {}^2\mathfrak{D}$$

be a *morphism of  $\mathcal{D}$ -prime-strips* [i.e., which is not necessarily an isomorphism!] that induces an *isomorphism* between the respective collections of data indexed by  $\underline{v} \in \mathbb{V}^{\text{good}}$ , as well as an *isomorphism*  $\phi^+ : {}^1\mathfrak{D}^+ \xrightarrow{\sim} {}^2\mathfrak{D}^+$  between the associated  $\mathcal{D}^+$ -prime-strips [cf. Definition 4.1, (iv)]. Then let us *observe* that by applying Corollary 5.3, (ii), it follows that  $\phi$  *lifts* to a *uniquely determined “arrow”*

$$\psi : {}^1\mathfrak{F} \rightarrow {}^2\mathfrak{F}$$

— which we think of as “*lying over*”  $\phi$  — defined as follows: First, let us recall that, in light of our assumptions on  $\phi$ , it follows immediately from the construction

<!-- page 146 -->
[cf. Examples 3.2, (iii); 3.3, (i); 3.4, (i)] of the various *p-adic* and *archimedean Frobenioids* [cf. [FrdII], Example 1.1, (ii); [FrdII], Example 3.3, (ii)] that appear in an  $\mathcal{F}$ -prime-strip that it makes sense to speak of the “*pull-back*” — i.e., by forming the “*categorical fiber product*” [cf. [FrdI], §0; [FrdI], Proposition 1.6] — of the Frobenioids that appear in the  $\mathcal{F}$ -prime-strip  ${}^2\mathfrak{F}$  via the various morphisms at  $\underline{v} \in \mathbb{V}$  that constitute  $\phi$ . That is to say, it follows from our assumptions on  $\phi$  [cf. also [AbsTopIII], Proposition 3.2, (iv)] that  $\phi$  determines a *pulled-back*  $\mathcal{F}$ -prime-strip “ $\phi^*({}^2\mathfrak{F})$ ”, whose associated  $\mathcal{D}$ -prime-strip [cf. Remark 5.2.1, (i)] is *tautologically equal* to  ${}^1\mathfrak{D}$ . On the other hand, by Corollary 5.3, (ii), it follows that this tautological equality of associated  $\mathcal{D}$ -prime-strips *uniquely determines* an isomorphism  ${}^1\mathfrak{F} \xrightarrow{\sim} \phi^*({}^2\mathfrak{F})$ . Then we *define* the arrow  $\psi : {}^1\mathfrak{F} \rightarrow {}^2\mathfrak{F}$  to be the collection of data consisting of  $\phi$  and this isomorphism  ${}^1\mathfrak{F} \xrightarrow{\sim} \phi^*({}^2\mathfrak{F})$ ; we refer to  $\psi$  as the “*morphism uniquely determined by  $\phi$* ” or the “*uniquely determined morphism that lies over  $\phi$* ”. Also, we shall apply various terms used to *describe a morphism  $\phi$  of  $\mathcal{D}$ -prime-strips* to the “arrow” of  $\mathcal{F}$ -prime-strips determined by  $\phi$ .

(ii) The conventions discussed in (i) concerning liftings of morphisms of  $\mathcal{D}$ -prime-strips may also be applied to *poly-morphisms*. We leave the routine details to the reader.

**Remark 5.3.2.** Just as in the case of Corollary 5.3, (i), (ii), the *rigidity property* of Corollary 5.3, (iv), may be regarded as being essentially a consequence of the “*Kummer-readiness*” [cf. Remarks 5.1.3, 5.2.2] of the tempered Frobenioid  $\underline{\underline{\mathcal{F}}_v}$  — cf. also the arguments applied in the proofs of [AbsTopIII], Proposition 3.2, (iv); [AbsTopIII], Corollary 5.2, (iv).

**Remark 5.3.3.** We take this opportunity to rectify a minor oversight in [FrdI]. The hypothesis that the Frobenioids under consideration be of “*unit-profinite type*” in [FrdI], Proposition 5.6 — hence also in [FrdI], Corollary 5.7, (iii) — may be *removed*. Indeed, if, in the notation of the proof of [FrdI], Proposition 5.6, one writes  $\phi'_p = c_p \cdot \phi_p$ , where  $c_p \in \mathcal{O}^\times(A)$ , for  $p \in \mathfrak{Primes}$ , then one has

$$\begin{aligned} c_2 \cdot c_p^2 \cdot \phi_2 \cdot \phi_p &= c_2 \cdot \phi_2 \cdot c_p \cdot \phi_p = \phi'_2 \cdot \phi'_p = \phi'_p \cdot \phi'_2 \\ &= c_p \cdot \phi_p \cdot c_2 \cdot \phi_2 = c_p \cdot c_2^p \cdot \phi_p \cdot \phi_2 = c_p \cdot c_2^p \cdot \phi_2 \cdot \phi_p \end{aligned}$$

— so  $c_2 \cdot c_p^2 = c_p \cdot c_2^p$ , i.e.,  $c_p = c_2^{p-1}$ , for  $p \in \mathfrak{Primes}$ . Thus,  $\phi'_p = c_2^{-1} \cdot \phi_p \cdot c_2$ , so by taking  $u \stackrel{\text{def}}{=} c_2^{-1}$ , one may *eliminate the final two paragraphs* of the proof of [FrdI], Proposition 5.6.

Let

$${}^\dagger \mathcal{H} \mathcal{T}^\Theta = (\{{}^\dagger \underline{\underline{\mathcal{F}}_v}\}_{\underline{v} \in \mathbb{V}}, {}^\dagger \mathfrak{F}_{\text{mod}}^{|\dagger|}$$

be a  $\Theta$ -*Hodge theater* [relative to the given initial  $\Theta$ -data — cf. Definition 3.6] such that the associated  $\mathcal{D}$ -prime-strip  $\{\{}^\dagger \mathcal{D}_{\underline{v}}\}_{\underline{v} \in \mathbb{V}}$  is [for simplicity] *equal* to the  $\mathcal{D}$ -prime-strip  ${}^\dagger \mathfrak{D}_>$  of the  $\mathcal{D}$ - $\Theta$ NF-*Hodge theater* in the discussion preceding Example 5.1. Write

$${}^\dagger \mathfrak{F}_>$$

<!-- page 147 -->
for the  $\mathcal{F}$ -prime-strip tautologically associated to this  $\Theta$ -Hodge theater [cf. the data “ $\{\overset{\dagger}{\mathcal{F}}_{\underline{v}}\}_{\underline{v} \in \mathbb{V}}$ ” of Definition 3.6; Definition 5.2, (i); Example 3.2, (iii); Example 3.3, (i)]. Thus,  $\overset{\dagger}{\mathcal{D}}_>$  may be identified with the  $\mathcal{D}$ -prime-strip associated [cf. Remark 5.2.1, (i)] to  $\overset{\dagger}{\mathfrak{F}}_>$ .

## **Example 5.4. Model $\Theta$ - and NF-Bridges.**

(i) For  $j \in J$ , let

$$\overset{\dagger}{\mathfrak{F}}_j = \{\overset{\dagger}{\mathcal{F}}_{\underline{v}_j}\}_{\underline{v}_j \in \mathbb{V}_j}$$

be an  $\mathcal{F}$ -prime-strip whose associated  $\mathcal{D}$ -prime-strip [cf. Remark 5.2.1, (i)] is equal to  $\overset{\dagger}{\mathcal{D}}_j$ ,

$$\overset{\dagger}{\mathfrak{F}}_{\langle J \rangle} = \{\overset{\dagger}{\mathcal{F}}_{\underline{v}_{\langle J \rangle}}\}_{\underline{v}_{\langle J \rangle} \in \mathbb{V}_{\langle J \rangle}}$$

an  $\mathcal{F}$ -prime-strip whose associated  $\mathcal{D}$ -prime-strip we denote by  $\overset{\dagger}{\mathcal{D}}_{\langle J \rangle}$  [cf. Example 5.1, (vii)]. Write

$$\overset{\dagger}{\mathfrak{F}}_J \stackrel{\text{def}}{=} \prod_{j \in J} \overset{\dagger}{\mathfrak{F}}_j$$

— where the “formal product  $\prod$ ” is to be understood as denoting the capsule with index set  $J$  for which the datum indexed by  $j$  is given by  $\overset{\dagger}{\mathfrak{F}}_j$ . Thus,  $\overset{\dagger}{\mathfrak{F}}_{\langle J \rangle}$  may be related to  $\overset{\dagger}{\mathfrak{F}}_>$ , in a *natural fashion*, via the *full poly-isomorphism*

$$\overset{\dagger}{\mathfrak{F}}_{\langle J \rangle} \xrightarrow{\sim} \overset{\dagger}{\mathfrak{F}}_>$$

and to  $\overset{\dagger}{\mathfrak{F}}_J$  via the “*diagonal arrow*”

$$\overset{\dagger}{\mathfrak{F}}_{\langle J \rangle} \rightarrow \overset{\dagger}{\mathfrak{F}}_J = \prod_{j \in J} \overset{\dagger}{\mathfrak{F}}_j$$

— i.e., the arrow defined as the collection of data indexed by  $J$  for which the datum indexed by  $j$  is given by the *full poly-isomorphism*  $\overset{\dagger}{\mathfrak{F}}_{\langle J \rangle} \xrightarrow{\sim} \overset{\dagger}{\mathfrak{F}}_j$ . Thus, we think of  $\overset{\dagger}{\mathfrak{F}}_j$  as a copy of  $\overset{\dagger}{\mathfrak{F}}_>$  “*situated on*” the constituent labeled  $j$  of the capsule  $\overset{\dagger}{\mathcal{D}}_J$ ; we think of  $\overset{\dagger}{\mathfrak{F}}_{\langle J \rangle}$  as a copy of  $\overset{\dagger}{\mathfrak{F}}_>$  “*situated in a diagonal fashion on*” all the constituents of the capsule  $\overset{\dagger}{\mathcal{D}}_J$ .

(ii) Note that in addition to thinking of  $\overset{\dagger}{\mathfrak{F}}_>$  as being related to  $\overset{\dagger}{\mathfrak{F}}_j$  [for  $j \in J$ ] via the *full poly-isomorphism*  $\overset{\dagger}{\mathfrak{F}}_> \xrightarrow{\sim} \overset{\dagger}{\mathfrak{F}}_j$ , we may also regard  $\overset{\dagger}{\mathfrak{F}}_>$  as being related to  $\overset{\dagger}{\mathfrak{F}}_j$  [for  $j \in J$ ] via the *poly-morphism*

$$\overset{\dagger}{\psi}_j^\Theta : \overset{\dagger}{\mathfrak{F}}_j \rightarrow \overset{\dagger}{\mathfrak{F}}_>$$

*uniquely determined by*  $\overset{\dagger}{\phi}_j^\Theta$  [i.e., as discussed in Remark 5.3.1]. Write

$$\overset{\dagger}{\psi}_*^\Theta : \overset{\dagger}{\mathfrak{F}}_J \rightarrow \overset{\dagger}{\mathfrak{F}}_>$$

for the *collection of arrows*  $\{\overset{\dagger}{\psi}_j^\Theta\}_{j \in J}$  — which we think of as “*lying over*” the collection of arrows  $\overset{\dagger}{\phi}_*^\Theta = \{\overset{\dagger}{\phi}_j^\Theta\}_{j \in J}$ .

(iii) Next, let  $\overset{\dagger}{\mathcal{F}}^*, \overset{\dagger}{\mathcal{F}}^\circ$  be as in Example 5.1, (iii);  $\delta \in \text{LabCusp}(\overset{\dagger}{\mathcal{D}}^\circ)$ . Thus, [cf. the discussion of Example 4.3, (i)] there exists a *unique*  $\text{Aut}_{\underline{\epsilon}}(\overset{\dagger}{\mathcal{D}}^\circ)$ -orbit of

<!-- page 148 -->
isomorphisms  ${}^\dagger\mathcal{D}^\circ \xrightarrow{\sim} \mathcal{D}^\circ$  that maps  $\delta \mapsto [\epsilon] \in \text{LabCusp}(\mathcal{D}^\circ)$ . We shall refer to as a  $\delta$ -valuation  $\in \mathbb{V}({}^\dagger\mathcal{D}^\circ)$  [cf. Definition 4.1, (v)] any element that maps to an element of  $\mathbb{V}^{\pm\text{un}}$  [cf. Example 4.3, (i)] via this  $\text{Aut}_\epsilon({}^\dagger\mathcal{D}^\circ)$ -orbit of isomorphisms. Note that the notion of a  $\delta$ -valuation may also be defined *intrinsically* by means of the structure of  $\mathcal{D}$ -NF-bridge  ${}^\dagger\phi_*^{\text{NF}}$ . Indeed, [one verifies immediately that] a  $\delta$ -valuation may be defined as a valuation  $\in \mathbb{V}({}^\dagger\mathcal{D}^\circ)$  that lies in the “image” [in the evident sense] via  ${}^\dagger\phi_*^{\text{NF}}$  of the unique  $\mathcal{D}$ -prime-strip  ${}^\dagger\mathfrak{D}_j$  of the capsule  ${}^\dagger\mathfrak{D}_J$  such that the bijection  $\text{LabCusp}({}^\dagger\mathcal{D}^\circ) \xrightarrow{\sim} \text{LabCusp}({}^\dagger\mathfrak{D}_j)$  induced by  ${}^\dagger\phi_*^{\text{NF}}$  [cf. the discussion of Example 4.5, (i)] maps  $\delta$  to the element of  $\text{LabCusp}({}^\dagger\mathfrak{D}_j)$  that is “labeled 1”, relative to the bijection of the second display of Proposition 4.2.

(iv) We continue to use the notation of (iii). Then let us observe that by *localizing* at each of the  $\delta$ -valuations  $\in \mathbb{V}({}^\dagger\mathcal{D}^\circ)$ , one may construct, in a natural way, an  $\mathcal{F}$ -prime-strip

$${}^\dagger\mathcal{F}^\circ|_\delta$$

— which is well-defined *up to isomorphism* — from  ${}^\dagger\mathcal{F}^\circ$  [i.e., in the notation of Example 5.1, (iv), from  $\tilde{\mathcal{O}}^*\times$ , equipped with its natural  $\pi_1({}^\dagger\mathcal{D}^\circ)$ -action]. Indeed, at a *nonarchimedean*  $\delta$ -valuation  $\underline{v}$ , this follows by considering the  $p_{\underline{v}}$ -adic Frobenioids [cf. Remark 3.3.2] associated to the restrictions to *suitable open subgroups* of  $\Pi_{\mathfrak{p}_0} \cap \pi_1({}^\dagger\mathcal{D}^\circ) (\subseteq \pi_1({}^\dagger\mathcal{D}^\circ) \subseteq \pi_1({}^\dagger\mathcal{D}^*))$  determined by  $\delta \in \text{LabCusp}({}^\dagger\mathcal{D}^\circ)$  [i.e., open subgroups corresponding to the coverings “ $\underline{X}$ ”, “ $\underline{X} \rightarrow$ ” discussed in Definition 3.1, (e), (f); cf. also Remark 3.1.2, (i)], where  $\Pi_{\mathfrak{p}_0}$  is chosen [among its  $\pi_1({}^\dagger\mathcal{D}^*)$ -conjugates] so as to *correspond to  $\underline{v}$* , of the *pairs*

$$“\Pi_{\mathfrak{p}_0} \quad \curvearrowright \quad \tilde{\mathcal{O}}_{\mathfrak{p}_0}^\geq ”$$

of Example 5.1, (v) [cf. also Example 5.1, (vi)]. [Here, we note that, when  $\underline{v}$  lies over an element of  $\mathbb{V}_{\text{mod}}^{\text{bad}}$ , one must replace these “*suitable open subgroups*” by their *tempered analogues*, i.e., by applying the *mono-anabelian algorithm* implicit in the proof of [SemiAnbd], Theorem 6.6.] On the other hand, at an *archimedean*  $\delta$ -valuation  $\underline{v}$ , this follows by applying the *functorial algorithm* for reconstructing the corresponding *Aut-holomorphic orbispace at  $\underline{v}$*  given in [AbsTopIII], Corollaries 2.8, 2.9, together with the discussion concerning the “*isomorphism*  $\mathbb{M}^*({}^\dagger\mathcal{D}^\circ) \xrightarrow{\sim} {}^\dagger\mathbb{M}^*$ ” in Example 5.1, (v) [cf. also Example 5.1, (vi)]. Here, we observe that since the natural projection map  $\mathbb{V}^{\pm\text{un}} \rightarrow \mathbb{V}_{\text{mod}}$  fails to be injective, in order to relate the restrictions obtained at different elements in a fiber of this map in a well-defined fashion, it is necessary to regard  ${}^\dagger\mathcal{F}^\circ|_\delta$  as being well-defined only up to isomorphism. Nevertheless, despite this indeterminacy inherent in the definition of  ${}^\dagger\mathcal{F}^\circ|_\delta$ , it still makes sense to define, for an  $\mathcal{F}$ -prime-strip  ${}^\dagger\mathfrak{F}$  with underlying  $\mathcal{D}$ -prime-strip  ${}^\dagger\mathfrak{D}$  [cf. Remark 5.2.1, (i)], a *poly-morphism*

$${}^\dagger\mathfrak{F} \rightarrow {}^\dagger\mathcal{F}^\circ$$

to be a *full poly-isomorphism*  ${}^\dagger\mathfrak{F} \xrightarrow{\sim} {}^\dagger\mathcal{F}^\circ|_\delta$  for some  $\delta \in \text{LabCusp}({}^\dagger\mathcal{D}^\circ)$  [cf. Definition 4.1, (vi)]. Moreover, it makes sense to *pre-compose* such poly-morphisms with isomorphisms of  $\mathcal{F}$ -prime-strips and to *post-compose* such poly-morphisms with isomorphisms between isomorphs of  ${}^\dagger\mathcal{F}^\circ$ . Here, we note that such a poly-morphism  ${}^\dagger\mathfrak{F} \rightarrow {}^\dagger\mathcal{F}^\circ$  may be thought of as “lying over” an induced poly-morphism  ${}^\dagger\mathfrak{D} \rightarrow {}^\dagger\mathcal{D}^\circ$  [cf. Definition 4.1, (vi)], and that any poly-morphism  ${}^\dagger\mathfrak{F} \rightarrow {}^\dagger\mathcal{F}^\circ$  is

<!-- page 149 -->
*fixed* by pre-composition with automorphisms of  ${}^\dagger\mathfrak{F}$ , as well as by post-composition with automorphisms  $\in \text{Aut}_{\underline{e}}({}^\dagger\mathcal{F}^{\odot})$ . Also, we observe that such a poly-morphism  ${}^\dagger\mathfrak{F} \rightarrow {}^\dagger\mathcal{F}^{\odot}$  is **compatible** with the local and global  $\infty\kappa$ -**coric structures** [cf. Example 5.1, (v); Definition 5.2, (vi), (viii)] that appear in the *domain* and *codomain* of this poly-morphism in the following sense: the operation of **restriction** of associated **Kummer classes** [cf. the discussion of Example 5.1, (v); Definition 5.2, (vi), (viii); the constructions discussed in the present item (iv)] determines a collection, indexed by  $\underline{v} \in \underline{\mathbb{V}}$ , of poly-morphisms of **pseudo-monoids**

$$\left\{ \pi_1^{\text{rat}}({}^\dagger\mathcal{D}^*) \curvearrowright {}^\dagger\mathbb{M}_{\infty\kappa}^* \rightarrow {}^\dagger\mathbb{M}_{\infty\kappa v} \subseteq {}^\dagger\mathbb{M}_{\infty\kappa \times v} \right\}_{\underline{v} \in \underline{\mathbb{V}}}$$

— where the *global* data in the *domain* of the arrow that appears in the display is regarded as only being defined up to automorphisms induced by *inner automorphisms* of  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}^*)$  [cf. the discussion of Example 5.1, (i)]; the *local* data in the *codomain* of the arrow that appears in the display is regarded as only being defined up to automorphisms induced by *automorphisms of the  $\mathcal{F}$ -prime-strip*  ${}^\dagger\mathfrak{F}$  [cf. Definition 5.2, (vi), (viii); Corollary 5.3, (ii)]; the arrow of the display is *equivariant* with respect to the various *homomorphisms*  $\pi_1^{\text{rat}}({}^\dagger\mathcal{D}_v) \rightarrow \pi_1^{\text{rat}}({}^\dagger\mathcal{D}^*)$  [i.e., relative to the respective actions of these groups on the pseudo-monoids in the domain and codomain of the arrow] *induced* [cf. the constructions discussed in the present item (iv), as well as the theory summarized in [AbsTopIII], Theorem 1.9, and [AbsTopIII], Corollaries 1.10, 2.8] by the given poly-morphism  ${}^\dagger\mathfrak{F} \rightarrow {}^\dagger\mathcal{F}^{\odot}$ ; when  $\underline{v} \in \underline{\mathbb{V}}^{\text{arc}}$ , we regard the pseudo-monoids  ${}^\dagger\mathbb{M}_{\infty\kappa v} \subseteq {}^\dagger\mathbb{M}_{\infty\kappa \times v}$  as being equipped with the various *splittings* discussed in Definition 5.2, (viii). Finally, if  $\{{}^e\mathfrak{F}\}_{e \in E}$  is a *capsule of  $\mathcal{F}$ -prime-strips* whose associated capsule of  $\mathcal{D}$ -prime-strips [cf. Remark 5.2.1, (i)] we denote by  $\{{}^e\mathfrak{D}\}_{e \in E}$ , then we define a *poly-morphism*

$$\{{}^e\mathfrak{F}\}_{e \in E} \rightarrow {}^\dagger\mathcal{F}^{\odot} \text{ (respectively, } \{{}^e\mathfrak{F}\}_{e \in E} \rightarrow {}^\dagger\mathfrak{F} \text{)}$$

to be a collection of poly-morphisms  $\{{}^e\mathfrak{F} \rightarrow {}^\dagger\mathcal{F}^{\odot}\}_{e \in E}$  (respectively,  $\{{}^e\mathfrak{F} \rightarrow {}^\dagger\mathfrak{F}\}_{e \in E}$ ) [cf. Definition 4.1, (vi)]. Thus, a poly-morphism  $\{{}^e\mathfrak{F}\}_{e \in E} \rightarrow {}^\dagger\mathcal{F}^{\odot}$  (respectively,  $\{{}^e\mathfrak{F}\}_{e \in E} \rightarrow {}^\dagger\mathfrak{F}$ ) may be thought of as “lying over” an induced poly-morphism  $\{{}^e\mathfrak{D}\}_{e \in E} \rightarrow {}^\dagger\mathcal{D}^{\odot}$  (respectively,  $\{{}^e\mathfrak{D}\}_{e \in E} \rightarrow {}^\dagger\mathfrak{D}$ ) [cf. Definition 4.1, (vi)].

(v) We continue to use the notation of (iv). Now observe that by Corollary 5.3, (ii), there exists a *unique* poly-morphism

$${}^\dagger\psi_*^{\text{NF}} : {}^\dagger\mathfrak{F}_J \rightarrow {}^\dagger\mathcal{F}^{\odot}$$

that lies over  ${}^\dagger\phi_*^{\text{NF}}$ .

(vi) We continue to use the notation of (v). Now observe that it follows from the definition of  ${}^\dagger\mathcal{F}_{\text{mod}}^*$  in terms of *terminal objects* of  ${}^\dagger\mathcal{D}^*$  [cf. Example 5.1, (iii)] that any poly-morphism  ${}^\dagger\mathfrak{F}_{\langle J \rangle} \rightarrow {}^\dagger\mathcal{F}^{\odot}$  [cf. the notation of (i)] induces, via “restriction” [in the evident sense], an *isomorphism class of functors* [cf. Definition 5.2, (i); the notation of Example 5.1, (vii)]

$$({}^\dagger\mathcal{F}^{\odot} \rightarrow {}^\dagger\mathcal{F}^* \supseteq) \quad {}^\dagger\mathcal{F}_{\text{mod}}^* \xrightarrow{\sim} {}^\dagger\mathcal{F}_{\langle J \rangle}^* \rightarrow {}^\dagger\mathcal{F}_{\underline{v}_{\langle J \rangle}}$$

<!-- page 150 -->
for each  $\underline{v}_{\langle J \rangle} \in \underline{\mathbb{V}}_{\langle J \rangle}$  — where, by abuse of notation when  $\underline{v}_{\langle J \rangle} \in \underline{\mathbb{V}}_{\langle J \rangle}^{\text{arc}}$ , we write “ ${}^\dagger \mathcal{F}_{\underline{v}_{\langle J \rangle}}$ ” for the *category* portion of the “collection of data” that appears in Definition 5.2, (i), (b) — which is *independent* of the choice of the poly-morphism  ${}^\dagger \mathfrak{F}_{\langle J \rangle} \rightarrow {}^\dagger \mathcal{F}^{\odot}$  [i.e., among its  $\mathbb{F}_l^*$ -conjugates]. That is to say, the fact that  ${}^\dagger \mathcal{F}_{\text{mod}}^{\otimes}$  is defined in terms of *terminal objects* of  ${}^\dagger \mathcal{D}^{\otimes}$  [cf. also the definition of  $F_{\text{mod}}$  given in Definition 3.1, (b)!] implies that this particular isomorphism class of functors is *immune to* [i.e., fixed by] the various *indeterminacies* that appear in the choice of  ${}^\dagger \mathfrak{F}_{\langle J \rangle} \rightarrow {}^\dagger \mathcal{F}^{\odot}$ . Let us write

$$({}^\dagger \mathcal{F}^{\odot} \rightarrow {}^\dagger \mathcal{F}^{\otimes} \supseteq) \quad {}^\dagger \mathcal{F}_{\text{mod}}^{\otimes} \xrightarrow{\sim} {}^\dagger \mathcal{F}_{\langle J \rangle}^{\otimes} \rightarrow {}^\dagger \mathfrak{F}_{\langle J \rangle}$$

for the collection of isomorphism classes of restriction functors just defined, as  $\underline{v}_{\langle J \rangle}$  ranges over the elements of  $\underline{\mathbb{V}}_{\langle J \rangle}$ . In a similar vein, we also obtain collections of *natural isomorphism classes of restriction functors*

$${}^\dagger \mathcal{F}_J^{\otimes} \rightarrow {}^\dagger \mathfrak{F}_J; \quad {}^\dagger \mathcal{F}_j^{\otimes} \rightarrow {}^\dagger \mathfrak{F}_j$$

for  $j \in J$ . Finally, just as in Example 5.1, (vii), we obtain natural *realifications*

$${}^\dagger \mathcal{F}_{\langle J \rangle}^{\otimes \mathbb{R}} \rightarrow {}^\dagger \mathfrak{F}_{\langle J \rangle}^{\mathbb{R}}; \quad {}^\dagger \mathcal{F}_J^{\otimes \mathbb{R}} \rightarrow {}^\dagger \mathfrak{F}_J^{\mathbb{R}}; \quad {}^\dagger \mathcal{F}_j^{\otimes \mathbb{R}} \rightarrow {}^\dagger \mathfrak{F}_j^{\mathbb{R}}$$

of the various  $\mathcal{F}$ -prime-strips — i.e., *realifications* [cf. [FrdI], Corollary 5.4; [FrdII], Theorem 1.2, (i); [FrdII], Theorem 3.6, (i)] of each of the *Frobenioid* [that is to say, *category*] portions of the data of Definition 5.2, (i), (a), (b) — and isomorphism classes of restriction functors discussed so far.

(vii) We shall refer to as “*pivotal distributions*” the objects constructed in (vi)

$${}^\dagger \mathcal{F}_{\text{pvt}}^{\otimes} \rightarrow {}^\dagger \mathfrak{F}_{\text{pvt}}; \quad {}^\dagger \mathcal{F}_{\text{pvt}}^{\otimes \mathbb{R}} \rightarrow {}^\dagger \mathfrak{F}_{\text{pvt}}^{\mathbb{R}}$$

in the case  $j = 1$  — cf. Fig. 5.2 below.

![Fig. 5.2 (picture of the figure from the PDF)](figures/IUTch-I/p150-fig-5.2.png)

Fig. 5.2: Pivotal distribution

<!-- page 151 -->
**Remark 5.4.1.** The constructions of Example 5.4, (i), (ii) (respectively, Example 5.4, (iii), (iv), (v), (vi), (vii)) manifestly only require the  $\mathcal{D}\text{-}\Theta\text{-bridge}$  portion  ${}^\dagger\phi_*^\Theta$  (respectively,  $\mathcal{D}\text{-}NF\text{-bridge}$  portion  ${}^\dagger\phi_*^{\text{NF}}$ ) of the  $\mathcal{D}\text{-}\Theta\text{NF}\text{-Hodge}$  theater  ${}^\dagger\mathcal{HT}^{\mathcal{D}\text{-}\Theta\text{NF}}$  [cf. Remark 5.1.2].

## **Remark 5.4.2.**

(i) At this point, it is useful to consider the various copies of  ${}^\dagger\mathcal{F}_{\text{mod}}^*$  and its realizations introduced so far from the point of view of “**log-volumes**”, i.e., **arithmetic degrees** [cf., e.g., the discussion of [FrdI], Example 6.3; [FrdI], Theorem 6.4; Remark 3.1.5 of the present paper]. That is to say, since  ${}^\dagger\mathcal{F}_j^*$  may be thought of as a sort of “*section of  ${}^\dagger\mathcal{F}_J^*$  over  ${}^\dagger\mathcal{F}_{\text{mod}}^*$* ” — i.e., a sort of “*section of  $K$  over  $F_{\text{mod}}$* ” [cf. the discussion of *prime-strips* in Remark 4.3.1] — one way to think of log-volumes of  ${}^\dagger\mathcal{F}_{\langle J \rangle}^*$  is as quantities that *differ by a factor of  $l^*$*  — i.e., corresponding, to the cardinality of  $J \xrightarrow{\sim} \mathbb{F}_l^*$  — from log-volumes of  ${}^\dagger\mathcal{F}_j^*$ . Put another way, this amounts to thinking of arithmetic degrees that appear in the various factors of  ${}^\dagger\mathcal{F}_J^*$  as being

**averaged** *over the elements of  $J$*  and hence of arithmetic degrees that appear in  ${}^\dagger\mathcal{F}_{\langle J \rangle}^*$  as the “**resulting averages**”.

This sort of averaging may be thought of as a sort of abstract, Frobenioid-theoretic analogue of the *normalization of arithmetic degrees* that is often used in the theory of heights [cf., e.g., [GenEll], Definition 1.2, (i)] that allows one to work with heights in such a way that the height of a point remains *invariant* with respect to change of the base field.

(ii) On the other hand, to work with the various *isomorphisms of Frobenioids* — such as  ${}^\dagger\mathcal{F}_j^* \xrightarrow{\sim} {}^\dagger\mathcal{F}_{\langle J \rangle}^*$  — involved amounts [since the *arithmetic degree* is an *intrinsic invariant* of the Frobenioids involved — cf. [FrdI], Theorem 6.4, (iv); Remark 3.1.5 of the present paper] to thinking of arithmetic degrees that appear in the various factors of  ${}^\dagger\mathcal{F}_J^*$  as being

**summed** *[i.e., without dividing by a factor of  $l^*$ ] over the elements of  $J$*  and hence of arithmetic degrees that appear in  ${}^\dagger\mathcal{F}_{\langle J \rangle}^*$  as the “**resulting sums**”.

This point of view may be thought of as a sort of abstract, Frobenioid-theoretic analogue of the *normalization of arithmetic degrees or heights* in which the height of a point is *multiplied by the degree of the field extension* when one executes a change of the base field.

The notions defined in the following “*Frobenioid-theoretic lifting*” of Definition 4.6 will play a *central role* in the theory of the present series of papers.

## **Definition 5.5.**

(i) We define an *NF-bridge* [relative to the given initial  $\Theta$ -data] to be a collection of data

$$({}^\dagger\mathfrak{F}_J \xrightarrow{{}^\dagger\psi_*^{\text{NF}}} {}^\dagger\mathcal{F}^\odot \quad \dashrightarrow \quad {}^\dagger\mathcal{F}^*)$$

<!-- page 152 -->
as follows:

- (a)  ${}^\dagger \mathfrak{F}_J = \{{}^\dagger \mathfrak{F}_j\}_{j \in J}$  is a *capsule of  $\mathcal{F}$ -prime-strips*, indexed by a finite index set  $J$ . Write  ${}^\dagger \mathfrak{D}_J = \{{}^\dagger \mathfrak{D}_j\}_{j \in J}$  for the associated *capsule of  $\mathcal{D}$ -prime-strips* [cf. Remark 5.2.1, (i)].
- (b)  ${}^\dagger \mathcal{F}^\odot, {}^\dagger \mathcal{F}^*$  are *categories* equivalent to the categories  ${}^\dagger \mathcal{F}^\odot, {}^\dagger \mathcal{F}^*$ , respectively, of Example 5.1, (iii). Thus, each of  ${}^\dagger \mathcal{F}^\odot, {}^\dagger \mathcal{F}^*$  is equipped with a *natural Frobenioid structure* [cf. [FrdI], Corollary 4.11; [FrdI], Theorem 6.4, (i); Remark 3.1.5 of the present paper]; write  ${}^\dagger \mathcal{D}^\odot, {}^\dagger \mathcal{D}^*$  for the respective *base categories* of these Frobenioids.
- (c) The arrow “ $- \rightarrow$ ” consists of the datum of a *morphism*  ${}^\dagger \mathcal{D}^\odot \rightarrow {}^\dagger \mathcal{D}^*$  which is *abstractly equivalent* [cf. §0] to the natural morphism  ${}^\dagger \mathcal{D}^\odot \rightarrow {}^\dagger \mathcal{D}^*$  of Example 5.1, (i), together with the datum of an *isomorphism*  ${}^\dagger \mathcal{F}^\odot \xrightarrow{\sim} {}^\dagger \mathcal{F}^*|_{{}^\dagger \mathcal{D}^\odot}$  [cf. the discussion of Example 5.1, (iii)].
- (d)  ${}^\dagger \psi_*^{\text{NF}}$  is a *poly-morphism* that lifts [*uniquely!* — cf. Corollary 5.3, (ii)] a poly-morphism  ${}^\dagger \phi_*^{\text{NF}} : {}^\dagger \mathfrak{D}_J \rightarrow {}^\dagger \mathcal{D}^\odot$  such that  ${}^\dagger \phi_*^{\text{NF}}$  forms a  $\mathcal{D}$ -NF-bridge [cf. Example 5.4, (v); Remark 5.4.1].

Thus, one verifies immediately that any NF-bridge as above determines an *associated  $\mathcal{D}$ -NF-bridge*  $({}^\dagger \phi_*^{\text{NF}} : {}^\dagger \mathfrak{D}_J \rightarrow {}^\dagger \mathcal{D}^\odot)$ . We define a(n) [*iso*]morphism of NF-bridges

$$({}^1 \mathfrak{F}_{J_1} \xrightarrow{{}^1 \psi_*^{\text{NF}}} {}^1 \mathcal{F}^\odot \quad - \rightarrow \quad {}^1 \mathcal{F}^*) \rightarrow ({}^2 \mathfrak{F}_{J_2} \xrightarrow{{}^2 \psi_*^{\text{NF}}} {}^2 \mathcal{F}^\odot \quad - \rightarrow \quad {}^2 \mathcal{F}^*)$$

to be a collection of arrows

$${}^1 \mathfrak{F}_{J_1} \xrightarrow{\sim} {}^2 \mathfrak{F}_{J_2}; \quad {}^1 \mathcal{F}^\odot \xrightarrow{\sim} {}^2 \mathcal{F}^\odot; \quad {}^1 \mathcal{F}^* \xrightarrow{\sim} {}^2 \mathcal{F}^*$$

— where  ${}^1 \mathfrak{F}_{J_1} \xrightarrow{\sim} {}^2 \mathfrak{F}_{J_2}$  is a *capsule-full poly-isomorphism* [cf. §0], hence induces a poly-isomorphism  ${}^1 \mathfrak{D}_{J_1} \xrightarrow{\sim} {}^2 \mathfrak{D}_{J_2}$ ;  ${}^1 \mathcal{F}^\odot \xrightarrow{\sim} {}^2 \mathcal{F}^\odot$  is a *poly-isomorphism* which lifts a poly-isomorphism  ${}^1 \mathcal{D}^\odot \xrightarrow{\sim} {}^2 \mathcal{D}^\odot$  such that the pair of arrows  ${}^1 \mathfrak{D}_{J_1} \xrightarrow{\sim} {}^2 \mathfrak{D}_{J_2}$ ,  ${}^1 \mathcal{D}^\odot \xrightarrow{\sim} {}^2 \mathcal{D}^\odot$  forms a morphism between the associated  $\mathcal{D}$ -NF-bridges;  ${}^1 \mathcal{F}^* \xrightarrow{\sim} {}^2 \mathcal{F}^*$  is an *isomorphism* — which are *compatible* [in the evident sense] with the  ${}^i \psi_*^{\text{NF}}$  [for  $i = 1, 2$ ], as well as with the respective “ $- \rightarrow$ ’s”. It is immediate that any morphism of NF-bridges induces a morphism between the associated  $\mathcal{D}$ -NF-bridges. There is an evident notion of composition of morphisms of NF-bridges.

(ii) We define a  $\Theta$ -bridge [relative to the given initial  $\Theta$ -data] to be a collection of data

$$({}^\dagger \mathfrak{F}_J \xrightarrow{{}^\dagger \psi_*^\odot} {}^\dagger \mathfrak{F}_> \quad - \rightarrow \quad {}^\dagger \mathcal{H}T^\odot)$$

as follows:

- (a)  ${}^\dagger \mathfrak{F}_J = \{{}^\dagger \mathfrak{F}_j\}_{j \in J}$  is a *capsule of  $\mathcal{F}$ -prime-strips*, indexed by a finite index set  $J$ . Write  ${}^\dagger \mathfrak{D}_J = \{{}^\dagger \mathfrak{D}_j\}_{j \in J}$  for the associated *capsule of  $\mathcal{D}$ -prime-strips* [cf. Remark 5.2.1, (i)].
- (b)  ${}^\dagger \mathcal{H}T^\odot$  is a  $\Theta$ -Hodge theater.

<!-- page 153 -->
(c)  ${}^\dagger \mathfrak{F}_>$  is the  $\mathcal{F}$ -prime-strip tautologically associated to  ${}^\dagger \mathcal{HT}^\Theta$  [cf. the discussion preceding Example 5.4]; we use the notation “ $--\rightarrow$ ” to denote this relationship between  ${}^\dagger \mathfrak{F}_>$  and  ${}^\dagger \mathcal{HT}^\Theta$ . Write  ${}^\dagger \mathfrak{D}_>$  for the  $\mathcal{D}$ -prime-strip associated to  ${}^\dagger \mathfrak{F}_>$  [cf. Remark 5.2.1, (i)].

(d)  ${}^\dagger \psi_*^\Theta = \{{}^\dagger \psi_j^\Theta\}_{j \in J}$  is the *collection of poly-morphisms*  ${}^\dagger \psi_j^\Theta : {}^\dagger \mathfrak{F}_j \rightarrow {}^\dagger \mathfrak{F}_>$  determined [i.e., as discussed in Remark 5.3.1] by a  $\mathcal{D}$ - $\Theta$ -bridge  ${}^\dagger \phi_*^\Theta = \{{}^\dagger \phi_j^\Theta : {}^\dagger \mathfrak{D}_j \rightarrow {}^\dagger \mathfrak{D}_>\}_{j \in J}$ .

Thus, one verifies immediately that any  $\Theta$ -bridge as above determines an *associated  $\mathcal{D}$ - $\Theta$ -bridge*  $({}^\dagger \phi_*^\Theta : {}^\dagger \mathfrak{D}_J \rightarrow {}^\dagger \mathfrak{D}_>)$ . We define a (n) *[iso]morphism of  $\Theta$ -bridges*

$$({}^1 \mathfrak{F}_{J_1} \xrightarrow{{}^1 \psi_*^\Theta} {}^1 \mathfrak{F}_> \dashrightarrow {}^1 \mathcal{HT}^\Theta) \rightarrow ({}^2 \mathfrak{F}_{J_2} \xrightarrow{{}^2 \psi_*^\Theta} {}^2 \mathfrak{F}_> \dashrightarrow {}^2 \mathcal{HT}^\Theta)$$

to be a collection of arrows

$${}^1 \mathfrak{F}_{J_1} \xrightarrow{\sim} {}^2 \mathfrak{F}_{J_2}; \quad {}^1 \mathfrak{F}_> \xrightarrow{\sim} {}^2 \mathfrak{F}_>; \quad {}^1 \mathcal{HT}^\Theta \xrightarrow{\sim} {}^2 \mathcal{HT}^\Theta$$

— where  ${}^1 \mathfrak{F}_{J_1} \xrightarrow{\sim} {}^2 \mathfrak{F}_{J_2}$  is a *capsule-full poly-isomorphism* [cf. §0];  ${}^1 \mathfrak{F}_> \xrightarrow{\sim} {}^2 \mathfrak{F}_>$  is the *full poly-isomorphism*;  ${}^1 \mathcal{HT}^\Theta \xrightarrow{\sim} {}^2 \mathcal{HT}^\Theta$  is an *isomorphism of  $\Theta$ -Hodge theaters* [cf. Remark 3.6.2] — which are *compatible* [in the evident sense] with the  ${}^i \psi_*^\Theta$  [for  $i = 1, 2$ ], as well as with the respective “ $--\rightarrow$ ’s” [cf. Corollary 5.6, (i), below]. It is immediate that any morphism of  $\Theta$ -bridges induces a morphism between the associated  $\mathcal{D}$ - $\Theta$ -bridges. There is an evident notion of composition of morphisms of  $\Theta$ -bridges.

(iii) We define a  $\Theta$ NF-*Hodge theater* [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^\dagger \mathcal{HT}^{\Theta \text{NF}} = ({}^\dagger \mathcal{F}^* \leftarrow {}^\dagger \mathcal{F}^\odot \xleftarrow{{}^\dagger \psi_*^{\text{NF}}} {}^\dagger \mathfrak{F}_J \xrightarrow{{}^\dagger \psi_*^\Theta} {}^\dagger \mathfrak{F}_> \dashrightarrow {}^\dagger \mathcal{HT}^\Theta)$$

— where the data  $({}^\dagger \mathcal{F}^* \leftarrow {}^\dagger \mathcal{F}^\odot \leftarrow {}^\dagger \mathfrak{F}_J)$  forms an *NF-bridge*; the data  $({}^\dagger \mathfrak{F}_J \rightarrow {}^\dagger \mathfrak{F}_> \dashrightarrow {}^\dagger \mathcal{HT}^\Theta)$  forms a  $\Theta$ -bridge — such that the *associated data*  $\{{}^\dagger \phi_*^{\text{NF}}, {}^\dagger \phi_*^\Theta\}$  [cf. (i), (ii)] forms a  $\mathcal{D}$ - $\Theta$ NF-Hodge theater. A (n) *[iso]morphism of  $\Theta$ NF-Hodge theaters* is defined to be a pair of morphisms between the respective associated NF- and  $\Theta$ -bridges that are *compatible* with one another in the sense that they induce the *same bijection* between the index sets of the respective capsules of  $\mathcal{F}$ -prime-strips. There is an evident notion of composition of morphisms of  $\Theta$ NF-Hodge theaters.

**Corollary 5.6. (Isomorphisms of  $\Theta$ -Hodge Theaters, NF-Bridges,  $\Theta$ -Bridges, and  $\Theta$ NF-Hodge Theaters)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) *The natural functorially induced map from the set of isomorphisms between two  $\Theta$ -Hodge theaters to the set of isomorphisms between the respective associated  $\mathcal{D}$ -prime-strips [cf. the discussion preceding Example 5.4; Remark 5.2.1, (i)] is bijective.*

(ii) *The natural functorially induced map from the set of isomorphisms between two NF-bridges (respectively, two  $\Theta$ -bridges; two  $\Theta$ NF-Hodge theaters) to the set of isomorphisms between the respective associated  $\mathcal{D}$ -NF-bridges*

<!-- page 154 -->
(respectively, **associated  $\mathcal{D}$ - $\Theta$ -bridges; associated  $\mathcal{D}$ - $\Theta$ NF-Hodge theaters**) is bijective.

(iii) Given an NF-bridge and a  $\Theta$ -bridge, the set of capsule-full poly-isomorphisms between the respective capsules of  $\mathcal{F}$ -prime-strips which allow one to **glue** the given NF- and  $\Theta$ -bridges together to form a  $\Theta$ NF-Hodge theater forms an  $\mathbb{F}_l^*$ -**torsor**.

*Proof.* First, we consider assertion (i). Sorting through the data listed in the definition of a  $\Theta$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^\Theta$  [cf. Definition 3.6], one verifies immediately that the only data that is not contained in the *associated  $\mathcal{F}$ -prime-strip*  ${}^\dagger\mathfrak{F}_>$  [cf. the discussion preceding Example 5.4] is the *global data* of Definition 3.6, (c), and the *tempered Frobenioids* isomorphic to “ $\underline{\underline{\mathcal{F}}}_v$ ” [cf. Example 3.2, (i)] at the  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . That is to say, for  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$ , one verifies immediately that

$${}^\dagger\mathcal{F}_{>, \underline{v}} = {}^\dagger\underline{\underline{\mathcal{F}}}_v$$

[cf. Example 3.3, (i); Example 3.4, (i); Definition 3.6; Definition 5.2, (i)]. On the other hand, one verifies immediately that this *global data* may be obtained by applying the functorial algorithm “ ${}^\dagger\mathfrak{F} \mapsto {}^\dagger\mathfrak{F}^{\perp}$ ” summarized in the second display of Remark 5.2.1, (ii), to the *associated  $\mathcal{F}$ -prime-strips* that appear. Thus, assertion (i) follows by applying Corollary 5.3, (ii), to the *associated  $\mathcal{F}$ -prime-strips* and Corollary 5.3, (iv), to the various *tempered Frobenioids* at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ . This completes the proof of assertion (i). In light of assertion (i), assertions (ii), (iii) follow immediately from the definitions and Corollary 5.3, (i), (ii) [cf. also Proposition 4.8, (iii), in the case of assertion (iii)].  $\circ$ 

**Remark 5.6.1.** Observe that the various “**functorial dynamics**” studied in §4 — i.e., more precisely, analogues of Propositions 4.8, (i), (ii); 4.9; 4.11 — apply to the *NF-bridges*,  *$\Theta$ -bridges*, and  *$\Theta$ NF-Hodge theaters* studied in the present §5. Indeed, such analogues follow immediately from Corollaries 5.3, (ii), (iii); 5.6, (ii).

<!-- page 155 -->
## Section 6: Additive Combinatorial Teichmüller Theory

In the present §6, we discuss the **additive** analogue — i.e., which revolves around the “**functorial dynamics**” that arise from **labels**

$$\in \mathbb{F}_l$$

— of the “*multiplicative combinatorial Teichmüller theory*” developed in §4 for labels  $\in \mathbb{F}_l^*$ . These considerations lead naturally to certain enhancements of the various *Hodge theaters* considered in §5. On the other hand, despite the resemblance of the theory of the present §6 to the theory of §4, §5, the theory of the present §6 is, in certain respects — especially those respects that form the analogue of the theory of §5 — substantially *technically simpler*.

In the following, we fix a collection of *initial  $\Theta$ -data*

$$(\overline{F}/F, X_F, l, \underline{C}_K, \underline{\mathbb{V}}, \mathbb{V}_{\text{mod}}^{\text{bad}}, \underline{\epsilon})$$

as in Definition 3.1; also, we shall use the various notations introduced in Definition 3.1 for various objects associated to this initial  $\Theta$ -data.

### Definition 6.1.

(i) We shall write

$$\mathbb{F}_l^{\times \pm} \stackrel{\text{def}}{=} \mathbb{F}_l \rtimes \{\pm 1\}$$

for the group determined by forming the semi-direct product with respect to the natural inclusion  $\{\pm 1\} \hookrightarrow \mathbb{F}_l^\times$  and refer to an element of  $\mathbb{F}_l^{\times \pm}$  that maps to +1 (respectively, −1) via the natural surjection  $\mathbb{F}_l^{\times \pm} \rightarrow \{\pm 1\}$  as *positive* (respectively, *negative*). We shall refer to as an  $\mathbb{F}_l^\pm$ -group any set  $E$  equipped with a  $\{\pm 1\}$ -orbit of bijections  $E \xrightarrow{\sim} \mathbb{F}_l$ . Thus, any  $\mathbb{F}_l^\pm$ -group  $E$  is equipped with a natural  $\mathbb{F}_l$ -module structure. We shall refer to as an  $\mathbb{F}_l^\pm$ -torsor any set  $T$  equipped with an  $\mathbb{F}_l^{\times \pm}$ -orbit of bijections  $T \xrightarrow{\sim} \mathbb{F}_l$  [relative to the action of  $\mathbb{F}_l^{\times \pm}$  on  $\mathbb{F}_l$  by automorphisms of the form  $\mathbb{F}_l \ni z \mapsto \pm z + \lambda \in \mathbb{F}_l$ , for  $\lambda \in \mathbb{F}_l$ ]. Thus, if  $T$  is an  $\mathbb{F}_l^\pm$ -torsor, then the abelian group of automorphisms of the underlying set of  $\mathbb{F}_l$  given by the translations  $\mathbb{F}_l \ni z \mapsto z + \lambda \in \mathbb{F}_l$ , for  $\lambda \in \mathbb{F}_l$ , determines an abelian group

$$\text{Aut}_+(T)$$

of “*positive automorphisms*” of the underlying set of  $T$ . Moreover,  $\text{Aut}_+(T)$  is equipped with a natural structure of  $\mathbb{F}_l^\pm$ -group [such that the abelian group structure of  $\text{Aut}_+(T)$  coincides with the  $\mathbb{F}_l$ -module structure of  $\text{Aut}_+(T)$  induced by this  $\mathbb{F}_l^\pm$ -group structure]. Finally, if  $T$  is an  $\mathbb{F}_l^\pm$ -torsor, then we shall write

$$\text{Aut}_\pm(T)$$

for the group of automorphisms of the underlying set of  $T$  determined [relative to the  $\mathbb{F}_l^\pm$ -torsor structure on  $T$ ] by the group of automorphisms of the underlying set of  $\mathbb{F}_l$  given by  $\mathbb{F}_l^{\times \pm}$  [so  $\text{Aut}_+(T) \subseteq \text{Aut}_\pm(T)$  is the unique subgroup of index 2].

<!-- page 156 -->
(ii) Let

$${}^\dagger \mathfrak{D} = \{{}^\dagger \mathcal{D}_{\underline{v}}\}_{\underline{v} \in \mathbb{V}}$$

be a  *$\mathcal{D}$ -prime-strip* [relative to the given initial  $\Theta$ -data]. Observe [cf. the discussion of Definition 4.1, (i)] that if  $\underline{v} \in \mathbb{V}^{\text{non}}$ , then  $\pi_1({}^\dagger \mathcal{D}_{\underline{v}})$  determines, in a functorial fashion, a *topological* [in fact, profinite if  $\underline{v} \in \mathbb{V}^{\text{good}}$ ] *group* corresponding to “ $\underline{X}_{\underline{v}}$ ” [cf. Corollary 1.2 if  $\underline{v} \in \mathbb{V}^{\text{good}}$ ; [EtTh], Proposition 2.4, if  $\underline{v} \in \mathbb{V}^{\text{bad}}$ ], which contains  $\pi_1({}^\dagger \mathcal{D}_{\underline{v}})$  as an open subgroup; thus, if we write  ${}^\dagger \mathcal{D}_{\underline{v}}^\pm$  for  $\mathcal{B}(-)^0$  of this topological group, then we obtain a *natural morphism*  ${}^\dagger \mathcal{D}_{\underline{v}} \rightarrow {}^\dagger \mathcal{D}_{\underline{v}}^\pm$  [cf. §0]. In a similar vein, if  $\underline{v} \in \mathbb{V}^{\text{arc}}$ , then since  $\underline{X}_{\underline{v}}$  admits a  $K_{\underline{v}}$ -core, a routine translation into the “language of Aut-holomorphic orbispaces” of the argument given in the proof of Corollary 1.2 [cf. also [AbsTopIII], Corollary 2.4] reveals that  ${}^\dagger \mathcal{D}_{\underline{v}}$  determines, in a functorial fashion, an Aut-holomorphic orbispace  ${}^\dagger \mathcal{D}_{\underline{v}}^\pm$  corresponding to “ $\underline{X}_{\underline{v}}$ ”, together with a *natural morphism*  ${}^\dagger \mathcal{D}_{\underline{v}} \rightarrow {}^\dagger \mathcal{D}_{\underline{v}}^\pm$  of Aut-holomorphic orbispaces. Thus, in summary, one obtains a collection of data

$${}^\dagger \mathcal{D} \pm = \{{}^\dagger \mathcal{D}_{\underline{v}}^\pm\}_{\underline{v} \in \mathbb{V}}$$

completely determined by  ${}^\dagger \mathfrak{D}$ .

(iii) Suppose that we are in the situation of (ii). Then observe [cf. the discussion of Definition 4.1, (ii)] that by applying the *group-theoretic algorithm* of [AbsTopI], Lemma 4.5 [cf. also Remark 1.2.2, (ii), of the present paper], to the topological group  $\pi_1({}^\dagger \mathcal{D}_{\underline{v}})$  when  $\underline{v} \in \mathbb{V}^{\text{non}}$ , or by considering  $\pi_0(-)$  of a cofinal collection of “neighborhoods of infinity” [i.e., complements of compact subsets] of the underlying topological space of  ${}^\dagger \mathcal{D}_{\underline{v}}$  when  $\underline{v} \in \mathbb{V}^{\text{arc}}$ , it makes sense to speak of the *set of cusps* of  ${}^\dagger \mathcal{D}_{\underline{v}}$ ; a similar observation applies to  ${}^\dagger \mathcal{D}_{\underline{v}}^\pm$ , for  $\underline{v} \in \mathbb{V}$ . If  $\underline{v} \in \mathbb{V}$ , then we define a  $\pm$ -label class of cusps of  ${}^\dagger \mathcal{D}_{\underline{v}}$  to be the set of cusps of  ${}^\dagger \mathcal{D}_{\underline{v}}$  that lie over a single cusp [i.e., corresponding to an arbitrary element of the quotient “ $Q$ ” that appears in the definition of a “hyperbolic orbicurve of type  $(1, l\text{-tors})$ ” given in [EtTh], Definition 2.1] of  ${}^\dagger \mathcal{D}_{\underline{v}}^\pm$ ; write

$$\text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}})$$

for the *set of  $\pm$ -label classes of cusps* of  ${}^\dagger \mathcal{D}_{\underline{v}}$ . Thus, [for any  $\underline{v} \in \mathbb{V}!$ ]  $\text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}})$  admits a *natural action by*  $\mathbb{F}_l^\times$  [cf. [EtTh], Definition 2.1], as well as a *zero element*

$${}^\dagger \eta_{\underline{v}}^0 \in \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}})$$

and a  $\pm$ -canonical element

$${}^\dagger \eta_{\underline{v}}^\pm \in \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}})$$

— which is *well-defined up to multiplication by  $\pm 1$* , and which may be *constructed solely from*  ${}^\dagger \mathcal{D}_{\underline{v}}$  [cf. Definition 4.1, (ii)] — such that, relative to the *natural bijection*

$$\left\{ \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}}) \setminus \{{}^\dagger \eta_{\underline{v}}^0\} \right\} / \{\pm 1\} \xrightarrow{\sim} \text{LabCusp}({}^\dagger \mathcal{D}_{\underline{v}})$$

[cf. the notation of Definition 4.1, (ii)], we have  ${}^\dagger \eta_{\underline{v}}^\pm \mapsto {}^\dagger \eta_{\underline{v}}$ . In particular, we obtain a *natural bijection*

$$\text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}}) \xrightarrow{\sim} \mathbb{F}_l$$

<!-- page 157 -->
— which is *well-defined up to multiplication by  $\pm 1$*  and *compatible*, relative to the natural bijection to “LabCusp(−)” of the preceding display, with the natural bijection of the second display of Proposition 4.2. That is to say, in the terminology of (i),  $\text{LabCusp}^\pm(\dagger \mathcal{D}_{\underline{v}})$  is equipped with a *natural  $\mathbb{F}_l^\pm$ -group structure*. This  $\mathbb{F}_l^\pm$ -group structure determines a *natural surjection*

$$\text{Aut}(\dagger \mathcal{D}_{\underline{v}}) \twoheadrightarrow \{\pm 1\}$$

— i.e., by considering the induced automorphism of  $\text{LabCusp}^\pm(\dagger \mathcal{D}_{\underline{v}})$ . Write

$$\text{Aut}_+(\dagger \mathcal{D}_{\underline{v}}) \subseteq \text{Aut}(\dagger \mathcal{D}_{\underline{v}})$$

for the index two subgroup of “*positive automorphisms*” [i.e., the kernel of the above surjection] and  $\text{Aut}_-(\dagger \mathcal{D}_{\underline{v}}) \stackrel{\text{def}}{=} \text{Aut}(\dagger \mathcal{D}_{\underline{v}}) \setminus \text{Aut}_+(\dagger \mathcal{D}_{\underline{v}})$  [i.e., where “ $\setminus$ ” denotes the *set-theoretic complement*] for the subset of “*negative automorphisms*”. In a similar vein, we shall write

$$\text{Aut}_+(\dagger \mathfrak{D}) \subseteq \text{Aut}(\dagger \mathfrak{D})$$

for the subgroup of “*positive automorphisms*” [i.e., automorphisms each of whose components, for  $\underline{v} \in \mathbb{V}$ , is *positive*], and, if  $\alpha \in \{\pm 1\}^{\mathbb{V}}$  [i.e., where we write  $\{\pm 1\}^{\mathbb{V}}$  for the set of set-theoretic maps from  $\mathbb{V}$  to  $\{\pm 1\}$ ],

$$\text{Aut}_\alpha(\dagger \mathfrak{D}) \subseteq \text{Aut}(\dagger \mathfrak{D})$$

for the subset of “ *$\alpha$ -signed automorphisms*” [i.e., automorphisms each of whose components, for  $\underline{v} \in \mathbb{V}$ , is *positive* if  $\alpha(\underline{v}) = +1$  and *negative* if  $\alpha(\underline{v}) = -1$ ].

(iv) Suppose that we are in the situation of (ii). Let

$${}^\dagger \mathfrak{D} = \{{}^\dagger \mathcal{D}_{\underline{v}}\}_{\underline{v} \in \mathbb{V}}$$

be another  $\mathcal{D}$ -prime-strip [relative to the given initial  $\Theta$ -data]. Then for any  $\underline{v} \in \mathbb{V}$ , we shall refer to as a *+-full poly-isomorphism*  ${}^\dagger \mathcal{D}_{\underline{v}} \xrightarrow{\sim} {}^\dagger \mathcal{D}_{\underline{v}}$  any poly-isomorphism obtained as the  $\text{Aut}_+(\dagger \mathcal{D}_{\underline{v}})$ - [or, equivalently,  $\text{Aut}_+({}^\dagger \mathcal{D}_{\underline{v}})$ -] *orbit* of an isomorphism  ${}^\dagger \mathcal{D}_{\underline{v}} \xrightarrow{\sim} {}^\dagger \mathcal{D}_{\underline{v}}$ . In particular, if  ${}^\dagger \mathfrak{D} = {}^\dagger \mathfrak{D}$ , then there are precisely *two* +-full poly-isomorphisms  ${}^\dagger \mathcal{D}_{\underline{v}} \xrightarrow{\sim} {}^\dagger \mathcal{D}_{\underline{v}}$ , namely, the +-full poly-isomorphism determined by the identity isomorphism, which we shall refer to as *positive*, and the unique non-positive +-full poly-isomorphism, which we shall refer to as *negative*. In a similar vein, we shall refer to as a *+-full poly-isomorphism*  ${}^\dagger \mathfrak{D} \xrightarrow{\sim} {}^\dagger \mathfrak{D}$  any poly-isomorphism obtained as the  $\text{Aut}_+({}^\dagger \mathfrak{D})$ - [or, equivalently,  $\text{Aut}_+({}^\dagger \mathfrak{D})$ -] *orbit* of an isomorphism  ${}^\dagger \mathfrak{D} \xrightarrow{\sim} {}^\dagger \mathfrak{D}$ . In particular, if  ${}^\dagger \mathfrak{D} = {}^\dagger \mathfrak{D}$ , then the set of +-full poly-isomorphisms  ${}^\dagger \mathfrak{D} \xrightarrow{\sim} {}^\dagger \mathfrak{D}$  is in *natural bijective correspondence* [cf. the discussion of (iii) above] with the set  $\{\pm 1\}^{\mathbb{V}}$ ; we shall refer to the +-full poly-isomorphism  ${}^\dagger \mathfrak{D} \xrightarrow{\sim} {}^\dagger \mathfrak{D}$  that corresponds to  $\alpha \in \{\pm 1\}^{\mathbb{V}}$  as the  *$\alpha$ -signed +-full poly-isomorphism*. Finally, a *capsule-+-full poly-morphism* between capsules of  $\mathcal{D}$ -prime-strips

$$\{{}^\dagger \mathfrak{D}_t\}_{t \in T} \xrightarrow{\sim} \{{}^\dagger \mathfrak{D}_{t'}\}_{t' \in T'}$$

is defined to be a poly-morphism between two capsules of  $\mathcal{D}$ -prime-strips determined by *+-full poly-isomorphisms*  ${}^\dagger \mathfrak{D}_t \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{\iota(t)}$  [where  $t \in T$ ] between the constituent objects indexed by corresponding indices, relative to some *injection*  $\iota : T \hookrightarrow T'$ .

<!-- page 158 -->
(v) Write

$$\mathcal{D}^{\otimes \pm} \stackrel{\text{def}}{=} \mathcal{B}(\underline{X}_K)^0$$

[cf. §0; the situation discussed in Definition 4.1, (v)]. Thus, we have a *finite étale double covering*  $\mathcal{D}^{\otimes \pm} \rightarrow \mathcal{D}^{\otimes} = \mathcal{B}(\underline{C}_K)^0$ . Just as in the case of  $\mathcal{D}^{\otimes}$  [cf. Example 4.3, (i)], one may construct, in a *category-theoretic* fashion from  $\mathcal{D}^{\otimes \pm}$ , the *outer homomorphism*

$$\mathrm{Aut}(\mathcal{D}^{\otimes \pm}) \rightarrow GL_2(\mathbb{F}_l)/\{\pm 1\}$$

arising from the *l-torsion points* of the elliptic curve  $E_{\overline{F}}$  [i.e., from the Galois action on  $\Delta_X^{ab} \otimes \mathbb{F}_l$ ]. Moreover, it follows from the construction of  $\underline{X}_K$  that, relative to the *natural isomorphism*  $\mathrm{Aut}(\mathcal{D}^{\otimes \pm}) \xrightarrow{\sim} \mathrm{Aut}(\underline{X}_K)$  [cf., e.g., [AbsTopIII], Theorem 1.9], the *image* of the above outer homomorphism is equal to a subgroup of  $GL_2(\mathbb{F}_l)/\{\pm 1\}$  that contains a *Borel subgroup* of  $SL_2(\mathbb{F}_l)/\{\pm 1\}$  [cf. the discussion of Example 4.3, (i)] — i.e., the Borel subgroup corresponding to the *rank one quotient* of  $\Delta_X^{ab} \otimes \mathbb{F}_l$  that gives rise to the covering  $\underline{X}_K \rightarrow X_K$ . In particular, this rank one quotient determines a *natural surjective homomorphism*

$$\mathrm{Aut}(\mathcal{D}^{\otimes \pm}) \twoheadrightarrow \mathbb{F}_l^*$$

[which may be *reconstructed category-theoretically* from  $\mathcal{D}^{\otimes \pm}!$ ] — whose kernel we denote by  $\mathrm{Aut}_{\pm}(\mathcal{D}^{\otimes \pm}) \subseteq \mathrm{Aut}(\mathcal{D}^{\otimes \pm})$ . One verifies immediately that the subgroup  $\mathrm{Aut}_{\pm}(\mathcal{D}^{\otimes \pm}) \subseteq \mathrm{Aut}(\mathcal{D}^{\otimes \pm}) \xrightarrow{\sim} \mathrm{Aut}(\underline{X}_K)$  contains the subgroup  $\mathrm{Aut}_K(\underline{X}_K) \subseteq \mathrm{Aut}(\underline{X}_K)$  of *K-linear automorphisms* and acts *transitively* on the cusps of  $\underline{X}_K$ . Next, let us write  $\mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\otimes \pm}) \subseteq \mathrm{Aut}_{\pm}(\mathcal{D}^{\otimes \pm})$  for the subgroup [which may be *reconstructed category-theoretically* from  $\mathcal{D}^{\otimes \pm}!$ ] — cf. [AbsTopI], Lemma 4.5, as well as Remark 1.2.2, (ii), of the present paper] of automorphisms that *fix the cusps* of  $\underline{X}_K$ . Then one obtains *natural outer isomorphisms*

$$\mathrm{Aut}_K(\underline{X}_K) \xrightarrow{\sim} \mathrm{Aut}_{\pm}(\mathcal{D}^{\otimes \pm})/\mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\otimes \pm}) \xrightarrow{\sim} \mathbb{F}_l^{\times \pm}$$

[cf. the discussion preceding [EtTh], Definition 2.1] — where the second outer isomorphism depends, in an essential way, on the choice of the *cusp*  $\in$  of  $\underline{C}_K$  [cf. Definition 3.1, (f)]. Put another way, if we write  $\mathrm{Aut}_+(\mathcal{D}^{\otimes \pm}) \subseteq \mathrm{Aut}_{\pm}(\mathcal{D}^{\otimes \pm})$  for the unique index two subgroup containing  $\mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\otimes \pm})$ , then the cusp  $\in$  determines a *natural  $\mathbb{F}_l^{\pm}$ -group structure* on the subgroup

$$\mathrm{Aut}_+(\mathcal{D}^{\otimes \pm})/\mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\otimes \pm}) \subseteq \mathrm{Aut}_{\pm}(\mathcal{D}^{\otimes \pm})/\mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\otimes \pm})$$

[which corresponds to the subgroup  $\mathrm{Gal}(\underline{X}_K/X_K) \subseteq \mathrm{Aut}_K(\underline{X}_K)$  via the *natural outer isomorphisms* of the preceding display] and, in the notation of (vi) below, a *natural  $\mathbb{F}_l^{\pm}$ -torsor structure* on the set  $\mathrm{LabCusp}^{\pm}(\mathcal{D}^{\otimes \pm})$ . Write

$$\underline{\mathbb{V}}^{\pm} \stackrel{\text{def}}{=} \mathrm{Aut}_{\pm}(\mathcal{D}^{\otimes \pm}) \cdot \underline{\mathbb{V}} = \mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\otimes \pm}) \cdot \underline{\mathbb{V}} \subseteq \mathbb{V}(K)$$

[cf. the discussion of Example 4.3, (i); Remark 6.1.1 below] — where the “=” follows immediately from the *natural outer isomorphisms* discussed above. Then [by considering what happens at the elements of  $\underline{\mathbb{V}}^{\pm} \cap \underline{\mathbb{V}}^{\mathrm{bad}}$ ] one verifies immediately that the subgroup  $\mathrm{Aut}_{\pm}(\mathcal{D}^{\otimes \pm}) \subseteq \mathrm{Aut}(\mathcal{D}^{\otimes \pm}) \cong \mathrm{Aut}(\underline{X}_K)$  may be identified with the subgroup of  $\mathrm{Aut}(\underline{X}_K)$  that *stabilizes*  $\underline{\mathbb{V}}^{\pm}$ .

<!-- page 159 -->
(vi) Let

$${}^\dagger \mathcal{D}^{\circ\pm}$$

be any category isomorphic to  $\mathcal{D}^{\circ\pm}$ . Then just as in the discussion of (iii) in the case of “ $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ”, it makes sense [cf. [AbsTopI], Lemma 4.5, as well as Remark 1.2.2, (ii), of the present paper] to speak of the *set of cusps* of  ${}^\dagger \mathcal{D}^{\circ\pm}$ , as well as the *set of  $\pm$ -label classes of cusps*

$$\text{LabCusp}^\pm({}^\dagger \mathcal{D}^{\circ\pm})$$

— which, in this case, may be identified with the set of cusps of  ${}^\dagger \mathcal{D}^{\circ\pm}$ .

(vii) Recall from [AbsTopIII], Theorem 1.9 [applied via the “ $\Theta$ -approach” discussed in Remark 3.1.2], that [just as in the case of  $\mathcal{D}^\circ$  — cf. the discussion of Definition 4.1, (v)] there exists a *group-theoretic algorithm* for reconstructing, from  $\pi_1(\mathcal{D}^{\circ\pm})$  [cf. §0], the algebraic closure “ $\overline{F}$ ” of the base field “ $K$ ”, hence also the *set of valuations* “ $\mathbb{V}(\overline{F})$ ” from  $\mathcal{D}^{\circ\pm}$  [e.g., as a collection of topologies on  $\overline{F}$  — cf., e.g., [AbsTopIII], Corollary 2.8]. Moreover, for  $\underline{w} \in \mathbb{V}(K)^{\text{arc}}$ , let us recall [cf. Remark 3.1.2; [AbsTopIII], Corollaries 2.8, 2.9] that one may *reconstruct group-theoretically*, from  $\pi_1(\mathcal{D}^{\circ\pm})$ , the Aut-*holomorphic orbispace*  $\underline{\mathbb{X}}_w$  associated to  $\underline{X}_w$ . Let  ${}^\dagger \mathcal{D}^{\circ\pm}$  be as in (vi). Then let us write

$$\overline{\mathbb{V}}({}^\dagger \mathcal{D}^{\circ\pm})$$

for the set of valuations [i.e., “ $\mathbb{V}(\overline{F})$ ”], equipped with its natural  $\pi_1({}^\dagger \mathcal{D}^{\circ\pm})$ -action,

$$\mathbb{V}({}^\dagger \mathcal{D}^{\circ\pm}) \stackrel{\text{def}}{=} \overline{\mathbb{V}}({}^\dagger \mathcal{D}^{\circ\pm}) / \pi_1({}^\dagger \mathcal{D}^{\circ\pm})$$

for the quotient of  $\overline{\mathbb{V}}({}^\dagger \mathcal{D}^{\circ\pm})$  by  $\pi_1({}^\dagger \mathcal{D}^{\circ\pm})$  [i.e., “ $\mathbb{V}(K)$ ”], and, for  $\underline{w} \in \mathbb{V}({}^\dagger \mathcal{D}^{\circ\pm})^{\text{arc}}$ ,

$$\underline{\mathbb{X}}({}^\dagger \mathcal{D}^{\circ\pm}, \underline{w})$$

[i.e., “ $\underline{\mathbb{X}}_w$ ” — cf. the discussion of [AbsTopIII], Definition 5.1, (ii)] for the Aut-holomorphic orbispace obtained by applying these group-theoretic reconstruction algorithms to  $\pi_1({}^\dagger \mathcal{D}^{\circ\pm})$ . Now if  $\mathbb{U}$  is an arbitrary Aut-*holomorphic orbispace*, then let us define a *morphism*

$$\mathbb{U} \rightarrow {}^\dagger \mathcal{D}^{\circ\pm}$$

to be a morphism of Aut-holomorphic orbispaces [cf. [AbsTopIII], Definition 2.1, (ii)]  $\mathbb{U} \rightarrow \underline{\mathbb{X}}({}^\dagger \mathcal{D}^{\circ\pm}, \underline{w})$  for some  $\underline{w} \in \mathbb{V}({}^\dagger \mathcal{D}^{\circ\pm})^{\text{arc}}$ . Thus, it makes sense to speak of the pre-composite (respectively, post-composite) of such a morphism  $\mathbb{U} \rightarrow {}^\dagger \mathcal{D}^{\circ\pm}$  with a morphism of Aut-holomorphic orbispaces (respectively, with an isomorphism [cf. §0]  ${}^\dagger \mathcal{D}^{\circ\pm} \xrightarrow{\sim} {}^\dagger \mathcal{D}^{\circ\pm}$  [i.e., where  ${}^\dagger \mathcal{D}^{\circ\pm}$  is a category equivalent to  $\mathcal{D}^{\circ\pm}$ ]).

**Remark 6.1.1.** In fact, in the notation of Example 4.3, (i); Definition 6.1, (v), it is not difficult to verify [cf. Remark 3.1.2, (i)] that  $\underline{\mathbb{V}}^\pm = \underline{\mathbb{V}}^{\pm \text{un}} (\subseteq \mathbb{V}(K))$ .

## **Example 6.2. Model Base- $\Theta^\pm$ -Bridges.**

(i) In the following, let us think of  $\mathbb{F}_l$  as an  $\mathbb{F}_l^\pm$ -group [relative to the tautological  $\mathbb{F}_l^\pm$ -group structure]. Let

$$\mathfrak{D}_\succ = \{\mathcal{D}_{\succ, \underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}; \quad \mathfrak{D}_t = \{\mathcal{D}_{\underline{v}_t}\}_{\underline{v} \in \underline{\mathbb{V}}}$$

<!-- page 160 -->
— where  $t \in \mathbb{F}_l$ , and we use the notation  $\underline{v}_t$  to denote the pair  $(t, \underline{v})$  [cf. Example 4.3, (iv)] — be copies of the “tautological  $\mathcal{D}$ -prime-strip”  $\{\mathcal{D}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$  [cf. Examples 4.3, (iv); 4.4, (ii)]. For each  $t \in \mathbb{F}_l$ , write

$$\phi_{\underline{v}_t}^{\Theta^\pm} : \mathcal{D}_{\underline{v}_t} \rightarrow \mathcal{D}_{\prec, \underline{v}}; \quad \phi_t^{\Theta^\pm} : \mathfrak{D}_t \rightarrow \mathfrak{D}_{\prec}$$

for the respective *positive +-full poly-isomorphisms*, i.e., relative to the respective identifications with the “tautological  $\mathcal{D}$ -prime-strip”  $\{\mathcal{D}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$ . Write  $\mathfrak{D}_\pm$  for the *capsule*  $\{\mathfrak{D}_t\}_{t \in \mathbb{F}_l}$  [cf. the constructions of Example 4.4, (iv)] and

$$\phi_\pm^{\Theta^\pm} : \mathfrak{D}_\pm \rightarrow \mathfrak{D}_{\prec}$$

for the *collection of poly-morphisms*  $\{\phi_t^{\Theta^\pm}\}_{t \in \mathbb{F}_l}$ .

(ii) The collection of data

$$(\mathfrak{D}_\pm, \mathfrak{D}_{\prec}, \phi_\pm^{\Theta^\pm})$$

admits a *natural poly-automorphism of order two*  $-1_{\mathbb{F}_l}$  defined as follows: the poly-automorphism  $-1_{\mathbb{F}_l}$  acts on  $\mathbb{F}_l$  as *multiplication by*  $-1$  and induces the poly-isomorphisms  $\mathfrak{D}_t \xrightarrow{\sim} \mathfrak{D}_{-t}$  [for  $t \in \mathbb{F}_l$ ] and  $\mathfrak{D}_{\prec} \xrightarrow{\sim} \mathfrak{D}_{\prec}$  determined [i.e., relative to the respective identifications with the “tautological  $\mathcal{D}$ -prime-strip”  $\{\mathcal{D}_{\underline{v}}\}_{\underline{v} \in \underline{\mathbb{V}}}$  by the *+-full poly-automorphism* whose *sign* at every  $\underline{v} \in \underline{\mathbb{V}}$  is *negative*. One verifies immediately that  $-1_{\mathbb{F}_l}$ , defined in this way, is *compatible* [in the evident sense] with  $\phi_\pm^{\Theta^\pm}$ .

(iii) Let  $\alpha \in \{\pm 1\}^{\underline{\mathbb{V}}}$ . Then  $\alpha$  determines a *natural poly-automorphism*  $\alpha^{\Theta^\pm}$  of *order*  $\in \{1, 2\}$  of the collection of data

$$(\mathfrak{D}_\pm, \mathfrak{D}_{\prec}, \phi_\pm^{\Theta^\pm})$$

as follows: the poly-automorphism  $\alpha^{\Theta^\pm}$  acts on  $\mathbb{F}_l$  as the *identity* and on  $\mathfrak{D}_t$ , for  $t \in \mathbb{F}_l$ , and  $\mathfrak{D}_{\prec}$  as the  $\alpha$ -*signed +-full poly-automorphism*. One verifies immediately that  $\alpha^{\Theta^\pm}$ , defined in this way, is *compatible* [in the evident sense] with  $\phi_\pm^{\Theta^\pm}$ .

### **Example 6.3. Model Base- $\Theta^{\text{ell}}$ -Bridges.**

(i) In the following, let us think of  $\mathbb{F}_l$  as an  $\mathbb{F}_l^\pm$ -torsor [relative to the tautological  $\mathbb{F}_l^\pm$ -torsor structure]. Let

$$\mathfrak{D}_t = \{\mathcal{D}_{\underline{v}_t}\}_{\underline{v} \in \underline{\mathbb{V}}}$$

[for  $t \in \mathbb{F}_l$ ] and  $\mathfrak{D}_\pm$  be as in Example 6.2, (i);  $\mathcal{D}^{\odot \pm}$  as in Definition 6.1, (v). In the following, let us *fix* an *isomorphism of*  $\mathbb{F}_l^\pm$ -torsors

$$\text{LabCusp}^\pm(\mathcal{D}^{\odot \pm}) \xrightarrow{\sim} \mathbb{F}_l$$

[cf. the discussion of Definition 6.1, (v)], which we shall use to *identify*  $\text{LabCusp}^\pm(\mathcal{D}^{\odot \pm})$  with  $\mathbb{F}_l$ . Note that this identification induces an *isomorphism of groups*

$$\text{Aut}_\pm(\mathcal{D}^{\odot \pm})/\text{Aut}_{\text{csp}}(\mathcal{D}^{\odot \pm}) \xrightarrow{\sim} \mathbb{F}_l^{\times \pm}$$

<!-- page 161 -->
[cf. the discussion of Definition 6.1, (v)], which we shall use to *identify* the group  $\mathrm{Aut}_\pm(\mathcal{D}^{\odot\pm})/\mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\odot\pm})$  with the group  $\mathbb{F}_l^{\times\pm}$ . If  $\underline{v} \in \mathbb{V}^{\mathrm{good}} \cap \mathbb{V}^{\mathrm{non}}$  (respectively,  $\underline{v} \in \mathbb{V}^{\mathrm{bad}}$ ), then the natural restriction functor on finite étale coverings arising from the natural composite morphism  $\underline{X}_{\gamma_{\underline{v}}} \rightarrow \underline{X}_{\underline{v}} \rightarrow \underline{X}_K$  (respectively,  $\underline{X}_{\underline{v}} \rightarrow \underline{X}_{\underline{v}} \rightarrow \underline{X}_K$ ) determines [cf. Examples 3.2, (i); 3.3, (i)] a *natural morphism*  $\phi_{\bullet, \underline{v}}^{\Theta^{\mathrm{ell}}} : \mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}^{\odot\pm}$  [cf. the discussion of Example 4.3, (ii)]. If  $\underline{v} \in \mathbb{V}^{\mathrm{arc}}$ , then [cf. Example 3.4, (i)] we have a *tautological morphism*  $\mathcal{D}_{\underline{v}} = \mathbb{X}_{\gamma_{\underline{v}}} \rightarrow \mathbb{X}_{\underline{v}} \xrightarrow{\sim} \mathbb{X}(\mathcal{D}^{\odot\pm}, \underline{v})$ , hence a morphism  $\phi_{\bullet, \underline{v}}^{\Theta^{\mathrm{ell}}} : \mathcal{D}_{\underline{v}} \rightarrow \mathcal{D}^{\odot\pm}$  [cf. the discussion of Example 4.3, (iii)]. For arbitrary  $\underline{v} \in \mathbb{V}$ , write

$$\phi_{\underline{v}_0}^{\Theta^{\mathrm{ell}}} : \mathcal{D}_{\underline{v}_0} \rightarrow \mathcal{D}^{\odot\pm}$$

for the *poly-morphism* given by the collection of morphisms  $\mathcal{D}_{\underline{v}_0} \rightarrow \mathcal{D}^{\odot\pm}$  of the form

$$\beta \circ \phi_{\bullet, \underline{v}}^{\Theta^{\mathrm{ell}}} \circ \alpha$$

— where  $\alpha \in \mathrm{Aut}_+(\mathcal{D}_{\underline{v}_0})$ ;  $\beta \in \mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\odot\pm})$ ; we apply the tautological identification of  $\mathcal{D}_{\underline{v}}$  with  $\mathcal{D}_{\underline{v}_0}$  [cf. the discussion of Example 4.3, (ii), (iii), (iv)]. Write

$$\phi_0^{\Theta^{\mathrm{ell}}} : \mathfrak{D}_0 \rightarrow \mathcal{D}^{\odot\pm}$$

for the *poly-morphism* determined by the collection  $\{\phi_{\underline{v}_0}^{\Theta^{\mathrm{ell}}} : \mathcal{D}_{\underline{v}_0} \rightarrow \mathcal{D}^{\odot\pm}\}_{\underline{v} \in \mathbb{V}}$  [cf. the discussion of Example 4.3, (iv)]. Note that the presence of “ $\beta$ ” in the definition of  $\phi_{\underline{v}_0}^{\Theta^{\mathrm{ell}}}$  implies that it makes sense to *post-compose*  $\phi_0^{\Theta^{\mathrm{ell}}}$  with an element of  $\mathrm{Aut}_\pm(\mathcal{D}^{\odot\pm})/\mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\odot\pm}) \xrightarrow{\sim} \mathbb{F}_l^{\times\pm}$ . Thus, for any  $t \in \mathbb{F}_l \subseteq \mathbb{F}_l^{\times\pm}$ , let us write

$$\phi_t^{\Theta^{\mathrm{ell}}} : \mathfrak{D}_t \rightarrow \mathcal{D}^{\odot\pm}$$

for the result of *post-composing*  $\phi_0^{\Theta^{\mathrm{ell}}}$  with the “*poly-action*” [i.e., action via poly-automorphisms] of  $t$  on  $\mathcal{D}^{\odot\pm}$  [and *pre-composing* with the tautological identification of  $\mathfrak{D}_0$  with  $\mathfrak{D}_t$ ] and

$$\phi_{\pm}^{\Theta^{\mathrm{ell}}} : \mathfrak{D}_{\pm} \rightarrow \mathcal{D}^{\odot\pm}$$

for the collection of arrows  $\{\phi_t^{\Theta^{\mathrm{ell}}}\}_{t \in \mathbb{F}_l}$ .

(ii) Let  $\gamma \in \mathbb{F}_l^{\times\pm}$ . Then  $\gamma$  determines a *natural poly-automorphism*  $\gamma_{\pm}$  of  $\mathfrak{D}_{\pm}$  as follows: the automorphism  $\gamma_{\pm}$  acts on  $\mathbb{F}_l$  via the usual action of  $\mathbb{F}_l^{\times\pm}$  on  $\mathbb{F}_l$  and, for  $t \in \mathbb{F}_l$ , induces the *+-full poly-isomorphism*  $\mathfrak{D}_t \xrightarrow{\sim} \mathfrak{D}_{\gamma(t)}$  whose *sign* at every  $\underline{v} \in \mathbb{V}$  is equal to the sign of  $\gamma$  [cf. the construction of Example 6.2, (ii)]. Thus, we obtain a natural *poly-action* of  $\mathbb{F}_l^{\times\pm}$  on  $\mathfrak{D}_{\pm}$ . On the other hand, the isomorphism  $\mathrm{Aut}_\pm(\mathcal{D}^{\odot\pm})/\mathrm{Aut}_{\mathrm{csp}}(\mathcal{D}^{\odot\pm}) \xrightarrow{\sim} \mathbb{F}_l^{\times\pm}$  of (i) determines a natural *poly-action* of  $\mathbb{F}_l^{\times\pm}$  on  $\mathcal{D}^{\odot\pm}$ . Moreover, one verifies immediately that  $\phi_{\pm}^{\Theta^{\mathrm{ell}}}$  is *equivariant* with respect to these poly-actions of  $\mathbb{F}_l^{\times\pm}$  on  $\mathfrak{D}_{\pm}$  and  $\mathcal{D}^{\odot\pm}$ ; in particular, we obtain a *natural poly-action*

$$\mathbb{F}_l^{\times\pm} \curvearrowright (\mathfrak{D}_{\pm}, \mathcal{D}^{\odot\pm}, \phi_{\pm}^{\Theta^{\mathrm{ell}}})$$

of  $\mathbb{F}_l^{\times\pm}$  on the collection of data  $(\mathfrak{D}_{\pm}, \mathcal{D}^{\odot\pm}, \phi_{\pm}^{\Theta^{\mathrm{ell}}})$  [cf. the discussion of Example 4.3, (iv)].

<!-- page 162 -->
**Definition 6.4.** In the following, we shall write  $l^\pm \stackrel{\text{def}}{=} l^* + 1 = (l+1)/2$ . [Here, we recall that the notation “ $l^*$ ” was introduced at the beginning of §4.]

(i) We define a *base- $\Theta^\pm$ -bridge*, or  $\mathcal{D}\text{-}\Theta^\pm\text{-bridge}$ , [relative to the given initial  $\Theta$ -data] to be a poly-morphism

$${}^\dagger \mathfrak{D}_T \xrightarrow{{}^\dagger \phi_\pm^{\Theta^\pm}} {}^\dagger \mathfrak{D}_\prec$$

— where  ${}^\dagger \mathfrak{D}_\prec$  is a  $\mathcal{D}$ -prime-strip;  $T$  is an  $\mathbb{F}_l^\pm$ -group;  ${}^\dagger \mathfrak{D}_T = \{{}^\dagger \mathfrak{D}_t\}_{t \in T}$  is a *capsule of  $\mathcal{D}$ -prime-strips*, indexed by [the underlying set of]  $T$  — such that there exist isomorphisms

$$\mathfrak{D}_\prec \xrightarrow{\sim} {}^\dagger \mathfrak{D}_\prec, \quad \mathfrak{D}_\pm \xrightarrow{\sim} {}^\dagger \mathfrak{D}_T$$

— where we require that the bijection of index sets  $\mathbb{F}_l \xrightarrow{\sim} T$  induced by the second isomorphism determine an *isomorphism of  $\mathbb{F}_l^\pm$ -groups* — conjugation by which maps  $\phi_\pm^{\Theta^\pm} \mapsto {}^\dagger \phi_\pm^{\Theta^\pm}$ . In this situation, we shall write

$${}^\dagger \mathfrak{D}_{|T|}$$

for the  $l^\pm$ -capsule obtained from the  $l$ -capsule  ${}^\dagger \mathfrak{D}_T$  by forming the quotient  $|T|$  of the index set  $T$  of this underlying capsule by the action of  $\{\pm 1\}$  and identifying the components of the capsule  ${}^\dagger \mathfrak{D}_T$  indexed by the elements in the fibers of the quotient  $T \rightarrow |T|$  via the constituent poly-morphisms of  ${}^\dagger \phi_\pm^{\Theta^\pm} = \{{}^\dagger \phi_t^{\Theta^\pm}\}_{t \in T}$  [so each constituent  $\mathcal{D}$ -prime-strip of  ${}^\dagger \mathfrak{D}_{|T|}$  is only well-defined up to a *positive automorphism*, but this *indeterminacy* will not affect applications of this construction — cf. Propositions 6.7; 6.8, (ii); 6.9, (i), below]. Also, we shall write

$${}^\dagger \mathfrak{D}_{T^*}$$

for the  $l^*$ -capsule determined by the subset  $T^* \stackrel{\text{def}}{=} |T| \setminus \{0\}$  of nonzero elements of  $|T|$ . We define a(n) *[iso]morphism of  $\mathcal{D}\text{-}\Theta^\pm\text{-bridges}$* 

$$({}^\dagger \mathfrak{D}_T \xrightarrow{{}^\dagger \phi_\pm^{\Theta^\pm}} {}^\dagger \mathfrak{D}_\prec) \rightarrow ({}^\dagger \mathfrak{D}_{T'} \xrightarrow{{}^\dagger \phi_\pm^{\Theta^\pm}} {}^\dagger \mathfrak{D}_\prec)$$

to be a pair of poly-morphisms

$${}^\dagger \mathfrak{D}_T \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{T'}; \quad {}^\dagger \mathfrak{D}_\prec \xrightarrow{\sim} {}^\dagger \mathfrak{D}_\prec$$

— where  ${}^\dagger \mathfrak{D}_T \xrightarrow{\sim} {}^\dagger \mathfrak{D}_{T'}$  is a *capsule-+-full poly-isomorphism* whose induced morphism on index sets  $T \xrightarrow{\sim} T'$  is an *isomorphism of  $\mathbb{F}_l^\pm$ -groups*;  ${}^\dagger \mathfrak{D}_\prec \xrightarrow{\sim} {}^\dagger \mathfrak{D}_\prec$  is a *+-full poly-isomorphism* — which are *compatible* with  ${}^\dagger \phi_\pm^{\Theta^\pm}$ ,  ${}^\dagger \phi_\pm^{\Theta^\pm}$ . There is an evident notion of composition of morphisms of  $\mathcal{D}\text{-}\Theta^\pm\text{-bridges}$ .

(ii) We define a *base- $\Theta^{\text{ell}}$ -bridge* [i.e., a “*base- $\Theta$ -elliptic-bridge*”], or  $\mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridge}$ , [relative to the given initial  $\Theta$ -data] to be a poly-morphism

$${}^\dagger \mathfrak{D}_T \xrightarrow{{}^\dagger \phi_\pm^{\Theta^{\text{ell}}}} {}^\dagger \mathcal{D}^{\odot \pm}$$

— where  ${}^\dagger \mathcal{D}^{\odot \pm}$  is a *category equivalent to  $\mathcal{D}^{\odot \pm}$* ;  $T$  is an  $\mathbb{F}_l^\pm$ -torsor;  ${}^\dagger \mathfrak{D}_T = \{{}^\dagger \mathfrak{D}_t\}_{t \in T}$  is a *capsule of  $\mathcal{D}$ -prime-strips*, indexed by [the underlying set of]  $T$  — such that there exist isomorphisms

$$\mathcal{D}^{\odot \pm} \xrightarrow{\sim} {}^\dagger \mathcal{D}^{\odot \pm}, \quad \mathfrak{D}_\pm \xrightarrow{\sim} {}^\dagger \mathfrak{D}_T$$

<!-- page 163 -->
— where we require that the bijection of index sets  $\mathbb{F}_l \xrightarrow{\sim} T$  induced by the second isomorphism determine an *isomorphism of  $\mathbb{F}_l^\pm$ -torsors* — conjugation by which maps  $\phi_\pm^{\Theta^{\text{ell}}} \mapsto ^\dagger \phi_\pm^{\Theta^{\text{ell}}}$ . We define a(n) *[iso]morphism of  $\mathcal{D}\text{-}\Theta^{\text{ell}}$ -bridges*

$$(\dagger \mathfrak{D}_T \xrightarrow{^\dagger \phi_\pm^{\Theta^{\text{ell}}}} ^\dagger \mathcal{D}^{\odot \pm}) \rightarrow (\dagger \mathfrak{D}_{T'} \xrightarrow{^\dagger \phi_\pm^{\Theta^{\text{ell}}}} ^\dagger \mathcal{D}^{\odot \pm})$$

to be a pair of poly-morphisms

$$^\dagger \mathfrak{D}_T \xrightarrow{\sim} ^\dagger \mathfrak{D}_{T'}; \quad ^\dagger \mathcal{D}^{\odot \pm} \xrightarrow{\sim} ^\dagger \mathcal{D}^{\odot \pm}$$

— where  $^\dagger \mathfrak{D}_T \xrightarrow{\sim} ^\dagger \mathfrak{D}_{T'}$  is a *capsule+-full poly-isomorphism* whose induced morphism on index sets  $T \xrightarrow{\sim} T'$  is an *isomorphism of  $\mathbb{F}_l^\pm$ -torsors*;  $^\dagger \mathcal{D}^{\odot \pm} \rightarrow ^\dagger \mathcal{D}^{\odot \pm}$  is a poly-morphism which is an  $\text{Aut}_{\text{csp}}(^\dagger \mathcal{D}^{\odot \pm})$ - [or, equivalently,  $\text{Aut}_{\text{csp}}(^\dagger \mathcal{D}^{\odot \pm})$ -] *orbit* of isomorphisms — which are *compatible* with  $^\dagger \phi_\pm^{\Theta^{\text{ell}}}$ ,  $^\dagger \phi_\pm^{\Theta^{\text{ell}}}$ . There is an evident notion of composition of morphisms of  $\mathcal{D}\text{-}\Theta^{\text{ell}}$ -bridges.

(iii) We define a *base- $\Theta^{\pm \text{ell}}$ -Hodge theater*, or  $\mathcal{D}\text{-}\Theta^{\pm \text{ell}}$ -Hodge theater, [relative to the given initial  $\Theta$ -data] to be a collection of data

$$^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}\text{-}\Theta^{\pm \text{ell}}} = (\dagger \mathfrak{D}_\prec \xleftarrow{^\dagger \phi_\pm^{\Theta^\pm}} ^\dagger \mathfrak{D}_T \xrightarrow{^\dagger \phi_\pm^{\Theta^{\text{ell}}}} ^\dagger \mathcal{D}^{\odot \pm})$$

— where  $T$  is an  $\mathbb{F}_l^\pm$ -group;  $^\dagger \phi_\pm^{\Theta^\pm}$  is a  $\mathcal{D}\text{-}\Theta^\pm$ -bridge;  $^\dagger \phi_\pm^{\Theta^{\text{ell}}}$  is a  $\mathcal{D}\text{-}\Theta^{\text{ell}}$ -bridge [relative to the  $\mathbb{F}_l^\pm$ -torsor structure determined by the  $\mathbb{F}_l^\pm$ -group structure on  $T$ ] — such that there exist isomorphisms

$$\mathfrak{D}_\prec \xrightarrow{\sim} ^\dagger \mathfrak{D}_\prec; \quad \mathfrak{D}_\pm \xrightarrow{\sim} ^\dagger \mathfrak{D}_T; \quad \mathcal{D}^{\odot \pm} \xrightarrow{\sim} ^\dagger \mathcal{D}^{\odot \pm}$$

conjugation by which maps  $\phi_\pm^{\Theta^\pm} \mapsto ^\dagger \phi_\pm^{\Theta^\pm}$ ,  $\phi_\pm^{\Theta^{\text{ell}}} \mapsto ^\dagger \phi_\pm^{\Theta^{\text{ell}}}$ . A(n) *[iso]morphism of  $\mathcal{D}\text{-}\Theta^{\pm \text{ell}}$ -Hodge theaters* is defined to be a pair of morphisms between the respective associated  $\mathcal{D}\text{-}\Theta^\pm$ - and  $\mathcal{D}\text{-}\Theta^{\text{ell}}$ -bridges that are *compatible* with one another in the sense that they induce the *same poly-isomorphism* between the respective capsules of  $\mathcal{D}$ -prime-strips. There is an evident notion of composition of morphisms of  $\mathcal{D}\text{-}\Theta^{\pm \text{ell}}$ -Hodge theaters.

The following *additive* analogue of Proposition 4.7 follows immediately from the various definitions involved. Put another way, the content of Proposition 6.5 below may be thought of as a sort of “*intrinsic version*” of the constructions carried out in Examples 6.2, 6.3.

**Proposition 6.5.** (Transport of  $\pm$ -Label Classes of Cusps via Base-Bridges) *Let*

$$^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}\text{-}\Theta^{\pm \text{ell}}} = (\dagger \mathfrak{D}_\prec \xleftarrow{^\dagger \phi_\pm^{\Theta^\pm}} ^\dagger \mathfrak{D}_T \xrightarrow{^\dagger \phi_\pm^{\Theta^{\text{ell}}}} ^\dagger \mathcal{D}^{\odot \pm})$$

*be a  $\mathcal{D}\text{-}\Theta^{\pm \text{ell}}$ -Hodge theater [relative to the given initial  $\Theta$ -data]. Then:*

(i) *For each  $\underline{v} \in \mathbb{V}$ ,  $t \in T$ , the  $\mathcal{D}\text{-}\Theta^{\text{ell}}$ -bridge  $^\dagger \phi_\pm^{\Theta^{\text{ell}}}$  induces a [single, well-defined!] bijection of sets of  $\pm$ -label classes of cusps*

$$^\dagger \zeta_{\underline{v}_t}^{\Theta^{\text{ell}}} : \text{LabCusp}^\pm(\dagger \mathcal{D}_{\underline{v}_t}) \xrightarrow{\sim} \text{LabCusp}^\pm(\dagger \mathcal{D}^{\odot \pm})$$

<!-- page 164 -->
that is **compatible** with the respective  $\mathbb{F}_l^\pm$ -torsor structures. Moreover, for  $\underline{w} \in \underline{\mathbb{V}}$ , the bijection

$${}^\dagger \xi_{\underline{v}_t, \underline{w}_t} \stackrel{\text{def}}{=} ({}^\dagger \zeta_{\underline{w}_t}^{\Theta^{\text{ell}}}}^{-1} \circ ({}^\dagger \zeta_{\underline{v}_t}^{\Theta^{\text{ell}}}) : \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}_t}) \xrightarrow{\sim} \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{w}_t})$$

is **compatible** with the respective  $\mathbb{F}_l^\pm$ -group structures. Write

$$\text{LabCusp}^\pm({}^\dagger \mathfrak{D}_t)$$

for the  $\mathbb{F}_l^\pm$ -group obtained by identifying the various  $\mathbb{F}_l^\pm$ -groups  $\text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}_t})$ , as  $\underline{v}$  ranges over the elements of  $\underline{\mathbb{V}}$ , via the various  ${}^\dagger \xi_{\underline{v}_t, \underline{w}_t}^{\Theta^{\text{ell}}}$ . Finally, the various  ${}^\dagger \zeta_{\underline{v}_t}^{\Theta^{\text{ell}}}$  determine a [single, well-defined!] bijection

$${}^\dagger \zeta_t^{\Theta^{\text{ell}}} : \text{LabCusp}^\pm({}^\dagger \mathfrak{D}_t) \xrightarrow{\sim} \text{LabCusp}^\pm({}^\dagger \mathcal{D}^{\odot \pm})$$

— which is compatible with the respective  $\mathbb{F}_l^\pm$ -torsor structures.

(ii) For each  $\underline{v} \in \underline{\mathbb{V}}$ ,  $t \in T$ , the  $\mathcal{D}\text{-}\Theta^\pm\text{-bridge} {}^\dagger \phi_\pm^{\Theta^\pm}$  induces a [single, well-defined!] bijection of sets of  $\pm$ -label classes of cusps

$${}^\dagger \zeta_{\underline{v}_t}^{\Theta^\pm} : \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}_t}) \xrightarrow{\sim} \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\prec, \underline{v}})$$

that is **compatible** with the respective  $\mathbb{F}_l^\pm$ -group structures. Moreover, for  $\underline{w} \in \underline{\mathbb{V}}$ , the bijections

$$\begin{aligned} {}^\dagger \xi_{\prec, \underline{v}, \underline{w}}^{\Theta^\pm} &\stackrel{\text{def}}{=} ({}^\dagger \zeta_{\underline{w}_0}^{\Theta^\pm}) \circ {}^\dagger \xi_{\underline{v}_0, \underline{w}_0}^{\Theta^{\text{ell}}} \circ ({}^\dagger \zeta_{\underline{v}_0}^{\Theta^\pm})^{-1} : \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\prec, \underline{v}}) \xrightarrow{\sim} \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\prec, \underline{w}}); \\ {}^\dagger \xi_{\underline{v}_t, \underline{w}_t}^{\Theta^\pm} &\stackrel{\text{def}}{=} ({}^\dagger \zeta_{\underline{w}_t}^{\Theta^\pm})^{-1} \circ {}^\dagger \xi_{\prec, \underline{v}, \underline{w}}^{\Theta^\pm} \circ ({}^\dagger \zeta_{\underline{v}_t}^{\Theta^\pm}) : \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{v}_t}) \xrightarrow{\sim} \text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\underline{w}_t}) \end{aligned}$$

— where, by abuse of notation, we write “0” for the zero element of the  $\mathbb{F}_l^\pm$ -group  $T$  — are **compatible** with the respective  $\mathbb{F}_l^\pm$ -group structures, and we have  ${}^\dagger \xi_{\underline{v}_t, \underline{w}_t}^{\Theta^\pm} = {}^\dagger \xi_{\underline{v}_t, \underline{w}_t}^{\Theta^{\text{ell}}}$ . Write

$$\text{LabCusp}^\pm({}^\dagger \mathfrak{D}_{\prec})$$

for the  $\mathbb{F}_l^\pm$ -group obtained by identifying the various  $\mathbb{F}_l^\pm$ -groups  $\text{LabCusp}^\pm({}^\dagger \mathcal{D}_{\prec, \underline{v}})$ , as  $\underline{v}$  ranges over the elements of  $\underline{\mathbb{V}}$ , via the various  ${}^\dagger \xi_{\prec, \underline{v}, \underline{w}}^{\Theta^\pm}$ . Finally, for any  $t \in T$ , the various  ${}^\dagger \zeta_{\underline{v}_t}^{\Theta^\pm}$ ,  ${}^\dagger \zeta_{\underline{v}_t}^{\Theta^{\text{ell}}}$  determine, respectively, a [single, well-defined!] bijection

$${}^\dagger \zeta_t^{\Theta^\pm} : \text{LabCusp}^\pm({}^\dagger \mathfrak{D}_t) \xrightarrow{\sim} \text{LabCusp}^\pm({}^\dagger \mathfrak{D}_{\prec})$$

— which is compatible with the respective  $\mathbb{F}_l^\pm$ -group structures.

(iii) The assignment

$$T \ni t \mapsto {}^\dagger \zeta_t^{\Theta^{\text{ell}}}(0) \in \text{LabCusp}^\pm({}^\dagger \mathcal{D}^{\odot \pm})$$

— where, by abuse of notation, we write “0” for the zero element of the  $\mathbb{F}_l^\pm$ -group  $\text{LabCusp}^\pm({}^\dagger \mathfrak{D}_t)$  — determines a [single, well-defined!] bijection

$$({}^\dagger \zeta_\pm)^{-1} : T \xrightarrow{\sim} \text{LabCusp}^\pm({}^\dagger \mathcal{D}^{\odot \pm})$$

<!-- page 165 -->
[i.e., whose inverse we denote by  ${}^\dagger\zeta_\pm$ ] — which is **compatible** with the respective  $\mathbb{F}_l^\pm$ -torsor structures. Moreover, for any  $t \in T$ , the composite bijection

$$({}^\dagger\zeta_0^{\Theta^{\text{ell}}})^{-1} \circ ({}^\dagger\zeta_t^{\Theta^{\text{ell}}}) \circ ({}^\dagger\zeta_t^{\Theta^\pm})^{-1} \circ ({}^\dagger\zeta_0^{\Theta^\pm}) : \text{LabCusp}^\pm({}^\dagger\mathfrak{D}_0) \xrightarrow{\sim} \text{LabCusp}^\pm({}^\dagger\mathfrak{D}_0)$$

coincides with the automorphism of the set  $\text{LabCusp}^\pm({}^\dagger\mathfrak{D}_0)$  determined, relative to the  $\mathbb{F}_l^\pm$ -group structure on this set, by the action of  $({}^\dagger\zeta_0^{\Theta^{\text{ell}}})^{-1}(({}^\dagger\zeta_\pm)^{-1}(t))$ .

(iv) Let  $\alpha \in \text{Aut}_\pm({}^\dagger\mathcal{D}^{\otimes \pm})/\text{Aut}_{\text{csp}}({}^\dagger\mathcal{D}^{\otimes \pm})$ . Then if one replaces  ${}^\dagger\phi_\pm^{\Theta^{\text{ell}}}$  by  $\alpha \circ {}^\dagger\phi_\pm^{\Theta^{\text{ell}}}$  [cf. Proposition 6.6, (iv), below], then the resulting “ ${}^\dagger\zeta_t^{\Theta^{\text{ell}}}$ ” is related to the “ ${}^\dagger\zeta_t^{\Theta^{\text{ell}}}$ ” determined by the original  ${}^\dagger\phi_\pm^{\Theta^{\text{ell}}}$  by post-composition with the image of  $\alpha$  via the **natural bijection** [cf. the discussion of Definition 6.1, (v)]

$$\text{Aut}_\pm({}^\dagger\mathcal{D}^{\otimes \pm})/\text{Aut}_{\text{csp}}({}^\dagger\mathcal{D}^{\otimes \pm}) \xrightarrow{\sim} \text{Aut}_\pm(\text{LabCusp}^\pm({}^\dagger\mathcal{D}^{\otimes \pm})) \quad (\cong \mathbb{F}_l^{\times \pm})$$

determined by the tautological action of  $\text{Aut}_\pm({}^\dagger\mathcal{D}^{\otimes \pm})/\text{Aut}_{\text{csp}}({}^\dagger\mathcal{D}^{\otimes \pm})$  on the set of  $\pm$ -label classes of cusps  $\text{LabCusp}^\pm({}^\dagger\mathcal{D}^{\otimes \pm})$ .

Next, let us observe that it follows immediately from the various definitions involved [cf. the discussion of Definition 6.1; Examples 6.2, 6.3], together with the explicit description of the various *poly-automorphisms* discussed in Examples 6.2, (ii), (iii); 6.3, (ii) [cf. also the various properties discussed in Proposition 6.5], that we have the following *additive* analogue of Proposition 4.8.

**Proposition 6.6. (First Properties of Base- $\Theta^\pm$ -Bridges, Base- $\Theta^{\text{ell}}$ -Bridges, and Base- $\Theta^{\pm\text{ell}}$ -Hodge Theaters)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) *The set of isomorphisms between two  $\mathcal{D}$ - $\Theta^\pm$ -bridges forms a torsor over the group*

$$\{\pm 1\} \times \left( \{\pm 1\}^{\vee} \right)$$

— where the first (respectively, second) factor corresponds to poly-automorphisms of the sort described in Example 6.2, (ii) (respectively, Example 6.2, (iii)). Moreover, the first factor may be thought of as corresponding to the induced isomorphisms of  $\mathbb{F}_l^\pm$ -groups between the index sets of the capsules involved.

(ii) *The set of isomorphisms between two  $\mathcal{D}$ - $\Theta^{\text{ell}}$ -bridges forms an  $\mathbb{F}_l^{\times \pm}$ -torsor — i.e., more precisely, a torsor over a finite group that is equipped with a natural outer isomorphism to  $\mathbb{F}_l^{\times \pm}$ . Moreover, this set of isomorphisms maps bijectively, by considering the induced bijections, to the set of isomorphisms of  $\mathbb{F}_l^\pm$ -torsors between the index sets of the capsules involved.*

(iii) *The set of isomorphisms between two  $\mathcal{D}$ - $\Theta^{\pm\text{ell}}$ -Hodge theaters forms a  $\{\pm 1\}$ -torsor. Moreover, this set of isomorphisms maps bijectively, by considering the induced bijections, to the set of isomorphisms of  $\mathbb{F}_l^\pm$ -groups between the index sets of the capsules involved.*

<!-- page 166 -->
(iv) Given a  $\mathcal{D}\text{-}\Theta^\pm\text{-bridge}$  and a  $\mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridge}$ , the set of capsule-+-full polyisomorphisms between the respective capsules of  $\mathcal{D}\text{-prime-strips}$  which allow one to **glue** the given  $\mathcal{D}\text{-}\Theta^\pm\text{-}$  and  $\mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridges}$  together to form a  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{-Hodge}$  theater forms a **torsor** over the group

$$\mathbb{F}_l^{\times \pm} \times \left( \{\pm 1\}^{\mathbb{V}} \right)$$

— where the first factor corresponds to the  $\mathbb{F}_l^{\times \pm}$  of (ii); the subgroup  $\{\pm 1\} \times \left( \{\pm 1\}^{\mathbb{V}} \right)$  corresponds to the group of (i). Moreover, the first factor may be thought of as corresponding to the induced isomorphisms of  $\mathbb{F}_l^\pm\text{-torsors}$  between the index sets of the capsules involved.

(v) Given a  $\mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridge}$ , there exists a [relatively simple — cf. the discussion of Example 6.2, (i)] **functorial algorithm** for constructing, up to an  $\mathbb{F}_l^{\times \pm}\text{-indeterminacy}$  [cf. (ii), (iv)], from the given  $\mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridge}$  a  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{-Hodge}$  theater whose underlying  $\mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridge}$  is the given  $\mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridge}$ .

$$\begin{array}{c}
 [-l^* < \dots < -2 < -1 < 0 < 1 < 2 < \dots < l^*] \\
 \mathfrak{D}_{\succ} = /^\pm \\
 \uparrow \quad \phi_\pm^{\Theta^\pm} \\
 \{\pm 1\} \quad \curvearrowright \quad (-l^* < \dots < -2 < -1 < 0 < 1 < 2 < \dots < l^*) \\
 (/^\pm \quad \quad \quad /^\pm \quad \quad /^\pm \quad \quad /^\pm \quad \quad /^\pm) \\
 \mathfrak{D}_T \\
 \downarrow \quad \phi_\pm^{\Theta^{\text{ell}}} \\
 \pm \quad \longrightarrow \quad \pm \\
 \nearrow \quad \quad \quad \downarrow \\
 \pm \quad \mathbb{F}_l^{\times \pm} \curvearrowright \quad \pm \\
 \uparrow \quad \mathcal{D}^{\odot \pm} = \quad \downarrow \\
 \pm \quad \mathcal{B}(\underline{X}_K)^0 \quad \pm \\
 \searrow \quad \quad \quad \checkmark \\
 \pm \quad \dots \quad \pm
 \end{array}$$

![Fig. 6.1 (picture of the figure from the PDF)](figures/IUTch-I/p166-fig-6.1.png)

Fig. 6.1: The combinatorial structure of a  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{-Hodge}$  theater

**Remark 6.6.1.** The underlying combinatorial structure of a  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{-Hodge}$  theater — or, essentially equivalently [cf. Definition 6.11, Corollary 6.12 below], of

<!-- page 167 -->
a  $\Theta^{\pm\text{ell}}$ -Hodge theater — is illustrated in Fig. 6.1 above. Thus, Fig. 6.1 may be thought of as a sort of *additive* analogue of the *multiplicative* situation illustrated in Fig. 4.4. In Fig. 6.1, the “ $\uparrow$ ” corresponds to the associated  $[\mathcal{D}-]\Theta^{\pm}\text{-bridge}$ , while the “ $\downarrow$ ” corresponds to the associated  $[\mathcal{D}-]\Theta^{\text{ell}}\text{-bridge}$ ; the “ $/^{\pm}\text{’s}$ ” denote  $\mathcal{D}$ -prime-strips.

**Proposition 6.7. (Base- $\Theta$ -Bridges Associated to Base- $\Theta^{\pm}\text{-Bridges}$ )** *Relative to a fixed collection of initial  $\Theta$ -data, let*

$${}^{\dagger}\mathfrak{D}_T \xrightarrow{{}^{\dagger}\phi_{\pm}^{\Theta^{\pm}}} {}^{\dagger}\mathfrak{D}_{\succ}$$

be a  $\mathcal{D}\text{-}\Theta^{\pm}\text{-bridge}$ , as in Definition 6.4, (i). Then by replacing  ${}^{\dagger}\mathfrak{D}_T$  by  ${}^{\dagger}\mathfrak{D}_{T^*}$  [cf. Definition 6.4, (i)], identifying the  $\mathcal{D}$ -prime-strip  ${}^{\dagger}\mathfrak{D}_{\succ}$  with the  $\mathcal{D}$ -prime-strip  ${}^{\dagger}\mathfrak{D}_0$  via  ${}^{\dagger}\phi_0^{\Theta^{\pm}}$  [cf. the discussion of Definition 6.4, (i)] to form a  $\mathcal{D}$ -prime-strip  ${}^{\dagger}\mathfrak{D}_{\succ}$ , replacing the various +-full poly-morphisms that occur in  ${}^{\dagger}\phi_{\pm}^{\Theta^{\pm}}$  at the  $\underline{v} \in \underline{\mathbb{V}}^{\text{good}}$  by the corresponding full poly-morphisms, and replacing the various +-full poly-morphisms that occur in  ${}^{\dagger}\phi_{\pm}^{\Theta^{\pm}}$  at the  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$  by the poly-morphisms described [via group-theoretic algorithms!] in Example 4.4, (i), (ii), we obtain a **functorial algorithm** for constructing a [well-defined, up to a unique isomorphism!]  $\mathcal{D}\text{-}\Theta\text{-bridge}$ 

$${}^{\dagger}\mathfrak{D}_{T^*} \xrightarrow{{}^{\dagger}\phi_*^{\Theta}} {}^{\dagger}\mathfrak{D}_{\succ}$$

as in Definition 4.6, (ii). Thus, the newly constructed  $\mathcal{D}\text{-}\Theta\text{-bridge}$  is related to the given  $\mathcal{D}\text{-}\Theta^{\pm}\text{-bridge}$  via the following correspondences:

$${}^{\dagger}\mathfrak{D}_T|_{(T \setminus \{0\})} \mapsto {}^{\dagger}\mathfrak{D}_{T^*}; \quad {}^{\dagger}\mathfrak{D}_0, {}^{\dagger}\mathfrak{D}_{\succ} \mapsto {}^{\dagger}\mathfrak{D}_{\succ}$$

— each of which maps **precisely two**  $\mathcal{D}$ -prime-strips to a **single**  $\mathcal{D}$ -prime-strip.

*Proof.* The various assertions of Proposition 6.7 follow immediately from the various definitions involved.  $\circ$ 

Next, we consider *additive* analogues of Propositions 4.9, 4.11; Corollary 4.12.

**Proposition 6.8. (Symmetries arising from Forgetful Functors)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) **(Base- $\Theta^{\text{ell}}$ -Bridges)** *The operation of associating to a  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}$ -Hodge theater the underlying  $\mathcal{D}\text{-}\Theta^{\text{ell}}$ -bridge of the  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}$ -Hodge theater determines a **natural** functor*

$$\begin{array}{cc} \text{category of} \\ \mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{-Hodge theaters} \\ \text{and isomorphisms of} \\ \mathcal{D}\text{-}\Theta^{\pm\text{ell}}\text{-Hodge theaters} & \rightarrow & \text{category of} \\ \mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridges} \\ \text{and isomorphisms of} \\ \mathcal{D}\text{-}\Theta^{\text{ell}}\text{-bridges} & & \\ \\ {}^{\dagger}\mathcal{H}\mathcal{T}^{\mathcal{D}\text{-}\Theta^{\pm\text{ell}}} & \mapsto & ({}^{\dagger}\mathfrak{D}_T \xrightarrow{{}^{\dagger}\phi_{\pm}^{\Theta^{\text{ell}}}} {}^{\dagger}\mathcal{D}^{\odot\pm}) \end{array}$$

<!-- page 168 -->
whose output data admits an  $\mathbb{F}_l^{\times \pm}$ -symmetry — i.e., more precisely, a symmetry given by the action of a finite group that is equipped with a **natural outer isomorphism** to  $\mathbb{F}_l^{\times \pm}$  — which acts **doubly transitively** [i.e., transitively with stabilizers of order two] on the index set [i.e., “ $T$ ”] of the underlying capsule of  $\mathcal{D}$ -prime-strips [i.e., “ ${}^\dagger \mathfrak{D}_T$ ”] of this output data.

(ii) **(Holomorphic Capsules)** The operation of associating to a  $\mathcal{D}$ - $\Theta^{\pm \text{ell}}$ -Hodge theater  ${}^\dagger \mathcal{H}T^{\mathcal{D} - \Theta^{\pm \text{ell}}}$  the  $l^\pm$ -capsule

$${}^\dagger \mathfrak{D}_{|T|}$$

associated to the underlying  $\mathcal{D} - \Theta^\pm$ -bridge of  ${}^\dagger \mathcal{H}T^{\mathcal{D} - \Theta^{\pm \text{ell}}}$  [cf. Definition 6.4, (i)] determines a **natural functor**

$$\begin{array}{ccc} \text{category of} \\ \mathcal{D} - \Theta^{\pm \text{ell}} \text{-Hodge theaters} \\ \text{and isomorphisms of} \\ \mathcal{D} - \Theta^{\pm \text{ell}} \text{-Hodge theaters} & \rightarrow & \text{category of } l^\pm \text{-capsules} \\ & & \text{of } \mathcal{D} \text{-prime-strips} \\ & & \text{and capsule-full poly-} \\ & & \text{isomorphisms of } l^\pm \text{-capsules} \end{array}$$

$${}^\dagger \mathcal{H}T^{\mathcal{D} - \Theta^{\pm \text{ell}}} \mapsto {}^\dagger \mathfrak{D}_{|T|}$$

whose output data admits an  $\mathfrak{S}_{l^\pm}$ -symmetry [where we write  $\mathfrak{S}_{l^\pm}$  for the symmetric group on  $l^\pm$  letters] which acts **transitively** on the index set [i.e., “ $|T|$ ”] of this output data. Thus, this functor may be thought of as an operation that consists of **forgetting** the labels  $\in |\mathbb{F}_l| = \mathbb{F}_l/\{\pm 1\}$  [i.e., forgetting the bijection  $|T| \xrightarrow{\sim} |\mathbb{F}_l|$  determined by the  $\mathbb{F}_l^\pm$ -group structure of  $T$  — cf. Definition 6.4, (i)]. In particular, if one is only given this output data  ${}^\dagger \mathfrak{D}_{|T|}$  up to isomorphism, then there is a total of precisely  $l^\pm$  **possibilities** for the element  $\in |\mathbb{F}_l|$  to which a given index  $|t| \in |T|$  corresponds, prior to the application of this functor.

(iii) **(Mono-analytic Capsules)** By composing the functor of (ii) with the **mono-analyticization** operation discussed in Definition 4.1, (iv), one obtains a **natural functor**

$$\begin{array}{ccc} \text{category of} \\ \mathcal{D} - \Theta^{\pm \text{ell}} \text{-Hodge theaters} \\ \text{and isomorphisms of} \\ \mathcal{D} - \Theta^{\pm \text{ell}} \text{-Hodge theaters} & \rightarrow & \text{category of } l^\pm \text{-capsules} \\ & & \text{of } \mathcal{D}^+ \text{-prime-strips} \\ & & \text{and capsule-full poly-} \\ & & \text{isomorphisms of } l^\pm \text{-capsules} \end{array}$$

$${}^\dagger \mathcal{H}T^{\mathcal{D} - \Theta^{\pm \text{ell}}} \mapsto {}^\dagger \mathfrak{D}_{|T|}$$

whose output data satisfies the same symmetry properties with respect to labels as the output data of the functor of (ii).

*Proof.* Assertions (i), (ii), (iii) follow immediately from the definitions [cf. also Proposition 6.6, (ii), in the case of assertion (i)].  $\circ$ 

<!-- page 169 -->
$$/^{\pm} \leftrightarrow /^{\pm}/^{\pm} \leftrightarrow /^{\pm}/^{\pm}/^{\pm} \leftrightarrow \dots \leftrightarrow /^{\pm}/^{\pm}/^{\pm} \dots /^{\pm}$$

![Fig. 6.2 (picture of the figure from the PDF)](figures/IUTch-I/p169-fig-6.2.png)

Fig. 6.2: An  $l^{\pm}$ -procession of  $\mathcal{D}$ -prime-strips

**Proposition 6.9. (Processions of Base-Prime-Strips)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) **(Holomorphic Processions)** *Given a  $\mathcal{D}$ - $\Theta^{\pm}$ -bridge  ${}^{\dagger}\phi_{\pm}^{\Theta^{\pm}} : {}^{\dagger}\mathfrak{D}_T \rightarrow {}^{\dagger}\mathfrak{D}_{\succ}$ , with underlying capsule of  $\mathcal{D}$ -prime-strips  ${}^{\dagger}\mathfrak{D}_T$  [cf. Definition 6.4, (i)], denote by  $\text{Prc}({}^{\dagger}\mathfrak{D}_T)$  the  $l^{\pm}$ -procession of  $\mathcal{D}$ -prime-strips [cf. Fig. 6.2, where each “ $/^{\pm}$ ” denotes a  $\mathcal{D}$ -prime-strip] determined by considering the [“sub”]capsules of the capsule  ${}^{\dagger}\mathfrak{D}_{|T|}$  of Definition 6.4, (i), corresponding to the subsets  $\mathbb{S}_1^{\pm} \subseteq \dots \subseteq \mathbb{S}_t^{\pm} \stackrel{\text{def}}{=} \{0, 1, 2, \dots, t-1\} \subseteq \dots \subseteq \mathbb{S}_{l^{\pm}}^{\pm} = |\mathbb{F}_l|$  [where, by abuse of notation, we use the notation for nonnegative integers to denote the images of these nonnegative integers in  $|\mathbb{F}_l|$ ], relative to the bijection  $|T| \xrightarrow{\sim} |\mathbb{F}_l|$  determined by the  $\mathbb{F}_l^{\pm}$ -group structure of  $T$  [cf. Definition 6.4, (i)]. Then the assignment  ${}^{\dagger}\phi_{\pm}^{\Theta^{\pm}} \mapsto \text{Prc}({}^{\dagger}\mathfrak{D}_T)$  determines a natural functor*

$$\begin{array}{ccc} \text{category of} \\ \mathcal{D}\text{-}\Theta^{\pm}\text{-bridges} \\ \text{and isomorphisms of} \\ \mathcal{D}\text{-}\Theta^{\pm}\text{-bridges} & \rightarrow & \text{category of processions} \\ \text{of } \mathcal{D}\text{-prime-strips} \\ \text{and morphisms of} \\ \text{processions} & & \\ {}^{\dagger}\phi_{\pm}^{\Theta^{\pm}} & \mapsto & \text{Prc}({}^{\dagger}\mathfrak{D}_T) \end{array}$$

whose output data satisfies the following property: for each  $n \in \{1, \dots, l^{\pm}\}$ , there are precisely  **$n$  possibilities** for the element  $\in |\mathbb{F}_l|$  to which a given index of the index set of the  $n$ -capsule that appears in the procession constituted by this output data corresponds, prior to the application of this functor. That is to say, by taking the product, over elements of  $|\mathbb{F}_l|$ , of cardinalities of “sets of possibilities”, one concludes that

by considering **processions** — i.e., the functor discussed above, possibly pre-composed with the functor  ${}^{\dagger}\mathcal{H}T^{\mathcal{D}\text{-}\Theta^{\pm\text{ell}}} \mapsto {}^{\dagger}\phi_{\pm}^{\Theta^{\pm}}$  that associates to a  $\mathcal{D}\text{-}\Theta^{\pm\text{ell}}$ -Hodge theater its associated  $\mathcal{D}\text{-}\Theta^{\pm}$ -bridge — the indeterminacy consisting of  $(l^{\pm})^{(l^{\pm})}$  possibilities that arises in Proposition 6.8, (ii), is reduced to an indeterminacy consisting of a total of  $l^{\pm}!$  possibilities.

(ii) **(Mono-analytic Processions)** *By composing the functor of (i) with the mono-analyticization operation discussed in Definition 4.1, (iv), one obtains a natural functor*

$$\begin{array}{ccc} \text{category of} \\ \mathcal{D}\text{-}\Theta^{\pm}\text{-bridges} \\ \text{and isomorphisms of} \\ \mathcal{D}\text{-}\Theta^{\pm}\text{-bridges} & \rightarrow & \text{category of processions} \\ \text{of } \mathcal{D}^{\iota}\text{-prime-strips} \\ \text{and morphisms of} \\ \text{processions} & & \\ {}^{\dagger}\phi_{\pm}^{\Theta^{\pm}} & \mapsto & \text{Prc}({}^{\dagger}\mathfrak{D}_T^{\iota}) \end{array}$$

<!-- page 170 -->
whose output data satisfies the same indeterminacy properties with respect to labels as the output data of the functor of (i).

(iii) The functors of (i), (ii) are **compatible**, respectively, with the functors of Proposition 4.11, (i), (ii), relative to the functor [i.e., determined by the functorial algorithm] of Proposition 6.7, in the sense that the natural inclusions

$$\mathbb{S}_j^* = \{1, \dots, j\} \hookrightarrow \mathbb{S}_t^\pm = \{0, 1, \dots, t-1\}$$

[cf. the notation of Proposition 4.11] — where  $j \in \{1, \dots, l^*\}$  and  $t \stackrel{\text{def}}{=} j+1$  — determine **natural transformations**

$$\begin{aligned} {}^\dagger\phi_\pm^{\Theta^\pm} &\mapsto \left( \text{Prc}({}^\dagger\mathfrak{D}_{T^*}) \hookrightarrow \text{Prc}({}^\dagger\mathfrak{D}_T) \right) \\ {}^\dagger\phi_\pm^{\Theta^\pm} &\mapsto \left( \text{Prc}({}^\dagger\mathfrak{D}_{T^*}^\perp) \hookrightarrow \text{Prc}({}^\dagger\mathfrak{D}_T^\perp) \right) \end{aligned}$$

from the respective composites of the functors of Proposition 4.11, (i), (ii), with the functor [determined by the functorial algorithm] of Proposition 6.7 to the functors of (i), (ii).

*Proof.* Assertions (i), (ii), (iii) follow immediately from the definitions.  $\circ$ 

The following result is an immediate consequence of our discussion.

**Corollary 6.10. (Étale-pictures of Base- $\Theta^{\pm\text{ell}}$ -Hodge Theaters)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) Consider the [composite] functor

$${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}} \mapsto {}^\dagger\mathfrak{D}_> \mapsto {}^\dagger\mathfrak{D}_>^\perp$$

— from the category of  $\mathcal{D}-\Theta^{\pm\text{ell}}$ -Hodge theaters and isomorphisms of  $\mathcal{D}-\Theta^{\pm\text{ell}}$ -Hodge theaters [cf. Definition 6.4, (iii)] to the category of  $\mathcal{D}^\perp$ -prime-strips and isomorphisms of  $\mathcal{D}^\perp$ -prime-strips — obtained by assigning to the  $\mathcal{D}-\Theta^{\pm\text{ell}}$ -Hodge theater  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}$  the **mono-analyticization** [cf. Definition 4.1, (iv)]  ${}^\dagger\mathfrak{D}_>^\perp$  of the  $\mathcal{D}$ -prime-strip  ${}^\dagger\mathfrak{D}_>$  associated, via the functorial algorithm of Proposition 6.7, to the underlying  $\mathcal{D}-\Theta^\pm$ -bridge of  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}$ . If  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}, {}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}$  are  $\mathcal{D}-\Theta^{\pm\text{ell}}$ -Hodge theaters, then we define the **base- $\Theta^{\pm\text{ell}}$ -, or  $\mathcal{D}-\Theta^{\pm\text{ell}}$ -, link**

$${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}} \xrightarrow{\mathcal{D}} {}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}$$

from  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}$  to  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}$  to be the **full poly-isomorphism**

$${}^\dagger\mathfrak{D}_>^\perp \xrightarrow{\sim} {}^\dagger\mathfrak{D}_>^\perp$$

between the  $\mathcal{D}^\perp$ -prime-strips obtained by applying the functor discussed above to  ${}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}, {}^\dagger\mathcal{H}\mathcal{T}^{\mathcal{D}-\Theta^{\pm\text{ell}}}$ .

<!-- page 171 -->
(ii) If

$$\dots \xrightarrow{\mathcal{D}} (n-1) \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}}} \xrightarrow{\mathcal{D}} {}^n \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}}} \xrightarrow{\mathcal{D}} (n+1) \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}}} \xrightarrow{\mathcal{D}} \dots$$

[where  $n \in \mathbb{Z}$ ] is an **infinite chain** of  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -linked  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -Hodge theaters [cf. the situation discussed in Corollary 3.8], then we obtain a resulting chain of full poly-isomorphisms

$$\dots \xrightarrow{\sim} {}^n \mathfrak{D}_>^+ \xrightarrow{\sim} (n+1) \mathfrak{D}_>^+ \xrightarrow{\sim} \dots$$

[cf. the situation discussed in Remark 3.8.1, (ii)] between the  $\mathcal{D}^+$ -prime-strips obtained by applying the functor of (i). That is to say, the output data of the functor of (i) forms a **constant invariant** [cf. the discussion of Remark 3.8.1, (ii)] — i.e., a **mono-analytic core** [cf. the situation discussed in Remark 3.9.1] — of the above infinite chain.

![Fig. 6.3 (picture of the figure from the PDF)](figures/IUTch-I/p171-fig-6.3.png)

Fig. 6.3: Étale-picture of  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -Hodge theaters

(iii) If we regard each of the  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -Hodge theaters of the chain of (ii) as a **spoke** emanating from the mono-analytic core discussed in (ii), then we obtain a **diagram** — i.e., an **étale-picture** of  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -Hodge theaters — as in Fig. 6.3 [cf. the situation discussed in Corollary 3.9, (i)]. In Fig. 6.3, “ $>^+$ ” denotes the mono-analytic core, obtained [cf. (i); Proposition 6.7] by **identifying** the mono-analyticized  $\mathcal{D}$ -prime-strips of the  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -Hodge theater labeled “0” and “ $\succ$ ”; “ $/\pm \hookrightarrow /\pm/\pm \hookrightarrow \dots$ ” denotes the “holomorphic” processions of Proposition 6.9, (i), together with the remaining [“holomorphic”] data of the corresponding  $\mathcal{D}-\Theta^{\pm \text{ell}}$ -Hodge theater. In particular, the mono-analyticizations of the **zero-labeled**  $\mathcal{D}$ -prime-strips — i.e., the  $\mathcal{D}$ -prime-strips corresponding to the first “ $/\pm$ ” in the processions just discussed — in the various spokes are **identified with one another**. Put another way, the coric  $\mathcal{D}^+$ -prime-strip “ $>^+$ ” may be thought of as being equipped with **various distinct “holomorphic structures”** — i.e.,  $\mathcal{D}$ -prime-strip structures that give rise to the  $\mathcal{D}^+$ -prime-strip structure — corresponding to the various

<!-- page 172 -->
*spokes. Finally, [cf. the situation discussed in Corollary 3.9, (i)] this diagram satisfies the important property of admitting **arbitrary permutation symmetries** among the spokes [i.e., among the labels  $n \in \mathbb{Z}$  of the  $\mathcal{D}-\Theta^{\pm\text{ell}}$ -Hodge theaters].*

(iv) *The constructions of (i), (ii), (iii) are **compatible**, respectively, with the constructions of Corollary 4.12, (i), (ii), (iii), relative to the functor [i.e., determined by the functorial algorithm] of Proposition 6.7, in the evident sense [cf. the compatibility discussed in Proposition 6.9, (iii)].*

Finally, we conclude with *additive* analogues of Definition 5.5, Corollary 5.6.

### Definition 6.11.

(i) We define a  $\Theta^{\pm}$ -bridge [relative to the given initial  $\Theta$ -data] to be a poly-morphism

$${}^\dagger \mathfrak{F}_T \xrightarrow{{}^\dagger \psi_{\pm}^{\Theta^{\pm}}} {}^\dagger \mathfrak{F}_{\succ}$$

— where  ${}^\dagger \mathfrak{F}_{\succ}$  is an  $\mathcal{F}$ -prime-strip;  $T$  is an  $\mathbb{F}_l^{\pm}$ -group;  ${}^\dagger \mathfrak{F}_T = \{{}^\dagger \mathfrak{F}_t\}_{t \in T}$  is a *capsule of  $\mathcal{F}$ -prime-strips*, indexed by [the underlying set of]  $T$  — that lifts a  $\mathcal{D}$ - $\Theta^{\pm}$ -bridge  ${}^\dagger \phi_{\pm}^{\Theta^{\pm}} : {}^\dagger \mathfrak{D}_T \rightarrow {}^\dagger \mathfrak{D}_{\succ}$  [cf. Corollary 5.3, (ii)]. In this situation, we shall write

$${}^\dagger \mathfrak{F}_{|T|}$$

for the  $l^{\pm}$ -capsule obtained from the  $l$ -capsule  ${}^\dagger \mathfrak{F}_T$  by forming the quotient  $|T|$  of the index set  $T$  of this underlying capsule by the action of  $\{\pm 1\}$  and identifying the components of the capsule  ${}^\dagger \mathfrak{F}_T$  indexed by the elements in the fibers of the quotient  $T \rightarrow |T|$  via the constituent poly-morphisms of  ${}^\dagger \psi_{\pm}^{\Theta^{\pm}} = \{{}^\dagger \psi_t^{\Theta^{\pm}}\}_{t \in T}$  [so each constituent  $\mathcal{F}$ -prime-strip of  ${}^\dagger \mathfrak{F}_{|T|}$  is only well-defined up to a *positive automorphism* [i.e., up to an automorphism such that the induced automorphism of the associated  $\mathcal{D}$ -prime-strip is *positive*], but this *indeterminacy* will not affect applications of this construction — cf. the discussion of Definition 6.4, (i)]. Also, we shall write

$${}^\dagger \mathfrak{F}_{T^*}$$

for the  $l^*$ -capsule determined by the subset  $T^* \stackrel{\text{def}}{=} |T| \setminus \{0\}$  of nonzero elements of  $|T|$ . We define a(n) *[iso]morphism of  $\Theta^{\pm}$ -bridges*

$$({}^\dagger \mathfrak{F}_T \xrightarrow{{}^\dagger \psi_{\pm}^{\Theta^{\pm}}} {}^\dagger \mathfrak{F}_{\succ}) \rightarrow ({}^\dagger \mathfrak{F}_{T'} \xrightarrow{{}^\dagger \psi_{\pm}^{\Theta^{\pm}}} {}^\dagger \mathfrak{F}_{\succ})$$

to be a pair of poly-isomorphisms

$${}^\dagger \mathfrak{F}_T \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{T'}; \quad {}^\dagger \mathfrak{F}_{\succ} \xrightarrow{\sim} {}^\dagger \mathfrak{F}_{\succ}$$

that lifts a morphism between the associated  $\mathcal{D}$ - $\Theta^{\pm}$ -bridges  ${}^\dagger \phi_{\pm}^{\Theta^{\pm}}, {}^\dagger \phi_{\pm}^{\Theta^{\pm}}$ . There is an evident notion of composition of morphisms of  $\Theta^{\pm}$ -bridges.

(ii) We define a  $\Theta^{\text{ell}}$ -bridge [relative to the given initial  $\Theta$ -data]

$${}^\dagger \mathfrak{F}_T \xrightarrow{{}^\dagger \psi_{\pm}^{\Theta^{\text{ell}}}} {}^\dagger \mathcal{D}^{\odot \pm}$$

<!-- page 173 -->
— where  ${}^\dagger\mathcal{D}^{\odot\pm}$  is a *category equivalent to*  $\mathcal{D}^{\odot\pm}$ ;  $T$  is an  $\mathbb{F}_l^\pm$ -torsor;  ${}^\dagger\mathfrak{F}_T = \{{}^\dagger\mathfrak{F}_t\}_{t \in T}$  is a *capsule of  $\mathcal{F}$ -prime-strips*, indexed by [the underlying set of]  $T$  — to be a  $\mathcal{D}$ - $\Theta^{\text{ell}}$ -bridge  ${}^\dagger\phi_\pm^{\Theta^{\text{ell}}} : {}^\dagger\mathfrak{D}_T \rightarrow {}^\dagger\mathcal{D}^{\odot\pm}$  — where we write  ${}^\dagger\mathfrak{D}_T$  for the capsule of  $\mathcal{D}$ -prime-strips associated to  ${}^\dagger\mathfrak{F}_T$  [cf. Remark 5.2.1, (i)]. We define a(n) *[iso]morphism of  $\Theta^{\text{ell}}$ -bridges*

$$({}^\dagger\mathfrak{F}_T \xrightarrow{{}^\dagger\psi_\pm^{\Theta^{\text{ell}}}} {}^\dagger\mathcal{D}^{\odot\pm}) \rightarrow ({}^\dagger\mathfrak{F}_{T'} \xrightarrow{{}^\dagger\psi_\pm^{\Theta^{\text{ell}}}} {}^\dagger\mathcal{D}^{\odot\pm})$$

to be a pair of poly-isomorphisms

$${}^\dagger\mathfrak{F}_T \xrightarrow{\sim} {}^\dagger\mathfrak{F}_{T'}; \quad {}^\dagger\mathcal{D}^{\odot\pm} \xrightarrow{\sim} {}^\dagger\mathcal{D}^{\odot\pm}$$

that determines a morphism between the associated  $\mathcal{D}$ - $\Theta^{\text{ell}}$ -bridges  ${}^\dagger\phi_\pm^{\Theta^{\text{ell}}}, {}^\dagger\phi_\pm^{\Theta^{\text{ell}}}$ . There is an evident notion of composition of morphisms of  $\Theta^{\text{ell}}$ -bridges.

(iii) We define a  $\Theta^{\pm\text{ell}}$ -*Hodge theater* [relative to the given initial  $\Theta$ -data] to be a collection of data

$${}^\dagger\mathcal{H}\mathcal{T}^{\Theta^{\pm\text{ell}}} = ({}^\dagger\mathfrak{F}_\prec \xrightarrow{{}^\dagger\psi_\pm^{\Theta^\pm}} {}^\dagger\mathfrak{F}_T \xrightarrow{{}^\dagger\psi_\pm^{\Theta^{\text{ell}}}} {}^\dagger\mathcal{D}^{\odot\pm})$$

— where  ${}^\dagger\psi_\pm^{\Theta^\pm}$  is a  $\Theta^\pm$ -bridge;  ${}^\dagger\psi_\pm^{\Theta^{\text{ell}}}$  is a  $\Theta^{\text{ell}}$ -bridge — such that the *associated data*  $\{{}^\dagger\phi_\pm^{\Theta^\pm}, {}^\dagger\phi_\pm^{\Theta^{\text{ell}}}\}$  [cf. (i), (ii)] forms a  $\mathcal{D}$ - $\Theta^{\pm\text{ell}}$ -Hodge theater. A(n) *[iso]morphism of  $\Theta^{\pm\text{ell}}$ -Hodge theaters* is defined to be a pair of morphisms between the respective associated  $\Theta^\pm$ - and  $\Theta^{\text{ell}}$ -bridges that are *compatible* with one another in the sense that they induce the *same poly-isomorphism* between the respective capsules of  $\mathcal{F}$ -prime-strips. There is an evident notion of composition of morphisms of  $\Theta^{\pm\text{ell}}$ -Hodge theaters.

**Corollary 6.12. (Isomorphisms of  $\Theta^\pm$ -Bridges,  $\Theta^{\text{ell}}$ -Bridges, and  $\Theta^{\pm\text{ell}}$ -Hodge Theaters)** *Relative to a fixed collection of initial  $\Theta$ -data:*

(i) *The natural functorially induced map from the set of isomorphisms between two  $\Theta^\pm$ -bridges (respectively, two  $\Theta^{\text{ell}}$ -bridges; two  $\Theta^{\pm\text{ell}}$ -Hodge theaters) to the set of isomorphisms between the respective associated  $\mathcal{D}$ - $\Theta^\pm$ -bridges (respectively, associated  $\mathcal{D}$ - $\Theta^{\text{ell}}$ -bridges; associated  $\mathcal{D}$ - $\Theta^{\pm\text{ell}}$ -Hodge theaters) is bijective.*

(ii) *Given a  $\Theta^\pm$ -bridge and a  $\Theta^{\text{ell}}$ -bridge, the set of capsule-+-full poly-isomorphisms between the respective capsules of  $\mathcal{F}$ -prime-strips which allow one to glue the given  $\Theta^\pm$ - and  $\Theta^{\text{ell}}$ -bridges together to form a  $\Theta^{\pm\text{ell}}$ -Hodge theater forms a torsor over the group*

$$\mathbb{F}_l^{\times\pm} \times (\{\pm 1\}^{\mathbb{V}})$$

[cf. Proposition 6.6, (iv)]. Moreover, the first factor may be thought of as corresponding to the induced isomorphisms of  $\mathbb{F}_l^\pm$ -torsors between the index sets of the capsules involved.

*Proof.* Assertions (i), (ii) follow immediately from Definition 6.11; Corollary 5.3, (ii) [cf. also Proposition 6.6, (iv), in the case of assertion (ii)].  $\circ$ 

<!-- page 174 -->
**Remark 6.12.1.** By applying Corollary 6.12, a similar remark to Remark 5.6.1 may be made concerning the  $\Theta^\pm$ -bridges,  $\Theta^{\text{ell}}$ -bridges, and  $\Theta^{\pm\text{ell}}$ -Hodge theaters studied in the present §6. We leave the routine details to the reader.

**Remark 6.12.2.** Relative to a fixed collection of *initial  $\Theta$ -data*:

(i) Suppose that  $(\dagger \mathfrak{F}_T \rightarrow \dagger \mathfrak{F}_\prec)$  is a  $\Theta^\pm$ -bridge; write  $(\dagger \mathfrak{D}_T \rightarrow \dagger \mathfrak{D}_\prec)$  for the *associated  $\mathcal{D}$ - $\Theta^\pm$ -bridge* [cf. Definition 6.11, (i)]. Then Proposition 6.7 gives a *functorial algorithm* for constructing a  $\mathcal{D}$ - $\Theta$ -bridge  $(\dagger \mathfrak{D}_{T^*} \rightarrow \dagger \mathfrak{D}_\prec)$  from this  $\mathcal{D}$ - $\Theta^\pm$ -bridge  $(\dagger \mathfrak{D}_T \rightarrow \dagger \mathfrak{D}_\prec)$ . Suppose that this  $\mathcal{D}$ - $\Theta$ -bridge  $(\dagger \mathfrak{D}_{T^*} \rightarrow \dagger \mathfrak{D}_\prec)$  arises as the  $\mathcal{D}$ - $\Theta$ -bridge associated to a  $\Theta$ -bridge  $(\dagger \mathfrak{F}_J \rightarrow \dagger \mathfrak{F}_\prec \dashrightarrow \dagger \mathcal{H} \mathcal{T}^\Theta)$  [so  $J = T^*$  — cf. Definition 5.5, (ii)]. Then since the portion “ $\dagger \mathfrak{F}_J \rightarrow \dagger \mathfrak{F}_\prec$ ” of this  $\Theta$ -bridge is *completely determined* [cf. Definition 5.5, (ii), (d)] by the associated  $\mathcal{D}$ - $\Theta$ -bridge, one verifies immediately that

one may regard this portion “ $\dagger \mathfrak{F}_J \rightarrow \dagger \mathfrak{F}_\prec$ ” of the  $\Theta$ -bridge as having been constructed via a *functorial algorithm* similar to the functorial algorithm of Proposition 6.7 [cf. also Definition 5.5, (ii), (d); the discussion of Remark 5.3.1] from the  $\Theta^\pm$ -bridge  $(\dagger \mathfrak{F}_T \rightarrow \dagger \mathfrak{F}_\prec)$ .

Since, moreover, *isomorphisms between  $\Theta$ -bridges* are in natural bijective correspondence with isomorphisms between the *associated  $\mathcal{D}$ - $\Theta$ -bridges* [cf. Corollary 5.6, (ii)], it thus follows immediately [cf. Corollary 5.3, (ii)] that *isomorphisms between  $\Theta$ -bridges* are in natural bijective correspondence with isomorphisms between the *portions of  $\Theta$ -bridges* [i.e., “ $\dagger \mathfrak{F}_J \rightarrow \dagger \mathfrak{F}_\prec$ ”] considered above. Thus, in summary, if  $(\dagger \mathfrak{F}_J \rightarrow \dagger \mathfrak{F}_\prec \dashrightarrow \dagger \mathcal{H} \mathcal{T}^\Theta)$  is a  $\Theta$ -bridge for which the portion “ $\dagger \mathfrak{F}_J \rightarrow \dagger \mathfrak{F}_\prec$ ” is obtained via the functorial algorithm discussed above from the  $\Theta^\pm$ -bridge  $(\dagger \mathfrak{F}_T \rightarrow \dagger \mathfrak{F}_\prec)$ , then, for simplicity, we shall describe this state of affairs by saying that

the  $\Theta$ -bridge  $(\dagger \mathfrak{F}_J \rightarrow \dagger \mathfrak{F}_\prec \dashrightarrow \dagger \mathcal{H} \mathcal{T}^\Theta)$  is **glued to the  $\Theta^\pm$ -bridge**  $(\dagger \mathfrak{F}_T \rightarrow \dagger \mathfrak{F}_\prec)$  via the **functorial algorithm** of Proposition 6.7.

We leave the routine details of giving a more explicit description [say, in the style of the statement of Proposition 6.7] of such functorial algorithms to the reader. A similar [but easier!] construction may be given for  $\mathcal{D}$ - $\Theta$ -bridges and  $\mathcal{D}$ - $\Theta^\pm$ -bridges.

(ii) Now observe that

by **gluing** a  $\Theta^{\pm\text{ell}}$ -**Hodge theater** [cf. Definition 6.11, (iii)] to a  $\Theta\text{NF}$ -**Hodge theater** [cf. Definition 5.5, (iii)] along the respective associated  $\Theta^\pm$ - and  $\Theta$ -bridges via the functorial algorithm of Proposition 6.7 [cf. (i)], one obtains the notion of a

**“ $\Theta^{\pm\text{ell}}$ -NF-Hodge theater”**

— cf. Definition 6.13, (i), below. Here, we note that by Proposition 4.8, (ii); Corollary 5.6, (ii), the *gluing isomorphism* that occurs in such a gluing operation is *unique*. Then by applying Propositions 4.8, 6.6, and Corollaries 5.6, 6.12, one

<!-- page 175 -->
may verify *analogues* of these results for such  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$ . In a similar vein, one may glue a  $\mathcal{D}-\Theta^{\pm\text{ell}}\text{-Hodge theater}$  to a  $\mathcal{D}-\Theta\text{NF-Hodge theater}$  to obtain a “ $\mathcal{D}-\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$ ” [cf. Definition 6.13, (ii), below]. We leave the routine details to the reader.

### **Remark 6.12.3.**

(i) One way to think of the notion of a  $\Theta\text{NF-Hodge theater}$  studied in §4 is as a sort of

**total space** of a local system of  $\mathbb{F}_l^*$ -torsors

over a “*base space*” that represents a sort of “*homotopy*” between a *number field* and a *Tate curve* [i.e., the elliptic curve under consideration at the  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ ]. From this point of view, the notion of a  $\Theta^{\pm\text{ell}}\text{-Hodge theater}$  studied in the present §6 may be thought of as a sort of

**total space** of a local system of  $\mathbb{F}_l^{\times\pm}$ -torsors

over a similar “*base space*”. Here, it is interesting to note that these  $\mathbb{F}_l^*$ - and  $\mathbb{F}_l^{\times\pm}$ -torsors arise, on the one hand, from the  *$l$ -torsion points* of the elliptic curve under consideration, hence may be thought of as

**discrete approximations** of

*[the geometric portion of] this elliptic curve over a number field*

[cf. the point of view of scheme-theoretic Hodge-Arakelov theory discussed in [HASurI], §1.3.4]. On the other hand, if one thinks in terms of the *tempered fundamental groups* of the Tate curves that occur at  $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$ , then these  $\mathbb{F}_l^*$ - and  $\mathbb{F}_l^{\times\pm}$ -torsors may be thought of as

**finite approximations** of the copy of “ $\mathbb{Z}$ ”

that occurs as the *Galois group* of a well-known tempered covering of the Tate curve [cf. the discussion of [EtTh], Remark 2.16.2]. Note, moreover, that if one works with  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$  [cf. Remark 6.12.2, (ii)], then one is, in effect, working with both the **additive** and the **multiplicative** structures of this copy of  $\mathbb{Z}$  — although, unlike the situation that occurs when one works with **rings**, i.e., in which the additive and multiplicative structures are “**entangled**” with one another in some sort of complicated fashion [cf. the discussion of [AbsTopIII], Remark 5.6.1], if one works with  $\Theta^{\pm\text{ell}}\text{NF-Hodge theaters}$ , then each of the additive and multiplicative structures occurs in an *independent* fashion [i.e., in the form of  $\Theta^{\pm\text{ell}}$ - and  $\Theta\text{NF-Hodge theaters}$ ], i.e., “**extracted**” from this entanglement.

(ii) At this point, it is useful to recall that the idea of a *distinct* [i.e., from the copy of  $\mathbb{Z}$  implicit in the “*base space*”] “*local system-theoretic*” copy of  $\mathbb{Z}$  occurring over a “*base space*” that represents a number field is reminiscent not only of the discussion of [EtTh], Remark 2.16.2, but also of the *Teichmüller-theoretic point of view* discussed in [AbsTopIII], §I5. That is to say, relative to the analogy with *p-adic Teichmüller theory*, the “*base space*” that represents a number field corresponds to a hyperbolic curve in positive characteristic, while the “*local system-theoretic*”

<!-- page 176 -->
copy of  $\mathbb{Z}$  — which, as discussed in (i), also serves as a discrete approximation of the [geometric portion of the] elliptic curve under consideration — corresponds to a *nilpotent ordinary indigenous bundle* over the positive characteristic hyperbolic curve.

(iii) Relative to the analogy discussed in (ii) between the “local system-theoretic” copy of  $\mathbb{Z}$  of (i) and the indigenous bundles that occur in  $p$ -adic Teichmüller theory, it is interesting to note that the *two combinatorial dimensions* [cf. [AbsTopIII], Remark 5.6.1] corresponding to the **additive** and **multiplicative** [i.e., “ $\mathbb{F}_l^{\times \pm}$ ” and “ $\mathbb{F}_l^*$ -”] **symmetries** of  $\Theta^{\pm \text{ell}}$ ,  $\Theta\text{NF-Hodge theaters}$  may be thought of as corresponding, respectively, to the **two real dimensions**

$$\begin{aligned} \cdot z &\mapsto z + a, & z &\mapsto -\bar{z} + a; \\ \cdot z &\mapsto \frac{z \cdot \cos(t) - \sin(t)}{z \cdot \sin(t) + \cos(t)}, & z &\mapsto \frac{\bar{z} \cdot \cos(t) + \sin(t)}{\bar{z} \cdot \sin(t) - \cos(t)} \end{aligned}$$

— where  $a, t \in \mathbb{R}$ ;  $z$  denotes the standard coordinate on  $\mathfrak{H}$  — of transformations of the **upper half-plane  $\mathfrak{H}$** , i.e., an object that is very closely related to the *canonical indigenous bundles* that occur in the classical complex uniformization theory of hyperbolic Riemann surfaces [cf. the discussions of Remarks 4.3.3, 5.1.4]. Here, it is also of interest to observe that the above **additive symmetry** of the upper half-plane is closely related to the coordinate on the upper half-plane determined by the “**classical  $q$ -parameter**”

$$q \stackrel{\text{def}}{=} e^{2\pi i z}$$

— a situation that is reminiscent of the close relationship, in the theory of the present series of papers, between the  $\mathbb{F}_l^{\times \pm}$ -**symmetry** and the **Kummer theory** surrounding the *Hodge-Arakelov-theoretic evaluation of the theta function on the  $l$ -torsion points* at bad primes [cf. Remark 6.12.6, (ii), below; the theory of [IUTchII].]. Moreover, the *fixed* basepoint “ $\mathbb{V}^{\pm}$ ” [cf. Definition 6.1, (v)] with respect to which one considers  $l$ -torsion points in the context of the  $\mathbb{F}_l^{\times \pm}$ -symmetry is reminiscent of the fact that the above additive symmetries of the upper half-plane *fix the cusp at infinity*. Indeed, taken as a whole, the geometry and coordinate naturally associated to this additive symmetry of the upper half-plane may be thought of, at the level of “**combinatorial prototypes**”, as the geometric apparatus associated to a **cusp** [i.e., as opposed to a node — cf. the discussion of [NodNon], Introduction]. By contrast, the “**toral**” **multiplicative symmetry** of the upper half-plane recalled above is closely related to the coordinate on the upper half-plane that determines a biholomorphic isomorphism with the **unit disc**

$$w \stackrel{\text{def}}{=} \frac{z-i}{z+i}$$

— a situation that is reminiscent of the close relationship, in the theory of the present series of papers, between the  $\mathbb{F}_l^*$ -**symmetry** and the **Kummer theory** surrounding the **number field**  $F_{\text{mod}}$  [cf. Remark 6.12.6, (iii), below; the theory of §5 of the present paper]. Moreover, the *action* of  $\mathbb{F}_l^*$  on the “collection of basepoints for the  $l$ -torsion points”  $\mathbb{V}^{\text{Bor}} = \mathbb{F}_l^* \cdot \mathbb{V}^{\pm \text{un}}$  [cf. Example 4.3, (i)] in the context of

<!-- page 177 -->
the  $\mathbb{F}_l^*$ -symmetry is reminiscent of the fact that the multiplicative symmetries of the upper half-plane recalled above *act transitively* on the *entire boundary of the upper half-plane*. That is to say, taken as a whole, the geometry and coordinate naturally associated to this multiplicative symmetry of the upper half-plane may be thought of, at the level of “**combinatorial prototypes**”, as the geometric apparatus associated to a **node**, i.e., of the sort that occurs in the reduction modulo  $p$  of a *Hecke correspondence* [cf. the discussion of [IUTchII], Remark 4.11.4, (iii), (c); [NodNon], Introduction]. Finally, we note that, just as in the case of the  $\mathbb{F}_l^{\times\pm}$ ,  $\mathbb{F}_l^*$ -symmetries discussed in the present paper, the only “coric” symmetries, i.e., symmetries common to *both* the additive and multiplicative symmetries of the upper half-plane recalled above, are the symmetries “ $\{\pm 1\}$ ” [i.e., the symmetries  $z \mapsto z, -\bar{z}$  in the case of the upper half-plane]. The observations of the above discussion are summarized in Fig. 6.4 below.

### **Remark 6.12.4.**

(i) Just as in the case of the  $\mathbb{F}_l^*$ -symmetry of Proposition 4.9, (i), the  $\mathbb{F}_l^{\times\pm}$ -symmetry of Proposition 6.8, (i), will eventually be applied, in the theory of the present series of papers [cf. theory of [IUTchII], [IUTchIII]], to establish an

#### *explicit network of comparison isomorphisms*

relating various objects — such as **log-volumes** — associated to the non-labeled prime-strips that are permuted by this symmetry [cf. the discussion of Remark 4.9.1, (i)]. Moreover, just as in the case of the  $\mathbb{F}_l^*$ -symmetry studied in §4 [cf. the discussion of Remark 4.9.2], one important property of this “network of comparison isomorphisms” is that it operates *without* “**label crushing**” [cf. Remark 4.9.2, (i)] — i.e., without disturbing the **bijective** *relationship* between the set of indices of the symmetrized collection of prime-strips and the set of labels  $\in T \xrightarrow{\sim} \mathbb{F}_l$  under consideration. Finally, just as in the situation studied in §4,

*this crucial synchronization of labels is essentially a consequence of the single connected component*

— or, at a more abstract level, the **single basepoint** — of the global object [i.e., “ ${}^\dagger\mathcal{D}^{\odot\pm}$ ” in the present §6; “ ${}^\dagger\mathcal{D}^{\odot}$ ” in §4] that appears in the  $[\mathcal{D}-\Theta^{\pm\text{ell}}\text{- or } \mathcal{D}-\Theta\text{NF-}]$  Hodge theater under consideration [cf. Remark 4.9.2, (ii)].

(ii) At a more concrete level, the “synchronization of labels” discussed in (i) is realized by means of the *crucial bijections*

$${}^\dagger\zeta_* : \text{LabCusp}({}^\dagger\mathcal{D}^{\odot}) \xrightarrow{\sim} J; \quad {}^\dagger\zeta_{\pm} : \text{LabCusp}^{\pm}({}^\dagger\mathcal{D}^{\odot\pm}) \xrightarrow{\sim} T$$

of Propositions 4.7, (iii); 6.5, (iii). Here, we pause to observe that it is precisely the existence of these

bijections relating **index sets** of *capsules of  $\mathcal{D}$ -prime-strips* to *sets of global  $[\pm]$ label classes of cusps*

<!-- page 178 -->
|                                                                     | <i>Classical<br/>upper half-plane</i>                                                                                                                                                                                            | $\Theta^{\pm \text{ell}} \text{NF-Hodge theatersin inter-universalTeichmüller theory}$                                                                   |
|---------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------------------------------------------------------------------------|
| <b>Additive<br/>symmetry</b>                                        | $z \mapsto z + a,$<br>$z \mapsto -\bar{z} + a \quad (a \in \mathbb{R})$                                                                                                                                                          | $\mathbb{F}_l^{\times \pm}\text{-}$<br><b>symmetry</b>                                                                                                   |
| <b>“Functions”</b> assoc’d<br>to <i>add. symm.</i>                  | $q \stackrel{\text{def}}{=} e^{2\pi i z}$                                                                                                                                                                                        | <b>theta fn.</b> evaluated at<br><b><math>l</math>-tors.</b> [cf. I, 6.12.6, (ii)]                                                                       |
| <b>Basepoint</b> assoc’d<br>to <i>add. symm.</i>                    | <i>single cusp</i><br>at infinity                                                                                                                                                                                                | $\underline{\mathbb{V}}^\pm$<br>[cf. I, 6.1, (v)]                                                                                                        |
| <b>Combinatorial<br/>prototype</b> assoc’d<br>to <i>add. symm.</i>  | <b>cusp</b>                                                                                                                                                                                                                      | <b>cusp</b>                                                                                                                                              |
| <b>Multiplicative<br/>symmetry</b>                                  | $z \mapsto \frac{z \cdot \cos(t) - \sin(t)}{z \cdot \sin(t) + \cos(t)},$<br>$z \mapsto \frac{\bar{z} \cdot \cos(t) + \sin(t)}{\bar{z} \cdot \sin(t) - \cos(t)} \quad (t \in \mathbb{R})$                                         | $\mathbb{F}_l^*\text{-}$<br><b>symmetry</b>                                                                                                              |
| <b>“Functions”</b><br>assoc’d to<br><i>mult. symm.</i>              | $w \stackrel{\text{def}}{=} \frac{z-i}{z+i}$                                                                                                                                                                                     | elements of the<br><b>number field</b> $F_{\text{mod}}$<br>[cf. I, 6.12.6, (iii)]                                                                        |
| <b>Basepoints</b> assoc’d<br>to <i>mult. symm.</i>                  | $\left( \begin{matrix} \cos(t) & -\sin(t) \\ \sin(t) & \cos(t) \end{matrix} \right), \left( \begin{matrix} \cos(t) & \sin(t) \\ \sin(t) & -\cos(t) \end{matrix} \right)$<br>$\cap \{ \text{entire boundary of } \mathfrak{H} \}$ | $\mathbb{F}_l^* \curvearrowright \underline{\mathbb{V}}^{\text{Bor}} = \mathbb{F}_l^* \cdot \underline{\mathbb{V}}^{\pm \text{un}}$<br>[cf. I, 4.3, (i)] |
| <b>Combinatorial<br/>prototype</b> assoc’d<br>to <i>mult. symm.</i> | <b>nodes</b> of mod $p$<br>Hecke correspondence<br>[cf. II, 4.11.4, (iii), (c)]                                                                                                                                                  | <b>nodes</b> of mod $p$<br>Hecke correspondence<br>[cf. II, 4.11.4, (iii), (c)]                                                                          |
| <b>Coric symmetries</b>                                             | $z \mapsto z, -\bar{z}$                                                                                                                                                                                                          | $\{\pm 1\}$                                                                                                                                              |

![Fig. 6.4 (picture of the figure from the PDF)](figures/IUTch-I/p178-fig-6.4.png)

Fig. 6.4: Comparison of  $\mathbb{F}_l^{\times \pm}$ ,  $\mathbb{F}_l^*$ -symmetries  
with the geometry of the upper half-plane

that distinguishes the finer **“combinatorially holomorphic”** [cf. Remarks 4.9.1,

<!-- page 179 -->
(ii); 4.9.2, (iv)]  $\mathbb{F}_l^*$ - and  $\mathbb{F}_l^{\times\pm}$ -**symmetries** of Propositions 4.9, (i); 6.8, (i), from the coarser “**combinatorially real analytic**” [cf. Remarks 4.9.1, (ii); 4.9.2, (iv)]  $\mathfrak{S}_{l^*}$ - and  $\mathfrak{S}_{l^\pm}$ -**symmetries** of Propositions 4.9, (ii), (iii); 6.8, (ii), (iii) — i.e., which do *not* admit a *compatible* bijection between the index sets of the capsules involved and some sort of *set of  $[\pm]$ -label classes of cusps* [cf. the discussion of Remark 4.9.2, (i)]. This relationship with a set of  $[\pm]$ -label classes of cusps will play a *crucial role* in the theory of the *Hodge-Arakelov-theoretic evaluation of the étale theta function* that will be developed in [IUTchII].

(iii) On the other hand, one significant feature of the additive theory of the present §6 which does not appear in the multiplicative theory of §4 is the phenomenon of “**global  $\pm$ -synchronization**” — i.e., at a more concrete level, the various isomorphisms “ ${}^\dagger\zeta$ ” that appear in Proposition 6.5, (i), (ii) — between the  $\pm$ -indeterminacies that occur at the various  $\underline{v} \in \underline{\mathbb{V}}$ . Note that this global  $\pm$ -synchronization is a **necessary “pre-condition”** [i.e., since the natural additive action of  $\mathbb{F}_l$  on  $\mathbb{F}_l$  is *not compatible* with the natural surjection  $\mathbb{F}_l \rightarrow |\mathbb{F}_l|$ ] for the **additive portion** [i.e., corresponding to  $\mathbb{F}_l \subseteq \mathbb{F}_l^{\times\pm}$ ] of the  $\mathbb{F}_l^{\times\pm}$ -*symmetry* of Proposition 6.8, (i). This “additive portion” of the  $\mathbb{F}_l^{\times\pm}$ -symmetry plays the *crucial* role of allowing one to relate the *zero* and *nonzero* elements of  $\mathbb{F}_l$  [cf. the discussion of Remark 6.12.5 below].

(iv) One important property of both the “ ${}^\dagger\zeta$ ’s” discussed in (ii) and the “ ${}^\dagger\zeta$ ’s” discussed in (iii) is that they are constructed by means of **functorial algorithms** from the *intrinsic structure* of a  $\mathcal{D}-\Theta^{\pm\text{ell}}$ - or  $\mathcal{D}-\Theta\text{NF}-\text{Hodge theater}$  [cf. Propositions 4.7, (iii); 6.5, (i), (ii), (iii)] — i.e., not by means of comparison with some **fixed reference model** [cf. the discussion of [AbsTopIII], §I4], such as the objects constructed in Examples 4.3, 4.4, 4.5, 6.2, 6.3. This property will be of *crucial importance* when, in the theory of [IUTchIII], we combine the theory developed in the present series of papers with the theory of *log-shells* developed in [AbsTopIII].

### **Remark 6.12.5.**

(i) One fundamental difference between the  $\mathbb{F}_l^*$ -symmetry of §4 and the  $\mathbb{F}_l^{\times\pm}$ -symmetry of the present §6 lies in the *inclusion of the zero element*  $\in \mathbb{F}_l$  in the symmetry under consideration. This inclusion of the zero element  $\in \mathbb{F}_l$  means, in particular, that the resulting *network of comparison isomorphisms* [cf. Remark 6.12.4, (i)]

allows one to relate the “**zero-labeled**” *prime-strip* to the various “**nonzero-labeled**” *prime-strips*, i.e., the prime-strips labeled by nonzero elements  $\in \mathbb{F}_l$  [or, essentially equivalently,  $\in \mathbb{F}_l^*$ ].

Moreover, as reviewed in Remark 6.12.4, (ii), the  $\mathbb{F}_l^{\times\pm}$ -symmetry allows one to relate the zero-labeled and non-zero-labeled prime-strips to one another in a “*combinatorially holomorphic*” fashion, i.e., in a fashion that is compatible with the various natural bijections [i.e., “ ${}^\dagger\zeta$ ”] with various *sets of global  $\pm$ -label classes of cusps*. Here, it is useful to recall that *evaluation at* [torsion points closely related to] the *zero-labeled cusps* [cf. the discussion of “evaluation points” in Example 4.4, (i)] plays an important role in the theory of *normalization of the étale theta function*

<!-- page 180 -->
— cf. the theory of étale theta functions “*of standard type*”, as discussed in [EtTh], Theorem 1.10; the theory to be developed in [IUTchII].

(ii) Whereas the  $\mathbb{F}_l^{\times\pm}$ -symmetry of the theory of the present §6 has the *advantage* that it allows one to relate zero-labeled and non-zero-labeled prime-strips, it has the [tautological!] *disadvantage* that it does not allow one to “**insulate**” the *non-zero-labeled prime-strips from confusion with the zero-labeled prime-strip*. This issue will be of substantial importance in the theory of **Gaussian Frobenioids** [to be developed in [IUTchII]], i.e., Frobenioids that, roughly speaking, arise from the *theta values*

$$\{ \underline{q}_v^{\underline{j}^2} \} \underline{j}$$

[cf. the discussion of Example 4.4, (i)] *at the non-zero-labeled evaluation points*. Moreover, ultimately, in [IUTchII], [IUTchIII], we shall relate these Gaussian Frobenioids to various *global arithmetic line bundles* on the number field  $F$ . This will require the use of both the *additive* and the *multiplicative* structures on the number field; in particular, it will require the use of the theory developed in §5.

(iii) By contrast, since, in the theory of the present series of papers, we shall not be interested in analogues of the Gaussian Frobenioids that involve the zero-labeled evaluation points, we shall not require an “additive analogue” of the portion [cf. Example 5.1] of the theory developed in §5 concerning global Frobenioids.

### **Remark 6.12.6.**

(i) Another fundamental difference between the  $\mathbb{F}_l^*$ -symmetry of §4 and the  $\mathbb{F}_l^{\times\pm}$ -symmetry of the present §6 lies in the **geometric nature of the “single basepoint”** [cf. the discussion of Remark 6.12.4] that underlies the  $\mathbb{F}_l^{\times\pm}$ -symmetry. That is to say, the various *labels*  $\in T \xrightarrow{\sim} \mathbb{F}_l$  that appear in a  $[\mathcal{D}-]\Theta^{\pm\text{ell}}$ -Hodge theater correspond — *throughout* the various portions [e.g., bridges] of the  $[\mathcal{D}-]\Theta^{\pm\text{ell}}$ -Hodge theater — to collections of cusps in a **single copy** [i.e., connected component] of “ $\mathcal{D}_{\underline{v}}$ ” at each  $\underline{v} \in \mathbb{V}$ ; these collections of cusps are *permuted* by the  $\mathbb{F}_l^{\times\pm}$ -symmetry of the  $[\mathcal{D}-]\Theta^{\text{ell}}$ -bridge [cf. Proposition 6.8, (i)] *without permuting* the collection of valuations  $\mathbb{V}^{\pm} (\subseteq \mathbb{V}(K))$  [cf. the discussion of Definition 6.1, (v)]. This contrasts sharply with the **arithmetic nature of the “single basepoint”** [cf. the discussion of Remark 6.12.4] that underlies the  $\mathbb{F}_l^*$ -symmetry of §4, i.e., in the sense that the  $\mathbb{F}_l^*$ -symmetry [cf. Proposition 4.9, (i)] *permutes* the various  $\mathbb{F}_l^*$ -translates of  $\mathbb{V}^{\pm} = \mathbb{V}^{\pm\text{un}} \subseteq \mathbb{V}^{\text{Bor}} (\subseteq \mathbb{V}(K))$  [cf. Example 4.3, (i); Remark 6.1.1].

(ii) The **geometric nature of the “single basepoint”** of the  $\mathbb{F}_l^{\times\pm}$ -symmetry of a  $[\mathcal{D}-]\Theta^{\pm\text{ell}}$ -Hodge theater [cf. (i)] is more suited to the theory of the

### **Hodge-Arakelov-theoretic evaluation of the étale theta function**

to be developed in [IUTchII], in which the *existence of a “single basepoint”* corresponding to a single connected component of “ $\mathcal{D}_{\underline{v}}$ ” for  $\underline{v} \in \mathbb{V}^{\text{bad}}$  plays a *central role*.

(iii) By contrast, the **arithmetic nature of the “single basepoint”** of the  $\mathbb{F}_l^*$ -symmetry of a  $[\mathcal{D}-]\Theta\text{NF}$ -Hodge theater [cf. (i)] is more suited to the

<!-- page 181 -->
## **explicit construction of the number field $F_{\text{mod}}$ [cf. Example 5.1]**

— i.e., to the construction of an object which is invariant with respect to the  $\text{Aut}(\underline{C}_K)/\text{Aut}_{\underline{c}}(\underline{C}_K) \xrightarrow{\sim} \mathbb{F}_l^*$ -symmetries that appear in the discussion of Example 4.3, (iv). That is to say, if one attempts to carry out a similar construction to the construction of Example 5.1 with respect to the copy of  $\mathcal{D}^{\circ\pm}$  that appears in a  $[\mathcal{D}-]\Theta^{\text{ell}}$ -bridge, then one must *sacrifice the crucial ridigity with respect to*  $\text{Aut}(\mathcal{D}^{\circ\pm})/\text{Aut}_{\pm}(\mathcal{D}^{\circ\pm}) \xrightarrow{\sim} \mathbb{F}_l^*$  [cf. Definition 6.1, (v)] that arises from the structure [i.e., definition] of a  $[\mathcal{D}-]\Theta^{\text{ell}}$ -bridge [cf. Example 6.3; Definition 6.4, (ii)]. Moreover, if one sacrifices this  $\mathbb{F}_l^*$ -rigidity, then one no longer has a situation in which the symmetry under consideration is defined relative to a *single copy of “ $\mathcal{D}_{\underline{v}}$ ”* at each  $\underline{v} \in \underline{\mathbb{V}}$ , i.e., defined with respect to a “*single geometric basepoint*”. In particular, once one sacrifices this  $\mathbb{F}_l^*$ -rigidity, the resulting symmetries are *no longer compatible* with the theory of the *Hodge-Arakelov-theoretic evaluation of the étale theta function* to be developed in [IUTchII] [cf. (ii)].

(iv) One way to understand the difference discussed in (iii) between the *global portions* [i.e., the portions involving copies of  $\mathcal{D}^{\circ}$ ,  $\mathcal{D}^{\circ\pm}$ ] of a  $[\mathcal{D}-]\Theta\text{NF-Hodge theater}$  and a  $[\mathcal{D}-]\Theta^{\pm\text{ell}}$ -Hodge theater is as a reflection of the fact that whereas the *Borel subgroup*

$$\left\{ \begin{pmatrix} * & * \\ 0 & * \end{pmatrix} \right\} \subseteq SL_2(\mathbb{F}_l)$$

is *normally terminal* in  $SL_2(\mathbb{F}_l)$  [cf. the discussion of Example 4.3], the “*semi-unipotent” subgroup*

$$\left\{ \begin{pmatrix} \pm 1 & * \\ 0 & \pm 1 \end{pmatrix} \right\} \subseteq SL_2(\mathbb{F}_l)$$

[which corresponds to the subgroup  $\text{Aut}_{\pm}(\mathcal{D}^{\circ\pm}) \subseteq \text{Aut}(\mathcal{D}^{\circ\pm})$  — cf. the discussion of Definition 6.1, (v)] *fails to be normally terminal* in  $SL_2(\mathbb{F}_l)$ .

(v) In summary, taken as a whole, a  $[\mathcal{D}-]\Theta^{\pm\text{ell}}\text{NF-Hodge theater}$  [cf. Remark 6.12.2, (ii)] may be thought of as a sort of

## **“intricate relay between geometric and arithmetic basepoints”**

that allows one to carry out, in a consistent fashion, both

- (a) the theory of the *Hodge-Arakelov-theoretic evaluation of the étale theta function* to be developed in [IUTchII] [cf. (ii)] and
- (b) the *explicit construction of the number field  $F_{\text{mod}}$*  in Example 5.1 [cf. (iii)].

Moreover, if one thinks of  $\mathbb{F}_l$  as a *finite approximation of  $\mathbb{Z}$*  [cf. Remark 6.12.3], then this intricate relay between geometric and arithmetic — or, alternatively,  $\mathbb{F}_l^{\times\pm}$  [i.e., *additive!*- and  $\mathbb{F}_l^*$  [i.e., *multiplicative!*-] basepoints — may be thought of as a sort of

**global combinatorial resolution of the two combinatorial dimensions** — i.e., **additive** and **multiplicative** [cf. [AbsTopIII], Remark 5.6.1] — of the **ring**  $\mathbb{Z}$ .

<!-- page 182 -->
Finally, we observe in passing that — from a *computational point of view* [cf. the theory of [IUTchIV]!] — it is especially natural to regard  $\mathbb{F}_l$  as a “good approximation” of  $\mathbb{Z}$  when  $l$  is “**sufficiently large**”, as is indeed the case in the situations discussed in [GenEll], §4 [cf. also Remark 3.1.2, (iv)].

$$\begin{array}{c}
\begin{bmatrix} -l^* < \dots < -1 < 0 \\ < 1 < \dots < l^* \end{bmatrix} \quad \{ \underline{\mathcal{F}}_v \}_{v \in \underline{\mathbb{V}}^{\text{bad}}} \quad \left[ \begin{array}{c} 1 < \dots \\ < l^* \end{array} \right] \\
\\
\mathfrak{D}_\prec = /^{\pm} \quad \quad \quad \mathfrak{D}_> = /^* \\
\\
\uparrow \quad \phi_{\pm}^{\Theta^{\pm}} \quad \quad \quad \xrightarrow{\text{glue}} \quad \{0, \prec\} = > \quad \xrightarrow{\text{glue}} \quad \uparrow \quad \phi_*^{\Theta} \\
\\
\begin{array}{c} \{\pm 1\} \quad \left( \begin{array}{c} -l^* < \dots < -1 < 0 \\ < 1 < \dots < l^* \end{array} \right) \quad \quad \quad \left( \begin{array}{c} 1 < \dots \\ < l^* \end{array} \right) \\
\\
/^{\pm} \dots /^{\pm} /^{\pm} /^{\pm} \dots /^{\pm} \quad \quad \quad /^* \dots /^* \\
\\
\mathfrak{D}_T \quad \quad \quad \quad \quad \quad \quad \mathfrak{D}_J \\
\\
\downarrow \quad \phi_{\pm}^{\Theta^{\text{ell}}} \quad \quad \quad \downarrow \quad \phi_*^{\text{NF}} \\
\\
\begin{array}{cccccccc}
\pm & \rightarrow & \pm & & \mathcal{F}_{\text{mod}}^* & & * & \rightarrow & * \\
& \mathbb{F}_l^{\times \pm} & & & \cap & & & \mathbb{F}_l^* & \downarrow \\
\uparrow & \curvearrowright & \downarrow & & \mathcal{F}^* & \leftarrow \text{--} & \mathcal{F}^{\odot} & \uparrow & \curvearrowright \\
\pm & \leftarrow & \pm & & \mathcal{F}^* & & & * & \leftarrow * \\
& & & & & & & \dots & \\
\mathcal{D}^{\odot \pm} & = & \mathcal{B}(\underline{X}_K)^0 & & & & & \mathcal{D}^{\odot} & = \mathcal{B}(\underline{C}_K)^0
\end{array}
\end{array}$$

![Fig. 6.5 (picture of the figure from the PDF)](figures/IUTch-I/p182-fig-6.5.png)

Fig. 6.5: The combinatorial structure of a  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  [cf. also Figs. 4.4, 4.7, 6.1, 6.3, 6.6]

### Definition 6.13.

(i) We define a  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  [relative to the given initial  $\Theta$ -data]

$${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}} \text{NF}}$$

to be a *triple*, consisting of the following data: (a) a  $\Theta^{\pm \text{ell}} \text{-Hodge theater} {}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}}}$  [cf. Definition 6.11, (iii)]; (b) a  $\Theta \text{NF-Hodge theater} {}^\dagger \mathcal{H} \mathcal{T}^{\Theta \text{NF}}$  [cf. Definition 5.5, (iii)]; (c) the [necessarily unique!] *gluing isomorphism* between  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta^{\pm \text{ell}}}$  and  ${}^\dagger \mathcal{H} \mathcal{T}^{\Theta \text{NF}}$  [cf. the discussion of Remark 6.12.2, (i), (ii)]. An illustration of the combinatorial structure of a  $\Theta^{\pm \text{ell}} \text{NF-Hodge theater}$  is given in Fig. 6.5 above [cf. also Fig. 6.6 below].

<!-- page 183 -->
(ii) We define a  $\mathcal{D}-\Theta^{\pm \text{ell}}NF\text{-Hodge theater}$  [relative to the given initial  $\Theta$ -data]

$${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}}NF}$$

to be a *triple*, consisting of the following data: (a) a  $\mathcal{D}-\Theta^{\pm \text{ell}}\text{-Hodge theater} {}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}}NF}$  [cf. Definition 6.4, (iii)]; (b) a  $\mathcal{D}-\Theta NF\text{-Hodge theater} {}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta NF}$  [cf. Definition 4.6, (iii)]; (c) the [necessarily unique!] *gluing isomorphism* between  ${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta^{\pm \text{ell}}NF}$  and  ${}^\dagger \mathcal{H} \mathcal{T}^{\mathcal{D}-\Theta NF}$  [cf. the discussion of Remark 6.12.2, (i), (ii)].

| <i><u>Frobenioid</u></i><br>that appears in a<br>$\Theta^{\pm \text{ell}}NF\text{-Hodge theater}$                            | <i><u>Brief description</u></i>                                                                                                                                        | <i><u>Reference</u></i>                                             |
|------------------------------------------------------------------------------------------------------------------------------|------------------------------------------------------------------------------------------------------------------------------------------------------------------------|---------------------------------------------------------------------|
| Data at $\underline{v} \in \underline{\mathbb{V}}$ of<br>$\mathcal{F}$ -prime-strip<br>corresponding to each<br>$/^\pm, /^*$ | When $\underline{v} \in \underline{\mathbb{V}}^{\text{non}}$ ,<br>corresponds<br>to<br>$\Pi_{\underline{v}} \curvearrowright \mathcal{O}_{F_{\underline{v}}}^{\nabla}$ | I, 5.2, (i)                                                         |
| $\underline{\mathcal{F}}_{\underline{v}}$ at $\underline{v} \in \underline{\mathbb{V}}^{\text{bad}}$                         | <i>tempered Frobenioid</i><br>over the portion of<br>$\mathfrak{D}_>$ at $\underline{v}$                                                                               | I, 5.5, (ii), (iii);<br>I, 3.6, (a); discussion<br>preceding I, 5.4 |
| $\mathcal{F}_{\text{mod}}^*$                                                                                                 | <i>[non-realified]</i><br><i>global Frobenioid</i><br>corresponding to<br>$F_{\text{mod}}$                                                                             | I, 5.5, (i), (iii);<br>I, 5.1, (iii)                                |
| $\mathcal{F}^*$                                                                                                              | <i>[non-realified]</i><br><i>global Frobenioid</i><br>corresponding to<br>$\pi_1(\mathcal{D}^*) \curvearrowright \overline{F}$                                         | I, 5.5, (i), (iii);<br>I, 5.1, (ii), (iii)                          |
| $\mathcal{F}^\odot$                                                                                                          | <i>[non-realified]</i><br><i>global Frobenioid</i><br>corresponding to<br>$\pi_1(\mathcal{D}^\odot) \curvearrowright \overline{F}$                                     | I, 5.5, (i), (iii);<br>I, 5.1, (iii)                                |

![Fig. 6.6 (picture of the figure from the PDF)](figures/IUTch-I/p183-fig-6.6.png)

Fig. 6.6: The Frobenioids that appear in a  $\Theta^{\pm \text{ell}}NF\text{-Hodge theater}$ 

<!-- page 184 -->
## Bibliography

[André] Y. André, On a Geometric Description of  $\text{Gal}(\overline{\mathbb{Q}}_p/\mathbb{Q}_p)$  and a  $p$ -adic Avatar of  $\hat{G}T$ , *Duke Math. J.* **119** (2003), pp. 1-39.

[Asada] M. Asada, The faithfulness of the monodromy representations associated with certain families of algebraic curves, *J. Pure Appl. Algebra* **159** (2001), pp. 123-147.

[Falt] G. Faltings, Endlichkeitssätze für Abelschen Varietäten über Zahlkörpern, *Invent. Math.* **73** (1983), pp. 349-366.

[FRS] B. Fine, G. Rosenberger, and M. Stille, Conjugacy pinched and cyclically pinched one-relator groups, *Rev. Mat. Univ. Complut. Madrid* **10** (1997), pp. 207-227.

[Groth] A. Grothendieck, *letter to G. Faltings* (June 1983) in Lochak, L. Schneps, *Geometric Galois Actions; 1. Around Grothendieck's Esquisse d'un Programme, London Math. Soc. Lect. Note Ser.* **242**, Cambridge Univ. Press (1997).

[NodNon] Y. Hoshi, S. Mochizuki, On the Combinatorial Anabelian Geometry of Nodally Nondegenerate Outer Representations, *Hiroshima Math. J.* **41** (2011), pp. 275-342.

[CbTpII] Y. Hoshi, S. Mochizuki, *Topics Surrounding the Combinatorial Anabelian Geometry of Hyperbolic Curves II: Tripods and Combinatorial Cuspidalization*, RIMS Preprint **1762** (November 2012).

[JP] K. Joshi and C. Pauly, Hitchin-Mochizuki morphism, Opers and Frobenius-destabilized vector bundles over curves, *Adv. Math.* **274** (2015), pp. 39-75.

[Kim] M. Kim, The motivic fundamental group of  $\mathbb{P}^1 \setminus \{0, 1, \infty\}$  and the theorem of Siegel, *Invent. Math.* **161** (2005), pp. 629-656.

[Lang] S. Lang, *Algebraic number theory*, Addison-Wesley Publishing Co. (1970).

[Lehto] O. Lehto, *Univalent Functions and Teichmüller Spaces, Graduate Texts in Mathematics* **109**, Springer-Verlag (1987).

[PrfGC] S. Mochizuki, The Profinite Grothendieck Conjecture for Closed Hyperbolic Curves over Number Fields, *J. Math. Sci. Univ. Tokyo* **3** (1996), pp. 571-627.

[pOrd] S. Mochizuki, A Theory of Ordinary  $p$ -adic Curves, *Publ. Res. Inst. Math. Sci.* **32** (1996), pp. 957-1151.

[pTeich] S. Mochizuki, *Foundations of  $p$ -adic Teichmüller Theory*, AMS/IP Studies in Advanced Mathematics **11**, American Mathematical Society/International Press (1999).

[pGC] S. Mochizuki, The Local Pro- $p$  Anabelian Geometry of Curves, *Invent. Math.* **138** (1999), pp. 319-423.

[HASurI] S. Mochizuki, A Survey of the Hodge-Arakelov Theory of Elliptic Curves I, *Arithmetic Fundamental Groups and Noncommutative Algebra, Proceedings of*

<!-- page 185 -->
*Symposia in Pure Mathematics* **70**, American Mathematical Society (2002), pp. 533-569.

[HASurII] S. Mochizuki, A Survey of the Hodge-Arakelov Theory of Elliptic Curves II, *Algebraic Geometry 2000, Azumino, Adv. Stud. Pure Math.* **36**, Math. Soc. Japan (2002), pp. 81-114.

[AbsAnab] S. Mochizuki, The Absolute Anabelian Geometry of Hyperbolic Curves, *Galois Theory and Modular Forms*, Kluwer Academic Publishers (2004), pp. 77-122.

[CanLift] S. Mochizuki, The Absolute Anabelian Geometry of Canonical Curves, *Kazuya Kato's fiftieth birthday, Doc. Math. 2003, Extra Vol.*, pp. 609-640.

[GeoAnbd] S. Mochizuki, The Geometry of Anabelioids, *Publ. Res. Inst. Math. Sci.* **40** (2004), pp. 819-881.

[SemiAnbd] S. Mochizuki, Semi-graphs of Anabelioids, *Publ. Res. Inst. Math. Sci.* **42** (2006), pp. 221-322.

[QuCnf] S. Mochizuki, Conformal and quasiconformal categorical representation of hyperbolic Riemann surfaces, *Hiroshima Math. J.* **36** (2006), pp. 405-441.

[GlSol] S. Mochizuki, Global Solvably Closed Anabelian Geometry, *Math. J. Okayama Univ.* **48** (2006), pp. 57-71.

[CombGC] S. Mochizuki, A combinatorial version of the Grothendieck conjecture, *Tohoku Math. J.* **59** (2007), pp. 455-479.

[Cusp] S. Mochizuki, Absolute anabelian cuspidalizations of proper hyperbolic curves, *J. Math. Kyoto Univ.* **47** (2007), pp. 451-539.

[FrdI] S. Mochizuki, The Geometry of Frobenioids I: The General Theory, *Kyushu J. Math.* **62** (2008), pp. 293-400.

[FrdII] S. Mochizuki, The Geometry of Frobenioids II: Poly-Frobenioids, *Kyushu J. Math.* **62** (2008), pp. 401-460.

[EtTh] S. Mochizuki, The Étale Theta Function and its Frobenioid-theoretic Manifestations, *Publ. Res. Inst. Math. Sci.* **45** (2009), pp. 227-349.

[AbsTopI] S. Mochizuki, Topics in Absolute Anabelian Geometry I: Generalities, *J. Math. Sci. Univ. Tokyo* **19** (2012), pp. 139-242.

[AbsTopII] S. Mochizuki, Topics in Absolute Anabelian Geometry II: Decomposition Groups and Endomorphisms, *J. Math. Sci. Univ. Tokyo* **20** (2013), pp. 171-269.

[AbsTopIII] S. Mochizuki, Topics in Absolute Anabelian Geometry III: Global Reconstruction Algorithms, *J. Math. Sci. Univ. Tokyo* **22** (2015), pp. 939-1156.

[GenEll] S. Mochizuki, Arithmetic Elliptic Curves in General Position, *Math. J. Okayama Univ.* **52** (2010), pp. 1-28.

[CombCusp] S. Mochizuki, On the Combinatorial Cuspidalization of Hyperbolic Curves, *Osaka J. Math.* **47** (2010), pp. 651-715.

[IUTchII] S. Mochizuki, *Inter-universal Teichmüller Theory II: Hodge-Arakelov-theoretic Evaluation*, RIMS Preprint **1757** (August 2012), to appear in *Publ. Res. Inst. Math. Sci.*

<!-- page 186 -->
[IUTchIII] S. Mochizuki, *Inter-universal Teichmüller Theory III: Canonical Splittings of the Log-theta-lattice*, RIMS Preprint **1758** (August 2012), to appear in *Publ. Res. Inst. Math. Sci.*

[IUTchIV] S. Mochizuki, *Inter-universal Teichmüller Theory IV: Log-volume Computations and Set-theoretic Foundations*, RIMS Preprint **1759** (August 2012), to appear in *Publ. Res. Inst. Math. Sci.*

[MNT] S. Mochizuki, H. Nakamura, A. Tamagawa, The Grothendieck conjecture on the fundamental groups of algebraic curves, *Sugaku Expositions* **14** (2001), pp. 31-53.

[Config] S. Mochizuki, A. Tamagawa, The algebraic and anabelian geometry of configuration spaces, *Hokkaido Math. J.* **37** (2008), pp. 75-131.

[NSW] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of number fields*, *Grundlehren der Mathematischen Wissenschaften* **323**, Springer-Verlag (2000).

[NS] N. Nikolov and D. Segal, Finite index subgroups in profinite groups, *C. R. Math. Acad. Sci. Paris* **337** (2003), pp. 303-308.

[RZ] Ribes and Zaleskii, *Profinite Groups, Ergebnisse der Mathematik und ihrer Grenzgebiete* **3**, Springer-Verlag (2000).

[Stb1] P. F. Stebe, A residual property of certain groups, *Proc. Amer. Math. Soc.* **26** (1970), pp. 37-42.

[Stb2] P. F. Stebe, Conjugacy separability of certain Fuchsian groups, *Trans. Amer. Math. Soc.* **163** (1972), pp. 173-188.

[Stl] J. Stillwell, *Classical topology and combinatorial group theory. Second edition*, *Graduate Texts in Mathematics* **72**, Springer-Verlag (1993).

[Tama1] A. Tamagawa, The Grothendieck Conjecture for Affine Curves, *Compositio Math.* **109** (1997), pp. 135-194.

[Tama2] A. Tamagawa, Resolution of nonsingularities of families of curves, *Publ. Res. Inst. Math. Sci.* **40** (2004), pp. 1291-1336.

[Wiles] A. Wiles, Modular elliptic curves and Fermat's last theorem, *Ann. of Math.* **141** (1995), pp. 443-551.

Updated versions of preprints are available at the following webpage:

<http://www.kurims.kyoto-u.ac.jp/~motizuki/papers-english.html>