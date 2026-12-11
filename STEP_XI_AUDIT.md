# Formal Lean 4 Audit of IUT III, Step (xi): Non-Derivability, Extracted Witnesses, and the Remark 3.10.2 Composite

**Formalization:** [`lean/MochizukiABC/StepXIAudit.lean`](lean/MochizukiABC/StepXIAudit.lean) (1,388 lines; **56** `#audit_abc`-verified declarations; zero `sorry`s; zero warnings; standard Lean 4 classical axioms `[propext, Classical.choice, Quot.sound]` only)  
**Verification:** Lean 4.32.0. The main build audits **1,135** declarations. The Step (xi) module also replays with `leanchecker`.

**Primary sources audited:** [`markdown/IUTch-III.md`](markdown/IUTch-III.md) / [`text/IUTch-III.txt`](text/IUTch-III.txt) (May 2020 text, pp. 89–196) and [`revisions.md`](revisions.md) (2012–2020 revision log)

---

## Executive Summary

**Earlier dependency.** [Gaussian localization](GAUSSIAN_LOCALIZATION.md) identifies a separate compatibility failure at IUT III, Proposition 3.7(v), when using the realifications of the local inclusions. Step (i) of the proof of Corollary 3.12 uses the identification of the two pilot constructions. The [23 Lean checks](lean/MochizukiABC/GaussianLocalization.lean) concern the arithmetic obstruction. The map identification and the construction of the datum are explained in the note.

A central question surrounding Shinichi Mochizuki's *Inter-universal Teichmüller Theory* (IUT I–IV) is whether the 2018–2020 revisions—distinct copies of $\mathbb{R}$ (`{}^Θ ℝ` vs. `{}^q ℝ`), the abstract ordered-monoid formulation of Remark 2.4.2, the 4-stage `(sQ1)–(sQ4)` closed loop via tensor-power determinants $\det_{\otimes M}$, the set-theoretic $\bar{\wedge}$-quotient $E \bar{\wedge} S$ and `(cQ3)` local-global $\bar{\wedge}$-collections in Remark 3.9.5, the 6-arrow composite in Remarks 3.10.2 and 3.11.1(iii), and the toy model in Remark 3.12.2(ii)—resolve the Scholze–Stix obstruction to **IUT III, Corollary 3.12, Step (xi)**.

Building on Project LANA's conditional formalization of IUT IV → *abc* and its abstract independence theorem ([`Iut/WallEquiv/NonDerivable.lean`](lean/vendor/iut/Iut/WallEquiv/NonDerivable.lean)), together with the height-deficit and Arakelov analyses in [`lean/MochizukiABC`](lean/MochizukiABC), this audit formalizes these 2019–2020 hypotheses in Lean 4 and establishes eight machine-checked results:

1. **Two distinct ordered real lines (`{}^Θ ℝ`, `{}^q ℝ`) and multiplicative $\mathbb{R}_{>0}$ (Remarks 2.4.2 & 3.12.2(ii)):** Separating the two degree lines yields two unique ordered linear isomorphisms under their respective normalizations: `thetaIso` (mapping pilot to pilot, scaling charts by $1/s$) and `monoIso` (preserving degree/log-volume charts). Their coordinate-free holonomy `monoIso ∘ thetaIso⁻¹` is exact scalar multiplication by $s = \ell(\ell+1)/12 > 1$ (multiplicatively, $y \mapsto y^s$). Pushing the 0-column hull ray forward via `thetaIso` contains the $q$-pilot iff $0 \le V$ (tautological, independent of $|\log q|$), whereas pushing it forward via `monoIso` contains the $q$-pilot iff $(s - 1)|\log q| \le V$ (`SSIneq D`). Connecting either map to a published arrow requires identifying which normalization that arrow induces.
2. **Remark 3.9.5's $\bar{\wedge}$-quotient, $\det_{\otimes M}$, hull closure, and `(sQ4)` vertical shifts:** Formalizing the literal quotient $E \bar{\wedge} S$ (`UpperQuot`), arbitrary tensor powers $M \ge 1$ (`detPow`), downward-closed hull-closure invariance `(P1)`, and arbitrary 1-column vertical log-Kummer shifts `(sQ4)` inside `ExtendedThm311Package`—and proving exact set equality between the quotient hulls and the sets of scaled log-volumes of transported `(Ind3)` / `InHull` regions—leaves numerical loop closure equivalent to `SSIneq D` (and `Corollary312Variant` with the `(Ind2)` gap). For every $M \ge 1$ and $m \in \mathbb{Z}$, there exist models with $V > 0$ where **both** loops fail.
3. **Remark 3.12.2(ii)'s toy model `(a^toy)`–`(f^toy)`:** Simultaneously assigning $* \mapsto -h \in \mathbb{R}$ and $* \mapsto (-\infty, -sh + \varepsilon] \subseteq \mathbb{R}$ on the same symbol `*` in the same copy of $\mathbb{R}$ is consistent for all $h > 0, s > 1, \varepsilon \in \mathbb{R}$ without implying $-h \in (-\infty, -sh + \varepsilon]$ (witness $h = 10, s = 2, \varepsilon = 1$). This refutes deriving membership from simultaneous assignments alone and places the proof burden squarely on `(e^toy)`'s claim of an intrinsic construction compatible with the input assignment.
4. **Conditional incompatibility in Remark 3.12.1(ii)'s generalized $\lambda$-$\Theta$-link:** Under the fixed-$R$ interpretation (fixing one datum `D` and one right-hand side $R = -|\log \underline{\Theta}|$), Mochizuki's printed quantifier (`∀ λ ∈ ℚ_{>0}, ∀ C_Θ, R ≤ C_Θ · |log q| → -λ ≤ C_Θ`) is formally equivalent to $0 \le R$. Consequently, on any genuine datum realizing $R < 0$ (the non-trivial case of the opening WLOG split in Corollary 3.12, p. 174), the universal-$\lambda$ bound with the same $\lambda$-independent $R$ cannot hold. Identifying whether the generalized construction retains that same numerical $R$, and whether a genuine datum realizes $R < 0$, are separate issues; thus this is a conditional incompatibility rather than an unconditional contradiction.
5. **Unconditional container positivity & slope constraint:** We prove $0 < \text{log-vol}(\mathrm{hull}(VC(I)))$ unconditionally for every genuine `D : InitialThetaData`. Even without `(T2)`/`VolCompat` or `ThetaShift`, any adelic region in `InHullOfImage D` reaching volume $\ge -|\log q|$ implies `Corollary312Variant` (and uniformly implies `ABC`). For any construction delivering both `-|log q| ≤ effVol` and `effVol ≤ -κ·|log q| + V + gap(D)`, we obtain `(κ - 1)·|log q| ≤ V + gap(D)`, which is strictly tautological whenever $\kappa \le 1$ (giving zero bound on $|\log q|$).
6. **Numerical data extracted from `(cQ3)` witnesses, concrete `GlobalRealified` morphisms, & `CanonicalFamily` separation (Part VII):** Formalizing `LocalGlobalWitness` as the numerical data extracted from a proposed `(cQ3)` witness (`HasLinHom`, monotone local degrees, degree-preserving maps indexed by `SymGrp`, and localization sum) gives a sufficient route to the designated-hull bound (`-a ≤ R`, `Corollary312Variant`) or the `(Ind3)` target (`-a ≤ R - gap(D)`, `SSIneq D`). Separately, inside the trunk's concrete `GlobalRealified D.Kt`, existence of a degree-one (`f.deg = 1`, linear) morphism from the `M`-scaled hull divisor to the `M`-scaled `q`-pilot object (`-MR ≤ Ma`, reversing the signed log-volume direction because normalized divisor degree is minus log-volume) is an equivalent formulation of each comparison. On [`CanonicalFamily.lean`](lean/MochizukiABC/CanonicalFamily.lean), `canonicalNoncontainment_with_loopClosure` (following Astra's check) shows that literal containment `InHullOfImage D (qRegion D)` fails on genuine data where **both** numerical closed loops succeed via global cross-place volume recovery.
7. **Exact 6-arrow trace of Remark 3.10.2 & Remark 3.11.1(iii) (Part VIII):** Page 152 of IUT III supplies the 8-node, 10-arrow commutative rectangle (`F_env..F_lgp`, `E_env..E_lgp`), to which `Remark3102Diagram` appends the 1-column codomain `F_delta` and `thetaLink : F_LGP ≃ F_delta` (`pilotLGP ↦ pilotDelta`). The three squares identify the 6-arrow composite `l₂⁻¹ → l₁⁻¹ → k₁ → u₁ → u₂ → u₃ : F_LGP ≃ E_lgp` with `k₄ ∘ l₃ = u₃ ∘ k₃` (`comp3111_eq_k4_l3`), and the 7-arrow path starting at `pilotDelta` via `thetaLink⁻¹` ends at `k₄ (l₃ pilotLGP) ∈ E_lgp` (`fullChain3111_pilot`). Tracking the marked pilot degrees `-a` and `-sa` (`remark3102_degree_trichotomy`): `thetaLink⁻¹` has ratio `c_θ = s` on `pilotDelta`; **if** the 6-arrow composite preserves its degree (`c_3111 = 1`) and a return comparison preserves the same normalization (`c_mono = 1`), the transported marked point has degree `-sa < -a`. Moreover, both numerical loops can still fail even in the presence of a commuting `Remark3102Diagram` with identity 0-column composite (`exists_remark3102_extended_fails`).
8. **Exact asymptotic equivalence with bounded-degree *abc*:** Combining Parts I–VIII with [`HeightComparison.lean`](lean/MochizukiABC/HeightComparison.lean) and [`HeightShortfall.lean`](lean/MochizukiABC/HeightShortfall.lean) shows that bridging Step (xi) asymptotically (`SublinearPilotDeficit` or `SublinearHullRecovery`) is logically equivalent to bounded-degree `tripodTheory.StatementII` (which implies classical rational `ABC`), and across the IUT IV prime-selection window $4\Delta(x,\ell)/(\ell + 5) = h_{\mathrm{can}}(x) - (\mathrm{logDiff}(x) + \mathrm{logCond}(x)) + o(h)$ uniformly in $\ell$.

---

## Scope, Honesty Boundary, and Attribution

Precision about what is machine-checked versus what remains a paper-to-code obligation is essential:

* **What is *not* claimed:**
  * We do **not** prove that the *abc* conjecture or the inequality of Corollary 3.12 (`-|log q| ≤ -|log Θ|`) is false.
  * We do **not** claim that Lean alone rules out every arithmetic construction achieving both bounds with $\kappa > 1$, nor that `ExtendedThm311Package` formally exhausts every object or morphism in the unformalized paper.
  * We do **not** claim strict logical strength of `StatementII` over classical rational `ABC`: the repository proves `SublinearPilotDeficit ↔ StatementII` and `StatementII → ABC`.
* **What *is* machine-checked in Lean 4:**
  * The **56** audited declarations from [`StepXIAudit.lean`](lean/MochizukiABC/StepXIAudit.lean) (among **1,135** total in [`ABCAudit.lean`](lean/ABCAudit.lean)) are verified with zero `sorry`s under `[propext, Classical.choice, Quot.sound]` only, and the module replays cleanly under `leanchecker`.
  * In particular, the specified numerical, quotient, and diagrammatic hypotheses (distinct lines, $\det_{\otimes M}$, `UpperQuot`, `(P1)` hull closure, `(sQ4)` shifts, and a commuting `Remark3102Diagram` with identity 0-column composite) are formally **insufficient** to derive Step (xi).
* **Exact remaining obligation for the published Step (xi) inference:**  
  The stronger conclusion about Mochizuki's published text turns on (a) which degree normalizations its actual arithmetic Kummer, evaluation, and return maps induce (in particular, commutativity of the Remark 3.10.2 rectangle alone does not force `c_3111 = 1`—one must verify the scales of the published arrows), (b) which outputs the indeterminacies `(Ind1)–(Ind3)`, sign conditions, product formula, and inverse systems of regions permit, and (c) constructing—*independently of Step (xi-f)*—an actual `(cQ3)` local-global arithmetic witness (or an equivalent concrete degree-one linear morphism from the `M`-scaled designated hull divisor to the `M`-scaled `q`-pilot object in `GlobalRealified D.Kt`, accounting for the sign reversal between log-volumes and divisor degrees).
* **Attribution:** This work builds directly on:
  * **Project LANA (`lana-agents/iut`)** vendored in [`lean/vendor/iut`](lean/vendor/iut) (`Iut/Wall/`, `Iut/WallEquiv/Gap.lean`, `Iut/WallEquiv/NonDerivable.lean`, `Iut/Frobenioid/Wall.lean`, `Iut/MainTheorem.lean`);
  * **Upstream `MochizukiABC` analysis** in [`lean/MochizukiABC`](lean/MochizukiABC) (`StepXI.lean`, `BadShell.lean`, `PilotDeficit.lean`, `HeightComparison.lean`, `HeightShortfall.lean`, `OptimalHeightError.lean`, `PilotSection.lean`, `PacketDivisor.lean`, `CanonicalFamily.lean`, `Reduction.lean`);
  * **Toshihisa Urahigashi's Remark 3.9.5 formalization** in [`lean/vendor/Urahigashi`](lean/vendor/Urahigashi) (`Remark395HullIsAClosure.lean`, `ActualValuePartProfileIndependence.lean`);
  * **Critical reviews and independent Lean checks** by GPT 6.2 Astra ([`RESEARCH_DIRECTIONS.md`](RESEARCH_DIRECTIONS.md)), including `bothLoopsWithCanonicalNoncontainment`, `scaledDiagram` / `commuting_with_nonunit_composite`, and `numericalWitness_iff`, which refined every precision boundary above.

---

## Core Diagram: Remark 3.10.2 Rectangle + $\Theta$-Link + Return Comparison

```mermaid
flowchart LR
    FD["1-column input F_Δ\n(added to p. 152 rectangle)\npilot: q-pilot (-a)"]
    FLGP["0-column F_LGP\npilot: Θ-pilot (-s·a)"]
    FGAU["0-column F_gau"]
    FENV["0-column F_env"]
    FLGP2["0-column F_lgp"]
    EENV["(0,∘) E_env"]
    EGAU["(0,∘) E_gau"]
    ELGP["(0,∘) E_LGP"]
    ELGP2["(0,∘) E_lgp\n7-arrow endpoint: k₄(l₃(pilotLGP))"]
    COL1["1-column comparison\n(additional map requiring\nidentification; hull ≤ R)"]

    FD -- "θ⁻¹ (added;\nratio c_θ = s on pilot)" --> FLGP
    FLGP -- "l₂⁻¹" --> FGAU
    FGAU -- "l₁⁻¹" --> FENV
    FENV -- "k₁" --> EENV
    EENV -- "u₁" --> EGAU
    EGAU -- "u₂" --> ELGP
    ELGP -- "u₃" --> ELGP2
    FLGP -. "l₃" .-> FLGP2
    FLGP2 -. "k₄ (comp3111 = k₄ ∘ l₃;\nratio c_3111, hyp. c_3111 = 1)" .-> ELGP2
    ELGP2 -. "return comparison\n(param. c_mono, hyp. c_mono = 1)" .-> COL1
```

The three squares of the Remark 3.10.2 rectangle (IUT III, p. 152) identify the 6-arrow composite `comp3111 : F_LGP ≃ E_lgp` with `k₄ ∘ l₃`. The marked pilots have degrees `-a` and `-sa`, so the inverse $\Theta$-link has ratio `s` on that pilot. **If** the 6-arrow composite preserves its degree (`c_3111 = 1`) and a return transport preserves the same normalization (`c_mono = 1`), the transported marked point has degree `-sa < -a`. To apply this computation to Step (xi), one must identify the relevant degree comparisons on the published arithmetic maps and account for the permitted outputs of the hull construction.

---

## Detailed Breakdown of the Eight Formalized Parts

### Part I: Two Distinct Ordered Real Lines & Multiplicative $\mathbb{R}_{>0}$ (Remarks 2.4.2 & 3.12.2(ii))
* Remark 2.4.2(i) retains the pilot after forgetting units. For the vendored prime-strip over a fixed datum, the primitive local generators and their images under the common gluing maps give an isomorphism-invariant divisor. With the local weights of Remark 2.4.2(ii) they recover the input log-volume exactly. Step (xi-f) still requires an allowed output whose evaluation in the input column has the requisite volume. [Prime-strip theorems](lean/MochizukiABC/PrimeStripPilot.lean) · [Degree normalizations](RESEARCH_DIRECTIONS.md#what-the-prime-strip-isomorphism-preserves)
* **Primary text:** [`IUTch-III.md`, Remark 2.4.2(iii)–(vi), pp. 89–91](markdown/IUTch-III.md#L1823-L1884); [`IUTch-III.md`, Remark 3.12.2(ii), pp. 190–191](markdown/IUTch-III.md#L4058-L4097).
* **Lean declarations ([`StepXIAudit.lean`, L86–L371](lean/MochizukiABC/StepXIAudit.lean#L86-L371)):** `OrderedLine.not_nonneg_of_orderPreserving_pilot`, `eq_thetaIso_of_pilot`, `eq_monoIso_of_chart`, `twoLine_holonomy_eq_smul`, `monoIso_eq_thetaIso_iff`, `pilot_mem_thetaIso_hullRay_iff` (`↔ 0 ≤ V`), `pilot_mem_monoIso_hullRay_iff` (`↔ L₀.pilotDeg - L₁.pilotDeg ≤ V`), `mult_holonomy_eq_rpow`, `mult_pilot_mem_thetaPow_iff`, `mult_pilot_mem_mono_iff`, and distinct nominal types `TaggedReal 0` / `TaggedReal 1`.

### Part II: Remark 3.9.5's $\bar{\wedge}$-Quotient, $\det_{\otimes M}$, Hull Closure, and `(sQ4)` Closed Loop
* **Primary text:** [`IUTch-III.md`, Remark 3.9.5(v)–(ix), pp. 132–144](markdown/IUTch-III.md#L2920-L3129).
* **Lean declarations ([`StepXIAudit.lean`, L382–L766](lean/MochizukiABC/StepXIAudit.lean#L382-L766)):** `UpperQuot`, `toUpperQuot_eq_upperBarPoint_iff`, `toUpperQuot_injOn_compl`, `detTransportedHull_eq_Iic`, `isLowerSet_detTransportedHull`, `closedLoop_upperBar_iff`, `ExtendedThm311Package`, `qPilot_transport_any_eq`, `transportedHull_eq_image_lgp`, `transportedFullHull_eq_image_inHull`, `closedLoop_hullClosure_invariant`, `closedLoop_ofThetaData_iff` (`↔ SSIneq D`), `closedLoopWithGap_ofThetaData_iff` (`↔ Corollary312Variant`), and `exists_extended_closedLoop_fails` (for every $M \ge 1, m \in \mathbb{Z}$, countermodel with $V > 0$ breaking both numerical loops).

### Part III: Remark 3.12.2(ii)'s Toy Model `(a^toy)`–`(f^toy)`
* **Primary text:** [`IUTch-III.md`, Remark 3.12.2(ii), pp. 190–191](markdown/IUTch-III.md#L4058-L4097).
* **Lean declarations ([`StepXIAudit.lean`, L772–L815](lean/MochizukiABC/StepXIAudit.lean#L772-L815)):** `toy_simultaneous_assignments_consistent` (witness `h = 10, s = 2, ε = 1`), `toy_two_identifications_dichotomy`, and `toy_mochizuki_exact_case` (Mochizuki's printed `s = 2`).

### Part IV: Remark 3.12.1(ii)'s Generalized $\lambda$-$\Theta$-Link (Conditional Incompatibility under Fixed $R$)
* **Primary text:** [`IUTch-III.md`, Corollary 3.12, p. 174](markdown/IUTch-III.md#L3772-L3780); [`IUTch-III.md`, Remark 3.12.1(ii), pp. 186–187](markdown/IUTch-III.md#L3994-L4003).
* **Lean declarations ([`StepXIAudit.lean`, L821–L909](lean/MochizukiABC/StepXIAudit.lean#L821-L909)):** `cTheta_ge_neg_one_iff_variant`, `rhs_nonneg_of_generalized_cor312`, `cTheta_ge_neg_lam_forall_iff_rhs_nonneg`, `not_generalized_cor312_of_rhs_neg`, and `rhs_nonneg_iff_primeShellMass_add_gap`.

### Part V: Unconditional Container Positivity & Slope Constraint
* **Lean declarations ([`StepXIAudit.lean`, L914–L996](lean/MochizukiABC/StepXIAudit.lean#L914-L996)):** `primeShellMass_nonneg`, `hullVolume_pos`, `hullVolume_add_gap_pos`, `variant_of_any_inHull_achieving_qPilot`, `abc_of_any_inHull_achieving_qPilot`, `not_inHull_of_achieving_qPilot_of_not_variant`, `iut_slope_tradeoff`, and `trivial_bound_of_slope_le_one`.

### Part VI: Unified Master Summary of Parts I–V
* **Lean declaration ([`StepXIAudit.lean`, L1014–L1044](lean/MochizukiABC/StepXIAudit.lean#L1014-L1044)):** `iut_stepXI_audit_master`, uniting Parts I–V with `SublinearPilotDeficit ↔ StatementII`, `SublinearHullRecovery ↔ StatementII`, and `Cor312VariantHolds → ABC`.

### Part VII: Numerical Data Extracted from `(cQ3)` Witnesses, Concrete `GlobalRealified` Morphisms, & `CanonicalFamily`
* **Primary text:** [`IUTch-III.md`, Remark 3.9.5(ix) `(cQ3)`, pp. 141–142](markdown/IUTch-III.md#L3075-L3095) (`[FrdI]`, Definition 1.2(i) linear morphisms).
* **Correction to the interpretation of the numerical witness.** Its local monotonicity and localization sum are extra hypotheses. The three items of (lc-gl) alone do not supply them. [Local-global test](HULL_GLUING.md) and [20 audited declarations](lean/MochizukiABC/HullGluing.lean) give a counterexample and the exact gluing criterion in the realified model. The component containing the hull with identity structure maps must be distinguished from other components, even when the global object is the same.
* [Full strip isomorphisms and scale](HULL_GLUING.md#what-does-the-full-strip-isomorphism-do-to-the-scale) computes the multiplier on all lines in a family of global presentations. [17 audited declarations](lean/MochizukiABC/MarkedScale.lean) include the equivalence between calibrating one nonzero degree and obtaining the designated bound.
* **Lean declarations ([`StepXIAudit.lean`, L1054–L1197](lean/MochizukiABC/StepXIAudit.lean#L1054-L1197)):**
  * `LocalGlobalWitness`, `globDeg_le_hullGlobDeg`, and `hullGlobDeg_symAct`: models the numerical data extracted from a proposed `(cQ3)` witness (`HasLinHom`, monotone local degrees, degree-preserving maps indexed by `SymGrp`, and localization sum); as Astra verified (`numericalWitness_iff`), such an abstract record exists with `globDeg = x` and `hullGlobDeg = y` iff `x ≤ y`, underscoring why constructing the actual arithmetic witness on a specified datum is substantive.
  * `variant_of_localGlobalWitness` (sufficient route to the full designated hull target `-a ≤ R`) vs. `ssIneq_of_localGlobalWitness` (sufficient route to the `(Ind3)` container target `-a ≤ R - gap(D)`).
  * `globalRealified_detPow_hom_iff_variant` and `globalRealified_detPow_hom_iff_ss`: equivalent formulations directly inside `GlobalRealified D.Kt` via degree-one (`f.deg = 1`, linear) morphisms running from the `M`-scaled hull divisor (`packetDivisorObj`) to the `M`-scaled `q`-pilot object (`qPilotObj`) — where the arrow reverses relative to signed log-volumes because normalized divisor degree is minus log-volume (`-MR ≤ Ma`).
  * `canonicalNoncontainment_with_loopClosure`: exhibits genuine `D` where `¬ InHullOfImage D (qRegion D)` yet both `ClosedLoopCloses` and `ClosedLoopClosesWithGap` hold for every `L, K, M ≥ 1, m : ℤ`.

**Further check on the endpoints.** For any nonempty sets of labels and any two positive
integer powers, the scaled full hull and scaled input are never isomorphic in
`GlobalRealified D.Kt`. Their normalized degrees differ because only the full hull has a
transcendental exponential of its log-volume. A linear morphism can still exist in the
required direction. The prime-strip isomorphisms in (xi-e) precede the evaluation.
In (xi-f) the input could occur strictly inside the interval of output volumes.
[Separation theorem](lean/MochizukiABC/HullMetric.lean#L267) · [Scope of the test](RESEARCH_DIRECTIONS.md#can-the-full-hull-itself-recover-the-input)

### Part VIII: Exact 6-Arrow Trace of Remark 3.10.2 & Remark 3.11.1(iii)
* **Primary text:** [`text/IUTch-III.txt`, Remark 3.10.2, p. 152](text/IUTch-III.txt#L10259-L10335) and [Remark 3.11.1(iii), p. 161](text/IUTch-III.txt#L10958-L10981).
* **Lean declarations ([`StepXIAudit.lean`, L1202–L1388](lean/MochizukiABC/StepXIAudit.lean#L1202-L1388)):**
  * `Remark3102Diagram`: the 8-node, 10-arrow commutative rectangle of IUT III, p. 152 (`F_env..F_lgp`, `E_env..E_lgp`, `l₁..l₃`, `u₁..u₃`, `k₁..k₄`, commuting squares `sq₁..sq₃`), extended by `F_delta` and `thetaLink : F_LGP ≃ F_delta` (`pilotLGP ↦ pilotDelta`).
  * `comp3111_eq_u3_k3`, `comp3111_eq_k4_l3`, and `fullChain3111_pilot` (axioms: `[Quot.sound]` only): prove the 6-arrow composite `F_LGP ≃ E_lgp` equals `k₄ ∘ l₃ = u₃ ∘ k₃`, and the 7-arrow path starting at `pilotDelta` via `thetaLink⁻¹` ends at `k₄ (l₃ pilotLGP) ∈ E_lgp`.
  * `remark3102_degree_trichotomy`: conditional on `hCompScale` (ratio `c_3111` on `pilotLGP`) and real parameter `c_mono`, proves `c_θ = s`, `c_3111 = 1 → (c_mono · c_3111 · c_θ = 1 ↔ c_mono = 1/s)`, and `c_3111 = 1 → c_mono = 1 → c_mono · degElgp(fullChain3111 pilotDelta) = -sa < -a`. *(As Astra's `scaledDiagram` demonstrates, commutativity of the rectangle alone permits `c_3111 = 1/s`, so `c_3111 = 1` is a substantive hypothesis on the published maps.)*
  * `exists_remark3102_extended_fails`: proves both numerical loops can fail (`0 < V`) even in the presence of a commuting `Remark3102Diagram` whose 10 rectangle arrows are identities.

---

## Reproducing the Verification

From the repository root:

```sh
cd lean
lake build
lake env leanchecker MochizukiABC.StepXIAudit
lake env leanchecker MochizukiABC.HullMetric
lake env leanchecker MochizukiABC.PrimeProductTest
```

Expected result:
* `MochizukiABC.StepXIAudit`: builds with **zero errors and zero warnings**, and replays cleanly under `leanchecker`.
* `ABCAudit.lean`: verifies **1,135** distinct audited declarations, including the **56** audited declarations from `MochizukiABC.StepXIAudit`, each depending solely on subsets of `[propext, Classical.choice, Quot.sound]` (with `comp3111_eq_u3_k3`, `comp3111_eq_k4_l3`, and `fullChain3111_pilot` depending on `[Quot.sound]` alone).
