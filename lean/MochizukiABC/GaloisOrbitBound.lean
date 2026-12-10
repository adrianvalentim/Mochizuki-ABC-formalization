import MochizukiABC.GaloisPilotTransport
import MochizukiABC.PrimePowerFamily

/-! # A common bound for changes of local Galois coordinates

The additive comparison preserves every integral prime-power multiple of
the log-shell, even between different fields. The bound below allows all
shell-preserving additive identifications and all representatives of an order.
-/

namespace MochizukiABC

open Iut Iut.Reconstruction Iut.LocalConstruct NumberField PadicField MeasureTheory
open scoped Valued WithZero Pointwise NNReal ENNReal

noncomputable section

private theorem map_primePower_mul {E L : Type*} [Field E] [CharZero E] [Field L] [CharZero L]
    (F : E ≃+ L) (p : ℕ) (m : ℤ) (y : E) :
    F ((p : E)^m * y) = (p : L)^m * F y := by
  simpa only [Rat.smul_def, Rat.cast_zpow, Rat.cast_natCast] using map_rat_smul F ((p : ℚ)^m) y

section Completion
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (w : FinitePlace K)
local notation "E" => completionAt K w
variable {L : Type*} [Field L] [Valued L ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation L ℤᵐ⁰)]
  [CharZero L]

/-- Saturating in the source first gives the very same prime-power multiple
of the target shell under every shell-preserving additive identification. -/
theorem factorOrbit_image_primePower (hw : residueChar w = p) {x : E} (hx : x ≠ 0) :
    ∃ m : ℤ, ∀ (F : E ≃+ L), F '' Iut.logShell E p = Iut.logShell L p →
      F '' factorOrbit p (.finite w) x = (((p : ℕ) : L)^m * ·) '' Iut.logShell L p := by
  obtain ⟨m, hm⟩ := factorOrbit_eq_primePower_shell w hw hx
  refine ⟨m, fun F hF => ?_⟩
  rw [hm, ← hF, Set.image_image, Set.image_image]
  exact Set.image_congr fun y _ => map_primePower_mul F p m y

/-- All target readings with a given source order. The identifications range
over even more maps than those induced by local Galois-group isomorphisms. -/
def transportedOrderShell (L : Type*) [Field L] [Valued L ℤᵐ⁰]
    [Valuation.RankOne (Valued.v : Valuation L ℤᵐ⁰)] (p : Nat.Primes) (d : ℝ) : Set L :=
  {z | ∃ F : E ≃+ L, F '' Iut.logShell E p = Iut.logShell L p ∧ ∃ x : E, x ≠ 0 ∧
    ordp K w x = d ∧ ∃ y ∈ Iut.logShell E p, F (x * y) = z}

/-- Shifting the source order by an integer shifts the entire union of target
readings by exactly that power of the rational prime, with no tameness hypothesis. -/
theorem transportedOrderShell_add_int (hw : residueChar w = p) (d : ℝ) (m : ℤ) :
    transportedOrderShell w L p (d + m) =
      (((p : ℕ) : L)^m * ·) '' transportedOrderShell w L p d := by
  have hpE : ((p:ℕ) : E) ≠ 0 := by exact_mod_cast p.2.ne_zero
  have ho (n : ℤ) : ordp K w (((p:ℕ) : E)^n) = n := by
    simpa only [← hw] using ordp_zpow_residueChar w n
  ext z
  constructor
  · rintro ⟨F,hF,x,hx,hd,y,hy,rfl⟩
    let u := ((p:ℕ) : E)^(-m) * x
    have hu : u ≠ 0 := mul_ne_zero (zpow_ne_zero _ hpE) hx
    have hux : ((p:ℕ) : E)^m * u = x := by
      simp [u, zpow_ne_zero m hpE]
    refine ⟨F (u*y), ⟨F,hF,u,hu,?_,y,hy,rfl⟩, ?_⟩
    · rw [show u = _ from rfl, ordp_mul _ _ _ (zpow_ne_zero _ hpE) hx, ho, hd]
      push_cast
      ring
    · change ((p:ℕ) : L)^m * F (u*y) = F (x*y)
      rw [← map_primePower_mul F p, ← mul_assoc, hux]
  · rintro ⟨_,⟨F,hF,x,hx,hd,y,hy,rfl⟩,rfl⟩
    refine ⟨F,hF,((p:ℕ) : E)^m*x,mul_ne_zero (zpow_ne_zero _ hpE) hx,?_,y,hy,?_⟩
    · rw [ordp_mul _ _ _ (zpow_ne_zero _ hpE) hx, ho, hd, add_comm]
    · rw [mul_assoc, map_primePower_mul]

/-- At moderate ramification the entire union, before taking an integral
span, lies in the target shell scaled by the floor of the source order. -/
theorem transportedOrderShell_subset (hw : residueChar w = p)
    (he : ramIdx K w ≤ (p : ℕ) - 2) (d : ℝ) :
    transportedOrderShell w L p d ⊆ (((p : ℕ) : L)^⌊d⌋ * ·) '' Iut.logShell L p := by
  rintro _ ⟨F,hF,x,hx,hd,y,hy,rfl⟩
  have hp2 : (p : ℕ) ≠ 2 := by have := ramIdx_pos' w; omega
  obtain ⟨u,hu,hm⟩ := exists_mul_mem_logShell w hx (hw.symm ▸ hy)
  change x * y = ((residueChar w : ℕ) : E) ^ _ * u at hm
  rw [hw, hd, logLatticeA_add_B_eq_zero hp2 (ramIdx_pos' w) he, sub_zero] at hm
  exact ⟨F u, hF.le ⟨u, hw ▸ hu, rfl⟩, (map_primePower_mul F p ⌊d⌋ u).symm.trans
    (congrArg F hm.symm)⟩

end Completion

variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] L] [Valued L ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation L ℤᵐ⁰)]
  [CompleteSpace L] [CharZero L] [ProperSpace L]

omit [CompleteSpace L] [CharZero L] [ProperSpace L] in
private theorem norm_le_of_span_bound {S : Set L} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ z ∈ S, ‖z‖ ≤ B) {t : L} (ht : t ∈ Submodule.span (𝒪 p L) S) : ‖t‖ ≤ B := by
  induction ht using Submodule.span_induction with
  | mem z hz => exact hS z hz
  | zero => simpa using hB
  | add u t _ _ hu ht => exact (IsUltrametricDist.norm_add_le_max u t).trans (max_le hu ht)
  | smul c t _ ht =>
    change ‖(c : L) * t‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg t) ((hball_auto (p := p) _).mpr
      (Integers.nrm_coe_le_one c))).trans ht

/-- An integral span cannot cross the largest norm already attained on a
scaled shell. A multiplier of strictly smaller valuation gives an explicit
point of its shell outside the span. -/
theorem scaledShell_not_subset_integralSpan {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : v p b < v p a) :
    ¬ ((b * ·) '' Iut.logShell L p) ⊆ (Submodule.span (𝒪 p L) ((a * ·) '' Iut.logShell L p) : Set L) := by
  let W := Iut.logShell L p
  have hpk := norm_p_lt_one_auto (p := p) (k := L)
  have hone : (1 : L) ∈ W := closedBall_subset_logShell hp.out hpk (by simp)
  let G := logShellSub hp.out hpk
  have ho : IsOpen (G : Set L) := AddSubgroup.isOpen_mono (integersSub_le _ _) isOpen_integersSub
  have hc : IsCompact W := by
    have hcl := AddSubgroup.isClosed_of_isOpen G ho
    rw [coe_logShellSub] at hcl
    simpa only [W, hcl.closure_eq] using isCompact_closure_logShell hp.out hpk
  obtain ⟨y,hy,hymax⟩ := hc.exists_isMaxOn ⟨1,hone⟩ (continuous_norm.continuousOn)
  have hypos : 0 < ‖y‖ := (norm_pos_iff.mpr one_ne_zero).trans_le (hymax hone)
  have hn : ‖a‖ < ‖b‖ := (norm_lt_norm_iff hball_auto _ _).mpr ((nrm_lt_iff_v_lt ha hb).mpr hv)
  intro hsub
  have hall {t : L} (ht : t ∈ Submodule.span (𝒪 p L) ((a * ·) '' W)) : ‖t‖ ≤ ‖a‖ * ‖y‖ := by
    apply norm_le_of_span_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _ ht
    rintro _ ⟨u,hu,rfl⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hymax hu) (norm_nonneg _)
  have h := hall (hsub ⟨y,hy,rfl⟩)
  rw [norm_mul] at h
  exact (mul_lt_mul_of_pos_right hn hypos).not_ge h


private theorem spanShell_mass [MeasurableSpace L] [BorelSpace L] (μ : Measure L) [μ.IsAddHaarMeasure] :
    let B := (Submodule.span (𝒪 p L) (Iut.logShell L p) : Set L)
    μ B ≠ 0 ∧ μ B ≠ ⊤ := by
  intro B
  have hpk := norm_p_lt_one_auto (p := p) (k := L)
  have hin : (integersSub L : Set L) ⊆ B :=
    (closedBall_subset_logShell hp.out hpk).trans Submodule.subset_span
  obtain ⟨b,hb⟩ := isBounded_iff_forall_norm_le.mp (logShell_isBounded hp.out hpk)
  have hzero := hb 0 ((closedBall_subset_logShell hp.out hpk) (by simp))
  rw [norm_zero] at hzero
  have hout : B ⊆ Metric.closedBall 0 b := fun t ht => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_of_span_bound hzero hb ht
  exact ⟨((isOpen_integersSub.measure_pos μ ⟨0,(integersSub L).zero_mem⟩).trans_le (measure_mono hin)).ne',
    (lt_of_le_of_lt (measure_mono hout) (isCompact_closedBall (0 : L) b).measure_lt_top).ne⟩

omit [CompleteSpace L] [CharZero L] [ProperSpace L] [Valued L ℤᵐ⁰]
    [Valuation.RankOne (Valued.v : Valuation L ℤᵐ⁰)] in
private theorem span_mul_image (a : Lˣ) (S : Set L) :
    (Submodule.span (𝒪 p L) (a • S) : Set L) = a • (Submodule.span (𝒪 p L) S : Set L) := by
  let f := LinearMap.mulLeft (𝒪 p L) (a : L)
  exact congrArg (fun M : Submodule (𝒪 p L) L => (M : Set L)) (Submodule.map_span f S).symm

private theorem v_prime_eq_e (p : ℕ) [Fact p.Prime] (Z : Type*) [Field Z] [Algebra ℚ_[p] Z]
    [FiniteDimensional ℚ_[p] Z] : v p (p : Z) = e p ℚ_[p] Z := by
  rw [← map_natCast (algebraMap ℚ_[p] Z), v_algebraMap, v_p_Qp, mul_one]

section Pilot
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {P : Nat.Primes}
local notation "E" => completionAt F w
variable {T : Type*} [Field T] [Valued T ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation T ℤᵐ⁰)]
  [CharZero T] [CompleteSpace T] [ProperSpace T] [Algebra ℚ_[P.1] T] [FiniteDimensional ℚ_[P.1] T]
variable {Ω' : Type*} [Field Ω'] [Algebra T Ω'] [Algebra ℚ_[P.1] Ω'] [IsScalarTower ℚ_[P.1] T Ω']
  [IsAlgClosed Ω'] [IsGalois T Ω'] [Algebra.IsAlgebraic ℚ_[P.1] Ω']

omit [CompleteSpace T] [ProperSpace T] [Valued T ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation T ℤᵐ⁰)] in
private theorem compare_pilot_primePower (hw : residueChar w = P) (r : Eˣ) (m : ℤ)
    (hd : ordp F w r < m) :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    let Ω := AlgebraicClosure E
    letI : Algebra.IsAlgebraic ℚ_[P.1] Ω := Algebra.IsAlgebraic.trans ℚ_[P.1] E Ω
    ∀ φ : (Ω ≃ₐ[E] Ω) ≃ₜ* (Ω' ≃ₐ[T] Ω'),
      v P.1 ((galEquiv_multEquiv P.1 P.1 φ r : Tˣ) : T) < v P.1 (((P : ℕ) : T)^m) := by
  intro Ω φ
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  haveI : Algebra.IsAlgebraic ℚ_[P.1] Ω := Algebra.IsAlgebraic.trans ℚ_[P.1] E Ω
  have hpE : ((P : ℕ) : E) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hpT : ((P : ℕ) : T) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hm : ordp F w (((P : ℕ) : E)^m) = m := by
    simpa only [← hw] using ordp_zpow_residueChar w m
  have hn : ‖((P : ℕ) : E)^m‖ < ‖(r : E)‖ := by
    by_contra! h
    have hle : ordp F w (((P : ℕ) : E)^m) ≤ ordp F w r :=
      div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr r.ne_zero) h))
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    exact hd.not_ge (hm ▸ hle)
  have hv := (nrm_lt_iff_v_lt (zpow_ne_zero m hpE) r.ne_zero).mp
    ((norm_lt_norm_iff (hball_auto (p := P.1)) _ _).mp hn)
  rw [v_galEquiv_multEquiv, v_zpow hpT, v_prime_eq_e P.1 T, ← (galEquiv_invariants (p := P.1) (p' := P.1) φ).2.2.2.2]
  rwa [v_zpow hpE, v_prime_eq_e P.1 E] at hv

/-- A single pilot of order strictly below the floor of the theta order
escapes the integral span of *all* transported readings in every target
field admitting a local Galois comparison. -/
theorem galoisPilot_outside_orderSpan (hw : residueChar w = P)
    (he : ramIdx F w ≤ (P : ℕ) - 2) (r : Eˣ) {d : ℝ} (hd : ordp F w r < ⌊d⌋) :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    let Ω := AlgebraicClosure E
    letI : Algebra.IsAlgebraic ℚ_[P.1] Ω := Algebra.IsAlgebraic.trans ℚ_[P.1] E Ω
    ∀ φ : (Ω ≃ₐ[E] Ω) ≃ₜ* (Ω' ≃ₐ[T] Ω'),
      ¬ ((galEquiv_multEquiv P.1 P.1 φ r : Tˣ) • Iut.logShell T P) ⊆
        (Submodule.span (𝒪 P.1 T) (transportedOrderShell w T P d) : Set T) := by
  intro Ω φ
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  haveI : Algebra.IsAlgebraic ℚ_[P.1] Ω := Algebra.IsAlgebraic.trans ℚ_[P.1] E Ω
  let m := ⌊d⌋
  have hpT : ((P : ℕ) : T) ≠ 0 := by exact_mod_cast P.2.ne_zero
  have hval := compare_pilot_primePower w hw r m hd φ
  intro hsub
  apply scaledShell_not_subset_integralSpan (zpow_ne_zero m hpT) (Units.ne_zero _) hval
  exact hsub.trans (Submodule.span_mono (transportedOrderShell_subset (L := T) w hw he d))

/-- Product-of-volumes comparison after independent unions and integral spans
at all labels in a fixed target. Its logarithm tests the equally weighted
mean when all readings are positive. -/
theorem galoisPilot_volumeProduct_lt (hw : residueChar w = P) (he : ramIdx F w ≤ (P : ℕ) - 2)
    (r : Eˣ) {n : ℕ} (d : Fin n → ℝ) (hd : n * ordp F w r < ∑ j, (⌊d j⌋ : ℝ))
    [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [μ.IsAddHaarMeasure] :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    let Ω := AlgebraicClosure E
    letI : Algebra.IsAlgebraic ℚ_[P.1] Ω := Algebra.IsAlgebraic.trans ℚ_[P.1] E Ω
    ∀ φ : (Ω ≃ₐ[E] Ω) ≃ₜ* (Ω' ≃ₐ[T] Ω'),
      (∏ j, μ (Submodule.span (𝒪 P.1 T) (transportedOrderShell w T P (d j)) : Set T)) <
        μ (Submodule.span (𝒪 P.1 T) (galEquiv_multEquiv P.1 P.1 φ r • Iut.logShell T P) : Set T)^n := by
  intro Ω φ
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  haveI : Algebra.IsAlgebraic ℚ_[P.1] Ω := Algebra.IsAlgebraic.trans ℚ_[P.1] E Ω
  let u := Units.mk0 ((P : ℕ) : T) (by exact_mod_cast P.2.ne_zero)
  let b := galEquiv_multEquiv P.1 P.1 φ r
  let B := (Submodule.span (𝒪 P.1 T) (Iut.logShell T P) : Set T)
  have hbound (j) : μ (Submodule.span (𝒪 P.1 T) (transportedOrderShell w T P (d j)) : Set T) ≤
      (distribHaarChar T (u^⌊d j⌋) : ℝ≥0∞) * μ B := by
    rw [distribHaarChar_mul, ← span_mul_image]
    apply measure_mono (Submodule.span_mono ?_)
    intro t ht
    obtain ⟨z,hz,h⟩ := transportedOrderShell_subset w hw he (d j) ht
    refine ⟨z,hz,?_⟩
    simpa only [Units.smul_def,smul_eq_mul,Units.val_zpow_eq_zpow_val,u,Units.val_mk0] using h
  have hsum (s : Finset (Fin n)) : ∏ j ∈ s, u^⌊d j⌋ = u^(∑ j ∈ s, ⌊d j⌋) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi,ih,zpow_add]
  have hval := compare_pilot_primePower w hw (r^n) (∑ j, ⌊d j⌋) (by
    rw [Units.val_pow_eq_pow_val, ordp_pow', Int.cast_sum]; exact hd) φ
  have hχ : distribHaarChar T (u^(∑ j, ⌊d j⌋)) < distribHaarChar T (b^n) := by
    rw [localMultiplier_haarChar (p := P.1), localMultiplier_haarChar (p := P.1)]
    apply zpow_lt_zpow_right₀ (by exact_mod_cast one_lt_q P.1 T)
    apply neg_lt_neg
    simpa only [map_pow, b, u, Units.val_zpow_eq_zpow_val, Units.val_mk0] using hval
  obtain ⟨h0,hfin⟩ := spanShell_mass (p := P.1) μ
  apply lt_of_le_of_lt (Finset.prod_le_prod' (fun j _ => hbound j))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    span_mul_image, ← distribHaarChar_mul, mul_pow, ← ENNReal.ofNNReal_finsetProd,
    ← map_prod, hsum, ← ENNReal.coe_pow, ← map_pow (distribHaarChar T) b n]
  exact ENNReal.mul_left_strictMono (ENNReal.pow_ne_zero h0 n) (ENNReal.pow_ne_top hfin)
    (ENNReal.coe_lt_coe.mpr hχ)

end Pilot

open Iut.Tripod Iut.LocalTheory Iut.Wall Iut.ThetaLink

/-- Every genuine choice of the theta value and Galois identification occurs
in the union used for the bound at that label. -/
theorem markedProfile_subset_orderShell (D : InitialThetaData.{0}) {w : FinitePlace D.Kt}
    (hw : IsBadK D w) {ξ : Fin (nC D) → completionAt D.Kt w} (hξ : IsValueProfile D hw ξ)
    (j : Fin (nC D)) {P : Nat.Primes} {T : Type*} [Field T] [Valued T ℤᵐ⁰]
    [Valuation.RankOne (Valued.v : Valuation T ℤᵐ⁰)] (A : completionAt D.Kt w ≃+ T)
    (hA : A '' Iut.logShell (completionAt D.Kt w) P = Iut.logShell T P) :
    A '' (ξ j • Iut.logShell (completionAt D.Kt w) P) ⊆
      transportedOrderShell w T P (thetaOrder D j w) := by
  have hn := hξ.norm_eq D j
  change ‖ξ j‖ = ‖D.qroot w ^ (j.val + 1) ^ 2‖ at hn
  have hx : ξ j ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr
    (pow_ne_zero _ (D.qroot_ne_zero w))))
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨A,hA,ξ j,hx,by simp only [ordp,thetaOrder,hn],y,hy,rfl⟩

/-- Floor rounding at each label cannot offset a mean Gaussian excess of one
unit of normalized order. The strict inequality also covers the endpoint. -/
theorem pilotOrderSum_lt_floorSum (D : InitialThetaData.{0}) (w : FinitePlace D.Kt)
    (hcost : 1 ≤ (D.wallS - 1) * ordp D.Kt w (D.qroot w)) :
    (nC D : ℝ) * ordp D.Kt w (D.qroot w) < ∑ j, (⌊thetaOrder D j w⌋ : ℝ) := by
  let n := nC D
  let z := ordp D.Kt w (D.qroot w)
  have hn : 0 < n := Wall.nC_pos D
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ j : Fin n, thetaOrder D j w) = (D.wallS * n) * z := by
    simp only [thetaOrder, ordp_pow', Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℝ) + 1)^2), InitialThetaData.wallS, sFactor]
    dsimp only [n,z]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hn.ne')]
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin n)))
    Finset.univ_nonempty fun j _ => Int.sub_one_lt_floor (thetaOrder D j w)
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  apply lt_of_le_of_lt _ h
  change 1 ≤ (D.wallS - 1) * z at hcost
  nlinarith only [mul_le_mul_of_nonneg_left hcost hn'.le]

/-- On arbitrarily high rational points the global variant holds and each
selected prime has a marked, moderately ramified place where the largest
label satisfies the strict exclusion criterion above. -/
theorem unbounded_galoisPilot_separation (H : ℝ) :
    ∃ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 ∧ H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          Corollary312Variant (concreteVariantData D) ∧
          ∃ (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) (i : Fin (nC D)),
            let w := sectPlace D.placeSect v
            i.val + 1 = nC D ∧ IsBadK D w ∧ ramIdx D.Kt w ≤ (p : ℕ) - 2 ∧
              ordp D.Kt w (D.qroot w) < ⌊thetaOrder D i w⌋ ∧
              (nC D : ℝ) * ordp D.Kt w (D.qroot w) < ∑ j, (⌊thetaOrder D j w⌋ : ℝ) := by
  obtain ⟨p,a,b,ha,hb,hprime,_,hdiv,_,hcop,_,_,_,hx,hdeg,hH,_,_,hsel,hall⟩ :=
    unbounded_primePower_legendre_comparisons 552960 H
  refine ⟨_,hx,hdeg,hH,hsel,fun ℓ s => ?_⟩
  obtain ⟨hlarge,_,A,hcomp⟩ := hall ℓ s
  let D := thetaDataOf tripodProviders (triplePoint a b ha hb) s.prime A.seven A.sl2 A.nondiv A.bad A.core
  have hm : p^8 ∣ a*b*(a+b) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv b) (a+b)
  obtain ⟨v,ht,hz⟩ := rationalThetaData_moderate_place tripodProviders ha hb hcop s.prime
    A.seven A.sl2 A.nondiv A.bad A.core ⟨p,hprime⟩ hlarge hm
  let w := sectPlace D.placeSect v
  let z := ordp D.Kt w (D.qroot w)
  let n := nC D
  have hn : 2 ≤ n := D.two_le_ellStar
  let i : Fin (nC D) := ⟨n-1, by change n-1<n; omega⟩
  have hi : i.val+1 = n := by change n-1+1=n; omega
  have hz' : 8 / (D.ℓ : ℝ) ≤ z := hz
  have hpos : 0 < z := (div_pos (by norm_num) D.ℓ_pos).trans_le hz'
  have hbad : IsBadK D w := by
    by_contra h
    have h1 : D.qroot w = 1 := qrootOf_of_not D h
    simp [z,h1,ordp] at hpos
  refine ⟨A,hcomp,⟨p,hprime⟩,v,i,hi,hbad,ht,?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ : 2 * (n : ℝ) + 1 = D.ℓ := by
    exact_mod_cast (Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D))
  have hcoeff : (D.ℓ : ℝ) ≤ 8 * ((n : ℝ)^2 - 1) := by
    rw [← hℓ]; nlinarith [sq_nonneg ((n : ℝ)-2)]
  have h1 : 1 ≤ ((n : ℝ)^2 - 1) * z := by
    have h := (le_div_iff₀ D.ℓ_pos).mpr (by linarith only [hcoeff] :
      1 * D.ℓ ≤ ((n : ℝ)^2 - 1) * 8)
    rw [mul_div_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hz' (by nlinarith [sq_nonneg ((n : ℝ)-2)]))
  have hid : thetaOrder D i w = (n : ℝ)^2 * z := by
    simp only [thetaOrder, ordp_pow', hi, Nat.cast_pow, z]
  constructor
  · rw [hid]
    exact (by linarith only [h1] : z ≤ (n : ℝ)^2 * z - 1).trans_lt (Int.sub_one_lt_floor _)
  · apply pilotOrderSum_lt_floorSum
    have hav : (D.ℓ : ℝ) ≤ (D.wallS - 1) * 8 := by
      rw [InitialThetaData.wallS, sFactor_eq (Wall.nC_pos D), ← hℓ]
      change 2 * (n : ℝ) + 1 ≤ (((n + 1 : ℝ) * (2 * n + 1) / 6) - 1) * 8
      nlinarith [sq_nonneg ((n : ℝ)-2)]
    have h := (le_div_iff₀ D.ℓ_pos).mpr (by linarith only [hav] : 1 * D.ℓ ≤ (D.wallS - 1) * 8)
    rw [mul_div_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr D.one_lt_wallS.le))

end
end MochizukiABC
