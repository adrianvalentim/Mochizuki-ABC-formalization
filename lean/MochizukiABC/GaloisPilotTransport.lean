import MochizukiABC.IsmNormLattice
import Iut.Reconstruction.Local.LogShellMono
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

/-! # Transporting a local multiplier and its additive container

A topological isomorphism of absolute local Galois groups gives two
distinct maps, by reciprocity on the multiplicative groups and by the
reconstructed logarithm on the additive fields. We compare the two
orders of multiplication and transport for Haar measure in the target.
-/

namespace MochizukiABC
open Iut Iut.Reconstruction PadicField MeasureTheory
open scoped Valued WithZero NNReal Pointwise Topology

noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
variable {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra L Ω']
  [Algebra ℚ_[p] Ω] [Algebra ℚ_[p] Ω'] [IsScalarTower ℚ_[p] K Ω] [IsScalarTower ℚ_[p] L Ω']
  [IsAlgClosed Ω] [IsAlgClosed Ω'] [IsGalois K Ω] [IsGalois L Ω']
  [Algebra.IsAlgebraic ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω']

variable (φ : (Ω ≃ₐ[K] Ω) ≃ₜ* (Ω' ≃ₐ[L] Ω'))

private theorem integral_span_mul_le (a b : Lˣ) (h : v p (b : L) ≤ v p (a : L)) (S : Set L) :
    Submodule.span (𝒪 p L) (a • S) ≤ Submodule.span (𝒪 p L) (b • S) := by
  have hle := (nrm_le_iff_v_le a.ne_zero b.ne_zero).mpr h
  let u : 𝒪 p L := Integers.mk ((a : L) / (b : L)) (by
    rw [nrm_div, div_le_one (nrm_pos_iff.mpr b.ne_zero)]
    exact hle)
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  have hm := (Submodule.span (𝒪 p L) (b • S)).smul_mem u
    (Submodule.subset_span (Set.smul_mem_smul_set hz) : b • z ∈ Submodule.span (𝒪 p L) (b • S))
  have he : u • (b • z) = (a : L) * z := by
    change ((a : L) / (b : L)) * ((b : L) * z) = (a : L) * z
    field_simp
  rw [he] at hm
  exact hm

/-- When the multiplier is applied in the target field, the integral span
of all readings of a fixed order is exactly the span of one reading. The
comparison isomorphism and the representative can both vary. -/
theorem galMultiplier_union_integralSpan {ι : Type*} (i₀ : ι)
    (φ : ι → ((Ω ≃ₐ[K] Ω) ≃ₜ* (Ω' ≃ₐ[L] Ω'))) (x : ι → Kˣ)
    (hv : ∀ i, v p (x i : K) = v p (x i₀ : K)) (S : Set L) :
    Submodule.span (𝒪 p L) (⋃ i, galEquiv_multEquiv p p (φ i) (x i) • S) =
      Submodule.span (𝒪 p L) (galEquiv_multEquiv p p (φ i₀) (x i₀) • S) := by
  apply le_antisymm _ (Submodule.span_mono (Set.subset_iUnion _ i₀))
  apply Submodule.span_le.mpr
  apply Set.iUnion_subset
  intro i
  exact fun _ hz => integral_span_mul_le (p := p) _ _ (by
    simp only [v_galEquiv_multEquiv, hv i, le_refl]) S (Submodule.subset_span hz)

variable [Valued K ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)]
  [Valued L ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation L ℤᵐ⁰)]
  [CompleteSpace K] [CharZero K] [CompleteSpace L] [CharZero L]

/-- The additive comparison uses the same reconstructed source on both sides. -/
def localGalLogMap : K ≃+ L :=
  (monoLogEquiv (p := p) (ContinuousMulEquiv.refl (Ω ≃ₐ[K] Ω))).symm.trans (monoLogEquiv (p := p) φ)

theorem localGalLogMap_shell :
    localGalLogMap (p := p) φ '' logShell K p = logShell L p := by
  rw [← image_monoLogEquiv (p := p) (ContinuousMulEquiv.refl (Ω ≃ₐ[K] Ω)), Set.image_image]
  exact (Set.image_congr fun _ _ => (monoLogEquiv (p := p) φ).congr_arg
    ((monoLogEquiv (p := p) (ContinuousMulEquiv.refl (Ω ≃ₐ[K] Ω))).symm_apply_apply _)).trans
    (image_monoLogEquiv (p := p) φ)

omit [CompleteSpace L] in
private theorem continuous_of_shell (F : K ≃+ L) (hF : F '' logShell K p = logShell L p) :
    Continuous F := by
  apply continuous_of_continuousAt_zero F
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpK := norm_p_lt_one_auto (p := p) (k := K)
  have hpL := norm_p_lt_one_auto (p := p) (k := L)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (logShell_isBounded hp.out hpL)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < |B| + 1)) hpL
  let N := p^n
  have hNK : (N : K) ≠ 0 := by exact_mod_cast pow_ne_zero n hp.out.ne_zero
  refine ⟨‖(N : K)‖, norm_pos_iff.mpr hNK, ?_⟩
  intro y hy
  rw [dist_zero_right] at hy
  have hmem : y/(N : K) ∈ logShell K p := by
    apply closedBall_subset_logShell hp.out hpK
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_div, div_le_one (norm_pos_iff.mpr hNK)]
      using hy.le
  have hy' := hB _ (hF.le ⟨_, hmem, rfl⟩)
  have hf : F y = (N : L) * F (y/(N : K)) := by
    rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hNK]
  rw [map_zero, dist_zero_right, hf, norm_mul]
  have hn' : ‖(N : L)‖ * (|B| + 1) < ε := by simpa [N] using (lt_div_iff₀ (by positivity)).mp hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hy'.trans ((le_abs_self B).trans (by linarith)))
    (norm_nonneg _)) hn'

/-- Continuity in both directions follows from the bounded shells and their integral balls. -/
def localGalLogHomeo (φ : (Ω ≃ₐ[K] Ω) ≃ₜ* (Ω' ≃ₐ[L] Ω')) : K ≃ₜ+ L where
  __ := localGalLogMap (p := p) φ
  continuous_toFun := continuous_of_shell _ (localGalLogMap_shell (p := p) φ)
  continuous_invFun := continuous_of_shell (p := p) (localGalLogMap (p := p) φ).symm (by
    rw [← localGalLogMap_shell (p := p) φ]
    exact (localGalLogMap (p := p) φ).toEquiv.symm_image_image _)

/-- With the continuous scalar actions of the local fields, the additive
map reconstructed from the local Galois groups is p-adic linear. -/
def localGalLogLinear [ContinuousSMul ℚ_[p] K] [ContinuousSMul ℚ_[p] L] : K ≃ₗ[ℚ_[p]] L where
  __ := localGalLogMap (p := p) φ
  map_smul' r x := by
    change localGalLogMap (p := p) φ (r • x) = r • localGalLogMap (p := p) φ x
    induction r using isClosed_property (Padic.denseRange_ratCast p)
    · exact isClosed_eq ((localGalLogHomeo (p := p) φ).continuous.comp (continuous_id.smul continuous_const))
        (continuous_id.smul continuous_const)
    · rename_i q
      have hK : (algebraMap ℚ K) q = (q : K) := by
        simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
      have hL : (algebraMap ℚ L) q = (q : L) := by
        simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ L) q
      simpa only [Algebra.smul_def, map_ratCast, Rat.smul_def, hK, hL] using
        map_rat_smul (localGalLogMap (p := p) φ) q x

theorem localGalLogLinear_shell [ContinuousSMul ℚ_[p] K] [ContinuousSMul ℚ_[p] L] :
    localGalLogLinear (p := p) φ '' logShell K p = logShell L p := localGalLogMap_shell φ

variable [ProperSpace K] [ProperSpace L]

omit [CompleteSpace K] [CharZero K] in
private theorem haarChar_eq_of_v_eq (x y : Kˣ) (h : v p (x : K) = v p (y : K)) :
    distribHaarChar K x = distribHaarChar K y := by
  letI := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  let μ := (Measure.addHaar : Measure K)
  let O := Metric.closedBall (0 : K) 1
  have h0 : μ O ≠ 0 := (isOpen_integersSub.measure_pos μ ⟨0, (integersSub K).zero_mem⟩).ne'
  have hfin : μ O ≠ ⊤ := (isCompact_closedBall (0 : K) 1).measure_ne_top
  have heq : x • O = y • O := by
    have hxy := (nrm_eq_iff_v_eq x.ne_zero y.ne_zero).mpr h
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
    dsimp only [O]
    simp only [Metric.mem_closedBall, dist_zero_right, Units.smul_def, smul_eq_mul,
      Units.val_inv_eq_inv_val, ← div_eq_inv_mul, hball_auto (p := p), nrm_div, hxy]
  apply ENNReal.coe_injective
  rw [distribHaarChar_eq_div (μ := μ) h0 hfin, distribHaarChar_eq_div (μ := μ) h0 hfin, heq]

omit [CompleteSpace K] [CharZero K] in
private theorem uniformizer_haarChar :
    distribHaarChar K (Units.mk0 (uniformizer p K) uniformizer_spec.ne_zero) = (q p K : ℝ≥0)⁻¹ := by
  letI := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  let μ := (Measure.addHaar : Measure K)
  let π := Units.mk0 (uniformizer p K) uniformizer_spec.ne_zero
  let ι := (algebraMap (𝒪 p K) K).toAddMonoidHom
  let J := (IsLocalRing.maximalIdeal (𝒪 p K)).toAddSubgroup
  let H := (⊤ : AddSubgroup (𝒪 p K)).map ι
  let I := J.map ι
  have hH : (H : Set K) = Metric.closedBall 0 1 := by
    ext z
    rw [Metric.mem_closedBall, dist_zero_right, hball_auto (p := p)]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact Integers.nrm_coe_le_one a
    · intro hz
      exact ⟨Integers.mk z hz, trivial, rfl⟩
  have hI : (I : Set K) = π • (H : Set K) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      change a ∈ IsLocalRing.maximalIdeal (𝒪 p K) at ha
      rw [Integers.maximalIdeal_eq_span, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      exact ⟨ι b, ⟨b, trivial, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨b, _, rfl⟩, rfl⟩
      refine ⟨Integers.ϖ p K * b, ?_, rfl⟩
      exact (IsLocalRing.maximalIdeal (𝒪 p K)).mul_mem_right b ϖ_mem_maximalIdeal
  have hi : I.relIndex H = q p K := by
    rw [show I.relIndex H = J.relIndex ⊤ from
      AddSubgroup.relIndex_map_map_of_injective J ⊤ Integers.coe_injective,
      AddSubgroup.relIndex_top_right]
    rfl
  haveI : (I.addSubgroupOf H).FiniteIndex := ⟨hi.trans_ne (Nat.zero_lt_of_lt (one_lt_q p K)).ne'⟩
  have hop : IsOpen (H : Set K) := hH ▸ isOpen_integersSub
  have hiop : IsOpen (I : Set K) := hI ▸ (Homeomorph.mulLeft₀ (π : K) π.ne_zero).isOpenMap H hop
  have h := measure_eq_relIndex_mul μ (show I ≤ H from AddSubgroup.map_mono le_top) hiop
  have hpos := ENNReal.toReal_pos (hop.measure_pos μ ⟨0, H.zero_mem⟩).ne'
    (hH ▸ (isCompact_closedBall (0 : K) 1).measure_ne_top)
  rw [hi, hI, ← distribHaarChar_mul μ π] at h
  have hr := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast] at hr
  apply NNReal.eq
  change (distribHaarChar K π : ℝ) = (q p K : ℝ)⁻¹
  apply eq_inv_of_mul_eq_one_left
  apply mul_right_cancel₀ hpos.ne'
  linarith only [hr]

omit [CompleteSpace K] [CharZero K] in
/-- The Haar modulus of an individual field multiplier, in the discrete
valuation normalized to send a uniformizer to one. -/
theorem localMultiplier_haarChar (x : Kˣ) :
    distribHaarChar K x = (q p K : ℝ≥0) ^ (-v p (x : K)) := by
  let π := Units.mk0 (uniformizer p K) uniformizer_spec.ne_zero
  have h := haarChar_eq_of_v_eq (p := p) x (π ^ v p (x : K)) (by
    rw [Units.val_zpow_eq_zpow_val, v_zpow π.ne_zero]
    change v p (x : K) = v p (x : K) * v p (uniformizer p K)
    rw [show v p (uniformizer p K) = 1 from uniformizer_spec, mul_one])
  have hinv (z : Kˣ) : distribHaarChar K z⁻¹ = (distribHaarChar K z)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  rw [h, map_zpow' _ hinv, show distribHaarChar K π = _ from uniformizer_haarChar, inv_zpow']

omit [CompleteSpace K] [CharZero K] [CompleteSpace L] [CharZero L] in
/-- Local reciprocity preserves the additive Haar modulus of each multiplier.
The source and target may be different fields. -/
theorem galMultiplier_haarChar (x : Kˣ) :
    distribHaarChar K x = distribHaarChar L (galEquiv_multEquiv p p φ x) := by
  obtain ⟨_, _, hq, _, _⟩ := galEquiv_invariants (p := p) (p' := p) φ
  rw [localMultiplier_haarChar (p := p), localMultiplier_haarChar (p := p),
    v_galEquiv_multEquiv, hq]

/-- Both orders give the same target Haar measure for every set, including
the marked shell. Equality of the resulting sets is a separate question. -/
theorem localGalLogMap_measure_mul [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [ν.IsAddHaarMeasure]
    (x : Kˣ) (S : Set K) :
    ν (localGalLogMap (p := p) φ '' (x • S)) = ν (galEquiv_multEquiv p p φ x • (localGalLogMap (p := p) φ '' S)) := by
  letI := borel K
  haveI : BorelSpace K := ⟨rfl⟩
  let F := localGalLogHomeo (p := p) φ
  let μ := ν.map F.symm
  haveI : μ.IsAddHaarMeasure := F.symm.isAddHaarMeasure_map ν
  have hμ (A : Set K) : μ A = ν (localGalLogMap (p := p) φ '' A) :=
    (F.symm.toHomeomorph.measurableEmbedding.map_apply ν A).trans
      (congrArg ν (F.toAddEquiv.toEquiv.image_eq_preimage_symm A).symm)
  rw [← hμ, ← distribHaarChar_mul μ x, hμ, galMultiplier_haarChar (p := p) φ x, distribHaarChar_mul]

private theorem shell_mass_pos [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsAddHaarMeasure] : 0 < (μ (logShell K p)).toReal := by
  have hpk := norm_p_lt_one_auto (p := p) (k := K)
  apply ENNReal.toReal_pos
  · exact ((isOpen_integersSub.measure_pos μ ⟨0, (integersSub K).zero_mem⟩).trans_le
      (measure_mono (closedBall_subset_logShell hp.out hpk))).ne'
  · exact (lt_of_le_of_lt (measure_mono subset_closure)
      ((isCompact_closure_logShell hp.out hpk).measure_lt_top)).ne

/-- Exact cost of replacing the transported source multiplier by an
independently prescribed target multiplier, before taking any hull. -/
theorem localGalLogMap_shell_logRatio [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [ν.IsAddHaarMeasure] (x : Kˣ) (y : Lˣ) :
    Real.log ((ν (localGalLogMap (p := p) φ '' (x • logShell K p))).toReal /
      (ν (y • logShell L p)).toReal) =
      (v p (y : L) - v p (x : K) : ℤ) * Real.log (q p L) := by
  have hq : (0 : ℝ) < q p L := by exact_mod_cast Nat.zero_lt_of_lt (one_lt_q p L)
  have hW := shell_mass_pos (p := p) ν
  rw [localGalLogMap_measure_mul φ, localGalLogMap_shell, ← distribHaarChar_mul,
    ← distribHaarChar_mul, localMultiplier_haarChar (p := p), localMultiplier_haarChar (p := p),
    v_galEquiv_multEquiv]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_zpow, NNReal.coe_natCast,
    mul_div_mul_right _ _ hW.ne', Real.log_div (zpow_pos hq _).ne' (zpow_pos hq _).ne',
    Real.log_zpow, Int.cast_neg, Int.cast_sub]
  ring

private theorem logShell_compact_open : IsOpen (logShell K p) ∧ IsCompact (logShell K p) := by
  have hpK := norm_p_lt_one_auto (p := p) (k := K)
  have hop : IsOpen (logShell K p) := by
    rw [← coe_logShellSub hp.out hpK]
    exact AddSubgroup.isOpen_mono (integersSub_le _ _) isOpen_integersSub
  refine ⟨hop, ?_⟩
  · rw [← coe_logShellSub hp.out hpK] at hop ⊢
    have hcl := AddSubgroup.isClosed_of_isOpen _ hop
    rw [← hcl.closure_eq, coe_logShellSub]
    exact isCompact_closure_logShell hp.out hpK

/-- All-level symmetries in the target fix each transported multiplied
shell as a set, before taking the union over comparison isomorphisms. -/
theorem ism_after_localGalLogMap_mul (x : Kˣ) {β : unitsMu p Ω' ≃* unitsMu p Ω'}
    (hβ : β ∈ Ism p Ω' L) :
    let S := algebraMap L Ω' '' (localGalLogMap (p := p) φ '' (x • logShell K p))
    ismLogEquiv β '' S = S := by
  let W := logShellSub hp.out (norm_p_lt_one_auto (p := p) (k := K))
  let M := W.map (AddMonoidHom.mulLeft (x : K))
  have hM : (M : Set K) = x • logShell K p := by
    rw [AddSubgroup.coe_map, show (W : Set K) = logShell K p from coe_logShellSub _ _]
    exact Set.image_congr fun y _ => (Units.smul_def x y).symm
  obtain ⟨ho, hc⟩ := logShell_compact_open (p := p) (K := K)
  have hMo : IsOpen (M : Set K) := hM ▸ (Homeomorph.mulLeft₀ (x : K) x.ne_zero).isOpenMap _ ho
  have hMc : IsCompact (M : Set K) := hM ▸ hc.image (continuous_const.mul continuous_id)
  change ismLogEquiv β '' (algebraMap L Ω' '' (_ '' _)) = _
  rw [← hM]
  exact ism_preserves_lattice_in_coordinates hβ (localGalLogHomeo (p := p) φ) M hMo hMc

/-- Taking the union over Galois identifications increases volume precisely
when two of the transported multiplied shells differ as subsets of the
target. A single identification suffices as the reference. -/
theorem localGalLogMap_union_gain_iff [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [ν.IsAddHaarMeasure] (x : Kˣ) (P : ((Ω ≃ₐ[K] Ω) ≃ₜ* (Ω' ≃ₐ[L] Ω')) → Prop) (hφ : P φ) :
    let A := fun ψ => localGalLogMap (p := p) ψ '' (x • logShell K p)
    ν (A φ) < ν (⋃ ψ, ⋃ (_ : P ψ), A ψ) ↔ ∃ ψ, P ψ ∧ A ψ ≠ A φ := by
  intro A
  obtain ⟨hop, hc⟩ := logShell_compact_open (p := p) (K := K)
  have hAo (ψ) : IsOpen (A ψ) := (localGalLogHomeo (p := p) ψ).toHomeomorph.isOpenMap _
    ((Homeomorph.mulLeft₀ (x : K) x.ne_zero).isOpenMap _ hop)
  have hAc (ψ) : IsCompact (A ψ) := (hc.image (continuous_const.mul continuous_id)).image
    (localGalLogHomeo (p := p) ψ).continuous
  have hmass (ψ) : ν (A ψ) = ν (A φ) := by
    dsimp only [A]
    rw [localGalLogMap_measure_mul, localGalLogMap_measure_mul, localGalLogMap_shell, localGalLogMap_shell,
      ← distribHaarChar_mul, ← distribHaarChar_mul, ← galMultiplier_haarChar, ← galMultiplier_haarChar]
  let U := ⋃ ψ, ⋃ (_ : P ψ), A ψ
  have hle {ψ} (hψ : P ψ) : A ψ ⊆ U := fun _ hz => Set.mem_iUnion.mpr
    ⟨ψ, Set.mem_iUnion.mpr ⟨hψ, hz⟩⟩
  constructor
  · contrapose!
    intro he
    apply measure_mono
    exact Set.iUnion_subset fun ψ => Set.iUnion_subset fun hψ => (he ψ hψ).le
  · rintro ⟨ψ, hψ, hd⟩
    by_contra! h
    have hsame {τ} (hτ : P τ) : ν (U \ A τ) = 0 := by
      rw [measure_sdiff (hle hτ) (hAo τ).measurableSet.nullMeasurableSet (hAc τ).measure_ne_top]
      exact tsub_eq_zero_of_le ((hmass τ).symm ▸ h)
    have incl {τ σ} (hτ : P τ) (hσ : P σ) : A τ ⊆ A σ := by
      intro z hz
      by_contra hn
      have hpos := ((hAo τ).sdiff (hAc σ).isClosed).measure_pos ν ⟨z, hz, hn⟩
      exact hpos.not_ge ((measure_mono (Set.sdiff_subset_sdiff_left (hle hτ))).trans_eq (hsame hσ))
    exact hd (Set.Subset.antisymm (incl hψ hφ) (incl hφ hψ))

section Marked
open Iut.LocalConstruct Iut.ThetaLink NumberField

/-- On an actual marked theta-value profile the local discrepancy from
the reciprocity image of the single pilot is exactly the square-label
cost, for every Galois identification with the specified target field. -/
theorem markedProfile_transport_logRatio (D : InitialThetaData.{0}) {w : FinitePlace D.Kt}
    (hw : IsBadK D w) {ξ : Fin (Wall.nC D) → completionAt D.Kt w} (hξ : IsValueProfile D hw ξ)
    (j : Fin (Wall.nC D)) (hpw : residueChar w = p)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [ν.IsAddHaarMeasure] :
    let E := completionAt D.Kt w
    letI := padicAlgebra hpw
    letI := finite_padicAlgebra hpw
    let Ω := AlgebraicClosure E
    letI : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] E Ω
    let r := Units.mk0 (D.qroot w) (D.qroot_ne_zero w)
    ∀ φ : (Ω ≃ₐ[E] Ω) ≃ₜ* (Ω' ≃ₐ[L] Ω'),
      Real.log ((ν (localGalLogMap (p := p) φ '' ((ξ j) • logShell E p))).toReal /
        (ν (galEquiv_multEquiv p p φ r • logShell L p)).toReal) =
        (1 - ((j.val + 1) ^ 2 : ℕ) : ℝ) * v p (D.qroot w) * Real.log (q p L) := by
  intro E Ω r φ
  letI := padicAlgebra hpw
  letI := finite_padicAlgebra hpw
  haveI : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] E Ω
  have hn := hξ.norm_eq D j
  change ‖ξ j‖ = ‖D.qroot w ^ (j.val + 1) ^ 2‖ at hn
  have hx : ξ j ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne (norm_ne_zero_iff.mpr
    (pow_ne_zero _ (D.qroot_ne_zero w))))
  let x := Units.mk0 (ξ j) hx
  have hv : v p (x : E) = ((j.val + 1) ^ 2 : ℕ) * v p (D.qroot w) := by
    rw [← v_pow (D.qroot_ne_zero w)]
    apply (nrm_eq_iff_v_eq hx (pow_ne_zero _ (D.qroot_ne_zero w))).mp
    exact le_antisymm ((norm_le_norm_iff hball_auto _ _).mp hn.le)
      ((norm_le_norm_iff hball_auto _ _).mp hn.ge)
  have h := localGalLogMap_shell_logRatio (p := p) φ ν x (galEquiv_multEquiv p p φ r)
  rw [v_galEquiv_multEquiv, hv] at h
  have hs : x • logShell E p = ξ j • logShell E p :=
    Set.image_congr fun y _ => Units.smul_def x y
  rw [hs] at h
  rw [h]
  push_cast
  change ((v p (D.qroot w) : ℝ) - _ * _) * _ = _
  ring

/-- Independent choices of Galois comparison at each label retain the
strictly negative Gaussian mean log-ratio at a marked place. -/
theorem markedProfile_transport_mean (D : InitialThetaData.{0}) {w : FinitePlace D.Kt}
    (hw : IsBadK D w) {ξ : Fin (Wall.nC D) → completionAt D.Kt w} (hξ : IsValueProfile D hw ξ)
    (hpw : residueChar w = p) [MeasurableSpace L] [BorelSpace L] (ν : Measure L)
    [ν.IsAddHaarMeasure] :
    let E := completionAt D.Kt w
    letI := padicAlgebra hpw
    letI := finite_padicAlgebra hpw
    let Ω := AlgebraicClosure E
    letI : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] E Ω
    let r := Units.mk0 (D.qroot w) (D.qroot_ne_zero w)
    ∀ φ : Fin (Wall.nC D) → ((Ω ≃ₐ[E] Ω) ≃ₜ* (Ω' ≃ₐ[L] Ω')),
      let cost := (1 - D.wallS) * v p (D.qroot w) * Real.log (q p L)
      (∑ j, Real.log ((ν (localGalLogMap (p := p) (φ j) '' (ξ j • logShell E p))).toReal /
        (ν (galEquiv_multEquiv p p (φ j) r • logShell L p)).toReal)) / Wall.nC D = cost ∧ cost < 0 := by
  intro E Ω r φ cost
  letI := padicAlgebra hpw
  letI := finite_padicAlgebra hpw
  haveI : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] E Ω
  have hv : 0 < v p (D.qroot w) := (nrm_lt_one_iff_v_pos (D.qroot_ne_zero w)).mp
    ((norm_lt_one_iff' hball_auto _).mp (norm_qroot_lt_one D hw))
  constructor
  · have hj (j : Fin (Wall.nC D)) := markedProfile_transport_logRatio D hw hξ j hpw ν (φ j)
    rw [Finset.sum_congr rfl fun j _ => hj j]
    have hn : (Wall.nC D : ℝ) ≠ 0 := by exact_mod_cast (Wall.nC_pos D).ne'
    have hs : (∑ j : Fin (Wall.nC D), (((j.val + 1) ^ 2 : ℕ) : ℝ)) =
        D.wallS * Wall.nC D := by
      change _ = Wall.sFactor (Wall.nC D) * _
      rw [Wall.sFactor, div_mul_cancel₀ _ hn]
      simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
        (Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℝ) + 1) ^ 2) (Wall.nC D))
    dsimp only [cost]
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, hs]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn]
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr D.one_lt_wallS)
      (by exact_mod_cast hv)) (Real.log_pos (by exact_mod_cast one_lt_q p L))

end Marked

end
end MochizukiABC
