import MochizukiABC.LargeAuxiliaryShell
import MochizukiABC.PrimeProductBound

namespace MochizukiABC

open Iut Iut.Wall Iut.Frobenioid Iut.Tripod

/-- If the finite shell mass covers one sixth of the Tate log-degree, the
finite norm comparison itself has a positive margin. -/
theorem finite_surplus_of_six_shellMass (D : InitialThetaData.{0})
    (hq : D.qPilot.logQ ≤ 6 * ∑ p ∈ shellPrimes D, primeShellMass D p) :
    ((1:ℝ)/6 + 1/(2*(D.ℓ:ℝ))) * D.qPilot.logQ + processionOrbitGain D ≤
      -pilotDeficit D - archimedeanShellVolume D.ℓ := by
  have hs := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ((D.ℓ:ℝ)+5)/24)
  unfold pilotDeficit archimedeanShellVolume
  rw [show (1:ℝ)/(2*(D.ℓ:ℝ)) = (12/(D.ℓ:ℝ))/24 by ring]
  linarith only [hs]

theorem finiteNormProduct_surplus_of_six_shellMass (D : InitialThetaData.{0})
    (hq : D.qPilot.logQ ≤ 6 * ∑ p ∈ shellPrimes D, primeShellMass D p)
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (m : ℕ) (Z : ArithDivZ D.Kt)
    (hz : castDiv D.Kt Z = m • pilotComparisonDivisor D l) :
    (m : ℝ) * Module.finrank ℚ D.Kt *
      (((1:ℝ)/6 + 1/(2*(D.ℓ:ℝ))) * D.qPilot.logQ + processionOrbitGain D) ≤
      Real.log (finiteNormProduct Z.1 : ℝ) := by
  rw [log_finiteNormProduct_comparison D l m Z hz]
  exact mul_le_mul_of_nonneg_left (finite_surplus_of_six_shellMass D hq) (by positivity)

/-- Exact signed hull before comparison with the input in the designated reading. -/
theorem rhs_eq_full_gaussian (D : InitialThetaData.{0}) :
    D.rhsData.rhs = archimedeanShellVolume D.ℓ +
      ((D.ℓ:ℝ)+5)/4 * (∑ p ∈ shellPrimes D, primeShellMass D p) + WallEquiv.gap D -
      ((D.ℓ:ℝ)+1)*D.qPilot.logQ/24 := by
  have he := WallEquiv.gap_eq_rhs_add D
  have hc := gaussianCost_eq D
  have hoff : D.qPilot.absLogQ = (12/(D.ℓ:ℝ))*D.qPilot.logQ/24 := by
    unfold QPilotData.absLogQ
    field_simp
    ring
  rw [hullVolume_eq_primeShellMass] at he
  unfold archimedeanShellVolume
  change WallEquiv.gap D = D.rhsData.rhs + _ - _ at he
  linarith only [he,hc,hoff]

/-- Covering the full Gaussian degree at the finite places puts the signed
designated hull on the positive side, with the archimedean contribution to spare. -/
theorem archShell_le_rhs_of_full_gaussian (D : InitialThetaData.{0})
    (h : ((D.ℓ:ℝ)+1)*D.qPilot.logQ/24 ≤ ((D.ℓ:ℝ)+5)/4 * ∑ p ∈ shellPrimes D, primeShellMass D p) :
    archimedeanShellVolume D.ℓ ≤ D.rhsData.rhs := by
  rw [rhs_eq_full_gaussian]
  linarith only [h,WallEquiv.gap_nonneg D]

/-- The ordinary six-times-conductor criterion already puts the designated
hull strictly above zero on every genuine datum satisfying it. -/
theorem archShell_le_rhs_of_tateConductor (D : InitialThetaData.{0})
    (hq : D.qPilot.logQ ≤ 6*D.logConductorDeg) : archimedeanShellVolume D.ℓ ≤ D.rhsData.rhs := by
  apply archShell_le_rhs_of_full_gaussian
  have hℓ : (5:ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hl : 0 < (D.ℓ:ℝ) := by linarith
  have hcoef : ((D.ℓ:ℝ)+1)/4 ≤ ((D.ℓ:ℝ)+5)/4*(1-(D.ℓ:ℝ)⁻¹) := by
    field_simp [hl]; linarith
  linarith only [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ((D.ℓ:ℝ)+1)/24),
    mul_le_mul_of_nonneg_right hcoef D.logConductorDeg_nonneg,
    mul_le_mul_of_nonneg_left (primeShellMass_ge_logConductorDeg D) (by positivity : 0 ≤ ((D.ℓ:ℝ)+5)/4)]

/-- A numerical certificate for the missing prime-product bound with rational
base one, and for exact q-pilot recovery in the unit-induced model. -/
theorem exactComparison_of_finite_gaussian (D : InitialThetaData.{0})
    (h : (((D.ℓ:ℝ)+1-12/D.ℓ)*D.qPilot.logQ)/24 ≤
      ((D.ℓ:ℝ)+5)/4 * ∑ p ∈ shellPrimes D, primeShellMass D p) :
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  have hg := WallEquiv.gap_nonneg D
  rw [gap_eq_processionOrbitGain] at hg
  have harch := archimedeanShellVolume_pos D.ℓ
  unfold archimedeanShellVolume at harch
  have hss : SSIneq D := by
    rw [SSIneq,gaussianCost_eq,hullVolume_eq_primeShellMass]
    linarith only [h,harch]
  let l := InitialThetaData.distinguished (nC D)
  obtain ⟨m,hm,Z,hZ,_⟩ := pilotDeficit_primeProduct D l
  refine ⟨⟨l,m,hm,Z,hZ,(primeProduct_le_iff_pilotDeficit D l hm Z hZ (by norm_num : 0 < (1:ℚ))).mpr ?_⟩,
    (simultaneousInputVolume_iff_ss D).mpr hss,WallEquiv.variant_of_ss D hss⟩
  rw [Rat.cast_one,one_div,Real.log_inv,pilotDeficit]
  have h2 : 0 ≤ ((D.ℓ:ℝ)+1)/8 * Real.log 2 := by positivity [Real.log_pos one_lt_two]
  linarith only [h,hg,h2]

theorem exactComparison_of_six_shellMass (D : InitialThetaData.{0})
    (hq : D.qPilot.logQ ≤ 6 * ∑ p ∈ shellPrimes D, primeShellMass D p) :
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  apply exactComparison_of_finite_gaussian
  have hfin := finite_surplus_of_six_shellMass D hq
  have hQ : 0 ≤ D.qPilot.logQ := by
    unfold QPilotData.logQ
    exact Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (D.qPilot.weight_pos _ v.2).le
      (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
  have hpos : 0 ≤ ((1:ℝ)/6 + 1/(2*(D.ℓ:ℝ))) * D.qPilot.logQ := mul_nonneg (by positivity) hQ
  unfold pilotDeficit archimedeanShellVolume at hfin
  linarith only [hfin,hpos]

/-- The contribution from the bad places grows with the auxiliary prime. -/
theorem exactComparison_of_badPlaceMass (D : InitialThetaData.{0})
    (h : D.qPilot.logQ ≤ 6 * ((Real.log D.ℓ-1) * badPlaceMass D)) :
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) :=
  exactComparison_of_six_shellMass D (h.trans
    (mul_le_mul_of_nonneg_left (log_aux_mul_badPlaceMass_le_shellMass D) (by norm_num)))

/-- At a fixed point every admissible auxiliary prime beyond this explicit
threshold gives the desired comparison, independently of the prime window. -/
theorem exactComparison_of_large_legendre_prime (x : Tripod.Pt) {ℓ : ℕ} {hp : ℓ.Prime}
    (A : AdmissibleLegendrePrime x hp)
    (h : 1 + (deg x.1 : ℝ) * tripodProviders.h x / 6 ≤ Real.log ℓ) :
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  have hd : Module.finrank ℚ D.Fmod ≤ deg x.1 := dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
  have hh : 0 ≤ P.h x := (P.localData x).height_nonneg
  have hq := thetaData_logQ_le_height P x hp A.seven A.sl2 A.nondiv A.bad A.core
  have hle := mul_le_mul_of_nonneg_right (show (Module.finrank ℚ D.Fmod : ℝ) ≤ deg x.1 by exact_mod_cast hd) hh
  have hM := log_aux_sub_one_le_finrank_mul_shellMass D
  change Real.log ℓ - 1 ≤ _ at hM
  apply exactComparison_of_six_shellMass D
  apply le_of_mul_le_mul_left (a := (Module.finrank ℚ D.Fmod : ℝ)) _ (LocalTheory.finrank_pos D.Fmod)
  change D.qPilot.logQ ≤ P.h x at hq
  change 1 + (deg x.1 : ℝ) * P.h x / 6 ≤ _ at h
  linarith only [mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (Module.finrank ℚ D.Fmod)),hle,h,hM]

/-- The existing ABC reduction needs further input only for points outside
the exact height range that also fail the bad-place mass test at every selection. -/
theorem abc_of_deficit_outside_height_and_mass_ranges
    (outside : ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        (∀ (ℓ : ℕ), Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ →
          logDiff x + logCond x + tripodProviders.h x / (6*ℓ) < htCan x) →
        ¬ SelectedLegendreComparison (fun X => X.qPilot.logQ ≤
            6 * ((Real.log X.ℓ - 1) * badPlaceMass X.data)) d x →
        SelectedLegendreComparison (fun X => pilotDeficit X.data ≤
          t * tripodProviders.h x * ((X.ℓ:ℝ)+9)) d x) : ABC := by
  apply abc_of_pilotDeficit_outside_exactRange
  intro K d t ht
  obtain ⟨H,hH⟩ := outside K d t ht
  refine ⟨max H 0,fun x hx hh hex => ?_⟩
  by_cases h : SelectedLegendreComparison (fun X => X.qPilot.logQ ≤
      6 * ((Real.log X.ℓ-1) * badPlaceMass X.data)) d x
  · obtain ⟨ℓ,s,hs⟩ := h
    refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
    let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    have hv : D.qPilot.lhs ≤ D.rhsData.rhs := (exactComparison_of_badPlaceMass D (hs h7 hsl hP2 hP5 hcore)).2.2
    change pilotDeficit D ≤ t * tripodProviders.h x * ((ℓ:ℝ)+9)
    rw [pilotDeficit_eq]
    have hh' : 0 ≤ tripodProviders.h x := ((le_max_right _ _).trans_lt hh).le
    exact (sub_nonpos.mpr hv).trans (by positivity)
  · exact hH x hx ((le_max_left _ _).trans_lt hh) hex h

end MochizukiABC
