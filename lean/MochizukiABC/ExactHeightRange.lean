import MochizukiABC.HeightComparison
import MochizukiABC.CanonicalFamily

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall

/-- Throughout the prime window, `h/ℓ` absorbs both a fixed constant and the
logarithmic cost of omitting the places above `2ℓ`. -/
private theorem selected_log_le_height_div {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ H : ℝ, ∀ h > H, ∀ l : ℝ, 0 < l → l ≤ 10*δ*Real.sqrt h*Real.log (2*δ*h) →
      C + 6*Real.log (2*l) ≤ h/l := by
  obtain ⟨H, hH⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : 0 < (1 / 2 : ℝ))).def
      (by positivity : 0 < 1 / (260*δ)))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (max (max 1 C) (max (Real.log (2*δ)) (Real.log 2))))
  refine ⟨max 1 (max H L), fun h hh l hl hw => ?_⟩
  have hpos : 0 < h := zero_lt_one.trans_le ((le_max_left _ _).trans hh.le)
  have hlog := hL _ (((le_max_right _ _).trans (le_max_right _ _)).trans hh.le)
  have h1 : 1 ≤ Real.log h := ((le_max_left _ _).trans (le_max_left _ _)).trans hlog
  have hC : C ≤ Real.log h := ((le_max_right _ _).trans (le_max_left _ _)).trans hlog
  have hδ' : Real.log (2*δ) ≤ Real.log h := ((le_max_left _ _).trans (le_max_right _ _)).trans hlog
  have h2 : Real.log 2 ≤ Real.log h := ((le_max_right _ _).trans (le_max_right _ _)).trans hlog
  have hb := hH h (((le_max_left _ _).trans (le_max_right _ _)).trans hh.le)
  rw [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div_mul_eq_div] at hb
  have hsq := (le_div_iff₀ (by positivity : 0 < 260*δ)).mp hb
  have hwin : l ≤ 20*δ*Real.sqrt h*Real.log h := by
    rw [Real.log_mul (by positivity) hpos.ne'] at hw
    linarith only [hw, mul_le_mul_of_nonneg_left hδ' (by positivity : 0 ≤ 10*δ*Real.sqrt h)]
  have hlog0 := zero_le_one.trans h1
  have hwin' : l ≤ h := by
    have hlin : 20*δ*Real.log h ≤ Real.sqrt h := by
      have hpow := mul_le_mul_of_nonneg_left h1 hlog0
      nlinarith only [hsq, mul_le_mul_of_nonneg_left hpow hδ.le, mul_nonneg hδ.le hlog0]
    linarith only [hwin, mul_le_mul_of_nonneg_right hlin (Real.sqrt_nonneg h), Real.mul_self_sqrt hpos.le]
  have hcost : C + 6*Real.log (2*l) ≤ 13*Real.log h := by
    rw [Real.log_mul (by norm_num) hl.ne']
    linarith only [hC,h2,Real.log_le_log hl hwin']
  apply (le_div_iff₀ hl).mpr
  calc (C + 6*Real.log (2*l))*l ≤ (13*Real.log h)*(20*δ*Real.sqrt h*Real.log h) :=
          (mul_le_mul_of_nonneg_right hcost hl.le).trans
            (mul_le_mul_of_nonneg_left hwin (by positivity))
       _ ≤ h := by linarith only [mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg h), Real.mul_self_sqrt hpos.le]

/-- The archimedean contribution to the procession-averaged hull log-volume. -/
noncomputable def archimedeanShellVolume (ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) + 5) / 4 * Real.log Real.pi + ((ℓ : ℝ) + 1) / 8 * Real.log 2

theorem archimedeanShellVolume_pos (ℓ : ℕ) : 0 < archimedeanShellVolume ℓ := by
  unfold archimedeanShellVolume
  have hpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  positivity [Real.log_pos one_lt_two]

/-- The finite shell budget absorbs the entire Gaussian cost even after a loss
of `3h/ℓ`, leaving the full archimedean hull volume available. -/
private theorem gaussian_surplus_of_shell_margin (D : InitialThetaData.{0}) {h : ℝ} (hh : 0 ≤ h)
    (hq : D.qPilot.logQ ≤ h)
    (hm : h - 3 * h / D.ℓ ≤ 6 * ∑ p ∈ shellPrimes D, primeShellMass D p) :
    (sFactor (nC D) - 1) * D.qPilot.absLogQ + archimedeanShellVolume D.ℓ ≤
      logVol D (hullOf D (vcI D)) := by
  have hl : (5 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hl0 := D.ℓ_pos
  have h12 : 12 / (D.ℓ : ℝ) ≤ 3 := (div_le_iff₀ hl0).mpr (by linarith only [hl])
  have hc : 0 ≤ (D.ℓ : ℝ) + 1 - 12 / D.ℓ := by linarith only [h12,hl]
  have hc' : (D.ℓ : ℝ) + 1 - 12/D.ℓ ≤ (D.ℓ+5)*(1-3/(D.ℓ:ℝ)) := by
    field_simp [hl0.ne']; linarith only [hl]
  have hbudget : ((D.ℓ:ℝ)+1-12/D.ℓ)*D.qPilot.logQ ≤
      ((D.ℓ:ℝ)+5)*(6*∑ p ∈ shellPrimes D, primeShellMass D p) := by
    calc _ ≤ ((D.ℓ:ℝ)+1-12/D.ℓ)*h := mul_le_mul_of_nonneg_left hq hc
         _ ≤ ((D.ℓ:ℝ)+5)*(1-3/(D.ℓ:ℝ))*h := mul_le_mul_of_nonneg_right hc' hh
         _ = ((D.ℓ:ℝ)+5)*(h-3*h/D.ℓ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  rw [gaussianCost_eq, hullVolume_eq_primeShellMass, archimedeanShellVolume]
  linarith only [hbudget]

/-- At every selected prime in the exact-recovery range the q-pilot comparison
retains the full archimedean shell volume and the designated-label orbit gain. -/
theorem pilotSurplus_of_height_excess_le (K : CompactlyBounded) (d : ℕ) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ),
      htCan x ≤ logDiff x + logCond x + tripodProviders.h x / (6*ℓ) →
      ∃ a : AdmissibleLegendrePrime x s.prime,
        let D := thetaDataOf tripodProviders x s.prime a.seven a.sl2 a.nondiv a.bad a.core
        SimultaneousInputVolume D ∧
        D.qPilot.lhs + archimedeanShellVolume ℓ + processionOrbitGain D ≤ D.rhsData.rhs := by
  by_cases hd : 0 < d
  swap
  · exact ⟨0, fun x hx _ => (hd ((deg_pos x.1).trans_le hx.2)).elim⟩
  have hδ : 0 < deltaBound d := by unfold deltaBound; positivity
  let P := tripodProviders
  obtain ⟨B,hB⟩ := (legendreHeight P K).1
  obtain ⟨H,hH⟩ := selected_log_le_height_div hδ (6*(|B| + smallPrimeAllowance d))
  obtain ⟨L,hL⟩ := selectedPrimeAdmissible_eventually K d
  refine ⟨max 0 (max H L), fun x hx hh ℓ s hexcess => ?_⟩
  let a := hL x hx (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hh) ℓ s
  refine ⟨a,?_⟩
  let D := thetaDataOf P x s.prime a.seven a.sl2 a.nondiv a.bad a.core
  have hl0 : (0:ℝ) < ℓ := by exact_mod_cast s.prime.pos
  have hl1 : (1:ℝ) ≤ ℓ := by exact_mod_cast s.prime.one_le
  have hh0 : 0 ≤ P.h x := (le_max_left _ _).trans hh.le
  have hlog := hH _ (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hh) ℓ hl0 s.upper
  have he : (1/6:ℝ)*P.h x ≤ htCan x + B := hB x hx.1
  have hdif : logDiff x = logDifferentDeg (↥D.tripodalField) :=
    logDiff_eq x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
  have hcon : logCond x ≤ D.logConductorDeg + Real.log (2*(ℓ:ℝ)) := logCondLe P x ℓ s.prime a.seven
  let A := logDifferentDeg (↥D.tripodalField) + D.logConductorDeg
  let M := ∑ p ∈ shellPrimes D, primeShellMass D p
  have hm : (1-(ℓ:ℝ)⁻¹)*A ≤ M + smallPrimeAllowance d :=
    differentAndConductor_le_shellMass D ((finrank_tpd P x).le.trans hx.2)
  have hlog0 := Real.log_nonneg (by linarith only [hl1] : 1 ≤ 2*(ℓ:ℝ))
  have hA : P.h x - (ℓ:ℝ)⁻¹ * P.h x - 6*(|B|+Real.log (2*ℓ)) ≤ 6*A := by
    change htCan x ≤ _ + P.h x / (6*(ℓ:ℝ)) at hexcess
    dsimp only [A]
    rw [div_mul_eq_div_div, div_eq_mul_inv (P.h x / 6)] at hexcess
    linarith only [hexcess,he,hdif,hcon,le_abs_self B]
  have hinv : 0 ≤ (ℓ:ℝ)⁻¹ := inv_nonneg.mpr hl0.le
  have hsurplus : (sFactor (nC D) - 1) * D.qPilot.absLogQ + archimedeanShellVolume ℓ ≤
      logVol D (hullOf D (vcI D)) := by
    apply gaussian_surplus_of_shell_margin D hh0 (thetaData_logQ_le_height P x s.prime a.seven a.sl2 a.nondiv a.bad a.core)
    have hmul := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr (inv_le_one_of_one_le₀ hl1))
    change P.h x - 3 * P.h x / ℓ ≤ 6*M
    rw [div_eq_mul_inv] at hlog ⊢
    linarith only [hm, hmul, hlog, mul_nonneg hinv (mul_nonneg hinv hh0),
      mul_nonneg hinv (add_nonneg (abs_nonneg B) hlog0)]
  have hs : SSIneq D := (le_add_of_nonneg_right (archimedeanShellVolume_pos ℓ).le).trans hsurplus
  refine ⟨(simultaneousInputVolume_iff_ss D).mpr hs, ?_⟩
  rw [← gap_eq_processionOrbitGain, WallEquiv.gap_eq_rhs_add]
  change -D.qPilot.absLogQ + _ + (D.rhsData.rhs + _ - _) ≤ D.rhsData.rhs
  linarith only [hsurplus]

/-- On sufficiently high bounded-degree points, an excess of canonical height
over log-different plus log-conductor as large as `h/(6ℓ)` still permits exact
recovery in the unit-induced model at the selected prime. -/
theorem exactComparison_of_height_excess_le (K : CompactlyBounded) (d : ℕ) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ),
      htCan x ≤ logDiff x + logCond x + tripodProviders.h x / (6*ℓ) →
      ∃ a : AdmissibleLegendrePrime x s.prime,
        let D := thetaDataOf tripodProviders x s.prime a.seven a.sl2 a.nondiv a.bad a.core
        SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  obtain ⟨H, hH⟩ := pilotSurplus_of_height_excess_le K d
  refine ⟨H, fun x hx hh ℓ s he => ?_⟩
  obtain ⟨a,hs,_⟩ := hH x hx hh ℓ s he
  exact ⟨a,hs,WallEquiv.variant_of_ss _ ((simultaneousInputVolume_iff_ss _).mp hs)⟩

/-- It suffices to bound the pilot deficit on points whose canonical height
exceeds the exact-recovery range at every selected prime. -/
theorem abc_of_pilotDeficit_outside_exactRange
    (outside : ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        (∀ (ℓ : ℕ), Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ →
          logDiff x + logCond x + tripodProviders.h x / (6*ℓ) < htCan x) →
        SelectedLegendreComparison (fun X => pilotDeficit X.data ≤
          t * tripodProviders.h x * ((X.ℓ : ℝ) + 9)) d x) : ABC := by
  apply abc_of_sublinear_selectedPilotDeficit
  intro K d t ht
  obtain ⟨H, hH⟩ := outside K d t ht
  obtain ⟨L, hL⟩ := exactComparison_of_height_excess_le K d
  refine ⟨max 0 (max H L), fun x hx hh => ?_⟩
  by_cases hall : ∀ (ℓ : ℕ), Corollary22Inputs.PrimeSelection
      (tripodProviders.localData x) (deltaBound d) ℓ →
      logDiff x + logCond x + tripodProviders.h x / (6*ℓ) < htCan x
  · exact hH x hx (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hh) hall
  push Not at hall
  obtain ⟨ℓ, s, he⟩ := hall
  obtain ⟨a, _, hv⟩ := hL x hx (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hh) ℓ s he
  refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
  let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  have hvol : D.qPilot.lhs ≤ D.rhsData.rhs := hv
  have hheight : 0 ≤ tripodProviders.h x := (le_max_left _ _).trans hh.le
  change pilotDeficit D ≤ t * tripodProviders.h x * ((ℓ:ℝ)+9)
  rw [pilotDeficit_eq]
  exact (sub_nonpos.mpr hvol).trans (by positivity)

end MochizukiABC
