import MochizukiABC.ShellUpper

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall

/-- Gaussian cost minus the volume of the common container at the identified labels.
Its sign records whether the full Tate pilot can be recovered there. -/
noncomputable def identifiedShortfall (D : InitialThetaData.{0}) : ℝ :=
  (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D))

/-- The designated-label model can enlarge the identified hull by precisely the
log-volume gain of the independent integral changes of basis. -/
theorem identifiedShortfall_eq_pilotDeficit_add_gain (D : InitialThetaData.{0}) :
    identifiedShortfall D = pilotDeficit D + processionOrbitGain D := by
  rw [identifiedShortfall, gaussianCost_eq, hullVolume_eq_primeShellMass, pilotDeficit]
  ring

/-- Normalizing by ℓ+5 gives coefficient six on the finite shell mass exactly.
The residual terms are an archimedean constant and a correction to the Tate coefficient. -/
theorem normalized_identifiedShortfall_eq (D : InitialThetaData.{0}) :
    24 * identifiedShortfall D / ((D.ℓ : ℝ) + 5) =
      D.qPilot.logQ - 6 * (∑ p ∈ shellPrimes D, primeShellMass D p) -
        (4 + 12 / (D.ℓ : ℝ)) * D.qPilot.logQ / ((D.ℓ : ℝ) + 5) -
        6 * Real.log Real.pi - 3 * ((D.ℓ : ℝ) + 1) * Real.log 2 / ((D.ℓ : ℝ) + 5) := by
  rw [identifiedShortfall, gaussianCost_eq, hullVolume_eq_primeShellMass]
  field_simp [show (D.ℓ : ℝ) + 5 ≠ 0 by positivity]
  ring

/-- At each selected prime, the normalized, signed shortfall differs from the Legendre
height minus six times the tripodal different and conductor by a uniform o(h). -/
theorem identifiedShortfall_sublinear_tripod (K : CompactlyBounded) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      |24 * identifiedShortfall D / ((ℓ : ℝ) + 5) -
        (tripodProviders.h x - 6 * (logDiff x + logCond x))| ≤ t * tripodProviders.h x := by
  let P := tripodProviders
  let C := 6 * Real.log Real.pi + 3 * Real.log 2
  obtain ⟨H₁, h₁⟩ := shellMass_sublinear_tripod d (t := t/24) (by positivity)
  obtain ⟨H₂, h₂⟩ := selectedHeightOther_sublinear K d (t/4) (by positivity)
  refine ⟨max (max H₁ H₂) (max ((24/t)^2) (4*C/t)), fun x hx hh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  let h := P.h x
  let M := ∑ p ∈ shellPrimes D, primeShellMass D p
  let A := logDiff x + logCond x
  have hmass : |M - A| ≤ t/24 * h :=
    h₁ x hx.2 (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hh) ℓ s h7 hsl hP2 hP5 hcore
  have hQ : D.qPilot.logQ ≤ h := thetaData_logQ_le_height P x s.prime h7 hsl hP2 hP5 hcore
  have hQ' : h ≤ D.qPilot.logQ + t/4 * h := by
    have heq := (P.curve x).logQ_eq (P.arith x) (P.tate x) s.prime h7
      (P.modRep x ℓ s.prime) hsl hP2 hP5 hcore
    change D.qPilot.logQ = (P.localData x).heightOther 2 ℓ at heq
    rw [heq]
    exact h₂ x hx (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hh) ℓ s
  have hsq : (24/t)^2 ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hh.le
  have hh₀ : 0 ≤ h := (sq_nonneg _).trans hsq
  have hwin : 24/t ≤ ℓ := (le_abs_self _).trans ((Real.abs_le_sqrt hsq).trans s.lower)
  have hC := (div_le_iff₀ ht).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hh.le :
    4*C/t ≤ h)
  have h7' : (7:ℝ) ≤ ℓ := by exact_mod_cast h7
  have hl : (0:ℝ) < ℓ := by exact_mod_cast s.prime.pos
  have hl5 : 0 < (ℓ:ℝ)+5 := by positivity
  have hQ₀ : 0 ≤ D.qPilot.logQ := by
    have hpos := absLogQ_pos D
    unfold QPilotData.absLogQ at hpos
    exact ((div_pos_iff_of_pos_right (by positivity)).mp hpos).le
  have hcoef : 4 + 12/(ℓ:ℝ) ≤ 6 := by
    have := (div_le_iff₀ hl).mpr (by linarith only [h7'] : (12:ℝ) ≤ 2*ℓ)
    linarith only [this]
  have hcor : (4 + 12/(ℓ:ℝ)) * D.qPilot.logQ / ((ℓ:ℝ)+5) ≤ t/4*h := by
    apply (div_le_iff₀ hl5).mpr
    have hbudget := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hwin) hh₀
    linarith only [mul_le_mul_of_nonneg_right hcoef hQ₀,
      mul_le_mul_of_nonneg_left hQ (by norm_num : 0 ≤ (6:ℝ)), hbudget, mul_nonneg ht.le hh₀]
  have htwo : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have harch : 3 * ((ℓ:ℝ)+1) * Real.log 2 / ((ℓ:ℝ)+5) ≤ 3 * Real.log 2 := by
    apply (div_le_iff₀ hl5).mpr
    linarith only [htwo]
  have heq := normalized_identifiedShortfall_eq D
  change 24 * identifiedShortfall D / ((ℓ:ℝ)+5) = D.qPilot.logQ - 6*M -
    (4 + 12/(ℓ:ℝ)) * D.qPilot.logQ / ((ℓ:ℝ)+5) - 6*Real.log Real.pi -
    3*((ℓ:ℝ)+1)*Real.log 2/((ℓ:ℝ)+5) at heq
  change |24 * identifiedShortfall D / ((ℓ:ℝ)+5) - (h-6*A)| ≤ t*h
  rw [heq]
  dsimp only [C] at hC
  have hpi := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp hmass).2, hQ', hcor, harch, hC]
  · linarith only [(abs_le.mp hmass).1, hQ, mul_nonneg ht.le hh₀, hpi,
      show 0 ≤ (4 + 12/(ℓ:ℝ)) * D.qPilot.logQ / ((ℓ:ℝ)+5) by positivity,
      show 0 ≤ 3*((ℓ:ℝ)+1)*Real.log 2/((ℓ:ℝ)+5) by positivity]

/-- In canonical height units, the signed shortfall tends to the height excess over
the different and conductor with relative error tending to zero on each compact set
of bounded degree. The estimate holds simultaneously for every selected prime. -/
theorem identifiedShortfall_sublinear_canonical (K : CompactlyBounded) (d : ℕ)
    {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      |4 * identifiedShortfall D / ((ℓ : ℝ) + 5) -
        (htCan x - (logDiff x + logCond x))| ≤ t * tripodProviders.h x := by
  let P := tripodProviders
  obtain ⟨B₁, h₁⟩ := (legendreHeight P K).1
  obtain ⟨B₂, h₂⟩ := (legendreHeight P K).2
  obtain ⟨H, hH⟩ := identifiedShortfall_sublinear_tripod K d (t := 3*t) (by positivity)
  refine ⟨max H (2 * max B₁ B₂ / t), fun x hx hh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  let h := P.h x
  let A := logDiff x + logCond x
  have hb := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hh.le : 2 * max B₁ B₂ / t ≤ h)
  have hcan₁ : (1/6 : ℝ) * h ≤ htCan x + B₁ := h₁ x hx.1
  have hcan₂ : htCan x ≤ (1/6 : ℝ) * h + B₂ := h₂ x hx.1
  have hv : |24 * identifiedShortfall D / ((ℓ:ℝ)+5) - (h-6*A)| ≤ 3*t*h :=
    hH x hx ((le_max_left _ _).trans_lt hh) ℓ s h7 hsl hP2 hP5 hcore
  change |4 * identifiedShortfall D / ((ℓ:ℝ)+5) - (htCan x - A)| ≤ t*h
  rw [mul_div_assoc] at hv ⊢
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hv).1, hcan₂, hb, le_max_right B₁ B₂],
    by linarith only [(abs_le.mp hv).2, hcan₁, hb, le_max_left B₁ B₂]⟩

/-- The independent changes of basis at the designated labels preserve the leading
signed, normalized deficit in canonical height units at every selected prime. -/
theorem pilotDeficit_sublinear_canonical (K : CompactlyBounded) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      |4 * pilotDeficit D / ((ℓ : ℝ) + 5) -
        (htCan x - (logDiff x + logCond x))| ≤ t * tripodProviders.h x := by
  obtain ⟨H, hH⟩ := identifiedShortfall_sublinear_canonical K d (half_pos ht)
  obtain ⟨L, hL⟩ := processionOrbitGain_sublinear_selected d (t := t/16) (by positivity)
  refine ⟨max (max H L) 0, fun x hx hh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  let h := tripodProviders.h x
  let Y := htCan x - (logDiff x + logCond x)
  have hh₀ : 0 ≤ h := (le_max_right _ _).trans hh.le
  have hv : |4 * identifiedShortfall D / ((ℓ:ℝ)+5) - Y| ≤ t/2 * h :=
    hH x hx (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hh) ℓ s h7 hsl hP2 hP5 hcore
  have hg : processionOrbitGain D ≤ t/16 * h * ((ℓ:ℝ)+9) :=
    hL x hx.2 (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hh) ℓ s h7 hsl hP2 hP5 hcore
  have hg₀ := Iut.WallEquiv.gap_nonneg D
  rw [gap_eq_processionOrbitGain] at hg₀
  have hgain : 4 * processionOrbitGain D / ((ℓ:ℝ)+5) ≤ t/2 * h := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hratio : (ℓ:ℝ)+9 ≤ 2*((ℓ:ℝ)+5) := by linarith only [Nat.cast_nonneg (α := ℝ) ℓ]
    linarith only [hg, mul_le_mul_of_nonneg_left hratio (show 0 ≤ t/16*h by positivity)]
  have hgain₀ : 0 ≤ 4 * processionOrbitGain D / ((ℓ:ℝ)+5) := by positivity
  rw [identifiedShortfall_eq_pilotDeficit_add_gain, mul_add, add_div] at hv
  change |4 * pilotDeficit D / ((ℓ:ℝ)+5) - Y| ≤ t*h
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hv).1, hgain],
    by linarith only [(abs_le.mp hv).2, hgain₀, mul_nonneg ht.le hh₀]⟩

end MochizukiABC
