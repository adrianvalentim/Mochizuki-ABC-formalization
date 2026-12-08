import MochizukiABC.OrbitAsymptotic

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall

/-- At each sufficiently high point there is a selected prime for which six times
the total finite shell mass covers the Tate log-degree up to a sublinear error. -/
def SublinearTateShellComparison : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      SelectedLegendreComparison (fun X => X.qPilot.logQ ≤
        6 * (∑ p ∈ shellPrimes X.data, primeShellMass X.data p) + t * tripodProviders.h x) d x

private theorem logQ_nonneg (D : InitialThetaData.{0}) : 0 ≤ D.qPilot.logQ := by
  unfold QPilotData.logQ
  exact Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (D.qPilot.weight_pos _ w.2).le
    (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)

private theorem identified_of_tateShell (D : InitialThetaData.{0}) {e : ℝ} (he : 0 ≤ e)
    (hQ : D.qPilot.logQ ≤ 6 * (∑ p ∈ shellPrimes D, primeShellMass D p) + e) :
    (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D)) ≤
      e * ((D.ℓ : ℝ) + 9) := by
  rw [gaussianCost_eq, hullVolume_eq_primeShellMass]
  have hl := D.ℓ_pos
  have hp := Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi)
  have h2 := Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ))
  have hbudget := mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ (D.ℓ : ℝ) + 5)
  have hshift := mul_nonneg (by positivity : 0 ≤ 4 + 12 / (D.ℓ : ℝ)) (logQ_nonneg D)
  linarith only [hbudget,hshift,he, mul_nonneg hl.le he,
    mul_nonneg (by positivity : 0 ≤ (D.ℓ:ℝ) + 5) hp,
    mul_nonneg (by positivity : 0 ≤ (D.ℓ:ℝ) + 1) h2]

private theorem tateShell_of_identified (D : InitialThetaData.{0}) {h t : ℝ}
    (ht : 0 < t) (hh : 0 ≤ h) (hq : D.qPilot.logQ ≤ h) (h7 : 7 ≤ D.ℓ)
    (hwin : 18/t ≤ D.ℓ) (harch : 6 * Real.log Real.pi + 3 * Real.log 2 ≤ t/3 * h)
    (hi : (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D)) ≤
      t/144 * h * ((D.ℓ : ℝ) + 9)) :
    D.qPilot.logQ ≤ 6 * (∑ p ∈ shellPrimes D, primeShellMass D p) + t*h := by
  rw [gaussianCost_eq, hullVolume_eq_primeShellMass] at hi
  have h7' : (7 : ℝ) ≤ D.ℓ := by exact_mod_cast h7
  have hl := D.ℓ_pos
  have hl5 : (0 : ℝ) < D.ℓ + 5 := by positivity
  have hδ : 12 / (D.ℓ : ℝ) ≤ 2 := (div_le_iff₀ hl).mpr (by linarith only [h7'])
  have hshift : (4 + 12 / (D.ℓ : ℝ)) * D.qPilot.logQ ≤ 6 * h :=
    (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (logQ_nonneg D)).trans
      (mul_le_mul_of_nonneg_left hq (by norm_num))
  have hscale : 6 * h ≤ t/3*h*((D.ℓ : ℝ)+5) := by
    have hx := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hwin) hh
    linarith only [hx, mul_nonneg ht.le hh]
  have hbudget := mul_le_mul_of_nonneg_left
    (show (D.ℓ:ℝ) + 9 ≤ 2*((D.ℓ:ℝ)+5) by linarith only [hl])
    (show 0 ≤ t/144*h by positivity)
  apply le_of_mul_le_mul_left (a := (D.ℓ:ℝ)+5) _ hl5
  linarith only [hi, hshift, hscale, hbudget, mul_le_mul_of_nonneg_right harch hl5.le,
    Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ))]

/-- The unscaled finite-prime coefficient-six comparison has exactly the logical
strength of the sublinear designated-label pilot comparison. -/
theorem sublinearTateShellComparison_iff_sublinearPilotDeficit :
    SublinearTateShellComparison ↔ SublinearPilotDeficit := by
  rw [← sublinearIdentifiedDeficit_iff_sublinearPilotDeficit]
  constructor
  · intro h K d t ht
    obtain ⟨H, hH⟩ := h K d t ht
    refine ⟨max H 0, fun x hx hhigh => ?_⟩
    obtain ⟨ℓ, s, hs⟩ := hH x hx ((le_max_left _ _).trans_lt hhigh)
    refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
    exact identified_of_tateShell (thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore)
      (mul_nonneg ht.le ((le_max_right _ _).trans hhigh.le)) (hs h7 hsl hP2 hP5 hcore)
  · intro h K d t ht
    obtain ⟨H, hH⟩ := h K d (t/144) (by positivity)
    let C := 6 * Real.log Real.pi + 3 * Real.log 2
    refine ⟨max H (max ((18/t)^2) (3*C/t)), fun x hx hhigh => ?_⟩
    obtain ⟨ℓ, s, hs⟩ := hH x hx ((le_max_left _ _).trans_lt hhigh)
    refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
    let P := tripodProviders
    let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
    have hsq : (18/t)^2 ≤ P.h x := ((le_max_left _ _).trans (le_max_right _ _)).trans hhigh.le
    have hC := (div_le_iff₀ ht).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hhigh.le :
      3*C/t ≤ P.h x)
    have hQ := thetaData_logQ_le_height P x s.prime h7 hsl hP2 hP5 hcore
    apply tateShell_of_identified D ht ((sq_nonneg _).trans hsq) hQ h7
    · exact (le_abs_self _).trans ((Real.abs_le_sqrt hsq).trans s.lower)
    · change C ≤ t/3 * P.h x
      linarith only [hC]
    · exact hs h7 hsl hP2 hP5 hcore

end MochizukiABC
