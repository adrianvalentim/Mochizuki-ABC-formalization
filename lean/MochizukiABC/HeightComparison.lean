import MochizukiABC.DifferentShell
import MochizukiABC.PilotRecovery

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall

/-- If shell mass covers a nonnegative degree A to within a constant, an excess
E of the Tate degree above 6A contributes at most E/24 to the normalized deficit. -/
private theorem deficit_le_of_shell_comparison (D : InitialThetaData.{0}) {A C E : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hM : (1 - (D.ℓ : ℝ)⁻¹) * A ≤ (∑ p ∈ shellPrimes D, primeShellMass D p) + C)
    (hQ : D.qPilot.logQ ≤ 6*A + E) :
    pilotDeficit D ≤ (E/24 + C/4) * ((D.ℓ : ℝ) + 9) := by
  have h5 : (5 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hpos : (0 : ℝ) < D.ℓ := by linarith
  have hcoef : ((D.ℓ : ℝ) + 1) / 4 ≤ ((D.ℓ : ℝ) + 5) / 4 * (1-(D.ℓ : ℝ)⁻¹) := by
    field_simp [hpos]
    linarith
  have hm := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ (D.ℓ + 5)/4)
  have ha := mul_le_mul_of_nonneg_right hcoef hA
  have hq := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (D.ℓ + 1)/24)
  have hq0 : 0 ≤ D.qPilot.logQ := by
    have h := absLogQ_pos D
    unfold QPilotData.absLogQ at h
    exact ((div_pos_iff_of_pos_right (by positivity)).mp h).le
  have hs := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 12) hpos.le) hq0
  have hpi := mul_nonneg (by positivity : (0 : ℝ) ≤ (D.ℓ + 5)/4)
    (Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi))
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ (D.ℓ + 1)/8)
    (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))
  have hg := Iut.WallEquiv.gap_nonneg D
  rw [gap_eq_processionOrbitGain] at hg
  unfold pilotDeficit
  linarith only [hm, ha, hq, hs, hpi, h2, hg, hE, hC]

/-- The logarithm of an auxiliary prime in the selection window is sublinear in height. -/
theorem selectedPrime_log_sublinear {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (C : ℝ) :
    ∃ H : ℝ, ∀ h > H, ∀ l : ℝ, 0 < l → l ≤ 10*δ*Real.sqrt h*Real.log (2*δ*h) →
      C + Real.log (2*l) ≤ t*h := by
  obtain ⟨H, hH⟩ := Filter.eventually_atTop.mp (Real.isLittleO_log_id_atTop.def
    (show 0 < t/4 by positivity))
  let B := 40*δ^2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨max (max 1 H) (2*(C+Real.log B)/t), fun h hh l hl hwin => ?_⟩
  have h1 := ((le_max_left 1 H).trans (le_max_left _ _)).trans hh.le
  have hh0 : 0 < h := by linarith only [h1]
  have hr : Real.sqrt h ≤ h := by nlinarith [Real.sq_sqrt hh0.le, sq_nonneg (Real.sqrt h - 1)]
  have he := hH h (((le_max_right 1 H).trans (le_max_left _ _)).trans hh.le)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hh0.le, abs_of_nonneg (Real.log_nonneg h1)] at he
  have hc := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hh.le :
    2*(C+Real.log B)/t ≤ h)
  have hw : 2*l ≤ B*h^2 := by
    have hlog := Real.log_le_self (by positivity : 0 ≤ 2*δ*h)
    have hstep : 10*δ*Real.sqrt h*Real.log (2*δ*h) ≤ 10*δ*h*(2*δ*h) :=
      (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity))
    dsimp [B]
    linarith only [hwin,hstep]
  have hlog := Real.log_le_log (by positivity : 0 < 2*l) hw
  rw [Real.log_mul hB.ne' (pow_ne_zero _ hh0.ne'), Real.log_pow] at hlog
  push_cast at hlog
  linarith only [hlog, he, hc]

/-- The compact bounded-degree tripod height inequality supplies the required
sublinear deficit, including the contribution from the varying tripodal field. -/
theorem sublinearPilotDeficit_of_statementII (hV : tripodTheory.StatementII) : SublinearPilotDeficit := by
  intro K d t ht
  by_cases hd : 0 < d
  swap
  · exact ⟨0, fun x hx _ => (hd ((deg_pos x.1).trans_le hx.2)).elim⟩
  let η := min 1 (t / 4)
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηt : η ≤ t/4 := min_le_right _ _
  let P := tripodProviders
  obtain ⟨B₁, hheight⟩ := (legendreHeight P K).1
  obtain ⟨B₂, hVbound⟩ := statementII_iff'.mp hV d η hη K
  let B := B₁ + B₂
  let C := |smallPrimeAllowance d|
  have hδ : 0 < deltaBound d := by unfold deltaBound; positivity
  obtain ⟨H, hlog⟩ := selectedPrime_log_sublinear hδ hη (|B|+C)
  obtain ⟨H', hpSel⟩ := exists_selectedPrime_eventually K d
  refine ⟨max (max H H') 1, fun x hx hhigh => ?_⟩
  let h := P.h x
  have hH : H < h := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hhigh
  have hH' : H' < h := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hhigh
  have hh : 0 ≤ h := zero_le_one.trans ((le_max_right _ _).trans hhigh.le)
  obtain ⟨ℓ, s⟩ := hpSel x hx hH'
  refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  let A := logDifferentDeg (↥D.tripodalField) + D.logConductorDeg
  have hA : 0 ≤ A := add_nonneg (logDifferentDeg_nonneg _) D.logConductorDeg_nonneg
  have hdeg : Module.finrank ℚ (↥D.tripodalField) ≤ d :=
    (finrank_tpd P x).le.trans hx.2
  have hmass := (differentAndConductor_le_shellMass D hdeg).trans (add_le_add_right (le_abs_self (smallPrimeAllowance d)) _)
  have hQ : D.qPilot.logQ ≤ h := thetaData_logQ_le_height P x s.prime h7 hsl hP2 hP5 hcore
  have hdiff : logDiff x = logDifferentDeg (↥D.tripodalField) :=
    logDiff_eq x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
  have hcond : logCond x ≤ D.logConductorDeg + Real.log (2 * (ℓ : ℝ)) := logCondLe P x ℓ s.prime h7
  have hhCan : (1/6 : ℝ) * h ≤ htCan x + B₁ := hheight x hx.1
  have hv := hVbound x hx.1 hx.2
  have hdisc : logDiff x + logCond x ≤ A + Real.log (2 * (ℓ : ℝ)) := by
    dsimp only [A]; linarith only [hdiff,hcond]
  have hVB := hv.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hdisc (by linarith only [hη])) B₂)
  have hl0 : 0 < (ℓ : ℝ) := by exact_mod_cast s.prime.pos
  have h7' : (7 : ℝ) ≤ ℓ := by exact_mod_cast h7
  have hlg : 0 ≤ Real.log (2 * (ℓ : ℝ)) := Real.log_nonneg (by linarith only [h7'])
  have hsmall := hlog h hH ℓ hl0 s.upper
  have hb : B₁ + B₂ ≤ |B| := le_abs_self B
  have hab := abs_nonneg B
  have hC : 0 ≤ C := abs_nonneg _
  have hc : C ≤ η*h := by linarith only [hsmall,hab,hlg]
  have hηlg := mul_le_mul_of_nonneg_right hη1 hlg
  have herr : D.qPilot.logQ ≤ 6*A + 24*(η*h) := by
    by_cases ha : h ≤ 6*A
    · linarith only [hQ, ha, mul_nonneg hη.le hh]
    · have hηa := mul_le_mul_of_nonneg_left (le_of_not_ge ha) hη.le
      linarith only [hQ, hηa, hhCan, hVB, hsmall, hb, hηlg, hC, hab, hlg, mul_nonneg hη.le hh]
  have hdef := deficit_le_of_shell_comparison D hA hC (by positivity : 0 ≤ 24*(η*h)) hmass herr
  apply hdef.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hc, mul_le_mul_of_nonneg_right hηt hh, mul_nonneg ht.le hh]

/-- The exact logical strength of the sublinear, single-prime comparison on the
Legendre family is the compact bounded-degree height inequality on the tripod. -/
theorem sublinearPilotDeficit_iff_statementII : SublinearPilotDeficit ↔ tripodTheory.StatementII := by
  exact ⟨statementII_of_sublinear_selectedPilotDeficit, sublinearPilotDeficit_of_statementII⟩

/-- The geometric version asks for a genuine adelic region in the selected
image hull whose log-volume approximates the input to the stated tolerance. -/
def SublinearHullRecovery : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      SelectedLegendreComparison (fun X => ∃ U : Region X.data,
        IsAdelic X.data U ∧ InHullOfImage X.data U ∧
        |X.data.qPilot.lhs - logVol X.data U| ≤
          t * tripodProviders.h x * ((X.ℓ : ℝ) + 9)) d x

/-- Uniform q-pilot recovery within the selected designated hulls is equivalent
to the compact bounded-degree height inequality. Both implications use the
actual log-volumes of adelic regions on the same initial data. -/
theorem sublinearHullRecovery_iff_statementII : SublinearHullRecovery ↔ tripodTheory.StatementII := by
  rw [← sublinearPilotDeficit_iff_statementII]
  constructor
  · intro recover K d t ht
    obtain ⟨H, hH⟩ := recover K d t ht
    refine ⟨H, fun x hx hhigh => ?_⟩
    obtain ⟨ℓ, s, hs⟩ := hH x hx hhigh
    refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
    obtain ⟨U, ha, hi, herr⟩ := hs h7 hsl hP2 hP5 hcore
    let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    have hb := (pilotRecoveryError_iff D _).mp ⟨U, ha, hi, rfl⟩
    exact (le_max_right _ _).trans (hb.trans herr)
  · intro bound K d t ht
    obtain ⟨H, hH⟩ := bound K d t ht
    refine ⟨max H 0, fun x hx hhigh => ?_⟩
    obtain ⟨ℓ, s, hs⟩ := hH x hx ((le_max_left _ _).trans_lt hhigh)
    refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
    let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    let e := t * tripodProviders.h x * ((ℓ : ℝ) + 9)
    have hh := ((le_max_right H 0).trans_lt hhigh).le
    have he : 0 ≤ e := mul_nonneg (mul_nonneg ht.le hh) (by positivity)
    obtain ⟨U, ha, hi, hu⟩ := (pilotRecoveryError_iff D e).mpr (max_le he (hs h7 hsl hP2 hP5 hcore))
    exact ⟨U, ha, hi, hu.le⟩

end MochizukiABC
