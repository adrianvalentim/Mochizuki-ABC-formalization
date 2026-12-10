import MochizukiABC.PilotDeficit

namespace MochizukiABC

open Iut Iut.Tripod Iut.LocalTheory NumberField
open scoped Classical

/-- The finite bad-prime support costs at least one residue-degree unit of the
Tate divisor at each rational prime, even if several bad places lie above it. -/
theorem sum_badChars_log_le (D : InitialThetaData.{0}) :
    ∑ p ∈ D.badChars.subtype Nat.Prime, Real.log p ≤
      (Module.finrank ℚ D.F : ℝ) * D.qPilot.logQ := by
  have hn := LocalTheory.finrank_pos D.F
  calc
    _ = ∑ p ∈ D.badChars, Real.log p := Finset.sum_subtype_of_mem _ D.badChars_prime
    _ ≤ ∑ w ∈ D.qPilot.badFinset, Real.log (residueChar w) :=
      Finset.sum_image_le_of_nonneg fun p _ => Real.log_natCast_nonneg p
    _ = ∑ w ∈ D.qPilot.badFinset.attach, Real.log (residueChar w.val) :=
      (Finset.sum_attach _ _).symm
    _ ≤ _ := by
      rw [QPilotData.logQ, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w _
      have hf : (1 : ℝ) ≤ inertDeg D.F w.val := by exact_mod_cast inertDeg_pos' w.val
      have hq : (1 : ℝ) ≤ D.qOrder w.val (D.qPilot.mem_bad w.property) := by
        exact_mod_cast D.qOrder_pos w.val _
      change _ ≤ (Module.finrank ℚ D.F : ℝ) * (((inertDeg D.F w.val : ℝ) / Module.finrank ℚ D.F) * _ * _)
      field_simp [hn.ne']
      nlinarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hf hq)
        (Real.log_natCast_nonneg (residueChar w.val))]

/-- Uniform logarithmic bound for the rounding width of one local log-shell. -/
theorem localShellWidth_mul_log_le (D : InitialThetaData.{0}) {N : ℕ}
    (hN : Module.finrank ℚ D.F ≤ N) (p : Nat.Primes) (w : FinitePlace D.Kt) :
    (1 + (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))) * Real.log p ≤
      Real.log p * (7 + 2 * Real.log N + 8 * Real.log D.ℓ) := by
  have hNpos : 0 < N := Module.finrank_pos.trans_le hN
  have hLpos := D.ℓ_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hK : Module.finrank ℚ D.Kt ≤ N * D.ℓ^4 := by
    rw [← Module.finrank_mul_finrank ℚ D.F D.Kt]
    exact Nat.mul_le_mul hN ((finrank_torsionField_le D.prime).trans (card_GL_two_le _))
  have he0 : (0 : ℝ) < ramIdx D.Kt w := by exact_mod_cast ramIdx_pos' w
  have he : Real.log (ramIdx D.Kt w) ≤ Real.log N + 4 * Real.log D.ℓ := by
    have h := Real.log_le_log he0 (show (ramIdx D.Kt w : ℝ) ≤ N * (D.ℓ : ℝ)^4 by
      exact_mod_cast (ramIdx_le_finrank w).trans hK)
    rw [Real.log_mul hNr.ne' (pow_ne_zero _ hLpos.ne'), Real.log_pow] at h
    exact h
  have hp : (1/2 : ℝ) ≤ Real.log p := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ p by exact_mod_cast p.2.two_le)
    linarith [Real.log_two_gt_d9]
  have hh := mul_le_mul_of_nonneg_right hp
    (by positivity [Real.log_natCast_nonneg] : 0 ≤ 6 + 2*Real.log N + 8*Real.log D.ℓ)
  linarith only [hh, he, logLatticeA_add_B_le p.2.two_le (ramIdx_pos' w)]

/-- A degree-uniform estimate for the gain from independent integral changes of
basis. The dependence on the auxiliary prime is logarithmic. -/
theorem orbitGainBound_le_logarithmic (D : InitialThetaData.{0}) {N : ℕ}
    (hN : Module.finrank ℚ D.F ≤ N) :
    orbitGainBound D ≤ (N : ℝ) * D.qPilot.logQ * (7 + 2 * Real.log N + 8 * Real.log D.ℓ) := by
  let C := 7 + 2 * Real.log N + 8 * Real.log D.ℓ
  have hC : 0 ≤ C := by dsimp [C]; positivity [Real.log_natCast_nonneg]
  calc
    _ ≤ ∑ p ∈ D.badChars.subtype Nat.Prime, Real.log p * C := by
      refine Finset.sum_le_sum fun p _ => ?_
      calc _ ≤ ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v * (Real.log p * C) := by
                  exact Finset.sum_le_sum fun v _ =>
                    mul_le_mul_of_nonneg_left (localShellWidth_mul_log_le D hN p _) (weight_pos D.Fmod _ v).le
           _ = _ := by rw [← Finset.sum_mul, weight_sum_one, one_mul]
    _ ≤ (Module.finrank ℚ D.F : ℝ) * D.qPilot.logQ * C := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_badChars_log_le D) hC
    _ ≤ _ := by
      have hQ : 0 ≤ D.qPilot.logQ := by
        unfold QPilotData.logQ
        exact Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (D.qPilot.weight_pos _ w.2).le
          (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hQ) hC

theorem processionOrbitGain_le_logarithmic (D : InitialThetaData.{0}) {N : ℕ}
    (hN : Module.finrank ℚ D.F ≤ N) :
    processionOrbitGain D ≤ (N : ℝ) * D.qPilot.logQ * (7 + 2 * Real.log N + 8 * Real.log D.ℓ) :=
  (processionOrbitGain_le D).trans (orbitGainBound_le_logarithmic D hN)

theorem logarithmic_factor_eventually {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ, ∀ l : ℝ, L ≤ l →
      N * (7 + 2 * Real.log N + 8 * Real.log l) ≤ t * (l + 9) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  obtain ⟨L₁, h₁⟩ := Filter.eventually_atTop.mp (Real.isLittleO_log_id_atTop.def
    (show 0 < t / (16 * N) by positivity))
  let A : ℝ := N * (7 + 2 * Real.log N)
  refine ⟨max (max 1 L₁) (2*A/t), fun l hl => ?_⟩
  have hl1 : 1 ≤ l := ((le_max_left _ _).trans (le_max_left _ _)).trans hl
  have hlog := h₁ l (((le_max_right _ _).trans (le_max_left _ _)).trans hl)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (zero_le_one.trans hl1),
    abs_of_nonneg (Real.log_nonneg hl1)] at hlog
  have hlog' : Real.log l * (16 * N) ≤ t*l := by
    rw [div_mul_eq_mul_div] at hlog
    exact (le_div_iff₀ (by positivity)).mp hlog
  have hconst := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hl : 2*A/t ≤ l)
  dsimp only [A] at hconst
  linarith only [hlog', hconst, ht]

/-- Uniformly in bounded-degree points and in every auxiliary prime selected by
IV, Corollary 2.2, the gain from independently varying the labels is o((ℓ+9)h).
Only the lower endpoint √h of the prime window enters the estimate. -/
theorem orbitGainBound_sublinear_selected (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      orbitGainBound (thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore) ≤
        t * tripodProviders.h x * ((ℓ : ℝ) + 9) := by
  let N := max 1 (552960*d)
  obtain ⟨L, hL⟩ := logarithmic_factor_eventually (N := N)
    (zero_lt_one.trans_le (le_max_left _ _)) ht
  refine ⟨L^2, fun x hx hhigh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  have hh : 0 ≤ P.h x := (sq_nonneg L).trans hhigh.le
  have hdeg : Module.finrank ℚ D.F ≤ N :=
    (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
      (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans
      ((Nat.mul_le_mul_left _ hx).trans (le_max_right _ _))
  have hcoeff := hL ℓ ((le_abs_self L).trans ((Real.abs_le_sqrt hhigh.le).trans s.lower))
  have hQ : D.qPilot.logQ ≤ P.h x := thetaData_logQ_le_height P x s.prime h7 hsl hP2 hP5 hcore
  have hcoefnn : 0 ≤ 7 + 2 * Real.log N + 8 * Real.log ℓ := by
    positivity [Real.log_natCast_nonneg]
  calc
    _ ≤ N * D.qPilot.logQ * (7 + 2 * Real.log N + 8 * Real.log ℓ) :=
        orbitGainBound_le_logarithmic D hdeg
    _ ≤ N * P.h x * (7 + 2 * Real.log N + 8 * Real.log ℓ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg _)) hcoefnn
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hcoeff hh]

theorem processionOrbitGain_sublinear_selected (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      processionOrbitGain (thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore) ≤
        t * tripodProviders.h x * ((ℓ : ℝ) + 9) := by
  obtain ⟨H, hH⟩ := orbitGainBound_sublinear_selected d ht
  exact ⟨H, fun x hx hh ℓ s h7 hsl hP2 hP5 hcore =>
    (processionOrbitGain_le _).trans (hH x hx hh ℓ s h7 hsl hP2 hP5 hcore)⟩

open Iut.Wall Iut.WallEquiv

/-- The sublinear upper bound for Step (xi) computed with identified copies. -/
def SublinearIdentifiedDeficit : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      SelectedLegendreComparison (fun X =>
        (sFactor (nC X.data) - 1) * X.qPilot.absLogQ - logVol X.data (hullOf X.data (vcI X.data)) ≤
          t * tripodProviders.h x * ((X.ℓ : ℝ) + 9)) d x

private theorem identifiedDeficit_eq (D : InitialThetaData.{0}) :
    (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D)) =
      pilotDeficit D + processionOrbitGain D := by
  rw [gaussianCost_eq, hullVolume_eq_primeShellMass, pilotDeficit]
  ring

/-- The two Step (xi) models give equivalent selected-prime sublinear estimates
although their fixed-datum log-volumes may differ. -/
theorem sublinearIdentifiedDeficit_iff_sublinearPilotDeficit :
    SublinearIdentifiedDeficit ↔ SublinearPilotDeficit := by
  constructor
  · intro hid K d t ht
    obtain ⟨H, hH⟩ := hid K d t ht
    refine ⟨H, fun x hx hhigh => ?_⟩
    obtain ⟨ℓ, s, hs⟩ := hH x hx hhigh
    refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
    let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    have hb := hs h7 hsl hP2 hP5 hcore
    change (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D)) ≤ _ at hb
    rw [identifiedDeficit_eq] at hb
    have hg := gap_nonneg D
    rw [gap_eq_processionOrbitGain] at hg
    exact (le_add_of_nonneg_right hg).trans hb
  · intro hd K d t ht
    obtain ⟨H, hH⟩ := hd K d (t/2) (half_pos ht)
    obtain ⟨L, hL⟩ := processionOrbitGain_sublinear_selected d (half_pos ht)
    refine ⟨max H L, fun x hx hhigh => ?_⟩
    obtain ⟨ℓ, s, hs⟩ := hH x hx ((le_max_left _ _).trans_lt hhigh)
    refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
    let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    have hg := hL x hx.2 ((le_max_right _ _).trans_lt hhigh) ℓ s h7 hsl hP2 hP5 hcore
    have hb := hs h7 hsl hP2 hP5 hcore
    change pilotDeficit D ≤ (t/2) * tripodProviders.h x * ((ℓ : ℝ) + 9) at hb
    change (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D)) ≤
      t * tripodProviders.h x * ((ℓ : ℝ) + 9)
    rw [identifiedDeficit_eq]
    change processionOrbitGain D ≤ _ at hg
    linarith only [hb, hg]

end MochizukiABC
