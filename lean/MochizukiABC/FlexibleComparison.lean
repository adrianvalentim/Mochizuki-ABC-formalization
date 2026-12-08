import MochizukiABC.HeightComparison

/-!
# The IV height inequality with a freely chosen admissible prime

The auxiliary prime may depend on the point and the tolerance. Its reciprocal,
its size relative to the height, the omitted Tate height and the normalized
pilot deficit control the error terms in IUT IV, Theorem 1.10.
-/

namespace MochizukiABC

open Iut Iut.Tripod

/-- For each sufficiently high point one admissible prime simultaneously controls
the four contributions to the IV height inequality. -/
def FlexiblePilotComparison : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        let h := tripodProviders.h x
        let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
        1 / (ℓ : ℝ) ≤ t ∧ (ℓ : ℝ) ≤ t*h ∧ h - D.qPilot.logQ ≤ t*h ∧
          pilotDeficit D ≤ t*h*((ℓ : ℝ)+9)

/-- In IV Theorem 1.10, bounding the reciprocal of the prime by `t` gives
this uniform coefficient for the different and conductor of the point. -/
theorem legendre_mainTerm_le {d : ℕ} (x : Pt) (hx : deg x.1 ≤ d)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime x hp) {t : ℝ} (ht : 0 ≤ t)
    (hinv : 1/(ℓ : ℝ) ≤ t) :
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    (1+20*(D.dmod:ℝ)/ℓ)*(D.invariants.logDtpd+D.invariants.logFtpd) ≤
      (1+20*(d:ℝ)*t)*(logDiff x+logCond x) := by
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let X := concreteVariantData D
  let inv := D.invariants
  have hd : X.dmod ≤ d := (dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx
  have hd' : (X.dmod : ℝ) ≤ d := by exact_mod_cast hd
  have hcoef : 1+20*(X.dmod:ℝ)/ℓ ≤ 1+20*(d:ℝ)*t := by
    have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 20*(X.dmod:ℝ))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num : (0:ℝ) ≤ 20)) ht
    simpa only [mul_one_div] using add_le_add_right (h1.trans h2) 1
  have hdiff : logDiff x = inv.logDtpd := logDiff_eq x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
  have hcond : inv.logFtpd ≤ logCond x := logCondGe P x ℓ hp A.seven
  have hab := add_le_add hdiff.symm.le hcond
  exact (mul_le_mul_of_nonneg_right hcoef (add_nonneg inv.logDtpd_nonneg inv.logFtpd_nonneg)).trans
    (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 1+20*(d:ℝ)*t))

/-- An explicit height bound from one admissible prime outside or inside the
usual selection window. The ramification term is bounded using the degree of the point. -/
theorem height_le_of_flexiblePrime {d : ℕ} (x : Pt) (hx : deg x.1 ≤ d)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime x hp) {t : ℝ} (ht : 0 ≤ t)
    (hinv : 1/(ℓ : ℝ) ≤ t) (hsize : (ℓ : ℝ) ≤ t * tripodProviders.h x)
    (homit : let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
      tripodProviders.h x - D.qPilot.logQ ≤ t * tripodProviders.h x)
    (hdef : let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
      pilotDeficit D ≤ t * tripodProviders.h x * ((ℓ:ℝ)+9)) :
    tripodProviders.h x / 6 ≤ (1 + 20*(d:ℝ)*t) * (logDiff x + logCond x) +
      20 * primeCountingBoundExplicit.η + (21+20*552960*(d:ℝ)) * (t*tripodProviders.h x) := by
  let P := tripodProviders
  let h := P.h x
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let X := concreteVariantData D
  let inv := D.invariants
  have hh : 0 ≤ h := (P.localData x).height_nonneg
  have hℓ : (0:ℝ) < ℓ := by exact_mod_cast hp.pos
  have hd : X.dmod ≤ d := (dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx
  have he : (inv.eStar : ℝ) ≤ 552960*(d:ℝ) := by
    rw [inv.eStar_cast]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast inv.emod_le_dmod.trans hd) (by norm_num)
  have hmain := legendre_mainTerm_le x hx A ht hinv
  change (1+20*(X.dmod:ℝ)/ℓ)*(inv.logDtpd+inv.logFtpd) ≤
    (1+20*(d:ℝ)*t)*(logDiff x+logCond x) at hmain
  have hram := (mul_le_mul_of_nonneg_right he hℓ.le).trans
    (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 552960*(d:ℝ)))
  have TA : TowerArithmetic D := towerArithmetic_of_towerLocalHyp P x hp A.seven A.sl2 A.nondiv
    A.bad A.core (towerLocalHyp P) torsionDegreeBound_three' torsionDegreeBound_five'
  change pilotDeficit D ≤ t*h*((ℓ:ℝ)+9) at hdef
  rw [pilotDeficit_eq] at hdef
  have h110 := inv.theorem110_with_error (TA.certificate A.seven) TA.localEstimate
    primeCountingBoundExplicit (mul_nonneg ht hh) (sub_le_iff_le_add'.mp hdef)
  change 1/6 * D.qPilot.logQ ≤ (1+20*(X.dmod:ℝ)/ℓ)*(inv.logDtpd+inv.logFtpd) +
    20*((inv.eStar:ℝ)*ℓ+(primeCountingBoundExplicit.η+t*h)) at h110
  change h - D.qPilot.logQ ≤ t*h at homit
  change h/6 ≤ _
  change (ℓ:ℝ) ≤ t*h at hsize
  change (inv.eStar:ℝ)*ℓ ≤ 552960*(d:ℝ)*(t*h) at hram
  linarith only [h110, homit, hmain, hram, mul_nonneg ht hh]

theorem absorb_flexible_error {h Y B ε : ℝ} (hε : 0 < ε)
    (he : h/6 ≤ (1+ε/2)*Y + B + ε/(12*(1+ε))*h) :
    h/6 ≤ (1+ε)*Y + B*(1+ε)/(1+ε/2) := by
  have h1 : 0 < 1+ε := by linarith
  have h2 : 0 < 1+ε/2 := by linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ h2]
  field_simp [h1.ne'] at he
  linarith only [he]

/-- A Tate height bound restricted to a scale-dependent set of points yields
the canonical height estimate there, with a single scale for each ε. -/
theorem canonicalHeight_of_tateHeight_on (K : CompactlyBounded) (d : ℕ) {ε R C : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hdR : 20*(d:ℝ) ≤ R) (S : ℝ → Pt → Prop)
    (bound : ∀ t : ℝ, 0 < t → ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      S t x → tripodProviders.h x/6 ≤ (1+20*(d:ℝ)*t)*(logDiff x+logCond x)+C+
        R*(t*tripodProviders.h x)) :
    ∃ t : ℝ, 0 < t ∧ ∃ B : ℝ, ∀ x ∈ K.set ∩ ptLE d, S t x →
      htCan x ≤ (1+ε)*(logDiff x+logCond x)+B := by
  let t := ε/(12*(1+ε)*R)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨H, hH⟩ := bound t ht
  obtain ⟨B, hB⟩ := (legendreHeight tripodProviders K).2
  refine ⟨t, ht, max (H/6) (C*(1+ε)/(1+ε/2)) + B, fun x hx hs => ?_⟩
  let h := tripodProviders.h x
  let Y := logDiff x + logCond x
  have hY : 0 ≤ Y := add_nonneg (logDiff_nonneg x) (logCond_nonneg x)
  have hcan : htCan x ≤ 1/6*h+B := hB x hx.1
  change htCan x ≤ (1+ε)*Y+_
  by_cases hhigh : H < h
  · have hb := hH x hx hhigh hs
    change h/6 ≤ (1+20*(d:ℝ)*t)*Y+C+R*(t*h) at hb
    have h1 : 0 < 1+ε := by positivity
    have hRt : R*t = ε/(12*(1+ε)) := by dsimp [t]; field_simp
    have hcoef : 20*(d:ℝ)*t ≤ ε/2 := by
      have hr := hdR
      calc 20*(d:ℝ)*t ≤ R*t := mul_le_mul_of_nonneg_right hr ht.le
           _ = _ := hRt
           _ ≤ ε/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ε])
    rw [← mul_assoc (R) t h, hRt] at hb
    have hge := mul_le_mul_of_nonneg_right (add_le_add_left hcoef 1) hY
    have he := absorb_flexible_error hε (Y := Y) (B := C) (h := h) (by linarith only [hb, hge])
    linarith only [hcan, he, le_max_right (H/6) (C*(1+ε)/(1+ε/2))]
  · linarith only [hcan, le_of_not_gt hhigh, le_max_left (H/6) (C*(1+ε)/(1+ε/2)),
      mul_nonneg (show 0 ≤ 1+ε by linarith only [hε]) hY]

/-- A Tate height inequality with a sublinear additive error yields the canonical
height inequality on compact bounded-degree sets. -/
theorem statementII_of_uniform_tateHeight_bound (R : ℕ → ℝ) (C : ℝ)
    (hR : ∀ d : ℕ, 0 < R d ∧ 20*(d:ℝ) ≤ R d)
    (bound : ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        tripodProviders.h x/6 ≤ (1+20*(d:ℝ)*t)*(logDiff x+logCond x)+C+
          R d*(t*tripodProviders.h x)) :
    tripodTheory.StatementII := by
  apply statementII_iff'.mpr
  intro d ε hε K
  obtain ⟨_, _, B, hb⟩ := canonicalHeight_of_tateHeight_on K d hε (hR d).1 (hR d).2
    (fun _ _ => True) (C := C) (fun t ht => by
      obtain ⟨H, hh⟩ := bound K d t ht
      exact ⟨H, fun x hx hhigh _ => hh x hx hhigh⟩)
  exact ⟨B, fun x hx hd => hb x ⟨hx, hd⟩ trivial⟩

theorem statementII_of_flexiblePilotComparison (hc : FlexiblePilotComparison) :
    tripodTheory.StatementII := by
  apply statementII_of_uniform_tateHeight_bound (fun d => 21+20*552960*(d:ℝ))
    (20 * primeCountingBoundExplicit.η)
  · intro d
    exact ⟨by positivity, by linarith only [Nat.cast_nonneg (α := ℝ) d]⟩
  intro K d t ht
  obtain ⟨H, hH⟩ := hc K d t ht
  refine ⟨H, fun x hx hhigh => ?_⟩
  obtain ⟨_, _, A, hi, hs, ho, hf⟩ := hH x hx hhigh
  exact height_le_of_flexiblePrime x hx.2 A ht.le hi hs ho hf

theorem abc_of_flexiblePilotComparison (h : FlexiblePilotComparison) : ABC :=
  abc_iff_classical.mpr (classicalABC_of_statementI (statementI_of_statementII
    (statementII_of_flexiblePilotComparison h)))

/-- Both size conditions hold uniformly throughout the IV prime-selection
window as the height grows. -/
theorem selectedPrime_flexible_size {δ t : ℝ} (hδ : 1 ≤ δ) (ht : 0 < t) :
    ∃ H : ℝ, ∀ h > H, ∀ l : ℝ, Real.sqrt h ≤ l →
      l ≤ 10*δ*Real.sqrt h*Real.log (2*δ*h) → 1/l ≤ t ∧ l ≤ t*h := by
  let T := ((60*δ)^2*(2*δ+4)/t)^4
  refine ⟨max ((1/t)^2) (max 1 T), fun h hhigh l hlo hup => ?_⟩
  have h1 : 1 ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hhigh.le
  have hh : 0 < h := zero_lt_one.trans_le h1
  have hr := Real.sqrt_pos.mpr hh
  have hl := hr.trans_le hlo
  have hinv : 1/t ≤ l := (le_abs_self _).trans
    ((Real.abs_le_sqrt ((le_max_left _ _).trans hhigh.le)).trans hlo)
  have he := epsilonE_le hδ ht (((le_max_right _ _).trans (le_max_right _ _)).trans hhigh.le) h1
  have hlog : 0 ≤ Real.log (2*δ*h) := Real.log_nonneg (by
    nlinarith only [one_le_mul_of_one_le_of_one_le hδ h1])
  have hcoef : 10*δ ≤ (60*δ)^2 := by nlinarith [sq_nonneg (δ-1)]
  have hlarge := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp he) hr.le
  rw [mul_assoc t, Real.mul_self_sqrt hh.le] at hlarge
  refine ⟨(div_le_iff₀ hl).mpr (by linarith only [(div_le_iff₀ ht).mp hinv]), hup.trans ?_⟩
  calc 10*δ*Real.sqrt h*Real.log (2*δ*h) = 10*δ*(Real.log (2*δ*h)*Real.sqrt h) := by ring
       _ ≤ (60*δ)^2*(Real.log (2*δ*h)*Real.sqrt h) :=
         mul_le_mul_of_nonneg_right hcoef (mul_nonneg hlog hr.le)
       _ ≤ _ := by linarith only [hlarge]

theorem flexiblePilotComparison_of_sublinearPilotDeficit (hc : SublinearPilotDeficit) :
    FlexiblePilotComparison := by
  intro K d t ht
  by_cases hd : 0 < d
  swap
  · exact ⟨0, fun x hx _ => (hd ((deg_pos x.1).trans_le hx.2)).elim⟩
  have hδ : 1 ≤ deltaBound d := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    unfold deltaBound
    linarith only [hd']
  obtain ⟨H₀, h₀⟩ := hc K d t ht
  obtain ⟨H₁, h₁⟩ := selectedPrimeAdmissible_eventually K d
  obtain ⟨H₂, h₂⟩ := selectedHeightOther_sublinear K d t ht
  obtain ⟨H₃, h₃⟩ := selectedPrime_flexible_size hδ ht
  refine ⟨max (max H₀ H₁) (max H₂ H₃), fun x hx hhigh => ?_⟩
  obtain ⟨ℓ, s, hf⟩ := h₀ x hx (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hhigh)
  let A := h₁ x hx (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hhigh) ℓ s
  let P := tripodProviders
  let D := thetaDataOf P x s.prime A.seven A.sl2 A.nondiv A.bad A.core
  have hsize := h₃ (P.h x) (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hhigh)
    ℓ s.lower s.upper
  refine ⟨ℓ, s.prime, A, hsize.1, hsize.2, ?_, hf A.seven A.sl2 A.nondiv A.bad A.core⟩
  have hom := h₂ x hx (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hhigh) ℓ s
  have hq : D.qPilot.logQ = (P.localData x).heightOther 2 ℓ :=
    (P.curve x).logQ_eq (P.arith x) (P.tate x) s.prime A.seven (P.modRep x ℓ s.prime)
      A.sl2 A.nondiv A.bad A.core
  change P.h x - D.qPilot.logQ ≤ t * P.h x
  change P.h x ≤ (P.localData x).heightOther 2 ℓ + t * P.h x at hom
  linarith only [hom,hq]

theorem flexiblePilotComparison_iff_sublinearPilotDeficit :
    FlexiblePilotComparison ↔ SublinearPilotDeficit :=
  ⟨fun h => sublinearPilotDeficit_of_statementII (statementII_of_flexiblePilotComparison h),
    flexiblePilotComparison_of_sublinearPilotDeficit⟩

theorem flexiblePilotComparison_iff_statementII :
    FlexiblePilotComparison ↔ tripodTheory.StatementII :=
  flexiblePilotComparison_iff_sublinearPilotDeficit.trans sublinearPilotDeficit_iff_statementII

end MochizukiABC
