import MochizukiABC.HeightShortfall
import MochizukiABC.PointwiseComparison
import MochizukiABC.SupportComparison

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall

/-- The omitted Tate log-degree is exactly the sum of the height portions over
2 and the auxiliary prime. No prime-selection condition is needed. -/
theorem thetaData_height_sub_logQ (x : Pt) {ℓ : ℕ} {hp : ℓ.Prime}
    (A : AdmissibleLegendrePrime x hp) :
    let P := tripodProviders
    let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
    P.h x - D.qPilot.logQ = (P.localData x).heightEq 2 + (P.localData x).heightEq ℓ := by
  let P := tripodProviders
  let L := P.localData x
  have h7 := A.seven
  have hs := L.height_eq_add 2 ℓ (by omega)
  have hQ := (P.curve x).logQ_eq (P.arith x) (P.tate x) hp A.seven
    (P.modRep x ℓ hp) A.sl2 A.nondiv A.bad A.core
  change (thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core).qPilot.logQ = L.heightOther 2 ℓ at hQ
  change L.height - _ = L.heightEq 2 + L.heightEq ℓ
  rw [hQ]
  linarith only [hs]

/-- At an arbitrary admissible prime, the common height excess is bounded
above by the normalized deficit and three errors. The arithmetic support enters
through its actual mass in IV; no prime-counting majorant is needed. -/
theorem height_excess_le_arbitrary_deficit_support (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ptLE d, ∀ (ℓ : ℕ) (hp : ℓ.Prime)
      (A : AdmissibleLegendrePrime x hp),
      let P := tripodProviders
      let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
      P.h x - 6*(logDiff x + logCond x) ≤ 24*pilotDeficit D/((ℓ:ℝ)+5) +
        (P.h x-D.qPilot.logQ) + 24*ivSupportCost D + C*(1 + P.h x/Real.sqrt ℓ) := by
  let N := 552960*d
  let c₀ := 126 + 6*|Real.log Real.pi| + 3*|Real.log 2|
  let c₂ : ℝ := 16+24*N*(23+2*Real.log N)
  have c₀p : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have c₂p : 0 ≤ c₂ := by dsimp [c₂]; positivity [Real.log_natCast_nonneg]
  refine ⟨1+c₀+c₂, by positivity, fun x hx ℓ hp A => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let h := P.h x
  let m := (ℓ:ℝ)
  let r := Real.sqrt m
  let M := ∑ p ∈ shellPrimes D, primeShellMass D p
  let G := processionOrbitGain D
  have hd : Module.finrank ℚ D.F ≤ N :=
    (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
      (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans (Nat.mul_le_mul_left _ hx)
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast hp.one_le
  have hm0 : 0 < m := by linarith
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr hm
  have hr0 : 0 < r := by linarith
  have hr2 : r^2 = m := Real.sq_sqrt hm0.le
  have hpos : 0 ≤ h := (P.localData x).height_nonneg
  have hQ : D.qPilot.logQ ≤ h := thetaData_logQ_le_height P x hp A.seven A.sl2 A.nondiv A.bad A.core
  have hQpos : 0 ≤ D.qPilot.logQ := by
    unfold QPilotData.logQ
    exact Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (D.qPilot.weight_pos _ w.2).le
      (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
  have hdiff : logDiff x = logDifferentDeg (↥D.tripodalField) :=
    logDiff_eq x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
  have hcond : D.logConductorDeg ≤ logCond x := logCondGe P x ℓ hp A.seven
  have hTA : TowerArithmetic D := towerArithmetic_of_towerLocalHyp _ x hp A.seven A.sl2 A.nondiv A.bad A.core
    (towerLocalHyp _) torsionDegreeBound_three' torsionDegreeBound_five'
  have hM := shellMass_le_differentAndConductor_support hTA
  change M ≤ logDifferentDeg ↥D.tripodalField + D.logConductorDeg + 2*Real.log m + 21 +
    4*(D.invariants.lmod*D.invariants.logSle) at hM
  have hM' : 6*M + 6*Real.log Real.pi + 3*Real.log 2 ≤
      6*(logDiff x+logCond x) + c₀ + 24*ivSupportCost D := by
    change _ ≤ _ + c₀ + 24*(3 + Real.log m + D.invariants.lmod*D.invariants.logSle)
    dsimp only [c₀]
    linarith only [hM,hdiff,hcond,Real.log_nonneg hm,le_abs_self (Real.log Real.pi),le_abs_self (Real.log 2)]
  have hlog : Real.log m ≤ 2*r := by
    have ht := Real.log_le_self hr0.le
    calc Real.log m = 2*Real.log r := by rw [← hr2,Real.log_pow]; norm_num
         _ ≤ _ := by linarith only [ht]
  have hGc := processionOrbitGain_le_logarithmic D hd
  change G ≤ (N:ℝ)*D.qPilot.logQ*(7+2*Real.log N+8*Real.log m) at hGc
  have hcoef : 7+2*Real.log N+8*Real.log m ≤ (23+2*Real.log N)*r := by
    nlinarith only [hlog,hr,mul_nonneg (Real.log_natCast_nonneg N) (sub_nonneg.mpr hr)]
  have hG : G ≤ (N:ℝ)*h*((23+2*Real.log N)*r) := hGc.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg N)) hcoef
    (by positivity [Real.log_nonneg hm,Real.log_natCast_nonneg]) (by positivity))
  have hcorr : 4+12/m ≤ 16 := by
    have := (div_le_iff₀ hm0).mpr (by linarith only [hm] : (12:ℝ) ≤ 12*m)
    linarith
  have herr : (4+12/m)*D.qPilot.logQ/(m+5) + 24*G/(m+5) ≤ c₂*(h/r) := by
    rw [← add_div]
    have hnum : (4+12/m)*D.qPilot.logQ + 24*G ≤ c₂*h*r := by
      dsimp only [c₂]
      nlinarith only [mul_le_mul hcorr hQ hQpos (by norm_num : (0:ℝ) ≤ 16),hG,
        mul_nonneg hpos (sub_nonneg.mpr hr)]
    calc
      _ ≤ c₂*h*r/(m+5) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ c₂*h*r/m := div_le_div_of_nonneg_left (by positivity) hm0 (by linarith)
      _ = _ := by rw [← hr2]; field_simp
  have hlog2 : 3*(m+1)*Real.log 2/(m+5) ≤ 3*Real.log 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [Real.log_pos (by norm_num : (1:ℝ)<2)]
  have he := normalized_identifiedShortfall_eq D
  rw [identifiedShortfall_eq_pilotDeficit_add_gain, mul_add, add_div] at he
  change 24*pilotDeficit D/(m+5)+24*G/(m+5) =
    D.qPilot.logQ-6*M-(4+12/m)*D.qPilot.logQ/(m+5)-6*Real.log Real.pi-3*(m+1)*Real.log 2/(m+5) at he
  change h-6*(logDiff x+logCond x) ≤ 24*pilotDeficit D/(m+5)+(h-D.qPilot.logQ)+
    24*ivSupportCost D+(1+c₀+c₂)*(1+h/r)
  have hdil : c₀+c₂*(h/r) ≤ (1+c₀+c₂)*(1+h/r) := by
    have hs : 0 ≤ h/r := by positivity
    nlinarith only [c₂p,hs,mul_nonneg c₀p hs]
  linarith only [he,hM',herr,hlog2,hdil]

/-- Counting all primes up to the IV cutoff replaces the distinguished
support cost by a term linear in the auxiliary prime. -/
theorem height_excess_le_arbitrary_deficit (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ptLE d, ∀ (ℓ : ℕ) (hp : ℓ.Prime)
      (A : AdmissibleLegendrePrime x hp),
      let P := tripodProviders
      let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
      P.h x - 6*(logDiff x + logCond x) ≤ 24*pilotDeficit D/((ℓ:ℝ)+5) +
        (P.h x-D.qPilot.logQ) + C*(1 + (ℓ:ℝ) + P.h x/Real.sqrt ℓ) := by
  obtain ⟨C,hC,hE⟩ := height_excess_le_arbitrary_deficit_support d
  let u : ℝ := 24*(3+2*|primeCountingBoundExplicit.η|)
  let v : ℝ := 24*(1+2*552960*d)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  refine ⟨C+u+v,by positivity,fun x hx ℓ hp A => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let y := P.h x/Real.sqrt ℓ
  have hy : 0 ≤ y := div_nonneg (P.localData x).height_nonneg (Real.sqrt_nonneg _)
  have hmod : D.dmod ≤ d := (dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx
  have hs := ivSupportCost_le_primeCounting D hmod
  have hs' : 24*ivSupportCost D ≤ u+v*(ℓ:ℝ) := by
    change _ ≤ _*(ℓ:ℝ)+_ at hs
    dsimp only [u,v]
    linarith only [hs,le_abs_self primeCountingBoundExplicit.η]
  have he := hE x hx ℓ hp A
  change _ ≤ _ + _ + 24*ivSupportCost D + C*(1+y) at he
  change _ ≤ _ + _ + (C+u+v)*(1+(ℓ:ℝ)+y)
  linarith only [he,hs',hv,mul_nonneg hC.le (Nat.cast_nonneg ℓ),mul_nonneg hu (Nat.cast_nonneg ℓ),
    mul_nonneg hu hy,mul_nonneg hv hy]

/-- At high points on a fixed compact set, an admissible prime with small
relative size and small missing height over its own residue characteristic
controls the normalized deficit at *every* standard selected prime. The
auxiliary prime need not fulfill either endpoint of the selection window. -/
theorem selected_deficit_le_arbitrary_deficit (K : CompactlyBounded) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      ∀ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
      L ≤ (ℓ:ℝ) → (ℓ:ℝ) ≤ δ*tripodProviders.h x →
      (tripodProviders.localData x).heightEq ℓ ≤ δ*tripodProviders.h x →
      ∀ k (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) k)
        (B : AdmissibleLegendrePrime x s.prime),
        let P := tripodProviders
        let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
        let D' := thetaDataOf P x s.prime B.seven B.sl2 B.nondiv B.bad B.core
        24*pilotDeficit D'/((k:ℝ)+5) ≤ 24*pilotDeficit D/((ℓ:ℝ)+5) + t*P.h x := by
  obtain ⟨C,hC,hE⟩ := height_excess_le_arbitrary_deficit d
  obtain ⟨H,hS⟩ := identifiedShortfall_sublinear_tripod K d (half_pos ht)
  let b := max (4*K.c) 0
  let δ := t/(6*(C+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,(6*C/t)^2,max H (6*(b+C)/t),fun x hx hh ℓ hp A hl hl' hmiss k s B => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let D' := thetaDataOf P x s.prime B.seven B.sl2 B.nondiv B.bad B.core
  let h := P.h x
  let r := Real.sqrt ℓ
  let V := h-6*(logDiff x+logCond x)
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  have hhi : 6*C/t ≤ r := Real.le_sqrt_of_sq_le hl
  have herr : C*(h/r) ≤ t*h/6 := by
    have hlocal := (div_le_iff₀ ht).mp hhi
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<6)).mpr
    have hh0 : 0 ≤ h := (P.localData x).height_nonneg
    have hb := mul_le_mul_of_nonneg_right hlocal (div_nonneg hh0 hr.le)
    field_simp [hr.ne'] at hb ⊢
    linarith only [hb]
  have hb : (P.localData x).heightEq 2 ≤ b := twoAdicBound P K x hx.1
  have hfix : 6*(b+C) ≤ h*t := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hh.le)
  have hdil : (1+C)*(δ*h) = t*h/6 := by dsimp only [δ]; field_simp; ring
  have hsmall : (P.localData x).heightEq ℓ + C*(ℓ:ℝ) ≤ t*h/6 := by
    rw [← hdil]
    change (P.localData x).heightEq ℓ ≤ δ*h at hmiss
    change (ℓ:ℝ) ≤ δ*h at hl'
    linarith only [hmiss,mul_le_mul_of_nonneg_left hl' hC.le]
  have hcomp := hE x hx.2 ℓ hp A
  change V ≤ 24*pilotDeficit D/((ℓ:ℝ)+5)+(h-D.qPilot.logQ)+C*(1+(ℓ:ℝ)+h/r) at hcomp
  have hsplit := thetaData_height_sub_logQ x A
  change h-D.qPilot.logQ = (P.localData x).heightEq 2+(P.localData x).heightEq ℓ at hsplit
  have hsel := (abs_le.mp (hS x hx ((le_max_left _ _).trans_lt hh) k s B.seven B.sl2 B.nondiv B.bad B.core)).2
  change 24*identifiedShortfall D'/((k:ℝ)+5)-V ≤ t/2*h at hsel
  have hg := Iut.WallEquiv.gap_nonneg D'
  rw [gap_eq_processionOrbitGain] at hg
  have horder : pilotDeficit D' ≤ identifiedShortfall D' := by
    rw [identifiedShortfall_eq_pilotDeficit_add_gain]
    linarith only [hg]
  have hsel' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left horder (by norm_num : (0:ℝ)≤24))
    (by positivity : 0 ≤ (k:ℝ)+5)
  change 24*pilotDeficit D'/((k:ℝ)+5) ≤ 24*pilotDeficit D/((ℓ:ℝ)+5)+t*h
  linarith only [hcomp,hsplit,hsel,hsel',herr,hb,hfix,hsmall]

/-- The normalized deficit at an arbitrary target prime has a uniform upper
bound. Its size enters only logarithmically, since the finite lower bound
on shell mass has no term linear in this prime. -/
theorem arbitrary_deficit_le_height_excess {d : ℕ} (x : Pt) (hx : x ∈ ptLE d)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime x hp) :
    let P := tripodProviders
    let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
    24*pilotDeficit D/((ℓ:ℝ)+5) ≤ P.h x - 6*(logDiff x + logCond x) +
      6*(smallPrimeAllowance d + Real.log (2*(ℓ:ℝ)) + (552960*(d:ℝ))*P.h x/ℓ) := by
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let h := P.h x
  let m := (ℓ:ℝ)
  let M := ∑ p ∈ shellPrimes D, primeShellMass D p
  let T := ∑ p ∈ D.badChars.subtype Nat.Prime, Real.log p
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast hp.pos
  have hh : 0 ≤ h := (P.localData x).height_nonneg
  have hd : Module.finrank ℚ D.F ≤ 552960*d :=
    (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
      (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans (Nat.mul_le_mul_left _ hx)
  have htpd : Module.finrank ℚ (↥D.tripodalField) ≤ d := (finrank_tpd P x).le.trans hx
  have hQ : D.qPilot.logQ ≤ h := thetaData_logQ_le_height P x hp A.seven A.sl2 A.nondiv A.bad A.core
  have hT : T ≤ 552960*(d:ℝ)*h := (sum_badChars_log_le D).trans ((mul_le_mul_of_nonneg_left hQ
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hh))
  have hlower := differentAndConductor_le_shellMass_add_badPrimes D htpd
  change logDifferentDeg ↥D.tripodalField + D.logConductorDeg ≤ M + smallPrimeAllowance d + m⁻¹*T at hlower
  have hdiff : logDiff x = logDifferentDeg (↥D.tripodalField) :=
    logDiff_eq x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
  have hcond : logCond x ≤ D.logConductorDeg + Real.log (2*m) := logCondLe P x ℓ hp A.seven
  have hM : logDiff x+logCond x ≤ M + (smallPrimeAllowance d+Real.log (2*m)+552960*d*h/m) := by
    rw [← div_eq_inv_mul] at hlower
    linarith only [hlower,hdiff,hcond,div_le_div_of_nonneg_right hT hm.le]
  have hQpos : 0 ≤ D.qPilot.logQ := by
    unfold QPilotData.logQ
    exact Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg (D.qPilot.weight_pos _ w.2).le
      (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
  have he := normalized_identifiedShortfall_eq D
  rw [identifiedShortfall_eq_pilotDeficit_add_gain,mul_add,add_div] at he
  have hg := Iut.WallEquiv.gap_nonneg D
  rw [gap_eq_processionOrbitGain] at hg
  change 24*pilotDeficit D/(m+5)+24*processionOrbitGain D/(m+5) =
    D.qPilot.logQ-6*M-(4+12/m)*D.qPilot.logQ/(m+5)-6*Real.log Real.pi-
      3*(m+1)*Real.log 2/(m+5) at he
  change 24*pilotDeficit D/(m+5) ≤ h-6*(logDiff x+logCond x)+
    6*(smallPrimeAllowance d+Real.log (2*m)+552960*d*h/m)
  have hπ : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith only [hM,hQ,he,hπ,
    (by positivity : 0 ≤ 24*processionOrbitGain D/(m+5)),
    (by positivity : 0 ≤ (4+12/m)*D.qPilot.logQ/(m+5)),
    (by positivity [Real.log_pos one_lt_two] : 0 ≤ 3*(m+1)*Real.log 2/(m+5))]

/-- Quantitative directed transfer between two *arbitrary* admissible primes
of one point. Only the source prime loses its omitted local height and has
a linear small-prime counting term. -/
theorem transfer_deficit_between_primes (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ptLE d, ∀ (ℓ k : ℕ) (hp : ℓ.Prime) (hq : k.Prime)
      (A : AdmissibleLegendrePrime x hp) (B : AdmissibleLegendrePrime x hq),
      let P := tripodProviders
      let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
      let D' := thetaDataOf P x hq B.seven B.sl2 B.nondiv B.bad B.core
      24*pilotDeficit D'/((k:ℝ)+5) ≤ 24*pilotDeficit D/((ℓ:ℝ)+5) +
        (P.localData x).heightEq 2 + (P.localData x).heightEq ℓ +
        C*(1+(ℓ:ℝ)+P.h x/Real.sqrt ℓ) +
        6*(smallPrimeAllowance d+Real.log (2*(k:ℝ))+552960*(d:ℝ)*P.h x/k) := by
  obtain ⟨C,hC,hsrc⟩ := height_excess_le_arbitrary_deficit d
  refine ⟨C,hC,fun x hx ℓ k hp hq A B => ?_⟩
  have h₁ := hsrc x hx ℓ hp A
  have h₂ := arbitrary_deficit_le_height_excess x hx B
  have he := thetaData_height_sub_logQ x A
  dsimp only at h₁ h₂ he ⊢
  linarith only [h₁,h₂,he]

/-- The same directed transfer using the actual distinguished support of the
source prime, which also applies beyond sublinear prime sizes when this
support is sufficiently small. -/
theorem transfer_deficit_between_primes_with_support (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ptLE d, ∀ (ℓ k : ℕ) (hp : ℓ.Prime) (hq : k.Prime)
      (A : AdmissibleLegendrePrime x hp) (B : AdmissibleLegendrePrime x hq),
      let P := tripodProviders
      let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
      let D' := thetaDataOf P x hq B.seven B.sl2 B.nondiv B.bad B.core
      24*pilotDeficit D'/((k:ℝ)+5) ≤ 24*pilotDeficit D/((ℓ:ℝ)+5) +
        (P.localData x).heightEq 2 + (P.localData x).heightEq ℓ + 24*ivSupportCost D +
        C*(1+P.h x/Real.sqrt ℓ) +
        6*(smallPrimeAllowance d+Real.log (2*(k:ℝ))+552960*(d:ℝ)*P.h x/k) := by
  obtain ⟨C,hC,hsrc⟩ := height_excess_le_arbitrary_deficit_support d
  refine ⟨C,hC,fun x hx ℓ k hp hq A B => ?_⟩
  have h₁ := hsrc x hx ℓ hp A
  have h₂ := arbitrary_deficit_le_height_excess x hx B
  have he := thetaData_height_sub_logQ x A
  dsimp only at h₁ h₂ he ⊢
  linarith only [h₁,h₂,he]

/-- The restriction on the size of the *source* prime cannot simply be
discarded. At a fixed genuine point the Tate log-degree is eventually
constant, while the normalized designated-label deficit decreases below
the reference deficit by any prescribed amount. -/
theorem unbounded_deficit_drop_with_fixed_logQ (x : Pt) {p : ℕ} {hp : p.Prime}
    (a : AdmissibleLegendrePrime x hp) :
    ∃ (k : ℕ) (hq : k.Prime) (B : AdmissibleLegendrePrime x hq), ∀ t : ℝ, ∃ N : ℕ,
      ∀ ℓ ≥ N, ∀ hℓ : ℓ.Prime, ∃ A : AdmissibleLegendrePrime x hℓ,
        let P := tripodProviders
        let D := thetaDataOf P x hℓ A.seven A.sl2 A.nondiv A.bad A.core
        let D' := thetaDataOf P x hq B.seven B.sl2 B.nondiv B.bad B.core
        D.qPilot.logQ = D'.qPilot.logQ ∧
          24*pilotDeficit D/((ℓ:ℝ)+5) < 24*pilotDeficit D'/((k:ℝ)+5) - t := by
  obtain ⟨N₀,h₀⟩ := admissibleLegendrePrime_eventually_of_admissible x a
  obtain ⟨k,hk,hq⟩ := Nat.exists_infinite_primes N₀
  obtain ⟨B,haway⟩ := h₀ k hk hq
  refine ⟨k,hq,B,fun t => ?_⟩
  let P := tripodProviders
  let D' := thetaDataOf P x hq B.seven B.sl2 B.nondiv B.bad B.core
  let z := 24*pilotDeficit D'/((k:ℝ)+5)-t
  let b := |z|+1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  obtain ⟨N,hN⟩ := eventually_exact_legendre_comparison x a b hb
  refine ⟨max N₀ N,fun ℓ hl hℓ => ?_⟩
  obtain ⟨A,hE,_⟩ := hN ℓ ((le_max_right _ _).trans hl) hℓ
  obtain ⟨_,haway'⟩ := h₀ ℓ ((le_max_left _ _).trans hl) hℓ
  refine ⟨A,(thetaData_logQ_eq_height_sub_heightEq_of_away x A haway').trans
    (thetaData_logQ_eq_height_sub_heightEq_of_away x B haway).symm,?_⟩
  let D := thetaDataOf P x hℓ A.seven A.sl2 A.nondiv A.bad A.core
  change pilotDeficit D ≤ -b*((ℓ:ℝ)+9) at hE
  change 24*pilotDeficit D/((ℓ:ℝ)+5) < z
  have hbz : -24*b < z := by dsimp [b]; linarith only [neg_abs_le z,abs_nonneg z]
  apply lt_of_le_of_lt _ hbz
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hE,hb]

end MochizukiABC
