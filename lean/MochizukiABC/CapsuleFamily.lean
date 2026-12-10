import MochizukiABC.CapsuleRecovery
import MochizukiABC.SeventhPowerFamily
import MochizukiABC.ShellUpper

/-! # Failure of simultaneous capsule recovery on unbounded rational data -/
namespace MochizukiABC
open Iut Iut.Wall Iut.Tripod Iut.LogLink Iut.ThetaLink
noncomputable section

/-- The final capsule in the nonempty procession. -/
def lastCapsule (D : InitialThetaData.{0}) : Fin (nC D) := ⟨nC D-1, by have := nC_pos D; omega⟩

private theorem lastCapsule_shortfall (D : InitialThetaData.{0}) {h : ℝ} (hh : 0 < h)
    (hℓ : 100 ≤ D.ℓ) (hQ : 99*h/100 ≤ D.qPilot.logQ)
    (hB : Real.log Real.pi + (∑ p ∈ shellPrimes D, primeShellMass D p) + Real.log 2/2 ≤ 23*h/100) :
    capsuleOutputBound D (lastCapsule D) <
      -D.qPilot.absLogQ - h*((D.ℓ:ℝ)+9)/1000 := by
  let n := (nC D:ℝ)
  let B := Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p
  let C := Real.log 2/2
  let A := D.qPilot.absLogQ
  have hn : (lastCapsule D:ℝ)+1 = n := by
    dsimp only [n]
    exact_mod_cast (show (lastCapsule D).val + 1 = nC D by dsimp [lastCapsule]; have := nC_pos D; omega)
  have hℓn : 2*n+1 = D.ℓ := by
    dsimp only [n]
    exact_mod_cast (Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D))
  have hl : 100 ≤ (D.ℓ:ℝ) := by exact_mod_cast hℓ
  have hA : 0 ≤ A := (absLogQ_pos D).le
  have hAQ : D.qPilot.logQ = 2*(D.ℓ:ℝ)*A := by
    dsimp only [A, QPilotData.absLogQ]
    field_simp [D.ℓ_pos.ne']
  have hx : 6/25*D.qPilot.logQ ≤ (n-1)*A := by
    rw [hAQ]
    nlinarith only [mul_nonneg (show 0 ≤ n-1 - (12/25)*(D.ℓ:ℝ) by linarith only [hℓn,hl]) hA]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbc : B + C ≤ 23*h/100 := hB
  have hgap : h/150 < (n-1)*A - (B+C) := by linarith only [hh, hx, hQ, hbc]
  have hn0 : 0 < n+1 := by linarith only [hℓn,hl]
  have hscale : h*((D.ℓ:ℝ)+9)/1000 ≤ (n+1)*(h/150) := by
    nlinarith only [mul_nonneg hh.le (show 0 ≤ (n+1)/150-((D.ℓ:ℝ)+9)/1000 by linarith only [hℓn,hl])]
  have he : capsuleOutputBound D (lastCapsule D) = -n^2*A + (n+1)*B+n*C := by
    unfold capsuleOutputBound
    rw [show ((lastCapsule D:ℝ)+2) = n+1 by linarith only [hn], hn]
    dsimp only [A,B,C]
    ring
  rw [he]
  change _ < -A - _
  nlinarith only [mul_lt_mul_of_pos_left hgap hn0, hscale, hC]

/-- A single capsule can fall so far below the input that even redistribution
among capsules with nonpositive signed volumes cannot recover its average. -/
private theorem positive_capsule_of_shortfall (D : InitialThetaData.{0}) (U : Region D)
    {h : ℝ} (hh : 0 < h) (hℓ : 4000 ≤ D.ℓ) (hQ : D.qPilot.logQ ≤ h)
    (hmiss : capsuleVolume D U (lastCapsule D) < -D.qPilot.absLogQ - h*((D.ℓ:ℝ)+9)/2000)
    (hmean : logVol D (qRegion D) ≤ logVol D U) :
    ∃ i, h/8000 < capsuleVolume D U i := by
  classical
  by_contra! hall
  let n := (nC D : ℝ)
  let A := D.qPilot.absLogQ
  have hn : 2*n+1 = D.ℓ := by
    dsimp only [n]
    exact_mod_cast (Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D))
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast nC_pos D
  have hl : 4000 ≤ (D.ℓ:ℝ) := by exact_mod_cast hℓ
  have hAQ : D.qPilot.logQ = 2*(D.ℓ:ℝ)*A := by
    dsimp only [A, QPilotData.absLogQ]
    field_simp [D.ℓ_pos.ne']
  have hbudget : n*A ≤ h := by
    rw [hAQ] at hQ
    exact (mul_le_mul_of_nonneg_right (by linarith only [hn,hl] : n ≤ 2*(D.ℓ:ℝ)) (absLogQ_pos D).le).trans hQ
  rw [logVol_qRegion] at hmean
  change -A ≤ (∑ j, capsuleVolume D U j)/n at hmean
  have htotal := (le_div_iff₀ hnpos).mp hmean
  have hone := Finset.single_le_sum (s := Finset.univ)
    (f := fun j => h/8000 - capsuleVolume D U j) (fun j _ => sub_nonneg.mpr (hall j))
    (Finset.mem_univ (lastCapsule D))
  rw [Finset.sum_sub_distrib] at hone
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hone
  change _ ≤ n*(h/8000) - ∑ j, capsuleVolume D U j at hone
  have hroom : n*(h/8000)+h ≤ h*((D.ℓ:ℝ)+9)/2000 := by
    nlinarith only [mul_nonneg hh.le
      (show 0 ≤ ((D.ℓ:ℝ)+9)/2000 - n/8000 - 1 by linarith only [hl,hn])]
  change _ < -A - _ at hmiss
  nlinarith only [hone,htotal,hbudget,hmiss,hroom,hh,(absLogQ_pos D).le]

/-- The all-label and transported shortfalls at the final capsule, together
with the positive contribution necessary for recovery of the mean. -/
def LastCapsuleShortfall (x : Pt) (ℓ : ℕ) (D : InitialThetaData.{0}) : Prop :=
  (∀ U : Region D, IsAdelic D U → (∀ i, U i ≤ D.rhsDataLit.thetaHull i) →
    capsuleVolume D U (lastCapsule D) <
      capsuleVolume D (qRegion D) (lastCapsule D) - tripodProviders.h x*((ℓ:ℝ)+9)/2000 ∧
    (logVol D (qRegion D) ≤ logVol D U → ∃ i, tripodProviders.h x/8000 < capsuleVolume D U i)) ∧
  ∀ (L : LogThetaLattice D) (K : FullKummer L) (a b : ℤ × ℤ) (B : K.toLatticeKummer.model.alg.BPSA)
    (choice : K.toLatticeKummer.model.alg.Choice B a) (S : Ind3 D),
    capsuleVolume D (K.transport a b (K.toLatticeKummer.model.alg.out choice S)) (lastCapsule D) <
      capsuleVolume D (qRegion D) (lastCapsule D) - tripodProviders.h x*((ℓ:ℝ)+9)/1000

/-- The conductor bound suffices on every sufficiently high rational point of
the compact set, uniformly throughout its nonempty selection window. -/
theorem eventually_lastCapsule_shortfall_of_conductor :
    ∃ H : ℝ, ∀ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 → H < tripodProviders.h x →
      7*(logDiff x+logCond x) ≤ 9*htCan x →
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ ℓ (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          LastCapsuleShortfall x ℓ (thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core) := by
  let C := QuadraticLegendre.compact
  let P := tripodProviders
  let arch := Real.log Real.pi + Real.log 2/2
  obtain ⟨Hs, select⟩ := exists_selectedPrime_eventually C 1
  obtain ⟨Ha, admit⟩ := selectedPrimeAdmissible_eventually C 1
  obtain ⟨Hq, hq⟩ := selectedHeightOther_sublinear C 1 (1/100) (by norm_num)
  obtain ⟨Hm, hm⟩ := shellMass_sublinear_tripod 1 (t := 1/100) (by norm_num)
  obtain ⟨Hg, hg⟩ := orbitGainBound_sublinear_selected 1 (t := 1/2000) (by norm_num)
  obtain ⟨c, hc⟩ := (legendreHeight P C).2
  let H₀ := max (max Hs (max Ha Hq)) (max (max Hm Hg) (max 16000000 (1000*(9*c/7+arch))))
  refine ⟨H₀, fun x hx hd hH hcond => ?_⟩
  have hbds : Hs < P.h x ∧ Ha < P.h x ∧ Hq < P.h x ∧ Hm < P.h x ∧
      Hg < P.h x ∧ 16000000 < P.h x ∧ 1000*(9*c/7+arch) < P.h x := by simpa [H₀,max_lt_iff,and_assoc,P] using hH
  obtain ⟨hs,ha,hq₀,hm₀,hg₀,hhigh,herr⟩ := hbds
  have hx' : x ∈ C.set ∩ ptLE 1 := ⟨hx,hd.le⟩
  refine ⟨select x hx' hs, fun ℓ s => ?_⟩
  let A := admit x hx' ha ℓ s
  let D := thetaDataOf P x s.prime A.seven A.sl2 A.nondiv A.bad A.core
  refine ⟨A, ?_⟩
  have hℓ : 4000 ≤ ℓ := by
    have hsq : (4000:ℝ)^2 ≤ P.h x := by linarith only [hhigh]
    have h := (le_abs_self (4000:ℝ)).trans ((Real.abs_le_sqrt hsq).trans s.lower)
    exact_mod_cast h
  have hpos : 0 < P.h x := lt_trans (by norm_num : (0:ℝ)<16000000) hhigh
  have hQ : 99*P.h x/100 ≤ D.qPilot.logQ := by
    have he := (P.curve x).logQ_eq (P.arith x) (P.tate x) s.prime A.seven (P.modRep x ℓ s.prime)
      A.sl2 A.nondiv A.bad A.core
    change D.qPilot.logQ = (P.localData x).heightOther 2 ℓ at he
    rw [he]
    have hk := hq x hx' hq₀ ℓ s
    linarith only [hk]
  have hM := (abs_le.mp (hm x hx'.2 hm₀ ℓ s A.seven A.sl2 A.nondiv A.bad A.core)).2
  change (∑ p ∈ shellPrimes D, primeShellMass D p) - (logDiff x + logCond x) ≤ (1/100)*P.h x at hM
  have hcan : htCan x ≤ (1/6)*P.h x+c := hc x hx
  have hcap := lastCapsule_shortfall D hpos (by omega : 100 ≤ ℓ) hQ (by dsimp only [arch] at herr; linarith only [hM,hcond,hcan,herr,hpos])
  constructor
  · intro U hU hsub
    have he := thetaHull_region_eq_of_rhsLit_eq D (rhsLit_eq_rhs_of_rational_j D
      (thetaData_rational_j_of_degree_one P x hd s.prime A.seven A.sl2 A.nondiv A.bad A.core))
    let i := lastCapsule D
    let labels := InitialThetaData.distinguished (nC D)
    have hle : U i ≤ hullOf D (thetaImage D labels) i := by
      intro t
      change (U i).region t ⊆ (D.rhsData.thetaHull i).region t
      rw [← he]
      exact hsub i t
    have hup := capsuleVolume_mono D hU (isAdmissible_hullOf D _ (thetaImage_isAdmissible D labels)) i hle
    change capsuleVolume D U i ≤ capsuleVolume D D.rhsData.thetaHull i at hup
    rw [capsuleVolume_designated] at hup
    have hgain := (capsuleOrbitGain_le D i).trans (hg x hx'.2 hg₀ ℓ s A.seven A.sl2 A.nondiv A.bad A.core)
    rw [capsuleVolume_qRegion]
    change capsuleOutputBound D i < -D.qPilot.absLogQ - P.h x*((ℓ:ℝ)+9)/1000 at hcap
    change _ ≤ (1/2000 : ℝ)*P.h x*((ℓ:ℝ)+9) at hgain
    have hmiss : capsuleVolume D U i < -D.qPilot.absLogQ - P.h x*((ℓ:ℝ)+9)/2000 := by
      linarith only [hup,hcap,hgain]
    exact ⟨hmiss, positive_capsule_of_shortfall D U hpos hℓ
      (thetaData_logQ_le_height P x s.prime A.seven A.sl2 A.nondiv A.bad A.core) hmiss⟩
  intro L K a b B choice S
  let out := K.transport a b (K.toLatticeKummer.model.alg.out choice S)
  have hlim := (transported_capsule_profile_iff D K a b choice (capsuleVolume D out)).mp ⟨S,fun _ => rfl⟩
  rw [capsuleVolume_qRegion]
  exact (hlim (lastCapsule D)).trans_lt hcap

/-- There are rational points of unbounded height on one compact set for which
every prime in the nonempty selection window admits genuine data. On those data
the final capsule falls short even after summing all places. The estimate holds
for the full all-label hull and, with a larger margin, for every transported output. -/
theorem unbounded_global_lastCapsule_shortfall (H : ℝ) :
    ∃ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 ∧ H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ ℓ (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          LastCapsuleShortfall x ℓ D := by
  obtain ⟨H₀, h₀⟩ := eventually_lastCapsule_shortfall_of_conductor
  obtain ⟨x,hx,hd,hh,hcond⟩ := unbounded_seventhPower_conductor (max H H₀)
  exact ⟨x,hx,hd,(le_max_left _ _).trans_lt hh,h₀ x hx hd ((le_max_right _ _).trans_lt hh) hcond⟩

end
end MochizukiABC
