import MochizukiABC.ShellHeight

namespace MochizukiABC

open Iut Iut.Tripod Iut.LocalTheory NumberField
open scoped Classical

/-- At a rational prime the shell excess over the normalized different is supported
on ramification indices greater than p−2. R4 bounds it uniformly on the section. -/
theorem primeShellMass_le_logDK {D : InitialThetaData.{0}} (TA : TowerArithmetic D) (p : Nat.Primes) :
    primeShellMass D p ≤ D.logDK p + 4 * D.invariants.lmod * D.invariants.ι p := by
  let C := 4 * D.invariants.lmod * D.invariants.ι p
  have hloc (w : FinitePlace D.Kt) (hw : residueChar w = p) :
      LocalConstruct.logShellRadius w p * Real.log p ≤ differentExponent D.Kt w * Real.log p + C := by
    have hrad := (logShellRadius_bounds w hw).2
    have hdiff := LocalConstruct.one_add_ordp_two_le w
    rw [LocalConstruct.ordp_two, hw] at hdiff
    have hsum : (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w)) * Real.log p ≤ C := by
      apply le_trans _ (TA.ramTerm_le p w hw)
      split_ifs with he
      · exact logLatticeA_add_B_le p.2.two_le (ramIdx_pos' w)
      · have hp : (p : ℕ) ≠ 2 := by
          have := ramIdx_pos' w
          omega
        rw [logLatticeA_add_B_eq_zero hp (ramIdx_pos' w) (le_of_not_gt he), zero_mul]
    have hh : LocalConstruct.logShellRadius w p ≤ differentExponent D.Kt w +
        (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w)) := by
      linarith only [hrad, hdiff]
    linarith only [mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg (p:ℕ)), hsum]
  rw [primeShellMass, D.logDK_sect]
  change _ ≤ _ + C
  have hweight : (∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v * C) = C := by
    rw [← Finset.sum_mul, weight_sum_one, one_mul]
  rw [← hweight, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  have h := mul_le_mul_of_nonneg_left
    (hloc (sectPlace D.placeSect v) (residueChar_sectPlace D.placeSect v)) (weight_pos D.Fmod _ v).le
  simpa only [mul_add, mul_assoc] using h

/-- The coefficient-one shell bound before estimating the size of the
distinguished prime support in IUT IV, §1. -/
theorem shellMass_le_differentAndConductor_support {D : InitialThetaData.{0}} (TA : TowerArithmetic D) :
    ∑ p ∈ shellPrimes D, primeShellMass D p ≤
      logDifferentDeg ↥D.tripodalField + D.logConductorDeg + 2 * Real.log D.ℓ + 21 +
        4 * (D.invariants.lmod * D.invariants.logSle) := by
  let f := fun p : ℕ => D.logDK p + 4 * D.invariants.lmod * D.invariants.ι p
  have hL : 0 ≤ D.invariants.lmod := by
    change 0 ≤ Real.log (((552960 * D.dmod : ℕ):ℝ) * D.ℓ)
    rw [← Nat.cast_mul]
    exact Real.log_natCast_nonneg _
  have hsub : shellPrimes D ⊆ D.dst.subtype Nat.Prime := by
    intro p hp
    apply Finset.mem_subtype.mpr
    rcases Finset.mem_insert.mp (Finset.mem_subtype.mp hp) with h | h
    · exact h ▸ D.two_mem_dst
    · exact Finset.mem_union_right _ h
  have hsum : ∑ p ∈ shellPrimes D, primeShellMass D p ≤ ∑ p ∈ D.dst, f p := by
    calc _ ≤ ∑ p ∈ shellPrimes D, f p := Finset.sum_le_sum fun p _ => primeShellMass_le_logDK TA p
         _ ≤ ∑ p ∈ D.dst.subtype Nat.Prime, f p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => add_nonneg (D.logDK_nonneg _)
              (mul_nonneg (by positivity) (D.invariants.ι_nonneg _))
         _ = _ := Finset.sum_subtype_of_mem f D.dst_prime
  dsimp only [f] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change _ ≤ _ + 4*(D.invariants.lmod * (∑ p ∈ D.dst, D.invariants.ι p))
  linarith only [hsum,TA.step_ii]

/-- A coefficient-one global upper bound by the tripodal different and conductor.
The remaining term comes from the small-prime counting estimate of IUT IV, §1. -/
theorem shellMass_le_differentAndConductor {D : InitialThetaData.{0}} (TA : TowerArithmetic D) :
    ∑ p ∈ shellPrimes D, primeShellMass D p ≤
      logDifferentDeg ↥D.tripodalField + D.logConductorDeg + 2 * Real.log D.ℓ + 21 +
        6 * ((552960 * (D.dmod:ℝ)) * D.ℓ + primeCountingBoundExplicit.η) := by
  have hsum := shellMass_le_differentAndConductor_support TA
  have hcount := D.invariants.lmod_mul_logSle_le primeCountingBoundExplicit
  change D.invariants.lmod * D.invariants.logSle ≤
    3 / 2 * (((552960 * D.dmod : ℕ):ℝ) * D.ℓ + primeCountingBoundExplicit.η) at hcount
  push_cast at hcount
  linarith only [hsum,hcount]

private theorem selected_upper_error {δ t : ℝ} (hδ : 1 ≤ δ) (ht : 0 < t) (C : ℝ) :
    ∃ H : ℝ, ∀ h > H, ∀ l : ℝ, 0 < l → l ≤ 10*δ*Real.sqrt h*Real.log (2*δ*h) →
      2*Real.log l + C + 6*δ*l ≤ t*h := by
  refine ⟨max (max 1 (((60*δ)^2*(2*δ+4)/(t/2))^4)) (2*C/t), fun h hh l hl hwin => ?_⟩
  have h1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hh.le
  have hpos : 0 < h := lt_of_lt_of_le zero_lt_one h1
  have hδ0 : 0 < δ := zero_lt_one.trans_le hδ
  have hs := epsilonE_le hδ (half_pos ht) (((le_max_right _ _).trans (le_max_left _ _)).trans hh.le) h1
  have hr : 0 < Real.sqrt h := Real.sqrt_pos.2 hpos
  have hlog : 0 ≤ Real.log (2*δ*h) := Real.log_nonneg (by
    have := one_le_mul_of_one_le_of_one_le hδ h1
    linarith only [this])
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hs) hr.le
  rw [mul_assoc (t/2), Real.mul_self_sqrt hpos.le] at hmul
  have hcoef : 8*δ * l ≤ (t/2)*h := by
    apply (mul_le_mul_of_nonneg_left hwin (by positivity : 0 ≤ 8*δ)).trans
    calc _ = 80*δ^2*(Real.log (2*δ*h)*Real.sqrt h) := by ring
         _ ≤ (60*δ)^2*(Real.log (2*δ*h)*Real.sqrt h) :=
            mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg δ]) (mul_nonneg hlog hr.le)
         _ ≤ _ := by linarith only [hmul]
  have hC := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hh.le : 2*C/t ≤ h)
  linarith only [hcoef,hC,Real.log_le_self hl.le,mul_le_mul_of_nonneg_right hδ hl.le]

/-- At every selected prime the excess of the finite shell mass over the
tripodal different and conductor is o(h), uniformly in bounded-degree points. -/
theorem shellMass_upper_sublinear_selected (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      ∑ p ∈ shellPrimes D, primeShellMass D p ≤
        logDifferentDeg ↥D.tripodalField + D.logConductorDeg + t * tripodProviders.h x := by
  by_cases hd : 0 < d
  swap
  · exact ⟨0, fun x hx _ => (hd ((deg_pos x.1).trans_le hx)).elim⟩
  let δ := deltaBound d
  have hδ : 1 ≤ δ := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    dsimp [δ,deltaBound]; linarith only [hd']
  obtain ⟨H, hH⟩ := selected_upper_error hδ ht (21 + 6*primeCountingBoundExplicit.η)
  refine ⟨H, fun x hx hhigh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  have TA : TowerArithmetic D := towerArithmetic_of_towerLocalHyp _ x s.prime h7 hsl hP2 hP5 hcore
    (towerLocalHyp _) torsionDegreeBound_three' torsionDegreeBound_five'
  have hdeg : D.dmod ≤ d := (dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx
  have hℓ : 0 < (ℓ : ℝ) := by exact_mod_cast s.prime.pos
  have hcoeff : 552960*(D.dmod:ℝ) ≤ δ :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg) (by norm_num)
  have hbase := shellMass_le_differentAndConductor TA
  change (∑ p ∈ shellPrimes D, primeShellMass D p) ≤ _ + 2*Real.log ℓ + 21 +
    6*(552960*(D.dmod:ℝ)*ℓ+primeCountingBoundExplicit.η) at hbase
  change (∑ p ∈ shellPrimes D, primeShellMass D p) ≤ _ + t * P.h x
  linarith only [hbase, mul_le_mul_of_nonneg_right hcoeff hℓ.le,
    hH (P.h x) hhigh ℓ hℓ s.upper]

/-- The total finite shell mass and the normalized tripodal different plus conductor
agree up to o(h) for every selected prime, uniformly in bounded-degree points. -/
theorem shellMass_sublinear_selected (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      |(∑ p ∈ shellPrimes D, primeShellMass D p) - (logDifferentDeg ↥D.tripodalField + D.logConductorDeg)| ≤
        t * tripodProviders.h x := by
  let δ := deltaBound d
  let C := smallPrimeAllowance d
  let P := tripodProviders
  obtain ⟨H, hH⟩ := shellMass_upper_sublinear_selected d ht
  refine ⟨max H (max ((2*δ/t)^2) (2*C/t)), fun x hx hh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  have hsq : (2*δ/t)^2 ≤ P.h x := ((le_max_left _ _).trans (le_max_right _ _)).trans hh.le
  have hheight : 0 ≤ P.h x := (sq_nonneg _).trans hsq
  have hC := (div_le_iff₀ ht).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hh.le :
    2*C/t ≤ P.h x)
  have hu := hH x hx ((le_max_left _ _).trans_lt hh) ℓ s h7 hsl hP2 hP5 hcore
  have hdegT : Module.finrank ℚ (↥D.tripodalField) ≤ d := (finrank_tpd P x).le.trans hx
  have hd := differentAndConductor_le_shellMass_add_badPrimes D hdegT
  have hdegF : Module.finrank ℚ D.F ≤ 552960*d :=
    (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
      (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans (Nat.mul_le_mul_left _ hx)
  have hlog : (∑ p ∈ D.badChars.subtype Nat.Prime, Real.log p) ≤ δ * P.h x := by
    have hq := thetaData_logQ_le_height P x s.prime h7 hsl hP2 hP5 hcore
    refine (sum_badChars_log_le D).trans ((mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_right (by dsimp [δ,deltaBound]; exact_mod_cast hdegF) hheight
  have hpos : (0:ℝ) < ℓ := by exact_mod_cast s.prime.pos
  have hwindow : 2*δ/t ≤ ℓ := (le_abs_self _).trans ((Real.abs_le_sqrt hsq).trans s.lower)
  have hcoeff : δ/(ℓ:ℝ) ≤ t/2 := (div_le_iff₀ hpos).mpr (by linarith only [(div_le_iff₀ ht).mp hwindow])
  have hbad := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hpos.le)
  have herr := mul_le_mul_of_nonneg_right hcoeff hheight
  let M := ∑ p ∈ shellPrimes D, primeShellMass D p
  let A := logDifferentDeg (↥D.tripodalField) + D.logConductorDeg
  change M ≤ A + t*P.h x at hu
  change A ≤ M + C + (ℓ:ℝ)⁻¹ * _ at hd
  change |M - A| ≤ _
  apply abs_le.mpr
  constructor
  · rw [div_eq_mul_inv] at herr
    linarith only [hbad, hd, herr, hC]
  · linarith only [hu]

/-- In terms of the tripod point, the leading shell mass is independent of
which prime in the IV window is selected. -/
theorem shellMass_sublinear_tripod (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      |(∑ p ∈ shellPrimes D, primeShellMass D p) - (logDiff x + logCond x)| ≤
        t * tripodProviders.h x := by
  by_cases hd : 0 < d
  swap
  · exact ⟨0, fun x hx _ => (hd ((deg_pos x.1).trans_le hx)).elim⟩
  have hδ : 1 ≤ deltaBound d := by
    have h : (1:ℝ) ≤ d := by exact_mod_cast hd
    unfold deltaBound; linarith only [h]
  obtain ⟨H, hH⟩ := shellMass_sublinear_selected d (half_pos ht)
  obtain ⟨L, hL⟩ := selected_upper_error hδ (half_pos ht) (Real.log 2)
  refine ⟨max (max H L) 0, fun x hx hh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  have hheight : 0 ≤ P.h x := (le_max_right _ _).trans hh.le
  have hboth := abs_le.mp (hH x hx (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hh)
    ℓ s h7 hsl hP2 hP5 hcore)
  have hℓ : 0 < (ℓ:ℝ) := by exact_mod_cast s.prime.pos
  have hsmall := hL _ (((le_max_right _ _).trans (le_max_left _ _)).trans_lt hh) ℓ hℓ s.upper
  have hlog : Real.log (2 * (ℓ:ℝ)) ≤ t/2 * P.h x := by
    rw [Real.log_mul (by norm_num) hℓ.ne']
    linarith only [hsmall, Real.log_natCast_nonneg ℓ,
      mul_nonneg (show 0 ≤ 6*deltaBound d by linarith only [hδ]) hℓ.le]
  have hdiff : logDiff x = logDifferentDeg (↥D.tripodalField) :=
    logDiff_eq x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
  have hlo : D.logConductorDeg ≤ logCond x := logCondGe P x ℓ s.prime h7
  have hhi : logCond x ≤ D.logConductorDeg + Real.log (2*(ℓ:ℝ)) := logCondLe P x ℓ s.prime h7
  let M := ∑ p ∈ shellPrimes D, primeShellMass D p
  change -(t/2 * P.h x) ≤ M - (logDifferentDeg (↥D.tripodalField) + D.logConductorDeg) ∧
    M - (logDifferentDeg (↥D.tripodalField) + D.logConductorDeg) ≤ t/2 * P.h x at hboth
  change |M - (logDiff x + logCond x)| ≤ t * P.h x
  exact abs_le.mpr ⟨by linarith only [hboth.1, hdiff, hhi, hlog],
    by linarith only [hboth.2, hdiff, hlo, mul_nonneg ht.le hheight]⟩

/-- Every prime in the selection window admits a concrete datum on which its
finite shell mass satisfies the height comparison. -/
def AllSelectedHeightShellComparison : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ ℓ
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ),
      ∃ a : AdmissibleLegendrePrime x s.prime,
        let D := thetaDataOf tripodProviders x s.prime a.seven a.sl2 a.nondiv a.bad a.core
        tripodProviders.h x ≤ 6 * (∑ p ∈ shellPrimes D, primeShellMass D p) + t * tripodProviders.h x

/-- A height comparison holding at one selected prime holds at every selected
prime with arbitrarily small relative error. The construction supplies the
admissibility proofs and uses a nonempty selection window in the converse. -/
theorem allSelectedHeightShellComparison_iff :
    AllSelectedHeightShellComparison ↔ SublinearHeightShellComparison := by
  constructor
  · intro hall K d t ht
    obtain ⟨H,hH⟩ := hall K d t ht
    obtain ⟨L,hL⟩ := exists_selectedPrime_eventually K d
    refine ⟨max H L, fun x hx hh => ?_⟩
    obtain ⟨ℓ,s⟩ := hL x hx ((le_max_right _ _).trans_lt hh)
    obtain ⟨a,ha⟩ := hH x hx ((le_max_left _ _).trans_lt hh) ℓ s
    exact ⟨ℓ,s,fun _ _ _ _ _ => ha⟩
  · intro hsome K d t ht
    obtain ⟨H,hH⟩ := hsome K d (t/3) (by positivity)
    obtain ⟨L,hL⟩ := shellMass_sublinear_tripod d (t := t/18) (by positivity)
    obtain ⟨B,hB⟩ := selectedPrimeAdmissible_eventually K d
    refine ⟨max H (max L B), fun x hx hh ℓ s => ?_⟩
    have hhighL := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hh
    have hhighB := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hh
    obtain ⟨k,sk,hk⟩ := hH x hx ((le_max_left _ _).trans_lt hh)
    let b := hB x hx hhighB k sk
    let a := hB x hx hhighB ℓ s
    refine ⟨a, ?_⟩
    let D := thetaDataOf tripodProviders x s.prime a.seven a.sl2 a.nondiv a.bad a.core
    let E := thetaDataOf tripodProviders x sk.prime b.seven b.sl2 b.nondiv b.bad b.core
    let M (X : InitialThetaData.{0}) := ∑ p ∈ shellPrimes X, primeShellMass X p
    let Y := logDiff x + logCond x
    have hE : tripodProviders.h x ≤ 6 * M E + t/3 * tripodProviders.h x :=
      hk b.seven b.sl2 b.nondiv b.bad b.core
    have he : M E - Y ≤ t/18 * tripodProviders.h x :=
      (abs_le.mp (hL x hx.2 hhighL k sk b.seven b.sl2 b.nondiv b.bad b.core)).2
    have hd : -(t/18 * tripodProviders.h x) ≤ M D - Y :=
      (abs_le.mp (hL x hx.2 hhighL ℓ s a.seven a.sl2 a.nondiv a.bad a.core)).1
    change tripodProviders.h x ≤ 6 * M D + t * tripodProviders.h x
    linarith only [hE, he, hd]

end MochizukiABC
