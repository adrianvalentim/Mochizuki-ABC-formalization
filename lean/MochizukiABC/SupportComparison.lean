import MochizukiABC.FlexibleComparison
import MochizukiABC.PrimeHeights

/-!
# IV height comparison using the distinguished prime support

The global height deduction only needs the contribution from the distinguished
primes below the ramification cutoff to be sublinear in height, together with
the logarithm of the auxiliary prime.
-/

namespace MochizukiABC

open Iut Iut.Tripod

/-- The support contribution in IV, Theorem 1.10 before using a bound on
the total number of primes up to the cutoff. -/
noncomputable def ivSupportCost (D : InitialThetaData.{0}) : ℝ :=
  3 + Real.log D.ℓ + D.invariants.lmod * D.invariants.logSle

/-- Uniformly on high bounded-degree points of a compact set, one prime
controls the reciprocal prime, the distinguished support, the omitted Tate
height and the normalized pilot deficit. -/
def SupportPilotComparison : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        let h := tripodProviders.h x
        let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
        1 / (ℓ : ℝ) ≤ t ∧ ivSupportCost D ≤ t*h ∧ h - D.qPilot.logQ ≤ t*h ∧
          pilotDeficit D ≤ t*h*((ℓ : ℝ)+9)

/-- At one admissible prime the support-sensitive IV estimate has a total
additive error at most 41 times the tolerance times the height. -/
theorem height_le_of_supportPrime {d : ℕ} (x : Pt) (hx : deg x.1 ≤ d)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime x hp) {t : ℝ} (ht : 0 ≤ t)
    (hinv : 1/(ℓ : ℝ) ≤ t)
    (hsupp : let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
      ivSupportCost D ≤ t * tripodProviders.h x)
    (homit : let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
      tripodProviders.h x - D.qPilot.logQ ≤ t * tripodProviders.h x)
    (hdef : let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
      pilotDeficit D ≤ t * tripodProviders.h x * ((ℓ:ℝ)+9)) :
    tripodProviders.h x / 6 ≤ (1+20*(d:ℝ)*t)*(logDiff x+logCond x) +
      41*(t*tripodProviders.h x) := by
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let h := P.h x
  have hκ : 0 ≤ t*h := mul_nonneg ht (P.localData x).height_nonneg
  have TA : TowerArithmetic D := towerArithmetic_of_towerLocalHyp P x hp A.seven A.sl2 A.nondiv
    A.bad A.core (towerLocalHyp P) torsionDegreeBound_three' torsionDegreeBound_five'
  change pilotDeficit D ≤ t*h*((ℓ:ℝ)+9) at hdef
  rw [pilotDeficit_eq] at hdef
  have h110 := D.invariants.theorem110_with_support_error (TA.certificate A.seven)
    TA.localEstimate hκ (sub_le_iff_le_add'.mp hdef)
  change 1/6 * D.qPilot.logQ ≤ (1+20*(D.dmod:ℝ)/ℓ)*(D.invariants.logDtpd+D.invariants.logFtpd) +
    20*(ivSupportCost D+t*h) at h110
  have hm := legendre_mainTerm_le x hx A ht hinv
  change (1+20*(D.dmod:ℝ)/ℓ)*(D.invariants.logDtpd+D.invariants.logFtpd) ≤
    (1+20*(d:ℝ)*t)*(logDiff x+logCond x) at hm
  change ivSupportCost D ≤ t*h at hsupp
  change h - D.qPilot.logQ ≤ t*h at homit
  change h/6 ≤ _ + 41*(t*h)
  linarith only [h110,hm,hsupp,homit,hκ]

theorem statementII_of_supportPilotComparison (hc : SupportPilotComparison) :
    tripodTheory.StatementII := by
  apply statementII_of_uniform_tateHeight_bound (fun d => 41+20*(d:ℝ)) 0
  · intro d
    exact ⟨by positivity, by linarith⟩
  intro K d t ht
  obtain ⟨H, hH⟩ := hc K d t ht
  refine ⟨H, fun x hx hhigh => ?_⟩
  obtain ⟨_, _, A, hi, hs, ho, hf⟩ := hH x hx hhigh
  have hb := height_le_of_supportPrime x hx.2 A ht.le hi hs ho hf
  have hκ := mul_nonneg ht.le (tripodProviders.localData x).height_nonneg
  change 0 ≤ t * tripodProviders.h x at hκ
  linarith only [hb, mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hκ]

/-- Counting all primes up to the cutoff gives a bound linear in the
auxiliary prime, with a constant depending only on the degree bound. -/
theorem ivSupportCost_le_primeCounting (D : InitialThetaData.{0}) {d : ℕ} (hd : D.dmod ≤ d) :
    ivSupportCost D ≤ (1+2*552960*(d:ℝ))*D.ℓ + (3+2*primeCountingBoundExplicit.η) := by
  have he : (D.invariants.eStar : ℝ) ≤ 552960*(d:ℝ) := by
    rw [D.invariants.eStar_cast]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast D.invariants.emod_le_dmod.trans hd) (by norm_num)
  have hp := D.invariants.lmod_mul_logSle_le primeCountingBoundExplicit
  change D.invariants.lmod*D.invariants.logSle ≤ 3/2*((D.invariants.eStar:ℝ)*D.ℓ+
    primeCountingBoundExplicit.η) at hp
  unfold ivSupportCost
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) D.ℓ), hp,
    Real.log_le_self (Nat.cast_nonneg (α := ℝ) D.ℓ), primeCountingBoundExplicit.one_lt_η,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) D.ℓ)]

theorem supportPilotComparison_of_flexible (hc : FlexiblePilotComparison) : SupportPilotComparison := by
  intro K d t ht
  let R : ℝ := 1+2*552960*(d:ℝ)
  let C := 3+2*primeCountingBoundExplicit.η
  let s := t/(2*R)
  have hR : 1 ≤ R := by dsimp [R]; linarith only [Nat.cast_nonneg (α := ℝ) d]
  have hR0 := zero_lt_one.trans_le hR
  have hs : 0 < s := by dsimp [s]; positivity
  have hsle : s ≤ t := (div_le_iff₀ (by positivity : 0 < 2*R)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left hR ht.le, ht])
  obtain ⟨H, hH⟩ := hc K d s hs
  refine ⟨max H (2*C/t), fun x hx hhigh => ?_⟩
  let P := tripodProviders
  let h := P.h x
  have hu : s*h ≤ t*h := mul_le_mul_of_nonneg_right hsle (P.localData x).height_nonneg
  obtain ⟨ℓ, hp, A, hi, hsize, hom, hdef⟩ := hH x hx ((le_max_left _ _).trans_lt hhigh)
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  have hd : D.dmod ≤ d := (dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx.2
  refine ⟨ℓ, hp, A, hi.trans hsle, ?_, hom.trans hu,
    hdef.trans (mul_le_mul_of_nonneg_right hu (by positivity))⟩
  have hb : ivSupportCost D ≤ R*(ℓ:ℝ)+C := ivSupportCost_le_primeCounting D hd
  have hC := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hhigh.le : 2*C/t ≤ h)
  have hRs : R*s = t/2 := by dsimp [s]; field_simp
  have hsmall := mul_le_mul_of_nonneg_left (show (ℓ:ℝ) ≤ s*h from hsize) hR0.le
  rw [← mul_assoc, hRs] at hsmall
  change ivSupportCost D ≤ t*h
  linarith only [hb, hsmall, hC]

theorem supportPilotComparison_iff_statementII : SupportPilotComparison ↔ tripodTheory.StatementII :=
  ⟨statementII_of_supportPilotComparison,
    fun h => supportPilotComparison_of_flexible (flexiblePilotComparison_iff_statementII.mpr h)⟩

theorem supportPilotComparison_iff_flexible :
    SupportPilotComparison ↔ FlexiblePilotComparison :=
  supportPilotComparison_iff_statementII.trans flexiblePilotComparison_iff_statementII.symm

theorem abc_of_supportPilotComparison (h : SupportPilotComparison) : ABC :=
  abc_iff_classical.mpr (classicalABC_of_statementI (statementI_of_statementII
    (statementII_of_supportPilotComparison h)))

/-- The distinguished support contains each of 2, 3, 5 and the auxiliary prime.
They all lie below the cutoff in IV Theorem 1.10. -/
theorem four_le_logSle (D : InitialThetaData.{0}) (h7 : 7 ≤ D.ℓ) :
    4 ≤ D.invariants.logSle := by
  classical
  let S : Finset ℕ := {2, 3, 5, D.ℓ}
  have hsub : S ⊆ D.invariants.dst :=
    (Finset.subset_union_left (s₂ := D.badChars)).trans Finset.subset_union_left
  have he : 1 ≤ D.invariants.eStar := by
    have h := D.invariants.one_le_emod
    change 1 ≤ 552960 * D.invariants.emod
    omega
  have hcut : D.ℓ ≤ D.invariants.eStar * D.ℓ := Nat.le_mul_of_pos_left _ he
  have hι (p : ℕ) (hp : p ∈ S) : D.invariants.ι p = 1 := by
    have hp' : p ≤ D.ℓ := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      omega
    exact if_pos (hp'.trans hcut)
  have hcard : S.card = 4 := by
    simp [S, show 2 ≠ D.ℓ by omega, show 3 ≠ D.ℓ by omega, show 5 ≠ D.ℓ by omega]
  calc (4:ℝ) = ∑ p ∈ S, (1:ℝ) := by simp [hcard]
       _ = ∑ p ∈ S, D.invariants.ι p := Finset.sum_congr rfl fun p hp => (hι p hp).symm
       _ ≤ D.invariants.logSle := Finset.sum_le_sum_of_subset_of_nonneg hsub
         (fun p _ _ => D.invariants.ι_nonneg p)

/-- The four compulsory distinguished primes give a logarithmic lower bound
for the support cost of every genuine datum at an admissible prime. -/
theorem three_add_five_log_le_ivSupportCost (D : InitialThetaData.{0}) (h7 : 7 ≤ D.ℓ) :
    3+5*Real.log D.ℓ ≤ ivSupportCost D := by
  have he : (1:ℝ) ≤ D.invariants.eStar := by
    rw [D.invariants.eStar_cast]
    have hm : (1:ℝ) ≤ D.invariants.emod := by exact_mod_cast D.invariants.one_le_emod
    linarith only [hm]
  have hlog : 0 ≤ Real.log D.ℓ := Real.log_natCast_nonneg _
  have hℓ : 0 < (D.ℓ:ℝ) := by exact_mod_cast D.prime.ℓ_prime.pos
  have hbase : Real.log D.ℓ ≤ D.invariants.lmod := Real.log_le_log hℓ
    (le_mul_of_one_le_left hℓ.le he)
  have hfour := four_le_logSle D h7
  unfold ivSupportCost
  linarith only [mul_le_mul hbase hfour (by norm_num : (0:ℝ) ≤ 4) (hlog.trans hbase)]

/-- At the exponential threshold giving the unconditional fixed-point comparison,
the support cost already exceeds one sixth of the height. -/
theorem height_div_six_lt_ivSupportCost_of_pointwise_threshold (x : Pt) {ℓ : ℕ}
    {hp : ℓ.Prime} (A : AdmissibleLegendrePrime x hp)
    (h : 1+(deg x.1 : ℝ)*tripodProviders.h x/6 ≤ Real.log ℓ) :
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    tripodProviders.h x/6 < ivSupportCost D := by
  let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
  have hd : (1:ℝ) ≤ deg x.1 := by exact_mod_cast deg_pos x.1
  have hscale := mul_le_mul_of_nonneg_right hd (tripodProviders.localData x).height_nonneg
  change 1*tripodProviders.h x ≤ (deg x.1:ℝ)*tripodProviders.h x at hscale
  have hb : 3+5*Real.log ℓ ≤ ivSupportCost D := three_add_five_log_le_ivSupportCost D A.seven
  change _ < ivSupportCost D
  linarith only [hscale,h,hb,Real.log_natCast_nonneg ℓ]

/-- The sufficient cube bound for a rational triple forces an even stronger
positive proportion of its height to occur in the distinguished support cost. -/
theorem rational_height_lt_ivSupportCost_of_cube_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime (triplePoint a b ha hb) hp)
    (hc : 8*(a+b) ≤ ℓ^3) :
    let x := triplePoint a b ha hb
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    5*tripodProviders.h x/18 < ivSupportCost D := by
  let x := triplePoint a b ha hb
  let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
  have hc' : ((a:ℝ)+b) ≤ (ℓ:ℝ)^3 := by
    exact_mod_cast (show a+b ≤ ℓ^3 by omega)
  have hlog := Real.log_le_log (by positivity : 0 < (a:ℝ)+b) hc'
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hh : tripodProviders.h x ≤ 6*Real.log ((a:ℝ)+b) := triplePoint_height_le _ ha hb
  have hs : 3+5*Real.log ℓ ≤ ivSupportCost D := three_add_five_log_le_ivSupportCost D A.seven
  change _ < ivSupportCost D
  linarith only [hlog, hh, hs]

end MochizukiABC
