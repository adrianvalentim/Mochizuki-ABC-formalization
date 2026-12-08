import MochizukiABC.AuxiliaryComparison
import MochizukiABC.RationalAdmissibility

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall

/-- An explicit threshold for an arbitrary surplus at a fixed point. The
comparison improves as the auxiliary prime increases with the point held fixed. -/
theorem pilotDeficit_le_of_large_legendre_prime (x : Pt) {ℓ : ℕ} {hp : ℓ.Prime}
    (A : AdmissibleLegendrePrime x hp) {B : ℝ} (hB : 0 ≤ B)
    (h : 1 + (deg x.1 : ℝ) * (tripodProviders.h x / 6 + 8*B) ≤ Real.log ℓ) :
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    pilotDeficit D ≤ -B * ((ℓ:ℝ)+9) := by
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let M := ∑ p ∈ shellPrimes D, primeShellMass D p
  have hh : 0 ≤ P.h x := (P.localData x).height_nonneg
  have hd : Module.finrank ℚ D.Fmod ≤ deg x.1 := dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
  have hle := mul_le_mul_of_nonneg_right (show (Module.finrank ℚ D.Fmod : ℝ) ≤ deg x.1 by exact_mod_cast hd)
    (show 0 ≤ P.h x / 6 + 8*B by positivity)
  have hM := log_aux_sub_one_le_finrank_mul_shellMass D
  change Real.log ℓ - 1 ≤ (Module.finrank ℚ D.Fmod : ℝ) * M at hM
  change 1 + (deg x.1 : ℝ) * (P.h x/6 + 8*B) ≤ Real.log ℓ at h
  have hm : P.h x / 6 + 8*B ≤ M := by
    apply le_of_mul_le_mul_left (a := (Module.finrank ℚ D.Fmod : ℝ)) _ (LocalTheory.finrank_pos D.Fmod)
    linarith only [hle,hM,h]
  have hq := thetaData_logQ_le_height P x hp A.seven A.sl2 A.nondiv A.bad A.core
  change D.qPilot.logQ ≤ P.h x at hq
  have hQ : 0 ≤ D.qPilot.logQ := by
    unfold QPilotData.logQ
    exact Finset.sum_nonneg fun v _ => mul_nonneg (mul_nonneg (D.qPilot.weight_pos _ v.2).le
      (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
  have hbudget := mul_le_mul_of_nonneg_left (show D.qPilot.logQ/6 + 8*B ≤ M by linarith only [hm,hq])
    (by positivity : 0 ≤ ((D.ℓ:ℝ)+5)/4)
  have hg := WallEquiv.gap_nonneg D
  rw [gap_eq_processionOrbitGain] at hg
  have hinv := mul_nonneg (by positivity : 0 ≤ 12 / (D.ℓ:ℝ)) hQ
  have harch := archimedeanShellVolume_pos D.ℓ
  unfold archimedeanShellVolume at harch
  change pilotDeficit D ≤ -B * ((D.ℓ:ℝ)+9)
  unfold pilotDeficit
  dsimp only [M] at hbudget
  linarith only [hbudget,hg,hinv,hQ,harch,hB,mul_nonneg (Nat.cast_nonneg D.ℓ) hB]

/-- Whenever the point admits one genuine initial datum, all sufficiently
large primes give genuine data with any prescribed normalized surplus,
exact volume recovery and the rational prime-product bound with base one. -/
theorem eventually_exact_legendre_comparison (x : Pt) {p : ℕ} {hp : p.Prime}
    (a : AdmissibleLegendrePrime x hp) (B : ℝ) (hB : 0 ≤ B) :
    ∃ N : ℕ, ∀ ℓ ≥ N, ∀ hℓ : ℓ.Prime, ∃ A : AdmissibleLegendrePrime x hℓ,
      let D := thetaDataOf tripodProviders x hℓ A.seven A.sl2 A.nondiv A.bad A.core
      pilotDeficit D ≤ -B * ((ℓ:ℝ)+9) ∧ HasPrimeProductBound D 1 ∧
        SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  obtain ⟨N₀,hN₀⟩ := admissibleLegendrePrime_eventually_of_admissible x a
  let T := 1 + (deg x.1 : ℝ) * (tripodProviders.h x / 6 + 8*B)
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp T)
  refine ⟨max N₀ N,fun ℓ hℓ hp => ?_⟩
  obtain ⟨A,_⟩ := hN₀ ℓ ((le_max_left _ _).trans hℓ) hp
  have hcast : (N:ℝ) ≤ ℓ := by exact_mod_cast (le_max_right _ _).trans hℓ
  have hT : T ≤ Real.log ℓ := (Real.le_log_iff_exp_le (by exact_mod_cast hp.pos)).mpr (hN.le.trans hcast)
  refine ⟨A,pilotDeficit_le_of_large_legendre_prime x A hB hT,exactComparison_of_large_legendre_prime x A ?_⟩
  dsimp only [T] at hT
  linarith only [hT,mul_nonneg (Nat.cast_nonneg (deg x.1)) hB]

/-- Every primitive positive triple with sum greater than nine has genuine
data on the entire prime tail, with an arbitrarily large normalized surplus. -/
theorem eventually_exact_comparison_of_primitive_triple {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hc : 9 < a+b)
    (B : ℝ) (hB : 0 ≤ B) :
    let x := triplePoint a b ha hb
    ∃ N : ℕ, ∀ ℓ ≥ N, ∀ hℓ : ℓ.Prime, ∃ A : AdmissibleLegendrePrime x hℓ,
      let D := thetaDataOf tripodProviders x hℓ A.seven A.sl2 A.nondiv A.bad A.core
      pilotDeficit D ≤ -B * ((ℓ:ℝ)+9) ∧ HasPrimeProductBound D 1 ∧
        SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  obtain ⟨L,hL⟩ := triplePoint_admissible_eventually_of_nine_lt ha hb hab hc
  obtain ⟨p,hl,hp⟩ := Nat.exists_infinite_primes L
  exact eventually_exact_legendre_comparison _ (hL p hl hp).1 B hB

end MochizukiABC
