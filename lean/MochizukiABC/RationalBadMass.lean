import MochizukiABC.LargeAuxiliaryShell
import MochizukiABC.RationalLegendre

namespace MochizukiABC

open Iut Iut.Tripod Iut.LocalTheory NumberField

/-- Each whole bad fiber contributes log p to the conductor weight at p. -/
theorem badPrimeLogWeight_of_full_fibers (D : InitialThetaData.{0}) (T : Finset ℕ)
    (hbad : ∀ w : FinitePlace D.Fmod, w ∈ D.VBad ↔ residueChar w ∈ T) (p : Nat.Primes) :
    badPrimeLogWeight D p = if (p : ℕ) ∈ T then Real.log p else 0 := by
  classical
  unfold badPrimeLogWeight
  have hlog (v : Fiber D.Fmod (.finite p)) : badLog D (fiberPlace D.Fmod v) =
      if (p : ℕ) ∈ T then Real.log p else 0 := by
    simp only [badLog,hbad,residueChar_fiberPlace]
  simp_rw [hlog]
  rw [← Finset.sum_mul,weight_sum_one,one_mul]

/-- If the bad locus consists of whole rational-prime fibers, summing the bad
weights reduces to an unweighted sum over their residue characteristics. -/
private theorem sum_badPlaceMass_of_full_fibers (D : InitialThetaData.{0}) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) (hbad : ∀ w : FinitePlace D.Fmod, w ∈ D.VBad ↔ residueChar w ∈ T)
    (g : ℕ → ℝ) :
    ∑ p ∈ shellPrimes D, g p * (badPrimeLogWeight D p / Real.log p) = ∑ p ∈ T, g p := by
  classical
  have hsub {p : Nat.Primes} (hp : (p : ℕ) ∈ T) : p ∈ shellPrimes D := by
    have hex : Nonempty (Fiber D.Fmod (.finite p)) := by
      by_contra h
      haveI := not_nonempty_iff.mp h
      simpa using weight_sum_one D.Fmod (.finite p)
    obtain ⟨v⟩ := hex
    let w := fiberPlace D.Fmod v
    have hwp : residueChar w = p := residueChar_fiberPlace D.Fmod v
    have hprime := bad_prime_mem_shellPrimes D ((hbad w).mpr (hwp ▸ hp))
    exact (Subtype.ext hwp : (⟨residueChar w, residueChar_prime w⟩ : Nat.Primes) = p) ▸ hprime
  have hset : (shellPrimes D).filter (fun p : Nat.Primes => (p : ℕ) ∈ T) = T.subtype Nat.Prime := by
    ext p
    rw [Finset.mem_filter]
    exact (and_iff_right_of_imp hsub).trans Finset.mem_subtype.symm
  calc
    _ = ∑ p ∈ shellPrimes D, if (p : ℕ) ∈ T then g p else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [badPrimeLogWeight_of_full_fibers D T hbad]
      split_ifs <;> simp [(Real.log_pos (by exact_mod_cast p.2.one_lt : (1:ℝ) < p)).ne']
    _ = _ := by
      rw [← Finset.sum_filter,hset]
      exact Finset.sum_subtype_of_mem _ hT

variable (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
local notation "x" => triplePoint a b ha hb
include hab

/-- The bad locus on the moduli field consists of all places over the retained
odd prime divisors of ab(a+b). -/
theorem rationalThetaData_badMod_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    ∀ w : FinitePlace D.Fmod, w ∈ D.VBad ↔ residueChar w ∈ triplePrimes a b ℓ := by
  letI := legendre_isElliptic_triple a b ha hb
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  have hfull (w : FinitePlace D.F) : w ∈ badPlacesOver D.F D.E D.VBad ↔
      HasMultiplicativeReductionAt D.E w ∧ residueChar w ≠ 2 ∧ residueChar w ≠ D.ℓ :=
    Set.ext_iff.mp ((P.curve x).badPlacesOver_VBadOf (P.arith x)) w
  have hj := rational_legendre_j_cast P ha hb hℓ h7 hsl hP2 hP5 hcore
  change ∀ w : FinitePlace D.Fmod, w ∈ D.VBad ↔ residueChar w ∈ triplePrimes a b ℓ
  intro w
  obtain ⟨z,hz⟩ := Iut.FinitePlace.exists_liesOver (K := D.F) w
  have hz' := badPlacesOver_iff_triplePrimes D ha hb hab hj hfull z
  rw [residueChar_eq_of_liesOver hz] at hz'
  refine ⟨fun hw => hz'.mp ⟨w,hw,hz⟩, fun h => ?_⟩
  obtain ⟨u,hu,hzu⟩ := hz'.mpr h
  exact ((eq_placeUnder_of_liesOver hzu).trans (eq_placeUnder_of_liesOver hz).symm) ▸ hu

/-- Each retained prime contributes exactly one to the bad-place mass of the
primitive triple, with no multiplicity factor. -/
theorem rationalThetaData_badPlaceMass {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    badPlaceMass D = ((triplePrimes a b ℓ).card : ℝ) := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  have hpr : ∀ p ∈ triplePrimes a b ℓ, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  simpa only [badPlaceMass,one_mul,Finset.sum_const, nsmul_eq_mul, mul_one] using
    sum_badPlaceMass_of_full_fibers D (triplePrimes a b ℓ) hpr
      (rationalThetaData_badMod_iff P ha hb hab hℓ h7 hsl hP2 hP5 hcore) (fun _ => 1)

/-- Every retained prime contributes the larger of its truncated conductor
term and its logarithmic auxiliary-prime term. -/
theorem rationalThetaData_shellMass_ge_prime_max {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    ∑ p ∈ triplePrimes a b ℓ, max ((1 - (ℓ : ℝ)⁻¹) * Real.log p)
        (Real.log ℓ - Real.log p / p) ≤ ∑ p ∈ shellPrimes D, primeShellMass D p := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  let g (p : ℕ) := max ((1 - (ℓ : ℝ)⁻¹) * Real.log p) (Real.log ℓ - Real.log p / p)
  have hpr : ∀ p ∈ triplePrimes a b ℓ, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  change ∑ p ∈ triplePrimes a b ℓ, g p ≤ _
  rw [← sum_badPlaceMass_of_full_fibers D (triplePrimes a b ℓ) hpr
    (rationalThetaData_badMod_iff P ha hb hab hℓ h7 hsl hP2 hP5 hcore) g]
  refine Finset.sum_le_sum fun p _ => ?_
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have heq : g p = max (1 - (ℓ : ℝ)⁻¹) (Real.log ℓ / Real.log p - (p : ℝ)⁻¹) * Real.log p := by
    rw [max_mul_of_nonneg _ _ hlog.le]
    dsimp only [g]
    congr 1
    field_simp
  rw [heq,mul_assoc,mul_div_cancel₀ _ hlog.ne']
  exact badPrimeLogWeight_mul_max_le_shellMass D p

/-- Sum any uniform lower bound on each retained bad fiber, with its
rational prime weight. -/
theorem rationalThetaData_shellMass_ge_local {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (r : ℕ → ℝ)
    (hlocal : let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
      ∀ p : Nat.Primes, (p : ℕ) ∈ triplePrimes a b ℓ → ∀ w : FinitePlace D.Kt,
        residueChar w = p → IsBadK D w → r p ≤ LocalConstruct.logShellRadius w p) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    ∑ p ∈ triplePrimes a b ℓ, r p * Real.log p ≤
      ∑ p ∈ shellPrimes D, primeShellMass D p := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  let T := triplePrimes a b ℓ
  have hbad := rationalThetaData_badMod_iff P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  have hpr (p) (hp : p ∈ T) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  change ∑ p ∈ T, r p * Real.log p ≤ _
  rw [← sum_badPlaceMass_of_full_fibers D T hpr hbad (fun p => r p * Real.log p)]
  refine Finset.sum_le_sum fun p _ => ?_
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  rw [mul_assoc, mul_div_cancel₀ _ hlog.ne']
  unfold badPrimeLogWeight primeShellMass
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight_pos D.Fmod _ v).le
  let q := fiberPlace D.Fmod v
  let w := sectPlace D.placeSect v
  have hw : residueChar w = p := residueChar_sectPlace D.placeSect v
  have hq : residueChar q = p := residueChar_fiberPlace D.Fmod v
  change r p * badLog D q ≤ LocalConstruct.logShellRadius w p * Real.log p
  by_cases h : q ∈ D.VBad
  · rw [badLog, if_pos h, hq]
    have hp : (p : ℕ) ∈ T := hq ▸ (hbad q).mp h
    exact mul_le_mul_of_nonneg_right (hlocal p hp w hw ⟨q,h,D.V.sectFin_liesOver q⟩) hlog.le
  · rw [badLog, if_neg h, mul_zero]
    exact mul_nonneg (logShellRadius_nonneg hw) hlog.le

/-- Retain a chosen term of the local logarithm at each bad rational prime.
The choice of exponent can vary from prime to prime. -/
theorem rationalThetaData_shellMass_ge_terms {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (j : ℕ → ℕ) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    ∑ p ∈ triplePrimes a b ℓ, (1 + (j p : ℝ) - (p : ℝ) ^ j p / ℓ) * Real.log p ≤
      ∑ p ∈ shellPrimes D, primeShellMass D p := by
  apply rationalThetaData_shellMass_ge_local P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  intro D p hp w hw hb
  exact logShellRadius_ge_prime_power_term w hw hℓ (by omega)
    (Finset.mem_filter.mp hp).2.2 (ell_dvd_ramIdx_of_bad _ hb) (j p)

end MochizukiABC
