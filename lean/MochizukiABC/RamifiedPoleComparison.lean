import MochizukiABC.LocalPoleComparison
import MochizukiABC.DifferentShell
import Iut.Tower.StepIII

namespace MochizukiABC

open Iut Iut.LocalTheory NumberField

/-- The normalized tame ramification contribution of a rational prime in the
tripodal field. The definition uses only the base field and its finite places. -/
noncomputable def fiberRamificationMass (T : Type*) [Field T] [NumberField T] (p : Nat.Primes) : ℝ :=
  ∑ v : Fiber T (.finite p), weight T (.finite p) v *
    ((1 - (ramIdx T (fiberPlace T v) : ℝ)⁻¹) * Real.log p)

/-- At a tame place the different exponent is e−1. This uses both the
lower bound from the different and Serre's upper bound at residue exponent zero. -/
theorem ordDifferent_add_one_eq_ramIdx_of_tame {T : Type*} [Field T] [NumberField T]
    (w : FinitePlace T) (ht : ¬ residueChar w ∣ ramIdx T w) :
    ordDifferent T w + 1 = ramIdx T w := by
  have hu := ordDifferent_add_one_le_of_not_dvd w (n := 0) (by simpa using ht)
  have hl := ramIdx_sub_one_le_ordAt_different w
  rw [← ordDifferent_eq_ordAt] at hl
  have he := ramIdx_pos' w
  omega

/-- At each prime above the degree cutoff this gain equals the full local
contribution to the normalized logarithmic different. The norm factors are
those of the prime ideals of the tripodal field. -/
theorem fiberRamificationMass_eq_different (T : Type*) [Field T] [NumberField T] (p : Nat.Primes)
    (hp : Module.finrank ℚ T < (p : ℕ)) :
    fiberRamificationMass T p =
      (∑ v : Fiber T (.finite p), let w := fiberPlace T v
        (ordDifferent T w : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) /
      Module.finrank ℚ T := by
  rw [fiberRamificationMass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  let w := fiberPlace T v
  have hwp := residueChar_fiberPlace T v
  have hnot : ¬ residueChar w ∣ ramIdx T w := by
    rw [show residueChar w = p from hwp]
    exact Nat.not_dvd_of_pos_of_lt (ramIdx_pos' w) ((ramIdx_le_finrank w).trans_lt hp)
  have he0 : (ramIdx T w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  have he : (ordDifferent T w : ℝ) + 1 = ramIdx T w := by
    exact_mod_cast ordDifferent_add_one_eq_ramIdx_of_tame w hnot
  rw [weight_finite_eq]
  change placeWeight T w * _ = (ordDifferent T w : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) / _
  rw [absNorm_eq_pow_residueChar, Nat.cast_pow, Real.log_pow, show residueChar w = p from hwp,
    placeWeight, localDeg, Nat.cast_mul]
  change _ * ((1-(ramIdx T w : ℝ)⁻¹)*Real.log p) = _
  rw [show (ordDifferent T w : ℝ) = ramIdx T w - 1 by linarith only [he]]
  field_simp

/-- Beyond the bounded-degree cutoff the designated shell sees the full
ramification contribution, including fibers disjoint from the Tate divisor. -/
theorem fiberRamificationMass_le_shellMass (D : InitialThetaData.{0}) (p : Nat.Primes)
    (hp : Module.finrank ℚ (↥D.tripodalField) + 2 ≤ (p : ℕ)) :
    fiberRamificationMass (↥D.tripodalField) p ≤ primeShellMass D p := by
  let T := ↥D.tripodalField
  let r (w : FinitePlace D.Fmod) := LocalConstruct.logShellRadius (D.V.sectFin w) p * Real.log p
  calc
    _ ≤ ∑ v : Fiber T (.finite p), weight T (.finite p) v * r (placeUnder (fiberPlace T v)) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
      exact mul_le_mul_of_nonneg_right
        (logShellRadius_ge_tripodal D _ (residueChar_fiberPlace T v) hp) (Real.log_natCast_nonneg _)
    _ = _ := sum_weight_placeUnder (K := T) p r

/-- Disjoint good-reduction fibers contribute in addition to the signed
bad-place bound. The set of rational primes may be chosen before computing
the torsion-field shell support. -/
theorem finiteGaussian_le_localPoleBalance_sub_ramification (D : InitialThetaData.{0}) {u : ℝ}
    (hu : 0 < u) (hul : u ≤ D.ℓ) (S : Finset Nat.Primes)
    (hgood : ∀ p ∈ S, badPrimeLogWeight D p = 0)
    (hlarge : ∀ p ∈ S, Module.finrank ℚ (↥D.tripodalField) + 2 ≤ (p : ℕ)) :
    (((D.ℓ:ℝ)+1-12/D.ℓ)*D.qPilot.logQ)/24 -
      ((D.ℓ:ℝ)+5)/4 * ∑ p ∈ shellPrimes D, primeShellMass D p ≤
      ((D.ℓ:ℝ)+1-12/D.ℓ)/24 * localPoleBalance D u -
      ((D.ℓ:ℝ)+5)/4 * ∑ p ∈ S, fiberRamificationMass (↥D.tripodalField) p := by
  classical
  let k := (D.ℓ:ℝ)+1-12/D.ℓ
  let a := (D.ℓ:ℝ)+5
  let c (p : Nat.Primes) := max (Real.log p) (Real.log u-Real.log 2) *
    (badPrimeLogWeight D p / Real.log p)
  let r := fiberRamificationMass (↥D.tripodalField)
  let U := shellPrimes D ∪ S
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcg {p : Nat.Primes} (h : p ∈ S) : c p = 0 := by simp [c,hgood p h]
  have hloc (p : Nat.Primes) : k * c p + (if p ∈ S then a * r p else 0) ≤ a * primeShellMass D p := by
    by_cases hp : p ∈ S
    · rw [if_pos hp,hcg hp,mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_left (fiberRamificationMass_le_shellMass D p (hlarge p hp)) ha
    · rw [if_neg hp,add_zero]
      exact scaled_badPrime_le_shellMass D p hu hul
  have hS : U.filter (fun p => p ∈ S) = S := by ext p; simp [U]
  have hsum := Finset.sum_le_sum (s := U) (fun p _ => hloc p)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hS, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hcU : ∑ p ∈ shellPrimes D, c p = ∑ p ∈ U, c p := by
    apply Finset.sum_subset (Finset.subset_union_left (s₂ := S))
    intro p hp hn
    exact hcg ((Finset.mem_union.mp hp).resolve_left hn)
  have hMU : ∑ p ∈ shellPrimes D, primeShellMass D p = ∑ p ∈ U, primeShellMass D p :=
    Finset.sum_subset (Finset.subset_union_left (s₂ := S)) fun p _ hn => primeShellMass_eq_zero_outside D hn
  rw [←hcU,←hMU] at hsum
  rw [localPoleBalance_eq]
  change k*D.qPilot.logQ/24 - a/4 * _ ≤
    k/24 * (D.qPilot.logQ - 6*∑ p ∈ shellPrimes D, c p) - a/4 * ∑ p ∈ S, r p
  linarith only [hsum]

/-- An explicit test involving only the bad-place sum and the tripodal
ramification at disjoint good fibers gives exact pilot recovery. -/
theorem exactComparison_of_poleBalance_and_ramification (D : InitialThetaData.{0}) {u : ℝ}
    (hu : 0 < u) (hul : u ≤ D.ℓ) (S : Finset Nat.Primes)
    (hgood : ∀ p ∈ S, badPrimeLogWeight D p = 0)
    (hlarge : ∀ p ∈ S, Module.finrank ℚ (↥D.tripodalField) + 2 ≤ (p : ℕ))
    (h : ((D.ℓ:ℝ)+1-12/D.ℓ) * localPoleBalance D u ≤
      6*((D.ℓ:ℝ)+5) * ∑ p ∈ S, fiberRamificationMass (↥D.tripodalField) p) :
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  apply exactComparison_of_finite_gaussian
  linarith only [finiteGaussian_le_localPoleBalance_sub_ramification D hu hul S hgood hlarge,h]

end MochizukiABC
