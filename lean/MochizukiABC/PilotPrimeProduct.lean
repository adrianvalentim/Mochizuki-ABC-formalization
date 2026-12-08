import MochizukiABC.ExactRangeSection
import MochizukiABC.HullRationality

namespace MochizukiABC

open Iut Iut.Frobenioid Iut.Wall Iut.WallEquiv Iut.Arakelov NumberField

noncomputable section

/-- For every designated-label choice the archimedean component of the prescribed
comparison divisor is exactly the complex log-shell contribution. -/
theorem pilotComparisonDivisor_arch (D : InitialThetaData.{0})
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (v : InfinitePlace D.Kt) :
    (pilotComparisonDivisor D l).2 v = archimedeanShellVolume D.ℓ := by
  let k := InitialThetaData.distinguished (nC D)
  rw [pilotComparisonDivisor_eq_of_labels D l k]
  change -Real.log 1 - (packetDivisor D (hullOf D (thetaImage D k))).2 v = _
  rw [Real.log_one,neg_zero,zero_sub,packetDivisor_infinite,neg_neg,packetMean]
  have hloc (i : Fin (nC D)) :
      capsulePacketVolumes D (hullOf D (thetaImage D k)) i .infinite = hullPacket D i .infinite := by
    have h := gapHullAt_eq D i .infinite
    change 0 = capsulePacketVolumes D (hullOf D (thetaImage D k)) i .infinite -
      (LocalTheory.vol D.placeSect (nC D)).packetVol i .infinite
        ((hullOf D (vcI D) i).region .infinite) at h
    rw [packetVol_hull_vcI] at h
    linarith only [h]
  simp_rw [hloc]
  rw [archimedeanShellVolume]
  linarith only [logVol_hull_eq_arch_add_primeShellMass D, hullVolume_eq_primeShellMass D]

variable {K : Type*} [Field K] [NumberField K]

/-- Product of the prime ideal norms with the integral orders as exponents. -/
def finiteNormProduct (z : FinitePlace K →₀ ℤ) : ℚ :=
  z.prod fun w a => ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℚ) ^ a

theorem finiteNormProduct_pos (z : FinitePlace K →₀ ℤ) : 0 < finiteNormProduct z :=
  Finset.prod_pos fun w _ => zpow_pos (by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).trans' Nat.zero_lt_one) _

private theorem log_finiteNormProduct (Z : ArithDivZ K) :
    Real.log ((finiteNormProduct Z.1 : ℚ) : ℝ) =
      (castDiv K Z).1.sum fun w a => a * Real.log (primeNorm w) := by
  classical
  change Real.log ((∏ w ∈ Z.1.support, ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℚ) ^ Z.1 w : ℚ) : ℝ) =
    (Z.1.mapRange (fun n : ℤ => (n : ℝ)) (by simp)).sum _
  rw [Finsupp.sum_mapRange_index (by simp), Rat.cast_prod, Real.log_prod (fun w _ =>
    (Rat.cast_ne_zero.mpr (zpow_ne_zero _ (by
      exact_mod_cast (Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)).ne'))))]
  exact Finset.sum_congr rfl fun w _ => by
    rw [Rat.cast_zpow, Real.log_zpow]
    simp [primeNorm]

variable (D : InitialThetaData.{0})

/-- The exponent on exp(Δ) after clearing the finite divisor with m. -/
def pilotPower (m : ℕ) := 8 * m * Module.finrank ℚ D.Kt

/-- The exponent on π after clearing the finite divisor with m. -/
def pilotPiPower (m : ℕ) := 2 * m * Module.finrank ℚ D.Kt * (D.ℓ + 5)

theorem pilotPower_pos {m : ℕ} (hm : 0 < m) : 0 < pilotPower D m :=
  Nat.mul_pos (Nat.mul_pos (by decide) hm) Module.finrank_pos

theorem pilotPiPower_pos {m : ℕ} (hm : 0 < m) : 0 < pilotPiPower D m :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm) Module.finrank_pos) (by omega)

/-- The rational factor includes the exact archimedean correction at 2. -/
def pilotPrimeFactor (m : ℕ) (z : FinitePlace D.Kt →₀ ℤ) : ℚ :=
  (finiteNormProduct z ^ 8 * (2 : ℚ) ^ (m * Module.finrank ℚ D.Kt * (D.ℓ + 1)))⁻¹

theorem pilotPrimeFactor_pos (m : ℕ) (z : FinitePlace D.Kt →₀ ℤ) :
    0 < pilotPrimeFactor D m z := by
  unfold pilotPrimeFactor
  positivity [finiteNormProduct_pos z]

/-- The finite norm of an integral comparison divisor measures the signed
surplus left after the full archimedean contribution is removed. -/
theorem log_finiteNormProduct_comparison
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (m : ℕ) (Z : ArithDivZ D.Kt)
    (hz : castDiv D.Kt Z = m • pilotComparisonDivisor D l) :
    Real.log (finiteNormProduct Z.1 : ℝ) =
      (m : ℝ) * Module.finrank ℚ D.Kt * (-pilotDeficit D - archimedeanShellVolume D.ℓ) := by
  have hi (v : InfinitePlace D.Kt) : (castDiv D.Kt Z).2 v = m * archimedeanShellVolume D.ℓ := by
    rw [hz, Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul, pilotComparisonDivisor_arch]
  have hdeg := congrArg (degArith D.Kt) hz
  rw [map_nsmul, nsmul_eq_mul, degree_pilotComparisonDivisor, degArith_apply,
    ← log_finiteNormProduct] at hdeg
  simp_rw [hi] at hdeg
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at hdeg
  linarith only [hdeg]

/-- An integral multiple of the actual comparison divisor determines the whole
signed pilot deficit by a rational product of prime powers and a power of π. -/
theorem pilotDeficit_primeProduct_of_integral
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (m : ℕ) (Z : ArithDivZ D.Kt)
    (hz : castDiv D.Kt Z = m • pilotComparisonDivisor D l) :
    Real.exp (pilotDeficit D) ^ pilotPower D m =
      (pilotPrimeFactor D m Z.1 : ℝ) / Real.pi ^ pilotPiPower D m := by
  have hdeg := log_finiteNormProduct_comparison D l m Z hz
  rw [archimedeanShellVolume] at hdeg
  apply Real.log_injOn_pos (pow_pos (Real.exp_pos _) _)
    (div_pos (by exact_mod_cast pilotPrimeFactor_pos D m Z.1) (pow_pos Real.pi_pos _))
  rw [Real.log_pow,Real.log_exp,Real.log_div (by exact_mod_cast (pilotPrimeFactor_pos D m Z.1).ne')
    (pow_ne_zero _ Real.pi_ne_zero), Real.log_pow, pilotPrimeFactor,
    Rat.cast_inv, Real.log_inv, Rat.cast_mul, Real.log_mul
      (by exact_mod_cast (pow_pos (finiteNormProduct_pos Z.1) 8).ne')
      (by positivity), Rat.cast_pow,Rat.cast_pow, Real.log_pow, Real.log_pow,
    pilotPower, pilotPiPower]
  push_cast
  linarith only [hdeg]

/-- Positive clearing powers exist on every initial datum and every label family. -/
theorem pilotDeficit_primeProduct (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) :
    ∃ m : ℕ, 0 < m ∧ ∃ Z : ArithDivZ D.Kt,
      castDiv D.Kt Z = m • pilotComparisonDivisor D l ∧
      Real.exp (pilotDeficit D) ^ pilotPower D m =
        (pilotPrimeFactor D m Z.1 : ℝ) / Real.pi ^ pilotPiPower D m := by
  obtain ⟨m,hm,Z,hZ⟩ := exists_integral_multiple_of_rational_finite (pilotComparisonDivisor D l)
    (fun w => by
      obtain ⟨q,hq⟩ := packetDivisor_hull_thetaImage_rat D l w
      refine ⟨((qPilotBundle D).ord w : ℚ) - q,?_⟩
      change ((qPilotBundle D).ord w : ℝ) - (packetDivisor D _).1 w = _
      rw [hq]
      push_cast
      rfl)
  exact ⟨m,hm,Z,hZ,pilotDeficit_primeProduct_of_integral D l m Z hZ⟩

/-- The comparison on this datum is exactly a log-free comparison between a rational
prime product and a positive integral power of π. -/
theorem variant_iff_primeProduct_le (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i)
    {m : ℕ} (hm : 0 < m) (Z : ArithDivZ D.Kt) (hz : castDiv D.Kt Z = m • pilotComparisonDivisor D l) :
    Corollary312Variant (concreteVariantData D) ↔
      (pilotPrimeFactor D m Z.1 : ℝ) ≤ Real.pi ^ pilotPiPower D m := by
  have he := pilotDeficit_primeProduct_of_integral D l m Z hz
  have hp := pilotPower_pos D hm
  have htest : (Real.exp (pilotDeficit D)) ^ pilotPower D m ≤ 1 ↔ pilotDeficit D ≤ 0 := by
    rw [pow_le_one_iff_of_nonneg (Real.exp_pos _).le hp.ne', Real.exp_le_one_iff]
  change D.qPilot.lhs ≤ D.rhsData.rhs ↔ _
  rw [← sub_nonpos, ← pilotDeficit_eq, ← htest, he, div_le_one (pow_pos Real.pi_pos _)]

end

end MochizukiABC
