import MochizukiABC.AuxiliaryComparison
import MochizukiABC.RationalBadMass
import MochizukiABC.RationalAdmissibility

namespace MochizukiABC

open Iut Iut.Tripod

variable (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
local notation "x" => triplePoint a b ha hb
include ha hb hab

private theorem exact_of_rational_shell_lower {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) {B : ℝ}
    (hm : let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
          B ≤ ∑ p ∈ shellPrimes D, primeShellMass D p)
    (h : ((ℓ:ℝ)+1-12/ℓ) * (∑ p ∈ triplePrimes a b ℓ,
      (padicValNat p (a*b*(a+b)) : ℝ)*Real.log p) ≤ 3*((ℓ:ℝ)+5) * B) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  apply exactComparison_of_finite_gaussian
  obtain ⟨hq,_⟩ := rationalThetaData_triple_sums P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  change (((ℓ:ℝ)+1-12/ℓ)*D.qPilot.logQ)/24 ≤ ((ℓ:ℝ)+5)/4 * ∑ p ∈ shellPrimes D, primeShellMass D p
  change D.qPilot.logQ = _ at hq
  change _ ≤ ∑ p ∈ shellPrimes D, primeShellMass D p at hm
  rw [hq]
  simp_rw [mul_assoc (2:ℝ)]
  rw [← Finset.mul_sum]
  linarith only [h,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*((ℓ:ℝ)+5))]

/-- The exact Gaussian cost can be tested against the sum of the larger of
the two shell bounds separately at each retained prime. -/
theorem rationalThetaData_exact_of_shell_sum {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore)
    (h : ((ℓ:ℝ)+1-12/ℓ) * (∑ p ∈ triplePrimes a b ℓ,
      (padicValNat p (a*b*(a+b)) : ℝ)*Real.log p) ≤
      3*((ℓ:ℝ)+5) * ∑ p ∈ triplePrimes a b ℓ,
        max ((1-(ℓ:ℝ)⁻¹)*Real.log p) (Real.log ℓ - Real.log p/p)) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) :=
  exact_of_rational_shell_lower P ha hb hab hℓ h7 hsl hP2 hP5 hcore
    (rationalThetaData_shellMass_ge_prime_max P ha hb hab hℓ h7 hsl hP2 hP5 hcore) h

/-- A finite test on a rational triple using one logarithm term per bad
prime. Clearing the factor ℓ leaves integer coefficients of log p. -/
theorem rationalThetaData_exact_of_shell_terms {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (j : ℕ → ℕ)
    (h : ((ℓ:ℝ)+1-12/ℓ) * (∑ p ∈ triplePrimes a b ℓ,
      (padicValNat p (a*b*(a+b)) : ℝ)*Real.log p) ≤
      3*((ℓ:ℝ)+5) * ∑ p ∈ triplePrimes a b ℓ,
        (1 + (j p : ℝ) - (p : ℝ) ^ j p / ℓ) * Real.log p) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) :=
  exact_of_rational_shell_lower P ha hb hab hℓ h7 hsl hP2 hP5 hcore
    (rationalThetaData_shellMass_ge_terms P ha hb hab hℓ h7 hsl hP2 hP5 hcore j) h

omit ha hb hab in
private theorem local_fullCost_le_hybrid (p ℓ v : ℕ) (hp : p.Prime) (h7 : 7 ≤ ℓ)
    (h : v ≤ 3 ∨ 8*p^v ≤ ℓ^3) :
    ((ℓ:ℝ)+1) * ((v:ℝ)*Real.log p) ≤ 3*((ℓ:ℝ)+5) *
      max ((1-(ℓ:ℝ)⁻¹)*Real.log p) (Real.log ℓ - Real.log p/p) := by
  have hℓ : (7:ℝ) ≤ ℓ := by exact_mod_cast h7
  have hℓ' : (0:ℝ) < ℓ := by linarith
  have hpin : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg _
  have hcoef : 0 ≤ (ℓ:ℝ)+1 := by positivity
  rcases h with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    have hv : (v:ℝ) ≤ 3 := by exact_mod_cast h
    have hfactor : (ℓ:ℝ)+1 ≤ (ℓ+5)*(1-(ℓ:ℝ)⁻¹) := by
      field_simp
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hcoef) hlog,
      mul_le_mul_of_nonneg_right hfactor hlog]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have hh : (2:ℝ)^3 * (p:ℝ)^v ≤ (ℓ:ℝ)^3 := by exact_mod_cast h
    have hc := Real.log_le_log (by positivity : 0 < (2:ℝ)^3 * (p:ℝ)^v) hh
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow, Real.log_pow,Real.log_pow] at hc
    have htwo : (p:ℝ) ≤ (2:ℝ)^p := by exact_mod_cast p.lt_two_pow_self.le
    have hlp := Real.log_le_log hpin htwo
    rw [Real.log_pow] at hlp
    have hratio : Real.log p/p ≤ Real.log 2 := (div_le_iff₀ hpin).mpr (by linarith)
    have hval : (v:ℝ)*Real.log p ≤ 3*(Real.log ℓ-Real.log p/p) := by
      push_cast at hc
      linarith only [hc, hratio]
    have hsmall : (ℓ:ℝ)+1 ≤ (ℓ:ℝ)+5 := by
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right hsmall (mul_nonneg (Nat.cast_nonneg v) hlog),
      mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ (ℓ:ℝ)+5)]

/-- Each retained prime may independently use its multiplicity bound of three
or the auxiliary-prime bound on its entire prime-power contribution. -/
theorem rationalThetaData_exact_of_hybrid {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore)
    (h : ∀ p ∈ triplePrimes a b ℓ, padicValNat p (a*b*(a+b)) ≤ 3 ∨
      8*p^(padicValNat p (a*b*(a+b))) ≤ ℓ^3) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  apply rationalThetaData_exact_of_shell_sum P ha hb hab
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))) ?_
  exact local_fullCost_le_hybrid p ℓ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) h7 (h p hp)

private theorem prime_power_le_triple_sum {p : ℕ} (hp : p.Prime) :
    p^(padicValNat p (a*b*(a+b))) ≤ a+b := by
  let v := padicValNat p (a*b*(a+b))
  change p^v ≤ a+b
  by_cases hv : v = 0
  · simpa [hv] using (show 1 ≤ a+b by omega)
  have hpow : IsPrimePow (p^v) := (isPrimePow_nat_iff _).mpr ⟨p,v,hp,Nat.pos_of_ne_zero hv,rfl⟩
  have hd : p^v ∣ a*b*(a+b) := (padicValNat_dvd_iff_le_of_ne_one hp.ne_one (by positivity)).mpr le_rfl
  have hc : (a*b).Coprime (a+b) := (Nat.coprime_self_add_right.mpr hab).mul_left
    (Nat.coprime_add_self_right.mpr hab.symm)
  rcases (hc.isPrimePow_dvd_mul hpow).mp hd with h|h
  · rcases (hab.isPrimePow_dvd_mul hpow).mp h with h|h
    · exact (Nat.le_of_dvd ha h).trans (by omega)
    · exact (Nat.le_of_dvd hb h).trans (by omega)
  · exact Nat.le_of_dvd (by omega) h

/-- Every primitive rational triple satisfies the comparison at every
admissible prime whose cube is at least eight times its sum. -/
theorem rationalThetaData_exact_of_sum_le_aux_cube {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (h : 8*(a+b) ≤ ℓ^3) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  apply rationalThetaData_exact_of_hybrid P ha hb hab
  intro p hp
  exact Or.inr ((Nat.mul_le_mul_left _ (prime_power_le_triple_sum ha hb hab
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).trans h)

/-- The prime-by-prime hybrid test covers the full finite Gaussian degree. -/
theorem rationalThetaData_archShell_le_rhs_of_hybrid {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (h : ∀ p ∈ triplePrimes a b ℓ, padicValNat p (a*b*(a+b)) ≤ 3 ∨
      8*p^(padicValNat p (a*b*(a+b))) ≤ ℓ^3) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    archimedeanShellVolume ℓ ≤ D.rhsData.rhs := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  apply archShell_le_rhs_of_full_gaussian D
  have hloc := Finset.sum_le_sum (s := triplePrimes a b ℓ) (fun p hp =>
    local_fullCost_le_hybrid p ℓ (padicValNat p (a*b*(a+b)))
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) h7 (h p hp))
  rw [← Finset.mul_sum,← Finset.mul_sum] at hloc
  obtain ⟨hq,_⟩ := rationalThetaData_triple_sums P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  change D.qPilot.logQ = _ at hq
  simp_rw [mul_assoc (2:ℝ)] at hq
  rw [← Finset.mul_sum] at hq
  rw [hq]
  have hm := rationalThetaData_shellMass_ge_prime_max P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  change _ ≤ ∑ p ∈ shellPrimes D, primeShellMass D p at hm
  change ((ℓ:ℝ)+1)*_ / 24 ≤ ((ℓ:ℝ)+5)/4 * _
  linarith only [hloc,mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*((ℓ:ℝ)+5))]

/-- In the auxiliary-cube range the last-step bound is already positive before
the marked q-volume is compared with it. -/
theorem rationalThetaData_archShell_le_rhs_of_sum_le_aux_cube {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (h : 8*(a+b) ≤ ℓ^3) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    archimedeanShellVolume ℓ ≤ D.rhsData.rhs := by
  apply rationalThetaData_archShell_le_rhs_of_hybrid P ha hb hab
  intro p hp
  exact Or.inr ((Nat.mul_le_mul_left _ (prime_power_le_triple_sum ha hb hab
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))).trans h)

/-- A lower bound on the finite shell mass can be combined with the archimedean
volume to prove strict positivity of the signed hull. -/
theorem rationalThetaData_rhs_pos_of_shell_lower {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) {B : ℝ}
    (hm : let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
      B ≤ ∑ p ∈ shellPrimes D, primeShellMass D p)
    (h : ((ℓ:ℝ)+1)*(∑ p ∈ triplePrimes a b ℓ, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p) ≤
      3*((ℓ:ℝ)+5)*(Real.log 3 + B) + 3*((ℓ:ℝ)+1)/2*Real.log 2) :
    0 < (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).rhsData.rhs := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  obtain ⟨hq,_⟩ := rationalThetaData_triple_sums P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  change D.qPilot.logQ = _ at hq
  simp_rw [mul_assoc (2:ℝ)] at hq
  rw [← Finset.mul_sum] at hq
  change 0 < D.rhsData.rhs
  rw [rhs_eq_full_gaussian, hq, archimedeanShellVolume]
  change _ ≤ ∑ p ∈ shellPrimes D, primeShellMass D p at hm
  have hp := Real.log_lt_log (by norm_num : (0:ℝ) < 3) Real.pi_gt_three
  change 0 < (((ℓ:ℝ)+5)/4*Real.log Real.pi+((ℓ:ℝ)+1)/8*Real.log 2) +
    ((ℓ:ℝ)+5)/4*(∑ p ∈ shellPrimes D, primeShellMass D p) + _ - ((ℓ:ℝ)+1)*_/24
  linarith only [h, WallEquiv.gap_nonneg D, mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 3*((ℓ:ℝ)+5)),
    mul_lt_mul_of_pos_left hp (by positivity : 0 < 3*((ℓ:ℝ)+5))]

/-- A test for positivity of the signed hull. Replacing π by 3 makes the
logarithmic comparison an integer prime-power certificate and gives a strict margin. -/
theorem rationalThetaData_rhs_pos_of_shell_terms {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (j : ℕ → ℕ)
    (h : ((ℓ:ℝ)+1)*(∑ p ∈ triplePrimes a b ℓ, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p) ≤
      3*((ℓ:ℝ)+5)*(Real.log 3 + ∑ p ∈ triplePrimes a b ℓ,
        (1+(j p:ℝ)-(p:ℝ)^(j p)/ℓ)*Real.log p) + 3*((ℓ:ℝ)+1)/2*Real.log 2) :
    0 < (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).rhsData.rhs := by
  exact rationalThetaData_rhs_pos_of_shell_lower P ha hb hab hℓ h7 hsl hP2 hP5 hcore
    (rationalThetaData_shellMass_ge_terms P ha hb hab hℓ h7 hsl hP2 hP5 hcore j) h

omit ha hb hab

private theorem example_triplePrimes {ℓ : ℕ} (hl : 373 ≤ ℓ) :
    triplePrimes 2 (3^10*109) ℓ = {3,23,109} := by
  have hc : (2:ℕ)+3^10*109=23^5 := by norm_num
  have hf : (2*(3^10*109)*(23^5):ℕ).primeFactors = {2,3,23,109} := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by decide) (by positivity),Nat.primeFactors_mul (by positivity) (by decide),
      Nat.primeFactors_prime_pow (by decide) (by decide), Nat.primeFactors_prime_pow (by decide) (by decide),
      (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 109).primeFactors]
    decide
  unfold triplePrimes
  rw [hc,hf]
  ext p
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem example_triplePrimes_product_lt {ℓ : ℕ} (hl : 373 ≤ ℓ) :
    (∏ p ∈ triplePrimes 2 (3^10*109) ℓ, p)^3 <
      ∏ p ∈ triplePrimes 2 (3^10*109) ℓ, p^padicValNat p (2*(3^10*109)*(2+3^10*109)) := by
  rw [example_triplePrimes hl]
  have val {p n : ℕ} (hp : p ≠ 1) (hd : p^n ∣ 82852996681926)
      (hn : ¬ p^(n+1) ∣ 82852996681926) : padicValNat p 82852996681926 = n := by
    rw [padicValNat_dvd_iff_le_of_ne_one hp (by decide)] at hd hn
    omega
  have h3 := val (p:=3) (n:=10) (by decide) (by decide) (by decide)
  have h23 := val (p:=23) (n:=5) (by decide) (by decide) (by decide)
  have h109 := val (p:=109) (n:=1) (by decide) (by decide) (by decide)
  norm_num [Finset.prod_insert, h3, h23, h109]

/-- For 2 + 3^10 · 109 = 23^5 the Tate logarithm exceeds six times the
conductor at every admissible prime ℓ ≥ 373. The auxiliary shell still
gives the exact comparison and the finite prime-product bound. -/
theorem rationalShellComparison_example {ℓ : ℕ} (hℓ : ℓ.Prime) (hl : 373 ≤ ℓ)
    (A : AdmissibleLegendrePrime (triplePoint 2 (3^10*109) (by decide) (by decide)) hℓ) :
    let pt :=  triplePoint 2 (3^10*109) (by decide) (by decide)
    let D := thetaDataOf tripodProviders pt hℓ A.seven A.sl2 A.nondiv A.bad A.core
    6 * D.logConductorDeg < D.qPilot.logQ ∧ HasPrimeProductBound D 1 ∧
      SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  let ha : 0 < (2:ℕ) := by decide
  let hb : 0 < (3^10*109:ℕ) := by decide
  have hab : (2:ℕ).Coprime (3^10*109) := by decide
  have hprod := example_triplePrimes_product_lt hl
  have hfail := mt (rationalThetaData_tateConductor_iff tripodProviders ha hb hab hℓ A.seven
    A.sl2 A.nondiv A.bad A.core).mp (not_le.mpr hprod)
  have hsize : 8*(2+3^10*109:ℕ) ≤ ℓ^3 :=
    (by decide : 8*(2+3^10*109:ℕ) ≤ 373^3).trans (Nat.pow_le_pow_left hl 3)
  exact ⟨lt_of_not_ge hfail,rationalThetaData_exact_of_sum_le_aux_cube tripodProviders ha hb hab hℓ
    A.seven A.sl2 A.nondiv A.bad A.core hsize⟩

/-- For every sufficiently large prime the example gives an actual admissible
datum with strict Tate–conductor excess and all three exact comparisons. -/
theorem rationalShellComparison_example_eventually :
    let pt :=  triplePoint 2 (3^10*109) (by decide) (by decide)
    ∃ N : ℕ, ∀ ℓ ≥ N, ∀ hℓ : ℓ.Prime, ∃ A : AdmissibleLegendrePrime pt hℓ,
      let D := thetaDataOf tripodProviders pt hℓ A.seven A.sl2 A.nondiv A.bad A.core
      6 * D.logConductorDeg < D.qPilot.logQ ∧ HasPrimeProductBound D 1 ∧
        SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  let ha : 0 < (2:ℕ) := by decide
  let hb : 0 < (3^10*109:ℕ) := by decide
  obtain ⟨N,hN⟩ := triplePoint_admissible_eventually_of_nine_lt ha hb (by decide) (by decide)
  refine ⟨max N 373,fun ℓ hl hℓ => ?_⟩
  obtain ⟨A,_⟩ := hN ℓ ((le_max_left N 373).trans hl) hℓ
  exact ⟨A,rationalShellComparison_example hℓ ((le_max_right N 373).trans hl) A⟩

section NitajExample

private abbrev nitajA := 2^5 * 11^2 * 19^9
private abbrev nitajB := 5^15 * 37^2 * 47

set_option maxRecDepth 4096 in
private theorem nitaj_primes : triplePrimes nitajA nitajB 47 = {3,5,7,11,19,37,743} := by
  have hN : nitajA * nitajB * (nitajA+nitajB) =
      2^5 * 3^7 * 5^15 * 7^11 * 11^2 * 19^9 * 37^2 * 47 * 743 := by decide
  unfold triplePrimes
  rw [hN]
  simp (disch := first | positivity | decide) only [Nat.primeFactors_mul, Nat.primeFactors_prime_pow,
    (by decide : Nat.Prime 47).primeFactors, (by norm_num1 : Nat.Prime 743).primeFactors]
  decide

set_option exponentiation.threshold 1600 in
set_option maxRecDepth 8192 in
/-- Nitaj's second abc–Szpiro example in Table II, at ℓ = 47. Every admissible
datum for this triple at that prime satisfies the designated comparison. -/
theorem rationalShellTerms_nitaj47 :
    let a := 2^5 * 11^2 * 19^9
    let b := 5^15 * 37^2 * 47
    let pt := triplePoint a b (by decide) (by decide)
    ∀ A : AdmissibleLegendrePrime pt (by decide : Nat.Prime 47),
      let D := thetaDataOf tripodProviders pt (by decide : Nat.Prime 47)
        A.seven A.sl2 A.nondiv A.bad A.core
      HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
        Corollary312Variant (concreteVariantData D) := by
  intro a b pt A
  let j (p : ℕ) := if p = 3 then 3 else if p = 5 ∨ p = 7 then 2 else if p = 743 then 0 else 1
  apply rationalThetaData_exact_of_shell_terms tripodProviders (a := nitajA) (b := nitajB)
    (by decide) (by decide) (by decide) (by decide) A.seven A.sl2 A.nondiv A.bad A.core j
  let N := nitajA*nitajB*(nitajA+nitajB)
  have val (p n : ℕ) (hp : p ≠ 1) (hd : p^n ∣ N) (hn : ¬ p^(n+1) ∣ N) :
      padicValNat p N = n := by
    rw [padicValNat_dvd_iff_le_of_ne_one hp (by decide)] at hd hn
    omega
  have certificate : (5:ℝ)^1297 * 7^861 * 19^708 ≤ 3^784 * 11^705 * 37^367 * 743^411 := by
    exact_mod_cast (by decide : (5:ℕ)^1297 * 7^861 * 19^708 ≤ 3^784 * 11^705 * 37^367 * 743^411)
  have hlog := Real.log_le_log (by positivity) certificate
  simp (disch := positivity) only [Real.log_mul, Real.log_pow] at hlog
  rw [nitaj_primes]
  change _ * (∑ p ∈ ({3,5,7,11,19,37,743} : Finset ℕ), (padicValNat p N : ℝ) * Real.log p) ≤ _
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, val 3 7 (by decide) (by decide) (by decide),
    val 5 15 (by decide) (by decide) (by decide), val 7 11 (by decide) (by decide) (by decide),
    val 11 2 (by decide) (by decide) (by decide), val 19 9 (by decide) (by decide) (by decide),
    val 37 2 (by decide) (by decide) (by decide), val 743 1 (by decide) (by decide) (by decide)]
  norm_num [j] at hlog ⊢
  linarith only [hlog]

end NitajExample

end MochizukiABC
