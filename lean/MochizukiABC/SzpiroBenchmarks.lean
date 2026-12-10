import MochizukiABC.RationalTorsionShell

/-! # Signed-hull certificates for two examples from Nitaj’s abc–Szpiro table -/
namespace MochizukiABC

open Iut Iut.Tripod Iut.OrbicurveDataSection NumberField

private theorem exactValuation {N p : ℕ} (hN : N ≠ 0) (hp : p ≠ 1) (n : ℕ)
    (hd : p^n ∣ N) (hn : ¬ p^(n+1) ∣ N) : padicValNat p N = n := by
  rw [padicValNat_dvd_iff_le_of_ne_one hp hN] at hd hn
  omega

section RowFour

private abbrev aFour : ℕ := 19^8 * 43^4 * 149^2
private abbrev bFour : ℕ := 2^15 * 5^23 * 101
private abbrev NFour := aFour*bFour*(aFour+bFour)

set_option maxRecDepth 8192 in
private theorem factorsFour : NFour.primeFactors = {2,3,5,13,19,29,37,43,101,149,911} := by
  have hN : NFour = 2^15 * 3^13 * 5^23 * 13 * 19^8 * 29^2 * 37^6 * 43^4 * 101 * 149^2 * 911 := by decide
  rw [hN]
  simp (disch := first | positivity | decide) only [Nat.primeFactors_mul, Nat.primeFactors_prime_pow,
    (by norm_num1 : Nat.Prime 13).primeFactors,
    (by norm_num1 : Nat.Prime 101).primeFactors,
    (by norm_num1 : Nat.Prime 911).primeFactors]
  decide

private theorem primesFour : triplePrimes aFour bFour 29 = {3,5,13,19,37,43,101,149,911} := by
  unfold triplePrimes
  rw [show (aFour*bFour*(aFour+bFour)).primeFactors = _ from factorsFour]
  decide

private theorem valuationsFour (p n : ℕ) (hp : p ≠ 1) (hd : p^n ∣ NFour)
    (hn : ¬ p^(n+1) ∣ NFour) : padicValNat p NFour = n :=
  exactValuation (by decide : NFour ≠ 0) hp n hd hn

private theorem eligibleFour13 : eligibleTriplePrimes aFour bFour 13 = {5,19,29,37,43,101,149,911} := by
  have raw : triplePrimes aFour bFour 13 = {3,5,19,29,37,43,101,149,911} := by
    unfold triplePrimes
    rw [show (aFour*bFour*(aFour+bFour)).primeFactors = _ from factorsFour]
    decide
  unfold eligibleTriplePrimes
  rw [raw]
  change Finset.filter (fun p => ¬13 ∣ padicValNat p NFour) _ = _
  simp only [Finset.filter_insert, Finset.filter_singleton,
    valuationsFour 3 13 (by decide) (by decide) (by decide),
    valuationsFour 5 23 (by decide) (by decide) (by decide),
    valuationsFour 19 8 (by decide) (by decide) (by decide),
    valuationsFour 29 2 (by decide) (by decide) (by decide),
    valuationsFour 37 6 (by decide) (by decide) (by decide),
    valuationsFour 43 4 (by decide) (by decide) (by decide),
    valuationsFour 101 1 (by decide) (by decide) (by decide),
    valuationsFour 149 2 (by decide) (by decide) (by decide),
    valuationsFour 911 1 (by decide) (by decide) (by decide)]
  decide

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 24000 in
/-- For every admissible datum at 29 on row 4 of Nitaj’s Table II, the
designated signed hull is strictly positive. -/
theorem szpiroRowFour_rhs_pos
    (A : AdmissibleLegendrePrime (triplePoint aFour bFour (by decide) (by decide))
      (by decide : Nat.Prime 29)) :
    0 < (thetaDataOf tripodProviders (triplePoint aFour bFour (by decide) (by decide))
      (by decide : Nat.Prime 29) A.seven A.sl2 A.nondiv A.bad A.core).rhsData.rhs := by
  let j (p : ℕ) := if p = 3 then 4 else if p = 5 then 2 else if p = 13 ∨ p = 19 then 1 else 0
  apply rationalThetaData_rhs_pos_of_square_terms tripodProviders (a := aFour) (b := bFour)
    (by decide) (by decide) (by decide) (by decide) A.seven A.sl2 A.nondiv A.bad A.core j
  have cert : (5:ℝ)^4137 * 19^994 * 37^788 * 43^208 ≤
      2^435 * 3^769 * 13^1461 * 101^679 * 149^372 * 911^679 := by
    exact_mod_cast (by decide : (5:ℕ)^4137 * 19^994 * 37^788 * 43^208 ≤
      2^435 * 3^769 * 13^1461 * 101^679 * 149^372 * 911^679)
  have logs := Real.log_le_log (by positivity) cert
  simp (disch := positivity) only [Real.log_mul, Real.log_pow] at logs
  rw [primesFour]
  change _ * (∑ p ∈ ({3,5,13,19,37,43,101,149,911} : Finset ℕ),
    (padicValNat p NFour : ℝ)*Real.log p) ≤ _
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
    valuationsFour 3 13 (by decide) (by decide) (by decide),
    valuationsFour 5 23 (by decide) (by decide) (by decide),
    valuationsFour 13 1 (by decide) (by decide) (by decide),
    valuationsFour 19 8 (by decide) (by decide) (by decide),
    valuationsFour 37 6 (by decide) (by decide) (by decide),
    valuationsFour 43 4 (by decide) (by decide) (by decide),
    valuationsFour 101 1 (by decide) (by decide) (by decide),
    valuationsFour 149 2 (by decide) (by decide) (by decide),
    valuationsFour 911 1 (by decide) (by decide) (by decide)]
  norm_num [j, squareShellIndex] at logs ⊢
  linarith only [logs]

private noncomputable abbrev curveFour := tripodProviders.curve (triplePoint aFour bFour (by decide) (by decide))

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 8192 in
/-- Every initial datum having the rational invariant of Table II row 4
satisfies the comparison at 13, for any field, twist and marking. -/
theorem szpiroRowFour13_all_fields (D : InitialThetaData.{0})
    [(legendre ((aFour:ℚ)/(aFour+bFour))).IsElliptic]
    (hj : D.E.j = algebraMap ℚ D.F (legendre ((aFour:ℚ)/(aFour+bFour))).j) (hℓ : D.ℓ = 13) :
    0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  let T : Finset ℕ := {3,5,13,19,29,37,43,101,149,911}
  let j (p : ℕ) := if p = 5 then 2 else if p = 3 ∨ p = 13 ∨ p = 19 ∨ p = 29 then 1 else 0
  let k (p : ℕ) := torsionPoleIndex D.ℓ (padicValNat p NFour)
  suffices h : 0 < D.rhsData.rhs - WallEquiv.gap D from ⟨h,(recovery_of_positive_before_gap D h).2⟩
  apply rationalLegendre_positive_of_torsion D (by decide) (by decide) (by decide) hj T
    (by decide) k j (fun p _ => ⟨torsionPoleIndex_pos D.prime.ℓ_prime.pos _,le_rfl⟩)
  have cert : (5:ℝ)^2530 * 19^394 * 37^444 * 43^44 ≤
      2^273 * 3^1404 * 13^1170 * 29^518 * 101^502 * 149^320 * 911^502 := by
    exact_mod_cast (by decide : (5:ℕ)^2530 * 19^394 * 37^444 * 43^44 ≤
      2^273 * 3^1404 * 13^1170 * 29^518 * 101^502 * 149^320 * 911^502)
  have logs := Real.log_le_log (by positivity) cert
  simp (disch := positivity) only [Real.log_mul,Real.log_pow] at logs
  dsimp only [T,k]
  rw [hℓ,eligibleFour13]
  change _ * (∑ p ∈ ({5,19,29,37,43,101,149,911} : Finset ℕ), (padicValNat p NFour:ℝ)*Real.log p) ≤ _
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,
    valuationsFour 3 13 (by decide) (by decide) (by decide),
    valuationsFour 5 23 (by decide) (by decide) (by decide),
    valuationsFour 13 1 (by decide) (by decide) (by decide),
    valuationsFour 19 8 (by decide) (by decide) (by decide),
    valuationsFour 29 2 (by decide) (by decide) (by decide),
    valuationsFour 37 6 (by decide) (by decide) (by decide),
    valuationsFour 43 4 (by decide) (by decide) (by decide),
    valuationsFour 101 1 (by decide) (by decide) (by decide),
    valuationsFour 149 2 (by decide) (by decide) (by decide),
    valuationsFour 911 1 (by decide) (by decide) (by decide)]
  norm_num [j,torsionPoleIndex,Nat.gcd] at logs ⊢
  linarith only [logs]

/-- Row 4 at 13, allowing every marking from Definition 3.1. The strict margin
already occurs before (Ind2), so a modeled input recovers the marked mean. -/
theorem szpiroRowFour13_recovery {M : Set (FinitePlace (fieldOfModuli curveFour.F curveFour.E))}
    (G : IsInitialThetaGlobalData curveFour.F curveFour.E curveFour.Fbar M)
    (A : AdmissiblePrimeData curveFour.F curveFour.E curveFour.Fbar M)
    (O : OrbicurveData curveFour.F curveFour.E curveFour.Fbar M A)
    (L : LocalThetaData curveFour.F curveFour.E curveFour.Fbar M A O) (hℓ : A.ℓ = 13) :
    let D := thetaWithMarking curveFour G A O L
    0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  letI := legendre_isElliptic_triple aFour bFour (by decide) (by decide)
  exact szpiroRowFour13_all_fields _ (triplePoint_curve_j_cast tripodProviders (by decide) (by decide)) hℓ

/-- An actual datum marked just above 19 exists on this curve as soon as its
mod-13 representation over the stabilizing field contains one root-free element. -/
theorem szpiroRowFour13_exists_of_rootFree
    (hg : ∃ g, ∀ c : ZMod 13, ¬ (((tripodProviders.modRep
      (triplePoint aFour bFour (by decide) (by decide)) 13 (by decide)).rep g :
      Matrix (Fin 2) (Fin 2) (ZMod 13)).charpoly.IsRoot c)) :
    ∃ D : InitialThetaData.{0}, D.ℓ = 13 ∧ (∀ v, v ∈ D.VBad ↔ residueChar v = 19) ∧
      0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  let M : Set (FinitePlace (fieldOfModuli curveFour.F curveFour.E)) := {v | residueChar v = 19}
  have hp : 19 ∈ eligibleTriplePrimes aFour bFour 13 := by rw [eligibleFour13]; decide
  obtain ⟨v,hv⟩ := exists_finitePlace_over (fieldOfModuli curveFour.F curveFour.E) (by decide : Nat.Prime 19)
  obtain ⟨G,A,O,L,hℓ⟩ := exists_thetaWithMarking tripodProviders (a := aFour) (b := bFour)
    (by decide) (by decide) (by decide) (by decide : Nat.Prime 13) (by decide) M ⟨v,hv⟩
    (fun _ hv => (show _ = 19 from hv) ▸ hp)
    (eligible_prime_sl2_of_rootFree tripodProviders (by decide) (by decide) (by decide)
      (by decide) (by decide) hp _ hg)
    (triplePoint_hasCore_of_nonexceptional tripodProviders (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
  exact ⟨thetaWithMarking curveFour G A O L,hℓ,fun _ => Iff.rfl,szpiroRowFour13_recovery G A O L hℓ⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
/-- The finite data for the Frobenius test at 53. -/
theorem szpiroRowFour13_frobenius_numbers :
    ((aFour+bFour : ℕ) : ZMod 53) ≠ 0 ∧ (aFour : ZMod 53) = 12 * ((aFour+bFour : ℕ) : ZMod 53) ∧
    1 + ((Finset.univ : Finset (ZMod 53 × ZMod 53)).filter
      (fun z => z.2^2 = z.1*(z.1-1)*(z.1-12))).card = 48 ∧
    ∀ c : ZMod 13, c^2 - 6*c + 53 ≠ 0 := by decide

/-- Fourth powers of Frobenius at 53 on the three torsion modules.
Modulo 13 the coefficient of the original matrix stays nonzero. -/
theorem szpiroRowFour13_frobenius_powers :
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3),
      M.charpoly = Polynomial.X^2-6*Polynomial.X+53 → M^4 = 1) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 5),
      M.charpoly = Polynomial.X^2-6*Polynomial.X+53 → M^4 = 1) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 13),
      M.charpoly = Polynomial.X^2-6*Polynomial.X+53 → M^4 = 4 + 9*M) := by
  have power {p : ℕ} (M : Matrix (Fin 2) (Fin 2) (ZMod p))
      (h : M.charpoly = Polynomial.X^2-6*Polynomial.X+53) : M^4 = 901 - 420*M := by
    have hc := Matrix.aeval_self_charpoly M
    rw [h] at hc
    simp only [map_add,map_sub,map_mul,map_ofNat,Polynomial.aeval_X_pow,Polynomial.aeval_X] at hc
    have h2 : M^2 = 6*M-53 := by linear_combination (norm := noncomm_ring) hc
    have h3 : M^3 = -17*M-318 := by
      calc M^3 = (6*M-53)*M := by rw [pow_succ,h2]
           _ = 6*M^2-53*M := by noncomm_ring
           _ = _ := by rw [h2]; noncomm_ring; norm_num [zsmul_eq_mul,nsmul_eq_mul]
    calc M^4 = (-17*M-318)*M := by rw [pow_succ,h3]
         _ = -17*M^2-318*M := by noncomm_ring
         _ = _ := by rw [h2]; noncomm_ring; norm_num [zsmul_eq_mul,nsmul_eq_mul]
  refine ⟨?_,?_,?_⟩
  all_goals intro M h; rw [power M h]
  · rw [show (901 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 by decide,
      show (420 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 0 by decide,zero_mul,sub_zero]
  · rw [show (901 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 by decide,
      show (420 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 0 by decide,zero_mul,sub_zero]
  · rw [show (901 : Matrix (Fin 2) (Fin 2) (ZMod 13)) = 4 by decide,
      show (420 : Matrix (Fin 2) (Fin 2) (ZMod 13)) = -9 by decide,neg_mul,sub_neg_eq_add]

end RowFour

section RowNine

private abbrev aNine : ℕ := 2^7 * 5^4 * 7^22
private abbrev bNine : ℕ := 19^4 * 37 * 47^4 * 53^6
private abbrev NNine := aNine*bNine*(aNine+bNine)

set_option maxRecDepth 8192 in
private theorem primesNine : triplePrimes aNine bNine 37 = {3,5,7,11,13,19,47,53,191,7829} := by
  have hN : NNine = 2^7 * 3^14 * 5^4 * 7^22 * 11 * 13^9 * 19^4 * 37 * 47^4 * 53^6 * 191 * 7829 := by decide
  unfold triplePrimes
  rw [show aNine*bNine*(aNine+bNine) = _ from hN]
  simp (disch := first | positivity | decide) only [Nat.primeFactors_mul, Nat.primeFactors_prime_pow,
    (by norm_num1 : Nat.Prime 11).primeFactors,
    (by norm_num1 : Nat.Prime 37).primeFactors,
    (by norm_num1 : Nat.Prime 191).primeFactors,
    (by norm_num1 : Nat.Prime 7829).primeFactors]
  decide

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 24000 in
/-- For every admissible datum at 37 on row 9 of Nitaj’s Table II, the
designated signed hull is strictly positive. -/
theorem szpiroRowNine_rhs_pos
    (A : AdmissibleLegendrePrime (triplePoint aNine bNine (by decide) (by decide))
      (by decide : Nat.Prime 37)) :
    0 < (thetaDataOf tripodProviders (triplePoint aNine bNine (by decide) (by decide))
      (by decide : Nat.Prime 37) A.seven A.sl2 A.nondiv A.bad A.core).rhsData.rhs := by
  let j (p : ℕ) := if p = 3 then 3 else if p = 5 then 2 else if p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 19 then 1 else 0
  apply rationalThetaData_rhs_pos_of_square_terms tripodProviders (a := aNine) (b := bNine)
    (by decide) (by decide) (by decide) (by decide) A.seven A.sl2 A.nondiv A.bad A.core j
  have val (p n : ℕ) (hp : p ≠ 1) (hd : p^n ∣ NNine) (hn : ¬ p^(n+1) ∣ NNine) :=
    exactValuation (by decide : NNine ≠ 0) hp n hd hn
  have cert : (7:ℝ)^22490 * 13^4149 * 47^1088 * 53^3900 ≤
      2^2109 * 3^224 * 5^5212 * 11^7225 * 19^1306 * 191^3193 * 7829^3193 := by
    exact_mod_cast (by decide : (7:ℕ)^22490 * 13^4149 * 47^1088 * 53^3900 ≤
      2^2109 * 3^224 * 5^5212 * 11^7225 * 19^1306 * 191^3193 * 7829^3193)
  have logs := Real.log_le_log (by positivity) cert
  simp (disch := positivity) only [Real.log_mul, Real.log_pow] at logs
  rw [primesNine]
  change _ * (∑ p ∈ ({3,5,7,11,13,19,47,53,191,7829} : Finset ℕ),
    (padicValNat p NNine : ℝ)*Real.log p) ≤ _
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
    val 3 14 (by decide) (by decide) (by decide),
    val 5 4 (by decide) (by decide) (by decide),
    val 7 22 (by decide) (by decide) (by decide),
    val 11 1 (by decide) (by decide) (by decide),
    val 13 9 (by decide) (by decide) (by decide),
    val 19 4 (by decide) (by decide) (by decide),
    val 47 4 (by decide) (by decide) (by decide),
    val 53 6 (by decide) (by decide) (by decide),
    val 191 1 (by decide) (by decide) (by decide),
    val 7829 1 (by decide) (by decide) (by decide)]
  norm_num [j, squareShellIndex] at logs ⊢
  linarith only [logs]

end RowNine

end MochizukiABC
