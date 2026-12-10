import MochizukiABC.RationalSquareShell

/-! # Signed-hull certificates for two examples from Nitaj’s abc–Szpiro table -/
namespace MochizukiABC

open Iut Iut.Tripod

private theorem exactValuation {N p : ℕ} (hN : N ≠ 0) (hp : p ≠ 1) (n : ℕ)
    (hd : p^n ∣ N) (hn : ¬ p^(n+1) ∣ N) : padicValNat p N = n := by
  rw [padicValNat_dvd_iff_le_of_ne_one hp hN] at hd hn
  omega

section RowFour

private abbrev aFour : ℕ := 19^8 * 43^4 * 149^2
private abbrev bFour : ℕ := 2^15 * 5^23 * 101
private abbrev NFour := aFour*bFour*(aFour+bFour)

set_option maxRecDepth 8192 in
private theorem primesFour : triplePrimes aFour bFour 29 = {3,5,13,19,37,43,101,149,911} := by
  have hN : NFour = 2^15 * 3^13 * 5^23 * 13 * 19^8 * 29^2 * 37^6 * 43^4 * 101 * 149^2 * 911 := by decide
  unfold triplePrimes
  rw [show aFour*bFour*(aFour+bFour) = _ from hN]
  simp (disch := first | positivity | decide) only [Nat.primeFactors_mul, Nat.primeFactors_prime_pow,
    (by norm_num1 : Nat.Prime 13).primeFactors,
    (by norm_num1 : Nat.Prime 101).primeFactors,
    (by norm_num1 : Nat.Prime 911).primeFactors]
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
  have val (p n : ℕ) (hp : p ≠ 1) (hd : p^n ∣ NFour) (hn : ¬ p^(n+1) ∣ NFour) :=
    exactValuation (by decide : NFour ≠ 0) hp n hd hn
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
    val 3 13 (by decide) (by decide) (by decide),
    val 5 23 (by decide) (by decide) (by decide),
    val 13 1 (by decide) (by decide) (by decide),
    val 19 8 (by decide) (by decide) (by decide),
    val 37 6 (by decide) (by decide) (by decide),
    val 43 4 (by decide) (by decide) (by decide),
    val 101 1 (by decide) (by decide) (by decide),
    val 149 2 (by decide) (by decide) (by decide),
    val 911 1 (by decide) (by decide) (by decide)]
  norm_num [j, squareShellIndex] at logs ⊢
  linarith only [logs]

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
