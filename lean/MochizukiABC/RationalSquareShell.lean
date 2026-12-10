import MochizukiABC.RationalShellComparison
import MochizukiABC.RationalPoleBalance

/-! # Ramification from the square roots of a rational Legendre parameter -/
namespace MochizukiABC

open Iut Iut.Tripod NumberField Iut.LocalTheory

variable (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
local notation "x" => triplePoint a b ha hb
include ha hb hab

private theorem odd_radicand {p : ℕ} (hp : p.Prime)
    (ho : Odd (padicValNat p (a*b*(a+b)))) :
    Odd (padicValRat p ((a:ℚ)/(a+b))) ∨ Odd (padicValRat p ((b:ℚ)/(a+b))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : 0 < a+b := by omega
  rw [padicValNat.mul (Nat.mul_pos ha hb).ne' hc.ne', padicValNat.mul ha.ne' hb.ne'] at ho
  rw [← Nat.cast_add, padicValRat.div (by positivity) (by positivity),
    padicValRat.div (by positivity) (by positivity)]
  simp only [← padicValRat_of_nat]
  have hz : padicValNat p a = 0 ∨ padicValNat p b = 0 := by
    by_cases hd : p ∣ a
    · exact Or.inr (padicValNat.eq_zero_of_not_dvd fun h =>
        (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,h⟩) hab)
    · exact Or.inl (padicValNat.eq_zero_of_not_dvd hd)
  rw [Nat.odd_iff] at ho
  simp only [Int.odd_iff]
  omega

/-- For the primitive Legendre triple, an odd multiplicity in ab(a+b) forces
even ramification in the actual stabilizing field, through √λ or √(1-λ). -/
theorem rationalSquare_two_dvd_ramIdx (w : FinitePlace (P.curve x).F)
    (ho : Odd (padicValNat (residueChar w) (a*b*(a+b)))) :
    2 ∣ ramIdx (P.curve x).F w := by
  let q : ℚ := (a:ℚ)/(a+b)
  have hgen : gen' x.1 = (q : fieldOf' x.1) := by
    apply Subtype.ext
    change (q : Qbar) = _
    simp
  rcases odd_radicand ha hb hab (residueChar_prime w) ho with h|h
  · apply two_dvd_ramIdx_of_rational_square (K := (P.curve x).F) (z := sqrtLam' x.1) _ w h
    exact (sqrtLam'_sq x.1).trans hgen
  · apply two_dvd_ramIdx_of_rational_square (K := (P.curve x).F) (z := sqrtOneSubLam' x.1) _ w h
    have heq : 1-q = (b:ℚ)/(a+b) := by dsimp [q]; field_simp; ring
    have hs : sqrtOneSubLam' x.1 ^ 2 = (((b:ℚ)/(a+b):ℚ) : fieldOf' x.1) := by
      rw [sqrtOneSubLam'_sq,hgen,← heq,Rat.cast_sub,Rat.cast_one]
    exact hs

/-- Choose the ramification divisor for the local logarithm. The doubled
divisor would be a logarithmic break at p = 2ℓ+1, where we keep ℓ. -/
def squareShellIndex (ℓ p v : ℕ) : ℕ :=
  if v % 2 = 1 ∧ p ≠ 2*ℓ+1 then 2*ℓ else ℓ

omit ha hb hab in
/-- A local logarithm term at index ℓ or 2ℓ, using only divisibility of
the absolute ramification index. It applies at unmarked places too. -/
theorem squareShellIndex_term_le {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (w : FinitePlace K) (hw : residueChar w = p) {ℓ v : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (h2 : (p:ℕ) ≠ 2) (hne : (p:ℕ) ≠ ℓ) (hd : ℓ ∣ ramIdx K w)
    (htwo : v % 2 = 1 → 2 ∣ ramIdx K w) (j : ℕ) :
    1+(j:ℝ)-(p:ℝ)^j/squareShellIndex ℓ p v ≤ LocalConstruct.logShellRadius w p := by
  unfold squareShellIndex
  split_ifs with h
  · have hco : Nat.Coprime 2 ℓ := (Nat.coprime_primes Nat.prime_two hℓ).mpr (by omega)
    have hno (k : ℕ) : (p:ℕ)^k*((p:ℕ)-1) ≠ 2*ℓ := by
      cases k with
      | zero => simp only [pow_zero,one_mul]; have := h.2; omega
      | succ k =>
        intro heq
        have hdiv : (p:ℕ) ∣ 2*ℓ := heq ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero k)) _
        rcases p.2.dvd_mul.mp hdiv with hdiv|hdiv
        · exact h2 ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp hdiv)
        · exact hne ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).mp hdiv)
    have hterm := logShellRadius_ge_of_subindex w hw (Nat.mul_pos (by decide) hℓ.pos)
      (hco.mul_dvd_of_dvd_of_dvd (htwo h.1) hd) hno j
    simpa only [if_neg h2,add_zero] using hterm
  · exact logShellRadius_ge_prime_power_term w hw hℓ (by omega) hne hd j

/-- Summed shell estimate using the extra ramification of the stabilizing field
where the multiplicity is odd and doubling avoids the logarithmic break. -/
theorem rationalThetaData_shellMass_ge_square_terms {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (j : ℕ → ℕ) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    ∑ p ∈ triplePrimes a b ℓ, (1+(j p:ℝ)-(p:ℝ)^(j p) /
        squareShellIndex ℓ p (padicValNat p (a*b*(a+b)))) * Real.log p ≤
      ∑ p ∈ shellPrimes D, primeShellMass D p := by
  apply rationalThetaData_shellMass_ge_local P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  intro D p hp w hw hbad
  have h2 := (Finset.mem_filter.mp hp).2.1
  have hne := (Finset.mem_filter.mp hp).2.2
  have hd := ell_dvd_ramIdx_of_bad D hbad
  apply squareShellIndex_term_le w hw hℓ h7 h2 hne hd _ (j p)
  intro hv
  let u := placeUnder (k := D.F) w
  have hwu : FinitePlace.LiesOver w u := liesOver_placeUnder w
  have hu : residueChar u = p := (residueChar_eq_of_liesOver hwu).symm.trans hw
  have ho : Odd (padicValNat (residueChar u) (a*b*(a+b))) := by
    rw [hu,Nat.odd_iff]; exact hv
  rw [ramIdx_eq_mul hwu]
  exact dvd_mul_of_dvd_left (rationalSquare_two_dvd_ramIdx P ha hb hab u ho) _

/-- Strict signed-hull positivity on a rational triple from the strengthened
prime-by-prime logarithm terms and the archimedean contribution. -/
theorem rationalThetaData_rhs_pos_of_square_terms {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (j : ℕ → ℕ)
    (h : ((ℓ:ℝ)+1)*(∑ p ∈ triplePrimes a b ℓ, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p) ≤
      3*((ℓ:ℝ)+5)*(Real.log 3 + ∑ p ∈ triplePrimes a b ℓ, (1+(j p:ℝ)-(p:ℝ)^(j p) /
        squareShellIndex ℓ p (padicValNat p (a*b*(a+b)))) * Real.log p) +
      3*((ℓ:ℝ)+1)/2*Real.log 2) :
    0 < (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).rhsData.rhs :=
  rationalThetaData_rhs_pos_of_shell_lower P ha hb hab hℓ h7 hsl hP2 hP5 hcore
    (rationalThetaData_shellMass_ge_square_terms P ha hb hab hℓ h7 hsl hP2 hP5 hcore j) h

/-- A single test at a lower bound L on the auxiliary prime covers the
entire tail. The retained set must still omit the actual auxiliary prime. -/
theorem rationalThetaData_archShell_le_rhs_of_shell_floor {ℓ L : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (hL : 0 < L) (hLℓ : L ≤ ℓ) (j : ℕ → ℕ)
    (h : (∑ p ∈ triplePrimes a b ℓ, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p) ≤
      3 * ∑ p ∈ triplePrimes a b ℓ, (1+(j p:ℝ)-(p:ℝ)^(j p)/L) * Real.log p) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    archimedeanShellVolume ℓ ≤ D.rhsData.rhs := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  let T := triplePrimes a b ℓ
  let mass := ∑ p ∈ shellPrimes D, primeShellMass D p
  let V := ∑ p ∈ T, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p
  have hloc : ∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/L)*Real.log p ≤ mass := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_)
      (rationalThetaData_shellMass_ge_terms P ha hb hab hℓ h7 hsl hP2 hP5 hcore j)
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_left
      (by positivity) (by exact_mod_cast hL) (by exact_mod_cast hLℓ)) _) (Real.log_natCast_nonneg _)
  have hm : V ≤ 3*mass := h.trans (mul_le_mul_of_nonneg_left hloc (by norm_num))
  have hV : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  obtain ⟨hq,_⟩ := rationalThetaData_triple_sums P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  change D.qPilot.logQ = _ at hq
  simp_rw [mul_assoc (2:ℝ)] at hq
  rw [← Finset.mul_sum] at hq
  apply archShell_le_rhs_of_full_gaussian D
  rw [hq]
  change ((ℓ:ℝ)+1)*(2*V)/24 ≤ ((ℓ:ℝ)+5)/4*mass
  linarith only [hm,hV,mul_le_mul_of_nonneg_left hm (show 0 ≤ (ℓ:ℝ)+1 by positivity)]

/-- The auxiliary prime of an admissible rational triple cannot divide
the multiplicity of any retained prime. -/
theorem rationalThetaData_aux_not_dvd_multiplicity {ℓ : ℕ} (hℓ : ℓ.Prime)
    (A : AdmissibleLegendrePrime x hℓ) (p : ℕ) (hp : p ∈ triplePrimes a b ℓ) :
    ¬ ℓ ∣ padicValNat p (a*b*(a+b)) := by
  letI := legendre_isElliptic_triple a b ha hb
  let D := thetaDataOf tripodProviders x hℓ A.seven A.sl2 A.nondiv A.bad A.core
  obtain ⟨u,hu⟩ := exists_finitePlace_over D.Fmod (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
  have hbad := (rationalThetaData_badMod_iff tripodProviders ha hb hab hℓ A.seven
    A.sl2 A.nondiv A.bad A.core u).mpr (hu ▸ hp)
  obtain ⟨w,hw⟩ := Iut.FinitePlace.exists_liesOver (K := D.F) u
  have hwbad : w ∈ badPlacesOver D.F D.E D.VBad := ⟨u,hbad,hw⟩
  have horder := qOrder_eq_triple D ha hb hab (rational_legendre_j_cast tripodProviders
    ha hb hℓ A.seven A.sl2 A.nondiv A.bad A.core) w hwbad
  rw [residueChar_eq_of_liesOver hw,hu] at horder
  intro hd
  apply (Nat.Prime.coprime_iff_not_dvd hℓ).mp (D.coprime_qOrder w hwbad)
  rw [horder]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _

end MochizukiABC
