import MochizukiABC.RationalLegendre

/-! The height used for auxiliary prime selection is the logarithm of the reduced
denominator of the rational Legendre invariant. -/

namespace MochizukiABC

open Iut Iut.Tripod NumberField
open scoped Real

theorem finHeight_rat_eq_log_den (q : ℚ) : finHeight q = Real.log q.den := by
  have h := logHeight₁_eq_infHeight_add_finHeight q
  rw [Rat.logHeight₁_eq_log_max] at h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hinf : infHeight q = log⁺ |(q : ℝ)| := by
    unfold infHeight
    simp only [Rat.infinitePlace_apply, Rat.cast_abs, ← Finset.sum_mul, ← Nat.cast_sum,
      InfinitePlace.sum_mult_eq, Module.finrank_self, Nat.cast_one, one_mul]
  have hview : max 1 |(q : ℝ)| * (q.den : ℝ) = (max q.num.natAbs q.den : ℕ) := by
    rw [max_mul_of_nonneg _ _ hd.le, one_mul, Rat.cast_def, abs_div, abs_of_pos hd,
      div_mul_cancel₀ _ hd.ne', max_comm, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
  rw [hinf, Real.posLog_eq_log_max_one (abs_nonneg _)] at h
  have hlog := congrArg Real.log hview
  rw [Real.log_mul (ne_of_gt (lt_max_of_lt_left zero_lt_one)) hd.ne'] at hlog
  linarith only [h, hlog]

theorem rational_height_eq_log_jden (P : CurveProviders) {q : ℚ} (h₀ : q ≠ 0) (h₁ : q ≠ 1) :
    P.h (ratPt q h₀ h₁) = Real.log (legendreJ q).den := by
  rw [h_eq_finHeight_div, deg_ratPt, gen_ratPt, ← map_legendreJ, finHeight_algebraMap,
    finrank_fieldOf_ratPt, Nat.cast_one, one_mul, div_one, finHeight_rat_eq_log_den]

private theorem legendre_j_den_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    [(legendre ((a : ℚ) / (a + b))).IsElliptic] :
    (legendre ((a : ℚ) / (a + b))).j.den ∣ (a * b * (a + b)) ^ 2 := by
  let n := 256 * (a ^ 2 + a * b + b ^ 2) ^ 3
  let d := (a * b * (a + b)) ^ 2
  have he : (legendre ((a : ℚ) / (a + b))).j = Rat.divInt n d := by
    rw [legendre_j_triple ha hb, Rat.divInt_eq_div]
    simp [n, d]
  rw [he]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd n d)

/-- Uniform upper bound for the selection height of any positive triple. -/
theorem triplePoint_height_le (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    P.h (triplePoint a b ha hb) ≤ 6 * Real.log (a + b) := by
  letI := legendre_isElliptic_triple a b ha hb
  let j := (legendre ((a : ℚ) / (a + b))).j
  let N := a * b * (a + b)
  have hd : j.den ≤ N ^ 2 := Nat.le_of_dvd (by dsimp [N]; positivity) (legendre_j_den_dvd ha hb)
  have hN : N ≤ (a + b) ^ 3 := calc
    N ≤ (a + b) * (a + b) * (a + b) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    _ = _ := by ring
  rw [triplePoint, rational_height_eq_log_jden, ← legendre_j_eq_legendreJ]
  change Real.log (j.den : ℝ) ≤ _
  calc
    _ ≤ Real.log (((a + b : ℕ) : ℝ) ^ 6) := Real.log_le_log (by exact_mod_cast j.den_pos) (by
      have hbnd := hd.trans (Nat.pow_le_pow_left hN 2)
      rw [← pow_mul] at hbnd
      exact_mod_cast hbnd)
    _ = _ := by rw [Real.log_pow, Nat.cast_add]; norm_num

/-- An odd prime sum contributes at least two copies of its logarithm to the selection
height, independently of auxiliary primes and admissibility. -/
theorem triplePoint_height_ge_prime_sum (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hp : (a + b).Prime) (h2 : a + b ≠ 2) :
    2 * Real.log (a + b) ≤ P.h (triplePoint a b ha hb) := by
  letI := legendre_isElliptic_triple a b ha hb
  let j := (legendre ((a : ℚ) / (a + b))).j
  let p := a + b
  let N := a * b * (a + b)
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hz : 0 < padicValNat p N := by
    apply Nat.pos_of_ne_zero
    intro h
    rcases padicValNat.eq_zero_iff.mp h with h | h | h
    · exact hp.ne_one h
    · exact hN h
    · exact h (dvd_mul_left _ _)
  have hv := legendre_j_poleOrder_odd hp h2 ha hb hab
  change max 0 (-padicValRat p j) = 2 * (padicValNat p N : ℤ) at hv
  rw [padicValRat_def] at hv
  have h2v : 2 ≤ j.den.factorization p := by
    rw [Nat.factorization_def _ hp]
    change 2 ≤ padicValNat p j.den
    omega
  have hd : p ^ 2 ≤ j.den := (Nat.pow_le_pow_right hp.pos h2v).trans (Nat.ordProj_le _ j.den_ne_zero)
  rw [triplePoint, rational_height_eq_log_jden, ← legendre_j_eq_legendreJ]
  change 2 * Real.log ((a : ℝ) + b) ≤ Real.log (j.den : ℝ)
  have hlog := Real.log_le_log (show (0 : ℝ) < (p : ℝ) ^ 2 by exact_mod_cast pow_pos hp.pos 2)
    (show (p : ℝ) ^ 2 ≤ j.den by exact_mod_cast hd)
  simpa [Real.log_pow, p] using hlog

end MochizukiABC
