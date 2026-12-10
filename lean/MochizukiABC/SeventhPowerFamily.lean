import MochizukiABC.PrimePowerFamily
import MochizukiABC.RationalPowerPrime

/-! # Compact rational triples with two seventh powers

For u = 28m + 15 and v = 32m + 17, use the primitive triple
u⁷ + (v⁷ - u⁷) = v⁷. Its radical is at most v⁹. The dyadic orders
and the archimedean proportions are bounded independently of m.
-/
namespace MochizukiABC
open Iut Iut.Tripod UniqueFactorizationMonoid
noncomputable section

private theorem seventhPower_data (m : ℕ) :
    let u := 28*m+15
    let v := 32*m+17
    let a := u^7
    let b := v^7-a
    0 < a ∧ 0 < b ∧ a+b = v^7 ∧ a.Coprime (v^7) ∧ Odd a ∧
      Odd (b/2) ∧ b = 2*(b/2) ∧ a+b ≤ 4*a ∧ a+b ≤ 4*b := by
  intro u v a b
  have huv : u < v := by dsimp [u,v]; omega
  have hpow : u^7 < v^7 := Nat.pow_lt_pow_left huv (by decide)
  have heq : a+b = v^7 := by dsimp only [a,b]; omega
  have hcop : u.Coprime v := by
    have he : v = (4*m+2)+u := by dsimp [u,v]; ring
    rw [he, Nat.coprime_add_self_right]
    change (28*m+15).Coprime (4*m+2)
    rw [show 28*m+15 = 1+7*(4*m+2) by ring, Nat.coprime_add_mul_right_left]
    simp
  have hau : u%4 = 3 := by dsimp only [u]; omega
  have hvc : v%4 = 1 := by dsimp only [v]; omega
  have ha4 : a%4 = 3 := by change u^7%4 = 3; rw [Nat.pow_mod,hau]
  have hc4 : v^7%4 = 1 := by rw [Nat.pow_mod,hvc]
  have hb4 : b%4 = 2 := by omega
  have hbound : v^7 ≤ 4*u^7 := by
    dsimp only [u,v]
    nlinarith only [Nat.zero_le m, Nat.zero_le (m^2), Nat.zero_le (m^3), Nat.zero_le (m^4),
      Nat.zero_le (m^5), Nat.zero_le (m^6), Nat.zero_le (m^7)]
  have hbound' : 4*u^7 ≤ 3*v^7 := by
    dsimp only [u,v]
    nlinarith only [Nat.zero_le m, Nat.zero_le (m^2), Nat.zero_le (m^3), Nat.zero_le (m^4),
      Nat.zero_le (m^5), Nat.zero_le (m^6), Nat.zero_le (m^7)]
  exact ⟨by dsimp [a,u]; positivity, by dsimp only [a,b]; omega, heq, (hcop.pow_left _).pow_right _,
    ⟨a/2, by omega⟩, ⟨b/4, by omega⟩, by omega, heq ▸ hbound, by dsimp only [a] at *; omega⟩

theorem log_den_le_htCan_triple {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime (a+b)) :
    Real.log ((a+b:ℕ):ℝ) ≤ htCan (triplePoint a b ha hb) := by
  let q := (a:ℚ)/(a+b)
  have h0 : q ≠ 0 := by dsimp [q]; positivity
  have h1 : q ≠ 1 := by
    dsimp only [q]
    intro he
    have heq := (div_eq_iff (show (a:ℚ)+b ≠ 0 by positivity)).mp he
    rw [one_mul] at heq
    linarith only [heq, show (0:ℚ) < b by exact_mod_cast hb]
  have he : q.den = a+b := by
    have h := Rat.den_div_eq_of_coprime (a := (a:ℤ)) (b := ((a+b:ℕ):ℤ)) (by positivity)
      (by simpa only [Int.natAbs_natCast] using hc)
    exact_mod_cast (show (q.den:ℤ) = ((a+b:ℕ):ℤ) by simpa [q] using h)
  have h := logHeight₁_le_htCan_ratPt h0 h1
  rw [Rat.logHeight₁_eq_log_max,he] at h
  apply le_trans _ h
  exact Real.log_le_log (by positivity) (by exact_mod_cast le_max_right q.num.natAbs (a+b))

/-- The conductor bound holds across primitive seventh-power triples in two
independent variables. -/
theorem seventhPower_conductor_le {u v b : ℕ} (hu : 0 < u) (hb : 0 < b)
    (he : u^7+b = v^7) (hac : (u^7).Coprime (u^7+b)) :
    let x := triplePoint (u^7) b (pow_pos hu _) hb
    7*(logDiff x+logCond x) ≤ 9*htCan x := by
  let a := u^7
  let ha := pow_pos hu 7
  let x := triplePoint a b ha hb
  have huv : u < v := by
    by_contra! h
    have := Nat.pow_le_pow_left h 7
    omega
  have hvpos := hu.trans huv
  have hl := log_den_le_htCan_triple ha hb hac
  change Real.log ((a+b:ℕ):ℝ) ≤ htCan x at hl
  rw [he,Nat.cast_pow,Real.log_pow] at hl
  change 7*Real.log (v:ℝ) ≤ htCan x at hl
  have hdiv : radical (a*b*(a+b)) ∣ u*b*v := by
    rw [he]
    refine radical_mul_dvd.trans (Nat.mul_dvd_mul ?_ (radical_pow_dvd.trans radical_dvd_self))
    exact radical_mul_dvd.trans (Nat.mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self) radical_dvd_self)
  have hprod : u*b*v ≤ v^9 := by
    calc u*b*v ≤ v*v^7*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul huv.le (by omega))
         _ = _ := by ring
  have hrad : radical (a*b*(a+b)) ≤ v^9 :=
    (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hu hb) hvpos) hdiv).trans hprod
  have hrpos : 0 < radical (a*b*(a+b)) := Nat.pos_of_ne_zero (by simp)
  have hlog := Real.log_le_log (show (0:ℝ) < ((radical (a*b*(a+b)) : ℕ) : ℝ) by exact_mod_cast hrpos)
    (show ((radical (a*b*(a+b)) : ℕ) : ℝ) ≤ (v:ℝ)^9 by simpa only [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hrad)
  rw [Real.log_pow] at hlog
  have hcond : logDiff x+logCond x ≤ Real.log ((radical (a*b*(a+b)) : ℕ) : ℝ) := triplePoint_different_conductor_le ha hb
  change Real.log ((radical (a*b*(a+b)) : ℕ) : ℝ) ≤ 9 * Real.log (v:ℝ) at hlog
  calc 7*(logDiff x+logCond x) ≤ 7*(9*Real.log (v:ℝ)) := by gcongr; exact hcond.trans hlog
       _ = 9*(7*Real.log (v:ℝ)) := by ring
       _ ≤ 9*htCan x := by gcongr

set_option maxHeartbeats 800000 in
/-- Arbitrarily high rational points in one compact set have different plus
conductor at most nine sevenths of their canonical tripod height. -/
theorem unbounded_seventhPower_conductor (H : ℝ) :
    ∃ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 ∧ H < tripodProviders.h x ∧
      7*(logDiff x+logCond x) ≤ 9*htCan x := by
  obtain ⟨C,hC⟩ := (legendreHeight tripodProviders QuadraticLegendre.compact).2
  obtain ⟨m,hm⟩ := exists_nat_gt (Real.exp (H/6+C))
  let u := 28*m+15
  let v := 32*m+17
  let a := u^7
  let b := v^7-a
  obtain ⟨ha,hb,he,hac,hao,hbo,hbt,hca,hcb⟩ := seventhPower_data m
  let x := triplePoint a b ha hb
  have hx : x ∈ QuadraticLegendre.compact.set := by
    constructor
    · intro w hw
      exact triplePoint_dyadic_bound ha hb hao hbo hbt w (by simpa [QuadraticLegendre.compact] using hw)
    · exact balanced_archimedean ha hb hca hcb
  have hl := log_den_le_htCan_triple ha hb (he.symm ▸ hac)
  change Real.log ((a+b:ℕ):ℝ) ≤ htCan x at hl
  rw [he,Nat.cast_pow,Real.log_pow] at hl
  change 7*Real.log (v:ℝ) ≤ htCan x at hl
  have hvpos : 0 < v := by dsimp [v]; positivity
  have hmhi : H/6+C < Real.log (v:ℝ) := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (hm.trans_le (by exact_mod_cast (show m ≤ v by dsimp [v]; omega)))
  have hl0 : 0 ≤ Real.log (v:ℝ) := Real.log_natCast_nonneg _
  have hcan : htCan x ≤ (1/6:ℝ)*tripodProviders.h x+C := hC x hx
  refine ⟨x, hx, deg_ratPt _ _, by linarith only [hcan, hl, hmhi, hl0], ?_⟩
  exact seventhPower_conductor_le (u := u) (v := v) (by dsimp [u]; positivity) hb he (he.symm ▸ hac)

end
end MochizukiABC
