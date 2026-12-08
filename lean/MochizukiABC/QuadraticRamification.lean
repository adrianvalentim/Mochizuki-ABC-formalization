import MochizukiABC.QuadraticPoleBalance
import MochizukiABC.RamifiedPoleComparison

namespace MochizukiABC.QuadraticLegendre

open Iut Iut.LocalTheory Iut.Tripod NumberField

/-- Every member of the two-prime family with n ≥ 2 admits genuine initial
theta data. Its negative j-invariant avoids all exceptional core values. -/
theorem admissible_of_quadratic_parameter {n : ℕ} (hn : 2 ≤ n) {x : Pt}
    (hj : legendreJ x.1 = (jValue n : Qbar)) :
    ∃ (ℓ : ℕ) (hp : ℓ.Prime), AdmissibleLegendrePrime x hp := by
  let P := tripodProviders
  apply (exists_admissibleLegendrePrime_iff x).mpr
  constructor
  · obtain ⟨w, hw⟩ := exists_finitePlace_over (P.curve x).F Nat.prime_three
    exact ⟨w, (mem_localData_bad_iff P x w).mp ((stable_bad_support_iff P hn hj w).mpr (Or.inl hw)),
      by omega⟩
  · apply Anabelian.hasCoreUniversally_of_j
    intro c hc he
    rw [stable_j_value P hj] at he
    have heq : jValue n = c := (algebraMap ℚ (P.curve x).F).injective he
    have hpar : 1 < parameter n := lt_of_le_of_ne (parameter_bounds n).1 (by
      intro h
      have hv := parameter_ord_three n
      rw [← h,padicValRat.one] at hv
      omega)
    have hneg : jValue n < 0 := by
      unfold jValue
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
        ((show Odd 3 by decide).pow_neg (sub_neg.mpr hpar))) (by positivity)
    rw [heq] at hneg
    simp only [AffOrbicurve.excJ, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl <;> norm_num at hneg

/-- Ramification at good primes can pay for positive odd-place excess in the
two-prime family. Each totally ramified prime contributes (log p)/2 to the
normalized different of the quadratic field of the parameter. -/
theorem exactComparison_of_ramified_primes {n : ℕ} (hn : 2 ≤ n) {x : Pt}
    (hj : legendreJ x.1 = (jValue n : Qbar)) (hd : deg x.1 = 2)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime x hp)
    {u : ℝ} (hu : 0 < u) (hul : u ≤ ℓ) (S : Finset Nat.Primes)
    (hS : ∀ p ∈ S, 7 ≤ (p:ℕ))
    (hr : ∀ p ∈ S, ∀ w : FinitePlace (tpd tripodProviders x), residueChar w = p →
      ramIdx (tpd tripodProviders x) w = 2)
    (h : 2*(n:ℝ)*Real.log 3 + (exponent n:ℝ)*Real.log 5 ≤
      6 * (max (Real.log 3) (Real.log u-Real.log 2) + max (Real.log 5) (Real.log u-Real.log 2)) +
      3 * ∑ p ∈ S, Real.log p) :
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  let P := tripodProviders
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let T := tpd P x
  have hdeg : Module.finrank ℚ (↥D.tripodalField) = 2 := (finrank_tpd P x).trans hd
  have hgood (p : Nat.Primes) (hpS : p ∈ S) : badPrimeLogWeight D p = 0 := by
    rw [badPrimeLogWeight_eq_sum_badPlaces]
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨hb, hv⟩ := Finset.mem_filter.mp hw
    have hb' := (P.curve x).mem_badAll_of_mem_badPlacesOver (D.bad_finite.mem_toFinset.mp hb)
    have how := stable_bad_support P hj w ((mem_localData_bad_iff P x w).mpr hb')
    change residueChar w = 3 ∨ residueChar w = 5 at how
    have := hS p hpS
    omega
  apply exactComparison_of_poleBalance_and_ramification D hu hul S hgood
    (fun p hpS => by have := hS p hpS; omega)
  have hm (p : Nat.Primes) (hpS : p ∈ S) : fiberRamificationMass (↥D.tripodalField) p = Real.log p / 2 := by
    change fiberRamificationMass T p = _
    unfold fiberRamificationMass
    calc
      _ = ∑ v : Fiber T (.finite p), weight T (.finite p) v * (Real.log p/2) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hr p hpS _ (residueChar_fiberPlace T v)]
        push_cast
        ring
      _ = _ := by rw [← Finset.sum_mul, weight_sum_one,one_mul]
  have hsum : ∑ p ∈ S, fiberRamificationMass (↥D.tripodalField) p = (∑ p ∈ S, Real.log p)/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl hm
  rw [hsum]
  have hbal := (localPoleBalance_eq hj A u).trans (tripodPoleBalance_eq P hn hj u)
  rw [tateHeight_eq P hn hj] at hbal
  have hb : localPoleBalance D u ≤ 3 * ∑ p ∈ S, Real.log p := by linarith only [hbal,h]
  have hl : (0:ℝ) < ℓ := by exact_mod_cast hp.pos
  have h7 : (7:ℝ) ≤ ℓ := by exact_mod_cast A.seven
  have hk : 0 ≤ (ℓ:ℝ)+1-12/ℓ := by
    rw [le_sub_iff_add_le,zero_add,div_le_iff₀ hl]
    nlinarith
  have hs : 0 ≤ ∑ p ∈ S, Real.log p := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hka : (ℓ:ℝ)+1-12/ℓ ≤ ℓ+5 := by linarith only [div_nonneg (by norm_num : (0:ℝ) ≤ 12) hl.le]
  change ((ℓ:ℝ)+1-12/ℓ)*localPoleBalance D u ≤ 6*((ℓ:ℝ)+5)*((∑ p ∈ S, Real.log p)/2)
  linarith only [mul_le_mul_of_nonneg_left hb hk, mul_le_mul_of_nonneg_right hka hs]

/-- An integer test for exact designated-label recovery on the two-prime
family, simultaneously at every admissible auxiliary prime. Each prime
factor used in the product has odd multiplicity in the explicit radicand. -/
theorem exactComparison_of_radicand_product {n : ℕ} (hn : 2 ≤ n) {x : Pt}
    (hx : x.1*(1-x.1) = (parameter n : Qbar)) (hd : deg x.1 = 2)
    (S : Finset Nat.Primes) (hS : ∀ p ∈ S, 7 ≤ (p:ℕ))
    (ho : ∀ p ∈ S, Odd (padicValRat (p:ℕ) (radicand n : ℚ)))
    (hprod : 3^n ≤ 225 * ∏ p ∈ S, (p:ℕ))
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime x hp) :
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  have hj : legendreJ x.1 = (jValue n : Qbar) := by
    have hnum : x.1^2-x.1+1 = 1-(parameter n:Qbar) := by linear_combination -hx
    have hden : x.1^2*(x.1-1)^2 = (parameter n:Qbar)^2 := by rw [← hx]; ring
    simp [jValue,legendreJ,hnum,hden]
  apply exactComparison_of_ramified_primes hn hj hd A (u := 1) zero_lt_one
    (by exact_mod_cast hp.one_lt.le) S hS
    (fun p hpS w hw => ramIdx_tpd_of_radicand_odd tripodProviders hx hd w (hw ▸ ho p hpS))
  have h5 : 5^(exponent n) ≤ 3^n := Nat.pow_log_le_self _ (by positivity)
  have hlog := Real.log_le_log (show (0:ℝ) < 5^(exponent n) by positivity)
    (show (5:ℝ)^(exponent n) ≤ (3:ℝ)^n by exact_mod_cast h5)
  rw [Real.log_pow, Real.log_pow] at hlog
  have hpos (p : Nat.Primes) : (0:ℝ) < p := by exact_mod_cast p.2.pos
  have hp0 : (0:ℝ) < ∏ p ∈ S, (p:ℝ) := Finset.prod_pos fun p _ => hpos p
  have hbound := Real.log_le_log (show (0:ℝ) < 3^n by positivity)
    (show (3:ℝ)^n ≤ 225 * ∏ p ∈ S, (p:ℝ) by exact_mod_cast hprod)
  rw [Real.log_pow,Real.log_mul (by norm_num) hp0.ne',Real.log_prod (fun p _ => (hpos p).ne'),
    show (225:ℝ) = (3*5)^2 by norm_num,Real.log_pow,Real.log_mul (by norm_num) (by norm_num)] at hbound
  push_cast at hbound
  linarith only [hlog,hbound,le_max_left (Real.log 3) (Real.log 1-Real.log 2),
    le_max_left (Real.log 5) (Real.log 1-Real.log 2)]

/-- For n = 10 the radicand is −13·19²·47. The fibers at 13 and 47
recover the exact comparison although the signed bad-place sum at unit
scale is 14 log 3. The point has at least one admissible datum. -/
theorem ramified_comparison_example :
    ∃ x ∈ compact.set, deg x.1 = 2 ∧
      tripodPoleBalance tripodProviders x 1 = 14*Real.log 3 ∧
      (∃ (ℓ : ℕ) (hp : ℓ.Prime), AdmissibleLegendrePrime x hp) ∧
      ∀ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
        HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  obtain ⟨x, hd, hx, hj⟩ := exists_point 10
  have hn : 2 ≤ (10:ℕ) := by decide
  refine ⟨x, mem_compact hx, hd, ?_, admissible_of_quadratic_parameter hn hj, fun _ _ A => ?_⟩
  · rw [tripodPoleBalance_eq tripodProviders hn hj, tateHeight_eq tripodProviders hn hj,
      show exponent 10 = 6 by decide, Real.log_one]
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [max_eq_left (show 0-Real.log 2 ≤ Real.log 3 by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]),
      max_eq_left (show 0-Real.log 2 ≤ Real.log 5 by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5)])]
    push_cast
    ring
  · let a : Nat.Primes := ⟨13, by decide⟩
    let b : Nat.Primes := ⟨47, by decide⟩
    have hv (p : ℕ) (h : p ≠ 1) (h1 : p^1 ∣ 220571) (h2 : ¬ p^2 ∣ 220571) :
        padicValRat p (radicand 10 : ℚ) = 1 := by
      have hN : (220571:ℕ) ≠ 0 := by decide
      have hl := (padicValNat_dvd_iff_le_of_ne_one h hN).mp h1
      have hu := mt (padicValNat_dvd_iff_le_of_ne_one h hN).mpr h2
      rw [show radicand 10 = -220571 by decide, Int.cast_neg, padicValRat.neg]
      change padicValRat p ((220571:ℕ):ℚ) = 1
      rw [padicValRat.of_nat]
      omega
    apply exactComparison_of_radicand_product hn hx hd {a,b} _ _ _ A
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · decide
      · obtain rfl := Finset.mem_singleton.mp hp
        decide
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · rw [hv _ (by decide) (by decide) (by decide)]
        exact odd_one
      · obtain rfl := Finset.mem_singleton.mp hp
        rw [hv _ (by decide) (by decide) (by decide)]
        exact odd_one
    · decide

end MochizukiABC.QuadraticLegendre
