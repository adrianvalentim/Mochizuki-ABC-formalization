import Iut.WallEquiv.VcI

/-! # A lower bound for log-shell radii at ramified bad places

If an odd prime ℓ distinct from p divides the ramification index, there is an
element x of order 1/ℓ. In log(1+x) the term with denominator n has order
n/ℓ − v_p(n). This has a unique minimum, so there is no cancellation at the
largest norm. In particular the logarithm has order at most 1/ℓ.
For a uniformizer the same calculation gives the exact shell radius whenever
the ramification index differs from every p^j (p−1).
-/

namespace MochizukiABC

open Iut Iut.LocalConstruct PadicLogVolume NumberField

noncomputable section

private def termOrderNumerator (p ℓ n : ℕ) : ℤ :=
  (n : ℤ) - (ℓ : ℤ) * n.factorization p

private theorem prime_not_break {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime)
    (hodd : ℓ ≠ 2) (hne : p ≠ ℓ) (j : ℕ) : p ^ j * (p - 1) ≠ ℓ := by
  have hp2 := hp.two_le
  have hℓ2 := hℓ.two_le
  cases j with
  | zero =>
    simp only [pow_zero, one_mul]
    have := hp.eq_two_or_odd
    have := hℓ.eq_two_or_odd
    omega
  | succ j =>
    intro heq
    apply hne
    apply (Nat.prime_dvd_prime_iff_eq hp hℓ).mp
    rw [← heq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero j)) _

private theorem exists_crossing (p : Nat.Primes) (e : ℕ) : ∃ j, e < (p : ℕ) ^ j * (p - 1 : ℕ) := by
  have hp2 := p.2.two_le
  refine ⟨e, (Nat.lt_pow_self p.2.one_lt).trans_le ?_⟩
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- First j for which p^j (p−1) exceeds e. The adjacent logarithm terms with
denominators p^j and p^(j+1) switch order at e = p^j (p−1). -/
def logPeakIndex (p : Nat.Primes) (e : ℕ) : ℕ := Nat.find (exists_crossing p e)

private theorem dominant_term (p : Nat.Primes) (ℓ : ℕ)
    (hnobreak : ∀ j : ℕ, (p : ℕ)^j * ((p : ℕ)-1) ≠ ℓ) :
    let N := (p : ℕ) ^ logPeakIndex p ℓ
    0 < N ∧ termOrderNumerator p ℓ N ≤ 1 ∧
      ∀ n, 0 < n → n ≠ N → termOrderNumerator p ℓ N < termOrderNumerator p ℓ n := by
  let threshold (j : ℕ) := (p : ℕ) ^ j * ((p : ℕ) - 1)
  have hp := p.2
  have hp2 := hp.two_le
  let k := logPeakIndex p ℓ
  change 0 < (p : ℕ)^k ∧ _
  have hmono : Monotone threshold := fun a b hab =>
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hab)
  let f (j : ℕ) : ℤ := ((p : ℕ) ^ j : ℕ) - (ℓ : ℤ) * j
  have hdiff (j : ℕ) : f (j+1) - f j = (threshold j : ℤ) - ℓ := by
    simp only [f, threshold, pow_succ, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ (p : ℕ)),
      Nat.cast_one, Nat.cast_add]
    ring
  have hdown : StrictAntiOn f (Set.Iic k) := by
    apply strictAntiOn_Iic_of_succ_lt
    intro j hj
    have ht : threshold j < ℓ := lt_of_le_of_ne (le_of_not_gt (Nat.find_min (exists_crossing p ℓ) hj)) (hnobreak j)
    have hc : (threshold j : ℤ) < ℓ := by exact_mod_cast ht
    change f (j+1) < f j
    linarith only [hdiff j, hc]
  have hup (j : ℕ) (hj : k ≤ j) : f j < f (j+1) := by
    have ht := (Nat.find_spec (exists_crossing p ℓ)).trans_le (hmono hj)
    have hc : (ℓ : ℤ) < threshold j := by exact_mod_cast ht
    linarith only [hdiff j, hc]
  have hmin (j : ℕ) (hj : j ≠ k) : f k < f j := by
    rcases lt_or_gt_of_ne hj with h | h
    · exact hdown h.le (Set.mem_Iic.mpr (le_refl k)) h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
      have hm : StrictMono (fun r => f (k+r)) := strictMono_nat_of_lt_succ fun r => by
        simpa [Nat.add_assoc] using hup (k+r) (Nat.le_add_right _ _)
      simpa [hd, Nat.add_assoc] using hm (Nat.zero_lt_succ d)
  have hpow (j : ℕ) : termOrderNumerator p ℓ ((p : ℕ) ^ j) = f j := by
    simp only [termOrderNumerator, f, Nat.factorization_pow_self hp]
  refine ⟨pow_pos hp.pos _, ?_, ?_⟩
  · rw [hpow]
    change f k ≤ 1
    by_cases h : 0 = k
    · simp [← h, f]
    · simpa [f] using (hmin 0 h).le
  · intro n hn hn'
    let v := n.factorization p
    have hpn : (p : ℕ) ^ v ≤ n := Nat.ordProj_le p hn.ne'
    rw [hpow]
    by_cases hv : v = k
    · have hlt : (p : ℕ) ^ v < n := lt_of_le_of_ne hpn (by simpa [hv] using hn'.symm)
      have hc : (((p : ℕ)^v : ℕ) : ℤ) < n := by exact_mod_cast hlt
      change f k < (n : ℤ) - (ℓ : ℤ) * v
      rw [← hv]
      exact sub_lt_sub_right hc _
    · apply (hmin v hv).trans_le
      exact sub_le_sub_right (by exact_mod_cast hpn) _

private theorem logTerm_norm_eq {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} {w : FinitePlace K} (hw : residueChar w = p)
    {e : ℕ} {x : completionAt K w} (hx : x ≠ 0) (hxv : ordp K w x = (e : ℝ)⁻¹) (he : 0 < e) (m : ℕ) :
    ‖logTerm (1+x) m‖ = ‖((p : ℕ) : completionAt K w)‖ ^ ((termOrderNumerator p e (m+1) : ℝ) / e) := by
  let q := ‖((p : ℕ) : completionAt K w)‖
  have hpos : 0 < q := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
  have hq : q < 1 := norm_natCast_lt_one_completion hw
  have hnx : ‖x‖ = q ^ (e : ℝ)⁻¹ := by
    simpa [q, hw] using norm_eq_rpow_of_ordp w hx hxv
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  rw [norm_logTerm, add_sub_cancel_left, hnx,
    norm_natCast_eq_pow p.2 hq (Nat.succ_ne_zero m)]
  change (q ^ (e : ℝ)⁻¹) ^ (m+1) * (q ^ (m+1).factorization p)⁻¹ = _
  rw [← Real.rpow_natCast (q ^ (e : ℝ)⁻¹), ← Real.rpow_mul hpos.le,
    ← Real.rpow_natCast q ((m+1).factorization p), ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
  congr 1
  simp only [termOrderNumerator, Int.cast_sub, Int.cast_natCast, Int.cast_mul]
  field_simp
  ring

private theorem norm_log_eq_peak {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} {w : FinitePlace K} (hw : residueChar w = p)
    {e : ℕ} {x : completionAt K w} (hx : x ≠ 0) (hxv : ordp K w x = (e : ℝ)⁻¹)
    (he : 0 < e) (hno : ∀ j : ℕ, (p : ℕ)^j * ((p : ℕ)-1) ≠ e) :
    ‖padicLog (1+x)‖ = ‖((p : ℕ) : completionAt K w)‖ ^
      ((termOrderNumerator p e ((p : ℕ)^logPeakIndex p e) : ℝ) / e) := by
  let q := ‖((p : ℕ) : completionAt K w)‖
  have hpos : 0 < q := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
  have hq : q < 1 := norm_natCast_lt_one_completion hw
  have hl : (0 : ℝ) < e := by exact_mod_cast he
  have hprincipal : ‖(1+x) - 1‖ < 1 := by
    rw [add_sub_cancel_left, norm_eq_rpow_of_ordp w hx hxv]
    exact Real.rpow_lt_one (norm_residueChar_pos w).le (norm_residueChar_lt_one w) (inv_pos.mpr hl)
  let f := logTerm (1+x)
  have hterm (m : ℕ) : ‖f m‖ = q ^ ((termOrderNumerator p e (m+1) : ℝ) / e) :=
    logTerm_norm_eq hw hx hxv he m
  let N := (p : ℕ)^logPeakIndex p e
  obtain ⟨hN, _, hu⟩ := dominant_term p e hno
  let t := N-1
  have ht : t + 1 = N := Nat.sub_add_cancel hN
  let a : ℤ := termOrderNumerator p e N
  have hpeak : ‖f t‖ = q ^ ((a : ℝ) / e) := by rw [hterm, ht]
  let r := ∑' m, if m = t then 0 else f m
  have hr : ‖r‖ ≤ q ^ (((a : ℝ) + 1) / e) := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hpos.le _)
    intro m
    split_ifs with hm
    · simp [Real.rpow_nonneg hpos.le]
    · rw [hterm]
      apply Real.rpow_le_rpow_of_exponent_ge hpos hq.le
      apply div_le_div_of_nonneg_right _ hl.le
      have hdiff : a < termOrderNumerator p e (m+1) := hu _ (Nat.succ_pos _) (by omega)
      exact_mod_cast (show a + 1 ≤ _ from hdiff)
  have hlt : ‖r‖ < ‖f t‖ := by
    rw [hpeak]
    exact hr.trans_lt (Real.rpow_lt_rpow_of_exponent_gt hpos hq (by gcongr; linarith))
  have heq : padicLog (1+x) = f t + r :=
    (summable_logTerm p.2 hq hprincipal).tsum_eq_add_tsum_ite t
  rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hpeak]

/-- A ramification subindex away from the logarithmic break points gives
a shell element whose order is controlled by every term with denominator p^j.
Taking j = 0 recovers the conductor bound. -/
theorem logShellRadius_ge_of_subindex {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p) {e : ℕ}
    (he : 0 < e) (hd : e ∣ ramIdx K w) (hno : ∀ j : ℕ, (p : ℕ)^j * ((p : ℕ)-1) ≠ e)
    (j : ℕ) :
    1 + (if (p : ℕ) = 2 then 1 else 0) + (j : ℝ) - (p : ℝ)^j / e ≤ logShellRadius w p := by
  obtain ⟨m,hm⟩ := hd
  let x := unif w ^ m
  let k := logPeakIndex p e
  let q := ‖((p : ℕ) : completionAt K w)‖
  have hx : x ≠ 0 := pow_ne_zero _ (unif_ne_zero w)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hxv : ordp K w x = (e : ℝ)⁻¹ := by
    dsimp only [x]
    rw [ordp_pow', ordp_unif, hm, Nat.cast_mul]
    have hm' : 0 < m := by by_contra! h; have := ramIdx_pos' w; simp [show m = 0 by omega] at hm; omega
    field_simp
  have hx1 : ‖(1+x) - 1‖ < 1 := by
    rw [add_sub_cancel_left, norm_eq_rpow_ordp w hx, hxv]
    exact Real.rpow_lt_one (norm_residueChar_pos w).le (norm_residueChar_lt_one w) (inv_pos.mpr he')
  let L := padicLog (1+x)
  let a := (termOrderNumerator p e ((p : ℕ)^k) : ℝ) / e
  have hLnorm : ‖L‖ = q ^ a := norm_log_eq_peak hw hx hxv he hno
  have hp0 : ((p : ℕ) : completionAt K w) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hpos : 0 < q := norm_pos_iff.mpr hp0
  have hL := norm_pos_iff.mp (hLnorm ▸ Real.rpow_pos_of_pos hpos _)
  have hLv : ordp K w L = a := by
    have h := (norm_eq_rpow_ordp w hL).symm.trans hLnorm
    rw [hw] at h
    exact (Real.rpow_right_inj hpos (norm_natCast_lt_one_completion hw).ne).mp h
  let y := (2 * ((p : ℕ) : completionAt K w))⁻¹ * L
  have hy : y ∈ Iut.logShell (completionAt K w) p := ⟨1+x,hx1,rfl⟩
  have h2p := mul_ne_zero (two_ne_zero (α := completionAt K w)) hp0
  have hy0 : y ≠ 0 := mul_ne_zero (inv_ne_zero h2p) hL
  obtain ⟨z, _, _, hmax, hrad⟩ := exists_isGreatest_logShellRadius (p := p) hw
  have horder : ordp K w z ≤ ordp K w y := by
    unfold ordp
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hy0) (hmax _ hy)))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (residueChar_prime w).one_le)))
  dsimp only [y] at horder
  rw [ordp_mul _ _ _ (inv_ne_zero h2p) hL, ordp_inv, ordp_mul _ _ _ two_ne_zero hp0,
    ordp_natCast_prime hw, ordp_two, hw, hLv] at horder
  have hmin : termOrderNumerator p e ((p : ℕ)^k) ≤ termOrderNumerator p e ((p : ℕ)^j) := by
    rcases eq_or_ne ((p : ℕ)^j) ((p : ℕ)^k) with h | h
    · rw [h]
    · exact ((dominant_term p e hno).2.2 _ (pow_pos p.2.pos j) h).le
  have hbound : a ≤ (p : ℝ)^j/e - j := by
    have h := div_le_div_of_nonneg_right (Int.cast_le (R := ℝ).mpr hmin) he'.le
    dsimp only [a]
    refine h.trans_eq ?_
    simp only [termOrderNumerator, Nat.factorization_pow_self p.2, Int.cast_sub, Int.cast_natCast,
      Nat.cast_pow, Int.cast_mul]
    field_simp
    push_cast
    rfl
  rw [hrad]
  linarith only [horder,hbound]

/-- At a place ramified to an order divisible by the odd auxiliary prime ℓ
away from p, the bound holds for every term of denominator p^j. -/
theorem logShellRadius_ge_prime_power_term {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (hne : (p : ℕ) ≠ ℓ) (hd : ℓ ∣ ramIdx K w) (j : ℕ) :
    1 + (j : ℝ) - (p : ℝ)^j / ℓ ≤ logShellRadius w p := by
  have h := logShellRadius_ge_of_subindex w hw hℓ.pos hd (prime_not_break p.2 hℓ hodd hne) j
  split_ifs at h <;> linarith

/-- A logarithmic lower bound obtained by using the term with denominator
p^{⌊log_p ℓ⌋}. The bound measures the extra contribution when p is small
compared to the auxiliary prime. -/
theorem logShellRadius_ge_log_ratio {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (hne : (p : ℕ) ≠ ℓ) (hd : ℓ ∣ ramIdx K w) :
    Real.log ℓ / Real.log p - (p : ℝ)⁻¹ ≤ logShellRadius w p := by
  let k := Nat.log p ℓ
  let u := Real.log ℓ / Real.log p - (k : ℝ)
  have hp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hlog := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast p.2.one_lt)
  have hk : (p : ℝ)^k ≤ ℓ := by exact_mod_cast Nat.pow_log_le_self p hℓ.ne_zero
  have hk' : (ℓ : ℝ) < (p : ℝ)^(k+1) := by exact_mod_cast Nat.lt_pow_succ_log_self p.2.one_lt ℓ
  have hkl := Real.log_le_log (pow_pos hp k) hk
  have hk'l := Real.log_lt_log hl hk'
  rw [Real.log_pow] at hkl hk'l
  push_cast at hk'l
  have hu : 0 ≤ u := sub_nonneg.mpr ((le_div_iff₀ hlog).mpr hkl)
  have hu' : u ≤ 1 := by
    dsimp only [u]
    linarith only [(div_lt_iff₀ hlog).mpr hk'l]
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-Real.log p))
    (sub_nonneg.mpr hu') hu (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_neg, Real.exp_log hp] at hc
  have hex : u * -Real.log p = Real.log ((p : ℝ)^k) - Real.log ℓ := by
    rw [Real.log_pow]
    dsimp only [u]
    field_simp
    ring
  rw [hex,Real.exp_sub,Real.exp_log (pow_pos hp k),Real.exp_log hl] at hc
  have hsmall := mul_le_mul_of_nonneg_right hu' (inv_pos.mpr hp).le
  have hterm := logShellRadius_ge_prime_power_term w hw hℓ hodd hne hd k
  have hfrac : Real.log ℓ / Real.log p = u + k := (sub_add_cancel _ _).symm
  rw [hfrac]
  linarith only [hc,hsmall,hterm]

/-- At a place whose absolute ramification index is divisible by an odd prime
ℓ distinct from the residue characteristic, the shell supplies at least
1 − 1/ℓ in normalized radius, including in the wild range. -/
theorem logShellRadius_ge_of_dvd_ramIdx {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hodd : ℓ ≠ 2) (hne : (p : ℕ) ≠ ℓ)
    (hd : ℓ ∣ ramIdx K w) : 1 - (ℓ : ℝ)⁻¹ ≤ logShellRadius w p := by
  simpa using logShellRadius_ge_prime_power_term w hw hℓ hodd hne hd 0

/-- Exact log-shell radius when e is different from all the integers
p^j (p−1). A uniformizer gives a logarithm attaining the largest possible
norm. This includes wild extensions whenever e avoids those integers. -/
theorem logShellRadius_eq_of_no_break {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p)
    (hno : ∀ j : ℕ, (p : ℕ)^j * ((p : ℕ)-1) ≠ ramIdx K w) :
    let e := ramIdx K w
    let k := logPeakIndex p e
    logShellRadius w p = 1 + (if (p : ℕ) = 2 then 1 else 0) +
      (k : ℝ) - (p : ℝ)^k / e := by
  let e := ramIdx K w
  let k := logPeakIndex p e
  let N := (p : ℕ)^k
  let x := unif w
  let q := ‖((p : ℕ) : completionAt K w)‖
  let a := (termOrderNumerator p e N : ℝ) / e
  let L := padicLog (1+x)
  have hp0 : ((p : ℕ) : completionAt K w) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hq : q < 1 := norm_natCast_lt_one_completion hw
  have hpos : 0 < q := norm_pos_iff.mpr hp0
  have he : 0 < e := ramIdx_pos' w
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hx : x ≠ 0 := unif_ne_zero w
  have hxv : ordp K w x = (e : ℝ)⁻¹ := ordp_unif w
  have hnx := norm_eq_rpow_of_ordp w hx hxv
  have hLnorm : ‖L‖ = q ^ a := norm_log_eq_peak hw hx hxv he hno
  have hL : L ≠ 0 := norm_pos_iff.mp (hLnorm ▸ Real.rpow_pos_of_pos hpos _)
  have hLv : ordp K w L = a := by
    have h := (norm_eq_rpow_ordp w hL).symm.trans hLnorm
    rw [hw] at h
    exact (Real.rpow_right_inj hpos hq.ne).mp h
  have hx1 : ‖(1+x) - 1‖ < 1 := by
    rw [add_sub_cancel_left, hnx]
    exact Real.rpow_lt_one (norm_residueChar_pos w).le (norm_residueChar_lt_one w) (inv_pos.mpr he')
  let y := (2 * ((p : ℕ) : completionAt K w))⁻¹ * L
  have h2p := mul_ne_zero (two_ne_zero (α := completionAt K w)) hp0
  have hy : y ∈ Iut.logShell (completionAt K w) p := ⟨1+x, hx1, rfl⟩
  have hy0 : y ≠ 0 := mul_ne_zero (inv_ne_zero h2p) hL
  have hmax (z : completionAt K w) (hz : z ∈ Iut.logShell (completionAt K w) p) : ‖z‖ ≤ ‖y‖ := by
    obtain ⟨u, hu, rfl⟩ := hz
    dsimp only [y]
    rw [norm_mul, norm_mul, hLnorm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_padicLog_le_of_forall_le (Real.rpow_nonneg hpos.le _)
    intro m
    have hm : ‖logTerm u m‖ ≤ ‖logTerm (1+x) m‖ := by
      rw [norm_logTerm, norm_logTerm, add_sub_cancel_left, hnx]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_le_rpow_of_norm_lt_one w hu) _)
        (by positivity)
    apply hm.trans
    rw [logTerm_norm_eq hw hx hxv he m]
    apply Real.rpow_le_rpow_of_exponent_ge hpos hq.le
    apply div_le_div_of_nonneg_right _ he'.le
    rcases eq_or_ne (m+1) N with h | h
    · rw [h]
    · exact_mod_cast ((dominant_term p e hno).2.2 _ (Nat.succ_pos m) h).le
  obtain ⟨z, hz, _, hzmax, hrad⟩ := exists_isGreatest_logShellRadius (p := p) hw
  have hnorm : ‖z‖ = ‖y‖ := (hmax _ hz).antisymm (hzmax _ hy)
  have heq : ordp K w z = ordp K w y := by unfold ordp; rw [hnorm]
  have ha : a = (p : ℝ)^k / e - k := by
    dsimp only [a, termOrderNumerator, N]
    rw [Nat.factorization_pow_self p.2]
    push_cast
    field_simp
  change logShellRadius w p = 1 + _ + (k : ℝ) - (p : ℝ)^k / e
  rw [hrad, heq]
  dsimp only [y]
  rw [ordp_mul w _ _ (inv_ne_zero h2p) hL, ordp_inv,
    ordp_mul _ _ _ two_ne_zero hp0, ordp_natCast_prime hw, ordp_two, hw, hLv, ha]
  ring

end
end MochizukiABC
