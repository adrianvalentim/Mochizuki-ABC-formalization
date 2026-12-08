import MochizukiABC.StepXI

namespace MochizukiABC

open Iut Iut.LocalConstruct PadicLogVolume NumberField

/-- At the first breakpoint, the logarithm of every principal unit has
norm at most the norm of a uniformizer. The two largest terms can tie. -/
theorem norm_padicLog_le_firstBreak {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p)
    (he : ramIdx K w = (p : ℕ) - 1) {u : completionAt K w} (hu : ‖u-1‖ < 1) :
    ‖padicLog u‖ ≤ ‖((p : ℕ) : completionAt K w)‖ ^ ((ramIdx K w : ℝ)⁻¹) := by
  let r := ‖((p : ℕ) : completionAt K w)‖ ^ ((ramIdx K w : ℝ)⁻¹)
  have hr : 0 ≤ r := Real.rpow_nonneg (norm_nonneg _) _
  have hd : ‖u-1‖ ≤ r := by simpa [r,hw] using norm_le_rpow_of_norm_lt_one w hu
  have he' : (ramIdx K w : ℝ) = (p : ℝ)-1 := by rw [he, Nat.cast_sub p.2.one_le, Nat.cast_one]
  have ht : 1/((p:ℝ)-1) = (ramIdx K w : ℝ)⁻¹ := by rw [he',one_div]
  apply norm_padicLog_le_of_forall_le hr
  intro m
  rw [norm_logTerm]
  cases m with
  | zero => simpa using hd
  | succ m =>
    let n := m+2
    have hn : 2 ≤ n := by dsimp [n]; omega
    have hpow := rpow_pow_le_mul_norm_natCast p.2 (norm_natCast_lt_one_completion hw) ht.le hn
    rw [ht, sub_self, Real.rpow_zero, one_mul] at hpow
    change r ^ (n-1) ≤ ‖(n : completionAt K w)‖ at hpow
    have hnpos : 0 < ‖(n : completionAt K w)‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
    change ‖u-1‖ ^ n * ‖(n : completionAt K w)‖⁻¹ ≤ r
    rw [← div_eq_mul_inv, div_le_iff₀ hnpos]
    calc _ ≤ r^n := pow_le_pow_left₀ (norm_nonneg _) hd _
         _ = r * r^(n-1) := by simp [n,pow_succ,r,mul_comm]
         _ ≤ _ := mul_le_mul_of_nonneg_left hpow hr

/-- For odd p at e=p−1, cancellation can shrink the logarithmic hull by
at most one valuation step. The two displayed values exhaust its radius. -/
theorem logShellRadius_firstBreak {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p) (hp : (p : ℕ) ≠ 2)
    (he : ramIdx K w = (p : ℕ) - 1) :
    logShellRadius w p = 1 - 1/(ramIdx K w : ℝ) ∨
    logShellRadius w p = 1 - 2/(ramIdx K w : ℝ) := by
  have hp3 : 3 ≤ (p : ℕ) := by have := p.2.two_le; omega
  have hp3' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  have he0 : (0:ℝ) < ramIdx K w := by exact_mod_cast ramIdx_pos' w
  have he' : (ramIdx K w : ℝ) = (p : ℝ)-1 := by rw [he, Nat.cast_sub p.2.one_le, Nat.cast_one]
  have hceil : ⌈(ramIdx K w : ℝ) / ((p:ℝ)-2)⌉ = 2 := by
    rw [Int.ceil_eq_iff, he']
    norm_num
    have hden : 0 < (p:ℝ)-2 := by linarith only [hp3']
    exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩
  have hlo := (logShellRadius_bounds w hw).1
  simp only [logLatticeA,if_neg hp,add_zero,hceil,Int.cast_ofNat] at hlo
  obtain ⟨z,hz,hz0,_,hrad⟩ := exists_isGreatest_logShellRadius (p := p) hw
  obtain ⟨u,hu,rfl⟩ := hz
  let y := padicLog u
  have hy : y ≠ 0 := right_ne_zero_of_mul hz0
  have hmax := norm_padicLog_le_firstBreak w hw he hu
  have hnorm := norm_eq_rpow_ordp w hy
  rw [hw] at hnorm
  change ‖y‖ ≤ _ at hmax
  rw [hnorm] at hmax
  have hp0 : ((p : ℕ) : completionAt K w) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hord := (Real.rpow_le_rpow_left_iff_of_base_lt_one (norm_pos_iff.mpr hp0)
    (norm_natCast_lt_one_completion hw)).mp hmax
  change logShellRadius w p = -ordp K w (_ * y) at hrad
  rw [ordp_mul _ _ _ (inv_ne_zero (mul_ne_zero two_ne_zero hp0)) hy, ordp_inv,
    ordp_mul _ _ _ two_ne_zero hp0, ordp_natCast_prime hw, ordp_two, hw, if_neg hp] at hrad
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨m,hm,_⟩ := exists_pow_eq_zpow_mul (N := ramIdx K w) hw hy dvd_rfl
  have h1 : (1:ℝ) ≤ m := by
    rw [hm, ← div_le_iff₀' he0,one_div]
    exact hord
  have h2 : (m:ℝ) ≤ 2 := by
    rw [hm, ← le_div_iff₀' he0, div_eq_mul_inv]
    linarith only [hrad,hlo]
  have hm12 : m = 1 ∨ m = 2 := by
    have : (1:ℤ) ≤ m := by exact_mod_cast h1
    have : m ≤ (2:ℤ) := by exact_mod_cast h2
    omega
  have hmvol : ordp K w y = (m:ℝ) / ramIdx K w := (eq_div_iff he0.ne').mpr (by linarith only [hm])
  rcases hm12 with h | h
  · left
    rw [hrad,hmvol,h]
    push_cast
    ring
  · right
    rw [hrad,hmvol,h]
    push_cast
    ring

end MochizukiABC
