import MochizukiABC.WildShell
import Iut.LogLink.Local

namespace MochizukiABC

open Iut Iut.LocalConstruct NumberField PadicLogVolume
open scoped Valued

private theorem exists_binomial_correction {k : Type*} [NormedField k] [IsUltrametricDist k]
    {p : ℕ} (hp : p.Prime) {x : k} (hx : ‖x‖ < 1) :
    ∃ r : k, ‖r-1‖ < 1 ∧ (1+x)^p - 1 = (p:k)*x*r + x^p := by
  let r : k := ∑ i ∈ Finset.Ioo 0 p, x^(i-1) * ((p.choose i / p : ℕ) : k)
  refine ⟨r, ?_, ?_⟩
  · have hmem : 1 ∈ Finset.Ioo 0 p := Finset.mem_Ioo.mpr ⟨one_pos,hp.one_lt⟩
    dsimp only [r]
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [tsub_self, pow_zero, Nat.choose_one_right, Nat.div_self hp.pos, Nat.cast_one,
      mul_one, add_sub_cancel_left]
    apply lt_of_le_of_lt _ hx
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_erase.mp hi
    have := (Finset.mem_Ioo.mp hi₂).1
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (by positivity)
      (IsUltrametricDist.norm_natCast_le_one _ _)).trans
        (pow_le_of_le_one (norm_nonneg _) hx.le (by omega))
  · have heq := add_pow_prime_eq hp x (1:k)
    simp only [one_pow,mul_one] at heq
    rw [add_comm 1 x,heq]
    dsimp only [r]
    ring

/-- On the critical ball, reduction of the two extreme binomial terms determines
whether the logarithm reaches the norm of the uniformizer. -/
theorem norm_padicLog_firstBreak {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
    [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
    [CompleteSpace k] [CharZero k] {p : ℕ} (hp : p.Prime) (hodd : Odd p) {π a : k}
    (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) (hπp : ‖π‖^(p-1) = ‖(p:k)‖) (ha : ‖a‖ ≤ 1) :
    ‖padicLog (1 + π*a)‖ ≤ ‖π‖ ∧
      (‖padicLog (1 + π*a)‖ = ‖π‖ ↔ ‖a + (π^(p-1)/(p:k)) * a^p‖ = 1) := by
  have hp₀ : (p:k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpk : ‖(p:k)‖ < 1 := by
    rw [←hπp]
    exact pow_lt_one₀ (norm_nonneg _) hπ (by have := hp.two_le; omega)
  have hx : ‖π*a‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hπ
  obtain ⟨r,hr,hrpow⟩ := exists_binomial_correction hp hx
  let c := π^(p-1)/(p:k)
  let B := a*r + c*a^p
  let A := a + c*a^p
  have hc : ‖c‖ = 1 := by simp [c, norm_div, norm_pow, hπp, hp₀]
  have hr₁ : ‖r‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max (r-1) 1).trans (max_le hr.le (norm_one.le))
  have hca : ‖c*a^p‖ ≤ 1 := by
    rw [norm_mul, hc, one_mul, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ha
  have hB : ‖B‖ ≤ 1 := by
    apply (IsUltrametricDist.norm_add_le_max _ _).trans (max_le _ hca)
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hr₁
  have hA : ‖A‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hca)
  have hsmall : ‖B-A‖ < 1 := by
    have h : B-A = a*(r-1) := by dsimp only [B,A]; ring
    rw [h,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans_lt hr
  have hBA : ‖B‖ = 1 ↔ ‖A‖ = 1 := by
    constructor
    · intro hb
      by_contra h
      have := (IsUltrametricDist.norm_add_le_max (B-A) A).trans_lt
        (max_lt hsmall (lt_of_le_of_ne hA h))
      simp [hb] at this
    · intro h
      have hlt : ‖B-A‖ < ‖A‖ := hsmall.trans_eq h.symm
      simpa [h] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
        |>.trans (max_eq_right hlt.le)
  have heq : (1+π*a)^p - 1 = (p:k)*π*B := by
    rw [hrpow]
    dsimp only [B,c]
    rw [mul_pow, show π^p = π*π^(p-1) by
      conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, pow_succ']]
    field_simp
  have hpow : ‖(1+π*a)^p - 1‖ ≤ ‖2*(p:k)‖ := by
    rw [heq, norm_mul, norm_mul, norm_mul, norm_two_eq_one hp hpk hodd, one_mul]
    exact (mul_le_of_le_one_right (by positivity) hB).trans
      (mul_le_of_le_one_right (norm_nonneg _) hπ.le)
  have hlog := LogLink.norm_padicLog_one_add hp hpk hpow
  rw [add_sub_cancel, padicLog_pow hp hpk (by simpa using hx), norm_mul, heq, norm_mul,
    norm_mul] at hlog
  have hnorm : ‖padicLog (1+π*a)‖ = ‖π‖*‖B‖ := by
    rw [mul_assoc] at hlog
    exact mul_left_cancel₀ (norm_pos_iff.mpr hp₀).ne' hlog
  rw [hnorm]
  refine ⟨mul_le_of_le_one_right (norm_nonneg _) hB, ?_⟩
  rw [←hBA]
  exact mul_eq_left₀ (norm_pos_iff.mpr hπ₀).ne'

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

private theorem norm_unif_pow_firstBreak (w : FinitePlace K) (hw : residueChar w = p)
    (he : ramIdx K w = (p:ℕ)-1) :
    ‖unif w‖^((p:ℕ)-1) = ‖((p:ℕ):completionAt K w)‖ := by
  have hπ := norm_eq_rpow_of_ordp w (unif_ne_zero w) (ordp_unif w)
  rw [← he, hπ, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    inv_mul_cancel₀ (by exact_mod_cast (ramIdx_pos' w).ne'), Real.rpow_one, hw]

/-- The leading coefficient of the critical p-th power, as an element of the
actual valuation ring at the selected place. Its reduction determines cancellation. -/
noncomputable def firstBreakCoeff (w : FinitePlace K) (hw : residueChar w = p)
    (he : ramIdx K w = (p:ℕ)-1) : Valued.integer (completionAt K w) :=
  ⟨unif w^((p:ℕ)-1) / ((p:ℕ):completionAt K w), by
    change Valued.v (unif w^((p:ℕ)-1) / ((p:ℕ):completionAt K w)) ≤ 1
    apply Valued.toNormedField.norm_le_one_iff.mp
    rw [norm_div,norm_pow,norm_unif_pow_firstBreak w hw he]
    exact div_self_le_one _⟩

theorem norm_firstBreakCoeff (w : FinitePlace K) (hw : residueChar w = p)
    (he : ramIdx K w = (p:ℕ)-1) : ‖(firstBreakCoeff w hw he : completionAt K w)‖ = 1 := by
  change ‖unif w^((p:ℕ)-1) / ((p:ℕ):completionAt K w)‖ = 1
  rw [norm_div,norm_pow,norm_unif_pow_firstBreak w hw he]
  exact div_self (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).ne'

/-- At the first ramification break, the upper possible radius occurs exactly
when the two leading terms survive together at some integral argument. -/
theorem logShellRadius_eq_firstBreak_iff_lift (w : FinitePlace K) (hw : residueChar w = p)
    (hodd : Odd (p:ℕ)) (he : ramIdx K w = (p:ℕ)-1) :
    logShellRadius w p = 1 - (ramIdx K w : ℝ)⁻¹ ↔
      ∃ a : completionAt K w, ‖a‖ ≤ 1 ∧
        ‖a + (unif w^((p:ℕ)-1) / ((p:ℕ):completionAt K w)) * a^(p:ℕ)‖ = 1 := by
  let π := unif w
  let m : completionAt K w := (2 * ((p:ℕ):completionAt K w))⁻¹
  have hπ₀ : π ≠ 0 := unif_ne_zero w
  have hp₀ : ((p:ℕ):completionAt K w) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hm : m ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hp₀)
  have hπnorm := norm_eq_rpow_of_ordp w hπ₀ (ordp_unif w)
  have hπ : ‖π‖ < 1 := by
    rw [hπnorm]
    apply Real.rpow_lt_one (norm_residueChar_pos w).le (norm_residueChar_lt_one w)
    exact inv_pos.mpr (by exact_mod_cast ramIdx_pos' w)
  have hπp := norm_unif_pow_firstBreak w hw he
  have href : ordp K w (m*π) = (ramIdx K w : ℝ)⁻¹ - 1 := by
    dsimp only [m,π]
    rw [ordp_mul w _ _ hm hπ₀, ordp_inv, ordp_mul _ _ _ two_ne_zero hp₀, ordp_two,
      hw, if_neg (by have := p.2.odd_iff.mp hodd; omega : (p:ℕ) ≠ 2), ordp_natCast_prime hw, ordp_unif]
    ring
  have hrep (u : completionAt K w) (hu : ‖u-1‖ < 1) :
      ∃ a : completionAt K w, ‖a‖ ≤ 1 ∧ u = 1 + π*a := by
    refine ⟨(u-1)/π, ?_, ?_⟩
    · rw [norm_div, div_le_one (norm_pos_iff.mpr hπ₀), hπnorm]
      exact norm_le_rpow_of_norm_lt_one w hu
    · field_simp
      ring
  obtain ⟨y,hy,hy₀,hymax,hrad⟩ := exists_isGreatest_logShellRadius (p := p) hw
  have hmaxcrit : logShellRadius w p = 1 - (ramIdx K w : ℝ)⁻¹ ↔ ‖y‖ = ‖m*π‖ := by
    rw [hrad, norm_eq_rpow_ordp w hy₀, norm_eq_rpow_ordp w (mul_ne_zero hm hπ₀),
      Real.rpow_right_inj (norm_residueChar_pos w) (norm_residueChar_lt_one w).ne, href]
    constructor <;> intro h <;> linarith only [h]
  rw [hmaxcrit]
  obtain ⟨u,hu,hyu⟩ := hy
  obtain ⟨b,hb,rfl⟩ := hrep u hu
  have hby := norm_padicLog_firstBreak p.2 hodd hπ₀ hπ hπp hb
  have hyvol : ‖y‖ = ‖m‖ * ‖padicLog (1 + π*b)‖ := by rw [hyu,norm_mul]
  constructor
  · intro h
    rw [hyvol, norm_mul] at h
    exact ⟨b,hb,hby.2.mp (mul_left_cancel₀ (norm_pos_iff.mpr hm).ne' h)⟩
  · rintro ⟨a,ha,har⟩
    have hlog := (norm_padicLog_firstBreak p.2 hodd hπ₀ hπ hπp ha).2.mpr har
    have hprin : ‖(1+π*a)-1‖ < 1 := by
      rw [add_sub_cancel_left,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt hπ
    have hmem : m * padicLog (1+π*a) ∈ Iut.logShell (completionAt K w) p := ⟨_,hprin,rfl⟩
    have hle := hymax _ hmem
    rw [norm_mul, hlog] at hle
    rw [norm_mul]
    exact (hyvol.le.trans (mul_le_mul_of_nonneg_left hby.1 (norm_nonneg _))).antisymm hle

private theorem residue_ne_zero_iff_norm_one (w : FinitePlace K)
    (b : Valued.integer (completionAt K w)) :
    IsLocalRing.residue _ b ≠ 0 ↔ ‖(b : completionAt K w)‖ = 1 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ← not_iff_not, Valuation.Integer.not_isUnit_iff_valuation_lt_one,
    ← Valued.toNormedField.norm_lt_one_iff]
  exact lt_iff_le_and_ne.trans (and_iff_right (Valued.toNormedField.norm_le_one_iff.mpr b.2))



/-- A residue-field criterion for the upper first-break radius. Only the value of
the polynomial b + c b^p on the residue field matters, where c is the reduction
of π^(p−1)/p. Every residue class is represented by an integral argument. -/
theorem logShellRadius_eq_firstBreak_iff_residue (w : FinitePlace K) (hw : residueChar w = p)
    (hodd : Odd (p:ℕ)) (he : ramIdx K w = (p:ℕ)-1) :
    logShellRadius w p = 1 - (ramIdx K w : ℝ)⁻¹ ↔
      ∃ b : Valued.ResidueField (completionAt K w),
        b + IsLocalRing.residue _ (firstBreakCoeff w hw he) * b^(p:ℕ) ≠ 0 := by
  rw [logShellRadius_eq_firstBreak_iff_lift w hw hodd he]
  let c := firstBreakCoeff w hw he
  have hred (a : Valued.integer (completionAt K w)) :=
    residue_ne_zero_iff_norm_one w (a + c * a^(p:ℕ))
  simp only [map_add, map_mul, map_pow] at hred
  constructor
  · rintro ⟨a,ha,hn⟩
    let z : Valued.integer (completionAt K w) := ⟨a, Valued.toNormedField.norm_le_one_iff.mp ha⟩
    exact ⟨IsLocalRing.residue _ z,(hred z).mpr hn⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective b
    exact ⟨a,Valued.toNormedField.norm_le_one_iff.mpr a.2,(hred a).mp hb⟩

end MochizukiABC
