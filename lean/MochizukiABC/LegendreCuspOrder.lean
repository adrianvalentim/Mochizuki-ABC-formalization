import Iut.Tripod.Height
import Iut.Arakelov.LineBundle

namespace MochizukiABC

open Iut Iut.Tripod NumberField WithZero WeierstrassCurve
open scoped WithZero Real Classical

/-- The largest pole order among λ, 1/λ and 1/(1−λ), measured in integral
uniformizer units. At most one of these three pole orders is positive. -/
noncomputable def legendreCuspDepth {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰) (l : K) : ℤ :=
  max |log (v l)| (-log (v (l - 1)))

/-- The pole order of j equals twice the cusp depth, after subtracting the
order of 256 and truncating at zero. This includes j=0. -/
theorem legendreJ_poleOrder_eq {K : Type*} [Field K] [NeZero (2 : K)]
    (v : Valuation K ℤᵐ⁰) {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) (h256 : v 256 ≤ 1) :
    max 0 (log (v (legendreJ l))) = max 0 (2 * legendreCuspDepth v l + log (v 256)) := by
  have hv : v l ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have hv1 : v (l-1) ≠ 0 := (Valuation.ne_zero_iff _).2 (sub_ne_zero.mpr h1)
  have hv256 : v 256 ≠ 0 := by
    rw [show (256:K) = 2^8 by norm_num, map_pow]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (NeZero.ne 2))
  have hvc : log (v 256) ≤ 0 := by simpa using (log_le_log hv256 one_ne_zero).2 h256
  unfold legendreCuspDepth
  rcases legendre_valuation_cases v (l := l) with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · have h := log_valuation_legendreJ v h0 h1 (hc ▸ one_ne_zero)
    have hx : log (v l) < 0 := by simpa using (log_lt_log hv one_ne_zero).2 ha
    rw [h,hb,hc,log_one,abs_of_neg hx]
    omega
  · have h := log_valuation_legendreJ v h0 h1 (hc ▸ one_ne_zero)
    have hx : log (v (l-1)) < 0 := by simpa using (log_lt_log hv1 one_ne_zero).2 hb
    rw [h,ha,hc,log_one,abs_zero]
    omega
  · have h := max_log_valuation_legendreJ_le v h0 h1 h256
    simp only [legendreBound, ha, hb, log_one, neg_zero, max_self, add_zero, mul_zero] at h
    rw [ha,hb,log_one,abs_zero]
    omega
  · have h := log_valuation_legendreJ v h0 h1 (hc ▸ pow_ne_zero _ hv)
    have hx : 0 < log (v l) := by simpa using (log_lt_log one_ne_zero hv).2 ha
    rw [h,hb,hc,log_pow,abs_of_pos hx]
    simp only [nsmul_eq_mul]
    omega

/-- Cusp proximity with the product-formula normalization of `FinitePlace`, so
one uniformizer contributes the residue degree times the log of its prime. -/
noncomputable def legendreCuspProximity {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) (l : K) : ℝ :=
  max |Real.log (w l)| (-Real.log (w (1-l)))

private theorem posLog_eq_weight_poleOrder {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) (y : K) :
    log⁺ (w y) = ((max 0 (log (w.maximalIdeal.valuation K y)) : ℤ) : ℝ) * finWeight w := by
  by_cases hy : y = 0
  · simp [hy]
  rw [posLog_apply_eq w hy, Int.cast_max, Int.cast_zero, mul_comm]

private theorem cuspProximity_eq_weight_depth {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    legendreCuspProximity w l = (legendreCuspDepth (w.maximalIdeal.valuation K) l : ℝ) * finWeight w := by
  rw [legendreCuspProximity, log_apply_eq w h0, log_apply_eq w (sub_ne_zero.mpr h1.symm),
    Valuation.map_sub_swap _ 1 l, legendreCuspDepth, Int.cast_max, Int.cast_abs, Int.cast_neg,
    max_mul_of_nonneg _ _ (finWeight_pos w).le, abs_mul, neg_mul]
  change max (_ * |finWeight w|) _ = _
  rw [abs_of_nonneg (finWeight_pos w).le]
  rfl

/-- At every finite place, the full dyadic correction is 8 log|2|. At odd
places this correction vanishes. -/
theorem posLog_legendreJ_eq_cusp {K : Type*} [Field K] [NumberField K] (w : FinitePlace K)
    {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    log⁺ (w (legendreJ l)) = max 0 (2 * legendreCuspProximity w l + 8 * Real.log (w 2)) := by
  let v := w.maximalIdeal.valuation K
  rw [posLog_eq_weight_poleOrder, legendreJ_poleOrder_eq _ h0 h1 (valuation_256_le_one w),
    cuspProximity_eq_weight_depth w h0 h1, log_apply_eq w (by norm_num : (2:K) ≠ 0),
    show (256:K) = 2^8 by norm_num, map_pow, log_pow]
  push_cast
  rw [max_mul_of_nonneg _ _ (finWeight_pos w).le, zero_mul]
  congr 1
  change _ = 2 * ((legendreCuspDepth v l : ℝ) * finWeight w) + 8 * (_ * finWeight w)
  norm_num [nsmul_eq_mul,v]
  ring

/-- The odd-place cusp identity at arbitrary number-field degree, including
parameters with vanishing j-invariant. -/
theorem posLog_legendreJ_eq_twice_cusp {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) (hodd : residueChar w ≠ 2) {l : K} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    log⁺ (w (legendreJ l)) = 2 * legendreCuspProximity w l := by
  rw [posLog_legendreJ_eq_cusp w h0 h1, log_apply_eq w (by norm_num : (2:K) ≠ 0),
    valuation_two_eq_one_of_ne hodd, log_one, Int.cast_zero, zero_mul, mul_zero, add_zero]
  exact max_eq_right (mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _)))

/-- The integral local height of the stable Legendre curve, extended by zero at
good places, has an exact cusp-order formula in its own field of definition. -/
theorem legendreLocalOrder_eq_cuspDepth (P : CurveProviders) (x : Pt)
    (w : FinitePlace (P.curve x).F) :
    ((P.localData x).hv w : ℤ) = max 0
      (2 * legendreCuspDepth (w.maximalIdeal.valuation _) (genC' P x) +
        log (w.maximalIdeal.valuation (P.curve x).F 256)) := by
  have h0 : genC' P x ≠ 0 := ne_zero_of_legendre_isElliptic
  have h1 : genC' P x ≠ 1 := ne_one_of_legendre_isElliptic
  rw [← legendreJ_poleOrder_eq _ h0 h1 (valuation_256_le_one w), ← curve_j_eq_legendreJ]
  have hlocal : (((P.localData x).hv w : ℕ) : ℝ) * finWeight w = log⁺ (w (P.curve x).E.j) := by
    change ((if h : w ∈ (P.curve x).badAll then (P.tate x).qOrder w h else 0 : ℕ) : ℝ) * _ = _
    by_cases h : w ∈ (P.curve x).badAll
    · rw [dif_pos h, posLog_j_eq_of_mem_badAll P x h, finWeight, mul_assoc]
    · rw [dif_neg h, posLog_j_eq_zero_of_not_mem_badAll P x h, Nat.cast_zero, zero_mul]
  rw [posLog_eq_weight_poleOrder] at hlocal
  exact_mod_cast mul_right_cancel₀ (finWeight_pos w).ne' hlocal

/-- At an odd place of multiplicative reduction the Tate order is precisely
twice the integral Legendre cusp depth, independently of the auxiliary prime. -/
theorem qOrder_eq_twice_legendreCuspDepth (P : CurveProviders) (x : Pt)
    (w : FinitePlace (P.curve x).F) (hodd : residueChar w ≠ 2) (hw : w ∈ (P.curve x).badAll) :
    ((P.tate x).qOrder w hw : ℤ) = 2 * legendreCuspDepth (w.maximalIdeal.valuation _) (genC' P x) := by
  have h := legendreLocalOrder_eq_cuspDepth P x w
  change ((if h : w ∈ (P.curve x).badAll then (P.tate x).qOrder w h else 0 : ℕ) : ℤ) = _ at h
  have h256 : w.maximalIdeal.valuation (P.curve x).F 256 = 1 := by
    rw [show (256 : (P.curve x).F) = 2^8 by norm_num, map_pow, valuation_two_eq_one_of_ne hodd, one_pow]
  rw [dif_pos hw, h256, log_one, add_zero, max_eq_right] at h
  · exact h
  · exact mul_nonneg (by norm_num) ((abs_nonneg _).trans (le_max_left _ _))

/-- Summing the cusp identity costs at most 8 log 2 per field degree. The
constant is uniform over all fields and parameters, including dyadic poles. -/
theorem legendreCuspHeight_error {K : Type*} [Field K] [NumberField K] {l : K}
    (h0 : l ≠ 0) (h1 : l ≠ 1) :
    0 ≤ 2 * (∑ᶠ w : FinitePlace K, legendreCuspProximity w l) - finHeight (legendreJ l) ∧
    2 * (∑ᶠ w : FinitePlace K, legendreCuspProximity w l) - finHeight (legendreJ l) ≤
      8 * Module.finrank ℚ K * Real.log 2 := by
  let c := fun w : FinitePlace K => legendreCuspProximity w l
  let b := fun w : FinitePlace K => -Real.log (w 2)
  let j := fun w : FinitePlace K => log⁺ (w (legendreJ l))
  have h2 : (2:K) ≠ 0 := by norm_num
  have hc : Function.HasFiniteSupport c := by
    refine ((FinitePlace.hasFiniteMulSupport h0).union
      (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr h1.symm))).subset ?_
    intro w hw
    by_contra hn
    rcases not_or.mp (show ¬ (w l ≠ 1 ∨ w (1-l) ≠ 1) from hn) with ⟨ha,hb⟩
    exact hw (by simp [c,legendreCuspProximity,not_not.mp ha,not_not.mp hb])
  have hb : Function.HasFiniteSupport b := (FinitePlace.hasFiniteMulSupport h2).subset
    (fun w hw hunit => hw (by simp [b,hunit]))
  have hsum : (∑ᶠ w, b w) = Module.finrank ℚ K * Real.log 2 := by
    have h := Arakelov.ArithLineBundle.finsum_finDeg_principal (2:K) h2
    simp only [Arakelov.ArithLineBundle.finDeg_principal] at h
    rw [show (2:K) = ((2:ℕ):K) by rfl, Algebra.norm_natCast] at h
    push_cast at h
    rw [abs_of_nonneg (by positivity), Real.log_pow] at h
    exact h
  have hlocal (w : FinitePlace K) : 0 ≤ 2*c w - j w ∧ 2*c w - j w ≤ 8*b w := by
    have hlog : Real.log (w 2) ≤ 0 := Real.log_nonpos (apply_nonneg _ _)
      (IsNonarchimedean.apply_natCast_le_one (f := w) (n := 2) (fun a b => FinitePlace.add_le w a b))
    have hcn : 0 ≤ c w := (abs_nonneg _).trans (le_max_left _ _)
    change 0 ≤ 2*c w - log⁺ (w (legendreJ l)) ∧ 2*c w - log⁺ (w (legendreJ l)) ≤ 8*(-Real.log (w 2))
    rw [posLog_legendreJ_eq_cusp w h0 h1]
    change 0 ≤ 2*c w - max 0 (2*c w + 8*Real.log (w 2)) ∧ _
    exact ⟨sub_nonneg.mpr (max_le (by linarith) (by linarith)),
      by linarith only [le_max_right 0 (2*c w + 8*Real.log (w 2))]⟩
  have h2c : Function.HasFiniteSupport (fun w => 2*c w) := hc.mul_right _
  have h8b : Function.HasFiniteSupport (fun w => 8*b w) := hb.mul_right _
  have hsub : Function.HasFiniteSupport (fun w => 2*c w - j w) := h2c.sub (hasFiniteSupport_posLog _)
  change 0 ≤ 2*(∑ᶠ w, c w) - (∑ᶠ w, j w) ∧
    2*(∑ᶠ w, c w) - (∑ᶠ w, j w) ≤ 8*(Module.finrank ℚ K : ℝ)*Real.log 2
  rw [mul_finsum, ← finsum_sub_distrib h2c (hasFiniteSupport_posLog _)]
  refine ⟨finsum_nonneg fun w => (hlocal w).1, ?_⟩
  calc _ ≤ ∑ᶠ w, 8*b w := finsum_le_finsum' hsub h8b fun w => (hlocal w).2
       _ = 8*(Module.finrank ℚ K : ℝ)*Real.log 2 := by rw [← mul_finsum,hsum,mul_assoc]

/-- The Legendre height used in IV is twice the sum of finite cusp proximities
per field degree up to an absolute dyadic error, on every tripod point. -/
theorem tripodHeight_cusp_error (P : CurveProviders) (x : Pt) :
    let F := (P.curve x).F
    let c := (2 * ∑ᶠ w : FinitePlace F, legendreCuspProximity w (genC' P x)) / Module.finrank ℚ F
    0 ≤ c - P.h x ∧ c - P.h x ≤ 8 * Real.log 2 := by
  have hb := legendreCuspHeight_error (l := genC' P x)
    ne_zero_of_legendre_isElliptic ne_one_of_legendre_isElliptic
  rw [← curve_j_eq_legendreJ, ← finrank_mul_h_eq_finHeight] at hb
  have hn : 0 < (Module.finrank ℚ (P.curve x).F : ℝ) := by exact_mod_cast Module.finrank_pos
  dsimp only
  constructor
  · apply sub_nonneg.mpr
    exact (le_div_iff₀ hn).mpr (by linarith only [hb.1])
  · apply sub_le_iff_le_add.mpr
    exact (div_le_iff₀ hn).mpr (by linarith only [hb.2])

end MochizukiABC
