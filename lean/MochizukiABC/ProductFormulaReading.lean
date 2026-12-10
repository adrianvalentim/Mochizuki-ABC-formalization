import MochizukiABC.DivisorEffectivity
import MochizukiABC.PilotSection

/-! # Product-formula calibration of divisor degrees

IUT III, Remark 3.9.6 relates small-region log-volume comparisons to ratios
of conversion between places. Here the inputs are ordinary arithmetic
divisors of one number field. We test what follows if an observable is
monotone and invariant under translation by classical principal divisors.
The constant archimedean divisor supplies a calibration in specified units.
-/

namespace MochizukiABC

open Iut Iut.Frobenioid NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

private noncomputable abbrev archUnit (K : Type*) [Field K] [NumberField K] : ArithDiv K :=
  rationalPlaceDivisor K .infinite

/-- Every real multiple of a fixed divisor can be bounded on both sides
by a constant archimedean divisor plus an ordinary principal divisor. The
archimedean error is bounded independently of the multiplier. The field
elements on the two sides can differ. -/
theorem principal_bounds_around_degree (X : ArithDiv K) :
    let d := degArith K X / Module.finrank ℚ K
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ∃ a b : Additive Kˣ,
      (t*d-C) • rationalPlaceDivisor K .infinite + classicalPrincipal K a ≤ t • X ∧
      t • X ≤ (t*d+C) • rationalPlaceDivisor K .infinite + classicalPrincipal K b := by
  let d := degArith K X / Module.finrank ℚ K
  let Z := X - d • archUnit K
  have hZ : Z ∈ ratFun K := ker_degArith_le (by
    change degArith K (X - d • archUnit K) = 0
    rw [map_sub, map_smul, degArith_rationalPlaceDivisor, smul_eq_mul]
    dsimp only [d]
    field_simp [ne_of_gt (LocalTheory.finrank_pos K)]
    ring)
  obtain ⟨B, hB⟩ := ratFun_classical_approximation hZ
  let C := ∑ v, |B v|
  have hC (v) : B v ≤ C := (le_abs_self _).trans
    (Finset.single_le_sum (fun w _ => abs_nonneg (B w)) (Finset.mem_univ v))
  refine ⟨C, Finset.sum_nonneg (fun v _ => abs_nonneg (B v)), fun t => ?_⟩
  obtain ⟨a, haf, hai⟩ := hB (-t)
  obtain ⟨b, hbf, hbi⟩ := hB t
  refine ⟨-a,b,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro w
    have h := haf w
    change -t * (X.1 w - d * 0) ≤ _ at h
    rw [map_neg]
    change (t*d-C) * 0 + -(classicalPrincipal K a).1 w ≤ t * X.1 w
    linarith
  · intro v
    have h := hai v
    change -t * (X.2 v - d * 1) ≤ _ at h
    rw [map_neg]
    change (t*d-C)*1 + -(classicalPrincipal K a).2 v ≤ t * X.2 v
    linarith only [h,hC v]
  · intro w
    have h := hbf w
    change t * (X.1 w - d * 0) ≤ _ at h
    change t * X.1 w ≤ (t*d+C) * 0 + (classicalPrincipal K b).1 w
    linarith
  · intro v
    have h := hbi v
    change t * (X.2 v - d * 1) ≤ _ at h
    change t * X.2 v ≤ (t*d+C)*1 + (classicalPrincipal K b).2 v
    linarith only [h,hC v]

/-- Integer calibration with bounded error on one archimedean line forces
bounded error on the entire line through each fixed divisor. Neither
additivity nor continuity of the reading is assumed. -/
theorem divisor_reading_bounded_error (F : ArithDiv K → ℝ) (hmono : Monotone F)
    (hprincipal : ∀ X a, F (X + classicalPrincipal K a) = F X)
    {c E : ℝ} (hc : 0 ≤ c)
    (harch : ∀ m : ℤ, |F ((m:ℝ) • rationalPlaceDivisor K .infinite) - c*m| ≤ E)
    (X : ArithDiv K) :
    ∃ B : ℝ, ∀ t : ℝ, |F (t • X) - t * (c * (degArith K X / Module.finrank ℚ K))| ≤ B := by
  let d := degArith K X / Module.finrank ℚ K
  obtain ⟨C, _, hC⟩ := principal_bounds_around_degree X
  have monoArch : Monotone (fun t : ℝ => F (t • archUnit K)) := by
    intro t u hu
    apply hmono
    constructor
    · intro w
      change t * 0 ≤ u * 0
      simp
    · intro v
      simpa only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,archUnit,rationalPlaceDivisor,mul_one] using hu
  refine ⟨E + c*(C+1),fun t => ?_⟩
  let m := ⌊t*d-C⌋
  let n := ⌈t*d+C⌉
  obtain ⟨a,b,ha,hb⟩ := hC t
  have hlo := hmono ha
  have hhi := hmono hb
  rw [hprincipal] at hlo hhi
  have hm := (monoArch (Int.floor_le (t*d-C))).trans hlo
  have hn := hhi.trans (monoArch (Int.le_ceil (t*d+C)))
  have hfm := (abs_le.mp (harch m)).1
  have hfn := (abs_le.mp (harch n)).2
  have hl := mul_le_mul_of_nonneg_left (Int.sub_one_lt_floor (t*d-C)).le hc
  have hu := mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one (t*d+C)).le hc
  change |F (t • X) - t*(c*d)| ≤ _
  change F ((m:ℝ) • archUnit K) ≤ _ at hm
  change _ ≤ F ((n:ℝ) • archUnit K) at hn
  change c*(t*d-C-1) ≤ c*m at hl
  change c*n ≤ c*(t*d+C+1) at hu
  apply abs_le.mpr
  constructor <;> linarith only [hm,hn,hfm,hfn,hl,hu]

/-- Exact behavior on positive integer tensor powers eliminates the bounded
error. It suffices to check the tensor-power law on the divisor in question. -/
theorem divisor_reading_eq_of_tensor_powers (F : ArithDiv K → ℝ) (hmono : Monotone F)
    (hprincipal : ∀ X a, F (X + classicalPrincipal K a) = F X)
    {c E : ℝ} (hc : 0 ≤ c)
    (harch : ∀ m : ℤ, |F ((m:ℝ) • rationalPlaceDivisor K .infinite) - c*m| ≤ E)
    (X : ArithDiv K) (hpow : ∀ n : ℕ, 0 < n → F ((n:ℝ) • X) = n * F X) :
    F X = c * (degArith K X / Module.finrank ℚ K) := by
  obtain ⟨B,hB⟩ := divisor_reading_bounded_error F hmono hprincipal hc harch X
  by_contra h
  let δ := |F X - c*(degArith K X / Module.finrank ℚ K)|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,hk⟩ := exists_nat_gt (B/δ)
  have hn : B < ((k+1:ℕ):ℝ)*δ := (div_lt_iff₀ hδ).mp
    (hk.trans (by exact_mod_cast Nat.lt_succ_self k))
  have hb := hB (k+1 : ℕ)
  rw [hpow _ (Nat.zero_lt_succ _), ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hb
  exact hn.not_ge hb

/-- A monotone additive reading that kills principal divisors is a single
multiple of the normalized arithmetic degree. No real-linearity or
continuity hypothesis is necessary. -/
theorem additive_reading_eq_degree (F : ArithDiv K →+ ℝ) (hmono : Monotone F)
    (hprincipal : ∀ a, F (classicalPrincipal K a) = 0) (X : ArithDiv K) :
    F X = F (rationalPlaceDivisor K .infinite) * (degArith K X / Module.finrank ℚ K) := by
  have hp : 0 ≤ F (archUnit K) := (map_zero F) ▸ hmono (show 0 ≤ archUnit K from
    ⟨fun _ => le_rfl,fun _ => zero_le_one⟩)
  apply divisor_reading_eq_of_tensor_powers F hmono (fun Y a => by rw [map_add,hprincipal,add_zero])
    hp (E := 0) _ X
  · intro n _
    calc
      _ = F (n • X) := congrArg F (Nat.cast_smul_eq_nsmul ℝ n X)
      _ = _ := by rw [map_nsmul, nsmul_eq_mul]
  · intro m
    have he : F ((m:ℝ) • archUnit K) = m * F (archUnit K) :=
      (congrArg F (Int.cast_smul_eq_zsmul ℝ m (archUnit K))).trans (by rw [map_zsmul, zsmul_eq_mul])
    change |F ((m:ℝ) • archUnit K) - F (archUnit K)*m| ≤ 0
    simp [he,mul_comm]

/-- Agreement on any one divisor of nonzero degree fixes an additive reading
on every divisor. The calibration may be a difference of two nested regions
once those regions have supplied actual divisor objects. -/
theorem additive_reading_eq_of_one_calibration (F G : ArithDiv K →+ ℝ)
    (hF : Monotone F) (hG : Monotone G)
    (hpF : ∀ a, F (classicalPrincipal K a) = 0)
    (hpG : ∀ a, G (classicalPrincipal K a) = 0)
    (A : ArithDiv K) (hA : degArith K A ≠ 0) (he : F A = G A) : F = G := by
  have hd := div_ne_zero hA (LocalTheory.finrank_pos K).ne'
  rw [additive_reading_eq_degree F hF hpF A, additive_reading_eq_degree G hG hpG A] at he
  have hscale := mul_right_cancel₀ hd he
  ext X
  rw [additive_reading_eq_degree F hF hpF X, additive_reading_eq_degree G hG hpG X, hscale]

/-- On the actual comparison divisor the calibrated reading is exactly minus
the designated pilot deficit. A tensor-power-compatible change of reading
with positive calibration therefore cannot change which sign occurs. -/
theorem pilot_comparison_reading (D : InitialThetaData.{0})
    (l : ∀ i : Fin (Wall.nC D), InitialThetaData.Lab (Wall.nC D) i)
    (F : ArithDiv D.Kt → ℝ) (hmono : Monotone F)
    (hprincipal : ∀ X a, F (X + classicalPrincipal D.Kt a) = F X)
    {c E : ℝ} (hc : 0 < c)
    (harch : ∀ m : ℤ, |F ((m:ℝ) • rationalPlaceDivisor D.Kt .infinite) - c*m| ≤ E)
    (hpow : ∀ n : ℕ, 0 < n →
      F ((n:ℝ) • pilotComparisonDivisor D l) = n * F (pilotComparisonDivisor D l)) :
    F (pilotComparisonDivisor D l) = -c * pilotDeficit D ∧
      (0 ≤ F (pilotComparisonDivisor D l) ↔ Corollary312Variant (concreteVariantData D)) := by
  have h := divisor_reading_eq_of_tensor_powers F hmono hprincipal hc.le harch _ hpow
  rw [degree_pilotComparisonDivisor, mul_div_cancel_right₀ _ (LocalTheory.finrank_pos D.Kt).ne',
    mul_neg, ← neg_mul] at h
  refine ⟨h,?_⟩
  rw [h, neg_mul, neg_nonneg, show c * pilotDeficit D ≤ 0 ↔ pilotDeficit D ≤ 0 from
    by simpa only [mul_zero] using (mul_le_mul_iff_right₀ hc (b := pilotDeficit D) (c := 0)), pilotDeficit_eq, sub_nonpos]
  rfl

/-- The normalized degree itself is monotone for the coordinatewise order. -/
private theorem degreeMono : Monotone (degArith K) := by
  intro X Y h
  apply sub_nonneg.mp
  rw [← map_sub]
  exact degArith_nonneg ⟨fun w => sub_nonneg.mpr (h.1 w),fun v => sub_nonneg.mpr (h.2 v)⟩

/-- A reading can satisfy even exact integer calibration, order and the
classical product formula, yet round a strictly negative degree up to zero.
This records what the bounded-error theorem permits at a single power. -/
theorem exists_calibrated_reading_rounding (K : Type*) [Field K] [NumberField K] :
    ∃ F : ArithDiv K → ℝ, Monotone F ∧
      (∀ X a, F (X + classicalPrincipal K a) = F X) ∧
      (∀ m : ℤ, F ((m:ℝ) • rationalPlaceDivisor K .infinite) = m) ∧
      ∃ X : ArithDiv K, degArith K X < 0 ∧ F X = 0 ∧ F ((2:ℝ) • X) = -1 := by
  let d (X : ArithDiv K) := degArith K X / Module.finrank ℚ K
  let F (X : ArithDiv K) : ℝ := ⌈d X⌉
  have hd := LocalTheory.finrank_pos K
  have hc (t : ℝ) : d (t • archUnit K) = t := by
    change degArith K (t • archUnit K) / _ = _
    rw [map_smul, degArith_rationalPlaceDivisor, smul_eq_mul, mul_div_cancel_right₀ _ hd.ne']
  refine ⟨F, fun X Y h => ?_, fun X a => ?_, fun m => ?_, (-1/2:ℝ) • archUnit K, ?_, ?_, ?_⟩
  · change (⌈d X⌉ : ℝ) ≤ (⌈d Y⌉ : ℝ)
    exact_mod_cast Int.ceil_le_ceil (div_le_div_of_nonneg_right (degreeMono h) hd.le)
  · have hp : degArith K (classicalPrincipal K a) = 0 := by
      change degArith K (castDiv K (divZ K (Additive.ofMul a.toMul))) = 0
      rw [castDiv_divZ]
      exact degArith_ratFun (divOf_mem _)
    simp only [F,d,map_add,hp,add_zero]
  · simp only [F,hc,Int.ceil_intCast]
  · rw [map_smul, degArith_rationalPlaceDivisor, smul_eq_mul]
    exact mul_neg_of_neg_of_pos (by norm_num) hd
  · simp only [F,hc]
    norm_num
  · simp only [smul_smul,F,hc]
    norm_num

end MochizukiABC
