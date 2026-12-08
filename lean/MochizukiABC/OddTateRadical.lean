import MochizukiABC.TripodPoleBalance
import Iut.Tower.StepIII

namespace MochizukiABC

open Iut Iut.Tripod NumberField IsDedekindDomain
open scoped Classical

private theorem oddTatePlaces_iff_under (P : CurveProviders) (x : Pt)
    {w : FinitePlace (P.curve x).F} {u : FinitePlace (tpd P x)} (hwu : FinitePlace.LiesOver w u) :
    w ∈ oddTatePlaces P x ↔ u ∈ (badT_finite P x).toFinset.filter (fun v => residueChar v ≠ 2) := by
  have hp := residueChar_eq_of_liesOver hwu
  have hmem : w ∈ oddTatePlaces P x ↔ w ∈ (P.curve x).badAll ∧ residueChar w ≠ 2 := by
    constructor
    · intro hw
      have h := Finset.mem_filter.mp (show w ∈ (P.arith x).badAll_finite.toFinset.filter
        (fun v : FinitePlace (P.curve x).F => residueChar v ≠ 2) from hw)
      exact ⟨(P.arith x).badAll_finite.mem_toFinset.mp h.1,h.2⟩
    · intro ⟨hw,h2⟩
      exact Finset.mem_filter.mpr ⟨(P.arith x).badAll_finite.mem_toFinset.mpr hw,h2⟩
  rw [hmem, Finset.mem_filter, Set.Finite.mem_toFinset, mem_badT]
  simp only [ne_eq]
  rw [Iut.FinitePlace.apply_eq_one_iff, Iut.FinitePlace.apply_eq_one_iff,
    ← valuation_genC_eq_one_iff P x hwu, ← valuation_genC_sub_one_eq_one_iff P x hwu, ← hp]
  constructor
  · intro ⟨hw,h2⟩
    have hj := one_lt_valuation_j_of_mult (P.curve x).E w hw
    exact ⟨ne_one_or_ne_one_of_one_lt_valuation_legendre_j (w.maximalIdeal.valuation _)
      (l := genC' P x) (valuation_256_le_one w) hj,h2⟩
  · intro ⟨hc,h2⟩
    have hj := one_lt_valuation_legendre_j (w.maximalIdeal.valuation _) (l := genC' P x)
      (valuation_two_eq_one_of_ne h2) hc
    exact ⟨(hasMultiplicativeReductionAt_iff_of_stable (P.curve x).E w
      ((P.arith x).stable_reduction w)).mpr (not_le.mpr hj),h2⟩

/-- The odd bad radical of the stable curve descends with its full local-degree
weights to the odd cusp places of the tripodal field. -/
theorem oddTateRadical_eq_tripod (P : CurveProviders) (x : Pt) :
    (∑ w ∈ oddTatePlaces P x, placeWeight (P.curve x).F w * Real.log (residueChar w)) =
      ∑ u ∈ (badT_finite P x).toFinset.filter (fun v => residueChar v ≠ 2),
        placeWeight (tpd P x) u * Real.log (residueChar u) := by
  let T := tpd P x
  let F := (P.curve x).F
  let S := oddTatePlaces P x
  let B := (badT_finite P x).toFinset.filter (fun v => residueChar v ≠ 2)
  have maps (w : FinitePlace F) (hw : w ∈ S) : placeUnder (k := ↥T) w ∈ B :=
    (oddTatePlaces_iff_under P x (liesOver_placeUnder w)).mp hw
  rw [← Finset.sum_fiberwise_of_maps_to (g := placeUnder (k := ↥T)) (t := B) maps]
  apply Finset.sum_congr rfl
  intro u hu
  let U := S.filter (fun w => placeUnder (k := ↥T) w = u)
  have hU (w : FinitePlace F) : w ∈ U ↔ FinitePlace.LiesOver w u := by
    rw [Finset.mem_filter]
    exact ⟨fun ⟨_,h⟩ => h ▸ liesOver_placeUnder w, fun h =>
      ⟨(oddTatePlaces_iff_under P x h).mpr hu, (eq_placeUnder_of_liesOver h).symm⟩⟩
  have hk := sum_localDeg_liesOver (K := F) u U hU
  have hFT := Module.finrank_mul_finrank ℚ (↥T) F
  have hn : (Module.finrank (↥T) F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  calc _ = ∑ w ∈ U, ((localDeg F w : ℝ) / Module.finrank ℚ F) * Real.log (residueChar u) := by
            exact Finset.sum_congr rfl fun w hw => by rw [residueChar_eq_of_liesOver ((hU w).mp hw)]; rfl
       _ = _ := by
            rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum, hk, ← hFT, Nat.cast_mul, Nat.cast_mul]
            unfold placeWeight
            field_simp
            dsimp only [T]; ring

/-- Relative to the truncated conductor on any finite set, the excess from
weighting by ramification indices is covered by the absolute different. -/
theorem sum_weightedRadical_le_conductor_add_different {T : Type*} [Field T] [NumberField T]
    (S : Finset (FinitePlace T)) :
    (∑ u ∈ S, placeWeight T u * Real.log (residueChar u)) ≤
      (∑ u ∈ S, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal)) / Module.finrank ℚ T + logDifferentDeg T := by
  let D := differentIdeal ℤ (𝓞 T)
  let U := S ∪ (ordAt_support_finite D).toFinset
  let v := fun u : FinitePlace T => (inertDeg T u : ℝ) * Real.log (residueChar u)
  have hv (u : FinitePlace T) : 0 ≤ v u := by dsimp [v]; positivity
  have hd := log_absNorm_eq_sum_ordAt D differentIdeal_ne_bot U (fun w hw =>
    Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw))
  have hc : (∑ u ∈ S, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal)) = ∑ u ∈ S, v u := by
    exact Finset.sum_congr rfl fun u _ => by rw [absNorm_eq_pow_residueChar,Nat.cast_pow,Real.log_pow]
  have hw : (∑ u ∈ S, placeWeight T u * Real.log (residueChar u)) =
      (∑ u ∈ S, (ramIdx T u : ℝ) * v u) / Module.finrank ℚ T := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold placeWeight localDeg v
    push_cast; ring
  rw [hc,hw,logDifferentDeg,hd,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ U from Finset.subset_union_left)
    (f := fun u => (ordAt D u : ℝ)*v u) (fun u _ _ => mul_nonneg (Nat.cast_nonneg _) (hv u))
  apply le_trans _ (add_le_add_right hsum _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  have h : ramIdx T u ≤ 1 + ordAt D u := by have := ramIdx_sub_one_le_ordAt_different u; dsimp [D]; omega
  have hr : (ramIdx T u : ℝ) ≤ 1 + ordAt D u := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right hr (hv u)]

/-- The odd bad radical, computed on the stable curve, is bounded in every
degree by the conductor and different of the point, with leading coefficients one. -/
theorem oddTateRadical_le_logCond_add_logDiff (P : CurveProviders) (x : Pt) :
    (∑ w ∈ oddTatePlaces P x, placeWeight (P.curve x).F w * Real.log (residueChar w)) ≤
      logCond x + logDiff x := by
  let T := tpd P x
  let S := (badT_finite P x).toFinset
  let B := S.filter (fun v => residueChar v ≠ 2)
  have hb : (∑ u ∈ B, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal)) ≤
      ∑ u ∈ S, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => Real.log_natCast_nonneg _
  rw [oddTateRadical_eq_tripod, logCond_eq_sum_tpd P x, ← finrank_tpd P x,
    logDiff_eq x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)]
  exact (sum_weightedRadical_le_conductor_add_different B).trans
    (add_le_add_left (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)) _)

/-- The odd bad radical already covers the truncated conductor at every odd
cusp. Omitting primes above two costs at most log 2. -/
theorem logCond_le_oddTateRadical_add_log_two (P : CurveProviders) (x : Pt) :
    logCond x ≤ (∑ w ∈ oddTatePlaces P x, placeWeight (P.curve x).F w * Real.log (residueChar w)) +
      Real.log 2 := by
  let T := tpd P x
  let S := (badT_finite P x).toFinset
  let B := S.filter (fun v => residueChar v ≠ 2)
  let n : ℝ := Module.finrank ℚ (↥T)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Module.finrank_pos
  let f := fun u : FinitePlace ↥T => Real.log (Ideal.absNorm u.maximalIdeal.asIdeal)
  have h2 := sum_log_absNorm_filter_le S 2
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun u => residueChar u = 2) f
  have hodd : (∑ u ∈ B, f u) / n ≤ ∑ u ∈ B, placeWeight (↥T) u * Real.log (residueChar u) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [show f u = (inertDeg (↥T) u:ℝ) * Real.log (residueChar u) by
      dsimp only [f]; rw [absNorm_eq_pow_residueChar,Nat.cast_pow,Real.log_pow]]
    unfold placeWeight localDeg
    rw [div_mul_eq_mul_div, Nat.cast_mul]
    apply div_le_div_of_nonneg_right _ hn.le
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast ramIdx_pos' u)
  rw [oddTateRadical_eq_tripod,logCond_eq_sum_tpd P x,← finrank_tpd P x]
  apply le_trans _ (add_le_add_left hodd (Real.log 2))
  apply (div_le_iff₀ hn).mpr
  change (∑ u ∈ S.filter (fun u => residueChar u = 2), f u) ≤ n * Real.log 2 at h2
  change _ + (∑ u ∈ B, f u) = ∑ u ∈ S, f u at hsplit
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  linarith only [hsplit, h2]

/-- The signed pole sum controls the excess of height over six times the
different plus conductor. The explicit errors are the dyadic height and scale. -/
theorem height_excess_le_tripodPoleBalance (P : CurveProviders) (x : Pt) {u : ℝ} (hu : 1 ≤ u) :
    P.h x - 6*(logDiff x + logCond x) ≤
      (P.localData x).heightEq 2 + tripodPoleBalance P x u + 6*u := by
  linarith only [tripodPoleBalance_one P x, (tripodPoleBalance_change_scale P x hu).2,
    oddTateRadical_le_logCond_add_logDiff P x]

end MochizukiABC
