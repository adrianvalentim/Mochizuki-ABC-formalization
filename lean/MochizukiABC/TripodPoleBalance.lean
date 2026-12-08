import MochizukiABC.RationalShellBalance
import MochizukiABC.LinearPrimeSelection
import MochizukiABC.FlexibleComparison

namespace MochizukiABC

open Iut Iut.Tripod NumberField

/-- All odd multiplicative places of the fixed Legendre curve, before the auxiliary prime is chosen. -/
noncomputable def oddTatePlaces (P : CurveProviders) (x : Pt) : Finset (FinitePlace (P.curve x).F) := by
  classical
  exact (P.localData x).bad.filter fun w => residueChar w ≠ 2

/-- The signed local excess at scale u. Dividing the Tate order by the ramification
index makes the logarithmic pole order invariant under field extension. -/
noncomputable def tatePoleTerm (P : CurveProviders) (x : Pt) (u : ℝ) (w : FinitePlace (P.curve x).F) : ℝ :=
  placeWeight (P.curve x).F w * (((P.localData x).hv w : ℝ) / ramIdx (P.curve x).F w *
    Real.log (residueChar w) - 6*max (Real.log (residueChar w)) (Real.log u-Real.log 2))

/-- The signed sum counts every odd bad place, including places over the eventual auxiliary prime. -/
noncomputable def tripodPoleBalance (P : CurveProviders) (x : Pt) (u : ℝ) : ℝ :=
  ∑ w ∈ oddTatePlaces P x, tatePoleTerm P x u w

/-- At unit scale the signed sum is the odd part of the Tate height minus six
times the weighted sum of the logarithms of the odd bad residue primes. -/
theorem tripodPoleBalance_one (P : CurveProviders) (x : Pt) :
    tripodPoleBalance P x 1 = P.h x - (P.localData x).heightEq 2 -
      6 * ∑ w ∈ oddTatePlaces P x, placeWeight (P.curve x).F w * Real.log (residueChar w) := by
  classical
  let L := P.localData x
  let F := (P.curve x).F
  have hsplit := L.height_eq_heightOn_add (fun w => L.p w = 2)
  have htwo : L.heightOn (fun w => L.p w = 2) = L.heightEq 2 := by
    unfold LocalHeightData.heightOn LocalHeightData.heightEq
    congr 2
    ext w
    simp
  rw [htwo] at hsplit
  change P.h x = L.heightEq 2 + L.heightOn (fun w => L.p w ≠ 2) at hsplit
  rw [hsplit, add_sub_cancel_left]
  have hodd : L.heightOn (fun w => L.p w ≠ 2) = ∑ w ∈ oddTatePlaces P x,
      (L.hv w : ℝ) * inertDeg F w * Real.log (residueChar w) / Module.finrank ℚ F := by
    unfold LocalHeightData.heightOn
    rw [Finset.sum_div]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [Finset.mem_filter]
    have hm (v : FinitePlace (P.curve x).F) :
        v ∈ oddTatePlaces P x ↔ v ∈ (P.localData x).bad ∧ residueChar v ≠ 2 := by
      unfold oddTatePlaces
      rw [Finset.mem_filter]
      rfl
    exact (hm w).symm
  rw [hodd, tripodPoleBalance, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have hm : Real.log (1 : ℝ) - Real.log 2 ≤ Real.log (residueChar w) := by
    rw [Real.log_one]
    linarith only [Real.log_natCast_nonneg (residueChar w), Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  unfold tatePoleTerm
  rw [max_eq_left hm]
  change placeWeight F w * (((L.hv w : ℝ) / ramIdx F w) * Real.log (residueChar w) -
    6 * Real.log (residueChar w)) =
    (L.hv w : ℝ) * inertDeg F w * Real.log (residueChar w) / Module.finrank ℚ F -
    6 * (placeWeight F w * Real.log (residueChar w))
  have he : (ramIdx F w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  unfold placeWeight localDeg
  push_cast
  field_simp

private theorem weighted_log_bonus_le {F : Type*} [Field F] [NumberField F]
    (S : Finset (FinitePlace F)) {u : ℝ} (hu : 1 ≤ u) :
    ∑ w ∈ S, placeWeight F w *
      (max (Real.log (residueChar w)) (Real.log u-Real.log 2)-Real.log (residueChar w)) ≤ u := by
  classical
  let B (p : ℕ) := max (Real.log p) (Real.log u - Real.log 2) - Real.log p
  let T := S.image residueChar
  have hmaps (w : FinitePlace F) (hw : w ∈ S) : residueChar w ∈ T := Finset.mem_image_of_mem _ hw
  change (∑ w ∈ S, placeWeight F w * B (residueChar w)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (s:=S) (t:=T) (g:=residueChar) hmaps]
  refine le_trans (Finset.sum_le_sum (g:=B) fun p _ => ?_) (sum_log_bonus_le T ?_ hu)
  · calc _ = (∑ w ∈ S.filter (fun w => residueChar w = p), placeWeight F w) * B p := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
           _ ≤ B p := by
             have hw := mul_le_mul_of_nonneg_right (sum_placeWeight_filter_le S p)
               (show 0 ≤ B p from sub_nonneg.mpr (le_max_left _ _))
             simpa only [one_mul] using hw
  · intro p hp
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hp
    exact (residueChar_prime w).pos

/-- The maximum possible improvement from the shell scale is at most 6u,
uniformly over all number fields, degrees, and splitting or ramification of primes. -/
theorem tripodPoleBalance_change_scale (P : CurveProviders) (x : Pt) {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ tripodPoleBalance P x 1 - tripodPoleBalance P x u ∧
      tripodPoleBalance P x 1 - tripodPoleBalance P x u ≤ 6*u := by
  let S := oddTatePlaces P x
  let F := (P.curve x).F
  let f (w : FinitePlace F) := placeWeight F w *
    (max (Real.log (residueChar w)) (Real.log u-Real.log 2)-Real.log (residueChar w))
  have he : tripodPoleBalance P x 1 - tripodPoleBalance P x u = 6*∑ w ∈ S, f w := by
    unfold tripodPoleBalance
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    have hz : Real.log 1-Real.log 2 ≤ Real.log (residueChar w) := by
      rw [Real.log_one]
      linarith only [Real.log_natCast_nonneg (residueChar w),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    dsimp only [tatePoleTerm,f]
    rw [max_eq_left hz]
    ring
  rw [he]
  refine ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun w _ => ?_),
    mul_le_mul_of_nonneg_left (weighted_log_bonus_le S hu) (by norm_num)⟩
  exact mul_nonneg (by unfold placeWeight; positivity) (sub_nonneg.mpr (le_max_left _ _))

/-- Deleting the auxiliary fiber increases the signed sum by at most 6 log ℓ.
This uses the sum of the actual local-degree weights over that fiber. -/
theorem retained_tatePoleTerm_le (P : CurveProviders) (x : Pt) {u : ℝ} {ℓ : ℕ}
    (hu : 0 < u) (hul : u ≤ ℓ) :
    ∑ w ∈ (oddTatePlaces P x).filter (fun v => residueChar v ≠ ℓ), tatePoleTerm P x u w ≤
      tripodPoleBalance P x u + 6*Real.log ℓ := by
  classical
  let S := oddTatePlaces P x
  let T := S.filter (fun w => residueChar w = ℓ)
  let f := tatePoleTerm P x u
  let F := (P.curve x).F
  have hl := Real.log_natCast_nonneg ℓ
  have hm : Real.log u-Real.log 2 ≤ Real.log ℓ := by
    linarith only [Real.log_le_log hu hul,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hterms : (∑ w ∈ T, placeWeight F w * (-(6*Real.log ℓ))) ≤ ∑ w ∈ T, f w := by
    refine Finset.sum_le_sum fun w hw => ?_
    unfold f tatePoleTerm
    rw [(Finset.mem_filter.mp hw).2,max_eq_left hm]
    apply mul_le_mul_of_nonneg_left _ (by unfold placeWeight; positivity)
    linarith only [mul_nonneg (div_nonneg (Nat.cast_nonneg ((P.localData x).hv w))
      (Nat.cast_nonneg (ramIdx F w))) hl]
  rw [← Finset.sum_mul] at hterms
  have hmass := mul_le_mul_of_nonpos_right (sum_placeWeight_filter_le S ℓ)
    (show -(6*Real.log ℓ) ≤ 0 by linarith)
  change 1 * (-(6*Real.log ℓ)) ≤ (∑ w ∈ T, placeWeight F w) * (-(6*Real.log ℓ)) at hmass
  have hs := Finset.sum_filter_add_sum_filter_not S (fun w => residueChar w = ℓ) f
  change _ ≤ (∑ w ∈ S, f w) + _
  linarith only [hterms,hmass,hs]

end MochizukiABC
