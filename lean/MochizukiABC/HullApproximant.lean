import Iut.Wall.Ind3

/-!
# Equal-volume holomorphic hull approximants

IUT III, Remark 3.9.5(iii)–(iv), uses the archimedean place to realize an exact
global volume inside a prescribed hull. The approximants below are themselves
holomorphic hulls at every packet, and agree with the prescribed hull at every
finite place.
-/

namespace MochizukiABC

open Iut Iut.Wall
open scoped Pointwise

universe u
variable (D : InitialThetaData.{u})

/-- Positive archimedean rescaling preserves the property of being a holomorphic hull. -/
theorem archScale_hull_fixed {U : Region D} (hU : IsAdelic D U) {t : ℝ} (ht : 0 < t)
    (i : Fin (nC D)) (v : RationalPlace) :
    (hullOf D (archScale D t (hullOf D U)) i).region v =
      (archScale D t (hullOf D U) i).region v := by
  let H := LocalTheory.hull D.placeSect (nC D)
  apply (H.system i v).hull_eq_self (isAdelic_archScale D ht (isAdmissible_hullOf D _ hU) i v)
  cases v with
  | finite p => exact (H.system i (.finite p)).hull_mem_hullRegions (hU i (.finite p))
  | infinite =>
    obtain ⟨a, ha, h⟩ := LocalTheory.isHullRegion_of_mem_hullRegions D.placeSect _ _ _
      ((H.system i .infinite).hull_mem_hullRegions (hU i .infinite))
    have hHi : (hullOf D U i).region .infinite =
        (LocalTheory.packet D.placeSect _ .infinite).productRegion fun c =>
          LocalTheory.scaled D.placeSect .infinite c (a c) := h
    apply LocalTheory.mem_hullRegions_of_isHullRegion
    let g := fun c => algebraMap ℝ (LocalConstruct.Tensor D.Kt .infinite
      (LocalTheory.tuple D.placeSect .infinite c)) t *
        (show LocalConstruct.Tensor D.Kt .infinite (LocalTheory.tuple D.placeSect .infinite c) from a c)
    refine ⟨g, fun c => ((isUnit_iff_ne_zero.mpr ht.ne').map (algebraMap ℝ
      (LocalConstruct.Tensor D.Kt .infinite (LocalTheory.tuple D.placeSect .infinite c)))).mul (ha c), ?_⟩
    rw [show (archScale D t (hullOf D U) i).region .infinite = _ from
      LocalTheory.archScale_region_infinite D.placeSect (nC D) t i (hullOf D U i), hHi]
    change (LocalTheory.packet D.placeSect _ .infinite).productRegion _ =
      (LocalTheory.packet D.placeSect _ .infinite).productRegion _
    congr 1
    funext c
    rw [LocalTheory.proj_productRegion D.placeSect _
      (fun c => LocalTheory.scaled D.placeSect .infinite c (a c)) (fun c => ⟨_,
        Set.smul_mem_smul_set (LocalTheory.one_mem_integral D.Kt _ (LocalTheory.tuple D.placeSect _ c))⟩) c]
    let y : LocalConstruct.Tensor D.Kt .infinite (LocalTheory.tuple D.placeSect .infinite c) := a c
    let B := LocalConstruct.integralAt .infinite (LocalTheory.tuple D.placeSect .infinite c)
    change t • (y • B) = (algebraMap ℝ _ t * y) • B
    rw [← Algebra.smul_def]
    exact (smul_assoc t y B).symm

/-- The volumes of actual holomorphic hulls contained in a given hull form a half-line.
Every value is attained while keeping all of its finite packets fixed. -/
theorem exists_hullApproximant_iff {U : Region D} (hU : IsAdelic D U) (x : ℝ) :
    (∃ A : Region D, IsAdelic D A ∧ (∀ i, A i ≤ hullOf D U i) ∧
      (∀ i v, (hullOf D A i).region v = (A i).region v) ∧
      (∀ i p, (A i).region (.finite p) = (hullOf D U i).region (.finite p)) ∧
      logVol D A = x) ↔ x ≤ logVol D (hullOf D U) := by
  constructor
  · rintro ⟨A, hA, hsub, _, _, rfl⟩
    exact logVol_le_logVol_hullOf D hU hA hsub
  · intro hx
    let t := Real.exp (x - logVol D (hullOf D U))
    have ht : 0 < t := Real.exp_pos _
    have ht₁ : t ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr hx)
    have hH := isAdmissible_hullOf D _ hU
    refine ⟨archScale D t (hullOf D U), isAdelic_archScale D ht hH,
      archScale_hullOf_le D hU ht ht₁, archScale_hull_fixed D hU ht, fun _ _ => rfl, ?_⟩
    rw [logVol_archScale D ht hH, Real.log_exp]
    ring

/-- Global nonemptiness of the equal-volume hull approximants (IUT III, Remark
3.9.5(iv), Ξ2) for the concrete admissible families. -/
theorem exists_equalVolume_hullApproximant {U : Region D} (hU : IsAdelic D U) :
    ∃ A : Region D, IsAdelic D A ∧ (∀ i, A i ≤ hullOf D U i) ∧
      (∀ i v, (hullOf D A i).region v = (A i).region v) ∧
      (∀ i p, (A i).region (.finite p) = (hullOf D U i).region (.finite p)) ∧
      logVol D A = logVol D U :=
  (exists_hullApproximant_iff D hU _).mpr (logVol_le_logVol_hullOf D hU hU fun i =>
    (LocalTheory.hull D.placeSect (nC D)).le_hullAdmissible (hU i))

/-- In each single-label theta hull, exact recovery by an actual holomorphic hull,
matching every finite packet of that hull, is equivalent to the designated-label
comparison. -/
theorem variant_iff_exactHullRecovery (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) :
    Corollary312Variant (concreteVariantData D) ↔
      ∃ A : Region D, IsAdelic D A ∧ (∀ i, A i ≤ hullOf D (thetaImage D l) i) ∧
        (∀ i v, (hullOf D A i).region v = (A i).region v) ∧
        (∀ i p, (A i).region (.finite p) = (hullOf D (thetaImage D l) i).region (.finite p)) ∧
        logVol D A = D.qPilot.lhs := by
  rw [exists_hullApproximant_iff D (thetaImage_isAdmissible D l), ← rhs_eq_logVol_image D l]
  rfl

end MochizukiABC
