import MochizukiABC.PilotTransport
import Iut.LogLink.GalKummerAll

namespace MochizukiABC

open Iut Iut.Wall Iut.LogLink Iut.ThetaLink Iut.LocalConstruct NumberField
open scoped Pointwise

variable (D : InitialThetaData.{0})

private theorem arcMap_image_eq_of_stable (i : Fin (nC D))
    (S : Set ((LocalTheory.packet D.placeSect (InitialThetaData.Lab (nC D) i) .infinite).Total))
    (hs : ∀ W : ArcScaling D, arcMap D W i '' S ⊆ S) (W : ArcScaling D) :
    arcMap D W i '' S = S := by
  apply (hs W).antisymm
  intro x hx
  refine ⟨arcMap D W⁻¹ i x, hs W⁻¹ ⟨x,hx,rfl⟩,?_⟩
  change (arcMap D W i ∘ arcMap D W⁻¹ i) x = x
  rw [← arcMap_mul, mul_inv_cancel, arcMap_one, id_eq]

/-- Every archimedean Kummer identification fixes the canonical q-region
at infinity. Its components there are the integral polydiscs. -/
theorem arcMap_image_qRegion (W : ArcScaling D) (i : Fin (nC D)) :
    arcMap D W i '' (qRegion D i).region .infinite = (qRegion D i).region .infinite := by
  apply arcMap_image_eq_of_stable
  intro V
  rintro _ ⟨x,hx,rfl⟩ c
  exact archIndAut_image_archIntegral_subset _ _ ⟨(V i c).1,(V i c).2,rfl⟩ ⟨x c,hx c,rfl⟩

/-- Each genuine archimedean tensor tuple has complex factors, so its
least theta hull is a polydisc of one common radius. Factor automorphisms
and signs preserve it for every designated label. -/
theorem arcMap_image_hull_thetaImage (W : ArcScaling D)
    (l : ∀ i, InitialThetaData.Lab (nC D) i) (i : Fin (nC D)) :
    let H := (hullOf D (thetaImage D l) i).region .infinite
    arcMap D W i '' H = H := by
  dsimp only
  apply arcMap_image_eq_of_stable
  intro V
  obtain ⟨fam,hfam,hR⟩ := isAdmissible_hullOf D _ (thetaImage_isAdmissible D l) i .infinite
  change (hullOf D (thetaImage D l) i).region .infinite = _ at hR
  rw [hR]
  rintro _ ⟨x,hx,rfl⟩ c
  have hc := LocalTheory.proj_productRegion D.placeSect .infinite fam
    (fun c => LocalTheory.admissible_nonempty D.Kt _ _ _ (hfam c)) c
  rw [← hR] at hc
  change LocalTheory.proj D.placeSect .infinite c
    ((hullOf D (D.thetaPilot (nC D)) i).region .infinite) = fam c at hc
  rw [WallEquiv.proj_hull_thetaPilot,WallEquiv.thetaComponent_infinite] at hc
  let C := LocalTheory.tuple D.placeSect .infinite c
  have hr := archHull_eq_scaled_ball C (InitialThetaData.distinguished _ i) (by
    intro j
    dsimp only [C]
    rw [LocalTheory.tuple_infinite]
    exact D.isComplex_Kt _)
  change LocalTheory.leastHull .infinite C (archLogShell C) = fam c at hc
  rw [hr] at hc
  have hy := hx c
  change arcMap D V i x c ∈ fam c
  rw [← hc] at hy ⊢
  exact archIndAut_image_smul_archIntegral_subset _ _ _
    ⟨(V i c).1,(V i c).2,rfl⟩ ⟨x c,hy,rfl⟩

/-- Setwise stability of the canonical q-pilot at all places. -/
theorem fullAct_qRegion_of_logShellCompat (W : FullScaling D) (hw : LogShellCompat D W.1) :
    fullAct D W (qRegion D) = qRegion D := by
  funext i
  refine admissibleRegion_ext D (funext fun v => ?_)
  cases v with
  | finite p => rw [fullAct_region_finite,act_qRegion_of_logShellCompat D hw]
  | infinite => exact arcMap_image_qRegion D W.2 i

/-- Setwise stability of each designated image hull under the full action. -/
theorem fullAct_hull_thetaImage_of_logShellCompat (W : FullScaling D) (hw : LogShellCompat D W.1)
    (l : ∀ i, InitialThetaData.Lab (nC D) i) :
    fullAct D W (hullOf D (thetaImage D l)) = hullOf D (thetaImage D l) := by
  funext i
  refine admissibleRegion_ext D (funext fun v => ?_)
  cases v with
  | finite p =>
    rw [fullAct_region_finite,act_hullOf_of_logShellCompat D hw (thetaImage_isAdmissible D l)]
  | infinite => exact arcMap_image_hull_thetaImage D W.2 l i

end MochizukiABC
