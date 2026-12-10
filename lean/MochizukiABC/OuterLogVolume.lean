import MochizukiABC.HullApproximant
import Mathlib.Data.EReal.Basic

/-! # Outer log-volumes in the concrete adelic container

IUT III, Remark 3.9.7(ii)–(iii), uses simultaneous admissible outer covers.
A pre-region here specifies a subset in every packet. Once it has an adelic
cover, its outer log-volume is finite or minus infinity. The definition
allows arbitrary subsets so the results apply in particular to relatively
compact direct product pre-regions.
-/

namespace MochizukiABC

open Iut Iut.Wall

universe u
variable (D : InitialThetaData.{u})

abbrev PacketPreRegion := (i : Fin (nC D)) → (v : RationalPlace) → Set (((VC D).packet i v).Total)

abbrev packetSets (A : Region D) : PacketPreRegion D := fun i v => (A i).region v

/-- One simultaneous global cover. Its region has finite exceptional support. -/
abbrev AdelicCover (E : PacketPreRegion D) :=
  {A : Region D // IsAdelic D A ∧ E ≤ packetSets D A}

noncomputable def outerLogVolume (E : PacketPreRegion D) : EReal :=
  ⨅ A : AdelicCover D E, (logVol D A.val : EReal)

theorem adelic_logVol_mono {A B : Region D} (hA : IsAdelic D A) (hB : IsAdelic D B)
    (hab : packetSets D A ≤ packetSets D B) : logVol D A ≤ logVol D B := by
  refine LocalTheory.processionVol_le_of_packetVol _ _ _ _ fun i v => ?_
  refine LocalTheory.packetVol_le_of_subset _ _ i v (hA i v) (fun c => ?_) (hab i v)
  obtain ⟨fam, hfam, he⟩ := hB i v
  rw [he, LocalTheory.proj_productRegion D.placeSect v fam
    (fun k => LocalTheory.admissible_nonempty D.Kt v _ _ (hfam k)) c]
  exact (hfam c).2.2.2.2

theorem outerLogVolume_le_cover {E : PacketPreRegion D} (A : AdelicCover D E) :
    outerLogVolume D E ≤ (logVol D A.val : EReal) :=
  iInf_le _ A

theorem outerLogVolume_of_adelic {A : Region D} (ha : IsAdelic D A) :
    outerLogVolume D (packetSets D A) = (logVol D A : EReal) := by
  apply le_antisymm (outerLogVolume_le_cover D ⟨A, ha, le_rfl⟩)
  exact le_iInf fun B => EReal.coe_le_coe_iff.mpr (adelic_logVol_mono D ha B.prop.1 B.prop.2)

/-- A selection of outer covers computes the same log-volume if it refines
every admissible global cover, with all places refined simultaneously. -/
theorem outerLogVolume_of_cofinal {E : PacketPreRegion D} {ι : Type*}
    (C : ι → AdelicCover D E)
    (href : ∀ A : AdelicCover D E, ∃ j, packetSets D (C j).val ≤ packetSets D A.val) :
    outerLogVolume D E = ⨅ j, (logVol D (C j).val : EReal) := by
  apply le_antisymm (le_iInf fun j => outerLogVolume_le_cover D (C j))
  refine le_iInf fun A => ?_
  obtain ⟨j, hj⟩ := href A
  exact (iInf_le _ j).trans (EReal.coe_le_coe_iff.mpr
    (adelic_logVol_mono D (C j).prop.1 A.prop.1 hj))

/-- Exact finite recovery requires both a lower bound for every cover and
arbitrarily close upper covers of the same pre-region. -/
theorem outerLogVolume_eq_real_iff (E : PacketPreRegion D) (x : ℝ) :
    outerLogVolume D E = (x : EReal) ↔
      (∀ A : AdelicCover D E, x ≤ logVol D A.val) ∧
      ∀ ε : ℝ, 0 < ε → ∃ A : AdelicCover D E, logVol D A.val < x + ε := by
  constructor
  · intro h
    refine ⟨fun A => EReal.coe_le_coe_iff.mp (h ▸ outerLogVolume_le_cover D A), fun ε hε => ?_⟩
    by_contra! hn
    have hl : ((x + ε : ℝ) : EReal) ≤ outerLogVolume D E :=
      le_iInf fun A => EReal.coe_le_coe_iff.mpr (hn A)
    rw [h] at hl
    linarith [EReal.coe_le_coe_iff.mp hl]
  · rintro ⟨hlo, hhi⟩
    apply le_antisymm _ (le_iInf fun A => EReal.coe_le_coe_iff.mpr (hlo A))
    by_contra! h
    obtain ⟨y, hxy, hy⟩ := EReal.exists_between_coe_real h
    obtain ⟨A, ha⟩ := hhi (y-x) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hxy))
    have hl := hy.trans_le (outerLogVolume_le_cover D A)
    linarith [EReal.coe_lt_coe_iff.mp hl]

/-- Extending to pre-regions preserves the exact range of *finite* volumes
in a fixed holomorphic hull, even if all pre-regions in it are allowed. -/
theorem outerLogVolume_hull_range {U : Region D} (hU : IsAdelic D U) (x : ℝ) :
    (∃ E : PacketPreRegion D, E ≤ packetSets D (hullOf D U) ∧
      outerLogVolume D E = (x : EReal)) ↔ x ≤ logVol D (hullOf D U) := by
  constructor
  · rintro ⟨E, hE, he⟩
    exact EReal.coe_le_coe_iff.mp (he ▸ outerLogVolume_le_cover D
      (⟨_, isAdmissible_hullOf D U hU, hE⟩ : AdelicCover D E))
  · intro hx
    obtain ⟨A, ha, hs, _, _, hv⟩ := (exists_hullApproximant_iff D hU x).mpr hx
    exact ⟨packetSets D A, hs, (outerLogVolume_of_adelic D ha).trans (congrArg _ hv)⟩

theorem variant_iff_outerHullRecovery
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) :
    Corollary312Variant (concreteVariantData D) ↔
      ∃ E : PacketPreRegion D, E ≤ packetSets D (hullOf D (thetaImage D l)) ∧
        outerLogVolume D E = (D.qPilot.lhs : EReal) := by
  rw [outerLogVolume_hull_range D (thetaImage_isAdmissible D l), ← rhs_eq_logVol_image D l]
  rfl

/-- One-sided recovery suffices for the inequality even if both the allowed
output and its label depend on the precision. The lower bound must then
hold for *every* cover of that selected output. -/
theorem variant_of_approximate_outer_outputs (Allowed : PacketPreRegion D → Prop)
    (hhull : ∀ E, Allowed E → ∃ l, E ≤ packetSets D (hullOf D (thetaImage D l)))
    (hrecover : ∀ ε : ℝ, 0 < ε → ∃ E, Allowed E ∧
      ∀ A : AdelicCover D E, D.qPilot.lhs - ε ≤ logVol D A.val) :
    Corollary312Variant (concreteVariantData D) := by
  change D.qPilot.lhs ≤ (concreteVariantData D).rhsData.rhs
  by_contra! hn
  let ε := (D.qPilot.lhs - (concreteVariantData D).rhsData.rhs) / 2
  obtain ⟨E, hE, hc⟩ := hrecover ε (by dsimp [ε]; linarith)
  obtain ⟨l, hl⟩ := hhull E hE
  have ha := hc ⟨_, isAdmissible_hullOf D _ (thetaImage_isAdmissible D l), hl⟩
  change D.qPilot.lhs - ε ≤ logVol D (hullOf D (thetaImage D l)) at ha
  rw [← rhs_eq_logVol_image D l] at ha
  dsimp [ε] at ha
  linarith

private noncomputable abbrev archOrigin (i : Fin (nC D)) : ((VC D).packet i .infinite).Total :=
  fun c => (0 : LocalConstruct.Tensor D.Kt .infinite (LocalTheory.tuple D.placeSect .infinite c))

private theorem zero_mem_archIntegral {K : Type u} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] (c : ι → Place K) :
    (0 : LocalConstruct.Tensor K .infinite c) ∈ LocalConstruct.archIntegral c :=
  fun m => by rw [map_zero, norm_zero]; exact zero_le_one

private theorem archOrigin_mem_hull {A : Region D} (ha : IsAdelic D A) (i : Fin (nC D)) :
    archOrigin D i ∈ (hullOf D A i).region .infinite := by
  obtain ⟨a, _, he⟩ := LocalTheory.isHullRegion_of_mem_hullRegions D.placeSect _ .infinite _
    (((LocalTheory.hull D.placeSect (nC D)).system i .infinite).hull_mem_hullRegions (ha i .infinite))
  change archOrigin D i ∈ ((LocalTheory.hull D.placeSect (nC D)).system i .infinite).hull _
  rw [he]
  exact fun c => ⟨0, zero_mem_archIntegral _, mul_zero _⟩

/-- Preserve the finite packets of a hull and keep just its origin at infinity. -/
noncomputable def archOriginPreRegion (U : Region D) : PacketPreRegion D := fun i v => match v with
  | .finite p => (hullOf D U i).region (.finite p)
  | .infinite => {archOrigin D i}

/-- This nonempty-at-each-packet example has a simultaneous cover of *every*
prescribed finite log-volume, with all finite packets fixed. -/
theorem archOrigin_covers_all_logVolumes {U : Region D} (hU : IsAdelic D U) :
    (∀ i v, (archOriginPreRegion D U i v).Nonempty) ∧
    ∀ x : ℝ, ∃ A : AdelicCover D (archOriginPreRegion D U), logVol D A.val = x ∧
      ∀ i p, (A.val i).region (.finite p) = (hullOf D U i).region (.finite p) := by
  constructor
  · intro i v
    cases v with
    | infinite => exact ⟨archOrigin D i, rfl⟩
    | finite p =>
      obtain ⟨a, _, he⟩ := LocalTheory.isHullRegion_of_mem_hullRegions D.placeSect _ (.finite p) _
        (((LocalTheory.hull D.placeSect (nC D)).system i (.finite p)).hull_mem_hullRegions
          (hU i (.finite p)))
      refine ⟨a, ?_⟩
      change a ∈ ((LocalTheory.hull D.placeSect (nC D)).system i (.finite p)).hull _
      rw [he]
      exact fun c => ⟨1, LocalTheory.one_mem_integral D.Kt _ _, mul_one _⟩
  · intro x
    let t := Real.exp (x - logVol D (hullOf D U))
    have ht : 0 < t := Real.exp_pos _
    let A := archScale D t (hullOf D U)
    have ha : IsAdelic D A := isAdelic_archScale D ht (isAdmissible_hullOf D U hU)
    have hsub : archOriginPreRegion D U ≤ packetSets D A := by
      intro i v
      cases v with
      | finite p => exact le_rfl
      | infinite =>
        apply Set.singleton_subset_iff.mpr
        change archOrigin D i ∈ (archScale D t (hullOf D U) i).region .infinite
        rw [← archScale_hull_fixed D hU ht i .infinite]
        exact archOrigin_mem_hull D ha i
    refine ⟨⟨A, ha, hsub⟩, ?_, fun _ _ => rfl⟩
    change logVol D (archScale D t (hullOf D U)) = x
    rw [logVol_archScale D ht (isAdmissible_hullOf D U hU), Real.log_exp]
    ring

/-- Although a cover can have exactly the input pilot's log-volume, the
outer log-volume of the archimedean-origin pre-region is minus infinity. -/
theorem outerLogVolume_archOrigin {U : Region D} (hU : IsAdelic D U) :
    outerLogVolume D (archOriginPreRegion D U) = ⊥ := by
  apply eq_bot_iff.mpr
  by_contra! hn
  obtain ⟨y, _, hy⟩ := EReal.exists_between_coe_real hn
  obtain ⟨A, hv, _⟩ := (archOrigin_covers_all_logVolumes D hU).2 y
  exact (hy.trans_le (outerLogVolume_le_cover D A)).ne (congrArg _ hv.symm)

end MochizukiABC
