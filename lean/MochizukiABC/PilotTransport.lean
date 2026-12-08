import MochizukiABC.CanonicalFamily

/-! A multiplicative transport preserving the log-shell also fixes the
integral structure in each tensor component. This controls the actual
designated hulls and the canonical q-pilot as regions. -/

namespace MochizukiABC

open Iut Iut.Wall Iut.ThetaLink Iut.LogLink Iut.Tripod NumberField
open scoped Pointwise

variable (D : InitialThetaData.{0})

/-- Stabilizing the tensor log-shell stabilizes its principal fractional
ideal hull. Cancelling its generator recovers the integral structure. -/
theorem logShellCompat_smul_integral {w : Scaling D} (hw : LogShellCompat D w)
    (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    let O := LocalTheory.integral D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
    (w.u i p c : Comp D i p c) • O = O := by
  let I := vcIComp D i (.finite p) c
  have hI : LocalTheory.proj D.placeSect (.finite p) c ((vcI D i).region (.finite p)) = I :=
    LocalTheory.proj_productRegion D.placeSect _ _ (fun c => (vcIComp_admissible D i _ c).1) c
  have hs := proj_act D w (vcI D) i p c
  rw [hw, hI] at hs
  have hH := LocalTheory.leastHull_units_smul (w.u i p c).isUnit
    (vcIComp_admissible D i (.finite p) c)
  change LocalTheory.leastHull _ _ ((w.u i p c : Comp D i p c) • I) =
    (w.u i p c : Comp D i p c) • LocalTheory.leastHull _ _ I at hH
  obtain ⟨a,ha,_,hgen⟩ := LocalTheory.exists_leastHull_eq (vcIComp_admissible D i (.finite p) c)
  dsimp only [I] at hH hs
  rw [← hs,hgen] at hH
  exact ha.smul_left_cancel.mp ((smul_comm _ _ _).trans hH.symm)

/-- Every packet which is the product of principal fractional ideals is
fixed by a log-shell-compatible scaling. -/
private theorem actMap_scaledIntegral {w : Scaling D} (hw : LogShellCompat D w)
    (i : Fin (nC D)) (p : Nat.Primes)
    (a : ∀ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p), Comp D i p c) :
    let P := LocalTheory.packet D.placeSect (InitialThetaData.Lab (nC D) i) (.finite p)
    actMap D w i p '' P.scaledIntegral a = P.scaledIntegral a := by
  dsimp only
  have stable (c) :
      let O := LocalTheory.integral D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
      (w.u i p c : Comp D i p c) • (a c • O) = a c • O := by
    dsimp only
    rw [smul_comm (w.u i p c : Comp D i p c),logShellCompat_smul_integral D hw]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ c
    change _ ∈ a c • LocalTheory.integral D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c)
    rw [← stable c]
    exact ⟨y c,hy c,rfl⟩
  · intro hx
    have hm (c) : ∃ y ∈ a c • LocalTheory.integral D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c),
        (w.u i p c : Comp D i p c) • y = x c := by
      have hxc : x c ∈ a c • LocalTheory.integral D.Kt (.finite p) (LocalTheory.tuple D.placeSect _ c) := hx c
      rw [← stable c] at hxc
      exact hxc
    choose y hy heq using hm
    exact ⟨y,hy,funext heq⟩

/-- The transport fixes every admissible holomorphic hull setwise. -/
theorem act_hullOf_of_logShellCompat {w : Scaling D} (hw : LogShellCompat D w)
    {U : Region D} (hU : IsAdelic D U) : act D w (hullOf D U) = hullOf D U := by
  funext i
  refine admissibleRegion_ext D (funext fun v => ?_)
  cases v with
  | infinite => rfl
  | finite p =>
    obtain ⟨a,_,heq⟩ := LocalTheory.isHullRegion_of_mem_hullRegions D.placeSect _ (.finite p) _
      (((LocalTheory.hull D.placeSect (nC D)).system i (.finite p)).hull_mem_hullRegions (hU i _))
    change actMap D w i p '' ((hullOf D U i).region (.finite p)) = (hullOf D U i).region (.finite p)
    change (hullOf D U i).region (.finite p) = _ at heq
    rw [heq]
    exact actMap_scaledIntegral D hw i p a

/-- The canonical q-input itself, including its finite fractional ideals, is
invariant under every multiplicative log-shell-compatible identification. -/
theorem act_qRegion_of_logShellCompat {w : Scaling D} (hw : LogShellCompat D w) :
    act D w (qRegion D) = qRegion D := by
  have hO : act D w (integralRegion D) = integralRegion D := by
    funext i
    refine admissibleRegion_ext D (funext fun v => ?_)
    cases v with
    | infinite => rfl
    | finite p =>
      let P := LocalTheory.packet D.placeSect (InitialThetaData.Lab (nC D) i) (.finite p)
      change actMap D w i p '' P.integralRegion = P.integralRegion
      rw [← P.scaledIntegral_one]
      exact actMap_scaledIntegral D hw i p (fun _ => 1)
  have comm : w * qScale D = qScale D * w := by
    apply Scaling.ext
    funext i p c
    exact mul_comm _ _
  rw [qRegion, ← act_qScale, ← act_mul, comm, act_mul, hO]

/-- The geometric realization in the target column, required in Steps (xi-b)
and (xi-d), follows for every model whose Kummer scalings preserve the
log-shell. The same designated label works before and after transport. -/
theorem transportRealisation_of_logShellCompat (M : MultiContainer D)
    (hK : ∀ a, LogShellCompat D (M.kum a)) : M.TransportRealisation := by
  intro a b choice S
  obtain ⟨l,hl⟩ := (M.alg.realisation choice S).2
  let w := M.kum b * (M.kum a)⁻¹
  have hw : LogShellCompat D w := logShellCompat_mul (hK b) (logShellCompat_inv (hK a))
  have hh := act_hullOf_of_logShellCompat D hw (thetaImage_isAdmissible D l)
  refine ⟨l,fun i => ?_⟩
  have h := act_le (w := w) hl i
  rw [hh] at h
  exact h

/-- If the canonical q-region is outside the designated image hulls, every
transported algorithm output differs from that actual region. -/
theorem transport_out_ne_qRegion_of_excluded {M : MultiContainer D}
    (hK : ∀ a, LogShellCompat D (M.kum a))
    (hq : ¬ InHullOfImage D (qRegion D)) (a b : M.HT)
    (choice : M.alg.Choice (M.alg.qBPS b) a) (S : Ind3 D) :
    M.transport a b (M.alg.out choice S) ≠ qRegion D := by
  intro heq
  exact hq (heq ▸ transportRealisation_of_logShellCompat D M hK a b choice S)

/-- If the canonical input is excluded, then even the full hull for each
label choice has a strict finite component-volume loss. This tests the
normalized local Haar volumes and applies independently of how a proposed
transport acts inside a component. -/
theorem exists_finite_component_loss_of_qRegion_excluded
    (hq : ¬ InHullOfImage D (qRegion D))
    (l : ∀ i, InitialThetaData.Lab (nC D) i) :
    ∃ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)),
      let V := fun U : Region D => LocalConstruct.componentVol (.finite p)
        (LocalTheory.tuple D.placeSect (.finite p) c)
        (LocalTheory.proj D.placeSect (.finite p) c ((U i).region (.finite p)))
      V (hullOf D (thetaImage D l)) < V (qRegion D) := by
  by_contra! h
  apply hq
  refine ⟨l,fun i v => ?_⟩
  have hproj (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod v) :
      LocalTheory.proj D.placeSect v c ((qRegion D i).region v) ⊆
        LocalTheory.proj D.placeSect v c ((hullOf D (thetaImage D l) i).region v) := by
    cases v with
    | finite p => exact (qRegion_component_subset_iff_volume D i p c l).mpr (le_of_not_gt (h i p c))
    | infinite => exact qRegion_arch_subset D i c
  obtain ⟨fam,hf,hR⟩ := isAdmissible_hullOf D _ (thetaImage_isAdmissible D l) i v
  change (hullOf D (thetaImage D l) i).region v = _ at hR
  intro y hy
  rw [hR]
  intro c
  have hc := hproj c ⟨y,hy,rfl⟩
  rw [hR,LocalTheory.proj_productRegion D.placeSect v fam
    (fun c => LocalTheory.admissible_nonempty D.Kt _ _ _ (hf c))] at hc
  exact hc

/-- Every admissible representative inside a single designated hull loses
volume in some finite tensor component whenever the marked q-region is
excluded. In particular this applies to equal-global-volume representatives. -/
theorem inHullOfImage_exists_finite_volume_loss {U : Region D} (hU : IsAdelic D U)
    (hu : InHullOfImage D U) (hq : ¬ InHullOfImage D (qRegion D)) :
    ∃ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)),
      let V := fun R : Region D => LocalConstruct.componentVol (.finite p)
        (LocalTheory.tuple D.placeSect (.finite p) c)
        (LocalTheory.proj D.placeSect (.finite p) c ((R i).region (.finite p)))
      V U < V (qRegion D) := by
  obtain ⟨l,hl⟩ := hu
  obtain ⟨i,p,c,hloss⟩ := exists_finite_component_loss_of_qRegion_excluded D hq l
  refine ⟨i,p,c,lt_of_le_of_lt ?_ hloss⟩
  refine LocalConstruct.componentVol_le_of_subset (Set.image_mono (hl i (.finite p))) ?_ ?_
  · obtain ⟨fam,hfam,hR⟩ := hU i (.finite p)
    rw [hR,LocalTheory.proj_productRegion D.placeSect _ fam
      (fun c => LocalTheory.admissible_nonempty D.Kt _ _ _ (hfam c))]
    exact LocalConstruct.admissible_haar_pos (hfam c)
  · obtain ⟨a,_,heq⟩ := LocalTheory.isHullRegion_of_mem_hullRegions D.placeSect _ (.finite p) _
      (((LocalTheory.hull D.placeSect (nC D)).system i (.finite p)).hull_mem_hullRegions
        (thetaImage_isAdmissible D l i (.finite p)))
    change (hullOf D (thetaImage D l) i).region (.finite p) = _ at heq
    rw [heq]
    exact LocalTheory.haar_proj_scaledIntegral_lt_top D.placeSect _ _ _ _ _

/-- On arbitrarily high degree-one points the selected data admit a
simultaneous exact-volume representative. Every transported algorithm output
in a log-shell-compatible multiplicative model differs from the marked
q-region as a set. -/
theorem unbounded_exact_volume_without_transported_qRegion (H : ℝ) :
    ∃ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 ∧ H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x)
        (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x)
        (deltaBound 1) ℓ), ∃ A : AdmissibleLegendrePrime x s.prime,
        let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
        Corollary312Variant (concreteVariantData D) ∧ SimultaneousInputVolume D ∧
        ∀ (M : MultiContainer D), (∀ a, LogShellCompat D (M.kum a)) →
          ∀ (a b : M.HT) (choice : M.alg.Choice (M.alg.qBPS b) a) (S : Ind3 D),
            M.transport a b (M.alg.out choice S) ≠ qRegion D := by
  obtain ⟨x,hx,hd,hH,hs,ha⟩ := unbounded_exact_comparison_without_canonical_containment H
  refine ⟨x,hx,hd,hH,hs,fun ℓ s => ?_⟩
  obtain ⟨A,hV,hq,hS,_⟩ := ha ℓ s
  exact ⟨A,hV,hS,fun _ hk => transport_out_ne_qRegion_of_excluded _ hk hq⟩

end MochizukiABC
