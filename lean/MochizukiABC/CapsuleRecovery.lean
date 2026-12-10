import Iut.Arakelov.ArchScaling
import MochizukiABC.FullPilotRecovery
import MochizukiABC.LocalPilotComparison
import MochizukiABC.StepXIAudit

/-! # Simultaneous global recovery in every procession capsule

This tests recovering the q-pilot in each capsule of the modeled algorithm
before taking the procession average. Each capsule is still global over
all places. The last capsule determines whether this stronger recovery works.
-/

namespace MochizukiABC
open Iut Iut.LocalTheory Iut.Wall Iut.WallEquiv Iut.LogLink Iut.ThetaLink
open scoped Classical
noncomputable section
variable (D : InitialThetaData.{0})

/-- Global signed log-volume of one capsule. -/
def capsuleVolume (U : Region D) (i : Fin (nC D)) : ℝ :=
  (vol D.placeSect (nC D)).globalVol (U i)

/-- Exact upper endpoint for a single capsule of a transported algorithm output. -/
def capsuleOutputBound (i : Fin (nC D)) : ℝ :=
  -((i:ℝ)+1)^2 * D.qPilot.absLogQ +
    (((i:ℝ)+2) * (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
      ((i:ℝ)+1)/2 * Real.log 2)

theorem capsuleVolume_mono {U V : Region D} (hU : IsAdelic D U) (hV : IsAdelic D V)
    (i : Fin (nC D)) (hin : U i ≤ V i) : capsuleVolume D U i ≤ capsuleVolume D V i := by
  apply finsum_le_finsum' ((vol D.placeSect (nC D)).finite_support_packetVol _)
    ((vol D.placeSect (nC D)).finite_support_packetVol _)
  intro t
  apply packetVol_le_of_subset D.placeSect _ i t (hU i t) _ (hin t)
  intro c
  obtain ⟨f, hf, he⟩ := hV i t
  rw [he, proj_productRegion D.placeSect t f (fun b => admissible_nonempty _ t _ _ (hf b)) c]
  exact LocalConstruct.admissible_haar_lt_top (hf c)

theorem capsuleVolume_lgp {U : Region D} (hU : IsAdelic D U) (i : Fin (nC D)) :
    capsuleVolume D (lgp D U) i = -((i:ℝ)+1)^2 * D.qPilot.absLogQ + capsuleVolume D U i := by
  have hi := globalVol_lgp_integral D i
  change capsuleVolume D (lgp D (integralRegion D)) i = _ at hi
  rw [show -((i:ℝ)+1)^2 * D.qPilot.absLogQ = _ from
    (by simpa only [Nat.cast_add, Nat.cast_one, QPilotData.absLogQ] using hi.symm)]
  unfold capsuleVolume LogVolumeData.globalVol
  rw [← finsum_add_distrib ((vol D.placeSect (nC D)).finite_support_packetVol _)
    ((vol D.placeSect (nC D)).finite_support_packetVol _)]
  exact finsum_congr fun t => packetVol_lgp D hU i t

theorem capsuleVolume_qRegion (i : Fin (nC D)) :
    capsuleVolume D (qRegion D) i = -D.qPilot.absLogQ := by
  simpa only [qRegion, capsuleVolume, Nat.cast_one, neg_one_mul, QPilotData.absLogQ] using
    globalVol_pow_integral D (fun _ => 1) (labOne D) i

/-- At each capsule the designated hull adds exactly the total local (Ind2) gain. -/
theorem capsuleVolume_designated (i : Fin (nC D)) :
    capsuleVolume D D.rhsData.thetaHull i = capsuleOutputBound D i + ∑ᶠ t, gapHullAt D i t := by
  have h := finsum_congr (gapHullAt_eq D i)
  rw [finsum_sub_distrib ((vol D.placeSect (nC D)).finite_support_packetVol _)
    ((vol D.placeSect (nC D)).finite_support_packetVol _)] at h
  change _ = capsuleVolume D D.rhsData.thetaHull i - capsuleVolume D (lgp D (hullOf D (vcI D))) i at h
  rw [capsuleVolume_lgp D (isAdelic_hullOf_vcI D),
    show capsuleVolume D (hullOf D (vcI D)) i = _ from capsuleShellVolume_eq D i] at h
  unfold capsuleOutputBound
  linarith only [h]

open Iut.Arakelov in
/-- On moduli-invariant idelic representatives, even a different global principal
correction in each capsule preserves every capsule's volume. -/
theorem capsuleVolume_mul_diag (f : Fin (nC D) → FullScalingDatum D) (hf : ∀ i, (f i).IsModInvariant)
    (l : ∀ i, InitialThetaData.Lab (nC D) i) (x : Fin (nC D) → D.Fmod) (hx : ∀ i, x i ≠ 0)
    (i : Fin (nC D)) :
    capsuleVolume D (fullScale D (fun j => (f j).mul (FullScalingDatum.diag (x j) (hx j))) l
      (integralRegion D)) i = capsuleVolume D (fullScale D f l (integralRegion D)) i := by
  simp only [capsuleVolume, globalVol_fullScale_integral]
  rw [← FullScalingDatum.degNorm_toBundle _ (FullScalingDatum.isModInvariant_mul (hf i)
    (FullScalingDatum.isModInvariant_diag (x i) (hx i))), ← FullScalingDatum.degNorm_toBundle _ (hf i),
    FullScalingDatum.toBundle_mul, ArithLineBundle.degNorm_mul, FullScalingDatum.degNorm_toBundle_diag, add_zero]

variable {L : LogThetaLattice D} (K : FullKummer L)

/-- Both the finite scalings and the archimedean identifications preserve the
global reading of each capsule on every adelic input. -/
theorem capsuleVolume_fullKummer (a b : ℤ × ℤ) (U : Region D) (hU : IsAdelic D U) (i : Fin (nC D)) :
    capsuleVolume D (K.transport a b U) i = capsuleVolume D U i := by
  let W := K.kum b * (K.kum a)⁻¹
  unfold capsuleVolume LogVolumeData.globalVol
  apply finsum_congr
  intro t
  cases t with
  | finite p =>
    change capsulePacketVolumes D (act D W.1 U) i (.finite p) = capsulePacketVolumes D U i (.finite p)
    apply capsuleVolume_fixed_by_shell_transport D _ _ U hU
    exact logShellCompat_mul (K.toLatticeKummer.logShellCompat b)
      (logShellCompat_inv (K.toLatticeKummer.logShellCompat a))
  | infinite =>
    change (vol D.placeSect (nC D)).packetVol i .infinite (arcMap D W.2 i '' (U i).region .infinite) =
      (vol D.placeSect (nC D)).packetVol i .infinite ((U i).region .infinite)
    rw [packetVol_eq, packetVol_eq]
    refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) ?_
    have h : proj D.placeSect .infinite c (arcMap D W.2 i '' (U i).region .infinite) =
        LocalConstruct.archIndMap _ (W.2 i c).1 (W.2 i c).2 '' proj D.placeSect .infinite c ((U i).region .infinite) := by
      unfold proj
      rw [Set.image_image, Set.image_image]
      rfl
    exact (congrArg (LocalTheory.componentVol D.Kt .infinite _) h).trans (componentVol_image_archIndMap _ _ _ _)

/-- One (Ind3) input simultaneously realizes prescribed global volumes in all
capsules exactly when each target lies below its own upper endpoint. -/
theorem transported_capsule_profile_iff (a b : ℤ × ℤ) {B : K.toLatticeKummer.model.alg.BPSA}
    (choice : K.toLatticeKummer.model.alg.Choice B a) (z : Fin (nC D) → ℝ) :
    (∃ S : Ind3 D, ∀ i, capsuleVolume D (K.transport a b (K.toLatticeKummer.model.alg.out choice S)) i = z i) ↔
      ∀ i, z i ≤ capsuleOutputBound D i := by
  let H := hullOf D (vcI D)
  have hH := isAdelic_hullOf_vcI D
  have hv (S : Ind3 D) (i : Fin (nC D)) :
      capsuleVolume D (K.transport a b (K.toLatticeKummer.model.alg.out choice S)) i =
        -((i:ℝ)+1)^2 * D.qPilot.absLogQ + capsuleVolume D S.1 i := by
    rw [capsuleVolume_fullKummer D K a b _ (K.toLatticeKummer.model.alg.realisation choice S).1]
    exact capsuleVolume_lgp D S.2.1 i
  have hendpoint (i : Fin (nC D)) :
      capsuleOutputBound D i = -((i:ℝ)+1)^2 * D.qPilot.absLogQ + capsuleVolume D H i :=
    congrArg (_ + ·) (capsuleShellVolume_eq D i).symm
  constructor
  · rintro ⟨S, hS⟩ i
    rw [← hS i, hv, hendpoint]
    exact add_le_add_right (capsuleVolume_mono D S.2.1 hH i (S.2.2 i)) _
  · intro hz
    let t (i : Fin (nC D)) := Real.exp (z i - capsuleOutputBound D i)
    let S : Ind3 D := ⟨fun i => archScale D (t i) H i,
      fun i => isAdelic_archScale D (Real.exp_pos _) hH i,
      fun i => archScale_hullOf_le D (isAdelic_vcI D) (Real.exp_pos _)
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hz i))) i⟩
    refine ⟨S, fun i => ?_⟩
    rw [hv]
    change _ + (vol D.placeSect (nC D)).globalVol (LocalTheory.archScale _ _ (t i) i (H i)) = _
    rw [globalVol_archScale _ _ (Real.exp_pos _) i (hH i), Real.log_exp, hendpoint]
    change _ + (capsuleVolume D H i + _) = _
    ring

/-- With nonnegative shell and archimedean terms, the last capsule condition
implies every earlier capsule condition. -/
private theorem lower_capsules {j n A B C : ℝ} (hj : 1 ≤ j) (hjn : j ≤ n) (hn : 1 < n)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (h : (n^2-1)*A ≤ (n+1)*B+n*C) :
    (j^2-1)*A ≤ (j+1)*B+j*C := by
  have hj' : 0 ≤ j^2-1 := by nlinarith only [hj, sq_nonneg (j-1)]
  have hn' : 0 < n^2-1 := by nlinarith only [hn, sq_nonneg (n-1)]
  apply (mul_le_mul_iff_right₀ hn').mp
  have hb : 0 ≤ (j+1)*(n+1)*(n-j)*B := by positivity [sub_nonneg.mpr hjn]
  have hc : 0 ≤ (n*j+1)*(n-j)*C := by positivity [sub_nonneg.mpr hjn]
  nlinarith only [mul_le_mul_of_nonneg_left h hj', hb, hc]

/-- Recovering the marked q-volume in every capsule is equivalent to this one
arithmetic inequality for the final capsule. -/
theorem transported_all_q_capsules_iff (a b : ℤ × ℤ) {B : K.toLatticeKummer.model.alg.BPSA}
    (choice : K.toLatticeKummer.model.alg.Choice B a) :
    (∃ S : Ind3 D, ∀ i, capsuleVolume D (K.transport a b (K.toLatticeKummer.model.alg.out choice S)) i =
      capsuleVolume D (qRegion D) i) ↔
    ((nC D : ℝ)^2-1)*D.qPilot.absLogQ ≤ ((nC D : ℝ)+1) *
      (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) + (nC D : ℝ)/2*Real.log 2 := by
  rw [transported_capsule_profile_iff]
  let Q := D.qPilot.absLogQ
  let B₀ := Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p
  let C := Real.log 2 / 2
  have hB : 0 ≤ B₀ := add_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))
    (Finset.sum_nonneg fun p _ => StepXIAudit.primeShellMass_nonneg D p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hn : 2 ≤ nC D := D.two_le_ellStar
  have hj (i : Fin (nC D)) : capsuleVolume D (qRegion D) i ≤ capsuleOutputBound D i ↔
      (((i:ℝ)+1)^2-1)*Q ≤ ((i:ℝ)+1+1)*B₀ + ((i:ℝ)+1)*C := by
    rw [capsuleVolume_qRegion, capsuleOutputBound]
    dsimp only [Q, B₀, C]
    constructor <;> intro h <;> linarith only [h]
  constructor
  · intro h
    let last : Fin (nC D) := ⟨nC D - 1, by omega⟩
    have he : (last:ℝ)+1 = nC D := by
      exact_mod_cast (show last.val + 1 = nC D by dsimp [last]; omega)
    have hlast := (hj last).mp (h last)
    rw [he] at hlast
    dsimp only [B₀, C, Q] at hlast
    linarith only [hlast]
  · intro h i
    apply (hj i).mpr
    have hij : (i:ℝ)+1 ≤ nC D := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    refine lower_capsules (by linarith only [Nat.cast_nonneg (α := ℝ) i.val]) hij
      (by exact_mod_cast (by omega : 1 < nC D)) hB hC ?_
    dsimp only [Q, B₀, C]
    linarith only [h]

end
end MochizukiABC
