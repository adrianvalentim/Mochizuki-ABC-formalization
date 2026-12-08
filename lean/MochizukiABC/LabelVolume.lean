import MochizukiABC.Indeterminacy
import Iut.Concrete.Literal

/-!
# Label choice in the local log-volume

IUT III, Corollary 3.12 takes the hull of possible images. IUT IV, Theorem 1.10,
steps (iv)–(v) uses the distinguished label. The pinned model formalizes both
readings. Here we quantify their difference on a tuple containing a label at
which the q-root is one.
-/

namespace MochizukiABC

open Iut Iut.Wall Iut.WallEquiv Iut.LocalTheory NumberField
open scoped Pointwise

noncomputable section
variable (D : InitialThetaData.{0})

/-- Normalized log-volume after taking the least hull over a set of label positions. -/
def labelHullVolume (i : Fin (nC D)) (v : RationalPlace)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) (S : Set (InitialThetaData.Lab (nC D) i)) : ℝ :=
  LocalTheory.componentVol D.Kt v (tuple D.placeSect v c) (leastHull v (tuple D.placeSect v c)
    (D.thetaComponentOn (nC D) i S v c))

theorem labelHullVolume_mono (i : Fin (nC D)) (v : RationalPlace)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) {S T : Set (InitialThetaData.Lab (nC D) i)}
    (hne : S.Nonempty) (hST : S ⊆ T) :
    labelHullVolume D i v c S ≤ labelHullVolume D i v c T := by
  have ht := D.thetaComponentOn_admissible _ i T (hne.mono hST) v c
  exact LocalConstruct.componentVol_le_of_subset
    (leastHull_mono (D.thetaComponentOn_mono _ i hST v c) ht)
    (LocalConstruct.admissible_haar_pos (leastHull_admissible (D.thetaComponentOn_admissible _ i S hne v c)))
    (LocalConstruct.admissible_haar_lt_top (leastHull_admissible ht))

/-- A label with q-root one puts the unscaled tensor-product shell in the
literal region. The designated label may instead contract by an integer power of p. -/
theorem mixedLabelVolume_loss (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))
    (l : InitialThetaData.Lab (nC D) i) (hgood : D.qroot (sectPlace D.placeSect (c l)) = 1) :
    let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
    let m := ⌊thetaOrder D i w -
      (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋
    (m : ℝ) * Real.log p ≤
      labelHullVolume D i (.finite p) c (InitialThetaData.litLabels _ i) -
        labelHullVolume D i (.finite p) c (InitialThetaData.ivLabels _ i) := by
  dsimp only
  let C := tuple D.placeSect (.finite p) c
  let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
  let v := thetaOrder D i w
  let m := ⌊v - (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋
  let shellVol := LocalConstruct.componentVol (.finite p) C (leastHull (.finite p) C (shell D.Kt p C))
  have hscale : D.scaleEltAt (nC D) i p c l = 1 := by
    unfold InitialThetaData.scaleEltAt
    rw [hgood, one_pow, map_one]
  have hsub : shell D.Kt p C ⊆ D.thetaFiniteOn (nC D) i (InitialThetaData.litLabels _ i) p c := by
    intro x hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨id, id_mem_indAut D.Kt _ _, x, ?_, rfl⟩
    apply Set.mem_iUnion₂.mpr
    exact ⟨l, Set.mem_univ _, by simpa only [hscale, one_smul] using hx⟩
  have ht := D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i) (.finite p) c
  have hs := leastHull_admissible (shell_admissible (K := D.Kt) p C)
  have hlit : shellVol ≤ labelHullVolume D i (.finite p) c (InitialThetaData.litLabels _ i) :=
    LocalConstruct.componentVol_le_of_subset (leastHull_mono hsub ht)
      (LocalConstruct.admissible_haar_pos hs) (LocalConstruct.admissible_haar_lt_top (leastHull_admissible ht))
  have h := ind2Term_le D i p c
  change labelHullVolume D i (.finite p) c (InitialThetaData.ivLabels _ i) -
    LocalConstruct.componentVol (.finite p) C (D.scaleElt (nC D) i p c •
      leastHull (.finite p) C (shell D.Kt p C)) ≤ (v - m) * Real.log p at h
  rw [LocalConstruct.componentVol_units_smul (D.isUnit_scaleElt _ i p c)
    (LocalConstruct.admissible_haar_pos hs) (LocalConstruct.admissible_haar_lt_top hs)] at h
  have hq := Wall.componentVol_scaleElt D i p c
  change LocalConstruct.componentVol (.finite p) C (_ • LocalConstruct.integralAt (.finite p) C) = _ at hq
  rw [hq] at h
  have hqord : v = ((i.val + 1 : ℕ) : ℝ) ^ 2 * ordp D.Kt w (D.qroot w) := by
    unfold v thetaOrder
    rw [LocalTheory.ordp_pow D.Kt _ _ (D.qroot_ne_zero _)]
    push_cast
    ring
  change labelHullVolume D i (.finite p) c (InitialThetaData.ivLabels _ i) -
    (-(((i.val + 1 : ℕ) : ℝ) ^ 2 * ordp D.Kt w (D.qroot w)) * Real.log p + shellVol) ≤ _ at h
  rw [← hqord] at h
  change (m : ℝ) * Real.log p ≤ _
  linarith only [h, hlit]

private theorem labelPacket_eq
    (S : ∀ i : Fin (nC D), Set (InitialThetaData.Lab (nC D) i)) (hne : ∀ i, (S i).Nonempty)
    (i : Fin (nC D)) (v : RationalPlace) :
    (vol D.placeSect (nC D)).packetVol i v (((D.rhsDataOn S hne).thetaHull i).region v) =
      ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v, tupleWeight v c * labelHullVolume D i v c (S i) := by
  rw [packetVol_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  apply congrArg (tupleWeight v c * ·)
  apply congrArg (LocalTheory.componentVol _ _ _)
  exact proj_hull_productRegion D.placeSect (nC D) i v
    (fun c => D.thetaComponentOn _ i (S i) v c) (fun c => D.thetaComponentOn_admissible _ i _ (hne i) v c) c

/-- After the prescribed tuple weights and procession normalization, a discrepancy
at one component gives a lower bound for the difference of the two global readings. -/
theorem labelComponent_loss_le_global (i : Fin (nC D)) (v : RationalPlace)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) :
    tupleWeight v c * (labelHullVolume D i v c (InitialThetaData.litLabels _ i) -
        labelHullVolume D i v c (InitialThetaData.ivLabels _ i)) / nC D ≤
      D.rhsDataLit.rhs - D.rhsData.rhs := by
  classical
  let V := vol D.placeSect (nC D)
  let A (i : Fin (nC D)) (v : RationalPlace) := V.packetVol i v ((D.rhsDataLit.thetaHull i).region v)
  let B (i : Fin (nC D)) (v : RationalPlace) := V.packetVol i v ((D.rhsData.thetaHull i).region v)
  let Δ (i : Fin (nC D)) (v : RationalPlace) (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) :=
    tupleWeight v c * (labelHullVolume D i v c (InitialThetaData.litLabels _ i) -
      labelHullVolume D i v c (InitialThetaData.ivLabels _ i))
  have hΔ (i v c) : 0 ≤ Δ i v c := mul_nonneg (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    (sub_nonneg.mpr (labelHullVolume_mono D i v c (InitialThetaData.ivLabels_nonempty _ i)
      (InitialThetaData.ivLabels_subset_litLabels _ i)))
  have hdiff (i v) : A i v - B i v = ∑ c, Δ i v c := by
    rw [show A i v = _ from labelPacket_eq D _ (InitialThetaData.litLabels_nonempty _) i v,
      show B i v = _ from labelPacket_eq D _ (InitialThetaData.ivLabels_nonempty _) i v,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => (mul_sub ..).symm
  have hp (i v) : 0 ≤ A i v - B i v := (hdiff i v).symm ▸ Finset.sum_nonneg fun c _ => hΔ i v c
  have hA (i) : (Function.support (A i)).Finite := V.finite_support_packetVol _
  have hB (i) : (Function.support (B i)).Finite := V.finite_support_packetVol _
  have hfs (i) : (Function.support (fun v => A i v - B i v)).Finite :=
    ((hA i).union (hB i)).subset (Function.support_sub _ _)
  change Δ i v c / _ ≤ (∑ j, ∑ᶠ q, A j q) / (nC D : ℝ) - (∑ j, ∑ᶠ q, B j q) / (nC D : ℝ)
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← finsum_sub_distrib (hA _) (hB _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc Δ i v c ≤ ∑ t, Δ i v t := Finset.single_le_sum (fun t _ => hΔ i v t) (Finset.mem_univ c)
    _ = A i v - B i v := (hdiff i v).symm
    _ ≤ ∑ᶠ q, (A i q - B i q) := single_le_finsum _ (hfs i) (hp i)
    _ ≤ _ := Finset.single_le_sum (fun j _ => finsum_nonneg (hp j)) (Finset.mem_univ i)

/-- A good section place and a sufficiently contracted designated place over
the same rational prime force a strict separation in the global right-hand sides. -/
theorem rhs_lt_literal_of_mixed_places (i : Fin (nC D)) (p : Nat.Primes)
    (g b : Fiber D.Fmod (.finite p))
    (hg : D.qroot (sectPlace D.placeSect g) = 1)
    (hb : let w := sectPlace D.placeSect b
      1 ≤ thetaOrder D i w - (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))) :
    D.rhsData.rhs < D.rhsDataLit.rhs := by
  classical
  let d := InitialThetaData.distinguished (nC D) i
  let z : InitialThetaData.Lab (nC D) i := ⟨0, by simp [Procession.standard, procLabels]⟩
  let c := Function.update (fun _ => g) d b
  have hz : c z = g := Function.update_of_ne (zero_ne_distinguished D i) ..
  have hd : c d = b := Function.update_self ..
  have h := mixedLabelVolume_loss D i p c z (hz ▸ hg)
  dsimp only at h
  change (⌊thetaOrder D i (sectPlace D.placeSect (c d)) -
    (logLatticeA p (ramIdx D.Kt (sectPlace D.placeSect (c d))) +
      logLatticeB p (ramIdx D.Kt (sectPlace D.placeSect (c d))))⌋ : ℝ) * Real.log p ≤ _ at h
  rw [hd] at h
  let w := sectPlace D.placeSect b
  let m := ⌊thetaOrder D i w - (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋
  have hm : (1 : ℤ) ≤ m := Int.le_floor.mpr (by simpa using hb)
  have hpos : 0 < (m : ℝ) * Real.log p :=
    mul_pos (by exact_mod_cast (show 0 < m by omega)) (Real.log_pos (by exact_mod_cast p.2.one_lt))
  have hloss := labelComponent_loss_le_global D i (.finite p) c
  have hweight : 0 < tupleWeight (.finite p) c := Finset.prod_pos fun _ _ => weight_pos _ _ _
  exact sub_pos.mp (lt_of_lt_of_le (div_pos (mul_pos hweight (hpos.trans_le h))
    (by exact_mod_cast nC_pos D)) hloss)

end

end MochizukiABC
