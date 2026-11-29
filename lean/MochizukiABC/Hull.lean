import M3.relative.ActualValuePartProfileIndependence
import PilotModels.Stage1.CorollarySchema
import ABC3.Skeleton.IUTchIII.Cor312

namespace MochizukiABC

open IUTFormal.M3.Theorem311.Remark395
open PilotModels.Stage1

/-- Urahigashi's finite-place comparison with one-sided local estimates. The witness is
a possible region, the weights are nonnegative, and volumes use the indicated signed scale. -/
theorem signedComparison_of_localBounds {α ι : Type*} (Ω : HullOperator α)
    {family : Set (Set α)} {T : Set α} {μ : Set α → ℝ} {q : ℝ}
    (places : Finset ι) (w qv θv : ι → ℝ)
    (hμ : Monotone μ) (hdom : Ω.isDomain (⋃₀ family)) (hT : T ∈ family)
    (hq : q ≤ ∑ i ∈ places, w i * qv i)
    (hθ : ∑ i ∈ places, w i * θv i ≤ μ T)
    (hw : ∀ i ∈ places, 0 ≤ w i) (hlocal : ∀ i ∈ places, qv i ≤ θv i) :
    Corollary312Inequality (signedPilotLogVolume .theta (μ (Ω.φ (⋃₀ family))))
      (signedPilotLogVolume .q q) := by
  apply corollary312_of_signed_le
  have hsum := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlocal i hi) (hw i hi)
  have hsub : T ⊆ Ω.φ (⋃₀ family) := (Set.subset_sUnion_of_mem hT).trans (Ω.P2 hdom)
  exact hq.trans (hsum.trans (hθ.trans (hμ hsub)))

/-- Transfer the output-membership argument in the extended-real pilot model to real
signed volumes. The finite upper comparison excludes an infinite theta volume. -/
theorem signedComparison_of_outputMembership
    (P : ABC3.Interface.IUTchIII.PilotObjectData) {q θ : ℝ}
    (houtputs : ABC3.Skeleton.IUTchIII.OutputLogVolumesEq P)
    (hmem : ABC3.Skeleton.IUTchIII.QLogVolMem P)
    (hq : (q : WithTop ℝ) ≤ ABC3.Skeleton.IUTchIII.qLogVol P)
    (hθ : ABC3.Skeleton.IUTchIII.thetaLogVol P ≤ (θ : WithTop ℝ)) :
    Corollary312Inequality (signedPilotLogVolume .theta θ) (signedPilotLogVolume .q q) := by
  apply corollary312_of_signed_le
  exact WithTop.coe_le_coe.mp (hq.trans
    ((ABC3.Skeleton.IUTchIII.cor_3_12_inequality P houtputs hmem).trans hθ))

end MochizukiABC
