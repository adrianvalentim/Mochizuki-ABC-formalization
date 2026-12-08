import MochizukiABC.PilotDeficit
import Iut.LogLink.Thm311

/-!
# Recovery of the q-pilot in Step (xi-f)

For each initial datum we compute all attainable absolute errors against the fixed
input log-volume. The first calculation allows every adelic region in the hull of a
single label image. The second follows the outputs of the unit-induced Kummer model
along a fixed transport. Both minima are attained.
-/

namespace MochizukiABC

open Iut Iut.Wall Iut.LogLink Iut.WallEquiv

private theorem error_range_of_halfLine {α : Type*} (measure : α → ℝ) (allowed : α → Prop)
    {R : ℝ} (hR : ∀ x, (∃ a, allowed a ∧ measure a = x) ↔ x ≤ R) (q e : ℝ) :
    (∃ a, allowed a ∧ |q - measure a| = e) ↔ max 0 (q - R) ≤ e := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hbound := (hR _).mp ⟨a, ha, rfl⟩
    exact max_le (abs_nonneg _) ((sub_le_sub_left hbound q).trans (le_abs_self _))
  · intro h
    obtain ⟨he, hq⟩ := max_le_iff.mp h
    obtain ⟨a, ha, hv⟩ := (hR (q - e)).mpr (by linarith only [hq])
    exact ⟨a, ha, by rw [hv, sub_sub_cancel, abs_of_nonneg he]⟩

/-- The errors attained by actual adelic regions in the designated-label output hull
are precisely the reals at least the positive part of the explicit arithmetic deficit. -/
theorem pilotRecoveryError_iff (D : InitialThetaData.{0}) (e : ℝ) :
    (∃ U : Region D, IsAdelic D U ∧ InHullOfImage D U ∧ |D.qPilot.lhs - logVol D U| = e) ↔
      max 0 (pilotDeficit D) ≤ e := by
  rw [pilotDeficit_eq]
  have heq (x : ℝ) :
      (∃ U : Region D, (IsAdelic D U ∧ InHullOfImage D U) ∧ logVol D U = x) ↔
        x ≤ (concreteVariantData D).rhsData.rhs := by
    simpa only [and_assoc] using exists_adelic_iff D x
  change _ ↔ max 0 (D.qPilot.lhs - (concreteVariantData D).rhsData.rhs) ≤ e
  simpa only [and_assoc] using error_range_of_halfLine _ _ heq D.qPilot.lhs e

/-- In the unit-induced lattice model the entire error interval survives every
choice of vertices and every allowed link choice. Its endpoint includes the loss
from restricting to the lattice algorithm's actual transported outputs. -/
theorem transportedPilotRecoveryError_iff (D : InitialThetaData.{0}) {L : LogThetaLattice D}
    (K : LatticeKummer L) (a b : ℤ × ℤ) (choice : K.model.alg.Choice (K.model.alg.qBPS b) a)
    (e : ℝ) :
    (∃ S : Ind3 D,
      |D.qPilot.lhs - logVol D (K.model.transport a b (K.model.alg.out choice S))| = e) ↔
      max 0 (pilotDeficit D + processionOrbitGain D) ≤ e := by
  let output S := logVol D (K.model.transport a b (K.model.alg.out choice S))
  let k := -(sFactor (nC D) * D.qPilot.absLogQ)
  let V := logVol D (hullOf D (vcI D))
  have hvol (S : Ind3 D) : output S = k + logVol D S.1 :=
    logVol_transport_out a b choice S
  have hrange (x : ℝ) : (∃ S, True ∧ output S = x) ↔ x ≤ k + V := by
    constructor
    · rintro ⟨S, -, rfl⟩
      exact (hvol S).le.trans (add_le_add_right (logVol_le_vcI D S) k)
    · intro hx
      obtain ⟨S, hS⟩ := (exists_ind3_logVol_iff D (x - k)).mpr (by
        change x - k ≤ V
        linarith only [hx])
      exact ⟨S, trivial, by rw [hvol, hS]; ring⟩
  have h := error_range_of_halfLine _ _ hrange D.qPilot.lhs e
  simp only [true_and] at h
  rw [pilotDeficit_eq, ← gap_eq_processionOrbitGain, gap_eq_rhs_add]
  have heq : D.qPilot.lhs - D.rhsData.rhs +
      ((concreteVariantData D).rhsData.rhs + sFactor (nC D) * D.qPilot.absLogQ - V) =
      D.qPilot.lhs - (k + V) := by
    change D.qPilot.lhs - D.rhsData.rhs +
      (D.rhsData.rhs + sFactor (nC D) * D.qPilot.absLogQ - V) = D.qPilot.lhs - (k + V)
    dsimp [k]
    ring
  rw [heq]
  exact h

end MochizukiABC
