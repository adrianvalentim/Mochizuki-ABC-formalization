import MochizukiABC.Arithmetic
import MochizukiABC.Hull
import MochizukiABC.ComponentBounds
import IutLean.Multiradial.Cor312
import Iut.Abc.FormalConjectures
import Iut.WallEquiv.Basic

namespace MochizukiABC

universe u v

open PilotModels.Stage1

/-- The signed-pilot schema evaluated on the trunk's actual designated-label volumes.
This equivalence requires neither a match of two unspecified real lines nor a positivity
assumption. The choice of the concrete right-hand side is essential here. -/
theorem variant_iff_signedPilots (D : Iut.InitialThetaData.{0}) :
    let X := Iut.concreteVariantData D
    Iut.Corollary312Variant X ↔
      Corollary312Inequality (signedPilotLogVolume .theta X.rhsData.rhs)
        (signedPilotLogVolume .q X.qPilot.lhs) := by
  dsimp only
  rw [Iut.corollary312Variant_iff]
  simp [Corollary312Inequality, signedPilotLogVolume]

theorem abc_of_variant (h : Iut.Cor312VariantHolds) : ABC :=
  abc_iff_classical.mpr (Iut.classicalABC_of_variant h)

/-- A comparison derived with another pilot model can be consumed only after it has
been proved on the two concrete pilot volumes for every initial theta datum. -/
theorem abc_of_signedPilots (h : ∀ D : Iut.InitialThetaData.{0},
    let X := Iut.concreteVariantData D
    Corollary312Inequality (signedPilotLogVolume .theta X.rhsData.rhs)
      (signedPilotLogVolume .q X.qPilot.lhs)) : ABC :=
  abc_of_variant fun D => (variant_iff_signedPilots D).2 (h D)

/-- A containment model supplies the signed comparison once its two volumes have
been independently identified on (or bounded against) the concrete arithmetic data. -/
theorem abc_of_containmentModels
    (P : Iut.InitialThetaData.{0} → IUT.Multiradial.PilotVolumeData.{u,v})
    (hq : ∀ D, (Iut.concreteVariantData D).qPilot.lhs ≤ (P D).negLogQ)
    (hθ : ∀ D, (P D).negLogTheta ≤ (Iut.concreteVariantData D).rhsData.rhs) : ABC :=
  abc_of_variant fun D => (hq D).trans ((P D).cor312.trans (hθ D))

/-- A local route into the open arithmetic inequality. The right-hand side and its
weights are fixed by the initial datum. The proposed lower estimates and the
comparison with the q-pilot must be supplied by a future proof. -/
theorem variant_of_componentBounds (D : Iut.InitialThetaData.{0})
    (lower : ∀ i p, D.rhsData.container.Components i p → ℝ)
    (hsupp : ∀ i, (Function.support fun p =>
      ∑ c, D.rhsData.vol.packetWeight i p c * lower i p c).Finite)
    (hle : ∀ i p c, lower i p c ≤
      D.rhsData.vol.componentVol i p c (componentRegion D.rhsData i p c))
    (hq : D.qPilot.lhs ≤ componentAverage D.rhsData lower) :
    Iut.Corollary312Variant (Iut.concreteVariantData D) := by
  apply hq.trans
  apply componentAverage_le_rhs D.rhsData lower _ hsupp hle
  intro i p c
  exact ⟨1, Iut.LocalTheory.one_mem_integral D.Kt p (Iut.LocalTheory.tuple D.placeSect p c)⟩

/-- Consequences on the same hypothesis, across the integer, logarithmic and
exceptional-quality formulations. -/
theorem consequences_of_variant (h : Iut.Cor312VariantHolds) :
    Iut.ClassicalABCInt ∧ LeanFormal.IUT.ABCLogConjecture ∧
      Abc.ABCConjectureFinite ∧ FormalConjecturesABC.qualityVariant := by
  have habc := abc_of_variant h
  exact ⟨Iut.classicalABC_iff_int.mp habc, abc_iff_log.mp habc, abc_iff_finite.mp habc,
    Iut.classicalABC_iff_qualityVariant.mp habc⟩

/-- A proposed uniform solution of the identified-copies (SS) inequality suffices. -/
theorem abc_of_ss (h : ∀ D : Iut.InitialThetaData.{0}, Iut.Wall.SSIneq D) : ABC :=
  abc_of_variant (Iut.WallEquiv.classicalABC_of_ss h).1

/-- The exact-volume witness from primitive-lean's pilot-window comparison can equivalently
be replaced by an admissible region above the required threshold. The converse constructs an
exact witness using the full interval of attainable log-volumes proved by the IUT trunk. -/
theorem pilotWindow_iff_ss (D : Iut.InitialThetaData.{0}) :
    (∃ S : Iut.Wall.Ind3 D, -(Iut.Wall.sFactor (Iut.Wall.nC D) * D.qPilot.absLogQ) +
      Iut.Wall.logVol D S.1 = -D.qPilot.absLogQ) ↔ Iut.Wall.SSIneq D := by
  let target := (Iut.Wall.sFactor (Iut.Wall.nC D) - 1) * D.qPilot.absLogQ
  change _ ↔ target ≤ _
  rw [← Iut.Wall.exists_ind3_logVol_iff D target]
  constructor <;> rintro ⟨S, h⟩ <;> exact ⟨S, by dsimp only [target] at *; linarith⟩

end MochizukiABC
