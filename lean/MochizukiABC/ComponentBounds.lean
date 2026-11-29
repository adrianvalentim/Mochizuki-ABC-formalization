/-
Adapted from PublicThetaHullComponentFormula and PublicThetaHullUpperBound in
wyx66624/ABCConjecture. Copyright (c) 2026 ChatGPT, Apache License 2.0.
Port to the concrete Iut API: use ring units for the hull, require nonempty
product factors, and transport lower bounds as well as upper bounds.
See vendor/wyx66624/LICENSE and SOURCES.md.
-/
import Iut.Cor312.Statement

namespace MochizukiABC

open Iut
open scoped Pointwise

universe u v
variable {D : InitialThetaData.{u}} (R : RHSData.{u,v} D)

/-- Choose a component scaling for the actual hull of each theta-pilot packet. -/
private theorem existsScale (i : Fin R.container.proc.length) (p : RationalPlace) :
    (R.container.packet i p).IsHullRegion ((R.thetaHull i).region p) :=
  (R.hull.system i p).isHullRegion_hull (R.thetaPilot_hullAdmissible i p)

noncomputable def hullScale (i : Fin R.container.proc.length) (p : RationalPlace) :=
  (existsScale R i p).choose

theorem hullScale_isUnit (i : Fin R.container.proc.length) (p : RationalPlace)
    (c : R.container.Components i p) : IsUnit (hullScale R i p c) :=
  (existsScale R i p).choose_spec.1 c

noncomputable def componentRegion (i : Fin R.container.proc.length) (p : RationalPlace)
    (c : R.container.Components i p) : Set ((R.container.packet i p).Summand c) :=
  hullScale R i p c • (R.container.packet i p).integral c

/-- The product law for the pinned trunk requires every integral component to be nonempty. -/
theorem packetHullVolume (i : Fin R.container.proc.length) (p : RationalPlace)
    (hne : ∀ c, ((R.container.packet i p).integral c).Nonempty) :
    R.vol.packetVol i p ((R.thetaHull i).region p) =
      ∑ c, R.vol.packetWeight i p c * R.vol.componentVol i p c (componentRegion R i p c) := by
  rw [(existsScale R i p).choose_spec.2]
  apply R.vol.packetVol_product' i p (componentRegion R i p)
  intro c
  obtain ⟨x, hx⟩ := hne c
  exact ⟨_, Set.smul_mem_smul_set hx⟩

/-- Average local estimates with the same product weights and procession length as the actual RHS. -/
noncomputable def componentAverage
    (f : ∀ i p, R.container.Components i p → ℝ) : ℝ :=
  (∑ i, ∑ᶠ p, ∑ c, R.vol.packetWeight i p c * f i p c) / (R.container.proc.length : ℝ)

/-- One local estimate per component suffices for a lower bound on the concrete RHS. -/
theorem componentAverage_le_rhs (lower : ∀ i p, R.container.Components i p → ℝ)
    (hne : ∀ i p c, ((R.container.packet i p).integral c).Nonempty)
    (hsupp : ∀ i, (Function.support fun p => ∑ c, R.vol.packetWeight i p c * lower i p c).Finite)
    (hle : ∀ i p c, lower i p c ≤ R.vol.componentVol i p c (componentRegion R i p c)) :
    componentAverage R lower ≤ R.rhs := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  apply finsum_le_finsum' (hsupp i) (R.vol.finite_support_packetVol (R.thetaHull i))
  intro p
  dsimp only
  rw [packetHullVolume R i p (hne i p)]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hle i p c) (R.vol.packetWeight_pos i p c).le

/-- The upper estimate used in the IUT IV component calculation has the opposite direction. -/
theorem rhs_le_componentAverage (upper : ∀ i p, R.container.Components i p → ℝ)
    (hne : ∀ i p c, ((R.container.packet i p).integral c).Nonempty)
    (hsupp : ∀ i, (Function.support fun p => ∑ c, R.vol.packetWeight i p c * upper i p c).Finite)
    (hle : ∀ i p c, R.vol.componentVol i p c (componentRegion R i p c) ≤ upper i p c) :
    R.rhs ≤ componentAverage R upper := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  apply finsum_le_finsum' (R.vol.finite_support_packetVol (R.thetaHull i)) (hsupp i)
  intro p
  dsimp only
  rw [packetHullVolume R i p (hne i p)]
  exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hle i p c) (R.vol.packetWeight_pos i p c).le

end MochizukiABC
