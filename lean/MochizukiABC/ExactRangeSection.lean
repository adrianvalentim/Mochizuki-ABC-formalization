import MochizukiABC.ExactHeightRange
import MochizukiABC.PilotSection

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall Iut.Frobenioid

/-- Permuting the designated label preserves every rational packet volume.
Consequently the pulled-back divisors agree at every place of the torsion field. -/
theorem packetDivisor_hull_thetaImage_eq (D : InitialThetaData.{0})
    (l k : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) :
    packetDivisor D (hullOf D (thetaImage D l)) = packetDivisor D (hullOf D (thetaImage D k)) := by
  classical
  let S (i : Fin (nC D)) : Set (InitialThetaData.Lab (nC D) i) := {k i}
  let τ (i : Fin (nC D)) := Equiv.swap (k i) (l i)
  have heq : (fun i => τ i '' S i) = fun i => {l i} := by
    funext i
    simp [S,τ]
  have same (i : Fin (nC D)) : capsulePacketVolumes D (hullOf D (thetaImage D l)) i =
      capsulePacketVolumes D (hullOf D (thetaImage D k)) i := by
    ext v
    have hv := D.packetVol_hull_thetaPilotOn_perm (nC D) S (fun _ => Set.singleton_nonempty _)
      τ (fun _ => (Set.singleton_nonempty _).image _) i v
    have congrRegion {T T' : ∀ i : Fin (nC D), Set (InitialThetaData.Lab (nC D) i)}
        (h : T = T') (hT : ∀ j, (T j).Nonempty) (hT' : ∀ j, (T' j).Nonempty) :
        D.thetaPilotOn (nC D) T hT = D.thetaPilotOn (nC D) T' hT' := by
      subst T'
      rfl
    rw [congrRegion heq _ (fun _ => Set.singleton_nonempty _)] at hv
    exact hv
  unfold packetDivisor
  simp_rw [same]

theorem pilotComparisonDivisor_eq_of_labels (D : InitialThetaData.{0})
    (l k : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) :
    pilotComparisonDivisor D l = pilotComparisonDivisor D k := by
  unfold pilotComparisonDivisor packetDivisorObj
  rw [packetDivisor_hull_thetaImage_eq D l k]

/-- The same actual global field element supplies the strict archimedean
inequalities for every choice of the designated labels at each large power. -/
theorem common_sections_of_pilotSurplus (D : InitialThetaData.{0}) (h : D.qPilot.lhs < D.rhsData.rhs) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : D.Ktˣ, ∀ l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i,
      let Z := n • pilotComparisonDivisor D l + classicalPrincipal D.Kt (Additive.ofMul a)
      Z ∈ effCone D.Kt ∧ ∀ v, 0 < Z.2 v := by
  let k := InitialThetaData.distinguished (nC D)
  obtain ⟨N,hN⟩ := strict_pilot_sections_of_surplus D k h
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨a,ha⟩ := hN n hn
  refine ⟨a, fun l => ?_⟩
  rw [pilotComparisonDivisor_eq_of_labels D l k]
  exact ha

/-- Every selected prime in the exact height range admits simultaneous classical
global sections on all sufficiently large tensor powers, with strict positivity
at every archimedean place. The tensor-power threshold may depend on the datum. -/
theorem common_sections_of_height_excess_le (K : CompactlyBounded) (d : ℕ) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ),
      htCan x ≤ logDiff x + logCond x + tripodProviders.h x / (6*ℓ) →
      ∃ a : AdmissibleLegendrePrime x s.prime,
        let D := thetaDataOf tripodProviders x s.prime a.seven a.sl2 a.nondiv a.bad a.core
        ∃ N : ℕ, ∀ n ≥ N, ∃ z : D.Ktˣ, ∀ l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i,
          let Z := n • pilotComparisonDivisor D l + classicalPrincipal D.Kt (Additive.ofMul z)
          Z ∈ effCone D.Kt ∧ ∀ v, 0 < Z.2 v := by
  obtain ⟨H,hH⟩ := pilotSurplus_of_height_excess_le K d
  refine ⟨H,fun x hx hh ℓ s he => ?_⟩
  obtain ⟨a,_,hs⟩ := hH x hx hh ℓ s he
  let D := thetaDataOf tripodProviders x s.prime a.seven a.sl2 a.nondiv a.bad a.core
  refine ⟨a,common_sections_of_pilotSurplus D ?_⟩
  have hg := WallEquiv.gap_nonneg D
  rw [gap_eq_processionOrbitGain] at hg
  change D.qPilot.lhs + archimedeanShellVolume ℓ + processionOrbitGain D ≤ D.rhsData.rhs at hs
  linarith only [hs, archimedeanShellVolume_pos ℓ, hg]

end MochizukiABC
