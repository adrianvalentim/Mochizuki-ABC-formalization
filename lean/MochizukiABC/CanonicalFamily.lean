import MochizukiABC.PrimePowerFamily
import MochizukiABC.CanonicalInput
import MochizukiABC.HullApproximant
import Iut.LogLink.Thm311

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall Iut.LogLink

/-- A single holomorphic choice for the third indeterminacy realizes the
q-pilot volume after every allowed transport in the unit-induced Kummer model. -/
def SimultaneousInputVolume (D : InitialThetaData.{0}) : Prop :=
  ∃ S : Ind3 D, (∀ i v, (hullOf D S.1 i).region v = (S.1 i).region v) ∧
    ∀ (L : LogThetaLattice D) (K : LatticeKummer L) (a b : ℤ × ℤ)
      (choice : K.model.alg.Choice (K.model.alg.qBPS b) a),
      logVol D (K.model.transport a b (K.model.alg.out choice S)) = D.qPilot.lhs

/-- In the unit-induced model the sole numerical condition for simultaneous
exact recovery is the Gaussian cost bound for the log-shell container. -/
theorem simultaneousInputVolume_iff_ss (D : InitialThetaData.{0}) :
    SimultaneousInputVolume D ↔ SSIneq D := by
  constructor
  · rintro ⟨S,_,realizes⟩
    let L := LogThetaLattice.ofData D
    let K := LatticeKummer.trivial L
    let a : ℤ × ℤ := (0,0)
    obtain ⟨choice⟩ := K.model.alg.nonempty_choice a a
    have h := realizes L K a a choice
    rw [logVol_transport_out] at h
    change _ = -D.qPilot.absLogQ at h
    unfold SSIneq
    linarith only [h,logVol_le_vcI D S]
  · intro hcost
    let cost := (sFactor (nC D)-1) * D.qPilot.absLogQ
    obtain ⟨U,hU,hsub,hfixed,_,hvol⟩ :=
      (exists_hullApproximant_iff D (isAdelic_vcI D) cost).mpr hcost
    let S : Ind3 D := ⟨U,hU,hsub⟩
    refine ⟨S,hfixed,fun L K a b choice => ?_⟩
    rw [logVol_transport_out]
    change -(sFactor (nC D) * D.qPilot.absLogQ) + logVol D U = -D.qPilot.absLogQ
    rw [hvol]
    dsimp [cost]
    ring

/-- The Tate-to-conductor bound suffices for exact recovery after transport. -/
theorem simultaneousInputVolume_of_tateConductor (D : InitialThetaData.{0})
    (hq : D.qPilot.logQ ≤ 6 * D.logConductorDeg) : SimultaneousInputVolume D :=
  (simultaneousInputVolume_iff_ss D).mpr (by
    simpa [SSIneq] using gaussianCost_le_hull_of_tateConductor D (E := 0) le_rfl (by simpa using hq))

/-- On arbitrarily high rational points, every prime in a nonempty selection
window gives an exact comparison. The canonical q-pilot region
fails containment in every single-label image hull on the very same datum.
Each label admits a holomorphic witness of the required volume, and a single
choice for (Ind3) gives exact recovery after every model transport. -/
theorem unbounded_exact_comparison_without_canonical_containment (H : ℝ) :
    ∃ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 ∧ H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          Corollary312Variant (concreteVariantData D) ∧ ¬ InHullOfImage D (qRegion D) ∧
            SimultaneousInputVolume D ∧
            ∀ labels : ∀ i, InitialThetaData.Lab (nC D) i,
              ∃ U : Region D, IsAdelic D U ∧ (∀ i, U i ≤ hullOf D (thetaImage D labels) i) ∧
                (∀ i v, (hullOf D U i).region v = (U i).region v) ∧
                logVol D U = logVol D (qRegion D) := by
  obtain ⟨p,a,b,ha,hb,hprime,hp11,hdiv,_,hcop,hc,hpc,_,hx,hdeg,hH,_,_,hsel,hall⟩ :=
    unbounded_primePower_legendre_comparisons 552960 H
  let x := triplePoint a b ha hb
  refine ⟨x,hx,hdeg,hH,hsel,fun ℓ s => ?_⟩
  obtain ⟨hlarge,hℓp,A,hcomp⟩ := hall ℓ s
  let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
  have hm : p^8 ∣ a*b*(a+b) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv b) (a+b)
  obtain ⟨v,ht,hz⟩ := rationalThetaData_moderate_place tripodProviders ha hb hcop s.prime
    A.seven A.sl2 A.nondiv A.bad A.core ⟨p,hprime⟩ hlarge hm
  have hp8 : p ≤ p^8 := by simpa using Nat.pow_le_pow_right hprime.pos (by decide : 1 ≤ 8)
  have hq := rationalThetaData_tate_le_of_prime_sum tripodProviders ha hb hcop s.prime
    A.seven A.sl2 A.nondiv A.bad A.core hc (by omega) (by omega)
  refine ⟨A,hcomp,qRegion_not_inHullOfImage_of_moderate D ⟨p,hprime⟩ v ht hz,
    simultaneousInputVolume_of_tateConductor D hq,fun labels => ?_⟩
  obtain ⟨U,hU,hsub,hfix,_,hvol⟩ := (variant_iff_exactHullRecovery D labels).mp hcomp
  exact ⟨U,hU,hsub,hfix,hvol.trans (logVol_qRegion D).symm⟩

end MochizukiABC
