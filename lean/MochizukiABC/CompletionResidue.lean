import MochizukiABC.ResidueUnits
import ABC3.Found.GaloisRep.ResidueFieldFinite

namespace MochizukiABC

open Iut NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

/-- Reduction identifies the residue field of the global prime with that of its
completion. The surjectivity uses integral approximation in the completion. -/
noncomputable def completionResidueEquiv (w : FinitePlace K) :
    (𝓞 K ⧸ w.maximalIdeal.asIdeal) ≃+* Valued.ResidueField (completionAt K w) := by
  let v := w.maximalIdeal
  let R := v.adicCompletionIntegers K
  let ρ := (IsLocalRing.residue R).comp (algebraMap (𝓞 K) R)
  have hker (a : 𝓞 K) (ha : a ∈ v.asIdeal) : ρ a = 0 := by
    change IsLocalRing.residue R _ = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    apply ABC3.Found.GaloisRep.mem_max_of_valued_lt_one
    change Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K a)) < 1
    rw [ABC3.Found.GaloisRep.valued_algebraMap_eq, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_lt_one_iff_dvd]
    exact Ideal.dvd_span_singleton.mpr ha
  let φ := Ideal.Quotient.lift v.asIdeal ρ hker
  letI := Ideal.Quotient.field v.asIdeal
  apply RingEquiv.ofBijective φ
  refine ⟨φ.injective, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, ha⟩ := ABC3.Found.GaloisRep.exists_integer_residue_eq K v x
  exact ⟨Ideal.Quotient.mk v.asIdeal a, ha⟩

/-- The cardinality of the residue field of the completed number field is p^f. -/
theorem card_completionResidue (w : FinitePlace K) :
    Nat.card (Valued.ResidueField (completionAt K w)) = residueChar w ^ inertDeg K w := by
  rw [← Nat.card_congr (completionResidueEquiv w).toEquiv]
  exact absNorm_eq_pow_residueChar w

/-- The residue characteristic at the finite place also annihilates its completed
residue field. -/
theorem charP_completionResidue (w : FinitePlace K) :
    CharP (Valued.ResidueField (completionAt K w)) (residueChar w) := by
  haveI : CharP (𝓞 K ⧸ w.maximalIdeal.asIdeal) (residueChar w) := ringChar.charP _
  exact charP_of_injective_ringHom (f := (completionResidueEquiv w).toRingHom) (completionResidueEquiv w).injective _

/-- The residue field of the completion is finite. -/
theorem finite_completionResidue (w : FinitePlace K) :
    Finite (Valued.ResidueField (completionAt K w)) :=
  Finite.of_equiv _ (completionResidueEquiv w).toEquiv

end MochizukiABC
