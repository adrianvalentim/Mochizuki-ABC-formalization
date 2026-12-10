import Iut.Tripod.SL2Generation

/-! # Testing the large-image condition at a specified auxiliary prime

A good-prime Frobenius with root-free characteristic polynomial rules out
every invariant line. A transvection from a multiplicative place then gives
the required special linear subgroup. Passing to a normal subgroup of index
prime to the auxiliary prime preserves this conclusion.
-/

namespace MochizukiABC

open Matrix
open scoped MatrixGroups

variable {ℓ : ℕ} [Fact ℓ.Prime]
variable {Γ : Type*} [Group Γ] (ρ : Γ →* GL (Fin 2) (ZMod ℓ))

/-- A single root-free characteristic polynomial and one element of order
ℓ in the image suffice. The two witnesses may come from different places. -/
theorem sl2Image_of_rootFree_order (g t : Γ) (ht : orderOf (ρ t) = ℓ)
    (hg : ∀ c : ZMod ℓ, ¬ ((ρ g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpoly).IsRoot c)
    (A : SL(2, ZMod ℓ)) : A.toGL ∈ ρ.range := by
  obtain ⟨hne, hsq⟩ := Iut.SL2.transvection_of_orderOf _ ht
  apply Iut.SL2.toGL_mem_of_transvection ρ.range (show ρ t ∈ ρ.range from ⟨t, rfl⟩) hne hsq _ A
  intro v hv
  refine ⟨ρ g, ⟨g, rfl⟩, fun c he => hg c ?_⟩
  let M := (ρ g : Matrix (Fin 2) (Fin 2) (ZMod ℓ))
  rw [← Matrix.charpoly_toLin' M, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

/-- Restricting a representation to a normal subgroup of index prime to ℓ
retains every special linear matrix. The proof lifts the elementary
matrices one at a time. -/
theorem sl2Image_restrict_primeToIndex (H : Subgroup Γ) [H.Normal]
    (hindex : ¬ ℓ ∣ H.index) (hsl : ∀ A : SL(2, ZMod ℓ), A.toGL ∈ ρ.range)
    (A : SL(2, ZMod ℓ)) : A.toGL ∈ H.map ρ := by
  have hu : (H.index : ZMod ℓ) ≠ 0 := fun h => hindex ((ZMod.natCast_eq_zero_iff _ _).mp h)
  apply SL2.transvection_induction (fun B => B.toGL ∈ H.map ρ) _ _ A
  · intro i j hij c
    let b := c / (H.index : ZMod ℓ)
    obtain ⟨g, hg⟩ := hsl (SpecialLinearGroup.transvection hij b)
    refine ⟨g^H.index, H.pow_index_mem g, ?_⟩
    rw [map_pow, hg, ← map_pow, Iut.SL2.transvection_pow, nsmul_eq_mul]
    congr 2
    exact mul_div_cancel₀ c hu
  · intro B C hB hC
    rw [map_mul]
    exact (H.map ρ).mul_mem hB hC

/-- For a normal intermediate field in a Galois ambient extension, the
index appearing in the restriction theorem is the actual field degree. -/
theorem sl2Image_over_normal_field {k L : Type*} [Field k] [Field L] [Algebra k L]
    [IsGalois k L] (F : IntermediateField k L) [Normal k F]
    (ρ : (L ≃ₐ[k] L) →* GL (Fin 2) (ZMod ℓ))
    (hdeg : ¬ ℓ ∣ Module.finrank k F)
    (hsl : ∀ A : SL(2, ZMod ℓ), A.toGL ∈ ρ.range) (A : SL(2, ZMod ℓ)) :
    ∃ g : L ≃ₐ[k] L, (∀ z : F, g (z : L) = z) ∧ ρ g = A.toGL := by
  haveI : F.fixingSubgroup.Normal := by
    rw [← IntermediateField.restrictNormalHom_ker]
    infer_instance
  rw [IntermediateField.finrank_eq_fixingSubgroup_index] at hdeg
  obtain ⟨g, hfix, he⟩ := sl2Image_restrict_primeToIndex ρ F.fixingSubgroup hdeg hsl A
  exact ⟨g, fun z => hfix z, he⟩

end MochizukiABC
