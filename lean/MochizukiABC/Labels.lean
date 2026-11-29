import IUT1.SymmetryCore
import IutLean.Combinatorics.Fl
import Iut.HodgeTheater.Labels

namespace MochizukiABC

/-- The cyclic sign subgroup and the two-sign subgroup agree on units. -/
theorem signSubgroup_eq (ℓ : ℕ) : IUT1.SignSubgroup ℓ = Iut.HodgeTheater.pmSub ℓ := by
  apply le_antisymm
  · exact Subgroup.zpowers_le.mpr (Or.inr rfl)
  · intro u hu
    rcases (Iut.HodgeTheater.mem_pmSub.mp hu) with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _

/-- The two implementations of the multiplicative labels of IUT I agree as groups. -/
def labelEquiv (ℓ : ℕ) [Iut.HodgeTheater.OddPrime ℓ] : IUT1.MultiplicativeLabelGroup ℓ ≃* Iut.HodgeTheater.FlStar ℓ :=
  QuotientGroup.quotientMulEquivOfEq (signSubgroup_eq ℓ)

/-- The prototype labels use the same cyclic subgroup as the finite symmetry library. -/
def prototypeLabelEquiv (ℓ : ℕ) [Iut.HodgeTheater.OddPrime ℓ] :
    IUT.LabCusp ℓ ≃* Iut.HodgeTheater.FlStar ℓ := labelEquiv ℓ

end MochizukiABC
