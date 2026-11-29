import MochizukiABC.Statement
import IUT.Applications.ABCSpecialization

namespace MochizukiABC

theorem abc_iff_challenge : ABC ↔ Challenge.ABC := by
  constructor
  · intro h ε hε
    obtain ⟨C, bound⟩ := h ε hε
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro a b c ha hb _ hab hs
    rw [IUT.ABC.rad_eq_radical]
    exact (bound a b c ha hb hab hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro h ε hε
    obtain ⟨C, _, bound⟩ := h ε hε
    refine ⟨C, fun a b c ha hb hab hs => ?_⟩
    simpa only [IUT.ABC.rad_eq_radical] using bound a b c ha hb (by omega) hab hs

/-- The rational height bound on the three-punctured line is equivalent to the shared target. -/
theorem abc_iff_rationalVojta : ABC ↔ IUT.ABCSpecialization.VojtaLineMinusThreePointsRational :=
  abc_iff_challenge.trans IUT.ABCSpecialization.vojta_iff_ABC.symm

end MochizukiABC
