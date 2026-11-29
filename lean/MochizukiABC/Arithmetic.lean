import MochizukiABC.Statement
import Iut.Abc.Classical
import Abc.Equivalent
import LeanFormal.IUT.ABCBridge.Arithmetic.LogarithmicBoundEquivalence

namespace MochizukiABC

theorem abc_iff_classical : ABC ↔ Iut.ClassicalABC := Iff.rfl

/-- Agreement with the strict bound in lean-abcbound, including its prime-product radical. -/
theorem abc_iff_strict : ABC ↔ Abc.ABCConjecture := by
  have rad (n : ℕ) : Abc.rad n = UniqueFactorizationMonoid.radical n :=
    Nat.radical_eq_prod_primeFactors.symm
  constructor
  · intro h ε hε
    obtain ⟨C, bound⟩ := h ε hε
    refine ⟨C + 1, fun a b c ha hb hab hs => ?_⟩
    have pos : 0 < (Abc.rad (a * b * c) : ℝ) ^ (1 + ε) :=
      Real.rpow_pos_of_pos (by exact_mod_cast Abc.rad_pos _) _
    have hbound := bound a b c ha hb hab hs
    rw [← rad (a * b * c)] at hbound
    exact hbound.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) pos)
  · intro h ε hε
    obtain ⟨C, bound⟩ := h ε hε
    exact ⟨C, fun a b c ha hb hab hs => by
      simpa only [rad] using (bound a b c ha hb hab hs).le⟩

theorem abc_iff_finite : ABC ↔ Abc.ABCConjectureFinite :=
  abc_iff_strict.trans Abc.abcConjecture_iff_finite

/-- Agreement with LeanFormal's additive log-height bound for primitive triples. -/
theorem abc_iff_log : ABC ↔ LeanFormal.IUT.ABCLogConjecture := by
  constructor
  · intro h ε hε
    apply (LeanFormal.IUT.abcLogBound_exists_iff_rpow_exists ε hε).2
    obtain ⟨C, bound⟩ := h ε hε
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), ?_⟩
    intro a b c ⟨ha, hb, hs, hab⟩
    exact (bound a b c ha hb hab hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro h ε hε
    obtain ⟨C, _, bound⟩ := (LeanFormal.IUT.abcLogBound_exists_iff_rpow_exists ε hε).1 (h ε hε)
    exact ⟨C, fun a b c ha hb hab hs => bound a b c ⟨ha, hb, hs, hab⟩⟩

end MochizukiABC
