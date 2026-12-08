import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

namespace MochizukiABC

open Polynomial

/-- A monic polynomial with integral coefficients for a nonarchimedean
absolute value has the same absolute value as its leading monomial outside
the closed unit ball. -/
theorem abs_eval₂_monic {R F : Type*} [Semiring R] [Field F]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (f : R →+* F)
    {P : R[X]} (hP : P.Monic) (hc : ∀ i < P.natDegree, v (f (P.coeff i)) ≤ 1)
    {j : F} (hj : 1 < v j) : v (P.eval₂ f j) = v j ^ P.natDegree := by
  let term (i : ℕ) := f (P.coeff i) * j ^ i
  have hlead : v (term P.natDegree) = v j ^ P.natDegree := by
    simp [term, hP.coeff_natDegree]
  rw [Polynomial.eval₂_eq_sum_range, ← hlead]
  apply hv.apply_sum_eq_of_lt (fun a => (map_neg_eq_map v a).symm)
    (Finset.mem_range_succ_iff.mpr le_rfl)
  intro i hi hne
  have hlt := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hne
  change v (term i) < v (term P.natDegree)
  rw [hlead]
  calc
    v (term i) = v (f (P.coeff i)) * v j ^ i := by simp [term]
    _ ≤ v j ^ i := mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _) (hc i hlt)
    _ < v j ^ P.natDegree := pow_lt_pow_right₀ hj hlt

/-- Integer coefficients are integral for every nonarchimedean absolute value. -/
theorem abs_eval₂_int_monic {F : Type*} [Field F] (v : AbsoluteValue F ℝ)
    (hv : IsNonarchimedean v) {P : ℤ[X]} (hP : P.Monic) {j : F} (hj : 1 < v j) :
    v (P.eval₂ (Int.castRingHom F) j) = v j ^ P.natDegree :=
  abs_eval₂_monic v hv _ hP (fun _ _ => hv.apply_intCast_le_one) hj

/-- The norm formulation for an ultrametric normed field. -/
theorem norm_eval₂_int_monic {K : Type*} [NormedField K] [IsUltrametricDist K]
    {P : ℤ[X]} (hP : P.Monic) {j : K} (hj : 1 < ‖j‖) :
    ‖P.eval₂ (Int.castRingHom K) j‖ = ‖j‖ ^ P.natDegree :=
  abs_eval₂_int_monic (NormedField.toAbsoluteValue K) IsUltrametricDist.isNonarchimedean_norm hP hj

end MochizukiABC
