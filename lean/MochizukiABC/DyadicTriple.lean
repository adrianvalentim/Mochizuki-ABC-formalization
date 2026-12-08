import MochizukiABC.RationalLegendre

/-! Dyadic cusp distances on the rational Legendre point of a triple with
odd numerator and exactly one factor of two in its complementary numerator. -/

namespace MochizukiABC

open Iut Iut.Tripod NumberField

theorem triplePoint_dyadic_logs {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haOdd : Odd a) (hm : Odd m) (hbm : b = 2*m)
    (v : FinitePlace (fieldOf (triplePoint a b ha hb).1)) (hv : residueChar v = 2) :
    Real.log (v (gen (triplePoint a b ha hb).1)) = 0 ∧
      Real.log (v (gen (triplePoint a b ha hb).1 - 1)) = -Real.log 2 := by
  classical
  let x := triplePoint a b ha hb
  let K := fieldOf x.1
  have vodd {k : ℕ} (hk : Odd k) : v (k : K) = 1 := by
    have hn : ¬ ((residueChar v : ℕ) : ℤ) ∣ (k : ℤ) := by
      rw [hv]; exact_mod_cast hk.not_two_dvd_nat
    exact_mod_cast finitePlace_intCast_eq_one v hn
  have va := vodd haOdd
  have vm := vodd hm
  have vc := vodd (show Odd (a+b) by rw [hbm]; exact haOdd.add_even (even_two_mul _))
  have hd : Module.finrank ℚ K = 1 := finrank_fieldOf_ratPt _ _
  have hdeg : localDeg K v = 1 := by
    have h := sum_localDeg_filter_le ({v} : Finset (FinitePlace K)) 2
    have hle : localDeg K v ≤ 1 := by simpa [Finset.filter_singleton, hv, hd] using h
    exact hle.antisymm (LocalConstruct.localDeg_pos v)
  have vtwo : Real.log (v (2 : K)) = -Real.log 2 := by
    have h := LocalConstruct.ordp_residueChar v
    rw [ordp, hdeg, hv] at h
    simp only [Nat.cast_ofNat, Nat.cast_one, one_mul] at h
    have hnorm : ‖(2 : completionAt K v)‖ = v (2 : K) := by
      rw [← FinitePlace.norm_embedding_eq, map_ofNat]
    rw [hnorm, div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne', one_mul] at h
    linarith
  have hgen : gen x.1 = (a : K) / ((a+b : ℕ) : K) := by
    rw [show gen x.1 = algebraMap ℚ K ((a : ℚ)/(a+b)) from gen_ratPt _ _]
    simp
  have hsub : gen x.1 - 1 = -((b : K) / ((a+b : ℕ) : K)) := by
    have hc : ((a+b : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hgen, div_sub_one hc, ← neg_div]
    congr 1
    push_cast
    ring
  have vb : v (b : K) = v (2 : K) := by
    have hcast : (b : K) = 2*(m : K) := by exact_mod_cast hbm
    rw [hcast, map_mul, vm, mul_one]
  change Real.log (v (gen x.1)) = 0 ∧ Real.log (v (gen x.1-1)) = -Real.log 2
  rw [hsub, hgen, map_neg_eq_map, map_div₀, map_div₀, va, vc, vb, div_one, div_one, Real.log_one]
  exact ⟨rfl, vtwo⟩

theorem triplePoint_dyadic_bound {a b m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (haOdd : Odd a) (hm : Odd m) (hbm : b = 2*m)
    (v : FinitePlace (fieldOf (triplePoint a b ha hb).1)) (hv : residueChar v = 2) :
    |Real.log (v (gen (triplePoint a b ha hb).1))| ≤ Real.log 5 ∧
      |Real.log (v (gen (triplePoint a b ha hb).1 - 1))| ≤ Real.log 5 := by
  obtain ⟨h₁,h₂⟩ := triplePoint_dyadic_logs ha hb haOdd hm hbm v hv
  rw [h₁,h₂,abs_zero,abs_neg,abs_of_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  exact ⟨Real.log_nonneg (by norm_num), Real.log_le_log (by norm_num) (by norm_num)⟩

end MochizukiABC
