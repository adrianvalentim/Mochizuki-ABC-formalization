import MochizukiABC.BadShell
import MochizukiABC.QuadraticLegendre

/-! The selected-prime Tate-degree estimate using the conductor alone fails on
the quadratic Legendre family. -/

namespace MochizukiABC.QuadraticLegendre

open Iut Iut.Tripod NumberField
open scoped Real

theorem stable_j_value (P : CurveProviders) {x : Pt} {n : ℕ}
    (hx : legendreJ x.1 = (jValue n : Qbar)) :
    (P.curve x).E.j = (jValue n : (P.curve x).F) := by
  rw [curve_j_eq_legendreJ]
  change legendreJ (gen' x.1) = (jValue n : fieldOf' x.1)
  apply (algebraMap (fieldOf' x.1) Qbar).injective
  simpa [map_legendreJ] using hx

/-- On the stable curve, all multiplicative places lie over 3 or 5. -/
theorem stable_bad_support (P : CurveProviders) {x : Pt} {n : ℕ}
    (hx : legendreJ x.1 = (jValue n : Qbar)) (v : FinitePlace (P.curve x).F)
    (hv : v ∈ (P.localData x).bad) : (P.localData x).p v = 3 ∨ (P.localData x).p v = 5 := by
  change residueChar v = 3 ∨ residueChar v = 5
  by_contra! h
  have v₃ : v 3 = 1 := (Iut.FinitePlace.apply_eq_one_iff _ _).2
    ((valuation_natCast_eq_one_iff v Nat.prime_three).2 h.1)
  have v₅ : v 5 = 1 := (Iut.FinitePlace.apply_eq_one_iff _ _).2
    ((valuation_natCast_eq_one_iff v Nat.prime_five).2 h.2)
  let u : (P.curve x).F := parameter n
  have vu : v u = 1 := by simp [u, parameter, v₃,v₅]
  have vs : v (1-u) ≤ 1 := by simpa [sub_eq_add_neg,vu] using FinitePlace.add_le v 1 (-u)
  have v256 : v 256 ≤ 1 := IsNonarchimedean.apply_natCast_le_one
    (f := v) (n := 256) (fun a b => FinitePlace.add_le v a b)
  have vj : v (P.curve x).E.j ≤ 1 := by
    rw [stable_j_value P hx]
    simp only [jValue, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one,
      Rat.cast_ofNat, map_div₀, map_mul, map_pow]
    change v 256 * v (1-u) ^ 3 / v u ^ 2 ≤ 1
    rw [vu]; simp only [one_pow, div_one]
    exact mul_le_one₀ v256 (by positivity) (pow_le_one₀ (apply_nonneg _ _) vs)
  have hw := (P.arith x).badAll_finite.mem_toFinset.mp hv
  have hlog := posLog_j_eq_of_mem_badAll P x hw
  have hz : log⁺ (v (P.curve x).E.j) = 0 := by
    rwa [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _)]
  have hq : (0:ℝ) < (P.tate x).qOrder v hw := by exact_mod_cast (P.tate x).qOrder_pos v hw
  have hf : (0:ℝ) < inertDeg (P.curve x).F v := by exact_mod_cast inertDeg_pos' v
  have hl := Real.log_pos (show (1:ℝ) < residueChar v by exact_mod_cast (residueChar_prime v).one_lt)
  linarith only [hz, hlog, mul_pos (mul_pos hq hf) hl]

/-- For the degree-two compact and tolerance 1/2, arbitrarily high points
violate the selected-prime Tate/conductor estimate for every available selection. -/
theorem selectedTateConductor_fails (H : ℝ) :
    ∃ x ∈ compact.set ∩ ptLE 2, H < tripodProviders.h x ∧
      ¬ SelectedLegendreComparison (fun X => X.qPilot.logQ ≤ 6 * X.data.logConductorDeg
        + (1/2 : ℝ)*tripodProviders.h x) 2 x := by
  classical
  let P := tripodProviders
  obtain ⟨B, hB⟩ := (legendreHeight P compact).2
  obtain ⟨E, hE⟩ := selectedPrimeAdmissible_eventually compact 2
  let T := max (max H E) (12 * (Real.log 3 + Real.log 5))
  obtain ⟨n,x,_,_,hd,hK,hbig,hcond,hj,_⟩ := unbounded_height (T/6+B) 0
  have hmem : x ∈ compact.set ∩ ptLE 2 := ⟨hK,hd.le⟩
  have hbnd : htCan x ≤ 1/6 * P.h x + B := hB x hK
  have hT : T < P.h x := by linarith only [hbnd, hbig]
  have hH : H < P.h x := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hT
  have hE' : E < P.h x := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hT
  have hcost : 12 * (Real.log 3 + Real.log 5) < P.h x := (le_max_right _ _).trans_lt hT
  refine ⟨x, hmem, hH, ?_⟩
  rintro ⟨ℓ,s,hs⟩
  obtain ⟨h7,hsl,hP2',hP5',hcore⟩ := hE x hmem hE' ℓ s
  let L := P.localData x
  have away : ∀ v ∈ L.bad, L.p v ≠ 2 ∧ L.p v ≠ ℓ := by
    intro v hv
    have := stable_bad_support P hj v hv
    change L.p v = 3 ∨ L.p v = 5 at this
    omega
  have hother : L.heightOther 2 ℓ = P.h x := by
    change L.heightOther 2 ℓ = L.height
    unfold LocalHeightData.heightOther LocalHeightData.height
    rw [Finset.filter_true_of_mem away]
  let D := thetaDataOf P x s.prime h7 hsl hP2' hP5' hcore
  have hsel : D.qPilot.logQ ≤ 6 * D.logConductorDeg + 1/2 * P.h x := hs h7 hsl hP2' hP5' hcore
  have hq := (P.curve x).logQ_eq (P.arith x) (P.tate x) s.prime h7
    (P.modRep x ℓ s.prime) hsl hP2' hP5' hcore
  change D.qPilot.logQ = L.heightOther 2 ℓ at hq
  have hc : D.logConductorDeg ≤ logCond x := logCondGe P x ℓ s.prime h7
  linarith only [hsel, hq, hother, hc, hcond, hcost]

/-- Negation of the sufficient hypothesis of `abc_of_sublinear_selectedTateConductor`. -/
theorem not_sublinear_selectedTateConductor :
    ¬ (∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        SelectedLegendreComparison (fun X => X.qPilot.logQ ≤ 6 * X.data.logConductorDeg
          + t * tripodProviders.h x) d x) := by
  intro h
  obtain ⟨H,hh⟩ := h compact 2 (1/2) (by norm_num)
  obtain ⟨x,hx,hbig,hfail⟩ := selectedTateConductor_fails H
  exact hfail (hh x hx hbig)

end MochizukiABC.QuadraticLegendre
