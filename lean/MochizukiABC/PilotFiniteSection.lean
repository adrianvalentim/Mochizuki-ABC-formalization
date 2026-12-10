import MochizukiABC.PilotSection
import MochizukiABC.HullRationality

namespace MochizukiABC

open Iut Iut.Frobenioid Iut.Arakelov Iut.Wall NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- A common positive power of an integral finite divisor is the finite divisor
of one field element, by finiteness of the ideal class group. -/
theorem principal_multiple_of_finite_divisor (F : FinitePlace K →₀ ℤ) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Additive Kˣ, (divZ K a).1 = n • F := by
  classical
  induction F using Finsupp.induction_linear with
  | zero => exact ⟨1,one_pos,0,by simp⟩
  | add f g hf hg =>
    obtain ⟨m,hm,a,ha⟩ := hf
    obtain ⟨n,hn,b,hb⟩ := hg
    refine ⟨m*n,mul_pos hm hn,n • a + m • b,?_⟩
    rw [map_add,map_nsmul,map_nsmul,Prod.fst_add,Prod.smul_fst,Prod.smul_fst,ha,hb,
      smul_add,← mul_smul,← mul_smul,Nat.mul_comm n m]
  | single w t =>
    obtain ⟨x,n,hn,hx⟩ := exists_divOf_fst w
    let a := Additive.ofMul (Units.mk0 x.1 x.2)
    have hs : (divZ K a).1 = Finsupp.single w (n:ℤ) := by
      ext v
      have h := DFunLike.congr_fun hx v
      have he : castDiv K (divZ K a) = divOf K x := castDiv_divZ (Units.mk0 x.1 x.2)
      rw [← he,castDiv_fst] at h
      by_cases h' : v = w
      · subst v
        simp only [Finsupp.single_eq_same] at h ⊢
        exact_mod_cast h
      · simpa [Finsupp.single_eq_of_ne h',a] using h
    refine ⟨n,hn,t • a,?_⟩
    rw [map_zsmul,Prod.smul_fst,hs,Finsupp.smul_single,Finsupp.smul_single,
      zsmul_eq_mul,nsmul_eq_mul,mul_comm]
    simp

private theorem degree_classicalPrincipal_eq_zero (a : Additive Kˣ) :
    degArith K (classicalPrincipal K a) = 0 := by
  change degArith K (castDiv K (divZ K (Additive.ofMul a.toMul))) = 0
  rw [castDiv_divZ]
  exact degArith_ratFun (divOf_mem _)

variable (D : InitialThetaData.{0}) (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i)

/-- For a divisor with rational finite coefficients, one global scalar cancels
its entire finite part after a positive tensor power. -/
theorem exists_scalar_cancelling_finite (X : ArithDiv K)
    (hrat : ∀ w : FinitePlace K, ∃ r : ℚ, X.1 w = (r : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Kˣ,
      (n • X + classicalPrincipal K (Additive.ofMul a)).1 = 0 := by
  obtain ⟨m,hm,Z,hZ⟩ := exists_integral_multiple_of_rational_finite X hrat
  obtain ⟨n,hn,a,ha⟩ := principal_multiple_of_finite_divisor Z.1
  have heq : (classicalPrincipal K a).1 = (n • (castDiv K Z)).1 := by
    ext w
    have h := DFunLike.congr_fun ha w
    change ((divZ K a).1 w : ℝ) = _
    rw [h]
    simp [castDiv, nsmul_eq_mul]
  refine ⟨n*m,mul_pos hn hm,(-a).toMul,?_⟩
  change ((n*m) • X + classicalPrincipal K (-a)).1 = 0
  rw [map_neg,Prod.fst_add,Prod.fst_neg,heq,hZ,← mul_smul,add_neg_cancel]

/-- On every initial datum, all finite coefficients of the comparison can be canceled
exactly and simultaneously by a single global element after a positive power. -/
theorem exists_pilot_section_finite_eq_zero :
    ∃ n : ℕ, 0 < n ∧ ∃ a : D.Ktˣ,
      (n • pilotComparisonDivisor D l + classicalPrincipal D.Kt (Additive.ofMul a)).1 = 0 := by
  let X := pilotComparisonDivisor D l
  have hrat w : ∃ r : ℚ, X.1 w = (r:ℝ) := by
    obtain ⟨r,hr⟩ := packetDivisor_hull_thetaImage_rat D l w
    refine ⟨((qPilotBundle D).ord w:ℚ)-r,?_⟩
    change ((qPilotBundle D).ord w : ℝ) - (packetDivisor D _).1 w = _
    rw [hr]
    push_cast
    rfl
  exact exists_scalar_cancelling_finite X hrat

open NumberField.Units.dirichletUnitTheorem in
/-- A field-dependent bound for reducing the entire archimedean degree-zero
hyperplane modulo global units. The omitted logarithmic coordinate follows
from the product formula. -/
theorem exists_uniform_unit_balance (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : InfinitePlace K → ℝ, (∑ v, (v.mult:ℝ)*y v) = 0 →
      ∃ a : Additive Kˣ, (classicalPrincipal K a).1 = 0 ∧
        ∀ v, |y v + (classicalPrincipal K a).2 v| ≤ C := by
  classical
  let b := (Units.basisUnitLattice K).ofZLatticeBasis ℝ
  let B := ∑ i, ‖b i‖
  let W := {w : InfinitePlace K // w ≠ w₀}
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(Fintype.card W + 1:ℝ)*B, by positivity,fun y hy => ?_⟩
  let γ : logSpace K := fun w => (w.val.mult:ℝ) * y w.val
  let z := ZSpan.floor b γ
  have hz : (z : logSpace K) ∈ Units.unitLattice K := by
    rw [← (Units.basisUnitLattice K).ofZLatticeBasis_span ℝ]
    exact z.property
  obtain ⟨u,_,hu⟩ := hz
  change Units.logEmbedding K u = (z : logSpace K) at hu
  let a := Additive.ofMul (Units.mk0 (u.toMul : K) (by simp))
  have ha : classicalPrincipal K a = divOf K ⟨(u.toMul:K),by simp⟩ := castDiv_divZ _
  have ha₀ : (classicalPrincipal K a).1 = 0 := ha ▸ divOf_unit_fst u.toMul
  let Y (w : InfinitePlace K) := y w + (classicalPrincipal K a).2 w
  have hδ : ‖γ - Units.logEmbedding K u‖ ≤ B := by
    rw [hu]
    exact ZSpan.norm_fract_le b γ
  have hsmall (w : W) : |(w.val.mult:ℝ)*Y w.val| ≤ B := by
    have h := (pi_norm_le_iff_of_nonneg hB).mp hδ w
    rw [Real.norm_eq_abs] at h
    change |(w.val.mult:ℝ)*y w.val - ((w.val.mult:ℝ)*Real.log (w.val (u.toMul:K)))| ≤ B at h
    dsimp only [Y]
    rw [ha,divOf_unit_snd u.toMul,mul_add,mul_neg,← sub_eq_add_neg]
    exact h
  have hsum : ∑ w : InfinitePlace K, (w.mult:ℝ)*Y w = 0 := by
    have hh := degree_classicalPrincipal_eq_zero a
    rw [degArith_apply,ha₀,Finsupp.sum_zero_index,zero_add] at hh
    simp only [Y,mul_add,Finset.sum_add_distrib,hy,hh,add_zero]
  refine ⟨a,ha₀,fun v => ?_⟩
  change |Y v| ≤ _
  have hbound : |Y v| ≤ |(v.mult:ℝ)*Y v| := by
    simp only [abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast v.mult_pos)
  apply hbound.trans
  by_cases hv : v = w₀
  · subst v
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at hsum
    have heq := eq_neg_of_add_eq_zero_left hsum
    rw [heq,abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset W)) (fun w _ => hsmall w)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    linarith only [h,hB]
  · exact (hsmall ⟨v,hv⟩).trans (le_mul_of_one_le_left hB (by linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card W)]))

/-- Exact finite cancellation can be retained on arbitrarily large powers
while global units balance the archimedean coefficients to within a bounded
distance of the normalized degree on that power. -/
theorem balanced_sections_of_finite_correction (Z : ArithDiv K) (d : ℝ)
    (hd : degArith K Z = d * Module.finrank ℚ K)
    (hfin₀ : ∃ n : ℕ, 0 < n ∧ ∃ a : Kˣ,
      (n • Z + classicalPrincipal K (Additive.ofMul a)).1 = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ a : Kˣ,
      let R := (k*n) • Z + classicalPrincipal K (Additive.ofMul a)
      R.1 = 0 ∧ ∀ v, |R.2 v - (k*n:ℕ) * d| ≤ C := by
  obtain ⟨n,hn,b,hb⟩ := hfin₀
  obtain ⟨C,hC,hunit⟩ := exists_uniform_unit_balance K
  refine ⟨n,hn,C,hC,fun k => ?_⟩
  let a₀ : Additive Kˣ := k • Additive.ofMul b
  let R := (k*n) • Z + classicalPrincipal K a₀
  have hsplit : R = k • (n • Z + classicalPrincipal K (Additive.ofMul b)) := by
    dsimp only [R,a₀]
    rw [smul_add,map_nsmul,mul_smul]
  have hfin : R.1 = 0 := by rw [hsplit,Prod.smul_fst,hb,smul_zero]
  let μ : ℝ := ((k*n:ℕ):ℝ) * d
  have hdeg : degArith K R = μ * Module.finrank ℚ K := by
    rw [show R = (k*n) • Z + classicalPrincipal K a₀ from rfl,map_add,map_nsmul,
      nsmul_eq_mul,degree_classicalPrincipal_eq_zero,add_zero]
    dsimp only [μ]
    rw [hd]
    ring
  let Y (v : InfinitePlace K) := R.2 v - μ
  have hsum : ∑ v : InfinitePlace K, (v.mult:ℝ)*Y v = 0 := by
    rw [degArith_apply,hfin,Finsupp.sum_zero_index,zero_add] at hdeg
    simp only [Y,mul_sub,Finset.sum_sub_distrib,hdeg,← Finset.sum_mul,← Nat.cast_sum,
      InfinitePlace.sum_mult_eq]
    ring
  obtain ⟨u,hu,hu'⟩ := hunit Y hsum
  refine ⟨(a₀+u).toMul,?_⟩
  change ((k*n) • Z + classicalPrincipal K (a₀+u)).1 = 0 ∧
    ∀ v, |((k*n) • Z + classicalPrincipal K (a₀+u)).2 v - (k*n:ℕ) * d| ≤ C
  rw [map_add,← add_assoc]
  change (R + classicalPrincipal K u).1 = 0 ∧ _
  refine ⟨by rw [Prod.fst_add,hfin,hu,add_zero],fun v => ?_⟩
  have heq : (R + classicalPrincipal K u).2 v - (k*n:ℕ)*d =
      Y v + (classicalPrincipal K u).2 v := by
    change R.2 v + _ - _ = (R.2 v - μ) + _
    dsimp only [μ]
    ring
  exact heq ▸ hu' v

/-- On every multiple of one positive exponent, finite cancellation can be exact
while every archimedean coordinate differs from that power times the normalized
comparison degree by a bounded amount. Both the field element and its finite
constraints are genuine. The error bound is independent of the multiple. -/
theorem pilot_sections_exact_finite_bounded_arch :
    ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ a : D.Ktˣ,
      let R := (k*n) • pilotComparisonDivisor D l + classicalPrincipal D.Kt (Additive.ofMul a)
      R.1 = 0 ∧ ∀ v, |R.2 v + (k*n:ℕ) * pilotDeficit D| ≤ C := by
  simpa only [mul_neg, sub_neg_eq_add] using
    balanced_sections_of_finite_correction _ _ (degree_pilotComparisonDivisor D l)
      (exists_pilot_section_finite_eq_zero D l)

/-- Equivalently, the designated-label comparison asks for field elements with
complete finite cancellation and arbitrarily small archimedean loss per power. -/
theorem variant_iff_sections_exact_finite :
    Corollary312Variant (concreteVariantData D) ↔
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ a : D.Ktˣ,
        let R := n • pilotComparisonDivisor D l + classicalPrincipal D.Kt (Additive.ofMul a)
        R.1 = 0 ∧ ∀ v, -(n*ε) < R.2 v := by
  constructor
  · intro h ε hε
    have hd : pilotDeficit D ≤ 0 := by rw [pilotDeficit_eq]; exact sub_nonpos.mpr h
    obtain ⟨n,hn,C,hC,hk⟩ := pilot_sections_exact_finite_bounded_arch D l
    obtain ⟨k,hkε⟩ := exists_nat_gt (C/ε)
    have hkpos : 0 < k := by exact_mod_cast ((div_nonneg hC hε.le).trans_lt hkε)
    have hscale : C < (k*n:ℕ)*ε := by
      apply ((div_lt_iff₀ hε).mp hkε).trans_le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_right k hn) hε.le
    obtain ⟨a,hf,ha⟩ := hk k
    refine ⟨k*n,mul_pos hkpos hn,a,hf,fun v => ?_⟩
    have H := (abs_le.mp (ha v)).1
    linarith only [H,hscale,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (k*n)) hd]
  · intro h
    apply (variant_iff_pilot_sections D l).2
    intro ε hε
    obtain ⟨n,hn,a,hf,ha⟩ := h ε hε
    refine ⟨n,hn,a,?_⟩
    let R := n • pilotComparisonDivisor D l + classicalPrincipal D.Kt (Additive.ofMul a)
    have heq : n • (pilotComparisonDivisor D l + ε • rationalPlaceDivisor D.Kt .infinite) +
        classicalPrincipal D.Kt (Additive.ofMul a) =
        R + n • (ε • rationalPlaceDivisor D.Kt .infinite) := by dsimp only [R]; rw [smul_add]; abel
    rw [heq,mem_effCone]
    refine ⟨fun w => ?_,fun v => ?_⟩
    · change 0 ≤ (R.1 + n • (ε • (0 : FinitePlace D.Kt →₀ ℝ))) w
      change R.1 = 0 at hf
      simp [hf]
    · change 0 ≤ R.2 v + n • (ε * 1)
      rw [mul_one,nsmul_eq_mul]
      have hv : -(n*ε) < R.2 v := ha v
      linarith only [hv]

end MochizukiABC
