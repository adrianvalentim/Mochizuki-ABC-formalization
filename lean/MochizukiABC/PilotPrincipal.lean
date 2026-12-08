import Iut.Frobenioid.Wall
import MochizukiABC.MonicEvaluation
import MochizukiABC.RationalMonic
import MochizukiABC.PilotSection

namespace MochizukiABC

open Iut Iut.Arakelov Iut.Frobenioid NumberField
open scoped Classical

noncomputable section

variable (D : InitialThetaData.{0})

/-- The modular invariant as a global element of the torsion field. -/
abbrev jValue : D.Kt := algebraMap D.F D.Kt D.E.j

/-- The local norm of the global modular invariant cancels that of the
prescribed q-pilot to its actual integral power at every bad place. -/
theorem qroot_j_at_bad (v : FinitePlace D.Kt) (hv : IsBadK D v) :
    1 < ‖FinitePlace.embedding v.maximalIdeal (jValue D)‖ ∧
      ‖D.qroot v‖^(2*D.ℓ) * ‖FinitePlace.embedding v.maximalIdeal (jValue D)‖ = 1 := by
  obtain ⟨u,hu,hvu⟩ := exists_liesOver_of_isBadPlace D.E D.prime.torsionField hv
  have hj := ordp_embedCompletion hvu (FinitePlace.embedding u.maximalIdeal D.E.j)
  rw [embedCompletion_embedding] at hj
  have hq := D.ordp_tateParam_q u hu
  rw [ordp_tateParameter _ (isUniformizer_unifAt u), ← D.qOrder_eq_orderNat] at hq
  have hcoeff : 0 < (D.qOrder u hu : ℝ) / ramIdx D.F u := by
    exact div_pos (by exact_mod_cast D.qOrder_pos u hu) (by exact_mod_cast ramIdx_pos' u)
  have hjneg : ordp D.Kt v (FinitePlace.embedding v.maximalIdeal (jValue D)) < 0 := by
    rw [show ordp D.Kt v (FinitePlace.embedding v.maximalIdeal (jValue D)) = _ from hj]
    linarith only [hcoeff,hq]
  have hr := D.ordp_qroot v u hvu hu
  have he : (ramIdx D.F u : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' u).ne'
  have hl : (D.ℓ : ℝ) ≠ 0 := D.ℓ_pos.ne'
  have hcancel : (2*D.ℓ : ℝ)*ordp D.Kt v (D.qroot v) +
      ordp D.Kt v (FinitePlace.embedding v.maximalIdeal (jValue D)) = 0 := by
    rw [hr,show ordp D.Kt v (FinitePlace.embedding v.maximalIdeal (jValue D)) = _ from hj,← neg_eq_iff_eq_neg.mpr hq]
    field_simp
    ring
  have hden : 0 < (localDeg D.Kt v : ℝ)*Real.log (residueChar v) :=
    mul_pos (by exact_mod_cast (Nat.mul_pos (ramIdx_pos' v) (inertDeg_pos' v))) (Real.log_pos (by exact_mod_cast (residueChar_prime v).one_lt))
  unfold ordp at hjneg hcancel
  have hjlog : -Real.log ‖FinitePlace.embedding v.maximalIdeal (jValue D)‖ < 0 :=
    neg_of_div_neg_left hjneg hden.le
  have hj1 := Real.one_lt_exp_iff.mpr (neg_neg_iff_pos.mp hjlog)
  have hjpos : 0 < ‖FinitePlace.embedding v.maximalIdeal (jValue D)‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg _)
    rw [hz,Real.log_zero] at hjlog
    linarith
  rw [Real.exp_log hjpos] at hj1
  refine ⟨hj1,?_⟩
  have hleft := norm_pos_iff.mpr (D.qroot_ne_zero v)
  rw [← Real.exp_log (mul_pos (pow_pos hleft (2*D.ℓ)) hjpos),Real.log_mul (pow_pos hleft _).ne' hjpos.ne',
    Real.log_pow, Real.exp_eq_one_iff]
  push_cast
  field_simp [hden.ne'] at hcancel
  linarith only [(div_eq_zero_iff.mp hcancel).resolve_right hden.ne']

/-- A single element of the global torsion field for all the bad places. -/
def pilotPolynomialValue (P : Polynomial ℤ) : D.Kt :=
  P.eval₂ (Int.castRingHom D.Kt) (jValue D)

private theorem embedding_pilotPolynomialValue (P : Polynomial ℤ) (v : FinitePlace D.Kt) :
    FinitePlace.embedding v.maximalIdeal (pilotPolynomialValue D P) =
      P.eval₂ (Int.castRingHom _) (FinitePlace.embedding v.maximalIdeal (jValue D)) := by
  rw [pilotPolynomialValue,Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem pilotPolynomialValue_ne_zero {P : Polynomial ℤ} (hP : P.Monic) :
    pilotPolynomialValue D P ≠ 0 := by
  obtain ⟨w,hw⟩ := D.global.bad_nonempty
  let v := D.V.sectFin w
  have hv : IsBadK D v := ⟨w,hw,D.V.sectFin_liesOver w⟩
  have hj := (qroot_j_at_bad D v hv).1
  have hn := norm_eval₂_int_monic hP hj
  rw [← embedding_pilotPolynomialValue] at hn
  intro h
  rw [h,map_zero,norm_zero] at hn
  exact (pow_pos (zero_lt_one.trans hj) P.natDegree).ne' hn.symm

/-- Change the global section of a tensor power of the prescribed q-pilot by
the principal divisor of a monic polynomial in the modular invariant. -/
def translatedPilotBundle (P : Polynomial ℤ) (hP : P.Monic) : ArithLineBundle D.Kt :=
  ((qPilotBundle D).pow (2*D.ℓ*P.natDegree)).mul
    (ArithLineBundle.principal (pilotPolynomialValue D P) (pilotPolynomialValue_ne_zero D hP))

/-- The polynomial is an ordinary global change of section of the original
Arakelov line bundle, before passing to the realified Picard group. -/
theorem translatedPilotBundle_rel {P : Polynomial ℤ} (hP : P.Monic) :
    ArithLineBundle.Rel ((qPilotBundle D).pow (2*D.ℓ*P.natDegree)) (translatedPilotBundle D P hP) :=
  (ArithLineBundle.rel_iff_mul_principal _ _).mpr
    ⟨pilotPolynomialValue D P, pilotPolynomialValue_ne_zero D hP, fun _ => rfl, fun _ => rfl⟩

theorem translatedPilotBundle_ord_bad {P : Polynomial ℤ} (hP : P.Monic)
    (v : FinitePlace D.Kt) (hv : IsBadK D v) :
    (translatedPilotBundle D P hP).ord v = 0 := by
  apply ArithLineBundle.ord_eq_zero_of_norm
  obtain ⟨hj,hq⟩ := qroot_j_at_bad D v hv
  change ‖(D.qroot v ^ 1)^(2*D.ℓ*P.natDegree) *
    (FinitePlace.embedding v.maximalIdeal (pilotPolynomialValue D P))‖ = 1
  rw [pow_one,norm_mul,norm_pow,embedding_pilotPolynomialValue,norm_eval₂_int_monic hP hj,
    pow_mul, ← mul_pow,hq,one_pow]

theorem translatedPilotBundle_ord_other {P : Polynomial ℤ} (hP : P.Monic)
    (v : FinitePlace D.Kt) (hv : ¬ IsBadK D v) :
    (translatedPilotBundle D P hP).ord v =
      (ArithLineBundle.principal (pilotPolynomialValue D P) (pilotPolynomialValue_ne_zero D hP)).ord v := by
  apply ArithLineBundle.ord_eq_of_norm_eq
  change ‖(D.qroot v ^ 1)^(2*D.ℓ*P.natDegree) * _‖ = _
  rw [show D.qroot v = 1 from qrootOf_of_not D hv,one_pow,one_pow,one_mul]

theorem translatedPilotBundle_inf {P : Polynomial ℤ} (hP : P.Monic) (v : InfinitePlace D.Kt) :
    (translatedPilotBundle D P hP).inf v = v (pilotPolynomialValue D P) := by
  change (1:ℝ)^(2*D.ℓ*P.natDegree) * _ = _
  rw [one_pow,one_mul]
  rfl

/-- The cancellation at every bad place preserves the normalized arithmetic
degree of the prescribed tensor power by the global product formula. -/
theorem translatedPilotBundle_degreeNorm {P : Polynomial ℤ} (hP : P.Monic) :
    (translatedPilotBundle D P hP).degNorm = (2*D.ℓ*P.natDegree : ℝ) * D.qPilot.absLogQ := by
  rw [translatedPilotBundle,ArithLineBundle.degNorm_mul_principal,ArithLineBundle.degNorm_pow,
    degNorm_qPilotBundle]
  push_cast
  rfl

/-- For rational modular invariant, a monic integral polynomial can move the
prescribed q-pilot off all bad places without introducing any positive finite
coefficient elsewhere. Its archimedean metric is the reciprocal denominator
to the same power at every infinite place. -/
theorem rational_translatedPilotBundle (J : ℚ) (hj : jValue D = (J : D.Kt)) :
    ∃ (P : Polynomial ℤ) (hP : P.Monic),
      P.natDegree = J.den.totient ∧ 0 < P.natDegree ∧
      pilotPolynomialValue D P = 1/(J.den : D.Kt)^P.natDegree ∧
      (∀ v, IsBadK D v → (translatedPilotBundle D P hP).ord v = 0) ∧
      (∀ v, (translatedPilotBundle D P hP).ord v ≤ 0) ∧
      (∀ v, (translatedPilotBundle D P hP).inf v = 1/(J.den:ℝ)^P.natDegree) := by
  obtain ⟨P,hP,hm,hmpos,hval⟩ := exists_monic_eval_reciprocal_den J
  have heval : pilotPolynomialValue D P = 1/(J.den : D.Kt)^P.natDegree := by
    have h := congrArg (algebraMap ℚ D.Kt) hval
    rw [Polynomial.hom_eval₂, map_div₀,map_one,map_pow,map_natCast] at h
    unfold pilotPolynomialValue
    rw [hj]
    simpa only [eq_ratCast, show (algebraMap ℚ D.Kt).comp (Int.castRingHom ℚ) = Int.castRingHom D.Kt from Subsingleton.elim _ _] using h
  refine ⟨P,hP,hm,hmpos,heval,fun v hv => translatedPilotBundle_ord_bad D hP v hv,?_,?_⟩
  · intro v
    by_cases hv : IsBadK D v
    · exact (translatedPilotBundle_ord_bad D hP v hv).le
    rw [translatedPilotBundle_ord_other D hP v hv]
    let L := ArithLineBundle.principal (pilotPolynomialValue D P) (pilotPolynomialValue_ne_zero D hP)
    have hnorm : 1 ≤ ‖L.fin v‖ := by
      change 1 ≤ ‖FinitePlace.embedding v.maximalIdeal (pilotPolynomialValue D P)‖
      rw [heval,one_div,map_inv₀,map_pow,map_natCast,norm_inv,norm_pow]
      have hn := IsUltrametricDist.norm_natCast_le_one (completionAt D.Kt v) J.den
      have hpos : 0 < ‖(J.den : completionAt D.Kt v)‖^P.natDegree :=
        pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr J.den_nz)) _
      exact (one_le_inv₀ hpos).mpr (pow_le_one₀ (norm_nonneg _) hn)
    have hdeg : L.finDeg v ≤ 0 := neg_nonpos.mpr (Real.log_nonneg hnorm)
    rw [ArithLineBundle.finDeg_eq_ord] at hdeg
    have hle := nonpos_of_mul_nonpos_left hdeg (Real.log_pos (one_lt_primeNorm v))
    exact_mod_cast hle
  · intro v
    rw [translatedPilotBundle_inf,heval]
    have hc : 1/(J.den:D.Kt)^P.natDegree = ((1/(J.den:ℚ)^P.natDegree : ℚ) : D.Kt) := by push_cast; rfl
    rw [hc,InfinitePlace.map_ratCast, ← Rat.norm_cast_real, Real.norm_eq_abs]
    push_cast
    exact abs_of_nonneg (by positivity)

/-- The same principal correction acts on the comparison with each designated
theta hull. Thus removing the bad q-orders changes the representative by
one global field element, with its archimedean absolute values retained. -/
theorem translatedPilotBundle_comparison {P : Polynomial ℤ} (hP : P.Monic)
    (l : ∀ i : Fin (Wall.nC D), InitialThetaData.Lab (Wall.nC D) i) :
    let n := 2*D.ℓ*P.natDegree
    ArithLineBundle'.toDiv (translatedPilotBundle D P hP) -
        (n : ℝ) • packetDivisor D (Wall.hullOf D (Wall.thetaImage D l)) =
      (n : ℝ) • pilotComparisonDivisor D l +
        divOf D.Kt ⟨pilotPolynomialValue D P, pilotPolynomialValue_ne_zero D hP⟩ := by
  dsimp only
  rw [translatedPilotBundle,ArithLineBundle'.toDiv_mul,toDiv_pow,pilotComparisonDivisor,smul_sub]
  simp only [qPilotObj, GlobalRealified.ofBundle, packetDivisorObj, divOf]
  exact add_sub_right_comm _ _ _

end
end MochizukiABC
