import MochizukiABC.PacketDivisor
import Iut.Tripod.Tower

namespace MochizukiABC

open Iut Iut.Frobenioid Iut.Arakelov NumberField
open scoped Classical

variable (D : InitialThetaData.{0})

/-- The field of moduli has degree one exactly when j comes from the rational numbers. -/
theorem finrank_mod_one_iff_rational_j : Module.finrank ℚ D.Fmod = 1 ↔
    ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q := by
  change Module.finrank ℚ ↥(fieldOfModuli D.F D.E) = 1 ↔ _
  rw [IntermediateField.finrank_eq_one_iff,fieldOfModuli,
    IntermediateField.adjoin_simple_eq_bot_iff,IntermediateField.mem_bot]
  exact exists_congr fun _ => eq_comm

/-- A degree-one field of moduli has at most one finite place over each prime. -/
theorem residueChar_injective_of_finrank_mod_one (hd : Module.finrank ℚ D.Fmod = 1) :
    Function.Injective (fun w : FinitePlace D.Fmod =>
      (⟨residueChar w,residueChar_prime w⟩ : Nat.Primes)) := by
  intro u v huv
  let p := residueChar u
  let F := {w : FinitePlace D.Fmod // residueChar w = p}
  letI := LocalTheory.fiber_finite D.Fmod p
  letI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F ≤ 1 := by
    rw [← hd, ← LocalTheory.sum_localDeg D.Fmod p (residueChar_prime u)]
    have hh : (∑ _ : F, (1:ℕ)) ≤ ∑ w : F, localDeg D.Fmod w.1 :=
      Finset.sum_le_sum fun w _ => LocalTheory.localDeg_pos D.Fmod w.1
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one] using hh
  have hv : residueChar v = p := (congrArg Subtype.val huv).symm
  exact congrArg Subtype.val (Fintype.card_le_one_iff.mp hcard (⟨u,rfl⟩ : F) ⟨v,hv⟩)

private theorem qDeg_is_nat (hd : Module.finrank ℚ D.Fmod = 1) (v : FinitePlace D.Fmod) :
    ∃ m : ℕ, D.qDeg v = m := by
  have hq := D.ordp_qroot_nonneg (D.V.sectFin v)
  rw [D.ordp_qroot_sect] at hq
  have hl : (0:ℝ) < D.ℓ := D.ℓ_pos
  have hq₀ : 0 ≤ D.qDeg v := by
    simpa using (le_div_iff₀ (show (0:ℝ) < 2*D.ℓ by positivity)).mp hq
  suffices hh : ∃ k : ℤ, D.qDeg v = k by
    obtain ⟨k,hk⟩ := hh
    rw [hk] at hq₀ ⊢
    have hk₀ : 0 ≤ k := by exact_mod_cast hq₀
    exact ⟨k.toNat,by exact_mod_cast (Int.toNat_of_nonneg hk₀).symm⟩
  unfold InitialThetaData.qDeg
  split_ifs
  · let j := FinitePlace.embedding v.maximalIdeal D.jmod
    by_cases hj : j = 0
    · refine ⟨0,?_⟩
      change -ordp D.Fmod v j = _
      simp [hj,ordp]
    let m := WithZero.log (Valued.v j)
    have hv := ordp_eq_of_valued v j m (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hj)).symm
    have he : ramIdx D.Fmod v = 1 := le_antisymm ((ramIdx_le_finrank v).trans hd.le) (ramIdx_pos' v)
    exact ⟨m,by change -ordp D.Fmod v j = _; simp [hv,he]⟩
  · exact ⟨0,by norm_num⟩

/-- The finite q-pilot coefficient is the normalized Tate order multiplied by
the absolute ramification index of the torsion-field place. -/
theorem qPilotObj_finite_eq_ordp (w : FinitePlace D.Kt) :
    (qPilotObj D).α.1 w = (ramIdx D.Kt w : ℝ) * ordp D.Kt w (D.qroot w) := by
  let m := WithZero.log (Valued.v (D.qroot w))
  have hv := ordp_eq_of_valued w (D.qroot w) m
    (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr (D.qroot_ne_zero w))).symm
  change (((-WithZero.log (Valued.v (D.qroot w ^ 1)) : ℤ)) : ℝ) = _
  rw [pow_one,Int.cast_neg,hv]
  change -(m:ℝ) = _
  field_simp [show (ramIdx D.Kt w : ℝ) ≠ 0 by exact_mod_cast (ramIdx_pos' w).ne']

/-- When j is rational, one finitely supported family of nonnegative integer pole
orders on rational primes describes the entire q-pilot. The denominator is 2ℓ
at every finite place. The q-pilot metric is trivial at every infinite place. -/
theorem exists_qPilot_integral_pole_profile (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) :
    ∃ m : Nat.Primes →₀ ℕ,
      (∀ w : FinitePlace D.Kt, (qPilotObj D).α.1 w = (ramIdx D.Kt w : ℝ) *
        ((m ⟨residueChar w,residueChar_prime w⟩ : ℝ) / (2*D.ℓ))) ∧
      ∀ v : InfinitePlace D.Kt, (qPilotObj D).α.2 v = 0 := by
  have hd := (finrank_mod_one_iff_rational_j D).mpr hj
  let f : FinitePlace D.Fmod ↪ Nat.Primes :=
    ⟨fun w => ⟨residueChar w,residueChar_prime w⟩,residueChar_injective_of_finrank_mod_one D hd⟩
  let m₀ : FinitePlace D.Fmod →₀ ℕ :=
    Finsupp.ofSupportFinite (fun w => ⌊D.qDeg w⌋₊) ((vbad_finite D.bad_finite).subset (by
      intro v hv
      by_contra hn
      exact hv (by simp [InitialThetaData.qDeg,hn])))
  refine ⟨Finsupp.embDomain f m₀,fun w => ?_,fun _ => ?_⟩
  · let v := placeUnder (k := D.Fmod) w
    have heq : (⟨residueChar w,residueChar_prime w⟩ : Nat.Primes) = f v :=
      Subtype.ext (residueChar_eq_of_liesOver (liesOver_placeUnder w))
    rw [heq,Finsupp.embDomain_apply_self,qPilotObj_finite_eq_ordp,ordp_qroot_placeUnder]
    obtain ⟨m,hm⟩ := qDeg_is_nat D hd v
    change _ * (D.qDeg v / _) = _ * ((⌊D.qDeg v⌋₊:ℝ) / _)
    simp [hm]
  · change -Real.log 1 = 0
    simp

/-- The exact finite coefficients are the pullback of one rational divisor on
rational primes. -/
theorem exists_qPilot_rational_profile (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) :
    ∃ c : Nat.Primes →₀ ℚ,
      (∀ w : FinitePlace D.Kt, (qPilotObj D).α.1 w = (ramIdx D.Kt w : ℝ) *
        (c ⟨residueChar w,residueChar_prime w⟩ : ℝ)) ∧
      ∀ v : InfinitePlace D.Kt, (qPilotObj D).α.2 v = 0 := by
  obtain ⟨m,hm,harch⟩ := exists_qPilot_integral_pole_profile D hj
  refine ⟨m.mapRange (fun z : ℕ => (z:ℚ)/(2*D.ℓ)) (by simp),fun w => ?_,harch⟩
  rw [hm,Finsupp.mapRange_apply]
  push_cast
  rfl

/-- Every genuine Legendre datum constructed over a degree-one tripod point has
rational j, independently of the admissible auxiliary prime. -/
theorem thetaData_rational_j_of_degree_one (P : Tripod.CurveProviders) (x : Tripod.Pt)
    (hx : Tripod.deg x.1 = 1) {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) :
    let D := Tripod.thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q := by
  let D := Tripod.thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  apply (finrank_mod_one_iff_rational_j D).mp
  exact le_antisymm ((Tripod.dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx.le)
    Module.finrank_pos

end MochizukiABC
