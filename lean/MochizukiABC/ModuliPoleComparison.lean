import MochizukiABC.TorsionPoleOrder

/-! # A comparison test using only pole orders on the field of moduli

The designated shell sees every odd pole of j. Only eligible marked poles
enter the Tate degree. Comparing these quantities gives a sufficient test
before (Ind2), uniformly over all base fields and markings for this j and ℓ.
-/
namespace MochizukiABC

open Iut NumberField Iut.LocalTheory WithZero
open scoped Classical WithZero Valued

/-- Largest possible normalized Tate order at this moduli place, regardless
of whether the place is actually marked. -/
noncomputable def eligibleModuliCost (D : InitialThetaData.{0}) (v : FinitePlace D.Fmod) : ℝ :=
  if residueChar v ≠ 2 ∧ residueChar v ≠ D.ℓ ∧ ¬ D.ℓ ∣ moduliPoleOrder D v then
    (moduliPoleOrder D v:ℝ) / ramIdx D.Fmod v else 0

/-- Marking forces a positive pole order prime to ℓ on the field of moduli.
Its quotient by the moduli ramification index gives the normalized input. -/
theorem marked_moduliPole (D : InitialThetaData.{0}) {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad) :
    0 < moduliPoleOrder D v ∧ ¬ D.ℓ ∣ moduliPoleOrder D v ∧
      D.qDeg v = (moduliPoleOrder D v:ℝ)/ramIdx D.Fmod v := by
  obtain ⟨u,hu⟩ := FinitePlace.exists_liesOver (K := D.F) v
  have hbad : u ∈ badPlacesOver D.F D.E D.VBad := ⟨v,hv,hu⟩
  let z := v.maximalIdeal.valuation D.Fmod D.jmod
  have hz : 1 < z := lt_of_not_ge fun h => (not_le_of_gt
    (one_lt_valuation_j_of_mult D.E u (D.global.bad_multiplicative v hv u hu)))
    ((valuation_algebraMap_le_one_iff hu D.jmod).mpr h)
  have hz0 : z ≠ 0 := ne_of_gt (zero_lt_one.trans hz)
  have hlog : 0 < log z := by rwa [← exp_log hz0,← exp_zero,exp_lt_exp] at hz
  have hm : 0 < moduliPoleOrder D v := by change 0 < (log z).toNat; omega
  have hq : D.qDeg v = (moduliPoleOrder D v:ℝ)/ramIdx D.Fmod v := by
    have he : Valued.v (FinitePlace.embedding v.maximalIdeal D.jmod : localCompletion v) = exp (log z) := by
      rw [valued_embedding,exp_log hz0]
    rw [InitialThetaData.qDeg,if_pos hv,ordp_eq_of_valued v _ _ he,moduliPoleOrder]
    change -(-((log z:ℤ):ℝ)/_) = (((log z).toNat:ℕ):ℝ)/_
    have cast : (((log z).toNat:ℕ):ℝ) = ((log z:ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg hlog.le
    rw [cast]; ring
  refine ⟨hm,?_,hq⟩
  have h := D.qOrder_div_ramIdx u hbad
  rw [← eq_placeUnder_of_liesOver hu,hq,ramIdx_eq_mul hu,Nat.cast_mul] at h
  have he : (ramIdx D.Fmod v:ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' v).ne'
  have hr : (relRamIdx u v:ℝ) ≠ 0 := by exact_mod_cast (relRamIdx_pos hu).ne'
  field_simp at h
  have heq : D.qOrder u hbad = relRamIdx u v * moduliPoleOrder D v := by exact_mod_cast h
  have hnd := (Nat.Prime.coprime_iff_not_dvd D.prime.ℓ_prime).mp (D.coprime_qOrder u hbad)
  rw [heq] at hnd
  exact fun h => hnd (dvd_mul_of_dvd_right h _)

/-- The upper bound applies on marked and unmarked places alike. -/
theorem qDeg_le_eligibleModuliCost (D : InitialThetaData.{0}) (v : FinitePlace D.Fmod) :
    D.qDeg v ≤ eligibleModuliCost D v := by
  by_cases hv : v ∈ D.VBad
  · obtain ⟨_,hnd,hq⟩ := marked_moduliPole D hv
    have ho : residueChar v ≠ 2 := by obtain ⟨n,hn⟩ := D.global.bad_odd v hv; omega
    have hne := (Nat.coprime_primes D.prime.ℓ_prime (residueChar_prime v)).mp (D.prime.residueChar_coprime v hv)
    rw [eligibleModuliCost,if_pos ⟨ho,hne.symm,hnd⟩,hq]
  · rw [InitialThetaData.qDeg,if_neg hv,eligibleModuliCost]
    split <;> positivity

noncomputable def moduliPrimeCost (D : InitialThetaData.{0}) (p : Nat.Primes) : ℝ :=
  ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v * eligibleModuliCost D (fiberPlace D.Fmod v) * Real.log p

/-- A field-of-moduli Tate cost bound may be paired with any certified
lower bound for each prime's designated shell mass. -/
theorem recovery_of_moduli_shell_lower (D : InitialThetaData.{0}) (T : Finset Nat.Primes)
    (cover : ∀ v : FinitePlace D.Fmod, 0 < moduliPoleOrder D v → residueChar v ≠ 2 →
      (⟨residueChar v,residueChar_prime v⟩ : Nat.Primes) ∈ T)
    (b : Nat.Primes → ℝ) (hb : ∀ p ∈ T, b p ≤ primeShellMass D p)
    (h : ((D.ℓ:ℝ)+1)*((∑ p ∈ T, moduliPrimeCost D p)/2) ≤
      3*((D.ℓ:ℝ)+5)*(Real.log 3+∑ p ∈ T, b p)+3*((D.ℓ:ℝ)+1)/2*Real.log 2) :
    0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  have hp : ∀ u ∈ D.qPilot.badFinset, residueChar u ∈ T.image Subtype.val := by
    intro u hu
    obtain ⟨v,hv,huv⟩ := D.qPilot.mem_bad hu
    have ho' : residueChar v ≠ 2 := by obtain ⟨n,hn⟩ := D.global.bad_odd v hv; omega
    exact Finset.mem_image.mpr ⟨_,cover v (marked_moduliPole D hv).1 ho',(residueChar_eq_of_liesOver huv).symm⟩
  have hQ := (concreteVariantData D).sum_logQAt hp
  rw [Finset.sum_image (fun _ _ _ _ he => Subtype.ext he)] at hQ
  have hcost : D.qPilot.logQ ≤ ∑ p ∈ T, moduliPrimeCost D p := by
    rw [← show _ = D.qPilot.logQ from hQ]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [D.logQAt_eq_sum_qDeg]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (qDeg_le_eligibleModuliCost D _) (weight_pos _ _ _).le)
      (Real.log_natCast_nonneg _)
  have hs := (Finset.sum_le_sum hb).trans
    (sum_primeShellMass_le_total D T)
  have hpos := positive_before_gap_of_cost_shell D _ _ (le_trans hcost (by linarith :
    (∑ p ∈ T, moduliPrimeCost D p) ≤ 2*((∑ p ∈ T, moduliPrimeCost D p)/2))) hs h
  exact ⟨hpos,(recovery_of_positive_before_gap D hpos).2⟩

/-- A test on the field of moduli for the signed hull and exact input recovery.
T can be any finite set of odd primes containing all odd pole characteristics.
The chosen logarithm exponent can vary across individual moduli places. -/
theorem recovery_of_moduli_poles (D : InitialThetaData.{0}) (T : Finset Nat.Primes)
    (ho : ∀ p ∈ T, (p:ℕ) ≠ 2)
    (cover : ∀ v : FinitePlace D.Fmod, 0 < moduliPoleOrder D v → residueChar v ≠ 2 →
      (⟨residueChar v,residueChar_prime v⟩ : Nat.Primes) ∈ T)
    (j : FinitePlace D.Fmod → ℕ)
    (h : ((D.ℓ:ℝ)+1)*((∑ p ∈ T, moduliPrimeCost D p)/2) ≤
      3*((D.ℓ:ℝ)+5)*(Real.log 3+∑ p ∈ T, moduliShellBound D p j)+3*((D.ℓ:ℝ)+1)/2*Real.log 2) :
    0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D :=
  recovery_of_moduli_shell_lower D T cover _ (fun p hp => primeShellMass_ge_moduliPole D p (ho p hp) j) h

end MochizukiABC
