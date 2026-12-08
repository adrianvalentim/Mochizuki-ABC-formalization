import MochizukiABC.BadShell

namespace MochizukiABC

open Iut Iut.LocalTheory NumberField

variable (D : InitialThetaData.{0})

/-- Sum of the normalized local degrees at the bad places of the moduli field. -/
noncomputable def badPlaceMass : ℝ :=
  ∑ p ∈ shellPrimes D, badPrimeLogWeight D p / Real.log p

/-- Summing the logarithmic part of the wild radius bound retains the individual
loss at each residue prime p. -/
theorem log_aux_mul_badPlaceMass_sub_loss_le_shellMass :
    Real.log D.ℓ * badPlaceMass D - (∑ p ∈ shellPrimes D, badPrimeLogWeight D p / p) ≤
      ∑ p ∈ shellPrimes D, primeShellMass D p := by
  classical
  rw [badPlaceMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  calc _ = (Real.log D.ℓ / Real.log p - (p : ℝ)⁻¹) * badPrimeLogWeight D p := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_right _ _) (badPrimeLogWeight_nonneg D p)).trans
           (badPrimeLogWeight_mul_max_le_shellMass D p)

/-- The total finite shell grows at least as the logarithm of the auxiliary
prime times the total mass of bad places, with a loss at most that mass. -/
theorem log_aux_mul_badPlaceMass_le_shellMass :
    (Real.log D.ℓ - 1) * badPlaceMass D ≤ ∑ p ∈ shellPrimes D, primeShellMass D p := by
  have hcost : (∑ p ∈ shellPrimes D, badPrimeLogWeight D p / p) ≤ badPlaceMass D := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
    exact div_le_div_of_nonneg_left (badPrimeLogWeight_nonneg D p) hp (Real.log_le_self (Nat.cast_nonneg _))
  linarith only [hcost, log_aux_mul_badPlaceMass_sub_loss_le_shellMass D]

/-- A single bad place has local degree at least one. Its mass gives a uniform
floor even when several bad places lie over the same rational prime. -/
theorem one_div_finrank_le_badPlaceMass :
    1 / (Module.finrank ℚ D.Fmod : ℝ) ≤ badPlaceMass D := by
  classical
  obtain ⟨w,hw⟩ := D.global.bad_nonempty
  let p : Nat.Primes := ⟨residueChar w, residueChar_prime w⟩
  let v : Fiber D.Fmod (.finite p) := (fiberFiniteEquiv D.Fmod p).symm ⟨w,rfl⟩
  have he : fiberPlace D.Fmod v = w := congrArg Subtype.val ((fiberFiniteEquiv D.Fmod p).apply_symm_apply _)
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have hlocal : weight D.Fmod (.finite p) v * Real.log p ≤ badPrimeLogWeight D p := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun v : Fiber D.Fmod (.finite p) =>
        weight D.Fmod (.finite p) v * badLog D (fiberPlace D.Fmod v))
      (fun b _ => mul_nonneg (weight_pos _ _ b).le (by
        unfold badLog
        split_ifs <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl))
      (Finset.mem_univ v)
    calc _ = weight D.Fmod (.finite p) v * badLog D (fiberPlace D.Fmod v) := by
                  rw [he,badLog,if_pos hw]
         _ ≤ _ := h
  have hbase : 1 / (Module.finrank ℚ D.Fmod : ℝ) ≤ weight D.Fmod (.finite p) v := by
    rw [weight_finite_eq,he,placeWeight]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show 1 ≤ localDeg D.Fmod w from Nat.mul_pos (ramIdx_pos' w) (inertDeg_pos' w))
  calc _ ≤ badPrimeLogWeight D p / Real.log p := hbase.trans ((le_div_iff₀ hp).mpr hlocal)
       _ ≤ _ := Finset.single_le_sum (fun q _ =>
          div_nonneg (badPrimeLogWeight_nonneg D q) (Real.log_natCast_nonneg _))
          (bad_prime_mem_shellPrimes D hw)

/-- All initial data have finite shell mass at least (log ℓ − 1)/[Fmod:ℚ]. -/
theorem log_aux_sub_one_le_finrank_mul_shellMass :
    Real.log D.ℓ - 1 ≤ (Module.finrank ℚ D.Fmod : ℝ) *
      (∑ p ∈ shellPrimes D, primeShellMass D p) := by
  have hℓ : 1 ≤ Real.log D.ℓ := (Real.le_log_iff_exp_le D.ℓ_pos).mpr (by
    have h5 : (5 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
    linarith only [Real.exp_one_lt_d9,h5])
  have h := (mul_le_mul_of_nonneg_left (one_div_finrank_le_badPlaceMass D) (sub_nonneg.mpr hℓ)).trans
    (log_aux_mul_badPlaceMass_le_shellMass D)
  rw [mul_one_div,div_le_iff₀ (LocalTheory.finrank_pos D.Fmod),mul_comm] at h
  exact h

end MochizukiABC
