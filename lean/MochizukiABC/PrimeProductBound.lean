import MochizukiABC.PilotPrimeProduct

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall Iut.Frobenioid

/-- Replacing π by any positive rational test value costs exactly this much
in the signed deficit. The cost is independent of the denominator-clearing
power and of the degree of the torsion field. -/
theorem primeProduct_le_iff_pilotDeficit (D : InitialThetaData.{0})
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i)
    {m : ℕ} (hm : 0 < m) (Z : ArithDivZ D.Kt) (hz : castDiv D.Kt Z = m • pilotComparisonDivisor D l)
    {b : ℚ} (hb : 0 < b) :
    pilotPrimeFactor D m Z.1 ≤ b ^ pilotPiPower D m ↔
      pilotDeficit D ≤ ((D.ℓ : ℝ) + 5)/4 * Real.log ((b : ℝ)/Real.pi) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hf : (0:ℝ) < (pilotPrimeFactor D m Z.1 : ℝ) := by exact_mod_cast pilotPrimeFactor_pos D m Z.1
  have hp : (0:ℝ) < pilotPower D m := by exact_mod_cast pilotPower_pos D hm
  have hlog := congrArg Real.log (pilotDeficit_primeProduct_of_integral D l m Z hz)
  rw [Real.log_pow,Real.log_exp,Real.log_div hf.ne' (pow_pos Real.pi_pos _).ne',Real.log_pow] at hlog
  have hscale : (pilotPiPower D m : ℝ) = (pilotPower D m : ℝ) * (((D.ℓ : ℝ)+5)/4) := by
    simp only [pilotPiPower,pilotPower,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  have heq : (pilotPrimeFactor D m Z.1 ≤ b ^ pilotPiPower D m) ↔
      (pilotPrimeFactor D m Z.1 : ℝ) ≤ (b : ℝ)^pilotPiPower D m := by norm_cast
  rw [heq, ← Real.log_le_log_iff hf (pow_pos hb' _), Real.log_pow, Real.log_div hb'.ne' Real.pi_ne_zero]
  conv_rhs => rw [← mul_le_mul_iff_of_pos_left hp, hlog]
  rw [hscale]
  constructor <;> intro h <;> linarith only [h]

/-- A finite arithmetic bound on the norm product. Both sides of the inequality
are rational, and the finite orders must come from the prescribed comparison. -/
def HasPrimeProductBound (D : InitialThetaData.{0}) (b : ℚ) : Prop :=
  ∃ (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (m : ℕ), 0 < m ∧
    ∃ Z : ArithDivZ D.Kt, castDiv D.Kt Z = m • pilotComparisonDivisor D l ∧
      pilotPrimeFactor D m Z.1 ≤ b ^ pilotPiPower D m

/-- For abc one fixed positive rational base per compact set and degree bound
suffices, even if it exceeds π. The finite-product estimate is needed only
beyond the height range where an effective section has already been proved. -/
theorem abc_of_primeProduct_outside_exactRange
    (outside : ∀ (K : CompactlyBounded) (d : ℕ), ∃ (b : ℚ) (H : ℝ), 0 < b ∧
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        (∀ (ℓ : ℕ), Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ →
          logDiff x + logCond x + tripodProviders.h x / (6*ℓ) < htCan x) →
        SelectedLegendreComparison (fun X => HasPrimeProductBound X.data b) d x) : ABC := by
  apply abc_of_pilotDeficit_outside_exactRange
  intro K d t ht
  obtain ⟨b,H,hb,hH⟩ := outside K d
  let C := |Real.log ((b:ℝ)/Real.pi)|
  refine ⟨max H (C/t),fun x hx hh hout => ?_⟩
  obtain ⟨ℓ,s,hs⟩ := hH x hx ((le_max_left _ _).trans_lt hh) hout
  refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
  let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  obtain ⟨l,m,hm,Z,hZ,hbnd⟩ := hs h7 hsl hP2 hP5 hcore
  have hd := (primeProduct_le_iff_pilotDeficit D l hm Z hZ hb).mp hbnd
  have hcost : C ≤ t * tripodProviders.h x := by
    rw [mul_comm]
    exact (div_le_iff₀ ht).mp ((le_max_right _ _).trans hh.le)
  change pilotDeficit D ≤ t * tripodProviders.h x * ((ℓ:ℝ)+9)
  refine hd.trans ?_
  change ((ℓ:ℝ)+5)/4 * Real.log ((b:ℝ)/Real.pi) ≤ _
  calc _ ≤ ((ℓ:ℝ)+5)/4 * C := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
       _ ≤ ((ℓ:ℝ)+9) * C := mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) ℓ]) (abs_nonneg _)
       _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hcost (by positivity)

end MochizukiABC
