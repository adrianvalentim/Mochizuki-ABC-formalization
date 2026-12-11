import MochizukiABC.HullMetric

/-!
# Deciding the designated inequality from a certified finite prime product

Machin's identity and alternating partial sums give two rational bounds for π.
Transcendence proves that searching for separation always terminates when
the exponent is positive. The test consumes the rational product and exponent.
Computing these from abstract number fields is a separate task.
-/

namespace MochizukiABC

open Filter Finset
open scoped Topology

private def atanSum (x : ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ range k, (-1) ^ i * (x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ))

private theorem atanSum_bounds (x : ℚ) (hx : 0 ≤ (x : ℝ)) (hx' : (x : ℝ) < 1) :
    (∀ k, (atanSum x (2*k) : ℝ) ≤ Real.arctan x ∧ Real.arctan x ≤ (atanSum x (2*k+1) : ℝ)) ∧
      Tendsto (fun k => (atanSum x k : ℝ)) atTop (𝓝 (Real.arctan x)) := by
  let f := fun i : ℕ => (x : ℝ) ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)
  have hanti : Antitone f := by
    intro i j hij
    exact (div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity)
      (Nat.cast_le.mpr (by omega : 2*i+1 ≤ 2*j+1))).trans
      (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hx'.le (by omega)) (by positivity))
  have hser : Tendsto (fun k => ∑ i ∈ range k, (-1)^i * f i) atTop (𝓝 (Real.arctan x)) := by
    have hnorm : ‖(x : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hx]
    simpa only [f, ← mul_div_assoc] using (Real.hasSum_arctan hnorm).tendsto_sum_nat
  have hcast (k : ℕ) : (atanSum x k : ℝ) = ∑ i ∈ range k, (-1)^i * f i := by
    simp [atanSum, f]
  simp_rw [hcast]
  exact ⟨fun k => ⟨hanti.alternating_series_le_tendsto hser k,
    hanti.tendsto_le_alternating_series hser k⟩, hser⟩

/-- Rational lower endpoint for π from Machin's identity. -/
def machinLower (k : ℕ) : ℚ :=
  max 0 (16 * atanSum 5⁻¹ (2*k) - 4 * atanSum 239⁻¹ (2*k+1))

/-- Rational upper endpoint for π from Machin's identity. -/
def machinUpper (k : ℕ) : ℚ :=
  16 * atanSum 5⁻¹ (2*k+1) - 4 * atanSum 239⁻¹ (2*k)

theorem machin_bounds (k : ℕ) :
    0 ≤ (machinLower k : ℝ) ∧ (machinLower k : ℝ) ≤ Real.pi ∧ Real.pi ≤ (machinUpper k : ℝ) := by
  obtain ⟨h₁, h₂⟩ := (atanSum_bounds 5⁻¹ (by norm_num) (by norm_num)).1 k
  obtain ⟨h₃, h₄⟩ := (atanSum_bounds 239⁻¹ (by norm_num) (by norm_num)).1 k
  unfold machinLower machinUpper
  push_cast at *
  refine ⟨le_max_left .., max_le Real.pi_pos.le ?_, ?_⟩ <;>
    linarith only [h₁, h₂, h₃, h₄, Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

theorem tendsto_machin :
    Tendsto (fun k => (machinLower k : ℝ)) atTop (𝓝 Real.pi) ∧
      Tendsto (fun k => (machinUpper k : ℝ)) atTop (𝓝 Real.pi) := by
  have he : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => by dsimp; omega) tendsto_id
  have ho : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => by dsimp; omega) tendsto_id
  have h₁ := (atanSum_bounds 5⁻¹ (by norm_num) (by norm_num)).2
  have h₂ := (atanSum_bounds 239⁻¹ (by norm_num) (by norm_num)).2
  have hlo := (tendsto_const_nhds (x := (0 : ℝ))).max
    (((h₁.comp he).const_mul 16).sub ((h₂.comp ho).const_mul 4))
  have hhi := ((h₁.comp ho).const_mul 16).sub ((h₂.comp he).const_mul 4)
  have hp : 16 * Real.arctan 5⁻¹ - 4 * Real.arctan 239⁻¹ = Real.pi := by
    linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  simpa [machinLower, machinUpper, Function.comp_def, hp, max_eq_right Real.pi_pos.le] using
    And.intro hlo hhi

/-- The rational interval eventually separates the product from the power of π. -/
theorem exists_machin_separation (q : ℚ) (d : ℕ) (hd : 0 < d) :
    ∃ k, q < machinLower k ^ d ∨ machinUpper k ^ d < q := by
  have hne : (q : ℝ) ≠ Real.pi ^ d := by
    intro h
    apply PilotPi.IsTranscendentalPiReal
    apply IsAlgebraic.of_pow hd
    rw [← h]
    simpa using isAlgebraic_algebraMap (A := ℝ) q
  rcases hne.lt_or_gt with h | h
  · obtain ⟨k, hk⟩ := ((tendsto_machin.1.pow d).eventually_const_lt h).exists
    exact ⟨k, Or.inl (by exact_mod_cast hk)⟩
  · obtain ⟨k, hk⟩ := ((tendsto_machin.2.pow d).eventually_lt_const h).exists
    exact ⟨k, Or.inr (by exact_mod_cast hk)⟩

/-- Executable test on the two finite inputs. -/
def primeProductTest (q : ℚ) (d : ℕ) : Bool :=
  if hd : 0 < d then
    let k := Nat.find (exists_machin_separation q d hd)
    decide (q < machinLower k ^ d)
  else decide (q ≤ 1)

theorem primeProductTest_correct (q : ℚ) (d : ℕ) :
    primeProductTest q d = true ↔ (q : ℝ) ≤ Real.pi ^ d := by
  unfold primeProductTest
  split_ifs with hd
  · let k := Nat.find (exists_machin_separation q d hd)
    have hsep : q < machinLower k ^ d ∨ machinUpper k ^ d < q :=
      Nat.find_spec (exists_machin_separation q d hd)
    obtain ⟨h₀, hlo, hhi⟩ := machin_bounds k
    rw [decide_eq_true_eq]
    constructor
    · intro h
      exact le_trans (by exact_mod_cast h.le) (pow_le_pow_left₀ h₀ hlo d)
    · intro h
      exact hsep.resolve_right (not_lt.mpr (by
        exact_mod_cast h.trans (pow_le_pow_left₀ Real.pi_pos.le hhi d)))
  · simp [Nat.eq_zero_of_not_pos hd]
    norm_cast

open Iut Iut.Frobenioid Iut.Wall

/-- Given a certified integral multiple of the comparison divisor, the Boolean
test on its finite data decides the designated variant for this datum. -/
theorem variant_iff_primeProductTest (D : InitialThetaData.{0})
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i)
    {m : ℕ} (hm : 0 < m) (Z : ArithDivZ D.Kt) (hz : castDiv D.Kt Z = m • pilotComparisonDivisor D l) :
    Corollary312Variant (concreteVariantData D) ↔
      primeProductTest (pilotPrimeFactor D m Z.1) (pilotPiPower D m) = true :=
  (variant_iff_primeProduct_le D l hm Z hz).trans (primeProductTest_correct _ _).symm

-- Tests of both outcomes, including near the boundary.
#guard primeProductTest 1 0
#guard !primeProductTest 2 0
#guard primeProductTest (103993 / 33102) 1
#guard !primeProductTest (104348 / 33215) 1
#guard primeProductTest 97 4
#guard !primeProductTest 98 4

/-- The same test also decides the identified-copies condition from any
certified rational power of the absolute radius. The existence of such a
power is the content of `finiteThetaRadius_power_rational`. -/
theorem simultaneousInputVolume_iff_primeProductTest (D : InitialThetaData.{0})
    {d : ℕ} (hd : 0 < d) {q : ℚ} (hq : finiteThetaRadius D ^ d = (q : ℝ)) :
    SimultaneousInputVolume D ↔ primeProductTest q d = true := by
  rw [simultaneousInputVolume_iff_ss, ← finiteThetaRadius_le_pi_iff, primeProductTest_correct, ← hq]
  exact (pow_le_pow_iff_left₀ (show 0 ≤ finiteThetaRadius D from (Real.exp_pos _).le)
    Real.pi_pos.le hd.ne').symm

end MochizukiABC
