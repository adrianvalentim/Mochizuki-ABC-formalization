import Belyi.CurveField.NoncriticalBridge
import Belyi.CurveField.Hurwitz
import Belyi.CurveField.Kummer
import Iut.Tripod.Height
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-! # Descent of the Legendre j-function through a ramified cover

The compactness argument uses a Belyi function on a cover that avoids prescribed
places. If its j-function descends through the cover, every place of relative
ramification index greater than three is forced to be a cusp of that Belyi function.
-/

namespace MochizukiABC

open Belyi.CurveField Belyi.CurveDeriv Polynomial Iut
open scoped Polynomial IntermediateField

noncomputable section

private def ellipticFactor : ℚ[X] := X^2-X+1
private def criticalFactor : ℚ[X] := ellipticFactor * (X-2)*(X+1)*(2*X-1)

private theorem ellipticFactor_separable : ellipticFactor.Separable := by
  refine ⟨C (4/3), -C (1/3)*(2*X-1), ?_⟩
  apply Polynomial.funext
  intro x
  norm_num [ellipticFactor, derivative_sub, derivative_add, derivative_pow]
  ring

private theorem criticalFactor_separable : criticalFactor.Separable := by
  refine ⟨-C (2/243)*(2*X-1)*(70*X^2-70*X-53),
    C (1/243)*(56*X^4-112*X^3-6*X^2+62*X-91), ?_⟩
  apply Polynomial.funext
  intro x
  norm_num [criticalFactor, ellipticFactor, derivative_sub, derivative_add, derivative_pow,
    derivative_mul]
  ring

private theorem ellipticFactor_ne : ellipticFactor ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  norm_num [ellipticFactor] at this

private theorem criticalFactor_ne : criticalFactor ≠ 0 := by
  intro h
  have := congrArg (eval 0) h
  norm_num [criticalFactor, ellipticFactor] at this

variable {L : Type*} [Field L] [CharZero L]

private theorem legendreJ_derivative (D : Derivation ℚ L L) {f : L}
    (hf : f ≠ 0) (hf1 : f-1 ≠ 0) :
    D (legendreJ f) = (256 * aeval f ellipticFactor * aeval f criticalFactor /
      (f^3 * (f-1)^3)) * D f := by
  have hd : D 256 = 0 := D.map_natCast 256
  have htwo : aeval f (2:ℚ[X]) = 2 := map_ofNat (aeval f) 2
  simp [legendreJ, ellipticFactor, criticalFactor, hd, htwo, Derivation.leibniz_div, Derivation.leibniz,
    Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

private theorem aeval_ne_of_transcendental {f : L} (hf : Transcendental ℚ f)
    {p : ℚ[X]} (hp : p ≠ 0) : aeval f p ≠ 0 := fun h => hf ⟨p,hp,h⟩

private theorem transcendental_ne_one {f : L} (hf : Transcendental ℚ f) : f - 1 ≠ 0 := by
  intro h
  exact hf (sub_eq_zero.mp h ▸ isAlgebraic_one)

variable [IsCurveField L]

private theorem legendreJ_transcendental {f : L} (hf : Transcendental ℚ f) :
    Transcendental ℚ (legendreJ f) := by
  intro h
  letI := isAlgebraic_adjoin hf
  have hz := (derivAlong f).map_eq_zero_of_isAlgebraic h
  rw [legendreJ_derivative _ (ne_zero_of_transcendental hf) (transcendental_ne_one hf),
    derivAlong_self hf] at hz
  have ha := aeval_ne_of_transcendental hf ellipticFactor_ne
  have hb := aeval_ne_of_transcendental hf criticalFactor_ne
  simp [ha,hb,ne_zero_of_transcendental hf,transcendental_ne_one hf] at hz

private theorem ord_separable_aeval_le {f : L} (hf : Transcendental ℚ f) (P : Place L)
    (hmem : f ∈ P.1) {p : ℚ[X]} (hp : p.Separable) (h0 : p ≠ 0) :
    P.ord (aeval f p) ≤ (ramIdx f P : ℤ) := by
  obtain ⟨x,rfl⟩ := QbarPoint.exists_P_eq P
  rw [Noncritical.ord_aeval_eq hf x hmem h0, Noncritical.ramIdx_eq]
  have hs : (p.map (algebraMap ℚ Belyi.NoncriticalP1.Qbar)).Separable := hp.map
  have hle := rootMultiplicity_le_one_of_separable hs (x.eval f hmem)
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (Int.natCast_nonneg _)).trans_eq (mul_one _)

/-- Away from the cusps the Legendre quotient can increase the local
ramification index by a factor of at most three, on any curve field. -/
theorem legendreJ_ramIdx_le {f : L} (hf : Transcendental ℚ f) (P : Place L)
    (haway : P ∉ belyiCusps f) : ramIdx (legendreJ f) P ≤ 3 * ramIdx f P := by
  change ¬ (P.ord f ≠ 0 ∨ 0 < P.ord (f-1)) at haway
  push Not at haway
  have hm := P.mem_of_ord_nonneg haway.1.ge
  have hf1 := transcendental_ne_one hf
  have hf0 := ne_zero_of_transcendental hf
  have hsub := P.ord_nonneg_of_mem (P.1.sub_mem hm P.1.one_mem)
  have hz1 : P.ord (f-1) = 0 := le_antisymm haway.2 hsub
  have hden (n : ℕ) : P.ord (f^n*(f-1)^n) = 0 := by
    rw [P.ord_mul (pow_ne_zero _ hf0) (pow_ne_zero _ hf1), P.ord_pow, P.ord_pow, haway.1,hz1]
    ring
  have ha := aeval_ne_of_transcendental hf ellipticFactor_ne
  have hb := aeval_ne_of_transcendental hf criticalFactor_ne
  have hA := P.ord_nonneg_of_mem (P.aeval_mem hm ellipticFactor)
  have h256 : P.ord (256:L) = 0 := P.ord_natCast 256
  have hjmem : legendreJ f ∈ P.1 := by
    apply P.mem_of_ord_nonneg
    rw [legendreJ, ← show aeval f ellipticFactor = f^2-f+1 by simp [ellipticFactor]]
    rw [P.ord_div (mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
      (mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hf1)),
      P.ord_mul (by norm_num) (pow_ne_zero _ ha), P.ord_pow,h256,hden]
    simpa only [zero_add, sub_zero] using mul_nonneg (Int.natCast_nonneg 3) hA
  have hd := P.ord_derivAlong_of_mem (legendreJ_transcendental hf) hjmem
  have hfD := P.ord_derivAlong_of_mem hf hm
  have hD := P.derivAlong_uniformizer_ne_zero hf
  rw [legendreJ_derivative _ hf0 hf1, P.ord_mul (div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
    (mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hf1))) hD,
    P.ord_div (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
      (mul_ne_zero (pow_ne_zero _ hf0) (pow_ne_zero _ hf1)),
    P.ord_mul (mul_ne_zero (by norm_num) ha) hb, P.ord_mul (by norm_num) ha,
    h256, hden, hfD] at hd
  have h₁ := ord_separable_aeval_le hf P hm ellipticFactor_separable ellipticFactor_ne
  have h₂ := ord_separable_aeval_le hf P hm criticalFactor_separable criticalFactor_ne
  omega

/-- If j(f) is pulled back from the base, a Belyi function f must send
every point of relative ramification index at least four to 0, 1 or infinity. -/
theorem belyi_cusp_of_legendreJ_descent
    {K : Type*} [Field K] [CharZero K] [IsCurveField K] [Algebra K L] [FiniteDimensional K L]
    {f : L} (hf : IsBelyi f) {J : K} (hj : algebraMap K L J = legendreJ f)
    (P : Place L) (hP : 3 < P.ramificationIdx K) : P ∈ belyiCusps f := by
  by_contra haway
  have hu : ramIdx f P = 1 := le_antisymm (le_of_not_gt (fun h => haway (hf.2 P h)))
    (ramIdx_pos hf.1 P)
  have h := legendreJ_ramIdx_le hf.1 P haway
  rw [← hj, ramIdx_algebraMap, hu, mul_one] at h
  have hJ : Transcendental ℚ J := (transcendental_algebraMap_iff (algebraMap K L).injective).mp
    (hj ▸ legendreJ_transcendental hf.1)
  have hp := ramIdx_pos hJ (P.restrict K)
  nlinarith

/-- On the Kummer–Fermat cover used in the height reduction, a noncritical
Belyi function avoiding a simple cusp of the base cannot have a j-function
descending to the base when the root exponent is at least four. -/
theorem legendreJ_not_descended_on_fermat_cover
    {K : Type*} [Field K] [CharZero K] [IsCurveField K] [Algebra K L] [FiniteDimensional K L]
    {x : K} {u v f : L} {N : ℕ} (hN : 3 < N)
    (hu : u^N = algebraMap K L x) (hv : v^N = 1 - algebraMap K L x)
    (hf : IsBelyi f) (P : Place L) (haway : P ∉ belyiCusps f)
    (hcusp : |(P.restrict K).ord x| = 1 ∨ (P.restrict K).ord (x-1) = 1) :
    ¬ ∃ J : K, algebraMap K L J = legendreJ f := by
  rintro ⟨J,hJ⟩
  apply haway (belyi_cusp_of_legendreJ_descent hf hJ P ?_)
  have hram : (N:ℤ) ≤ P.ramificationIdx K := by
    rcases hcusp with h | h
    · have hne : (P.restrict K).ord x ≠ 0 := by
        intro hz
        simp [hz] at h
      simpa only [h,mul_one] using Place.le_ramificationIdx_mul_abs_ord hu P hne
    · simpa only [h,mul_one] using Place.le_ramificationIdx_mul_ord_sub_one hv P (by omega)
  omega

/-- The noncritical Belyi existence theorem actually supplies functions
with non-descending j on any cover with such a place. -/
theorem exists_belyi_avoiding_place_with_nondescending_j
    {K : Type*} [Field K] [CharZero K] [IsCurveField K] [Algebra K L] [FiniteDimensional K L]
    (P : Place L) (hP : 3 < P.ramificationIdx K) :
    ∃ f : L, IsBelyi f ∧ P ∉ belyiCusps f ∧ ¬ ∃ J : K, algebraMap K L J = legendreJ f := by
  classical
  obtain ⟨f,hf,h⟩ := exists_isBelyi_notMem_belyiCusps ({P} : Finset (Place L))
  have haway := h P (Finset.mem_singleton_self P)
  exact ⟨f,hf,haway, fun ⟨_,hJ⟩ => haway (belyi_cusp_of_legendreJ_descent hf hJ P hP)⟩

/-- A finite-order complex eigenvalue ratio with rational trace z + z⁻¹ has
order dividing 4 or 6. This is the arithmetic step for a cusp-preserving
automorphism of a cover of the thrice-punctured sphere. -/
theorem eigenvalueRatio_order_dvd_four_or_six {z : ℂ} {n : ℕ}
    (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hq : ∃ q : ℚ, z + z⁻¹ = q) :
    n ∣ 4 ∨ n ∣ 6 := by
  have h0 := hz.ne_zero hn.ne'
  have hinv : z⁻¹ = z^(n-1) := by
    apply (mul_left_cancel₀ h0)
    rw [mul_inv_cancel₀ h0, ← pow_succ', Nat.sub_add_cancel hn, hz.pow_eq_one]
  have hi := hz.isIntegral hn
  have hin : IsIntegral ℤ (z + z⁻¹) := hinv ▸ hi.add (hi.pow _)
  obtain ⟨k,hk⟩ := hin.exists_int_iff_exists_rat.mp hq
  have hnorm := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn.ne'
  have hle := norm_add_le z z⁻¹
  rw [hk, Complex.norm_intCast, norm_inv, hnorm] at hle
  norm_num at hle
  obtain ⟨hl,hu⟩ := abs_le.mp hle
  have hlo : -2 ≤ k := by exact_mod_cast hl
  have hup : k ≤ 2 := by exact_mod_cast hu
  have hp : z^2 - (k:ℂ)*z + 1 = 0 := by
    rw [← hk]
    field_simp
    ring
  interval_cases k <;> norm_num at hp
  · have h : (z+1)^2 = 0 := by linear_combination hp
    have hz' : z = -1 := by linear_combination (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
    exact Or.inl (hz.dvd_of_pow_eq_one 4 (by rw [hz']; norm_num))
  · right; apply hz.dvd_of_pow_eq_one
    linear_combination (z^3+1)*(z-1)*hp
  · left; apply hz.dvd_of_pow_eq_one
    linear_combination (z^2-1)*hp
  · right; apply hz.dvd_of_pow_eq_one
    linear_combination (z^3-1)*(z+1)*hp
  · have h : (z-1)^2 = 0 := by linear_combination hp
    have hz' := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h)
    exact Or.inl (hz.dvd_of_pow_eq_one 4 (by rw [hz']; norm_num))

/-- Rational trace and determinant of a two-by-two matrix force the
finite projective order bound on the ratio of its eigenvalues. -/
theorem rational_matrix_eigenvalue_ratio_order {a b : ℂ} {t d : ℚ} (hd : d ≠ 0)
    (htr : a+b = (t:ℂ)) (hdet : a*b = (d:ℂ)) {n : ℕ} (hn : 0 < n)
    (hprim : IsPrimitiveRoot (a/b) n) : n ∣ 4 ∨ n ∣ 6 := by
  apply eigenvalueRatio_order_dvd_four_or_six hn hprim
  refine ⟨t^2/d-2, ?_⟩
  push_cast
  rw [← htr, ← hdet]
  have hab : a*b ≠ 0 := hdet ▸ (by exact_mod_cast hd)
  have ha := left_ne_zero_of_mul hab
  have hb := right_ne_zero_of_mul hab
  field_simp
  ring

end
end MochizukiABC
