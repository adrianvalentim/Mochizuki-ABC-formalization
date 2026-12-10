import MochizukiABC.RationalPoleRadical
import MochizukiABC.MarkedGaloisProcession

/-! Arithmetic certificates for a Legendre curve with all its odd poles
marked, in the base field prescribed in IUT IV, Theorem 1.10. The field,
Tate uniformization and absolute Galois action are identified in
FULL_MARKING_EXAMPLE.md. -/

namespace MochizukiABC.MarkedLegendre43

open Iut Iut.Tripod

def poleDen : ℕ := 43^15 * (43^15 + 4)

def invariant : ℚ := 256 * ((poleDen : ℚ) + 1)^3 / poleDen

/-- U = (λ-1)²/λ gives a rational coordinate for the j-invariant
when the two Legendre parameters are λ and 1/λ. -/
theorem legendreJ_of_pole_parameter {k : Type*} [Field k] {x u : k}
    (hx : x ≠ 0) (hu : u ≠ 0) (h : (x - 1)^2 = x*u) :
    legendreJ x = 256*(u+1)^3/u := by
  have h1 : x-1 ≠ 0 := fun hz => by
    rw [hz,zero_pow (by decide)] at h
    exact (mul_ne_zero hx hu) h.symm
  have hnum : x^2-x+1 = x*(u+1) := by linear_combination h
  rw [legendreJ,hnum]
  apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ h1)) hu).mpr
  rw [h]
  ring

/-- Scaling x by s² and y by s³ identifies the Legendre model with a
rational Weierstrass equation whenever η + 1/η is rational. -/
theorem rational_legendre_scaling {k : Type*} [Field k] {η T : k} (hη : η ≠ 0)
    (h1 : η + 1 ≠ 0) (hT : T = η + η⁻¹) :
    ∃ s : k, s ≠ 0 ∧ ∀ x : k,
      (s^2*x)*((s^2*x)^2 - (T+2)*T*(s^2*x) + (T+2)^2) =
        s^6*(x*(x-1)*(x-η^2)) := by
  refine ⟨(η+1)/η, div_ne_zero h1 hη, fun x => ?_⟩
  rw [hT]
  field_simp
  ring

theorem poleDen_factorization :
    poleDen = 43^15 * 59 * 23143 * 143662499 * 16196148497 ∧
    Nat.Prime 43 ∧ Nat.Prime 59 ∧ Nat.Prime 23143 ∧
    Nat.Prime 143662499 ∧ Nat.Prime 16196148497 := by
  norm_num [poleDen]

/-- This tests the full invariant, including all five marked primes. -/
theorem global_recovery (D : InitialThetaData.{0}) (hj : D.E.j = algebraMap ℚ D.F invariant) :
    0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  apply recovery_of_large_denominator_prime D hj (P := 16196148497)
  · norm_num [invariant, poleDen]
  · norm_num [invariant, poleDen]
  · exact poleDen_factorization.2.2.2.2.2
  · decide
  · norm_num [invariant, poleDen, Nat.dvd_iff_mod_eq_zero]
  · norm_num [invariant, poleDen]

/-- Actual model data exist for this positive rational invariant at
cofinitely many primes. The particular realization at seven is derived
separately from its torsion representation. -/
theorem exists_recovery_eventually :
    ∃ L : ℕ, ∀ ℓ ≥ L, ℓ.Prime → ∃ D : InitialThetaData.{0},
      D.ℓ = ℓ ∧ D.E.j = algebraMap ℚ D.F invariant ∧
      0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  have hcore : invariant ∉ AffOrbicurve.excJ := by norm_num [invariant, poleDen, AffOrbicurve.excJ]
  obtain ⟨L,hL⟩ := initialThetaData_of_rational_pole hcore ⟨43, by decide⟩ (by decide)
    (by norm_num [invariant, poleDen, Nat.dvd_iff_mod_eq_zero])
  refine ⟨L, fun ℓ hℓ hp => ?_⟩
  obtain ⟨D, hprime, hj⟩ := hL ℓ hℓ hp
  exact ⟨D, hprime, hj, global_recovery D hj⟩

/-- At one place above 19 the chosen root η is 5 and λ is 6.
The Frobenius polynomial has no root over the field of seven elements. -/
theorem frobenius_test :
    (5 : ZMod 19)^2 - (2+43^15)*5 + 1 = 0 ∧ (5 : ZMod 19)^2 = 6 ∧
    (Finset.univ.filter fun z : ZMod 19 × ZMod 19 =>
      z.2^2 = z.1*(z.1-1)*(z.1-6)).card + 1 = 24 ∧
    ∀ y : ZMod 7, y^2 + 4*y + 19 ≠ 0 := by
  decide

/-- With e=14, root order h/14 and shell exponent -13, the three
packet ceilings miss the canonical mean. At label 3 the image of a power of 43
under an additive map sending 1 to valuation -7 gains three steps. -/
theorem local_packet_test (t : ℕ) :
    let h : ℤ := 15 + 630*(t:ℤ)
    let bound (k : ℤ) := 14*((h*k^2)/14) - 13*(k+1)
    let m := (9*h-13+13)/14
    bound 1+bound 2+bound 3-3*h = 34+6930*(t:ℤ) ∧
    9*h-13 ≤ 14*m ∧ (9*h-13)-(14*m-7) = 3 := by
  dsimp
  omega

end MochizukiABC.MarkedLegendre43
