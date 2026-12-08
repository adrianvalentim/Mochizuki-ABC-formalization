import MochizukiABC.ExactRangeSection
import MochizukiABC.HullRationality
import MochizukiABC.RationalPilotDivisor
import MochizukiABC.RationalSection

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall Iut.Frobenioid NumberField

variable (D : InitialThetaData.{0})

/-- For rational modular invariant, a positive power of the prescribed comparison
divisor can be changed by a single rational scalar to a divisor supported at
infinity. Its archimedean coefficient is exactly the signed surplus on that
power. The same scalar and power work for every set of designated labels. -/
theorem rational_pilot_section_normal_form
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : ℚˣ, ∀ l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i,
      n • pilotComparisonDivisor D l + rationalPrincipal D.Kt (Additive.ofMul a) =
        ((0, fun _ => -(n : ℝ) * pilotDeficit D) : ArithDiv D.Kt) := by
  let k := InitialThetaData.distinguished (nC D)
  obtain ⟨q,hq,hqArch⟩ := exists_qPilot_rational_profile D hj
  obtain ⟨s,hs,hsArch⟩ := exists_packetDivisor_rational_profile D k
  let A := pilotComparisonDivisor D k
  have hfin (w : FinitePlace D.Kt) : A.1 w =
      (ramIdx D.Kt w : ℝ) * ((q-s) ⟨residueChar w,residueChar_prime w⟩ : ℝ) := by
    change (qPilotObj D).α.1 w - (packetDivisor D (hullOf D (thetaImage D k))).1 w = _
    rw [hq,hs,Finsupp.sub_apply,Rat.cast_sub,mul_sub]
  have hinf (v u : InfinitePlace D.Kt) : A.2 v = A.2 u := by
    change (qPilotObj D).α.2 v - (packetDivisor D (hullOf D (thetaImage D k))).2 v =
      (qPilotObj D).α.2 u - (packetDivisor D (hullOf D (thetaImage D k))).2 u
    rw [hqArch,hsArch,hqArch,hsArch]
  obtain ⟨n,hn,a,hzero,harch⟩ := rational_section_of_finite_coefficients A (q-s) hfin hinf
  refine ⟨n,hn,a,fun l => ?_⟩
  rw [pilotComparisonDivisor_eq_of_labels D l k]
  apply Prod.ext hzero
  funext v
  rw [show (n • pilotComparisonDivisor D k + rationalPrincipal D.Kt (Additive.ofMul a)).2 v = _
    from harch v]
  dsimp only [A]
  rw [degree_pilotComparisonDivisor]
  field_simp [(LocalTheory.finrank_pos D.Kt).ne']

/-- A single choice of rational scalar tests every archimedean allowance,
including the boundary value equal to the deficit. The choice is independent
of both the allowance and the designated labels. -/
theorem rational_pilot_section_forall_allowances
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : ℚˣ, ∀ (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (ε : ℝ),
      let Z := n • (pilotComparisonDivisor D l + ε • rationalPlaceDivisor D.Kt .infinite) +
        rationalPrincipal D.Kt (Additive.ofMul a)
      Z.1 = 0 ∧ (Z ∈ effCone D.Kt ↔ pilotDeficit D ≤ ε) := by
  obtain ⟨n,hn,a,ha⟩ := rational_pilot_section_normal_form D hj
  refine ⟨n,hn,a,fun l ε => ?_⟩
  dsimp only
  rw [nsmul_add,add_right_comm,ha l]
  have hfin : (((0, fun _ => -(n : ℝ) * pilotDeficit D) : ArithDiv D.Kt) +
      n • (ε • rationalPlaceDivisor D.Kt .infinite)).1 = 0 := by
    simp [rationalPlaceDivisor]
  refine ⟨hfin,?_⟩
  rw [mem_effCone,hfin]
  have hi (v : InfinitePlace D.Kt) :
      (((0, fun _ => -(n : ℝ) * pilotDeficit D) : ArithDiv D.Kt) +
          n • (ε • rationalPlaceDivisor D.Kt .infinite)).2 v = n * (ε - pilotDeficit D) := by
    simp [rationalPlaceDivisor,nsmul_eq_mul]
    ring
  simp only [hi, Finsupp.coe_zero,Pi.zero_apply,le_refl,forall_const,true_and]
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hn : (0:ℝ) < n)).trans sub_nonneg

/-- On rational moduli the weak designated-label inequality is equivalent to
an effective divisor on an actual positive power, with one rational scalar,
zero finite part, and no archimedean allowance. -/
theorem variant_iff_rational_pilot_section
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) :
    Corollary312Variant (concreteVariantData D) ↔
      ∃ n : ℕ, 0 < n ∧ ∃ a : ℚˣ, ∀ l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i,
        let Z := n • pilotComparisonDivisor D l + rationalPrincipal D.Kt (Additive.ofMul a)
        Z.1 = 0 ∧ Z ∈ effCone D.Kt := by
  change D.qPilot.lhs ≤ D.rhsData.rhs ↔ _
  rw [← sub_nonpos, ← pilotDeficit_eq]
  constructor
  · intro h
    obtain ⟨n,hn,a,ha⟩ := rational_pilot_section_normal_form D hj
    refine ⟨n,hn,a,fun l => ?_⟩
    dsimp only
    rw [ha l]
    exact ⟨rfl, fun _ => le_rfl, fun _ => mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n)) h⟩
  · rintro ⟨n,hn,a,ha⟩
    let k := InitialThetaData.distinguished (nC D)
    apply pilotDeficit_le_of_pilotSection D k (ε := 0)
    refine ⟨n,hn,Units.map (algebraMap ℚ D.Kt).toMonoidHom a,?_⟩
    rw [zero_smul,add_zero]
    exact (ha k).2

/-- At arbitrarily high rational Legendre points the prescribed comparison has
an effective representative obtained from a single rational scalar, even when
the unmodified q-region fails containment in the designated hull. -/
theorem unbounded_rational_pilot_sections (H : ℝ) :
    ∃ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 ∧ H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          ¬ InHullOfImage D (qRegion D) ∧
            ∃ n : ℕ, 0 < n ∧ ∃ a : ℚˣ, ∀ l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i,
              let Z := n • pilotComparisonDivisor D l + rationalPrincipal D.Kt (Additive.ofMul a)
              Z.1 = 0 ∧ Z ∈ effCone D.Kt := by
  obtain ⟨x,hK,hd,hh,hsel,hall⟩ := unbounded_exact_comparison_without_canonical_containment H
  refine ⟨x,hK,hd,hh,hsel,fun ℓ s => ?_⟩
  obtain ⟨A,hcomp,hfail,_⟩ := hall ℓ s
  have hj := thetaData_rational_j_of_degree_one tripodProviders x hd s.prime
    A.seven A.sl2 A.nondiv A.bad A.core
  exact ⟨A,hfail,(variant_iff_rational_pilot_section _ hj).mp hcomp⟩

end MochizukiABC
