import MochizukiABC.DivisorEffectivity
import MochizukiABC.PacketDivisor
import MochizukiABC.PilotDeficit

namespace MochizukiABC

open Iut Iut.Wall Iut.Frobenioid Iut.Tripod NumberField CategoryTheory

variable (D : InitialThetaData.{0}) (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i)

/-- The difference of the q-pilot object and the object obtained from the actual
packets of the designated theta image hull, with their prescribed local coefficients. -/
noncomputable def pilotComparisonDivisor : ArithDiv D.Kt :=
  (qPilotObj D).α - (packetDivisorObj D (hullOf D (thetaImage D l))).α

/-- The normalized degree of the comparison is the signed surplus in the packet inequality. -/
theorem degree_pilotComparisonDivisor :
    degArith D.Kt (pilotComparisonDivisor D l) =
      (-pilotDeficit D) * Module.finrank ℚ D.Kt := by
  have hd := (LocalTheory.finrank_pos D.Kt).ne'
  have hq := degreeNorm_qPilotObj D
  have hθ := degreeNorm_packetDivisorObj_hull_thetaImage D l
  unfold GlobalRealified.degreeNorm GlobalRealified.degree at hq hθ
  rw [div_eq_iff hd] at hq hθ
  rw [pilotComparisonDivisor, map_sub, hq, hθ, pilotDeficit_eq]
  change D.qPilot.absLogQ * _ - (-D.rhsData.rhs) * _ = -(-D.qPilot.absLogQ - D.rhsData.rhs) * _
  ring

/-- A degree-one arrow between these particular objects is equivalent to the
designated-label comparison for the datum. -/
theorem variant_iff_pilot_hom :
    Corollary312Variant (concreteVariantData D) ↔
      ∃ f : packetDivisorObj D (hullOf D (thetaImage D l)) ⟶ qPilotObj D, f.deg = 1 := by
  rw [exists_degreeOne_hom_iff, degreeNorm_packetDivisorObj_hull_thetaImage, degreeNorm_qPilotObj,
    WallEquiv.variant_iff_le_rhs]
  constructor <;> intro h <;> linarith only [h]

/-- A section on a positive power after adding the same archimedean allowance
at every infinite place. The section is a single element of the global torsion field. -/
def HasPilotSection (ε : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a : D.Ktˣ, n • (pilotComparisonDivisor D l +
    ε • rationalPlaceDivisor D.Kt .infinite) + classicalPrincipal D.Kt (Additive.ofMul a) ∈
      effCone D.Kt

/-- The section condition on one proposed field element, written as finite-place
orders and bounds on its individual archimedean absolute values. -/
theorem pilot_section_effective_iff_local (ε : ℝ) (n : ℕ) (a : D.Ktˣ) :
    let U := hullOf D (thetaImage D l)
    n • (pilotComparisonDivisor D l + ε • rationalPlaceDivisor D.Kt .infinite) +
        classicalPrincipal D.Kt (Additive.ofMul a) ∈ effCone D.Kt ↔
      (∀ w : FinitePlace D.Kt, 0 ≤ (ordZ a w : ℝ) + n *
        ((Arakelov.qPilotBundle D).ord w + packetMean D U (.finite ⟨residueChar w, residueChar_prime w⟩) *
          ((ramIdx D.Kt w : ℝ) / Real.log (residueChar w)))) ∧
      ∀ v : InfinitePlace D.Kt, Real.log (v (a : D.Kt)) ≤ n * (packetMean D U .infinite + ε) := by
  let U := hullOf D (thetaImage D l)
  have hf (w : FinitePlace D.Kt) :
      (pilotComparisonDivisor D l).1 w = (Arakelov.qPilotBundle D).ord w +
        packetMean D U (.finite ⟨residueChar w,residueChar_prime w⟩) *
          ((ramIdx D.Kt w : ℝ) / Real.log (residueChar w)) := by
    change ((Arakelov.qPilotBundle D).ord w : ℝ) - (packetDivisor D U).1 w = _
    rw [packetDivisor_finite]
    ring
  have hi (v : InfinitePlace D.Kt) : (pilotComparisonDivisor D l).2 v =
      packetMean D U .infinite := by
    change -Real.log 1 - (packetDivisor D U).2 v = _
    rw [Real.log_one,packetDivisor_infinite]
    ring
  have hf' (w : FinitePlace D.Kt) : (classicalPrincipal D.Kt (Additive.ofMul a)).1 w =
      (ordZ a w : ℝ) := castDiv_fst _ _
  have hi' (v : InfinitePlace D.Kt) : (classicalPrincipal D.Kt (Additive.ofMul a)).2 v =
      -Real.log (v (a : D.Kt)) := rfl
  rw [mem_effCone]
  apply and_congr
  · apply forall_congr'
    intro w
    simp only [Prod.fst_add,Prod.smul_fst,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,
      smul_eq_mul,hf,hf',rationalPlaceDivisor,Finsupp.coe_zero,Pi.zero_apply,mul_zero,add_zero]
    rw [add_comm]
  · apply forall_congr'
    intro v
    simp only [Prod.snd_add,Prod.smul_snd,Pi.add_apply,nsmul_eq_mul,hi',rationalPlaceDivisor]
    change 0 ≤ (n:ℝ) * ((pilotComparisonDivisor D l).2 v + ε * 1) + -Real.log (v (a : D.Kt)) ↔ _
    rw [hi,mul_one, ← sub_eq_add_neg, sub_nonneg]

private theorem degree_pilot_add_allowance (ε : ℝ) :
    degArith D.Kt (pilotComparisonDivisor D l + ε • rationalPlaceDivisor D.Kt .infinite) =
      (ε - pilotDeficit D) * Module.finrank ℚ D.Kt := by
  rw [map_add, degree_pilotComparisonDivisor, map_smul, degArith_rationalPlaceDivisor, smul_eq_mul]
  ring

/-- A section with allowance ε forces the pilot deficit to be at most ε. -/
theorem pilotDeficit_le_of_pilotSection {ε : ℝ} (h : HasPilotSection D l ε) :
    pilotDeficit D ≤ ε := by
  obtain ⟨n,hn,a,ha⟩ := h
  have hdeg := degArith_nonneg ha
  have hpr : degArith D.Kt (classicalPrincipal D.Kt (Additive.ofMul a)) = 0 := by
    change degArith D.Kt (castDiv D.Kt (divZ D.Kt (Additive.ofMul a))) = 0
    rw [castDiv_divZ]
    exact degArith_ratFun (divOf_mem _)
  rw [map_add, map_nsmul, nsmul_eq_mul, degree_pilot_add_allowance, hpr, add_zero] at hdeg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_right hdeg (by exact_mod_cast hn)) (LocalTheory.finrank_pos D.Kt))

/-- Any allowance strictly exceeding the deficit permits a genuine global section. -/
theorem pilotSection_of_pilotDeficit_lt {ε : ℝ} (h : pilotDeficit D < ε) :
    HasPilotSection D l ε := by
  obtain ⟨N,hN⟩ := eventually_strict_classical_section
    (show 0 < degArith D.Kt (pilotComparisonDivisor D l + ε • rationalPlaceDivisor D.Kt .infinite) by
      rw [degree_pilot_add_allowance]
      exact mul_pos (sub_pos.mpr h) (LocalTheory.finrank_pos D.Kt))
  obtain ⟨a,ha,-⟩ := hN (N+1) (Nat.le_succ N)
  exact ⟨N+1, Nat.succ_pos N, a.toMul, ha⟩

/-- The weak packet inequality is equivalent to the existence of a global section
for each positive archimedean allowance, always on the prescribed divisor. -/
theorem variant_iff_pilot_sections :
    Corollary312Variant (concreteVariantData D) ↔
      ∀ ε : ℝ, 0 < ε → HasPilotSection D l ε := by
  change D.qPilot.lhs ≤ D.rhsData.rhs ↔ _
  rw [← sub_nonpos, ← pilotDeficit_eq]
  constructor
  · exact fun hb ε hε => pilotSection_of_pilotDeficit_lt D l (hb.trans_lt hε)
  · intro h
    by_contra! hpos
    have hb := pilotDeficit_le_of_pilotSection D l (h _ (half_pos hpos))
    linarith

/-- With strict surplus no allowance is required. Every sufficiently large power
has a global section effective at all finite places and strict at all infinite places. -/
theorem strict_pilot_sections_of_surplus (h : D.qPilot.lhs < D.rhsData.rhs) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : D.Ktˣ,
      n • pilotComparisonDivisor D l + classicalPrincipal D.Kt (Additive.ofMul a) ∈ effCone D.Kt ∧
      ∀ v, 0 < (n • pilotComparisonDivisor D l + classicalPrincipal D.Kt (Additive.ofMul a)).2 v := by
  have hneg : pilotDeficit D < 0 := by rw [pilotDeficit_eq]; exact sub_neg.mpr h
  obtain ⟨N,hN⟩ := eventually_strict_classical_section (show 0 < degArith D.Kt (pilotComparisonDivisor D l) by
    rw [degree_pilotComparisonDivisor]
    exact mul_pos (neg_pos.mpr hneg) (LocalTheory.finrank_pos D.Kt))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨a,ha,ha'⟩ := hN n hn
  exact ⟨a.toMul,ha,ha'⟩

/-- For the uniform variant it suffices that one choice of designated labels on
each genuine datum admit a section for arbitrarily small positive allowances. -/
theorem abc_of_pilot_sections
    (h : ∀ D : InitialThetaData.{0}, ∃ l, ∀ ε : ℝ, 0 < ε → HasPilotSection D l ε) : ABC := by
  apply abc_iff_classical.mpr
  apply Iut.classicalABC_of_variant
  intro D
  obtain ⟨l,hl⟩ := h D
  exact (variant_iff_pilot_sections D l).mpr hl

/-- On the bounded-degree Legendre family one selected prime and one positive
tensor power suffice. The allowance per power is relative to h(ℓ+9). -/
def SublinearSelectedPilotSections : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      SelectedLegendreComparison (fun X => ∃ l,
        HasPilotSection X.data l (t * tripodProviders.h x * ((X.ℓ : ℝ) + 9))) d x

/-- The selected-prime section problem has exactly the same strength as the
sublinear packet deficit. A smaller tolerance supplies strict room in the converse. -/
theorem sublinearSelectedPilotSections_iff :
    SublinearSelectedPilotSections ↔ SublinearPilotDeficit := by
  constructor
  · intro h K d t ht
    obtain ⟨H,hH⟩ := h K d t ht
    refine ⟨H,fun x hx hh => ?_⟩
    obtain ⟨ℓ,s,hs⟩ := hH x hx hh
    refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
    obtain ⟨l,hl⟩ := hs h7 hsl hP2 hP5 hcore
    exact pilotDeficit_le_of_pilotSection _ l hl
  · intro h K d t ht
    obtain ⟨H,hH⟩ := h K d (t/2) (half_pos ht)
    refine ⟨max H 0,fun x hx hh => ?_⟩
    obtain ⟨ℓ,s,hs⟩ := hH x hx ((le_max_left _ _).trans_lt hh)
    refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
    let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    let l := InitialThetaData.distinguished (nC D)
    refine ⟨l,pilotSection_of_pilotDeficit_lt D l ((hs h7 hsl hP2 hP5 hcore).trans_lt ?_)⟩
    have hpos : 0 < tripodProviders.h x := (le_max_right _ _).trans_lt hh
    change t/2 * tripodProviders.h x * ((ℓ:ℝ)+9) < t * tripodProviders.h x * ((ℓ:ℝ)+9)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (half_lt_self ht) hpos) (by positivity)

theorem abc_of_sublinear_selectedPilotSections (h : SublinearSelectedPilotSections) : ABC :=
  abc_of_sublinear_selectedPilotDeficit (sublinearSelectedPilotSections_iff.mp h)

end MochizukiABC
