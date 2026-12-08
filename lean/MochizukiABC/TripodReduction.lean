import Iut.MainTheorem
import MochizukiABC.Arithmetic

namespace MochizukiABC

open Iut Iut.Tripod

/-- A pilot comparison on the Legendre curve of a tripod point, for
the auxiliary primes satisfying the small local-order condition (P3) of IUT IV,
Corollary 2.2. The proofs supplied to `thetaDataOf` express the other admissibility
conditions for the concrete datum. -/
def LegendreComparisonAt (P : Corollary312VariantData.{0} → Prop) (x : Pt) : Prop :=
  ∀ (ℓ : ℕ) (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
    (∀ w ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p w = ℓ →
      ((tripodProviders.localData x).hv w : ℝ) < Real.sqrt (tripodProviders.h x)) →
    P (concreteVariantData
      (thetaDataOf tripodProviders x hℓ h7 hsl hP2 hP5 hcore))

/-- The Tate degree of a Legendre datum counts a subset of the nonnegative
local contributions to the height. -/
theorem thetaData_logQ_le_height (P : CurveProviders) (x : Pt) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) :
    (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).qPilot.logQ ≤ P.h x := by
  have hq := (P.curve x).logQ_eq (P.arith x) (P.tate x) hℓ h7 (P.modRep x ℓ hℓ)
    hsl hP2 hP5 hcore
  change (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).qPilot.logQ =
    (P.localData x).heightOther 2 ℓ at hq
  rw [hq]
  change (P.localData x).heightOther 2 ℓ ≤ (P.localData x).height
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun v _ _ => (P.localData x).term_nonneg v)

/-- Exact designated-label comparison on the admissible Legendre data of a point. -/
abbrev LegendreVariantAt := LegendreComparisonAt Corollary312Variant

private noncomputable def legendreInputs (K : CompactlyBounded) (d : ℕ) :
    CurveInputs tripodTheory K d :=
  curveInputs tripodProviders K d (TK := cyclicConst K) ⟨cyclicBoundOdd _ K d⟩
    (coreFiniteness _ K d) northcottHyp torsionDegreeBound_three' torsionDegreeBound_five'
    (legendreHeight _ K) (twoAdicBound _ K) (logCondGe _) (logCondLe _)

/-- The prime-selection window is nonempty on every sufficiently high Legendre point. -/
theorem exists_selectedPrime_eventually (K : CompactlyBounded) (d : ℕ) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      ∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ := by
  let I := (legendreInputs K d).toCorollary22Inputs
  exact ⟨I.threshold chebyshevBoundExplicit, fun x hx hhigh =>
    I.exists_primeSelection ((deg_pos x.1).trans_le hx.2) chebyshevBoundExplicit x hx hhigh.le⟩

/-- The proofs required to construct the concrete initial Θ-datum at a Legendre prime. -/
structure AdmissibleLegendrePrime (x : Pt) {ℓ : ℕ} (hℓ : ℓ.Prime) : Prop where
  seven : 7 ≤ ℓ
  sl2 : ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ),
    A.toGL ∈ (tripodProviders.modRep x ℓ hℓ).rep.range
  nondiv : ∀ w (hw : w ∈ (tripodProviders.curve x).badAll),
    ¬ ℓ ∣ (tripodProviders.tate x).qOrder w hw
  bad : ∃ w ∈ (tripodProviders.curve x).badAll, residueChar w ≠ 2 ∧ residueChar w ≠ ℓ
  core : OrbicurveDataSection.HasCoreUniversally (tripodProviders.curve x).F
    (tripodProviders.curve x).E

private theorem admissibleLegendrePrime_of_conditions (K : CompactlyBounded) (d : ℕ)
    (x : Pt) (hx : x ∈ K.set ∩ ptLE d) (he : x ∉ (legendreInputs K d).excCore) {ℓ : ℕ}
    (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
    (h7 : 7 ≤ ℓ)
    (hP5 : ∃ w ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p w ≠ 2 ∧
      (tripodProviders.localData x).p w ≠ ℓ)
    (hsl : (legendreInputs K d).toCorollary22Inputs.SL2Image x ℓ) :
    AdmissibleLegendrePrime x s.prime := by
  classical
  refine ⟨h7, hsl hx s.prime, ?_, ?_, ?_⟩
  · intro w hw
    have hh := s.nondiv w ((tripodProviders.arith x).badAll_finite.mem_toFinset.mpr hw)
    change ¬ ℓ ∣ (if hw : w ∈ (tripodProviders.curve x).badAll then
      (tripodProviders.tate x).qOrder w hw else 0) at hh
    rwa [dif_pos hw] at hh
  · obtain ⟨w, hw, haway⟩ := hP5
    exact ⟨w, (tripodProviders.arith x).badAll_finite.mem_toFinset.mp hw, haway⟩
  · by_contra hn
    exact he ⟨hx, hn⟩

/-- Every selected prime at a sufficiently high bounded-degree point of a fixed
compact set supplies all proofs required by `thetaDataOf`. The height threshold
includes the heights of the finitely many exceptional core points. -/
theorem selectedPrimeAdmissible_eventually (K : CompactlyBounded) (d : ℕ) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ ℓ
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ),
      AdmissibleLegendrePrime x s.prime := by
  let I := (legendreInputs K d).toCorollary22Inputs
  obtain ⟨E, hE⟩ := (I.excCore_finite.image I.h).bddAbove
  refine ⟨max E (I.threshold chebyshevBoundExplicit), fun x hx hh ℓ s => ?_⟩
  have he : x ∉ I.excCore := fun hc =>
    ((le_max_left _ _).trans_lt hh).not_ge (hE ⟨x, ⟨hc, hx⟩, rfl⟩)
  have b := I.bounds_of_selectedPrime ((deg_pos x.1).trans_le hx.2) chebyshevBoundExplicit x hx
    ((le_max_right _ _).trans hh.le) s
  exact admissibleLegendrePrime_of_conditions K d x hx he s b.seven b.bad b.sl2

/-- At every selected prime, the contribution omitted by removing the places
over `2` and `ℓ` is at most any prescribed positive fraction of the total height
once the height is sufficiently large on a fixed compact set of bounded degree. -/
theorem selectedHeightOther_sublinear (K : CompactlyBounded) (d : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ ℓ,
      Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ →
      tripodProviders.h x ≤ (tripodProviders.localData x).heightOther 2 ℓ + t * tripodProviders.h x := by
  let I := (legendreInputs K d).toCorollary22Inputs
  let δ := deltaBound d
  let Hε := ((60 * δ) ^ 2 * (2 * δ + 4) / (t/2)) ^ 4
  refine ⟨max (max (I.threshold chebyshevBoundExplicit) 1) (max Hε (2 * I.B / t)),
    fun x hx hhigh ℓ s => ?_⟩
  let h := tripodProviders.h x
  have hd : 1 ≤ d := (deg_pos x.1).trans_le hx.2
  have hδ : 1 ≤ δ := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [δ, deltaBound]
    linarith
  have hth := ((le_max_left _ _).trans (le_max_left _ _)).trans hhigh.le
  have b := I.bounds_of_selectedPrime hd chebyshevBoundExplicit x hx hth s
  have hh : 1 ≤ h := ((le_max_right _ _).trans (le_max_left _ _)).trans hhigh.le
  have hε : epsilonE δ h ≤ t/2 := epsilonE_le hδ (half_pos ht)
    (((le_max_left _ _).trans (le_max_right _ _)).trans hhigh.le) hh
  have hB : 2 * I.B ≤ h * t := (div_le_iff₀ ht).mp
    (((le_max_right _ _).trans (le_max_right _ _)).trans hhigh.le)
  let r := Real.sqrt h
  let L := Real.log (2 * δ * h)
  have hr : 0 < r := Real.sqrt_pos.mpr (zero_lt_one.trans_le hh)
  have hrh : r * r = h := Real.mul_self_sqrt (zero_le_one.trans hh)
  have hL : 0 ≤ L := zero_le_one.trans b.log_lower
  have hcoef : 6 ≤ (60*δ)^2 := by nlinarith [sq_nonneg (δ-1)]
  have hlog : 6 * L ≤ (t/2) * r := (mul_le_mul_of_nonneg_right hcoef hL).trans
    ((div_le_iff₀ hr).mp hε)
  have hterm : 6 * (r * L) ≤ (t/2)*h := by
    calc 6 * (r * L) = (6*L)*r := by ring
      _ ≤ ((t/2)*r)*r := mul_le_mul_of_nonneg_right hlog hr.le
      _ = (t/2)*h := by rw [mul_assoc, hrh]
  have hbound : h ≤ (tripodProviders.localData x).heightOther 2 ℓ + I.B + 6*(r*L) := b.height_le
  change h ≤ _ + t*h
  linarith only [hB, hterm, hbound]

/-- The concrete comparison on one prime in the IV selection window. At sufficiently
large height the remaining prime conditions follow from (P1)–(P3) and the Legendre
curve estimates. The finite core-exception set is handled in the height reduction. -/
def SelectedLegendreComparison (P : Corollary312VariantData.{0} → Prop)
    (d : ℕ) (x : Pt) : Prop :=
  ∃ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ),
    ∀ (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      P (concreteVariantData (thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore))

open scoped Classical in
private theorem comparisonDataAtPrime {P : Corollary312VariantData.{0} → Prop}
    (K : CompactlyBounded) (d : ℕ) (x : Pt) (hx : x ∈ K.set ∩ ptLE d)
    (he : x ∉ (legendreInputs K d).excCore) (ℓ : ℕ)
    (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
    (h7 : 7 ≤ ℓ)
    (hP5 : ∃ w ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p w ≠ 2 ∧
      (tripodProviders.localData x).p w ≠ ℓ)
    (hsl : (legendreInputs K d).toCorollary22Inputs.SL2Image x ℓ)
    (hcomp : ∀ hs hP2 hP5 hc, P (concreteVariantData
      (thetaDataOf tripodProviders x s.prime h7 hs hP2 hP5 hc))) :
    ThetaDataAtPrime P (legendreInputs K d).toCorollary22Inputs x hx ℓ := by
  let CI := legendreInputs K d
  have hp := s.prime
  obtain ⟨_, hsl', hP2', hP5', hcore⟩ :=
    admissibleLegendrePrime_of_conditions K d x hx he s h7 hP5 hsl
  let D := thetaDataOf tripodProviders x hp h7 hsl' hP2' hP5' hcore
  have TA : TowerArithmetic D := towerArithmetic_of_towerLocalHyp _ x hp h7 hsl'
    hP2' hP5' hcore (towerLocalHyp _) torsionDegreeBound_three' torsionDegreeBound_five'
  exact ⟨concreteVariantData D, D.invariants, hcomp _ hP2' hP5' hcore,
    TA.certificate h7, ⟨TA.localEstimate⟩, rfl, CI.dmod_le x hx,
    (tripodProviders.curve x).logQ_eq (tripodProviders.arith x) (tripodProviders.tate x)
      hp h7 (tripodProviders.modRep x ℓ hp) hsl' hP2' hP5' hcore,
    CI.logDiff_eq x hx, CI.logCond_ge x hx ℓ hp h7, CI.logCond_le x hx ℓ hp h7⟩

/-- Absorb the pointwise pilot error into the exponent of the height bound. -/
private theorem absorb_height_error {u Y B ε : ℝ} (hε : 0 < ε)
    (h : u / 6 ≤ (1 + ε / 2) * Y + B + 40 * ((ε / (480 * (1 + ε))) * u)) :
    u / 6 ≤ (1 + ε) * Y + B * (1 + ε) / (1 + ε / 2) := by
  have h1 : 0 < 1 + ε := by linarith
  have h2 : 0 < 1 + ε / 2 := by linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ h2]
  field_simp [h1.ne'] at h
  linarith only [h]

/-- The compact bounded-degree tripod height inequality follows when for every tolerance `t > 0` all sufficiently high
points admit a single auxiliary prime for which the pilot error is at most
`t · h · (ℓ+9)`. The threshold may depend on the compact set, degree and tolerance. -/
theorem statementII_of_sublinear_selectedPilotError
    (h : ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        SelectedLegendreComparison (PilotComparisonWithError (t * tripodProviders.h x)) d x) :
    tripodTheory.StatementII := by
  apply statementII_of_eventualHeightBound (fun K d => (legendreInputs K d).toCorollary22Inputs)
  intro K d hd ε hε
  let I := (legendreInputs K d).toCorollary22Inputs
  let t := ε / (480 * (1 + ε))
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨H, good⟩ := h K d t ht
  let δ := deltaBound d
  have hδ : 1 ≤ δ := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [δ, deltaBound]
    linarith only [hd']
  let Hε := ((60 * δ) ^ 2 * (2 * δ + 4) / (ε / 2)) ^ 4
  let B := 40 * primeCountingBoundExplicit.η + I.B / 3
  refine ⟨max (max H (I.threshold chebyshevBoundExplicit)) (max Hε 1),
    B * (1 + ε) / (1 + ε / 2), fun x hx he hxH => ?_⟩
  have hhi : H < I.h x := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hxH
  have hth : I.threshold chebyshevBoundExplicit ≤ I.h x :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hxH.le
  have hone : 1 ≤ I.h x := ((le_max_right _ _).trans (le_max_right _ _)).trans hxH.le
  have hsmall : epsilonE δ (I.h x) ≤ ε / 2 :=
    epsilonE_le hδ (half_pos hε) (((le_max_left _ _).trans (le_max_right _ _)).trans hxH.le) hone
  obtain ⟨ℓ, s, hℓ⟩ := good x hx hhi
  have hκ : 0 ≤ t * I.h x := mul_nonneg ht.le (zero_le_one.trans hone)
  obtain ⟨hc2, _, hnn⟩ := I.c2_of_selectedPrime.{0} hd chebyshevBoundExplicit
    primeCountingBoundExplicit hκ x hx hth ⟨ℓ, s, fun h7 hP5 hsl =>
      comparisonDataAtPrime K d x hx he ℓ s h7 hP5 hsl (hℓ h7)⟩
  have hcoef := mul_le_mul_of_nonneg_right (add_le_add_right hsmall 1) hnn
  apply absorb_height_error hε
  change I.h x / 6 ≤ (1 + ε / 2) * _ + B + 40 * (t * I.h x)
  dsimp only [B, δ] at *
  linarith only [hc2, hcoef]

/-- The sublinear comparison on one auxiliary prime implies classical ABC. -/
theorem abc_of_sublinear_selectedPilotError
    (h : ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        SelectedLegendreComparison (PilotComparisonWithError (t * tripodProviders.h x)) d x) :
    ABC := abc_iff_classical.mpr
      (classicalABC_of_statementI (statementI_of_statementII (statementII_of_sublinear_selectedPilotError h)))

/-- Classical ABC follows if the Legendre pilot comparisons have additive error
at most `κ(ℓ+9)` on all points above height `H`. Both `κ` and `H` may depend
on the compact set and the degree bound. -/
theorem abc_of_eventual_legendreComparisonWithError
    (h : ∀ (K : CompactlyBounded) (d : ℕ), ∃ H κ : ℝ, 0 ≤ κ ∧
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        LegendreComparisonAt (PilotComparisonWithError κ) x) : ABC := by
  apply abc_of_sublinear_selectedPilotError
  intro K d t ht
  obtain ⟨H, κ, hκ, hcomp⟩ := h K d
  let I := (legendreInputs K d).toCorollary22Inputs
  refine ⟨max (max H (κ / t)) (I.threshold chebyshevBoundExplicit), fun x hx hhigh => ?_⟩
  have hH : H < tripodProviders.h x :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hhigh
  have hle : κ ≤ t * tripodProviders.h x := by
    rw [mul_comm, ← div_le_iff₀ ht]
    exact ((le_max_right _ _).trans (le_max_left _ _)).trans hhigh.le
  have hd : 1 ≤ d := (deg_pos x.1).trans_le hx.2
  obtain ⟨ℓ, s⟩ := I.exists_primeSelection hd chebyshevBoundExplicit x hx
    ((le_max_right _ _).trans hhigh.le)
  refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hc => ?_⟩
  have h₁ := hcomp x hx hH ℓ s.prime h7 hsl hP2 hP5 hc s.small
  apply h₁.trans
  exact add_le_add_right (mul_le_mul_of_nonneg_right hle (by positivity)) _

/-- A fixed additive error on genuine data is enough for classical ABC. -/
theorem abc_of_boundedPilotError (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ D : InitialThetaData.{0}, D.qPilot.lhs ≤ D.rhsData.rhs + C) : ABC := by
  apply abc_of_eventual_legendreComparisonWithError
  intro K d
  refine ⟨0, C, hC, ?_⟩
  intro x _ _ ℓ hp h7 hsl hP2 hP5 hcore _
  let D := thetaDataOf tripodProviders x hp h7 hsl hP2 hP5 hcore
  change D.qPilot.lhs ≤ D.rhsData.rhs + C * ((ℓ : ℝ) + 9)
  exact (h D).trans (add_le_add_right
    (le_mul_of_one_le_right hC (by linarith only [Nat.cast_nonneg (α := ℝ) ℓ])) _)

/-- For classical ABC it suffices to prove the designated-label comparison on the
Legendre family above a height cutoff that may depend on the compact set and the
degree bound. The auxiliary primes are restricted by the conditions of Corollary 2.2. -/
theorem abc_of_eventual_legendreVariant
    (h : ∀ (K : CompactlyBounded) (d : ℕ), ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → LegendreVariantAt x) : ABC := by
  apply abc_of_eventual_legendreComparisonWithError
  intro K d
  obtain ⟨H, hH⟩ := h K d
  refine ⟨H, 0, le_refl _, ?_⟩
  intro x hx hhigh ℓ hp h7 hsl hP2 hP5 hcore hP3
  exact (pilotComparisonWithError_zero _).2
    (hH x hx hhigh ℓ hp h7 hsl hP2 hP5 hcore hP3)

end MochizukiABC
