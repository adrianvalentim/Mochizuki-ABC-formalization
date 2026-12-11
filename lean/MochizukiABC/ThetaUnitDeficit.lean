import MochizukiABC.ZeroLabelHull
import MochizukiABC.HeightComparison

/-! Effect of the unit indeterminacy on the signed designated-label estimate.
At each marked completion and square label, pool all permitted representatives
before (Ind2) and the holomorphic hull. The representative family may vary with
the label and may include every norm-one unit in that completion. -/

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall Iut.WallEquiv Iut.LocalConstruct NumberField
open LocalTheory (Fiber tuple tupleWeight sectPlace tuple_finite tuple_isOver leastHull leastHull_mono
  leastHull_admissible leastHull_units_smul shell_admissible weight weight_sum_one)
open scoped Classical Pointwise
noncomputable section

variable (D : InitialThetaData.{0})

/-- Possible local representatives of the multipliers at each nonzero label.
Away from the marking there is just the original multiplier. -/
structure MarkedUnitChoices where
  choices : Fin (nC D) → (w : FinitePlace D.Kt) → Set (completionAt D.Kt w)
  identity : ∀ i w, 1 ∈ choices i w
  norm_one : ∀ i w u, u ∈ choices i w → ‖u‖ = 1
  unmarked : ∀ i w, ¬ IsBadK D w → choices i w = {1}

/-- The finite ambiguity in IUT II, Remark 2.5.1, at each marked place. -/
def thetaTorsionChoices : MarkedUnitChoices D where
  choices _ w := if IsBadK D w then {u | u^(2*D.ℓ) = 1} else {1}
  identity _ _ := by split <;> simp
  norm_one _ _ u hu := by
    split at hu
    · exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨2*D.ℓ, Nat.mul_pos (by decide) D.prime.ℓ_prime.pos, hu⟩).norm_eq_one
    · obtain rfl := Set.mem_singleton_iff.mp hu
      exact norm_one
  unmarked _ _ h := if_neg h

section Packet
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable {p : Nat.Primes} {C : ι → Place K} {j : ι} {w : FinitePlace K} (hw : C j = .finite w)
variable (x : completionAt K w)
local notation "ιw" => incl p C j w hw
local notation "W" => tensorLogShell p C

private theorem orbit_one_branch : unitOrbitPacket (p := p) hw x {1} =
    ⋃ φ ∈ tensorAut p C, φ '' (ιw x • W) := by simp [unitOrbitPacket]

private theorem unitOrbitPacket_mono {U U' : Set (completionAt K w)} (h : U ⊆ U') :
    unitOrbitPacket (p := p) hw x U ⊆ unitOrbitPacket hw x U' :=
  Set.iUnion₂_mono' fun u hu => ⟨u,h hu,subset_rfl⟩

/-- With moderate absolute ramification, allowing every norm-one
representative gives the same raw packet even at a nonzero label. -/
theorem unitOrbitPacket_moderate (hc : ∀ k, IsOver K p (C k)) (U : Set (completionAt K w))
    (h1 : 1 ∈ U) (hu : ∀ u ∈ U, ‖u‖ = 1) (he : ramIdx K w ≤ (p:ℕ)-2) :
    unitOrbitPacket (p := p) hw x U = ⋃ φ ∈ tensorAut p C, φ '' (ιw x • W) := by
  have stable := (zeroLabel_pooled_eq_iff hw U h1).mp (zeroLabel_pooled_moderate hw hc U h1 hu he)
  apply Set.Subset.antisymm _ ((orbit_one_branch (p := p) hw x).ge.trans
    (unitOrbitPacket_mono hw x (Set.singleton_subset_iff.mpr h1)))
  apply Set.iUnion₂_subset
  intro u h
  apply Set.iUnion₂_mono
  intro φ _
  apply Set.image_mono
  rw [mul_comm u x,map_mul,mul_smul]
  exact Set.smul_set_mono (stable u h)

end Packet

section Tuple
variable (U : MarkedUnitChoices D) (i : Fin (nC D)) (p : Nat.Primes)
variable (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (RationalPlace.finite p))
local notation "l" => InitialThetaData.distinguished (nC D) i
local notation "w" => sectPlace D.placeSect (c l)
local notation "C" => tuple D.placeSect (RationalPlace.finite p) c
local notation "T" => Tensor D.Kt (RationalPlace.finite p) C
local notation "W" => tensorLogShell p C
local notation "H" => leastHull (RationalPlace.finite p) C
local notation "V" => componentVol (RationalPlace.finite p) C
local notation "x" => D.qroot w ^ (i.val+1)^2
local notation "S" => unitOrbitPacket (p := p) (tuple_finite D.placeSect c l) x (U.choices i w)
local notation "S₀" => D.thetaFinite (nC D) i p c

/-- Extra normalized log-volume over the original designated hull. -/
def unitPacketExtra : ℝ := V (H S) - V (H S₀)

private theorem original_subset_unitOrbit : S₀ ⊆ S := by
  have heq : S₀ = unitOrbitPacket (p := p) (tuple_finite D.placeSect c l) x {1} :=
    (D.thetaFinite_eq _ i p c).trans (orbit_one_branch (p := p) (tuple_finite D.placeSect c l) x).symm
  exact heq.le.trans (unitOrbitPacket_mono _ _ (Set.singleton_subset_iff.mpr (U.identity i w)))

theorem unitPacketExtra_nonneg : 0 ≤ unitPacketExtra D U i p c := by
  have hS := unitOrbitPacket_admissible (tuple_finite D.placeSect c l) (tuple_isOver D.placeSect p c)
    (pow_ne_zero ((i.val+1)^2) (D.qroot_ne_zero w)) _ ⟨1,U.identity i w⟩ (U.norm_one i w)
  have hS₀ := D.thetaComponentOn_admissible _ i _ (InitialThetaData.ivLabels_nonempty _ i) (RationalPlace.finite p) c
  exact sub_nonneg.mpr (componentVol_le_of_subset (leastHull_mono (original_subset_unitOrbit D U i p c) hS)
    (admissible_haar_pos (leastHull_admissible hS₀)) (admissible_haar_lt_top (leastHull_admissible hS)))

theorem unitPacketExtra_unmarked (good : ¬ IsBadK D w) : unitPacketExtra D U i p c = 0 := by
  have heq : S = S₀ := by
    rw [U.unmarked i w good]
    exact (orbit_one_branch (p := p) (tuple_finite D.placeSect c l) x).trans (D.thetaFinite_eq _ i p c).symm
  exact sub_eq_zero.mpr (congrArg (fun X => V (H X)) heq)

/-- Even joint pooling uses at most the original shell-width budget for
(Ind2). Subtracting the gain already present bounds the new contribution. -/
theorem unitPacketExtra_add_ind2Term_le :
    unitPacketExtra D U i p c + ind2Term D i p c ≤
      (thetaOrder D i w - ⌊thetaOrder D i w -
        (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋) * Real.log p := by
  let o := thetaOrder D i w
  let m := ⌊o - (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋
  let a := primeUnit p C ^ m
  have hc := tuple_isOver D.placeSect p c
  have hx := pow_ne_zero ((i.val+1)^2) (D.qroot_ne_zero w)
  have hS := unitOrbitPacket_admissible (tuple_finite D.placeSect c l) hc hx _ ⟨1,U.identity i w⟩ (U.norm_one i w)
  have hs := shell_admissible (K := D.Kt) p C
  have hscaled := units_smul_mem_admissible a.isUnit hs
  have houter := unitOrbitPacket_subset (tuple_finite D.placeSect c l) hc hx _ (U.norm_one i w)
  have hscalar : algebraMap ℚ_[p] T (((p:ℕ):ℚ_[p])^m) = (a:T) := by
    rw [← incl_padicEmb hc l, map_zpow₀, map_natCast]
    exact incl_natCast_prime_zpow _ _ _ _
  have hsub : S ⊆ (a:T) • W := by
    apply houter.trans
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,hy,(congrArg (· * y) hscalar).symm.trans (Algebra.smul_def _ y).symm⟩
  have hle := componentVol_le_of_subset (leastHull_mono hsub hscaled)
    (admissible_haar_pos (leastHull_admissible hS)) (admissible_haar_lt_top (leastHull_admissible hscaled))
  have hH := leastHull_admissible hs
  rw [leastHull_units_smul a.isUnit hs,componentVol_units_smul a.isUnit
    (admissible_haar_pos hH) (admissible_haar_lt_top hH)] at hle
  have ha : V ((a:T) • integral p C) = -(m:ℝ)*Real.log p := by
    rw [componentVol_units_smul_integral,show a = primeUnit p C ^ m from rfl,log_unitModulus_zpow,
      log_unitModulus_primeUnit hc]
    have hd : (0:ℝ) < Module.finrank ℚ_[p] T := by exact_mod_cast finrank_tensor_finite_pos p hc
    field_simp
  have hv := Wall.componentVol_scaleElt D i p c
  have ho : o = ((i.val+1:ℕ):ℝ)^2 * ordp D.Kt w (D.qroot w) := by
    unfold o thetaOrder
    rw [LocalTheory.ordp_pow D.Kt _ _ (D.qroot_ne_zero _)]
    push_cast
    ring
  change V (_ • integral p C) = -(((i.val+1:ℕ):ℝ)^2 * ordp D.Kt w (D.qroot w)) * _ at hv
  rw [← ho] at hv
  change V (H S) ≤ V ((a:T) • integral p C) + V (H W) at hle
  rw [ha] at hle
  change V (H S) - V (H S₀) + (V (H S₀) - V (D.scaleElt _ i p c • H W)) ≤ (o-m)*Real.log p
  rw [componentVol_units_smul (D.isUnit_scaleElt _ i p c) (admissible_haar_pos hH) (admissible_haar_lt_top hH)]
  change V (H S) - _ + (_ - (V (_ • integral p C) + _)) ≤ _
  rw [hv]
  linarith only [hle]

/-- At moderate ramification even the full unit group can contribute no
additional degree beyond the designated (Ind2) hull. -/
theorem unitPacketExtra_moderate (he : ramIdx D.Kt w ≤ (p:ℕ)-2) : unitPacketExtra D U i p c = 0 := by
  have heq : S = S₀ := (unitOrbitPacket_moderate (tuple_finite D.placeSect c l) x
    (tuple_isOver D.placeSect p c) _ (U.identity i w) (U.norm_one i w) he).trans (D.thetaFinite_eq _ i p c).symm
  exact sub_eq_zero.mpr (congrArg (fun X => V (H X)) heq)

end Tuple

/-- Change in the global designated reading. Each finite packet uses its
usual tuple weight and each capsule its usual procession weight. The
archimedean reading and the packets outside the marked primes agree. -/
def thetaUnitExtra (U : MarkedUnitChoices D) : ℝ :=
  (∑ i : Fin (nC D), ∑ p ∈ D.badChars.subtype Nat.Prime,
    ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (RationalPlace.finite p),
      tupleWeight (RationalPlace.finite p) c * unitPacketExtra D U i p c) / nC D

private theorem unitWeight_nonneg {ι : Type} [Fintype ι]
    {p : Nat.Primes} (c : ι → Fiber D.Fmod (RationalPlace.finite p)) : 0 ≤ tupleWeight (RationalPlace.finite p) c :=
  (Finset.prod_pos fun j _ => LocalTheory.weight_pos D.Fmod _ (c j)).le

theorem thetaUnitExtra_nonneg (U : MarkedUnitChoices D) : 0 ≤ thetaUnitExtra D U := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (unitWeight_nonneg D c) (unitPacketExtra_nonneg D U i p c)

/-- The previous global (Ind2) budget bounds the *combined* gain, including
choosing the local unit independently before applying any automorphism. -/
theorem thetaUnitExtra_add_gain_le (U : MarkedUnitChoices D) :
    thetaUnitExtra D U + processionOrbitGain D ≤ orbitGainBound D := by
  let width (p : Nat.Primes) (v : Fiber D.Fmod (RationalPlace.finite p)) :=
    (1 + (logLatticeA p (ramIdx D.Kt (sectPlace D.placeSect v)) +
      logLatticeB p (ramIdx D.Kt (sectPlace D.placeSect v)))) * Real.log p
  let extra (i : Fin (nC D)) (p : Nat.Primes) (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (RationalPlace.finite p)) :=
    unitPacketExtra D U i p c
  let gain (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (RationalPlace.finite p)) :=
    placeOrbitGain p (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v) ^ (i.val+1)^2)
  have localBound (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (RationalPlace.finite p)) :
      let k := InitialThetaData.distinguished (nC D) i
      extra i p c + gain i p (c k) ≤ width p (c k) := by
    intro k
    have h := unitPacketExtra_add_ind2Term_le D U i p c
    rw [ind2Term_eq_placeOrbitGain] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    apply le_of_lt
    linarith only [Int.sub_one_lt_floor (thetaOrder D i (sectPlace D.placeSect (c k)) -
      (logLatticeA p (ramIdx D.Kt (sectPlace D.placeSect (c k))) +
       logLatticeB p (ramIdx D.Kt (sectPlace D.placeSect (c k)))))]
  have atPrime (i : Fin (nC D)) (p : Nat.Primes) :
      (∑ c, tupleWeight (RationalPlace.finite p) c * extra i p c) +
        (∑ v, weight D.Fmod (RationalPlace.finite p) v * gain i p v) ≤
          ∑ v, weight D.Fmod (RationalPlace.finite p) v * width p v := by
    let k := InitialThetaData.distinguished (nC D) i
    rw [← sum_prod_tuple_mul_coord (weight D.Fmod (RationalPlace.finite p)) (weight_sum_one _ _) (gain i p) k,
        ← sum_prod_tuple_mul_coord (weight D.Fmod (RationalPlace.finite p)) (weight_sum_one _ _) (width p) k,
        ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    exact (mul_add (tupleWeight (RationalPlace.finite p) c) _ _).ge.trans
      (mul_le_mul_of_nonneg_left (localBound i p c) (unitWeight_nonneg D c))
  unfold thetaUnitExtra processionOrbitGain
  rw [← add_div,← Finset.sum_add_distrib,div_le_iff₀ (by exact_mod_cast nC_pos D : (0:ℝ) < nC D)]
  calc
    _ ≤ ∑ _i : Fin (nC D), orbitGainBound D := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ => atPrime i p
    _ = _ := by simp [mul_comm]

/-- Signed shortfall when each marked multiplier is allowed to range
over its independent representative set before (Ind2). -/
def unitPilotDeficit (U : MarkedUnitChoices D) : ℝ := D.qPilot.lhs - (D.rhsData.rhs + thetaUnitExtra D U)

/-- A fixed-datum failure exceeding the remaining budget rules out every
choice of representatives supported at the marked places. -/
theorem all_unitComparisons_fail_of_shortfall
    (h : orbitGainBound D - processionOrbitGain D < pilotDeficit D) (U : MarkedUnitChoices D) :
    D.rhsData.rhs + thetaUnitExtra D U < D.qPilot.lhs := by
  rw [pilotDeficit_eq] at h
  linarith only [h,thetaUnitExtra_add_gain_le D U]

/-- The height-scaled error is required at one admissible auxiliary prime
at each sufficiently high bounded-degree point, for the given unit choices. -/
def SublinearUnitPilotDeficit (U : (X : InitialThetaData.{0}) → MarkedUnitChoices X) : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      SelectedLegendreComparison (fun X => unitPilotDeficit X.data (U X.data) ≤
        t * tripodProviders.h x * ((X.ℓ:ℝ) + 9)) d x

/-- This enlargement leaves the uniform arithmetic question exactly as strong
as the bounded-degree tripod height inequality. This includes ambiguity by
all roots of unity of order dividing 2ℓ in the selected completions. -/
theorem sublinearUnitPilotDeficit_iff_statementII (U : (X : InitialThetaData.{0}) → MarkedUnitChoices X) :
    SublinearUnitPilotDeficit U ↔ tripodTheory.StatementII := by
  rw [← sublinearPilotDeficit_iff_statementII]
  constructor
  · intro h K d t ht
    obtain ⟨H,hH⟩ := h K d (t/2) (half_pos ht)
    obtain ⟨L,hL⟩ := orbitGainBound_sublinear_selected d (half_pos ht)
    refine ⟨max H L, fun x hx hh => ?_⟩
    obtain ⟨ℓ,s,hs⟩ := hH x hx ((le_max_left _ _).trans_lt hh)
    refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
    let X := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    have hb := hs h7 hsl hP2 hP5 hcore
    have hg := hL x hx.2 ((le_max_right _ _).trans_lt hh) ℓ s h7 hsl hP2 hP5 hcore
    have hgain := gap_nonneg X
    rw [gap_eq_processionOrbitGain] at hgain
    have bound := thetaUnitExtra_add_gain_le X (U X)
    change unitPilotDeficit X (U X) ≤ (t/2)*tripodProviders.h x*((ℓ:ℝ)+9) at hb
    change orbitGainBound X ≤ _ at hg
    change pilotDeficit X ≤ t*tripodProviders.h x*((ℓ:ℝ)+9)
    rw [pilotDeficit_eq]
    unfold unitPilotDeficit at hb
    linarith only [hb,hgain,bound,hg]
  · intro h K d t ht
    obtain ⟨H,hH⟩ := h K d t ht
    refine ⟨H,fun x hx hh => ?_⟩
    obtain ⟨ℓ,s,hs⟩ := hH x hx hh
    refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
    let X := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    have hb := hs h7 hsl hP2 hP5 hcore
    change pilotDeficit X ≤ _ at hb
    rw [pilotDeficit_eq] at hb
    change unitPilotDeficit X (U X) ≤ _
    unfold unitPilotDeficit
    linarith only [hb,thetaUnitExtra_nonneg X (U X)]

/-- An exact signed comparison with all finite torsion representatives pooled
would already imply the bounded-degree estimate and classical rational abc. -/
theorem abc_of_torsionUnitComparison
    (h : ∀ X : InitialThetaData.{0}, X.qPilot.lhs ≤ X.rhsData.rhs + thetaUnitExtra X (thetaTorsionChoices X)) :
    tripodTheory.StatementII ∧ ABC := by
  have hi : SublinearUnitPilotDeficit thetaTorsionChoices := by
    intro K d t ht
    obtain ⟨H,hH⟩ := exists_selectedPrime_eventually K d
    refine ⟨max H 0, fun x hx hh => ?_⟩
    obtain ⟨ℓ,s⟩ := hH x hx ((le_max_left _ _).trans_lt hh)
    refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
    let X := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
    have hh0 := (le_max_right H 0).trans hh.le
    exact (sub_nonpos.mpr (h X)).trans (mul_nonneg (mul_nonneg ht.le hh0) (by positivity))
  have hII := (sublinearUnitPilotDeficit_iff_statementII _).mp hi
  exact ⟨hII,abc_of_sublinear_selectedPilotDeficit (sublinearPilotDeficit_iff_statementII.mpr hII)⟩

end
end MochizukiABC
