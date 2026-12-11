import IsTranscendentalPi.Main
import MochizukiABC.BasePlaceDivisor
import MochizukiABC.HullApproximant
import MochizukiABC.PilotPrimeProduct
import MochizukiABC.ThetaRadius

/-!
# The archimedean metric in Step (xi)

Commensurability of compact open subgroups controls even finite hull packets
whose generators do not split as products of local factors. This lets us test
the metric change required for an exact match with the q-pilot.
-/

namespace MochizukiABC

open Iut Iut.Wall Iut.Frobenioid Iut.WallEquiv Iut.Arakelov NumberField MeasureTheory
open scoped Classical Pointwise

noncomputable section

private def algLogs : AddSubgroup ℝ where
  carrier := {x | IsAlgebraic ℚ (Real.exp x)}
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Real.exp_zero]
    exact isAlgebraic_one
  add_mem' := by
    simp only [Set.mem_setOf_eq, Real.exp_add]
    exact fun hx hy => hx.mul hy
  neg_mem' := by
    simp only [Set.mem_setOf_eq, Real.exp_neg]
    exact fun hx => hx.inv

private theorem div_mem {x : ℝ} (hx : x ∈ algLogs) (n : ℕ) : x / n ∈ algLogs := by
  by_cases hn : n = 0
  · simp [hn]
  change IsAlgebraic ℚ (Real.exp (x / n))
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn)
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  exact hx

private theorem rat_mul_mem (q : ℚ) {x : ℝ} (hx : x ∈ algLogs) :
    (q : ℝ) * x ∈ algLogs := by
  rw [Rat.cast_def, div_mul_eq_mul_div, ← zsmul_eq_mul]
  exact div_mem (algLogs.zsmul_mem hx _) _

private theorem log_rat_mem {q : ℚ} (hq : 0 < (q : ℝ)) : Real.log (q : ℝ) ∈ algLogs := by
  change IsAlgebraic ℚ (Real.exp (Real.log (q : ℝ)))
  rw [Real.exp_log hq]
  simpa using isAlgebraic_algebraMap (A := ℝ) q

section Haar

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]

private theorem haar_multiple {H U : AddSubgroup G} (hle : H ≤ U)
    (hH : IsOpen (H : Set G)) (hU : IsCompact (U : Set G)) :
    ∃ n : ℕ, (μ (U : Set G)).toReal = n * (μ (H : Set G)).toReal := by
  let C (x : U) := (x : G) +ᵥ (H : Set G)
  have ho (b : Set.range C) : IsOpen b.val := by
    obtain ⟨_, x, rfl⟩ := b
    exact hH.vadd _
  obtain ⟨s, hs⟩ := hU.elim_finite_subcover (fun b : Set.range C => b.val) ho
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨_, ⟨⟨x,hx⟩,rfl⟩⟩,
      Set.mem_vadd_set.mpr ⟨0, H.zero_mem, add_zero x⟩⟩)
  have he : (U : Set G) = ⋃ b ∈ s, b.val := by
    refine Set.Subset.antisymm hs ?_
    intro z hz
    obtain ⟨⟨_, x, rfl⟩, _, hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hz
    exact U.add_mem x.2 (hle hy)
  have hd : (s : Set (Set.range C)).PairwiseDisjoint Subtype.val := by
    rintro ⟨_, x, rfl⟩ _ ⟨_, y, rfl⟩ _ hne
    apply Set.disjoint_left.mpr
    intro z hx hy
    apply hne
    apply Subtype.ext
    exact ((leftAddCoset_eq_iff H).mpr (Set.mem_vadd_set_iff_neg_vadd_mem.mp hx)).trans
      ((leftAddCoset_eq_iff H).mpr (Set.mem_vadd_set_iff_neg_vadd_mem.mp hy)).symm
  have hm (b : Set.range C) : μ b.val = μ (H : Set G) := by
    obtain ⟨_, x, rfl⟩ := b
    exact measure_vadd μ (x : G) _
  refine ⟨s.card, ?_⟩
  rw [he, measure_biUnion_finset hd (fun b _ => (ho b).measurableSet)]
  simp [hm, ENNReal.toReal_mul]

private theorem log_haar_ratio_mem {U V : AddSubgroup G}
    (hU : IsOpen (U : Set G)) (hUc : IsCompact (U : Set G))
    (hV : IsOpen (V : Set G)) (hVc : IsCompact (V : Set G)) :
    Real.log ((μ (U : Set G)).toReal / (μ (V : Set G)).toReal) ∈ algLogs := by
  have hH : IsOpen ((U ⊓ V : AddSubgroup G) : Set G) := hU.inter hV
  obtain ⟨n, hn⟩ := haar_multiple μ inf_le_left hH hUc
  obtain ⟨m, hm⟩ := haar_multiple μ inf_le_right hH hVc
  have hu := ENNReal.toReal_pos (hU.measure_pos μ ⟨0, U.zero_mem⟩).ne' (hUc.measure_lt_top.ne)
  have hv := ENNReal.toReal_pos (hV.measure_pos μ ⟨0, V.zero_mem⟩).ne' (hVc.measure_lt_top.ne)
  have hp := div_pos hu hv
  rw [hn] at hu
  have hne := (mul_ne_zero_iff.mp hu.ne').2
  rw [hn, hm, mul_div_mul_right _ _ hne] at hp ⊢
  have hq : 0 < ((n / m : ℚ) : ℝ) := by push_cast; exact hp
  simpa using log_rat_mem hq

end Haar

open LocalConstruct in
private theorem component_mem {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (p : Nat.Primes) (c : ι → Place K) {a : Tensor K (.finite p) c} (ha : IsUnit a) :
    componentVol (.finite p) c (a • integralAt (.finite p) c) ∈ algLogs := by
  let U := (integralClosure ℤ_[p] (Tensor K (.finite p) c)).toSubring.toAddSubgroup
  let V := U.map (AddMonoidHom.mulLeft a)
  apply div_mem
  exact log_haar_ratio_mem (haar (.finite p) c) (U := V) (V := U)
    (isOpen_smul_of_isUnit ha (isOpen_integral p c)) (isCompact_smul_integralAt a)
    (isOpen_integral p c) (isCompact_integral p c)

variable (D : InitialThetaData.{0})

/-- Only the packet at infinity can contribute a transcendental factor to
the volume of a family of holomorphic hulls. No relation between the finite
generators, or with the designated hull, is required. -/
theorem finite_hull_volume_algebraic (U : Region D)
    (hU : ∀ i p, (LocalTheory.packet D.placeSect (InitialThetaData.Lab (nC D) i) (.finite p)).IsHullRegion
      ((U i).region (.finite p))) :
    IsAlgebraic ℚ (Real.exp (logVol D U - packetMean D U .infinite)) := by
  have hc (i : Fin (nC D)) (p : Nat.Primes) :
      capsulePacketVolumes D U i (.finite p) ∈ algLogs := by
    obtain ⟨a, ha, h⟩ := hU i p
    change (U i).region (.finite p) = (LocalTheory.packet D.placeSect _ (.finite p)).productRegion
      (fun c => LocalTheory.scaled D.placeSect (.finite p) c (a c)) at h
    rw [capsulePacketVolumes_apply, LocalTheory.packetVol_eq, h]
    apply algLogs.sum_mem
    intro c _
    obtain ⟨r, hr⟩ := tupleWeight_rat p c
    rw [hr, LocalTheory.proj_productRegion D.placeSect _
      (fun c => LocalTheory.scaled D.placeSect (.finite p) c (a c)) (fun c => ⟨_,
        Set.smul_mem_smul_set (LocalTheory.one_mem_integral D.Kt _ (LocalTheory.tuple D.placeSect _ c))⟩) c]
    exact rat_mul_mem r (component_mem _ _ (ha c))
  change (∑ i, ∑ᶠ v, capsulePacketVolumes D U i v) / (nC D : ℝ) -
    (∑ i, capsulePacketVolumes D U i .infinite) / (nC D : ℝ) ∈ algLogs
  rw [← sub_div, ← Finset.sum_sub_distrib]
  apply div_mem
  apply algLogs.sum_mem
  intro i _
  let f := capsulePacketVolumes D U i
  let s := insert RationalPlace.infinite f.support
  have hs : Function.support f ⊆ (s : Set RationalPlace) := by
    intro v hv
    exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hv)
  change (∑ᶠ v, f v) - f .infinite ∈ algLogs
  rw [finsum_eq_sum_of_support_subset _ hs, ← Finset.sum_erase_add _ _ (Finset.mem_insert_self ..),
    add_sub_cancel_right]
  apply algLogs.sum_mem
  rintro (p | _) hv
  · exact hc i p
  · exact (Finset.notMem_erase _ _ hv).elim

/-- The q-pilot has trivial archimedean metric and integral prime orders. -/
theorem qPilot_volume_algebraic : IsAlgebraic ℚ (Real.exp D.qPilot.lhs) := by
  change -D.qPilot.absLogQ ∈ algLogs
  rw [← degreeNorm_qPilotObj]
  apply algLogs.neg_mem
  change degArith D.Kt (qPilotObj D).α / (Module.finrank ℚ D.Kt : ℝ) ∈ algLogs
  apply div_mem
  rw [degArith_apply]
  apply algLogs.add_mem
  · rw [Finsupp.sum]
    apply algLogs.sum_mem
    intro w _
    have hp : 0 < (((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℚ) : ℝ) := by
      push_cast
      exact primeNorm_pos w
    have h : Real.log (primeNorm w) ∈ algLogs := by simpa [primeNorm] using log_rat_mem hp
    change ((qPilotBundle D).ord w : ℝ) * Real.log (primeNorm w) ∈ algLogs
    rw [← zsmul_eq_mul]
    exact algLogs.zsmul_mem h _
  · apply algLogs.sum_mem
    intro v _
    change (v.mult : ℝ) * -Real.log 1 ∈ algLogs
    simp

/-- The common archimedean factor of the full hulls is transcendental. -/
theorem shell_volume_transcendental (ℓ : ℕ) :
    Transcendental ℚ (Real.exp (archimedeanShellVolume ℓ)) := by
  intro h
  have ht : Real.log 2 ∈ algLogs := by
    simpa using log_rat_mem (q := 2) (by norm_num)
  have hs := div_mem (algLogs.sub_mem (algLogs.nsmul_mem h 8)
    (algLogs.nsmul_mem ht (ℓ + 1))) (2 * (ℓ + 5))
  have he : (8 • archimedeanShellVolume ℓ - (ℓ+1) • Real.log 2) /
      ((2 * (ℓ + 5) : ℕ) : ℝ) = Real.log Real.pi := by
    rw [archimedeanShellVolume, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    apply (div_eq_iff (by positivity)).mpr
    ring
  rw [he] at hs
  change IsAlgebraic ℚ (Real.exp (Real.log Real.pi)) at hs
  rw [Real.exp_log Real.pi_pos] at hs
  exact PilotPi.IsTranscendentalPiReal hs

/-- Any exact q-volume recovery by a holomorphic hull must change the
archimedean factor by a transcendental ratio, even allowing arbitrary
finite hulls and a rational rescaling of the input log-volume. -/
theorem exact_recovery_arch_transcendental (U : Region D)
    (hU : ∀ i p, (LocalTheory.packet D.placeSect (InitialThetaData.Lab (nC D) i) (.finite p)).IsHullRegion
      ((U i).region (.finite p))) (r : ℚ) (he : logVol D U = (r : ℝ) * D.qPilot.lhs) :
    Transcendental ℚ (Real.exp (packetMean D U .infinite - archimedeanShellVolume D.ℓ)) := by
  intro ht
  have hu : logVol D U ∈ algLogs := he.symm ▸ rat_mul_mem r (qPilot_volume_algebraic D)
  have h := algLogs.sub_mem (algLogs.sub_mem hu (finite_hull_volume_algebraic D U hU)) ht
  rw [sub_sub_cancel, sub_sub_cancel] at h
  exact shell_volume_transcendental D.ℓ h

section Labels

variable (S : ∀ i : Fin (nC D), Set (InitialThetaData.Lab (nC D) i)) (hne : ∀ i, (S i).Nonempty)

/-- At infinity the choice of label sets drops out of the hull. -/
theorem packetMean_infinite_thetaHull :
    packetMean D (D.rhsDataOn S hne).thetaHull .infinite = archimedeanShellVolume D.ℓ := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace D.Kt) := inferInstance
  have h := pilotComparisonDivisor_arch D (labOne D) v
  change -Real.log 1 - (packetDivisor D (hullOf D (thetaImage D (labOne D)))).2 v = _ at h
  rw [Real.log_one, neg_zero, zero_sub, packetDivisor_infinite, neg_neg] at h
  refine Eq.trans ?_ h
  unfold packetMean
  apply congrArg (· / (nC D : ℝ))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [capsulePacketVolumes_apply, capsulePacketVolumes_apply]
  rfl

/-- For every nonempty choice of label sets, the full hull volume divided
by any rational power of the q-pilot volume is transcendental. -/
theorem hull_ratio_transcendental (r : ℚ) :
    Transcendental ℚ (Real.exp ((D.rhsDataOn S hne).rhs - (r : ℝ) * D.qPilot.lhs)) := by
  have hfin := finite_hull_volume_algebraic D (D.rhsDataOn S hne).thetaHull (fun i p =>
    LocalTheory.isHullRegion_of_mem_hullRegions D.placeSect _ _ _
      (((LocalTheory.hull D.placeSect (nC D)).system i (.finite p)).hull_mem_hullRegions
        ((D.rhsDataOn S hne).thetaPilot_hullAdmissible i (.finite p))))
  rw [packetMean_infinite_thetaHull] at hfin
  intro h
  have ht := algLogs.sub_mem (algLogs.add_mem h (rat_mul_mem r (qPilot_volume_algebraic D))) hfin
  change (D.rhsDataOn S hne).rhs - _ + _ - ((D.rhsDataOn S hne).rhs - _) ∈ algLogs at ht
  rw [sub_add_cancel, sub_sub_cancel] at ht
  exact shell_volume_transcendental D.ℓ ht

/-- The full hull cannot have a rational multiple of the input log-volume.
In particular, neither the zero boundary nor equality is possible. -/
theorem hull_logVol_ne_rat_mul (r : ℚ) :
    (D.rhsDataOn S hne).rhs ≠ (r : ℝ) * D.qPilot.lhs := by
  intro h
  apply hull_ratio_transcendental D S hne r
  rw [h, sub_self, Real.exp_zero]
  exact isAlgebraic_one

/-- The closed Step (xi) inequality is equivalent to strict slack, for
the designated and all-label readings and every intermediate label choice. -/
theorem hull_comparison_iff_strict :
    D.qPilot.lhs ≤ (D.rhsDataOn S hne).rhs ↔ D.qPilot.lhs < (D.rhsDataOn S hne).rhs := by
  have h := hull_logVol_ne_rat_mul D S hne 1
  rw [Rat.cast_one, one_mul] at h
  exact ⟨fun he => he.lt_of_ne h.symm, le_of_lt⟩

open CategoryTheory GlobalRealified in
/-- After evaluating the full hull, even independent positive integral
powers of the two endpoint objects cannot be isomorphic. -/
theorem no_iso_hull_qPilot_powers (m n : ℕ) (hm : (0 : ℝ) < m) (hn : (0 : ℝ) < n) :
    ¬ Nonempty ((scale (m : ℝ) hm).obj (packetDivisorObj D (D.rhsDataOn S hne).thetaHull) ≅
      (scale (n : ℝ) hn).obj (qPilotObj D)) := by
  rintro ⟨e⟩
  have he := congrArg (· / (Module.finrank ℚ D.Kt : ℝ)) (degree_eq_of_iso e)
  change ((scale _ hm).obj _).degreeNorm = ((scale _ hn).obj _).degreeNorm at he
  rw [degreeNorm_scale, degreeNorm_scale, degreeNorm_packetDivisorObj, degreeNorm_qPilotObj] at he
  apply hull_logVol_ne_rat_mul D S hne (n / m)
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hm.ne']
  change logVol D _ * _ = _ * -D.qPilot.absLogQ
  linarith only [he]

/-- Rational archimedean contractions of the full hull can approach the
q-pilot from strictly above iff the comparison holds. All finite packets
are unchanged. This statement concerns admissible regions in the hull. -/
theorem hull_comparison_iff_rational_approximants :
    D.qPilot.lhs ≤ (D.rhsDataOn S hne).rhs ↔
      ∀ ε : ℝ, 0 < ε → ∃ t : ℚ, 0 < t ∧ t < 1 ∧
        let H := (D.rhsDataOn S hne).thetaHull
        let A := archScale D (t : ℝ) H
        IsAdelic D A ∧ (∀ i, A i ≤ H i) ∧
        (∀ i v, (hullOf D A i).region v = (A i).region v) ∧
        (∀ i p, (A i).region (.finite p) = (H i).region (.finite p)) ∧
        D.qPilot.lhs < logVol D A ∧ logVol D A < D.qPilot.lhs + ε := by
  let U := D.thetaPilotOn (nC D) S hne
  have hU : IsAdelic D U := (D.rhsDataOn S hne).thetaPilot_hullAdmissible
  constructor
  · intro h ε hε
    let x := D.qPilot.lhs - (D.rhsDataOn S hne).rhs
    have hx : x < 0 := sub_neg.mpr ((hull_comparison_iff_strict D S hne).mp h)
    obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (lt_min (Real.exp_lt_one_iff.mpr hx)
      (Real.exp_lt_exp.mpr (lt_add_of_pos_right x hε)))
    obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
    have ht₀ := (Real.exp_pos x).trans ht
    refine ⟨t, by exact_mod_cast ht₀, by exact_mod_cast ht₁,
      isAdelic_archScale D ht₀ (isAdmissible_hullOf D _ hU),
      archScale_hullOf_le D hU ht₀ ht₁.le, archScale_hull_fixed D hU ht₀, fun _ _ => rfl, ?_⟩
    have hl := (Real.lt_log_iff_exp_lt ht₀).mpr ht
    have hr := (Real.log_lt_iff_lt_exp ht₀).mpr ht₂
    erw [logVol_archScale D ht₀ (isAdmissible_hullOf D _ hU)]
    change D.qPilot.lhs < (D.rhsDataOn S hne).rhs + _ ∧
      (D.rhsDataOn S hne).rhs + _ < _
    dsimp only [x] at hl hr
    constructor <;> linarith only [hl, hr]
  · intro h
    obtain ⟨_, _, _, ha, hsub, _, _, hl, _⟩ := h 1 one_pos
    exact hl.le.trans (logVol_le_logVol_hullOf D hU ha hsub)

end Labels

/-- A weak inequality on the actual designated datum already implies
strict surplus, so no limiting allowance is needed for one section. -/
theorem variant_iff_zero_allowance (l : ∀ i, InitialThetaData.Lab (nC D) i) :
    Corollary312Variant (concreteVariantData D) ↔ HasPilotSection D l 0 := by
  constructor
  · intro hv
    apply pilotSection_of_pilotDeficit_lt
    rw [pilotDeficit_eq, sub_neg]
    exact (hull_comparison_iff_strict D _ (InitialThetaData.ivLabels_nonempty _)).mp hv
  · intro hs
    have h := pilotDeficit_le_of_pilotSection D l hs
    rw [pilotDeficit_eq, sub_nonpos] at h
    exact h

open Iut.Multiradial.PrimeStrip

variable (P : FRlfBlackStrip D) (lab α : ∀ i, InitialThetaData.Lab (nC D) i)

/-- A positive certificate over the field of moduli. -/
theorem variant_iff_basePlace_strict :
    Corollary312Variant (concreteVariantData D) ↔
      ∃ n : ℕ, 0 < n ∧ ∃ a : D.Fmodˣ,
        let R := n • basePlaceComparison D P lab α + classicalPrincipal D.Fmod (Additive.ofMul a)
        R.1 = 0 ∧ ∀ v, 0 < R.2 v := by
  have h := basePlace_arch_tolerance_iff D P lab α 0
  simp only [mul_zero, neg_zero, pilotDeficit_eq, sub_neg] at h
  exact (hull_comparison_iff_strict D _ (InitialThetaData.ivLabels_nonempty _)).trans h.symm

/-- A negative certificate over the same field, with the same marked input
and output. A single global scalar suffices in either direction. -/
theorem not_variant_iff_basePlace_strict :
    ¬ Corollary312Variant (concreteVariantData D) ↔
      ∃ n : ℕ, 0 < n ∧ ∃ a : D.Fmodˣ,
        let R := n • basePlaceComparison D P lab α + classicalPrincipal D.Fmod (Additive.ofMul a)
        R.1 = 0 ∧ ∀ v, R.2 v < 0 := by
  change ¬ D.qPilot.lhs ≤ D.rhsData.rhs ↔ _
  rw [not_le, ← sub_pos, ← pilotDeficit_eq]
  constructor
  · intro ht
    obtain ⟨n, hn, C, hC, h⟩ := basePlace_comparison_bounded_arch D P lab α
    obtain ⟨k, hk⟩ := exists_nat_gt (C / pilotDeficit D)
    have hkpos : 0 < k := by exact_mod_cast ((div_nonneg hC ht.le).trans_lt hk)
    have hlarge : C < (k*n:ℕ) * pilotDeficit D :=
      ((div_lt_iff₀ ht).mp hk).trans_le (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_mul_of_pos_right k hn) ht.le)
    obtain ⟨a, hf, ha⟩ := h k
    refine ⟨k*n, mul_pos hkpos hn, a, hf, fun v => ?_⟩
    linarith only [(abs_le.mp (ha v)).2, hlarge]
  · rintro ⟨n, hn, a, hf, ha⟩
    let R := n • basePlaceComparison D P lab α + classicalPrincipal D.Fmod (Additive.ofMul a)
    have hneg : degArith D.Fmod R < 0 := by
      rw [degArith_apply, show R.1 = 0 from hf, Finsupp.sum_zero_index, zero_add]
      exact Finset.sum_neg (fun v _ => mul_neg_of_pos_of_neg
        (by exact_mod_cast v.mult_pos) (ha v)) Finset.univ_nonempty
    have hp : degArith D.Fmod (classicalPrincipal D.Fmod (Additive.ofMul a)) = 0 := by
      change degArith D.Fmod (castDiv D.Fmod (divZ D.Fmod (Additive.ofMul a))) = 0
      rw [castDiv_divZ]
      exact degArith_ratFun (divOf_mem _)
    dsimp only [R] at hneg
    rw [map_add, hp, add_zero, map_nsmul, nsmul_eq_mul] at hneg
    have hd := neg_of_mul_neg_right hneg (Nat.cast_nonneg _)
    rw [← neg_neg (pilotDeficit D), ← degree_basePlaceComparison D P lab α]
    exact neg_pos.mpr (div_neg_of_neg_of_pos hd (LocalTheory.finrank_pos D.Fmod))

section Transport

open Iut.LogLink

/-- Even for a single choice and vertex pair in the all-place Kummer model,
a holomorphic (Ind3) input giving exact recovery has transcendental relative
volume at infinity. We only need the finite packets to be holomorphic. -/
theorem transported_recovery_arch_transcendental {L : LogThetaLattice D} (K : FullKummer L)
    (a b : ℤ × ℤ) {B : K.toLatticeKummer.model.alg.BPSA}
    (choice : K.toLatticeKummer.model.alg.Choice B a) (S : Ind3 D)
    (hf : ∀ i p, (hullOf D S.1 i).region (.finite p) = (S.1 i).region (.finite p))
    (he : logVol D (K.transport a b (K.toLatticeKummer.model.alg.out choice S)) = D.qPilot.lhs) :
    Transcendental ℚ (Real.exp (packetMean D S.1 .infinite - archimedeanShellVolume D.ℓ)) := by
  let n : ℚ := nC D
  apply exact_recovery_arch_transcendental D S.1 _ (1 - (n+1)*(2*n+1)/6)
  · rw [show logVol D (K.transport a b _) =
      logVol D (K.toLatticeKummer.model.transport a b _) from logVol_fullAct D _ _,
      logVol_transport_out, sFactor_eq (Wall.nC_pos D)] at he
    dsimp only [n]
    push_cast
    rw [QPilotData.lhs] at he ⊢
    linarith only [he]
  · intro i p
    rw [← hf]
    exact LocalTheory.isHullRegion_of_mem_hullRegions D.placeSect _ _ _
      (((LocalTheory.hull D.placeSect (nC D)).system i (.finite p)).hull_mem_hullRegions
        (S.2.1 i (.finite p)))

/-- The radius read off from the finite data is algebraic in absolute
units. Its ratio to the archimedean shell radius is transcendental. -/
theorem finiteThetaRadius_relative_transcendental :
    IsAlgebraic ℚ (finiteThetaRadius D) ∧ Transcendental ℚ (finiteThetaRadius D / Real.pi) := by
  obtain ⟨n, hn, q, _, hq⟩ := finiteThetaRadius_power_rational D
  have ha : IsAlgebraic ℚ (finiteThetaRadius D) := by
    apply IsAlgebraic.of_pow hn
    rw [hq]
    simpa using isAlgebraic_algebraMap (A := ℝ) q
  refine ⟨ha, fun ht => PilotPi.IsTranscendentalPiReal ?_⟩
  have hp : 0 < finiteThetaRadius D := Real.exp_pos _
  have he : finiteThetaRadius D / (finiteThetaRadius D / Real.pi) = Real.pi := by
    field_simp
  exact he ▸ (show IsAlgebraic ℚ (finiteThetaRadius D / (finiteThetaRadius D / Real.pi)) by
    rw [div_eq_mul_inv]
    exact ha.mul ht.inv)

/-- When exact simultaneous recovery is possible, the algebraic radius
construction lies strictly inside the allowed radius at infinity. -/
theorem simultaneousInputVolume_iff_radius_lt :
    SimultaneousInputVolume D ↔ finiteThetaRadius D < Real.pi := by
  rw [simultaneousInputVolume_iff_ss, ← finiteThetaRadius_le_pi_iff]
  have hn : finiteThetaRadius D ≠ Real.pi := by
    intro h
    exact PilotPi.IsTranscendentalPiReal (h ▸ (finiteThetaRadius_relative_transcendental D).1)
  exact ⟨fun h => h.lt_of_ne hn, le_of_lt⟩

end Transport

end
end MochizukiABC
