import MochizukiABC.CapsuleDegreeReading
import Iut.Reconstruction.Local.LogVolumeCompletion
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Unpowered zero-label representatives in a fixed finite packet.
A local unit stabilizes every principal maximal-order region. A lattice
automorphism in (Ind2) stabilizes the raw log-shell. The two actions
may occur in either order, with different information retained. -/

namespace MochizukiABC

open Iut Iut.Wall Iut.WallEquiv Iut.LocalConstruct NumberField
open scoped Pointwise Classical
noncomputable section

section Packet
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable {p : Nat.Primes} {C : ι → Place K} {l : ι} {w : FinitePlace K}
variable (hw : C l = .finite w)
local notation "T" => Tensor K (RationalPlace.finite p) C
local notation "E" => completionAt K w
local notation "W" => tensorLogShell p C
local notation "H" => LocalTheory.leastHull (RationalPlace.finite p) C
local notation "O" => integral p C
local notation "ιw" => incl p C l w hw

private theorem twist_cover {ζ : E} (hζ : ‖ζ‖ = 1) (X : Set T) (b : T) :
    (ιw ζ • X ⊆ b • O) ↔ X ⊆ b • O := by
  have stable (u : E) (hu : ‖u‖ ≤ 1) : ιw u • (b • O) ⊆ b • O := by
    rw [smul_comm]
    exact Set.smul_set_mono (smul_integral_subset p C l w hw u hu)
  have hz : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ.trans_ne one_ne_zero)
  constructor
  · intro h
    have h' := (Set.smul_set_mono (a := ιw ζ⁻¹) h).trans (stable ζ⁻¹ (by simp [hζ]))
    rwa [smul_smul,← map_mul,inv_mul_cancel₀ hz,map_one,one_smul] at h'
  · exact fun h => (Set.smul_set_mono h).trans (stable ζ hζ.le)

/-- For any family of raw packet regions, independently twisting
each by an arbitrary norm-one multiplier at its chosen slot leaves the
hull of their union unchanged. This also applies to images already taken
under (Ind2). -/
theorem unitTwists_union_hull {J : Type*} (X : J → Set T) (slot : J → ι)
    (v : J → FinitePlace K) (hv : ∀ j, C (slot j) = .finite (v j))
    (ζ : ∀ j, completionAt K (v j)) (hζ : ∀ j, ‖ζ j‖ = 1) :
    H (⋃ j, incl p C (slot j) (v j) (hv j) (ζ j) • X j) = H (⋃ j, X j) := by
  unfold LocalTheory.leastHull
  have covers (b : T) : (⋃ j, incl p C (slot j) (v j) (hv j) (ζ j) • X j) ⊆ b • O ↔
      (⋃ j, X j) ⊆ b • O := by simp only [Set.iUnion_subset_iff,twist_cover _ (hζ _) ]
  congr 1
  funext b
  congr 1
  funext _
  change (⋂ _ : _ ⊆ b • O, b • O) = ⋂ _ : _ ⊆ b • O, b • O
  rw [covers]

/-- One separate hull for each unpowered zero-label representative, with
its full (Ind2) orbit already pooled. Their intersection recovers the
unscaled shell hull at every ramification index. The family may contain
all roots of unity acting in the specified completion. -/
theorem zeroLabel_intersection_hulls (U : Set E) (h1 : 1 ∈ U)
    (hu : ∀ ζ ∈ U, ‖ζ‖ = 1) :
    (⋂ ζ ∈ U, H (⋃ φ ∈ tensorAut p C, φ '' (ιw ζ • W))) = H W := by
  let orb (ζ : E) := ⋃ φ ∈ tensorAut p C, φ '' (ιw ζ • W)
  have hsub (ζ : E) : ιw ζ • W ⊆ orb ζ := fun y hy =>
    Set.mem_iUnion₂.mpr ⟨id,id_mem_indAut (.finite p) C,Set.mem_image_of_mem id hy⟩
  have hone : orb 1 = W := by
    unfold orb
    rw [map_one,one_smul]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun φ hφ => ?_) ?_
    · simpa only [one_smul] using (image_smul_tensorLogShell (tensorAut_subset_latticeAut p C hφ) (1:ℚ_[p])).le
    · exact fun y hy => Set.mem_iUnion₂.mpr ⟨id,id_mem_indAut (.finite p) C,Set.mem_image_of_mem id hy⟩
  change (⋂ ζ ∈ U, H (orb ζ)) = H W
  apply Set.Subset.antisymm
  · exact (Set.iInter₂_subset (1:E) h1).trans_eq (congrArg H hone)
  · intro y hy
    apply Set.mem_iInter₂.mpr
    intro ζ hζ
    apply Set.mem_iInter.mpr
    intro b
    apply Set.mem_iInter.mpr
    intro hb
    apply Set.mem_iInter.mpr
    intro h
    exact LocalTheory.leastHull_subset hb ((twist_cover hw (hu ζ hζ) W b).mp ((hsub ζ).trans h)) hy

/-- If only the pooled raw zero-label region survives, it equals the
unscaled raw shell exactly when every allowed multiplier takes that
shell into itself. This test also applies at wildly ramified places. -/
theorem zeroLabel_pooled_eq_iff (U : Set E) (h1 : 1 ∈ U) :
    (⋃ ζ ∈ U, ⋃ φ ∈ tensorAut p C, φ '' (ιw ζ • W)) = W ↔
      ∀ ζ ∈ U, ιw ζ • W ⊆ W := by
  constructor
  · intro h ζ hζ y hy
    exact h.le (Set.mem_iUnion₂.mpr ⟨ζ,hζ,Set.mem_iUnion₂.mpr
      ⟨id,id_mem_indAut (.finite p) C,Set.mem_image_of_mem id hy⟩⟩)
  · intro h
    apply Set.Subset.antisymm
    · apply Set.iUnion₂_subset
      intro ζ hζ
      apply Set.iUnion₂_subset
      intro φ hφ
      apply (Set.image_mono (h ζ hζ)).trans
      simpa only [one_smul] using (image_smul_tensorLogShell (tensorAut_subset_latticeAut p C hφ) (1:ℚ_[p])).le
    · intro y hy
      apply Set.mem_iUnion₂.mpr
      exact ⟨1,h1,Set.mem_iUnion₂.mpr ⟨id,id_mem_indAut (.finite p) C,
        Set.mem_image_of_mem id (by simpa only [map_one,one_smul] using hy)⟩⟩

/-- Apply all allowed finite packet automorphisms after twisting a single
nonzero-label multiplier by representatives from the specified set. -/
def unitOrbitPacket (x : E) (U : Set E) : Set T :=
  ⋃ ζ ∈ U, ⋃ φ ∈ tensorAut p C, φ '' (ιw (ζ*x) • W)

/-- All twists of the same order share one outer shell, even for an
infinite family of units. -/
theorem unitOrbitPacket_subset (hc : ∀ j, IsOver K p (C j)) {x : E} (hx : x ≠ 0) (U : Set E)
    (hu : ∀ ζ ∈ U, ‖ζ‖ = 1) :
    unitOrbitPacket hw x U ⊆
      (((p:ℕ):ℚ_[p]) ^ ⌊ordp K w x - (logLatticeA p (ramIdx K w) + logLatticeB p (ramIdx K w))⌋) • W := by
  obtain rfl : w = finPart K (C l) := eq_finPart hw
  apply Set.iUnion₂_subset
  intro ζ hζ
  have hn := hu ζ hζ
  have hz := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have h0 : ordp K _ ζ = 0 := by simp [ordp,hn]
  have hs := incl_smul_tensorLogShell_subset hc l (ζ*x) (mul_ne_zero hz hx)
  rw [shellExp,LocalConstruct.ordp_mul _ _ _ hz hx,h0,zero_add,hres hc l] at hs
  exact Set.iUnion₂_subset fun φ hφ => (Set.image_mono hs).trans_eq
    (image_smul_tensorLogShell (tensorAut_subset_latticeAut p C hφ) _)

/-- A nonempty family of twists of a nonzero multiplier gives a bounded
open packet of positive measure, before taking its hull. -/
theorem unitOrbitPacket_admissible (hc : ∀ j, IsOver K p (C j)) {x : E} (hx : x ≠ 0)
    (U : Set E) (hne : U.Nonempty) (hu : ∀ ζ ∈ U, ‖ζ‖ = 1) :
    unitOrbitPacket hw x U ∈ admissible (.finite p) C := by
  let S := unitOrbitPacket (p := p) hw x U
  have branch (ζ : E) (hζ : ζ ∈ U) :=
    smul_tensorLogShell_bounded_open_pos p C (ιw (ζ*x))
      ((isUnit_iff_ne_zero.mpr (mul_ne_zero (norm_ne_zero_iff.mp ((hu ζ hζ).trans_ne one_ne_zero)) hx)).map ιw)
  have hb : Bornology.IsBounded S :=
    ((isBounded_tensorLogShell p C).smul₀ _).subset (unitOrbitPacket_subset hw hc hx U hu)
  have ho : IsOpen S := by
    apply isOpen_biUnion
    intro ζ hζ
    apply isOpen_biUnion
    intro φ hφ
    obtain ⟨e,rfl,_⟩ := tensorAut_subset_latticeAut p C hφ
    exact e.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ (branch ζ hζ).2.1
  obtain ⟨ζ,hζ⟩ := hne
  have hsub : ιw (ζ*x) • W ⊆ S := fun y hy =>
    Set.mem_iUnion₂.mpr ⟨ζ,hζ,Set.mem_iUnion₂.mpr ⟨id,id_mem_tensorAut p C,Set.mem_image_of_mem id hy⟩⟩
  have hp := (branch ζ hζ).2.2.trans_le (MeasureTheory.measure_mono hsub)
  exact ⟨MeasureTheory.nonempty_of_measure_ne_zero hp.ne',hb.isCompact_closure,ho.measurableSet,hp,hb.measure_lt_top⟩

/-- Common outer shell for unpowered zero-label representatives. -/
theorem zeroLabel_pooled_subset (hc : ∀ j, IsOver K p (C j)) (U : Set E)
    (hu : ∀ ζ ∈ U, ‖ζ‖ = 1) :
    (⋃ ζ ∈ U, ⋃ φ ∈ tensorAut p C, φ '' (ιw ζ • W)) ⊆
      (((p:ℕ):ℚ_[p]) ^ ⌊-(logLatticeA p (ramIdx K w) + logLatticeB p (ramIdx K w))⌋) • W := by
  simpa only [unitOrbitPacket,mul_one,ordp, norm_one,Real.log_one,neg_zero,zero_div,zero_sub] using
    unitOrbitPacket_subset hw hc (x := 1) one_ne_zero U hu

/-- The nonempty union of zero-label branches remains admissible. -/
theorem zeroLabel_pooled_admissible (hc : ∀ j, IsOver K p (C j)) (U : Set E)
    (hne : U.Nonempty) (hu : ∀ ζ ∈ U, ‖ζ‖ = 1) :
    (⋃ ζ ∈ U, ⋃ φ ∈ tensorAut p C, φ '' (ιw ζ • W)) ∈ admissible (.finite p) C := by
  simpa only [unitOrbitPacket,mul_one] using unitOrbitPacket_admissible hw hc (x := 1) one_ne_zero U hne hu

/-- With absolute ramification at most p−2, pooling the unit choices
and all (Ind2) images still gives the exact raw zero-label shell. -/
theorem zeroLabel_pooled_moderate (hc : ∀ j, IsOver K p (C j)) (U : Set E)
    (h1 : 1 ∈ U) (hu : ∀ ζ ∈ U, ‖ζ‖ = 1) (he : ramIdx K w ≤ (p:ℕ)-2) :
    (⋃ ζ ∈ U, ⋃ φ ∈ tensorAut p C, φ '' (ιw ζ • W)) = W := by
  have hs := zeroLabel_pooled_subset hw hc U hu
  have he0 := ramIdx_pos' w
  rw [logLatticeA_add_B_eq_zero (by omega) he0 he,neg_zero,Int.floor_zero,zpow_zero,one_smul] at hs
  apply (zeroLabel_pooled_eq_iff hw U h1).mpr
  exact fun ζ hζ y hy => hs (Set.mem_iUnion₂.mpr ⟨ζ,hζ,Set.mem_iUnion₂.mpr
    ⟨id,id_mem_indAut (.finite p) C,Set.mem_image_of_mem id hy⟩⟩)

end Packet

/-- Procession reading from the intersections of the separate unpowered
torsion hulls in each specified completion. At infinity use the
designated shell metric of the model. -/
def zeroLabelReference (D : InitialThetaData.{0}) : ℝ :=
  let atPlace (i : Fin (nC D)) : RationalPlace → ℝ
    | .infinite => hullPacket D i .infinite
    | .finite p =>
      ∑ c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p),
        let C := LocalTheory.tuple D.placeSect (.finite p) c
        let l := InitialThetaData.distinguished (nC D) i
        let w := LocalTheory.sectPlace D.placeSect (c l)
        LocalTheory.tupleWeight (.finite p) c * componentVol (.finite p) C
          (⋂ ζ : completionAt D.Kt w, ⋂ _ : IsOfFinOrder ζ,
            LocalTheory.leastHull (.finite p) C (⋃ φ ∈ tensorAut p C,
              φ '' (incl p C l w (LocalTheory.tuple_finite D.placeSect c l) ζ • tensorLogShell p C)))
  (∑ i : Fin (nC D), ∑ᶠ v, atPlace i v)/(nC D:ℝ)

theorem zeroLabelReference_eq (D : InitialThetaData.{0}) :
    zeroLabelReference D = logVol D (hullOf D (vcI D)) := by
  rw [zeroLabelReference,logVol_hull_vcI_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => finsum_congr fun v => ?_
  cases v with
  | infinite => rfl
  | finite p =>
    refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) (congrArg _ ?_)
    let l := InitialThetaData.distinguished (nC D) i
    exact zeroLabel_intersection_hulls (p := p) (LocalTheory.tuple_finite D.placeSect c l)
      {ζ | IsOfFinOrder ζ} IsOfFinOrder.one (fun ζ h => (show IsOfFinOrder ζ from h).norm_eq_one)

section Obstruction
open Iut.Reconstruction PadicField
open scoped Valued

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
variable {w : FinitePlace K} (hw : residueChar w = p)
local notation "E" => completionAt K w

/-- If an ℓ-th root of unity with nontrivial reduction preserves the
raw factor shell, multiplication on the shell modulo its integers has
only the zero class fixed. Its finite order forces the index to be
one modulo ℓ. -/
theorem unitStable_shellIndex_modEq {ℓ : ℕ} (hℓ : ℓ.Prime) (ζ : E) (hpow : ζ^ℓ = 1)
    (hnorm : ‖ζ‖ = 1) (hsep : ‖ζ-1‖ = 1)
    (stable : ∀ x ∈ Iut.logShell E p, ζ*x ∈ Iut.logShell E p) :
    (integersSub E).relIndex (logShellSub (Fact.out : p.Prime) (norm_natCast_lt_one_completion (p := ⟨p,Fact.out⟩) hw)) ≡ 1 [MOD ℓ] := by
  let hpk := norm_natCast_lt_one_completion (p := ⟨p,Fact.out⟩) hw
  let S := logShellSub (Fact.out : p.Prime) hpk
  let O := (integersSub E).addSubgroupOf S
  let Q := S ⧸ O
  letI : O.FiniteIndex := finiteIndex_integers_logShell Fact.out hpk
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  have hs : (S : Set E) = Iut.logShell E p := coe_logShellSub _ _
  let A : S →+ S := {
    toFun := fun x => ⟨ζ*x,hs.ge (stable x (hs.le x.2))⟩
    map_zero' := Subtype.ext (mul_zero _)
    map_add' := fun x y => Subtype.ext (mul_add _ _ _) }
  have memO (x : S) : x ∈ O ↔ ‖(x:E)‖ ≤ 1 := by
    change x.val ∈ Metric.closedBall 0 1 ↔ _
    rw [Metric.mem_closedBall,dist_zero_right]
  let F := QuotientAddGroup.map O O A (by
    intro x hx
    apply (memO (A x)).mpr
    change ‖ζ*(x:E)‖ ≤ 1
    rwa [norm_mul,hnorm,one_mul,← memO])
  let f : Function.End Q := fun z => F z
  have hrep (n : ℕ) (x : S) : ∃ y : S, (y:E) = ζ^n*x ∧ (f^n) (x : Q) = (y:Q) := by
    induction n with
    | zero => exact ⟨x,by simp,rfl⟩
    | succ n ih =>
      obtain ⟨y,hy,he⟩ := ih
      refine ⟨A y,?_,?_⟩
      · change ζ*(y:E) = _
        rw [hy,pow_succ']; ring
      · rw [pow_succ']
        change f ((f^n) _) = _
        rw [he]
        rfl
  have hperiod : f^ℓ = 1 := by
    funext z
    refine QuotientAddGroup.induction_on z fun x => ?_
    obtain ⟨y,hy,he⟩ := hrep ℓ x
    rw [hpow,one_mul] at hy
    exact he.trans (congrArg (fun y : S => (y:Q)) (Subtype.ext hy))
  have hzero (z : Q) : f z = z → z = 0 := by
    refine QuotientAddGroup.induction_on z fun x h => ?_
    have hx : A x - x ∈ O := QuotientAddGroup.eq_iff_sub_mem.mp h
    rw [memO] at hx
    change ‖ζ*(x:E)-(x:E)‖ ≤ 1 at hx
    rw [← sub_one_mul,norm_mul,hsep,one_mul] at hx
    exact (QuotientAddGroup.eq_zero_iff x).mpr ((memO x).mpr hx)
  letI : Unique f.fixedPoints := {
    default := ⟨0,F.map_zero⟩
    uniq := fun z => Subtype.ext (hzero z z.2) }
  have h := Equiv.Perm.card_fixedPoints_modEq (p := ℓ) (n := 1) (f := f) (by simpa using hperiod)
  change Nat.card Q ≡ 1 [MOD ℓ]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_unique] using h

/-- The local log-volume formula gives an arithmetic obstruction to
absorbing a prime-order unit into the raw log-shell. Here q is the
residue cardinality, and p^m counts the p-power roots of unity. -/
theorem unitStable_torsion_modEq {ℓ : ℕ} (hℓ : ℓ.Prime) (ζ : E) (hpow : ζ^ℓ = 1)
    (hnorm : ‖ζ‖ = 1) (hsep : ‖ζ-1‖ = 1)
    (stable : ∀ x ∈ Iut.logShell E p, ζ*x ∈ Iut.logShell E p) :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    q p E ≡ 1 [MOD ℓ] → p^(mExp p E) ≡ 1 [MOD ℓ] := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  intro hq
  have hc := unitStable_shellIndex_modEq hw hℓ ζ hpow hnorm hsep stable
  let hball := hball_completionAt hw
  have hi := index_deepUnits_eq (Fact.out : p.Prime) (norm_natCast_lt_one_completion (p := ⟨p,Fact.out⟩) hw)
  rw [← relIndex_integers_logShell,index_deepUnits_eq_pow hball,card_logKer hball] at hi
  have h := (hc.mul_right (p^mExp p E)).symm
  rw [← hi,one_mul] at h
  exact h.trans (by simpa only [one_pow] using hq.pow (vTwoP p E - 1))

include hw in
private theorem principal_root_eq_one {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ p)
    {z : E} (hpow : z^ℓ = 1) (hnear : ‖z-1‖ < 1) : z = 1 := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  let hball := hball_completionAt hw
  let u : principalUnits E := ⟨Units.mk0 z (PadicLogVolume.ne_zero_of_norm_sub_one_lt hnear),hnear⟩
  have hlog : u ∈ logKer (Fact.out : p.Prime) (norm_p_lt_one hball) := by
    change Multiplicative.ofAdd (PadicLogVolume.padicLog z) = 1
    rw [PadicLogVolume.padicLog_eq_zero_of_pow_eq_one Fact.out (norm_p_lt_one hball) hnear hℓ.ne_zero hpow]
    rfl
  obtain ⟨j,hj⟩ := exists_pow_eq_one_of_mem_logKer hball hlog
  have hz : z^(p^j) = 1 := congrArg (fun a : principalUnits E => ((a:Eˣ):E)) hj
  by_contra hz1
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  have ho := orderOf_eq_prime hpow hz1
  have hd := orderOf_dvd_of_pow_eq_one hz
  rw [ho] at hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hℓ Fact.out).mp (hℓ.dvd_of_dvd_pow hd))

/-- For a primitive root of prime order different from p, preservation
of the actual log-shell forces ℓ to divide the number of p-power roots of
unity minus one. All residue-field and separation conditions follow from
primitivity in the completion. -/
theorem rootStable_torsion_modEq {ℓ : ℕ} (hℓ : ℓ.Prime) (hne : ℓ ≠ p)
    {ζ : E} (hz : IsPrimitiveRoot ζ ℓ)
    (stable : ∀ x ∈ Iut.logShell E p, ζ*x ∈ Iut.logShell E p) :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    p^(mExp p E) ≡ 1 [MOD ℓ] := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  let hball := hball_completionAt hw
  have hζ := hz.pow_eq_one
  have hn := (isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ,hℓ.pos,hζ⟩).norm_eq_one
  have hsep : ‖ζ-1‖ = 1 := by
    apply le_antisymm (by simpa only [sub_eq_add_neg,norm_neg,norm_one,hn,max_self] using
      (IsUltrametricDist.norm_add_le_max ζ (-1)))
    exact le_of_not_gt fun h => hz.ne_one hℓ.one_lt (principal_root_eq_one hw hℓ hne hζ h)
  apply unitStable_torsion_modEq hw hℓ ζ hζ hn hsep stable
  let b := q p E
  have hs : nrm p E ζ = 1 := by
    apply le_antisymm ((hball ζ).mp hn.le)
    simpa only [nrm_one] using (norm_le_norm_iff hball 1 ζ).mp (by rw [norm_one,hn])
  let u := unitOfNrm ζ hs
  have hnear := (mem_unitFilt_one_iff hball (u^(b-1))).mp (pow_q_sub_one_mem_unitFilt u)
  have hp : ζ^(b-1) = 1 := principal_root_eq_one hw hℓ hne (by rw [pow_right_comm,hζ,one_pow]) hnear
  have hd := hz.dvd_of_pow_eq_one (b-1) hp
  have hb : 1 ≤ b := by dsimp [b]; rw [q_eq_p_pow_f]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  simpa only [Nat.sub_add_cancel hb,zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1

/-- When the root moves the shell, allowing the full factor lattice
group increases the local gain by at least log p. The zero label has
order zero, so the change is an entire integral step. -/
theorem movingUnit_gain {P : Nat.Primes} (hw : residueChar w = P) {ζ : E} (hn : ‖ζ‖ = 1)
    (move : ¬ ∀ x ∈ Iut.logShell E P, ζ*x ∈ Iut.logShell E P) :
    Real.log P ≤ placeOrbitGain P w ζ := by
  have h0 : ordp K w ζ = 0 := by simp [ordp,hn]
  obtain ⟨m,hm,hfloor,hg⟩ := factorOrbit_with_gain (p := P) w hw (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  rw [h0,Int.floor_zero] at hfloor
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply move
    intro x hx
    have hmem : ζ*x ∈ factorOrbit P (.finite w) ζ :=
      ⟨LinearEquiv.refl ℚ_[P] _,Set.image_id _,x,hx,rfl⟩
    rw [hm,zpow_zero] at hmem
    change ζ*x ∈ (fun a : E => 1*a) '' Iut.logShell E P at hmem
    obtain ⟨z,hz,he⟩ := hmem
    change (1:E)*z = ζ*x at he
    rw [one_mul] at he
    exact he ▸ hz
  rw [hg,h0,zero_sub]
  have ht : 1 ≤ -(m:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ -m by omega)
  exact le_mul_of_one_le_left (Real.log_natCast_nonneg _) ht

/-- A failed unit-stability test changes the degree of any mixed tensor
packet containing this factor. Other slots and their ramification are
unrestricted. -/
theorem movingUnit_packet_volume {ι : Type} [Fintype ι] {P : Nat.Primes} (C : ι → Place K)
    (hc : ∀ j, IsOver K P (C j)) (l : ι) (ζ : completionAt K (finPart K (C l)))
    (hn : ‖ζ‖ = 1)
    (move : ¬ ∀ x ∈ Iut.logShell (completionAt K (finPart K (C l))) P,
      ζ*x ∈ Iut.logShell _ P) :
    let H := LocalTheory.leastHull (.finite P) C
    let V := componentVol (.finite P) C
    V (H (tensorLogShell P C)) + Real.log P ≤ V (H (⋃ φ ∈ tensorAut P C,
      φ '' (incl P C l _ (hW hc l) ζ • tensorLogShell P C))) := by
  intro H V
  rw [show V (H (⋃ φ ∈ tensorAut P C, φ '' _)) = _ from single_factor_volume C hc l ζ
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))]
  apply add_le_add_right
  have bound (v : Place K) (hv : IsOver K P v) (u : completionAt K (finPart K v)) (hu : ‖u‖ = 1)
      (hm : ¬ ∀ x ∈ Iut.logShell _ P, u*x ∈ Iut.logShell _ P) :
      Real.log P ≤ (orbitRadius P v u-logShellRadius (finPart K v) P)*Real.log P := by
    obtain ⟨w,rfl,hw⟩ := hv
    change completionAt K w at u
    change ‖u‖ = 1 at hu
    have h := movingUnit_gain (P := P) hw hu hm
    rw [placeOrbitGain,show ordp K w u = 0 by unfold ordp; rw [hu,Real.log_one,neg_zero,zero_div],add_zero] at h
    exact h
  exact bound _ (hc l) ζ hn move

/-- With the twists applied before (Ind2), the degree increase from
one moving branch survives pooling all norm-one representatives. -/
theorem movingUnit_pooled_volume {ι : Type} [Fintype ι] {P : Nat.Primes} (C : ι → Place K)
    (hc : ∀ j, IsOver K P (C j)) (l : ι) (U : Set (completionAt K (finPart K (C l))))
    (hu : ∀ ζ ∈ U, ‖ζ‖ = 1) {ζ} (hζ : ζ ∈ U)
    (move : ¬ ∀ x ∈ Iut.logShell (completionAt K (finPart K (C l))) P, ζ*x ∈ Iut.logShell _ P) :
    let H := LocalTheory.leastHull (.finite P) C
    let V := componentVol (.finite P) C
    V (H (tensorLogShell P C)) + Real.log P ≤ V (H (⋃ u ∈ U, ⋃ φ ∈ tensorAut P C,
      φ '' (incl P C l _ (hW hc l) u • tensorLogShell P C))) := by
  intro H V
  apply (movingUnit_packet_volume C hc l ζ (hu ζ hζ) move).trans
  let a := incl P C l _ (hW hc l) ζ
  have ha := (isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp ((hu ζ hζ).trans_ne one_ne_zero))).map
    (incl P C l _ (hW hc l))
  obtain ⟨hb,ho,hpos⟩ := smul_tensorLogShell_bounded_open_pos P C a ha
  have h₁ := iUnion_tensorAut_admissible P C hb ho hpos
  have h₂ := zeroLabel_pooled_admissible (hW hc l) hc U ⟨ζ,hζ⟩ hu
  exact componentVol_le_of_subset (LocalTheory.leastHull_mono (Set.subset_iUnion₂_of_subset ζ hζ subset_rfl) h₂)
    (admissible_haar_pos (LocalTheory.leastHull_admissible h₁))
    (admissible_haar_lt_top (LocalTheory.leastHull_admissible h₂))

end Obstruction

/-- Arithmetic certificates on the curve y²+xy=x³−27. The comparison
holds for every initial datum with this invariant, including the
realizations used for the unit obstruction. -/
theorem markedThree_curve_comparison (D : InitialThetaData.{0})
    (hj : D.E.j = algebraMap ℚ D.F (-1/314901)) :
    0 < D.rhsData.rhs - gap D ∧ SimultaneousInputVolume D := by
  have hden : (-1/314901 : ℚ).den = 314901 := by
    rw [neg_div,one_div,Rat.den_neg_eq_den,Rat.den_inv_of_ne_zero (by norm_num)]
    rfl
  exact recovery_of_large_denominator_prime D hj (by norm_num) (by norm_num)
    (P := 107) (by decide) (by decide) (by rw [hden]; decide) (by rw [hden]; decide)

theorem markedThree_frobenius_seven :
    1 + ((Finset.univ : Finset (ZMod 29 × ZMod 29)).filter
      (fun z => z.2^2+z.1*z.2 = z.1^3-27)).card = 26 ∧
    ∀ c : ZMod 7, c^2-4*c+29 ≠ 0 := by decide

end
end MochizukiABC
