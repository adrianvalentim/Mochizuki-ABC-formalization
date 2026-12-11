import MochizukiABC.LabelFiberSum
import MochizukiABC.PacketDivisor
import MochizukiABC.MarkedGaloisProcession
import Iut.Concrete.LocalEstimate

/-! A mixed prime test of IUT IV, Theorem 1.10, Step (v). We only ask
for one pure tensor per tuple and its transports under label changes.
The hypothesis on the transports distinguishes two readings of (Ind1). -/

namespace MochizukiABC

open Iut Iut.Wall Iut.LocalTheory NumberField
open scoped Pointwise Classical

noncomputable section
variable (D : InitialThetaData.{0}) (p : Nat.Primes)

abbrev MixedTuple (i : Fin (nC D)) :=
  InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)

/-- The local hull is in a fixed packet and contains the pointed sample
after every relabeling. We use the inverse map on the target tuple so no
dependent cast is needed. Each permutation acts on the entire packet. -/
def ContainsRelabeledSamples (U : Region D) : Prop :=
  ∀ i : Fin (nC D),
    (packet D.placeSect (InitialThetaData.Lab _ i) (.finite p)).IsHullRegion
      ((U i).region (.finite p)) ∧
    ∀ (τ : Equiv.Perm (InitialThetaData.Lab _ i)) (c : MixedTuple D p i),
      (ind1Reindex D.placeSect (.finite p) τ c).symm
          (D.scaleElt _ i p (c ∘ τ.symm)) ∈
        proj D.placeSect (.finite p) c ((U i).region (.finite p))

theorem ContainsRelabeledSamples.at_label {U : Region D} (h : ContainsRelabeledSamples D p U)
    (i : Fin (nC D)) (c : MixedTuple D p i) (l : InitialThetaData.Lab _ i) :
    D.scaleEltAt _ i p c l ∈ proj D.placeSect (.finite p) c ((U i).region (.finite p)) := by
  let d := InitialThetaData.distinguished _ i
  let τ := Equiv.swap l d
  have he : τ.symm d = l := Equiv.swap_apply_right _ _
  have ht := D.ind1Reindex_scaleEltAt _ i τ p c d
  rw [he] at ht
  have hm := (h i).2 τ c
  change (ind1Reindex _ _ τ c).symm (D.scaleEltAt _ i p (c ∘ τ.symm) d) ∈ _ at hm
  rwa [← ht, AlgEquiv.symm_apply_apply] at hm

private theorem sample_le_hull {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] (C : ι → Place K) {a b : Tensor K (.finite p) C}
    (ha : IsUnit a) (hb : IsUnit b) (h : a ∈ b • integral K (.finite p) C) :
    componentVol K (.finite p) C (a • integral K (.finite p) C) ≤
      componentVol K (.finite p) C (b • integral K (.finite p) C) := by
  apply componentVol_mono K _ _ _ _ ha hb
  obtain ⟨x,hx,rfl⟩ := h
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨x * y, LocalConstruct.mul_mem_integral p C hx hy, (mul_assoc b x y).symm⟩

/-- Local inputs for a single exceptional place above p. -/
structure MixedFiber (v : Fiber D.Fmod (.finite p)) : Prop where
  mass : weight D.Fmod (.finite p) v = 1/2
  pole : ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v)) = 12/7
  good : ∀ w : Fiber D.Fmod (.finite p), w ≠ v → D.qroot (sectPlace D.placeSect w) = 1
  diff : ∀ w : Fiber D.Fmod (.finite p), differentExponent D.Kt (sectPlace D.placeSect w) =
    if w = v then 34/35 else 0

/-- A single uncontracted slot forces the full integral structure into
the projected hull. Only the constant bad tuple can cost volume. -/
theorem mixed_capsule_lower {U : Region D} (h : ContainsRelabeledSamples D p U)
    {v : Fiber D.Fmod (.finite p)} (hv : MixedFiber D p v) (i : Fin (nC D)) :
    (1/2 : ℝ)^(i.val+2) * (-(((i.val+1 : ℕ) : ℝ)^2 * (12/7)) * Real.log p) ≤
      capsulePacketVolumes D U i (.finite p) := by
  have heqm : (∑ c : MixedTuple D p i, if ∀ l, c l = v then ∏ l, weight D.Fmod (.finite p) (c l) else 0) = (1/2 : ℝ) ^ (i.val+2) := by
    rw [Finset.sum_eq_single (fun _ => v)]
    · simp [hv.mass, LocalTheory.card_labelType]
    · exact fun c _ hne => if_neg fun hh => hne (funext hh)
    · simp
  rw [← heqm, Finset.sum_mul, capsulePacketVolumes_apply]
  rw [packetVol_eq]
  refine Finset.sum_le_sum fun c _ => ?_
  obtain ⟨a,ha,he⟩ := (h i).1
  let C := tuple D.placeSect (.finite p) c
  let b : Tensor D.Kt (.finite p) C := a c
  have hb : IsUnit b := ha c
  have heproj : proj D.placeSect (.finite p) c ((U i).region (.finite p)) = b • integral D.Kt (.finite p) C := by
    rw [he]
    let fam := fun w : MixedTuple D p i => (show Tensor D.Kt (.finite p) (tuple D.placeSect _ w) from a w) • integral D.Kt (.finite p) (tuple D.placeSect _ w)
    exact proj_productRegion D.placeSect _ fam (fun w => ⟨_, Set.smul_mem_smul_set (one_mem_integral D.Kt _ _)⟩) c
  rw [heproj]
  have hs (l) : D.scaleEltAt _ i p c l ∈ b • integral D.Kt (.finite p) C := by
    rw [← heproj]
    exact h.at_label D p i c l
  have hw : 0 ≤ ∏ l, weight D.Fmod (.finite p) (c l) :=
    Finset.prod_nonneg fun l _ => (weight_pos _ _ _).le
  by_cases hc : ∀ l, c l = v
  · rw [if_pos hc]
    apply mul_le_mul_of_nonneg_left _ hw
    have hq := Wall.componentVol_scaleElt D i p c
    rw [hc, hv.pole] at hq
    exact hq.symm.trans_le (sample_le_hull p C (D.isUnit_scaleElt _ i p c) hb (hs _))
  · rw [if_neg hc, zero_mul]
    apply mul_nonneg hw
    obtain ⟨l,hl⟩ := not_forall.mp hc
    have hs1 := hs l
    unfold InitialThetaData.scaleEltAt at hs1
    rw [hv.good _ hl, one_pow, map_one] at hs1
    have ht := sample_le_hull p C isUnit_one hb hs1
    rwa [one_smul, componentVol_integral] at ht

theorem mixed_packet_lower {U : Region D} (h : ContainsRelabeledSamples D p U)
    {v : Fiber D.Fmod (.finite p)} (hv : MixedFiber D p v) (hℓ : D.ℓ = 7) :
    -(3/4) * Real.log p ≤ packetMean D U (.finite p) := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (Finset.sum_le_sum
    (s := Finset.univ) fun i _ => mixed_capsule_lower D p h hv i) (Nat.cast_nonneg (nC D)))
  have hn : nC D = 3 := by unfold nC; rw [hℓ]
  rw [hn]
  norm_num [Fin.sum_univ_succ]
  linarith

theorem mixed_prime_invariants {v : Fiber D.Fmod (.finite p)} (hv : MixedFiber D p v)
    (hℓ : D.ℓ = 7) :
    D.logDK p = 17/35 * Real.log p ∧ (concreteVariantData D).logQAt p = 12 * Real.log p := by
  constructor
  · rw [D.logDK_sect, Finset.sum_eq_single v]
    · rw [hv.mass, hv.diff, if_pos rfl]; ring
    · intro w _ hne
      rw [hv.diff, if_neg hne, mul_zero, zero_mul]
    · simp
  · rw [D.logQAt_eq_sect, Finset.sum_eq_single v]
    · rw [hv.mass, hv.pole, hℓ]; norm_num; ring
    · intro w _ hne
      rw [hv.good w hne]
      simp [ordp]
    · simp

/-- Even the last, relaxed local upper bound of Step (v) is strictly too
small when the small-prime indicator vanishes. -/
theorem mixed_step_v_failure {U : Region D} (h : ContainsRelabeledSamples D p U)
    {v : Fiber D.Fmod (.finite p)} (hv : MixedFiber D p v) (hℓ : D.ℓ = 7)
    (hp : D.invariants.ι p = 0) :
    (D.ℓ + 5 : ℝ)/4 * D.logDK p - (D.ℓ + 1 : ℝ)/24 * (concreteVariantData D).logQAt p +
        Real.log p + (D.ℓ + 5 : ℝ) * D.invariants.lmod * D.invariants.ι p <
      packetMean D U (.finite p) ∧
    (D.ℓ + 1 : ℝ)/4 * ((1 + 4/(D.ℓ : ℝ)) * D.logDK p -
        1/6 * (concreteVariantData D).logQAt p + 4/(D.ℓ : ℝ) * Real.log p +
        20/3 * D.invariants.lmod * D.invariants.ι p) < packetMean D U (.finite p) := by
  obtain ⟨hd,hq⟩ := mixed_prime_invariants D p hv hℓ
  have hl := mixed_packet_lower D p h hv hℓ
  have hpos := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast p.2.one_lt)
  rw [hp, hd, hq, hℓ]
  norm_num
  constructor <;> linarith only [hl, hpos]

/-- The project's literal union realizes the sample hypothesis with the
identity lattice map and the tensor of ones as the argument. -/
theorem literal_contains_relabeled :
    ContainsRelabeledSamples D p D.rhsDataLit.thetaHull := by
  intro i
  let S := InitialThetaData.litLabels (nC D) i
  have hadm (c : MixedTuple D p i) := D.thetaComponentOn_admissible _ i S
    (InitialThetaData.litLabels_nonempty _ i) (.finite p) c
  constructor
  · exact isHullRegion_of_mem_hullRegions D.placeSect _ _ _
      (((hull D.placeSect (nC D)).system i (.finite p)).hull_mem_hullRegions
        ⟨D.thetaComponentOn _ i S (.finite p), hadm, rfl⟩)
  intro τ c
  have ht := D.ind1Reindex_scaleEltAt _ i τ p c (InitialThetaData.distinguished _ i)
  unfold InitialThetaData.scaleElt
  rw [← ht, AlgEquiv.symm_apply_apply]
  rw [show proj D.placeSect (.finite p) c ((D.rhsDataLit.thetaHull i).region (.finite p)) =
        leastHull (.finite p) (tuple D.placeSect _ c) (D.thetaComponentOn _ i S (.finite p) c)
      from proj_hull_productRegion D.placeSect _ i _ _ hadm c]
  apply subset_leastHull (hadm c)
  apply Set.mem_iUnion₂.mpr
  refine ⟨id, id_mem_indAut D.Kt _ _, _, ?_, rfl⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨τ.symm (InitialThetaData.distinguished _ i), Set.mem_univ _, 1, ?_, mul_one _⟩
  exact Submodule.subset_span (LocalConstruct.one_mem_logShellSet p _)

/-- At a mixed fiber even the pinned local certificate for the four-label
capsule cannot be used as an upper bound for the literal hull. -/
theorem literal_exceeds_capsule_bound {v : Fiber D.Fmod (.finite p)} (hv : MixedFiber D p v)
    (hℓ : D.ℓ = 7) (hp : D.invariants.ι p = 0) :
    ∃ i : Fin (nC D), i.val = 2 ∧ D.invariants.capsuleBound (i.val+2) p <
      capsulePacketVolumes D D.rhsDataLit.thetaHull i (.finite p) := by
  have hn : nC D = 3 := by unfold nC; rw [hℓ]
  let i : Fin (nC D) := ⟨2, by omega⟩
  refine ⟨i, rfl, lt_of_lt_of_le ?_ (mixed_capsule_lower D p (literal_contains_relabeled D p) hv i)⟩
  obtain ⟨hd, hq⟩ := mixed_prime_invariants D p hv hℓ
  have hpos := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast p.2.one_lt)
  change (4 : ℝ) * D.logDK p - (4 - 1 : ℝ)^2 / (2 * D.ℓ) * (concreteVariantData D).logQAt p +
    Real.log p + 4 * (4 + 1 : ℝ) * D.invariants.lmod * D.invariants.ι p < _
  rw [hp, hd, hq, hℓ]
  norm_num [i]
  linarith only [hpos]

open Iut.Frobenioid Iut.Multiradial Iut.Multiradial.PrimeStrip Iut.Multiradial.Theater CategoryTheory in
/-- Any label permutation has a representative with identity local maps in
the capsule-full poly-isomorphism. -/
theorem identity_over_capsule_permutation {J : Type} (v : Vnon D) (τ : Equiv.Perm J) :
    ∃ m : CapMor (fun _ : J => DVdash D v) (fun _ : J => DVdash D v)
        (fun _ => Gv D v) (fun _ => Gv D v) τ.toEmbedding,
      (∀ j, Induces (OrbitObj.equivOfIso (ContinuousMulEquiv.refl (Gv D v))) (m j)) ∧
      ⟨_, m⟩ ∈ capFullIso _ _ _ _ τ := by
  let e := ContinuousMulEquiv.refl (Gv D v)
  let t : GalTriple (DVdash D v) (DVdash D v) (Gv D v) (Gv D v) :=
    ⟨CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl,
      ContinuousMonoidHom.toContinuousMonoidHom e⟩
  have h : Induces (OrbitObj.equivOfIso e) (GalMor.mk t) :=
    ⟨t, e, rfl, fun _ => rfl, ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩
  exact ⟨fun _ => GalMor.mk t, fun _ => h, _, fun _ => ⟨_, h⟩, rfl⟩

/-- The native pointed samples suffice if the projected hull is natural
under the whole label action. This asks for no choice of a common point
across distinct representatives. -/
theorem relabeled_of_natural_hull (U : Region D)
    (hh : ∀ i : Fin (nC D),
      (packet D.placeSect (InitialThetaData.Lab _ i) (.finite p)).IsHullRegion
        ((U i).region (.finite p)))
    (hn : ∀ (i : Fin (nC D)) (c : MixedTuple D p i),
      D.scaleElt _ i p c ∈ proj D.placeSect (.finite p) c ((U i).region (.finite p)))
    (he : ∀ (i : Fin (nC D)) (τ : Equiv.Perm (InitialThetaData.Lab _ i)) (c : MixedTuple D p i),
      ind1Reindex D.placeSect (.finite p) τ c ''
        proj D.placeSect (.finite p) c ((U i).region (.finite p)) =
        proj D.placeSect (.finite p) (c ∘ τ.symm) ((U i).region (.finite p))) :
    ContainsRelabeledSamples D p U := by
  refine fun i => ⟨hh i, fun τ c => ?_⟩
  have h := hn i (c ∘ τ.symm)
  rw [← he i τ c] at h
  obtain ⟨y,hy,hy'⟩ := h
  rwa [← hy', AlgEquiv.symm_apply_apply]

/-- At the stated split prime the two actual packet volumes lie strictly
on opposite sides of the same Step (v) bound. -/
theorem mixed_capsule_separation (TA : TowerArithmetic D)
    {v : Fiber D.Fmod (.finite p)} (hv : MixedFiber D p v)
    (hℓ : D.ℓ = 7) (hm : D.dmod = 2) (hp : p.val = 7840081) :
    ∃ i : Fin (nC D), i.val = 2 ∧
      capsulePacketVolumes D D.rhsData.thetaHull i (.finite p) ≤
        D.invariants.capsuleBound (i.val+2) p ∧
      D.invariants.capsuleBound (i.val+2) p <
        capsulePacketVolumes D D.rhsDataLit.thetaHull i (.finite p) := by
  have hι : D.invariants.ι p = 0 := by
    change (if p.val ≤ 552960 * D.dmod * D.ℓ then (1 : ℝ) else 0) = 0
    norm_num [hp,hm,hℓ]
  have hdst : p.val ∈ D.invariants.dst := by
    by_contra hn
    have h0 := D.logDK_eq_zero p hn
    have hd := (mixed_prime_invariants D p hv hℓ).1
    have hpos := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast p.2.one_lt)
    linarith
  obtain ⟨i,hi,ht⟩ := literal_exceeds_capsule_bound D p hv hℓ hι
  refine ⟨i,hi,?_,ht⟩
  have h := TA.localEstimate.packetVol_hull_le i (.finite p)
  change _ ≤ (if p.val ∈ D.invariants.dst then
    D.invariants.capsuleBound ((Procession.standard (nC D)).capsule i).card p else 0) at h
  rw [if_pos hdst, Procession.standard_capsule_card] at h
  exact h

end
end MochizukiABC
