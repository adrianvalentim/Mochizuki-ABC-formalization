import MochizukiABC.PilotTransport

namespace MochizukiABC

open Iut Iut.Wall Iut.LocalTheory

noncomputable section

variable (D : InitialThetaData.{0})

/-- A tensor component is specified by a capsule, a rational place, and the
tuple of places in that capsule. -/
abbrev PilotComponent := (i : Fin (nC D)) × (v : RationalPlace) ×
  (InitialThetaData.Lab (nC D) i → Fiber D.Fmod v)

/-- The normalized Haar log-volume of one actual projected component. -/
def projectedLogVolume (U : Region D) (c : PilotComponent D) : ℝ :=
  LocalConstruct.componentVol c.2.1 (tuple D.placeSect c.2.1 c.2.2)
    (proj D.placeSect c.2.1 c.2.2 ((U c.1).region c.2.1))

/-- The positive changes from V to U within one packet, weighted by the
product of the normalized local degrees of the tuple entries. -/
def packetVolumeGain (U V : Region D) (i : Fin (nC D)) (v : RationalPlace) : ℝ :=
  ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v, tupleWeight v c *
    max 0 (projectedLogVolume D U ⟨i,v,c⟩ - projectedLogVolume D V ⟨i,v,c⟩)

/-- The procession average of all positive component changes from V to U. -/
def componentVolumeGain (U V : Region D) : ℝ :=
  (∑ i : Fin (nC D), ∑ᶠ v : RationalPlace, packetVolumeGain D U V i v) / nC D

private theorem packetVolumeGain_nonneg (U V : Region D) (i : Fin (nC D)) (v : RationalPlace) :
    0 ≤ packetVolumeGain D U V i v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    (le_max_left _ _)

/-- Two restricted-product regions agree outside the union of their finite
exceptional sets, even before summing positive changes within a packet. -/
theorem finite_support_packetVolumeGain (U V : Region D) (i : Fin (nC D)) :
    (Function.support (packetVolumeGain D U V i)).Finite := by
  classical
  refine ((U i).finiteSupport.union (V i).finiteSupport).subset ?_
  intro v hv
  by_contra h
  have hu : (U i).region v = ((VC D).packet i v).integralRegion :=
    by_contra fun hn => h (Or.inl hn)
  have hw : (V i).region v = ((VC D).packet i v).integralRegion :=
    by_contra fun hn => h (Or.inr hn)
  apply hv
  simp [packetVolumeGain,projectedLogVolume,hu,hw]

/-- The total log-volume change is the difference of the positive and
negative component changes, each formed before the tuple and capsule averages. -/
theorem logVol_sub_eq_componentVolumeGain_sub (U V : Region D) :
    logVol D U - logVol D V = componentVolumeGain D U V - componentVolumeGain D V U := by
  classical
  let vol := LocalTheory.vol D.placeSect (nC D)
  let f (W : Region D) (i : Fin (nC D)) (v : RationalPlace) := vol.packetVol i v ((W i).region v)
  have hplace (i : Fin (nC D)) (v : RationalPlace) :
      f U i v-f V i v = packetVolumeGain D U V i v - packetVolumeGain D V U i v := by
    dsimp only [f,vol]
    rw [packetVol_eq,packetVol_eq]
    unfold packetVolumeGain
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    change _ * projectedLogVolume D U ⟨i,v,c⟩ - _ * projectedLogVolume D V ⟨i,v,c⟩ = _
    rw [← mul_sub,← mul_sub]
    congr 1
    grind
  change (∑ i, ∑ᶠ v, f U i v)/(nC D:ℝ) - (∑ i, ∑ᶠ v, f V i v)/(nC D:ℝ) = _
  unfold componentVolumeGain
  rw [← sub_div,← sub_div,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finsum_sub_distrib (vol.finite_support_packetVol (U i)) (vol.finite_support_packetVol (V i)),
    ← finsum_sub_distrib (finite_support_packetVolumeGain D U V i) (finite_support_packetVolumeGain D V U i)]
  exact finsum_congr (hplace i)

/-- A strict increase in a single component supplies its full weighted
increase, divided only by the procession length, to the aggregate gain. -/
theorem component_le_componentVolumeGain (U V : Region D) (c : PilotComponent D) :
    tupleWeight c.2.1 c.2.2 * max 0 (projectedLogVolume D U c - projectedLogVolume D V c) / nC D ≤
      componentVolumeGain D U V := by
  obtain ⟨i,v,c⟩ := c
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ packetVolumeGain D U V i v := Finset.single_le_sum
      (fun d _ => mul_nonneg (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le) (le_max_left _ _)) (Finset.mem_univ c)
    _ ≤ ∑ᶠ q, packetVolumeGain D U V i q :=
      single_le_finsum v (finite_support_packetVolumeGain D U V i) (packetVolumeGain_nonneg D U V i)
    _ ≤ _ := Finset.single_le_sum (fun j _ => finsum_nonneg (packetVolumeGain_nonneg D U V j)) (Finset.mem_univ i)

/-- Because all tuple weights are strictly positive, the aggregate gain is
positive exactly when at least one normalized component increases. -/
theorem componentVolumeGain_pos_iff (U V : Region D) :
    0 < componentVolumeGain D U V ↔ ∃ c : PilotComponent D, projectedLogVolume D V c < projectedLogVolume D U c := by
  constructor
  · contrapose!
    intro h
    have hg (i : Fin (nC D)) (v : RationalPlace) : packetVolumeGain D U V i v = 0 := by
      unfold packetVolumeGain
      apply Finset.sum_eq_zero
      intro c _
      rw [max_eq_left (sub_nonpos.mpr (h ⟨i,v,c⟩)),mul_zero]
    simp [componentVolumeGain,hg]
  · rintro ⟨c,hc⟩
    apply lt_of_lt_of_le _ (component_le_componentVolumeGain D U V c)
    exact div_pos (mul_pos (Finset.prod_pos fun _ _ => weight_pos _ _ _)
      ((sub_pos.mpr hc).trans_le (le_max_right _ _))) (by exact_mod_cast nC_pos D)

/-- Equal-volume recovery inside a designated hull with the canonical input
excluded necessarily loses normalized log-volume at a finite tuple and gains it
at a distinct tuple. The total weighted gain equals the total weighted loss. -/
theorem equal_volume_pilot_compensation {U : Region D} (hU : IsAdelic D U) (hu : InHullOfImage D U)
    (he : logVol D U = logVol D (qRegion D)) (hq : ¬ InHullOfImage D (qRegion D)) :
    componentVolumeGain D U (qRegion D) = componentVolumeGain D (qRegion D) U ∧
    0 < componentVolumeGain D U (qRegion D) ∧
    ∃ (i : Fin (nC D)) (p : Nat.Primes)
      (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) (d : PilotComponent D),
      (⟨i,.finite p,c⟩ : PilotComponent D) ≠ d ∧
      projectedLogVolume D U ⟨i,.finite p,c⟩ < projectedLogVolume D (qRegion D) ⟨i,.finite p,c⟩ ∧
      projectedLogVolume D (qRegion D) d < projectedLogVolume D U d := by
  obtain ⟨i,p,c,hc⟩ := inHullOfImage_exists_finite_volume_loss D hU hu hq
  let a : PilotComponent D := ⟨i,.finite p,c⟩
  change projectedLogVolume D U a < projectedLogVolume D (qRegion D) a at hc
  have hbal := logVol_sub_eq_componentVolumeGain_sub D U (qRegion D)
  rw [he,sub_self] at hbal
  have heq := sub_eq_zero.mp hbal.symm
  have hgain := (componentVolumeGain_pos_iff D (qRegion D) U).mpr ⟨a,hc⟩
  rw [← heq] at hgain
  obtain ⟨d,hd⟩ := (componentVolumeGain_pos_iff D U (qRegion D)).mp hgain
  refine ⟨heq,hgain,i,p,c,d,?_,hc,hd⟩
  intro had
  have he' : a = d := had
  exact (hc.trans (he' ▸ hd)).false

private theorem projectedLogVolume_mono {U V : Region D} (hU : IsAdelic D U) (hV : IsAdelic D V)
    (hsub : ∀ i, U i ≤ V i) (x : PilotComponent D) :
    projectedLogVolume D U x ≤ projectedLogVolume D V x := by
  obtain ⟨i,v,c⟩ := x
  apply LocalConstruct.componentVol_le_of_subset (Set.image_mono (hsub i v))
  · change 0 < LocalConstruct.haar v (tuple D.placeSect v c) (proj D.placeSect v c ((U i).region v))
    obtain ⟨f,hf,he⟩ := hU i v
    rw [he,proj_productRegion D.placeSect v f (fun d => admissible_nonempty D.Kt _ _ _ (hf d))]
    exact LocalConstruct.admissible_haar_pos (hf c)
  · change LocalConstruct.haar v (tuple D.placeSect v c) (proj D.placeSect v c ((V i).region v)) < ⊤
    obtain ⟨f,hf,he⟩ := hV i v
    rw [he,proj_productRegion D.placeSect v f (fun d => admissible_nonempty D.Kt _ _ _ (hf d))]
    exact LocalConstruct.admissible_haar_lt_top (hf c)

/-- Enlarging the reference region can only reduce the total positive change. -/
theorem componentVolumeGain_antitone (Q : Region D) {U V : Region D}
    (hU : IsAdelic D U) (hV : IsAdelic D V) (hsub : ∀ i, U i ≤ V i) :
    componentVolumeGain D Q V ≤ componentVolumeGain D Q U := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  apply finsum_le_finsum' (finite_support_packetVolumeGain D Q V i)
    (finite_support_packetVolumeGain D Q U i)
  intro v
  apply Finset.sum_le_sum
  intro c _
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
  exact max_le_max_left _ (sub_le_sub_left (projectedLogVolume_mono D hU hV hsub ⟨i,v,c⟩) _)

/-- A single designated hull realizes the least one-sided component loss. When the
marked input is excluded, that minimum is positive. A witness whose global log-volume
falls short by at most ε must gain at least the same minimum minus ε. -/
theorem excluded_pilot_approximate_compensation (hq : ¬ InHullOfImage D (qRegion D)) :
    ∃ l : ∀ i, InitialThetaData.Lab (nC D) i,
      let δ := componentVolumeGain D (qRegion D) (hullOf D (thetaImage D l))
      0 < δ ∧ (∀ l', δ ≤ componentVolumeGain D (qRegion D) (hullOf D (thetaImage D l'))) ∧
        ∀ U : Region D, IsAdelic D U → InHullOfImage D U →
          δ ≤ componentVolumeGain D (qRegion D) U ∧
            ∀ ε : ℝ, logVol D (qRegion D) - ε ≤ logVol D U →
              δ - ε ≤ componentVolumeGain D U (qRegion D) := by
  classical
  let f (l : ∀ i, InitialThetaData.Lab (nC D) i) := componentVolumeGain D (qRegion D) (hullOf D (thetaImage D l))
  obtain ⟨l,_,hmin⟩ := Finset.exists_min_image Finset.univ f
    ⟨InitialThetaData.distinguished (nC D),Finset.mem_univ _⟩
  obtain ⟨i,p,c,hc⟩ := exists_finite_component_loss_of_qRegion_excluded D hq l
  refine ⟨l,(componentVolumeGain_pos_iff D _ _).mpr ⟨⟨i,.finite p,c⟩,hc⟩,
    fun l' => hmin l' (Finset.mem_univ _),?_⟩
  intro U hU hu
  obtain ⟨l',hsub⟩ := hu
  have hloss := (hmin l' (Finset.mem_univ _)).trans (componentVolumeGain_antitone D _ hU
    (isAdmissible_hullOf D _ (thetaImage_isAdmissible D l')) hsub)
  refine ⟨hloss,fun ε hε => ?_⟩
  change f l - ε ≤ _
  linarith only [hloss,hε,logVol_sub_eq_componentVolumeGain_sub D U (qRegion D)]

/-- The loss cannot approach zero as equal-volume witnesses or label choices vary.
One designated image attains the smallest deficit against the marked input among
all the image hulls, and that positive deficit bounds every witness's total gain. -/
theorem excluded_pilot_uniform_compensation (hq : ¬ InHullOfImage D (qRegion D)) :
    ∃ l : ∀ i, InitialThetaData.Lab (nC D) i,
      let δ := componentVolumeGain D (qRegion D) (hullOf D (thetaImage D l))
      0 < δ ∧
        (∀ l', δ ≤ componentVolumeGain D (qRegion D) (hullOf D (thetaImage D l'))) ∧
        ∀ U : Region D, IsAdelic D U → InHullOfImage D U → logVol D U = logVol D (qRegion D) →
          δ ≤ componentVolumeGain D U (qRegion D) := by
  obtain ⟨l,hδ,hmin,h⟩ := excluded_pilot_approximate_compensation D hq
  refine ⟨l,hδ,hmin,fun U hU hu he => ?_⟩
  simpa only [sub_zero] using (h U hU hu).2 0 (by rw [sub_zero,he])

/-- The marked region is contained in a designated image hull exactly when adelic
witnesses can approximate it arbitrarily closely in one-sided component loss.
The witnesses may use different label choices at each tolerance. -/
theorem qRegion_inHullOfImage_iff_component_approximation :
    InHullOfImage D (qRegion D) ↔ ∀ ε : ℝ, 0 < ε → ∃ U : Region D,
      IsAdelic D U ∧ InHullOfImage D U ∧ componentVolumeGain D (qRegion D) U ≤ ε := by
  constructor
  · intro h ε hε
    refine ⟨qRegion D,isAdelic_qRegion D,h,?_⟩
    simpa [componentVolumeGain,packetVolumeGain] using hε.le
  · intro h
    by_contra hn
    obtain ⟨l,hδ,_,hmin⟩ := excluded_pilot_approximate_compensation D hn
    let δ := componentVolumeGain D (qRegion D) (hullOf D (thetaImage D l))
    have hpos : 0 < δ := hδ
    obtain ⟨U,hU,hu,hsmall⟩ := h (δ/2) (by positivity)
    have hlarge : δ ≤ componentVolumeGain D (qRegion D) U := (hmin U hU hu).1
    linarith only [hpos,hlarge,hsmall]

end

end MochizukiABC
