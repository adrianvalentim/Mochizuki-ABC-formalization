import MochizukiABC.CanonicalFamily
import MochizukiABC.RationalPilotDivisor
import Iut.Concrete.Literal

/-!
# Label choice in the local log-volume

IUT III, Corollary 3.12 takes the hull of possible images. IUT IV, Theorem 1.10,
steps (iv)–(v) uses the distinguished label. The pinned model formalizes both
readings. The finite single-label hulls are ordered by their orbit shifts.
Taking their tuple-wise maximum gives the exact global difference and a
local obstruction to containment of the canonical q-region.
-/

namespace MochizukiABC

open Iut Iut.Wall Iut.WallEquiv Iut.LocalTheory NumberField
open scoped Pointwise

noncomputable section
variable (D : InitialThetaData.{0})

/-- Normalized log-volume after taking the least hull over a set of label positions. -/
def labelHullVolume (i : Fin (nC D)) (v : RationalPlace)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) (S : Set (InitialThetaData.Lab (nC D) i)) : ℝ :=
  LocalTheory.componentVol D.Kt v (tuple D.placeSect v c) (leastHull v (tuple D.placeSect v c)
    (D.thetaComponentOn (nC D) i S v c))

theorem labelHullVolume_mono (i : Fin (nC D)) (v : RationalPlace)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) {S T : Set (InitialThetaData.Lab (nC D) i)}
    (hne : S.Nonempty) (hST : S ⊆ T) :
    labelHullVolume D i v c S ≤ labelHullVolume D i v c T := by
  have ht := D.thetaComponentOn_admissible _ i T (hne.mono hST) v c
  exact LocalConstruct.componentVol_le_of_subset
    (leastHull_mono (D.thetaComponentOn_mono _ i hST v c) ht)
    (LocalConstruct.admissible_haar_pos (leastHull_admissible (D.thetaComponentOn_admissible _ i S hne v c)))
    (LocalConstruct.admissible_haar_lt_top (leastHull_admissible ht))

/-- A label with q-root one puts the unscaled tensor-product shell in the
literal region. The designated label may instead contract by an integer power of p. -/
theorem mixedLabelVolume_loss (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))
    (l : InitialThetaData.Lab (nC D) i) (hgood : D.qroot (sectPlace D.placeSect (c l)) = 1) :
    let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
    let m := ⌊thetaOrder D i w -
      (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋
    (m : ℝ) * Real.log p ≤
      labelHullVolume D i (.finite p) c (InitialThetaData.litLabels _ i) -
        labelHullVolume D i (.finite p) c (InitialThetaData.ivLabels _ i) := by
  dsimp only
  let C := tuple D.placeSect (.finite p) c
  let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
  let v := thetaOrder D i w
  let m := ⌊v - (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋
  let shellVol := LocalConstruct.componentVol (.finite p) C (leastHull (.finite p) C (shell D.Kt p C))
  have hscale : D.scaleEltAt (nC D) i p c l = 1 := by
    unfold InitialThetaData.scaleEltAt
    rw [hgood, one_pow, map_one]
  have hsub : shell D.Kt p C ⊆ D.thetaFiniteOn (nC D) i (InitialThetaData.litLabels _ i) p c := by
    intro x hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨id, id_mem_indAut D.Kt _ _, x, ?_, rfl⟩
    apply Set.mem_iUnion₂.mpr
    exact ⟨l, Set.mem_univ _, by simpa only [hscale, one_smul] using hx⟩
  have ht := D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i) (.finite p) c
  have hs := leastHull_admissible (shell_admissible (K := D.Kt) p C)
  have hlit : shellVol ≤ labelHullVolume D i (.finite p) c (InitialThetaData.litLabels _ i) :=
    LocalConstruct.componentVol_le_of_subset (leastHull_mono hsub ht)
      (LocalConstruct.admissible_haar_pos hs) (LocalConstruct.admissible_haar_lt_top (leastHull_admissible ht))
  have h := ind2Term_le D i p c
  change labelHullVolume D i (.finite p) c (InitialThetaData.ivLabels _ i) -
    LocalConstruct.componentVol (.finite p) C (D.scaleElt (nC D) i p c •
      leastHull (.finite p) C (shell D.Kt p C)) ≤ (v - m) * Real.log p at h
  rw [LocalConstruct.componentVol_units_smul (D.isUnit_scaleElt _ i p c)
    (LocalConstruct.admissible_haar_pos hs) (LocalConstruct.admissible_haar_lt_top hs)] at h
  have hq := Wall.componentVol_scaleElt D i p c
  change LocalConstruct.componentVol (.finite p) C (_ • LocalConstruct.integralAt (.finite p) C) = _ at hq
  rw [hq] at h
  have hqord : v = ((i.val + 1 : ℕ) : ℝ) ^ 2 * ordp D.Kt w (D.qroot w) := by
    unfold v thetaOrder
    rw [LocalTheory.ordp_pow D.Kt _ _ (D.qroot_ne_zero _)]
    push_cast
    ring
  change labelHullVolume D i (.finite p) c (InitialThetaData.ivLabels _ i) -
    (-(((i.val + 1 : ℕ) : ℝ) ^ 2 * ordp D.Kt w (D.qroot w)) * Real.log p + shellVol) ≤ _ at h
  rw [← hqord] at h
  change (m : ℝ) * Real.log p ≤ _
  linarith only [h, hlit]

private theorem labelPacket_eq
    (S : ∀ i : Fin (nC D), Set (InitialThetaData.Lab (nC D) i)) (hne : ∀ i, (S i).Nonempty)
    (i : Fin (nC D)) (v : RationalPlace) :
    (vol D.placeSect (nC D)).packetVol i v (((D.rhsDataOn S hne).thetaHull i).region v) =
      ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v, tupleWeight v c * labelHullVolume D i v c (S i) := by
  rw [packetVol_eq]
  refine Finset.sum_congr rfl fun c _ => ?_
  apply congrArg (tupleWeight v c * ·)
  apply congrArg (LocalTheory.componentVol _ _ _)
  exact proj_hull_productRegion D.placeSect (nC D) i v
    (fun c => D.thetaComponentOn _ i (S i) v c) (fun c => D.thetaComponentOn_admissible _ i _ (hne i) v c) c

/-- After the prescribed tuple weights and procession normalization, a discrepancy
at one component gives a lower bound for the difference of the two global readings. -/
theorem labelComponent_loss_le_global (i : Fin (nC D)) (v : RationalPlace)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) :
    tupleWeight v c * (labelHullVolume D i v c (InitialThetaData.litLabels _ i) -
        labelHullVolume D i v c (InitialThetaData.ivLabels _ i)) / nC D ≤
      D.rhsDataLit.rhs - D.rhsData.rhs := by
  classical
  let V := vol D.placeSect (nC D)
  let A (i : Fin (nC D)) (v : RationalPlace) := V.packetVol i v ((D.rhsDataLit.thetaHull i).region v)
  let B (i : Fin (nC D)) (v : RationalPlace) := V.packetVol i v ((D.rhsData.thetaHull i).region v)
  let Δ (i : Fin (nC D)) (v : RationalPlace) (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) :=
    tupleWeight v c * (labelHullVolume D i v c (InitialThetaData.litLabels _ i) -
      labelHullVolume D i v c (InitialThetaData.ivLabels _ i))
  have hΔ (i v c) : 0 ≤ Δ i v c := mul_nonneg (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
    (sub_nonneg.mpr (labelHullVolume_mono D i v c (InitialThetaData.ivLabels_nonempty _ i)
      (InitialThetaData.ivLabels_subset_litLabels _ i)))
  have hdiff (i v) : A i v - B i v = ∑ c, Δ i v c := by
    rw [show A i v = _ from labelPacket_eq D _ (InitialThetaData.litLabels_nonempty _) i v,
      show B i v = _ from labelPacket_eq D _ (InitialThetaData.ivLabels_nonempty _) i v,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => (mul_sub ..).symm
  have hp (i v) : 0 ≤ A i v - B i v := (hdiff i v).symm ▸ Finset.sum_nonneg fun c _ => hΔ i v c
  have hA (i) : (Function.support (A i)).Finite := V.finite_support_packetVol _
  have hB (i) : (Function.support (B i)).Finite := V.finite_support_packetVol _
  have hfs (i) : (Function.support (fun v => A i v - B i v)).Finite :=
    ((hA i).union (hB i)).subset (Function.support_sub _ _)
  change Δ i v c / _ ≤ (∑ j, ∑ᶠ q, A j q) / (nC D : ℝ) - (∑ j, ∑ᶠ q, B j q) / (nC D : ℝ)
  rw [← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← finsum_sub_distrib (hA _) (hB _)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc Δ i v c ≤ ∑ t, Δ i v t := Finset.single_le_sum (fun t _ => hΔ i v t) (Finset.mem_univ c)
    _ = A i v - B i v := (hdiff i v).symm
    _ ≤ ∑ᶠ q, (A i q - B i q) := single_le_finsum _ (hfs i) (hp i)
    _ ≤ _ := Finset.single_le_sum (fun j _ => finsum_nonneg (hp j)) (Finset.mem_univ i)

/-- A good section place and a sufficiently contracted designated place over
the same rational prime force a strict separation in the global right-hand sides. -/
theorem rhs_lt_literal_of_mixed_places (i : Fin (nC D)) (p : Nat.Primes)
    (g b : Fiber D.Fmod (.finite p))
    (hg : D.qroot (sectPlace D.placeSect g) = 1)
    (hb : let w := sectPlace D.placeSect b
      1 ≤ thetaOrder D i w - (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))) :
    D.rhsData.rhs < D.rhsDataLit.rhs := by
  classical
  let d := InitialThetaData.distinguished (nC D) i
  let z : InitialThetaData.Lab (nC D) i := ⟨0, by simp [Procession.standard, procLabels]⟩
  let c := Function.update (fun _ => g) d b
  have hz : c z = g := Function.update_of_ne (zero_ne_distinguished D i) ..
  have hd : c d = b := Function.update_self ..
  have h := mixedLabelVolume_loss D i p c z (hz ▸ hg)
  dsimp only at h
  change (⌊thetaOrder D i (sectPlace D.placeSect (c d)) -
    (logLatticeA p (ramIdx D.Kt (sectPlace D.placeSect (c d))) +
      logLatticeB p (ramIdx D.Kt (sectPlace D.placeSect (c d))))⌋ : ℝ) * Real.log p ≤ _ at h
  rw [hd] at h
  let w := sectPlace D.placeSect b
  let m := ⌊thetaOrder D i w - (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋
  have hm : (1 : ℤ) ≤ m := Int.le_floor.mpr (by simpa using hb)
  have hpos : 0 < (m : ℝ) * Real.log p :=
    mul_pos (by exact_mod_cast (show 0 < m by omega)) (Real.log_pos (by exact_mod_cast p.2.one_lt))
  have hloss := labelComponent_loss_le_global D i (.finite p) c
  have hweight : 0 < tupleWeight (.finite p) c := Finset.prod_pos fun _ _ => weight_pos _ _ _
  exact sub_pos.mp (lt_of_lt_of_le (div_pos (mul_pos hweight (hpos.trans_le h))
    (by exact_mod_cast nC_pos D)) hloss)

section FiniteLabelHulls

open LocalConstruct

variable (i : Fin (nC D)) (p : Nat.Primes)
  (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))

local notation "L" => InitialThetaData.Lab (nC D) i
local notation "C" => tuple D.placeSect (RationalPlace.finite p) c
local notation "hc" => tuple_isOver D.placeSect p c
local notation "W" => fun j => finPart D.Kt (C j)
local notation "H" => fun (S : Set L) => leastHull (RationalPlace.finite p) C (InitialThetaData.thetaFiniteOn D (nC D) i S p c)

/-- Change in one factor's orbit radius when that factor receives the theta
value. Multiplication by log p converts the change into local log-volume. -/
def labelOrbitShift (v : Fiber D.Fmod (.finite p)) : ℝ :=
  let w := sectPlace D.placeSect v
  orbitRadius p (.finite w) (D.qroot w ^ (i.val + 1) ^ 2) - logShellRadius w p

private theorem singleton_hull_generator (l : L) :
    ∃ y : ∀ j, completionAt D.Kt (W j), (∀ j, y j ≠ 0) ∧
      (∀ j, orbitRadius p (C j) (inputFactors D i p c l ((i.val+1)^2) j) =
        -ordp D.Kt (W j) (y j)) ∧
      H {l} = (∏ j, incl p C j _ (hW hc j) (y j)) • LocalConstruct.integral p C := by
  classical
  let labels := Function.update (InitialThetaData.distinguished (nC D)) i l
  have h := theta_component D i p c labels
  rw [show proj D.placeSect (.finite p) c ((hullOf D (thetaImage D labels) i).region (.finite p)) =
    H {labels i} from proj_hull_productRegion D.placeSect _ i (.finite p) _
      (fun t => D.thetaComponentOn_admissible _ i {labels i} (Set.singleton_nonempty _) (.finite p) t) c] at h
  simp only [labels, Function.update_self] at h
  obtain ⟨y,hy,hr,he⟩ := orbitPacket_hull_generator C hc _ (inputFactors_ne_zero D i p c l _)
  exact ⟨y,hy,hr,h.trans he⟩

private theorem sum_label_radii (l : L) :
    (∑ j, orbitRadius p (C j) (inputFactors D i p c l ((i.val+1)^2) j)) =
      (∑ j, logShellRadius (W j) p) + labelOrbitShift D i p (c l) := by
  classical
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single l]
  · simp only [inputFactors, Function.update_self]
    change (fun v : Place D.Kt => orbitRadius p v
      (D.qroot (finPart D.Kt v) ^ (i.val+1)^2) - logShellRadius (finPart D.Kt v) p) (C l) = _
    rw [tuple_finite D.placeSect c l]
    rfl
  · intro j _ hj
    simp [inputFactors, Function.update_of_ne hj, orbitRadius_one (hc j)]
  · simp

/-- The singleton label hull has a shell contribution common to every label
of the tuple, plus the orbit shift at the chosen place. -/
theorem singleton_labelHullVolume (l : L) :
    labelHullVolume D i (.finite p) c {l} =
      ((∑ j, logShellRadius (W j) p) + labelOrbitShift D i p (c l)) * Real.log p := by
  obtain ⟨y, hy, hr, he⟩ := singleton_hull_generator D i p c l
  change LocalConstruct.componentVol (.finite p) C (H {l}) = _
  rw [he, componentVol_prod_incl_smul_integral hc _ (hW hc) y hy, ← sum_label_radii D i p c l]
  simp only [hr, Finset.sum_neg_distrib]

private theorem singleton_hull_subset_iff (l k : L) :
    H {l} ⊆ H {k} ↔ labelOrbitShift D i p (c l) ≤ labelOrbitShift D i p (c k) := by
  obtain ⟨y, hy, hr, he⟩ := singleton_hull_generator D i p c l
  obtain ⟨z, hz, hs, hf⟩ := singleton_hull_generator D i p c k
  rw [he, hf, pureIdeal_subset_iff hc _ (hW hc) y z hy hz]
  have hl := sum_label_radii D i p c l
  have hk := sum_label_radii D i p c k
  simp only [hr, hs, Finset.sum_neg_distrib] at hl hk
  constructor <;> intro h <;> linarith

/-- At each finite tuple the hull over all labels is attained by a single
label. The maximizing label can depend on the entire tuple. -/
theorem allLabelHull_eq_singleton_of_max (k : L)
    (hk : ∀ l, labelOrbitShift D i p (c l) ≤ labelOrbitShift D i p (c k)) :
    H (InitialThetaData.litLabels _ i) = H {k} := by
  have hadm := D.thetaComponentOn_admissible _ i {k} (Set.singleton_nonempty _) (.finite p) c
  obtain ⟨b, hb, _, hB⟩ := exists_leastHull_eq hadm
  change H {k} = _ at hB
  apply Set.Subset.antisymm
  · rw [hB]
    apply leastHull_subset hb
    intro x hx
    obtain ⟨φ,hφ,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨l,_,hy⟩ := Set.mem_iUnion₂.mp hy
    have hin : φ y ∈ D.thetaFiniteOn _ i {l} p c :=
      Set.mem_iUnion₂.mpr ⟨φ,hφ,y,Set.mem_iUnion₂.mpr ⟨l,rfl,hy⟩,rfl⟩
    have ha := D.thetaComponentOn_admissible _ i {l} (Set.singleton_nonempty _) (.finite p) c
    obtain ⟨a,_,hsub,he⟩ := exists_leastHull_eq ha
    change H {l} = _ at he
    have hmem : φ y ∈ H {l} := by rw [he]; exact hsub hin
    exact hB ▸ (singleton_hull_subset_iff D i p c l k).mpr (hk l) hmem
  · exact leastHull_mono (D.thetaFiniteOn_mono _ i (Set.subset_univ _) p c)
      (D.thetaComponentOn_admissible _ i _ (InitialThetaData.litLabels_nonempty _ i) (.finite p) c)

/-- Excess of the largest permitted orbit shift over the designated one,
in local log-volume units. -/
def labelTupleExcess : ℝ :=
  let d := InitialThetaData.distinguished (nC D) i
  (Finset.univ.sup' ⟨d, Finset.mem_univ _⟩ (fun l => labelOrbitShift D i p (c l)) -
    labelOrbitShift D i p (c d)) * Real.log p

theorem labelHullVolume_sub_designated :
    labelHullVolume D i (.finite p) c (InitialThetaData.litLabels _ i) -
      labelHullVolume D i (.finite p) c (InitialThetaData.ivLabels _ i) =
        labelTupleExcess D i p c := by
  classical
  let d := InitialThetaData.distinguished (nC D) i
  let f (l : L) := labelOrbitShift D i p (c l)
  have hn : (Finset.univ : Finset L).Nonempty := ⟨d, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_mem_eq_sup' hn f
  have hle (l : L) : f l ≤ f k := hk ▸ Finset.le_sup' f (Finset.mem_univ l)
  have he := congrArg (LocalConstruct.componentVol (.finite p) C)
    (allLabelHull_eq_singleton_of_max D i p c k hle)
  change labelHullVolume D i (.finite p) c (InitialThetaData.litLabels _ i) =
    labelHullVolume D i (.finite p) c {k} at he
  change _ - labelHullVolume D i (.finite p) c {d} =
    (Finset.univ.sup' hn f - f d) * Real.log p
  rw [he, hk, singleton_labelHullVolume, singleton_labelHullVolume]
  dsimp only [f]
  ring

private theorem excess_zero_of_constant (h : ∀ l, labelOrbitShift D i p (c l) =
    labelOrbitShift D i p (c (InitialThetaData.distinguished _ i))) :
    labelTupleExcess D i p c = 0 := by
  let d := InitialThetaData.distinguished (nC D) i
  unfold labelTupleExcess
  dsimp only
  rw [show Finset.univ.sup' ⟨d, Finset.mem_univ _⟩ (fun l => labelOrbitShift D i p (c l)) =
    labelOrbitShift D i p (c d) from le_antisymm
      (Finset.sup'_le _ _ fun l _ => (h l).le)
      (Finset.le_sup' (fun l => labelOrbitShift D i p (c l)) (Finset.mem_univ d))]
  simp [d]

end FiniteLabelHulls

/-- Tuple-weighted average of the gain from allowing every label, summed
over the bad rational primes and normalized by the procession length. -/
def processionLabelExcess : ℝ :=
  (∑ i : Fin (nC D), ∑ p ∈ D.badChars.subtype Nat.Prime,
    ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
      tupleWeight (.finite p) c * labelTupleExcess D i p c) / nC D

/-- Exact difference between the two global Step (xi) bounds. Only bad
rational primes contribute. At each tuple take the maximum before averaging. -/
theorem rhsLit_sub_rhs_eq_labelExcess :
    D.rhsDataLit.rhs - D.rhsData.rhs = processionLabelExcess D := by
  unfold processionLabelExcess
  classical
  let V := vol D.placeSect (nC D)
  let A (i : Fin (nC D)) (v : RationalPlace) := V.packetVol i v ((D.rhsDataLit.thetaHull i).region v)
  let B (i : Fin (nC D)) (v : RationalPlace) := V.packetVol i v ((D.rhsData.thetaHull i).region v)
  have hfin (i : Fin (nC D)) (p : Nat.Primes) : A i (.finite p) - B i (.finite p) =
      ∑ c, tupleWeight (.finite p) c * labelTupleExcess D i p c := by
    rw [show A i (.finite p) = _ from labelPacket_eq D _ (InitialThetaData.litLabels_nonempty _) i _,
      show B i (.finite p) = _ from labelPacket_eq D _ (InitialThetaData.ivLabels_nonempty _) i _,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [← mul_sub, labelHullVolume_sub_designated]
  change (∑ i, ∑ᶠ v, A i v) / (nC D : ℝ) - (∑ i, ∑ᶠ v, B i v) / (nC D : ℝ) = _
  rw [← sub_div, ← Finset.sum_sub_distrib]
  apply congrArg (· / (nC D : ℝ))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finsum_sub_distrib (V.finite_support_packetVol _) (V.finite_support_packetVol _)]
  let e : Nat.Primes ↪ RationalPlace := ⟨.finite, fun _ _ h => RationalPlace.finite.inj h⟩
  have hsupp : Function.support (fun v => A i v - B i v) ⊆ ↑((D.badChars.subtype Nat.Prime).map e) := by
    rintro (p | _) hp
    · apply Finset.mem_map.mpr
      refine ⟨p, Finset.mem_subtype.mpr ?_, rfl⟩
      by_contra hbad
      apply hp
      change A i (.finite p) - B i (.finite p) = 0
      rw [hfin]
      refine Finset.sum_eq_zero fun c _ => mul_eq_zero_of_right _ (excess_zero_of_constant D i p c ?_)
      have hz (v : Fiber D.Fmod (.finite p)) : labelOrbitShift D i p v = 0 := by
        let w := sectPlace D.placeSect v
        have hw : residueChar w = p := residueChar_sectPlace D.placeSect v
        have hq : D.qroot w ^ ((i.val + 1)^2) = 1 := by rw [D.qroot_eq_one w (hw ▸ hbad), one_pow]
        apply sub_eq_zero.mpr
        exact (congrArg (orbitRadius p (.finite w)) hq).trans
          (orbitRadius_one (show LocalConstruct.IsOver D.Kt p (.finite w) from ⟨w,rfl,hw⟩))
      exact fun l => (hz _).trans (hz _).symm
    · apply (hp ?_).elim
      change A i .infinite - B i .infinite = 0
      rw [show A i .infinite = _ from labelPacket_eq D _ (InitialThetaData.litLabels_nonempty _) i _,
        show B i .infinite = _ from labelPacket_eq D _ (InitialThetaData.ivLabels_nonempty _) i _]
      exact sub_self _
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map]
  exact Finset.sum_congr rfl fun p _ => hfin i p

/-- Exact numerical test for the all-label reading on a genuine datum.
The designated deficit and the weighted label gain are given by finite
sums of local arithmetic quantities. -/
theorem literalComparison_iff_pilotDeficit_le_labelExcess :
    Corollary312Variant (concreteVariantDataLit D) ↔ pilotDeficit D ≤ processionLabelExcess D := by
  change D.qPilot.lhs ≤ D.rhsDataLit.rhs ↔ _
  rw [pilotDeficit_eq, ← rhsLit_sub_rhs_eq_labelExcess, sub_le_sub_iff_right]

/-- The global all-label and designated volumes agree precisely when the
local orbit shift is constant across each prime fiber in every capsule. -/
theorem rhsLit_eq_rhs_iff_labelOrbitShift_constant :
    D.rhsDataLit.rhs = D.rhsData.rhs ↔
      ∀ i p (u v : Fiber D.Fmod (.finite p)), labelOrbitShift D i p u = labelOrbitShift D i p v := by
  classical
  constructor
  · intro heq i p
    have hle (u v : Fiber D.Fmod (.finite p)) : labelOrbitShift D i p u ≤ labelOrbitShift D i p v := by
      let d := InitialThetaData.distinguished (nC D) i
      let z : InitialThetaData.Lab (nC D) i := ⟨0, by simp [Procession.standard, procLabels]⟩
      let c := Function.update (fun _ => u) d v
      have hz : c z = u := Function.update_of_ne (zero_ne_distinguished D i) ..
      have hd : c d = v := Function.update_self ..
      have hg := labelComponent_loss_le_global D i (.finite p) c
      rw [heq, sub_self] at hg
      have hw : 0 < tupleWeight (.finite p) c := Finset.prod_pos fun _ _ => weight_pos _ _ _
      have hdiv := (div_le_iff₀ (by exact_mod_cast nC_pos D : (0 : ℝ) < nC D)).mp hg
      rw [zero_mul] at hdiv
      have hv := sub_nonpos.mp (nonpos_of_mul_nonpos_right hdiv hw)
      have hsub := (labelHullVolume_mono D i (.finite p) c (Set.singleton_nonempty z)
        (show ({z} : Set _) ⊆ InitialThetaData.litLabels _ i from Set.subset_univ _)).trans hv
      change labelHullVolume D i (.finite p) c {z} ≤ labelHullVolume D i (.finite p) c {d} at hsub
      rw [singleton_labelHullVolume, singleton_labelHullVolume, hz, hd] at hsub
      exact le_of_add_le_add_left ((mul_le_mul_iff_left₀ (Real.log_pos (by exact_mod_cast p.2.one_lt : (1:ℝ) < p))).mp hsub)
    exact fun u v => le_antisymm (hle u v) (hle v u)
  · intro h
    apply sub_eq_zero.mp
    rw [rhsLit_sub_rhs_eq_labelExcess, processionLabelExcess]
    simp only [excess_zero_of_constant D _ _ _ (fun _ => h _ _ _ _), mul_zero,
      Finset.sum_const_zero, zero_div]

/-- On any genuine datum with rational j-invariant, either numerical reading
of Step (xi) has exactly the same right-hand side. -/
theorem rhsLit_eq_rhs_of_rational_j (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) :
    D.rhsDataLit.rhs = D.rhsData.rhs := by
  apply (rhsLit_eq_rhs_iff_labelOrbitShift_constant D).mpr
  intro i p u v
  have h := residueChar_injective_of_finrank_mod_one D ((finrank_mod_one_iff_rational_j D).mpr hj)
  have hw : fiberPlace D.Fmod u = fiberPlace D.Fmod v :=
    h (Subtype.ext ((residueChar_fiberPlace D.Fmod u).trans (residueChar_fiberPlace D.Fmod v).symm))
  exact congrArg (labelOrbitShift D i p) (Subtype.ext ((fiberPlace_spec D.Fmod u).trans
    ((congrArg Place.finite hw).trans (fiberPlace_spec D.Fmod v).symm)))


private theorem proj_thetaHullOn (S : ∀ i, Set (InitialThetaData.Lab (nC D) i))
    (hs : ∀ i, (S i).Nonempty) (i : Fin (nC D)) (v : RationalPlace)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) :
    proj D.placeSect v c (((D.rhsDataOn S hs).thetaHull i).region v) =
      leastHull v (tuple D.placeSect v c) (D.thetaComponentOn _ i (S i) v c) :=
  proj_hull_productRegion D.placeSect _ i v _
    (fun t => D.thetaComponentOn_admissible _ i _ (hs i) v t) c

/-- Equality of the two global volumes forces equality of the actual hull
regions at every capsule and rational place. Both hulls are products of
component ideals, and their finite component ideals are ordered by radius. -/
theorem thetaHull_region_eq_of_rhsLit_eq (h : D.rhsDataLit.rhs = D.rhsData.rhs)
    (i : Fin (nC D)) (v : RationalPlace) :
    (D.rhsDataLit.thetaHull i).region v = (D.rhsData.thetaHull i).region v := by
  have hconst := (rhsLit_eq_rhs_iff_labelOrbitShift_constant D).mp h
  let A := (D.rhsDataLit.thetaHull i).region v
  let B := (D.rhsData.thetaHull i).region v
  have hp (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod v) :
      proj D.placeSect v c A = proj D.placeSect v c B := by
    rw [show proj D.placeSect v c A = _ from proj_thetaHullOn D _ (InitialThetaData.litLabels_nonempty _) i v c,
      show proj D.placeSect v c B = _ from proj_thetaHullOn D _ (InitialThetaData.ivLabels_nonempty _) i v c]
    cases v with
    | infinite => rfl
    | finite p =>
      exact allLabelHull_eq_singleton_of_max D i p c (InitialThetaData.distinguished _ i)
        (fun l => (hconst i p (c l) _).le)
  have hprod (S : ∀ i, Set (InitialThetaData.Lab (nC D) i)) (hs : ∀ i, (S i).Nonempty) :
      ((D.rhsDataOn S hs).thetaHull i).region v =
        (packet D.placeSect _ v).productRegion
          (fun c => proj D.placeSect v c (((D.rhsDataOn S hs).thetaHull i).region v)) := by
    obtain ⟨fam,hf,hR⟩ := isAdmissible_hullOf D (D.thetaPilotOn _ S hs)
      (fun j v => ⟨_, D.thetaComponentOn_admissible _ j _ (hs j) v,rfl⟩) i v
    change ((D.rhsDataOn S hs).thetaHull i).region v = _ at hR
    rw [hR]
    simp only [proj_productRegion D.placeSect v fam
      (fun t => admissible_nonempty D.Kt _ _ _ (hf t))]
  exact (hprod _ (InitialThetaData.litLabels_nonempty _)).trans
    ((congrArg (packet D.placeSect _ v).productRegion (funext hp)).trans
      (hprod _ (InitialThetaData.ivLabels_nonempty _)).symm)

/-- A local certificate excluding the canonical input even from the all-label
hull, with no restriction on the degree of the field of moduli. On the
constant tuple over the obstructing place, every label attains the maximum. -/
theorem qRegion_not_le_literalHull_of_moderate (p : Nat.Primes)
    (v : Fiber D.Fmod (.finite p)) (ht : ramIdx D.Kt (sectPlace D.placeSect v) ≤ (p:ℕ)-2)
    (hz : 8/(D.ℓ:ℝ) ≤ ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v))) :
    ¬ (∀ i, qRegion D i ≤ D.rhsDataLit.thetaHull i) := by
  intro hsub
  let labels := InitialThetaData.distinguished (nC D)
  obtain ⟨i,hexcl⟩ := exists_constant_tuple_excluding_qRegion D p v ht hz labels
  let c (_ : InitialThetaData.Lab (nC D) i) := v
  have he : proj D.placeSect (.finite p) c ((D.rhsDataLit.thetaHull i).region (.finite p)) =
      proj D.placeSect (.finite p) c ((D.rhsData.thetaHull i).region (.finite p)) := by
    rw [proj_thetaHullOn D _ (InitialThetaData.litLabels_nonempty _) i _ c,
      proj_thetaHullOn D _ (InitialThetaData.ivLabels_nonempty _) i _ c]
    exact allLabelHull_eq_singleton_of_max D i p c (labels i) (fun _ => le_rfl)
  apply hexcl
  change proj D.placeSect (.finite p) c _ ⊆ proj D.placeSect (.finite p) c ((D.rhsData.thetaHull i).region _)
  rw [← he]
  exact Set.image_mono (hsub i (.finite p))

open Iut.Tripod in
/-- On arbitrarily high rational Legendre points, even the all-label hull
excludes the canonical q-region, although it contains an adelic region
of exactly the input log-volume. This holds for every selected prime. -/
theorem unbounded_literal_hull_excludes_qRegion (H : ℝ) :
    ∃ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 ∧ H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          ¬ (∀ i, qRegion D i ≤ D.rhsDataLit.thetaHull i) ∧
            ∃ U : Region D, IsAdelic D U ∧ (∀ i, U i ≤ D.rhsDataLit.thetaHull i) ∧
              logVol D U = logVol D (qRegion D) := by
  obtain ⟨x,hK,hd,hH,hsel,hall⟩ := unbounded_exact_comparison_without_canonical_containment H
  refine ⟨x,hK,hd,hH,hsel,fun ℓ s => ?_⟩
  obtain ⟨A,_,hexcl,_,hvol⟩ := hall ℓ s
  let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
  have he := thetaHull_region_eq_of_rhsLit_eq D (rhsLit_eq_rhs_of_rational_j D
    (thetaData_rational_j_of_degree_one tripodProviders x hd s.prime A.seven A.sl2 A.nondiv A.bad A.core))
  let labels := InitialThetaData.distinguished (nC D)
  have hle (U : Region D) : (∀ i, U i ≤ D.rhsDataLit.thetaHull i) ↔
      ∀ i, U i ≤ hullOf D (thetaImage D labels) i := by
    change (∀ i v, (U i).region v ⊆ (D.rhsDataLit.thetaHull i).region v) ↔
      ∀ i v, (U i).region v ⊆ (D.rhsData.thetaHull i).region v
    simp only [he]
  obtain ⟨U,hU,hsub,_,hu⟩ := hvol labels
  exact ⟨A,fun h => hexcl ⟨labels,(hle _).mp h⟩,U,hU,(hle U).mpr hsub,hu⟩

end

end MochizukiABC
