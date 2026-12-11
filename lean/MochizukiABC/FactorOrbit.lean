import Iut.WallEquiv.VcI

/-! # The finite-place hull from the orbits in its individual tensor factors

The (Ind2) maps in the concrete designated-label model act independently on
the factors. The largest norm attained in each factor therefore gives an
elementary tensor in the theta region. Its multiples by the maximal order
contain every allowed image, which computes the least hull.
-/

namespace MochizukiABC

open Iut Iut.LocalConstruct NumberField
open scoped Pointwise

noncomputable section

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- Values attained in one completion by applying a factor log-shell
automorphism after multiplication by s. -/
def factorOrbit (p : Nat.Primes) (v : Place K) (s : completionAt K (finPart K v)) :
    Set (completionAt K (finPart K v)) :=
  {z | ∃ g ∈ factorAut p v, ∃ y ∈ Iut.logShell (completionAt K (finPart K v)) p,
    g (factorMk p v (s * y)) = factorMk p v z}

private theorem factorOrbit_bounded {v : Place K} (hv : IsOver K p v)
    {s : completionAt K (finPart K v)} (hs : s ≠ 0) :
    Bornology.IsBounded (factorOrbit p v s) := by
  let w := finPart K v
  have hw := hv.residueChar_finPart
  let m := ⌊ordp K w s - (logLatticeA (residueChar w) (ramIdx K w) +
    logLatticeB (residueChar w) (ramIdx K w))⌋
  let t := ((p : ℕ) : ℚ_[p]) ^ m
  let P := ((p : ℕ) : completionAt K w) ^ m
  have hmap : ∀ y : completionAt K w, factorMk p v (P * y) = t • factorMk p v y := by
    intro y
    rw [map_mul, Algebra.smul_def, algebraMap_factor_apply_of_isOver p v hv]
    congr 1
    simp [t, P, map_zpow₀]
  have hsub : factorOrbit p v s ⊆ (P * ·) '' Iut.logShell (completionAt K w) p := by
    rintro z ⟨g, hg, y, hy, hz⟩
    rw [← hw] at hy
    obtain ⟨y', hy', hsy⟩ := exists_mul_mem_logShell w hs hy
    change s * y = ((residueChar w : ℕ) : completionAt K w) ^ m * y' at hsy
    rw [hw] at hy' hsy
    rw [hsy, hmap, map_smul] at hz
    have hgy : g (factorMk p v y') ∈ factorLogShell p v := hg.le ⟨_, ⟨y', hy', rfl⟩, rfl⟩
    obtain ⟨a, ha, hga⟩ := hgy
    exact ⟨a, ha, factorMk_injective p v hv (by rw [hmap, hga, hz])⟩
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
    (logShell_isBounded p.2 (norm_natCast_lt_one_completion hw))
  refine isBounded_iff_forall_norm_le.mpr ⟨‖P‖ * B, fun z hz => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hsub hz
  exact (norm_mul P a).le.trans (mul_le_mul_of_nonneg_left (hB a ha) (norm_nonneg _))

/-- Discreteness of the normalized valuation gives an attained radius even for
a bounded orbit that has not been shown closed. -/
private theorem exists_largest_norm {w : FinitePlace K} (hw : residueChar w = p)
    {S : Set (completionAt K w)} (hb : Bornology.IsBounded S) (hne : ∃ a ∈ S, a ≠ 0) :
    ∃ y ∈ S, y ≠ 0 ∧ ∀ z ∈ S, ‖z‖ ≤ ‖y‖ := by
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hb
  let A : Set ℤ := {m | ∃ z ∈ S, z ≠ 0 ∧ (m : ℝ) = ramIdx K w * ordp K w z}
  have hint (z : completionAt K w) (hz : z ≠ 0) : ∃ m : ℤ, (m : ℝ) = ramIdx K w * ordp K w z := by
    obtain ⟨m, hm, _⟩ := exists_pow_eq_zpow_mul hw hz (dvd_refl _)
    exact ⟨m, hm⟩
  obtain ⟨a, ha, ha0⟩ := hne
  obtain ⟨k, hk⟩ := hint a ha0
  let L := (localDeg K w : ℝ) * Real.log (residueChar w)
  have hL : 0 < L := mul_pos (by exact_mod_cast localDeg_pos w)
    (Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt))
  have he : (0 : ℝ) < ramIdx K w := by exact_mod_cast ramIdx_pos' w
  have hbound : ∀ m ∈ A, ⌊(ramIdx K w : ℝ) * (-Real.log B / L)⌋ ≤ m := by
    rintro m ⟨z, hz, hz0, hm⟩
    have hb' := Real.log_le_log (norm_pos_iff.mpr hz0) (hB z hz)
    have h := (Int.floor_le ((ramIdx K w : ℝ) * (-Real.log B / L))).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (neg_le_neg hb') hL.le) he.le)
    change _ ≤ ramIdx K w * ordp K w z at h
    rw [← hm] at h
    exact_mod_cast h
  obtain ⟨m, ⟨y, hy, hy0, hm⟩, hmin⟩ := Int.exists_least_of_bdd ⟨_, hbound⟩
    (show A.Nonempty from ⟨k, a, ha, ha0, hk⟩)
  refine ⟨y, hy, hy0, fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  obtain ⟨r, hr⟩ := hint z hz0
  have hmr : (m : ℝ) ≤ r := by exact_mod_cast hmin r ⟨z, hz, hz0, hr⟩
  rw [hm, hr] at hmr
  rw [norm_eq_rpow_ordp w hy0, norm_eq_rpow_ordp w hz0]
  exact Real.rpow_le_rpow_of_exponent_ge (norm_residueChar_pos w) (norm_residueChar_lt_one w).le
    (le_of_mul_le_mul_left hmr he)

theorem exists_largest_factorOrbit {v : Place K} (hv : IsOver K p v)
    {s : completionAt K (finPart K v)} (hs : s ≠ 0) :
    ∃ y ∈ factorOrbit p v s, y ≠ 0 ∧ ∀ z ∈ factorOrbit p v s, ‖z‖ ≤ ‖y‖ := by
  apply exists_largest_norm hv.residueChar_finPart (factorOrbit_bounded hv hs)
  refine ⟨s, ⟨LinearEquiv.refl ℚ_[p] _, ?_, 1, ?_, by simp⟩, hs⟩
  · exact Set.image_id _
  · exact integer_subset_logShell p.2 (norm_natCast_lt_one_completion hv.residueChar_finPart) (Subring.one_mem _)

/-- Negative minimum normalized order of a nonzero orbit value. -/
def orbitRadius (p : Nat.Primes) (v : Place K) (s : completionAt K (finPart K v)) : ℝ :=
  sSup ((fun y => -ordp K (finPart K v) y) ''
    {y | y ∈ factorOrbit p v s ∧ y ≠ 0})

theorem orbitRadius_eq {v : Place K} {s y : completionAt K (finPart K v)}
    (hy : y ∈ factorOrbit p v s) (hy0 : y ≠ 0) (hmax : ∀ z ∈ factorOrbit p v s, ‖z‖ ≤ ‖y‖) :
    orbitRadius p v s = -ordp K (finPart K v) y := by
  refine IsGreatest.csSup_eq ⟨⟨y, ⟨hy, hy0⟩, rfl⟩, ?_⟩
  rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
  apply neg_le_neg
  unfold ordp
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (norm_pos_iff.mpr hz0) (hmax z hz)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (residueChar_prime _).one_le)))

theorem factorOrbit_one_eq_logShell {v : Place K} (hv : IsOver K p v) :
    factorOrbit p v 1 = Iut.logShell (completionAt K (finPart K v)) p := by
  ext z
  constructor
  · rintro ⟨g, hg, a, ha, hz⟩
    rw [one_mul] at hz
    obtain ⟨b, hb, h⟩ := hg.le ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact factorMk_injective p v hv (h.trans hz) ▸ hb
  · exact fun hz => ⟨LinearEquiv.refl ℚ_[p] _, Set.image_id _, z, hz, by simp⟩

theorem orbitRadius_one {v : Place K} (hv : IsOver K p v) :
    orbitRadius p v 1 = logShellRadius (finPart K v) p := by
  simp only [orbitRadius, logShellRadius, factorOrbit_one_eq_logShell hv]

variable {ι : Type} [Fintype ι] (C : ι → Place K)
local notation "T" => Tensor K (RationalPlace.finite p) C

/-- Tensor packet orbit of the independently rescaled log-shells. -/
def orbitPacket (s : ∀ j, completionAt K (finPart K (C j))) : Set T :=
  ⋃ φ ∈ tensorAut p C, φ '' ((PiTensorProduct.tprod ℚ_[p] (fun j => factorMk p (C j) (s j))) •
    tensorLogShell p C)

/-- The finite orbit hull is generated by a single pure tensor whose factors
realize the orbit radii. In particular its Haar degree retains enough
information to compare it with other pure-tensor principal ideals. -/
theorem orbitPacket_hull_generator (hc : ∀ j, IsOver K p (C j))
    (s : ∀ j, completionAt K (finPart K (C j))) (hs : ∀ j, s j ≠ 0) :
    ∃ y : ∀ j, completionAt K (finPart K (C j)), (∀ j, y j ≠ 0) ∧
      (∀ j, orbitRadius p (C j) (s j) = -ordp K (finPart K (C j)) (y j)) ∧
      LocalTheory.leastHull (.finite p) C (orbitPacket C s) =
        (∏ j, incl p C j _ (hW hc j) (y j)) • integralAt (.finite p) C := by
  classical
  choose y hy hy0 hmax using fun j => exists_largest_factorOrbit (hc j) (hs j)
  let Y : T := PiTensorProduct.tprod ℚ_[p] fun j => factorMk p (C j) (y j)
  let S : T := PiTensorProduct.tprod ℚ_[p] fun j => factorMk p (C j) (s j)
  have hYprod : Y = ∏ j, incl p C j (finPart K (C j)) (hW hc j) (y j) :=
    (prod_incl_eq_tprod hc y).symm
  have hu : IsUnit Y := hYprod ▸ isUnit_prod_incl _ (hW hc) y hy0
  have hmem : Y ∈ orbitPacket C s := by
    choose g hg a ha hga using hy
    apply Set.mem_iUnion₂.mpr
    refine ⟨PiTensorProduct.congr g, ⟨g, hg, rfl⟩, S *
      PiTensorProduct.tprod ℚ_[p] (fun j => factorMk p (C j) (a j)), ?_, ?_⟩
    · exact ⟨_, Submodule.subset_span ⟨fun j => ⟨_, a j, ha j, rfl⟩, rfl⟩, rfl⟩
    · dsimp only [S, Y]
      rw [PiTensorProduct.tprod_mul_tprod, PiTensorProduct.congr_tprod]
      exact congrArg (PiTensorProduct.tprod ℚ_[p]) (funext fun j => by simpa using hga j)
  let N := (integralClosure ℤ_[p] T).toSubmodule.map ((LinearMap.mulLeft ℚ_[p] Y).restrictScalars ℤ_[p])
  have hle : orbitPacket C s ⊆ Y • integralAt (.finite p) C := by
    intro t ht
    obtain ⟨φ, ⟨g, hg, rfl⟩, z, ⟨b, hb, rfl⟩, rfl⟩ := Set.mem_iUnion₂.mp ht
    clear ht
    change PiTensorProduct.congr g (S * b) ∈ N
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨a, rfl⟩ := hb
      have hfac (j) : ∃ z ∈ factorOrbit p (C j) (s j),
          g j (factorMk p (C j) (s j) * a j) = factorMk p (C j) z := by
        obtain ⟨r, hr, h⟩ := (a j).2
        obtain ⟨z, hz⟩ := factorMk_surjective p (C j) (g j (factorMk p (C j) (s j) * a j))
        exact ⟨z, ⟨g j, hg j, r, hr, by rw [map_mul, h, hz]⟩, hz.symm⟩
      choose z hz heq using hfac
      have hr (j) : ‖z j / y j‖ ≤ 1 := by
        rw [norm_div, div_le_one (norm_pos_iff.mpr (hy0 j))]
        exact hmax j _ (hz j)
      let r : IntegralTuple C := fun j => ⟨z j / y j, hr j⟩
      refine ⟨tprodIntegral p C r, order_subset_integral p C (tprodIntegral_mem p C r), ?_⟩
      change Y * tprodIntegral p C r = PiTensorProduct.congr g (S * _)
      simp only [Y, S, tprodIntegral, PiTensorProduct.tprod_mul_tprod, PiTensorProduct.congr_tprod]
      apply congrArg (PiTensorProduct.tprod ℚ_[p])
      funext j
      change factorMk p (C j) (y j) * factorMk p (C j) (z j / y j) = _
      rw [← map_mul, mul_comm (y j), div_mul_cancel₀ _ (hy0 j)]
      exact (heq j).symm
    | zero => simp
    | add b b' _ _ hb hb' => simpa [mul_add] using N.add_mem hb hb'
    | smul r b _ hb =>
      change PiTensorProduct.congr g (S * ((r : ℚ_[p]) • b)) ∈ N
      rw [mul_smul_comm, map_smul]
      exact N.smul_mem r hb
  have hHull : LocalTheory.leastHull (.finite p) C (orbitPacket C s) = Y • integralAt (.finite p) C := by
    apply LocalTheory.leastHull_eq hu hle
    intro b _ h
    obtain ⟨o, ho, hbo⟩ := h hmem
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨o * r, mul_mem_integral p C ho hr, ?_⟩
    change b * (o * r) = Y * r
    rw [← mul_assoc, show b * o = Y from hbo]
  exact ⟨y, hy0, fun j => orbitRadius_eq (hy j) (hy0 j) (hmax j), hYprod ▸ hHull⟩

/-- The hull volume of the tensor-packet orbit is the sum of the individual
orbit radii times log p, including when the distinguished factor is wildly ramified. -/
private theorem orbitPacket_volume (hc : ∀ j, IsOver K p (C j))
    (s : ∀ j, completionAt K (finPart K (C j))) (hs : ∀ j, s j ≠ 0) :
    componentVol (.finite p) C (LocalTheory.leastHull (.finite p) C (orbitPacket C s)) =
      ∑ j, orbitRadius p (C j) (s j) * Real.log p := by
  obtain ⟨y, hy0, hrad, hHull⟩ := orbitPacket_hull_generator C hc s hs
  have hvol := componentVol_prod_incl_smul_integral hc _ (hW hc) y hy0
  change componentVol (.finite p) C (_ • integralAt (.finite p) C) = _ at hvol
  rw [hHull, hvol, ← Finset.sum_neg_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [hrad j]

/-- The degree of a saturated packet with one arbitrary nonzero multiplier,
relative to the unscaled hull, depends only on the orbit in its chosen slot. -/
theorem single_factor_volume (hc : ∀ j, IsOver K p (C j)) (l : ι)
    (x : completionAt K (finPart K (C l))) (hx : x ≠ 0) :
    componentVol (.finite p) C (LocalTheory.leastHull (.finite p) C
      (⋃ φ ∈ tensorAut p C, φ '' (incl p C l _ (hW hc l) x • tensorLogShell p C))) =
      componentVol (.finite p) C (LocalTheory.leastHull (.finite p) C (tensorLogShell p C)) +
        (orbitRadius p (C l) x - logShellRadius (finPart K (C l)) p) * Real.log p := by
  classical
  let s : ∀ j, completionAt K (finPart K (C j)) := Function.update (fun _ => 1) l x
  have hs (j) : s j ≠ 0 := by
    by_cases hj : j = l
    · subst j
      simpa [s] using hx
    · simp [s, Function.update_of_ne hj]
  have h := orbitPacket_volume C hc s hs
  unfold orbitPacket at h
  rw [← prod_incl_eq_tprod hc, show s = _ from rfl, prod_incl_update] at h
  simp only [map_one, Finset.prod_const_one, mul_one] at h
  rw [h, componentVol_leastHull_tensorLogShell_eq hc,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase _ (fun j => logShellRadius _ p * Real.log p) (Finset.mem_univ l),
    show s l = x by simp [s]]
  have heq : (∑ j ∈ Finset.univ.erase l, orbitRadius p (C j) (s j) * Real.log p) =
      ∑ j ∈ Finset.univ.erase l, logShellRadius (finPart K (C j)) p * Real.log p := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [show s j = 1 by simp [s, Function.update_of_ne (Finset.ne_of_mem_erase hj)],
      orbitRadius_one (hc j)]
  rw [heq]
  ring

/-- The change, in normalized log-volume, from the orbit in a single scaled factor. -/
def placeOrbitGain (p : Nat.Primes) (w : FinitePlace K) (x : completionAt K w) : ℝ :=
  (orbitRadius p (.finite w) x - logShellRadius w p + ordp K w x) * Real.log p

open Iut.Wall Iut.WallEquiv Iut.LocalTheory

/-- The finite-place contribution from (Ind2) on a genuine theta component
depends only on its designated factor. The other log-shell radii cancel. -/
theorem ind2Term_eq_placeOrbitGain (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
    ind2Term D i p c = placeOrbitGain p w (D.qroot w ^ (i.val + 1) ^ 2) := by
  let l := InitialThetaData.distinguished (nC D) i
  let w := sectPlace D.placeSect (c l)
  let C := tuple D.placeSect (.finite p) c
  let f (v : FinitePlace D.Kt) := D.qroot v ^ (i.val + 1) ^ 2
  have hc := tuple_isOver D.placeSect p c
  have h : C l = .finite w := tuple_finite D.placeSect c l
  have hsingle := single_factor_volume C hc l (f (finPart D.Kt (C l))) (pow_ne_zero _ (D.qroot_ne_zero _))
  have hscale : D.scaleElt (nC D) i p c = LocalConstruct.incl p C l _ (hW hc l) (f (finPart D.Kt (C l))) := by
    change LocalConstruct.incl p C l w h (f w) = _
    have hincl (v : FinitePlace D.Kt) (hv : C l = .finite v) :
        LocalConstruct.incl p C l v hv (f v) =
          LocalConstruct.incl p C l _ (hW hc l) (f (finPart D.Kt (C l))) := by
      obtain rfl : v = finPart D.Kt (C l) := eq_finPart hv
      rfl
    exact hincl w h
  have hreg := D.thetaFinite_eq (nC D) i p c
  rw [hscale] at hreg
  have hq := Wall.componentVol_scaleElt D i p c
  have hH := leastHull_admissible (shell_admissible (K := D.Kt) p C)
  change LocalConstruct.componentVol _ C (LocalTheory.leastHull _ C (D.thetaFinite _ i p c)) -
    LocalConstruct.componentVol _ C _ = placeOrbitGain p w (f w)
  have hθ : LocalConstruct.componentVol _ C (LocalTheory.leastHull _ C (D.thetaFinite _ i p c)) =
      LocalConstruct.componentVol _ C (LocalTheory.leastHull (.finite p) C (tensorLogShell p C)) +
        (orbitRadius p (C l) (f (finPart D.Kt (C l))) - logShellRadius (finPart D.Kt (C l)) p) *
          Real.log p := by
    rw [hreg]
    exact hsingle
  rw [hθ, LocalConstruct.componentVol_units_smul (D.isUnit_scaleElt _ i p c)
    (admissible_haar_pos hH) (admissible_haar_lt_top hH)]
  change LocalConstruct.componentVol _ C (_ • integralAt (.finite p) C) = _ at hq
  have hqord : ((i.val + 1 : ℕ) : ℝ) ^ 2 * ordp D.Kt w (D.qroot w) = ordp D.Kt w (f w) := by
    dsimp only [f]
    rw [ordp_pow']
    push_cast
    ring
  change _ = -(((i.val + 1 : ℕ) : ℝ) ^ 2 * ordp D.Kt w (D.qroot w)) * _ at hq
  rw [hqord] at hq
  rw [hq, placeOrbitGain, h]
  let V := LocalConstruct.componentVol (.finite p) C (leastHull (.finite p) C (tensorLogShell p C))
  let ρ := orbitRadius p (.finite w) (f w) - logShellRadius w p
  let v := ordp D.Kt w (f w)
  change V + ρ * Real.log p - (-v * Real.log p + V) = (ρ + v) * Real.log p
  ring

/-- The exact packet gain is a sum over individual places of the field of
moduli above p. This removes the sum over tuples of those places. -/
theorem gapHullAt_eq_placeSum (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes) :
    gapHullAt D i (.finite p) =
      ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v *
        placeOrbitGain p (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v) ^ (i.val + 1) ^ 2) := by
  classical
  unfold gapHullAt
  simp_rw [ind2Term_eq_placeOrbitGain]
  exact sum_prod_tuple_mul_coord (weight D.Fmod (.finite p)) (weight_sum_one D.Fmod (.finite p))
    (fun v => placeOrbitGain p (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v) ^ (i.val + 1) ^ 2))
    (InitialThetaData.distinguished (nC D) i)

/-- The complete change from (Ind2) expressed as a finite sum over bad rational
primes and the individual places over each of them. -/
def processionOrbitGain (D : InitialThetaData.{0}) : ℝ :=
  (∑ i : Fin (nC D), ∑ p ∈ D.badChars.subtype Nat.Prime,
    ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v *
      placeOrbitGain p (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v) ^ (i.val + 1) ^ 2)) / nC D

/-- Exact (Ind2) gain of a single capsule before averaging across the procession. -/
theorem capsuleOrbitGain_eq_places (D : InitialThetaData.{0}) (i : Fin (nC D)) :
    ∑ᶠ t, gapHullAt D i t = ∑ p ∈ D.badChars.subtype Nat.Prime,
      ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v *
        placeOrbitGain p (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v) ^ (i.val + 1) ^ 2) := by
  classical
  let e : Nat.Primes ↪ RationalPlace := ⟨.finite, fun _ _ h => RationalPlace.finite.inj h⟩
  let primes := D.badChars.subtype Nat.Prime
  have hsupp : Function.support (gapHullAt D i) ⊆ ↑(primes.map e) := by
    rintro (p | _) hp
    · apply Finset.mem_map.mpr
      refine ⟨p, Finset.mem_subtype.mpr ?_, rfl⟩
      exact of_not_not fun h => hp (gapHullAt_eq_zero D i p h)
    · exact (hp rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map]
  exact Finset.sum_congr rfl fun p _ => gapHullAt_eq_placeSum D i p

theorem gap_eq_processionOrbitGain (D : InitialThetaData.{0}) : gap D = processionOrbitGain D := by
  rw [gap_eq, processionOrbitGain]
  simp_rw [capsuleOrbitGain_eq_places]

end

end MochizukiABC
