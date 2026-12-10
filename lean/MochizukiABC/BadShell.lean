import MochizukiABC.StepXI
import MochizukiABC.WildShell
import MochizukiABC.TripodReduction

set_option autoImplicit false

namespace MochizukiABC

open Iut NumberField Iut.LocalTheory
open scoped Classical

universe u
variable (D : InitialThetaData.{u})

/-- The root in the torsion field forces ramification of order divisible by ℓ
already relative to the field where the ordinary Tate order is prime to ℓ. -/
theorem ell_dvd_relRamIdx_of_qroot {v : FinitePlace D.Kt} {w : FinitePlace D.F}
    (hvw : FinitePlace.LiesOver v w) (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    D.ℓ ∣ relRamIdx v w := by
  let p : ℕ := residueChar v
  haveI : Fact p.Prime := ⟨residueChar_prime v⟩
  obtain ⟨a, ha, _⟩ := LocalConstruct.exists_pow_eq_zpow_mul (p := p) (w := v) rfl
    (D.qroot_ne_zero v) (dvd_refl _)
  rw [D.ordp_qroot v w hvw hw] at ha
  have hr : (ramIdx D.F w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  have hℓ : (D.ℓ : ℝ) ≠ 0 := by exact_mod_cast D.prime.ℓ_prime.ne_zero
  rw [ramIdx_eq_mul hvw, Nat.cast_mul] at ha
  have hid : (relRamIdx v w : ℝ) * D.qOrder w hw = D.ℓ * (2 * a) := by
    field_simp at ha
    linear_combination -ha
  apply (D.coprime_qOrder w hw).dvd_of_dvd_mul_right
  apply Int.natCast_dvd_natCast.mp
  push_cast
  exact ⟨2 * a, by exact_mod_cast hid⟩

/-- At every bad place of the torsion field, ℓ divides the absolute ramification index. -/
theorem ell_dvd_ramIdx_of_bad {v : FinitePlace D.Kt} (hv : IsBadK D v) :
    D.ℓ ∣ ramIdx D.Kt v := by
  obtain ⟨w, hw, hvw⟩ := exists_liesOver_of_isBadPlace D.E D.prime.torsionField hv
  rw [ramIdx_eq_mul hvw]
  exact dvd_mul_of_dvd_right (ell_dvd_relRamIdx_of_qroot D hvw hw) _

/-- Every local shell radius is nonnegative, since the shell contains the unit element. -/
theorem logShellRadius_nonneg {K : Type u} [Field K] [NumberField K]
    {p : Nat.Primes} {v : FinitePlace K} (hp : residueChar v = p) :
    0 ≤ LocalConstruct.logShellRadius v p := by
  obtain ⟨y, _, hy, hmax, heq⟩ := LocalConstruct.exists_isGreatest_logShellRadius hp
  have h1 : (1 : completionAt K v) ∈ logShell (completionAt K v) p :=
    closedBall_subset_logShell p.2 (LocalConstruct.norm_natCast_lt_one_completion hp) (by simp)
  have h := hmax 1 h1
  rw [norm_one] at h
  rw [heq, neg_nonneg, ordp]
  apply div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg h))
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

theorem bad_prime_mem_shellPrimes {w : FinitePlace D.Fmod} (hw : w ∈ D.VBad) :
    (⟨residueChar w, residueChar_prime w⟩ : Nat.Primes) ∈ shellPrimes D := by
  let v := D.V.sectFin w
  have hvw : FinitePlace.LiesOver v w := D.V.sectFin_liesOver w
  have hd := ell_dvd_ramIdx_of_bad D (v := v) ⟨w, hw, hvw⟩
  have hn : ramIdx D.Kt v ≠ 1 := by
    intro he
    rw [he, Nat.dvd_one] at hd
    exact D.prime.ℓ_prime.ne_one hd
  apply Finset.mem_subtype.mpr
  apply Finset.mem_insert_of_mem
  simp only [InitialThetaData.ramifiedChars, Finset.mem_image, Set.Finite.mem_toFinset]
  exact ⟨v, hn, residueChar_eq_of_liesOver hvw⟩

noncomputable def badLog (w : FinitePlace D.Fmod) : ℝ :=
  if w ∈ D.VBad then Real.log (residueChar w) else 0

/-- Sum of the normalized local-degree weights times log p at bad places of the moduli field over p. -/
noncomputable def badPrimeLogWeight (p : Nat.Primes) : ℝ :=
  ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v * badLog D (fiberPlace D.Fmod v)

/-- The unramified normalization of the tripodal conductor uses f/[T:ℚ] at each
place, bounded by the local weight ef/[T:ℚ]. The latter weights push down to Fmod. -/
private theorem logConductorDeg_le_sum_badWeight :
    D.logConductorDeg ≤ ∑ p ∈ shellPrimes D, badPrimeLogWeight D p := by
  classical
  let T := D.tripodalField
  let B := (isBadTpdOf_finite D.bad_finite).toFinset
  let primeOf (w : FinitePlace ↥T) : Nat.Primes := ⟨residueChar w, residueChar_prime w⟩
  have hB (w : FinitePlace ↥T) : w ∈ B ↔ IsBadTpdOf D.F D.E D.VBad w := Set.Finite.mem_toFinset _
  have hmod {w : FinitePlace ↥T} (h : w ∈ B) : placeUnder (k := D.Fmod) w ∈ D.VBad := by
    obtain ⟨z, ⟨q, hq, hzq⟩, hzw⟩ := (hB w).mp h
    have h1 := FinitePlace.liesOver_trans (show FinitePlace.LiesOver z w from hzw)
      (liesOver_placeUnder (k := D.Fmod) w)
    have he := (eq_placeUnder_of_liesOver hzq).trans (eq_placeUnder_of_liesOver h1).symm
    exact he ▸ hq
  have hmap (w : FinitePlace ↥T) (h : w ∈ B) : primeOf w ∈ shellPrimes D := by
    have hr := residueChar_eq_of_liesOver (liesOver_placeUnder (k := D.Fmod) w)
    rw [show primeOf w = (⟨_, residueChar_prime (placeUnder (k := D.Fmod) w)⟩ : Nat.Primes)
      from Subtype.ext hr]
    exact bad_prime_mem_shellPrimes D (hmod h)
  change (∑ᶠ w : FinitePlace ↥T, if IsBadTpdOf D.F D.E D.VBad w then
    Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) / Module.finrank ℚ ↥T ≤ _
  rw [finsum_eq_sum_of_support_subset (s := B) _ (by
    intro w hw
    exact (hB w).mpr (by_contra fun hn => hw (if_neg hn))), Finset.sum_div]
  rw [← Finset.sum_fiberwise_of_maps_to (g := primeOf) (t := shellPrimes D) hmap]
  apply Finset.sum_le_sum
  intro p _
  rw [badPrimeLogWeight, ← sum_weight_placeUnder (K := ↥T)]
  let e := fiberFiniteEquiv (↥T) p
  haveI := fiber_finite (↥T) p
  letI : Fintype {w : FinitePlace ↥T // residueChar w = p} := Fintype.ofFinite _
  rw [Fintype.sum_equiv e _ (fun u => placeWeight (↥T) u.val * badLog D (placeUnder u.val))
    (fun v => by rw [weight_finite_eq]; rfl)]
  let U : Finset (FinitePlace ↥T) :=
    (Set.finite_coe_iff.mp (Finite.of_fintype {w : FinitePlace ↥T // residueChar w = p})).toFinset
  apply le_trans _ (le_of_eq (Finset.sum_subtype (p := fun w : FinitePlace ↥T => residueChar w = (p : ℕ))
    U (fun _ => Set.Finite.mem_toFinset _) (fun w => placeWeight (↥T) w * badLog D (placeUnder w))))
  refine (Finset.sum_le_sum (g := fun w => placeWeight (↥T) w * badLog D (placeUnder w))
    fun w hw => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · obtain ⟨hwB, _⟩ := Finset.mem_filter.mp hw
    rw [if_pos ((hB w).mp hwB), badLog, if_pos (hmod hwB), ← residueChar_eq_of_liesOver
      (liesOver_placeUnder (k := D.Fmod) w), absNorm_eq_pow_residueChar, Nat.cast_pow, Real.log_pow]
    unfold placeWeight localDeg
    push_cast
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have he : (1 : ℝ) ≤ ramIdx (↥T) w := by exact_mod_cast ramIdx_pos' w
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) he)
      (Real.log_natCast_nonneg _)
  · intro w hw
    exact (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val (Finset.mem_filter.mp hw).2)
  · intro w _ _
    exact mul_nonneg (by unfold placeWeight; positivity)
      (by unfold badLog; split_ifs <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl)

/-- The shell at a bad place sees both the truncated conductor and the
size of the auxiliary prime relative to the residue characteristic. -/
theorem logShellRadius_ge_bad_max {p : Nat.Primes} {v : FinitePlace D.Kt}
    (hp : residueChar v = p) (hv : IsBadK D v) :
    max (1 - (D.ℓ : ℝ)⁻¹) (Real.log D.ℓ / Real.log p - (p : ℝ)⁻¹) ≤
      LocalConstruct.logShellRadius v p := by
  obtain ⟨q, hq, hvq⟩ := hv
  have hqrc : residueChar q = p := (residueChar_eq_of_liesOver hvq).symm.trans hp
  have hc := (Nat.Prime.coprime_iff_not_dvd D.prime.ℓ_prime).mp (D.prime.residueChar_coprime q hq)
  rw [hqrc] at hc
  have hodd : D.ℓ ≠ 2 := by have := D.prime.five_le; change D.prime.ℓ ≠ 2; omega
  have hne : (p : ℕ) ≠ D.ℓ := fun he => hc (he ▸ dvd_refl _)
  have hd := ell_dvd_ramIdx_of_bad D ⟨q,hq,hvq⟩
  exact max_le (logShellRadius_ge_of_dvd_ramIdx v hp D.prime.ℓ_prime hodd hne hd)
    (logShellRadius_ge_log_ratio v hp D.prime.ℓ_prime hodd hne hd)

theorem logShellRadius_ge_of_bad {p : Nat.Primes} {v : FinitePlace D.Kt}
    (hp : residueChar v = p) (hv : IsBadK D v) :
    1 - (D.ℓ : ℝ)⁻¹ ≤ LocalConstruct.logShellRadius v p :=
  (le_max_left _ _).trans (logShellRadius_ge_bad_max D hp hv)

theorem badPrimeLogWeight_mul_max_le_shellMass
    (p : Nat.Primes) :
    max (1 - (D.ℓ : ℝ)⁻¹) (Real.log D.ℓ / Real.log p - (p : ℝ)⁻¹) *
      badPrimeLogWeight D p ≤ primeShellMass D p := by
  unfold badPrimeLogWeight primeShellMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  let q := fiberPlace D.Fmod v
  let t := sectPlace D.placeSect v
  have ht : residueChar t = p := residueChar_sectPlace D.placeSect v
  have hq : residueChar q = p := residueChar_fiberPlace D.Fmod v
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weight_pos D.Fmod _ v).le
  by_cases hbad : q ∈ D.VBad
  · have hK : IsBadK D t := ⟨q, hbad, D.V.sectFin_liesOver q⟩
    change _ * badLog D q ≤ _
    rw [badLog, if_pos hbad, hq]
    exact mul_le_mul_of_nonneg_right (logShellRadius_ge_bad_max D ht hK) (Real.log_natCast_nonneg _)
  · change _ * badLog D q ≤ _
    rw [badLog, if_neg hbad, mul_zero]
    exact mul_nonneg (logShellRadius_nonneg ht) (Real.log_natCast_nonneg _)

theorem badPrimeLogWeight_nonneg (p : Nat.Primes) : 0 ≤ badPrimeLogWeight D p := by
  exact Finset.sum_nonneg fun v _ => mul_nonneg (weight_pos _ _ v).le
    (by unfold badLog; split_ifs <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl)

/-- The positive correction from the small bad primes can be retained after
summing the local lower bounds. The two terms inside the maximum are the
difference between the logarithmic estimate and the conductor estimate. -/
theorem logConductor_add_smallPrimeCorrection_le_shellMass :
    (1 - (D.ℓ : ℝ)⁻¹) * D.logConductorDeg +
      ∑ p ∈ shellPrimes D, max 0 (Real.log D.ℓ / Real.log p - (p : ℝ)⁻¹ - (1 - (D.ℓ : ℝ)⁻¹)) *
        badPrimeLogWeight D p ≤ ∑ p ∈ shellPrimes D, primeShellMass D p := by
  have hℓ : (1 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.ℓ_prime.one_le
  let c := 1 - (D.ℓ : ℝ)⁻¹
  have hc : 0 ≤ c := sub_nonneg.mpr (inv_le_one_of_one_le₀ hℓ)
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (logConductorDeg_le_sum_badWeight D) hc) _).trans
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [← add_mul]
  have hm (a b : ℝ) : a + max 0 (b-a) = max a b := by rw [add_max,add_zero]; congr 1; ring
  rw [hm]
  exact badPrimeLogWeight_mul_max_le_shellMass D p

/-- The finite shell mass dominates the normalized tripodal conductor up to the
factor 1−1/ℓ. This also holds when a bad place is wildly ramified. -/
theorem primeShellMass_ge_logConductorDeg :
    (1 - (D.ℓ : ℝ)⁻¹) * D.logConductorDeg ≤ ∑ p ∈ shellPrimes D, primeShellMass D p := by
  have hℓ : (1 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.ℓ_prime.one_le
  have h0 : 0 ≤ 1 - (D.ℓ : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hℓ)
  apply (mul_le_mul_of_nonneg_left (logConductorDeg_le_sum_badWeight D) h0).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ =>
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (badPrimeLogWeight_nonneg D p)).trans
      (badPrimeLogWeight_mul_max_le_shellMass D p)

/-- Controlling the Tate degree by six times the conductor bounds the
Gaussian cost already in the identified-copy container. -/
theorem gaussianCost_le_hull_of_tateConductor (D : InitialThetaData.{0}) {E : ℝ} (hE : 0 ≤ E)
    (hq : D.qPilot.logQ ≤ 6 * D.logConductorDeg + E) :
    (Wall.sFactor (Wall.nC D) - 1) * D.qPilot.absLogQ ≤
      Wall.logVol D (Wall.hullOf D (Wall.vcI D)) + E / 24 * ((D.ℓ : ℝ) + 9) := by
  have h5 : (5 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hpos : (0 : ℝ) < D.ℓ := by linarith
  have hℓ : 2 * (Wall.nC D : ℝ) + 1 = D.ℓ := by
    exact_mod_cast Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  have hs : Wall.sFactor (Wall.nC D) = D.ℓ * ((D.ℓ : ℝ) + 1) / 12 := by
    rw [Wall.sFactor_eq (Wall.nC_pos D), ← hℓ]
    ring
  have hscale : Wall.sFactor (Wall.nC D) * D.qPilot.absLogQ =
      ((D.ℓ : ℝ) + 1) / 24 * D.qPilot.logQ := by
    rw [hs, QPilotData.absLogQ]
    field_simp
    ring
  have hcoef : ((D.ℓ : ℝ) + 1) / 4 ≤ ((D.ℓ : ℝ) + 5) / 4 * (1 - (D.ℓ : ℝ)⁻¹) := by
    field_simp [hpos]
    linarith
  have hmass := mul_le_mul_of_nonneg_left (primeShellMass_ge_logConductorDeg D)
    (by positivity : 0 ≤ ((D.ℓ : ℝ) + 5) / 4)
  have hcond := mul_le_mul_of_nonneg_right hcoef D.logConductorDeg_nonneg
  have hq' := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ((D.ℓ : ℝ) + 1) / 24)
  have hπ := mul_nonneg (by positivity : 0 ≤ ((D.ℓ : ℝ) + 5) / 4)
    (Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi))
  have h2 := mul_nonneg (by positivity : 0 ≤ ((D.ℓ : ℝ) + 1) / 8)
    (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))
  rw [hullVolume_eq_primeShellMass,sub_one_mul,hscale]
  linarith only [hmass,hcond,hq',hπ,h2,(Wall.absLogQ_pos D).le,hE]

/-- A bound with coefficient 6 on the unscaled Tate degree implies the pilot
comparison up to an explicit additive error. -/
theorem pilotComparison_of_tateConductor (D : InitialThetaData.{0}) {E : ℝ} (hE : 0 ≤ E)
    (hq : D.qPilot.logQ ≤ 6 * D.logConductorDeg + E) :
    PilotComparisonWithError (E / 24) (concreteVariantData D) := by
  have h := gaussianCost_le_hull_of_tateConductor D hE hq
  have hg := WallEquiv.gap_eq_rhs_add D
  change -D.qPilot.absLogQ ≤ (concreteVariantData D).rhsData.rhs + E / 24 * ((D.ℓ : ℝ) + 9)
  linarith only [h,hg,WallEquiv.gap_nonneg D]

/-- It suffices to bound the excess of the unscaled Tate degree over six times the
tripodal conductor by o(height), for one admissible prime at each high Legendre point. -/
theorem abc_of_sublinear_selectedTateConductor
    (h : ∀ (K : Tripod.CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ Tripod.ptLE d, H < Tripod.tripodProviders.h x →
        SelectedLegendreComparison (fun X => X.qPilot.logQ ≤
          6 * X.data.logConductorDeg + t * Tripod.tripodProviders.h x) d x) : ABC := by
  apply abc_of_sublinear_selectedPilotError
  intro K d t ht
  obtain ⟨H, hH⟩ := h K d (24 * t) (by positivity)
  refine ⟨max H 0, fun x hx hhigh => ?_⟩
  have hpos := ((le_max_right H 0).trans_lt hhigh).le
  obtain ⟨ℓ, s, hs⟩ := hH x hx ((le_max_left H 0).trans_lt hhigh)
  refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
  have hq := hs h7 hsl hP2 hP5 hcore
  let D := Tripod.thetaDataOf Tripod.tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  have hE : 0 ≤ 24 * t * Tripod.tripodProviders.h x := by positivity
  rw [show t * Tripod.tripodProviders.h x = (24 * t * Tripod.tripodProviders.h x) / 24 by ring]
  exact pilotComparison_of_tateConductor D hE hq

end MochizukiABC
