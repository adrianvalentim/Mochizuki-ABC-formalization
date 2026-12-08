import MochizukiABC.BadShell
import Iut.Tower.DifferentBound

set_option autoImplicit false

namespace MochizukiABC

open Iut Iut.LocalTheory NumberField
open scoped Classical

/-- A ramification index in a subfield suffices to bound the shell from below,
even when the full ramification index exceeds the tame shell range. -/
theorem logShellRadius_ge_of_small_subindex {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} {w : FinitePlace K} (hp : residueChar w = p)
    {a : ℕ} (ha : 0 < a) (hsmall : a ≤ (p : ℕ) - 2) (hd : a ∣ ramIdx K w) :
    1 - (a : ℝ)⁻¹ ≤ LocalConstruct.logShellRadius w p := by
  obtain ⟨m, he⟩ := hd
  have hm : 0 < m := by
    by_contra! hz
    have := ramIdx_pos' w
    simp [show m = 0 by omega] at he
    omega
  have hp3 : (3 : ℕ) ≤ p := by omega
  have hpne : (p : ℕ) ≠ 2 := by omega
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show (2 : ℕ) < p by omega))
  have has : (a : ℝ) ≤ (p : ℝ) - 2 := by
    have : a + 2 ≤ (p : ℕ) := by omega
    exact (le_sub_iff_add_le).2 (by exact_mod_cast this)
  have hceil : ⌈(ramIdx K w : ℝ) / ((p : ℝ) - 2)⌉ ≤ (m : ℤ) := by
    apply Int.ceil_le.mpr
    push_cast
    apply (div_le_iff₀ hp2).2
    rw [he, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left has (Nat.cast_nonneg m)
  have hexp : logLatticeA p (ramIdx K w) ≤ (a : ℝ)⁻¹ := by
    rw [logLatticeA, if_neg hpne, he, Nat.cast_mul, inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).2
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    rw [he] at hceil
    exact_mod_cast hceil
  have hl := (logShellRadius_bounds w hp).1
  simpa only [if_neg hpne, add_zero] using (sub_le_sub_left hexp 1).trans
    (by simpa only [if_neg hpne, add_zero] using hl)

/-- The absolute ramification of each tripodal place divides that of the
selected lift of its field-of-moduli place. -/
theorem tripodalRamIdx_dvd_selected (D : InitialThetaData.{0}) (u : FinitePlace ↥D.tripodalField) :
    ramIdx (↥D.tripodalField) u ∣ ramIdx D.Kt (D.V.sectFin (placeUnder (k := D.Fmod) u)) := by
  letI : IsScalarTower D.Fmod (↥D.tripodalField) D.Kt := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨v, hv⟩ := FinitePlace.exists_liesOver (K := D.Kt) u
  have hv0 := FinitePlace.liesOver_trans hv (liesOver_placeUnder (k := D.Fmod) u)
  rw [← ramIdx_eq_of_liesOver hv0 (D.V.sectFin_liesOver _), ramIdx_eq_mul hv]
  exact dvd_mul_right _ _

theorem logShellRadius_ge_tripodal (D : InitialThetaData.{0}) (u : FinitePlace ↥D.tripodalField)
    {p : Nat.Primes} (hp : residueChar u = p)
    (hs : Module.finrank ℚ (↥D.tripodalField) + 2 ≤ (p : ℕ)) :
    1 - (ramIdx (↥D.tripodalField) u : ℝ)⁻¹ ≤
      LocalConstruct.logShellRadius (D.V.sectFin (placeUnder (k := D.Fmod) u)) p := by
  have hp' := (residueChar_eq_of_liesOver (D.V.sectFin_liesOver (placeUnder (k := D.Fmod) u))).trans
    ((residueChar_eq_of_liesOver (liesOver_placeUnder (k := D.Fmod) u)).symm.trans hp)
  apply logShellRadius_ge_of_small_subindex hp' (ramIdx_pos' u) _ (tripodalRamIdx_dvd_selected D u)
  have hdeg := ramIdx_le_finrank u
  omega

/-- Serre's different bound over the rational integers, in the form needed for
both the tame range and a uniform bound at the finitely many small primes. -/
theorem ordDifferent_add_one_le_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) {n : ℕ} (h : ¬ residueChar w ^ (n + 1) ∣ ramIdx K w) :
    ordDifferent K w + 1 ≤ ramIdx K w * (n + 1) := by
  let P := Ideal.span {(residueChar w : ℤ)}
  have hp := residueChar_prime w
  have hP : P ≠ ⊥ := LocalConstruct.span_prime_ne_bot hp
  haveI : P.IsMaximal := LocalConstruct.span_prime_isMaximal hp
  haveI := liesOver_span_residueChar w
  haveI : w.maximalIdeal.asIdeal.IsMaximal := w.maximalIdeal.isPrime.isMaximal w.maximalIdeal.ne_bot
  letI : NeZero (residueChar w) := ⟨hp.ne_zero⟩
  haveI : Finite (ℤ ⧸ P) := by
    change Finite (ℤ ⧸ Ideal.span {(residueChar w : ℤ)})
    exact Finite.of_equiv (ZMod (residueChar w)) (Int.quotientSpanNatEquivZMod _).symm.toEquiv
  have he : P.ramificationIdx' w.maximalIdeal.asIdeal = ramIdx K w :=
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ hP
  have hmem : ((P.ramificationIdx' w.maximalIdeal.asIdeal : ℕ) : ℤ) ∉ P ^ (n + 1) := by
    rw [he]
    change (ramIdx K w : ℤ) ∉ Ideal.span {(residueChar w : ℤ)} ^ _
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact h
  have hb := Serre.not_pow_dvd_differentIdeal P w.maximalIdeal.asIdeal hP n hmem
  rw [he] at hb
  have hpos := ramIdx_pos' w
  have hepos : 1 ≤ ramIdx K w * (n+1) := Nat.mul_pos hpos (Nat.succ_pos _)
  have hle := ordAt_le_of_not_pow_dvd _ differentIdeal_ne_bot w (ramIdx K w * (n+1) - 1)
    (by rwa [Nat.sub_add_cancel hepos])
  rw [ordDifferent_eq_ordAt]
  omega

private theorem weightedDiffCond_le_shellRadius (D : InitialThetaData.{0})
    (u : FinitePlace ↥D.tripodalField) {p : Nat.Primes} (hp : residueChar u = p)
    (hs : Module.finrank ℚ (↥D.tripodalField) + 2 ≤ (p : ℕ)) {a : ℝ}
    (ha : 1 - (D.ℓ : ℝ)⁻¹ ≤ a) (ha1 : a ≤ 1) :
    let b : ℝ := if IsBadTpdOf D.F D.E D.VBad u then 1 else 0
    a * ((ordDifferent (↥D.tripodalField) u + b) / (ramIdx (↥D.tripodalField) u : ℝ)) ≤
      LocalConstruct.logShellRadius (D.V.sectFin (placeUnder (k := D.Fmod) u)) p +
        (if (p : ℕ) ∈ D.badChars then a - (1 - (D.ℓ : ℝ)⁻¹) else 0) := by
  classical
  dsimp only
  have he : 0 < ramIdx (↥D.tripodalField) u := ramIdx_pos' u
  have hr : (0 : ℝ) < ramIdx (↥D.tripodalField) u := by exact_mod_cast he
  have hlarge : ramIdx (↥D.tripodalField) u < residueChar u := by
    rw [hp]
    have := ramIdx_le_finrank u
    omega
  have hdiff := ordDifferent_add_one_le_of_not_dvd u (n := 0) (by
    simpa using (Nat.not_dvd_of_pos_of_lt he hlarge))
  rw [Nat.zero_add, Nat.mul_one] at hdiff
  have hd : (ordDifferent (↥D.tripodalField) u : ℝ) + 1 ≤ ramIdx (↥D.tripodalField) u := by
    exact_mod_cast hdiff
  have hℓ : (1 : ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.ℓ_prime.one_le
  have hfac : 0 ≤ 1 - (D.ℓ : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hℓ)
  by_cases hb : IsBadTpdOf D.F D.E D.VBad u
  · rw [if_pos hb]
    obtain ⟨w, ⟨q, hq, hwq⟩, hwu⟩ := hb
    have hqu := FinitePlace.liesOver_trans (show FinitePlace.LiesOver w u from hwu)
      (liesOver_placeUnder (k := D.Fmod) u)
    have hqeq := (eq_placeUnder_of_liesOver hwq).trans (eq_placeUnder_of_liesOver hqu).symm
    have hv := D.V.sectFin_liesOver (placeUnder (k := D.Fmod) u)
    have hpc := (residueChar_eq_of_liesOver hv).trans
      ((residueChar_eq_of_liesOver (liesOver_placeUnder (k := D.Fmod) u)).symm.trans hp)
    have hbad : (p:ℕ) ∈ D.badChars :=
      ((residueChar_eq_of_liesOver (show FinitePlace.LiesOver w u from hwu)).trans hp) ▸
        D.bad_residueChar_mem w ⟨q,hq,hwq⟩
    rw [if_pos hbad]
    linarith only [mul_le_of_le_one_right (hfac.trans ha) ((div_le_one hr).2 hd),
      logShellRadius_ge_of_bad D hpc ⟨_, hqeq ▸ hq, hv⟩]
  · rw [if_neg hb, add_zero]
    have hcharge : 0 ≤ (if (p : ℕ) ∈ D.badChars then a - (1 - (D.ℓ : ℝ)⁻¹) else 0) := by
      split_ifs <;> first | exact sub_nonneg.mpr ha | rfl
    apply le_trans _ (le_add_of_nonneg_right hcharge)
    apply le_trans _ (logShellRadius_ge_tripodal D u hp hs)
    apply le_trans (mul_le_of_le_one_left (by positivity) ha1) ?_
    rw [div_le_iff₀ hr, sub_mul, inv_mul_cancel₀ hr.ne', one_mul]
    linarith only [hd]


/-- A large prime sees the local different and the truncated conductor
simultaneously in the designated section. At a bad place their sum has
numerator at most the ramification index. -/
theorem differentAndConductor_le_shellRadius (D : InitialThetaData.{0})
    (u : FinitePlace ↥D.tripodalField) {p : Nat.Primes} (hp : residueChar u = p)
    (hs : Module.finrank ℚ (↥D.tripodalField) + 2 ≤ (p : ℕ)) :
    let b : ℝ := if IsBadTpdOf D.F D.E D.VBad u then 1 else 0
    (1 - (D.ℓ : ℝ)⁻¹) * ((ordDifferent (↥D.tripodalField) u + b) /
      (ramIdx (↥D.tripodalField) u : ℝ)) ≤
      LocalConstruct.logShellRadius (D.V.sectFin (placeUnder (k := D.Fmod) u)) p := by
  simpa only [sub_self, ite_self, add_zero] using
    (weightedDiffCond_le_shellRadius D u hp hs (a := 1 - (D.ℓ : ℝ)⁻¹) le_rfl
      (sub_le_self _ (by positivity)))

/-- A partial sum over places is bounded by the full fiber average at their
residue characteristic. -/
private theorem sum_filter_le_fiber {T : Type*} [Field T] [NumberField T]
    (p : Nat.Primes) (U : Finset (FinitePlace T)) (f : FinitePlace T → ℝ)
    (hn : ∀ u, 0 ≤ f u) :
    ∑ u ∈ U.filter (fun u => residueChar u = p), placeWeight T u * f u ≤
      ∑ v : Fiber T (.finite p), weight T (.finite p) v * f (fiberPlace T v) := by
  classical
  haveI := fiber_finite T p
  letI : Fintype {w : FinitePlace T // residueChar w = (p : ℕ)} := Fintype.ofFinite _
  rw [Fintype.sum_equiv (fiberFiniteEquiv T p) _ (fun u => placeWeight T u.val * f u.val)
    (fun v => by rw [weight_finite_eq]; rfl)]
  let V := (Set.finite_coe_iff.mp (Finite.of_fintype {w : FinitePlace T // residueChar w = p})).toFinset
  rw [← Finset.sum_subtype (p := fun w : FinitePlace T => residueChar w = (p : ℕ))
    V (fun _ => Set.Finite.mem_toFinset _) (fun w => placeWeight T w * f w)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun w hw => (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hw).2)
    (fun w _ _ => mul_nonneg (by unfold placeWeight; positivity) (hn w))

/-- Uniform allowance for the different and conductor at the small residue
characteristics on a degree range. -/
noncomputable def smallPrimeAllowance (d : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (d + 2)).subtype Nat.Prime, ((d : ℝ) + 1) * Real.log p

private noncomputable def localDiffCond (D : InitialThetaData.{0}) (u : FinitePlace ↥D.tripodalField) :
    ℝ := ((ordDifferent (↥D.tripodalField) u : ℝ) + (if IsBadTpdOf D.F D.E D.VBad u then 1 else 0)) /
      ramIdx (↥D.tripodalField) u

/-- The normalized different plus conductor equals the sum of its weighted
place contributions, with finite support. -/
private theorem diffCond_eq_sum (D : InitialThetaData.{0}) :
    ∃ U : Finset (FinitePlace ↥D.tripodalField),
      logDifferentDeg (↥D.tripodalField) + D.logConductorDeg =
        ∑ u ∈ U, placeWeight (↥D.tripodalField) u * (localDiffCond D u * Real.log (residueChar u)) := by
  let T := ↥D.tripodalField
  let diff := differentIdeal ℤ (𝓞 T)
  let U := (ordAt_support_finite diff).toFinset ∪ (isBadTpdOf_finite D.bad_finite).toFinset
  have hd (u) (hu : ordAt diff u ≠ 0) : u ∈ U :=
    Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hu)
  have hb (u) (hu : IsBadTpdOf D.F D.E D.VBad u) : u ∈ U :=
    Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hu)
  refine ⟨U, ?_⟩
  change Real.log (Ideal.absNorm diff) / Module.finrank ℚ T +
    (∑ᶠ u : FinitePlace T, if IsBadTpdOf D.F D.E D.VBad u then
      Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) else 0) / Module.finrank ℚ T = _
  rw [log_absNorm_eq_sum_ordAt diff differentIdeal_ne_bot U hd,
    finsum_eq_sum_of_support_subset (s := U) _ (fun u hu => hb u (by_contra fun hn => hu (if_neg hn))),
    Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hr : (ramIdx T u : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' u).ne'
  have hn : (Module.finrank ℚ T : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [localDiffCond, ordDifferent_eq_ordAt, placeWeight, localDeg, Nat.cast_mul]
  change _ = (ramIdx T u * (inertDeg T u : ℝ) / Module.finrank ℚ T) *
    (((ordAt diff u : ℝ) + (if IsBadTpdOf D.F D.E D.VBad u then 1 else 0)) /
      ramIdx T u * Real.log (residueChar u))
  by_cases h : IsBadTpdOf D.F D.E D.VBad u
  · simp only [if_pos h, absNorm_eq_pow_residueChar, Nat.cast_pow, Real.log_pow]
    field_simp
  · simp only [if_neg h, zero_div, add_zero]
    field_simp

private theorem weightedDiffCond_le_shellMass (D : InitialThetaData.{0}) {d : ℕ}
    (hd : Module.finrank ℚ (↥D.tripodalField) ≤ d) {a : ℝ}
    (ha : 1 - (D.ℓ : ℝ)⁻¹ ≤ a) (ha1 : a ≤ 1) :
    a * (logDifferentDeg (↥D.tripodalField) + D.logConductorDeg) ≤
      (∑ p ∈ shellPrimes D, primeShellMass D p) + (smallPrimeAllowance d +
        (a - (1 - (D.ℓ : ℝ)⁻¹)) * ∑ p ∈ D.badChars.subtype Nat.Prime, Real.log p) := by
  let T := ↥D.tripodalField
  let extra := a - (1 - (D.ℓ : ℝ)⁻¹)
  have hE : 0 ≤ extra := sub_nonneg.mpr ha
  let bad := D.badChars.subtype Nat.Prime
  let small : Finset Nat.Primes := (Finset.range (d + 2)).subtype Nat.Prime
  let charge (p : Nat.Primes) := if p ∈ bad then extra * Real.log p else 0
  have hcharge (p : Nat.Primes) : 0 ≤ charge p := by dsimp [charge]; split_ifs <;> positivity
  let budget (p : Nat.Primes) : ℝ := (if p ∈ small then ((d : ℝ) + 1) * Real.log p else 0) + charge p
  let radius (p : Nat.Primes) (u : FinitePlace D.Fmod) := LocalConstruct.logShellRadius (D.V.sectFin u) p
  let primeOf (u : FinitePlace T) : Nat.Primes := ⟨residueChar u, residueChar_prime u⟩
  obtain ⟨U, hU⟩ := diffCond_eq_sum D
  let S := (shellPrimes D ∪ small ∪ bad) ∪ U.image primeOf
  have hbudget (p : Nat.Primes) : 0 ≤ budget p := by
    dsimp only [budget]
    apply add_nonneg _ (hcharge p)
    split_ifs <;> positivity
  have hlocal (p : Nat.Primes) (u : FinitePlace T) (hp : residueChar u = p) :
      a * (localDiffCond D u * Real.log p) ≤ radius p (placeUnder u) * Real.log p + budget p := by
    have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg _
    have hrad : 0 ≤ radius p (placeUnder u) := logShellRadius_nonneg
      ((residueChar_eq_of_liesOver (D.V.sectFin_liesOver (placeUnder (k := D.Fmod) u))).trans
        ((residueChar_eq_of_liesOver (liesOver_placeUnder (k := D.Fmod) u)).symm.trans hp))
    rw [← mul_assoc]
    by_cases hsmall : p ∈ small
    · have hlt : ramIdx T u < residueChar u ^ (d+1) := by
        have hpow := Nat.pow_le_pow_left (residueChar_prime u).two_le (d+1)
        exact ((ramIdx_le_finrank u).trans hd).trans_lt ((d.lt_two_pow_self.trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))).trans_le hpow)
      have hdiff := ordDifferent_add_one_le_of_not_dvd u (Nat.not_dvd_of_pos_of_lt (ramIdx_pos' u) hlt)
      have hterm : localDiffCond D u ≤ (d : ℝ) + 1 := by
        apply (div_le_iff₀ (by exact_mod_cast ramIdx_pos' u)).2
        have hh : (ordDifferent T u : ℝ) + 1 ≤ (ramIdx T u : ℝ) * (d + 1 : ℝ) := by exact_mod_cast hdiff
        change (ordDifferent T u : ℝ) + _ ≤ _
        split_ifs <;> linarith only [hh]
      have h0 : 0 ≤ localDiffCond D u := by unfold localDiffCond; split_ifs <;> positivity
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left h0 ha1).trans hterm) hlog).trans
        (by dsimp only [budget]; rw [if_pos hsmall]; linarith only [mul_nonneg hrad hlog, hcharge p])
    · have hl : d + 2 ≤ (p : ℕ) := by
        exact Nat.le_of_not_lt (fun hh => hsmall (Finset.mem_subtype.mpr (Finset.mem_range.mpr hh)))
      have h := mul_le_mul_of_nonneg_right (weightedDiffCond_le_shellRadius D u hp (by omega) ha ha1) hlog
      by_cases hb : (p : ℕ) ∈ D.badChars
      · have hB : p ∈ bad := Finset.mem_subtype.mpr hb
        simpa only [localDiffCond, budget, radius, extra, if_neg hsmall, zero_add, charge,
          if_pos hB, if_pos hb, add_mul] using h
      · have hB : p ∉ bad := fun h => hb (Finset.mem_subtype.mp h)
        simpa only [localDiffCond, budget, radius, if_neg hsmall, zero_add, charge,
          if_neg hB, if_neg hb, add_zero] using h
  rw [hU, Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (g := primeOf) (t := S)
    (fun u hu => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))]
  calc _ ≤ ∑ p ∈ S, (primeShellMass D p + budget p) := by
          apply Finset.sum_le_sum
          intro p _
          have hf : ∀ u : FinitePlace T, residueChar u = p → 0 ≤
              radius p (placeUnder u) * Real.log p + budget p := by
            intro u hp
            have hr : 0 ≤ radius p (placeUnder u) := logShellRadius_nonneg
              ((residueChar_eq_of_liesOver (D.V.sectFin_liesOver _)).trans
                ((residueChar_eq_of_liesOver (liesOver_placeUnder (k := D.Fmod) u)).symm.trans hp))
            exact add_nonneg (mul_nonneg hr (Real.log_natCast_nonneg _)) (hbudget p)
          let f (u : FinitePlace T) := if residueChar u = p then
            radius p (placeUnder u) * Real.log p + budget p else 0
          calc _ ≤ ∑ u ∈ U.filter (fun u => residueChar u = p), placeWeight T u * f u := by
                  have hset : U.filter (fun u => primeOf u = p) = U.filter (fun u => residueChar u = p) := by
                    ext u
                    simp only [Finset.mem_filter]
                    exact and_congr_right fun _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
                  rw [hset]
                  apply Finset.sum_le_sum
                  intro u hu
                  have hp := (Finset.mem_filter.mp hu).2
                  change residueChar u = _ at hp
                  rw [mul_left_comm a (placeWeight _ u)]
                  simp only [f, hp, ↓reduceIte]
                  exact mul_le_mul_of_nonneg_left (hlocal p u hp) (by unfold placeWeight; positivity)
               _ ≤ ∑ v : Fiber T (.finite p), weight T (.finite p) v * f (fiberPlace T v) := sum_filter_le_fiber p U f (fun u => by dsimp [f]; split_ifs with hp; exact hf u hp; rfl)
               _ = _ := by
                  have hsum := sum_weight_placeUnder (K := T) p
                    (fun w : FinitePlace D.Fmod => radius p w * Real.log p)
                  simp only [f, residueChar_fiberPlace, ↓reduceIte, mul_add, Finset.sum_add_distrib]
                  rw [← Finset.sum_mul, weight_sum_one, one_mul]
                  rw [hsum]
                  rfl
       _ = _ := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_subset (fun p hp => Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
              (fun p _ hp => primeShellMass_eq_zero_outside D hp) |>.symm
          · dsimp only [budget, charge]
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr (Finset.ext fun p => Finset.mem_filter.trans ⟨And.right, fun hp =>
                ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp)),hp⟩⟩)
                fun _ _ => rfl
            · exact Finset.sum_congr (Finset.ext fun p => Finset.mem_filter.trans ⟨And.right, fun hp =>
                ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hp),hp⟩⟩) fun _ _ => rfl

/-- The shell mass sees the normalized different and conductor of the tripodal
field together, up to a constant depending only on its degree bound. -/
theorem differentAndConductor_le_shellMass (D : InitialThetaData.{0}) {d : ℕ}
    (hd : Module.finrank ℚ (↥D.tripodalField) ≤ d) :
    (1 - (D.ℓ : ℝ)⁻¹) * (logDifferentDeg (↥D.tripodalField) + D.logConductorDeg) ≤
      (∑ p ∈ shellPrimes D, primeShellMass D p) + smallPrimeAllowance d := by
  simpa only [sub_self, zero_mul, add_zero] using (weightedDiffCond_le_shellMass D hd
    (a := 1 - (D.ℓ : ℝ)⁻¹) le_rfl (sub_le_self _ (by positivity)))

/-- With coefficient one, the finite-prime loss above the bounded small primes is
charged solely to bad rational primes, with a factor 1/ℓ. -/
theorem differentAndConductor_le_shellMass_add_badPrimes (D : InitialThetaData.{0}) {d : ℕ}
    (hd : Module.finrank ℚ (↥D.tripodalField) ≤ d) :
    logDifferentDeg (↥D.tripodalField) + D.logConductorDeg ≤
      (∑ p ∈ shellPrimes D, primeShellMass D p) + smallPrimeAllowance d +
      (D.ℓ : ℝ)⁻¹ * ∑ p ∈ D.badChars.subtype Nat.Prime, Real.log p := by
  simpa only [one_mul, sub_sub_cancel, add_assoc] using
    (weightedDiffCond_le_shellMass D hd (a := 1) (sub_le_self _ (by positivity)) le_rfl)

end MochizukiABC
