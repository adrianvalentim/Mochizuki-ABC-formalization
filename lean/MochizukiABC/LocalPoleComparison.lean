import MochizukiABC.AuxiliaryComparison

namespace MochizukiABC

open Iut Iut.LocalTheory NumberField

variable (D : InitialThetaData.{0})

/-- At a rational prime the bad weight counts precisely the bad places above it,
including when the fiber also contains good places. -/
theorem badPrimeLogWeight_eq_sum_badPlaces (p : Nat.Primes) :
    badPrimeLogWeight D p =
      ∑ w ∈ D.bad_finite.toFinset.filter (fun w => residueChar w = (p : ℕ)),
        placeWeight D.F w * Real.log p := by
  classical
  haveI := fiber_finite D.F p
  letI : Fintype {w : FinitePlace D.F // residueChar w = p} := Fintype.ofFinite _
  let c (w : FinitePlace D.F) := placeWeight D.F w * badLog D (placeUnder w)
  rw [badPrimeLogWeight, ← sum_weight_placeUnder (K := D.F),
    Fintype.sum_equiv (fiberFiniteEquiv D.F p) _ (fun v => c v.1)
      (fun v => by rw [weight_finite_eq]; rfl)]
  have hm := Finset.sum_map Finset.univ
    (Function.Embedding.subtype fun w : FinitePlace D.F => residueChar w = p) c
  simp only [Function.Embedding.coe_subtype] at hm
  rw [← hm]
  symm
  calc
    _ = ∑ w ∈ D.bad_finite.toFinset.filter (fun w => residueChar w = (p : ℕ)), c w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have h := Finset.mem_filter.mp hw
      change _ = placeWeight D.F w * badLog D (placeUnder w)
      rw [badLog,if_pos ((D.mem_badPlacesOver_iff w).mp (D.bad_finite.mem_toFinset.mp h.1)),
        ← residueChar_eq_of_liesOver (liesOver_placeUnder (k := D.Fmod) w),h.2]
    _ = _ := by
      refine Finset.sum_subset ?_ ?_
      · intro w hw
        exact Finset.mem_map.mpr ⟨⟨w,(Finset.mem_filter.mp hw).2⟩,Finset.mem_univ _,rfl⟩
      · intro w hw hn
        obtain ⟨v,-,rfl⟩ := Finset.mem_map.mp hw
        have hbad : placeUnder (k := D.Fmod) v.1 ∉ D.VBad := by
          intro h
          exact hn (Finset.mem_filter.mpr
            ⟨D.bad_finite.mem_toFinset.mpr ((D.mem_badPlacesOver_iff _).mpr h),v.2⟩)
        simp [c,badLog,hbad]

/-- Pushing normalized local degrees to rational residue characteristics preserves
the bad-place sum of every real-valued function, including signed functions. -/
theorem sum_badPlaces_eq_sum_badPrimeWeight (g : ℕ → ℝ) :
    (∑ w ∈ D.bad_finite.toFinset, placeWeight D.F w * g (residueChar w)) =
      ∑ p ∈ shellPrimes D, g p * (badPrimeLogWeight D p / Real.log p) := by
  classical
  let P (w : FinitePlace D.F) : Nat.Primes := ⟨residueChar w,residueChar_prime w⟩
  have hmaps (w : FinitePlace D.F) (h : w ∈ D.bad_finite.toFinset) : P w ∈ shellPrimes D := by
    have hu := (D.mem_badPlacesOver_iff w).mp (D.bad_finite.mem_toFinset.mp h)
    have he : P w = ⟨_,residueChar_prime (placeUnder (k := D.Fmod) w)⟩ :=
      Subtype.ext (residueChar_eq_of_liesOver (liesOver_placeUnder _))
    exact he ▸ bad_prime_mem_shellPrimes D hu
  rw [← Finset.sum_fiberwise_of_maps_to (g := P) (t := shellPrimes D) hmaps]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hset : D.bad_finite.toFinset.filter (fun w => P w = p) =
      D.bad_finite.toFinset.filter (fun w => residueChar w = (p:ℕ)) := by
    ext w
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right fun _ => ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  rw [hset,badPrimeLogWeight_eq_sum_badPlaces,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.mp hw).2]
  field_simp

/-- The signed excess in the finite Gaussian bound. Local Tate orders are divided
by absolute ramification indices before averaging with the full local degrees. -/
noncomputable def localPoleBalance (u : ℝ) : ℝ :=
  ∑ w ∈ D.bad_finite.toFinset.attach, placeWeight D.F w.1 *
    (((D.qOrder w.1 (D.bad_finite.mem_toFinset.mp w.2) : ℝ) / ramIdx D.F w.1) *
      Real.log (residueChar w.1) -
      6 * max (Real.log (residueChar w.1)) (Real.log u - Real.log 2))

theorem localPoleBalance_eq (u : ℝ) :
    localPoleBalance D u = D.qPilot.logQ -
      6 * ∑ p ∈ shellPrimes D, max (Real.log p) (Real.log u - Real.log 2) *
        (badPrimeLogWeight D p / Real.log p) := by
  classical
  rw [← sum_badPlaces_eq_sum_badPrimeWeight D (fun p => max (Real.log p) (Real.log u - Real.log 2))]
  rw [localPoleBalance,QPilotData.logQ,← Finset.sum_attach D.bad_finite.toFinset,
    Finset.mul_sum]
  simp only [InitialThetaData.qPilot]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  change placeWeight D.F w.1 * (_ - _) =
    (inertDeg D.F w.1 : ℝ) / Module.finrank ℚ D.F * _ * _ -
      6 * (placeWeight D.F w.1 * _)
  have he : (ramIdx D.F w.1 : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w.1).ne'
  unfold placeWeight localDeg
  push_cast
  field_simp

/-- The truncated conductor and the logarithm of the auxiliary prime together
cover the Gaussian coefficient at every real scale at most ℓ. -/
theorem scaled_shell_le_prime_max {p ℓ : ℕ} (hp : p.Prime) (h5 : 5 ≤ ℓ)
    {u : ℝ} (hu : 0 < u) (hul : u ≤ ℓ) :
    ((ℓ:ℝ)+1-12/ℓ) * max (Real.log p) (Real.log u-Real.log 2) ≤
      ((ℓ:ℝ)+5) * max ((1-(ℓ:ℝ)⁻¹)*Real.log p) (Real.log ℓ-Real.log p/p) := by
  have hl : (5:ℝ) ≤ ℓ := by exact_mod_cast h5
  have hl0 : 0 < (ℓ:ℝ) := by linarith
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hlog := Real.log_natCast_nonneg p
  have hcoef : (ℓ:ℝ)+1-12/ℓ ≤ ((ℓ:ℝ)+5)*(1-(ℓ:ℝ)⁻¹) := by
    field_simp
    linarith
  have hfactor : (ℓ:ℝ)+1-12/ℓ ≤ (ℓ:ℝ)+5 := by
    linarith only [div_nonneg (by norm_num : (0:ℝ) ≤ 12) hl0.le]
  rcases le_total (Real.log u - Real.log 2) (Real.log p) with h | h
  · rw [max_eq_left h]
    calc _ ≤ (((ℓ:ℝ)+5)*(1-(ℓ:ℝ)⁻¹))*Real.log p := mul_le_mul_of_nonneg_right hcoef hlog
         _ = ((ℓ:ℝ)+5)*((1-(ℓ:ℝ)⁻¹)*Real.log p) := mul_assoc _ _ _
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  · rw [max_eq_right h]
    have h2 := Real.log_le_log hp0 (show (p:ℝ) ≤ (2:ℝ)^p by exact_mod_cast p.lt_two_pow_self.le)
    rw [Real.log_pow] at h2
    have hratio : Real.log p / p ≤ Real.log 2 := (div_le_iff₀ hp0).mpr (by linarith)
    have hv : Real.log u-Real.log 2 ≤ Real.log ℓ-Real.log p/p :=
      sub_le_sub (Real.log_le_log hu hul) hratio
    exact (mul_le_mul_of_nonneg_right hfactor (hlog.trans h)).trans
      (mul_le_mul_of_nonneg_left (hv.trans (le_max_right _ _)) (by positivity))


/-- Log-shell lower bound for the bad part of an individual rational fiber. -/
theorem scaled_badPrime_le_shellMass (p : Nat.Primes) {u : ℝ} (hu : 0 < u) (hul : u ≤ D.ℓ) :
    ((D.ℓ:ℝ)+1-12/D.ℓ) * (max (Real.log p) (Real.log u-Real.log 2) *
      (badPrimeLogWeight D p / Real.log p)) ≤ ((D.ℓ:ℝ)+5)*primeShellMass D p := by
  let l := (D.ℓ:ℝ)
  let k := l+1-12/l
  let f (p : Nat.Primes) := max (Real.log p) (Real.log u-Real.log 2)
  let m (p : Nat.Primes) := max ((1-l⁻¹)*Real.log p) (Real.log l-Real.log p/p)
  let b (p : Nat.Primes) := badPrimeLogWeight D p / Real.log p
  have hl : 0 ≤ l+5 := by positivity
  change k * (f p * b p) ≤ (l+5)*primeShellMass D p
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have hb : 0 ≤ b p := div_nonneg (badPrimeLogWeight_nonneg D p) hp.le
  have hscale : k * f p ≤ (l+5) * m p :=
    scaled_shell_le_prime_max p.2 D.prime.five_le hu hul
  have hm : m p = max (1-l⁻¹) (Real.log l / Real.log p - (p:ℝ)⁻¹) * Real.log p := by
    rw [max_mul_of_nonneg _ _ hp.le]
    dsimp only [m]
    congr 1
    field_simp
  have hmass : m p * b p ≤ primeShellMass D p := by
    dsimp only [b]
    rw [hm,mul_assoc,mul_div_cancel₀ _ hp.ne']
    exact badPrimeLogWeight_mul_max_le_shellMass D p
  calc
    _ = (k * f p) * b p := (mul_assoc _ _ _).symm
    _ ≤ ((l+5) * m p) * b p := mul_le_mul_of_nonneg_right hscale hb
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmass hl

/-- Unconditional finite Gaussian estimate retaining compensation between places
in an arbitrary bad locus of a genuine initial theta datum. -/
theorem finiteGaussian_le_localPoleBalance {u : ℝ} (hu : 0 < u) (hul : u ≤ D.ℓ) :
    (((D.ℓ:ℝ)+1-12/D.ℓ)*D.qPilot.logQ)/24 -
      ((D.ℓ:ℝ)+5)/4 * ∑ p ∈ shellPrimes D, primeShellMass D p ≤
      ((D.ℓ:ℝ)+1-12/D.ℓ)/24 * localPoleBalance D u := by
  let l := (D.ℓ:ℝ)
  let k := l+1-12/l
  let f (p : Nat.Primes) := max (Real.log p) (Real.log u-Real.log 2)
  let b (p : Nat.Primes) := badPrimeLogWeight D p / Real.log p
  have hsum : k * (∑ p ∈ shellPrimes D, f p * b p) ≤
      (l+5) * ∑ p ∈ shellPrimes D, primeShellMass D p := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => scaled_badPrime_le_shellMass D p hu hul
  rw [localPoleBalance_eq]
  change k*D.qPilot.logQ/24 - (l+5)/4 * _ ≤
    k/24 * (D.qPilot.logQ - 6*∑ p ∈ shellPrimes D, f p * b p)
  linarith only [hsum]

/-- Subtracting the archimedean contribution and the nonnegative orbit gain
gives the same upper bound for the actual pilot deficit. -/
theorem pilotDeficit_le_localPoleBalance {u : ℝ} (hu : 0 < u) (hul : u ≤ D.ℓ) :
    pilotDeficit D ≤ ((D.ℓ:ℝ)+1-12/D.ℓ)/24 * localPoleBalance D u := by
  have hg := WallEquiv.gap_nonneg D
  rw [gap_eq_processionOrbitGain] at hg
  have hπ := archimedeanShellVolume_pos D.ℓ
  unfold archimedeanShellVolume at hπ
  unfold pilotDeficit
  linarith only [finiteGaussian_le_localPoleBalance D hu hul,hg,hπ]

/-- Nonpositive total excess certifies the exact comparisons even when some
places individually exceed the threshold. -/
theorem exactComparison_of_localPoleBalance {u : ℝ} (hu : 0 < u) (hul : u ≤ D.ℓ)
    (hs : localPoleBalance D u ≤ 0) :
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  have h5 : (5:ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hpos : (0:ℝ) < D.ℓ := by linarith
  have hk : 0 ≤ (D.ℓ:ℝ)+1-12/D.ℓ := by
    rw [le_sub_iff_add_le,zero_add,div_le_iff₀ hpos]
    nlinarith
  exact exactComparison_of_finite_gaussian D (sub_nonpos.mp
    ((finiteGaussian_le_localPoleBalance D hu hul).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)))

/-- At each bad place one may use either the normalized order bound six or the
prime-power bound at scale u, independently of the choices at all other places. -/
theorem exactComparison_of_localPoleBounds {u : ℝ} (hu : 0 < u) (hul : u ≤ D.ℓ)
    (h : ∀ w : FinitePlace D.F, ∀ hw : w ∈ badPlacesOver D.F D.E D.VBad,
      (D.qOrder w hw : ℝ) / ramIdx D.F w ≤ 6 ∨
        (residueChar w : ℝ) ^ D.qOrder w hw ≤ (u/2) ^ (6 * ramIdx D.F w)) :
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
      Corollary312Variant (concreteVariantData D) := by
  apply exactComparison_of_localPoleBalance D hu hul
  apply Finset.sum_nonpos
  intro w _
  apply mul_nonpos_of_nonneg_of_nonpos (by unfold placeWeight; positivity)
  apply sub_nonpos.mpr
  let z := w.val
  have hz := D.bad_finite.mem_toFinset.mp w.property
  rcases h z hz with hq|hq
  · exact (mul_le_mul_of_nonneg_right hq (Real.log_natCast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  · have hp : (0:ℝ) < residueChar z := by exact_mod_cast (residueChar_prime z).pos
    have hh := Real.log_le_log (pow_pos hp _) hq
    rw [Real.log_pow,Real.log_pow,Real.log_div hu.ne' (by norm_num)] at hh
    push_cast at hh
    have he : (0:ℝ) < ramIdx D.F z := by exact_mod_cast ramIdx_pos' z
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 6))
    change (D.qOrder z hz : ℝ) / ramIdx D.F z * Real.log (residueChar z) ≤
      6 * (Real.log u - Real.log 2)
    rw [div_mul_eq_mul_div,div_le_iff₀ he]
    linarith only [hh]

end MochizukiABC
