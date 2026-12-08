import MochizukiABC.BadShell
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Pole multiplicities of the Legendre curve of a primitive triple

For positive coprime integers `a,b`, the denominator of the Legendre invariant at
`λ = a/(a+b)` is `(ab(a+b))²` away from 2. The resulting Tate degrees and the
tripodal conductor of the constructed initial theta data become finite sums over the
prime divisors of `ab(a+b)` away from `2ℓ`.
-/

namespace MochizukiABC

open Iut Iut.Tripod

theorem legendre_isElliptic_triple (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (legendre ((a : ℚ) / (a + b))).IsElliptic := by
  have hc : (0 : ℚ) < a + b := by positivity
  apply legendre_isElliptic (by positivity)
  intro h
  have := (div_eq_one_iff_eq hc.ne').mp h
  have : (0 : ℚ) < b := by exact_mod_cast hb
  linarith

/-- The primitive polynomial expression for the genuine Legendre invariant. -/
theorem legendre_j_triple {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    [(legendre ((a : ℚ) / (a + b))).IsElliptic] :
    (legendre ((a : ℚ) / (a + b))).j =
      256 * ((a ^ 2 + a * b + b ^ 2 : ℕ) : ℚ) ^ 3 /
        ((a * b * (a + b) : ℕ) : ℚ) ^ 2 := by
  rw [legendre_j]
  push_cast
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hc' : (a : ℚ) + b ≠ 0 := by positivity
  rw [show (a : ℚ) / (a + b) - 1 = -b / (a + b) by field_simp; ring]
  field_simp [ha', hb', hc']
  ring

private theorem not_dvd_legendre_numerator {p a b : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (hd : p ∣ a * b * (a + b)) : ¬ p ∣ a ^ 2 + a * b + b ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcast (n : ℕ) : (n : ZMod p) = 0 ↔ p ∣ n := CharP.cast_eq_zero_iff _ p n
  have hpair (ha : (a : ZMod p) = 0) (hb : (b : ZMod p) = 0) : False :=
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, (hcast _).mp ha, (hcast _).mp hb⟩) hab
  intro h
  replace h := (hcast _).mpr h
  replace hd := (hcast _).mpr hd
  push_cast at h hd
  rcases mul_eq_zero.mp hd with hab0 | hc0
  · rcases mul_eq_zero.mp hab0 with ha0 | hb0
    · simp [ha0] at h
      exact hpair ha0 h
    · simp [hb0] at h
      exact hpair h hb0
  · have hb0 : (b : ZMod p) = -a := by linear_combination hc0
    rw [hb0] at h
    ring_nf at h
    have ha0 : (a : ZMod p) = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
    exact hpair ha0 (by simp [hb0, ha0])

/-- The order of the pole at every prime, including the cancellation by `256` at 2. -/
theorem legendre_j_poleOrder {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) [(legendre ((a : ℚ) / (a + b))).IsElliptic] :
    max 0 (-padicValRat p (legendre ((a : ℚ) / (a + b))).j) =
      max 0 (2 * (padicValNat p (a * b * (a + b)) : ℤ) - padicValNat p 256) := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [legendre_j_triple ha hb, padicValRat.div (by positivity) (by positivity),
    padicValRat.mul (by norm_num) (by positivity)]
  simp only [padicValRat.pow, ← padicValRat_of_nat, Nat.cast_ofNat]
  change max 0 (-(padicValRat p 256 + 3 * _ - 2 * _)) = _
  rw [show padicValRat p 256 = (padicValNat p 256 : ℤ) from (padicValRat_of_nat (p := p) 256).symm]
  by_cases hd : p ∣ a * b * (a + b)
  · rw [padicValNat.eq_zero_of_not_dvd (not_dvd_legendre_numerator hp hab hd)]
    congr 1
    ring
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    simp
    omega

/-- At an odd prime each occurrence in `abc` contributes two to the pole order. -/
theorem legendre_j_poleOrder_odd {p a b : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    [(legendre ((a : ℚ) / (a + b))).IsElliptic] :
    max 0 (-padicValRat p (legendre ((a : ℚ) / (a + b))).j) =
      2 * (padicValNat p (a * b * (a + b)) : ℤ) := by
  rw [legendre_j_poleOrder hp ha hb hab]
  have h256 : ¬ p ∣ 256 := by
    rw [show 256 = 2 ^ 8 by decide]
    intro h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  rw [padicValNat.eq_zero_of_not_dvd h256]
  simp

open NumberField

theorem ordp_natCast {K : Type*} [Field K] [NumberField K] (w : FinitePlace K)
    {n : ℕ} (hn : n ≠ 0) :
    ordp K w (n : completionAt K w) = padicValNat (residueChar w) n := by
  have hp := residueChar_prime w
  have h := LocalConstruct.ordp_residueChar w
  unfold ordp at h ⊢
  rw [PadicLogVolume.norm_natCast_eq_pow hp (LocalConstruct.norm_residueChar_lt_one w) hn,
    Real.log_pow, Nat.factorization_def n hp]
  linear_combination (padicValNat (residueChar w) n : ℝ) * h

/-- The normalized completion valuation restricts to the ordinary rational valuation. -/
theorem ordp_ratCast_pos {K : Type*} [Field K] [NumberField K] (w : FinitePlace K)
    {q : ℚ} (hq : 0 < q) :
    ordp K w (q : completionAt K w) = (padicValRat (residueChar w) q : ℝ) := by
  haveI : Fact (residueChar w).Prime := ⟨residueChar_prime w⟩
  have hn := Rat.num_pos.mpr hq
  let n := q.num.natAbs
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hn.ne'
  have hrep : q = (n : ℚ) / q.den := by
    calc
      q = (q.num : ℚ) / q.den := q.num_div_den.symm
      _ = _ := by
        have he : (n : ℤ) = q.num := Int.natAbs_of_nonneg hn.le
        rw [← he, Int.cast_natCast]
  have hk (m : ℕ) (hm : m ≠ 0) : (m : completionAt K w) ≠ 0 := by
    rw [← map_natCast (algebraMap K (completionAt K w))]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  conv_lhs => rw [hrep, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_eq_mul_inv]
  conv_rhs => rw [hrep, padicValRat.div (Nat.cast_ne_zero.mpr hn0) (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  rw [LocalConstruct.ordp_mul _ _ _ (hk _ hn0) (inv_ne_zero (hk _ q.den_ne_zero)),
    LocalConstruct.ordp_inv, ordp_natCast w hn0, ordp_natCast w q.den_ne_zero]
  simp [sub_eq_add_neg]

/-- The normalized Tate order at every bad place of actual initial Θ-data with this
rational invariant is exactly twice the multiplicity in the triple. -/
theorem qOrder_eq_triple (D : InitialThetaData) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) [(legendre ((a : ℚ) / (a + b))).IsElliptic]
    (hj : D.E.j = algebraMap ℚ D.F (legendre ((a : ℚ) / (a + b))).j)
    (w : FinitePlace D.F) (hw : w ∈ badPlacesOver D.F D.E D.VBad) :
    D.qOrder w hw = ramIdx D.F w * (2 * padicValNat (residueChar w) (a * b * (a + b))) := by
  obtain ⟨v, hv, hwv⟩ := hw
  have h2 : residueChar w ≠ 2 := by
    rw [residueChar_eq_of_liesOver hwv]
    obtain ⟨k, hk⟩ := D.global.bad_odd v hv
    omega
  set j := (legendre ((a : ℚ) / (a + b))).j with hj'
  have hjpos : 0 < j := by rw [hj', legendre_j_triple ha hb]; positivity
  have hcast : FinitePlace.embedding w.maximalIdeal D.E.j = (j : completionAt D.F w) := by
    rw [hj]
    exact map_ratCast (FinitePlace.embedding w.maximalIdeal) j
  have hw' : w ∈ badPlacesOver D.F D.E D.VBad := ⟨v, hv, hwv⟩
  have ht := (ordp_tateParameter (D.tateParam w hw') (isUniformizer_unifAt w)).symm
  rw [← D.qOrder_eq_orderNat, D.ordp_tateParam_q, hcast, ordp_ratCast_pos w hjpos] at ht
  have he : (0 : ℝ) < ramIdx D.F w := by exact_mod_cast ramIdx_pos' w
  have hpos := div_pos (show (0 : ℝ) < D.qOrder w hw' by exact_mod_cast D.qOrder_pos w hw') he
  rw [ht] at hpos
  have hval : 0 ≤ -padicValRat (residueChar w) j := by exact_mod_cast hpos.le
  have hh := legendre_j_poleOrder_odd (residueChar_prime w) h2 ha hb hab
  change max 0 (-padicValRat (residueChar w) j) = _ at hh
  rw [max_eq_right hval] at hh
  have hh' : -(padicValRat (residueChar w) j : ℝ) =
      2 * padicValNat (residueChar w) (a * b * (a + b)) := by
    simpa using congrArg (fun i : ℤ => (i : ℝ)) hh
  rw [hh', div_eq_iff he.ne'] at ht
  exact_mod_cast (ht.trans (mul_comm _ _))

/-- The rational primes retained by the bad locus of the auxiliary-prime construction. -/
def triplePrimes (a b ℓ : ℕ) : Finset ℕ :=
  (a * b * (a + b)).primeFactors.filter fun p => p ≠ 2 ∧ p ≠ ℓ

/-- A union of complete finite-place fibers has weighted sum equal to the
sum over its rational residue characteristics. -/
theorem weighted_sum_over_primes {K : Type*} [Field K] [NumberField K]
    (S : Finset (FinitePlace K)) (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (hmem : ∀ w, w ∈ S ↔ residueChar w ∈ P) (g : ℕ → ℝ) :
    ∑ w ∈ S, placeWeight K w * g (residueChar w) = ∑ p ∈ P, g p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun w hw => (hmem w).mp hw)]
  apply Finset.sum_congr rfl
  intro p hp
  haveI := LocalTheory.fiber_finite K p
  letI : Fintype {w : FinitePlace K // residueChar w = p} := Fintype.ofFinite _
  let d := Module.finrank ℚ K
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  calc
    _ = ∑ w : {w : FinitePlace K // residueChar w = p}, placeWeight K w.1 * g p := by
      apply Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).2⟩)
      · simp
      · exact fun _ _ _ _ h => congrArg Subtype.val h
      · intro v _
        exact ⟨v.1, Finset.mem_filter.mpr ⟨(hmem _).mpr (by rw [v.2]; exact hp), v.2⟩, rfl⟩
      · intro w hw
        change placeWeight K w * g (residueChar w) = placeWeight K w * g p
        rw [(Finset.mem_filter.mp hw).2]
    _ = _ := by
      rw [← Finset.sum_mul]
      simp only [placeWeight, ← Finset.sum_div, ← Nat.cast_sum, LocalTheory.sum_localDeg K p (hprime p hp)]
      rw [div_self hd, one_mul]

private theorem mult_iff_dvd_triple (D : InitialThetaData) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) [(legendre ((a : ℚ) / (a + b))).IsElliptic]
    (hj : D.E.j = algebraMap ℚ D.F (legendre ((a : ℚ) / (a + b))).j)
    (w : FinitePlace D.F) (h2 : residueChar w ≠ 2) :
    HasMultiplicativeReductionAt D.E w ↔ residueChar w ∣ a * b * (a + b) := by
  set j := (legendre ((a : ℚ) / (a + b))).j
  have hjpos : 0 < j := by dsimp [j]; rw [legendre_j_triple ha hb]; positivity
  have hcast : FinitePlace.embedding w.maximalIdeal D.E.j = (j : completionAt D.F w) := by
    rw [hj]
    exact map_ratCast (FinitePlace.embedding w.maximalIdeal) j
  have ho := ordp_ratCast_pos w hjpos
  have hd : (0 : ℝ) < localDeg D.F w * Real.log (residueChar w) :=
    mul_pos (by exact_mod_cast LocalConstruct.localDeg_pos w) (Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt))
  have hneg : 1 < ‖(j : completionAt D.F w)‖ ↔ padicValRat (residueChar w) j < 0 := by
    rw [← Real.log_pos_iff (norm_nonneg _)]
    have hv : ((padicValRat (residueChar w) j : ℝ) < 0) ↔ padicValRat (residueChar w) j < 0 := by
      exact_mod_cast Iff.rfl
    rw [← hv, ← ho]
    unfold ordp
    rw [div_lt_iff₀ hd, zero_mul, neg_lt_zero]
  rw [hasMultiplicativeReductionAt_iff_of_stable _ _ (D.global.stable_reduction w),
    ← norm_emb_le_one_iff, not_le, hcast, hneg]
  have hh := legendre_j_poleOrder_odd (residueChar_prime w) h2 ha hb hab
  change max 0 (-padicValRat (residueChar w) j) = _ at hh
  have hz := @padicValNat.eq_zero_iff (residueChar w) (a * b * (a + b))
  have hp1 := (residueChar_prime w).ne_one
  have hN : a * b * (a + b) ≠ 0 := by positivity
  simp only [hp1, hN, false_or] at hz
  omega

/-- The bad places for the full retained locus are the places over the odd prime
divisors of the primitive triple away from the auxiliary prime. -/
theorem badPlacesOver_iff_triplePrimes (D : InitialThetaData) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) [(legendre ((a : ℚ) / (a + b))).IsElliptic]
    (hj : D.E.j = algebraMap ℚ D.F (legendre ((a : ℚ) / (a + b))).j)
    (hfull : ∀ w : FinitePlace D.F, w ∈ badPlacesOver D.F D.E D.VBad ↔
      HasMultiplicativeReductionAt D.E w ∧ residueChar w ≠ 2 ∧ residueChar w ≠ D.ℓ)
    (w : FinitePlace D.F) : w ∈ badPlacesOver D.F D.E D.VBad ↔
      residueChar w ∈ triplePrimes a b D.ℓ := by
  rw [hfull]
  have hn : a * b * (a + b) ≠ 0 := by positivity
  simp only [triplePrimes, Finset.mem_filter, Nat.mem_primeFactors, residueChar_prime, true_and]
  by_cases h2 : residueChar w = 2
  · simp [h2]
  · rw [mult_iff_dvd_triple D ha hb hab hj w h2]
    exact ⟨fun h => ⟨⟨h.1, hn⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

private theorem triple_sums (D : InitialThetaData) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) [(legendre ((a : ℚ) / (a + b))).IsElliptic]
    (hj : D.E.j = algebraMap ℚ D.F (legendre ((a : ℚ) / (a + b))).j)
    (hrank : Module.finrank ℚ ↥D.tripodalField = 1)
    (hfull : ∀ w : FinitePlace D.F, w ∈ badPlacesOver D.F D.E D.VBad ↔
      HasMultiplicativeReductionAt D.E w ∧ residueChar w ≠ 2 ∧ residueChar w ≠ D.ℓ) :
    D.qPilot.logQ = ∑ p ∈ triplePrimes a b D.ℓ,
      2 * (padicValNat p (a * b * (a + b)) : ℝ) * Real.log p ∧
    D.logConductorDeg = ∑ p ∈ triplePrimes a b D.ℓ, Real.log p := by
  classical
  let P := triplePrimes a b D.ℓ
  have hP (w : FinitePlace D.F) : w ∈ badPlacesOver D.F D.E D.VBad ↔ residueChar w ∈ P :=
    badPlacesOver_iff_triplePrimes D ha hb hab hj hfull w
  have hp (p : ℕ) (h : p ∈ P) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  constructor
  · have hmem (w : FinitePlace D.F) : w ∈ D.qPilot.badFinset ↔ residueChar w ∈ P := by
      rw [← Finset.mem_coe, D.qPilot.badFinset_spec, hP]
    rw [← weighted_sum_over_primes D.qPilot.badFinset P hp hmem, QPilotData.logQ,
      ← Finset.sum_attach D.qPilot.badFinset]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [qOrder_eq_triple D ha hb hab hj]
    change ((inertDeg D.F w.1 : ℝ) / Module.finrank ℚ D.F) * _ * _ = _
    simp only [placeWeight, localDeg, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · let T := D.tripodalField
    let S := (isBadTpdOf_finite D.bad_finite).toFinset
    have hS (v : FinitePlace ↥T) : v ∈ S ↔ IsBadTpdOf D.F D.E D.VBad v := Set.Finite.mem_toFinset _
    have hmem (v : FinitePlace ↥T) : v ∈ S ↔ residueChar v ∈ P := by
      rw [hS]
      constructor
      · rintro ⟨w, hw, hwv⟩
        rw [← residueChar_eq_of_liesOver (show FinitePlace.LiesOver w v from hwv)]
        exact (hP w).mp hw
      · intro hv
        obtain ⟨w, hw⟩ := FinitePlace.exists_liesOver (K := D.F) v
        exact ⟨w, (hP w).mpr (by rwa [residueChar_eq_of_liesOver hw]), hw⟩
    rw [← weighted_sum_over_primes S P hp hmem]
    change (∑ᶠ w : FinitePlace ↥T, if IsBadTpdOf D.F D.E D.VBad w then
      Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) / Module.finrank ℚ ↥T = _
    rw [finsum_eq_sum_of_support_subset (s := S) _ (by
      intro w hw
      exact (hS w).mpr (by_contra fun hn => hw (if_neg hn))), Finset.sum_div]
    refine Finset.sum_congr rfl fun w hw => ?_
    have h1 := ramIdx_le_finrank w
    have he : ramIdx ↥T w = 1 := by
      change ramIdx ↥T w ≤ Module.finrank ℚ ↥T at h1
      rw [show Module.finrank ℚ ↥T = 1 from hrank] at h1
      exact Nat.le_antisymm h1 (ramIdx_pos' w)
    rw [if_pos ((hS w).mp hw), absNorm_eq_pow_residueChar, Nat.cast_pow, Real.log_pow,
      placeWeight, localDeg, he, one_mul]
    ring

/-- The rational tripod point of the positive triple `a+b=c`. -/
noncomputable def triplePoint (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Pt :=
  letI := legendre_isElliptic_triple a b ha hb
  ratPt ((a : ℚ) / (a + b)) ne_zero_of_legendre_isElliptic ne_one_of_legendre_isElliptic

section RationalDatum

variable (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
local notation "x" => triplePoint a b ha hb
include hab

omit hab in
/-- The j-invariant already descends to its rational Legendre value before
one chooses an admissible auxiliary prime. -/
theorem triplePoint_curve_j_cast :
    letI := legendre_isElliptic_triple a b ha hb
    (P.curve x).E.j = algebraMap ℚ (P.curve x).F (legendre ((a : ℚ)/(a+b))).j := by
  letI := legendre_isElliptic_triple a b ha hb
  rw [curve_j_eq_algebraMap, legendre_j_eq_legendreJ]
  have hj : jT P x = algebraMap ℚ (tpd P x) (legendreJ ((a : ℚ) / (a+b))) := by
    apply (tpdEquiv P x).injective
    rw [tpdEquiv_jT, (tpdEquiv P x).commutes, triplePoint, gen_ratPt, map_legendreJ]
  rw [hj]
  exact (IsScalarTower.algebraMap_apply ℚ (tpd P x) (P.curve x).F _).symm

omit hab in
theorem rational_legendre_j_cast {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) :
    letI := legendre_isElliptic_triple a b ha hb
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    D.E.j = algebraMap ℚ D.F (legendre ((a : ℚ)/(a+b))).j :=
  triplePoint_curve_j_cast P ha hb

/-- At every place above a retained rational prime, the normalized order
of the q-root is the multiplicity of that prime in ab(a+b), divided by ℓ. -/
theorem rationalThetaData_ordp_qroot {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (p : Nat.Primes) (hp2 : (p : ℕ) ≠ 2) (hpℓ : (p : ℕ) ≠ ℓ)
    (hd : (p : ℕ) ∣ a*b*(a+b)) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    ∀ v : FinitePlace D.Kt, residueChar v = p →
      ordp D.Kt v (D.qroot v) = (padicValNat p (a*b*(a+b)) : ℝ) / ℓ := by
  letI := legendre_isElliptic_triple a b ha hb
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  dsimp only
  intro v hv
  let w := placeUnder (k := D.F) v
  have hvw : Iut.FinitePlace.LiesOver v w := liesOver_placeUnder v
  have hw : residueChar w = p := (residueChar_eq_of_liesOver hvw).symm.trans hv
  have hj := rational_legendre_j_cast P ha hb hℓ h7 hsl hP2 hP5 hcore
  have hbad : w ∈ badPlacesOver D.F D.E D.VBad := by
    apply (Set.ext_iff.mp ((P.curve x).badPlacesOver_VBadOf (P.arith x)) w).mpr
    refine ⟨?_, hw ▸ hp2, hw ▸ hpℓ⟩
    apply (mult_iff_dvd_triple D ha hb hab hj w (hw ▸ hp2)).mpr
    rwa [hw]
  change ordp D.Kt v (D.qroot v) = _
  rw [D.ordp_qroot v w hvw hbad, qOrder_eq_triple D ha hb hab hj w hbad, hw]
  have he : (ramIdx D.F w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  change _ / (2 * (ℓ : ℝ) * ramIdx D.F w) = _
  push_cast
  field_simp

/-- A large retained prime with multiplicity at least eight provides a place
where the q-root has order at least 8/ℓ and the torsion field is moderately ramified.
The degree estimate gives a cutoff independent of the rational point. -/
theorem rationalThetaData_moderate_place {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (p : Nat.Primes) (hlarge : 552960 * ℓ^4 + 2 ≤ (p : ℕ))
    (hm : (p : ℕ)^8 ∣ a*b*(a+b)) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    ∃ v : LocalTheory.Fiber D.Fmod (.finite p),
      let w := LocalTheory.sectPlace D.placeSect v
      ramIdx D.Kt w ≤ (p : ℕ)-2 ∧ 8/(ℓ : ℝ) ≤ ordp D.Kt w (D.qroot w) := by
  classical
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  have hex : Nonempty (LocalTheory.Fiber D.Fmod (.finite p)) := by
    by_contra h
    haveI := not_nonempty_iff.mp h
    simpa using LocalTheory.weight_sum_one D.Fmod (.finite p)
  obtain ⟨v⟩ := hex
  dsimp only
  refine ⟨v, ?_, ?_⟩
  · have hdeg : Module.finrank ℚ D.F ≤ 552960 := by
      have h := deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
        (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)
      have hrat : deg x.1 = 1 := deg_ratPt _ _
      exact h.trans (by rw [hrat, Nat.mul_one])
    have htk : Module.finrank D.F D.Kt ≤ ℓ^4 :=
      (finrank_torsionField_le D.prime).trans (card_GL_two_le ℓ)
    have h := Nat.mul_le_mul hdeg htk
    rw [Module.finrank_mul_finrank] at h
    exact (ramIdx_le_finrank (LocalTheory.sectPlace D.placeSect v)).trans (h.trans (by omega))
  · have h1 : ℓ ≤ ℓ^4 := by simpa using (Nat.pow_le_pow_right hℓ.pos (by decide : 1 ≤ 4))
    have hℓp : ℓ < (p : ℕ) := by omega
    have hp2 : (p : ℕ) ≠ 2 := by omega
    have hd := (dvd_pow_self (p : ℕ) (by decide : 8 ≠ 0)).trans hm
    rw [rationalThetaData_ordp_qroot P ha hb hab hℓ h7 hsl hP2 hP5 hcore p hp2 hℓp.ne' hd
      _ (LocalTheory.residueChar_sectPlace D.placeSect v)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (padicValNat_dvd_iff_le_of_ne_one p.2.ne_one
      (by positivity : a*b*(a+b) ≠ 0)).mp hm

/-- Both concrete pilot degree and tripodal conductor of the datum constructed at the
rational point `a/(a+b)`, as finite sums over the prime factors away from `2ℓ`. -/
theorem rationalThetaData_triple_sums {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    D.qPilot.logQ = ∑ p ∈ triplePrimes a b ℓ,
      2 * (padicValNat p (a * b * (a + b)) : ℝ) * Real.log p ∧
    D.logConductorDeg = ∑ p ∈ triplePrimes a b ℓ, Real.log p := by
  letI := legendre_isElliptic_triple a b ha hb
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  apply triple_sums D ha hb hab
  · exact rational_legendre_j_cast P ha hb hℓ h7 hsl hP2 hP5 hcore
  · change Module.finrank ℚ ↥(tpd P x) = 1
    rw [finrank_tpd, triplePoint, deg_ratPt]
  · intro w
    exact Set.ext_iff.mp ((P.curve x).badPlacesOver_VBadOf (P.arith x)) w

/-- At a rational point, the remaining Tate-degree excess counts exactly the
weighted departure of the prime multiplicities from three, away from `2ℓ`. -/
theorem rationalThetaData_tateExcess {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    D.qPilot.logQ - 6 * D.logConductorDeg =
      2 * ∑ p ∈ triplePrimes a b ℓ,
        ((padicValNat p (a * b * (a + b)) : ℝ) - 3) * Real.log p := by
  obtain ⟨hq, hf⟩ := rationalThetaData_triple_sums P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  dsimp only at hq hf ⊢
  rw [hq, hf, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- A bound on the explicit multiplicity sum gives the pilot comparison for this
rational theta datum with error `κ`. -/
theorem rationalThetaData_pilotComparison {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∑ p ∈ triplePrimes a b ℓ, ((padicValNat p (a * b * (a + b)) : ℝ) - 3) *
      Real.log p ≤ 12 * κ) :
    PilotComparisonWithError κ
      (concreteVariantData (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore)) := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  have he := rationalThetaData_tateExcess P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  change D.qPilot.logQ - 6 * D.logConductorDeg = _ at he
  have hq : D.qPilot.logQ ≤ 6 * D.logConductorDeg + 24 * κ := by linarith
  simpa using pilotComparison_of_tateConductor D (E := 24 * κ) (by positivity) hq

/-- The designated-label variant holds on every constructed rational datum whose
retained primes have multiplicity at most three in `ab(a+b)`. -/
theorem rationalThetaData_variant_of_multiplicities_le_three {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore)
    (h : ∀ p ∈ triplePrimes a b ℓ, padicValNat p (a * b * (a + b)) ≤ 3) :
    Corollary312Variant (concreteVariantData (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore)) := by
  apply (pilotComparisonWithError_zero _).mp
  apply rationalThetaData_pilotComparison P ha hb hab hℓ h7 hsl hP2 hP5 hcore le_rfl
  rw [mul_zero]
  refine Finset.sum_nonpos fun p hp => mul_nonpos_of_nonpos_of_nonneg ?_ (Real.log_natCast_nonneg p)
  exact sub_nonpos.mpr (by exact_mod_cast h p hp)

/-- On rational data the comparison of Tate degree with six times the conductor
is exactly a finite integer product inequality. -/
theorem rationalThetaData_tateConductor_iff {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    let S := triplePrimes a b ℓ
    D.qPilot.logQ ≤ 6 * D.logConductorDeg ↔
      (∏ p ∈ S, p ^ padicValNat p (a * b * (a + b))) ≤ (∏ p ∈ S, p) ^ 3 := by
  let S := triplePrimes a b ℓ
  let N := a * b * (a + b)
  have hp (p : ℕ) (h : p ∈ S) : 0 < p :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).pos
  have h₁ : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) ^ padicValNat p N :=
    Finset.prod_pos fun p h => pow_pos (by exact_mod_cast hp p h) _
  have h₂ : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos fun p h => by exact_mod_cast hp p h
  obtain ⟨hq, hf⟩ := rationalThetaData_triple_sums P ha hb hab hℓ h7 hsl hP2 hP5 hcore
  dsimp only at hq hf ⊢
  rw [hq, hf]
  change ∑ p ∈ S, 2 * (padicValNat p N : ℝ) * Real.log p ≤ 6 * ∑ p ∈ S, Real.log p ↔ _
  have hc : ((∏ p ∈ S, (p : ℝ) ^ padicValNat p N) ≤ (∏ p ∈ S, (p : ℝ)) ^ 3) ↔
      (∏ p ∈ S, p ^ padicValNat p N) ≤ (∏ p ∈ S, p) ^ 3 := by
    have h := (Nat.cast_le (α := ℝ) (m := ∏ p ∈ S, p ^ padicValNat p N) (n := (∏ p ∈ S, p) ^ 3))
    simpa only [Nat.cast_prod, Nat.cast_pow] using h
  rw [← hc, ← Real.log_le_log_iff h₁ (pow_pos h₂ 3), Real.log_pow, Real.log_prod (fun p h =>
    pow_ne_zero _ (by exact_mod_cast (hp p h).ne')), Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne')]
  simp only [Real.log_pow, Nat.cast_ofNat, mul_assoc, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith

/-- The designated-label variant holds if the part of `ab(a+b)` supported on the
retained primes is at most the cube of its radical. -/
theorem rationalThetaData_variant_of_prime_product {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore)
    (h : (∏ p ∈ triplePrimes a b ℓ, p ^ padicValNat p (a * b * (a + b))) ≤
      (∏ p ∈ triplePrimes a b ℓ, p) ^ 3) :
    Corollary312Variant (concreteVariantData (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore)) := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  have hq := (rationalThetaData_tateConductor_iff P ha hb hab hℓ h7 hsl hP2 hP5 hcore).mpr h
  apply (pilotComparisonWithError_zero _).mp
  simpa using pilotComparison_of_tateConductor D (E := 0) le_rfl (by simpa using hq)

/-- When the sum is a retained prime, it already supplies a third of the
logarithm of the part of the product supported on the retained primes. -/
theorem rationalThetaData_tate_le_of_prime_sum {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (hp : (a + b).Prime) (h2 : a + b ≠ 2) (hne : a + b ≠ ℓ) :
    let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
    D.qPilot.logQ ≤ 6 * D.logConductorDeg := by
  let N := a * b * (a + b)
  let S := triplePrimes a b ℓ
  have hN : N ≠ 0 := by dsimp [N]; positivity
  have hmem : a + b ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left _ _, hN⟩, h2, hne⟩
  have hsub : S ⊆ N.primeFactors := Finset.filter_subset _ _
  have hpart : (∏ p ∈ S, p ^ padicValNat p N) ≤ N := by
    calc
      _ ≤ ∏ p ∈ N.primeFactors, p ^ padicValNat p N :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ =>
          pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        Finset.prod_congr rfl fun p hp => by rw [Nat.factorization_def N (Nat.prime_of_mem_primeFactors hp)]
      _ = N := (Nat.prod_primeFactors_pow_factorization hN).symm
  have hprod : a + b ≤ ∏ p ∈ S, p := Finset.single_le_prod' (f := id)
    (fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos) hmem
  apply (rationalThetaData_tateConductor_iff P ha hb hab hℓ h7 hsl hP2 hP5 hcore).mpr
  apply hpart.trans
  apply le_trans _ (Nat.pow_le_pow_left hprod 3)
  calc
    N ≤ (a + b) * (a + b) * (a + b) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    _ = _ := by ring

/-- A retained odd prime sum `c = a+b` alone guarantees the designated-label variant,
regardless of the multiplicities of primes in the summands. -/
theorem rationalThetaData_variant_of_prime_sum {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hsl hP2 hP5 hcore) (hp : (a + b).Prime) (h2 : a + b ≠ 2) (hne : a + b ≠ ℓ) :
    Corollary312Variant (concreteVariantData (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore)) := by
  have hq := rationalThetaData_tate_le_of_prime_sum P ha hb hab hℓ h7 hsl hP2 hP5 hcore hp h2 hne
  apply (pilotComparisonWithError_zero _).mp
  simpa using pilotComparison_of_tateConductor _ (E := 0) le_rfl (by simpa using hq)

end RationalDatum

/-- The primitive triples `(p^n, 1, p^n+1)` realize arbitrarily high pole orders
at a fixed odd prime. -/
theorem legendre_j_poleOrder_primePower {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    {n : ℕ} (hn : n ≠ 0) :
    let a := p ^ n
    letI := legendre_isElliptic_triple a 1 (pow_pos hp.pos _) Nat.one_pos
    max 0 (-padicValRat p (legendre ((a : ℚ) / (a + (1 : ℕ)))).j) = 2 * (n : ℤ) := by
  letI := legendre_isElliptic_triple (p ^ n) 1 (pow_pos hp.pos _) Nat.one_pos
  haveI : Fact p.Prime := ⟨hp⟩
  dsimp only
  rw [legendre_j_poleOrder_odd hp h2 (pow_pos hp.pos n) Nat.one_pos (Nat.coprime_one_right _)]
  have hn' : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have h1 : ¬ p ∣ p ^ n + 1 := by
    intro hd
    have hdiv : p ∣ p ^ n := dvd_pow_self _ hn
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hdiv).mp hd))
  simp [padicValNat.mul hn' (Nat.succ_ne_zero _), padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd h1]

end MochizukiABC
