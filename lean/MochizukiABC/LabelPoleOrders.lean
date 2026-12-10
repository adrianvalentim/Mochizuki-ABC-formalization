import MochizukiABC.LabelFiberSum
import MochizukiABC.OrbitAsymptotic
import MochizukiABC.StepXIAudit

/-! # The contribution from different Tate orders at places over the same prime

For the hull of the union of all labels, compare the largest orbit radius
with the label of smallest ordinary Tate order in the same tuple. The
difference is bounded using the actual weights of the single-place fiber.
-/

namespace MochizukiABC

open Iut Iut.LocalTheory Iut.Wall Iut.WallEquiv Iut.Tripod
open scoped Classical
noncomputable section

variable (D : InitialThetaData.{0})

/-- Ordinary Tate order of the multiplier in capsule i at a place over p. -/
def labelTateOrder (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) : ℝ :=
  thetaOrder D i (sectPlace D.placeSect v)

/-- Advantage in this tuple from choosing the smallest Tate order in place
of the designated order, before applying the second indeterminacy. -/
def tuplePoleExcess (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) : ℝ :=
  let d := InitialThetaData.distinguished (nC D) i
  (labelTateOrder D i p (c d) -
    Finset.univ.inf' ⟨d, Finset.mem_univ _⟩ (fun l => labelTateOrder D i p (c l))) * Real.log p

def processionPoleExcess : ℝ :=
  (∑ i : Fin (nC D), ∑ p ∈ D.badChars.subtype Nat.Prime,
    ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
      tupleWeight (.finite p) c * tuplePoleExcess D i p c) / nC D

private abbrev labelGain (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :=
  placeOrbitGain p (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v) ^ (i.val + 1)^2)

private theorem labelGain_nonneg (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    0 ≤ labelGain D i p v := by
  have h := ind2Term_nonneg D i p (fun _ => v)
  rwa [ind2Term_eq_placeOrbitGain] at h

private theorem one_le_degree_mul_weight (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    1 ≤ (Module.finrank ℚ D.Fmod : ℝ) * weight D.Fmod (.finite p) v := by
  rw [weight_finite_eq]
  change 1 ≤ _ * ((localDeg D.Fmod (fiberPlace D.Fmod v) : ℝ) / _)
  rw [mul_div_cancel₀ _ (finrank_pos D.Fmod).ne']
  exact_mod_cast LocalConstruct.localDeg_pos _

private theorem labelGain_le_degree_mul_gap (i : Fin (nC D)) (p : Nat.Primes)
    (v : Fiber D.Fmod (.finite p)) :
    labelGain D i p v ≤ Module.finrank ℚ D.Fmod * gapHullAt D i (.finite p) := by
  let n : ℝ := Module.finrank ℚ D.Fmod
  let w := weight D.Fmod (.finite p)
  have hsum : w v * labelGain D i p v ≤ gapHullAt D i (.finite p) := by
    rw [gapHullAt_eq_placeSum]
    exact Finset.single_le_sum (f := fun z => w z * labelGain D i p z)
      (fun z _ => mul_nonneg (weight_pos _ _ _).le (labelGain_nonneg D i p z)) (Finset.mem_univ v)
  have hw := one_le_degree_mul_weight D p v
  calc
    _ = 1 * labelGain D i p v := (one_mul _).symm
    _ ≤ (n * w v) * labelGain D i p v := mul_le_mul_of_nonneg_right hw (labelGain_nonneg D i p v)
    _ = n * (w v * labelGain D i p v) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (finrank_pos D.Fmod).le

/-- Tuple comparison in log-volume units. Adding back the designated orbit
gain leaves a nonnegative error controlled by the average gain in the fiber
times its field degree. -/
theorem labelTupleExcess_pole_bounds (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    let x := labelTupleExcess D i p c + ind2Term D i p c
    tuplePoleExcess D i p c ≤ x ∧
      x ≤ tuplePoleExcess D i p c + Module.finrank ℚ D.Fmod * gapHullAt D i (.finite p) := by
  let d := InitialThetaData.distinguished (nC D) i
  let hn : (Finset.univ : Finset (InitialThetaData.Lab (nC D) i)).Nonempty := ⟨d, Finset.mem_univ _⟩
  let f l := labelOrbitShift D i p (c l)
  let t l := labelTateOrder D i p (c l)
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_mem_eq_sup' hn f
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_mem_eq_inf' hn t
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg _
  have hf := mul_le_mul_of_nonneg_right
    (Finset.le_sup' f (Finset.mem_univ j) : f j ≤ Finset.univ.sup' hn f) hlog
  have ht := mul_le_mul_of_nonneg_right
    (Finset.inf'_le t (Finset.mem_univ k) : Finset.univ.inf' hn t ≤ t k) hlog
  rw [hk] at hf
  rw [hj] at ht
  have hgain (l) : labelGain D i p (c l) = (f l + t l) * Real.log p := rfl
  rw [ind2Term_eq_placeOrbitGain]
  change (t d - Finset.univ.inf' hn t) * _ ≤
    (Finset.univ.sup' hn f - f d) * _ + labelGain D i p (c d) ∧ _
  change _ ∧ (Finset.univ.sup' hn f - f d) * _ + labelGain D i p (c d) ≤
    (t d - Finset.univ.inf' hn t) * _ + _
  rw [hk, hj, hgain]
  have hlo := labelGain_nonneg D i p (c j)
  have hhi := labelGain_le_degree_mul_gap D i p (c k)
  rw [hgain] at hlo hhi
  constructor <;> linarith only [hlo, hhi, ht, hf]

/-- In a tuple of independent places, bound the expected minimum by
conditioning on the designated coordinate. When any other coordinate
equals v₀ the minimum is attained. -/
private theorem expected_excess_bounds {L V : Type*} [Fintype L] [Fintype V] [DecidableEq L]
    (d : L) (w t : V → ℝ) (hw : ∑ v, w v = 1) (hwpos : ∀ v, 0 ≤ w v)
    (v₀ : V) (hmin : ∀ v, t v₀ ≤ t v) :
    let avg := ∑ v, w v * (t v - t v₀)
    let mass := ∑ c : L → V, (∏ l, w (c l)) *
      (t (c d) - Finset.univ.inf' ⟨d, Finset.mem_univ _⟩ (fun l => t (c l)))
    (1 - (1-w v₀)^(Fintype.card L - 1)) * avg ≤ mass ∧ mass ≤ avg := by
  classical
  let hn : (Finset.univ : Finset L).Nonempty := ⟨d, Finset.mem_univ _⟩
  let M (c : L → V) := Finset.univ.inf' hn (fun l => t (c l))
  let W (c : L → V) := ∏ l, w (c l)
  let J : V → ℝ := fun v => if v = v₀ then 0 else 1
  let delta (v : V) := t v - t v₀
  let g (i : L) (v : V) := w v * (if i = d then delta v else J v)
  have hmask (c : L → V) :
      M c - t v₀ ≤ delta (c d) * ∏ i ∈ Finset.univ.erase d, J (c i) := by
    by_cases hit : ∃ i ∈ Finset.univ.erase d, c i = v₀
    · obtain ⟨i, hi, he⟩ := hit
      rw [Finset.prod_eq_zero hi (show J (c i) = 0 by simp [J, he]), mul_zero]
      have h := Finset.inf'_le (fun l => t (c l)) (Finset.mem_univ i)
      rw [he] at h
      exact sub_nonpos.mpr h
    · have hprod : ∏ i ∈ Finset.univ.erase d, J (c i) = 1 :=
        Finset.prod_eq_one fun i hi => if_neg (fun he => hit ⟨i, hi, he⟩)
      rw [hprod, mul_one]
      exact sub_le_sub_right (Finset.inf'_le _ (Finset.mem_univ d)) _
  have hprod (c : L → V) :
      W c * (delta (c d) * ∏ i ∈ Finset.univ.erase d, J (c i)) = ∏ i, g i (c i) := by
    simp only [g, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => if i = d then delta (c i) else J (c i)) (Finset.mem_univ d), if_pos rfl]
    exact congrArg (delta (c d) * ·) (Finset.prod_congr rfl (fun i hi =>
      (if_neg (Finset.mem_erase.mp hi).1).symm))
  have hJ : ∑ v, w v * J v = 1 - w v₀ := by
    have hsplit : ∀ v, w v * J v = w v - (if v = v₀ then w v₀ else 0) := by
      intro v; by_cases h : v = v₀ <;> simp [J, h]
    simp_rw [hsplit, Finset.sum_sub_distrib, hw]
    simp
  have htotal : ∑ c : L → V, ∏ i, g i (c i) =
      (∑ v, w v * delta v) * (1-w v₀)^(Fintype.card L - 1) := by
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ (fun i => ∑ v, g i v)
      (Finset.mem_univ d)]
    have hrest : (∏ i ∈ Finset.univ.erase d, ∑ v, g i v) =
        ∏ _i ∈ Finset.univ.erase d, (1 - w v₀) := by
      exact Finset.prod_congr rfl fun i hi => by simpa only [g, if_neg (Finset.mem_erase.mp hi).1]
        using hJ
    rw [hrest]
    simp [g]
  have hm := Finset.sum_le_sum (s := (Finset.univ : Finset (L → V))) fun c _ =>
    mul_le_mul_of_nonneg_left (hmask c) (show 0 ≤ W c from Finset.prod_nonneg fun i _ => hwpos (c i))
  simp_rw [hprod] at hm
  rw [htotal] at hm
  have hnneg : 0 ≤ ∑ c : L → V, W c * (M c - t v₀) := Finset.sum_nonneg fun c _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hwpos (c i))
      (sub_nonneg.mpr (Finset.le_inf' hn _ fun i _ => hmin (c i)))
  have hadd : (∑ c : L → V, W c * (t (c d) - M c)) + (∑ c : L → V, W c * (M c - t v₀)) =
      ∑ v, w v * delta v := by
    rw [← Finset.sum_add_distrib, ← sum_prod_tuple_mul_coord w hw delta d]
    exact Finset.sum_congr rfl fun c _ => by dsimp [W, delta]; ring
  change (1-(1-w v₀)^(Fintype.card L-1)) * (∑ v, w v * delta v) ≤ _ ∧
    (∑ c : L → V, W c * (t (c d) - M c)) ≤ _
  constructor <;> linarith only [hm, hnneg, hadd]

/-- The loss from taking a tuple minimum instead of the entire fiber minimum
decays exponentially in the number of other labels. Both endpoints use
only individual places. -/
theorem tuplePoleExcess_mean_min_bounds (i : Fin (nC D)) (p : Nat.Primes)
    (v₀ : Fiber D.Fmod (.finite p)) (hmin : ∀ v, labelTateOrder D i p v₀ ≤ labelTateOrder D i p v) :
    let w := weight D.Fmod (.finite p)
    let spread := (∑ v, w v * (labelTateOrder D i p v - labelTateOrder D i p v₀)) * Real.log p
    let pole := ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
      tupleWeight (.finite p) c * tuplePoleExcess D i p c
    (1 - (1-w v₀)^(i.val+1)) * spread ≤ pole ∧ pole ≤ spread := by
  have h := expected_excess_bounds (InitialThetaData.distinguished (nC D) i)
    (weight D.Fmod (.finite p)) (labelTateOrder D i p) (weight_sum_one _ _)
    (fun v => (weight_pos _ _ v).le) v₀ hmin
  dsimp only at h ⊢
  rw [LocalTheory.card_labelType, show i.val + 2 - 1 = i.val+1 by omega] at h
  have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg _
  constructor
  · simpa only [tuplePoleExcess, tupleWeight, ← mul_assoc, ← Finset.sum_mul]
      using mul_le_mul_of_nonneg_right h.1 hp
  · simpa only [tuplePoleExcess, tupleWeight, ← mul_assoc, ← Finset.sum_mul]
      using mul_le_mul_of_nonneg_right h.2 hp

private abbrev tupleAverage
    (F : (i : Fin (nC D)) → (p : Nat.Primes) →
      (InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) → ℝ) :=
  (∑ i : Fin (nC D), ∑ p ∈ D.badChars.subtype Nat.Prime,
    ∑ c, tupleWeight (.finite p) c * F i p c) / nC D

private theorem tupleAverage_mono {F G} (h : ∀ i p c, F i p c ≤ G i p c) :
    tupleAverage D F ≤ tupleAverage D G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h i p c)
      (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)) (Nat.cast_nonneg _)

private theorem tupleAverage_add (F G) :
    tupleAverage D (fun i p c => F i p c + G i p c) = tupleAverage D F + tupleAverage D G := by
  simp only [tupleAverage, mul_add, Finset.sum_add_distrib, add_div]

private theorem tupleAverage_gap (k : ℝ) :
    tupleAverage D (fun i p _ => k * gapHullAt D i (.finite p)) = k * gap D := by
  have hsum (i : Fin (nC D)) (p : Nat.Primes) :
      (∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
        tupleWeight (.finite p) c) = 1 := sum_prod_tuple_eq_one _ (weight_sum_one _ _)
  unfold tupleAverage
  simp_rw [← Finset.sum_mul, hsum, one_mul, gapHullAt_eq_placeSum, ← Finset.mul_sum]
  rw [gap_eq_processionOrbitGain]
  exact mul_div_assoc _ _ _

private theorem tupleAverage_ind2 : tupleAverage D (ind2Term D) = gap D := by
  rw [← one_mul (gap D), ← tupleAverage_gap D]
  unfold tupleAverage
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by
    simp only [one_mul, ← Finset.sum_mul]
    change gapHullAt D i (.finite p) = _ * gapHullAt D i (.finite p)
    rw [show (∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
      tupleWeight (.finite p) c) = 1 from sum_prod_tuple_eq_one _ (weight_sum_one _ _), one_mul]

/-- The all-label gain differs from the dispersion of ordinary Tate orders
by an error between minus the designated (Ind2) gain and (d-1) times that
gain, where d is the degree of the field of moduli. -/
theorem processionLabelExcess_pole_bounds :
    processionPoleExcess D - gap D ≤ processionLabelExcess D ∧
    processionLabelExcess D ≤ processionPoleExcess D + (Module.finrank ℚ D.Fmod - 1) * gap D := by
  have hlo := tupleAverage_mono D (fun i p c => (labelTupleExcess_pole_bounds D i p c).1)
  have hhi := tupleAverage_mono D (fun i p c => (labelTupleExcess_pole_bounds D i p c).2)
  rw [tupleAverage_add, tupleAverage_ind2] at hlo
  rw [tupleAverage_add, tupleAverage_add, tupleAverage_ind2, tupleAverage_gap] at hhi
  change processionPoleExcess D ≤ processionLabelExcess D + gap D at hlo
  change processionLabelExcess D + gap D ≤ processionPoleExcess D + _ at hhi
  constructor <;> linarith only [hlo, hhi]

private theorem fiber_nonempty (p : Nat.Primes) :
    (Finset.univ : Finset (Fiber D.Fmod (.finite p))).Nonempty :=
  Finset.nonempty_of_sum_ne_zero (f := weight D.Fmod (.finite p)) (by rw [weight_sum_one]; exact one_ne_zero)

/-- Weighted difference between the ordinary q-degree and its smallest
value above the same rational prime. -/
def fiberPoleSpread (p : Nat.Primes) : ℝ :=
  let q (v : Fiber D.Fmod (.finite p)) := D.qDeg (fiberPlace D.Fmod v)
  (∑ v, weight D.Fmod (.finite p) v * (q v - Finset.univ.inf' (fiber_nonempty D p) q)) * Real.log p

def totalPoleSpread : ℝ := ∑ p ∈ D.badChars.subtype Nat.Prime, fiberPoleSpread D p

/-- The spread subtracts the smallest q-degree in each fiber from its
contribution to the q-pilot. -/
theorem fiberPoleSpread_eq_logQAt_sub_min (p : Nat.Primes) :
    fiberPoleSpread D p = (concreteVariantData D).logQAt p -
      Finset.univ.inf' (fiber_nonempty D p) (fun v => D.qDeg (fiberPlace D.Fmod v)) * Real.log p := by
  rw [D.logQAt_eq_sum_qDeg]
  unfold fiberPoleSpread
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weight_sum_one, one_mul, sub_mul]

/-- If every bad residue characteristic also has a non-bad place above it,
the weighted spread equals the entire unscaled q-pilot height. -/
theorem totalPoleSpread_eq_logQ_of_good_places
    (h : ∀ p ∈ D.badChars.subtype Nat.Prime, ∃ v : Fiber D.Fmod (.finite p),
      fiberPlace D.Fmod v ∉ D.VBad) : totalPoleSpread D = D.qPilot.logQ := by
  let X := concreteVariantData D
  have hmin (p) (hp : p ∈ D.badChars.subtype Nat.Prime) :
      Finset.univ.inf' (fiber_nonempty D p) (fun v => D.qDeg (fiberPlace D.Fmod v)) = 0 := by
    obtain ⟨v, hv⟩ := h p hp
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ v)).trans (by simp [InitialThetaData.qDeg, hv])
    · apply Finset.le_inf'
      intro u _
      have hu := D.ordp_qroot_nonneg (D.V.sectFin (fiberPlace D.Fmod u))
      rw [D.ordp_qroot_sect] at hu
      have hden : 0 < 2 * (D.ℓ : ℝ) := by have := D.prime.ℓ_prime.pos; positivity
      simpa using (le_div_iff₀ hden).mp hu
  calc
    totalPoleSpread D = ∑ p ∈ D.badChars.subtype Nat.Prime, X.logQAt p :=
      Finset.sum_congr rfl fun p hp => by rw [fiberPoleSpread_eq_logQAt_sub_min, hmin p hp]; simp [X]
    _ = ∑ p ∈ D.badChars, X.logQAt p := Finset.sum_subtype_of_mem _ D.badChars_prime
    _ = D.qPilot.logQ := X.sum_logQAt (fun w hw => Finset.mem_image_of_mem _ hw)

private def capsuleScale (i : Fin (nC D)) : ℝ := ((i.val+1:ℕ):ℝ)^2 / (2*D.ℓ)

private theorem capsuleScale_nonneg (i : Fin (nC D)) : 0 ≤ capsuleScale D i := by
  unfold capsuleScale
  positivity

private theorem labelTateOrder_eq_scaled_degree (i : Fin (nC D)) (p : Nat.Primes)
    (v : Fiber D.Fmod (.finite p)) :
    labelTateOrder D i p v = capsuleScale D i * D.qDeg (fiberPlace D.Fmod v) := by
  change ordp _ _ (_ ^ _) = _
  rw [ordp_pow']
  change _ * ordp D.Kt (D.V.sectFin (fiberPlace D.Fmod v)) (D.qroot (D.V.sectFin (fiberPlace D.Fmod v))) = _
  rw [D.ordp_qroot_sect]
  unfold capsuleScale
  push_cast
  ring

private theorem capsule_pole_spread_bounds (i : Fin (nC D)) (p : Nat.Primes) :
    let A := ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
      tupleWeight (.finite p) c * tuplePoleExcess D i p c
    let S := capsuleScale D i * fiberPoleSpread D p
    A ≤ S ∧ S ≤ Module.finrank ℚ D.Fmod * A := by
  let q (v : Fiber D.Fmod (.finite p)) := D.qDeg (fiberPlace D.Fmod v)
  let w := weight D.Fmod (.finite p)
  obtain ⟨v₀, _, hmin⟩ := Finset.univ.exists_mem_eq_inf' (fiber_nonempty D p) q
  have hlow (v) : q v₀ ≤ q v := hmin ▸ Finset.inf'_le q (Finset.mem_univ v)
  have hcompare := tuplePoleExcess_mean_min_bounds D i p v₀ (fun v => by
    rw [labelTateOrder_eq_scaled_degree, labelTateOrder_eq_scaled_degree]
    exact mul_le_mul_of_nonneg_left (hlow v) (capsuleScale_nonneg D i))
  let A := ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
    tupleWeight (.finite p) c * tuplePoleExcess D i p c
  let S := capsuleScale D i * fiberPoleSpread D p
  have hscale : (∑ v, w v * (labelTateOrder D i p v - labelTateOrder D i p v₀)) * Real.log p = S := by
    unfold S fiberPoleSpread
    change _ = _ * ((∑ v, w v * (q v - Finset.univ.inf' (fiber_nonempty D p) q)) * Real.log p)
    rw [hmin, ← mul_assoc, Finset.mul_sum]
    apply congrArg (· * Real.log p)
    exact Finset.sum_congr rfl fun v _ => by simp only [labelTateOrder_eq_scaled_degree, q]; ring
  dsimp only at hcompare
  change (1-(1-w v₀)^(i.val+1)) * _ ≤ A ∧ A ≤ _ at hcompare
  rw [hscale] at hcompare
  have hS : 0 ≤ S := by
    rw [← hscale]
    apply mul_nonneg _ (Real.log_natCast_nonneg _)
    exact Finset.sum_nonneg fun v _ => mul_nonneg (weight_pos _ _ _).le
      (sub_nonneg.mpr (by simp only [labelTateOrder_eq_scaled_degree];
                          exact mul_le_mul_of_nonneg_left (hlow v) (capsuleScale_nonneg D i)))
  have hone : w v₀ ≤ 1 := (weight_sum_one D.Fmod (.finite p)) ▸
    Finset.single_le_sum (f := w) (fun v _ => (weight_pos _ _ _).le) (Finset.mem_univ v₀)
  have hpow := pow_le_of_le_one (sub_nonneg.mpr hone)
    (show 1-w v₀ ≤ 1 by linarith [(weight_pos D.Fmod (.finite p) v₀).le] : 1-w v₀ ≤ 1)
    (Nat.succ_ne_zero i.val)
  change (1-w v₀)^(i.val+1) ≤ 1-w v₀ at hpow
  have hwS : w v₀ * S ≤ A :=
    (mul_le_mul_of_nonneg_right (by linarith only [hpow] : w v₀ ≤ 1-(1-w v₀)^(i.val+1)) hS).trans hcompare.1
  have hdeg := one_le_degree_mul_weight D p v₀
  refine ⟨hcompare.2, ?_⟩
  calc S = 1*S := (one_mul _).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right hdeg hS
       _ = _ := mul_assoc _ _ _
       _ ≤ _ := mul_le_mul_of_nonneg_left hwS (finrank_pos D.Fmod).le

/-- A test using only q-degrees at individual places. After removing the
factor (ℓ+1)/24, the procession term is between the total weighted spread
divided by the degree of the field of moduli and the entire spread. -/
theorem processionPoleExcess_spread_bounds :
    processionPoleExcess D ≤ ((D.ℓ:ℝ)+1)/24 * totalPoleSpread D ∧
    ((D.ℓ:ℝ)+1)/24 * totalPoleSpread D ≤ Module.finrank ℚ D.Fmod * processionPoleExcess D := by
  have avg_mono {F G : Fin (nC D) → Nat.Primes → ℝ} (h : ∀ i p, F i p ≤ G i p) :
      (∑ i, ∑ p ∈ D.badChars.subtype Nat.Prime, F i p) / nC D ≤
      (∑ i, ∑ p ∈ D.badChars.subtype Nat.Prime, G i p) / nC D :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => h i p)
      (Nat.cast_nonneg _)
  have hweight : (∑ i, capsuleScale D i) / nC D = ((D.ℓ:ℝ)+1)/24 := by
    have hell : 2 * (nC D : ℝ) + 1 = D.ℓ := by
      exact_mod_cast Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
    have hpos : (0:ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
    unfold capsuleScale
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun j => ((j+1:ℕ):ℝ)^2)]
    push_cast
    rw [div_right_comm]
    change sFactor (nC D) / _ = _
    rw [sFactor_eq (nC_pos D)]
    field_simp
    rw [← hell]
    ring
  have hscale : (∑ i, ∑ p ∈ D.badChars.subtype Nat.Prime, capsuleScale D i * fiberPoleSpread D p) /
      nC D = ((D.ℓ:ℝ)+1)/24 * totalPoleSpread D := by
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← hweight, totalPoleSpread]
    ring
  have hlo := avg_mono (fun i p => (capsule_pole_spread_bounds D i p).1)
  have hhi := avg_mono (fun i p => (capsule_pole_spread_bounds D i p).2)
  rw [hscale] at hlo hhi
  simp_rw [← Finset.mul_sum] at hhi
  rw [mul_div_assoc] at hhi
  exact ⟨hlo, hhi⟩

/-- Sufficient finite test for recovery in the all-label hull. At each bad
prime a place of q-degree zero has mass at least 1-r. The sum counts the
maximum residual Tate cost from tuples missing that place. -/
theorem literalComparison_of_mixed_fiber_sum {r : ℝ}
    (hmix : ∀ p ∈ D.badChars.subtype Nat.Prime, ∃ v : Fiber D.Fmod (.finite p),
      fiberPlace D.Fmod v ∉ D.VBad ∧ 1 - weight D.Fmod (.finite p) v ≤ r)
    (hsum : ∑ j ∈ Finset.range (nC D), ((j:ℝ)+1)^2 * r^(j+1) ≤ (nC D : ℝ)) :
    Corollary312Variant (concreteVariantDataLit D) := by
  let N := nC D
  let a := D.qPilot.absLogQ
  have hN : 0 < (N:ℝ) := by exact_mod_cast nC_pos D
  have ha : 0 ≤ a := (absLogQ_pos D).le
  have hscale (i : Fin N) (p : Nat.Primes) (hp : p ∈ D.badChars.subtype Nat.Prime) :
      (1-r^(i.val+1)) * (capsuleScale D i * (concreteVariantData D).logQAt p) ≤
      ∑ c : InitialThetaData.Lab N i → Fiber D.Fmod (.finite p),
        tupleWeight (.finite p) c * tuplePoleExcess D i p c := by
    obtain ⟨v, hv, hweight⟩ := hmix p hp
    have hz : labelTateOrder D i p v = 0 := by
      simp [labelTateOrder_eq_scaled_degree, InitialThetaData.qDeg, hv]
    have hn (u : Fiber D.Fmod (.finite p)) : 0 ≤ labelTateOrder D i p u := by
      change 0 ≤ ordp _ _ (_ ^ _)
      rw [ordp_pow']
      exact mul_nonneg (Nat.cast_nonneg _) (D.ordp_qroot_nonneg _)
    have h := (tuplePoleExcess_mean_min_bounds D i p v (fun u => hz ▸ hn u)).1
    simp_rw [hz, sub_zero] at h
    have hdr : (∑ u, weight D.Fmod (.finite p) u * labelTateOrder D i p u) * Real.log p =
        capsuleScale D i * (concreteVariantData D).logQAt p := by
      rw [D.logQAt_eq_sum_qDeg, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by rw [labelTateOrder_eq_scaled_degree]; ring
    rw [← hdr]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Finset.sum_nonneg fun u _ =>
      mul_nonneg (weight_pos _ _ u).le (hn u)) (Real.log_natCast_nonneg _))
    have hw : weight D.Fmod (.finite p) v ≤ 1 := (weight_sum_one D.Fmod (.finite p)) ▸
      Finset.single_le_sum (f := weight D.Fmod (.finite p)) (fun u _ => (weight_pos _ _ u).le)
        (Finset.mem_univ v)
    exact sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hw) hweight _) _
  have hQ : ∑ p ∈ D.badChars.subtype Nat.Prime, (concreteVariantData D).logQAt p = D.qPilot.logQ :=
    (Finset.sum_subtype_of_mem _ D.badChars_prime).trans
      ((concreteVariantData D).sum_logQAt (fun w hw => Finset.mem_image_of_mem _ hw))
  have hloc (i : Fin N) : (1-r^(i.val+1)) * capsuleScale D i * D.qPilot.logQ ≤
      ∑ p ∈ D.badChars.subtype Nat.Prime,
        ∑ c : InitialThetaData.Lab N i → Fiber D.Fmod (.finite p),
          tupleWeight (.finite p) c * tuplePoleExcess D i p c := by
    rw [← hQ, Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => by simpa only [mul_assoc] using hscale i p hp
  have havg := div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ) fun i _ => hloc i) hN.le
  change _ ≤ processionPoleExcess D at havg
  have hc (i : Fin N) : (1-r^(i.val+1)) * capsuleScale D i * D.qPilot.logQ =
      (((i.val:ℝ)+1)^2 - ((i.val:ℝ)+1)^2 * r^(i.val+1)) * a := by
    unfold capsuleScale a QPilotData.absLogQ
    push_cast
    ring
  simp_rw [hc, ← Finset.sum_mul, Finset.sum_sub_distrib] at havg
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j:ℝ)+1)^2),
      Fin.sum_univ_eq_sum_range (fun j => ((j:ℝ)+1)^2 * r^(j+1))] at havg
  have hbudget : (sFactor N - 1) * a ≤ processionPoleExcess D := by
    apply le_trans _ havg
    unfold sFactor
    apply (le_div_iff₀ hN).2
    calc
      _ = ((∑ j ∈ Finset.range N, ((j:ℝ)+1)^2) - N) * a := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hsum _) ha
  apply (literalComparison_iff_pilotDeficit_le_labelExcess D).2
  have hid : (sFactor N - 1) * a - logVol D (hullOf D (vcI D)) =
      pilotDeficit D + gap D := by
    change (sFactor (nC D) - 1) * D.qPilot.absLogQ - _ = _
    rw [gaussianCost_eq, hullVolume_eq_primeShellMass, gap_eq_processionOrbitGain, pilotDeficit]
    ring
  linarith only [hbudget, hid, (processionLabelExcess_pole_bounds D).1, StepXIAudit.hullVolume_pos D]

private theorem sum_sq_geometric_le {d : ℝ} (hd : 1 ≤ d) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j:ℝ)+1)^2 * (1-1/d)^(j+1) ≤ d*(d-1)*(2*d-1) := by
  let r := 1-1/d
  let F (k : ℝ) := d*k^2 + 2*d*(d-1)*k + d*(d-1)*(2*d-1)
  have hdpos : 0 < d := by linarith
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hdpos).mpr hd)
  have hterm (k : ℝ) : F k - r * F (k+1) = k^2 := by
    unfold F r
    field_simp
    ring
  let tail (k : ℕ) := r^(k+1) * F ((k:ℝ)+1)
  have hid (M : ℕ) : (∑ j ∈ Finset.range M, ((j:ℝ)+1)^2 * r^(j+1)) +
      tail M = tail 0 := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      unfold tail
      rw [pow_succ r (k+1), Nat.cast_succ]
      linarith only [congrArg (· * r^(k+1)) (hterm (k+1))]
  have hF : 0 ≤ F (N+1) := by
    have : 0 ≤ d - 1 := by linarith
    have : 0 ≤ 2*d - 1 := by linarith
    unfold F
    positivity
  have hz := hterm 0
  have h0 : F 0 = d*(d-1)*(2*d-1) := by simp [F]
  change ∑ j ∈ Finset.range N, ((j:ℝ)+1)^2 * r^(j+1) ≤ _
  rw [h0] at hz
  norm_num at hz
  have hsum := hid N
  unfold tail at hsum
  rw [show (((0:ℕ):ℝ)+1) = (1:ℝ) by norm_num, show (0:ℕ)+1 = 1 by rfl, pow_one] at hsum
  linarith only [hsum, mul_nonneg (pow_nonneg hr (N+1)) hF, hz]

/-- On genuine data with a good place above every bad characteristic,
the all-label inequality holds whenever the number of capsules exceeds the
explicit quadratic-geometric series bound for the field-of-moduli degree. -/
theorem literalComparison_of_mixed_fibers
    (hmix : ∀ p ∈ D.badChars.subtype Nat.Prime, ∃ v : Fiber D.Fmod (.finite p),
      fiberPlace D.Fmod v ∉ D.VBad)
    (hN : let d : ℝ := Module.finrank ℚ D.Fmod; d*(d-1)*(2*d-1) ≤ nC D) :
    Corollary312Variant (concreteVariantDataLit D) := by
  let d : ℝ := Module.finrank ℚ D.Fmod
  have hd : 1 ≤ d := by
    change (1:ℝ) ≤ (Module.finrank ℚ D.Fmod : ℝ)
    exact_mod_cast Nat.one_le_of_lt (Module.finrank_pos (R := ℚ) (M := D.Fmod))
  have hp : 0 < d := by linarith
  apply literalComparison_of_mixed_fiber_sum D (r := 1-1/d)
  · intro p hp'
    obtain ⟨v, hv⟩ := hmix p hp'
    refine ⟨v, hv, sub_le_sub_left ((div_le_iff₀ hp).mpr ?_) _⟩
    rw [mul_comm]
    exact one_le_degree_mul_weight D p v
  · exact (sum_sq_geometric_le hd _).trans hN

/-- In degree two each mixed fiber gives mass one half to the non-bad
place. The finite test then holds for every capsule count. -/
theorem literalComparison_of_quadratic_mixed_fibers
    (hd : Module.finrank ℚ D.Fmod = 2)
    (hmix : ∀ p ∈ D.badChars.subtype Nat.Prime, ∃ v : Fiber D.Fmod (.finite p),
      fiberPlace D.Fmod v ∉ D.VBad) : Corollary312Variant (concreteVariantDataLit D) := by
  apply literalComparison_of_mixed_fiber_sum D (r := 1/2)
  · intro p hp
    obtain ⟨v, hv⟩ := hmix p hp
    have hw := one_le_degree_mul_weight D p v
    rw [hd] at hw
    exact ⟨v, hv, by norm_num at hw ⊢; linarith⟩
  · let N := nC D
    change ∑ j ∈ Finset.range N, ((j:ℝ)+1)^2*(1/2:ℝ)^(j+1) ≤ (N:ℝ)
    by_cases hN : 6 ≤ N
    · have h := sum_sq_geometric_le (d := 2) (by norm_num) N
      norm_num at h
      exact h.trans (by exact_mod_cast hN)
    · have hlt : N ≤ 5 := by omega
      interval_cases N <;> norm_num [Finset.sum_range_succ]

/-- Uniformly over every prime in the selection window, the all-label gain
is given by the Tate-order term up to an error sublinear in h(ℓ+9). -/
theorem labelPole_error_sublinear_selected (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let T := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      |processionLabelExcess T - processionPoleExcess T| ≤ t * tripodProviders.h x * ((ℓ : ℝ) + 9) := by
  let k := (d:ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨H, hH⟩ := processionOrbitGain_sublinear_selected d (div_pos ht hk)
  refine ⟨H, fun x hx hhigh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let T := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  have hg := hH x hx hhigh ℓ s h7 hsl hP2 hP5 hcore
  change processionOrbitGain T ≤ _ at hg
  rw [← gap_eq_processionOrbitGain] at hg
  have hnon := gap_nonneg T
  have hd : Module.finrank ℚ T.Fmod ≤ deg x.1 := dmod_le x
    (tripodProviders.torsionFinite3 x.1) (tripodProviders.torsionFinite5 x.1)
  have hdk : (Module.finrank ℚ T.Fmod : ℝ) - 1 ≤ k := by
    have hle : (Module.finrank ℚ T.Fmod : ℝ) ≤ d := by exact_mod_cast hd.trans hx
    dsimp [k]; linarith
  obtain ⟨hlo, hhi⟩ := processionLabelExcess_pole_bounds T
  have hl : gap T ≤ k * gap T := le_mul_of_one_le_left hnon (by dsimp [k]; simp)
  have hu := mul_le_mul_of_nonneg_right hdk hnon
  have hfinal : k * gap T ≤ t * tripodProviders.h x * ((ℓ:ℝ)+9) := by
    calc _ ≤ k * (t/k * tripodProviders.h x * ((ℓ:ℝ)+9)) := mul_le_mul_of_nonneg_left hg hk.le
         _ = _ := by field_simp
  exact (abs_le.mpr ⟨by linarith only [hlo, hl], by linarith only [hhi, hu]⟩).trans hfinal

/-- If the printed all-label bound is supplied, small Tate-order dispersion
at one selected prime for points still requiring a designated bound suffices for abc. -/
theorem abc_of_literal_of_sublinear_pole_excess (hlit : Cor312LiteralHolds)
    (hpoles : ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        SelectedLegendreComparison (fun X => Corollary312Variant X ∨ processionPoleExcess X.data ≤
          t * tripodProviders.h x * ((X.ℓ:ℝ)+9)) d x) : ABC := by
  apply abc_of_sublinear_selectedPilotDeficit
  intro K d t ht
  obtain ⟨H, hH⟩ := hpoles K d (t/2) (half_pos ht)
  obtain ⟨J, hJ⟩ := labelPole_error_sublinear_selected d (half_pos ht)
  refine ⟨max H J, fun x hx hh => ?_⟩
  obtain ⟨ℓ, s, hs⟩ := hH x hx ((le_max_left _ _).trans_lt hh)
  refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
  let T := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  rcases hs h7 hsl hP2 hP5 hcore with hgood | hpol
  · change pilotDeficit T ≤ _
    rw [pilotDeficit_eq]
    exact (sub_nonpos.mpr (show T.qPilot.lhs ≤ T.rhsData.rhs from hgood)).trans
      (mul_nonneg (mul_nonneg ht.le (tripodProviders.localData x).height_nonneg) (by positivity))
  change processionPoleExcess T ≤ t/2 * tripodProviders.h x * ((ℓ:ℝ)+9) at hpol
  have herr := hJ x hx.2 ((le_max_right _ _).trans_lt hh) ℓ s h7 hsl hP2 hP5 hcore
  change |processionLabelExcess T - processionPoleExcess T| ≤ _ at herr
  have hbound := (literalComparison_iff_pilotDeficit_le_labelExcess T).mp (hlit T)
  change pilotDeficit T ≤ t * tripodProviders.h x * ((ℓ:ℝ)+9)
  linarith only [hpol, (abs_le.mp herr).2, hbound]

/-- The additional estimate needed by this route is a height bound on the
spread of ordinary q-degrees on points still requiring a designated bound.
The spread itself is computed solely from the single-place q-degrees and weights. -/
theorem abc_of_literal_of_sublinear_qDegree_spread (hlit : Cor312LiteralHolds)
    (hspread : ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        SelectedLegendreComparison (fun X => Corollary312Variant X ∨ totalPoleSpread X.data ≤
          t * tripodProviders.h x) d x) : ABC := by
  apply abc_of_literal_of_sublinear_pole_excess hlit
  intro K d t ht
  obtain ⟨H, hH⟩ := hspread K d t ht
  refine ⟨H, fun x hx hh => ?_⟩
  obtain ⟨ℓ, s, hs⟩ := hH x hx hh
  refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
  let T := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  rcases hs h7 hsl hP2 hP5 hcore with hgood | hs'
  · exact Or.inl hgood
  right
  change totalPoleSpread T ≤ t * tripodProviders.h x at hs'
  have hp := (processionPoleExcess_spread_bounds T).1
  change processionPoleExcess T ≤ ((ℓ:ℝ)+1)/24 * totalPoleSpread T at hp
  change processionPoleExcess T ≤ t * tripodProviders.h x * ((ℓ:ℝ)+9)
  have hht := mul_nonneg ht.le ((tripodProviders.localData x).height_nonneg)
  calc _ ≤ _ := hp
       _ ≤ ((ℓ:ℝ)+1)/24 * (t * tripodProviders.h x) := mul_le_mul_of_nonneg_left hs' (by positivity)
       _ ≤ _ := by
         rw [mul_comm]
         apply mul_le_mul_of_nonneg_left _ hht
         linarith [Nat.cast_nonneg (α := ℝ) ℓ]

end
end MochizukiABC
