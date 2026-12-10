import MochizukiABC.LabelVolume

/-! # Computing the all-label hull from the individual places

In one capsule the tuple weights are products. The maximum of the orbit
shifts on a tuple is at most t exactly when every entry has shift at most t.
Its distribution therefore uses only sums over the single-place fiber. -/

namespace MochizukiABC

open Iut Iut.LocalTheory Iut.Wall

noncomputable section
open scoped Classical

private theorem tuple_event_mass {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V]
    (w : V → ℝ) (P : V → Prop) :
    (∑ c : L → V, if ∀ l, P (c l) then ∏ l, w (c l) else 0) =
      (∑ v, if P v then w v else 0) ^ Fintype.card L := by
  rw [← sum_prod_tuple (ι := L) (fun v => if P v then w v else 0)]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : ∀ l, P (c l)
  · simp [h]
  · obtain ⟨l,hl⟩ := not_forall.mp h
    rw [if_neg h]
    exact (Finset.prod_eq_zero (Finset.mem_univ l) (if_neg hl)).symm

private theorem weighted_tuple_max {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V]
    (d : L) (w f : V → ℝ) :
    (∑ c : L → V, (∏ l, w (c l)) * Finset.univ.sup' ⟨d, Finset.mem_univ _⟩ (fun l => f (c l))) =
      ∑ t ∈ Finset.univ.image f,
        ((∑ v, if f v ≤ t then w v else 0) ^ Fintype.card L -
         (∑ v, if f v < t then w v else 0) ^ Fintype.card L) * t := by
  let M (c : L → V) := Finset.univ.sup' ⟨d, Finset.mem_univ _⟩ (fun l => f (c l))
  let W (c : L → V) := ∏ l, w (c l)
  have hmem (c) : M c ∈ Finset.univ.image f := by
    obtain ⟨l,_,he⟩ := Finset.univ.exists_mem_eq_sup' ⟨d, Finset.mem_univ _⟩ (fun l => f (c l))
    exact Finset.mem_image.mpr ⟨c l, Finset.mem_univ _, he.symm⟩
  have mass (t : ℝ) :
      (∑ c, if M c = t then W c else 0) =
        (∑ v, if f v ≤ t then w v else 0) ^ Fintype.card L -
        (∑ v, if f v < t then w v else 0) ^ Fintype.card L := by
    rw [← tuple_event_mass (L := L) w (fun v => f v ≤ t),
      ← tuple_event_mass (L := L) w (fun v => f v < t), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hle : M c ≤ t ↔ ∀ l, f (c l) ≤ t := by simp [M, Finset.sup'_le_iff]
    have hlt : M c < t ↔ ∀ l, f (c l) < t := by simp [M, Finset.sup'_lt_iff]
    simp only [← hle, ← hlt]
    rcases lt_trichotomy (M c) t with h | h | h
    · simp [h.ne, h.le, h]
    · simp [h, W]
    · simp [h.ne', h.not_ge, h.not_gt]
  change (∑ c, W c * M c) = _
  calc
    _ = ∑ c, ∑ t ∈ Finset.univ.image f, (if M c = t then W c else 0) * t := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [ite_mul, hmem c]
    _ = ∑ t ∈ Finset.univ.image f, (∑ c, if M c = t then W c else 0) * t := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun t _ => congrArg (· * t) (mass t)

variable (D : InitialThetaData.{0})

/-- Exact all-label gain at a prime and capsule from the distinct shifts
in that prime fiber. The two powers give the mass of tuples with maximum
at most t and strictly below t, respectively. -/
def labelFiberExcess (i : Fin (nC D)) (p : Nat.Primes) : ℝ :=
  let f := labelOrbitShift D i p
  let w := weight D.Fmod (.finite p)
  let m := i.val + 2
  ((∑ t ∈ Finset.univ.image f,
      ((∑ v, if f v ≤ t then w v else 0) ^ m -
       (∑ v, if f v < t then w v else 0) ^ m) * t) -
    ∑ v, w v * f v) * Real.log p

theorem labelFiberExcess_eq_tuple_sum (i : Fin (nC D)) (p : Nat.Primes) :
    labelFiberExcess D i p =
      ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
        tupleWeight (.finite p) c * labelTupleExcess D i p c := by
  let d := InitialThetaData.distinguished (nC D) i
  let f := labelOrbitShift D i p
  let w := weight D.Fmod (.finite p)
  have hmax := weighted_tuple_max d w f
  rw [LocalTheory.card_labelType] at hmax
  have havg := sum_prod_tuple_mul_coord w (weight_sum_one D.Fmod (.finite p)) f d
  unfold labelFiberExcess
  dsimp only
  rw [← hmax, ← havg, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold labelTupleExcess tupleWeight
  dsimp only [f,w,d]
  ring

/-- The all-label numerical comparison can be tested by a finite sum over
bad primes and individual places without enumerating tensor tuples. -/
theorem literalComparison_iff_pilotDeficit_le_fiberSum :
    Corollary312Variant (concreteVariantDataLit D) ↔
      pilotDeficit D ≤ (∑ i : Fin (nC D), ∑ p ∈ D.badChars.subtype Nat.Prime,
        labelFiberExcess D i p) / nC D := by
  rw [literalComparison_iff_pilotDeficit_le_labelExcess]
  simp only [processionLabelExcess, labelFiberExcess_eq_tuple_sum]

end
end MochizukiABC
