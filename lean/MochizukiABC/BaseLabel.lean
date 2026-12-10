import MochizukiABC.LabelVolume

/-! # Finite packet degrees with the base place retained

In IUT III, Remark 3.9.5(vii), (Ob2), a label supplies the base ring.
For the finite product weights of the concrete model we keep its place fixed
and average over the remaining slots. This distinguishes the label carrying
the arithmetic line from the label used as the base.
-/

namespace MochizukiABC

open Iut Iut.LocalTheory Iut.Wall NumberField
open scoped Classical Pointwise

noncomputable section

variable {L V : Type*} [Fintype L] [DecidableEq L] [Fintype V]

/-- Product-weight mean with the base slot fixed to a specified place. -/
def baseMean (w : V → ℝ) (α : L) (v : V) (F : (L → V) → ℝ) : ℝ :=
  ∑ c : L → V, (∏ j, w (c j)) * F (Function.update c α v)

theorem baseMean_coord (w : V → ℝ) (hw : ∑ v, w v = 1) (α l : L) (v : V) (f : V → ℝ) :
    baseMean w α v (fun c => f (c l)) = if l = α then f v else ∑ t, w t * f t := by
  by_cases h : l = α
  · subst l
    simp only [baseMean, Function.update_self, if_true, ← Finset.sum_mul,
      sum_prod_tuple_eq_one w hw, one_mul]
  · simpa only [baseMean, Function.update_of_ne h, if_neg h] using
      sum_prod_tuple_mul_coord w hw f l

/-- For a sum of coordinate contributions, the base term is evaluated
locally and every other term contributes its one-place mean. -/
theorem baseMean_sum_coord (w : V → ℝ) (hw : ∑ v, w v = 1) (α : L) (v : V) (f : L → V → ℝ) :
    baseMean w α v (fun c => ∑ j, f j (c j)) =
      ∑ j, if j = α then f j v else ∑ t, w t * f j t := by
  simp only [baseMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => baseMean_coord w hw α j v (f j)

/-- Averaging the fixed-base profiles over the place at the base recovers the
original joint average for every function of a tensor tuple. -/
theorem sum_baseMean (w : V → ℝ) (hw : ∑ v, w v = 1) (α : L) (F : (L → V) → ℝ) :
    (∑ v, w v * baseMean w α v F) = ∑ c : L → V, (∏ j, w (c j)) * F c := by
  let swap (z : V × (L → V)) : V × (L → V) := (z.2 α, Function.update z.2 α z.1)
  have hswap : Function.Involutive swap := by
    rintro ⟨v,c⟩
    simp [swap, Function.update_idem]
  let e := hswap.toPerm
  let W (c : L → V) := ∏ j, w (c j)
  have hweight (v : V) (c : L → V) : w v * W c = w (c α) * W (Function.update c α v) := by
    unfold W
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α),
      ← Finset.mul_prod_erase _ (fun j => w (Function.update c α v j)) (Finset.mem_univ α),
      Function.update_self]
    rw [Finset.prod_congr rfl (show ∀ j ∈ Finset.univ.erase α,
      w (Function.update c α v j) = w (c j) from fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
    ring
  calc
    _ = ∑ z : V × (L → V), (w z.1 * W z.2) * F (Function.update z.2 α z.1) := by
      rw [Fintype.sum_prod_type]
      simp only [baseMean, Finset.mul_sum, W, mul_assoc]
    _ = ∑ z : V × (L → V), (w z.1 * W z.2) * F z.2 := by
      apply Fintype.sum_equiv e
      rintro ⟨v,c⟩
      exact congrArg (· * F (Function.update c α v)) (hweight v c)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hw, one_mul, W]

variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
local notation "L" => InitialThetaData.Lab (nC D) i
local notation "V" => Fiber D.Fmod (RationalPlace.finite p)
local notation "ω" => weight D.Fmod (RationalPlace.finite p)

/-- Degree of the localized q-root in one copy of its local field. -/
def baseQDegree (v : V) : ℝ :=
  let w := sectPlace D.placeSect v
  (-(ordp D.Kt w (D.qroot w))) * Real.log p

/-- A q-line tensored in at the base retains its local coefficient.
In any other slot it contributes its rational-prime mean. -/
theorem baseMean_qLine (α : L) (v : V) (lab : ∀ i, InitialThetaData.Lab (nC D) i) :
    baseMean ω α v (fun c => LocalTheory.componentVol D.Kt (.finite p) (tuple D.placeSect _ c)
      (powElt D (fun _ => 1) lab i p c • LocalTheory.integral D.Kt (.finite p) (tuple D.placeSect _ c))) =
    if lab i = α then baseQDegree D p v else ∑ t, ω t * baseQDegree D p t := by
  refine Eq.trans (congrArg (baseMean ω α v) (funext fun c => ?_))
    (baseMean_coord ω (weight_sum_one _ _) α (lab i) v (baseQDegree D p))
  simpa only [baseQDegree, Nat.cast_one, one_mul] using
    componentVol_powElt D (fun _ => 1) lab i p c

/-- Fixed-base degree of the designated theta hull for a single capsule.
The common shell is sampled locally once and averaged once for every other
factor. The theta shift is local exactly when the base carries the theta value. -/
theorem baseMean_thetaHull (α l : L) (v : V) :
    let shell (t : V) := LocalConstruct.logShellRadius (sectPlace D.placeSect t) p
    let shift := labelOrbitShift D i p
    baseMean ω α v (fun c => labelHullVolume D i (.finite p) c {l}) =
      ((∑ j : L, if j = α then shell v else ∑ t, ω t * shell t) +
        (if l = α then shift v else ∑ t, ω t * shift t)) * Real.log p := by
  dsimp only
  let shell (t : V) := LocalConstruct.logShellRadius (sectPlace D.placeSect t) p
  have hv (c : L → V) : labelHullVolume D i (.finite p) c {l} =
      ((∑ j, shell (c j)) + labelOrbitShift D i p (c l)) * Real.log p := by
    rw [singleton_labelHullVolume]
    simp only [tuple_finite D.placeSect c, LocalConstruct.finPart_finite, shell]
    rfl
  simp_rw [hv]
  unfold baseMean
  simp only [← mul_assoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  exact congrArg₂ (· + ·)
    (baseMean_sum_coord ω (weight_sum_one _ _) α v (fun _ => shell))
    (baseMean_coord ω (weight_sum_one _ _) α l v _)

end
end MochizukiABC
