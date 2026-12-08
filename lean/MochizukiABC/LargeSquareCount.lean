import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MochizukiABC

open Finset

/-- Positive integers up to X divisible by the square of an integer greater than Y. -/
noncomputable def largeSquareMultiples (X Y : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 X).filter fun n => ∃ k, Y < k ∧ k ^ 2 ∣ n

@[simp] theorem mem_largeSquareMultiples {X Y n : ℕ} :
    n ∈ largeSquareMultiples X Y ↔ 0 < n ∧ n ≤ X ∧ ∃ k, Y < k ∧ k ^ 2 ∣ n := by
  classical
  simp [largeSquareMultiples, and_assoc]

/-- Partial square-reciprocal tails telescope against 1/k - 1/(k+1). -/
theorem sum_tail_sq_le (Y t : ℕ) (hY : 0 < Y) :
    ∑ j ∈ range t, 1 / ((Y : ℝ) + j + 1)^2 ≤ 1 / (Y : ℝ) - 1 / ((Y : ℝ) + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    have h : 0 < (Y : ℝ) + t := by positivity
    have h' : 0 < (Y : ℝ) + t + 1 := by positivity
    have hstep : 1 / ((Y : ℝ) + t + 1)^2 ≤ 1 / ((Y : ℝ) + t) - 1 / ((Y : ℝ) + t + 1) := by
      field_simp
      nlinarith only [h, h']
    linarith only [ih, hstep]

/-- At most floor(X/Y) of the positive integers up to X have a square divisor
with square root greater than Y. The sum counts every possible square root. -/
theorem card_largeSquareMultiples_le (X Y : ℕ) (hY : 0 < Y) :
    (largeSquareMultiples X Y).card ≤ X / Y := by
  classical
  let M (j : ℕ) := (Ioc 0 X).filter fun n => (Y + j + 1)^2 ∣ n
  have hsub : largeSquareMultiples X Y ⊆ (range X).biUnion M := by
    intro n hn
    obtain ⟨hn,hX,k,hk,hdvd⟩ := mem_largeSquareMultiples.mp hn
    have hk2 := Nat.le_of_dvd hn hdvd
    have hkX : k ≤ X := (Nat.le_self_pow (by decide) k).trans (hk2.trans hX)
    let j := k - (Y+1)
    have hj : j < X := by dsimp [j]; omega
    have he : Y + j + 1 = k := by dsimp [j]; omega
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hX⟩,he ▸ hdvd⟩⟩
  have hcount : (largeSquareMultiples X Y).card ≤ ∑ j ∈ range X, X / (Y+j+1)^2 := by
    apply (card_le_card hsub).trans
    simpa only [M,Nat.Ioc_filter_dvd_card_eq_div] using
      (card_biUnion_le : ((range X).biUnion M).card ≤ ∑ j ∈ range X, (M j).card)
  have hreal : ((largeSquareMultiples X Y).card : ℝ) ≤ (X : ℝ) / Y := by
    calc ((largeSquareMultiples X Y).card : ℝ)
      _ ≤ ∑ j ∈ range X, ((X / (Y+j+1)^2 : ℕ) : ℝ) := by exact_mod_cast hcount
      _ ≤ (X : ℝ) * ∑ j ∈ range X, 1 / ((Y : ℝ) + j + 1)^2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro j _
        rw [mul_one_div]
        have heq : (((Y+j+1)^2 : ℕ) : ℝ) = ((Y:ℝ)+j+1)^2 := by push_cast; ring
        rw [← heq]
        exact Nat.cast_div_le
      _ ≤ (X : ℝ) * (1 / (Y : ℝ) - 1 / ((Y : ℝ) + X)) :=
        mul_le_mul_of_nonneg_left (sum_tail_sq_le Y X hY) (Nat.cast_nonneg X)
      _ ≤ (X : ℝ) / Y := by
        rw [← mul_one_div (X : ℝ)]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Nat.cast_nonneg X)
  apply (Nat.le_div_iff_mul_le hY).mpr
  exact_mod_cast (le_div_iff₀ (by exact_mod_cast hY : (0 : ℝ) < Y)).mp hreal

/-- Positive pairs in the triangle a+b ≤ X with a large square divisor in at
least one of a, b and a+b. -/
noncomputable def largeSquarePairs (X Y : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Ioc 0 X) ×ˢ (Ioc 0 X)).filter fun u => u.1+u.2 ≤ X ∧
    (u.1 ∈ largeSquareMultiples X Y ∨ u.2 ∈ largeSquareMultiples X Y ∨
      u.1+u.2 ∈ largeSquareMultiples X Y)

theorem mem_largeSquarePairs {X Y a b : ℕ} :
    (a,b) ∈ largeSquarePairs X Y ↔ 0 < a ∧ 0 < b ∧ a+b ≤ X ∧
      (a ∈ largeSquareMultiples X Y ∨ b ∈ largeSquareMultiples X Y ∨
        a+b ∈ largeSquareMultiples X Y) := by
  classical
  simp only [largeSquarePairs,mem_filter,mem_product,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,hb,_⟩,hc,hbad⟩
    exact ⟨ha,hb,hc,hbad⟩
  · rintro ⟨ha,hb,hc,hbad⟩
    exact ⟨⟨⟨ha,by omega⟩,hb,by omega⟩,hc,hbad⟩

/-- Each exceptional coordinate leaves at most X possibilities for the second
coordinate. For an exceptional sum, specifying that sum and b recovers a. -/
theorem card_largeSquarePairs_le (X Y : ℕ) (hY : 0 < Y) :
    (largeSquarePairs X Y).card ≤ 3 * X * (X/Y) := by
  classical
  let B := largeSquareMultiples X Y
  let I := Ioc 0 X
  let fromSum (u : ℕ × ℕ) := (u.1-u.2,u.2)
  have hsub : largeSquarePairs X Y ⊆ ((B ×ˢ I) ∪ (I ×ˢ B)) ∪ (B ×ˢ I).image fromSum := by
    rintro ⟨a,b⟩ hx
    obtain ⟨ha,hb,hc,hbad⟩ := mem_largeSquarePairs.mp hx
    have hai : a ∈ I := mem_Ioc.mpr ⟨ha,by omega⟩
    have hbi : b ∈ I := mem_Ioc.mpr ⟨hb,by omega⟩
    rcases hbad with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨h,hbi⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hai,h⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(a+b,b),mem_product.mpr ⟨h,hbi⟩,by simp [fromSum]⟩)
  have hI : I.card = X := by simp [I]
  calc (largeSquarePairs X Y).card
    _ ≤ _ := card_le_card hsub
    _ ≤ ((B ×ˢ I).card + (I ×ˢ B).card) + (B ×ˢ I).card :=
      (card_union_le _ _).trans (add_le_add (card_union_le _ _) card_image_le)
    _ = 3 * X * B.card := by simp only [card_product,hI]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_largeSquareMultiples_le X Y hY)

end MochizukiABC
