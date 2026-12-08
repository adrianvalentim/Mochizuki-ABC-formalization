import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MochizukiABC

open Finset

/-- For the rational point a/(a+b), these conditions bound the two real
endpoint ratios and the powers of two in the three coordinates. -/
def TripleCompactConditions (k a b : ℕ) : Prop :=
  a+b ≤ 2^k*a ∧ a+b ≤ 2^k*b ∧ ¬ 2^k ∣ a ∧ ¬ 2^k ∣ b ∧ ¬ 2^k ∣ (a+b)

/-- Ordered positive pairs in the triangle a+b ≤ X outside the compact conditions. -/
noncomputable def tripleCompactExceptions (X k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Ioc 0 X) ×ˢ (Ioc 0 X)).filter fun u =>
    u.1+u.2 ≤ X ∧ ¬ TripleCompactConditions k u.1 u.2

theorem mem_tripleCompactExceptions {X k a b : ℕ} :
    (a,b) ∈ tripleCompactExceptions X k ↔
      0 < a ∧ 0 < b ∧ a+b ≤ X ∧ ¬ TripleCompactConditions k a b := by
  classical
  simp only [tripleCompactExceptions,mem_filter,mem_product,mem_Ioc]
  constructor
  · rintro ⟨⟨⟨ha,_⟩,hb,_⟩,hc,hbad⟩
    exact ⟨ha,hb,hc,hbad⟩
  · rintro ⟨ha,hb,hc,hbad⟩
    exact ⟨⟨⟨ha,by omega⟩,hb,by omega⟩,hc,hbad⟩

/-- There are at most floor(X/2^k) small coordinates and the same number
of positive coordinates divisible by 2^k. Each such coordinate has at most
X possible partners, including when the divisible coordinate is a+b. -/
theorem card_tripleCompactExceptions_le (X k : ℕ) :
    (tripleCompactExceptions X k).card ≤ 5 * X * (X/2^k) := by
  classical
  let q := 2^k
  have hq : 0 < q := pow_pos (by decide) _
  let I := Ioc 0 X
  let S := Ioc 0 (X/q)
  let M := I.filter (q ∣ ·)
  let B := S ∪ M
  let fromSum (u : ℕ × ℕ) := (u.1-u.2,u.2)
  have hsub : tripleCompactExceptions X k ⊆ ((B ×ˢ I) ∪ (I ×ˢ B)) ∪ (M ×ˢ I).image fromSum := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,hc,hbad⟩ := mem_tripleCompactExceptions.mp hab
    have hai : a ∈ I := mem_Ioc.mpr ⟨ha,by omega⟩
    have hbi : b ∈ I := mem_Ioc.mpr ⟨hb,by omega⟩
    have hleft (h : q*a < a+b) : a ∈ B := by
      apply mem_union_left
      exact mem_Ioc.mpr ⟨ha,(Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)⟩
    have hright (h : q*b < a+b) : b ∈ B := by
      apply mem_union_left
      exact mem_Ioc.mpr ⟨hb,(Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)⟩
    have hor : a ∈ B ∨ b ∈ B ∨ a+b ∈ M := by
      by_contra! h
      apply hbad
      have hna : ¬ q ∣ a := fun hd => h.1 (mem_union_right _ (mem_filter.mpr ⟨hai,hd⟩))
      have hnb : ¬ q ∣ b := fun hd => h.2.1 (mem_union_right _ (mem_filter.mpr ⟨hbi,hd⟩))
      exact ⟨le_of_not_gt (mt hleft h.1), le_of_not_gt (mt hright h.2.1), hna, hnb,
        fun hd => h.2.2 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hc⟩,hd⟩)⟩
    rcases hor with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨h,hbi⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hai,h⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(a+b,b),mem_product.mpr ⟨h,hbi⟩,by simp [fromSum]⟩)
  have hI : I.card = X := by simp [I]
  have hM : M.card = X/q := Nat.Ioc_filter_dvd_card_eq_div X q
  have hB : B.card ≤ X/q + X/q := by
    simpa only [hM,show S.card = X/q by simp [S]] using card_union_le S M
  calc (tripleCompactExceptions X k).card
    _ ≤ _ := card_le_card hsub
    _ ≤ ((B ×ˢ I).card + (I ×ˢ B).card) + (M ×ˢ I).card :=
      (card_union_le _ _).trans (add_le_add (card_union_le _ _) card_image_le)
    _ ≤ (X/q + X/q) * X + X * (X/q + X/q) + (X/q) * X := by
      simp only [card_product,hI,hM]
      gcongr
    _ = _ := by change _ = 5*X*(X/q); ring

end MochizukiABC
