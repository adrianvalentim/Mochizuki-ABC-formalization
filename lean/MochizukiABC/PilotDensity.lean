import MochizukiABC.LargeSquareCount
import MochizukiABC.GenericPilotComparison

namespace MochizukiABC

open Finset
open scoped BigOperators

/-- Ordered positive primitive triples, represented by the two summands. -/
def primitiveTriplePairs (X : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 X) ×ˢ (Icc 1 X)).filter fun z => z.1 + z.2 ≤ X ∧ z.1.Coprime z.2

@[simp] theorem mem_primitiveTriplePairs {X a b : ℕ} :
    (a,b) ∈ primitiveTriplePairs X ↔ 0 < a ∧ 0 < b ∧ a+b ≤ X ∧ a.Coprime b := by
  simp only [primitiveTriplePairs, mem_filter, mem_product, mem_Icc]
  omega

private def positiveBox (N : ℕ) := Ioc 0 N ×ˢ Ioc 0 N

private theorem card_positiveBox (N : ℕ) : (positiveBox N).card = N^2 := by
  simp [positiveBox, sq]

private def multiplesBox (N k : ℕ) : Finset (ℕ × ℕ) :=
  let A := (Ioc 0 N).filter fun a => k ∣ a
  A ×ˢ A

private theorem card_multiplesBox (N k : ℕ) : (multiplesBox N k).card = (N / k)^2 := by
  simp [multiplesBox, Nat.Ioc_filter_dvd_card_eq_div, sq]

private theorem tail_multiplesBox (N : ℕ) :
    (∑ j ∈ range N, ((multiplesBox N (j+3)).card : ℝ)) ≤ (N:ℝ)^2 * (1/2) := by
  calc
    _ ≤ (N:ℝ)^2 * ∑ j ∈ range N, 1 / ((2:ℝ)+j+1)^2 := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have h : ((N/(j+3) : ℕ) : ℝ) ≤ (N:ℝ)/(j+3:ℕ) := Nat.cast_div_le
      push_cast at h
      rw [card_multiplesBox, Nat.cast_pow, show (2:ℝ)+j+1=j+3 by ring, mul_one_div, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) h _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (sum_tail_sq_le 2 N (by decide)).trans (sub_le_self _ (by positivity))

/-- At least one quarter of the square with side length ⌊X/2⌋ consists of
primitive pairs. Every pair in that square lies in the triangle a+b≤X. -/
theorem primitiveTriplePairs_lower (X : ℕ) : (X/2)^2 ≤ 4*(primitiveTriplePairs X).card := by
  classical
  let N := X/2
  let S := primitiveTriplePairs X
  let T := (range N).biUnion fun j => multiplesBox N (j+3)
  have hsub : positiveBox N ⊆ S ∪ (multiplesBox N 2 ∪ T) := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨ha0,haN⟩ := mem_Ioc.mp ha
    obtain ⟨hb0,hbN⟩ := mem_Ioc.mp hb
    by_cases hc : a.Coprime b
    · apply mem_union_left
      exact mem_primitiveTriplePairs.mpr ⟨ha0,hb0,by dsimp [N] at haN hbN; omega,hc⟩
    · apply mem_union_right
      let k := a.gcd b
      have hk : 0 < k := Nat.gcd_pos_of_pos_left b ha0
      have hkN : k ≤ N := (Nat.gcd_le_left _ ha0).trans haN
      have hk1 : k ≠ 1 := hc
      have hm : (a,b) ∈ multiplesBox N k := mem_product.mpr
        ⟨mem_filter.mpr ⟨ha,Nat.gcd_dvd_left _ _⟩,mem_filter.mpr ⟨hb,Nat.gcd_dvd_right _ _⟩⟩
      by_cases h2 : k = 2
      · exact mem_union_left _ (h2 ▸ hm)
      · apply mem_union_right
        apply mem_biUnion.mpr
        exact ⟨k-3, mem_range.mpr (by omega), by rwa [show k-3+3=k by omega]⟩
  have hc : N^2 ≤ S.card + ((multiplesBox N 2).card + ∑ j ∈ range N, (multiplesBox N (j+3)).card) := by
    rw [← card_positiveBox]
    exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left
      ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)) _))
  have hcr : (N:ℝ)^2 ≤ (S.card:ℝ) + (((multiplesBox N 2).card:ℝ) + ∑ j ∈ range N, ((multiplesBox N (j+3)).card:ℝ)) := by exact_mod_cast hc
  have h2 : ((multiplesBox N 2).card : ℝ) ≤ ((N:ℝ)/2)^2 := by
    rw [card_multiplesBox, Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := N) (n := 2))
  have htail := tail_multiplesBox N
  change N^2 ≤ 4*S.card
  exact_mod_cast (show (N:ℝ)^2 ≤ 4*(S.card:ℝ) by linarith)

/-- Primitive pairs for which the exact comparison fails at some admissible prime. -/
noncomputable def pilotExceptionalPairs (X : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (primitiveTriplePairs X).filter fun z =>
    ∃ (ha : 0 < z.1) (hb : 0 < z.2), ¬AllTriplePilotComparisons z.1 z.2 ha hb

theorem mem_pilotExceptionalPairs {X a b : ℕ} :
    (a,b) ∈ pilotExceptionalPairs X ↔ (a,b) ∈ primitiveTriplePairs X ∧
      ∃ (ha : 0 < a) (hb : 0 < b), ¬AllTriplePilotComparisons a b ha hb := by
  classical
  exact mem_filter

/-- Two short edges of the triangle and the three large-square-divisor
conditions cover every genuine failure, uniformly in the auxiliary prime. -/
theorem card_pilotExceptionalPairs_le (X Y : ℕ) (hY : 0 < Y) :
    (pilotExceptionalPairs X).card ≤ 2*X*Y^5 + 3*X*(X/Y) := by
  classical
  let I := Ioc 0 X
  let J := range (Y^5)
  have hsub : pilotExceptionalPairs X ⊆ ((J ×ˢ I) ∪ (I ×ˢ J)) ∪ largeSquarePairs X Y := by
    rintro ⟨a,b⟩ hz
    obtain ⟨hp,ha,hb,hn⟩ := mem_pilotExceptionalPairs.mp hz
    obtain ⟨_,_,hc,hab⟩ := mem_primitiveTriplePairs.mp hp
    by_cases ham : a < Y^5
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨mem_range.mpr ham,
        mem_Ioc.mpr ⟨hb,by omega⟩⟩))
    by_cases hbm : b < Y^5
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨mem_Ioc.mpr ⟨ha,by omega⟩,
        mem_range.mpr hbm⟩))
    apply mem_union_right
    apply mem_largeSquarePairs.mpr
    refine ⟨ha,hb,hc,?_⟩
    by_contra! hm
    apply hn
    apply allTriplePilotComparisons_of_no_large_square ha hb hab hY (le_min (by omega) (by omega))
    intro k hk hd
    rcases hd with hd|hd|hd
    · exact hm.1 (mem_largeSquareMultiples.mpr ⟨ha,by omega,k,hk,hd⟩)
    · exact hm.2.1 (mem_largeSquareMultiples.mpr ⟨hb,by omega,k,hk,hd⟩)
    · exact hm.2.2 (mem_largeSquareMultiples.mpr ⟨by omega,hc,k,hk,hd⟩)
  have hc := (card_le_card hsub).trans ((card_union_le ..).trans
    (add_le_add (card_union_le ..) (card_largeSquarePairs_le X Y hY)))
  simpa [I,J,card_product, Nat.mul_comm, two_mul, Nat.add_mul] using hc

/-- An explicit power saving on every sixth-power height bound. -/
theorem card_pilotExceptionalPairs_sixth (Y : ℕ) (hY : 0 < Y) :
    (pilotExceptionalPairs (Y^6)).card ≤ 5*Y^11 := by
  have hdiv : Y^6/Y = Y^5 := by rw [show Y^6=Y^5*Y by ring,Nat.mul_div_cancel _ hY]
  exact (card_pilotExceptionalPairs_le (Y^6) Y hY).trans_eq (by rw [hdiv]; ring)

/-- In the full triangle, the proportion of failures amongst primitive
pairs tends to zero through all height bounds. -/
theorem pilotExceptionalPairs_density_zero (k : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, k*(pilotExceptionalPairs X).card ≤ (primitiveTriplePairs X).card := by
  let Y := 216*k+1
  have hY : 0 < Y := by dsimp [Y]; omega
  refine ⟨max 2 (144*k*Y^5), fun X hX => ?_⟩
  have hX0 := (le_max_left 2 (144*k*Y^5)).trans hX
  have hXY := (le_max_right 2 (144*k*Y^5)).trans hX
  have htri : X^2 ≤ 36*(primitiveTriplePairs X).card := by
    have hx : X ≤ 3*(X/2) := by omega
    have h := Nat.pow_le_pow_left hx 2
    have h' := primitiveTriplePairs_lower X
    nlinarith only [h,h']
  have hround : 216*k*(X/Y) ≤ X := (Nat.mul_le_mul_right (X/Y)
    (show 216*k ≤ Y by dsimp [Y]; omega)).trans (by simpa [Nat.mul_comm] using Nat.div_mul_le_self X Y)
  have hb := card_pilotExceptionalPairs_le X Y hY
  nlinarith only [Nat.mul_le_mul_left (72*k) hb,Nat.mul_le_mul_right X hXY,
    Nat.mul_le_mul_right X hround,htri]

/-- The power saving holds for every positive height bound. -/
theorem card_pilotExceptionalPairs_power (X : ℕ) (hX : 0 < X) :
    ((pilotExceptionalPairs X).card : ℝ) ≤ 8 * (X:ℝ)^(11/6:ℝ) := by
  let r := (X:ℝ)^(1/6:ℝ)
  let Y := ⌊r⌋₊
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hr : 1 ≤ r := Real.one_le_rpow hx (by norm_num)
  have hY : 0 < Y := Nat.floor_pos.mpr hr
  have hYr : (Y:ℝ) ≤ r := Nat.floor_le (by positivity)
  have hrY : r ≤ 2*(Y:ℝ) := by
    have hl : r < (Y:ℝ)+1 := Nat.lt_floor_add_one r
    have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY
    linarith
  have hr6 : r^6 = (X:ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr11 : r^11 = (X:ℝ)^(11/6:ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hd : ((X/Y:ℕ):ℝ) ≤ 2*r^5 := by
    apply (Nat.cast_div_le (α := ℝ)).trans
    apply (div_le_iff₀ (by exact_mod_cast hY : (0:ℝ)<Y)).mpr
    nlinarith only [hr6,mul_le_mul_of_nonneg_right hrY (by positivity : 0 ≤ r^5)]
  have hb := card_pilotExceptionalPairs_le X Y hY
  have hbr : ((pilotExceptionalPairs X).card : ℝ) ≤ 2*(X:ℝ)*(Y:ℝ)^5 + 3*(X:ℝ)*((X/Y:ℕ):ℝ) :=
    by exact_mod_cast hb
  rw [← hr11]
  apply hbr.trans
  calc
    _ ≤ 2*(X:ℝ)*r^5 + 3*(X:ℝ)*(2*r^5) := by gcongr
    _ = _ := by rw [← hr6]; ring

/-- Relative density zero in the usual real-valued sense. -/
theorem tendsto_pilotExceptionalPairs_ratio :
    Filter.Tendsto
      (fun X : ℕ => ((pilotExceptionalPairs X).card : ℝ) / (primitiveTriplePairs X).card)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨H,hH⟩ := pilotExceptionalPairs_density_zero (k+1)
  refine ⟨max H 2, fun X hX => ?_⟩
  have hX2 := (le_max_right H 2).trans hX
  have hB : 0 < (primitiveTriplePairs X).card := Finset.card_pos.mpr
    ⟨(1,1),mem_primitiveTriplePairs.mpr ⟨by decide,by decide,by omega,by decide⟩⟩
  have h := hH X ((le_max_left H 2).trans hX)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hk
  apply (div_le_div_iff₀ (by exact_mod_cast hB) (by positivity)).mpr
  exact_mod_cast (by simpa [Nat.mul_comm] using h : (pilotExceptionalPairs X).card * (k+1) ≤
    1*(primitiveTriplePairs X).card)

/-- Primitive triples outside the exceptional set satisfy *all* their
admissible-prime comparisons. -/
theorem mem_sdiff_pilotExceptionalPairs {X a b : ℕ} :
    (a,b) ∈ primitiveTriplePairs X \ pilotExceptionalPairs X ↔
      ∃ (ha : 0 < a) (hb : 0 < b), a+b ≤ X ∧ a.Coprime b ∧
        AllTriplePilotComparisons a b ha hb := by
  classical
  rw [mem_sdiff,mem_pilotExceptionalPairs,mem_primitiveTriplePairs]
  constructor
  · rintro ⟨hp,hn⟩
    rcases hp with ⟨ha,hb,hc,hab⟩
    refine ⟨ha,hb,hc,hab,?_⟩
    exact by_contra fun h => hn ⟨⟨ha,hb,hc,hab⟩,ha,hb,h⟩
  · rintro ⟨ha,hb,hc,hab,h⟩
    exact ⟨⟨ha,hb,hc,hab⟩,fun ⟨_,_,_,hn⟩ => hn h⟩

/-- The primitive triples satisfying every admissible-prime comparison
have relative density one through arbitrary integer height bounds. -/
theorem tendsto_allTriplePilotComparisons_ratio :
    Filter.Tendsto
      (fun X : ℕ => (((primitiveTriplePairs X \ pilotExceptionalPairs X).card : ℕ) : ℝ) /
        (primitiveTriplePairs X).card) Filter.atTop (nhds 1) := by
  have hsub : ∀ X, pilotExceptionalPairs X ⊆ primitiveTriplePairs X := by
    rintro X ⟨a,b⟩ h
    exact (mem_pilotExceptionalPairs.mp h).1
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_pilotExceptionalPairs_ratio
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with X hX
  have hpos : 0 < (primitiveTriplePairs X).card := Finset.card_pos.mpr
    ⟨(1,1),mem_primitiveTriplePairs.mpr ⟨by decide,by decide,by omega,by decide⟩⟩
  change 1 - _ / _ = _ / _
  rw [card_sdiff_of_subset (hsub X),Nat.cast_sub (card_le_card (hsub X)),sub_div,
    div_self (by exact_mod_cast hpos.ne')]

end MochizukiABC
