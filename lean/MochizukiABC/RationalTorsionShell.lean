import MochizukiABC.TorsionPoleOrder

/-! # A rational Legendre shell estimate independent of the base field

At an odd prime the rational pole order is twice the multiplicity in
ab(a+b). The two cancels from the forced 6ℓ divisibility. The resulting
ramification divisor is odd, so every logarithm term avoids the break.
-/
namespace MochizukiABC

open Iut Iut.Tripod Iut.LocalTheory NumberField

variable (D : InitialThetaData.{0}) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
  (hab : a.Coprime b) [(legendre ((a:ℚ)/(a+b))).IsElliptic]
  (hj : D.E.j = algebraMap ℚ D.F (legendre ((a:ℚ)/(a+b))).j)

include ha hb hab hj in
/-- The forced ramification holds for every place above an odd prime,
including places outside the marking and in residue characteristic ℓ. -/
theorem rationalLegendre_torsionPoleIndex_dvd (w : FinitePlace D.Kt) (ho : residueChar w ≠ 2) :
    torsionPoleIndex D.ℓ (padicValNat (residueChar w) (a*b*(a+b))) ∣ ramIdx D.Kt w := by
  have hd := rational_pole_dvd_ramIdx_mul D hj w ho
  have h := legendre_j_poleOrder_odd (residueChar_prime w) ho ha hb hab
  have hv : (-padicValRat (residueChar w) (legendre ((a:ℚ)/(a+b))).j).toNat =
      2*padicValNat (residueChar w) (a*b*(a+b)) := by omega
  rw [hv,show 6*D.ℓ = 2*(3*D.ℓ) by ring,
    show ramIdx D.Kt w*(2*_) = 2*(ramIdx D.Kt w*padicValNat (residueChar w) (a*b*(a+b))) by ring] at hd
  exact torsionPoleIndex_dvd D.prime.ℓ_prime.pos (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)

include ha hb hab hj in
/-- A lower shell estimate at any finite set of odd rational primes. A
smaller positive denominator k can be chosen uniformly over a prime range. -/
theorem rationalLegendre_shell_of_torsion (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (k j : ℕ → ℕ)
    (hk : ∀ p ∈ T, 0 < k p ∧ k p ≤ torsionPoleIndex D.ℓ (padicValNat p (a*b*(a+b)))) :
    ∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/k p)*Real.log p ≤ ∑ p ∈ shellPrimes D, primeShellMass D p := by
  refine shellMass_ge_unmarked_fibers D T (fun p hp => (hT p hp).1) _ ?_
  intro p hp w hw
  let d := torsionPoleIndex D.ℓ (padicValNat p (a*b*(a+b)))
  have ho := (hT _ hp).2
  have hl := hk _ hp
  have hde := rationalLegendre_torsionPoleIndex_dvd D ha hb hab hj w (hw ▸ ho)
  rw [hw] at hde
  have bound := odd_poleIndex_shell_term w hw ho (hl.1.trans_le hl.2) hde
    (torsionPoleIndex_odd D.prime.ℓ_prime (by have := D.prime.five_le; change D.prime.ℓ ≠ 2; omega) _) (j p)
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hl.1)
    (by exact_mod_cast hl.2)) _) bound

include ha hb hab hj in
/-- A sufficient before-(Ind2) comparison for all data with the specified
rational invariant. The set paying the Tate cost is the eligible set.
Any finite set of odd prime fibers can contribute to the shell. -/
theorem rationalLegendre_positive_of_torsion (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (k j : ℕ → ℕ) (hk : ∀ p ∈ T, 0 < k p ∧ k p ≤ torsionPoleIndex D.ℓ (padicValNat p (a*b*(a+b))))
    (h : ((D.ℓ:ℝ)+1)*(∑ p ∈ eligibleTriplePrimes a b D.ℓ, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p) ≤
      3*((D.ℓ:ℝ)+5)*(Real.log 3+∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/k p)*Real.log p)+
      3*((D.ℓ:ℝ)+1)/2*Real.log 2) :
    0 < D.rhsData.rhs - WallEquiv.gap D :=
  positive_before_gap_of_cost_shell D _ _ (logQ_le_eligible_triple D ha hb hab hj)
    (rationalLegendre_shell_of_torsion D ha hb hab hj T hT k j hk) h

private theorem eligible_odd {a b ℓ p : ℕ} (hp : p ∈ eligibleTriplePrimes a b ℓ) :
    p.Prime ∧ p ≠ 2 := by
  have h := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primeFactors h.1,h.2.1⟩

include ha hb hab hj in
/-- The same exact inequality with denominator k pays for every larger
admissible prime, after removing any prime disallowed from the Tate cost. -/
theorem rationalLegendre_positive_of_torsion_floor {k : ℕ} (hk : 0 < k) (hℓ : k ≤ D.ℓ)
    (j : ℕ → ℕ) (h : let T := eligibleTriplePrimes a b D.ℓ
      (∑ p ∈ T, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p) ≤
        3*∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/k)*Real.log p) :
    0 < D.rhsData.rhs - WallEquiv.gap D := by
  let T := eligibleTriplePrimes a b D.ℓ
  apply rationalLegendre_positive_of_torsion D ha hb hab hj T (fun _ hp => eligible_odd hp) (fun _ => k) j
    (fun _ hp => ⟨hk,hℓ.trans (aux_le_torsionPoleIndex D.prime.ℓ_prime (Finset.mem_filter.mp hp).2)⟩)
  apply gaussian_budget_of_three_shell D.ℓ _ h
  exact Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

include ha hb hab hj in
/-- Weighted mean multiplicity at most three on the eligible primes gives
strict positivity for every field and marking, including auxiliary prime five. -/
theorem rationalLegendre_positive_of_mean_le_three
    (h : (∑ p ∈ eligibleTriplePrimes a b D.ℓ, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p) ≤
      3*∑ p ∈ eligibleTriplePrimes a b D.ℓ, Real.log p) :
    0 < D.rhsData.rhs - WallEquiv.gap D := by
  let T := eligibleTriplePrimes a b D.ℓ
  let V := ∑ p ∈ T, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p
  let Z := ∑ p ∈ T, Real.log (p:ℝ)
  change V ≤ 3*Z at h
  apply rationalLegendre_positive_of_torsion D ha hb hab hj T (fun _ hp => eligible_odd hp)
    (fun _ => D.ℓ) (fun _ => 0) (fun _ hp => ⟨D.prime.ℓ_prime.pos,
      aux_le_torsionPoleIndex D.prime.ℓ_prime (Finset.mem_filter.mp hp).2⟩)
  simp only [Nat.cast_zero,add_zero,pow_zero,one_div,← Finset.mul_sum]
  change ((D.ℓ:ℝ)+1)*V ≤ 3*((D.ℓ:ℝ)+5)*(Real.log 3+(1-(D.ℓ:ℝ)⁻¹)*Z)+3*((D.ℓ:ℝ)+1)/2*Real.log 2
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg _
  have hl : (5:ℝ) ≤ D.ℓ := by exact_mod_cast D.prime.five_le
  have hl0 : (0:ℝ) < D.ℓ := by linarith
  have hc : (D.ℓ:ℝ)+1 ≤ ((D.ℓ:ℝ)+5)*(1-(D.ℓ:ℝ)⁻¹) := by field_simp; linarith
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (D.ℓ:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hc hZ,
    mul_nonneg (show 0 ≤ 3*((D.ℓ:ℝ)+5) by positivity) h3,
    mul_nonneg (show 0 ≤ 3*((D.ℓ:ℝ)+1)/2 by positivity) h2]

end MochizukiABC
