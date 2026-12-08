import MochizukiABC.RationalLegendre
import Mathlib.RingTheory.Radical.NatInt

/-!
# Square divisors of a primitive triple

The square root of the largest square divisor controls the prime powers
retained in the rational Tate conductor comparison.
-/

namespace MochizukiABC

open UniqueFactorizationMonoid

/-- The square root of the largest square dividing a positive integer.
The empty prime support gives the value one at zero. -/
def squarePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

theorem squarePart_sq_dvd (n : ℕ) : squarePart n ^ 2 ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  calc
    squarePart n ^ 2 = ∏ p ∈ n.primeFactors, p ^ ((n.factorization p / 2) * 2) := by
      simp only [squarePart, pow_mul, Finset.prod_pow]
    _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ => pow_dvd_pow _ (by omega)
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- A retained prime contributes one copy to the radical; all remaining
multiplicity is bounded by the square part of the original integer. -/
theorem primePowerProduct_le_prod_mul_squarePart_sq {n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ≤ (∏ p ∈ S, p) * squarePart n ^ 2 := by
  have hpart : (∏ p ∈ S, p ^ (n.factorization p / 2)) ≤ squarePart n :=
    Finset.prod_le_prod_of_subset_of_one_le' hS fun p hp _ =>
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  calc
    _ ≤ ∏ p ∈ S, p * (p ^ (n.factorization p / 2)) ^ 2 := by
      apply Finset.prod_le_prod'
      intro p hp
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hS hp)).pos (by omega)
    _ = (∏ p ∈ S, p) * (∏ p ∈ S, p ^ (n.factorization p / 2)) ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpart 2)

theorem le_radical_mul_squarePart_sq {n : ℕ} (hn : 0 < n) :
    n ≤ radical n * squarePart n ^ 2 := by
  rw [Nat.radical_eq_prod_primeFactors]
  calc
    n = _ := Nat.prod_primeFactors_pow_factorization hn.ne'
    _ ≤ _ := primePowerProduct_le_prod_mul_squarePart_sq (Finset.Subset.refl _)

theorem squarePart_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) : squarePart (a * b) = squarePart a * squarePart b := by
  unfold squarePart
  rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p hp
    have hz : b.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_left.mp hab.disjoint_primeFactors hp)
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, hz, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hz : a.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (Finset.disjoint_left.mp hab.disjoint_primeFactors.symm hp)
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, hz, zero_add]

theorem triplePrimePowerProduct_le_radical_mul_squarePart_sq {a b : ℕ} (ℓ : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (∏ p ∈ triplePrimes a b ℓ, p ^ padicValNat p (a * b * (a + b))) ≤
      (∏ p ∈ triplePrimes a b ℓ, p) * (squarePart a * squarePart b * squarePart (a + b)) ^ 2 := by
  have hcop : (a * b).Coprime (a + b) :=
    (Nat.coprime_self_add_right.mpr hab).mul_left (Nat.coprime_add_self_right.mpr hab.symm)
  have hS : triplePrimes a b ℓ ⊆ (a * b * (a + b)).primeFactors := Finset.filter_subset _ _
  calc
    _ = ∏ p ∈ triplePrimes a b ℓ, p ^ (a * b * (a + b)).factorization p :=
      Finset.prod_congr rfl fun p hp => by
        rw [Nat.factorization_def _ (Nat.prime_of_mem_primeFactors (hS hp))]
    _ ≤ _ := by
      simpa only [squarePart_mul_of_coprime (Nat.mul_pos ha hb) (add_pos ha hb) hcop,
        squarePart_mul_of_coprime ha hb hab] using primePowerProduct_le_prod_mul_squarePart_sq hS

theorem radical_le_triplePrimeProduct {a b n : ℕ} (ℓ : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hn : n ∣ a * b * (a + b)) (h2 : ¬ 2 ∣ n) (hl : ¬ ℓ ∣ n) :
    radical n ≤ ∏ p ∈ triplePrimes a b ℓ, p := by
  rw [Nat.radical_eq_prod_primeFactors]
  have hS : n.primeFactors ⊆ triplePrimes a b ℓ := by
    intro p hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hn (by positivity) hp,
      fun h => h2 (h ▸ hd), fun h => hl (h ▸ hd)⟩
  exact Finset.prod_le_prod_of_subset_of_one_le' hS fun p hp _ =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

end MochizukiABC
