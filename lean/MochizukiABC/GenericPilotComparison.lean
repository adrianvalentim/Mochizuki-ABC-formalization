import MochizukiABC.SquarePart
import MochizukiABC.CanonicalFamily

namespace MochizukiABC

open Iut Iut.Tripod UniqueFactorizationMonoid

/-- Exact comparison for the genuine rational Legendre datum at every auxiliary
prime at which the construction is admissible. -/
def AllTriplePilotComparisons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Prop :=
  ∀ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime (triplePoint a b ha hb) hp),
    Corollary312Variant (concreteVariantData (thetaDataOf tripodProviders (triplePoint a b ha hb)
      hp A.seven A.sl2 A.nondiv A.bad A.core))

/-- Among three pairwise coprime terms, one avoids both excluded primes. -/
private theorem exists_retained_term {a b ℓ : ℕ} (hab : a.Coprime b) (hp : ℓ.Prime) :
    ∃ n, (n = a ∨ n = b ∨ n = a+b) ∧ ¬ 2 ∣ n ∧ ¬ ℓ ∣ n := by
  have h₁ := Nat.coprime_self_add_right.mpr hab
  have h₂ := Nat.coprime_add_self_right.mpr hab.symm
  have one_bad {p : ℕ} (hp : p.Prime) {x y : ℕ} (hc : x.Coprime y) (hx : p ∣ x) : ¬ p ∣ y :=
    fun hy => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hx hy)
  by_cases h2a : 2 ∣ a
  · have h2b := one_bad Nat.prime_two hab h2a
    by_cases hlb : ℓ ∣ b
    · exact ⟨a+b,Or.inr (Or.inr rfl),one_bad Nat.prime_two h₁ h2a,one_bad hp h₂ hlb⟩
    · exact ⟨b,Or.inr (Or.inl rfl),h2b,hlb⟩
  · by_cases hla : ℓ ∣ a
    · by_cases h2b : 2 ∣ b
      · exact ⟨a+b,Or.inr (Or.inr rfl),one_bad Nat.prime_two h₂ h2b,one_bad hp h₁ hla⟩
      · exact ⟨b,Or.inr (Or.inl rfl),h2b,one_bad hp hab hla⟩
    · exact ⟨a,Or.inl rfl,h2a,hla⟩

/-- The square parts of all three terms can be absorbed by the radical of one
term avoiding 2 and ℓ. This permits large individual prime multiplicities. -/
theorem triplePrimeProduct_of_squareParts {a b Y : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hY : 0 < Y) (hm : Y^5 ≤ min a b)
    (hsa : squarePart a ≤ Y) (hsb : squarePart b ≤ Y) (hsc : squarePart (a+b) ≤ Y)
    {ℓ : ℕ} (hp : ℓ.Prime) :
    (∏ p ∈ triplePrimes a b ℓ, p ^ padicValNat p (a*b*(a+b))) ≤
      (∏ p ∈ triplePrimes a b ℓ, p)^3 := by
  obtain ⟨n,hn,h2,hl⟩ := exists_retained_term hab hp
  let R := ∏ p ∈ triplePrimes a b ℓ, p
  have hn' : 0 < n := by rcases hn with rfl|rfl|rfl <;> omega
  have hnd : n ∣ a*b*(a+b) := by
    rcases hn with h|h|h <;> rw [h]
    · exact dvd_mul_of_dvd_left (dvd_mul_right a b) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left b a) _
    · exact dvd_mul_left _ _
  have hsize : Y^5 ≤ n := by rcases hn with h|h|h <;> omega
  have hs : squarePart n ≤ Y := by rcases hn with h|h|h <;> simpa only [h] using ‹_›
  have hrad : radical n ≤ R := radical_le_triplePrimeProduct ℓ ha hb hnd h2 hl
  have hmul : Y^3 * Y^2 ≤ R * Y^2 := calc
    _ = Y^5 := by ring
    _ ≤ n := hsize
    _ ≤ radical n * squarePart n ^ 2 := le_radical_mul_squarePart_sq hn'
    _ ≤ R * Y^2 := Nat.mul_le_mul hrad (Nat.pow_le_pow_left hs 2)
  have hR : Y^3 ≤ R := Nat.le_of_mul_le_mul_right hmul (pow_pos hY 2)
  have hsq : squarePart a * squarePart b * squarePart (a+b) ≤ R := calc
    _ ≤ Y*Y*Y := Nat.mul_le_mul (Nat.mul_le_mul hsa hsb) hsc
    _ = Y^3 := by ring
    _ ≤ R := hR
  exact (triplePrimePowerProduct_le_radical_mul_squarePart_sq ℓ ha hb hab).trans
    ((Nat.mul_le_mul_left R (Nat.pow_le_pow_left hsq 2)).trans_eq (by ring))

theorem allTriplePilotComparisons_of_no_large_square {a b Y : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hY : 0 < Y) (hm : Y^5 ≤ min a b)
    (hs : ∀ k : ℕ, Y < k → ¬ (k^2 ∣ a ∨ k^2 ∣ b ∨ k^2 ∣ a+b)) :
    AllTriplePilotComparisons a b ha hb := by
  intro ℓ hp A
  have hsa : squarePart a ≤ Y := le_of_not_gt fun h => hs _ h (Or.inl (squarePart_sq_dvd a))
  have hsb : squarePart b ≤ Y := le_of_not_gt fun h => hs _ h (Or.inr (Or.inl (squarePart_sq_dvd b)))
  have hsc : squarePart (a+b) ≤ Y := le_of_not_gt fun h => hs _ h (Or.inr (Or.inr (squarePart_sq_dvd _)))
  exact rationalThetaData_variant_of_prime_product tripodProviders ha hb hab hp A.seven A.sl2
    A.nondiv A.bad A.core (triplePrimeProduct_of_squareParts ha hb hab hY hm hsa hsb hsc hp)

end MochizukiABC
