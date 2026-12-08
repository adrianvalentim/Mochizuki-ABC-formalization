import Iut.Concrete.ThetaLocalConstruct.Ordp
import Mathlib.FieldTheory.Finite.Basic

namespace MochizukiABC

open Iut NumberField Polynomial

private theorem exists_pow_ne_self_of_card (F : Type*) [Field F] [Finite F]
    (p : Nat.Primes) (hcard : (p : ℕ) < Nat.card F) : ∃ b : F, b ^ (p : ℕ) ≠ b := by
  classical
  letI := Fintype.ofFinite F
  obtain ⟨b, hb⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card
    (X ^ (p : ℕ) - X : F[X]) (FiniteField.X_pow_card_sub_X_ne_zero F p.2.one_lt) (by
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq F p.2.one_lt, Cardinal.mk_fintype,
        Nat.cast_lt, Fintype.card_eq_nat_card]
      exact hcard)
  exact ⟨b, by simpa only [eval_sub, eval_pow, eval_X, sub_ne_zero] using hb⟩

/-- The residue polynomial at the first logarithmic break can vanish on the whole
field precisely when it is the difference of the identity and the prime-field Frobenius
on a field of cardinality p. -/
theorem exists_add_mul_pow_ne_zero_iff (F : Type*) [Field F] [Finite F]
    (p : Nat.Primes) [CharP F (p : ℕ)] (c : F) :
    (∃ b : F, b + c * b ^ (p : ℕ) ≠ 0) ↔ c ≠ -1 ∨ (p : ℕ) < Nat.card F := by
  classical
  letI := Fintype.ofFinite F
  have hone (hc : c ≠ -1) : ∃ b : F, b + c * b ^ (p : ℕ) ≠ 0 :=
    ⟨1, fun h => hc (eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using h))⟩
  constructor
  · rintro ⟨b, hb⟩
    by_contra! h
    obtain ⟨n, _, hn⟩ := FiniteField.card F (p : ℕ)
    have hp : (p : ℕ) ≤ Nat.card F := by
      rw [← Fintype.card_eq_nat_card, hn]
      simpa using Nat.pow_le_pow_right p.2.pos (show 1 ≤ (n : ℕ) from n.2)
    have heq : Fintype.card F = p := Fintype.card_eq_nat_card.trans (le_antisymm h.2 hp)
    exact hb (by simp only [h.1, neg_one_mul, ← heq, FiniteField.pow_card, add_neg_cancel])
  · rintro (hc | hcard)
    · exact hone hc
    · by_cases hc : c = -1
      · obtain ⟨b, hb⟩ := exists_pow_ne_self_of_card F p hcard
        exact ⟨b, by simpa only [hc, neg_one_mul, ← sub_eq_add_neg, sub_ne_zero] using hb.symm⟩
      · exact hone hc

/-- At a place of residue degree greater than one, two integral lifts suffice to
prevent cancellation in the first pair of tied logarithm terms, for every unit
coefficient in the completion. -/
theorem exists_norm_one_add_unit_pow_of_inertDeg {K : Type*} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p) (hf : 1 < inertDeg K w)
    (c : completionAt K w) (hc : ‖c‖ = 1) :
    ∃ u : completionAt K w, ‖u‖ = 1 ∧ ‖1 + c * u ^ ((p : ℕ) - 1)‖ = 1 := by
  classical
  by_cases h : ‖1 + c‖ = 1
  · exact ⟨1, norm_one, by simpa using h⟩
  have hsmall : ‖1 + c‖ < 1 := lt_of_le_of_ne (by
    simpa only [norm_one, hc, max_self] using IsUltrametricDist.norm_add_le_max 1 c) h
  let P := w.maximalIdeal.asIdeal
  let F := 𝓞 K ⧸ P
  letI : Field F := Ideal.Quotient.field P
  have hcard : Nat.card F = (p : ℕ) ^ inertDeg K w := by
    change Ideal.absNorm P = _
    rw [absNorm_eq_pow_residueChar, hw]
  have hgt : (p : ℕ) < Nat.card F := by
    rw [hcard]
    simpa using Nat.pow_lt_pow_right p.2.one_lt hf
  obtain ⟨b, hb⟩ := exists_pow_ne_self_of_card F p hgt
  have hb0 : b ≠ 0 := fun h0 => hb (by simp [h0, p.2.ne_zero])
  have hbp : b ^ ((p : ℕ) - 1) ≠ 1 := by
    intro heq
    apply hb
    conv_lhs => rw [← Nat.sub_add_cancel p.2.one_le, pow_succ, heq, one_mul]
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := P) b
  let ι : 𝓞 K →+* completionAt K w := (FinitePlace.embedding w.maximalIdeal).comp (algebraMap _ K)
  have hnorm (a : 𝓞 K) (ha : Ideal.Quotient.mk P a ≠ 0) : ‖ι a‖ = 1 :=
    (FinitePlace.norm_eq_one_iff_notMem K w.maximalIdeal a).2
      (fun hm => ha (Ideal.Quotient.eq_zero_iff_mem.mpr hm))
  have hz0 : ‖ι z‖ = 1 := hnorm _ (hz ▸ hb0)
  have hzg : ‖(ι z)^((p : ℕ)-1) - 1‖ = 1 := by
    simpa only [map_sub, map_pow, map_one] using
      hnorm (z^((p : ℕ)-1) - 1) (by rw [map_sub, map_pow, map_one, hz]; exact sub_ne_zero.mpr hbp)
  have ht : ‖c * ((ι z)^((p : ℕ)-1) - 1)‖ = 1 := by rw [norm_mul, hc, hzg, one_mul]
  refine ⟨ι z, hz0, ?_⟩
  rw [show 1 + c * (ι z)^((p : ℕ)-1) = (1+c) + c * ((ι z)^((p : ℕ)-1) - 1) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hsmall.trans_eq ht.symm).ne,
    ht, max_eq_right hsmall.le]

end MochizukiABC
