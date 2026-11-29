/-
Copyright (c) 2025 Bhavik Mehta, Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Arend Mellendijk
-/

-- Port: retain the finite-box definition and membership lemma, using mathlib’s radical.
import MochizukiABC.Arithmetic

open Finset UniqueFactorizationMonoid

section

/--
The set (as a `Finset`) of exceptions to the abc conjecture at `ε` inside [1, X] ^ 3, in particular
the set of triples `(a, b, c)` which are
* pairwise coprime,
* contained in `[1, X] ^ 3`,
* satisfy `a + b = c`,
* have `radical (a * b * c) < c ^ (1 - ε)`

Note this has a slight difference from the usual formulation, which has
`radical (a * b * c) ^ (1 + ε) < c` instead.
-/
noncomputable def Finset.abcExceptionsBelow (ε : ℝ) (X : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc (1, 1, 1) (X, X, X)).filter fun ⟨a, b, c⟩ ↦
    a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
    a + b = c ∧
    radical (a * b * c) < (c ^ (1 - ε) : ℝ)

@[simp]
theorem Finset.mem_abcExceptionsBelow (ε : ℝ) (X : ℕ) (a b c : ℕ) :
    ⟨a, b, c⟩ ∈ abcExceptionsBelow ε X ↔
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c ∧
      a + b = c ∧
      radical (a * b * c) < (c ^ (1 - ε) : ℝ) ∧
      (a, b, c) ∈ Set.Icc (1, 1, 1) (X, X, X) := by
  simp [abcExceptionsBelow]
  tauto

end

namespace MochizukiABC

/-- Convert the exceptional-set threshold rad < c^(1−δ) to the standard
rad^(1+ε) < c, with δ = ε/(1+ε). The natural variables may include 0. -/
theorem exceptionThreshold {ε : ℝ} (hε : 0 < ε) (r c : ℕ) :
    (r : ℝ) < (c : ℝ) ^ (1 - ε / (1 + ε)) ↔ (r : ℝ) ^ (1 + ε) < c := by
  have hp : 0 < 1 + ε := by positivity
  rw [show 1 - ε / (1 + ε) = (1 + ε)⁻¹ by field_simp; ring]
  exact Real.lt_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) hp

/-- Mehta and Mellendijk's finite-box exceptions form a subset of the exceptional
triples in the standard formulation, after changing epsilon. -/
theorem exceptionsBelow_subset (ε : ℝ) (hε : 0 < ε) (X : ℕ) :
    (Finset.abcExceptionsBelow (ε / (1 + ε)) X : Set (ℕ × ℕ × ℕ)) ⊆
      {t | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
        (Abc.rad (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + ε) < t.2.2} := by
  rintro ⟨a, b, c⟩ h
  obtain ⟨hab, _, _, hs, he, hbox⟩ := (Finset.mem_abcExceptionsBelow _ X a b c).mp h
  have hra : Abc.rad (a*b*c) = radical (a*b*c) := Nat.radical_eq_prod_primeFactors.symm
  exact ⟨hbox.1.1, hbox.1.2.1, hab, hs, hra ▸ (exceptionThreshold hε _ _).mp he⟩

/-- Under classical abc the bound on the exception count is uniform in the box size. -/
theorem boundedExceptionCount (h : ABC) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ X : ℕ, (Finset.abcExceptionsBelow (ε / (1 + ε)) X).card ≤ N := by
  classical
  have hf := abc_iff_finite.mp h ε hε
  refine ⟨hf.toFinset.card, fun X => Finset.card_le_card ?_⟩
  intro t ht
  exact hf.mem_toFinset.mpr (exceptionsBelow_subset ε hε X ht)

/-- A uniform bound on all search boxes characterizes abc. Any finite collection of
exceptional triples is captured in the box whose side is the largest last coordinate. -/
theorem abc_iff_boundedExceptionCount : ABC ↔ ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ X : ℕ, (Finset.abcExceptionsBelow (ε / (1 + ε)) X).card ≤ N := by
  classical
  constructor
  · exact fun h _ hε => boundedExceptionCount h hε
  intro counts
  apply abc_iff_finite.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := counts ε hε
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
  let X := s.sup fun t => t.2.2
  have hsub : s ⊆ Finset.abcExceptionsBelow (ε / (1 + ε)) X := by
    rintro ⟨a, b, c⟩ ht
    obtain ⟨ha, hb, hab, hs', he⟩ := hs ht
    change 0 < a at ha
    change 0 < b at hb
    change a.Coprime b at hab
    change a + b = c at hs'
    have hc : c ≤ X := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => t.2.2) ht
    have hac : a.Coprime c := hs' ▸ Nat.coprime_self_add_right.mpr hab
    have hbc : b.Coprime c := hs' ▸ Nat.coprime_add_self_right.mpr hab.symm
    have hr : Abc.rad (a*b*c) = radical (a*b*c) := Nat.radical_eq_prod_primeFactors.symm
    apply (Finset.mem_abcExceptionsBelow _ X a b c).mpr
    exact ⟨hab, hac, hbc, hs', (exceptionThreshold hε _ _).mpr (hr ▸ he),
      ⟨ha, hb, (by omega : 1 ≤ c)⟩, ⟨(by omega : a ≤ X), (by omega : b ≤ X), hc⟩⟩
  have hle := (Finset.card_le_card hsub).trans (hN X)
  omega

end MochizukiABC
