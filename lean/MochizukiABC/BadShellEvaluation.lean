import MochizukiABC.BadShellBreaks
import MochizukiABC.BreakCriterion
import MochizukiABC.CompletionResidue

namespace MochizukiABC

open Iut Iut.LocalConstruct NumberField Iut.Tripod
open scoped Valued Classical

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

/-- At the first logarithmic breakpoint, the shell loses one valuation step
precisely over the prime residue field when the leading coefficient is −1.
Here the coefficient is the residue of π^(p−1)/p for the uniformizer π. -/
theorem logShellRadius_firstBreak_eq (w : FinitePlace K) (hw : residueChar w = p)
    (hp : (p:ℕ) ≠ 2) (he : ramIdx K w = (p:ℕ)-1) :
    logShellRadius w p = if Nat.card (Valued.ResidueField (completionAt K w)) = (p:ℕ) ∧
        IsLocalRing.residue _ (firstBreakCoeff w hw he) = -1
      then 1 - 2/(ramIdx K w : ℝ) else 1 - 1/(ramIdx K w : ℝ) := by
  classical
  let F := Valued.ResidueField (completionAt K w)
  let c : F := IsLocalRing.residue _ (firstBreakCoeff w hw he)
  haveI : Finite F := by
    apply (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := completionAt K w)).mp _ |>.2.2
    apply isCompact_iff_compactSpace.mp
    have hr : (Valued.integer (completionAt K w) : Set (completionAt K w)) = Metric.closedBall 0 1 := by
      ext x
      change Valued.v x ≤ 1 ↔ dist x 0 ≤ 1
      rw [dist_zero_right]
      exact Valued.toNormedField.norm_le_one_iff.symm
    rw [hr]
    apply isCompact_closedBall
  haveI : CharP F (p:ℕ) := by
    apply (CharP.charP_iff_prime_eq_zero p.2).mpr
    let O := Valued.integer (completionAt K w)
    change ((p:ℕ) : IsLocalRing.ResidueField O) = 0
    rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    exact Valued.toNormedField.norm_lt_one_iff.mp (norm_natCast_lt_one_completion hw)
  have hcard : (p:ℕ) ≤ Nat.card F := by
    letI := Fintype.ofFinite F
    obtain ⟨n, _, hn⟩ := FiniteField.card F (p:ℕ)
    rw [← Fintype.card_eq_nat_card,hn]
    exact Nat.le_self_pow n.property.ne' (p:ℕ)
  have ht := (logShellRadius_eq_firstBreak_iff_residue w hw (p.2.odd_of_ne_two hp) he).trans
    (exists_add_mul_pow_ne_zero_iff F p c)
  change logShellRadius w p = if Nat.card F = (p:ℕ) ∧ c = -1 then _ else _
  split_ifs with h
  · have hfail : ¬ (c ≠ -1 ∨ (p:ℕ) < Nat.card F) := by simp [h.1,h.2]
    exact (logShellRadius_firstBreak w hw hp he).resolve_left
      (by simpa [one_div] using fun hroot => hfail (ht.mp hroot))
  · rw [one_div]
    apply ht.mpr
    by_cases hc : c = -1
    · exact Or.inr (lt_of_le_of_ne hcard (fun hcard' => h ⟨hcard'.symm,hc⟩))
    · exact Or.inl hc

/-- On the arithmetic number fields, the residue-field size test is equivalent
to residue degree one for the global prime. -/
theorem logShellRadius_firstBreak_eq_of_inertDeg {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (hw : residueChar w = p) (hp : (p:ℕ) ≠ 2)
    (he : ramIdx F w = (p:ℕ)-1) :
    logShellRadius w p = if inertDeg F w = 1 ∧ IsLocalRing.residue _ (firstBreakCoeff w hw he) = -1
      then 1 - 2/(ramIdx F w : ℝ) else 1 - 1/(ramIdx F w : ℝ) := by
  have hcard : Nat.card (Valued.ResidueField (completionAt F w)) = (p:ℕ) ↔ inertDeg F w = 1 := by
    rw [card_completionResidue,hw]
    constructor
    · intro h
      exact Nat.pow_right_injective p.2.two_le (by simpa using h : (p:ℕ)^inertDeg F w = (p:ℕ)^1)
    · rintro h
      rw [h,pow_one]
  simpa only [hcard] using logShellRadius_firstBreak_eq w hw hp he

/-- Every bad-place radius on Legendre data whose degree is at most the auxiliary
prime is determined by the ramification index and a finite residue test. -/
theorem tripod_bad_logShellRadius_eq (P : CurveProviders) (x : Pt) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) (hdeg : deg x.1 ≤ ℓ)
    {v : FinitePlace (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).Kt}
    (hw : residueChar v = p) (hv : IsBadK (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore) v) :
    let e := ramIdx (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).Kt v
    let k := logPeakIndex p e
    logShellRadius v p = if he : e = (p:ℕ)-1 then
        if inertDeg _ v = 1 ∧
            IsLocalRing.residue _ (firstBreakCoeff v hw he) = -1
        then 1-2/(e:ℝ) else 1-1/(e:ℝ)
      else 1 + (if (p:ℕ) = 2 then 1 else 0) + (k:ℝ) - (p:ℝ)^k / e := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  dsimp only
  by_cases he : ramIdx D.Kt v = (p:ℕ)-1
  · rw [dif_pos he]
    have hp : (p:ℕ) ≠ 2 := by
      intro h2
      have hd := ell_dvd_ramIdx_of_bad D hv
      change ℓ ∣ ramIdx D.Kt v at hd
      rw [he,h2] at hd
      exact hℓ.ne_one (Nat.dvd_one.mp hd)
    exact logShellRadius_firstBreak_eq_of_inertDeg v hw hp he
  · rw [dif_neg he]
    exact (tripod_bad_logShellRadius_cases P x hℓ h7 hsl hP2 hP5 hcore hdeg hw hv).resolve_right
      (fun h => he h.1)

end MochizukiABC
