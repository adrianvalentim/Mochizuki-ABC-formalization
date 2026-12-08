import MochizukiABC.CofiniteAdmissibility
import MochizukiABC.RationalLegendre

/-!
# Admissibility for primitive rational triples

For the rational Legendre parameter associated to a positive primitive triple,
the exceptional j-invariants occur precisely at ratios 1, 8 and 1/8 of the two
summands. At every other ratio, the odd bad place and universal core needed
for eventual admissibility are present.
-/

namespace MochizukiABC

open Iut Iut.Tripod NumberField

private theorem exceptional_factor_1728 (x y : ℚ) :
    256 * (x^2+x*y+y^2)^3 - 1728*(x*y*(x+y))^2 =
      64*(x-y)^2*(2*x+y)^2*(x+2*y)^2 := by ring

private theorem exceptional_factor_1556068 (x y : ℚ) :
    81*256 * (x^2+x*y+y^2)^3 - 1556068*(x*y*(x+y))^2 =
      4*(x-8*y)*(8*x-y)*(x+9*y)*(9*x+y)*(9*x+8*y)*(8*x+9*y) := by ring

/-- The rational Legendre invariant is exceptional exactly at the three ratios
of summands giving the rational parameters 1/2, 1/9 and 8/9. -/
theorem legendre_j_triple_mem_excJ_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) [(legendre ((a : ℚ)/(a+b))).IsElliptic] :
    (legendre ((a : ℚ)/(a+b))).j ∈ AffOrbicurve.excJ ↔
      a = b ∨ a = 8*b ∨ b = 8*a := by
  let j := (legendre ((a : ℚ)/(a+b))).j
  let x : ℚ := a
  let y : ℚ := b
  have hx : 0 < x := by dsimp [x]; exact_mod_cast ha
  have hy : 0 < y := by dsimp [y]; exact_mod_cast hb
  have den : (x*y*(x+y))^2 ≠ 0 := by positivity
  have hj : j = 256*(x^2+x*y+y^2)^3/(x*y*(x+y))^2 := by
    simp [j, legendre_j_triple ha hb, x, y]
  have h1728 : j = 1728 ↔ a = b := by
    rw [hj, div_eq_iff den, ← sub_eq_zero, exceptional_factor_1728]
    have hp : 64*(x-y)^2*(2*x+y)^2*(x+2*y)^2 = 0 ↔ x-y = 0 := by
      simp [show 2*x+y ≠ 0 by positivity, show x+2*y ≠ 0 by positivity]
    rw [hp, sub_eq_zero]
    dsimp [x, y]
    exact_mod_cast Iff.rfl
  have h155 : j = 1556068/81 ↔ a = 8*b ∨ b = 8*a := by
    rw [hj, div_eq_div_iff den (by norm_num)]
    have he : 256*(x^2+x*y+y^2)^3*81 = 1556068*(x*y*(x+y))^2 ↔
        81*256*(x^2+x*y+y^2)^3-1556068*(x*y*(x+y))^2=0 := by constructor <;> intro h <;> linarith
    rw [he,exceptional_factor_1556068]
    simp only [mul_eq_zero, sub_eq_zero, show x+9*y ≠ 0 by positivity,
      show 9*x+y ≠ 0 by positivity, show 9*x+8*y ≠ 0 by positivity,
      show 8*x+9*y ≠ 0 by positivity, or_false, OfNat.ofNat_ne_zero, false_or]
    rw [eq_comm (a := 8*x)]
    dsimp [x, y]
    exact_mod_cast Iff.rfl
  have h488 : j ≠ 488095744/125 := by
    intro he
    have hv := legendre_j_poleOrder_odd (p := 5) (by decide) (by decide) ha hb hab
    change max 0 (-padicValRat 5 j) = _ at hv
    haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
    have val : padicValRat 5 (488095744/125) = -3 := by
      rw [padicValRat.div (by norm_num) (by norm_num),
        show (125 : ℚ) = (5:ℚ)^3 by norm_num, padicValRat.pow]
      have h0 := padicValRat_of_nat (p := 5) 488095744
      rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 488095744)] at h0
      norm_num at h0
      have h1 : padicValRat 5 5 = 1 := padicValRat.self (p := 5) (by decide)
      rw [h1]
      omega
    rw [he, val] at hv
    omega
  have hzero : j ≠ 0 := by rw [hj]; positivity
  change j ∈ AffOrbicurve.excJ ↔ _
  simp only [AffOrbicurve.excJ, Finset.mem_insert, Finset.mem_singleton, hzero, false_or,
    h488, h1728, h155]

private theorem exists_odd_prime_dvd_triple {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hne : a ≠ b) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ a*b*(a+b) := by
  have hfactor : ∃ n : ℕ, n ≠ 1 ∧ ¬ 2 ∣ n ∧ n ∣ a*b*(a+b) := by
    by_cases hc : 2 ∣ a+b
    · have ha' : ¬ 2 ∣ a := fun hd =>
        (by decide : 2 ≠ 1) (Nat.eq_one_of_dvd_coprimes hab hd (by omega))
      have hb' : ¬ 2 ∣ b := by omega
      by_cases he : a = 1
      · exact ⟨b, by omega, hb', (dvd_mul_left b a).trans (dvd_mul_right _ _)⟩
      · exact ⟨a, he, ha', (dvd_mul_right a b).trans (dvd_mul_right _ _)⟩
    · exact ⟨a+b, by omega, hc, dvd_mul_left _ _⟩
  obtain ⟨n, hn, ho, hd⟩ := hfactor
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn
  exact ⟨p, hp, fun he => ho (he ▸ hpn), hpn.trans hd⟩

theorem exists_finitePlace_over (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) : ∃ w : FinitePlace K, residueChar w = p := by
  classical
  haveI := LocalTheory.fiber_finite K p
  letI : Fintype {w : FinitePlace K // residueChar w = p} := Fintype.ofFinite _
  obtain ⟨w, _⟩ := Finset.nonempty_of_sum_ne_zero (s := Finset.univ)
    (f := fun w : {w : FinitePlace K // residueChar w = p} => localDeg K w.1)
    (by rw [LocalTheory.sum_localDeg K p hp]; exact (Module.finrank_pos (R := ℚ) (M := K)).ne')
  exact ⟨w.1, w.2⟩

section Triple
variable (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
local notation "x" => triplePoint a b ha hb

theorem triplePoint_exists_odd_bad (hab : a.Coprime b) (hne : a ≠ b) :
    ∃ w ∈ (P.curve x).badAll, residueChar w ≠ 2 := by
  letI := legendre_isElliptic_triple a b ha hb
  let C := P.curve x
  let j := (legendre ((a : ℚ)/(a+b))).j
  obtain ⟨p, hp, hp2, hdiv⟩ := exists_odd_prime_dvd_triple ha hb hab hne
  obtain ⟨w, hw⟩ := exists_finitePlace_over C.F hp
  refine ⟨w, ?_, hw ▸ hp2⟩
  have hj : C.E.j = algebraMap ℚ C.F j := triplePoint_curve_j_cast P ha hb
  have hjpos : 0 < j := by dsimp [j]; rw [legendre_j_triple ha hb]; positivity
  have hv := legendre_j_poleOrder_odd hp hp2 ha hb hab
  change max 0 (-padicValRat p j) = _ at hv
  have hpn : 0 < padicValNat p (a*b*(a+b)) := by
    apply Nat.pos_of_ne_zero
    intro he
    rcases padicValNat.eq_zero_iff.mp he with h | h | h
    · exact hp.ne_one h
    · exact (by positivity : 0 < a*b*(a+b)).ne' h
    · exact h hdiv
  have ho := ordp_ratCast_pos w hjpos
  rw [hw] at ho
  have hneg : padicValRat p j < 0 := by omega
  have hn : ordp C.F w (j : completionAt C.F w) < 0 := ho.trans_lt (by exact_mod_cast hneg)
  have hpos : 0 < (localDeg C.F w : ℝ)*Real.log (residueChar w) := mul_pos
    (by exact_mod_cast LocalConstruct.localDeg_pos w) (Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt))
  rw [ordp, div_lt_iff₀ hpos, zero_mul, neg_lt_zero, Real.log_pos_iff (norm_nonneg _)] at hn
  change HasMultiplicativeReductionAt C.E w
  have hstable : HasStableReductionAt C.E w := (P.arith x).stable_reduction w
  apply (hasMultiplicativeReductionAt_iff_of_stable C.E w hstable).mpr
  rw [← norm_emb_le_one_iff, not_le, hj]
  change 1 < ‖(FinitePlace.embedding w.maximalIdeal) (j : C.F)‖
  rw [map_ratCast]
  exact hn

theorem triplePoint_hasCore_of_nonexceptional (hab : a.Coprime b)
    (h₁ : a ≠ b) (h₂ : a ≠ 8*b) (h₃ : b ≠ 8*a) :
    OrbicurveDataSection.HasCoreUniversally (P.curve x).F (P.curve x).E := by
  letI := legendre_isElliptic_triple a b ha hb
  apply Anabelian.hasCoreUniversally_of_j
  intro c hc he
  rw [triplePoint_curve_j_cast] at he
  have he' := (algebraMap ℚ (P.curve x).F).injective (show
    algebraMap ℚ (P.curve x).F (legendre ((a : ℚ)/(a+b))).j = algebraMap ℚ (P.curve x).F c from he)
  rw [← he'] at hc
  rcases (legendre_j_triple_mem_excJ_iff ha hb hab).mp hc with h | h | h
  · exact h₁ h
  · exact h₂ h
  · exact h₃ h

end Triple

theorem triplePoint_admissible_eventually {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (h₁ : a ≠ b) (h₂ : a ≠ 8*b) (h₃ : b ≠ 8*a) :
    let x := triplePoint a b ha hb
    ∃ N : ℕ, ∀ ℓ ≥ N, ∀ hℓ : ℓ.Prime, AdmissibleLegendrePrime x hℓ ∧
      ∀ w ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p w ≠ ℓ :=
  admissibleLegendrePrime_eventually_of_bad_core _ (triplePoint_exists_odd_bad _ ha hb hab h₁)
    (triplePoint_hasCore_of_nonexceptional _ ha hb hab h₁ h₂ h₃)

theorem triplePoint_admissible_eventually_of_nine_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (hc : 9 < a+b) :
    let x := triplePoint a b ha hb
    ∃ N : ℕ, ∀ ℓ ≥ N, ∀ hℓ : ℓ.Prime, AdmissibleLegendrePrime x hℓ ∧
      ∀ w ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p w ≠ ℓ := by
  apply triplePoint_admissible_eventually ha hb hab
  · rintro rfl
    have := Nat.eq_one_of_dvd_coprimes hab (dvd_refl _) (dvd_refl _)
    omega
  · rintro rfl
    have := Nat.eq_one_of_dvd_coprimes hab (dvd_mul_left _ _) (dvd_refl _)
    omega
  · rintro rfl
    have := Nat.eq_one_of_dvd_coprimes hab (dvd_refl _) (dvd_mul_left _ _)
    omega

end MochizukiABC
