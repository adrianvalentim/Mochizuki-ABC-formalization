import MochizukiABC.TripodPoleBalance

namespace MochizukiABC

open Iut Iut.Tripod NumberField
open scoped Real

/-- The completion valuation at a finite place restricts to the rational
p-adic valuation on all rationals, with the common convention at zero. -/
theorem ordp_ratCast (K : Type*) [Field K] [NumberField K] (w : FinitePlace K) (q : ℚ) :
    ordp K w (q : completionAt K w) = (padicValRat (residueChar w) q : ℝ) := by
  rcases lt_trichotomy q 0 with h | rfl | h
  · simpa only [Rat.cast_neg,ordp,norm_neg,padicValRat.neg] using ordp_ratCast_pos w (neg_pos.mpr h)
  · simp [ordp]
  · exact ordp_ratCast_pos w h

/-- If a rational number of odd local order is a square in a number field,
every place over that prime has even absolute ramification index. -/
theorem two_dvd_ramIdx_of_rational_square {K : Type*} [Field K] [NumberField K]
    {q : ℚ} {z : K} (hz : z^2 = (q:K)) (w : FinitePlace K)
    (ho : Odd (padicValRat (residueChar w) q)) : 2 ∣ ramIdx K w := by
  have hq : q ≠ 0 := by
    rintro rfl
    rw [padicValRat.zero] at ho
    exact (by decide : ¬ Odd (0:ℤ)) ho
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at hz
    exact hq (Rat.cast_eq_zero.mp hz.symm)
  let y := FinitePlace.embedding w.maximalIdeal z
  have hy : y ≠ 0 := (map_ne_zero _).mpr hz0
  have hy2 : y^2 = (q : completionAt K w) := by rw [← map_pow,hz,map_ratCast]
  haveI : Fact (residueChar w).Prime := ⟨residueChar_prime w⟩
  obtain ⟨n,hn,_⟩ := LocalConstruct.exists_pow_eq_zpow_mul (w := w) (p := residueChar w)
    rfl hy (dvd_refl _)
  have hv := ordp_pow' w y 2
  rw [hy2,ordp_ratCast] at hv
  have heq : (ramIdx K w : ℤ) * padicValRat (residueChar w) q = 2*n := by
    exact_mod_cast (show (ramIdx K w : ℝ) * (padicValRat (residueChar w) q : ℝ) = 2*(n:ℝ) by
      rw [hn,hv]; ring)
  have hd := (show Prime (2:ℤ) by norm_num).dvd_mul.mp (show (2:ℤ) ∣ _ from ⟨n,heq⟩)
  rcases hd with h|h
  · exact_mod_cast h
  · obtain ⟨k,hk⟩ := ho
    omega

/-- A rational j-invariant identifies the integral local height, at good as well
as multiplicative places, with the ordinary rational pole order times ramification. -/
theorem localData_hv_of_rational_j (P : CurveProviders) (x : Pt) (j : ℚ)
    (hj : (P.curve x).E.j = (j : (P.curve x).F)) (w : FinitePlace (P.curve x).F) :
    ((P.localData x).hv w : ℝ) =
      ramIdx (P.curve x).F w * max 0 (-(padicValRat (residueChar w) j : ℝ)) := by
  classical
  let p := residueChar w
  let F := (P.curve x).F
  have hcast : FinitePlace.embedding w.maximalIdeal (P.curve x).E.j = (j : completionAt F w) := by
    rw [hj]
    exact map_ratCast (FinitePlace.embedding w.maximalIdeal) j
  have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt)
  have hd : 0 < (localDeg F w : ℝ) * Real.log p :=
    mul_pos (by exact_mod_cast LocalConstruct.localDeg_pos w) hlog
  have hv := ordp_ratCast F w j
  change -Real.log ‖(j : completionAt F w)‖ / (localDeg F w * Real.log p) =
    (padicValRat p j : ℝ) at hv
  have he := (div_eq_iff hd.ne').mp hv
  have hjlog : Real.log (w (P.curve x).E.j) =
      -(padicValRat p j : ℝ) * (localDeg F w * Real.log p) := by
    rw [← FinitePlace.norm_embedding_eq, hcast]
    linarith only [he]
  have hpl : log⁺ (w (P.curve x).E.j) =
      (max 0 (-(padicValRat p j : ℝ))) * (localDeg F w * Real.log p) := by
    rw [Real.posLog,hjlog,max_mul_of_nonneg _ _ hd.le,zero_mul]
  have hlocal : ((P.localData x).hv w : ℝ) * inertDeg F w * Real.log p = log⁺ (w (P.curve x).E.j) := by
    change ((if h : w ∈ (P.curve x).badAll then (P.tate x).qOrder w h else 0 : ℕ) : ℝ) * _ * _ = _
    by_cases hw : w ∈ (P.curve x).badAll
    · rw [dif_pos hw,posLog_j_eq_of_mem_badAll P x hw]
    · rw [dif_neg hw,posLog_j_eq_zero_of_not_mem_badAll P x hw,Nat.cast_zero,zero_mul,zero_mul]
  have hl := hlocal.trans hpl
  rw [localDeg,Nat.cast_mul] at hl
  have hf : 0 < (inertDeg F w : ℝ) * Real.log p := mul_pos (by exact_mod_cast inertDeg_pos' w) hlog
  apply mul_right_cancel₀ hf.ne'
  calc _ = ((P.localData x).hv w : ℝ) * inertDeg F w * Real.log p := by ring
       _ = _ := hl
       _ = _ := by ring

variable (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
local notation "x" => triplePoint a b ha hb
include hab

/-- The local Tate order, extended by zero to places of good reduction, is twice
the prime multiplicity of the triple times the absolute ramification index. -/
theorem localData_hv_triplePoint (w : FinitePlace (P.curve x).F) (h2 : residueChar w ≠ 2) :
    (P.localData x).hv w =
      ramIdx (P.curve x).F w * (2 * padicValNat (residueChar w) (a*b*(a+b))) := by
  letI := legendre_isElliptic_triple a b ha hb
  let j := (legendre ((a:ℚ)/(a+b))).j
  have he := localData_hv_of_rational_j P x j (triplePoint_curve_j_cast P ha hb) w
  have h := legendre_j_poleOrder_odd (residueChar_prime w) h2 ha hb hab
  change max 0 (-padicValRat (residueChar w) j) = 2 * (padicValNat (residueChar w) (a*b*(a+b)) : ℤ) at h
  have hh : max 0 (-(padicValRat (residueChar w) j : ℝ)) =
      2 * (padicValNat (residueChar w) (a*b*(a+b)) : ℝ) := by
    simpa only [Int.cast_max,Int.cast_zero,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ℝ)) h
  rw [hh] at he
  exact_mod_cast he

/-- The odd bad places are complete fibers over the odd prime factors of
the triple, before any auxiliary prime is chosen. -/
theorem mem_oddTatePlaces_triplePoint (w : FinitePlace (P.curve x).F) :
    w ∈ oddTatePlaces P x ↔ residueChar w ∈ (a*b*(a+b)).primeFactors.erase 2 := by
  classical
  rw [oddTatePlaces,Finset.mem_filter,Finset.mem_erase]
  by_cases h2 : residueChar w = 2
  · simp [h2]
  have hpos : w ∈ (P.localData x).bad ↔ 0 < (P.localData x).hv w := by
    refine ⟨fun hw => (P.localData x).one_le_hv _ hw,fun hv => ?_⟩
    by_contra hn
    have hnot := mt (mem_localData_bad_iff P x w).mpr hn
    change 0 < (if h : w ∈ (P.curve x).badAll then (P.tate x).qOrder w h else 0 : ℕ) at hv
    simp [hnot] at hv
  have hn : a*b*(a+b) ≠ 0 := by positivity
  have he : 0 < ramIdx (P.curve x).F w := ramIdx_pos' w
  change (w ∈ (P.localData x).bad ∧ _) ↔ _
  simp only [h2,ne_eq,not_false_eq_true,and_true,true_and]
  apply hpos.trans
  rw [localData_hv_triplePoint P ha hb hab w h2,Nat.mem_primeFactors]
  have hz := @padicValNat.eq_zero_iff (residueChar w) (a*b*(a+b))
  simp only [(residueChar_prime w).ne_one, hn, false_or] at hz
  simp [he,residueChar_prime,hn]
  omega

/-- On every primitive positive rational triple the signed tripod balance is
twice the integer prime-factor balance, at every real scale. -/
theorem tripodPoleBalance_triplePoint (u : ℝ) :
    tripodPoleBalance P x u = 2 * tripleShellBalance a b u := by
  classical
  let S := (a*b*(a+b)).primeFactors.erase 2
  let g (p : ℕ) := (padicValNat p (a*b*(a+b)):ℝ) * Real.log p -
      3 * max (Real.log p) (Real.log u-Real.log 2)
  have hpr (p : ℕ) (hp : p ∈ S) : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  change (∑ w ∈ oddTatePlaces P x, tatePoleTerm P x u w) = 2 * ∑ p ∈ S, g p
  rw [← weighted_sum_over_primes (oddTatePlaces P x) S hpr (mem_oddTatePlaces_triplePoint P ha hb hab),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have h2 := (Finset.mem_erase.mp ((mem_oddTatePlaces_triplePoint P ha hb hab w).mp hw)).1
  have he : (ramIdx (P.curve x).F w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  rw [tatePoleTerm,localData_hv_triplePoint P ha hb hab w h2]
  dsimp only [g]
  push_cast
  field_simp
  ring

end MochizukiABC
