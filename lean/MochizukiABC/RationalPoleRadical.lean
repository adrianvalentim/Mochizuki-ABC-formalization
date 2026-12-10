import MochizukiABC.RationalThreePoint
import MochizukiABC.RationalAdmissibility
import MochizukiABC.CofiniteAdmissibility
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! A single integer criterion excludes a negative signed hull for rational
j, simultaneously for all auxiliary primes, markings, and fields. -/

namespace MochizukiABC

open Iut NumberField Iut.LocalTheory Iut.WallEquiv
open scoped Classical

theorem rationalPoleOrder_eq_den_factorization (q : ℚ) (p : Nat.Primes) :
    rationalPoleOrder q p = q.den.factorization p := by
  rw [rationalPoleOrder,padicValRat_def,q.den.factorization_def p.2]
  change (-(↑(padicValNat p q.num.natAbs) - (padicValNat p q.den : ℤ))).toNat = _
  by_cases h : (p:ℕ) ∣ q.den
  · have hn : ¬ (p:ℕ) ∣ q.num.natAbs := fun hp =>
      p.2.ne_one (Nat.eq_one_of_dvd_coprimes q.reduced hp h)
    rw [padicValNat.eq_zero_of_not_dvd hn]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd h]
    omega

private theorem rationalThreePointRadius_ge (q : ℚ) {ℓ : ℕ} (hl : 0 < ℓ) (p : Nat.Primes)
    (hv : 0 < rationalPoleOrder q p) :
    1 - (rationalPoleOrder q p : ℝ)/(3*ℓ) ≤ rationalThreePointRadius q ℓ p 0 := by
  let v := rationalPoleOrder q p
  let g := Nat.gcd (3*ℓ) v
  let d := torsionPoleIndex ℓ v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by positivity)
  have hd : 0 < d := torsionPoleIndex_pos hl _
  have he : d*g = 3*ℓ := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have he' : (d:ℝ)*g = 3*(ℓ:ℝ) := by exact_mod_cast he
  have hratio : (1:ℝ)/d = g/(3*ℓ) := by
    field_simp
    nlinarith
  apply le_trans _ (le_max_left _ _)
  simp only [Nat.cast_zero,add_zero,pow_zero]
  change 1-(v:ℝ)/(3*ℓ) ≤ 1-1/d
  rw [hratio]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast Nat.gcd_le_right (3*ℓ) hv)
    (by positivity)) _

/-- If the odd part of the reduced denominator of j is at most the sixth
power of its odd radical, the designated signed hull is positive even
before the (Ind2) gain. The field and the allowed marking are arbitrary. -/
theorem recovery_of_odd_denominator_radical (D : InitialThetaData.{0}) {q : ℚ}
    (hj : D.E.j = algebraMap ℚ D.F q) (hq : q ≠ 0) (hq' : q-1728 ≠ 0)
    (h : (∏ p ∈ q.den.primeFactors.erase 2, p^(q.den.factorization p)) ≤
      (∏ p ∈ q.den.primeFactors.erase 2, p)^6) :
    0 < D.rhsData.rhs - gap D ∧ SimultaneousInputVolume D := by
  let U := q.den.primeFactors.erase 2
  let T : Finset Nat.Primes := U.subtype Nat.Prime
  let L : ℝ := ∑ p ∈ T, Real.log p
  let V : ℝ := ∑ p ∈ T, (rationalPoleOrder q p:ℝ)*Real.log p
  let M : ℝ := ∑ p ∈ T, rationalThreePointRadius q D.ℓ p 0*Real.log p
  have hpr (p : ℕ) (hp : p ∈ U) := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hp0 (p : ℕ) (hp : p ∈ U) : (p:ℝ) ≠ 0 := by exact_mod_cast (hpr p hp).ne_zero
  have hpos (p : Nat.Primes) (hp : p ∈ T) : 0 < rationalPoleOrder q p := by
    rw [rationalPoleOrder_eq_den_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      simpa using (Finset.mem_erase.mp (Finset.mem_subtype.mp hp)).2))
  have hVL : V ≤ 6*L := by
    have hc : (∏ p ∈ U, (p:ℝ)^(q.den.factorization p)) ≤ (∏ p ∈ U, (p:ℝ))^6 := by
      have hr := (Nat.cast_le (α := ℝ)).mpr h
      simpa only [U,Nat.cast_pow,Nat.cast_prod] using hr
    have hp := Real.log_le_log (Finset.prod_pos (fun p hp => pow_pos (lt_of_le_of_ne (Nat.cast_nonneg _) (hp0 p hp).symm) _)) hc
    rw [Real.log_pow,Real.log_prod (fun p h => pow_ne_zero _ (hp0 p h)),Real.log_prod hp0] at hp
    simp_rw [Real.log_pow] at hp
    dsimp only [V,L,T]
    simp_rw [rationalPoleOrder_eq_den_factorization]
    rw (transparency := .all) [Finset.sum_subtype_of_mem (fun p : ℕ => (q.den.factorization p:ℝ)*Real.log p) hpr,
      Finset.sum_subtype_of_mem (fun p : ℕ => Real.log p) hpr]
    exact hp
  have hVM : L - V/(3*D.ℓ) ≤ M := by
    dsimp only [M,V,L]
    rw [Finset.sum_div,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hh := mul_le_mul_of_nonneg_right (rationalThreePointRadius_ge q (show 0 < D.ℓ from D.prime.ℓ_prime.pos) p (hpos p hp))
      (Real.log_natCast_nonneg (p:ℕ))
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have hcost : ∑ p ∈ T, (rationalPoleCost q D.ℓ p:ℝ)*Real.log p ≤ V := by
    apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    unfold rationalPoleCost
    split <;> simp
  have cover (p : Nat.Primes) (hp : 0 < rationalPoleOrder q p) (ho : (p:ℕ) ≠ 2) : p ∈ T := by
    rw [rationalPoleOrder_eq_den_factorization] at hp
    exact Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨ho,by
      simpa using (Finsupp.mem_support_iff.mpr hp.ne' : (p:ℕ) ∈ q.den.factorization.support)⟩)
  apply recovery_of_rational_threePoint D hj hq hq' T
    (fun p hp => (Finset.mem_erase.mp (Finset.mem_subtype.mp hp)).1) cover (fun _ => 0)
  change _ ≤ 3*((D.ℓ:ℝ)+5)*(Real.log 3+M)+_
  let l : ℝ := D.ℓ
  have hl : 5 ≤ l := by dsimp [l]; exact_mod_cast D.prime.five_le
  have hlpos : 0 < l := by linarith
  have hcoef : (l+1)/2 ≤ 3*(l+5)*(1/6-1/(3*l)) := by
    field_simp
    linarith
  have hvpos : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hmass : (1/6-1/(3*l))*V ≤ M := by
    change L - V/(3*l) ≤ M at hVM
    simp only [div_eq_mul_inv] at hVM ⊢
    linarith only [hVL,hVM]
  change (l+1)*(_/2) ≤ 3*(l+5)*(Real.log 3+M)+3*(l+1)/2*Real.log 2
  calc
    _ ≤ (l+1)/2 * V := by
      rw [show (l+1)*((∑ p ∈ T, (rationalPoleCost q D.ℓ p:ℝ)*Real.log p)/2) =
        (l+1)/2*(∑ p ∈ T, (rationalPoleCost q D.ℓ p:ℝ)*Real.log p) by ring]
      exact mul_le_mul_of_nonneg_left hcost (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hvpos
    _ = 3*(l+5)*((1/6-1/(3*l))*V) := mul_assoc ..
    _ ≤ 3*(l+5)*M := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ ≤ _ := by
      have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith only [mul_nonneg (show 0 ≤ 3*(l+5) by positivity) h3,
        mul_nonneg (show 0 ≤ 3*(l+1)/2 by positivity) h2]

/-- A squarefree odd divisor m of the denominator pays the global cost
once the whole denominator is at most m⁶. -/
theorem recovery_of_squarefree_denominator_divisor (D : InitialThetaData.{0}) {q : ℚ}
    (hj : D.E.j = algebraMap ℚ D.F q) (hq : q ≠ 0) (hq' : q-1728 ≠ 0)
    {m : ℕ} (hsq : Squarefree m) (ho : ¬ 2 ∣ m) (hd : m ∣ q.den) (hb : q.den ≤ m^6) :
    0 < D.rhsData.rhs - gap D ∧ SimultaneousInputVolume D := by
  apply recovery_of_odd_denominator_radical D hj hq hq'
  let U := q.den.primeFactors.erase 2
  have hsub : m.primeFactors ⊆ U := by
    intro p hp
    apply Finset.mem_erase.mpr
    exact ⟨fun he => ho (he ▸ Nat.dvd_of_mem_primeFactors hp), Nat.primeFactors_mono hd q.den_ne_zero hp⟩
  have hs : m ≤ ∏ p ∈ U, p := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_le_prod_of_subset_of_one_le hsub (fun p _ => Nat.zero_le p) (fun p hp _ =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).one_le)
  have hden := Nat.prod_primeFactors_pow_factorization q.den_ne_zero
  calc
    _ ≤ ∏ p ∈ q.den.primeFactors, p^(q.den.factorization p) :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.erase_subset ..) (fun _ _ => Nat.zero_le _)
        (fun p h _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors h).pos)
    _ = q.den := hden.symm
    _ ≤ _ := hb.trans (Nat.pow_le_pow_left hs 6)

/-- One odd prime at least as large as the sixth root of the denominator
already certifies the comparison, even when that prime is unmarked. -/
theorem recovery_of_large_denominator_prime (D : InitialThetaData.{0}) {q : ℚ}
    (hj : D.E.j = algebraMap ℚ D.F q) (hq : q ≠ 0) (hq' : q-1728 ≠ 0)
    {P : ℕ} (hp : P.Prime) (ho : P ≠ 2) (hd : P ∣ q.den) (hb : q.den ≤ P^6) :
    0 < D.rhsData.rhs - gap D ∧ SimultaneousInputVolume D := by
  exact recovery_of_squarefree_denominator_divisor D hj hq hq' hp.squarefree
    (fun h => ho ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm) hd hb

/-- Keeping any prescribed 43-adic depth, one can choose arbitrarily
large prime discriminant factors. The second factor of N is 1 modulo
432 times the original 43-power, so the local root conditions persist. -/
theorem exists_marked43_prime_factor (t H : ℕ) :
    let b := 43^(6*(7*t+1))
    ∃ u P : ℕ, H < P ∧ P.Prime ∧ P+1 = 432*b*(1+432*b*u) := by
  intro b
  let A := 432*b
  have hb : 0 < b := by dsimp [b]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : (A-1).Coprime (A^2) := (Nat.coprime_self_sub_left hA).mpr (Nat.coprime_one_left A) |>.pow_right _
  obtain ⟨P,hP,hprime,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (max H A) (pow_ne_zero 2 hA.ne') hc
  have hAP := (le_max_right H A).trans hP.le
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : A-1 ≤ P)).mp hmod.symm
  refine ⟨u,P,(le_max_left H A).trans_lt hP,hprime,?_⟩
  change P+1 = A*(1+A*u)
  rw [show A*(1+A*u) = A + A^2*u by ring]
  omega

/-- When 432N-1 is prime, the global comparison on the curve with
j = -1/(NP) holds for every initial datum realizing this invariant. -/
theorem recovery_of_marked43_prime_factor (N P : ℕ) (hp : P.Prime) (hN : P+1 = 432*N)
    (D : InitialThetaData.{0}) (hj : D.E.j = algebraMap ℚ D.F (-((N*P:ℕ):ℚ)⁻¹)) :
    0 < D.rhsData.rhs - gap D ∧ SimultaneousInputVolume D := by
  have hn : 0 < N := by omega
  have hNP : 0 < N*P := Nat.mul_pos hn hp.pos
  have hneg : -((N*P:ℕ):ℚ)⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr (by exact_mod_cast hNP))
  have hden : (-((N*P:ℕ):ℚ)⁻¹).den = N*P := by
    rw [Rat.den_neg_eq_den,Rat.den_inv_of_ne_zero (by exact_mod_cast hNP.ne'),Rat.num_natCast]
    rfl
  apply recovery_of_large_denominator_prime D hj hneg.ne (by linarith) hp (by omega)
  · rw [hden]
    exact dvd_mul_left P N
  · rw [hden]
    have hle : N ≤ P := by omega
    calc N*P ≤ P^2 := by simpa [pow_two] using Nat.mul_le_mul_right P hle
         _ ≤ _ := Nat.pow_le_pow_right hp.pos (by decide)

open Iut.Tripod Polynomial in
private theorem exists_legendre_parameter (q : ℚ) : ∃ x : Pt, legendreJ x.1 = (q:Qbar) := by
  let f : Qbar[X] := 256*(X^2-X+1)^3-C (q:Qbar)*X^2*(X-1)^2
  have hdeg : f.degree = 6 := by dsimp only [f]; compute_degree!
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f (by rw [hdeg]; decide)
  have h : 256*(z^2-z+1)^3-(q:Qbar)*z^2*(z-1)^2 = 0 := by
    simpa [Polynomial.IsRoot,f] using hz
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at h
  have hz1 : z ≠ 1 := by rintro rfl; norm_num at h
  refine ⟨⟨z,hz0,hz1⟩,(div_eq_iff (mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (sub_ne_zero.mpr hz1)))).mpr ?_⟩
  linear_combination h

open Iut.Tripod in
/-- Outside the four exceptional core values, an odd denominator prime
suffices to realize a rational j at all sufficiently large primes. -/
theorem initialThetaData_of_rational_pole {q : ℚ} (hq : q ∉ AffOrbicurve.excJ) (p : Nat.Primes)
    (ho : (p:ℕ) ≠ 2) (hd : (p:ℕ) ∣ q.den) :
    ∃ L : ℕ, ∀ ℓ ≥ L, ℓ.Prime →
      ∃ D : InitialThetaData.{0}, D.ℓ = ℓ ∧ D.E.j = algebraMap ℚ D.F q := by
  obtain ⟨x,hx⟩ := exists_legendre_parameter q
  let P := tripodProviders
  have hj : (P.curve x).E.j = (q:(P.curve x).F) := by
    rw [curve_j_eq_legendreJ]
    change legendreJ (gen' x.1) = (q : fieldOf' x.1)
    apply (algebraMap (fieldOf' x.1) Qbar).injective
    simpa [map_legendreJ] using hx
  have hcore : OrbicurveDataSection.HasCoreUniversally (P.curve x).F (P.curve x).E := by
    apply Anabelian.hasCoreUniversally_of_j
    intro c hc he
    rw [hj] at he
    have hqc : q = c := (algebraMap ℚ (P.curve x).F).injective he
    exact hq (hqc ▸ hc)
  obtain ⟨w,hw⟩ := exists_finitePlace_over (P.curve x).F p.2
  have hm : (p:ℕ) ∈ q.den.primeFactors := Nat.mem_primeFactors.mpr ⟨p.2,hd,q.den_ne_zero⟩
  have hvpos : 0 < rationalPoleOrder q p := by
    rw [rationalPoleOrder_eq_den_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa using hm))
  have hneg : padicValRat (residueChar w) q < 0 := by rw [hw]; change 0 < (-padicValRat p q).toNat at hvpos; omega
  have he : (0:ℝ) < ramIdx (P.curve x).F w := by exact_mod_cast ramIdx_pos' w
  have hpos : (0:ℝ) < -(padicValRat (residueChar w) q : ℝ) := by exact_mod_cast neg_pos.mpr hneg
  have ht := (localData_hv_of_rational_j P x q hj w).symm ▸ mul_pos he ((le_max_right 0 _).trans_lt' hpos)
  have hbad : w ∈ (P.curve x).badAll := by
    by_contra h
    change 0 < ((if h : w ∈ (P.curve x).badAll then (P.tate x).qOrder w h else 0 : ℕ):ℝ) at ht
    simp [h] at ht
  obtain ⟨L,hL⟩ := admissibleLegendrePrime_eventually_of_bad_core x ⟨w,hbad,hw ▸ ho⟩ hcore
  refine ⟨L,fun ℓ hℓ hp => ?_⟩
  let A := (hL ℓ hℓ hp).1
  exact ⟨thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core,rfl,hj⟩

/-- Negative rational invariants automatically avoid the exceptional core values. -/
theorem initialThetaData_of_negative_rational_pole {q : ℚ} (hq : q < 0) (p : Nat.Primes)
    (ho : (p:ℕ) ≠ 2) (hd : (p:ℕ) ∣ q.den) :
    ∃ L : ℕ, ∀ ℓ ≥ L, ℓ.Prime →
      ∃ D : InitialThetaData.{0}, D.ℓ = ℓ ∧ D.E.j = algebraMap ℚ D.F q := by
  apply initialThetaData_of_rational_pole _ p ho hd
  intro hc
  simp only [AffOrbicurve.excJ,Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> norm_num at hq

/-- The prime progression yields actual initial data with positive signed
hull at all sufficiently large auxiliary primes for each chosen curve. -/
theorem exists_marked43_global_recovery (t H : ℕ) :
    let b := 43^(6*(7*t+1))
    ∃ u P : ℕ, H < P ∧ P.Prime ∧ P+1 = 432*b*(1+432*b*u) ∧
      let N := b*(1+432*b*u)
      ∃ L : ℕ, ∀ ℓ ≥ L, ℓ.Prime → ∃ D : InitialThetaData.{0},
        D.ℓ = ℓ ∧ D.E.j = algebraMap ℚ D.F (-((N*P:ℕ):ℚ)⁻¹) ∧
        0 < D.rhsData.rhs - gap D ∧ SimultaneousInputVolume D := by
  intro b
  obtain ⟨u,P,hH,hp,h⟩ := exists_marked43_prime_factor t H
  refine ⟨u,P,hH,hp,h,?_⟩
  intro N
  have hN : P+1 = 432*N := h.trans (mul_assoc ..)
  have hNP : 0 < N*P := Nat.mul_pos (by omega) hp.pos
  let q : ℚ := -((N*P:ℕ):ℚ)⁻¹
  have hneg : q < 0 := neg_lt_zero.mpr (inv_pos.mpr (by exact_mod_cast hNP))
  have hd : P ∣ q.den := by
    dsimp only [q]
    rw [Rat.den_neg_eq_den,Rat.den_inv_of_ne_zero (by exact_mod_cast hNP.ne'),Rat.num_natCast]
    exact dvd_mul_left P N
  obtain ⟨L,hL⟩ := initialThetaData_of_negative_rational_pole hneg ⟨P,hp⟩ (by change P ≠ 2; omega) hd
  refine ⟨L,fun ℓ hℓ hprime => ?_⟩
  obtain ⟨D,hl,hj⟩ := hL ℓ hℓ hprime
  exact ⟨D,hl,hj,recovery_of_marked43_prime_factor N P hp hN D hj⟩

end MochizukiABC
