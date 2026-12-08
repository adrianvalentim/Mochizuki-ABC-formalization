import MochizukiABC.PrimePowerFamily
import MochizukiABC.RationalShellBalance

namespace MochizukiABC

open Iut Iut.Tripod UniqueFactorizationMonoid

/-- A prime sum gives the three exact comparisons at every admissible prime,
including an auxiliary prime equal to the sum. -/
theorem rationalExact_of_prime_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : (a+b).Prime) {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime (triplePoint a b ha hb) hp) :
    let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
  have h7 := A.seven
  by_cases hsmall : a+b ≤ ℓ
  · apply rationalThetaData_exact_of_sum_le_aux_cube tripodProviders ha hb hab
    calc 8*(a+b) ≤ 8*ℓ := Nat.mul_le_mul_left _ hsmall
         _ ≤ ℓ^2*ℓ := Nat.mul_le_mul_right _ (by nlinarith only [Nat.pow_le_pow_left h7 2])
         _ = _ := by ring
  have hq := rationalThetaData_tate_le_of_prime_sum tripodProviders ha hb hab hp A.seven A.sl2
    A.nondiv A.bad A.core hc (by omega) (by omega)
  change D.qPilot.logQ ≤ 6*D.logConductorDeg at hq
  have hl : (7:ℝ) ≤ ℓ := by exact_mod_cast h7
  have hl0 : (0:ℝ) < ℓ := by linarith
  have hk : 0 ≤ (ℓ:ℝ)+1-12/ℓ := by
    rw [le_sub_iff_add_le,zero_add,div_le_iff₀ hl0]
    nlinarith
  have hcoef : (ℓ:ℝ)+1-12/ℓ ≤ ((ℓ:ℝ)+5)*(1-(ℓ:ℝ)⁻¹) := by field_simp; linarith
  have hm := primeShellMass_ge_logConductorDeg D
  change (1-(ℓ:ℝ)⁻¹)*D.logConductorDeg ≤ _ at hm
  apply exactComparison_of_finite_gaussian
  change (((ℓ:ℝ)+1-12/ℓ)*D.qPilot.logQ)/24 ≤ ((ℓ:ℝ)+5)/4 * _
  linarith only [mul_le_mul_of_nonneg_left hq hk,
    mul_le_mul_of_nonneg_right hcoef D.logConductorDeg_nonneg,
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (ℓ:ℝ)+5)]

private theorem signed_balance_of_two_odd_primes {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : (a+b).Prime) (hc2 : a+b ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpc : p < a+b) (hpa : p ∣ a) :
    tripleShellBalance a b 1 ≤ -3*Real.log p := by
  classical
  let c := a+b
  let N := a*b*c
  have hN : N ≠ 0 := by dsimp only [N,c]; positivity
  have htwo : 2 ∈ N.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two,?_,hN⟩
    by_cases h : 2 ∣ a
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    by_cases k : 2 ∣ b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right k _) _
    exact dvd_mul_of_dvd_right (show 2 ∣ c by dsimp only [c]; omega) _
  have hsub : ({2,p,c} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    · exact htwo
    · exact Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa _) _,hN⟩
    · exact Nat.mem_primeFactors.mpr ⟨hc,dvd_mul_left _ _,hN⟩
  have hrad : 2*p*c ≤ radical N := by
    rw [Nat.radical_eq_prod_primeFactors]
    have h := Finset.prod_le_prod_of_subset_of_one_le' (f:=id) hsub
      (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le)
    have hne : c ≠ 2 := hc2
    have hpne : p ≠ c := hpc.ne
    simpa [Finset.prod_insert, hpne,hne.symm,hp2.symm,mul_assoc] using h
  have hn3 : N ≤ c^3 := calc
    N ≤ c*c*c := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    _ = _ := by ring
  have hc0 : 0 < (c:ℝ) := by dsimp only [c]; positivity
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h₁ := Real.log_le_log hn0 (show (N:ℝ) ≤ (c:ℝ)^3 by exact_mod_cast hn3)
  have h₂ := Real.log_le_log (show (0:ℝ) < 2*(p:ℝ)*c by positivity)
    (show (2:ℝ)*p*c ≤ (radical N : ℕ) by exact_mod_cast hrad)
  rw [Real.log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [Real.log_mul (by positivity) hc0.ne',Real.log_mul (by norm_num) hp0.ne'] at h₂
  rw [tripleShellBalance_one ha hb]
  change Real.log N - 3*Real.log (radical N : ℕ) - ((padicValNat 2 N : ℝ)-3)*Real.log 2 ≤ _
  linarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg (padicValNat 2 N))
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

/-- In one compact rational family an individual prime contributes at least
h/12 to the signed balance, while the full sum is at most −h/20. This holds
at every scale up to exp(h/60). The family admits genuine exact comparisons
at every admissible prime and the usual selection window is nonempty. -/
theorem unbounded_prime_power_cancellation (H : ℝ) :
    ∃ (p a b : ℕ) (ha : 0 < a) (hb : 0 < b), p.Prime ∧ p^8 ∣ a ∧ a.Coprime b ∧ (a+b).Prime ∧
      let x := triplePoint a b ha hb
      let h := tripodProviders.h x
      x ∈ QuadraticLegendre.compact.set ∧ H < h ∧
      (∀ u : ℝ, 0 < u → u ≤ Real.exp (h/60) →
        h/12 ≤ (padicValNat p (a*b*(a+b)) : ℝ)*Real.log p -
          3*max (Real.log p) (Real.log u-Real.log 2) ∧ tripleShellBalance a b u ≤ -h/20) ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
        HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  obtain ⟨p,a,b,ha,hb,hp,h11,hdiv,_,hab,hc,hlo,hhi,hK,_,hh,_,hhc,hs,_⟩ :=
    unbounded_primePower_legendre_comparisons 1 H
  let x := triplePoint a b ha hb
  let h := tripodProviders.h x
  have hple : p ≤ p^8 := by simpa using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 8)
  have hpc : p < a+b := by omega
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hc0 : (0:ℝ) < (a:ℝ)+b := by positivity
  have hc10 : a+b ≤ p^10 := hhi.trans (by
    calc 20*p^8 ≤ p^2*p^8 := Nat.mul_le_mul_right _ (by nlinarith only [Nat.pow_le_pow_left h11 2])
         _ = _ := by ring)
  have hlog := Real.log_le_log hc0 (show (a:ℝ)+b ≤ (p:ℝ)^10 by exact_mod_cast hc10)
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hhlog : h ≤ 60*Real.log p := by linarith only [hhc,hlog]
  have hv : 8 ≤ padicValNat p (a*b*(a+b)) :=
    (padicValNat_dvd_iff_le_of_ne_one hp.ne_one (by positivity)).mp
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _)
  have hsum := signed_balance_of_two_odd_primes ha hb hc (by omega) hp (by omega) hpc
    ((dvd_pow_self p (by decide : 8 ≠ 0)).trans hdiv)
  refine ⟨p,a,b,ha,hb,hp,hdiv,hab,hc,hK,hh,?_,hs,fun _ _ A => rationalExact_of_prime_sum ha hb hab hc A⟩
  intro u hu hu'
  have hul := Real.log_le_log hu hu'
  rw [Real.log_exp] at hul
  rw [max_eq_left (show Real.log u-Real.log 2 ≤ Real.log p by
    linarith only [hul, hhlog, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])]
  constructor
  · have hv' : (8:ℝ) ≤ padicValNat p (a*b*(a+b)) := by exact_mod_cast hv
    linarith only [hhlog,mul_le_mul_of_nonneg_right hv' (Real.log_natCast_nonneg p)]
  · linarith only [tripleShellBalance_le_one a b u,hsum,hhlog]

end MochizukiABC
