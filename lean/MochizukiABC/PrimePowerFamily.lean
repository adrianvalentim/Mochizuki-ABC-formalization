import MochizukiABC.PrimeFamily
import Mathlib.NumberTheory.Bertrand

namespace MochizukiABC

open Iut Iut.Tripod NumberField

/-- Every prime at least 11 occurs to at least the eighth power in a coprime
triple with prime sum. Both summands are at least a quarter of the sum, and
the even summand has 2-adic valuation one. -/
theorem exists_primePower_triple {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ (a+b).Prime ∧
      10*p^8 < a+b ∧ a+b ≤ 20*p^8 ∧ p^8 ∣ a ∧ (a=5*p^8 ∨ a=7*p^8) ∧
      Odd a ∧ Odd m ∧ b = 2*m ∧ a+b ≤ 4*a ∧ a+b ≤ 4*b := by
  let r := p^8
  have hr : 0 < r := pow_pos hp.pos _
  have ho : Odd r := (hp.odd_of_ne_two (by omega)).pow
  obtain ⟨c,hc,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (10*r) (by omega)
  have hco := hc.odd_of_ne_two (by omega)
  let a := if (c-5*r)%4 = 2 then 5*r else 7*r
  let b := c-a
  have ha' : a=5*r ∨ a=7*r := by dsimp [a]; split <;> simp
  have ha : 0 < a := by omega
  have hb : 0 < b := by dsimp [b]; omega
  have hab : a+b=c := by dsimp [b]; omega
  have hcop : a.Coprime c := (hc.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ha (by omega))).symm
  have hac : a.Coprime (b+a) := by rwa [Nat.add_comm, hab]
  have hmod : b%4=2 := by
    obtain ⟨u,hu⟩ := ho
    obtain ⟨v,hv⟩ := hco
    dsimp [b,a]
    split <;> omega
  have hao : Odd a := by
    rcases ha' with h | h
    · rw [h]; exact (by decide : Odd 5).mul ho
    · rw [h]; exact (by decide : Odd 7).mul ho
  have hd : r ∣ a := by rcases ha' with h | h <;> rw [h] <;> simp
  exact ⟨a,b,2*(b/4)+1,ha,hb,Nat.coprime_add_self_right.mp hac,hab ▸ hc,
    hab ▸ hlo,by omega,hd,ha',hao,⟨_,rfl⟩,by omega,by omega,by omega⟩


/-- On these rational points a prime occurring to the eighth power
in the numerator can exceed any fixed multiple of the fourth power of every auxiliary
prime in the selection window. Each selected prime still yields the exact
designated-label comparison. -/
theorem unbounded_primePower_legendre_comparisons (C : ℕ) (H : ℝ) :
    ∃ (p a b : ℕ) (ha : 0 < a) (hb : 0 < b), p.Prime ∧ 11 ≤ p ∧ p^8 ∣ a ∧
      (a=5*p^8 ∨ a=7*p^8) ∧ a.Coprime b ∧ (a+b).Prime ∧
      10*p^8 < a+b ∧ a+b ≤ 20*p^8 ∧
      let x := triplePoint a b ha hb
      x ∈ QuadraticLegendre.compact.set ∧ deg x.1 = 1 ∧ H < tripodProviders.h x ∧
        2*Real.log ((a : ℝ)+b) ≤ tripodProviders.h x ∧
        tripodProviders.h x ≤ 6*Real.log ((a : ℝ)+b) ∧
        (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
        ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
          C*ℓ^4+2 ≤ p ∧ ℓ < p ∧ ∃ (A : AdmissibleLegendrePrime x s.prime),
            Corollary312Variant (concreteVariantData (thetaDataOf tripodProviders x s.prime
              A.seven A.sl2 A.nondiv A.bad A.core)) := by
  let K := QuadraticLegendre.compact
  let P := tripodProviders
  obtain ⟨Hs, select⟩ := exists_selectedPrime_eventually K 1
  obtain ⟨Ha, admitPrime⟩ := selectedPrimeAdmissible_eventually K 1
  let M : ℕ := C+2
  obtain ⟨Hl, small⟩ := selectedPrime_log_sublinear (δ := deltaBound 1)
    (by unfold deltaBound; positivity) (show (0 : ℝ) < 1/1000 by norm_num) (Real.log M)
  let B := max (max H Hs) (max Ha Hl)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (B/2))
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes (max 11 N)
  have hp11 := (le_max_left _ _).trans hpN
  obtain ⟨a,b,m,ha,hb,hcop,hc,hpc,hcp,hd,hmult,hao,hmo,hbm,hca,hcb⟩ :=
    exists_primePower_triple hp hp11
  let x := triplePoint a b ha hb
  have hdeg : deg x.1 = 1 := deg_ratPt _ _
  have hx : x ∈ K.set := by
    constructor
    · intro v hv
      exact triplePoint_dyadic_bound ha hb hao hmo hbm v (by simpa [K,QuadraticLegendre.compact] using hv)
    · exact balanced_archimedean ha hb hca hcb
  have hx' : x ∈ K.set ∩ ptLE 1 := ⟨hx,hdeg.le⟩
  have hpp : p ≤ p^8 := by simpa using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 8)
  have hpc' : p < a+b := by omega
  have htwo : a+b ≠ 2 := by omega
  have hlo := triplePoint_height_ge_prime_sum P ha hb hcop hc htwo
  have hhi := triplePoint_height_le P ha hb
  change 2*Real.log ((a : ℝ)+b) ≤ P.h x at hlo
  change P.h x ≤ 6*Real.log ((a : ℝ)+b) at hhi
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : B/2 < Real.log p := (Real.lt_log_iff_exp_lt hp0).mpr
    (hN.trans_le (by exact_mod_cast (le_max_right _ _).trans hpN))
  have hlogc := Real.log_le_log hp0 (show (p : ℝ) ≤ (a : ℝ)+b by exact_mod_cast hpc'.le)
  have hB : B < P.h x := by linarith only [hlog,hlogc,hlo]
  have hH : H < P.h x := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hB
  have hs : Hs < P.h x := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hB
  have hadm : Ha < P.h x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hB
  have hl : Hl < P.h x := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hB
  have hpc10 : a+b ≤ p^10 := by
    calc
      a+b ≤ 20*p^8 := hcp
      _ ≤ p^2*p^8 := Nat.mul_le_mul_right _ (by nlinarith only [hp11, Nat.pow_le_pow_left hp11 2])
      _ = p^10 := by ring
  have hlc := Real.log_le_log (show (0 : ℝ) < (a : ℝ)+b by positivity)
    (show (a : ℝ)+b ≤ (p : ℝ)^10 by exact_mod_cast hpc10)
  rw [Real.log_pow] at hlc
  refine ⟨p,a,b,ha,hb,hp,hp11,hd,hmult,hcop,hc,hpc,hcp,hx,hdeg,hH,hlo,hhi,select x hx' hs,?_⟩
  intro ℓ s
  let A := admitPrime x hx' hadm ℓ s
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast s.prime.pos
  have hwin := small (P.h x) hl ℓ hℓ s.upper
  have hℓlog := Real.log_le_log hℓ (show (ℓ : ℝ) ≤ 2*ℓ by linarith)
  have hp1 := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hM0 : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMlog := Real.log_nonneg (show 1 ≤ (M : ℝ) by exact_mod_cast hM)
  have hsep : M*ℓ^4 < p := by
    have hlt : Real.log ((M : ℝ)*(ℓ : ℝ)^4) < Real.log p := by
      rw [Real.log_mul hM0.ne' (pow_ne_zero _ hℓ.ne'), Real.log_pow]
      norm_num only [Nat.cast_ofNat] at hlc ⊢
      linarith only [hwin,hℓlog,hMlog,hhi,hlc,hp1]
    exact_mod_cast (Real.log_lt_log_iff (by positivity) hp0).mp hlt
  have hpow : ℓ ≤ ℓ^4 := by simpa using Nat.pow_le_pow_right s.prime.pos (by decide : 1 ≤ 4)
  have hℓp : ℓ < p := (hpow.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < M))).trans_lt hsep
  have hC : C*ℓ^4+2 ≤ p := by
    dsimp only [M] at hsep
    rw [Nat.add_mul] at hsep
    have := s.prime.pos
    omega
  exact ⟨hC,hℓp,A,rationalThetaData_variant_of_prime_sum P ha hb hcop s.prime A.seven A.sl2 A.nondiv
    A.bad A.core hc htwo (ne_of_gt (hℓp.trans hpc'))⟩

end MochizukiABC
