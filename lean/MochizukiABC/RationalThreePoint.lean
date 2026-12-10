import MochizukiABC.IntegralModuliShell
import MochizukiABC.RationalPilotDivisor

/-! # Rational evaluation of the three-point test and a worked good-reduction fiber -/
namespace MochizukiABC

open Iut NumberField Iut.LocalTheory WithZero
open scoped Classical WithZero Valued

def rationalPoleOrder (q : ℚ) (p : ℕ) := (-padicValRat p q).toNat

def rationalPoleCost (q : ℚ) (ℓ p : ℕ) : ℕ :=
  if p ≠ 2 ∧ p ≠ ℓ ∧ ¬ ℓ ∣ rationalPoleOrder q p then rationalPoleOrder q p else 0

noncomputable def rationalThreePointRadius (q : ℚ) (ℓ p j : ℕ) : ℝ :=
  max (1+(j:ℝ)-(p:ℝ)^j/torsionPoleIndex ℓ (rationalPoleOrder q p))
    (if 5 ≤ p ∧ 0 ≤ padicValRat p q then
      if ¬ (3:ℤ) ∣ padicValRat p q then 2/3 else
      if ¬ (2:ℤ) ∣ padicValRat p (q-1728) then 1/2 else 0
     else 0)

private theorem rational_moduli_values (D : InitialThetaData.{0}) {q : ℚ}
    (hj : D.E.j = algebraMap ℚ D.F q) (hq : q ≠ 0) (hq' : q-1728 ≠ 0) (v : FinitePlace D.Fmod) :
    ramIdx D.Fmod v = 1 ∧
    v.maximalIdeal.valuation D.Fmod D.jmod = exp (-padicValRat (residueChar v) q) ∧
    v.maximalIdeal.valuation D.Fmod (D.jmod-1728) = exp (-padicValRat (residueChar v) (q-1728)) := by
  have hd := (finrank_mod_one_iff_rational_j D).mpr ⟨q,hj⟩
  have he := le_antisymm ((ramIdx_le_finrank v).trans hd.le) (ramIdx_pos' v)
  have hj' : D.jmod = (q:D.Fmod) := Subtype.ext hj
  refine ⟨he,?_,?_⟩
  · rw [hj',valuation_ratCast_eq_exp v hq,he]; norm_num
  · rw [hj',← show ((q-1728:ℚ):D.Fmod) = (q:D.Fmod)-1728 by push_cast; rfl,
      valuation_ratCast_eq_exp v hq',he]; norm_num

/-- Finite, rationally computable sufficient condition for every datum
having the given rational j-invariant. T covers the odd denominator primes. -/
theorem recovery_of_rational_threePoint (D : InitialThetaData.{0}) {q : ℚ}
    (hj : D.E.j = algebraMap ℚ D.F q) (hq : q ≠ 0) (hq' : q-1728 ≠ 0)
    (T : Finset Nat.Primes) (ho : ∀ p ∈ T, (p:ℕ) ≠ 2)
    (cover : ∀ p : Nat.Primes, 0 < rationalPoleOrder q p → (p:ℕ) ≠ 2 → p ∈ T)
    (j : ℕ → ℕ)
    (h : ((D.ℓ:ℝ)+1)*((∑ p ∈ T, (rationalPoleCost q D.ℓ p:ℝ)*Real.log p)/2) ≤
      3*((D.ℓ:ℝ)+5)*(Real.log 3+∑ p ∈ T, rationalThreePointRadius q D.ℓ p (j p)*Real.log p)
        +3*((D.ℓ:ℝ)+1)/2*Real.log 2) :
    0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  let ex (v : FinitePlace D.Fmod) := j (residueChar v)
  have hm (v : FinitePlace D.Fmod) : moduliPoleOrder D v = rationalPoleOrder q (residueChar v) := by
    rw [moduliPoleOrder,(rational_moduli_values D hj hq hq' v).2.1,log_exp,rationalPoleOrder]
  have hcost (p : Nat.Primes) : moduliPrimeCost D p = (rationalPoleCost q D.ℓ p:ℝ)*Real.log p := by
    calc
      _ = ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v * ((rationalPoleCost q D.ℓ p:ℝ)*Real.log p) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [mul_assoc,eligibleModuliCost,hm,(rational_moduli_values D hj hq hq' _).1,residueChar_fiberPlace]
        simp [rationalPoleCost, apply_ite Nat.cast]
      _ = _ := by rw [← Finset.sum_mul,weight_sum_one,one_mul]
  have hs (p : Nat.Primes) : threePointShellBound D p ex = rationalThreePointRadius q D.ℓ p (j p)*Real.log p := by
    calc
      _ = ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v * (rationalThreePointRadius q D.ℓ p (j p)*Real.log p) := by
        apply Finset.sum_congr rfl
        intro v _
        let u := fiberPlace D.Fmod v
        have hu := residueChar_fiberPlace D.Fmod v
        obtain ⟨_,hval,hval'⟩ := rational_moduli_values D hj hq hq' u
        change _ * (max (poleRadiusTerm D p u (ex u)) (ellipticPointRadius D u) * _) = _
        simp only [poleRadiusTerm,ellipticPointRadius,ex,hm,hval,hval',u,hu,rationalThreePointRadius,
          log_exp,Int.dvd_neg,← exp_zero,exp_le_exp,neg_nonpos]
      _ = _ := by rw [← Finset.sum_mul,weight_sum_one,one_mul]
  apply recovery_of_threePoint_bounds D T ho (fun v hv hv' => cover _ ((hm v) ▸ hv) hv') ex
  simpa only [hcost,hs] using h

private abbrev exampleJ : ℚ := ((7:ℚ)^26)⁻¹

private theorem order_exampleJ (p : Nat.Primes) :
    padicValRat p exampleJ = if (p:ℕ) = 7 then -26 else 0 := by
  haveI : Fact (p:ℕ).Prime := ⟨p.2⟩
  rw [show exampleJ = ((7:ℚ)^26)⁻¹ by rfl,padicValRat.inv,padicValRat.pow]
  by_cases he : (p:ℕ) = 7
  · have hp : (7:ℚ) = ((p:ℕ):ℚ) := by exact_mod_cast he.symm
    rw [if_pos he,hp,padicValRat.self p.2.one_lt]; norm_num
  · have hn : ¬ (p:ℕ) ∣ 7 := fun hd => he ((Nat.prime_dvd_prime_iff_eq p.2 (by decide)).mp hd)
    rw [if_neg he,show (7:ℚ) = ((7:ℕ):ℚ) by norm_num,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hn]
    norm_num

/-- The exact integer inequalities distinguish the pole-only budget and the
budget augmented by the good-reduction prime 71 at j = 7⁻²⁶, ℓ = 5. -/
theorem threePoint_example_certificates :
    (2:ℕ)^9 * 3^30 < 7^32 ∧ (7:ℕ)^32 ≤ 2^9*3^30*71^15 ∧
    padicValRat 71 (exampleJ-1728) = 1 := by
  refine ⟨by decide,by decide,?_⟩
  let N : ℕ := 1728*7^26-1
  have hQ : exampleJ-1728 = -((N:ℚ)/(7:ℚ)^26) := by norm_num [exampleJ,N]
  haveI : Fact (Nat.Prime 71) := ⟨by decide⟩
  have hN : N ≠ 0 := by decide
  have h1 : 71^1 ∣ N := by decide
  have h2 : ¬71^2 ∣ N := by decide
  rw [padicValNat_dvd_iff_le_of_ne_one (by decide : 71 ≠ 1) hN] at h1 h2
  have hv : padicValNat 71 N = 1 := by omega
  have h7 : padicValRat 71 7 = 0 := by
    change padicValRat 71 ((7:ℕ):ℚ) = 0
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (by decide : ¬ 71 ∣ 7)]
    rfl
  rw [hQ,padicValRat.neg,padicValRat.div (by exact_mod_cast hN) (by positivity),
    padicValRat.of_nat,hv,padicValRat.pow,h7]
  norm_num

/-- The prime 71 supplies the additional shell volume for every admissible
datum with j = 7⁻²⁶ and ℓ = 5, independently of the field and marking. -/
theorem threePoint_example_recovery (D : InitialThetaData.{0})
    (hj : D.E.j = algebraMap ℚ D.F exampleJ) (hl : D.ℓ = 5) :
    0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  let a : Nat.Primes := ⟨7,by decide⟩
  let b : Nat.Primes := ⟨71,by decide⟩
  let j (p : ℕ) := if p = 7 then 1 else 0
  refine recovery_of_rational_threePoint D hj (by norm_num [exampleJ]) (by norm_num [exampleJ])
    {a,b} (by decide) ?_ j ?_
  · intro p hp _
    rw [rationalPoleOrder,order_exampleJ] at hp
    split at hp
    · rw [show p = a from Subtype.ext ‹(p:ℕ) = 7›]; exact Finset.mem_insert_self _ _
    · contradiction
  · have cert : (7:ℝ)^32 ≤ 2^9*3^30*71^15 := by exact_mod_cast threePoint_example_certificates.2.1
    have logs := Real.log_le_log (by positivity) cert
    simp (disch := positivity) only [Real.log_mul,Real.log_pow] at logs
    rw [hl]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    have h7 : padicValRat 7 exampleJ = -26 := by simpa [a] using order_exampleJ a
    have h71 : padicValRat 71 exampleJ = 0 := by simpa [b] using order_exampleJ b
    simp only [rationalPoleCost,rationalPoleOrder,rationalThreePointRadius,h7,h71,
      show (a:ℕ) = 7 from rfl,show (b:ℕ) = 71 from rfl,threePoint_example_certificates.2.2]
    simp only [if_neg (by decide : ¬ (5 ≤ (7:ℕ) ∧ 0 ≤ (-26:ℤ))),
      show j (a:ℕ) = 1 from rfl,show j (b:ℕ) = 0 from rfl]
    simp only [show (-(-26:ℤ)).toNat = 26 by decide, show (-(0:ℤ)).toNat = 0 by decide,
      show torsionPoleIndex 5 26 = 15 by decide, show torsionPoleIndex 5 0 = 1 by decide]
    norm_num at logs ⊢
    linarith only [logs]

/-- At 7 the best exponent for the pole index 15 is one. Even this maximum
misses the required sufficient budget when only the pole is counted. -/
theorem threePoint_example_pole_budget_fails (n : ℕ) :
    30*(Real.log 3+(1+(n:ℝ)-(7:ℝ)^n/15)*Real.log 7)+9*Real.log 2 < 78*Real.log 7 := by
  have hn (i : ℕ) : 15*(i+1) ≤ 7^(i+1)+8 := by
    induction i with
    | zero => decide
    | succ i ih =>
      have hpow : 7 ≤ 7^(i+1) := by
        rw [pow_succ]; have := Nat.one_le_pow i 7 (by decide); omega
      rw [pow_succ (7:ℕ) (i+1)]
      omega
  have hr : 1+(n:ℝ)-(7:ℝ)^n/15 ≤ 23/15 := by
    cases n with
    | zero => norm_num
    | succ i =>
      have hh : (15:ℝ)*(i+1) ≤ (7:ℝ)^(i+1)+8 := by exact_mod_cast hn i
      push_cast; linarith only [hh]
  have cert : (2:ℝ)^9*3^30 < 7^32 := by exact_mod_cast threePoint_example_certificates.1
  have logs := Real.log_lt_log (by positivity) cert
  simp (disch := positivity) only [Real.log_mul,Real.log_pow] at logs
  calc
    _ ≤ 30*(Real.log 3+(23/15)*Real.log 7)+9*Real.log 2 := by gcongr
    _ < _ := by norm_num at logs; linarith only [logs]

/-- Finite data for the external construction over the 4- and 9-torsion
field. At 11 the rational model reduces to y² = x³ + x + 8. -/
theorem threePoint_example_residue_checks :
    let d : ZMod 11 := 1-1728*7^26
    d ≠ 0 ∧ -3 = d ∧ -2 = 8*d ∧
    1 + ((Finset.univ : Finset (ZMod 11 × ZMod 11)).filter
      (fun z => z.2^2 = z.1^3+z.1+8)).card = 6 ∧
    ∀ c : ZMod 5, c^2-6*c+11 ≠ 0 := by decide

end MochizukiABC
