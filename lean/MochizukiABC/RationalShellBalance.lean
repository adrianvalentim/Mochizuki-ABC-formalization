import MochizukiABC.RationalShellComparison
import MochizukiABC.LocalPoleComparison

namespace MochizukiABC

open Iut Iut.Wall Iut.Tripod

/-- Signed excess of the odd prime-power contributions over the two local
shell bounds at scale u. The sum uses only the original triple. -/
noncomputable def tripleShellBalance (a b : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ (a*b*(a+b)).primeFactors.erase 2,
    ((padicValNat p (a*b*(a+b)) : ℝ) * Real.log p -
      3 * max (Real.log p) (Real.log u - Real.log 2))

/-- At unit scale the signed balance is the logarithm of N divided by
rad(N)^3, with the contribution at two removed. -/
theorem tripleShellBalance_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let N := a*b*(a+b)
    tripleShellBalance a b 1 = Real.log N - 3*Real.log (UniqueFactorizationMonoid.radical N : ℕ) -
      ((padicValNat 2 N:ℝ)-3)*Real.log 2 := by
  let N := a*b*(a+b)
  let f := fun (p : ℕ) => (padicValNat p N:ℝ)*Real.log p - 3*Real.log p
  have hn : N ≠ 0 := by dsimp only [N]; positivity
  have h2 : 2 ∈ N.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two,?_,hn⟩
    by_cases h : 2 ∣ a
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) _
    by_cases k : 2 ∣ b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right k a) _
    exact dvd_mul_of_dvd_right (show 2 ∣ a+b by omega) _
  have hpr (p : ℕ) (hp : p ∈ N.primeFactors) : (p:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hprod : (∏ p ∈ N.primeFactors, (p:ℝ)^(padicValNat p N)) = (N:ℝ) := by
    have hnprod := Nat.prod_primeFactors_pow_factorization hn
    exact_mod_cast (hnprod.trans (Finset.prod_congr rfl fun p hp => by
      rw [N.factorization_def (Nat.prime_of_mem_primeFactors hp)])).symm
  have hlog := congrArg Real.log hprod
  rw [Real.log_prod (fun p hp => pow_ne_zero _ (hpr p hp))] at hlog
  simp_rw [Real.log_pow] at hlog
  have hrad : Real.log (UniqueFactorizationMonoid.radical N : ℕ) = ∑ p ∈ N.primeFactors, Real.log p := by
    rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod,Real.log_prod hpr]
  have hsum : (∑ p ∈ N.primeFactors, f p) = Real.log N - 3*Real.log (UniqueFactorizationMonoid.radical N : ℕ) := by
    dsimp only [f]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hlog,hrad]
  have heq : tripleShellBalance a b 1 = ∑ p ∈ N.primeFactors.erase 2, f p := by
    unfold tripleShellBalance
    refine Finset.sum_congr rfl fun p _ => ?_
    have hz : Real.log 1-Real.log 2 ≤ Real.log p := by
      rw [Real.log_one]
      linarith only [Real.log_natCast_nonneg p,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    rw [max_eq_left hz]
  change tripleShellBalance a b 1 = _ - ((padicValNat 2 N:ℝ)-3)*Real.log 2
  rw [heq,← hsum]
  have hf := Finset.sum_erase_add N.primeFactors f h2
  dsimp only [f] at hf ⊢
  push_cast at hf ⊢
  linarith only [hf]

private theorem sum_log_margin {u : ℝ} (hu : 1 ≤ u) :
    ∑ p ∈ Finset.Icc 1 ⌊u⌋₊, (Real.log u-Real.log (p:ℝ)) ≤ u := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have heq (n : ℕ) : ∑ p ∈ Finset.Icc 1 n, (Real.log u-Real.log (p:ℝ)) =
      n * Real.log u - Real.log (n.factorial:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega),ih,Nat.factorial_succ,Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity),Nat.cast_succ]
      ring
  rw [heq]
  have hfac : (0:ℝ) < ⌊u⌋₊.factorial := by exact_mod_cast Nat.factorial_pos _
  have he := Real.log_le_log (show 0 < u^⌊u⌋₊/(⌊u⌋₊.factorial:ℝ) by positivity)
    (Real.pow_div_factorial_le_exp u hu0.le ⌊u⌋₊)
  rwa [Real.log_div (by positivity) hfac.ne',Real.log_pow,Real.log_exp] at he

/-- Summing the positive logarithmic gain over distinct positive integers costs at most u. -/
theorem sum_log_bonus_le (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p) {u : ℝ} (hu : 1 ≤ u) :
    ∑ p ∈ S, (max (Real.log p) (Real.log u-Real.log 2)-Real.log p) ≤ u := by
  let f := fun (p : ℕ) => max (Real.log p) (Real.log u-Real.log 2)-Real.log p
  let I := Finset.Icc 1 ⌊u⌋₊
  have htwo := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hu0 := zero_lt_one.trans_le hu
  have hz (p : ℕ) (hp : p ∈ S) (hn : p ∉ I) : f p = 0 := by
    have hn' : ⌊u⌋₊ < p := by
      by_contra! hc
      exact hn (Finset.mem_Icc.mpr ⟨hpos p hp,hc⟩)
    have hup : u < (p:ℝ) := (Nat.floor_lt hu0.le).mp hn'
    dsimp only [f]
    rw [max_eq_left (by linarith only [Real.log_le_log hu0 hup.le,htwo]),sub_self]
  have hre : (∑ p ∈ S ∩ I, f p) = ∑ p ∈ S, f p :=
    Finset.sum_subset (Finset.inter_subset_left) (fun p hp h => hz p hp
      (fun hi => h (Finset.mem_inter.mpr ⟨hp,hi⟩)))
  change (∑ p ∈ S, f p) ≤ u
  rw [← hre]
  calc
    _ ≤ ∑ p ∈ I, f p := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun p _ _ => sub_nonneg.mpr (le_max_left _ _))
    _ ≤ ∑ p ∈ I, (Real.log u - Real.log p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpI := Finset.mem_Icc.mp hp
      have hpu : (p:ℝ) ≤ u := (Nat.cast_le.mpr hpI.2).trans (Nat.floor_le hu0.le)
      have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p from hpI.1)
      dsimp only [f]
      exact sub_le_sub_right (max_le (Real.log_le_log hp0 hpu) (sub_le_self _ htwo)) _
    _ ≤ u := sum_log_margin hu

/-- Enlarging the scale from 1 to u improves the signed balance by at most
3u, uniformly in the triple. The bound sums log(u/p) over all positive
integers up to u using one term of the exponential series. -/
theorem tripleShellBalance_change_scale (a b : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ tripleShellBalance a b 1 - tripleShellBalance a b u ∧
      tripleShellBalance a b 1 - tripleShellBalance a b u ≤ 3*u := by
  let S := (a*b*(a+b)).primeFactors.erase 2
  let f := fun (p : ℕ) => max (Real.log p) (Real.log u-Real.log 2) - Real.log p
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < p := Nat.pos_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hbonus : 0 ≤ ∑ p ∈ S, f p := Finset.sum_nonneg fun p _ => sub_nonneg.mpr (le_max_left _ _)
  have hb := sum_log_bonus_le S hpos hu
  change (∑ p ∈ S, f p) ≤ u at hb
  have he : tripleShellBalance a b 1 - tripleShellBalance a b u = 3* ∑ p ∈ S, f p := by
    unfold tripleShellBalance
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hz : Real.log 1 - Real.log 2 ≤ Real.log p := by
      rw [Real.log_one]
      linarith only [Real.log_natCast_nonneg p, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    rw [max_eq_left hz]
    dsimp only [f]
    ring
  rw [he]
  exact ⟨by positivity, mul_le_mul_of_nonneg_left hb (by norm_num)⟩

theorem tripleShellBalance_le_one (a b : ℕ) (u : ℝ) :
    tripleShellBalance a b u ≤ tripleShellBalance a b 1 := by
  unfold tripleShellBalance
  apply Finset.sum_le_sum
  intro p _
  have hz : Real.log 1 - Real.log 2 ≤ Real.log p := by
    rw [Real.log_one]
    linarith only [Real.log_natCast_nonneg p, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  rw [max_eq_left hz]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) _

/-- If every odd prime power beyond exponent three fits the cubic bound,
the unit-scale excess is at most 3u. -/
theorem tripleShellBalance_one_le_of_prime_powers (a b : ℕ) {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ p ∈ (a*b*(a+b)).primeFactors.erase 2,
      padicValNat p (a*b*(a+b)) ≤ 3 ∨ (8:ℝ)*(p:ℝ)^(padicValNat p (a*b*(a+b))) ≤ u^3) :
    tripleShellBalance a b 1 ≤ 3*u := by
  let m := max 1 u
  have hm : 1 ≤ m := le_max_left _ _
  have hm0 := zero_lt_one.trans_le hm
  have hb : tripleShellBalance a b m ≤ 0 := by
    unfold tripleShellBalance
    apply Finset.sum_nonpos
    intro p hp
    let v := padicValNat p (a*b*(a+b))
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    change (v:ℝ)*Real.log p - 3*max (Real.log p) (Real.log m-Real.log 2) ≤ 0
    apply sub_nonpos.mpr
    rcases hc p hp with hv | hv
    · exact (mul_le_mul_of_nonneg_right (show (v:ℝ) ≤ 3 by exact_mod_cast hv) (Real.log_natCast_nonneg p)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · have hpow : (2:ℝ)^3*(p:ℝ)^v ≤ m^3 := by
        norm_num
        exact hv.trans (pow_le_pow_left₀ hu (le_max_right _ _) 3)
      have he := Real.log_le_log (show 0 < (2:ℝ)^3*(p:ℝ)^v by positivity) hpow
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at he
      exact (show (v:ℝ)*Real.log p ≤ 3*(Real.log m-Real.log 2) by norm_num at he; linarith only [he]).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  rcases le_total u 1 with h | h
  · rw [show m=1 from max_eq_left h] at hb
    linarith
  · rw [show m=u from max_eq_right h] at hb
    linarith only [hb,(tripleShellBalance_change_scale a b h).2]

/-- Removing the auxiliary prime can discard at most twice its logarithm
in negative excess, since its multiplicity, when present, is at least one. -/
private theorem retained_balance_le (a b ℓ : ℕ) (hℓ : ℓ.Prime)
    {u : ℝ} (hu : 0 < u) (hul : u ≤ ℓ) :
    (∑ p ∈ triplePrimes a b ℓ, ((padicValNat p (a*b*(a+b)):ℝ)*Real.log p -
      3*max (Real.log p) (Real.log u-Real.log 2))) ≤
      tripleShellBalance a b u + 2*Real.log ℓ := by
  let N := a*b*(a+b)
  let S := N.primeFactors.erase 2
  let f := fun (p : ℕ) => (padicValNat p N:ℝ)*Real.log p -
    3*max (Real.log p) (Real.log u-Real.log 2)
  have hset : triplePrimes a b ℓ = S.erase ℓ := by
    ext p
    simp [triplePrimes,S,N,and_left_comm,and_assoc,and_comm]
  change (∑ p ∈ triplePrimes a b ℓ, f p) ≤ (∑ p ∈ S, f p) + 2*Real.log ℓ
  rw [hset]
  have hlog := Real.log_natCast_nonneg ℓ
  by_cases h : ℓ ∈ S
  · have hmem := (Finset.mem_erase.mp h).2
    have hpos : 0 < padicValNat ℓ N := by
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      exact Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (Nat.mem_primeFactors.mp hmem).2.2).mp
        (Nat.dvd_of_mem_primeFactors hmem))
    have hge : (1:ℝ) ≤ padicValNat ℓ N := by exact_mod_cast hpos
    have hm : Real.log u-Real.log 2 ≤ Real.log ℓ := by
      linarith only [Real.log_le_log hu hul,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    have hcost : -(2*Real.log ℓ) ≤ f ℓ := by
      dsimp only [f]
      rw [max_eq_left hm]
      linarith only [mul_le_mul_of_nonneg_right hge hlog]
    linarith only [Finset.sum_erase_add S f h,hcost]
  · rw [Finset.erase_eq_of_notMem h]
    linarith

/-- The finite Gaussian cost at an arbitrary admissible auxiliary prime,
with signed compensation between all odd primes of the original triple. -/
theorem rationalGaussian_le_shellBalance {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime (triplePoint a b ha hb) hp)
    {u : ℝ} (hu : 0 < u) (hul : u ≤ ℓ) :
    let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
    (((ℓ:ℝ)+1-12/ℓ)*D.qPilot.logQ)/24 - ((ℓ:ℝ)+5)/4 * ∑ p ∈ shellPrimes D, primeShellMass D p ≤
      ((ℓ:ℝ)+1-12/ℓ)/12 * (tripleShellBalance a b u + 2*Real.log ℓ) := by
  let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
  let l := (ℓ:ℝ)
  let k := l+1-12/l
  have hl : 7 ≤ l := by dsimp only [l]; exact_mod_cast A.seven
  have hl0 : 0 < l := by linarith
  have hk : 0 ≤ k := by
    dsimp only [k]
    rw [le_sub_iff_add_le,zero_add,div_le_iff₀ hl0]
    nlinarith
  let S := triplePrimes a b ℓ
  let c := fun (p:ℕ) => (padicValNat p (a*b*(a+b)):ℝ)*Real.log p
  let f := fun (p:ℕ) => max (Real.log p) (Real.log u-Real.log 2)
  let m := fun (p:ℕ) => max ((1-l⁻¹)*Real.log p) (Real.log l-Real.log p/p)
  obtain ⟨hq,_⟩ := rationalThetaData_triple_sums tripodProviders ha hb hab hp
    A.seven A.sl2 A.nondiv A.bad A.core
  simp_rw [mul_assoc (2:ℝ)] at hq
  rw [← Finset.mul_sum] at hq
  change D.qPilot.logQ = 2*∑ p ∈ S, c p at hq
  have hmass := rationalThetaData_shellMass_ge_prime_max tripodProviders ha hb hab hp
    A.seven A.sl2 A.nondiv A.bad A.core
  change (∑ p ∈ S, m p) ≤ ∑ p ∈ shellPrimes D, primeShellMass D p at hmass
  have hs : k * ∑ p ∈ S, f p ≤ (l+5) * ∑ p ∈ S, m p := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun p h => scaled_shell_le_prime_max
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1) (by have := A.seven; omega) hu hul
  have hbnd := retained_balance_le a b ℓ hp hu hul
  change (∑ p ∈ S, (c p - 3 * f p)) ≤ tripleShellBalance a b u + 2*Real.log l at hbnd
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hbnd
  change (k*D.qPilot.logQ)/24 - (l+5)/4 * _ ≤ k/12 * _
  rw [hq]
  linarith only [hs,mul_le_mul_of_nonneg_left hbnd hk,
    mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ l+5)]

/-- A nonpositive signed excess after the auxiliary-prime correction gives
all three exact comparisons for the rational datum. -/
theorem rationalExact_of_shellBalance {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime (triplePoint a b ha hb) hp)
    {u : ℝ} (hu : 0 < u) (hul : u ≤ ℓ) (hs : tripleShellBalance a b u + 2*Real.log ℓ ≤ 0) :
    let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  apply exactComparison_of_finite_gaussian
  have hl : (7:ℝ) ≤ ℓ := by exact_mod_cast A.seven
  have hl0 : 0 < (ℓ:ℝ) := by linarith
  have hk : 0 ≤ (ℓ:ℝ)+1-12/ℓ := by
    rw [le_sub_iff_add_le,zero_add,div_le_iff₀ hl0]
    nlinarith
  exact sub_nonpos.mp ((rationalGaussian_le_shellBalance ha hb hab A hu hul).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs))

/-- A signed excess of at most t times the height gives the pilot error budget
at every admissible prime at least u and at most t times the height. -/
theorem rationalDeficit_le_of_shellBalance {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime (triplePoint a b ha hb) hp)
    {u B : ℝ} (hu : 0 < u) (hul : u ≤ ℓ) (hsize : (ℓ:ℝ) ≤ B)
    (hbal : tripleShellBalance a b u ≤ B) :
    let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
    pilotDeficit D ≤ B*((ℓ:ℝ)+9) := by
  let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
  let l := (ℓ:ℝ)
  let k := l+1-12/l
  have hl : 7 ≤ l := by dsimp only [l]; exact_mod_cast A.seven
  have hl0 : 0 < l := by linarith
  have hB : 0 ≤ B := (Nat.cast_nonneg ℓ).trans hsize
  have hk : 0 ≤ k := by
    dsimp only [k]
    rw [le_sub_iff_add_le,zero_add,div_le_iff₀ hl0]
    nlinarith
  have hsmall : k ≤ l+1 := sub_le_self _ (div_nonneg (by norm_num) hl0.le)
  have hsum : tripleShellBalance a b u + 2*Real.log l ≤ 3*B := by
    linarith only [hbal,Real.log_le_self hl0.le,hsize]
  have hfin := rationalGaussian_le_shellBalance ha hb hab A hu hul
  change k*D.qPilot.logQ/24 - (l+5)/4 * _ ≤ k/12*(tripleShellBalance a b u + 2*Real.log l) at hfin
  have hg := WallEquiv.gap_nonneg D
  rw [gap_eq_processionOrbitGain] at hg
  have hπ : 0 ≤ (l+5) * Real.log Real.pi := mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Real.pi_gt_three]))
  have h2 : 0 ≤ (l+1) * Real.log 2 := by positivity [Real.log_nonneg one_le_two]
  change k*D.qPilot.logQ/24 - ((l+5)/4*(Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
    (l+1)/8*Real.log 2) - processionOrbitGain D ≤ B*(l+9)
  linarith only [hfin,mul_le_mul_of_nonneg_left hsum hk,mul_le_mul_of_nonneg_right hsmall hB,
    mul_nonneg hl0.le hB,hB,hπ,h2,hg]

end MochizukiABC
