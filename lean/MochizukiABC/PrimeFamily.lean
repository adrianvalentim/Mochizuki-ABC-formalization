import MochizukiABC.PrimeHeights
import MochizukiABC.DyadicTriple
import MochizukiABC.QuadraticLegendre
import MochizukiABC.HeightComparison

namespace MochizukiABC

open Iut Iut.Tripod NumberField

/-- Split every sufficiently large prime into comparable summands, with the
even summand exactly twice an odd integer. -/
private theorem prime_split {p : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) :
    ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a + b = p ∧
      Odd a ∧ Odd m ∧ b = 2*m ∧ p ≤ 4*a ∧ p ≤ 4*b := by
  let m := 2*(p/8) + 1
  let b := 2*m
  let a := p-b
  have hodd := hp.odd_of_ne_two (by omega)
  have hab : a+b = p := by dsimp [a,b,m]; omega
  have ha : 0 < a := by dsimp [a,b,m]; omega
  have hb : 0 < b := by dsimp [b,m]; omega
  have hcop : a.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ha (by omega))).symm
  have hc : a.Coprime (b+a) := by rwa [Nat.add_comm, hab]
  refine ⟨a,b,m,ha,hb,Nat.coprime_add_self_right.mp hc,hab,?_,⟨p/8,rfl⟩,rfl,?_,?_⟩
  · obtain ⟨k,hk⟩ := hodd
    exact ⟨k-m, by dsimp [a,b,m] at *; omega⟩
  · dsimp [a,b,m]; omega
  · dsimp [b,m]; omega

private theorem log_ratio_bound {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvu : v ≤ 4*u) :
    |Real.log (u/v)| ≤ Real.log 5 := by
  have hv := hu.trans_le huv
  rw [abs_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hv).mpr huv)), ← Real.log_inv, inv_div]
  exact Real.log_le_log (by positivity) ((div_le_iff₀ hu).mpr (by linarith))

theorem balanced_archimedean {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hqa : a+b ≤ 4*a) (hqb : a+b ≤ 4*b)
    (w : InfinitePlace (fieldOf (triplePoint a b ha hb).1)) :
    |Real.log (w (gen (triplePoint a b ha hb).1))| ≤ Real.log 5 ∧
    |Real.log (w (gen (triplePoint a b ha hb).1-1))| ≤ Real.log 5 := by
  let x := triplePoint a b ha hb
  let q := (a : ℚ) / (a+b)
  have hg : gen x.1 = algebraMap ℚ (fieldOf x.1) q := gen_ratPt _ _
  have hgm : gen x.1-1 = algebraMap ℚ (fieldOf x.1) (q-1) := by rw [hg,map_sub,map_one]
  have hqm : q-1 = -((b : ℚ)/(a+b)) := by
    dsimp [q]
    field_simp
    ring
  change |Real.log (w (gen x.1))| ≤ _ ∧ |Real.log (w (gen x.1-1))| ≤ _
  rw [hgm,hg,infinitePlace_algebraMap_rat,infinitePlace_algebraMap_rat,hqm]
  dsimp only [q]
  push_cast
  rw [abs_neg,abs_of_nonneg (by positivity : (0 : ℝ) ≤ a/(a+b)),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ b/(a+b))]
  constructor
  · exact log_ratio_bound (by exact_mod_cast ha) (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by exact_mod_cast hqa)
  · exact log_ratio_bound (by exact_mod_cast hb) (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by exact_mod_cast hqb)

/-- There are rational points of arbitrarily large selection height in one fixed
compactly bounded set with a nonempty selection window. Every prime in that
window supplies an actual initial Θ-datum satisfying the designated-label
Corollary 3.12 comparison with zero error. -/
theorem unbounded_exact_legendre_comparisons (H : ℝ) :
    ∃ (a b : ℕ) (ha : 0 < a) (hb : 0 < b), a.Coprime b ∧ (a+b).Prime ∧
      let x := triplePoint a b ha hb
      x ∈ QuadraticLegendre.compact.set ∧ deg x.1 = 1 ∧ H < tripodProviders.h x ∧
        (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
        ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
          ∃ (A : AdmissibleLegendrePrime x s.prime),
          Corollary312Variant (concreteVariantData (thetaDataOf tripodProviders x s.prime
            A.seven A.sl2 A.nondiv A.bad A.core)) := by
  let K := QuadraticLegendre.compact
  let P := tripodProviders
  obtain ⟨Hs, select⟩ := exists_selectedPrime_eventually K 1
  obtain ⟨Ha, admitPrime⟩ := selectedPrimeAdmissible_eventually K 1
  obtain ⟨Hl, small⟩ := selectedPrime_log_sublinear (δ := deltaBound 1) (by unfold deltaBound; positivity)
    (show (0 : ℝ) < 1/12 by norm_num) 0
  let B := max (max H Hs) (max Ha Hl)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (B/2))
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes (max 17 N)
  have hp17 := (le_max_left _ _).trans hpN
  obtain ⟨a,b,m,ha,hb,hcop,hab,hao,hmo,hbm,hpa,hpb⟩ := prime_split hp hp17
  let x := triplePoint a b ha hb
  have hdeg : deg x.1 = 1 := deg_ratPt _ _
  have hx : x ∈ K.set := by
    constructor
    · intro v hv
      exact triplePoint_dyadic_bound ha hb hao hmo hbm v (by simpa [K,QuadraticLegendre.compact] using hv)
    · exact balanced_archimedean ha hb (hab ▸ hpa) (hab ▸ hpb)
  have hx' : x ∈ K.set ∩ ptLE 1 := ⟨hx,hdeg.le⟩
  have hp' : (a+b).Prime := hab ▸ hp
  have htwo : a+b ≠ 2 := by omega
  have hsum : (a : ℝ)+b = p := by exact_mod_cast hab
  have hlo := triplePoint_height_ge_prime_sum P ha hb hcop hp' htwo
  have hhi := triplePoint_height_le P ha hb
  change 2 * Real.log ((a : ℝ)+b) ≤ P.h x at hlo
  change P.h x ≤ 6 * Real.log ((a : ℝ)+b) at hhi
  rw [hsum] at hlo hhi
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlog : B/2 < Real.log p := (Real.lt_log_iff_exp_lt hp0).mpr
    (hN.trans_le (by exact_mod_cast (le_max_right _ _).trans hpN))
  have hB : B < P.h x := by linarith only [hlog,hlo]
  have hH : H < P.h x := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hB
  have hs : Hs < P.h x := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hB
  have hadm : Ha < P.h x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hB
  have hl : Hl < P.h x := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hB
  refine ⟨a,b,ha,hb,hcop,hp',hx,hdeg,hH,select x hx' hs,?_⟩
  intro ℓ s
  let A := admitPrime x hx' hadm ℓ s
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast s.prime.pos
  have hwin := small (P.h x) hl ℓ hℓ s.upper
  have hℓlog := Real.log_le_log hℓ (show (ℓ : ℝ) ≤ 2*ℓ by linarith)
  have hp1 := Real.log_pos (show (1 : ℝ) < p by exact_mod_cast hp.one_lt)
  have hne : a+b ≠ ℓ := by
    intro he
    have he' : ℓ = p := he.symm.trans hab
    rw [he'] at hwin hℓlog
    linarith only [hwin,hℓlog,hhi,hp1]
  exact ⟨A, rationalThetaData_variant_of_prime_sum P ha hb hcop s.prime A.seven A.sl2 A.nondiv
      A.bad A.core hp' htwo hne⟩

end MochizukiABC
