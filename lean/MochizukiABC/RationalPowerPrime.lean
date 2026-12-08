import MochizukiABC.LinearPrimeSelection
import MochizukiABC.FlexibleComparison
import MochizukiABC.RationalShellBalance
import MochizukiABC.TripleCompactSelection

namespace MochizukiABC

open Iut Iut.Tripod UniqueFactorizationMonoid

private theorem rationalExact_of_scale {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime (triplePoint a b ha hb) hp)
    {u : ℝ} (hu : 0 ≤ u) (hul : u ≤ ℓ)
    (hlocal : ∀ p ∈ (a*b*(a+b)).primeFactors.erase 2,
      padicValNat p (a*b*(a+b)) ≤ 3 ∨ (8:ℝ)*(p:ℝ)^(padicValNat p (a*b*(a+b))) ≤ u^3) :
    let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
    HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  apply rationalThetaData_exact_of_hybrid tripodProviders ha hb hab
  intro p hp'
  obtain ⟨hm,hne,_⟩ := Finset.mem_filter.mp hp'
  rcases hlocal p (Finset.mem_erase.mpr ⟨hne,hm⟩) with hv | hpow
  · exact Or.inl hv
  · right
    exact_mod_cast hpow.trans (pow_le_pow_left₀ hu hul 3)

/-- At a linear fraction of the height the exact comparisons hold if every
odd prime power of exponent above three is at most (t h / 10)^3 / 8. -/
theorem exists_rational_linear_prime_exact (K : CompactlyBounded) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (_ : a.Coprime b),
      let x := triplePoint a b ha hb
      let h := tripodProviders.h x
      x ∈ K.set → H < h →
      (∀ p ∈ (a*b*(a+b)).primeFactors.erase 2,
        padicValNat p (a*b*(a+b)) ≤ 3 ∨ (8:ℝ)*(p:ℝ)^(padicValNat p (a*b*(a+b))) ≤ ((t/10)*h)^3) →
      ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
        (t/10)*h ≤ ℓ ∧ (ℓ:ℝ) ≤ t*h ∧ h-D.qPilot.logQ ≤ t*h ∧
        HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  obtain ⟨H,hH⟩ := exists_admissible_linear_prime K 1 ht
  refine ⟨H,?_⟩
  intro a b ha hb hab x h hx hh hlocal
  obtain ⟨ℓ,hp,A,hl,hu,_,hq⟩ := hH x ⟨hx,(deg_ratPt _ _).le⟩ hh
  have h0 : 0 ≤ h := (tripodProviders.localData x).height_nonneg
  exact ⟨ℓ,hp,A,hl,hu,sub_le_iff_le_add'.mpr hq,
    rationalExact_of_scale ha hb hab A (by positivity) hl hlocal⟩

/-- A single admissible prime meets the IV height and size requirements and
tests both rational comparison criteria at the prescribed power of h. -/
theorem exists_rational_power_prime (K : CompactlyBounded) {α t : ℝ}
    (hα : 1/2 ≤ α) (hα1 : α < 1) (ht : 0 < t) :
    ∃ H : ℝ, ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (_ : a.Coprime b),
      let x := triplePoint a b ha hb
      let h := tripodProviders.h x
      x ∈ K.set → H < h →
      ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
        h^α ≤ ℓ ∧ 1/(ℓ:ℝ) ≤ t ∧ (ℓ:ℝ) ≤ t*h ∧ h-D.qPilot.logQ ≤ t*h ∧
        (tripleShellBalance a b (h^α) ≤ t*h → pilotDeficit D ≤ t*h*((ℓ:ℝ)+9)) ∧
        ((∀ p ∈ (a*b*(a+b)).primeFactors.erase 2,
          padicValNat p (a*b*(a+b)) ≤ 3 ∨ (8:ℝ)*(p:ℝ)^(padicValNat p (a*b*(a+b))) ≤ (h^α)^3) →
          HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D)) := by
  obtain ⟨H,hH⟩ := exists_admissible_power_prime K 1 hα hα1 ht
  refine ⟨max H (max 1 ((1/t)^2)), ?_⟩
  intro a b ha hb hab x h hx hhigh
  have hh1 : 1 ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hhigh.le
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  obtain ⟨ℓ,hp,A,hlo,hsize,_,hQ,_⟩ := hH x ⟨hx,(deg_ratPt _ _).le⟩ ((le_max_left _ _).trans_lt hhigh)
  have hsq : (1/t)^2 ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hhigh.le
  have hlow : 1/t ≤ (ℓ:ℝ) := calc
    1/t ≤ Real.sqrt h := (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    _ ≤ h^α := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hh1 hα
    _ ≤ _ := hlo
  have hl0 : (0:ℝ) < ℓ := by exact_mod_cast hp.pos
  have hinv : 1/(ℓ:ℝ) ≤ t := (div_le_iff₀ hl0).mpr (by linarith only [(div_le_iff₀ ht).mp hlow])
  refine ⟨ℓ,hp,A,hlo,hinv,hsize,sub_le_iff_le_add'.mpr hQ,?_,?_⟩
  · exact rationalDeficit_le_of_shellBalance ha hb hab A (Real.rpow_pos_of_pos hh0 _) hlo hsize
  · exact rationalExact_of_scale ha hb hab A (Real.rpow_pos_of_pos hh0 _).le hlo

/-- For a positive rational tripod the different vanishes and its conductor
is bounded by the natural radical of the triple. -/
private theorem triplePoint_different_conductor_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let x := triplePoint a b ha hb
    logDiff x + logCond x ≤ Real.log (radical (a*b*(a+b)) : ℕ) := by
  letI := legendre_isElliptic_triple a b ha hb
  change logDiff (ratPt _ _ _) + logCond (ratPt _ _ _) ≤ _
  rw [logDiff_ratPt,zero_add]
  have he : ((a:ℤ) * (a-(a+b:ℤ)) * (a+b:ℤ)).natAbs = a*b*(a+b) := by
    rw [show (a:ℤ)-(a+b) = -b by ring, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg]
    rw [← Nat.cast_add]
    simp only [Int.natAbs_natCast]
  rw [← he]
  apply logCond_ratPt_le (n := (a:ℤ)) (d := (a:ℤ)+(b:ℤ)) _ _ (by positivity)
  push_cast
  rfl

/-- On a fixed compactly bounded set, a sufficiently small positive signed
shell excess at scale h^α suffices for the classical radical inequality.
Both constants are uniform in the primitive triple. -/
theorem rational_abc_bound_of_shellBalance (K : CompactlyBounded) {α ε : ℝ}
    (hα : 1/2 ≤ α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (_ : a.Coprime b),
      let x := triplePoint a b ha hb
      let h := tripodProviders.h x
      x ∈ K.set → tripleShellBalance a b (h^α) ≤ t*h →
        ((a+b:ℕ):ℝ) ≤ C * ((radical (a*b*(a+b)) : ℕ) : ℝ) ^ (1+ε) := by
  let R : ℝ := 21+20*552960
  let t := ε/(12*(1+ε)*R)
  let E := 20*primeCountingBoundExplicit.η
  have hR : (20:ℝ) ≤ R := by norm_num [R]
  have ht : 0 < t := by dsimp [t,R]; positivity
  obtain ⟨H,hH⟩ := exists_rational_power_prime K hα hα1 ht
  obtain ⟨B,hB⟩ := (legendreHeight tripodProviders K).2
  let L := max (H/6) (E*(1+ε)/(1+ε/2)) + B
  refine ⟨t,Real.exp L,ht,Real.exp_pos _,?_⟩
  intro a b ha hb hab x h hx hbal
  let r := radical (a*b*(a+b))
  let Y := logDiff x + logCond x
  have hY : 0 ≤ Y := add_nonneg (logDiff_nonneg x) (logCond_nonneg x)
  have hcan := hB x hx
  change htCan x ≤ 1/6*h+B at hcan
  have hhighbound : htCan x ≤ (1+ε)*Y+L := by
    by_cases hh : H < h
    · obtain ⟨ℓ,hp,A,_,hinv,hsize,homit,hdef,_⟩ := hH ha hb hab hx hh
      have hbase := height_le_of_flexiblePrime (d := 1) x (deg_ratPt _ _).le A ht.le
        hinv hsize homit (hdef hbal)
      simp only [Nat.cast_one,mul_one] at hbase
      change h/6 ≤ (1+20*t)*Y+E+R*(t*h) at hbase
      have hRt : R*t = ε/(12*(1+ε)) := by dsimp [t,R]; field_simp
      have hcoef : 20*t ≤ ε/2 := calc
        20*t ≤ R*t := mul_le_mul_of_nonneg_right hR ht.le
        _ = _ := hRt
        _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ε])
      rw [← mul_assoc R t h,hRt] at hbase
      have he := absorb_flexible_error (Y:=Y) (h:=h) (B:=E) hε (by
        linarith only [hbase,mul_le_mul_of_nonneg_right hcoef hY])
      dsimp only [L]
      linarith only [hcan,he,le_max_right (H/6) (E*(1+ε)/(1+ε/2))]
    · dsimp only [L]
      linarith only [hcan,le_of_not_gt hh,le_max_left (H/6) (E*(1+ε)/(1+ε/2)),
        mul_nonneg (show 0 ≤ 1+ε by linarith only [hε]) hY]
  have hcond : Y ≤ Real.log r := triplePoint_different_conductor_le ha hb
  have hlog : Real.log ((a+b:ℕ):ℝ) ≤ htCan x := log_sum_le_triplePoint_htCan ha hb hab
  have hr : 0 < (r:ℝ) := by exact_mod_cast Nat.radical_pos _
  have hc : 0 < ((a+b:ℕ):ℝ) := by positivity
  change ((a+b:ℕ):ℝ) ≤ Real.exp L * (r:ℝ)^(1+ε)
  rw [← Real.exp_log hc,Real.rpow_def_of_pos hr,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [hlog,hhighbound,
    mul_le_mul_of_nonneg_left hcond (show 0 ≤ 1+ε by linarith only [hε])]

/-- A classical ABC inequality on triples cut out solely by upper bounds on
their odd prime powers of exponent at least four. The scale is cubic in the
Legendre height, and both constants may depend on K and ε. -/
theorem rational_abc_bound_of_high_prime_powers (K : CompactlyBounded) {ε : ℝ} (hε : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (_ : a.Coprime b),
      let x := triplePoint a b ha hb
      let h := tripodProviders.h x
      x ∈ K.set →
      (∀ p ∈ (a*b*(a+b)).primeFactors.erase 2,
        3 < padicValNat p (a*b*(a+b)) → (p:ℝ)^(padicValNat p (a*b*(a+b))) ≤ c*h^3) →
      ((a+b:ℕ):ℝ) ≤ C * ((radical (a*b*(a+b)) : ℕ) : ℝ) ^ (1+ε) := by
  obtain ⟨t,C,ht,hC,hbound⟩ := rational_abc_bound_of_shellBalance K (α:=1/2) le_rfl (by norm_num) hε
  refine ⟨(t/6)^3,C,by positivity,hC,?_⟩
  intro a b ha hb hab x h hx hpowers
  apply hbound ha hb hab hx
  have h0 : 0 ≤ h := (tripodProviders.localData x).height_nonneg
  apply (tripleShellBalance_le_one a b _).trans
  have hs := tripleShellBalance_one_le_of_prime_powers a b (u:=(t/3)*h) (by positivity) (by
    intro p hp
    by_cases hv : padicValNat p (a*b*(a+b)) ≤ 3
    · exact Or.inl hv
    · right
      linarith only [hpowers p hp (lt_of_not_ge hv)])
  linarith only [hs]

end MochizukiABC
