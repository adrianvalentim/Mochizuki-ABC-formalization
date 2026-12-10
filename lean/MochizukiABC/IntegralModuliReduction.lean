import MochizukiABC.IntegralModuliShell
import MochizukiABC.LegendreCuspOrder

/-! # What ramification does an integral j-invariant force?

At residue characteristic at least five the two divisibility tests are
necessary and sufficient for some curve of the given invariant to have
good reduction at the specified place. The twist may depend on the place.
-/
namespace MochizukiABC

open Iut Iut.Tripod NumberField WeierstrassCurve WithZero
open scoped WithZero Valued

private def shortModel {F : Type*} [Field F] (A B : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -3*A, -2*B⟩

private theorem shortModel_invariants {F : Type*} [Field F] (A B : F) :
    (shortModel A B).c₄ = 144*A ∧ (shortModel A B).Δ = 1728*(A^3-B^2) := by
  constructor <;> simp [shortModel, c₄, Δ, b₂, b₄, b₆, b₈] <;> ring

/-- For an integral invariant other than 0 or 1728 at a place above a
prime at least five, the two orders characterize existence of a curve
with that invariant and good reduction over the same field. -/
theorem exists_goodReduction_with_j_iff {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) (hp : 5 ≤ residueChar w) {x : F} (hx : x ≠ 0)
    (hx' : x-1728 ≠ 0) (hint : w.maximalIdeal.valuation F x ≤ 1) :
    (∃ (E : WeierstrassCurve F) (hE : E.IsElliptic), @j F _ E hE = x ∧ HasGoodReductionAt E w) ↔
      (3:ℤ) ∣ log (w.maximalIdeal.valuation F x) ∧
      (2:ℤ) ∣ log (w.maximalIdeal.valuation F (x-1728)) := by
  constructor
  · rintro ⟨E,hE,rfl,hg⟩
    exact goodReduction_elliptic_orders E w hg
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  let v := w.maximalIdeal.valuation F
  let t := x-1728
  have h2 : v 2 = 1 := valuation_two_eq_one w (by omega)
  have h3 : v 3 = 1 := valuation_three_eq_one w (by omega)
  have hc : v 1728 = 1 := by
    rw [show (1728:F) = 2^6*3^3 by norm_num, map_mul, map_pow, map_pow, h2, h3]; simp
  have hxv : v x = exp (3*a) := ha ▸ (exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm
  have htv : v t = exp (2*b) := hb ▸ (exp_log ((Valuation.ne_zero_iff _).mpr hx')).symm
  have htint : v t ≤ 1 := (v.map_sub x 1728).trans (max_le hint hc.le)
  change v x ≤ 1 at hint
  rw [hxv, ← exp_zero, exp_le_exp] at hint
  rw [htv, ← exp_zero, exp_le_exp] at htint
  obtain ⟨π,hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer F
  let d := π^(a+b)
  have hd : v d = exp (-(a+b)) := by
    change v (π^(a+b)) = _
    rw [map_zpow₀, show v π = exp (-1:ℤ) from hπ, ← exp_zsmul, zsmul_eq_mul, mul_neg_one]
    congr 2
  let A := x*t*d^2
  let B := x*t^2*d^3
  have hA : v A = exp a := by
    simp only [A,map_mul,map_pow,hxv,htv,hd,← exp_nsmul,← exp_add,nsmul_eq_mul]
    congr 1; ring
  have hB : v B = exp b := by
    simp only [B,map_mul,map_pow,hxv,htv,hd,← exp_nsmul,← exp_add,nsmul_eq_mul]
    congr 1; ring
  let E := shortModel A B
  have hinv := shortModel_invariants A B
  have hΔ : E.Δ = 1728^2*x^2*t^3*d^6 := by rw [hinv.2]; dsimp [A,B,t]; ring
  have hunit : v E.Δ = 1 := by
    rw [hΔ]
    simp only [map_mul,map_pow,hc,hxv,htv,hd,one_pow,one_mul,← exp_nsmul,← exp_add,nsmul_eq_mul]
    rw [← exp_zero]; congr 1; ring
  have hne : E.Δ ≠ 0 := fun h => by simp [h] at hunit
  haveI : E.IsElliptic := (isElliptic_iff E).mpr (isUnit_iff_ne_zero.mpr hne)
  have hgood : IsGoodModel v E := by
    refine ⟨⟨by simp [E,shortModel],by simp [E,shortModel],by simp [E,shortModel],?_,?_⟩,hunit⟩
    · change v (-3*A) ≤ 1
      rw [map_mul,Valuation.map_neg,h3,one_mul,hA,← exp_zero,exp_le_exp]; omega
    · change v (-2*B) ≤ 1
      rw [map_mul,Valuation.map_neg,h2,one_mul,hB,← exp_zero,exp_le_exp]; omega
  refine ⟨E,inferInstance,?_,1,?_⟩
  · rw [j_eq_inv_Δ_mul, inv_mul_eq_iff_eq_mul₀ hne, hinv.1, hΔ]
    dsimp [A]; ring
  · rw [one_smul]
    exact hasGoodReduction_baseChange_of_isGoodModel _ w hgood

/-- After an arbitrary base extension it is the *relative* ramification
index that must clear the two denominators. The curve can be chosen anew. -/
theorem exists_goodReduction_over_iff {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {w : FinitePlace L} {v : FinitePlace K}
    (hw : FinitePlace.LiesOver w v) (hp : 5 ≤ residueChar v) {x : K}
    (hx : x ≠ 0) (hx' : x-1728 ≠ 0) (hint : v.maximalIdeal.valuation K x ≤ 1) :
    (∃ (E : WeierstrassCurve L) (hE : E.IsElliptic),
      @j L _ E hE = algebraMap K L x ∧ HasGoodReductionAt E w) ↔
      (3:ℤ) ∣ (relRamIdx w v:ℤ)*log (v.maximalIdeal.valuation K x) ∧
      (2:ℤ) ∣ (relRamIdx w v:ℤ)*log (v.maximalIdeal.valuation K (x-1728)) := by
  have hsub : algebraMap K L x - 1728 = algebraMap K L (x-1728) := by rw [map_sub,map_ofNat]
  rw [exists_goodReduction_with_j_iff w (residueChar_eq_of_liesOver hw ▸ hp)
    ((map_ne_zero (algebraMap K L)).mpr hx) (hsub ▸ (map_ne_zero (algebraMap K L)).mpr hx')
    ((valuation_algebraMap_le_one_iff hw x).mpr hint),hsub]
  simp only [valuation_algebraMap_eq_pow hw,log_pow,nsmul_eq_mul,relRamIdx]

private theorem goodModel_of_roots {F : Type*} [Field F] [NumberField F]
    {x A B : F} (hA : A^3 = x) (hB : B^2 = x-1728) :
    ∃ (E : WeierstrassCurve F) (hE : E.IsElliptic), @j F _ E hE = x ∧ E.Δ = 1728^2 ∧
      ∀ w : FinitePlace F, 5 ≤ residueChar w → w.maximalIdeal.valuation F x ≤ 1 → HasGoodReductionAt E w := by
  let E := shortModel A B
  have h := shortModel_invariants A B
  have hd : E.Δ = 1728^2 := by rw [h.2,hA,hB]; ring
  have hn : E.Δ ≠ 0 := hd ▸ (by norm_num)
  haveI : E.IsElliptic := (isElliptic_iff E).mpr (isUnit_iff_ne_zero.mpr hn)
  refine ⟨E,inferInstance,?_,hd,?_⟩
  · rw [j_eq_inv_Δ_mul,inv_mul_eq_iff_eq_mul₀ hn,h.1,hd,mul_pow,hA]; ring
  intro w hp hi
  let v := w.maximalIdeal.valuation F
  have h2 : v 2 = 1 := valuation_two_eq_one w (by omega)
  have h3 : v 3 = 1 := valuation_three_eq_one w (by omega)
  have hc : v 1728 = 1 := by
    rw [show (1728:F) = 2^6*3^3 by norm_num,map_mul,map_pow,map_pow,h2,h3]; simp
  have ha : v A ≤ 1 := (pow_le_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp
    (by simpa only [← map_pow,hA] using hi)
  have hb : v B ≤ 1 := (pow_le_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp
    (by rw [← map_pow,hB]; exact (v.map_sub _ _).trans (max_le hi hc.le))
  refine ⟨1,?_⟩
  rw [one_smul]
  apply hasGoodReduction_baseChange_of_isGoodModel
  refine ⟨⟨by simp [E,shortModel],by simp [E,shortModel],by simp [E,shortModel],?_,?_⟩,?_⟩
  · change v (-3*A) ≤ 1
    rwa [map_mul,Valuation.map_neg,h3,one_mul]
  · change v (-2*B) ≤ 1
    rwa [map_mul,Valuation.map_neg,h2,one_mul]
  · change v E.Δ = 1
    rw [hd,map_pow,hc,one_pow]

open Polynomial IntermediateField in
/-- A single extension of degree at most six and a single model suffice
simultaneously at all integral places of residue characteristic at least
five. Its discriminant in the displayed equation is the constant 1728². -/
theorem exists_good_model_extension_le_six {F : Type*} [Field F] [NumberField F]
    {x : F} (hx : x ≠ 0) (hx' : x-1728 ≠ 0) :
    ∃ (L : IntermediateField F (AlgebraicClosure F)) (_ : NumberField L),
      Module.finrank F L ≤ 6 ∧
      ∃ (E : WeierstrassCurve L) (hE : E.IsElliptic), @j L _ E hE = algebraMap F L x ∧
        E.Δ = 1728^2 ∧ ∀ w : FinitePlace L, 5 ≤ residueChar w →
          w.maximalIdeal.valuation L (algebraMap F L x) ≤ 1 → HasGoodReductionAt E w := by
  let c := x^2*(x-1728)^3
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) c) (by decide : 0 < 6)
  let P : F[X] := X^6-C c
  have hp : P ≠ 0 := X_pow_sub_C_ne_zero (by decide) c
  have he : aeval s P = 0 := by simp [P,hs]
  have hi := Algebra.IsIntegral.isIntegral (R := F) s
  let L := F⟮s⟯
  letI : FiniteDimensional F L := adjoin.finiteDimensional hi
  letI : FiniteDimensional ℚ L := Module.Finite.trans F L
  letI : NumberField L := ⟨⟩
  refine ⟨L,inferInstance,?_,?_⟩
  · change Module.finrank F F⟮s⟯ ≤ 6
    rw [adjoin.finrank hi,← show P.natDegree = 6 from natDegree_X_pow_sub_C]
    exact natDegree_le_of_dvd (minpoly.dvd F s he) hp
  let z : L := ⟨s,mem_adjoin_simple_self F s⟩
  let y := algebraMap F L x
  have hy : y ≠ 0 := (_root_.map_ne_zero (algebraMap F L)).mpr hx
  have ht : y-1728 ≠ 0 := by simpa only [y,map_sub,map_ofNat] using (_root_.map_ne_zero (algebraMap F L)).mpr hx'
  have hz : z^6 = y^2*(y-1728)^3 := by
    apply Subtype.ext
    have hcast : ((1728:L):AlgebraicClosure F) = 1728 := map_ofNat L.subtype 1728
    simpa [z,y,c,map_ofNat,hcast] using hs
  apply goodModel_of_roots (A := y*(y-1728)/z^2) (B := y*(y-1728)^2/z^3)
  · rw [div_pow,← pow_mul,show 2*3 = 6 by decide,hz]
    field_simp; ring
  · rw [div_pow,← pow_mul,show 3*2 = 6 by decide,hz]
    field_simp; ring

open Iut.LocalTheory in
/-- For a rational invariant a failed order test at p forces the corresponding
factor of the field degree if every place over p has good reduction. -/
theorem rational_goodReduction_degree_factors {L : Type*} [Field L] [NumberField L]
    (E : WeierstrassCurve L) [E.IsElliptic] {q : ℚ} (hq : q ≠ 0) (hq' : q-1728 ≠ 0)
    (hj : E.j = (q:L)) {p : ℕ} (hp : p.Prime)
    (hg : ∀ w : FinitePlace L, residueChar w = p → HasGoodReductionAt E w) :
    (¬ (3:ℤ) ∣ padicValRat p q → 3 ∣ Module.finrank ℚ L) ∧
    (¬ (2:ℤ) ∣ padicValRat p (q-1728) → 2 ∣ Module.finrank ℚ L) := by
  classical
  haveI : Finite {w : FinitePlace L // residueChar w = p} := LocalConstruct.fiber_finite (K := L) p
  letI := Fintype.ofFinite {w : FinitePlace L // residueChar w = p}
  have h (w : {w : FinitePlace L // residueChar w = p}) := goodReduction_elliptic_orders E w.1 (hg _ w.2)
  have hs : (q:L)-1728 = ((q-1728:ℚ):L) := by push_cast; rfl
  simp only [hj,hs,valuation_ratCast_eq_exp _ hq,valuation_ratCast_eq_exp _ hq',
    log_exp,Int.dvd_neg] at h
  rw [← sum_localDeg L p hp]
  constructor <;> intro hn <;> apply Finset.dvd_sum <;> intro w _ <;> apply dvd_mul_of_dvd_left
  · exact_mod_cast ((show Prime (3:ℤ) by norm_num).dvd_mul.mp (h w).1).resolve_right (by rwa [w.2])
  · exact_mod_cast ((show Prime (2:ℤ) by norm_num).dvd_mul.mp (h w).2).resolve_right (by rwa [w.2])

/-- Six is optimal for simultaneous good reduction at the integral primes:
j = 7/19 forces a factor 3 at 7 and a factor 2 at 13 in the global degree. -/
theorem goodReduction_seven_nineteenths_degree {L : Type*} [Field L] [NumberField L]
    (E : WeierstrassCurve L) [E.IsElliptic] (hj : E.j = ((7/19:ℚ):L))
    (hg : ∀ w : FinitePlace L, residueChar w = 7 ∨ residueChar w = 13 → HasGoodReductionAt E w) :
    6 ∣ Module.finrank ℚ L := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h7 : padicValRat 7 (7/19) = 1 := by
    have h19 : padicValRat 7 19 = 0 := by
      change padicValRat 7 ((19:ℕ):ℚ) = 0
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (by decide : ¬ 7 ∣ 19)]; rfl
    rw [padicValRat.div (by norm_num) (by norm_num),show padicValRat 7 7 = 1 from padicValRat.self (by decide : 1 < 7),h19,sub_zero]
  have h13 : padicValRat 13 (7/19-1728) = 1 := by
    have unit (n : ℕ) (hn : ¬ 13 ∣ n) : padicValRat 13 (n:ℚ) = 0 := by
      rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hn]; rfl
    rw [show (7/19-1728:ℚ) = -(13*2525/19) by norm_num,padicValRat.neg,
      padicValRat.div (by norm_num) (by norm_num),padicValRat.mul (by norm_num) (by norm_num),
      show padicValRat 13 13 = 1 from padicValRat.self (by decide : 1 < 13)]
    norm_num [show padicValRat 13 2525 = 0 from unit 2525 (by decide),
      show padicValRat 13 19 = 0 from unit 19 (by decide)]
  apply (show Nat.Coprime 3 2 by decide).mul_dvd_of_dvd_of_dvd
  · apply (rational_goodReduction_degree_factors E (by norm_num) (by norm_num) hj
      (by decide : Nat.Prime 7) (fun w hw => hg w (Or.inl hw))).1
    rw [h7]; decide
  · apply (rational_goodReduction_degree_factors E (by norm_num) (by norm_num) hj
      (by decide : Nat.Prime 13) (fun w hw => hg w (Or.inr hw))).2
    rw [h13]; decide

/-- The `j-1728` term is a square over every field carrying the Legendre
parameter, including at primes where the curve has a pole. -/
theorem legendreJ_sub_1728_square {F : Type*} [Field F] {l : F} (h0 : l ≠ 0) (h1 : l ≠ 1) :
    legendreJ l - 1728 = (8*(l+1)*(2*l-1)*(l-2)/(l*(l-1)))^2 := by
  rw [legendreJ]
  field_simp [h0,sub_ne_zero.mpr h1]
  ring

/-- Once a Legendre parameter is defined over the moduli field, neither
elliptic point contributes to the three-point lower bound at any place. -/
theorem ellipticPointRadius_zero_of_legendre (D : InitialThetaData.{0})
    {l : D.Fmod} (h0 : l ≠ 0) (h1 : l ≠ 1) (hj : D.jmod = legendreJ l)
    (w : FinitePlace D.Fmod) : ellipticPointRadius D w = 0 := by
  let v := w.maximalIdeal.valuation D.Fmod
  unfold ellipticPointRadius
  rw [hj]
  split_ifs with h h3 h2
  all_goals try rfl
  · exfalso; apply h2
    rw [legendreJ_sub_1728_square h0 h1,map_pow,log_pow,nsmul_eq_mul]
    exact dvd_mul_right _ _
  · exfalso; apply h3
    have h256 : v 256 = 1 := by
      rw [show (256:D.Fmod) = 2^8 by norm_num,map_pow,
        show v 2 = 1 from valuation_two_eq_one w (by obtain ⟨hp,_⟩ := h; omega),one_pow]
    by_cases hz : v (legendreJ l) = 0
    · change (3:ℤ) ∣ log (v (legendreJ l)); simp [hz]
    have hl := legendreBound_le_max_log_valuation_legendreJ v h0 h1 h256 hz
    have hn : log (v (legendreJ l)) ≤ 0 := by simpa using (log_le_log hz one_ne_zero).mpr h.2
    unfold legendreBound at hl
    have hv := (valuation_legendreJ_ne_zero_iff v h0 h1).mp hz
    rw [log_valuation_legendreJ v h0 h1 hv,h256,log_one]
    have hn' : log (v (l-1)) ≤ 0 := by
      have hunit : v l ≤ 1 := by
        apply (log_le_log ((Valuation.ne_zero_iff v).mpr h0) one_ne_zero).mp
        rw [log_one]; omega
      simpa using (log_le_log ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr h1)) one_ne_zero).mpr
        ((v.map_sub l 1).trans (max_le hunit (by simp)))
    refine ⟨log (v (l^2-l+1)),?_⟩
    omega

/-- A prime at which every moduli place is integral gives zero in the
entire three-point certificate when the Legendre parameter descends,
regardless of the exponents used in the pole estimate. -/
theorem threePointShellBound_zero_of_legendre_integral (D : InitialThetaData.{0})
    {l : D.Fmod} (h0 : l ≠ 0) (h1 : l ≠ 1) (hj : D.jmod = legendreJ l)
    (p : Nat.Primes) (hi : ∀ v : Iut.LocalTheory.Fiber D.Fmod (.finite p),
      (Iut.LocalTheory.fiberPlace D.Fmod v).maximalIdeal.valuation D.Fmod D.jmod ≤ 1)
    (n : FinitePlace D.Fmod → ℕ) : threePointShellBound D p n = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  let u := Iut.LocalTheory.fiberPlace D.Fmod v
  let z := u.maximalIdeal.valuation D.Fmod D.jmod
  have hm : moduliPoleOrder D u = 0 := by
    change (log z).toNat = 0
    by_cases hz : z = 0
    · simp [hz]
    have hn : log z ≤ 0 := by simpa using (log_le_log hz one_ne_zero).mpr (hi v)
    omega
  have hd : torsionPoleIndex D.ℓ 0 = 1 := by
    rw [torsionPoleIndex,Nat.gcd_zero_right]
    exact Nat.div_self (Nat.mul_pos (by decide : 0 < 3) D.prime.ℓ_prime.pos)
  have hn : 1+(n u:ℝ) ≤ (p:ℝ)^(n u) := by
    have hnat : n u + 1 ≤ (p:ℕ)^(n u) := (n u).lt_two_pow_self.trans_le (Nat.pow_le_pow_left p.2.two_le _)
    rw [add_comm]; exact_mod_cast hnat
  have hterm : poleRadiusTerm D p u (n u) ≤ 0 := by
    simpa [poleRadiusTerm,hm,hd,sub_nonpos] using hn
  change _ * (max (poleRadiusTerm D p u (n u)) (ellipticPointRadius D u) * _) = 0
  rw [ellipticPointRadius_zero_of_legendre D h0 h1 hj,max_eq_right hterm,zero_mul,mul_zero]

end MochizukiABC
