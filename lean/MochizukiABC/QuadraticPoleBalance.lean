import MochizukiABC.RationalPoleBalance
import MochizukiABC.TateConductorObstruction
import MochizukiABC.PoleComparisonReduction

namespace MochizukiABC.QuadraticLegendre

open Iut Iut.Tripod NumberField

variable (P : CurveProviders) {x : Pt} {n : ℕ} (hn : 2 ≤ n)
  (hj : legendreJ x.1 = (jValue n : Qbar))
include hn hj

/-- Both primes of the quadratic example have full bad fibers in the stable field. -/
theorem stable_bad_support_iff (w : FinitePlace (P.curve x).F) :
    w ∈ (P.localData x).bad ↔ residueChar w = 3 ∨ residueChar w = 5 := by
  classical
  refine ⟨stable_bad_support P hj w, fun h => ?_⟩
  have hneg : padicValRat (residueChar w) (jValue n) < 0 := by
    have hm := exponent_pos hn
    rcases h with h|h
    · rw [h,(pole_orders hn).1]; omega
    · rw [h,(pole_orders hn).2]; omega
  have hv := localData_hv_of_rational_j P x (jValue n) (stable_j_value P hj) w
  have he : (0:ℝ) < ramIdx (P.curve x).F w := by exact_mod_cast ramIdx_pos' w
  have hpos : (0:ℝ) < -(padicValRat (residueChar w) (jValue n) : ℝ) := by exact_mod_cast neg_pos.mpr hneg
  have hlt := hv.symm ▸ mul_pos he ((le_max_right _ _).trans_lt' hpos)
  by_contra hw
  have hnot := mt (mem_localData_bad_iff P x w).mpr hw
  change 0 < ((if h : w ∈ (P.curve x).badAll then (P.tate x).qOrder w h else 0 : ℕ):ℝ) at hlt
  simp [hnot] at hlt

private theorem sum_bad_three_five (g : ℕ → ℝ) :
    (∑ w ∈ (P.localData x).bad, placeWeight (P.curve x).F w * g (residueChar w)) =
      g 3 + g 5 := by
  have h := weighted_sum_over_primes (K := (P.curve x).F) (P.localData x).bad {3,5}
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl <;> decide)
    (fun w => by rw [Finset.mem_insert,Finset.mem_singleton]; exact stable_bad_support_iff P hn hj w) g
  change (∑ w ∈ (show Finset (FinitePlace (P.curve x).F) from (P.localData x).bad), _) = _
  simpa using h

/-- The full finite Tate height is the sum of the two rational pole logarithms. -/
theorem tateHeight_eq :
    P.h x = 2 * (n : ℝ) * Real.log 3 + (exponent n : ℝ) * Real.log 5 := by
  let L := P.localData x
  let F := (P.curve x).F
  let g (p : ℕ) := max 0 (-(padicValRat p (jValue n) : ℝ)) * Real.log p
  have hp : ∀ w : FinitePlace F, (L.hv w : ℝ) =
      ramIdx F w * max 0 (-(padicValRat (residueChar w) (jValue n) : ℝ)) :=
    localData_hv_of_rational_j P x (jValue n) (stable_j_value P hj)
  change (∑ w ∈ L.bad, (L.hv w : ℝ)*L.f w*Real.log (L.p w)) / L.deg = _
  rw [Finset.sum_div]
  calc
    _ = ∑ w ∈ (P.localData x).bad, placeWeight F w * g (residueChar w) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      change (L.hv w : ℝ) * (inertDeg F w : ℝ) * Real.log (residueChar w) / Module.finrank ℚ F = _
      rw [hp w]
      simp only [placeWeight,localDeg,Nat.cast_mul,g]
      ring
    _ = g 3 + g 5 := sum_bad_three_five P hn hj g
    _ = _ := by
      dsimp only [g]
      rw [(pole_orders hn).1,(pole_orders hn).2]
      push_cast
      simp

/-- The two prime fibers give the entire scale correction, with no auxiliary-prime
or degree-dependent error. -/
theorem tripodPoleBalance_eq (u : ℝ) :
    tripodPoleBalance P x u = P.h x -
      6 * (max (Real.log 3) (Real.log u-Real.log 2) + max (Real.log 5) (Real.log u-Real.log 2)) := by
  classical
  let F := (P.curve x).F
  let L := P.localData x
  let g (p : ℕ) := max (Real.log p) (Real.log u-Real.log 2)
  have hodd : oddTatePlaces P x = L.bad := by
    apply Finset.filter_true_of_mem
    intro w hw
    have : residueChar w = 3 ∨ residueChar w = 5 := stable_bad_support P hj w hw
    omega
  change (∑ w ∈ oddTatePlaces P x, tatePoleTerm P x u w) =
    (∑ w ∈ L.bad, (L.hv w:ℝ)*L.f w*Real.log (L.p w))/L.deg - 6*(g 3+g 5)
  rw [hodd,← sum_bad_three_five P hn hj g,Finset.sum_div,Finset.mul_sum]
  change _ = (∑ w ∈ L.bad, _) - ∑ w ∈ L.bad, _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  change placeWeight F w * ((L.hv w : ℝ) / ramIdx F w * Real.log (residueChar w) - 6*g (residueChar w)) =
    (L.hv w : ℝ) * inertDeg F w * Real.log (residueChar w) / Module.finrank ℚ F -
      6*(placeWeight F w*g (residueChar w))
  have he : (ramIdx F w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  unfold placeWeight localDeg
  push_cast
  field_simp


omit hn in
/-- Every admissible prime retains both bad fibers. -/
theorem localPoleBalance_eq {ℓ : ℕ} {hp : ℓ.Prime} (A : AdmissibleLegendrePrime x hp) (u : ℝ) :
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    localPoleBalance D u = tripodPoleBalance tripodProviders x u := by
  dsimp only
  rw [localPoleBalance_eq_retained x A u]
  change (∑ w ∈ (oddTatePlaces tripodProviders x).filter _, _) =
    ∑ w ∈ oddTatePlaces tripodProviders x, _
  rw [Finset.filter_true_of_mem]
  intro w hw
  have hs := stable_bad_support tripodProviders hj w (Finset.mem_filter.mp hw).1
  change residueChar w = 3 ∨ residueChar w = 5 at hs
  have h7 := A.seven
  omega

omit hn hj in
/-- Through the entire range 0 < u ≤ Ch, the ratio of signed pole balance
to Tate height tends uniformly to one. -/
theorem linearScale_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ {n : ℕ} (_ : 2 ≤ n) {x : Pt} (_ : legendreJ x.1 = (jValue n : Qbar)),
      B < P.h x → ∀ u : ℝ, 0 < u → u ≤ C * P.h x →
        (1-ε) * P.h x < tripodPoleBalance P x u ∧ tripodPoleBalance P x u ≤ P.h x := by
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show 0 < ε/(24*C) by positivity))
  refine ⟨max T 5 / C,?_⟩
  intro n hn x hj hh u hu hub
  have hhigh := (div_lt_iff₀ hC).mp hh
  rw [mul_comm _ C] at hhigh
  have h5 : (5:ℝ) < C*P.h x := (le_max_right _ _).trans_lt hhigh
  have hprod : 0 < C*P.h x := by linarith only [h5]
  have hx : 0 < P.h x := pos_of_mul_pos_right hprod hC.le
  have hlog := hT _ ((le_max_left _ _).trans hhigh.le)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by linarith only [h5])),
    id_eq,Real.norm_eq_abs,abs_of_nonneg hprod.le] at hlog
  have hcut : Real.log u-Real.log 2 ≤ Real.log (C*P.h x) := by
    linarith only [Real.log_le_log hu hub,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have h₅ := Real.log_le_log (by norm_num : 0 < (5:ℝ)) h5.le
  have h₃ := Real.log_le_log (by norm_num : 0 < (3:ℝ)) (le_trans (by norm_num : (3:ℝ) ≤ 5) h5.le)
  have hbound := add_le_add (max_le h₃ hcut) (max_le h₅ hcut)
  have hpos : 0 < ε*P.h x := mul_pos hε hx
  have hcoef : ε/(24*C) * (C*P.h x) = ε*P.h x/24 := by field_simp
  rw [hcoef] at hlog
  rw [tripodPoleBalance_eq P hn hj]
  constructor
  · linarith only [hbound,hlog,hpos]
  · exact sub_le_self _ (mul_nonneg (by norm_num) (add_nonneg
      ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)).trans (le_max_left _ _))
      ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5)).trans (le_max_left _ _))))

omit hn hj in
/-- Arbitrarily high degree-two points in a single fixed compact set have a genuine
admissible prime in the linear window, and positive excess throughout that window
at any prescribed fraction below the full height. -/
theorem unbounded_linear_pole_excess (H : ℝ) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ (n : ℕ) (x : Pt), 2 ≤ n ∧ x.1*(1-x.1) = (parameter n : Qbar) ∧
      legendreJ x.1 = (jValue n : Qbar) ∧ deg x.1 = 2 ∧
      x ∈ compact.set ∩ ptLE 2 ∧ H < tripodProviders.h x ∧
      (∃ (ℓ : ℕ) (hp : ℓ.Prime), Nonempty (AdmissibleLegendrePrime x hp) ∧
        (C/10)*tripodProviders.h x ≤ ℓ ∧ (ℓ:ℝ) ≤ C*tripodProviders.h x) ∧
      ∀ u : ℝ, 0 < u → u ≤ C * tripodProviders.h x →
        (1-ε) * tripodProviders.h x < tripodPoleBalance tripodProviders x u := by
  let P := tripodProviders
  obtain ⟨B,hB⟩ := linearScale_bound P hC hε
  obtain ⟨E,hE⟩ := exists_admissible_linear_prime compact 2 hC
  let T := max H (max B E)
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (T/(2*Real.log 3))
  let n := k+2
  have hn : 2 ≤ n := by dsimp [n]; omega
  obtain ⟨x,hd,hrel,hj⟩ := exists_point n
  have hh : T < P.h x := by
    rw [tateHeight_eq P hn hj]
    have hkn : (k:ℝ) ≤ n := by dsimp [n]; exact_mod_cast Nat.le_add_right k 2
    linarith only [(div_lt_iff₀ (by positivity : 0 < 2*Real.log 3)).mp hk,
      mul_le_mul_of_nonneg_right hkn hl.le,
      mul_nonneg (Nat.cast_nonneg (exponent n)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5))]
  have hmem : x ∈ compact.set ∩ ptLE 2 := ⟨mem_compact hrel,hd.le⟩
  obtain ⟨ℓ,hp,A,hlo,hhi,_⟩ := hE x hmem (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hh)
  exact ⟨n,x,hn,hrel,hj,hd,hmem,(le_max_left _ _).trans_lt hh,⟨ℓ,hp,⟨A⟩,hlo,hhi⟩,
    fun u hu hupper => (hB hn hj (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hh) u hu hupper).1⟩


omit hn hj in
/-- A generator of the actual tripod field whose square is an integer radicand
with the known square divisor from the denominator already removed. -/
theorem quadratic_field_radicand {n : ℕ} {x : Pt} (hx : x.1*(1-x.1) = (parameter n : Qbar)) :
    let m := exponent n
    let z := (5:Qbar)^((m+1)/2) * (2*x.1-1)
    fieldOf x.1 = fieldOf z ∧ z^2 = (5:Qbar)^(m%2) * ((5:Qbar)^m-4*(3:Qbar)^n) := by
  let m := exponent n
  let k := (m+1)/2
  let z := (5:Qbar)^k * (2*x.1-1)
  change fieldOf x.1 = fieldOf z ∧ z^2 = _
  constructor
  · apply le_antisymm <;> apply IntermediateField.adjoin_simple_le_iff.mpr
    · let K := fieldOf z
      have hz : z ∈ K := IntermediateField.mem_adjoin_simple_self ℚ z
      have he : x.1 = (z/(5:Qbar)^k + 1)/2 := by
        dsimp only [z]
        field_simp
        ring
      rw [he]
      exact K.div_mem (K.add_mem (K.div_mem hz (pow_mem (K.natCast_mem 5) k)) K.one_mem)
        (K.natCast_mem 2)
    · let K := fieldOf x.1
      exact K.mul_mem (pow_mem (K.natCast_mem 5) k)
        (K.sub_mem (K.mul_mem (K.natCast_mem 2) (IntermediateField.mem_adjoin_simple_self ℚ x.1)) K.one_mem)
  · have hrel : x.1*(1-x.1) * (5:Qbar)^m = (3:Qbar)^n := by
      rw [hx]
      simp [parameter,m]
    have hsq : (2*x.1-1)^2 * (5:Qbar)^m = (5:Qbar)^m - 4*(3:Qbar)^n := by
      linear_combination -4*hrel
    have hk : k*2 = m + m%2 := by dsimp [k]; omega
    change ((5:Qbar)^k * (2*x.1-1))^2 = _
    rw [mul_pow,← pow_mul,hk,pow_add,← hsq]
    ring


/-- The integral radicand of the quadratic field after removing the known
square power of 5. Its prime valuations can be read from integers. -/
def radicand (n : ℕ) : ℤ :=
  (5:ℤ)^(exponent n % 2) * (5^exponent n - 4*3^n)

omit hn hj in
/-- A rational square in a quadratic number field can have odd p-adic order
only when the absolute ramification index at the place over p is two. -/
private theorem ramIdx_eq_two_of_rational_square {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {q : ℚ} {z : K} (hz : z^2 = (q:K))
    (w : FinitePlace K) (ho : Odd (padicValRat (residueChar w) q)) : ramIdx K w = 2 := by
  by_contra hne
  have he2 := ramIdx_le_finrank w
  rw [hd] at he2
  have he : ramIdx K w = 1 := by
    have := ramIdx_pos' w
    omega
  have hq : q ≠ 0 := by
    intro h
    rw [h,padicValRat.zero] at ho
    exact (by decide : ¬ Odd (0:ℤ)) ho
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at hz
    exact hq (Rat.cast_eq_zero.mp hz.symm)
  let y := FinitePlace.embedding w.maximalIdeal z
  have hy : y ≠ 0 := (map_ne_zero _).mpr hz0
  have hy2 : y^2 = (q : completionAt K w) := by
    rw [← map_pow,hz,map_ratCast]
  haveI : Fact (residueChar w).Prime := ⟨residueChar_prime w⟩
  obtain ⟨a, ha, _⟩ := LocalConstruct.exists_pow_eq_zpow_mul (w := w) (p := residueChar w)
    rfl hy (dvd_refl _)
  rw [he,Nat.cast_one,one_mul] at ha
  have hv := ordp_pow' w y 2
  rw [hy2,ordp_ratCast,← ha] at hv
  have hev : padicValRat (residueChar w) q = 2*a := by exact_mod_cast hv
  obtain ⟨b,hb⟩ := ho
  omega

omit hn hj in
/-- Every place of the actual tripodal field above a prime of odd valuation
of the explicit radicand is ramified with absolute index two. -/
theorem ramIdx_tpd_of_radicand_odd {n : ℕ} {x : Pt} (hx : x.1*(1-x.1) = (parameter n : Qbar))
    (hd : deg x.1 = 2) (w : FinitePlace (tpd P x))
    (ho : Odd (padicValRat (residueChar w) (radicand n : ℚ))) : ramIdx (tpd P x) w = 2 := by
  let y : fieldOf x.1 := (5:fieldOf x.1)^((exponent n+1)/2) * (2*gen x.1-1)
  have hy : y^2 = (radicand n : fieldOf x.1) := by
    apply Subtype.ext
    change ((5:Qbar)^((exponent n+1)/2) * (2*x.1-1))^2 = (radicand n : Qbar)
    simpa only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sub] using
      (quadratic_field_radicand hx).2
  apply ramIdx_eq_two_of_rational_square (z := (tpdEquiv P x).symm y) ((finrank_tpd P x).trans hd) _ w ho
  rw [← map_pow,hy,map_intCast,Rat.cast_intCast]


omit hn hj in
/-- The radicand is negative and congruent to one modulo four. The odd
square factors affecting its squarefree part are not removed by this calculation. -/
theorem radicand_sign_mod_four (n : ℕ) : radicand n < 0 ∧ radicand n ≡ 1 [ZMOD 4] := by
  have hpow := Nat.pow_log_le_self 5 (show (3 : ℕ)^n ≠ 0 by positivity)
  change 5^(exponent n) ≤ 3^n at hpow
  have he : (5:ℤ)^(exponent n) ≤ (3:ℤ)^n := by exact_mod_cast hpow
  constructor
  · apply mul_neg_of_pos_of_neg (by positivity : (0:ℤ) < 5^(exponent n % 2))
    linarith only [he,pow_pos (by decide : (0:ℤ) < 3) n]
  · have hf : (5:ℤ) ≡ 1 [ZMOD 4] := by decide
    have hz : (4:ℤ)*3^n ≡ 0 [ZMOD 4] := by
      simpa using (show (4:ℤ) ≡ 0 [ZMOD 4] by decide).mul_right (3^n)
    simpa [radicand] using (hf.pow (exponent n % 2)).mul ((hf.pow (exponent n)).sub hz)

/-- Expressing the height in terms of the denominator separates its bounded
archimedean correction, since the defining ratio lies in [1,5). -/
theorem tateHeight_eq_denominator :
    P.h x = 3*(exponent n:ℝ)*Real.log 5 + 2*Real.log (parameter n : ℝ) := by
  rw [tateHeight_eq P hn hj]
  have hp : (parameter n : ℝ) = (3:ℝ)^n/(5:ℝ)^(exponent n) := by simp [parameter]
  rw [hp,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  ring

omit hn hj in
/-- Uniformly sublinear excess itself fails on the fixed degree-two compact at
the scale used in the linear prime selection. -/
theorem not_sublinear_tripodPoleBalance :
    ¬ (∀ t : ℝ, 0 < t → ∃ H : ℝ, ∀ x ∈ compact.set ∩ ptLE 2, H < tripodProviders.h x →
      tripodPoleBalance tripodProviders x ((t/10)*tripodProviders.h x) ≤ t*tripodProviders.h x) := by
  intro h
  obtain ⟨H,hH⟩ := h (1/2) (by norm_num)
  obtain ⟨_,x,_,_,_,_,hx,hh,_,hbad⟩ := unbounded_linear_pole_excess (max H 0)
    (C:=1/2) (ε:=1/2) (by norm_num) (by norm_num)
  have hx0 : 0 < tripodProviders.h x := (le_max_right H 0).trans_lt hh
  have high := hH x hx ((le_max_left H 0).trans_lt hh)
  have hlow := hbad ((1/2/10)*tripodProviders.h x) (by positivity) (by linarith)
  linarith only [high,hlow]

end MochizukiABC.QuadraticLegendre
