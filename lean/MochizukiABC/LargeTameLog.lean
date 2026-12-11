import Iut.LogLink.Local
import MochizukiABC.WildShell
import MochizukiABC.ProcessionGaloisSaturation

/-! Local logarithms in the fixed-label test of IUT IV, Step (v).
All valuations in the integer computations are multiplied by the absolute
ramification index. The analytic argument uses the actual p-adic logarithm. -/

namespace MochizukiABC.LargeTame

open Iut Iut.LocalConstruct NumberField PadicLogVolume
noncomputable section

abbrev e : ℕ := 121060843
abbrev p : Nat.Primes := ⟨7, by decide⟩

theorem arithmetic :
    Nat.Prime e ∧ Nat.Coprime e (2*48*480) ∧ Nat.Coprime 30 e ∧
    7^15-1 = 2*3^2*19*31*2801*159871 ∧ Nat.Prime 19 ∧ Nat.Prime 31 ∧
    Nat.Prime 2801 ∧ Nat.Prime 159871 ∧ (7^15 - 1 : ℕ) % e ≠ 0 ∧
    (7 : ZMod 5)^15 = 3 ∧
    (Finset.univ.filter fun z : ZMod 5 × ZMod 5 =>
      z.2^2 = z.1*(z.1-1)*(z.1-3)).card + 1 = 4 ∧ (e : ℕ) % 4 = 3 := by
  refine ⟨by norm_num [e], by decide, by decide, by decide, by decide,
    by decide, by norm_num, by norm_num, by decide, by decide, by decide, by decide⟩

def powerCost (m j : ℕ) : ℤ := 7^j * (m : ℤ) - (e : ℤ)*j
def termCost (m n : ℕ) : ℤ := (n : ℤ)*m - (e : ℤ)*n.factorization 7

/-- The least denominator exponent j has a unique dominant term. -/
theorem peak (m : ℕ) (hm : 0 < m) :
    ∃ j : ℕ, j ≤ 9 ∧ e < 6 * (7^j * m) ∧
      (∀ i, i < j → 6 * (7^i * m) < e) ∧
      ∀ n : ℕ, 0 < n → n ≠ 7^j → powerCost m j < termCost m n := by
  have h9 : e < 6 * (7^9 * m) := by unfold e; omega
  have hex : ∃ i : ℕ, e < 6 * (7^i * m) := ⟨9,h9⟩
  let j := Nat.find hex
  have hj : e < 6 * (7^j * m) := Nat.find_spec hex
  have hsmall (i) (hi : i < j) : 6 * (7^i * m) < e := by
    have := Nat.find_min hex hi
    unfold e at *
    omega
  refine ⟨j, Nat.find_min' hex h9, hj, hsmall, ?_⟩
  have diff (i) : powerCost m (i+1) - powerCost m i = ((6 * (7^i * m) : ℕ) : ℤ) - e := by
    simp only [powerCost, pow_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
    push_cast
    ring
  have hdown : StrictAntiOn (powerCost m) (Set.Iic j) := by
    apply strictAntiOn_Iic_of_succ_lt
    intro i hi
    have h := hsmall i hi
    have hd := diff i
    change powerCost m (i+1) < powerCost m i
    omega
  have hup : StrictMono (fun d => powerCost m (j+d)) := by
    apply strictMono_nat_of_lt_succ
    intro d
    have hd := diff (j+d)
    have h := hj.trans_le (Nat.mul_le_mul_left 6
      (Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0 < 7) (Nat.le_add_right j d))))
    rw [← Nat.add_assoc]
    omega
  have hmin (i) (hi : i ≠ j) : powerCost m j < powerCost m i := by
    rcases lt_or_gt_of_ne hi with h|h
    · exact hdown h.le (Set.mem_Iic.mpr (le_refl j)) h
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt h
    simpa [hd,Nat.add_assoc] using hup (Nat.zero_lt_succ d)
  intro n hn hne
  let i := n.factorization 7
  have hle : 7^i ≤ n := Nat.ordProj_le 7 hn.ne'
  have aux : termCost m n = powerCost m i + (n - (7:ℤ)^i)*m := by
    unfold termCost powerCost i
    ring
  have hc : (7:ℤ)^i ≤ n := by exact_mod_cast hle
  rw [aux]
  by_cases h : i = j
  · have hs : (7:ℤ)^i < n := by exact_mod_cast lt_of_le_of_ne hle (by simpa [h] using hne.symm)
    rw [← h]
    exact lt_add_of_pos_right _ (mul_pos (by omega) (by omega))
  · exact (hmin i h).trans_le (le_add_of_nonneg_right (mul_nonneg (by omega) (by omega)))

theorem no_scaled_log_order (m j : ℕ) (hj : j ≤ 9) :
    powerCost m j ≠ 7^9 + 15 - (e : ℤ) := by
  interval_cases j <;> norm_num [powerCost,e] at * <;> omega

variable {K : Type*} [Field K] [NumberField K] {w : FinitePlace K}

/-- Exact discrete order of a logarithm at every positive input depth. -/
theorem log_order (hw : residueChar w = p)
    {x : completionAt K w} (hx : x ≠ 0) {m : ℕ} (hm : 0 < m)
    (hxv : ordp K w x = (m : ℝ) / e) :
    ∃ j : ℕ, j ≤ 9 ∧ e < 6 * (7^j * m) ∧ (∀ i, i < j → 6 * (7^i * m) < e) ∧
      padicLog (1+x) ≠ 0 ∧ ordp K w (padicLog (1+x)) = (powerCost m j : ℝ) / e := by
  obtain ⟨j,hj,h1,h2,hmin⟩ := peak m hm
  refine ⟨j,hj,h1,h2,?_⟩
  let q := ‖((p : ℕ) : completionAt K w)‖
  have hpos : 0 < q := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)
  have hq : q < 1 := norm_natCast_lt_one_completion hw
  have he : (0 : ℝ) < e := by norm_num [e]
  have hnx : ‖x‖ = q ^ ((m : ℝ) / e) := by
    simpa only [hw] using norm_eq_rpow_of_ordp w hx hxv
  have hprincipal : ‖(1+x) - 1‖ < 1 := by
    rw [add_sub_cancel_left, hnx]
    exact Real.rpow_lt_one hpos.le hq (div_pos (by exact_mod_cast hm) he)
  let f := logTerm (1+x)
  have hterm (k : ℕ) : ‖f k‖ = q ^ ((termCost m (k+1) : ℝ) / e) := by
    unfold f
    rw [norm_logTerm, add_sub_cancel_left, hnx, norm_natCast_eq_pow p.2 hq (Nat.succ_ne_zero k)]
    change (q ^ ((m : ℝ)/e)) ^ (k+1) * (q ^ (k+1).factorization 7)⁻¹ = _
    rw [← Real.rpow_natCast (q ^ ((m : ℝ)/e)), ← Real.rpow_mul hpos.le,
      ← Real.rpow_natCast q ((k+1).factorization 7), ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]
    congr 1
    simp only [termCost, Int.cast_sub, Int.cast_natCast, Int.cast_mul]
    field_simp
    ring
  let t := 7^j - 1
  have ht : t + 1 = 7^j := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  let a := powerCost m j
  have hpeak : ‖f t‖ = q ^ ((a : ℝ)/e) := by
    rw [hterm, ht]
    simp only [termCost, a, powerCost, Nat.factorization_pow_self (by decide : Nat.Prime 7), Nat.cast_pow, Nat.cast_ofNat]
  let r := ∑' k, if k = t then 0 else f k
  have hr : ‖r‖ ≤ q ^ (((a : ℝ)+1)/e) := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hpos.le _)
    intro k
    split_ifs with hk
    · simp [Real.rpow_nonneg hpos.le]
    · rw [hterm]
      apply Real.rpow_le_rpow_of_exponent_ge hpos hq.le
      apply div_le_div_of_nonneg_right _ he.le
      have hdiff : a < termCost m (k+1) := hmin _ (Nat.succ_pos _) (by omega)
      exact_mod_cast (show a + 1 ≤ _ from hdiff)
  have hlt : ‖r‖ < ‖f t‖ := by
    rw [hpeak]
    exact hr.trans_lt (Real.rpow_lt_rpow_of_exponent_gt hpos hq (by gcongr; linarith))
  have heq : padicLog (1+x) = f t + r :=
    (summable_logTerm p.2 hq hprincipal).tsum_eq_add_tsum_ite t
  have hnorm : ‖padicLog (1+x)‖ = q ^ ((a : ℝ)/e) := by
    rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hpeak]
  have hn := norm_pos_iff.mp (hnorm ▸ Real.rpow_pos_of_pos hpos _)
  refine ⟨hn, ?_⟩
  have h := (norm_eq_rpow_ordp w hn).symm.trans hnorm
  rw [hw] at h
  exact (Real.rpow_right_inj hpos hq.ne).mp h

/-- A unit of depth one attains the bottom layer. -/
theorem log_order_one (hw : residueChar w = p) {x : completionAt K w}
    (hx : x ≠ 0) (hxv : ordp K w x = 1 / (e : ℝ)) :
    padicLog (1+x) ≠ 0 ∧ ordp K w (padicLog (1+x)) = (7^9 - 9 * (e : ℝ)) / e := by
  obtain ⟨j,hj,h1,_,hn,ho⟩ := log_order hw hx (m := 1) (by decide) (by simpa using hxv)
  have hj9 : j = 9 := by interval_cases j <;> norm_num [e] at *
  rw [hj9] at ho
  refine ⟨hn,ho.trans ?_⟩
  norm_num [powerCost,e]

/-- Unnormalized logarithms of principal units. -/
def logs (w : FinitePlace K) : Set (completionAt K w) :=
  {y | ∃ x : completionAt K w, ‖x‖ < 1 ∧ padicLog (1+x) = y}

/-- The critical missing layer in the true image of the logarithm. -/
theorem missing_order (hw : residueChar w = p) (he : ramIdx K w = e)
    {y : completionAt K w} (hy : y ∈ logs w) (hn : y ≠ 0) :
    ordp K w y ≠ (7^9 + 15 - (e : ℝ)) / e := by
  obtain ⟨x,hx,rfl⟩ := hy
  have hx0 : x ≠ 0 := by rintro rfl; simp [padicLog_one] at hn
  have hxo : 0 < ordp K w x := by
    rw [norm_eq_rpow_ordp w hx0,Real.rpow_lt_one_iff_of_pos (norm_residueChar_pos w)] at hx
    exact (hx.resolve_left fun h => (norm_residueChar_lt_one w).not_gt h.1).2
  letI : Fact (Nat.Prime p.val) := ⟨p.property⟩
  obtain ⟨m,hm,_⟩ := exists_pow_eq_zpow_mul hw hx0 (dvd_refl _)
  rw [he] at hm
  have hm0 : 0 < m := by
    have : 0 < (m : ℝ) := by rw [hm]; positivity
    exact_mod_cast this
  have hm' : ordp K w x = (m.toNat : ℝ) / e := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hm0.le,hm]
    field_simp
  obtain ⟨j,hj,_,_,_,ho⟩ := log_order hw hx0 (by omega) hm'
  rw [ho]
  intro h
  have heq := (div_left_inj' (show (e : ℝ) ≠ 0 by norm_num [e])).mp h
  exact no_scaled_log_order m.toNat j hj (by exact_mod_cast heq)

/-- Even eight powers of 7 do not restore membership after multiplication
by the theta scalar, for a depth-one input. -/
theorem multiplied_log_outside (hw : residueChar w = p) (he : ramIdx K w = e)
    {b x : completionAt K w} (hb : b ≠ 0) (hbv : ordp K w b = 15 / (e : ℝ))
    (hx : x ≠ 0) (hxv : ordp K w x = 1 / (e : ℝ)) :
    ((p : ℕ) : completionAt K w)^8 * (b * padicLog (1+x)) ∉ logs w := by
  obtain ⟨hn,ho⟩ := log_order_one hw hx hxv
  have hp : ((p : ℕ) : completionAt K w) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  intro hl
  apply missing_order hw he hl (mul_ne_zero (pow_ne_zero _ hp) (mul_ne_zero hb hn))
  rw [ordp_mul _ _ _ (pow_ne_zero _ hp) (mul_ne_zero hb hn), ordp_mul _ _ _ hb hn,
    ordp_pow', ordp_natCast_prime hw, hbv, ho]
  norm_num [e]

theorem multiplied_log_inside (hw : residueChar w = p)
    {b x : completionAt K w} (hb : b ≠ 0) (hbv : ordp K w b = 15 / (e : ℝ))
    (hx : x ≠ 0) (hxv : ordp K w x = 1 / (e : ℝ)) :
    ((p : ℕ) : completionAt K w)^9 * (b * padicLog (1+x)) ∈ logs w := by
  obtain ⟨hn,ho⟩ := log_order_one hw hx hxv
  have hp : ((p : ℕ) : completionAt K w) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  let t : ℝ := (7^9+15)/(e : ℝ)
  have ht : 1 / ((p : ℝ) - 1) < t := by norm_num [t,p,e]
  have hg := mul_ne_zero (pow_ne_zero 9 hp) (mul_ne_zero hb hn)
  have hv : ordp K w (((p : ℕ) : completionAt K w)^9 * (b * padicLog (1+x))) = t := by
    rw [ordp_mul _ _ _ (pow_ne_zero _ hp) (mul_ne_zero hb hn), ordp_mul _ _ _ hb hn,
      ordp_pow', ordp_natCast_prime hw, hbv, ho]
    norm_num [e,t]
  have hq := norm_natCast_lt_one_completion hw
  have hnorm := norm_eq_rpow_of_ordp w hg hv
  rw [hw] at hnorm
  obtain ⟨a,ha,hlog⟩ := exists_padicLog_eq_of_norm_le_rpow p.2 hq ht hnorm.le
  exact ⟨a,ha.trans_lt (Real.rpow_lt_one (norm_nonneg _) hq (by norm_num [t,e])),hlog⟩

theorem multiplied_log_primitive (hw : residueChar w = p) (he : ramIdx K w = e)
    {b x : completionAt K w} (hb : b ≠ 0) (hbv : ordp K w b = 15 / (e : ℝ))
    (hx : x ≠ 0) (hxv : ordp K w x = 1 / (e : ℝ)) :
    let q := ((p : ℕ) : completionAt K w)
    let z := q^9 * (b * padicLog (1+x))
    z ∈ logs w ∧ ∀ u ∈ logs w, z ≠ q * u := by
  refine ⟨multiplied_log_inside hw hb hbv hx hxv,?_⟩
  intro u hu heq
  have hp : ((p : ℕ) : completionAt K w) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  rw [pow_succ',mul_assoc] at heq
  exact multiplied_log_outside hw he hb hbv hx hxv ((mul_left_cancel₀ hp heq).symm ▸ hu)

/-- The precise first upper bound at the top of page 28 for the two-label
tuple, before the relaxation using the small-prime indicator. -/
def printedBound : ℝ :=
  (-15 / (e : ℝ) + 2 * ((e : ℝ)-1)/e + 1) * Real.log 7 + 2 * (3 + Real.log e)

theorem printed_bound_lt :
    printedBound < (27 - 2 * 7^9 / (e : ℝ)) * Real.log 7 := by
  have h7 := Real.log_pos (show 1 < (7:ℝ) by norm_num)
  have hel : Real.log (e : ℝ) ≤ Real.log 4 + 9 * Real.log 7 := by
    have h := Real.log_le_log (x := (e : ℝ)) (y := 4*7^9) (by norm_num [e]) (by norm_num [e])
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Nat.cast_ofNat] at h
    exact h
  have hnum : (Real.exp 1)^6 * 4^2 < (7:ℝ)^5 := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6) (sq_nonneg _)) (by norm_num)
  have hex := Real.log_lt_log (by positivity) hnum
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow,Real.log_exp,Real.log_pow,Real.log_pow] at hex
  norm_num [printedBound, e] at *
  linarith

open scoped Pointwise

abbrev pairPlaces (w : FinitePlace K) : Fin 2 → Place K := fun _ => .finite w

def pairSample (w : FinitePlace K) (a b : completionAt K w) :
    Tensor K (.finite p) (pairPlaces w) :=
  ∏ i : Fin 2, incl p (pairPlaces w) i w rfl (if i = 0 then a else b)

/-- One tensor of the indicated orders in any principal hull already
contradicts the explicit component estimate. -/
theorem sample_exceeds_bound (hw : residueChar w = p)
    {a b : completionAt K w} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : ordp K w a = (7^9 - 9 * (e : ℝ))/e)
    (hb' : ordp K w b = (7^9 - 18 * (e : ℝ))/e)
    {d : Tensor K (.finite p) (pairPlaces w)} (hd : IsUnit d)
    (hmem : pairSample w a b ∈ d • integral p (pairPlaces w)) :
    printedBound < componentVol (.finite p) (pairPlaces w) (d • integral p (pairPlaces w)) := by
  let c := pairPlaces w
  let y := fun i : Fin 2 => if i = 0 then a else b
  have hy : ∀ i, y i ≠ 0 := by intro i; unfold y; split <;> assumption
  have hs : IsUnit (pairSample w a b) :=
    isUnit_prod_incl (p := p) (c := c) (fun _ => w) (fun _ => rfl) y hy
  have hc : ∀ i, IsOver K p (c i) := fun _ => ⟨w,rfl,hw⟩
  have hv := componentVol_prod_incl_smul_integral hc (fun _ => w) (fun _ => rfl) y hy
  apply lt_of_lt_of_le _ (LocalTheory.componentVol_mono K (.finite p) c _ _ hs hd ?_)
  · apply lt_of_lt_of_eq printed_bound_lt
    refine Eq.trans ?_ hv.symm
    simp [Fin.sum_univ_succ,y,ha',hb',e]
    left
    ring
  · obtain ⟨z,hz,heq⟩ := hmem
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨z*x, mul_mem_integral p c hz hx, by rw [← heq]; exact (mul_assoc d z x).symm⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The finite-dimensional test for a family of permitted comparison
maps. The source subspace consists of reductions of scaled multiplied
logarithms. The target misses exactly the bottom valuation layer. The
same comparison is used in both tensor slots. -/
theorem comparison_exceeds_bound (hw : residueChar w = p) (he : ramIdx K w = e)
    {V I : Type*} [AddCommGroup V] [Module (ZMod 7) V] [FiniteDimensional (ZMod 7) V]
    [Fintype I] [DecidableEq I] (b : completionAt K w)
    {D : Tensor K (.finite p) (pairPlaces w)} (hD : IsUnit D)
    (G : Subgroup (V ≃ₗ[ZMod 7] V)) (t : (I × Bool → ZMod 7) →ₗ[ZMod 7] V)
    (A B : Submodule (ZMod 7) V)
    (hA : Module.finrank (ZMod 7) V < Module.finrank (ZMod 7) A +
      Module.finrank (ZMod 7) (LinearMap.range t))
    (hB : Module.finrank (ZMod 7) B < Module.finrank (ZMod 7) (LinearMap.range t))
    (hshear : ∀ i (c : Bool), ∃ g ∈ G, ∀ x,
      g (t x) = t (x + Pi.single (i,!c) (x (i,c))))
    (hexchange : ∀ i j (c : Bool), ∃ g ∈ G,
      g (t (Pi.single (i,c) 1)) = t (Pi.single (j,c) 1))
    (red : completionAt K w → V)
    (hsrc : ∀ a ∈ A, ∃ y ∈ logs w,
      ((p : ℕ) : completionAt K w)^9 * (b*y) ∈ logs w ∧
      red (((p : ℕ) : completionAt K w)^9 * (b*y)) = a)
    (htgt : ∀ z ∈ logs w, red z ∉ B →
      z ≠ 0 ∧ ordp K w z = (7^9 - 9 * (e : ℝ))/e)
    (hlift : ∀ g ∈ G, ∃ F : completionAt K w ≃+ completionAt K w,
      F '' logs w = logs w ∧ (∀ z ∈ logs w, red (F z) = g (red z)) ∧
      ∀ x ∈ logs w, ∀ y ∈ logs w, pairSample w (F x) (F (b*y)) ∈ D • integral p (pairPlaces w)) :
    printedBound < componentVol (.finite p) (pairPlaces w) (D • integral p (pairPlaces w)) := by
  obtain ⟨g,hg,a,ha,hout⟩ := tail_action_crosses_flag G t A B hA hB hshear hexchange
  obtain ⟨y,hy,hz,hr⟩ := hsrc a ha
  obtain ⟨F,hF,hred,hs⟩ := hlift g hg
  have hFz := Set.mem_image_of_mem F hz
  rw [hF] at hFz
  have hbad := htgt _ hFz (by rw [hred _ hz,hr]; exact hout)
  let q : completionAt K w := (p : ℕ)
  have hp : q ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hlin : F (q^9 * (b*y)) = q^9 * F (b*y) := by
    unfold q
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  rw [hlin] at hbad
  have hby := right_ne_zero_of_mul hbad.1
  have hv := hbad.2
  rw [ordp_mul _ _ _ (pow_ne_zero 9 hp) hby,ordp_pow',ordp_natCast_prime hw] at hv
  have hu : ordp K w (unif w) = 1 / (e : ℝ) := by rw [ordp_unif,he]; simp
  obtain ⟨hn,ho⟩ := log_order_one hw (unif_ne_zero w) hu
  have hmem : padicLog (1 + unif w) ∈ logs w := by
    refine ⟨unif w, ?_, rfl⟩
    rw [norm_eq_rpow_of_ordp w (unif_ne_zero w) hu]
    exact Real.rpow_lt_one (norm_residueChar_pos w).le (norm_residueChar_lt_one w) (by norm_num [e])
  rw [← hF] at hmem
  obtain ⟨x,hx,hfx⟩ := hmem
  have ht := hs x hx y hy
  rw [hfx] at ht
  exact sample_exceeds_bound hw hn hby ho (by norm_num [e] at hv ⊢; linarith) hD ht

theorem step_v_floor :
    ⌊15 / (e : ℝ) - 2 * (((e : ℝ)-1)/e) - 2*logLatticeA 7 e⌋ = -3 := by
  norm_num [logLatticeA,e]

theorem logs_nat_mul (hw : residueChar w = p) (n : ℕ)
    {u : completionAt K w} (hu : u ∈ logs w) : (n : completionAt K w) * u ∈ logs w := by
  obtain ⟨x,hx,rfl⟩ := hu
  have hx' : ‖(1+x) - 1‖ < 1 := by rw [add_sub_cancel_left]; exact hx
  refine ⟨(1+x)^n-1, ?_, ?_⟩
  · exact norm_pow_sub_one_lt hx' _
  · rw [add_sub_cancel, padicLog_pow p.2 (norm_natCast_lt_one_completion hw) hx']

/-- The specific intermediate lattice in the fixed-position calculation
would need at least this factor inclusion when the other factor is a
primitive logarithm. A depth-one unit disproves it, with no automorphism. -/
theorem fixed_factor_noncontainment (hw : residueChar w = p) (he : ramIdx K w = e)
    {b : completionAt K w} (hb : b ≠ 0) (hbv : ordp K w b = 15 / (e : ℝ)) :
    ∃ z ∈ logs w, ((p : ℕ) : completionAt K w)^3 * (b*z) ∉ logs w := by
  have hu : ordp K w (unif w) = 1 / (e : ℝ) := by rw [ordp_unif,he]; simp
  refine ⟨padicLog (1+unif w), ⟨unif w,?_,rfl⟩,?_⟩
  · rw [norm_eq_rpow_of_ordp w (unif_ne_zero w) hu]
    exact Real.rpow_lt_one (norm_residueChar_pos w).le (norm_residueChar_lt_one w) (by norm_num [e])
  · intro hm
    apply multiplied_log_outside hw he hb hbv (unif_ne_zero w) hu
    have h := logs_nat_mul hw ((p : ℕ)^5) hm
    rw [Nat.cast_pow, ← mul_assoc, ← pow_add] at h
    exact h

end
end MochizukiABC.LargeTame
