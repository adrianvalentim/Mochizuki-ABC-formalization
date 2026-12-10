import MochizukiABC.MarkedLegendre

/-! # Absolute divisibility of a Tate pole on arbitrary initial data

The torsion field contains the full 6-torsion and the full auxiliary-prime
torsion. Over an odd multiplicative place this forces a 6ℓ-th power
divisibility on the integral pole order, even outside the marking.
-/
namespace MochizukiABC

open Iut Iut.Tripod Iut.LocalTheory Iut.Anabelian NumberField WeierstrassCurve TateCurvesTheta WithZero
open scoped Classical WithZero Valued

/-- Rationality of all six-torsion points identifies the rational six-torsion
subgroup with the geometric one. -/
theorem card_sixTorsion (D : InitialThetaData.{0}) :
    Nat.card (AddSubgroup.torsionBy D.E.toAffine.Point 6) = 36 := by
  haveI : IsAlgClosed D.Fbar := IsAlgClosure.isAlgClosed D.F
  haveI : CharZero D.Fbar := charZero_of_injective_algebraMap (algebraMap D.F D.Fbar).injective
  haveI : (D.E.baseChange D.Fbar).IsElliptic := inferInstanceAs (D.E.map _).IsElliptic
  let f := Affine.Point.baseChange (W' := D.E) D.F D.Fbar
  have hf : Function.Injective f := Affine.Point.map_injective _
  let mapSix (x : AddSubgroup.torsionBy (D.E.baseChange D.F).toAffine.Point 6) :
      AddSubgroup.torsionBy (D.E.baseChange D.Fbar).toAffine.Point 6 :=
    ⟨f x, by rw [mem_torsionBy_iff', ← map_zsmul, (mem_torsionBy_iff' _ _).mp x.property, map_zero]⟩
  have bij : Function.Bijective mapSix := by
    refine ⟨fun x y h => Subtype.ext (hf (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx⟩ := D.global.six_torsion_rational y y.property
    refine ⟨⟨x,?_⟩,Subtype.ext hx⟩
    rw [mem_torsionBy_iff']
    apply hf
    rw [map_zsmul,map_zero,show f x = y from hx]
    exact (mem_torsionBy_iff' _ _).mp y.property
  have eq := Nat.card_congr (Equiv.ofBijective mapSix bij)
  rw [show D.E.baseChange D.F = D.E by
    rw [WeierstrassCurve.baseChange,Algebra.algebraMap_self,WeierstrassCurve.map_id]] at eq
  exact eq.trans (card_torsionBy_eq_sq' _ 6 (by decide))

/-- Full local torsion forces the order of the Tate parameter to be a multiple of n. -/
theorem dvd_tateOrder_of_full_torsion {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) {E : WeierstrassCurve (localCompletion w)}
    (S : TateStructure E) (n : ℕ) [NeZero n] (h : n*n ≤ Nat.card (TateStructure.torsion n E)) :
    n ∣ (S.t.toOrdered (isUniformizer_unifAt w)).orderNat := by
  obtain ⟨r,hr⟩ := S.exists_pow_eq_q_of_card n h
  have hv := congrArg (fun z : (localCompletion w)ˣ => Valued.v (z : localCompletion w)) hr
  rw [Units.val_pow_eq_pow_val,map_pow,valued_q_toOrdered _ (isUniformizer_unifAt w)] at hv
  have hz : Valued.v (r : localCompletion w) ≠ 0 := (Valuation.ne_zero_iff _).mpr r.ne_zero
  rw [← exp_log hz,← exp_nsmul,exp_inj,nsmul_eq_mul] at hv
  have hd : (n:ℤ) ∣ ((S.t.toOrdered (isUniformizer_unifAt w)).orderNat:ℤ) :=
    ⟨-log (Valued.v (r : localCompletion w)), by linear_combination hv⟩
  exact_mod_cast hd

/-- The auxiliary representation supplies full local ℓ-torsion for any
Tate structure of the curve at this completion. The datum supplies full
six-torsion already over its base field. -/
theorem six_mul_aux_dvd_tateOrder (D : InitialThetaData.{0}) (w : FinitePlace D.Kt)
    (S : TateStructure (curveKw D.E D.prime.torsionField w)) :
    6*D.ℓ ∣ (S.t.toOrdered (isUniformizer_unifAt w)).orderNat := by
  letI : DecidableEq D.Kt := fun a b => Classical.propDecidable (a = b)
  haveI : NeZero D.ℓ := ⟨D.prime.ℓ_prime.ne_zero⟩
  haveI := S.finite_torsion D.ℓ
  haveI := S.finite_torsion 6
  have hℓ : D.ℓ*D.ℓ ≤ Nat.card (TateStructure.torsion D.ℓ (curveKw D.E D.prime.torsionField w)) := by
    change D.prime.ℓ*D.prime.ℓ ≤ _
    rw [← Iut.TateFamily.card_imageTK D.prime (w := w)]
    exact AddSubgroup.card_le_of_le (Iut.TateFamily.imageTK_le_torsion D.prime (w := w))
  let f := algebraMap D.F D.Kt
  let g := emb D.prime.torsionField w
  have h6 : 6*6 ≤ Nat.card (TateStructure.torsion 6 (curveKw D.E D.prime.torsionField w)) := by
    rw [show 6*6 = Nat.card (AddSubgroup.torsionBy D.E.toAffine.Point 6) from (card_sixTorsion D).symm]
    exact Multiradial.PrimeStrip.card_torsionBy_le_of_injective
      ((pointMap (D.E.map f) g).comp (pointMap D.E f))
      ((pointMap_injective _ g).comp (pointMap_injective D.E f)) 6
  have hc : Nat.Coprime 6 D.ℓ := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd D.prime.ℓ_prime).mpr
    intro hd
    rcases D.prime.ℓ_prime.dvd_mul.mp (show D.ℓ ∣ 2*3 from hd) with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 2) h; have := D.prime.five_le; omega
    · have := Nat.le_of_dvd (by decide : 0 < 3) h; have := D.prime.five_le; omega
  exact hc.mul_dvd_of_dvd_of_dvd (dvd_tateOrder_of_full_torsion w S 6 h6)
    (dvd_tateOrder_of_full_torsion w S D.ℓ hℓ)

/-- At every odd pole of j in the auxiliary torsion field, its integral
pole order is divisible by 6ℓ. The place need not lie above the marking,
the invariant can be nonrational, and the residue prime may equal 3 or ℓ. -/
theorem six_mul_aux_dvd_pole (D : InitialThetaData.{0}) (w : FinitePlace D.Kt)
    (hodd : residueChar w ≠ 2) (m : ℕ)
    (hj : w.maximalIdeal.valuation D.Kt (algebraMap D.F D.Kt D.E.j) = exp (m:ℤ)) :
    6*D.ℓ ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · exact dvd_zero _
  let v := placeUnder (k := D.Fmod) w
  have hwv : FinitePlace.LiesOver w v := liesOver_placeUnder w
  have hpos : ¬ v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 := by
    intro h
    have hw := (valuation_algebraMap_le_one_iff hwv D.jmod).mpr h
    change w.maximalIdeal.valuation D.Kt (algebraMap D.F D.Kt D.E.j) ≤ 1 at hw
    rw [hj,← exp_zero,exp_le_exp] at hw
    omega
  have ho : residueChar v ≠ 2 := by rwa [← residueChar_eq_of_liesOver hwv]
  have hmult (u : FinitePlace D.F) (hu : FinitePlace.LiesOver u v) : HasMultiplicativeReductionAt D.E u := by
    apply (hasMultiplicativeReductionAt_iff_of_stable _ _ (D.global.stable_reduction u)).mpr
    exact fun h => hpos ((valuation_algebraMap_le_one_iff hu D.jmod).mp h)
  let V : Set (FinitePlace D.Fmod) := {v}
  have hoddV (z) (hz : z ∈ V) : residueChar z ≠ 2 := (Set.mem_singleton_iff.mp hz) ▸ ho
  have hmultV (z) (hz : z ∈ V) (u : FinitePlace D.F) (hu : FinitePlace.LiesOver u z) :=
    hmult u (Set.mem_singleton_iff.mp hz ▸ hu)
  have hb : IsBadPlace D.E D.prime.torsionField V w := ⟨v,Set.mem_singleton _,hwv⟩
  let S := tateStructureOfTorsion D.E D.prime.torsionField D.ℓ hoddV hmultV
    D.prime.ℓ_prime (by have := D.prime.five_le; change D.prime.ℓ ≠ 2; omega)
    D.prime.TK le_rfl ((sq D.ℓ).symm.le.trans D.prime.card_TK.symm.le) hb
  have hJ : S.t.tateJ = emb D.prime.torsionField w (algebraMap D.F D.Kt D.E.j) := by
    haveI := S.t.tateCurve_isElliptic (twelve_ne_zero w)
    rw [S.t.tateJ_eq_j (twelve_ne_zero w),j_eq_inv_Δ_mul,← S.hC,← j_eq_inv_Δ_mul,variableChange_j]
    change ((curveK D.E D.prime.torsionField).map (emb D.prime.torsionField w)).j = _
    rw [map_j]
    congr 1
    exact map_j D.E _
  have hval := valued_q_toOrdered S.t (isUniformizer_unifAt w)
  rw [valued_q_eq_inv_tateJ,hJ,valued_embedding,hj,← exp_neg,exp_inj] at hval
  have he : (S.t.toOrdered (isUniformizer_unifAt w)).orderNat = m := by omega
  exact he ▸ six_mul_aux_dvd_tateOrder D w S

/-- If j has pole order m at a place of the field of moduli, the relative
ramification above it must absorb every factor of 6ℓ missing from m. -/
theorem six_mul_aux_dvd_relative_pole (D : InitialThetaData.{0}) (v : FinitePlace D.Fmod)
    (w : FinitePlace D.Kt) (hwv : FinitePlace.LiesOver w v) (hodd : residueChar v ≠ 2)
    (m : ℕ) (hj : v.maximalIdeal.valuation D.Fmod D.jmod = exp (m:ℤ)) :
    6*D.ℓ ∣ v.maximalIdeal.asIdeal.ramificationIdx' w.maximalIdeal.asIdeal * m := by
  apply six_mul_aux_dvd_pole D w ((residueChar_eq_of_liesOver hwv) ▸ hodd)
  change w.maximalIdeal.valuation D.Kt (algebraMap D.Fmod D.Kt D.jmod) = _
  rw [valuation_algebraMap_eq_pow hwv,hj,← exp_nsmul]
  simp only [nsmul_eq_mul,Nat.cast_mul]

/-- The valuation of a rational nonzero invariant in any number field is its
rational pole order multiplied by the absolute ramification index. -/
theorem valuation_ratCast_eq_exp {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) {q : ℚ} (hq : q ≠ 0) :
    w.maximalIdeal.valuation K (q:K) = exp (-((ramIdx K w:ℤ)*padicValRat (residueChar w) q)) := by
  let z := w.maximalIdeal.valuation K (q:K)
  have hz : z ≠ 0 := (Valuation.ne_zero_iff _).mpr (Rat.cast_ne_zero.mpr hq)
  have hc : Valued.v (q : completionAt K w) = exp (log z) := by
    rw [exp_log hz]
    change Valued.v (q : completionAt K w) = w.maximalIdeal.valuation K (q:K)
    have hqmap : FinitePlace.embedding w.maximalIdeal (q:K) = (q : completionAt K w) := map_ratCast _ q
    rw [← valued_embedding,hqmap]
  have heq := ordp_eq_of_valued w _ _ hc
  rw [ordp_ratCast] at heq
  have he : (ramIdx K w:ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  have hk : ((log z : ℤ):ℝ) = -((ramIdx K w:ℝ)*(padicValRat (residueChar w) q:ℝ)) := by
    linear_combination (eq_div_iff he).mp heq
  change z = _
  rw [← exp_log hz]
  congr 1
  exact_mod_cast hk

/-- A field-independent divisibility test for a rational invariant. The
positive part treats every integral prime uniformly with pole order zero. -/
theorem rational_pole_dvd_ramIdx_mul (D : InitialThetaData.{0}) {q : ℚ}
    (hj : D.E.j = algebraMap ℚ D.F q) (w : FinitePlace D.Kt) (ho : residueChar w ≠ 2) :
    6*D.ℓ ∣ ramIdx D.Kt w * (-padicValRat (residueChar w) q).toNat := by
  by_cases hp : padicValRat (residueChar w) q < 0
  · have hq : q ≠ 0 := by rintro rfl; simp at hp
    apply six_mul_aux_dvd_pole D w ho
    rw [hj]
    change w.maximalIdeal.valuation D.Kt (algebraMap D.F D.Kt (q:D.F)) = _
    rw [map_ratCast,valuation_ratCast_eq_exp w hq]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring_nf
  · rw [Int.toNat_of_nonpos (by omega),mul_zero]
    exact dvd_zero _

/-- Odd ramification divisor forced by 3ℓ dividing a ramification index times v. -/
def torsionPoleIndex (ℓ v : ℕ) : ℕ := (3*ℓ)/Nat.gcd (3*ℓ) v

theorem torsionPoleIndex_dvd {ℓ v e : ℕ} (hl : 0 < ℓ) (hd : 3*ℓ ∣ e*v) :
    torsionPoleIndex ℓ v ∣ e := by
  have hg : 0 < Nat.gcd (3*ℓ) v := Nat.gcd_pos_of_pos_left _ (by positivity)
  apply Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_div_gcd_div_gcd hg)
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  exact hd

theorem aux_le_torsionPoleIndex {ℓ v : ℕ} (hℓ : ℓ.Prime) (hn : ¬ ℓ ∣ v) :
    ℓ ≤ torsionPoleIndex ℓ v := by
  have hf := Nat.div_mul_cancel (Nat.gcd_dvd_left (3*ℓ) v)
  have hd : ℓ ∣ torsionPoleIndex ℓ v * Nat.gcd (3*ℓ) v := by rw [torsionPoleIndex,hf]; simp
  have hpos : 0 < torsionPoleIndex ℓ v := by
    apply Nat.pos_of_ne_zero
    intro h
    change (3*ℓ)/Nat.gcd (3*ℓ) v = 0 at h
    rw [h,zero_mul] at hf
    have := hℓ.pos; omega
  exact Nat.le_of_dvd hpos ((hℓ.dvd_mul.mp hd).resolve_right fun h => hn (h.trans (Nat.gcd_dvd_right ..)))

theorem torsionPoleIndex_pos {ℓ : ℕ} (hl : 0 < ℓ) (m : ℕ) : 0 < torsionPoleIndex ℓ m := by
  apply Nat.div_pos (Nat.gcd_le_left _ (by positivity)) (Nat.gcd_pos_of_pos_left _ (by positivity))

theorem torsionPoleIndex_odd {ℓ : ℕ} (hl : ℓ.Prime) (h2 : ℓ ≠ 2) (m : ℕ) :
    Odd (torsionPoleIndex ℓ m) :=
  ((by decide : Odd 3).mul (hl.odd_of_ne_two h2)).of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..))

theorem odd_poleIndex_shell_term {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (w : FinitePlace K) (hw : residueChar w = p) (ho : (p:ℕ) ≠ 2) {d : ℕ}
    (hd : 0 < d) (hdiv : d ∣ ramIdx K w) (hodd : Odd d) (j : ℕ) :
    1+(j:ℝ)-(p:ℝ)^j/d ≤ LocalConstruct.logShellRadius w p := by
  have hno (i : ℕ) : (p:ℕ)^i*((p:ℕ)-1) ≠ d := by
    intro he
    exact (Nat.not_even_iff_odd.mpr hodd) (he ▸ (p.2.even_sub_one ho).mul_left _)
  simpa only [if_neg ho,add_zero] using logShellRadius_ge_of_subindex w hw hd hdiv hno j

/-- Integral pole order of j in its field of moduli, zero at all integral places. -/
noncomputable def moduliPoleOrder (D : InitialThetaData.{0}) (v : FinitePlace D.Fmod) : ℕ :=
  (log (v.maximalIdeal.valuation D.Fmod D.jmod)).toNat

/-- A place of the field of moduli constrains relative ramification above it
for every choice of base field, marking and valuation section. -/
theorem moduliPoleIndex_dvd_relative (D : InitialThetaData.{0}) (v : FinitePlace D.Fmod)
    (w : FinitePlace D.Kt) (hwv : FinitePlace.LiesOver w v) (hodd : residueChar v ≠ 2) :
    torsionPoleIndex D.ℓ (moduliPoleOrder D v) ∣ relRamIdx w v := by
  apply torsionPoleIndex_dvd D.prime.ℓ_prime.pos
  by_cases hm : moduliPoleOrder D v = 0
  · simp [hm]
  let z := v.maximalIdeal.valuation D.Fmod D.jmod
  have hz : z ≠ 0 := by intro h; apply hm; change (log z).toNat = 0; simp [h]
  have hl : 0 ≤ log z := by
    change (log z).toNat ≠ 0 at hm
    omega
  have he : z = exp ((moduliPoleOrder D v):ℤ) := by
    change z = exp (((log z).toNat):ℤ)
    rw [Int.toNat_of_nonneg hl,exp_log hz]
  have h := six_mul_aux_dvd_relative_pole D v w hwv hodd _ he
  exact dvd_trans (show 3*D.ℓ ∣ 6*D.ℓ from mul_dvd_mul_right (by decide : 3 ∣ 6) _) h

noncomputable def poleRadiusTerm (D : InitialThetaData.{0}) (p : Nat.Primes)
    (v : FinitePlace D.Fmod) (j : ℕ) : ℝ :=
  1+(j:ℝ)-(p:ℝ)^j/torsionPoleIndex D.ℓ (moduliPoleOrder D v)

theorem poleRadiusTerm_le_shell (D : InitialThetaData.{0}) (p : Nat.Primes) (ho : (p:ℕ) ≠ 2)
    (u : FinitePlace D.Fmod) (hu : residueChar u = p) (w : FinitePlace D.Kt)
    (hw : FinitePlace.LiesOver w u) (j : ℕ) :
    poleRadiusTerm D p u j ≤ LocalConstruct.logShellRadius w p := by
  have hdiv := moduliPoleIndex_dvd_relative D u w hw (hu ▸ ho)
  have habs := dvd_mul_of_dvd_right hdiv (ramIdx D.Fmod u)
  rw [← ramIdx_eq_mul hw] at habs
  exact odd_poleIndex_shell_term w ((residueChar_eq_of_liesOver hw).trans hu) ho
    (torsionPoleIndex_pos D.prime.ℓ_prime.pos _) habs
    (torsionPoleIndex_odd D.prime.ℓ_prime (by have := D.prime.five_le; change D.prime.ℓ ≠ 2; omega) _) j

/-- The contribution guaranteed by the pole orders in one fiber of the field of moduli. -/
noncomputable def moduliShellBound (D : InitialThetaData.{0}) (p : Nat.Primes)
    (j : FinitePlace D.Fmod → ℕ) : ℝ :=
  ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v *
      (poleRadiusTerm D p (fiberPlace D.Fmod v) (j (fiberPlace D.Fmod v))*Real.log p)

/-- A weighted lower bound for the actual designated shell over any odd
rational prime. Every term on the left is determined by the field of moduli,
its j-invariant, the auxiliary prime and the chosen exponent. -/
theorem primeShellMass_ge_moduliPole (D : InitialThetaData.{0}) (p : Nat.Primes)
    (ho : (p:ℕ) ≠ 2) (j : FinitePlace D.Fmod → ℕ) :
    moduliShellBound D p j ≤ primeShellMass D p := by
  apply Finset.sum_le_sum
  intro v _
  let u := fiberPlace D.Fmod v
  let w := sectPlace D.placeSect v
  have hw : FinitePlace.LiesOver w u := D.V.sectFin_liesOver u
  have hu : residueChar u = p := residueChar_fiberPlace D.Fmod v
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (poleRadiusTerm_le_shell D p ho u hu w hw _) (Real.log_natCast_nonneg _)) (weight_pos _ _ _).le

end MochizukiABC
