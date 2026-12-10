import MochizukiABC.ThetaHullDescent
import MochizukiABC.RationalPilotDivisor
import MochizukiABC.RationalSection
import MochizukiABC.ModuliPoleComparison

/-! # One rational scalar for all powered finite theta multipliers

For rational moduli, the finite orders of the powered pilot are an integral
profile on rational primes. Its prime product gives one scalar, whose size
at infinity is determined by the product formula. The power here applies to
the multiplier inside the tensor packet, before any shell or hull operation. -/

namespace MochizukiABC

open Iut Iut.Arakelov Iut.Frobenioid Iut.LocalConstruct NumberField
open scoped Pointwise

variable (D : InitialThetaData.{0})

/-- One rational number realizes the finite norms of the powered pilot
everywhere. Its real logarithmic absolute value is exactly the input
log-volume on that power. -/
theorem rational_powered_pilot_scalar (J : ℚ) (hJ : D.E.j = (J : D.F)) :
    ∃ b : ℚˣ, Real.log ‖(b : ℚ)‖ = (2*D.ℓ : ℕ) * D.qPilot.absLogQ ∧
      ∀ w : FinitePlace D.Kt, ‖((b : ℚ) : completionAt D.Kt w)‖ = ‖D.qroot w ^ (2*D.ℓ)‖ := by
  obtain ⟨m,hm,harch⟩ := exists_qPilot_integral_pole_profile D ⟨J,hJ⟩
  let z : Nat.Primes →₀ ℤ := m.mapRange (fun n : ℕ => (n : ℤ)) (by simp)
  let b := rationalUnitOfOrders z
  let P := rationalPrincipal D.Kt (Additive.ofMul b)
  let Q := (qPilotObj D).α
  let N := 2*D.ℓ
  have hN : (0 : ℝ) < 2*D.ℓ := mul_pos (by norm_num) D.ℓ_pos
  have hf (w : FinitePlace D.Kt) : P.1 w = (N : ℝ) * Q.1 w := by
    rw [show P.1 w = _ from rationalPrincipal_unitOfOrders_finite z w, show Q.1 w = _ from hm w]
    simp only [z,Finsupp.mapRange_apply,N,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [hN.ne',D.ℓ_pos.ne']
  have hzero : (N • Q - P).1 = 0 := by
    ext w
    simp only [Prod.fst_sub,Prod.smul_fst,Finsupp.sub_apply,Finsupp.smul_apply,nsmul_eq_mul,
      hf,sub_self,Finsupp.coe_zero,Pi.zero_apply]
  have hinf (v : InfinitePlace D.Kt) : (N • Q - P).2 v = Real.log ‖(b : ℚ)‖ := by
    change N • Q.2 v - -Real.log (v ((b : ℚ) : D.Kt)) = _
    rw [show Q.2 v = 0 from harch v,smul_zero,v.map_ratCast,sub_neg_eq_add,zero_add]
  have hprincipal : degArith D.Kt P = 0 := by
    apply degArith_ratFun
    change castDiv D.Kt (divZ D.Kt (Additive.ofMul (Units.map (algebraMap ℚ D.Kt).toMonoidHom b))) ∈ ratFun D.Kt
    rw [castDiv_divZ]
    exact divOf_mem _
  have hd : degArith D.Kt (N • Q - P) = (N : ℝ) * degArith D.Kt Q := by
    rw [map_sub,map_nsmul,nsmul_eq_mul,hprincipal,sub_zero]
  rw [degArith_apply,hzero,Finsupp.sum_zero_index,zero_add] at hd
  simp_rw [hinf] at hd
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at hd
  have hq := degreeNorm_qPilotObj D
  change degArith D.Kt Q / Module.finrank ℚ D.Kt = D.qPilot.absLogQ at hq
  rw [div_eq_iff (LocalTheory.finrank_pos D.Kt).ne'] at hq
  refine ⟨b,?_,fun w => ?_⟩
  · rw [hq] at hd
    exact mul_left_cancel₀ (LocalTheory.finrank_pos D.Kt).ne' (hd.trans (by ring))
  · let L := ArithLineBundle.principal ((b : ℚ) : D.Kt) (Rat.cast_ne_zero.mpr b.ne_zero)
    let T := qPilotBundle D
    have h := hf w
    change (L.ord w : ℝ) = N * (T.ord w : ℝ) at h
    have hlog : L.finDeg w = (N : ℝ) * T.finDeg w := by
      rw [L.finDeg_eq_ord,T.finDeg_eq_ord,h,mul_assoc]
    change -Real.log ‖FinitePlace.embedding w.maximalIdeal ((b : ℚ) : D.Kt)‖ =
      N * -Real.log ‖D.qroot w ^ 1‖ at hlog
    rw [map_ratCast,pow_one] at hlog
    apply Real.log_injOn_pos (norm_pos_iff.mpr (Rat.cast_ne_zero.mpr b.ne_zero))
      (norm_pos_iff.mpr (pow_ne_zero _ (D.qroot_ne_zero w)))
    rw [norm_pow,Real.log_pow]
    dsimp only [N] at hlog
    linarith only [hlog]

private lemma padic_unit_of_image_norm_one {K : Type} [Field K] [NumberField K]
    {p : Nat.Primes} {w : FinitePlace K} (hw : residueChar w = p) (x : ℚ_[p])
    (hx : ‖padicEmb hw x‖ = 1) : ∃ u : ℤ_[p]ˣ, ((u : ℤ_[p]) : ℚ_[p]) = x := by
  have lt (a : ℚ_[p]) (ha : ‖a‖ < 1) : ‖padicEmb hw a‖ < 1 := by
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    have h := ((continuous_padicEmb hw).tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr ha)
    simpa only [Function.comp_def,map_pow,map_zero] using h
  have hnorm : ‖x‖ = 1 := by
    rcases lt_trichotomy ‖x‖ 1 with h|h|h
    · exact False.elim ((lt_irrefl 1) (hx ▸ lt x h))
    · exact h
    · have hi := lt x⁻¹ (by simpa only [norm_inv] using inv_lt_one_of_one_lt₀ h)
      rw [map_inv₀,norm_inv,hx,inv_one] at hi
      exact (lt_irrefl _ hi).elim
  let y : ℤ_[p] := ⟨x,hnorm.le⟩
  have hy : IsUnit y := PadicInt.isUnit_iff.mpr hnorm
  exact ⟨hy.unit,congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hy.unit_spec⟩

/-- One rational scalar and its archimedean cost, with the local
discrepancies expressed as units of the tensor shell's base ring. -/
theorem rational_powered_theta_units (J : ℚ) (hJ : D.E.j = (J : D.F)) :
    ∃ b : ℚˣ, Real.log ‖(b : ℚ)‖ = (2*D.ℓ : ℕ) * D.qPilot.absLogQ ∧
      ∀ (p : Nat.Primes) (w : FinitePlace D.Kt) (hw : residueChar w = p), ∃ u : ℤ_[p]ˣ,
        ((b : ℚ) : completionAt D.Kt w) = D.qroot w ^ (2*D.ℓ) * padicEmb hw ((u : ℤ_[p]) : ℚ_[p]) := by
  obtain ⟨b,harch,hfin⟩ := rational_powered_pilot_scalar D J hJ
  refine ⟨b,harch,fun p w hw => ?_⟩
  let φ := padicEmb hw
  have hbase : ∃ q : ℚ_[p], D.qroot w ^ (2*D.ℓ) = φ q := by
    by_cases hv : IsBadK D w
    · have hj : (D.tate.S w hv).t.tateJ = padicEmb hw (J : ℚ_[p]) := by
        rw [marked_tateJ_eq_global D hv,hJ,map_ratCast,map_ratCast,map_ratCast]
      obtain ⟨s,_,hs⟩ := padic_tate_parameter_of_local_invariant D hv hw _ hj
      exact ⟨s.q,hs⟩
    · exact ⟨1,by rw [show D.qroot w = 1 from qrootOf_of_not D hv,one_pow,map_one]⟩
  obtain ⟨q,hq⟩ := hbase
  have hq0 : φ q ≠ 0 := hq ▸ pow_ne_zero _ (D.qroot_ne_zero w)
  let x := ((b : ℚ) : ℚ_[p])/q
  have hx : ‖φ x‖ = 1 := by
    dsimp only [x]
    rw [map_div₀,map_ratCast,norm_div,hfin w,hq,div_self (norm_ne_zero_iff.mpr hq0)]
  obtain ⟨u,hu⟩ := padic_unit_of_image_norm_one hw x hx
  refine ⟨u,?_⟩
  change _ = _ * φ _
  rw [hu,hq,show φ x = ((b : ℚ) : completionAt D.Kt w) / φ q from by simp [x]]
  field_simp

/-- With each original theta multiplier raised to 2ℓ before it acts,
one rational b works at all finite packets and label positions. The
absolute value of b at infinity records exactly 2ℓ times the input. -/
theorem rational_powered_theta_shells (J : ℚ) (hJ : D.E.j = (J : D.F)) :
    ∃ b : ℚˣ, Real.log ‖(b : ℚ)‖ = (2*D.ℓ : ℕ) * D.qPilot.absLogQ ∧
      ∀ (n : ℕ) (i : Fin n) (p : Nat.Primes)
        (c : InitialThetaData.Lab n i → LocalTheory.Fiber D.Fmod (.finite p))
        (l : InitialThetaData.Lab n i),
        let C := LocalTheory.tuple D.placeSect _ c
        let w := LocalTheory.sectPlace D.placeSect (c l)
        LocalTheory.incl D.Kt p C l w (LocalTheory.tuple_finite D.placeSect c l)
          (((b : ℚ) : completionAt D.Kt w) ^ (i.val+1)^2) • LocalTheory.shell D.Kt p C =
            (D.scaleEltAt n i p c l) ^ (2*D.ℓ) • LocalTheory.shell D.Kt p C := by
  obtain ⟨b,harch,hb⟩ := rational_powered_theta_units D J hJ
  refine ⟨b,harch,fun n i p c l => ?_⟩
  let C := LocalTheory.tuple D.placeSect _ c
  let w := LocalTheory.sectPlace D.placeSect (c l)
  have hw := LocalTheory.residueChar_sectPlace D.placeSect (c l)
  obtain ⟨u,hu⟩ := hb p w hw
  have hs := incl_scaled_shell_of_base_unit p C (LocalTheory.tuple_isOver D.placeSect p c)
    l w (LocalTheory.tuple_finite D.placeSect c l) hw u hu ((i.val+1)^2)
  refine hs.trans ?_
  simp only [InitialThetaData.scaleEltAt,←map_pow,←pow_mul,mul_comm (2*D.ℓ)]
  rfl

/-- The powered multiplier acts on the unscaled shell as a rational
p-adic scalar, independently of the position of the label. -/
theorem rational_powered_base_shells (J : ℚ) (hJ : D.E.j = (J : D.F)) :
    ∃ b : ℚˣ, Real.log ‖(b : ℚ)‖ = (2*D.ℓ : ℕ) * D.qPilot.absLogQ ∧
      ∀ (n : ℕ) (i : Fin n) (p : Nat.Primes)
        (c : InitialThetaData.Lab n i → LocalTheory.Fiber D.Fmod (.finite p))
        (l : InitialThetaData.Lab n i),
        let C := LocalTheory.tuple D.placeSect _ c
        (D.scaleEltAt n i p c l) ^ (2*D.ℓ) • LocalTheory.shell D.Kt p C =
          (((b : ℚ) : ℚ_[p]) ^ (i.val+1)^2) • LocalTheory.shell D.Kt p C := by
  obtain ⟨b,harch,hb⟩ := rational_powered_theta_shells D J hJ
  refine ⟨b,harch,fun n i p c l => ?_⟩
  let C := LocalTheory.tuple D.placeSect _ c
  let B := ((b : ℚ) : ℚ_[p]) ^ (i.val+1)^2
  let X := tensorLogShell p C
  change (D.scaleEltAt n i p c l) ^ (2*D.ℓ) • X = B • X
  rw [← show _ = (D.scaleEltAt n i p c l) ^ (2*D.ℓ) • X from hb n i p c l]
  let w := LocalTheory.sectPlace D.placeSect (c l)
  have hw := LocalTheory.residueChar_sectPlace D.placeSect (c l)
  have hlocal : ((b : ℚ) : completionAt D.Kt w) ^ (i.val+1)^2 = padicEmb hw B := by
    simp [B]
  rw [hlocal,incl_padic_scalar p C (LocalTheory.tuple_isOver D.placeSect p c) l w
    (LocalTheory.tuple_finite D.placeSect c l) hw]
  exact Set.image_congr fun y _ => (Algebra.smul_def B y).symm

/-- After powering the multipliers, all allowed label positions and
(Ind2) images give the same rationally scaled shell. The global prime
product sits in the base field of every tensor packet. -/
theorem rational_powered_theta_orbit (J : ℚ) (hJ : D.E.j = (J : D.F)) :
    ∃ b : ℚˣ, Real.log ‖(b : ℚ)‖ = (2*D.ℓ : ℕ) * D.qPilot.absLogQ ∧
      ∀ (n : ℕ) (i : Fin n) (S : Set (InitialThetaData.Lab n i)), S.Nonempty →
      ∀ (p : Nat.Primes) (c : InitialThetaData.Lab n i → LocalTheory.Fiber D.Fmod (.finite p)),
        let C := LocalTheory.tuple D.placeSect _ c
        (⋃ φ ∈ LocalTheory.indAut D.Kt (.finite p) C, φ '' (⋃ l ∈ S,
          (D.scaleEltAt n i p c l) ^ (2*D.ℓ) • LocalTheory.shell D.Kt p C)) =
          (((b : ℚ) : ℚ_[p]) ^ (i.val+1)^2) • LocalTheory.shell D.Kt p C := by
  obtain ⟨b,harch,hb⟩ := rational_powered_base_shells D J hJ
  refine ⟨b,harch,fun n i S hS p c => ?_⟩
  let C := LocalTheory.tuple D.placeSect _ c
  let B := ((b : ℚ) : ℚ_[p]) ^ (i.val+1)^2
  let X := tensorLogShell p C
  have he (l : InitialThetaData.Lab n i) : (D.scaleEltAt n i p c l) ^ (2*D.ℓ) • X = B • X :=
    hb n i p c l
  change (⋃ φ ∈ indAut (.finite p) C, φ '' (⋃ l ∈ S, (D.scaleEltAt n i p c l) ^ (2*D.ℓ) • X)) = B • X
  simp_rw [he]
  rw [Set.biUnion_const hS]
  apply Set.Subset.antisymm
  · apply Set.iUnion₂_subset
    intro φ hφ
    exact (image_smul_tensorLogShell (tensorAut_subset_latticeAut p C hφ) B).le
  · intro x hx
    exact Set.mem_iUnion₂.mpr ⟨id,id_mem_indAut (.finite p) C,Set.mem_image_of_mem id hx⟩

/-- The absolute value at infinity of the single rational scalar pays the
full Gaussian factor when averaged over the theta labels on this power. -/
theorem powered_scalar_arch_mean {b : ℚˣ}
    (hb : Real.log ‖(b : ℚ)‖ = (2*D.ℓ : ℕ) * D.qPilot.absLogQ) :
    (∑ j ∈ Finset.range (Iut.Wall.nC D), Real.log ‖(b : ℚ) ^ (j+1)^2‖) /
      ((Iut.Wall.nC D : ℝ) * (2*D.ℓ)) =
        Iut.Wall.sFactor (Iut.Wall.nC D) * D.qPilot.absLogQ := by
  simp_rw [norm_pow,Real.log_pow,hb]
  push_cast
  rw [← Finset.sum_mul,Iut.Wall.sFactor]
  field_simp [D.ℓ_pos.ne',Nat.ne_of_gt (Iut.Wall.nC_pos D)]

/-- Log-volume relative to the unscaled shell hull on a powered
designated orbit. The input to the hull uses the powered multiplier. -/
noncomputable def poweredOrbitShift (i : Fin (Wall.nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (Wall.nC D) i → LocalTheory.Fiber D.Fmod (.finite p))
    (t : ℕ) : ℝ :=
  let C := LocalTheory.tuple D.placeSect _ c
  let S := LocalTheory.shell D.Kt p C
  let V := fun X => LocalConstruct.componentVol (.finite p) C (LocalTheory.leastHull (.finite p) C X)
  V (⋃ φ ∈ LocalTheory.indAut D.Kt (.finite p) C, φ '' (D.scaleElt (Wall.nC D) i p c ^ t • S)) - V S

private lemma vol_pow_scale {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    {p : Nat.Primes} {C : ι → Place K} {a : Tensor K (.finite p) C} (ha : IsUnit a)
    (t : ℕ) (S : Set (Tensor K (.finite p) C)) (hs : S ∈ LocalTheory.admissible K (.finite p) C) :
    componentVol (.finite p) C (a^t • S) - componentVol (.finite p) C S =
      t * (componentVol (.finite p) C (a • S) - componentVol (.finite p) C S) := by
  obtain ⟨u,rfl⟩ := ha
  rw [componentVol_units_smul ((u.isUnit).pow t) (admissible_haar_pos hs) (admissible_haar_lt_top hs),
    componentVol_units_smul u.isUnit (admissible_haar_pos hs) (admissible_haar_lt_top hs),
    add_sub_cancel_right,add_sub_cancel_right]
  change componentVol (.finite p) C ((↑(u^t) : Tensor K (.finite p) C) • integral p C) =
    _ * componentVol (.finite p) C ((u : Tensor K (.finite p) C) • integral p C)
  rw [componentVol_units_smul_integral,componentVol_units_smul_integral,
    ← zpow_natCast u t,log_unitModulus_zpow,Int.cast_natCast,mul_div_assoc]

/-- Powering before the orbit omits exactly the original (Ind2) gain,
after normalizing relative to the same unscaled shell hull. -/
theorem poweredOrbitShift_comparison (J : ℚ) (hJ : D.E.j = (J : D.F))
    (i : Fin (Wall.nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (Wall.nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    poweredOrbitShift D i p c 1 - poweredOrbitShift D i p c (2*D.ℓ) / (2*D.ℓ) =
      WallEquiv.ind2Term D i p c := by
  let C := LocalTheory.tuple D.placeSect _ c
  let S := LocalTheory.shell D.Kt p C
  let H := LocalTheory.leastHull (.finite p) C S
  let a := D.scaleElt (Wall.nC D) i p c
  let N := 2*D.ℓ
  let V := LocalConstruct.componentVol (.finite p) C
  have ha : IsUnit a := D.isUnit_scaleElt _ i p c
  have hS := LocalTheory.shell_admissible (K := D.Kt) p C
  obtain ⟨b,_,hb⟩ := rational_powered_base_shells D J hJ
  let B := ((b : ℚ) : ℚ_[p]) ^ (i.val+1)^2
  have he : a^N • S = B • S := hb _ i p c (InitialThetaData.distinguished _ i)
  have horbit : (⋃ φ ∈ indAut (.finite p) C, φ '' (a^N • S)) = a^N • S := by
    rw [he]
    apply Set.Subset.antisymm
    · apply Set.iUnion₂_subset
      exact fun φ hφ => (image_smul_tensorLogShell (tensorAut_subset_latticeAut p C hφ) B).le
    · exact fun x hx => Set.mem_iUnion₂.mpr ⟨id,id_mem_indAut (.finite p) C,Set.mem_image_of_mem id hx⟩
  have hp : poweredOrbitShift D i p c N = (N:ℝ) * (V (a • H) - V H) := by
    change V (LocalTheory.leastHull (.finite p) C (⋃ φ ∈ indAut (.finite p) C, φ '' (a^N • S))) - V H = _
    rw [horbit,LocalTheory.leastHull_units_smul (ha.pow N) hS]
    exact vol_pow_scale ha N H (LocalTheory.leastHull_admissible hS)
  have h1 : poweredOrbitShift D i p c 1 = V (LocalTheory.leastHull (.finite p) C
      (D.thetaFinite (Wall.nC D) i p c)) - V H := by
    unfold poweredOrbitShift
    rw [pow_one,D.thetaFinite_eq]
  change poweredOrbitShift D i p c 1 - poweredOrbitShift D i p c N / (2*D.ℓ) =
    V (LocalTheory.leastHull (.finite p) C (D.thetaFinite (Wall.nC D) i p c)) - V (a • H)
  rw [hp,h1]
  have hn : (N:ℝ) = 2*D.ℓ := by simp [N]
  rw [hn,mul_div_cancel_left₀ _ (mul_pos (by norm_num) D.ℓ_pos).ne']
  ring

/-- Weighted difference between the original relative shifts and the
normalized pre-hull powered shifts. Both readings keep the designated
archimedean shell and the unscaled hull at each packet as reference. -/
noncomputable def weightedPowerDifference : ℝ :=
  let atPlace (i : Fin (Wall.nC D)) : RationalPlace → ℝ
    | .infinite => 0
    | .finite p =>
      ∑ c : InitialThetaData.Lab (Wall.nC D) i → LocalTheory.Fiber D.Fmod (.finite p),
        LocalTheory.tupleWeight (.finite p) c * (poweredOrbitShift D i p c 1 -
          poweredOrbitShift D i p c (2*D.ℓ) / (2*D.ℓ))
  (∑ i : Fin (Wall.nC D), ∑ᶠ v, atPlace i v) / Wall.nC D

/-- With the original place and capsule weights the whole difference
is exactly the designated (Ind2) gap. -/
theorem weightedPowerDifference_eq_gap (J : ℚ) (hJ : D.E.j = (J : D.F)) :
    weightedPowerDifference D = WallEquiv.gap D := by
  rw [weightedPowerDifference,WallEquiv.gap_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext v
  cases v with
  | infinite => rfl
  | finite p =>
    exact Finset.sum_congr rfl fun c _ =>
      congrArg (LocalTheory.tupleWeight (.finite p) c * ·) (poweredOrbitShift_comparison D J hJ i p c)

/-- Recovering the signed input after replacing the original shifts by
the normalized powered shifts asks exactly for the stronger SS inequality. -/
theorem powered_endpoint_iff_ss (J : ℚ) (hJ : D.E.j = (J : D.F)) :
    -D.qPilot.absLogQ ≤ (concreteVariantData D).rhsData.rhs - weightedPowerDifference D ↔
      Wall.SSIneq D := by
  rw [weightedPowerDifference_eq_gap D J hJ]
  exact (WallEquiv.ss_iff_le_rhs_sub_gap D).symm

private theorem aux_dvd_of_integral_pilot_order {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad)
    (t e : ℕ) (a : ℤ) (h : (a : ℝ) = (t*e : ℕ) * ordp D.Kt (D.V.sectFin v)
      (D.qroot (D.V.sectFin v))) : D.ℓ ∣ t*e := by
  obtain ⟨_,hnd,hpole⟩ := marked_moduliPole D hv
  rw [D.ordp_qroot_sect,hpole] at h
  have he : (ramIdx D.Fmod v : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' v).ne'
  have hℓ := D.ℓ_pos.ne'
  have heq : (↑(t*e) : ℤ) * moduliPoleOrder D v = (D.ℓ : ℤ) * (2 * ramIdx D.Fmod v * a) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    push_cast at h
    field_simp [he,hℓ] at h
    linarith only [h]
  have hdiv : (D.ℓ : ℤ) ∣ ((t*e*moduliPoleOrder D v : ℕ) : ℤ) := by
    exact ⟨_,by push_cast; exact_mod_cast heq⟩
  exact (D.prime.ℓ_prime.dvd_mul.mp (Int.natCast_dvd_natCast.mp hdiv)).resolve_right hnd

/-- To match a marked pilot order on the t-th power in another
number-field completion, its ramification index or the power must
supply the auxiliary prime. This holds for any field of moduli. -/
theorem aux_dvd_power_mul_ramification {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad)
    {L : Type*} [Field L] [NumberField L] (w : FinitePlace L) (t : ℕ)
    (y : completionAt L w) (hy : y ≠ 0)
    (h : ordp L w y = t * ordp D.Kt (D.V.sectFin v) (D.qroot (D.V.sectFin v))) :
    D.ℓ ∣ t * ramIdx L w := by
  let a := WithZero.log (Valued.v y)
  have hz := ordp_eq_of_valued w y a (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hy)).symm
  have he : (ramIdx L w : ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' w).ne'
  apply aux_dvd_of_integral_pilot_order D hv t (ramIdx L w) (-a)
  rw [Int.cast_neg,Nat.cast_mul]
  rw [hz,div_eq_iff he] at h
  linarith only [h]

/-- An algebraic scalar matching the original marked order requires
a field of degree at least ℓ. -/
theorem aux_le_degree_of_matching_pilot_order {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad)
    {L : Type*} [Field L] [NumberField L] (w : FinitePlace L) (y : completionAt L w) (hy : y ≠ 0)
    (h : ordp L w y = ordp D.Kt (D.V.sectFin v) (D.qroot (D.V.sectFin v))) :
    D.ℓ ≤ Module.finrank ℚ L := by
  have hd := aux_dvd_power_mul_ramification D hv w 1 y hy (by simpa using h)
  rw [one_mul] at hd
  exact (Nat.le_of_dvd (ramIdx_pos' w) hd).trans (ramIdx_le_finrank w)

/-- Even allowing a different rational scalar at one marked place, the
original norm can only be reproduced on a power divisible by ℓ. -/
theorem aux_dvd_of_rational_powered_pilot_norm {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad)
    (t : ℕ) (b : ℚˣ)
    (h : ‖((b : ℚ) : completionAt D.Kt (D.V.sectFin v))‖ = ‖D.qroot (D.V.sectFin v)^t‖) :
    D.ℓ ∣ t := by
  let w := D.V.sectFin v
  have ho : ordp D.Kt w ((b : ℚ) : completionAt D.Kt w) = ordp D.Kt w (D.qroot w ^ t) :=
    congrArg (fun x : ℝ => -Real.log x / (localDeg D.Kt w * Real.log (residueChar w))) h
  rw [ordp_ratCast,ordp_pow'] at ho
  simpa using aux_dvd_of_integral_pilot_order D hv t 1 (padicValRat (residueChar w) (b : ℚ))
    (by simpa using ho)

end MochizukiABC
