import Iut.Multiradial.PrimeStrip.FRlfBlack
import Iut.Frobenioid.GlobalUnique
import LocalClassFieldTheory.NumberField.KroneckerDensity.Bauer
import MochizukiABC.ProductFormulaReading
import MochizukiABC.BadShell
import Iut.Arakelov.QPilot
import Iut.Cor312.ThetaData.TateStructureUnique
import Iut.Concrete.LocalConstruct.TensorIntegral

/-!
# The marked finite divisor of a prime-strip

IUT II, Definition 4.9(viii), uses the primitive generators at the bad
places and the maps ρ to specify the pilot. IUT III, Remark 2.4.2(i),
retains this marking after forgetting units. We compute the resulting
divisor in the common global realization of the vendored prime-strips.
-/

noncomputable section

namespace MochizukiABC

open Iut Iut.Multiradial Iut.Multiradial.PrimeStrip Iut.Frobenioid
open Iut.Frobenioid.GlobalRealified Iut.Frobenioid.Angular TensorProduct

variable {D : InitialThetaData.{0}}

private def assocEquiv {X Y : GMObj} (f : X.Iso Y) :
    Additive (Associates X.M) ≃+ Additive (Associates Y.M) where
  toFun := blackArcMap f
  invFun := blackArcMap f.symm
  left_inv := blackArcMap_symm_apply f
  right_inv x := by
    change Additive.ofMul (assocMap _ (assocMap _ (Additive.toMul x))) = x
    rw [← assocMap_comp, assocMap_id_of _ (fun m => f.M.apply_symm_apply m)]
    rfl
  map_add' := map_add _

private def natModel (v : Vnon D) :
    ℕ ≃+ Additive (Associates (fBlackModel D v).M) :=
  (coneEquivNat _ (ordTau_pos D v)).trans (blackCoord D v).symm

private theorem canonical_one {A : Type*} [AddMonoid A] (e f : ℕ ≃+ A) : e 1 = f 1 := by
  let g := e.trans f.symm
  have scaling (k : ℕ ≃+ ℕ) (n : ℕ) : k n = n * k 1 := by
    simpa only [nsmul_eq_mul, Nat.cast_id, mul_one] using map_nsmul k n 1
  have h := scaling g (g.symm 1)
  rw [g.apply_symm_apply] at h
  have hone := Nat.eq_one_of_dvd_one (show g 1 ∣ 1 from ⟨g.symm 1, h.trans (Nat.mul_comm _ _)⟩)
  exact f.symm.injective (by simpa [g] using hone)

/-- The intrinsic generator of the quotient by units at a finite place. -/
def stripGenerator {v : Vnon D} (C : FBlackComp D v) : Additive (Associates C.X.M) :=
  ((natModel v).trans (assocEquiv C.equiv_model.some.symm)) 1

theorem stripGenerator_eq {v : Vnon D} (C : FBlackComp D v)
    (e : ℕ ≃+ Additive (Associates C.X.M)) : stripGenerator C = e 1 :=
  canonical_one _ e

/-- Every constituent isomorphism preserves the generator before realification. -/
theorem map_stripGenerator {v : Vnon D} (C E : FBlackComp D v) (f : C.X.Iso E.X) :
    blackArcMap f (stripGenerator C) = stripGenerator E :=
  (canonical_one (((natModel v).trans (assocEquiv C.equiv_model.some.symm)).trans
    (assocEquiv f)) _)

/-- The marked generator in the global finite-place divisor monoid. -/
def stripPilotAt (P : FRlfBlackData D) (v : Vnon D) :
    phiAt (Sum.inl v : GlobalRealified.Place (Kmod D)) :=
  (P.rhoNon v).symm (stripGenerator (P.strip.non v) ⊗ₜ[ℕ] (1 : NNReal))

/-- Commutativity with ρ in a common realization equates the two marked coefficients. -/
theorem stripPilotAt_eq_of_iso {P Q : FRlfBlackData D} (f : P.Iso Q) (v : Vnon D) :
    stripPilotAt P v = stripPilotAt Q v := by
  apply (Q.rhoNon v).injective
  rw [← f.rhoNon v, stripPilotAt, stripPilotAt, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]
  change blackArcMap (f.strip.1 v) (stripGenerator _) ⊗ₜ[ℕ] (1 : NNReal) = _
  rw [map_stripGenerator _ (Q.strip.non v)]

/-- The actual coefficient, in the divisor units of the vendored global model. -/
theorem stripPilotAt_coordinate (P : FRlfBlackStrip D) (v : Vnon D) :
    (phiAtEquiv _ (stripPilotAt P.X v) : ℝ) =
      coord (logMod (Sum.inl v : GlobalRealified.Place (Kmod D))) (Sum.inl v) *
        GlobalRealified.localDeg (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
          (Sum.inl v : GlobalRealified.Place (Kmod D)) * ordTau D v := by
  rw [stripPilotAt_eq_of_iso P.equiv_model.some]
  unfold stripPilotAt
  rw [stripGenerator_eq _ (natModel v)]
  change ((phiAtEquiv _) ((rhoModelNon D v).symm
    ((blackToVdash D v) (natModel v 1 ⊗ₜ[ℕ] (1 : NNReal)))) : ℝ) = _
  simp only [rhoModelNon, AddEquiv.symm_trans_apply, AddEquiv.apply_symm_apply,
    AddEquiv.symm_symm]
  have hcoord : (rlfCoord _ (ordTau_pos D v) (blackToVdash D v
      (natModel v 1 ⊗ₜ[ℕ] (1 : NNReal))) : ℝ) = ordTau D v := by
    simp [rlfCoord, blackToVdash, natModel, nnScale]
    rfl
  change _ / (1 / _) = _
  rw [hcoord, one_div, div_inv_eq_mul]
  ring

/-- The effective divisor of the bad-place generators in the fixed field-of-moduli model. -/
def stripPilotDivisor (P : FRlfBlackData D) : ArithDiv (Kmod D) :=
  ∑ v ∈ (vbad_finite D.bad_finite).toFinset, (stripPilotAt P v).1

/-- A global arithmetic line bundle with the negative sign of the pilot in IUT II. -/
def stripPilotLine (P : FRlfBlackData D) : GlobalRealified (Kmod D) :=
  ⟨pt, -stripPilotDivisor P⟩

theorem stripPilotLine_eq_of_iso {P Q : FRlfBlackData D} (f : P.Iso Q) :
    stripPilotLine P = stripPilotLine Q := by
  unfold stripPilotLine stripPilotDivisor
  simp_rw [stripPilotAt_eq_of_iso f]

/-- Its degree is the negative sum over the bad places, using the ordinary
divisor units of the common model. -/
theorem stripPilotLine_degree (P : FRlfBlackStrip D) :
    (stripPilotLine P.X).degree = -∑ v ∈ (vbad_finite D.bad_finite).toFinset,
      coord (logMod (Sum.inl v : GlobalRealified.Place (Kmod D))) (Sum.inl v) *
      GlobalRealified.localDeg (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
        (Sum.inl v : GlobalRealified.Place (Kmod D)) * ordTau D v *
      Real.log (Arakelov.primeNorm v) := by
  change degArith _ (-stripPilotDivisor P.X) = _
  rw [map_neg]
  unfold stripPilotDivisor
  rw [map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [eq_single_of_mem_phiAt (stripPilotAt P.X v).2, degArith_single_inl]
  exact congrArg (· * Real.log (Arakelov.primeNorm v)) (stripPilotAt_coordinate P v)

theorem stripPilotLine_degree_neg (P : FRlfBlackStrip D) : (stripPilotLine P.X).degree < 0 := by
  rw [stripPilotLine_degree, neg_lt_zero]
  obtain ⟨w, hw⟩ := D.global.bad_nonempty
  apply Finset.sum_pos
  · intro v _
    exact mul_pos (mul_pos (mul_pos (coord_logMod_pos D v) (localDeg_pos D v)) (ordTau_pos D v))
      (Real.log_pos (Arakelov.one_lt_primeNorm v))
  · exact ⟨w, by simpa using hw⟩

private theorem calibrated_additive_readings {A : Type*} [AddCommGroup A] (f g : A →+ ℝ)
    (p : A) (hf : f p = 1) (hg : g p = 1) (hpos : ∀ x, 0 < f x → 0 < g x) (x : A) :
    f x = g x := by
  have bound (y : A) : g y ≤ f y := by
    by_contra! h
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
    rw [Rat.cast_def] at hq₁ hq₂
    have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    have z := hpos (q.num • p - q.den • y)
    simp only [map_sub, map_zsmul, map_nsmul, zsmul_eq_mul, nsmul_eq_mul, hf, hg,
      mul_one, sub_pos] at z
    have := z (by simpa only [mul_comm] using (lt_div_iff₀ hd).mp hq₁)
    linarith [((div_lt_iff₀ hd).mp hq₂), mul_comm (q.den : ℝ) (g y)]
  exact le_antisymm (by simpa using bound (-x)) (bound x)

/-- The strip's algebraic-closure valuation and the packet valuation agree on the entire
completion's group of units, since both take the value one at the residue characteristic. -/
theorem stripOrd_eq_ordp (v : Vnon D) (x : (Kv D v)ˣ) :
    PAdicGalois.ord (pv D v) (toMul D v x) = ordp D.Kt (D.V.sectFin v) x := by
  let w := D.V.sectFin v
  let f : Additive (Kv D v)ˣ →+ ℝ :=
    { toFun := fun y => ordp D.Kt w (Additive.toMul y : (Kv D v)ˣ)
      map_zero' := by simp [ordp]
      map_add' := fun y z => LocalConstruct.ordp_mul w _ _ (Additive.toMul y).ne_zero
        (Additive.toMul z).ne_zero }
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  let g := (PAdicGalois.ord (pv D v)).comp (MonoidHom.toAdditive
    (Units.map (iota (pv D v) (Kv D v)).toRingHom.toMonoidHom))
  let p := Additive.ofMul (Units.mk0 ((pv D v : ℕ) : Kv D v)
    (LocalConstruct.natCast_prime_ne_zero_completion w (pv D v)))
  have hf : f p = 1 := LocalConstruct.ordp_natCast_prime (w := w) rfl
  have hp : toMul D v (Additive.toMul p) = pMul D v := by
    apply Additive.toMul.injective
    apply Units.ext
    change iota (pv D v) (Kv D v) ((pv D v : ℕ) : Kv D v) =
      algebraMap ℚ_[pv D v] (PadicAlgCl (pv D v)) (pv D v)
    simp
  have hg : g p = 1 := (congrArg (PAdicGalois.ord (pv D v)) hp).trans (ord_pMul D v)
  refine (calibrated_additive_readings f g p hf hg (fun y hy => ?_) (Additive.ofMul x)).symm
  apply ord_toMul_pos D v
  change 0 < -Real.log _ / _ at hy
  have hden : 0 < (Iut.localDeg D.Kt w : ℝ) * Real.log (residueChar w) := by
    exact mul_pos (by exact_mod_cast LocalTheory.localDeg_pos D.Kt w)
      (Real.log_pos (by exact_mod_cast (residueChar_prime w).one_lt))
  have hlog := (div_pos_iff_of_pos_right hden).mp hy
  exact lt_of_not_ge (fun h => (not_lt_of_ge (Real.log_nonneg h)) (neg_pos.mp hlog))

/-- At a bad place the primitive generator has exactly the wall's Tate-root order. -/
theorem stripOrdTau_eq_qroot (v : Vnon D) (hv : v ∈ D.VBad) :
    ordTau D v = ordp D.Kt (D.V.sectFin v) (D.qroot (D.V.sectFin v)) := by
  let w := D.V.sectFin v
  let S := D.localData.tateX v hv
  haveI := S.t.tateCurve_isElliptic (twelve_ne_zero w)
  have hE : (Xv D v).E = (D.E.map (algebraMap D.F D.Kt)).map
      (NumberField.FinitePlace.embedding w.maximalIdeal) :=
    congrArg (·.map (NumberField.FinitePlace.embedding w.maximalIdeal)) D.orb.XKu_to_XK.E_eq
  have hj : S.t.tateJ = NumberField.FinitePlace.embedding w.maximalIdeal
      (algebraMap D.Fmod D.Kt D.jmod) := by
    rw [S.t.tateJ_eq_j (twelve_ne_zero w), ← Iut.j_congr S.hC,
      WeierstrassCurve.variableChange_j]
    change (Xv D v).E.j = _
    rw [Iut.j_congr hE,
      WeierstrassCurve.map_j, WeierstrassCurve.map_j]
    rfl
  have hn := S.t.norm_tateJ (twelve_ne_zero w)
  rw [hj] at hn
  have hn' : ‖(NumberField.FinitePlace.embedding w.maximalIdeal
      (algebraMap D.Fmod D.Kt D.jmod) : Kv D v)‖ = ‖(qv D v hv).val‖⁻¹ := hn
  have hq : ordp D.Kt w (qv D v hv) =
      -ordp D.Kt w (NumberField.FinitePlace.embedding w.maximalIdeal
        (algebraMap D.Fmod D.Kt D.jmod)) := by
    unfold ordp
    rw [hn', Real.log_inv]
    ring
  rw [ordTau, dif_pos hv, stripOrd_eq_ordp, D.ordp_qroot_sect, hq]
  rw [InitialThetaData.qDeg, if_pos hv, ← ordp_embedCompletion (D.V.sectFin_liesOver v),
    embedCompletion_embedding]

private theorem logMod_weight (v : Vnon D) :
    coord (logMod (Sum.inl v : GlobalRealified.Place (Kmod D))) (Sum.inl v) *
      Real.log (Arakelov.primeNorm v) =
    (Iut.localDeg D.Fmod v : ℝ) * Real.log (residueChar v) := by
  obtain ⟨h0, _⟩ := pv_ne_zero_lt_one D v
  let L := Arakelov.ArithLineBundle.principal (GlobalRealified.pv v) h0
  rw [coord_logMod_inl v h0, ← L.finDeg_eq_ord, L.finDeg_eq_ordp]
  have hp : ordp D.Fmod v (L.fin v) = 1 := by
    change ordp D.Fmod v (NumberField.FinitePlace.embedding v.maximalIdeal
      (GlobalRealified.pv v)) = 1
    simp only [GlobalRealified.pv, under_int_eq, Ideal.absNorm_span_natCast, Module.finrank_self, pow_one, map_natCast]
    exact LocalConstruct.ordp_natCast_prime rfl
  rw [hp, mul_one]

/-- In the vendored model the ordinary degree of a bad-place generator equals
the printed weight of Remark 2.4.2(ii) times the relative local degree. -/
theorem stripPilotAt_degree (P : FRlfBlackStrip D) (v : Vnon D) (hv : v ∈ D.VBad) :
    degArith _ (stripPilotAt P.X v).1 =
      GlobalRealified.localDeg (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
        (Sum.inl v : GlobalRealified.Place (Kmod D)) *
      (Iut.localDeg D.Fmod v * Real.log (residueChar v) *
        ordp D.Kt (D.V.sectFin v) (D.qroot (D.V.sectFin v))) := by
  rw [eq_single_of_mem_phiAt (stripPilotAt P.X v).2, degArith_single_inl]
  change (phiAtEquiv _ (stripPilotAt P.X v) : ℝ) * _ = _
  rw [stripPilotAt_coordinate, stripOrdTau_eq_qroot _ hv, ← logMod_weight (D := D) v]
  ring

/-- Read the marked divisor in the local degree normalization of Remark 2.4.2(ii).
Good places contribute zero to the q-pilot. -/
def stripPilotWeight (P : FRlfBlackData D) (v : Vnon D) : ℝ :=
  open scoped Classical in
  if v ∈ D.VBad then degArith _ (stripPilotAt P v).1 /
    GlobalRealified.localDeg (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
      (Sum.inl v : GlobalRealified.Place (Kmod D)) else 0

theorem stripPilotWeight_eq (P : FRlfBlackStrip D) (v : Vnon D) :
    stripPilotWeight P.X v = Iut.localDeg D.Fmod v * Real.log (residueChar v) *
      ordp D.Kt (D.V.sectFin v) (D.qroot (D.V.sectFin v)) := by
  classical
  unfold stripPilotWeight
  by_cases hv : v ∈ D.VBad
  · rw [if_pos hv, stripPilotAt_degree P v hv, mul_div_cancel_left₀ _ (localDeg_pos D v).ne']
  · simp [hv, D.ordp_qroot_sect, InitialThetaData.qDeg]

/-- Applying the usual field-of-moduli average to the recovered weights gives the
signed input log-volume in Step (xi-e), for every strip over the same datum. -/
theorem stripPilot_reading (P : FRlfBlackStrip D) :
    -(∑ p ∈ D.badChars.subtype Nat.Prime, ∑ u : LocalTheory.Fiber D.Fmod (.finite p),
      stripPilotWeight P.X (LocalTheory.fiberPlace D.Fmod u) / Module.finrank ℚ D.Fmod) =
      -D.qPilot.absLogQ := by
  have h := Arakelov.sectDeg_qPowDatum D 1
  simp only [Nat.cast_one, one_mul] at h
  rw [← h]
  congr 1
  unfold Arakelov.ScalingDatum.sectDeg
  apply Finset.sum_congr rfl
  intro p _
  unfold Arakelov.ScalingDatum.sectDegAt
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [stripPilotWeight_eq, LocalTheory.residueChar_fiberPlace, LocalTheory.weight_finite_eq]
  unfold placeWeight
  change _ = _ * (_ * ordp D.Kt _ (D.qroot _ ^ 1))
  rw [pow_one]
  let v := D.V.sectFin (LocalTheory.fiberPlace D.Fmod u)
  change _ = _ * (_ * ordp D.Kt v (D.qroot v))
  ring

/-- At every bad place the relative local degree appearing in ρ is at least ℓ. -/
theorem stripPilot_localDeg_ge_ell (v : Vnon D) (hv : v ∈ D.VBad) :
    (D.ℓ : ℝ) ≤ GlobalRealified.localDeg (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
      (Sum.inl v : GlobalRealified.Place (Kmod D)) := by
  let w := D.V.sectFin v
  let u := placeUnder (k := D.F) w
  have hwu : Iut.FinitePlace.LiesOver w u := liesOver_placeUnder w
  have hwv : Iut.FinitePlace.LiesOver w v := D.V.sectFin_liesOver v
  haveI : w.maximalIdeal.asIdeal.LiesOver u.maximalIdeal.asIdeal := hwu
  haveI : w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hwv
  haveI huv : u.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal :=
    Ideal.LiesOver.tower_bot w.maximalIdeal.asIdeal _ _
  have he := ell_dvd_relRamIdx_of_qroot D hwu ⟨v, hv, huv⟩
  have hmod : D.ℓ ∣ relRamIdx w v := by
    rw [relRamIdx, Ideal.ramificationIdx'_algebra_tower' _ u.maximalIdeal.asIdeal w.maximalIdeal.asIdeal]
    exact dvd_mul_of_dvd_right he _
  have hdeg : D.ℓ ∣ relRamIdx w v * relInertDeg w v := dvd_mul_of_dvd_left hmod _
  change (D.ℓ : ℝ) ≤ ((relRamIdx w v * relInertDeg w v : ℕ) : ℝ)
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (relRamIdx_ne_zero hwv))
    (Nat.pos_of_ne_zero (inertiaDeg'_ne_zero hwv))) hdeg

private theorem stripPilot_sum_bad (P : FRlfBlackStrip D) :
    ∑ v ∈ (vbad_finite D.bad_finite).toFinset,
      stripPilotWeight P.X v / Module.finrank ℚ D.Fmod = D.qPilot.absLogQ := by
  classical
  let f (v : Vnon D) := stripPilotWeight P.X v / Module.finrank ℚ D.Fmod
  letI (p : ℕ) : Fintype {v : Vnon D // residueChar v = p} :=
    @Fintype.ofFinite _ (LocalTheory.fiber_finite D.Fmod p)
  have hs : ∀ v, residueChar v ∉ D.badChars → f v = 0 := by
    intro v hv
    have h := D.qroot_eq_one (D.V.sectFin v) (by rwa [residueChar_eq_of_liesOver
      (D.V.sectFin_liesOver v)])
    simp [f, stripPilotWeight_eq, h, ordp]
  have hsup : Function.support f ⊆ ↑(vbad_finite D.bad_finite).toFinset := by
    intro v hv
    by_contra h
    exact hv (by simp [f, stripPilotWeight, (show v ∉ D.VBad by simpa using h)])
  change ∑ v ∈ _, f v = _
  rw [← finsum_eq_sum_of_support_subset f hsup, Arakelov.finsum_eq_sum_fiber f _ hs]
  have hp := neg_inj.mp (stripPilot_reading P)
  rw [← hp]
  calc
    _ = ∑ p ∈ D.badChars.subtype Nat.Prime,
        ∑ v : {v : Vnon D // residueChar v = p}, f v.1 :=
      (Finset.sum_subtype_of_mem _ D.badChars_prime).symm
    _ = _ := Finset.sum_congr rfl fun p _ =>
      (Fintype.sum_equiv (LocalTheory.fiberFiniteEquiv D.Fmod p) _ _ (fun _ => rfl)).symm

/-- In the vendored common realization, the raw normalized degree overshoots the
magnitude of the input by at least ℓ. Recovering the input uses the relative
local normalizations in the preceding reading theorem. -/
theorem stripPilotLine_degreeNorm_le (P : FRlfBlackStrip D) :
    (stripPilotLine P.X).degreeNorm ≤ -(D.ℓ * D.qPilot.absLogQ) := by
  have hpos := LocalTheory.finrank_pos D.Fmod
  change degArith _ (-stripPilotDivisor P.X) / _ ≤ _
  rw [map_neg, neg_div, neg_le_neg_iff, ← stripPilot_sum_bad P, Finset.mul_sum]
  unfold stripPilotDivisor
  rw [map_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro v hv
  have hb : v ∈ D.VBad := (vbad_finite D.bad_finite).mem_toFinset.mp hv
  have hW : 0 ≤ stripPilotWeight P.X v := by
    rw [stripPilotWeight_eq]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (D.ordp_qroot_nonneg _)
  have hid : degArith _ (stripPilotAt P.X v).1 =
      GlobalRealified.localDeg (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
        (Sum.inl v : GlobalRealified.Place (Kmod D)) * stripPilotWeight P.X v := by
    rw [stripPilotWeight_eq, stripPilotAt_degree P v hb]
  rw [hid, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (stripPilot_localDeg_ge_ell v hb) hW) hpos.le

theorem stripPilotLine_degreeNorm_lt_input (P : FRlfBlackStrip D) :
    (stripPilotLine P.X).degreeNorm < -D.qPilot.absLogQ := by
  apply (stripPilotLine_degreeNorm_le P).trans_lt
  have hℓ : (1 : ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.one_lt
  exact neg_lt_neg (lt_mul_left (Wall.absLogQ_pos D) hℓ)

/-! ### Can the local weights be read from the global Picard class alone? -/

open NumberField

variable (D)

/-- At a completely split rational prime every choice of a section has relative degree one. -/
theorem stripPilot_exists_localDeg_one :
    ∃ v : Vnon D, GlobalRealified.localDeg
      (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
      (Sum.inl v : GlobalRealified.Place D.Fmod) = 1 := by
  obtain ⟨p, hp, hs⟩ := (NumberField.infinite_setOf_splitsCompletely D.Kt).nonempty
  let P : Nat.Primes := ⟨p, hp⟩
  obtain ⟨u, _⟩ := Finset.nonempty_of_sum_ne_zero
    (f := LocalTheory.weight D.Fmod (.finite P))
    (by rw [LocalTheory.weight_sum_one]; exact one_ne_zero)
  let v := LocalTheory.fiberPlace D.Fmod u
  let w := D.V.sectFin v
  have hwp : residueChar w = p := (residueChar_eq_of_liesOver (D.V.sectFin_liesOver v)).trans
    (LocalTheory.residueChar_fiberPlace D.Fmod u)
  have hm : w.maximalIdeal.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 D.Kt) :=
    ⟨w.maximalIdeal.isPrime, ⟨by rw [under_int_eq, hwp]⟩⟩
  obtain ⟨he, hf⟩ := hs.2 _ hm
  have hd : Iut.localDeg D.Kt w = 1 := by
    change w.maximalIdeal.asIdeal.ramificationIdx ℤ * w.maximalIdeal.asIdeal.inertiaDeg ℤ = 1
    rw [he, hf, one_mul]
  rw [localDeg_eq_mul (D.V.sectFin_liesOver v)] at hd
  refine ⟨v, ?_⟩
  change ((relRamIdx w v * relInertDeg w v : ℕ) : ℝ) = 1
  exact_mod_cast Nat.eq_one_of_mul_eq_one_left hd

/-- Two effective divisors of ordinary degree one represent one realified Picard
class. Dividing their ordinary degrees by their relative local degrees gives
different values on every genuine datum. -/
theorem stripPilot_no_picard_reading (read : (ArithDiv D.Fmod ⧸ ratFun D.Fmod) → ℝ) :
    ¬ ∀ v : Vnon D, read (Submodule.Quotient.mk (single (Sum.inl v)
      (1 / Real.log (Arakelov.primeNorm v)))) = 1 / GlobalRealified.localDeg
        (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
        (Sum.inl v : GlobalRealified.Place D.Fmod) := by
  obtain ⟨v, hv⟩ := D.global.bad_nonempty
  obtain ⟨w, hw⟩ := stripPilot_exists_localDeg_one D
  intro h
  have heq : (Submodule.Quotient.mk (single (Sum.inl v) (1 / Real.log (Arakelov.primeNorm v))) :
      ArithDiv D.Fmod ⧸ ratFun D.Fmod) =
      Submodule.Quotient.mk (single (Sum.inl w) (1 / Real.log (Arakelov.primeNorm w))) := by
    apply (Submodule.Quotient.eq _).mpr
    apply ker_degArith_le
    rw [LinearMap.mem_ker, map_sub, degArith_single_inl_div, degArith_single_inl_div, sub_self]
  have hvw := congrArg read heq
  rw [h v, h w, hw, div_one] at hvw
  have hd := stripPilot_localDeg_ge_ell (D := D) v hv
  have hℓ : (1 : ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.one_lt
  rw [div_eq_iff ((localDeg_pos D v).ne'), one_mul] at hvw
  linarith

/-- Even agreement just on the primitive generator at each finite place precludes a
monotone additive reading of global divisors that annihilates ordinary principal divisors. -/
theorem stripPilot_no_additive_reading (P : FRlfBlackStrip D) (read : ArithDiv D.Fmod →+ ℝ)
    (hm : Monotone read) (hp : ∀ a, read (classicalPrincipal D.Fmod a) = 0) :
    ¬ ∀ v : Vnon D, read (stripPilotAt P.X v).1 =
      degArith _ (stripPilotAt P.X v).1 / GlobalRealified.localDeg
        (Sum.inl (D.V.sectFin v) : GlobalRealified.Place D.Kt)
        (Sum.inl v : GlobalRealified.Place D.Fmod) := by
  intro h
  apply stripPilot_no_picard_reading D
    (fun x => (read (rationalPlaceDivisor D.Fmod .infinite) / Module.finrank ℚ D.Fmod) *
      picDeg D.Fmod x)
  intro v
  rw [picDeg_mk, degArith_single_inl_div, mul_one]
  let X := (stripPilotAt P.X v).1
  have hpos : 0 < degArith D.Fmod X := by
    dsimp only [X]
    rw [eq_single_of_mem_phiAt (stripPilotAt P.X v).2, degArith_single_inl]
    change 0 < (phiAtEquiv _ (stripPilotAt P.X v) : ℝ) * _
    rw [stripPilotAt_coordinate]
    exact mul_pos (mul_pos (mul_pos (coord_logMod_pos D v) (localDeg_pos D v)) (ordTau_pos D v))
      (Real.log_pos (Arakelov.one_lt_primeNorm v))
  have he := (additive_reading_eq_degree read hm hp X).symm.trans (h v)
  apply mul_right_cancel₀ hpos.ne'
  calc
    _ = read (rationalPlaceDivisor D.Fmod .infinite) *
        (degArith D.Fmod X / Module.finrank ℚ D.Fmod) := by ring
    _ = _ := he.trans (by ring)

end MochizukiABC
