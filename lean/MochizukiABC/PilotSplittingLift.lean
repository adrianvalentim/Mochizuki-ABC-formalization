import MochizukiABC.ProcessionGaloisSaturation
import Iut.Multiradial.PrimeStrip.VdashRes
import Iut.Multiradial.PrimeStrip.FRlfBlack
import Iut.Multiradial.PrimeStrip.KummerLiftPf
import Iut.ThetaLink.Link

/-! At a marked place, the canonical multiplicative lift of an absolute
Galois automorphism preserves the characteristic splitting orbit exactly
when it preserves the all-level Kummer class of the Tate period. -/

namespace MochizukiABC
open Iut Iut.Multiradial Iut.Multiradial.PrimeStrip Iut.Frobenioid Iut.Reconstruction
noncomputable section

variable (D : InitialThetaData.{0}) (v : Vnon D) (hv : v ∈ D.VBad)

/-- The actual Tate period in the embedded completion used for the
mono-analytic Galois group. -/
def embeddedTatePeriod : (Lv D v)ˣ :=
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  Units.map (eL (pv D v) (Kv D v)).toMonoidHom (qv D v hv)

private theorem splitting_power_eq_period :
    nOrb D v • tauElt D v =
      Additive.ofMul (PAdicGalois.ιF (p := pv D v) (Lv D v) (embeddedTatePeriod D v hv)) := by
  rw [nOrb, if_pos hv, tauElt, dif_pos hv, ← toMul_pow, (qRootExists D v hv).choose_spec]
  rfl

variable (g : Gv D v ≃ₜ* Gv D v)
local notation "liftM" => PAdicGalois.ofMulAut (mulLift (pv D v) g)

include g in
private theorem splitting_lift_smul (a : Gv D v) (m : PAdicGalois.Mul (pv D v)) :
    liftM (a • m) = g a • liftM m := by
  apply Additive.toMul.injective
  apply Units.ext
  exact mulLift_smul g a m.toMul (a • m.toMul) rfl

/-- For the unmodified Kummer lift acting on the whole algebraic closure,
the splitting orbit condition at a bad place is precisely fixation of
the period, even when a chosen root of the period moves. -/
theorem splitting_lift_orbit_iff_period :
    liftM (tauElt D v) ∈ tauOrbit D v ↔
      galEquiv_multEquiv (pv D v) (pv D v) g (embeddedTatePeriod D v hv) = embeddedTatePeriod D v hv := by
  let τ := tauElt D v
  let n := nOrb D v
  have hc : liftM τ ∈ tauOrbit D v ↔ liftM (n • τ) = n • τ := by
    rw [map_nsmul]
    constructor
    · rintro ⟨ζ,_,hn,hζ⟩
      change liftM τ = τ + ζ at hζ
      rw [hζ,nsmul_add,hn,add_zero]
    · intro h
      refine ⟨liftM τ - τ, ?_, by rw [nsmul_sub,h,sub_self], by abel⟩
      intro a
      obtain ⟨b,rfl⟩ := g.surjective a
      rw [smul_sub, ← splitting_lift_smul, tauElt_fixed, tauElt_fixed]
  change liftM τ ∈ tauOrbit D v ↔ _
  rw [hc, show n • τ = _ from splitting_power_eq_period D v hv]
  change mulLift (pv D v) g (PAdicGalois.ιF (Lv D v) _) = PAdicGalois.ιF (Lv D v) _ ↔ _
  rw [show mulLift (pv D v) g (PAdicGalois.ιF (Lv D v) (embeddedTatePeriod D v hv)) =
      PAdicGalois.ιF (Lv D v) (galEquiv_multEquiv (pv D v) (pv D v) g (embeddedTatePeriod D v hv))
    from mulLift_algebraMap g _]
  exact (PAdicGalois.ιF_injective (p := pv D v) (Lv D v)).eq_iff

/-- The actual split Frobenioid automorphism obtained by restricting the
canonical lift on the whole multiplicative algebraic closure. -/
def pilotSplitIso
    (h : H1ZHatGEquivOf g (kummerZHatG (pv D v) (Lv D v) _ (embeddedTatePeriod D v hv)) =
      kummerZHatG (pv D v) (Lv D v) _ (embeddedTatePeriod D v hv)) :
    (fVdashModel D v).Iso (fVdashModel D v) :=
  resIso g liftM (splitting_lift_smul D v g) (fun m => PAdicGalois.ord_mulLift g m.toMul)
    ((splitting_lift_orbit_iff_period D v hv g).mpr ((pilot_kummer_transport_iff g _ _).mp h))

theorem pilotSplitIso_group
    (h : H1ZHatGEquivOf g (kummerZHatG (pv D v) (Lv D v) _ (embeddedTatePeriod D v hv)) =
      kummerZHatG (pv D v) (Lv D v) _ (embeddedTatePeriod D v hv)) :
    (pilotSplitIso D v hv g h).iso.D = OrbitObj.equivOfIso g := rfl

private theorem lift_mem_units_iff (x : (PadicAlgCl (pv D v))ˣ) :
    mulLift (pv D v) g x ∈ unitsOneBar (pv D v) ↔ x ∈ unitsOneBar (pv D v) := by
  change ‖(mulLift (pv D v) g x : PadicAlgCl (pv D v))‖ = 1 ↔ ‖(x : PadicAlgCl (pv D v))‖ = 1
  rw [← PAdicGalois.ordU_eq_zero_iff, ← PAdicGalois.ordU_eq_zero_iff, PAdicGalois.ord_mulLift g]

private def liftOnUnits : unitsOneBar (pv D v) ≃* unitsOneBar (pv D v) :=
  ((mulLift (pv D v) g).subgroupMap _).trans (MulEquiv.subgroupCongr (by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (lift_mem_units_iff D v g y).mpr hy
    · intro hx
      refine ⟨(mulLift (pv D v) g).symm x, ?_, (mulLift (pv D v) g).apply_symm_apply x⟩
      apply (lift_mem_units_iff D v g _).mp
      simpa using hx))

/-- The arithmetic lift on norm-one units descends through all torsion,
giving the actual units-modulo-roots-of-unity constituent of the strip. -/
def pilotUnitIso : (fmuModel D v).Iso (fmuModel D v) where
  G := g
  M := QuotientGroup.congr _ _ (liftOnUnits D v g) (MulEquiv.map_torsion _)
  equivariant a m := by
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective m
    change QuotientGroup.mk (liftOnUnits D v g (actU _ (Lv D v) a u)) =
      (QuotientGroup.mk (actU _ (Lv D v) (g a) (liftOnUnits D v g u)) : OxMuBar (pv D v))
    apply congrArg QuotientGroup.mk
    apply Subtype.ext
    apply Units.ext
    exact mulLift_smul g a u.val (actU _ (Lv D v) a u).val rfl

/-- Modulo the designated roots of unity, the canonical lift really
acts as the identity on each power of the characteristic generator. -/
theorem pilotSplit_power_class
    (h : galEquiv_multEquiv (pv D v) (pv D v) g (embeddedTatePeriod D v hv) =
      embeddedTatePeriod D v hv) (k : ℕ) :
    (QuotientGroup.mk (mulLift (pv D v) g (tauUnit D v ^ k)) : UnitsModMu (pv D v) (2 * D.ℓ)) =
      QuotientGroup.mk (tauUnit D v ^ k) := by
  obtain ⟨ζ, _, hn, hζ⟩ := (splitting_lift_orbit_iff_period D v hv g).mpr h
  change liftM (tauElt D v) = tauElt D v + ζ at hζ
  have hpow := congrArg Additive.toMul hζ
  change mulLift (pv D v) g (tauUnit D v) = tauUnit D v * ζ.toMul at hpow
  have hroot : ζ.toMul ^ (2 * D.ℓ) = 1 := by
    rw [nOrb, if_pos hv] at hn
    exact congrArg Additive.toMul hn
  have hz := (QuotientGroup.eq_one_iff ζ.toMul (N := rootsOfUnity (2 * D.ℓ) _)).mpr
    ((mem_rootsOfUnity _ _).mpr hroot)
  let f := QuotientGroup.mk' (rootsOfUnity (2 * D.ℓ) (PadicAlgCl (pv D v)))
  have hτ : f (mulLift (pv D v) g (tauUnit D v)) = f (tauUnit D v) := by
    rw [hpow, map_mul, show f ζ.toMul = 1 from hz]
    exact mul_one (f (tauUnit D v))
  change f (mulLift (pv D v) g (tauUnit D v ^ k)) = f (tauUnit D v ^ k)
  simp only [map_pow, hτ]

/-- On the split model, pair the canonical action on units with the
identity on the monoid of powers of the splitting generator. -/
def pilotBlackIso : (fBlackModel D v).Iso (fBlackModel D v) where
  G := g
  M := (MulEquiv.refl _).prodCongr (pilotUnitIso D v g).M
  equivariant a x := Prod.ext rfl ((pilotUnitIso D v g).equivariant a x.2)

/-- Forgetting units to pass to the realified local divisor monoid
kills the change, even when the integral hull of the log-shell changes. -/
theorem pilotBlackIso_realified (x : BlackRlf (fBlackModel D v)) :
    blackMap (pilotBlackIso D v g) x = x := by
  apply rlfMap_id_of
  intro a
  obtain ⟨y,hy⟩ := Associates.mk_surjective a.toMul
  apply Additive.toMul.injective
  change assocMap _ a.toMul = a.toMul
  rw [← hy,assocMap_mk]
  apply (assocProdEquiv (OBlackV D v) (OxMuBar (pv D v))).injective
  rfl

/-- The same unit action at each specified place extends to all the
realified prime-strip data, with identity on the global Frobenioid. -/
def pilotRealifiedIso (family : ∀ w : Vnon D, Gv D w ≃ₜ* Gv D w) :
    (FRlfBlackData.ofThetaData D).Iso (FRlfBlackData.ofThetaData D) where
  glob := FRlfGlobalIso.refl _
  strip := ⟨fun w => pilotBlackIso D w (family w), fun _ => GMObj.Iso.refl _⟩
  rhoNon w x := pilotBlackIso_realified D w _ ((FRlfBlackData.ofThetaData D).rhoNon w x)
  rhoArc w x := (FRlfBlackData.Iso.refl (FRlfBlackData.ofThetaData D)).rhoArc w x

open Iut.ThetaLink Iut.HodgeTheater

/-- Use one specified Galois comparison at each finite place on the
arithmetic unit strip, and the identity at the infinite places. -/
def pilotUnitFamily (family : ∀ w : Vnon D, Gv D w ≃ₜ* Gv D w) :
    (FMuStrip.ofThetaData D).Iso (FMuStrip.ofThetaData D) :=
  ⟨fun w => pilotUnitIso D w (family w), fun _ => GMObj.Iso.refl _⟩

/-- In specified unit charts, the horizontal Θ-link admits the prescribed
arithmetic family. Its value-group arrow still sends the Θ-pilot to the
q-pilot. -/
theorem exists_thetaLink_with_pilotUnitFamily
    (H J : ThetaPmEllNFHT D) (i : H.Fmu.Iso (FMuStrip.ofThetaData D))
    (j : (FMuStrip.ofThetaData D).Iso J.Fmu) (family : ∀ w : Vnon D, Gv D w ≃ₜ* Gv D w) :
    ∃ f : ThetaLinkLGP D H J, f.unit = (i.trans (pilotUnitFamily D family)).trans j ∧
      f.val.toLinearEquiv (gauStrip D H).pilot = (qStrip D J).pilot := by
  let u := (i.trans (pilotUnitFamily D family)).trans j
  exact ⟨(ThetaLinkIso.unitEquiv H J).symm u, (ThetaLinkIso.unitEquiv H J).apply_symm_apply u,
    ThetaLinkIso.map_pilot _⟩

end
end MochizukiABC
