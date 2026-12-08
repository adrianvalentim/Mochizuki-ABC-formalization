import MochizukiABC.BadShell
import MochizukiABC.CanonicalFamily
import MochizukiABC.HeightComparison
import MochizukiABC.PilotSection
import MochizukiABC.Reduction
import Iut.WallEquiv.NonDerivable

/-!
# Comprehensive Audit of IUT III Step (xi) and 2019–2020 Revisions

This module provides a machine-checked Lean 4 audit of Mochizuki's 2019–2020 IUT III
revisions around Theorem 3.11 → Corollary 3.12, Step (xi) (Remarks 2.4.2, 3.9.4, 3.9.5,
3.10.2, 3.11.1(iii), 3.12.1(ii), and 3.12.2(ii)), extending `Iut.WallEquiv.NonDerivable`
and connecting to the exact bounded-degree *abc* equivalences of `MochizukiABC.HeightComparison`
and `MochizukiABC.PilotSection`.

## Structure of the Audit

1. **Part I (`OrderedLine`, `TaggedReal`, multiplicative `ℝ_{>0}`)**:
   Models two genuinely distinct 1-dimensional ordered real vector spaces (`{}^Θ ℝ` vs.
   `{}^q ℝ`, Remark 2.4.2(iii)–(vi) and Remark 3.12.2(ii)) and the multiplicative positive
   real monoid `ℝ_{>0}`. Proves uniqueness of `thetaIso` and `monoIso` under their respective
   normalizations, coordinate-free monodromy (`twoLine_holonomy_eq_smul`,
   `mult_holonomy_eq_rpow`), order-orientation rigidity
   (`not_nonneg_of_orderPreserving_pilot`), and the hull-membership dichotomy under
   `thetaIso` (`↔ 0 ≤ V`) versus `monoIso` (`↔ (s - 1)·a ≤ V`).
2. **Part II (`UpperQuot`, `ExtendedThm311Package`)**:
   Formalizes Mochizuki's set-theoretic `∧̄`-quotient `E ∧̄ S` (Remark 3.9.5(v)–(vi)),
   tensor-power determinant scaling `det_{⊗M}` for any `M ≥ 1` (`(Ob3)`–`(Ob4)`, `(sQ3)`),
   and arbitrary 1-column vertical log-Kummer shifts `(sQ4)`. Proves exact set equality
   between the quotient hull rays and the sets of scaled log-volumes of transported
   `(Ind3)` / `InHull` regions (`transportedHull_eq_image_lgp`,
   `transportedFullHull_eq_image_inHull`), proves downward-closedness and `(P1)` hull-closure
   invariance, proves faithfulness on genuine `InitialThetaData`, and proves non-derivability
   for every `M ≥ 1` and `m : ℤ` (`exists_extended_closedLoop_fails`).
3. **Part III (Remark 3.12.2(ii) toy model `(a^toy)`–`(f^toy)`)**:
   Formalizes both the general `(h, s, ε)` and Mochizuki's exact printed `s = 2` toy model,
   refuting the derivation of membership from simultaneous assignments alone
   (`toy_simultaneous_assignments_consistent`, `toy_mochizuki_exact_case`), placing the
   proof burden squarely on `(e^toy)`'s intrinsic-compatibility premise.
4. **Part IV (Remark 3.12.1(ii) generalized `λ`-Θ-link)**:
   Formalizes Mochizuki's exact `C_Θ` wording (`C_Θ ≥ -1` in Corollary 3.12 and
   `C_Θ ≥ -λ` for all `λ ∈ ℚ_{>0}` in Remark 3.12.1(ii)), proving on every genuine
   `D : InitialThetaData.{0}` that quantifying over `λ ∈ ℚ_{>0}` with fixed `R = -|log Θ|`
   is equivalent to `0 ≤ R` (`cTheta_ge_neg_lam_forall_iff_rhs_nonneg`), giving a
   conditional incompatibility whenever `R < 0` (`not_generalized_cor312_of_rhs_neg`).
5. **Part V (Unconditional container positivity & universal IUT III / IV slope trade-off)**:
   Proves `0 < logVol D (hullOf D (vcI D))` unconditionally for every genuine `D`, proves
   that any adelic region in `InHullOfImage D` reaching volume `≥ -|log q|` yields
   `Corollary312Variant` (and uniformly implies `ABC`), and proves the slope constraint
   `iut_slope_tradeoff` together with unconditional triviality whenever `κ ≤ 1`
   (`trivial_bound_of_slope_le_one`).
6. **Part VI (`iut_stepXI_audit_master`)**:
   Master summary combining Parts I–V with `SublinearPilotDeficit ↔ StatementII`,
   `SublinearHullRecovery ↔ StatementII`, and `Cor312VariantHolds → ABC`.
7. **Part VII (Pre-log-volume `(cQ3)` local-global `∧̄`-witnesses & `CanonicalFamily`)**:
   Formalizes both abstract `(cQ3)` local-global collections with `[FrdI]` Def. 1.2(i)
   linear morphisms and degree-0 Galois/unit actions (`LocalGlobalWitness`) and concrete
   `GlobalRealified D.Kt` degree-one (`f.deg = 1`) morphisms, explicitly separating the
   full designated hull target `-a ≤ R` (`Corollary312Variant`) from the `(Ind3)` target
   `-a ≤ R - gap(D)` (`SSIneq D`). Also records `canonicalNoncontainment_with_loopClosure`
   separating literal canonical set-containment failure from numerical loop closure.
8. **Part VIII (Exact 6-arrow trace of Remark 3.10.2 & Remark 3.11.1(iii))**:
   Formalizes the 2×4 commutative diagram of Remark 3.10.2 (p. 152) with the Θ-link
   (`Remark3102Diagram`), proves the exact diagram-chase collapse
   `comp3111 = k₄ ∘ l₃ = u₃ ∘ k₃`, traces the input `q`-pilot to `k₄ (l₃ pilotLGP)`,
   proves the arrow-by-arrow degree trichotomy (`remark3102_degree_trichotomy`), and
   proves non-derivability even when the full commuting Remark 3.10.2 diagram is bundled
   into `ExtendedThm311Package` (`exists_remark3102_extended_fails`).
-/

set_option autoImplicit false

namespace MochizukiABC

namespace StepXIAudit

open Iut Iut.Wall Iut.WallEquiv Iut.WallEquiv.NonDerivable Iut.LogLink

/-! ## Part I: Two Distinct Ordered Real Lines & Multiplicative Monoid (Remarks 2.4.2 & 3.12.2(ii)) -/

/-- An abstract 1-dimensional ordered real vector space equipped with an order-preserving
degree chart to `ℝ` and a distinguished negative pilot element, modelling `Pic(C^⊩) ≅ ℝ`
in IUT III, Remark 2.4.2(iii)–(vi) and the distinct labeled lines `{}^Θ ℝ`, `{}^q ℝ` in
Remark 3.12.2(ii). -/
structure OrderedLine where
  Carrier : Type
  [addCommGroup : AddCommGroup Carrier]
  [moduleReal : Module ℝ Carrier]
  [linearOrder : LinearOrder Carrier]
  chart : Carrier ≃ₗ[ℝ] ℝ
  chart_le_iff : ∀ x y : Carrier, chart x ≤ chart y ↔ x ≤ y
  pilot : Carrier
  pilot_neg : pilot < 0

attribute [instance] OrderedLine.addCommGroup OrderedLine.moduleReal OrderedLine.linearOrder

namespace OrderedLine

variable (L L₀ L₁ : OrderedLine)

theorem chart_lt_iff (x y : L.Carrier) : L.chart x < L.chart y ↔ x < y := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, L.chart_le_iff, L.chart_le_iff]

/-- The positive degree `-deg(pilot)` of the distinguished negative pilot. -/
noncomputable def pilotDeg : ℝ := -L.chart L.pilot

theorem chart_pilot_neg : L.chart L.pilot < 0 := by
  have h := (L.chart_lt_iff L.pilot 0).mpr L.pilot_neg
  simpa using h

theorem pilotDeg_pos : 0 < L.pilotDeg := by
  unfold pilotDeg
  linarith [L.chart_pilot_neg]

theorem chart_pilot_eq : L.chart L.pilot = -L.pilotDeg := by
  unfold pilotDeg
  ring

/-- Order-orientation rigidity (Remark 2.4.2(vi)): no order-preserving linear isomorphism
between `OrderedLine`s can map a negative pilot to a nonnegative element. -/
theorem not_nonneg_of_orderPreserving_pilot (f : L₀.Carrier ≃ₗ[ℝ] L₁.Carrier)
    (hf : ∀ x y, x ≤ y → f x ≤ f y) : ¬ (0 ≤ f L₀.pilot) := by
  intro h0
  have hle : f L₀.pilot ≤ f 0 := hf L₀.pilot 0 L₀.pilot_neg.le
  rw [map_zero] at hle
  have hzero : f L₀.pilot = 0 := le_antisymm hle h0
  have hp0 : L₀.pilot = 0 := f.injective (hzero.trans (map_zero f).symm)
  exact L₀.pilot_neg.ne hp0

/-- The unique linear (and order-preserving) isomorphism `L₀ → L₁` sending `L₀.pilot ↦ L₁.pilot`:
the value-group Θ-link isomorphism on degree lines. -/
noncomputable def thetaIso (L₀ L₁ : OrderedLine) : L₀.Carrier ≃ₗ[ℝ] L₁.Carrier :=
  let r : ℝ := L₁.pilotDeg / L₀.pilotDeg
  { toFun := fun x => L₁.chart.symm (r * L₀.chart x)
    invFun := fun y => L₀.chart.symm (r⁻¹ * L₁.chart y)
    map_add' := fun x y => by simp [map_add, mul_add]
    map_smul' := fun c x => by
      change L₁.chart.symm (r * L₀.chart (c • x)) = c • L₁.chart.symm (r * L₀.chart x)
      rw [← map_smul, map_smul]
      congr 1
      simp only [smul_eq_mul]
      ring
    left_inv := fun x => by
      have hr : r ≠ 0 := div_ne_zero L₁.pilotDeg_pos.ne' L₀.pilotDeg_pos.ne'
      simp only [LinearEquiv.apply_symm_apply]
      rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul, LinearEquiv.symm_apply_apply]
    right_inv := fun y => by
      have hr : r ≠ 0 := div_ne_zero L₁.pilotDeg_pos.ne' L₀.pilotDeg_pos.ne'
      simp only [LinearEquiv.apply_symm_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul, LinearEquiv.symm_apply_apply] }

/-- The unique linear (and order-preserving) isomorphism `L₀ → L₁` preserving log-volume /
degree charts: the mono-analytic log-shell isomorphism of IUT III, Proposition 3.9(ii). -/
noncomputable def monoIso (L₀ L₁ : OrderedLine) : L₀.Carrier ≃ₗ[ℝ] L₁.Carrier :=
  L₀.chart.trans L₁.chart.symm

theorem chart_thetaIso (x : L₀.Carrier) :
    L₁.chart (thetaIso L₀ L₁ x) = (L₁.pilotDeg / L₀.pilotDeg) * L₀.chart x := by
  simp [thetaIso]

theorem chart_thetaIso_symm (y : L₁.Carrier) :
    L₀.chart ((thetaIso L₀ L₁).symm y) = (L₀.pilotDeg / L₁.pilotDeg) * L₁.chart y := by
  change L₀.chart (L₀.chart.symm ((L₁.pilotDeg / L₀.pilotDeg)⁻¹ * L₁.chart y)) = _
  rw [LinearEquiv.apply_symm_apply, inv_div]

theorem thetaIso_pilot : thetaIso L₀ L₁ L₀.pilot = L₁.pilot := by
  apply L₁.chart.injective
  rw [chart_thetaIso, L₀.chart_pilot_eq, L₁.chart_pilot_eq]
  have h0 : L₀.pilotDeg ≠ 0 := L₀.pilotDeg_pos.ne'
  field_simp

theorem thetaIso_le_iff (x y : L₀.Carrier) :
    thetaIso L₀ L₁ x ≤ thetaIso L₀ L₁ y ↔ x ≤ y := by
  rw [← L₁.chart_le_iff, chart_thetaIso, chart_thetaIso,
    mul_le_mul_iff_right₀ (div_pos L₁.pilotDeg_pos L₀.pilotDeg_pos), L₀.chart_le_iff]

theorem eq_thetaIso_of_pilot (f : L₀.Carrier →ₗ[ℝ] L₁.Carrier)
    (hf : f L₀.pilot = L₁.pilot) (x : L₀.Carrier) :
    f x = thetaIso L₀ L₁ x := by
  have hp0 : L₀.chart L₀.pilot ≠ 0 := L₀.chart_pilot_neg.ne
  have hx : x = (L₀.chart x / L₀.chart L₀.pilot) • L₀.pilot := by
    apply L₀.chart.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hp0]
  conv_lhs => rw [hx, map_smul, hf]
  apply L₁.chart.injective
  rw [map_smul, smul_eq_mul, chart_thetaIso, L₀.chart_pilot_eq, L₁.chart_pilot_eq]
  have h0 : L₀.pilotDeg ≠ 0 := L₀.pilotDeg_pos.ne'
  field_simp

theorem chart_monoIso (x : L₀.Carrier) :
    L₁.chart (monoIso L₀ L₁ x) = L₀.chart x := by
  simp [monoIso]

theorem chart_monoIso_symm (y : L₁.Carrier) :
    L₀.chart ((monoIso L₀ L₁).symm y) = L₁.chart y := by
  simp [monoIso]

theorem monoIso_le_iff (x y : L₀.Carrier) :
    monoIso L₀ L₁ x ≤ monoIso L₀ L₁ y ↔ x ≤ y := by
  rw [← L₁.chart_le_iff, chart_monoIso, chart_monoIso, L₀.chart_le_iff]

theorem eq_monoIso_of_chart (f : L₀.Carrier →ₗ[ℝ] L₁.Carrier)
    (hf : ∀ x, L₁.chart (f x) = L₀.chart x) (x : L₀.Carrier) :
    f x = monoIso L₀ L₁ x := by
  apply L₁.chart.injective
  rw [hf, chart_monoIso]

/-- **Coordinate-free monodromy between two distinct ordered real lines**: the automorphism
`monoIso ∘ thetaIso⁻¹` of `L₁` is exact scalar multiplication by the pilot ratio
`L₀.pilotDeg / L₁.pilotDeg`, regardless of how `L₀` and `L₁` are constructed or labeled. -/
theorem twoLine_holonomy_eq_smul (y : L₁.Carrier) :
    monoIso L₀ L₁ ((thetaIso L₀ L₁).symm y) = (L₀.pilotDeg / L₁.pilotDeg) • y := by
  apply L₁.chart.injective
  rw [chart_monoIso, chart_thetaIso_symm, map_smul, smul_eq_mul]

/-- The Θ-link isomorphism and the volume-preserving mono-analytic isomorphism agree
if and only if the two pilot degrees are equal. -/
theorem monoIso_eq_thetaIso_iff :
    (∀ x, monoIso L₀ L₁ x = thetaIso L₀ L₁ x) ↔ L₀.pilotDeg = L₁.pilotDeg := by
  constructor
  · intro h
    have h1 := congrArg L₁.chart (h L₀.pilot)
    rw [chart_monoIso, thetaIso_pilot, L₀.chart_pilot_eq, L₁.chart_pilot_eq] at h1
    linarith
  · intro h x
    apply L₁.chart.injective
    rw [chart_monoIso, chart_thetaIso, h, div_self L₁.pilotDeg_pos.ne', one_mul]

/-- The 0-column hull ray `{x ∈ L₀ | deg(x) ≤ deg(pilot₀) + V}` for container allowance `V`. -/
def hullRay (L₀ : OrderedLine) (V : ℝ) : Set L₀.Carrier :=
  {x | L₀.chart x ≤ L₀.chart L₀.pilot + V}

/-- **Under the Θ-link isomorphism `thetaIso`**, the 1-column pilot belongs to the transported
hull ray iff `0 ≤ V` — tautological whenever `V ≥ 0` and completely independent of the pilot
degrees `|log q|` and `|log Θ|`. -/
theorem pilot_mem_thetaIso_hullRay_iff (V : ℝ) :
    L₁.pilot ∈ (thetaIso L₀ L₁) '' hullRay L₀ V ↔ 0 ≤ V := by
  constructor
  · rintro ⟨x, hx, hfx⟩
    have hxp : x = L₀.pilot := (thetaIso L₀ L₁).injective (hfx.trans (thetaIso_pilot L₀ L₁).symm)
    subst hxp
    change L₀.chart L₀.pilot ≤ L₀.chart L₀.pilot + V at hx
    linarith
  · intro hV
    refine ⟨L₀.pilot, ?_, thetaIso_pilot L₀ L₁⟩
    change L₀.chart L₀.pilot ≤ L₀.chart L₀.pilot + V
    linarith

/-- **Under the volume-preserving mono-analytic isomorphism `monoIso`**, the 1-column pilot
belongs to the transported hull ray iff `L₀.pilotDeg - L₁.pilotDeg ≤ V` (which is `(s - 1)·a ≤ V`,
i.e. `SSIneq`). -/
theorem pilot_mem_monoIso_hullRay_iff (V : ℝ) :
    L₁.pilot ∈ (monoIso L₀ L₁) '' hullRay L₀ V ↔ L₀.pilotDeg - L₁.pilotDeg ≤ V := by
  constructor
  · rintro ⟨x, hx, hfx⟩
    have hcx : L₀.chart x = L₁.chart L₁.pilot := by
      rw [← hfx, chart_monoIso]
    change L₀.chart x ≤ L₀.chart L₀.pilot + V at hx
    rw [hcx, L₀.chart_pilot_eq, L₁.chart_pilot_eq] at hx
    linarith
  · intro hV
    refine ⟨(monoIso L₀ L₁).symm L₁.pilot, ?_, (monoIso L₀ L₁).apply_symm_apply L₁.pilot⟩
    change L₀.chart ((monoIso L₀ L₁).symm L₁.pilot) ≤ L₀.chart L₀.pilot + V
    rw [chart_monoIso_symm, L₀.chart_pilot_eq, L₁.chart_pilot_eq]
    linarith

end OrderedLine

/-! ### Multiplicative positive-real (`ℝ_{>0}`) version (Remark 2.4.2(iii)–(vi)) -/

/-- **Multiplicative monodromy on `ℝ_{>0}`**: the inverse of the Θ-link power map
`x ↦ x ^ (1/s)` is exact raising to the `s`-th power `y ↦ y ^ s`. -/
theorem mult_holonomy_eq_rpow {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    (y ^ s) ^ (1 / s) = y := by
  rw [← Real.rpow_mul hy.le, mul_one_div_cancel hs.ne', Real.rpow_one]

/-- **Multiplicative Θ-link hull membership**: on `ℝ_{>0}`, pushing the multiplicative hull
`(0, exp(-s·a + V)]` forward by the Θ-link power map `x ↦ x ^ (1/s)` contains `exp(-a)`
if and only if `0 ≤ V`. -/
theorem mult_pilot_mem_thetaPow_iff {s a V : ℝ} (hs : 0 < s) :
    Real.exp (-a) ∈ (fun x : ℝ => x ^ (1 / s)) '' Set.Ioc 0 (Real.exp (-(s * a) + V)) ↔ 0 ≤ V := by
  constructor
  · rintro ⟨x, ⟨hx0, hxle⟩, hpow⟩
    have h1 : x = Real.exp (-(s * a)) := by
      have h := congrArg (fun z : ℝ => z ^ s) hpow
      dsimp only at h
      rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hs.ne', Real.rpow_one,
        ← Real.exp_mul] at h
      have heq : -a * s = -(s * a) := by ring
      rw [heq] at h
      exact h
    rw [h1, Real.exp_le_exp] at hxle
    linarith
  · intro hV
    refine ⟨Real.exp (-(s * a)), ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith)⟩, ?_⟩
    dsimp only
    rw [← Real.exp_mul]
    congr 1
    field_simp [hs.ne']

/-- **Multiplicative volume-preserving hull membership**: on `ℝ_{>0}`, the multiplicative hull
`(0, exp(-s·a + V)]` contains `exp(-a)` if and only if `(s - 1)·a ≤ V`. -/
theorem mult_pilot_mem_mono_iff (s a V : ℝ) :
    Real.exp (-a) ∈ Set.Ioc 0 (Real.exp (-(s * a) + V)) ↔ (s - 1) * a ≤ V := by
  simp only [Set.mem_Ioc, Real.exp_pos, true_and, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- A genuinely distinct tagged copy of `ℝ` indexed by `tag : ℕ` (`TaggedReal 0` for `{}^Θ ℝ`,
`TaggedReal 1` for `{}^q ℝ`). -/
@[ext]
structure TaggedReal (tag : ℕ) where
  val : ℝ

namespace TaggedReal

variable {tag : ℕ}

instance : Zero (TaggedReal tag) := ⟨⟨0⟩⟩
instance : Add (TaggedReal tag) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg (TaggedReal tag) := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub (TaggedReal tag) := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : SMul ℕ (TaggedReal tag) := ⟨fun n a => ⟨(n : ℝ) * a.val⟩⟩
instance : SMul ℤ (TaggedReal tag) := ⟨fun n a => ⟨(n : ℝ) * a.val⟩⟩
instance : SMul ℝ (TaggedReal tag) := ⟨fun r a => ⟨r * a.val⟩⟩

instance : AddCommGroup (TaggedReal tag) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  nsmul := (· • ·)
  nsmul_zero a := by ext; change ((0 : ℕ) : ℝ) * a.val = 0; simp
  nsmul_succ n a := by ext; change ((n + 1 : ℕ) : ℝ) * a.val = (n : ℝ) * a.val + a.val; push_cast; ring
  zsmul := (· • ·)
  zsmul_zero' a := by ext; change ((0 : ℤ) : ℝ) * a.val = 0; simp
  zsmul_succ' n a := by ext; change ((n.succ : ℤ) : ℝ) * a.val = ((n : ℤ) : ℝ) * a.val + a.val; push_cast; ring
  zsmul_neg' n a := by
    ext
    change ((Int.negSucc n : ℤ) : ℝ) * a.val = -(((n.succ : ℤ) : ℝ) * a.val)
    push_cast
    ring

instance : Module ℝ (TaggedReal tag) where
  one_smul a := by ext; exact one_mul _
  mul_smul r s a := by ext; exact mul_assoc _ _ _
  smul_zero r := by ext; exact mul_zero _
  smul_add r a b := by ext; exact mul_add _ _ _
  add_smul r s a := by ext; exact add_mul _ _ _
  zero_smul a := by ext; exact zero_mul _

noncomputable instance : LinearOrder (TaggedReal tag) :=
  LinearOrder.lift' TaggedReal.val (fun _ _ h => TaggedReal.ext h)

/-- The canonical `OrderedLine` structure on `TaggedReal tag` with negative pilot `-d` (`d > 0`). -/
noncomputable def toOrderedLine (tag : ℕ) (d : ℝ) (hd : 0 < d) : OrderedLine where
  Carrier := TaggedReal tag
  chart :=
    { toFun := TaggedReal.val
      invFun := TaggedReal.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  chart_le_iff := fun _ _ => Iff.rfl
  pilot := ⟨-d⟩
  pilot_neg := show -d < (0 : ℝ) by linarith

theorem toOrderedLine_pilotDeg (tag : ℕ) (d : ℝ) (hd : 0 < d) :
    (toOrderedLine tag d hd).pilotDeg = d := by
  change -(-d) = d
  ring

end TaggedReal

/-! ## Part II: Remark 3.9.5 `∧̄`-Quotient, `det_{⊗M}`, and `(sQ1)–(sQ4)` Closed Loop -/

/-- The equivalence relation on `E` collapsing a subset `S ⊆ E` to a single point and
leaving `E \ S` untouched, formalizing Mochizuki's `E ∧̄ S` in IUT III, Remark 3.9.5(v)–(vi). -/
def upperBarSetoid (E : Type*) (S : Set E) : Setoid E where
  r x y := x = y ∨ (x ∈ S ∧ y ∈ S)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)
      trans := fun h1 h2 => by
        rcases h1 with rfl | ⟨hx, _⟩
        · exact h2
        · rcases h2 with rfl | ⟨_, hz⟩
          · exact Or.inr ⟨hx, ‹_›⟩
          · exact Or.inr ⟨hx, hz⟩ }

/-- Mochizuki's `∧̄`-quotient `E ∧̄ S`. -/
abbrev UpperQuot (E : Type*) (S : Set E) : Type _ :=
  Quotient (upperBarSetoid E S)

/-- The canonical projection `E → E ∧̄ S`. -/
def toUpperQuot {E : Type*} (S : Set E) (x : E) : UpperQuot E S :=
  Quotient.mk (upperBarSetoid E S) x

/-- The collapsed image point of a nonempty subset `S ⊆ E` inside `E ∧̄ S`. -/
noncomputable def upperBarPoint {E : Type*} (S : Set E) (hS : S.Nonempty) : UpperQuot E S :=
  toUpperQuot S hS.some

/-- **Exact characterization of collapse in `E ∧̄ S`**: a point `x ∈ E` maps to the
collapsed point `S̄` in `E ∧̄ S` if and only if `x ∈ S`. -/
theorem toUpperQuot_eq_upperBarPoint_iff {E : Type*} {S : Set E} (hS : S.Nonempty) (x : E) :
    toUpperQuot S x = upperBarPoint S hS ↔ x ∈ S := by
  unfold upperBarPoint toUpperQuot
  rw [Quotient.eq]
  change (x = hS.some ∨ (x ∈ S ∧ hS.some ∈ S)) ↔ x ∈ S
  constructor
  · rintro (rfl | ⟨hx, _⟩)
    · exact hS.some_mem
    · exact hx
  · intro hx
    exact Or.inr ⟨hx, hS.some_mem⟩

/-- Outside `S`, the `∧̄`-quotient map `E → E ∧̄ S` is injective. -/
theorem toUpperQuot_injOn_compl {E : Type*} (S : Set E) :
    Set.InjOn (toUpperQuot S) Sᶜ := by
  intro x hx y hy hxy
  unfold toUpperQuot at hxy
  rw [Quotient.eq] at hxy
  rcases hxy with h | ⟨hxS, _⟩
  · exact h
  · exact absurd hxS hx

/-- The `M`-th tensor-power (`det_{⊗M}`) hull ray in `L₀` transported to `L₁` via `monoIso`. -/
def detTransportedHull (L₀ L₁ : OrderedLine) (M : ℕ) (V : ℝ) : Set L₁.Carrier :=
  (OrderedLine.monoIso L₀ L₁) '' {x : L₀.Carrier | L₀.chart x ≤ (M : ℝ) * (L₀.chart L₀.pilot + V)}

theorem detTransportedHull_nonempty (L₀ L₁ : OrderedLine) (M : ℕ) (V : ℝ) :
    (detTransportedHull L₀ L₁ M V).Nonempty := by
  refine ⟨OrderedLine.monoIso L₀ L₁ (L₀.chart.symm ((M : ℝ) * (L₀.chart L₀.pilot + V))),
    L₀.chart.symm ((M : ℝ) * (L₀.chart L₀.pilot + V)), ?_, rfl⟩
  change L₀.chart (L₀.chart.symm _) ≤ _
  rw [LinearEquiv.apply_symm_apply]

/-- `detTransportedHull` is a closed downward ray in `L₁`. -/
theorem detTransportedHull_eq_Iic (L₀ L₁ : OrderedLine) (M : ℕ) (V : ℝ) :
    detTransportedHull L₀ L₁ M V =
      Set.Iic (L₁.chart.symm ((M : ℝ) * (L₀.chart L₀.pilot + V))) := by
  ext y
  simp only [detTransportedHull, Set.mem_image, Set.mem_setOf_eq, Set.mem_Iic,
    ← L₁.chart_le_iff, LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [OrderedLine.chart_monoIso]
    exact hx
  · intro hy
    refine ⟨(OrderedLine.monoIso L₀ L₁).symm y, ?_, (OrderedLine.monoIso L₀ L₁).apply_symm_apply y⟩
    rw [OrderedLine.chart_monoIso_symm]
    exact hy

/-- `detTransportedHull` is downward-closed (`IsLowerSet`), so collapsing it in `UpperQuot`
coincides with collapsing its entire downward order closure. -/
theorem isLowerSet_detTransportedHull (L₀ L₁ : OrderedLine) (M : ℕ) (V : ℝ) :
    IsLowerSet (detTransportedHull L₀ L₁ M V) := by
  rw [detTransportedHull_eq_Iic]
  exact isLowerSet_Iic _

/-- **Sharp equivalence for Remark 3.9.5's 4-stage `(sQ1)–(sQ4)` closed loop**:
combining two distinct ordered lines (`L₀`, `L₁`), `det_{⊗M}` scaling for any `M ≥ 1`,
Mochizuki's `∧̄`-quotient, and any volume-preserving 1-column vertical log-Kummer shift
`vShift` (`(sQ4)`), the vertically shifted `M`-th tensor `q`-pilot collapses to the hull point
in `L₁ ∧̄ H₁(M)` if and only if `L₀.pilotDeg - L₁.pilotDeg ≤ V`. -/
theorem closedLoop_upperBar_iff (L₀ L₁ : OrderedLine) (M : ℕ) (hM : 0 < M) (V : ℝ)
    (vShift : L₁.Carrier ≃ₗ[ℝ] L₁.Carrier)
    (hvShift : ∀ y, L₁.chart (vShift y) = L₁.chart y) :
    toUpperQuot (detTransportedHull L₀ L₁ M V) (vShift (M • L₁.pilot)) =
        upperBarPoint (detTransportedHull L₀ L₁ M V) (detTransportedHull_nonempty L₀ L₁ M V) ↔
      L₀.pilotDeg - L₁.pilotDeg ≤ V := by
  rw [toUpperQuot_eq_upperBarPoint_iff]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · rintro ⟨x, hx, hfx⟩
    change L₀.chart x ≤ (M : ℝ) * (L₀.chart L₀.pilot + V) at hx
    have hcx : L₀.chart x = (M : ℝ) * L₁.chart L₁.pilot := by
      have h1 := congrArg L₁.chart hfx
      rw [OrderedLine.chart_monoIso, hvShift, map_nsmul, nsmul_eq_mul] at h1
      exact h1
    rw [hcx] at hx
    have hle : L₁.chart L₁.pilot ≤ L₀.chart L₀.pilot + V :=
      le_of_mul_le_mul_left hx hMpos
    rw [L₀.chart_pilot_eq, L₁.chart_pilot_eq] at hle
    linarith
  · intro hV
    refine ⟨(OrderedLine.monoIso L₀ L₁).symm (vShift (M • L₁.pilot)), ?_,
      (OrderedLine.monoIso L₀ L₁).apply_symm_apply _⟩
    change L₀.chart ((OrderedLine.monoIso L₀ L₁).symm (vShift (M • L₁.pilot))) ≤
      (M : ℝ) * (L₀.chart L₀.pilot + V)
    rw [OrderedLine.chart_monoIso_symm, hvShift, map_nsmul, nsmul_eq_mul,
      L₀.chart_pilot_eq, L₁.chart_pilot_eq]
    nlinarith

/-- **Extended Theorem 3.11 package** augmenting `Thm311Package` with:
* two distinct ordered real lines (`thetaLine` for `{}^Θ ℝ` and `qLine` for `{}^q ℝ`),
* an arbitrary tensor-power determinant exponent `detPow ≥ 1` (`(sQ3)`), and
* an arbitrary 1-column vertical log-Kummer shift `vertShift : ℤ` (`(sQ4)`). -/
structure ExtendedThm311Package where
  base : Thm311Package
  thetaLine : OrderedLine
  qLine : OrderedLine
  thetaLine_pilotDeg : thetaLine.pilotDeg = base.s * base.a
  qLine_pilotDeg : qLine.pilotDeg = base.a
  detPow : ℕ
  detPow_pos : 0 < detPow
  vertShift : ℤ

namespace ExtendedThm311Package

variable (E : ExtendedThm311Package)

/-- Lift any `Thm311Package` to an `ExtendedThm311Package` whose two lines are the distinct
tagged real types `TaggedReal 0` (`{}^Θ ℝ`) and `TaggedReal 1` (`{}^q ℝ`). -/
noncomputable def ofPackage (P : Thm311Package) (M : ℕ) (hM : 0 < M) (m : ℤ) :
    ExtendedThm311Package where
  base := P
  thetaLine := TaggedReal.toOrderedLine 0 (P.s * P.a) (mul_pos (by linarith [P.one_lt_s]) P.a_pos)
  qLine := TaggedReal.toOrderedLine 1 P.a P.a_pos
  thetaLine_pilotDeg := TaggedReal.toOrderedLine_pilotDeg 0 _ _
  qLine_pilotDeg := TaggedReal.toOrderedLine_pilotDeg 1 _ _
  detPow := M
  detPow_pos := hM
  vertShift := m

/-- Faithfulness: every genuine `InitialThetaData` with a log-theta-lattice and unit-induced
Kummer data yields an `ExtendedThm311Package` for any `M ≥ 1` and `m : ℤ`. -/
noncomputable def ofThetaData (D : InitialThetaData.{0}) {L : LogThetaLattice D}
    (K : LatticeKummer L) (M : ℕ) (hM : 0 < M) (m : ℤ) : ExtendedThm311Package :=
  ofPackage (Iut.WallEquiv.NonDerivable.ofThetaData D K) M hM m

/-- The `(sQ4)` vertically shifted `det_{⊗M}`-scaled `q`-pilot inside `E.qLine`. -/
noncomputable def qPilotAfterVert : E.qLine.Carrier :=
  E.qLine.chart.symm
    ((E.detPow : ℝ) * E.base.vol (E.base.transport (1, 0) (1, E.vertShift) E.base.qRegion))

theorem qPilotAfterVert_eq : E.qPilotAfterVert = E.detPow • E.qLine.pilot := by
  apply E.qLine.chart.injective
  unfold qPilotAfterVert
  rw [LinearEquiv.apply_symm_apply, E.base.vol_transport _ _ E.base.adelic_qRegion,
    E.base.vol_qRegion, map_nsmul, nsmul_eq_mul, E.qLine.chart_pilot_eq, E.qLine_pilotDeg]

/-- Invariance under arbitrary lattice transports `(v → w)` in `(sQ4)`: the `det_{⊗M}`-scaled
`q`-pilot degree is unchanged across every transport in the log-theta-lattice. -/
theorem qPilot_transport_any_eq (v w : ℤ × ℤ) :
    E.qLine.chart.symm ((E.detPow : ℝ) * E.base.vol (E.base.transport v w E.base.qRegion)) =
      E.detPow • E.qLine.pilot := by
  apply E.qLine.chart.injective
  rw [LinearEquiv.apply_symm_apply, E.base.vol_transport _ _ E.base.adelic_qRegion,
    E.base.vol_qRegion, map_nsmul, nsmul_eq_mul, E.qLine.chart_pilot_eq, E.qLine_pilotDeg]

/-- The transported `det_{⊗M}`-scaled `(Ind3)` output hull in `E.qLine`. -/
def transportedHull : Set E.qLine.Carrier :=
  detTransportedHull E.thetaLine E.qLine E.detPow E.base.V

/-- **Region-level faithfulness of `transportedHull`**: `E.transportedHull` equals the exact
set of `det_{⊗M}`-scaled log-volumes of all transported `(Ind3)`-outputs `LGP·S` along any
lattice transport `v → w`. -/
theorem transportedHull_eq_image_lgp (v w : ℤ × ℤ) :
    E.transportedHull =
      { y : E.qLine.Carrier | ∃ S : E.base.Reg,
          E.base.Adelic S ∧ E.base.Sub S E.base.cont ∧
          y = E.qLine.chart.symm
            ((E.detPow : ℝ) * E.base.vol (E.base.transport v w (E.base.lgp S))) } := by
  have hMpos : (0 : ℝ) < E.detPow := by exact_mod_cast E.detPow_pos
  have htheta : E.thetaLine.chart E.thetaLine.pilot = -(E.base.s * E.base.a) := by
    rw [E.thetaLine.chart_pilot_eq, E.thetaLine_pilotDeg]
  ext y
  rw [transportedHull, detTransportedHull_eq_Iic, Set.mem_Iic, ← E.qLine.chart_le_iff,
    LinearEquiv.apply_symm_apply, htheta]
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hy
    let x : ℝ := E.qLine.chart y / (E.detPow : ℝ) + E.base.s * E.base.a
    have hxV : x ≤ E.base.V := by
      have hdiv : E.qLine.chart y / (E.detPow : ℝ) ≤ -(E.base.s * E.base.a) + E.base.V :=
        (div_le_iff₀ hMpos).mpr (by linarith)
      linarith
    obtain ⟨S, hS, hsub, hvol⟩ := E.base.ind3_exists x hxV
    refine ⟨S, hS, hsub, ?_⟩
    apply E.qLine.chart.injective
    rw [LinearEquiv.apply_symm_apply, E.base.vol_transport _ _ (E.base.adelic_lgp S hS),
      E.base.vol_lgp S hS, hvol]
    change E.qLine.chart y = (E.detPow : ℝ) * (-(E.base.s * E.base.a) + x)
    dsimp only [x]
    field_simp [hMpos.ne']
    ring
  · rintro ⟨S, hS, hsub, rfl⟩
    rw [LinearEquiv.apply_symm_apply, E.base.vol_transport _ _ (E.base.adelic_lgp S hS),
      E.base.vol_lgp S hS]
    have hle := E.base.ind3_le S hS hsub
    change (E.detPow : ℝ) * (-(E.base.s * E.base.a) + E.base.vol S) ≤
      (E.detPow : ℝ) * (-(E.base.s * E.base.a) + E.base.V)
    exact mul_le_mul_of_nonneg_left (by linarith) hMpos.le

/-- The transported `det_{⊗M}`-scaled full `(Ind1)+(Ind2)+(Ind3)` hull (`-|log Θ| = R`) in
`E.qLine`. -/
def transportedFullHull : Set E.qLine.Carrier :=
  (OrderedLine.monoIso E.thetaLine E.qLine) ''
    {x : E.thetaLine.Carrier | E.thetaLine.chart x ≤ (E.detPow : ℝ) * E.base.R}

theorem transportedFullHull_eq_Iic :
    E.transportedFullHull = Set.Iic (E.qLine.chart.symm ((E.detPow : ℝ) * E.base.R)) := by
  ext y
  simp only [transportedFullHull, Set.mem_image, Set.mem_setOf_eq, Set.mem_Iic,
    ← E.qLine.chart_le_iff, LinearEquiv.apply_symm_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [OrderedLine.chart_monoIso]
    exact hx
  · intro hy
    refine ⟨(OrderedLine.monoIso E.thetaLine E.qLine).symm y, ?_,
      (OrderedLine.monoIso E.thetaLine E.qLine).apply_symm_apply y⟩
    rw [OrderedLine.chart_monoIso_symm]
    exact hy

theorem isLowerSet_transportedFullHull : IsLowerSet E.transportedFullHull := by
  rw [transportedFullHull_eq_Iic]
  exact isLowerSet_Iic _

/-- **Region-level faithfulness of `transportedFullHull`**: `E.transportedFullHull` equals the
exact set of `det_{⊗M}`-scaled log-volumes of all transported adelic regions in `E.base.InHull`. -/
theorem transportedFullHull_eq_image_inHull (v w : ℤ × ℤ) :
    E.transportedFullHull =
      { y : E.qLine.Carrier | ∃ U : E.base.Reg,
          E.base.Adelic U ∧ E.base.InHull U ∧
          y = E.qLine.chart.symm ((E.detPow : ℝ) * E.base.vol (E.base.transport v w U)) } := by
  have hMpos : (0 : ℝ) < E.detPow := by exact_mod_cast E.detPow_pos
  ext y
  rw [transportedFullHull_eq_Iic, Set.mem_Iic, ← E.qLine.chart_le_iff,
    LinearEquiv.apply_symm_apply]
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hy
    have hdiv : E.qLine.chart y / (E.detPow : ℝ) ≤ E.base.R :=
      (div_le_iff₀ hMpos).mpr (by linarith)
    obtain ⟨U, hU, hIn, hvol⟩ := E.base.hull_exists _ hdiv
    refine ⟨U, hU, hIn, ?_⟩
    apply E.qLine.chart.injective
    rw [LinearEquiv.apply_symm_apply, E.base.vol_transport _ _ hU, hvol]
    field_simp [hMpos.ne']
  · rintro ⟨U, hU, hIn, rfl⟩
    rw [LinearEquiv.apply_symm_apply, E.base.vol_transport _ _ hU]
    exact mul_le_mul_of_nonneg_left (E.base.hull_le U hU hIn) hMpos.le

theorem transportedFullHull_nonempty : E.transportedFullHull.Nonempty := by
  rw [transportedFullHull_eq_Iic]
  exact ⟨E.qLine.chart.symm ((E.detPow : ℝ) * E.base.R), le_rfl⟩

/-- The 4-stage `(sQ1)–(sQ4)` closed loop closes in the `∧̄`-quotient modulo the `(Ind3)`
output hull (`LGP·hull(VC(I))`). -/
def ClosedLoopCloses : Prop :=
  toUpperQuot E.transportedHull E.qPilotAfterVert =
    upperBarPoint E.transportedHull
      (detTransportedHull_nonempty E.thetaLine E.qLine E.detPow E.base.V)

/-- The 4-stage `(sQ1)–(sQ4)` closed loop closes in the `∧̄`-quotient modulo the full
`InHull` upper bound `R = -|log Θ|` (including any `(Ind2)` gap). -/
def ClosedLoopClosesWithGap : Prop :=
  toUpperQuot E.transportedFullHull E.qPilotAfterVert =
    upperBarPoint E.transportedFullHull E.transportedFullHull_nonempty

/-- In any `ExtendedThm311Package`, the 4-stage `∧̄`-quotient closed loop closes iff
the base package satisfies `SS` (`(s - 1)·a ≤ V`). -/
theorem closedLoop_iff_ss : E.ClosedLoopCloses ↔ E.base.SS := by
  unfold ClosedLoopCloses transportedHull
  rw [E.qPilotAfterVert_eq]
  have h := closedLoop_upperBar_iff E.thetaLine E.qLine E.detPow E.detPow_pos E.base.V
    (LinearEquiv.refl ℝ E.qLine.Carrier) (fun _ => rfl)
  simpa only [LinearEquiv.refl_apply, E.thetaLine_pilotDeg, E.qLine_pilotDeg,
    Thm311Package.SS, sub_mul, one_mul] using h

/-- Invariance under any Remark 3.9.5(ii)–(iii) hull-closure operator `φ` fixing closed
downward rays `(P1)`: applying `φ` to `E.transportedHull` leaves the closed-loop equivalence
unchanged. -/
theorem closedLoop_hullClosure_invariant (φ : Set E.qLine.Carrier → Set E.qLine.Carrier)
    (hP1 : ∀ c : E.qLine.Carrier, φ (Set.Iic c) = Set.Iic c) :
    have hne : (φ E.transportedHull).Nonempty := by
      rw [transportedHull, detTransportedHull_eq_Iic, hP1]
      exact ⟨_, le_rfl⟩
    (toUpperQuot (φ E.transportedHull) E.qPilotAfterVert =
        upperBarPoint (φ E.transportedHull) hne) ↔ E.base.SS := by
  intro hne
  rw [toUpperQuot_eq_upperBarPoint_iff hne]
  have hfix : φ E.transportedHull = E.transportedHull := by
    rw [transportedHull, detTransportedHull_eq_Iic, hP1]
  rw [hfix]
  change E.qPilotAfterVert ∈ detTransportedHull E.thetaLine E.qLine E.detPow E.base.V ↔ E.base.SS
  rw [← toUpperQuot_eq_upperBarPoint_iff
    (detTransportedHull_nonempty E.thetaLine E.qLine E.detPow E.base.V)]
  exact E.closedLoop_iff_ss

/-- In any `ExtendedThm311Package`, the 4-stage `∧̄`-quotient closed loop closes iff
Step (xi) holds in the base `Thm311Package`. -/
theorem closedLoop_iff_xi : E.ClosedLoopCloses ↔ E.base.Xi :=
  E.closedLoop_iff_ss.trans E.base.xi_iff.symm

/-- With the full `InHull` bound `R = -|log Θ|` (including `(Ind2)` gap), the 4-stage
`∧̄`-quotient closed loop closes iff `-a ≤ R`. -/
theorem closedLoopWithGap_iff : E.ClosedLoopClosesWithGap ↔ -E.base.a ≤ E.base.R := by
  unfold ClosedLoopClosesWithGap transportedFullHull
  rw [toUpperQuot_eq_upperBarPoint_iff, E.qPilotAfterVert_eq]
  have hMpos : (0 : ℝ) < E.detPow := by exact_mod_cast E.detPow_pos
  constructor
  · rintro ⟨x, hx, hfx⟩
    change E.thetaLine.chart x ≤ (E.detPow : ℝ) * E.base.R at hx
    have hcx : E.thetaLine.chart x = (E.detPow : ℝ) * (-E.base.a) := by
      have h1 := congrArg E.qLine.chart hfx
      rw [OrderedLine.chart_monoIso, map_nsmul, nsmul_eq_mul,
        E.qLine.chart_pilot_eq, E.qLine_pilotDeg] at h1
      exact h1
    rw [hcx] at hx
    exact le_of_mul_le_mul_left hx hMpos
  · intro hR
    refine ⟨(OrderedLine.monoIso E.thetaLine E.qLine).symm (E.detPow • E.qLine.pilot), ?_,
      (OrderedLine.monoIso E.thetaLine E.qLine).apply_symm_apply _⟩
    change E.thetaLine.chart ((OrderedLine.monoIso E.thetaLine E.qLine).symm _) ≤
      (E.detPow : ℝ) * E.base.R
    rw [OrderedLine.chart_monoIso_symm, map_nsmul, nsmul_eq_mul,
      E.qLine.chart_pilot_eq, E.qLine_pilotDeg]
    exact mul_le_mul_of_nonneg_left hR hMpos.le

theorem closedLoop_ofThetaData_iff (D : InitialThetaData.{0}) {L : LogThetaLattice D}
    (K : LatticeKummer L) (M : ℕ) (hM : 0 < M) (m : ℤ) :
    (ofThetaData D K M hM m).ClosedLoopCloses ↔ SSIneq D :=
  (ofThetaData D K M hM m).closedLoop_iff_ss

theorem closedLoopWithGap_ofThetaData_iff (D : InitialThetaData.{0}) {L : LogThetaLattice D}
    (K : LatticeKummer L) (M : ℕ) (hM : 0 < M) (m : ℤ) :
    (ofThetaData D K M hM m).ClosedLoopClosesWithGap ↔
      Corollary312Variant (concreteVariantData D) :=
  (ofThetaData D K M hM m).closedLoopWithGap_iff

/-- **Non-derivability survives the 2019–2020 Remark 3.9.5 additions**: for every tensor power
`M ≥ 1` and every 1-column vertical shift `m : ℤ`, there exists an `ExtendedThm311Package`
with genuinely distinct `{}^Θ ℝ` and `{}^q ℝ` lines and `0 < V`, in which both the `(Ind3)`
and full-hull `∧̄`-quotient closed loops fail. -/
theorem exists_extended_closedLoop_fails (M : ℕ) (hM : 0 < M) (m : ℤ) :
    ∃ E : ExtendedThm311Package,
      E.detPow = M ∧ E.vertShift = m ∧ 0 < E.base.V ∧
        ¬ E.ClosedLoopCloses ∧ ¬ E.ClosedLoopClosesWithGap := by
  have hs : sFactor ((7 - 1) / 2) = 14 / 3 := by
    rw [sFactor_eq (by norm_num)]
    norm_num
  have hVR : (1 : ℝ) - sFactor ((7 - 1) / 2) * (14 / (2 * ((7 : ℕ) : ℝ))) ≤ -(11 / 3) := by
    rw [hs]
    norm_num
  let P : Thm311Package :=
    family 7 (by norm_num) (by norm_num) 14 (by norm_num) 1 (-(11 / 3)) hVR
  let E : ExtendedThm311Package := ofPackage P M hM m
  refine ⟨E, rfl, rfl, by norm_num [E, ofPackage, P, family], ?_, ?_⟩
  · rw [E.closedLoop_iff_ss]
    change ¬ (sFactor ((7 - 1) / 2) - 1) * (14 / (2 * ((7 : ℕ) : ℝ))) ≤ 1
    rw [hs]
    norm_num
  · rw [E.closedLoopWithGap_iff]
    change ¬ -(14 / (2 * ((7 : ℕ) : ℝ))) ≤ -(11 / 3)
    norm_num

end ExtendedThm311Package

/-! ## Part III: Audit of Remark 3.12.2(ii)'s Toy Model `(a^toy)`–`(f^toy)` -/

/-- **Consistency without membership in Remark 3.12.2(ii)'s toy model**:
for arbitrary `h > 0`, `s > 1`, and `ε : ℝ`, simultaneously assigning `* ↦ -h ∈ ℝ` and
`* ↦ (-∞, -s·h + ε] ⊆ ℝ` on the same abstract symbol `* : Unit` in the same copy of `ℝ`
is consistent, with membership equivalent to `(s - 1)·h ≤ ε`; in particular, for `h = 10`,
`s = 2`, `ε = 1`, both assignments coexist while `-h ∉ (-∞, -s·h + ε]`. -/
theorem toy_simultaneous_assignments_consistent :
    (∀ (h s ε : ℝ), 0 < h → 1 < s →
      ∃ (qPt : Unit → ℝ) (hullSet : Unit → Set ℝ),
        qPt () = -h ∧ hullSet () = Set.Iic (-(s * h) + ε) ∧
          (qPt () ∈ hullSet () ↔ (s - 1) * h ≤ ε)) ∧
    (∃ (h s ε : ℝ) (qPt : Unit → ℝ) (hullSet : Unit → Set ℝ),
      0 < h ∧ 1 < s ∧ 0 < ε ∧
        qPt () = -h ∧ hullSet () = Set.Iic (-(s * h) + ε) ∧ qPt () ∉ hullSet ()) := by
  constructor
  · intro h s ε _ _
    refine ⟨fun _ => -h, fun _ => Set.Iic (-(s * h) + ε), rfl, rfl, ?_⟩
    simp only [Set.mem_Iic]
    constructor <;> intro hle <;> linarith
  · refine ⟨10, 2, 1, fun _ => -10, fun _ => Set.Iic (-(2 * 10) + 1),
      by norm_num, by norm_num, by norm_num, rfl, rfl, ?_⟩
    simp only [Set.mem_Iic]
    norm_num

/-- **The `thetaIso` vs. `monoIso` dichotomy in Remark 3.12.2(ii)'s toy model**:
on two distinct ordered lines with pilot degrees `s·h` and `h` (`h > 0`, `s > 1`),
identifying via the Θ-link (`thetaIso`) yields `0 ≤ ε`, whereas identifying via the
log-volume-preserving isomorphism (`monoIso`) yields `(s - 1)·h ≤ ε`. -/
theorem toy_two_identifications_dichotomy (h s ε : ℝ) (hh : 0 < h) (hs : 1 < s) :
    let L₀ := TaggedReal.toOrderedLine 0 (s * h) (mul_pos (by linarith) hh)
    let L₁ := TaggedReal.toOrderedLine 1 h hh
    (L₁.pilot ∈ (OrderedLine.thetaIso L₀ L₁) '' OrderedLine.hullRay L₀ ε ↔ 0 ≤ ε) ∧
    (L₁.pilot ∈ (OrderedLine.monoIso L₀ L₁) '' OrderedLine.hullRay L₀ ε ↔ (s - 1) * h ≤ ε) := by
  dsimp only
  constructor
  · exact OrderedLine.pilot_mem_thetaIso_hullRay_iff _ _ ε
  · rw [OrderedLine.pilot_mem_monoIso_hullRay_iff,
      TaggedReal.toOrderedLine_pilotDeg, TaggedReal.toOrderedLine_pilotDeg]
    constructor <;> intro hle <;> linarith

/-- **Mochizuki's exact printed `s = 2` toy model** (IUT III, Remark 3.12.2(ii), `(a^toy)`–`(f^toy)`,
pp. 190–191): `* ↦ -h` vs. `* ↦ (-∞, -2h + ε]`. Under `thetaIso`, membership holds iff `0 ≤ ε`;
under `monoIso`, membership holds iff `h ≤ ε`. -/
theorem toy_mochizuki_exact_case (h ε : ℝ) (hh : 0 < h) :
    let L₀ := TaggedReal.toOrderedLine 0 (2 * h) (by linarith)
    let L₁ := TaggedReal.toOrderedLine 1 h hh
    (L₁.pilot ∈ (OrderedLine.thetaIso L₀ L₁) '' OrderedLine.hullRay L₀ ε ↔ 0 ≤ ε) ∧
    (L₁.pilot ∈ (OrderedLine.monoIso L₀ L₁) '' OrderedLine.hullRay L₀ ε ↔ h ≤ ε) := by
  have h2 := toy_two_identifications_dichotomy h 2 ε hh (by norm_num)
  exact ⟨h2.1, h2.2.trans ⟨fun hle => by linarith, fun hle => by linarith⟩⟩

/-! ## Part IV: Audit of Remark 3.12.1(ii)'s Generalized `λ`-Θ-Link -/

/-- **Exact `C_Θ` formulation of Corollary 3.12** (IUT III, p. 174):
`∀ C_Θ, -|log Θ| ≤ C_Θ · |log q| → -1 ≤ C_Θ` is equivalent to `Corollary312Variant`. -/
theorem cTheta_ge_neg_one_iff_variant (D : InitialThetaData.{0}) :
    (∀ CΘ : ℝ, (concreteVariantData D).rhsData.rhs ≤ CΘ * D.qPilot.absLogQ → -1 ≤ CΘ) ↔
      Corollary312Variant (concreteVariantData D) := by
  rw [variant_iff_le_rhs]
  have ha : 0 < D.qPilot.absLogQ := absLogQ_pos D
  constructor
  · intro h
    have h1 := h ((concreteVariantData D).rhsData.rhs / D.qPilot.absLogQ) (by
      rw [div_mul_cancel₀ _ ha.ne'])
    have h2 := mul_le_mul_of_nonneg_right h1 ha.le
    rw [div_mul_cancel₀ _ ha.ne'] at h2
    linarith
  · intro h CΘ hC
    have hle : -1 * D.qPilot.absLogQ ≤ CΘ * D.qPilot.absLogQ := by linarith
    exact le_of_mul_le_mul_right hle ha

/-- **Remark 3.12.1(ii) forces `0 ≤ -|log Θ|`**: if the Corollary 3.12 inequality
`-λ·|log q| ≤ -|log Θ|` held for every `λ ∈ ℚ_{>0}` with the same right-hand side
`-|log Θ|`, then letting `λ → 0⁺` forces `0 ≤ -|log Θ|`. -/
theorem rhs_nonneg_of_generalized_cor312 (D : InitialThetaData.{0})
    (h : ∀ lam : ℚ, 0 < lam →
      -(lam : ℝ) * D.qPilot.absLogQ ≤ (concreteVariantData D).rhsData.rhs) :
    0 ≤ (concreteVariantData D).rhsData.rhs := by
  by_contra hnot
  have hneg : (concreteVariantData D).rhsData.rhs < 0 := lt_of_not_ge hnot
  set R : ℝ := (concreteVariantData D).rhsData.rhs
  have ha : 0 < D.qPilot.absLogQ := absLogQ_pos D
  have hpos : 0 < -R / D.qPilot.absLogQ := div_pos (neg_pos.mpr hneg) ha
  obtain ⟨lam, hlam_pos, hlam_lt⟩ := exists_rat_btwn hpos
  have hlam_q : (0 : ℚ) < lam := by exact_mod_cast hlam_pos
  have hbound := h lam hlam_q
  have hmul : (lam : ℝ) * D.qPilot.absLogQ < -R := by
    exact (lt_div_iff₀ ha).mp hlam_lt
  linarith

/-- **Exact `C_Θ` formulation of Remark 3.12.1(ii)** (IUT III, p. 186):
claiming `C_Θ ≥ -λ` for every `λ ∈ ℚ_{>0}` (for any `C_Θ` with `-|log Θ| ≤ C_Θ·|log q|`)
is logically equivalent to `0 ≤ -|log Θ|`. -/
theorem cTheta_ge_neg_lam_forall_iff_rhs_nonneg (D : InitialThetaData.{0}) :
    (∀ lam : ℚ, 0 < lam →
      ∀ CΘ : ℝ, (concreteVariantData D).rhsData.rhs ≤ CΘ * D.qPilot.absLogQ → -(lam : ℝ) ≤ CΘ) ↔
      0 ≤ (concreteVariantData D).rhsData.rhs := by
  have ha : 0 < D.qPilot.absLogQ := absLogQ_pos D
  constructor
  · intro h
    apply rhs_nonneg_of_generalized_cor312 D
    intro lam hlam
    have h1 := h lam hlam ((concreteVariantData D).rhsData.rhs / D.qPilot.absLogQ) (by
      rw [div_mul_cancel₀ _ ha.ne'])
    have h2 := mul_le_mul_of_nonneg_right h1 ha.le
    rw [div_mul_cancel₀ _ ha.ne'] at h2
    exact h2
  · intro h0 lam hlam CΘ hC
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast hlam
    have hle : -(lam : ℝ) * D.qPilot.absLogQ ≤ CΘ * D.qPilot.absLogQ := by nlinarith
    exact le_of_mul_le_mul_right hle ha

/-- **Conditional incompatibility with `-|log Θ| < 0`**: on any genuine datum `D` where
`-|log Θ| < 0` (the non-trivial case of the opening WLOG split in IUT III, Corollary 3.12,
p. 174), the universal-`λ` bound `-λ·|log q| ≤ -|log Θ|` (with the same `λ`-independent
right-hand side `-|log Θ|`) cannot hold. -/
theorem not_generalized_cor312_of_rhs_neg (D : InitialThetaData.{0})
    (hneg : (concreteVariantData D).rhsData.rhs < 0) :
    ¬ ∀ lam : ℚ, 0 < lam →
      -(lam : ℝ) * D.qPilot.absLogQ ≤ (concreteVariantData D).rhsData.rhs :=
  fun h => not_le.mpr hneg (rhs_nonneg_of_generalized_cor312 D h)

/-- Exact finite arithmetic form of `0 ≤ -|log Θ|`: compared with `variant_iff_primeShellMass_add_gap`
(which has coefficient `ℓ + 1 - 12/ℓ` on `logQ / 24`), Remark 3.12.1(ii) drops the `-12/ℓ` term
and requires `((ℓ + 1)·log q)/24 ≤ V + gap(D)`. -/
theorem rhs_nonneg_iff_primeShellMass_add_gap (D : InitialThetaData.{0}) :
    0 ≤ (concreteVariantData D).rhsData.rhs ↔
      ((D.ℓ : ℝ) + 1) * D.qPilot.logQ / 24 ≤
        ((D.ℓ : ℝ) + 5) / 4 *
          (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
        ((D.ℓ : ℝ) + 1) / 8 * Real.log 2 + gap D := by
  have hℓ : 2 * (nC D : ℝ) + 1 = D.ℓ := by
    exact_mod_cast (Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D))
  have h0 : (D.ℓ : ℝ) ≠ 0 := by exact_mod_cast D.prime.ℓ_prime.ne_zero
  have hs_val : sFactor (nC D) = D.ℓ * ((D.ℓ : ℝ) + 1) / 12 := by
    rw [sFactor_eq (nC_pos D), ← hℓ]
    ring
  have hs : sFactor (nC D) * D.qPilot.absLogQ = ((D.ℓ : ℝ) + 1) * D.qPilot.logQ / 24 := by
    rw [hs_val, QPilotData.absLogQ]
    field_simp
    ring
  have hgap := gap_eq_rhs_add D
  rw [hullVolume_eq_primeShellMass D, hs] at hgap
  constructor <;> intro h <;> linarith only [h, hgap]

/-! ## Part V: Unconditional Container Positivity & Universal IUT III / IV Trade-off -/

/-- Every finite prime shell mass is nonnegative, because every local log-shell contains `1`. -/
theorem primeShellMass_nonneg (D : InitialThetaData.{0}) (p : Nat.Primes) :
    0 ≤ primeShellMass D p := by
  unfold primeShellMass
  refine Finset.sum_nonneg fun v _ => ?_
  have hw : 0 ≤ LocalTheory.weight D.Fmod (.finite p) v :=
    (LocalTheory.weight_pos D.Fmod (.finite p) v).le
  have hr : 0 ≤ LocalConstruct.logShellRadius (LocalTheory.sectPlace D.placeSect v) p :=
    logShellRadius_nonneg (LocalTheory.residueChar_sectPlace D.placeSect v)
  have hp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast p.2.one_le)
  exact mul_nonneg hw (mul_nonneg hr hp)

/-- **Unconditional strict positivity of IUT's container volume**:
`0 < log-vol(hull(VC(I)))` holds for every genuine `D : InitialThetaData.{0}`. -/
theorem hullVolume_pos (D : InitialThetaData.{0}) :
    0 < logVol D (hullOf D (vcI D)) := by
  rw [hullVolume_eq_primeShellMass D]
  have hℓ : (0 : ℝ) < D.ℓ := by exact_mod_cast D.prime.ℓ_prime.pos
  have hpi : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : 0 ≤ ∑ p ∈ shellPrimes D, primeShellMass D p :=
    Finset.sum_nonneg fun p _ => primeShellMass_nonneg D p
  have hterm1 : 0 < ((D.ℓ : ℝ) + 5) / 4 *
      (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) :=
    mul_pos (by linarith) (by linarith)
  have hterm2 : 0 < ((D.ℓ : ℝ) + 1) / 8 * Real.log 2 :=
    mul_pos (by linarith) h2
  linarith

/-- Unconditional strict positivity of `log-vol(hull(VC(I))) + gap(D)` for every genuine `D`. -/
theorem hullVolume_add_gap_pos (D : InitialThetaData.{0}) :
    0 < logVol D (hullOf D (vcI D)) + gap D :=
  lt_of_lt_of_le (hullVolume_pos D) (le_add_of_nonneg_right (gap_nonneg D))

/-- **Dropping both `(T2)`/`VolCompat` and `ThetaShift` does not bypass the obstruction**:
for any genuine `D`, if *any* adelic region `U` (produced by *any* η-algorithm and *any*
transport/distortion) simultaneously lies in `InHullOfImage D` and achieves log-volume at least
`-|log q|`, then `Corollary312Variant` holds. -/
theorem variant_of_any_inHull_achieving_qPilot (D : InitialThetaData.{0})
    (U : Region D) (hU : IsAdelic D U) (hIn : InHullOfImage D U)
    (hq : -D.qPilot.absLogQ ≤ logVol D U) :
    Corollary312Variant (concreteVariantData D) :=
  (variant_iff_le_rhs D).mpr (hq.trans (logVol_le_rhs D hU hIn))

/-- Uniformly achieving any adelic region in `InHullOfImage D` of volume `≥ -|log q|` across
all genuine `D` implies the classical `abc` conjecture (`ABC`). -/
theorem abc_of_any_inHull_achieving_qPilot
    (h : ∀ D : InitialThetaData.{0}, ∃ U : Region D,
      IsAdelic D U ∧ InHullOfImage D U ∧ -D.qPilot.absLogQ ≤ logVol D U) :
    ABC :=
  abc_of_variant fun D => by
    obtain ⟨U, hU, hIn, hq⟩ := h D
    exact variant_of_any_inHull_achieving_qPilot D U hU hIn hq

/-- **No volume distortion can rescue Step (xi) inside `InHullOfImage D`**:
if `Corollary312Variant` fails for `D`, then any adelic region `U` whose log-volume reaches
`-|log q|` lies strictly outside `InHullOfImage D`. -/
theorem not_inHull_of_achieving_qPilot_of_not_variant (D : InitialThetaData.{0})
    (hnot : ¬ Corollary312Variant (concreteVariantData D))
    (U : Region D) (hU : IsAdelic D U) (hq : -D.qPilot.absLogQ ≤ logVol D U) :
    ¬ InHullOfImage D U :=
  fun hIn => hnot (variant_of_any_inHull_achieving_qPilot D U hU hIn hq)

/-- **Slope constraint between Step (xi) and IUT IV**:
given any effective output log-volume `effVol` satisfying both the lower bound
`-|log q| ≤ effVol` and an upper bound of slope `κ` (`effVol ≤ -κ·|log q| + V + gap(D)`),
one obtains `(κ - 1)·|log q| ≤ V + gap(D)`. This constrains what any valid construction
must deliver simultaneously (it does not by itself exclude an arithmetic construction
achieving both bounds with `κ > 1`). -/
theorem iut_slope_tradeoff (D : InitialThetaData.{0}) (effVol κ : ℝ)
    (hLower : -D.qPilot.absLogQ ≤ effVol)
    (hUpper : effVol ≤ -(κ * D.qPilot.absLogQ) + logVol D (hullOf D (vcI D)) + gap D) :
    (κ - 1) * D.qPilot.absLogQ ≤ logVol D (hullOf D (vcI D)) + gap D := by
  linarith

/-- **Triviality whenever the effective slope drops to `κ ≤ 1`**:
for every genuine `D : InitialThetaData.{0}` and every `κ ≤ 1`, the bound
`(κ - 1)·|log q| < log-vol(hull(VC(I))) + gap(D)` holds unconditionally (with strict
inequality), yielding zero upper bound on `|log q|` from the displayed inequality. -/
theorem trivial_bound_of_slope_le_one (D : InitialThetaData.{0}) {κ : ℝ} (hκ : κ ≤ 1) :
    (κ - 1) * D.qPilot.absLogQ < logVol D (hullOf D (vcI D)) + gap D := by
  have h1 : (κ - 1) * D.qPilot.absLogQ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hκ) (absLogQ_pos D).le
  exact lt_of_le_of_lt h1 (hullVolume_add_gap_pos D)

/-! ## Part VI: Unified Master Capstone Theorem -/

/-- **Master Summary of Parts I–V**:
combines in one machine-checked theorem:
1. Faithfulness of `ExtendedThm311Package` (with distinct lines `{}^Θ ℝ`/`{}^q ℝ`, `det_{⊗M}`,
   `UpperQuot`, and `(sQ4)` vertical shifts) to `SSIneq D` and `Corollary312Variant` on genuine
   initial Θ-data;
2. Non-derivability of both numerical closed loops for every tensor power `M ≥ 1` and `m : ℤ`;
3. Failure of deriving membership from simultaneous assignments alone in Remark 3.12.2(ii)'s
   toy model;
4. Conditional incompatibility between Remark 3.12.1(ii)'s universal-`λ` claim (with fixed
   right-hand side `R`) and any datum with `R < 0`;
5. Unconditional strict positivity of `log-vol(hull(VC(I)))` and triviality of any slope `κ ≤ 1`;
6. Exact logical equivalence of the asymptotic Step (xi) bounds (`SublinearPilotDeficit`
   and `SublinearHullRecovery`) with bounded-degree `StatementII`, together with the
   conditional implication `Cor312VariantHolds → ABC`. -/
theorem iut_stepXI_audit_master :
    (∀ (D : InitialThetaData.{0}) (L : LogThetaLattice D) (K : LatticeKummer L)
        (M : ℕ) (hM : 0 < M) (m : ℤ),
      ((ExtendedThm311Package.ofThetaData D K M hM m).ClosedLoopCloses ↔ SSIneq D) ∧
      ((ExtendedThm311Package.ofThetaData D K M hM m).ClosedLoopClosesWithGap ↔
        Corollary312Variant (concreteVariantData D))) ∧
    (∀ (M : ℕ), 0 < M → ∀ m : ℤ, ∃ E : ExtendedThm311Package,
      E.detPow = M ∧ E.vertShift = m ∧ 0 < E.base.V ∧
        ¬ E.ClosedLoopCloses ∧ ¬ E.ClosedLoopClosesWithGap) ∧
    (∃ (h s ε : ℝ) (qPt : Unit → ℝ) (hullSet : Unit → Set ℝ),
      0 < h ∧ 1 < s ∧ 0 < ε ∧
        qPt () = -h ∧ hullSet () = Set.Iic (-(s * h) + ε) ∧ qPt () ∉ hullSet ()) ∧
    (∀ D : InitialThetaData.{0}, (concreteVariantData D).rhsData.rhs < 0 →
      ¬ ∀ lam : ℚ, 0 < lam →
        -(lam : ℝ) * D.qPilot.absLogQ ≤ (concreteVariantData D).rhsData.rhs) ∧
    (∀ D : InitialThetaData.{0}, 0 < logVol D (hullOf D (vcI D)) ∧
      ∀ κ : ℝ, κ ≤ 1 →
        (κ - 1) * D.qPilot.absLogQ < logVol D (hullOf D (vcI D)) + gap D) ∧
    ((SublinearPilotDeficit ↔ Iut.Tripod.tripodTheory.StatementII) ∧
     (SublinearHullRecovery ↔ Iut.Tripod.tripodTheory.StatementII) ∧
     (Iut.Cor312VariantHolds → ABC)) :=
  ⟨fun D _ K M hM m =>
      ⟨ExtendedThm311Package.closedLoop_ofThetaData_iff D K M hM m,
       ExtendedThm311Package.closedLoopWithGap_ofThetaData_iff D K M hM m⟩,
   fun M hM m => ExtendedThm311Package.exists_extended_closedLoop_fails M hM m,
   toy_simultaneous_assignments_consistent.2,
   fun D hneg => not_generalized_cor312_of_rhs_neg D hneg,
   fun D => ⟨hullVolume_pos D, fun _ hκ => trivial_bound_of_slope_le_one D hκ⟩,
   ⟨sublinearPilotDeficit_iff_statementII,
    sublinearHullRecovery_iff_statementII,
    abc_of_variant⟩⟩

/-! ## Part VII: Pre-Log-Volume `(cQ3)` Local-Global `∧̄`-Witnesses & `CanonicalFamily` Separation -/

/-- **Abstract `(cQ3)` local-global `∧̄`-collection witness** (IUT III, Remark 3.9.5(ix),
`(∧̄_1^c)` and `(∧̄_1^{lc-gl})`–`(∧̄_3^{lc-gl})`, pp. 141–142):
models local objects equipped with `[FrdI]` Def. 1.2(i) linear morphisms into local hull
objects (not assuming the extra base-isomorphism condition of a pre-step in Def. 1.2(iii)),
arbitrary degree-preserving local Galois/unit group actions, and a global object whose
degree matches the weighted sum of local degrees via localization compatibility. -/
structure LocalGlobalWitness where
  Place : Type
  [fintypePlace : Fintype Place]
  weight : Place → ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  LocalObj : Place → Type
  /-- Existence of a linear morphism `[FrdI]` Def. 1.2(i) in the local Frobenioid at `v`. -/
  HasLinHom : ∀ v, LocalObj v → LocalObj v → Prop
  locDeg : ∀ v, LocalObj v → ℝ
  /-- Degree monotonicity on linear morphisms. -/
  locDeg_le_of_linHom : ∀ v {x y}, HasLinHom v x y → locDeg v x ≤ locDeg v y
  /-- Local Galois/unit symmetry groups acting by degree-0 automorphisms. -/
  SymGrp : Place → Type
  symAct : ∀ v, SymGrp v → LocalObj v → LocalObj v
  locDeg_symAct : ∀ v g x, locDeg v (symAct v g x) = locDeg v x
  /-- The local input objects, local hull objects (`det_{⊗M}(φ(P_B))_v`), and structure
  linear morphisms `(∧̄_1^c)`. -/
  inputObj : ∀ v, LocalObj v
  hullObj : ∀ v, LocalObj v
  structHom : ∀ v, HasLinHom v (inputObj v) (hullObj v)
  /-- Global normalized degree and localization compatibility `(∧̄_3^{lc-gl})`. -/
  globDeg : ℝ
  loc_compat : globDeg = ∑ v, weight v * locDeg v (inputObj v)

attribute [instance] LocalGlobalWitness.fintypePlace

namespace LocalGlobalWitness

variable (W : LocalGlobalWitness)

/-- The weighted global degree of the hull objects in a local-global `∧̄`-collection. -/
noncomputable def hullGlobDeg : ℝ := ∑ v, W.weight v * W.locDeg v (W.hullObj v)

/-- **Degree bound from a `(cQ3)` local-global witness**: structure linear morphisms into
local hull objects force `globDeg ≤ hullGlobDeg`. -/
theorem globDeg_le_hullGlobDeg : W.globDeg ≤ W.hullGlobDeg := by
  rw [W.loc_compat, hullGlobDeg]
  refine Finset.sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_left (W.locDeg_le_of_linHom v (W.structHom v)) (W.weight_nonneg v)

/-- Applying arbitrary local Galois/unit automorphisms leaves the hull degree unchanged. -/
theorem hullGlobDeg_symAct (g : ∀ v, W.SymGrp v) :
    (∑ v, W.weight v * W.locDeg v (W.symAct v (g v) (W.hullObj v))) = W.hullGlobDeg := by
  unfold hullGlobDeg
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [W.locDeg_symAct]

end LocalGlobalWitness

/-- **Lemma (i-A) — Full designated hull target (`-a ≤ R`)**:
any `(cQ3)` local-global witness of tensor power `M ≥ 1` whose global input degree equals
`-M·|log q|` and whose hull degree is at most `M·R` (`R = -|log Θ|`) implies
`Corollary312Variant (concreteVariantData D)`. -/
theorem variant_of_localGlobalWitness (D : InitialThetaData.{0}) (M : ℕ) (hM : 0 < M)
    (W : LocalGlobalWitness)
    (hInput : W.globDeg = (M : ℝ) * (-D.qPilot.absLogQ))
    (hHull : W.hullGlobDeg ≤ (M : ℝ) * (concreteVariantData D).rhsData.rhs) :
    Corollary312Variant (concreteVariantData D) := by
  rw [variant_iff_le_rhs]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hle : (M : ℝ) * (-D.qPilot.absLogQ) ≤ (M : ℝ) * (concreteVariantData D).rhsData.rhs := by
    rw [← hInput]
    exact W.globDeg_le_hullGlobDeg.trans hHull
  exact le_of_mul_le_mul_left hle hMpos

/-- **Lemma (i-B) — `(Ind3)` container hull target (`-a ≤ R - gap(D)`)**:
any `(cQ3)` local-global witness of tensor power `M ≥ 1` whose global input degree equals
`-M·|log q|` and whose hull degree is at most `M·(R - gap(D)) = M·log-vol(LGP·hull(VC(I)))`
implies the strictly stronger `SSIneq D`. -/
theorem ssIneq_of_localGlobalWitness (D : InitialThetaData.{0}) (M : ℕ) (hM : 0 < M)
    (W : LocalGlobalWitness)
    (hInput : W.globDeg = (M : ℝ) * (-D.qPilot.absLogQ))
    (hHull : W.hullGlobDeg ≤ (M : ℝ) * ((concreteVariantData D).rhsData.rhs - gap D)) :
    SSIneq D := by
  rw [ss_iff_le_rhs_sub_gap]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hle : (M : ℝ) * (-D.qPilot.absLogQ) ≤
      (M : ℝ) * ((concreteVariantData D).rhsData.rhs - gap D) := by
    rw [← hInput]
    exact W.globDeg_le_hullGlobDeg.trans hHull
  exact le_of_mul_le_mul_left hle hMpos

/-- **Concrete `GlobalRealified D.Kt` `det_{⊗M}` linear-morphism equivalence (full designated
hull target `-a ≤ R`)**: for any `M ≥ 1` and any designated label profile `l`, a degree-one
(`f.deg = 1`, linear) morphism from `M`-scaled `packetDivisorObj (hullOf (thetaImage l))`
to `M`-scaled `qPilotObj` exists in `GlobalRealified D.Kt` iff `Corollary312Variant` holds. -/
theorem globalRealified_detPow_hom_iff_variant (D : InitialThetaData.{0})
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (M : ℕ) (hM : 0 < M) :
    let hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    (∃ f : (Iut.Frobenioid.GlobalRealified.scale (M : ℝ) hMpos).obj
        (packetDivisorObj D (hullOf D (thetaImage D l))) ⟶
        (Iut.Frobenioid.GlobalRealified.scale (M : ℝ) hMpos).obj
          (Iut.Frobenioid.qPilotObj D), f.deg = 1) ↔
      Corollary312Variant (concreteVariantData D) := by
  intro hMpos
  rw [exists_degreeOne_hom_iff, Iut.Frobenioid.GlobalRealified.degreeNorm_scale,
    Iut.Frobenioid.GlobalRealified.degreeNorm_scale,
    degreeNorm_packetDivisorObj_hull_thetaImage, Iut.Frobenioid.degreeNorm_qPilotObj,
    variant_iff_le_rhs]
  rw [mul_le_mul_iff_right₀ hMpos]
  constructor <;> intro h <;> linarith

/-- **Concrete `GlobalRealified D.Kt` `det_{⊗M}` linear-morphism equivalence (`(Ind3)` hull
target `-a ≤ R - gap(D)`)**: for any `M ≥ 1`, a degree-one (`f.deg = 1`, linear) morphism
from `M`-scaled `packetDivisorObj (lgp (hullOf (vcI)))` to `M`-scaled `qPilotObj` exists
in `GlobalRealified D.Kt` iff `SSIneq D` holds. -/
theorem globalRealified_detPow_hom_iff_ss (D : InitialThetaData.{0}) (M : ℕ) (hM : 0 < M) :
    let hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    (∃ f : (Iut.Frobenioid.GlobalRealified.scale (M : ℝ) hMpos).obj
        (packetDivisorObj D (lgp D (hullOf D (vcI D)))) ⟶
        (Iut.Frobenioid.GlobalRealified.scale (M : ℝ) hMpos).obj
          (Iut.Frobenioid.qPilotObj D), f.deg = 1) ↔
      SSIneq D := by
  intro hMpos
  rw [exists_degreeOne_hom_iff, Iut.Frobenioid.GlobalRealified.degreeNorm_scale,
    Iut.Frobenioid.GlobalRealified.degreeNorm_scale,
    degreeNorm_packetDivisorObj, Iut.Frobenioid.degreeNorm_qPilotObj,
    ss_iff_lgp_vcI]
  rw [mul_le_mul_iff_right₀ hMpos]
  have hlhs : (concreteVariantData D).qPilot.lhs = -D.qPilot.absLogQ := rfl
  rw [hlhs]
  constructor <;> intro h <;> linarith

/-- **Separation between canonical set-containment and numerical loop closure**
(incorporating Astra's `bothLoopsWithCanonicalNoncontainment` check on `CanonicalFamily.lean`):
there exists genuine `D : InitialThetaData.{0}` on which the canonical `q`-pilot region
fails set containment in every designated image hull (`¬ InHullOfImage D (qRegion D)`),
yet **both** numerical closed loops in `ExtendedThm311Package` hold for every `L`, `K`,
`M ≥ 1`, and `m : ℤ` (via global cross-place volume recovery). -/
theorem canonicalNoncontainment_with_loopClosure :
    ∃ D : InitialThetaData.{0}, ¬ InHullOfImage D (qRegion D) ∧
      ∀ (L : LogThetaLattice D) (K : LatticeKummer L) (M : ℕ) (hM : 0 < M) (m : ℤ),
        (ExtendedThm311Package.ofThetaData D K M hM m).ClosedLoopCloses ∧
        (ExtendedThm311Package.ofThetaData D K M hM m).ClosedLoopClosesWithGap := by
  obtain ⟨x, _, _, _, ⟨ℓ, s⟩, every⟩ :=
    unbounded_exact_comparison_without_canonical_containment 0
  obtain ⟨A, hvar, hout, hvol, _⟩ := every ℓ s
  let D := Iut.Tripod.thetaDataOf Iut.Tripod.tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
  refine ⟨D, hout, fun L K M hM m => ?_⟩
  exact ⟨(ExtendedThm311Package.closedLoop_ofThetaData_iff D K M hM m).mpr
      ((simultaneousInputVolume_iff_ss D).mp hvol),
    (ExtendedThm311Package.closedLoopWithGap_ofThetaData_iff D K M hM m).mpr hvar⟩

/-! ## Part VIII: Exact 6-Arrow Trace of Remark 3.10.2 & Remark 3.11.1(iii) -/

/-- **The exact 2×4 commutative diagram of `ℱ^{⊩▶×μ}`-prime-strips in IUT III, Remark 3.10.2
(p. 152)**, together with the `Θ_{LGP}^{×μ}`-link gluing the 0-column `F_LGP` to the
1-column input prime-strip `F_delta` (`IPL`: `pilotLGP ↦ pilotDelta`). -/
structure Remark3102Diagram where
  /-- Bottom row (Frobenius-like at `(0, m)`): `env`, `gau`, `LGP`, `lgp`. -/
  F_env : Type
  F_gau : Type
  F_LGP : Type
  F_lgp : Type
  /-- Top row (étale-like vertically coric at `(0, ∘)`): `env`, `gau`, `LGP`, `lgp`. -/
  E_env : Type
  E_gau : Type
  E_LGP : Type
  E_lgp : Type
  /-- 1-column codomain input prime-strip `^{1,0}ℱ_Δ^{⊩▶×μ}`. -/
  F_delta : Type
  /-- Lower horizontal isomorphisms: evaluation `l₁` (`[IUTchII]` Cor. 4.10(ii)),
  tautological `l₂` (Prop. 3.7(iii)), `l₃` (Prop. 3.7(iv)). -/
  l₁ : F_env ≃ F_gau
  l₂ : F_gau ≃ F_LGP
  l₃ : F_LGP ≃ F_lgp
  /-- Upper horizontal isomorphisms: étale-like evaluation `u₁`, natural `u₂`, `u₃`
  (Prop. 3.10(i)). -/
  u₁ : E_env ≃ E_gau
  u₂ : E_gau ≃ E_LGP
  u₃ : E_LGP ≃ E_lgp
  /-- Vertical Kummer isomorphisms: `k₁` (Prop. 2.1(ii)), `k₂, k₃, k₄` (Prop. 3.10(i)). -/
  k₁ : F_env ≃ E_env
  k₂ : F_gau ≃ E_gau
  k₃ : F_LGP ≃ E_LGP
  k₄ : F_lgp ≃ E_lgp
  /-- The three commuting squares of Remark 3.10.2. -/
  sq₁ : ∀ x, u₁ (k₁ x) = k₂ (l₁ x)
  sq₂ : ∀ x, u₂ (k₂ x) = k₃ (l₂ x)
  sq₃ : ∀ x, u₃ (k₃ x) = k₄ (l₃ x)
  /-- The `Θ_{LGP}^{×μ}`-link gluing `F_LGP` (0-column) to `F_delta` (1-column). -/
  thetaLink : F_LGP ≃ F_delta
  /-- Distinguished pilot objects: Θ-pilot in `F_LGP` and `q`-pilot in `F_delta`. -/
  pilotLGP : F_LGP
  pilotDelta : F_delta
  /-- The value-group portion of the Θ-link maps the Θ-pilot to the `q`-pilot (`IPL`). -/
  thetaLink_pilot : thetaLink pilotLGP = pilotDelta

namespace Remark3102Diagram

variable (Dgm : Remark3102Diagram)

/-- **The exact 6-arrow composite of Remark 3.11.1(iii) (IUT III, p. 161)**:
`l₂⁻¹ → l₁⁻¹ → k₁ → u₁ → u₂ → u₃ : F_LGP ≃ E_lgp`. -/
def comp3111 : Dgm.F_LGP ≃ Dgm.E_lgp :=
  Dgm.l₂.symm.trans (Dgm.l₁.symm.trans (Dgm.k₁.trans (Dgm.u₁.trans (Dgm.u₂.trans Dgm.u₃))))

/-- **Exact diagram-chase collapse**: by commutativity of the three squares of Remark 3.10.2,
the 6-arrow composite `comp3111` equals `u₃ ∘ k₃` on every element. -/
theorem comp3111_eq_u3_k3 (x : Dgm.F_LGP) :
    Dgm.comp3111 x = Dgm.u₃ (Dgm.k₃ x) := by
  change Dgm.u₃ (Dgm.u₂ (Dgm.u₁ (Dgm.k₁ (Dgm.l₁.symm (Dgm.l₂.symm x))))) = Dgm.u₃ (Dgm.k₃ x)
  rw [Dgm.sq₁, Equiv.apply_symm_apply, Dgm.sq₂, Equiv.apply_symm_apply]

/-- **Exact diagram-chase collapse (right edge)**: the 6-arrow composite `comp3111` equals
`k₄ ∘ l₃` on every element. -/
theorem comp3111_eq_k4_l3 (x : Dgm.F_LGP) :
    Dgm.comp3111 x = Dgm.k₄ (Dgm.l₃ x) := by
  rw [Dgm.comp3111_eq_u3_k3, Dgm.sq₃]

/-- The full chain from the 1-column input prime-strip `F_delta` through `thetaLink⁻¹` and
all 6 arrows of Remark 3.11.1(iii) to the 0-column vertically coric `E_lgp`. -/
def fullChain3111 : Dgm.F_delta ≃ Dgm.E_lgp :=
  Dgm.thetaLink.symm.trans Dgm.comp3111

/-- Tracing the 1-column `q`-pilot through `thetaLink⁻¹` and all 6 arrows of Remark 3.11.1(iii)
lands identically on `k₄ (l₃ pilotLGP)` — the image of the 0-column `Θ`-pilot. -/
theorem fullChain3111_pilot :
    Dgm.fullChain3111 Dgm.pilotDelta = Dgm.k₄ (Dgm.l₃ Dgm.pilotLGP) := by
  change Dgm.comp3111 (Dgm.thetaLink.symm Dgm.pilotDelta) = _
  have hp : Dgm.thetaLink.symm Dgm.pilotDelta = Dgm.pilotLGP :=
    Dgm.thetaLink.injective (by rw [Equiv.apply_symm_apply, Dgm.thetaLink_pilot])
  rw [hp, Dgm.comp3111_eq_k4_l3]

end Remark3102Diagram

/-- **Arrow-by-arrow degree audit of Remark 3.10.2 + Remark 3.11.1(iii) (Lemma (ii))**:
tracks the log-volume scale ratios across the three segments of the published chain:
1. `thetaLink⁻¹ : F_delta → F_LGP` (ratio `c_θ` on `pilotDelta`),
2. the 6-arrow 0-column composite `comp3111 = k₄ ∘ l₃ : F_LGP → E_lgp` (ratio `c_3111`), and
3. the `(0, ∘) → (1, 0)` mono-analytic / log-Kummer transport to the 1-column container
   (ratio `c_mono`).

When `deg_delta(pilotDelta) = -a` and `deg_LGP(pilotLGP) = -s·a` (`a > 0`, `s > 1`):
* `thetaLink⁻¹` forces `c_θ = s`;
* if the 0-column composite `k₄ ∘ l₃` preserves 0-column degree (`c_3111 = 1`), the total
  loop scale on `pilotDelta` is `c_mono · s`, which equals `1` **iff** `c_mono = 1/s ≠ 1`
  (violating Prop. 3.9(ii) volume preservation);
* under Prop. 3.9(ii) (`c_mono = 1`) and `c_3111 = 1`, the exact image of `pilotDelta` lands
  at `-s·a ≠ -a`, and recovering `-a` from any output in the 1-column hull of bound `B`
  requires `-a ≤ B` (which is `Corollary312Variant` for `B = R` and `SSIneq D` for
  `B = R - gap(D)`). -/
theorem remark3102_degree_trichotomy
    (Dgm : Remark3102Diagram)
    (degDelta : Dgm.F_delta → ℝ) (degLGP : Dgm.F_LGP → ℝ) (degElgp : Dgm.E_lgp → ℝ)
    (a s c_theta c_3111 c_mono : ℝ) (ha : 0 < a) (hs : 1 < s)
    (hDelta : degDelta Dgm.pilotDelta = -a)
    (hLGP : degLGP Dgm.pilotLGP = -(s * a))
    (hThetaScale : degLGP (Dgm.thetaLink.symm Dgm.pilotDelta) = c_theta * degDelta Dgm.pilotDelta)
    (hCompScale : degElgp (Dgm.comp3111 Dgm.pilotLGP) = c_3111 * degLGP Dgm.pilotLGP) :
    c_theta = s ∧
    degElgp (Dgm.fullChain3111 Dgm.pilotDelta) = -(c_3111 * s * a) ∧
    (c_3111 = 1 → (c_mono * c_3111 * c_theta = 1 ↔ c_mono = s⁻¹)) ∧
    (c_3111 = 1 → c_mono = 1 →
      c_mono * degElgp (Dgm.fullChain3111 Dgm.pilotDelta) = -(s * a) ∧
      c_mono * degElgp (Dgm.fullChain3111 Dgm.pilotDelta) < -a) := by
  have hp : Dgm.thetaLink.symm Dgm.pilotDelta = Dgm.pilotLGP :=
    Dgm.thetaLink.injective (by rw [Equiv.apply_symm_apply, Dgm.thetaLink_pilot])
  have hc : c_theta = s := by
    rw [hp, hLGP, hDelta] at hThetaScale
    have h1 : (c_theta - s) * a = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hcs | ha0
    · linarith
    · exact absurd ha0 ha.ne'
  have hfull : degElgp (Dgm.fullChain3111 Dgm.pilotDelta) = -(c_3111 * s * a) := by
    change degElgp (Dgm.comp3111 (Dgm.thetaLink.symm Dgm.pilotDelta)) = _
    rw [hp, hCompScale, hLGP]
    ring
  refine ⟨hc, hfull, ?_, ?_⟩
  · intro h1
    rw [h1, hc, mul_one]
    have hs0 : s ≠ 0 := by linarith
    constructor
    · intro hm
      exact eq_inv_of_mul_eq_one_left hm
    · intro hm
      rw [hm, inv_mul_cancel₀ hs0]
  · intro h1 hm
    rw [hm, one_mul, hfull, h1, one_mul]
    exact ⟨rfl, by nlinarith⟩

/-- Canonical realization of `Remark3102Diagram` on any `ExtendedThm311Package`, with all
eight 0-column nodes modeled by `E.thetaLine.Carrier` (identity 0-column isomorphisms),
`F_delta = E.qLine.Carrier`, and `thetaLink = OrderedLine.thetaIso E.thetaLine E.qLine`. -/
noncomputable def ExtendedThm311Package.toRemark3102Diagram (E : ExtendedThm311Package) :
    Remark3102Diagram where
  F_env := E.thetaLine.Carrier
  F_gau := E.thetaLine.Carrier
  F_LGP := E.thetaLine.Carrier
  F_lgp := E.thetaLine.Carrier
  E_env := E.thetaLine.Carrier
  E_gau := E.thetaLine.Carrier
  E_LGP := E.thetaLine.Carrier
  E_lgp := E.thetaLine.Carrier
  F_delta := E.qLine.Carrier
  l₁ := Equiv.refl _
  l₂ := Equiv.refl _
  l₃ := Equiv.refl _
  u₁ := Equiv.refl _
  u₂ := Equiv.refl _
  u₃ := Equiv.refl _
  k₁ := Equiv.refl _
  k₂ := Equiv.refl _
  k₃ := Equiv.refl _
  k₄ := Equiv.refl _
  sq₁ _ := rfl
  sq₂ _ := rfl
  sq₃ _ := rfl
  thetaLink := (OrderedLine.thetaIso E.thetaLine E.qLine).toEquiv
  pilotLGP := E.thetaLine.pilot
  pilotDelta := E.qLine.pilot
  thetaLink_pilot := OrderedLine.thetaIso_pilot E.thetaLine E.qLine

/-- **Non-derivability with the full commuting Remark 3.10.2 diagram bundled**:
for every `M ≥ 1` and `m : ℤ`, there exists an `ExtendedThm311Package` together with its
commuting `Remark3102Diagram` (satisfying `IPL` on pilots and exact 0-column degree
preservation across the 6-arrow composite `comp3111`), with `0 < V`, in which **both**
`ClosedLoopCloses` and `ClosedLoopClosesWithGap` fail. -/
theorem exists_remark3102_extended_fails (M : ℕ) (hM : 0 < M) (m : ℤ) :
    ∃ E : ExtendedThm311Package,
      E.detPow = M ∧ E.vertShift = m ∧ 0 < E.base.V ∧
      (∀ x : E.thetaLine.Carrier, E.toRemark3102Diagram.comp3111 x = x) ∧
      E.toRemark3102Diagram.fullChain3111 E.qLine.pilot = E.thetaLine.pilot ∧
      ¬ E.ClosedLoopCloses ∧ ¬ E.ClosedLoopClosesWithGap := by
  obtain ⟨E, hM', hm', hV, hnc1, hnc2⟩ :=
    ExtendedThm311Package.exists_extended_closedLoop_fails M hM m
  refine ⟨E, hM', hm', hV, ?_, ?_, hnc1, hnc2⟩
  · intro x
    rw [Remark3102Diagram.comp3111_eq_k4_l3]
    rfl
  · exact E.toRemark3102Diagram.fullChain3111_pilot

end StepXIAudit

end MochizukiABC
