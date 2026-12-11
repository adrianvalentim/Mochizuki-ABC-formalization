import MochizukiABC.HullGluing
import Iut.Frobenioid.NaiveFrob

/-!
# Global degree in two realizations of the same marked prime-strip

IUT III, Remark 2.4.2 and Corollary 3.12 (xi-e). All local data stay fixed.
We distinguish the degree on the common model from ordinary arithmetic degree
in the presenting category, before applying its identification with the model.
-/

namespace MochizukiABC.MarkedScale

open Iut Iut.Wall Iut.Frobenioid Iut.Frobenioid.GlobalRealified Iut.HodgeTheater
  Iut.Multiradial.PrimeStrip CategoryTheory NumberField
noncomputable section

abbrev Reading := {x : ℝ // x < 0}

variable (D : InitialThetaData.{0})

def canonical := FRlfBlackStrip.ofThetaData D

def raw := stripPilotLine (canonical D).X

theorem raw_neg : (raw D).degreeNorm < 0 :=
  div_neg_of_neg_of_pos (stripPilotLine_degree_neg _) (by exact_mod_cast Module.finrank_pos)

def factor (x : Reading) := (raw D).degreeNorm / x.val

theorem factor_pos (x : Reading) : 0 < factor D x :=
  div_pos_of_neg_of_neg (raw_neg D) x.property

/-- Different identifications with the model. The underlying category and
the global model itself are the same for all x. -/
def presentation (x : Reading) : FRlfGlobal D where
  C := rlfModel D
  equiv := scaleEquiv (factor D x) (factor_pos D x)

def data (x : Reading) : FRlfBlackData D :=
  { (canonical D).X with glob := presentation D x }

/-- An explicit isomorphism acting by the identity on the local data,
including the unit and Galois portions. -/
def toModel (x : Reading) : (data D x).Iso (FRlfBlackData.ofThetaData D) :=
  { FRlfBlackData.Iso.refl (canonical D).X with
    glob := FRlfGlobal.Iso.viaModel _ _ }

def strip (x : Reading) : FRlfBlackStrip D := ⟨data D x, ⟨toModel D x⟩⟩

def link (x y : Reading) : (strip D x).Iso (strip D y) :=
  (toModel D x).trans (toModel D y).symm

theorem same_local (x : Reading) :
    (strip D x).X.strip = (canonical D).X.strip ∧
    (strip D x).X.rhoNon = (canonical D).X.rhoNon ∧
    (strip D x).X.rhoArc = (canonical D).X.rhoArc := ⟨rfl,rfl,rfl⟩

/-- Degree on the model and degree measured before the identification
are related by the same positive constant on every divisor. -/
theorem model_degree (x : Reading) (L : GlobalRealified D.Fmod) :
    degreeNorm ((presentation D x).equiv.functor.obj L) = factor D x * L.degreeNorm :=
  degreeNorm_scale _ (factor_pos D x) _

/-- Degree characterization of representing the marked pilot. -/
theorem represents_iff (x : Reading) (L : GlobalRealified D.Fmod) :
    Nonempty ((presentation D x).equiv.functor.obj L ≅ stripPilotLine (strip D x).X) ↔
      L.degreeNorm = x.val := by
  change Nonempty ((scale (factor D x) (factor_pos D x)).obj L ≅ raw D) ↔ _
  rw [nonempty_iso_iff_degree_eq]
  have hd : 0 < (Module.finrank ℚ D.Fmod : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [← div_left_inj' hd.ne']
  change degreeNorm ((scale (factor D x) (factor_pos D x)).obj L) = (raw D).degreeNorm ↔ _
  rw [degreeNorm_scale, factor, div_mul_eq_mul_div, div_eq_iff x.property.ne,
    mul_right_inj' (raw_neg D).ne]

variable {D} {x y : Reading}

/-- The ordinary global functor of an arbitrary isomorphism of the two
presentations, viewed on the common underlying category. -/
def transport (f : (strip D x).Iso (strip D y)) :
    GlobalRealified D.Fmod ⥤ GlobalRealified D.Fmod := f.glob.equiv.functor

theorem transport_degree (f : (strip D x).Iso (strip D y)) (L : GlobalRealified D.Fmod) :
    ((transport f).obj L).degreeNorm = (y.val / x.val) * L.degreeNorm := by
  have h : degreeNorm ((presentation D y).equiv.functor.obj ((transport f).obj L)) =
      degreeNorm ((presentation D x).equiv.functor.obj L) :=
    congrArg (fun a : ℝ => a / (Module.finrank ℚ D.Fmod : ℝ))
      (degree_eq_of_iso (f.glob.comm.app L))
  rw [model_degree, model_degree, factor, factor] at h
  have hr := (raw_neg D).ne
  have hx := x.property.ne
  have hy := y.property.ne
  field_simp at h ⊢
  linarith

theorem transport_mark (f : (strip D x).Iso (strip D y)) (L : GlobalRealified D.Fmod)
    (h : L.degreeNorm = x.val) : ((transport f).obj L).degreeNorm = y.val := by
  rw [transport_degree, h, div_mul_cancel₀ _ x.property.ne]

theorem fixes_nonzero_iff (f : (strip D x).Iso (strip D y)) (L : GlobalRealified D.Fmod)
    (h : L.degreeNorm ≠ 0) :
    ((transport f).obj L).degreeNorm = L.degreeNorm ↔ x = y := by
  rw [transport_degree, ← sub_eq_zero, ← sub_one_mul, mul_eq_zero, or_iff_left h,
    sub_eq_zero, div_eq_one_iff_eq x.property.ne, eq_comm, Subtype.val_inj]

theorem comp_multiplier (z : Reading)
    (f : (strip D x).Iso (strip D y)) (g : (strip D y).Iso (strip D z))
    (L : GlobalRealified D.Fmod) :
    ((transport g).obj ((transport f).obj L)).degreeNorm =
      ((transport (link D x z)).obj L).degreeNorm := by
  rw [transport_degree, transport_degree, transport_degree, ← mul_assoc,
    div_mul_div_cancel₀ y.property.ne]

open HullGluing
variable (D)

def q : Reading := ⟨D.qPilot.lhs, neg_lt_zero.mpr (Wall.absLogQ_pos D)⟩

def Q := inputLine D (canonical D) 1

theorem q_degree : (Q D).degreeNorm = (q D).val := by
  rw [Q, input_reading, one_mul]
  rfl

def measured (A : Region D) (α : ∀ i, InitialThetaData.Lab (nC D) i) :
    GlobalRealified D.Fmod := ⟨pt, -basePlaceDivisor D A α⟩

theorem measured_degree (A : Region D) (α : ∀ i, InitialThetaData.Lab (nC D) i) :
    (measured D A α).degreeNorm = logVol D A := by
  rw [measured, degreeNorm_mk, map_neg, neg_div, degree_basePlaceDivisor, neg_neg]

variable (l α : ∀ i, InitialThetaData.Lab (nC D) i)

/-- The holomorphic subregions of the designated hull with all finite packets fixed. -/
def Output (A : Region D) : Prop :=
  IsAdelic D A ∧ (∀ i, A i ≤ hullOf D (thetaImage D l) i) ∧
    (∀ i v, (hullOf D A i).region v = (A i).region v) ∧
    ∀ i p, (A i).region (.finite p) = (hullOf D (thetaImage D l) i).region (.finite p)

/-- Every strip isomorphism carries the marked input to the line of a
given output when that output is used to mark its own presentation. -/
def Linked (A : Region D) (y : Reading) : Prop :=
  Nonempty ((strip D (q D)).Iso (strip D y)) ∧
    ∀ f : (strip D (q D)).Iso (strip D y),
      Nonempty ((transport f).obj (Q D) ≅ measured D A α)

theorem linked_iff (A : Region D) (y : Reading) :
    Linked D α A y ↔ logVol D A = y.val := by
  have eq (f : (strip D (q D)).Iso (strip D y)) :
      Nonempty ((transport f).obj (Q D) ≅ measured D A α) ↔ logVol D A = y.val := by
    rw [nonempty_iso_iff_degree_eq]
    have hd : 0 < (Module.finrank ℚ D.Fmod : ℝ) := by exact_mod_cast Module.finrank_pos
    rw [← div_left_inj' hd.ne']
    change degreeNorm _ = degreeNorm _ ↔ _
    rw [transport_mark f _ (q_degree D), measured_degree, eq_comm]
  exact ⟨fun h => (eq _).mp (h.2 (link D _ _)),
    fun h => ⟨⟨link D _ _⟩,fun f => (eq f).mpr h⟩⟩

theorem linked_range (y : Reading) :
    (∃ A, Output D l A ∧ Linked D α A y) ↔ y.val ≤ D.rhsData.rhs := by
  rw [show D.rhsData.rhs = logVol D (hullOf D (thetaImage D l)) from rhs_eq_logVol_image D l,
    ← exists_hullApproximant_iff D (thetaImage_isAdmissible D l)]
  simp only [Output, linked_iff, and_assoc]

/-- Commutation in degree with all vertical isomorphisms between copies
of the same presentation. One may take these families at all integer levels. -/
theorem shift_square (y : Reading)
    (h : ℤ → (strip D (q D)).Iso (strip D y))
    (u : ℤ → (strip D (q D)).Iso (strip D (q D)))
    (v : ℤ → (strip D y).Iso (strip D y))
    (i : ℤ) (L : GlobalRealified D.Fmod) :
    ((transport (v (i+1))).obj ((transport (h i)).obj L)).degreeNorm =
      ((transport (h (i+1))).obj ((transport (u i)).obj L)).degreeNorm := by
  rw [comp_multiplier, comp_multiplier]

/-- Obtain any sufficiently large degree multiplier on a genuine
holomorphic subregion of this same hull, with finite components fixed. -/
theorem arbitrarily_large (C : ℝ) :
    ∃ (y : Reading) (A : Region D), Output D l A ∧ Linked D α A y ∧
      y.val < (q D).val ∧ C < y.val / (q D).val := by
  let z := min (min (q D).val (C * (q D).val)) D.rhsData.rhs - 1
  have hz := sub_lt_self (min (min (q D).val (C * (q D).val)) D.rhsData.rhs) one_pos
  have hx : z < (q D).val := hz.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  let y : Reading := ⟨z, hx.trans (q D).property⟩
  obtain ⟨A,ha,hb⟩ := (linked_range D l α y).mpr (hz.le.trans (min_le_right _ _))
  exact ⟨y,A,ha,hb,hx,(lt_div_iff_of_neg (q D).property).mpr
    (hz.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩

/-- The whole lower ray still carries links if one truncates strictly
below the input. This is a subfamily, with no claim of exhaustiveness. -/
theorem strict_subfamily :
    ∃ b : ℝ, b < (q D).val ∧ ∀ y : Reading, y.val ≤ b →
      (∃ A, Output D l A ∧ Linked D α A y) ∧
      ∀ f : (strip D (q D)).Iso (strip D y),
        ((transport f).obj (Q D)).degreeNorm < (Q D).degreeNorm := by
  obtain ⟨z,A,ha,hb,hz,_⟩ := arbitrarily_large D l α 1
  refine ⟨z.val,hz,fun y hy => ⟨(linked_range D l α y).mpr
    (hy.trans ((linked_range D l α z).mp ⟨A,ha,hb⟩)), fun f => ?_⟩⟩
  rw [transport_mark f _ (q_degree D), q_degree]
  exact hy.trans_lt hz

/-- Requiring *one* vertical calibration to agree with a link on *one*
nonzero degree is already equivalent to the designated inequality. -/
theorem calibration_iff_variant :
    (∃ (y : Reading) (A : Region D), Output D l A ∧ Linked D α A y ∧
      ∃ (f : (strip D (q D)).Iso (strip D y)) (L : GlobalRealified D.Fmod),
        L.degreeNorm ≠ 0 ∧ ((transport f).obj L).degreeNorm = L.degreeNorm) ↔
      Corollary312Variant (concreteVariantData D) := by
  constructor
  · rintro ⟨y,A,ha,hb,f,L,hL,hf⟩
    have he := (fixes_nonzero_iff f L hL).mp hf
    subst y
    exact (linked_range D l α (q D)).mp ⟨A,ha,hb⟩
  · intro h
    obtain ⟨A,ha,hb⟩ := (linked_range D l α (q D)).mpr h
    have hQ : (Q D).degreeNorm ≠ 0 := (q_degree D).trans_ne (q D).property.ne
    exact ⟨q D,A,ha,hb,link D _ _,Q D,hQ,(fixes_nonzero_iff _ _ hQ).mpr rfl⟩

end
end MochizukiABC.MarkedScale
