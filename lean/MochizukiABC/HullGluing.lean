import MochizukiABC.HullMetric
import Iut.Frobenioid.Arch
import Iut.Frobenioid.GlobalPrime

/-!
# Local structure arrows and their global obstruction

IUT III, Remark 3.9.5(ix), (cQ3), pp. 141–143. Work after local realification
on the fixed base. Write a local divisor in the units of the global divisor
coordinate, using the given local identification. Rational functions after
realification run through the whole local line. Localization isomorphisms
allow us to write the local objects as the localizations of the global one.
We keep the divisors of the local linear arrows to the given hull determinant.
-/

namespace MochizukiABC.HullGluing

open Iut Iut.Frobenioid Iut.Frobenioid.GlobalRealified CategoryTheory NumberField
noncomputable section
variable {K : Type} [Field K] [NumberField K]

/-- The local realified model on one base object, with the units killed. -/
abbrev LocalLine := Model phiReal.{0} (constGrpOn (ULift.{0} ℝ))
  (constDivHom (AddMonoidHom.id _))

def loc (v : GlobalRealified.Place K) (X : GlobalRealified K) : LocalLine :=
  ⟨pt, ⟨coord X.α v⟩⟩

/-- An effective zero divisor specifies a linear arrow for *any* endpoints. -/
def localArrow (A B : LocalLine) (d : ℝ) (hd : 0 ≤ d) : A ⟶ B :=
  Model.mk1 (Discrete.eqToHom (Subsingleton.elim _ _)) ⟨d⟩ hd
    (A.α + ULift.up d - B.α) (by
      change A.α + ULift.up d = B.α + (A.α + ULift.up d - B.α)
      abel)

theorem localIso (A B : LocalLine) : IsIso (localArrow A B 0 le_rfl) :=
  Model.isIso_of _ rfl (by dsimp [localArrow, Model.mk1, Model.mk']; infer_instance) rfl

theorem linear_ext {A B : LocalLine} {f g : A ⟶ B}
    (hf : f.deg = 1) (hg : g.deg = 1) (hd : f.div = g.div) : f = g := by
  refine Model.hom_ext (hf.trans hg.symm) (Subsingleton.elim _ _) hd ?_
  have h := f.rel
  have i := g.rel
  rw [hd, hf] at h
  rw [hg] at i
  exact add_left_cancel (show B.α + f.u = B.α + g.u from h.symm.trans i)

/-- The local image of a linear global morphism in the realification. -/
def restrictArrow {X Y : GlobalRealified K} (f : X ⟶ Y) (_hf : f.deg = 1)
    (v : GlobalRealified.Place K) : loc v X ⟶ loc v Y :=
  localArrow _ _ (coord f.div v) (mem_effCone_iff_coord.mp f.div_mem v)

/-- Normal form of the realized data in (lc-gl), with finite support
for the local zero divisors. The local structure arrows are recovered below.
The sign convention assigns to each line its ordinary Arakelov degree. -/
structure Collection (H : GlobalRealified K) where
  line : GlobalRealified K
  zeros : ArithDiv K
  effective : zeros ∈ effCone K

variable {H : GlobalRealified K}

def Collection.arrow (C : Collection H) (v : GlobalRealified.Place K) : loc v C.line ⟶ loc v H :=
  localArrow _ _ (coord C.zeros v) (mem_effCone_iff_coord.mp C.effective v)

theorem Collection.arrow_linear (C : Collection H) (v : GlobalRealified.Place K) :
    (C.arrow v).deg = 1 := rfl

/-- All global objects admit local isomorphisms to the fixed hull. -/
def isoLift (H X : GlobalRealified K) : Collection H := ⟨X, 0, (effCone K).zero_mem⟩

theorem isoLift_isIso (H X : GlobalRealified K) (v : GlobalRealified.Place K) :
    IsIso ((isoLift H X).arrow v) := by
  simp only [Collection.arrow, isoLift, coord_zero]
  exact localIso _ _

/-- Compatibility after realification means equality of the local composites. -/
def Compatible (C B : Collection H) : Prop :=
  ∃ (f : C.line ⟶ B.line) (hf : f.deg = 1),
    ∀ v, restrictArrow f hf v ≫ B.arrow v = C.arrow v

theorem compatible_iff_div (C B : Collection H) :
    Compatible C B ↔ ∃ f : C.line ⟶ B.line, f.deg = 1 ∧ B.zeros + f.div = C.zeros := by
  have he (f : C.line ⟶ B.line) (hf : f.deg = 1) (v : GlobalRealified.Place K) :
      (restrictArrow f hf v ≫ B.arrow v).div.down = coord (B.zeros + f.div) v := by
    rw [coord_add, Model.comp_div, Collection.arrow_linear, PNat.one_coe, one_smul]
    rfl
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨f,hf,eq_iff_coord.mpr fun v => ?_⟩
    rw [← he f hf, h]
    rfl
  · rintro ⟨f,hf,h⟩
    refine ⟨f,hf,fun v => linear_ext ?_ rfl (ULift.ext _ _ ?_)⟩
    · rw [Model.comp_deg, Collection.arrow_linear, one_mul]
      rfl
    · rw [he, h]
      rfl

/-- Degree of the target obtained by adding the local zero divisors to
the global source. A mismatch with H measures the obstruction to gluing. -/
def Collection.targetDegree (C : Collection H) : ℝ :=
  C.line.degree + degArith K C.zeros

theorem targetDegree_eq {C B : Collection H} (h : Compatible C B) :
    C.targetDegree = B.targetDegree := by
  obtain ⟨f,hf,hd⟩ := (compatible_iff_div C B).mp h
  have hg := degree_hom f
  rw [hf, PNat.one_coe, Nat.cast_one, one_mul] at hg
  rw [Collection.targetDegree, Collection.targetDegree, ← hd, map_add, ← hg]
  ring

theorem glues_iff (C : Collection H) :
    Compatible C (isoLift H H) ↔ C.targetDegree = H.degree := by
  constructor
  · intro h
    simpa [Collection.targetDegree, isoLift] using targetDegree_eq h
  · intro h
    have hu : C.line.α + C.zeros - H.α ∈ ratFun K := ker_degArith_le (by
      change degArith K (C.line.α + C.zeros - H.α) = 0
      rw [map_sub, map_add]
      exact sub_eq_zero.mpr h)
    apply (compatible_iff_div _ _).mpr
    refine ⟨Model.mk1 (Discrete.eqToHom (Subsingleton.elim _ _)) C.zeros C.effective
      ⟨_,hu⟩ ?_, rfl, zero_add _⟩
    change C.line.α + C.zeros = H.α + (C.line.α + C.zeros - H.α)
    abel

/-- Even a zigzag of compatible arrows to the distinguished object suffices.
The converse produces a single arrow. -/
theorem component_iff (C : Collection H) :
    Relation.EqvGen Compatible C (isoLift H H) ↔ C.targetDegree = H.degree := by
  refine ⟨fun h => ?_, fun h => .rel _ _ ((glues_iff C).mpr h)⟩
  suffices ∀ A B : Collection H, Relation.EqvGen Compatible A B →
      A.targetDegree = B.targetDegree by
    simpa [isoLift, Collection.targetDegree] using this _ _ h
  intro A B hAB
  induction hAB with
  | rel _ _ hr => exact targetDegree_eq hr
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem isoLift_in_component_iff (H X : GlobalRealified K) :
    Relation.EqvGen Compatible (isoLift H X) (isoLift H H) ↔ X.degree = H.degree := by
  rw [component_iff]
  simp [isoLift, Collection.targetDegree]

/-- There is no upper bound on the degree of the global object, even with
all the local structure arrows invertible. -/
theorem arbitrary_degree (H : GlobalRealified K) (r : ℝ) :
    ∃ C : Collection H, C.line.degree = r ∧ ∀ v, IsIso (C.arrow v) := by
  obtain ⟨d,hd⟩ := picDeg_surjective (K := K) r
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ d
  exact ⟨isoLift H ⟨pt,x⟩, hd, isoLift_isIso _ _⟩

theorem higher_degree (H : GlobalRealified K) :
    ∃ C : Collection H, H.degree < C.line.degree ∧ (∀ v, IsIso (C.arrow v)) ∧
      ¬ ∃ f : C.line ⟶ H, f.deg = 1 := by
  obtain ⟨C,h,h'⟩ := arbitrary_degree H (H.degree + 1)
  refine ⟨C,by linarith,h',?_⟩
  rintro ⟨f,hf⟩
  have ht := mul_degree_le f
  rw [hf, PNat.one_coe, Nat.cast_one, one_mul] at ht
  linarith

theorem lift_in_component_iff (H X : GlobalRealified K) :
    (∃ C : Collection H, C.line = X ∧ Relation.EqvGen Compatible C (isoLift H H)) ↔
      ∃ f : X ⟶ H, f.deg = 1 := by
  simp only [component_iff, ← glues_iff, compatible_iff_div]
  constructor
  · rintro ⟨C,rfl,f,hf,_⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨⟨X,f.div,f.div_mem⟩,rfl,f,hf,zero_add _⟩

/-- Every global linear arrow lifts, with target equipped with local
isomorphisms. This gives a counterexample even to descent along arrows. -/
theorem lift_arrow (H : GlobalRealified K) {X Y : GlobalRealified K}
    (f : X ⟶ Y) (hf : f.deg = 1) :
    Compatible (H := H) ⟨X,f.div,f.div_mem⟩ (isoLift H Y) :=
  (compatible_iff_div _ _).mpr ⟨f,hf,zero_add _⟩

/-- Any function of the global object alone identifying the endpoints of
all compatible arrows is constant, even with the hull fixed. -/
theorem constant_on_forgetting (H : GlobalRealified K) {T : Type*}
    (g : GlobalRealified K → T)
    (hg : ∀ A B : Collection H, Compatible A B → g A.line = g B.line)
    (X Y : GlobalRealified K) : g X = g Y := by
  have h (A B : GlobalRealified K) (hab : A.degreeNorm ≤ B.degreeNorm) : g A = g B := by
    obtain ⟨f,hf⟩ := (exists_degreeOne_hom_iff A B).mpr hab
    exact hg _ _ (lift_arrow H f hf)
  exact (le_total X.degreeNorm Y.degreeNorm).elim (h X Y) (fun h' => (h Y X h').symm)

/-- The quotient of the degree line identifying precisely the lower ray
cannot identify even the endpoints of every compatible arrow in (lc-gl). -/
theorem no_ray_descent (H : GlobalRealified K) :
    ¬ ∀ A B : Collection H, Compatible A B →
      max A.line.degree H.degree = max B.line.degree H.degree := by
  intro h
  obtain ⟨C,hC,_⟩ := higher_degree H
  have ht := constant_on_forgetting H (fun X => max X.degree H.degree) h H C.line
  simp only [max_self, max_eq_left hC.le] at ht
  exact hC.ne ht

/-- The obstruction also occurs entirely within the negative degree range
of the proof of Corollary 3.12. Its source has the actual global hull line. -/
theorem negative_crossing (H : GlobalRealified K) (h : H.degree < 0) :
    ∃ A B : Collection H, A.line = H ∧ H.degree < B.line.degree ∧ B.line.degree < 0 ∧
      (∀ v, IsIso (B.arrow v)) ∧ Compatible A B := by
  obtain ⟨C,hC,_⟩ := arbitrary_degree H (H.degree / 2)
  have he : H.degreeNorm ≤ C.line.degreeNorm := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith
  obtain ⟨f,hf⟩ := (exists_degreeOne_hom_iff _ _).mpr he
  exact ⟨_,isoLift H C.line,rfl,show H.degree < C.line.degree by linarith,
    show C.line.degree < 0 by linarith,isoLift_isIso _ _,lift_arrow H f hf⟩

open Iut.Wall Iut.Multiradial.PrimeStrip

variable (D : InitialThetaData.{0}) (P : FRlfBlackStrip D)
  (lab α : ∀ i, InitialThetaData.Lab (nC D) i) (m : ℝ)

/-- Use the line with degree equal to signed log-volume. This negates
the repository's divisor of the measured lattice. -/
def inputLine : GlobalRealified D.Fmod := ⟨pt, m • (-calibratedStripDivisor P.X)⟩

def hullLine : GlobalRealified D.Fmod :=
  ⟨pt, m • (-basePlaceDivisor D (hullOf D (thetaImage D lab)) α)⟩

theorem input_reading : (inputLine D P m).degreeNorm = m * D.qPilot.lhs := by
  rw [inputLine, degreeNorm_mk, map_smul, smul_eq_mul, map_neg, mul_div_assoc,
    neg_div, ← basePlaceDivisor_q_eq_strip D (labOne D) P, degree_basePlaceDivisor, neg_neg]
  change m * logVol D (qRegion D) = _
  rw [logVol_qRegion]
  rfl

theorem hull_reading : (hullLine D lab α m).degreeNorm = m * D.rhsData.rhs := by
  rw [hullLine, degreeNorm_mk, map_smul, smul_eq_mul, map_neg, mul_div_assoc,
    neg_div, degree_basePlaceDivisor, neg_neg, ← rhs_eq_logVol_image D lab]
  rfl

/-- The all-isomorphism lift of the actual input never belongs to the
component of the full designated hull, regardless of the sign of the gap. -/
theorem input_isoLift_outside (hm : 0 < m) :
    let H := hullLine D lab α m
    ¬ Relation.EqvGen Compatible (isoLift H (inputLine D P m)) (isoLift H H) := by
  intro H h
  have he := (isoLift_in_component_iff _ _).mp h
  have h' : (inputLine D P m).degreeNorm = (hullLine D lab α m).degreeNorm :=
    congrArg (fun r => r / (Module.finrank ℚ D.Fmod : ℝ)) he
  rw [input_reading, hull_reading] at h'
  have hn := hull_logVol_ne_rat_mul D _ (InitialThetaData.ivLabels_nonempty _) 1
  rw [Rat.cast_one, one_mul] at hn
  exact hn (mul_left_cancel₀ hm.ne' h').symm

/-- Retaining the distinguished component changes the lifting problem
into exactly the designated inequality, for every positive power. -/
theorem input_component_iff_variant (hm : 0 < m) :
    let H := hullLine D lab α m
    (∃ C : Collection H, C.line = inputLine D P m ∧
      Relation.EqvGen Compatible C (isoLift H H)) ↔
        Corollary312Variant (concreteVariantData D) := by
  intro H
  dsimp only [H]
  rw [lift_in_component_iff, exists_degreeOne_hom_iff, input_reading, hull_reading,
    mul_le_mul_iff_right₀ hm]
  rfl

end
end MochizukiABC.HullGluing
