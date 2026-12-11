import MochizukiABC.IsmNormLattice
import MochizukiABC.ThetaUnitDeficit

/-! Independent all-level local isometries after fixing the logarithmic
realization of each completion. Minamide–Tsujimura, Theorem 7.4, classify
the local group. The packet calculation here uses the independently proved
lattice invariance of the logarithmic action and does not assume that
classification. -/

namespace MochizukiABC

open Iut Iut.Wall Iut.WallEquiv Iut.LocalConstruct Iut.Reconstruction NumberField
open LocalTheory (tuple tupleWeight tuple_finite tuple_isOver Fiber sectPlace leastHull)
open scoped Classical Pointwise Valued
noncomputable section

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-- In the fixed completion, take the images of a multiplied shell under
the actual all-level Ism action on absolute logarithmic coordinates, and
pull them back along the given field embedding. -/
def fixedIsmFactor (w : FinitePlace K) (hw : residueChar w = p) (x : completionAt K w) :
    Set (completionAt K w) :=
  letI : Fact (p:ℕ).Prime := ⟨p.2⟩
  let E := completionAt K w
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  let Ω := AlgebraicClosure E
  letI : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] E Ω
  let ι := algebraMap E Ω
  ⋃ β ∈ Ism (p:ℕ) Ω E, ι ⁻¹' (ismLogEquiv β '' (ι '' ((x * ·) '' Iut.logShell E p)))

theorem fixedIsmFactor_eq (w : FinitePlace K) (hw : residueChar w = p) {x : completionAt K w} (hx : x ≠ 0) :
    fixedIsmFactor w hw x = (x * ·) '' Iut.logShell _ p := by
  letI : Fact (p:ℕ).Prime := ⟨p.2⟩
  let E := completionAt K w
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  let Ω := AlgebraicClosure E
  letI : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] E Ω
  let ι := algebraMap E Ω
  have branch (β) (hβ : β ∈ Ism (p:ℕ) Ω E) :
      ι ⁻¹' (ismLogEquiv β '' (ι '' ((x * ·) '' Iut.logShell E p))) = (x * ·) '' Iut.logShell E p := by
    rw [ism_preserves_scaled_logShell hβ x hx]
    exact Set.preimage_image_eq _ ι.injective
  apply Set.Subset.antisymm (Set.iUnion₂_subset fun β hβ => (branch β hβ).le)
  exact (branch 1 (Ism (p:ℕ) Ω E).one_mem).ge.trans (Set.subset_iUnion₂_of_subset 1 (Ism _ _ _).one_mem subset_rfl)

section Packet
variable {ι : Type} [Fintype ι] (C : ι → Place K) (hc : ∀ j, IsOver K p (C j))
local notation "T" => Tensor K (RationalPlace.finite p) C
local notation "E" => fun j => completionAt K (finPart K (C j))
local notation "W" => tensorLogShell p C
local notation "H" => leastHull (RationalPlace.finite p) C

/-- Tensor the transported factor shells, using their integral additive span
as in the finite tensor log-shell. Each factor has its own multiplier and
its own all-level group in a specified logarithmic realization. -/
def fixedIsmPacket (s : ∀ j, E j) : Set T :=
  Submodule.span ℤ_[p] {v | ∃ z : ∀ j, E j,
    (∀ j, z j ∈ fixedIsmFactor _ (p := p) (hc j).residueChar_finPart (s j)) ∧
    PiTensorProduct.tprod ℚ_[p] (fun j => factorMk p (C j) (z j)) = v}

theorem fixedIsmPacket_eq (s : ∀ j, E j) (hs : ∀ j, s j ≠ 0) :
    fixedIsmPacket C hc s = (PiTensorProduct.tprod ℚ_[p] (fun j => factorMk p (C j) (s j))) • W := by
  let b : T := PiTensorProduct.tprod ℚ_[p] (fun j => factorMk p (C j) (s j))
  let B : Set T := {v | ∃ z : ∀ j, E j, (∀ j, z j ∈ fixedIsmFactor _ (p := p) (hc j).residueChar_finPart (s j)) ∧
    PiTensorProduct.tprod ℚ_[p] (fun j => factorMk p (C j) (z j)) = v}
  have heq : B = b • logShellSet p C := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simp only [fixedIsmFactor_eq _ _ (hs _)] at hz
      choose a ha hza using hz
      refine ⟨_,⟨fun j => ⟨_,a j,ha j,rfl⟩,rfl⟩,?_⟩
      change b * PiTensorProduct.tprod ℚ_[p] _ = _
      rw [show b = _ from rfl,PiTensorProduct.tprod_mul_tprod]
      exact congrArg (PiTensorProduct.tprod ℚ_[p]) (funext fun j => (map_mul (factorMk p (C j)) _ _).symm.trans (congrArg _ (hza j)))
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      choose y hy he using fun j => (a j).2
      refine ⟨fun j => s j * y j,fun j => (fixedIsmFactor_eq _ _ (hs j)).ge ⟨_,hy j,rfl⟩,?_⟩
      change _ = b * PiTensorProduct.tprod ℚ_[p] _
      rw [show b = _ from rfl,PiTensorProduct.tprod_mul_tprod]
      exact congrArg (PiTensorProduct.tprod ℚ_[p]) (funext fun j => (map_mul _ _ _).trans (congrArg (_ * ·) (he j)))
  change (Submodule.span ℤ_[p] B : Set T) = _
  letI : SMulCommClass T ℤ_[p] T := ⟨fun a r y => by
    change a * ((r:ℚ_[p]) • y) = (r:ℚ_[p]) • (a*y)
    exact mul_smul_comm _ _ _⟩
  rw [heq,Submodule.span_smul,Submodule.coe_pointwise_smul]
  rfl

theorem fixedIsmPacket_single (l : ι) (x : E l) (hx : x ≠ 0) :
    fixedIsmPacket C hc (Function.update (fun _ => 1) l x) = incl p C l _ (hW hc l) x • W := by
  have hn (j : ι) : Function.update (fun j => (1:E j)) l x j ≠ 0 := by
    by_cases h : j = l
    · subst j; simpa using hx
    · simp [Function.update_of_ne h]
  rw [fixedIsmPacket_eq C hc _ hn,← prod_incl_eq_tprod hc,prod_incl_update]
  simp

/-- Pooled region at one distinguished slot, keeping all other factors
unscaled. -/
def fixedIsmTwists (l : ι) (x : E l) (U : Set (E l)) : Set T :=
  ⋃ u ∈ U, fixedIsmPacket C hc (Function.update (fun _ => 1) l (u*x))

/-- Torsion representatives can be pooled *before* the fixed all-level
actions at arbitrary ramification. Their joint hull is exactly the
original unperturbed scaled hull. -/
theorem fixedIsmPacket_unitHull (l : ι) (x : E l) (hx : x ≠ 0) (U : Set (E l))
    (hne : U.Nonempty) (hu : ∀ u ∈ U, ‖u‖ = 1) :
    H (fixedIsmTwists C hc l x U) =
      H (incl p C l _ (hW hc l) x • W) := by
  let I := incl p C l _ (hW hc l)
  have hsingle (u : E l) (h : u ∈ U) :
      fixedIsmPacket C hc (Function.update (fun _ => 1) l (u*x)) = I u • (I x • W) := by
    rw [fixedIsmPacket_single C hc l _ (mul_ne_zero (norm_ne_zero_iff.mp ((hu u h).trans_ne one_ne_zero)) hx)]
    rw [show I = _ from rfl,map_mul,mul_smul]
  letI : Nonempty U := hne.to_subtype
  have h := unitTwists_union_hull (p := p) (C := C) (fun _ : U => I x • W) (fun _ => l)
    (fun _ => finPart K (C l)) (fun _ => hW hc l) (fun u => u.val) (fun u => hu _ u.2)
  calc
    _ = H (⋃ u : U, I u.val • (I x • W)) := by
      apply congrArg H
      unfold fixedIsmTwists
      rw [Set.iUnion_subtype]
      exact le_antisymm (Set.iUnion₂_mono fun u h => (hsingle u h).le) (Set.iUnion₂_mono fun u h => (hsingle u h).ge)
    _ = H (I x • W) := by simpa only [Set.iUnion_const] using h

end Packet

section Global
variable (D : InitialThetaData.{0}) (U : MarkedUnitChoices D)

/-- Global signed output when the local comparisons and archimedean
metric have been fixed. At finite places all allowed unit choices and
the independently acting all-level groups are pooled before taking the hull. -/
def fixedIsmMean (multiplier : Fin (nC D) → (w : FinitePlace D.Kt) → completionAt D.Kt w) : ℝ :=
  let atPlace (i : Fin (nC D)) : RationalPlace → ℝ
    | .infinite => hullPacket D i .infinite
    | .finite p =>
      ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
        let C := tuple D.placeSect (.finite p) c
        let l := InitialThetaData.distinguished (nC D) i
        let w := finPart D.Kt (C l)
        let x := multiplier i w
        let X := fixedIsmTwists C (tuple_isOver D.placeSect p c) l x (U.choices i w)
        tupleWeight (.finite p) c * componentVol (.finite p) C (leastHull (.finite p) C X)
  (∑ i : Fin (nC D), ∑ᶠ v, atPlace i v) / nC D

/-- Evaluate at the prescribed nonzero labels. -/
abbrev fixedIsmReading : ℝ := fixedIsmMean D U (fun i w => D.qroot w ^ (i.val+1)^2)

/-- Evaluate a neutral multiplier in each designated slot, with the same
archimedean term and local unit families as the signed output. -/
abbrev fixedIsmReference : ℝ := fixedIsmMean D U (fun _ _ => 1)

theorem fixedIsmReference_eq : fixedIsmReference D U = logVol D (hullOf D (vcI D)) := by
  rw [logVol_hull_vcI_eq]
  unfold fixedIsmReference fixedIsmMean
  apply congrArg₂ (· / ·) _ rfl
  refine Finset.sum_congr rfl fun i _ => finsum_congr fun v => ?_
  cases v with
  | infinite => rfl
  | finite p =>
    refine Finset.sum_congr rfl fun c _ => congrArg (tupleWeight (.finite p) c * ·) (congrArg _ ?_)
    let l := InitialThetaData.distinguished (nC D) i
    let C := tuple D.placeSect (.finite p) c
    let hc := tuple_isOver D.placeSect p c
    let w := finPart D.Kt (C l)
    have h := fixedIsmPacket_unitHull C hc l 1 one_ne_zero (U.choices i w) ⟨1,U.identity i w⟩ (U.norm_one i w)
    rw [map_one,one_smul] at h
    exact h

/-- The full signed fixed-realization reading is the baseline R − gap,
including after independent twists at every finite label. -/
theorem fixedIsmReading_eq : fixedIsmReading D U = D.rhsData.rhs - gap D := by
  refine Eq.trans ?_ (logVol_lgp_vcI_eq D)
  unfold fixedIsmReading fixedIsmMean
  apply congrArg₂ (· / ·) _ rfl
  refine Finset.sum_congr rfl fun i _ => finsum_congr fun v => ?_
  cases v with
  | infinite =>
    exact (packetVol_hull_vcI D i .infinite).symm
  | finite p =>
    rw [LocalTheory.packetVol_eq]
    refine Finset.sum_congr rfl fun c _ => congrArg (tupleWeight (.finite p) c * ·) (congrArg _ ?_)
    let l := InitialThetaData.distinguished (nC D) i
    let C := tuple D.placeSect (.finite p) c
    let hc := tuple_isOver D.placeSect p c
    let w := finPart D.Kt (C l)
    let f (v : FinitePlace D.Kt) := D.qroot v ^ (i.val+1)^2
    have hx := pow_ne_zero ((i.val+1)^2) (D.qroot_ne_zero w)
    have heq := fixedIsmPacket_unitHull C hc l (f w) hx (U.choices i w) ⟨1,U.identity i w⟩ (U.norm_one i w)
    have hscale : incl p C l w (hW hc l) (f w) = D.scaleElt _ i p c := by
      have changePlace (v : FinitePlace D.Kt) (hv : C l = .finite v) :
          incl p C l w (hW hc l) (f w) = incl p C l v hv (f v) := by
        obtain rfl : v = finPart D.Kt (C l) := eq_finPart hv
        rfl
      exact changePlace _ (tuple_finite D.placeSect c l)
    rw [proj_lgp,proj_hull_vcI]
    refine heq.trans ?_
    rw [hscale]
    exact LocalTheory.leastHull_units_smul (D.isUnit_scaleElt _ i p c) (LocalTheory.shell_admissible p C)

/-- In a fixed arithmetic realization, the two unpowered pooled readings
recover the exact marked magnitude at every height and auxiliary prime. -/
theorem fixedIsmReading_recovers_input :
    (fixedIsmReference D U - fixedIsmReading D U) / sFactor (nC D) = D.qPilot.absLogQ := by
  rw [fixedIsmReference_eq,fixedIsmReading_eq,div_eq_iff (sFactor_pos (nC_pos D)).ne']
  have h := gap_eq_rhs_add D
  change gap D = D.rhsData.rhs + sFactor (nC D) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D)) at h
  linarith only [h]

/-- In the fixed-comparison reading, recovering the signed input is
equivalent to the identified-copies inequality on the same datum. -/
theorem fixedIsmReading_comparison_iff :
    -D.qPilot.absLogQ ≤ fixedIsmReading D U ↔ SSIneq D := by
  rw [fixedIsmReading_eq,ss_iff_le_rhs_sub_gap]
  rfl

/-- The full lattice model has strictly more global volume than the
fixed all-level reading on every initial datum, for any unit choices. -/
theorem fixedIsmReading_lt_designated : fixedIsmReading D U < D.rhsData.rhs := by
  rw [fixedIsmReading_eq]
  exact sub_lt_self _ (designated_ind2_gap_pos D)

end Global
end
end MochizukiABC
