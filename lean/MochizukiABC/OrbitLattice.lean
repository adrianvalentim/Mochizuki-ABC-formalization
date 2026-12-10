import MochizukiABC.FactorOrbit
import MochizukiABC.Indeterminacy
import Iut.Reconstruction.Local.LogVolume
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.Transvection.Basic

/-! # The integral lattice of the local (Ind2) orbit

The factor automorphisms in the repository's designated model preserve the
actual logarithmic shell. Coordinates integral on this shell allow its full
lattice automorphism group to be tested before forming the tensor packet. -/

namespace MochizukiABC

open Iut Iut.LocalConstruct NumberField Module
open scoped Valued Topology Pointwise

noncomputable section

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (w : FinitePlace K)
local notation "E" => completionAt K w

/-- An adapted rational p-adic basis exists for the actual local log-shell,
including at wildly ramified places. -/
theorem exists_logShell_basis (hw : residueChar w = p) :
    letI := padicAlgebra hw
    ∃ (n : ℕ) (b : Basis (Fin n) ℚ_[p] E), ∀ y : E,
      y ∈ Iut.logShell E p ↔ ∀ i, ‖b.repr y i‖ ≤ 1 := by
  classical
  letI := padicAlgebra hw
  letI : Algebra ℤ_[p] E :=
    ((padicEmb hw).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  haveI : IsScalarTower ℤ_[p] ℚ_[p] E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := finite_padicAlgebra hw
  haveI : ContinuousSMul ℚ_[p] E := continuousSMul_of_algebraMap _ _ (continuous_padicEmb hw)
  have hpk := norm_natCast_lt_one_completion hw
  let G : AddSubgroup E := Reconstruction.logShellSub p.property hpk
  have hG : (G : Set E) = Iut.logShell E p := Reconstruction.coe_logShellSub _ _
  have hop : IsOpen (G : Set E) := AddSubgroup.isOpen_mono
    (Reconstruction.integersSub_le p.property hpk) Reconstruction.isOpen_integersSub
  have hcl := AddSubgroup.isClosed_of_isOpen G hop
  let L : Submodule ℤ_[p] E := {
    __ := G
    smul_mem' := by
      intro a y hy
      have hc : Continuous (fun t : ℤ_[p] => padicEmb hw (t : ℚ_[p]) * y) :=
        ((continuous_padicEmb hw).comp continuous_subtype_val).mul continuous_const
      change padicEmb hw (a : ℚ_[p]) * y ∈ G
      refine PadicInt.denseRange_intCast.induction_on a (p := fun t : ℤ_[p] => padicEmb hw (t : ℚ_[p]) * y ∈ G) (hcl.preimage hc) ?_
      intro z
      rw [PadicInt.coe_intCast,map_intCast,← zsmul_eq_mul]
      exact G.zsmul_mem hy z }
  have hL : (L : Set E) = Iut.logShell E p := hG
  let b₀ := Module.finBasis ℚ_[p] E
  have hcpt := isCompact_closure_logShell p.property hpk
  have hc : Continuous b₀.equivFun := b₀.equivFun.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨B,hB⟩ := hcpt.exists_bound_of_continuousOn hc.continuousOn
  have hp0 : ‖((p : ℕ) : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (|B| + 1)⁻¹) hp0
  let t := ((p : ℕ) : ℚ_[p]) ^ j
  have ht : t ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
  have hbound (y : L) (i) : ‖t * b₀.repr y.val i‖ ≤ 1 := by
    have h := hB y.val (subset_closure (show y.val ∈ Iut.logShell E p from hL ▸ y.property))
    have hi := (norm_le_pi_norm (b₀.equivFun y.val) i).trans h
    change ‖b₀.repr y.val i‖ ≤ B at hi
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (hi.trans (le_abs_self B)) (norm_nonneg t)).trans
    have ht' : ‖t‖ * (|B|+1) < 1 := (lt_div_iff₀ (by positivity)).mp (by simpa only [one_div,t,norm_pow] using hj)
    nlinarith [norm_nonneg t]
  let f : L →ₗ[ℤ_[p]] (Fin (Module.finrank ℚ_[p] E) → ℤ_[p]) := {
    toFun := fun y i => ⟨t * b₀.repr y.val i,hbound y i⟩
    map_add' := by intro a b; ext i; change t * b₀.repr (a.val+b.val) i = t * b₀.repr a.val i + t * b₀.repr b.val i; simp [mul_add]
    map_smul' := by
      intro r y
      funext i
      apply Subtype.ext
      change t * b₀.repr ((r : ℚ_[p]) • y.val) i = (r : ℚ_[p]) * (t * b₀.repr y.val i)
      simp [mul_left_comm] }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply b₀.repr.injective
    ext i
    exact mul_left_cancel₀ ht (congrArg (fun z => ((z i : ℤ_[p]) : ℚ_[p])) h)
  haveI : Module.Finite ℤ_[p] L := Module.Finite.of_injective f hf
  haveI : Submodule.IsLattice ℚ_[p] L := by
    refine ⟨Module.Finite.iff_fg.mp inferInstance,top_unique fun y _ => ?_⟩
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (‖y‖+1)⁻¹) hpk
    let z := ((p : ℕ) : ℚ_[p]) ^ k
    have hz : z ≠ 0 := pow_ne_zero _ (by exact_mod_cast p.property.ne_zero)
    have hscaled : z • y ∈ L := by
      apply (show Iut.logShell E p ⊆ (L : Set E) from hL.ge)
      apply closedBall_subset_logShell p.property hpk
      rw [Metric.mem_closedBall,dist_zero_right,Algebra.smul_def]
      change ‖padicEmb hw (((p : ℕ) : ℚ_[p])^k) * y‖ ≤ 1
      rw [map_pow,map_natCast,norm_mul,norm_pow]
      have h : ‖((p : ℕ) : E)‖ ^ k * (‖y‖+1) < 1 := (lt_div_iff₀ (by positivity)).mp (by simpa only [one_div] using hk)
      nlinarith [pow_nonneg (norm_nonneg ((p : ℕ) : E)) k]
    have hm := (Submodule.span ℚ_[p] (L : Set E)).smul_mem z⁻¹ (Submodule.subset_span hscaled)
    simpa only [smul_smul,inv_mul_cancel₀ hz,one_smul] using hm
  haveI : Module.IsTorsionFree ℤ_[p] E :=
    Module.IsTorsionFree.comap (S := ℚ_[p]) (algebraMap ℤ_[p] ℚ_[p])
      (fun r hr => by
        rw [isRegular_iff_ne_zero] at hr ⊢
        exact (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[p] ℚ_[p])).mpr hr)
      (fun r y => algebraMap_smul ℚ_[p] r y)
  obtain ⟨n,B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := L)
  let b := B.extendOfIsLattice ℚ_[p]
  refine ⟨n,b,fun y => ?_⟩
  rw [← hL]
  constructor
  · intro hy i
    let v : L := ⟨y,hy⟩
    have he : b.equivFun.symm (fun j => ((B.repr v j : ℤ_[p]) : ℚ_[p])) = y := by
      rw [b.equivFun_symm_apply]
      calc _ = ((∑ j, B.repr v j • B j : L) : E) := by
                  rw [Submodule.coe_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [show b j = ((B j : L) : E) from B.extendOfIsLattice_apply ℚ_[p] j]
                  rfl
           _ = y := congrArg (fun z : L => (z : E)) (B.sum_repr v)
    change ‖b.equivFun y i‖ ≤ 1
    rw [← he,LinearEquiv.apply_symm_apply]
    exact PadicInt.norm_le_one _
  · intro hy
    rw [← b.sum_repr y]
    apply L.sum_mem
    intro j _
    let c : ℤ_[p] := ⟨b.repr y j,hy j⟩
    rw [show b j = ((B j : L) : E) from B.extendOfIsLattice_apply ℚ_[p] j]
    exact L.smul_mem c (B j).property

section Coordinates
variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] {n : ℕ}
  (b : Basis (Fin n) ℚ_[p] V)

private def coordBall : Set V := {y | ∀ i, ‖b.repr y i‖ ≤ 1}

private theorem coordBall_basis (j) : b j ∈ coordBall b := by
  classical
  intro i
  simp only [Basis.repr_self,Finsupp.single_apply]
  split <;> simp

private theorem coordBall_smul {a : ℚ_[p]} (ha : ‖a‖ ≤ 1) {y : V} (hy : y ∈ coordBall b) :
    a • y ∈ coordBall b := by
  intro i
  simpa [norm_mul] using mul_le_one₀ ha (norm_nonneg _) (hy i)

private theorem coordBall_sub {x y : V} (hx : x ∈ coordBall b) (hy : y ∈ coordBall b) :
    x - y ∈ coordBall b := by
  intro i
  simpa [sub_eq_add_neg] using (IsUltrametricDist.norm_add_le_max (b.repr x i) (-b.repr y i)).trans
    (max_le (hx i) (by simpa using hy i))

private theorem coordBall_of_columns (A : V →ₗ[ℚ_[p]] V)
    (h : ∀ j, A (b j) ∈ coordBall b) {y} (hy : y ∈ coordBall b) : A y ∈ coordBall b := by
  intro i
  change ‖b.coord i (A y)‖ ≤ 1
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro j _
  rw [norm_mul]
  exact mul_le_one₀ (hy j) (norm_nonneg _) (h j i)

private theorem image_eq_of_both (g : V ≃ₗ[ℚ_[p]] V) {W : Set V}
    (hg : ∀ y ∈ W, g y ∈ W) (hs : ∀ y ∈ W, g.symm y ∈ W) : g '' W = W :=
  Set.Subset.antisymm (Set.image_subset_iff.mpr hg) (fun y hy => ⟨_,hs y hy,g.apply_symm_apply y⟩)

/-- Move an integral vector with a unit pivot (normalized to 1) to a basis vector. -/
private theorem pivot_equiv (i) {u : V} (hu : u ∈ coordBall b) (hi : b.repr u i = 1) :
    ∃ g : V ≃ₗ[ℚ_[p]] V, g '' coordBall b = coordBall b ∧ g (b i) = u := by
  classical
  have hb : b.coord i (b i) = 1 := by simp [Basis.coord_apply]
  have h : b.coord i (u - b i) = 0 := by rw [map_sub,hb,Basis.coord_apply,hi,sub_self]
  let g := LinearEquiv.transvection h
  refine ⟨g,image_eq_of_both g ?_ ?_,?_⟩
  · intro y hy
    change y + b.coord i y • (u - b i) ∈ coordBall b
    rw [← sub_neg_eq_add,← smul_neg,neg_sub]
    exact coordBall_sub b hy (coordBall_smul b (hy i) (coordBall_sub b (coordBall_basis b i) hu))
  · intro y hy
    change y + b.coord i y • -(u - b i) ∈ coordBall b
    rw [smul_neg,← sub_eq_add_neg]
    exact coordBall_sub b hy (coordBall_smul b (hy i) (coordBall_sub b hu (coordBall_basis b i)))
  · change b i + b.coord i (b i) • (u - b i) = u
    rw [hb,one_smul,add_sub_cancel]

private theorem swap_preserves (i j) :
    (b.equiv b (Equiv.swap i j)) '' coordBall b = coordBall b := by
  apply image_eq_of_both
  · exact fun _ hy => coordBall_of_columns b _ (fun k => by
      simpa only [LinearEquiv.coe_coe,Basis.equiv_apply] using coordBall_basis b (Equiv.swap i j k)) hy
  · exact fun _ hy => coordBall_of_columns b _ (fun k => by
      simpa only [LinearEquiv.coe_coe,Basis.equiv_symm,Basis.equiv_apply] using
        coordBall_basis b ((Equiv.swap i j).symm k)) hy

private theorem normalize_mem {y : V} {i} (hi : b.repr y i ≠ 0)
    (h : ∀ j, ‖b.repr y j‖ ≤ ‖b.repr y i‖) : (b.repr y i)⁻¹ • y ∈ coordBall b := by
  intro j
  simpa [norm_mul, norm_inv, ← div_eq_inv_mul, div_le_one (norm_pos_iff.mpr hi)] using h j

/-- Under all integral lattice automorphisms, the image of a lattice by an
injective endomorphism fills the homothetic lattice determined by its largest
matrix coefficient in an adapted basis. -/
private theorem coordBall_orbit [Nontrivial V] (A : V →ₗ[ℚ_[p]] V) (hA : Function.Injective A) :
    ∃ t : ℚ_[p], t ≠ 0 ∧ {z | ∃ g : V ≃ₗ[ℚ_[p]] V, g '' coordBall b = coordBall b ∧
      ∃ y ∈ coordBall b, g (A y) = z} = t • coordBall b := by
  classical
  haveI := b.index_nonempty
  obtain ⟨⟨i,j⟩,_,hmax⟩ := Finset.univ.exists_max_image
    (fun k : Fin n × Fin n => ‖b.repr (A (b k.2)) k.1‖) Finset.univ_nonempty
  let t := b.repr (A (b j)) i
  have hbound (v k : Fin n) : ‖b.repr (A (b v)) k‖ ≤ ‖t‖ := hmax (k,v) (Finset.mem_univ _)
  have ht : t ≠ 0 := by
    intro ht
    have hz : b.repr (A (b j)) = 0 := by
      ext k
      simpa [ht] using hbound j k
    exact b.ne_zero j (hA ((b.repr.map_eq_zero_iff.mp hz).trans (map_zero A).symm))
  let u := t⁻¹ • A (b j)
  have hu : u ∈ coordBall b := normalize_mem b ht (hbound j)
  have hui : b.repr u i = 1 := by
    simpa only [u,map_smul,Finsupp.smul_apply,smul_eq_mul] using inv_mul_cancel₀ ht
  obtain ⟨g,hg,hgu⟩ := pivot_equiv b i hu hui
  refine ⟨t,ht,Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨f,hf,y,hy,rfl⟩
    have hcol (k) : (t⁻¹ • A) (b k) ∈ coordBall b := by
      intro l
      change ‖b.repr (t⁻¹ • A (b k)) l‖ ≤ 1
      simpa [norm_mul,norm_inv,← div_eq_inv_mul,div_le_one (norm_pos_iff.mpr ht)] using hbound k l
    have hz := coordBall_of_columns b (t⁻¹ • A) hcol hy
    refine ⟨f (t⁻¹ • A y), hf.le ⟨_,hz,rfl⟩,?_⟩
    simp [smul_smul,ht]
  · rintro _ ⟨z,hz,rfl⟩
    by_cases hz0 : z = 0
    · exact ⟨LinearEquiv.refl _ _,Set.image_id _,0,fun i => by simp,by simp [hz0]⟩
    obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image (fun l => ‖b.repr z l‖) Finset.univ_nonempty
    let c := b.repr z k
    have hc : c ≠ 0 := by
      intro hc
      apply hz0
      apply b.repr.map_eq_zero_iff.mp
      ext l
      simpa using (show ‖b.repr z l‖ ≤ 0 by
        simpa [show b.repr z k = 0 from hc] using hk l (Finset.mem_univ l))
    obtain ⟨f,hf,hfz⟩ := pivot_equiv b k (normalize_mem b hc fun l => hk l (Finset.mem_univ l))
      (show b.repr (c⁻¹ • z) k = 1 by
        simpa only [map_smul,Finsupp.smul_apply,smul_eq_mul] using inv_mul_cancel₀ hc)
    let σ := b.equiv b (Equiv.swap i k)
    let e := g.symm.trans (σ.trans f)
    have hgs : g.symm '' coordBall b = coordBall b := by
      conv_lhs => rw [← hg]
      exact g.toEquiv.symm_image_image _
    have he : e '' coordBall b = coordBall b := by
      change (f ∘ σ ∘ g.symm) '' coordBall b = coordBall b
      rw [Set.image_comp,Set.image_comp,hgs,show σ '' coordBall b = _ from swap_preserves b i k,hf]
    have heu : e u = c⁻¹ • z := by
      change f (σ (g.symm u)) = _
      rw [← hgu,g.symm_apply_apply]
      simpa only [σ,Basis.equiv_apply,Equiv.swap_apply_left] using hfz
    refine ⟨e,he,c • b j,coordBall_smul b (hz k) (coordBall_basis b j),?_⟩
    have hAj : A (b j) = t • u := by simp [u,smul_smul,ht]
    rw [map_smul,hAj,map_smul,map_smul,heu,smul_comm c t,smul_smul,smul_smul,mul_assoc,mul_inv_cancel₀ hc,mul_one]

end Coordinates
private theorem smul_coordBall_eq {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    {n : ℕ} (b : Basis (Fin n) ℚ_[p] V) {a c : ℚ_[p]} (ha : a ≠ 0) (hc : c ≠ 0)
    (h : ‖a‖ = ‖c‖) : a • coordBall b = c • coordBall b := by
  have hsub (a c : ℚ_[p]) (hc : c ≠ 0) (h : ‖a‖ = ‖c‖) : a • coordBall b ⊆ c • coordBall b := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨(a/c) • y,coordBall_smul b (by rw [norm_div,h,div_self (norm_pos_iff.mpr hc).ne']) hy,?_⟩
    change c • (a/c) • y = a • y
    rw [smul_smul]; congr 1; field_simp
  exact Set.Subset.antisymm (hsub a c hc h) (hsub c a ha h.symm)

/-- The full lattice automorphism group in the designated model saturates a
nonzero multiple of the actual shell to an integral p-power multiple of that
shell, already as a set in the completion before taking hulls. -/
theorem factorOrbit_eq_primePower_shell (hw : residueChar w = p) {x : E} (hx : x ≠ 0) :
    ∃ m : ℤ, factorOrbit p (.finite w) x = ((((p : ℕ) : E)^m) * ·) '' Iut.logShell E p := by
  classical
  letI := padicAlgebra hw
  have hv : IsOver K p (.finite w) := ⟨w,rfl,hw⟩
  letI := padicAlgebra hv.residueChar_finPart
  let f : E ≃ₗ[ℚ_[p]] Factor K p (.finite w) := (completionAlgEquivFactor p (.finite w) hv).toLinearEquiv
  have hmk (z : E) : f z = factorMk p (.finite w) z := rfl
  let W := Iut.logShell E p
  have hW : f '' W = factorLogShell p (.finite w) := rfl
  let A := LinearMap.mulLeft ℚ_[p] x
  have hA : Function.Injective A := fun _ _ h => mul_left_cancel₀ hx h
  obtain ⟨n,b,hb⟩ := exists_logShell_basis w hw
  have hB : W = coordBall b := Set.ext hb
  obtain ⟨t,ht,horb⟩ := coordBall_orbit b A hA
  rw [← hB] at horb
  let m := t.valuation
  let c := ((p : ℕ) : ℚ_[p])^m
  have hc : c ≠ 0 := zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have htc : ‖t‖ = ‖c‖ := by rw [Padic.norm_eq_zpow_neg_valuation ht]; simp [c,m]
  have heq := smul_coordBall_eq b ht hc htc
  rw [← hB] at heq
  have hmul (y : E) : c • y = ((p : ℕ) : E)^m * y := by
    rw [Algebra.smul_def]
    simp only [c,map_zpow₀,map_natCast]
  refine ⟨m,?_⟩
  suffices h : factorOrbit p (.finite w) x =
      {z | ∃ g : E ≃ₗ[ℚ_[p]] E, g '' W = W ∧ ∃ y ∈ W, g (A y) = z} by
    rw [h,horb,heq]
    exact Set.image_congr fun y _ => hmul y
  ext z
  constructor
  · rintro ⟨g,hg,y,hy,hyz⟩
    let e := f.trans (g.trans f.symm)
    refine ⟨e,?_,y,hy,f.injective ?_⟩
    · change (f.symm ∘ g ∘ f) '' W = W
      rw [Set.image_comp,Set.image_comp,hW,
        show g '' factorLogShell p (.finite w) = _ from hg,← hW]
      exact f.toEquiv.symm_image_image _
    · change E at y z
      change f (f.symm (g (f (x * y)))) = f z
      rw [f.apply_symm_apply]
      exact hyz
  · rintro ⟨g,hg,y,hy,hyz⟩
    let e := f.symm.trans (g.trans f)
    refine ⟨e,?_,y,hy,?_⟩
    · change (f ∘ g ∘ f.symm) '' factorLogShell p (.finite w) = _
      rw [Set.image_comp,Set.image_comp,← hW,
        show f.symm '' (f '' W) = W from f.toEquiv.symm_image_image W,hg]
    · change f (g (f.symm (f (x*y)))) = f z
      rw [f.symm_apply_apply]
      exact congrArg f hyz

/-- The local gain is the order of the multiplier minus the integral
exponent of its saturated orbit, in units of log p. -/
theorem factorOrbit_with_gain (hw : residueChar w = p) {x : E} (hx : x ≠ 0) :
    ∃ m : ℤ, factorOrbit p (.finite w) x = ((((p:ℕ):E)^m) * ·) '' Iut.logShell E p ∧
      m ≤ ⌊ordp K w x⌋ ∧ placeOrbitGain p w x = (ordp K w x - m) * Real.log p := by
  have hv : IsOver K p (.finite w) := ⟨w,rfl,hw⟩
  obtain ⟨m,hm⟩ := factorOrbit_eq_primePower_shell w hw hx
  obtain ⟨y,hy,hy0,hymax⟩ := exists_largest_factorOrbit hv (s := 1) one_ne_zero
  change E at y
  have hyord := (orbitRadius_one hv).symm.trans (orbitRadius_eq hy hy0 hymax)
  rw [factorOrbit_one_eq_logShell hv] at hy hymax
  let P := ((p : ℕ) : E)^m
  have hP : P ≠ 0 := zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)
  have hPm : ordp K w P = m := by
    simpa only [P,← hw] using ordp_zpow_residueChar w m
  have hPy : P*y ∈ factorOrbit p (.finite w) x := hm.ge ⟨y,hy,rfl⟩
  have hmax (z : E) (hz : z ∈ factorOrbit p (.finite w) x) : ‖z‖ ≤ ‖P*y‖ := by
    obtain ⟨u,hu,rfl⟩ := hm.le hz
    change ‖P*u‖ ≤ ‖P*y‖
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hymax u hu) (norm_nonneg _)
  have hxy : x*y ∈ factorOrbit p (.finite w) x :=
    ⟨LinearEquiv.refl _ _,Set.image_id _,y,hy,rfl⟩
  have h := hmax (x*y) hxy
  rw [norm_mul,norm_mul] at h
  have hl := Real.log_le_log (norm_pos_iff.mpr hx) (le_of_mul_le_mul_right h (norm_pos_iff.mpr hy0))
  have ho : ordp K w P ≤ ordp K w x := div_le_div_of_nonneg_right (neg_le_neg hl)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  rw [hPm] at ho
  refine ⟨m,hm,Int.le_floor.mpr ho,?_⟩
  rw [placeOrbitGain,orbitRadius_eq hPy (show P*y ≠ (0 : E) from mul_ne_zero hP hy0) hmax]
  change (-ordp K w (P*y) - logShellRadius w p + ordp K w x) * _ = _
  change logShellRadius w p = -ordp K w y at hyord
  rw [LocalConstruct.ordp_mul w _ _ hP hy0,hPm,hyord]
  ring

theorem placeOrbitGain_eq_order_sub_int (hw : residueChar w = p) {x : E} (hx : x ≠ 0) :
    ∃ m : ℤ, m ≤ ⌊ordp K w x⌋ ∧
      placeOrbitGain p w x = (ordp K w x - m) * Real.log p := by
  obtain ⟨m, _, hm, hg⟩ := factorOrbit_with_gain w hw hx
  exact ⟨m, hm, hg⟩

theorem fract_le_placeOrbitGain (hw : residueChar w = p) {x : E} (hx : x ≠ 0) :
    Int.fract (ordp K w x) * Real.log p ≤ placeOrbitGain p w x := by
  obtain ⟨m,hm,h⟩ := placeOrbitGain_eq_order_sub_int w hw hx
  rw [h,Int.fract]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hm) _) (Real.log_natCast_nonneg _)

open Iut.Wall Iut.WallEquiv Iut.LocalTheory

/-- If e ≤ p−2, rounding the order to the integer below it accounts for the
entire finite packet gain in the full lattice model. -/
theorem ind2Term_eq_fract (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
    ramIdx D.Kt w ≤ (p : ℕ) - 2 →
      ind2Term D i p c = Int.fract (thetaOrder D i w) * Real.log p := by
  intro w he
  refine (ind2Term_le_fract D i p c he).antisymm ?_
  rw [ind2Term_eq_placeOrbitGain]
  exact fract_le_placeOrbitGain w (residueChar_sectPlace D.placeSect _)
    (pow_ne_zero _ (D.qroot_ne_zero w))

end
end MochizukiABC
