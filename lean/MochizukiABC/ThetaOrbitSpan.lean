import MochizukiABC.ThetaHistogram

/-! Compare the evaluated and reference tensor shells before either
holomorphic hull is formed. The integral additive span allows different
orbit representatives for different generators of a tensor lattice. -/

namespace MochizukiABC
open Iut Iut.Wall Iut.WallEquiv Iut.LocalConstruct NumberField
open scoped Pointwise Classical
noncomputable section

section Packet
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {ι : Type} [Fintype ι]
variable (C : ι → Place K)
local notation "T" => Tensor K (RationalPlace.finite p) C
local notation "E" => fun j => completionAt K (finPart K (C j))

private def orbitGenerators (s : ∀ j, E j) : Set T :=
  {x | ∃ z : ∀ j, E j, (∀ j, z j ∈ factorOrbit p (C j) (s j)) ∧
    PiTensorProduct.tprod ℚ_[p] (fun j => factorMk p (C j) (z j)) = x}

private theorem span_orbitGenerators (s : ∀ j, E j) :
    Submodule.span ℤ_[p] (orbitPacket (p := p) C s) = Submodule.span ℤ_[p] (orbitGenerators (p := p) C s) := by
  let N := Submodule.span ℤ_[p] (orbitGenerators (p := p) C s)
  let S := PiTensorProduct.tprod ℚ_[p] fun j => factorMk p (C j) (s j)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨φ,⟨g,hg,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩ := Set.mem_iUnion₂.mp hx
    clear hx
    change PiTensorProduct.congr g (S*b) ∈ N
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨a,rfl⟩ := hb
      have hfac (j) : ∃ z ∈ factorOrbit p (C j) (s j),
          g j (factorMk p (C j) (s j) * a j) = factorMk p (C j) z := by
        obtain ⟨r,hr,har⟩ := (a j).2
        obtain ⟨z,hz⟩ := factorMk_surjective p (C j) (g j (factorMk p (C j) (s j) * a j))
        exact ⟨z,⟨g j,hg j,r,hr,by rw [map_mul,har,hz]⟩,hz.symm⟩
      choose z hz he using hfac
      apply Submodule.subset_span
      refine ⟨z,hz,?_⟩
      dsimp only [S]
      rw [PiTensorProduct.tprod_mul_tprod,PiTensorProduct.congr_tprod]
      exact congrArg (PiTensorProduct.tprod ℚ_[p]) (funext fun j => (he j).symm)
    | zero => simp
    | add b b' _ _ hb hb' => simpa [mul_add] using N.add_mem hb hb'
    | smul r b _ hb =>
      change PiTensorProduct.congr g (S*((r:ℚ_[p]) • b)) ∈ N
      rw [mul_smul_comm,map_smul]
      exact N.smul_mem r hb
  · apply Submodule.span_mono
    rintro _ ⟨z,hz,rfl⟩
    choose g hg a ha hga using hz
    apply Set.mem_iUnion₂.mpr
    refine ⟨PiTensorProduct.congr g,⟨g,hg,rfl⟩,S*PiTensorProduct.tprod ℚ_[p] (fun j => factorMk p (C j) (a j)),?_,?_⟩
    · exact ⟨_,Submodule.subset_span ⟨fun j => ⟨_,a j,ha j,rfl⟩,rfl⟩,rfl⟩
    · dsimp only [S]
      rw [PiTensorProduct.tprod_mul_tprod,PiTensorProduct.congr_tprod]
      exact congrArg (PiTensorProduct.tprod ℚ_[p]) (funext fun j => by simpa using hga j)

/-- The full orbit has the same integral additive span as one rational
prime-power multiple of the raw tensor shell. The individual orbit sets
need only be specified as prime-power multiples of their factor shells. -/
theorem span_orbitPacket_primePower (hc : ∀ j, IsOver K p (C j)) (s : ∀ j, E j) (m : ι → ℤ)
    (hm : ∀ j, factorOrbit p (C j) (s j) =
      ((((p:ℕ):E j)^(m j)) * ·) '' Iut.logShell (E j) p) :
    (Submodule.span ℤ_[p] (orbitPacket (p := p) C s) : Set T) =
      (((p:ℕ):ℚ_[p])^(∑ j, m j)) • tensorLogShell p C := by
  let t (j : ι) := ((p:ℕ):ℚ_[p])^(m j)
  have hprod : ∏ j, t j = ((p:ℕ):ℚ_[p])^(∑ j, m j) := by
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons a S ha ih => rw [Finset.prod_cons,Finset.sum_cons,ih,zpow_add₀ (by exact_mod_cast p.2.ne_zero)]
  have hmap (j : ι) (y : E j) : factorMk p (C j) ((((p:ℕ):E j)^(m j))*y) = t j • factorMk p (C j) y := by
    rw [map_mul,Algebra.smul_def,algebraMap_factor_apply_of_isOver p (C j) (hc j)]
    simp [t,map_zpow₀]
  have hset : orbitGenerators (p := p) C s = (∏ j, t j) • logShellSet p C := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      simp only [hm] at hz
      choose a ha he using hz
      refine ⟨_,⟨fun j => ⟨_,a j,ha j,rfl⟩,rfl⟩,?_⟩
      refine ((PiTensorProduct.tprod ℚ_[p]).map_smul_univ t (fun j => factorMk p (C j) (a j))).symm.trans ?_
      exact congrArg (PiTensorProduct.tprod ℚ_[p]) (funext fun j => (hmap j (a j)).symm.trans (congrArg _ (he j)))
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      choose y hy he using fun j => (a j).2
      refine ⟨fun j => (((p:ℕ):E j)^(m j))*y j,fun j => (hm j).ge ⟨y j,hy j,rfl⟩,?_⟩
      refine Eq.trans ?_ ((PiTensorProduct.tprod ℚ_[p]).map_smul_univ t (fun j => (a j : Factor K p (C j))))
      exact congrArg (PiTensorProduct.tprod ℚ_[p]) (funext fun j => (hmap j _).trans (congrArg (t j • ·) (he j)))
  rw [span_orbitGenerators,hset,hprod,Submodule.span_smul,Submodule.coe_pointwise_smul]
  rfl

/-- Express a shell-preserving p-adic linear comparison of completions on
the corresponding packet factors at places over the same rational prime. -/
theorem factorComparison_of_completion {K' : Type} [Field K'] [NumberField K']
    {v : Place K} {v' : Place K'} (hv : IsOver K p v) (hv' : IsOver K' p v') :
    letI := padicAlgebra hv.residueChar_finPart
    letI := padicAlgebra hv'.residueChar_finPart
    ∀ f : completionAt K (finPart K v) ≃ₗ[ℚ_[p]] completionAt K' (finPart K' v'),
      f '' Iut.logShell _ p = Iut.logShell _ p →
      ∃ g : Factor K p v ≃ₗ[ℚ_[p]] Factor K' p v', g '' factorLogShell p v = factorLogShell p v' ∧
        ∀ z, g (factorMk p v z) = factorMk p v' (f z) := by
  letI := padicAlgebra hv.residueChar_finPart
  letI := padicAlgebra hv'.residueChar_finPart
  intro f hf
  let a := (completionAlgEquivFactor p v hv).toLinearEquiv
  let b := (completionAlgEquivFactor p v' hv').toLinearEquiv
  let g := a.symm.trans (f.trans b)
  have he (z) : g (a z) = b (f z) := by simp [g]
  refine ⟨g,?_,he⟩
  change g '' (a '' Iut.logShell _ p) = b '' Iut.logShell _ p
  rw [← hf,Set.image_image,Set.image_image]
  exact Set.image_congr fun z _ => he z

/-- Tensoring local shell identifications carries the unscaled raw tensor
lattice to the target tensor lattice, even between different fields. -/
theorem congr_image_tensorLogShell {K' : Type} [Field K'] [NumberField K'] (C' : ι → Place K')
    (g : ∀ j, Factor K p (C j) ≃ₗ[ℚ_[p]] Factor K' p (C' j))
    (hg : ∀ j, g j '' factorLogShell p (C j) = factorLogShell p (C' j)) :
    PiTensorProduct.congr g '' tensorLogShell p C = tensorLogShell p C' := by
  let f := (PiTensorProduct.congr g).toLinearMap.restrictScalars ℤ_[p]
  have hgen : f '' logShellSet p C = logShellSet p C' := by
    ext x
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      refine ⟨fun j => ⟨g j (a j),(hg j).le ⟨a j,(a j).2,rfl⟩⟩,?_⟩
      exact (PiTensorProduct.congr_tprod g _).symm
    · rintro ⟨a,rfl⟩
      choose b hb he using fun j => (hg j).ge (a j).2
      refine ⟨_,⟨fun j => ⟨b j,hb j⟩,rfl⟩,?_⟩
      exact (PiTensorProduct.congr_tprod g _).trans (congrArg (PiTensorProduct.tprod ℚ_[p]) (funext he))
  change ((Submodule.span ℤ_[p] (logShellSet p C)).map f : Set (LocalConstruct.Tensor K' (.finite p) C')) = _
  rw [Submodule.map_span,hgen]
  rfl

/-- Principal maximal-order lattices are integral additive submodules, so
replacing a finite region by its additive span preserves the least hull. -/
theorem leastHull_integralSpan (U : Set T) :
    LocalTheory.leastHull (.finite p) C (Submodule.span ℤ_[p] U) = LocalTheory.leastHull (.finite p) C U := by
  have ht (b : T) : ((Submodule.span ℤ_[p] U : Set T) ⊆ b • LocalTheory.integral K (.finite p) C) ↔
      U ⊆ b • LocalTheory.integral K (.finite p) C := by
    let N := (integralClosure ℤ_[p] T).toSubmodule.map ((LinearMap.mulLeft ℚ_[p] b).restrictScalars ℤ_[p])
    change Submodule.span ℤ_[p] U ≤ N ↔ U ⊆ N
    exact Submodule.span_le
  unfold LocalTheory.leastHull
  simp only [ht]

end Packet

section Theta
open Iut.LocalTheory
variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
local notation "L" => InitialThetaData.Lab (nC D) i
variable (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))
local notation "C" => tuple D.placeSect (RationalPlace.finite p) c
local notation "T" => LocalConstruct.Tensor D.Kt (RationalPlace.finite p) C
local notation "Θ" => D.thetaFiniteOn (nC D) i
local notation "W" => tensorLogShell p C

/-- A singleton label has a measured integral scale in the span of the
raw orbit, prior to extending scalars to the maximal tensor order. -/
theorem singletonTheta_span_scale (l : L) :
    ∃ m : ℤ, diagonalThetaLoss D i p (c l) = m ∧
      (Submodule.span ℤ_[p] (Θ {l} p c) : Set T) = (((p:ℕ):ℚ_[p])^m) • W := by
  let e := (i.val+1)^2
  let s := inputFactors D i p c l e
  let hc := tuple_isOver D.placeSect p c
  obtain ⟨m,hm,hset⟩ := diagonalThetaLoss_orbit D i p (c l)
  let n (j : L) := if j = l then m else (0:ℤ)
  have hfac (j : L) : factorOrbit p (C j) (s j) =
      ((((p:ℕ):completionAt D.Kt (finPart D.Kt (C j)))^n j)* ·) ''
        Iut.logShell (completionAt D.Kt (finPart D.Kt (C j))) p := by
    by_cases hj : j = l
    · subst j
      have hs : s l = D.qroot (finPart D.Kt (C l)) ^ e := Function.update_self ..
      rw [hs,show n l = m from if_pos rfl]
      change (fun v : Place D.Kt => factorOrbit p v (D.qroot (finPart D.Kt v)^e) =
        ((((p:ℕ):completionAt D.Kt (finPart D.Kt v))^m)* ·) '' Iut.logShell (completionAt D.Kt (finPart D.Kt v)) p) (C l)
      rw [tuple_finite D.placeSect c l]
      exact hset
    · have hs : s j = 1 := Function.update_of_ne hj ..
      rw [hs,show n j = 0 from if_neg hj,zpow_zero,factorOrbit_one_eq_logShell (hc j)]
      simp
  let labels := Function.update (InitialThetaData.distinguished (nC D)) i l
  have hl : labels i = l := Function.update_self ..
  have hr := thetaFiniteOn_singleton_eq_orbitPacket D i p c labels
  rw [hl] at hr
  refine ⟨m,hm,?_⟩
  rw [hr]
  simpa only [n,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using span_orbitPacket_primePower C hc s n hfac

private theorem scale_subset_of_le {a b : ℤ} (h : a ≤ b) :
    (((p:ℕ):ℚ_[p])^b) • W ⊆ (((p:ℕ):ℚ_[p])^a) • W := by
  let n := (b-a).toNat
  have hab : b = a+(n:ℤ) := by dsimp [n]; omega
  rintro _ ⟨x,hx,rfl⟩
  let k := (p:ℕ)^n
  have hk : k • x ∈ W := (Submodule.span ℤ_[p] (logShellSet p C)).toAddSubgroup.nsmul_mem hx k
  refine ⟨k • x,hk,?_⟩
  change (((p:ℕ):ℚ_[p])^a) • (k • x) = (((p:ℕ):ℚ_[p])^b) • x
  rw [hab,zpow_add₀ (by exact_mod_cast p.2.ne_zero),zpow_natCast,mul_smul]
  congr 1
  rw [← Nat.cast_pow]
  exact (Nat.cast_smul_eq_nsmul ℚ_[p] k x).symm

/-- After pooling all label positions, the raw tensor shells have the same
relative exponent as their holomorphic hulls. This equality of integral
additive spans is established in the original tensor space. -/
theorem literalTheta_span_scale :
    ∃ m : ℤ, literalThetaLoss D i p c = m ∧
      (Submodule.span ℤ_[p] (Θ (InitialThetaData.litLabels _ i) p c) : Set T) =
        (((p:ℕ):ℚ_[p])^m) • W := by
  obtain ⟨l,hl,hmin⟩ := literalThetaLoss_eq_min D i p c
  obtain ⟨m,hm,hS⟩ := singletonTheta_span_scale D i p c l
  refine ⟨m,hl.trans hm,?_⟩
  rw [← hS]
  apply congrArg (fun M : Submodule ℤ_[p] T => (M:Set T))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨φ,hφ,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨j,_,hy⟩ := Set.mem_iUnion₂.mp hy
    have hxj : φ y ∈ Θ {j} p c :=
      Set.mem_iUnion₂.mpr ⟨φ,hφ,y,Set.mem_iUnion₂.mpr ⟨j,rfl,hy⟩,rfl⟩
    obtain ⟨n,hn,hj⟩ := singletonTheta_span_scale D i p c j
    have hmn : m ≤ n := by exact_mod_cast hm ▸ hn ▸ hmin j
    have hbound := scale_subset_of_le D i p c hmn
    rw [← hS,← hj] at hbound
    exact hbound (Submodule.subset_span hxj)
  · exact Submodule.span_mono (D.thetaFiniteOn_mono _ i (Set.subset_univ _) p c)

/-- Transport the raw union and take its integral span in the target. Any
p-adic linear identification carrying the raw tensor shell to the target
reference recovers the same exponent there. -/
theorem literalTheta_target_span {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] (F : T →ₗ[ℚ_[p]] V) (B : Set V) (hB : F '' W = B) :
    ∃ m : ℤ, literalThetaLoss D i p c = m ∧
      (Submodule.span ℤ_[p] (F '' Θ (InitialThetaData.litLabels _ i) p c) : Set V) =
        (((p:ℕ):ℚ_[p])^m) • B := by
  obtain ⟨m,hm,he⟩ := literalTheta_span_scale D i p c
  refine ⟨m,hm,?_⟩
  let f := F.restrictScalars ℤ_[p]
  rw [show F '' Θ (InitialThetaData.litLabels _ i) p c = f '' Θ (InitialThetaData.litLabels _ i) p c from rfl,
    Submodule.span_image,Submodule.map_coe,he,← hB]
  change F '' ((fun x : T => _ • x) '' W) = (fun x : V => _ • x) '' (F '' W)
  rw [Set.image_image,Set.image_image]
  exact Set.image_congr fun x _ => F.map_smul _ x

/-- Form the hull in the target after transporting the raw full-lattice
union through factorwise shell identifications. It is the observed prime
power of the target's own unscaled hull. -/
theorem literalTheta_rehull {K' : Type} [Field K'] [NumberField K'] (C' : L → Place K')
    (g : ∀ j, Factor D.Kt p (C j) ≃ₗ[ℚ_[p]] Factor K' p (C' j))
    (hg : ∀ j, g j '' factorLogShell p (C j) = factorLogShell p (C' j)) :
    ∃ m : ℤ, literalThetaLoss D i p c = m ∧
      leastHull (.finite p) C' (PiTensorProduct.congr g '' Θ (InitialThetaData.litLabels _ i) p c) =
        (((p:ℕ):ℚ_[p])^m) • leastHull (.finite p) C' (tensorLogShell p C') := by
  let f := (PiTensorProduct.congr g).toLinearMap
  obtain ⟨m,hm,he⟩ := literalTheta_target_span D i p c f _ (congr_image_tensorLogShell C C' g hg)
  let q := ((p:ℕ):ℚ_[p])^m
  let T' := LocalConstruct.Tensor K' (.finite p) C'
  let a := algebraMap ℚ_[p] T' q
  have hu : IsUnit a := (isUnit_iff_ne_zero.mpr (zpow_ne_zero m (by exact_mod_cast p.2.ne_zero) :
    ((p:ℕ):ℚ_[p])^m ≠ 0)).map _
  have hs (S : Set T') : q • S = a • S := Set.image_congr fun x _ => Algebra.smul_def q x
  refine ⟨m,hm,?_⟩
  change leastHull (.finite p) C' (f '' _) = q • _
  rw [← leastHull_integralSpan C' (f '' _),he,← show q = ((p:ℕ):ℚ_[p])^m from rfl,hs,hs,
    leastHull_units_smul hu (shell_admissible (K := K') p C')]

/-- Pooling any nonempty family of shell identifications into a fixed
target before taking its hull gives the same result as a single comparison. -/
theorem literalTheta_rehull_union {K' : Type} [Field K'] [NumberField K'] (C' : L → Place K')
    {J : Type*} [Nonempty J]
    (g : J → ∀ j, Factor D.Kt p (C j) ≃ₗ[ℚ_[p]] Factor K' p (C' j))
    (hg : ∀ a j, g a j '' factorLogShell p (C j) = factorLogShell p (C' j)) :
    ∃ m : ℤ, literalThetaLoss D i p c = m ∧
      leastHull (.finite p) C' (⋃ a, PiTensorProduct.congr (g a) '' Θ (InitialThetaData.litLabels _ i) p c) =
        (((p:ℕ):ℚ_[p])^m) • leastHull (.finite p) C' (tensorLogShell p C') := by
  let U (a : J) := PiTensorProduct.congr (g a) '' Θ (InitialThetaData.litLabels _ i) p c
  let a₀ : J := Classical.choice inferInstance
  obtain ⟨m,hm,he⟩ := literalTheta_rehull D i p c C' (g a₀) (hg a₀)
  refine ⟨m,hm,?_⟩
  have hs (a : J) : (Submodule.span ℤ_[p] (U a) : Set (LocalConstruct.Tensor K' (.finite p) C')) =
      (((p:ℕ):ℚ_[p])^m) • tensorLogShell p C' := by
    obtain ⟨n,hn,h⟩ := literalTheta_target_span D i p c (PiTensorProduct.congr (g a)).toLinearMap _
      (congr_image_tensorLogShell C C' (g a) (hg a))
    have hnm : n = m := by exact_mod_cast hn.symm.trans hm
    exact hnm ▸ h
  have hu (a : J) : Submodule.span ℤ_[p] (U a) = Submodule.span ℤ_[p] (U a₀) :=
    SetLike.coe_injective ((hs a).trans (hs a₀).symm)
  have hU : Submodule.span ℤ_[p] (⋃ a, U a) = Submodule.span ℤ_[p] (U a₀) := by
    rw [Submodule.span_iUnion]
    simp only [hu,iSup_const]
  change leastHull (.finite p) C' (⋃ a, U a) = _
  rw [← leastHull_integralSpan C',hU,leastHull_integralSpan]
  exact he

local notation "U" => Θ (InitialThetaData.litLabels _ i) p c

/-- The all-label raw region before any lattice automorphism is applied. -/
def thetaBeforeInd2 : Set T := ⋃ l : L, D.scaleEltAt (nC D) i p c l • W

theorem thetaBeforeInd2_subset : thetaBeforeInd2 D i p c ⊆ U := by
  rintro x hx
  obtain ⟨l,hl⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion₂.mpr ⟨id,id_mem_indAut D.Kt _ _,x,Set.mem_iUnion₂.mpr ⟨l,Set.mem_univ _,hl⟩,rfl⟩

/-- Each scalar-shell containment test is invariant under saturation by (Ind2).
It gives the same answer on any region between the original label union
and its full saturation. -/
theorem thetaBeforeInd2_test (X : Set T) (hlo : thetaBeforeInd2 D i p c ⊆ X)
    (hhi : X ⊆ U) (t : ℚ_[p]) : X ⊆ t • W ↔ U ⊆ t • W := by
  refine ⟨?_,fun h => hhi.trans h⟩
  intro hx z hz
  obtain ⟨φ,hφ,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨l,_,hy⟩ := Set.mem_iUnion₂.mp hy
  have hy' : y ∈ thetaBeforeInd2 D i p c := Set.mem_iUnion.mpr ⟨l,hy⟩
  exact (image_smul_tensorLogShell (tensorAut_subset_latticeAut p C hφ) t).le
    ⟨y,hx (hlo hy'),rfl⟩

private theorem primeScale_as_unit (m : ℤ) (S : Set T) :
    (((p:ℕ):ℚ_[p])^m) • S = ((primeUnit p C ^ m : Tˣ) : T) • S := by
  let l := InitialThetaData.distinguished (nC D) i
  have hscalar : algebraMap ℚ_[p] T (((p:ℕ):ℚ_[p])^m) = ((primeUnit p C ^ m : Tˣ) : T) := by
    rw [← incl_padicEmb (tuple_isOver D.placeSect p c) l, map_zpow₀, map_natCast]
    exact incl_natCast_prime_zpow _ _ _ _
  exact Set.image_congr fun x _ => (Algebra.smul_def _ x).trans (congrArg (· * x) hscalar)

private theorem primeScale_volume (m : ℤ) :
    LocalConstruct.componentVol (.finite p) C ((((p:ℕ):ℚ_[p])^m) • W) =
      -(m:ℝ)*Real.log p + LocalConstruct.componentVol (.finite p) C W := by
  let u := primeUnit p C ^ m
  have hs := shell_admissible (K := D.Kt) p C
  rw [primeScale_as_unit,LocalConstruct.componentVol_units_smul u.isUnit
    (admissible_haar_pos hs) (admissible_haar_lt_top hs)]
  congr 1
  change LocalConstruct.componentVol (.finite p) C ((u:T) • LocalConstruct.integral p C) = _
  rw [componentVol_units_smul_integral,show u = primeUnit p C ^ m from rfl,
    log_unitModulus_zpow, log_unitModulus_primeUnit (tuple_isOver D.placeSect p c)]
  have hd : (0:ℝ) < Module.finrank ℚ_[p] T := by exact_mod_cast finrank_tensor_finite_pos p (tuple_isOver D.placeSect p c)
  change (m:ℝ)*(-(Module.finrank ℚ_[p] T:ℝ)*Real.log p)/(Module.finrank ℚ_[p] T:ℝ) = _
  rw [div_eq_iff hd.ne']
  ring

/-- The pooled loss is the greatest exponent of a reference shell containing
the raw region, even when only the original representative at each label
is retained. -/
theorem thetaBeforeInd2_threshold (X : Set T) (hlo : thetaBeforeInd2 D i p c ⊆ X)
    (hhi : X ⊆ U) (t : ℤ) :
    X ⊆ (((p:ℕ):ℚ_[p])^t) • W ↔ (t:ℝ) ≤ literalThetaLoss D i p c := by
  obtain ⟨m,hm,he⟩ := literalTheta_span_scale D i p c
  rw [thetaBeforeInd2_test D i p c X hlo hhi,hm]
  let N := (((p:ℕ):ℚ_[p])^t) • (Submodule.span ℤ_[p] (logShellSet p C))
  have hN : (N : Set T) = (((p:ℕ):ℚ_[p])^t) • W := rfl
  have hs : U ⊆ (N : Set T) ↔ Submodule.span ℤ_[p] U ≤ N := Submodule.span_le.symm
  rw [← hN, hs]
  change ((Submodule.span ℤ_[p] U : Set T) ⊆ (N : Set T)) ↔ _
  rw [he,hN]
  constructor
  · intro h
    have hadm (n : ℤ) : (((p:ℕ):ℚ_[p])^n) • W ∈ LocalTheory.admissible D.Kt (.finite p) C := by
      rw [primeScale_as_unit]
      exact units_smul_mem_admissible (primeUnit p C ^ n).isUnit (shell_admissible p C)
    have hv := componentVol_le_of_subset h (admissible_haar_pos (hadm m)) (admissible_haar_lt_top (hadm t))
    rw [primeScale_volume,primeScale_volume] at hv
    have hp := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast p.2.one_lt)
    nlinarith
  · intro h
    exact scale_subset_of_le D i p c (by exact_mod_cast h)

/-- The same test on the target works when each label has its own nonempty
family of allowed comparisons. The observer needs only the pooled raw
image and the common target reference shell. -/
theorem transportedTheta_threshold {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (B : Set V) {J : L → Type*} [∀ l, Nonempty (J l)]
    (F : (l : L) → J l → T ≃ₗ[ℚ_[p]] V) (hB : ∀ l j, F l j '' W = B) (t : ℤ) :
    (⋃ l, ⋃ j, F l j '' (D.scaleEltAt (nC D) i p c l • W)) ⊆ (((p:ℕ):ℚ_[p])^t) • B ↔
      (t:ℝ) ≤ literalThetaLoss D i p c := by
  let r := ((p:ℕ):ℚ_[p])^t
  have hscale (l : L) (j : J l) : F l j '' (r • W) = r • B := by
    rw [← hB l j]
    change (F l j) '' ((fun x : T => r • x) '' W) = (fun x : V => r • x) '' (F l j '' W)
    rw [Set.image_image,Set.image_image]
    exact Set.image_congr fun x _ => (F l j).map_smul r x
  have htest (l : L) (j : J l) (X : Set T) : F l j '' X ⊆ r • B ↔ X ⊆ r • W := by
    rw [← hscale l j]
    exact Set.image_subset_image_iff (F l j).injective
  rw [← thetaBeforeInd2_threshold D i p c _ (Set.Subset.refl _) (thetaBeforeInd2_subset D i p c)]
  change (⋃ l, ⋃ j, F l j '' _) ⊆ r • B ↔ (⋃ l, _) ⊆ r • W
  simp only [Set.iUnion_subset_iff,htest,forall_const]

end Theta
end
end MochizukiABC
