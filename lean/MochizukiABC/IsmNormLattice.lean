import MochizukiABC.MarkedOrbitGain
import Iut.Reconstruction.Local.LogShellGalois
import Iut.Reconstruction.Local.LogVolume
import LocalClassFieldTheory.Reciprocity.ExistenceTheorem
import LocalClassFieldTheory.Reciprocity.LevelMap

/-! # Norms of local units and the all-level Ism action

IUT II, Example 1.8(iv) requires lattice preservation at every finite
level. The norm-subgroup argument in Proposition 3.3 of the discussion
draft *Template Bounds and Recovery Obligations for IUT III, Corollary
3.12* gives a way to test that stronger requirement. -/

namespace MochizukiABC

open PadicField Iut.Reconstruction IntermediateField
noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] K Ω]
  [IsAlgClosed Ω]

/-- Every finite-index subgroup of the units of a p-adic field is exactly
the set of unit norms from a finite abelian extension. -/
theorem exists_unit_norm_extension (U : Subgroup (unitGroup p K)) (hU : U.index ≠ 0) :
    ∃ L : AbFin K Ω, ∀ a : unitGroup p K, a ∈ U ↔
      ∃ y : unitGroup p L.1, Algebra.norm K (((y : L.1ˣ) : L.1)) = ((a : Kˣ) : K) := by
  have hM : e p K K = Module.finrank K K := by
    have h := e_mul_f (p := p) (K := K) (L := K)
    rw [Module.finrank_self] at h ⊢
    exact Nat.eq_one_of_dvd_one ⟨_,h.symm⟩
  let φ := unitPart (p := p) (K := K) (M := K) hM
  have hφ (a : unitGroup p K) : φ (a : Kˣ) = a := by
    apply Subtype.ext
    rw [show (φ (a : Kˣ) : Kˣ) = _ from unitPart_apply hM _,
      (nrm_eq_one_iff_v_eq_zero (Units.ne_zero _)).mp (mem_unitGroup.mp a.property)]
    simp
  obtain ⟨L,hL⟩ := existence (p := p) (Ω := Ω) (U.comap φ)
    (by rwa [Subgroup.index_comap_of_surjective _ (fun a => ⟨_,hφ a⟩)])
  refine ⟨L,fun a => ?_⟩
  have hmem : a ∈ U ↔ (a : Kˣ) ∈ normGroup K L.1 := by
    rw [hL,Subgroup.mem_comap,hφ]
  rw [hmem,mem_normGroup_iff]
  constructor
  · rintro ⟨y,hy⟩
    haveI : FiniteDimensional ℚ_[p] L.1 := Module.Finite.trans K L.1
    have hu : nrm p L.1 (y : L.1) = 1 := nrm_eq_one_of_norm (by rw [hy]; exact a.property)
    exact ⟨⟨y,hu⟩,hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y.val,hy⟩

variable [Algebra.IsAlgebraic ℚ_[p] Ω]

/-- The class of a unit of a finite local field in the absolute group
of units modulo roots of unity. -/
def localUnitClass (ι : K →ₐ[ℚ_[p]] Ω) : unitGroup p K →* unitsMu p Ω :=
  (QuotientGroup.mk' _).comp (unitsΩOf ι)

local instance (L : AbFin K Ω) : FiniteDimensional ℚ_[p] L.1 := Module.Finite.trans K L.1

omit [IsAlgClosed Ω] in
private theorem normUnit_product (L : AbFin K Ω)
    (lift : (L.1 ≃ₐ[K] L.1) → (Ω ≃ₐ[K] Ω))
    (hlift : ∀ σ, (lift σ).restrictNormalHom L.1 = σ)
    (u : unitGroup p L.1) (a : unitGroup p K)
    (ha : Algebra.norm K (((u : L.1ˣ) : L.1)) = ((a : Kˣ) : K)) :
    localUnitClass (IsScalarTower.toAlgHom ℚ_[p] K Ω) a =
      ∏ σ, galMu (lift σ) (localUnitClass (L.1.val.restrictScalars ℚ_[p]) u) := by
  classical
  let q := QuotientGroup.mk' (CommGroup.torsion (unitsΩ p Ω))
  change q _ = ∏ σ, q (unitsΩMap ((lift σ).restrictScalars ℚ_[p]).toAlgHom
    (unitsΩOf (L.1.val.restrictScalars ℚ_[p]) u))
  rw [← map_prod]
  apply congrArg q
  apply Subtype.ext
  apply Units.ext
  change algebraMap K Ω ((a : Kˣ) : K) = _
  rw [← ha,IsScalarTower.algebraMap_apply K L.1 Ω,Algebra.norm_eq_prod_automorphisms,
    map_prod]
  let ν := (Units.coeHom Ω).comp (unitsΩ p Ω).subtype
  change _ = ν (∏ σ, _)
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro σ _
  have h := AlgEquiv.restrictNormalHom_apply L.1 (lift σ) ((u : L.1ˣ) : L.1)
  rw [hlift σ] at h
  exact h

/-- An all-level Ism automorphism preserves the image of *each* finite-index
subgroup of the base unit group in the absolute units modulo torsion.
The finite abelian norm extension can depend on the subgroup. -/
theorem ism_preserves_local_unit_subgroup {β : unitsMu p Ω ≃* unitsMu p Ω}
    (hβ : β ∈ Ism p Ω K) (U : Subgroup (unitGroup p K)) (hU : U.index ≠ 0) :
    let ι := IsScalarTower.toAlgHom ℚ_[p] K Ω
    β '' (localUnitClass ι '' (U : Set (unitGroup p K))) = localUnitClass ι '' (U : Set _) := by
  classical
  intro ι
  obtain ⟨L,hL⟩ := exists_unit_norm_extension (Ω := Ω) U hU
  haveI : IsAlgClosure K Ω := (isAlgClosure_iff K Ω).mpr
    ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) K⟩
  choose lift hlift using AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L.1) Ω
  let j := (L.1.val.restrictScalars ℚ_[p])
  have inclusion {γ : unitsMu p Ω ≃* unitsMu p Ω} (hγ : γ ∈ Ism p Ω K) :
      γ '' (localUnitClass ι '' (U : Set _)) ⊆ localUnitClass ι '' (U : Set _) := by
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    obtain ⟨u,hu⟩ := (hL a).mp ha
    have hmem : localUnitClass j u ∈ lattice p (L.1.restrictScalars ℚ_[p]) :=
      ⟨unitsΩOf j u,((u : L.1ˣ) : L.1).2,rfl⟩
    obtain ⟨z,hz,heq⟩ := (hγ.2 L.1 inferInstance _).mp hmem
    let y' : L.1 := ⟨((z : Ωˣ) : Ω),hz⟩
    let u' : unitGroup p L.1 := ⟨Units.mk0 y' (fun h => (z : Ωˣ).ne_zero (congrArg Subtype.val h)),by
      change nrm p L.1 y' = 1
      rw [← nrm_map j]
      exact z.property⟩
    have he : localUnitClass j u' = γ (localUnitClass j u) := by
      have h : unitsΩOf j u' = z := by apply Subtype.ext; apply Units.ext; rfl
      exact (congrArg (fun a : unitsΩ p Ω => (QuotientGroup.mk a : unitsMu p Ω)) h).trans heq
    let a' : unitGroup p K := ⟨Units.map (Algebra.norm K : L.1 →* K) u'.val,by
      change nrm p K (Algebra.norm K ((u'.val : L.1ˣ) : L.1)) = 1
      rw [nrm_norm,show nrm p L.1 _ = 1 from u'.property,one_pow]⟩
    refine ⟨a',(hL a').mpr ⟨u',rfl⟩,?_⟩
    rw [normUnit_product L lift hlift u' a' rfl,normUnit_product L lift hlift u a hu,map_prod]
    exact Finset.prod_congr rfl fun σ _ => (congrArg (galMu (lift σ)) he).trans (hγ.1 _ _).symm
  apply (inclusion hβ).antisymm
  intro z hz
  exact ⟨β.symm z,inclusion ((Ism p Ω K).inv_mem hβ) ⟨z,hz,rfl⟩,β.apply_symm_apply z⟩

omit [FiniteDimensional ℚ_[p] K] [IsAlgClosed Ω] in
/-- Passing to a finite extension of the base restricts the Galois group.
Every lattice required at the new base is already required at the old one. -/
theorem ism_mem_after_finite_base_change {β : unitsMu p Ω ≃* unitsMu p Ω}
    (hβ : β ∈ Ism p Ω K) (E : IntermediateField K Ω) [FiniteDimensional K E] :
    β ∈ Ism p Ω E := by
  constructor
  · intro σ a
    exact hβ.1 (σ.restrictScalars K) a
  · intro L hL a
    haveI : FiniteDimensional K (L.restrictScalars K) := by
      change FiniteDimensional K L
      exact Module.Finite.trans E L
    exact hβ.2 (L.restrictScalars K) inferInstance a

open Iut
open scoped Valued TensorProduct WithZero
variable [Valued K ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)]
  [CompleteSpace K] [CharZero K] [ProperSpace K]

private abbrev shellSub (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [Valued K ℤᵐ⁰]
    [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [CompleteSpace K] [CharZero K] : AddSubgroup K :=
  logShellSub hp.out (norm_p_lt_one_auto (p := p) (k := K))

private def normalizedLogUnit (a : unitGroup p K) : K :=
  (pStar p : K)⁻¹ * (logU hball_auto a).toAdd

omit [ProperSpace K] in
private theorem shellSub_eq_range :
    (shellSub p K : Set K) = Set.range (normalizedLogUnit (p := p) (K := K)) := by
  rw [coe_logShellSub,logShell_eq_range_logU hball_auto]
  ext x
  exact exists_congr fun _ => eq_comm

/-- In the logarithmic realization, every all-level Ism automorphism
preserves every open additive subgroup contained in the base log-shell. -/
theorem ism_preserves_open_subshell {β : unitsMu p Ω ≃* unitsMu p Ω}
    (hβ : β ∈ Ism p Ω K) (M : AddSubgroup K) (hopen : IsOpen (M : Set K))
    (hsub : (M : Set K) ⊆ logShell K p) :
    ismLogEquiv β '' (algebraMap K Ω '' (M : Set K)) = algebraMap K Ω '' (M : Set K) := by
  let W := shellSub p K
  let ι := IsScalarTower.toAlgHom ℚ_[p] K Ω
  have hW : (W : Set K) = logShell K p := coe_logShellSub _ _
  have hs : M ≤ W := fun y hy => hW.ge (hsub hy)
  let F : unitGroup p K →* Multiplicative W := {
    toFun := fun a => Multiplicative.ofAdd ⟨normalizedLogUnit a,shellSub_eq_range.ge ⟨a,rfl⟩⟩
    map_one' := by apply Subtype.ext; change _ * (logU hball_auto 1).toAdd = 0; simp
    map_mul' := by
      intro a b
      apply Subtype.ext
      change _ * (logU hball_auto (a*b)).toAdd = _ * (logU hball_auto a).toAdd + _ * (logU hball_auto b).toAdd
      rw [map_mul]
      exact mul_add _ _ _ }
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨a,ha⟩ := shellSub_eq_range.le y.toAdd.property
    exact ⟨a,Subtype.ext ha⟩
  let H := M.addSubgroupOf W
  let U := H.toSubgroup.comap F
  have hU : U.index ≠ 0 := by
    have hWop : IsOpen (W : Set K) := AddSubgroup.isOpen_mono (integersSub_le _ _) isOpen_integersSub
    have hcpt : IsCompact (W : Set K) := Metric.isCompact_of_isClosed_isBounded
      (AddSubgroup.isClosed_of_isOpen _ hWop) (hW ▸ logShell_isBounded Fact.out (norm_p_lt_one_auto (p := p)))
    haveI : CompactSpace W := isCompact_iff_compactSpace.mp hcpt
    haveI := AddSubgroup.quotient_finite_of_isOpen H (hopen.preimage continuous_subtype_val)
    haveI : H.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
    rw [Subgroup.index_comap_of_surjective _ hF,AddSubgroup.index_toSubgroup]
    exact AddSubgroup.FiniteIndex.index_ne_zero
  let θ (a : unitsMu p Ω) := logEquivMu p Ω (((pStar p : ℚ)⁻¹) ⊗ₜ[ℤ] Additive.ofMul a)
  have hθ (a : unitGroup p K) : θ (localUnitClass ι a) = ι (normalizedLogUnit a) := by
    change logEquivMu p Ω (_ ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk (unitsΩOf ι a))) = _
    rw [logEquivMu_pStar,logΩ_algHom]
    simp [normalizedLogUnit]
  have hset : θ '' (localUnitClass ι '' (U : Set _)) = algebraMap K Ω '' (M : Set K) := by
    ext z
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨_,ha,(hθ a).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,ha⟩ := shellSub_eq_range.le (hs hy)
      exact ⟨_,⟨a,show normalizedLogUnit a ∈ M from ha ▸ hy,rfl⟩,(hθ a).trans (congrArg ι ha)⟩
  rw [← hset,Set.image_image]
  calc _ = θ '' (β '' (localUnitClass ι '' (U : Set _))) := by
             simp only [Set.image_image]
             apply Set.image_congr
             intro a _
             exact ismLogEquiv_logEquivMu β _
       _ = _ := congrArg (Set.image θ) (ism_preserves_local_unit_subgroup hβ U hU)

/-- Each bounded open additive subgroup in the fixed local field is
invariant. An integer power of p first moves it inside the log-shell. -/
theorem ism_preserves_open_lattice {β : unitsMu p Ω ≃* unitsMu p Ω}
    (hβ : β ∈ Ism p Ω K) (M : AddSubgroup K) (hopen : IsOpen (M : Set K))
    (hb : Bornology.IsBounded (M : Set K)) :
    ismLogEquiv β '' (algebraMap K Ω '' (M : Set K)) = algebraMap K Ω '' (M : Set K) := by
  have hp := (Fact.out : p.Prime)
  have hpK := norm_p_lt_one_auto (p := p) (k := K)
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hb
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (|B|+1)⁻¹) hpK
  let N := p^k
  let A : K →+ K := AddMonoidHom.mulLeft (N : K)
  have hN : (N : K) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.ne_zero
  have hAs : (M.map A : Set K) ⊆ logShell K p := by
    rintro _ ⟨y,hy,rfl⟩
    apply closedBall_subset_logShell hp hpK
    rw [Metric.mem_closedBall,dist_zero_right]
    change ‖(N : K)*y‖ ≤ 1
    rw [norm_mul]
    have h : ‖(N : K)‖*(|B|+1) < 1 := (lt_div_iff₀ (by positivity)).mp (by simpa [N,one_div] using hk)
    have hy' := (hB y hy).trans (le_abs_self B)
    nlinarith [mul_le_mul_of_nonneg_left hy' (norm_nonneg (N : K)),norm_nonneg (N : K)]
  have hop : IsOpen ((M.map A : AddSubgroup K) : Set K) := (Homeomorph.mulLeft₀ (N : K) hN).isOpenMap M hopen
  have h := ism_preserves_open_subshell hβ (M.map A) hop hAs
  let G (z : Ω) := N • z
  have himg : algebraMap K Ω '' ((M.map A : AddSubgroup K) : Set K) =
      G '' (algebraMap K Ω '' (M : Set K)) := by
    simp only [AddSubgroup.coe_map,Set.image_image]
    exact Set.image_congr fun y _ => by simp [G,A,nsmul_eq_mul]
  rw [himg] at h
  haveI := charZero_Ω p Ω
  apply Set.image_injective.mpr (show Function.Injective G from fun x y he =>
    mul_left_cancel₀ (by exact_mod_cast pow_ne_zero k hp.ne_zero : (N : Ω) ≠ 0)
      (by simpa only [G,nsmul_eq_mul] using he))
  calc _ = ismLogEquiv β '' (G '' (algebraMap K Ω '' (M : Set K))) := by
             simp only [Set.image_image]
             exact Set.image_congr fun y _ => (map_nsmul (ismLogEquiv β) N ((algebraMap K Ω) y)).symm
       _ = _ := h

/-- Choosing fixed additive coordinates for the summand preserves the
same invariance for every compact open additive subgroup of the target. -/
theorem ism_preserves_lattice_in_coordinates {β : unitsMu p Ω ≃* unitsMu p Ω}
    (hβ : β ∈ Ism p Ω K) {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    (e : V ≃ₜ+ K) (M : AddSubgroup V) (ho : IsOpen (M : Set V)) (hc : IsCompact (M : Set V)) :
    let S := algebraMap K Ω '' (e '' (M : Set V))
    ismLogEquiv β '' S = S :=
  ism_preserves_open_lattice hβ (M.map e.toAddEquiv.toAddMonoidHom)
    (e.toHomeomorph.isOpenMap M ho) (hc.image e.continuous).isBounded

/-- In one fixed logarithmic realization the all-level group preserves
each multiplied theta shell, including for a nonintegral multiplier order. -/
theorem ism_preserves_scaled_logShell {β : unitsMu p Ω ≃* unitsMu p Ω}
    (hβ : β ∈ Ism p Ω K) (x : K) (hx : x ≠ 0) :
    let S := algebraMap K Ω '' ((x * ·) '' logShell K p)
    ismLogEquiv β '' S = S := by
  let W := shellSub p K
  have hW : (W : Set K) = logShell K p := coe_logShellSub _ _
  let M := W.map (AddMonoidHom.mulLeft x)
  have hm : (M : Set K) = (x * ·) '' logShell K p := congrArg (Set.image (x * ·)) hW
  change ismLogEquiv β '' (algebraMap K Ω '' _) = algebraMap K Ω '' _
  rw [← hm]
  apply ism_preserves_open_lattice hβ
  · exact (Homeomorph.mulLeft₀ x hx).isOpenMap W (AddSubgroup.isOpen_mono (integersSub_le _ _) isOpen_integersSub)
  · obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (logShell_isBounded Fact.out (norm_p_lt_one_auto (p := p) (k := K)))
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨‖x‖*B,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    change ‖x*y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB _ (hW.le hy)) (norm_nonneg _)

section OrbitComparison
open Iut.LocalConstruct NumberField

/-- Positive gain supplies a full-lattice orbit value outside the raw scaled shell. -/
private theorem exists_orbit_outside_shell {F : Type} [Field F] [NumberField F]
    {p : Nat.Primes} (w : FinitePlace F) (hw : residueChar w = p)
    {x : completionAt F w} (hx : x ≠ 0) (hpos : 0 < placeOrbitGain p w x) :
    ∃ z ∈ factorOrbit p (.finite w) x, z ∉ (x * ·) '' Iut.logShell (completionAt F w) p := by
  have hv : IsOver F p (.finite w) := ⟨w,rfl,hw⟩
  obtain ⟨y,hy,hy0,hmax⟩ := exists_largest_factorOrbit hv (s := 1) one_ne_zero
  change completionAt F w at y
  have hbase := (orbitRadius_one hv).symm.trans (orbitRadius_eq hy hy0 hmax)
  rw [factorOrbit_one_eq_logShell hv] at hy hmax
  by_contra! h
  have hxy : x*y ∈ factorOrbit p (.finite w) x := ⟨LinearEquiv.refl _ _,Set.image_id _,y,hy,rfl⟩
  have htop (z : completionAt F w) (hz : z ∈ factorOrbit p (.finite w) x) : ‖z‖ ≤ ‖x*y‖ := by
    obtain ⟨a,ha,rfl⟩ := h z hz
    change ‖x*a‖ ≤ ‖x*y‖
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hmax a ha) (norm_nonneg _)
  have ho := orbitRadius_eq hxy (show x*y ≠ (0 : completionAt F w) from mul_ne_zero hx hy0) htop
  change orbitRadius p (.finite w) x = -ordp F w (x*y) at ho
  change logShellRadius w p = -ordp F w y at hbase
  rw [placeOrbitGain,ho,hbase,LocalConstruct.ordp_mul w x y hx hy0] at hpos
  linarith only [hpos]

/-- At every marked place and label some value in the enlarged orbit is
unreachable by *any* all-level Ism acting in the fixed local realization. -/
theorem marked_full_orbit_escapes_ism (D : InitialThetaData.{0})
    {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad) (i : Fin (Wall.nC D)) :
    let w := D.V.sectFin v
    let p : Nat.Primes := ⟨residueChar v,residueChar_prime v⟩
    letI : Fact (p : ℕ).Prime := ⟨p.property⟩
    let E := completionAt D.Kt w
    letI := padicAlgebra (show residueChar w = p from D.placeSect.residueChar_fin v)
    let Ω := AlgebraicClosure E
    letI := finite_padicAlgebra (show residueChar w = p from D.placeSect.residueChar_fin v)
    letI : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] E Ω
    let x := D.qroot w ^ (i.val+1)^2
    ∃ z ∈ factorOrbit p (.finite w) x, ∀ β ∈ Ism p Ω E,
      algebraMap E Ω z ∉ ismLogEquiv β '' (algebraMap E Ω '' ((x * ·) '' Iut.logShell E p)) := by
  intro w p E Ω x
  haveI : Fact (p : ℕ).Prime := ⟨p.property⟩
  have hw : residueChar w = p := D.placeSect.residueChar_fin v
  letI := padicAlgebra hw
  haveI := finite_padicAlgebra hw
  haveI : Algebra.IsAlgebraic ℚ_[p] Ω := Algebra.IsAlgebraic.trans ℚ_[p] E Ω
  have hx : x ≠ 0 := pow_ne_zero _ (D.qroot_ne_zero w)
  obtain ⟨z,hz,hout⟩ := exists_orbit_outside_shell w hw hx (marked_placeOrbitGain_pos D hv i)
  refine ⟨z,hz,fun β hβ => ?_⟩
  rw [ism_preserves_scaled_logShell hβ x hx]
  rintro ⟨y,hy,he⟩
  exact hout ((algebraMap E Ω).injective he ▸ hy)
end OrbitComparison

end
end MochizukiABC
