import MochizukiABC.LocalComparisonReduction
import LocalClassFieldTheory.PadicField.Galois
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.LucasPrimality
import MochizukiABC.MarkedLegendre43

/-! Fixed residue classes in a multiplied shell with tame Galois descent.
The trace bounds the order of their representatives in the target, and an
attained boundary gives the exact integral hull. -/

namespace MochizukiABC
open PadicField
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {B L : Type*} [Field B] [Field L]
  [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]

/-- The fractional ideal of elements of valuation at least k, including zero. -/
def orderBall (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] (k : ℤ) : Submodule (𝒪 p L) L where
  carrier := {z | nrm p L z ≤ nrm p L ((uniformizer p L)^k)}
  zero_mem' := by change nrm p L 0 ≤ _; rw [map_zero]; exact nrm_nonneg _
  add_mem' {x y} hx hy := (nrm_add_le_max x y).trans (max_le hx hy)
  smul_mem' a z hz := by
    change nrm p L ((a:L)*z) ≤ _
    exact (nrm_mul _ _).le.trans ((mul_le_of_le_one_left (nrm_nonneg _) (Integers.nrm_coe_le_one a)).trans hz)

private theorem mem_orderBall {k : ℤ} {z : L} (hz : z ≠ 0) :
    z ∈ orderBall p L k ↔ k ≤ v p z := by
  have hπ := uniformizer_spec (p := p) (K := L)
  change nrm p L z ≤ nrm p L ((uniformizer p L)^k) ↔ _
  rw [nrm_le_iff_v_le hz (zpow_ne_zero _ hπ.ne_zero),v_zpow hπ.ne_zero,hπ,mul_one]

private theorem orderBall_antitone {a b : ℤ} (hab : a ≤ b) : orderBall p L b ≤ orderBall p L a := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hn
  · exact Submodule.zero_mem _
  · exact (mem_orderBall hn).mpr (hab.trans ((mem_orderBall hn).mp hz))

private theorem primeScale_image (k n : ℤ) :
    ((fun z : L => (p:L)^n*z) '' (orderBall p L k : Set L)) =
      (orderBall p L (k + n*v p (p:L)) : Set L) := by
  have hp0 := natCast_p_ne_zero (p := p) (K := L)
  have hu := zpow_ne_zero n hp0
  have test (x : L) : (p:L)^n*x ∈ orderBall p L (k+n*v p (p:L)) ↔ x ∈ orderBall p L k := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [mul_zero,Submodule.zero_mem]
    · rw [mem_orderBall (mul_ne_zero hu hx),mem_orderBall hx,v_mul hu hx,v_zpow hp0]
      omega
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (test x).mpr hx
  · intro hz
    have he : (p:L)^n*(z/(p:L)^n) = z := mul_div_cancel₀ _ hu
    exact ⟨_,(test _).mp (by rw [he]; exact hz),he⟩

variable [Algebra ℚ_[p] B] [FiniteDimensional ℚ_[p] B] [Algebra B L]
  [IsScalarTower ℚ_[p] B L] [IsGalois B L]

/-- Let y lie in the layer a and be fixed modulo the deeper layer s by
Gal(L/B). If the degree is prime to p, the trace divided by the degree is
a base-field representative. Base-field orders are multiples of e(L/B),
so any s below the first such multiple at or above a bounds y itself. -/
theorem orderBall_of_tame_fixed_class {a s : ℤ} {y : L}
    (hy : y ∈ orderBall p L a)
    (hcop : p.Coprime (Module.finrank B L))
    (hstep : ∀ n : ℤ, a ≤ (e p B L : ℤ)*n → s ≤ (e p B L : ℤ)*n)
    (hfixed : ∀ σ : L ≃ₐ[B] L, y - σ y ∈ orderBall p L s) :
    y ∈ orderBall p L s := by
  classical
  letI := finiteDimensional_tower (p := p) B L
  let d := Module.finrank B L
  have hd : nrm p L (d:L) = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L), nrm_algebraMap,Padic.norm_natCast_eq_one_iff]
    exact hcop
  let t := Algebra.trace B L y
  have ht : algebraMap B L t ∈ orderBall p L a := by
    rw [show t = _ from rfl,trace_eq_sum_automorphisms]
    apply Submodule.sum_mem
    intro σ _
    change nrm p L (σ y) ≤ _
    rwa [nrm_algEquiv_tower]
  have htr : algebraMap B L t ∈ orderBall p L s := by
    by_cases h0 : algebraMap B L t = 0
    · rw [h0]; exact Submodule.zero_mem _
    · rw [mem_orderBall h0, v_algebraMap] at ht ⊢
      exact hstep _ ht
  have hsum := (orderBall p L s).sum_mem (t := Finset.univ) (fun σ _ => hfixed σ)
  have hcard : Fintype.card (L ≃ₐ[B] L) = d := Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank B L)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hcard,← trace_eq_sum_automorphisms] at hsum
  have hdy := ((orderBall p L s).sub_mem_iff_left htr).mp hsum
  change nrm p L (d • y) ≤ _ at hdy
  rwa [nsmul_eq_mul,nrm_mul,hd,one_mul] at hdy

/-- The integral span of a bounded collection is the entire fractional
ideal if one sample attains its boundary. -/
theorem span_eq_orderBall_of_attained {S : Set L} {n : ℤ} (hS : S ⊆ orderBall p L n)
    {z : L} (hz : z ∈ S) (hz0 : z ≠ 0) (hv : v p z = n) :
    Submodule.span (𝒪 p L) S = orderBall p L n := by
  refine le_antisymm (Submodule.span_le.mpr hS) ?_
  intro y hy
  rcases eq_or_ne y 0 with rfl | hy0
  · exact Submodule.zero_mem _
  have he : nrm p L (y/z) ≤ 1 := by
    rw [nrm_div,div_le_one (nrm_pos_iff.mpr hz0),nrm_le_iff_v_le hy0 hz0,hv]
    exact (mem_orderBall hy0).mp hy
  have h := (Submodule.span (𝒪 p L) S).smul_mem (Integers.mk (y/z) he) (Submodule.subset_span hz)
  change y/z*z ∈ _ at h
  rwa [div_mul_cancel₀ _ hz0] at h

/-- In the degree-seven tame descent at 43, the residue-fixed part of the
layer -13 can reach only layer -7. An admissible comparison taking one
to order -7 gives equality for the entire pooled image of the integers. -/
theorem marked43_tame_descent_hull {J : Type*} (F : J → L ≃+ L) (j₀ : J)
    (hcop : p.Coprime (Module.finrank B L)) (he : e p B L = 7)
    (hshell : ∀ i x, x ∈ orderBall p L 0 → F i x ∈ orderBall p L (-13))
    (hfixed : ∀ i x, x ∈ orderBall p L 0 → ∀ σ : L ≃ₐ[B] L,
      F i x - σ (F i x) ∈ orderBall p L 1)
    (hval : v p (F j₀ 1) = -7) :
    Submodule.span (𝒪 p L) (⋃ i, F i '' (orderBall p L 0 : Set L)) = orderBall p L (-7) := by
  apply span_eq_orderBall_of_attained (z := F j₀ 1)
  · rintro _ ⟨_,⟨i,rfl⟩,x,hx,rfl⟩
    refine orderBall_of_tame_fixed_class (B := B) (hshell i x hx) hcop ?_ fun σ => orderBall_antitone (by decide : (-7:ℤ) ≤ 1) (hfixed i x hx σ)
    rw [he]; norm_num; omega
  · exact Set.mem_iUnion.mpr ⟨j₀,1,(mem_orderBall one_ne_zero).mpr (by simp),rfl⟩
  · exact (F j₀).map_ne_zero_iff.mpr one_ne_zero
  · exact hval

omit [FiniteDimensional ℚ_[p] B] [IsGalois B L] in
private theorem inertia_fixes_integer {σ : L ≃ₐ[B] L} (hσ : σ ∈ inertia p B L)
    {x : L} (hx : x ∈ orderBall p L 0) : x - σ x ∈ orderBall p L 1 := by
  change nrm p L x ≤ nrm p L ((uniformizer p L)^0) at hx
  simp only [zpow_zero,nrm_one] at hx
  let u := Integers.mk x hx
  have hu := (mem_inertia_iff σ).mp hσ u
  rw [Integers.mem_maximalIdeal_iff] at hu
  change nrm p L (σ x - x) < 1 at hu
  by_cases h0 : σ x - x = 0
  · rw [sub_eq_zero.mp h0,sub_self]; exact Submodule.zero_mem _
  · have hh : σ x-x ∈ orderBall p L 1 := (mem_orderBall h0).mpr ((nrm_lt_one_iff_v_pos h0).mp hu)
    simpa only [neg_sub] using (orderBall p L 1).neg_mem hh

omit hp [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] in
private theorem compare_scale [CharZero L] (F : L ≃+ L) (n : ℤ) (x : L) :
    F ((p:L)^n*x) = (p:L)^n*F x := by
  simpa only [Rat.smul_def,Rat.cast_zpow,Rat.cast_natCast] using map_rat_smul F ((p:ℚ)^n) x

/-- When one comparison sends an integer to the outermost shell layer,
its target integral span is maximal on every multiplied shell. The same
comparison and the same integer work at every multiplier order. -/
theorem all_order_hulls_of_boundary_integer [CharZero L] (F : L ≃+ L)
    {e : ℤ} (he : v p (p:L) = e) (hepos : 0 < e)
    (hW : ∀ x ∈ orderBall p L (1-e), F x ∈ orderBall p L (1-e))
    {z : L} (hz : z ∈ orderBall p L 0) (hout : F z ∉ orderBall p L (2-e)) (h : ℤ) :
    Submodule.span (𝒪 p L) (F '' (orderBall p L (1-e+h) : Set L)) =
      orderBall p L (1-e+h/e*e) := by
  let n := h/e
  let r := h%e
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < e := Int.emod_lt_of_pos _ hepos
  have hnr : r+n*e = h := Int.emod_add_ediv_mul h e
  have hsrc := primeScale_image (p := p) (L := L) (1-e+r) n
  have htgt := primeScale_image (p := p) (L := L) (1-e) n
  rw [he, show 1-e+r+n*e = 1-e+h by omega] at hsrc
  rw [he] at htgt
  have hbase : Submodule.span (𝒪 p L) (F '' (orderBall p L (1-e+r) : Set L)) =
      orderBall p L (1-e) := by
    have h0 : F z ≠ 0 := fun h0 => hout (h0 ▸ Submodule.zero_mem _)
    have hw := hW z (orderBall_antitone (by omega : 1-e ≤ 0) hz)
    have hu := (mem_orderBall h0).mp hw
    have hl : ¬ 2-e ≤ v p (F z) := fun hv => hout ((mem_orderBall h0).mpr hv)
    exact span_eq_orderBall_of_attained
      (fun _ ⟨x,hx,hfx⟩ => hfx ▸ hW x (orderBall_antitone (by omega) hx))
      ⟨z,orderBall_antitone (by omega) hz,rfl⟩ h0 (by omega)
  let f := LinearMap.mulLeft (𝒪 p L) ((p:L)^n)
  have scale : F '' (orderBall p L (1-e+h) : Set L) =
      f '' (F '' (orderBall p L (1-e+r) : Set L)) := by
    rw [← hsrc, Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => compare_scale F n x
  rw [scale, ← Submodule.map_span, hbase]
  exact SetLike.coe_injective htgt

/-- For relative tame descent, the fixed cosets of the residue field lie
above a base-field order. This also controls all translates of the integer
lattice. The boundary witness supplies equality for the chosen family. -/
theorem relative_descent_integer_hull [CharZero L] {J : Type*} (F : J → L ≃+ L) (j₀ : J)
    {a s : ℤ} (ha : a ≤ 0) (hs : s ≤ 1) (hae : a + v p (p:L) = 1)
    (hcop : p.Coprime (Module.finrank B L)) (hin : inertia p B L = ⊤)
    (hstep : ∀ t : ℤ, a ≤ (e p B L : ℤ)*t → s ≤ (e p B L : ℤ)*t)
    (hW : ∀ i x, x ∈ orderBall p L a → F i x ∈ orderBall p L a)
    (hGal : ∀ i (σ : L ≃ₐ[B] L), ∃ τ : L ≃ₐ[B] L, ∀ x, σ (F i x) = F i (τ x))
    (hval : v p (F j₀ 1) = s) (n : ℤ) :
    Submodule.span (𝒪 p L) (⋃ i, F i '' (orderBall p L (n*v p (p:L)) : Set L)) =
      orderBall p L (s + n*v p (p:L)) := by
  have h1 : ((fun z : L => (p:L)*z) '' (orderBall p L a : Set L)) = (orderBall p L 1 : Set L) := by
    simpa only [zpow_one,one_mul,hae] using primeScale_image (p := p) (L := L) a 1
  have hstable (i : J) (x : L) (hx : x ∈ orderBall p L 1) : F i x ∈ orderBall p L 1 := by
    obtain ⟨y,hy,rfl⟩ := h1.ge hx
    exact h1.le ⟨F i y,hW i y hy, by simp only [← nsmul_eq_mul,map_nsmul]⟩
  have base : Submodule.span (𝒪 p L) (⋃ i, F i '' (orderBall p L 0 : Set L)) = orderBall p L s := by
    apply span_eq_orderBall_of_attained (z := F j₀ 1)
    · apply Set.iUnion_subset
      rintro i _ ⟨x,hx,rfl⟩
      apply orderBall_of_tame_fixed_class (B := B) (hW i x (orderBall_antitone ha hx)) hcop hstep
      intro σ
      obtain ⟨τ,hτ⟩ := hGal i σ
      rw [hτ, ← map_sub]
      exact orderBall_antitone hs (hstable i _ (inertia_fixes_integer (σ := τ) (hin ▸ Subgroup.mem_top τ) hx))
    · exact Set.mem_iUnion.mpr ⟨j₀,1,(mem_orderBall one_ne_zero).mpr (by simp),rfl⟩
    · exact (F j₀).map_ne_zero_iff.mpr one_ne_zero
    · exact hval
  have src := primeScale_image (p := p) (L := L) 0 n
  rw [zero_add] at src
  have union : (⋃ i, F i '' (orderBall p L (n*v p (p:L)) : Set L)) =
      (fun z : L => (p:L)^n*z) '' (⋃ i, F i '' (orderBall p L 0 : Set L)) := by
    rw [← src, Set.image_iUnion]
    congr 1
    funext i
    rw [Set.image_image,Set.image_image]
    exact Set.image_congr fun x _ => compare_scale (F i) n x
  rw [union]
  let f := LinearMap.mulLeft (𝒪 p L) ((p:L)^n)
  change Submodule.span (𝒪 p L) (f '' _) = _
  rw [← Submodule.map_span,base]
  exact SetLike.coe_injective (primeScale_image s n)

/-- For the degree-seven relative action the known twist attains order
minus seven. Descent to the maximal unramified base instead gives zero
for a family containing the identity. -/
theorem marked43_hull_of_relative_descent [CharZero L] {J : Type*} (F : J → L ≃+ L) (j₀ : J)
    (hcop : p.Coprime (Module.finrank B L)) (heabs : v p (p:L) = 14) (hin : inertia p B L = ⊤)
    (hW : ∀ i x, x ∈ orderBall p L (-13) → F i x ∈ orderBall p L (-13))
    (hGal : ∀ i (σ : L ≃ₐ[B] L), ∃ τ : L ≃ₐ[B] L, ∀ x, σ (F i x) = F i (τ x))
    (s : ℤ) (hb : (e p B L = 7 ∧ s = -7) ∨ (e p B L = 14 ∧ s = 0))
    (hval : v p (F j₀ 1) = s) (n : ℤ) :
    Submodule.span (𝒪 p L) (⋃ i, F i '' (orderBall p L (14*n) : Set L)) = orderBall p L (14*n+s) := by
  have hstep (t : ℤ) : -13 ≤ (e p B L : ℤ)*t → s ≤ (e p B L : ℤ)*t := by
    rcases hb with ⟨he, rfl⟩ | ⟨he,rfl⟩ <;> rw [he] <;> norm_num <;> omega
  have hs : s ≤ 1 := by rcases hb with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have h := relative_descent_integer_hull F j₀ (by decide : (-13:ℤ) ≤ 0) hs (by rw [heabs]; decide)
    hcop hin hstep hW hGal hval n
  simpa only [heabs,mul_comm n,add_comm s] using h

/-- Multiplication by a nonzero scalar takes one entire valuation
layer to the layer translated by its order. -/
private theorem mul_mem_orderBall {b : L} (hb : b ≠ 0) (x : L) (s : ℤ) :
    b*x ∈ orderBall p L (s + v p b) ↔ x ∈ orderBall p L s := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [mul_zero, Submodule.zero_mem]
  · rw [mem_orderBall (mul_ne_zero hb hx), mem_orderBall hx, v_mul hb hx]
    omega

/-- For any allowed loss, the containment of the transported multiplied
shell is equivalent to a bound on the error in interchanging multiplication
with transport. The multiplier on the target may differ by a unit. -/
theorem multiplied_shell_commutator_iff (F : L →+ L) {s j : ℤ} {b c : L}
    (hb : b ≠ 0) (hc : c ≠ 0) (hv : v p b = v p c) (hj : 0 ≤ j)
    (hF : ∀ x ∈ orderBall p L s, F x ∈ orderBall p L s) :
    (∀ z ∈ orderBall p L (s + v p b), F z ∈ orderBall p L (s + v p b - j)) ↔
    ∀ x ∈ orderBall p L s, F (b*x) - c*F x ∈ orderBall p L (s + v p b - j) := by
  have hcF (x : L) (hx : x ∈ orderBall p L s) : c*F x ∈ orderBall p L (s + v p b - j) :=
    orderBall_antitone (by omega : s + v p b - j ≤ s + v p c)
      ((mul_mem_orderBall hc _ _).mpr (hF x hx))
  constructor
  · intro h x hx
    exact Submodule.sub_mem _ (h _ ((mul_mem_orderBall hb _ _).mpr hx)) (hcF x hx)
  · intro h z hz
    have hbx : b*(z/b) = z := mul_div_cancel₀ _ hb
    have hx := (mul_mem_orderBall hb (z/b) s).mp (hbx ▸ hz)
    simpa only [sub_add_cancel, hbx] using Submodule.add_mem _ (h _ hx) (hcF _ hx)

/-- A single integer whose image reaches the outer layer detects failure
of multiplication compatibility at every nonzero residue order. The
error has exactly the outermost possible order for the same integer z. -/
theorem commutator_reaches_boundary (F : L →+ L) {s : ℤ} {z b c : L}
    (hz : z ∈ orderBall p L 0) (hout : F z ∉ orderBall p L (s+1))
    (hF : ∀ x ∈ orderBall p L s, F x ∈ orderBall p L s)
    (hb : b ≠ 0) (hc : c ≠ 0) (hlo : 0 < v p c) (hhi : s + v p b ≤ 0) (hs : s ≤ 0) :
    ∃ x ∈ orderBall p L s, b*x = z ∧ F (b*x) - c*F x ∈ orderBall p L s ∧
      F (b*x) - c*F x ∉ orderBall p L (s+1) := by
  have hbx : b*(z/b) = z := mul_div_cancel₀ _ hb
  have hx := (mul_mem_orderBall hb (z/b) s).mp (hbx ▸ orderBall_antitone hhi hz)
  have hi := orderBall_antitone (by omega : s+1 ≤ s + v p c)
    ((mul_mem_orderBall hc _ _).mpr (hF _ hx))
  refine ⟨_, hx, hbx, ?_, ?_⟩
  · rw [hbx]
    exact Submodule.sub_mem _ (hF z (orderBall_antitone hs hz)) (orderBall_antitone (by omega) hi)
  · intro h
    apply hout
    simpa only [sub_add_cancel, hbx] using Submodule.add_mem _ h hi

/-- A pilot-fixing comparison with a boundary witness prevents even
the reduced multiplication operator from being natural under that comparison.
Any operator assigned functorially to fixed input data must commute with
an automorphism of those data on W/pW. -/
theorem boundary_multiplier_not_natural (F : L →+ L) {s : ℤ} {b z : L}
    (hpv : 0 < v p (p:L)) (hb : b ≠ 0) (hbv : 0 < v p b) (hhi : s + v p b ≤ 0)
    (hz : z ∈ orderBall p L 0) (hout : F z ∉ orderBall p L (s+1))
    (hF : ∀ x ∈ orderBall p L s, F x ∈ orderBall p L s) :
    let W := (orderBall p L s).toAddSubgroup
    let hT : ∀ x ∈ W, (AddMonoidHom.mulLeft b) x ∈ W := fun x hx =>
      orderBall_antitone (by omega) ((mul_mem_orderBall hb x s).mpr hx)
    let A := latticeComparisonMod F W W hF p
    let T := latticeComparisonMod (AddMonoidHom.mulLeft b) W W hT p
    A.comp T ≠ T.comp A := by
  intro W hT A T hcomm
  obtain ⟨x, hx, _, _, hbad⟩ := commutator_reaches_boundary F hz hout hF hb hb hbv hhi (by omega)
  obtain ⟨y, hy, he⟩ := (latticeComparisonMod_commute_iff W F _ hF hT p).mp hcomm x hx
  apply hbad
  change F (b*x) - b*F x = p • y at he
  rw [he, nsmul_eq_mul]
  exact orderBall_antitone (by omega : s+1 ≤ s+v p (p:L))
    ((mul_mem_orderBall (natCast_p_ne_zero (p := p) (K := L)) y s).mpr hy)

/-- Commutation with one multiplier modulo a deeper layer forces
preservation of every power layer visible in that quotient. -/
theorem power_layers_of_commuting_mod (F : L →+ L) {s d : ℤ} {b : L}
    (hb : b ≠ 0) (hbv : 0 ≤ v p b)
    (hF : ∀ x ∈ orderBall p L s, F x ∈ orderBall p L s)
    (hcomm : ∀ x ∈ orderBall p L s, F (b*x) - b*F x ∈ orderBall p L (s+d))
    (j : ℕ) (hj : (j:ℤ)*v p b ≤ d) :
    ∀ x ∈ orderBall p L (s+(j:ℤ)*v p b), F x ∈ orderBall p L (s+(j:ℤ)*v p b) := by
  induction j with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hF
  | succ j ih =>
    have hstep : s+((j+1:ℕ):ℤ)*v p b = (s+(j:ℤ)*v p b) + v p b := by push_cast; ring
    have hle : (j:ℤ)*v p b ≤ d := by
      rw [Nat.cast_succ, add_mul, one_mul] at hj
      omega
    intro x hx
    rw [hstep] at hx ⊢
    have hbx : b*(x/b) = x := mul_div_cancel₀ _ hb
    have hy := (mul_mem_orderBall hb (x/b) _).mp (hbx ▸ hx)
    have hy₀ := orderBall_antitone (by nlinarith [Int.natCast_nonneg j] :
      s ≤ s+(j:ℤ)*v p b) hy
    have herr := orderBall_antitone (by omega : (s+(j:ℤ)*v p b) + v p b ≤ s+d) (hcomm _ hy₀)
    have hf := (mul_mem_orderBall hb _ _).mpr (ih hle _ hy)
    simpa only [sub_add_cancel, hbx] using Submodule.add_mem _ herr hf

/-- At 43, commuting modulo 43W with the normalized first pilot
(order three) preserves the first and second label layers. It allows
at most one step of loss at the third label. -/
theorem marked43_first_multiplier_test (F : L →+ L) {b : L} (hb : b ≠ 0) (hord : v p b = 3)
    (hF : ∀ x ∈ orderBall p L (-13), F x ∈ orderBall p L (-13))
    (hcomm : ∀ x ∈ orderBall p L (-13), F (b*x) - b*F x ∈ orderBall p L 1) :
    (∀ x ∈ orderBall p L (-10), F x ∈ orderBall p L (-10)) ∧
    (∀ x ∈ orderBall p L (-1), F x ∈ orderBall p L (-1)) ∧
    (∀ x ∈ orderBall p L 0, F x ∈ orderBall p L (-1)) := by
  have h (j : ℕ) (hj : (j:ℤ)*3 ≤ 14) :=
    power_layers_of_commuting_mod F hb (by omega) hF (d := 14) hcomm j (hord ▸ hj)
  have h₁ := h 1 (by decide)
  have h₄ := h 4 (by decide)
  norm_num [hord] at h₁ h₄
  exact ⟨h₁, h₄, fun x hx => h₄ x (orderBall_antitone (by decide) hx)⟩

private theorem pow_commutator_mem (F : L →+ L) {s d : ℤ} {b : L}
    (hb : b ≠ 0) (hpos : 0 ≤ v p b)
    (hcomm : ∀ x ∈ orderBall p L s, F (b*x) - b*F x ∈ orderBall p L d) (k : ℕ) :
    ∀ x ∈ orderBall p L s, F (b^k*x) - b^k*F x ∈ orderBall p L d := by
  have stable (n : ℤ) (x : L) (hx : x ∈ orderBall p L n) :
      b*x ∈ orderBall p L n := orderBall_antitone (by omega) ((mul_mem_orderBall hb _ _).mpr hx)
  induction k with
  | zero => simp
  | succ k ih =>
    intro x hx
    have h₁ := ih (b*x) (stable s x hx)
    have h₂ : b^k * (F (b*x) - b*F x) ∈ orderBall p L d := by
      have hk : 0 ≤ v p (b^k) := by
        rw [show b^k = b^(k:ℤ) by simp, v_zpow hb]
        positivity
      exact orderBall_antitone (by omega : d ≤ d + v p (b^k))
        ((mul_mem_orderBall (pow_ne_zero k hb) _ _).mpr (hcomm x hx))
    convert Submodule.add_mem _ h₁ h₂ using 1
    ring_nf

/-- At ramification index fourteen, compatibility with an order-three
multiplier modulo p²W already controls every valuation layer. Its fifth
power divided by p is a uniformizer and is compatible modulo pW. -/
theorem all_layers_of_two_digit_first_multiplier [CharZero L] (F : L ≃+ L) {s : ℤ} {b : L}
    (he : v p (p:L) = 14) (hb : b ≠ 0) (hv : v p b = 3)
    (hF : ∀ x ∈ orderBall p L s, F x ∈ orderBall p L s)
    (hcomm : ∀ x ∈ orderBall p L s, F (b*x) - b*F x ∈ orderBall p L (s+28)) (h : ℤ) :
    ∀ x ∈ orderBall p L (s+h), F x ∈ orderBall p L (s+h) := by
  let u := b^5/(p:L)
  have hp0 := natCast_p_ne_zero (p := p) (K := L)
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero _ hb) hp0
  have hpu : (p:L)*u = b^5 := mul_div_cancel₀ _ hp0
  have hvu : v p u = 1 := by
    have ht := congrArg (v p) hpu
    rw [v_mul hp0 hu, he, (zpow_natCast b 5).symm, v_zpow hb, hv] at ht
    omega
  have hucomm (x : L) (hx : x ∈ orderBall p L s) :
      F (u*x) - u*F x ∈ orderBall p L (s+14) := by
    apply (mul_mem_orderBall hp0 _ _).mp
    rw [he, mul_sub, ← mul_assoc, hpu]
    have scale : (p:L)*F (u*x) = F (b^5*x) := by
      simpa only [zpow_one, ← mul_assoc, hpu] using (compare_scale (p := p) F 1 (u*x)).symm
    rw [scale, show s+14+14 = s+28 by omega]
    exact pow_commutator_mem F.toAddMonoidHom hb (by omega) hcomm 5 x hx
  let r := h%14
  have hr : 0 ≤ r := Int.emod_nonneg _ (by decide)
  have hr' : r < 14 := Int.emod_lt_of_pos _ (by decide)
  have layer := power_layers_of_commuting_mod F.toAddMonoidHom hu (by omega) hF hucomm r.toNat
    (by rw [Int.toNat_of_nonneg hr, hvu, mul_one]; omega)
  rw [Int.toNat_of_nonneg hr, hvu, mul_one] at layer
  have heq : s+r+h/14*v p (p:L) = s+h := by
    rw [he]; dsimp [r]; omega
  have image := primeScale_image (p := p) (L := L) (s+r) (h/14)
  rw [heq] at image
  intro x hx
  change x ∈ (orderBall p L (s+h) : Set L) at hx
  change F x ∈ (orderBall p L (s+h) : Set L)
  rw [← image] at hx ⊢
  obtain ⟨y,hy,rfl⟩ := hx
  exact ⟨F y, layer y hy, (compare_scale F _ _).symm⟩

/-- The third theta label in the fully marked family is a rational-prime
translate of the integers. The bounds on the other two labels and the exact
degree-seven hull improve the lower bound on the mean local shortfall. -/
theorem marked43_descent_family_exponents (t : ℕ) :
    let h : ℤ := 45 + 630*(t:ℤ)
    let n : ℤ := 28 + 405*(t:ℤ)
    let bound (k : ℤ) := 14*((h*k^2)/14) - 13*(k+1)
    9*h-13 = 14*n ∧ h%7 = 3 ∧ h%15 = 0 ∧ (h-45)%18 = 0 ∧
      bound 3 = 14*n-13-39 ∧
      bound 1+bound 2+bound 3-3*h = 350+6930*(t:ℤ) ∧
      bound 1+bound 2+(14*n-7-39)-3*h = 356+6930*(t:ℤ) ∧
      bound 1+bound 2+(14*n-39)-3*h = 363+6930*(t:ℤ) := by
  dsimp; omega

namespace TameDescent43

private theorem primeByFactors (n : ℕ) (a : ZMod n) (factors : List ℕ)
    (hprod : n-1 = factors.prod) (hpow : a^(n-1) = 1)
    (ha : ∀ q ∈ factors, Nat.Prime q ∧ a^((n-1)/q) ≠ 1) : n.Prime := by
  apply lucas_primality n a hpow
  intro q hq hdiv
  obtain ⟨t,ht,hd⟩ := hq.prime.dvd_prod_iff.mp (hprod ▸ hdiv)
  exact ((Nat.prime_dvd_prime_iff_eq hq (ha t ht).1).mp hd) ▸ (ha t ht).2

/-- Verify a Lucas certificate by modular exponentiation. Previously
proved prime factors of n-1 are available in the local context. -/
local macro "checkLucas" a:num factors:term : tactic =>
  `(tactic|
    (apply primeByFactors _ $a $factors (by decide)
     · reduce_mod_char
     · intro q h
       fin_cases h <;> (constructor <;> first | assumption | (solve | norm_num1) | (reduce_mod_char <;> decide))))

def poleDen : ℕ := 43^45 * (43^45+4)

def invariant : ℚ := 256*((poleDen:ℚ)+1)^3/poleDen

/-- All odd poles of the explicit invariant, with their multiplicities. -/
theorem pole_factors :
    43^45+4 = 384641 * 37780581499967483623 * 40324157936177584932559 * 54725656588921811904841831 ∧
    Nat.Prime 384641 ∧ Nat.Prime 37780581499967483623 ∧ Nat.Prime 40324157936177584932559 ∧
    Nat.Prime 54725656588921811904841831 := by
  have h₁ : Nat.Prime 32743033109 := by checkLucas 2 [2,2,19,2309,186587]
  have h₂ : Nat.Prime 51395078849 := by checkLucas 3 [2,2,2,2,2,2,73,2879,3821]
  have h₃ : Nat.Prime 102790157699 := by checkLucas 2 [2,51395078849]
  have h₄ : Nat.Prime 205580315399 := by checkLucas 7 [2,102790157699]
  have h₅ : Nat.Prime 54725656588921811904841831 := by checkLucas 11 [2,3,5,271,32743033109,205580315399]
  have h₆ : Nat.Prime 60995219 := by checkLucas 2 [2,17,23,77999]
  have h₇ : Nat.Prime 6709474091 := by checkLucas 2 [2,5,11,60995219]
  have h₈ : Nat.Prime 40324157936177584932559 := by checkLucas 3 [2,3,3,17,93763,209471,6709474091]
  have h₉ : Nat.Prime 126527147 := by checkLucas 2 [2,739,85607]
  have h₁₀ : Nat.Prime 197026301928343 := by checkLucas 5 [2,3,259531,126527147]
  have h₁₁ : Nat.Prime 37780581499967483623 := by checkLucas 3 [2,3,3,3,53,67,197026301928343]
  exact ⟨by decide,by norm_num1,h₁₁,h₈,h₅⟩

theorem frobenius_test :
    (6 : ZMod 19)^2 - (2+43^45)*6 + 1 = 0 ∧ (6 : ZMod 19)^2 = 17 ∧
    (Finset.univ.filter fun z : ZMod 19 × ZMod 19 =>
      z.2^2 = z.1*(z.1-1)*(z.1-17)).card + 1 = 24 ∧
    ∀ y : ZMod 7, y^2 + 4*y + 19 ≠ 0 := by
  decide

/-- Even with the local shortfall, every initial datum with this invariant
already satisfies the signed comparison and simultaneous input recovery. -/
theorem global_recovery (D : Iut.InitialThetaData.{0}) (hj : D.E.j = algebraMap ℚ D.F invariant) :
    0 < D.rhsData.rhs - Iut.WallEquiv.gap D ∧ SimultaneousInputVolume D := by
  apply recovery_of_large_denominator_prime D hj (P := 54725656588921811904841831)
  · norm_num [invariant,poleDen]
  · norm_num [invariant,poleDen]
  · exact pole_factors.2.2.2.2
  · decide
  · norm_num [invariant,poleDen,Nat.dvd_iff_mod_eq_zero]
  · norm_num [invariant,poleDen]

end TameDescent43

end
end MochizukiABC
