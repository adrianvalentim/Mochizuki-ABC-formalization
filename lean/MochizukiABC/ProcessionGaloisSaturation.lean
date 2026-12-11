import MochizukiABC.TameDescentHull
import Iut.Reconstruction.Local.Cor110H1Natural
import Mathlib.Algebra.Group.Commutator
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Word moves on the ordinary commutator pairs in a local Galois presentation.
Their residue action forces a single comparison to reach the boundary of
the largest admissible ideal, subject to two explicit dimension tests. -/

namespace MochizukiABC
noncomputable section
open scoped commutatorElement

/-- Right multiplication of either generator by the other fixes the commutator. -/
theorem tail_shear_relations {G : Type*} [Group G] (a b : G) :
    ⁅a*b,b⁆ = ⁅a,b⁆ ∧ ⁅a,b*a⁆ = ⁅a,b⁆ := by
  constructor <;> simp only [commutatorElement_def] <;> group

/-- Exchange neighboring pairs, conjugating the old first pair by the
inverse of the second commutator. This fixes the ordered relator. -/
theorem tail_exchange_relation {G : Type*} [Group G] (a b c d : G) :
    let w := ⁅c,d⁆
    w * ⁅w⁻¹*a*w,w⁻¹*b*w⁆ = ⁅a,b⁆ * w := by
  dsimp only
  simp only [commutatorElement_def]
  group

section Residue
variable {k I V : Type*} [Field k] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module k V]

/-- A subspace stable under the two shears on each pair and exchanges
of pairs contains every coordinate as soon as it contains a nonzero vector. -/
theorem tail_stable_subspace_eq_top (S : Submodule k (I × Bool → k))
    (hshear : ∀ x ∈ S, ∀ i b, x + Pi.single (i,!b) (x (i,b)) ∈ S)
    (hexchange : ∀ i j (b : Bool), Pi.single (i,b) (1:k) ∈ S → Pi.single (j,b) (1:k) ∈ S)
    {x : I × Bool → k} (hx : x ∈ S) (hne : x ≠ 0) : S = ⊤ := by
  classical
  obtain ⟨⟨i,b⟩,hn⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have shear {v : I × Bool → k} (hv : v ∈ S) (j : I) (c : Bool) :
      Pi.single (j,!c) (v (j,c)) ∈ S := by
    simpa only [add_sub_cancel_left] using S.sub_mem (hshear v hv j c) hv
  have hfirst : Pi.single (i,!b) (1:k) ∈ S := by
    have h := S.smul_mem (x (i,b))⁻¹ (shear hx i b)
    simpa only [← Pi.single_smul', smul_eq_mul, inv_mul_cancel₀ hn] using h
  have hsecond : Pi.single (i,b) (1:k) ∈ S := by
    simpa using shear hfirst i (!b)
  have axes (j : I × Bool) : Pi.single j (1:k) ∈ S := by
    obtain ⟨j,c⟩ := j
    cases b <;> cases c <;> first | exact hexchange _ j _ hfirst | exact hexchange _ j _ hsecond
  apply top_unique
  intro y _
  rw [← Finset.univ_sum_single y]
  apply S.sum_mem
  intro j _
  simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using S.smul_mem (y j) (axes j)

/-- If the source intersects the tail nontrivially and the target cannot
contain it, some member of the comparison group sends a source vector
outside the target. No choice of coordinates for the two flags is required. -/
theorem tail_action_crosses_flag [FiniteDimensional k V]
    (G : Subgroup (V ≃ₗ[k] V)) (t : (I × Bool → k) →ₗ[k] V) (A B : Submodule k V)
    (hA : Module.finrank k V < Module.finrank k A + Module.finrank k (LinearMap.range t))
    (hB : Module.finrank k B < Module.finrank k (LinearMap.range t))
    (hshear : ∀ i (b : Bool), ∃ g ∈ G, ∀ x,
      g (t x) = t (x + Pi.single (i,!b) (x (i,b))))
    (hexchange : ∀ i j (b : Bool), ∃ g ∈ G,
      g (t (Pi.single (i,b) 1)) = t (Pi.single (j,b) 1)) :
    ∃ g ∈ G, ∃ z ∈ A, g z ∉ B := by
  classical
  by_contra! hall
  let S : Submodule k (I × Bool → k) :=
    ⨅ g : G, B.comap ((g.val : V →ₗ[k] V).comp t)
  have mem (x : I × Bool → k) : x ∈ S ↔ ∀ g : G, g.val (t x) ∈ B := by
    simp [S]
  have compose (x : I × Bool → k) (hx : x ∈ S) {g : V ≃ₗ[k] V} (hg : g ∈ G)
      (y : I × Bool → k) (hy : g (t x) = t y) : y ∈ S := by
    apply (mem y).mpr
    intro f
    rw [← hy]
    exact (mem x).mp hx (f * ⟨g,hg⟩)
  have hinter : ¬ Disjoint A (LinearMap.range t) := fun h =>
    (not_lt_of_ge (Submodule.finrank_add_finrank_le_of_disjoint h)) hA
  obtain ⟨v,hv,⟨x,hx⟩,hn⟩ : ∃ v ∈ A, v ∈ LinearMap.range t ∧ v ≠ 0 := by
    by_contra! h
    exact hinter (Submodule.disjoint_def.mpr h)
  have hne : x ≠ 0 := by rintro rfl; simp_all
  have ht : S = ⊤ := tail_stable_subspace_eq_top S (fun y hy i b => by
    obtain ⟨g,hg,he⟩ := hshear i b
    exact compose y hy hg _ (he y)) (fun i j b hy => by
    obtain ⟨g,hg,he⟩ := hexchange i j b
    exact compose _ hy hg _ he) ((mem x).mpr (fun g => hx ▸ hall g.val g.property v hv)) hne
  apply (not_le_of_gt hB)
  apply Submodule.finrank_mono
  rintro _ ⟨y,rfl⟩
  exact (mem y).mp (ht ▸ Submodule.mem_top) 1

open PadicField in
/-- Lift the residue calculation to a single member of a specified family
of additive comparisons. Inputs identify the two residue subspaces, realize
the pair moves by that family, and bound its action on the log-shell. -/
theorem exists_comparison_maximizing_order_hulls [FiniteDimensional k V]
    {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharZero L]
    [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] {e : ℤ}
    (he : v p (p:L) = e) (hepos : 0 < e)
    {J : Type*} (F : J → L ≃+ L) (red : L → V)
    (G : Subgroup (V ≃ₗ[k] V)) (t : (I × Bool → k) →ₗ[k] V) (A B : Submodule k V)
    (hA : Module.finrank k V < Module.finrank k A + Module.finrank k (LinearMap.range t))
    (hB : Module.finrank k B < Module.finrank k (LinearMap.range t))
    (hshear : ∀ i (b : Bool), ∃ g ∈ G, ∀ x,
      g (t x) = t (x + Pi.single (i,!b) (x (i,b))))
    (hexchange : ∀ i j (b : Bool), ∃ g ∈ G,
      g (t (Pi.single (i,b) 1)) = t (Pi.single (j,b) 1))
    (hsrc : (A : Set V) ⊆ red '' (orderBall p L 0 : Set L))
    (htgt : ∀ x ∈ orderBall p L (2-e), red x ∈ B)
    (hlift : ∀ g ∈ G, ∃ j, ∀ x ∈ orderBall p L 0, red (F j x) = g (red x))
    (hW : ∀ j x, x ∈ orderBall p L (1-e) → F j x ∈ orderBall p L (1-e)) :
    ∃ j, ∀ h : ℤ, Submodule.span (𝒪 p L) (F j '' (orderBall p L (1-e+h) : Set L)) =
      orderBall p L (1-e+h/e*e) := by
  obtain ⟨g,hg,u,hu,hout⟩ := tail_action_crosses_flag G t A B hA hB hshear hexchange
  obtain ⟨j,hj⟩ := hlift g hg
  obtain ⟨x,hx,rfl⟩ := hsrc hu
  exact ⟨j, all_order_hulls_of_boundary_integer (F j) he hepos (hW j) hx
    (fun h => hout (hj x hx ▸ htgt _ h))⟩

end Residue

section Transvection
variable {k H V : Type*} [Field k] [AddCommGroup H] [Module k H] [AddCommGroup V] [Module k V]

/-- Exact flag test for transvections in a space of allowed directions.
For a fixed admissible source vector, the two forbidden subspaces of
directions cannot cover the whole space unless one of them already does. -/
theorem transvection_crosses_flag_iff (t : H →ₗ[k] V) (test : V →ₗ[k] H →ₗ[k] k)
    (A B : Submodule k V) (hAB : A ≤ B) :
    (∃ w : H, ∃ x ∈ A, x + test x w • t w ∉ B) ↔
      (¬ LinearMap.range t ≤ B) ∧ (¬ A ≤ LinearMap.ker test) := by
  classical
  have cross (x : V) (hx : x ∈ A) (w : H) :
      x + test x w • t w ∉ B ↔ test x w ≠ 0 ∧ t w ∉ B := by
    rw [B.add_mem_iff_right (hAB hx)]
    by_cases h : test x w = 0 <;> simp [h, B.smul_mem_iff]
  constructor
  · rintro ⟨w,x,hx,h⟩
    obtain ⟨hc,ht⟩ := (cross x hx w).mp h
    exact ⟨fun hle => ht (hle ⟨w,rfl⟩), fun hle => hc (DFunLike.congr_fun (hle hx : test x = 0) w)⟩
  · rintro ⟨ht,hc⟩
    obtain ⟨a,ha⟩ : ∃ a, t a ∉ B := by
      by_contra! h
      exact ht (fun _ ⟨w,hw⟩ => hw ▸ h w)
    obtain ⟨x,hx,hn⟩ : ∃ x ∈ A, test x ≠ 0 := by
      by_contra! h
      exact hc h
    obtain ⟨b,hb⟩ : ∃ b, test x b ≠ 0 := by
      by_contra! h
      exact hn (LinearMap.ext h)
    by_cases h₁ : test x a = 0
    · by_cases h₂ : t b ∈ B
      · exact ⟨a+b,x,hx,(cross x hx _).mpr ⟨by simpa [h₁], by simpa [B.add_mem_iff_left h₂]⟩⟩
      · exact ⟨b,x,hx,(cross x hx _).mpr ⟨hb,h₂⟩⟩
    · exact ⟨a,x,hx,(cross x hx _).mpr ⟨h₁,ha⟩⟩

/-- For a perfect pairing on the moving coordinates, each independent
fixed vector can remove one direction. These two strict dimension tests
suffice for a transvection to cross the flag. -/
theorem transvection_crosses_flag_of_dimensions [FiniteDimensional k H] [FiniteDimensional k V]
    (t : H →ₗ[k] V) (ht : Function.Injective t) (test : V →ₗ[k] Module.Dual k H)
    (hs : Function.Surjective test) (A B : Submodule k V) (hAB : A ≤ B)
    (hA : Module.finrank k V < Module.finrank k A + Module.finrank k H)
    (hB : Module.finrank k B < Module.finrank k H) :
    ∃ w : H, ∃ x ∈ A, x + test x w • t w ∉ B := by
  apply (transvection_crosses_flag_iff t test A B hAB).mpr
  constructor
  · intro h
    have hm := Submodule.finrank_mono h
    rw [LinearMap.finrank_range_of_inj ht] at hm
    omega
  · intro h
    have hm := Submodule.finrank_mono h
    have hr := test.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Subspace.dual_finrank_eq] at hr
    omega

/-- A residue direction orthogonal to a primitive integral constraint
has a lift orthogonal to that constraint exactly. -/
theorem lift_direction_in_kernel {R S P Q : Type*} [CommRing R] [CommRing S]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module S Q]
    {f : R →+* S} (red : P →ₛₗ[f] Q) (form : P →ₗ[R] R) (x b : P)
    (hb : form b = 1) (hx : f (form x) = 0) :
    ∃ w, form w = 0 ∧ red w = red x := by
  refine ⟨x - form x • b, ?_, ?_⟩
  · simp [hb]
  · simp [hx]

open PadicField in
/-- If each residue transvection lifts to a comparison fixing the chosen
multiplicative pilot, one such lift fixes the pilot and attains every shell
bound at once. The hypothesis applies only to the allowed directions H. -/
theorem exists_pilot_fixed_maximizing_comparison [FiniteDimensional k H] [FiniteDimensional k V]
    {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] [CharZero L]
    [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] {e : ℤ}
    (he : v p (p:L) = e) (hepos : 0 < e)
    {J : Type*} (F : J → L ≃+ L) (M : J → Lˣ ≃* Lˣ) (r : Lˣ) (red : L → V)
    (t : H →ₗ[k] V) (ht : Function.Injective t) (test : V →ₗ[k] Module.Dual k H)
    (hs : Function.Surjective test) (A B : Submodule k V) (hAB : A ≤ B)
    (hA : Module.finrank k V < Module.finrank k A + Module.finrank k H)
    (hB : Module.finrank k B < Module.finrank k H)
    (hsrc : (A : Set V) ⊆ red '' (orderBall p L 0 : Set L))
    (htgt : ∀ x ∈ orderBall p L (2-e), red x ∈ B)
    (hlift : ∀ w : H, ∃ j, M j r = r ∧ ∀ x ∈ orderBall p L 0,
      red (F j x) = red x + test (red x) w • t w)
    (hW : ∀ j x, x ∈ orderBall p L (1-e) → F j x ∈ orderBall p L (1-e)) :
    ∃ j, M j r = r ∧ ∀ h : ℤ, Submodule.span (𝒪 p L) (F j '' (orderBall p L (1-e+h) : Set L)) =
      orderBall p L (1-e+h/e*e) := by
  obtain ⟨w,u,hu,hout⟩ := transvection_crosses_flag_of_dimensions t ht test hs A B hAB hA hB
  obtain ⟨j,hfix,hj⟩ := hlift w
  obtain ⟨x,hx,rfl⟩ := hsrc hu
  exact ⟨j, hfix, all_order_hulls_of_boundary_integer (F j) he hepos (hW j) hx
    (fun h => hout (hj x hx ▸ htgt _ h))⟩

end Transvection

open Iut.Reconstruction in
/-- Agreement of the actual all-level Kummer classes under group transport
is equivalent to agreement under the multiplicative reciprocity map. -/
theorem pilot_kummer_transport_iff {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    {L L' Ω Ω' : Type u} [Field L] [Field L'] [Field Ω] [Field Ω']
    [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [Algebra ℚ_[p'] L'] [FiniteDimensional ℚ_[p'] L']
    [Algebra L Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] L Ω]
    [Algebra L' Ω'] [Algebra ℚ_[p'] Ω'] [IsScalarTower ℚ_[p'] L' Ω']
    [IsGalois L Ω] [IsGalois L' Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω']
    [Algebra.IsAlgebraic ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p'] Ω']
    (g : (Ω ≃ₐ[L] Ω) ≃ₜ* (Ω' ≃ₐ[L'] Ω')) (r : Lˣ) (s : L'ˣ) :
    H1ZHatGEquivOf g (kummerZHatG p L Ω r) = kummerZHatG p' L' Ω' s ↔
      galEquiv_multEquiv p p' g r = s := by
  have h : H1ZHatGEquivOf g (kummerZHatG p L Ω r) =
      kummerZHatG p' L' Ω' (galEquiv_multEquiv p p' g r) := by
    apply (h1ZHatGAbEquiv p' L' Ω').injective
    rw [h1ZHatGAbEquiv_H1ZHatGEquivOf (p := p) (p' := p'),h1ZHatGAbEquiv_kummerZHatG,
      h1ZHatGAbEquiv_kummerZHatG,multAbEquiv_galEquiv_multEquiv]
  rw [h, (kummerZHatG_injective (p := p') (k := L') (Ω := Ω')).eq_iff]

end
end MochizukiABC
