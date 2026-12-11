import MochizukiABC.TameDescentHull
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
end
end MochizukiABC
