import Iut.Multiradial.PrimeStrip.Full
import Iut.Multiradial.Theater.Capsule
import Iut.Anabelian.CoreOfJ
import MochizukiABC.CanonicalInput
import MochizukiABC.StepXIAudit

/-! Representatives on the underlying mono-analytic prime-strip, the hull of
a correlated family of pure tensors, and arithmetic certificates for the
marked example at 43. See LOCAL_GALOIS_EXAMPLE.md for the global construction. -/

namespace MochizukiABC

open Iut Iut.Frobenioid Iut.Multiradial Iut.Multiradial.PrimeStrip CategoryTheory

noncomputable section

/-- A local group automorphism at one finite place extends to a self-isomorphism
of the full underlying prime-strip by identities at every other place. -/
theorem exists_supported_strip_iso (D : InitialThetaData.{0}) (v : Vnon D)
    (σ : Gv D v ≃ₜ* Gv D v) :
    ∃ f : (DVdashStrip.ofThetaData D).Iso (DVdashStrip.ofThetaData D),
      f.1 v = OrbitObj.equivOfIso σ ∧
      (∀ w, w ≠ v → f.1 w = CategoryTheory.Equivalence.refl) ∧ f.2 = (DVdashStrip.Iso.refl _).2 := by
  classical
  let f := DVdashStrip.Iso.refl (DVdashStrip.ofThetaData D)
  refine ⟨⟨Function.update f.1 v (OrbitObj.equivOfIso σ), f.2⟩, ?_, ?_, rfl⟩
  · exact Function.update_self v _ f.1
  · intro w hw
    exact Function.update_of_ne hw ..

open Theater in
/-- Over the identity on labels, any specified family of local Galois
automorphisms represents a member of the capsule-full poly-isomorphism. -/
theorem galois_family_mem_full_capsule {J : Type} (D : InitialThetaData.{0}) (v : Vnon D)
    (σ : J → (Gv D v ≃ₜ* Gv D v)) :
    ∃ m : CapMor (fun _ : J => DVdash D v) (fun _ : J => DVdash D v)
        (fun _ => Gv D v) (fun _ => Gv D v) (Equiv.refl J).toEmbedding,
      (∀ j, Induces (OrbitObj.equivOfIso (σ j)) (m j)) ∧
      ⟨_, m⟩ ∈ capFullIso _ _ _ _ (Equiv.refl J) := by
  let t (j : J) : GalTriple (DVdash D v) (DVdash D v) (Gv D v) (Gv D v) :=
    ⟨CategoryTheory.Equivalence.refl, CategoryTheory.Equivalence.refl, ContinuousMonoidHom.toContinuousMonoidHom (σ j)⟩
  have h (j : J) : Induces (OrbitObj.equivOfIso (σ j)) (GalMor.mk (t j)) :=
    ⟨t j, σ j, rfl, fun _ => rfl, ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩⟩
  exact ⟨fun j => GalMor.mk (t j), h, _, fun j => ⟨_, h j⟩, rfl⟩

open Iut.LocalConstruct NumberField
open scoped Pointwise

/-- A lower bound on every jointly attained total order bounds the hull of
the whole family, even when the candidate lower bound is never attained. -/
theorem correlated_pureTensor_hull_subset {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] {p : Nat.Primes} {C : ι → Place K}
    (hc : ∀ j, IsOver K p (C j)) (w : ι → FinitePlace K) (hw : ∀ j, C j = .finite (w j))
    (X : Set (∀ j, (completionAt K (w j))ˣ)) (b : ∀ j, (completionAt K (w j))ˣ)
    (hb : ∀ x ∈ X, ∑ j, ordp K (w j) (b j) ≤ ∑ j, ordp K (w j) (x j)) :
    let g (x : ∀ j, (completionAt K (w j))ˣ) := ∏ j, incl p C j _ (hw j) (x j)
    LocalTheory.leastHull (.finite p) C (g '' X) ⊆ g b • integral p C := by
  intro g
  apply LocalTheory.leastHull_subset (isUnit_prod_incl w hw _ fun j => (b j).ne_zero)
  rintro _ ⟨x,hx,rfl⟩
  apply (pureIdeal_subset_iff hc w hw _ _ (fun j => (x j).ne_zero)
    (fun j => (b j).ne_zero)).mpr (hb x hx)
  exact ⟨1, LocalTheory.one_mem_integral K (.finite p) C, mul_one _⟩

/-- A correlated sample family has principal tensor hull as soon as one
sample minimizes the sum of the normalized orders. The individual
coordinates of this sample need not minimize their separate orders. -/
theorem correlated_pureTensor_hull {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] {p : Nat.Primes} {C : ι → Place K}
    (hc : ∀ j, IsOver K p (C j)) (w : ι → FinitePlace K) (hw : ∀ j, C j = .finite (w j))
    (X : Set (∀ j, (completionAt K (w j))ˣ)) {y : ∀ j, (completionAt K (w j))ˣ}
    (hy : y ∈ X) (hmin : ∀ x ∈ X, ∑ j, ordp K (w j) (y j) ≤ ∑ j, ordp K (w j) (x j)) :
    let g (x : ∀ j, (completionAt K (w j))ˣ) := ∏ j, incl p C j _ (hw j) (x j)
    LocalTheory.leastHull (.finite p) C (g '' X) = g y • integral p C := by
  intro g
  apply Set.Subset.antisymm (correlated_pureTensor_hull_subset hc w hw X y hmin)
  intro z hz
  refine Set.mem_iInter.mpr fun b => Set.mem_iInter.mpr fun _ =>
    Set.mem_iInter.mpr fun h => ?_
  obtain ⟨o,ho,hbo⟩ := h ⟨y,hy,rfl⟩
  revert hz
  rintro ⟨a,ha,rfl⟩
  exact ⟨o*a, mul_mem_integral p C ho ha, by
      change b*(o*a) = g y*a
      rw [← mul_assoc, show b*o = g y from hbo]⟩

/-- Rational curves with a common marked torsion completion at 43. -/
def markedCurve43 (t : ℕ) : WeierstrassCurve ℚ := ⟨1,0,0,0,-43^(6*(7*t+1))⟩

theorem markedCurve43_invariants (t : ℕ) :
    let N : ℚ := 43^(6*(7*t+1))
    (markedCurve43 t).c₄ = 1 ∧ (markedCurve43 t).Δ = N * (1 - 432 * N) := by
  dsimp [markedCurve43, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  constructor <;> ring

private theorem markedCurve43_discriminant_neg (t : ℕ) : (markedCurve43 t).Δ < 0 := by
  rw [(markedCurve43_invariants t).2]
  have h : (1:ℚ) ≤ 43^(6*(7*t+1)) := one_le_pow₀ (by norm_num)
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

instance (t : ℕ) : (markedCurve43 t).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  exact (markedCurve43_discriminant_neg t).ne

theorem markedCurve43_j (t : ℕ) : (markedCurve43 t).j = (markedCurve43 t).Δ⁻¹ := by
  simp [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    (markedCurve43_invariants t).1]

theorem markedCurve43_core (t : ℕ) : OrbicurveDataSection.HasCoreUniversally ℚ (markedCurve43 t) := by
  apply Anabelian.hasCoreUniversally_of_j
  intro c hc he
  have hneg := inv_neg''.mpr (markedCurve43_discriminant_neg t)
  rw [← markedCurve43_j, he] at hneg
  simp only [AffOrbicurve.excJ, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> norm_num at hneg

/-- The point count including infinity at 3 and the irreducibility test
for its characteristic polynomial modulo 7, throughout the family. -/
theorem markedCurve43_frobenius (t : ℕ) :
    (Finset.univ.filter fun z : ZMod 3 × ZMod 3 =>
      z.2^2 + z.1*z.2 = z.1^3 - 43^(6*(7*t+1))).card + 1 = 3 ∧
    ∀ x : ZMod 7, x^2 - x + 3 ≠ 0 := by
  rw [show (43 : ZMod 3) = 1 by decide, one_pow]
  decide

/-- Exponents in the maximal-order tensor hull before any Galois action.
The designated factor contributes 6k² and each of k+1 shells contributes -13. -/
theorem markedCurve43_tensor_orders :
    (List.map (fun k : ℤ => 6*k^2 - 13*(k+1)) [1,2,3]) = [-20,-15,2] ∧
    (∀ k ∈ ([1,2,3] : List ℤ), 6*k^2 - 13*(k+1) ≤ 6) ∧
    (7:ℤ) - 2*13 = -19 := by
  refine ⟨by decide, ?_, by decide⟩
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> decide

/-- With every factor included, the sum of the three common bounding-ideal
exponents exceeds the sum of the q-reference exponents by 462t - 79. -/
theorem markedCurve43_packet_deficit (t : ℕ) :
    let m : ℤ := 7*(t:ℤ)+1
    let bound (k : ℤ) := 14*((3*m*k^2)/7) - 13*(k+1)
    bound 1 + bound 2 + bound 3 - 3*(6*m) = 462*(t:ℤ)-79 ∧
      (0 < t → 3*(6*m) < bound 1 + bound 2 + bound 3) := by
  dsimp
  constructor
  · omega
  · intro ht
    omega

/-- Two unmarked primes occur to exact exponent one in the discriminant
factor of the first member with a local tensor deficit (t = 1). -/
theorem markedCurve43_simple_factors :
    let B : ℕ := 432*43^48-1
    B % 347 = 0 ∧ B % 347^2 ≠ 0 ∧ B % 3181 = 0 ∧ B % 3181^2 ≠ 0 := by decide

private theorem mass_of_constant_ramification (D : InitialThetaData.{0}) (p : Nat.Primes)
    (e : ℕ) (hp : Odd (p:ℕ)) (he : e ≤ (p:ℕ)-2)
    (h : ∀ v : LocalTheory.Fiber D.Fmod (.finite p),
      ramIdx D.Kt (LocalTheory.sectPlace D.placeSect v) = e) :
    primeShellMass D p = (1-(e:ℝ)⁻¹)*Real.log p := by
  unfold primeShellMass
  calc
    _ = ∑ v : LocalTheory.Fiber D.Fmod (.finite p),
        LocalTheory.weight D.Fmod (.finite p) v * ((1-(e:ℝ)⁻¹)*Real.log p) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [logShellRadius_tame _ (LocalTheory.residueChar_sectPlace D.placeSect v) hp
        ((h v).trans_le he), h v]
    _ = _ := by rw [← Finset.sum_mul, LocalTheory.weight_sum_one, one_mul]

open Iut.Wall Iut.WallEquiv in
/-- On the first locally deficient member, the marked prime and two
unmarked ramified primes suffice for the global designated comparison.
Only the stated three ramification indices and the pilot size are needed. -/
theorem markedCurve43_global_recovery (D : InitialThetaData.{0}) (hℓ : D.ℓ = 7)
    (hq : D.qPilot.absLogQ ≤ (24/7:ℝ)*Real.log 43)
    (he : ∀ p : Nat.Primes, ∀ e : ℕ, ((p:ℕ),e) ∈ ([(43,14),(347,42),(3181,42)] : List _) →
      ∀ v : LocalTheory.Fiber D.Fmod (.finite p), ramIdx D.Kt (LocalTheory.sectPlace D.placeSect v) = e) :
    SSIneq D ∧ SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) := by
  classical
  let a : Nat.Primes := ⟨43, by decide⟩
  let b : Nat.Primes := ⟨347, by norm_num⟩
  let c : Nat.Primes := ⟨3181, by norm_num⟩
  have ha := mass_of_constant_ramification D a 14 (by decide) (by decide) (he a 14 (by decide))
  have hb := mass_of_constant_ramification D b 42 (by decide) (by decide) (he b 42 (by decide))
  have hc := mass_of_constant_ramification D c 42 (by decide) (by decide) (he c 42 (by decide))
  have hin (p : Nat.Primes) (h : 0 < primeShellMass D p) : p ∈ shellPrimes D :=
    by_contra fun hn => h.ne' (primeShellMass_eq_zero_outside D hn)
  have hsub : ({a,b,c} : Finset Nat.Primes) ⊆ shellPrimes D := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · apply hin; rw [ha]; norm_num [a]; positivity
    · apply hin; rw [hb]; norm_num [b]; positivity
    · apply hin; rw [hc]; norm_num [c]; positivity
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => StepXIAudit.primeShellMass_nonneg D p)
  rw [Finset.sum_insert (by decide : a ∉ ({b,c} : Finset _)),
    Finset.sum_insert (by decide : b ∉ ({c} : Finset _)), Finset.sum_singleton, ha,hb,hc] at hsum
  change (1-(14:ℝ)⁻¹)*Real.log 43 + ((1-(42:ℝ)⁻¹)*Real.log 347 +
    (1-(42:ℝ)⁻¹)*Real.log 3181) ≤ _ at hsum
  have hprod := Real.log_le_log (by positivity : (0:ℝ) < 43^7)
    (by norm_num : (43:ℝ)^7 ≤ (347*3181)^2)
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at hprod
  norm_num at hsum hprod
  have hn : nC D = 3 := by
    have h : 2*nC D+1 = D.ℓ := Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
    omega
  have hs : SSIneq D := by
    apply (ssIneq_iff_primeShellMass D).2
    rw [hn, sFactor_eq (by decide), hℓ]
    norm_num
    linarith only [hsum,hq,hprod,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 43),
      Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi),Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  exact ⟨hs,(simultaneousInputVolume_iff_ss D).mpr hs,variant_of_ss D hs⟩

end

end MochizukiABC
