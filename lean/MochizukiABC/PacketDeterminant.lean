import MochizukiABC.CanonicalInput
import Iut.Concrete.LocalConstruct.PacketDifferent
import Mathlib.RingTheory.Norm.Transitivity

/-! # Relative determinant of a finite tensor packet

For the principal lattices occurring in the designated-label hull the
determinant of multiplication compares the lattice with the maximal order.
We compute it before averaging over any places or labels.
-/

namespace MochizukiABC

open Iut Iut.LocalConstruct NumberField
open scoped Pointwise

noncomputable section

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable (p : Nat.Primes) (c : ι → Place K)
local notation "T" => Tensor K (RationalPlace.finite p) c

/-- Multiplication by an integral element has integral determinant. -/
theorem packet_norm_le_one_of_integral {a : T} (ha : a ∈ integral p c) :
    ‖Algebra.norm ℚ_[p] a‖ ≤ 1 := by
  classical
  haveI := finite_integralClosure p c
  letI := isScalarTower_padicInt_tensor p c
  obtain ⟨n, b, hb, hrepr⟩ := @PadicLogVolume.exists_basis_isIntegral p T _ _ _ (isScalarTower_padicInt_tensor p c) _ _
  let B : Matrix (Fin n) (Fin n) ℤ_[p] := fun i j =>
    ⟨Algebra.leftMulMatrix b a i j, by
      rw [Algebra.leftMulMatrix_eq_repr_mul]
      exact hrepr _ (IsIntegral.mul ha (hb j)) i⟩
  have heq : algebraMap ℤ_[p] ℚ_[p] B.det = Algebra.norm ℚ_[p] a := by
    rw [RingHom.map_det, Algebra.norm_eq_matrix_det b]
    rfl
  rw [← heq]
  exact PadicInt.norm_le_one _

private def detUnit : Tˣ →* ℚ_[p]ˣ := Units.map (Algebra.norm ℚ_[p])

private theorem norm_detUnit_stabilizer (u : Tˣ) (hu : (u : T) • integral p c = integral p c) :
    ‖(detUnit p c u : ℚ_[p])‖ = 1 := by
  have h1 : (1 : T) ∈ integral p c := LocalTheory.one_mem_integral K (.finite p) c
  have hmem : (u : T) ∈ integral p c := hu ▸ ⟨1, h1, mul_one _⟩
  obtain ⟨z, hz, heq⟩ := (show (1 : T) ∈ (u : T) • integral p c by rwa [hu])
  have hinv : ((u⁻¹ : Tˣ) : T) = z := by
    change (u : T) * z = 1 at heq
    simpa [← mul_assoc] using congrArg (fun t : T => (↑u⁻¹ : T) * t) heq.symm
  have hi := packet_norm_le_one_of_integral p c (hinv.symm ▸ hz)
  change ‖(detUnit p c u⁻¹ : ℚ_[p])‖ ≤ 1 at hi
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at hi
  exact le_antisymm (packet_norm_le_one_of_integral p c hmem)
    ((inv_le_one₀ (norm_pos_iff.mpr (detUnit p c u).ne_zero)).mp hi)

/-- The log of the determinant of multiplication, divided by the packet rank. -/
def packetDetDegree (a : T) : ℝ :=
  Real.log ‖Algebra.norm ℚ_[p] a‖ / Module.finrank ℚ_[p] T

/-- Normalized relative determinant on a product of elementary scalings. -/
theorem packetDetDegree_pure (hc : ∀ j, IsOver K p (c j))
    (w : ι → FinitePlace K) (h : ∀ j, c j = Place.finite (w j))
    (y : ∀ j, completionAt K (w j)) (hy : ∀ j, y j ≠ 0) :
    packetDetDegree p c (∏ j, incl p c j (w j) (h j) (y j)) =
      -(∑ j, ordp K (w j) (y j)) * Real.log p := by
  obtain ⟨N, hN, M, hM, u, hu0, hu, hpow⟩ := prod_incl_pow_eq hc w h y hy
  let Z := (isUnit_prod_incl (p := p) (c := c) w h y hy).unit
  let U := (isUnit_prod_incl (p := p) (c := c) w h u hu0).unit
  have hZ : Z ^ N = primeUnit p c ^ M * U := Units.ext hpow
  have hU := norm_detUnit_stabilizer p c U (prod_incl_smul_integral_eq hc w h u hu0 (by simp [hu]))
  have hp : ‖(detUnit p c (primeUnit p c) : ℚ_[p])‖ = ((p : ℝ)⁻¹) ^ Module.finrank ℚ_[p] T := by
    change ‖Algebra.norm ℚ_[p] ((primeUnit p c : Tˣ) : T)‖ = _
    rw [val_primeUnit, ← map_natCast (algebraMap ℚ_[p] T), Algebra.norm_algebraMap, norm_pow,
      Padic.norm_p]
  have hlog := congrArg (fun a : Tˣ => Real.log ‖(detUnit p c a : ℚ_[p])‖) hZ
  simp only [map_pow, map_mul, map_zpow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_zpow_eq_zpow_val, norm_pow, norm_mul, norm_zpow] at hlog
  rw [hU, mul_one, hp] at hlog
  simp only [Real.log_zpow, Real.log_pow, Real.log_inv, hM] at hlog
  have hd : 0 < (Module.finrank ℚ_[p] T : ℝ) := by exact_mod_cast finrank_tensor_finite_pos p hc
  change Real.log ‖(detUnit p c Z : ℚ_[p])‖ / _ = _
  apply (div_eq_iff hd.ne').mpr
  apply mul_left_cancel₀ (show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne')
  rw [hlog]
  ring

/-- A change of generator of the same fractional maximal-order ideal leaves
the absolute value of the determinant unchanged. -/
theorem packet_norm_eq_of_lattice_eq (a b : Tˣ)
    (h : (a : T) • integral p c = (b : T) • integral p c) :
    ‖Algebra.norm ℚ_[p] (a : T)‖ = ‖Algebra.norm ℚ_[p] (b : T)‖ := by
  have hu : ((b⁻¹ * a : Tˣ) : T) • integral p c = integral p c := by
    rw [Units.val_mul, mul_smul, h, ← mul_smul, Units.inv_mul, one_smul]
  have hn := norm_detUnit_stabilizer p c (b⁻¹ * a) hu
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv,
    inv_mul_eq_div] at hn
  exact (div_eq_one_iff_eq (norm_pos_iff.mpr (detUnit p c b).ne_zero).ne').mp hn

/-- Determinant of multiplication over the completion in the chosen factor.
The relative lattice is measured against the same packet's maximal order. -/
def basePacketNorm (α : ι) (hα : IsOver K p (c α)) (x : T) :
    completionAt K (finPart K (c α)) :=
  letI := padicAlgebra hα.residueChar_finPart
  let f := (inclFactor p c α).comp (factorAlgEquiv p (c α) hα).toAlgHom
  letI := f.toRingHom.toAlgebra
  Algebra.norm (completionAt K (finPart K (c α))) x

/-- Restricting the determinant line at any chosen factor to the rational
prime gives exactly the determinant computed on the rational packet. -/
theorem norm_basePacketNorm (α : ι) (hα : IsOver K p (c α)) (x : T) :
    letI := padicAlgebra hα.residueChar_finPart
    Algebra.norm ℚ_[p] (basePacketNorm p c α hα x) = Algebra.norm ℚ_[p] x := by
  letI := padicAlgebra hα.residueChar_finPart
  let f := (inclFactor p c α).comp (factorAlgEquiv p (c α) hα).toAlgHom
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower ℚ_[p] (completionAt K (finPart K (c α))) T :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  exact Algebra.norm_norm

/-- For an actual orbit hull, *every* unit generating the hull gives its
Haar log-volume by the normalized determinant of multiplication. -/
theorem packetDetDegree_orbitHull (hc : ∀ j, IsOver K p (c j))
    (s : ∀ j, completionAt K (finPart K (c j))) (hs : ∀ j, s j ≠ 0)
    (a : Tˣ) (ha : LocalTheory.leastHull (.finite p) c (orbitPacket c s) =
      (a : T) • integral p c) :
    packetDetDegree p c (a : T) =
      componentVol (.finite p) c (LocalTheory.leastHull (.finite p) c (orbitPacket c s)) := by
  obtain ⟨y,hy,_,he⟩ := orbitPacket_hull_generator c hc s hs
  let b := (isUnit_prod_incl (p := p) _ (hW hc) y hy).unit
  have hab : (a : T) • integral p c = (b : T) • integral p c := ha.symm.trans he
  unfold packetDetDegree
  rw [packet_norm_eq_of_lattice_eq p c a b hab]
  change packetDetDegree p c (∏ j, incl p c j _ (hW hc j) (y j)) = _
  rw [packetDetDegree_pure p c hc _ (hW hc) y hy, he]
  exact (componentVol_prod_incl_smul_integral hc _ (hW hc) y hy).symm

open Iut.Wall Iut.LocalTheory in
/-- For each designated theta tuple there is a generator of the hull.
Every such generator has the same relative determinant degree at each
choice of base label, after restriction of scalars to the rational prime. -/
theorem designatedHull_base_determinant (D : InitialThetaData.{0}) (i : Fin (nC D))
    (p : Nat.Primes) (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))
    (labels : ∀ i, InitialThetaData.Lab (nC D) i) :
    let C := tuple D.placeSect (.finite p) c
    let H := proj D.placeSect (.finite p) c ((hullOf D (thetaImage D labels) i).region (.finite p))
    (∃ a : (LocalConstruct.Tensor D.Kt (.finite p) C)ˣ, H = (↑a) • LocalConstruct.integral p C) ∧
      ∀ (a : (LocalConstruct.Tensor D.Kt (.finite p) C)ˣ), H = (↑a) • LocalConstruct.integral p C →
        ∀ α, let hα : IsOver D.Kt p (C α) := tuple_isOver D.placeSect p c α
             letI := padicAlgebra hα.residueChar_finPart
             Real.log ‖Algebra.norm ℚ_[p] (basePacketNorm p C α hα (↑a))‖ /
               Module.finrank ℚ_[p] (LocalConstruct.Tensor D.Kt (.finite p) C) = LocalConstruct.componentVol (.finite p) C H := by
  let C := tuple D.placeSect (.finite p) c
  have hc := tuple_isOver D.placeSect p c
  let s := inputFactors D i p c (labels i) ((i.val+1)^2)
  have hs := inputFactors_ne_zero D i p c (labels i) ((i.val+1)^2)
  dsimp only
  rw [theta_component]
  constructor
  · obtain ⟨y,hy,_,he⟩ := orbitPacket_hull_generator C hc s hs
    exact ⟨(isUnit_prod_incl (p := p) _ (hW hc) y hy).unit,he⟩
  · intro a ha α
    rw [norm_basePacketNorm]
    exact packetDetDegree_orbitHull p C hc s hs a ha

end
end MochizukiABC
