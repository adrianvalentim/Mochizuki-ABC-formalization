import MochizukiABC.PacketDeterminant
import MochizukiABC.BaseLabel

/-! # Positive tensor powers for the finite relative determinant

IUT III, Remark 3.9.5(vii), (Ob3-1)–(Ob3-3) calls for a determinant
normalized relative to the structure sheaf. On fixed finite packet summands
we clear the denominators of the prescribed weights and ranks. The product
of relative determinants then responds to a base-line twist by an exact
power, and its normalized degree recovers the weighted log-volume.
-/
namespace MochizukiABC
open Iut Iut.LocalConstruct NumberField
open scoped Pointwise
noncomputable section

section Weights
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (m r : I → ℕ)

/-- Multiplicity of a summand in the determinant tensor product. -/
def summandPower (i : I) : ℕ := m i * ∏ j ∈ Finset.univ.erase i, r j

theorem summandPower_pos (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) (i : I) :
    0 < summandPower m r i :=
  Nat.mul_pos (hm i) (Finset.prod_pos fun j _ => hr j)

/-- Common power of the base line when each summand of rank r is twisted. -/
def baseLinePower : ℕ := (∑ i, m i) * ∏ i, r i

private theorem power_mul_rank (i : I) :
    summandPower m r i * r i = m i * ∏ j, r j := by
  rw [summandPower, mul_assoc, mul_comm _ (r i), Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private theorem sum_power_rank : ∑ i, summandPower m r i * r i = baseLinePower m r := by
  simp only [power_mul_rank, baseLinePower, Finset.sum_mul]

end Weights

section Determinant
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (B : Type*) [Field B] (A : I → Type*) [∀ i, CommRing (A i)]
variable [∀ i, Algebra B (A i)]
local notation "r" => fun i => Module.finrank B (A i)

/-- Product of determinants of multiplication over the common base. A
generator is measured relative to the unscaled maximal-order lattice. -/
def weightedPacketNorm (m : I → ℕ) (x : ∀ i, A i) : B :=
  ∏ i, (Algebra.norm B (x i)) ^ summandPower m r i

/-- Tensoring every summand with the same base line multiplies the output
by precisely the common power of its scalar, as an element of the base field. -/
theorem weightedPacketNorm_twist (m : I → ℕ) (x : ∀ i, A i) (b : B) :
    weightedPacketNorm B A m (fun i => algebraMap B (A i) b * x i) =
      b ^ baseLinePower m r * weightedPacketNorm B A m x := by
  simp only [weightedPacketNorm, map_mul, Algebra.norm_algebraMap, mul_pow, Finset.prod_mul_distrib,
    ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← sum_power_rank m r]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

variable (p : Nat.Primes) [Algebra ℚ_[p] B] [FiniteDimensional ℚ_[p] B]
variable [∀ i, Algebra ℚ_[p] (A i)] [∀ i, IsScalarTower ℚ_[p] B (A i)]
variable [∀ i, Nontrivial (A i)] [∀ i, FiniteDimensional B (A i)]

/-- The field norm of this single weighted determinant gives precisely the
weighted mean of the rank-normalized rational determinants of the summands. -/
theorem weightedPacketNorm_degree (m : I → ℕ) (hm : 0 < ∑ i, m i)
    (x : ∀ i, (A i)ˣ) :
    Real.log ‖Algebra.norm ℚ_[p] (weightedPacketNorm B A m (fun i => (x i : A i)))‖ /
      ((baseLinePower m r : ℝ) * Module.finrank ℚ_[p] B) =
      ∑ i, ((m i : ℝ) / ↑(∑ j, m j)) *
        (Real.log ‖Algebra.norm ℚ_[p] (x i : A i)‖ / Module.finrank ℚ_[p] (A i)) := by
  let d := Module.finrank ℚ_[p] B
  have hlog (i : I) : ‖Algebra.norm ℚ_[p] (x i : A i)‖ ≠ 0 :=
    (norm_pos_iff.mpr (((x i).isUnit.map (Algebra.norm ℚ_[p])).ne_zero)).ne'
  have hp (i : I) : 0 < r i := Module.finrank_pos
  have hd : 0 < d := Module.finrank_pos
  have hM : 0 < baseLinePower m r := Nat.mul_pos hm (Finset.prod_pos fun i _ => hp i)
  unfold weightedPacketNorm
  simp only [map_prod, map_pow, Algebra.norm_norm, norm_prod, norm_pow]
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (hlog i)), Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow, ← Module.finrank_mul_finrank ℚ_[p] B (A i)]
  have he : (summandPower m r i : ℝ) * (r i : ℝ) = (m i : ℝ) * ↑(∏ j, r j) := by
    exact_mod_cast power_mul_rank m r i
  have hsum : (↑(∑ j, m j) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hprod : (↑(∏ j, r j) : ℝ) ≠ 0 := by exact_mod_cast (Finset.prod_pos fun i _ => hp i).ne'
  change _ / (↑(baseLinePower m r) * (d : ℝ)) = _ * (_ / ↑(d * r i))
  rw [baseLinePower, Nat.cast_mul, Nat.cast_mul]
  field_simp [hsum,hprod,show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne',
    show (r i : ℝ) ≠ 0 by exact_mod_cast (hp i).ne']
  linear_combination (Real.log ‖Algebra.norm ℚ_[p] (x i : A i)‖) * he

end Determinant

section Rank
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (p : Nat.Primes)
private theorem completion_rank_le {w : FinitePlace K} (hw : residueChar w = p) :
    letI := padicAlgebra hw
    Module.finrank ℚ_[p] (completionAt K w) ≤ Module.finrank ℚ K := by
  letI := padicAlgebra hw
  let b := Module.finBasis ℚ K
  let f : (Fin (Module.finrank ℚ K) → ℚ_[p]) →ₗ[ℚ_[p]] completionAt K w :=
    Fintype.linearCombination ℚ_[p] fun i => ((b i : K) : completionAt K w)
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact span_range_finBasis_eq_top hw
  simpa using f.finrank_le_finrank_of_surjective hf
private theorem packet_rank_le (c : ι → Place K) (hc : ∀ j, IsOver K p (c j)) :
    Module.finrank ℚ_[p] (Tensor K (.finite p) c) ≤ (Module.finrank ℚ K) ^ Fintype.card ι := by
  classical
  change Module.finrank (baseField (.finite p)) _ ≤ _
  rw [finrank_tensor_eq_card]
  change Fintype.card (∀ j, Fin (Module.finrank ℚ_[p] (Factor K p (c j)))) ≤ _
  simp only [Fintype.card_pi, Fintype.card_fin]
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun j _ => ?_
  letI := padicAlgebra (hc j).residueChar_finPart
  rw [← (factorAlgEquiv p (c j) (hc j)).toLinearEquiv.finrank_eq]
  exact completion_rank_le p (hc j).residueChar_finPart
end Rank

private def padicInclAt {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (p : Nat.Primes) (C : ι → Place K) (α : ι) (hα : IsOver K p (C α))
    (w : FinitePlace K) (hw : C α = .finite w) :
    letI := padicAlgebra ((isOver_finite_iff p w).mp (hw ▸ hα))
    completionAt K w →ₐ[ℚ_[p]] Tensor K (.finite p) C := by
  obtain rfl := eq_finPart hw
  letI := padicAlgebra hα.residueChar_finPart
  exact (inclFactor p C α).comp (factorAlgEquiv p (C α) hα).toAlgHom

open Iut.LocalTheory Iut.Wall

variable (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
local notation "L" => InitialThetaData.Lab (nC D) i
local notation "V" => Fiber D.Fmod (RationalPlace.finite p)
local notation "C" => tuple D.placeSect (RationalPlace.finite p)
local notation "T" => fun c : L → V => LocalConstruct.Tensor D.Kt (RationalPlace.finite p) (C c)
variable (α : InitialThetaData.Lab (nC D) i) (v : Fiber D.Fmod (.finite p))
local notation "B" => completionAt D.Kt (sectPlace D.placeSect v)

open scoped Classical

/-- Inclusion of the fixed base field into its tensor slot. -/
def fixedBaseIncl (c : L → V) :
    letI := padicAlgebra (residueChar_sectPlace D.placeSect v)
    B →ₐ[ℚ_[p]] T (Function.update c α v) := by
  letI := padicAlgebra (residueChar_sectPlace D.placeSect v)
  let t := Function.update c α v
  have hw : C t α = Place.finite (sectPlace D.placeSect v) := by
    rw [tuple_finite D.placeSect t α]
    simp only [t, Function.update_self]
    rfl
  exact padicInclAt p (C t) α (tuple_isOver D.placeSect p t α) (sectPlace D.placeSect v) hw

private def tupleMultiplicity (c : L → V) : ℕ := ∏ j, localDeg D.Fmod (fiberPlace D.Fmod (c j))

private theorem multiplicity_weight (c : L → V) :
    (tupleMultiplicity D i p c : ℝ) = tupleWeight (.finite p) c *
      (Module.finrank ℚ D.Fmod : ℝ) ^ Fintype.card L := by
  unfold tupleMultiplicity tupleWeight
  simp only [weight_finite_eq, placeWeight, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Nat.cast_prod]
  field_simp [show (Module.finrank ℚ D.Fmod : ℝ) ≠ 0 from (LocalTheory.finrank_pos _).ne']

/-- Upper bound for clearing the weights and all relative ranks in one capsule,
independent of the prime, base place and chosen label. -/
private def capsulePowerBound : ℕ :=
  let count := (Module.finrank ℚ D.Fmod) ^ Fintype.card L
  let rank := (Module.finrank ℚ D.Kt) ^ Fintype.card L
  count * rank ^ count

/-- One denominator valid at every finite place and every capsule on D. -/
def finiteDetPower : ℕ := ∏ i : Fin (nC D), (capsulePowerBound D i).factorial

theorem finiteDetPower_pos : 0 < finiteDetPower D :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

/-- For each base place, positive integral tensor powers of the actual
relative determinants realize the product-weight reading. The power depends
only on D and works across all base places, finite primes and capsules. -/
theorem exists_weighted_base_determinant :
    let fix := fun c : L → V => Function.update c α v
    letI := padicAlgebra (residueChar_sectPlace D.placeSect v)
    let M := finiteDetPower D
    ∃ det : (∀ c : L → V, T (fix c)) → B,
      det (fun _ => 1) = 1 ∧
      (∀ (x : ∀ c, T (fix c)) (b : B), det (fun c => fixedBaseIncl D i p α v c b * x c) =
        b ^ M * det x) ∧
      ∀ x : ∀ t : L → V, (T t)ˣ,
        Real.log ‖Algebra.norm ℚ_[p] (det (fun c => (x (fix c) : T (fix c))))‖ /
          ((M : ℝ) * Module.finrank ℚ_[p] B) =
        baseMean (weight D.Fmod (.finite p)) α v (fun t => packetDetDegree p (C t) (x t : T t)) := by
  let fix := fun c : L → V => Function.update c α v
  let A := fun c : L → V => T (fix c)
  let m := tupleMultiplicity D i p
  letI := padicAlgebra (residueChar_sectPlace D.placeSect v)
  letI := finite_padicAlgebra (residueChar_sectPlace D.placeSect v)
  letI (c : L → V) : Algebra B (A c) := (fixedBaseIncl D i p α v c).toRingHom.toAlgebra
  letI (c : L → V) : IsScalarTower ℚ_[p] B (A c) :=
    IsScalarTower.of_algebraMap_eq fun a => ((fixedBaseIncl D i p α v c).commutes a).symm
  letI (c : L → V) : Nontrivial (A c) :=
    nontrivial_tensor p (C (fix c)) (tuple_isOver D.placeSect p (fix c))
  letI (c : L → V) : FiniteDimensional B (A c) := Module.Finite.of_restrictScalars_finite ℚ_[p] B _
  have hd : 0 < (Module.finrank ℚ D.Fmod : ℝ) ^ Fintype.card L := pow_pos (LocalTheory.finrank_pos _) _
  have hm : (↑(∑ c, m c) : ℝ) = (Module.finrank ℚ D.Fmod : ℝ) ^ Fintype.card L := by
    simp only [m, Nat.cast_sum, multiplicity_weight, ← Finset.sum_mul,
      show (∑ c : L → V, tupleWeight _ c) = 1 from sum_prod_tuple_eq_one _ (weight_sum_one _ _), one_mul]
  have hm0 : 0 < ∑ c, m c := by exact_mod_cast (hm.symm ▸ hd)
  let r (c : L → V) := Module.finrank B (A c)
  have hr (c : L → V) : 0 < r c := Module.finrank_pos
  let W := (Module.finrank ℚ D.Fmod) ^ Fintype.card L
  let R := (Module.finrank ℚ D.Kt) ^ Fintype.card L
  have hW : ∑ c, m c = W := by exact_mod_cast hm
  have hcount : Fintype.card (L → V) ≤ W := by
    rw [← hW]
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (L → V))) (fun c _ =>
        (show 1 ≤ m c from Finset.prod_pos fun j _ => localDeg_pos (fiberPlace D.Fmod (c j)))))
  have hrle (c : L → V) : r c ≤ R := by
    calc
      _ ≤ Module.finrank ℚ_[p] B * r c := Nat.le_mul_of_pos_left _ Module.finrank_pos
      _ = Module.finrank ℚ_[p] (A c) := Module.finrank_mul_finrank ℚ_[p] B (A c)
      _ ≤ R := packet_rank_le p _ (tuple_isOver D.placeSect p (fix c))
  have hR : 0 < R := pow_pos Module.finrank_pos _
  have hbound : baseLinePower m r ≤ capsulePowerBound D i := by
    change (∑ c, m c) * (∏ c, r c) ≤ W * R^W
    rw [hW]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ ∏ _c : L → V, R := Finset.prod_le_prod' fun c _ => hrle c
      _ = R ^ Fintype.card (L → V) := by simp
      _ ≤ R ^ W := Nat.pow_le_pow_right hR hcount
  let M := baseLinePower m r
  have hM : 0 < M := Nat.mul_pos hm0 (Finset.prod_pos fun c _ => hr c)
  have hdvd : M ∣ finiteDetPower D := (Nat.dvd_factorial hM hbound).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  obtain ⟨k,hk⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := Nat.eq_zero_of_le_zero h
    simpa [hk, hz] using finiteDetPower_pos D
  let det := weightedPacketNorm B A m
  refine ⟨fun y => (det y)^k, by simp [det, weightedPacketNorm], fun y b => ?_, fun x => ?_⟩
  · have htw : det (fun c => fixedBaseIncl D i p α v c b * y c) = b ^ M * det y :=
      weightedPacketNorm_twist B A m y b
    change det (fun c => fixedBaseIncl D i p α v c b * y c) ^ k = b ^ finiteDetPower D * (det y)^k
    rw [htw, mul_pow, ← pow_mul, ← hk]
  · change Real.log ‖Algebra.norm ℚ_[p] ((det (fun c => (x (fix c) : A c))) ^ k)‖ / _ = _
    rw [map_pow, norm_pow, Real.log_pow, hk, Nat.cast_mul]
    have hcancel (a d : ℝ) : (k : ℝ)*a / (((M : ℝ)*k)*d) = a/((M : ℝ)*d) := by
      rw [mul_right_comm (M:ℝ), mul_comm _ (k:ℝ), mul_div_mul_left _ _ (by exact_mod_cast hkpos.ne')]
    rw [hcancel, weightedPacketNorm_degree B A p m hm0 (fun c => x (fix c))]
    unfold baseMean
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hm, show (m c : ℝ) = _ from multiplicity_weight D i p c, mul_div_cancel_right₀ _ hd.ne']
    rfl


/-- The determinant of the genuine q-line in a marked slot reads the Tate
root in that slot, before any averaging over places. -/
theorem packetDetDegree_qLine (lab : ∀ k, InitialThetaData.Lab (nC D) k) (c : L → V) :
    packetDetDegree p (C c) (powElt D (fun _ => 1) lab i p c) = baseQDegree D p (c (lab i)) := by
  let W := fun j => sectPlace D.placeSect (c j)
  let y : ∀ j, completionAt D.Kt (W j) :=
    Function.update (fun _ => 1) (lab i) (D.qroot (W (lab i)))
  have hy (j) : y j ≠ 0 := by
    by_cases h : j = lab i
    · subst j
      simpa [y] using D.qroot_ne_zero (W (lab i))
    · simp [y, Function.update_of_ne h]
  have ht := packetDetDegree_pure p (C c) (tuple_isOver D.placeSect p c) W
    (tuple_finite D.placeSect c) y hy
  have hyprod : (∏ j, LocalConstruct.incl p (C c) j (W j) (tuple_finite D.placeSect c j) (y j)) =
      powElt D (fun _ => 1) lab i p c := by
    rw [Finset.prod_eq_single (lab i)]
    · simp only [y, Function.update_self, powElt, pow_one]
      rfl
    · intro j _ hj
      simp [y, Function.update_of_ne hj]
    · simp
  have hysum : (∑ j, ordp D.Kt (W j) (y j)) =
      ordp D.Kt (W (lab i)) (D.qroot (W (lab i))) := by
    rw [Finset.sum_eq_single (lab i)]
    · simp [y]
    · intro j _ hj
      simp [y, Function.update_of_ne hj, ordp]
    · simp
  rw [hyprod, hysum] at ht
  exact ht

/-- The normalized product-weight determinant retains the local q coefficient
when the marked slot is the base, and otherwise takes its one-place mean. -/
theorem baseMean_qDeterminant (lab : ∀ k, InitialThetaData.Lab (nC D) k) :
    baseMean (weight D.Fmod (.finite p)) α v (fun c => packetDetDegree p (C c)
      (powElt D (fun _ => 1) lab i p c)) =
      if lab i = α then baseQDegree D p v else
        ∑ t, weight D.Fmod (.finite p) t * baseQDegree D p t := by
  simp_rw [packetDetDegree_qLine]
  exact baseMean_coord _ (weight_sum_one _ _) α (lab i) v _

/-- The same normalized determinant can read all designated theta hulls
at this fixed base place, while taking a twist from that place to its M-th
power in the field itself. Each input is a generator of the actual hull. -/
theorem exists_weighted_designated_determinant :
    let fix := fun c : L → V => Function.update c α v
    letI := padicAlgebra (residueChar_sectPlace D.placeSect v)
    let M := finiteDetPower D
    ∃ det : (∀ c : L → V, T (fix c)) → B,
      det (fun _ => 1) = 1 ∧
      (∀ (x : ∀ c, T (fix c)) (b : B), det (fun c => fixedBaseIncl D i p α v c b * x c) =
        b ^ M * det x) ∧
      ∀ labels : ∀ k, InitialThetaData.Lab (nC D) k, ∃ x : ∀ t : L → V, (T t)ˣ,
        (∀ t, proj D.placeSect (.finite p) t ((hullOf D (thetaImage D labels) i).region (.finite p)) =
          (x t : T t) • LocalConstruct.integral p (C t)) ∧
        Real.log ‖Algebra.norm ℚ_[p] (det (fun c => (x (fix c) : T (fix c))))‖ /
          ((M : ℝ) * Module.finrank ℚ_[p] B) =
        baseMean (weight D.Fmod (.finite p)) α v (fun t => labelHullVolume D i (.finite p) t {labels i}) := by
  obtain ⟨det,h1,ht,hd⟩ := exists_weighted_base_determinant D i p α v
  refine ⟨det,h1,ht,fun labels => ?_⟩
  choose x hx using fun t => (designatedHull_base_determinant D i p t labels).1
  refine ⟨x,hx,(hd x).trans (congrArg (baseMean _ α v) (funext fun t => ?_))⟩
  have hg := (designatedHull_base_determinant D i p t labels).2 (x t) (hx t) α
  dsimp only at hg
  rw [norm_basePacketNorm p (C t) α (tuple_isOver D.placeSect p t α) (x t : T t)] at hg
  refine hg.trans ?_
  rw [show proj D.placeSect (.finite p) t ((hullOf D (thetaImage D labels) i).region (.finite p)) = _ from
    proj_hull_productRegion D.placeSect _ i (.finite p) _
      (fun b => D.thetaComponentOn_admissible _ i {labels i} (Set.singleton_nonempty _) (.finite p) b) _]
  rfl

/-- Recombining the local fixed-base readings with the weights of their
base places gives the actual designated finite packet volume. -/
theorem thetaPacket_eq_sum_baseMean (labels : ∀ k, InitialThetaData.Lab (nC D) k) :
    (vol D.placeSect (nC D)).packetVol i (.finite p) ((hullOf D (thetaImage D labels) i).region (.finite p)) =
      ∑ v, weight D.Fmod (.finite p) v * baseMean (weight D.Fmod (.finite p)) α v
        (fun t => labelHullVolume D i (.finite p) t {labels i}) := by
  rw [sum_baseMean _ (weight_sum_one _ _), packetVol_eq]
  refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
  rw [show proj D.placeSect (.finite p) t ((hullOf D (thetaImage D labels) i).region (.finite p)) = _ from
    proj_hull_productRegion D.placeSect _ i (.finite p) _
      (fun b => D.thetaComponentOn_admissible _ i {labels i} (Set.singleton_nonempty _) (.finite p) b) _]
  rfl

end
end MochizukiABC
