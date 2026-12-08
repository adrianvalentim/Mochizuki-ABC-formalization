import Iut.WallEquiv.Gap

/-! # A local upper bound for the enlargement from (Ind2)

At the designated place write v for the order of the theta multiplier and
a, b for the two exponents of the local log-lattice sandwich. The scaled
tensor log-shell lies in p^⌊v−a−b⌋ times the original tensor log-shell.
Every allowed automorphism preserves that outer lattice. Taking its hull
bounds the volume gained from the union of the automorphism images.
-/

namespace MochizukiABC

open Iut Iut.Wall Iut.LocalTheory NumberField
open scoped Pointwise

noncomputable section

private theorem images_subset_prime_smul {K : Type} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] {p : Nat.Primes} {C : ι → Place K}
    (hC : ∀ j, LocalConstruct.IsOver K p (C j)) (l : ι) (w : FinitePlace K) (hw : C l = .finite w)
    (x : completionAt K w) (hx : x ≠ 0) :
    let m := ⌊ordp K w x - (logLatticeA (residueChar w) (ramIdx K w) +
      logLatticeB (residueChar w) (ramIdx K w))⌋
    (⋃ φ ∈ indAut K (.finite p) C, φ '' (incl K p C l w hw x • shell K p C)) ⊆
      ((LocalConstruct.primeUnit p C ^ m : (Tensor K (.finite p) C)ˣ) : Tensor K (.finite p) C) •
        shell K p C := by
  obtain rfl : w = LocalConstruct.finPart K (C l) := LocalConstruct.eq_finPart hw
  let m := LocalConstruct.shellExp (c := C) l x
  let t := ((p : ℕ) : ℚ_[p]) ^ m
  have hscalar : algebraMap ℚ_[p] (Tensor K (.finite p) C) t =
      ((LocalConstruct.primeUnit p C ^ m : (Tensor K (.finite p) C)ˣ) : _) := by
    rw [← LocalConstruct.incl_padicEmb hC l t]
    dsimp only [t]
    rw [map_zpow₀, map_natCast]
    exact LocalConstruct.incl_natCast_prime_zpow _ _ _ _
  apply Set.iUnion₂_subset
  intro φ hφ
  have h := (Set.image_mono (f := φ) (LocalConstruct.incl_smul_tensorLogShell_subset hC l x hx)).trans_eq
    (LocalConstruct.image_smul_tensorLogShell (LocalConstruct.tensorAut_subset_latticeAut p C hφ) t)
  apply h.trans
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, hy, ?_⟩
  change (↑(LocalConstruct.primeUnit p C ^ m) : Tensor K (.finite p) C) * y = t • y
  rw [← hscalar, Algebra.smul_def]

/-- The order of the designated multiplier q_w raised to the square of the capsule index. -/
def thetaOrder (D : InitialThetaData.{0}) (i : Fin (nC D)) (w : FinitePlace D.Kt) : ℝ :=
  ordp D.Kt w (D.qroot w ^ (i.val + 1) ^ 2)

/-- On every finite component, the increase in hull log-volume from (Ind2) is bounded
by the loss in rounding the local log-lattice estimate down to an integer power of p. -/
theorem ind2Term_le (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
    let v := thetaOrder D i w
    WallEquiv.ind2Term D i p c ≤ (v - ⌊v - (logLatticeA p (ramIdx D.Kt w) +
      logLatticeB p (ramIdx D.Kt w))⌋) * Real.log p := by
  let l := InitialThetaData.distinguished (nC D) i
  let w := sectPlace D.placeSect (c l)
  let C := tuple D.placeSect (.finite p) c
  let v := thetaOrder D i w
  let m := ⌊v - (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))⌋
  let u := LocalConstruct.primeUnit p C ^ m
  have hC := tuple_isOver D.placeSect p c
  have hsub : D.thetaComponent (nC D) i (.finite p) c ⊆ (u : Tensor D.Kt (.finite p) C) •
      shell D.Kt p C := by
    change D.thetaFinite _ i p c ⊆ _
    rw [D.thetaFinite_eq]
    have h := images_subset_prime_smul hC l w (tuple_finite D.placeSect c l)
      (D.qroot w ^ (i.val + 1) ^ 2) (pow_ne_zero _ (D.qroot_ne_zero w))
    dsimp only at h
    rwa [show residueChar w = p from residueChar_sectPlace D.placeSect _] at h
  have hs := shell_admissible p C
  have hH := leastHull_admissible hs
  have ht := D.thetaComponentOn_admissible _ i _ (InitialThetaData.ivLabels_nonempty _ i)
    (.finite p) c
  have hscaled := LocalConstruct.units_smul_mem_admissible u.isUnit hs
  have hle := leastHull_mono hsub hscaled
  have hvol := LocalConstruct.componentVol_le_of_subset hle
    (LocalConstruct.admissible_haar_pos (leastHull_admissible ht))
    (LocalConstruct.admissible_haar_lt_top (leastHull_admissible hscaled))
  rw [leastHull_units_smul u.isUnit hs, LocalConstruct.componentVol_units_smul u.isUnit
    (LocalConstruct.admissible_haar_pos hH) (LocalConstruct.admissible_haar_lt_top hH)] at hvol
  have hu : LocalConstruct.componentVol (.finite p) C
      ((u : Tensor D.Kt (.finite p) C) • LocalConstruct.integral p C) = -(m : ℝ) * Real.log p := by
    rw [LocalConstruct.componentVol_units_smul_integral, LocalConstruct.log_unitModulus_zpow,
      LocalConstruct.log_unitModulus_primeUnit hC]
    have hd : (0 : ℝ) < Module.finrank ℚ_[p] (Tensor D.Kt (.finite p) C) :=
      by exact_mod_cast LocalConstruct.finrank_tensor_finite_pos p hC
    field_simp
    ring
  have hq := Wall.componentVol_scaleElt D i p c
  have hv : v = ((i.val + 1 : ℕ) : ℝ) ^ 2 * ordp D.Kt w (D.qroot w) := by
    unfold v thetaOrder
    rw [LocalTheory.ordp_pow D.Kt _ _ (D.qroot_ne_zero _)]
    push_cast
    ring
  change _ = -(((i.val + 1 : ℕ) : ℝ) ^ 2 * ordp D.Kt w (D.qroot w)) * _ at hq
  rw [← hv] at hq
  change LocalConstruct.componentVol _ C _ - LocalConstruct.componentVol _ C _ ≤
    (v - m) * Real.log p
  rw [LocalConstruct.componentVol_units_smul (D.isUnit_scaleElt _ i p c)
    (LocalConstruct.admissible_haar_pos hH) (LocalConstruct.admissible_haar_lt_top hH)]
  change LocalConstruct.componentVol _ C (_ • LocalConstruct.integralAt (.finite p) C) = _ at hu
  change LocalConstruct.componentVol _ C (_ • LocalConstruct.integralAt (.finite p) C) = _ at hq
  rw [hu] at hvol
  rw [hq]
  linarith only [hvol]

/-- For ramification index at most p−2 at the designated place, only the
fractional part of the multiplier order can contribute to (Ind2). -/
theorem ind2Term_le_fract (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
    ramIdx D.Kt w ≤ (p : ℕ) - 2 →
      WallEquiv.ind2Term D i p c ≤ Int.fract (thetaOrder D i w) * Real.log p := by
  dsimp only
  intro he
  let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
  have hpos := ramIdx_pos' w
  have hp : (p : ℕ) ≠ 2 := by
    change ramIdx D.Kt w ≤ (p : ℕ) - 2 at he
    omega
  have h := ind2Term_le D i p c
  dsimp only at h
  rwa [logLatticeA_add_B_eq_zero hp hpos he, sub_zero] at h

/-- In particular the (Ind2) contribution is zero if the ramification index
divides the designated square exponent and is at most p−2. This applies
independently of the reduction type at the other places over p. -/
theorem ind2Term_eq_zero_of_ramIdx_dvd (D : InitialThetaData.{0}) (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
    ramIdx D.Kt w ≤ (p : ℕ) - 2 → ramIdx D.Kt w ∣ (i.val + 1) ^ 2 →
      WallEquiv.ind2Term D i p c = 0 := by
  dsimp only
  intro he hd
  let w := sectPlace D.placeSect (c (InitialThetaData.distinguished _ i))
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  obtain ⟨k, hk, _⟩ := LocalConstruct.exists_pow_eq_zpow_mul (residueChar_sectPlace D.placeSect _)
    (D.qroot_ne_zero w) hd
  have h := ind2Term_le_fract D i p c he
  have hord : thetaOrder D i w = k := by
    unfold thetaOrder
    rw [ordp_pow']
    exact hk.symm
  rw [hord, Int.fract_intCast, zero_mul] at h
  exact le_antisymm h (WallEquiv.ind2Term_nonneg D i p c)

end

end MochizukiABC
