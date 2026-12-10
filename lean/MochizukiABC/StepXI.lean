import MochizukiABC.LocalLower
import Iut4Sec1.Combinatorics.RangeAverages

set_option autoImplicit false

namespace MochizukiABC

open Iut Iut.Wall Iut.WallEquiv NumberField
open scoped Pointwise

universe u
variable (D : InitialThetaData.{u})

/-- Weighted log-radius of the single-place log-shells above a rational prime.
The places and their weights come from the valuation section of the initial datum. -/
noncomputable def primeShellMass (p : Nat.Primes) : ℝ :=
  ∑ v : LocalTheory.Fiber D.Fmod (.finite p), LocalTheory.weight D.Fmod (.finite p) v *
    (LocalConstruct.logShellRadius (LocalTheory.sectPlace D.placeSect v) p * Real.log p)

/-- The radius of a single log-shell in the tame range of IUT IV, Proposition 1.2.
Both evaluations of the hull apply to the one-factor tensor packet. -/
theorem logShellRadius_tame {K : Type u} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p)
    (hodd : Odd (p : ℕ)) (he : ramIdx K w ≤ (p : ℕ) - 2) :
    LocalConstruct.logShellRadius w p = 1 - (ramIdx K w : ℝ)⁻¹ := by
  let c : Unit → Place K := fun _ => .finite w
  have hc (j : Unit) : LocalConstruct.IsOver K p (c j) := ⟨w, rfl, hw⟩
  have h := (LocalConstruct.componentVol_leastHull_tensorLogShell_eq hc).symm.trans
    (LocalConstruct.componentVol_leastHull_tensorLogShell_eq_tame hc hodd (fun _ => he))
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  exact mul_right_cancel₀ hp.ne' (by simpa [c] using h)

/-- Bounds for the radius at every prime, including the wild case, from the two
lattice exponents of IUT IV, Proposition 1.2. -/
theorem logShellRadius_bounds {K : Type u} [Field K] [NumberField K]
    {p : Nat.Primes} (w : FinitePlace K) (hw : residueChar w = p) :
    let δ : ℝ := if (p : ℕ) = 2 then 1 else 0
    1 + δ - logLatticeA p (ramIdx K w) ≤ LocalConstruct.logShellRadius w p ∧
    LocalConstruct.logShellRadius w p ≤ 1 + δ + logLatticeB p (ramIdx K w) := by
  let c : Unit → Place K := fun _ => .finite w
  have hc (j : Unit) : LocalConstruct.IsOver K p (c j) := ⟨w, rfl, hw⟩
  have hlo := LocalConstruct.componentVol_leastHull_tensorLogShell_ge hc
  have hhi := LocalConstruct.componentVol_leastHull_tensorLogShell_le hc
  rw [LocalConstruct.componentVol_leastHull_tensorLogShell_eq hc] at hlo hhi
  simp only [Fintype.sum_unique, LocalConstruct.finPart_finite, c] at hlo hhi
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have hl := le_of_mul_le_mul_right hlo hp
  have hu := le_of_mul_le_mul_right hhi hp
  change -ordp K w (LocalConstruct.scalA c ()) ≤ LocalConstruct.logShellRadius w p at hl
  change LocalConstruct.logShellRadius w p ≤ -ordp K w (LocalConstruct.scalB c ()) at hu
  have hAB := LocalConstruct.ordp_scalA_sub_scalB c ()
  have hB := LocalConstruct.ordp_scalB c ()
  simp only [c, LocalConstruct.finPart_finite, hw] at hAB hB
  have htwo := LocalConstruct.ordp_two w
  rw [hw] at htwo
  change ordp K w (LocalConstruct.scalB c ()) =
    -(ordp K w 2 + 1 + logLatticeB p (ramIdx K w)) at hB
  change ordp K w (LocalConstruct.scalA c ()) - ordp K w (LocalConstruct.scalB c ()) =
    logLatticeA p (ramIdx K w) + logLatticeB p (ramIdx K w) at hAB
  rw [htwo] at hB
  dsimp only
  constructor <;> linarith only [hl, hu, hAB, hB]

/-- The tame prime contribution is determined by the ramification indices of the
selected places in the torsion field. -/
theorem primeShellMass_tame {p : Nat.Primes} (ht : IsTamePrime D p) :
    primeShellMass D p =
      ∑ v : LocalTheory.Fiber D.Fmod (.finite p), LocalTheory.weight D.Fmod (.finite p) v *
        ((1 - (ramIdx D.Kt (LocalTheory.sectPlace D.placeSect v) : ℝ)⁻¹) * Real.log p) := by
  apply Finset.sum_congr rfl
  intro v _
  have hw := LocalTheory.residueChar_sectPlace D.placeSect v
  rw [logShellRadius_tame _ hw ht.1 (ht.2 _ hw)]

/-- Only the prime 2 and primes ramified in the torsion field can contribute a shell radius. -/
noncomputable def shellPrimes : Finset Nat.Primes := (insert 2 D.ramifiedChars).subtype Nat.Prime

theorem primeShellMass_eq_zero_outside {p : Nat.Primes} (hp : p ∉ shellPrimes D) :
    primeShellMass D p = 0 := by
  have hnot : (p : ℕ) ∉ insert 2 D.ramifiedChars := fun hm =>
    hp (Finset.mem_subtype.mpr hm)
  have h : (p : ℕ) ≠ 2 ∧ (p : ℕ) ∉ D.ramifiedChars := by simpa using hnot
  have hunr (w : FinitePlace D.Kt) (hw : residueChar w = p) : ramIdx D.Kt w = 1 := by
    by_contra hram
    apply h.2
    simp only [InitialThetaData.ramifiedChars, Finset.mem_image, Set.Finite.mem_toFinset]
    exact ⟨w, hram, hw⟩
  have h3 : 3 ≤ (p : ℕ) := by have := p.2.two_le; omega
  have ht : IsTamePrime D p :=
    ⟨p.2.odd_of_ne_two h.1, fun w hw => by rw [hunr w hw]; omega⟩
  rw [primeShellMass_tame D ht]
  apply Finset.sum_eq_zero
  intro v _
  simp [hunr _ (LocalTheory.residueChar_sectPlace D.placeSect v)]

private theorem sum_primeShellMass :
    ∑ᶠ p, primeShellMass D p = ∑ p ∈ shellPrimes D, primeShellMass D p := by
  apply finsum_eq_sum_of_support_subset
  intro p hp
  exact by_contra fun hn => hp (primeShellMass_eq_zero_outside D hn)

/-- The finite-prime hull term depends on a capsule only through its number of labels. -/
theorem hullPacket_eq_card_mul_primeShellMass (i : Fin (nC D)) (p : Nat.Primes) :
    hullPacket D i (.finite p) = (i.val + 2 : ℝ) * primeShellMass D p := by
  classical
  rw [hullPacket_finite]
  simp_rw [LocalTheory.tuple_finite, LocalConstruct.finPart_finite]
  have h := sum_prod_tuple_mul_sum (ι := InitialThetaData.Lab (nC D) i)
    (LocalTheory.weight D.Fmod (.finite p)) (LocalTheory.weight_sum_one D.Fmod _)
    (fun v => LocalConstruct.logShellRadius (LocalTheory.sectPlace D.placeSect v) p * Real.log p)
  simpa only [LocalTheory.card_labelType, Nat.cast_add, Nat.cast_ofNat,
    primeShellMass, LocalTheory.tupleWeight, LocalTheory.sectPlace, InitialThetaData.Lab] using h

private theorem average_capsule_card_mul (z : ℝ) :
    (∑ i : Fin (nC D), (i.val + 2 : ℝ) * z) / nC D = ((D.ℓ : ℝ) + 5) / 4 * z := by
  let n := nC D
  have hn : 0 < n := nC_pos D
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hℓ : 2 * (n : ℝ) + 1 = (D.ℓ : ℝ) := by
    exact_mod_cast (Iut.Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D))
  have havg := Iut4Sec1.average_range_sum n hn
  have hsum : (∑ i : Fin n, (i.val + 2 : ℝ)) = (∑ j ∈ Finset.range n, (j + 1 : ℝ)) + n := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (j + 2 : ℝ))]
    simp_rw [show ∀ j : ℕ, (j + 2 : ℝ) = (j + 1 : ℝ) + 1 by intro j; ring]
    simp [Finset.sum_add_distrib]
  change (∑ i : Fin n, (i.val + 2 : ℝ) * z) / n = _
  rw [← Finset.sum_mul, hsum, ← hℓ]
  field_simp at havg ⊢
  linear_combination 2 * z * havg

/-- The procession average at each prime, including wildly ramified primes. -/
theorem primeHullAverage (p : Nat.Primes) :
    (∑ i : Fin (nC D), hullPacket D i (.finite p)) / nC D =
      ((D.ℓ : ℝ) + 5) / 4 * primeShellMass D p := by
  simp_rw [hullPacket_eq_card_mul_primeShellMass]
  exact average_capsule_card_mul D _

private theorem sum_hullPacket_places (i : Fin (nC D)) :
    ∑ᶠ v, hullPacket D i v = hullPacket D i .infinite +
      (i.val + 2 : ℝ) * ∑ᶠ p, primeShellMass D p := by
  let e : Option Nat.Primes ≃ RationalPlace :=
    { toFun := fun | none => .infinite | some p => .finite p
      invFun := fun | .infinite => none | .finite p => some p
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  have hfin := Function.HasFiniteSupport.comp_of_injective
    (g := RationalPlace.finite) (fun _ _ h => RationalPlace.finite.inj h)
    (finite_support_hullPacket D i)
  rw [← finsum_comp_equiv e, finsum_option (f := fun v => hullPacket D i (e v)) hfin,
    mul_finsum]
  exact congrArg (hullPacket D i .infinite + ·)
    (finsum_congr (hullPacket_eq_card_mul_primeShellMass D i))

/-- The global shell hull at a single capsule, before the procession average. -/
theorem capsuleShellVolume_eq (D : InitialThetaData.{0}) (i : Fin (nC D)) :
    (LocalTheory.vol D.placeSect (nC D)).globalVol (hullOf D (vcI D) i) =
      ((i:ℝ)+2) * (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
        ((i:ℝ)+1)/2 * Real.log 2 := by
  unfold LogVolumeData.globalVol
  simp_rw [packetVol_hull_vcI, sum_hullPacket_places, sum_primeShellMass, archHullPacket_complex_eq]
  ring

/-- The exact container log-volume in the identified-copies formulation of Step (xi).
Only the archimedean term retains an average over capsules. -/
theorem logVol_hull_eq_arch_add_primeShellMass :
    logVol D (hullOf D (vcI D)) =
      (∑ i : Fin (nC D), hullPacket D i .infinite) / nC D +
      ((D.ℓ : ℝ) + 5) / 4 * ∑ p ∈ shellPrimes D, primeShellMass D p := by
  rw [logVol_hull_vcI_eq]
  simp_rw [sum_hullPacket_places]
  rw [Finset.sum_add_distrib, add_div, average_capsule_card_mul, sum_primeShellMass]

private theorem average_arch_terms (D : InitialThetaData.{0}) :
    (∑ i : Fin (nC D), (((i : ℝ) + 2) * Real.log Real.pi +
      ((i : ℝ) + 1) / 2 * Real.log 2)) / nC D =
        ((D.ℓ : ℝ) + 5) / 4 * Real.log Real.pi + ((D.ℓ : ℝ) + 1) / 8 * Real.log 2 := by
  have hterm (i : Fin (nC D)) : ((i : ℝ) + 2) * Real.log Real.pi +
      ((i : ℝ) + 1) / 2 * Real.log 2 =
      ((i : ℝ) + 2) * (Real.log Real.pi + Real.log 2 / 2) - Real.log 2 / 2 := by ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Finset.sum_sub_distrib, sub_div, average_capsule_card_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast (nC_pos D).ne')]
  ring

/-- Exact container log-volume on an initial datum. This combines the complex-archimedean
hull computation with the finite-prime shell radii and has no capsule or tuple sums. -/
theorem hullVolume_eq_primeShellMass (D : InitialThetaData.{0}) :
    logVol D (hullOf D (vcI D)) = ((D.ℓ : ℝ) + 5) / 4 *
      (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
      ((D.ℓ : ℝ) + 1) / 8 * Real.log 2 := by
  rw [logVol_hull_eq_arch_add_primeShellMass]
  simp_rw [archHullPacket_complex_eq]
  rw [average_arch_terms, mul_add, add_right_comm]

/-- Step (xi) in the identified-copies model as a finite arithmetic inequality. -/
theorem ssIneq_iff_primeShellMass (D : InitialThetaData.{0}) :
    SSIneq D ↔ (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ ((D.ℓ : ℝ) + 5) / 4 *
      (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
      ((D.ℓ : ℝ) + 1) / 8 * Real.log 2 := by
  rw [SSIneq, hullVolume_eq_primeShellMass]

/-- The designated-label comparison includes the change of local hull volume
under the second indeterminacy at bad primes, as computed by `WallEquiv.gap_eq`. -/
theorem variant_iff_primeShellMass_add_gap (D : InitialThetaData.{0}) :
    Corollary312Variant (concreteVariantData D) ↔
      (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ ((D.ℓ : ℝ) + 5) / 4 *
        (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
        ((D.ℓ : ℝ) + 1) / 8 * Real.log 2 + gap D := by
  rw [variant_iff_le_rhs, ← hullVolume_eq_primeShellMass, gap_eq_rhs_add]
  constructor <;> intro h <;> linarith only [h]

/-- A finite sufficient inequality for the designated-label comparison. -/
theorem variant_of_primeShellMass_bound (D : InitialThetaData.{0})
    (hq : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ ((D.ℓ : ℝ) + 5) / 4 *
      (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
        ((D.ℓ : ℝ) + 1) / 8 * Real.log 2) :
    Corollary312Variant (concreteVariantData D) :=
  WallEquiv.variant_of_ss_gap D ((ssIneq_iff_primeShellMass D).2 hq)

/-- Contribution certified by the lower log-lattice bound. This expression only needs
the ramification indices of the places over each prime. -/
noncomputable def ramificationLowerMass (p : Nat.Primes) : ℝ :=
  ∑ v : LocalTheory.Fiber D.Fmod (.finite p), LocalTheory.weight D.Fmod (.finite p) v *
    ((1 + (if (p : ℕ) = 2 then 1 else 0) -
      logLatticeA p (ramIdx D.Kt (LocalTheory.sectPlace D.placeSect v))) * Real.log p)

theorem ramificationLowerMass_le (p : Nat.Primes) :
    ramificationLowerMass D p ≤ primeShellMass D p := by
  apply Finset.sum_le_sum
  intro v _
  have h := logShellRadius_bounds _ (LocalTheory.residueChar_sectPlace D.placeSect v)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.1 (Real.log_nonneg (by exact_mod_cast p.2.one_le)))
    (LocalTheory.weight_pos D.Fmod _ v).le

/-- The cost of the Gaussian square scaling in terms of the unscaled Tate log-degree. -/
theorem gaussianCost_eq (D : InitialThetaData.{0}) :
    (sFactor (nC D) - 1) * D.qPilot.absLogQ =
      (((D.ℓ : ℝ) + 1 - 12 / D.ℓ) * D.qPilot.logQ) / 24 := by
  have hℓ : 2 * (nC D : ℝ) + 1 = D.ℓ := by
    exact_mod_cast (Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D))
  have h0 : (D.ℓ : ℝ) ≠ 0 := by exact_mod_cast D.prime.ℓ_prime.ne_zero
  have hs : sFactor (nC D) = D.ℓ * ((D.ℓ : ℝ) + 1) / 12 := by
    rw [sFactor_eq (nC_pos D), ← hℓ]
    ring
  rw [hs, QPilotData.absLogQ]
  field_simp
  ring

/-- A sufficient bound using the unscaled Tate log-degree and ordinary ramification
indices. The only estimates used to replace the exact prime terms are the bounds
of IUT IV, Proposition 1.2. -/
theorem variant_of_ramification_bound (D : InitialThetaData.{0})
    (hq : ((D.ℓ : ℝ) + 1 - 12 / D.ℓ) * D.qPilot.logQ ≤
      6 * ((D.ℓ : ℝ) + 5) * (Real.log Real.pi + ∑ p ∈ shellPrimes D, ramificationLowerMass D p) +
      3 * ((D.ℓ : ℝ) + 1) * Real.log 2) :
    Corollary312Variant (concreteVariantData D) := by
  apply variant_of_primeShellMass_bound
  have hsum := Finset.sum_le_sum (s := shellPrimes D) (fun p _ => ramificationLowerMass_le D p)
  have hcoeff : 0 ≤ ((D.ℓ : ℝ) + 5) / 4 := by positivity
  apply le_trans _ (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_right hsum (Real.log Real.pi)) hcoeff) _)
  rw [gaussianCost_eq]
  linarith only [hq]

end MochizukiABC
