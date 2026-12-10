import MochizukiABC.ThetaHistogram
import MochizukiABC.HullRationality
import Iut.NumberTheory.SixExponentials.LogPrimes
import Iut.EtaleTheta.Wall

/-! Recover a marked finite contribution after summing the designated
theta hulls with their tuple weights. Two capsule sizes eliminate the
common unscaled shell, including its archimedean normalization. -/

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall Iut.WallEquiv Iut.LocalTheory Iut.LocalConstruct NumberField
open scoped Classical
noncomputable section
variable (D : InitialThetaData.{0})

/-- The actual designated hull packet at a rational place. -/
def designatedPacket (i : Fin (nC D)) (v : RationalPlace) : ℝ :=
  capsulePacketVolumes D (hullOf D (thetaImage D (InitialThetaData.distinguished _))) i v

private def meanLoss (i : Fin (nC D)) (p : Nat.Primes) : ℝ :=
  ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v * diagonalThetaLoss D i p v

/-- A single finite determinant reading retains the weighted mean of the
integral losses, after subtracting the shell term common to all capsules. -/
theorem designatedPacket_eq_meanLoss (i : Fin (nC D)) (p : Nat.Primes) :
    (hullPacket D i (.finite p) - designatedPacket D i (.finite p)) / Real.log p =
      ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v * diagonalThetaLoss D i p v := by
  let l := InitialThetaData.distinguished (nC D) i
  have hp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  have htheta : designatedPacket D i (.finite p) =
      ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p), tupleWeight (.finite p) c *
        labelHullVolume D i (.finite p) c {l} := by
    rw [designatedPacket,capsulePacketVolumes_apply,packetVol_eq]
    refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) ?_
    exact congrArg _ (proj_hull_productRegion D.placeSect _ i (.finite p) _
      (fun b => D.thetaComponentOn_admissible _ i {l} (Set.singleton_nonempty _) (.finite p) b) c)
  rw [div_eq_iff hp,htheta,← sum_prod_tuple_mul_coord (weight D.Fmod (.finite p))
    (weight_sum_one _ _) (diagonalThetaLoss D i p) l, Finset.sum_mul]
  unfold hullPacket
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := (div_eq_iff hp).mp (mixedThetaLoss_eq_diagonal D i p c l)
  change tupleWeight (.finite p) c * _ - tupleWeight (.finite p) c * _ = _
  rw [← mul_sub]
  rw [show LocalTheory.componentVol D.Kt (.finite p) (tuple D.placeSect (.finite p) c)
    (leastHull (.finite p) _ (vcIComp D i (.finite p) c)) - _ = _ from h]
  exact (mul_assoc _ _ _).symm

/-- Sum of the residue degrees times the marked pole orders in one prime
fiber. A single integer survives averaging, even with ramification. -/
def markedPrimeOrder (p : Nat.Primes) : ℕ :=
  ∑ v : Fiber D.Fmod (.finite p), let w := fiberPlace D.Fmod v
    if w ∈ D.VBad then inertDeg D.Fmod w * moduliPoleOrder D w else 0

theorem markedPrimeOrder_weight (p : Nat.Primes) :
    (∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v * D.qDeg (fiberPlace D.Fmod v)) =
      (markedPrimeOrder D p:ℝ) / Module.finrank ℚ D.Fmod := by
  rw [markedPrimeOrder,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  let w := fiberPlace D.Fmod v
  by_cases hv : w ∈ D.VBad
  · rw [(marked_moduliPole D hv).2.2,if_pos hv,weight_finite_eq,placeWeight,localDeg]
    push_cast
    field_simp [(show (ramIdx D.Fmod w:ℝ) ≠ 0 by exact_mod_cast (ramIdx_pos' w).ne')]
    dsimp only [w]
    ring
  · rw [if_neg hv]
    change _ * D.qDeg w = _
    simp [InitialThetaData.qDeg,hv]

theorem logQAt_eq_markedPrimeOrder (p : Nat.Primes) :
    (concreteVariantData D).logQAt p =
      ((markedPrimeOrder D p:ℝ) / Module.finrank ℚ D.Fmod) * Real.log p := by
  rw [D.logQAt_eq_sum_qDeg,← Finset.sum_mul,markedPrimeOrder_weight]

private def orderGrid := 2*(D.ℓ:ℝ)*Module.finrank ℚ D.Fmod

private theorem orderGrid_pos : 0 < orderGrid D :=
  mul_pos (mul_pos (by norm_num) D.ℓ_pos) (by exact_mod_cast Module.finrank_pos)

private theorem meanLoss_bounds (i : Fin (nC D)) (p : Nat.Primes) {C : ℝ}
    (width : ∀ v : Fiber D.Fmod (.finite p), let e := ramIdx D.Kt (sectPlace D.placeSect v)
      1+logLatticeA p e+logLatticeB p e ≤ C) :
    let a := (markedPrimeOrder D p:ℝ)/orderGrid D
    let x := ((i.val:ℝ)+1)^2 * a
    0 ≤ x-meanLoss D i p ∧ x-meanLoss D i p < C := by
  intro a x
  let w := weight D.Fmod (.finite p)
  let o (v : Fiber D.Fmod (.finite p)) := thetaOrder D i (sectPlace D.placeSect v)
  have ho (v : Fiber D.Fmod (.finite p)) :
      o v = ((i.val:ℝ)+1)^2/(2*D.ℓ) * D.qDeg (fiberPlace D.Fmod v) := by
    unfold o thetaOrder
    rw [ordp_pow']
    have h := D.ordp_qroot_sect (fiberPlace D.Fmod v)
    change ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v)) = _ at h
    rw [h]
    push_cast
    ring
  have hx : (∑ v, w v * o v) = x := by
    simp_rw [ho,mul_left_comm (w _) _ (D.qDeg _)]
    rw [← Finset.mul_sum,markedPrimeOrder_weight]
    dsimp [x,a,orderGrid]
    ring
  have hpos (v) := weight_pos D.Fmod (.finite p) v
  have hsum : (∑ v, w v * (o v - diagonalThetaLoss D i p v)) = x-meanLoss D i p := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,hx]
    rfl
  rw [← hsum]
  constructor
  · exact Finset.sum_nonneg fun v _ => mul_nonneg (hpos v).le (sub_nonneg.mpr (diagonalThetaLoss_bounds D i p v).2)
  · calc
      _ < ∑ v, w v * C := by
        have hne : (Finset.univ : Finset (Fiber D.Fmod (.finite p))).Nonempty := by
          by_contra hn
          have h := weight_sum_one D.Fmod (.finite p)
          rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty] at h
          norm_num at h
        apply Finset.sum_lt_sum_of_nonempty hne
        intro v _
        apply mul_lt_mul_of_pos_left _ (hpos v)
        have h := (diagonalThetaLoss_bounds D i p v).1
        have hw := width v
        change o v - _ < _ at h
        linarith
      _ = C := by rw [← Finset.sum_mul,weight_sum_one,one_mul]


/-- Slope of the difference of the squared labels k and 2k+1. The
corresponding numbers of tensor factors have ratio two. -/
def capsuleSeparation (k : ℕ) : ℕ := 2*k^2 + 4*k + 1

/-- Two genuine designated hull readings at a prime recover the total marked
order by rounding. The input contains neither the unscaled shell nor any
of the individual tensor-tuple readings. -/
theorem markedPrimeOrder_from_capsules (i j : Fin (nC D)) (pair : j.val = 2*i.val+2)
    (p : Nat.Primes) {C : ℝ}
    (width : ∀ v : Fiber D.Fmod (.finite p), let e := ramIdx D.Kt (sectPlace D.placeSect v)
      1+logLatticeA p e+logLatticeB p e ≤ C)
    (resolve : 4*(2*(D.ℓ:ℝ)*Module.finrank ℚ D.Fmod)*C ≤ capsuleSeparation (i.val+1)) :
    ⌊(2*(D.ℓ:ℝ)*Module.finrank ℚ D.Fmod) *
      ((2*designatedPacket D i (.finite p)-designatedPacket D j (.finite p))/Real.log p) /
      capsuleSeparation (i.val+1) + 1/2⌋ = (markedPrimeOrder D p:ℤ) := by
  let G := orderGrid D
  let S : ℝ := capsuleSeparation (i.val+1)
  let m : ℝ := markedPrimeOrder D p
  have hG : 0 < G := orderGrid_pos D
  have hS : 0 < S := by dsimp [S,capsuleSeparation]; positivity
  have hcoef : 4*G*C ≤ S := resolve
  have hj : (j.val:ℝ) = 2*i.val+2 := by exact_mod_cast pair
  have hs : S = ((j.val:ℝ)+1)^2-2*((i.val:ℝ)+1)^2 := by
    dsimp [S,capsuleSeparation]
    push_cast
    rw [hj]
    ring
  let b := 2*meanLoss D i p
  let y := meanLoss D j p-b
  have hreading : (2*designatedPacket D i (.finite p) - designatedPacket D j (.finite p)) /
      Real.log p = y := by
    have hp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    have eqn k : ((k.val:ℝ)+2)*primeShellMass D p-designatedPacket D k (.finite p) =
        meanLoss D k p * Real.log p :=
      (div_eq_iff hp).mp (by rw [← hullPacket_eq_card_mul_primeShellMass]; exact designatedPacket_eq_meanLoss D k p)
    apply (div_eq_iff hp).mpr
    have ei := eqn i
    have ej := eqn j
    rw [hj] at ej
    dsimp [y,b]
    linarith only [ei,ej]
  have hi := meanLoss_bounds D i p width
  have hj' := meanLoss_bounds D j p width
  change 0 ≤ ((i.val:ℝ)+1)^2*(m/G)-meanLoss D i p ∧ _ < C at hi
  change 0 ≤ ((j.val:ℝ)+1)^2*(m/G)-meanLoss D j p ∧ _ < C at hj'
  have herr : S*(m/G)-C < y ∧ y < S*(m/G)+2*C := by
    dsimp only [y,b]
    rw [hs]
    constructor <;> linarith only [hi.1,hi.2,hj'.1,hj'.2]
  rw [hreading,Int.floor_eq_iff]
  change m ≤ G*y/S+1/2 ∧ G*y/S+1/2 < m+1
  have heg : G*(S*(m/G)) = S*m := by field_simp
  have hlo := mul_lt_mul_of_pos_left herr.1 hG
  have hhi := mul_lt_mul_of_pos_left herr.2 hG
  rw [mul_sub,heg] at hlo
  rw [mul_add,heg] at hhi
  constructor
  · have h : m-1/2 ≤ G*y/S := (le_div_iff₀ hS).mpr (by linarith)
    linarith
  · have h : G*y/S < m+1/2 := (div_lt_iff₀ hS).mpr (by linarith)
    linarith

/-- The global log-volume of one designated evaluated hull capsule, prior
to the final procession average. -/
def designatedCapsuleDegree (i : Fin (nC D)) : ℝ :=
  (vol D.placeSect (nC D)).globalVol (hullOf D (thetaImage D (InitialThetaData.distinguished _)) i)

private theorem designatedCapsuleDegree_eq (i : Fin (nC D)) :
    designatedCapsuleDegree D i = ((i.val:ℝ)+2)*Real.log Real.pi + ((i.val:ℝ)+1)/2*Real.log 2 +
      ∑ᶠ p : Nat.Primes, designatedPacket D i (.finite p) := by
  let e : Option Nat.Primes ≃ RationalPlace :=
    { toFun := fun | none => .infinite | some p => .finite p
      invFun := fun | .infinite => none | .finite p => some p
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl }
  have hfin := Function.HasFiniteSupport.comp_of_injective (g := RationalPlace.finite)
    (fun _ _ h => RationalPlace.finite.inj h)
    (capsulePacketVolumes D (hullOf D (thetaImage D (InitialThetaData.distinguished _))) i).hasFiniteSupport
  change ∑ᶠ v, designatedPacket D i v = _
  rw [← finsum_comp_equiv e,finsum_option (f := fun v => designatedPacket D i (e v)) hfin]
  apply congrArg₂ (· + ·) _ rfl
  have h := gapHullAt_eq D i .infinite
  change 0 = designatedPacket D i .infinite - (vol D.placeSect (nC D)).packetVol i .infinite
      ((hullOf D (vcI D) i).region .infinite) at h
  rw [packetVol_hull_vcI,archHullPacket_complex_eq] at h
  change designatedPacket D i .infinite = _
  linarith only [h]


/-- Rational prime coefficients determined by an exact log-volume in the
rational span of the log primes. This inverse uses exact real values. -/
def primeLogCoefficients : ℝ → (Nat.Primes →₀ ℚ) :=
  Function.invFun (Finsupp.linearCombination ℚ (fun p : Nat.Primes => Real.log p))

private theorem primeLogCoefficients_sum (r : Nat.Primes →₀ ℚ) :
    primeLogCoefficients (∑ᶠ p : Nat.Primes, (r p:ℝ)*Real.log p) = r := by
  have h : (∑ᶠ p : Nat.Primes, (r p:ℝ)*Real.log p) =
      Finsupp.linearCombination ℚ (fun p : Nat.Primes => Real.log p) r := by
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    simp only [Rat.smul_def]
    apply finsum_eq_sum_of_support_subset
    intro p hp
    by_contra hn
    exact hp (by simp [Finsupp.notMem_support_iff.mp hn])
  rw [h]
  exact Function.leftInverse_invFun Real.linearIndependent_log_primes r

private theorem finite_profile (i : Fin (nC D)) :
    ∃ r : Nat.Primes →₀ ℚ, ∀ p, designatedPacket D i (.finite p) = (r p:ℝ)*Real.log p := by
  choose q h using capsule_hull_thetaImage_rat D (InitialThetaData.distinguished _) i
  let U := hullOf D (thetaImage D (InitialThetaData.distinguished _))
  have hf := Function.HasFiniteSupport.comp_of_injective (g := RationalPlace.finite)
    (fun _ _ h => RationalPlace.finite.inj h) (capsulePacketVolumes D U i).hasFiniteSupport
  have hq : (Function.support q).Finite := hf.subset fun p hp => by
    intro he
    change capsulePacketVolumes D U i (.finite p) = 0 at he
    rw [h p] at he
    have hz := (mul_eq_zero.mp he).resolve_right (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    exact hp (by exact_mod_cast hz)
  exact ⟨Finsupp.ofSupportFinite q hq,h⟩

private theorem procession_profile :
    ∃ z : Nat.Primes →₀ ℚ, D.rhsData.rhs - archimedeanShellVolume D.ℓ =
      Finsupp.linearCombination ℚ (fun p : Nat.Primes => Real.log p) z ∧
      ∀ p, (z p:ℝ)*Real.log p = (∑ i, designatedPacket D i (.finite p))/(nC D:ℝ) := by
  choose r hr using finite_profile D
  let L := Finsupp.linearCombination ℚ (fun p : Nat.Primes => Real.log p)
  let n := nC D
  let a (i : Fin n) := ((i.val:ℝ)+2)*Real.log Real.pi + ((i.val:ℝ)+1)/2*Real.log 2
  let z : Nat.Primes →₀ ℚ := (n:ℚ)⁻¹ • ∑ i, r i
  have hi (i : Fin n) : designatedCapsuleDegree D i = a i + L (r i) := by
    rw [designatedCapsuleDegree_eq]
    apply congrArg (a i + ·)
    simp_rw [hr]
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    simp only [Rat.smul_def]
    apply finsum_eq_sum_of_support_subset
    intro q hq
    by_contra hn
    exact hq (by simp [Finsupp.notMem_support_iff.mp hn])
  have he : D.rhsData.rhs - archimedeanShellVolume D.ℓ = L z := by
    change (∑ i, designatedCapsuleDegree D i)/(n:ℝ) - _ = _
    simp_rw [hi]
    rw [Finset.sum_add_distrib,add_div,show (∑ i, a i)/(n:ℝ) = archimedeanShellVolume D.ℓ from
      average_arch_terms D,L.map_smul,map_sum]
    simp only [Rat.smul_def,Rat.cast_inv,Rat.cast_natCast]
    ring
  refine ⟨z,he,fun p => ?_⟩
  simp only [z,Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply,Rat.cast_mul,
    Rat.cast_inv,Rat.cast_natCast,Rat.cast_sum,hr,← Finset.sum_mul]
  ring

/-- Removing the archimedean term from the final designated procession
average determines its rational coefficient at every finite prime. -/
theorem processionDegree_primeCoefficient (p : Nat.Primes) :
    ((primeLogCoefficients (D.rhsData.rhs - archimedeanShellVolume D.ℓ) p:ℚ):ℝ)*Real.log p =
      (∑ i, designatedPacket D i (.finite p)) / (nC D:ℝ) := by
  obtain ⟨z,hz,hm⟩ := procession_profile D
  rw [hz,show primeLogCoefficients (Finsupp.linearCombination ℚ (fun q : Nat.Primes => Real.log q) z) = z
    from Function.leftInverse_invFun Real.linearIndependent_log_primes z]
  exact hm p

/-- The single corrected difference of *global* degrees separates every
finite prime. The coefficient at p is the normalized difference of the
two designated hull packet volumes at p. -/
theorem capsuleDegree_primeCoefficient (i j : Fin (nC D)) (pair : j.val = 2*i.val+2)
    (p : Nat.Primes) :
    ((primeLogCoefficients (2*designatedCapsuleDegree D i - designatedCapsuleDegree D j +
      Real.log 2/2) p:ℚ):ℝ) =
      (2*designatedPacket D i (.finite p)-designatedPacket D j (.finite p))/Real.log p := by
  obtain ⟨a,ha⟩ := finite_profile D i
  obtain ⟨b,hb⟩ := finite_profile D j
  let f (r : Nat.Primes →₀ ℚ) := fun p : Nat.Primes => (r p:ℝ)*Real.log p
  have hf (r : Nat.Primes →₀ ℚ) : (Function.support (f r)).Finite :=
    r.hasFiniteSupport.subset fun p hp => fun h => hp (by simp [f,h])
  let c : Nat.Primes →₀ ℚ := 2 • a-b
  have hc (p : Nat.Primes) : (c p:ℝ) = 2*(a p:ℝ)-(b p:ℝ) := by simp [c,two_smul]; ring
  have hglob : 2*designatedCapsuleDegree D i - designatedCapsuleDegree D j + Real.log 2/2 =
      ∑ᶠ p : Nat.Primes, f c p := by
    have hj : (j.val:ℝ) = 2*i.val+2 := by exact_mod_cast pair
    have hsum : (∑ᶠ p : Nat.Primes, f c p) = 2*(∑ᶠ p, f a p) - ∑ᶠ p, f b p := by
      have h2 : (Function.support (fun p => 2*f a p)).Finite :=
        (hf a).subset fun p hp => fun h => hp (by change 2*f a p = 0; rw [h,mul_zero])
      rw [mul_finsum,← finsum_sub_distrib h2 (hf b)]
      apply finsum_congr
      intro p
      dsimp only [f]
      rw [hc]
      ring
    rw [hsum,designatedCapsuleDegree_eq,designatedCapsuleDegree_eq,hj]
    simp_rw [ha,hb]
    dsimp only [f]
    ring
  rw [hglob,show (∑ᶠ q, f c q) = ∑ᶠ q : Nat.Primes, (c q:ℝ)*Real.log q from rfl,
    primeLogCoefficients_sum,hc,ha,hb,eq_div_iff (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne']
  ring

/-- Recover the entire marked magnitude from the two global designated
degrees, the moduli degree, the auxiliary prime and the two capsule sizes. -/
def pilotFromCapsuleDegrees (ℓ d k : ℕ) (h₁ h₂ : ℝ) : ℝ :=
  let G := 2*(ℓ:ℝ)*d
  let r := primeLogCoefficients (2*h₁-h₂+Real.log 2/2)
  ∑ᶠ p : Nat.Primes, (⌊G*(r p:ℝ)/capsuleSeparation k+1/2⌋:ℝ)*Real.log p/G

theorem pilotFromCapsuleDegrees_eq (i j : Fin (nC D)) (pair : j.val = 2*i.val+2) {C : ℝ}
    (width : ∀ (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)), let e := ramIdx D.Kt (sectPlace D.placeSect v)
      1+logLatticeA p e+logLatticeB p e ≤ C)
    (resolve : 4*(2*(D.ℓ:ℝ)*Module.finrank ℚ D.Fmod)*C ≤ capsuleSeparation (i.val+1)) :
    pilotFromCapsuleDegrees D.ℓ (Module.finrank ℚ D.Fmod) (i.val+1)
      (designatedCapsuleDegree D i) (designatedCapsuleDegree D j) = D.qPilot.absLogQ := by
  have ht : (finiteThetaTotals D).1 = D.qPilot.absLogQ := congrArg Prod.fst (finiteThetaTotals_eq D)
  rw [← ht]
  unfold pilotFromCapsuleDegrees finiteThetaTotals
  dsimp only
  apply finsum_congr
  intro p
  rw [capsuleDegree_primeCoefficient D i j pair,markedPrimeOrder_from_capsules D i j pair p (width p) resolve,
    (two_finiteThetaReadings D p).1,logQAt_eq_markedPrimeOrder]
  push_cast
  ring

/-- Translating a log-volume by the same amount per tensor factor leaves
the reconstructed pilot invariant. The procession average responds by
the mean number of factors times that translation. -/
theorem capsuleDegrees_perFactor_translation (h : Fin (nC D) → ℝ) (u : ℝ)
    (i j : Fin (nC D)) (pair : j.val = 2*i.val+2) :
    let h' := fun k : Fin (nC D) => h k + ((k.val:ℝ)+2)*u
    pilotFromCapsuleDegrees D.ℓ (Module.finrank ℚ D.Fmod) (i.val+1) (h' i) (h' j) =
      pilotFromCapsuleDegrees D.ℓ (Module.finrank ℚ D.Fmod) (i.val+1) (h i) (h j) ∧
    (∑ k, h' k)/(nC D:ℝ) = (∑ k, h k)/(nC D:ℝ) + ((D.ℓ:ℝ)+5)/4*u := by
  intro h'
  have hj : (j.val:ℝ) = 2*i.val+2 := by exact_mod_cast pair
  have he : 2*h' i-h' j = 2*h i-h j := by dsimp [h']; rw [hj]; ring
  refine ⟨?_,?_⟩
  · simp only [pilotFromCapsuleDegrees,he]
  · dsimp only [h']
    rw [Finset.sum_add_distrib,add_div,average_capsule_card_mul]

/-- The signed designated comparison becomes an inequality entirely in
the normalized global degrees of the evaluated hulls. -/
theorem variant_iff_capsuleDegrees (i j : Fin (nC D)) (pair : j.val = 2*i.val+2) {C : ℝ}
    (width : ∀ (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)), let e := ramIdx D.Kt (sectPlace D.placeSect v)
      1+logLatticeA p e+logLatticeB p e ≤ C)
    (resolve : 4*(2*(D.ℓ:ℝ)*Module.finrank ℚ D.Fmod)*C ≤ capsuleSeparation (i.val+1)) :
    Corollary312Variant (concreteVariantData D) ↔
      -pilotFromCapsuleDegrees D.ℓ (Module.finrank ℚ D.Fmod) (i.val+1)
        (designatedCapsuleDegree D i) (designatedCapsuleDegree D j) ≤
        (∑ k, designatedCapsuleDegree D k)/(nC D:ℝ) := by
  rw [pilotFromCapsuleDegrees_eq D i j pair width resolve]
  change D.qPilot.lhs ≤ (concreteVariantData D).rhsData.rhs ↔ _
  rw [rhs_eq_logVol_image D (InitialThetaData.distinguished _)]
  rfl

/-- For rational j the global all-label hull degree in each individual
capsule agrees with the designated degree used in the decoder. -/
theorem literalCapsuleDegree_of_rational_j (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q)
    (i : Fin (nC D)) :
    (vol D.placeSect (nC D)).globalVol (D.rhsDataLit.thetaHull i) = designatedCapsuleDegree D i := by
  change (∑ᶠ v, (vol D.placeSect (nC D)).packetVol i v ((D.rhsDataLit.thetaHull i).region v)) = _
  apply finsum_congr
  intro v
  exact congrArg ((vol D.placeSect (nC D)).packetVol i v)
    (thetaHull_region_eq_of_rhsLit_eq D (rhsLit_eq_rhs_of_rational_j D hj) i v)

/-- In the IUT IV selection window, the two explicit sizes k = ⌊ℓ/8⌋ and
2k+1 resolve all primes at once on sufficiently high points of bounded
degree. The two inputs to recovery are exact global designated degrees. -/
theorem capsuleDegrees_selected (d : ℕ) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      ∃ i j : Fin (nC D), i.val+1 = ℓ/8 ∧ j.val+1 = 2*(ℓ/8)+1 ∧
        pilotFromCapsuleDegrees ℓ (Module.finrank ℚ D.Fmod) (ℓ/8)
          (designatedCapsuleDegree D i) (designatedCapsuleDegree D j) = D.qPilot.absLogQ := by
  let N := max 1 (552960*d)
  obtain ⟨L,hL⟩ := logarithmic_factor_eventually (N := N) (Nat.zero_lt_one.trans_le (le_max_left _ _))
    (by norm_num : (0:ℝ) < 1/4096)
  refine ⟨(max 16 L)^2,fun x hx hh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  have hbound : max 16 L ≤ (ℓ:ℝ) :=
    (le_abs_self _).trans ((Real.abs_le_sqrt hh.le).trans s.lower)
  have h16r : (16:ℝ) ≤ ℓ := (le_max_left _ _).trans hbound
  have h16 : 16 ≤ ℓ := by exact_mod_cast h16r
  have hn : 2*nC D+1 = ℓ := Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  let k := ℓ/8
  let i : Fin (nC D) := ⟨k-1,by dsimp [k]; omega⟩
  let j : Fin (nC D) := ⟨2*k,by dsimp [k]; omega⟩
  have hi : i.val+1 = k := by dsimp [i,k]; omega
  have hj : j.val = 2*i.val+2 := by dsimp [j,i,k]; omega
  refine ⟨i,j,hi,rfl,?_⟩
  rw [← show i.val+1 = ℓ/8 from hi]
  let C := 7+2*Real.log N+8*Real.log ℓ
  apply pilotFromCapsuleDegrees_eq D i j hj (C := C)
  · have hdeg : Module.finrank ℚ D.F ≤ N :=
      (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
        (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans
        ((Nat.mul_le_mul_left _ hx).trans (le_max_right _ _))
    intro p v
    have hw := localShellWidth_mul_log_le D hdeg p (sectPlace D.placeSect v)
    rw [mul_comm (Real.log _),← add_assoc] at hw
    exact le_of_mul_le_mul_right hw (Real.log_pos (by exact_mod_cast p.2.one_lt))
  · have hN : Module.finrank ℚ D.Fmod ≤ N :=
      ((dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx).trans
        ((show d ≤ 552960*d by omega).trans (le_max_right _ _))
    have hcoef := hL ℓ ((le_max_right _ _).trans hbound)
    have hC : 0 ≤ C := by dsimp [C]; positivity [Real.log_natCast_nonneg]
    have hsmall : (Module.finrank ℚ D.Fmod:ℝ)*C ≤ ((1/4096:ℝ)*(ℓ+9)) :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hC).trans hcoef
    have hkN : ℓ ≤ 16*k := by dsimp [k]; omega
    have hk : (ℓ:ℝ) ≤ 16*k := by exact_mod_cast hkN
    have hs := mul_self_le_mul_self (by positivity : (0:ℝ) ≤ ℓ) hk
    have hprod := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 8*(ℓ:ℝ))
    rw [hi]
    change 4*(2*(ℓ:ℝ)*Module.finrank ℚ D.Fmod)*C ≤ (capsuleSeparation k:ℝ)
    unfold capsuleSeparation
    push_cast
    nlinarith only [hs,hprod,mul_nonneg (sub_nonneg.mpr h16r) (show 0 ≤ (ℓ:ℝ) by positivity),
      (show 0 ≤ (k:ℝ) by positivity)]

/-- At a marked completion the zero-label normalized analytic theta ratio
is one. Its ℓ-th root representatives are precisely the ℓ-torsion elements
of the multiplicative group. -/
theorem zeroLabel_thetaRatio_roots {w : FinitePlace D.Kt} (hw : IsBadK D w) (x : completionAt D.Kt w) :
    x ^ D.ℓ = (Iut.EtaleTheta.thetaRatio (D.tate.S w hw).t (Iut.EtaleTheta.sqrtQ D w) 0)⁻¹ ↔ x ^ D.ℓ = 1 := by
  have h := Iut.EtaleTheta.qroot_pow_ell_mul_thetaRatio D hw 0
  simp only [Iut.EtaleTheta.lgpValue,zero_pow (by decide : 2 ≠ 0),pow_zero,one_pow,one_mul] at h
  change Iut.EtaleTheta.thetaRatio (D.tate.S w hw).t (Iut.EtaleTheta.sqrtQ D w) 0 = 1 at h
  rw [h,inv_one]

open scoped Pointwise in
/-- Kill the finite ambiguity in the zero-label representatives before the
tensor action. For every tensor tuple and slot, the union over the full
2ℓ-root orbit and (Ind2) is exactly the unscaled shell used in the
reference procession. This calculation only powers the reference multipliers. -/
theorem zeroLabel_powered_packet (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) (l : InitialThetaData.Lab (nC D) i) :
    let C := tuple D.placeSect (.finite p) c
    let w := sectPlace D.placeSect (c l)
    (⋃ φ ∈ LocalTheory.indAut D.Kt (.finite p) C, φ '' (⋃ ζ : completionAt D.Kt w, ⋃ _ : ζ^(2*D.ℓ) = 1,
      (LocalTheory.incl D.Kt p C l w (tuple_finite D.placeSect c l) (ζ^(2*D.ℓ))) • LocalTheory.shell D.Kt p C)) =
        vcIComp D i (.finite p) c := by
  intro C w
  let W := tensorLogShell p C
  have hz : (⋃ ζ : completionAt D.Kt w, ⋃ _ : ζ^(2*D.ℓ) = 1,
      (LocalTheory.incl D.Kt p C l w (tuple_finite D.placeSect c l) (ζ^(2*D.ℓ))) • W) = W := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun ζ => Set.iUnion_subset fun h => by rw [h,map_one,one_smul]
    · intro y hy
      apply Set.mem_iUnion₂.mpr
      exact ⟨1,one_pow _,by simpa using hy⟩
  change (⋃ φ ∈ indAut (.finite p) C, φ '' _) = W
  rw [hz]
  apply Set.Subset.antisymm
  · apply Set.iUnion₂_subset
    intro φ hφ
    simpa [W] using (image_smul_tensorLogShell (tensorAut_subset_latticeAut p C hφ) (1:ℚ_[p])).le
  · intro y hy
    exact Set.mem_iUnion₂.mpr ⟨id,id_mem_indAut (.finite p) C,Set.mem_image_of_mem id hy⟩

private theorem shellMass_rat (p : Nat.Primes) : ∃ a : ℚ, primeShellMass D p = (a:ℝ)*Real.log p := by
  have hrad (v : Fiber D.Fmod (.finite p)) : ∃ a : ℚ,
      logShellRadius (sectPlace D.placeSect v) p = (a:ℝ) := by
    obtain ⟨y,_,hy,_,hr⟩ := exists_isGreatest_logShellRadius (K := D.Kt) (p := p)
      (residueChar_sectPlace D.placeSect v)
    obtain ⟨a,ha⟩ := ordp_rat _ y hy
    exact ⟨-a,by rw [hr,ha,Rat.cast_neg]⟩
  choose a ha using hrad
  refine ⟨∑ v : Fiber D.Fmod (.finite p),
    ((localDeg _ (fiberPlace D.Fmod v):ℚ)/Module.finrank ℚ D.Fmod)*a v,?_⟩
  rw [primeShellMass,Rat.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weight_finite_eq,placeWeight,ha]
  push_cast
  ring

/-- The difference between the procession-averaged unscaled shell and the
designated hull has, at each prime, exactly the averaged integer orbit loss
after weighting the moduli places. The two global averages suffice. -/
theorem processionLoss_primeCoefficient (p : Nat.Primes) :
    (primeLogCoefficients (logVol D (hullOf D (vcI D))-D.rhsData.rhs) p:ℝ) =
      (∑ i : Fin (nC D), ∑ v : Fiber D.Fmod (.finite p),
        weight D.Fmod (.finite p) v * diagonalThetaLoss D i p v)/(nC D:ℝ) := by
  let L := Finsupp.linearCombination ℚ (fun p : Nat.Primes => Real.log p)
  let T : ℚ := ((D.ℓ:ℚ)+5)/4
  have hT : (T:ℝ) = ((D.ℓ:ℝ)+5)/4 := by dsimp [T]; push_cast; rfl
  choose a ha using shellMass_rat D
  let b : Nat.Primes →₀ ℚ := ∑ q ∈ shellPrimes D, Finsupp.single q (T*a q)
  have hb : logVol D (hullOf D (vcI D))-archimedeanShellVolume D.ℓ = L b := by
    rw [hullVolume_eq_primeShellMass,archimedeanShellVolume]
    simp only [b,L,map_sum,Finsupp.linearCombination_single,Rat.smul_def,Rat.cast_mul,hT,ha,
      mul_assoc,← Finset.mul_sum]
    ring
  have hbp : (b p:ℝ)*Real.log p = (T:ℝ)*primeShellMass D p := by
    by_cases hp : p ∈ shellPrimes D
    · simp [b,Finsupp.finsetSum_apply,Finsupp.single_apply,hp,ha,mul_assoc]
    · simp [b,Finsupp.finsetSum_apply,Finsupp.single_apply,hp,primeShellMass_eq_zero_outside D hp]
  obtain ⟨r,hr,hm⟩ := procession_profile D
  have he : logVol D (hullOf D (vcI D))-D.rhsData.rhs = L (b-r) := by
    change D.rhsData.rhs-_ = L r at hr
    rw [map_sub,← hb,← hr]
    ring
  have hpr : primeLogCoefficients (L (b-r)) = b-r :=
    Function.leftInverse_invFun Real.linearIndependent_log_primes (b-r)
  have hlog := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast p.2.one_lt)
  have hloc (i : Fin (nC D)) : ((i.val:ℝ)+2)*primeShellMass D p-designatedPacket D i (.finite p) =
      meanLoss D i p*Real.log p := by
    rw [← hullPacket_eq_card_mul_primeShellMass]
    exact (div_eq_iff hlog.ne').mp (designatedPacket_eq_meanLoss D i p)
  apply mul_right_cancel₀ hlog.ne'
  rw [he,hpr,Finsupp.sub_apply,Rat.cast_sub,sub_mul,hbp,hm,hT,← average_capsule_card_mul,
    ← sub_div,← Finset.sum_sub_distrib]
  simp_rw [hloc]
  rw [← Finset.sum_mul]
  unfold meanLoss
  ring

/-- The exact Gaussian average of a marked order normalized by 2ℓ. -/
theorem processionMean_square (a : ℝ) :
    (∑ i : Fin (nC D), ((i.val:ℝ)+1)^2*(a/(2*(D.ℓ:ℝ))))/(nC D:ℝ) = ((D.ℓ:ℝ)+1)/24*a := by
  have hn0 : (0:ℝ) < nC D := by exact_mod_cast nC_pos D
  have hn : 2*(nC D:ℝ)+1 = D.ℓ := by exact_mod_cast Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j:ℝ)+1)^2)]
  have hs : sFactor (nC D) = D.ℓ*((D.ℓ:ℝ)+1)/12 := by rw [sFactor_eq (nC_pos D),← hn]; ring
  rw [sFactor,div_eq_iff hn0.ne'] at hs
  rw [hs]
  field_simp [D.ℓ_pos.ne',hn0.ne']
  ring

/-- After removing the unscaled shell, each prime coefficient of the
procession differs from its Gaussian multiple of the marked order by less
than one log-lattice width, even with several moduli places over p. -/
theorem processionLoss_bounds (p : Nat.Primes) {C : ℝ}
    (width : ∀ v : Fiber D.Fmod (.finite p), let e := ramIdx D.Kt (sectPlace D.placeSect v)
      1+logLatticeA p e+logLatticeB p e ≤ C) :
    let b : ℝ := primeLogCoefficients (logVol D (hullOf D (vcI D))-D.rhsData.rhs) p
    let y := ((D.ℓ:ℝ)+1)/24*((markedPrimeOrder D p:ℝ)/Module.finrank ℚ D.Fmod)
    0 ≤ y-b ∧ y-b < C := by
  intro b y
  let h : ℝ := (markedPrimeOrder D p:ℝ)/Module.finrank ℚ D.Fmod
  let f (i : Fin (nC D)) := ((i.val:ℝ)+1)^2*(h/(2*D.ℓ))-meanLoss D i p
  have hnorm : h/(2*D.ℓ) = markedPrimeOrder D p/orderGrid D := by dsimp [h,orderGrid]; ring
  have he (i : Fin (nC D)) : 0 ≤ f i ∧ f i < C := by
    dsimp only [f]
    rw [hnorm]
    exact meanLoss_bounds D i p width
  have hb : y-b = (∑ i, f i)/(nC D:ℝ) := by
    dsimp only [b,f]
    rw [processionLoss_primeCoefficient,Finset.sum_sub_distrib,sub_div,processionMean_square]
    rfl
  have hn0 : (0:ℝ) < nC D := by exact_mod_cast nC_pos D
  rw [hb]
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (he i).1) hn0.le, (div_lt_iff₀ hn0).mpr ?_⟩
  calc
    _ < ∑ _i : Fin (nC D), C := Finset.sum_lt_sum_of_nonempty ⟨⟨0,nC_pos D⟩,Finset.mem_univ _⟩
      fun i _ => (he i).2
    _ = _ := by simp [mul_comm]

/-- One prime coefficient of the scalar difference of the two means
recovers the residue-degree weighted marked order on any moduli field
once its bounded rounding error fits in one integer grid interval. -/
theorem markedPrimeOrder_from_processionLoss (p : Nat.Primes) {C : ℝ}
    (width : ∀ v : Fiber D.Fmod (.finite p), let e := ramIdx D.Kt (sectPlace D.placeSect v)
      1+logLatticeA p e+logLatticeB p e ≤ C)
    (resolve : (Module.finrank ℚ D.Fmod:ℝ)*C ≤ ((D.ℓ:ℝ)+1)/24) :
    ⌈(Module.finrank ℚ D.Fmod:ℝ)*(primeLogCoefficients (logVol D (hullOf D (vcI D))-D.rhsData.rhs) p:ℝ) /
      (((D.ℓ:ℝ)+1)/24)⌉ = (markedPrimeOrder D p:ℤ) := by
  let d : ℝ := Module.finrank ℚ D.Fmod
  let g := ((D.ℓ:ℝ)+1)/24
  let m : ℝ := markedPrimeOrder D p
  let b : ℝ := primeLogCoefficients (logVol D (hullOf D (vcI D))-D.rhsData.rhs) p
  have hd : 0 < d := by dsimp [d]; exact_mod_cast Module.finrank_pos
  have hg : 0 < g := by dsimp [g]; positivity
  have he := processionLoss_bounds D p width
  change 0 ≤ g*(m/d)-b ∧ g*(m/d)-b < C at he
  have heq : d*(g*(m/d)) = m*g := by field_simp
  have hhi := mul_le_mul_of_nonneg_left (sub_nonneg.mp he.1) hd.le
  have hlo := mul_lt_mul_of_pos_left he.2 hd
  rw [mul_sub,heq] at hlo
  rw [heq] at hhi
  apply Int.ceil_eq_iff.mpr
  change m-1 < d*b/g ∧ d*b/g ≤ m
  exact ⟨(lt_div_iff₀ hg).mpr (by change d*C ≤ g at resolve; linarith only [hlo,resolve]),
    (div_le_iff₀ hg).mpr hhi⟩

/-- Decode the q-pilot magnitude from one shell-relative global
procession reading Y, the auxiliary prime and the moduli degree. -/
def pilotFromProcessionLoss (ℓ d : ℕ) (Y : ℝ) : ℝ :=
  ∑ᶠ p : Nat.Primes, (⌈(d:ℝ)*(primeLogCoefficients Y p:ℝ)/(((ℓ:ℝ)+1)/24)⌉:ℝ)*Real.log p/(2*ℓ*d)

theorem pilotFromProcessionLoss_eq {C : ℝ}
    (width : ∀ (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)), let e := ramIdx D.Kt (sectPlace D.placeSect v)
      1+logLatticeA p e+logLatticeB p e ≤ C)
    (resolve : (Module.finrank ℚ D.Fmod:ℝ)*C ≤ ((D.ℓ:ℝ)+1)/24) :
    pilotFromProcessionLoss D.ℓ (Module.finrank ℚ D.Fmod) (logVol D (hullOf D (vcI D))-D.rhsData.rhs) =
      D.qPilot.absLogQ := by
  have ht : (finiteThetaTotals D).1 = D.qPilot.absLogQ := congrArg Prod.fst (finiteThetaTotals_eq D)
  rw [← ht]
  unfold pilotFromProcessionLoss finiteThetaTotals
  dsimp only
  apply finsum_congr
  intro p
  rw [markedPrimeOrder_from_processionLoss D p (width p) resolve,(two_finiteThetaReadings D p).1,logQAt_eq_markedPrimeOrder]
  push_cast
  ring

/-- On sufficiently high bounded-degree tripod points, every admissible
selection resolves the entire marked magnitude from the difference of the
two final procession averages. The residual order test uses the measured
designated output R and this same recovered input. -/
theorem processionLoss_selected (d : ℕ) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      let a := pilotFromProcessionLoss ℓ (Module.finrank ℚ D.Fmod) (logVol D (hullOf D (vcI D))-D.rhsData.rhs)
      a = D.qPilot.absLogQ ∧ (Corollary312Variant (concreteVariantData D) ↔ -a ≤ D.rhsData.rhs) := by
  let N := max 1 (552960*d)
  obtain ⟨L,hL⟩ := logarithmic_factor_eventually (N := N) (Nat.zero_lt_one.trans_le (le_max_left _ _))
    (by norm_num : (0:ℝ) < 1/48)
  refine ⟨(max 7 L)^2,fun x hx hh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  have hbound : max 7 L ≤ (ℓ:ℝ) := (le_abs_self _).trans ((Real.abs_le_sqrt hh.le).trans s.lower)
  let C := 7+2*Real.log N+8*Real.log ℓ
  have hdeg : Module.finrank ℚ D.F ≤ N := (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
    (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans
    ((Nat.mul_le_mul_left _ hx).trans (le_max_right _ _))
  have hN : Module.finrank ℚ D.Fmod ≤ N := ((dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx).trans
    ((show d ≤ 552960*d by omega).trans (le_max_right _ _))
  have h := pilotFromProcessionLoss_eq D (C := C) (fun p v => by
    have hw := localShellWidth_mul_log_le D hdeg p (sectPlace D.placeSect v)
    rw [mul_comm (Real.log _),← add_assoc] at hw
    exact le_of_mul_le_mul_right hw (Real.log_pos (by exact_mod_cast p.2.one_lt))) (by
      have hC : 0 ≤ C := by dsimp [C]; positivity [Real.log_natCast_nonneg]
      have hb : (Module.finrank ℚ D.Fmod:ℝ)*C ≤ (1/48:ℝ)*(ℓ+9) :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hC).trans (hL ℓ ((le_max_right _ _).trans hbound))
      change _ ≤ ((ℓ:ℝ)+1)/24
      have h7r : (7:ℝ) ≤ ℓ := by exact_mod_cast h7
      linarith only [hb,h7r])
  refine ⟨h,?_⟩
  change Corollary312Variant (concreteVariantData D) ↔ -pilotFromProcessionLoss D.ℓ _ _ ≤ D.rhsData.rhs
  rw [h]
  rfl

end
end MochizukiABC
