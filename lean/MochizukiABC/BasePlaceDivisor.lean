import MochizukiABC.WeightedPacketDeterminant
import MochizukiABC.PrimeStripPacket
import MochizukiABC.PilotFiniteSection

/-! # Arithmetic divisors with the base place retained

Each place of the field of moduli receives the packet reading conditional
on that base place. The arithmetic degree then averages these readings
with the field-of-moduli weights. At infinity we use the packet Haar reading.
-/

namespace MochizukiABC
open Iut Iut.LocalTheory Iut.Wall Iut.Frobenioid Iut.Arakelov NumberField
open CategoryTheory
open scoped Classical Pointwise
noncomputable section

variable (K : Type) [Field K] [NumberField K]

private def basePlaceUnit : (t : RationalPlace) → Fiber K t → ArithDiv K
  | .finite p, v => (Finsupp.single (fiberPlace K v) ((ramIdx K (fiberPlace K v) : ℝ) / Real.log p), 0)
  | .infinite, v => (0, Pi.single (fiberInfPlace K v) 1)

private theorem degree_basePlaceUnit (t : RationalPlace) (v : Fiber K t) :
    degArith K (basePlaceUnit K t v) = weight K t v * Module.finrank ℚ K := by
  have hd := (LocalTheory.finrank_pos K).ne'
  cases t with
  | finite p =>
    let b := fiberPlace K v
    have hlog : Real.log (primeNorm b) = inertDeg K b * Real.log p := by
      rw [primeNorm, absNorm_eq_pow_residueChar, Nat.cast_pow, Real.log_pow, residueChar_fiberPlace]
    rw [weight_finite_eq, degArith_apply]
    simp only [basePlaceUnit, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finsupp.sum_single_index (by simp)]
    change _ * Real.log (primeNorm b) = placeWeight K b * _
    rw [hlog, placeWeight, localDeg, Nat.cast_mul]
    field_simp [(Real.log_pos (by exact_mod_cast p.2.one_lt : (1:ℝ) < p)).ne',hd]
    exact mul_comm _ _
  | infinite =>
    let b := fiberInfPlace K v
    have hw : weight K .infinite v = (b.mult : ℝ) / Module.finrank ℚ K := by
      unfold weight
      rw [fiberInfPlace_spec K v]
      rfl
    rw [degArith_apply,hw]
    simp [basePlaceUnit,Pi.single_apply,hd,b]

/-- The field-of-moduli place as an element of its rational-prime fiber. -/
def placeInFiber (u : FinitePlace K) : Fiber K (.finite ⟨residueChar u, residueChar_prime u⟩) :=
  (fiberFiniteEquiv K _).symm ⟨u,rfl⟩

private theorem fiberPlace_placeInFiber (u : FinitePlace K) :
    fiberPlace K (placeInFiber K u) = u := by simp [fiberPlace, placeInFiber]

private theorem finite_component (u : FinitePlace K) (f : ∀ t, Fiber K t → ℝ) (t : RationalPlace) :
    ((∑ v : Fiber K t, f t v • basePlaceUnit K t v : ArithDiv K).1 u) =
      if t = .finite ⟨residueChar u,residueChar_prime u⟩ then
        f (.finite ⟨residueChar u,residueChar_prime u⟩) (placeInFiber K u) *
          ((ramIdx K u : ℝ) / Real.log (residueChar u)) else 0 := by
  classical
  simp only [Prod.fst_sum,Finsupp.finsetSum_apply,Prod.smul_fst,Finsupp.smul_apply,smul_eq_mul]
  cases t with
  | infinite => simp [basePlaceUnit]
  | finite p =>
    by_cases hp : p = ⟨residueChar u,residueChar_prime u⟩
    · subst p
      rw [if_pos rfl, Finset.sum_eq_single (placeInFiber K u)]
      · simp [basePlaceUnit,fiberPlace_placeInFiber]
      · intro b _ hb
        have hne : u ≠ fiberPlace K b := by
          intro h
          apply hb
          exact (fiberFiniteEquiv K _).injective (Subtype.ext (h.symm.trans (fiberPlace_placeInFiber K u).symm))
        simp [basePlaceUnit,Finsupp.single_eq_of_ne hne]
      · simp
    · rw [if_neg (fun h => hp (RationalPlace.finite.inj h))]
      apply Finset.sum_eq_zero
      intro b _
      have hne : u ≠ fiberPlace K b := by
        intro h
        exact hp (Subtype.ext ((residueChar_fiberPlace K b).symm.trans (congrArg residueChar h.symm)))
      simp [basePlaceUnit,Finsupp.single_eq_of_ne hne]

variable (D : InitialThetaData.{0})

/-- Fixed-place signed log-volume of one capsule of an arbitrary packet region. -/
def baseReading (U : Region D) (i : Fin (nC D)) (α : InitialThetaData.Lab (nC D) i)
    (t : RationalPlace) (v : Fiber D.Fmod t) : ℝ :=
  baseMean (weight D.Fmod t) α v (fun c => LocalTheory.componentVol D.Kt t (tuple D.placeSect t c)
    (proj D.placeSect t c ((U i).region t)))

theorem sum_baseReading (U : Region D) (i : Fin (nC D)) (α : InitialThetaData.Lab (nC D) i)
    (t : RationalPlace) :
    (∑ v, weight D.Fmod t v * baseReading D U i α t v) = capsulePacketVolumes D U i t := by
  unfold baseReading
  rw [sum_baseMean _ (weight_sum_one _ _), capsulePacketVolumes_apply, packetVol_eq]
  rfl

private theorem baseReading_zero (U : Region D) (i : Fin (nC D)) (α : InitialThetaData.Lab (nC D) i)
    (t : RationalPlace) (he : (U i).region t = ((VC D).packet i t).integralRegion) (v : Fiber D.Fmod t) :
    baseReading D U i α t v = 0 := by
  have hc (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod t) :
      proj D.placeSect t c ((U i).region t) = LocalTheory.integral D.Kt t (tuple D.placeSect t c) := by
    rw [he]
    exact proj_productRegion D.placeSect t _ (fun t => ⟨1, one_mem_integral D.Kt _ _⟩) c
  simp only [baseReading, baseMean, hc, LocalTheory.componentVol_integral, mul_zero, Finset.sum_const_zero]

/-- Divisor over the field of moduli formed from fixed-base packet readings.
The finite sum uses the support of the regions themselves to allow cancellation
between different places above the same rational prime. -/
def basePlaceDivisor (U : Region D) (lab : ∀ i, InitialThetaData.Lab (nC D) i) : ArithDiv D.Fmod :=
  ((nC D : ℝ)⁻¹) • ∑ i : Fin (nC D), ∑ t ∈ (U i).finiteSupport.toFinset,
    ∑ v : Fiber D.Fmod t, (-baseReading D U i (lab i) t v) • basePlaceUnit D.Fmod t v

/-- Retaining all base-place coefficients gives exactly the same normalized
global degree as the full packet log-volume with the divisor sign convention. -/
theorem degree_basePlaceDivisor (U : Region D) (lab : ∀ i, InitialThetaData.Lab (nC D) i) :
    degArith D.Fmod (basePlaceDivisor D U lab) / Module.finrank ℚ D.Fmod = -logVol D U := by
  let d := (Module.finrank ℚ D.Fmod : ℝ)
  let V := vol D.placeSect (nC D)
  have hloc (i : Fin (nC D)) (t : RationalPlace) :
      degArith D.Fmod (∑ v : Fiber D.Fmod t, (-baseReading D U i (lab i) t v) • basePlaceUnit D.Fmod t v) =
        -capsulePacketVolumes D U i t * d := by
    rw [map_sum, ← sum_baseReading D U i (lab i) t, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, degree_basePlaceUnit, smul_eq_mul]
    dsimp only [d]
    ring
  have hvol (i : Fin (nC D)) :
      (∑ t ∈ (U i).finiteSupport.toFinset, capsulePacketVolumes D U i t) = V.globalVol (U i) := by
    symm
    apply finsum_eq_sum_of_support_subset
    intro t ht
    by_contra hn
    have he : (U i).region t = ((VC D).packet i t).integralRegion := by simpa using hn
    apply ht
    change capsulePacketVolumes D U i t = 0
    rw [← sum_baseReading D U i (lab i)]
    simp [baseReading_zero D U i (lab i) t he]
  rw [basePlaceDivisor,map_smul,map_sum,smul_eq_mul]
  simp only [map_sum,hloc, ← Finset.sum_mul, Finset.sum_neg_distrib,hvol]
  change (nC D : ℝ)⁻¹ * (-(∑ i, V.globalVol (U i)) * d) / d = -((∑ i, V.globalVol (U i)) / nC D)
  field_simp [show d ≠ 0 from (LocalTheory.finrank_pos D.Fmod).ne', show (nC D : ℝ) ≠ 0 by exact_mod_cast (Wall.nC_pos D).ne']

/-- At each finite place the divisor records its own base reading, including
when other places above the same prime have different Tate orders. -/
theorem basePlaceDivisor_finite (U : Region D) (lab : ∀ i, InitialThetaData.Lab (nC D) i)
    (u : FinitePlace D.Fmod) :
    let t := RationalPlace.finite ⟨residueChar u, residueChar_prime u⟩
    (basePlaceDivisor D U lab).1 u =
      -((∑ i, baseReading D U i (lab i) t (placeInFiber D.Fmod u)) / nC D) *
        ((ramIdx D.Fmod u : ℝ) / Real.log (residueChar u)) := by
  let t := RationalPlace.finite ⟨residueChar u,residueChar_prime u⟩
  let v := placeInFiber D.Fmod u
  let e := (ramIdx D.Fmod u : ℝ) / Real.log (residueChar u)
  have hloc (i : Fin (nC D)) :
      ((∑ s ∈ (U i).finiteSupport.toFinset, ∑ b : Fiber D.Fmod s,
        (-baseReading D U i (lab i) s b) • basePlaceUnit D.Fmod s b : ArithDiv D.Fmod).1 u) =
          -(baseReading D U i (lab i) t v) * e := by
    rw [Prod.fst_sum,Finsupp.finsetSum_apply]
    simp_rw [finite_component D.Fmod u (fun s b => -baseReading D U i (lab i) s b)]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have he : (U i).region t = ((VC D).packet i t).integralRegion := by simpa [t] using h
      rw [baseReading_zero D U i (lab i) t he v,neg_zero,zero_mul]
  dsimp only
  rw [basePlaceDivisor,Prod.smul_fst,Finsupp.smul_apply,Prod.fst_sum,Finsupp.finsetSum_apply]
  simp only [hloc,smul_eq_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
  dsimp only [t,v,e]
  ring

/-- The carrier of the input line contributes its local Tate-root order at the base
and its rational-prime mean in every other slot. -/
theorem baseReading_q (lab : ∀ i, InitialThetaData.Lab (nC D) i)
    (i : Fin (nC D)) (α : InitialThetaData.Lab (nC D) i) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    baseReading D (pow D (fun _ => 1) lab (integralRegion D)) i α (.finite p) v =
      if lab i = α then baseQDegree D p v else ∑ b, weight D.Fmod (.finite p) b * baseQDegree D p b := by
  let U := pow D (fun _ => 1) lab (integralRegion D)
  have he (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
      proj D.placeSect (.finite p) c ((U i).region (.finite p)) =
        powElt D (fun _ => 1) lab i p c • LocalTheory.integral D.Kt (.finite p) (tuple D.placeSect _ c) := by
    rw [show proj D.placeSect (.finite p) c ((U i).region (.finite p)) = _ from
      proj_pow D (fun _ => 1) lab (integralRegion D) i p c]
    congr 1
    exact proj_productRegion D.placeSect _ _ (fun t => ⟨1,one_mem_integral D.Kt _ _⟩) c
  change baseReading D U i α (.finite p) v = _
  unfold baseReading
  simp_rw [he]
  exact baseMean_qLine D i p α v lab

/-- Each mismatched capsule replaces the local q reading by the same prime
mean. Thus the accumulated error is exactly the mismatch count times the
difference between the prime mean and the local value. -/
theorem baseReading_q_error (lab α : ∀ i, InitialThetaData.Lab (nC D) i)
    (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    let U := pow D (fun _ => 1) lab (integralRegion D)
    let q := baseQDegree D p
    (∑ i, (baseReading D U i (α i) (.finite p) v - q v)) =
      ((Finset.univ.filter fun i => lab i ≠ α i).card : ℝ) *
        ((∑ b, weight D.Fmod (.finite p) b * q b) - q v) := by
  dsimp only
  simp_rw [baseReading_q]
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : lab i = α i <;> simp [h]

/-- The mean over capsules retains a specified input coefficient precisely when
all carriers agree with their bases or that coefficient already equals the
rational-prime mean. -/
theorem baseReading_q_exact_iff (lab α : ∀ i, InitialThetaData.Lab (nC D) i)
    (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    let U := pow D (fun _ => 1) lab (integralRegion D)
    (∑ i, baseReading D U i (α i) (.finite p) v) / nC D = baseQDegree D p v ↔
      (∀ i, lab i = α i) ∨ (∑ b, weight D.Fmod (.finite p) b * baseQDegree D p b) = baseQDegree D p v := by
  dsimp only
  have h := baseReading_q_error D lab α p v
  dsimp only at h
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : (nC D : ℝ) ≠ 0 := by exact_mod_cast (Wall.nC_pos D).ne'
  rw [div_eq_iff hn, mul_comm (baseQDegree D p v), ← sub_eq_zero, h, mul_eq_zero,
    Nat.cast_eq_zero, Finset.card_filter_eq_zero_iff, sub_eq_zero]
  simp

open Iut.Multiradial.PrimeStrip in
/-- Exact equality in the arithmetic divisor group of the field of moduli
between the fixed-base input and the independently reconstructed strip divisor. -/
theorem basePlaceDivisor_q_eq_strip (lab : ∀ i, InitialThetaData.Lab (nC D) i) (P : FRlfBlackStrip D) :
    basePlaceDivisor D (pow D (fun _ => 1) lab (integralRegion D)) lab = calibratedStripDivisor P.X := by
  let U := pow D (fun _ => 1) lab (integralRegion D)
  apply Prod.ext
  · apply Finsupp.ext
    intro u
    rw [basePlaceDivisor_finite,calibratedStripDivisor_finite]
    simp only [baseReading_q,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hr : sectPlace D.placeSect (placeInFiber D.Fmod u) = D.V.sectFin u := by
      change D.V.sectFin (fiberPlace D.Fmod (placeInFiber D.Fmod u)) = _
      rw [fiberPlace_placeInFiber]
    have hq : baseQDegree D ⟨residueChar u,residueChar_prime u⟩ (placeInFiber D.Fmod u) =
        -(ordp D.Kt (D.V.sectFin u) (D.qroot (D.V.sectFin u))) * Real.log (residueChar u) := by
      unfold baseQDegree
      rw [hr]
    rw [hq]
    field_simp [(Real.log_pos (by exact_mod_cast (residueChar_prime u).one_lt :
      (1:ℝ) < residueChar u)).ne',show (nC D : ℝ) ≠ 0 by exact_mod_cast (Wall.nC_pos D).ne']
  · have hzero (i : Fin (nC D)) (t : RationalPlace) (v : Fiber D.Fmod t) :
        ((-baseReading D U i (lab i) t v) • basePlaceUnit D.Fmod t v).2 = 0 := by
      cases t with
      | finite p => simp [basePlaceUnit]
      | infinite =>
        have he : (U i).region .infinite = ((VC D).packet i .infinite).integralRegion := rfl
        rw [baseReading_zero D U i (lab i) .infinite he v,neg_zero,zero_smul]
        rfl
    change (basePlaceDivisor D U lab).2 = 0
    simp only [basePlaceDivisor,Prod.smul_snd,Prod.snd_sum,hzero,Finset.sum_const_zero,smul_zero]

/-- The finite coefficients of the designated output can be computed from the
localized hull volumes. These are the readings realized by weighted determinants. -/
theorem baseReading_thetaHull (lab : ∀ i, InitialThetaData.Lab (nC D) i)
    (i : Fin (nC D)) (α : InitialThetaData.Lab (nC D) i)
    (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    baseReading D (hullOf D (thetaImage D lab)) i α (.finite p) v =
      baseMean (weight D.Fmod (.finite p)) α v (fun c => labelHullVolume D i (.finite p) c {lab i}) := by
  unfold baseReading
  apply congrArg (baseMean _ _ _)
  funext c
  rw [show proj D.placeSect (.finite p) c ((hullOf D (thetaImage D lab) i).region (.finite p)) = _ from
    proj_hull_productRegion D.placeSect _ i (.finite p) _
      (fun b => D.thetaComponentOn_admissible _ i {lab i} (Set.singleton_nonempty _) (.finite p) b) _]
  rfl

private theorem baseReading_thetaHull_rat (lab : ∀ i, InitialThetaData.Lab (nC D) i)
    (i : Fin (nC D)) (α : InitialThetaData.Lab (nC D) i)
    (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    ∃ r : ℚ, baseReading D (hullOf D (thetaImage D lab)) i α (.finite p) v = (r : ℝ) * Real.log p := by
  choose r hr using thetaComponent_hull_rat D lab i p
  choose b hb using fun c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p) => tupleWeight_rat p c
  refine ⟨∑ c, b c * r (Function.update c α v), ?_⟩
  rw [baseReading, baseMean, Rat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  change tupleWeight (.finite p) c * _ = _
  rw [hb c, hr, Rat.cast_mul, mul_assoc]

/-- The actual designated hull has rational finite coefficients at each
individual base place. -/
theorem basePlaceDivisor_thetaHull_rat (lab α : ∀ i, InitialThetaData.Lab (nC D) i)
    (u : FinitePlace D.Fmod) :
    ∃ r : ℚ, (basePlaceDivisor D (hullOf D (thetaImage D lab)) α).1 u = (r : ℝ) := by
  let p : Nat.Primes := ⟨residueChar u,residueChar_prime u⟩
  choose r hr using fun i => baseReading_thetaHull_rat D lab i (α i) p (placeInFiber D.Fmod u)
  refine ⟨-((∑ i, r i) / nC D) * ramIdx D.Fmod u, ?_⟩
  rw [basePlaceDivisor_finite]
  change -((∑ i, baseReading D _ i (α i) (.finite p) _) / _) * (_ / Real.log (p:ℕ)) = _
  simp only [hr, ← Finset.sum_mul, Rat.cast_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  field_simp [(Real.log_pos (by exact_mod_cast p.2.one_lt : (1:ℝ) < p)).ne']

/-- One positive tensor power of the designated hull gives a classical arithmetic
divisor over the field of moduli with all base places retained. -/
theorem basePlaceDivisor_thetaHull_integral_power (lab α : ∀ i, InitialThetaData.Lab (nC D) i) :
    ∃ n : ℕ, 0 < n ∧ ∃ Z : ArithDivZ D.Fmod,
      castDiv D.Fmod Z = n • basePlaceDivisor D (hullOf D (thetaImage D lab)) α :=
  exists_integral_multiple_of_rational_finite _ (basePlaceDivisor_thetaHull_rat D lab α)

open Iut.Multiradial.PrimeStrip in
/-- The difference between the marked input and the designated hull, with
all base-place coefficients retained on the field of moduli. -/
def basePlaceComparison (P : FRlfBlackStrip D) (lab α : ∀ i, InitialThetaData.Lab (nC D) i) : ArithDiv D.Fmod :=
  calibratedStripDivisor P.X - basePlaceDivisor D (hullOf D (thetaImage D lab)) α

open Iut.Multiradial.PrimeStrip in
theorem degree_basePlaceComparison (P : FRlfBlackStrip D) (lab α : ∀ i, InitialThetaData.Lab (nC D) i) :
    degArith D.Fmod (basePlaceComparison D P lab α) / Module.finrank ℚ D.Fmod = -pilotDeficit D := by
  rw [basePlaceComparison, map_sub, sub_div, ← basePlaceDivisor_q_eq_strip D (labOne D) P,
    degree_basePlaceDivisor, degree_basePlaceDivisor, ← rhs_eq_logVol_image D lab]
  change -logVol D (qRegion D) - _ = _
  rw [logVol_qRegion, pilotDeficit_eq]
  change -(-D.qPilot.absLogQ) - (-D.rhsData.rhs) = -(-D.qPilot.absLogQ - D.rhsData.rhs)
  ring

open Iut.Multiradial.PrimeStrip in
/-- A single scalar of the field of moduli corrects every finite coefficient of
the comparison simultaneously, on a positive power. -/
theorem basePlace_comparison_cancel_finite (P : FRlfBlackStrip D) (lab α : ∀ i, InitialThetaData.Lab (nC D) i) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : D.Fmodˣ,
      (n • (basePlaceComparison D P lab α) +
        classicalPrincipal D.Fmod (Additive.ofMul a)).1 = 0 := by
  apply exists_scalar_cancelling_finite
  intro u
  obtain ⟨r, hr⟩ := basePlaceDivisor_thetaHull_rat D lab α u
  obtain ⟨q, hq⟩ := ordp_rat _ _ (D.qroot_ne_zero (D.V.sectFin u))
  refine ⟨ramIdx D.Fmod u * q - r, ?_⟩
  rw [basePlaceComparison, Prod.fst_sub, Finsupp.sub_apply, calibratedStripDivisor_finite, hq, hr]
  push_cast
  rfl

open Iut.Multiradial.PrimeStrip in
/-- After exact finite cancellation over the field of moduli, every archimedean
coefficient can be made equal to the global surplus times the power up to a
bounded error. The bound is independent of the multiple of the chosen power. -/
theorem basePlace_comparison_bounded_arch (P : FRlfBlackStrip D) (lab α : ∀ i, InitialThetaData.Lab (nC D) i) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ a : D.Fmodˣ,
      let R := (k*n) • (basePlaceComparison D P lab α) +
        classicalPrincipal D.Fmod (Additive.ofMul a)
      R.1 = 0 ∧ ∀ v, |R.2 v + (k*n:ℕ) * pilotDeficit D| ≤ C := by
  simpa only [mul_neg, sub_neg_eq_add] using balanced_sections_of_finite_correction _ _
    ((div_eq_iff (LocalTheory.finrank_pos D.Fmod).ne').mp (degree_basePlaceComparison D P lab α))
    (basePlace_comparison_cancel_finite D P lab α)

open Iut.Multiradial.PrimeStrip in
/-- A strict per-power archimedean tolerance is attainable by one global scalar
with every finite coefficient canceled exactly if and only if it exceeds the
pilot deficit. This identifies the optimal cost even when its sign is unknown. -/
theorem basePlace_arch_tolerance_iff (P : FRlfBlackStrip D) (lab α : ∀ i, InitialThetaData.Lab (nC D) i)
    (t : ℝ) :
    (∃ n : ℕ, 0 < n ∧ ∃ a : D.Fmodˣ,
      let R := n • basePlaceComparison D P lab α + classicalPrincipal D.Fmod (Additive.ofMul a)
      R.1 = 0 ∧ ∀ v, -(n*t) < R.2 v) ↔ pilotDeficit D < t := by
  let Z := basePlaceComparison D P lab α
  have hd := LocalTheory.finrank_pos D.Fmod
  have hZ := (div_eq_iff hd.ne').mp (degree_basePlaceComparison D P lab α)
  constructor
  · rintro ⟨n, hn, a, hfin, harch⟩
    let R := n • Z + classicalPrincipal D.Fmod (Additive.ofMul a)
    have hap : degArith D.Fmod (classicalPrincipal D.Fmod (Additive.ofMul a)) = 0 := by
      change degArith D.Fmod (castDiv D.Fmod (divZ D.Fmod (Additive.ofMul a))) = 0
      rw [castDiv_divZ]
      exact degArith_ratFun (divOf_mem _)
    have hdeg : degArith D.Fmod R = -(n * pilotDeficit D) * Module.finrank ℚ D.Fmod := by
      rw [show R = n • Z + _ from rfl, map_add, map_nsmul, hap, add_zero, nsmul_eq_mul]
      dsimp only [Z]
      rw [hZ]
      ring
    have hsum : ∑ v : InfinitePlace D.Fmod, (v.mult:ℝ) * (-(n*t)) < degArith D.Fmod R := by
      rw [degArith_apply, show R.1 = 0 from hfin, Finsupp.sum_zero_index, zero_add]
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      exact fun v _ => mul_lt_mul_of_pos_left (harch v) (by exact_mod_cast v.mult_pos)
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, mul_comm, hdeg] at hsum
    have h := (mul_lt_mul_iff_left₀ hd).mp hsum
    exact (mul_lt_mul_iff_right₀ (show (0:ℝ) < n by exact_mod_cast hn)).mp (neg_lt_neg_iff.mp h)
  · intro ht
    obtain ⟨n, hn, C, hC, h⟩ := basePlace_comparison_bounded_arch D P lab α
    obtain ⟨k, hk⟩ := exists_nat_gt (C / (t - pilotDeficit D))
    have hpos := sub_pos.mpr ht
    have hkpos : 0 < k := by exact_mod_cast ((div_nonneg hC hpos.le).trans_lt hk)
    have hlarge : C < (k*n:ℕ) * (t - pilotDeficit D) :=
      ((div_lt_iff₀ hpos).mp hk).trans_le (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_mul_of_pos_right k hn) hpos.le)
    obtain ⟨a, hf, ha⟩ := h k
    refine ⟨k*n, mul_pos hkpos hn, a, hf, fun v => ?_⟩
    have hb := (abs_le.mp (ha v)).1
    linarith only [hb, hlarge]

open Iut.Multiradial.PrimeStrip in
/-- At the optimal tolerance, attaining the weak bound is equivalent to the
degree-zero arithmetic divisor becoming principal on a positive power. -/
theorem basePlace_arch_boundary_iff (P : FRlfBlackStrip D) (lab α : ∀ i, InitialThetaData.Lab (nC D) i) :
    let Z := basePlaceComparison D P lab α
    let T : ArithDiv D.Fmod := (0, fun _ => pilotDeficit D)
    (∃ n : ℕ, 0 < n ∧ ∃ a : D.Fmodˣ,
      let R := n • Z + classicalPrincipal D.Fmod (Additive.ofMul a)
      R.1 = 0 ∧ ∀ v, -(n * pilotDeficit D) ≤ R.2 v) ↔
    ∃ n : ℕ, 0 < n ∧ ∃ b : Additive D.Fmodˣ, n • (Z+T) = classicalPrincipal D.Fmod b := by
  intro Z T
  have hT : degArith D.Fmod T = Module.finrank ℚ D.Fmod * pilotDeficit D := by
    rw [degArith_apply]
    change (0 : FinitePlace D.Fmod →₀ ℝ).sum _ + ∑ v : InfinitePlace D.Fmod, (v.mult:ℝ)*pilotDeficit D = _
    rw [Finsupp.sum_zero_index,zero_add,← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
  have hd := (div_eq_iff (LocalTheory.finrank_pos D.Fmod).ne').mp (degree_basePlaceComparison D P lab α)
  have hz : degArith D.Fmod (Z+T) = 0 := by rw [map_add,hT,show degArith D.Fmod Z = _ from hd]; ring
  constructor
  · rintro ⟨n, hn, a, hf, hi⟩
    have heff : n • (Z+T) + classicalPrincipal D.Fmod (Additive.ofMul a) ∈ effCone D.Fmod := by
      rw [smul_add,add_right_comm,mem_effCone]
      constructor
      · intro w
        rw [Prod.fst_add, hf, zero_add]
        simp [T]
      · intro v
        change 0 ≤ (n • Z + classicalPrincipal D.Fmod (Additive.ofMul a)).2 v + n • pilotDeficit D
        rw [nsmul_eq_mul]
        linarith only [hi v]
    exact ((exists_classical_section_iff (Z+T)).mp ⟨n, hn, Additive.ofMul a, heff⟩).resolve_left (by simp [hz])
  · rintro ⟨n, hn, b, hb⟩
    refine ⟨n, hn, (-b).toMul, ?_⟩
    have he : n • Z + classicalPrincipal D.Fmod (-b) = -(n • T) := by
      rw [map_neg, ← hb, smul_add]
      abel
    change (n • Z + classicalPrincipal D.Fmod (-b)).1 = 0 ∧
      ∀ v, -(n * pilotDeficit D) ≤ (n • Z + classicalPrincipal D.Fmod (-b)).2 v
    rw [he]
    simp [T,nsmul_eq_mul]

open Iut.Multiradial.PrimeStrip in
/-- A linear arrow from the designated hull divisor to the marked input over
the field of moduli is equivalent to the numerical Step (xi) variant.
The input and output keep all base-place coefficients. -/
theorem variant_iff_basePlace_hom (P : FRlfBlackStrip D)
    (lab α : ∀ i, InitialThetaData.Lab (nC D) i) :
    Corollary312Variant (concreteVariantData D) ↔
      ∃ f : (⟨pt, basePlaceDivisor D (hullOf D (thetaImage D lab)) α⟩ : GlobalRealified D.Fmod) ⟶
        ⟨pt, calibratedStripDivisor P.X⟩, f.deg = 1 := by
  rw [exists_degreeOne_hom_iff, GlobalRealified.degreeNorm_mk, GlobalRealified.degreeNorm_mk,
    ← basePlaceDivisor_q_eq_strip D (labOne D) P, degree_basePlaceDivisor, degree_basePlaceDivisor,
    ← rhs_eq_logVol_image D lab, neg_le_neg_iff]
  change Corollary312Variant _ ↔ logVol D (qRegion D) ≤ _
  rw [logVol_qRegion]
  rfl

end
end MochizukiABC
