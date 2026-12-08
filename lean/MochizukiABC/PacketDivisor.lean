import Iut.Frobenioid.GlobalPic
import Iut.Frobenioid.Wall

namespace MochizukiABC

open Iut Iut.Frobenioid Iut.Arakelov Iut.Wall NumberField CategoryTheory

noncomputable section

/-- Pull back one unit of rational local log-degree. Its coefficient over a finite
prime p is e(w/p)/log p. At infinity all archimedean coefficients are one. -/
def rationalPlaceDivisor (K : Type*) [Field K] [NumberField K] : RationalPlace → ArithDiv K
  | .finite p => by
    classical
    letI := LocalTheory.fiber_finite K p
    letI := Fintype.ofFinite {w : FinitePlace K // residueChar w = p}
    exact ∑ w : {w : FinitePlace K // residueChar w = p},
      (Finsupp.single w.1 ((ramIdx K w.1 : ℝ) / Real.log p), 0)
  | .infinite => (0, fun _ => 1)

private theorem rationalPlaceDivisor_finite (K : Type*) [Field K] [NumberField K]
    (v : RationalPlace) (w : FinitePlace K) :
    (rationalPlaceDivisor K v).1 w =
      if v = .finite ⟨residueChar w, residueChar_prime w⟩ then
        (ramIdx K w : ℝ) / Real.log (residueChar w) else 0 := by
  classical
  cases v with
  | infinite => simp [rationalPlaceDivisor]
  | finite p =>
    letI := LocalTheory.fiber_finite K p
    letI := Fintype.ofFinite {w : FinitePlace K // residueChar w = p}
    rw [rationalPlaceDivisor,Prod.fst_sum,Finsupp.finsetSum_apply]
    by_cases h : residueChar w = p
    · have he : p = ⟨residueChar w, residueChar_prime w⟩ := Subtype.ext h.symm
      simp only [← he, ite_true]
      rw [Finset.sum_eq_single (⟨w,h⟩ : {w : FinitePlace K // residueChar w = p})]
      · simp [h]
      · intro b _ hbw
        exact Finsupp.single_eq_of_ne (fun hh => hbw (Subtype.ext hh.symm))
      · simp
    · have he : p ≠ ⟨residueChar w, residueChar_prime w⟩ := fun he => h (congrArg Subtype.val he).symm
      simp only [RationalPlace.finite.injEq, if_neg he]
      exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun hh => h (hh ▸ b.2))

private theorem rationalPlaceDivisor_infinite (K : Type*) [Field K] [NumberField K]
    (v : RationalPlace) (w : InfinitePlace K) :
    (rationalPlaceDivisor K v).2 w = if v = .infinite then 1 else 0 := by
  cases v <;> simp [rationalPlaceDivisor, Prod.snd_sum]

/-- Each rational place has degree one after normalization by the number-field degree. -/
theorem degArith_rationalPlaceDivisor (K : Type*) [Field K] [NumberField K] (v : RationalPlace) :
    degArith K (rationalPlaceDivisor K v) = Module.finrank ℚ K := by
  classical
  cases v with
  | infinite =>
    simpa [rationalPlaceDivisor,degArith_apply, ← Nat.cast_sum] using
      congrArg ((↑) : ℕ → ℝ) (InfinitePlace.sum_mult_eq (K := K))
  | finite p =>
    letI := LocalTheory.fiber_finite K p
    letI := Fintype.ofFinite {w : FinitePlace K // residueChar w = p}
    rw [rationalPlaceDivisor, map_sum]
    calc
      _ = ∑ w : {w : FinitePlace K // residueChar w = p}, ((localDeg K w.1 : ℕ) : ℝ) := by
        apply Finset.sum_congr rfl
        intro w _
        have hlog := Real.log_pos (by exact_mod_cast p.2.one_lt : (1 : ℝ) < p)
        rw [degArith_apply, Finsupp.sum_single_index (by simp)]
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, primeNorm,
          absNorm_eq_pow_residueChar, w.2, Nat.cast_pow, Real.log_pow, localDeg, Nat.cast_mul]
        field_simp
      _ = _ := by exact_mod_cast LocalTheory.sum_localDeg K p p.2

variable (D : InitialThetaData.{0})

/-- The actual packet log-volumes at rational places for one capsule. Admissibility
of the restricted product gives finite support. -/
def capsulePacketVolumes (U : Region D) (i : Fin (nC D)) : RationalPlace →₀ ℝ :=
  Finsupp.ofSupportFinite _ ((LocalTheory.vol D.placeSect (nC D)).finite_support_packetVol (U i))

@[simp] theorem capsulePacketVolumes_apply (U : Region D) (i : Fin (nC D)) (v : RationalPlace) :
    capsulePacketVolumes D U i v =
      (LocalTheory.vol D.placeSect (nC D)).packetVol i v ((U i).region v) := rfl

/-- Attach a real arithmetic divisor to the rational packet volumes, with each
finite and infinite coefficient pulled back to the torsion field and then averaged
over the procession. -/
def packetDivisor (U : Region D) : ArithDiv D.Kt :=
  ((nC D : ℝ)⁻¹) • ∑ i : Fin (nC D),
    (capsulePacketVolumes D U i).sum fun v a => (-a) • rationalPlaceDivisor D.Kt v

/-- Unweighted capsule average of packet log-volumes over a single rational place. -/
def packetMean (U : Region D) (v : RationalPlace) : ℝ :=
  (∑ i, capsulePacketVolumes D U i v) / (nC D : ℝ)

private theorem sum_packet_coefficient (g : RationalPlace →₀ ℝ) (v : RationalPlace) (a : ℝ) :
    (∑ t ∈ g.support, (-g t) * (if t = v then a else 0)) = -g v * a := by
  classical
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [Finsupp.notMem_support_iff.mp h]

/-- The coefficient at a finite place of the torsion field is the negative
rational packet mean divided by log p and multiplied by the ramification index. -/
theorem packetDivisor_finite (U : Region D) (w : FinitePlace D.Kt) :
    (packetDivisor D U).1 w = -packetMean D U (.finite ⟨residueChar w, residueChar_prime w⟩) *
      ((ramIdx D.Kt w : ℝ) / Real.log (residueChar w)) := by
  simp only [packetDivisor,Finsupp.sum,Prod.smul_fst,Prod.fst_sum,Finsupp.smul_apply,
    Finsupp.finsetSum_apply, smul_eq_mul, rationalPlaceDivisor_finite, sum_packet_coefficient]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib,packetMean]
  ring

/-- Each archimedean coefficient is the negative rational archimedean packet mean. -/
theorem packetDivisor_infinite (U : Region D) (w : InfinitePlace D.Kt) :
    (packetDivisor D U).2 w = -packetMean D U .infinite := by
  simp only [packetDivisor,Finsupp.sum,Prod.smul_snd,Prod.snd_sum,Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, rationalPlaceDivisor_infinite, sum_packet_coefficient, mul_one]
  rw [Finset.sum_neg_distrib,packetMean]
  ring

/-- The corresponding object of the global realified Frobenioid. -/
def packetDivisorObj (U : Region D) : GlobalRealified D.Kt := ⟨pt, packetDivisor D U⟩

private theorem sum_capsulePacketVolumes (U : Region D) (i : Fin (nC D)) :
    ∑ v ∈ (capsulePacketVolumes D U i).support, capsulePacketVolumes D U i v =
      (LocalTheory.vol D.placeSect (nC D)).globalVol (U i) := by
  symm
  exact finsum_eq_finsetSum_of_support_subset (capsulePacketVolumes D U i) (by simp)

/-- The normalized arithmetic degree is the negative of the actual packet log-volume. -/
theorem degreeNorm_packetDivisorObj (U : Region D) :
    (packetDivisorObj D U).degreeNorm = -logVol D U := by
  classical
  have hc (i : Fin (nC D)) : degArith D.Kt
      ((capsulePacketVolumes D U i).sum fun v a => (-a) • rationalPlaceDivisor D.Kt v) =
      -((LocalTheory.vol D.placeSect (nC D)).globalVol (U i)) * Module.finrank ℚ D.Kt := by
    rw [Finsupp.sum, map_sum, ← sum_capsulePacketVolumes, ← Finset.sum_neg_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul, degArith_rationalPlaceDivisor, smul_eq_mul]
  rw [packetDivisorObj, GlobalRealified.degreeNorm_mk, packetDivisor, map_smul, map_sum,
    smul_eq_mul]
  simp_rw [hc]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  change _ = -((∑ i, (LocalTheory.vol D.placeSect (nC D)).globalVol (U i)) / (nC D : ℝ))
  field_simp [LocalTheory.finrank_pos D.Kt |>.ne', Iut.Wall.nC_pos D |>.ne']
  rfl

/-- The actual q-pilot packet family defines the same isomorphism class as the
q-pilot bundle in the global realified Frobenioid. -/
theorem packetDivisorObj_qRegion_iso :
    Nonempty (packetDivisorObj D (qRegion D) ≅ qPilotObj D) := by
  apply (GlobalRealified.nonempty_iso_iff_degree_eq _ _).mpr
  apply (div_left_inj' (LocalTheory.finrank_pos D.Kt).ne').mp
  change (packetDivisorObj D _).degreeNorm = (qPilotObj D).degreeNorm
  rw [degreeNorm_packetDivisorObj, logVol_qRegion_eq_neg_degreeNorm, neg_neg]

/-- For every choice of the designated labels, the hull of that actual image has
normalized degree equal to the negative right-hand side of the numerical comparison. -/
theorem degreeNorm_packetDivisorObj_hull_thetaImage
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) :
    (packetDivisorObj D (hullOf D (thetaImage D l))).degreeNorm =
      -(concreteVariantData D).rhsData.rhs := by
  rw [degreeNorm_packetDivisorObj, rhs_eq_logVol_image D l]

end

end MochizukiABC
