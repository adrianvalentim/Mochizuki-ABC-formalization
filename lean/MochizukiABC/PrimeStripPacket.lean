import MochizukiABC.PrimeStripPilot
import MochizukiABC.RationalPilotDivisor

/-!
# The marked q-pilot divisor and rational packet averaging

The local prime-strip corrections recover the divisor of the arithmetic input
on the torsion field. Averaging a packet at each rational prime preserves this
entire divisor precisely when the ordinary Tate orders are constant above that prime.
-/

noncomputable section
namespace MochizukiABC
open Iut Iut.Frobenioid Iut.Frobenioid.GlobalRealified Iut.Multiradial.PrimeStrip
open NumberField
variable {D : InitialThetaData.{0}}

/-- The field-of-moduli divisor obtained by normalizing each marked bad-place
coefficient in its own local degree units. Its archimedean component is zero. -/
def calibratedStripDivisor (P : FRlfBlackData D) : ArithDiv D.Fmod :=
  (Finsupp.ofSupportFinite (fun v => stripPilotWeight P v / Real.log (Arakelov.primeNorm v))
    ((vbad_finite D.bad_finite).subset (by
      intro v hv
      by_contra h
      exact hv (by simp [stripPilotWeight, h]))), 0)

/-- Its coefficient at v is the ramification index times the normalized Tate-root order. -/
theorem calibratedStripDivisor_finite (P : FRlfBlackStrip D) (v : Vnon D) :
    (calibratedStripDivisor P.X).1 v = ramIdx D.Fmod v *
      ordp D.Kt (D.V.sectFin v) (D.qroot (D.V.sectFin v)) := by
  change stripPilotWeight P.X v / Real.log (Arakelov.primeNorm v) = _
  rw [stripPilotWeight_eq]
  have hp := Real.log_pos (Arakelov.one_lt_primeNorm v)
  apply (div_eq_iff hp.ne').mpr
  have hlog : Real.log (Arakelov.primeNorm v) = inertDeg D.Fmod v * Real.log (residueChar v) := by
    rw [Arakelov.primeNorm, absNorm_eq_pow_residueChar, Nat.cast_pow, Real.log_pow]
  rw [hlog, Iut.localDeg, Nat.cast_mul]
  ring

/-- The arithmetic pullback of the corrected divisor has the exact coefficients
of the q-pilot object at *every* place of the torsion field. -/
theorem calibratedStripDivisor_pullback (P : FRlfBlackStrip D) :
    (∀ w : FinitePlace D.Kt, (qPilotObj D).α.1 w =
      relRamIdx w (placeUnder (k := D.Fmod) w) *
        (calibratedStripDivisor P.X).1 (placeUnder (k := D.Fmod) w)) ∧
    (∀ w : InfinitePlace D.Kt, (qPilotObj D).α.2 w = 0) := by
  constructor
  · intro w
    rw [qPilotObj_finite_eq_ordp, calibratedStripDivisor_finite, D.ordp_qroot_sect,
      Arakelov.ordp_qroot_placeUnder, ramIdx_eq_mul (liesOver_placeUnder (k := D.Fmod) w),
      Nat.cast_mul]
    ring
  · intro w
    change -Real.log 1 = 0
    simp

open Iut.Wall Iut.LocalTheory

/-- An exact equality of packet and input divisors forces constant ordinary Tate
order on each fiber over a rational prime, for any choice of region. -/
theorem qDeg_constant_of_packetDivisor (U : Region D) (he : packetDivisor D U = (qPilotObj D).α)
    (v t : FinitePlace D.Fmod) (hst : residueChar v = residueChar t) : D.qDeg v = D.qDeg t := by
  have hloc (b : FinitePlace D.Fmod) : D.qDeg b / (2 * D.ℓ) =
      -packetMean D U (.finite ⟨residueChar b, residueChar_prime b⟩) / Real.log (residueChar b) := by
    let w := D.V.sectFin b
    have h := congrArg (fun X : ArithDiv D.Kt => X.1 w) he
    change (packetDivisor D U).1 w = (qPilotObj D).α.1 w at h
    have hc : residueChar w = residueChar b := residueChar_eq_of_liesOver (D.V.sectFin_liesOver b)
    have hc' : (⟨residueChar w, residueChar_prime w⟩ : Nat.Primes) =
        ⟨residueChar b, residueChar_prime b⟩ := Subtype.ext hc
    rw [packetDivisor_finite, qPilotObj_finite_eq_ordp, D.ordp_qroot_sect, hc', hc] at h
    apply mul_left_cancel₀ (show (ramIdx D.Kt w : ℝ) ≠ 0 by exact_mod_cast (ramIdx_pos' w).ne')
    exact h.symm.trans (by ring)
  apply (div_left_inj' (show (2 : ℝ) * D.ℓ ≠ 0 by have := D.ℓ_pos; positivity)).mp
  rw [hloc v, hloc t]
  simp only [hst]

/-- The input region really does realize the exact divisor whenever the ordinary
Tate order is constant on each prime fiber. -/
theorem qRegion_divisor_of_constant_qDeg
    (hc : ∀ v t : FinitePlace D.Fmod, residueChar v = residueChar t → D.qDeg v = D.qDeg t) :
    packetDivisor D (qRegion D) = (qPilotObj D).α := by
  apply Prod.ext
  · apply Finsupp.ext
    intro w
    let v := placeUnder (k := D.Fmod) w
    let p : Nat.Primes := ⟨residueChar w, residueChar_prime w⟩
    have hp : (concreteVariantData D).logQAt p = D.qDeg v * Real.log p := by
      rw [D.logQAt_eq_sum_qDeg]
      simp_rw [fun u : Fiber D.Fmod (.finite p) => hc (fiberPlace D.Fmod u) v
        ((residueChar_fiberPlace D.Fmod u).trans (residueChar_eq_of_liesOver
          (liesOver_placeUnder (k := D.Fmod) w)))]
      rw [← Finset.sum_mul, ← Finset.sum_mul, weight_sum_one, one_mul]
    have hm : packetMean D (qRegion D) (.finite p) =
        -((concreteVariantData D).logQAt p / (2 * D.ℓ)) := by
      unfold packetMean
      simp only [capsulePacketVolumes_apply, qRegion, packetVol_pow_integral_finite, Nat.cast_one,
        neg_one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [show (nC D : ℝ) ≠ 0 by exact_mod_cast (Wall.nC_pos D).ne']
    rw [packetDivisor_finite, qPilotObj_finite_eq_ordp, Arakelov.ordp_qroot_placeUnder]
    change -packetMean D (qRegion D) (.finite p) * ((ramIdx D.Kt w : ℝ) / Real.log p) = _
    rw [hm, hp, neg_neg]
    have hlog : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
    dsimp only [v]
    field_simp
  · funext w
    rw [packetDivisor_infinite, packetMean]
    have hi (i : Fin (nC D)) : capsulePacketVolumes D (qRegion D) i .infinite = 0 :=
      (vol D.placeSect (nC D)).packetVol_integral i .infinite
    simp only [hi, Finset.sum_const_zero, zero_div, neg_zero]
    change 0 = -Real.log 1
    simp

/-- Equality before passing to the Picard class has an exact arithmetic criterion. -/
theorem exists_exact_packetDivisor_iff :
    (∃ U : Region D, packetDivisor D U = (qPilotObj D).α) ↔
      ∀ v t : FinitePlace D.Fmod, residueChar v = residueChar t → D.qDeg v = D.qDeg t :=
  ⟨fun ⟨U, h⟩ => qDeg_constant_of_packetDivisor U h,
    fun h => ⟨qRegion D, qRegion_divisor_of_constant_qDeg h⟩⟩

/-- On a mixed prime fiber, even the unrestricted family of packet regions
cannot reproduce the input divisor coefficient by coefficient. -/
theorem no_exact_packetDivisor_of_mixed_fiber {v t : FinitePlace D.Fmod}
    (hv : v ∈ D.VBad) (ht : t ∉ D.VBad) (h : residueChar v = residueChar t) :
    ¬ ∃ U : Region D, packetDivisor D U = (qPilotObj D).α := by
  intro he
  have heq := exists_exact_packetDivisor_iff.mp he v t h
  have hpos := ordTau_pos D v
  rw [stripOrdTau_eq_qroot v hv, D.ordp_qroot_sect, heq] at hpos
  simp [InitialThetaData.qDeg, ht] at hpos

end MochizukiABC
