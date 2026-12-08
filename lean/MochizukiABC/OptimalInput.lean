import MochizukiABC.HullApproximant
import Iut.LogLink.Thm311

/-!
# A common optimal input for the unit-induced Kummer transports

The largest allowed input has volume equal to the log-shell hull volume. When its
transport overshoots the q-pilot, an archimedean contraction removes the excess
exactly. Otherwise the largest input already attains the smallest possible error.
The input depends only on the initial datum.
-/

namespace MochizukiABC

open Iut Iut.Wall Iut.LogLink

variable (D : InitialThetaData.{0})

/-- Contract the archimedean component of the log-shell hull by the factor that
brings its transported volume closest to the q-pilot volume. -/
noncomputable def optimalPilotInput : Ind3 D :=
  let cost := (sFactor (nC D) - 1) * D.qPilot.absLogQ
  let u := min 0 (cost - logVol D (hullOf D (vcI D)))
  ⟨archScale D (Real.exp u) (hullOf D (vcI D)),
    isAdelic_archScale D (Real.exp_pos _) (isAdelic_hullOf_vcI D),
    archScale_hullOf_le D (isAdelic_vcI D) (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (min_le_left _ _))⟩

/-- The common input is itself fixed by the holomorphic hull at each place. -/
theorem optimalPilotInput_hull_fixed (i : Fin (nC D)) (v : RationalPlace) :
    (hullOf D (optimalPilotInput D).1 i).region v =
      ((optimalPilotInput D).1 i).region v :=
  archScale_hull_fixed D (isAdelic_vcI D) (Real.exp_pos _) i v

/-- Every finite packet is the corresponding packet of the maximal log-shell hull. -/
theorem optimalPilotInput_finite (i : Fin (nC D)) (p : Nat.Primes) :
    ((optimalPilotInput D).1 i).region (.finite p) =
      (hullOf D (vcI D) i).region (.finite p) := rfl

/-- The common input has the Gaussian target volume clipped at the hull volume. -/
theorem logVol_optimalPilotInput :
    logVol D (optimalPilotInput D).1 =
      min ((sFactor (nC D) - 1) * D.qPilot.absLogQ) (logVol D (hullOf D (vcI D))) := by
  unfold optimalPilotInput
  rw [logVol_archScale D (Real.exp_pos _) (isAdelic_hullOf_vcI D), Real.log_exp]
  grind

variable {L : LogThetaLattice D} (K : LatticeKummer L) (a b : ℤ × ℤ)
  {B : K.model.alg.BPSA} (choice : K.model.alg.Choice B a)

/-- The signed discrepancy depends on the input only through its log-volume. -/
theorem pilot_sub_transport_logVol (S : Ind3 D) :
    D.qPilot.lhs - logVol D (K.model.transport a b (K.model.alg.out choice S)) =
      (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D S.1 := by
  rw [logVol_transport_out]
  change -D.qPilot.absLogQ - _ = _
  ring

/-- Every transport on the common input attains the positive part of the Gaussian
target volume minus the hull volume as its absolute discrepancy. -/
theorem optimalPilotInput_error :
    |D.qPilot.lhs - logVol D (K.model.transport a b (K.model.alg.out choice (optimalPilotInput D)))| =
      max 0 ((sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D))) := by
  rw [pilot_sub_transport_logVol, logVol_optimalPilotInput, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  grind

/-- No allowed input can attain a smaller discrepancy at any transport. -/
theorem optimalPilotInput_minimizes (S : Ind3 D) :
    max 0 ((sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D))) ≤
      |D.qPilot.lhs - logVol D (K.model.transport a b (K.model.alg.out choice S))| := by
  rw [pilot_sub_transport_logVol]
  exact max_le (abs_nonneg _) ((sub_le_sub_left (logVol_le_vcI D S) _).trans (le_abs_self _))

/-- An input is optimal precisely when it has the same log-volume as the explicit
input. Thus a minimizer for one transport is a minimizer for every transport. -/
theorem optimalPilotInput_error_eq_iff (S : Ind3 D) :
    |D.qPilot.lhs - logVol D (K.model.transport a b (K.model.alg.out choice S))| =
      max 0 ((sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D))) ↔
      logVol D S.1 = logVol D (optimalPilotInput D).1 := by
  rw [pilot_sub_transport_logVol, logVol_optimalPilotInput]
  have hS := logVol_le_vcI D S
  rw [abs_eq_max_neg]
  grind

end MochizukiABC
