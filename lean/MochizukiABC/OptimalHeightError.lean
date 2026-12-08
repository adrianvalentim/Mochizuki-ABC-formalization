import MochizukiABC.HeightShortfall
import MochizukiABC.OptimalInput

namespace MochizukiABC

open Iut Iut.Tripod Iut.Wall Iut.LogLink

/-- The best attainable transport error, measured in canonical height units,
equals the positive part of the height excess over the different and conductor
up to a uniform sublinear error. The threshold applies to every selected prime,
lattice, pair of vertices and transport choice. -/
theorem optimalPilotInput_error_sublinear_canonical (K : CompactlyBounded) (d : ℕ)
    {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      ∀ (L : LogThetaLattice D) (T : LatticeKummer L) (a b : ℤ × ℤ)
        (B : T.model.alg.BPSA) (choice : T.model.alg.Choice B a),
        let output := T.model.transport a b (T.model.alg.out choice (optimalPilotInput D))
        |4 * |D.qPilot.lhs - logVol D output| / ((ℓ : ℝ) + 5) -
          max 0 (htCan x - (logDiff x + logCond x))| ≤ t * tripodProviders.h x := by
  obtain ⟨H, hH⟩ := identifiedShortfall_sublinear_canonical K d ht
  refine ⟨H, fun x hx hhigh ℓ s h7 hsl hP2 hP5 hcore L T a b B choice => ?_⟩
  let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  let c := htCan x - (logDiff x + logCond x)
  have hv : |4 * identifiedShortfall D / ((ℓ : ℝ) + 5) - c| ≤ t * tripodProviders.h x :=
    hH x hx hhigh ℓ s h7 hsl hP2 hP5 hcore
  dsimp only
  rw [optimalPilotInput_error]
  change |4 * max 0 (identifiedShortfall D) / ((ℓ : ℝ) + 5) - max 0 c| ≤ _
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4),
    ← max_div_div_right (by positivity : (0 : ℝ) ≤ ℓ + 5), mul_zero, zero_div]
  rw [max_comm 0 _, max_comm 0 c]
  exact (abs_max_sub_max_le_abs _ _ _).trans hv

end MochizukiABC
