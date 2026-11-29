import JoshiGaussian
import Iut.Wall.Pilots

namespace MochizukiABC

/-- The Gaussian square average in the Joshi comparison and the IUT wall uses the
same normalization, including the empty sum at zero. -/
theorem processionFactor_eq (n : ℕ) : JoshiGaussian.processionFactor n = Iut.Wall.sFactor n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [JoshiGaussian.processionFactor, Iut.Wall.sFactor]
  · rw [JoshiGaussian.processionFactor_eq n hn, Iut.Wall.sFactor_eq hn]
    ring

/-- Substituting the rescaled bare q-volume for the theta hull fails for these inputs. -/
theorem bareGaussianComparison_fails {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ¬ (-|Real.log q| ≤ -(Iut.Wall.sFactor n) * |Real.log q|) := by
  rw [← processionFactor_eq]
  exact JoshiGaussian.lana_contradiction hn hq₀ hq₁

end MochizukiABC
