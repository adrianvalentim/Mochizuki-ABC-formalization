import ExpEst.L3Main
import ExpEstGPT.ExpEstL3
import Mathlib.RingTheory.Radical.NatInt

namespace MochizukiABC

/-- Identify the radical in the explicit estimates on signed triples with the main radical. -/
theorem explicitRad_eq (n : ℤ) : ExpEst.rad n = UniqueFactorizationMonoid.radical n.natAbs :=
  Nat.radical_eq_prod_primeFactors.symm

/-- The rational height and integral product bounds from the published numerical inputs. -/
theorem explicitEstimates (hPNT : ExpEst.PNT_lower) (hCurve : ExpEst.Sec5Inputs)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ExpEst.Thm53ii_Q_eps ε ∧ ExpEst.Thm54_eps ε := by
  have h := ExpEst.thm53i_of_inputs hPNT hCurve hε hε₁
  exact ⟨ExpEst.thm53_i_imp_ii hε h, ExpEst.thm53i_imp_thm54 hε h⟩

/-- The two independent implementations of Theorem 5.4 over ℚ give the same
product bound, including the exponential constant and the radical exponent. -/
theorem explicit54_iff (ε : ℝ) :
    ExpEst.Thm54_eps ε ↔ ∀ T : ExpEstL2.Primitive, ExpEstL2.Theorem54 T ε := by
  constructor
  · intro h T
    simpa [ExpEstL2.Theorem54, ExpEstL2.Primitive.product, ExpEstL2.rad, ExpEst.rad, neg_div]
      using h T.a T.b T.c T.ha T.hb T.hc T.sum T.cop
  · intro h a b c ha hb hc hs hab
    let T : ExpEstL2.Primitive := ⟨a, b, c, ha, hb, hc, hs, hab⟩
    simpa [T, ExpEstL2.Theorem54, ExpEstL2.Primitive.product, ExpEstL2.rad, ExpEst.rad, neg_div]
      using h T

end MochizukiABC
