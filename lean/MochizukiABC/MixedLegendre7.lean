import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import MochizukiABC.MarkedLegendre43

/-! Exact arithmetic for the mixed-prime example. See MIXED_PRIME_STEP_V.md
for the number field, the markings and the use of the local calculation. -/

namespace MochizukiABC.MixedLegendre7

def α : GaussianInt := ⟨2800, 9⟩
def x := α ^ 12

theorem split_prime :
    α.norm = 7840081 ∧ Nat.Prime 7840081 ∧ 2^12 * 3^3 * 5 * 2 * 7 < 7840081 ∧
    (5600 : ℕ)^12 % 7840081 = 5272838 := by
  exact ⟨by decide, by norm_num, by decide, by decide⟩

theorem parameter :
    x.re = 232059930567357020548765789139873976096481 ∧
    x.im = 8955293715205281946753541623352557137600 := by decide

theorem norm_factorization :
    (x-1).norm = 2^10 * 3^6 * 5^2 * 7^2 * 13^2 * 37 * 61 * 109 * 137 * 353 * 373 *
      733 * 809 * 3037 * 11677 * 12889 * 34141 * 78401 * 122501 * 592393 *
      2857993 * 5369713 * 97325521 := by decide

theorem factors_prime :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 13 ∧ Nat.Prime 37 ∧
    Nat.Prime 61 ∧ Nat.Prime 109 ∧ Nat.Prime 137 ∧ Nat.Prime 353 ∧ Nat.Prime 373 ∧
    Nat.Prime 733 ∧ Nat.Prime 809 ∧ Nat.Prime 3037 ∧ Nat.Prime 11677 ∧ Nat.Prime 12889 ∧
    Nat.Prime 34141 ∧ Nat.Prime 78401 ∧ Nat.Prime 122501 ∧ Nat.Prime 592393 ∧
    Nat.Prime 2857993 ∧ Nat.Prime 5369713 ∧ Nat.Prime 97325521 := by
  norm_num

theorem frobenius_test :
    (4 : ZMod 17)^2 = -1 ∧ (2800 + 9*4 : ZMod 17)^12 = 4 ∧
    (Finset.univ.filter fun z : ZMod 17 × ZMod 17 =>
      z.2^2 = z.1*(z.1-1)*(z.1-4)).card + 1 = 16 ∧
    ∀ y : ZMod 7, y^2 - 2*y + 17 ≠ 0 := by
  decide

theorem ramification :
    Nat.Coprime (48 * 480) 7 ∧ Nat.Coprime 24 7 ∧ 105 / (Nat.gcd 105 24) = 35 ∧
    35 ≤ 7840081 - 2 := by decide

end MochizukiABC.MixedLegendre7
