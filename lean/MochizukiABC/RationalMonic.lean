import MochizukiABC.MonicEvaluation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MochizukiABC

open Polynomial

/-- If the numerator raised to m is one modulo the denominator, a monic
integer polynomial of degree m realizes the reciprocal denominator power.
The Bézout polynomial sX+t takes the value 1/b at a/b. -/
theorem exists_monic_eval_reciprocal_of_dvd (a : ℤ) {b : ℕ} (hb : 0 < b)
    (hab : IsCoprime a (b : ℤ)) {m : ℕ} (hm : 0 < m) (hd : (b : ℤ) ∣ a^m - 1) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = m ∧
      P.eval₂ (Int.castRingHom ℚ) ((a : ℚ) / b) = 1 / (b : ℚ)^m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨s, t, hst⟩ := hab
  obtain ⟨k, hk⟩ := hd
  let L : ℤ[X] := C s * X + C t
  let A : ℤ[X] := C k * L^n
  have hLdeg : L.natDegree ≤ 1 := (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  have hAdeg : A.natDegree ≤ n := (natDegree_C_mul_le _ _).trans
    (by simpa using natDegree_pow_le_of_le n hLdeg)
  have hlt : A.natDegree < ((X : ℤ[X])^(n+1)).natDegree := by simpa using Nat.lt_succ_of_le hAdeg
  refine ⟨X^(n+1) - A, (monic_X_pow _).sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow _), ?_⟩
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hst' : (s : ℚ)*a + t*b = 1 := by exact_mod_cast hst
  have hk' : (a : ℚ)^(n+1) - 1 = b*k := by exact_mod_cast hk
  have hLeval : L.eval₂ (Int.castRingHom ℚ) ((a : ℚ) / b) = 1 / b := by
    simp only [L, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, Int.coe_castRingHom]
    field_simp
    linarith only [hst']
  simp only [A, eval₂_sub, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, Int.coe_castRingHom, hLeval,
    div_pow, one_pow]
  rw [pow_succ (b : ℚ)]
  field_simp
  linarith only [hk']

/-- Euler's totient is an explicit admissible degree for every reduced rational,
including integers and zero. -/
theorem exists_monic_eval_reciprocal_den (q : ℚ) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = q.den.totient ∧ 0 < P.natDegree ∧
      P.eval₂ (Int.castRingHom ℚ) q = 1 / (q.den : ℚ)^P.natDegree := by
  let a := q.num
  let b := q.den
  have hb : 0 < b := q.den_pos
  have hab : IsCoprime a (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr q.reduced
  obtain ⟨s, t, hst⟩ := hab
  have hz := congrArg (Int.castRingHom (ZMod b)) hst
  have hu : IsUnit (a : ZMod b) := IsUnit.of_mul_eq_one (s : ZMod b) (by simpa [mul_comm] using hz)
  obtain ⟨u, hu⟩ := hu
  have ht := congrArg Units.val (ZMod.pow_totient u)
  have hd : (b : ℤ) ∣ a^b.totient - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub, Int.cast_pow, Int.cast_one, ← hu, sub_eq_zero]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using ht
  have hm := Nat.totient_pos.mpr hb
  obtain ⟨P,hP,hdeg,heval⟩ := exists_monic_eval_reciprocal_of_dvd a hb ⟨s,t,hst⟩ hm hd
  refine ⟨P,hP,hdeg,hdeg ▸ hm, ?_⟩
  rw [hdeg]
  simpa only [a, b, Rat.num_div_den] using heval

end MochizukiABC
