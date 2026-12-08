import MochizukiABC.DivisorEffectivity
import Iut.Concrete.LocalConstruct.Theory

namespace MochizukiABC

open Iut Iut.Frobenioid Iut.Arakelov NumberField

noncomputable section

/-- The rational unit with the given orders, a finite product of powers of primes. -/
def rationalUnitOfOrders (z : Nat.Primes →₀ ℤ) : ℚˣ :=
  (z.sum fun p m => m • Additive.ofMul (Units.mk0 (p : ℚ) (by exact_mod_cast p.2.ne_zero))).toMul

/-- View a rational unit as a principal arithmetic divisor of the number field. -/
def rationalPrincipal (K : Type*) [Field K] [NumberField K] : Additive ℚˣ →+ ArithDiv K :=
  (classicalPrincipal K).comp (Units.map (algebraMap ℚ K).toMonoidHom).toAdditive

variable {K : Type*} [Field K] [NumberField K]

private theorem rationalPrincipal_prime (p : Nat.Primes) (w : FinitePlace K) :
    (rationalPrincipal K (Additive.ofMul (Units.mk0 (p : ℚ) (by exact_mod_cast p.2.ne_zero)))).1 w =
      if residueChar w = p then (ramIdx K w : ℝ) else 0 := by
  let a := Units.mk0 (p : K) (show (p : K) ≠ 0 by exact_mod_cast p.2.ne_zero)
  have heq : Units.map (algebraMap ℚ K).toMonoidHom
      (Units.mk0 (p : ℚ) (by exact_mod_cast p.2.ne_zero)) = a := by
    apply Units.ext
    change algebraMap ℚ K ((p : ℕ) : ℚ) = ((p : ℕ) : K)
    exact map_natCast _ _
  change (classicalPrincipal K (Additive.ofMul (Units.map (algebraMap ℚ K).toMonoidHom
    (Units.mk0 (p : ℚ) (by exact_mod_cast p.2.ne_zero))))).1 w = _
  rw [heq]
  change ((ArithLineBundle.principal (a : K) a.ne_zero).ord w : ℝ) = _
  split_ifs with hw
  · change ((-WithZero.log (Valued.v (algebraMap K (completionAt K w) ((p : ℕ) : K))) : ℤ) : ℝ) = _
    rw [← hw, LocalConstruct.valued_residueChar, WithZero.log_exp, neg_neg, Int.cast_natCast]
  · rw [ArithLineBundle.ord_eq_zero_of_norm, Int.cast_zero]
    have hn := (FinitePlace.norm_eq_one_iff_notMem K w.maximalIdeal ((p : ℕ) : 𝓞 K)).mpr
      ((natCast_mem_maximalIdeal_iff w p.2).not.mpr hw)
    change ‖FinitePlace.embedding w.maximalIdeal ((p : ℕ) : K)‖ = 1
    simpa only [map_natCast] using hn

/-- At a finite place above p the principal order of the rational unit is the
prescribed integer at p times the ramification index. -/
theorem rationalPrincipal_unitOfOrders_finite (z : Nat.Primes →₀ ℤ) (w : FinitePlace K) :
    (rationalPrincipal K (Additive.ofMul (rationalUnitOfOrders z))).1 w =
      (ramIdx K w : ℝ) * (z ⟨residueChar w, residueChar_prime w⟩ : ℤ) := by
  classical
  let q : Nat.Primes := ⟨residueChar w, residueChar_prime w⟩
  change (rationalPrincipal K (∑ p ∈ z.support, (z p) • Additive.ofMul
    (Units.mk0 (p : ℚ) (by exact_mod_cast p.2.ne_zero)))).1 w = _
  simp only [map_sum, map_zsmul, Prod.fst_sum, Finsupp.finsetSum_apply, Prod.smul_fst,
    Finsupp.smul_apply, zsmul_eq_mul, rationalPrincipal_prime, mul_ite, mul_zero]
  have hrat (p : Nat.Primes) : residueChar w = p ↔ q = p := ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  simp_rw [hrat, Finset.sum_ite_eq]
  split_ifs with h
  · ring
  · simp [show z q = 0 from Finsupp.notMem_support_iff.mp h, ← show q =
        ⟨residueChar w, residueChar_prime w⟩ from rfl]

/-- A common positive denominator and the integral finite orders that cancel
the rational profile on that power. -/
theorem exists_cancelling_orders (r : Nat.Primes →₀ ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : Nat.Primes →₀ ℤ, ∀ p, (z p : ℚ) = -(n : ℚ) * r p := by
  classical
  let n := ∏ p ∈ r.support, (r p).den
  have hpos : 0 < n := Finset.prod_pos fun p _ => (r p).den_pos
  let z : Nat.Primes →₀ ℤ := r.mapRange (fun a => -a.num * ((n / a.den : ℕ) : ℤ)) (by simp)
  refine ⟨n,hpos,z,fun p => ?_⟩
  have hd : (r p).den ∣ n := by
    by_cases hp : p ∈ r.support
    · exact Finset.dvd_prod_of_mem (fun p => (r p).den) hp
    · simp [Finsupp.notMem_support_iff.mp hp]
  change ((-(r p).num * ((n / (r p).den : ℕ) : ℤ) : ℤ) : ℚ) = _
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
  rw [Nat.cast_div hd (by exact_mod_cast (r p).den_ne_zero), ← Rat.mul_den_eq_num]
  field_simp

/-- A divisor whose finite coefficients are pulled back from a rational profile
and whose archimedean coordinates are constant admits an exact rational section
after clearing denominators. All finite coefficients vanish, and every infinite
coefficient of the corrected divisor equals its normalized arithmetic degree. -/
theorem rational_section_of_finite_coefficients (A : ArithDiv K) (r : Nat.Primes →₀ ℚ)
    (hfin : ∀ w : FinitePlace K, A.1 w =
      (ramIdx K w : ℝ) * (r ⟨residueChar w, residueChar_prime w⟩ : ℝ))
    (harch : ∀ v u : InfinitePlace K, A.2 v = A.2 u) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : ℚˣ,
      let Z := n • A + classicalPrincipal K
        (Additive.ofMul (Units.map (algebraMap ℚ K).toMonoidHom q))
      Z.1 = 0 ∧ ∀ v, Z.2 v = n * degArith K A / Module.finrank ℚ K := by
  obtain ⟨n,hn,z,hz⟩ := exists_cancelling_orders r
  let q := rationalUnitOfOrders z
  let P := rationalPrincipal K (Additive.ofMul q)
  let Z := n • A + P
  refine ⟨n,hn,q,?_⟩
  change Z.1 = 0 ∧ ∀ v, Z.2 v = _
  have hzero : Z.1 = 0 := by
    ext w
    simp only [Z,Prod.fst_add,Prod.smul_fst,Finsupp.add_apply,Finsupp.smul_apply,
      nsmul_eq_mul,Finsupp.coe_zero,Pi.zero_apply]
    rw [hfin, show P.1 w = _ from rationalPrincipal_unitOfOrders_finite z w]
    have h := congrArg ((↑) : ℚ → ℝ) (hz ⟨residueChar w,residueChar_prime w⟩)
    push_cast at h
    rw [h]
    ring
  refine ⟨hzero,fun v => ?_⟩
  have hsame (u : InfinitePlace K) : Z.2 u = Z.2 v := by
    simp only [Z,Prod.snd_add,Prod.smul_snd,Pi.add_apply,nsmul_eq_mul]
    change (n:ℝ) * A.2 u - Real.log (u (algebraMap ℚ K (q : ℚ))) =
      (n:ℝ) * A.2 v - Real.log (v (algebraMap ℚ K (q : ℚ)))
    rw [harch u v]
    change _ - Real.log (u ((q : ℚ) : K)) = _ - Real.log (v ((q : ℚ) : K))
    rw [u.map_ratCast,v.map_ratCast]
  have hdeg : degArith K Z = (n : ℝ) * degArith K A := by
    rw [show Z = n • A + P from rfl, map_add,map_nsmul,nsmul_eq_mul]
    suffices degArith K P = 0 by rw [this,add_zero]
    exact degArith_ratFun (by
      change castDiv K (divZ K (Additive.ofMul (Units.map (algebraMap ℚ K).toMonoidHom q))) ∈ ratFun K
      rw [castDiv_divZ]
      exact divOf_mem _)
  rw [degArith_apply,hzero,Finsupp.sum_zero_index,zero_add] at hdeg
  simp_rw [hsame] at hdeg
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at hdeg
  exact (eq_div_iff (LocalTheory.finrank_pos K).ne').mpr ((mul_comm _ _).trans hdeg)

/-- For the same rational section, effectivity is equivalent to nonnegative
arithmetic degree. At degree zero the corrected divisor vanishes identically. -/
theorem rational_section_effective_iff (A : ArithDiv K) (r : Nat.Primes →₀ ℚ)
    (hfin : ∀ w : FinitePlace K, A.1 w =
      (ramIdx K w : ℝ) * (r ⟨residueChar w, residueChar_prime w⟩ : ℝ))
    (harch : ∀ v u : InfinitePlace K, A.2 v = A.2 u) :
    ∃ n : ℕ, 0 < n ∧ ∃ q : ℚˣ,
      let Z := n • A + rationalPrincipal K (Additive.ofMul q)
      Z.1 = 0 ∧ (Z ∈ effCone K ↔ 0 ≤ degArith K A) ∧ (Z = 0 ↔ degArith K A = 0) := by
  obtain ⟨n,hn,q,hfinZ,hinf⟩ := rational_section_of_finite_coefficients A r hfin harch
  let Z := n • A + rationalPrincipal K (Additive.ofMul q)
  change Z.1 = 0 at hfinZ
  change ∀ v, Z.2 v = _ at hinf
  refine ⟨n,hn,q,hfinZ,?_,?_⟩
  · constructor
    · intro heff
      let v := Classical.choice (inferInstance : Nonempty (InfinitePlace K))
      have h := (mem_effCone.mp heff).2 v
      change 0 ≤ Z.2 v at h
      rw [hinf v] at h
      exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hn : (0 : ℝ) < n)).mp
        (by simpa only [zero_mul] using (le_div_iff₀ (LocalTheory.finrank_pos K)).mp h)
    · intro h
      change Z ∈ effCone K
      exact ⟨fun w => by rw [hfinZ]; rfl, fun v => by rw [hinf v]; positivity⟩
  · constructor
    · intro h
      let v := Classical.choice (inferInstance : Nonempty (InfinitePlace K))
      have hv := hinf v
      change Z = 0 at h
      rw [h] at hv
      change 0 = _ at hv
      exact (mul_eq_zero.mp (div_eq_zero_iff.mp hv.symm |>.resolve_right
        (LocalTheory.finrank_pos K).ne')).resolve_left (by exact_mod_cast hn.ne')
    · intro h
      change Z = 0
      exact Prod.ext hfinZ (funext fun v => by simp [hinf v,h])

end

end MochizukiABC
