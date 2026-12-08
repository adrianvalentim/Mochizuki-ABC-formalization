import Iut.Tripod.Height
import Iut.Tripod.LogCond
import Iut.Tripod.StableOdd
import Iut.Tripod.Northcott
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Log

/-! A bounded-degree family of Legendre points with a fixed set of pole primes
and unbounded pole orders. The parameter is chosen by an integer logarithm so
that its archimedean size stays in a fixed interval. -/

namespace MochizukiABC.QuadraticLegendre

open Iut Iut.Tripod Polynomial NumberField

/-- The compensating exponent of 5. -/
def exponent (n : ℕ) : ℕ := Nat.log 5 (3 ^ n)

/-- The symmetric Legendre parameter λ(1−λ). -/
def parameter (n : ℕ) : ℚ := 3 ^ n / 5 ^ exponent n

/-- The rational value of the Legendre invariant. -/
def jValue (n : ℕ) : ℚ := 256 * (1 - parameter n) ^ 3 / parameter n ^ 2

theorem parameter_bounds (n : ℕ) : 1 ≤ parameter n ∧ parameter n < 5 := by
  have h₁ := Nat.pow_log_le_self 5 (show (3 : ℕ)^n ≠ 0 by positivity)
  have h₂ := Nat.lt_pow_succ_log_self (b := 5) (by decide) (3 ^ n)
  rw [pow_succ, mul_comm] at h₂
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < (5 : ℚ) ^ exponent n)).2
    rw [one_mul]
    exact_mod_cast h₁
  · apply (div_lt_iff₀ (by positivity : 0 < (5 : ℚ) ^ exponent n)).2
    exact_mod_cast h₂

theorem exponent_pos {n : ℕ} (hn : 2 ≤ n) : 0 < exponent n := by
  apply Nat.log_pos (by decide)
  exact (by decide : 5 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn)

private local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem ord_zero {p k : ℕ} (h : ¬ p ∣ k) : padicValRat p (k : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]
  rfl

theorem parameter_ord_three (n : ℕ) : padicValRat 3 (parameter n) = n := by
  rw [parameter, padicValRat.div (by positivity) (by positivity), padicValRat.pow, padicValRat.pow]
  have h₃ : padicValRat 3 3 = 1 := padicValRat.self (by decide : 1 < 3)
  have h₅ : padicValRat 3 5 = 0 := ord_zero (k := 5) (by decide)
  simp [h₃, h₅]

theorem parameter_ord_five (n : ℕ) : padicValRat 5 (parameter n) = -(exponent n : ℤ) := by
  rw [parameter, padicValRat.div (by positivity) (by positivity), padicValRat.pow, padicValRat.pow]
  have h₃ : padicValRat 5 3 = 0 := ord_zero (k := 3) (by decide)
  have h₅ : padicValRat 5 5 = 1 := padicValRat.self (by decide : 1 < 5)
  simp [h₃, h₅]

private theorem parameter_ne_one {n : ℕ} (hn : 0 < n) : parameter n ≠ 1 := by
  intro h
  have hv := parameter_ord_three n
  rw [h, padicValRat.one] at hv
  omega

private theorem ord_jValue (p n : ℕ) [Fact p.Prime] (hp : padicValRat p 256 = 0)
    (hv : padicValRat p (parameter n) ≠ 0) (hn : 0 < n) :
    padicValRat p (jValue n) =
      3 * min 0 (padicValRat p (parameter n)) - 2 * padicValRat p (parameter n) := by
  have hu := (zero_lt_one.trans_le (parameter_bounds n).1).ne'
  have hd := sub_ne_zero.mpr (parameter_ne_one hn).symm
  have hs : padicValRat p (1 - parameter n) = min 0 (padicValRat p (parameter n)) := by
    rw [sub_eq_add_neg, padicValRat.add_eq_min (by simpa [sub_eq_add_neg] using hd)
      one_ne_zero (neg_ne_zero.mpr hu) (by simpa using hv.symm), padicValRat.one, padicValRat.neg]
  rw [jValue, padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero _ hd)) (pow_ne_zero _ hu),
    padicValRat.mul (by norm_num) (pow_ne_zero _ hd), hp, padicValRat.pow, padicValRat.pow, hs]
  norm_num

theorem pole_orders {n : ℕ} (hn : 2 ≤ n) :
    padicValRat 3 (jValue n) = -2 * n ∧ padicValRat 5 (jValue n) = -(exponent n : ℤ) := by
  have hm := exponent_pos hn
  constructor
  · rw [ord_jValue 3 n (ord_zero (k := 256) (by decide)) (by rw [parameter_ord_three]; omega) (by omega),
      parameter_ord_three, min_eq_left (by positivity)]
    ring
  · rw [ord_jValue 5 n (ord_zero (k := 256) (by decide)) (by rw [parameter_ord_five]; omega) (by omega),
      parameter_ord_five, min_eq_right (by omega)]
    ring

private theorem quadratic_lift (u : ℚ) (hu : 1 ≤ u) :
    ∃ x : Pt, deg x.1 = 2 ∧ x.1 * (1 - x.1) = (u : Qbar) := by
  let f : ℚ[X] := X ^ 2 - X + C u
  have hdeg : f.natDegree = 2 := by unfold f; compute_degree!
  have hmon : f.Monic := by
    apply monic_of_natDegree_le_of_coeff_eq_one 2 hdeg.le
    simp [f, coeff_X]
  have hirr : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg])
    intro x hx
    simp [IsRoot, f] at hx
    nlinarith [sq_nonneg (2*x-1)]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero Qbar f (degree_pos_of_irreducible hirr).ne'
  have hmin := minpoly.eq_of_irreducible_of_monic hirr ha hmon
  have he : a * (1-a) = (u : Qbar) := by
    simp [f] at ha
    linear_combination -ha
  have hu₀ : (u : Qbar) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hu).ne'
  have h₀ : a ≠ 0 := fun h => hu₀ (by simpa [h] using he.symm)
  have h₁ : a ≠ 1 := fun h => hu₀ (by simpa [h] using he.symm)
  exact ⟨⟨a,h₀,h₁⟩, by simpa [deg, ← hmin] using hdeg, he⟩

theorem exists_point (n : ℕ) :
    ∃ x : Pt, deg x.1 = 2 ∧ x.1 * (1 - x.1) = (parameter n : Qbar) ∧
      legendreJ x.1 = (jValue n : Qbar) := by
  obtain ⟨x, hx, he⟩ := quadratic_lift (parameter n) (parameter_bounds n).1
  refine ⟨x, hx, he, ?_⟩
  have hnum : x.1 ^ 2 - x.1 + 1 = 1 - (parameter n : Qbar) := by linear_combination -he
  have hden : x.1 ^ 2 * (x.1 - 1) ^ 2 = (parameter n : Qbar) ^ 2 := by rw [← he]; ring
  simp [jValue, legendreJ, hnum, hden]

private theorem gen_relation {x : Pt} {u : ℚ} (hx : x.1 * (1 - x.1) = (u : Qbar)) :
    gen x.1 * (1 - gen x.1) = (u : fieldOf x.1) := by
  apply Subtype.ext
  simpa using hx

/-- Outside 3 and 5, the two functions cutting out the finite cusps are units. -/
theorem units_at {x : Pt} {n : ℕ} (hx : x.1 * (1-x.1) = (parameter n : Qbar))
    (v : FinitePlace (fieldOf x.1)) (h₃ : residueChar v ≠ 3) (h₅ : residueChar v ≠ 5) :
    v (gen x.1) = 1 ∧ v (gen x.1 - 1) = 1 := by
  have v₃ : v 3 = 1 := (Iut.FinitePlace.apply_eq_one_iff _ _).2
    ((valuation_natCast_eq_one_iff v Nat.prime_three).2 h₃)
  have v₅ : v 5 = 1 := (Iut.FinitePlace.apply_eq_one_iff _ _).2
    ((valuation_natCast_eq_one_iff v Nat.prime_five).2 h₅)
  let a := gen x.1
  have prod : v a * v (a - 1) = 1 := by
    have hv := congrArg (fun z => v z) (gen_relation hx)
    rw [map_mul, show 1-gen x.1 = -(gen x.1-1) by ring, map_neg_eq_map] at hv
    simpa [parameter, v₃, v₅] using hv
  have h₁ : v a ≤ max (v (a - 1)) 1 := by
    simpa using NumberField.FinitePlace.add_le v (a - 1) 1
  have h₂ : v (a-1) ≤ max (v a) 1 := by
    simpa [sub_eq_add_neg] using NumberField.FinitePlace.add_le v a (-1)
  have ha : v a ≤ 1 := by
    by_contra! h
    rcases max_choice (v (a-1)) 1 with he | he
    · rw [he] at h₁
      nlinarith [one_lt_mul_of_lt_of_le h (h.le.trans h₁)]
    · linarith [h₁.trans_eq he]
  have hb := h₂.trans (max_le ha le_rfl)
  have ha' : 1 ≤ v a := by
    calc 1 = v a * v (a-1) := prod.symm
      _ ≤ v a * 1 := mul_le_mul_of_nonneg_left hb (apply_nonneg _ _)
      _ = v a := mul_one _
  have he := ha.antisymm ha'
  exact ⟨he, by simpa [he] using prod⟩

/-- In each complex embedding, the two cusp distances have square equal to u. -/
private theorem complex_norms {u : ℝ} (hu : 1 ≤ u) {z : ℂ} (hz : z * (1-z) = u) :
    ‖z‖ ^ 2 = u ∧ ‖z-1‖ ^ 2 = u := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [Complex.mul_re, Complex.mul_im] at hr hi
  have him : z.im ≠ 0 := by
    intro h
    rw [h] at hr
    nlinarith [sq_nonneg (2*z.re - 1)]
  have hzre : z.re = 1/2 := by
    have hp : z.im * (1-2*z.re) = 0 := by linarith only [hi]
    linarith [(mul_eq_zero.mp hp).resolve_left him]
  constructor <;> simp [Complex.sq_norm, Complex.normSq_apply, hzre] <;> rw [hzre] at hr <;> linarith

/-- One fixed compact bound, supported over 2 and infinity. -/
noncomputable def compact : CompactlyBounded where
  V := {2}
  prime := by simpa using Nat.prime_two
  two_mem := by simp
  c := Real.log 5

theorem mem_compact {x : Pt} {n : ℕ} (hx : x.1 * (1-x.1) = (parameter n : Qbar)) :
    x ∈ compact.set := by
  constructor
  · intro v hv
    have h₂ : residueChar v = 2 := by simpa [compact] using hv
    obtain ⟨ha,hb⟩ := units_at hx v (by omega) (by omega)
    simp [compact, ha, hb, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5)]
  · intro w
    have h := congrArg w.embedding (gen_relation hx)
    have hu : (1 : ℝ) ≤ (parameter n : ℝ) := by exact_mod_cast (parameter_bounds n).1
    have hu' : (parameter n : ℝ) < 5 := by exact_mod_cast (parameter_bounds n).2
    have he : w.embedding (gen x.1) * (1 - w.embedding (gen x.1)) = ((parameter n : ℝ) : ℂ) := by
      simpa using h
    obtain ⟨ha,hb⟩ := complex_norms hu he
    have bound (z : ℂ) (hz : ‖z‖ ^ 2 = (parameter n : ℝ)) : |Real.log ‖z‖| ≤ Real.log 5 := by
      have h₁ : 1 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
      have h₅ : ‖z‖ ≤ 5 := by nlinarith [sq_nonneg (‖z‖ - 1)]
      rw [abs_of_nonneg (Real.log_nonneg h₁)]
      exact Real.log_le_log (zero_lt_one.trans_le h₁) h₅
    change _ ≤ Real.log 5 ∧ _ ≤ Real.log 5
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, map_sub, map_one]
    exact ⟨bound _ ha, bound _ hb⟩

/-- Uniform bound on the absolute normalized logarithmic conductor of these points. -/
theorem conductor_bound {x : Pt} {n : ℕ} (hx : x.1 * (1-x.1) = (parameter n : Qbar)) :
    logCond x ≤ Real.log 3 + Real.log 5 := by
  classical
  let S := (badPlaces_finite x.2).toFinset
  have hsplit : S.filter (fun v => residueChar v = 3) ∪ S.filter (fun v => residueChar v = 5) = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hv
      have hb : v ∈ badPlaces x.1 := by simpa [S] using hv
      by_cases h₃ : residueChar v = 3
      · exact Or.inl ⟨hv,h₃⟩
      right
      refine ⟨hv, by_contra fun h₅ => ?_⟩
      have h := units_at hx v h₃ h₅
      exact (mem_badPlaces.mp hb).elim (· h.1) (· h.2)
  rw [logCond_eq_sum, div_le_iff₀ (deg_pos_real x.1)]
  change ∑ v ∈ S, _ ≤ _
  calc _ = _ := Finset.sum_congr hsplit.symm (fun _ _ => rfl)
    _ = _ := Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro v h₃ h₅
      have := (Finset.mem_filter.mp h₃).2
      have := (Finset.mem_filter.mp h₅).2
      omega)
    _ ≤ _ := add_le_add (sum_log_absNorm_filter_le S 3) (sum_log_absNorm_filter_le S 5)
    _ = _ := by rw [deg_eq_finrank]; push_cast; ring

/-- The rational invariant has no poles outside 3 and 5. -/
theorem j_integral_away {n p : ℕ} (hp : p.Prime) (h₃ : p ≠ 3) (h₅ : p ≠ 5) :
    0 ≤ padicValRat p (jValue n) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hv₃ : padicValRat p 3 = 0 := ord_zero (k := 3) (by
    intro hd; exact h₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd))
  have hv₅ : padicValRat p 5 = 0 := ord_zero (k := 5) (by
    intro hd; exact h₅ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp hd))
  have hu : padicValRat p (parameter n) = 0 := by
    rw [parameter, padicValRat.div (by positivity) (by positivity), padicValRat.pow, padicValRat.pow]
    simp [hv₃,hv₅]
  by_cases h : 1 - parameter n = 0
  · simp [jValue, h]
  have hs : 0 ≤ padicValRat p (1-parameter n) := by
    have hmin := padicValRat.min_le_padicValRat_add (p := p) (by
      simpa [sub_eq_add_neg] using h : 1 + -parameter n ≠ 0)
    simpa [sub_eq_add_neg, hu] using hmin
  have h256 : 0 ≤ padicValRat p 256 := zero_le_padicValRat_of_nat 256
  rw [jValue, padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero _ h))
    (pow_ne_zero _ (zero_lt_one.trans_le (parameter_bounds n).1).ne'),
    padicValRat.mul (by norm_num) (pow_ne_zero _ h), padicValRat.pow, padicValRat.pow, hu]
  norm_num
  omega

/-- Simultaneously arbitrarily high tripod height and pole order in a fixed
compact set of degree-two points with uniformly bounded normalized conductor. -/
theorem unbounded_height (H : ℝ) (N : ℕ) :
    ∃ (n : ℕ) (x : Pt), N ≤ n ∧ 2 ≤ n ∧ deg x.1 = 2 ∧ x ∈ compact.set ∧
      H < htCan x ∧ logCond x ≤ Real.log 3 + Real.log 5 ∧
      legendreJ x.1 = (jValue n : Qbar) ∧
      padicValRat 3 (jValue n) = -2 * n ∧ padicValRat 5 (jValue n) = -(exponent n : ℤ) := by
  classical
  choose f hd hu hj using exists_point
  let g (k : ℕ) := f (k + N + 2)
  have hinj : Function.Injective g := by
    intro a b he
    have ha := hu (a+N+2)
    have hb := hu (b+N+2)
    change f (a+N+2) = f (b+N+2) at he
    rw [he, hb] at ha
    have hrat : parameter (b+N+2) = parameter (a+N+2) := by exact_mod_cast ha
    have hh := congrArg (padicValRat 3) hrat
    simp only [parameter_ord_three] at hh
    omega
  have hex : ∃ k, H < htCan (g k) := by
    by_contra! hall
    apply Set.infinite_range_of_injective hinj
    refine (northcottHyp 2 H).subset ?_
    rintro _ ⟨k,rfl⟩
    exact ⟨(hd _).le, hall k⟩
  obtain ⟨k, hk⟩ := hex
  exact ⟨k+N+2, g k, by omega, by omega, hd _, mem_compact (hu _), hk, conductor_bound (hu _),
    hj _, pole_orders (by omega)⟩

/-- Omitting the field discriminant from a uniform linear tripod height bound
on this bounded-degree compact set would give a false inequality. -/
theorem no_conductor_only_bound (A C : ℝ) (hA : 0 ≤ A) :
    ∃ x : Pt, x ∈ compact.set ∧ deg x.1 = 2 ∧ A * logCond x + C < htCan x := by
  obtain ⟨_,x,_,_,hd,hK,hH,hc,_⟩ := unbounded_height (A*(Real.log 3 + Real.log 5)+C) 0
  exact ⟨x, hK, hd, (add_le_add_left (mul_le_mul_of_nonneg_left hc hA) C).trans_lt hH⟩

end MochizukiABC.QuadraticLegendre
