import Iut.Frobenioid.GlobalNonRlf

namespace MochizukiABC

open Iut Iut.Frobenioid NumberField CategoryTheory

variable {K : Type*} [Field K] [NumberField K]

/-- The realified global Frobenioid has a morphism of Frobenius degree one
between two prescribed objects precisely when their normalized degrees are ordered. -/
theorem exists_degreeOne_hom_iff (X Y : GlobalRealified K) :
    (∃ f : X ⟶ Y, f.deg = 1) ↔ X.degreeNorm ≤ Y.degreeNorm := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  unfold GlobalRealified.degreeNorm
  rw [div_le_div_iff_of_pos_right hd]
  constructor
  · rintro ⟨f,hf⟩
    simpa [hf] using GlobalRealified.mul_degree_le f
  · intro h
    obtain ⟨Z,hZ,hdeg⟩ := GlobalRealified.exists_eff_of_degree (K := K) (sub_nonneg.mpr h)
    have hu : X.α + Z - Y.α ∈ ratFun K := ker_degArith_le (by
      change degArith K (X.α + Z - Y.α) = 0
      rw [map_sub,map_add,hdeg]
      change X.degree + (Y.degree-X.degree) - Y.degree = 0
      ring)
    refine ⟨Model.mk1 (Discrete.eqToHom (Subsingleton.elim _ _)) Z hZ ⟨_,hu⟩ ?_, rfl⟩
    change X.α + Z = Y.α + (X.α + Z - Y.α)
    abel

/-- The principal divisor of an actual global element inside the real divisor space. -/
noncomputable abbrev classicalPrincipal (K : Type*) [Field K] [NumberField K] :
    Additive Kˣ →+ ArithDiv K := (castDiv K).comp (divZ K)

private theorem finite_principal_majorant (D : FinitePlace K →₀ ℝ) :
    ∃ a : Additive Kˣ, ∀ w, 0 ≤ (classicalPrincipal K a).1 w ∧
      D w ≤ (classicalPrincipal K a).1 w := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0,fun _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨a+b,fun w => ?_⟩
    simpa only [map_add,Prod.fst_add,Finsupp.add_apply] using
      And.intro (add_nonneg (ha w).1 (hb w).1) (add_le_add (ha w).2 (hb w).2)
  | single w t =>
    obtain ⟨x,k,hk,hx⟩ := exists_divOf_fst w
    let u := Additive.ofMul (Units.mk0 x.1 x.2)
    have h : (classicalPrincipal K u).1 = Finsupp.single w (k:ℝ) := by
      change (castDiv K (divZ K (Additive.ofMul (Units.mk0 x.1 x.2)))).1 = _
      rw [castDiv_divZ]
      exact hx
    obtain ⟨m,hm⟩ := exists_nat_gt t
    refine ⟨m • u,fun v => ?_⟩
    simp only [map_nsmul,Prod.smul_fst,Finsupp.smul_apply,h,nsmul_eq_mul]
    by_cases hw : w = v
    · subst v
      simp only [Finsupp.single_eq_same]
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact ⟨by positivity,hm.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hk')⟩
    · simp [Finsupp.single_eq_of_ne (Ne.symm hw)]

/-- A real linear combination of principal divisors admits classical approximations
from above at every finite place. The error at each archimedean place is bounded
independently of the real multiple being approximated. -/
theorem ratFun_classical_approximation {D : ArithDiv K} (hD : D ∈ ratFun K) :
    ∃ B : InfinitePlace K → ℝ, ∀ t : ℝ, ∃ a : Additive Kˣ,
      (∀ w, t * D.1 w ≤ (classicalPrincipal K a).1 w) ∧
      ∀ v, t * D.2 v ≤ (classicalPrincipal K a).2 v + B v := by
  change D ∈ Submodule.span ℝ (Set.range (divOf K)) at hD
  induction hD using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,rfl⟩ := hz
    let z := divOf K x
    let u := Additive.ofMul (Units.mk0 x.1 x.2)
    have hu : classicalPrincipal K u = z := castDiv_divZ _
    obtain ⟨b,hb⟩ := finite_principal_majorant z.1
    refine ⟨fun v => |z.2 v| + |(classicalPrincipal K b).2 v|, fun t => ⟨⌊t⌋ • u + b, ?_, ?_⟩⟩
    · intro w
      simp only [map_add,map_zsmul,Prod.fst_add,Finsupp.add_apply,Prod.smul_fst,
        Finsupp.smul_apply,zsmul_eq_mul,hu]
      change t * z.1 w ≤ (⌊t⌋:ℝ) * z.1 w + (classicalPrincipal K b).1 w
      by_cases hz : 0 ≤ z.1 w
      · linarith only [mul_le_mul_of_nonneg_right (Int.lt_floor_add_one t).le hz,(hb w).2]
      · linarith only [mul_le_mul_of_nonpos_right (Int.floor_le t) (le_of_not_ge hz),(hb w).1]
    · intro v
      simp only [map_add,map_zsmul,Prod.snd_add,Pi.add_apply,Prod.smul_snd,
        zsmul_eq_mul,hu]
      change t * z.2 v ≤ (⌊t⌋:ℝ) * z.2 v + (classicalPrincipal K b).2 v +
        (|z.2 v| + |(classicalPrincipal K b).2 v|)
      by_cases hz : 0 ≤ z.2 v
      · linarith only [mul_le_mul_of_nonneg_right (Int.lt_floor_add_one t).le hz,
          le_abs_self (z.2 v),neg_le_abs ((classicalPrincipal K b).2 v)]
      · linarith only [mul_le_mul_of_nonpos_right (Int.floor_le t) (le_of_not_ge hz),
          abs_nonneg (z.2 v),neg_le_abs ((classicalPrincipal K b).2 v)]
  | zero => exact ⟨0,fun _ => ⟨0,by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨B,hB⟩ := hx
    obtain ⟨C,hC⟩ := hy
    refine ⟨B+C,fun t => ?_⟩
    obtain ⟨a,ha,ha'⟩ := hB t
    obtain ⟨b,hb,hb'⟩ := hC t
    refine ⟨a+b,fun w => ?_,fun v => ?_⟩
    · simpa only [map_add,Prod.fst_add,Finsupp.add_apply,mul_add] using add_le_add (ha w) (hb w)
    · simpa only [map_add,Prod.snd_add,Pi.add_apply,mul_add,add_add_add_comm] using
        add_le_add (ha' v) (hb' v)
  | smul s x _ hx =>
    obtain ⟨B,hB⟩ := hx
    refine ⟨B,fun t => ?_⟩
    simpa only [Prod.smul_fst,Prod.smul_snd,Finsupp.smul_apply,Pi.smul_apply,
      smul_eq_mul,mul_assoc] using hB (t*s)

/-- Every sufficiently large power of a divisor of positive arithmetic degree has a
section given by one global field element. The resulting divisor is effective at
every finite place and strictly positive at every infinite place. This holds for
real as well as integral finite coefficients. -/
theorem eventually_strict_classical_section {D : ArithDiv K} (hD : 0 < degArith K D) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : Additive Kˣ,
      n • D + classicalPrincipal K a ∈ effCone K ∧
      ∀ v, 0 < (n • D + classicalPrincipal K a).2 v := by
  classical
  let c := degArith K D / Module.finrank ℚ K
  have hd : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hc : 0 < c := div_pos hD hd
  let E : ArithDiv K := (0, fun _ => c)
  have hE : degArith K E = degArith K D := by
    rw [degArith_apply]
    change (0 : FinitePlace K →₀ ℝ).sum _ + ∑ v : InfinitePlace K, (v.mult:ℝ)*c = _
    rw [Finsupp.sum_zero_index,zero_add,← Finset.sum_mul,← Nat.cast_sum,InfinitePlace.sum_mult_eq]
    dsimp only [c]
    field_simp
  have hrat : E-D ∈ ratFun K := ker_degArith_le (by
    change degArith K (E-D) = 0
    rw [map_sub,hE,sub_self])
  obtain ⟨B,hB⟩ := ratFun_classical_approximation hrat
  let C := ∑ v, |B v|
  obtain ⟨N,hN⟩ := exists_nat_gt (C/c)
  refine ⟨N,fun n hn => ?_⟩
  have hC : C < n*c := (div_lt_iff₀ hc).mp (hN.trans_le (by exact_mod_cast hn))
  obtain ⟨a,ha,ha'⟩ := hB n
  have hfin w : 0 ≤ (n • D + classicalPrincipal K a).1 w := by
    have h := ha w
    change n*(0-D.1 w) ≤ _ at h
    simp only [Prod.fst_add, Finsupp.add_apply, Prod.smul_fst, Finsupp.smul_apply, nsmul_eq_mul]
    linarith only [h]
  have hinf v : 0 < (n • D + classicalPrincipal K a).2 v := by
    have h := ha' v
    change n*(c-D.2 v) ≤ _ at h
    have hb : B v ≤ C := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun v => |B v|) (fun v _ => abs_nonneg _) (Finset.mem_univ v))
    simp only [Prod.snd_add, Pi.add_apply, Prod.smul_snd, nsmul_eq_mul]
    change 0 < (n:ℝ)*D.2 v + _
    linarith only [h,hb,hC]
  exact ⟨a,⟨hfin,fun v => (hinf v).le⟩,hinf⟩

private theorem deg_classicalPrincipal (a : Additive Kˣ) :
    degArith K (classicalPrincipal K a) = 0 := by
  change degArith K (castDiv K (divZ K (Additive.ofMul a.toMul))) = 0
  rw [castDiv_divZ]
  exact degArith_ratFun (divOf_mem _)

/-- A genuine global section exists on some positive power exactly in the
positive-degree case or when a positive multiple of the divisor is principal.
The second alternative records the precise boundary condition in degree zero. -/
theorem exists_classical_section_iff (D : ArithDiv K) :
    (∃ n : ℕ, 0 < n ∧ ∃ a : Additive Kˣ, n • D + classicalPrincipal K a ∈ effCone K) ↔
      0 < degArith K D ∨ ∃ n : ℕ, 0 < n ∧ ∃ a : Additive Kˣ, n • D = classicalPrincipal K a := by
  constructor
  · rintro ⟨n,hn,a,ha⟩
    by_cases hp : 0 < degArith K D
    · exact Or.inl hp
    · right
      have hd := degArith_nonneg ha
      rw [map_add,map_nsmul,nsmul_eq_mul,deg_classicalPrincipal,add_zero] at hd
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have hzero := le_antisymm (le_of_not_gt hp) (nonneg_of_mul_nonneg_right hd hn')
      have hz : n • D + classicalPrincipal K a = 0 :=
        GlobalRealified.eq_zero_of_degArith_eq_zero ha (by
          rw [map_add,map_nsmul,hzero,smul_zero,deg_classicalPrincipal,add_zero])
      refine ⟨n,hn,-a,?_⟩
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hz
  · rintro (hp | ⟨n,hn,a,ha⟩)
    · obtain ⟨N,hN⟩ := eventually_strict_classical_section hp
      obtain ⟨a,ha,_⟩ := hN (N+1) (Nat.le_succ N)
      exact ⟨N+1,Nat.succ_pos _,a,ha⟩
    · refine ⟨n,hn,-a,?_⟩
      rw [ha,map_neg,add_neg_cancel]
      exact (effCone K).zero_mem

/-- For integral finite coefficients, sufficiently large powers of the two
prescribed objects of the classical Frobenioid are joined by a degree-one
morphism, with the divisor of the morphism strictly positive at infinity. -/
theorem eventually_classical_hom_of_degree_lt (X Y : GlobalFrobenioid K)
    (h : degArith K (castDiv K X.α) < degArith K (castDiv K Y.α)) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∃ f : (⟨pt,n • X.α⟩ : GlobalFrobenioid K) ⟶ ⟨pt,n • Y.α⟩,
        f.deg = 1 ∧ ∀ v, 0 < f.div.2 v := by
  let D := castDiv K (Y.α-X.α)
  have hd : 0 < degArith K D := by
    dsimp only [D]
    rw [map_sub,map_sub]
    exact sub_pos.mpr h
  obtain ⟨N,hN⟩ := eventually_strict_classical_section hd
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨a,ha,ha'⟩ := hN n hn
  let Z := n • (Y.α-X.α) + divZ K a
  have hz : castDiv K Z = n • D + classicalPrincipal K a := by
    dsimp only [Z,D]
    rw [map_add,map_nsmul]
    rfl
  have he : Z ∈ effConeZ K := castDiv_mem_iff.mp (hz.symm ▸ ha)
  refine ⟨Model.mk1 (𝟙 pt) Z he a ?_, rfl, ?_⟩
  · change n • X.α + (n • (Y.α-X.α) + divZ K a) = n • Y.α + divZ K a
    rw [nsmul_sub]
    abel
  · intro v
    change 0 < Z.2 v
    rw [← castDiv_snd Z v,hz]
    exact ha' v

end MochizukiABC
