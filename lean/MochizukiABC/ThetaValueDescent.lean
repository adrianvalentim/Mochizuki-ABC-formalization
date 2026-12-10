import ContinuousKummerTheory.Kummer.Equiv
import Iut.Anabelian.AdicCompletion
import Iut.EtaleTheta.Wall
import Iut.Frobenioid.Tempered.RatFunConst
import Iut.Concrete.ThetaLocalConstruct.TateCompat

/-! # Global scalars and the local theta values

At every marked place, roots of the inverse modular invariant give algebraic
representatives of the prime-to-residue-characteristic Kummer classes at every
theta label. A residue-prime power detects the discrepancy for nonzero labels
under the explicitly stated local Mahler–Manin hypothesis. -/

namespace MochizukiABC

open Iut Iut.EtaleTheta NumberField WeierstrassCurve TateCurvesTheta TateParameter
open scoped Valued

/-- The power-quotient tests below compute equality in continuous Galois
cohomology. An m-th root of the ratio must lie in the base local field. -/
theorem kummer_classes_eq_iff_ratio_power {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] [IsGalois K Ω] {m : ℕ} (hm : 0 < m) [KummerTheory.HasKummerRoots m K Ω]
    (a x : Kˣ) :
    KummerTheory.kummer m K Ω a = KummerTheory.kummer m K Ω x ↔
      ∃ z : K, z ^ m = (a : K) / (x : K) := by
  rw [← div_eq_one, ← map_div, ← MonoidHom.mem_ker, KummerTheory.ker_kummer]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, by simpa only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val] using congrArg Units.val hz⟩
  · rintro ⟨z,hz⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact (div_ne_zero a.ne_zero x.ne_zero) (hz.symm.trans (zero_pow hm.ne'))
    refine ⟨Units.mk0 z hz0, Units.ext ?_⟩
    simpa only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0] using hz

/-- Over a complete ultrametric field the reciprocal invariant approximates
the Tate period with an error of order at least two. -/
theorem norm_inv_tateJ_sub_q_le {K : Type*} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (t : TateParameter K) (h12 : (12 : K) ≠ 0) :
    ‖t.tateJ⁻¹ - (t.q : K)‖ ≤ ‖(t.q : K)‖ ^ 2 := by
  have hcube := norm_pow_sub_pow_le t.tateCurve.c₄ (1 : K) 2
  simp only [t.norm_tateCurve_c₄, norm_one, max_self, one_pow, one_mul] at hcube
  have hunit : t.tateCurve.c₄ ≠ 0 := norm_ne_zero_iff.mp (t.norm_tateCurve_c₄ ▸ one_ne_zero)
  have heq : t.tateJ⁻¹ - (t.q : K) =
      ((t.tateCurve.Δ - (t.q : K)) + (t.q : K) * (1 - t.tateCurve.c₄ ^ 3)) /
        t.tateCurve.c₄ ^ 3 := by
    rw [t.tateJ_def, inv_div]; field_simp; ring
  rw [heq, norm_div, norm_pow, t.norm_tateCurve_c₄, one_pow, div_one]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (t.norm_tateCurve_Δ_sub_q_le h12) ?_)
  rw [norm_mul, norm_sub_rev, pow_two]
  exact mul_le_mul_of_nonneg_left (hcube.trans t.norm_tateCurve_c₄_sub_one_le) (norm_nonneg _)

variable (D : InitialThetaData.{0}) {v : FinitePlace D.Kt} (hv : IsBadK D v)

/-- The analytic invariant of the chosen Tate structure is the image of the
original global invariant in this completion. -/
theorem marked_tateJ_eq_global :
    (D.tate.S v hv).t.tateJ = emb D.prime.torsionField v (algebraMap D.F D.Kt D.E.j) := by
  let S := D.tate.S v hv
  haveI := S.t.tateCurve_isElliptic (twelve_ne_zero v)
  change S.t.tateJ = _
  rw [S.t.tateJ_eq_j (twelve_ne_zero v), j_eq_inv_Δ_mul, ← S.hC, ← j_eq_inv_Δ_mul, variableChange_j]
  change ((curveK D.E D.prime.torsionField).map (emb D.prime.torsionField v)).j = _
  rw [map_j]
  congr 1
  exact map_j D.E _

/-- After the common power 2ℓ, the algebraic scalar j^(-k²) has the
correct local norm at every marked place. Its relative approximation error
there is at most the norm of the Tate period. -/
theorem global_inv_j_approximates_lgp (k : ℕ) :
    let t := (D.tate.S v hv).t
    let u := emb D.prime.torsionField v (algebraMap D.F D.Kt ((D.E.j⁻¹) ^ (k ^ 2)))
    let y := lgpValue D v k ^ (2 * D.ℓ)
    ‖u‖ = ‖y‖ ∧ ‖u - y‖ ≤ ‖y‖ * ‖(t.q : completionAt D.Kt v)‖ := by
  dsimp only
  let t := (D.tate.S v hv).t
  have hy : lgpValue D v k ^ (2 * D.ℓ) = (t.q : completionAt D.Kt v) ^ (k ^ 2) := by
    rw [lgpValue, ← pow_mul, mul_comm, pow_mul, ← qrootOf_spec D hv]
  rw [hy, map_pow, map_inv₀, map_pow, map_inv₀, ← marked_tateJ_eq_global D hv]
  change ‖t.tateJ⁻¹ ^ (k ^ 2)‖ = ‖(t.q : completionAt D.Kt v) ^ (k ^ 2)‖ ∧ _
  have hnorm : ‖t.tateJ⁻¹‖ = ‖(t.q : completionAt D.Kt v)‖ := by
    rw [norm_inv, t.norm_tateJ (twelve_ne_zero v), inv_inv]
  refine ⟨by rw [norm_pow, norm_pow, hnorm], ?_⟩
  change ‖t.tateJ⁻¹ ^ (k ^ 2) - (t.q : completionAt D.Kt v) ^ (k ^ 2)‖ ≤ ‖(t.q : completionAt D.Kt v) ^ (k ^ 2)‖ * ‖(t.q : completionAt D.Kt v)‖
  generalize k ^ 2 = n
  cases n with
  | zero => simp
  | succ n =>
    have h := norm_pow_sub_pow_le t.tateJ⁻¹ (t.q : completionAt D.Kt v) n
    rw [hnorm, max_self] at h
    apply h.trans
    rw [norm_pow, pow_succ]
    simpa only [mul_assoc, ← pow_two] using
      mul_le_mul_of_nonneg_left (norm_inv_tateJ_sub_q_le t (twelve_ne_zero v)) (pow_nonneg (norm_nonneg _) n)

set_option maxHeartbeats 600000 in
open Polynomial IsLocalRing in
/-- All prime-to-residue-characteristic powers are surjective on principal
units of a number-field completion, with a principal unit as root. -/
theorem primeToResidue_root_of_principal_unit {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) {m : ℕ} (hm : ¬residueChar w ∣ m) {u : completionAt F w}
    (hu : ‖u - 1‖ < 1) : ∃ z : completionAt F w, z ^ m = u ∧ ‖z - 1‖ < 1 := by
  let O := w.maximalIdeal.adicCompletionIntegers F
  have hu' : ‖u‖ ≤ 1 := by
    calc ‖u‖ = ‖(u-1)+1‖ := by ring_nf
         _ ≤ max ‖u-1‖ ‖(1 : completionAt F w)‖ := IsUltrametricDist.norm_add_le_max _ _
         _ ≤ 1 := max_le hu.le norm_one.le
  let b : O := ⟨u,(norm_le_one_iff_valued w u).mp hu'⟩
  let f : Polynomial O := Polynomial.X ^ m - C b
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero _)
  have hval : IsUnit (m : O) := by
    apply Anabelian.AdicCompletion.isUnit_of_eq_one
    apply (norm_eq_one_iff_valued w _).mp
    change ‖(m : completionAt F w)‖ = 1
    have he : (m : completionAt F w) =
        FinitePlace.embedding w.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F)) := by simp
    rw [he, FinitePlace.norm_eq_one_iff_notMem, LocalConstruct.natCast_mem_maximalIdeal_iff]
    exact hm
  have hres : f.eval 1 ∈ maximalIdeal O := by
    simp only [f, eval_sub, eval_pow, eval_X, one_pow, eval_C]
    apply Anabelian.AdicCompletion.mem_maximalIdeal_of_lt
    apply (norm_lt_one_iff_valued w _).mp
    change ‖1-u‖ < 1
    rwa [norm_sub_rev]
  obtain ⟨z,hz,hnear⟩ := HenselianLocalRing.is_henselian f (monic_X_pow_sub_C _ hm0) 1 hres
    (by simpa [f,derivative_X_pow] using hval)
  have he : z ^ m = b := by simpa [IsRoot,f,sub_eq_zero] using hz
  refine ⟨z,congrArg Subtype.val he,?_⟩
  apply (norm_lt_one_iff_valued w _).mpr
  have hle := (z-1 : O).property
  exact lt_of_le_of_ne hle (fun hh => (mem_maximalIdeal _).mp hnear
    (Anabelian.AdicCompletion.isUnit_of_eq_one w.maximalIdeal hh))

include hv in
/-- The exponent of the Tate root is invertible at every marked place. -/
theorem marked_residue_not_dvd_two_aux : ¬residueChar v ∣ (2*D.ℓ) := by
  obtain ⟨w,hw,hover⟩ := hv
  rw [residueChar_eq_of_liesOver hover]
  have hp := residueChar_prime w
  have hodd := D.global.bad_odd w hw
  have haux := D.prime.residueChar_coprime w hw
  intro hd
  rcases hp.dvd_mul.mp hd with h|h
  · have := (Nat.dvd_prime Nat.prime_two).mp h
    rcases this with h|h
    · exact hp.ne_one h
    · rw [h] at hodd
      exact (by decide : ¬Odd 2) hodd
  · exact (hp.coprime_iff_not_dvd.mp haux.symm) h

include hv in
/-- In the marked completion there is an algebraic root of the global
inverse invariant with the same prime-to-p power classes as the chosen
Tate root, at every level simultaneously. The algebraic root is chosen
locally among the roots of a single global polynomial. -/
theorem algebraic_root_matches_tame_classes :
    ∃ a : completionAt D.Kt v, IsAlgebraic ℚ a ∧
      a ^ (2*D.ℓ) = emb D.prime.torsionField v (algebraMap D.F D.Kt D.E.j⁻¹) ∧
      ‖a / D.qroot v - 1‖ < 1 ∧
      ∀ m : ℕ, ¬residueChar v ∣ m →
        ∃ z : completionAt D.Kt v, z ^ m = a / D.qroot v ∧ ‖z - 1‖ < 1 := by
  let t := (D.tate.S v hv).t
  let q := (t.q : completionAt D.Kt v)
  have hq : q ≠ 0 := t.q.ne_zero
  have hu : ‖t.tateJ⁻¹ / q - 1‖ < 1 := by
    rw [div_sub_one hq, norm_div, div_lt_one t.norm_q_pos]
    exact (norm_inv_tateJ_sub_q_le t (twelve_ne_zero v)).trans_lt t.norm_q_sq_lt
  have hcop := marked_residue_not_dvd_two_aux D hv
  obtain ⟨z,hz,hnear⟩ := primeToResidue_root_of_principal_unit v hcop hu
  let a := D.qroot v * z
  have ha : a ^ (2*D.ℓ) = t.tateJ⁻¹ := by
    change (D.qroot v * z) ^ (2*D.ℓ) = _
    rw [mul_pow, hz, show D.qroot v ^ (2*D.ℓ) = q from qrootOf_spec D hv]
    field_simp
  have hr : a / D.qroot v = z := mul_div_cancel_left₀ _ (D.qroot_ne_zero v)
  rw [map_inv₀, map_inv₀, ← marked_tateJ_eq_global D hv]
  refine ⟨a,?_,ha,hr ▸ hnear,fun m hm => hr ▸ primeToResidue_root_of_principal_unit v hm hnear⟩
  apply IsAlgebraic.of_pow (n := 2*D.ℓ) (Nat.mul_pos (by decide) D.prime.ℓ_prime.pos)
  rw [ha]
  apply IsAlgebraic.inv_iff.mpr
  rw [show t.tateJ = _ from marked_tateJ_eq_global D hv]
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (algebraMap D.F D.Kt D.E.j)).algebraMap

/-- Mahler–Manin for this local period implies transcendence at every
nonzero label, throughout the torsion orbit (including the full μ₂ℓ orbit
in IUT II, Remark 2.5.1(i)). -/
theorem marked_theta_orbit_transcendental (k : ℕ) (hk : 0 < k)
    (hMM : IsAlgebraic ℚ (D.tate.S v hv).t.tateJ →
      Transcendental ℚ ((D.tate.S v hv).t.q : completionAt D.Kt v))
    {ζ : completionAt D.Kt v} {d : ℕ} (hd : 0 < d) (hζ : ζ ^ d = 1) :
    Transcendental ℚ (ζ * lgpValue D v k) := by
  have hj : IsAlgebraic ℚ (D.tate.S v hv).t.tateJ := by
    rw [marked_tateJ_eq_global D hv]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (algebraMap D.F D.Kt D.E.j)).algebraMap
  have hr : Transcendental ℚ (D.qroot v) := by
    intro ha
    apply hMM hj
    rw [← qrootOf_spec D hv]
    exact ha.pow _
  intro ha
  have hpow : IsAlgebraic ℚ ((D.qroot v ^ k ^ 2) ^ d) := by
    simpa only [mul_pow, hζ, one_mul, lgpValue] using ha.pow d
  exact (hr.pow (pow_pos hk 2)) (IsAlgebraic.of_pow hd hpow)

/-- Every root of the actual normalized theta ratio at a nonzero label
lies in the torsion orbit covered by the transcendence test. -/
theorem normalized_theta_root_transcendental (k : ℕ) (hk : 0 < k)
    (hMM : IsAlgebraic ℚ (D.tate.S v hv).t.tateJ →
      Transcendental ℚ ((D.tate.S v hv).t.q : completionAt D.Kt v))
    {x : completionAt D.Kt v}
    (hx : x ^ D.ℓ = (thetaRatio (D.tate.S v hv).t (sqrtQ D v) k)⁻¹) :
    Transcendental ℚ x := by
  obtain ⟨ζ,hζ,rfl⟩ := (pow_eq_thetaRatio_inv_iff D hv k x).mp hx
  exact marked_theta_orbit_transcendental D hv k hk hMM D.prime.ℓ_prime.pos hζ

/-- For a principal unit distinct from one, some level in the residue-prime
power tower detects it. Roots are allowed anywhere in the completion. -/
theorem principal_unit_detected_at_residue_power {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) {u : completionAt F w} (hnear : ‖u-1‖ < 1) (hneq : u ≠ 1) :
    ∃ e : ℕ, 0 < e ∧ ¬∃ z : completionAt F w, z ^ (residueChar w ^ e) = u := by
  let p := residueChar w
  have hp : p.Prime := residueChar_prime w
  have hu : u ≠ 0 := by rintro rfl; simp at hnear
  by_contra! hall
  apply hneq
  apply Iut.Frobenioid.BAn.eq_one_of_forall_pow_eq hu
  intro n hn
  let e := n.factorization p
  let k := n / p^e
  have he : ∃ b : completionAt F w, b ^ (p^e) = u := by
    rcases Nat.eq_zero_or_pos e with h|h
    · exact ⟨u, by simp [h]⟩
    · exact hall e h
  obtain ⟨b,hb⟩ := he
  have hk : ¬p ∣ k := Nat.not_dvd_ordCompl hp hn.ne'
  obtain ⟨c,hc,_⟩ := primeToResidue_root_of_principal_unit w hk hnear
  have hcop : (p^e).Coprime k := (hp.coprime_iff_not_dvd.mpr hk).pow_left e
  obtain ⟨z,_,hz⟩ := (pow_eq_pow_iff_of_coprime hcop).mp (hb.trans hc.symm)
  refine ⟨z,?_⟩
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  change z ^ (p^e * k) = u
  rw [pow_mul, ← hz, hc]

include hv in
/-- One local algebraic root of the global polynomial works simultaneously
at all labels and for the whole μ₂ℓ orbit. With any fixed twist, the ratio
of the algebraic and analytic values is an m-th power for every m prime
to the residue characteristic. With the Mahler–Manin input, each nonzero
label also has a residue-prime-power level at which this ratio fails. -/
theorem marked_theta_orbit_power_classes :
    ∃ a : completionAt D.Kt v, IsAlgebraic ℚ a ∧
      a ^ (2*D.ℓ) = emb D.prime.torsionField v (algebraMap D.F D.Kt D.E.j⁻¹) ∧
      ∀ (k : ℕ) (ζ : completionAt D.Kt v), ζ ^ (2*D.ℓ) = 1 →
        let x := ζ * lgpValue D v k
        let b := ζ * a ^ (k^2)
        IsAlgebraic ℚ b ∧
        (∀ m : ℕ, ¬residueChar v ∣ m → ∃ z : completionAt D.Kt v, z^m = b/x) ∧
        (0 < k → (IsAlgebraic ℚ (D.tate.S v hv).t.tateJ →
            Transcendental ℚ ((D.tate.S v hv).t.q : completionAt D.Kt v)) →
          ∃ e : ℕ, 0 < e ∧ ¬∃ z : completionAt D.Kt v, z^(residueChar v ^ e) = b/x) := by
  obtain ⟨a,ha,hpow,hnear,htame⟩ := algebraic_root_matches_tame_classes D hv
  refine ⟨a,ha,hpow,fun k ζ hζ => ?_⟩
  have hd : 0 < 2*D.ℓ := Nat.mul_pos (by decide) D.prime.ℓ_prime.pos
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hd.ne'] at hζ
  have hζalg : IsAlgebraic ℚ ζ := IsAlgebraic.of_pow hd (hζ ▸ isAlgebraic_one)
  let u := a / D.qroot v
  have hratio : (ζ*a^(k^2))/(ζ*lgpValue D v k) = u^(k^2) := by
    rw [mul_div_mul_left _ _ hζ0, lgpValue, ←div_pow]
  dsimp only
  have hb := hζalg.mul (ha.pow (k^2))
  refine ⟨hb,fun m hm => ?_,fun hk hMM => ?_⟩
  · obtain ⟨z,hz,_⟩ := htame m hm
    exact ⟨z^(k^2),by rw [hratio, ←pow_mul, mul_comm, pow_mul, hz]⟩
  · apply principal_unit_detected_at_residue_power v
    · rw [hratio]
      have hu : ‖u‖ ≤ 1 := by
        have h := IsUltrametricDist.norm_add_le_max (u-1) 1
        rw [sub_add_cancel,norm_one,max_eq_right hnear.le] at h
        exact h
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos hk 2).ne'
      have h := norm_pow_sub_pow_le u 1 n
      rw [norm_one, max_eq_right hu, one_pow, one_pow, one_mul] at h
      rw [hn]
      exact h.trans_lt hnear
    · intro he
      have hx : ζ * lgpValue D v k ≠ 0 := mul_ne_zero hζ0 (pow_ne_zero _ (D.qroot_ne_zero v))
      exact marked_theta_orbit_transcendental D hv k hk hMM hd hζ
        ((div_eq_one_iff_eq hx).mp he ▸ hb)

/-- If a near-one local comparison comes from an algebraic scalar, some
p-power Kummer quotient distinguishes it from the normalized theta root
at a nonzero label. The same analytic input as above is explicit. -/
theorem algebraic_theta_lift_detected_at_residue_power (k : ℕ) (hk : 0 < k)
    (hMM : IsAlgebraic ℚ (D.tate.S v hv).t.tateJ →
      Transcendental ℚ ((D.tate.S v hv).t.q : completionAt D.Kt v))
    {x a : completionAt D.Kt v}
    (hx : x ^ D.ℓ = (thetaRatio (D.tate.S v hv).t (sqrtQ D v) k)⁻¹)
    (ha : IsAlgebraic ℚ a) (hnear : ‖a/x-1‖ < 1) :
    ∃ e : ℕ, 0 < e ∧ ¬∃ z : completionAt D.Kt v, z ^ (residueChar v ^ e) = a/x := by
  apply principal_unit_detected_at_residue_power v hnear
  have ht := normalized_theta_root_transcendental D hv k hk hMM hx
  have hx0 : x ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  intro he
  exact ht ((div_eq_one_iff_eq hx0).mp he ▸ ha)

end MochizukiABC
