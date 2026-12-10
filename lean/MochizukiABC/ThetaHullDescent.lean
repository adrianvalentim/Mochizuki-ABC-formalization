import MochizukiABC.ThetaValueDescent
import Mathlib.NumberTheory.Padics.Hensel
import Iut.Concrete.LocalConstruct.Prop14Lattice
import Iut.Concrete.LocalConstruct.LocalDifferent

/-! # Algebraic representatives in the finite theta-pilot regions

We compare the actual scaled tensor log-shells, before taking hulls or volumes.
The base ring of these tensor products is the rational p-adic field. -/

namespace MochizukiABC

open Iut NumberField WeierstrassCurve TateCurvesTheta TateParameter LocalConstruct
open scoped Pointwise Topology

private lemma tateParameter_image {K L : Type*} [NormedField K] [NormedField L]
    [CompleteSpace K] [CompleteSpace L] [IsUltrametricDist K] [IsUltrametricDist L]
    (φ : K →+* L) (hc : Continuous φ) (t : TateParameter K) :
    ∃ s : TateParameter L, (s.q : L) = φ (t.q : K) ∧ s.tateJ = φ t.tateJ := by
  have hlim := hc.continuousAt.tendsto.comp
    (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr t.norm_lt_one)
  have hlt : ‖φ (t.q : K)‖ < 1 := by
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    simpa only [Function.comp_def, map_pow, map_zero] using hlim
  let s : TateParameter L := ⟨Units.map φ.toMonoidHom t.q, hlt⟩
  have hq : (s.q : L) = φ (t.q : K) := rfl
  have he (n : ℕ) : φ (t.eisenstein n) = s.eisenstein n := by
    unfold TateParameter.eisenstein
    rw [(t.eisenstein_summand_summable n).map_tsum φ hc]
    refine tsum_congr fun m => ?_
    simp only [map_div₀, map_mul, map_pow, map_natCast, map_sub, map_one, hq]
  have hcurve : t.tateCurve.map φ = s.tateCurve := by
    ext <;> simp [WeierstrassCurve.map, TateParameter.tateCurve, TateParameter.a₄,
      TateParameter.a₆, he, map_ofNat]
  refine ⟨s,hq,?_⟩
  rw [TateParameter.tateJ_def, TateParameter.tateJ_def, map_div₀, map_pow,
    ← WeierstrassCurve.map_c₄, ← WeierstrassCurve.map_Δ, hcurve]

variable (D : InitialThetaData.{0}) {v : FinitePlace D.Kt} {p : Nat.Primes}

/-- The Tate parameter itself descends to the rational p-adic field
whenever its modular invariant belongs to that subfield. -/
theorem padic_tate_parameter_of_local_invariant (hv : IsBadK D v) (hw : residueChar v = p)
    (J : ℚ_[p]) (hJ : (D.tate.S v hv).t.tateJ = padicEmb hw J) :
    ∃ s : TateParameter ℚ_[p], s.tateJ = J ∧
      D.qroot v ^ (2*D.ℓ) = padicEmb hw (s.q : ℚ_[p]) := by
  let t := (D.tate.S v hv).t
  have hbig : 1 < ‖J‖ := by
    by_contra! h
    exact (not_le_of_gt (t.one_lt_norm_tateJ (twelve_ne_zero v)))
      (hJ ▸ norm_padicEmb_le_one hw h)
  have h12 : (12 : ℚ_[p]) ≠ 0 := by norm_num
  let s := TateParameter.ofJ h12 hbig
  have hs : s.tateJ = J := ofJ_tateJ h12 hbig
  obtain ⟨t',hq',hj'⟩ := tateParameter_image (padicEmb hw) (continuous_padicEmb hw) s
  have ht : t' = t := tateJ_injective t' t (twelve_ne_zero v) (hj'.trans (hs ▸ hJ.symm))
  refine ⟨s,hs,?_⟩
  rw [qrootOf_spec D hv]
  change (t.q : completionAt D.Kt v) = _
  rwa [← ht]

/-- When the invariant is in the rational p-adic subfield, the correction
from the analytic Tate root to a root of the global inverse invariant may
be chosen in the units of the base ring of the tensor log-shell. -/
theorem marked_root_base_unit (hv : IsBadK D v) (hw : residueChar v = p)
    (J : ℚ_[p]) (hJ : (D.tate.S v hv).t.tateJ = padicEmb hw J) :
    ∃ u : ℤ_[p]ˣ, ‖(u : ℤ_[p]) - 1‖ < 1 ∧
      (D.qroot v * padicEmb hw ((u : ℤ_[p]) : ℚ_[p])) ^ (2*D.ℓ) =
        emb D.prime.torsionField v (algebraMap D.F D.Kt D.E.j⁻¹) := by
  obtain ⟨s,hs,hq⟩ := padic_tate_parameter_of_local_invariant D hv hw J hJ
  have h12 : (12 : ℚ_[p]) ≠ 0 := by norm_num
  let b := J⁻¹ / (s.q : ℚ_[p])
  have hn : ‖b‖ = 1 := by
    dsimp only [b]
    rw [← hs, norm_div, norm_inv, s.norm_tateJ h12, inv_inv, div_self s.norm_q_pos.ne']
  let x : ℤ_[p] := ⟨b,hn.le⟩
  have hx : ‖x - 1‖ < 1 := by
    change ‖J⁻¹ / (s.q : ℚ_[p]) - 1‖ < 1
    rw [← hs, div_sub_one s.q.ne_zero, norm_div, div_lt_one s.norm_q_pos]
    exact (norm_inv_tateJ_sub_q_le s h12).trans_lt s.norm_q_sq_lt
  have hcop := marked_residue_not_dvd_two_aux D hv
  rw [hw] at hcop
  let P : Polynomial ℤ_[p] := Polynomial.X ^ (2*D.ℓ) - Polynomial.C x
  have hder : ‖P.derivative.aeval (1 : ℤ_[p])‖ = 1 := by
    simpa [P,Polynomial.derivative_X_pow] using
      (PadicInt.norm_natCast_eq_one_iff.mpr (p.property.coprime_iff_not_dvd.mpr hcop))
  have hh : ‖P.aeval (1 : ℤ_[p])‖ < ‖P.derivative.aeval (1 : ℤ_[p])‖^2 := by
    rw [hder,one_pow]
    simpa [P,norm_sub_rev] using hx
  obtain ⟨y,hy₀,hyNear,_⟩ := hensels_lemma hh
  have hy : y ^ (2*D.ℓ) = x := by simpa [P,sub_eq_zero] using hy₀
  rw [hder] at hyNear
  have hyu : IsUnit y := (isUnit_pow_iff (Nat.mul_pos (by decide : 0 < 2) D.prime.ℓ_prime.pos).ne').mp
    (hy ▸ PadicInt.isUnit_iff.mpr hn)
  refine ⟨hyu.unit,hyu.unit_spec.symm ▸ hyNear,?_⟩
  rw [hyu.unit_spec, mul_pow, hq, ← map_pow, ← PadicInt.coe_pow, hy, ← map_mul]
  change padicEmb hw ((s.q : ℚ_[p]) * (J⁻¹ / (s.q : ℚ_[p]))) = _
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ s.q.ne_zero, map_inv₀, ← hJ, marked_tateJ_eq_global D hv,
    map_inv₀, map_inv₀]

/-- One choice of local representative per finite place. At a marked place
it satisfies the global polynomial; elsewhere the pilot scalar is one. -/
structure FiniteThetaRepresentative (D : InitialThetaData.{0}) where
  value (v : FinitePlace D.Kt) : completionAt D.Kt v
  algebraic (v : FinitePlace D.Kt) : IsAlgebraic ℚ (value v)
  marked (v : FinitePlace D.Kt) : IsBadK D v → value v ^ (2*D.ℓ) =
    emb D.prime.torsionField v (algebraMap D.F D.Kt D.E.j⁻¹)
  unmarked (v : FinitePlace D.Kt) : ¬IsBadK D v → value v = 1
  base_unit {p : Nat.Primes} (v : FinitePlace D.Kt) (hw : residueChar v = p) :
    ∃ u : ℤ_[p]ˣ, ‖(u : ℤ_[p]) - 1‖ < 1 ∧ value v = D.qroot v * padicEmb hw ((u : ℤ_[p]) : ℚ_[p])

/-- A base-field branch at every marked place suffices. This only asks
where the invariant lies at the marked primes of this datum. -/
theorem finiteThetaRepresentative_of_local_invariants
    (hlocal : ∀ (p : Nat.Primes) (v : FinitePlace D.Kt) (hv : IsBadK D v)
      (hw : residueChar v = p), ∃ J : ℚ_[p], (D.tate.S v hv).t.tateJ = padicEmb hw J) :
    Nonempty (FiniteThetaRepresentative D) := by
  classical
  let prime (v : FinitePlace D.Kt) : Nat.Primes := ⟨residueChar v, residueChar_prime v⟩
  letI (v : FinitePlace D.Kt) : Fact (Nat.Prime (prime v : ℕ)) := ⟨(prime v).property⟩
  have hex (v : FinitePlace D.Kt) : ∃ u : ℤ_[prime v]ˣ,
      let a := D.qroot v * padicEmb (p := (prime v : ℕ)) (w := v) rfl ((u : ℤ_[prime v]) : ℚ_[prime v])
      (IsBadK D v → a ^ (2*D.ℓ) = emb D.prime.torsionField v (algebraMap D.F D.Kt D.E.j⁻¹)) ∧
      (¬IsBadK D v → a = 1) ∧ ‖(u : ℤ_[prime v]) - 1‖ < 1 := by
    by_cases hv : IsBadK D v
    · obtain ⟨J,hj⟩ := hlocal (prime v) v hv rfl
      obtain ⟨u,hnear,hu⟩ := marked_root_base_unit D hv (p := prime v) rfl J hj
      exact ⟨u,fun _ => hu,fun h => (h hv).elim,hnear⟩
    · refine ⟨1,fun h => (hv h).elim,fun _ => ?_, by simp⟩
      simp [InitialThetaData.qroot, qrootOf_of_not D hv]
  choose u hu using hex
  refine ⟨{ value := fun v => D.qroot v * padicEmb (p := (prime v : ℕ)) (w := v) rfl ((u v : ℤ_[prime v]) : ℚ_[prime v])
            marked := fun v => (hu v).1
            unmarked := fun v => (hu v).2.1
            algebraic := ?_
            base_unit := ?_ }⟩
  · intro v
    by_cases hv : IsBadK D v
    · apply IsAlgebraic.of_pow (n := 2*D.ℓ) (Nat.mul_pos (by decide) D.prime.ℓ_prime.pos)
      rw [(hu v).1 hv]
      exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (algebraMap D.F D.Kt D.E.j⁻¹)).algebraMap
    · rw [(hu v).2.1 hv]
      exact isAlgebraic_one
  · intro p v hw
    obtain rfl : p = prime v := Subtype.ext hw.symm
    exact ⟨u v,(hu v).2.2,rfl⟩

/-- Rational moduli give simultaneous algebraic representatives at the
original power, for every finite place of the torsion field. -/
theorem rational_finiteThetaRepresentative (J : ℚ) (hJ : D.E.j = (J : D.F)) :
    Nonempty (FiniteThetaRepresentative D) := by
  apply finiteThetaRepresentative_of_local_invariants D
  intro p v hv hw
  exact ⟨J, by rw [marked_tateJ_eq_global D hv,hJ,map_ratCast,map_ratCast,map_ratCast]⟩

private lemma base_unit_smul_shell {K : Type} [Field K] [NumberField K] {ι : Type}
    [Fintype ι] (p : Nat.Primes) (C : ι → Place K) (u : ℤ_[p]ˣ) :
    algebraMap ℚ_[p] (LocalTheory.Tensor K (.finite p) C) ((u : ℤ_[p]) : ℚ_[p]) •
      LocalTheory.shell K p C = LocalTheory.shell K p C := by
  let L := Submodule.span ℤ_[p] (logShellSet p C)
  have act (v : ℤ_[p]ˣ) (x : LocalTheory.Tensor K (.finite p) C) :
      algebraMap ℚ_[p] (LocalTheory.Tensor K (.finite p) C) ((v : ℤ_[p]) : ℚ_[p]) • x = (v : ℤ_[p]) • x :=
    (Algebra.smul_def ((v : ℤ_[p]) : ℚ_[p]) x).symm
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact Eq.mpr (congrArg (fun z => z ∈ L) (act u y)) (L.smul_mem (u : ℤ_[p]) hy)
  · intro hx
    refine ⟨(↑u⁻¹ : ℤ_[p]) • x, L.smul_mem _ hx,?_⟩
    exact (act u _).trans (smul_inv_smul u x)

/-- In a tensor factor over p, inclusion of a rational p-adic scalar is scalar multiplication. -/
lemma incl_padic_scalar {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (p : Nat.Primes) (C : ι → Place K) (hc : ∀ j, IsOver K p (C j)) (l : ι)
    (w : FinitePlace K) (h : C l = Place.finite w) (hw : residueChar w = p) (x : ℚ_[p]) :
    incl p C l w h (padicEmb hw x) = algebraMap ℚ_[p] _ x := by
  obtain rfl : w = finPart K (C l) := eq_finPart h
  exact incl_padicEmb hc l x

/-- Multiplying a local scalar by a base-ring unit leaves its scaled
tensor log-shell unchanged, at every power. -/
theorem incl_scaled_shell_of_base_unit {K : Type} [Field K] [NumberField K] {ι : Type}
    [Fintype ι] (p : Nat.Primes) (C : ι → Place K) (hc : ∀ j, IsOver K p (C j))
    (l : ι) (w : FinitePlace K) (h : C l = Place.finite w) (hw : residueChar w = p)
    {a b : completionAt K w} (u : ℤ_[p]ˣ) (hab : a = b * padicEmb hw ((u : ℤ_[p]) : ℚ_[p]))
    (m : ℕ) :
    incl p C l w h (a^m) • tensorLogShell p C = incl p C l w h (b^m) • tensorLogShell p C := by
  rw [hab,mul_pow,map_mul,←map_pow,mul_smul,incl_padic_scalar p C hc l w h hw]
  exact congrArg (incl p C l w h (b^m) • ·) (base_unit_smul_shell p C (u^m))

variable {D} (A : FiniteThetaRepresentative D)

/-- The same representatives that preserve the tensor regions match all
prime-to-p Kummer tests. For a nonzero label, the Mahler–Manin input gives
a p-power test that distinguishes this very pair. -/
theorem representative_power_tests (hv : IsBadK D v) (k : ℕ) :
    let a := A.value v ^ k^2
    let x := EtaleTheta.lgpValue D v k
    (∀ m : ℕ, ¬residueChar v ∣ m → ∃ z : completionAt D.Kt v, z^m = a/x) ∧
    (0 < k → (IsAlgebraic ℚ (D.tate.S v hv).t.tateJ →
        Transcendental ℚ ((D.tate.S v hv).t.q : completionAt D.Kt v)) →
      ∃ e : ℕ, 0 < e ∧ ¬∃ z : completionAt D.Kt v, z^(residueChar v ^ e) = a/x) := by
  let p : Nat.Primes := ⟨residueChar v, residueChar_prime v⟩
  haveI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  obtain ⟨u,hu,hA⟩ := A.base_unit (p := p) v rfl
  let φ := padicEmb (p := (p : ℕ)) (w := v) rfl
  have hnear : ‖φ ((u : ℤ_[p]) : ℚ_[p]) - 1‖ < 1 := by
    change ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ < 1 at hu
    have h := ((continuous_padicEmb (p := (p : ℕ)) (w := v) rfl).tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr hu)
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    simpa only [φ,Function.comp_def,map_zero,map_pow,map_sub,map_one] using h
  have hr : A.value v ^ k^2 / EtaleTheta.lgpValue D v k =
      (φ ((u : ℤ_[p]) : ℚ_[p]))^(k^2) := by
    rw [hA,EtaleTheta.lgpValue,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ (D.qroot_ne_zero v))]
  have h := hr.symm ▸ PadicLogVolume.norm_pow_sub_one_lt hnear (k^2)
  dsimp only
  refine ⟨fun m hm => ?_,fun hk hMM => ?_⟩
  · obtain ⟨z,hz,_⟩ := primeToResidue_root_of_principal_unit v hm h
    exact ⟨z,hz⟩
  · apply algebraic_theta_lift_detected_at_residue_power D hv k hk hMM _ ((A.algebraic v).pow _) h
    exact (EtaleTheta.pow_eq_thetaRatio_inv_iff D hv k _).mpr ⟨1,one_pow _,(one_mul _).symm⟩

/-- Every designated scaled tensor log-shell is unchanged as a set, even
before the (Ind2) automorphisms act. -/
theorem representative_scaled_shell (n : ℕ) (i : Fin n) (p : Nat.Primes)
    (c : InitialThetaData.Lab n i → LocalTheory.Fiber D.Fmod (.finite p))
    (l : InitialThetaData.Lab n i) :
    let C := LocalTheory.tuple D.placeSect _ c
    let w := LocalTheory.sectPlace D.placeSect (c l)
    LocalTheory.incl D.Kt p C l w (LocalTheory.tuple_finite D.placeSect c l)
        (A.value w ^ (i.val + 1)^2) • LocalTheory.shell D.Kt p C =
      D.scaleEltAt n i p c l • LocalTheory.shell D.Kt p C := by
  dsimp only
  let C := LocalTheory.tuple D.placeSect _ c
  let w := LocalTheory.sectPlace D.placeSect (c l)
  have hw := LocalTheory.residueChar_sectPlace D.placeSect (c l)
  obtain ⟨u,_,hu⟩ := A.base_unit w hw
  exact incl_scaled_shell_of_base_unit p C (LocalTheory.tuple_isOver D.placeSect p c) l w
    (LocalTheory.tuple_finite D.placeSect c l) hw u hu _

/-- Equality of the actual finite theta-pilot regions for all admissible
positions, simultaneously for the same family of representatives. Taking
the least hull or its log-volume consequently preserves the equality. -/
theorem representative_thetaFiniteOn (n : ℕ) (i : Fin n) (S : Set (InitialThetaData.Lab n i))
    (p : Nat.Primes) (c : InitialThetaData.Lab n i → LocalTheory.Fiber D.Fmod (.finite p)) :
    let C := LocalTheory.tuple D.placeSect _ c
    (⋃ φ ∈ LocalTheory.indAut D.Kt (.finite p) C, φ '' (⋃ l ∈ S,
      LocalTheory.incl D.Kt p C l (LocalTheory.sectPlace D.placeSect (c l))
        (LocalTheory.tuple_finite D.placeSect c l)
        (A.value (LocalTheory.sectPlace D.placeSect (c l)) ^ (i.val+1)^2) •
          LocalTheory.shell D.Kt p C)) = D.thetaFiniteOn n i S p c := by
  dsimp only
  simp_rw [representative_scaled_shell A n i p c]
  rfl

end MochizukiABC
