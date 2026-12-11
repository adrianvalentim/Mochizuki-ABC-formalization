import MochizukiABC.GaloisPilotTransport
import MochizukiABC.CanonicalInput

/-! Finite information for comparing multiplied local log-shells. The modulus
depends on the target lattice alone. It works simultaneously on all source
elements, even for comparisons that do not preserve field multiplication. -/

namespace MochizukiABC

open Iut Iut.Reconstruction PadicField
open scoped Pointwise Valued WithZero Topology
noncomputable section

section Reduction
variable {E L : Type*} [AddCommGroup E] [AddCommGroup L]

/-- The additive lattice modulo its multiples by a natural number. -/
abbrev LatticeQuotient (W : AddSubgroup E) (n : ℕ) :=
  W ⧸ (nsmulAddMonoidHom (α := W) n).range

/-- Reduction of a comparison taking the source lattice into the target. -/
def latticeComparisonMod (A : E →+ L) (W : AddSubgroup E) (B : AddSubgroup L)
    (h : ∀ x ∈ W, A x ∈ B) (n : ℕ) : LatticeQuotient W n →+ LatticeQuotient B n :=
  let f := (A.comp W.subtype).codRestrict B (fun x => h x x.2)
  QuotientAddGroup.map _ _ f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_nsmul f n x).symm⟩)

/-- Image in the finite quotient of the part of a set lying in the lattice. -/
def latticeResidues (W : AddSubgroup E) (n : ℕ) (S : Set E) : Set (LatticeQuotient W n) :=
  (fun z : W => (z : LatticeQuotient W n)) '' (Subtype.val ⁻¹' S)

private theorem difference_of_reduction {A G : E →+ L} {W : AddSubgroup E} {B : AddSubgroup L}
    {hA : ∀ x ∈ W, A x ∈ B} {hG : ∀ x ∈ W, G x ∈ B} {n : ℕ}
    (he : latticeComparisonMod A W B hA n = latticeComparisonMod G W B hG n)
    {x : E} (hx : x ∈ W) : ∃ t ∈ B, A x - G x = n • t := by
  let z : W := ⟨x,hx⟩
  have h := DFunLike.congr_fun he (z : LatticeQuotient W n)
  change ((⟨A x,hA x hx⟩ : B) : LatticeQuotient B n) = ((⟨G x,hG x hx⟩ : B) : LatticeQuotient B n) at h
  obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
  exact ⟨t,t.2, (congrArg (fun a : B => (a:L)) ht).symm⟩

/-- Two endomorphisms of a lattice commute on its quotient W/nW
precisely when their commutator on lattice representatives lands in nW. -/
theorem latticeComparisonMod_commute_iff (W : AddSubgroup E) (F T : E →+ E)
    (hF : ∀ x ∈ W, F x ∈ W) (hT : ∀ x ∈ W, T x ∈ W) (n : ℕ) :
    (latticeComparisonMod F W W hF n).comp (latticeComparisonMod T W W hT n) =
      (latticeComparisonMod T W W hT n).comp (latticeComparisonMod F W W hF n) ↔
    ∀ x ∈ W, ∃ y ∈ W, F (T x) - T (F x) = n • y := by
  have test (x : W) :
      ((⟨F (T x), hF _ (hT _ x.2)⟩ : W) : LatticeQuotient W n) =
        ((⟨T (F x), hT _ (hF _ x.2)⟩ : W) : LatticeQuotient W n) ↔
      ∃ y ∈ W, F (T x) - T (F x) = n • y := by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, y.2, (congrArg (fun a : W => (a:E)) hy).symm⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨⟨y, hy⟩, Subtype.ext he.symm⟩
  constructor
  · intro he x hx
    exact (test ⟨x,hx⟩).mp (DFunLike.congr_fun he ((⟨x,hx⟩ : W) : LatticeQuotient W n))
  · intro he
    apply AddMonoidHom.ext
    intro a
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact (test x).mpr (he _ x.2)
end Reduction

section Norm
variable {E L : Type*} [Field E] [CharZero E] [NormedField L] [CharZero L] [IsUltrametricDist L]

omit [CharZero L] [IsUltrametricDist L] in
private theorem normalize_norm (p : ℕ) (hp : 0 < ‖(p:L)‖) (hp' : ‖(p:L)‖ < 1)
    {C : ℝ} (hC : 0 < C) {z : L} (hz : z ≠ 0) :
    ∃ k : ℤ, ‖(p:L)‖ * C < ‖(p:L)^k * z‖ ∧ ‖(p:L)^k * z‖ ≤ C := by
  let b := ‖(p:L)‖⁻¹
  have hb : 1 < b := (one_lt_inv₀ hp).mpr hp'
  obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow (div_pos hC (norm_pos_iff.mpr hz)) hb
  refine ⟨-k,?_⟩
  have h : ‖(p:L)^(-k) * z‖ = b^k * ‖z‖ := by simp [norm_mul,norm_zpow,b]
  rw [h]
  have h1 := (le_div_iff₀ (norm_pos_iff.mpr hz)).mp hlo
  have h2 := (div_lt_iff₀ (norm_pos_iff.mpr hz)).mp hhi
  rw [zpow_add_one₀ (ne_of_gt (zero_lt_one.trans hb))] at h2
  have hb' : ‖(p:L)‖ * b = 1 := mul_inv_cancel₀ hp.ne'
  refine ⟨?_,h1⟩
  calc
    _ < ‖(p:L)‖ * (b^k * b * ‖z‖) := mul_lt_mul_of_pos_left h2 hp
    _ = (‖(p:L)‖ * b) * (b^k * ‖z‖) := by ring
    _ = _ := by rw [hb',one_mul]

omit [IsUltrametricDist L] in
private theorem compare_primeScale (T : E ≃+ L) (p : ℕ) (k : ℤ) (x : E) :
    T ((p:E)^k * x) = (p:L)^k * T x := by
  simpa only [Rat.smul_def,Rat.cast_zpow,Rat.cast_natCast] using map_rat_smul T ((p:ℚ)^k) x

/-- If the target lattice contains a ball of radius C and p^N times the
lattice lies in the concentric ball of radius |p| C, agreement on the
quotient by p^N gives equal target norms on the entire source field. -/
theorem norm_eq_of_latticeComparisonMod {p N : ℕ} (hp : 0 < ‖(p:L)‖) (hp' : ‖(p:L)‖ < 1)
    (W : AddSubgroup E) (B : AddSubgroup L) {C : ℝ} (hC : 0 < C)
    (hin : ∀ z : L, ‖z‖ ≤ C → z ∈ B) (hout : ∀ t ∈ B, ‖((p:L)^N) * t‖ ≤ ‖(p:L)‖ * C)
    (F G : E ≃+ L) (hF : F '' (W : Set E) = B) (hG : G '' (W : Set E) = B)
    (he : latticeComparisonMod F.toAddMonoidHom W B (fun x hx => hF.le ⟨x,hx,rfl⟩) (p^N) =
      latticeComparisonMod G.toAddMonoidHom W B (fun x hx => hG.le ⟨x,hx,rfl⟩) (p^N))
    (x : E) : ‖F x‖ = ‖G x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k,hlo,hhi⟩ := normalize_norm p hp hp' hC (F.map_ne_zero_iff.mpr hx)
  let y := (p:E)^k * x
  have hy : y ∈ W := by
    obtain ⟨z,hz,he⟩ := hF.ge (hin _ hhi)
    have hzy : z = y := F.injective (he.trans (compare_primeScale F p k x).symm)
    rwa [← hzy]
  obtain ⟨t,ht,hd⟩ := difference_of_reduction he hy
  change F y - G y = (p^N) • t at hd
  rw [nsmul_eq_mul,Nat.cast_pow] at hd
  have hlt : ‖F y - G y‖ < ‖F y‖ := (hd ▸ hout t ht).trans_lt ((compare_primeScale F p k x).symm ▸ hlo)
  have hv : ‖F y‖ = ‖G y‖ := by
    have h₁ := IsUltrametricDist.norm_add_le_max (F y - G y) (G y)
    rw [sub_add_cancel] at h₁
    have h₂ := IsUltrametricDist.norm_add_le_max (-(F y - G y)) (F y)
    rw [neg_sub,sub_add_cancel,norm_sub_rev,max_eq_right hlt.le] at h₂
    exact le_antisymm ((le_max_iff.mp h₁).resolve_left hlt.not_ge) h₂
  rw [show y = _ from rfl, compare_primeScale F, compare_primeScale G,norm_mul,norm_mul] at hv
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr (zpow_ne_zero _ (norm_pos_iff.mp hp))) hv
end Norm

section Local
variable {p : ℕ} [hp : Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
  [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] L]
  [Valued K ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)]
  [Valued L ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation L ℤᵐ⁰)]
  [CompleteSpace K] [CharZero K] [CompleteSpace L] [CharZero L]

abbrev comparisonShell (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [Valued K ℤᵐ⁰] [Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰)] [CompleteSpace K] [CharZero K] : AddSubgroup K :=
  logShellSub (Fact.out : p.Prime) (norm_p_lt_one_auto (p := p) (k := K))

/-- Compactness of the local log-shell makes every prime-power reduction finite. -/
theorem finite_latticeQuotient_shell [ProperSpace K] (N : ℕ) :
    Finite (LatticeQuotient (comparisonShell p K) (p^N)) := by
  let W := comparisonShell p K
  have hW : (W : Set K) = logShell K p := coe_logShellSub _ _
  have hop : IsOpen (W : Set K) := AddSubgroup.isOpen_mono (integersSub_le _ _) isOpen_integersSub
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded
    (AddSubgroup.isClosed_of_isOpen W hop) (hW ▸ logShell_isBounded hp.out (norm_p_lt_one_auto (p := p))))
  let q := p^N
  have hq : (q:K) ≠ 0 := by exact_mod_cast pow_ne_zero N hp.out.ne_zero
  have him : ((nsmulAddMonoidHom (α := W) q).range : Set W) =
      Subtype.val ⁻¹' ((fun z : K => (q:K)*z) '' (W:Set K)) := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t,t.2,(nsmul_eq_mul q (t:K)).symm⟩
    · rintro ⟨t,ht,he⟩
      exact ⟨⟨t,ht⟩,Subtype.ext ((nsmul_eq_mul q t).trans he)⟩
  exact AddSubgroup.quotient_finite_of_isOpen _ (him ▸ (((Homeomorph.mulLeft₀ (q:K) hq).isOpenMap _ hop).preimage continuous_subtype_val))

variable {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra L Ω']
  [Algebra ℚ_[p] Ω] [Algebra ℚ_[p] Ω'] [IsScalarTower ℚ_[p] K Ω] [IsScalarTower ℚ_[p] L Ω']
  [IsAlgClosed Ω] [IsAlgClosed Ω'] [IsGalois K Ω] [IsGalois L Ω']
  [Algebra.IsAlgebraic ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω']
local notation "Iso" => ((Ω ≃ₐ[K] Ω) ≃ₜ* (Ω' ≃ₐ[L] Ω'))

private theorem comparisonShell_image (φ : Iso) :
    localGalLogMap (p := p) φ '' (comparisonShell p K : Set K) = (comparisonShell p L : Set L) := by
  simpa only [comparisonShell,coe_logShellSub] using localGalLogMap_shell (p := p) φ

/-- The action supplied by an isomorphism of absolute local Galois groups on
the logarithmic lattice modulo a specified power of the residue prime. -/
def localGalComparisonMod (φ : Iso) (N : ℕ) :
    LatticeQuotient (comparisonShell p K) (p^N) →+ LatticeQuotient (comparisonShell p L) (p^N) :=
  latticeComparisonMod (localGalLogMap (p := p) φ).toAddMonoidHom _ _
    (fun z hz => (comparisonShell_image (p := p) φ).le ⟨z,hz,rfl⟩) _

/-- One precision works on every source element and every pair of actual
Galois comparisons to the target. No bound on ramification is required. -/
theorem localGalComparisonMod_determines_norm :
    ∃ N : ℕ, ∀ (φ ψ : Iso), localGalComparisonMod (p := p) φ N = localGalComparisonMod ψ N →
      ∀ z : K, ‖localGalLogMap (p := p) φ z‖ = ‖localGalLogMap (p := p) ψ z‖ := by
  have hpk := norm_p_lt_one_auto (p := p) (k := L)
  have hp0 : 0 < ‖(p:L)‖ := norm_pos_iff.mpr (by exact_mod_cast hp.out.ne_zero)
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (logShell_isBounded hp.out hpk)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (div_pos hp0 (by positivity : 0 < |C|+1)) hpk
  refine ⟨N,fun φ ψ he => norm_eq_of_latticeComparisonMod (N := N) hp0 hpk (comparisonShell p K) (comparisonShell p L) zero_lt_one ?_ ?_
    (localGalLogMap (p := p) φ) (localGalLogMap (p := p) ψ)
    (comparisonShell_image φ) (comparisonShell_image ψ) he⟩
  · intro z hz
    apply integersSub_le hp.out hpk
    simpa [integersSub] using hz
  · intro t ht
    have ht' : t ∈ logShell L p := (coe_logShellSub hp.out hpk).le ht
    rw [norm_mul,norm_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left ((hC t ht').trans ((le_abs_self C).trans (by linarith))) (by positivity)).trans
      ((lt_div_iff₀ (by positivity)).mp hN).le

/-- When the target shell is a ball, a single residue digit suffices. -/
theorem localGalComparisonMod_one_of_ball {C : ℝ} (hC : 0 < C)
    (hb : logShell L p = Metric.closedBall 0 C) (φ ψ : Iso)
    (he : localGalComparisonMod (p := p) φ 1 = localGalComparisonMod ψ 1) (z : K) :
    ‖localGalLogMap (p := p) φ z‖ = ‖localGalLogMap (p := p) ψ z‖ := by
  have hb' (y : L) : y ∈ comparisonShell p L ↔ ‖y‖ ≤ C := by
    change y ∈ (comparisonShell p L : Set L) ↔ _
    rw [comparisonShell,coe_logShellSub,hb,Metric.mem_closedBall,dist_zero_right]
  exact norm_eq_of_latticeComparisonMod (p := p) (N := 1)
    (norm_pos_iff.mpr (by exact_mod_cast hp.out.ne_zero)) (norm_p_lt_one_auto (p := p)) _ _ hC
    (fun y => (hb' y).2) (fun y hy => by rw [pow_one,norm_mul]; exact mul_le_mul_of_nonneg_left ((hb' y).mp hy) (norm_nonneg _))
    _ _ (comparisonShell_image φ) (comparisonShell_image ψ) he z

/-- IUT IV, Proposition 1.2(i), gives a precision bound in terms of the
target ramification index. At moderate ramification its two exponents sum
to zero. -/
theorem localGalComparisonMod_of_ramification {e N : ℕ} (he : 0 < e)
    (hdisc : ∀ x : L, ‖x‖ < 1 → ‖x‖ ≤ ‖(p:L)‖ ^ ((e:ℝ)⁻¹))
    (hN : 1 + (logLatticeA p e + logLatticeB p e) ≤ (N:ℝ))
    (φ ψ : Iso) (heq : localGalComparisonMod (p := p) φ N = localGalComparisonMod ψ N)
    (z : K) : ‖localGalLogMap (p := p) φ z‖ = ‖localGalLogMap (p := p) ψ z‖ := by
  let q := ‖(p:L)‖
  let d := ‖2*(p:L)‖
  let A := logLatticeA p e
  let B := logLatticeB p e
  have hq : 0 < q := norm_pos_iff.mpr (by exact_mod_cast hp.out.ne_zero)
  have hq' : q < 1 := norm_p_lt_one_auto (p := p)
  have hd : 0 < d := norm_pos_iff.mpr (mul_ne_zero two_ne_zero (by exact_mod_cast hp.out.ne_zero))
  refine norm_eq_of_latticeComparisonMod (N := N) hq hq' (comparisonShell p K) (comparisonShell p L)
    (div_pos (Real.rpow_pos_of_pos hq A) hd) ?_ ?_ _ _ (comparisonShell_image φ) (comparisonShell_image ψ) heq z
  · intro y hy
    apply (coe_logShellSub hp.out hq').ge
    have ht := mem_logShell_of_norm_le hp.out hq' he (y := (2*(p:L))*y) (by
      rw [norm_mul]
      exact (mul_comm d ‖y‖).le.trans ((le_div_iff₀ hd).mp hy))
    rwa [inv_mul_cancel_left₀ (norm_pos_iff.mp hd)] at ht
  · intro t ht
    have h := norm_le_of_mem_logShell hp.out hq' he hdisc ((coe_logShellSub hp.out hq').le ht)
    have hexp : q ^ (N:ℝ) * q ^ (-B) ≤ q * q ^ A := by
      calc
        _ = q ^ ((N:ℝ) - B) := (Real.rpow_add hq _ _).symm
        _ ≤ q ^ (1 + A) := Real.rpow_le_rpow_of_exponent_ge hq hq'.le (by dsimp [A,B]; linarith)
        _ = q * q ^ A := by rw [Real.rpow_add hq,Real.rpow_one]
    rw [norm_mul,norm_pow,mul_div_assoc',le_div_iff₀ hd]
    calc
      _ = q^N * (d * ‖t‖) := by dsimp [q,d]; ring
      _ ≤ q^N * q^(-B) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ q * q^A := by exact_mod_cast hexp

/-- One digit suffices at all moderately ramified targets. -/
theorem localGalComparisonMod_moderate {e : ℕ} (he : 0 < e) (he' : e ≤ p-2)
    (hdisc : ∀ x : L, ‖x‖ < 1 → ‖x‖ ≤ ‖(p:L)‖ ^ ((e:ℝ)⁻¹))
    (φ ψ : Iso) (heq : localGalComparisonMod (p := p) φ 1 = localGalComparisonMod ψ 1)
    (z : K) : ‖localGalLogMap (p := p) φ z‖ = ‖localGalLogMap (p := p) ψ z‖ :=
  localGalComparisonMod_of_ramification he hdisc (by rw [logLatticeA_add_B_eq_zero (by omega) he he']; norm_num) φ ψ heq z

/-- Four ternary digits suffice for the marked completion with p = 3, e = 14. -/
theorem markedThree_comparison_precision : 1 + (logLatticeA 3 14 + logLatticeB 3 14) ≤ 4 := by
  have h : Real.log 21 / Real.log 3 < 3 := by
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    have ht := Real.log_lt_log (by norm_num : (0:ℝ) < 21) (by norm_num : (21:ℝ) < 3^3)
    rw [Real.log_pow] at ht
    exact_mod_cast ht
  have hf : ⌊Real.log 21 / Real.log 3⌋ < 3 := Int.floor_lt.mpr (by exact_mod_cast h)
  have hh : (⌊Real.log 21 / Real.log 3⌋ : ℝ) ≤ 2 := by exact_mod_cast (show ⌊Real.log 21 / Real.log 3⌋ ≤ 2 by omega)
  norm_num [logLatticeA,logLatticeB] at *
  linarith

omit [CompleteSpace L] [CharZero L] in
private theorem span_le_of_equal_norm {X : Type*} {f g : X → L} (hfg : ∀ z, ‖f z‖ = ‖g z‖) (S : Set X) :
    Submodule.span (𝒪 p L) (f '' S) ≤ Submodule.span (𝒪 p L) (g '' S) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  by_cases hgz : g z = 0
  · have hfz : f z = 0 := norm_eq_zero.mp (by rw [hfg,hgz,norm_zero])
    rw [hfz]; exact Submodule.zero_mem _
  let u : 𝒪 p L := Integers.mk (f z / g z) ((hball_auto (p := p) _).mp (by simp [norm_div,hfg,hgz]))
  have h := (Submodule.span (𝒪 p L) (g '' S)).smul_mem u (Submodule.subset_span (Set.mem_image_of_mem g hz))
  change f z / g z * g z ∈ _ at h
  rwa [div_mul_cancel₀ _ hgz] at h

/-- Exact test for the pooled hull against a target ideal containing
the precision kernel. The common source subset is scaled into its shell.
All comparisons on the right act on finite groups for local fields. -/
theorem localGal_span_le_iff_residues {ι : Type*} (φ : ι → Iso) (N : ℕ) {S : Set K}
    (hS : S ⊆ (comparisonShell p K : Set K)) (H : Submodule (𝒪 p L) L)
    (hH : ∀ t ∈ comparisonShell p L, (p^N) • t ∈ H) :
    Submodule.span (𝒪 p L) (⋃ i, localGalLogMap (p := p) (φ i) '' S) ≤ H ↔
      ∀ i, localGalComparisonMod (p := p) (φ i) N '' latticeResidues (comparisonShell p K) (p^N) S ⊆
        latticeResidues (comparisonShell p L) (p^N) (H : Set L) := by
  rw [Submodule.span_le,Set.iUnion_subset_iff]
  have hmem (i) (x : comparisonShell p K) : localGalLogMap (p := p) (φ i) x ∈ comparisonShell p L :=
    (comparisonShell_image (φ i)).le ⟨x,x.2,rfl⟩
  constructor
  · rintro h i _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨_,hmem i x⟩,h i ⟨x,hx,rfl⟩,rfl⟩
  · rintro h i _ ⟨x,hx,rfl⟩
    let y : comparisonShell p K := ⟨x,hS hx⟩
    let t : comparisonShell p L := ⟨_,hmem i y⟩
    obtain ⟨v,hv,he⟩ := h i (Set.mem_image_of_mem _ (show (y : LatticeQuotient (comparisonShell p K) (p^N)) ∈
      latticeResidues (comparisonShell p K) (p^N) S from ⟨y,hx,rfl⟩))
    change (v : LatticeQuotient (comparisonShell p L) (p^N)) = (t : LatticeQuotient (comparisonShell p L) (p^N)) at he
    obtain ⟨u,hu⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he.symm
    have hd : (t:L) - (v:L) = (p^N) • (u:L) := (congrArg (fun b : comparisonShell p L => (b:L)) hu).symm
    exact (H.sub_mem_iff_left hv).mp (hd ▸ hH _ u.2)

/-- For any prescribed family one finite subfamily gives the exact target
integral hull for every source subset simultaneously. Representatives are
chosen among the allowed comparisons, even when that family is empty. -/
theorem exists_finite_localGal_hull_family [ProperSpace K] [ProperSpace L]
    {ι : Type*} (φ : ι → Iso) :
    ∃ s : Finset ι, ∀ S : Set K,
      Submodule.span (𝒪 p L) (⋃ i, localGalLogMap (p := p) (φ i) '' S) =
        Submodule.span (𝒪 p L) (⋃ i ∈ s, localGalLogMap (p := p) (φ i) '' S) := by
  classical
  obtain ⟨N,hN⟩ := localGalComparisonMod_determines_norm (p := p) (K := K) (L := L) (Ω := Ω) (Ω' := Ω')
  let R (i : ι) := (localGalComparisonMod (p := p) (φ i) N : LatticeQuotient (comparisonShell p K) (p^N) → _)
  haveI := finite_latticeQuotient_shell (p := p) (K := K) N
  haveI := finite_latticeQuotient_shell (p := p) (K := L) N
  let image := Set.range R
  let rep (a : image) := a.2.choose
  letI : Fintype image := Fintype.ofFinite _
  let s := Finset.univ.image rep
  refine ⟨s,fun S => le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)⟩
  · apply Set.iUnion_subset
    intro i
    let a : image := ⟨R i, i,rfl⟩
    have hr : R (rep a) = R i := a.2.choose_spec
    have hm := span_le_of_equal_norm (p := p) (hN (φ i) (φ (rep a)) (DFunLike.coe_injective hr.symm)) S
    have hs : rep a ∈ s := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
    exact fun z hz => Submodule.span_mono (Set.subset_iUnion₂_of_subset (rep a) hs subset_rfl) (hm (Submodule.subset_span hz))
  · exact Set.iUnion_subset fun i => Set.iUnion_subset fun _ => Set.subset_iUnion (fun j => localGalLogMap (p := p) (φ j) '' S) i

end Local

section Tensor
open Iut.LocalConstruct NumberField
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : Nat.Primes}
    {C : ι → Place F} (hc : ∀ j, IsOver F p (C j))
    (w : ι → FinitePlace F) (hw : ∀ j, C j = .finite (w j))

include hc

/-- Pointwise agreement of the factor norms gives equality of the actual
target tensor hull for jointly indexed pure samples, with arbitrary
correlations and with any number of components in the tensor algebra. -/
theorem correlated_tensorHull_of_equal_norm {J : Type*}
    (x y : J → ∀ j, (completionAt F (w j))ˣ)
    (hxy : ∀ t j, ‖(x t j : completionAt F (w j))‖ = ‖(y t j : completionAt F (w j))‖) :
    let g (a : ∀ j, (completionAt F (w j))ˣ) := ∏ j, incl p C j _ (hw j) (a j)
    LocalTheory.leastHull (.finite p) C (Set.range fun t => g (x t)) =
    LocalTheory.leastHull (.finite p) C (Set.range fun t => g (y t)) := by
  intro g
  let O := integral p C
  have move {a b : Tensor F (.finite p) C} (hab : a ∈ b • O) : a • O ⊆ b • O := by
    obtain ⟨u,hu,he⟩ := hab
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨u*v,mul_mem_integral p C hu hv, by change b*(u*v) = a*v; rw [← mul_assoc]; exact congrArg (· * v) he⟩
  have equ (t : J) : g (x t) • O = g (y t) • O := by
    apply Set.Subset.antisymm <;> apply (pureIdeal_subset_iff hc w hw _ _ (fun _ => Units.ne_zero _) (fun _ => Units.ne_zero _)).mpr <;>
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by simp only [ordp,hxy t j])
  have cov (b : Tensor F (.finite p) C) : (Set.range fun t => g (x t)) ⊆ b • O ↔
      (Set.range fun t => g (y t)) ⊆ b • O := by
    have own (a : Tensor F (.finite p) C) : a ∈ a • O := ⟨1,LocalTheory.one_mem_integral F (.finite p) C,mul_one _⟩
    constructor
    · rintro h _ ⟨t,rfl⟩
      exact move (h ⟨t,rfl⟩) ((equ t).ge (own _))
    · rintro h _ ⟨t,rfl⟩
      exact move (h ⟨t,rfl⟩) ((equ t).le (own _))
  ext z
  simp only [LocalTheory.leastHull,Set.mem_iInter]
  exact ⟨fun h b hb hcov => h b hb ((cov b).mpr hcov),fun h b hb hcov => h b hb ((cov b).mp hcov)⟩

end Tensor
end
end MochizukiABC
