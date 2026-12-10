import MochizukiABC.ModuliPoleComparison

/-! # Shell contributions from the elliptic points j = 0 and 1728

A good model has unit discriminant. Its two modular invariants force
divisibility by 3 and 2 of the local orders of j and j-1728 respectively.
At a place where j is integral, stable reduction supplies such a model.
-/
namespace MochizukiABC

open Iut NumberField Iut.LocalTheory WeierstrassCurve WithZero
open scoped Classical WithZero Valued

theorem goodReduction_elliptic_orders {F : Type*} [Field F] [NumberField F]
    (E : WeierstrassCurve F) [E.IsElliptic] (u : FinitePlace F) (hg : HasGoodReductionAt E u) :
    (3:ℤ) ∣ log (u.maximalIdeal.valuation F E.j) ∧
    (2:ℤ) ∣ log (u.maximalIdeal.valuation F (E.j-1728)) := by
  obtain ⟨C,hC⟩ := hg
  haveI := hC
  let W := C • E
  have hΔ : ‖((C • E).baseChange (localCompletion u)).Δ‖ = 1 :=
    (valuation_eq_one_iff u _).1 HasGoodReduction.goodReduction
  rw [baseChange_adicCompletion_eq,map_Δ,norm_emb_eq_one_iff] at hΔ
  have h0 : W.Δ ≠ 0 := fun h => by change u.maximalIdeal.valuation F W.Δ = 1 at hΔ; simp [h] at hΔ
  have h1728 : W.j-1728 = W.Δ⁻¹*W.c₆^2 := by
    rw [j_eq_inv_Δ_mul]
    field_simp
    linear_combination -W.c_relation
  rw [← variableChange_j E C]
  change (3:ℤ) ∣ log (u.maximalIdeal.valuation F W.j) ∧
    (2:ℤ) ∣ log (u.maximalIdeal.valuation F (W.j-1728))
  change u.maximalIdeal.valuation F W.Δ = 1 at hΔ
  rw [h1728,j_eq_inv_Δ_mul]
  simp only [map_mul,map_inv₀,map_pow,hΔ,inv_one,one_mul,log_pow,nsmul_eq_mul]
  exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩

/-- Divisibilities transported from any integral moduli place to the chosen
base field. All places of the base field above it have good reduction. -/
theorem integral_moduli_orders (D : InitialThetaData.{0}) (v : FinitePlace D.Fmod)
    (hj : v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1) (u : FinitePlace D.F)
    (hu : FinitePlace.LiesOver u v) :
    (3:ℤ) ∣ (relRamIdx u v:ℤ)*log (v.maximalIdeal.valuation D.Fmod D.jmod) ∧
    (2:ℤ) ∣ (relRamIdx u v:ℤ)*log (v.maximalIdeal.valuation D.Fmod (D.jmod-1728)) := by
  have hg : HasGoodReductionAt D.E u := by
    apply (D.global.stable_reduction u).resolve_right
    exact fun hm => (one_lt_valuation_j_of_mult D.E u hm).not_ge
      ((valuation_algebraMap_le_one_iff hu D.jmod).mpr hj)
  have h := goodReduction_elliptic_orders D.E u hg
  have heq : D.E.j-1728 = algebraMap D.Fmod D.F (D.jmod-1728) := by rw [map_sub,map_ofNat]; rfl
  rw [heq] at h
  change (3:ℤ) ∣ log (u.maximalIdeal.valuation D.F (algebraMap D.Fmod D.F D.jmod)) ∧ _ at h
  simpa only [valuation_algebraMap_eq_pow hu,log_pow,nsmul_eq_mul,relRamIdx] using h

/-- At an integral moduli place the stabilizing field must supply a factor
of three or two when the corresponding invariant order lacks it. -/
theorem integral_moduli_forces_ramification (D : InitialThetaData.{0}) (v : FinitePlace D.Fmod)
    (hj : v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1) (w : FinitePlace D.Kt)
    (hw : FinitePlace.LiesOver w v) :
    (¬ (3:ℤ) ∣ log (v.maximalIdeal.valuation D.Fmod D.jmod) → 3 ∣ ramIdx D.Kt w) ∧
    (¬ (2:ℤ) ∣ log (v.maximalIdeal.valuation D.Fmod (D.jmod-1728)) → 2 ∣ ramIdx D.Kt w) := by
  let u := placeUnder (k := D.F) w
  have hwu : FinitePlace.LiesOver w u := liesOver_placeUnder w
  have huv : FinitePlace.LiesOver u v := by
    haveI : w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal := hw
    haveI : w.maximalIdeal.asIdeal.LiesOver u.maximalIdeal.asIdeal := hwu
    exact Ideal.LiesOver.tower_bot w.maximalIdeal.asIdeal u.maximalIdeal.asIdeal v.maximalIdeal.asIdeal
  have h := integral_moduli_orders D v hj u huv
  rw [ramIdx_eq_mul hwu,ramIdx_eq_mul huv]
  constructor <;> intro hn <;> apply dvd_mul_of_dvd_left _ _ <;> apply dvd_mul_of_dvd_right _ _
  · exact_mod_cast ((show Prime (3:ℤ) by norm_num).dvd_mul.mp h.1).resolve_right hn
  · exact_mod_cast ((show Prime (2:ℤ) by norm_num).dvd_mul.mp h.2).resolve_right hn

/-- Guaranteed local contribution from the two elliptic points at primes
at least five, expressed as a logarithm radius before multiplying by log p. -/
noncomputable def ellipticPointRadius (D : InitialThetaData.{0}) (v : FinitePlace D.Fmod) : ℝ :=
  if 5 ≤ residueChar v ∧ v.maximalIdeal.valuation D.Fmod D.jmod ≤ 1 then
    if ¬ (3:ℤ) ∣ log (v.maximalIdeal.valuation D.Fmod D.jmod) then 2/3 else
    if ¬ (2:ℤ) ∣ log (v.maximalIdeal.valuation D.Fmod (D.jmod-1728)) then 1/2 else 0
  else 0

theorem ellipticPointRadius_le_shell (D : InitialThetaData.{0}) (p : Nat.Primes)
    (v : FinitePlace D.Fmod) (hp : residueChar v = p) (w : FinitePlace D.Kt)
    (hw : FinitePlace.LiesOver w v) : ellipticPointRadius D v ≤ LocalConstruct.logShellRadius w p := by
  have hwp := (residueChar_eq_of_liesOver hw).trans hp
  have h0 := logShellRadius_nonneg hwp
  unfold ellipticPointRadius
  split_ifs with h h3 h2
  · exact h0
  · have hd := (integral_moduli_forces_ramification D v h.2 w hw).2 h2
    have hp5 : 5 ≤ (p:ℕ) := hp ▸ h.1
    have hno (i : ℕ) : (p:ℕ)^i*((p:ℕ)-1) ≠ 2 := by
      have := Nat.le_mul_of_pos_left ((p:ℕ)-1) (pow_pos p.2.pos i); omega
    have hh := logShellRadius_ge_of_subindex w hwp (by decide : 0 < 2) hd hno 0
    norm_num [show (p:ℕ) ≠ 2 by omega] at hh
    linarith
  · have hd := (integral_moduli_forces_ramification D v h.2 w hw).1 h3
    have hp5 : 5 ≤ (p:ℕ) := hp ▸ h.1
    have hno (i : ℕ) : (p:ℕ)^i*((p:ℕ)-1) ≠ 3 := by
      have := Nat.le_mul_of_pos_left ((p:ℕ)-1) (pow_pos p.2.pos i); omega
    have hh := logShellRadius_ge_of_subindex w hwp (by decide : 0 < 3) hd hno 0
    norm_num [show (p:ℕ) ≠ 2 by omega] at hh
    linarith
  · exact h0

/-- A prime's guaranteed shell mass using its fibers over 0, 1728 and ∞
on the j-line. The larger bound is taken at each individual place. -/
noncomputable def threePointShellBound (D : InitialThetaData.{0}) (p : Nat.Primes)
    (j : FinitePlace D.Fmod → ℕ) : ℝ :=
  ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v *
    (max (poleRadiusTerm D p (fiberPlace D.Fmod v) (j (fiberPlace D.Fmod v)))
      (ellipticPointRadius D (fiberPlace D.Fmod v)) * Real.log p)

theorem primeShellMass_ge_threePoint (D : InitialThetaData.{0}) (p : Nat.Primes)
    (ho : (p:ℕ) ≠ 2) (j : FinitePlace D.Fmod → ℕ) :
    threePointShellBound D p j ≤ primeShellMass D p := by
  apply Finset.sum_le_sum
  intro v _
  let u := fiberPlace D.Fmod v
  let w := sectPlace D.placeSect v
  have hw : FinitePlace.LiesOver w u := D.V.sectFin_liesOver u
  have hu := residueChar_fiberPlace D.Fmod v
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (max_le
    (poleRadiusTerm_le_shell D p ho u hu w hw _) (ellipticPointRadius_le_shell D p u hu w hw))
    (Real.log_natCast_nonneg _)) (weight_pos _ _ _).le

/-- A sufficient comparison depending only on the moduli field, its
j-invariant, ℓ, the finite set T and the chosen integral exponents. -/
theorem recovery_of_threePoint_bounds (D : InitialThetaData.{0}) (T : Finset Nat.Primes)
    (ho : ∀ p ∈ T, (p:ℕ) ≠ 2)
    (cover : ∀ v : FinitePlace D.Fmod, 0 < moduliPoleOrder D v → residueChar v ≠ 2 →
      (⟨residueChar v,residueChar_prime v⟩ : Nat.Primes) ∈ T)
    (j : FinitePlace D.Fmod → ℕ)
    (h : ((D.ℓ:ℝ)+1)*((∑ p ∈ T, moduliPrimeCost D p)/2) ≤
      3*((D.ℓ:ℝ)+5)*(Real.log 3+∑ p ∈ T, threePointShellBound D p j)+3*((D.ℓ:ℝ)+1)/2*Real.log 2) :
    0 < D.rhsData.rhs - WallEquiv.gap D ∧ SimultaneousInputVolume D :=
  recovery_of_moduli_shell_lower D T cover _ (fun p hp => primeShellMass_ge_threePoint D p (ho p hp) j) h

end MochizukiABC
