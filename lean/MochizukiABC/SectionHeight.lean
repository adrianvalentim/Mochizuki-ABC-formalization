import MochizukiABC.LocalPilotComparison
import MochizukiABC.RationalPilotSection

/-! # The height of an arithmetic section

With the chosen representatives, the negative part of a comparison divisor
gives the exact asymptotic height cost whenever its degree is positive.
Mathlib's field-relative logarithmic height and the degree here both
include the factor [K : ℚ].
-/
namespace MochizukiABC

open Iut Iut.Arakelov Iut.Frobenioid Iut.Tripod NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

private theorem degree_mono {X Y : ArithDiv K} (h : X ≤ Y) :
    degArith K X ≤ degArith K Y := by
  have he : Y-X ∈ effCone K := sub_nonneg.mpr h
  simpa only [map_sub, sub_nonneg] using degArith_nonneg he

private theorem principal_degree (a : Kˣ) :
    degArith K (classicalPrincipal K (Additive.ofMul a)) = 0 := by
  change degArith K (castDiv K (divZ K (Additive.ofMul a))) = 0
  rw [castDiv_divZ]
  exact degArith_ratFun (divOf_mem _)

/-- The field-relative Weil height equals the degree of the positive
part of the principal arithmetic divisor. -/
theorem degree_principal_posPart (a : Kˣ) :
    degArith K (classicalPrincipal K (Additive.ofMul a))⁺ = Height.logHeight₁ (a:K) := by
  let P := classicalPrincipal K (Additive.ofMul a)
  have hdiff := congrArg (degArith K) (posPart_sub_negPart P)
  rw [map_sub, show degArith K P = 0 from principal_degree a] at hdiff
  change degArith K P⁺ = _
  rw [sub_eq_zero.mp hdiff, degArith_apply, logHeight₁_eq_infHeight_add_finHeight, add_comm (infHeight _)]
  congr 1
  · have hf (w : FinitePlace K) :
        P⁻.1 w * Real.log (primeNorm w) = Real.posLog (w (a:K)) := by
      change (-P.1 ⊔ 0) w * _ = _
      rw [Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]
      have ho : P.1 w = (ordZ a w : ℝ) := castDiv_fst _ _
      rw [ho, ordZ_apply, GlobalRealified.ord_principal_eq, Int.cast_neg, neg_neg,
        posLog_apply_eq w a.ne_zero, primeNorm, absNorm_eq_pow_residueChar, Nat.cast_pow,
        Real.log_pow, finWeight]
      change max _ 0 * _ = _ * max 0 _
      rw [max_comm, mul_comm]
    rw [finHeight, finsum_eq_sum_of_support_subset _ (s := P⁻.1.support) (fun w hw => by
      contrapose! hw
      rw [Function.notMem_support, ← hf w, Finsupp.notMem_support_iff.mp hw, zero_mul])]
    exact Finset.sum_congr rfl fun w _ => hf w
  · apply Finset.sum_congr rfl
    intro v _
    change _ * max (-(-Real.log (v (a:K)))) 0 = _ * Real.posLog _
    rw [neg_neg, Real.posLog_apply, max_comm]

private theorem nsmul_negPart (X : ArithDiv K) (n : ℕ) : (n • X)⁻ = n • X⁻ := by
  refine Prod.ext (Finsupp.ext fun w => ?_) (funext fun v => ?_)
  · change (-(n • X.1) ⊔ 0) w = n • ((-X.1 ⊔ 0) w)
    simp [nsmul_eq_mul, ← mul_neg, mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]
  · change max (-(n • X.2 v)) 0 = n • max (-X.2 v) 0
    simp [nsmul_eq_mul, ← mul_neg, mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]

/-- Every effective section pays for the negative part at all places. -/
theorem section_height_lower (X : ArithDiv K) (n : ℕ) (a : Kˣ)
    (ha : n • X + classicalPrincipal K (Additive.ofMul a) ∈ effCone K) :
    (n:ℝ) * degArith K X⁻ ≤ Height.logHeight₁ (a:K) := by
  have h : -(n • X) ≤ classicalPrincipal K (Additive.ofMul a) := by
    apply neg_le_iff_add_nonneg.mpr
    rw [add_comm]; exact ha
  have hb := degree_mono (sup_le_sup_right h 0)
  change degArith K (n • X)⁻ ≤ degArith K (classicalPrincipal K (Additive.ofMul a))⁺ at hb
  simpa only [nsmul_negPart, map_nsmul, nsmul_eq_mul, degree_principal_posPart] using hb

/-- For positive degree the lower bound is sharp on all sufficiently large
powers, with an arbitrarily small allowance in height per power. -/
theorem eventually_section_height_upper (X : ArithDiv K) (hx : 0 < degArith K X)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : Kˣ,
      n • X + classicalPrincipal K (Additive.ofMul a) ∈ effCone K ∧
      Height.logHeight₁ (a:K) ≤ n * (degArith K X⁻ + η) := by
  let S := degArith K X⁺
  let B := degArith K X⁻
  have hB : 0 ≤ B := degArith_nonneg (negPart_nonneg X)
  have hX : S-B = degArith K X := by rw [← map_sub, posPart_sub_negPart]
  have hS : 0 < S := by linarith
  let δ := min η (degArith K X)
  have hδ : 0 < δ := lt_min hη hx
  let r := (B+δ)/S
  have hr : 0 ≤ r := div_nonneg (add_nonneg hB hδ.le) hS.le
  have hr' : r ≤ 1 := (div_le_one hS).mpr (by linarith only [hX, min_le_right η (degArith K X)])
  let Y := r • X⁺ - X⁻
  have hY : degArith K Y = δ := by
    change degArith K (r • X⁺ - X⁻) = _
    rw [map_sub, map_smul, smul_eq_mul]
    change (B+δ)/S*S-B = δ
    rw [div_mul_cancel₀ _ hS.ne']; ring
  have hle : Y ≤ X := by
    calc
      Y ≤ X⁺ - X⁻ := sub_le_sub_right (by simpa using smul_le_smul_of_nonneg_right hr' (posPart_nonneg X)) _
      _ = X := posPart_sub_negPart X
  obtain ⟨N,hN⟩ := eventually_strict_classical_section (hY.symm ▸ hδ)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨a,ha,_⟩ := hN n hn
  let P := classicalPrincipal K a
  let E := n • Y + P
  have he : 0 ≤ E := ha
  refine ⟨a.toMul, he.trans (add_le_add_left (nsmul_le_nsmul_right hle n) P), ?_⟩
  have hh : P⁺ ≤ n • X⁻ + E := by
    apply sup_le
    · have hz : 0 ≤ n • (r • X⁺) := nsmul_nonneg (smul_nonneg hr (posPart_nonneg X)) n
      dsimp only [E,Y]
      rw [nsmul_sub]
      calc P ≤ n • (r • X⁺) + P := le_add_of_nonneg_left hz
           _ = _ := by abel
    · exact add_nonneg (nsmul_nonneg (negPart_nonneg X) n) he
  have hd := degree_mono hh
  have hp : degArith K P = 0 := principal_degree a.toMul
  have hp' : degArith K P⁺ = Height.logHeight₁ (a.toMul:K) := degree_principal_posPart a.toMul
  dsimp only [E] at hd
  rw [hp',map_add,map_add,map_nsmul,map_nsmul,hp,hY,add_zero,nsmul_eq_mul,nsmul_eq_mul] at hd
  rw [mul_add]
  exact hd.trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n)) _)

/-- At degree zero, any existing section attains the height bound exactly. -/
theorem section_height_eq_of_degree_zero (X : ArithDiv K) (hx : degArith K X = 0)
    (n : ℕ) (a : Kˣ) (ha : n • X + classicalPrincipal K (Additive.ofMul a) ∈ effCone K) :
    Height.logHeight₁ (a:K) = n * degArith K X⁻ := by
  have hz := GlobalRealified.eq_zero_of_degArith_eq_zero ha
    (by rw [map_add,map_nsmul,hx,nsmul_zero,principal_degree,add_zero])
  have hp : classicalPrincipal K (Additive.ofMul a) = -(n • X) := by
    rw [add_comm] at hz
    exact eq_neg_of_add_eq_zero_left hz
  rw [← degree_principal_posPart, hp]
  change degArith K (n • X)⁻ = _
  rw [nsmul_negPart,map_nsmul,nsmul_eq_mul]

/-- A change of representative by b can shift height from the section
scalar to b. Their combined cost must still cover the original deficit. -/
theorem section_height_after_principal_change (X : ArithDiv K) (n : ℕ) (a b : Kˣ)
    (ha : n • (X + classicalPrincipal K (Additive.ofMul b)) +
      classicalPrincipal K (Additive.ofMul a) ∈ effCone K) :
    n * degArith K X⁻ ≤ Height.logHeight₁ (a:K) + n * Height.logHeight₁ (b:K) := by
  let c := b^n * a
  have hc : n • X + classicalPrincipal K (Additive.ofMul c) ∈ effCone K := by
    change n • X + classicalPrincipal K (n • Additive.ofMul b + Additive.ofMul a) ∈ _
    simpa only [map_add,map_nsmul,nsmul_add,add_assoc] using ha
  have hm := Height.logHeight₁_mul_le ((b:K)^n) (a:K)
  rw [Height.logHeight₁_pow] at hm
  exact (section_height_lower X n c hc).trans (by simpa [c,add_comm] using hm)

open Iut.LocalTheory Iut.Wall

private noncomputable def packetMeanProfile (D : InitialThetaData.{0}) (U : Region D) :
    RationalPlace →₀ ℝ := ((nC D:ℝ)⁻¹) • ∑ i, capsulePacketVolumes D U i

private theorem packetMeanProfile_apply (D : InitialThetaData.{0}) (U : Region D) (t : RationalPlace) :
    packetMeanProfile D U t = packetMean D U t := by
  simp only [packetMeanProfile,Finsupp.smul_apply,Finsupp.finsetSum_apply,smul_eq_mul,packetMean,
    div_eq_inv_mul]

/-- Signed local shortfalls before taking positive parts, including the
specified allowance at infinity. -/
noncomputable def pilotPlaceShortfall (D : InitialThetaData.{0})
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (ε : ℝ) : RationalPlace →₀ ℝ :=
  packetMeanProfile D (qRegion D) - packetMeanProfile D (hullOf D (thetaImage D l)) -
    Finsupp.single .infinite ε

theorem pilotPlaceShortfall_apply (D : InitialThetaData.{0})
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (ε : ℝ) (t : RationalPlace) :
    pilotPlaceShortfall D l ε t = packetMean D (qRegion D) t - packetMean D (hullOf D (thetaImage D l)) t -
      (if t = .infinite then ε else 0) := by
  simp only [pilotPlaceShortfall,Finsupp.sub_apply,packetMeanProfile_apply,Finsupp.single_apply]
  by_cases h : t = .infinite <;> simp [h,eq_comm]

/-- Pull rational-place readings back using the ramification index and the
prime logarithm at finite places, and constant coefficients at infinity. -/
noncomputable def divisorOfPlaceReadings (g : RationalPlace →₀ ℝ) : ArithDiv K :=
  g.sum fun t c => c • rationalPlaceDivisor K t

private theorem divisorOfPlaceReadings_finite (g : RationalPlace →₀ ℝ) (w : FinitePlace K) :
    (divisorOfPlaceReadings g).1 w = g (.finite ⟨residueChar w,residueChar_prime w⟩) *
      ((ramIdx K w:ℝ)/Real.log (residueChar w)) := by
  simp only [divisorOfPlaceReadings,Finsupp.sum,Prod.fst_sum,Finsupp.finsetSum_apply,Prod.smul_fst,Finsupp.smul_apply,
    smul_eq_mul,rationalPlaceDivisor_finite,mul_ite,mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h,zero_mul]

private theorem divisorOfPlaceReadings_infinite (g : RationalPlace →₀ ℝ) (v : InfinitePlace K) :
    (divisorOfPlaceReadings g).2 v = g .infinite := by
  simp only [divisorOfPlaceReadings,Finsupp.sum,Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,rationalPlaceDivisor_infinite,mul_ite,mul_zero,mul_one]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem degree_divisorOfPlaceReadings (g : RationalPlace →₀ ℝ) :
    degArith K (divisorOfPlaceReadings g) = (g.sum fun _ x => x) * Module.finrank ℚ K := by
  simp only [divisorOfPlaceReadings,Finsupp.sum,map_sum,map_smul,smul_eq_mul,degArith_rationalPlaceDivisor,
    Finset.sum_mul]

/-- The positive ramification weights preserve the negative part under
this pullback. Each rational place has total normalized weight one. -/
theorem degree_negPart_divisorOfPlaceReadings (g : RationalPlace →₀ ℝ) :
    degArith K (divisorOfPlaceReadings (K := K) g)⁻ =
      (g⁻.sum fun _ x => x) * Module.finrank ℚ K := by
  have he : (divisorOfPlaceReadings (K := K) g)⁻ = divisorOfPlaceReadings g⁻ := by
    refine Prod.ext (Finsupp.ext fun w => ?_) (funext fun v => ?_)
    · change (-(divisorOfPlaceReadings g).1 ⊔ 0) w = _
      rw [Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply,divisorOfPlaceReadings_finite,
        divisorOfPlaceReadings_finite]
      change max (-(_ * _)) 0 = (-g ⊔ 0) _ * _
      rw [Finsupp.sup_apply,Finsupp.neg_apply,Finsupp.zero_apply]
      rw [max_mul_of_nonneg _ _ (div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)),zero_mul,neg_mul]
    · change max (-(divisorOfPlaceReadings g).2 v) 0 = _
      rw [divisorOfPlaceReadings_infinite,divisorOfPlaceReadings_infinite]
      rfl
  rw [he,degree_divisorOfPlaceReadings]

/-- Over an extension the finite coefficient is multiplied by relative
ramification, as for pullback of an arithmetic divisor. -/
theorem divisorOfPlaceReadings_over_finite {L : Type*} [Field L] [NumberField L] [Algebra K L]
    {w : FinitePlace L} {v : FinitePlace K} (hw : FinitePlace.LiesOver w v) (g : RationalPlace →₀ ℝ) :
    (divisorOfPlaceReadings g).1 w = (relRamIdx w v:ℝ) * (divisorOfPlaceReadings g).1 v := by
  rw [divisorOfPlaceReadings_finite,divisorOfPlaceReadings_finite,ramIdx_eq_mul hw,Nat.cast_mul]
  have hp : (⟨residueChar w,residueChar_prime w⟩ : Nat.Primes) = ⟨residueChar v,residueChar_prime v⟩ :=
    Subtype.ext (residueChar_eq_of_liesOver hw)
  rw [hp,residueChar_eq_of_liesOver hw]; ring

/-- For rational moduli the actual comparison, with its allowance at
infinity, is the pullback of the negative of its signed shortfalls. -/
theorem pilotComparisonDivisor_eq_placeReadings (D : InitialThetaData.{0})
    (hd : Module.finrank ℚ D.Fmod = 1)
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (ε : ℝ) :
    pilotComparisonDivisor D l + ε • rationalPlaceDivisor D.Kt .infinite =
      divisorOfPlaceReadings (-pilotPlaceShortfall D l ε) := by
  have hq := qRegion_divisor_of_constant_qDeg (D := D) (fun x y h => congrArg D.qDeg
    (residueChar_injective_of_finrank_mod_one D hd (Subtype.ext h)))
  refine Prod.ext (Finsupp.ext fun w => ?_) (funext fun v => ?_)
  · simp only [pilotComparisonDivisor,← hq,packetDivisorObj,Prod.fst_add,Prod.smul_fst,
      Prod.fst_sub,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
      rationalPlaceDivisor_finite,reduceCtorEq,if_false,mul_zero,add_zero,packetDivisor_finite,
      divisorOfPlaceReadings_finite,Finsupp.neg_apply,pilotPlaceShortfall_apply,sub_zero]
    ring
  · simp only [pilotComparisonDivisor,← hq,packetDivisorObj,Prod.snd_add,Prod.smul_snd,Prod.snd_sub,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,rationalPlaceDivisor_infinite,if_true,mul_one,
      packetDivisor_infinite,divisorOfPlaceReadings_infinite,Finsupp.neg_apply,pilotPlaceShortfall_apply]
    ring

/-- At rational j the exact lower height cost, divided by the field degree,
is the sum of positive local shortfalls. -/
theorem degree_pilot_negPart_eq_positive_shortfalls (D : InitialThetaData.{0})
    (hd : Module.finrank ℚ D.Fmod = 1)
    (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (ε : ℝ) :
    degArith D.Kt (pilotComparisonDivisor D l + ε • rationalPlaceDivisor D.Kt .infinite)⁻ =
      ((pilotPlaceShortfall D l ε)⁺.sum fun _ x => x) * Module.finrank ℚ D.Kt := by
  rw [pilotComparisonDivisor_eq_placeReadings D hd,degree_negPart_divisorOfPlaceReadings,negPart_neg]

private theorem le_sum_posPart (g : RationalPlace →₀ ℝ) (t : RationalPlace) :
    g t ≤ g⁺.sum fun _ x => x := by
  have hg (s : RationalPlace) : 0 ≤ g⁺ s := (posPart_nonneg g) s
  have ht : g t ≤ g⁺ t := le_sup_left (a := g) (b := 0) t
  apply ht.trans
  by_cases h : t ∈ g⁺.support
  · exact Finset.single_le_sum (fun s _ => hg s) h
  · rw [Finsupp.notMem_support_iff.mp h]
    exact Finset.sum_nonneg fun s _ => hg s

/-- Pulling the rational-place comparison to any number field preserves
its normalized cost. A fixed principal change of representative is
charged separately, including in each required finite order. -/
theorem section_bounds_of_placeReadings (g : RationalPlace →₀ ℝ) (n : ℕ) (a b : Kˣ)
    (ha : n • (divisorOfPlaceReadings (-g) + classicalPrincipal K (Additive.ofMul b)) +
      classicalPrincipal K (Additive.ofMul a) ∈ effCone K) :
    n * (g⁺.sum fun _ x => x) * Module.finrank ℚ K ≤
        Height.logHeight₁ (a:K) + n * Height.logHeight₁ (b:K) ∧
    ∀ w : FinitePlace K, let p : Nat.Primes := ⟨residueChar w,residueChar_prime w⟩
      n * g (.finite p) * ((ramIdx K w:ℝ)/Real.log p) ≤ (ordZ a w:ℝ) + n*(ordZ b w:ℝ) := by
  constructor
  · have h := section_height_after_principal_change _ n a b ha
    simpa only [degree_negPart_divisorOfPlaceReadings,negPart_neg,mul_assoc] using h
  intro w
  have h := ha.1 w
  have hf (x : Kˣ) : (classicalPrincipal K (Additive.ofMul x)).1 w = (ordZ x w:ℝ) := castDiv_fst _ _
  simp only [Prod.fst_add,Prod.smul_fst,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,
    divisorOfPlaceReadings_finite,Finsupp.neg_apply,hf] at h
  dsimp only
  linarith only [h]

/-- The full normalized height bound is sharp over each scalar field if
the signed shortfalls sum to a strictly negative number. -/
theorem eventually_sections_of_placeReadings (g : RationalPlace →₀ ℝ)
    (hg : (g.sum fun _ x => x) < 0) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : Kˣ,
      n • divisorOfPlaceReadings (-g) + classicalPrincipal K (Additive.ofMul a) ∈ effCone K ∧
      Height.logHeight₁ (a:K) ≤ n * ((g⁺.sum fun _ x => x) + η) * Module.finrank ℚ K := by
  have hd := LocalTheory.finrank_pos K
  have hsum : ((-g).sum fun _ x => x) = -(g.sum fun _ x => x) := by
    simp [Finsupp.sum]
  have hx : 0 < degArith K (divisorOfPlaceReadings (-g)) := by
    rw [degree_divisorOfPlaceReadings,hsum]; exact mul_pos (neg_pos.mpr hg) hd
  obtain ⟨N,hN⟩ := eventually_section_height_upper _ hx (mul_pos hη hd)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨a,ha,hh⟩ := hN n hn
  refine ⟨a,ha,?_⟩
  simpa only [degree_negPart_divisorOfPlaceReadings,negPart_neg,← add_mul,mul_assoc] using hh

open Iut.WallEquiv in
/-- On arbitrarily high rational points an effective rational section
exists. At every selected auxiliary prime each section, even with a
principal change of representatives over an arbitrary scalar field,
must incur positive order over a moving prime and height on the IUT IV
scale. The bound holds for every archimedean allowance. -/
theorem unbounded_pilot_section_height (B : ℕ) (H : ℝ) :
    ∃ (p : Nat.Primes) (x : Iut.Tripod.Pt), x ∈ QuadraticLegendre.compact.set ∧ deg x.1 = 1 ∧
      H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          B < (p:ℕ) ∧ ℓ < (p:ℕ) ∧
          (∃ n : ℕ, 0 < n ∧ ∃ c : ℚˣ, ∀ l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i,
            n • pilotComparisonDivisor D l + rationalPrincipal D.Kt (Additive.ofMul c) ∈ effCone D.Kt) ∧
          ∀ (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i) (ε : ℝ)
            (L : Type*) [Field L] [NumberField L] (m : ℕ) (_ : 0 < m) (a b : Lˣ),
            m • (divisorOfPlaceReadings (K := L) (-pilotPlaceShortfall D l ε) +
              classicalPrincipal L (Additive.ofMul b)) + classicalPrincipal L (Additive.ofMul a) ∈ effCone L →
            (m:ℝ) * (tripodProviders.h x * ((ℓ:ℝ)+9)/7560) * Module.finrank ℚ L <
              Height.logHeight₁ (a:L) + m * Height.logHeight₁ (b:L) ∧
            ∀ w : FinitePlace L, residueChar w = p → 0 < ordZ a w + (m:ℤ)*ordZ b w := by
  obtain ⟨p,x,hx,hd,hH,hs,every⟩ := unbounded_global_recovery_with_moving_prime B (max 0 H)
  refine ⟨p,x,hx,hd,(le_max_right _ _).trans_lt hH,hs,fun ℓ sel => ?_⟩
  obtain ⟨A,hB,hℓ,hcomp,hlocal,_⟩ := every ℓ sel
  let D := thetaDataOf tripodProviders x sel.prime A.seven A.sl2 A.nondiv A.bad A.core
  have hj := thetaData_rational_j_of_degree_one tripodProviders x hd sel.prime
    A.seven A.sl2 A.nondiv A.bad A.core
  obtain ⟨n,hn,c,hc⟩ := (variant_iff_rational_pilot_section D hj).mp hcomp
  refine ⟨A,hB,hℓ,⟨n,hn,c,fun l => (hc l).2⟩,?_⟩
  intro l ε L inst nf m hm a b ha
  let U := hullOf D (thetaImage D l)
  let g := pilotPlaceShortfall D l ε
  let t := tripodProviders.h x * ((ℓ:ℝ)+9)/7560
  have ht : 0 < t := by
    have := (le_max_left 0 H).trans_lt hH
    dsimp only [t]; positivity
  have hu := isAdmissible_hullOf D _ (thetaImage_isAdmissible D l)
  have hsub (i) : U i ≤ D.rhsDataLit.thetaHull i := by
    apply (LocalTheory.hull D.placeSect (nC D)).hullAdmissible_mono ((thetaImage_isAdmissible D l) i)
    · intro v
      exact ⟨_,fun c => D.thetaComponentOn_admissible _ _ _ ((InitialThetaData.litLabels_nonempty _ ) _) v c,rfl⟩
    · exact D.thetaPilotOn_mono _ (fun i => Set.singleton_nonempty (l i))
        (InitialThetaData.litLabels_nonempty _) (fun _ => Set.subset_univ _) i
  have hgap : t < g (.finite p) := by
    have h : packetMean D (hullOf D (thetaImage D l)) (.finite p) <
        packetMean D (qRegion D) (.finite p) - t := hlocal U hu hsub
    dsimp only [g]; rw [pilotPlaceShortfall_apply,if_neg (by simp),sub_zero]
    linarith only [h]
  obtain ⟨height,orders⟩ := section_bounds_of_placeReadings g m a b ha
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨(mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (hgap.trans_le (le_sum_posPart g _)) hm')
    (LocalTheory.finrank_pos L)).trans_le height,?_⟩
  intro w hw
  have he := orders w
  dsimp only at he
  have hwp : (⟨residueChar w,residueChar_prime w⟩ : Nat.Primes) = p := Subtype.ext hw
  rw [hwp,hw] at he
  have hweight : 0 < (ramIdx L w:ℝ) / Real.log p :=
    div_pos (by exact_mod_cast ramIdx_pos' w) (Real.log_pos (by exact_mod_cast p.2.one_lt))
  exact_mod_cast (mul_pos (mul_pos hm' (ht.trans hgap)) hweight).trans_le he

end MochizukiABC
