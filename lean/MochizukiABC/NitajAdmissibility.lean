import MochizukiABC.PrimeImageCertificate
import MochizukiABC.RationalShellComparison
import MochizukiABC.RationalAdmissibility
import MochizukiABC.RationalPoleBalance

/-! # Arithmetic admissibility tests for the Nitaj benchmark at 47 -/

namespace MochizukiABC

open Iut Iut.Tripod NumberField

section Triple

variable (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
local notation "triple" => triplePoint a b ha hb

/-- Before choosing an auxiliary prime, every ramification index of the
stabilizing field of a rational Legendre point divides 184320. -/
theorem triplePoint_ramIdx_dvd (w : FinitePlace (P.curve triple).F) :
    ramIdx (P.curve triple).F w ∣ 184320 := by
  let v := placeUnder (k := tpd P triple) w
  have hw : FinitePlace.LiesOver w v := liesOver_placeUnder w
  haveI := isGalois_tpd_curve' (P := P) (x := triple)
  have hd : Module.finrank ℚ (tpd P triple) = 1 := (finrank_tpd P triple).trans (deg_ratPt _ _)
  have he := (ramIdx_le_finrank v).trans hd.le
  rw [ramIdx_eq_mul hw, le_antisymm he (ramIdx_pos' v), one_mul]
  exact (relRamIdx_dvd_finrank hw).trans (finrank_tpd_dvd P triple)

end Triple

private abbrev a := 2^5 * 11^2 * 19^9
private abbrev b := 5^15 * 37^2 * 47
private abbrev N := a*b*(a+b)

set_option maxRecDepth 8192 in
private theorem valuation_le_fifteen {p : ℕ} (hp : p.Prime) : padicValNat p N ≤ 15 := by
  by_cases hd : p ∣ N
  · have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, (by decide : N ≠ 0)⟩
    have hN : N = 2^5 * 3^7 * 5^15 * 7^11 * 11^2 * 19^9 * 37^2 * 47 * 743 := by decide
    rw [hN] at hm
    simp (disch := first | positivity | decide) only [Nat.primeFactors_mul, Nat.primeFactors_prime_pow,
      (by decide : Nat.Prime 47).primeFactors, (by decide : Nat.Prime 743).primeFactors,
      Finset.mem_union, Finset.mem_singleton] at hm
    have hn : ¬ p^16 ∣ N := by rcases hm with (((((((h|h)|h)|h)|h)|h)|h)|h)|h <;> subst p <;> decide
    rw [padicValNat_dvd_iff_le_of_ne_one hp.ne_one (by decide)] at hn
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]
    decide

/-- The rational tripod point used in Nitaj's second abc–Szpiro example. -/
noncomputable abbrev nitaj47Point := triplePoint (2^5 * 11^2 * 19^9) (5^15 * 37^2 * 47)
  (by decide) (by decide)

local notation "pt" => nitaj47Point

private theorem nitaj47_local_and_core :
    (∀ w (hw : w ∈ (tripodProviders.curve pt).badAll), ¬ 47 ∣ (tripodProviders.tate pt).qOrder w hw) ∧
    (∃ w ∈ (tripodProviders.curve pt).badAll, residueChar w ≠ 2 ∧ residueChar w ≠ 47) ∧
    OrbicurveDataSection.HasCoreUniversally (tripodProviders.curve pt).F (tripodProviders.curve pt).E := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    let p := residueChar w
    letI := legendre_isElliptic_triple a b (by decide) (by decide)
    let j := (legendre ((a:ℚ)/(a+b))).j
    have hval := legendre_j_poleOrder (residueChar_prime w) (a := a) (b := b)
      (by decide) (by decide) (by decide)
    let m := max 0 (2 * (padicValNat p N : ℤ) - padicValNat p 256)
    change max 0 (-padicValRat p j) = m at hval
    have hm : 0 ≤ m := le_max_left _ _
    have hmle : m ≤ 30 := by
      dsimp only [m]
      have hle := valuation_le_fifteen (residueChar_prime w)
      change padicValNat p N ≤ 15 at hle
      omega
    have hreal := congrArg (fun z : ℤ => (z:ℝ)) hval
    push_cast at hreal
    have hlocal := localData_hv_of_rational_j tripodProviders pt j
      (triplePoint_curve_j_cast tripodProviders (by decide) (by decide)) w
    change ((if h : w ∈ (tripodProviders.curve pt).badAll then
      (tripodProviders.tate pt).qOrder w h else 0 : ℕ) : ℝ) = _ at hlocal
    rw [dif_pos hw] at hlocal
    rw [show max 0 (-(padicValRat (residueChar w) j : ℝ)) = (m.toNat : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]; exact hreal] at hlocal
    have heq : (tripodProviders.tate pt).qOrder w hw = ramIdx _ w * m.toNat := by exact_mod_cast hlocal
    have hn := (tripodProviders.localData pt).one_le_hv w ((mem_localData_bad_iff _ _ _).mpr hw)
    change 1 ≤ (if h : w ∈ (tripodProviders.curve pt).badAll then
      (tripodProviders.tate pt).qOrder w h else 0) at hn
    rw [dif_pos hw, heq] at hn
    rw [heq, (by decide : Nat.Prime 47).dvd_mul]
    refine not_or.mpr ⟨fun hd => (by decide : ¬47 ∣ 184320)
      (hd.trans (triplePoint_ramIdx_dvd tripodProviders (by decide) (by decide) w)), ?_⟩
    apply Nat.not_dvd_of_pos_of_lt
    · exact Nat.pos_of_ne_zero (fun he => by simp [he] at hn)
    · omega
  · obtain ⟨w, hw⟩ := exists_finitePlace_over (tripodProviders.curve pt).F (by decide : Nat.Prime 19)
    have hmem := (mem_oddTatePlaces_triplePoint tripodProviders (a := a) (b := b)
      (by decide) (by decide) (by decide) w).mpr (by
        rw [hw, Finset.mem_erase, Nat.mem_primeFactors]
        decide)
    exact ⟨w, (mem_localData_bad_iff _ _ _).mp (Finset.mem_filter.mp hmem).1,
      hw ▸ (by decide), hw ▸ (by decide)⟩
  · exact triplePoint_hasCore_of_nonexceptional tripodProviders (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)

/-- All admissibility conditions other than the image of the actual mod-47
representation are discharged on the Nitaj triple. -/
theorem nitaj47_admissible_iff_image :
    AdmissibleLegendrePrime pt (by decide : Nat.Prime 47) ↔
      ∀ A : Matrix.SpecialLinearGroup (Fin 2) (ZMod 47),
        A.toGL ∈ (tripodProviders.modRep pt 47 (by decide)).rep.range := by
  obtain ⟨hn, hb, hc⟩ := nitaj47_local_and_core
  exact ⟨AdmissibleLegendrePrime.sl2, fun hs => ⟨by decide, hs, hn, hb, hc⟩⟩

/-- A single root-free element in the representation over the stabilizing
field certifies actual admissibility. The transvection is supplied by the
local Tate-order and ramification theorems. -/
theorem nitaj47_admissible_of_rootFree
    (hg : ∃ g, ∀ c : ZMod 47, ¬
      (((tripodProviders.modRep pt 47 (by decide)).rep g :
        Matrix (Fin 2) (Fin 2) (ZMod 47)).charpoly.IsRoot c)) :
    AdmissibleLegendrePrime pt (by decide : Nat.Prime 47) := by
  let R := tripodProviders.modRep pt 47 (by decide)
  haveI : Fact (Nat.Prime 47) := ⟨by decide⟩
  obtain ⟨hn, hb, _⟩ := nitaj47_local_and_core
  have hd := (tripodProviders.curve pt).prime_dvd_card_range (tripodProviders.arith pt)
    (tripodProviders.tate pt) (by decide : Nat.Prime 47) (by decide) R hn hb
  obtain ⟨T, hT⟩ := exists_prime_orderOf_dvd_card' 47 hd
  rw [← Subgroup.orderOf_coe] at hT
  obtain ⟨t, ht⟩ := T.property
  obtain ⟨g, hfree⟩ := hg
  apply nitaj47_admissible_iff_image.mpr
  exact sl2Image_of_rootFree_order R.rep g t (ht ▸ hT) hfree

/-- Finite computations for the good-prime Frobenius test. The first equality
is cross-multiplied to avoid division in the point count. -/
theorem nitaj47_frobenius_numbers :
    let a : ℕ := 2^5 * 11^2 * 19^9
    let b : ℕ := 5^15 * 37^2 * 47
    ((a+b : ℕ) : ZMod 13) ≠ 0 ∧ (a : ZMod 13) = 10 * ((a+b : ℕ) : ZMod 13) ∧
    1 + ((Finset.univ : Finset (ZMod 13 × ZMod 13)).filter
      (fun z => z.2^2 = z.1*(z.1-1)*(z.1-10))).card = 16 ∧
    ∀ c : ZMod 47, c^2 + 2*c + 13 ≠ 0 := by decide

private def frobeniusCoeffs : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 =>
    let (u, v) := frobeniusCoeffs n
    (-13*v, u-2*v)

private theorem power_of_frobenius_relation {R : Type*} [Ring R] (x : R)
    (hx : x^2 = -2*x-13) (n : ℕ) :
    x^n = ((frobeniusCoeffs n).1 : R) + ((frobeniusCoeffs n).2 : R)*x := by
  induction n with
  | zero => simp [frobeniusCoeffs]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_assoc, ← sq, hx]
    simp only [frobeniusCoeffs, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_sub]
    noncomm_ring

/-- An arithmetic Frobenius at 13 with the polynomial obtained from the
point count satisfies the indicated power relation in each torsion field. -/
theorem nitaj47_frobenius_powers :
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 3),
      M.charpoly = Polynomial.X^2+2*Polynomial.X+13 → M^24 = 1) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 5),
      M.charpoly = Polynomial.X^2+2*Polynomial.X+13 → M^24 = 1) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 47),
      M.charpoly = Polynomial.X^2+2*Polynomial.X+13 → M^48 = 13) := by
  have rel {p : ℕ} (M : Matrix (Fin 2) (Fin 2) (ZMod p))
      (h : M.charpoly = Polynomial.X^2+2*Polynomial.X+13) : M^2 = -2*M-13 := by
    have hc := Matrix.aeval_self_charpoly M
    rw [h] at hc
    simp only [map_add, map_mul, map_ofNat, Polynomial.aeval_X_pow, Polynomial.aeval_X] at hc
    linear_combination (norm := noncomm_ring) hc
  have c24 : frobeniusCoeffs 24 = (23854949790841, 2995761189960) := by decide
  have c48 : frobeniusCoeffs 48 =
        (452389023129027851985066481, 124978295329150664128709520) := by decide
  refine ⟨?_, ?_, ?_⟩
  all_goals intro M h
  · rw [power_of_frobenius_relation M (rel M h) 24, c24]
    norm_num1
    rw [show (23854949790841 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 1 by decide,
      show (2995761189960 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 0 by decide, zero_mul, add_zero]
  · rw [power_of_frobenius_relation M (rel M h) 24, c24]
    norm_num1
    rw [show (23854949790841 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 1 by decide,
      show (2995761189960 : Matrix (Fin 2) (Fin 2) (ZMod 5)) = 0 by decide, zero_mul, add_zero]
  · rw [power_of_frobenius_relation M (rel M h) 48, c48]
    norm_num1
    rw [show (452389023129027851985066481 : Matrix (Fin 2) (Fin 2) (ZMod 47)) = 13 by decide,
      show (124978295329150664128709520 : Matrix (Fin 2) (Fin 2) (ZMod 47)) = 0 by decide, zero_mul, add_zero]

/-- It now suffices to realize the 24th power of the good-prime Frobenius
over the stabilizing field. Its square is the nonsquare scalar 13. -/
theorem nitaj47_admissible_of_square_scalar
    (hg : ∃ g, ((tripodProviders.modRep pt 47 (by decide)).rep g :
      Matrix (Fin 2) (Fin 2) (ZMod 47)) ^ 2 = 13) :
    AdmissibleLegendrePrime pt (by decide : Nat.Prime 47) := by
  have hn : ∀ z : ZMod 47, z*z ≠ 13 := by decide
  haveI : Fact (Nat.Prime 47) := ⟨by decide⟩
  obtain ⟨g, hsq⟩ := hg
  apply nitaj47_admissible_of_rootFree
  refine ⟨g, fun c hc => ?_⟩
  let M := ((tripodProviders.modRep pt 47 (by decide)).rep g : Matrix (Fin 2) (Fin 2) (ZMod 47))
  change M.charpoly.IsRoot c at hc
  change M^2 = 13 at hsq
  rw [← Matrix.charpoly_toLin' M, ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hc
  obtain ⟨v, hv, hv0⟩ := hc.exists_hasEigenvector
  have he : M.mulVec v = c • v := Module.End.mem_eigenspace_iff.mp hv
  have he2 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod 47) => A.mulVec v) hsq
  change (M^2).mulVec v = (13 : Matrix (Fin 2) (Fin 2) (ZMod 47)).mulVec v at he2
  rw [sq, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, he, smul_smul, Matrix.ofNat_mulVec] at he2
  have hzero : (c*c-13) • v = 0 := by rw [sub_smul, he2, sub_self]
  exact hn c (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv0))

/-- Connecting the Galois witness to the previously checked comparison
produces a datum with both designated hull recovery and the arithmetic
prime-product bound on this concrete curve at 47. -/
theorem nitaj47_recovery_of_square_scalar
    (hg : ∃ g, ((tripodProviders.modRep pt 47 (by decide)).rep g :
      Matrix (Fin 2) (Fin 2) (ZMod 47)) ^ 2 = 13) :
    ∃ A : AdmissibleLegendrePrime pt (by decide : Nat.Prime 47),
      let D := thetaDataOf tripodProviders pt (by decide : Nat.Prime 47)
        A.seven A.sl2 A.nondiv A.bad A.core
      HasPrimeProductBound D 1 ∧ SimultaneousInputVolume D ∧
        Corollary312Variant (concreteVariantData D) := by
  let A := nitaj47_admissible_of_square_scalar hg
  exact ⟨A, rationalShellTerms_nitaj47 A⟩

end MochizukiABC
