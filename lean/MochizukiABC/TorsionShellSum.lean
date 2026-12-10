import MochizukiABC.MarkedGaloisProcession
import MochizukiABC.OrbitLattice
import MochizukiABC.RationalShellBalance

/-! At a multiplicative prime away from n, adjoining the n-torsion of a Tate
curve produces tame ramification of index n/gcd(n,v(q)). This file computes
the global shell mass from those indices outside a finite exceptional set.
The arithmetic identification of the indices in the family at 43 is given
in LOCAL_GALOIS_EXAMPLE.md. -/

namespace MochizukiABC

open Iut Iut.Wall Iut.WallEquiv Iut.LocalTheory Iut.LocalConstruct NumberField

noncomputable section

/-- The local log-volume predicted by the tame torsion index. This
vanishes when the multiplicity is divisible by the entire torsion order. -/
def torsionShellTerm (n B p : ℕ) : ℝ :=
  (1 - (Nat.gcd n (B.factorization p) : ℝ) / n) * Real.log p

def torsionShellSum (n B : ℕ) : ℝ := ∑ p ∈ B.primeFactors, torsionShellTerm n B p

/-- An exact correction for the finite set on which the tame index
calculation is unavailable. It retains the actual normalized shell. -/
def torsionShellCorrection (D : InitialThetaData.{0}) (n B : ℕ) (S : Finset Nat.Primes) : ℝ :=
  ∑ p ∈ S, (primeShellMass D p - torsionShellTerm n B p)

/-- Indices of Tate torsion determine the contribution of an entire
prime fiber to the packet volume, including unramified fibers. -/
theorem primeShellMass_eq_torsionShellTerm (D : InitialThetaData.{0}) {n B : ℕ} (hn : 0 < n)
    (p : Nat.Primes) (hp : Odd (p : ℕ)) (hsize : n ≤ (p:ℕ)-2)
    (he : ∀ v : Fiber D.Fmod (.finite p), ramIdx D.Kt (sectPlace D.placeSect v) =
      n / Nat.gcd n (B.factorization p)) :
    primeShellMass D p = torsionShellTerm n B p := by
  let g := Nat.gcd n (B.factorization p)
  let e := n/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have heg : e*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hepos : 0 < e := Nat.div_pos (Nat.gcd_le_left _ hn) hg
  have hi : (e:ℝ)⁻¹ = (g:ℝ)/n := by
    have hprod : (e:ℝ) * g = n := by exact_mod_cast heg
    field_simp
    nlinarith
  unfold primeShellMass torsionShellTerm
  calc
    _ = ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v *
        ((1 - (g:ℝ)/n) * Real.log p) := by
      apply Finset.sum_congr rfl
      intro v _
      have hv : ramIdx D.Kt (sectPlace D.placeSect v) = e := he v
      rw [logShellRadius_tame _ (residueChar_sectPlace D.placeSect v) hp
        (hv.trans_le ((Nat.div_le_self ..).trans hsize)), hv,hi]
    _ = _ := by rw [← Finset.sum_mul,weight_sum_one,one_mul]

private theorem sum_with_finite_exceptions {α : Type*} [DecidableEq α] (f g : α → ℝ)
    (A B S : Finset α) (hf : ∀ p ∉ A, f p = 0) (hg : ∀ p ∉ B, g p = 0)
    (heq : ∀ p ∉ S, f p = g p) :
    ∑ p ∈ A, f p = ∑ p ∈ B, g p + ∑ p ∈ S, (f p - g p) := by
  let U := (A ∪ B) ∪ S
  have hA : A ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hB : B ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hS : S ⊆ U := Finset.subset_union_right
  rw [Finset.sum_subset hA (fun p _ hp => hf p hp), Finset.sum_subset hB (fun p _ hp => hg p hp),
    Finset.sum_subset (f := fun p => f p-g p) hS (fun p _ hp => sub_eq_zero.mpr (heq p hp)),
    Finset.sum_sub_distrib]
  ring

/-- Exact global sum from the ramification indices away from S. The
choice of S can be uniform over a family of varying torsion fields. -/
theorem shellMass_eq_torsionShellSum (D : InitialThetaData.{0}) {n B : ℕ} (hn : 0 < n)
    (S : Finset Nat.Primes)
    (hout : ∀ p : Nat.Primes, p ∉ S → Odd (p:ℕ) ∧ n ≤ (p:ℕ)-2 ∧
      ∀ v : Fiber D.Fmod (.finite p), ramIdx D.Kt (sectPlace D.placeSect v) =
        n / Nat.gcd n (B.factorization p)) :
    ∑ p ∈ shellPrimes D, primeShellMass D p =
      torsionShellSum n B + torsionShellCorrection D n B S := by
  unfold torsionShellSum torsionShellCorrection
  rw [← Finset.sum_subtype_of_mem (s := B.primeFactors) (torsionShellTerm n B) (fun p hp => Nat.prime_of_mem_primeFactors hp)]
  apply sum_with_finite_exceptions (primeShellMass D) (fun p : Nat.Primes => torsionShellTerm n B p)
  · exact fun _ => primeShellMass_eq_zero_outside D
  · intro p hp
    have hnot : (p:ℕ) ∉ B.primeFactors := fun h => hp (Finset.mem_subtype.mpr h)
    have hz : B.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnot)
    simp [torsionShellTerm,hz,hn.ne']
  · intro p hp
    obtain ⟨ho,hs,he⟩ := hout p hp
    exact primeShellMass_eq_torsionShellTerm D hn p ho hs he

/-- Ordinary radical bounds that avoid computing the gcd weight at
each prime. Both inequalities keep the full coefficient of log B. -/
theorem torsionShellSum_radical_bounds {n B : ℕ} (hn : 0 < n) (hB : 0 < B) :
    Real.log (UniqueFactorizationMonoid.radical B : ℕ) - Real.log B / n ≤ torsionShellSum n B ∧
    torsionShellSum n B ≤ (1 - (1:ℝ)/n) * Real.log (UniqueFactorizationMonoid.radical B : ℕ) := by
  have hp (p : ℕ) (h : p ∈ B.primeFactors) : (p:ℝ) ≠ 0 :=
    by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  have hr : Real.log (UniqueFactorizationMonoid.radical B : ℕ) =
      ∑ p ∈ B.primeFactors, Real.log p := by rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod,Real.log_prod hp]
  have hprod : (∏ p ∈ B.primeFactors, (p:ℝ)^(B.factorization p)) = B := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hB.ne').symm
  have hl := congrArg Real.log hprod
  rw [Real.log_prod (fun p h => pow_ne_zero _ (hp p h))] at hl
  simp_rw [Real.log_pow] at hl
  rw [hr,← hl,Finset.sum_div,← Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro p h
    have hpos : 0 < B.factorization p := Finsupp.mem_support_iff.mp (by simpa using h) |> Nat.pos_of_ne_zero
    have hle : (Nat.gcd n (B.factorization p):ℝ) / n ≤ (B.factorization p:ℝ)/n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.gcd_le_right n hpos) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hle (Real.log_natCast_nonneg p)
    unfold torsionShellTerm
    simp only [div_eq_mul_inv] at hmul ⊢
    linarith only [hmul]
  · apply Finset.sum_le_sum
    intro p _
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.gcd_pos_of_pos_left (B.factorization p) hn)
      (Nat.cast_nonneg _)

/-- At exceptional primes the correction is uniformly bounded in both
directions once the torsion-field degree is bounded. The same constant
works for every multiplicity B and every positive torsion order n. -/
theorem torsionShellCorrection_bounded (S : Finset Nat.Primes) (N : ℕ) :
    ∃ C : ℝ, ∀ (D : InitialThetaData.{0}) (n B : ℕ), 0 < n →
      Module.finrank ℚ D.Kt ≤ N → |torsionShellCorrection D n B S| ≤ C := by
  let R (p : Nat.Primes) := 2 + ∑ e ∈ Finset.range (N+1), |logLatticeB p e|
  refine ⟨∑ p ∈ S, (R p+1)*Real.log p, ?_⟩
  intro D n B hn hN
  unfold torsionShellCorrection
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro p _
  have hlog := Real.log_natCast_nonneg (p:ℕ)
  have hm : primeShellMass D p ≤ R p*Real.log p := by
    rw [primeShellMass]
    calc
      _ ≤ ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v * (R p*Real.log p) := by
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ (weight_pos _ _ _).le
        apply mul_le_mul_of_nonneg_right _ hlog
        let w := sectPlace D.placeSect v
        have hrad := (logShellRadius_bounds w (residueChar_sectPlace D.placeSect v)).2
        have he : ramIdx D.Kt w ∈ Finset.range (N+1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le ((ramIdx_le_finrank w).trans hN))
        have hterm := (le_abs_self (logLatticeB p (ramIdx D.Kt w))).trans
          (Finset.single_le_sum (f := fun e => |logLatticeB p e|) (fun e _ => abs_nonneg _) he)
        change logShellRadius w p ≤ 2 + _
        split_ifs at hrad <;> linarith
      _ = _ := by rw [← Finset.sum_mul,weight_sum_one,one_mul]
  have hratio : (Nat.gcd n (B.factorization p):ℝ) / n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.gcd_le_left _ hn)
  have hterm : 0 ≤ torsionShellTerm n B p := mul_nonneg (sub_nonneg.mpr hratio) hlog
  have ht : torsionShellTerm n B p ≤ Real.log p := by
    unfold torsionShellTerm
    nlinarith only [mul_nonneg (show 0 ≤ (Nat.gcd n (B.factorization p):ℝ)/n by positivity) hlog]
  calc
    _ ≤ |primeShellMass D p| + |torsionShellTerm n B p| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (StepXIAudit.primeShellMass_nonneg D p),abs_of_nonneg hterm]
      linarith only [ht,hm]

/-- The designated full-lattice (Ind2) gain on the one-place marking is
independent of the depth parameter. Its three fractional orders are
3/7, 5/7 and 6/7. -/
theorem markedCurve43_gap (D : InitialThetaData.{0}) (t : ℕ)
    (hl : D.ℓ = 7) (hb : D.badChars = {43}) :
    let p : Nat.Primes := ⟨43,by decide⟩
    (∀ v : Fiber D.Fmod (.finite p), ramIdx D.Kt (sectPlace D.placeSect v) = 14 ∧
      ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v)) = 3*t+3/7) →
    gap D = (2/3)*Real.log 43 := by
  intro p hv
  have hp : D.badChars.subtype Nat.Prime = {p} := by
    ext r
    rw (transparency := .all) [hb,Finset.mem_subtype,Finset.mem_singleton]
  let val (j : ℕ) : ℝ := Int.fract (((j+1)^2 : ℕ) * (3*(t:ℝ)+3/7))
  have hs (i : Fin (nC D)) (v : Fiber D.Fmod (.finite p)) :
      placeOrbitGain p (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v)^(i.val+1)^2) =
      val i.val * Real.log p := by
    let c (_ : InitialThetaData.Lab (nC D) i) := v
    have hi := ind2Term_eq_fract D i p c (by change ramIdx D.Kt (sectPlace D.placeSect v) ≤ 43-2; rw [(hv v).1]; decide)
    rw [ind2Term_eq_placeOrbitGain] at hi
    change _ = Int.fract (ordp D.Kt (sectPlace D.placeSect v)
      ((D.qroot (sectPlace D.placeSect v))^(i.val+1)^2)) * Real.log p at hi
    simpa only [val,ordp_pow',(hv v).2,mul_comm (3*(t:ℝ)+3/7)] using hi
  let f (i : Fin (nC D)) (r : Nat.Primes) := ∑ v : Fiber D.Fmod (.finite r),
    weight D.Fmod (.finite r) v * placeOrbitGain r (sectPlace D.placeSect v)
      (D.qroot (sectPlace D.placeSect v)^(i.val+1)^2)
  have hsum (i : Fin (nC D)) : ∑ r ∈ D.badChars.subtype Nat.Prime, f i r = val i.val * Real.log p := by
    calc
      _ = f i p := hp ▸ Finset.sum_singleton (f i) p
      _ = _ := by simp only [f,hs,← Finset.sum_mul,weight_sum_one,one_mul]
  rw [gap_eq_processionOrbitGain]
  change (∑ i : Fin (nC D), ∑ r ∈ D.badChars.subtype Nat.Prime, f i r) / _ = _
  simp_rw [hsum]
  rw [← Finset.sum_mul]
  have hn : nC D = 3 := by simp [nC,hl]
  have hval (j a b : ℕ) (h : (j+1)^2 = a)
      (hab : a*3 = 7*(a*3/7)+b) (hb7 : b < 7) : val j = (b:ℝ)/7 := by
    have heq : ((a:ℝ)*(3*(t:ℝ)+3/7)) = (↑(a*3*t + a*3/7 : ℕ):ℝ) + (b:ℝ)/7 := by
      have hr : (a:ℝ)*3 = 7*(↑(a*3/7 : ℕ):ℝ)+b := by exact_mod_cast hab
      push_cast
      linarith only [hr]
    dsimp only [val]
    rw [h,heq,Int.fract_natCast_add]
    exact Int.fract_eq_self.mpr ⟨by positivity,(div_lt_one (by norm_num)).mpr (by exact_mod_cast hb7)⟩
  rw [Fin.sum_univ_eq_sum_range val (nC D),hn]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rw [hval 0 1 3 (by decide) (by decide) (by decide), hval 1 4 5 (by decide) (by decide) (by decide),
    hval 2 9 6 (by decide) (by decide) (by decide)]
  change _ * Real.log 43 / (3:ℕ) = _
  ring

/-- The before-gap test and the designated test for the 43 family, expressed
through the same sum over multiplicities. Here a is the marked Tate root
log-volume aggregated over the chosen bad places, with auxiliary prime seven. -/
theorem markedCurve43_shell_tests (D : InitialThetaData.{0}) {B : ℕ} {a : ℝ}
    (hℓ : D.ℓ = 7) (ha : D.qPilot.absLogQ = a) (S : Finset Nat.Primes)
    (hout : ∀ p : Nat.Primes, p ∉ S → Odd (p:ℕ) ∧ 42 ≤ (p:ℕ)-2 ∧
      ∀ v : Fiber D.Fmod (.finite p), ramIdx D.Kt (sectPlace D.placeSect v) =
        42 / Nat.gcd 42 (B.factorization p)) :
    let mass := torsionShellSum 42 B + torsionShellCorrection D 42 B S
    (SSIneq D ↔ 11/9*a ≤ mass + Real.log Real.pi + Real.log 2/3) ∧
    (Corollary312Variant (concreteVariantData D) ↔
      11/9*a ≤ mass + Real.log Real.pi + (Real.log 2 + gap D)/3) := by
  intro mass
  have hm : ∑ p ∈ shellPrimes D, primeShellMass D p = mass :=
    shellMass_eq_torsionShellSum D (by decide : 0 < 42) S hout
  have hn : nC D = 3 := by simp [nC,hℓ]
  rw [ssIneq_iff_primeShellMass,variant_iff_primeShellMass_add_gap,hn,sFactor_eq (by decide),hℓ,ha,hm]
  norm_num
  constructor <;> constructor <;> intro h <;> linarith

end

end MochizukiABC
