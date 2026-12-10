import MochizukiABC.CapsuleFamily

/-! # Exact averaged comparison on squarefree seventh-power triples -/
namespace MochizukiABC
open Iut Iut.Tripod Iut.Wall Iut.LogLink Iut.ThetaLink UniqueFactorizationMonoid
noncomputable section

/-- Removing 2 and the auxiliary prime costs at most their product squared
in the radical-cube test, since their first powers disappear on both sides. -/
theorem retained_prime_product_of_radical_margin {a b ℓ : ℕ} (ha : 0 < a) (hb : 0 < b) (h7 : 7 ≤ ℓ)
    (h : (2*ℓ)^2 * (a*b*(a+b)) ≤ radical (a*b*(a+b)) ^ 3) :
    (∏ p ∈ triplePrimes a b ℓ, p ^ padicValNat p (a*b*(a+b))) ≤
      (∏ p ∈ triplePrimes a b ℓ, p)^3 := by
  classical
  let N := a*b*(a+b)
  let S := triplePrimes a b ℓ
  let E := N.primeFactors \ S
  let e := ∏ p ∈ E, p
  let r := ∏ p ∈ S, p
  let P := ∏ p ∈ S, p ^ padicValNat p N
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : S ⊆ N.primeFactors := Finset.filter_subset _ _
  have hE : E ⊆ {2,ℓ} := by
    intro p hp
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hp
    by_contra hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    exact hnot (Finset.mem_filter.mpr ⟨hmem,hn⟩)
  have hep : 0 < e := Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  have he : e ≤ 2*ℓ := by
    have hlim := Finset.prod_le_prod_of_subset_of_one_le' (f := id) hE
      (fun p hp _ => by simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl|rfl <;> dsimp <;> omega)
    simpa [e,show 2 ≠ ℓ by omega] using hlim
  have hrad : e*r = radical N := by rw [Nat.radical_eq_prod_primeFactors]; exact Finset.prod_sdiff hs
  have hpow : e*P ≤ N := by
    calc _ ≤ (∏ p ∈ E, p ^ padicValNat p N) * P := by
           apply Nat.mul_le_mul_right
           apply Finset.prod_le_prod' (fun p hp => ?_)
           have hp' := Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1
           haveI : Fact (Nat.Prime p) := ⟨hp'.1⟩
           exact (pow_one p).symm.le.trans (Nat.pow_le_pow_right hp'.1.pos
             (one_le_padicValNat_of_dvd hp'.2.2 hp'.2.1))
         _ = ∏ p ∈ N.primeFactors, p ^ padicValNat p N := Finset.prod_sdiff hs
         _ = N := by
           apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization hN.ne').symm
           apply Finset.prod_congr rfl
           intro p hp
           rw [Nat.factorization_def N (Nat.prime_of_mem_primeFactors hp)]
  have hfull : (2*ℓ)^2*N ≤ radical N^3 := h
  have hcancel : P*e^3 ≤ r^3*e^3 := calc
    _ = e^2*(e*P) := by ring
    _ ≤ (2*ℓ)^2*N := Nat.mul_le_mul (Nat.pow_le_pow_left he 2) hpow
    _ ≤ _ := hfull.trans_eq (by rw [← hrad]; ring)
  exact Nat.le_of_mul_le_mul_right hcancel (pow_pos hep _)

/-- Necessary integer conditions for the negative signed-hull branch of
Corollary 3.12 on a primitive rational triple. -/
theorem rational_rhs_neg_requires_radical_excess {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) {ℓ : ℕ} (hp : ℓ.Prime) (A : AdmissibleLegendrePrime (triplePoint a b ha hb) hp) :
    let D := thetaDataOf tripodProviders (triplePoint a b ha hb) hp A.seven A.sl2 A.nondiv A.bad A.core
    D.rhsData.rhs < 0 → ℓ^3 < 8*(a+b) ∧ radical (a*b*(a+b))^3 < (2*ℓ)^2*(a*b*(a+b)) := by
  intro D hneg
  have hfail : ¬ archimedeanShellVolume ℓ ≤ D.rhsData.rhs :=
    fun h => (not_lt_of_ge ((archimedeanShellVolume_pos ℓ).le.trans h)) hneg
  constructor <;> apply lt_of_not_ge <;> intro h
  · exact hfail (rationalThetaData_archShell_le_rhs_of_sum_le_aux_cube tripodProviders ha hb hab
      hp A.seven A.sl2 A.nondiv A.bad A.core h)
  · have hq := (rationalThetaData_tateConductor_iff tripodProviders ha hb hab hp
      A.seven A.sl2 A.nondiv A.bad A.core).mpr (retained_prime_product_of_radical_margin ha hb A.seven h)
    exact hfail (archShell_le_rhs_of_tateConductor D hq)

/-- On a balanced primitive triple with both outer terms seventh powers,
squarefreeness of the product of their bases and the middle term suffices
for the exact averaged hull comparison at every admissible auxiliary prime. -/
theorem seventhPower_recovery_of_squarefree {u v b : ℕ} (hu : 0 < u) (hb : 0 < b)
    (hv : 64 ≤ v) (heq : u^7+b=v^7) (hbal : v^7 ≤ 4*b)
    (hab : (u^7).Coprime b) (hsf : Squarefree (u*v*b)) :
    ∀ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime (triplePoint (u^7) b (pow_pos hu _) hb) hp),
      let D := thetaDataOf tripodProviders (triplePoint (u^7) b (pow_pos hu _) hb)
        hp A.seven A.sl2 A.nondiv A.bad A.core
      SimultaneousInputVolume D ∧ Corollary312Variant (concreteVariantData D) ∧ archimedeanShellVolume ℓ ≤ D.rhsData.rhs := by
  intro ℓ hp A D
  by_cases hbig : 8*v^7 ≤ ℓ^3
  · have h := rationalThetaData_exact_of_sum_le_aux_cube tripodProviders (pow_pos hu _) hb hab hp A.seven
      A.sl2 A.nondiv A.bad A.core (by rwa [heq])
    exact ⟨h.2.1,h.2.2,rationalThetaData_archShell_le_rhs_of_sum_le_aux_cube
      tripodProviders (pow_pos hu _) hb hab hp A.seven A.sl2 A.nondiv A.bad A.core (by rwa [heq])⟩
  suffices h : (2*ℓ)^2 * (u^7*b*(u^7+b)) ≤ radical (u^7*b*(u^7+b)) ^ 3 by
    have hprod := retained_prime_product_of_radical_margin (pow_pos hu 7) hb A.seven h
    have hq := (rationalThetaData_tateConductor_iff tripodProviders (pow_pos hu _) hb hab hp
      A.seven A.sl2 A.nondiv A.bad A.core).mpr hprod
    exact ⟨simultaneousInputVolume_of_tateConductor D hq, rationalThetaData_variant_of_prime_product
      tripodProviders (pow_pos hu _) hb hab hp A.seven A.sl2 A.nondiv A.bad A.core hprod,
      archShell_le_rhs_of_tateConductor D hq⟩
  let t := u*v
  let N := u^7*b*(u^7+b)
  have hN : N = t^7*b := by dsimp only [N,t]; rw [heq]; ring
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hdiv : t*b ∣ N := by rw [hN]; exact Nat.mul_dvd_mul (dvd_pow_self t (by decide : 7 ≠ 0)) dvd_rfl
  have hr : t*b ≤ radical N := Nat.le_of_dvd (Nat.pos_of_ne_zero (by simp))
    ((dvd_radical_iff hsf.isRadical hNpos.ne').mpr hdiv)
  have huv : u ≤ v := by
    by_contra! hf
    have := Nat.pow_lt_pow_left hf (by decide : 7 ≠ 0)
    omega
  have hsize : 2*ℓ*t^2 ≤ b := by
    have ht : t ≤ v^2 := by dsimp [t]; rw [pow_two]; exact Nat.mul_le_mul_right _ huv
    have hv0 : 0 < v := by omega
    have hlarge : v^3 ≤ 8*ℓ → 8*v^7 ≤ ℓ^3 := by
      intro h
      have hm : 4096 ≤ v^2 := by simpa using Nat.pow_le_pow_left hv 2
      have hh := Nat.pow_le_pow_left h 3
      have hmul := Nat.mul_le_mul_right (v^7) hm
      nlinarith only [hh,hmul]
    have hbound : 8*ℓ ≤ v^3 := by by_contra! hn; exact hbig (hlarge hn.le)
    have h8 : 4*(2*ℓ*t^2) ≤ 4*b := calc
      _ = (8*ℓ)*t^2 := by ring
      _ ≤ v^3*(v^2)^2 := Nat.mul_le_mul hbound (Nat.pow_le_pow_left ht 2)
      _ = v^7 := by ring
      _ ≤ 4*b := hbal
    omega
  change (2*ℓ)^2*N ≤ radical N^3
  calc _ = (2*ℓ*t^2)^2 * (t^3*b) := by rw [hN]; ring
       _ ≤ b^2*(t^3*b) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize 2)
       _ = (t*b)^3 := by ring
       _ ≤ _ := Nat.pow_le_pow_left hr 3

/-- The member m = 5 of the one-parameter family meets the squarefreeness
condition. This finite certificate gives averaged recovery at every admissible prime. -/
theorem squarefree_seventhPower_155_177 : Squarefree (155*177*(177^7-155^7) : ℕ) := by
  let S : Finset ℕ := {2,3,5,11,31,59,71,463,26839,169667}
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hr : radical (∏ p ∈ S, p) = ∏ p ∈ S, p := by
    rw [Nat.radical_eq_prod_primeFactors,Nat.primeFactors_prod hp]
  have h : Squarefree (radical (∏ p ∈ S, p)) := squarefree_radical
  rw [hr] at h
  exact (show (∏ p ∈ S, p) = 155*177*(177^7-155^7) by decide) ▸ h

private theorem le_allLabelHull_of_inHullOfImage (D : InitialThetaData.{0}) {U : Region D}
    (h : InHullOfImage D U) : ∀ i, U i ≤ D.rhsDataLit.thetaHull i := by
  obtain ⟨l,hl⟩ := h
  let n := nC D
  let T := InitialThetaData.litLabels n
  let ht := InitialThetaData.litLabels_nonempty n
  have hadm (i : Fin n) : (LocalTheory.hull D.placeSect n).IsAdmissible (D.thetaPilotOn n T ht i) :=
    fun v => ⟨_, D.thetaComponentOn_admissible n i (T i) (ht i) v, rfl⟩
  intro i v
  exact (hl i v).trans (((LocalTheory.hull D.placeSect n).hullAdmissible_mono
    (thetaImage_isAdmissible D l i) (hadm i) (D.thetaPilotOn_mono n _ ht (fun _ => Set.subset_univ _) i)) v)

/-- Above a single threshold in the denominator, the fixed optimal input recovers
the marked mean for every full Kummer transport, while every output falls short
in the last capsule. The hypotheses are elementary conditions on two integers. -/
theorem seventhPower_mean_and_lastCapsule :
    ∃ V : ℝ, ∀ {u v b : ℕ} (hu : 0 < u) (hb : 0 < b), V < v →
      u^7+b = v^7 → v^7 ≤ 4*u^7 → v^7 ≤ 4*b → u%4 = 3 → v%4 = 1 →
      Squarefree (u*v*b) →
      let x := triplePoint (u^7) b (pow_pos hu _) hb
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ ℓ (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          LastCapsuleShortfall x ℓ D ∧ Corollary312Variant (concreteVariantData D) ∧
          archimedeanShellVolume ℓ ≤ D.rhsData.rhs ∧
          ∀ (L : LogThetaLattice D) (K : FullKummer L) (a b : ℤ × ℤ) (B : K.toLatticeKummer.model.alg.BPSA)
            (choice : K.toLatticeKummer.model.alg.Choice B a),
            let out := K.transport a b (K.toLatticeKummer.model.alg.out choice (optimalPilotInput D))
            logVol D out = logVol D (qRegion D) ∧ ∃ i, tripodProviders.h x/8000 < capsuleVolume D out i := by
  obtain ⟨H, hH⟩ := eventually_lastCapsule_shortfall_of_conductor
  obtain ⟨c,hc⟩ := (legendreHeight tripodProviders QuadraticLegendre.compact).2
  refine ⟨max 64 (Real.exp (H/6+c)), ?_⟩
  intro u v b hu hb hsize heq hca hcb hu4 hv4 hsf x
  have hv : 64 ≤ v := by exact_mod_cast (le_max_left _ _).trans hsize.le
  have huv : u.Coprime v := Nat.coprime_of_squarefree_mul hsf.of_mul_left
  have hac : (u^7).Coprime (u^7+b) := heq ▸ (huv.pow_left _).pow_right _
  have hab : (u^7).Coprime b := Nat.coprime_self_add_right.mp hac
  have ha4 : u^7%4 = 3 := by rw [Nat.pow_mod,hu4]
  have hc4 : v^7%4 = 1 := by rw [Nat.pow_mod,hv4]
  have hx : x ∈ QuadraticLegendre.compact.set := by
    constructor
    · intro w hw
      apply triplePoint_dyadic_bound (pow_pos hu _) hb ⟨u^7/2, by omega⟩ ⟨b/4, by omega⟩
        (show b = 2*(b/2) by omega) w (by simpa [QuadraticLegendre.compact] using hw)
    · exact balanced_archimedean (pow_pos hu _) hb (heq ▸ hca) (heq ▸ hcb)
  have hl := log_den_le_htCan_triple (pow_pos hu _) hb hac
  rw [heq,Nat.cast_pow,Real.log_pow] at hl
  change 7*Real.log (v:ℝ) ≤ htCan x at hl
  have hvpos : 0 < (v:ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hg := (Real.lt_log_iff_exp_lt hvpos).mpr ((le_max_right _ _).trans_lt hsize)
  have hcan : htCan x ≤ (1/6:ℝ)*tripodProviders.h x+c := hc x hx
  have hhigh : H < tripodProviders.h x := by linarith only [hg,hl,hcan,Real.log_natCast_nonneg v]
  obtain ⟨hsel,hall⟩ := hH x hx (deg_ratPt _ _) hhigh (seventhPower_conductor_le hu hb heq hac)
  refine ⟨hsel,fun ℓ s => ?_⟩
  obtain ⟨A,hmiss⟩ := hall ℓ s
  let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
  obtain ⟨hsim,hvar,hpos⟩ := seventhPower_recovery_of_squarefree hu hb hv heq hcb hab hsf ℓ s.prime A
  refine ⟨A,hmiss,hvar,hpos,fun L K a b B choice => ?_⟩
  have hcost := (simultaneousInputVolume_iff_ss D).mp hsim
  have hvol := fullKummer_optimalPilotInput_error D K a b choice
  rw [max_eq_left (sub_nonpos.mpr hcost),abs_eq_zero,sub_eq_zero,fullKummer_transport_qRegion] at hvol
  obtain ⟨hU,hI⟩ := fullKummer_transport_realisation D K a b choice (optimalPilotInput D)
  exact ⟨hvol.symm, (hmiss.1 _ hU (le_allLabelHull_of_inHullOfImage D hI)).2 hvol.le⟩

end
end MochizukiABC
