import MochizukiABC.TripodPoleBalance
import MochizukiABC.LocalPoleComparison
import MochizukiABC.LegendreCuspOrder

namespace MochizukiABC

open Iut Iut.Tripod NumberField

/-- Specialization to a Legendre curve removes precisely the fibers at 2 and at ℓ.
Both the local Tate order and the local-degree weight are computed on the original curve. -/
theorem localPoleBalance_eq_retained (x : Pt) {ℓ : ℕ} {hp : ℓ.Prime}
    (A : AdmissibleLegendrePrime x hp) (u : ℝ) :
    let P := tripodProviders
    let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
    localPoleBalance D u =
      ∑ w ∈ (oddTatePlaces P x).filter (fun v => residueChar v ≠ ℓ), tatePoleTerm P x u w := by
  classical
  let P := tripodProviders
  let C := P.curve x
  let D := thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core
  let S := D.bad_finite.toFinset
  have hset : S = (oddTatePlaces P x).filter (fun v => residueChar v ≠ ℓ) := by
    refine @Finset.ext (FinitePlace (P.curve x).F) S _ (fun w => ?_)
    refine D.bad_finite.mem_toFinset.trans ?_
    change w ∈ badPlacesOver (P.curve x).F (P.curve x).E ((P.curve x).VBadOf ℓ) ↔
      w ∈ (oddTatePlaces P x).filter (fun v => residueChar v ≠ ℓ)
    rw [Finset.mem_filter,oddTatePlaces,Finset.mem_filter]
    rw [(P.curve x).badPlacesOver_VBadOf (P.arith x),Set.mem_setOf_eq]
    exact ⟨fun ⟨hm,h2,hl⟩ => ⟨⟨(mem_localData_bad_iff P x w).mpr hm,h2⟩,hl⟩,
      fun ⟨⟨hm,h2⟩,hl⟩ => ⟨(mem_localData_bad_iff P x w).mp hm,h2,hl⟩⟩
  have hq (w : FinitePlace C.F) (hw : w ∈ S) :
      D.qOrder w (D.bad_finite.mem_toFinset.mp hw) = (P.localData x).hv w := by
    have hbad : w ∈ badPlacesOver C.F C.E (C.VBadOf ℓ) := D.bad_finite.mem_toFinset.mp hw
    have hm := C.mem_badAll_of_mem_badPlacesOver hbad
    rw [localData_hv_eq P x hm]
    exact C.thetaData_qOrder (P.arith x) (P.tate x) hp A.seven (P.modRep x ℓ hp)
      A.sl2 A.nondiv A.bad A.core w hbad
  calc
    localPoleBalance D u = ∑ w ∈ S.attach, tatePoleTerm P x u w.1 := by
      apply Finset.sum_congr rfl
      intro w _
      unfold tatePoleTerm
      rw [hq w.1 w.2]
      rfl
    _ = ∑ w ∈ S, tatePoleTerm P x u w := Finset.sum_attach S _
    _ = _ := congrArg (fun T => ∑ w ∈ T, tatePoleTerm P x u w) hset

/-- The signed excess can be computed from the valuations of λ and λ−1 at the
three cusps, including in ramified fields of definition. -/
theorem tripodPoleBalance_eq_cuspDepth (P : CurveProviders) (x : Pt) (u : ℝ) :
    tripodPoleBalance P x u = ∑ w ∈ oddTatePlaces P x, placeWeight (P.curve x).F w *
      (2 * (legendreCuspDepth (w.maximalIdeal.valuation _) (genC' P x) : ℝ) /
        ramIdx (P.curve x).F w * Real.log (residueChar w) -
        6 * max (Real.log (residueChar w)) (Real.log u - Real.log 2)) := by
  classical
  apply Finset.sum_congr rfl
  intro w hw
  have hm := (mem_localData_bad_iff P x w).mp (Finset.mem_filter.mp hw).1
  have ho := qOrder_eq_twice_legendreCuspDepth P x w (Finset.mem_filter.mp hw).2 hm
  unfold tatePoleTerm
  rw [localData_hv_eq P x hm]
  have he : ((P.curve x).tateInputs.qOrder w hm : ℝ) =
      2 * (legendreCuspDepth (w.maximalIdeal.valuation _) (genC' P x) : ℝ) := by exact_mod_cast ho
  rw [he]

/-- A signed bound computed before choosing the auxiliary prime controls its
pilot deficit. The extra 6 log ℓ accommodates the entire missing fiber. -/
theorem pilotDeficit_le_tripodPoleBalance (x : Pt) {ℓ : ℕ} {hp : ℓ.Prime}
    (A : AdmissibleLegendrePrime x hp) {u : ℝ} (hu : 0 < u) (hul : u ≤ ℓ) :
    let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
    pilotDeficit D ≤ ((ℓ:ℝ)+1-12/ℓ)/24 * (tripodPoleBalance tripodProviders x u+6*Real.log ℓ) := by
  let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
  have h := pilotDeficit_le_localPoleBalance D hu hul
  rw [localPoleBalance_eq_retained x A u] at h
  have hl : (7:ℝ) ≤ ℓ := by exact_mod_cast A.seven
  have hl0 : (0:ℝ) < ℓ := by linarith
  have hk : 0 ≤ (ℓ:ℝ)+1-12/ℓ := by
    rw [le_sub_iff_add_le,zero_add,div_le_iff₀ hl0]
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_left (retained_tatePoleTerm_le tripodProviders x hu hul)
    (by positivity))

/-- Each sufficiently high point satisfying the signed sum bound has an actual
admissible prime with all four error bounds required by Theorem 1.10. -/
theorem exists_prime_of_tripodPoleBalance (K : CompactlyBounded) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      let h := tripodProviders.h x
      tripodPoleBalance tripodProviders x ((t/10)*h) ≤ t*h →
        ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
          let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
          1/(ℓ:ℝ) ≤ t ∧ (t/10)*h ≤ ℓ ∧ (ℓ:ℝ) ≤ t*h ∧ h-D.qPilot.logQ ≤ t*h ∧
            pilotDeficit D ≤ t*h*((ℓ:ℝ)+9) := by
  obtain ⟨H,hH⟩ := exists_admissible_linear_prime K d ht
  refine ⟨max H (10/t^2),?_⟩
  intro x hx hhigh h hs
  have hsq := lt_of_le_of_lt (le_max_right _ _) hhigh
  have hh : 0 < h := (show 0 < 10/t^2 by positivity).trans hsq
  have hlow := (div_lt_iff₀ (sq_pos_of_pos ht)).mp hsq
  obtain ⟨ℓ,hp,A,hlo,hhi,_,hQ⟩ := hH x hx ((le_max_left _ _).trans_lt hhigh)
  have hl : (0:ℝ) < ℓ := by exact_mod_cast hp.pos
  have hinv : 1/(ℓ:ℝ) ≤ t := (div_le_iff₀ hl).mpr (by
    linarith only [hlow,mul_le_mul_of_nonneg_left hlo ht.le])
  let D := thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core
  refine ⟨ℓ,hp,A,hinv,hlo,hhi,sub_le_iff_le_add'.mpr hQ,?_⟩
  have h7 : (7:ℝ) ≤ ℓ := by exact_mod_cast A.seven
  have hk : 0 ≤ (ℓ:ℝ)+1-12/ℓ := by
    rw [le_sub_iff_add_le,zero_add,div_le_iff₀ hl]
    nlinarith
  have hbnd : tripodPoleBalance tripodProviders x ((t/10)*h) + 6*Real.log ℓ ≤ 7*(t*h) := by
    linarith only [hs,Real.log_le_self hl.le,hhi]
  have hdef := pilotDeficit_le_tripodPoleBalance x A (show 0 < (t/10)*h by positivity) hlo
  have hcoef : (ℓ:ℝ)+1-12/ℓ ≤ (ℓ:ℝ)+1 := sub_le_self _ (div_nonneg (by norm_num) hl.le)
  change pilotDeficit D ≤ _
  change pilotDeficit D ≤ _ at hdef
  linarith only [hdef,mul_le_mul_of_nonneg_left hbnd hk,
    mul_le_mul_of_nonneg_right hcoef (mul_nonneg ht.le hh.le),
    mul_nonneg (mul_nonneg ht.le hh.le) hl.le, mul_nonneg ht.le hh.le]

/-- The canonical height bound holds unconditionally on the points where the
signed excess is small. Both the threshold fraction and additive constant
are uniform over the compact set at the chosen degree bound. -/
theorem canonicalHeight_of_small_pole_excess (K : CompactlyBounded) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∃ B : ℝ, ∀ x ∈ K.set ∩ ptLE d,
      let h := tripodProviders.h x
      tripodPoleBalance tripodProviders x ((t/10)*h) ≤ t*h →
        htCan x ≤ (1+ε)*(logDiff x+logCond x)+B := by
  apply canonicalHeight_of_tateHeight_on K d (R := 21+20*552960*(d:ℝ))
    (C := 20*primeCountingBoundExplicit.η) hε (by positivity)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) d])
    (fun t x => tripodPoleBalance tripodProviders x ((t/10)*tripodProviders.h x) ≤ t*tripodProviders.h x)
  intro t ht
  obtain ⟨H, hh⟩ := exists_prime_of_tripodPoleBalance K d ht
  refine ⟨H, fun x hx hhigh hs => ?_⟩
  obtain ⟨ℓ, hp, A, hi, _, hl, ho, hd⟩ := hh x hx hhigh hs
  exact height_le_of_flexiblePrime x hx.2 A ht.le hi hl ho hd

/-- To obtain classical ABC it suffices to prove the height estimate on the
remaining points where the signed odd-place excess is a positive fraction of h. -/
theorem abc_of_height_bound_on_pole_excess
    (outside : ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
        let h := tripodProviders.h x
        t*h < tripodPoleBalance tripodProviders x ((t/10)*h) →
          h ≤ 6*(logDiff x+logCond x) + t*h) : ABC := by
  apply abc_iff_classical.mpr
  apply classicalABC_of_statementI
  apply statementI_of_statementII
  apply statementII_of_uniform_tateHeight_bound (fun d => 21+20*552960*(d:ℝ))
    (20*primeCountingBoundExplicit.η)
  · intro d
    constructor
    · positivity
    · linarith only [Nat.cast_nonneg (α:=ℝ) d]
  intro K d t ht
  obtain ⟨H,hH⟩ := exists_prime_of_tripodPoleBalance K d ht
  obtain ⟨B,hB⟩ := outside K d t ht
  refine ⟨max H B,fun x hx hh => ?_⟩
  let h := tripodProviders.h x
  by_cases hs : tripodPoleBalance tripodProviders x ((t/10)*h) ≤ t*h
  · obtain ⟨ℓ,hp,A,hi,_,hl,ho,hd⟩ := hH x hx ((le_max_left _ _).trans_lt hh) hs
    exact height_le_of_flexiblePrime x hx.2 A ht.le hi hl ho hd
  · have he := hB x hx ((le_max_right _ _).trans_lt hh) (lt_of_not_ge hs)
    have hh0 : 0 ≤ h := (tripodProviders.localData x).height_nonneg
    have hY := add_nonneg (logDiff_nonneg x) (logCond_nonneg x)
    have hη := primeCountingBoundExplicit.one_lt_η
    change h ≤ _ at he
    change h/6 ≤ _
    linarith only [he,hη, mul_nonneg (show 0 ≤ 20*(d:ℝ)*t by positivity) hY,
      mul_nonneg (show (0:ℝ) ≤ 20*552960*d by positivity) (mul_nonneg ht.le hh0),
      mul_nonneg ht.le hh0]

/-- Any failure of ABC would require unbounded points in one compact family
of one bounded degree, simultaneously violating both signed estimates. -/
theorem not_abc_forces_unbounded_pole_excess (hnot : ¬ ABC) :
    ∃ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t ∧ ∀ H : ℝ,
      ∃ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x ∧
        t*tripodProviders.h x < tripodPoleBalance tripodProviders x ((t/10)*tripodProviders.h x) ∧
        6*(logDiff x+logCond x)+t*tripodProviders.h x < tripodProviders.h x := by
  classical
  by_contra! hn
  apply hnot
  apply abc_of_height_bound_on_pole_excess
  intro K d t ht
  exact hn K d t ht

end MochizukiABC
