import MochizukiABC.OrbitLattice
import MochizukiABC.ThetaPowerDescent

/-! # The (Ind2) gain on a marked place

For a marked pole of multiplicity m, the numerator of the fractional theta
order reduces to m k² modulo the auxiliary prime. The half-system of labels
gives distinct nonzero residues, hence a lower bound after averaging. -/

namespace MochizukiABC

open Iut Iut.LocalConstruct Iut.Wall Iut.WallEquiv Iut.LocalTheory NumberField

noncomputable section
variable (D : InitialThetaData.{0})

private theorem label_lt_aux (i : Fin (nC D)) : i.val + 1 < D.ℓ := by
  have hi := i.isLt
  change i.val < (D.ℓ - 1) / 2 at hi
  omega

private def labelResidue (m : ℕ) (i : Fin (nC D)) := m * (i.val+1)^2 % D.ℓ

private theorem labelResidue_pos {m : ℕ} (hm : ¬ D.ℓ ∣ m) (i : Fin (nC D)) :
    0 < labelResidue D m i := by
  apply Nat.pos_of_ne_zero
  intro h
  have hd := Nat.dvd_of_mod_eq_zero h
  exact D.prime.ℓ_prime.not_dvd_mul hm
    (fun h => (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (label_lt_aux D i))
      (D.prime.ℓ_prime.dvd_of_dvd_pow h)) hd

private theorem labelResidue_injective {m : ℕ} (hm : ¬ D.ℓ ∣ m) :
    Function.Injective (labelResidue D m) := by
  haveI : Fact D.ℓ.Prime := ⟨D.prime.ℓ_prime⟩
  have hm' : (m : ZMod D.ℓ) ≠ 0 := fun h => hm ((ZMod.natCast_eq_zero_iff m D.ℓ).mp h)
  intro i j hij
  have h := congrArg (fun a : ℕ => (a : ZMod D.ℓ)) hij
  unfold labelResidue at h
  simp only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hm' h) with hp | hn
  · have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp hp
    have := he.eq_of_lt_of_lt (label_lt_aux D i) (label_lt_aux D j)
    exact Fin.ext (by omega)
  · have hz : ((i.val + 1 + (j.val + 1) : ℕ) : ZMod D.ℓ) = 0 := by
      rw [Nat.cast_add,hn,neg_add_cancel]
    have hi := i.isLt
    have hj := j.isLt
    change _ < (D.ℓ - 1) / 2 at hi hj
    exact False.elim ((Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      ((ZMod.natCast_eq_zero_iff _ _).mp hz))

private theorem double_residue_sum_ge {m : ℕ} (hm : ¬ D.ℓ ∣ m) :
    nC D * (nC D + 1) ≤ 2 * ∑ i, labelResidue D m i := by
  classical
  let n := nC D
  let f := labelResidue D m
  let S := Finset.univ.image f
  have hcard : S.card = n := by simp [S,f,n,Finset.card_image_of_injective _ (labelResidue_injective D hm)]
  let r := S.orderEmbOfFin hcard
  have hpos (i : Fin n) : 0 < r i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i)
    exact hj ▸ labelResidue_pos D hm j
  have hmin (j : ℕ) (hj : j < n) : j+1 ≤ r ⟨j,hj⟩ := by
    induction j with
    | zero => exact hpos _
    | succ j ih =>
      have hprev := ih (by omega)
      have hinc := r.strictMono (show (⟨j,by omega⟩ : Fin n) < ⟨j+1,hj⟩ from Nat.lt_succ_self j)
      omega
  have hsum : ∑ i : Fin n, r i = ∑ i : Fin n, f i := by
    calc _ = ∑ a ∈ S, a := by
               conv_rhs => rw [← S.map_orderEmbOfFin_univ hcard]
               exact (Finset.sum_map _ _ id).symm
         _ = _ := Finset.sum_image (labelResidue_injective D hm).injOn
  have hbound := (Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => hmin i.val i.isLt)).trans_eq hsum
  have htri : (∑ i : Fin n, (i.val+1)) * 2 = n * (n+1) := by
    have h := Finset.sum_range_id_mul_two (n+1)
    rw [Finset.sum_range_succ', add_zero] at h
    rw [Fin.sum_univ_eq_sum_range (fun j => j+1) n]
    simpa only [Nat.add_sub_cancel,Nat.mul_comm] using h
  rw [← htri]
  simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 hbound

/-- Every marked place contributes at least its nonzero square residue
times log p divided by 2ℓe, where e belongs to the field of moduli. -/
theorem marked_residue_le_placeOrbitGain {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad)
    (i : Fin (nC D)) :
    let w := D.V.sectFin v
    let p : Nat.Primes := ⟨residueChar v,residueChar_prime v⟩
    ((moduliPoleOrder D v * (i.val+1)^2 % D.ℓ : ℕ) : ℝ) /
        (2 * D.ℓ * ramIdx D.Fmod v) * Real.log p ≤
      placeOrbitGain p w (D.qroot w ^ (i.val+1)^2) := by
  intro w p
  have hw : residueChar w = p := D.placeSect.residueChar_fin v
  have hg := fract_le_placeOrbitGain w hw (pow_ne_zero ((i.val+1)^2) (D.qroot_ne_zero w))
  let a := moduliPoleOrder D v * (i.val+1)^2
  let b := 2 * D.ℓ * ramIdx D.Fmod v
  have hord : ordp D.Kt w (D.qroot w ^ (i.val+1)^2) = (a : ℝ) / b := by
    rw [ordp_pow',D.ordp_qroot_sect,(marked_moduliPole D hv).2.2]
    dsimp [a,b]
    push_cast
    ring
  rw [hord,Int.fract_div_natCast_eq_div_natCast_mod] at hg
  have hdiv : D.ℓ ∣ b := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hr : a % D.ℓ ≤ a % b := (Nat.mod_mod_of_dvd a hdiv) ▸ Nat.mod_le (a % b) D.ℓ
  apply le_trans _ hg
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  have hb : (b : ℝ) = 2 * D.ℓ * ramIdx D.Fmod v := by simp [b]
  rw [← hb]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hr) (Nat.cast_nonneg _)

/-- Every procession label has a strictly positive local gain at every marked
place, including places where the tame exact formula does not apply. -/
theorem marked_placeOrbitGain_pos {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad) (i : Fin (nC D)) :
    let w := D.V.sectFin v
    let p : Nat.Primes := ⟨residueChar v,residueChar_prime v⟩
    0 < placeOrbitGain p w (D.qroot w ^ (i.val+1)^2) := by
  apply lt_of_lt_of_le _ (marked_residue_le_placeOrbitGain D hv i)
  apply mul_pos (div_pos _ (mul_pos (mul_pos (by norm_num) D.ℓ_pos) (by exact_mod_cast ramIdx_pos' v)))
    (Real.log_pos (by exact_mod_cast (residueChar_prime v).one_lt))
  exact_mod_cast labelResidue_pos D (marked_moduliPole D hv).2.1 i

private theorem marked_le_capsule {v : FinitePlace D.Fmod} (i : Fin (nC D)) :
    let p : Nat.Primes := ⟨residueChar v,residueChar_prime v⟩
    let u : Fiber D.Fmod (.finite p) := (fiberFiniteEquiv D.Fmod p).symm ⟨v,rfl⟩
    weight D.Fmod (.finite p) u * placeOrbitGain p (D.V.sectFin v)
      (D.qroot (D.V.sectFin v) ^ (i.val+1)^2) ≤ ∑ᶠ t, gapHullAt D i t := by
  intro p u
  have hu : fiberPlace D.Fmod u = v := congrArg Subtype.val ((fiberFiniteEquiv D.Fmod p).apply_symm_apply _)
  have he : sectPlace D.placeSect u = D.V.sectFin v := congrArg D.V.sectFin hu
  apply le_trans _ (single_le_finsum (.finite p) (finite_support_gapHullAt D i) (gapHullAt_nonneg D i))
  rw [gapHullAt_eq_placeSum,← he]
  apply Finset.single_le_sum (f := fun z : Fiber D.Fmod (.finite p) => weight D.Fmod _ z *
    placeOrbitGain p (sectPlace D.placeSect z) (D.qroot (sectPlace D.placeSect z) ^ (i.val+1)^2))
    (fun z _ => mul_nonneg (weight_pos D.Fmod _ z).le ?_) (Finset.mem_univ u)
  exact (mul_nonneg (Int.fract_nonneg _) (Real.log_natCast_nonneg _)).trans
    (fract_le_placeOrbitGain _ (residueChar_sectPlace D.placeSect z) (pow_ne_zero _ (D.qroot_ne_zero _)))

/-- A fixed marked place gives a lower bound on the full global gap which
remains positive as the auxiliary prime grows when its weight and
ramification in the field of moduli stay fixed. -/
theorem marked_mean_le_gap {v : FinitePlace D.Fmod} (hv : v ∈ D.VBad) :
    let p : Nat.Primes := ⟨residueChar v,residueChar_prime v⟩
    let u : Fiber D.Fmod (.finite p) := (fiberFiniteEquiv D.Fmod p).symm ⟨v,rfl⟩
    weight D.Fmod (.finite p) u * Real.log p * (D.ℓ+1) /
      (8 * D.ℓ * ramIdx D.Fmod v) ≤ gap D := by
  intro p u
  let C := weight D.Fmod (.finite p) u * Real.log p / (2 * D.ℓ * ramIdx D.Fmod v)
  let r := labelResidue D (moduliPoleOrder D v)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (weight_pos _ _ _).le (Real.log_natCast_nonneg _))
    (by positivity)
  have hlocal (i : Fin (nC D)) : (r i : ℝ) * C ≤ ∑ᶠ t, gapHullAt D i t := by
    apply le_trans _ (marked_le_capsule D (v := v) i)
    have h := mul_le_mul_of_nonneg_left (marked_residue_le_placeOrbitGain D hv i) (weight_pos D.Fmod (.finite p) u).le
    apply le_trans (le_of_eq _) h
    dsimp only [C,r,labelResidue]
    ring
  have htri : (nC D : ℝ) * (nC D + 1) ≤ 2 * ∑ i, (r i : ℝ) := by
    exact_mod_cast double_residue_sum_ge D (marked_moduliPole D hv).2.1
  have hℓ : 2 * (nC D : ℝ) + 1 = D.ℓ := by
    exact_mod_cast Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  rw [← Finset.sum_mul] at hsum
  have he : (0 : ℝ) < ramIdx D.Fmod v := by exact_mod_cast ramIdx_pos' v
  have hell : (0 : ℝ) < D.ℓ := D.ℓ_pos
  calc _ = ((nC D : ℝ) + 1) / 2 * C := by
             dsimp only [C]
             field_simp
             rw [show (D.ℓ : ℝ)+1 = 2*((nC D : ℝ)+1) by linarith only [hℓ]]
             ring
       _ ≤ gap D := by
             rw [gap_eq,le_div_iff₀ (show (0 : ℝ) < nC D by exact_mod_cast nC_pos D)]
             linarith only [mul_le_mul_of_nonneg_right htri hC,hsum]

/-- The (Ind2) gap of the designated full lattice model is strictly positive
on every initial datum. -/
theorem designated_ind2_gap_pos : 0 < gap D := by
  obtain ⟨v,hv⟩ := D.global.bad_nonempty
  rw [gap_eq]
  refine div_pos (Finset.sum_pos (fun i _ => ?_) ⟨⟨0,nC_pos D⟩,Finset.mem_univ _⟩)
    (by exact_mod_cast nC_pos D)
  exact (mul_pos (weight_pos _ _ _) (marked_placeOrbitGain_pos D hv i)).trans_le
    (marked_le_capsule D (v := v) i)

theorem weightedPowerDifference_pos (J : ℚ) (hJ : D.E.j = (J : D.F)) : 0 < weightedPowerDifference D := by
  rw [weightedPowerDifference_eq_gap D J hJ]
  exact designated_ind2_gap_pos D

end
end MochizukiABC
