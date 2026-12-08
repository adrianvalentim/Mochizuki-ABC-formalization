import Iut.WallEquiv.VcI

/-!
# Archimedean log-volume of the holomorphic hull

In the archimedean packet of IUT III, Proposition 3.2(ii), the log-shell
is a Euclidean ball in the tensor-product metric. The holomorphic hull is
a polydisc in the coordinates given by the complex algebra characters.
For a capsule of `m` complex factors we compute its exact radius and
normalized Haar log-volume. This checks the hull formula in §2 of
`Iut/WallEquiv/VcI.md` for the pinned geometric model.
-/

namespace MochizukiABC

open Iut NumberField Iut.Wall Iut.WallEquiv Iut.LocalTheory
open scoped Pointwise ComplexConjugate

universe u

section Archimedean

open Iut.LocalConstruct

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι] (c : ι → Place K)

/-- Each factor log-shell contains the real scalar π. Their elementary tensor
forces every component radius of the holomorphic hull to be at least π^|ι|. -/
theorem pi_ball_subset_archHull :
    algebraMap ℝ (LocalConstruct.Tensor K .infinite c) (Real.pi ^ Fintype.card ι) •
      archIntegral c ⊆ LocalTheory.leastHull .infinite c (archLogShell c) := by
  let v := PiTensorProduct.tprod ℝ (fun j => Real.pi • (1 : ArchFactor K (c j)))
  have hv : v ∈ archLogShell c := by
    apply archLogShellSet_subset_archLogShell
    exact ⟨_, fun j => by rw [archAbs_smul, archAbs_one, mul_one, abs_of_pos Real.pi_pos], rfl⟩
  obtain ⟨b, hb, hcontain, hHull⟩ := LocalTheory.exists_leastHull_eq (archLogShell_admissible c)
  rw [hHull]
  intro x hx
  apply (mem_smul_archIntegral_iff hb).2
  intro m
  have hvb := (mem_smul_archIntegral_iff hb).1 (hcontain hv) m
  have hvnorm : ‖archChar c m v‖ = Real.pi ^ Fintype.card ι := by
    rw [show v = _ from rfl, norm_archChar_tprod]
    simp [archAbs_smul, archAbs_one, abs_of_pos Real.pi_pos]
  exact ((mem_algebraMap_smul_archIntegral (pow_pos Real.pi_pos _)).1 hx m).trans
    (hvnorm ▸ hvb)

/-- Normalized Haar log-volume of the archimedean hull is at least |ι| log π. -/
theorem archHullVolume_lower :
    (Fintype.card ι : ℝ) * Real.log Real.pi ≤
      LocalConstruct.componentVol .infinite c (LocalTheory.leastHull .infinite c (archLogShell c)) := by
  have hπ := pow_pos Real.pi_pos (Fintype.card ι)
  have h := LocalConstruct.componentVol_le_of_subset (pi_ball_subset_archHull c)
    (haar_smul_integralAt_pos ((isUnit_iff_ne_zero.mpr hπ.ne').map _))
    (admissible_haar_lt_top (LocalTheory.leastHull_admissible (archLogShell_admissible c)))
  calc _ = Real.log (Real.pi ^ Fintype.card ι) := (Real.log_pow ..).symm
    _ = _ := (LocalConstruct.componentVol_arch_scale (c := c) _ hπ).symm
    _ ≤ _ := h

/-- Test the character on the normalized coefficient vector of a real
linear functional. Its Euclidean norm is a lower bound for the radius. -/
private theorem archRadius_ge_dual_norm (m : MaximalSpectrum (LocalConstruct.Tensor K .infinite c))
    {b : LocalConstruct.Tensor K .infinite c} (hb : IsUnit b)
    (h : archLogShell c ⊆ b • archIntegral c) (f : ℂ →ₗ[ℝ] ℝ) (hf : ∀ z, f z ≤ ‖z‖) :
    Real.pi ^ Fintype.card ι *
      Real.sqrt (∑ j, f (archChar c m (archTensorBasis c j)) ^ 2) ≤ ‖archChar c m b‖ := by
  classical
  let B := archTensorBasis c
  let e (j : ArchTensorIdx c) := f (archChar c m (B j))
  let E := ∑ j, e j ^ 2
  let R := Real.pi ^ Fintype.card ι
  change R * Real.sqrt E ≤ _
  rcases (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (e j)).eq_or_lt with hE | hE
  · change 0 = E at hE
    simp [← hE]
  change 0 < E at hE
  let a := R / Real.sqrt E
  let x := ∑ j, (a * e j) • B j
  have hsq : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.le
  have hs : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
  have hx : x ∈ archLogShell c := by
    rw [mem_archLogShell, archTensorInner_self]
    change (∑ j, B.repr (∑ j, (a * e j) • B j) j ^ 2) ≤ R ^ 2
    simp_rw [B.repr_sum_self, mul_pow, ← Finset.mul_sum]
    change a ^ 2 * E ≤ R ^ 2
    rw [show a ^ 2 = R ^ 2 / E by simp only [a, div_pow, hsq], div_mul_cancel₀ _ hE.ne']
  have heval : f (archChar c m x) = a * E := by
    simp only [x, map_sum, map_smul, smul_eq_mul]
    change (∑ j, a * e j * e j) = a * (∑ j, e j ^ 2)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  calc _ = a * E := by dsimp [a]; field_simp; rw [hsq]
    _ ≤ ‖archChar c m x‖ := heval ▸ hf _
    _ ≤ ‖archChar c m b‖ := (mem_smul_archIntegral_iff hb).1 (h hx) m

/-- The two coordinate rows of a character have total squared norm equal
to the number of product basis vectors, since each column has norm one. -/
private theorem archRadius_ge_half_rank (m : MaximalSpectrum (LocalConstruct.Tensor K .infinite c))
    {b : LocalConstruct.Tensor K .infinite c} (hb : IsUnit b)
    (h : archLogShell c ⊆ b • archIntegral c) :
    Real.pi ^ Fintype.card ι * Real.sqrt ((Fintype.card (ArchTensorIdx c) : ℝ) / 2) ≤
      ‖archChar c m b‖ := by
  let z (j : ArchTensorIdx c) := archChar c m (archTensorBasis c j)
  have he : (∑ j, (z j).re ^ 2) + (∑ j, (z j).im ^ 2) = Fintype.card (ArchTensorIdx c) := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ _ : ArchTensorIdx c, (1 : ℝ) := by
           apply Finset.sum_congr rfl
           intro j _
           have hsq := Complex.sq_norm_sub_sq_re (z j)
           have hn : ‖z j‖ = 1 := norm_archChar_basis c m j
           rw [hn] at hsq
           linarith
      _ = _ := by simp
  have hout (f : ℂ →ₗ[ℝ] ℝ) (hf : ∀ x, f x ≤ ‖x‖)
      (hS : (Fintype.card (ArchTensorIdx c) : ℝ) / 2 ≤ ∑ j, f (z j) ^ 2) :
      _ ≤ ‖archChar c m b‖ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS) (pow_pos Real.pi_pos _).le).trans
      (archRadius_ge_dual_norm c m hb h f hf)
  rcases le_total (∑ j, (z j).im ^ 2) (∑ j, (z j).re ^ 2) with hle | hle
  · apply hout Complex.reLm Complex.re_le_norm
    change _ ≤ ∑ j, (z j).re ^ 2
    linarith
  · apply hout Complex.imLm Complex.im_le_norm
    change _ ≤ ∑ j, (z j).im ^ 2
    linarith

theorem card_archTensorIdx_of_complex (hc : ∀ j, (archPlace K (c j)).IsComplex) :
    Fintype.card (ArchTensorIdx c) = 2 ^ Fintype.card ι := by
  classical
  rw [Fintype.card_eq_nat_card, Nat.card_pi, ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro j _
  change Nat.card (Fin (Module.finrank ℝ (archField K (archPlace K (c j))).toSubmodule)) = 2
  rw [archField_of_isComplex K (hc j)]
  simp only [Nat.card_fin]
  exact (Submodule.topEquiv (R := ℝ) (M := ℂ)).finrank_eq.trans Complex.finrank_real_complex


private theorem factor_sum_square_zero {v : Place K} (hc : (archPlace K v).IsComplex)
    (f : ArchFactor K v →ₐ[ℝ] ℂ) (hf : ∀ x, ‖f x‖ = archAbs v x) :
    ∑ k, (f (archFactorBasis v k)) ^ 2 = 0 := by
  have hr : Module.finrank ℝ (archFactorSub v) = 2 := by
    unfold archFactorSub
    rw [archField_of_isComplex K hc]
    exact (Submodule.topEquiv (R := ℝ) (M := ℂ)).finrank_eq.trans Complex.finrank_real_complex
  let e := finCongr hr.symm
  rw [← e.sum_comp (fun k => (f (archFactorBasis v k)) ^ 2), Fin.sum_univ_two]
  let x := archFactorBasis v (e 0)
  let y := archFactorBasis v (e 1)
  let a := f x
  let b := f y
  change a ^ 2 + b ^ 2 = 0
  have hx : archAbs v x = 1 := archAbs_basis _ _
  have hy : archAbs v y = 1 := archAbs_basis _ _
  have hu : archInner v x y = 0 := by
    rw [show x = _ from rfl, show y = _ from rfl, archInner_basis, if_neg]
    exact fun he => Fin.zero_ne_one (e.injective he)
  have hab : ‖a + b‖ * ‖a + b‖ = 2 := by
    rw [archInner_eq_polarization, ← hf, hx, hy, map_add] at hu
    change ‖f x + f y‖ * ‖f x + f y‖ = 2
    linarith
  have ha : a * conj a = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, show ‖a‖ = 1 from (hf _).trans hx]; norm_num
  have hb : b * conj b = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, show ‖b‖ = 1 from (hf _).trans hy]; norm_num
  have hadd : (a + b) * conj (a + b) = 2 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, sq, hab]; norm_num
  rw [map_add] at hadd
  linear_combination (a*b) * hadd - (a*b + b^2)*ha - (a*b+a^2)*hb

/-- The sum of squared complex character values factors as a product over
the labels. One complex factor contributes zero by real orthogonality. -/
private theorem char_sum_square_zero (j₀ : ι) (hc : (archPlace K (c j₀)).IsComplex)
    (m : MaximalSpectrum (LocalConstruct.Tensor K .infinite c)) :
    ∑ j, archChar c m (archTensorBasis c j) ^ 2 = 0 := by
  classical
  let f (j : ι) := (archChar c m).comp (PiTensorProduct.singleAlgHom (R := ℝ)
    (A := fun j => ArchFactor K (c j)) j)
  have h (k : ArchTensorIdx c) :
      (archChar c m (archTensorBasis c k)) ^ 2 = ∏ j, (f j (archFactorBasis (c j) (k j))) ^ 2 := by
    rw [archTensorBasis, Basis.piTensorProduct_apply, tprod_eq_prod_singleAlgHom, map_prod,
        Finset.prod_pow]
    rfl
  simp_rw [h]
  have hprod := Fintype.prod_sum (fun (j : ι) k => (f j (archFactorBasis (c j) k)) ^ 2)
  convert hprod.symm.trans (Finset.prod_eq_zero (Finset.mem_univ j₀)
    (factor_sum_square_zero hc (f j₀) (norm_archChar_singleAlgHom m j₀))) using 1
  congr 1
  ext x
  simp


/-- Rotate the output onto the real axis. The vanishing sum of complex
squares makes the squared real row norm exactly half the real dimension. -/
private theorem char_norm_sharp {j₀ : ι} (hc : (archPlace K (c j₀)).IsComplex)
    (m : MaximalSpectrum (LocalConstruct.Tensor K .infinite c)) (x : LocalConstruct.Tensor K .infinite c) :
    ‖archChar c m x‖ ^ 2 ≤ ((Fintype.card (ArchTensorIdx c) : ℝ) / 2) * archTensorInner c x x := by
  classical
  let B := archTensorBasis c
  let y := archChar c m x
  by_cases hy : y = 0
  · change ‖y‖ ^ 2 ≤ _
    rw [hy, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (archTensorInner_self_nonneg c x)
  let w : ℂ := (‖y‖ : ℂ) / y
  have hw : ‖w‖ = 1 := by simp [w, norm_ne_zero_iff.mpr hy]
  let z (j : ArchTensorIdx c) := w * archChar c m (B j)
  have hn (j) : ‖z j‖ = 1 := by simpa only [z, norm_mul, hw, one_mul] using norm_archChar_basis c m j
  have hzero : ∑ j, z j ^ 2 = 0 := by
    simp only [z, mul_pow, ← Finset.mul_sum, B, char_sum_square_zero c j₀ hc m, mul_zero]
  have hdiff : ∑ j, (z j).re ^ 2 - ∑ j, (z j).im ^ 2 = 0 := by
    have hr := congrArg Complex.re hzero
    simpa only [Complex.re_sum, sq, Complex.mul_re, Complex.zero_re, Finset.sum_sub_distrib] using hr
  have hsum : ∑ j, (z j).re ^ 2 + ∑ j, (z j).im ^ 2 = Fintype.card (ArchTensorIdx c) := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ j : ArchTensorIdx c, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by
                have h := Complex.sq_norm_sub_sq_re (z j)
                rw [hn] at h
                linarith
      _ = _ := by simp
  have hre : ∑ j, (z j).re ^ 2 = (Fintype.card (ArchTensorIdx c) : ℝ) / 2 := by linarith
  have hnorm : ‖y‖ = ∑ j, B.repr x j * (z j).re := by
    have hxy : (w * y).re = ‖y‖ := by rw [show w * y = (‖y‖ : ℂ) from div_mul_cancel₀ _ hy, Complex.ofReal_re]
    rw [← hxy]
    change (w * archChar c m x).re = _
    conv_lhs => rw [← B.sum_repr x, map_sum, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, Complex.real_smul, ← mul_assoc, mul_comm w, mul_assoc, Complex.re_ofReal_mul]
  change ‖y‖ ^ 2 ≤ _
  rw [hnorm, archTensorInner_self, ← hre, mul_comm (∑ j, (z j).re ^ 2)]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _


/-- The least polydisc containing the tensor-product log-shell has radius
π^m √(2^m / 2) in every complex component of a nonempty packet with all factors complex. -/
theorem archHull_eq_scaled_ball (j₀ : ι) (hc : ∀ j, (archPlace K (c j)).IsComplex) :
    LocalTheory.leastHull .infinite c (archLogShell c) =
      algebraMap ℝ (LocalConstruct.Tensor K .infinite c)
        (Real.pi ^ Fintype.card ι * Real.sqrt ((2 : ℝ) ^ Fintype.card ι / 2)) • archIntegral c := by
  let N := (2 : ℝ) ^ Fintype.card ι
  let R := Real.pi ^ Fintype.card ι
  let r := R * Real.sqrt (N / 2)
  have hN : 0 < N / 2 := by positivity
  have hr : 0 < r := mul_pos (pow_pos Real.pi_pos _) (Real.sqrt_pos.2 hN)
  change _ = algebraMap ℝ _ r • archIntegral c
  apply Set.Subset.antisymm
  · apply LocalTheory.leastHull_subset ((isUnit_iff_ne_zero.mpr hr.ne').map _)
    intro x hx
    apply (mem_algebraMap_smul_archIntegral hr).2
    intro m
    have h := char_norm_sharp c (hc j₀) m x
    rw [card_archTensorIdx_of_complex c hc, Nat.cast_pow, Nat.cast_ofNat] at h
    apply le_of_pow_le_pow_left₀ two_ne_zero hr.le
    calc ‖archChar c m x‖ ^ 2 ≤ (N / 2) * archTensorInner c x x := h
      _ ≤ (N / 2) * R ^ 2 := mul_le_mul_of_nonneg_left hx hN.le
      _ = r ^ 2 := by simp only [r, mul_pow, Real.sq_sqrt hN.le, mul_comm]
  · obtain ⟨b, hb, hcontain, hHull⟩ := LocalTheory.exists_leastHull_eq (archLogShell_admissible c)
    rw [hHull]
    intro x hx
    apply (mem_smul_archIntegral_iff hb).2
    intro m
    apply ((mem_algebraMap_smul_archIntegral hr).1 hx m).trans
    have h := archRadius_ge_half_rank c m hb hcontain
    rw [card_archTensorIdx_of_complex c hc, Nat.cast_pow, Nat.cast_ofNat] at h
    exact h

theorem archHullVolume_complex_eq (j₀ : ι) (hc : ∀ j, (archPlace K (c j)).IsComplex) :
    LocalConstruct.componentVol .infinite c (LocalTheory.leastHull .infinite c (archLogShell c)) =
      (Fintype.card ι : ℝ) * Real.log Real.pi + ((Fintype.card ι : ℝ) - 1) / 2 * Real.log 2 := by
  let N := (2 : ℝ) ^ Fintype.card ι
  have hN : 0 < N := by positivity
  have hr : 0 < Real.pi ^ Fintype.card ι * Real.sqrt (N / 2) := by positivity
  rw [archHull_eq_scaled_ball c j₀ hc]
  change LocalConstruct.componentVol .infinite c
    (algebraMap ℝ _ (Real.pi ^ Fintype.card ι * Real.sqrt (N / 2)) • integralAt .infinite c) = _
  rw [LocalConstruct.componentVol_arch_scale _ hr, Real.log_mul (pow_pos Real.pi_pos _).ne'
    (Real.sqrt_pos.2 (show 0 < N / 2 by positivity)).ne', Real.log_sqrt (by positivity : 0 ≤ N / 2),
    Real.log_div hN.ne' (by norm_num), Real.log_pow, show Real.log N = _ from Real.log_pow 2 (Fintype.card ι)]
  ring

end Archimedean

variable (D : InitialThetaData.{0})

/-- The finite-place shell contains the tensor-product order, so its least hull
contains the maximal order. Its local normalized log-volume is nonnegative. -/
theorem finiteHullPacket_nonneg (i : Fin (nC D)) (p : Nat.Primes) :
    0 ≤ hullPacket D i (.finite p) := by
  apply Finset.sum_nonneg
  intro c _
  apply mul_nonneg (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
  let t := LocalTheory.tuple D.placeSect (.finite p) c
  have hsub := LocalTheory.leastHull_mono (LocalConstruct.order_subset_tensorLogShell p t)
    (LocalTheory.shell_admissible (K := D.Kt) p t)
  rw [LocalConstruct.leastHull_order] at hsub
  have h := LocalConstruct.componentVol_le_of_subset hsub LocalConstruct.haar_integralAt_pos
    (LocalConstruct.admissible_haar_lt_top
      (LocalTheory.leastHull_admissible (LocalTheory.shell_admissible (K := D.Kt) p t)))
  rwa [LocalConstruct.componentVol_integral] at h

/-- Lower bound for each archimedean packet, with the actual tuple weights. -/
theorem archHullPacket_lower (i : Fin (nC D)) :
    ((i : ℝ) + 2) * Real.log Real.pi ≤ hullPacket D i .infinite := by
  let z := ((i : ℝ) + 2) * Real.log Real.pi
  calc z = (∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod .infinite,
      tupleWeight .infinite c) * z := by rw [sum_tupleWeight D.placeSect (nC D) i, one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun _ _ => (weight_pos _ _ _).le)
      have h := archHullVolume_lower (LocalTheory.tuple D.placeSect .infinite c)
      rw [LocalTheory.card_labelType] at h
      push_cast at h
      exact h

/-- Exact log-volume of the archimedean shell hull in a genuine capsule. -/
theorem archHullPacket_complex_eq (i : Fin (nC D)) :
    hullPacket D i .infinite =
      ((i : ℝ) + 2) * Real.log Real.pi + ((i : ℝ) + 1) / 2 * Real.log 2 := by
  let z := ((i : ℝ) + 2) * Real.log Real.pi + ((i : ℝ) + 1) / 2 * Real.log 2
  calc _ = ∑ t : InitialThetaData.Lab (nC D) i → Fiber D.Fmod .infinite,
                tupleWeight .infinite t * z := by
          apply Finset.sum_congr rfl
          intro t _
          congr 1
          have h := archHullVolume_complex_eq (LocalTheory.tuple D.placeSect .infinite t)
            (InitialThetaData.distinguished _ i) (by
              intro j
              rw [tuple_infinite]
              exact D.isComplex_Kt _)
          rw [LocalTheory.card_labelType] at h
          push_cast at h
          exact h.trans (by dsimp [z]; ring)
    _ = _ := by rw [← Finset.sum_mul, sum_tupleWeight D.placeSect (nC D) i, one_mul]

/-- Every genuine capsule has at least two labels. Its hull has strictly
larger volume than the polydisc of radius π to the number of labels. -/
theorem archHullPacket_gt_pi (i : Fin (nC D)) :
    ((i : ℝ) + 2) * Real.log Real.pi < hullPacket D i .infinite := by
  rw [archHullPacket_complex_eq, lt_add_iff_pos_right]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

theorem archHullPacket_complex_lower (i : Fin (nC D)) :
    ((i : ℝ) + 2) * Real.log Real.pi + ((i : ℝ) + 1) / 2 * Real.log 2 ≤ hullPacket D i .infinite :=
  (archHullPacket_complex_eq D i).ge

/-- The average contains the archimedean term and nonnegative finite terms.
The mean of the capsule cardinalities 2 through n+1 is (n+3)/2. -/
theorem hullVolume_lower :
    ((nC D : ℝ) + 3) / 2 * Real.log Real.pi ≤ logVol D (hullOf D (vcI D)) := by
  rw [logVol_hull_vcI_eq]
  have havg := Iut.sum_affine_quadratic (nC D) (Real.log Real.pi) 0 0
  simp only [zero_mul, add_zero] at havg
  have hn : (nC D : ℝ) ≠ 0 := by exact_mod_cast (nC_pos D).ne'
  calc _ = (∑ i : Fin (nC D), Real.log Real.pi * ((i : ℝ) + 2)) / nC D := by
          rw [havg]
          field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm]
      apply (archHullPacket_lower D i).trans
      apply single_le_finsum _ (finite_support_hullPacket D i)
      intro p
      cases p with
      | finite p => exact finiteHullPacket_nonneg D i p
      | infinite =>
        apply le_trans _ (archHullPacket_lower D i)
        exact mul_nonneg (by positivity) (Real.log_nonneg (le_of_lt (by linarith [Real.pi_gt_three])))

/-- The designated-label comparison for initial theta data whose Gaussian
scaling cost is covered by the explicit archimedean contribution. -/
theorem variant_of_archimedean_bound
    (hq : (sFactor (nC D) - 1) * D.qPilot.absLogQ ≤ ((nC D : ℝ) + 3) / 2 * Real.log Real.pi) :
    Corollary312Variant (concreteVariantData D) :=
  WallEquiv.variant_of_ss D (hq.trans (hullVolume_lower D))

end MochizukiABC
