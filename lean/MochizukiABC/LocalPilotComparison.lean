import MochizukiABC.BaseLabel
import MochizukiABC.CanonicalFamily
import MochizukiABC.PilotSection
import MochizukiABC.PrimeStripPacket
import MochizukiABC.RationalPilotDivisor
import Iut.LogLink.GalKummerAll

/-! # A finite-place obstruction after the full procession average

At a rational prime with one place in the field of moduli the tensor tuples
are constant. A sufficiently deep tame Tate root gives a strict local deficit
even after averaging over every capsule. This concerns a single local
coefficient. The global comparison can hold on the same arithmetic data.
-/

namespace MochizukiABC

open Iut Iut.Wall Iut.WallEquiv Iut.LocalTheory Iut.LocalConstruct NumberField

noncomputable section

variable (D : InitialThetaData.{0}) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p))
local notation "w" => sectPlace D.placeSect v
local notation "z" => ordp D.Kt w (D.qroot w)

private theorem tame_capsule_bound
    (ht : ramIdx D.Kt w ≤ (p : ℕ) - 2) (i : Fin (nC D))
    (l : InitialThetaData.Lab (nC D) i) :
    labelHullVolume D i (.finite p) (fun _ => v) {l} <
      (((i.val : ℝ) + 2) - z * ((i.val : ℝ) + 1)^2 + 1) * Real.log p := by
  let c (_ : InitialThetaData.Lab (nC D) i) := v
  have hp : (p : ℕ) ≠ 2 := by have := ramIdx_pos' w; omega
  have hR : logShellRadius w p ≤ 1 := by
    rw [logShellRadius_tame w (residueChar_sectPlace D.placeSect v) (p.2.odd_of_ne_two hp) ht]
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (ramIdx D.Kt w) : (0:ℝ) ≤ _)]
  have hg := ind2Term_le_fract D i p c ht
  rw [ind2Term_eq_placeOrbitGain] at hg
  change (labelOrbitShift D i p v + ordp D.Kt w (D.qroot w ^ (i.val+1)^2)) * Real.log p ≤
    Int.fract (thetaOrder D i w) * Real.log p at hg
  have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have hshift := ((mul_le_mul_iff_left₀ hlog).mp hg).trans_lt (Int.fract_lt_one _)
  rw [ordp_pow'] at hshift
  push_cast at hshift
  rw [singleton_labelHullVolume]
  apply (mul_lt_mul_iff_left₀ hlog).mpr
  simp only [tuple_finite D.placeSect, finPart_finite, Finset.sum_const, Finset.card_univ,
    LocalTheory.card_labelType, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  have hshell := mul_le_mul_of_nonneg_left hR (show (0:ℝ) ≤ i.val + 2 by positivity)
  change ((i.val : ℝ) + 2) * logShellRadius w p + labelOrbitShift D i p v < _
  linarith

/-- On a one-place fiber the designated hull at this prime still falls short
of the input after averaging over *all* capsules and tuple weights. -/
theorem packetMean_theta_gap (hs : ∀ t : Fiber D.Fmod (.finite p), t = v)
    (ht : ramIdx D.Kt w ≤ (p : ℕ) - 2) (hz : 8 / (D.ℓ : ℝ) ≤ z) (h7 : 7 ≤ D.ℓ)
    (labels : ∀ i, InitialThetaData.Lab (nC D) i) :
    packetMean D (hullOf D (thetaImage D labels)) (.finite p) <
      packetMean D (qRegion D) (.finite p) - (D.ℓ : ℝ) / 42 * Real.log p := by
  classical
  let n := nC D
  let U := hullOf D (thetaImage D labels)
  have hn : 0 < (n : ℝ) := by exact_mod_cast nC_pos D
  have hℓ : 2 * (n : ℝ) + 1 = D.ℓ := by
    exact_mod_cast (Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D))
  have hn3 : (3 : ℝ) ≤ n := by
    have : (7 : ℝ) ≤ D.ℓ := by exact_mod_cast h7
    linarith
  have hcap (i : Fin n) : capsulePacketVolumes D U i (.finite p) =
      labelHullVolume D i (.finite p) (fun _ => v) {labels i} := by
    rw [capsulePacketVolumes_apply, LocalTheory.packetVol_eq]
    have he (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
        LocalTheory.componentVol D.Kt (.finite p) (tuple D.placeSect _ c)
          (proj D.placeSect (.finite p) c ((U i).region (.finite p))) =
            labelHullVolume D i (.finite p) (fun _ => v) {labels i} := by
      obtain rfl : c = fun _ => v := funext fun j => hs (c j)
      rw [show proj D.placeSect (.finite p) (fun _ => v) ((U i).region (.finite p)) = _ from
        proj_hull_productRegion D.placeSect _ i (.finite p) _
          (fun t => D.thetaComponentOn_admissible _ i {labels i} (Set.singleton_nonempty _) (.finite p) t) _]
      rfl
    simp only [he, ← Finset.sum_mul]
    rw [show (∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p), tupleWeight _ c) = 1 from
      sum_prod_tuple_eq_one _ (weight_sum_one _ _), one_mul]
  have hq : packetMean D (qRegion D) (.finite p) = -z * Real.log p := by
    have hloc (t : Fiber D.Fmod (.finite p)) :
        ordp D.Kt (sectPlace D.placeSect t) (D.qroot (sectPlace D.placeSect t)) = z := by rw [hs t]
    unfold packetMean
    simp only [capsulePacketVolumes_apply, qRegion, packetVol_pow_integral_finite, Nat.cast_one,
      one_mul, neg_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      InitialThetaData.logQAt_eq_sect, hloc, ← Finset.sum_mul, weight_sum_one, one_mul]
    change _ / (n : ℝ) = _
    field_simp [hn.ne', D.ℓ_pos.ne']
    ring
  rw [hq, ← sub_mul, ← hℓ]
  change (∑ i : Fin n, capsulePacketVolumes D U i (.finite p)) / n < _
  apply (div_lt_iff₀ hn).mpr
  have hlog : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
  calc
    _ < ∑ i : Fin n, (1 * ((i.val : ℝ) + 2) + (-z) * ((i.val : ℝ) + 1)^2 + 1) * Real.log p := by
      apply Finset.sum_lt_sum_of_nonempty (⟨⟨0, nC_pos D⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
      intro i _
      simpa only [hcap, one_mul, neg_mul, sub_eq_add_neg] using tame_capsule_bound D p v ht i (labels i)
    _ ≤ _ := by
      rw [← Finset.sum_mul, sum_affine_quadratic, mul_right_comm (-z - (2*(n:ℝ)+1)/42) (Real.log p) (n:ℝ)]
      apply mul_le_mul_of_nonneg_right _ hlog.le
      have hsz := (div_le_iff₀ D.ℓ_pos).mp hz
      rw [← hℓ] at hsz
      have hs : (2*(n:ℝ)+1) * ((n+1)/6) - 1 ≥ 0 := by nlinarith [sq_nonneg (n:ℝ)]
      have hpos : 0 < 2*(n:ℝ)+1 := by positivity
      have hge := mul_le_mul_of_nonneg_right hsz hs
      have hnum : (2*(n:ℝ)+1) * ((n+5)/2 + (2*n+1)/42) ≤ 8 * ((2*n+1)*((n+1)/6)-1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hn3) (show (0:ℝ) ≤ 66*n+131 by positivity)]
      have hh := (mul_le_mul_iff_left₀ hpos).mp
        (show (((n:ℝ)+5)/2 + (2*n+1)/42) * (2*n+1) ≤ (z*((2*n+1)*((n+1)/6)-1))*(2*n+1) by
          nlinarith only [hnum.trans hge])
      nlinarith only [mul_le_mul_of_nonneg_left hh hn.le]

/-- Strict local comparison without an explicit error term. -/
theorem packetMean_theta_lt_qRegion (hs : ∀ t : Fiber D.Fmod (.finite p), t = v)
    (ht : ramIdx D.Kt w ≤ (p : ℕ) - 2) (hz : 8 / (D.ℓ : ℝ) ≤ z) (h7 : 7 ≤ D.ℓ)
    (labels : ∀ i, InitialThetaData.Lab (nC D) i) :
    packetMean D (hullOf D (thetaImage D labels)) (.finite p) <
      packetMean D (qRegion D) (.finite p) :=
  (packetMean_theta_gap D p v hs ht hz h7 labels).trans_le
    (sub_le_self _ (mul_nonneg (by positivity) (Real.log_natCast_nonneg _)))

/-- Taking smaller adelic regions can only decrease a prime's procession mean. -/
theorem packetMean_mono {U V : Region D} (hU : IsAdelic D U) (hV : IsAdelic D V)
    (t : RationalPlace) (hsub : ∀ i, (U i).region t ⊆ (V i).region t) :
    packetMean D U t ≤ packetMean D V t := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => LocalTheory.packetVol_le_of_subset D.placeSect _ i t
    (hU i t) (fun c => ?_) (hsub i)
  obtain ⟨fam,hfam,he⟩ := hV i t
  rw [he, proj_productRegion D.placeSect t fam (fun b => admissible_nonempty _ t _ _ (hfam b)) c]
  exact admissible_haar_lt_top (hfam c)

open Iut.ThetaLink Iut.LogLink in
/-- A shell-preserving scaling preserves the volume of each capsule at each
rational place. Evaluating the scaling on the invariant shell determines its
additive shift separately in every packet. -/
theorem capsuleVolume_fixed_by_shell_transport (g : Scaling D) (hg : LogShellCompat D g)
    (U : Region D) (hu : IsAdelic D U) (i : Fin (nC D)) (t : RationalPlace) :
    capsulePacketVolumes D (act D g U) i t = capsulePacketVolumes D U i t := by
  have href := packetVol_act D g (isAdelic_vcI D) i t
  rw [show act D g (vcI D) = vcI D from hg] at href
  rw [capsulePacketVolumes_apply, capsulePacketVolumes_apply, packetVol_act D g hu]
  linarith only [href]

open Iut.ThetaLink Iut.LogLink in
/-- In the all-place Kummer model, passage between any two vertices leaves
the finite procession reading at p unchanged, including on non-canonical regions. -/
theorem packetMean_fullKummer_transport {L : LogThetaLattice D} (K : FullKummer L)
    (a b : ℤ × ℤ) (U : Region D) (hu : IsAdelic D U) :
    packetMean D (K.transport a b U) (.finite p) = packetMean D U (.finite p) := by
  unfold packetMean
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change capsulePacketVolumes D (act D (K.non.kum b * (K.non.kum a)⁻¹) U) i (.finite p) = _
  apply capsuleVolume_fixed_by_shell_transport D _ _ U hu
  exact logShellCompat_mul (K.toLatticeKummer.logShellCompat b)
    (logShellCompat_inv (K.toLatticeKummer.logShellCompat a))

open Iut.ThetaLink Iut.LogLink in
/-- Every output of the concrete Theorem 3.11 algorithm, after full Kummer
transport, has the strict finite-place loss on a one-place tame fiber with a
sufficiently deep root. This tests the transported output for every (Ind3) choice. -/
theorem transported_algorithm_output_gap (hs : ∀ t : Fiber D.Fmod (.finite p), t = v)
    (ht : ramIdx D.Kt w ≤ (p : ℕ) - 2) (hz : 8 / (D.ℓ : ℝ) ≤ z) (h7 : 7 ≤ D.ℓ)
    {L : LogThetaLattice D} (K : FullKummer L) (a b : ℤ × ℤ) (S : Ind3 D)
    (choice : K.toLatticeKummer.model.alg.Choice (K.toLatticeKummer.model.alg.qBPS b) a) :
    packetMean D (K.transport a b (K.toLatticeKummer.model.alg.out choice S)) (.finite p) <
      packetMean D (qRegion D) (.finite p) - (D.ℓ : ℝ) / 42 * Real.log p := by
  rw [K.toLatticeKummer.model_out, packetMean_fullKummer_transport D p K a b _ (isAdelic_lgp D S.2.1)]
  obtain ⟨labels,hsub⟩ := inHullOfImage_lgp D S
  exact (packetMean_mono D (isAdelic_lgp D S.2.1) (isAdmissible_hullOf D _ (thetaImage_isAdmissible D labels))
    (.finite p) (fun i => hsub i (.finite p))).trans_lt (packetMean_theta_gap D p v hs ht hz h7 labels)


open Iut.Frobenioid in
/-- On a degree-one field of moduli, a section that corrects a local packet
deficit must supply the missing order at each torsion-field place over that prime.
The archimedean allowance has no effect on this lower bound. -/
theorem section_order_ge_packet_deficit
    (hd : Module.finrank ℚ D.Fmod = 1) (labels : ∀ i, InitialThetaData.Lab (nC D) i)
    (ε : ℝ) (m : ℕ) (a : D.Ktˣ) (u : FinitePlace D.Kt)
    (ha : m • (pilotComparisonDivisor D labels + ε • rationalPlaceDivisor D.Kt .infinite) +
      classicalPrincipal D.Kt (Additive.ofMul a) ∈ effCone D.Kt) :
    let t := RationalPlace.finite ⟨residueChar u, residueChar_prime u⟩
    (m : ℝ) * (packetMean D (qRegion D) t - packetMean D (hullOf D (thetaImage D labels)) t) *
      ((ramIdx D.Kt u : ℝ) / Real.log (residueChar u)) ≤ ordZ a u := by
  have he : packetDivisor D (qRegion D) = (qPilotObj D).α :=
    qRegion_divisor_of_constant_qDeg (fun x y h => congrArg D.qDeg
      (residueChar_injective_of_finrank_mod_one D hd (Subtype.ext h)))
  have hi := congrArg (fun X : ArithDiv D.Kt => X.1 u) he
  change (packetDivisor D (qRegion D)).1 u = (Arakelov.qPilotBundle D).ord u at hi
  rw [packetDivisor_finite] at hi
  have h := ((pilot_section_effective_iff_local D labels ε m a).mp ha).1 u
  rw [← hi] at h
  dsimp only
  linarith only [h]

open Tripod in
/-- Arbitrarily high rational points have a prime at which *every* adelic
region in the all-label hull loses local degree, at every selected auxiliary
prime. The witness prime exceeds both B and the selected prime. The loss is bounded below on the height scale in IUT IV. An adelic
region in the same hull recovers the total log-volume. -/
theorem unbounded_global_recovery_with_moving_prime (B : ℕ) (H : ℝ) :
    ∃ (p : Nat.Primes) (x : Pt), x ∈ QuadraticLegendre.compact.set ∧ deg x.1 = 1 ∧
      H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          B < (p:ℕ) ∧ ℓ < (p:ℕ) ∧ Corollary312Variant (concreteVariantData D) ∧
          (∀ U : Region D, IsAdelic D U → (∀ i, U i ≤ D.rhsDataLit.thetaHull i) →
            packetMean D U (.finite p) < packetMean D (qRegion D) (.finite p) -
              tripodProviders.h x * ((ℓ : ℝ) + 9) / 7560) ∧
          ∃ U : Region D, IsAdelic D U ∧ (∀ i, U i ≤ D.rhsDataLit.thetaHull i) ∧
            logVol D U = logVol D (qRegion D) := by
  obtain ⟨p,a,b,ha,hb,hprime,h11,hdiv,_,hcop,_,_,hsum,hx,hdeg,hH,_,hh,hsel,hall⟩ :=
    unbounded_primePower_legendre_comparisons (max 552960 B) H
  let x := triplePoint a b ha hb
  refine ⟨⟨p,hprime⟩,x,hx,hdeg,hH,hsel,fun ℓ s => ?_⟩
  obtain ⟨hpbound,hlp,A,hcomp⟩ := hall ℓ s
  have hlarge : 552960*ℓ^4+2 ≤ p := (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) 2).trans hpbound
  have hB : B < p := by
    have h := (Nat.le_max_right 552960 B).trans (Nat.le_mul_of_pos_right _ (pow_pos s.prime.pos 4))
    omega
  let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
  let q : Nat.Primes := ⟨p,hprime⟩
  have hm : p^8 ∣ a*b*(a+b) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv b) (a+b)
  obtain ⟨v,ht,hz⟩ := rationalThetaData_moderate_place tripodProviders ha hb hcop s.prime
    A.seven A.sl2 A.nondiv A.bad A.core q hlarge hm
  have hj := thetaData_rational_j_of_degree_one tripodProviders x hdeg s.prime
    A.seven A.sl2 A.nondiv A.bad A.core
  have hs (t : Fiber D.Fmod (.finite q)) : t = v := by
    apply (fiberFiniteEquiv D.Fmod q).injective
    apply Subtype.ext
    apply residueChar_injective_of_finrank_mod_one D ((finrank_mod_one_iff_rational_j D).mpr hj)
    exact Subtype.ext ((residueChar_fiberPlace D.Fmod t).trans (residueChar_fiberPlace D.Fmod v).symm)
  let labels := InitialThetaData.distinguished (nC D)
  have he := thetaHull_region_eq_of_rhsLit_eq D (rhsLit_eq_rhs_of_rational_j D hj)
  have hle (U : Region D) : (∀ i, U i ≤ D.rhsDataLit.thetaHull i) ↔
      ∀ i, U i ≤ hullOf D (thetaImage D labels) i := by
    change (∀ i t, (U i).region t ⊆ (D.rhsDataLit.thetaHull i).region t) ↔
      ∀ i t, (U i).region t ⊆ (D.rhsData.thetaHull i).region t
    simp only [he]
  obtain ⟨U,hU,hsub,_,_,hvol⟩ := (variant_iff_exactHullRecovery D labels).mp hcomp
  refine ⟨A,hB,hlp,hcomp,fun V hV hinc => ?_, U,hU,(hle U).mpr hsub,hvol.trans (logVol_qRegion D).symm⟩
  have hsize : a+b ≤ p^10 := hsum.trans (by
    rw [show 10 = 2+8 by decide, pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith : 20 ≤ p^2))
  have hlelog : Real.log ((a:ℝ)+b) ≤ 10 * Real.log (p:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < a+b)
      (show (a:ℝ)+b ≤ (p:ℝ)^10 by exact_mod_cast hsize)
    simpa using h
  have hheight : tripodProviders.h x ≤ 60 * Real.log (p:ℝ) := by linarith only [hh,hlelog]
  have hfactor : (ℓ : ℝ) + 9 ≤ 3*ℓ := by
    have h : (7 : ℝ) ≤ ℓ := by exact_mod_cast A.seven
    linarith
  have hbudget : tripodProviders.h x * ((ℓ:ℝ)+9)/7560 ≤ (D.ℓ : ℝ)/42 * Real.log q := by
    change _ ≤ (ℓ:ℝ)/42 * Real.log (p:ℝ)
    nlinarith only [mul_le_mul hheight hfactor (by positivity)
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg p))]
  exact ((packetMean_mono D hV (isAdmissible_hullOf D _ (thetaImage_isAdmissible D labels))
    (.finite q) (fun i => (hle V).mp hinc i (.finite q))).trans_lt
    (packetMean_theta_gap D q v hs ht hz A.seven labels)).trans_le (sub_le_sub_left hbudget _)

open Tripod in
/-- Arbitrarily high rational points have a prime at which *every* adelic
region in the all-label hull loses local degree, at every selected auxiliary
prime. The loss is bounded below on the height scale in IUT IV. An adelic
region in the same hull recovers the total log-volume. -/
theorem unbounded_global_recovery_with_height_scale_local_deficit (H : ℝ) :
    ∃ (p : Nat.Primes) (x : Pt), x ∈ QuadraticLegendre.compact.set ∧ deg x.1 = 1 ∧
      H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          (∀ U : Region D, IsAdelic D U → (∀ i, U i ≤ D.rhsDataLit.thetaHull i) →
            packetMean D U (.finite p) < packetMean D (qRegion D) (.finite p) -
              tripodProviders.h x * ((ℓ : ℝ) + 9) / 7560) ∧
          ∃ U : Region D, IsAdelic D U ∧ (∀ i, U i ≤ D.rhsDataLit.thetaHull i) ∧
            logVol D U = logVol D (qRegion D) := by
  obtain ⟨p,x,hx,hd,hh,hs,h⟩ := unbounded_global_recovery_with_moving_prime 0 H
  refine ⟨p,x,hx,hd,hh,hs,fun ℓ sel => ?_⟩
  obtain ⟨A,_,_,_,hlocal,hglobal⟩ := h ℓ sel
  exact ⟨A,hlocal,hglobal⟩

open Tripod in
/-- Arbitrarily high rational points have a prime at which *every* adelic
region in the all-label hull loses local degree, at every selected auxiliary
prime. On the same data another equality, recovery of the total log-volume,
is attained by an adelic region in that hull. -/
theorem unbounded_global_recovery_with_strict_local_deficit (H : ℝ) :
    ∃ (p : Nat.Primes) (x : Pt), x ∈ QuadraticLegendre.compact.set ∧ deg x.1 = 1 ∧
      H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          (∀ U : Region D, IsAdelic D U → (∀ i, U i ≤ D.rhsDataLit.thetaHull i) →
            packetMean D U (.finite p) < packetMean D (qRegion D) (.finite p)) ∧
          ∃ U : Region D, IsAdelic D U ∧ (∀ i, U i ≤ D.rhsDataLit.thetaHull i) ∧
            logVol D U = logVol D (qRegion D) := by
  obtain ⟨p,x,hx,hd,hh,hs,h⟩ := unbounded_global_recovery_with_height_scale_local_deficit H
  refine ⟨p,x,hx,hd,hh,hs,fun ℓ s => ?_⟩
  obtain ⟨A,hloc,hvol⟩ := h ℓ s
  refine ⟨A,fun U hu hsub => (hloc U hu hsub).trans_le (sub_le_self _ ?_),hvol⟩
  have := (tripodProviders.localData x).height_nonneg
  change 0 ≤ tripodProviders.h x * ((ℓ:ℝ)+9)/7560
  positivity

open Tripod in
/-- Even with a point-dependent selected prime and a freely chosen adelic
region, this fixed positive tolerance cannot control the loss at every prime. -/
theorem no_uniform_primewise_approximation :
    ¬ ∃ H : ℝ, ∀ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 → H < tripodProviders.h x →
      ∃ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ)
        (A : AdmissibleLegendrePrime x s.prime),
        let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
        ∃ U : Region D, IsAdelic D U ∧ (∀ i, U i ≤ D.rhsDataLit.thetaHull i) ∧
          ∀ p : Nat.Primes, packetMean D (qRegion D) (.finite p) - tripodProviders.h x *
            ((ℓ : ℝ) + 9) / 7560 ≤ packetMean D U (.finite p) := by
  rintro ⟨H,h⟩
  obtain ⟨p,x,hx,hd,hh,_,hall⟩ := unbounded_global_recovery_with_height_scale_local_deficit H
  obtain ⟨ℓ,s,A,U,hu,hsub,hloc⟩ := h x hx hd hh
  obtain ⟨_,hbad,_⟩ := hall ℓ s
  exact (hbad U hu hsub).not_ge (hloc p)

end
end MochizukiABC
