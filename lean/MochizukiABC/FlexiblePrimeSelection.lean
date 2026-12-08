import MochizukiABC.TripodReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MochizukiABC

open Iut Iut.Tripod

/-- Scaling the orders is an auxiliary operation on the numerical data in
Chebyshev selection. The curve and its original Tate orders stay fixed. -/
private def scaledOrders (L : LocalHeightData) (m : ℕ) (hm : 0 < m) : LocalHeightData :=
  { L with
    hv := fun v => m^2 * L.hv v
    one_le_hv := fun v hv => Nat.mul_pos (pow_pos hm _) (L.one_le_hv v hv) }

private theorem height_scaledOrders (L : LocalHeightData) (m : ℕ) (hm : 0 < m) :
    (scaledOrders L m hm).height = (m:ℝ)^2 * L.height := by
  unfold LocalHeightData.height
  simp only [scaledOrders,Nat.cast_mul,Nat.cast_pow]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,mul_div_assoc]

/-- The same Chebyshev estimate supplies primes above any prescribed real
u ≥ √h. The condition on orders at the selected prime still uses √h for
the original height. -/
theorem exists_prime_flexible_window (L : LocalHeightData) (cheb : ChebyshevBound)
    {δ u : ℝ} (hδ : 2 ≤ δ) (hdeg : (L.deg:ℝ) ≤ δ)
    (hξ : cheb.ξ ≤ Real.sqrt L.height) (hu : Real.sqrt L.height ≤ u) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ u ≤ ℓ ∧
      (ℓ:ℝ) ≤ 20*δ*u*Real.log (8*δ*u^2) ∧
      (∀ v ∈ L.bad, ¬ ℓ ∣ L.hv v) ∧
      (∀ v ∈ L.bad, L.p v = ℓ → (L.hv v:ℝ) < Real.sqrt L.height) ∧
      (∀ v ∈ L.bad, L.p v = ℓ → u * (L.hv v:ℝ) < L.height) := by
  let r := Real.sqrt L.height
  have hr : 0 < r := by linarith only [cheb.five_le,hξ]
  have hu' : 0 < u := hr.trans_le hu
  let m := ⌈u/r⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (div_pos hu' hr)
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlow : u ≤ (m:ℝ)*r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hhigh : (m:ℝ)*r ≤ 2*u := by
    have hc : (m:ℝ) < u/r+1 := Nat.ceil_lt_add_one (by positivity)
    have h := mul_lt_mul_of_pos_right hc hr
    rw [add_mul,div_mul_cancel₀ _ hr.ne',one_mul] at h
    linarith only [hu,h]
  have hs : Real.sqrt (scaledOrders L m hm).height = (m:ℝ)*r := by
    rw [height_scaledOrders,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg m)]
  have hrm : r ≤ (m:ℝ)*r := le_mul_of_one_le_left hr.le hm1
  obtain ⟨ℓ,hp,hlo,hup,hn,hsml⟩ := (scaledOrders L m hm).exists_prime_selection cheb δ hδ
    hdeg (hs ▸ hξ.trans hrm)
  rw [hs] at hlo hup hsml
  have hord (v) (hv : v ∈ L.bad) (heq : L.p v = ℓ) : (m:ℝ)*(L.hv v:ℝ) < r := by
    have h := hsml v hv heq
    change ((m^2*L.hv v:ℕ):ℝ) < (m:ℝ)*r at h
    push_cast at h
    rw [sq,mul_assoc] at h
    exact lt_of_mul_lt_mul_left h (Nat.cast_nonneg _)
  refine ⟨ℓ,hp,hlow.trans hlo,?_,?_,?_,?_⟩
  · have hH : (scaledOrders L m hm).height ≤ (2*u)^2 := by
      rw [← Real.sq_sqrt (scaledOrders L m hm).height_nonneg,hs]
      exact pow_le_pow_left₀ (by positivity) hhigh _
    have harg : 2*δ*(scaledOrders L m hm).height ≤ 8*δ*u^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hH (show 0≤2*δ by linarith)]
    have hpos' : 0 < (scaledOrders L m hm).height := Real.sqrt_pos.mp (hs ▸ mul_pos (by positivity) hr)
    have hlog : Real.log (2*δ*(scaledOrders L m hm).height) ≤ Real.log (8*δ*u^2) :=
      Real.log_le_log (by positivity) harg
    have hlog0 : 0 ≤ Real.log (8*δ*u^2) := by
      have h1 : 1 ≤ u := by linarith only [cheb.five_le,hξ,hu]
      exact Real.log_nonneg (by nlinarith [(one_le_pow₀ h1 : 1 ≤ u^2),mul_nonneg (by linarith : 0 ≤ δ-2) (sq_nonneg u)])
    have hcoef : 10*δ*((m:ℝ)*r) ≤ 20*δ*u := by
      nlinarith only [mul_le_mul_of_nonneg_left hhigh (show 0 ≤ 10*δ by linarith)]
    exact hup.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef hlog0))
  · exact fun v hv hd => hn v hv (dvd_mul_of_dvd_right hd _)
  · exact fun v hv heq => (le_mul_of_one_le_left (Nat.cast_nonneg _) hm1).trans_lt (hord v hv heq)
  · intro v hv heq
    calc u * (L.hv v:ℝ) ≤ ((m:ℝ)*r)*(L.hv v:ℝ) :=
          mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg _)
      _ = r*((m:ℝ)*(L.hv v:ℝ)) := by ring
      _ < r*r := mul_lt_mul_of_pos_left (hord v hv heq) hr
      _ = _ := Real.mul_self_sqrt L.height_nonneg

/-- A uniform bound on the orders over a prime bounds its entire normalized height. -/
theorem heightEq_le_of_orders (L : LocalHeightData) {ℓ : ℕ} {z : ℝ} (hz : 0 ≤ z)
    (hb : ∀ v ∈ L.bad, L.p v = ℓ → (L.hv v:ℝ) ≤ z) :
    L.heightEq ℓ ≤ z * Real.log ℓ := by
  classical
  unfold LocalHeightData.heightEq
  apply (div_le_iff₀ (by exact_mod_cast L.one_le_deg)).mpr
  calc
    _ ≤ ∑ v ∈ L.bad.filter (fun v => L.p v = ℓ), z * Real.log ℓ * (L.f v:ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hw,he⟩ := Finset.mem_filter.mp hv
      rw [he,mul_right_comm z]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hb v hw he) (Nat.cast_nonneg _)) (log_natCast_nonneg _)
    _ = z * Real.log ℓ * ∑ v ∈ L.bad.filter (fun v => L.p v = ℓ), (L.f v:ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast L.sum_f_le ℓ)
      (mul_nonneg hz (log_natCast_nonneg _))

/-- Logarithms of the selected primes are uniformly sublinear in the freely
chosen lower endpoint. -/
private theorem flexible_log_bound {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    ∃ U : ℝ, ∀ u ≥ U, ∀ ℓ : ℕ, ℓ.Prime → (ℓ:ℝ) ≤ 20*δ*u*Real.log (8*δ*u^2) →
      Real.log ℓ ≤ t*u := by
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show 0 < t/6 by positivity))
  let A := 160*δ^2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨max 1 (max B (2*Real.log A/t)),fun u hu ℓ hp hw => ?_⟩
  have hu1 := (le_max_left 1 _).trans hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu1
  have hlog := hB u (((le_max_left _ _).trans (le_max_right _ _)).trans hu)
  simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg hu0.le,abs_of_nonneg (Real.log_nonneg hu1)] at hlog
  have hconst := (div_le_iff₀ ht).mp (((le_max_right _ _).trans (le_max_right _ _)).trans hu :
    2*Real.log A/t ≤ u)
  have hpoly : (ℓ:ℝ) ≤ A*u^3 := by
    refine hw.trans ((mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity : 0 ≤ 8*δ*u^2))
      (show 0≤20*δ*u by positivity)).trans_eq ?_)
    dsimp [A]
    ring
  have he := Real.log_le_log (by exact_mod_cast hp.pos) hpoly
  rw [Real.log_mul hA.ne' (pow_ne_zero _ hu0.ne'),Real.log_pow] at he
  norm_num at he
  linarith only [he,hlog,hconst]

/-- Large odd height and a retained bad place supply admissibility at primes avoiding all orders. -/
theorem admissible_of_large_away_height (K : CompactlyBounded) (d : ℕ) (x : Pt)
    (hx : x ∈ K.set ∩ ptLE d) {ℓ : ℕ} (hp : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (hn : ∀ v ∈ (tripodProviders.localData x).bad, ¬ ℓ ∣ (tripodProviders.localData x).hv v)
    (hodd : 72 + 24 * max (cyclicConst K) 0 <
      tripodProviders.h x - (tripodProviders.localData x).heightEq 2)
    (hother : 0 < (tripodProviders.localData x).heightOther 2 ℓ)
    (hcore : OrbicurveDataSection.HasCoreUniversally (tripodProviders.curve x).F
      (tripodProviders.curve x).E) : AdmissibleLegendrePrime x hp := by
  classical
  let P := tripodProviders
  let L := P.localData x
  have hbad : ∃ w ∈ L.bad, L.p w ≠ 2 ∧ L.p w ≠ ℓ := by
    by_contra! h
    have h0 : L.heightOther 2 ℓ = 0 := by
      unfold LocalHeightData.heightOther
      rw [Finset.filter_false_of_mem,Finset.sum_empty,zero_div]
      exact fun v hv ⟨hn,hm⟩ => hm (h v hv hn)
    exact hother.ne' h0
  have hncyc : ¬ (P.curve x).HasCyclicSubgroup ℓ := by
    intro hc
    have hh := cyclicBoundOdd P K d x hx ℓ hp h7 hn hc
    have hl : (7:ℝ) ≤ ℓ := by exact_mod_cast h7
    have he := Real.log_le_sub_one_of_pos (show (0:ℝ) < ℓ by linarith)
    have hmul := mul_lt_mul_of_pos_left hodd (show 0 < ((ℓ:ℝ)-2)/24 by linarith)
    have hT := mul_nonneg (show 0 ≤ (ℓ:ℝ)-3 by linarith) (le_max_right (cyclicConst K) 0)
    change ((ℓ:ℝ)-2)/24*(tripodProviders.h x - (tripodProviders.localData x).heightEq 2) ≤ _ at hh
    nlinarith only [hmul,hh,hl,he,hT,le_max_left (cyclicConst K) 0]
  refine ⟨h7,sl2Image P x ℓ hp (by omega) hn hncyc hbad,?_,?_,hcore⟩
  · intro w hw
    have h := hn w ((P.arith x).badAll_finite.mem_toFinset.mpr hw)
    change ¬ ℓ ∣ (if h : w ∈ (P.curve x).badAll then (P.tate x).qOrder w h else 0) at h
    rwa [dif_pos hw] at h
  · obtain ⟨w,hw,hm⟩ := hbad
    exact ⟨w,(P.arith x).badAll_finite.mem_toFinset.mp hw,hm⟩

/-- Uniform flexible selection on a bounded-degree compact family. The
omitted fraction of the *actual* Tate height can be made arbitrarily small,
uniformly in every lower endpoint at least the square root of the height. -/
theorem exists_admissible_flexible_prime (K : CompactlyBounded) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      ∀ u : ℝ, Real.sqrt (tripodProviders.h x) ≤ u →
      ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        u ≤ ℓ ∧ (ℓ:ℝ) ≤ 20*deltaBound d*u*Real.log (8*deltaBound d*u^2) ∧
        (∀ v ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p v = ℓ →
          ((tripodProviders.localData x).hv v:ℝ) < Real.sqrt (tripodProviders.h x)) ∧
        tripodProviders.h x ≤ (thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core).qPilot.logQ
          + t * tripodProviders.h x := by
  classical
  by_cases hd : 0 < d
  swap
  · exact ⟨0,fun x hx => (hd ((deg_pos x.1).trans_le hx.2)).elim⟩
  let δ := deltaBound d
  have hδ : 2 ≤ δ := by
    have h := (show (1:ℝ) ≤ d by exact_mod_cast hd)
    dsimp [δ,deltaBound]; linarith
  let η := min (t/2) (1/4)
  have hη : 0 < η := lt_min (half_pos ht) (by norm_num)
  obtain ⟨U,hU⟩ := flexible_log_bound (by linarith : 0 < δ) hη
  obtain ⟨S,hS⟩ := exists_selectedPrime_eventually K d
  obtain ⟨J,hJ⟩ := selectedPrimeAdmissible_eventually K d
  let B := max (4*K.c) 0
  have hev : ∀ᶠ h : ℝ in Filter.atTop,
      S < h ∧ J < h ∧ (max (max 7 chebyshevBoundExplicit.ξ) U)^2 < h ∧
      B/η < h ∧ B + 72 + 24 * max (cyclicConst K) 0 < h :=
    (Filter.eventually_gt_atTop S).and ((Filter.eventually_gt_atTop J).and
      ((Filter.eventually_gt_atTop _).and ((Filter.eventually_gt_atTop _).and (Filter.eventually_gt_atTop _))))
  obtain ⟨H,hH⟩ := Filter.eventually_atTop.mp hev
  refine ⟨H,fun x hx hh u hu => ?_⟩
  let P := tripodProviders
  let L := P.localData x
  let h := P.h x
  obtain ⟨hs,hj,hr,hb,hcyc⟩ := hH h hh.le
  have hrad := Real.le_sqrt_of_sq_le hr.le
  have hu7 := ((le_max_left 7 _).trans (le_max_left _ _)).trans hrad
  have huξ := ((le_max_right 7 _).trans (le_max_left _ _)).trans hrad
  have huU := ((le_max_right _ _).trans hrad).trans hu
  have hu0 : 0 < u := by linarith only [hu7,hu]
  have hh0 : 0 < h := (sq_nonneg _).trans_lt hr
  have hdeg : L.deg ≤ 552960*d := (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
    (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans (Nat.mul_le_mul_left _ hx.2)
  have hdeg' : (L.deg:ℝ) ≤ δ := by dsimp [δ,deltaBound]; exact_mod_cast hdeg
  obtain ⟨ℓ,hp,hlo,hup,hn,hsmall,hstrong⟩ := exists_prime_flexible_window L chebyshevBoundExplicit
    hδ hdeg' huξ hu
  have h7 : 7 ≤ ℓ := by exact_mod_cast hu7.trans (hu.trans hlo)
  have hz : L.heightEq ℓ ≤ η*h := by
    have h := heightEq_le_of_orders L (div_nonneg hh0.le hu0.le) (ℓ := ℓ)
      (fun v hv he => (le_div_iff₀ hu0).mpr (by rw [mul_comm]; exact (hstrong v hv he).le))
    exact h.trans ((mul_le_mul_of_nonneg_left (hU u huU ℓ hp hup) (div_nonneg hh0.le hu0.le)).trans_eq
      (by field_simp))
  have hbnd : L.heightEq 2 ≤ B := twoAdicBound P K x hx.1
  have hb' : B ≤ η*h := by linarith only [(div_lt_iff₀ hη).mp hb]
  have hsplit : h = L.heightEq 2 + L.heightEq ℓ + L.heightOther 2 ℓ := L.height_eq_add _ _ (by omega)
  have hother : 0 < L.heightOther 2 ℓ := by
    have hηh := mul_le_mul_of_nonneg_right (min_le_right (t/2) (1/4:ℝ)) hh0.le
    change η*h ≤ 1/4*h at hηh
    linarith only [hh0,hsplit,hz,hbnd,hb',hηh]
  obtain ⟨q,s⟩ := hS x hx hs
  have A := admissible_of_large_away_height K d x hx hp h7 hn
    (by change _ < h-L.heightEq 2; linarith only [hbnd,hcyc]) hother (hJ x hx hj q s).core
  refine ⟨ℓ,hp,A,hlo,hup,hsmall,?_⟩
  have he := (P.curve x).logQ_eq (P.arith x) (P.tate x) hp A.seven (P.modRep x ℓ hp)
    A.sl2 A.nondiv A.bad A.core
  change (thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core).qPilot.logQ = L.heightOther 2 ℓ at he
  change h ≤ _ + t*h
  rw [he]
  have hηh := mul_le_mul_of_nonneg_right (min_le_left (t/2) (1/4:ℝ)) hh0.le
  change η*h ≤ t/2*h at hηh
  linarith only [hηh,hz,hsplit,hbnd,hb']

/-- Every real power from the square root up to exponent one (excluded)
gives a sublinear auxiliary prime with sublinear discarded Tate height.
The explicit upper bound on the prime is 60δ h^α log h. -/
theorem exists_admissible_power_prime (K : CompactlyBounded) (d : ℕ) {α t : ℝ}
    (hα : 1/2 ≤ α) (hα1 : α < 1) (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      let h := tripodProviders.h x
      ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        h^α ≤ ℓ ∧ (ℓ:ℝ) ≤ t*h ∧
        (∀ v ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p v = ℓ →
          ((tripodProviders.localData x).hv v:ℝ) < Real.sqrt h) ∧
        h ≤ (thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core).qPilot.logQ + t*h ∧
        (ℓ:ℝ) ≤ 60*deltaBound d*h^α*Real.log h := by
  by_cases hd : 0 < d
  swap
  · exact ⟨0,fun x hx => (hd ((deg_pos x.1).trans_le hx.2)).elim⟩
  let δ := deltaBound d
  have hδ : 0 < δ := by dsimp [δ,deltaBound]; positivity
  obtain ⟨H,hH⟩ := exists_admissible_flexible_prime K d ht
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (sub_pos.mpr hα1)).bound (show 0 < t/(60*δ) by positivity))
  refine ⟨max (max H L) (max 1 (8*δ)),fun x hx hh => ?_⟩
  let h := tripodProviders.h x
  have hmax := (le_max_right (max H L) (max 1 (8*δ))).trans hh.le
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hmax
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hδh : 8*δ ≤ h := (le_max_right _ _).trans hmax
  let u := h^α
  have hu0 : 0 < u := Real.rpow_pos_of_pos hh0 _
  have hu : Real.sqrt h ≤ u := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hh1 hα
  have huh : u ≤ h := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hh1 hα1.le
  obtain ⟨ℓ,hp,A,hlo,hup,hsmall,hQ⟩ := hH x hx
    (((le_max_left H L).trans (le_max_left _ _)).trans_lt hh) u hu
  have hlog : Real.log (8*δ*u^2) ≤ 3*Real.log h := by
    have he : 8*δ*u^2 ≤ h^3 := by
      rw [show h^3 = h*h^2 by ring]
      exact mul_le_mul hδh (pow_le_pow_left₀ hu0.le huh _) (sq_nonneg _) hh0.le
    simpa using (Real.log_le_log (by positivity) he)
  have hsize : (ℓ:ℝ) ≤ 60*δ*u*Real.log h := hup.trans <| (mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 20*δ*u by positivity)).trans_eq (by ring)
  have hlog' := hL h (((le_max_right H L).trans (le_max_left _ _)).trans hh.le)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hh1),
    abs_of_nonneg (Real.rpow_nonneg hh0.le _)] at hlog'
  have hrest : u * h^(1-α) = h := by
    rw [show u = h^α from rfl,← Real.rpow_add hh0,show α+(1-α)=1 by ring,Real.rpow_one]
  refine ⟨ℓ,hp,A,hlo,hsize.trans ?_,hsmall,hQ,hsize⟩
  calc 60*δ*u*Real.log h ≤ 60*δ*u*(t/(60*δ)*h^(1-α)) :=
        mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = t*(u*h^(1-α)) := by field_simp
    _ = t*h := by rw [hrest]

end MochizukiABC
