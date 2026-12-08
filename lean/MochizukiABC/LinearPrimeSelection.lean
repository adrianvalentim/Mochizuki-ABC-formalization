import MochizukiABC.FlexiblePrimeSelection

namespace MochizukiABC

open Iut Iut.Tripod Finset

/-- At a fixed positive fraction of the height there is a prime avoiding every
order, with bounded orders over the prime itself. The bound M is uniform in
the local height data of degree at most δ. -/
theorem exists_prime_linear_window (cheb : ChebyshevBound) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (L : LocalHeightData) (_ : (L.deg:ℝ) ≤ δ)
      (_ : max M cheb.ξ ≤ t/10*L.height),
      ∃ ℓ : ℕ, ℓ.Prime ∧ t/10*L.height ≤ ℓ ∧ (ℓ:ℝ) ≤ t*L.height ∧
        (∀ v ∈ L.bad, ¬ ℓ ∣ L.hv v) ∧ (∀ v ∈ L.bad, L.p v = ℓ → (L.hv v:ℝ) < M) := by
  classical
  let γ := t/(30*δ)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound hγ)
  let M := max 1 (max T (1/γ))
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨M,hM1,fun L hd hu => ?_⟩
  let u := t/10*L.height
  let V := L.bad.filter fun v => M ≤ (L.hv v:ℝ)
  let E := V.biUnion fun v => (L.hv v).primeFactors ∪ {L.p v}
  let A := Nat.primesLE ⌊u⌋₊ ∪ E
  have hM : M ≤ u := (le_max_left _ _).trans hu
  have hξ : cheb.ξ ≤ u := (le_max_right _ _).trans hu
  have hu0 : 0 ≤ u := (zero_le_one.trans hM1).trans hM
  have hsb : V ⊆ L.bad := filter_subset _ _
  have hentry (v : L.ι) (hv : v ∈ V) :
      Real.log (L.hv v) + Real.log (L.p v) ≤ 3*γ*((L.hv v:ℝ)*L.f v*Real.log (L.p v)) := by
    obtain ⟨hb,hm⟩ := mem_filter.mp hv
    have hlog := hT (L.hv v) (((le_max_left _ _).trans (le_max_right 1 _)).trans hm)
    simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (L.hv v:ℝ) by positivity),
      abs_of_nonneg (log_natCast_nonneg _)] at hlog
    have hinv : 1/γ ≤ (L.hv v:ℝ) := ((le_max_right _ _).trans (le_max_right 1 _)).trans hm
    have hprod := (div_le_iff₀ hγ).mp hinv
    have hf : (1:ℝ) ≤ L.f v := by exact_mod_cast L.one_le_f v hb
    have hg := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ L.p v by exact_mod_cast (L.p_prime v hb).two_le)
    have hl : 1/2 ≤ Real.log (L.p v) := by linarith only [hg,Real.log_two_gt_d9]
    have hF : (L.hv v:ℝ) * Real.log (L.p v) ≤ (L.hv v:ℝ)*L.f v*Real.log (L.p v) := by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) hf) (log_natCast_nonneg _)
    have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ γ * (L.hv v:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hprod (log_natCast_nonneg (L.p v))
    nlinarith only [h₁,h₂,hlog,mul_le_mul_of_nonneg_left hF hγ.le]
  have he : thetaSet E ≤ u := by
    calc thetaSet E ≤ ∑ v ∈ V, ∑ p ∈ (L.hv v).primeFactors ∪ {L.p v}, Real.log p :=
          sum_biUnion_le_of_nonneg _ _ _ log_natCast_nonneg
      _ ≤ ∑ v ∈ V, 3*γ*((L.hv v:ℝ)*L.f v*Real.log (L.p v)) := by
        apply sum_le_sum
        intro v hv
        have h := sum_log_primeFactors_le (L.hv v) (Nat.ne_of_gt (L.one_le_hv v (hsb hv)))
        exact (sum_union_le_of_nonneg _ _ _ log_natCast_nonneg).trans ((add_le_add h
          (by simp : (∑ p ∈ ({L.p v}:Finset ℕ), Real.log p) ≤ Real.log (L.p v))).trans (hentry v hv))
      _ ≤ 3*γ*((L.deg:ℝ)*L.height) := by
        rw [← mul_sum,L.deg_mul_height]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hsb fun v _ _ => L.term_nonneg v) (by positivity)
      _ ≤ 3*γ*(δ*L.height) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hd L.height_nonneg) (by positivity)
      _ = u := by dsimp [γ,u]; field_simp; ring
  have htheta : thetaSet A ≤ 2*u+u := by
    have h := cheb.upper u hξ
    rw [Chebyshev.theta_eq_sum_primesLE] at h
    exact (sum_union_le_of_nonneg _ _ _ log_natCast_nonneg).trans (add_le_add h he)
  obtain ⟨ℓ,hp,hA,hup⟩ := cheb.exists_prime_notMem A
  have hlo : u ≤ ℓ := by
    by_contra! hn
    apply hA (mem_union_left _ ?_)
    change ℓ ∈ Nat.primesBelow (⌊u⌋₊+1)
    exact Nat.mem_primesBelow.mpr ⟨by have := Nat.le_floor hn.le; omega,hp⟩
  have hE (v) (hv : v ∈ V) : ℓ ∉ (L.hv v).primeFactors ∪ {L.p v} := fun hm =>
    hA (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hm⟩))
  have hhi : (ℓ:ℝ) ≤ t*L.height := by
    calc (ℓ:ℝ) ≤ 10*u := by linarith only [hup,htheta,hξ,hu0]
      _ = _ := by dsimp [u]; ring
  refine ⟨ℓ,hp,hlo,hhi,?_,?_⟩
  · intro v hv hdvd
    have hle := Nat.le_of_dvd (L.one_le_hv v hv) hdvd
    exact hE v (mem_filter.mpr ⟨hv, hM.trans (hlo.trans (by exact_mod_cast hle))⟩)
      (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,hdvd,Nat.ne_of_gt (L.one_le_hv v hv)⟩))
  · intro v hv heq
    exact lt_of_not_ge fun hh => hE v (mem_filter.mpr ⟨hv,hh⟩) (mem_union_right _ (by simp [heq]))

/-- At every fixed positive linear scale, the local orders above the
chosen prime are uniformly bounded. The allowed fraction of discarded
Tate height is independent of the scale of the prime interval. -/
theorem exists_admissible_linear_prime_bounded_orders (K : CompactlyBounded) (d : ℕ)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ M H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      let h := tripodProviders.h x
      let L := tripodProviders.localData x
      ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        (t/10)*h ≤ ℓ ∧ (ℓ:ℝ) ≤ t*h ∧
        (∀ v ∈ L.bad, L.p v = ℓ → (L.hv v:ℝ) < Real.sqrt h) ∧
        h ≤ (thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core).qPilot.logQ + ε*h ∧
        (∀ v ∈ L.bad, L.p v = ℓ → (L.hv v:ℝ) < M) := by
  by_cases hd : 0 < d
  swap
  · exact ⟨0,0,fun x hx => (hd ((deg_pos x.1).trans_le hx.2)).elim⟩
  let P := tripodProviders
  let δ := deltaBound d
  have hδ : 0 < δ := by dsimp [δ,deltaBound]; positivity
  obtain ⟨M,hM,hsel⟩ := exists_prime_linear_window chebyshevBoundExplicit hδ ht
  have hM0 := zero_lt_one.trans_le hM
  let η := min (ε/2) (1/4)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  let B := max (4*K.c) 0
  obtain ⟨G,hG⟩ := exists_admissible_flexible_prime K d hε
  have hevent : ∀ᶠ h : ℝ in Filter.atTop, G < h ∧
      max (max M chebyshevBoundExplicit.ξ) 7/(t/10) < h ∧ M^2 < h ∧
      B/η < h ∧ B+72+24*max (cyclicConst K) 0 < h ∧ M*Real.log (t*h) ≤ η*h := by
    filter_upwards [Filter.eventually_gt_atTop G,Filter.eventually_gt_atTop (max (max M chebyshevBoundExplicit.ξ) 7/(t/10)),
      Filter.eventually_gt_atTop (M^2),Filter.eventually_gt_atTop (B/η),
      Filter.eventually_gt_atTop (B+72+24*max (cyclicConst K) 0),
      Filter.eventually_gt_atTop (2*M*Real.log t/η),Filter.eventually_ge_atTop (1:ℝ),
      Real.isLittleO_log_id_atTop.bound (show 0 < η/(2*M) by positivity)] with h hg hw hs hb hc hconst hh hlog
    refine ⟨hg,hw,hs,hb,hc,?_⟩
    have h0 := zero_lt_one.trans_le hh
    simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg h0.le,abs_of_nonneg (Real.log_nonneg hh)] at hlog
    rw [Real.log_mul ht.ne' h0.ne',mul_add]
    have hlog' : Real.log h * (2*M) ≤ η*h := by
      apply (le_div_iff₀ (by positivity : 0 < 2*M)).mp
      linarith only [show Real.log h ≤ η*h/(2*M) by rwa [div_mul_eq_mul_div] at hlog]
    linarith only [hlog',(div_lt_iff₀ hη).mp hconst]
  obtain ⟨H,hH⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨M,H,fun x hx hh => ?_⟩
  let h := P.h x
  let L := P.localData x
  obtain ⟨hg,hw,hs,hb,hcyc,hlog⟩ := hH h hh.le
  have hh0 : 0 < h := (sq_nonneg _).trans_lt hs
  have hwin : max (max M chebyshevBoundExplicit.ξ) 7 ≤ (t/10)*h := by
    linarith only [(div_lt_iff₀ (show 0 < t/10 by positivity)).mp hw]
  have hdeg : L.deg ≤ 552960*d := (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
    (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans (Nat.mul_le_mul_left _ hx.2)
  have hdeg' : (L.deg:ℝ) ≤ δ := by dsimp [δ,deltaBound]; exact_mod_cast hdeg
  obtain ⟨ℓ,hp,hlo,hup,hn,hm⟩ := hsel L hdeg' ((le_max_left _ _).trans hwin)
  have h7 : 7 ≤ ℓ := by exact_mod_cast ((le_max_right _ _).trans hwin).trans hlo
  have hℓ : L.heightEq ℓ ≤ η*h := (heightEq_le_of_orders L hM0.le
    (fun v hv he => (hm v hv he).le)).trans ((mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hp.pos) hup) hM0.le).trans hlog)
  have h2 : L.heightEq 2 ≤ B := twoAdicBound P K x hx.1
  have hB : B ≤ η*h := by linarith only [(div_lt_iff₀ hη).mp hb]
  have hsplt : h = L.heightEq 2 + L.heightEq ℓ + L.heightOther 2 ℓ := L.height_eq_add _ _ (by omega)
  have haway : 0 < L.heightOther 2 ℓ := by
    have hsmall := mul_le_mul_of_nonneg_right (min_le_right (ε/2) (1/4:ℝ)) hh0.le
    change η*h ≤ 1/4*h at hsmall
    linarith only [hh0,h2,hB,hℓ,hsplt,hsmall]
  obtain ⟨q,hq,A₀,_⟩ := hG x hx hg (Real.sqrt h) le_rfl
  have A := admissible_of_large_away_height K d x hx hp h7 hn
    (by change _ < h-L.heightEq 2; linarith only [h2,hcyc]) haway A₀.core
  refine ⟨ℓ,hp,A,hlo,hup,fun v hv he => (hm v hv he).trans_le (Real.le_sqrt_of_sq_le hs.le),?_,hm⟩
  have he := (P.curve x).logQ_eq (P.arith x) (P.tate x) hp A.seven (P.modRep x ℓ hp)
    A.sl2 A.nondiv A.bad A.core
  change (thetaDataOf P x hp A.seven A.sl2 A.nondiv A.bad A.core).qPilot.logQ = L.heightOther 2 ℓ at he
  change h ≤ _ + ε*h
  rw [he]
  have hsmall := mul_le_mul_of_nonneg_right (min_le_left (ε/2) (1/4:ℝ)) hh0.le
  change η*h ≤ ε/2*h at hsmall
  linarith only [h2,hB,hℓ,hsplt,hsmall]

/-- Selection in [(t/10)h,th] with genuine admissibility, (P3) for the
original local orders, and omitted Tate height at most th. -/
theorem exists_admissible_linear_prime (K : CompactlyBounded) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ H : ℝ, ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      let h := tripodProviders.h x
      let L := tripodProviders.localData x
      ∃ (ℓ : ℕ) (hp : ℓ.Prime) (A : AdmissibleLegendrePrime x hp),
        (t/10)*h ≤ ℓ ∧ (ℓ:ℝ) ≤ t*h ∧
        (∀ v ∈ L.bad, L.p v = ℓ → (L.hv v:ℝ) < Real.sqrt h) ∧
        h ≤ (thetaDataOf tripodProviders x hp A.seven A.sl2 A.nondiv A.bad A.core).qPilot.logQ + t*h := by
  obtain ⟨_,H,hH⟩ := exists_admissible_linear_prime_bounded_orders K d ht ht
  refine ⟨H,fun x hx hh => ?_⟩
  obtain ⟨ℓ,hp,A,hlo,hhi,hP3,hq,_⟩ := hH x hx hh
  exact ⟨ℓ,hp,A,hlo,hhi,hP3,hq⟩

end MochizukiABC
