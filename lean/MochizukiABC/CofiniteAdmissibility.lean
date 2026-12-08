import MochizukiABC.TripodReduction
import Iut.Arakelov.Container

/-!
# Eventual admissibility at a fixed Legendre point

An odd place of multiplicative reduction contributes positively to the Tate
height away from two. For a fixed point this makes the cyclic-subgroup bound
impossible at all sufficiently large primes.
-/

namespace MochizukiABC

open Iut Iut.Tripod Filter NumberField
open scoped Topology

/-- A single tripod point belongs to a compactly bounded set supported at two. -/
theorem exists_compactlyBounded_mem (x : Pt) : ∃ K : CompactlyBounded, x ∈ K.set := by
  classical
  let V : Finset ℕ := {2}
  let f (w : FinitePlace (fieldOf x.1)) :=
    max |Real.log (w (gen x.1))| |Real.log (w (gen x.1 - 1))|
  let g (w : NumberField.InfinitePlace (fieldOf x.1)) :=
    max |Real.log (w (gen x.1))| |Real.log (w (gen x.1 - 1))|
  obtain ⟨c, hc⟩ := ((Arakelov.finite_residueChar_mem (K := fieldOf x.1) V).image f).bddAbove
  obtain ⟨d, hd⟩ := (Set.finite_range g).bddAbove
  refine ⟨⟨V, by simp [V, Nat.prime_two], by simp [V], max c d⟩, ?_, ?_⟩
  · intro w hw
    exact max_le_iff.mp ((hc ⟨w, hw, rfl⟩).trans (le_max_left _ _))
  · intro w
    exact max_le_iff.mp ((hd ⟨w, rfl⟩).trans (le_max_right _ _))

private theorem away_height_pos (L : LocalHeightData) {w : L.ι} (hw : w ∈ L.bad)
    (hodd : L.p w ≠ 2) : 0 < L.height - L.heightEq 2 := by
  classical
  rw [L.height_eq_heightOn_add (fun v => L.p v = 2), L.heightEq_eq_heightOn, add_sub_cancel_left]
  apply div_pos _ (by exact_mod_cast (show 0 < L.deg from L.one_le_deg))
  apply Finset.sum_pos' (fun v _ => L.term_nonneg v)
  refine ⟨w, by simpa only [Finset.mem_filter] using And.intro hw hodd, ?_⟩
  exact mul_pos (mul_pos (by exact_mod_cast (L.one_le_hv w hw))
    (by exact_mod_cast (L.one_le_f w hw))) (Real.log_pos (by exact_mod_cast (L.p_prime w hw).one_lt))

private theorem eventually_exceeds_cyclic_bound {u : ℝ} (hu : 0 < u) (C : ℝ) :
    ∀ᶠ ℓ : ℕ in atTop, 2 * Real.log ℓ + C < ((ℓ : ℝ) - 2) / 24 * u := by
  have h : ∀ᶠ x : ℝ in atTop, 2 * Real.log x + C < (x - 2) / 24 * u := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (show 0 < u / 192 by positivity),
      eventually_gt_atTop ((C + u) / (u / 48)), eventually_ge_atTop (0 : ℝ)] with x hlog hC hx
    have hlog' : Real.log x ≤ u / 192 * x := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg hx] using hlog)
    have hC' := (div_lt_iff₀ (by positivity : 0 < u / 48)).mp hC
    nlinarith [mul_nonneg hu.le hx]
  exact tendsto_natCast_atTop_atTop.eventually h

/-- An odd multiplicative place and the point's core imply the existence of genuine
initial theta data at every sufficiently large prime. At these primes, all bad
places have residue characteristic distinct from the auxiliary prime. -/
theorem admissibleLegendrePrime_eventually_of_bad_core (x : Pt)
    (hbad : ∃ w ∈ (tripodProviders.curve x).badAll, residueChar w ≠ 2)
    (hcore : OrbicurveDataSection.HasCoreUniversally (tripodProviders.curve x).F
      (tripodProviders.curve x).E) :
    ∃ N : ℕ, ∀ ℓ ≥ N, ∀ hℓ : ℓ.Prime, AdmissibleLegendrePrime x hℓ ∧
      ∀ w ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p w ≠ ℓ := by
  classical
  obtain ⟨K, hx⟩ := exists_compactlyBounded_mem x
  let L := tripodProviders.localData x
  obtain ⟨w, hw, ho⟩ := hbad
  have hw' : w ∈ L.bad := (tripodProviders.arith x).badAll_finite.mem_toFinset.mpr hw
  have hpos := away_height_pos L hw' ho
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_exceeds_cyclic_bound hpos (cyclicConst K))
  let M := L.bad.sup (fun v => max (L.hv v) (L.p v))
  refine ⟨max 7 (max T (M+1)), fun ℓ hbound hℓ => ?_⟩
  have h7 : 7 ≤ ℓ := (le_max_left _ _).trans hbound
  have hlarge : M < ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hbound)
  have hsize (v) (hv : v ∈ L.bad) : max (L.hv v) (L.p v) ≤ M :=
    Finset.le_sup (f := fun u => max (L.hv u) (L.p u)) hv
  have haway (v) (hv : v ∈ L.bad) : L.p v ≠ ℓ :=
    ((le_max_right _ _).trans (hsize v hv) |>.trans_lt hlarge).ne
  have hnd (v) (hv : v ∈ L.bad) : ¬ ℓ ∣ L.hv v := fun hd =>
    ((le_max_left _ _).trans (hsize v hv) |>.trans_lt hlarge).not_ge
      (Nat.le_of_dvd (L.one_le_hv v hv) hd)
  have hncyc : ¬ (tripodProviders.curve x).HasCyclicSubgroup ℓ := fun hcyc =>
    (hT ℓ ((le_max_left _ _).trans ((le_max_right _ _).trans hbound))).not_ge
      (cyclicBoundOdd tripodProviders K (deg x.1) x ⟨hx, show deg x.1 ≤ deg x.1 from le_rfl⟩ ℓ hℓ h7 hnd hcyc)
  refine ⟨⟨h7, sl2Image tripodProviders x ℓ hℓ (by omega) hnd hncyc
    ⟨w, hw', ho, haway w hw'⟩, ?_, ⟨w, hw, ho, haway w hw'⟩, hcore⟩, haway⟩
  intro v hv
  have hh := hnd v ((tripodProviders.arith x).badAll_finite.mem_toFinset.mpr hv)
  change ¬ ℓ ∣ (if h : v ∈ (tripodProviders.curve x).badAll then
    (tripodProviders.tate x).qOrder v h else 0) at hh
  rwa [dif_pos hv] at hh

/-- One admissible prime at a fixed point implies admissibility at every
sufficiently large prime, with no bad places above the auxiliary prime. -/
theorem admissibleLegendrePrime_eventually_of_admissible (x : Pt) {p : ℕ} {hp : p.Prime}
    (h : AdmissibleLegendrePrime x hp) :
    ∃ N : ℕ, ∀ ℓ ≥ N, ∀ hℓ : ℓ.Prime, AdmissibleLegendrePrime x hℓ ∧
      ∀ w ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p w ≠ ℓ := by
  obtain ⟨w, hw, hw2, _⟩ := h.bad
  exact admissibleLegendrePrime_eventually_of_bad_core x ⟨w, hw, hw2⟩ h.core

/-- The two prime-independent properties needed for admissibility are also necessary. -/
theorem exists_admissibleLegendrePrime_iff (x : Pt) :
    (∃ (p : ℕ) (hp : p.Prime), AdmissibleLegendrePrime x hp) ↔
      (∃ w ∈ (tripodProviders.curve x).badAll, residueChar w ≠ 2) ∧
        OrbicurveDataSection.HasCoreUniversally (tripodProviders.curve x).F
          (tripodProviders.curve x).E := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨w, hw, ho, _⟩ := h.bad
    exact ⟨⟨w, hw, ho⟩, h.core⟩
  · rintro ⟨hw, hc⟩
    obtain ⟨N, hN⟩ := admissibleLegendrePrime_eventually_of_bad_core x hw hc
    obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
    exact ⟨p, hp, (hN p hNp hp).1⟩

/-- Once the auxiliary prime avoids the bad residue characteristics, the
unscaled q-pilot degree is the full Tate height away from two and is
independent of the auxiliary prime. -/
theorem thetaData_logQ_eq_height_sub_heightEq_of_away (x : Pt) {ℓ : ℕ} {hℓ : ℓ.Prime}
    (a : AdmissibleLegendrePrime x hℓ)
    (haway : ∀ w ∈ (tripodProviders.localData x).bad, (tripodProviders.localData x).p w ≠ ℓ) :
    (thetaDataOf tripodProviders x hℓ a.seven a.sl2 a.nondiv a.bad a.core).qPilot.logQ =
      tripodProviders.h x - (tripodProviders.localData x).heightEq 2 := by
  classical
  let L := tripodProviders.localData x
  have he : L.bad.filter (fun v => L.p v = ℓ) = ∅ :=
    Finset.filter_eq_empty_iff.mpr haway
  have hzero : L.heightEq ℓ = 0 := by simp [LocalHeightData.heightEq, he]
  have h7 := a.seven
  have hsplit := L.height_eq_add 2 ℓ (by omega)
  rw [hzero, add_zero] at hsplit
  have hq := (tripodProviders.curve x).logQ_eq (tripodProviders.arith x) (tripodProviders.tate x)
    hℓ a.seven (tripodProviders.modRep x ℓ hℓ) a.sl2 a.nondiv a.bad a.core
  change (thetaDataOf tripodProviders x hℓ a.seven a.sl2 a.nondiv a.bad a.core).qPilot.logQ =
    L.heightOther 2 ℓ at hq
  rw [hq]
  change L.heightOther 2 ℓ = L.height - L.heightEq 2
  linarith only [hsplit]

end MochizukiABC
