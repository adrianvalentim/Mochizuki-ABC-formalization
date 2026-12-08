import MochizukiABC.TripleCompactCount
import MochizukiABC.PrimeFamily
import MochizukiABC.DyadicTriple

namespace MochizukiABC

open Iut Iut.Tripod NumberField

/-- A compact bound for the ratios of the entries at 2 and at infinity. -/
noncomputable def tripleCompact (k : ℕ) : CompactlyBounded where
  V := {2}
  prime := by simpa using Nat.prime_two
  two_mem := by simp
  c := k * Real.log 2

theorem triplePoint_mem_tripleCompact {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : TripleCompactConditions k a b) : triplePoint a b ha hb ∈ (tripleCompact k).set := by
  obtain ⟨hA,hB,ha2,hb2,hc2⟩ := h
  let x := triplePoint a b ha hb
  let K := fieldOf x.1
  have hgen : gen x.1 = (a : K) / ((a+b : ℕ) : K) := by
    rw [show gen x.1 = algebraMap ℚ K ((a : ℚ)/(a+b)) from gen_ratPt _ _]
    simp
  have hsub : gen x.1 - 1 = -((b : K) / ((a+b : ℕ) : K)) := by
    rw [hgen,div_sub_one (Nat.cast_ne_zero.mpr (by omega)),← neg_div]
    congr 1
    push_cast
    ring
  have hc : 0 < a+b := by omega
  constructor
  · intro v hv
    have hv' : residueChar v = 2 := by simpa [tripleCompact] using hv
    have hd : Module.finrank ℚ K = 1 := finrank_fieldOf_ratPt _ _
    have hdeg : localDeg K v = 1 := by
      have h' := sum_localDeg_filter_le ({v} : Finset (FinitePlace K)) 2
      have hle : localDeg K v ≤ 1 := by simpa [Finset.filter_singleton,hv',hd] using h'
      exact hle.antisymm (LocalConstruct.localDeg_pos v)
    have logv {n : ℕ} (hn : 0 < n) (hnk : ¬ 2^k ∣ n) :
        -(k * Real.log 2) ≤ Real.log (v (n:K)) ∧ Real.log (v (n:K)) ≤ 0 := by
      have ho := ordp_natCast v hn.ne'
      rw [ordp,hdeg,hv',Nat.cast_one,Nat.cast_ofNat,one_mul,
        div_eq_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] at ho
      have hnrm : ‖(n : completionAt K v)‖ = v (n:K) := by
        rw [← FinitePlace.norm_embedding_eq, map_natCast]
      rw [hnrm] at ho
      have hk : padicValNat 2 n < k := Nat.lt_of_not_ge fun hh =>
        hnk ((padicValNat_dvd_iff_le_of_ne_one (by decide) hn.ne').mpr hh)
      have hkl := mul_le_mul_of_nonneg_right (show (padicValNat 2 n : ℝ) ≤ k by exact_mod_cast hk.le)
        (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
      have hn0 : 0 ≤ (padicValNat 2 n : ℝ) * Real.log 2 := by positivity [Real.log_pos one_lt_two]
      constructor <;> linarith only [ho,hkl,hn0]
    have hln {n : ℕ} (hn : 0 < n) : v (n:K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn.ne')
    change |Real.log (v (gen x.1))| ≤ k*Real.log 2 ∧ |Real.log (v (gen x.1-1))| ≤ k*Real.log 2
    rw [hsub,hgen,map_neg_eq_map,map_div₀,map_div₀,Real.log_div (hln ha) (hln hc),
      Real.log_div (hln hb) (hln hc)]
    obtain ⟨hca,hcb⟩ := logv hc hc2
    constructor
    · obtain ⟨h₁,h₂⟩ := logv ha ha2
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · obtain ⟨h₁,h₂⟩ := logv hb hb2
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro w
    have arch {n c : ℕ} (hn : 0 < n) (hnc : n ≤ c) (hcn : c ≤ 2^k*n) :
        |Real.log ((n:ℝ)/c)| ≤ k*Real.log 2 := by
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      have hc' : (0:ℝ)<c := by exact_mod_cast hn.trans_le hnc
      rw [abs_of_nonpos (Real.log_nonpos (by positivity) ((div_le_one hc').mpr (by exact_mod_cast hnc))),
        ← Real.log_inv,inv_div, ← Real.log_pow]
      exact Real.log_le_log (by positivity) ((div_le_iff₀ hn').mpr (by exact_mod_cast hcn))
    change |Real.log (w (gen x.1))| ≤ k*Real.log 2 ∧ |Real.log (w (gen x.1-1))| ≤ k*Real.log 2
    rw [hsub,hgen, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
      map_neg,map_div₀,map_div₀,norm_neg,norm_div,norm_div]
    simp only [map_natCast,Complex.norm_natCast]
    exact ⟨arch ha (by omega) hA,arch hb (by omega) hB⟩

/-- The sum c is the reduced denominator of the tripod point, so bounded
canonical height bounds c uniformly for primitive positive triples. -/
theorem log_sum_le_triplePoint_htCan {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Real.log ((a+b : ℕ):ℝ) ≤ htCan (triplePoint a b ha hb) := by
  letI := legendre_isElliptic_triple a b ha hb
  let q : ℚ := (a:ℚ)/((a+b:ℕ):ℚ)
  have h0 : q ≠ 0 := by dsimp [q]; positivity
  have h1 : q ≠ 1 := by dsimp [q]; push_cast; exact ne_one_of_legendre_isElliptic
  have hden : q.den = a+b := by
    have hcop : a.Coprime (a+b) := Nat.coprime_self_add_right.mpr hab
    have h := Rat.den_div_eq_of_coprime (a := (a:ℤ)) (b := ((a+b:ℕ):ℤ)) (by positivity) (by simpa only [Int.natAbs_natCast] using hcop)
    simp only [Int.cast_natCast] at h
    exact Int.natCast_inj.mp h
  have hh := logHeight₁_le_htCan_ratPt h0 h1
  rw [Rat.logHeight₁_eq_log_max] at hh
  have hx : ratPt q h0 h1 = triplePoint a b ha hb := by
    apply Subtype.ext
    change (algebraMap ℚ Qbar) q = (algebraMap ℚ Qbar) _
    congr 1
    simp [q]
  rw [← hx, ← hden]
  exact (Real.log_le_log (by exact_mod_cast q.den_pos) (by exact_mod_cast le_max_right q.num.natAbs q.den)).trans hh

/-- On the compact exhaustion, every sufficiently large primitive sum gives
at least one selected prime, and every selected prime is genuinely admissible. -/
theorem tripleCompact_selection (k : ℕ) : ∃ C : ℕ, ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (_ : a.Coprime b) (_ : C < a+b) (_ : TripleCompactConditions k a b),
    let x := triplePoint a b ha hb
    (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ ℓ (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        AdmissibleLegendrePrime x s.prime := by
  let K := tripleCompact k
  obtain ⟨H,hH⟩ := exists_selectedPrime_eventually K 1
  obtain ⟨L,hL⟩ := selectedPrimeAdmissible_eventually K 1
  obtain ⟨B,hB⟩ := (legendreHeight tripodProviders K).2
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.exp ((max H L)/6+B))
  refine ⟨C,?_⟩
  intro a b ha hb hab hc hcomp
  let x := triplePoint _ _ ha hb
  have hx : x ∈ K.set ∩ ptLE 1 := ⟨triplePoint_mem_tripleCompact ha hb hcomp,(deg_ratPt _ _).le⟩
  have hbig : (max H L)/6+B < Real.log ((a+b:ℕ):ℝ) :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast (add_pos ha hb))).mpr (hC.trans (by exact_mod_cast hc))
  have hcan := log_sum_le_triplePoint_htCan ha hb hab
  have hh := hB x hx.1
  change htCan x ≤ 1/6 * tripodProviders.h x + B at hh
  change Real.log ((a+b:ℕ):ℝ) ≤ htCan x at hcan
  have hhigh : max H L < tripodProviders.h x := by linarith only [hbig,hcan,hh]
  exact ⟨hH x hx ((le_max_left _ _).trans_lt hhigh), hL x hx ((le_max_right _ _).trans_lt hhigh)⟩

end MochizukiABC
