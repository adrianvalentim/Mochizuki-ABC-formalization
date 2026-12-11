import MochizukiABC.GaussianLocalization
import MochizukiABC.PrimeStripPacket
import MochizukiABC.HullRationality
import Iut.Frobenioid.NaiveFrob
import Iut.NumberTheory.SixExponentials.LogPrimes

/-!
# Can an extra comparison of real rays save just the total pilot?

The scale aligning the two classes is unique. Over a rational field
of moduli, if the relative local degrees differ, that scale is irrational.
Even one rational comparison at a marked place is incompatible with it.
-/
noncomputable section
namespace MochizukiABC.GaussianLocalization

open Iut Iut.Multiradial.PrimeStrip Iut.Frobenioid Iut.Frobenioid.GlobalRealified
  CategoryTheory NumberField
open scoped Classical

variable {D : InitialThetaData.{0}} (P : FRlfBlackStrip D)

def marked (D : InitialThetaData.{0}) := (vbad_finite D.bad_finite).toFinset

theorem mem_marked (v : Vnon D) : v ∈ marked D ↔ v ∈ D.VBad := by
  simp [marked]

/-- The line of the generated ideals in ordinary divisor coordinates. -/
def generated : GlobalRealified D.Fmod := ⟨pt, -calibratedStripDivisor P.X⟩

theorem generated_degree : (generated P).degree = -∑ v ∈ marked D, r v := by
  change degArith _ (-calibratedStripDivisor P.X) = _
  rw [map_neg, degArith_apply, Finsupp.sum]
  have he : ∀ v, (calibratedStripDivisor P.X).1 v =
      stripPilotWeight P.X v / Real.log (Arakelov.primeNorm v) := fun _ => rfl
  have hs : (calibratedStripDivisor P.X).1.support ⊆ marked D := by
    intro v hv
    by_contra hn
    rw [mem_marked] at hn
    exact (Finsupp.mem_support_iff.mp hv) (by rw [he]; simp [stripPilotWeight,hn])
  have hz : (calibratedStripDivisor P.X).2 = 0 := rfl
  rw [hz]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,neg_inj]
  rw [Finset.sum_subset hs (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv,zero_mul])]
  apply Finset.sum_congr rfl
  intro v _
  rw [he,div_mul_cancel₀ _ (Real.log_pos (Arakelov.one_lt_primeNorm v)).ne',
    stripPilotWeight_eq]
  rfl

theorem source_degree :
    (stripPilotLine P.X).degree = -∑ v ∈ marked D, d v * r v := by
  change degArith _ (-stripPilotDivisor P.X) = _
  rw [map_neg,stripPilotDivisor,map_sum,neg_inj]
  exact Finset.sum_congr rfl fun v hv => primitive_degree P v ((mem_marked v).mp hv)

theorem generated_neg : (generated P).degree < 0 := by
  rw [generated_degree,neg_lt_zero]
  obtain ⟨v,hv⟩ := D.global.bad_nonempty
  exact Finset.sum_pos (fun w hw => r_pos P w ((mem_marked w).mp hw))
    ⟨v,(mem_marked v).mpr hv⟩

def ratio : ℝ := (generated P).degree / (stripPilotLine P.X).degree

theorem ratio_pos : 0 < ratio P :=
  div_pos_of_neg_of_neg (generated_neg P) (stripPilotLine_degree_neg P)

theorem ratio_mul : ratio P * (stripPilotLine P.X).degree = (generated P).degree :=
  div_mul_cancel₀ _ (stripPilotLine_degree_neg P).ne

theorem ratio_lt_one : ratio P < 1 := by
  rw [ratio,div_lt_iff_of_neg (stripPilotLine_degree_neg P),one_mul,
    generated_degree,source_degree,neg_lt_neg_iff]
  obtain ⟨v,hv⟩ := D.global.bad_nonempty
  apply Finset.sum_lt_sum_of_nonempty ⟨v,(mem_marked v).mpr hv⟩
  intro w hw
  have h := (mem_marked w).mp hw
  exact lt_mul_left (r_pos P w h)
    ((show (1:ℝ) < D.ℓ by exact_mod_cast D.prime.ℓ_prime.one_lt).trans_le
      (stripPilot_localDeg_ge_ell w h))

/-- Choosing a real equivalence by hand can always identify the two
total lines, but the scalar is determined by that requirement. -/
theorem scale_matches_iff (t : ℝ) (ht : 0 < t) :
    Nonempty ((scale t ht).obj (stripPilotLine P.X) ≅ generated P) ↔ t = ratio P := by
  rw [nonempty_iso_iff_degree_eq, degree_scale, ratio,
    eq_div_iff (stripPilotLine_degree_neg P).ne]

/-- With ordinary restriction an extra place-dependent scale makes the
marked square commute for any global scale, including 1. -/
theorem modified_square (t : ℝ) (v : Vnon D) (hv : v ∈ D.VBad) :
    ordinary v (t • stripPilotDivisor P.X) = t * d v * profile v 1 := by
  rw [mul_assoc,← ordinary_pilot P v hv]
  simp only [ordinary,coord_inl,Prod.smul_fst,Finsupp.smul_apply,smul_eq_mul,mul_div_assoc]

theorem d_cast (v : Vnon D) : ∃ n : ℕ, d v = n :=
  ⟨relRamIdx (D.V.sectFin v) v * relInertDeg (D.V.sectFin v) v,rfl⟩

/-- Independence of logarithms of primes makes even equality of the
total degree detect every rational coefficient. -/
theorem rational_match {j : ℚ} (hj : D.E.j = algebraMap ℚ D.F j)
    (t : ℚ) (ht : (t : ℝ) = ratio P) (v : Vnon D) (hv : v ∈ D.VBad) :
    (t : ℝ) * d v = 1 := by
  let p := fun u : Vnon D => (⟨residueChar u,residueChar_prime u⟩ : Nat.Primes)
  have hinj : Function.Injective p := residueChar_injective_of_finrank_mod_one D
    ((finrank_mod_one_iff_rational_j D).mpr ⟨j,hj⟩)
  have hli := Real.linearIndependent_log_primes.comp p hinj
  choose n hn using (d_cast (D := D))
  let a (u : Vnon D) : ℚ :=
    (t * n u - 1) * (-(padicValRat (residueChar u) j : ℚ) / (2 * D.ℓ))
  have ha (u : Vnon D) (hu : u ∈ D.VBad) :
      (a u : ℝ) * Real.log (residueChar u) = (t : ℝ) * (d u * r u) - r u := by
    rw [rational_weight hj u hu,hn u]
    unfold a
    push_cast
    ring
  have hsum := ratio_mul P
  rw [← ht,generated_degree,source_degree,mul_neg,neg_inj,Finset.mul_sum] at hsum
  have he : ∑ u ∈ marked D, a u • Real.log (residueChar u) = 0 := by
    simp only [Rat.smul_def]
    rw [Finset.sum_congr rfl (fun u hu => ha u ((mem_marked u).mp hu)),
      Finset.sum_sub_distrib,hsum,sub_self]
  have hz : a v = 0 := linearIndependent_iff'.mp hli (marked D) a he v ((mem_marked v).mpr hv)
  have h := ha v hv
  rw [hz,Rat.cast_zero,zero_mul,← mul_assoc] at h
  apply mul_right_cancel₀ (r_pos P v hv).ne'
  rw [one_mul]
  exact sub_eq_zero.mp h.symm

theorem ratio_irrational {j : ℚ} (hj : D.E.j = algebraMap ℚ D.F j)
    (v w : Vnon D) (hv : v ∈ D.VBad) (hw : w ∈ D.VBad) (hne : d v ≠ d w) :
    Irrational (ratio P) := by
  rintro ⟨t,ht⟩
  have hp : (t : ℝ) ≠ 0 := ht.symm ▸ (ratio_pos P).ne'
  exact hne (mul_left_cancel₀ hp ((rational_match P hj t ht v hv).trans
    (rational_match P hj t ht w hw).symm))

/-- Just equality in the realified Picard group determines the action
on degrees of every additive, positive, principal-compatible map. -/
theorem degree_map_of_total (T : ArithDiv D.Fmod →+ ArithDiv D.Fmod)
    (hm : Monotone T) (hp : ∀ a, T (classicalPrincipal D.Fmod a) ∈ ratFun D.Fmod)
    (ht : Nonempty ((⟨pt, T (stripPilotLine P.X).α⟩ : GlobalRealified D.Fmod) ≅ generated P))
    (X : ArithDiv D.Fmod) : degArith _ (T X) = ratio P * degArith _ X := by
  let F := (degArith D.Fmod).toAddMonoidHom.comp T
  have m : Monotone F := by
    intro a b hab
    change degArith _ (T a) ≤ degArith _ (T b)
    rw [← sub_nonneg, ← map_sub]
    exact degArith_nonneg (sub_nonneg.mpr (hm hab))
  have e (Y : ArithDiv D.Fmod) := additive_reading_eq_degree F m
    (fun a => degArith_ratFun (hp a)) Y
  have h : F (stripPilotLine P.X).α = (generated P).degree :=
    (nonempty_iso_iff_degree_eq _ _).mp ht
  rw [e] at h
  change F X = _
  rw [e,ratio,← h]
  change _ = _ * ((stripPilotLine P.X).degree / _) / _ * _
  have hne := (stripPilotLine_degree_neg P).ne
  field_simp

/-- Even at a single place, any rational multiplier of the local
generator would force the global scale to be rational. -/
theorem no_rational_local_factor {j : ℚ} (hj : D.E.j = algebraMap ℚ D.F j)
    (v w : Vnon D) (hv : v ∈ D.VBad) (hw : w ∈ D.VBad) (hne : d v ≠ d w)
    (T : ArithDiv D.Fmod →+ ArithDiv D.Fmod)
    (hm : Monotone T) (hp : ∀ a, T (classicalPrincipal D.Fmod a) ∈ ratFun D.Fmod)
    (ht : Nonempty ((⟨pt, T (stripPilotLine P.X).α⟩ : GlobalRealified D.Fmod) ≅ generated P))
    (u : Vnon D) (hu : u ∈ D.VBad)
    (hl : component u (T (stripPilotDivisor P.X)) = T (primitive P u)) (c : ℚ) :
    ordinary u (T (stripPilotDivisor P.X)) ≠ (c : ℝ) * profile u 1 := by
  intro he
  have h := degree_of_ordinary P u hu _ _ he
  rw [hl,degree_map_of_total P T hm hp ht,primitive_degree P u hu,← mul_assoc,
    mul_left_inj' (r_pos P u hu).ne'] at h
  obtain ⟨n,hn⟩ := d_cast u
  apply ratio_irrational P hj v w hv hw hne
  refine ⟨c / n,?_⟩
  push_cast
  rw [← hn,← h,mul_div_cancel_right₀ _ (show d u ≠ 0 from (localDeg_pos D u).ne')]

/-- No local fractional ideal in the selected completion can supply
the projected component. The total-class condition alone has been
imposed, plus preservation of the decomposition at this one place. -/
theorem no_field_value {j : ℚ} (hj : D.E.j = algebraMap ℚ D.F j)
    (v w : Vnon D) (hv : v ∈ D.VBad) (hw : w ∈ D.VBad) (hne : d v ≠ d w)
    (T : ArithDiv D.Fmod →+ ArithDiv D.Fmod)
    (hm : Monotone T) (hp : ∀ a, T (classicalPrincipal D.Fmod a) ∈ ratFun D.Fmod)
    (ht : Nonempty ((⟨pt, T (stripPilotLine P.X).α⟩ : GlobalRealified D.Fmod) ≅ generated P))
    (u : Vnon D) (hu : u ∈ D.VBad)
    (hl : component u (T (stripPilotDivisor P.X)) = T (primitive P u))
    (z : completionAt D.Kt (D.V.sectFin u)) (hz : z ≠ 0) :
    ordinary u (T (stripPilotDivisor P.X)) ≠ ordp D.Kt (D.V.sectFin u) z := by
  intro he
  obtain ⟨a,ha⟩ := ordp_rat _ z hz
  obtain ⟨b,hb⟩ := ordp_rat (D.V.sectFin u) _ (D.qroot_ne_zero _)
  have hb' := ordTau_pos D u
  rw [stripOrdTau_eq_qroot u hu,hb] at hb'
  apply no_rational_local_factor P hj v w hv hw hne T hm hp ht u hu hl (a/b)
  rw [he,ha,profile_eq,Nat.cast_one,one_pow,one_mul,hb,Rat.cast_div,div_mul_cancel₀ _ hb'.ne']

open MarkedLegendre43

theorem ratio_irrational_43_59 (hj : D.E.j = algebraMap ℚ D.F invariant) (hℓ : D.ℓ = 7)
    (v w : Vnon D) (hv : v ∈ D.VBad) (hw : w ∈ D.VBad)
    (h56 : d v = 56) (hq : residueChar w = 59) : Irrational (ratio P) := by
  apply ratio_irrational P hj v w hv hw
  obtain ⟨n,hn⟩ := degree_59 hj hℓ w hq
  rw [h56,hn]
  exact_mod_cast (show 56 ≠ 42*n by omega)

/-- Use every primitive once and n extra copies of the one at v.
These are negative lines, corresponding to ideals in the unit ideal. -/
def extra (v : Vnon D) (n : ℕ) : GlobalRealified D.Fmod :=
  ⟨pt, (stripPilotLine P.X).α - n • primitive P v⟩

theorem extra_degree (v : Vnon D) (hv : v ∈ D.VBad) (n : ℕ) :
    (extra P v n).degree = (stripPilotLine P.X).degree - n * (d v * r v) := by
  change degArith _ ((stripPilotLine P.X).α - n • primitive P v) = _
  rw [map_sub,map_nsmul,nsmul_eq_mul,primitive_degree P v hv]
  rfl

/-- Compare only two global isomorphism classes, allowing any common
background degree b on the ideal side. No local projection data or
map on divisors is assumed. The functor need only preserve linear arrows. -/
theorem no_extra_classes (v w : Vnon D) (hv : v ∈ D.VBad) (hw : w ∈ D.VBad)
    (n : ℕ) (h1 : d v * r v ≤ n * (d w * r w)) (h2 : n * r w < r v)
    (G : GlobalRealified D.Fmod ⥤ GlobalRealified D.Fmod)
    (hl : ∀ {X Y : GlobalRealified D.Fmod} (f : X ⟶ Y), f.deg = 1 → (G.map f).deg = 1)
    (b s : ℝ) (hs : 0 < s)
    (ha : (G.obj (extra P v 1)).degree = b - s * r v)
    (hb : (G.obj (extra P w n)).degree = b - s * (n * r w)) : False := by
  obtain ⟨f,hf⟩ := (exists_degreeOne_hom_iff (extra P w n) (extra P v 1)).mpr (by
    unfold degreeNorm
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [extra_degree P w hw,extra_degree P v hv,Nat.cast_one,one_mul]
    exact sub_le_sub_left h1 _)
  have h := mul_degree_le (G.map f)
  rw [hl f hf,PNat.one_coe,Nat.cast_one,one_mul,ha,hb] at h
  exact (sub_lt_sub_left (mul_lt_mul_of_pos_left h2 hs) b).not_ge h

theorem no_extra_classes_43_59 (hj : D.E.j = algebraMap ℚ D.F invariant) (hℓ : D.ℓ = 7)
    (v w : Vnon D) (hv : v ∈ D.VBad) (hw : w ∈ D.VBad)
    (hp : residueChar v = 43) (hq : residueChar w = 59)
    (ha : d v ≤ 56) (hb : 210 ≤ d w)
    (G : GlobalRealified D.Fmod ⥤ GlobalRealified D.Fmod)
    (hl : ∀ {X Y : GlobalRealified D.Fmod} (f : X ⟶ Y), f.deg = 1 → (G.map f).deg = 1)
    (b s : ℝ) (hs : 0 < s)
    (hX : (G.obj (extra P v 1)).degree = b - s * r v)
    (hY : (G.obj (extra P w 5)).degree = b - s * (5 * r w)) : False := by
  have h43 : r v = 15 * Real.log 43 / 14 := by
    rw [rational_weight hj v hv,hp,pole_orders.1,hℓ]
    push_cast
    ring
  have h59 : r w = Real.log 59 / 14 := by
    rw [rational_weight hj w hw,hq,pole_orders.2,hℓ]
    push_cast
    ring
  obtain ⟨h1,h2⟩ := reversal _ _ ha hb
  exact no_extra_classes P v w hv hw 5 (by norm_num [h43,h59]; exact h1.le)
    (by norm_num [h43,h59]; exact h2) G hl b s hs hX (by simpa using hY)

end MochizukiABC.GaussianLocalization
