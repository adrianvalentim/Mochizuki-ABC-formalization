import MochizukiABC.GaussianScale
import Iut.Frobenioid.Cor411Rlf

/-!
# Two families of local principal ideals for any equivalence

IUT III, Proposition 3.7(v), lower row, projected to label one. Compare
the pilot with the collection in which just one generator is squared.
Allow arbitrary representatives of the local ideals and arbitrary
isomorphisms of the global objects. See GAUSSIAN_LOCALIZATION.md for
the interpretation of compatibility with the strip maps.
-/

noncomputable section
namespace MochizukiABC.GaussianLocalization

open Iut Iut.Multiradial.PrimeStrip Iut.Frobenioid Iut.Frobenioid.GlobalRealified
  CategoryTheory NumberField
open scoped Classical

variable {D : InitialThetaData.{0}} (P : FRlfBlackStrip D)

/-- The principal local ideal as a subset of the field. -/
def localIdeal {L : Type*} [NormedField L] (z : L) : Set L :=
  {y | ∃ a : L, ‖a‖ ≤ 1 ∧ y = z * a}

theorem same_norm {L : Type*} [NormedField L] {x y : L}
    (h : localIdeal x = localIdeal y) : ‖x‖ = ‖y‖ := by
  have le (z w : L) (he : localIdeal z = localIdeal w) : ‖z‖ ≤ ‖w‖ := by
    have hz : z ∈ localIdeal z := ⟨1,by simp,by simp⟩
    rw [he] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ha
  exact le_antisymm (le x y h) (le y x h.symm)

abbrev Representatives (D : InitialThetaData.{0}) :=
  (v : Vnon D) → completionAt D.Kt (D.V.sectFin v)

/-- First entries of elements of the Gaussian monoids with the given powers. -/
def powers (m : Vnon D → ℕ) : Representatives D :=
  fun v => D.qroot (D.V.sectFin v) ^ m v

def Represents (z : Representatives D) (m : Vnon D → ℕ) : Prop :=
  ∀ v ∈ D.VBad, localIdeal (z v) = localIdeal (powers m v)

theorem powers_represent (m : Vnon D → ℕ) : Represents (powers m) m :=
  fun _ _ => rfl

/-- Modify the trivial line at the marked places by the ideals z_v O_w.
In the global real divisor group, the coefficient is the negative
valuation expressed in uniformizer units on the field of moduli. -/
def idealLine (z : Representatives D) : GlobalRealified D.Fmod :=
  ⟨pt, -∑ v ∈ marked D, single (.inl v)
    (ramIdx D.Fmod v * ordp D.Kt (D.V.sectFin v) (z v))⟩

/-- Pull the same exponents back by the local strip isomorphisms. -/
def stripLine (m : Vnon D → ℕ) : GlobalRealified D.Fmod :=
  ⟨pt, -∑ v ∈ marked D, m v • primitive P v⟩

theorem degree_idealLine {z : Representatives D} {m : Vnon D → ℕ}
    (h : Represents z m) : (idealLine z).degree = -∑ v ∈ marked D, m v * r v := by
  change degArith _ (-∑ v ∈ marked D, single (.inl v)
    (ramIdx D.Fmod v * ordp D.Kt (D.V.sectFin v) (z v))) = _
  rw [map_neg,map_sum,neg_inj]
  apply Finset.sum_congr rfl
  intro v hv
  have hz : ordp D.Kt (D.V.sectFin v) (z v) =
      ordp D.Kt (D.V.sectFin v) (powers m v) := by
    unfold ordp
    rw [same_norm (h v ((mem_marked v).mp hv))]
  rw [degArith_single_inl,hz,powers,ordp_pow',Arakelov.primeNorm,
    absNorm_eq_pow_residueChar,Nat.cast_pow,Real.log_pow,r,Iut.localDeg,Nat.cast_mul]
  ring

theorem degree_stripLine (m : Vnon D → ℕ) :
    (stripLine P m).degree = -∑ v ∈ marked D, m v * (d v * r v) := by
  change degArith _ (-∑ v ∈ marked D, m v • primitive P v) = _
  rw [map_neg,map_sum,neg_inj]
  apply Finset.sum_congr rfl
  intro v hv
  rw [map_nsmul,nsmul_eq_mul,primitive_degree P v ((mem_marked v).mp hv)]

theorem stripLine_one : stripLine P (fun _ => 1) = stripPilotLine P.X := by
  simp [stripLine,marked,primitive,stripPilotLine,stripPilotDivisor]

def squareAt (u : Vnon D) (v : Vnon D) : ℕ := 1 + if v = u then 1 else 0

theorem sum_squareAt (u : Vnon D) (hu : u ∈ D.VBad) (f : Vnon D → ℝ) :
    ∑ v ∈ marked D, (squareAt u v : ℝ) * f v = (∑ v ∈ marked D, f v) + f u := by
  simp [squareAt,add_mul,Finset.sum_add_distrib,ite_mul,mem_marked,hu]

variable (G : GlobalRealified D.Fmod ⥤ GlobalRealified D.Fmod) [G.IsEquivalence]

/-- Only one global isomorphism class is prescribed. -/
theorem degree_of_pilot_iso {z : Representatives D} (h : Represents z (fun _ => 1))
    (e : G.obj (stripPilotLine P.X) ≅ idealLine z) :
    degOf G = ratio P := by
  have he := degree_eq_of_iso e
  rw [degree_map_eq,degree_idealLine h] at he
  rw [ratio,eq_div_iff (stripPilotLine_degree_neg P).ne,generated_degree]
  simpa using he

/-- If the class of the pilot is respected, the same equivalence cannot
also respect the class obtained by squaring just one local generator. -/
theorem no_squareAt_iso {j : ℚ} (hj : D.E.j = algebraMap ℚ D.F j)
    (v w : Vnon D) (hv : v ∈ D.VBad) (hw : w ∈ D.VBad) (hne : d v ≠ d w)
    (u : Vnon D) (hu : u ∈ D.VBad) {z y : Representatives D}
    (hz : Represents z (fun _ => 1)) (hy : Represents y (squareAt u))
    (e : G.obj (stripPilotLine P.X) ≅ idealLine z) :
    IsEmpty (G.obj (stripLine P (squareAt u)) ≅ idealLine y) := by
  constructor
  intro e'
  have he := degree_eq_of_iso e'
  rw [degree_map_eq,degree_stripLine,degree_idealLine hy,
    sum_squareAt u hu,sum_squareAt u hu] at he
  have he0 := degree_eq_of_iso e
  rw [degree_map_eq,source_degree,degree_idealLine hz] at he0
  simp only [Nat.cast_one,one_mul] at he0
  have ht : degOf G * d u = 1 := by
    apply mul_right_cancel₀ (r_pos P u hu).ne'
    linarith
  obtain ⟨n,hn⟩ := d_cast u
  apply ratio_irrational P hj v w hv hw hne
  refine ⟨1 / n,?_⟩
  push_cast
  rw [← hn,← degree_of_pilot_iso P G hz e,div_eq_iff (show d u ≠ 0 from
    (localDeg_pos D u).ne'),ht]

open MarkedLegendre43

theorem no_equivalence_43_59 (hj : D.E.j = algebraMap ℚ D.F invariant) (hℓ : D.ℓ = 7)
    (v w : Vnon D) (hv : v ∈ D.VBad) (hw : w ∈ D.VBad)
    (h56 : d v = 56) (hq : residueChar w = 59) (u : Vnon D) (hu : u ∈ D.VBad) :
    ¬ (Nonempty (G.obj (stripLine P (fun _ => 1)) ≅ idealLine (powers (D := D) (fun _ => 1))) ∧
      Nonempty (G.obj (stripLine P (squareAt u)) ≅ idealLine (powers (squareAt u)))) := by
  rw [stripLine_one]
  rintro ⟨⟨e⟩,⟨e'⟩⟩
  have hne : d v ≠ d w := by
    obtain ⟨n,hn⟩ := degree_59 hj hℓ w hq
    rw [h56,hn]
    exact_mod_cast (show 56 ≠ 42*n by omega)
  exact (no_squareAt_iso P G hj v w hv hw hne u hu (powers_represent _)
    (powers_represent _) e).false e'

end MochizukiABC.GaussianLocalization
