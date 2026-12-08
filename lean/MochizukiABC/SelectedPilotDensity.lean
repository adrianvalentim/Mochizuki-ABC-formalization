import MochizukiABC.PilotDensity
import MochizukiABC.TripleCompactSelection

namespace MochizukiABC

open Finset Iut Iut.Tripod

/-- The degree-one IV selection window is nonempty, and each of its primes
supplies a genuine rational Legendre datum satisfying the exact comparison. -/
def SelectedTriplePilotComparisons (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Prop :=
  let x := triplePoint a b ha hb
  (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
    ∀ ℓ (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
      ∃ A : AdmissibleLegendrePrime x s.prime,
        Corollary312Variant (concreteVariantData (thetaDataOf tripodProviders x s.prime
          A.seven A.sl2 A.nondiv A.bad A.core))

/-- Primitive ordered triples with a nonempty selection window and exact
comparison for every prime in that window. -/
noncomputable def selectedPilotPairs (X : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (primitiveTriplePairs X).filter fun z =>
    ∃ (ha : 0 < z.1) (hb : 0 < z.2), SelectedTriplePilotComparisons z.1 z.2 ha hb

theorem mem_selectedPilotPairs {X a b : ℕ} :
    (a,b) ∈ selectedPilotPairs X ↔
      ∃ (ha : 0 < a) (hb : 0 < b), a+b ≤ X ∧ a.Coprime b ∧
        SelectedTriplePilotComparisons a b ha hb := by
  classical
  simp only [selectedPilotPairs,mem_filter,mem_primitiveTriplePairs]
  aesop

/-- For each compact cutoff k the excluded pairs lie among the failures of
the admissible-prime comparison, the compact exceptions, and a fixed box. -/
theorem card_selectedPilotPairs_complement_le (k : ℕ) :
    ∃ C : ℕ, ∀ X, (primitiveTriplePairs X \ selectedPilotPairs X).card ≤
      (pilotExceptionalPairs X).card + 5*X*(X/2^k) + C^2 := by
  classical
  obtain ⟨C,hC⟩ := tripleCompact_selection k
  refine ⟨C,fun X => ?_⟩
  let B := Ioc 0 C ×ˢ Ioc 0 C
  have hsub : primitiveTriplePairs X \ selectedPilotPairs X ⊆
      (pilotExceptionalPairs X ∪ tripleCompactExceptions X k) ∪ B := by
    rintro ⟨a,b⟩ h
    obtain ⟨hp,hn⟩ := mem_sdiff.mp h
    obtain ⟨ha,hb,hX,hab⟩ := mem_primitiveTriplePairs.mp hp
    by_cases hsmall : a+b ≤ C
    · exact mem_union_right _ (mem_product.mpr
        ⟨mem_Ioc.mpr ⟨ha,by omega⟩,mem_Ioc.mpr ⟨hb,by omega⟩⟩)
    apply mem_union_left
    by_cases hcompact : TripleCompactConditions k a b
    · apply mem_union_left
      apply mem_pilotExceptionalPairs.mpr
      refine ⟨hp,ha,hb,fun hall => hn (mem_selectedPilotPairs.mpr ⟨ha,hb,hX,hab,?_⟩)⟩
      obtain ⟨hw,hadm⟩ := hC ha hb hab (by omega) hcompact
      refine ⟨hw,fun ℓ s => ?_⟩
      exact ⟨hadm ℓ s,hall ℓ s.prime (hadm ℓ s)⟩
    · exact mem_union_right _ (mem_tripleCompactExceptions.mpr ⟨ha,hb,hX,hcompact⟩)
  have hbox : B.card = C^2 := by simp [B,sq]
  exact (card_le_card hsub).trans ((card_union_le ..).trans (add_le_add
    ((card_union_le ..).trans (Nat.add_le_add_left (card_tripleCompactExceptions_le X k) _)) hbox.le))

/-- Relative density zero of the primitive triples with an empty window or
at least one selected prime lacking a genuine comparison. -/
theorem selectedPilotPairs_complement_density_zero (n : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      n*(primitiveTriplePairs X \ selectedPilotPairs X).card ≤ (primitiveTriplePairs X).card := by
  let k := 540*n
  obtain ⟨C,hC⟩ := card_selectedPilotPairs_complement_le k
  obtain ⟨H,hH⟩ := pilotExceptionalPairs_density_zero (3*n)
  refine ⟨max (max 2 H) (108*n*C^2),fun X hX => ?_⟩
  have hX' := (le_max_left _ _).trans hX
  have hX2 := (le_max_left 2 H).trans hX'
  have hpilot := hH X ((le_max_right 2 H).trans hX')
  have hsmall := (le_max_right _ (108*n*C^2)).trans hX
  have htri : X^2 ≤ 36*(primitiveTriplePairs X).card := by
    have hx : X ≤ 3*(X/2) := by omega
    nlinarith only [Nat.pow_le_pow_left hx 2,primitiveTriplePairs_lower X]
  have hpow : 540*n ≤ 2^k := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hdiv : 540*n*(X/2^k) ≤ X := (Nat.mul_le_mul_right _ hpow).trans
    (by simpa [Nat.mul_comm] using Nat.div_mul_le_self X (2^k))
  have hcoord : 15*n*X*(X/2^k) ≤ (primitiveTriplePairs X).card := by
    nlinarith only [Nat.mul_le_mul_right X hdiv,htri]
  have hbox : 3*n*C^2 ≤ (primitiveTriplePairs X).card := by
    nlinarith only [hsmall,htri,Nat.mul_le_mul_left X (show 1 ≤ X by omega)]
  nlinarith only [Nat.mul_le_mul_left (3*n) (hC X),hpilot,hcoord,hbox]

/-- As the sum bound tends to infinity, the proportion of primitive triples
with a nonempty IV window and exact comparison at every selected prime
tends to one. -/
theorem tendsto_selectedTriplePilotComparisons_ratio :
    Filter.Tendsto (fun X : ℕ => ((selectedPilotPairs X).card : ℝ) / (primitiveTriplePairs X).card)
      Filter.atTop (nhds 1) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨H,hH⟩ := selectedPilotPairs_complement_density_zero (n+1)
  refine ⟨max H 2,fun X hX => ?_⟩
  have hX2 := (le_max_right H 2).trans hX
  have hpos : 0 < (primitiveTriplePairs X).card := card_pos.mpr
    ⟨(1,1),mem_primitiveTriplePairs.mpr ⟨by decide,by decide,by omega,by decide⟩⟩
  have hpos' : (0:ℝ) < (primitiveTriplePairs X).card := by exact_mod_cast hpos
  have hsub : selectedPilotPairs X ⊆ primitiveTriplePairs X := filter_subset _ _
  have hc := card_le_card hsub
  have hem := hH X ((le_max_left H 2).trans hX)
  have hratio : ((primitiveTriplePairs X \ selectedPilotPairs X).card : ℝ) /
      (primitiveTriplePairs X).card ≤ 1 / (n+1 : ℝ) := by
    apply (div_le_div_iff₀ hpos' (by positivity)).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using hem :
      (primitiveTriplePairs X \ selectedPilotPairs X).card * (n+1) ≤ 1*(primitiveTriplePairs X).card)
  rw [card_sdiff_of_subset hsub,Nat.cast_sub hc,sub_div,div_self hpos'.ne'] at hratio
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    ((div_le_one hpos').mpr (by exact_mod_cast hc)))]
  exact hratio.trans_lt hn

end MochizukiABC
