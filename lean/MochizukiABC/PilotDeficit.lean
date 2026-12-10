import MochizukiABC.FactorOrbit
import MochizukiABC.Indeterminacy
import MochizukiABC.StepXI
import MochizukiABC.TripodReduction

namespace MochizukiABC

open Iut Iut.Wall Iut.WallEquiv Iut.LocalTheory

/-- An upper bound on the total gain from (Ind2) depending only on the bad
prime support and the ramification indices of the selected completions. -/
noncomputable def orbitGainBound (D : InitialThetaData.{0}) : ℝ :=
  ∑ p ∈ D.badChars.subtype Nat.Prime, ∑ v : Fiber D.Fmod (.finite p),
    weight D.Fmod (.finite p) v *
      ((1 + (logLatticeA p (ramIdx D.Kt (sectPlace D.placeSect v)) +
        logLatticeB p (ramIdx D.Kt (sectPlace D.placeSect v)))) * Real.log p)

/-- The same bound applies to each individual capsule, including the last one. -/
theorem capsuleOrbitGain_le (D : InitialThetaData.{0}) (i : Fin (nC D)) :
    ∑ᶠ t, gapHullAt D i t ≤ orbitGainBound D := by
  classical
  have hlocal (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
      let w := sectPlace D.placeSect v
      placeOrbitGain p w (D.qroot w ^ (i.val + 1) ^ 2) ≤
        (1 + (logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w))) * Real.log p := by
    let c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p) := fun _ => v
    have h := ind2Term_le D i p c
    rw [ind2Term_eq_placeOrbitGain] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast p.2.one_le))
    let w := sectPlace D.placeSect v
    let x := thetaOrder D i w
    let a := logLatticeA p (ramIdx D.Kt w) + logLatticeB p (ramIdx D.Kt w)
    change x - ⌊x - a⌋ ≤ 1 + a
    linarith only [Int.sub_one_lt_floor (x - a)]
  rw [capsuleOrbitGain_eq_places]
  exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (hlocal p v) (weight_pos D.Fmod _ v).le

/-- The Tate order cancels in the upper estimate because rounding a real
exponent down loses less than one power of p. -/
theorem processionOrbitGain_le (D : InitialThetaData.{0}) :
    processionOrbitGain D ≤ orbitGainBound D := by
  rw [← gap_eq_processionOrbitGain, gap_eq]
  apply (div_le_iff₀ (show (0 : ℝ) < nC D by exact_mod_cast nC_pos D)).mpr
  calc _ ≤ ∑ _i : Fin (nC D), orbitGainBound D := Finset.sum_le_sum fun i _ => capsuleOrbitGain_le D i
       _ = orbitGainBound D * nC D := by simp [mul_comm]

/-- The q-pilot deficit on the designated-label reading, expressed in single-place
terms. The two prime sums are finite. -/
noncomputable def pilotDeficit (D : InitialThetaData.{0}) : ℝ :=
  (((D.ℓ : ℝ) + 1 - 12 / D.ℓ) * D.qPilot.logQ) / 24 -
    (((D.ℓ : ℝ) + 5) / 4 * (Real.log Real.pi + ∑ p ∈ shellPrimes D, primeShellMass D p) +
      ((D.ℓ : ℝ) + 1) / 8 * Real.log 2) - processionOrbitGain D

theorem pilotDeficit_eq (D : InitialThetaData.{0}) :
    pilotDeficit D = D.qPilot.lhs - D.rhsData.rhs := by
  unfold pilotDeficit
  rw [← gaussianCost_eq, ← hullVolume_eq_primeShellMass, ← gap_eq_processionOrbitGain, gap_eq_rhs_add]
  change _ = -D.qPilot.absLogQ - D.rhsData.rhs
  change (sFactor (nC D) - 1) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D)) -
    (D.rhsData.rhs + sFactor (nC D) * D.qPilot.absLogQ - logVol D (hullOf D (vcI D))) = _
  ring

/-- A uniform bound for the explicit deficit on the Legendre data used by IUT IV
suffices for ABC. The constant may depend on the compact set and degree bound. -/
theorem abc_of_eventual_pilotDeficit
    (h : ∀ (K : Tripod.CompactlyBounded) (d : ℕ), ∃ H κ : ℝ, 0 ≤ κ ∧
      ∀ x ∈ K.set ∩ Tripod.ptLE d, H < Tripod.tripodProviders.h x →
        LegendreComparisonAt (fun X => pilotDeficit X.data ≤ κ * ((X.ℓ : ℝ) + 9)) x) :
    ABC := by
  apply abc_of_eventual_legendreComparisonWithError
  intro K d
  obtain ⟨H, κ, hκ, hbound⟩ := h K d
  refine ⟨H, κ, hκ, ?_⟩
  intro x hx hhigh ℓ hp h7 hsl hP2 hP5 hcore hP3
  have hb := hbound x hx hhigh ℓ hp h7 hsl hP2 hP5 hcore hP3
  dsimp only at hb
  rw [pilotDeficit_eq] at hb
  exact sub_le_iff_le_add'.mp hb

/-- For any tolerance, sufficiently high points in a compact set and degree range
have a prime in the IV selection window whose normalized deficit is at most that
tolerance times the height. -/
def SublinearPilotDeficit : Prop :=
  ∀ (K : Tripod.CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ Tripod.ptLE d, H < Tripod.tripodProviders.h x →
      SelectedLegendreComparison (fun X => pilotDeficit X.data ≤
        t * Tripod.tripodProviders.h x * ((X.ℓ : ℝ) + 9)) d x

/-- The one-prime deficit estimate yields the compact bounded-degree height
inequality on the tripod. -/
theorem statementII_of_sublinear_selectedPilotDeficit (h : SublinearPilotDeficit) :
    Tripod.tripodTheory.StatementII := by
  apply statementII_of_sublinear_selectedPilotError
  intro K d t ht
  obtain ⟨H, hH⟩ := h K d t ht
  refine ⟨H, fun x hx hhigh => ?_⟩
  obtain ⟨ℓ, s, hs⟩ := hH x hx hhigh
  refine ⟨ℓ, s, fun h7 hsl hP2 hP5 hcore => ?_⟩
  have hb := hs h7 hsl hP2 hP5 hcore
  dsimp only at hb
  rw [pilotDeficit_eq] at hb
  exact sub_le_iff_le_add'.mp hb

/-- A sublinear upper bound for the normalized deficit on one selected prime
at each sufficiently high point implies classical ABC. -/
theorem abc_of_sublinear_selectedPilotDeficit (h : SublinearPilotDeficit) : ABC :=
  abc_iff_classical.mpr (Tripod.classicalABC_of_statementI (Tripod.statementI_of_statementII
    (statementII_of_sublinear_selectedPilotDeficit h)))

end MochizukiABC
