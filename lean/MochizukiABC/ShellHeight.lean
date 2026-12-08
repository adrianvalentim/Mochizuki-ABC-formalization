import MochizukiABC.TateShellComparison
import MochizukiABC.HeightComparison

namespace MochizukiABC

open Iut Iut.Tripod

/-- For every tolerance, the finite-place log-shell mass recovers at least
one sixth of the Legendre height, up to that relative tolerance, on some
selected prime at each sufficiently high point. -/
def SublinearHeightShellComparison : Prop :=
  ∀ (K : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
    ∀ x ∈ K.set ∩ ptLE d, H < tripodProviders.h x →
      SelectedLegendreComparison (fun X => tripodProviders.h x ≤
        6 * (∑ p ∈ shellPrimes X.data, primeShellMass X.data p) + t * tripodProviders.h x) d x

/-- Removing the finite places over 2 and the selected prime changes the
height by a sublinear quantity, uniformly on a compact set of bounded degree. -/
theorem sublinearHeightShellComparison_iff_tateShell :
    SublinearHeightShellComparison ↔ SublinearTateShellComparison := by
  let P := tripodProviders
  constructor
  · intro bound K d t ht
    obtain ⟨H, hH⟩ := bound K d t ht
    refine ⟨H, fun x hx hh => ?_⟩
    obtain ⟨ℓ,s,hs⟩ := hH x hx hh
    refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
    have hqh := thetaData_logQ_le_height P x s.prime h7 hsl hP2 hP5 hcore
    exact hqh.trans (hs h7 hsl hP2 hP5 hcore)
  · intro bound K d t ht
    obtain ⟨H, hH⟩ := bound K d (t/2) (half_pos ht)
    obtain ⟨H', hH'⟩ := selectedHeightOther_sublinear K d (t/2) (half_pos ht)
    refine ⟨max H H', fun x hx hh => ?_⟩
    obtain ⟨ℓ,s,hs⟩ := hH x hx ((le_max_left _ _).trans_lt hh)
    refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
    let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
    have heq := (P.curve x).logQ_eq (P.arith x) (P.tate x) s.prime h7
      (P.modRep x ℓ s.prime) hsl hP2 hP5 hcore
    change D.qPilot.logQ = (P.localData x).heightOther 2 ℓ at heq
    have hb := hH' x hx ((le_max_right _ _).trans_lt hh) ℓ s
    have hm := hs h7 hsl hP2 hP5 hcore
    change D.qPilot.logQ ≤ 6 * (∑ p ∈ shellPrimes D, primeShellMass D p) + (t/2)*P.h x at hm
    change P.h x ≤ 6 * (∑ p ∈ shellPrimes D, primeShellMass D p) + t*P.h x
    change P.h x ≤ (P.localData x).heightOther 2 ℓ + (t/2)*P.h x at hb
    linarith only [heq,hb,hm]

/-- The finite-shell lower bound is equivalent to the compact bounded-degree
height inequality, with no pilot volumes or orbit gain in the lower bound. -/
theorem sublinearHeightShellComparison_iff_statementII :
    SublinearHeightShellComparison ↔ tripodTheory.StatementII :=
  sublinearHeightShellComparison_iff_tateShell.trans
    (sublinearTateShellComparison_iff_sublinearPilotDeficit.trans sublinearPilotDeficit_iff_statementII)

end MochizukiABC
