import MochizukiABC.ArchPilotTransport
import MochizukiABC.OptimalInput
import MochizukiABC.PilotVolumeCompensation

namespace MochizukiABC

open Iut Iut.Wall Iut.LogLink Iut.ThetaLink Iut.Tripod

variable (D : InitialThetaData.{0}) {L : LogThetaLattice D} (K : FullKummer L)

private theorem logShellCompat_full_transport (a b : ℤ × ℤ) :
    LogShellCompat D (K.kum b * (K.kum a)⁻¹).1 :=
  logShellCompat_mul (K.toLatticeKummer.logShellCompat b)
    (logShellCompat_inv (K.toLatticeKummer.logShellCompat a))

/-- Transport through any two vertices preserves the marked q-region at
every place, including the archimedean component. -/
theorem fullKummer_transport_qRegion (a b : ℤ × ℤ) :
    K.transport a b (qRegion D) = qRegion D :=
  fullAct_qRegion_of_logShellCompat D _ (logShellCompat_full_transport D K a b)

/-- Each algorithm output lies in its designated theta-image hull after
the complete transport between the two vertices. -/
theorem fullKummer_transport_realisation (a b : ℤ × ℤ) {B : K.toLatticeKummer.model.alg.BPSA}
    (choice : K.toLatticeKummer.model.alg.Choice B a) (S : Ind3 D) :
    let out := K.transport a b (K.toLatticeKummer.model.alg.out choice S)
    IsAdelic D out ∧ InHullOfImage D out := by
  obtain ⟨hU, l, hl⟩ := K.toLatticeKummer.model.alg.realisation choice S
  refine ⟨K.isAdelic_transport a b hU, l, fun i => ?_⟩
  let W := K.kum b * (K.kum a)⁻¹
  have hfix := fullAct_hull_thetaImage_of_logShellCompat D W (logShellCompat_full_transport D K a b) l
  intro v
  change (fullAct D W _ i).region v ⊆ (hullOf D (thetaImage D l) i).region v
  rw [← hfix]
  cases v with
  | finite p => exact Set.image_mono (hl i (.finite p))
  | infinite => exact Set.image_mono (hl i .infinite)

private theorem full_logVol_eq_model (a b : ℤ × ℤ) {B : K.toLatticeKummer.model.alg.BPSA}
    (choice : K.toLatticeKummer.model.alg.Choice B a) (S : Ind3 D) :
    logVol D (K.transport a b (K.toLatticeKummer.model.alg.out choice S)) =
      logVol D (K.toLatticeKummer.model.transport a b (K.toLatticeKummer.model.alg.out choice S)) :=
  logVol_fullAct D _ _

/-- A single explicit input minimizes the discrepancy to the transported marked
q-pilot at every pair of vertices and every choice, for all-place Kummer data. -/
theorem fullKummer_optimalPilotInput_error (a b : ℤ × ℤ) {B : K.toLatticeKummer.model.alg.BPSA}
    (choice : K.toLatticeKummer.model.alg.Choice B a) :
    |logVol D (K.transport a b (qRegion D)) -
      logVol D (K.transport a b (K.toLatticeKummer.model.alg.out choice (optimalPilotInput D)))| =
        max 0 ((sFactor (nC D)-1)*D.qPilot.absLogQ-logVol D (hullOf D (vcI D))) := by
  rw [fullKummer_transport_qRegion, logVol_qRegion, full_logVol_eq_model]
  exact optimalPilotInput_error D K.toLatticeKummer a b choice

/-- If the fixed q-volume can be approximated arbitrarily closely by algorithm
outputs, even with the lattice, vertices and inputs varying at every tolerance,
one fixed input realizes it exactly in the designated hull at every transport. -/
theorem fullKummer_marked_recovery_of_approximation
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (L' : LogThetaLattice D) (K' : FullKummer L')
      (a b : ℤ × ℤ) (choice : K'.toLatticeKummer.model.alg.Choice (K'.toLatticeKummer.model.alg.qBPS b) a)
      (S : Ind3 D), logVol D (K'.transport a b (qRegion D)) -
        logVol D (K'.transport a b (K'.toLatticeKummer.model.alg.out choice S)) ≤ ε) :
    ∀ (a b : ℤ × ℤ) (choice : K.toLatticeKummer.model.alg.Choice (K.toLatticeKummer.model.alg.qBPS b) a),
      let out := K.transport a b (K.toLatticeKummer.model.alg.out choice (optimalPilotInput D))
      InHullOfImage D out ∧ logVol D out = logVol D (K.transport a b (qRegion D)) := by
  let cost := (sFactor (nC D)-1)*D.qPilot.absLogQ - logVol D (hullOf D (vcI D))
  have hc : cost ≤ 0 := by
    by_contra! hpos
    obtain ⟨L',K',a,b,choice,S,hs⟩ := approx (cost/2) (half_pos hpos)
    rw [fullKummer_transport_qRegion,logVol_qRegion,full_logVol_eq_model] at hs
    have h := pilot_sub_transport_logVol D K'.toLatticeKummer a b choice S
    change D.qPilot.lhs - _ ≤ _ at hs
    rw [h] at hs
    dsimp only [cost] at hs hpos
    linarith only [hs,hpos,logVol_le_vcI D S]
  intro a b choice out
  refine ⟨(fullKummer_transport_realisation D K a b choice (optimalPilotInput D)).2,?_⟩
  have he := fullKummer_optimalPilotInput_error D K a b choice
  rw [max_eq_left hc,abs_eq_zero,sub_eq_zero] at he
  exact he.symm

/-- For the deduction of ABC it suffices to approximate the marked degree
from below at one selected prime, using an actual full Kummer transport of
an algorithm output. The vertex pair, choice and input may depend on the point. -/
theorem abc_of_fullKummer_approximation
    (h : ∀ (C : CompactlyBounded) (d : ℕ) (t : ℝ), 0 < t → ∃ H : ℝ,
      ∀ x ∈ C.set ∩ ptLE d, H < tripodProviders.h x → SelectedLegendreComparison
        (fun X => let D := X.data
          ∃ (L : LogThetaLattice D) (K : FullKummer L) (a b : ℤ × ℤ)
            (choice : K.toLatticeKummer.model.alg.Choice (K.toLatticeKummer.model.alg.qBPS b) a)
            (S : Ind3 D), logVol D (K.transport a b (qRegion D)) -
              logVol D (K.transport a b (K.toLatticeKummer.model.alg.out choice S)) ≤
                t*tripodProviders.h x*((X.ℓ:ℝ)+9)) d x) : ABC := by
  apply abc_of_sublinear_selectedPilotDeficit
  intro C d t ht
  obtain ⟨H,hH⟩ := h C d t ht
  refine ⟨H,fun x hx hhigh => ?_⟩
  obtain ⟨ℓ,s,hs⟩ := hH x hx hhigh
  refine ⟨ℓ,s,fun h7 hsl hP2 hP5 hcore => ?_⟩
  let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
  obtain ⟨L,K,a,b,choice,S,he⟩ := hs h7 hsl hP2 hP5 hcore
  obtain ⟨hU,hI⟩ := fullKummer_transport_realisation D K a b choice S
  have hle := logVol_le_rhs D hU hI
  rw [fullKummer_transport_qRegion,logVol_qRegion] at he
  change pilotDeficit D ≤ t*tripodProviders.h x*((ℓ:ℝ)+9)
  rw [pilotDeficit_eq]
  exact (sub_le_sub_left hle _).trans he

/-- On unbounded rational points one fixed input has exactly the marked global
volume at every all-place transport, while positive weighted redistribution
among tensor components is unavoidable at each such output. -/
theorem unbounded_fullKummer_marked_recovery (H : ℝ) :
    ∃ x ∈ QuadraticLegendre.compact.set, deg x.1 = 1 ∧ H < tripodProviders.h x ∧
      (∃ ℓ, Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ) ∧
      ∀ (ℓ : ℕ) (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound 1) ℓ),
        ∃ A : AdmissibleLegendrePrime x s.prime,
          let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
          ∃ δ : ℝ, 0 < δ ∧ ∀ (L : LogThetaLattice D) (K : FullKummer L) (a b : ℤ × ℤ)
            (choice : K.toLatticeKummer.model.alg.Choice (K.toLatticeKummer.model.alg.qBPS b) a),
            let out := K.transport a b (K.toLatticeKummer.model.alg.out choice (optimalPilotInput D))
            let Q := K.transport a b (qRegion D)
            InHullOfImage D out ∧ logVol D out = logVol D Q ∧ δ ≤ componentVolumeGain D out Q := by
  obtain ⟨x,hx,hd,hH,hs,hall⟩ := unbounded_exact_comparison_without_canonical_containment H
  refine ⟨x,hx,hd,hH,hs,fun ℓ s => ?_⟩
  obtain ⟨A,_,hexcl,hsim,_⟩ := hall ℓ s
  let D := thetaDataOf tripodProviders x s.prime A.seven A.sl2 A.nondiv A.bad A.core
  have hcost := (simultaneousInputVolume_iff_ss D).mp hsim
  obtain ⟨l,hδ,_,hbound⟩ := excluded_pilot_uniform_compensation D hexcl
  refine ⟨A,_,hδ,?_⟩
  intro L K a b choice out Q
  have hQ : Q = qRegion D := fullKummer_transport_qRegion D K a b
  obtain ⟨hU,hI⟩ := fullKummer_transport_realisation D K a b choice (optimalPilotInput D)
  have hvol := fullKummer_optimalPilotInput_error D K a b choice
  rw [max_eq_left (sub_nonpos.mpr hcost),abs_eq_zero,sub_eq_zero] at hvol
  have he : logVol D out = logVol D Q := hvol.symm
  refine ⟨hI,he,?_⟩
  rw [hQ]
  exact hbound out hU hI (he.trans (congrArg (logVol D) hQ))

end MochizukiABC
