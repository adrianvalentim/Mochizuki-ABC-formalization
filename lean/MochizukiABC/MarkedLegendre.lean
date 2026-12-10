import MochizukiABC.RationalSquareShell
import MochizukiABC.NitajAdmissibility

/-! # The rational Legendre comparison for arbitrary permitted markings

IUT I, Definition 3.1(b) allows some multiplicative places to be left unmarked.
Only marked places enter the Tate degree. The shell reads the entire torsion field.
-/
namespace MochizukiABC

open Iut Iut.Tripod Iut.LocalTheory Iut.OrbicurveDataSection NumberField

/-- Primes whose residue characteristic and primitive pole multiplicity allow
them to occur in a marking for this rational triple. -/
def eligibleTriplePrimes (a b ℓ : ℕ) : Finset ℕ :=
  (triplePrimes a b ℓ).filter fun p => ¬ ℓ ∣ padicValNat p (a*b*(a+b))

/-- Uniform upper bound for the Tate degree of any initial datum with this
rational invariant, independently of its field and of the marked subset. -/
theorem logQ_le_eligible_triple (D : InitialThetaData.{0}) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    [(legendre ((a:ℚ)/(a+b))).IsElliptic]
    (hj : D.E.j = algebraMap ℚ D.F (legendre ((a:ℚ)/(a+b))).j) :
    D.qPilot.logQ ≤ 2 * ∑ p ∈ eligibleTriplePrimes a b D.ℓ,
      (padicValNat p (a*b*(a+b)):ℝ)*Real.log p := by
  classical
  let T := eligibleTriplePrimes a b D.ℓ
  let N := a*b*(a+b)
  let g (p : ℕ) := (padicValNat p N : ℝ)*Real.log p
  let placesAt (p : ℕ) := (Set.finite_coe_iff.mp (fiber_finite D.F p)).toFinset
  let W := T.biUnion placesAt
  have hmem (w : FinitePlace D.F) : w ∈ W ↔ residueChar w ∈ T := by
    simp only [W,placesAt,Finset.mem_biUnion,Set.Finite.mem_toFinset]
    change (∃ p ∈ T, residueChar w = p) ↔ residueChar w ∈ T
    simp
  have hpr (p) (hp : p ∈ T) := Nat.prime_of_mem_primeFactors
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hsub : D.qPilot.badFinset ⊆ W := by
    intro w hw
    have hbad : w ∈ badPlacesOver D.F D.E D.VBad := D.qPilot.mem_bad hw
    obtain ⟨v,hv,hwv⟩ := hbad
    have hbad' : w ∈ badPlacesOver D.F D.E D.VBad := ⟨v,hv,hwv⟩
    have h2 : residueChar w ≠ 2 := by
      rw [residueChar_eq_of_liesOver hwv]; obtain ⟨k,hk⟩ := D.global.bad_odd v hv; omega
    have hne : residueChar w ≠ D.ℓ := by
      rw [residueChar_eq_of_liesOver hwv]
      exact (Nat.coprime_primes D.prime.ℓ_prime (residueChar_prime v)).mp
        (D.prime.residueChar_coprime v hv) |>.symm
    have horder := qOrder_eq_triple D ha hb hab hj w hbad'
    have hpos := D.qOrder_pos w hbad'
    have hnd := (Nat.Prime.coprime_iff_not_dvd D.prime.ℓ_prime).mp (D.coprime_qOrder w hbad')
    rw [horder] at hpos hnd
    have hdiv : residueChar w ∣ N := by
      by_contra hn
      change ¬ residueChar w ∣ a*b*(a+b) at hn
      rw [padicValNat.eq_zero_of_not_dvd hn] at hpos
      simp at hpos
    apply (hmem w).mpr
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨residueChar_prime w,hdiv,by positivity⟩,h2,hne⟩,?_⟩
    exact fun h => hnd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _)
  have heq : D.qPilot.logQ = 2 * ∑ w ∈ D.qPilot.badFinset, placeWeight D.F w * g (residueChar w) := by
    rw [QPilotData.logQ,Finset.mul_sum,← Finset.sum_attach D.qPilot.badFinset]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [qOrder_eq_triple D ha hb hab hj]
    change ((inertDeg D.F w.val:ℝ)/Module.finrank ℚ D.F)*_ * _ = _
    simp only [g,N,placeWeight,localDeg,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => ?_).trans_eq
    (weighted_sum_over_primes W T hpr hmem g)
  exact mul_nonneg (by unfold placeWeight; positivity)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))

/-- Summing shell masses over any finite set gives a lower bound for the full shell. -/
theorem sum_primeShellMass_le_total (D : InitialThetaData.{0}) (S : Finset Nat.Primes) :
    ∑ p ∈ S, primeShellMass D p ≤ ∑ p ∈ shellPrimes D, primeShellMass D p := by
  calc
    _ ≤ ∑ p ∈ S ∪ shellPrimes D, primeShellMass D p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun p _ _ => Finset.sum_nonneg fun v _ => mul_nonneg (weight_pos _ _ _).le
          (mul_nonneg (logShellRadius_nonneg (residueChar_sectPlace D.placeSect v)) (Real.log_natCast_nonneg _)))
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun p _ h => primeShellMass_eq_zero_outside D h)).symm

/-- A ramified fiber contributes to the shell whether or not it was marked.
The estimate must hold for every place the valuation section could choose. -/
theorem shellMass_ge_unmarked_fibers (D : InitialThetaData.{0}) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) (r : ℕ → ℝ)
    (hlocal : ∀ p : Nat.Primes, (p:ℕ) ∈ T → ∀ w : FinitePlace D.Kt,
      residueChar w = p → r p ≤ LocalConstruct.logShellRadius w p) :
    ∑ p ∈ T, r p * Real.log p ≤ ∑ p ∈ shellPrimes D, primeShellMass D p := by
  classical
  let S := T.subtype Nat.Prime
  have heq : ∑ p ∈ S, r p * Real.log p = ∑ p ∈ T, r p * Real.log p :=
    Finset.sum_subtype_of_mem (fun p : ℕ => r p * Real.log p) hT
  rw [← heq]
  have hpoint (p : Nat.Primes) (hp : p ∈ S) : r p * Real.log p ≤ primeShellMass D p := by
    calc
      _ = ∑ v : Fiber D.Fmod (.finite p), weight D.Fmod (.finite p) v * (r p * Real.log p) := by
        rw [← Finset.sum_mul,weight_sum_one,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hlocal p (Finset.mem_subtype.mp hp) _
          (residueChar_sectPlace D.placeSect v)) (Real.log_natCast_nonneg _)) (weight_pos _ _ _).le
  refine (Finset.sum_le_sum hpoint).trans ?_
  exact sum_primeShellMass_le_total D S

/-- Paying the full Gaussian degree before the nonnegative (Ind2) enlargement
proves strict positivity of the designated hull and exact recovery of the
marked mean in the unit-induced Kummer model. -/
theorem recovery_of_positive_before_gap (D : InitialThetaData.{0})
    (h : 0 < D.rhsData.rhs - WallEquiv.gap D) :
    0 < D.rhsData.rhs ∧ SimultaneousInputVolume D := by
  refine ⟨by linarith only [h, WallEquiv.gap_nonneg D], (simultaneousInputVolume_iff_ss D).mpr ?_⟩
  apply (WallEquiv.ss_iff_le_rhs_sub_gap D).mpr
  exact (neg_nonpos.mpr (Wall.absLogQ_pos D).le).trans h.le

/-- Compare an upper bound for the marked Tate degree with a lower bound for
the total shell before the second indeterminacy. -/
theorem positive_before_gap_of_cost_shell (D : InitialThetaData.{0}) (V B : ℝ)
    (hq : D.qPilot.logQ ≤ 2*V)
    (hm : B ≤ ∑ p ∈ shellPrimes D, primeShellMass D p)
    (h : ((D.ℓ:ℝ)+1)*V ≤ 3*((D.ℓ:ℝ)+5)*(Real.log 3+B)+3*((D.ℓ:ℝ)+1)/2*Real.log 2) :
    0 < D.rhsData.rhs - WallEquiv.gap D := by
  rw [rhs_eq_full_gaussian]
  let m := ∑ p ∈ shellPrimes D, primeShellMass D p
  change 0 < (((D.ℓ:ℝ)+5)/4*Real.log Real.pi + ((D.ℓ:ℝ)+1)/8*Real.log 2) +
    ((D.ℓ:ℝ)+5)/4*m + WallEquiv.gap D - ((D.ℓ:ℝ)+1)*D.qPilot.logQ/24 - WallEquiv.gap D
  change B ≤ m at hm
  have hpi := Real.log_lt_log (by norm_num : (0:ℝ) < 3) Real.pi_gt_three
  linarith only [h, mul_le_mul_of_nonneg_left hq (show 0 ≤ (D.ℓ:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 3*((D.ℓ:ℝ)+5) by positivity),
    mul_lt_mul_of_pos_left hpi (show 0 < 3*((D.ℓ:ℝ)+5) by positivity)]

theorem gaussian_budget_of_three_shell (ℓ : ℕ) {V B : ℝ} (hnon : 0 ≤ V) (hV : V ≤ 3*B) :
    ((ℓ:ℝ)+1)*V ≤ 3*((ℓ:ℝ)+5)*(Real.log 3+B)+3*((ℓ:ℝ)+1)/2*Real.log 2 := by
  have hB : 0 ≤ B := by linarith
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ ((ℓ:ℝ)+1)*(3*B) := mul_le_mul_of_nonneg_left hV (by positivity)
    _ = 3*((ℓ:ℝ)+1)*B := by ring
    _ ≤ 3*((ℓ:ℝ)+5)*(Real.log 3+B) := by gcongr <;> linarith
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- Bundle the fields of Definition 3.1 with a fixed underlying elliptic curve.
Each of the marking, admissible prime, orbicurve and valuation section is a free input. -/
def thetaWithMarking (C : EllipticCurveData.{0}) {M : Set (FinitePlace (fieldOfModuli C.F C.E))}
    (G : IsInitialThetaGlobalData C.F C.E C.Fbar M) (A : AdmissiblePrimeData C.F C.E C.Fbar M)
    (O : OrbicurveData C.F C.E C.Fbar M A) (L : LocalThetaData C.F C.E C.Fbar M A O) :
    InitialThetaData.{0} where
  F := C.F
  Fbar := C.Fbar
  E := C.E
  VBad := M
  global := G
  prime := A
  orb := O
  localData := L

variable (P : CurveProviders) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
local notation "x" => triplePoint a b ha hb
local notation "C" => P.curve x
include ha hb hab

/-- Each eligible rational prime gives multiplicative reduction with Tate
order prime to ℓ at every place of the stabilizing field above it. -/
theorem eligible_prime_tate_order {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    {p : ℕ} (hp : p ∈ eligibleTriplePrimes a b ℓ) (u : FinitePlace (C).F)
    (hu : residueChar u = p) :
    ∃ hw : u ∈ (C).badAll, ¬ ℓ ∣ (P.tate x).qOrder u hw := by
  classical
  obtain ⟨hp',hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨hfac,h2,hne⟩ := Finset.mem_filter.mp hp'
  have hmem := (mem_oddTatePlaces_triplePoint P ha hb hab u).mpr
    (hu ▸ Finset.mem_erase.mpr ⟨h2,hfac⟩)
  have hbad := (mem_localData_bad_iff P x u).mp (Finset.mem_filter.mp hmem).1
  have horder := localData_hv_triplePoint P ha hb hab u (hu ▸ h2)
  change (if h : u ∈ (C).badAll then (P.tate x).qOrder u h else 0) = _ at horder
  rw [dif_pos hbad,hu] at horder
  have hstable : ¬ ℓ ∣ ramIdx (C).F u := by
    intro hd
    have hdiv := hd.trans (triplePoint_ramIdx_dvd P ha hb u)
    rw [show 184320 = 2^12*3^2*5 by decide] at hdiv
    rcases hℓ.dvd_mul.mp hdiv with h|h
    · rcases hℓ.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hℓ.dvd_of_dvd_pow h); omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) (hℓ.dvd_of_dvd_pow h); omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
  have hnd : ¬ ℓ ∣ (P.tate x).qOrder u hbad := by
    rw [horder,hℓ.dvd_mul,hℓ.dvd_mul]
    exact fun h => h.elim hstable (fun h' => h'.elim
      (fun hd => (by omega : ¬ ℓ ≤ 2) (Nat.le_of_dvd (by decide) hd)) hn)
  exact ⟨hbad,hnd⟩

/-- At every locally eligible prime the torsion field has ramification divisible
by ℓ, regardless of the marking or the chosen basis of the mod-ℓ representation. -/
theorem eligible_prime_dvd_ramIdx {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (R : EllipticCurveData.ModEllRepData C ℓ) {p : ℕ} (hp : p ∈ eligibleTriplePrimes a b ℓ)
    (w : FinitePlace R.torsionField) (hw : residueChar w = p) : ℓ ∣ ramIdx _ w := by
  classical
  let u := placeUnder (k := (C).F) w
  have hwu : FinitePlace.LiesOver w u := liesOver_placeUnder w
  have hu : residueChar u = p := (residueChar_eq_of_liesOver hwu).symm.trans hw
  obtain ⟨hbad,hnd⟩ := eligible_prime_tate_order P ha hb hab hℓ h7 hp u hu
  have ⟨h2,hne⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  have hrel := EllipticCurveData.prime_dvd_ramificationIdx C (P.arith x) (P.tate x) hℓ
    (by omega) R hbad (hu ▸ h2) (hu ▸ hne) hnd hwu
  rw [ramIdx_eq_mul hwu]
  exact dvd_mul_of_dvd_right hrel _

/-- One eligible prime supplies the order-ℓ element even when nondivisibility
fails elsewhere. A single root-free element then gives the large image. -/
theorem eligible_prime_sl2_of_rootFree {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    {p : ℕ} (hp : p ∈ eligibleTriplePrimes a b ℓ)
    (R : EllipticCurveData.ModEllRepData C ℓ)
    (hg : ∃ g, ∀ c : ZMod ℓ, ¬ ((R.rep g : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).charpoly.IsRoot c))
    (B : Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ)) : B.toGL ∈ R.rep.range := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hpf := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  obtain ⟨u,hu⟩ := exists_finitePlace_over (C).F (Nat.prime_of_mem_primeFactors hpf.1)
  obtain ⟨hw,hnd⟩ := eligible_prime_tate_order P ha hb hab hℓ h7 hp u hu
  obtain ⟨w,hwu⟩ := FinitePlace.exists_liesOver (K := ↥R.torsionField) u
  have hd : ℓ ∣ Nat.card R.rep.range := by
    rw [R.card_range]
    exact (EllipticCurveData.prime_dvd_ramificationIdx C (P.arith x) (P.tate x) hℓ
      (by omega) R hw (hu ▸ hpf.2.1) (hu ▸ hpf.2.2) hnd hwu).trans
      (EllipticCurveData.ramificationIdx'_dvd_card_gal C R hwu)
  obtain ⟨T,hT⟩ := exists_prime_orderOf_dvd_card' ℓ hd
  rw [← Subgroup.orderOf_coe] at hT
  obtain ⟨t,ht⟩ := T.property
  obtain ⟨g,hg⟩ := hg
  exact sl2Image_of_rootFree_order R.rep g t (ht ▸ hT) hg B

/-- Every nonempty marking supported on eligible places gives initial Θ-data
once the actual representation has large image and the curve has a core.
Nondivisibility is checked precisely at the marked places. -/
theorem exists_thetaWithMarking {ℓ : ℕ} (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ)
    (M : Set (FinitePlace (fieldOfModuli (C).F (C).E))) (hne : M.Nonempty)
    (hM : ∀ v ∈ M, residueChar v ∈ eligibleTriplePrimes a b ℓ)
    (hsl : ∀ B : Matrix.SpecialLinearGroup (Fin 2) (ZMod ℓ),
      B.toGL ∈ (P.modRep x ℓ hℓ).rep.range)
    (hcore : HasCoreUniversally (C).F (C).E) :
    ∃ (G : IsInitialThetaGlobalData (C).F (C).E (C).Fbar M)
      (A : AdmissiblePrimeData (C).F (C).E (C).Fbar M) (O : OrbicurveData (C).F (C).E (C).Fbar M A)
      (L : LocalThetaData (C).F (C).E (C).Fbar M A O), (thetaWithMarking C G A O L).ℓ = ℓ := by
  classical
  let R := P.modRep x ℓ hℓ
  have hp {v} (hv : v ∈ M) : residueChar v ≠ 2 ∧ residueChar v ≠ ℓ :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hM v hv)).1).2
  have hwit v (hv : v ∈ M) (w : FinitePlace (C).F) (hw : FinitePlace.LiesOver w v) :=
    eligible_prime_tate_order P ha hb hab hℓ h7 (hM v hv) w (residueChar_eq_of_liesOver hw)
  let G : IsInitialThetaGlobalData (C).F (C).E (C).Fbar M := {
    sqrt_neg_one := (P.arith x).sqrt_neg_one
    stable_reduction := (P.arith x).stable_reduction
    six_torsion_rational := (P.arith x).six_torsion_rational
    bad_nonempty := hne
    bad_odd v hv := (residueChar_prime v).odd_of_ne_two (hp hv).1
    bad_multiplicative v hv w hw := (hwit v hv w hw).choose }
  let A : AdmissiblePrimeData (C).F (C).E (C).Fbar M := {
    ℓ := ℓ
    ℓ_prime := hℓ
    five_le := by omega
    torsionBasis := R.torsionBasis
    rep := R.rep
    rep_spec := R.rep_spec
    sl_le_range := hsl
    ker_isOpen := R.ker_isOpen
    galois_deg_prime := (P.arith x).galois_deg_prime ℓ hℓ h7
    residueChar_coprime v hv := (Nat.coprime_primes hℓ (residueChar_prime v)).mpr (hp hv).2.symm
    q_order_coprime w hw t ht π hπ := by
      obtain ⟨v,hv,hwv⟩ := hw
      obtain ⟨hbad,hnd⟩ := hwit v hv w hwv
      let TI := P.tate x
      obtain rfl := TateCurvesTheta.TateParameter.tateJ_injective t (TI.tate w hbad)
        (twelve_ne_zero w) (ht.trans (TI.tateJ_eq w hbad).symm)
      change Nat.Coprime ℓ ((TI.tate w hbad).toOrdered hπ).orderNat
      rw [TateCurvesTheta.TateParameter.toOrdered_orderNat_eq _ hπ (TI.unif_isUniformizer w hbad)]
      exact (Nat.Prime.coprime_iff_not_dvd hℓ).mpr hnd }
  let family := tateFamilyOfTorsion (C).E A.torsionField ℓ (fun v hv => (hp hv).1)
    G.bad_multiplicative hℓ (by omega) A.TK le_rfl
    ((sq ℓ).symm.le.trans A.card_TK.symm.le)
  exact ⟨G,A,A.orbicurveData hcore,A.localThetaData family hcore,rfl⟩

/-- Upper Tate degree and lower shell mass for every permitted marking on this
Legendre curve. The shell retains contributions from the whole eligible set. -/
theorem markedLegendre_cost_and_shell
    {M : Set (FinitePlace (fieldOfModuli (C).F (C).E))}
    (G : IsInitialThetaGlobalData (C).F (C).E (C).Fbar M)
    (A : AdmissiblePrimeData (C).F (C).E (C).Fbar M)
    (O : OrbicurveData (C).F (C).E (C).Fbar M A) (L : LocalThetaData (C).F (C).E (C).Fbar M A O)
    (h7 : 7 ≤ A.ℓ) (j : ℕ → ℕ) :
    let D := thetaWithMarking C G A O L
    let T := eligibleTriplePrimes a b A.ℓ
    let v := fun p => padicValNat p (a*b*(a+b))
    (D).qPilot.logQ ≤ 2 * ∑ p ∈ T, (v p:ℝ)*Real.log p ∧
      ∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/squareShellIndex A.ℓ p (v p))*Real.log p ≤
        ∑ p ∈ shellPrimes D, primeShellMass D p := by
  let D := thetaWithMarking C G A O L
  letI := legendre_isElliptic_triple a b ha hb
  have hj : (D).E.j = algebraMap ℚ (D).F (legendre ((a:ℚ)/(a+b))).j := triplePoint_curve_j_cast P ha hb
  dsimp only
  refine ⟨logQ_le_eligible_triple D ha hb hab hj,?_⟩
  have hpr (p) (hp : p ∈ eligibleTriplePrimes a b A.ℓ) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  refine shellMass_ge_unmarked_fibers D (eligibleTriplePrimes a b A.ℓ) hpr
    (fun p => 1+(j p:ℝ)-(p:ℝ)^(j p)/squareShellIndex A.ℓ p (padicValNat p (a*b*(a+b)))) ?_
  intro p hp w hw
  let R : EllipticCurveData.ModEllRepData C A.ℓ :=
    ⟨A.torsionBasis,A.rep,A.rep_spec,A.ker_isOpen⟩
  have hd := eligible_prime_dvd_ramIdx P ha hb hab A.ℓ_prime h7 R hp w hw
  have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  apply squareShellIndex_term_le w hw A.ℓ_prime h7 hp'.1 hp'.2 hd _ (j p)
  intro hv
  let u := placeUnder (k := D.F) w
  have hwu : FinitePlace.LiesOver w u := liesOver_placeUnder w
  have hu : residueChar u = p := (residueChar_eq_of_liesOver hwu).symm.trans hw
  have ho : Odd (padicValNat (residueChar u) (a*b*(a+b))) := by rw [hu,Nat.odd_iff]; exact hv
  rw [ramIdx_eq_mul hwu]
  exact dvd_mul_of_dvd_left (rationalSquare_two_dvd_ramIdx P ha hb hab u ho) _

/-- Integer logarithm certificates on the eligible primes give the comparison
for every permitted marking, with a strict margin before the (Ind2) gap. -/
theorem markedLegendre_positive_before_gap
    {M : Set (FinitePlace (fieldOfModuli (C).F (C).E))}
    (G : IsInitialThetaGlobalData (C).F (C).E (C).Fbar M)
    (A : AdmissiblePrimeData (C).F (C).E (C).Fbar M)
    (O : OrbicurveData (C).F (C).E (C).Fbar M A) (L : LocalThetaData (C).F (C).E (C).Fbar M A O)
    (h7 : 7 ≤ A.ℓ) (j : ℕ → ℕ)
    (h : let T := eligibleTriplePrimes a b A.ℓ
         let v := fun p => padicValNat p (a*b*(a+b))
         ((A.ℓ:ℝ)+1)*(∑ p ∈ T, (v p:ℝ)*Real.log p) ≤
           3*((A.ℓ:ℝ)+5)*(Real.log 3 + ∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p) /
               squareShellIndex A.ℓ p (v p))*Real.log p) + 3*((A.ℓ:ℝ)+1)/2*Real.log 2) :
    let D := thetaWithMarking C G A O L
    0 < D.rhsData.rhs - WallEquiv.gap D := by
  let D := thetaWithMarking C G A O L
  let T := eligibleTriplePrimes a b A.ℓ
  let v (p) := padicValNat p (a*b*(a+b))
  let V := ∑ p ∈ T, (v p:ℝ)*Real.log p
  let B := ∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/squareShellIndex A.ℓ p (v p))*Real.log p
  obtain ⟨hq,hm⟩ := markedLegendre_cost_and_shell P ha hb hab G A O L h7 j
  exact positive_before_gap_of_cost_shell D V B hq hm h

/-- One lower bound at L covers every auxiliary prime at least L, still
allowing arbitrary markings and omitting the actual auxiliary prime from T. -/
theorem markedLegendre_positive_of_shell_floor
    {M : Set (FinitePlace (fieldOfModuli (C).F (C).E))}
    (G : IsInitialThetaGlobalData (C).F (C).E (C).Fbar M)
    (A : AdmissiblePrimeData (C).F (C).E (C).Fbar M)
    (O : OrbicurveData (C).F (C).E (C).Fbar M A) (L : LocalThetaData (C).F (C).E (C).Fbar M A O)
    (h7 : 7 ≤ A.ℓ) {k : ℕ} (hk : 0 < k)
    (hl : k ≤ A.ℓ) (j : ℕ → ℕ)
    (h : let T := eligibleTriplePrimes a b A.ℓ
         (∑ p ∈ T, (padicValNat p (a*b*(a+b)):ℝ)*Real.log p) ≤
           3 * ∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/k)*Real.log p) :
    let D := thetaWithMarking C G A O L
    0 < D.rhsData.rhs - WallEquiv.gap D := by
  let D := thetaWithMarking C G A O L
  let T := eligibleTriplePrimes a b A.ℓ
  let v (p) := padicValNat p (a*b*(a+b))
  let V := ∑ p ∈ T, (v p:ℝ)*Real.log p
  let B := ∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/squareShellIndex A.ℓ p (v p))*Real.log p
  have hle : ∑ p ∈ T, (1+(j p:ℝ)-(p:ℝ)^(j p)/k)*Real.log p ≤ B := by
    apply Finset.sum_le_sum
    intro p _
    have hd : k ≤ squareShellIndex A.ℓ p (v p) := by unfold squareShellIndex; split <;> omega
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_left (by positivity)
      (by exact_mod_cast hk) (by exact_mod_cast hd)) _) (Real.log_natCast_nonneg _)
  have hV : V ≤ 3*B := h.trans (mul_le_mul_of_nonneg_left hle (by norm_num))
  have hnon : 0 ≤ V := Finset.sum_nonneg fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  apply markedLegendre_positive_before_gap P ha hb hab G A O L h7 j
  change ((A.ℓ:ℝ)+1)*V ≤ 3*((A.ℓ:ℝ)+5)*(Real.log 3+B)+3*((A.ℓ:ℝ)+1)/2*Real.log 2
  exact gaussian_budget_of_three_shell A.ℓ hnon hV

end MochizukiABC
