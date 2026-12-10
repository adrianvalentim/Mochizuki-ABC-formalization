import MochizukiABC.CapsuleDegreeReading
import MochizukiABC.BadShellEvaluation

/-! The final designated procession average records every marked prime on
prescribed rational-moduli tripod data, including at wild primes. Its
denominator detects the marking. Rounding recovers multiplicities when
the absolute ramification index is at most p−2. These readings give a
sufficient test for the signed comparison and an exact residual integer. -/

namespace MochizukiABC
open Iut Iut.Tripod Iut.Wall Iut.WallEquiv Iut.LocalTheory Iut.LocalConstruct NumberField
open scoped Classical
noncomputable section

/-- A real number is a rational with denominator prime to ℓ. -/
def isPrimeIntegral (ℓ : ℕ) (x : ℝ) : Prop :=
  ∃ t : ℕ, ¬ ℓ ∣ t ∧ ∃ z : ℤ, (t:ℝ)*x = z

private theorem isPrimeIntegral_shell {ℓ A e : ℕ} (hp : ℓ.Prime) (hA : ¬ ℓ ∣ A) (he : e ≠ 0)
    (I : ℤ) :
    isPrimeIntegral ℓ ((A:ℝ) - (A:ℝ)/e - I) ↔ ¬ ℓ ∣ e := by
  have he' : (e:ℝ) ≠ 0 := by exact_mod_cast he
  constructor
  · rintro ⟨t,ht,z,hz⟩ hd
    have hprod : (e:ℝ)*((t:ℝ)*A-t*I-z) = t*A := by
      field_simp [he'] at hz
      linarith only [hz]
    have hint : (e:ℤ)*((t:ℤ)*A-t*I-z) = t*A := by exact_mod_cast hprod
    have hdiv : (e:ℤ) ∣ (t*A:ℕ) := ⟨_,by push_cast; rw [hint]⟩
    exact (hp.dvd_mul.mp (hd.trans (Int.natCast_dvd_natCast.mp hdiv))).elim ht hA
  · intro hn
    refine ⟨e,hn,(e:ℤ)*A-A-e*I,?_⟩
    push_cast
    field_simp

/-- Decode the moderate prime coefficient z of the final average. The factor
8n clears every non-shell term in the denominator test. -/
def orderFromProcession (ℓ : ℕ) (z : ℝ) : ℕ :=
  if isPrimeIntegral ℓ (8*((ℓ-1)/2:ℕ)*z) then 0 else
    let T := ((ℓ:ℝ)+5)/4
    ⌈(T-z-T/ℓ) / (((ℓ:ℝ)+1)/24)⌉₊

private theorem orderFromProcession_spec {ℓ e h : ℕ} (hp : ℓ.Prime) (hℓ : 31 ≤ ℓ)
    (he : 0 < e) (mark : h ≠ 0 → ℓ ∣ e) (z : ℝ)
    (hint : ∃ I : ℤ, 8*((ℓ-1)/2:ℕ)*z =
      (((ℓ-1)*(ℓ+5):ℕ):ℝ)-(((ℓ-1)*(ℓ+5):ℕ):ℝ)/e-I)
    (bounds : let T := ((ℓ:ℝ)+5)/4
      let g := ((ℓ:ℝ)+1)/24
      T*(1-(e:ℝ)⁻¹)-g*h ≤ z ∧ z < T*(1-(e:ℝ)⁻¹)-g*h+1) :
    orderFromProcession ℓ z = h := by
  obtain ⟨I,hI⟩ := hint
  have ha : ¬ ℓ ∣ (ℓ-1)*(ℓ+5) := by
    refine hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ?_
    intro hd
    have bad : ℓ ∣ 5 := (Nat.dvd_add_right (dvd_refl ℓ)).mp hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) bad
  rw [orderFromProcession,hI,isPrimeIntegral_shell hp ha he.ne']
  by_cases hd : ℓ ∣ e
  · rw [if_neg (not_not_intro hd)]
    let T := ((ℓ:ℝ)+5)/4
    let g := ((ℓ:ℝ)+1)/24
    have hg : 0 < g := by dsimp [g]; positivity
    have hl : (31:ℝ) ≤ ℓ := by exact_mod_cast hℓ
    have hl0 : 0 < (ℓ:ℝ) := by linarith
    have he0 : 0 < (e:ℝ) := by exact_mod_cast he
    have hle : (ℓ:ℝ) ≤ e := by exact_mod_cast Nat.le_of_dvd he hd
    have ht : 0 < T := by dsimp [T]; positivity
    have hbase : T/e ≤ T/ℓ := div_le_div_of_nonneg_left ht.le hl0 hle
    have hwidth : 1+T/ℓ ≤ g := by
      change 1+(((ℓ:ℝ)+5)/4)/ℓ ≤ ((ℓ:ℝ)+1)/24
      field_simp
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl)]
    change T*(1-(e:ℝ)⁻¹)-g*h ≤ z ∧ z < T*(1-(e:ℝ)⁻¹)-g*h+1 at bounds
    have hx : T*(1-(e:ℝ)⁻¹) = T-T/e := by ring
    rw [hx] at bounds
    have hfloor : ⌈(T-z-T/ℓ)/g⌉ = (h:ℤ) := by
      apply Int.ceil_eq_iff.mpr
      push_cast
      constructor
      · apply (lt_div_iff₀ hg).mpr
        linarith only [bounds.2,hwidth,(div_pos ht he0).le]
      · apply (div_le_iff₀ hg).mpr
        linarith only [bounds.1,hbase]
    rw [← Int.ceil_toNat]
    exact congrArg Int.toNat hfloor
  · simp [hd,show h = 0 from by_contra fun hn => hd (mark hn)]


variable (D : InitialThetaData.{0})

private theorem rationalFiber_mean (hd : Module.finrank ℚ D.Fmod = 1) (p : Nat.Primes)
    (v : Fiber D.Fmod (.finite p)) (f : Fiber D.Fmod (.finite p) → ℝ) :
    ∑ u, weight D.Fmod (.finite p) u * f u = f v := by
  have hu (u : Fiber D.Fmod (.finite p)) : u = v := by
    have he := residueChar_injective_of_finrank_mod_one D hd
      (Subtype.ext ((residueChar_fiberPlace D.Fmod u).trans (residueChar_fiberPlace D.Fmod v).symm))
    exact Subtype.ext ((fiberPlace_spec D.Fmod u).trans ((congrArg Place.finite he).trans (fiberPlace_spec D.Fmod v).symm))
  calc
    _ = ∑ u, weight D.Fmod (.finite p) u * f v :=
      Finset.sum_congr rfl fun u _ => congrArg (weight D.Fmod (.finite p) u * ·) (congrArg f (hu u))
    _ = _ := by rw [← Finset.sum_mul,weight_sum_one,one_mul]

/-- Integral loss at the square label for a marked rational pole order h. -/
def processionFloorLoss (h : ℕ) (i : Fin (nC D)) : ℤ :=
  ⌊((i.val:ℝ)+1)^2*(h/(2*(D.ℓ:ℝ)))⌋

private theorem mean_floor_interval (h : ℕ) :
    let m := (∑ i, (processionFloorLoss D h i:ℝ))/(nC D:ℝ)
    let y := ((D.ℓ:ℝ)+1)/24*h
    m ≤ y ∧ y < m+1 := by
  let x (i : Fin (nC D)) := ((i.val:ℝ)+1)^2*(h/(2*(D.ℓ:ℝ)))
  have hn0 : (0:ℝ) < nC D := by exact_mod_cast nC_pos D
  have hn : 2*(nC D:ℝ)+1 = D.ℓ := by exact_mod_cast Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  have hx : (∑ i, x i)/(nC D:ℝ) = ((D.ℓ:ℝ)+1)/24*h := by
    unfold x
    rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j:ℝ)+1)^2)]
    have hs : sFactor (nC D) = D.ℓ*((D.ℓ:ℝ)+1)/12 := by rw [sFactor_eq (nC_pos D),← hn]; ring
    rw [sFactor,div_eq_iff hn0.ne'] at hs
    rw [hs]
    field_simp [D.ℓ_pos.ne',hn0.ne']
    ring
  dsimp only
  rw [← hx]
  constructor
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Int.floor_le (x i)) hn0.le
  · apply (div_lt_iff₀ hn0).mpr
    have hlt : (∑ i, x i) < ∑ i, ((processionFloorLoss D h i:ℝ)+1) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0,nC_pos D⟩,Finset.mem_univ _⟩ fun i _ => Int.lt_floor_add_one (x i)
    rw [Finset.sum_add_distrib] at hlt
    simpa [add_mul,hn0.ne'] using hlt

private theorem processionCoefficient_at_place {p : Nat.Primes} (v : Fiber D.Fmod (.finite p))
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) :
    let ρ := logShellRadius (sectPlace D.placeSect v) p
    ((primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume D.ℓ) p:ℚ):ℝ) =
      (((D.ℓ:ℝ)+5)/4)*ρ - (∑ i, diagonalThetaLoss D i p v)/(nC D:ℝ) := by
  intro ρ
  have hd := (finrank_mod_one_iff_rational_j D).mpr hj
  have hp0 : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  have hM : primeShellMass D p = ρ*Real.log p := by
    rw [primeShellMass,rationalFiber_mean D hd p v]
  have hloc (i : Fin (nC D)) : designatedPacket D i (.finite p) =
      ((((i.val:ℝ)+2)*ρ) - diagonalThetaLoss D i p v)*Real.log p := by
    have hi := designatedPacket_eq_meanLoss D i p
    rw [hullPacket_eq_card_mul_primeShellMass,hM,rationalFiber_mean D hd p v,div_eq_iff hp0] at hi
    linarith only [hi]
  have hz := processionDegree_primeCoefficient D p
  simp_rw [hloc] at hz
  rw [← Finset.sum_mul,Finset.sum_sub_distrib] at hz
  apply mul_right_cancel₀ hp0
  rw [hz,← average_capsule_card_mul D ρ]
  ring

private theorem processionCoefficient_clear {p : Nat.Primes} (v : Fiber D.Fmod (.finite p))
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) :
    ∃ I : ℤ, 8*(nC D:ℝ)*(primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume D.ℓ) p : ℝ) =
      (((D.ℓ-1)*(D.ℓ+5):ℕ):ℝ)*logShellRadius (sectPlace D.placeSect v) p - I := by
  choose m hm using fun i : Fin (nC D) => (diagonalThetaLoss_orbit D i p v).imp fun m h => h.1
  refine ⟨8*∑ i, m i,?_⟩
  have hn : 2*nC D+1 = D.ℓ := Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  have hnat : D.ℓ-1 = 2*nC D := by omega
  have hscale : 8*(nC D:ℝ)*(((D.ℓ:ℝ)+5)/4) = (((D.ℓ-1)*(D.ℓ+5):ℕ):ℝ) := by
    rw [Nat.cast_mul,hnat]
    push_cast
    ring
  rw [processionCoefficient_at_place D v hj,mul_sub,← mul_assoc,hscale]
  simp_rw [hm]
  push_cast
  field_simp [(show (nC D:ℝ) ≠ 0 by exact_mod_cast (nC_pos D).ne')]

private theorem processionCoefficient_integral_of_index {p : Nat.Primes} (v : Fiber D.Fmod (.finite p))
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) (he : ¬ D.ℓ ∣ ramIdx D.Kt (sectPlace D.placeSect v)) :
    isPrimeIntegral D.ℓ (8*(nC D:ℝ)*
      (primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume D.ℓ) p : ℝ)) := by
  let w := sectPlace D.placeSect v
  let e := ramIdx D.Kt w
  let A := (D.ℓ-1)*(D.ℓ+5)
  obtain ⟨I,hI⟩ := processionCoefficient_clear D v hj
  have hw := residueChar_sectPlace D.placeSect v
  obtain ⟨y,_,hy,_,hr⟩ := exists_isGreatest_logShellRadius (K := D.Kt) (p := p) hw
  obtain ⟨m,hm,_⟩ := exists_pow_eq_zpow_mul (p := (p:ℕ)) (w := w) hw hy (dvd_refl e)
  refine ⟨e,he,-((A:ℤ)*m)-(e:ℤ)*I,?_⟩
  rw [hI,hr]
  change (e:ℝ)*((A:ℝ)*(-ordp D.Kt w y)-I) = _
  push_cast
  change (m:ℝ) = (e:ℝ)*ordp D.Kt w y at hm
  rw [hm]
  ring

private theorem place_bad_of_order {p : Nat.Primes} (v : Fiber D.Fmod (.finite p))
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) (hh : markedPrimeOrder D p ≠ 0) :
    IsBadK D (sectPlace D.placeSect v) := by
  have hd := (finrank_mod_one_iff_rational_j D).mpr hj
  have hm := markedPrimeOrder_weight D p
  rw [rationalFiber_mean D hd p v,hd,Nat.cast_one,div_one] at hm
  refine ⟨_,?_,D.V.sectFin_liesOver _⟩
  by_contra hv
  rw [InitialThetaData.qDeg,if_neg hv] at hm
  exact hh (by exact_mod_cast hm.symm)

/-- At a rational-moduli prime with absolute ramification e ≤ p-2, the
single final log-volume has this coefficient on log p after removing the
explicit archimedean term. Unmarked places have order zero. -/
theorem processionCoefficient_moderate {p : Nat.Primes} (v : Fiber D.Fmod (.finite p))
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) (he : ramIdx D.Kt (sectPlace D.placeSect v) ≤ (p:ℕ)-2) :
    let e := ramIdx D.Kt (sectPlace D.placeSect v)
    let h := markedPrimeOrder D p
    ((primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume D.ℓ) p:ℚ):ℝ) =
      (((D.ℓ:ℝ)+5)/4)*(1-(e:ℝ)⁻¹) - (∑ i, (processionFloorLoss D h i:ℝ))/(nC D:ℝ) := by
  intro e h
  let w := sectPlace D.placeSect v
  have hd := (finrank_mod_one_iff_rational_j D).mpr hj
  have hp3 : 3 ≤ (p:ℕ) := by have := ramIdx_pos' w; change ramIdx D.Kt w ≤ _ at he; omega
  have hq : D.qDeg (fiberPlace D.Fmod v) = h := by
    have hsum := markedPrimeOrder_weight D p
    rw [rationalFiber_mean D hd p v,hd,Nat.cast_one,div_one] at hsum
    exact hsum
  have hm (i : Fin (nC D)) : diagonalThetaLoss D i p v = (processionFloorLoss D h i:ℝ) := by
    have hroot := D.ordp_qroot_sect (fiberPlace D.Fmod v)
    change ordp D.Kt w (D.qroot w) = _ at hroot
    rw [hq] at hroot
    rw [diagonalThetaLoss_eq_floor D i p v he]
    change (⌊((i.val:ℝ)+1)^2 * ordp D.Kt w (D.qroot w)⌋:ℝ) = _
    rw [hroot]
    rfl
  rw [processionCoefficient_at_place D v hj,logShellRadius_tame _ (residueChar_sectPlace D.placeSect v)
    (p.2.odd_of_ne_two (by omega)) he]
  simp_rw [hm]
  rfl

/-- A single designated procession degree determines the local marked order
at every moderately ramified rational-moduli prime for ℓ ≥ 31. The decoder
requires neither the ramification index nor a supplied marking. -/
theorem markedPrimeOrder_from_procession {p : Nat.Primes} (v : Fiber D.Fmod (.finite p))
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) (hℓ : 31 ≤ D.ℓ)
    (he : ramIdx D.Kt (sectPlace D.placeSect v) ≤ (p:ℕ)-2) :
    orderFromProcession D.ℓ
      (primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume D.ℓ) p) = markedPrimeOrder D p := by
  let w := sectPlace D.placeSect v
  let e := ramIdx D.Kt w
  let h := markedPrimeOrder D p
  let n := nC D
  let T := ((D.ℓ:ℝ)+5)/4
  let g := ((D.ℓ:ℝ)+1)/24
  let I : ℤ := ∑ i, processionFloorLoss D h i
  let z : ℝ := primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume D.ℓ) p
  have hI : (I:ℝ) = ∑ i, (processionFloorLoss D h i:ℝ) := by simp [I]
  have hz : z = T*(1-(e:ℝ)⁻¹)-(I:ℝ)/n := by
    rw [hI]
    exact processionCoefficient_moderate D v hj he
  have hn : 2*n+1 = D.ℓ := Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  have hn0 : (0:ℝ) < n := by exact_mod_cast nC_pos D
  apply orderFromProcession_spec (ℓ := D.ℓ) D.prime.ℓ_prime hℓ (ramIdx_pos' w) (z := z)
  · intro hh
    exact ell_dvd_ramIdx_of_bad D (place_bad_of_order D v hj hh)
  · refine ⟨8*I,?_⟩
    have hhalf : (D.ℓ-1)/2 = n := by omega
    have hA : (8:ℝ)*n*T = (((D.ℓ-1)*(D.ℓ+5):ℕ):ℝ) := by
      have hnat : D.ℓ-1 = 2*n := by omega
      rw [Nat.cast_mul,hnat]
      dsimp only [T]
      push_cast
      ring
    rw [hhalf,hz]
    push_cast only [Int.cast_mul,Int.cast_ofNat]
    rw [mul_sub,← mul_assoc,hA]
    field_simp [hn0.ne']
    ring
  · have hb := mean_floor_interval D h
    rw [← hI] at hb
    change T*(1-(e:ℝ)⁻¹)-g*h ≤ z ∧ z < T*(1-(e:ℝ)⁻¹)-g*h+1
    change (I:ℝ)/n ≤ g*h ∧ g*h < (I:ℝ)/n+1 at hb
    rw [hz]
    constructor <;> linarith only [hb.1,hb.2]

/-- Beyond the absolute field degree the moderate-ramification condition
holds at every prime. This corollary applies to arbitrary rational-j data. -/
theorem markedPrimeOrder_from_procession_large_prime (p : Nat.Primes)
    (hj : ∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) (hℓ : 31 ≤ D.ℓ)
    (hp : Module.finrank ℚ D.Kt + 2 ≤ (p:ℕ)) :
    orderFromProcession D.ℓ
      (primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume D.ℓ) p) = markedPrimeOrder D p := by
  obtain ⟨u,_⟩ := Finset.nonempty_of_sum_ne_zero (f := weight D.Fmod (.finite p))
    ((weight_sum_one D.Fmod (.finite p)).trans_ne one_ne_zero)
  exact markedPrimeOrder_from_procession D u hj hℓ ((ramIdx_le_finrank _).trans (by omega))

/-- In the prescribed IUT IV torsion field the cutoff is linear in ℓ and
the degree of the tripod point. -/
theorem processionOrder_tripod_large_prime (x : Pt) {ℓ : ℕ} (hℓ : 31 ≤ ℓ) (hprime : ℓ.Prime)
    (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) :
    let D := thetaDataOf tripodProviders x hprime h7 hsl hP2 hP5 hcore
    (∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) → ∀ p : Nat.Primes,
      30*ℓ*deg x.1 + 2 ≤ (p:ℕ) →
      orderFromProcession ℓ (primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume ℓ) p) =
        markedPrimeOrder D p := by
  intro D hj p hp
  let P := tripodProviders
  obtain ⟨u,_⟩ := Finset.nonempty_of_sum_ne_zero (f := weight D.Fmod (.finite p))
    ((weight_sum_one D.Fmod (.finite p)).trans_ne one_ne_zero)
  let w : FinitePlace ↥(primeDataOf P x hprime h7 hsl hP2).torsionField := sectPlace D.placeSect u
  let b := placeTpd (P.curve x).F (P.curve x).E (primeDataOf P x hprime h7 hsl hP2).torsionField w
  have hb : FinitePlace.LiesOver w b := liesOver_placeTpd w
  have hdeg : ramIdx _ b ≤ deg x.1 := (ramIdx_le_finrank b).trans (finrank_tpd P x).le
  have hx : 0 < deg x.1 := by rw [← finrank_tpd P x]; exact Module.finrank_pos
  have hp' : ℓ < (p:ℕ) := by nlinarith [Nat.mul_le_mul_left (30*ℓ) hx]
  have hw : residueChar w = p := residueChar_sectPlace D.placeSect u
  have haway : residueChar w ∉ ({2,3,5,ℓ}:Finset ℕ) := by
    rw [hw]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    omega
  have hrel := relRamIdx_le_thirty_mul P x hprime h7 hsl hP2 w haway
  apply markedPrimeOrder_from_procession D u hj hℓ
  change ramIdx ↥(primeDataOf P x hprime h7 hsl hP2).torsionField w ≤ _
  rw [ramIdx_eq_mul hb]
  exact (Nat.mul_le_mul hdeg hrel).trans (by rw [Nat.mul_comm]; omega)

/-- At every marked prime of a rational-moduli tripod datum, the
normalized coefficient of the final average has a denominator
divisible by ℓ. This includes wild places and the first logarithmic break. -/
theorem processionCoefficient_nonintegral_of_marked (x : Pt) {ℓ : ℕ}
    (hprime : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) :
    let D := thetaDataOf tripodProviders x hprime h7 hsl hP2 hP5 hcore
    (∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) → ∀ p : Nat.Primes, markedPrimeOrder D p ≠ 0 →
      ¬ isPrimeIntegral ℓ (8*((ℓ-1)/2:ℕ)*
        (primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume ℓ) p : ℝ)) := by
  intro D hj p hmark
  obtain ⟨v,_⟩ := Finset.nonempty_of_sum_ne_zero (f := weight D.Fmod (.finite p))
    ((weight_sum_one D.Fmod (.finite p)).trans_ne one_ne_zero)
  let w := sectPlace D.placeSect v
  let e := ramIdx D.Kt w
  let n := nC D
  let A := (ℓ-1)*(ℓ+5)
  let k := logPeakIndex p e
  have hv : IsBadK D w := place_bad_of_order D v hj hmark
  have hw : residueChar w = p := residueChar_sectPlace D.placeSect v
  have he : 0 < e := ramIdx_pos' w
  have hd : ℓ ∣ e := ell_dvd_ramIdx_of_bad D hv
  have hn : 2*n+1 = ℓ := Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  have hhalf : (ℓ-1)/2 = n := by omega
  have hA : ¬ ℓ ∣ A := by
    refine hprime.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ?_
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < ℓ)
      ((Nat.dvd_add_right (dvd_refl ℓ)).mp h)
  have hres : ¬ ℓ ∣ (p:ℕ) := by
    obtain ⟨u,hu,hwu⟩ := hv
    have h := (Nat.Prime.coprime_iff_not_dvd D.prime.ℓ_prime).mp (D.prime.residueChar_coprime u hu)
    rwa [← residueChar_eq_of_liesOver hwu,hw] at h
  have hx := tripod_degree_le_six_dmod tripodProviders x hprime h7 hsl hP2 hP5 hcore
  change deg x.1 ≤ 6*Module.finrank ℚ D.Fmod at hx
  rw [(finrank_mod_one_iff_rational_j D).mpr hj,mul_one] at hx
  have hrad : ∃ b c : ℕ, ¬ ℓ ∣ c ∧ logShellRadius w p = (b:ℝ) - (c:ℝ)/e := by
    have hr := tripod_bad_logShellRadius_eq tripodProviders x hprime h7 hsl hP2 hP5 hcore (hx.trans (by omega)) hw hv
    change logShellRadius w p = (if he : e = (p:ℕ)-1 then _ else _) at hr
    by_cases hbr : e = (p:ℕ)-1
    · rw [dif_pos hbr] at hr
      split_ifs at hr with hcancel
      · exact ⟨1,2,Nat.not_dvd_of_pos_of_lt (by decide) (by omega),by simpa using hr⟩
      · exact ⟨1,1,hprime.not_dvd_one,by simpa using hr⟩
    · rw [dif_neg hbr] at hr
      refine ⟨1+(if (p:ℕ) = 2 then 1 else 0)+k,(p:ℕ)^k,fun h => hres (hprime.dvd_of_dvd_pow h),?_⟩
      push_cast
      split_ifs at hr ⊢ <;> simpa [k,e,w] using hr
  obtain ⟨b,c,hc,hr⟩ := hrad
  obtain ⟨I,hI⟩ := processionCoefficient_clear D v hj
  change 8*(n:ℝ)*(primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume ℓ) p : ℝ) =
    (A:ℝ)*logShellRadius w p-I at hI
  let J : ℤ := (A:ℤ)*c-(A:ℤ)*b+I
  have heq : 8*(n:ℝ)*(primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume ℓ) p : ℝ) =
      (↑(A*c):ℝ)-(↑(A*c):ℝ)/e-J := by
    rw [hI,hr]
    dsimp only [J]
    push_cast
    ring
  rw [hhalf,heq,isPrimeIntegral_shell hprime (hprime.not_dvd_mul hA hc) he.ne']
  exact not_not_intro hd

/-- On prescribed rational-moduli tripod data, the single final scalar
recognizes every marked prime. At 2 and ℓ the definition excludes marking.
At every other prime the denominator test is necessary and sufficient. -/
theorem markedSupport_from_procession (x : Pt) {ℓ : ℕ} (hprime : ℓ.Prime)
    (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) :
    let D := thetaDataOf tripodProviders x hprime h7 hsl hP2 hP5 hcore
    (∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) → ∀ p : Nat.Primes, markedPrimeOrder D p ≠ 0 ↔
      (p:ℕ) ≠ 2 ∧ (p:ℕ) ≠ ℓ ∧ ¬ isPrimeIntegral ℓ (8*((ℓ-1)/2:ℕ)*
        (primeLogCoefficients (D.rhsData.rhs-archimedeanShellVolume ℓ) p : ℝ)) := by
  intro D hj p
  let P := tripodProviders
  obtain ⟨v,_⟩ := Finset.nonempty_of_sum_ne_zero (f := weight D.Fmod (.finite p))
    ((weight_sum_one D.Fmod (.finite p)).trans_ne one_ne_zero)
  let w : FinitePlace ↥(primeDataOf P x hprime h7 hsl hP2).torsionField := sectPlace D.placeSect v
  have hw : residueChar w = p := residueChar_sectPlace D.placeSect v
  constructor
  · intro hm
    have hc := marked_residue_not_dvd_two_aux D (place_bad_of_order D v hj hm)
    change ¬ residueChar w ∣ 2*ℓ at hc
    rw [hw] at hc
    exact ⟨fun h => hc (h ▸ dvd_mul_right _ _),fun h => hc (h ▸ dvd_mul_left _ _),
      processionCoefficient_nonintegral_of_marked x hprime h7 hsl hP2 hP5 hcore hj p hm⟩
  rintro ⟨hp2,hpl,hbad⟩ hzero
  have hd := (finrank_mod_one_iff_rational_j D).mpr hj
  let u := placeUnder (k := (P.curve x).F) w
  let t := placeTpd (P.curve x).F (P.curve x).E (primeDataOf P x hprime h7 hsl hP2).torsionField w
  have hwu : FinitePlace.LiesOver w u := liesOver_placeUnder w
  have hwt : FinitePlace.LiesOver w t := liesOver_placeTpd w
  have hut : FinitePlace.LiesOver u t := liesOver_placeUnder_of_liesOver hwt
  have htp : residueChar t = p := (residueChar_eq_of_liesOver hwt).symm.trans hw
  have ht : t ∉ badT P x := by
    intro h
    obtain ⟨s,hs,hst⟩ := exists_vbad_of_isBadTpdOf
      (isBadTpdOf_of_mem_badT P x h (htp ▸ hp2) (htp ▸ hpl))
    have hs' : s = fiberPlace D.Fmod v := residueChar_injective_of_finrank_mod_one D hd
      (Subtype.ext ((hst.trans htp).trans (residueChar_fiberPlace D.Fmod v).symm))
    have hv : fiberPlace D.Fmod v ∈ D.VBad := hs' ▸ hs
    have h := markedPrimeOrder_weight D p
    rw [rationalFiber_mean D hd p v,hzero,Nat.cast_zero,zero_div,(marked_moduliPole D hv).2.2] at h
    exact (ne_of_gt (div_pos (by exact_mod_cast (marked_moduliPole D hv).1)
      (by exact_mod_cast ramIdx_pos' (fiberPlace D.Fmod v)))) h
  have hunit : t (genT P x) = 1 ∧ t (genT P x - 1) = 1 := by
    rw [mem_badT] at ht
    tauto
  have hu₁ := (valuation_genC_eq_one_iff P x hut).mpr ((FinitePlace.apply_eq_one_iff _ _).mp hunit.1)
  have hu₂ := (valuation_genC_sub_one_eq_one_iff P x hut).mpr ((FinitePlace.apply_eq_one_iff _ _).mp hunit.2)
  have hrel := relRamIdx_torsionField_eq_one hprime h7 hsl hP2 divPolyLegendreHyp w
    (hw ▸ hp2) (hw ▸ hpl) hu₁ hu₂
  let s := placeUnder (k := ↥(fieldOfModuli (P.curve x).F (P.curve x).E)) u
  have hus : FinitePlace.LiesOver u s := liesOver_placeUnder u
  have hs : ramIdx _ s = 1 := (le_antisymm ((ramIdx_le_finrank s).trans hd.le) (ramIdx_pos' s))
  letI : IsGalois ↥(fieldOfModuli (P.curve x).F (P.curve x).E) (P.curve x).F := D.prime.galois_deg_prime.1
  have hcop := (Nat.Prime.coprime_iff_not_dvd hprime).mp D.prime.galois_deg_prime.2.symm
  have he : ¬ ℓ ∣ ramIdx ↥(primeDataOf P x hprime h7 hsl hP2).torsionField w := by
    rw [ramIdx_eq_mul hwu,hrel,mul_one,ramIdx_eq_mul hus,hs,one_mul]
    exact fun h => hcop (h.trans (relRamIdx_dvd_finrank hus))
  have hn : 2*nC D+1 = ℓ := Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D)
  rw [show (ℓ-1)/2 = nC D by omega] at hbad
  exact hbad (processionCoefficient_integral_of_index D v hj he)

/-- The finite set of primes picked out by the denominators of the final degree. -/
def processionMarkedPrimes (ℓ : ℕ) (R : ℝ) : Finset Nat.Primes :=
  let z := primeLogCoefficients (R-archimedeanShellVolume ℓ)
  z.support.filter fun p => (p:ℕ) ≠ 2 ∧ (p:ℕ) ≠ ℓ ∧ ¬ isPrimeIntegral ℓ (8*((ℓ-1)/2:ℕ)*(z p:ℝ))

private theorem mem_processionMarkedPrimes {ℓ : ℕ} (hl : ℓ.Prime) (R : ℝ) (p : Nat.Primes) :
    p ∈ processionMarkedPrimes ℓ R ↔ (p:ℕ) ≠ 2 ∧ (p:ℕ) ≠ ℓ ∧ ¬ isPrimeIntegral ℓ
      (8*((ℓ-1)/2:ℕ)*(primeLogCoefficients (R-archimedeanShellVolume ℓ) p:ℝ)) := by
  simp only [processionMarkedPrimes,Finset.mem_filter,Finsupp.mem_support_iff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  intro hz
  apply h.2.2
  rw [hz,Rat.cast_zero,mul_zero]
  exact ⟨1,hl.not_dvd_one,0,by simp⟩

/-- Count each detected small prime once and each large prime with its
decoded multiplicity. The input is the single final scalar R. -/
def processionPilotLower (ℓ B : ℕ) (R : ℝ) : ℝ :=
  let z := primeLogCoefficients (R-archimedeanShellVolume ℓ)
  ∑ p ∈ processionMarkedPrimes ℓ R,
    ((if (p:ℕ) < B then 1 else orderFromProcession ℓ (z p) : ℕ):ℝ)*Real.log p/(2*ℓ)

/-- The part of the small marked prime product left over after counting
each detected prime once. -/
def smallMarkedExcess (ℓ B : ℕ) (R : ℝ) (order : Nat.Primes → ℕ) : ℕ :=
  ∏ p ∈ processionMarkedPrimes ℓ R, (p:ℕ)^(if (p:ℕ) < B then order p-1 else 0)

/-- On the prescribed rational-moduli data the entire uncertainty in the
pilot, after reading the final scalar, is the log of a positive integer
supported on its detected small primes, divided by 2ℓ. -/
theorem pilot_eq_procession_add_small_excess (x : Pt) {ℓ B : ℕ} (hℓ : 31 ≤ ℓ) (hprime : ℓ.Prime)
    (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) (hB : 30*ℓ*deg x.1+2 ≤ B) :
    let D := thetaDataOf tripodProviders x hprime h7 hsl hP2 hP5 hcore
    (∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) →
      D.qPilot.absLogQ = processionPilotLower ℓ B D.rhsData.rhs +
        Real.log (smallMarkedExcess ℓ B D.rhsData.rhs (markedPrimeOrder D))/(2*ℓ) := by
  intro D hj
  let R := D.rhsData.rhs
  let S := processionMarkedPrimes ℓ R
  have hs (p : Nat.Primes) : p ∈ S ↔ markedPrimeOrder D p ≠ 0 :=
    (mem_processionMarkedPrimes hprime R p).trans (markedSupport_from_procession x hprime h7 hsl hP2 hP5 hcore hj p).symm
  have ht := congrArg Prod.fst (finiteThetaTotals_eq D)
  change (finiteThetaTotals D).1 = D.qPilot.absLogQ at ht
  rw [← ht]
  unfold finiteThetaTotals
  dsimp only
  simp_rw [(two_finiteThetaReadings D _).1, logQAt_eq_markedPrimeOrder,
    (finrank_mod_one_iff_rational_j D).mpr hj,Nat.cast_one,div_one]
  rw [finsum_eq_sum_of_support_subset _ (s := S) (by
    intro p hp
    exact (hs p).mpr fun h => hp (by simp [h]))]
  unfold processionPilotLower smallMarkedExcess
  rw [Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [Real.log_prod (fun p _ => pow_ne_zero _ (by exact_mod_cast p.2.ne_zero))]
  simp_rw [Real.log_pow]
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hpm
  rw [show D.ℓ = ℓ from rfl]
  by_cases hp : (p:ℕ) < B
  · rw [if_pos hp,if_pos hp]
    have ho : 1 ≤ markedPrimeOrder D p := Nat.pos_of_ne_zero ((hs p).mp hpm)
    rw [Nat.cast_sub ho]
    push_cast
    ring
  · rw [if_neg hp,if_neg hp,processionOrder_tripod_large_prime x hℓ hprime h7 hsl hP2 hP5 hcore hj p
      (hB.trans (le_of_not_gt hp))]
    simp [D]

/-- An output-only sufficient condition for the signed comparison. Its
validity at a particular datum requires only the observed lower bound. -/
theorem variant_of_procession_lower (x : Pt) {ℓ B : ℕ} (hℓ : 31 ≤ ℓ) (hprime : ℓ.Prime)
    (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) (hB : 30*ℓ*deg x.1+2 ≤ B) :
    let D := thetaDataOf tripodProviders x hprime h7 hsl hP2 hP5 hcore
    (∃ q : ℚ, D.E.j = algebraMap ℚ D.F q) →
      -processionPilotLower ℓ B D.rhsData.rhs ≤ D.rhsData.rhs → Corollary312Variant (concreteVariantData D) := by
  intro D hj h
  change -D.qPilot.absLogQ ≤ D.rhsData.rhs
  rw [pilot_eq_procession_add_small_excess x hℓ hprime h7 hsl hP2 hP5 hcore hB hj]
  have hn := Real.log_natCast_nonneg (smallMarkedExcess ℓ B D.rhsData.rhs (markedPrimeOrder D))
  linarith only [h,div_nonneg hn (by positivity : (0:ℝ) ≤ 2*ℓ)]

end
end MochizukiABC
