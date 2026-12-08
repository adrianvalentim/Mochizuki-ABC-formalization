import MochizukiABC.BadShell
import MochizukiABC.FirstBreak

set_option autoImplicit false

namespace MochizukiABC

open Iut NumberField

universe u
variable (D : InitialThetaData.{u})

/-- At a bad place, cancellation between two leading logarithm terms requires
the residue characteristic to be congruent to one modulo the auxiliary prime. -/
theorem bad_break_modEq_one {p : Nat.Primes} {v : FinitePlace D.Kt}
    (hp : residueChar v = p) (hv : IsBadK D v) {j : ℕ}
    (he : (p : ℕ)^j * ((p : ℕ) - 1) = ramIdx D.Kt v) :
    (p : ℕ) ≡ 1 [MOD D.ℓ] := by
  obtain ⟨w, hw, hvw⟩ := hv
  have hres := (residueChar_eq_of_liesOver hvw).symm.trans hp
  have hcop := D.prime.residueChar_coprime w hw
  rw [hres] at hcop
  have hn := (Nat.Prime.coprime_iff_not_dvd D.prime.ℓ_prime).mp hcop
  have hd := ell_dvd_ramIdx_of_bad D (v := v) ⟨w, hw, hvw⟩
  rw [← he] at hd
  apply ((Nat.modEq_iff_dvd' p.2.one_le).mpr ?_).symm
  exact (D.prime.ℓ_prime.dvd_mul.mp hd).resolve_left fun h => hn (D.prime.ℓ_prime.dvd_of_dvd_pow h)

/-- For every other residue class the uniformizer attains the exact shell radius,
including at wild places. -/
theorem logShellRadius_eq_of_bad_not_modEq_one {p : Nat.Primes} {v : FinitePlace D.Kt}
    (hp : residueChar v = p) (hv : IsBadK D v) (hn : ¬ (p : ℕ) ≡ 1 [MOD D.ℓ]) :
    let e := ramIdx D.Kt v
    let k := logPeakIndex p e
    LocalConstruct.logShellRadius v p =
      1 + (if (p : ℕ) = 2 then 1 else 0) + (k : ℝ) - (p : ℝ)^k / e :=
  logShellRadius_eq_of_no_break v hp fun _ he => hn (bad_break_modEq_one D hp hv he)

/-- In particular all bad primes below the auxiliary prime have exact shell radii. -/
theorem logShellRadius_eq_of_bad_lt_ell {p : Nat.Primes} {v : FinitePlace D.Kt}
    (hp : residueChar v = p) (hv : IsBadK D v) (hlt : (p : ℕ) < D.ℓ) :
    let e := ramIdx D.Kt v
    let k := logPeakIndex p e
    LocalConstruct.logShellRadius v p =
      1 + (if (p : ℕ) = 2 then 1 else 0) + (k : ℝ) - (p : ℝ)^k / e := by
  apply logShellRadius_eq_of_bad_not_modEq_one D hp hv
  have hℓ : 1 < D.ℓ := D.prime.ℓ_prime.one_lt
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hℓ]
    using p.2.ne_one

/-- The tower ramification bound restricts the exceptional characteristics to
primes of the form kℓ + 1 with k bounded in terms of the degree of the moduli field. -/
theorem bad_break_prime_eq_mul_ell_add_one (TA : TowerArithmetic D)
    {p : Nat.Primes} {v : FinitePlace D.Kt} (hp : residueChar v = p)
    (hv : IsBadK D v) {j : ℕ} (he : (p : ℕ)^j * ((p : ℕ) - 1) = ramIdx D.Kt v) :
    ∃ k : ℕ, 0 < k ∧ k < 552960 * D.dmod ∧ (p : ℕ) = k * D.ℓ + 1 := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' p.2.one_le).mp (bad_break_modEq_one D hp hv he).symm
  have htwo := p.2.two_le
  have he' : residueChar v - 2 < ramIdx D.Kt v := by
    rw [hp, ← he]
    exact lt_of_lt_of_le (by omega : (p : ℕ) - 2 < (p : ℕ) - 1)
      (Nat.le_mul_of_pos_left _ (pow_pos p.2.pos j))
  have hbound := (TA.ramIdx_bound v he').1
  rw [hp] at hbound
  rw [Nat.mul_comm D.ℓ k] at hk
  refine ⟨k, ?_, ?_, by omega⟩
  · by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hk
    omega
  · exact Nat.lt_of_mul_lt_mul_right (show k * D.ℓ < 552960 * D.dmod * D.ℓ by omega)

/-- When the auxiliary prime bounds the absolute tripodal field degree, a bad
logarithmic breakpoint has index zero. The relative extension is tame at p
and the absolute ramification index in the tripodal field is smaller than p. -/
theorem bad_break_eq_sub_one (H : TowerLocalFacts D.E D.VBad D.prime)
    (hdeg : Module.finrank ℚ ↥D.tripodalField ≤ D.ℓ)
    {p : Nat.Primes} {v : FinitePlace D.Kt} (hp : residueChar v = p)
    (hv : IsBadK D v) {j : ℕ} (he : (p : ℕ)^j * ((p : ℕ) - 1) = ramIdx D.Kt v) :
    j = 0 ∧ ramIdx D.Kt v = (p : ℕ) - 1 := by
  have hd := (Nat.modEq_iff_dvd' p.2.one_le).mp (bad_break_modEq_one D hp hv he).symm
  have htwo := p.2.two_le
  have hlarge := Nat.le_of_dvd (by omega : 0 < (p : ℕ) - 1) hd
  have h5 : 5 ≤ D.ℓ := D.prime.five_le
  have hout : (p : ℕ) ∉ ({2, 3, 5, D.ℓ} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  let u := placeTpd D.F D.E D.prime.torsionField v
  have hval := H.padicValNat_relRamIdx_le v
  change padicValNat (residueChar v) (relRamIdx v u) ≤ wildConst D.ℓ (residueChar v) at hval
  rw [hp, wildConst_eq_zero hout] at hval
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  have htame : ¬ (p : ℕ) ∣ relRamIdx v u := fun h =>
    (Nat.not_lt_of_ge hval) (one_le_padicValNat_of_dvd
      (relRamIdx_ne_zero (liesOver_placeTpd (F := D.F) (E := D.E) v)) h)
  have habs : ¬ (p : ℕ) ∣ ramIdx ↥D.tripodalField u :=
    Nat.not_dvd_of_pos_of_lt (ramIdx_pos' u) (((ramIdx_le_finrank u).trans hdeg).trans_lt (by omega))
  have hind : ¬ (p : ℕ) ∣ ramIdx D.Kt v := by
    rw [ramIdx_eq_ramIdx_placeTpd_mul (F := D.F) (E := D.E) v]
    exact fun hh => (p.2.dvd_mul.mp hh).elim habs htame
  cases j with
  | zero => exact ⟨rfl, by simpa using he.symm⟩
  | succ j =>
    rw [← he] at hind
    exact (hind (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero j)) _)).elim

open Iut.Tripod

/-- The moduli field controls the degree threshold in the logarithmic break
criterion through the sextic equation for the Legendre parameter. -/
theorem tripod_degree_le_six_dmod (P : CurveProviders) (x : Pt) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) :
    deg x.1 ≤ 6 * (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).dmod := by
  rw [← finrank_tpd P x, mul_comm]
  change Module.finrank ℚ ↥(tripodalFieldOf (P.curve x).F (P.curve x).E) ≤ _
  rw [finrank_tripodal_eq_mul]
  exact Nat.mul_le_mul_left _ (finrank_tpd_le_six x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1))

/-- On the Legendre data of a tripod point the degree of the point itself
is a sufficient threshold for excluding every higher logarithmic break. -/
theorem tripod_bad_break_eq_sub_one (P : CurveProviders) (x : Pt) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) (hdeg : deg x.1 ≤ ℓ)
    {p : Nat.Primes} {v : FinitePlace (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).Kt}
    (hp : residueChar v = p) (hv : IsBadK (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore) v)
    {j : ℕ} (he : (p : ℕ)^j * ((p : ℕ) - 1) =
      ramIdx (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).Kt v) :
    j = 0 ∧ ramIdx (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).Kt v = (p : ℕ) - 1 := by
  apply bad_break_eq_sub_one _ (towerLocalHyp P x ℓ hℓ h7 hsl hP2) _ hp hv he
  change Module.finrank ℚ (tpd P x) ≤ ℓ
  rwa [finrank_tpd]

/-- At the first break the terms of denominators one and p tie, and the
index used in the peak formula is one. -/
theorem logPeakIndex_firstBreak (p : Nat.Primes) : logPeakIndex p ((p : ℕ) - 1) = 1 := by
  rw [logPeakIndex, Nat.find_eq_iff]
  have hp := p.2.two_le
  constructor
  · rw [pow_one]
    simpa only [one_mul] using
      Nat.mul_lt_mul_of_pos_right p.2.one_lt (by omega : 0 < (p : ℕ) - 1)
  · intro n hn
    have : n = 0 := by omega
    simp [this]

/-- On bounded-degree Legendre data with deg(x) ≤ ℓ the radius at each bad
place equals its logarithmic peak, except possibly for a single valuation step
at e = p−1. This includes the places of residue characteristic two. -/
theorem tripod_bad_logShellRadius_cases (P : CurveProviders) (x : Pt) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore) (hdeg : deg x.1 ≤ ℓ)
    {p : Nat.Primes} {v : FinitePlace (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).Kt}
    (hp : residueChar v = p) (hv : IsBadK (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore) v) :
    let e := ramIdx (thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore).Kt v
    let k := logPeakIndex p e
    LocalConstruct.logShellRadius v p =
        1 + (if (p : ℕ) = 2 then 1 else 0) + (k : ℝ) - (p : ℝ)^k / e ∨
      e = (p : ℕ) - 1 ∧ LocalConstruct.logShellRadius v p = 1 - 2/(e : ℝ) := by
  let D := thetaDataOf P x hℓ h7 hsl hP2 hP5 hcore
  let e := ramIdx D.Kt v
  by_cases hb : ∃ j : ℕ, (p : ℕ)^j * ((p : ℕ) - 1) = e
  swap
  · left
    exact logShellRadius_eq_of_no_break v hp fun j hj => hb ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hb
  have he : e = (p : ℕ) - 1 := (tripod_bad_break_eq_sub_one P x hℓ h7 hsl hP2 hP5 hcore
    hdeg hp hv hj).2
  have hd : ℓ ∣ e := ell_dvd_ramIdx_of_bad D hv
  have hodd : (p : ℕ) ≠ 2 := by
    intro h2
    rw [he, h2] at hd
    exact hℓ.ne_one (Nat.dvd_one.mp hd)
  rcases logShellRadius_firstBreak v hp hodd he with hr | hr
  · left
    have hk : logPeakIndex p e = 1 := he ▸ logPeakIndex_firstBreak p
    change LocalConstruct.logShellRadius v p = 1 + _ + (logPeakIndex p e : ℝ) - _ / e
    rw [hr, hk, if_neg hodd, Nat.cast_one, pow_one]
    have hrp : (e : ℝ) = (p : ℝ) - 1 := by rw [he, Nat.cast_sub p.2.one_le, Nat.cast_one]
    have hepos : (0 : ℝ) < e := by exact_mod_cast ramIdx_pos' v
    change 1 - 1 / (e : ℝ) = _
    field_simp
    linarith only [hrp]
  · exact Or.inr ⟨he, hr⟩

end MochizukiABC
