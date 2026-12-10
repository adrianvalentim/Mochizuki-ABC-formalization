import MochizukiABC.CapsuleRecovery
import MochizukiABC.MarkedOrbitGain

/-! Recover the pilot order from finite theta evaluations, with and without
the lattice orbit in (Ind2). A diagonal tuple retains its chosen place even
when the field of moduli has several places above the same prime. -/
namespace MochizukiABC
open Iut Iut.Wall Iut.WallEquiv Iut.LocalTheory Iut.LocalConstruct Iut.LogLink NumberField
noncomputable section
variable (D : InitialThetaData.{0})

/-- The finite reading of the theta evaluation on the full unscaled shell
hull, before pooling the (Ind2) orbit. -/
def finiteThetaReading (i : Fin (nC D)) (p : Nat.Primes) : ℝ :=
  capsulePacketVolumes D (lgp D (hullOf D (vcI D))) i (.finite p)

theorem finiteThetaReading_eq (i : Fin (nC D)) (p : Nat.Primes) :
    finiteThetaReading D i p =
      -((i.val:ℝ)+1)^2 * ((concreteVariantData D).logQAt p / (2*D.ℓ)) +
        ((i.val:ℝ)+2) * primeShellMass D p := by
  unfold finiteThetaReading
  rw [capsulePacketVolumes_apply,packetVol_lgp D (isAdelic_hullOf_vcI D),
    packetVol_lgp_integral_finite,packetVol_hull_vcI,hullPacket_eq_card_mul_primeShellMass]
  push_cast
  rfl

/-- Two finite output readings recover both the marked input magnitude at
this prime and the local shell contribution. No known shell volume or global
q-pilot log-volume is an input to the two linear combinations. -/
theorem two_finiteThetaReadings (p : Nat.Primes) :
    let A := finiteThetaReading D ⟨0, by have h : 2 ≤ nC D := D.two_le_ellStar; omega⟩ p
    let B := finiteThetaReading D ⟨1, by have h : 2 ≤ nC D := D.two_le_ellStar; omega⟩ p
    (3*A-2*B)/5 = (concreteVariantData D).logQAt p / (2*D.ℓ) ∧
    (4*A-B)/5 = primeShellMass D p := by
  simp only [finiteThetaReading_eq, Nat.cast_zero, Nat.cast_one]
  constructor <;> ring

/-- The normalized difference of the shell baseline and the evaluated,
saturated theta hull in one diagonal tuple. All factors use the place v. -/
def diagonalThetaLoss (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) : ℝ :=
  ((i.val:ℝ)+2)*logShellRadius (sectPlace D.placeSect v) p -
    labelHullVolume D i (.finite p) (fun _ => v) {InitialThetaData.distinguished _ i} / Real.log p

theorem diagonalThetaLoss_eq_neg_shift (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    diagonalThetaLoss D i p v = -labelOrbitShift D i p v := by
  unfold diagonalThetaLoss
  rw [singleton_labelHullVolume, mul_div_cancel_right₀ _ (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne']
  simp only [tuple_finite D.placeSect, finPart_finite, Finset.sum_const, Finset.card_univ,
    LocalTheory.card_labelType, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  change _ - (((i.val:ℝ)+2)*logShellRadius (sectPlace D.placeSect v) p + _) = _
  ring

/-- A calibrated mixed tensor tuple gives exactly the same integer as the
diagonal tuple of its chosen factor. The other positions may be arbitrary.
The two quantities subtracted are volumes of actual component hulls. -/
theorem mixedThetaLoss_eq_diagonal (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))
    (l : InitialThetaData.Lab (nC D) i) :
    let C := tuple D.placeSect (.finite p) c
    (LocalConstruct.componentVol (.finite p) C (leastHull (.finite p) C (tensorLogShell p C)) -
      labelHullVolume D i (.finite p) c {l}) / Real.log p = diagonalThetaLoss D i p (c l) := by
  intro C
  rw [componentVol_leastHull_tensorLogShell_eq (tuple_isOver D.placeSect p c),
    ← Finset.sum_mul, singleton_labelHullVolume, diagonalThetaLoss_eq_neg_shift]
  dsimp only [C]
  field_simp [(Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast p.2.one_lt)).ne']
  ring

/-- The integer measured in the saturated diagonal packet determines the
whole orbit set of the multiplied factor, at every ramification index. -/
theorem diagonalThetaLoss_orbit (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    let w := sectPlace D.placeSect v
    let x := D.qroot w ^ (i.val+1)^2
    ∃ m : ℤ, diagonalThetaLoss D i p v = m ∧
      factorOrbit p (.finite w) x =
        ((((p:ℕ):completionAt D.Kt w)^m) * ·) '' Iut.logShell (completionAt D.Kt w) p := by
  intro w x
  obtain ⟨m, hm, _, hg⟩ := factorOrbit_with_gain w (residueChar_sectPlace D.placeSect v)
    (pow_ne_zero ((i.val+1)^2) (D.qroot_ne_zero w))
  change (labelOrbitShift D i p v + ordp D.Kt w x)*Real.log p = (_ - m)*Real.log p at hg
  have he := mul_right_cancel₀ (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne' hg
  refine ⟨m, ?_, hm⟩
  rw [diagonalThetaLoss_eq_neg_shift]
  linarith

/-- An additive change of completion carries the measured prime-power
multiple to the same multiple of the transported shell. No compatibility
of the identification with multiplication by the theta value is needed. -/
theorem diagonalThetaLoss_transport (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p))
    {L : Type*} [Field L] [CharZero L] (F : completionAt D.Kt (sectPlace D.placeSect v) ≃+ L) :
    let w := sectPlace D.placeSect v
    let x := D.qroot w ^ (i.val+1)^2
    ∃ m : ℤ, diagonalThetaLoss D i p v = m ∧
      F '' factorOrbit p (.finite w) x =
        ((((p:ℕ):L)^m) * ·) '' (F '' Iut.logShell (completionAt D.Kt w) p) := by
  intro w x
  obtain ⟨m, hm, hs⟩ := diagonalThetaLoss_orbit D i p v
  refine ⟨m, hm, ?_⟩
  change F '' factorOrbit p (.finite (sectPlace D.placeSect v)) _ = _
  rw [hs,Set.image_image,Set.image_image]
  apply Set.image_congr
  intro z _
  simpa only [Rat.smul_def,Rat.cast_zpow,Rat.cast_natCast] using map_rat_smul F ((p:ℚ)^m) z

theorem diagonalThetaLoss_eq_floor (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p))
    (he : ramIdx D.Kt (sectPlace D.placeSect v) ≤ (p:ℕ)-2) :
    diagonalThetaLoss D i p v =
      (⌊((i.val:ℝ)+1)^2 * ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v))⌋ : ℤ) := by
  let w := sectPlace D.placeSect v
  have hlog : Real.log (p:ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  have hg := ind2Term_eq_fract D i p (fun _ => v) he
  rw [ind2Term_eq_placeOrbitGain] at hg
  change (labelOrbitShift D i p v + ordp D.Kt w (D.qroot w ^ (i.val+1)^2))*Real.log p =
    Int.fract (thetaOrder D i w)*Real.log p at hg
  have hs := mul_right_cancel₀ hlog hg
  unfold thetaOrder at hs
  rw [ordp_pow'] at hs
  push_cast at hs
  rw [diagonalThetaLoss_eq_neg_shift]
  rw [Int.fract] at hs
  linarith

/-- A bound even for wild ramification. The possible loss in the recovered
order is smaller than the width of the two log-lattice bounds plus one. -/
theorem diagonalThetaLoss_bounds (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :
    let w := sectPlace D.placeSect v
    let e := ramIdx D.Kt w
    let x := thetaOrder D i w
    x - (1+logLatticeA p e+logLatticeB p e) < diagonalThetaLoss D i p v ∧
      diagonalThetaLoss D i p v ≤ x := by
  intro w e x
  have hlo := ind2Term_nonneg D i p (fun _ => v)
  have hhi := ind2Term_le D i p (fun _ => v)
  rw [ind2Term_eq_placeOrbitGain] at hlo hhi
  change 0 ≤ (labelOrbitShift D i p v + x)*Real.log p at hlo
  change (labelOrbitShift D i p v + x)*Real.log p ≤
    (x - (⌊x-(logLatticeA p e+logLatticeB p e)⌋:ℤ))*Real.log p at hhi
  have hp : 0 < Real.log (p:ℕ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
  rw [diagonalThetaLoss_eq_neg_shift]
  have h := (mul_le_mul_iff_left₀ hp).mp hhi
  have h' := nonneg_of_mul_nonneg_left hlo hp
  have hf := Int.lt_floor_add_one (x-(logLatticeA p e+logLatticeB p e))
  constructor <;> linarith

private theorem ceil_scaled_interval {N k y error : ℝ} (m : ℕ) (hN : 0 < N) (hk : 0 < k)
    (hwidth : N*error ≤ k) (hlo : k*m/N - error < y) (hhi : y ≤ k*m/N) :
    ⌈N*y/k⌉ = (m:ℤ) := by
  have h := (div_lt_iff₀ hN).mp (show k*m/N < y+error by linarith)
  have h' := (le_div_iff₀ hN).mp hhi
  apply Int.ceil_eq_iff.mpr
  push_cast
  constructor
  · apply (lt_div_iff₀ hk).mpr
    linarith
  · apply (div_le_iff₀ hk).mpr
    linarith

private theorem thetaOrder_marked (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p))
    (hv : fiberPlace D.Fmod v ∈ D.VBad) :
    let u := fiberPlace D.Fmod v
    thetaOrder D i (sectPlace D.placeSect v) =
      ((i.val:ℝ)+1)^2 * moduliPoleOrder D u / (2*D.ℓ*ramIdx D.Fmod u) := by
  intro u
  unfold thetaOrder
  rw [ordp_pow']
  have hq := D.ordp_qroot_sect u
  change ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v)) = _ at hq
  rw [hq,(marked_moduliPole D hv).2.2]
  push_cast
  ring

theorem poleOrder_from_diagonalThetaLoss_wild (i : Fin (nC D)) (p : Nat.Primes)
    (v : Fiber D.Fmod (.finite p)) (hv : fiberPlace D.Fmod v ∈ D.VBad) :
    let e := ramIdx D.Kt (sectPlace D.placeSect v)
    let N : ℝ := 2*D.ℓ*ramIdx D.Fmod (fiberPlace D.Fmod v)
    N*(1+logLatticeA p e+logLatticeB p e) ≤ ((i.val:ℝ)+1)^2 →
    ⌈N*diagonalThetaLoss D i p v/((i.val:ℝ)+1)^2⌉ = (moduliPoleOrder D (fiberPlace D.Fmod v):ℤ) := by
  intro e N hk
  have hN : 0 < N := by dsimp [N]; positivity [D.ℓ_pos, ramIdx_pos' (fiberPlace D.Fmod v)]
  obtain ⟨hlo,hhi⟩ := diagonalThetaLoss_bounds D i p v
  rw [thetaOrder_marked D i p v hv] at hlo hhi
  exact ceil_scaled_interval _ hN (by positivity) hk hlo hhi

/-- An explicit inverse for a marked pole order from the saturated theta
output and its unscaled local shell. It applies whenever the square label
resolves one unit on the discrete grid of possible pole orders. -/
theorem poleOrder_from_diagonalThetaLoss (i : Fin (nC D)) (p : Nat.Primes)
    (v : Fiber D.Fmod (.finite p)) (hv : fiberPlace D.Fmod v ∈ D.VBad)
    (he : ramIdx D.Kt (sectPlace D.placeSect v) ≤ (p:ℕ)-2)
    (hk : 2*D.ℓ*ramIdx D.Fmod (fiberPlace D.Fmod v) ≤ (i.val+1)^2) :
    let N := 2*D.ℓ*ramIdx D.Fmod (fiberPlace D.Fmod v)
    ⌈(N:ℝ)*diagonalThetaLoss D i p v/((i.val:ℝ)+1)^2⌉ = (moduliPoleOrder D (fiberPlace D.Fmod v):ℤ) := by
  intro N
  have hk' : (N:ℝ) ≤ ((i.val:ℝ)+1)^2 := by exact_mod_cast hk
  have hp : (p:ℕ) ≠ 2 := by have := ramIdx_pos' (sectPlace D.placeSect v); omega
  have h := poleOrder_from_diagonalThetaLoss_wild D i p v hv
  dsimp only at h
  simp only [add_assoc,logLatticeA_add_B_eq_zero hp (ramIdx_pos' _) he, add_zero, mul_one] at h
  simpa [N] using h (by simpa [N] using hk')

/-- The last label suffices uniformly over all marked places as soon as a
bound on the torsion-field degree and the moduli degree passes this test.
It covers wild completions, with a logarithmic dependence on the former. -/
theorem poleOrder_from_lastThetaLoss (p : Nat.Primes) (v : Fiber D.Fmod (.finite p))
    (hv : fiberPlace D.Fmod v ∈ D.VBad) {d B : ℕ}
    (hd : Module.finrank ℚ D.Fmod ≤ d) (hB : Module.finrank ℚ D.Kt ≤ B)
    (hprecision : 2*(D.ℓ:ℝ)*d*(1+(3+Real.log B)/Real.log 2) ≤ (nC D:ℝ)^2) :
    let i : Fin (nC D) := ⟨nC D-1, Nat.sub_lt (nC_pos D) one_pos⟩
    let N : ℝ := 2*D.ℓ*ramIdx D.Fmod (fiberPlace D.Fmod v)
    ⌈N*diagonalThetaLoss D i p v/(nC D:ℝ)^2⌉ = (moduliPoleOrder D (fiberPlace D.Fmod v):ℤ) := by
  intro i N
  have hi : (i.val:ℝ)+1 = nC D := by
    exact_mod_cast Nat.sub_add_cancel (nC_pos D)
  let w := sectPlace D.placeSect v
  let e := ramIdx D.Kt w
  have he : e ≤ B := (ramIdx_le_finrank w).trans hB
  have hp : 0 < Real.log (p:ℕ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp : Real.log 2 ≤ Real.log (p:ℕ) := Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)
  have hepos : 0 < e := ramIdx_pos' w
  have hlog : Real.log e ≤ Real.log B := Real.log_le_log (by exact_mod_cast hepos) (by exact_mod_cast he)
  have hB0 : 0 ≤ Real.log B := Real.log_nonneg (by exact_mod_cast hepos.trans_le he)
  have herr : logLatticeA p e + logLatticeB p e ≤ (3+Real.log B)/Real.log 2 := by
    calc
      _ ≤ (3+Real.log B)/Real.log (p:ℕ) :=
        (le_div_iff₀ hp).mpr ((logLatticeA_add_B_le p.2.two_le hepos).trans (by linarith))
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) h2 hlogp
  have hN : N ≤ 2*(D.ℓ:ℝ)*d := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (ramIdx_le_finrank (fiberPlace D.Fmod v)).trans hd
  have h := poleOrder_from_diagonalThetaLoss_wild D i p v hv
  dsimp only at h
  rw [hi] at h
  apply h
  change N*(1+logLatticeA p e+logLatticeB p e) ≤ _
  calc
    _ ≤ N*(1+(3+Real.log B)/Real.log 2) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [N]; positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hN (by positivity)).trans hprecision

/-- An unmarked moduli place has neutral multiplier in the chosen completion,
even when another place above the same rational prime is marked. -/
theorem diagonalThetaLoss_unmarked (i : Fin (nC D)) (p : Nat.Primes) (v : Fiber D.Fmod (.finite p))
    (hv : fiberPlace D.Fmod v ∉ D.VBad) : diagonalThetaLoss D i p v = 0 := by
  let w := sectPlace D.placeSect v
  have hnot : ¬ IsBadK D w := by
    rintro ⟨z,hz,hwz⟩
    have hw : FinitePlace.LiesOver w (fiberPlace D.Fmod v) := D.V.sectFin_liesOver _
    exact hv (((eq_placeUnder_of_liesOver hwz).trans (eq_placeUnder_of_liesOver hw).symm) ▸ hz)
  have hq : D.qroot w = 1 := by rw [InitialThetaData.qroot,qrootOf_of_not D hnot]
  have hpow : D.qroot w ^ (i.val+1)^2 = 1 := by rw [hq,one_pow]
  rw [diagonalThetaLoss_eq_neg_shift]
  unfold labelOrbitShift
  change -(orbitRadius p (.finite w) (D.qroot w ^ (i.val+1)^2) - logShellRadius w p) = 0
  have he := congrArg (fun x : completionAt D.Kt w => orbitRadius p (.finite w) x) hpow
  have ho := orbitRadius_one (show IsOver D.Kt p (.finite w) from
    ⟨w,rfl,residueChar_sectPlace D.placeSect v⟩)
  exact neg_eq_zero.mpr (sub_eq_zero.mpr (he.trans ho))

/-- Recover a normalized order on a common integer grid. The width T can be
chosen from the moduli degree alone, without knowing which place was read. -/
theorem normalizedOrder_from_thetaGrid (i : Fin (nC D)) (p : Nat.Primes)
    (v : Fiber D.Fmod (.finite p)) {T : ℕ} (hT : 0 < T)
    (hd : ramIdx D.Fmod (fiberPlace D.Fmod v) ∣ T)
    (resolve : fiberPlace D.Fmod v ∈ D.VBad → let e := ramIdx D.Kt (sectPlace D.placeSect v)
      2*(D.ℓ:ℝ)*T*(1+logLatticeA p e+logLatticeB p e) ≤ ((i.val:ℝ)+1)^2) :
    (⌈2*(D.ℓ:ℝ)*T*diagonalThetaLoss D i p v/((i.val:ℝ)+1)^2⌉₊ : ℝ) =
      T*D.qDeg (fiberPlace D.Fmod v) := by
  let u := fiberPlace D.Fmod v
  by_cases hv : u ∈ D.VBad
  · obtain ⟨t, ht⟩ := hd
    let m := moduliPoleOrder D u
    let w := sectPlace D.placeSect v
    let k := ((i.val:ℝ)+1)^2
    let G := 2*(D.ℓ:ℝ)*T
    have hG : 0 < G := by dsimp [G]; positivity [D.ℓ_pos]
    have hk : 0 < k := by dsimp [k]; positivity
    have he : (ramIdx D.Fmod u:ℝ) ≠ 0 := by exact_mod_cast (ramIdx_pos' u).ne'
    have ht' : (T:ℝ) = (ramIdx D.Fmod u:ℝ)*t := by exact_mod_cast ht
    have hval : thetaOrder D i w = k*(m*t:ℕ)/G := by
      rw [thetaOrder_marked D i p v hv]
      change k*m/(2*D.ℓ*ramIdx D.Fmod u) = k*((m*t:ℕ):ℝ)/G
      field_simp [hG.ne', D.ℓ_pos.ne',he]
      simp [G,ht']
      ring
    obtain ⟨hlo,hhi⟩ := diagonalThetaLoss_bounds D i p v
    rw [hval] at hlo hhi
    have h := ceil_scaled_interval (m*t) hG hk (resolve hv) hlo hhi
    rw [← Int.ceil_toNat,h,Int.toNat_natCast,(marked_moduliPole D hv).2.2, ht',Nat.cast_mul]
    change (m:ℝ)*t = _ * _ * ((m:ℝ) / ramIdx D.Fmod u)
    field_simp
  · rw [diagonalThetaLoss_unmarked D i p v hv]
    simp [InitialThetaData.qDeg, u, hv] at *

/-- The normalized input reading itself follows by weighting the recovered
diagonal pole orders. The formula on the left uses no membership test for
the marked set. It is enough to know the resolution bound at marked places. -/
theorem markedReading_from_pooled_theta (i : Fin (nC D)) (p : Nat.Primes)
    (resolve : ∀ v : Fiber D.Fmod (.finite p), fiberPlace D.Fmod v ∈ D.VBad →
      let e := ramIdx D.Kt (sectPlace D.placeSect v)
      2*(D.ℓ:ℝ)*ramIdx D.Fmod (fiberPlace D.Fmod v) * (1+logLatticeA p e+logLatticeB p e) ≤
        ((i.val:ℝ)+1)^2) :
    (∑ v : Fiber D.Fmod (.finite p), let u := fiberPlace D.Fmod v
      let N : ℝ := 2*D.ℓ*ramIdx D.Fmod u
      weight D.Fmod (.finite p) v * ((⌈N*diagonalThetaLoss D i p v/((i.val:ℝ)+1)^2⌉:ℤ)/N) * Real.log p) =
      (concreteVariantData D).logQAt p / (2*D.ℓ) := by
  rw [D.logQAt_eq_sum_qDeg,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  dsimp only
  let u := fiberPlace D.Fmod v
  by_cases hv : u ∈ D.VBad
  · rw [poleOrder_from_diagonalThetaLoss_wild D i p v hv (resolve v hv),(marked_moduliPole D hv).2.2]
    push_cast
    ring
  · rw [diagonalThetaLoss_unmarked D i p v hv]
    simp [InitialThetaData.qDeg,hv,u] at *

/-- At seven the three full-lattice orbit exponents can coincide at distinct
positive pole orders prime to seven. On the residue class 1 modulo 14, the
known marking and coprimality do resolve the final-label ambiguity. -/
theorem seven_label_collision_and_recovery :
    (∀ j : Fin 3, (2*((j.val+1)^2))/14 = (3*((j.val+1)^2))/14) ∧
    (∀ m t : ℕ, ¬ 7 ∣ m → 9*m/14 = 9*t → m = 14*t+1) := by
  constructor
  · decide
  · intro m t hm he
    omega

end
end MochizukiABC
