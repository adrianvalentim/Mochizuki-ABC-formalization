import MochizukiABC.ThetaRadius
import MochizukiABC.LabelFiberSum
import MochizukiABC.OrbitAsymptotic

/-! Invert the distribution of the calibrated all-label tensor hull without
matching a place of the moduli field across different tensor positions. -/

namespace MochizukiABC

open Iut Iut.Tripod Iut.LocalTheory Iut.LocalConstruct Iut.Wall Iut.WallEquiv NumberField
open scoped Classical Pointwise
noncomputable section
variable (D : InitialThetaData.{0})

/-- Difference between two actual component hull volumes on the same tuple:
the unscaled tensor shell and the theta hull after pooling every label. -/
def literalThetaLoss (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) : ℝ :=
  let C := tuple D.placeSect (.finite p) c
  (LocalConstruct.componentVol (.finite p) C (leastHull (.finite p) C (tensorLogShell p C)) -
    labelHullVolume D i (.finite p) c (InitialThetaData.litLabels _ i)) / Real.log p

theorem literalThetaLoss_eq_min (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) :
    ∃ l, literalThetaLoss D i p c = diagonalThetaLoss D i p (c l) ∧
      ∀ j, diagonalThetaLoss D i p (c l) ≤ diagonalThetaLoss D i p (c j) := by
  let f := fun l => labelOrbitShift D i p (c l)
  let d := InitialThetaData.distinguished (nC D) i
  have hn : (Finset.univ : Finset (InitialThetaData.Lab (nC D) i)).Nonempty := ⟨d,Finset.mem_univ _⟩
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_mem_eq_sup' hn f
  have hm (j) : f j ≤ f l := hl ▸ Finset.le_sup' f (Finset.mem_univ j)
  have he := congrArg (LocalConstruct.componentVol (.finite p) (tuple D.placeSect (.finite p) c))
    (allLabelHull_eq_singleton_of_max D i p c l hm)
  change labelHullVolume D i (.finite p) c (InitialThetaData.litLabels _ i) = labelHullVolume D i (.finite p) c {l} at he
  refine ⟨l, ?_, fun j => ?_⟩
  · unfold literalThetaLoss
    rw [he]
    exact mixedThetaLoss_eq_diagonal D i p c l
  · simp only [diagonalThetaLoss_eq_neg_shift,neg_le_neg_iff]
    exact hm j

/-- The integer loss is visible before taking degrees. The all-label tensor
hull equals exactly that rational prime power of the unscaled tensor hull,
including in split tensor algebras and at wildly ramified places. -/
theorem literalThetaHull_primePower_iff (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p)) (m : ℤ) :
    let C := tuple D.placeSect (.finite p) c
    let A := leastHull (.finite p) C (D.thetaFiniteOn _ i (InitialThetaData.litLabels _ i) p c)
    let B := leastHull (.finite p) C (tensorLogShell p C)
    A = ((primeUnit p C ^ m : (LocalConstruct.Tensor D.Kt (.finite p) C)ˣ) : LocalConstruct.Tensor D.Kt (.finite p) C) • B ↔
      literalThetaLoss D i p c = (m:ℝ) := by
  intro C A B
  let d := InitialThetaData.distinguished (nC D) i
  let W := fun j => finPart D.Kt (C j)
  have hc := tuple_isOver D.placeSect p c
  let u := primeUnit p C ^ m
  have hn : (Finset.univ : Finset (InitialThetaData.Lab (nC D) i)).Nonempty := ⟨d,Finset.mem_univ _⟩
  let f := fun j => labelOrbitShift D i p (c j)
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_mem_eq_sup' hn f
  have hmax (j) : f j ≤ f l := hl ▸ Finset.le_sup' f (Finset.mem_univ j)
  obtain ⟨a,ha,_,hA⟩ := singleton_hull_generator D i p c l
  have heA := (allLabelHull_eq_singleton_of_max D i p c l hmax).trans hA
  choose b hb hb0 hbmax _hbvol using fun j => exists_isGreatest_logShellRadius (hres hc j)
  have heB := leastHull_tensorLogShell_eq hc b hb0 hb hbmax
  let P := ((p:ℕ):completionAt D.Kt (W d))^m
  let z := Function.update b d (P*b d)
  have hz : ∀ j, z j ≠ 0 := update_ne_zero W b hb0 d _ (mul_ne_zero
    (zpow_ne_zero m (by exact_mod_cast p.2.ne_zero)) (hb0 d))
  let T := LocalConstruct.Tensor D.Kt (.finite p) C
  have hprod : (∏ j, incl p C j _ (hW hc j) (z j)) =
      (u:T)*(∏ j, incl p C j _ (hW hc j) (b j)) := by
    change (∏ j, incl p C j _ (hW hc j) (Function.update b d (P*b d) j)) = _
    rw [prod_incl_update, map_mul, incl_natCast_prime_zpow, prod_incl_eq_mul_erase W (hW hc) b d, mul_assoc]
  have hscaled : (u:T) • B = (∏ j, incl p C j _ (hW hc j) (z j)) • integral p C := by
    change (u:T) • leastHull _ C _ = _
    rw [heB,hprod,mul_smul]
    rfl
  have hp := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast p.2.one_lt)
  have heq : A = (u:T) • B ↔ LocalConstruct.componentVol (.finite p) C A =
      LocalConstruct.componentVol (.finite p) C ((u:T) • B) := by
    change A = (∏ j, incl p C j _ (hW hc j) (a j)) • integral p C at heA
    rw [heA,hscaled,componentVol_prod_incl_smul_integral hc W (hW hc) a ha,
      componentVol_prod_incl_smul_integral hc W (hW hc) z hz, mul_left_inj' hp.ne',neg_inj]
    exact ⟨fun h => le_antisymm ((pureIdeal_subset_iff hc W (hW hc) z a hz ha).mp h.ge)
      ((pureIdeal_subset_iff hc W (hW hc) a z ha hz).mp h.le),
      fun h => Set.Subset.antisymm ((pureIdeal_subset_iff hc W (hW hc) a z ha hz).mpr h.ge)
        ((pureIdeal_subset_iff hc W (hW hc) z a hz ha).mpr h.le)⟩
  have hB := leastHull_admissible (shell_admissible (K := D.Kt) p C)
  have hvol : LocalConstruct.componentVol (.finite p) C ((u:T) • B) =
      -(m:ℝ)*Real.log p + LocalConstruct.componentVol (.finite p) C B := by
    rw [LocalConstruct.componentVol_units_smul u.isUnit (LocalConstruct.admissible_haar_pos hB)
      (LocalConstruct.admissible_haar_lt_top hB)]
    congr 1
    change LocalConstruct.componentVol (.finite p) C ((u:T) • integral p C) = _
    rw [LocalConstruct.componentVol_units_smul_integral, show u = primeUnit p C ^ m from rfl, log_unitModulus_zpow, log_unitModulus_primeUnit hc]
    have hd : (0:ℝ) < Module.finrank ℚ_[p] T := by exact_mod_cast finrank_tensor_finite_pos p hc
    change (m:ℝ)*(-(Module.finrank ℚ_[p] T:ℝ)*Real.log p)/(Module.finrank ℚ_[p] T:ℝ) = _
    rw [div_eq_iff hd.ne']
    ring
  rw [heq,hvol]
  change _ ↔ (LocalConstruct.componentVol (.finite p) C B - LocalConstruct.componentVol (.finite p) C A) / Real.log p = m
  rw [div_eq_iff hp.ne']
  constructor <;> intro h <;> linarith

/-- Test an integral prime-power scaling in an additive group. A negative
exponent interchanges the two sets, so both tests use only repeated addition. -/
def additivePrimeScale {G : Type*} [AddCommGroup G] (p : ℕ) (m : ℤ) (A B : Set G) : Prop :=
  match m with
  | .ofNat n => A = (fun x : G => p^n • x) '' B
  | .negSucc n => B = (fun x : G => p^(n+1) • x) '' A

/-- Any additive identification of a pair of packet hulls preserves their
reading. The target needs neither a multiplication nor a Haar measure. -/
theorem literalThetaHull_additive_test (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))
    {G : Type*} [AddCommGroup G]
    (F : LocalConstruct.Tensor D.Kt (.finite p) (tuple D.placeSect (.finite p) c) ≃+ G) (m : ℤ) :
    let C := tuple D.placeSect (.finite p) c
    let A := leastHull (.finite p) C (D.thetaFiniteOn _ i (InitialThetaData.litLabels _ i) p c)
    let B := leastHull (.finite p) C (tensorLogShell p C)
    additivePrimeScale (p:ℕ) m (F '' A) (F '' B) ↔ literalThetaLoss D i p c = m := by
  intro C A B
  let T := LocalConstruct.Tensor D.Kt (.finite p) C
  let u := primeUnit p C
  have image_pow (n : ℕ) (S : Set T) :
      (fun y : G => (p:ℕ)^n • y) '' (F '' S) = F '' ((u ^ n) • S) := by
    change _ = F '' ((fun x : T => (((u ^ n):Tˣ):T)*x) '' S)
    rw [Set.image_image,Set.image_image]
    exact Set.image_congr fun x _ => by
      rw [← map_nsmul, nsmul_eq_mul, Nat.cast_pow, Units.val_pow_eq_pow_val, val_primeUnit]
  have he : A = (u ^ m) • B ↔ literalThetaLoss D i p c = m :=
    literalThetaHull_primePower_iff D i p c m
  rw [← he]
  cases m with
  | ofNat n =>
    rw [additivePrimeScale, image_pow,F.injective.image_injective.eq_iff]
    rfl
  | negSucc n =>
    rw [additivePrimeScale, image_pow,F.injective.image_injective.eq_iff,zpow_negSucc,eq_inv_smul_iff]
    exact eq_comm

/-- An observer given only the transported pair can characterize the
integer exponent uniquely in the additive group, even if it is negative. -/
theorem existsUnique_literalThetaHull_scale (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p))
    {G : Type*} [AddCommGroup G]
    (F : LocalConstruct.Tensor D.Kt (.finite p) (tuple D.placeSect (.finite p) c) ≃+ G) :
    let C := tuple D.placeSect (.finite p) c
    let A := leastHull (.finite p) C (D.thetaFiniteOn _ i (InitialThetaData.litLabels _ i) p c)
    let B := leastHull (.finite p) C (tensorLogShell p C)
    ∃! m : ℤ, additivePrimeScale (p:ℕ) m (F '' A) (F '' B) := by
  intro C A B
  obtain ⟨l,hl,_⟩ := literalThetaLoss_eq_min D i p c
  obtain ⟨m,hm,_⟩ := diagonalThetaLoss_orbit D i p (c l)
  have he := hl.trans hm
  refine ⟨m,(literalThetaHull_additive_test D i p c F m).2 he,?_⟩
  intro n hn
  exact_mod_cast ((literalThetaHull_additive_test D i p c F n).1 hn).symm.trans he

/-- Mass above a threshold in the weighted histogram of calibrated tuples.
The observer can discard all tuple and place names after assigning weights. -/
def literalThetaTail (i : Fin (nC D)) (p : Nat.Primes) (T t : ℕ) : ℝ :=
  ∑ c : InitialThetaData.Lab (nC D) i → Fiber D.Fmod (.finite p),
    if t < ⌈2*(D.ℓ:ℝ)*T*literalThetaLoss D i p c/((i.val:ℝ)+1)^2⌉₊
    then tupleWeight (.finite p) c else 0

/-- The unique nonnegative root of the observed tuple tail is the mass of
individual places above that same threshold on the common grid. -/
theorem literalThetaTail_root (i : Fin (nC D)) (p : Nat.Primes) (T t : ℕ) :
    (literalThetaTail D i p T t) ^ (((i.val+2:ℕ):ℝ)⁻¹) =
      ∑ v : Fiber D.Fmod (.finite p), if t < ⌈2*(D.ℓ:ℝ)*T*diagonalThetaLoss D i p v/((i.val:ℝ)+1)^2⌉₊
        then weight D.Fmod (.finite p) v else 0 := by
  let g (y : ℝ) := ⌈2*(D.ℓ:ℝ)*T*y/((i.val:ℝ)+1)^2⌉₊
  have hg : Monotone g := fun _ _ h => Nat.ceil_mono <| by gcongr
  let P := fun v => t < g (diagonalThetaLoss D i p v)
  let w := weight D.Fmod (.finite p)
  have ht : literalThetaTail D i p T t = (∑ v, if P v then w v else 0)^(i.val+2) := by
    have h := tuple_event_mass (L := InitialThetaData.Lab (nC D) i) w P
    rw [LocalTheory.card_labelType] at h
    refine Eq.trans ?_ (h.trans ?_)
    swap
    · congr 1
      exact Finset.sum_congr rfl fun v _ => by by_cases hv : P v <;> simp [hv]
    unfold literalThetaTail
    apply Finset.sum_congr rfl
    intro c _
    obtain ⟨l,he,hm⟩ := literalThetaLoss_eq_min D i p c
    have iff : t < g (literalThetaLoss D i p c) ↔ ∀ j, P (c j) := by
      rw [he]
      exact ⟨fun ht j => ht.trans_le (hg (hm j)),fun h => h l⟩
    change (if t < g (literalThetaLoss D i p c) then _ else _) = _
    simp only [iff,tupleWeight,w]
  rw [ht]
  apply Real.pow_rpow_inv_natCast _ (by omega)
  exact Finset.sum_nonneg fun v _ => by split_ifs <;> first | exact (weight_pos _ _ _).le | exact le_rfl

private theorem sum_tail_masses {V : Type*} [Fintype V] (w : V → ℝ) (n : V → ℕ) :
    (∑ᶠ t : ℕ, ∑ v, if t < n v then w v else 0) = ∑ v, (n v:ℝ)*w v := by
  let B := Finset.univ.sup n
  have hB (v) : n v ≤ B := Finset.le_sup (Finset.mem_univ v)
  trans ∑ t ∈ Finset.range B, ∑ v, if t < n v then w v else 0
  · apply finsum_eq_sum_of_support_subset
    intro t ht
    by_contra hn
    have hBt : B ≤ t := Nat.le_of_not_gt fun h => hn (Finset.mem_range.mpr h)
    exact ht (Finset.sum_eq_zero fun v _ => if_neg (not_lt_of_ge ((hB v).trans hBt)))
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    calc
      _ = ∑ t ∈ Finset.range (n v), (if t < n v then w v else 0) := by
        symm
        exact Finset.sum_subset (Finset.range_mono (hB v)) fun t _ ht => if_neg fun h => ht (Finset.mem_range.mpr h)
      _ = ∑ _t ∈ Finset.range (n v), w v :=
        Finset.sum_congr rfl fun t ht => if_pos (Finset.mem_range.mp ht)
      _ = _ := by simp [nsmul_eq_mul]

/-- One capsule recovers the total marked contribution from its weighted
all-label histogram, without identifying a diagonal or a distinguished
factor. Only the prime, the common grid and the capsule index enter the
left-hand side in addition to the paired hull measurements and weights. -/
theorem markedReading_from_literalThetaTail (i : Fin (nC D)) (p : Nat.Primes)
    (T : ℕ) (hT : 0 < T)
    (hd : ∀ v : Fiber D.Fmod (.finite p), ramIdx D.Fmod (fiberPlace D.Fmod v) ∣ T)
    (resolve : ∀ v : Fiber D.Fmod (.finite p), fiberPlace D.Fmod v ∈ D.VBad →
      let e := ramIdx D.Kt (sectPlace D.placeSect v)
      2*(D.ℓ:ℝ)*T*(1+logLatticeA p e+logLatticeB p e) ≤ ((i.val:ℝ)+1)^2) :
    (∑ᶠ t : ℕ, literalThetaTail D i p T t ^ (((i.val+2:ℕ):ℝ)⁻¹)) * Real.log p / (2*D.ℓ*T) =
      (concreteVariantData D).logQAt p / (2*D.ℓ) := by
  simp_rw [literalThetaTail_root]
  rw [sum_tail_masses,Finset.sum_mul,Finset.sum_div,D.logQAt_eq_sum_qDeg,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [normalizedOrder_from_thetaGrid D i p v hT (hd v) (resolve v)]
  field_simp [(show (T:ℝ) ≠ 0 by exact_mod_cast hT.ne'), D.ℓ_pos.ne']

/-- Totals calculated from one all-label capsule at each prime. The maximum
moduli degree sets a common order grid without distinguishing the places. -/
def histogramTotals (i : Fin (nC D)) (d : ℕ) : ℝ × ℝ :=
  ((∑ᶠ p : Nat.Primes, (∑ᶠ t : ℕ, literalThetaTail D i p d.factorial t ^ (((i.val+2:ℕ):ℝ)⁻¹)) *
        Real.log p / (2*D.ℓ*d.factorial)),
      (∑ᶠ p : Nat.Primes, hullPacket D i (.finite p) / ((i.val:ℝ)+2)))

/-- The two totals used to construct the archimedean factor radius follow
from one all-label capsule over each prime. The field degree supplies the
common grid. Only the weighted distribution of paired hulls and the mean
volume of the unscaled shell are used from the packet. -/
theorem finiteThetaTotals_from_literalThetaTail (i : Fin (nC D)) {d : ℕ}
    (hd : Module.finrank ℚ D.Fmod ≤ d)
    (resolve : ∀ (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)), fiberPlace D.Fmod v ∈ D.VBad →
      let e := ramIdx D.Kt (sectPlace D.placeSect v)
      2*(D.ℓ:ℝ)*d.factorial*(1+logLatticeA p e+logLatticeB p e) ≤ ((i.val:ℝ)+1)^2) :
    histogramTotals D i d = finiteThetaTotals D := by
  have hdiv (p : Nat.Primes) (v : Fiber D.Fmod (.finite p)) :=
    Nat.dvd_factorial (ramIdx_pos' (fiberPlace D.Fmod v)) ((ramIdx_le_finrank _).trans hd)
  unfold histogramTotals finiteThetaTotals
  apply Prod.ext
  · apply finsum_congr
    intro p
    exact (markedReading_from_literalThetaTail D i p _ (Nat.factorial_pos _) (hdiv p) (resolve p)).trans
      (two_finiteThetaReadings D p).1.symm
  · apply finsum_congr
    intro p
    rw [hullPacket_eq_card_mul_primeShellMass, mul_div_cancel_left₀ _ (by positivity)]
    exact (two_finiteThetaReadings D p).2.symm

/-- At every sufficiently high bounded-degree point, every selection in
the IUT IV window giving admissible initial data resolves the common grid
in its last capsule, simultaneously at all primes. -/
theorem lastHistogram_selected (d : ℕ) :
    ∃ H : ℝ, ∀ x ∈ ptLE d, H < tripodProviders.h x → ∀ (ℓ : ℕ)
      (s : Corollary22Inputs.PrimeSelection (tripodProviders.localData x) (deltaBound d) ℓ)
      (h7 : 7 ≤ ℓ) (hsl hP2 hP5 hcore),
      let D := thetaDataOf tripodProviders x s.prime h7 hsl hP2 hP5 hcore
      let i : Fin (nC D) := ⟨nC D-1, Nat.sub_lt (nC_pos D) one_pos⟩
      histogramTotals D i d = (D.qPilot.absLogQ, ∑ p ∈ shellPrimes D, primeShellMass D p) := by
  let N := max d.factorial (552960*d)
  have hN0 : 0 < N := (Nat.factorial_pos d).trans_le (le_max_left _ _)
  obtain ⟨L,hL⟩ := logarithmic_factor_eventually hN0 (by norm_num : (0:ℝ) < 1/128)
  refine ⟨L^2,fun x hx hh ℓ s h7 hsl hP2 hP5 hcore => ?_⟩
  let P := tripodProviders
  let D := thetaDataOf P x s.prime h7 hsl hP2 hP5 hcore
  let i : Fin (nC D) := ⟨nC D-1, Nat.sub_lt (nC_pos D) one_pos⟩
  have hdeg : Module.finrank ℚ D.F ≤ N :=
    (deg_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)
      (torsionDegreeBound_three' x) (torsionDegreeBound_five' x)).trans
      ((Nat.mul_le_mul_left _ hx).trans (le_max_right _ _))
  have hd := (dmod_le x (P.torsionFinite3 x.1) (P.torsionFinite5 x.1)).trans hx
  apply Eq.trans (finiteThetaTotals_from_literalThetaTail D i hd ?_) (finiteThetaTotals_eq D)
  intro p v _
  let e := ramIdx D.Kt (sectPlace D.placeSect v)
  let C := 7+2*Real.log N+8*Real.log ℓ
  have hlocal := localShellWidth_mul_log_le D hdeg p (sectPlace D.placeSect v)
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.2.one_lt)
  have hw : 1+logLatticeA p e+logLatticeB p e ≤ C := by
    rw [add_assoc, ← mul_le_mul_iff_left₀ hp, mul_comm C]
    exact hlocal
  have hcoef := hL ℓ ((le_abs_self L).trans ((Real.abs_le_sqrt hh.le).trans s.lower))
  have hwidth : (d.factorial:ℝ)*(1+logLatticeA p e+logLatticeB p e) ≤ N*C :=
    (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left d.factorial (552960*d))
        (show 0 ≤ C by dsimp [C]; positivity [Real.log_natCast_nonneg]))
  have hi : (i.val:ℝ)+1 = nC D := by exact_mod_cast Nat.sub_add_cancel (nC_pos D)
  have hn : 2*(nC D:ℝ)+1 = ℓ := by
    exact_mod_cast (Theorem110Invariants.two_mul_lstar_add_one (X := concreteVariantData D))
  have h7r : (7:ℝ) ≤ ℓ := by exact_mod_cast h7
  change 2*(ℓ:ℝ)*d.factorial*(1+logLatticeA p e+logLatticeB p e) ≤ ((i.val:ℝ)+1)^2
  rw [hi,mul_assoc]
  calc
    _ ≤ 2*(ℓ:ℝ)*((1/128)*((ℓ:ℝ)+9)) := mul_le_mul_of_nonneg_left (hwidth.trans hcoef) (by positivity)
    _ ≤ _ := by
      rw [show (nC D:ℝ) = ((ℓ:ℝ)-1)/2 by linarith only [hn]]
      nlinarith only [h7r, mul_nonneg (sub_nonneg.mpr h7r) (show 0 ≤ (ℓ:ℝ) by positivity)]

end
end MochizukiABC
