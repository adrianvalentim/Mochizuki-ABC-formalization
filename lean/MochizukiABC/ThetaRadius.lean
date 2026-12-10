import MochizukiABC.ThetaReadings
import MochizukiABC.RationalPoleRadical

/-! Construct a single archimedean factor radius using the two finite
theta evaluations. Each tensor packet scales by its number of factors.
Whether the resulting region fits inside (Ind3) is a separate inequality. -/
namespace MochizukiABC
open Iut Iut.Wall Iut.WallEquiv Iut.LocalTheory Iut.LocalConstruct Iut.LogLink NumberField
noncomputable section
variable (D : InitialThetaData.{0})

/-- Sum the two finite readings over their support, without giving the
observer the marked primes or the ramified shell support as inputs. -/
def finiteThetaTotals : ℝ × ℝ :=
  let read (p : Nat.Primes) :=
    let a := finiteThetaReading D ⟨0, by have h : 2 ≤ nC D := D.two_le_ellStar; omega⟩ p
    let b := finiteThetaReading D ⟨1, by have h : 2 ≤ nC D := D.two_le_ellStar; omega⟩ p
    ((3*a-2*b)/5,(4*a-b)/5)
  (∑ᶠ p : Nat.Primes, (read p).1, ∑ᶠ p : Nat.Primes, (read p).2)

theorem finiteThetaTotals_eq :
    finiteThetaTotals D = (D.qPilot.absLogQ, ∑ p ∈ shellPrimes D, primeShellMass D p) := by
  unfold finiteThetaTotals
  apply Prod.ext
  · simp only [(two_finiteThetaReadings D _).1]
    let T : Finset Nat.Primes := D.badChars.subtype Nat.Prime
    calc
      _ = ∑ p ∈ T, (concreteVariantData D).logQAt p / (2*D.ℓ) := by
        apply finsum_eq_sum_of_support_subset
        intro p hp
        by_contra hn
        apply hp
        have hn' : (p:ℕ) ∉ D.badChars := fun h => hn (Finset.mem_subtype.mpr h)
        exact (congrArg (· / (2*(D.ℓ:ℝ))) (logQAt_eq_zero D p hn')).trans (zero_div _)
      _ = _ := by
        rw [← Finset.sum_div,QPilotData.absLogQ]
        apply congrArg (· / (2*(D.ℓ:ℝ)))
        exact (Finset.sum_subtype_of_mem (concreteVariantData D).logQAt D.badChars_prime).trans
          ((concreteVariantData D).sum_logQAt (s := D.badChars) (fun w hw => Finset.mem_image_of_mem _ hw))
  · simp only [(two_finiteThetaReadings D _).2]
    exact finsum_eq_sum_of_support_subset _ fun p hp =>
      by_contra fun hn => hp (primeShellMass_eq_zero_outside D hn)

/-- The factor radius determined by the finite output data. π does not enter
its definition; π is the upper bound from the actual archimedean log-shell. -/
def finiteThetaRadius : ℝ :=
  Real.exp (4/((D.ℓ:ℝ)+5) * ((sFactor (nC D)-1)*(finiteThetaTotals D).1 -
    ((D.ℓ:ℝ)+1)/8*Real.log 2) - (finiteThetaTotals D).2)

private theorem radius_pos : 0 < finiteThetaRadius D := Real.exp_pos _

private theorem radius_balance :
    ((D.ℓ:ℝ)+5)/4*(Real.log (finiteThetaRadius D)+∑ p ∈ shellPrimes D, primeShellMass D p) +
      ((D.ℓ:ℝ)+1)/8*Real.log 2 = (sFactor (nC D)-1)*D.qPilot.absLogQ := by
  rw [finiteThetaRadius,Real.log_exp,finiteThetaTotals_eq]
  dsimp only
  field_simp
  ring

theorem finiteThetaRadius_le_pi_iff : finiteThetaRadius D ≤ Real.pi ↔ SSIneq D := by
  rw [← Real.log_le_log_iff (radius_pos D) Real.pi_pos,ssIneq_iff_primeShellMass,
    ← radius_balance D]
  have h : 0 < ((D.ℓ:ℝ)+5)/4 := by positivity
  constructor <;> intro he <;> nlinarith only [he,h]

/-- Replace the radius π of each archimedean tensor factor by r. A
packet with i+2 factors changes by (r/π)^(i+2); all finite components
are exactly those of the unscaled shell hull. -/
def factorRadiusRegion (r : ℝ) : Region D :=
  fun i => archScale D ((r/Real.pi)^(i.val+2)) (hullOf D (vcI D)) i

theorem factorRadiusRegion_finite (r : ℝ) (i : Fin (nC D)) (p : Nat.Primes) :
    (factorRadiusRegion D r i).region (.finite p) = (hullOf D (vcI D) i).region (.finite p) := rfl

theorem factorRadiusRegion_logVol {r : ℝ} (hr : 0 < r) :
    logVol D (factorRadiusRegion D r) =
      ((D.ℓ:ℝ)+5)/4*(Real.log r + ∑ p ∈ shellPrimes D, primeShellMass D p) +
      ((D.ℓ:ℝ)+1)/8*Real.log 2 := by
  let H := hullOf D (vcI D)
  have hi (i : Fin (nC D)) :
      (vol D.placeSect (nC D)).globalVol (factorRadiusRegion D r i) =
      (vol D.placeSect (nC D)).globalVol (H i) + ((i.val:ℝ)+2)*Real.log (r/Real.pi) := by
    have h := globalVol_archScale D.placeSect (nC D) (pow_pos (div_pos hr Real.pi_pos) (i.val+2))
      i (isAdelic_hullOf_vcI D i)
    change (vol D.placeSect (nC D)).globalVol (factorRadiusRegion D r i) = _ at h
    rw [h,Real.log_pow]
    push_cast
    rfl
  change (∑ i, (vol D.placeSect (nC D)).globalVol (factorRadiusRegion D r i)) / _ = _
  simp_rw [hi]
  rw [Finset.sum_add_distrib, add_div]
  change logVol D H + (∑ i : Fin (nC D), ((i.val:ℝ)+2)*Real.log (r/Real.pi))/(nC D:ℝ) = _
  rw [average_capsule_card_mul]
  change logVol D (hullOf D (vcI D)) + _ = _
  rw [hullVolume_eq_primeShellMass, Real.log_div hr.ne' Real.pi_ne_zero]
  ring

/-- There is exactly one positive factor radius that gives the required
pre-transport input volume with the prescribed finite components. -/
theorem factorRadius_eq_iff {r : ℝ} (hr : 0 < r) :
    logVol D (factorRadiusRegion D r) = (sFactor (nC D)-1)*D.qPilot.absLogQ ↔ r = finiteThetaRadius D := by
  rw [factorRadiusRegion_logVol D hr,← radius_balance D]
  have h : ((D.ℓ:ℝ)+5)/4 ≠ 0 := by positivity
  simp only [add_left_inj, mul_right_inj' h]
  exact ⟨fun he => Real.log_injOn_pos hr (radius_pos D) he, congrArg _⟩

/-- For a radius fitting inside the archimedean shell, these actual
holomorphic hulls form an allowed input to the modeled algorithm. -/
def finiteThetaRadiusInput (h : finiteThetaRadius D ≤ Real.pi) : Ind3 D :=
  let r := finiteThetaRadius D / Real.pi
  have hr : 0 < r := div_pos (radius_pos D) Real.pi_pos
  have hr1 : r ≤ 1 := (div_le_one Real.pi_pos).mpr h
  ⟨factorRadiusRegion D (finiteThetaRadius D),
    fun i => isAdelic_archScale D (pow_pos hr _) (isAdelic_hullOf_vcI D) i,
    fun i => archScale_hullOf_le D (isAdelic_vcI D) (pow_pos hr _)
      (pow_le_one₀ hr.le hr1) i⟩

theorem finiteThetaRadiusInput_hull_fixed (h : finiteThetaRadius D ≤ Real.pi)
    (i : Fin (nC D)) (v : RationalPlace) :
    (hullOf D (finiteThetaRadiusInput D h).1 i).region v =
      ((finiteThetaRadiusInput D h).1 i).region v := by
  apply (LocalTheory.hull D.placeSect (nC D)).system i v |>.hull_eq_self ((finiteThetaRadiusInput D h).2.1 i v)
  let t := (finiteThetaRadius D/Real.pi)^(i.val+2)
  have ht : 0 < t := pow_pos (div_pos (radius_pos D) Real.pi_pos) _
  have hf := archScale_hull_fixed D (isAdelic_vcI D) ht i v
  change ((Wall.archScale D t (hullOf D (vcI D))) i).region v ∈ _
  rw [← hf]
  exact ((LocalTheory.hull D.placeSect (nC D)).system i v).hull_mem_hullRegions
    (isAdelic_archScale D ht (isAdelic_hullOf_vcI D) i v)

theorem finiteThetaRadiusInput_transport (h : finiteThetaRadius D ≤ Real.pi)
    {L : LogThetaLattice D} (K : FullKummer L) (a b : ℤ × ℤ)
    {B : K.toLatticeKummer.model.alg.BPSA} (choice : K.toLatticeKummer.model.alg.Choice B a) :
    logVol D (K.transport a b (K.toLatticeKummer.model.alg.out choice (finiteThetaRadiusInput D h))) =
      D.qPilot.lhs := by
  rw [show logVol D (K.transport a b _) =
    logVol D (K.toLatticeKummer.model.transport a b _) from logVol_fullAct D _ _,logVol_transport_out]
  change -(sFactor (nC D)*D.qPilot.absLogQ) + logVol D (factorRadiusRegion D (finiteThetaRadius D)) = -_
  rw [(factorRadius_eq_iff D (radius_pos D)).2 rfl]
  ring

/-- Logarithms of positive real radicals of positive rationals. -/
private def radicalLogs : Submodule ℚ ℝ where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ ∃ q : ℚ, 0 < q ∧ (n:ℝ)*x = Real.log q}
  zero_mem' := ⟨1,by decide,1,by decide,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm,a,ha,hx⟩ ⟨n,hn,b,hb,hy⟩
    refine ⟨m*n,Nat.mul_pos hm hn,a^n*b^m,mul_pos (pow_pos ha _) (pow_pos hb _),?_⟩
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,Real.log_mul (pow_pos ha' _).ne' (pow_pos hb' _).ne',
      Real.log_pow,Real.log_pow,← hx,← hy,Nat.cast_mul]
    ring
  smul_mem' := by
    rintro c x ⟨m,hm,q,hq,hx⟩
    refine ⟨c.den*m,Nat.mul_pos c.den_pos hm,q^c.num,zpow_pos hq _,?_⟩
    have hc : (c.den:ℝ)*(c:ℝ) = c.num := by exact_mod_cast c.den_mul_eq_num
    rw [Rat.cast_zpow,Real.log_zpow,← hx,Nat.cast_mul,Rat.smul_def,← hc]
    ring

private theorem log_nat_mem (n : ℕ) (hn : 0 < n) : Real.log (n:ℝ) ∈ radicalLogs := by
  exact ⟨1,one_pos,n,by exact_mod_cast hn,by simp⟩

private theorem rat_mul_log_mem (r : ℚ) {x : ℝ} (hx : x ∈ radicalLogs) :
    (r:ℝ)*x ∈ radicalLogs := radicalLogs.smul_mem r hx

private theorem primeShellMass_mem (D : InitialThetaData.{0}) (p : Nat.Primes) :
    primeShellMass D p ∈ radicalLogs := by
  apply Submodule.sum_mem
  intro v _
  let w := sectPlace D.placeSect v
  obtain ⟨y,_,hy,_,hmax⟩ := exists_isGreatest_logShellRadius (K := D.Kt) (p := p)
    (residueChar_sectPlace D.placeSect v)
  obtain ⟨q,hq⟩ := ordp_rat w y hy
  have hr : logShellRadius w p = ((-q:ℚ):ℝ) := by rw [hmax,hq,Rat.cast_neg]
  let f : ℚ := (localDeg D.Fmod (fiberPlace D.Fmod v):ℚ) / Module.finrank ℚ D.Fmod
  have hf : weight D.Fmod (.finite p) v = (f:ℝ) := by simp [f,weight_finite_eq,placeWeight]
  change weight D.Fmod (.finite p) v * (logShellRadius w p * Real.log p) ∈ radicalLogs
  rw [hf,hr]
  exact rat_mul_log_mem f (rat_mul_log_mem (-q) (log_nat_mem p p.2.pos))

private theorem absLogQ_mem (D : InitialThetaData.{0}) : D.qPilot.absLogQ ∈ radicalLogs := by
  let T := D.badChars.subtype Nat.Prime
  have hQ : ∑ p ∈ T, (concreteVariantData D).logQAt p/(2*D.ℓ) = D.qPilot.absLogQ := by
    rw [← Finset.sum_div, Finset.sum_subtype_of_mem _ D.badChars_prime]
    exact congrArg (· / (2*(D.ℓ:ℝ))) ((concreteVariantData D).sum_logQAt (s := D.badChars) (fun w hw => Finset.mem_image_of_mem _ hw))
  rw [← hQ]
  apply Submodule.sum_mem
  intro p _
  rw [D.logQAt_eq_sect]
  have hden : (2:ℝ)*D.ℓ ≠ 0 := (mul_pos (by norm_num) D.ℓ_pos).ne'
  rw [show 2*(D.ℓ:ℝ)*Real.log p*(∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v *
     ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v)))/(2*D.ℓ) =
     (∑ v : Fiber D.Fmod (.finite p), weight D.Fmod _ v *
     ordp D.Kt (sectPlace D.placeSect v) (D.qroot (sectPlace D.placeSect v))) * Real.log p by field_simp [D.ℓ_pos.ne'] ]
  rw [Finset.sum_mul]
  apply Submodule.sum_mem
  intro v _
  let w := sectPlace D.placeSect v
  obtain ⟨q,hq⟩ := ordp_rat w (D.qroot w) (D.qroot_ne_zero w)
  let r : ℚ := (localDeg D.Fmod (fiberPlace D.Fmod v):ℚ) / Module.finrank ℚ D.Fmod
  have hr : weight D.Fmod (.finite p) v = (r:ℝ) := by simp [r,weight_finite_eq,placeWeight]
  rw [hr,hq,mul_assoc]
  exact rat_mul_log_mem r (rat_mul_log_mem q (log_nat_mem p p.2.pos))

/-- The uniquely specified factor radius is a positive real root of a
positive rational. This holds on both sides of the inclusion test. -/
theorem finiteThetaRadius_power_rational :
    ∃ n : ℕ, 0 < n ∧ ∃ q : ℚ, 0 < q ∧ finiteThetaRadius D ^ n = (q:ℝ) := by
  have hlog : Real.log (finiteThetaRadius D) ∈ radicalLogs := by
    rw [finiteThetaRadius,Real.log_exp,finiteThetaTotals_eq]
    let n : ℚ := nC D
    let l : ℚ := D.ℓ
    have hs : sFactor (nC D)-1 = (((n+1)*(2*n+1)/6-1:ℚ):ℝ) := by
      rw [sFactor_eq (nC_pos D)]; push_cast; rfl
    have h4 : 4/((D.ℓ:ℝ)+5) = ((4/(l+5):ℚ):ℝ) := by push_cast; rfl
    have h8 : ((D.ℓ:ℝ)+1)/8 = (((l+1)/8:ℚ):ℝ) := by push_cast; rfl
    rw [hs,h4,h8]
    exact radicalLogs.sub_mem (rat_mul_log_mem _ (radicalLogs.sub_mem
      (rat_mul_log_mem _ (absLogQ_mem D)) (rat_mul_log_mem _ (log_nat_mem 2 (by decide)))))
      (Submodule.sum_mem _ fun p _ => primeShellMass_mem D p)
  obtain ⟨n,hn,q,hq,he⟩ := hlog
  refine ⟨n,hn,q,hq,Real.log_injOn_pos (pow_pos (radius_pos D) _) (show 0 < (q:ℝ) by exact_mod_cast hq) ?_⟩
  rwa [Real.log_pow]

/-- The denominator criterion gives the radius bound without presupposing
Step (xi), uniformly in the marking and auxiliary prime. -/
theorem finiteThetaRadius_le_pi_of_odd_denominator {q : ℚ} (hj : D.E.j = algebraMap ℚ D.F q)
    (hq : q ≠ 0) (h1728 : q-1728 ≠ 0)
    (h : (∏ p ∈ q.den.primeFactors.erase 2, p^(q.den.factorization p)) ≤
      (∏ p ∈ q.den.primeFactors.erase 2, p)^6) : finiteThetaRadius D ≤ Real.pi :=
  (finiteThetaRadius_le_pi_iff D).2 ((simultaneousInputVolume_iff_ss D).1
    (recovery_of_odd_denominator_radical D hj hq h1728 h).2)

end
end MochizukiABC
