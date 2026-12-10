import MochizukiABC.CanonicalInput
import MochizukiABC.PacketDivisor
import Iut.Frobenioid.GlobalNonRlf

namespace MochizukiABC

open Iut Iut.Wall Iut.Frobenioid NumberField

noncomputable section

/-- Any arithmetic divisor with rational finite coefficients comes from an
arithmetic divisor with integral finite part after one positive tensor power.
The infinite coefficients in both types of divisor are real. -/
theorem exists_integral_multiple_of_rational_finite {K : Type*} [Field K] [NumberField K]
    (X : ArithDiv K) (h : ∀ w : FinitePlace K, ∃ q : ℚ, X.1 w = (q : ℝ)) :
    ∃ n : ℕ, 0 < n ∧ ∃ Z : ArithDivZ K, castDiv K Z = n • X := by
  classical
  choose r hr using h
  let n := X.1.support.lcm fun w => (r w).den
  have hn : 0 < n := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun w _ => (r w).den_nz)
  have hint (w : FinitePlace K) : ∃ z : ℤ, (n : ℝ) * X.1 w = z := by
    by_cases hw : w ∈ X.1.support
    · obtain ⟨k,hk⟩ := (Finset.dvd_lcm hw : (r w).den ∣ n)
      change n = (r w).den * k at hk
      have heq : ((r w).den : ℝ) * (r w : ℝ) = (r w).num := by exact_mod_cast (r w).den_mul_eq_num
      refine ⟨k * (r w).num, ?_⟩
      rw [hk, hr w, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← heq]
      ring
    · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp hw]⟩
  let Z : ArithDivZ K :=
    (X.1.mapRange (fun x => ⌊(n : ℝ)*x⌋) (by simp), n • X.2)
  refine ⟨n,hn,Z,Prod.ext (Finsupp.ext fun w => ?_) rfl⟩
  obtain ⟨z,hz⟩ := hint w
  change (⌊(n : ℝ) * X.1 w⌋ : ℝ) = n • X.1 w
  simp [nsmul_eq_mul,hz]

/-- The normalized order of a nonzero local scalar is rational. -/
theorem ordp_rat {K : Type*} [Field K] [NumberField K] (w : FinitePlace K)
    (z : completionAt K w) (hz : z ≠ 0) :
    ∃ r : ℚ, ordp K w z = (r : ℝ) := by
  let p := residueChar w
  haveI : Fact p.Prime := ⟨residueChar_prime w⟩
  obtain ⟨m,hm,_⟩ := LocalConstruct.exists_pow_eq_zpow_mul (p := p) (w := w) rfl hz (dvd_refl _)
  refine ⟨(m : ℚ) / ramIdx K w, ?_⟩
  push_cast
  apply (eq_div_iff (by exact_mod_cast (ramIdx_pos' w).ne')).mpr
  simpa only [mul_comm] using hm.symm

/-- Every finite tuple has rational product weight. -/
theorem tupleWeight_rat {K : Type*} [Field K] [NumberField K] {ι : Type} [Fintype ι]
    (p : Nat.Primes) (c : ι → LocalTheory.Fiber K (.finite p)) :
    ∃ r : ℚ, LocalTheory.tupleWeight (.finite p) c = (r : ℝ) := by
  refine ⟨∏ j, (localDeg K (LocalTheory.fiberPlace K (c j)) : ℚ) / Module.finrank ℚ K, ?_⟩
  simp [LocalTheory.tupleWeight, LocalTheory.weight_finite_eq, placeWeight]

variable (D : InitialThetaData.{0}) (l : ∀ i : Fin (nC D), InitialThetaData.Lab (nC D) i)

/-- Each designated finite hull summand has log-volume a rational multiple of log p. -/
theorem thetaComponent_hull_rat (i : Fin (nC D)) (p : Nat.Primes)
    (c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p)) :
    ∃ r : ℚ, LocalTheory.componentVol D.Kt (.finite p) (LocalTheory.tuple D.placeSect (.finite p) c)
      (LocalTheory.proj D.placeSect (.finite p) c ((hullOf D (thetaImage D l) i).region (.finite p))) =
      (r : ℝ) * Real.log p := by
  let C := LocalTheory.tuple D.placeSect (.finite p) c
  have hc := LocalTheory.tuple_isOver D.placeSect p c
  rw [theta_component D i p c l]
  obtain ⟨y,hy,_,hull⟩ := orbitPacket_hull_generator C hc _ (inputFactors_ne_zero D i p c _ _)
  rw [hull]
  have hvol := LocalConstruct.componentVol_prod_incl_smul_integral hc _ (LocalConstruct.hW hc) y hy
  choose r hr using fun j => ordp_rat _ (y j) (hy j)
  dsimp only [C] at hr
  refine ⟨-(∑ j, r j), hvol.trans ?_⟩
  simp only [hr, Rat.cast_neg, Rat.cast_sum]

/-- The weighted finite packet in each designated capsule has rational
coefficient on log p. -/
theorem capsule_hull_thetaImage_rat (i : Fin (nC D)) (p : Nat.Primes) :
    ∃ q : ℚ, capsulePacketVolumes D (hullOf D (thetaImage D l)) i (.finite p) =
      (q : ℝ) * Real.log p := by
  choose r hr using thetaComponent_hull_rat D l i p
  choose b hb using fun c : InitialThetaData.Lab (nC D) i → LocalTheory.Fiber D.Fmod (.finite p) =>
    tupleWeight_rat p c
  refine ⟨∑ c, b c * r c, ?_⟩
  rw [capsulePacketVolumes_apply, LocalTheory.packetVol_eq, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hb c, Rat.cast_mul, mul_assoc, ← hr c]

/-- The genuine finite packet mean is a rational multiple of log p. The
denominators come from the ramification indices, the tuple weights and the
procession average. -/
theorem packetMean_hull_thetaImage_rat (p : Nat.Primes) :
    ∃ r : ℚ, packetMean D (hullOf D (thetaImage D l)) (.finite p) = (r : ℝ) * Real.log p := by
  classical
  let U := hullOf D (thetaImage D l)
  choose b hb using fun i => capsule_hull_thetaImage_rat D l i p
  refine ⟨(∑ i, b i) / nC D, ?_⟩
  change (∑ i, capsulePacketVolumes D U i (.finite p)) / _ = _
  simp only [U, hb, ← Finset.sum_mul, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast]
  ring

/-- All finite coefficients of the pulled-back hull divisor are rational. -/
theorem packetDivisor_hull_thetaImage_rat (w : FinitePlace D.Kt) :
    ∃ r : ℚ, (packetDivisor D (hullOf D (thetaImage D l))).1 w = (r : ℝ) := by
  let p : Nat.Primes := ⟨residueChar w, residueChar_prime w⟩
  obtain ⟨r,hr⟩ := packetMean_hull_thetaImage_rat D l p
  refine ⟨-r * ramIdx D.Kt w, ?_⟩
  rw [packetDivisor_finite, hr]
  have hp : Real.log (p : ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  change -(r * Real.log (p : ℕ)) * (_ / Real.log (p : ℕ)) = _
  push_cast
  field_simp

/-- One positive tensor power of the actual hull divisor is the realification
of a divisor with integral finite part, simultaneously at every finite place. -/
theorem packetDivisor_hull_thetaImage_clear_denominators :
    ∃ n : ℕ, 0 < n ∧ ∃ Z : ArithDivZ D.Kt, castDiv D.Kt Z = n • packetDivisor D (hullOf D (thetaImage D l)) :=
  exists_integral_multiple_of_rational_finite _ (packetDivisor_hull_thetaImage_rat D l)

/-- The hull divisor is pulled back from a single finitely supported rational
profile on rational primes and a constant metric at infinity. -/
theorem exists_packetDivisor_rational_profile :
    ∃ c : Nat.Primes →₀ ℚ,
      (∀ w : FinitePlace D.Kt, (packetDivisor D (hullOf D (thetaImage D l))).1 w =
        (ramIdx D.Kt w : ℝ) * (c ⟨residueChar w, residueChar_prime w⟩ : ℝ)) ∧
      ∀ v : InfinitePlace D.Kt, (packetDivisor D (hullOf D (thetaImage D l))).2 v =
        -packetMean D (hullOf D (thetaImage D l)) .infinite := by
  classical
  let U := hullOf D (thetaImage D l)
  choose r hr using packetMean_hull_thetaImage_rat D l
  let m : RationalPlace →₀ ℝ := ∑ i, capsulePacketVolumes D U i
  have hf : (Function.support r).Finite := by
    apply (m.hasFiniteSupport.preimage (f := RationalPlace.finite)
      (show Function.Injective RationalPlace.finite from fun _ _ h => RationalPlace.finite.inj h).injOn).subset
    intro p hp
    change m (.finite p) ≠ 0
    intro he
    have hsum : (∑ i, capsulePacketVolumes D U i (.finite p)) = 0 := by
      simpa only [m,Finsupp.finsetSum_apply] using he
    have hmean : packetMean D U (.finite p) = 0 := by simp only [packetMean,hsum,zero_div]
    have hn : Real.log (p : ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
    have hz := (mul_eq_zero.mp ((hr p).symm.trans hmean)).resolve_right hn
    exact hp (by exact_mod_cast hz)
  let c := -(Finsupp.ofSupportFinite r hf)
  refine ⟨c,fun w => ?_, packetDivisor_infinite D U⟩
  let p : Nat.Primes := ⟨residueChar w, residueChar_prime w⟩
  have hn : Real.log (p : ℕ) ≠ 0 := (Real.log_pos (by exact_mod_cast p.2.one_lt)).ne'
  rw [packetDivisor_finite,hr p]
  change -(r p * Real.log (p : ℕ)) * (_ / Real.log (p : ℕ)) = _ * ((-(r p) : ℚ) : ℝ)
  push_cast
  field_simp

end
end MochizukiABC
