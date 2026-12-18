import Unification.HilbertHydrodynamics.PhaseGeometry
import Unification.HilbertHydrodynamics.PrimeFlow
import Unification.AlignmentArrow

/-!
Free prime clocks, phase attraction and reusable records have different
hypotheses. We test exact reunion modulo a common phase, then account for
work when a collective potential is coupled to prime occupations. The
potential, register and bath are specified parts of the model.
-/

noncomputable section
namespace HilbertSpine.Encounter

open Unification Unification.Primes Unification.PrimePhaseCycles
open Unification.AlignmentArrow Unification.RecordPrice Unification.Landauer

/-- Three distinct freely rotating prime clocks initially in phase cannot
all meet again at nonzero time, even away from their initial phase.
The two integer turn counts are relative to the third clock. -/
theorem no_three_clock_reunion {p q r : Nat.Primes}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {t : ℝ} (ht : t ≠ 0) :
    ¬ ∃ a b : ℤ, t * (modeEnergy p - modeEnergy r) = 2 * Real.pi * a ∧
      t * (modeEnergy q - modeEnergy r) = 2 * Real.pi * b := by
  classical
  rintro ⟨a, b, ha, hb⟩
  have hz : (b : ℝ) * modeEnergy p + -(a : ℝ) * modeEnergy q +
      ((a : ℝ) - b) * modeEnergy r = 0 := by
    refine (mul_eq_zero.mp (show t * ((b : ℝ) * modeEnergy p + -(a : ℝ) * modeEnergy q +
      ((a : ℝ) - b) * modeEnergy r) = 0 from ?_)).resolve_left ht
    linear_combination (b : ℝ) * ha - (a : ℝ) * hb
  have hli := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr modeEnergy_linearIndependent
  let c (s : Nat.Primes) : ℤ := if s = p then b else if s = q then -a else a-b
  have hsum : ∑ s ∈ ({p,q,r} : Finset Nat.Primes), c s • modeEnergy s = 0 := by
    simpa [c, hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm, zsmul_eq_mul, add_assoc] using hz
  have hb0 := linearIndependent_iff'.mp hli {p,q,r} c hsum p (by simp)
  have hzero : b = 0 := by simpa [c] using hb0
  have hsame : modeEnergy q = modeEnergy r := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show t * (modeEnergy q - modeEnergy r) = 0 by
      simpa [hzero] using hb)).resolve_left ht
  exact hqr (modeEnergy_linearIndependent.injective hsame)

variable {N : ℕ}

/-- Work supplied from outside a step, under a stated first-law model.
The only tracked stores are prime occupations and the coherence potential.
Positive Q denotes energy passed to the environment. -/
def work (K : ℝ) (a b : PrimeSpace) (x y : Fin N → ℝ) (Q : ℝ) : ℝ :=
  gasEnergy b - gasEnergy a + (kuramotoPotential K y - kuramotoPotential K x) + Q

/-- A closed change at fixed coherence and zero heat cannot transfer even
one prime occupation. The occupation numbers are nonnegative integers. -/
theorem closed_rigidity (hN : 1 ≤ N) {K : ℝ} {a b : PrimeSpace} {x y : Fin N → ℝ}
    (hs : orderParamSq x = orderParamSq y) (hw : work K a b x y 0 = 0) : a = b := by
  apply gasEnergy_injective
  rw [work, kuramotoPotential_eq_orderParamSq hN, kuramotoPotential_eq_orderParamSq hN,
    hs] at hw
  linarith

/-- With zero external work the potential drop must pay exactly the
difference between two single-excitation energies plus the outgoing heat.
This is a compatibility test, with no transition rate assumed. -/
theorem one_quantum (hN : 1 ≤ N) (K : ℝ) (p q : Nat.Primes) (x y : Fin N → ℝ) (Q : ℝ) :
    work K (Finsupp.single p 1) (Finsupp.single q 1) x y Q = 0 ↔
      K * N / 2 * (orderParamSq y - orderParamSq x) = PrimeFlow.rate (PrimeFlow.primeWave q) -
        PrimeFlow.rate (PrimeFlow.primeWave p) + Q := by
  rw [PrimeFlow.rate_prime, PrimeFlow.rate_prime, work, gasEnergy_single, gasEnergy_single, kuramotoPotential_eq_orderParamSq hN,
    kuramotoPotential_eq_orderParamSq hN]
  push_cast
  constructor <;> intro h <;> linarith

/-- Leaving a more coherent configuration costs positive work if the
occupation store does not decrease and there is no compensating heat input. -/
theorem departure_cost (hN : 1 ≤ N) {K : ℝ} (hK : 0 < K) {a b : PrimeSpace}
    (ha : gasEnergy a ≤ gasEnergy b) {x y : Fin N → ℝ}
    (hs : orderParamSq y < orderParamSq x) {Q : ℝ} (hQ : 0 ≤ Q) :
    0 < work K a b x y Q := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp := mul_pos (div_pos (mul_pos hK hn) (by norm_num : (0 : ℝ) < 2)) (sub_pos.mpr hs)
  rw [work, kuramotoPotential_eq_orderParamSq hN, kuramotoPotential_eq_orderParamSq hN]
  linarith

/-- The conservative contribution cancels exactly on the reversed step. -/
theorem round_trip (K : ℝ) (a b : PrimeSpace) (x y : Fin N → ℝ) (Q R : ℝ) :
    work K a b x y Q + work K b a y x R = Q + R := by
  unfold work
  ring

/-- With reusable finite memory and unbiased resets, the cyclic work
includes at least the registrar's erasure budget. The other leg is
assumed lossless. Charging the first copy itself is unnecessary. -/
theorem registered_cycle (K : ℝ) (a b : PrimeSpace) (x y : Fin N → ℝ)
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell] {bath : ThermalBath}
    (R : FiniteRegistrarRun Cell bath) (hc : R.IsSteadyCycle) (hu : R.UniformCellReset) :
    (SteadyRegistrar.writes R.ops : ℝ) * (bath.kT * Real.log 2) ≤
      work K a b x y 0 + work K b a y x R.totalHeat := by
  rw [round_trip, zero_add, ← R.resets_eq_writes_of_steadyCycle hc]
  exact R.totalHeat_ge_resets_mul_landauer hu

/-- No joint entropy increase or heat release is required in the ideal
copy model with an initially blank target. Its two outputs agree. -/
theorem blank_copy (bath : ThermalBath) (p : ProbDist Bool) (blank : Bool) :
    let C := idealBitCopy bath p blank
    C.final = ProbDist.copyDist p ∧ C.heat = 0 ∧
      shannonEntropy C.final = shannonEntropy C.initial := by
  refine ⟨rfl, rfl, ?_⟩
  exact (shannonEntropy_copyDist p).trans (shannonEntropy_prod_pointMass p blank).symm

/-- Unit inertia and a relative cosine potential. Unlike the step account,
this model includes kinetic energy. -/
def pairEnergy (K δ v : ℝ) := v ^ 2 / 2 + K * (1 - Real.cos δ)

/-- Under the stated driven, damped relative-angle law the work rate
minus the stored energy rate is exactly the damping power. -/
theorem pair_power {δ v : ℝ → ℝ} {K γ τ t : ℝ}
    (hv : HasDerivAt δ (v t) t)
    (ha : HasDerivAt v (τ - γ * v t - K * Real.sin (δ t)) t) :
    HasDerivAt (fun s => pairEnergy K (δ s) (v s))
      (τ * v t - γ * v t ^ 2) t := by
  unfold pairEnergy
  convert ((ha.pow 2).div_const 2).add ((hv.cos.const_sub 1).const_mul K) using 1
  ring

/-- At equal phases there is no restoring torque. Nonzero relative speed
can carry an unforced, lossless pair out of the well at constant energy. -/
theorem lossless_crossing {δ v : ℝ → ℝ} {K t : ℝ}
    (hv : HasDerivAt δ (v t) t) (ha : HasDerivAt v (-K * Real.sin (δ t)) t)
    (hs : δ t = 0) (hm : 0 < v t) :
    0 < deriv δ t ∧ deriv v t = 0 ∧
      HasDerivAt (fun s => pairEnergy K (δ s) (v s)) 0 t := by
  refine ⟨by rw [hv.deriv]; exact hm, by rw [ha.deriv, hs, Real.sin_zero, mul_zero], ?_⟩
  have h := pair_power (K := K) (γ := 0) (τ := 0) hv
    (by simpa only [zero_mul, sub_zero, zero_sub, neg_mul] using ha)
  simpa only [zero_mul, sub_zero] using h

/-- Two continuous complex amplitudes x+iy and z+iw. The exchange strength
is g times the instantaneous coherence c. The free rates can be the same
logarithms as in the prime clocks. Continuous intensities are distinct
from the integer occupation model above. -/
def current (g c x y z w : ℝ) := 2 * g * c * (y*z - x*w)

def total (a b g K c x y z w kinetic : ℝ) :=
  kinetic + K * (1 - c) + a * (x^2 + y^2) + b * (z^2 + w^2) + 2*g*c*(x*z + y*w)

/-- Exact power balance for a smooth mixer, with no threshold or jump.
The kinetic equation specifies the back-reaction on the rotors. The
exchange current and total energy derivative follow from the equations. -/
theorem continuous_exchange {x y z w c k : ℝ → ℝ} {a b g K t dc loss : ℝ}
    (hx : HasDerivAt x (a*y t + g*c t*w t) t)
    (hy : HasDerivAt y (-a*x t - g*c t*z t) t)
    (hz : HasDerivAt z (b*w t + g*c t*y t) t)
    (hw : HasDerivAt w (-b*z t - g*c t*x t) t)
    (hc : HasDerivAt c dc t)
    (hk : HasDerivAt k ((K - 2*g*(x t*z t + y t*w t))*dc - loss) t) :
    HasDerivAt (fun s => z s ^ 2 + w s ^ 2) (current g (c t) (x t) (y t) (z t) (w t)) t ∧
    HasDerivAt (fun s => x s ^ 2 + y s ^ 2 + (z s ^ 2 + w s ^ 2)) 0 t ∧
    HasDerivAt (fun s => total a b g K (c s) (x s) (y s) (z s) (w s) (k s)) (-loss) t := by
  have hp := (hx.pow 2).add (hy.pow 2)
  have hq := (hz.pow 2).add (hw.pow 2)
  have hd := (hx.mul hz).add (hy.mul hw)
  refine ⟨?_, ?_, ?_⟩
  · unfold current
    convert hq using 1
    ring
  · convert hp.add hq using 1
    ring
  · unfold total
    convert ((((hk.add ((hc.const_sub 1).const_mul K)).add (hp.const_mul a)).add
      (hq.const_mul b)).add ((hc.const_mul (2*g)).mul hd)) using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    ring

/-- At full coherence, the two quadrature choices have equal intensities
and energy but opposite currents. In-phase amplitudes give zero current. The relative amplitude phase supplies the sign. -/
theorem aligned_currents (a b g K kinetic : ℝ) :
    total a b g K 1 1 0 0 1 kinetic = total a b g K 1 1 0 0 (-1) kinetic ∧
    current g 1 1 0 0 1 = -2*g ∧ current g 1 1 0 0 (-1) = 2*g ∧
    current g 1 1 0 1 0 = 0 := by
  unfold total current
  constructor
  · ring
  exact ⟨by ring, by ring, by ring⟩

/-- The null lift uses exactly the conservative rotor law in pair_power.
Even with a nonzero tidal response, geodesic motion adds no dissipation. -/
theorem lift_conserves {q p : ℝ → ℝ} {K t a : ℝ}
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p a t)
    (hg : PhaseGeometry.acceleration K (q t) (p t) a + PhaseGeometry.gamma K (q t)
      (PhaseGeometry.tangent K (q t) (p t)) (PhaseGeometry.tangent K (q t) (p t)) = 0) :
    HasDerivAt (fun s => pairEnergy K (q s) (p s)) 0 t := by
  have ha := (PhaseGeometry.lift K (q t) (p t) a).2.mp hg
  rw [ha] at hp
  have h := pair_power (K := K) (γ := 0) (τ := 0) hq
    (by simpa only [zero_mul, sub_zero, zero_sub, neg_mul] using hp)
  simpa only [zero_mul, sub_zero] using h

end HilbertSpine.Encounter

#print axioms HilbertSpine.Encounter.no_three_clock_reunion
#print axioms HilbertSpine.Encounter.closed_rigidity
#print axioms HilbertSpine.Encounter.one_quantum
#print axioms HilbertSpine.Encounter.departure_cost
#print axioms HilbertSpine.Encounter.round_trip
#print axioms HilbertSpine.Encounter.registered_cycle
#print axioms HilbertSpine.Encounter.blank_copy
#print axioms HilbertSpine.Encounter.pair_power
#print axioms HilbertSpine.Encounter.lossless_crossing
#print axioms HilbertSpine.Encounter.continuous_exchange
#print axioms HilbertSpine.Encounter.aligned_currents
#print axioms HilbertSpine.Encounter.lift_conserves
