import Unification.HilbertHydrodynamics.PrimeForce
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# One shared phase and the finite occupation potential

Couple one adjustable angle to every occupied level with the same
cosine potential used in PhaseGeometry. Eliminate just this angle by
energy minimization at each radius. The minimum, measured relative to
the mean uncoupled offset, gives the finite potential of PrimeForce.
The use of a minimizing angle is a static hypothesis. No relaxation
mechanism or fast variable limit is assumed proved.
-/

noncomputable section
namespace HilbertSpine.PhaseMinimum

open Filter Set Unification.Primes Bath
open scoped Topology

def lag (N j : ℕ) (t : ℝ) :=
  -(t * (gasEnergy (primeFactorization ⟨j+1, Nat.succ_pos j⟩) - Real.log N))

/-- One common adjustable phase, without any readout of the complex sum.
The subtracted constant fixes the zero of potential energy. -/
def energy (μ a : ℝ) (N : ℕ) (r θ : ℝ) :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
    (PhaseGeometry.potential (μ/a) (θ + lag N j (r/a)) - μ/a)

/-- Equilibrate the common phase at each radius. -/
def relaxed (μ a : ℝ) (N : ℕ) (r : ℝ) := sInf (range (energy μ a N r))

private theorem phasors (N : ℕ) (t θ : ℝ) :
    (Complex.exp ((θ : ℂ) * Complex.I) * occupied N t).re =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, Real.cos (θ + lag N j t) := by
  rw [occupied, mul_left_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Finset.mul_sum, Complex.re_sum]
  apply congrArg (fun x : ℝ => (N : ℝ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro j _
  rw [rotor, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_re]
  rfl

private theorem turn (z : ℂ) (q : ℝ) :
    (Complex.exp (((q - z.arg : ℝ) : ℂ) * Complex.I) * z).re = ‖z‖ * Real.cos q := by
  have h : Complex.exp (((q - z.arg : ℝ) : ℂ) * Complex.I) * z =
      (‖z‖ : ℂ) * Complex.exp ((q : ℂ) * Complex.I) := by
    calc
      _ = Complex.exp (((q - z.arg : ℝ) : ℂ) * Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Exact reduction to the same single-rotor law. Its stiffness is the
negative of the finite potential, including the zero-coherence case. -/
theorem reduction (μ a : ℝ) (N : ℕ) (r q : ℝ) :
    energy μ a N r (q - (occupied N (r/a)).arg) =
      PrimeForce.pot μ a N r + PhaseGeometry.potential (-PrimeForce.pot μ a N r) q := by
  have he (x : ℝ) : PhaseGeometry.potential (μ/a) x - μ/a = -(μ/a) * Real.cos x := by
    unfold PhaseGeometry.potential
    ring
  simp only [energy, he, ← Finset.mul_sum]
  rw [mul_left_comm, ← phasors, turn]
  unfold PrimeForce.pot PrimePotential.readPotential PhaseGeometry.potential
  ring

theorem minimum {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (N : ℕ) (r : ℝ) :
    IsLeast (range (energy μ a N r)) (PrimeForce.pot μ a N r) := by
  constructor
  · refine ⟨0 - (occupied N (r/a)).arg, ?_⟩
    rw [reduction]
    simp [PhaseGeometry.potential]
  · rintro _ ⟨θ, rfl⟩
    have h : 0 ≤ -PrimeForce.pot μ a N r := by
      rw [PrimeForce.pot, PrimePotential.readPotential, neg_mul, neg_div, neg_neg]
      positivity
    have he := reduction μ a N r (θ + (occupied N (r/a)).arg)
    rw [add_sub_cancel_right] at he
    rw [he, PhaseGeometry.potential]
    exact le_add_of_nonneg_right (mul_nonneg h (sub_nonneg.mpr (Real.cos_le_one _)))

theorem relaxed_eq {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (N : ℕ) :
    relaxed μ a N = PrimeForce.pot μ a N :=
  funext fun r => (minimum hμ ha N r).csInf_eq

/-- The transverse curvature of the auxiliary rotor metric at equilibrium
measures the exact depth of the minimized energy. -/
theorem stiffness {μ a : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (N : ℕ) (r : ℝ) :
    PhaseGeometry.tidal (-PrimeForce.pot μ a N r) 0 = -relaxed μ a N r := by
  rw [PhaseGeometry.transverse, Real.cos_zero, mul_one, relaxed_eq hμ ha]

/-- Take the physical derivative of the minimum, without differentiating
a selection of minimizing angles or postulating a force observable. -/
theorem force_limit {μ a r : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a)
    {N : ℕ → ℕ} {s : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 r)) :
    (∀ᶠ n in atTop, DifferentiableAt ℝ (relaxed μ a (N n)) (s n)) ∧
    Tendsto (fun n => -deriv (relaxed μ a (N n)) (s n)) atTop
      (𝓝 (PhasePotential.field μ a r)) := by
  simp only [relaxed_eq hμ ha]
  exact PrimeForce.force_limit μ ha hN hs

end HilbertSpine.PhaseMinimum

#print axioms HilbertSpine.PhaseMinimum.reduction
#print axioms HilbertSpine.PhaseMinimum.minimum
#print axioms HilbertSpine.PhaseMinimum.relaxed_eq
#print axioms HilbertSpine.PhaseMinimum.stiffness
#print axioms HilbertSpine.PhaseMinimum.force_limit
