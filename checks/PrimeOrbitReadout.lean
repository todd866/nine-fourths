import Unification.PrimePhaseCycles

/-!
# Prime powers as phases in a windowed trace

The parameter t modulates an orbit-length window. This computation
does not identify it with external time or assume a Hamiltonian.
The final theorem takes the explicit-formula equality as input.
-/

noncomputable section
namespace Unification.PrimeOrbitReadout
open Primes PrimePhaseCycles

def phase (p : Nat.Primes) (t : ℝ) : ℂ :=
  (p.val : ℂ) ^ (-(t : ℂ) * Complex.I)

def window (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  g x * Complex.exp (-(t * x : ℝ) * Complex.I)

theorem repeated_phase (p : Nat.Primes) (m : ℕ) (t : ℝ) :
    phase p t ^ m = Complex.exp (-(t * (m * modeEnergy p) : ℝ) * Complex.I) := by
  rw [phase, prime_phase_factor, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Both signs of the prime-power length, with the same window as in
the repository's explicit-formula predicate. -/
theorem window_pair (g : ℝ → ℂ) (p : Nat.Primes) (m : ℕ) (t : ℝ) :
    window g t (m * modeEnergy p) + window g t (-(m * modeEnergy p)) =
    g (m * modeEnergy p) * phase p t ^ m +
    g (-(m * modeEnergy p)) * phase p (-t) ^ m := by
  simp only [window, repeated_phase, mul_neg, neg_mul]

def response (g : ℝ → ℂ) (t : ℝ) (p : Nat.Primes) (m : ℕ+) : ℂ :=
  ((modeEnergy p / (p.val : ℝ) ^ (((m : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
    (g ((m : ℕ) * modeEnergy p) * phase p t ^ (m : ℕ) +
    g (-((m : ℕ) * modeEnergy p)) * phase p (-t) ^ (m : ℕ))

/-- Only a termwise substitution. No rearrangement or convergence assertion. -/
theorem trace_of_explicit_formula (g : ℝ → ℂ) (t : ℝ) (H : ℂ → ℂ) (A : ℂ)
    (explicit : WeilExplicitFormulaContext (window g t) H A) :
    (∑' ρ : {s : ℂ // IsNontrivialZetaZero s}, H ρ.val) =
      H 0 + H 1 - (∑' p : Nat.Primes, ∑' m : ℕ+, response g t p m) + A := by
  unfold WeilExplicitFormulaContext at explicit
  refine explicit.trans (congrArg (fun z : ℂ => H 0 + H 1 - z + A) ?_)
  refine tsum_congr fun p => tsum_congr fun m => ?_
  exact congrArg (fun z : ℂ => ((modeEnergy p / (p.val : ℝ) ^
    (((m : ℕ) : ℝ) / 2) : ℝ) : ℂ) * z) (window_pair g p m t)

/-- A single linear change of time cannot turn two distinct prime lengths
into their respective fundamental phase periods. -/
theorem no_common_rescaling (p q : Nat.Primes) (hpq : p.val < q.val) (a : ℝ) :
    ¬ (a * modeEnergy p = 2 * Real.pi / modeEnergy p ∧
       a * modeEnergy q = 2 * Real.pi / modeEnergy q) := by
  have hp : 0 < modeEnergy p := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have h : modeEnergy p < modeEnergy q :=
    Real.log_lt_log (by exact_mod_cast p.property.pos) (by exact_mod_cast hpq)
  rintro ⟨h₁, h₂⟩
  have ha : 0 < a := pos_of_mul_pos_left
    (h₁.symm ▸ div_pos (mul_pos (by norm_num) Real.pi_pos) hp) hp.le
  have lt := mul_lt_mul_of_pos_left h ha
  rw [h₁, h₂] at lt
  exact (div_lt_div_of_pos_left (by positivity : 0 < 2 * Real.pi) hp h).not_ge lt.le

end Unification.PrimeOrbitReadout

#print axioms Unification.PrimeOrbitReadout.repeated_phase
#print axioms Unification.PrimeOrbitReadout.window_pair
#print axioms Unification.PrimeOrbitReadout.trace_of_explicit_formula
#print axioms Unification.PrimeOrbitReadout.no_common_rescaling
