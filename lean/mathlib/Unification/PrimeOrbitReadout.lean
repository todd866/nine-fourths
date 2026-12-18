import Unification.PrimeOrbitStates

/-!
# Prime powers as phases in a windowed trace

The parameter t modulates an orbit-length window. This computation
does not identify it with external time or assume a Hamiltonian.
The two trace identities take the explicit-formula equality as input.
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

open PrimeOrbitStates
open scoped InnerProductSpace

/-- Resolve one channel of a finite state, with the same preparation for all
parameters t. Changing the sign of t provides the other orientation. -/
def channel (N : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  ⟪truncated (1/2) N n, evolve t (truncated (1/2) N) n⟫_ℂ

theorem channel_formula (N : ℕ) (t : ℝ) (n : ℕ) :
    channel N t n = if n < N then rotation t n * (weight (1/2) n : ℂ) else 0 := by
  change ⟪truncated (1/2) N n, rotation t n • truncated (1/2) N n⟫_ℂ = _
  rw [inner_smul_right, truncated_entry]
  split <;> simp

/-- The detector takes a window as input. The same pair of channel values
works for every window supported below log N. -/
def detector (N : ℕ) (g : ℝ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  g (Real.log n) * channel N t n + g (-Real.log n) * channel N (-t) n

/-- This hypothesis only constrains the values sampled by the detector. -/
def Fits (N : ℕ) (g : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, N ≤ n → g (Real.log n) = 0 ∧ g (-Real.log n) = 0

theorem fits_of_support {N : ℕ} (hN : 0 < N) {g : ℝ → ℂ}
    (h : ∀ x, Real.log N ≤ |x| → g x = 0) : Fits N g := by
  intro n hn
  have hl := Real.log_le_log (by exact_mod_cast hN : (0:ℝ) < N)
    (by exact_mod_cast hn : (N : ℝ) ≤ (n : ℝ))
  have ha := hl.trans (le_abs_self _)
  exact ⟨h _ ha, h _ (by rw [abs_neg]; exact ha)⟩

theorem detector_response {N : ℕ} {g : ℝ → ℂ} (hg : Fits N g) (t : ℝ)
    (p : Nat.Primes) (m : ℕ+) :
    detector N g t (p.val ^ (m : ℕ)) = response g t p m := by
  have he : Real.log ((p.val ^ (m : ℕ) : ℕ) : ℝ) = (m : ℕ) * modeEnergy p := by
    rw [Nat.cast_pow, Real.log_pow]
    rfl
  unfold detector response
  rw [channel_formula, channel_formula]
  by_cases hn : p.val ^ (m : ℕ) < N
  · rw [ite_eq_left hn, ite_eq_left hn, critical_term, critical_term, he]
    unfold phase
    ring
  · obtain ⟨h₁, h₂⟩ := hg _ (le_of_not_gt hn)
    rw [he] at h₁ h₂
    rw [he, h₁, h₂]
    simp

/-- All sampled prime-power contributions now use a single finite state.
The zero-side relation is still an input. No infinite sum is reordered. -/
theorem trace_of_finite_detector {N : ℕ} {g : ℝ → ℂ} (hg : Fits N g)
    (t : ℝ) (H : ℂ → ℂ) (A : ℂ)
    (explicit : WeilExplicitFormulaContext (window g t) H A) :
    (∑' ρ : {s : ℂ // IsNontrivialZetaZero s}, H ρ.val) =
      H 0 + H 1 -
        (∑' p : Nat.Primes, ∑' m : ℕ+, detector N g t (p.val ^ (m : ℕ))) + A := by
  simp_rw [detector_response hg t]
  exact trace_of_explicit_formula g t H A explicit

end Unification.PrimeOrbitReadout

#print axioms Unification.PrimeOrbitReadout.repeated_phase
#print axioms Unification.PrimeOrbitReadout.window_pair
#print axioms Unification.PrimeOrbitReadout.trace_of_explicit_formula
#print axioms Unification.PrimeOrbitReadout.no_common_rescaling
#print axioms Unification.PrimeOrbitReadout.channel_formula
#print axioms Unification.PrimeOrbitReadout.fits_of_support
#print axioms Unification.PrimeOrbitReadout.detector_response
#print axioms Unification.PrimeOrbitReadout.trace_of_finite_detector
