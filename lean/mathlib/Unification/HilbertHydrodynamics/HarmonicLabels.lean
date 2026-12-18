import Unification.HilbertHydrodynamics.Bath

/-!
# Resonance and the octave ladder of one prime

Matching phases at every real time enforces multiplication of the
occupation labels. Sampling at a single time would permit aliases.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Bath

def freq (p : Nat.Primes) (j : ℕ) : ℝ :=
  Real.log ((p.val : ℝ) ^ (2 ^ j : ℕ))

theorem freq_pos (p : Nat.Primes) (j : ℕ) : 0 < freq p j := by
  apply Real.log_pos
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  exact one_lt_pow₀ hp (by positivity)

theorem freq_step (p : Nat.Primes) (j : ℕ) :
    freq p (j + 1) = 2 * freq p j := by
  unfold freq
  rw [pow_succ, pow_mul, Real.log_pow]
  ring

theorem freq_high (p : Nat.Primes) : Tendsto (freq p) atTop atTop := by
  have e : freq p = fun j => (2:ℝ)^j * Real.log (p.val : ℝ) := by
    funext j
    simp [freq, Real.log_pow]
  rw [e]
  exact Tendsto.atTop_mul_const (Real.log_pos (by exact_mod_cast p.property.one_lt))
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem rotor_add (t a b : ℝ) : rotor t (a+b) = rotor t a * rotor t b := by
  unfold rotor
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem freq_rotor_square (p : Nat.Primes) (j : ℕ) (t : ℝ) :
    rotor t (freq p (j+1)) = rotor t (freq p j) ^ 2 := by
  rw [freq_step, two_mul, rotor_add, sq]

theorem rotor_injective {a b : ℝ} (h : ∀ t, rotor t a = rotor t b) : a = b := by
  by_contra hn
  let t := -Real.pi / (a-b)
  have d : -(t*a) - -(t*b) = Real.pi := by
    unfold t
    field_simp [sub_ne_zero.mpr hn]
  have e := congrArg (fun z : ℂ => z / rotor t b) (h t)
  change rotor t a / rotor t b = rotor t b / rotor t b at e
  unfold rotor at e
  rw [div_self (Complex.exp_ne_zero _), ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub,
    d, Complex.exp_pi_mul_I] at e
  norm_num at e

theorem rotor_resonance {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    (∀ t : ℝ, rotor t (Real.log (m : ℝ)) * rotor t (Real.log (n : ℝ)) =
      rotor t (Real.log (k : ℝ))) ↔ m*n = k := by
  have e : Real.log ((↑(m*n) : ℝ)) = Real.log (m : ℝ) + Real.log (n : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  simp_rw [← rotor_add, ← e]
  constructor
  · intro h
    have eq := rotor_injective h
    apply Nat.cast_injective (R := ℝ)
    exact Real.strictMonoOn_log.injOn (show (0:ℝ) < ↑(m*n) by positivity)
      (show (0:ℝ) < k by positivity) eq
  · rintro rfl t
    rfl

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.freq_pos
#print axioms HilbertSpine.Harmonic.freq_step
#print axioms HilbertSpine.Harmonic.freq_high
#print axioms HilbertSpine.Harmonic.rotor_add
#print axioms HilbertSpine.Harmonic.freq_rotor_square
#print axioms HilbertSpine.Harmonic.rotor_injective
#print axioms HilbertSpine.Harmonic.rotor_resonance
