import OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence
import OAI.NumberTheory.Transcendence.Fields.Core
import OAI.NumberTheory.Transcendence.Shared.TatePi
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Half-turn intervals relative to one reference prime

The base imports the small field and logarithm lemmas from openai/math.
The two large results are explicit hypotheses. The optional linked check in
replay.py supplies the upstream solution terms. No challenge files are used.
-/

noncomputable section
namespace PrimeJoins
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Exponential
open IntermediateField

/-- Signed half-turn time. For p < q this is ParityClock.duration in the
normalization with angular frequency log p. -/
def half (p q : Nat.Primes) : ℂ := (Real.pi : ℂ) / (primeLog q - primeLog p)

/-- Without any transcendence input, all detunings relative to a reference
prime are rationally independent. -/
theorem detunings (p : Nat.Primes) :
    LinearIndependent ℚ (fun q : {q : Nat.Primes // q ≠ p} =>
      primeLog q.val - primeLog p) := by
  have hl : LinearIndependent ℚ primeLog :=
    linearIndependent_tatePeriod_primeLog.comp some (Option.some_injective _)
  exact (affineIndependent_iff_linearIndependent_vsub ℚ primeLog p).mp hl.affineIndependent

theorem gap_ne {p q : Nat.Primes} (h : q ≠ p) : primeLog q - primeLog p ≠ 0 :=
  (detunings p).ne_zero ⟨q,h⟩

/-- The reciprocal times must close around a triangle. -/
theorem triangle (p q r : Nat.Primes) :
    (half p q)⁻¹ + (half q r)⁻¹ = (half p r)⁻¹ := by
  simp only [half, inv_div]
  ring

/-- The normalization used by the public clock, embedded in the complex numbers. -/
theorem half_real (p q : Nat.Primes) :
    half p q = ((Real.pi / (Real.log (q.val : ℝ) - Real.log (p.val : ℝ)) : ℝ) : ℂ) := by
  simp [half, primeLog]

theorem half_turn {p q : Nat.Primes} (h : q ≠ p) :
    half p q * (primeLog q - primeLog p) = (Real.pi : ℂ) :=
  div_mul_cancel₀ _ (gap_ne h)

/-- Recover one difference frequency from its half-turn time. -/
theorem recover {p q : Nat.Primes} (h : q ≠ p) :
    (Real.pi : ℂ) / half p q + primeLog p = primeLog q := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ht : half p q ≠ 0 := div_ne_zero hp (gap_ne h)
  rw [← eq_sub_iff_add_eq, div_eq_iff ht, mul_comm, half_turn h]

/-- Retain π, the logarithm of the reference prime, and one signed
half-turn time for every other prime. -/
def axes (p : Nat.Primes) (i : Option Nat.Primes) :=
  i.elim (Real.pi : ℂ) (fun q => if q = p then primeLog p else half p q)

theorem independent (h : PiAndPrimeLogs) (p : Nat.Primes) :
    AlgebraicIndependent qbar (axes p) := by
  classical
  have hi : AlgebraicIndependent qbar
      (fun i : Option Nat.Primes => i.elim (Real.pi : ℂ) primeLog) := h
  apply hi.replace_blocks
  intro s hs
  let t := insert none (insert (some p) s)
  refine ⟨t, fun i hi => Or.inr (Or.inr hi), (hs.insert _).insert _, ?_⟩
  let K := adjoin qbar (axes p '' t)
  have get (i : Option Nat.Primes) (hi : i ∈ t) : axes p i ∈ K :=
    subset_adjoin _ _ (Set.mem_image_of_mem _ hi)
  have hp : (Real.pi : ℂ) ∈ K := get none (by simp [t])
  have hr : primeLog p ∈ K := by simpa [axes] using get (some p) (by simp [t])
  intro i hi
  apply mem_acl.mp
  apply K.le_acl
  cases i with
  | none => exact hp
  | some q =>
    by_cases hqp : q = p
    · subst q; exact hr
    · have hw : half p q ∈ K := by simpa [axes, hqp] using get (some q) hi
      change primeLog q ∈ K
      rw [← recover hqp]
      exact K.add_mem (K.div_mem hp hw) hr

/-- ExpOverLog adds e without collapsing a clock coordinate. -/
theorem with_e (h : PiAndPrimeLogs) (he : ExpOverLog) (p : Nat.Primes) :
    AlgebraicIndependent qbar
      (fun i : Option (Option Nat.Primes) => i.elim (Complex.exp 1) (axes p)) := by
  rw [ai_option_iff]
  refine ⟨independent h p, fun ha => he 1 one_ne_zero (ha.mono_base ?_)⟩
  apply adjoin_le_iff.mpr
  have hp : (Real.pi : ℂ) ∈ logField := pi_mem_logField
  have hl (q : Nat.Primes) : primeLog q ∈ logField :=
    mem_logField (primeLog_mem_logSpace q)
  rintro _ ⟨_ | q, rfl⟩
  · exact hp
  · simp only [axes, Option.elim_some]
    split
    · exact hl _
    · exact logField.div_mem hp (logField.sub_mem (hl _) (hl _))

theorem half_transcendental (h : PiAndPrimeLogs) {p q : Nat.Primes} (hne : q ≠ p) :
    Transcendental qbar (half p q) := by
  simpa [axes, hne] using (independent h p).transcendental (some q)

/-- The two proof arguments match the upstream solution endpoints. -/
theorem from_logarithms (h : LogAI.{0}) (he : ExpOverLog) (p : Nat.Primes) :
    AlgebraicIndependent qbar
      (fun i : Option (Option Nat.Primes) => i.elim (Complex.exp 1) (axes p)) :=
  with_e (PiAndPrimeLogs.assemblyStep h) he p

end PrimeJoins

#print axioms PrimeJoins.detunings
#print axioms PrimeJoins.triangle
#print axioms PrimeJoins.half_real
#print axioms PrimeJoins.half_turn
#print axioms PrimeJoins.recover
#print axioms PrimeJoins.independent
#print axioms PrimeJoins.with_e
#print axioms PrimeJoins.half_transcendental
#print axioms PrimeJoins.from_logarithms
