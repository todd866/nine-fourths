import Unification.PrimeRooted
import Mathlib.NumberTheory.Bertrand

/-!
# Storage vs dynamics: three independent axes

A finite **description** (parameters that generate a trajectory) need not bound how many
independent frequencies actually move, nor how large a finite **record** can be. Conversely, a large
record need not imply any moving direction.

The three quantities tracked here are intentionally orthogonal:

* `descriptionSize` — length of the generating parameter list;
* `activeDim` — count of `ℚ`-linearly independent driving frequencies (prime logs when needed);
* `retention` — cardinality of a finite record that survives.

**THESIS.** A mind is naturally placed on the dynamics axis: turbulence is near-maximal dynamics
with retention pushed toward zero, not a large stored transcript.

## What is proved

1. `small_description_unbounded_dynamics` — one real parameter (`N`) suffices, yet `activeDim` grows
   without bound (prime oscillators `e^{i t log p}` for `p ≤ N`, using `PrimeRooted.prime_logs_independent`
   over `ℚ`).

2. `large_record_zero_dynamics` — identity-time static systems carry arbitrarily large retention with
   `activeDim = 0`.

3. `storage_does_not_bound_dynamics` and `dynamics_does_not_bound_storage` — no universal monotone map
   between retention and `activeDim`.
-/

namespace Unification.StorageVsDynamics

open Unification.PrimeRooted
open scoped BigOperators

noncomputable section

/-- A dynamical system presented by a finite parameter list, a family of active frequencies, and a
finite retained record. Frequencies are assumed `ℚ`-linearly independent, so `activeDim` counts
independent moving directions. -/
structure System where
  /-- Parameters generating the trajectory rule (finite description). -/
  params : List ℝ
  /-- Number of active frequency directions. -/
  m : ℕ
  /-- Active frequencies (one direction per index). -/
  freqs : Fin m → ℝ
  /-- The frequencies are rationally independent. -/
  freqs_independent : LinearIndependent ℚ freqs
  /-- Size of the finite surviving record. -/
  recordCard : ℕ

/-- Length of the finite generating description. -/
def descriptionSize (S : System) : ℕ := S.params.length

/-- Number of independent active frequencies (directions that actually move). -/
def activeDim (S : System) : ℕ := S.m

/-- Size of the finite record that survives. -/
def retention (S : System) : ℕ := S.recordCard

/-- Unit oscillator contribution at real time `t` for frequency `ω`. -/
def modeAt (ω : ℝ) (t : ℝ) : ℝ := Real.cos (ω * t)

/-- Trajectory observable: sum of active modes (static when `m = 0`). -/
def trajectory (S : System) (t : ℝ) : ℝ :=
  ∑ i : Fin S.m, modeAt (S.freqs i) t

/-- Identity discrete step (static retention-only evolution). -/
def staticStep (x : ℕ) : ℕ := x

/-! ## Prime-rooted example: constant description, unbounded active dimension -/

@[simp]
lemma card_primeClocks (N : ℕ) : (primeClocks N).card = Nat.primeCounting N :=
  PrimeRooted.card_primeClocks N

/-- Cast between `Fin (π(N))` and `Fin (primeClocks N).card` (definitionally equal via `card_primeClocks`). -/
noncomputable def primeFinCast (N : ℕ) (i : Fin (Nat.primeCounting N)) : Fin (primeClocks N).card :=
  Fin.cast (card_primeClocks N).symm i

/-- Index `i` selects the `i`th prime at most `N`. -/
noncomputable def primeAt (N : ℕ) (i : Fin (Nat.primeCounting N)) : ℕ :=
  (Finset.equivFin (primeClocks N)).symm (primeFinCast N i)

lemma primeFreqs_independent (N : ℕ) :
    LinearIndependent ℚ (fun i : Fin (Nat.primeCounting N) => Real.log (primeAt N i : ℝ)) := by
  let eFin : Fin (Nat.primeCounting N) ≃ Fin (primeClocks N).card :=
    (finCongr (card_primeClocks N)).symm
  let e : Fin (Nat.primeCounting N) ≃ (primeClocks N : Finset ℕ) :=
    eFin.trans (Finset.equivFin (primeClocks N)).symm
  have hEq : (fun i : Fin (Nat.primeCounting N) => Real.log (primeAt N i : ℝ)) =
      (fun p : (primeClocks N : Finset ℕ) => Real.log (p : ℝ)) ∘ e := by
    funext i
    simp [primeAt, e, eFin, primeFinCast, Function.comp]
  simpa [hEq] using (linearIndependent_equiv e).mpr (prime_logs_independent N)

/-- One-parameter prime bath: description `[N]`, frequencies `{log p | p prime, p ≤ N}`. -/
noncomputable def primeOscillatorSystem (N : ℕ) : System where
  params := [(N : ℝ)]
  m := Nat.primeCounting N
  freqs := fun i => Real.log (primeAt N i : ℝ)
  freqs_independent := primeFreqs_independent N
  recordCard := 0

/-- Bertrand-style growth: `π(2^k) ≥ k` (same elementary bound as in `PrimeBathArrow`). -/
lemma primeCounting_two_pow_ge (k : ℕ) : k ≤ Nat.primeCounting (2 ^ k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k) (by positivity)
    have hle' : p ≤ 2 ^ (k + 1) := by simpa [pow_succ, mul_comm] using hle
    have hsub : primeClocks (2 ^ k) ⊆ primeClocks (2 ^ (k + 1)) := by
      intro q hq
      rw [mem_primeClocks] at hq ⊢
      have hle : 2 ^ k ≤ 2 ^ (k + 1) := by simpa [pow_succ, Nat.mul_comm] using (2 ^ k).le_mul_right (by decide)
      exact ⟨hq.1, hq.2.trans hle⟩
    have hmem : p ∈ primeClocks (2 ^ (k + 1)) := by
      rw [mem_primeClocks]
      exact ⟨hp, hle'⟩
    have hnmem : p ∉ primeClocks (2 ^ k) := by
      rw [mem_primeClocks]
      intro ⟨_, hp_le⟩
      omega
    have hcard : (primeClocks (2 ^ k)).card + 1 ≤ (primeClocks (2 ^ (k + 1))).card := by
      have hss : insert p (primeClocks (2 ^ k)) ⊆ primeClocks (2 ^ (k + 1)) :=
        Finset.insert_subset hmem hsub
      have := Finset.card_le_card hss
      rwa [Finset.card_insert_of_notMem hnmem] at this
    rw [card_primeClocks, card_primeClocks] at hcard
    omega

/-- **THEOREM.** Arbitrarily many independent frequencies from a one-number description. -/
theorem small_description_unbounded_dynamics (n : ℕ) :
    ∃ S : System, descriptionSize S ≤ 1 ∧ n ≤ activeDim S := by
  refine ⟨primeOscillatorSystem (2 ^ n), ?_, ?_⟩
  · simp [descriptionSize, primeOscillatorSystem]
  · simp only [activeDim, primeOscillatorSystem]
    exact primeCounting_two_pow_ge n

/-! ## Static record, zero dynamics -/

/-- Static system: unit description, no frequencies, retention `r`. -/
def staticSystem (r : ℕ) : System where
  params := [1]
  m := 0
  freqs := fun i => Fin.elim0 i
  freqs_independent := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    exact Fin.elim0 i
  recordCard := r

/-- **THEOREM.** Arbitrarily large finite records with no active direction. -/
theorem large_record_zero_dynamics (n : ℕ) :
    ∃ S : System, n ≤ retention S ∧ activeDim S = 0 := by
  refine ⟨staticSystem n, ?_, ?_⟩
  · simp [retention, staticSystem]
  · simp [activeDim, staticSystem]

/-! ## No monotone coupling between retention and active dimension -/

/-- **THEOREM.** Retention cannot bound active dimension uniformly. -/
theorem storage_does_not_bound_dynamics :
    ¬ ∃ f : ℕ → ℕ, ∀ S : System, activeDim S ≤ f (retention S) := by
  rintro ⟨f, hf⟩
  let S := primeOscillatorSystem (2 ^ (f 0 + 1))
  have hdim : f 0 + 1 ≤ activeDim S := by
    simpa [activeDim, S, primeOscillatorSystem] using primeCounting_two_pow_ge (f 0 + 1)
  have hret : retention S = 0 := by simp [retention, S, primeOscillatorSystem]
  have hbound := hf S
  rw [hret] at hbound
  omega

/-- **THEOREM.** Active dimension cannot bound retention uniformly. -/
theorem dynamics_does_not_bound_storage :
    ¬ ∃ f : ℕ → ℕ, ∀ S : System, retention S ≤ f (activeDim S) := by
  rintro ⟨f, hf⟩
  let S := staticSystem (f 0 + 1)
  have hret : f 0 + 1 ≤ retention S := by simp [retention, S, staticSystem]
  have hdim : activeDim S = 0 := by simp [activeDim, S, staticSystem]
  have hbound := hf S
  rw [hdim] at hbound
  omega

end

#print axioms Unification.StorageVsDynamics.small_description_unbounded_dynamics
#print axioms Unification.StorageVsDynamics.large_record_zero_dynamics
#print axioms Unification.StorageVsDynamics.storage_does_not_bound_dynamics
#print axioms Unification.StorageVsDynamics.dynamics_does_not_bound_storage

end Unification.StorageVsDynamics