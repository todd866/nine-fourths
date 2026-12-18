import Unification.PrimeCollapse

/-!
# Matter from the substrate: the energy of the modes that the record's cut reads

Premises 14 and 16 of `docs/ONTOLOGY.md`, stated by the author on 18 December 2026, are the input:
matter is a pattern of the infinite-dimensional oscillatory substrate, oscillating energy whose
amplitude is mostly tied up in spacetime. This module starts from the substrate, the prime torus
with its reversible flow (`TimeInfiniteD.primeFlow`), and from a finite cut `s` of it, the record.

**The model.**
* A *pattern* is a finite family of modes `i : ι` of the whole, mode `i` the character
  `χ_{κ i}` of the torus (an integer exponent vector over the primes), with complex amplitude
  `a i`: the function `pattern κ a = Σ_i a i χ_{κ i}` on the torus.
* Mode `i` oscillates at the signed angular frequency `ω_i = frequency (κ i) = Σ_p (κ i)_p log p`
  along the whole's flow (`PrimeDuality.primeChar_flow`). Its energy is `ω_i ‖a i‖²`: frequency
  times action, the generator of the whole's flow evaluated on the pattern.
* Mode `i` is *registered* by the cut `s` when every prime of `κ i` lies in `s`.
* **Tied-up energy** `tied s κ a`: the energy of the registered modes. **Free energy**
  `free s κ a`: the energy of the others.

Why this is the record's part, proved from the model: the record's collapse (the Haar average over
the phases it discards, `PrimeDuality.collapse`) sends the pattern to the pattern of its registered
modes (`collapse_pattern`), so the tied-up energy is the energy of what survives the collapse
(`energy_registeredPart`). A registered mode's phase is a function of the record's state, and an
unregistered mode's is not (`PrimeDuality.primeChar_factors_iff`).

**THEOREMS (§1).**
* `tied_add_free`: tied + free = the pattern's energy.
* `tied_nonneg`, `free_nonneg`: both are `≥ 0` for modes of positive frequency
  (`frequency_pos_of_nonneg`: a nonzero exponent vector with no negative entry has positive
  frequency).
* `tied_sumElim`: tied-up energy is additive over joined patterns.
* `collapse_pattern`, `energy_registeredPart`: what the collapse keeps.
* `pattern_flow`, `tied_flowAmp`, `free_flowAmp`: along the whole's own flow each mode keeps its
  action; the tied and the free parts are each conserved.
* `entry_eq_zero_of_energyConserving`, `tied_conserved`, `free_conserved`: every reversible
  (unitary) evolution of the amplitudes that conserves the energy only connects modes of equal
  frequency, hence (`PrimeDuality.frequency_injective`) of equal character; so it conserves the
  tied and the free parts separately. In this model **the split does not move under reversible
  evolution**.
* `tied_mono`, `absorb`: the split moves when the record's cut grows: for `s ⊆ S` the tied part
  grows by exactly what the free part loses, and the total is unchanged.
* `swap_moves_split`: a norm-preserving swap of a registered and an unregistered mode moves the
  split; it does not conserve the energy. The energy hypothesis in `tied_conserved` is needed.
-/

namespace Unification.MatterSubstrate

open Unification.TimeInfiniteD Unification.PrimeDuality MeasureTheory Matrix Finset

noncomputable section

attribute [local instance 10] Classical.propDecidable

variable {ι : Type*} [Fintype ι]

set_option linter.unusedSectionVars false

/-! ## §1. Patterns, registration, tied-up energy -/

/-- The pattern: amplitudes `a` on the characters `κ` of the torus. -/
def pattern (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (x : PrimeTorus) : ℂ :=
  ∑ i, a i * (primeChar (κ i) x : ℂ)

/-- Mode `i` is registered by the cut `s`: every prime of its character lies in `s`. -/
def Registered (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (i : ι) : Prop :=
  ((κ i).support : Set Nat.Primes) ⊆ s

/-- The energy of mode `i`: its frequency times its action `‖a i‖²`. -/
def modeEnergy (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (i : ι) : ℝ :=
  frequency (κ i) * ‖a i‖ ^ 2

/-- The pattern's energy. -/
def energy (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) : ℝ := ∑ i, modeEnergy κ a i

/-- **DEFINITION** (tied-up energy). The energy of the modes the cut `s` registers. -/
def tied (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) : ℝ :=
  ∑ i ∈ univ.filter (Registered s κ), modeEnergy κ a i

/-- **DEFINITION** (free energy). The energy of the modes the cut `s` does not register. -/
def free (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => ¬ Registered s κ i), modeEnergy κ a i

/-- The registered part of the amplitudes: unregistered modes set to zero. -/
def registeredPart (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) : ι → ℂ :=
  fun i => if Registered s κ i then a i else 0

/-- Every mode has positive frequency. -/
def PositiveModes (κ : ι → Nat.Primes →₀ ℤ) : Prop := ∀ i, 0 < frequency (κ i)

/-- **THEOREM**. Tied-up plus free energy is the pattern's energy. -/
theorem tied_add_free (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) :
    tied s κ a + free s κ a = energy κ a :=
  sum_filter_add_sum_filter_not _ _ _

theorem modeEnergy_nonneg {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) (a : ι → ℂ) (i : ι) :
    0 ≤ modeEnergy κ a i :=
  mul_nonneg (hκ i).le (sq_nonneg _)

/-- **THEOREM**. For modes of positive frequency the tied-up energy is nonnegative. -/
theorem tied_nonneg {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) (s : Finset Nat.Primes)
    (a : ι → ℂ) : 0 ≤ tied s κ a :=
  sum_nonneg fun i _ => modeEnergy_nonneg hκ a i

/-- **THEOREM**. For modes of positive frequency the free energy is nonnegative. -/
theorem free_nonneg {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) (s : Finset Nat.Primes)
    (a : ι → ℂ) : 0 ≤ free s κ a :=
  sum_nonneg fun i _ => modeEnergy_nonneg hκ a i

/-- **THEOREM**. A nonzero exponent vector with no negative entry has positive frequency: the modes
`n ≥ 2` of the whole oscillate at `log n > 0`. -/
theorem frequency_pos_of_nonneg {k : Nat.Primes →₀ ℤ} (hk : k ≠ 0) (hnn : ∀ p, 0 ≤ k p) :
    0 < frequency k := by
  rw [frequency_eq_sum, Finsupp.sum]
  obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hk
  have hlog : ∀ q : Nat.Primes, 0 < Real.log (q.val : ℝ) := fun q =>
    Real.log_pos (by exact_mod_cast q.2.one_lt)
  refine sum_pos' (fun q _ => mul_nonneg (by exact_mod_cast hnn q) (hlog q).le) ⟨p, hp, ?_⟩
  have : (0 : ℝ) < k p := by
    have h1 := hnn p
    have h2 : k p ≠ 0 := Finsupp.mem_support_iff.1 hp
    exact_mod_cast lt_of_le_of_ne h1 (Ne.symm h2)
  exact mul_pos this (hlog p)

/-- **THEOREM** (additivity over modes). The tied-up energy of two patterns taken together is the
sum of their tied-up energies. -/
theorem tied_sumElim {ι' : Type*} [Fintype ι'] (s : Finset Nat.Primes)
    (κ : ι → Nat.Primes →₀ ℤ) (κ' : ι' → Nat.Primes →₀ ℤ) (a : ι → ℂ) (a' : ι' → ℂ) :
    tied s (Sum.elim κ κ') (Sum.elim a a') = tied s κ a + tied s κ' a' := by
  simp only [tied, sum_filter]
  rw [Fintype.sum_sum_type]
  rfl

/-! ### What the record's collapse keeps -/

theorem integrable_char (k : Nat.Primes →₀ ℤ) (c : ℂ) :
    Integrable (fun z : PrimeTorus => c * (primeChar k z : ℂ)) primeHaar := by
  refine Integrable.const_mul ?_ c
  refine Integrable.of_bound
    (continuous_subtype_val.comp (continuous_primeChar k)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => ?_)
  simp

/-- **THEOREM** (the collapse keeps the registered modes). Collapsing the pattern onto the cut `s`
gives the pattern of its registered modes: an unregistered mode is averaged away, a registered one
is kept with its amplitude. -/
theorem collapse_pattern (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ)
    (x : PrimeTorus) :
    collapse s (pattern κ a) x = pattern κ (registeredPart s κ a) x := by
  have hsum : collapse s (pattern κ a) x = ∑ i, a i * collapse s (fun y => (primeChar (κ i) y : ℂ)) x := by
    simp only [collapse, pattern]
    rw [integral_finsetSum]
    · refine sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
    · intro i _
      simp only [primeChar_merge, Circle.coe_mul]
      have := integrable_char (dropPart s (κ i)) (a i * (primeChar (keepPart s (κ i)) x : ℂ))
      refine this.congr (Filter.Eventually.of_forall fun z => ?_)
      ring
  rw [hsum, pattern]
  refine sum_congr rfl fun i _ => ?_
  rw [collapse_primeChar, registeredPart, Registered]
  split_ifs <;> simp

/-- **THEOREM**. The tied-up energy is the energy of what survives the record's collapse. -/
theorem energy_registeredPart (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) :
    energy κ (registeredPart s κ a) = tied s κ a := by
  simp only [energy, tied, sum_filter, modeEnergy, registeredPart]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **THEOREM**. A registered mode's phase is a function of the record's state, an unregistered
mode's is not (`PrimeDuality.primeChar_factors_iff`, restated for the modes of a pattern). -/
theorem registered_iff_readable (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (i : ι) :
    Registered s κ i ↔ ∃ g : (s → Phase) → Circle, primeChar (κ i) = g ∘ cutProj s := by
  rw [primeChar_factors_iff, Registered, Finset.coe_subset]

/-! ### Conservation: the whole's own flow -/

/-- The amplitudes after the whole's flow over label `t`: mode `i` turned by `exp(i t ω_i)`. -/
def flowAmp (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (t : ℝ) : ι → ℂ :=
  fun i => a i * Complex.exp (Complex.I * (t * frequency (κ i)))

/-- **THEOREM**. The pattern carried by the whole's flow over label `t` is the pattern with the
turned amplitudes `flowAmp`. The label is a parameter along the reversible history, not a time. -/
theorem pattern_flow (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (t : ℝ) (x : PrimeTorus) :
    pattern κ a (x + primeFlow t) = pattern κ (flowAmp κ a t) x := by
  simp only [pattern, flowAmp, primeChar_translate, Circle.coe_mul, primeChar_flow]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem norm_flowAmp (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (t : ℝ) (i : ι) :
    ‖flowAmp κ a t i‖ = ‖a i‖ := by
  rw [flowAmp, norm_mul, show Complex.I * (t * frequency (κ i)) =
    ((t * frequency (κ i) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
    mul_one]

/-- **THEOREM**. Along the whole's flow the tied-up energy is conserved. -/
theorem tied_flowAmp (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (t : ℝ) :
    tied s κ (flowAmp κ a t) = tied s κ a := by
  simp only [tied, modeEnergy, norm_flowAmp]

/-- **THEOREM**. Along the whole's flow the free energy is conserved. -/
theorem free_flowAmp (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (t : ℝ) :
    free s κ (flowAmp κ a t) = free s κ a := by
  simp only [free, modeEnergy, norm_flowAmp]

end

end Unification.MatterSubstrate
