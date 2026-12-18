import Unification.PrimeCollapse
import Unification.FoldClock
import Unification.RegistrationCoreKinematics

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

**§2. The count a pattern keeps, rest and motion.** One tick is one full turn of a mode's phase
(the mode's own return to alignment). The record counts the turns of the modes whose phase it reads
(`turnRate`, `countRate`, `recordCount`); the pattern's own count reads all of its modes
(`fullRate`).
* `countRate_eq_zero_iff_tied` (the dividing statement): the record keeps no count of a pattern
  exactly when none of its energy is tied up. Light, in premise 15's sense, is the case with none.
* `tied_eq_action_mul_count`: with one action `J` per mode, tied-up energy `= 2πJ ×` the record's
  count rate: energy is the price of a tick (action `2πJ`) times the tick rate.
* `count_not_proportional`: without a fixed action the count is not proportional to the tied-up
  energy (doubling the amplitudes keeps the count and quadruples the energy).
* `countRate_le_fullRate`, `countRate_eq_fullRate_iff`, `energy_eq_action_mul_fullRate`: the record
  counts a pattern at most at its own rate, at its own rate exactly when it reads all its modes;
  the own energy is `2πJ` times the own count rate (READING: the rest energy).
* COMPARISON, under the **NAMED HYPOTHESIS** `CountRatioIsProperRate` (the ratio of the two counts
  is the proper rate `√(1 − v²)` of a clock moving at `v`): `recordCount_eq_inertialCount`,
  `energy_momentum` (`E² = m² + p²` with `E = m/√(1 − v²)`, `p = Ev`, and tied-up energy times `E`
  is `m²`), `no_count_lightlike` (no count with modes present forces `|v| = 1`).

**§3a. Tying up a pattern lowers the record's own count rate.** The record's own count is its fold
count (`FoldClock.foldCount`). With one fold shape `φ` per prime (`prodBump`):
* `foldRate_prodBump`: a cut reading `|s|` primes folds at `(∫ φ)^|s|`.
* `tied_tieCut`, `foldRate_tieCut`, `foldRate_tieCut_lt`: the cut that ties a pattern up folds at
  `(∫ φ)^n` times the old rate, `n` the primes the pattern adds; strictly slower when the pattern
  had free energy and `∫ φ < 1`.
* `card_new_le`: for modes with no negative exponent and fixed action `J`, `n log 2 ≤ free / J`:
  the rate falls at most exponentially in the energy that becomes tied.
* `lowering_not_monotone`: the lowering counts primes, not energy (`2¹⁰` against `2·3`).

READING (not proved): premise 1 says clock rates depend on mass and energy; here the record's own
count runs slower where it must read the primes of the matter it ties up. The model has no
positions, so this is a count rate of a cut, not a lapse field on a region.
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

/-! ### Conservation: every reversible evolution that conserves the energy -/

section Unitary

variable [DecidableEq ι]

/-- The frequency matrix: the generator of the whole's flow on the modes. -/
def freqMat (κ : ι → Nat.Primes →₀ ℤ) : Matrix ι ι ℂ := diagonal fun i => (frequency (κ i) : ℂ)

/-- A reversible evolution `a ↦ U a` of the amplitudes (`Uᴴ U = 1`) that conserves the energy
form (`Uᴴ D U = D`, `D` the frequency matrix). By polarisation this is the same as conserving the
energy of every pattern; it is stated in matrix form. -/
def EnergyConserving (κ : ι → Nat.Primes →₀ ℤ) (U : Matrix ι ι ℂ) : Prop :=
  Uᴴ * U = 1 ∧ Uᴴ * freqMat κ * U = freqMat κ

/-- **THEOREM**. An energy-conserving reversible evolution commutes with the frequency matrix. -/
theorem commute_of_energyConserving {κ : ι → Nat.Primes →₀ ℤ} {U : Matrix ι ι ℂ}
    (h : EnergyConserving κ U) : U * freqMat κ = freqMat κ * U := by
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp h.1
  have e : freqMat κ * U = U * (Uᴴ * freqMat κ * U) := by
    rw [← mul_assoc, ← mul_assoc, hUU, one_mul]
  rw [h.2] at e
  exact e.symm

/-- **THEOREM** (only equal frequencies are connected). An energy-conserving reversible evolution
has no amplitude between two modes of different frequency. -/
theorem entry_eq_zero_of_energyConserving {κ : ι → Nat.Primes →₀ ℤ} {U : Matrix ι ι ℂ}
    (h : EnergyConserving κ U) {i j : ι} (hij : frequency (κ i) ≠ frequency (κ j)) :
    U i j = 0 := by
  have e := congrFun (congrFun (commute_of_energyConserving h) i) j
  simp only [freqMat, mul_diagonal, diagonal_mul] at e
  have hne : (frequency (κ j) : ℂ) - frequency (κ i) ≠ 0 :=
    sub_ne_zero.2 fun h' => hij (Complex.ofReal_injective h').symm
  have : U i j * ((frequency (κ j) : ℂ) - frequency (κ i)) = 0 := by rw [mul_sub, e]; ring
  exact (mul_eq_zero.1 this).resolve_right hne

/-- **THEOREM** (only equal characters are connected). An energy-conserving reversible evolution
only connects modes with the same character: different characters have different frequencies
(`PrimeDuality.frequency_injective`, the rational independence of the `log p`). -/
theorem character_eq_of_entry {κ : ι → Nat.Primes →₀ ℤ} {U : Matrix ι ι ℂ}
    (h : EnergyConserving κ U) {i j : ι} (hU : U i j ≠ 0) : κ i = κ j :=
  frequency_injective (by_contra fun hne => hU (entry_eq_zero_of_energyConserving h hne))

/-- A weighted sum of actions. -/
def wsum (w : ι → ℝ) (a : ι → ℂ) : ℝ := ∑ i, w i * ‖a i‖ ^ 2

theorem wsum_eq (w : ι → ℝ) (a : ι → ℂ) :
    ((wsum w a : ℝ) : ℂ) = star a ⬝ᵥ (diagonal (fun i => (w i : ℂ)) *ᵥ a) := by
  simp only [wsum, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul']
  simp only [RCLike.star_def]
  ring

/-- **THEOREM**. A unitary that commutes with a real diagonal weight conserves the weighted sum of
actions. -/
theorem wsum_unitary {w : ι → ℝ} {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1)
    (hc : U * diagonal (fun i => (w i : ℂ)) = diagonal (fun i => (w i : ℂ)) * U) (a : ι → ℂ) :
    wsum w (U *ᵥ a) = wsum w a := by
  apply Complex.ofReal_injective
  rw [wsum_eq, wsum_eq, mulVec_mulVec, ← hc, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec,
    vecMul_vecMul, hU, vecMul_one]

theorem commute_weight {κ : ι → Nat.Primes →₀ ℤ} {U : Matrix ι ι ℂ} (h : EnergyConserving κ U)
    (w : ι → ℝ) (hw : ∀ i j, κ i = κ j → w i = w j) :
    U * diagonal (fun i => (w i : ℂ)) = diagonal (fun i => (w i : ℂ)) * U := by
  ext i j
  simp only [mul_diagonal, diagonal_mul]
  by_cases hU : U i j = 0
  · simp [hU]
  · rw [hw i j (character_eq_of_entry h hU)]; ring

theorem tied_eq_wsum (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) :
    tied s κ a = wsum (fun i => if Registered s κ i then frequency (κ i) else 0) a := by
  simp only [tied, sum_filter, wsum, modeEnergy]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem energy_eq_wsum (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) :
    energy κ a = wsum (fun i => frequency (κ i)) a := rfl

/-- **THEOREM**. An energy-conserving reversible evolution conserves the pattern's energy. -/
theorem energy_conserved {κ : ι → Nat.Primes →₀ ℤ} {U : Matrix ι ι ℂ} (h : EnergyConserving κ U)
    (a : ι → ℂ) : energy κ (U *ᵥ a) = energy κ a := by
  rw [energy_eq_wsum, energy_eq_wsum]
  exact wsum_unitary h.1 (commute_weight h _ fun i j hij => by rw [hij]) a

/-- **THEOREM** (the split does not move under reversible evolution). Every reversible evolution of
the amplitudes that conserves the energy conserves the tied-up energy. -/
theorem tied_conserved {κ : ι → Nat.Primes →₀ ℤ} {U : Matrix ι ι ℂ} (h : EnergyConserving κ U)
    (s : Finset Nat.Primes) (a : ι → ℂ) : tied s κ (U *ᵥ a) = tied s κ a := by
  rw [tied_eq_wsum, tied_eq_wsum]
  refine wsum_unitary h.1 (commute_weight h _ fun i j hij => ?_) a
  exact if_congr (by simp only [Registered, hij]) (by rw [hij]) rfl

/-- **THEOREM**. Every reversible evolution that conserves the energy conserves the free energy. -/
theorem free_conserved {κ : ι → Nat.Primes →₀ ℤ} {U : Matrix ι ι ℂ} (h : EnergyConserving κ U)
    (s : Finset Nat.Primes) (a : ι → ℂ) : free s κ (U *ᵥ a) = free s κ a := by
  have h1 := tied_add_free s κ (U *ᵥ a)
  have h2 := tied_add_free s κ a
  rw [tied_conserved h, energy_conserved h] at h1
  linarith

end Unitary

/-! ### The split moves when the record's cut grows -/

/-- **THEOREM**. For modes of positive frequency, a larger cut ties up at least as much energy. -/
theorem tied_mono {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) {s S : Finset Nat.Primes}
    (hsS : s ⊆ S) (a : ι → ℂ) : tied s κ a ≤ tied S κ a := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => modeEnergy_nonneg hκ a i
  intro i hi
  simp only [mem_filter, mem_univ, true_and, Registered] at hi ⊢
  exact hi.trans (by exact_mod_cast hsS)

/-- **THEOREM** (absorption into the record). When the cut grows from `s` to `S`, the tied-up energy
gains exactly what the free energy loses. -/
theorem absorb (s S : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) :
    tied S κ a - tied s κ a = free s κ a - free S κ a := by
  linarith [tied_add_free s κ a, tied_add_free S κ a]

/-- **THEOREM**. A cut that registers every mode ties up the whole energy of the pattern. -/
theorem tied_eq_energy {S : Finset Nat.Primes} {κ : ι → Nat.Primes →₀ ℤ}
    (hS : ∀ i, Registered S κ i) (a : ι → ℂ) : tied S κ a = energy κ a := by
  rw [tied, filter_true_of_mem fun i _ => hS i, energy]

/-! ### The energy hypothesis is needed: a swap moves the split -/

/-- The prime `2`. -/
def p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
/-- The prime `3`. -/
def p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩

/-- Two modes: the prime oscillators `2` and `3`. -/
def twoModes : Fin 2 → Nat.Primes →₀ ℤ := ![Finsupp.single p₂ 1, Finsupp.single p₃ 1]

/-- The swap of the two modes. -/
def swapU : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- **THEOREM** (counterexample). The swap of the oscillator `3` (not read by the cut `{2}`) with
the oscillator `2` (read by it) is reversible and moves the pattern `(0, 1)` from no tied-up energy
to tied-up energy `log 2`; it does not conserve the energy. -/
theorem swap_moves_split :
    swapUᴴ * swapU = 1 ∧ ¬ EnergyConserving twoModes swapU ∧
      tied {p₂} twoModes ![0, 1] = 0 ∧ tied {p₂} twoModes (swapU *ᵥ ![0, 1]) = Real.log 2 := by
  have h23 : p₂ ≠ p₃ := by decide
  have hreg0 : Registered {p₂} twoModes 0 := by
    simp [Registered, twoModes, Finsupp.support_single]
  have hreg1 : ¬ Registered {p₂} twoModes 1 := by
    simp [Registered, twoModes, Finsupp.support_single, h23.symm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [swapU, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have hk := character_eq_of_entry h (i := 0) (j := 1) (by simp [swapU])
    have := congrArg (fun k : Nat.Primes →₀ ℤ => k p₂) hk
    simp [twoModes, h23.symm] at this
  · simp [tied, sum_filter, Fin.sum_univ_two, hreg0, hreg1, modeEnergy]
  · have hv : swapU *ᵥ ![0, 1] = ![1, 0] := by
      ext i; fin_cases i <;> simp [swapU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hv, tied, sum_filter, Fin.sum_univ_two, if_pos hreg0, if_neg hreg1]
    simp only [modeEnergy, twoModes, frequency_eq_sum, Matrix.cons_val_zero]
    rw [Finsupp.sum_single_index (by simp)]
    simp [p₂]

/-! ## §2. The count a pattern keeps in the record; rest and motion -/

/-- The turns per unit label of mode `i` as the record reads it: `ω_i / 2π` when the mode's phase
is a function of the record's state (it factors through `cutProj s`), and `0` when it is not. One
tick is one full turn of the phase, the mode's own return to alignment. -/
def turnRate (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (i : ι) : ℝ :=
  if ∃ g : (s → Phase) → Circle, primeChar (κ i) = g ∘ cutProj s then
    frequency (κ i) / (2 * Real.pi) else 0

/-- The count rate the record keeps of a pattern: the turns per label of the modes it carries
(nonzero amplitude) whose phase the record reads. -/
def countRate (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => a i ≠ 0), turnRate s κ i

/-- The pattern's own count rate: the turns per label of all the modes it carries, as a cut that
reads all of them counts them. -/
def fullRate (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => a i ≠ 0), frequency (κ i) / (2 * Real.pi)

theorem turnRate_eq (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (i : ι) :
    turnRate s κ i = if Registered s κ i then frequency (κ i) / (2 * Real.pi) else 0 := by
  unfold turnRate
  exact if_congr (registered_iff_readable s κ i).symm rfl rfl

theorem turnRate_nonneg {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) (s : Finset Nat.Primes)
    (i : ι) : 0 ≤ turnRate s κ i := by
  rw [turnRate_eq]; split_ifs
  · exact div_nonneg (hκ i).le (by positivity)
  · exact le_refl 0

theorem countRate_nonneg {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) (s : Finset Nat.Primes)
    (a : ι → ℂ) : 0 ≤ countRate s κ a :=
  sum_nonneg fun i _ => turnRate_nonneg hκ s i

/-- The record's count of a pattern along the labels of the whole's history, a `TickCount`. -/
def recordCount {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) (s : Finset Nat.Primes)
    (a : ι → ℂ) : RegistrationCore.TickCount ℝ :=
  ⟨fun t => countRate s κ a * t, fun _ _ h => mul_le_mul_of_nonneg_left h (countRate_nonneg hκ s a)⟩

/-- **THEOREM**. For modes of positive frequency, a pattern has no tied-up energy exactly when it
has zero amplitude on every registered mode. -/
theorem tied_eq_zero_iff {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) (s : Finset Nat.Primes)
    (a : ι → ℂ) : tied s κ a = 0 ↔ ∀ i, Registered s κ i → a i = 0 := by
  rw [tied, sum_eq_zero_iff_of_nonneg fun i _ => modeEnergy_nonneg hκ a i]
  simp only [mem_filter, mem_univ, true_and, modeEnergy]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [mul_eq_zero, or_iff_right (hκ i).ne', pow_eq_zero_iff two_ne_zero, norm_eq_zero]

/-- **THEOREM**. For modes of positive frequency, the record keeps no count of a pattern exactly when
the pattern has zero amplitude on every registered mode. -/
theorem countRate_eq_zero_iff {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ)
    (s : Finset Nat.Primes) (a : ι → ℂ) : countRate s κ a = 0 ↔ ∀ i, Registered s κ i → a i = 0 := by
  rw [countRate, sum_eq_zero_iff_of_nonneg fun i _ => turnRate_nonneg hκ s i]
  simp only [mem_filter, mem_univ, true_and, turnRate_eq]
  refine forall_congr' fun i => ?_
  by_cases hr : Registered s κ i
  · simp only [hr, if_true, forall_const]
    have : frequency (κ i) / (2 * Real.pi) ≠ 0 := div_ne_zero (hκ i).ne' (by positivity)
    tauto
  · simp [hr]

/-- **THEOREM** (the dividing statement). For modes of positive frequency, the record keeps a count
of a pattern exactly when some of its energy is tied up: count rate `0` iff tied-up energy `0`.
A pattern with none tied up keeps no count in the record (light, premise 15); one with some does. -/
theorem countRate_eq_zero_iff_tied {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ)
    (s : Finset Nat.Primes) (a : ι → ℂ) : countRate s κ a = 0 ↔ tied s κ a = 0 := by
  rw [countRate_eq_zero_iff hκ, tied_eq_zero_iff hκ]

/-- **THEOREM** (tied-up energy is action per tick times tick rate). If every mode the pattern
carries has the same action `J = ‖a i‖²`, the tied-up energy is `2πJ` times the record's count rate
of the pattern: the price of one tick (one turn) is the action `2πJ`. -/
theorem tied_eq_action_mul_count {κ : ι → Nat.Primes →₀ ℤ} (s : Finset Nat.Primes) {a : ι → ℂ}
    {J : ℝ} (hJ : ∀ i, a i ≠ 0 → ‖a i‖ ^ 2 = J) :
    tied s κ a = 2 * Real.pi * J * countRate s κ a := by
  rw [countRate, mul_sum, tied, sum_filter, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [turnRate_eq, modeEnergy]
  by_cases ha : a i = 0
  · simp [ha]
  · simp only [ha, not_false_eq_true, if_true, hJ i ha]
    split_ifs
    · field_simp
    · simp

/-- **THEOREM**. Scaling the amplitudes by `c ≠ 0` leaves the count unchanged. -/
theorem countRate_smul (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) {c : ℂ}
    (hc : c ≠ 0) : countRate s κ (c • a) = countRate s κ a := by
  simp only [countRate, Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]

/-- **THEOREM**. Scaling the amplitudes by `c` scales the tied-up energy by `‖c‖²`. -/
theorem tied_smul (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (c : ℂ) :
    tied s κ (c • a) = ‖c‖ ^ 2 * tied s κ a := by
  simp only [tied, modeEnergy, mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- **THEOREM** (obstruction: the count is not proportional to the tied-up energy in general). For
modes of positive frequency and a pattern with tied-up energy, doubling the amplitudes keeps the
count and multiplies the tied-up energy by four. Proportionality holds exactly under a fixed action
per mode (`tied_eq_action_mul_count`); the fixed action is an input, not derived here. -/
theorem count_not_proportional {κ : ι → Nat.Primes →₀ ℤ} (s : Finset Nat.Primes) (a : ι → ℂ)
    (ht : 0 < tied s κ a) :
    countRate s κ ((2 : ℂ) • a) = countRate s κ a ∧ tied s κ ((2 : ℂ) • a) = 4 * tied s κ a ∧
      tied s κ ((2 : ℂ) • a) ≠ tied s κ a := by
  have h4 : tied s κ ((2 : ℂ) • a) = 4 * tied s κ a := by rw [tied_smul]; norm_num
  refine ⟨countRate_smul s κ a two_ne_zero, h4, ?_⟩
  rw [h4]; intro h; linarith

/-! ### Rest: the pattern's own count, and the part the record reads -/

/-- **THEOREM**. For modes of positive frequency, the record's count rate of a pattern is at most
the pattern's own count rate. -/
theorem countRate_le_fullRate {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ)
    (s : Finset Nat.Primes) (a : ι → ℂ) : countRate s κ a ≤ fullRate κ a := by
  refine sum_le_sum fun i _ => ?_
  rw [turnRate_eq]; split_ifs
  · exact le_refl _
  · exact div_nonneg (hκ i).le (by positivity)

/-- **THEOREM**. For modes of positive frequency, the record counts a pattern at the pattern's own
rate exactly when it registers every mode the pattern carries. -/
theorem countRate_eq_fullRate_iff {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ)
    (s : Finset Nat.Primes) (a : ι → ℂ) :
    countRate s κ a = fullRate κ a ↔ ∀ i, a i ≠ 0 → Registered s κ i := by
  have hle : ∀ i ∈ univ.filter (fun i => a i ≠ 0),
      turnRate s κ i ≤ frequency (κ i) / (2 * Real.pi) := fun i _ => by
    rw [turnRate_eq]; split_ifs
    · exact le_refl _
    · exact div_nonneg (hκ i).le (by positivity)
  rw [countRate, fullRate, eq_comm, ← sub_eq_zero, ← sum_sub_distrib,
    sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (hle i hi)]
  simp only [mem_filter, mem_univ, true_and, turnRate_eq]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  split_ifs with hr
  · simp [hr]
  · have : frequency (κ i) / (2 * Real.pi) ≠ 0 := div_ne_zero (hκ i).ne' (by positivity)
    simp [hr, this]

/-- **THEOREM**. With a fixed action `J` per mode, the pattern's own energy is `2πJ` times its own
count rate. READING: this is its rest energy, the energy of its count in its own count. -/
theorem energy_eq_action_mul_fullRate {κ : ι → Nat.Primes →₀ ℤ} {a : ι → ℂ} {J : ℝ}
    (hJ : ∀ i, a i ≠ 0 → ‖a i‖ ^ 2 = J) : energy κ a = 2 * Real.pi * J * fullRate κ a := by
  rw [fullRate, mul_sum, energy, ← sum_filter_add_sum_filter_not univ (fun i => a i ≠ 0)]
  have h0 : ∑ i ∈ univ.filter (fun i => ¬ a i ≠ 0), modeEnergy κ a i = 0 :=
    sum_eq_zero fun i hi => by
      simp only [mem_filter, mem_univ, true_and, not_not] at hi; simp [modeEnergy, hi]
  rw [h0, add_zero]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi
  rw [modeEnergy, hJ i hi]; field_simp

/-! ### Motion relative to a record: COMPARISON with the clock-ratio theorems -/

open RegistrationCore.Kinematics in
/-- **NAMED HYPOTHESIS** (motion is the ratio of counts). The record's count rate of the pattern is
the pattern's own count rate times the proper rate `√(1 − v²)` of a clock moving at `v` relative to
the record. Nothing in §1–§2 derives `v`; this names how a velocity is read off two counts. -/
def CountRatioIsProperRate (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (v : ℝ) :
    Prop :=
  countRate s κ a = properRate v * fullRate κ a

open RegistrationCore.Kinematics in
/-- **THEOREM** (COMPARISON: the record's count is an inertial clock's count). Under
`CountRatioIsProperRate`, with own count rate `1/τ₀ > 0`, the record's count of the pattern is
`Kinematics.inertialCount v τ₀`, the count of a clock moving at `v`, so the time-dilation,
reciprocity and twin theorems of `RegistrationCoreKinematics` apply to it. -/
theorem recordCount_eq_inertialCount {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ)
    {s : Finset Nat.Primes} {a : ι → ℂ} {v : ℝ} (h : CountRatioIsProperRate s κ a v)
    (hpos : 0 < fullRate κ a) (t : ℝ) :
    (recordCount hκ s a).count t =
      (inertialCount v (fullRate κ a)⁻¹ (inv_pos.2 hpos)).count t := by
  change countRate s κ a * t = t * properRate v / (fullRate κ a)⁻¹
  rw [h, div_inv_eq_mul]; ring

open RegistrationCore.Kinematics in
/-- **THEOREM** (COMPARISON: `E² = m² + p²` as a corollary of counts). Let `m` be the pattern's own
energy, `2πJ` times its own count rate. Under `CountRatioIsProperRate` with `|v| < 1`, put
`E = m / √(1 − v²)` and `p = E v`. Then `E² = m² + p²`, and the record's tied-up energy times `E`
is `m²`. These match the textbook energy–momentum relation; `E` and `p` are defined here from the
two counts and `v`, so the relation is a corollary, not a derivation of momentum. -/
theorem energy_momentum {κ : ι → Nat.Primes →₀ ℤ} {s : Finset Nat.Primes} {a : ι → ℂ} {J v : ℝ}
    (hJ : ∀ i, a i ≠ 0 → ‖a i‖ ^ 2 = J) (h : CountRatioIsProperRate s κ a v) (hv : |v| < 1) :
    let m := energy κ a
    let E := m / properRate v
    E ^ 2 = m ^ 2 + (E * v) ^ 2 ∧ tied s κ a * E = m ^ 2 := by
  intro m E
  have hp := properRate_pos hv
  have hsq := properRate_sq hv.le
  refine ⟨?_, ?_⟩
  · have : E ^ 2 * (1 - v ^ 2) = m ^ 2 := by
      simp only [E]; rw [← hsq, div_pow]; field_simp
    linarith [this]
  · simp only [E, m]
    rw [tied_eq_action_mul_count s hJ, h, energy_eq_action_mul_fullRate hJ]
    field_simp

open RegistrationCore.Kinematics in
/-- **THEOREM** (COMPARISON: no count is the light-like case). If a pattern carries modes
(own count rate `> 0`) and the record keeps no count of it, then any `v` with `|v| ≤ 1` satisfying
`CountRatioIsProperRate` has `|v| = 1`: the case of `Kinematics.lightlike_count`. -/
theorem no_count_lightlike {κ : ι → Nat.Primes →₀ ℤ} {s : Finset Nat.Primes} {a : ι → ℂ} {v : ℝ}
    (h : CountRatioIsProperRate s κ a v) (hpos : 0 < fullRate κ a) (h0 : countRate s κ a = 0)
    (hv : |v| ≤ 1) : |v| = 1 := by
  rcases hv.lt_or_eq with hlt | heq
  · have := mul_pos (properRate_pos hlt) hpos
    rw [CountRatioIsProperRate, h0] at h
    linarith
  · exact heq

/-! ## §3a. Tying up a pattern lowers the record's own count rate -/

section Fold

open FoldClock

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The fold of a cut with the same tolerance shape `φ` on every prime it reads:
`f(y) = ∏_{p ∈ s} φ(y_p)`. -/
def prodBump (φ : C(Phase, ℝ)) (h0 : ∀ y, 0 ≤ φ y) (hpos : 0 < φ 0) (s : Finset Nat.Primes) :
    Bump s where
  f := ⟨fun y => ∏ p, φ (y p), continuous_finsetProd _ fun p _ => φ.continuous.comp (continuous_apply p)⟩
  nonneg y := prod_nonneg fun p _ => h0 _
  pos := prod_pos fun p _ => by simpa using hpos

/-- The fold rate of one prime with shape `φ`: `∫ φ` against the normalised circle measure. -/
def shapeRate (φ : C(Phase, ℝ)) : ℝ := ∫ θ, φ θ ∂AddCircle.haarAddCircle

/-- **THEOREM**. A cut reading `|s|` primes with one shape `φ` folds at rate `(∫ φ)^|s|`. -/
theorem foldRate_prodBump (φ : C(Phase, ℝ)) (h0 : ∀ y, 0 ≤ φ y) (hpos : 0 < φ 0)
    (s : Finset Nat.Primes) : foldRate s (prodBump φ h0 hpos s) = shapeRate φ ^ s.card := by
  rw [integral_proj, cutHaar]
  change ∫ y : s → Phase, ∏ p, φ (y p) ∂Measure.pi (fun _ => AddCircle.haarAddCircle) = _
  rw [integral_fintype_prod_eq_pow, Fintype.card_coe, shapeRate]

theorem shapeRate_pos (φ : C(Phase, ℝ)) (h0 : ∀ y, 0 ≤ φ y) (hpos : 0 < φ 0) : 0 < shapeRate φ := by
  have := foldRate_pos {p₂} (prodBump φ h0 hpos {p₂})
  rwa [foldRate_prodBump, card_singleton, pow_one] at this

/-- The cut that ties up the whole pattern: `s` and every prime of every mode the pattern
carries. -/
def tieCut (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) : Finset Nat.Primes :=
  s ∪ (univ.filter (fun i => a i ≠ 0)).biUnion fun i => (κ i).support

theorem subset_tieCut (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) :
    s ⊆ tieCut s κ a := subset_union_left

/-- **THEOREM**. The cut `tieCut s κ a` ties up the pattern's whole energy. -/
theorem tied_tieCut (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) :
    tied (tieCut s κ a) κ a = energy κ a := by
  rw [← tied_add_free (tieCut s κ a) κ a, left_eq_add]
  refine sum_eq_zero fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hi
  by_cases ha : a i = 0
  · simp [modeEnergy, ha]
  · exfalso; apply hi
    intro p hp
    exact mem_union_right _ (mem_biUnion.2 ⟨i, by simp [ha], hp⟩)

/-- **THEOREM** (the record's count rate falls by one factor per prime it must read). Tying up the
pattern multiplies the record's fold rate by `(∫ φ)^n`, `n` the number of primes the pattern adds to
the cut. -/
theorem foldRate_tieCut (φ : C(Phase, ℝ)) (h0 : ∀ y, 0 ≤ φ y) (hpos : 0 < φ 0)
    (s : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) :
    foldRate (tieCut s κ a) (prodBump φ h0 hpos _) =
      foldRate s (prodBump φ h0 hpos s) * shapeRate φ ^ (tieCut s κ a \ s).card := by
  rw [foldRate_prodBump, foldRate_prodBump, ← pow_add,
    ← card_sdiff_add_card_eq_card (subset_tieCut s κ a), add_comm]

/-- **THEOREM** (tying up lowers the rate). If the fold shape has rate `∫ φ < 1` (a fold of
tolerance narrower than the whole circle) and the pattern has free energy in the cut `s` (modes of
positive frequency), then the cut that ties it up folds strictly more slowly than `s`. -/
theorem foldRate_tieCut_lt (φ : C(Phase, ℝ)) (h0 : ∀ y, 0 ≤ φ y) (hpos : 0 < φ 0)
    (h1 : shapeRate φ < 1) {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ) (s : Finset Nat.Primes)
    (a : ι → ℂ) (hfree : 0 < free s κ a) :
    foldRate (tieCut s κ a) (prodBump φ h0 hpos _) < foldRate s (prodBump φ h0 hpos s) := by
  rw [foldRate_tieCut]
  have hn : (tieCut s κ a \ s).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : tieCut s κ a ⊆ s := fun p hp => by
      by_contra hps; exact (notMem_empty p) (hne ▸ mem_sdiff.2 ⟨hp, hps⟩)
    have : free s κ a = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      by_cases ha : a i = 0
      · simp [modeEnergy, ha]
      · exfalso; apply hi
        intro p hp
        exact hsub (mem_union_right _ (mem_biUnion.2 ⟨i, by simp [ha], hp⟩))
    linarith
  have hr := foldRate_pos s (prodBump φ h0 hpos s)
  have hc := shapeRate_pos φ h0 hpos
  have : shapeRate φ ^ (tieCut s κ a \ s).card < 1 :=
    pow_lt_one₀ hc.le h1 (card_pos.2 hn).ne'
  nlinarith

/-- **THEOREM**. A mode with no negative exponent reads at most `ω / log 2` primes. -/
theorem card_support_mul_log_two_le {k : Nat.Primes →₀ ℤ} (hnn : ∀ p, 0 ≤ k p) :
    (k.support.card : ℝ) * Real.log 2 ≤ frequency k := by
  rw [frequency_eq_sum, Finsupp.sum, card_eq_sum_ones, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hk1 : (1 : ℝ) ≤ k p := by
    have : (0 : ℤ) < k p := lt_of_le_of_ne (hnn p) (Ne.symm (Finsupp.mem_support_iff.1 hp))
    exact_mod_cast this
  have hl : Real.log 2 ≤ Real.log (p.val : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast p.2.two_le)
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  push_cast
  nlinarith

/-- **THEOREM** (the lowering is bounded by the free energy). For modes with no negative exponent
and a fixed action `J > 0` per mode, the number `n` of primes the pattern adds to the cut satisfies
`n log 2 ≤ (free energy) / J`. With `foldRate_tieCut`, the rate falls by a factor `(∫ φ)^n` with
`n ≤ free / (J log 2)`: at most exponentially in the energy that is tied up. -/
theorem card_new_le {κ : ι → Nat.Primes →₀ ℤ} (hnn : ∀ i p, 0 ≤ (κ i) p) (s : Finset Nat.Primes)
    {a : ι → ℂ} {J : ℝ} (hJpos : 0 < J) (hJ : ∀ i, a i ≠ 0 → ‖a i‖ ^ 2 = J) :
    ((tieCut s κ a \ s).card : ℝ) * Real.log 2 ≤ free s κ a / J := by
  set F := univ.filter (fun i => a i ≠ 0 ∧ ¬ Registered s κ i)
  have hsub : tieCut s κ a \ s ⊆ F.biUnion fun i => (κ i).support := by
    intro p hp
    rcases mem_sdiff.1 hp with ⟨hp1, hp2⟩
    rcases mem_union.1 hp1 with h | h
    · exact absurd h hp2
    · obtain ⟨i, hi, hpi⟩ := mem_biUnion.1 h
      simp only [mem_filter, mem_univ, true_and] at hi
      refine mem_biUnion.2 ⟨i, ?_, hpi⟩
      simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨hi, fun hr => hp2 (by exact_mod_cast hr hpi)⟩
  have hcard : ((tieCut s κ a \ s).card : ℝ) ≤ ∑ i ∈ F, ((κ i).support.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hfree : free s κ a = J * ∑ i ∈ F, frequency (κ i) := by
    rw [free, mul_sum, ← sum_filter_add_sum_filter_not (univ.filter fun i => ¬ Registered s κ i)
      (fun i => a i ≠ 0)]
    have h0 : ∑ i ∈ (univ.filter fun i => ¬ Registered s κ i).filter (fun i => ¬ a i ≠ 0),
        modeEnergy κ a i = 0 := sum_eq_zero fun i hi => by
      simp only [mem_filter, not_not] at hi; simp [modeEnergy, hi.2]
    rw [h0, add_zero, filter_filter]
    have hF : (univ.filter fun i => ¬ Registered s κ i ∧ a i ≠ 0) = F := by
      ext i; simp [F, and_comm]
    rw [hF]
    refine sum_congr rfl fun i hi => ?_
    simp only [F, mem_filter, mem_univ, true_and] at hi
    rw [modeEnergy, hJ i hi.1]; ring
  rw [hfree, mul_div_cancel_left₀ _ hJpos.ne']
  calc ((tieCut s κ a \ s).card : ℝ) * Real.log 2
      ≤ (∑ i ∈ F, ((κ i).support.card : ℝ)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hcard (Real.log_nonneg (by norm_num))
    _ = ∑ i ∈ F, ((κ i).support.card : ℝ) * Real.log 2 := sum_mul _ _ _
    _ ≤ _ := sum_le_sum fun i _ => card_support_mul_log_two_le (hnn i)

/-- **THEOREM** (obstruction: the lowering is not monotone in the energy). From the empty cut, the
mode `2¹⁰` (energy `10 log 2`, one prime) carries more energy than the mode `2·3` (energy `log 6`,
two primes), and ties up fewer primes: the lowering counts primes, not energy. -/
theorem lowering_not_monotone :
    frequency (Finsupp.single p₂ 10) > frequency (Finsupp.single p₂ 1 + Finsupp.single p₃ 1) ∧
      (Finsupp.single p₂ (10 : ℤ)).support.card <
        (Finsupp.single p₂ (1 : ℤ) + Finsupp.single p₃ 1).support.card := by
  have h23 : p₂ ≠ p₃ := by decide
  refine ⟨?_, ?_⟩
  · simp only [frequency_eq_sum]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [p₂, p₃, Int.cast_ofNat, Int.cast_one, one_mul]
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · have h10 : (10 : ℤ) ≠ 0 := by norm_num
    have h1 : (1 : ℤ) ≠ 0 := one_ne_zero
    have hdisj : Disjoint (Finsupp.single p₂ (1 : ℤ)).support (Finsupp.single p₃ (1 : ℤ)).support := by
      rw [Finsupp.support_single _ h1, Finsupp.support_single _ h1]; simp [h23]
    rw [Finsupp.support_single _ h10, Finsupp.support_add_eq hdisj, Finsupp.support_single _ h1,
      Finsupp.support_single _ h1]
    simp [h23]

end Fold

end

end Unification.MatterSubstrate

#print axioms Unification.MatterSubstrate.tied_add_free
#print axioms Unification.MatterSubstrate.modeEnergy_nonneg
#print axioms Unification.MatterSubstrate.tied_nonneg
#print axioms Unification.MatterSubstrate.free_nonneg
#print axioms Unification.MatterSubstrate.frequency_pos_of_nonneg
#print axioms Unification.MatterSubstrate.tied_sumElim
#print axioms Unification.MatterSubstrate.integrable_char
#print axioms Unification.MatterSubstrate.collapse_pattern
#print axioms Unification.MatterSubstrate.energy_registeredPart
#print axioms Unification.MatterSubstrate.registered_iff_readable
#print axioms Unification.MatterSubstrate.pattern_flow
#print axioms Unification.MatterSubstrate.norm_flowAmp
#print axioms Unification.MatterSubstrate.tied_flowAmp
#print axioms Unification.MatterSubstrate.free_flowAmp
#print axioms Unification.MatterSubstrate.commute_of_energyConserving
#print axioms Unification.MatterSubstrate.entry_eq_zero_of_energyConserving
#print axioms Unification.MatterSubstrate.character_eq_of_entry
#print axioms Unification.MatterSubstrate.wsum_eq
#print axioms Unification.MatterSubstrate.wsum_unitary
#print axioms Unification.MatterSubstrate.commute_weight
#print axioms Unification.MatterSubstrate.tied_eq_wsum
#print axioms Unification.MatterSubstrate.energy_eq_wsum
#print axioms Unification.MatterSubstrate.energy_conserved
#print axioms Unification.MatterSubstrate.tied_conserved
#print axioms Unification.MatterSubstrate.free_conserved
#print axioms Unification.MatterSubstrate.tied_mono
#print axioms Unification.MatterSubstrate.absorb
#print axioms Unification.MatterSubstrate.tied_eq_energy
#print axioms Unification.MatterSubstrate.swap_moves_split
#print axioms Unification.MatterSubstrate.turnRate_eq
#print axioms Unification.MatterSubstrate.turnRate_nonneg
#print axioms Unification.MatterSubstrate.countRate_nonneg
#print axioms Unification.MatterSubstrate.tied_eq_zero_iff
#print axioms Unification.MatterSubstrate.countRate_eq_zero_iff
#print axioms Unification.MatterSubstrate.countRate_eq_zero_iff_tied
#print axioms Unification.MatterSubstrate.tied_eq_action_mul_count
#print axioms Unification.MatterSubstrate.countRate_smul
#print axioms Unification.MatterSubstrate.tied_smul
#print axioms Unification.MatterSubstrate.count_not_proportional
#print axioms Unification.MatterSubstrate.countRate_le_fullRate
#print axioms Unification.MatterSubstrate.countRate_eq_fullRate_iff
#print axioms Unification.MatterSubstrate.energy_eq_action_mul_fullRate
#print axioms Unification.MatterSubstrate.recordCount_eq_inertialCount
#print axioms Unification.MatterSubstrate.energy_momentum
#print axioms Unification.MatterSubstrate.no_count_lightlike
#print axioms Unification.MatterSubstrate.foldRate_prodBump
#print axioms Unification.MatterSubstrate.shapeRate_pos
#print axioms Unification.MatterSubstrate.subset_tieCut
#print axioms Unification.MatterSubstrate.tied_tieCut
#print axioms Unification.MatterSubstrate.foldRate_tieCut
#print axioms Unification.MatterSubstrate.foldRate_tieCut_lt
#print axioms Unification.MatterSubstrate.card_support_mul_log_two_le
#print axioms Unification.MatterSubstrate.card_new_le
#print axioms Unification.MatterSubstrate.lowering_not_monotone
