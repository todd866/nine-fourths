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

end

end Unification.MatterSubstrate
