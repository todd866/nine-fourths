import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin

/-!
# What a collapse costs, and why a count of collapses cannot be a folding time

`RuleRank` counts registrations. Every **total** count it can form turns out to be
the chain's length: in a generic system each independent rule removes exactly one
degree of freedom, so "how many registrations in all to reach this state" is fixed
by dimension counting and carries no structure. Not every count it can form is like
that -- `depth`, the number that must be made *in sequence*, is built from the same
`cost_insert_of_mem` filter and is the repository's best structural predictor of
folding rate (`r = -0.72`). What saturates is the total, not the ordering. Measured in
[FOLD_DEPTH.md](../../../../docs/FOLD_DEPTH.md): a bare backbone of `n` residues
has exactly `3n - (n - 1)` zero modes.

The way out is not a better count. It is that the collapses do not cost the
same, and the ontology says what they cost. A measurement is a dimensional
collapse: states that were distinct are identified. Its price is the log of how
many states it merges. Nothing else is assumed here.

* `price` is that law: `price N = Real.log N` for a collapse that merges `N`
  states.
* `price_mul`: collapses compose by multiplying what they merge, so their prices
  add. That is why a total price is a sum and a log-determinant rather than a
  count.
* `modePrice`: for an oscillatory mode the states merged are its amplitude over
  the resolution it is registered to. A harmonic mode of stiffness `k` at
  temperature `T` has amplitude `sqrt (T / k)`, so its price is
  `(1/2) * log (T / (k * delta^2))`.
* `modePrice_antitone`: a softer mode costs more. This is the whole difference
  from the unit-price model: a collapse that takes away a global, floppy motion
  is not the same price as one that takes away a stiff local one.
* `totalPrice_eq`: the price of registering a whole spectrum is
  `(m/2) * log (T / delta^2) - (1/2) * sum (log k)`. The first term counts the
  modes, so it is fixed by length; the second is the structure, and it is a
  log-determinant.

**READING.** That split is the prediction. Two chains of the same length pay the
same first term and differ only in `- (1/2) * sum (log k)`, the mean log
stiffness of the native structure. A count cannot tell them apart; this can.

**Not claimed.** That folding time is proportional to price. The ontology says
time is the count of registrations, and this file says what each costs; turning
that into a rate needs a statement about how many registrations a system makes
per unit of some other clock, which is not here. Nor is the harmonic model of a
mode derived: it is the standard one, taken as given.
-/

noncomputable section
namespace Unification.CellBio.Folding

open Real

/-- The price of a collapse that merges `n` distinguishable states into one.

`price n` is **negative** for `n < 1`, which in `modePrice` is the case `k δ² > T`:
a mode already held inside the resolution, with nothing left to merge. The word
"price" is then a misnomer, and so is every "costs" in this file's prose. Two
consequences worth naming, since neither is proved here: `rulerank.py` charges zero
in that regime rather than a negative amount, and no lemma here licenses that clamp;
and in `FoldHeat` the floor `k_B T * modePrice` goes negative there, making it
weaker than the second law's own `0 ≤ heat`. A negative floor is not a rebate. -/
def price (n : ℝ) : ℝ := Real.log n

@[simp] theorem price_one : price 1 = 0 := by simp [price]

/-- **Collapses compose by multiplication, so prices add.** Doing one collapse
and then another merges the product of what each merges. This is why a total
price is a sum, and why a spectrum's price is a log-determinant. -/
theorem price_mul {m n : ℝ} (hm : 0 < m) (hn : 0 < n) :
    price (m * n) = price m + price n := by
  simp [price, Real.log_mul hm.ne' hn.ne']

/-- A collapse that merges more states costs more. -/
theorem price_mono {m n : ℝ} (hm : 0 < m) (h : m ≤ n) : price m ≤ price n :=
  Real.log_le_log hm h

/-- How many states a mode of amplitude `a` has, registered to resolution `δ`. -/
def states (a δ : ℝ) : ℝ := a / δ

/-- The amplitude of a harmonic mode of stiffness `k` at temperature `T`. -/
def amplitude (T k : ℝ) : ℝ := Real.sqrt (T / k)

/-- The price of registering one oscillatory mode. -/
def modePrice (T δ k : ℝ) : ℝ := price (states (amplitude T k) δ)

/-- **The price of a mode, in closed form.** Half the log of the temperature over
the stiffness and the resolution squared. -/
theorem modePrice_eq {T δ k : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hk : 0 < k) :
    modePrice T δ k = (1 / 2) * Real.log (T / (k * δ ^ 2)) := by
  have hTk : 0 < T / k := div_pos hT hk
  have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
  rw [modePrice, price, states, amplitude,
    Real.log_div (Real.sqrt_pos.mpr hTk).ne' hδ.ne', Real.log_sqrt hTk.le,
    Real.log_div hT.ne' hk.ne', Real.log_div hT.ne' (by positivity : k * δ ^ 2 ≠ 0),
    Real.log_mul hk.ne' hδ2.ne', Real.log_pow]
  push_cast
  ring

/-- **A softer mode costs more to register.** Stiffness down, price up. This is
the whole difference from a unit-price model: a collapse that takes away a
global, floppy motion is not the same price as one that takes away a stiff
local one. -/
theorem modePrice_antitone {T δ k₁ k₂ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hk : 0 < k₁) (h : k₁ ≤ k₂) : modePrice T δ k₂ ≤ modePrice T δ k₁ := by
  have hk₂ : 0 < k₂ := lt_of_lt_of_le hk h
  have hδ2 : (0 : ℝ) < δ ^ 2 := by positivity
  have hd₁ : 0 < k₁ * δ ^ 2 := by positivity
  have hd₂ : 0 < k₂ * δ ^ 2 := by positivity
  rw [modePrice_eq hT hδ hk, modePrice_eq hT hδ hk₂]
  have hle : T / (k₂ * δ ^ 2) ≤ T / (k₁ * δ ^ 2) := by gcongr
  have := Real.log_le_log (by positivity) hle
  linarith

/-- The price of registering a whole spectrum of modes. -/
def totalPrice {m : ℕ} (T δ : ℝ) (k : Fin m → ℝ) : ℝ :=
  ∑ i, modePrice T δ (k i)

/-- **The split that matters.** The price of a spectrum is a term that only
counts the modes -- fixed by how long the chain is -- and a term that is the
log-determinant of its stiffnesses. Two chains of the same length pay the same
first term, so only the second can tell them apart. -/
theorem totalPrice_eq {m : ℕ} {T δ : ℝ} {k : Fin m → ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hk : ∀ i, 0 < k i) :
    totalPrice T δ k
      = (m / 2) * Real.log (T / δ ^ 2) - (1 / 2) * ∑ i, Real.log (k i) := by
  have step : ∀ i, modePrice T δ (k i)
      = (1 / 2) * Real.log (T / δ ^ 2) - (1 / 2) * Real.log (k i) := by
    intro i
    have hδ2 : (δ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
    rw [modePrice_eq hT hδ (hk i), Real.log_div hT.ne' (mul_ne_zero (hk i).ne' hδ2),
      Real.log_mul (hk i).ne' hδ2, Real.log_div hT.ne' hδ2]
    ring
  rw [totalPrice, Finset.sum_congr rfl fun i _ => step i, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  ring

/-- Every mode's price is the same when every mode is equally stiff: then the
total **is** a count, times the price of one. This is the unit-price model, and
the theorem above says it is the only case where a count suffices. -/
theorem totalPrice_const {m : ℕ} {T δ c : ℝ} :
    totalPrice T δ (fun _ : Fin m => c) = m * modePrice T δ c := by
  simp [totalPrice]

end Unification.CellBio.Folding
