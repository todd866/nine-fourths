import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# What pays for a registration, and so how long one takes

`CollapsePrice` says what a registration costs: the log of the states it merges.
It says nothing about when the cost gets paid, and says so -- its own
"not claimed" is that turning a price into a rate needs a statement about how
many registrations a system makes per unit of some other clock.

This file is that statement, and it is not an extra assumption. A coordinate does
not pay for itself: the waves arriving from the oscillators around it do, and
they arrive at different amplitudes and different frequencies. Mode `i` delivers
amplitude `aᵢ * (uᵢ ⬝ g)` to the coordinate `x = g ⬝ θ`, so

* the coordinate's spread is `σ² = Σ aᵢ² (uᵢ ⬝ g)²`, which is what
  `CollapsePrice.modePrice` prices: the registration needs `x` inside `δ`, and
  the fraction of the time it is there is `δ / σ = exp (- price)`;
* the coordinate's speed is `v = Σ aᵢ² ωᵢ² (uᵢ ⬝ g)²`, because every oscillator
  arrives with its own frequency as well as its own amplitude. The attempts per
  unit of some other clock are `ω = sqrt v / σ`.

A registration is made when an attempt lands inside the window, so its waiting
time is the attempts' period over the chance each one lands:

    waitTime σ δ v = (σ / δ) * (σ / sqrt v)

* `waitTime_eq`: that is `σ^2 / (δ * sqrt v)`. **The spread enters squared.** A
  floppy coordinate is dear twice over -- it merges more states *and* its
  attempts are slower, because the same arriving speed is spread over a wider
  excursion. `logWait_eq` separates the two halves.
* `waitTime_strictMono_sigma`: so waiting time is strictly increasing in the
  spread, at fixed arriving speed.
* `waitTime_antitone_speed`: faster waves register sooner. The amplitudes and
  the frequencies pull opposite ways, and neither alone sets the time.
* `wait_max_le_total`, `total_le_card_nsmul_max`: a fold makes its registrations
  one after another, so its time is their sum, and that sum sits between the
  dearest single registration and `card` times it.
* `log_total_sub_log_max_le_log_card`: in logs, **a fold's time is the time of
  its dearest registration, give or take `log card`.** A rate varying over ten
  orders of magnitude cannot come from a sum of comparable terms; it can come
  from one term that varies.

**READING.** This is the sharp prediction of the pair of files, and it is not the
one the measurements so far have tested. Those took a mean price per
registration, or a total. If the time is a sum of `exp` of prices then neither is
right: the mean is pulled by the many cheap local registrations, and what sets
the rate is the single dearest one on the path -- the registration that waits
longest for the amplitude to arrive. The mean can only stand in for that when the
prices are all alike, which is `totalPrice_const` again.

**Not claimed.** That the amplitudes are thermal. Taking `aᵢ = sqrt (T / kᵢ)`
makes `v = T * gᵀM⁻¹g`, in which the stiffnesses cancel and the arriving speed
depends on the masses alone -- a strong and testable simplification, but a choice,
and the ontology does not require every mode to carry the same energy. Nor is the
level-crossing picture of "attempts" derived here: it is the standard harmonic
reading, and the file states it rather than proving it.
-/

noncomputable section
namespace Unification.CellBio.Folding

open Real

/-- How long a registration waits: the period of the attempts arriving at the
coordinate, over the chance that an attempt lands inside the window.

`σ` is the coordinate's spread, `δ` the resolution the registration needs, and
`v` the variance of its speed -- what the surrounding oscillators deliver when
their frequencies are counted as well as their amplitudes. -/
def waitTime (σ δ v : ℝ) : ℝ := (σ / δ) * (σ / Real.sqrt v)

/-- **The spread enters squared.** A floppy coordinate merges more states and
its attempts are slower, and the two are the same factor twice. -/
theorem waitTime_eq (σ δ v : ℝ) : waitTime σ δ v = σ ^ 2 / (δ * Real.sqrt v) := by
  rw [waitTime]
  ring

/-- The two halves of the waiting time, named: the price of the collapse, and
the log of the rate at which attempts arrive.

`log (σ / δ)` is exactly `CollapsePrice.modePrice` for this coordinate, and
`log (sqrt v / σ)` is the attempt frequency. The waiting time is the first minus
the second, which is why the spread appears with weight two and the arriving
speed with weight one half. -/
theorem logWait_eq {σ δ v : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hv : 0 < v) :
    Real.log (waitTime σ δ v)
      = Real.log (σ / δ) - Real.log (Real.sqrt v / σ) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  rw [waitTime, Real.log_mul (by positivity) (by positivity),
    Real.log_div hσ.ne' hδ.ne', Real.log_div hσ.ne' hs.ne',
    Real.log_div hs.ne' hσ.ne']
  ring

/-- In full: `log (σ² / (δ sqrt v))`. With thermal amplitudes and unit masses
this is `log (compliance) - log δ - log ‖g‖`, which is what `rulerank.py`
accumulates along the fold's path. -/
theorem logWait_eq_log_compliance {σ δ v : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hv : 0 < v) :
    Real.log (waitTime σ δ v)
      = 2 * Real.log σ - Real.log δ - (1 / 2) * Real.log v := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  rw [waitTime_eq, Real.log_div (by positivity) (by positivity),
    Real.log_mul hδ.ne' hs.ne', Real.log_pow, Real.log_sqrt hv.le]
  push_cast
  ring

/-- **A dearer collapse waits longer**, at fixed arriving speed. -/
theorem waitTime_strictMono_sigma {δ v σ₁ σ₂ : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    (hσ : 0 < σ₁) (h : σ₁ < σ₂) : waitTime σ₁ δ v < waitTime σ₂ δ v := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hd : 0 < δ * Real.sqrt v := mul_pos hδ hs
  rw [waitTime_eq, waitTime_eq, div_lt_div_iff_of_pos_right hd]
  nlinarith

/-- **Faster waves register sooner.** The amplitudes and the frequencies pull
opposite ways: a mode that is soft delivers a wide excursion slowly, and which
of the two wins is not settled by either alone. -/
theorem waitTime_antitone_speed {σ δ v₁ v₂ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (hv : 0 < v₁) (h : v₁ ≤ v₂) : waitTime σ δ v₂ ≤ waitTime σ δ v₁ := by
  rw [waitTime_eq, waitTime_eq]
  gcongr

section Path

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ)

/-- A fold makes its registrations one after another, so its time is their sum:
`ticks_eq_cost` counts them and this adds up what each waits. -/
def totalWait : ℝ := ∑ i ∈ s, w i

/-- **The dearest registration is a lower bound on the fold's time.** -/
theorem wait_max_le_total (hw : ∀ i ∈ s, 0 ≤ w i) {j : ι} (hj : j ∈ s) :
    w j ≤ totalWait s w :=
  Finset.single_le_sum hw hj

/-- **And it is an upper bound, times the number of registrations.** -/
theorem total_le_card_nsmul_max {m : ℝ} (hm : ∀ i ∈ s, w i ≤ m) :
    totalWait s w ≤ s.card • m :=
  (Finset.sum_le_card_nsmul s w m hm)

/-- **A fold's time is its dearest registration's time, give or take `log card`.**

This is the shape of the claim, and it is what makes a rate possible at all: a
sum of comparable terms varies as weakly as its number, which is the chain's
length, but a sum dominated by one term varies as that term does. So the
quantity to measure along a fold's path is not the mean price and not the total:
it is the largest single waiting time, and the correction to it is only
logarithmic in how many registrations there are. -/
theorem log_total_sub_log_max_le_log_card {m : ℝ} (hm : ∀ i ∈ s, w i ≤ m)
    (hpos : 0 < m) (hcard : 0 < s.card) (ht : 0 < totalWait s w) :
    Real.log (totalWait s w) - Real.log m ≤ Real.log s.card := by
  have hle : totalWait s w ≤ (s.card : ℝ) * m := by
    simpa [nsmul_eq_mul] using total_le_card_nsmul_max s w hm
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hcard
  have := Real.log_le_log ht hle
  rw [Real.log_mul (by positivity) hpos.ne'] at this
  linarith

end Path

end Unification.CellBio.Folding
