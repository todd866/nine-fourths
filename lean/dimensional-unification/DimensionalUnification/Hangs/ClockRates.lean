import DimensionalUnification.Hangs.ThoughtExperiments

/-!
# The elevator, the rotating disk and the photon box

Three thought experiments that turn on clocks running at different rates in different places. In each, every place has its own
record of time, and the puzzle comes from giving one record to the whole apparatus. All three use the flat interval of
`RecordCone`. That gravity looks like this nearby (the equivalence principle) is assumed, here as in the core.

* **Elevator** (1907). Two clocks held at fixed heights agree on every "now" (`elevator_now`), yet the higher one counts more, by
  the factor `1 + g h` (`elevator_rate`).
* **Rotating disk.** A rim clock counts less (`disk_clock`) and rim rulers measure a longer rim (`disk_ruler`). "Now", passed
  from place to place around the rim, does not close (`disk_now_does_not_close`): the places have clocks and the disk has none.
* **Photon box** (1930). The scale that weighs the box is part of the system, so its height is uncertain, and so is the rate of the
  clock inside. That gives back `ħ ≤ ΔE ΔT` (`photon_box`), which is Bohr's reply to Einstein.
-/

namespace DimensionalUnification.ClockRates

open DimensionalUnification.ThoughtExperiments
open Finset

noncomputable section

/-- A displacement with one direction in space: count first. -/
abbrev disp (t x : ℝ) : Fin 2 → ℝ := ![t, x]

theorem interval_disp (t x : ℝ) : interval (m := 1) (disp t x) = x ^ 2 - t ^ 2 := by simp [interval_apply]

theorem reads_disp (t x t' x' : ℝ) : reads (m := 1) (disp t x) (disp t' x') = t * t' - x * x' := by simp [reads]

/-! ## 1. The elevator -/

/-- The place of the clock at height `ρ`, held by the acceleration `1/ρ`, when the shared label is `η`. -/
def held (ρ η : ℝ) : Fin 2 → ℝ := disp (ρ * Real.sinh η) (ρ * Real.cosh η)

/-- **Two held clocks agree on "now".** The displacement between them at one label is simultaneous for the clock at any height
(its direction of motion is `(cosh η, sinh η)`). -/
theorem elevator_now (ρ ρ' η : ℝ) :
    reads (m := 1) (disp (Real.cosh η) (Real.sinh η)) (held ρ' η - held ρ η) = 0 := by
  simp [reads, held]
  ring

/-- **They count at different rates.** Between the same two labels the count is proportional to the height `ρ`. With `g = 1/ρ`,
a clock higher by `h` counts more by the factor `1 + g h`. -/
theorem elevator_rate {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ ρ + h) (a b : ℝ) :
    elapsed (m := 1) (held (ρ + h) b - held (ρ + h) a) =
      (1 + 1 / ρ * h) * elapsed (m := 1) (held ρ b - held ρ a) := by
  have key : ∀ r : ℝ, 0 ≤ r → elapsed (m := 1) (held r b - held r a) =
      r * √((Real.sinh b - Real.sinh a) ^ 2 - (Real.cosh b - Real.cosh a) ^ 2) := by
    intro r hr
    have : -interval (m := 1) (held r b - held r a) =
        r ^ 2 * ((Real.sinh b - Real.sinh a) ^ 2 - (Real.cosh b - Real.cosh a) ^ 2) := by
      simp [interval_apply, held]
      ring
    rw [elapsed, this, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  rw [key _ hh, key _ hρ.le, ← mul_assoc]
  congr 1
  field_simp

/-! ## 2. The rotating disk -/

/-- A rim clock with rim speed `s` counts `√(1 - s²)` for each unit of the count at the centre. -/
theorem disk_clock {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : elapsed (m := 1) (disp t (s * t)) = t * √(1 - s ^ 2) := by
  rw [elapsed, interval_disp, show -((s * t) ^ 2 - t ^ 2) = t ^ 2 * (1 - s ^ 2) by ring, Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht]

/-- The length of `v` for the clock `u`: what is left of the interval when the count that `u` reads is taken out. -/
def length (u v : Fin 2 → ℝ) : ℝ := √(interval (m := 1) v + reads (m := 1) u v ^ 2 / -interval (m := 1) u)

/-- Rulers carried by the rim measure it longer, by `1/√(1 - s²)`. A radius is not moving along itself and is unchanged, so on the
disk the ratio of rim to radius is more than `2π`. -/
theorem disk_ruler {s l : ℝ} (hs : s ^ 2 < 1) (hl : 0 ≤ l) :
    length (disp 1 s) (disp 0 l) = l / √(1 - s ^ 2) := by
  have h : 0 < 1 - s ^ 2 := by linarith
  rw [length, interval_disp, interval_disp, reads_disp,
    show l ^ 2 - 0 ^ 2 + (1 * 0 - s * l) ^ 2 / -(s ^ 2 - 1 ^ 2) = l ^ 2 / (1 - s ^ 2) by
      rw [show -(s ^ 2 - 1 ^ 2) = 1 - s ^ 2 by ring]; field_simp; ring,
    Real.sqrt_div (sq_nonneg l), Real.sqrt_sq hl]

/-- **"Now" does not close around the rim.** Go round in steps of length `l k`, each simultaneous for the clock where it starts.
On return the count is ahead by `s` times the length of the rim. So a turning disk has a clock at each place and none for the whole. -/
theorem disk_now_does_not_close {N : ℕ} {s : ℝ} (hs : s ≠ 0) (t l : Fin N → ℝ)
    (now : ∀ k, reads (m := 1) (disp 1 s) (disp (t k) (l k)) = 0) (hl : 0 < ∑ k, l k) :
    ∑ k, t k = s * ∑ k, l k ∧ ∑ k, t k ≠ 0 := by
  have e : ∑ k, t k = s * ∑ k, l k := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := now k
    rw [reads_disp] at this
    linarith
  exact ⟨e, by rw [e]; exact mul_ne_zero hs hl.ne'⟩

/-! ## 3. The photon box -/

/-- **The photon box**, in units with `c = 1`. The box hangs at height `ρ`, where `g = 1/ρ`, and is weighed while its clock counts
`T`, between the labels `a` and `b`. Two things are asked:

* `scale`: the scale is a quantum system as well, so its height and momentum obey `ħ ≤ Δq Δp`;
* `weigh`: to resolve the energy `ΔE`, the impulse of its weight over the weighing must stand out from `Δp`.

The spread `ΔT` is not assumed: it is the difference between the clock's counts at the heights `ρ` and `ρ + Δq`. -/
theorem photon_box {ħ ρ Δq Δp ΔE a b : ℝ} (hρ : 0 < ρ) (hq : 0 ≤ Δq) (scale : ħ ≤ Δq * Δp)
    (weigh : Δp ≤ 1 / ρ * ΔE * elapsed (m := 1) (held ρ b - held ρ a)) :
    ħ ≤ ΔE * (elapsed (m := 1) (held (ρ + Δq) b - held (ρ + Δq) a) - elapsed (m := 1) (held ρ b - held ρ a)) := by
  rw [elevator_rate hρ (by linarith)]
  calc ħ ≤ Δq * Δp := scale
    _ ≤ Δq * (1 / ρ * ΔE * elapsed (m := 1) (held ρ b - held ρ a)) := mul_le_mul_of_nonneg_left weigh hq
    _ = _ := by ring

end

end DimensionalUnification.ClockRates

#print axioms DimensionalUnification.ClockRates.elevator_now
#print axioms DimensionalUnification.ClockRates.elevator_rate
#print axioms DimensionalUnification.ClockRates.disk_clock
#print axioms DimensionalUnification.ClockRates.disk_ruler
#print axioms DimensionalUnification.ClockRates.disk_now_does_not_close
#print axioms DimensionalUnification.ClockRates.photon_box
