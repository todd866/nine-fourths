import DimensionalUnification.Hangs.Dimension

/-!
# Where the third dimension is pinned, time stops ticking

The idea is this. The whole is usually met on three dimensions, and time ticks. With enough mass it is met on two. The third is pinned,
and time opens out into something with infinitely many dimensions that does not tick. An area is then not a sum of what might pass. It is
what is left to meet the whole on.

This file takes the simplest case, a round mass `m` with nothing around it, in units where `G = c = 1`. Schwarzschild's solution (1916) is
taken as known, and `r` is its isotropic label. Two things are read from it, and a third from the whole.

* `radius`: the size of the sphere at `r`, as its area gives it. `stretch`: the length in the third direction for a step of `r`.
* `rate`: how fast a clock held at `r` ticks, against one far away.

**What is shown.**
* `opens_at_the_rate`: **the third direction opens out at exactly the rate that the clock ticks.** Go a small length outward. The sphere
  grows by `rate` times that length.
* `no_mass`: with no mass both are `1` everywhere. Space opens in three dimensions, and time ticks evenly.
* `pinned`: with mass, and from the horizon outward, the sphere stops growing at one place only. It is where the clock stops, and
  the area there is not zero: it is `16 π m²`.
* `ticks_on_a_line`: a held clock is read to within `ε`. Outside the horizon, the labels that fit one reading take any modes of the whole
  through a set of dimension one at most.
* `opens_out`: at the horizon every label fits, and what any `n` modes come near has dimension `n`, for every `n`. So no finite number
  bounds it.
* `nearly_the_whole`: this is not only so at the horizon. As the clock is held nearer to it, the mean of anything over one reading comes
  to its mean over the whole.

**What is taken.** Schwarzschild's solution, and so Einstein's equation. That the label of the whole's history is what a clock far away
reads. This is the join between gravity and the whole, and it is not derived.

**What is not shown.** That mass pins the third dimension: here it is read from a known solution. That the whole is met on fewer
dimensions there, in the sense of `Dimension`: a sphere that has stopped growing still has a third direction beside it. The equality is
that of a round mass in empty space. A clock held in a rocket far from any mass also has a place where it would stop
(`ClockRates.elevator_rate`), and nothing is pinned there. And all this is for clocks that are held in place. One that falls in
goes on ticking.
-/

namespace DimensionalUnification.Pinned

open MeasureTheory Set Filter Topology
open DimensionalUnification.Whole DimensionalUnification.Dimension

noncomputable section

/-! ## A round mass -/

/-- The size of the sphere at `r`: its area is `4 π radius²`. -/
def radius (m r : ℝ) : ℝ := (2 * r + m) ^ 2 / (4 * r)

/-- The length in the third direction, for a step of `r`. -/
def stretch (m r : ℝ) : ℝ := (2 * r + m) ^ 2 / (4 * r ^ 2)

/-- How fast a clock held at `r` ticks, against one far away. -/
def rate (m r : ℝ) : ℝ := (2 * r - m) / (2 * r + m)

variable {m r : ℝ}

/-- These are Schwarzschild's: the rate is `√(1 - 2m/R)`, where `R` is the size of the sphere. -/
theorem rate_sq (hm : 0 ≤ m) (hr : 0 < r) : rate m r ^ 2 = 1 - 2 * m / radius m r := by
  have : 2 * r + m ≠ 0 := by positivity
  rw [rate, radius]
  field_simp
  ring

/-- **THEOREM** (the third direction opens at the rate that the clock ticks). -/
theorem opens_at_the_rate (hm : 0 ≤ m) (hr : 0 < r) : HasDerivAt (radius m) (rate m r * stretch m r) r := by
  have h0 : 2 * r + m ≠ 0 := by positivity
  have h := ((((hasDerivAt_id r).const_mul 2).add_const m).pow 2).div ((hasDerivAt_id r).const_mul 4) (by simpa using hr.ne')
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, id, rate, stretch]
  field_simp
  ring

theorem stretch_pos (hm : 0 ≤ m) (hr : 0 < r) : 0 < stretch m r := by
  have : 0 < 2 * r + m := by positivity
  rw [stretch]
  positivity

/-- **With no mass** the third direction opens fully everywhere, and every clock ticks alike. -/
theorem no_mass (hr : 0 < r) : rate 0 r = 1 ∧ HasDerivAt (radius 0) (stretch 0 r) r := by
  have h : rate 0 r = 1 := by
    rw [rate, sub_zero, add_zero, div_self (by positivity)]
  exact ⟨h, by simpa only [h, one_mul] using opens_at_the_rate le_rfl hr⟩

theorem rate_pos (hm : 0 < m) (hr : m / 2 < r) : 0 < rate m r := div_pos (by linarith) (by linarith)

theorem rate_horizon (m : ℝ) : rate m (m / 2) = 0 := by rw [rate, mul_div_cancel₀ _ two_ne_zero, sub_self, zero_div]

/-- **THEOREM** (pinned). With mass, and from the horizon outward, the sphere stops growing exactly where the clock stops. That is at one
place, and the area there is `16 π m²`. -/
theorem pinned (hm : 0 < m) (hr : m / 2 ≤ r) :
    (deriv (radius m) r = 0 ↔ rate m r = 0) ∧ (rate m r = 0 ↔ r = m / 2) ∧
      4 * Real.pi * radius m (m / 2) ^ 2 = 16 * Real.pi * m ^ 2 := by
  have h0 : 0 < r := by linarith
  refine ⟨?_, ⟨fun h => ?_, fun h => h ▸ rate_horizon m⟩, ?_⟩
  · rw [(opens_at_the_rate hm.le h0).deriv, mul_eq_zero, or_iff_left (stretch_pos hm.le h0).ne']
  · by_contra hne
    exact (rate_pos hm (lt_of_le_of_ne hr (Ne.symm hne))).ne' h
  · rw [radius]
    field_simp
    ring

/-! ## What one reading of the clock leaves open -/

/-- The labels that fit one reading of the held clock, to within `ε`. The reading is the one at the label `a`. -/
def fits (m r ε a : ℝ) : Set ℝ := {t | |rate m r * (t - a)| ≤ ε}

variable {n : ℕ} {p : Fin n → Nat.Primes} {ε : ℝ}

theorem reading_eq_history (p : Fin n → Nat.Primes) : reading p = history fun X => Real.log ((p X).val : ℝ) := rfl

/-- **THEOREM** (time ticks). Outside the horizon the labels that fit lie in a bounded stretch, and what the modes come near in it
has dimension one at most. -/
theorem ticks_on_a_line (hm : 0 < m) (hr : m / 2 < r) (ε a : ℝ) :
    fits m r ε a = Icc (a - ε / rate m r) (a + ε / rate m r) ∧ dimH (closure (reading p '' fits m r ε a)) ≤ 1 := by
  have hN := rate_pos hm hr
  have e : fits m r ε a = Icc (a - ε / rate m r) (a + ε / rate m r) := by
    ext t
    rw [fits, mem_ofPred_eq, abs_mul, abs_of_pos hN, mul_comm, ← le_div_iff₀ hN, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨e, ?_⟩
  have hc : Continuous (reading p) := continuous_pi fun X => (continuous_apply (p X)).comp continuous_flow
  rw [e, (isCompact_Icc.image hc).isClosed.closure_eq]
  exact (dimH_mono (image_subset_range _ _)).trans (reading_eq_history p ▸ history_is_a_line _)

/-- **THEOREM** (time opens out). At the horizon every label fits. The whole's history then comes near every state of the whole, and what any
`n` modes come near has dimension `n`. -/
theorem opens_out (hp : Function.Injective p) (hε : 0 ≤ ε) (m a : ℝ) :
    fits m (m / 2) ε a = univ ∧ Dense (flow '' fits m (m / 2) ε a) ∧ dimH (closure (reading p '' fits m (m / 2) ε a)) = n := by
  have e : fits m (m / 2) ε a = univ := by
    ext t
    simp [fits, rate_horizon, hε]
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    exact (dense_flow_tail 0).mono (image_mono (subset_univ _))
  · rw [e, ((dense_reading hp 0).mono (image_mono (subset_univ _))).closure_eq, dimH_torus, Fintype.card_fin]

theorem rate_tendsto (hm : 0 < m) : Tendsto (rate m) (𝓝[>] (m / 2)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun r hr => rate_pos hm hr⟩
  have hc : ContinuousAt (rate m) (m / 2) :=
    ContinuousAt.div (f := fun r => 2 * r - m) (g := fun r => 2 * r + m) (by fun_prop) (by fun_prop)
      (by rw [mul_div_cancel₀ _ two_ne_zero]; positivity)
  simpa only [rate_horizon] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- **THEOREM** (nearly the whole). Hold the clock nearer and nearer to the horizon. The mean of anything over the labels from `a` that fit one
reading comes to its mean over the whole, however finely the clock is read. -/
theorem nearly_the_whole (hm : 0 < m) (hε : 0 < ε) (a : ℝ) (f : C(State, ℂ)) :
    Tendsto (fun r => timeAvg (fun t => f (flow (a + t))) (ε / rate m r)) (𝓝[>] (m / 2)) (𝓝 (∫ θ, f θ ∂haar)) := by
  have h := (flow_uniform_haar f).tendsto_at (flow a)
  simp only [← flow_add] at h
  refine h.comp ?_
  simp only [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp (rate_tendsto hm)).const_mul_atTop hε

end

end DimensionalUnification.Pinned

#print axioms DimensionalUnification.Pinned.opens_at_the_rate
#print axioms DimensionalUnification.Pinned.pinned
#print axioms DimensionalUnification.Pinned.ticks_on_a_line
#print axioms DimensionalUnification.Pinned.opens_out
#print axioms DimensionalUnification.Pinned.nearly_the_whole
