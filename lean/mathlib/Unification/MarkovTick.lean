import Unification.ThermalTime

/-!
# The global Markov bound read as one tick of thermal time

Isaac Kim (December 2026, `hexagonmath:2612.03328`) proves that a Gibbs state `σ = e^{-βH}/Z` of
any finite-range lattice Hamiltonian is a global approximate quantum Markov chain:

    I(A : C | B)_σ ≤ M (1 + βJ) |∂A| (βJ / (1 + βJ))^{c · dist(A, C)}         (Theorem 1)
    I(A : C | B)_ρ ≤ D(ρ ‖ σ) + (the same tail)        for every state ρ        (Theorem 2)

The proof (Proposition 1) bounds the Markov defect by the integral, against the weight
`π / sinh²(π θ)`, of `log ‖e^{-i β θ H}‖_{A:C|B}`, where `θ` is the evolution time in units of `β`.

**PREMISES.** Theorems 1 and 2 enter as hypotheses on real numbers. Nothing here proves them.
The separate `global-markov` work formalises the paper's analytic steps.

**THEOREM.**
* `kimEvolution_time`: with `ħ = 1`, the evolution time `β θ` in Proposition 1 is Killing time and
  `θ` is the modular parameter of `ThermalTime`. The weight `π / sinh²(π θ)` is concentrated on
  `|θ| ≲ 1`, so the bound reads the Hamiltonian flow over about one modular tick.
* `markovRatio_lt_one`, `tail_tendsto_zero`: at every finite temperature the tail decays to zero
  with distance. At `βJ = 0` it is identically zero.
* `decayLength_le`: written as `exp(-r / ξ)`, the decay length satisfies `ξ ≤ (1 + βJ) / c`. It is
  at most linear in `βJ`, which is the paper's stated low-temperature behaviour, here derived from
  the form of the bound.
* `landauer_nonlocal`, `landauer_bits`: with `D(ρ‖σ) = β ΔF` (excess free energy at `k_B = 1`),
  Theorem 2 gives `ΔF ≥ T (I − tail)`. So `n` bits of conditional correlation between `A` and `C`
  beyond the tail cost at least `n T ln 2` of free energy above equilibrium.

**READING.** A Gibbs state's static correlations are read off its own clock, run for about one
tick. A region `A` shares with a distant region `C` only what the boundary layer `B` already
records, up to a tail with decay length about the distance the dynamics carries a signal in one
modular tick, `ξ ~ v_LR · ħβ`. Any further shared record is a nonlocal record, and it is paid for
at the Landauer rate. As `T → 0` the ratio tends to one and the screening is lost, consistent with
ground states such as the toric code that carry long-range conditional mutual information.
-/

namespace Unification.MarkovTick

open Real Filter Topology

noncomputable section

/-! ### The evolution time in Proposition 1 is Killing time -/

/-- **THEOREM**. With `ħ = 1`, Kim's evolution time `β θ` for the modular parameter
`θ = modularTime 1 β t` is the Killing time `t`. -/
theorem kimEvolution_time {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    β * ThermalTime.modularTime 1 β t = t := by
  have h := ThermalTime.killingTime_eq_scale (ħ := 1) (β := β) (by simpa using hβ) t
  simpa using h

/-! ### The tail of Theorem 1 -/

/-- The ratio `βJ / (1 + βJ)` in Theorem 1, with `x = βJ`. -/
def markovRatio (x : ℝ) : ℝ := x / (1 + x)

/-- The right-hand side of Theorem 1: `M (1 + x) b · ratio^(c r)`, with `b = |∂A|`, `r` the
distance and `x = βJ`. -/
def tail (M c x b r : ℝ) : ℝ := M * (1 + x) * b * markovRatio x ^ (c * r)

theorem markovRatio_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ markovRatio x :=
  div_nonneg hx (by linarith)

/-- **THEOREM**. At every finite temperature the ratio is below one. -/
theorem markovRatio_lt_one {x : ℝ} (hx : 0 ≤ x) : markovRatio x < 1 := by
  unfold markovRatio
  rw [div_lt_one (by linarith)]
  linarith

theorem markovRatio_pos {x : ℝ} (hx : 0 < x) : 0 < markovRatio x :=
  div_pos hx (by linarith)

/-- **THEOREM**. At every finite temperature, the tail of Theorem 1 tends to zero with distance. -/
theorem tail_tendsto_zero {M c x b : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    Tendsto (fun r => tail M c x b r) atTop (𝓝 0) := by
  have h0 := markovRatio_nonneg hx
  have h1 := markovRatio_lt_one hx
  have hpow : Tendsto (fun r : ℝ => markovRatio x ^ (c * r)) atTop (𝓝 0) := by
    rcases h0.eq_or_lt with h | h
    · have : ∀ᶠ r : ℝ in atTop, markovRatio x ^ (c * r) = 0 := by
        filter_upwards [eventually_gt_atTop 0] with r hr
        rw [← h, zero_rpow (mul_pos hc hr).ne']
      exact tendsto_const_nhds.congr' (EventuallyEq.symm this)
    · exact (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) h1).comp
        (tendsto_id.const_mul_atTop hc)
  simpa [tail] using hpow.const_mul (M * (1 + x) * b)

/-- **THEOREM**. At infinite temperature, `βJ = 0`, the tail vanishes at every positive
distance. -/
theorem tail_zero_temp {M c b r : ℝ} (hc : 0 < c) (hr : 0 < r) : tail M c 0 b r = 0 := by
  simp [tail, markovRatio, zero_rpow (mul_pos hc hr).ne']

/-- The decay length of the tail: `ratio^(c r) = exp(-r / ξ)`. -/
def decayLength (c x : ℝ) : ℝ := 1 / (c * Real.log (1 + 1 / x))

/-- **THEOREM**. For `x = βJ > 0`, the tail is `M (1 + x) b · exp(-r / ξ)`. -/
theorem tail_eq_exp {M c x b : ℝ} (hc : 0 < c) (hx : 0 < x) (r : ℝ) :
    tail M c x b r = M * (1 + x) * b * Real.exp (-r / decayLength c x) := by
  have hr : markovRatio x = (1 + 1 / x)⁻¹ := by
    unfold markovRatio; field_simp; ring
  have hpos : 0 < 1 + 1 / x := by positivity
  unfold tail decayLength
  rw [hr, Real.rpow_def_of_pos (inv_pos.mpr hpos), Real.log_inv]
  congr 2
  have hl : 0 < Real.log (1 + 1 / x) := Real.log_pos (by
    have : 0 < 1 / x := by positivity
    linarith)
  field_simp

/-- **THEOREM**. The decay length is at most linear in `βJ`: `ξ ≤ (1 + βJ) / c`. -/
theorem decayLength_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    decayLength c x ≤ (1 + x) / c := by
  have hy : 0 < 1 / x := by positivity
  -- `log (1 + y) ≥ y / (1 + y)`, with `y = 1 / x`, gives `log (1 + 1/x) ≥ 1 / (1 + x)`.
  have hlog : 1 / (1 + x) ≤ Real.log (1 + 1 / x) := by
    have hpos : 0 < 1 + 1 / x := by linarith
    have key : 1 - 1 / (1 + 1 / x) ≤ Real.log (1 + 1 / x) := by
      have := Real.one_sub_inv_le_log_of_pos hpos
      simpa [one_div] using this
    have e : 1 - 1 / (1 + 1 / x) = 1 / (1 + x) := by
      field_simp
      ring
    linarith
  have hl : 0 < Real.log (1 + 1 / x) := lt_of_lt_of_le (by positivity) hlog
  unfold decayLength
  rw [div_le_div_iff₀ (by positivity) hc]
  have : 1 ≤ (1 + x) * Real.log (1 + 1 / x) := by
    have h2 := mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ 1 + x)
    rwa [mul_one_div_cancel (by linarith : (1 + x) ≠ 0)] at h2
  nlinarith

/-! ### Theorem 2 as a Landauer price for nonlocal records -/

/-- **THEOREM**. Let `T > 0` be the temperature (`k_B = 1`), so `β = 1 / T`, and let the excess
free energy be `ΔF` with `D(ρ‖σ) = ΔF / T`. Then Theorem 2, `I ≤ D + tail`, gives
`ΔF ≥ T (I − tail)`. -/
theorem landauer_nonlocal {T ΔF I tl : ℝ} (hT : 0 < T) (hKim : I ≤ ΔF / T + tl) :
    T * (I - tl) ≤ ΔF := by
  have h : I - tl ≤ ΔF / T := by linarith
  calc T * (I - tl) ≤ T * (ΔF / T) := mul_le_mul_of_nonneg_left h hT.le
    _ = ΔF := by field_simp

/-- **THEOREM**. `n` bits of conditional correlation beyond the tail, `I ≥ n ln 2 + tail`,
cost at least `n T ln 2` of free energy above equilibrium. -/
theorem landauer_bits {T ΔF I tl n : ℝ} (hT : 0 < T) (hKim : I ≤ ΔF / T + tl)
    (hbits : n * Real.log 2 + tl ≤ I) : n * (T * Real.log 2) ≤ ΔF := by
  have h := landauer_nonlocal hT hKim
  nlinarith

end

end Unification.MarkovTick

#print axioms Unification.MarkovTick.kimEvolution_time
#print axioms Unification.MarkovTick.markovRatio_lt_one
#print axioms Unification.MarkovTick.tail_tendsto_zero
#print axioms Unification.MarkovTick.tail_zero_temp
#print axioms Unification.MarkovTick.tail_eq_exp
#print axioms Unification.MarkovTick.decayLength_le
#print axioms Unification.MarkovTick.landauer_nonlocal
#print axioms Unification.MarkovTick.landauer_bits
