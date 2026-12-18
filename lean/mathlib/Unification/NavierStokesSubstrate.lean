import Unification.EmergentNavierStokes
import Unification.BlowupHandover
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Navier–Stokes substrate: a bounded, global trajectory behind the clocked blowup

`EmergentNavierStokes` writes a clocked solution in registered time and shows that, under
Leray's bound and the Premise P clock, every solution that blows up at a finite coordinate time
`T★` is global in registered time. `LerayRegistration` shows that the clocked model needs an
unbounded number of degrees of freedom as `t → T★⁻`. This module puts the two together in the
prime-oscillator state space `State = ℓ²(ℕ, ℂ)` of `PrimeOrbitStates`, with the finite-energy
picture: the energy stays bounded, only the peak diverges.

**DEFINITIONS.**
* `peak x = Σ' n, ‖x n‖`: the coherent readout capacity, the largest value the point readout
  `Σ x n` can take over all phase alignments. `readout x = Σ' n, x n` is the point readout.
* `SupportedIn x s`: `x` vanishes off the finite set `s`. `ActiveOn x s`: `s` is exactly the set
  of active modes of `x`.
* `spread E n`: amplitude `√(E/n)` on each of the modes `1, …, n`.

**THEOREM.**
* `peak_sq_le` (capacity bound, Cauchy–Schwarz): a state supported on `s` has
  `peak x² ≤ #s · ‖x‖²`. So a state of energy at most `E` with peak at least `P` has at least
  `P²/E` active modes (`modes_needed_of_energy`).
* `spread_norm_sq`, `spread_active`, `spread_peak`: `spread E n` has energy `E`, exactly `n`
  active modes and peak `√(n E)`. It attains the capacity bound (`spread_extremal`).
* `evolve_activeOn`, `peak_evolve`: the log-frequency evolution keeps the active modes and the
  peak. It keeps the norm (`PrimeOrbitStates.evolve_isometry`).
* `required_modes`, `requiredModes_tendsto`: under Leray's bound and the energy bound, a
  substrate state that carries the flow's energy and its peak speed has at least
  `U(t)²/E₀ ≥ A²/(E₀ (T★ − t))` active modes, and this diverges as `t → T★⁻`.
* `substrate_global` (capstone): from a clocked solution with Leray's bound, the energy bound
  and the Premise P clock, the emergent solution `v = u ∘ σ` of `navierStokes_emergent_global`
  together with a substrate trajectory `Φ : ℝ → State` of constant energy `E₀`, defined at every
  registered time, whose active-mode count is at least the Premise P count and `U(σ τ)²/E₀`,
  whose peak covers the clocked peak speed, and whose mode count tends to infinity as `τ → ∞`.

**HYPOTHESES.** Leray's bound `A (T★ − t)^{-1/2} ≤ ‖u(t)‖` (being formalised on branch
`leray-bound`); the Leray energy inequality, entered as `EnergyBound`; the Premise P clock.

**READING.** The clocked three-dimensional blowup is the readout of a bounded, global substrate
trajectory. The divergence lives in the coherent readout and in the degrees-of-freedom count,
and only as `τ → ∞`. **What is not shown.** This is a representation and consistency theorem:
it does not derive the Navier–Stokes dynamics from the substrate dynamics.
-/

noncomputable section

namespace HilbertSpine.NavierStokesSubstrate

open Set Filter
open Unification Unification.PrimeOrbitStates Unification.LerayRegistration
open Unification.EmergentNavierStokes Unification.MetatimeClock
open scoped Topology

/-! ## 1. Coherent readout and support -/

/-- The coherent readout capacity: the sum of the mode amplitudes. It is the largest modulus the
point readout `Σ x n` reaches over all phase alignments. -/
def peak (x : State) : ℝ := ∑' n, ‖(x : ℕ → ℂ) n‖

/-- The point readout: the sum of the mode amplitudes with their phases. -/
def readout (x : State) : ℂ := ∑' n, (x : ℕ → ℂ) n

/-- `x` vanishes off the finite set `s`. -/
def SupportedIn (x : State) (s : Finset ℕ) : Prop := ∀ n ∉ s, (x : ℕ → ℂ) n = 0

/-- `s` is exactly the set of active modes of `x`. -/
def ActiveOn (x : State) (s : Finset ℕ) : Prop := ∀ n, (x : ℕ → ℂ) n ≠ 0 ↔ n ∈ s

theorem ActiveOn.supportedIn {x : State} {s : Finset ℕ} (h : ActiveOn x s) : SupportedIn x s :=
  fun n hn => not_not.mp fun h' => hn ((h n).mp h')

theorem peak_nonneg (x : State) : 0 ≤ peak x := tsum_nonneg fun _ => norm_nonneg _

theorem peak_eq_sum {x : State} {s : Finset ℕ} (h : SupportedIn x s) :
    peak x = ∑ n ∈ s, ‖(x : ℕ → ℂ) n‖ :=
  tsum_eq_sum fun n hn => by rw [h n hn, norm_zero]

theorem readout_eq_sum {x : State} {s : Finset ℕ} (h : SupportedIn x s) :
    readout x = ∑ n ∈ s, (x : ℕ → ℂ) n :=
  tsum_eq_sum fun n hn => h n hn

theorem norm_sq_eq_sum {x : State} {s : Finset ℕ} (h : SupportedIn x s) :
    ‖x‖ ^ 2 = ∑ n ∈ s, ‖(x : ℕ → ℂ) n‖ ^ 2 := by
  have h₁ : HasSum (fun n => ‖(x : ℕ → ℂ) n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x
  have h₂ : HasSum (fun n => ‖(x : ℕ → ℂ) n‖ ^ 2) (∑ n ∈ s, ‖(x : ℕ → ℂ) n‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by rw [h n hn, norm_zero]; norm_num
  exact h₁.unique h₂

/-- **THEOREM**. The readout never exceeds the capacity. -/
theorem norm_readout_le {x : State} {s : Finset ℕ} (h : SupportedIn x s) :
    ‖readout x‖ ≤ peak x := by
  rw [readout_eq_sum h, peak_eq_sum h]
  exact norm_sum_le _ _

/-- **THEOREM** (capacity bound, Cauchy–Schwarz). A state supported on `s` has
`peak x² ≤ #s · ‖x‖²`. -/
theorem peak_sq_le {x : State} {s : Finset ℕ} (h : SupportedIn x s) :
    peak x ^ 2 ≤ s.card * ‖x‖ ^ 2 := by
  rw [peak_eq_sum h, norm_sq_eq_sum h]
  exact sq_sum_le_card_mul_sum_sq

/-- **THEOREM** (capacity bound, square-root form). `peak x ≤ √#s · ‖x‖`. -/
theorem peak_le {x : State} {s : Finset ℕ} (h : SupportedIn x s) :
    peak x ≤ Real.sqrt s.card * ‖x‖ := by
  have := Real.sqrt_le_sqrt (peak_sq_le h)
  rwa [Real.sqrt_sq (peak_nonneg x), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (norm_nonneg x)] at this

/-- **THEOREM**. A nonzero state supported on `s` has at least `peak² / ‖x‖²` modes. -/
theorem modes_needed {x : State} {s : Finset ℕ} (h : SupportedIn x s) (hx : x ≠ 0) :
    peak x ^ 2 / ‖x‖ ^ 2 ≤ s.card := by
  rw [div_le_iff₀ (by positivity)]
  exact peak_sq_le h

/-- **THEOREM**. A state of energy `‖x‖² ≤ E` whose peak reaches `P ≥ 0` has at least `P² / E`
active modes. -/
theorem modes_needed_of_energy {x : State} {s : Finset ℕ} (h : SupportedIn x s) {E P : ℝ}
    (hE : 0 < E) (hxE : ‖x‖ ^ 2 ≤ E) (hP : 0 ≤ P) (hPx : P ≤ peak x) :
    P ^ 2 / E ≤ s.card := by
  rw [div_le_iff₀ hE]
  calc P ^ 2 ≤ peak x ^ 2 := pow_le_pow_left₀ hP hPx 2
    _ ≤ s.card * ‖x‖ ^ 2 := peak_sq_le h
    _ ≤ s.card * E := mul_le_mul_of_nonneg_left hxE (Nat.cast_nonneg _)

/-! ## 2. The spread state: finite energy, many modes -/

/-- Amplitude `√(E/n)` on each of the modes `1, …, n`. -/
def spread (E : ℝ) (n : ℕ) : State :=
  ∑ m ∈ Finset.Icc 1 n, lp.single 2 m (Real.sqrt (E / n) : ℂ)

theorem spread_apply (E : ℝ) (n m : ℕ) :
    (spread E n : ℕ → ℂ) m = if m ∈ Finset.Icc 1 n then (Real.sqrt (E / n) : ℂ) else 0 := by
  unfold spread
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single]

theorem spread_supportedIn (E : ℝ) (n : ℕ) : SupportedIn (spread E n) (Finset.Icc 1 n) :=
  fun m hm => by rw [spread_apply, ite_eq_right hm]

/-- **THEOREM**. For `E > 0`, `spread E n` has exactly the `n` active modes `1, …, n`. -/
theorem spread_active {E : ℝ} (hE : 0 < E) (n : ℕ) : ActiveOn (spread E n) (Finset.Icc 1 n) := by
  intro m
  rw [spread_apply]
  by_cases hm : m ∈ Finset.Icc 1 n
  · rw [ite_eq_left hm]
    have hn : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hm); exact_mod_cast (by omega : 0 < n)
    simp only [hm, iff_true, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (div_pos hE hn)).ne'
  · simp [hm]

theorem spread_card (n : ℕ) : (Finset.Icc 1 n).card = n := by simp

/-- **THEOREM**. `spread E n` has energy `E` for every `n ≥ 1`. -/
theorem spread_norm_sq {E : ℝ} (hE : 0 ≤ E) {n : ℕ} (hn : 1 ≤ n) : ‖spread E n‖ ^ 2 = E := by
  rw [norm_sq_eq_sum (spread_supportedIn E n)]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Finset.sum_congr rfl fun m hm => by rw [spread_apply, ite_eq_left hm]]
  rw [Finset.sum_const, spread_card, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (div_nonneg hE (Nat.cast_nonneg _))]
  field_simp

/-- **THEOREM**. `spread E n` has peak `√(n E)`. -/
theorem spread_peak {E : ℝ} (_hE : 0 ≤ E) (n : ℕ) : peak (spread E n) = Real.sqrt (n * E) := by
  rw [peak_eq_sum (spread_supportedIn E n)]
  rw [Finset.sum_congr rfl fun m hm => by rw [spread_apply, ite_eq_left hm]]
  rw [Finset.sum_const, spread_card, nsmul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.sqrt_sq hn'.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
  congr 1
  field_simp

/-- **THEOREM**. The spread state attains the capacity bound: `peak² = #modes · ‖x‖²`. With
energy `E`, no state with fewer modes reaches its peak. -/
theorem spread_extremal {E : ℝ} (hE : 0 ≤ E) {n : ℕ} (hn : 1 ≤ n) :
    peak (spread E n) ^ 2 = (Finset.Icc 1 n).card * ‖spread E n‖ ^ 2 := by
  rw [spread_peak hE, spread_norm_sq hE hn, spread_card,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hE)]

/-! ## 3. The log-frequency evolution keeps support and peak -/

theorem evolve_apply (t : ℝ) (x : State) (n : ℕ) :
    (evolve t x : ℕ → ℂ) n = rotation t n * (x : ℕ → ℂ) n := rfl

theorem rotation_ne_zero (t : ℝ) (n : ℕ) : rotation t n ≠ 0 := by
  intro h; have := rotation_unit t n; rw [h, norm_zero] at this; exact zero_ne_one this

/-- **THEOREM**. The evolution keeps exactly the active modes. -/
theorem evolve_activeOn {x : State} {s : Finset ℕ} (h : ActiveOn x s) (t : ℝ) :
    ActiveOn (evolve t x) s := by
  intro n
  rw [evolve_apply, ne_eq, mul_eq_zero, not_or, ← ne_eq, ← h n]
  exact and_iff_right (rotation_ne_zero t n)

theorem evolve_supportedIn {x : State} {s : Finset ℕ} (h : SupportedIn x s) (t : ℝ) :
    SupportedIn (evolve t x) s := fun n hn => by rw [evolve_apply, h n hn, mul_zero]

/-- **THEOREM**. The evolution keeps the peak. -/
theorem peak_evolve (t : ℝ) (x : State) : peak (evolve t x) = peak x := by
  unfold peak
  congr 1
  funext n
  rw [evolve_apply, norm_mul, rotation_unit, one_mul]

/-- The evolved readout is the phase-weighted mode sum. -/
theorem readout_evolve {x : State} {s : Finset ℕ} (h : SupportedIn x s) (t : ℝ) :
    readout (evolve t x) = ∑ n ∈ s, rotation t n * (x : ℕ → ℂ) n := by
  rw [readout_eq_sum (evolve_supportedIn h t)]
  rfl

/-! ## 4. Energy-bounded blowup -/

/-- **HYPOTHESIS** (the Leray energy inequality). An energy functional `e(t)`, the kinetic energy
`‖u(t)‖₂²`, bounded by `E₀ > 0` on `[0, T★)`. For a smooth finite-energy solution without
forcing this is the energy identity `e(t) + 2ν ∫₀ᵗ ‖∇u‖₂² = e(0)`, so `E₀ = e(0)` works. With
forcing, the force must be bounded in `L²` on `[0, T★)`. It is a hypothesis here, not derived. -/
structure EnergyBound (B : LerayBlowup) where
  e : ℝ → ℝ
  E₀ : ℝ
  E₀_pos : 0 < E₀
  bounded : ∀ t ∈ Ico 0 B.T, e t ≤ E₀

theorem leray_pos (B : LerayBlowup) {t : ℝ} (ht : t ∈ Ico 0 B.T) : 0 < B.U t :=
  lt_of_lt_of_le (mul_pos B.A_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)) (B.leray t ht)

/-- Leray's bound squared: `A² / (T★ − t) ≤ U(t)²`. -/
theorem leray_sq (B : LerayBlowup) {t : ℝ} (ht : t ∈ Ico 0 B.T) :
    B.A ^ 2 / (B.T - t) ≤ B.U t ^ 2 := by
  have hgap : 0 < B.T - t := sub_pos.mpr ht.2
  have hsq : (B.A * (B.T - t) ^ (-(1 / 2 : ℝ))) ^ 2 = B.A ^ 2 / (B.T - t) := by
    rw [mul_pow, ← Real.rpow_natCast ((B.T - t) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hgap.le]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  rw [← hsq]
  exact pow_le_pow_left₀ (mul_nonneg B.A_pos.le (Real.rpow_nonneg hgap.le _)) (B.leray t ht) 2

/-- **THEOREM**. Leray's bound gives `A² / (E₀ (T★ − t)) ≤ U(t)²/E₀`. -/
theorem requiredModes_ge (B : LerayBlowup) (H : EnergyBound B) {t : ℝ} (ht : t ∈ Ico 0 B.T) :
    B.A ^ 2 / (H.E₀ * (B.T - t)) ≤ B.U t ^ 2 / H.E₀ := by
  rw [mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right (leray_sq B ht) H.E₀_pos.le

/-- **THEOREM** (required modes). Under Leray's bound and the energy bound, every substrate state
that carries no more than the flow's energy `e(t)` and reaches its peak speed `U(t)` has at least
`U(t)²/E₀ ≥ A² / (E₀ (T★ − t))` active modes. -/
theorem required_modes (B : LerayBlowup) (H : EnergyBound B) {t : ℝ} (ht : t ∈ Ico 0 B.T)
    {x : State} {s : Finset ℕ} (hs : SupportedIn x s) (hx : ‖x‖ ^ 2 ≤ H.e t)
    (hpeak : B.U t ≤ peak x) :
    B.A ^ 2 / (H.E₀ * (B.T - t)) ≤ B.U t ^ 2 / H.E₀ ∧ B.U t ^ 2 / H.E₀ ≤ s.card :=
  ⟨requiredModes_ge B H ht, modes_needed_of_energy hs H.E₀_pos (hx.trans (H.bounded t ht))
    (leray_pos B ht).le hpeak⟩

/-- **THEOREM**. The required mode count `U(t)²/E₀` diverges as `t → T★⁻`. -/
theorem requiredModes_tendsto (B : LerayBlowup) (H : EnergyBound B) :
    Tendsto (fun t => B.U t ^ 2 / H.E₀) (𝓝[<] B.T) atTop := by
  have hc : 0 < B.A ^ 2 / H.E₀ := div_pos (pow_pos B.A_pos 2) H.E₀_pos
  have hpow : Tendsto (fun t => (B.T - t) ^ (-(1 : ℝ))) (𝓝[<] B.T) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp tendsto_remaining_nhdsLT
  refine tendsto_atTop_mono' _ ?_ (hpow.const_mul_atTop hc)
  filter_upwards [Ioo_mem_nhdsLT B.T_pos] with t ht
  have := requiredModes_ge B H ⟨ht.1.le, ht.2⟩
  rw [Real.rpow_neg_one]
  calc B.A ^ 2 / H.E₀ * (B.T - t)⁻¹ = B.A ^ 2 / (H.E₀ * (B.T - t)) := by
        rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, mul_comm (B.T - t)]
    _ ≤ _ := this

end HilbertSpine.NavierStokesSubstrate
