import Unification.EmergentNavierStokes
import Unification.BlowupHandover
import Unification.CoherenceEdgeLaw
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
* `coherent_only_at_zero`, `readout_lt_capacity`, `coherent_peak_approached`: for positive
  amplitudes on three distinct primes, the readout reaches its capacity `a + b + c` only at
  `τ = 0` (by the `ℚ`-linear independence of the `log p`), and it tends to the capacity along one
  sequence of return times `τ_k → ∞`. The coherent peak is approached, never held.
* `spread_readout_coherence`, `spread_readout_floor`: the phase-corrected readout of the evolved
  spread state, divided by its peak, is the hard-edge discrete coherence of `CoherenceEdgeLaw`.
  Given a `MellinExpansion` for the hard edge, it misses the continuum value `φ̃(1 − iτ)` by at
  least `(‖ζ(iτ)‖ − err N τ)/N`.

**HYPOTHESES.** Leray's bound `A (T★ − t)^{-1/2} ≤ ‖u(t)‖` (being formalised on branch
`leray-bound`); the Leray energy inequality, entered as `EnergyBound`; the Premise P clock. The
edge-law link also takes a `MellinExpansion` for the hard edge.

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

/-- **THEOREM**. Leray's bound makes the peak speed diverge as `t → T★⁻`. -/
theorem peakSpeed_tendsto (B : LerayBlowup) : Tendsto B.U (𝓝[<] B.T) atTop := by
  have hpow : Tendsto (fun t => (B.T - t) ^ (-(1 / 2 : ℝ))) (𝓝[<] B.T) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp tendsto_remaining_nhdsLT
  refine tendsto_atTop_mono' _ ?_ (hpow.const_mul_atTop B.A_pos)
  filter_upwards [Ioo_mem_nhdsLT B.T_pos] with t ht
  exact B.leray t ⟨ht.1.le, ht.2⟩

/-! ## 5. The substrate trajectory -/

section Capstone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

/-- The Leray datum of a clocked solution: peak speed `U t = ‖u(t)‖`. -/
def lerayOf (S : ClockedSolution F) {ν A : ℝ} (hν : 0 < ν) (hA : 0 < A)
    (hLeray : ∀ t ∈ Ico 0 S.T, A * (S.T - t) ^ (-(1 / 2 : ℝ)) ≤ ‖S.u t‖) : LerayBlowup :=
  { T := S.T, ν := ν, A := A, T_pos := S.T_pos, ν_pos := hν, A_pos := hA,
    U := fun t => ‖S.u t‖, leray := hLeray }

/-- Under Leray's bound, registered time with the Premise P clock diverges at `T★`. -/
theorem premise_diverges (S : ClockedSolution F) {ν A κ L w₀ : ℝ} (hν : 0 < ν)
    (hA : 0 < A) (hκ : 0 < κ) (hL : 0 < L) (hw₀ : 0 < w₀)
    (hLeray : ∀ t ∈ Ico 0 S.T, A * (S.T - t) ^ (-(1 / 2 : ℝ)) ≤ ‖S.u t‖) :
    Tendsto (regTime S (premiseClock (E := E) hκ hL hν hw₀)) (𝓝[<] S.T) atTop := by
  let c : Clock E := premiseClock hκ hL hν hw₀
  let R : Registrar (lerayOf S hν hA hLeray) :=
    { L := L, κ := κ, L_pos := hL, κ_pos := hκ, w := fun t => c.w (S.u t),
      w_cont := rate_continuousOn S c,
      resolves := fun t _ => by
        show κ * (L * ‖S.u t‖ / ν) ^ 3 ≤ κ * (L * ‖S.u t‖ / ν) ^ 3 + w₀
        linarith }
  exact demand_diverges R

/-- **THEOREM**. As registered time runs to infinity, the coordinate time it registers tends to
`T★` from below. -/
theorem sigma_tendsto {S : ClockedSolution F} {c : Clock E}
    (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) :
    Tendsto (sigma S c) atTop (𝓝[<] S.T) := by
  have hmaps : ∀ᶠ τ in atTop, sigma S c τ ∈ Iio S.T :=
    (eventually_ge_atTop 0).mono fun τ hτ => (sigma_spec hdiv hτ).1.2
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, hmaps⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => hmaps.mono fun τ hτ => lt_trans hτ hb⟩
  obtain ⟨t', ht'1, ht'2⟩ := exists_between (max_lt ha S.T_pos)
  have ht' : t' ∈ Ico 0 S.T := ⟨(le_max_right _ _).trans ht'1.le, ht'2⟩
  have h0 : 0 ≤ regTime S c t' := by
    rw [← regTime_zero S c]
    exact (regTime_strictMonoOn S c).monotoneOn ⟨le_rfl, S.T_pos⟩ ht' ht'.1
  filter_upwards [eventually_ge_atTop (regTime S c t')] with τ hτ
  have := (sigma_strictMonoOn hdiv).monotoneOn (show (0 : ℝ) ≤ regTime S c t' from h0)
    (show (0 : ℝ) ≤ τ from h0.trans hτ) hτ
  rw [sigma_regTime hdiv ht'] at this
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) ht'1) this

end Capstone

/-- The substrate mode count at coordinate time `t`: at least one, at least the Premise P count
`modeCount B L t`, and at least the capacity count `U(t)²/E₀`. -/
def nModes (B : LerayBlowup) (H : EnergyBound B) (L t : ℝ) : ℕ :=
  max 1 ⌈max (modeCount B L t) (B.U t ^ 2 / H.E₀)⌉₊

theorem one_le_nModes (B : LerayBlowup) (H : EnergyBound B) (L t : ℝ) :
    1 ≤ nModes B H L t := le_max_left _ _

theorem ceil_le_nModes (B : LerayBlowup) (H : EnergyBound B) (L t : ℝ) :
    max (modeCount B L t) (B.U t ^ 2 / H.E₀) ≤ nModes B H L t :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)

theorem modeCount_le_nModes (B : LerayBlowup) (H : EnergyBound B) (L t : ℝ) :
    modeCount B L t ≤ nModes B H L t := (le_max_left _ _).trans (ceil_le_nModes B H L t)

theorem required_le_nModes (B : LerayBlowup) (H : EnergyBound B) (L t : ℝ) :
    B.U t ^ 2 / H.E₀ ≤ nModes B H L t := (le_max_right _ _).trans (ceil_le_nModes B H L t)

/-- The spread state with `n ≥ U²/E₀` modes covers the peak speed `U`. -/
theorem spread_covers {E₀ u : ℝ} (hE : 0 < E₀) {n : ℕ} (hn : u ^ 2 / E₀ ≤ n) :
    u ≤ peak (spread E₀ n) := by
  rw [spread_peak hE.le]
  rw [div_le_iff₀ hE] at hn
  exact (le_abs_self u).trans (Real.abs_le_sqrt hn)

section Capstone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

/-- **THEOREM** (the substrate is global). Let `u` be a clocked solution of `du/dt = F(u)` on
`[0, T★)` with Leray's bound `A (T★ − t)^{-1/2} ≤ ‖u(t)‖` and the energy bound `H` (the Leray
energy inequality, a hypothesis). Take the Premise P clock. Then:

* `v = u ∘ σ` solves the emergent-time equation `dv/dτ = F(v) / (κ (L ‖v‖/ν)³ + w₀)` for every
  `τ > 0`, with `σ` a strictly increasing bijection of `[0, ∞)` onto `[0, T★)`
  (`navierStokes_emergent_global`);
* the substrate trajectory `Φ τ = evolve τ (spread E₀ (N τ))`, with `N τ = nModes … (σ τ)`, is a
  state of `ℓ²` at every real `τ`, with `‖Φ τ‖² = E₀` for every `τ`;
* `Φ τ` has exactly the `N τ` active modes `1, …, N τ`, and `N τ` is at least the Premise P count
  `modeCount (σ τ)` and the capacity count `‖u(σ τ)‖²/E₀`;
* `peak (Φ τ) ≥ ‖u(σ τ)‖`: the substrate state can carry the clocked peak speed;
* for `τ ≥ 0`, every substrate state that carries at most the flow's energy `e(σ τ)` and reaches
  the peak speed `‖u(σ τ)‖` has at least `‖u(σ τ)‖²/E₀` active modes, so `N τ` exceeds the
  minimum only through rounding up and through the Premise P count;
* `N τ → ∞` and `‖u(σ τ)‖ → ∞` as `τ → ∞`.

The energy of `Φ` never changes and no `τ` is singular. The divergences are in the clocked peak
`‖u(σ τ)‖` and in the number of active modes, and both are reached only as `τ → ∞`.

This is a representation and consistency theorem: `Φ` is built from the flow's peak speed and
the energy bound, and nothing here derives the Navier–Stokes dynamics from the substrate
dynamics. -/
theorem substrate_global (S : ClockedSolution F) {ν A κ L w₀ : ℝ} (hν : 0 < ν)
    (hA : 0 < A) (hκ : 0 < κ) (hL : 0 < L) (hw₀ : 0 < w₀)
    (hLeray : ∀ t ∈ Ico 0 S.T, A * (S.T - t) ^ (-(1 / 2 : ℝ)) ≤ ‖S.u t‖)
    (H : EnergyBound (lerayOf S hν hA hLeray)) :
    let c : Clock E := premiseClock hκ hL hν hw₀
    let B := lerayOf S hν hA hLeray
    let N : ℝ → ℕ := fun τ => nModes B H L (sigma S c τ)
    let Φ : ℝ → State := fun τ => evolve τ (spread H.E₀ (N τ))
    (sigma S c 0 = 0 ∧ StrictMonoOn (sigma S c) (Ici 0) ∧
      MapsTo (sigma S c) (Ici 0) (Ico 0 S.T) ∧ SurjOn (sigma S c) (Ici 0) (Ico 0 S.T) ∧
      ∀ τ > 0, HasDerivAt (S.u ∘ sigma S c)
        ((κ * (L * ‖(S.u ∘ sigma S c) τ‖ / ν) ^ 3 + w₀)⁻¹ • F ((S.u ∘ sigma S c) τ)) τ) ∧
    (∀ τ, ‖Φ τ‖ ^ 2 = H.E₀) ∧
    (∀ τ, ActiveOn (Φ τ) (Finset.Icc 1 (N τ))) ∧
    (∀ τ, modeCount B L (sigma S c τ) ≤ N τ ∧ ‖S.u (sigma S c τ)‖ ^ 2 / H.E₀ ≤ N τ) ∧
    (∀ τ, ‖S.u (sigma S c τ)‖ ≤ peak (Φ τ)) ∧
    (∀ τ ≥ 0, ∀ (x : State) (s : Finset ℕ), SupportedIn x s →
      ‖x‖ ^ 2 ≤ H.e (sigma S c τ) → ‖S.u (sigma S c τ)‖ ≤ peak x →
      ‖S.u (sigma S c τ)‖ ^ 2 / H.E₀ ≤ s.card) ∧
    Tendsto N atTop atTop ∧
    Tendsto (fun τ => ‖S.u (sigma S c τ)‖) atTop atTop := by
  intro c B N Φ
  have hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop := premise_diverges S hν hA hκ hL hw₀ hLeray
  have hσ := sigma_tendsto hdiv
  refine ⟨navierStokes_emergent_global S hν hA hκ hL hw₀ hLeray, fun τ => ?_, fun τ => ?_,
    fun τ => ⟨modeCount_le_nModes B H L _, required_le_nModes B H L _⟩, fun τ => ?_,
    fun τ hτ x s hs hx hp => ?_, ?_, ?_⟩
  · show ‖evolve τ (spread H.E₀ (N τ))‖ ^ 2 = H.E₀
    rw [evolve_isometry]
    exact spread_norm_sq H.E₀_pos.le (one_le_nModes B H L _)
  · exact evolve_activeOn (spread_active H.E₀_pos _) τ
  · show ‖S.u (sigma S c τ)‖ ≤ peak (evolve τ (spread H.E₀ (N τ)))
    rw [peak_evolve]
    exact spread_covers H.E₀_pos (required_le_nModes B H L _)
  · exact (required_modes B H (sigma_spec hdiv hτ).1 hs hx hp).2
  · refine tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono (fun τ => modeCount_le_nModes B H L _)
      ((modeCount_tendsto B hL).comp hσ))
  · exact (peakSpeed_tendsto B).comp hσ

end Capstone

/-! ## 6. The coherent peak is approached, never held -/

section Alignment

open Unification.Primes Unification.PrimePhaseCycles

/-- Two prime modes in phase at `τ` complete a whole number of relative turns. -/
theorem aligned_pair {p q : Nat.Primes} {τ : ℝ} (h : rotation τ p.val = rotation τ q.val) :
    ∃ k : ℤ, τ * (modeEnergy q - modeEnergy p) = 2 * Real.pi * k := by
  unfold rotation at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, ?_⟩
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re] at him
  norm_num at him
  unfold modeEnergy
  linarith

/-- **THEOREM**. Three distinct prime modes are never all in phase at a nonzero time. Uses the
`ℚ`-linear independence of the prime logarithms (`modeEnergy_linearIndependent`). -/
theorem no_triple_alignment {p q r : Nat.Primes} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {τ : ℝ} (hτ : τ ≠ 0) (h₁ : rotation τ p.val = rotation τ q.val)
    (h₂ : rotation τ p.val = rotation τ r.val) : False := by
  obtain ⟨k, hk⟩ := aligned_pair h₁
  obtain ⟨m, hm⟩ := aligned_pair h₂
  have hli := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr modeEnergy_linearIndependent
  let f : Fin 3 → Nat.Primes := ![p, q, r]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]
  have hli3 := Fintype.linearIndependent_iff.mp (hli.comp f hf) ![m - k, -m, k]
  have cross : (m - k : ℝ) * modeEnergy p + (-m : ℝ) * modeEnergy q + (k : ℝ) * modeEnergy r
      = 0 := by
    suffices τ * ((m - k : ℝ) * modeEnergy p + (-m : ℝ) * modeEnergy q +
        (k : ℝ) * modeEnergy r) = 0 from (mul_eq_zero.mp this).resolve_left hτ
    linear_combination (-(m : ℝ)) * hk + (k : ℝ) * hm
  have hsum : ∑ i, (![m - k, -m, k] : Fin 3 → ℤ) i • (modeEnergy ∘ f) i = 0 := by
    simp only [Fin.sum_univ_three, Function.comp, f, zsmul_eq_mul]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using cross
  have hm0 : m = 0 := by simpa using hli3 hsum 1
  have hk0 : k = 0 := by simpa using hli3 hsum 2
  rw [hk0, Int.cast_zero, mul_zero, mul_eq_zero] at hk
  have := sub_eq_zero.mp (hk.resolve_left hτ)
  exact hpq (modeEnergy_linearIndependent.injective this).symm

lemma norm_amp {a : ℝ} (ha : 0 < a) (τ : ℝ) (n : ℕ) : ‖(a : ℂ) * rotation τ n‖ = a := by
  rw [norm_mul, rotation_unit, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]

/-- Equality in the triangle inequality for two nonzero amplitudes forces equal phases. -/
lemma phase_eq_of_norm_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {τ : ℝ} {m n : ℕ}
    (h : ‖(a : ℂ) * rotation τ m + (b : ℂ) * rotation τ n‖ = a + b) :
    rotation τ m = rotation τ n := by
  have hray : SameRay ℝ ((a : ℂ) * rotation τ m) ((b : ℂ) * rotation τ n) := by
    rw [sameRay_iff_norm_add, norm_amp ha, norm_amp hb, h]
  have := hray.norm_smul_eq
  rw [norm_amp ha, norm_amp hb, Complex.real_smul, Complex.real_smul, ← mul_assoc,
    ← mul_assoc, mul_comm (b : ℂ) (a : ℂ)] at this
  have hab : (a : ℂ) * b ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (Complex.ofReal_ne_zero.mpr hb.ne')
  exact (mul_left_cancel₀ hab this).symm

/-- **THEOREM** (the coherent peak is held only at `τ = 0`). For positive amplitudes on three
distinct primes, the readout `a p^{-iτ} + b q^{-iτ} + c r^{-iτ}` reaches the capacity `a + b + c`
only at `τ = 0`. -/
theorem coherent_only_at_zero {p q r : Nat.Primes} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {a b c τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ‖(a : ℂ) * rotation τ p.val + (b : ℂ) * rotation τ q.val + (c : ℂ) * rotation τ r.val‖
      = a + b + c) : τ = 0 := by
  by_contra hτ
  set z₁ := (a : ℂ) * rotation τ p.val
  set z₂ := (b : ℂ) * rotation τ q.val
  set z₃ := (c : ℂ) * rotation τ r.val
  have n₁ : ‖z₁‖ = a := norm_amp ha τ _
  have n₂ : ‖z₂‖ = b := norm_amp hb τ _
  have n₃ : ‖z₃‖ = c := norm_amp hc τ _
  have h12 : ‖z₁ + z₂‖ = a + b := by
    have := norm_add_le (z₁ + z₂) z₃
    have := norm_add_le z₁ z₂
    linarith
  have h13 : ‖z₁ + z₃‖ = a + c := by
    have e : z₁ + z₂ + z₃ = (z₁ + z₃) + z₂ := by ring
    rw [e] at h
    have := norm_add_le (z₁ + z₃) z₂
    have := norm_add_le z₁ z₃
    linarith
  exact no_triple_alignment hpq hpr hqr hτ (phase_eq_of_norm_add ha hb h12)
    (phase_eq_of_norm_add ha hc h13)

/-- **THEOREM**. At every nonzero time the three-prime readout falls strictly short of its
capacity. -/
theorem readout_lt_capacity {p q r : Nat.Primes} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {a b c τ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hτ : τ ≠ 0) :
    ‖(a : ℂ) * rotation τ p.val + (b : ℂ) * rotation τ q.val + (c : ℂ) * rotation τ r.val‖
      < a + b + c := by
  refine lt_of_le_of_ne ?_ fun h => hτ (coherent_only_at_zero hpq hpr hqr ha hb hc h)
  calc _ ≤ ‖(a : ℂ) * rotation τ p.val + (b : ℂ) * rotation τ q.val‖ +
        ‖(c : ℂ) * rotation τ r.val‖ := norm_add_le _ _
    _ ≤ ‖(a : ℂ) * rotation τ p.val‖ + ‖(b : ℂ) * rotation τ q.val‖ +
        ‖(c : ℂ) * rotation τ r.val‖ := by gcongr; exact norm_add_le _ _
    _ = a + b + c := by rw [norm_amp ha, norm_amp hb, norm_amp hc]

/-- **THEOREM**. One sequence of registered times `τ_k → ∞` returns every mode phase to `1`
(from `OrbitSector.simultaneous_return`). -/
theorem phases_return :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ n : ℕ, Tendsto (fun k => rotation (τ k) n) atTop (𝓝 1) := by
  obtain ⟨τ, hτ, hret⟩ := HilbertSpine.OrbitSector.simultaneous_return
  refine ⟨τ, hτ, fun n => ?_⟩
  let x : State := lp.single 2 n (1 : ℂ)
  have hx : Tendsto (fun k => evolve (τ k) x) atTop (𝓝 x) := hret x
  have hcoord : ∀ y : State, ‖(y : ℕ → ℂ) n - (x : ℕ → ℂ) n‖ ≤ ‖y - x‖ := fun y => by
    have := lp.norm_apply_le_norm (p := 2) (by norm_num) (y - x) n
    simpa [lp.coeFn_sub] using this
  have hxn : (x : ℕ → ℂ) n = 1 := by simp [x, lp.single_apply]
  have hev : ∀ k, (evolve (τ k) x : ℕ → ℂ) n = rotation (τ k) n := fun k => by
    rw [evolve_apply, hxn, mul_one]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hx
  rw [← hev k, ← hxn]
  exact hcoord _

/-- **THEOREM** (the coherent peak is a limit). Along the return times, the three-prime readout
tends to its capacity `a + b + c`. With `readout_lt_capacity`, the coherent peak is approached
as `τ → ∞` and held only at `τ = 0`. -/
theorem coherent_peak_approached (p q r : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      Tendsto (fun k => ‖(a : ℂ) * rotation (τ k) p + (b : ℂ) * rotation (τ k) q +
        (c : ℂ) * rotation (τ k) r‖) atTop (𝓝 (a + b + c)) := by
  obtain ⟨τ, hτ, hret⟩ := phases_return
  refine ⟨τ, hτ, ?_⟩
  have hlim := ((((hret p).const_mul (a : ℂ)).add ((hret q).const_mul (b : ℂ))).add
    ((hret r).const_mul (c : ℂ))).norm
  have hval : ‖(a : ℂ) * 1 + (b : ℂ) * 1 + (c : ℂ) * 1‖ = a + b + c := by
    rw [mul_one, mul_one, mul_one, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rwa [hval] at hlim

end Alignment

/-! ## 7. The spread readout is a hard-edge Dirichlet mode sum -/

section EdgeLaw

open Complex Unification.CoherenceEdgeLaw Unification.CoherenceEdgeLaw.Participation

/-- The hard-edge profile: equal participation of every mode up to the cut. -/
def hardEdge : ℝ → ℝ := fun _ => 1

lemma rotation_eq_cpow (τ : ℝ) {j : ℕ} (hj : j ≠ 0) :
    rotation τ j = (j : ℂ) ^ (-(τ : ℂ) * I) := by
  rw [phase_divisor τ j hj, neg_mul, Complex.cpow_neg]

theorem hardEdge_mass (N : ℕ) : modeMass hardEdge N = N := by
  simp [modeMass, hardEdge]

/-- **THEOREM**. The phase-corrected readout of the evolved spread state is its peak times the
hard-edge discrete coherence: `N^{iτ} · readout = peak · Σ_{j ≤ N} (j/N)^{-iτ} / N`. It uses the
resampling identity `mode_sum_scaled` of a `MellinExpansion` for the hard edge. -/
theorem spread_readout_coherence (h : MellinExpansion hardEdge) {E : ℝ} (hE : 0 ≤ E) {N : ℕ}
    (hN : 1 ≤ N) (τ : ℝ) :
    (N : ℂ) ^ ((τ : ℂ) * I) * readout (evolve τ (spread E N)) =
      (peak (spread E N) : ℂ) * discreteCoherence hardEdge N τ := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNr.ne'
  rw [readout_evolve (spread_supportedIn E N)]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [spread_apply, ite_eq_left hj, rotation_eq_cpow τ (by
      have := Finset.mem_Icc.mp hj; omega)]]
  rw [discreteCoherence, hardEdge_mass, h.mode_sum_scaled N τ, spread_peak hE]
  have hsq : Real.sqrt (N * E) = N * Real.sqrt (E / N) := by
    rw [← Real.sqrt_sq hNr.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNr.le]
    congr 1; field_simp
  rw [hsq, ← Finset.sum_mul]
  simp only [hardEdge, Complex.ofReal_one, one_mul]
  push_cast
  field_simp

/-- **THEOREM** (the ζ floor on the substrate readout). Normalise the readout of the evolved
spread state by its peak and undo the overall phase `N^{-iτ}`. The result misses the continuum
hard-edge coherence `φ̃(1 − iτ)` by at least `(‖ζ(iτ)‖ − err N τ) / N`. So at finite `N` the
substrate readout carries the discreteness of its modes. Premise: a `MellinExpansion` for the
hard edge, with remainder size `err`. -/
theorem spread_readout_floor (h : MellinExpansion hardEdge) {E : ℝ} (hE : 0 < E) {N : ℕ}
    (hN : 1 ≤ N) (τ : ℝ) :
    ‖riemannZeta (τ * I)‖ - h.err N τ ≤
      N * ‖(N : ℂ) ^ ((τ : ℂ) * I) * readout (evolve τ (spread E N)) / (peak (spread E N) : ℂ) -
        h.phiTilde (1 - τ * I)‖ := by
  have hpk : (peak (spread E N) : ℂ) ≠ 0 := by
    rw [spread_peak hE.le, Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hN) hE)).ne'
  rw [spread_readout_coherence h hE.le hN τ, mul_div_cancel_left₀ _ hpk, discreteCoherence,
    hardEdge_mass]
  have := zeta_floor h hN τ
  simpa [hardEdge] using this

end EdgeLaw

end HilbertSpine.NavierStokesSubstrate

#print axioms HilbertSpine.NavierStokesSubstrate.ActiveOn.supportedIn
#print axioms HilbertSpine.NavierStokesSubstrate.peak_nonneg
#print axioms HilbertSpine.NavierStokesSubstrate.peak_eq_sum
#print axioms HilbertSpine.NavierStokesSubstrate.readout_eq_sum
#print axioms HilbertSpine.NavierStokesSubstrate.norm_sq_eq_sum
#print axioms HilbertSpine.NavierStokesSubstrate.norm_readout_le
#print axioms HilbertSpine.NavierStokesSubstrate.peak_sq_le
#print axioms HilbertSpine.NavierStokesSubstrate.peak_le
#print axioms HilbertSpine.NavierStokesSubstrate.modes_needed
#print axioms HilbertSpine.NavierStokesSubstrate.modes_needed_of_energy
#print axioms HilbertSpine.NavierStokesSubstrate.spread_apply
#print axioms HilbertSpine.NavierStokesSubstrate.spread_supportedIn
#print axioms HilbertSpine.NavierStokesSubstrate.spread_active
#print axioms HilbertSpine.NavierStokesSubstrate.spread_card
#print axioms HilbertSpine.NavierStokesSubstrate.spread_norm_sq
#print axioms HilbertSpine.NavierStokesSubstrate.spread_peak
#print axioms HilbertSpine.NavierStokesSubstrate.spread_extremal
#print axioms HilbertSpine.NavierStokesSubstrate.evolve_apply
#print axioms HilbertSpine.NavierStokesSubstrate.rotation_ne_zero
#print axioms HilbertSpine.NavierStokesSubstrate.evolve_activeOn
#print axioms HilbertSpine.NavierStokesSubstrate.evolve_supportedIn
#print axioms HilbertSpine.NavierStokesSubstrate.peak_evolve
#print axioms HilbertSpine.NavierStokesSubstrate.readout_evolve
#print axioms HilbertSpine.NavierStokesSubstrate.leray_pos
#print axioms HilbertSpine.NavierStokesSubstrate.leray_sq
#print axioms HilbertSpine.NavierStokesSubstrate.requiredModes_ge
#print axioms HilbertSpine.NavierStokesSubstrate.required_modes
#print axioms HilbertSpine.NavierStokesSubstrate.requiredModes_tendsto
#print axioms HilbertSpine.NavierStokesSubstrate.peakSpeed_tendsto
#print axioms HilbertSpine.NavierStokesSubstrate.premise_diverges
#print axioms HilbertSpine.NavierStokesSubstrate.sigma_tendsto
#print axioms HilbertSpine.NavierStokesSubstrate.one_le_nModes
#print axioms HilbertSpine.NavierStokesSubstrate.ceil_le_nModes
#print axioms HilbertSpine.NavierStokesSubstrate.modeCount_le_nModes
#print axioms HilbertSpine.NavierStokesSubstrate.required_le_nModes
#print axioms HilbertSpine.NavierStokesSubstrate.spread_covers
#print axioms HilbertSpine.NavierStokesSubstrate.substrate_global
#print axioms HilbertSpine.NavierStokesSubstrate.aligned_pair
#print axioms HilbertSpine.NavierStokesSubstrate.no_triple_alignment
#print axioms HilbertSpine.NavierStokesSubstrate.coherent_only_at_zero
#print axioms HilbertSpine.NavierStokesSubstrate.readout_lt_capacity
#print axioms HilbertSpine.NavierStokesSubstrate.phases_return
#print axioms HilbertSpine.NavierStokesSubstrate.coherent_peak_approached
#print axioms HilbertSpine.NavierStokesSubstrate.hardEdge_mass
#print axioms HilbertSpine.NavierStokesSubstrate.spread_readout_coherence
#print axioms HilbertSpine.NavierStokesSubstrate.spread_readout_floor
