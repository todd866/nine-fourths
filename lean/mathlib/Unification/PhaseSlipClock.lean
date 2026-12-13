import Unification.WeakEntrainment
import Unification.TwoOscillatorLock
import Unification.PhaseSlipPeriod
import Unification.PrimePhaseCycles
import Unification.Landauer
import Unification.RecordPrice
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The phase-slip clock

Two coupled phase oscillators with relative phase `φ`, detuning `Δ`, and coupling `K > 0`
follow the Adler flow `dφ/dt = Δ − K sin φ`.

In plain words: near-alignment is where energy is exchanged between the two oscillators;
locking is the attractive basin around the stable relative phase; when detuning exceeds
coupling, phase slips occur at regular intervals and act as ticks; conservative slips on
their own are reversible, and the thermodynamic arrow enters only when slips are registered
in a finite reusable memory.

## Main results

1. **Locking (`fixed_point_iff`, `two_fixed_points_on_circle`, `stablePhase_spec`,
   `unstablePhase_spec`)**:
   A fixed point exists if and only if `|Δ| ≤ K` (reusing
   `Unification.TwoOscillatorLock.adler_fixed_point_iff`). For `|Δ| < K` there are
   exactly two fixed points modulo `2π`: a stable equilibrium `φ_* = arcsin(Δ/K)` with
   `sin φ_* = Δ/K`, `cos φ_* > 0`, and negative linearised rate `-√(K² - Δ²)`, and an
   unstable equilibrium `π - φ_*` with `cos < 0` and positive linearised rate `+√(K² - Δ²)`.
2. **Potential (`hasDerivAt_adlerPotential`, `potential_antitone_along_flow`,
   `stablePhase_isLocalMin`, `escapeBarrier_eq`, `escapeBarrier_zero_detuning`)**:
   `V(φ) = -Δ φ - K cos φ` is a gradient and Lyapunov potential (`dφ/dt = -V'(φ)`).
   For `|Δ| < K`, `φ_*` is a strict local minimum (the unique minimum on its basin
   `[π - φ_* - 2π, π - φ_*]`), `π - φ_*` is a local maximum, and the lower escape barrier
   height equals `2√(K² - Δ²) - 2|Δ| arccos(|Δ|/K)` (which equals `2K` at `Δ = 0` and
   vanishes at `|Δ| = K`).
3. **Slips (`slip_integral_pos`, `slip_integral_neg`, `slip_integral_abs`,
   `flow_periodic_mod_two_pi`, `flow_minimal_period_mod_two_pi`, `elapsed_time_one_slip`)**:
   For `|Δ| > K`, integrating `dφ / (Δ - K sin φ)` over `[0, 2π]` (reusing
   `Unification.PhaseSlipPeriod.slip_integral`) yields `±2π / √(Δ² - K²)`, and every global
   Adler trajectory is periodic modulo `2π` with minimal slip period `T = 2π / √(Δ² - K²)`.
   Conservative slips remain time-reversible under `(t, φ) ↦ (-t, π - φ)`
   (`adler_time_reversal`) with zero net divergence over a full cycle
   (`slip_cycle_net_divergence_zero`).
4. **Prime detuning (`prime_log_linearIndependent_int`, `prime_log_no_int_relation`,
   `primeDetuning_ne_zero`, `prime_pair_no_lock_and_slips`)**:
   Reusing `Unification.PrimePhaseCycles.modeEnergy_linearIndependent`, no nonzero integer
   combination of logarithms of finitely many distinct primes vanishes; in particular
   `Δ = log p - log q ≠ 0` for distinct primes `p ≠ q`, so whenever `0 ≤ K < |log p - log q|`
   the pair never locks and slips with period `2π / √((log p - log q)² - K²)`.
5. **Registration (`slip_registration_heat_ge`, `slip_registration_heat_per_period`,
   `slip_clock_heat_rate`, `prime_slip_clock_heat_rate`)**:
   Wiring directly to `Unification.Landauer` and `Unification.RecordPrice`, each slip
   recorded in a finite steady-cycle memory dissipates at least `k_B T_bath ln 2` of heat,
   and recording slips at the slip rate `1 / T` on a fixed finite memory yields the per-time
   heat floor `(k_B T_bath ln 2) / T = k_B T_bath ln 2 * √(Δ² - K²) / (2π)`.

## Readings

- **THESIS** (physics reading): coupled oscillatory modes exchange energy predominantly near
  phase alignment; locking holds a pair inside a potential well of depth
  `2√(K² - Δ²) - 2|Δ| arccos(|Δ|/K)`, while unlocked pairs advance by discrete phase slips
  that serve as clock ticks once written into finite dissipative memory.
- **THESIS** (biology reading): weakly coupled neural or cellular oscillators can remain
  unlocked (`|Δ| > K`) and still produce structured, period-modulated timing events (slips)
  whose irreversible physiological recording pays the per-tick Landauer heat bound.
-/

namespace Unification.PhaseSlipClock

open Filter Real Set
open scoped BigOperators Interval Topology

open WeakEntrainment (adlerRate)

/-- Relative phase modulo `2π`, reused from `Unification.WeakEntrainment`. -/
abbrev Phase := WeakEntrainment.Phase

/-- A global real-lifted trajectory of the Adler phase equation `dφ/dt = Δ - K sin φ`. -/
def FollowsAdler (Δ K : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt φ (adlerRate Δ K (φ t)) t

/-- The Adler phase velocity is `2π`-periodic in the relative phase. -/
theorem adlerRate_periodic (Δ K : ℝ) :
    Function.Periodic (adlerRate Δ K) (2 * π) := by
  intro φ
  simp only [adlerRate, sin_periodic φ]

/-- The Adler phase velocity descended to the circle `Phase = AddCircle (2π)`. -/
noncomputable def adlerRatePhase (Δ K : ℝ) : Phase → ℝ :=
  (adlerRate_periodic Δ K).lift

@[simp]
theorem adlerRatePhase_coe (Δ K φ : ℝ) :
    adlerRatePhase Δ K (φ : Phase) = adlerRate Δ K φ :=
  (adlerRate_periodic Δ K).lift_coe φ

/-- Derivative of the Adler phase velocity with respect to `φ`. -/
theorem hasDerivAt_adlerRate (Δ K φ : ℝ) :
    HasDerivAt (adlerRate Δ K) (-K * cos φ) φ := by
  have h := (hasDerivAt_const φ Δ).fun_sub ((hasDerivAt_sin φ).const_mul K)
  have hd : (0 : ℝ) - K * cos φ = -K * cos φ := by ring
  rw [hd] at h
  exact h

/-- Time-reversal involution of the Adler equation: if `φ(t)` solves `φ' = Δ - K sin φ`,
then `ψ(t) = π - φ(-t)` solves the same Adler equation. Conservative slips have no
intrinsic arrow of time prior to dissipative registration. -/
theorem adler_time_reversal {Δ K : ℝ} {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) :
    FollowsAdler Δ K (fun t => π - φ (-t)) := by
  intro t
  have hneg : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id' t).neg
  have hcomp : HasDerivAt (fun u : ℝ => φ (-u)) (-adlerRate Δ K (φ (-t))) t := by
    simpa only [Function.comp_def, mul_neg_one] using (hφ (-t)).comp t hneg
  have hsub : HasDerivAt (fun u : ℝ => π - φ (-u)) (adlerRate Δ K (φ (-t))) t := by
    simpa only [zero_sub, neg_neg] using (hasDerivAt_const t π).fun_sub hcomp
  simpa only [adlerRate, sin_pi_sub] using hsub

/-- Over a full `2π` slip cycle, the integral of the phase-space divergence `-K cos φ`
vanishes identically: contraction near alignment cancels expansion near anti-alignment. -/
theorem slip_cycle_net_divergence_zero (K : ℝ) :
    (∫ φ in (0 : ℝ)..2 * π, (-K * cos φ)) = 0 := by
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x => -K * sin x) (-K * cos φ) φ := fun φ _ =>
    (hasDerivAt_sin φ).const_mul (-K)
  have hcont : Continuous (fun φ : ℝ => -K * cos φ) := continuous_const.mul continuous_cos
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (2 * π))]
  simp [sin_two_pi, sin_zero]

/-! ### Section 1: Locking and fixed points modulo `2π` -/

/-- Canonical stable locked relative phase `φ_* = arcsin(Δ / K)` in `(-π/2, π/2)`. -/
noncomputable def stablePhase (Δ K : ℝ) : ℝ :=
  arcsin (Δ / K)

/-- Canonical unstable relative phase `π - arcsin(Δ / K)` in `(π/2, 3π/2)`. -/
noncomputable def unstablePhase (Δ K : ℝ) : ℝ :=
  π - stablePhase Δ K

/-- Locking criterion: the Adler equation `dφ/dt = Δ - K sin φ` admits a fixed point if and
only if `|Δ| ≤ K` (reusing `Unification.TwoOscillatorLock.adler_fixed_point_iff`). -/
theorem fixed_point_iff {Δ K : ℝ} (hK : 0 ≤ K) :
    (∃ φ : ℝ, adlerRate Δ K φ = 0) ↔ |Δ| ≤ K := by
  have h := TwoOscillatorLock.adler_fixed_point_iff Δ (K / 2)
  have h2K : 2 * (K / 2) = K := by ring
  have h2abs : 2 * |K / 2| = K := by
    rw [abs_of_nonneg (by linarith)]
    ring
  simpa only [h2K, h2abs] using h

/-- Circle-valued locking criterion on `Phase = AddCircle (2π)`. -/
theorem fixed_point_phase_iff {Δ K : ℝ} (hK : 0 ≤ K) :
    (∃ p : Phase, adlerRatePhase Δ K p = 0) ↔ |Δ| ≤ K := by
  rw [← fixed_point_iff hK]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective p
    exact ⟨φ, by simpa only [adlerRatePhase_coe] using hp⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨(φ : Phase), by simpa only [adlerRatePhase_coe] using hφ⟩

private theorem div_mem_Ioo_of_abs_lt {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    Δ / K ∈ Ioo (-1 : ℝ) 1 := by
  have habs : |Δ / K| < 1 := by
    rw [abs_div, abs_of_pos hK, div_lt_one hK]
    exact hΔ
  exact abs_lt.mp habs

private theorem div_mem_Icc_of_abs_le {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| ≤ K) :
    Δ / K ∈ Icc (-1 : ℝ) 1 := by
  have habs : |Δ / K| ≤ 1 := by
    rw [abs_div, abs_of_pos hK, div_le_one hK]
    exact hΔ
  exact abs_le.mp habs

private theorem mul_sqrt_one_sub_div_sq {Δ K : ℝ} (hK : 0 < K) :
    K * √(1 - (Δ / K) ^ 2) = √(K ^ 2 - Δ ^ 2) := by
  have hKne : K ≠ 0 := hK.ne'
  calc
    K * √(1 - (Δ / K) ^ 2) = √(K ^ 2) * √(1 - (Δ / K) ^ 2) := by rw [sqrt_sq hK.le]
    _ = √(K ^ 2 * (1 - (Δ / K) ^ 2)) := (sqrt_mul (sq_nonneg K) _).symm
    _ = √(K ^ 2 - Δ ^ 2) := by
      congr 1
      field_simp [hKne]

private theorem cos_stablePhase_eq {Δ K : ℝ} (hK : 0 < K) :
    cos (stablePhase Δ K) = √(K ^ 2 - Δ ^ 2) / K := by
  rw [stablePhase, cos_arcsin, eq_div_iff hK.ne', mul_comm, mul_sqrt_one_sub_div_sq hK]

/-- For `|Δ| < K` and `K > 0`, the stable equilibrium lies strictly inside `(-π/2, π/2)`. -/
theorem stablePhase_mem_Ioo {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    stablePhase Δ K ∈ Ioo (-(π / 2)) (π / 2) := by
  have hr := div_mem_Ioo_of_abs_lt hK hΔ
  exact ⟨neg_pi_div_two_lt_arcsin.mpr hr.1, arcsin_lt_pi_div_two.mpr hr.2⟩

/-- Exact coordinates and linear stability of `stablePhase Δ K` when `|Δ| < K` and `K > 0`:
`sin φ_* = Δ/K`, `cos φ_* = √(K² - Δ²)/K > 0`, zero Adler velocity, and negative derivative
`-√(K² - Δ²) < 0`. -/
theorem stablePhase_spec {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    sin (stablePhase Δ K) = Δ / K ∧
    cos (stablePhase Δ K) = √(K ^ 2 - Δ ^ 2) / K ∧
    0 < cos (stablePhase Δ K) ∧
    adlerRate Δ K (stablePhase Δ K) = 0 ∧
    deriv (adlerRate Δ K) (stablePhase Δ K) = -√(K ^ 2 - Δ ^ 2) ∧
    deriv (adlerRate Δ K) (stablePhase Δ K) < 0 := by
  have hr := div_mem_Ioo_of_abs_lt hK hΔ
  have hsq : 0 < K ^ 2 - Δ ^ 2 := by
    have h1 : Δ ^ 2 < K ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hK])
    linarith
  have hsin : sin (stablePhase Δ K) = Δ / K := sin_arcsin hr.1.le hr.2.le
  have hcos : cos (stablePhase Δ K) = √(K ^ 2 - Δ ^ 2) / K := cos_stablePhase_eq hK
  have hcos_pos : 0 < cos (stablePhase Δ K) := by
    rw [hcos]
    exact div_pos (sqrt_pos.mpr hsq) hK
  have hrate : adlerRate Δ K (stablePhase Δ K) = 0 := by
    rw [adlerRate, hsin, mul_div_cancel₀ _ hK.ne', sub_self]
  have hderiv : deriv (adlerRate Δ K) (stablePhase Δ K) = -√(K ^ 2 - Δ ^ 2) := by
    rw [(hasDerivAt_adlerRate Δ K (stablePhase Δ K)).deriv, hcos]
    field_simp [hK.ne']
  have hderiv_neg : deriv (adlerRate Δ K) (stablePhase Δ K) < 0 := by
    rw [hderiv]
    exact neg_neg_of_pos (sqrt_pos.mpr hsq)
  exact ⟨hsin, hcos, hcos_pos, hrate, hderiv, hderiv_neg⟩

/-- Exact coordinates and linear instability of `unstablePhase Δ K` when `|Δ| < K` and `K > 0`:
`sin φ_u = Δ/K`, `cos φ_u = -√(K² - Δ²)/K < 0`, zero Adler velocity, and positive derivative
`+√(K² - Δ²) > 0`. -/
theorem unstablePhase_spec {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    sin (unstablePhase Δ K) = Δ / K ∧
    cos (unstablePhase Δ K) = -(√(K ^ 2 - Δ ^ 2) / K) ∧
    cos (unstablePhase Δ K) < 0 ∧
    adlerRate Δ K (unstablePhase Δ K) = 0 ∧
    deriv (adlerRate Δ K) (unstablePhase Δ K) = √(K ^ 2 - Δ ^ 2) ∧
    0 < deriv (adlerRate Δ K) (unstablePhase Δ K) := by
  have hs := stablePhase_spec hK hΔ
  have hsq : 0 < K ^ 2 - Δ ^ 2 := by
    have h1 : Δ ^ 2 < K ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hK])
    linarith
  have hsin : sin (unstablePhase Δ K) = Δ / K := by
    rw [unstablePhase, sin_pi_sub]
    exact hs.1
  have hcos : cos (unstablePhase Δ K) = -(√(K ^ 2 - Δ ^ 2) / K) := by
    rw [unstablePhase, cos_pi_sub, hs.2.1]
  have hcos_neg : cos (unstablePhase Δ K) < 0 := by
    rw [hcos]
    exact neg_neg_of_pos (div_pos (sqrt_pos.mpr hsq) hK)
  have hrate : adlerRate Δ K (unstablePhase Δ K) = 0 := by
    rw [adlerRate, hsin, mul_div_cancel₀ _ hK.ne', sub_self]
  have hderiv : deriv (adlerRate Δ K) (unstablePhase Δ K) = √(K ^ 2 - Δ ^ 2) := by
    rw [(hasDerivAt_adlerRate Δ K (unstablePhase Δ K)).deriv, hcos]
    field_simp [hK.ne']
  have hderiv_pos : 0 < deriv (adlerRate Δ K) (unstablePhase Δ K) := by
    rw [hderiv]
    exact sqrt_pos.mpr hsq
  exact ⟨hsin, hcos, hcos_neg, hrate, hderiv, hderiv_pos⟩

/-- For `|Δ| < K`, the stable and unstable equilibria are distinct modulo `2π`. -/
theorem stable_ne_unstable_phase {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    ((stablePhase Δ K : ℝ) : Phase) ≠ ((unstablePhase Δ K : ℝ) : Phase) := by
  intro heq
  have hzero : ((unstablePhase Δ K - stablePhase Δ K : ℝ) : Phase) = 0 := by
    rw [AddCircle.coe_sub, sub_eq_zero]
    exact heq.symm
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨k, hk⟩ := hzero
  rw [zsmul_eq_mul] at hk
  have hmem := stablePhase_mem_Ioo hK hΔ
  have hdiff_pos : 0 < unstablePhase Δ K - stablePhase Δ K := by
    unfold unstablePhase stablePhase at *
    linarith [hmem.2]
  have hdiff_lt : unstablePhase Δ K - stablePhase Δ K < 2 * π := by
    unfold unstablePhase stablePhase at *
    linarith [hmem.1]
  rw [← hk] at hdiff_pos hdiff_lt
  have hpi : 0 < 2 * π := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
  have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- All real fixed points of `adlerRate Δ K` for `|Δ| < K` are the `2π`-shifts of
`stablePhase Δ K` and `unstablePhase Δ K`. -/
theorem fixed_points_mod_two_pi {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) (φ : ℝ) :
    adlerRate Δ K φ = 0 ↔
      ∃ k : ℤ, φ = stablePhase Δ K + k * (2 * π) ∨ φ = unstablePhase Δ K + k * (2 * π) := by
  have hs := stablePhase_spec hK hΔ
  constructor
  · intro hzero
    have hsin : sin (stablePhase Δ K) = sin φ := by
      have h1 : Δ = K * sin φ := sub_eq_zero.mp hzero
      rw [hs.1, h1, mul_div_cancel_left₀ _ hK.ne']
    obtain ⟨k, hk | hk⟩ := sin_eq_sin_iff.mp hsin
    · exact ⟨k, Or.inl (by linarith)⟩
    · refine ⟨k, Or.inr ?_⟩
      unfold unstablePhase stablePhase at *
      linarith
  · rintro ⟨k, rfl | rfl⟩
    · have hp := (adlerRate_periodic Δ K).int_mul k (stablePhase Δ K)
      simpa only [add_comm (stablePhase Δ K), mul_comm (k : ℝ), hs.2.2.2.1] using hp
    · have hp := (adlerRate_periodic Δ K).int_mul k (unstablePhase Δ K)
      have hu := (unstablePhase_spec hK hΔ).2.2.2.1
      simpa only [add_comm (unstablePhase Δ K), mul_comm (k : ℝ), hu] using hp

/-- For `|Δ| < K` and `K > 0`, the Adler flow on the circle `Phase = AddCircle (2π)` has
exactly two fixed points: the stable class and the unstable class. -/
theorem two_fixed_points_on_circle {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    {p : Phase | adlerRatePhase Δ K p = 0} =
      {((stablePhase Δ K : ℝ) : Phase), ((unstablePhase Δ K : ℝ) : Phase)} ∧
    ((stablePhase Δ K : ℝ) : Phase) ≠ ((unstablePhase Δ K : ℝ) : Phase) := by
  refine ⟨?_, stable_ne_unstable_phase hK hΔ⟩
  ext p
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective p
  simp only [Set.mem_ofPred_eq, adlerRatePhase_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [fixed_points_mod_two_pi hK hΔ]
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · left
      rw [AddCircle.coe_add, show (k : ℝ) * (2 * π) = k • (2 * π) by rw [zsmul_eq_mul],
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
    · right
      rw [AddCircle.coe_add, show (k : ℝ) * (2 * π) = k • (2 * π) by rw [zsmul_eq_mul],
        AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  · rintro (h | h)
    · have hz : ((φ - stablePhase Δ K : ℝ) : Phase) = 0 := by
        rw [AddCircle.coe_sub, h, sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hz
      obtain ⟨k, hk⟩ := hz
      rw [zsmul_eq_mul] at hk
      exact ⟨k, Or.inl (by linarith)⟩
    · have hz : ((φ - unstablePhase Δ K : ℝ) : Phase) = 0 := by
        rw [AddCircle.coe_sub, h, sub_self]
      rw [AddCircle.coe_eq_zero_iff] at hz
      obtain ⟨k, hk⟩ := hz
      rw [zsmul_eq_mul] at hk
      exact ⟨k, Or.inr (by linarith)⟩

/-- On the left side `(φ_u - 2π, φ_*)` of the locking basin, the Adler flow is strictly
positive, pushing the relative phase rightward toward `φ_*`. -/
theorem adlerRate_pos_on_left_basin {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) {φ : ℝ}
    (hlo : unstablePhase Δ K - 2 * π < φ) (hhi : φ < stablePhase Δ K) :
    0 < adlerRate Δ K φ := by
  have hs := stablePhase_spec hK hΔ
  have hmem := stablePhase_mem_Ioo hK hΔ
  have hsin_lt : sin φ < sin (stablePhase Δ K) := by
    by_cases hge : -(π / 2) ≤ φ
    · exact strictMonoOn_sin ⟨hge, hhi.le.trans hmem.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩ hhi
    · push Not at hge
      have hψ_lo : -(π / 2) ≤ -π - φ := by linarith [hmem.1, hlo, show unstablePhase Δ K = π - stablePhase Δ K from rfl]
      have hψ_hi : -π - φ < stablePhase Δ K := by
        unfold unstablePhase at hlo
        linarith
      have hsin_eq : sin φ = sin (-π - φ) := by
        rw [show -π - φ = -(φ + π) by ring, sin_neg, sin_add_pi, neg_neg]
      rw [hsin_eq]
      exact strictMonoOn_sin ⟨hψ_lo, hψ_hi.le.trans hmem.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩ hψ_hi
  have hKsin : K * sin φ < Δ := by
    have h1 : K * sin φ < K * sin (stablePhase Δ K) := mul_lt_mul_of_pos_left hsin_lt hK
    rwa [hs.1, mul_div_cancel₀ _ hK.ne'] at h1
  exact sub_pos.mpr hKsin

/-- On the right side `(φ_*, φ_u)` of the locking basin, the Adler flow is strictly negative,
pulling the relative phase leftward toward `φ_*`. -/
theorem adlerRate_neg_on_right_basin {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) {φ : ℝ}
    (hlo : stablePhase Δ K < φ) (hhi : φ < unstablePhase Δ K) :
    adlerRate Δ K φ < 0 := by
  have hs := stablePhase_spec hK hΔ
  have hmem := stablePhase_mem_Ioo hK hΔ
  have hsin_gt : sin (stablePhase Δ K) < sin φ := by
    by_cases hle : φ ≤ π / 2
    · exact strictMonoOn_sin ⟨hmem.1.le, hmem.2.le⟩ ⟨hmem.1.le.trans hlo.le, hle⟩ hlo
    · push Not at hle
      have hψ_lo : stablePhase Δ K < π - φ := by
        unfold unstablePhase at hhi
        linarith
      have hψ_hi : π - φ ≤ π / 2 := by linarith
      rw [← sin_pi_sub φ]
      exact strictMonoOn_sin ⟨hmem.1.le, hmem.2.le⟩ ⟨hmem.1.le.trans hψ_lo.le, hψ_hi⟩ hψ_lo
  have hKsin : Δ < K * sin φ := by
    have h1 : K * sin (stablePhase Δ K) < K * sin φ := mul_lt_mul_of_pos_left hsin_gt hK
    rwa [hs.1, mul_div_cancel₀ _ hK.ne'] at h1
  exact sub_neg.mpr hKsin

/-! ### Section 2: Tilted washboard potential and barrier height -/

/-- The tilted washboard (Lyapunov / gradient) potential `V(φ) = -Δ φ - K cos φ` for the
Adler flow. -/
noncomputable def adlerPotential (Δ K φ : ℝ) : ℝ :=
  -Δ * φ - K * cos φ

/-- Gradient relation: `V'(φ) = -(Δ - K sin φ) = -adlerRate Δ K φ`. -/
theorem hasDerivAt_adlerPotential (Δ K φ : ℝ) :
    HasDerivAt (adlerPotential Δ K) (-adlerRate Δ K φ) φ := by
  have h1 : HasDerivAt (fun x : ℝ => -Δ * x) (-Δ) φ := by
    simpa only [mul_one] using (hasDerivAt_id' φ).const_mul (-Δ)
  have h2 : HasDerivAt (fun x : ℝ => K * cos x) (K * (-sin φ)) φ :=
    (hasDerivAt_cos φ).const_mul K
  have hsub := h1.fun_sub h2
  have hd : -Δ - K * -sin φ = -adlerRate Δ K φ := by
    unfold adlerRate
    ring
  rw [hd] at hsub
  exact hsub

/-- The Adler vector field is the negative gradient of `adlerPotential`: `dφ/dt = -V'(φ)`. -/
theorem adlerRate_eq_neg_deriv_potential (Δ K φ : ℝ) :
    adlerRate Δ K φ = -deriv (adlerPotential Δ K) φ := by
  rw [(hasDerivAt_adlerPotential Δ K φ).deriv, neg_neg]

/-- Lyapunov dissipation along any Adler trajectory: `d/dt V(φ(t)) = -(adlerRate Δ K (φ t))² ≤ 0`. -/
theorem potential_lyapunov_deriv {Δ K : ℝ} {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) (t : ℝ) :
    HasDerivAt (fun u => adlerPotential Δ K (φ u)) (-(adlerRate Δ K (φ t)) ^ 2) t := by
  have h := (hasDerivAt_adlerPotential Δ K (φ t)).comp t (hφ t)
  have hd : -adlerRate Δ K (φ t) * adlerRate Δ K (φ t) = -(adlerRate Δ K (φ t)) ^ 2 := by ring
  simpa only [Function.comp_def, hd] using h

/-- `adlerPotential` is nonincreasing along every Adler trajectory. -/
theorem potential_antitone_along_flow {Δ K : ℝ} {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) :
    Antitone (fun t => adlerPotential Δ K (φ t)) := by
  apply antitone_of_deriv_nonpos
  · exact fun t => (potential_lyapunov_deriv hφ t).differentiableAt
  · intro t
    rw [(potential_lyapunov_deriv hφ t).deriv]
    exact neg_nonpos.mpr (sq_nonneg _)

/-- On the left half `[φ_u - 2π, φ_*]` of the basin, `V` is strictly decreasing. -/
theorem potential_strictAnti_left_basin {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    StrictAntiOn (adlerPotential Δ K) (Icc (unstablePhase Δ K - 2 * π) (stablePhase Δ K)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · exact ((continuous_const.mul continuous_id).sub
      (continuous_const.mul continuous_cos)).continuousOn
  · intro φ hφ
    rw [interior_Icc] at hφ
    rw [(hasDerivAt_adlerPotential Δ K φ).deriv]
    exact neg_neg_of_pos (adlerRate_pos_on_left_basin hK hΔ hφ.1 hφ.2)

/-- On the right half `[φ_*, φ_u]` of the basin, `V` is strictly increasing. -/
theorem potential_strictMono_right_basin {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    StrictMonoOn (adlerPotential Δ K) (Icc (stablePhase Δ K) (unstablePhase Δ K)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact ((continuous_const.mul continuous_id).sub
      (continuous_const.mul continuous_cos)).continuousOn
  · intro φ hφ
    rw [interior_Icc] at hφ
    rw [(hasDerivAt_adlerPotential Δ K φ).deriv]
    exact neg_pos.mpr (adlerRate_neg_on_right_basin hK hΔ hφ.1 hφ.2)

/-- The stable equilibrium `φ_*` is the unique strict minimum of `V` on the entire basin
`[φ_u - 2π, φ_u]`. -/
theorem stablePhase_strict_basin_min {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) {φ : ℝ}
    (hφ : φ ∈ Icc (unstablePhase Δ K - 2 * π) (unstablePhase Δ K))
    (hne : φ ≠ stablePhase Δ K) :
    adlerPotential Δ K (stablePhase Δ K) < adlerPotential Δ K φ := by
  have hmem := stablePhase_mem_Ioo hK hΔ
  have hlo_lt : unstablePhase Δ K - 2 * π < stablePhase Δ K := by
    unfold unstablePhase at *; linarith [hmem.1]
  have hhi_lt : stablePhase Δ K < unstablePhase Δ K := by
    unfold unstablePhase at *; linarith [hmem.2]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact potential_strictAnti_left_basin hK hΔ ⟨hφ.1, hlt.le⟩ ⟨hlo_lt.le, le_rfl⟩ hlt
  · exact potential_strictMono_right_basin hK hΔ ⟨le_rfl, hhi_lt.le⟩ ⟨hgt.le, hφ.2⟩ hgt

/-- For `|Δ| < K` and `K > 0`, the stable fixed point `stablePhase Δ K` is a local minimum
of the Adler potential `V`. -/
theorem stablePhase_isLocalMin {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    IsLocalMin (adlerPotential Δ K) (stablePhase Δ K) := by
  have hmem := stablePhase_mem_Ioo hK hΔ
  have hlo_lt : unstablePhase Δ K - 2 * π < stablePhase Δ K := by
    unfold unstablePhase at *; linarith [hmem.1]
  have hhi_lt : stablePhase Δ K < unstablePhase Δ K := by
    unfold unstablePhase at *; linarith [hmem.2]
  have hnhds : Ioo (unstablePhase Δ K - 2 * π) (unstablePhase Δ K) ∈ 𝓝 (stablePhase Δ K) :=
    Ioo_mem_nhds hlo_lt hhi_lt
  filter_upwards [hnhds] with φ hφ
  by_cases heq : φ = stablePhase Δ K
  · simp [heq]
  · exact (stablePhase_strict_basin_min hK hΔ ⟨hφ.1.le, hφ.2.le⟩ heq).le

/-- For `|Δ| < K` and `K > 0`, the unstable fixed point `unstablePhase Δ K` is a local
maximum of the Adler potential `V`. -/
theorem unstablePhase_isLocalMax {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    IsLocalMax (adlerPotential Δ K) (unstablePhase Δ K) := by
  have hmem := stablePhase_mem_Ioo hK hΔ
  have hlo_lt : stablePhase Δ K < unstablePhase Δ K := by
    unfold unstablePhase at *; linarith [hmem.2]
  have hhi_lt : unstablePhase Δ K < stablePhase Δ K + 2 * π := by
    unfold unstablePhase at *; linarith [hmem.1]
  have hanti_right :
      StrictAntiOn (adlerPotential Δ K) (Icc (unstablePhase Δ K) (stablePhase Δ K + 2 * π)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · exact ((continuous_const.mul continuous_id).sub
        (continuous_const.mul continuous_cos)).continuousOn
    · intro φ hφ
      rw [interior_Icc] at hφ
      rw [(hasDerivAt_adlerPotential Δ K φ).deriv]
      have hshift : adlerRate Δ K φ = adlerRate Δ K (φ - 2 * π) := by
        simpa only [sub_add_cancel] using (adlerRate_periodic Δ K (φ - 2 * π))
      rw [hshift]
      exact neg_neg_of_pos (adlerRate_pos_on_left_basin hK hΔ (by linarith [hφ.1]) (by linarith [hφ.2]))
  have hnhds : Ioo (stablePhase Δ K) (stablePhase Δ K + 2 * π) ∈ 𝓝 (unstablePhase Δ K) :=
    Ioo_mem_nhds hlo_lt hhi_lt
  filter_upwards [hnhds] with φ hφ
  rcases le_or_gt φ (unstablePhase Δ K) with hle | hgt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (potential_strictMono_right_basin hK hΔ ⟨hφ.1.le, hle⟩ ⟨hlo_lt.le, le_rfl⟩ hlt).le
  · exact (hanti_right ⟨le_rfl, hhi_lt.le⟩ ⟨hgt.le, hφ.2.le⟩ hgt).le

/-- Potential barrier from `φ_*` to the right unstable equilibrium `φ_u = π - φ_*`. -/
noncomputable def rightBarrier (Δ K : ℝ) : ℝ :=
  adlerPotential Δ K (unstablePhase Δ K) - adlerPotential Δ K (stablePhase Δ K)

/-- Potential barrier from `φ_*` to the left unstable equilibrium `φ_u - 2π = -π - φ_*`. -/
noncomputable def leftBarrier (Δ K : ℝ) : ℝ :=
  adlerPotential Δ K (unstablePhase Δ K - 2 * π) - adlerPotential Δ K (stablePhase Δ K)

/-- Escape barrier height of the locking well: the lower of the two neighbouring barriers
separating `φ_*` from `φ_u` and `φ_u - 2π`. -/
noncomputable def escapeBarrier (Δ K : ℝ) : ℝ :=
  min (rightBarrier Δ K) (leftBarrier Δ K)

/-- Exact closed form of the right barrier height:
`V(φ_u) - V(φ_*) = 2√(K² - Δ²) - 2 Δ arccos(Δ / K)`. -/
theorem rightBarrier_eq {Δ K : ℝ} (hK : 0 < K) (_hΔ : |Δ| ≤ K) :
    rightBarrier Δ K = 2 * √(K ^ 2 - Δ ^ 2) - 2 * Δ * arccos (Δ / K) := by
  unfold rightBarrier adlerPotential unstablePhase stablePhase
  rw [cos_pi_sub, cos_arcsin, arccos_eq_pi_div_two_sub_arcsin]
  have hKmul := mul_sqrt_one_sub_div_sq (Δ := Δ) hK
  linarith

/-- Exact closed form of the left barrier height:
`V(φ_u - 2π) - V(φ_*) = 2√(K² - Δ²) + 2 Δ arccos(-Δ / K)`. -/
theorem leftBarrier_eq {Δ K : ℝ} (hK : 0 < K) (_hΔ : |Δ| ≤ K) :
    leftBarrier Δ K = 2 * √(K ^ 2 - Δ ^ 2) + 2 * Δ * arccos (-(Δ / K)) := by
  unfold leftBarrier adlerPotential unstablePhase stablePhase
  have hcos : cos (π - arcsin (Δ / K) - 2 * π) = -cos (arcsin (Δ / K)) := by
    rw [show π - arcsin (Δ / K) - 2 * π = (π - arcsin (Δ / K)) - 2 * π by ring,
      cos_sub_two_pi, cos_pi_sub]
  rw [hcos, cos_arcsin, arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]
  have hKmul := mul_sqrt_one_sub_div_sq (Δ := Δ) hK
  linarith

/-- Exact closed form of the escape (lower) barrier height for any detuning `|Δ| ≤ K`:
`escapeBarrier Δ K = 2√(K² - Δ²) - 2|Δ| arccos(|Δ| / K)`. -/
theorem escapeBarrier_eq {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| ≤ K) :
    escapeBarrier Δ K = 2 * √(K ^ 2 - Δ ^ 2) - 2 * |Δ| * arccos (|Δ| / K) := by
  unfold escapeBarrier
  rw [rightBarrier_eq hK hΔ, leftBarrier_eq hK hΔ]
  have hsum : arccos (Δ / K) + arccos (-(Δ / K)) = π := by
    rw [arccos_eq_pi_div_two_sub_arcsin, arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]
    ring
  rcases le_or_gt 0 Δ with hnonneg | hneg
  · have hle : 2 * √(K ^ 2 - Δ ^ 2) - 2 * Δ * arccos (Δ / K) ≤
        2 * √(K ^ 2 - Δ ^ 2) + 2 * Δ * arccos (-(Δ / K)) := by
      have hdiff : (2 * √(K ^ 2 - Δ ^ 2) + 2 * Δ * arccos (-(Δ / K))) -
          (2 * √(K ^ 2 - Δ ^ 2) - 2 * Δ * arccos (Δ / K)) = 2 * Δ * π := by
        linear_combination 2 * Δ * hsum
      have hnn : 0 ≤ 2 * Δ * π := by positivity
      linarith
    rw [min_eq_left hle, abs_of_nonneg hnonneg]
  · have hle : 2 * √(K ^ 2 - Δ ^ 2) + 2 * Δ * arccos (-(Δ / K)) ≤
        2 * √(K ^ 2 - Δ ^ 2) - 2 * Δ * arccos (Δ / K) := by
      have hdiff : (2 * √(K ^ 2 - Δ ^ 2) - 2 * Δ * arccos (Δ / K)) -
          (2 * √(K ^ 2 - Δ ^ 2) + 2 * Δ * arccos (-(Δ / K))) = -2 * Δ * π := by
        linear_combination -2 * Δ * hsum
      have hnn : 0 ≤ -2 * Δ * π := by nlinarith [pi_pos]
      linarith
    rw [min_eq_right hle, abs_of_neg hneg, neg_div]
    ring

/-- The escape barrier height is strictly positive throughout the locking regime `|Δ| < K`. -/
theorem escapeBarrier_pos {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    0 < escapeBarrier Δ K := by
  have hmem := stablePhase_mem_Ioo hK hΔ
  have hlo : unstablePhase Δ K - 2 * π < stablePhase Δ K := by
    unfold unstablePhase at *; linarith [hmem.1]
  have hhi : stablePhase Δ K < unstablePhase Δ K := by
    unfold unstablePhase at *; linarith [hmem.2]
  unfold escapeBarrier rightBarrier leftBarrier
  refine lt_min ?_ ?_
  · exact sub_pos.mpr (stablePhase_strict_basin_min hK hΔ ⟨hlo.le.trans hhi.le, le_rfl⟩ hhi.ne')
  · exact sub_pos.mpr (stablePhase_strict_basin_min hK hΔ ⟨le_rfl, hlo.le.trans hhi.le⟩ hlo.ne)

/-- At zero detuning (`Δ = 0`), both barriers and the escape barrier equal `2 K`. -/
theorem escapeBarrier_zero_detuning {K : ℝ} (hK : 0 < K) :
    rightBarrier 0 K = 2 * K ∧ leftBarrier 0 K = 2 * K ∧ escapeBarrier 0 K = 2 * K := by
  have hΔ : |(0 : ℝ)| ≤ K := by simpa using hK.le
  have hr := rightBarrier_eq hK hΔ
  have hl := leftBarrier_eq hK hΔ
  have he := escapeBarrier_eq hK hΔ
  simp only [zero_pow two_ne_zero, sub_zero, sqrt_sq hK.le, mul_zero, zero_mul,
    sub_zero, add_zero, abs_zero] at hr hl he
  exact ⟨hr, hl, he⟩

/-- At the locking threshold `|Δ| = K`, the escape barrier vanishes. -/
theorem escapeBarrier_threshold {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| = K) :
    escapeBarrier Δ K = 0 := by
  rw [escapeBarrier_eq hK hΔ.le, hΔ, div_self hK.ne', arccos_eq_zero.mpr le_rfl]
  have hsq : K ^ 2 - Δ ^ 2 = 0 := by
    have : Δ ^ 2 = K ^ 2 := by rw [← sq_abs Δ, hΔ]
    linarith
  simp [hsq]

/-! ### Section 3: Phase slips and exact slip period for `|Δ| > K` -/

/-- Exact Adler phase-slip period `T = 2π / √(Δ² - K²)` for `|Δ| > K`. -/
noncomputable def slipPeriod (Δ K : ℝ) : ℝ :=
  2 * π / √(Δ ^ 2 - K ^ 2)

/-- For `|Δ| > K ≥ 0`, the slip period `2π / √(Δ² - K²)` is strictly positive. -/
theorem slipPeriod_pos {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|) :
    0 < slipPeriod Δ K := by
  have hsq : 0 < Δ ^ 2 - K ^ 2 := by
    have : K ^ 2 < Δ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hK])
    linarith
  exact div_pos (by positivity) (sqrt_pos.mpr hsq)

/-- Explicit slip-period integral for positive detuning `Δ > K ≥ 0`, reusing
`Unification.PhaseSlipPeriod.slip_integral`. -/
theorem slip_integral_pos {Δ K : ℝ} (hK : 0 ≤ K) (hΔ : K < Δ) :
    (∫ φ in (0 : ℝ)..2 * π, 1 / adlerRate Δ K φ) = slipPeriod Δ K :=
  PhaseSlipPeriod.slip_integral hK hΔ

/-- Explicit slip-period integral for negative detuning `Δ < -K` (`K ≥ 0`). -/
theorem slip_integral_neg {Δ K : ℝ} (hK : 0 ≤ K) (hΔ : Δ < -K) :
    (∫ φ in (0 : ℝ)..2 * π, 1 / adlerRate Δ K φ) = -slipPeriod Δ K := by
  let g := fun φ : ℝ => 1 / adlerRate (-Δ) K φ
  have hper : Function.Periodic g (2 * π) := fun φ => by
    simp only [g, adlerRate, sin_periodic φ]
  have hcongr : ∀ φ : ℝ, 1 / adlerRate Δ K φ = -g (φ + π) := by
    intro φ
    dsimp only [g]
    unfold adlerRate
    rw [sin_add_pi]
    have hden : Δ - K * sin φ = -(-Δ - K * -sin φ) := by ring
    rw [hden, div_neg]
  calc
    (∫ φ in (0 : ℝ)..2 * π, 1 / adlerRate Δ K φ)
        = ∫ φ in (0 : ℝ)..2 * π, -g (φ + π) := by
          refine intervalIntegral.integral_congr fun φ _ => hcongr φ
    _ = -(∫ φ in (0 : ℝ)..2 * π, g (φ + π)) := intervalIntegral.integral_neg
    _ = -(∫ φ in (0 + π)..(2 * π + π), g φ) := by
          rw [intervalIntegral.integral_comp_add_right]
    _ = -(∫ φ in (0 : ℝ)..2 * π, g φ) := by
          congr 1
          simpa only [zero_add, add_comm (2 * π)] using hper.intervalIntegral_add_eq π 0
    _ = -(2 * π / √((-Δ) ^ 2 - K ^ 2)) := by
          dsimp only [g, adlerRate]
          rw [PhaseSlipPeriod.slip_integral hK (by linarith : K < -Δ)]
    _ = -slipPeriod Δ K := by
          unfold slipPeriod
          rw [neg_sq]

/-- Unsigned slip-period integral valid for both signs of supercritical detuning `|Δ| > K ≥ 0`:
`∫₀^{2π} dφ / |Δ - K sin φ| = 2π / √(Δ² - K²)`. -/
theorem slip_integral_abs {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|) :
    (∫ φ in (0 : ℝ)..2 * π, 1 / |adlerRate Δ K φ|) = slipPeriod Δ K := by
  have hdrift := TwoOscillatorLock.adler_no_lock_drift
    (Δω := Δ) (K := K / 2) (by rwa [abs_of_nonneg (by linarith), show 2 * (K / 2) = K by ring])
  have h2K : 2 * (K / 2) = K := by ring
  rcases hdrift.2 with ⟨hΔpos, hrate_pos⟩ | ⟨hΔneg, hrate_neg⟩
  · have hΔ : K < Δ := by rwa [abs_of_pos hΔpos] at hweak
    have hEq : ∀ φ : ℝ, 1 / |adlerRate Δ K φ| = 1 / adlerRate Δ K φ := fun φ => by
      have hp : 0 < adlerRate Δ K φ := by simpa only [h2K] using hrate_pos φ
      rw [abs_of_pos hp]
    rw [intervalIntegral.integral_congr fun φ _ => hEq φ]
    exact slip_integral_pos hK hΔ
  · have hΔ : Δ < -K := by
      rw [abs_of_neg hΔneg] at hweak
      linarith
    have hEq : ∀ φ : ℝ, 1 / |adlerRate Δ K φ| = -(1 / adlerRate Δ K φ) := fun φ => by
      have hn : adlerRate Δ K φ < 0 := by simpa only [h2K] using hrate_neg φ
      rw [abs_of_neg hn, div_neg]
    rw [intervalIntegral.integral_congr fun φ _ => hEq φ, intervalIntegral.integral_neg,
      slip_integral_neg hK hΔ, neg_neg]

private theorem flow_primitive_eq {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|)
    {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) (t u : ℝ) :
    (∫ θ in φ t..φ u, 1 / adlerRate Δ K θ) = u - t := by
  let f := fun θ : ℝ => 1 / adlerRate Δ K θ
  have hrate (θ : ℝ) : adlerRate Δ K θ ≠ 0 := WeakEntrainment.adler_no_lock hK hweak θ
  have hcont : Continuous f :=
    continuous_const.div (continuous_const.sub (continuous_const.mul continuous_sin)) hrate
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x => (∫ θ in φ t..φ x, f θ) - (x - t)) 0 s := by
    intro s
    have hprim := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (φ t) (φ s))
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    have hcomp : HasDerivAt (fun x => ∫ θ in φ t..φ x, f θ) 1 s := by
      simpa only [Function.comp_def, f, smul_eq_mul, ← mul_div_assoc, mul_one,
        div_self (hrate (φ s))] using hprim.scomp_of_eq s (hφ s) rfl
    have hlin : HasDerivAt (fun x : ℝ => x - t) 1 s := (hasDerivAt_id' s).sub_const t
    simpa only [sub_self] using hcomp.fun_sub hlin
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt) (fun s => (hderiv s).deriv) u t
  simp only [intervalIntegral.integral_same, sub_self] at hconst
  linarith

/-- For positive supercritical detuning `Δ > K ≥ 0`, every global Adler trajectory advances
by exactly `+2π` over one slip period `T = 2π / √(Δ² - K²)`. -/
theorem flow_advance_pos {Δ K : ℝ} (hK : 0 ≤ K) (hΔ : K < Δ)
    {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) (t : ℝ) :
    φ (t + slipPeriod Δ K) = φ t + 2 * π := by
  have hweak : K < |Δ| := by rwa [abs_of_pos (hK.trans_lt hΔ)]
  let f := fun θ : ℝ => 1 / adlerRate Δ K θ
  have hpos (θ : ℝ) : 0 < adlerRate Δ K θ := by
    have hb : K * sin θ ≤ K := mul_le_of_le_one_right hK (sin_le_one θ)
    unfold adlerRate; linarith
  have hcont : Continuous f :=
    continuous_const.div (continuous_const.sub (continuous_const.mul continuous_sin))
      (fun θ => (hpos θ).ne')
  let G := fun ψ : ℝ => ∫ θ in φ t..ψ, f θ
  have hG_strict : StrictMono G := by
    apply strictMono_of_deriv_pos
    intro ψ
    have hprim := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (φ t) ψ)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    rw [hprim.deriv]
    exact one_div_pos.mpr (hpos ψ)
  have hper : Function.Periodic f (2 * π) := fun θ => by
    simp only [f, adlerRate, sin_periodic θ]
  have hG_lhs : G (φ (t + slipPeriod Δ K)) = slipPeriod Δ K := by
    simpa only [G, f, add_sub_cancel_left] using flow_primitive_eq hK hweak hφ t (t + slipPeriod Δ K)
  have hG_rhs : G (φ t + 2 * π) = slipPeriod Δ K := by
    dsimp only [G]
    rw [hper.intervalIntegral_add_eq (φ t) 0, zero_add]
    exact slip_integral_pos hK hΔ
  exact hG_strict.injective (hG_lhs.trans hG_rhs.symm)

/-- For negative supercritical detuning `Δ < -K` (`K ≥ 0`), every global Adler trajectory
advances by exactly `-2π` over one slip period `T = 2π / √(Δ² - K²)`. -/
theorem flow_advance_neg {Δ K : ℝ} (hK : 0 ≤ K) (hΔ : Δ < -K)
    {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) (t : ℝ) :
    φ (t + slipPeriod Δ K) = φ t - 2 * π := by
  have hweak : K < |Δ| := by
    rw [abs_of_neg (by linarith)]
    linarith
  let f := fun θ : ℝ => 1 / adlerRate Δ K θ
  have hneg (θ : ℝ) : adlerRate Δ K θ < 0 := by
    have hb : -K ≤ K * sin θ := by
      have := mul_le_mul_of_nonneg_left (neg_one_le_sin θ) hK
      linarith
    unfold adlerRate; linarith
  have hcont : Continuous f :=
    continuous_const.div (continuous_const.sub (continuous_const.mul continuous_sin))
      (fun θ => (hneg θ).ne)
  let G := fun ψ : ℝ => ∫ θ in φ t..ψ, f θ
  have hG_strict : StrictAnti G := by
    apply strictAnti_of_deriv_neg
    intro ψ
    have hprim := intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable (φ t) ψ)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
    rw [hprim.deriv]
    exact one_div_neg.mpr (hneg ψ)
  have hper : Function.Periodic f (2 * π) := fun θ => by
    simp only [f, adlerRate, sin_periodic θ]
  have hG_lhs : G (φ (t + slipPeriod Δ K)) = slipPeriod Δ K := by
    simpa only [G, f, add_sub_cancel_left] using flow_primitive_eq hK hweak hφ t (t + slipPeriod Δ K)
  have hG_rhs : G (φ t - 2 * π) = slipPeriod Δ K := by
    dsimp only [G]
    rw [intervalIntegral.integral_symm]
    have hshift :
        (∫ x in (φ t - 2 * π)..φ t, f x) =
          ∫ x in (φ t - 2 * π)..((φ t - 2 * π) + 2 * π), f x := by
      congr 1
      ring
    rw [hshift, hper.intervalIntegral_add_eq (φ t - 2 * π) 0, zero_add]
    rw [slip_integral_neg hK hΔ, neg_neg]
  exact hG_strict.injective (hG_lhs.trans hG_rhs.symm)

/-- For any supercritical detuning `|Δ| > K ≥ 0`, every global Adler trajectory is periodic
modulo `2π` with slip period `T = 2π / √(Δ² - K²)`. -/
theorem flow_periodic_mod_two_pi {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|)
    {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) :
    Function.Periodic (fun t => ((φ t : ℝ) : Phase)) (slipPeriod Δ K) := by
  intro t
  dsimp only
  rcases le_or_gt 0 Δ with hnn | hneg
  · have hΔ : K < Δ := by rwa [abs_of_nonneg hnn] at hweak
    rw [flow_advance_pos hK hΔ hφ t, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  · have hΔ : Δ < -K := by
      rw [abs_of_neg hneg] at hweak
      linarith
    rw [flow_advance_neg hK hΔ hφ t, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

/-- `slipPeriod Δ K` is the minimal positive period modulo `2π`: for `0 < τ < slipPeriod Δ K`,
the relative phase does not return to its value at `t` modulo `2π`. -/
theorem flow_minimal_period_mod_two_pi {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|)
    {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) (t τ : ℝ)
    (hτ0 : 0 < τ) (hτT : τ < slipPeriod Δ K) :
    ((φ (t + τ) : ℝ) : Phase) ≠ ((φ t : ℝ) : Phase) := by
  intro heq
  have hzero : ((φ (t + τ) - φ t : ℝ) : Phase) = 0 := by
    rw [AddCircle.coe_sub, heq, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨k, hk⟩ := hzero
  rw [zsmul_eq_mul] at hk
  have hpi : 0 < 2 * π := by positivity
  rcases le_or_gt 0 Δ with hnn | hneg
  · have hΔ : K < Δ := by rwa [abs_of_nonneg hnn] at hweak
    have hpos : ∀ s : ℝ, 0 < deriv φ s := fun s => by
      rw [(hφ s).deriv]
      have hb : K * sin (φ s) ≤ K := mul_le_of_le_one_right hK (sin_le_one (φ s))
      unfold adlerRate; linarith
    have hmono : StrictMono φ := strictMono_of_deriv_pos hpos
    have hgt : φ t < φ (t + τ) := hmono (by linarith)
    have hlt : φ (t + τ) < φ (t + slipPeriod Δ K) := hmono (by linarith)
    rw [flow_advance_pos hK hΔ hφ t] at hlt
    have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_pos
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  · have hΔ : Δ < -K := by
      rw [abs_of_neg hneg] at hweak
      linarith
    have hnegd : ∀ s : ℝ, deriv φ s < 0 := fun s => by
      rw [(hφ s).deriv]
      have hb : -K ≤ K * sin (φ s) := by
        have := mul_le_mul_of_nonneg_left (neg_one_le_sin (φ s)) hK
        linarith
      unfold adlerRate; linarith
    have hanti : StrictAnti φ := strictAnti_of_deriv_neg hnegd
    have hlt : φ (t + τ) < φ t := hanti (by linarith)
    have hgt : φ (t + slipPeriod Δ K) < φ (t + τ) := hanti (by linarith)
    rw [flow_advance_neg hK hΔ hφ t] at hgt
    have hk_neg : (k : ℝ) < 0 := by nlinarith
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk1 : k < (0 : ℤ) := by exact_mod_cast hk_neg
    have hk2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    omega

/-- Elapsed time for a single `+2π` slip along an Adler trajectory equals `slipPeriod Δ K`,
reusing `Unification.PhaseSlipPeriod.elapsed_eq_slip_period`. -/
theorem elapsed_time_one_slip {Δ K t₀ t₁ : ℝ} (hK : 0 ≤ K) (hΔ : K < Δ)
    {φ : ℝ → ℝ} (hφ : FollowsAdler Δ K φ) (hturn : φ t₁ = φ t₀ + 2 * π) :
    t₁ - t₀ = slipPeriod Δ K := by
  have h2K : 2 * (K / 2) = K := by ring
  have hAdler : PhaseSlipPeriod.FollowsAdler Δ (K / 2) φ t₀ t₁ := by
    intro t _
    simpa only [h2K] using hφ t
  have hel := PhaseSlipPeriod.elapsed_eq_slip_period (K := K / 2) (by linarith) (by linarith)
    hAdler hturn
  rw [PhaseSlipPeriod.slip_period (K := K / 2) (by linarith) (by linarith)] at hel
  simpa only [slipPeriod, show 4 * (K / 2) ^ 2 = K ^ 2 by ring] using hel

/-! ### Section 4: Prime detuning -/

/-- Natural detuning `Δ = log p - log q` between two prime-frequency oscillators. -/
noncomputable def primeDetuning (p q : Nat.Primes) : ℝ :=
  Real.log (p.val : ℝ) - Real.log (q.val : ℝ)

/-- Over `ℤ`, the logarithms of all primes are linearly independent (reusing
`Unification.PrimePhaseCycles.modeEnergy_linearIndependent`). -/
theorem prime_log_linearIndependent_int :
    LinearIndependent ℤ (fun p : Nat.Primes => Real.log (p.val : ℝ)) :=
  (LinearIndependent.iff_fractionRing ℤ ℚ).mpr PrimePhaseCycles.modeEnergy_linearIndependent

/-- For any finite set of distinct primes, no nonzero integer linear combination of their
logarithms vanishes. -/
theorem prime_log_no_int_relation (s : Finset Nat.Primes) (c : Nat.Primes → ℤ)
    (hsum : ∑ p ∈ s, (c p : ℝ) * Real.log (p.val : ℝ) = 0) :
    ∀ p ∈ s, c p = 0 := by
  have h := linearIndependent_iff'.mp prime_log_linearIndependent_int s c
  refine h ?_
  simpa only [zsmul_eq_mul] using hsum

/-- Distinct primes have nonzero detuning `log p - log q ≠ 0`. -/
theorem primeDetuning_ne_zero {p q : Nat.Primes} (hpq : p ≠ q) :
    primeDetuning p q ≠ 0 := by
  classical
  intro hzero
  let c : Nat.Primes → ℤ := fun r => if r = p then 1 else -1
  have hsum : ∑ r ∈ ({p, q} : Finset Nat.Primes), (c r : ℝ) * Real.log (r.val : ℝ) = 0 := by
    rw [Finset.sum_pair hpq]
    have hcp : c p = 1 := by simp [c]
    have hcq : c q = -1 := by simp [c, hpq.symm]
    rw [hcp, hcq]
    unfold primeDetuning at hzero
    push_cast
    linarith
  have hc := prime_log_no_int_relation {p, q} c hsum p (Finset.mem_insert_self p {q})
  simp [c] at hc

/-- Distinct prime numbers `p ≠ q` (in `ℕ`) have nonzero log-detuning `log p - log q ≠ 0`. -/
theorem prime_nat_detuning_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Real.log (p : ℝ) - Real.log (q : ℝ) ≠ 0 :=
  primeDetuning_ne_zero (p := ⟨p, hp⟩) (q := ⟨q, hq⟩) (fun h => hpq (congrArg Subtype.val h))

/-- Corollary: for distinct primes `p ≠ q` and coupling `0 ≤ K < |log p - log q|`, the pair
never locks and every Adler trajectory slips periodically modulo `2π` with exact period
`T = 2π / √((log p - log q)² - K²)`. -/
theorem prime_pair_no_lock_and_slips {p q : Nat.Primes} (hpq : p ≠ q)
    {K : ℝ} (hK : 0 ≤ K) (hweak : K < |primeDetuning p q|) :
    (¬ ∃ φ : ℝ, adlerRate (primeDetuning p q) K φ = 0) ∧
    (∫ φ in (0 : ℝ)..2 * π, 1 / |adlerRate (primeDetuning p q) K φ|) =
      slipPeriod (primeDetuning p q) K ∧
    0 < slipPeriod (primeDetuning p q) K ∧
    (∀ φ : ℝ → ℝ, FollowsAdler (primeDetuning p q) K φ →
      Function.Periodic (fun t => ((φ t : ℝ) : Phase)) (slipPeriod (primeDetuning p q) K)) := by
  have _ : primeDetuning p q ≠ 0 := primeDetuning_ne_zero hpq
  refine ⟨?_, slip_integral_abs hK hweak, slipPeriod_pos hK hweak,
    fun φ hφ => flow_periodic_mod_two_pi hK hweak hφ⟩
  rw [fixed_point_iff hK]
  exact not_le_of_gt hweak

/-! ### Section 5: Thermodynamic registration cost and per-time heat bound -/

/-- Minimum heat per unit time `(k_B T_bath ln 2) / T` required to register every phase slip
of period `T = slipPeriod Δ K` in a finite steady-cycle memory. -/
noncomputable def slipHeatRateFloor (bath : Landauer.ThermalBath) (Δ K : ℝ) : ℝ :=
  (bath.kT * Real.log 2) / slipPeriod Δ K

/-- Explicit formula for the per-time heat floor in terms of detuning `Δ` and coupling `K`:
`(k_B T_bath ln 2) / T = k_B T_bath ln 2 * √(Δ² - K²) / (2π)`. -/
theorem slipHeatRateFloor_eq (bath : Landauer.ThermalBath) {Δ K : ℝ}
    (hK : 0 ≤ K) (hweak : K < |Δ|) :
    slipHeatRateFloor bath Δ K =
      bath.kT * Real.log 2 * √(Δ ^ 2 - K ^ 2) / (2 * π) := by
  have hsq : 0 < Δ ^ 2 - K ^ 2 := by
    have : K ^ 2 < Δ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hK])
    linarith
  have hrt : √(Δ ^ 2 - K ^ 2) ≠ 0 := (sqrt_pos.mpr hsq).ne'
  unfold slipHeatRateFloor slipPeriod
  field_simp [hrt, pi_ne_zero]

/-- For `|Δ| > K ≥ 0`, the per-time slip registration heat floor is strictly positive. -/
theorem slipHeatRateFloor_pos (bath : Landauer.ThermalBath) {Δ K : ℝ}
    (hK : 0 ≤ K) (hweak : K < |Δ|) :
    0 < slipHeatRateFloor bath Δ K :=
  div_pos (mul_pos bath.kT_pos (Real.log_pos one_lt_two)) (slipPeriod_pos hK hweak)

/-- Each phase slip registered as a `RecordPrice.PhysicalRecord` in a finite steady-cycle
memory dissipates at least `k_B T_bath ln 2` of heat (wired to
`Unification.RecordPrice.PhysicalRecord.heat_ge_landauer`). -/
theorem slip_registration_heat_ge {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} (rec : RecordPrice.PhysicalRecord Mem bath)
    (hUniform : rec.run.UniformCellReset) :
    bath.kT * Real.log 2 ≤ rec.run.totalHeat :=
  rec.heat_ge_landauer hUniform

/-- Each phase slip registered through a one-bit write-and-reset cycle dissipates at least
`k_B T_bath ln 2` of heat (wired to `Unification.Landauer.BitRegistrationCycle.totalHeat_ge_landauer`). -/
theorem slip_bitCycle_heat_ge {bath : Landauer.ThermalBath}
    (cycle : Landauer.BitRegistrationCycle bath) :
    bath.kT * Real.log 2 ≤ cycle.totalHeat :=
  cycle.totalHeat_ge_landauer

/-- Per-period heat bound: dividing the single-slip Landauer floor by the slip period
`T = slipPeriod Δ K` bounds the per-time heat dissipation from below by `(k_B T_bath ln 2) / T`. -/
theorem slip_registration_heat_per_period {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|)
    (rec : RecordPrice.PhysicalRecord Mem bath) (hUniform : rec.run.UniformCellReset) :
    slipHeatRateFloor bath Δ K ≤ rec.run.totalHeat / slipPeriod Δ K :=
  div_le_div_of_nonneg_right (slip_registration_heat_ge rec hUniform)
    (slipPeriod_pos hK hweak).le

/-- Long-run per-time heat bound for a phase-slip clock: recording slips at the slip rate
`r = 1 / T` on a fixed finite memory of capacity `C` under the Second Law and
`UniformCellReset` (wired to `Unification.RecordPrice.record_rate_heat`) forces:
1. finite-window bound `(t / T - C) (k_B T_bath ln 2) / t ≤ totalHeat / t` for all `t > 0`,
2. convergence of that floor to `(k_B T_bath ln 2) / T` as `t → +∞`, and
3. eventual per-time dissipation exceeding `(k_B T_bath ln 2) / T - ε` for every `ε > 0`. -/
theorem slip_clock_heat_rate {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} {C : ℕ} (hC : Fintype.card Cell = C)
    {Δ K : ℝ} (hK : 0 ≤ K) (hweak : K < |Δ|)
    (runs : ℝ → RecordPrice.FiniteRegistrarRun Cell bath)
    (hRate : ∀ t : ℝ, 0 < t → (1 / slipPeriod Δ K) * t ≤ (SteadyRegistrar.writes (runs t).ops : ℝ))
    (hUniform : ∀ t : ℝ, 0 < t → (runs t).UniformCellReset) :
    0 < slipHeatRateFloor bath Δ K ∧
    (∀ t : ℝ, 0 < t →
      (t / slipPeriod Δ K - (C : ℝ)) * (bath.kT * Real.log 2) / t ≤ (runs t).totalHeat / t) ∧
    Tendsto (fun t : ℝ => (t / slipPeriod Δ K - (C : ℝ)) * (bath.kT * Real.log 2) / t)
      atTop (𝓝 (slipHeatRateFloor bath Δ K)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      slipHeatRateFloor bath Δ K - ε < (runs t).totalHeat / t) := by
  have hrr := RecordPrice.record_rate_heat hC (1 / slipPeriod Δ K) runs hRate hUniform
  have hmul_eq : (1 / slipPeriod Δ K) * (bath.kT * Real.log 2) = slipHeatRateFloor bath Δ K := by
    unfold slipHeatRateFloor
    ring
  have ht_eq : ∀ t : ℝ, (1 / slipPeriod Δ K) * t = t / slipPeriod Δ K := fun t => by ring
  refine ⟨slipHeatRateFloor_pos bath hK hweak, fun t ht => ?_, ?_, ?_⟩
  · simpa only [ht_eq t] using (hrr.1 t ht).2
  · have hlim := hrr.2.1
    rw [hmul_eq] at hlim
    simpa only [ht_eq] using hlim
  · intro ε hε
    simpa only [hmul_eq] using hrr.2.2 ε hε

/-- Prime phase-slip clock heat bound: for distinct primes `p ≠ q` and `0 ≤ K < |log p - log q|`,
registering the pair's slips on a fixed finite memory of capacity `C` forces a strictly
positive asymptotic per-time heat floor
`(k_B T_bath ln 2) * √((log p - log q)² - K²) / (2π)`. -/
theorem prime_slip_clock_heat_rate {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} {C : ℕ} (hC : Fintype.card Cell = C)
    {p q : Nat.Primes} (hpq : p ≠ q)
    {K : ℝ} (hK : 0 ≤ K) (hweak : K < |primeDetuning p q|)
    (runs : ℝ → RecordPrice.FiniteRegistrarRun Cell bath)
    (hRate : ∀ t : ℝ, 0 < t →
      (1 / slipPeriod (primeDetuning p q) K) * t ≤ (SteadyRegistrar.writes (runs t).ops : ℝ))
    (hUniform : ∀ t : ℝ, 0 < t → (runs t).UniformCellReset) :
    0 < slipHeatRateFloor bath (primeDetuning p q) K ∧
    slipHeatRateFloor bath (primeDetuning p q) K =
      bath.kT * Real.log 2 * √((primeDetuning p q) ^ 2 - K ^ 2) / (2 * π) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      slipHeatRateFloor bath (primeDetuning p q) K - ε < (runs t).totalHeat / t) := by
  have _ := primeDetuning_ne_zero hpq
  exact ⟨slipHeatRateFloor_pos bath hK hweak,
    slipHeatRateFloor_eq bath hK hweak,
    (slip_clock_heat_rate hC hK hweak runs hRate hUniform).2.2.2⟩

/-- Reversible baseline: copying a bit into a prepared blank cell without finite-memory
reset achieves `heat = 0` under the Second Law (wired to
`Unification.RecordPrice.reversible_copy_free`), showing that the heat floor above is
driven by finite-memory registration rather than by the slip dynamics alone. -/
theorem reversible_copy_zero_heat (bath : Landauer.ThermalBath) :
    ∃ proc : Landauer.ThermodynamicProcess (Ω := Bool × Bool) bath,
      proc.initial = Landauer.ProbDist.uniformBit.prod (Landauer.ProbDist.pointMass false) ∧
      proc.final = Landauer.ProbDist.copyDist Landauer.ProbDist.uniformBit ∧
      proc.heat = 0 :=
  (RecordPrice.reversible_copy_free bath).1

end Unification.PhaseSlipClock

#print axioms Unification.PhaseSlipClock.adlerRate_periodic
#print axioms Unification.PhaseSlipClock.adlerRatePhase_coe
#print axioms Unification.PhaseSlipClock.hasDerivAt_adlerRate
#print axioms Unification.PhaseSlipClock.adler_time_reversal
#print axioms Unification.PhaseSlipClock.slip_cycle_net_divergence_zero
#print axioms Unification.PhaseSlipClock.fixed_point_iff
#print axioms Unification.PhaseSlipClock.fixed_point_phase_iff
#print axioms Unification.PhaseSlipClock.stablePhase_mem_Ioo
#print axioms Unification.PhaseSlipClock.stablePhase_spec
#print axioms Unification.PhaseSlipClock.unstablePhase_spec
#print axioms Unification.PhaseSlipClock.stable_ne_unstable_phase
#print axioms Unification.PhaseSlipClock.fixed_points_mod_two_pi
#print axioms Unification.PhaseSlipClock.two_fixed_points_on_circle
#print axioms Unification.PhaseSlipClock.adlerRate_pos_on_left_basin
#print axioms Unification.PhaseSlipClock.adlerRate_neg_on_right_basin
#print axioms Unification.PhaseSlipClock.hasDerivAt_adlerPotential
#print axioms Unification.PhaseSlipClock.adlerRate_eq_neg_deriv_potential
#print axioms Unification.PhaseSlipClock.potential_lyapunov_deriv
#print axioms Unification.PhaseSlipClock.potential_antitone_along_flow
#print axioms Unification.PhaseSlipClock.potential_strictAnti_left_basin
#print axioms Unification.PhaseSlipClock.potential_strictMono_right_basin
#print axioms Unification.PhaseSlipClock.stablePhase_strict_basin_min
#print axioms Unification.PhaseSlipClock.stablePhase_isLocalMin
#print axioms Unification.PhaseSlipClock.unstablePhase_isLocalMax
#print axioms Unification.PhaseSlipClock.rightBarrier_eq
#print axioms Unification.PhaseSlipClock.leftBarrier_eq
#print axioms Unification.PhaseSlipClock.escapeBarrier_eq
#print axioms Unification.PhaseSlipClock.escapeBarrier_pos
#print axioms Unification.PhaseSlipClock.escapeBarrier_zero_detuning
#print axioms Unification.PhaseSlipClock.escapeBarrier_threshold
#print axioms Unification.PhaseSlipClock.slipPeriod_pos
#print axioms Unification.PhaseSlipClock.slip_integral_pos
#print axioms Unification.PhaseSlipClock.slip_integral_neg
#print axioms Unification.PhaseSlipClock.slip_integral_abs
#print axioms Unification.PhaseSlipClock.flow_advance_pos
#print axioms Unification.PhaseSlipClock.flow_advance_neg
#print axioms Unification.PhaseSlipClock.flow_periodic_mod_two_pi
#print axioms Unification.PhaseSlipClock.flow_minimal_period_mod_two_pi
#print axioms Unification.PhaseSlipClock.elapsed_time_one_slip
#print axioms Unification.PhaseSlipClock.prime_log_linearIndependent_int
#print axioms Unification.PhaseSlipClock.prime_log_no_int_relation
#print axioms Unification.PhaseSlipClock.primeDetuning_ne_zero
#print axioms Unification.PhaseSlipClock.prime_nat_detuning_ne_zero
#print axioms Unification.PhaseSlipClock.prime_pair_no_lock_and_slips
#print axioms Unification.PhaseSlipClock.slipHeatRateFloor_eq
#print axioms Unification.PhaseSlipClock.slipHeatRateFloor_pos
#print axioms Unification.PhaseSlipClock.slip_registration_heat_ge
#print axioms Unification.PhaseSlipClock.slip_bitCycle_heat_ge
#print axioms Unification.PhaseSlipClock.slip_registration_heat_per_period
#print axioms Unification.PhaseSlipClock.slip_clock_heat_rate
#print axioms Unification.PhaseSlipClock.prime_slip_clock_heat_rate
#print axioms Unification.PhaseSlipClock.reversible_copy_zero_heat
