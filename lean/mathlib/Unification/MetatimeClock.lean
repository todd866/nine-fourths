import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.OrderClosed
import Unification.Jacobson
import Unification.Metatime

/-!
an infinite dimensional system doesn't blow up, it just stops registering measurable change in its 3d shadow.

# Blow-up is absorbed by metatime


The shadow half proved here is that a finite-rate record never reaches the singular time `T★`.
The whole half — no blow-up in the whole — is the programme's starting assumption, not a theorem
of this file.

A clock change `τ(t) = ∫₀ᵗ g` with `g > 0` reparametrises an ODE `u' = F(u)` to
`dv/dτ = F(v) / g(τ⁻¹)`. The registered clock is that change with rate
`(registration demand) / r_max`. `Metatime.RegisteredClock.count` stays within one write of
`r_max · τ` when writes run at full rate, so the continuum clock is the counting clock read
finely, not a second object.

One integral decides the clock. For demand rate proportional to `(T★ − t)^{-α}`:

* `α > 1` sends `τ → ∞` like `(T★ − t)^{1−α}`;
* `α = 1` is `τ = −log(T★ − t)`, the Giga–Kohn clock;
* `α < 1` leaves `τ` bounded.

Three instances of that theorem:

* Giga–Kohn self-similar time `−log(T★ − t)` (`α = 1`). The change of time is standard
  (Giga–Kohn 1985, Comm. Pure Appl. Math. 38:297). What is new is that it is this clock.
* Schwarzschild radial infall from rest at infinity. The exact geodesic formulas
  `dr/dτ = −√(2M/r)` and `dt/dτ = 1/(1 − 2M/r)` (Misner–Thorne–Wheeler, *Gravitation*, §25.5;
  Carroll, *Spacetime and Geometry*, §5.4; `G = c = 1`) give external time
  `t = −(1/(2κ)) log(T★ − τ_proper) + O(1)`, where `κ = 1/(4M)` is the surface gravity.
  The same `κ` is the Unruh/Jacobson temperature `T = ħ κ / 2π`. Proper distance to the
  horizon, `ρ = 2 √(2M(r − 2M))`, carries the factor `1/κ` instead: `t = −(1/κ) log ρ + O(1)`.
  The frozen star is standard. What is new is that it is the `α = 1` clock.
* Three-dimensional blow-up demand (`α = 3/2`). The mode count that produces the exponent
  is in `Unification.MetatimeBlowup`. This file proves the integral diverges.

The claim that this registered clock is the physical one is not proved here.
-/

namespace Unification.MetatimeClock

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cumulative clock `τ(t) = ∫₀ᵗ g`. -/
def clockIntegral (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g s

/-- A positive continuous rate on the half-open interval before `T★`. -/
structure PositiveRate (g : ℝ → ℝ) (T : ℝ) : Prop where
  T_pos : 0 < T
  cont : ContinuousOn g (Ico 0 T)
  pos : ∀ t ∈ Ico 0 T, 0 < g t

theorem clockIntegral_zero (g : ℝ → ℝ) : clockIntegral g 0 = 0 := by
  simp [clockIntegral]

theorem clockIntegral_hasDerivAt {g : ℝ → ℝ} {T t : ℝ} (hg : PositiveRate g T)
    (ht : t ∈ Ioo 0 T) : HasDerivAt (clockIntegral g) (g t) t := by
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.cont.mono hsub).intervalIntegrable_of_Icc ht.1.le
  have hopen : ContinuousOn g (Ioo 0 T) := hg.cont.mono Ioo_subset_Ico_self
  exact integral_hasDerivAt_right hint
    (hopen.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg.cont.continuousAt (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Ico_self))

theorem clockIntegral_strictMonoOn {g : ℝ → ℝ} {T : ℝ} (hg : PositiveRate g T) :
    StrictMonoOn (clockIntegral g) (Ico 0 T) := by
  intro x hx y hy hxy
  have hsubx : Icc 0 x ⊆ Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hx.2⟩
  have hsuby : Icc x y ⊆ Ico 0 T := fun s hs => ⟨hx.1.trans hs.1, lt_of_le_of_lt hs.2 hy.2⟩
  have hxint : IntervalIntegrable g volume 0 x :=
    (hg.cont.mono hsubx).intervalIntegrable_of_Icc hx.1
  have hyint : IntervalIntegrable g volume x y :=
    (hg.cont.mono hsuby).intervalIntegrable_of_Icc hxy.le
  have hsplit : clockIntegral g x + ∫ s in x..y, g s = clockIntegral g y := by
    simpa [clockIntegral] using integral_add_adjacent_intervals hxint hyint
  have hpos : 0 < ∫ s in x..y, g s :=
    intervalIntegral_pos_of_pos_on hyint
      (fun s hs => hg.pos s ⟨hx.1.trans (le_of_lt hs.1), hs.2.trans hy.2⟩) hxy
  linarith

theorem clockIntegral_monotoneOn {g : ℝ → ℝ} {T : ℝ} (hg : PositiveRate g T) :
    MonotoneOn (clockIntegral g) (Ico 0 T) :=
  (clockIntegral_strictMonoOn hg).monotoneOn

/-- A monotone real function on `[0, T★)` tends to `+∞` at the right endpoint if and only if
its image is unbounded. Oscillation could be unbounded without a limit; monotonicity rules
that out, so divergence of the improper integral is exactly `τ(t) → ∞`. -/
theorem tendsto_atTop_iff_not_bddAbove_of_monotoneOn {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hmono : MonotoneOn f (Ico 0 T)) :
    Tendsto f (𝓝[<] T) atTop ↔ ¬ BddAbove (f '' Ico 0 T) := by
  constructor
  · intro h hb
    obtain ⟨M, hM⟩ := hb
    have hev : ∀ᶠ t in 𝓝[<] T, M < f t ∧ 0 ≤ t ∧ t < T := by
      filter_upwards [h.eventually (eventually_gt_atTop M), Ioo_mem_nhdsLT hT] with t ht hI
      exact ⟨ht, hI.1.le, hI.2⟩
    obtain ⟨t, htM, ht0, htT⟩ := hev.exists
    exact (lt_irrefl M) <| htM.trans_le (hM ⟨t, ⟨ht0, htT⟩, rfl⟩)
  · intro hnb
    rw [tendsto_atTop]
    intro M
    have hunb : ∃ t ∈ Ico 0 T, M < f t := by
      by_contra h
      push Not at h
      exact hnb ⟨M, fun y hy => by
        obtain ⟨t, ht, rfl⟩ := hy
        exact h t ht⟩
    obtain ⟨t, ht, htM⟩ := hunb
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    have hsI : s ∈ Ico 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
    exact le_of_lt (htM.trans_le (hmono ht hsI hs.1.le))

/-- `τ(t) → ∞` as `t → T★⁻` if and only if `∫ g` diverges. -/
theorem clockIntegral_tendsto_atTop_iff {g : ℝ → ℝ} {T : ℝ} (hg : PositiveRate g T) :
    Tendsto (clockIntegral g) (𝓝[<] T) atTop ↔
      ¬ BddAbove (clockIntegral g '' Ico 0 T) :=
  tendsto_atTop_iff_not_bddAbove_of_monotoneOn hg.T_pos (clockIntegral_monotoneOn hg)

/-- Inverse of the clock integral on its range. -/
def clockInverse (g : ℝ → ℝ) (T σ : ℝ) : ℝ :=
  Classical.epsilon fun t => t ∈ Ico 0 T ∧ clockIntegral g t = σ

theorem clockInverse_spec {g : ℝ → ℝ} {T t : ℝ} (hg : PositiveRate g T) (ht : t ∈ Ico 0 T) :
    clockInverse g T (clockIntegral g t) = t := by
  have h := Classical.epsilon_spec (p := fun s => s ∈ Ico 0 T ∧ clockIntegral g s = clockIntegral g t)
    ⟨t, ht, rfl⟩
  exact (clockIntegral_strictMonoOn hg).injOn h.1 ht h.2

theorem clockInverse_apply {g : ℝ → ℝ} {T σ : ℝ} (hg : PositiveRate g T)
    (hσ : ∃ t ∈ Ico 0 T, clockIntegral g t = σ) :
    clockIntegral g (clockInverse g T σ) = σ ∧ clockInverse g T σ ∈ Ico 0 T := by
  have h := Classical.epsilon_spec (p := fun t => t ∈ Ico 0 T ∧ clockIntegral g t = σ) hσ
  exact ⟨h.2, h.1⟩

theorem clockInverse_continuousAt {g : ℝ → ℝ} {T t : ℝ} (hg : PositiveRate g T)
    (ht : t ∈ Ioo 0 T) : ContinuousAt (clockInverse g T) (clockIntegral g t) := by
  set σ := clockIntegral g t
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  have hroom : 0 < min (ε / 2) (min (t / 2) ((T - t) / 2)) := by
    have h1 : 0 < t / 2 := by linarith [ht.1]
    have h2 : 0 < (T - t) / 2 := by linarith [ht.2]
    have h3 : 0 < ε / 2 := by linarith
    exact lt_min h3 (lt_min h1 h2)
  set ε' : ℝ := min (ε / 2) (min (t / 2) ((T - t) / 2))
  have hε' : 0 < ε' := hroom
  have hleft : 0 < t - ε' := by
    have : ε' ≤ t / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht.1]
  have hright : t + ε' < T := by
    have : ε' ≤ (T - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [ht.2]
  have hεle : ε' ≤ ε := by
    have : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  have hIcc : Icc (t - ε') (t + ε') ⊆ Ico 0 T := by
    intro s hs
    exact ⟨by linarith [hs.1, hleft], by linarith [hs.2, hright]⟩
  have hcont : ContinuousOn (clockIntegral g) (Icc (t - ε') (t + ε')) := by
    apply continuousOn_of_forall_continuousAt
    intro s hs
    exact (clockIntegral_hasDerivAt hg ⟨by linarith [hs.1, hleft], by linarith [hs.2, hright]⟩).continuousAt
  have hmono : StrictMonoOn (clockIntegral g) (Icc (t - ε') (t + ε')) :=
    (clockIntegral_strictMonoOn hg).mono hIcc
  have himage := hcont.image_Ioo_of_strictMonoOn (by linarith) hmono
  set σL := clockIntegral g (t - ε')
  set σR := clockIntegral g (t + ε')
  have hσL : σL < σ := (clockIntegral_strictMonoOn hg)
      ⟨by linarith, by linarith⟩ ⟨ht.1.le, ht.2⟩ (by linarith)
  have hσR : σ < σR := (clockIntegral_strictMonoOn hg)
      ⟨ht.1.le, ht.2⟩ ⟨by linarith, by linarith⟩ (by linarith)
  refine ⟨min (σ - σL) (σR - σ), by positivity, ?_⟩
  intro y hy
  have hyI : y ∈ Ioo σL σR := by
    rw [Real.dist_eq, abs_lt] at hy
    constructor <;> linarith [min_le_left (σ - σL) (σR - σ), min_le_right (σ - σL) (σR - σ)]
  have hyimg : y ∈ clockIntegral g '' Ioo (t - ε') (t + ε') := by
    rw [himage]; exact hyI
  obtain ⟨s, hs, hsy⟩ := hyimg
  have hsI : s ∈ Ico 0 T := hIcc ⟨hs.1.le, hs.2.le⟩
  have hinv : clockInverse g T y = s := by
    have h := Classical.epsilon_spec (p := fun u => u ∈ Ico 0 T ∧ clockIntegral g u = y)
      ⟨s, hsI, hsy⟩
    exact (clockIntegral_strictMonoOn hg).injOn h.1 hsI (h.2.trans hsy.symm)
  have hspec : clockInverse g T σ = t := clockInverse_spec hg ⟨ht.1.le, ht.2⟩
  rw [Real.dist_eq, hinv, hspec, abs_lt]
  constructor
  · linarith [hs.1, hεle]
  · linarith [hs.2, hεle]

theorem clockInverse_hasDerivAt {g : ℝ → ℝ} {T t : ℝ} (hg : PositiveRate g T)
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (clockInverse g T) (g t)⁻¹ (clockIntegral g t) := by
  set σ := clockIntegral g t
  set ε : ℝ := min (t / 2) ((T - t) / 2)
  have hε : 0 < ε := by
    have h1 : 0 < t / 2 := by linarith [ht.1]
    have h2 : 0 < (T - t) / 2 := by linarith [ht.2]
    exact lt_min h1 h2
  have hleft : 0 < t - ε := by
    have : ε ≤ t / 2 := min_le_left _ _
    linarith [ht.1]
  have hright : t + ε < T := by
    have : ε ≤ (T - t) / 2 := min_le_right _ _
    linarith [ht.2]
  have hIcc : Icc (t - ε) (t + ε) ⊆ Ico 0 T := fun s hs =>
    ⟨by linarith [hs.1, hleft], by linarith [hs.2, hright]⟩
  have hcont : ContinuousOn (clockIntegral g) (Icc (t - ε) (t + ε)) := by
    apply continuousOn_of_forall_continuousAt
    intro s hs
    exact (clockIntegral_hasDerivAt hg
      ⟨by linarith [hs.1, hleft], by linarith [hs.2, hright]⟩).continuousAt
  have hmono : StrictMonoOn (clockIntegral g) (Icc (t - ε) (t + ε)) :=
    (clockIntegral_strictMonoOn hg).mono hIcc
  have himage := hcont.image_Ioo_of_strictMonoOn (by linarith [hleft, hright]) hmono
  have hσL : clockIntegral g (t - ε) < σ :=
    (clockIntegral_strictMonoOn hg) ⟨by linarith [hleft], by linarith [hright]⟩ ⟨ht.1.le, ht.2⟩
      (by linarith [hleft])
  have hσR : σ < clockIntegral g (t + ε) :=
    (clockIntegral_strictMonoOn hg) ⟨ht.1.le, ht.2⟩ ⟨by linarith [hleft], by linarith [hright]⟩
      (by linarith [hright])
  have hevent : ∀ᶠ y in 𝓝 σ, clockIntegral g (clockInverse g T y) = y := by
    filter_upwards [Ioo_mem_nhds hσL hσR] with y hy
    have hyimg : y ∈ clockIntegral g '' Ioo (t - ε) (t + ε) := by rwa [himage]
    obtain ⟨s, hs, hsy⟩ := hyimg
    have hsI : s ∈ Ico 0 T := hIcc ⟨hs.1.le, hs.2.le⟩
    have h := Classical.epsilon_spec (p := fun u => u ∈ Ico 0 T ∧ clockIntegral g u = y)
      ⟨s, hsI, hsy⟩
    have hinv : clockInverse g T y = s :=
      (clockIntegral_strictMonoOn hg).injOn h.1 hsI (h.2.trans hsy.symm)
    rw [hinv]
    exact hsy
  have hspec : clockInverse g T σ = t := clockInverse_spec hg ⟨ht.1.le, ht.2⟩
  have hf : HasDerivAt (clockIntegral g) (g t) (clockInverse g T σ) := by
    simpa [hspec] using clockIntegral_hasDerivAt hg ht
  have hne : g t ≠ 0 := (hg.pos t ⟨ht.1.le, ht.2⟩).ne'
  exact hf.of_local_left_inverse (clockInverse_continuousAt hg ht) hne hevent

/-- Clock change. If `u' = F(u)` and `τ' = g > 0`, then `v = u ∘ τ⁻¹` satisfies
`dv/dτ = F(v) / g(τ⁻¹)`. -/
theorem clockChange_hasDerivAt {u : ℝ → E} {F : E → E} {g : ℝ → ℝ} {T t : ℝ}
    (hg : PositiveRate g T) (ht : t ∈ Ioo 0 T) (hu : HasDerivAt u (F (u t)) t) :
    HasDerivAt (u ∘ clockInverse g T)
      ((g t)⁻¹ • F (u t)) (clockIntegral g t) := by
  have hψ := clockInverse_hasDerivAt hg ht
  have hspec := clockInverse_spec hg ⟨ht.1.le, ht.2⟩
  exact HasDerivAt.scomp_of_eq (hg := hu) (hh := hψ) (hy := hspec.symm)

/-! ## 0b. The registered clock is this change of clock -/

/-- Writes run at the channel's maximum rate from a reset at time 0. -/
def RunsAtFullRate (C : Metatime.RegisteredClock) : Prop :=
  C.work 0 = 0 ∧ C.ownTime 0 = 0 ∧
    ∀ t, 0 ≤ t → C.work t = C.channel.rate * C.ownTime t

/-- A registrar that writes at constant rate `r`, with parameter equal to its own time. -/
def constantRateClock (r : ℝ) (hr : 0 < r) : Metatime.RegisteredClock where
  work := fun t => r * max t 0
  work_nonneg := fun t => mul_nonneg hr.le (le_max_right t 0)
  work_mono := fun s t hst => mul_le_mul_of_nonneg_left (max_le_max hst le_rfl) hr.le
  ownTime := fun t => max t 0
  time_mono := fun s t hst => max_le_max hst le_rfl
  channel := ⟨r, hr⟩
  rate_bound := by
    intro s t _
    exact le_of_eq (mul_sub r (max t 0) (max s 0)).symm

theorem constantRateClock_fullRate (r : ℝ) (hr : 0 < r) :
    RunsAtFullRate (constantRateClock r hr) := by
  refine ⟨by simp [constantRateClock], by simp [constantRateClock], ?_⟩
  intro t ht
  simp [constantRateClock, max_eq_left ht]

/-- At full rate the completed-write count stays within one write of `r_max · τ`. -/
theorem count_within_one_of_fullRate (C : Metatime.RegisteredClock) (h : RunsAtFullRate C)
    {t : ℝ} (ht : 0 ≤ t) :
    |(C.count t : ℝ) - C.channel.rate * C.ownTime t| < 1 := by
  have hwork : C.work t = C.channel.rate * C.ownTime t := h.2.2 t ht
  have hle : (⌊C.work t⌋₊ : ℝ) ≤ C.work t := Nat.floor_le (C.work_nonneg t)
  have hlt : C.work t < (⌊C.work t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (C.work t)
  have hdiff_nonneg : 0 ≤ C.work t - (C.count t : ℝ) := by
    simpa [Metatime.RegisteredClock.count, hwork] using sub_nonneg.mpr hle
  have hdiff_lt : C.work t - (C.count t : ℝ) < 1 := by
    simpa [Metatime.RegisteredClock.count] using sub_lt_iff_lt_add'.mpr hlt
  calc |(C.count t : ℝ) - C.channel.rate * C.ownTime t|
      = |(C.count t : ℝ) - C.work t| := by rw [hwork]
    _ = |C.work t - (C.count t : ℝ)| := abs_sub_comm _ _
    _ = C.work t - (C.count t : ℝ) := abs_of_nonneg hdiff_nonneg
    _ < 1 := hdiff_lt

/-- Dividing by the rate, the continuum clock and `count / r_max` differ by less than one
write-duration. The continuum clock is the counting clock, not a new object. -/
theorem continuum_within_one_write (C : Metatime.RegisteredClock) (h : RunsAtFullRate C)
    {t : ℝ} (ht : 0 ≤ t) :
    |(C.count t : ℝ) / C.channel.rate - C.ownTime t| < 1 / C.channel.rate := by
  have hr : 0 < C.channel.rate := C.channel.rate_pos
  have hdiff := count_within_one_of_fullRate C h ht
  have hrewrite :
      |(C.count t : ℝ) / C.channel.rate - C.ownTime t| =
        |(C.count t : ℝ) - C.channel.rate * C.ownTime t| / C.channel.rate := by
    rw [show (C.count t : ℝ) / C.channel.rate - C.ownTime t =
        ((C.count t : ℝ) - C.channel.rate * C.ownTime t) / C.channel.rate by
      field_simp]
    rw [abs_div, abs_of_pos hr]
  rw [hrewrite]
  exact div_lt_div_of_pos_right hdiff hr

/-- Full-rate registered time is the clock change whose rate is demand over `r_max`,
and the write count stays within one of the cumulative demand. -/
theorem counting_tracks_demand (C : Metatime.RegisteredClock) (demand : ℝ → ℝ) {T t : ℝ}
    (hfull : RunsAtFullRate C) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hcont : ContinuousOn demand (Icc 0 t))
    (hderiv : ∀ s ∈ Icc 0 t, HasDerivAt C.ownTime (demand s / C.channel.rate) s) :
    C.ownTime t = ∫ s in (0 : ℝ)..t, demand s / C.channel.rate ∧
      |(C.count t : ℝ) - ∫ s in (0 : ℝ)..t, demand s| < 1 := by
  have hr : C.channel.rate ≠ 0 := C.channel.rate_pos.ne'
  have hint : IntervalIntegrable (fun s => demand s / C.channel.rate) volume 0 t :=
    (hcont.div_const C.channel.rate).intervalIntegrable_of_Icc ht0
  have heq : ∫ s in (0 : ℝ)..t, demand s / C.channel.rate = C.ownTime t - C.ownTime 0 :=
    integral_eq_sub_of_hasDerivAt (fun s hs => hderiv s (by simpa [uIcc_of_le ht0] using hs)) hint
  have hown : C.ownTime t = ∫ s in (0 : ℝ)..t, demand s / C.channel.rate := by
    rw [heq, hfull.2.1, sub_zero]
  have hdem : ∫ s in (0 : ℝ)..t, demand s =
      C.channel.rate * ∫ s in (0 : ℝ)..t, demand s / C.channel.rate := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr (fun s _ => ?_)
    field_simp
  refine ⟨hown, ?_⟩
  have hcount := count_within_one_of_fullRate C hfull ht0
  have hscale : C.channel.rate * C.ownTime t = ∫ s in (0 : ℝ)..t, demand s := by
    rw [hown]
    exact hdem.symm
  rwa [hscale] at hcount

/-! ## One clock theorem: demand rate `(T★ − t)^{-α}` -/

lemma tendsto_remaining_nhdsLT {T : ℝ} :
    Tendsto (fun t => T - t) (𝓝[<] T) (𝓝[>] 0) := by
  have hcont : Continuous (fun t : ℝ => T - t) := continuous_const.sub continuous_id
  have hnhds : Tendsto (fun t => T - t) (𝓝 T) (𝓝 0) := by
    simpa using hcont.tendsto T
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (hnhds.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact sub_pos.mpr (mem_Iio.mp ht)

theorem sub_rpow_hasDerivAt {T β s : ℝ} (hs : s < T) (hβ : β + 1 ≠ 0) :
    HasDerivAt (-fun u => (T - u) ^ (β + 1) / (β + 1)) ((T - s) ^ β) s := by
  have hsub : HasDerivAt (fun u => T - u) (-1) s := by
    convert (hasDerivAt_const s T).sub (hasDerivAt_id s) using 1
    · ext u; rfl
    · ring
  have hrpow := hsub.rpow_const (p := β + 1) (Or.inl (sub_pos.mpr hs).ne')
  have hdiv := hrpow.div_const (β + 1)
  have hcoeff :
      (-1) * (β + 1) * (T - s) ^ ((β + 1) - 1) / (β + 1) = -((T - s) ^ β) := by
    have hexp : (β + 1) - 1 = β := by ring
    rw [hexp]
    field_simp [hβ]
  have hneg := (hdiv.congr_deriv hcoeff).neg
  exact hneg.congr_deriv (neg_neg _)

theorem powerClock_integral {α T t : ℝ} (hα : α ≠ 1) (hT : 0 < T) (ht0 : 0 ≤ t) (ht : t < T) :
    ∫ s in (0 : ℝ)..t, (T - s) ^ (-α) =
      (T ^ (1 - α) - (T - t) ^ (1 - α)) / (1 - α) := by
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt
      (-fun u => (T - u) ^ (1 - α) / (1 - α)) ((T - s) ^ (-α)) s := by
    intro s hs
    have hsT : s < T := by
      rw [uIcc_of_le ht0] at hs
      exact lt_of_le_of_lt hs.2 ht
    have hβ : -α + 1 ≠ 0 := by
      intro h
      apply hα
      linarith
    have h := sub_rpow_hasDerivAt (T := T) (β := -α) hsT hβ
    have hden : -α + 1 = 1 - α := by ring
    simpa [hden] using h
  have hint : IntervalIntegrable (fun s => (T - s) ^ (-α)) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply ContinuousOn.rpow_const
    · exact (continuous_const.sub continuous_id).continuousOn
    · intro s hs
      exact Or.inl (by linarith [hs.2, ht])
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc]
  simp only [Pi.neg_apply]
  rw [show (T - (0 : ℝ)) = T by ring]
  field_simp [sub_ne_zero.mpr hα.symm]
  ring

theorem logClock_hasDerivAt {T s : ℝ} (hs : s < T) :
    HasDerivAt (fun u => -Real.log (T - u)) (T - s)⁻¹ s := by
  have hsub0 := (hasDerivAt_const s T).sub (hasDerivAt_id s)
  have hsub : HasDerivAt (fun u => T - u) (-1) s := by
    convert hsub0 using 1
    · ext u; rfl
    · ring
  have hlog := (Real.hasDerivAt_log (sub_pos.mpr hs).ne').comp s hsub
  have hneg := hlog.neg
  convert hneg using 1
  · ext u
    simp [Function.comp]
  · field_simp

theorem logClock_integral {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (ht : t < T) :
    ∫ s in (0 : ℝ)..t, (T - s)⁻¹ = Real.log T - Real.log (T - t) := by
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u => - Real.log (T - u)) (T - s)⁻¹ s := by
    intro s hs
    rw [uIcc_of_le ht0] at hs
    exact logClock_hasDerivAt (lt_of_le_of_lt hs.2 ht)
  have hint : IntervalIntegrable (fun s => (T - s)⁻¹) volume 0 t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht0
    apply ContinuousOn.inv₀
    · exact (continuous_const.sub continuous_id).continuousOn
    · intro s hs
      exact (sub_pos.mpr (by linarith [hs.2, ht])).ne'
  have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, show (T - 0 : ℝ) = T by ring]
  ring

/-- Demand exponent `α` absorbs the singular time into registered time if and only if `α ≥ 1`. -/
theorem powerClock_tendsto_atTop_iff {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) (𝓝[<] T) atTop ↔ 1 ≤ α := by
  constructor
  · intro hdiv
    by_contra hlt
    have hα1 : α < 1 := lt_of_not_ge hlt
    have hpow : Tendsto (fun t => (T - t) ^ (1 - α)) (𝓝[<] T) (𝓝 0) := by
      have hsub := tendsto_remaining_nhdsLT (T := T)
      have hlog := Real.tendsto_log_nhdsGT_zero.comp hsub
      have hmul : Tendsto (fun t => (1 - α) * Real.log (T - t)) (𝓝[<] T) atBot :=
        (tendsto_const_mul_atBot_of_pos (by linarith : 0 < 1 - α)).2 hlog
      have hexp := Real.tendsto_exp_atBot.comp hmul
      refine hexp.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      rw [Function.comp_apply, Real.rpow_def_of_pos (sub_pos.mpr ht.2), mul_comm]
    have hclosed : Tendsto (fun t => (T ^ (1 - α) - (T - t) ^ (1 - α)) / (1 - α))
        (𝓝[<] T) (𝓝 (T ^ (1 - α) / (1 - α))) := by
      have hconst : Tendsto (fun _ : ℝ => T ^ (1 - α)) (𝓝[<] T) (𝓝 (T ^ (1 - α))) :=
        tendsto_const_nhds
      simpa [sub_zero] using (hconst.sub hpow).div_const (1 - α)
    have heq : (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) =ᶠ[𝓝[<] T]
        fun t => (T ^ (1 - α) - (T - t) ^ (1 - α)) / (1 - α) := by
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact powerClock_integral (by linarith) hT ht.1.le ht.2
    have hfin := hclosed.congr' heq.symm
    have hnear : ∀ᶠ t in 𝓝[<] T,
        ∫ s in (0 : ℝ)..t, (T - s) ^ (-α) < T ^ (1 - α) / (1 - α) + 1 :=
      hfin (Iio_mem_nhds (lt_add_one (T ^ (1 - α) / (1 - α))))
    have hfar : ∀ᶠ t in 𝓝[<] T,
        T ^ (1 - α) / (1 - α) + 1 < ∫ s in (0 : ℝ)..t, (T - s) ^ (-α) :=
      hdiv.eventually (eventually_gt_atTop (T ^ (1 - α) / (1 - α) + 1))
    obtain ⟨t, htnear, htfar⟩ := (hnear.and hfar).exists
    linarith
  · intro hα1
    by_cases hαeq : α = 1
    · subst hαeq
      have heq : (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-(1 : ℝ))) =ᶠ[𝓝[<] T]
          fun t => Real.log T - Real.log (T - t) := by
        filter_upwards [Ioo_mem_nhdsLT hT] with t ht
        have hint := logClock_integral hT ht.1.le ht.2
        rw [← hint]
        refine integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1.le] at hs
        have hsT : s < T := lt_of_le_of_lt hs.2 ht.2
        rw [Real.rpow_neg (sub_nonneg.mpr hsT.le), Real.rpow_one]
      have hlog' := Real.tendsto_log_nhdsGT_zero.comp (tendsto_remaining_nhdsLT (T := T))
      have hat : Tendsto (fun t => Real.log T - Real.log (T - t)) (𝓝[<] T) atTop := by
        have hneg : Tendsto (fun t => -Real.log (T - t)) (𝓝[<] T) atTop :=
          tendsto_neg_atBot_atTop.comp hlog'
        exact tendsto_atTop_add_const_left (𝓝[<] T) (Real.log T) hneg
      exact hat.congr' heq.symm
    · have hαgt : 1 < α := lt_of_le_of_ne hα1 (Ne.symm hαeq)
      have hpow : Tendsto (fun t => (T - t) ^ (1 - α)) (𝓝[<] T) atTop :=
        (tendsto_rpow_neg_nhdsGT_zero (by linarith : 1 - α < 0)).comp
          (tendsto_remaining_nhdsLT (T := T))
      have hclosed : Tendsto (fun t => ((T - t) ^ (1 - α) - T ^ (1 - α)) / (α - 1))
          (𝓝[<] T) atTop := by
        have hsub := hpow.atTop_add (tendsto_const_nhds (x := - (T ^ (1 - α))))
        have hpos : 0 < 1 / (α - 1) := by positivity
        simpa [sub_eq_add_neg, div_eq_mul_inv] using hsub.atTop_mul_const hpos
      have heq : (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-α)) =ᶠ[𝓝[<] T]
          fun t => ((T - t) ^ (1 - α) - T ^ (1 - α)) / (α - 1) := by
        filter_upwards [Ioo_mem_nhdsLT hT] with t ht
        have h := powerClock_integral (ne_of_gt hαgt) hT ht.1.le ht.2
        rw [h]
        have hden : (1 - α) = -(α - 1) := by ring
        rw [hden, div_neg]
        ring
      exact hclosed.congr' heq.symm

/-! ## 0c. Three instances -/

/-- Giga–Kohn time `−log(T★ − t)` (Giga–Kohn 1985). It is the `α = 1` clock, shifted by `log T★`. -/
theorem gigaKohn_clock {T t : ℝ} (hT : 0 < T) (ht0 : 0 ≤ t) (ht : t < T) :
    - Real.log (T - t) = (∫ s in (0 : ℝ)..t, (T - s)⁻¹) - Real.log T := by
  have h := logClock_integral hT ht0 ht
  linarith

theorem gigaKohn_hasDerivAt {T t : ℝ} (ht : t < T) :
    HasDerivAt (fun s => - Real.log (T - s)) (T - t)⁻¹ t :=
  logClock_hasDerivAt ht

/-- The Giga–Kohn derivative is the unit-rate `α = 1` demand. -/
theorem gigaKohn_is_exponent_one {T t : ℝ} (ht : t < T) :
    HasDerivAt (fun s => - Real.log (T - s)) ((T - t) ^ (-(1 : ℝ))) t := by
  have h := gigaKohn_hasDerivAt ht
  have hr : (T - t)⁻¹ = (T - t) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg (sub_nonneg.mpr ht.le), Real.rpow_one]
  simpa [hr] using h

/-- Three-dimensional blow-up demand sits at `α = 3/2 > 1`, so the registered clock diverges.
The identification of the integrand with a mode count is `MetatimeBlowup.modeCount_demand`. -/
theorem blowupDemand_clock_diverges {T : ℝ} (hT : 0 < T) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, (T - s) ^ (-(3 / 2 : ℝ))) (𝓝[<] T) atTop :=
  (powerClock_tendsto_atTop_iff (by norm_num : (0 : ℝ) < 3 / 2) hT).2 (by norm_num)

/-! ## Schwarzschild radial infall, the same `α = 1` clock -/

/-- Surface gravity of a Schwarzschild horizon of mass `M`, in units `G = c = 1`. -/
def surfaceGravity (M : ℝ) : ℝ := 1 / (4 * M)

theorem surfaceGravity_pos {M : ℝ} (hM : 0 < M) : 0 < surfaceGravity M := by
  unfold surfaceGravity
  positivity

theorem two_M_eq_inv_two_kappa {M : ℝ} (hM : 0 < M) :
    2 * M = 1 / (2 * surfaceGravity M) := by
  unfold surfaceGravity
  field_simp (disch := norm_num)
  ring

/-- Unruh temperature of the boost with this same surface gravity (Unruh 1976; Jacobson 1995). -/
theorem schwarzschild_unruh_temperature {ħ M : ℝ} (hħ : 0 < ħ) (hM : 0 < M) :
    ħ * surfaceGravity M / (2 * Real.pi) = ħ / (8 * Real.pi * M) := by
  unfold surfaceGravity
  field_simp (disch := norm_num)
  ring

/-- Jacobson's Unruh law uses the same `κ` as the radial-infall clock. -/
theorem jacobson_unruh_of_surfaceGravity {d : ℕ} (H : Jacobson.HorizonGeometry d) {M : ℝ}
    (hM : 0 < M) (hκ : H.κ = surfaceGravity M) :
    H.TU = H.ħ * surfaceGravity M / (2 * Real.pi) := by
  rw [H.unruh_temp, hκ]

/-- Radial timelike infall from rest at infinity.
`dr/dτ = −√(2M/r)` and `dt/dτ = 1/(1 − 2M/r)` (MTW §25.5; Carroll §5.4). -/
structure RadialInfall where
  M : ℝ
  M_pos : 0 < M
  Tstar : ℝ
  a : ℝ
  a_lt : a < Tstar
  r : ℝ → ℝ
  tCoord : ℝ → ℝ
  r_above : ∀ τ ∈ Ioo a Tstar, 2 * M < r τ
  r_deriv : ∀ τ ∈ Ioo a Tstar,
    HasDerivAt r (- Real.sqrt (2 * M / r τ)) τ
  t_deriv : ∀ τ ∈ Ioo a Tstar,
    HasDerivAt tCoord (1 / (1 - 2 * M / r τ)) τ
  r_lim : Tendsto r (𝓝[<] Tstar) (𝓝 (2 * M))

lemma deficit_rpow {y : ℝ} (hy : 0 ≤ y) :
    1 - (1 + y) ^ ((-(1 : ℝ)) / 2) ≤ y / 2 := by
  have hpos : 0 < 1 + y := by linarith
  by_cases hy2 : 2 ≤ y
  · have hnn : 0 ≤ (1 + y) ^ ((-(1 : ℝ)) / 2) := Real.rpow_nonneg hpos.le _
    linarith
  · have hy2' : y < 2 := lt_of_not_ge hy2
    have hhalf : 0 < 1 - y / 2 := by linarith
    have hpoly : (1 - y / 2) ^ 2 * (1 + y) ≤ 1 := by
      have hring : (1 - y / 2) ^ 2 * (1 + y) =
          1 + (1 / 4) * y ^ 3 - (3 / 4) * y ^ 2 := by ring
      rw [hring]
      have hneg : (1 / 4) * y ^ 3 - (3 / 4) * y ^ 2 ≤ 0 := by
        have hfac : (1 / 4) * y ^ 2 * (y - 3) ≤ 0 := by
          apply mul_nonpos_of_nonneg_of_nonpos
          · positivity
          · linarith
        linarith
      linarith
    have hinv : (1 - y / 2) ^ 2 ≤ (1 + y)⁻¹ := by
      rw [← mul_le_mul_iff_of_pos_right hpos]
      have hcancel : (1 + y)⁻¹ * (1 + y) = 1 := inv_mul_cancel₀ hpos.ne'
      simpa [hcancel, mul_comm] using hpoly
    have hroot : 1 - y / 2 ≤ (1 + y) ^ ((-(1 : ℝ)) / 2) := by
      have hsq := Real.sqrt_le_sqrt hinv
      rw [Real.sqrt_sq hhalf.le] at hsq
      have hr : Real.sqrt ((1 + y)⁻¹) = (1 + y) ^ ((-(1 : ℝ)) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (1 + y),
          ← Real.rpow_mul hpos.le (-1) ((1 : ℝ) / 2)]
        ring_nf
      rw [hr] at hsq
      exact hsq
    linarith

lemma speed_deficit {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    1 - Real.sqrt (2 * M / r) ≤ (r - 2 * M) / (4 * M) := by
  set y : ℝ := (r - 2 * M) / (2 * M) with hy
  have hy0 : 0 ≤ y := by
    rw [hy]
    positivity
  have hrpos : 0 < r := by linarith
  have hfrac : 2 * M / r = (1 + y)⁻¹ := by
    have hMne : 2 * M ≠ 0 := by linarith
    rw [hy]
    have hlin : 1 + (r - 2 * M) / (2 * M) = r / (2 * M) := by
      field_simp [hMne]
      ring
    rw [hlin, inv_div]
  have hsqrt : Real.sqrt (2 * M / r) = (1 + y) ^ ((-(1 : ℝ)) / 2) := by
    have hypos : 0 < 1 + y := by positivity
    rw [hfrac, Real.sqrt_eq_rpow, ← Real.rpow_neg_one (1 + y),
      ← Real.rpow_mul hypos.le (-1) ((1 : ℝ) / 2)]
    ring_nf
  have hy2 : y / 2 = (r - 2 * M) / (4 * M) := by
    have hMne : 2 * M ≠ 0 := by linarith
    rw [hy]
    field_simp [hMne]
    ring
  rw [hsqrt, ← hy2]
  exact deficit_rpow hy0

namespace RadialInfall

variable (I : RadialInfall)

theorem in_interval {τ σ : ℝ} (hτ : τ ∈ Ioo I.a I.Tstar) (hσ : σ ∈ Icc τ I.Tstar)
    (hσlt : σ < I.Tstar) : σ ∈ Ioo I.a I.Tstar :=
  ⟨lt_of_lt_of_le hτ.1 (by linarith [hσ.1]), hσlt⟩

theorem remaining_pos {τ : ℝ} (hτ : τ < I.Tstar) : 0 < I.Tstar - τ := sub_pos.mpr hτ

/-- `r(τ) − 2M ≤ T★ − τ`. The coordinate gap is at most the proper time still to go,
because `|dr/dτ| = √(2M/r) ≤ 1` outside the horizon. -/
theorem radius_gap_le {τ : ℝ} (hτ : τ ∈ Ioo I.a I.Tstar) :
    I.r τ - 2 * I.M ≤ I.Tstar - τ := by
  have hmono : ∀ σ, τ < σ → σ < I.Tstar → I.r τ - I.r σ ≤ σ - τ := by
    intro σ hτσ hσT
    have hσ : σ ∈ Ioo I.a I.Tstar := ⟨lt_trans hτ.1 hτσ, hσT⟩
    have hcont : ContinuousOn (fun u => - Real.sqrt (2 * I.M / I.r u)) (Icc τ σ) := by
      have hrcont : ContinuousOn I.r (Icc τ σ) := by
        apply continuousOn_of_forall_continuousAt
        intro u hu
        exact (I.r_deriv u ⟨lt_of_lt_of_le hτ.1 hu.1, hu.2.trans_lt hσT⟩).continuousAt
      have hinside : ContinuousOn (fun u => 2 * I.M / I.r u) (Icc τ σ) := by
        refine ContinuousOn.div continuousOn_const hrcont ?_
        intro u hu
        have hrpos : 0 < I.r u := by
          linarith [I.M_pos, I.r_above u ⟨lt_of_lt_of_le hτ.1 hu.1, hu.2.trans_lt hσT⟩]
        exact hrpos.ne'
      exact (Real.continuous_sqrt.comp_continuousOn hinside).neg
    have hint : IntervalIntegrable (fun u => - Real.sqrt (2 * I.M / I.r u)) volume τ σ :=
      hcont.intervalIntegrable_of_Icc hτσ.le
    have hint1 : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume τ σ :=
      intervalIntegrable_const
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun u hu => I.r_deriv u (by
        rw [uIcc_of_le hτσ.le] at hu
        exact ⟨lt_of_lt_of_le hτ.1 hu.1, hu.2.trans_lt hσT⟩)) hint
    have hle := integral_mono_on hτσ.le hint1 hint (fun u hu => ?_)
    · have hconst : ∫ u in τ..σ, (-1 : ℝ) = -(σ - τ) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [hconst, hftc] at hle
      linarith
    · have huI : u ∈ Ioo I.a I.Tstar := ⟨lt_of_lt_of_le hτ.1 hu.1, hu.2.trans_lt hσT⟩
      have hsqrt : Real.sqrt (2 * I.M / I.r u) ≤ 1 := by
        have hfrac : 2 * I.M / I.r u ≤ 1 := by
          have hrpos : 0 < I.r u := by linarith [I.M_pos, I.r_above u huI]
          rw [div_le_one hrpos]
          linarith [I.r_above u huI]
        have := Real.sqrt_le_sqrt hfrac
        simpa [Real.sqrt_one] using this
      linarith
  have hlim : Tendsto (fun σ => I.r τ - I.r σ) (𝓝[<] I.Tstar) (𝓝 (I.r τ - 2 * I.M)) :=
    tendsto_const_nhds.sub I.r_lim
  have htime : Tendsto (fun σ => σ - τ) (𝓝[<] I.Tstar) (𝓝 (I.Tstar - τ)) :=
    ((continuous_id.sub continuous_const).tendsto I.Tstar).mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ σ in 𝓝[<] I.Tstar, I.r τ - I.r σ ≤ σ - τ := by
    filter_upwards [Ioo_mem_nhdsLT hτ.2] with σ hσ
    exact hmono σ hσ.1 hσ.2
  have hdiff : Tendsto (fun σ => (I.r τ - I.r σ) - (σ - τ)) (𝓝[<] I.Tstar)
      (𝓝 ((I.r τ - 2 * I.M) - (I.Tstar - τ))) := hlim.sub htime
  have hnonpos : ∀ᶠ σ in 𝓝[<] I.Tstar, (I.r τ - I.r σ) - (σ - τ) ≤ 0 := by
    filter_upwards [hbound] with σ hσ
    linarith
  have := le_of_tendsto hdiff hnonpos
  linarith

/-- Near the horizon `1 + dr/dτ` is at most the normalised gap `(r − 2M)/(4M)`. -/
theorem speed_deficit_le {τ : ℝ} (hτ : τ ∈ Ioo I.a I.Tstar) :
    1 - Real.sqrt (2 * I.M / I.r τ) ≤ (I.r τ - 2 * I.M) / (4 * I.M) :=
  speed_deficit I.M_pos (I.r_above τ hτ)

/-- The gap lags the remaining proper time by at most a square: `s − δ ≤ s² / (8M)`. -/
theorem gap_deficit_le {τ : ℝ} (hτ : τ ∈ Ioo I.a I.Tstar) :
    (I.Tstar - τ) - (I.r τ - 2 * I.M) ≤ (I.Tstar - τ) ^ 2 / (8 * I.M) := by
  have hpoint : ∀ σ, τ < σ → σ < I.Tstar →
      (σ - τ) - (I.r τ - I.r σ) ≤ (I.Tstar - τ) ^ 2 / (8 * I.M) := by
    intro σ hτσ hσT
    let speed : ℝ → ℝ := fun u => - Real.sqrt (2 * I.M / I.r u)
    have hrcont : ContinuousOn I.r (Icc τ σ) := by
      apply continuousOn_of_forall_continuousAt
      intro u hu
      exact (I.r_deriv u ⟨lt_of_lt_of_le hτ.1 hu.1, hu.2.trans_lt hσT⟩).continuousAt
    have hinside : ContinuousOn (fun u => 2 * I.M / I.r u) (Icc τ σ) := by
      refine ContinuousOn.div continuousOn_const hrcont ?_
      intro u hu
      have hrpos : 0 < I.r u := by
        linarith [I.M_pos, I.r_above u ⟨lt_of_lt_of_le hτ.1 hu.1, hu.2.trans_lt hσT⟩]
      exact hrpos.ne'
    have hcont : ContinuousOn (fun u => 1 + speed u) (Icc τ σ) :=
      continuousOn_const.add
        (continuous_neg.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hinside))
    have hint : IntervalIntegrable (fun u => 1 + speed u) volume τ σ :=
      hcont.intervalIntegrable_of_Icc hτσ.le
    have hanti : ∀ u ∈ uIcc τ σ,
        HasDerivAt (fun u => I.Tstar * u - u ^ 2 / 2) (I.Tstar - u) u := by
      intro u _
      have h1 := (hasDerivAt_id u).const_mul I.Tstar
      have hsq := ((hasDerivAt_id u).pow 2).div_const 2
      have h2 : HasDerivAt (fun u => u ^ 2 / 2) u u := by
        convert hsq using 1
        · ext w; rfl
        · simp [id_eq, pow_one]
      convert h1.sub h2 using 1
      · ext w
        simp [id, Pi.sub_apply]
      · simp [id]
    have hintG : IntervalIntegrable (fun u => I.Tstar - u) volume τ σ :=
      (continuous_const.sub continuous_id).continuousOn.intervalIntegrable_of_Icc hτσ.le
    have hG := integral_eq_sub_of_hasDerivAt hanti hintG
    have hspeedCont : ContinuousOn speed (Icc τ σ) := by
      have hsqrt : ContinuousOn (fun u => Real.sqrt (2 * I.M / I.r u)) (Icc τ σ) :=
        Real.continuous_sqrt.comp_continuousOn hinside
      convert continuous_neg.comp_continuousOn hsqrt using 1
      ext u
      simp [speed, Function.comp]
    have hspeed_int : ∫ u in τ..σ, speed u = I.r σ - I.r τ := by
      have hint' : IntervalIntegrable speed volume τ σ :=
        hspeedCont.intervalIntegrable_of_Icc hτσ.le
      exact integral_eq_sub_of_hasDerivAt
        (fun u hu => by
          rw [uIcc_of_le hτσ.le] at hu
          simpa [speed] using I.r_deriv u ⟨lt_of_lt_of_le hτ.1 hu.1, hu.2.trans_lt hσT⟩) hint'
    have hone : ∫ u in τ..σ, (1 : ℝ) = σ - τ := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hsum : ∫ u in τ..σ, (1 + speed u) = (σ - τ) - (I.r τ - I.r σ) := by
      have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume τ σ :=
        intervalIntegrable_const
      have hintSpeed : IntervalIntegrable speed volume τ σ :=
        hspeedCont.intervalIntegrable_of_Icc hτσ.le
      rw [integral_add hint1 hintSpeed, hone, hspeed_int]
      ring
    have hle_int : ∫ u in τ..σ, (1 + speed u) ≤
        (1 / (4 * I.M)) * ∫ u in τ..σ, (I.Tstar - u) := by
      have hintU : IntervalIntegrable (fun u => (1 / (4 * I.M)) * (I.Tstar - u)) volume τ σ :=
        hintG.const_mul (1 / (4 * I.M))
      have hmono := integral_mono_on hτσ.le hint hintU (fun u hu => ?_)
      · rwa [intervalIntegral.integral_const_mul] at hmono
      · have huI : u ∈ Ioo I.a I.Tstar := ⟨lt_of_lt_of_le hτ.1 hu.1, hu.2.trans_lt hσT⟩
        have hdef := I.speed_deficit_le huI
        have hgap := I.radius_gap_le huI
        have hδ : (I.r u - 2 * I.M) / (4 * I.M) ≤ (I.Tstar - u) / (4 * I.M) :=
          div_le_div_of_nonneg_right hgap (by linarith [I.M_pos])
        have heq : 1 + speed u = 1 - Real.sqrt (2 * I.M / I.r u) := by
          simp [speed]; ring
        have hscale : (I.Tstar - u) / (4 * I.M) = (1 / (4 * I.M)) * (I.Tstar - u) := by
          ring
        linarith
    have hGbound : ∫ u in τ..σ, (I.Tstar - u) ≤ (I.Tstar - τ) ^ 2 / 2 := by
      rw [hG]
      have hclosed : (I.Tstar * σ - σ ^ 2 / 2) - (I.Tstar * τ - τ ^ 2 / 2) =
          ((I.Tstar - τ) ^ 2 - (I.Tstar - σ) ^ 2) / 2 := by ring
      rw [hclosed]
      have hsq : 0 ≤ (I.Tstar - σ) ^ 2 := sq_nonneg _
      linarith
    have hcoeff : (1 / (4 * I.M)) * ((I.Tstar - τ) ^ 2 / 2) =
        (I.Tstar - τ) ^ 2 / (8 * I.M) := by
      field_simp
      ring
    have hmul : (1 / (4 * I.M)) * ∫ u in τ..σ, (I.Tstar - u) ≤
        (1 / (4 * I.M)) * ((I.Tstar - τ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hGbound (by have := I.M_pos; positivity)
    linarith [hle_int, hsum, hmul, hcoeff]
  have hlim : Tendsto (fun σ => (σ - τ) - (I.r τ - I.r σ)) (𝓝[<] I.Tstar)
      (𝓝 ((I.Tstar - τ) - (I.r τ - 2 * I.M))) := by
    have hsub : Continuous (fun σ : ℝ => σ - τ) := continuous_id.sub continuous_const
    have h1 : Tendsto (fun σ => σ - τ) (𝓝[<] I.Tstar) (𝓝 (I.Tstar - τ)) := by
      simpa using (hsub.tendsto I.Tstar).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun σ => I.r τ - I.r σ) (𝓝[<] I.Tstar) (𝓝 (I.r τ - 2 * I.M)) :=
      (tendsto_const_nhds (x := I.r τ)).sub I.r_lim
    exact h1.sub h2
  have hbound : ∀ᶠ σ in 𝓝[<] I.Tstar,
      (σ - τ) - (I.r τ - I.r σ) ≤ (I.Tstar - τ) ^ 2 / (8 * I.M) := by
    filter_upwards [Ioo_mem_nhdsLT hτ.2] with σ hσ
    exact hpoint σ hσ.1 hσ.2
  exact le_of_tendsto hlim hbound

theorem eventually_below_eight :
    ∃ τ0, I.a < τ0 ∧ τ0 < I.Tstar ∧ ∀ τ, τ0 < τ → τ < I.Tstar → I.r τ < 8 * I.M := by
  have hev : ∀ᶠ τ in 𝓝[<] I.Tstar, I.r τ < 8 * I.M :=
    I.r_lim (Iio_mem_nhds (by linarith [I.M_pos] : 2 * I.M < 8 * I.M))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hεr⟩ := hev
  set δ : ℝ := min (ε / 2) ((I.Tstar - I.a) / 2)
  have hδ : 0 < δ := by
    have h1 : 0 < ε / 2 := by linarith
    have h2 : 0 < (I.Tstar - I.a) / 2 := by linarith [I.a_lt]
    positivity
  refine ⟨I.Tstar - δ, ?_, ?_, ?_⟩
  · have : δ ≤ (I.Tstar - I.a) / 2 := min_le_right _ _
    linarith [I.a_lt]
  · linarith
  · intro τ hτ0 hτT
    have hdist : dist τ I.Tstar < ε := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hτT)]
      have : δ ≤ ε / 2 := min_le_left _ _
      linarith [hτ0, this]
    exact hεr hdist (mem_Iio.mpr hτT)

/-- Once the radius is below `8M`, at least half the remaining proper time is still a
coordinate gap: `δ ≥ s / 2`. -/
theorem radius_gap_ge_half {τ0 τ : ℝ}
    (hτ0 : ∀ σ, τ0 < σ → σ < I.Tstar → I.r σ < 8 * I.M)
    (hτ : τ0 < τ) (hτT : τ < I.Tstar) (hτa : I.a < τ) :
    (I.Tstar - τ) / 2 ≤ I.r τ - 2 * I.M := by
  have hmono : ∀ σ, τ < σ → σ < I.Tstar → (σ - τ) / 2 ≤ I.r τ - I.r σ := by
    intro σ hτσ hσT
    let speed : ℝ → ℝ := fun u => - Real.sqrt (2 * I.M / I.r u)
    have hcont : ContinuousOn speed (Icc τ σ) := by
      have hrcont : ContinuousOn I.r (Icc τ σ) := by
        apply continuousOn_of_forall_continuousAt
        intro u hu
        exact (I.r_deriv u ⟨by linarith [hu.1, hτa], hu.2.trans_lt hσT⟩).continuousAt
      have hinside : ContinuousOn (fun u => 2 * I.M / I.r u) (Icc τ σ) := by
        refine ContinuousOn.div continuousOn_const hrcont ?_
        intro u hu
        have hrpos : 0 < I.r u := by
          linarith [I.M_pos, I.r_above u ⟨by linarith [hu.1, hτa], hu.2.trans_lt hσT⟩]
        exact hrpos.ne'
      exact (Real.continuous_sqrt.comp_continuousOn hinside).neg
    have hint : IntervalIntegrable speed volume τ σ := hcont.intervalIntegrable_of_Icc hτσ.le
    have hintHalf : IntervalIntegrable (fun _ : ℝ => (-(1 : ℝ) / 2)) volume τ σ :=
      intervalIntegrable_const
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun u hu => by
        rw [uIcc_of_le hτσ.le] at hu
        simpa [speed] using I.r_deriv u ⟨by linarith [hu.1, hτa], hu.2.trans_lt hσT⟩) hint
    have hle := integral_mono_on hτσ.le hint hintHalf (fun u hu => ?_)
    · have hconst : ∫ u in τ..σ, (-(1 : ℝ) / 2) = - (σ - τ) / 2 := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [hftc, hconst] at hle
      linarith
    · have huI : u ∈ Ioo I.a I.Tstar := ⟨by linarith [hu.1, hτa], hu.2.trans_lt hσT⟩
      have hr8 : I.r u < 8 * I.M := hτ0 u (by linarith [hu.1, hτ]) (hu.2.trans_lt hσT)
      have hfrac : (1 : ℝ) / 4 < 2 * I.M / I.r u := by
        have hrpos : 0 < I.r u := by linarith [I.r_above u huI]
        have : 2 * I.M / (8 * I.M) < 2 * I.M / I.r u := by
          refine div_lt_div_of_pos_left (by linarith [I.M_pos]) hrpos ?_
          linarith
        have hsimp : 2 * I.M / (8 * I.M) = (1 : ℝ) / 4 := by
          rw [mul_div_mul_right (2 : ℝ) 8 I.M_pos.ne']
          norm_num
        linarith
      have hsq : (1 : ℝ) / 2 < Real.sqrt (2 * I.M / I.r u) := by
        have hsqrt : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
          rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
          norm_num
        have := Real.sqrt_lt_sqrt (by norm_num) hfrac
        linarith
      simp only [speed]
      linarith
  have hlim : Tendsto (fun σ => I.r τ - I.r σ) (𝓝[<] I.Tstar) (𝓝 (I.r τ - 2 * I.M)) :=
    tendsto_const_nhds.sub I.r_lim
  have htime : Tendsto (fun σ => (σ - τ) / 2) (𝓝[<] I.Tstar) (𝓝 ((I.Tstar - τ) / 2)) :=
    (((continuous_id.sub continuous_const).div_const 2).tendsto I.Tstar).mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ σ in 𝓝[<] I.Tstar, (σ - τ) / 2 ≤ I.r τ - I.r σ := by
    filter_upwards [Ioo_mem_nhdsLT hτT] with σ hσ
    exact hmono σ hσ.1 hσ.2
  have hdiff : Tendsto (fun σ => (σ - τ) / 2 - (I.r τ - I.r σ)) (𝓝[<] I.Tstar)
      (𝓝 ((I.Tstar - τ) / 2 - (I.r τ - 2 * I.M))) := htime.sub hlim
  have hnonpos : ∀ᶠ σ in 𝓝[<] I.Tstar, (σ - τ) / 2 - (I.r τ - I.r σ) ≤ 0 := by
    filter_upwards [hbound] with σ hσ
    linarith
  have := le_of_tendsto hdiff hnonpos
  linarith

/-- External Schwarzschild time along the infall.
`t = −(1/(2κ)) log(T★ − τ) + O(1)`, with `κ = 1/(4M)`. -/
theorem coordinateTime_properTime_bigO :
    ∃ B τ1, I.a < τ1 ∧ τ1 < I.Tstar ∧
      ∀ τ, τ1 < τ → τ < I.Tstar →
        |I.tCoord τ + (1 / (2 * surfaceGravity I.M)) * Real.log (I.Tstar - τ)| ≤ B := by
  obtain ⟨τ0, hτ0a, hτ0T, hτ0⟩ := I.eventually_below_eight
  set τ1 : ℝ := (τ0 + I.Tstar) / 2 with hτ1eq
  have hτ1a : I.a < τ1 := by rw [hτ1eq]; linarith [hτ0a, hτ0T]
  have hτ1T : τ1 < I.Tstar := by rw [hτ1eq]; linarith [hτ0T]
  have hτ10 : τ0 < τ1 := by rw [hτ1eq]; linarith [hτ0T]
  let s : ℝ → ℝ := fun τ => I.Tstar - τ
  let δ : ℝ → ℝ := fun τ => I.r τ - 2 * I.M
  let φ : ℝ → ℝ := fun τ => I.tCoord τ + (2 * I.M) * Real.log (s τ)
  have hderiv : ∀ τ ∈ Ioo τ1 I.Tstar, HasDerivAt φ
      (1 / (1 - 2 * I.M / I.r τ) - 2 * I.M / s τ) τ := by
    intro τ hτ
    have hτI : τ ∈ Ioo I.a I.Tstar := ⟨lt_trans hτ1a hτ.1, hτ.2⟩
    have ht := I.t_deriv τ hτI
    have hlog := ((logClock_hasDerivAt (T := I.Tstar) hτ.2).const_mul (2 * I.M)).neg
    have hadd := ht.add hlog
    convert hadd using 1
    · ext σ
      simp [φ, s, Pi.add_apply]
    · simp [s, div_eq_mul_inv]; ring
  have hbound : ∀ τ ∈ Ioo τ1 I.Tstar,
      1 ≤ 1 / (1 - 2 * I.M / I.r τ) - 2 * I.M / s τ ∧
      1 / (1 - 2 * I.M / I.r τ) - 2 * I.M / s τ ≤ 3 / 2 := by
    intro τ hτ
    have hτI : τ ∈ Ioo I.a I.Tstar := ⟨lt_trans hτ1a hτ.1, hτ.2⟩
    have hspos : 0 < s τ := sub_pos.mpr hτ.2
    have hδpos : 0 < δ τ := by
      simpa [δ] using sub_pos.mpr (I.r_above τ hτI)
    have hgap := I.radius_gap_le hτI
    have hdef := I.gap_deficit_le hτI
    have hhalf := I.radius_gap_ge_half hτ0 (by linarith [hτ.1, hτ10]) hτ.2 (lt_trans hτ1a hτ.1)
    have ht_eq : 1 / (1 - 2 * I.M / I.r τ) = 2 * I.M / δ τ + 1 := by
      have hrpos : 0 < I.r τ :=
        lt_trans (by linarith [I.M_pos] : (0 : ℝ) < 2 * I.M) (I.r_above τ hτI)
      field_simp [δ, s]
      ring
    have hφeq : 1 / (1 - 2 * I.M / I.r τ) - 2 * I.M / s τ =
        2 * I.M * (s τ - δ τ) / (δ τ * s τ) + 1 := by
      rw [ht_eq]
      field_simp [hspos.ne', hδpos.ne']
      ring
    have hfrac : 2 * I.M * (s τ - δ τ) / (δ τ * s τ) ≤ 1 / 2 := by
      have hsδ : 0 ≤ s τ - δ τ := by linarith
      have hnum : s τ - δ τ ≤ (s τ) ^ 2 / (8 * I.M) := by simpa [s, δ] using hdef
      have hden : s τ / 2 ≤ δ τ := by simpa [s, δ] using hhalf
      have hstep1 : 2 * I.M * (s τ - δ τ) / (δ τ * s τ) ≤
          2 * I.M * ((s τ) ^ 2 / (8 * I.M)) / (δ τ * s τ) := by
        refine div_le_div_of_nonneg_right ?_ (mul_nonneg hδpos.le hspos.le)
        exact mul_le_mul_of_nonneg_left hnum (by linarith [I.M_pos])
      have hstep2 : 2 * I.M * ((s τ) ^ 2 / (8 * I.M)) / (δ τ * s τ) = s τ / (4 * δ τ) := by
        have hcancel : 2 * I.M * (s τ ^ 2 / (8 * I.M)) = s τ ^ 2 / 4 := by
          have hMne : I.M ≠ 0 := I.M_pos.ne'
          field_simp [hMne]
          norm_num
        rw [hcancel]
        field_simp [hδpos.ne', hspos.ne']
      have hstep3 : s τ / (4 * δ τ) ≤ s τ / (4 * (s τ / 2)) := by
        refine div_le_div_of_nonneg_left hspos.le ?_ ?_
        · positivity
        · linarith
      have hstep4 : s τ / (4 * (s τ / 2)) = 1 / 2 := by
        field_simp [hspos.ne']
        ring
      linarith
    rw [hφeq]
    have hsδ : 0 ≤ s τ - δ τ := by simpa [s, δ] using hgap
    have hnonneg : 0 ≤ 2 * I.M * (s τ - δ τ) / (δ τ * s τ) :=
      div_nonneg (mul_nonneg (by linarith [I.M_pos]) hsδ) (mul_nonneg hδpos.le hspos.le)
    constructor <;> linarith
  have hφcont : ContinuousOn φ (Icc τ1 ((τ1 + I.Tstar) / 2)) := by
    apply continuousOn_of_forall_continuousAt
    intro u hu
    have huT : u < I.Tstar := by linarith [hu.2, hτ1T]
    have huI : u ∈ Ioo I.a I.Tstar := ⟨by linarith [hu.1, hτ1a], huT⟩
    convert ((I.t_deriv u huI).add
      (((logClock_hasDerivAt huT).const_mul (2 * I.M)).neg)).continuousAt using 1
    ext w
    simp [φ, s]
  let B0 : ℝ := |φ τ1| + (3 / 2) * (I.Tstar - τ1)
  have hnear : ∀ τ, τ1 < τ → τ < I.Tstar → |φ τ| ≤ B0 := by
    intro τ hτ1 hτT
    have hτIoo : τ ∈ Ioo τ1 I.Tstar := ⟨hτ1, hτT⟩
    have hfc : ContinuousOn φ (Icc τ1 τ) := by
      apply continuousOn_of_forall_continuousAt
      intro u hu
      have huT : u < I.Tstar := hu.2.trans_lt hτT
      have huI : u ∈ Ioo I.a I.Tstar := ⟨by linarith [hu.1, hτ1a], huT⟩
      convert ((I.t_deriv u huI).add
        (((logClock_hasDerivAt huT).const_mul (2 * I.M)).neg)).continuousAt using 1
      ext w
      simp [φ, s]
    let φ' : ℝ → ℝ := fun u => 1 / (1 - 2 * I.M / I.r u) - 2 * I.M / s u
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hτ1 hfc
      (fun u hu => hderiv u ⟨hu.1, hu.2.trans hτT⟩)
    have hcI : c ∈ Ioo τ1 I.Tstar := ⟨hc.1, hc.2.trans hτT⟩
    have hcbound := hbound c hcI
    have hmul : φ' c * (τ - τ1) = φ τ - φ τ1 := by
      rwa [eq_div_iff (sub_pos.mpr hτ1).ne'] at hslope
    have habs : |φ τ - φ τ1| ≤ (3 / 2) * (τ - τ1) := by
      have hφ'abs : |φ' c| ≤ 3 / 2 := by
        rw [abs_of_nonneg (by linarith [hcbound.1])]
        linarith [hcbound.2]
      have : |φ τ - φ τ1| = |φ' c| * (τ - τ1) := by
        rw [← hmul, abs_mul, abs_of_pos (sub_pos.mpr hτ1)]
      rw [this]
      exact mul_le_mul_of_nonneg_right hφ'abs (sub_pos.mpr hτ1).le
    have hsum : |φ τ| ≤ |φ τ1| + |φ τ - φ τ1| := by
      have := abs_add_le (φ τ1) (φ τ - φ τ1)
      simpa [add_sub_cancel] using this
    have hspan : τ - τ1 ≤ I.Tstar - τ1 := by linarith
    have htail : |φ τ - φ τ1| ≤ (3 / 2) * (I.Tstar - τ1) :=
      le_trans habs (mul_le_mul_of_nonneg_left hspan (by norm_num : (0 : ℝ) ≤ 3 / 2))
    have : |φ τ| ≤ |φ τ1| + (3 / 2) * (I.Tstar - τ1) := by linarith [hsum, htail]
    simpa [B0] using this
  refine ⟨B0, τ1, hτ1a, hτ1T, ?_⟩
  intro τ hτ1 hτT
  have hcoeff := two_M_eq_inv_two_kappa I.M_pos
  have : φ τ = I.tCoord τ + (1 / (2 * surfaceGravity I.M)) * Real.log (I.Tstar - τ) := by
    simp [φ, s, hcoeff]
  rw [← this]
  exact hnear τ hτ1 hτT

/-- Proper distance from the horizon in the near-horizon chart, `ρ = 2 √(2M(r − 2M))`.
External time is `t = −(1/κ) log ρ + O(1)` with the same `κ`. -/
theorem coordinateTime_properDistance_bigO :
    ∃ B τ1, I.a < τ1 ∧ τ1 < I.Tstar ∧
      ∀ τ, τ1 < τ → τ < I.Tstar →
        |I.tCoord τ + (1 / surfaceGravity I.M) *
          Real.log (2 * Real.sqrt (2 * I.M * (I.r τ - 2 * I.M)))| ≤ B := by
  obtain ⟨B, τ1, hτ1a, hτ1T, hB⟩ := I.coordinateTime_properTime_bigO
  obtain ⟨τ0, hτ0a, hτ0T, hτ0⟩ := I.eventually_below_eight
  set τ2 : ℝ := max τ0 τ1
  have hτ2a : I.a < τ2 := lt_max_of_lt_left hτ0a
  have hτ2T : τ2 < I.Tstar := max_lt hτ0T hτ1T
  set κ : ℝ := surfaceGravity I.M
  have hκ : κ = 1 / (4 * I.M) := rfl
  let C : ℝ := 4 * I.M * Real.log 2 + 2 * I.M * |Real.log (2 * I.M)| + 2 * I.M * Real.log 2
  refine ⟨B + C, τ2, hτ2a, hτ2T, ?_⟩
  intro τ hτ2 hτT
  have hτ1lt : τ1 < τ := lt_of_le_of_lt (le_max_right τ0 τ1) hτ2
  have hτ0lt : τ0 < τ := lt_of_le_of_lt (le_max_left τ0 τ1) hτ2
  have hτI : τ ∈ Ioo I.a I.Tstar := ⟨lt_trans hτ2a hτ2, hτT⟩
  set s : ℝ := I.Tstar - τ
  set δ : ℝ := I.r τ - 2 * I.M
  have hspos : 0 < s := sub_pos.mpr hτT
  have hδpos : 0 < δ := by
    simpa [δ] using sub_pos.mpr (I.r_above τ hτI)
  have hgap := I.radius_gap_le hτI
  have hhalf := I.radius_gap_ge_half hτ0 hτ0lt hτT (lt_trans hτ2a hτ2)
  have hs_le_δ : s / 2 ≤ δ := by simpa [s, δ] using hhalf
  have hδ_le_s : δ ≤ s := by simpa [s, δ] using hgap
  have hratio_lo : (1 : ℝ) / 2 ≤ δ / s := by
    rw [le_div_iff₀ hspos]
    convert hs_le_δ using 1
    ring
  have hratio_hi : δ / s ≤ 1 := by
    rwa [div_le_one hspos]
  set ρ : ℝ := 2 * Real.sqrt (2 * I.M * δ)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hprod : 0 < 2 * I.M * δ := mul_pos (mul_pos htwo I.M_pos) hδpos
  have hρeq : ρ = 2 * Real.sqrt (2 * I.M * δ) := rfl
  have hlogρ : Real.log ρ = Real.log 2 + (1 / 2) * Real.log (2 * I.M * δ) := by
    have hsqrt : 0 < Real.sqrt (2 * I.M * δ) := Real.sqrt_pos.mpr hprod
    rw [hρeq, Real.log_mul htwo.ne' hsqrt.ne', Real.log_sqrt hprod.le]
    ring
  have hlogδ : Real.log (2 * I.M * δ) = Real.log (2 * I.M) + Real.log δ :=
    Real.log_mul (mul_pos htwo I.M_pos).ne' hδpos.ne'
  have hscale : (1 / κ) * Real.log ρ =
      4 * I.M * Real.log 2 + 2 * I.M * Real.log (2 * I.M) + 2 * I.M * Real.log δ := by
    rw [hκ, hlogρ, hlogδ]
    field_simp
    ring
  have hdiv : Real.log δ = Real.log s + Real.log (δ / s) := by
    rw [Real.log_div hδpos.ne' hspos.ne']
    ring
  have hsplit : I.tCoord τ + (1 / κ) * Real.log ρ =
      (I.tCoord τ + (2 * I.M) * Real.log s) +
        (4 * I.M * Real.log 2 + 2 * I.M * Real.log (2 * I.M)) +
        2 * I.M * Real.log (δ / s) := by
    rw [hscale, hdiv]
    ring
  have hlogbound : |Real.log (δ / s)| ≤ Real.log 2 := by
    have hpos : 0 < δ / s := div_pos hδpos hspos
    have hlo : Real.log ((1 : ℝ) / 2) ≤ Real.log (δ / s) :=
      Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hratio_lo
    have hhi : Real.log (δ / s) ≤ Real.log 1 := Real.log_le_log hpos hratio_hi
    rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at hlo
    rw [Real.log_one] at hhi
    rw [abs_le]
    constructor
    · exact hlo
    · exact hhi.trans (Real.log_nonneg (by norm_num))
  have htime : |I.tCoord τ + (2 * I.M) * Real.log s| ≤ B := by
    have hrewrite : I.tCoord τ + (2 * I.M) * Real.log s =
        I.tCoord τ + (1 / (2 * surfaceGravity I.M)) * Real.log (I.Tstar - τ) := by
      rw [← two_M_eq_inv_two_kappa I.M_pos]
    rw [hrewrite]
    exact hB τ hτ1lt hτT
  have hconst : |4 * I.M * Real.log 2 + 2 * I.M * Real.log (2 * I.M)| ≤
      4 * I.M * Real.log 2 + 2 * I.M * |Real.log (2 * I.M)| := by
    refine (abs_add_le _ _).trans ?_
    have h4 : 0 ≤ 4 * I.M * Real.log 2 :=
      mul_nonneg (mul_nonneg (by norm_num) I.M_pos.le) (Real.log_nonneg (by norm_num))
    rw [abs_of_nonneg h4, abs_mul, abs_of_pos (mul_pos htwo I.M_pos)]
  have hlast : |2 * I.M * Real.log (δ / s)| ≤ 2 * I.M * Real.log 2 := by
    rw [abs_mul, abs_of_pos (mul_pos htwo I.M_pos)]
    exact mul_le_mul_of_nonneg_left hlogbound (mul_pos htwo I.M_pos).le
  have hsum : |I.tCoord τ + (1 / κ) * Real.log ρ| ≤
      |I.tCoord τ + (2 * I.M) * Real.log s| +
        |4 * I.M * Real.log 2 + 2 * I.M * Real.log (2 * I.M)| +
        |2 * I.M * Real.log (δ / s)| := by
    rw [hsplit]
    have h2 := abs_add_le (I.tCoord τ + (2 * I.M) * Real.log s)
      (4 * I.M * Real.log 2 + 2 * I.M * Real.log (2 * I.M))
    have h3 := abs_add_le
      (I.tCoord τ + (2 * I.M) * Real.log s +
        (4 * I.M * Real.log 2 + 2 * I.M * Real.log (2 * I.M)))
      (2 * I.M * Real.log (δ / s))
    exact h3.trans (add_le_add_left h2 _)
  have hgoal : I.tCoord τ + (1 / surfaceGravity I.M) *
      Real.log (2 * Real.sqrt (2 * I.M * (I.r τ - 2 * I.M))) =
      I.tCoord τ + (1 / κ) * Real.log ρ := by
    simp [κ, ρ, δ]
  rw [hgoal]
  have hle : |I.tCoord τ + (1 / κ) * Real.log ρ| ≤
      B + (4 * I.M * Real.log 2 + 2 * I.M * |Real.log (2 * I.M)| + 2 * I.M * Real.log 2) := by
    linarith [hsum, htime, hconst, hlast]
  have hCeq : 4 * I.M * Real.log 2 + 2 * I.M * |Real.log (2 * I.M)| + 2 * I.M * Real.log 2 = C := by
    simp [C]
  linarith [hle, hCeq]

end RadialInfall

end

end Unification.MetatimeClock

#print axioms Unification.MetatimeClock.clockChange_hasDerivAt
#print axioms Unification.MetatimeClock.clockIntegral_tendsto_atTop_iff
#print axioms Unification.MetatimeClock.count_within_one_of_fullRate
#print axioms Unification.MetatimeClock.continuum_within_one_write
#print axioms Unification.MetatimeClock.counting_tracks_demand
#print axioms Unification.MetatimeClock.powerClock_tendsto_atTop_iff
#print axioms Unification.MetatimeClock.gigaKohn_clock
#print axioms Unification.MetatimeClock.gigaKohn_is_exponent_one
#print axioms Unification.MetatimeClock.blowupDemand_clock_diverges
#print axioms Unification.MetatimeClock.RadialInfall.coordinateTime_properTime_bigO
#print axioms Unification.MetatimeClock.RadialInfall.coordinateTime_properDistance_bigO
#print axioms Unification.MetatimeClock.jacobson_unruh_of_surfaceGravity
#print axioms Unification.MetatimeClock.schwarzschild_unruh_temperature
