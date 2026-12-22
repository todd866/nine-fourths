import Unification.OscillatorNavierStokes.ChannelCount
import Unification.EmergentNavierStokes

/-!
# The registration clock of the bath model

`EmergentNavierStokes.navierStokes_emergent_global` shows that a Navier–Stokes flow obeying Leray's
lower bound is global in registered time, *given* the Premise P clock `w = κ (L ‖u‖/ν)³ + w₀`. This
module replaces Premise P by a clock read off the oscillator bath model.

The bath model gives every wavevector `k` its own registration channel, a bath that drains the mode
at the leak rate `γₖ = ν |k|²` and does not return what it takes (`PrimeArrow`). The *channel clock*
(`ChannelCount.channelClock`) is the least total leak rate of a finite set of channels that
registers a fraction `θ` of the state's coherent ℓ¹ readout. It is not continuous in the state, so
the emergent-time theorem uses a continuous lower envelope: the *channel floor*, the
Cauchy–Schwarz and lattice-packing lower bound of `ChannelCount.channelClock_ge`, written as a
function of a continuous readout functional `P` and an energy bound `E₀`.

## What is proved

* `channelFloor_le_channelClock`: the floor is at most the channel clock.
* `channelFloor_ge_leray`: under a Leray-type bound `P ≥ A (T★ − t)^{-1/2}`, the floor is at least
  `K (T★ − t)^{-5/3} − 5ν` with `K = ν ((θ A)² / E₀)^{5/3} / 50 > 0`.
* `integral_tendsto_of_ge_power`: any rate bounded below by `K (T★ − t)^{-5/3} − C` has divergent
  registered time.
* `bath_channel_clock_global` (**capstone**): a clocked solution on any normed state space, with a
  summable nonnegative mode profile, a continuous readout `P` that is at most its ℓ¹ readout, every
  finite mode-energy sum at most `E₀`, and a Leray-type lower bound on `P`. Then the channel
  minorant clock `channelFloor + w₀` lies below the channel clock plus `w₀` and grows at least like
  `(T★ − t)^{-5/3}`. Its registered time diverges. Every interval-integrable clock rate at least the
  channel clock plus `w₀` also has divergent registered time. The flow is global in registered time:
  `v = u ∘ σ` solves `dv/dτ = F(v) / w(v)` for every `τ > 0`, with `σ` a strictly increasing map of
  `[0, ∞)` onto `[0, T★)`. Premise P is not assumed.
* `navierStokes_channel_global`: the same with the readout `P = ‖·‖`, as in
  `navierStokes_emergent_global`. The ℓ¹ bound `‖u‖ ≤ Σₖ |ûₖ|` is a hypothesis.
* `channelFloor_ge_premise`: once the peak is large enough, the channel floor exceeds the Premise P
  rate `κ (L U/ν)³`. The floor grows like `U^{10/3}`; Premise P grows like `U³`.

## What is assumed

* The identification "a tick is a bath channel firing, weighted by its leak rate, and the channels
  that fire are those needed to register the coherent readout to relative precision θ". This is the
  ontological input, and it is a premise. `ChannelCount.galerkin_thresholdClock_le` shows that the
  precision must be relative: with a fixed energy threshold the clock is an energy-cost clock and
  converges (`EnergyClock`).
* Leray's lower bound, the ℓ¹ readout bound and the energy bound enter as hypotheses on the path.
  `ChannelCount.galerkin_channel_energy_le` derives the energy bound from conservation in every
  Galerkin truncation. In a fixed truncation the channel clock is bounded
  (`ChannelCount.galerkin_channelClock_le`), so the divergence belongs to the continuum limit, where
  the number of channels is unbounded.
-/

noncomputable section

namespace Unification.OscillatorNavierStokes

open Set Filter MeasureTheory intervalIntegral Unification.Triads Unification.EmergentNavierStokes
open scoped Topology

/-! ## The channel floor -/

/-- The channel floor `ν · max(0, ((θ p⁺)² / E₀)^{5/3} / 50 − 5)` at readout value `p`. -/
def channelFloor (ν θ E₀ p : ℝ) : ℝ :=
  ν * max 0 (((θ * max p 0) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 - 5)

theorem continuous_channelFloor (ν θ E₀ : ℝ) : Continuous (channelFloor ν θ E₀) := by
  have h0 : Continuous fun p : ℝ => (θ * max p 0) ^ 2 / E₀ :=
    ((continuous_const.mul (continuous_id.max continuous_const)).pow 2).div_const _
  have h1 : Continuous fun p : ℝ => ((θ * max p 0) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 - 5 :=
    ((h0.rpow_const fun _ => Or.inr (by norm_num)).div_const _).sub continuous_const
  have h2 : Continuous fun p : ℝ =>
      max (0 : ℝ) (((θ * max p 0) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 - 5) :=
    continuous_const.max h1
  exact continuous_const.mul h2

theorem channelFloor_nonneg {ν : ℝ} (hν : 0 ≤ ν) (θ E₀ p : ℝ) : 0 ≤ channelFloor ν θ E₀ p :=
  mul_nonneg hν (le_max_left _ _)

/-- **The floor is below the channel clock.** Under the hypotheses of `channelClock_ge`. -/
theorem channelFloor_le_channelClock {ν θ P E₀ : ℝ} (hν : 0 ≤ ν) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {a : WaveVec → ℝ} (ha : ∀ k, 0 ≤ a k) (hs : Summable a) (hP0 : 0 ≤ P)
    (hP : P ≤ readout a) (hE0 : 0 < E₀) (hE : ∀ S : Finset WaveVec, ∑ k ∈ S, a k ^ 2 ≤ E₀) :
    channelFloor ν θ E₀ P ≤ channelClock ν θ a := by
  rw [channelFloor]
  rw [max_eq_left hP0, mul_max_of_nonneg _ _ hν, mul_zero]
  exact max_le (channelClock_nonneg hν θ a) (channelClock_ge hν hθ0 hθ1 ha hs hP0 hP hE0 hE)

theorem rpow_neg_half_sq {g : ℝ} (hg : 0 ≤ g) : (g ^ (-(1 / 2 : ℝ))) ^ 2 = g ^ (-1 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hg]
  norm_num

theorem rpow_neg_one_rpow {g : ℝ} (hg : 0 ≤ g) :
    (g ^ (-1 : ℝ)) ^ (5 / 3 : ℝ) = g ^ (-(5 / 3 : ℝ)) := by
  rw [← Real.rpow_mul hg]
  norm_num

/-- **The floor under a Leray-type bound.** If `p ≥ A (T★ − t)^{-1/2}` with `t < T★`, the channel
floor is at least `ν ((θ A)² / E₀)^{5/3} / 50 · (T★ − t)^{-5/3} − 5ν`. -/
theorem channelFloor_ge_leray {ν θ E₀ A Tstar t p : ℝ} (hν : 0 ≤ ν) (hθ : 0 < θ) (hE0 : 0 < E₀)
    (hA : 0 < A) (ht : t < Tstar) (hp : A * (Tstar - t) ^ (-(1 / 2 : ℝ)) ≤ p) :
    ν * ((θ * A) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 * (Tstar - t) ^ (-(5 / 3 : ℝ)) - 5 * ν ≤
      channelFloor ν θ E₀ p := by
  set g := Tstar - t
  have hg : 0 < g := sub_pos.2 ht
  have hlow : 0 < A * g ^ (-(1 / 2 : ℝ)) := mul_pos hA (Real.rpow_pos_of_pos hg _)
  have hp0 : 0 ≤ p := hlow.le.trans hp
  have h1 : (θ * A) ^ 2 / E₀ * g ^ (-1 : ℝ) ≤ (θ * max p 0) ^ 2 / E₀ := by
    rw [max_eq_left hp0]
    have hsq : (θ * (A * g ^ (-(1 / 2 : ℝ)))) ^ 2 ≤ (θ * p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hp hθ.le) 2
    have heq : (θ * A) ^ 2 / E₀ * g ^ (-1 : ℝ) = (θ * (A * g ^ (-(1 / 2 : ℝ)))) ^ 2 / E₀ := by
      rw [mul_pow θ (A * _), mul_pow A, rpow_neg_half_sq hg.le]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hsq hE0.le
  have h2 : ((θ * A) ^ 2 / E₀ * g ^ (-1 : ℝ)) ^ (5 / 3 : ℝ) =
      ((θ * A) ^ 2 / E₀) ^ (5 / 3 : ℝ) * g ^ (-(5 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hg.le _), rpow_neg_one_rpow hg.le]
  have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 5 / 3)
  rw [h2] at h3
  rw [channelFloor]
  have h4 : ((θ * A) ^ 2 / E₀) ^ (5 / 3 : ℝ) * g ^ (-(5 / 3 : ℝ)) / 50 - 5 ≤
      max 0 (((θ * max p 0) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 - 5) :=
    le_max_of_le_right (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 hν
  calc ν * ((θ * A) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 * g ^ (-(5 / 3 : ℝ)) - 5 * ν
      = ν * (((θ * A) ^ 2 / E₀) ^ (5 / 3 : ℝ) * g ^ (-(5 / 3 : ℝ)) / 50 - 5) := by ring
    _ ≤ _ := h5

/-! ## Divergence -/

/-- **A `(T★ − t)^{-5/3}` rate diverges.** If a rate `f`, continuous on `[0, T★)`, is at least
`K (T★ − t)^{-5/3} − C` there, with `K > 0` and `C ≥ 0`, then `∫₀ᵗ f → ∞` as `t → T★⁻`. -/
theorem integral_tendsto_of_ge_power {f : ℝ → ℝ} {Tstar K C : ℝ} (hT : 0 < Tstar) (hK : 0 < K)
    (hC : 0 ≤ C) (hf : ContinuousOn f (Ico 0 Tstar))
    (hlow : ∀ t ∈ Ico 0 Tstar, K * (Tstar - t) ^ (-(5 / 3 : ℝ)) - C ≤ f t) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, f s) (𝓝[<] Tstar) atTop := by
  have hpow : Tendsto (fun t => ∫ s in (0 : ℝ)..t, (Tstar - s) ^ (-(5 / 3 : ℝ)))
      (𝓝[<] Tstar) atTop :=
    (Unification.MetatimeBlowup.absorption_iff_exponent (by norm_num : (0 : ℝ) < 5 / 3) hT).2
      (by norm_num)
  refine tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-(C * Tstar)) (hpow.const_mul_atTop hK))
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have hsub : uIcc 0 t ⊆ Ico 0 Tstar := by
    rw [uIcc_of_le ht.1.le]
    exact fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hpc : ContinuousOn (fun s => (Tstar - s) ^ (-(5 / 3 : ℝ))) (uIcc 0 t) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs =>
      Or.inl (ne_of_gt (sub_pos.2 (hsub hs).2))
  have hI1 : IntervalIntegrable (fun s => K * (Tstar - s) ^ (-(5 / 3 : ℝ))) volume 0 t :=
    (continuousOn_const.mul hpc).intervalIntegrable
  have hI2 : IntervalIntegrable (fun s => K * (Tstar - s) ^ (-(5 / 3 : ℝ)) - C) volume 0 t :=
    hI1.sub intervalIntegrable_const
  have hmono : ∫ s in (0 : ℝ)..t, (K * (Tstar - s) ^ (-(5 / 3 : ℝ)) - C) ≤
      ∫ s in (0 : ℝ)..t, f s :=
    intervalIntegral.integral_mono_on ht.1.le hI2 ((hf.mono hsub).intervalIntegrable)
      fun s hs => hlow s (hsub (by rwa [uIcc_of_le ht.1.le]))
  rw [intervalIntegral.integral_sub hI1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero] at hmono
  have : t * C ≤ C * Tstar := by nlinarith [ht.2.le]
  linarith

/-! ## The capstone -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The channel minorant clock on a state space `E` with a continuous readout functional `P`:
`w(x) = channelFloor(P x) + w₀`. -/
def channelMinorantClock (P : E → ℝ) (hP : Continuous P) {ν w₀ : ℝ} (hν : 0 ≤ ν) (hw₀ : 0 < w₀)
    (θ E₀ : ℝ) : Clock E where
  w x := channelFloor ν θ E₀ (P x) + w₀
  w_cont := ((continuous_channelFloor ν θ E₀).comp hP).add continuous_const
  w_pos x := by
    have := channelFloor_nonneg hν θ E₀ (P x)
    linarith

/-- **CAPSTONE: a Leray-type blowup is global in the registered time of the bath channels.**

Let `S` solve `du/dt = F(u)` on `[0, T★)` in a normed space `E`. Along the path, let
`modes (u t) : WaveVec → ℝ` be a nonnegative summable mode profile (the amplitudes `|ûₖ|`), let the
continuous readout `P` be at most its ℓ¹ readout `Σₖ |ûₖ|`, let every finite mode-energy sum be at
most `E₀ > 0`, and let `P(u t) ≥ A (T★ − t)^{-1/2}`. Fix `ν > 0`, a relative precision
`θ ∈ (0, 1)` and a floor `w₀ > 0`, and let `c` be the channel minorant clock. Then:

1. `c` is below the channel clock plus `w₀`: `c.w (u t) ≤ channelClock ν θ (modes (u t)) + w₀`;
2. `c` grows at least like `(T★ − t)^{-5/3}`:
   `ν ((θ A)² / E₀)^{5/3} / 50 · (T★ − t)^{-5/3} − 5ν + w₀ ≤ c.w (u t)`;
3. the registered time of `c` diverges as `t → T★⁻`;
4. so does the registered time of every interval-integrable rate `w ≥ channelClock + w₀`;
5. the flow is global in the registered time of `c`: `σ 0 = 0`, `σ` is strictly increasing on
   `[0, ∞)`, maps `[0, ∞)` into and onto `[0, T★)`, and `v = u ∘ σ` solves
   `dv/dτ = F(v) / c.w(v)` at every `τ > 0`.

Premise P is not assumed. -/
theorem bath_channel_clock_global {F : E → E} (S : ClockedSolution F) (modes : E → WaveVec → ℝ)
    (P : E → ℝ) (hPc : Continuous P) {ν θ E₀ A w₀ : ℝ} (hν : 0 < ν) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hE0 : 0 < E₀) (hA : 0 < A) (hw₀ : 0 < w₀)
    (hnn : ∀ t ∈ Ico 0 S.T, ∀ k, 0 ≤ modes (S.u t) k)
    (hsum : ∀ t ∈ Ico 0 S.T, Summable (modes (S.u t)))
    (hread : ∀ t ∈ Ico 0 S.T, P (S.u t) ≤ readout (modes (S.u t)))
    (hen : ∀ t ∈ Ico 0 S.T, ∀ s : Finset WaveVec, ∑ k ∈ s, modes (S.u t) k ^ 2 ≤ E₀)
    (hLeray : ∀ t ∈ Ico 0 S.T, A * (S.T - t) ^ (-(1 / 2 : ℝ)) ≤ P (S.u t)) :
    let c : Clock E := channelMinorantClock P hPc hν.le hw₀ θ E₀
    (∀ t ∈ Ico 0 S.T, c.w (S.u t) ≤ channelClock ν θ (modes (S.u t)) + w₀) ∧
    (∀ t ∈ Ico 0 S.T, ν * ((θ * A) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 * (S.T - t) ^ (-(5 / 3 : ℝ)) -
      5 * ν + w₀ ≤ c.w (S.u t)) ∧
    Tendsto (regTime S c) (𝓝[<] S.T) atTop ∧
    (∀ w : ℝ → ℝ, (∀ t ∈ Ico 0 S.T, IntervalIntegrable w volume 0 t) →
      (∀ t ∈ Ico 0 S.T, channelClock ν θ (modes (S.u t)) + w₀ ≤ w t) →
      Tendsto (fun t => ∫ s in (0 : ℝ)..t, w s) (𝓝[<] S.T) atTop) ∧
    sigma S c 0 = 0 ∧ StrictMonoOn (sigma S c) (Ici 0) ∧
    MapsTo (sigma S c) (Ici 0) (Ico 0 S.T) ∧ SurjOn (sigma S c) (Ici 0) (Ico 0 S.T) ∧
    ∀ τ > 0, HasDerivAt (S.u ∘ sigma S c)
      ((c.w ((S.u ∘ sigma S c) τ))⁻¹ • F ((S.u ∘ sigma S c) τ)) τ := by
  intro c
  have hP0 : ∀ t ∈ Ico 0 S.T, 0 ≤ P (S.u t) := fun t ht =>
    (mul_pos hA (Real.rpow_pos_of_pos (sub_pos.2 ht.2) _)).le.trans (hLeray t ht)
  have h1 : ∀ t ∈ Ico 0 S.T, c.w (S.u t) ≤ channelClock ν θ (modes (S.u t)) + w₀ := by
    intro t ht
    show channelFloor ν θ E₀ (P (S.u t)) + w₀ ≤ _
    have := channelFloor_le_channelClock hν.le hθ0 hθ1 (hnn t ht) (hsum t ht) (hP0 t ht)
      (hread t ht) hE0 (hen t ht)
    linarith
  have h2 : ∀ t ∈ Ico 0 S.T, ν * ((θ * A) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 *
      (S.T - t) ^ (-(5 / 3 : ℝ)) - 5 * ν + w₀ ≤ c.w (S.u t) := by
    intro t ht
    show _ ≤ channelFloor ν θ E₀ (P (S.u t)) + w₀
    have := channelFloor_ge_leray hν.le hθ0 hE0 hA ht.2 (hLeray t ht)
    linarith
  have hK : 0 < ν * ((θ * A) ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 := by positivity
  have h3 : Tendsto (regTime S c) (𝓝[<] S.T) atTop :=
    integral_tendsto_of_ge_power S.T_pos hK (by positivity : (0 : ℝ) ≤ 5 * ν)
      (rate_continuousOn S c) fun t ht => by linarith [h2 t ht]
  refine ⟨h1, h2, h3, ?_, emergent_global h3⟩
  intro w hwi hw
  refine tendsto_atTop_mono' _ ?_ h3
  filter_upwards [Ioo_mem_nhdsLT S.T_pos] with t ht
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Ico 0 S.T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  exact intervalIntegral.integral_mono_on ht.1.le
    (rate_intervalIntegrable S c le_rfl ht.1.le ht.2) (hwi t (Ioo_subset_Ico_self ht))
    fun s hs => (h1 s (hsub s hs)).trans (hw s (hsub s hs))

/-- **Navier–Stokes blowup is global in the registered time of the bath channels.** The capstone
with the readout `P = ‖·‖`, as in `navierStokes_emergent_global`: Leray's bound on `‖u(t)‖` and
the ℓ¹ bound `‖u(t)‖ ≤ Σₖ |ûₖ(t)|` replace Premise P by the channel clock. -/
theorem navierStokes_channel_global {F : E → E} (S : ClockedSolution F)
    (modes : E → WaveVec → ℝ) {ν θ E₀ A w₀ : ℝ} (hν : 0 < ν) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hE0 : 0 < E₀) (hA : 0 < A) (hw₀ : 0 < w₀)
    (hnn : ∀ t ∈ Ico 0 S.T, ∀ k, 0 ≤ modes (S.u t) k)
    (hsum : ∀ t ∈ Ico 0 S.T, Summable (modes (S.u t)))
    (hread : ∀ t ∈ Ico 0 S.T, ‖S.u t‖ ≤ readout (modes (S.u t)))
    (hen : ∀ t ∈ Ico 0 S.T, ∀ s : Finset WaveVec, ∑ k ∈ s, modes (S.u t) k ^ 2 ≤ E₀)
    (hLeray : ∀ t ∈ Ico 0 S.T, A * (S.T - t) ^ (-(1 / 2 : ℝ)) ≤ ‖S.u t‖) :
    let c : Clock E := channelMinorantClock (fun x => ‖x‖) continuous_norm hν.le hw₀ θ E₀
    (∀ t ∈ Ico 0 S.T, c.w (S.u t) ≤ channelClock ν θ (modes (S.u t)) + w₀) ∧
    Tendsto (regTime S c) (𝓝[<] S.T) atTop ∧
    sigma S c 0 = 0 ∧ StrictMonoOn (sigma S c) (Ici 0) ∧
    MapsTo (sigma S c) (Ici 0) (Ico 0 S.T) ∧ SurjOn (sigma S c) (Ici 0) (Ico 0 S.T) ∧
    ∀ τ > 0, HasDerivAt (S.u ∘ sigma S c)
      ((channelFloor ν θ E₀ ‖(S.u ∘ sigma S c) τ‖ + w₀)⁻¹ • F ((S.u ∘ sigma S c) τ)) τ := by
  intro c
  obtain ⟨h1, -, h3, -, h5⟩ := bath_channel_clock_global S modes (fun x => ‖x‖) continuous_norm
    hν hθ0 hθ1 hE0 hA hw₀ hnn hsum hread hen hLeray
  exact ⟨h1, h3, h5⟩

/-! ## Comparison with Premise P -/

theorem rpow_ten_thirds {U : ℝ} (hU : 0 ≤ U) :
    (U ^ 2) ^ (5 / 3 : ℝ) = U ^ 3 * U ^ (1 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hU, ← Real.rpow_natCast U 3,
    ← Real.rpow_add' hU (by norm_num)]
  norm_num

/-- **The channel floor dominates the Premise P rate at large peak.** Write
`c₀ = ν (θ² / E₀)^{5/3} / 50`, so that the floor at peak `U` is
`max(0, c₀ U^{10/3} − 5ν)`. If `c₀ U^{1/3} ≥ κ (L/ν)³ + 1` and `U³ ≥ 5ν`, then the Premise P rate
`κ (L U / ν)³` is at most the floor. The exponents are `10/3` against `3`. -/
theorem channelFloor_ge_premise {ν θ E₀ κ L U : ℝ} (hν : 0 ≤ ν) (hE0 : 0 < E₀) (hU : 0 ≤ U)
    (hlarge : κ * (L / ν) ^ 3 + 1 ≤ ν * (θ ^ 2 / E₀) ^ (5 / 3 : ℝ) / 50 * U ^ (1 / 3 : ℝ))
    (hcube : 5 * ν ≤ U ^ 3) :
    κ * (L * U / ν) ^ 3 ≤ channelFloor ν θ E₀ U := by
  have hX : ((θ * max U 0) ^ 2 / E₀) ^ (5 / 3 : ℝ) =
      (θ ^ 2 / E₀) ^ (5 / 3 : ℝ) * (U ^ 3 * U ^ (1 / 3 : ℝ)) := by
    rw [max_eq_left hU, show (θ * U) ^ 2 / E₀ = θ ^ 2 / E₀ * U ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), rpow_ten_thirds hU]
  have hU3 : 0 ≤ U ^ 3 := by positivity
  have hmain : κ * (L / ν) ^ 3 * U ^ 3 ≤
      ν * ((θ ^ 2 / E₀) ^ (5 / 3 : ℝ) * (U ^ 3 * U ^ (1 / 3 : ℝ)) / 50 - 5) := by
    have := mul_le_mul_of_nonneg_left hlarge hU3
    nlinarith
  rw [channelFloor]
  rw [hX, mul_max_of_nonneg _ _ hν, mul_zero]
  calc κ * (L * U / ν) ^ 3 = κ * (L / ν) ^ 3 * U ^ 3 := by ring
    _ ≤ _ := hmain.trans (le_max_right _ _)

#print axioms continuous_channelFloor
#print axioms channelFloor_nonneg
#print axioms channelFloor_le_channelClock
#print axioms rpow_neg_half_sq
#print axioms rpow_neg_one_rpow
#print axioms channelFloor_ge_leray
#print axioms integral_tendsto_of_ge_power
#print axioms bath_channel_clock_global
#print axioms navierStokes_channel_global
#print axioms rpow_ten_thirds
#print axioms channelFloor_ge_premise

end Unification.OscillatorNavierStokes
