import Unification.RegistrationHeat.HotSide
import Unification.RegistrationHeat.HorizonForced
import Unification.RegistrationHeat.RelEntConvex
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# How entangled is a link? The window, the grain and the three counts

Section AO of `docs/REGISTRATION_HEAT.md`. The Schmidt weight written `λ` in the docs is `s`
here (`λ` is a Lean keyword). Rung: finite cuts (one qubit link end; AH's whole-link
ball; finitely many balls). Standard results appear as labelled COMPARISON.

Section AL found that a ball whose matter is on the hot side and whose signal moves `K` whole links
exists exactly when the first-fold ball holds `≥ K E` quanta `ε₀`, `E` the entanglement of one link
(`HotSide.window_quanta`). Section Z fixes only the ratio `a/E = 4ħG`. This file works out where
the conflict sits once `E` is free.

**§1. The window in terms of `E`.** The window is open exactly when `E ≤ qV(ℓ₁)/(K ε₀)`
(`window_iff_le`); so for every density, `ε₀` and target accuracy there is `E₀ > 0` with every
`E ≤ E₀` meeting it (`weak_links_accuracy`), and in terms of the Schmidt weight `s` of a qubit link,
every `s ≤ s₀` (`window_weak_lambda`). With `a = 4ħG E` the links per unit area are
`1/(4ħG E)`, per Planck area `ħG` exactly `1/(4E)` (`links_per_planck_area`).

**§2. A weak link and the three counts.** A qubit link in the pure state with Schmidt weights
`(1 − s, s)` has crossing end `weakEnd s`, which is the cut state at `βω = ln((1 − s)/s)` of a
two-level end (`weakEnd`, `prob_weak`): a weak link's end is a folded state, unfolded exactly at
`s = ½` (`weakEnd_half`, `info_weak_eq_zero_iff`); its held end can gain entropy up to that
information (`weak_end_room`), so AH's `links_only_lost` rests on the maximally mixed start. Per crossing: cut entropy `h(s)`
(`entropy_weak`), forced count `ln 2`, information `ln 2 − h(s)` (`info_weak`), lost capacity at the
cut's `β` `βs + ln(1 + e^{−β})` (`capacity_weak`), gap `D(σ_s ‖ ρ_β) = βs + ln(1 + e^{−β}) − h(s)`
(`gap_weak`). As `s → 0`, forced/entropy and capacity/entropy at every fixed `β` go to infinity
(`forced_ratio_tendsto`, `capacity_ratio_tendsto`); only the capacity measured by the link end's
own state stays equal to the entropy (`capacity_weak_own`). Newton's constants of the two routes,
one area per link: `G_capacity/G_entropy = S(σ)/⟨K_β⟩_σ = S/(S + D(σ ‖ ρ_β))`
(`newtonG_ratio`, `newtonG_ratio_eq_one_iff`), for the weak link `h(s)/(βs + ln(1 + e^{−β}))`
(`newtonG_ratio_weak`), at the unfolded reference `h(s)/ln 2` (`newtonG_ratio_unfolded`).

**§3. The two readings.** Branch "maximally entangled" (`E = ln n`): in `d = 4` the window is
`ε₀⁴ ≤ 125 q ħ³/(6π² K ln n)` (`window_four_eps`, `window_max_entangled`), smaller for larger `n`
(`window_antitone`). Branch "weak": the window opens (§1), and a weak link holds information
`I = ln 2 − h(s)` with locked energy `½ − s` level spacings, `I = β_s (½ − s) − D(ρ₀ ‖ σ_s)`
(`locked_weak`, `info_weak_locked`).

**§4. The rate reading.** Below one link the whole signal is remainder (`sub_link_all_remainder`).
Over finitely many balls with weights `p_i` the whole-link equation averages to
`E k̄ = Q̄ − D̄` (`mean_equation`), and `D̄ ≥ E · Σ p_i fract(Q_i/E)` (`mean_remainder_ge_fract`): if
every ball's signal is below one link, `D̄ = Q̄` and `k̄ = 0` (`mean_sub_link`); `D̄ = 0` exactly
when every ball of positive weight has signal a whole multiple of `E` (`mean_remainder_eq_zero_iff`).
The mean state's remainder is at most the mean remainder (`mean_state_remainder_le`, joint
convexity). A lump moving `k` links on the hot side holds at least `k E` quanta (`lump_quanta`).

Named hypotheses used (none new): `ModularIsBoost` (field of `gibbsBoost`), `SectorIsArea`,
`LinkDeficit`, `BallModularEnergy` (AH), only in §1's capstone and §4's ball statement.
-/

namespace Unification.RegistrationCore.WeakLinks

open MeasurementAsErasure Matrix Filter Topology
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.RegistrationCore.FoldThermo
open Unification.RegistrationCore.UnboundedModes
open Unification.RegistrationCore.HotSide
open Unification.EntanglementEquilibrium

set_option linter.unusedSectionVars false

noncomputable section

/-! ## §1. The window in terms of `E` -/

section Window

/-- **THEOREM** (the window with `E` free). A ball with its matter on the hot side whose signal
moves at least `K` whole links of entanglement `E` exists exactly when
`E ≤ q V(ℓ₁)/(K ε₀)`. -/
theorem window_iff_le {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q E K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀)
    (hq : 0 < q) (hE : 0 < E) (hK : 0 < K) :
    (∃ ℓ > 0, K ≤ signal d ℓ ħ q / E ∧ ballBeta d ℓ ε₀ ħ ≤ 1) ↔
      E ≤ q * ballVol d (foldRadius d ε₀ ħ) / ε₀ / K := by
  rw [window_quanta hd hħ hε hq hE, le_div_iff₀ hK, mul_comm]

/-- The largest link entanglement for which the window is open. -/
def maxLinkEnt (d : ℕ) (ħ ε₀ q K : ℝ) : ℝ := q * ballVol d (foldRadius d ε₀ ħ) / ε₀ / K

theorem maxLinkEnt_pos {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀)
    (hq : 0 < q) (hK : 0 < K) : 0 < maxLinkEnt d ħ ε₀ q K := by
  have hR : 0 < foldRadius d ε₀ ħ := by unfold foldRadius; have := Real.pi_pos; positivity
  have := ballVol_pos hd hR
  unfold maxLinkEnt; positivity

/-- **THEOREM** (step 1: weak links open the window). For every matter density `q > 0`, unit
`ε₀ > 0` and `K > 0` there is `E₀ > 0` such that for every link entanglement `0 < E ≤ E₀` a ball
with its matter on the hot side moves at least `K` whole links. -/
theorem window_weak {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀) (hq : 0 < q)
    (hK : 0 < K) :
    ∃ E₀ > 0, ∀ E, 0 < E → E ≤ E₀ →
      ∃ ℓ > 0, K ≤ signal d ℓ ħ q / E ∧ ballBeta d ℓ ε₀ ħ ≤ 1 :=
  ⟨_, maxLinkEnt_pos hd hħ hε hq hK, fun _ hE hle =>
    (window_iff_le hd hħ hε hq hE hK).2 hle⟩

/-- **THEOREM** (step 1, capstone with a target accuracy). For every `q, ε₀ > 0` and every accuracy
`δ > 0` there is `E₀ > 0` such that for every link entanglement `0 < E ≤ E₀` there are a ball
`ℓ` with its matter on the hot side (`β(ℓ) ≤ 1`), a qubit prime cut `S`, a number of links `k` and
a matter state `σ` that moves exactly the ball's signal `Q(ℓ)`, takes exactly `E k` of
entanglement, and has rounding plus remainder `E/Q + D/Q ≤ δ`, `D = Q − E k`. With
`HotSide.einstein_relative` (under `SectorIsArea`, `LinkDeficit a`, `BallModularEnergy`) the
relative error of Einstein's time–time equation in that ball is then at most `δ`. -/
theorem weak_links_accuracy {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q δ : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀)
    (hq : 0 < q) (hδ : 0 < δ) :
    ∃ E₀ > 0, ∀ E, 0 < E → E ≤ E₀ →
      ∃ ℓ > 0, ballBeta d ℓ ε₀ ħ ≤ 1 ∧
        ∃ (S : Finset Nat.Primes) (k : ℕ) (σ : DensityMatrix (Config S 1)),
          ballBeta d ℓ ε₀ ħ *
              (energy (cutEnergy S 1) σ - meanE (cutEnergy S 1) (ballBeta d ℓ ε₀ ħ)) =
            signal d ℓ ħ q ∧
          vonNeumannEntropy σ - vonNeumannEntropy (gibbs (cutEnergy S 1) (ballBeta d ℓ ε₀ ħ)) =
            E * k ∧
          quantumRelEnt σ (gibbs (cutEnergy S 1) (ballBeta d ℓ ε₀ ħ)) =
            signal d ℓ ħ q - E * k ∧
          E / signal d ℓ ħ q + (signal d ℓ ħ q - E * k) / signal d ℓ ħ q ≤ δ := by
  set K : ℝ := 4 / δ
  have hK : 0 < K := by positivity
  set r : ℝ := min (δ / 2) 1
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrδ : r ≤ δ / 2 := min_le_left _ _
  refine ⟨_, maxLinkEnt_pos hd hħ hε hq hK, fun E hE hle => ?_⟩
  have hwin : K ≤ signal d (foldRadius d ε₀ ħ) ħ q / E := by
    have h := (window_iff_le hd hħ hε hq hE hK).2 hle
    obtain ⟨ℓ, hℓ, hKℓ, hβ⟩ := h
    exact (window hd hħ hε hq hE).1 ⟨ℓ, hℓ, hKℓ, hβ⟩
  obtain ⟨ℓ, hℓ, hβ, hKℓ, S, k, σ, h1, h2, h3, h4⟩ :=
    small_ball_hot_side hd hħ hε hq hE hK hr0 hr1 hwin
  refine ⟨ℓ, hℓ, hβ, S, k, σ, h1, h2, h3, ?_⟩
  have hQ : 0 < signal d ℓ ħ q := by
    have := areaDeficitCoefficient_pos hd hℓ; have := Real.pi_pos
    unfold signal; positivity
  have hEQ : E / signal d ℓ ħ q ≤ δ / 4 := by
    rw [le_div_iff₀ hE] at hKℓ
    rw [div_le_iff₀ hQ]
    have : K * E = 4 / δ * E := rfl
    have h' : 4 / δ * E ≤ signal d ℓ ħ q := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h'
    nlinarith
  have hDQ : (signal d ℓ ħ q - E * k) / signal d ℓ ħ q ≤ r + 1 / K := by
    rw [div_le_iff₀ hQ]; exact h4
  have hK' : 1 / K = δ / 4 := by simp only [K]; field_simp
  linarith

/-- **THEOREM** (step 1 in the Schmidt weight). For every `q, ε₀, K > 0` there is `0 < s₀ ≤ ½`
such that every qubit link with Schmidt weights `(1 − s, s)`, `0 < s ≤ s₀`, has entanglement
`h(s) > 0` small enough for the window: a ball with its matter on the hot side moves at least `K`
such links. -/
theorem window_weak_lambda {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀)
    (hq : 0 < q) (hK : 0 < K) :
    ∃ s₀ > 0, s₀ ≤ 1 / 2 ∧ ∀ s, 0 < s → s ≤ s₀ →
      0 < Real.binEntropy s ∧
        ∃ ℓ > 0, K ≤ signal d ℓ ħ q / Real.binEntropy s ∧ ballBeta d ℓ ε₀ ħ ≤ 1 := by
  have hE₀ := maxLinkEnt_pos hd hħ hε hq hK
  have hc : ContinuousAt Real.binEntropy 0 := Real.binEntropy_continuous.continuousAt
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 hc _ hE₀
  refine ⟨min (η / 2) (1 / 2), lt_min (by positivity) (by norm_num), min_le_right _ _,
    fun s hs hle => ?_⟩
  have hs1 : s < 1 := by linarith [min_le_right (η / 2) (1 / 2)]
  have hpos := Real.binEntropy_pos hs hs1
  refine ⟨hpos, (window_iff_le hd hħ hε hq hpos hK).2 ?_⟩
  have hdist : dist s 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    linarith [min_le_left (η / 2) (1 / 2)]
  have := hball hdist
  rw [Real.binEntropy_zero, Real.dist_eq, sub_zero, abs_of_pos hpos] at this
  exact this.le

/-- **THEOREM** (the grain). With `a = 4ħG E` (section Z: `G = a/(4ħE)`) the links per unit area
are `1/(4ħG E)`, and per Planck area `ħG` (`c = 1`) exactly `1/(4E)`. -/
theorem links_per_planck_area {ħ G E : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hE : 0 < E) :
    Unification.Jacobson.newtonG ħ (E / (4 * ħ * G * E)) = G ∧
      1 / (4 * ħ * G * E) * (ħ * G) = 1 / (4 * E) := by
  unfold Unification.Jacobson.newtonG
  constructor <;> field_simp

end Window

/-! ## §2. A weak link and the three counts -/

section WeakLink

/-- A two-level link end with level spacing one: energies `0` and `1`. -/
def linkE : Fin 2 → ℝ := ![0, 1]

/-- The inverse temperature (in units of the level spacing) at which the two-level end has
weights `(1 − s, s)`: `β_s = ln((1 − s)/s)`. -/
def foldBeta (s : ℝ) : ℝ := Real.log ((1 - s) / s)

/-- The crossing end of a qubit link in the pure state with Schmidt weights `(1 − s, s)`: the
diagonal state `diag(1 − s, s)`, which is the two-level cut state at `β_s`. -/
def weakEnd (s : ℝ) : DensityMatrix (Fin 2) := gibbs linkE (foldBeta s)

theorem partition_linkE (β : ℝ) : partition linkE β = 1 + Real.exp (-β) := by
  simp [partition, weight, linkE, Fin.sum_univ_two]

theorem meanE_linkE (β : ℝ) : meanE linkE β = Real.exp (-β) / (1 + Real.exp (-β)) := by
  simp [meanE, prob, weight, partition, linkE, Fin.sum_univ_two]

theorem exp_neg_foldBeta {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Real.exp (-foldBeta s) = s / (1 - s) := by
  have h : 0 < (1 - s) / s := div_pos (by linarith) h0
  rw [foldBeta, Real.exp_neg, Real.exp_log h, inv_div]

/-- **THEOREM** (the weak end's weights). For `0 < s < 1` the state `weakEnd s` has weight `s` on
the upper level and `1 − s` on the lower. -/
theorem prob_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    prob linkE (foldBeta s) 1 = s ∧ prob linkE (foldBeta s) 0 = 1 - s := by
  have hZ := partition_linkE (foldBeta s)
  rw [exp_neg_foldBeta h0 h1] at hZ
  have h1' : (1 - s) ≠ 0 := by linarith
  constructor
  · rw [prob, hZ, weight]
    simp only [linkE, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    rw [exp_neg_foldBeta h0 h1]; field_simp; ring
  · rw [prob, hZ, weight]
    simp only [linkE, Matrix.cons_val_zero, mul_zero, Real.exp_zero]
    field_simp; ring

/-- The weak end's mean energy is `s` level spacings. -/
theorem meanE_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : meanE linkE (foldBeta s) = s := by
  rw [meanE_linkE, exp_neg_foldBeta h0 h1]
  have : (1 - s) ≠ 0 := by linarith
  field_simp; ring

theorem partition_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    partition linkE (foldBeta s) = 1 / (1 - s) := by
  rw [partition_linkE, exp_neg_foldBeta h0 h1]
  have : (1 - s) ≠ 0 := by linarith
  field_simp; ring

/-- **THEOREM** (the cut's entropy per crossing). `S(σ_s) = h(s) = −s ln s − (1 − s) ln(1 − s)`:
the entanglement of the link. -/
theorem entropy_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    vonNeumannEntropy (weakEnd s) = Real.binEntropy s := by
  rw [weakEnd, entropy_gibbs, meanE_weak h0 h1, partition_weak h0 h1, foldBeta,
    Real.binEntropy]
  have h1' : 0 < 1 - s := by linarith
  rw [Real.log_div h1'.ne' h0.ne', Real.log_div one_ne_zero h1'.ne', Real.log_inv,
    Real.log_inv, Real.log_one]
  ring

/-- **THEOREM** (the maximally entangled link is the unfolded end). `β_{1/2} = 0`, so
`weakEnd (1/2)` is the unfolded state. -/
theorem weakEnd_half : weakEnd (1 / 2) = unfolded linkE := by
  rw [weakEnd, foldBeta]; norm_num

/-- **THEOREM** (information per crossing). `I(σ_s) = ln 2 − h(s)`: the forced count `ln 2` less
the entanglement (AG's `forced_eq_entropy_add_info'`). -/
theorem info_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    info linkE (weakEnd s) = Real.log 2 - Real.binEntropy s := by
  have h := HorizonForced.forced_eq_entropy_add_info' linkE (weakEnd s)
  rw [entropy_weak h0 h1, Fintype.card_fin] at h
  push_cast at h
  linarith

theorem linkE_nonconst : ¬ ∀ c d : Fin 2, linkE c = linkE d := by
  intro h; have := h 0 1; simp [linkE] at this

/-- **THEOREM** (a weak link is folded). For `0 < s < 1`, the information of the link end is zero
exactly when `s = ½`: every weak link holds information. -/
theorem info_weak_eq_zero_iff {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    info linkE (weakEnd s) = 0 ↔ s = 1 / 2 := by
  rw [weakEnd, info_eq_zero_iff, or_iff_left linkE_nonconst, foldBeta]
  have hpos : 0 < (1 - s) / s := div_pos (by linarith) h0
  constructor
  · intro h
    rcases Real.log_eq_zero.1 h with h' | h' | h'
    · linarith
    · rw [div_eq_one_iff_eq h0.ne'] at h'; linarith
    · linarith
  · rintro rfl; norm_num

/-- **THEOREM** (a weak link's end can gain entanglement). For every state `τ` of the two-level
end, `S(τ) − S(σ_s) ≤ ln 2 − h(s) = I(σ_s)`, with equality exactly when `τ` is unfolded. A held end
that starts maximally mixed (AH's `WholeLinkBall`, AD's `maxEnt_end_scalar`) can only lose
entropy; a weak link's held end can gain up to its information. -/
theorem weak_end_room {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (τ : DensityMatrix (Fin 2)) :
    vonNeumannEntropy τ - vonNeumannEntropy (weakEnd s) ≤ info linkE (weakEnd s) ∧
      (vonNeumannEntropy τ - vonNeumannEntropy (weakEnd s) = info linkE (weakEnd s) ↔
        τ = unfolded linkE) := by
  have hle := HorizonForced.entropy_le_forced τ
  have hiff := HorizonForced.entropy_eq_forced_iff linkE τ
  rw [Fintype.card_fin] at hle hiff
  rw [info_weak h0 h1, entropy_weak h0 h1]
  push_cast at hle hiff
  refine ⟨by linarith, ?_⟩
  rw [← hiff]
  constructor <;> intro h <;> linarith

/-- **THEOREM** (lost capacity per crossing). Measured by the cut's generator at `β`, the weak
end's modular energy is `βs + ln(1 + e^{−β})`. -/
theorem capacity_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (β : ℝ) :
    modEnergy (gibbs linkE β) (weakEnd s) = β * s + Real.log (1 + Real.exp (-β)) := by
  rw [modEnergy_gibbs, weakEnd, energy_gibbs, meanE_weak h0 h1, partition_linkE]

/-- **THEOREM** (the gap). `D(σ_s ‖ ρ_β) = βs + ln(1 + e^{−β}) − h(s)`. -/
theorem gap_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (β : ℝ) :
    quantumRelEnt (weakEnd s) (gibbs linkE β) =
      β * s + Real.log (1 + Real.exp (-β)) - Real.binEntropy s := by
  have h := HorizonForced.capacity_eq_entropy_add_relEnt linkE β (weakEnd s)
  rw [capacity_weak h0 h1, entropy_weak h0 h1] at h
  linarith

/-- **THEOREM** (at the unfolded reference the capacity is the forced count). `β = 0`: `ln 2`
for every `s`. -/
theorem capacity_weak_unfolded {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    modEnergy (gibbs linkE 0) (weakEnd s) = Real.log 2 := by
  rw [capacity_weak h0 h1]; norm_num

/-- **THEOREM** (measured by its own state the capacity is the entropy). At `β = β_s` the
capacity is `h(s)` for every `s`. -/
theorem capacity_weak_own {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    modEnergy (gibbs linkE (foldBeta s)) (weakEnd s) = Real.binEntropy s := by
  rw [← entropy_weak h0 h1]
  exact (HorizonForced.capacity_eq_entropy_iff linkE _ _).2 rfl

/-- `h(s) → 0⁺` as `s → 0⁺`. -/
theorem binEntropy_tendsto_zero :
    Tendsto Real.binEntropy (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := Real.binEntropy_continuous.continuousAt (x := 0)
    rw [ContinuousAt, Real.binEntropy_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact Real.binEntropy_pos hs.1 hs.2

/-- **THEOREM** (forced against entropy, `s → 0`). `ln 2/h(s) → ∞`: the forced count per crossing
(equal to the capacity at the unfolded reference) is unboundedly many times the cut's entropy. -/
theorem forced_ratio_tendsto :
    Tendsto (fun s => Real.log 2 / Real.binEntropy s) (𝓝[>] 0) atTop := by
  simp_rw [div_eq_mul_inv]
  exact Tendsto.pos_mul_atTop (Real.log_pos one_lt_two) tendsto_const_nhds
    (tendsto_inv_nhdsGT_zero.comp binEntropy_tendsto_zero)

/-- **THEOREM** (capacity against entropy at every fixed `β`, `s → 0`). For every fixed reference
`β`, `(βs + ln(1 + e^{−β}))/h(s) → ∞`. -/
theorem capacity_ratio_tendsto (β : ℝ) :
    Tendsto (fun s => (β * s + Real.log (1 + Real.exp (-β))) / Real.binEntropy s) (𝓝[>] 0)
      atTop := by
  simp_rw [div_eq_mul_inv]
  have hc : 0 < Real.log (1 + Real.exp (-β)) :=
    Real.log_pos (by linarith [Real.exp_pos (-β)])
  have hnum : Tendsto (fun s => β * s + Real.log (1 + Real.exp (-β))) (𝓝[>] 0)
      (𝓝 (Real.log (1 + Real.exp (-β)))) := by
    have : Tendsto (fun s : ℝ => β * s + Real.log (1 + Real.exp (-β))) (𝓝 0)
        (𝓝 (β * 0 + Real.log (1 + Real.exp (-β)))) :=
      ((continuous_const.mul continuous_id).add continuous_const).tendsto 0
    rw [mul_zero, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact Tendsto.pos_mul_atTop hc hnum (tendsto_inv_nhdsGT_zero.comp binEntropy_tendsto_zero)

/-- **THEOREM** (Newton's constants of the two routes, general). With one area `a` per link, the
entropy route has `G_entropy = 1/(4ħ η)` with `η = S(σ)/a` (section Z) and the capacity route
`G_capacity = 1/(4ħ η)` with `η = ⟨K_β⟩_σ/a` (section AC). For `S(σ) > 0`:
`G_capacity/G_entropy = S(σ)/⟨K_β⟩_σ = S(σ)/(S(σ) + D(σ ‖ ρ_β))`. -/
theorem newtonG_ratio {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (E : S → ℝ)
    {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (β : ℝ) (σ : DensityMatrix S)
    (hS : 0 < vonNeumannEntropy σ) :
    Unification.Jacobson.newtonG ħ (modEnergy (gibbs E β) σ / a) /
        Unification.Jacobson.newtonG ħ (vonNeumannEntropy σ / a) =
      vonNeumannEntropy σ / (vonNeumannEntropy σ + quantumRelEnt σ (gibbs E β)) := by
  have hcap := HorizonForced.capacity_eq_entropy_add_relEnt E β σ
  have hle := HorizonForced.entropy_le_capacity E β σ
  have hC : 0 < modEnergy (gibbs E β) σ := lt_of_lt_of_le hS hle
  rw [← hcap]
  unfold Unification.Jacobson.newtonG
  field_simp

/-- **THEOREM** (the two Newton constants agree exactly when the crossing is in the cut's
state). For `S(σ) > 0`, `G_capacity = G_entropy ⇔ σ = ρ_β`. -/
theorem newtonG_ratio_eq_one_iff {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (E : S → ℝ) {ħ a : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (β : ℝ) (σ : DensityMatrix S)
    (hS : 0 < vonNeumannEntropy σ) :
    Unification.Jacobson.newtonG ħ (modEnergy (gibbs E β) σ / a) =
        Unification.Jacobson.newtonG ħ (vonNeumannEntropy σ / a) ↔ σ = gibbs E β := by
  rw [← HorizonForced.capacity_eq_entropy_iff E β σ]
  have hle := HorizonForced.entropy_le_capacity E β σ
  have hC : 0 < modEnergy (gibbs E β) σ := lt_of_lt_of_le hS hle
  unfold Unification.Jacobson.newtonG
  constructor
  · intro h
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul] at h
    have : modEnergy (gibbs E β) σ / a = vonNeumannEntropy σ / a := by
      have h4 : (4 * ħ) ≠ 0 := by positivity
      field_simp at h; field_simp; linarith
    field_simp at this; linarith
  · intro h; rw [h]

/-- **THEOREM** (the factor for a weak link). `G_capacity/G_entropy = h(s)/(βs + ln(1 + e^{−β}))`. -/
theorem newtonG_ratio_weak {ħ a s : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (h0 : 0 < s) (h1 : s < 1)
    (β : ℝ) :
    Unification.Jacobson.newtonG ħ (modEnergy (gibbs linkE β) (weakEnd s) / a) /
        Unification.Jacobson.newtonG ħ (vonNeumannEntropy (weakEnd s) / a) =
      Real.binEntropy s / (β * s + Real.log (1 + Real.exp (-β))) := by
  have hS : 0 < vonNeumannEntropy (weakEnd s) := by
    rw [entropy_weak h0 h1]; exact Real.binEntropy_pos h0 h1
  rw [newtonG_ratio linkE hħ ha β _ hS, ← HorizonForced.capacity_eq_entropy_add_relEnt,
    capacity_weak h0 h1, entropy_weak h0 h1]

/-- **THEOREM** (the factor at the unfolded reference). `G_capacity/G_entropy = h(s)/ln 2`,
which goes to `0` as `s → 0`. -/
theorem newtonG_ratio_unfolded {ħ a s : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (h0 : 0 < s) (h1 : s < 1) :
    Unification.Jacobson.newtonG ħ (modEnergy (gibbs linkE 0) (weakEnd s) / a) /
        Unification.Jacobson.newtonG ħ (vonNeumannEntropy (weakEnd s) / a) =
      Real.binEntropy s / Real.log 2 := by
  rw [newtonG_ratio_weak hħ ha h0 h1]; norm_num

/-- **THEOREM** (a horizon's lost capacity against `A/(4ħG)`). With `G = a/(4ħE)` from the
entropy route, a horizon crossed by `A/a` links, each of capacity `C` nats, has lost capacity
`(C/E) · A/(4ħG)`. For weak links at the unfolded reference `C/E = ln 2/h(s)`. -/
theorem horizon_capacity_ratio {ħ a E C A : ℝ} (hħ : 0 < ħ) (ha : 0 < a) (hE : 0 < E) :
    A / a * C = C / E * (A / (4 * ħ * Unification.Jacobson.newtonG ħ (E / a))) := by
  unfold Unification.Jacobson.newtonG
  field_simp

end WeakLink

/-! ## §3. The two readings -/

section Readings

/-- **THEOREM** (the window as a bound on `ε₀`, `d = 4`, `c = 1`). The window is open exactly when
`ε₀⁴ ≤ 125 q ħ³/(6π² K E)`. -/
theorem window_four_eps {ħ ε₀ q E K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀) (hq : 0 < q) (hE : 0 < E)
    (hK : 0 < K) :
    (∃ ℓ > 0, K ≤ signal 4 ℓ ħ q / E ∧ ballBeta 4 ℓ ε₀ ħ ≤ 1) ↔
      ε₀ ^ 4 ≤ 125 * q * ħ ^ 3 / (6 * Real.pi ^ 2 * K * E) := by
  rw [window_four hħ hε hq hE]
  have hπ := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  have hc : 0 < 40 * Real.pi ^ 2 * ħ := by positivity
  have e1 : 15 * K * E * ħ * (2 * Real.pi * ε₀) ^ 4 =
      40 * Real.pi ^ 2 * ħ * (ε₀ ^ 4 * (6 * Real.pi ^ 2 * K * E)) := by ring
  have e2 : 8 * Real.pi ^ 2 * q * (5 * ħ) ^ 4 = 40 * Real.pi ^ 2 * ħ * (125 * q * ħ ^ 3) := by ring
  rw [e1, e2, mul_le_mul_iff_right₀ hc]

/-- **THEOREM** (branch "maximally entangled"). For links of dimension `n ≥ 2` with `E = ln n`,
the window in `d = 4` is `ε₀⁴ ≤ 125 q ħ³/(6π² K ln n)`. -/
theorem window_max_entangled {ħ ε₀ q K : ℝ} {n : ℕ} (hn : 2 ≤ n) (hħ : 0 < ħ) (hε : 0 < ε₀)
    (hq : 0 < q) (hK : 0 < K) :
    (∃ ℓ > 0, K ≤ signal 4 ℓ ħ q / Real.log n ∧ ballBeta 4 ℓ ε₀ ħ ≤ 1) ↔
      ε₀ ^ 4 ≤ 125 * q * ħ ^ 3 / (6 * Real.pi ^ 2 * K * Real.log n) :=
  window_four_eps hħ hε hq (Real.log_pos (by exact_mod_cast hn)) hK

/-- **THEOREM** (the window shrinks as `E` grows). If the window is open for `E'` it is open for
every `0 < E ≤ E'`; in particular a larger link dimension `n` (`E = ln n`) only closes it. -/
theorem window_antitone {d : ℕ} (hd : 2 ≤ d) {ħ ε₀ q E E' K : ℝ} (hħ : 0 < ħ) (hε : 0 < ε₀)
    (hq : 0 < q) (hE : 0 < E) (hEE : E ≤ E') (hK : 0 < K)
    (h : ∃ ℓ > 0, K ≤ signal d ℓ ħ q / E' ∧ ballBeta d ℓ ε₀ ħ ≤ 1) :
    ∃ ℓ > 0, K ≤ signal d ℓ ħ q / E ∧ ballBeta d ℓ ε₀ ħ ≤ 1 :=
  (window_iff_le hd hħ hε hq hE hK).2
    (hEE.trans ((window_iff_le hd hħ hε hq (hE.trans_le hEE) hK).1 h))

/-- **THEOREM** (the energy a weak link has locked). The weak end holds `½ − s` level spacings
below the unfolded state (premise 22's locked energy). -/
theorem locked_weak {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    locked linkE (weakEnd s) = 1 / 2 - s := by
  rw [locked, weakEnd, energy_gibbs, energy_gibbs, meanE_weak h0 h1, meanE_linkE]
  norm_num

/-- **THEOREM** (information is locked energy, for a weak link). `ln 2 − h(s) =
β_s (½ − s) − D(ρ₀ ‖ σ_s)` (section Y's `info_eq_locked` at `β_s`). -/
theorem info_weak_locked {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Real.log 2 - Real.binEntropy s =
      foldBeta s * (1 / 2 - s) - quantumRelEnt (unfolded linkE) (weakEnd s) := by
  rw [← info_weak h0 h1, ← locked_weak h0 h1]
  exact info_eq_locked linkE (foldBeta s)

end Readings

/-! ## §4. The rate reading -/

section Rate

/-- **THEOREM** (below one link the whole signal is remainder). In AH's whole-link ball, under
`SectorIsArea` and `BallModularEnergy`, in a rest frame whose signal is below one link,
`Q_u < E`: no link moves and `D(σ_u ‖ ρ) = Q_u`. -/
theorem sub_link_all_remainder {d : ℕ} {A ι : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype ι] [DecidableEq ι] (B : WholeLinkBall d A ι) (hA : B.SectorIsArea)
    (hK : B.BallModularEnergy) {u : Fin d → ℝ} (hu : IsRestFrame u)
    (hQ : signal d B.ℓ B.ħ (u ⬝ᵥ (B.stress *ᵥ u) + B.X) < B.E) :
    B.linkGain u = 0 ∧ B.remainder u = signal d B.ℓ B.ħ (u ⬝ᵥ (B.stress *ᵥ u) + B.X) := by
  have hrem := remainder_eq B hA hK hu
  have hD : 0 ≤ B.remainder u := relEnt_nonneg B.faithful _
  have hle := B.links_only_lost hA hu
  have hE := B.E_pos
  have hge : -1 < B.linkGain u := by
    have : (-1 : ℝ) < B.linkGain u := by
      by_contra hc; push Not at hc
      nlinarith
    exact_mod_cast this
  have h0 : B.linkGain u = 0 := by omega
  refine ⟨h0, ?_⟩
  rw [hrem, h0]; simp

variable {m : Type*} [Fintype m]

/-- **THEOREM** (the whole-link equation averaged). If every ball `i` has
`E k_i = Q_i − D_i`, then for weights `p` the means obey `E k̄ = Q̄ − D̄`. -/
theorem mean_equation (p Q D : m → ℝ) (k : m → ℤ) {E : ℝ}
    (h : ∀ i, E * k i = Q i - D i) :
    E * ∑ i, p i * k i = ∑ i, p i * Q i - ∑ i, p i * D i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h i
  linear_combination p i * this

/-- **THEOREM** (the averaged remainder is at least the mean rounding). If every ball has
`E k_i = Q_i − D_i` with `D_i ≥ 0` and integer `k_i`, then for nonnegative weights
`D̄ ≥ E Σ p_i fract(Q_i/E)`. -/
theorem mean_remainder_ge_fract (p Q D : m → ℝ) (k : m → ℤ) {E : ℝ} (hE : 0 < E)
    (hp : ∀ i, 0 ≤ p i) (hD : ∀ i, 0 ≤ D i) (h : ∀ i, E * k i = Q i - D i) :
    E * ∑ i, p i * Int.fract (Q i / E) ≤ ∑ i, p i * D i := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hk : k i ≤ ⌊Q i / E⌋ := by
    rw [Int.le_floor, le_div_iff₀ hE]
    have := h i; have := hD i; linarith
  have hk' : (k i : ℝ) ≤ ⌊Q i / E⌋ := by exact_mod_cast hk
  have hfr : E * Int.fract (Q i / E) = Q i - E * ⌊Q i / E⌋ := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ hE.ne']
  have hDi : D i = Q i - E * k i := by have := h i; linarith
  have : E * Int.fract (Q i / E) ≤ D i := by rw [hfr, hDi]; nlinarith
  calc E * (p i * Int.fract (Q i / E)) = p i * (E * Int.fract (Q i / E)) := by ring
    _ ≤ p i * D i := mul_le_mul_of_nonneg_left this (hp i)

/-- **THEOREM** (the rate reading fails below one link). If every ball's signal is below one
link, `Q_i < E`, and every ball obeys the whole-link equation with `D_i ≥ 0` and
`k_i ≥ 0`, then every `k_i = 0`, `k̄ = 0` and `D̄ = Q̄`: the averaged remainder is the whole
averaged signal. -/
theorem mean_sub_link (p Q D : m → ℝ) (k : m → ℤ) {E : ℝ} (hE : 0 < E)
    (hQ : ∀ i, Q i < E) (hk : ∀ i, 0 ≤ k i) (hD : ∀ i, 0 ≤ D i)
    (h : ∀ i, E * k i = Q i - D i) :
    (∀ i, k i = 0) ∧ ∑ i, p i * D i = ∑ i, p i * Q i := by
  have hk0 : ∀ i, k i = 0 := by
    intro i
    have h1 : (k i : ℝ) < 1 := by
      by_contra hc; push Not at hc
      have := h i; have := hD i; have := hQ i; nlinarith
    have : k i < 1 := by exact_mod_cast h1
    have := hk i; omega
  refine ⟨hk0, Finset.sum_congr rfl fun i _ => ?_⟩
  have := h i; rw [hk0 i] at this; simp at this
  rw [show D i = Q i by linarith]

/-- **THEOREM** (when the averaged remainder vanishes). With positive weights on every ball,
`D_i ≥ 0` and the whole-link equation in every ball, `D̄ = 0` exactly when every ball's signal is a
whole number of links, `Q_i = E k_i`. -/
theorem mean_remainder_eq_zero_iff (p Q D : m → ℝ) (k : m → ℤ) {E : ℝ}
    (hp : ∀ i, 0 < p i) (hD : ∀ i, 0 ≤ D i) (h : ∀ i, E * k i = Q i - D i) :
    ∑ i, p i * D i = 0 ↔ ∀ i, Q i = E * k i := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i).le (hD i)]
  constructor
  · intro hz i
    have := hz i (Finset.mem_univ i)
    have hDi : D i = 0 := (mul_eq_zero.1 this).resolve_left (hp i).ne'
    have := h i; linarith
  · intro hq i _
    have := h i; have := hq i
    have hDi : D i = 0 := by linarith
    rw [hDi, mul_zero]

/-- **THEOREM** (AH's bound, averaged). If every ball obeys `β₁ D_i ≥ (β − β₁) ΔS_i − c`
(`UnboundedModes.relEnt_ge` with `c = β ln Z(β₁)`), then so do the means for any weights summing
to one. -/
theorem mean_relEnt_ge (p D dS : m → ℝ) {β β₁ c : ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (h : ∀ i, (β - β₁) * dS i - c ≤ β₁ * D i) :
    (β - β₁) * ∑ i, p i * dS i - c ≤ β₁ * ∑ i, p i * D i := by
  have e1 : (β - β₁) * ∑ i, p i * dS i - c = ∑ i, p i * ((β - β₁) * dS i - c) := by
    rw [Finset.mul_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  rw [e1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc p i * ((β - β₁) * dS i - c) ≤ p i * (β₁ * D i) := mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = β₁ * (p i * D i) := by ring

/-- **THEOREM** (the mean state's remainder; COMPARISON: joint convexity of relative entropy).
For a law `w` over balls with matter states `σ_i` and one faithful reference `ρ`, the remainder of
the mean state is at most the mean remainder: `D(Σ w σ ‖ ρ) ≤ Σ w D(σ_i ‖ ρ)`. -/
theorem mean_state_remainder_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : Landauer.ProbDist m) (σ : m → DensityMatrix ι) {ρ : DensityMatrix ι}
    (hρ : Faithful ρ) :
    quantumRelEnt (mixDensity w σ) ρ ≤ ∑ i, w.prob i * quantumRelEnt (σ i) ρ := by
  have hmix : mixDensity w (fun _ => ρ) = ρ := by
    apply DensityMatrix.ext
    change ∑ a, ((w.prob a : ℝ) : ℂ) • ρ.mat = ρ.mat
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, w.sum_eq_one, Complex.ofReal_one, one_smul]
  have := quantumRelEnt_mix_le w σ (fun _ => ρ) (fun _ => ker_of_faithful hρ _)
  rwa [hmix] at this

/-- **THEOREM** (a lump that moves whole links on the hot side). If a ball with `β(ℓ) ≤ 1` has
signal at least `k E`, its matter energy is at least `k E` quanta: `q V(ℓ)/ε₀ ≥ k E`. -/
theorem lump_quanta {d : ℕ} (hd : 2 ≤ d) {ℓ ħ ε₀ q E k : ℝ} (hℓ : 0 < ℓ) (hħ : 0 < ħ)
    (hε : 0 < ε₀) (hq : 0 ≤ q) (hβ : ballBeta d ℓ ε₀ ħ ≤ 1)
    (hQ : k * E ≤ signal d ℓ ħ q) :
    k * E ≤ q * ballVol d ℓ / ε₀ := by
  rw [signal_eq_beta_quanta hd hℓ hε.ne'] at hQ
  have hβ0 : 0 ≤ ballBeta d ℓ ε₀ ħ := by
    rw [ballBeta_eq hd hℓ]; have := Real.pi_pos; positivity
  have hN : 0 ≤ q * ballVol d ℓ / ε₀ := by
    have := ballVol_pos hd hℓ; positivity
  nlinarith

end Rate

end

end Unification.RegistrationCore.WeakLinks

#print axioms Unification.RegistrationCore.WeakLinks.window_iff_le
#print axioms Unification.RegistrationCore.WeakLinks.maxLinkEnt_pos
#print axioms Unification.RegistrationCore.WeakLinks.window_weak
#print axioms Unification.RegistrationCore.WeakLinks.weak_links_accuracy
#print axioms Unification.RegistrationCore.WeakLinks.window_weak_lambda
#print axioms Unification.RegistrationCore.WeakLinks.links_per_planck_area
#print axioms Unification.RegistrationCore.WeakLinks.partition_linkE
#print axioms Unification.RegistrationCore.WeakLinks.meanE_linkE
#print axioms Unification.RegistrationCore.WeakLinks.exp_neg_foldBeta
#print axioms Unification.RegistrationCore.WeakLinks.prob_weak
#print axioms Unification.RegistrationCore.WeakLinks.meanE_weak
#print axioms Unification.RegistrationCore.WeakLinks.partition_weak
#print axioms Unification.RegistrationCore.WeakLinks.entropy_weak
#print axioms Unification.RegistrationCore.WeakLinks.weakEnd_half
#print axioms Unification.RegistrationCore.WeakLinks.info_weak
#print axioms Unification.RegistrationCore.WeakLinks.linkE_nonconst
#print axioms Unification.RegistrationCore.WeakLinks.info_weak_eq_zero_iff
#print axioms Unification.RegistrationCore.WeakLinks.weak_end_room
#print axioms Unification.RegistrationCore.WeakLinks.capacity_weak
#print axioms Unification.RegistrationCore.WeakLinks.gap_weak
#print axioms Unification.RegistrationCore.WeakLinks.capacity_weak_unfolded
#print axioms Unification.RegistrationCore.WeakLinks.capacity_weak_own
#print axioms Unification.RegistrationCore.WeakLinks.binEntropy_tendsto_zero
#print axioms Unification.RegistrationCore.WeakLinks.forced_ratio_tendsto
#print axioms Unification.RegistrationCore.WeakLinks.capacity_ratio_tendsto
#print axioms Unification.RegistrationCore.WeakLinks.newtonG_ratio
#print axioms Unification.RegistrationCore.WeakLinks.newtonG_ratio_eq_one_iff
#print axioms Unification.RegistrationCore.WeakLinks.newtonG_ratio_weak
#print axioms Unification.RegistrationCore.WeakLinks.newtonG_ratio_unfolded
#print axioms Unification.RegistrationCore.WeakLinks.horizon_capacity_ratio
#print axioms Unification.RegistrationCore.WeakLinks.window_four_eps
#print axioms Unification.RegistrationCore.WeakLinks.window_max_entangled
#print axioms Unification.RegistrationCore.WeakLinks.window_antitone
#print axioms Unification.RegistrationCore.WeakLinks.locked_weak
#print axioms Unification.RegistrationCore.WeakLinks.info_weak_locked
#print axioms Unification.RegistrationCore.WeakLinks.sub_link_all_remainder
#print axioms Unification.RegistrationCore.WeakLinks.mean_equation
#print axioms Unification.RegistrationCore.WeakLinks.mean_remainder_ge_fract
#print axioms Unification.RegistrationCore.WeakLinks.mean_sub_link
#print axioms Unification.RegistrationCore.WeakLinks.mean_remainder_eq_zero_iff
#print axioms Unification.RegistrationCore.WeakLinks.mean_relEnt_ge
#print axioms Unification.RegistrationCore.WeakLinks.mean_state_remainder_le
#print axioms Unification.RegistrationCore.WeakLinks.lump_quanta
