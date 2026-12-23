import Mathlib.Algebra.Order.Chebyshev
import Unification.BlowupHandover
import Unification.RegistrationCoreSchwarzschild
import Unification.RegistrationHeat.WitnessDust
import Unification.RegistrationHeat.BoundaryRecord

/-!
# One hand-over: the horizon, the Navier–Stokes blowup and the end of the expanding chart

Premise 19 (author, 19 December 2026): a horizon having no interior is a breakdown of the 3+1
structure, the same as the singularity in Navier–Stokes; it does not mean anything ends, the
dimensional structure diffracts into the high-dimensional substrate. This module extracts what
three existing developments share, as one structure, proves which statements carry across, and
states where the three accounts differ.

**§1 The structure.** `Breakdown`: labels `ℝ` (an ordering parameter of the description), an
`edge`, and a `load`: what the clocked 3+1 description must carry to hold at a label. Its one
condition is that the load tends to `+∞` as the label approaches the edge from below. `Handover`
adds the whole: a reversible flow on a state type `W`, indexed by an additive group `G`, with an
energy the flow conserves. The structure does not link the description's labels to the whole's
steps; in the fluid instance both are real parameters, but no theorem identifies `T★`'s
coordinate with the rotation's parameter.
* `Breakdown.no_finite_load`, `load_unbounded`, `covered_below` (THEOREMS): for every bound `K`
  there is a label `l₀ < edge` past which every label needs a load above `K`; what a description
  of load at most `K` covers stops at or below `l₀`.
* `Handover.whole_continues`, `Handover.handover` (THEOREMS): every step of the whole, of any
  size, is undone by the opposite step, is injective, and keeps the energy.

**§2 Fluid** (`fluid`, every field an existing theorem). Edge `T★`; load `modeCount` (Leray's lower
bound with Premise P); whole the prime-oscillator sector under the log-frequency rotation; energy
`‖x‖²`. `handover_fixed_energy` (THEOREM): the sector carries every mode budget at lifted energy
exactly `2`, with zero Galerkin advection (`BlowupHandover.handover` had energy `2n`).

**§3 Premise 12** (step 2(b)). `peak_sq_le`, `in_phase_attains`, `modes_ge` (THEOREMS,
Cauchy–Schwarz): a peak `P` at energy `E` needs at least `P²/E` modes; equal amplitudes attain
the bound. `PeakDescription` (NAMED HYPOTHESIS): a finite-mode description of a Leray blowup at
energy at most `E` whose ℓ¹ amplitude bounds the peak speed. `modes_from_energy` (THEOREM): it
uses at least `A²/(E (T★ − t))` modes, without Premise P.

**§4 Horizon.** `delay_ge`, `delay_log` (THEOREMS, from the Schwarzschild ray equation; COMPARISON:
the standard exponential redshift): a ray from `r₀ > r_s` reaching `R` waits at least
`2 r_s log((R − r_s)/(r₀ − r_s))` of advanced time. `registration_delay`, `horizonLoad_tendsto`
(THEOREMS): every registration at `R` of the tick an infalling clock sends at `σ < τh` waits at
least `horizonLoad`, which tends to `+∞` as `σ → τh⁻` **if the clock's radius is continuous from
below at the crossing**, an input not in `RadialEmitter`. `finite_wait_capped` (THEOREM)
complements `record_capped` under that input. The whole is section P's inflow with the energy `inflowEnergy` (`horizon`); the
two halves are not linked by any theorem.

**§5 The end of the expanding chart.** `dust_density`, `dustLoad_tendsto` (THEOREMS): on the region
where the field equation holds, the dust's frame density is `N₀E/(A t² + B t)³` and diverges as
`x⁰ → 0⁺`. `chart_breakdown` (THEOREM): a description on `x⁰ > ε` for every `ε`, none on all of
`ℝ⁴`, the content per unit coordinate volume `N₀E` at every point, the load unbounded near the edge.
`dustBreakdown` instantiates `Breakdown`. The whole is NOT supplied by sections M and O.

**§6 Who registers** (step 2(c)). `who_registers` (THEOREM): in the inflow, the step is recoverable
from the whole's state, one-way for the horizon layer's cut, and that cut's record ticks at every
step. `prime_cut_closed` (THEOREM): the prime-sector rotation is one-way for no finite mode cut.

**§7 Diffraction** (step 2(d)). `outside_closed`, `behind_unread_kept`, `crossing_diffracts`
(THEOREMS): what crossed is carried by layers no outside record reads again (`record_blind_iff`),
and the whole keeps it distinct.

**§8 Premise 19 and `NoInterior`.** `NoContinuation` (the lead's reading of premise 19: no exchange
link behind any entry). `noInterior_iff` (THEOREM): `NoInterior` is the reading plus exactly one
outside link per entry. `noContinuation_not_noInterior` (THEOREM): the reading does not force it.

**§9 Back to the fluid** (step 3). `wavenumber_area` (THEOREM, `area_not_volume` on wavenumbers):
under a local exchange of mode contents, the cut on the wavenumber box `[0, N)³` registers at
most `6 N² log₂ |S|` bits a step. `steps_from_area`, `steps_diverge` (THEOREMS): meeting Premise
P's `κ N³` with shell-bounded steps needs at least `κ N/(6b)` steps per unit coordinate time,
which diverges at a Leray blowup.
-/

noncomputable section

namespace Unification.OneHandover

open Set Filter Real
open scoped Topology

/-! ## §1 The structure -/

/-- **A breakdown of the clocked description.** Labels are an ordering parameter of the
description (in the instances: coordinate `t`, the infalling clock's own count, `−x⁰`); the
structure does not link them to the whole. `load l` is what the clocked 3+1 description must
carry to hold at the label `l`: degrees of freedom, the advanced-time coordinate that elapses
before a registration, a frame density. The one
condition: the load tends to `+∞` as the label approaches `edge` from below. -/
structure Breakdown where
  /-- The label the description cannot reach. -/
  edge : ℝ
  /-- What the description must carry to hold at a label. -/
  load : ℝ → ℝ
  /-- No finite load reaches the edge. -/
  load_tendsto : Tendsto load (𝓝[<] edge) atTop

/-- **A hand-over**: a breakdown of the description together with the whole, a reversible flow
on `W` indexed by the additive group `G`, with an energy the flow conserves. The flow is defined
at every element of `G`: no step of the whole is singular. -/
structure Handover (G W : Type*) [AddGroup G] extends Breakdown where
  /-- The whole's reversible change. -/
  flow : G → W → W
  flow_zero : ∀ w, flow 0 w = w
  flow_add : ∀ a b w, flow (a + b) w = flow a (flow b w)
  /-- The whole's energy. -/
  energy : W → ℝ
  energy_flow : ∀ a w, energy (flow a w) = energy w

namespace Breakdown

variable (B : Breakdown)

/-- **THEOREM** (no description of bounded load reaches the edge). For every bound `K` there is a
label `l₀ < edge` such that every label in `(l₀, edge)` needs a load above `K`. -/
theorem no_finite_load (K : ℝ) : ∃ l₀ < B.edge, ∀ l ∈ Ioo l₀ B.edge, K < B.load l := by
  have h := B.load_tendsto.eventually_gt_atTop K
  obtain ⟨l₀, hl₀, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h
  exact ⟨l₀, hl₀, fun l hl => hsub hl⟩

/-- **THEOREM**. The load is not bounded on the labels below the edge. -/
theorem load_unbounded : ¬ ∃ K, ∀ l < B.edge, B.load l ≤ K := by
  rintro ⟨K, hK⟩
  obtain ⟨l₀, hl₀, h⟩ := B.no_finite_load K
  obtain ⟨l, hl⟩ := nonempty_Ioo.2 hl₀
  exact absurd (hK l hl.2) (not_le.2 (h l hl))

/-- **THEOREM** (what a bounded description covers stops short of the edge). The labels below the
edge at which the load is at most `K` all lie at or below some `l₀ < edge`. -/
theorem covered_below (K : ℝ) : ∃ l₀ < B.edge, ∀ l < B.edge, B.load l ≤ K → l ≤ l₀ := by
  obtain ⟨l₀, hl₀, h⟩ := B.no_finite_load K
  refine ⟨l₀, hl₀, fun l hl hK => ?_⟩
  by_contra hn
  exact absurd hK (not_le.2 (h l ⟨not_le.1 hn, hl⟩))

end Breakdown

namespace Handover

variable {G W : Type*} [AddGroup G] (H : Handover G W)

/-- **THEOREM** (nothing ends in the whole). Every step of the whole, of any size, is undone by
the opposite step, is injective, and keeps the energy. -/
theorem whole_continues (g : G) :
    (∀ w, H.flow (-g) (H.flow g w) = w) ∧ Function.Injective (H.flow g) ∧
      ∀ w, H.energy (H.flow g w) = H.energy w := by
  have hinv : ∀ w, H.flow (-g) (H.flow g w) = w := fun w => by
    rw [← H.flow_add, neg_add_cancel, H.flow_zero]
  exact ⟨hinv, fun a b h => by rw [← hinv a, h, hinv b], H.energy_flow g⟩

/-- **THEOREM** (the hand-over, in general). The description needs more than any bound `K` near
the edge, while every step of the whole is reversible and keeps the energy. -/
theorem handover (K : ℝ) (g : G) :
    (∃ l₀ < H.edge, ∀ l ∈ Ioo l₀ H.edge, K < H.load l) ∧
      (∀ w, H.flow (-g) (H.flow g w) = w) ∧ ∀ w, H.energy (H.flow g w) = H.energy w :=
  ⟨H.no_finite_load K, (H.whole_continues g).1, (H.whole_continues g).2.2⟩

end Handover

/-! ## §2 The fluid instance -/

section Fluid

open Unification.LerayRegistration Unification.PrimeOrbitStates HilbertSpine.OrbitSector
open Unification Unification.OnsagerFlux Unification.RecordAnomalyD HilbertSpine
open PrimeFlow
open HilbertSpine.BlowupHandover

/-- **The fluid hand-over.** Edge `T★`; load the degrees of freedom the clocked model needs
(`modeCount`, from Leray's bound and Premise P); whole the prime-oscillator sector under the
log-frequency rotation; energy `‖x‖²`. Every field is an existing theorem: `modeCount_tendsto`,
`evolve_zero`, `evolve_add`, `evolve_isometry`. -/
def fluid (F : LerayBlowup) {L : ℝ} (hL : 0 < L) : Handover ℝ State where
  edge := F.T
  load := modeCount F L
  load_tendsto := modeCount_tendsto F hL
  flow := PrimeOrbitStates.evolve
  flow_zero := evolve_zero
  flow_add := evolve_add
  energy x := ‖x‖ ^ 2
  energy_flow t x := by simp only [evolve_isometry]

/-- The prime-sector state with amplitude `1/√n` on each of the first `n` oscillators. -/
def normModes (n : ℕ) : State := ((Real.sqrt n)⁻¹ : ℂ) • firstModes n

theorem normModes_norm_sq {n : ℕ} (hn : 1 ≤ n) : ‖normModes n‖ ^ 2 = 1 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hpos
  rw [normModes, norm_smul, mul_pow, firstModes_norm_sq, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

theorem normModes_active {n m : ℕ} (hm : m < n) : (normModes n : ℕ → ℂ) m ≠ 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le m) hm)
  change ((Real.sqrt n)⁻¹ : ℂ) • (firstModes n : ℕ → ℂ) m ≠ 0
  refine smul_ne_zero ?_ (firstModes_active hm)
  exact inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hn).ne')

/-- **THEOREM** (the hand-over at fixed energy). At every coordinate time before `T★`, the prime
sector holds a physical field with at least `modeCount F L t` active modes, lifted energy exactly
`2`, and zero Galerkin advection under every truncation, rate and time. The energy does not grow
with the mode budget (premise 12). -/
theorem handover_fixed_energy (F : LerayBlowup) {L : ℝ} (hL : 0 < L) :
    Tendsto (modeCount F L) (𝓝[<] F.T) atTop ∧
    ∀ t ∈ Ico 0 F.T, ∃ (n : ℕ) (x : State), modeCount F L t ≤ n ∧
      (∀ m < n, (x : ℕ → ℂ) m ≠ 0) ∧ physical (liftField x) ∧ ‖liftField x‖ ^ 2 = 2 ∧
      ∀ (T : Triads.Truncation) (ω ν : Wave → ℝ) (s r : ℝ),
        Triads.navierQuad T (sample T (flow ω s (liftField x)))
          (sample T (flow ν r (liftField x))) = 0 := by
  refine ⟨modeCount_tendsto F hL, fun t _ => ?_⟩
  set n := max ⌈modeCount F L t⌉₊ 1
  refine ⟨n, normModes n, le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_left _ _),
    fun m hm => normModes_active hm, lift_physical _, ?_,
    fun T ω ν s r => advection_zero T ω ν s r _ _⟩
  rw [lift_energy, normModes_norm_sq (le_max_right _ _), mul_one]

end Fluid

/-! ## §3 Premise 12: a finite energy and an unbounded peak need modes adding in phase -/

section Peak

variable {ι : Type*}

/-- **THEOREM** (Cauchy–Schwarz for amplitudes). For any finite family of complex amplitudes,
`(∑ ‖aₖ‖)² ≤ N · ∑ ‖aₖ‖²`, `N` the number of modes. -/
theorem peak_sq_le (s : Finset ι) (a : ι → ℂ) :
    (∑ k ∈ s, ‖a k‖) ^ 2 ≤ s.card * ∑ k ∈ s, ‖a k‖ ^ 2 :=
  sq_sum_le_card_mul_sum_sq

/-- **THEOREM** (in phase, the bound is attained). If every amplitude equals the same `c`, the
peak `‖∑ aₖ‖` squared equals `N · ∑ ‖aₖ‖²`. -/
theorem in_phase_attains (s : Finset ι) (c : ℂ) :
    ‖∑ _k ∈ s, c‖ ^ 2 = s.card * ∑ _k ∈ s, ‖c‖ ^ 2 := by
  simp only [Finset.sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  ring

/-- **THEOREM** (modes from the peak and the energy). A family of amplitudes with energy at most
`E > 0` and ℓ¹ amplitude at least `P ≥ 0` has at least `P² / E` modes. -/
theorem modes_ge (s : Finset ι) (a : ι → ℂ) {E P : ℝ} (hE : 0 < E) (hP : 0 ≤ P)
    (hpeak : P ≤ ∑ k ∈ s, ‖a k‖) (henergy : ∑ k ∈ s, ‖a k‖ ^ 2 ≤ E) :
    P ^ 2 / E ≤ s.card := by
  rw [div_le_iff₀ hE]
  calc P ^ 2 ≤ (∑ k ∈ s, ‖a k‖) ^ 2 := pow_le_pow_left₀ hP hpeak 2
    _ ≤ s.card * ∑ k ∈ s, ‖a k‖ ^ 2 := peak_sq_le s a
    _ ≤ s.card * E := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg _)

open Unification.LerayRegistration in
/-- **NAMED HYPOTHESIS** (`PeakDescription`): a finite-mode description of a Leray blowup. At each
coordinate time `t < T★` it uses the finite set of modes `modes t` with complex amplitudes
`amp t`; the peak speed is at most the sum of the amplitudes' sizes (the triangle inequality for
a Fourier sum) and the energy is at most `E` (the Leray–Hopf energy inequality, standard).
These are two conditions on the description, motivated by those facts; Leray–Hopf does not
imply them jointly for a truncation of the solution's own coefficients. -/
structure PeakDescription (F : LerayBlowup) (ι : Type*) where
  E : ℝ
  E_pos : 0 < E
  modes : ℝ → Finset ι
  amp : ℝ → ι → ℂ
  peak_le : ∀ t ∈ Ico 0 F.T, F.U t ≤ ∑ k ∈ modes t, ‖amp t k‖
  energy_le : ∀ t ∈ Ico 0 F.T, ∑ k ∈ modes t, ‖amp t k‖ ^ 2 ≤ E

open Unification.LerayRegistration in
/-- **THEOREM** (Leray's peak at finite energy forces modes). A finite-mode description of a
Leray blowup at energy at most `E` uses at least `A² / (E (T★ − t))` modes at time `t`, and its
mode count tends to infinity as `t → T★⁻`. No registration premise is used. -/
theorem modes_from_energy {F : LerayBlowup} (D : PeakDescription F ι) :
    (∀ t ∈ Ico 0 F.T, F.A ^ 2 / (D.E * (F.T - t)) ≤ (D.modes t).card) ∧
      Tendsto (fun t => ((D.modes t).card : ℝ)) (𝓝[<] F.T) atTop := by
  have hbound : ∀ t ∈ Ico 0 F.T, F.A ^ 2 / (D.E * (F.T - t)) ≤ (D.modes t).card := by
    intro t ht
    have hgap : 0 < F.T - t := sub_pos.2 ht.2
    have hlow : 0 ≤ F.A * (F.T - t) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg F.A_pos.le (Real.rpow_nonneg hgap.le _)
    have h := modes_ge (D.modes t) (D.amp t) D.E_pos hlow
      ((F.leray t ht).trans (D.peak_le t ht)) (D.energy_le t ht)
    have hp : ((F.T - t) ^ (-(1 / 2 : ℝ))) ^ 2 = (F.T - t)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgap.le]
      norm_num
      exact Real.rpow_neg_one _
    have hsq : (F.A * (F.T - t) ^ (-(1 / 2 : ℝ))) ^ 2 = F.A ^ 2 / (F.T - t) := by
      rw [mul_pow, hp, div_eq_mul_inv]
    rw [hsq, div_div, mul_comm (F.T - t)] at h
    exact h
  refine ⟨hbound, ?_⟩
  have hc : 0 < F.A ^ 2 / D.E := div_pos (pow_pos F.A_pos 2) D.E_pos
  have hinv : Tendsto (fun t => (F.T - t)⁻¹) (𝓝[<] F.T) atTop :=
    tendsto_inv_nhdsGT_zero.comp Unification.MetatimeClock.tendsto_remaining_nhdsLT
  refine tendsto_atTop_mono' _ ?_ (hinv.const_mul_atTop hc)
  filter_upwards [Ioo_mem_nhdsLT F.T_pos] with t ht
  have := hbound t ⟨ht.1.le, ht.2⟩
  calc F.A ^ 2 / D.E * (F.T - t)⁻¹ = F.A ^ 2 / (D.E * (F.T - t)) := by
        rw [div_mul_eq_mul_div, mul_comm D.E, ← div_div, div_eq_mul_inv]
        ring
    _ ≤ _ := this

end Peak

/-! ## §4 The horizon: the delay before a distant clock registers a tick diverges -/

section Horizon

open Unification.RegistrationCore.Schwarzschild

/-- **THEOREM** (the delay, from the ray equation). An outgoing radial null ray that starts outside
the horizon, at `r₀ > r_s`, and reaches radius `R` at advanced time `v` satisfies
`R − r_s ≤ (r₀ − r_s) e^{(v − v₀)/(2 r_s)}`. COMPARISON: this is the standard exponential
redshift near a Schwarzschild horizon, here derived from the ray equation alone (a Grönwall
estimate on `(r − r_s) e^{−(v − v₀)/(2 r_s)}`). -/
theorem delay_ge {rs R : ℝ} (hrs : 0 < rs) (γ : OutgoingRay rs) (h0 : rs < γ.r γ.v₀) {v : ℝ}
    (hv : v ∈ γ.dom) (hR : R ≤ γ.r v) :
    R - rs ≤ (γ.r γ.v₀ - rs) * exp ((v - γ.v₀) / (2 * rs)) := by
  have hpos : 0 < (γ.r γ.v₀ - rs) * exp ((v - γ.v₀) / (2 * rs)) :=
    mul_pos (by linarith) (exp_pos _)
  rcases le_or_gt R rs with hRs | hRs
  · linarith
  have hv0 := γ.ge_start v hv
  have hsub : Icc γ.v₀ v ⊆ γ.dom := γ.ordConnected.out γ.start_mem hv
  -- the ray stays outside on `[v₀, v]`
  have hout : ∀ u ∈ Icc γ.v₀ v, rs < γ.r u := by
    intro u hu
    by_contra hn
    push Not at hn
    have hin : γ.r v ≤ rs := by
      refine trapped_segment hrs hu.2 (γ.cont.mono (fun x hx => hsub ⟨hu.1.trans hx.1, hx.2⟩))
        (fun w hw hw' => ?_) hn
      exact γ.ode w (hsub ⟨hu.1.trans hw.1.le, hw.2.le⟩) (lt_of_le_of_lt hu.1 hw.1)
        (hrs.trans hw')
    linarith
  set g : ℝ → ℝ := fun u => (γ.r u - rs) * exp ((γ.v₀ - u) / (2 * rs))
  have hgc : ContinuousOn g (Icc γ.v₀ v) :=
    ((γ.cont.mono hsub).sub continuousOn_const).mul (by fun_prop)
  have hgd : ∀ u ∈ interior (Icc γ.v₀ v),
      HasDerivWithinAt g ((rayRate rs (γ.r u)) * exp ((γ.v₀ - u) / (2 * rs)) +
        (γ.r u - rs) * (exp ((γ.v₀ - u) / (2 * rs)) * (-(1 / (2 * rs)))))
        (interior (Icc γ.v₀ v)) u := by
    intro u hu
    rw [interior_Icc] at hu
    have hru := hout u ⟨hu.1.le, hu.2.le⟩
    have hdr := γ.ode u (hsub ⟨hu.1.le, hu.2.le⟩) hu.1 (hrs.trans hru)
    have he : HasDerivAt (fun u => exp ((γ.v₀ - u) / (2 * rs)))
        (exp ((γ.v₀ - u) / (2 * rs)) * (-(1 / (2 * rs)))) u := by
      have h1 : HasDerivAt (fun u => (γ.v₀ - u) / (2 * rs)) (-(1 / (2 * rs))) u := by
        have := ((hasDerivAt_id' u).const_sub γ.v₀).div_const (2 * rs)
        rwa [neg_div] at this
      exact h1.exp
    exact ((hdr.sub_const rs).mul he).hasDerivWithinAt
  have hgn : ∀ u ∈ interior (Icc γ.v₀ v),
      (rayRate rs (γ.r u)) * exp ((γ.v₀ - u) / (2 * rs)) +
        (γ.r u - rs) * (exp ((γ.v₀ - u) / (2 * rs)) * (-(1 / (2 * rs)))) ≤ 0 := by
    intro u hu
    rw [interior_Icc] at hu
    have hru := hout u ⟨hu.1.le, hu.2.le⟩
    have hr0 : 0 < γ.r u := hrs.trans hru
    rw [rayRate_eq hr0.ne']
    have hE := exp_pos ((γ.v₀ - u) / (2 * rs))
    have hk : (γ.r u - rs) / (2 * γ.r u) ≤ (γ.r u - rs) * (1 / (2 * rs)) := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have he : (γ.r u - rs) / (2 * γ.r u) * exp ((γ.v₀ - u) / (2 * rs)) +
        (γ.r u - rs) * (exp ((γ.v₀ - u) / (2 * rs)) * (-(1 / (2 * rs)))) =
        exp ((γ.v₀ - u) / (2 * rs)) * ((γ.r u - rs) / (2 * γ.r u) - (γ.r u - rs) * (1 / (2 * rs))) := by
      ring
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hE.le (by linarith)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc γ.v₀ v) hgc hgd hgn
  have hgv := hanti ⟨le_rfl, hv0⟩ ⟨hv0, le_rfl⟩ hv0
  simp only [g, sub_self, zero_div, exp_zero, mul_one] at hgv
  have hexp : exp ((γ.v₀ - v) / (2 * rs)) * exp ((v - γ.v₀) / (2 * rs)) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  have hEv := exp_pos ((v - γ.v₀) / (2 * rs))
  have key : γ.r v - rs ≤ (γ.r γ.v₀ - rs) * exp ((v - γ.v₀) / (2 * rs)) := by
    have := mul_le_mul_of_nonneg_right hgv hEv.le
    rw [mul_assoc, hexp, mul_one] at this
    exact this
  linarith

/-- The horizon's load: `2 r_s log((R − r_s)/(r − r_s))`, a lower bound on the outside advanced
time between sending a tick from radius `r` and its registration at radius `R`. -/
def horizonLoad (rs R r : ℝ) : ℝ := 2 * rs * Real.log ((R - rs) / (r - rs))

/-- **THEOREM** (the delay, in logarithmic form). For `r_s < r₀ < R`, a ray from `r₀` that reaches
`R` at `v` has `v − v₀ ≥ 2 r_s log((R − r_s)/(r₀ − r_s))`. -/
theorem delay_log {rs R : ℝ} (hrs : 0 < rs) (hR : rs < R) (γ : OutgoingRay rs)
    (h0 : rs < γ.r γ.v₀) {v : ℝ} (hv : v ∈ γ.dom) (hreg : R ≤ γ.r v) :
    horizonLoad rs R (γ.r γ.v₀) ≤ v - γ.v₀ := by
  have h := delay_ge hrs γ h0 hv hreg
  have hq : 0 < (R - rs) / (γ.r γ.v₀ - rs) := div_pos (by linarith) (by linarith)
  have hle : (R - rs) / (γ.r γ.v₀ - rs) ≤ exp ((v - γ.v₀) / (2 * rs)) := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hlog := Real.log_le_log hq hle
  rw [Real.log_exp] at hlog
  unfold horizonLoad
  have h2 : 0 < 2 * rs := by positivity
  have := mul_le_mul_of_nonneg_left hlog h2.le
  rw [mul_div_cancel₀ _ h2.ne'] at this
  exact this

variable {rs : ℝ} (hrs : 0 < rs) (E : RadialEmitter rs)
include hrs

/-- **THEOREM** (every registration of a tick waits at least the load). A clock at `R > r_s`
that registers the tick an infalling clock sends at its own time `σ < τh` does so at an advanced
time at least `horizonLoad r_s R (r(σ))` after the tick was sent. -/
theorem registration_delay {R : ℝ} (hR : rs < R) {σ : ℝ} (hσ : σ < E.τh) {v : ℝ}
    (hv : v ∈ (E.signal σ).dom) (hreg : R ≤ (E.signal σ).r v) :
    horizonLoad rs R (E.r σ) ≤ v - (E.signal σ).v₀ := by
  have h0 : rs < (E.signal σ).r (E.signal σ).v₀ := by
    have h := E.infall hσ
    rw [E.cross] at h
    rw [E.signal_start]; exact h
  have := delay_log hrs hR (E.signal σ) h0 hv hreg
  rwa [E.signal_start] at this

/-- **THEOREM** (the horizon's load diverges). If the infalling clock's radius is continuous from
below at its crossing, the delay bound `horizonLoad r_s R (r(σ))` tends to `+∞` as `σ → τh⁻`. -/
theorem horizonLoad_tendsto {R : ℝ} (hR : rs < R)
    (hc : ContinuousWithinAt E.r (Iio E.τh) E.τh) :
    Tendsto (fun σ => horizonLoad rs R (E.r σ)) (𝓝[<] E.τh) atTop := by
  have hgap : Tendsto (fun σ => E.r σ - rs) (𝓝[<] E.τh) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hc.tendsto.sub_const rs
      rwa [E.cross, sub_self] at this
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have := E.infall (show σ < E.τh from hσ)
      rw [E.cross] at this
      exact sub_pos.2 this
  have h1 : Tendsto (fun σ => (R - rs) * (E.r σ - rs)⁻¹) (𝓝[<] E.τh) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hgap).const_mul_atTop (by linarith)
  have h2 := (Real.tendsto_log_atTop.comp h1).const_mul_atTop (by positivity : (0 : ℝ) < 2 * rs)
  refine h2.congr (fun σ => ?_)
  simp only [Function.comp, horizonLoad, div_eq_mul_inv]

/-- **The horizon breakdown.** Labels are the infalling clock's own count; edge its crossing
`τh`; load the advanced-time coordinate `v` that must elapse before any registration at
`R > r_s` (a coordinate, not a `TickCount`; that a static clock at `R` counts in proportion to
`v` is COMPARISON, not formalised)
(`registration_delay`), which diverges at the edge (`horizonLoad_tendsto`). -/
def horizonBreakdown {R : ℝ} (hR : rs < R) (hc : ContinuousWithinAt E.r (Iio E.τh) E.τh) :
    Breakdown where
  edge := E.τh
  load σ := horizonLoad rs R (E.r σ)
  load_tendsto := horizonLoad_tendsto hrs E hR hc

/-- **THEOREM** (a finite wait registers nothing near the crossing). For every finite advanced-time
budget `K` there is an own time `σ₀ < τh` such that no tick sent in `(σ₀, τh)` is registered at
`R > r_s` within `K` of being sent. This complements `record_capped` (under the continuity input):
at each finite advanced-time wait the registered ticks stop short of `τh`. -/
theorem finite_wait_capped {R : ℝ} (hR : rs < R) (hc : ContinuousWithinAt E.r (Iio E.τh) E.τh)
    (K : ℝ) : ∃ σ₀ < E.τh, ∀ σ ∈ Ioo σ₀ E.τh, ∀ v ∈ (E.signal σ).dom,
      R ≤ (E.signal σ).r v → K < v - (E.signal σ).v₀ := by
  obtain ⟨σ₀, hσ₀, h⟩ := (horizonBreakdown hrs E hR hc).no_finite_load K
  exact ⟨σ₀, hσ₀, fun σ hσ v hv hreg =>
    lt_of_lt_of_le (h σ hσ) (registration_delay hrs E hR hσ.2 hv hreg)⟩

end Horizon

/-! ### The horizon's whole: section P's inflow, with an energy -/

section Inflow

open Unification.RegistrationCore.HorizonCollapse Unification.RegistrationCore.Schwarzschild

variable {L : Type*}

/-- The inflow by `k` layers: layer `r` takes the content of layer `r + k`. `inflowFlow 1` is
section P's `inflow`. -/
def inflowFlow (k : ℤ) (x : ℤ → L) : ℤ → L := fun r => x (r + k)

theorem inflowFlow_one (x : ℤ → L) : inflowFlow 1 x = inflow x := rfl

/-- The energy of an inflow state: the sum of a per-layer energy `e` over the layers where it is
nonzero. `finsum` gives `0` when infinitely many layers have nonzero energy, so the
conservation law `inflowEnergy_flow` has content only for states with finitely many excited
layers; no sign or ground condition on `e` is imposed. -/
def inflowEnergy (e : L → ℝ) (x : ℤ → L) : ℝ := ∑ᶠ r, e (x r)

theorem inflowEnergy_flow (e : L → ℝ) (k : ℤ) (x : ℤ → L) :
    inflowEnergy e (inflowFlow k x) = inflowEnergy e x :=
  finsum_comp_equiv (Equiv.addRight k) (f := fun r => e (x r))

/-- **The horizon hand-over.** The description's breakdown is `horizonBreakdown` (Schwarzschild
null rays); the whole is section P's inflow with its energy `inflowEnergy e`. The two halves come
from different developments: no theorem identifies the inflow's steps with the infalling clock's
own count (NOT SHOWN). -/
def horizon {rs : ℝ} (hrs : 0 < rs) (E : RadialEmitter rs) {R : ℝ} (hR : rs < R)
    (hc : ContinuousWithinAt E.r (Iio E.τh) E.τh) (e : L → ℝ) : Handover ℤ (ℤ → L) where
  toBreakdown := horizonBreakdown hrs E hR hc
  flow := inflowFlow
  flow_zero x := by funext r; simp [inflowFlow]
  flow_add a b x := by funext r; simp only [inflowFlow]; congr 1; ring
  energy := inflowEnergy e
  energy_flow := inflowEnergy_flow e

end Inflow

/-! ## §5 The end of the expanding chart -/

section Dust

open Unification.MatterSubstrate.Dust Unification.Geometry.ConformalTime Unification.Geometry

/-- **THEOREM** (the frame density on the region). If the profile is `log(A t² + B t)` above `ε`,
the dust's frame density at a point with `x⁰ > ε` is `N₀ E / (A (x⁰)² + B x⁰)³`. -/
theorem dust_density {f : Profile} {A B ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    (hε : 0 < ε) (hf : ∀ t, ε < t → f.1 t = Real.log (scale A B t)) (N₀ E : ℝ) {x : Vec 4}
    (hx : ε < x 0) : dustT f N₀ E x 0 0 = N₀ * E / scale A B (x 0) ^ 3 := by
  have ha := scale_pos hA hB hAB (hε.trans hx)
  have h := (counts_per_cell f N₀ E 0 x).1
  rw [hf _ hx, show (3 : ℝ) * Real.log (scale A B (x 0)) = ((3 : ℕ) : ℝ) * Real.log (scale A B (x 0))
    by norm_num, Real.exp_nat_mul, Real.exp_log ha] at h
  rw [eq_div_iff (pow_pos ha 3).ne', h]

/-- The chart's load at the label `l = −x⁰`: the frame density `N₀ E / (A l² − B l)³`. The label
runs back along the chart toward its end at `x⁰ = 0`. -/
def dustLoad (A B N₀E : ℝ) (l : ℝ) : ℝ := N₀E / scale A B (-l) ^ 3

/-- **THEOREM** (the frame density diverges at the end of the chart). With `N₀ E > 0`, the load
tends to `+∞` as `l → 0⁻`, i.e. as `x⁰ → 0⁺`. -/
theorem dustLoad_tendsto {A B N₀E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    (hN : 0 < N₀E) : Tendsto (dustLoad A B N₀E) (𝓝[<] 0) atTop := by
  have hs : Tendsto (fun l : ℝ => scale A B (-l) ^ 3) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous (fun l : ℝ => scale A B (-l) ^ 3) := by unfold scale; fun_prop
      have := hcont.tendsto 0
      have h0 : scale A B (-0) ^ 3 = 0 := by simp [scale]
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with l hl
      exact pow_pos (scale_pos hA hB hAB (neg_pos.2 hl)) 3
  refine ((tendsto_inv_nhdsGT_zero.comp hs).const_mul_atTop hN).congr (fun l => ?_)
  simp [dustLoad, div_eq_mul_inv]

/-- **The chart breakdown.** Edge `0` in the label `l = −x⁰`; load the dust's frame density. -/
def dustBreakdown {A B N₀E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B) (hN : 0 < N₀E) :
    Breakdown where
  edge := 0
  load := dustLoad A B N₀E
  load_tendsto := dustLoad_tendsto hA hB hAB hN

/-- **THEOREM** (the chart's breakdown, in all its senses). Take `A, B ≥ 0` with `A + B > 0` and
`α N₀ E = 12 A`, `α R₀ = 3 B²`, `α > 0`, `N₀ E > 0`, `R₀ ≥ 0`.
1. For every `ε > 0` there is a smooth profile on all of `ℝ` that satisfies the field equation
   with this dust and light at every point with `x⁰ > ε` (`exists_profile`, `einstein_dust_light`);
2. no profile satisfies it at every point of `ℝ⁴`, with any `Λ` (`no_global_dust_light`);
3. at every such point the frame density is the chart's load at `l = −x⁰`;
4. the dust's content per unit coordinate volume is `N₀ E` at every point of every profile
   (`counts_per_cell`);
5. the load exceeds every bound near the edge. -/
theorem chart_breakdown {A B α N₀ E R₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 0 < A + B)
    (hα : 0 < α) (hNE : 0 < N₀ * E) (hR₀ : 0 ≤ R₀) (hN : α * (N₀ * E) = 12 * A)
    (hR : α * R₀ = 3 * B ^ 2) :
    (∀ ε > 0, ∃ f : Profile, ∀ x : Vec 4, ε < x 0 →
      einsteinL f 0 x = α • (dustT f N₀ E x + lightT f R₀ x) ∧
        dustT f N₀ E x 0 0 = dustLoad A B (N₀ * E) (-(x 0))) ∧
    (¬ ∃ (f : Profile) (Λ : ℝ), ∀ x, einsteinL f Λ x = α • (dustT f N₀ E x + lightT f R₀ x)) ∧
    (∀ (f : Profile) (x : Vec 4), dustT f N₀ E x 0 0 * Real.exp (3 * f.1 (x 0)) = N₀ * E) ∧
    ∀ K, ∃ l₀ < (0 : ℝ), ∀ l ∈ Ioo l₀ 0, K < dustLoad A B (N₀ * E) l := by
  refine ⟨fun ε hε => ?_, ?_, fun f x => (counts_per_cell f N₀ E R₀ x).1,
    (dustBreakdown hA hB hAB hNE).no_finite_load⟩
  · obtain ⟨f, hf, -⟩ := exists_profile hε hA hB hAB
    refine ⟨f, fun x hx => ⟨einstein_dust_light hε hA hB hAB hf hN hR hx, ?_⟩⟩
    rw [dust_density hA hB hAB hε hf N₀ E hx, dustLoad, neg_neg]
  · rintro ⟨f, Λ, h⟩
    have := (no_global_dust_light f Λ α N₀ E R₀ hα hNE.le hR₀ h).1
    linarith

end Dust

/-! ## §6 Who registers the hand-over -/

section WhoRegisters

open Unification.RegistrationCore Unification.RegistrationCore.ExchangeSpace
open Unification.RegistrationCore.HorizonCollapse Unification.TimeFromReversibleWhole
open Unification.Metatime

variable {L : Type*} [Fintype L] [Nonempty L]

/-- **THEOREM** (the crossing registers for the cut, not for the whole). In section P's inflow,
with at least two layer states:
1. the step is recoverable from the whole's state: the whole can undo it (read with `desc_count_zero_iff`:
   a record of the whole's full state makes no registration);
2. the step is one-way for the cut that reads the horizon layer;
3. that cut's description record ticks at every step after the first;
4. any two distinct states of the whole stay distinct after any number of steps. -/
theorem who_registers (hL : 2 ≤ Fintype.card L) (m₀ : L) :
    Recoverable (inflowWhole (L := L)).T id ∧
    OneWay (inflowWhole (L := L)).T (fun x => x 0) ∧
    (∀ k, 0 < (cutCount inflowWhole (descRecord (fun x : ℤ → L => x 0)) m₀).elapsed
      (k + 1) (k + 1 + 1)) ∧
    ∀ w w' : ℤ → L, w ≠ w' → ∀ n,
      (inflowWhole (L := L)).T^[n] w ≠ (inflowWhole (L := L)).T^[n] w' := by
  have hOW : OneWay (inflowWhole (L := L)).T (fun x => x 0) := by
    obtain ⟨w, w', hne, hall⟩ := inflow_lostForever (L := L) hL
    exact ⟨w, w', hne, by simpa using hall 1 le_rfl⟩
  refine ⟨⟨inflow.symm, fun w => inflow.symm_apply_apply w⟩, hOW, fun k =>
    (desc_tick_iff_oneWay inflowWhole inflow.surjective _ m₀ k).2 hOW,
    fun w w' hne n h => hne (inflow.injective.iterate n h)⟩

open Unification.PrimeOrbitStates in
/-- **THEOREM** (the prime-sector continuation is registered by no mode cut). For every finite set
of modes `s` and every label `t`, the log-frequency rotation is recoverable for the cut that
reads the modes in `s`, so it is not one-way for that cut; and two states that agree on `s`
agree on `s` at every label. The rotation moves no content between modes. -/
theorem prime_cut_closed (s : Finset ℕ) (t : ℝ) :
    Recoverable (evolve t) (fun x : State => fun n : s => (x : ℕ → ℂ) n) ∧
    ¬ OneWay (evolve t) (fun x : State => fun n : s => (x : ℕ → ℂ) n) ∧
    ∀ x x' : State, (∀ n ∈ s, (x : ℕ → ℂ) n = (x' : ℕ → ℂ) n) →
      ∀ n ∈ s, (evolve t x : ℕ → ℂ) n = (evolve t x' : ℕ → ℂ) n := by
  have hrec : Recoverable (evolve t) (fun x : State => fun n : s => (x : ℕ → ℂ) n) := by
    refine ⟨fun y n => rotation (-t) n • y n, fun w => funext fun n => ?_⟩
    exact congrArg (fun z : State => (z : ℕ → ℂ) n) (evolve_inverse t w)
  refine ⟨hrec, (recoverable_iff_not_oneWay _ _).1 hrec, fun x x' h n hn => ?_⟩
  change rotation t n • (x : ℕ → ℂ) n = rotation t n • (x' : ℕ → ℂ) n
  rw [h n hn]

end WhoRegisters

/-! ## §7 What crosses is carried by modes the description never reads again -/

section Diffraction

open Unification.RegistrationCore Unification.RegistrationCore.HorizonCollapse
open Unification.RegistrationCore.LightSubstrate Unification.TimeFromReversibleWhole
open Unification.Metatime

variable {L : Type}

/-- The description's cut at the horizon: the outside layers `n ≥ 0`. -/
def outsideCut (x : ℤ → L) : ℕ → L := fun n => x n

/-- **THEOREM**. The outside layers are closed under the inflow: their next state is a function
of their present state alone. -/
theorem outside_closed : Closed (inflowWhole (L := L)) outsideCut (fun y n => y (n + 1)) := by
  intro w
  funext n
  show w ((n : ℤ) + 1) = w ((n + 1 : ℕ) : ℤ)
  push_cast; rfl

/-- **THEOREM** (behind the horizon, unread and kept). Two states of the inflow that agree on the
outside layers give every record that reads the outside (any finite memory, any update) the same
history at every step (`record_blind_iff`); if they differ, the whole keeps them distinct at every
step. -/
theorem behind_unread_kept {w w' : ℤ → L} (hout : ∀ n : ℕ, w n = w' n) :
    (∀ (O M : Type) [Fintype M] (C : FiniteCut (ℕ → L) O M) (m₀ : M) (t : ℕ),
      recordAtF inflowWhole (pull C outsideCut) m₀ t w =
        recordAtF inflowWhole (pull C outsideCut) m₀ t w') ∧
    (w ≠ w' → ∀ n, (inflowWhole (L := L)).T^[n] w ≠ (inflowWhole (L := L)).T^[n] w') := by
  have hk : ∀ k, outsideCut ((inflowWhole (L := L)).T^[k] w) =
      outsideCut ((inflowWhole (L := L)).T^[k] w') :=
    closed_blind outside_closed (funext hout)
  have hb := record_blind_iff (inflowWhole (L := L)) outsideCut w w'
  exact ⟨hb.1.2 (hb.2.2 hk), fun hne n h => hne (inflow.injective.iterate n h)⟩

/-- **THEOREM** (a crossing diffracts). Let two states of the inflow differ at the horizon layer
and nowhere else. Then the outside cut tells them apart now; one step later, every record that
reads the outside holds the same history from both, at every later step; and the whole keeps
them distinct at every step. -/
theorem crossing_diffracts {w w' : ℤ → L} (h0 : w 0 ≠ w' 0) (hrest : ∀ r, r ≠ 0 → w r = w' r) :
    outsideCut w ≠ outsideCut w' ∧
    (∀ (O M : Type) [Fintype M] (C : FiniteCut (ℕ → L) O M) (m₀ : M) (t : ℕ),
      recordAtF inflowWhole (pull C outsideCut) m₀ t ((inflowWhole (L := L)).T w) =
        recordAtF inflowWhole (pull C outsideCut) m₀ t ((inflowWhole (L := L)).T w')) ∧
    ∀ n, (inflowWhole (L := L)).T^[n] w ≠ (inflowWhole (L := L)).T^[n] w' := by
  have hne : w ≠ w' := fun h => h0 (by rw [h])
  refine ⟨fun h => h0 (congrFun h 0), (behind_unread_kept (fun n => ?_)).1,
    fun n h => hne (inflow.injective.iterate n h)⟩
  show w ((n : ℤ) + 1) = w' ((n : ℤ) + 1)
  exact hrest _ (by omega)

end Diffraction

/-! ## §8 Premise 19 and the boundary record -/

section NoInterior

open Unification.RegistrationCore.BoundaryRecord

variable {E O : Type*}

/-- **The lead's reading of premise 19** ("a horizon has no interior: the 3+1 structure breaks
down there"), stated on section R's storage graph. Space is exchange that leaves no record
(premise 18), so a 3+1 region behind the horizon would be exchange among what crossed. The
reading: no entry of the record has an exchange link to an entry behind it. This is a reading of
the author's words by the lead, not the author's formalisation. -/
def NoContinuation (st : Storage E O) : Prop := ∀ e, st.behind e = ∅

/-- **THEOREM**. Section R's `NoInterior` is the reading of premise 19 together with exactly one
outside link per entry. -/
theorem noInterior_iff (st : Storage E O) :
    st.NoInterior ↔ NoContinuation st ∧ ∀ e, (st.out e).card = 1 :=
  ⟨fun h => ⟨fun e => (h e).2, fun e => (h e).1⟩, fun h e => ⟨h.2 e, h.1 e⟩⟩

/-- **THEOREM** (the reading does not force `NoInterior`). There is a storage with no link behind
any entry whose single entry has no outside link (it holds `0` links for `1` entry), and one whose
single entry has two (it holds `2`). Neither satisfies `NoInterior`; in both, the links held
differ from the entries, so `L_t = L₀ + Σ crossed` (`links_eq_start_add_crossed`) does not follow
from the reading of premise 19. -/
theorem noContinuation_not_noInterior :
    (∃ st : Storage Unit Unit, NoContinuation st ∧ ¬ st.NoInterior ∧
      st.links = 0 ∧ Fintype.card Unit = 1) ∧
    (∃ st : Storage Unit Bool, NoContinuation st ∧ ¬ st.NoInterior ∧
      st.links = 2 ∧ Fintype.card Unit = 1) := by
  refine ⟨⟨⟨fun _ => ∅, fun _ => ∅⟩, fun _ => rfl, fun h => ?_, by simp [Storage.links], rfl⟩,
    ⟨⟨fun _ => Finset.univ, fun _ => ∅⟩, fun _ => rfl, fun h => ?_, by simp [Storage.links],
      rfl⟩⟩
  · have := (h ()).1; simp at this
  · have := (h ()).1; simp at this

end NoInterior

/-! ## §9 From the horizon back to the fluid: an area bound on the wavenumber cut -/

section Wavenumber

open Unification.RegistrationCore Unification.RegistrationCore.ExchangeSpace
open Unification.RegistrationCore.HorizonCollapse Unification.TimeFromReversibleWhole
open Unification.LerayRegistration

/-- **THEOREM** (section P's area bound, on wavenumbers). Read the modes of a flow at wavenumbers
`k ∈ ℤ³` and let the cut hold the box `[0, N)³`, `N ≥ 2`. Under any exchange of mode contents that
moves content by at most one unit in each wavenumber component (`Local`), the cut's description
record merges at most `6 N² log₂ |S|` bits a step: the box's shell, not its `N³` modes. This is
`area_not_volume` at `d + 1 = 3`, read on wavenumbers. Locality in wavenumber space is a
condition: a triad couples `p`, `q` and `p + q`, which need not be neighbours. -/
theorem wavenumber_area {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {N : ℕ}
    (hN : 2 ≤ N) (m₀ : box 3 N → S) (k : ℕ) (σ : Equiv.Perm (Fin 3 → ℤ)) (hσ : Local σ) :
    stepMergedBits (exchangeWhole (S := S) σ).toForwardWhole (descRecord (ExchangeSpace.restrict (box 3 N)))
      m₀ (k + 1) ≤ (6 * N ^ 2 : ℕ) * Real.logb 2 (Fintype.card S) := by
  have h := (area_not_volume (d := 2) hN m₀ k).1 σ hσ
  have e : (2 * (2 + 1) * N ^ 2 : ℕ) = 6 * N ^ 2 := by ring
  rwa [e] at h

/-- **THEOREM** (arithmetic). If `κ N³` registrations are needed per unit coordinate time and one
step registers at most `6 N² b`, then at least `κ N / (6 b)` steps are needed per unit coordinate
time. -/
theorem steps_from_area {κ N b s : ℝ} (hN : 0 < N) (hb : 0 < b)
    (h : κ * N ^ 3 ≤ s * (6 * N ^ 2 * b)) : κ * N / (6 * b) ≤ s := by
  rw [div_le_iff₀ (by positivity)]
  have hN2 : 0 < N ^ 2 := by positivity
  by_contra hc
  push Not at hc
  have h1 := mul_lt_mul_of_pos_right hc hN2
  have e1 : κ * N * N ^ 2 = κ * N ^ 3 := by ring
  have e2 : s * (6 * N ^ 2 * b) = s * (6 * b) * N ^ 2 := by ring
  linarith

/-- **THEOREM** (the steps per unit coordinate time diverge at a Leray blowup). Let `s t` be the
steps per unit coordinate time of a local exchange on the wavenumber box of side
`N(t) = L ‖u(t)‖_∞ / ν`, each step registering at most the shell `6 N² b`, and let the steps meet
Premise P's demand `κ N³`. Then `s t ≥ (κ L A/(6 b ν)) (T★ − t)^{-1/2}` on `[0, T★)` and
`s t → ∞` as `t → T★⁻`. -/
theorem steps_diverge (F : LerayBlowup) {L κ b : ℝ} (hL : 0 < L) (hκ : 0 < κ) (hb : 0 < b)
    (s : ℝ → ℝ)
    (h : ∀ t ∈ Ico 0 F.T, κ * (L * F.U t / F.ν) ^ 3 ≤ s t * (6 * (L * F.U t / F.ν) ^ 2 * b)) :
    (∀ t ∈ Ico 0 F.T, κ * (L * F.A / F.ν) / (6 * b) * (F.T - t) ^ (-(1 / 2 : ℝ)) ≤ s t) ∧
      Tendsto s (𝓝[<] F.T) atTop := by
  have hlow : ∀ t ∈ Ico 0 F.T,
      κ * (L * F.A / F.ν) / (6 * b) * (F.T - t) ^ (-(1 / 2 : ℝ)) ≤ s t := by
    intro t ht
    have hgap : 0 < F.T - t := sub_pos.2 ht.2
    have hp : 0 < (F.T - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hgap _
    have hU : F.A * (F.T - t) ^ (-(1 / 2 : ℝ)) ≤ F.U t := F.leray t ht
    have hUpos : 0 < F.U t := lt_of_lt_of_le (mul_pos F.A_pos hp) hU
    have hN : 0 < L * F.U t / F.ν := div_pos (mul_pos hL hUpos) F.ν_pos
    have h1 := steps_from_area hN hb (h t ht)
    refine le_trans ?_ h1
    have : κ * (L * F.A / F.ν) / (6 * b) * (F.T - t) ^ (-(1 / 2 : ℝ)) =
        κ * (L * (F.A * (F.T - t) ^ (-(1 / 2 : ℝ))) / F.ν) / (6 * b) := by ring
    rw [this]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hκ.le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU hL.le) F.ν_pos.le
  have hc : 0 < κ * (L * F.A / F.ν) / (6 * b) := by
    have := F.A_pos; have := F.ν_pos; positivity
  have hpow : Tendsto (fun t => (F.T - t) ^ (-(1 / 2 : ℝ))) (𝓝[<] F.T) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp
      Unification.MetatimeClock.tendsto_remaining_nhdsLT
  refine ⟨hlow, tendsto_atTop_mono' _ ?_ (hpow.const_mul_atTop hc)⟩
  filter_upwards [Ioo_mem_nhdsLT F.T_pos] with t ht
  exact hlow t ⟨ht.1.le, ht.2⟩

end Wavenumber

end Unification.OneHandover

#print axioms Unification.OneHandover.Breakdown.no_finite_load
#print axioms Unification.OneHandover.Breakdown.load_unbounded
#print axioms Unification.OneHandover.Breakdown.covered_below
#print axioms Unification.OneHandover.Handover.whole_continues
#print axioms Unification.OneHandover.Handover.handover
#print axioms Unification.OneHandover.fluid
#print axioms Unification.OneHandover.normModes_norm_sq
#print axioms Unification.OneHandover.normModes_active
#print axioms Unification.OneHandover.handover_fixed_energy
#print axioms Unification.OneHandover.peak_sq_le
#print axioms Unification.OneHandover.in_phase_attains
#print axioms Unification.OneHandover.modes_ge
#print axioms Unification.OneHandover.modes_from_energy
#print axioms Unification.OneHandover.delay_ge
#print axioms Unification.OneHandover.delay_log
#print axioms Unification.OneHandover.registration_delay
#print axioms Unification.OneHandover.horizonLoad_tendsto
#print axioms Unification.OneHandover.horizonBreakdown
#print axioms Unification.OneHandover.finite_wait_capped
#print axioms Unification.OneHandover.inflowEnergy_flow
#print axioms Unification.OneHandover.horizon
#print axioms Unification.OneHandover.dust_density
#print axioms Unification.OneHandover.dustLoad_tendsto
#print axioms Unification.OneHandover.dustBreakdown
#print axioms Unification.OneHandover.chart_breakdown
#print axioms Unification.OneHandover.who_registers
#print axioms Unification.OneHandover.prime_cut_closed
#print axioms Unification.OneHandover.outside_closed
#print axioms Unification.OneHandover.behind_unread_kept
#print axioms Unification.OneHandover.crossing_diffracts
#print axioms Unification.OneHandover.noInterior_iff
#print axioms Unification.OneHandover.noContinuation_not_noInterior
#print axioms Unification.OneHandover.wavenumber_area
#print axioms Unification.OneHandover.steps_from_area
#print axioms Unification.OneHandover.steps_diverge
