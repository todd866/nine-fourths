import Unification.BlowupHandover
import Unification.RegistrationCoreSchwarzschild
import Unification.RegistrationHeat.WitnessDust
import Unification.RegistrationHeat.BoundaryRecord

/-!
# One hand-over: the horizon, the Navier–Stokes blowup and the end of the expanding chart

Premise 19 (author, 19 December 2026): a horizon having no interior is a breakdown of the 3+1
structure, the same as the singularity in Navier–Stokes; it does not mean anything ends, the
dimensional structure diffracts into the high-dimensional substrate. This module extracts what
three existing developments share, as one structure, and proves which statements carry across.

**§1 The structure.** `Breakdown`: labels `ℝ` along the whole's change (a label, not a time), an
`edge`, and a `load`: what the clocked 3+1 description must carry to hold at a label. Its one
axiom is that the load tends to `+∞` as the label approaches the edge from below. `Handover`
adds the whole: a reversible flow on a state type `W`, indexed by an additive group `G`, with an
energy the flow conserves. Nothing in the structure says what happens at the edge; the
theorems below say it.
* `Breakdown.no_finite_load` (THEOREM): for every bound `K` there is a label `l₀ < edge` past
  which every label needs a load above `K`. No description of bounded load reaches the edge.
* `Handover.whole_continues` (THEOREM): every step of the whole, of any size, is undone by the
  opposite step, is injective, and keeps the energy.

**§2 The fluid instance** (`fluid`). Edge `T★`, load `modeCount` (`LerayRegistration`, from
Leray's lower bound and Premise P), whole the prime-oscillator sector with the log-frequency
rotation (`PrimeOrbitStates.evolve`), energy `‖x‖²`. Every field is an existing theorem.
* `normModes`, `handover_fixed_energy` (THEOREM): the prime sector carries every mode budget the
  clocked model demands at a FIXED energy (lifted energy exactly `2`), with zero Galerkin
  advection. `BlowupHandover.handover` used unit amplitudes, whose energy `2n` grows with the
  budget; this removes that growth (premise 12 in the continuation).

**§3 Premise 12 as a theorem** (step 2(b), fluid). `peak_sq_le` (THEOREM): for any finite family
of amplitudes, `(∑ ‖aₖ‖)² ≤ N · ∑ ‖aₖ‖²`; `in_phase_attains` (THEOREM): equal amplitudes attain
it. So a peak `P` at energy `E` needs at least `P²/E` modes, and only modes adding in phase reach
the bound. `PeakDescription` (NAMED HYPOTHESIS): a finite-mode description of a Leray blowup
whose ℓ¹ amplitude bounds the peak speed (the triangle inequality for a Fourier sum) and whose
energy is at most `E` (the Leray–Hopf energy inequality). `modes_from_energy` (THEOREM): its
modes number at least `A² / (E (T★ − t))`, and tend to infinity. This bound uses no Premise P.
-/

noncomputable section

namespace Unification.OneHandover

open Set Filter Real
open scoped Topology

/-! ## §1 The structure -/

/-- **A breakdown of the clocked description.** Labels are positions along the whole's change; a
label is not a time. `load l` is what the clocked 3+1 description must carry to hold at the label
`l`: degrees of freedom, outside advanced time before a registration, a frame density. The one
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
a Fourier sum) and the energy is at most `E` (the Leray–Hopf energy inequality, standard). -/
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
`τh`; load the outside advanced time any registration at `R > r_s` must wait
(`registration_delay`), which diverges at the edge (`horizonLoad_tendsto`). -/
def horizonBreakdown {R : ℝ} (hR : rs < R) (hc : ContinuousWithinAt E.r (Iio E.τh) E.τh) :
    Breakdown where
  edge := E.τh
  load σ := horizonLoad rs R (E.r σ)
  load_tendsto := horizonLoad_tendsto hrs E hR hc

/-- **THEOREM** (a finite wait registers nothing near the crossing). For every finite advanced-time
budget `K` there is an own time `σ₀ < τh` such that no tick sent in `(σ₀, τh)` is registered at
`R > r_s` within `K` of being sent. This sharpens `record_capped`: at each finite outside wait
the record stops short of `τh`, not only at it. -/
theorem finite_wait_capped {R : ℝ} (hR : rs < R) (hc : ContinuousWithinAt E.r (Iio E.τh) E.τh)
    (K : ℝ) : ∃ σ₀ < E.τh, ∀ σ ∈ Ioo σ₀ E.τh, ∀ v ∈ (E.signal σ).dom,
      R ≤ (E.signal σ).r v → K < v - (E.signal σ).v₀ := by
  obtain ⟨σ₀, hσ₀, h⟩ := (horizonBreakdown hrs E hR hc).no_finite_load K
  exact ⟨σ₀, hσ₀, fun σ hσ v hv hreg =>
    lt_of_lt_of_le (h σ hσ) (registration_delay hrs E hR hσ.2 hv hreg)⟩

end Horizon

/-! ### The horizon's whole: section P's inflow, with a finite energy -/

section Inflow

open Unification.RegistrationCore.HorizonCollapse Unification.RegistrationCore.Schwarzschild

variable {L : Type*}

/-- The inflow by `k` layers: layer `r` takes the content of layer `r + k`. `inflowFlow 1` is
section P's `inflow`. -/
def inflowFlow (k : ℤ) (x : ℤ → L) : ℤ → L := fun r => x (r + k)

theorem inflowFlow_one (x : ℤ → L) : inflowFlow 1 x = inflow x := rfl

/-- The energy of an inflow state: the sum of a per-layer energy `e` over the layers where it is
nonzero (`finsum`; a state with finitely many excited layers over a zero-energy ground). -/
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
runs back along the chart toward its end at `x⁰ = 0`; a label is not a time. -/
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
4. the dust's content per coordinate cell is `N₀ E` at every point of every profile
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
