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
