import Unification.LerayRegistration
import Unification.HilbertHydrodynamics.OrbitSector

/-!
# Hand-over at blowup: the prime-oscillator sector carries what the clocked model cannot

`LerayRegistration` shows that, under Leray's bound and Premise P, a three-dimensional clocked
model of a Navier–Stokes blowup needs more than any fixed number of degrees of freedom as
`t → T★⁻` (`no_fixed_dimension`, `modeCount_tendsto`). `HilbertSpine.OrbitSector` embeds the
prime-rooted oscillators in the same Fourier field. Each state lifts to a real, divergence-free
field (`lift_physical`) of energy `2‖x‖²` (`lift_energy`). Mode `n` turns at the frequency `log n`
(`ray_rate`), a sum of prime frequencies `log p` by unique factorisation. Every Galerkin advection
term between two lifted fields vanishes (`advection_zero`). One time sequence returns every
state (`simultaneous_return`).

**THEOREM.**
* `prime_sector_modes`: for every `n` the prime sector holds a physical field with `n` active
  modes, energy `2n`, and zero Galerkin advection under every truncation, rate and time.
* `handover`: at every coordinate time `t < T★`, the prime sector holds a field with at least
  `modeCount F L t` active modes, with finite energy and zero advection. Its dynamics is the
  log-frequency rotation, and it returns along a single time sequence for every state.

**READING.** The clocked three-dimensional model runs out of degrees of freedom at the blowup.
The prime-oscillator description does not. It supplies any number of degrees of freedom at
finite energy. Its quadratic coupling vanishes, so nothing in it concentrates, and it recurs
instead of blowing up. In the programme's terms, this is the higher-dimensional description that
takes over where the three-dimensional shadow ends.

**What is not shown.** No theorem here maps a particular blowing-up flow into the prime sector,
or derives its continuation there. The result is the capacity statement: the sector can carry
every mode budget the clocked model demands, with none of the mechanism that makes the clocked
model blow up.
-/

noncomputable section

namespace HilbertSpine.BlowupHandover

open Unification Unification.PrimeOrbitStates Unification.OnsagerFlux
open Unification.RecordAnomalyD PrimeFlow Filter HilbertSpine.OrbitSector
open Unification.LerayRegistration
open scoped Topology

/-- The prime-sector state with unit amplitude on the first `n` oscillators. -/
def firstModes (n : ℕ) : State := ∑ m ∈ Finset.range n, lp.single 2 m (1 : ℂ)

theorem firstModes_apply (n m : ℕ) :
    (firstModes n : ℕ → ℂ) m = if m < n then 1 else 0 := by
  unfold firstModes
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range]

theorem firstModes_active {n m : ℕ} (hm : m < n) : (firstModes n : ℕ → ℂ) m ≠ 0 := by
  rw [firstModes_apply, if_pos hm]; exact one_ne_zero

theorem firstModes_norm_sq (n : ℕ) : ‖firstModes n‖ ^ 2 = n := by
  have h := lp.norm_sum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num)
    (fun _ => (1 : ℂ)) (Finset.range n)
  simp only [ENNReal.toReal_ofNat, norm_one, Real.one_rpow, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at h
  unfold firstModes
  rw [← h]
  norm_cast

/-- **THEOREM**. For every `n`, the prime sector holds a physical field with `n` active modes,
energy `2n`, and zero Galerkin advection under every truncation, rate and time. -/
theorem prime_sector_modes (n : ℕ) :
    ∃ x : State, (∀ m < n, (x : ℕ → ℂ) m ≠ 0) ∧ physical (liftField x) ∧
      ‖liftField x‖ ^ 2 = 2 * n ∧
      ∀ (T : Triads.Truncation) (ω ν : Wave → ℝ) (s t : ℝ),
        Triads.navierQuad T (sample T (flow ω s (liftField x)))
          (sample T (flow ν t (liftField x))) = 0 :=
  ⟨firstModes n, fun _ hm => firstModes_active hm, lift_physical _,
    by rw [lift_energy, firstModes_norm_sq],
    fun T ω ν s t => advection_zero T ω ν s t _ _⟩

/-- **THEOREM** (hand-over). At every coordinate time before `T★`, the prime sector holds a
physical field with at least `modeCount F L t` active modes, finite energy and zero Galerkin
advection. On that sector the flow at the prime-rooted rates reads back as the log-frequency
rotation (`read_flow`), and one time sequence returns every state. -/
theorem handover (F : LerayBlowup) {L : ℝ} (hL : 0 < L) :
    Tendsto (modeCount F L) (𝓝[<] F.T) atTop ∧
    (∀ t ∈ Set.Ico 0 F.T, ∃ (n : ℕ) (x : State), modeCount F L t ≤ n ∧
      (∀ m < n, (x : ℕ → ℂ) m ≠ 0) ∧ physical (liftField x) ∧ ‖liftField x‖ ^ 2 = 2 * n ∧
      ∀ (T : Triads.Truncation) (ω ν : Wave → ℝ) (s r : ℝ),
        Triads.navierQuad T (sample T (flow ω s (liftField x)))
          (sample T (flow ν r (liftField x))) = 0) ∧
    (∀ (r : ℝ) (u : Field), read (flow rate r u) = evolve r (read u)) ∧
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧
      ∀ x : State, Tendsto (fun k => evolve (τ k) x) atTop (𝓝 x) := by
  refine ⟨modeCount_tendsto F hL, fun t _ => ?_, read_flow, simultaneous_return⟩
  obtain ⟨x, hx⟩ := prime_sector_modes ⌈modeCount F L t⌉₊
  exact ⟨_, x, Nat.le_ceil _, hx⟩

end HilbertSpine.BlowupHandover

#print axioms HilbertSpine.BlowupHandover.firstModes_apply
#print axioms HilbertSpine.BlowupHandover.firstModes_norm_sq
#print axioms HilbertSpine.BlowupHandover.prime_sector_modes
#print axioms HilbertSpine.BlowupHandover.handover
