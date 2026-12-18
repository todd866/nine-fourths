import Unification.PrimeRefundRoute

/-!
# Transferring excess energy with a compensating low mode

Fix one unit of total action and base frequency ω. At each higher
frequency ν, the real coordinate u is a signed amplitude in units
of square root of excess energy, so its action is u²/(ν-ω).
The base action is the remainder. The two high coordinates rotate
by the same reversible scattering law as the refund channel.

The theorem concerns this reduced model. No external switching cost,
low phase dynamics or fluid equation is supplied.
-/
noncomputable section
namespace Unification.PrimeTransport.Exchange

open Real Filter Topology

variable (ω μ ν E t : ℝ) (z : ℝ × ℝ)

def excess := z.1 ^ 2 + z.2 ^ 2

def highAction := carried ω (z.1 ^ 2) μ + carried ω (z.2 ^ 2) ν

def baseAction := 1 - highAction ω μ ν z

def triadEnergy := ω * baseAction ω μ ν z +
  μ * carried ω (z.1 ^ 2) μ + ν * carried ω (z.2 ^ 2) ν

theorem triad_action :
    baseAction ω μ ν z + highAction ω μ ν z = 1 := sub_add_cancel _ _

theorem triad_ledger (hμ : ω < μ) (hν : ω < ν) :
    triadEnergy ω μ ν z = ω + excess z := by
  have hu := (split_unique ω (z.1 ^ 2) μ _ hμ).mpr rfl
  have hv := (split_unique ω (z.2 ^ 2) ν _ hν).mpr rfl
  unfold triadEnergy baseAction highAction excess
  linarith

theorem triad_group (s : ℝ) :
    scatter (t+s) z = scatter t (scatter s z) := by
  ext <;> simp only [scatter, cos_add, sin_add] <;> ring

theorem triad_ode :
    HasDerivAt (fun r => (scatter r z).1) (-(scatter t z).2) t ∧
    HasDerivAt (fun r => (scatter r z).2) (scatter t z).1 t := by
  constructor
  · refine (((hasDerivAt_cos t).mul_const z.1).sub
      ((hasDerivAt_sin t).mul_const z.2)).congr_deriv ?_
    simp only [scatter]
    ring
  · refine (((hasDerivAt_sin t).mul_const z.1).add
      ((hasDerivAt_cos t).mul_const z.2)).congr_deriv ?_
    simp only [scatter]
    ring

theorem triad_conserved (hμ : ω < μ) (hν : ω < ν) :
    triadEnergy ω μ ν (scatter t z) = triadEnergy ω μ ν z := by
  rw [triad_ledger _ _ _ _ hμ hν, triad_ledger _ _ _ _ hμ hν]
  exact congrArg (ω + ·) (scatter_energy t z)

theorem action_control {R : ℝ} (hr : 0 < R) (hμ : ω + R ≤ μ) (hν : ω + R ≤ ν) :
    0 ≤ highAction ω μ ν z ∧ highAction ω μ ν z ≤ excess z / R := by
  unfold highAction excess carried
  have hm : R ≤ μ - ω := by linarith
  have hn : R ≤ ν - ω := by linarith
  rw [add_div]
  exact ⟨add_nonneg (div_nonneg (sq_nonneg _) (hr.le.trans hm))
    (div_nonneg (sq_nonneg _) (hr.le.trans hn)),
    add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) hr hm)
      (div_le_div_of_nonneg_left (sq_nonneg _) hr hn)⟩

def launch := scatter t (√E, 0)

theorem launch_excess (hE : 0 ≤ E) : excess (launch E t) = E := by
  unfold excess launch
  rw [scatter_energy]
  simp [sq_sqrt hE]

theorem launch_physical (hE : 0 < E) (hμ : ω + E ≤ μ) (hν : ω + E ≤ ν) :
    0 ≤ baseAction ω μ ν (launch E t) ∧ baseAction ω μ ν (launch E t) ≤ 1 ∧
    triadEnergy ω μ ν (launch E t) = ω + E := by
  obtain ⟨hl,hu⟩ := action_control ω μ ν (launch E t) hE hμ hν
  rw [launch_excess _ _ hE.le, div_self hE.ne'] at hu
  refine ⟨sub_nonneg.mpr hu, sub_le_self _ hl, ?_⟩
  rw [triad_ledger _ _ _ _ (by linarith) (by linarith), launch_excess _ _ hE.le]

theorem launch_ends (hE : 0 ≤ E) :
    launch E 0 = (√E,0) ∧ launch E (π/2) = (0,√E) ∧
    highAction ω μ ν (launch E 0) = carried ω E μ ∧
    highAction ω μ ν (launch E (π/2)) = carried ω E ν := by
  simp [launch, scatter, highAction, carried, sq_sqrt hE]

/-- The old high mode is empty at the next launch. The new high
mode and the base retain exactly their boundary values. -/
theorem stages_agree (ξ : ℝ) (hE : 0 ≤ E) :
    (launch E (π/2)).1 = 0 ∧ (launch E 0).2 = 0 ∧
    (launch E (π/2)).2 = (launch E 0).1 ∧
    baseAction ω μ ν (launch E (π/2)) = baseAction ω ν ξ (launch E 0) := by
  obtain ⟨ho,he,_,hf⟩ := launch_ends ω μ ν E hE
  refine ⟨by rw [he], by rw [ho], by rw [he,ho], ?_⟩
  rw [baseAction, baseAction, hf, (launch_ends ω ν ξ E hE).2.2.1]

variable (p : ℕ → Nat.Primes)

def stageAction (n : ℕ) (s : ℝ) :=
  highAction ω (logPrice p n) (logPrice p (n+1)) (launch E s)

theorem late_stages (hp : Function.Injective p) (hE : 0 < E) :
    ∀ᶠ n in atTop, ∀ s : ℝ,
      0 ≤ 1 - stageAction ω E p n s ∧ 1 - stageAction ω E p n s ≤ 1 ∧
      triadEnergy ω (logPrice p n) (logPrice p (n+1)) (launch E s) = ω + E := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((price_escape p hp).eventually (eventually_ge_atTop (ω + E)))
  exact eventually_atTop.mpr ⟨N, fun n hn s =>
    launch_physical ω _ _ E s hE (hN n hn) (hN (n+1) (by omega))⟩

theorem uniform_stage_bound (hp : Function.Injective p) (hE : 0 < E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s : ℝ, 0 ≤ stageAction ω E p n s ∧ stageAction ω E p n s < ε := by
  let R := E / (ε/2)
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((price_escape p hp).eventually (eventually_ge_atTop (ω + R)))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro s
  obtain ⟨hl,hu⟩ := action_control ω _ _ (launch E s) hr (hN n hn) (hN (n+1) (by omega))
  rw [launch_excess _ _ hE.le] at hu
  have hquot : E / R = ε / 2 := by unfold R; field_simp
  rw [hquot] at hu
  exact ⟨hl,hu.trans_lt (half_lt_self hε)⟩

/-- No choice of where to sample each successive transfer changes
the limit of either the total high action or its bare energy. -/
theorem cascade_limits (hp : Function.Injective p) (hE : 0 < E) (s : ℕ → ℝ) :
    Tendsto (fun n => stageAction ω E p n (s n)) atTop (𝓝 0) ∧
    Tendsto (fun n => logPrice p n * carried ω ((launch E (s n)).1 ^ 2) (logPrice p n) +
      logPrice p (n+1) * carried ω ((launch E (s n)).2 ^ 2) (logPrice p (n+1)))
      atTop (𝓝 E) := by
  have hz : Tendsto (fun n => stageAction ω E p n (s n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform_stage_bound ω E p hp hE hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn (s n)).1]
    exact (hn (s n)).2
  refine ⟨hz, ?_⟩
  have ht : Tendsto (fun n => E + ω * stageAction ω E p n (s n)) atTop (𝓝 E) := by
    simpa using (hz.const_mul ω).const_add E
  apply ht.congr'
  filter_upwards [late_stages ω E p hp hE] with n hn
  have he := (hn (s n)).2.2
  unfold triadEnergy baseAction at he
  unfold stageAction
  linarith only [he]

/-- The low mode must participate when the high frequencies differ. -/
theorem fixed_base_obstruction (hE : 0 < E) (hμ : ω < μ) (hν : ω < ν)
    (hd : μ ≠ ν) :
    baseAction ω μ ν (launch E 0) ≠ baseAction ω μ ν (launch E (π/2)) := by
  obtain ⟨_,_,hi,hf⟩ := launch_ends ω μ ν E hE.le
  unfold baseAction
  rw [hi,hf]
  intro he
  have heq : E / (μ-ω) = E / (ν-ω) := by
    unfold carried at he
    linarith only [he]
  have ha := (div_eq_div_iff (sub_pos.mpr hμ).ne' (sub_pos.mpr hν).ne').mp heq
  exact hd (by linarith only [mul_left_cancel₀ hE.ne' ha])

end Unification.PrimeTransport.Exchange

#print axioms Unification.PrimeTransport.Exchange.triad_action
#print axioms Unification.PrimeTransport.Exchange.triad_ledger
#print axioms Unification.PrimeTransport.Exchange.triad_group
#print axioms Unification.PrimeTransport.Exchange.triad_ode
#print axioms Unification.PrimeTransport.Exchange.triad_conserved
#print axioms Unification.PrimeTransport.Exchange.action_control
#print axioms Unification.PrimeTransport.Exchange.launch_excess
#print axioms Unification.PrimeTransport.Exchange.launch_physical
#print axioms Unification.PrimeTransport.Exchange.launch_ends
#print axioms Unification.PrimeTransport.Exchange.stages_agree
#print axioms Unification.PrimeTransport.Exchange.late_stages
#print axioms Unification.PrimeTransport.Exchange.uniform_stage_bound
#print axioms Unification.PrimeTransport.Exchange.cascade_limits
#print axioms Unification.PrimeTransport.Exchange.fixed_base_obstruction
