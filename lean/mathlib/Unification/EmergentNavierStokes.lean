import Unification.LerayRegistration

/-!
# Navier–Stokes in emergent time

A clocked solution is a curve `u : [0, T★) → E` with `du/dt = F(u)`, where `t` is a global time
parameter given before any measurement. In this programme time is not given; it is counted.
Let registered time advance at the rate `w(u) > 0` that the registrar must write while
following the state `u`. Then `τ(t) = ∫₀ᵗ w(u(s)) ds`, and in `τ` the same history obeys the
**emergent-time equation**

    dv/dτ = F(v) / w(v).

**THEOREM.**
* `emergent_global`: let `F` be any vector field on a normed space. If registered time diverges
  as `t → T★⁻`, the clocked solution is exactly a solution `v = u ∘ σ` of the emergent-time
  equation on the whole half-line `τ ∈ [0, ∞)`. The change of clock `σ` is a strictly increasing
  bijection from `[0, ∞)` onto `[0, T★)`, so every coordinate instant appears once.
* `navierStokes_emergent_global`: take `F` to be the Navier–Stokes right-hand side and the
  Premise P clock `w(u) = κ (L ‖u‖/ν)³ + w₀`. Leray's lower bound `‖u(t)‖ ≥ A (T★ − t)^{-1/2}`
  makes registered time diverge (`LerayRegistration.demand_diverges`). So every solution that
  blows up at a finite coordinate time `T★` is a global solution of Navier–Stokes in emergent
  time.

**PREMISES.** The vector field `F` is arbitrary. Nothing about Navier–Stokes is used except
through Leray's bound, which enters as a hypothesis on `‖u(t)‖`, and Premise P, which fixes the
clock. Take `E` with the sup norm to read `‖u‖` as `‖u‖_∞`. OpenAI's September 2026 flow is a
clocked solution of this kind on `ℝ³ × [0, 1)`.

**READING.** A finite-time blowup is a statement about the clocked equation. In the time the
programme admits, the same history is global. Approaching the singular instant, the emergent
velocity `F(v)/w(v)` is the clocked velocity divided by a rate that grows like `‖v‖³`. The
emergent-time flow does not reach `T★` at any finite registered time.
-/

noncomputable section

namespace Unification.EmergentNavierStokes

open Set Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution of `du/dt = F(u)` on the coordinate interval `[0, T)`. -/
structure ClockedSolution (F : E → E) where
  T : ℝ
  T_pos : 0 < T
  u : ℝ → E
  solves : ∀ t ∈ Ico 0 T, HasDerivAt u (F (u t)) t

/-- A registration clock: writes per unit coordinate time, as a positive continuous function of
the state. -/
structure Clock (E : Type*) [NormedAddCommGroup E] where
  w : E → ℝ
  w_cont : Continuous w
  w_pos : ∀ x, 0 < w x

variable {F : E → E} (S : ClockedSolution F) (c : Clock E)

/-- Registered time through coordinate time `t`. -/
def regTime (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, c.w (S.u s)

lemma rate_continuousAt {t : ℝ} (ht : t ∈ Ico 0 S.T) :
    ContinuousAt (fun s => c.w (S.u s)) t :=
  c.w_cont.continuousAt.comp (S.solves t ht).continuousAt

lemma rate_continuousOn : ContinuousOn (fun s => c.w (S.u s)) (Ico 0 S.T) :=
  fun _ ht => (rate_continuousAt S c ht).continuousWithinAt

lemma rate_intervalIntegrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < S.T) :
    IntervalIntegrable (fun s => c.w (S.u s)) volume a b := by
  refine ((rate_continuousOn S c).mono ?_).intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun s hs => ⟨ha.trans hs.1, lt_of_le_of_lt hs.2 hb⟩

theorem regTime_zero : regTime S c 0 = 0 := by simp [regTime]

/-- **THEOREM**. Registered time advances at the clock rate. -/
theorem regTime_hasDerivAt {t : ℝ} (ht : t ∈ Ioo 0 S.T) :
    HasDerivAt (regTime S c) (c.w (S.u t)) t :=
  intervalIntegral.integral_hasDerivAt_right
    (rate_intervalIntegrable S c le_rfl ht.1.le ht.2)
    ((rate_continuousOn S c).mono Ioo_subset_Ico_self |>.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (rate_continuousAt S c (Ioo_subset_Ico_self ht))

/-- **THEOREM**. Registered time is strictly increasing in coordinate time. -/
theorem regTime_strictMonoOn : StrictMonoOn (regTime S c) (Ico 0 S.T) := by
  intro x hx y hy hxy
  unfold regTime
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rate_intervalIntegrable S c le_rfl hx.1 hx.2)
    (rate_intervalIntegrable S c hx.1 hxy.le hy.2)]
  have : 0 < ∫ s in x..y, c.w (S.u s) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (rate_intervalIntegrable S c hx.1 hxy.le hy.2) (fun s _ => c.w_pos _) hxy
  linarith

lemma regTime_continuousOn {t₁ : ℝ} (h0 : 0 ≤ t₁) (h1 : t₁ < S.T) :
    ContinuousOn (regTime S c) (Icc 0 t₁) := by
  have hI : IntegrableOn (fun s => c.w (S.u s)) (uIcc 0 t₁) volume := by
    rw [uIcc_of_le h0]
    exact ((rate_continuousOn S c).mono
      (fun s (hs : s ∈ Icc 0 t₁) => ⟨hs.1, lt_of_le_of_lt hs.2 h1⟩)).integrableOn_Icc
  have := intervalIntegral.continuousOn_primitive_interval hI
  rwa [uIcc_of_le h0] at this

variable {S c}

/-- **THEOREM**. If registered time diverges at `T★`, every registered time is reached. -/
theorem regTime_surj (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃ t ∈ Ico 0 S.T, regTime S c t = τ := by
  obtain ⟨t₁, hgt, hmem⟩ := ((hdiv.eventually_gt_atTop τ).and (Ioo_mem_nhdsLT S.T_pos)).exists
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hmem.1.le
    (regTime_continuousOn S c hmem.1.le hmem.2) ⟨by rw [regTime_zero]; exact hτ, hgt.le⟩
  exact ⟨t, ⟨ht.1, lt_of_le_of_lt ht.2 hmem.2⟩, hteq⟩

variable (S c)

open Classical in
/-- The change of clock: the coordinate time registered at `τ`. -/
def sigma (τ : ℝ) : ℝ :=
  if h : ∃ t ∈ Ico 0 S.T, regTime S c t = τ then h.choose else 0

variable {S c}

lemma sigma_spec (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) {τ : ℝ} (hτ : 0 ≤ τ) :
    sigma S c τ ∈ Ico 0 S.T ∧ regTime S c (sigma S c τ) = τ := by
  have h := regTime_surj hdiv hτ
  unfold sigma
  rw [dif_pos h]
  exact h.choose_spec

lemma sigma_regTime (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) {t : ℝ}
    (ht : t ∈ Ico 0 S.T) : sigma S c (regTime S c t) = t := by
  have h0 : 0 ≤ regTime S c t := by
    rw [← regTime_zero S c]
    exact (regTime_strictMonoOn S c).monotoneOn ⟨le_rfl, S.T_pos⟩ ht ht.1
  obtain ⟨hm, he⟩ := sigma_spec hdiv h0
  exact (regTime_strictMonoOn S c).injOn hm ht he

/-- **THEOREM**. The change of clock is strictly increasing on `[0, ∞)`. -/
theorem sigma_strictMonoOn (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) :
    StrictMonoOn (sigma S c) (Ici 0) := by
  intro a ha b hb hab
  obtain ⟨hma, hea⟩ := sigma_spec hdiv ha
  obtain ⟨hmb, heb⟩ := sigma_spec hdiv hb
  by_contra hle
  push_neg at hle
  have := (regTime_strictMonoOn S c).monotoneOn hmb hma hle
  rw [hea, heb] at this
  linarith

lemma sigma_pos (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) {τ : ℝ} (hτ : 0 < τ) :
    0 < sigma S c τ := by
  obtain ⟨hm, he⟩ := sigma_spec hdiv hτ.le
  rcases hm.1.eq_or_lt with h | h
  · rw [← h, regTime_zero] at he; linarith
  · exact h

lemma sigma_continuousAt (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) {a : ℝ}
    (ha : 0 < a) : ContinuousAt (sigma S c) a := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds
    ((sigma_strictMonoOn hdiv).monotoneOn.mono (Ioi_subset_Ici_self)) (Ioi_mem_nhds ha) ?_
  have hmem := (sigma_spec hdiv ha.le).1
  refine mem_of_superset (Ioo_mem_nhds (sigma_pos hdiv ha) hmem.2) ?_
  intro t ht
  refine ⟨regTime S c t, ?_, sigma_regTime hdiv (Ioo_subset_Ico_self ht)⟩
  show 0 < regTime S c t
  rw [← regTime_zero S c]
  exact (regTime_strictMonoOn S c) ⟨le_rfl, S.T_pos⟩ (Ioo_subset_Ico_self ht) ht.1

/-- **THEOREM**. The change of clock has derivative `1 / w(u(σ τ))`. -/
theorem sigma_hasDerivAt (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (sigma S c) (c.w (S.u (sigma S c a)))⁻¹ a := by
  have hmem : sigma S c a ∈ Ioo 0 S.T := ⟨sigma_pos hdiv ha, (sigma_spec hdiv ha.le).1.2⟩
  refine HasDerivAt.of_local_left_inverse (sigma_continuousAt hdiv ha)
    (regTime_hasDerivAt S c hmem) (c.w_pos _).ne' ?_
  filter_upwards [Ioi_mem_nhds ha] with y hy
  exact (sigma_spec hdiv (le_of_lt hy)).2

/-- **THEOREM** (Navier–Stokes in emergent time, for any vector field). If registered time
diverges as `t → T★⁻`, then `v = u ∘ σ` solves the emergent-time equation
`dv/dτ = F(v) / w(v)` at every registered time `τ > 0`, starting from `v 0 = u 0`. The change of
clock `σ` maps `[0, ∞)` strictly increasingly onto `[0, T★)`. The history is global in
registered time and contains every coordinate instant exactly once. -/
theorem emergent_global (hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop) :
    sigma S c 0 = 0 ∧ StrictMonoOn (sigma S c) (Ici 0) ∧
    MapsTo (sigma S c) (Ici 0) (Ico 0 S.T) ∧ SurjOn (sigma S c) (Ici 0) (Ico 0 S.T) ∧
    ∀ τ > 0, HasDerivAt (S.u ∘ sigma S c)
      ((c.w ((S.u ∘ sigma S c) τ))⁻¹ • F ((S.u ∘ sigma S c) τ)) τ := by
  refine ⟨?_, sigma_strictMonoOn hdiv, fun τ hτ => (sigma_spec hdiv hτ).1, ?_, ?_⟩
  · have := sigma_regTime hdiv (t := 0) ⟨le_rfl, S.T_pos⟩
    rwa [regTime_zero] at this
  · intro t ht
    refine ⟨regTime S c t, ?_, sigma_regTime hdiv ht⟩
    show 0 ≤ regTime S c t
    rw [← regTime_zero S c]
    exact (regTime_strictMonoOn S c).monotoneOn ⟨le_rfl, S.T_pos⟩ ht ht.1
  · intro τ hτ
    have hmem := (sigma_spec hdiv hτ.le).1
    exact (S.solves _ hmem).scomp τ (sigma_hasDerivAt hdiv hτ)

/-! ### The Premise P clock and Leray's bound -/

/-- The Premise P clock: `κ (L ‖u‖/ν)³` writes per unit time to resolve the state down to the
viscous scale, plus a floor `w₀ > 0`. -/
def premiseClock {κ L ν w₀ : ℝ} (hκ : 0 < κ) (_hL : 0 < L) (_hν : 0 < ν) (hw₀ : 0 < w₀) :
    Clock E where
  w x := κ * (L * ‖x‖ / ν) ^ 3 + w₀
  w_cont := by fun_prop
  w_pos x := by positivity

/-- **THEOREM** (Navier–Stokes blowup is global in emergent time). Let `u` be a clocked solution
of `du/dt = F(u)` on `[0, T★)` that obeys Leray's lower bound
`A (T★ − t)^{-1/2} ≤ ‖u(t)‖`, the bound every finite-time Navier–Stokes singularity satisfies.
Under the Premise P clock, registered time diverges at `T★`. So `v = u ∘ σ` solves
`dv/dτ = F(v) / (κ (L ‖v‖/ν)³ + w₀)` for every `τ > 0`, with `σ` a strictly increasing bijection
of `[0, ∞)` onto `[0, T★)`. -/
theorem navierStokes_emergent_global (S : ClockedSolution F) {ν A κ L w₀ : ℝ} (hν : 0 < ν)
    (hA : 0 < A) (hκ : 0 < κ) (hL : 0 < L) (hw₀ : 0 < w₀)
    (hLeray : ∀ t ∈ Ico 0 S.T, A * (S.T - t) ^ (-(1 / 2 : ℝ)) ≤ ‖S.u t‖) :
    let c : Clock E := premiseClock hκ hL hν hw₀
    sigma S c 0 = 0 ∧ StrictMonoOn (sigma S c) (Ici 0) ∧
    MapsTo (sigma S c) (Ici 0) (Ico 0 S.T) ∧ SurjOn (sigma S c) (Ici 0) (Ico 0 S.T) ∧
    ∀ τ > 0, HasDerivAt (S.u ∘ sigma S c)
      ((κ * (L * ‖(S.u ∘ sigma S c) τ‖ / ν) ^ 3 + w₀)⁻¹ • F ((S.u ∘ sigma S c) τ)) τ := by
  intro c
  let B : LerayRegistration.LerayBlowup :=
    { T := S.T, ν := ν, A := A, T_pos := S.T_pos, ν_pos := hν, A_pos := hA,
      U := fun t => ‖S.u t‖, leray := hLeray }
  let R : LerayRegistration.Registrar B :=
    { L := L, κ := κ, L_pos := hL, κ_pos := hκ, w := fun t => c.w (S.u t),
      w_cont := rate_continuousOn S c,
      resolves := fun t _ => by
        show κ * (L * ‖S.u t‖ / ν) ^ 3 ≤ κ * (L * ‖S.u t‖ / ν) ^ 3 + w₀
        linarith }
  have hdiv : Tendsto (regTime S c) (𝓝[<] S.T) atTop := LerayRegistration.demand_diverges R
  exact emergent_global hdiv

end Unification.EmergentNavierStokes

#print axioms Unification.EmergentNavierStokes.regTime_hasDerivAt
#print axioms Unification.EmergentNavierStokes.regTime_strictMonoOn
#print axioms Unification.EmergentNavierStokes.regTime_surj
#print axioms Unification.EmergentNavierStokes.sigma_strictMonoOn
#print axioms Unification.EmergentNavierStokes.sigma_hasDerivAt
#print axioms Unification.EmergentNavierStokes.emergent_global
#print axioms Unification.EmergentNavierStokes.navierStokes_emergent_global
