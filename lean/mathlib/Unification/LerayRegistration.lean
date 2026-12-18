import Unification.MetatimeBlowup

/-!
# A Navier–Stokes blow-up is never registered

`MetatimeBlowup` proves that divergent registration demand cannot be met in finite registered
time, and applies it to a *hypothesised* self-similar scale `ℓ(t) = c (T★ − t)^{1/2}`. Leray's
self-similar profiles are ruled out (Nečas–Růžička–Šverák 1996, Tsai 1998), so that application
rests on a profile that does not occur. This module removes the profile. It uses two lower
bounds that hold for **every** finite-time singularity of a smooth solution, whatever its shape.

**PREMISE** (Leray 1934, *Acta Math.* 63:193, §34; see Robinson–Sadowski–Silva 2012,
*J. Math. Phys.* 53:115618). If a smooth solution of the three-dimensional Navier–Stokes
equations with viscosity `ν` first loses regularity at `T★ < ∞`, then
`‖u(t)‖_∞ ≥ c √(ν / (T★ − t))` for `0 ≤ t < T★`, with a universal `c > 0`. It enters as the
field `LerayBlowup.leray` with `A = c √ν`, as published mathematics not yet formalised.

**PREMISE** (Beale–Kato–Majda 1984, *Comm. Math. Phys.* 94:61). At such a `T★`,
`∫₀^{T★} ‖ω(t)‖_∞ dt = ∞`. It enters as the field `BKMBlowup.bkm`.

**PREMISE P** (resolution, the programme's registration premise). A registrar that keeps a
record of the flow in a box of side `L` resolves it down to the scale `ν / ‖u‖_∞` at which the
local Reynolds number is one, and spends at least `κ > 0` writes per resolved cell per unit
coordinate time. Field `Registrar.resolves`. In the vorticity form, the write rate is at least
`κ ‖ω‖_∞` (the fastest local turnover sets the tick rate).

**THEOREM** (`demand_diverges`). Under Leray's bound and Premise P, cumulative registration
demand diverges as `t → T★⁻`. It is at least `K ∫₀ᵗ (T★ − s)^{-3/2} ds`, that is
`2K ((T★ − t)^{-1/2} − T★^{-1/2})` (`demand_ge_power`).

**THEOREM** (`bkm_demand_diverges`). Under the Beale–Kato–Majda criterion and the vorticity form
of Premise P, cumulative demand diverges. No rate is assumed beyond the criterion.

**THEOREM** (`never_registered`, `never_registered_finite_energy`, `heat_unbounded`). For any
positive cap on the write rate (in particular the Mandelstam–Tamm rate of a finite energy
spread), every finite registered-time budget is exceeded before `T★`; at a positive heat cost
per write (the Landauer floor) and any finite power, so is every finite heat budget and every
finite running time.

**READING.** Every blowup theorem for Navier–Stokes, Clay's statements (C) and (D) included, is
posed on `ℝ³ × [0, ∞)`. Time is a primitive coordinate there, given before any measurement. In
this programme time is not primitive: it is the count of registered events (`BulkClause`,
`MobileSectorClause`). `global_in_registered_time` shows that, under Premise P, reparametrising
the flow by registered time sends `[0, T★)` onto `[0, ∞)`. The singular time sits at registered
time `+∞`. A finite-time blowup is therefore finite only in the assumed coordinate time. In
emergent time the flow exists for all time and nothing blows up.

What this does and does not touch: a blowup theorem about the continuum equations, such as
OpenAI's September 2026 construction (a smooth compactly supported force, start from rest,
bounded energy, unbounded `‖u‖_∞`; it builds and passes Comparator against Formal Conjectures'
(C) and (D)), stays a correct theorem about that model. The claim here is that its "finite time"
is not physical time. That rests on Premise P, which is where the physics enters. The
local-existence argument behind both premises carries over to a smooth bounded force, with
constants depending on the force.

**BRIDGE.** At the Kolmogorov scale `η = (ν³/ε)^{1/4}`, `(L/η)³ ~ Re^{9/4}` cells
(`K41FromLedger`). The scale `ν/‖u‖_∞` used here is the local version: the box is resolved to the
scale where viscosity wins, as in the record count behind the nine-fourths exponent.
-/

namespace Unification.LerayRegistration

open Set Filter MeasureTheory intervalIntegral
open Unification.MetatimeClock Unification.MetatimeBlowup
open scoped Topology

noncomputable section

/-! ## 1. Premises -/

/-- A finite-time singularity at `T★` with Leray's lower bound on the peak speed, written
`A (T★ − t)^{-1/2} ≤ U t` where `U t` stands for `‖u(t)‖_∞` and `A = c √ν`. -/
structure LerayBlowup where
  T : ℝ
  ν : ℝ
  A : ℝ
  T_pos : 0 < T
  ν_pos : 0 < ν
  A_pos : 0 < A
  /-- Peak speed `‖u(t)‖_∞`. -/
  U : ℝ → ℝ
  leray : ∀ t ∈ Ico 0 T, A * (T - t) ^ (-(1 / 2 : ℝ)) ≤ U t

/-- Premise P for a box of side `L`: the write rate `w` covers at least `κ` writes per cell of
side `ν / U` per unit coordinate time. -/
structure Registrar (F : LerayBlowup) where
  L : ℝ
  κ : ℝ
  L_pos : 0 < L
  κ_pos : 0 < κ
  /-- Writes per unit coordinate time. -/
  w : ℝ → ℝ
  w_cont : ContinuousOn w (Ico 0 F.T)
  resolves : ∀ t ∈ Ico 0 F.T, κ * (L * F.U t / F.ν) ^ 3 ≤ w t

/-- The constant in the demand lower bound, `κ (L A / ν)³`. -/
def Registrar.K {F : LerayBlowup} (R : Registrar F) : ℝ := R.κ * (R.L * F.A / F.ν) ^ 3

theorem Registrar.K_pos {F : LerayBlowup} (R : Registrar F) : 0 < R.K :=
  mul_pos R.κ_pos (pow_pos (div_pos (mul_pos R.L_pos F.A_pos) F.ν_pos) 3)

/-! ## 2. The write rate grows at least like `(T★ − t)^{-3/2}` -/

lemma rpow_half_cube {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 3 = x ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

/-- **THEOREM**. Leray's bound and Premise P give `w t ≥ K (T★ − t)^{-3/2}`. -/
theorem rate_ge {F : LerayBlowup} (R : Registrar F) {t : ℝ} (ht : t ∈ Ico 0 F.T) :
    R.K * (F.T - t) ^ (-(3 / 2 : ℝ)) ≤ R.w t := by
  have hgap : 0 ≤ F.T - t := (sub_pos.mpr ht.2).le
  have hlow : 0 ≤ F.A * (F.T - t) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg F.A_pos.le (Real.rpow_nonneg hgap _)
  have hU := F.leray t ht
  have hbase : R.L * (F.A * (F.T - t) ^ (-(1 / 2 : ℝ))) / F.ν ≤ R.L * F.U t / F.ν :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU R.L_pos.le) F.ν_pos.le
  have hcube := pow_le_pow_left₀
    (div_nonneg (mul_nonneg R.L_pos.le hlow) F.ν_pos.le) hbase 3
  have heq : R.K * (F.T - t) ^ (-(3 / 2 : ℝ)) =
      R.κ * (R.L * (F.A * (F.T - t) ^ (-(1 / 2 : ℝ))) / F.ν) ^ 3 := by
    rw [Registrar.K, ← rpow_half_cube hgap]
    ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_left hcube R.κ_pos.le).trans (R.resolves t ht)

theorem w_pos {F : LerayBlowup} (R : Registrar F) {t : ℝ} (ht : t ∈ Ico 0 F.T) : 0 < R.w t :=
  lt_of_lt_of_le (mul_pos R.K_pos (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)) (rate_ge R ht)

lemma intervalIntegrable_w {F : LerayBlowup} (R : Registrar F) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < F.T) : IntervalIntegrable R.w volume a b := by
  refine (R.w_cont.mono ?_).intervalIntegrable
  rw [uIcc_of_le hab]
  exact fun s hs => ⟨ha.trans hs.1, lt_of_le_of_lt hs.2 hb⟩

lemma intervalIntegrable_power {T t : ℝ} (ht0 : 0 ≤ t) (ht : t < T) (K : ℝ) :
    IntervalIntegrable (fun s => K * (T - s) ^ (-(3 / 2 : ℝ))) volume 0 t := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le ht0]
  refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const ?_)
  intro s hs
  exact Or.inl (ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hs.2 ht)))

/-- **THEOREM**. Cumulative demand through `t` is at least `K ∫₀ᵗ (T★ − s)^{-3/2} ds`. By
`MetatimeClock.powerClock_integral` that integral is `2 ((T★ − t)^{-1/2} − T★^{-1/2})`. -/
theorem demand_ge_power {F : LerayBlowup} (R : Registrar F) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < F.T) :
    R.K * ∫ s in (0 : ℝ)..t, (F.T - s) ^ (-(3 / 2 : ℝ)) ≤ ∫ s in (0 : ℝ)..t, R.w s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht0 (intervalIntegrable_power ht0 ht R.K)
    (intervalIntegrable_w R le_rfl ht0 ht) ?_
  intro s hs
  exact rate_ge R ⟨hs.1, lt_of_le_of_lt hs.2 ht⟩

/-! ## 3. Divergence -/

/-- **THEOREM**. Under Leray's bound and Premise P, cumulative registration demand diverges as
`t → T★⁻`. -/
theorem demand_diverges {F : LerayBlowup} (R : Registrar F) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, R.w s) (𝓝[<] F.T) atTop := by
  have hpow : Tendsto (fun t => ∫ s in (0 : ℝ)..t, (F.T - s) ^ (-(3 / 2 : ℝ)))
      (𝓝[<] F.T) atTop :=
    (absorption_iff_exponent (by norm_num : (0 : ℝ) < 3 / 2) F.T_pos).2 (by norm_num)
  refine tendsto_atTop_mono' _ ?_ (hpow.const_mul_atTop R.K_pos)
  filter_upwards [Ioo_mem_nhdsLT F.T_pos] with t ht
  exact demand_ge_power R ht.1.le ht.2

/-- Cumulative demand as a `MetatimeBlowup.Demand`. -/
def demand {F : LerayBlowup} (R : Registrar F) : Demand F.T where
  T_pos := F.T_pos
  D := fun t => ∫ s in (0 : ℝ)..t, R.w s
  mono := by
    intro x hx y hy hxy
    dsimp
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_w R le_rfl hx.1 hx.2) (intervalIntegrable_w R hx.1 hxy hy.2)]
    have hnn : 0 ≤ ∫ s in x..y, R.w s :=
      intervalIntegral.integral_nonneg hxy fun s hs =>
        (w_pos R ⟨hx.1.trans hs.1, lt_of_le_of_lt hs.2 hy.2⟩).le
    linarith

/-- **THEOREM**. For any positive write-rate cap `rMax`, every finite registered-time budget is
exceeded before `T★`. **READING**: the singular time is never registered. It lies at registered
time `+∞` (`global_in_registered_time`). -/
theorem never_registered {F : LerayBlowup} (R : Registrar F) {rMax : ℝ} (hr : 0 < rMax) :
    ∀ τ : ℝ, ∃ t, 0 ≤ t ∧ t < F.T ∧ τ < registeredTime (demand R) rMax t :=
  not_yet_registered (demand R) hr (demand_diverges R)

/-- **THEOREM**. The same with the Mandelstam–Tamm rate `2ΔE/(πħ)` of a finite energy spread
as the cap. -/
theorem never_registered_finite_energy {F : LerayBlowup} (R : Registrar F) {ΔE ħ : ℝ}
    (hΔ : 0 < ΔE) (hħ : 0 < ħ) :
    ∀ τ : ℝ, ∃ t, 0 ≤ t ∧ t < F.T ∧
      τ < registeredTime (demand R) (mandelstamRate ΔE ħ) t :=
  finite_energy_absorbed (demand R) hΔ hħ (demand_diverges R)

/-- **THEOREM**. For `q > 0` and `P > 0`, both `q D(t)` and `q D(t) / P` tend to infinity as
`t → T★⁻`. **READING**: with `q` the heat per write (at least the Landauer floor `k_B T ln 2`
for a clean reset) and `P` a finite power, the heat and the running time needed to register the
history through `t` exceed every finite budget before `T★`. -/
theorem heat_unbounded {F : LerayBlowup} (R : Registrar F) {q P : ℝ} (hq : 0 < q)
    (hP : 0 < P) :
    Tendsto (fun t => q * ∫ s in (0 : ℝ)..t, R.w s) (𝓝[<] F.T) atTop ∧
      Tendsto (fun t => q * (∫ s in (0 : ℝ)..t, R.w s) / P) (𝓝[<] F.T) atTop := by
  have hheat := (demand_diverges R).const_mul_atTop hq
  exact ⟨hheat, hheat.atTop_div_const hP⟩

/-! ## 4. The Beale–Kato–Majda form -/

/-- A finite-time singularity at `T★` stated through the Beale–Kato–Majda criterion, with
`Ω t` standing for `‖ω(t)‖_∞`. -/
structure BKMBlowup where
  T : ℝ
  T_pos : 0 < T
  /-- Peak vorticity `‖ω(t)‖_∞`. -/
  Ω : ℝ → ℝ
  Ω_cont : ContinuousOn Ω (Ico 0 T)
  bkm : Tendsto (fun t => ∫ s in (0 : ℝ)..t, Ω s) (𝓝[<] T) atTop

/-- **THEOREM**. If a registrar's write rate `w` is at least `κ ‖ω‖_∞` for some `κ > 0`, its
cumulative demand diverges at a Beale–Kato–Majda singularity. -/
theorem bkm_demand_diverges (F : BKMBlowup) {κ : ℝ} (hκ : 0 < κ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Ico 0 F.T)) (hrate : ∀ t ∈ Ico 0 F.T, κ * F.Ω t ≤ w t) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, w s) (𝓝[<] F.T) atTop := by
  refine tendsto_atTop_mono' _ ?_ (F.bkm.const_mul_atTop hκ)
  filter_upwards [Ioo_mem_nhdsLT F.T_pos] with t ht
  have hsub : uIcc 0 t ⊆ Ico 0 F.T := by
    rw [uIcc_of_le ht.1.le]
    exact fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on ht.1.le
    ((continuousOn_const.mul F.Ω_cont).mono hsub).intervalIntegrable
    ((hw.mono hsub).intervalIntegrable) ?_
  intro s hs
  exact hrate s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩

/-! ### Global in registered time -/

/-- **THEOREM**. Registered time is a clock: strictly increasing in coordinate time on
`[0, T★)`. -/
theorem registeredTime_strictMonoOn {F : LerayBlowup} (R : Registrar F) {rMax : ℝ}
    (hr : 0 < rMax) : StrictMonoOn (registeredTime (demand R) rMax) (Ico 0 F.T) := by
  intro x hx y hy hxy
  unfold registeredTime
  apply div_lt_div_of_pos_right _ hr
  show ∫ s in (0 : ℝ)..x, R.w s < ∫ s in (0 : ℝ)..y, R.w s
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_w R le_rfl hx.1 hx.2) (intervalIntegrable_w R hx.1 hxy.le hy.2)]
  have hpos : 0 < ∫ s in x..y, R.w s := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_w R hx.1 hxy.le hy.2) (fun s hs => w_pos R ?_) hxy
    exact ⟨hx.1.trans hs.1.le, hs.2.trans hy.2⟩
  linarith

/-- **THEOREM**. Every registered time `τ ≥ 0` is reached at exactly one coordinate time before
`T★`. Reparametrised by registered time, the flow is defined for all `τ ∈ [0, ∞)`.
**READING**: the singularity at coordinate time `T★` sits at registered time `+∞`. A finite-time
blowup is finite only in the coordinate time that the continuum equations assume. -/
theorem global_in_registered_time {F : LerayBlowup} (R : Registrar F) {rMax : ℝ}
    (hr : 0 < rMax) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∃! t, t ∈ Ico 0 F.T ∧ registeredTime (demand R) rMax t = τ := by
  obtain ⟨t₁, h0, h1, hlt⟩ := never_registered R hr τ
  have hcont : ContinuousOn (registeredTime (demand R) rMax) (Icc 0 t₁) := by
    have hI : IntegrableOn R.w (uIcc 0 t₁) volume := by
      rw [uIcc_of_le h0]
      exact (R.w_cont.mono (fun s (hs : s ∈ Icc 0 t₁) => ⟨hs.1, lt_of_le_of_lt hs.2 h1⟩)).integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le h0] at this
    exact this.div_const rMax
  have hzero : registeredTime (demand R) rMax 0 = 0 := by
    simp [registeredTime, demand]
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc h0 hcont ⟨by rw [hzero]; exact hτ, hlt.le⟩
  refine ⟨t, ⟨⟨ht.1, lt_of_le_of_lt ht.2 h1⟩, hteq⟩, ?_⟩
  rintro t' ⟨ht', ht'eq⟩
  exact (registeredTime_strictMonoOn R hr).injOn ht' ⟨ht.1, lt_of_le_of_lt ht.2 h1⟩
    (ht'eq.trans hteq.symm)

#print axioms registeredTime_strictMonoOn
#print axioms global_in_registered_time
/-! ### The clocked three-dimensional model runs out of dimensions -/

/-- Cells of the box of side `L` resolved down to the viscous scale `ν/U(t)`: the number of
degrees of freedom a finite model must carry at coordinate time `t` (Premise P). -/
def modeCount (F : LerayBlowup) (L t : ℝ) : ℝ := (L * F.U t / F.ν) ^ 3

/-- **THEOREM**. Leray's bound gives `modeCount ≥ (L A / ν)³ (T★ − t)^{-3/2}`. -/
theorem modeCount_ge (F : LerayBlowup) {L t : ℝ} (hL : 0 < L) (ht : t ∈ Ico 0 F.T) :
    (L * F.A / F.ν) ^ 3 * (F.T - t) ^ (-(3 / 2 : ℝ)) ≤ modeCount F L t := by
  have hgap : 0 ≤ F.T - t := (sub_pos.mpr ht.2).le
  have hlow : 0 ≤ F.A * (F.T - t) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg F.A_pos.le (Real.rpow_nonneg hgap _)
  have hbase : L * (F.A * (F.T - t) ^ (-(1 / 2 : ℝ))) / F.ν ≤ L * F.U t / F.ν :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (F.leray t ht) hL.le) F.ν_pos.le
  have hcube := pow_le_pow_left₀ (div_nonneg (mul_nonneg hL.le hlow) F.ν_pos.le) hbase 3
  have heq : (L * F.A / F.ν) ^ 3 * (F.T - t) ^ (-(3 / 2 : ℝ)) =
      (L * (F.A * (F.T - t) ^ (-(1 / 2 : ℝ))) / F.ν) ^ 3 := by
    rw [← rpow_half_cube hgap]; ring
  rw [heq]; exact hcube

/-- **THEOREM**. The required number of degrees of freedom diverges as `t → T★⁻`. -/
theorem modeCount_tendsto (F : LerayBlowup) {L : ℝ} (hL : 0 < L) :
    Tendsto (modeCount F L) (𝓝[<] F.T) atTop := by
  have hc : 0 < (L * F.A / F.ν) ^ 3 := by have := F.A_pos; have := F.ν_pos; positivity
  have hpow : Tendsto (fun t => (F.T - t) ^ (-(3 / 2 : ℝ))) (𝓝[<] F.T) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).comp tendsto_remaining_nhdsLT
  refine tendsto_atTop_mono' _ ?_ (hpow.const_mul_atTop hc)
  filter_upwards [Ioo_mem_nhdsLT F.T_pos] with t ht
  exact modeCount_ge F hL ⟨ht.1.le, ht.2⟩

/-- **THEOREM**. No model with a fixed number `n` of degrees of freedom is adequate up to `T★`:
some coordinate time before `T★` needs more than `n`. -/
theorem no_fixed_dimension (F : LerayBlowup) {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ∃ t ∈ Ico 0 F.T, (n : ℝ) < modeCount F L t := by
  have h := ((modeCount_tendsto F hL).eventually_gt_atTop (n : ℝ)).and
    (Ioo_mem_nhdsLT F.T_pos)
  obtain ⟨t, ht, ht'⟩ := h.exists
  exact ⟨t, ⟨ht'.1.le, ht'.2⟩, ht⟩

/-- **THEOREM**. Along registered time, the required dimension eventually exceeds every `n`:
past some registered time `τ₀`, every coordinate time registered at `τ ≥ τ₀` needs more than
`n` degrees of freedom. **READING**: the registered history continues for all `τ`
(`global_in_registered_time`), but no fixed-dimensional clocked model follows it. The
coordinate singular time `T★` marks where the three-dimensional clocked description must hand
over to a description with unboundedly many degrees of freedom. -/
theorem dimension_grows_in_registered_time {F : LerayBlowup} (R : Registrar F) {rMax : ℝ}
    (hr : 0 < rMax) (n : ℕ) :
    ∃ τ₀ : ℝ, ∀ t ∈ Ico 0 F.T, τ₀ ≤ registeredTime (demand R) rMax t →
      (n : ℝ) < modeCount F R.L t := by
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1
    ((modeCount_tendsto F R.L_pos).eventually_gt_atTop (n : ℝ))
  set a' := max a 0
  have ha' : a' ∈ Ico 0 F.T := ⟨le_max_right _ _, max_lt ha F.T_pos⟩
  refine ⟨registeredTime (demand R) rMax a' + 1, fun t ht hτ => ?_⟩
  have hlt : a' < t := by
    by_contra hle
    push_neg at hle
    have := (registeredTime_strictMonoOn R hr).monotoneOn ht ha' hle
    linarith
  exact hsub ⟨lt_of_le_of_lt (le_max_left _ _) hlt, ht.2⟩

#print axioms modeCount_ge
#print axioms modeCount_tendsto
#print axioms no_fixed_dimension
#print axioms dimension_grows_in_registered_time
#print axioms rate_ge
#print axioms w_pos
#print axioms demand_ge_power
#print axioms demand_diverges
#print axioms never_registered
#print axioms never_registered_finite_energy
#print axioms heat_unbounded
#print axioms bkm_demand_diverges

end

end Unification.LerayRegistration
