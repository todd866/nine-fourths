import Unification.RegistrationCoreKinematics

/-!
# The horizon from the metric: Schwarzschild null rays

`RegistrationCoreHorizon` entered the horizon as the definition of the distant record. This module
derives it. In ingoing Eddington–Finkelstein coordinates `(v, r)` for Schwarzschild with radius
`r_s > 0`, an outgoing radial null ray satisfies `dr/dv = (1 − r_s / r) / 2` wherever `r > 0`.

**THEOREMS.**
* `trapped_segment`, `OutgoingRay.trapped`: a ray that starts at `r ≤ r_s` has `r ≤ r_s` for as
  long as it exists. The proof is a Grönwall estimate on `(r − r_s) e^{−(v − s)/2r_s}` from the
  last moment `s` at which `r ≤ r_s`; it uses the ray equation only where `r > r_s`.
* `OutgoingRay.escapes`: a ray that starts at `r > r_s` and exists for all later `v` stays
  outside and reaches every radius.
* `never_registered`: a signal emitted at or inside the horizon is never registered by any clock
  at `R > r_s`. `registered_iff`: for a radially infalling emitter whose radius is strictly
  decreasing and equals `r_s` at its own time `τh`, the tick it emits at `σ` is registered at `R`
  exactly when `σ < τh`. The direction `σ ≥ τh ⇒` not registered uses the metric alone; the other
  needs the named hypothesis `OutsideSignalsGlobal`.
* `record_eq_outsideRecord`: the distant clock's latest reading of the emitter is
  `Horizon.outsideRecord τ₀ τh`. The cut-off of `RegistrationCoreHorizon` is a theorem.
  `horizon_two_clocks_derived` restates `Horizon.horizon_two_clocks` with it.
* `record_capped`: from the metric alone, no reading the distant clock ever gets exceeds
  `τh / τ₀`.
* `emergentTimeClause_holds`: the proposed eighth spine clause, `EmergentTimeClause`, holds.

**Named hypothesis.** `OutsideSignalsGlobal`: a signal emitted outside the horizon exists for all
later advanced time. For `r > r_s` the ray equation has a locally Lipschitz right side bounded by
`1/2`, so this is Picard–Lindelöf with continuation; it is not proved here.

**READING.** The horizon does not stop the emitter's count. It stops what a distant clock
registers of it, because the rays that would carry the later ticks stay at `r ≤ r_s`.
-/

namespace Unification.RegistrationCore.Schwarzschild

open Real Set Filter
open scoped Topology
open TickCount Kinematics

/-- The right side of the outgoing radial null ray equation in ingoing Eddington–Finkelstein
coordinates: `dr/dv = (1 − r_s / r) / 2`. -/
noncomputable def rayRate (rs r : ℝ) : ℝ := (1 - rs / r) / 2

theorem rayRate_eq {rs r : ℝ} (hr : r ≠ 0) : rayRate rs r = (r - rs) / (2 * r) := by
  unfold rayRate
  field_simp

/-- **THEOREM** (a ray inside stays inside, on a segment). Let `r` be continuous on `[v₀, v₁]`,
satisfy the outgoing ray equation at every interior `v` with `r v > r_s`, and start at
`r v₀ ≤ r_s`. Then `r v₁ ≤ r_s`. -/
theorem trapped_segment {rs v₀ v₁ : ℝ} (hrs : 0 < rs) {r : ℝ → ℝ} (hv : v₀ ≤ v₁)
    (hc : ContinuousOn r (Icc v₀ v₁))
    (hd : ∀ v ∈ Ioo v₀ v₁, rs < r v → HasDerivAt r (rayRate rs (r v)) v)
    (h0 : r v₀ ≤ rs) : r v₁ ≤ rs := by
  by_contra h1
  push Not at h1
  -- the last moment at which the ray is at or inside the horizon
  set S := Icc v₀ v₁ ∩ r ⁻¹' Iic rs with hS
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨v₀, ⟨le_rfl, hv⟩, h0⟩
  have hSb : BddAbove S := ⟨v₁, fun x hx => hx.1.2⟩
  set s := sSup S
  have hsS : s ∈ S := hSc.csSup_mem hSne hSb
  have hs1 : s ≤ v₁ := hsS.1.2
  have hs0 : v₀ ≤ s := hsS.1.1
  have hrs_s : r s ≤ rs := hsS.2
  have hsv : s < v₁ := lt_of_le_of_ne hs1 (fun h => by rw [h] at hrs_s; linarith)
  have hout : ∀ v ∈ Ioc s v₁, rs < r v := by
    intro v hv'
    by_contra hn
    push Not at hn
    have : v ≤ s := le_csSup hSb ⟨⟨hs0.trans hv'.1.le, hv'.2⟩, hn⟩
    linarith [hv'.1]
  -- Grönwall: g = (r − r_s) e^{−(v − s)/(2 r_s)} does not increase on [s, v₁]
  set g : ℝ → ℝ := fun v => (r v - rs) * exp ((s - v) / (2 * rs))
  have hgc : ContinuousOn g (Icc s v₁) := by
    have hc' : ContinuousOn r (Icc s v₁) := hc.mono (Icc_subset_Icc hs0 le_rfl)
    exact (hc'.sub continuousOn_const).mul (by fun_prop)
  have hgd : ∀ v ∈ interior (Icc s v₁),
      HasDerivWithinAt g ((rayRate rs (r v)) * exp ((s - v) / (2 * rs)) +
        (r v - rs) * (exp ((s - v) / (2 * rs)) * (-(1 / (2 * rs)))))
        (interior (Icc s v₁)) v := by
    intro v hv'
    rw [interior_Icc] at hv'
    have hrv := hout v ⟨hv'.1, hv'.2.le⟩
    have hdr := hd v ⟨lt_of_le_of_lt hs0 hv'.1, hv'.2⟩ hrv
    have he : HasDerivAt (fun v => exp ((s - v) / (2 * rs)))
        (exp ((s - v) / (2 * rs)) * (-(1 / (2 * rs)))) v := by
      have h1 : HasDerivAt (fun v => (s - v) / (2 * rs)) (-(1 / (2 * rs))) v := by
        have := ((hasDerivAt_id' v).const_sub s).div_const (2 * rs)
        rwa [neg_div] at this
      exact h1.exp
    exact ((hdr.sub_const rs).mul he).hasDerivWithinAt
  have hgn : ∀ v ∈ interior (Icc s v₁),
      (rayRate rs (r v)) * exp ((s - v) / (2 * rs)) +
        (r v - rs) * (exp ((s - v) / (2 * rs)) * (-(1 / (2 * rs)))) ≤ 0 := by
    intro v hv'
    rw [interior_Icc] at hv'
    have hrv := hout v ⟨hv'.1, hv'.2.le⟩
    have hr0 : 0 < r v := hrs.trans hrv
    rw [rayRate_eq hr0.ne']
    have hE := exp_pos ((s - v) / (2 * rs))
    have hk : (r v - rs) / (2 * r v) ≤ (r v - rs) * (1 / (2 * rs)) := by
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have he : (r v - rs) / (2 * r v) * exp ((s - v) / (2 * rs)) +
        (r v - rs) * (exp ((s - v) / (2 * rs)) * (-(1 / (2 * rs)))) =
        exp ((s - v) / (2 * rs)) * ((r v - rs) / (2 * r v) - (r v - rs) * (1 / (2 * rs))) := by
      ring
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hE.le (by linarith)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s v₁) hgc hgd hgn
  have := hanti ⟨le_rfl, hsv.le⟩ ⟨hsv.le, le_rfl⟩ hsv.le
  simp only [g, sub_self, zero_div, exp_zero, mul_one] at this
  have hpos : 0 < (r v₁ - rs) * exp ((s - v₁) / (2 * rs)) :=
    mul_pos (by linarith) (exp_pos _)
  linarith

/-- An outgoing radial null ray in ingoing Eddington–Finkelstein coordinates, defined on an
interval of advanced time `dom` that starts at `v₀`. The ray equation is imposed wherever
`r > 0`. -/
structure OutgoingRay (rs : ℝ) where
  /-- Advanced time of emission. -/
  v₀ : ℝ
  /-- The advanced times over which the ray exists. -/
  dom : Set ℝ
  start_mem : v₀ ∈ dom
  ge_start : ∀ v ∈ dom, v₀ ≤ v
  ordConnected : dom.OrdConnected
  /-- Radius along the ray. -/
  r : ℝ → ℝ
  cont : ContinuousOn r dom
  ode : ∀ v ∈ dom, v₀ < v → 0 < r v → HasDerivAt r (rayRate rs (r v)) v

namespace OutgoingRay

variable {rs : ℝ} (γ : OutgoingRay rs)

/-- **THEOREM** (outgoing rays from `r ≤ r_s` stay at `r ≤ r_s`). -/
theorem trapped (hrs : 0 < rs) (h0 : γ.r γ.v₀ ≤ rs) : ∀ v ∈ γ.dom, γ.r v ≤ rs := by
  intro v hv
  have hsub : Icc γ.v₀ v ⊆ γ.dom := γ.ordConnected.out γ.start_mem hv
  refine trapped_segment hrs (γ.ge_start v hv) (γ.cont.mono hsub) (fun w hw hw' => ?_) h0
  exact γ.ode w (hsub (Ioo_subset_Icc_self hw)) hw.1 (hrs.trans hw')

/-- **THEOREM** (outgoing rays from `r > r_s` escape). A ray that starts at `r > r_s` and exists for
all later advanced time stays at `r > r_s`, never decreases, and reaches every radius. -/
theorem escapes (hrs : 0 < rs) (h0 : rs < γ.r γ.v₀) (hdom : γ.dom = Ici γ.v₀) :
    (∀ v ∈ γ.dom, rs < γ.r v) ∧ MonotoneOn γ.r γ.dom ∧ ∀ R : ℝ, ∃ v ∈ γ.dom, R ≤ γ.r v := by
  have hcont : ContinuousOn γ.r (Ici γ.v₀) := hdom ▸ γ.cont
  have hode : ∀ v, γ.v₀ < v → 0 < γ.r v → HasDerivAt γ.r (rayRate rs (γ.r v)) v :=
    fun v hv hr => γ.ode v (hdom ▸ mem_Ici.2 hv.le) hv hr
  -- stays outside
  have hout : ∀ v, γ.v₀ ≤ v → rs < γ.r v := by
    intro v₁ hv₁
    by_contra hn
    push Not at hn
    set S := Icc γ.v₀ v₁ ∩ γ.r ⁻¹' Iic rs
    have hSc : IsClosed S :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSne : S.Nonempty := ⟨v₁, ⟨hv₁, le_rfl⟩, hn⟩
    have hSb : BddBelow S := ⟨γ.v₀, fun x hx => hx.1.1⟩
    set s := sInf S
    have hsS : s ∈ S := hSc.csInf_mem hSne hSb
    have hs0 : γ.v₀ ≤ s := hsS.1.1
    have hrs_s : γ.r s ≤ rs := hsS.2
    have hsv : γ.v₀ < s := lt_of_le_of_ne hs0 (fun h => by rw [← h] at hrs_s; linarith)
    have hbefore : ∀ v ∈ Ico γ.v₀ s, rs < γ.r v := by
      intro v hv
      by_contra hn'
      push Not at hn'
      have : s ≤ v := csInf_le hSb ⟨⟨hv.1, hv.2.le.trans hsS.1.2⟩, hn'⟩
      linarith [hv.2]
    have hmono : MonotoneOn γ.r (Icc γ.v₀ s) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => rayRate rs (γ.r v))
        (convex_Icc _ _) (hcont.mono Icc_subset_Ici_self) (fun v hv => ?_) (fun v hv => ?_)
      · rw [interior_Icc] at hv
        have hr := hbefore v ⟨hv.1.le, hv.2⟩
        exact (hode v hv.1 (hrs.trans hr)).hasDerivWithinAt
      · rw [interior_Icc] at hv
        have hr := hbefore v ⟨hv.1.le, hv.2⟩
        rw [rayRate_eq (hrs.trans hr).ne']
        exact div_nonneg (by linarith) (by linarith)
    have := hmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
    linarith
  have hmono : MonotoneOn γ.r (Ici γ.v₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => rayRate rs (γ.r v))
      (convex_Ici _) hcont (fun v hv => ?_)
      (fun v hv => ?_)
    · rw [interior_Ici] at hv
      exact (hode v hv (hrs.trans (hout v (le_of_lt hv)))).hasDerivWithinAt
    · rw [interior_Ici] at hv
      have hr := hout v (le_of_lt hv)
      rw [rayRate_eq (hrs.trans hr).ne']
      exact div_nonneg (by linarith) (by linarith)
  refine ⟨fun v hv => hout v (γ.ge_start v hv), hdom ▸ hmono, fun R => ?_⟩
  -- reaches every radius
  by_contra hn
  push Not at hn
  have hR : ∀ v, γ.v₀ ≤ v → γ.r v < R := fun v hv => hn v (hdom ▸ mem_Ici.2 hv)
  have hR0 : γ.r γ.v₀ < R := hR _ le_rfl
  set c := (γ.r γ.v₀ - rs) / (2 * R)
  have hRpos : 0 < R := by linarith
  have hc : 0 < c := div_pos (by linarith) (by positivity)
  have hlin : MonotoneOn (fun v => γ.r v - c * v) (Ici γ.v₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => rayRate rs (γ.r v) - c * 1)
      (convex_Ici _) (hcont.sub (continuousOn_const.mul continuousOn_id)) (fun v hv => ?_) (fun v hv => ?_)
    · rw [interior_Ici] at hv
      have hd := hode v hv (hrs.trans (hout v (le_of_lt hv)))
      exact (hd.sub ((hasDerivAt_id v).const_mul c)).hasDerivWithinAt
    · rw [interior_Ici] at hv
      have hr := hout v (le_of_lt hv)
      have hr0 : 0 < γ.r v := hrs.trans hr
      have hrv := hR v (le_of_lt hv)
      have hge := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 (le_of_lt hv)) (le_of_lt hv)
      rw [rayRate_eq hr0.ne', mul_one, sub_nonneg]
      calc c = (γ.r γ.v₀ - rs) / (2 * R) := rfl
        _ ≤ (γ.r v - rs) / (2 * R) := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ (γ.r v - rs) / (2 * γ.r v) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  set v₁ := γ.v₀ + (R - γ.r γ.v₀) / c + 1
  have hv₁ : γ.v₀ ≤ v₁ := by
    have : 0 ≤ (R - γ.r γ.v₀) / c := div_nonneg (by linarith) hc.le
    linarith
  have h1 := hlin (mem_Ici.2 le_rfl) (mem_Ici.2 hv₁) hv₁
  simp only at h1
  have h2 := hR v₁ hv₁
  have h3 : c * ((R - γ.r γ.v₀) / c) = R - γ.r γ.v₀ := mul_div_cancel₀ _ hc.ne'
  have : c * v₁ = c * γ.v₀ + (R - γ.r γ.v₀) + c := by
    simp only [v₁]; rw [mul_add, mul_add, h3, mul_one]
  linarith

end OutgoingRay

/-- A clock at radius `R` registers the ray when the ray reaches `R`. -/
def RegisteredAt {rs : ℝ} (R : ℝ) (γ : OutgoingRay rs) : Prop := ∃ v ∈ γ.dom, R ≤ γ.r v

/-- **THEOREM** (nothing from inside reaches outside). A signal emitted at or inside the horizon is
never registered by a clock at any `R > r_s`. -/
theorem never_registered {rs R : ℝ} (hrs : 0 < rs) (hR : rs < R) (γ : OutgoingRay rs)
    (h0 : γ.r γ.v₀ ≤ rs) : ¬ RegisteredAt R γ := by
  rintro ⟨v, hv, hRv⟩
  have := γ.trapped hrs h0 v hv
  linarith

/-- A radially infalling clock with its signals. Its radius along its own proper time `τ` is
strictly decreasing and equals `r_s` at `τh`. At each of its moments `σ` it sends an outgoing
radial ray from where it is. -/
structure RadialEmitter (rs : ℝ) where
  /-- Radius along the clock's own proper time. -/
  r : ℝ → ℝ
  infall : StrictAnti r
  /-- The clock's own time at the horizon. -/
  τh : ℝ
  cross : r τh = rs
  /-- The outgoing ray sent at own time `σ`. -/
  signal : ℝ → OutgoingRay rs
  signal_start : ∀ σ, (signal σ).r (signal σ).v₀ = r σ

/-- **Named hypothesis.** A signal sent from outside the horizon exists for all later advanced
time. -/
def OutsideSignalsGlobal {rs : ℝ} (E : RadialEmitter rs) : Prop :=
  ∀ σ, σ < E.τh → (E.signal σ).dom = Ici (E.signal σ).v₀

section Emitter

variable {rs : ℝ} (hrs : 0 < rs) (E : RadialEmitter rs)
include hrs

/-- **THEOREM** (from the metric alone). No tick sent at or after the crossing is registered by a
clock at any `R > r_s`. -/
theorem not_registered_after {R : ℝ} (hR : rs < R) {σ : ℝ} (hσ : E.τh ≤ σ) :
    ¬ RegisteredAt R (E.signal σ) := by
  apply never_registered hrs hR
  have h := E.infall.antitone hσ
  rw [E.cross] at h
  rwa [E.signal_start]

/-- **THEOREM**. Under `OutsideSignalsGlobal`, the tick sent at `σ` is registered at `R > r_s`
exactly when `σ < τh`. -/
theorem registered_iff (hG : OutsideSignalsGlobal E) {R : ℝ} (hR : rs < R) (σ : ℝ) :
    RegisteredAt R (E.signal σ) ↔ σ < E.τh := by
  constructor
  · intro h
    by_contra hn
    exact not_registered_after hrs E hR (not_lt.1 hn) h
  · intro hσ
    have h0 : rs < (E.signal σ).r (E.signal σ).v₀ := by
      have h := E.infall hσ
      rw [E.cross] at h
      rwa [E.signal_start]
    obtain ⟨-, -, hreach⟩ := (E.signal σ).escapes hrs h0 (hG σ hσ)
    exact hreach R

omit hrs in
/-- The distant clock's latest reading of the emitter, by the emitter's own time `τ`: the highest
count `σ / τ₀` among ticks sent at `σ ≤ τ` that reach radius `R`. -/
noncomputable def record (τ₀ R : ℝ) (τ : ℝ) : ℝ :=
  latestReading τ₀ (fun σ => RegisteredAt R (E.signal σ)) τ

variable {τ₀ : ℝ} (hτ₀ : 0 < τ₀)

/-- **THEOREM** (from the metric alone). Every reading a distant clock at `R > r_s` ever gets is
at most `τh / τ₀`. -/
theorem record_capped (hτ₀ : 0 < τ₀) {R : ℝ} (hR : rs < R) {σ : ℝ} (hσ : RegisteredAt R (E.signal σ)) :
    σ / τ₀ ≤ E.τh / τ₀ := by
  refine div_le_div_of_nonneg_right ?_ hτ₀.le
  by_contra hn
  exact not_registered_after hrs E hR (not_le.1 hn).le hσ

/-- **THEOREM** (the cut-off derived). Under `OutsideSignalsGlobal`, the distant clock's latest
reading is `Horizon.outsideRecord τ₀ τh`: the record of `RegistrationCoreHorizon`, whose cut-off
there was a definition, follows from Schwarzschild null rays. -/
theorem record_eq_outsideRecord (hG : OutsideSignalsGlobal E) {R : ℝ} (hR : rs < R) :
    record E τ₀ R = (Horizon.outsideRecord τ₀ hτ₀ E.τh).count :=
  funext fun τ => latestReading_eq hτ₀ (registered_iff hrs E hG hR) τ

/-- **THEOREM** (a horizon is a pair of counts, from the metric). For a radially infalling clock
under `OutsideSignalsGlobal` and a distant clock at `R > r_s`: the distant clock's latest reading
is `Horizon.outsideRecord τ₀ τh`; the infalling clock's own count is unending; the record ends;
the two share no clock; and from any moment the infalling count advances by any amount while the
record advances by a bounded amount. -/
theorem horizon_two_clocks_derived (hG : OutsideSignalsGlobal E) {R : ℝ} (hR : rs < R)
    (p₀ : ℝ) :
    record E τ₀ R = (Horizon.outsideRecord τ₀ hτ₀ E.τh).count ∧
      (Horizon.insideCount τ₀ hτ₀).Unending ∧ (Horizon.outsideRecord τ₀ hτ₀ E.τh).Ends ∧
      ¬ (Horizon.insideCount τ₀ hτ₀).SharedClock (Horizon.outsideRecord τ₀ hτ₀ E.τh) ∧
      ∃ M : ℝ, ∀ K : ℝ, ∃ p, p₀ ≤ p ∧ K ≤ (Horizon.insideCount τ₀ hτ₀).elapsed p₀ p ∧
        (Horizon.outsideRecord τ₀ hτ₀ E.τh).elapsed p₀ p ≤ M :=
  ⟨record_eq_outsideRecord hrs E hτ₀ hG hR, Horizon.horizon_two_clocks hτ₀ E.τh p₀⟩

end Emitter

/-! ## The proposed spine clause -/

/-- **Proposed eighth spine clause: emergent time.** Every clause is about
`RegistrationCore.TickCount`s, one per system.
1. Moving clocks: any two massive inertial clocks share a clock at ratio `√(1−v₁²)/√(1−v₂²)`.
2. Light: a lightlike worldline's count ends, and no clock is shared by a family of inertial
   worldlines containing a massive and a lightlike one.
3. The twin: a round trip registers strictly fewer ticks than the clock that stayed, when some
   leg of positive length moves.
4. Acceleration: an accelerated count and an inertial count are both unending and share no
   clock.
5. Horizon: no tick an infalling clock sends at or after its crossing is registered by a clock
   outside, and under `OutsideSignalsGlobal` the outside record is `Horizon.outsideRecord`,
   which shares no clock with the infalling clock's own count. -/
def EmergentTimeClause : Prop :=
  (∀ (τ₀ : ℝ) (hτ₀ : 0 < τ₀) (v₁ v₂ : ℝ), |v₁| < 1 → |v₂| < 1 →
    (inertialCount v₂ τ₀ hτ₀).Shares (inertialCount v₁ τ₀ hτ₀)
      (properRate v₁ / properRate v₂) (properRate v₁ / properRate v₂)) ∧
  (∀ (τ₀ : ℝ) (hτ₀ : 0 < τ₀) {ι : Type} (v : ι → ℝ) (i j : ι), |v i| < 1 → |v j| = 1 →
    (inertialCount (v j) τ₀ hτ₀).Ends ∧
      ¬ ∃ G : TickCount ℝ, ∀ k, G.SharedClock (inertialCount (v k) τ₀ hτ₀)) ∧
  (∀ (τ₀ : ℝ) (hτ₀ : 0 < τ₀) (n : ℕ) (J : RoundTrip n),
    (∃ i ∈ Finset.range n, 0 < J.dt i ∧ J.v i ≠ 0) → J.travellerTicks hτ₀ < J.homeTicks hτ₀) ∧
  (∀ (τ₀ : ℝ) (hτ₀ : 0 < τ₀) (a : ℝ) (ha : 0 < a) (v : ℝ), |v| < 1 →
    (inertialCount v τ₀ hτ₀).Unending ∧ (rindlerCount a ha τ₀ hτ₀).Unending ∧
      ¬ (inertialCount v τ₀ hτ₀).SharedClock (rindlerCount a ha τ₀ hτ₀)) ∧
  (∀ (rs : ℝ), 0 < rs → ∀ (E : RadialEmitter rs) (R : ℝ), rs < R →
    (∀ σ, E.τh ≤ σ → ¬ RegisteredAt R (E.signal σ)) ∧
    ∀ (τ₀ : ℝ) (hτ₀ : 0 < τ₀), OutsideSignalsGlobal E →
      record E τ₀ R = (Horizon.outsideRecord τ₀ hτ₀ E.τh).count ∧
        ¬ (Horizon.insideCount τ₀ hτ₀).SharedClock (Horizon.outsideRecord τ₀ hτ₀ E.τh))

/-- **THEOREM**. The proposed emergent-time clause holds, with no premise beyond the named
hypothesis `OutsideSignalsGlobal` inside its horizon item. -/
theorem emergentTimeClause_holds : EmergentTimeClause := by
  refine ⟨fun τ₀ hτ₀ v₁ v₂ h₁ h₂ => inertial_shares hτ₀ h₁ h₂,
    fun τ₀ hτ₀ ι v i j hi hj => ⟨lightlike_ends hτ₀ hj, light_no_global_clock hτ₀ v hi hj⟩,
    fun τ₀ hτ₀ n J h => (twin_roundTrip hτ₀ J).2 h,
    fun τ₀ hτ₀ a ha v hv => ⟨inertialCount_unending hτ₀ hv, rindlerCount_unending hτ₀ ha,
      rindler_no_shared_clock hτ₀ ha hv⟩,
    fun rs hrs E R hR => ⟨fun σ hσ => not_registered_after hrs E hR hσ,
      fun τ₀ hτ₀ hG => ⟨record_eq_outsideRecord hrs E hτ₀ hG hR,
        Horizon.horizon_no_shared_clock hτ₀ E.τh⟩⟩⟩

#print axioms trapped_segment
#print axioms OutgoingRay.trapped
#print axioms OutgoingRay.escapes
#print axioms never_registered
#print axioms not_registered_after
#print axioms registered_iff
#print axioms record_capped
#print axioms record_eq_outsideRecord
#print axioms horizon_two_clocks_derived
#print axioms emergentTimeClause_holds

end Unification.RegistrationCore.Schwarzschild
