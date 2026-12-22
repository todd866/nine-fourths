import Unification.Leray.Emergent
import Unification.Leray.ForceBound

/-!
# Forced Navier–Stokes blowup is global in emergent time

`navierStokes_emergent_global` takes Leray's bound on all of `[0, T)`. For a forced solution the
bound holds on some `[t₁, T)` only: before `t₁` the force may hold the speed below
`A (T − t)^{-1/2}`, and the velocity may even vanish. Registered time diverges all the same, since
divergence is decided near `T`.

**THEOREM** (`EmergentNavierStokes.navierStokes_emergent_global_of_eventually`).
`navierStokes_emergent_global` with Leray's bound assumed only on `[t₁, T)`. The demand on
`[t₁, T)` is that of a `LerayBlowup` started at `t₁`, and `∫_0^{t₁}` is a finite constant.

**THEOREM** (`navierStokes_emergent_global_forced`). Let `Sc` be a clocked solution of
`du/dt = Fv(u)` on `[0, T)` whose state norm is the peak speed of a `Solution` driven by a force
with compact spatial support, and whose peak speed is unbounded as `t → T⁻`. Under the Premise P
clock, `v = u ∘ σ` solves `dv/dτ = Fv(v) / (κ (L ‖v‖/ν)³ + w₀)` for every `τ > 0`, with `σ` a
strictly increasing bijection of `[0, ∞)` onto `[0, T)`. The hypotheses are on the force and on
blowup; Leray's bound and the Duhamel formula behind it are proved
(`leray_lower_bound_forced_unconditional`).

**THEOREM** (`navierStokes_emergent_global_of_hasCompactSupport`). The same for a force with
compact support in space-time, the class of OpenAI's construction.
-/

namespace Unification.EmergentNavierStokes

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

/-- **THEOREM**. Registered time diverges at `T` if Leray's bound holds on some `[t₁, T)`. -/
theorem regTime_diverges_of_eventually (S : ClockedSolution F) {ν A κ L w₀ t₁ : ℝ}
    (hν : 0 < ν) (hA : 0 < A) (hκ : 0 < κ) (hL : 0 < L) (hw₀ : 0 < w₀) (ht₁ : t₁ ∈ Ico 0 S.T)
    (hLeray : ∀ t ∈ Ico t₁ S.T, A * (S.T - t) ^ (-(1 / 2 : ℝ)) ≤ ‖S.u t‖) :
    Tendsto (regTime S (premiseClock hκ hL hν hw₀)) (𝓝[<] S.T) atTop := by
  set c : Clock E := premiseClock hκ hL hν hw₀
  have hT : 0 < S.T - t₁ := sub_pos.mpr ht₁.2
  let B : LerayRegistration.LerayBlowup :=
    { T := S.T - t₁, ν := ν, A := A, T_pos := hT, ν_pos := hν, A_pos := hA,
      U := fun r => ‖S.u (t₁ + r)‖,
      leray := fun r hr => by
        have h := hLeray (t₁ + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have he : S.T - (t₁ + r) = S.T - t₁ - r := by ring
        rw [he] at h
        exact h }
  have hwc : ContinuousOn (fun r => c.w (S.u (t₁ + r))) (Ico 0 B.T) := by
    have h := (rate_continuousOn S c).comp (continuous_const_add t₁).continuousOn
      (fun r (hr : r ∈ Ico 0 (S.T - t₁)) => (⟨by linarith [hr.1, ht₁.1], by linarith [hr.2]⟩ :
        t₁ + r ∈ Ico 0 S.T))
    exact h
  let R : LerayRegistration.Registrar B :=
    { L := L, κ := κ, L_pos := hL, κ_pos := hκ, w := fun r => c.w (S.u (t₁ + r)),
      w_cont := hwc,
      resolves := fun r _ => by
        show κ * (L * ‖S.u (t₁ + r)‖ / ν) ^ 3 ≤ κ * (L * ‖S.u (t₁ + r)‖ / ν) ^ 3 + w₀
        linarith }
  have hdiv := LerayRegistration.demand_diverges R
  have hshift : Tendsto (fun t => t - t₁) (𝓝[<] S.T) (𝓝[<] (S.T - t₁)) :=
    (continuous_sub_right t₁).continuousWithinAt.tendsto_nhdsWithin
      (fun t (ht : t < S.T) => show t - t₁ < S.T - t₁ by linarith)
  have h1 := (hdiv.comp hshift).atTop_add (tendsto_const_nhds (x := regTime S c t₁))
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (rate_intervalIntegrable S c le_rfl ht₁.1 ht₁.2)
    (rate_intervalIntegrable S c ht₁.1 ht.1.le ht.2)
  have hcomp := intervalIntegral.integral_comp_add_left (fun s => c.w (S.u s)) t₁
    (a := 0) (b := t - t₁)
  simp only [add_zero, add_sub_cancel] at hcomp
  show (∫ r in (0 : ℝ)..(t - t₁), c.w (S.u (t₁ + r))) + regTime S c t₁ = regTime S c t
  rw [hcomp]
  unfold regTime
  rw [← hsplit]
  ring

/-- **THEOREM** (Navier–Stokes blowup is global in emergent time, Leray's bound near `T` only).
`navierStokes_emergent_global` with Leray's bound assumed only on some `[t₁, T)`. -/
theorem navierStokes_emergent_global_of_eventually (S : ClockedSolution F) {ν A κ L w₀ t₁ : ℝ}
    (hν : 0 < ν) (hA : 0 < A) (hκ : 0 < κ) (hL : 0 < L) (hw₀ : 0 < w₀) (ht₁ : t₁ ∈ Ico 0 S.T)
    (hLeray : ∀ t ∈ Ico t₁ S.T, A * (S.T - t) ^ (-(1 / 2 : ℝ)) ≤ ‖S.u t‖) :
    let c : Clock E := premiseClock hκ hL hν hw₀
    sigma S c 0 = 0 ∧ StrictMonoOn (sigma S c) (Ici 0) ∧
    MapsTo (sigma S c) (Ici 0) (Ico 0 S.T) ∧ SurjOn (sigma S c) (Ici 0) (Ico 0 S.T) ∧
    ∀ τ > 0, HasDerivAt (S.u ∘ sigma S c)
      ((κ * (L * ‖(S.u ∘ sigma S c) τ‖ / ν) ^ 3 + w₀)⁻¹ • F ((S.u ∘ sigma S c) τ)) τ := by
  intro c
  exact emergent_global (regTime_diverges_of_eventually S hν hA hκ hL hw₀ ht₁ hLeray)

end

end Unification.EmergentNavierStokes

namespace Unification.Leray

open Set Filter
open Unification.EmergentNavierStokes

noncomputable section

variable {ν : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Fv : E → E}

/-- **THEOREM** (forced Navier–Stokes blowup is global in emergent time). Let `Sc` be a clocked
solution of `du/dt = Fv(u)` on `[0, T)` whose state norm is the peak speed of a `Solution` driven
by a force with compact spatial support, whose peak speed is unbounded as `t → T⁻`. Under the
Premise P clock, `v = u ∘ σ` solves `dv/dτ = Fv(v) / (κ (L ‖v‖/ν)³ + w₀)` for every `τ > 0`, with
`σ` a strictly increasing bijection of `[0, ∞)` onto `[0, T)`. Leray's bound and the Duhamel
formula behind it are proved, not assumed. -/
theorem navierStokes_emergent_global_forced (Sc : ClockedSolution Fv) (S : Solution ν Sc.T)
    (hF : S.CompactForce) (hblow : UnboundedNear S.speed Sc.T)
    (hnorm : ∀ t ∈ Ico 0 Sc.T, ‖Sc.u t‖ = S.speed t) {κ L w₀ : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hw₀ : 0 < w₀) :
    let c : Clock E := premiseClock hκ hL S.ν_pos hw₀
    sigma Sc c 0 = 0 ∧ StrictMonoOn (sigma Sc c) (Ici 0) ∧
    MapsTo (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧ SurjOn (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧
    ∀ τ > 0, HasDerivAt (Sc.u ∘ sigma Sc c)
      ((κ * (L * ‖(Sc.u ∘ sigma Sc c) τ‖ / ν) ^ 3 + w₀)⁻¹ • Fv ((Sc.u ∘ sigma Sc c) τ)) τ := by
  obtain ⟨t₁, ht₁, hb⟩ := leray_lower_bound_forced_unconditional S hF hblow
  exact navierStokes_emergent_global_of_eventually Sc S.ν_pos
    (Real.sqrt_pos.mpr (mul_pos (bootConst_pos oseenConst_pos) S.ν_pos)) hκ hL hw₀ ht₁
    (fun t ht => (hnorm t ⟨ht₁.1.trans ht.1, ht.2⟩).symm ▸ rpow_form ht.2 (hb t ht))

/-- **THEOREM** (the same for OpenAI's force class). A force with compact support in space-time:
the conclusion of `navierStokes_emergent_global_forced`. -/
theorem navierStokes_emergent_global_of_hasCompactSupport (Sc : ClockedSolution Fv)
    (S : Solution ν Sc.T) (hf : HasCompactSupport fun z : ℝ × Space => S.f z.1 z.2)
    (hblow : UnboundedNear S.speed Sc.T)
    (hnorm : ∀ t ∈ Ico 0 Sc.T, ‖Sc.u t‖ = S.speed t) {κ L w₀ : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hw₀ : 0 < w₀) :
    let c : Clock E := premiseClock hκ hL S.ν_pos hw₀
    sigma Sc c 0 = 0 ∧ StrictMonoOn (sigma Sc c) (Ici 0) ∧
    MapsTo (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧ SurjOn (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧
    ∀ τ > 0, HasDerivAt (Sc.u ∘ sigma Sc c)
      ((κ * (L * ‖(Sc.u ∘ sigma Sc c) τ‖ / ν) ^ 3 + w₀)⁻¹ • Fv ((Sc.u ∘ sigma Sc c) τ)) τ :=
  navierStokes_emergent_global_forced Sc S (S.compactForce_of_hasCompactSupport hf) hblow hnorm
    hκ hL hw₀

end

end Unification.Leray

#print axioms Unification.EmergentNavierStokes.regTime_diverges_of_eventually
#print axioms Unification.EmergentNavierStokes.navierStokes_emergent_global_of_eventually
#print axioms Unification.Leray.navierStokes_emergent_global_forced
#print axioms Unification.Leray.navierStokes_emergent_global_of_hasCompactSupport
