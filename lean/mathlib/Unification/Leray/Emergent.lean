import Unification.Leray.DuhamelProof
import Unification.EmergentNavierStokes

/-!
# Leray's bound discharged in the registration and emergent-time theorems

`LerayRegistration` takes Leray's bound as the field `LerayBlowup.leray`, and
`EmergentNavierStokes.navierStokes_emergent_global` takes it as the hypothesis `hLeray`. This
module derives both from `Unification.Leray.Mild` for an unforced smooth compactly supported
solution that loses regularity at `T`.

**THEOREM** (`Solution.lerayBlowup`). Under `MildOseen` with `F = 0`, a solution whose peak
speed is unbounded as `t → T⁻` gives a `LerayRegistration.LerayBlowup` with `U = ‖u(·)‖_∞` and
`A = √(c₀ ν)`. Every theorem of `LerayRegistration` (`demand_diverges`, `never_registered`,
`global_in_registered_time`, …) then applies to the solution with Leray's bound proved, not
assumed.

**THEOREM** (`navierStokes_emergent_global_of_mild`). `navierStokes_emergent_global` with the
hypothesis `hLeray` replaced by: the clocked state `u(t) ∈ E` has norm `‖u(t)‖_∞` of a
`Solution` satisfying `MildOseen` with `F = 0`, whose peak speed is unbounded as `t → T⁻`.

**THEOREM** (`navierStokes_emergent_global_of_duhamel`). The same with `MildOseen` replaced by
`Duhamel`: the Oseen bound is proved (`Leray.Oseen`), and only the Duhamel formula is assumed.

**THEOREM** (`navierStokes_emergent_global_unconditional`). The same for an unforced `Solution`
(`f = 0`) with no analytic hypothesis (but see the restriction below): the Duhamel formula is proved
(`Solution.duhamelOfUnforced`, in `Unification.Leray.DuhamelProof`). The premises are the
solution class, `f = 0`, blowup of the peak speed at `T`, and that the clocked state norm is the
peak speed.

**RESTRICTION** on the last form. The unforced class is expected to contain only `u = 0`
(unique continuation for the vorticity equation; see `Unification.Leray.DuhamelProof`), so
`navierStokes_emergent_global_unconditional` may be vacuous. The forced form, on a class that is
inhabited (`exists_forced_solution`), is `navierStokes_emergent_global_forced` in
`Unification.Leray.EmergentForced`.

**ASSUMED** in the first two forms only: `MildOseen` (the Duhamel formula and the Oseen bound,
steps (B2) and (B3)) in the first; `Duhamel` (the Duhamel formula with `oseenOp`, step (B2)) in
the second. See `docs/LERAY_BOUND.md`.
-/

namespace Unification.Leray

open Set Filter
open scoped Topology
open Unification.EmergentNavierStokes

noncomputable section

variable {ν T : ℝ}

/-- An unforced solution with the mild Oseen estimate that loses regularity at `T` is a
`LerayBlowup` with `U = ‖u(·)‖_∞` and `A = √(c₀ ν)`. Leray's bound is a theorem here. -/
def Solution.lerayBlowup (S : Solution ν T) (H : MildOseen S) (hF : H.F = 0)
    (hblow : UnboundedNear S.speed T) : LerayRegistration.LerayBlowup where
  T := T
  ν := ν
  A := Real.sqrt (bootConst H.C * ν)
  T_pos := S.T_pos
  ν_pos := S.ν_pos
  A_pos := Real.sqrt_pos.mpr (mul_pos (bootConst_pos H.C_pos) S.ν_pos)
  U := S.speed
  leray := fun _ ht => leray_lower_bound_unforced_rpow S H hF hblow ht

/-- **THEOREM** (registration demand diverges, Leray's bound proved from `MildOseen`). For an
unforced solution that loses regularity at `T` and a registrar with write rate
`w ≥ κ (L ‖u‖_∞ / ν)³`, cumulative demand diverges as `t → T⁻`. -/
theorem demand_diverges_of_mild (S : Solution ν T) (H : MildOseen S) (hF : H.F = 0)
    (hblow : UnboundedNear S.speed T)
    (R : LerayRegistration.Registrar (S.lerayBlowup H hF hblow)) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..t, R.w s) (𝓝[<] T) atTop :=
  LerayRegistration.demand_diverges R

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Fv : E → E}

/-- **THEOREM** (Navier–Stokes blowup is global in emergent time, Leray's bound proved from
`MildOseen`). Let `Sc` be a clocked solution of `du/dt = Fv(u)` on `[0, T)` whose state norm is
the peak speed of an unforced `Solution` satisfying `MildOseen` that loses regularity at `T`.
Under the Premise P clock, `v = u ∘ σ` solves `dv/dτ = Fv(v) / (κ (L ‖v‖/ν)³ + w₀)` for every
`τ > 0`, with `σ` a strictly increasing bijection of `[0, ∞)` onto `[0, T)`. -/
theorem navierStokes_emergent_global_of_mild (Sc : ClockedSolution Fv) (S : Solution ν Sc.T)
    (H : MildOseen S) (hF : H.F = 0) (hblow : UnboundedNear S.speed Sc.T)
    (hnorm : ∀ t ∈ Ico 0 Sc.T, ‖Sc.u t‖ = S.speed t) {κ L w₀ : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hw₀ : 0 < w₀) :
    let c : Clock E := premiseClock hκ hL S.ν_pos hw₀
    sigma Sc c 0 = 0 ∧ StrictMonoOn (sigma Sc c) (Ici 0) ∧
    MapsTo (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧ SurjOn (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧
    ∀ τ > 0, HasDerivAt (Sc.u ∘ sigma Sc c)
      ((κ * (L * ‖(Sc.u ∘ sigma Sc c) τ‖ / ν) ^ 3 + w₀)⁻¹ • Fv ((Sc.u ∘ sigma Sc c) τ)) τ :=
  navierStokes_emergent_global Sc S.ν_pos
    (Real.sqrt_pos.mpr (mul_pos (bootConst_pos H.C_pos) S.ν_pos)) hκ hL hw₀
    (fun t ht => (hnorm t ht).symm ▸ leray_lower_bound_unforced_rpow S H hF hblow ht)

/-! ## From the Duhamel formula alone -/

/-- An unforced solution satisfying the Duhamel formula (B2) that loses regularity at `T` is a
`LerayBlowup` with `A = √(c₀ ν)`, `c₀ = 1/(256 (30√2)²)`. -/
def Solution.lerayBlowupOfDuhamel (S : Solution ν T) (D : Duhamel S) (hF : D.F = 0)
    (hblow : UnboundedNear S.speed T) : LerayRegistration.LerayBlowup :=
  S.lerayBlowup D.toMildOseen hF hblow

/-- **THEOREM** (Navier–Stokes blowup is global in emergent time, from the Duhamel formula).
As `navierStokes_emergent_global_of_mild`, with `MildOseen` replaced by `Duhamel`: the Oseen
bound is proved, and only the Duhamel formula (B2) is assumed. -/
theorem navierStokes_emergent_global_of_duhamel (Sc : ClockedSolution Fv) (S : Solution ν Sc.T)
    (D : Duhamel S) (hF : D.F = 0) (hblow : UnboundedNear S.speed Sc.T)
    (hnorm : ∀ t ∈ Ico 0 Sc.T, ‖Sc.u t‖ = S.speed t) {κ L w₀ : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hw₀ : 0 < w₀) :
    let c : Clock E := premiseClock hκ hL S.ν_pos hw₀
    sigma Sc c 0 = 0 ∧ StrictMonoOn (sigma Sc c) (Ici 0) ∧
    MapsTo (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧ SurjOn (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧
    ∀ τ > 0, HasDerivAt (Sc.u ∘ sigma Sc c)
      ((κ * (L * ‖(Sc.u ∘ sigma Sc c) τ‖ / ν) ^ 3 + w₀)⁻¹ • Fv ((Sc.u ∘ sigma Sc c) τ)) τ :=
  navierStokes_emergent_global_of_mild Sc S D.toMildOseen hF hblow hnorm hκ hL hw₀

/-! ## Unconditional, for unforced solutions -/

/-- An unforced solution that loses regularity at `T` is a `LerayBlowup` with
`A = √(c₀ ν)`, `c₀ = 1/(256 (30√2)²)`. No analytic hypothesis: the Duhamel formula is proved. -/
def Solution.lerayBlowupUnforced (S : Solution ν T) (hf : S.Unforced)
    (hblow : UnboundedNear S.speed T) : LerayRegistration.LerayBlowup :=
  S.lerayBlowupOfDuhamel (S.duhamelOfUnforced hf) rfl hblow

/-- **THEOREM** (Navier–Stokes blowup is global in emergent time, unconditional for unforced
solutions). Let `Sc` be a clocked solution of `du/dt = Fv(u)` on `[0, T)` whose state norm is
the peak speed of an unforced `Solution` (`f = 0`) whose peak speed is unbounded as `t → T⁻`.
Under the Premise P clock, `v = u ∘ σ` solves `dv/dτ = Fv(v) / (κ (L ‖v‖/ν)³ + w₀)` for every
`τ > 0`, with `σ` a strictly increasing bijection of `[0, ∞)` onto `[0, T)`. Leray's bound and
the Duhamel formula behind it are proved, not assumed.

**RESTRICTION.** The unforced class is expected to be `{u = 0}`, so this may be vacuous; the
forced form is `navierStokes_emergent_global_forced`. -/
theorem navierStokes_emergent_global_unconditional (Sc : ClockedSolution Fv)
    (S : Solution ν Sc.T) (hf : S.Unforced) (hblow : UnboundedNear S.speed Sc.T)
    (hnorm : ∀ t ∈ Ico 0 Sc.T, ‖Sc.u t‖ = S.speed t) {κ L w₀ : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hw₀ : 0 < w₀) :
    let c : Clock E := premiseClock hκ hL S.ν_pos hw₀
    sigma Sc c 0 = 0 ∧ StrictMonoOn (sigma Sc c) (Ici 0) ∧
    MapsTo (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧ SurjOn (sigma Sc c) (Ici 0) (Ico 0 Sc.T) ∧
    ∀ τ > 0, HasDerivAt (Sc.u ∘ sigma Sc c)
      ((κ * (L * ‖(Sc.u ∘ sigma Sc c) τ‖ / ν) ^ 3 + w₀)⁻¹ • Fv ((Sc.u ∘ sigma Sc c) τ)) τ :=
  navierStokes_emergent_global_of_duhamel Sc S (S.duhamelOfUnforced hf) rfl hblow hnorm hκ hL hw₀

end

end Unification.Leray

#print axioms Unification.Leray.demand_diverges_of_mild
#print axioms Unification.Leray.navierStokes_emergent_global_of_mild
#print axioms Unification.Leray.navierStokes_emergent_global_of_duhamel
#print axioms Unification.Leray.navierStokes_emergent_global_unconditional
