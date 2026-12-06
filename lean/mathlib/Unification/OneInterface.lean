import Mathlib.Topology.Order.IntermediateValue
import Unification.BitPriceUniform

/-!
# One Self-Similar Interface vs. Two-Interface Breaks (Discharging Residual H1'')

This module discharges residual hypothesis **H1''** (`IsUniformExcess`) via a self-similar
single-interface cycle and formalizes both passive and active two-interface breaks of single-scale
self-similarity.

## Physical Status & Known Phenomenology

Every mathematical theorem in this file concerns finite cuts, shell ledgers, thermal baths, and
registration cycles. All physical identifications below are explicitly **CONJECTURE** (intended
instances, not proved from fluid PDEs), and we do **not** claim novelty over the established
fluid-mechanics phenomenology:

- **Polymer-laden / viscoelastic turbulence (CONJECTURE as an instance of a coupled second
  interface):** the time-scale criterion `τ_p ~ τ(k)` and scale-by-scale fluid-plus-polymer flux
  budget `Π_f + Π_p + D_f + D_p = ε_inj` are well-known mainstream results (Lumley 1969; Virk 1975;
  Tabor & de Gennes 1986; Valente, da Silva & Pinho 2014, 2016; Rosti, Perlekar & Mitra 2023),
  including high-`k` polymer backscatter and low-`Re` elastic/EIT regimes (Groisman & Steinberg
  2000; Perlekar, Mitra & Pandit 2006, 2010; Singh et al. 2024).
- **Superfluid helium turbulence (CONJECTURE as an instance of an extra/alternate reset channel):**
  quantized-vortex reconnections, bottleneck crossover near the intervortex spacing `ℓ`,
  Kelvin-wave cascades, and effective viscosity `ν_eff ~ 0.1 κ` are established quantum-turbulence
  phenomenology (Vinen 1957, 2000; Stalp, Skrbek & Donnelly 1999; L'vov, Nazarenko & Rudenko 2007;
  L'vov & Nazarenko 2010; Salort et al. 2010, 2012).
- **Stably stratified / rotating flows and subthreshold waves (CONJECTURE as an instance of a
  partially subthreshold / active second channel):** Ozmidov, buoyancy, and Zeman scales as well as
  anisotropic horizontal/vertical cascades are established geophysical fluid dynamics (Dougherty
  1961; Ozmidov 1965; Zeman 1994; Lindborg 2006; Brethouwer et al. 2007; Waite 2011; Mininni,
  Rosenberg & Pouquet 2012).
- **Gravity-wave-like pass-through (CONJECTURE):** a second channel whose coupling remains strictly
  subthreshold never writes a record and leaves the one-interface ledger untouched.

## Main Results

1. **Part 1 — Self-similar interface discharges `H1''` (`IsUniformExcess`):**
   - `InterfaceCycle` & dyadic `scaleAction`: a single binary write-and-reset cycle template on one
     thermal bath together with a dyadic rescaling of dynamical time and energy scales by powers of
     `2^n` keeping the dimensionless cycle shape (write and reset excess entropy production per
     bit) fixed.
   - `SelfSimilarInterface S`: every shell's `BitRegistrationCycle` matches the rescaled template.
   - `selfSimilar_implies_uniformExcess`: proves `S.IsUniformExcess` (the bath temperature is
     common and the per-bit markup is a dimensionless property of the template).
   - `selfSimilar_derives_k41`, `selfSimilarCutoff_ratio_eq`, `cut_clock_interlock_from_selfSimilar`,
     `cut_clock_omega_nine_fourths_iff_from_selfSimilar`: derive the `-1/3` law, the `3/4` cutoff,
     and the full cut-clock interlock with **no `IsUniformExcess` hypothesis** (only one bath, no
     storage, quadratic coupling, self-similar interface, and reset law).
   - `uniformExcess_not_implies_selfSimilar`: constructive countermodel proving the converse fails
     in general (`IsUniformExcess` is strictly **weaker** than `SelfSimilarInterface`, which in turn
     strictly generalizes `IsEfficientCascade`).
2. **Part 2 — Drifting markup (`excessFactor n = c · 2^(γ n)`):**
   - `drifting_markup_scaling`: derives `u_n ~ k_n^(-(1 - γ)/3)` and transfer rate
     `1 / τ_n ~ k_n^((2 + γ)/3)`.
   - `drifting_markup_cutoff_and_cells`: with viscous reset `ν k²` and `γ < 4`, cutoff exponent is
     `3 / (4 - γ)` and 3D cells per tick scale as `Re^(9 / (4 - γ))`.
   - `drifting_markup_cell_exponent_trichotomy`: proves `γ > 0 ⟹ > 9/4`, `γ < 0 ⟹ < 9/4`,
     `γ = 0 ⟹ = 9/4` (with finite-band Landauer admissibility for `γ < 0` in
     `finite_band_negative_drift_admissible`).
3. **Part 3 — Two interfaces (passive storing, extra reset, subthreshold pass-through, and active
   two-ledger coupling):**
   - **(3a) Band-storing (`BandStoringCascade`):** fluid record flux is strictly decreasing across
     `[n₁, n₂]`, fluid energy flux is non-constant, the `-1/3` law fails in the band, fluid
     amplitude sits strictly below the one-interface value at `n₂` (with steeper shell-to-shell
     decay), fewer fluid registers are resolved below the band, and the exact one-interface law
     holds above the band (`n < n₁`).
   - **(3b) Extra reset (`extra_reset_strictly_lowers_cutoff`, `extra_reset_reduces_registers`,
     `exists_extra_reset_cutoff`):** any positive extra reset `r(k) > 0` added to `ν k²` forces the
     crossing `k_d` strictly below the one-interface cutoff `(ε / ν³)^(1/4)` (earlier resolution
     cutoff, strictly fewer registers than `Re^(9/4)`), with constructive IVT existence.
   - **(3c) Subthreshold pass-through (`SubthresholdSecondInterface`):** a second interface whose
     coupling stays strictly below threshold at all shells and wavenumbers never registers and
     leaves every one-interface law (`-1/3`, `3/4`, `9/4`, and `cut_clock_interlock`) unchanged.
   - **(3d) Active second ledger (`ActiveTwoLedgerSystem`):** two coupled shell cascades with
     bidirectional exchange `exchange n`. Proves the combined system restores a **strictly constant
     total record flux** (`fluid + second`) and constant total energy flux under uniform markup,
     while the fluid alone can break `Re^(9/4)` in **either direction**:
     `active_second_interface_injects_above_nine_fourths` (small-scale injection raises fluid flux
     and yields `> Re^(9/4)` fluid registers) and
     `active_second_interface_drains_below_nine_fourths` (draining yields `< Re^(9/4)`).
4. **Part 4 — Countermodels:**
   - `countermodel_selfSimilar_template_two_baths` & `countermodel_efficient_selfSimilar_two_baths`:
     self-similar dimensionless template across two bands coupled to two baths at different
     temperatures (`TwoBathCascade` from `BitPriceUniform`) breaks uniform excess and the `-1/3`
     law.
   - `countermodel_zero_coupling_no_change`: a second interface with zero storage, zero extra
     reset, and zero exchange leaves every one-interface conclusion unchanged.

All statements concern finite cuts, their shell ledgers, their thermal baths, and their records.
-/

namespace Unification.OneInterface

open Filter Topology Finset
open scoped BigOperators
open Unification.Landauer
open Unification.BitPriceUniform
open Unification.K41FromLedger
open Unification.Interlock
open Unification.RecordMaintenanceCost
open Unification.LedgerOrbit
open Unification.MeasuredSpacetime
open Unification.PhysicalMatMulFloor
open Unification.TimeFromReversibleWhole
open Unification.BlackHole

noncomputable section

/-! ## Section 1: Self-Similar Interface and Discharge of `H1''` (`IsUniformExcess`) -/

/-- Dimensionless write-stage excess entropy production per bit:
`η_write := σ_write / (k_B ln 2) ≥ 0`. Because `T` does not appear, this is a purely dimensionless
property of the cycle's write protocol. -/
def dimlessWriteExcess {bath : ThermalBath} (cycle : BitRegistrationCycle bath) : ℝ :=
  entropyProduction cycle.write / (bath.k * Real.log 2)

/-- Dimensionless reset-stage excess entropy production per bit:
`η_reset := σ_reset / (k_B ln 2) ≥ 0`. Purely dimensionless property of the cycle's reset stage. -/
def dimlessResetExcess {bath : ThermalBath} (cycle : BitRegistrationCycle bath) : ℝ :=
  entropyProduction cycle.reset / (bath.k * Real.log 2)

/-- Total dimensionless per-bit markup of a binary registration cycle:
`η_tot := 1 + η_write + η_reset ≥ 1`. -/
def dimlessTotalExcess {bath : ThermalBath} (cycle : BitRegistrationCycle bath) : ℝ :=
  1 + dimlessWriteExcess cycle + dimlessResetExcess cycle

theorem dimlessWriteExcess_nonneg {bath : ThermalBath} (cycle : BitRegistrationCycle bath) :
    0 ≤ dimlessWriteExcess cycle :=
  div_nonneg (entropyProduction_nonneg cycle.write)
    (mul_pos bath.hk (Real.log_pos one_lt_two)).le

theorem dimlessResetExcess_nonneg {bath : ThermalBath} (cycle : BitRegistrationCycle bath) :
    0 ≤ dimlessResetExcess cycle :=
  div_nonneg (entropyProduction_nonneg cycle.reset)
    (mul_pos bath.hk (Real.log_pos one_lt_two)).le

theorem dimlessTotalExcess_ge_one {bath : ThermalBath} (cycle : BitRegistrationCycle bath) :
    1 ≤ dimlessTotalExcess cycle := by
  unfold dimlessTotalExcess
  linarith [dimlessWriteExcess_nonneg cycle, dimlessResetExcess_nonneg cycle]

/-- **Exact dimensionless factorization of per-bit markup:**
for any binary write-and-reset cycle on `bath`, `totalHeat / (k_B T ln 2)` depends ONLY on the
dimensionless write and reset excess entropy productions (`bath.T` cancels identically). -/
theorem cycle_totalHeat_div_landauer_eq_dimlessTotalExcess {bath : ThermalBath}
    (cycle : BitRegistrationCycle bath) :
    cycle.totalHeat / landauerBitPrice bath = dimlessTotalExcess cycle := by
  rw [bitCycle_totalHeat_eq_landauer_add_excess cycle]
  unfold landauerBitPrice cycleExcessHeat cycleExcessEntropy
    dimlessTotalExcess dimlessWriteExcess dimlessResetExcess ThermalBath.kT
  have hk : bath.k ≠ 0 := bath.hk.ne'
  have hT : bath.T ≠ 0 := bath.hT.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hk, hT, hlog]
  ring

/-- On any `SingleBathCascade`, `excessFactor n` equals the dimensionless total markup of shell
`n`'s registration cycle. -/
theorem excessFactor_eq_dimlessTotalExcess {bath : ThermalBath}
    (S : SingleBathCascade bath) (n : ℕ) :
    S.excessFactor n = dimlessTotalExcess (S.shellCycle n) :=
  cycle_totalHeat_div_landauer_eq_dimlessTotalExcess (S.shellCycle n)

/-- **Single-interface cycle family (`InterfaceCycle`):**
a single binary write-and-reset cycle `template` on one common thermal bath `bath`, together with
reference dynamical time and energy scales (`tauRef`, `energyRef`) and dyadic rescaling exponents
(`timeExp`, `energyExp`).

Under the dyadic scale action `rescale n`, the dynamical time and energy scales rescale by
`(2^n)^timeExp` and `(2^n)^energyExp` while the dimensionless cycle shape `(η_write, η_reset)` on
the common bath remains fixed. -/
structure InterfaceCycle (bath : ThermalBath) where
  /-- Single binary write-and-reset cycle template on the common bath. -/
  template : BitRegistrationCycle bath
  /-- Reference dynamical time scale `τ_ref > 0` at shell `0`. -/
  tauRef : ℝ
  htauRef : 0 < tauRef
  /-- Reference dynamical energy scale `E_ref > 0` at shell `0`. -/
  energyRef : ℝ
  henergyRef : 0 < energyRef
  /-- Dyadic time-scale rescaling exponent. -/
  timeExp : ℝ
  /-- Dyadic energy-scale rescaling exponent. -/
  energyExp : ℝ

/-- A single shell's rescaled interface cycle obtained by applying the dyadic scale action to an
`InterfaceCycle` template. -/
structure RescaledInterfaceCycle (bath : ThermalBath) where
  /-- Binary write-and-reset cycle at this shell (same dimensionless shape on the common bath). -/
  cycle : BitRegistrationCycle bath
  /-- Rescaled dynamical time scale at this shell. -/
  tauScale : ℝ
  htauScale : 0 < tauScale
  /-- Rescaled dynamical energy scale at this shell. -/
  energyScale : ℝ
  henergyScale : 0 < energyScale

namespace InterfaceCycle

variable {bath : ThermalBath}

/-- **Dyadic scale action on `InterfaceCycle`:**
rescales the dynamical time scale by `(2^n)^timeExp` and the dynamical energy scale by
`(2^n)^energyExp`, leaving the write-and-reset cycle template (and its dimensionless shape on the
common bath) fixed. -/
def scaleAction (I : InterfaceCycle bath) (n : ℕ) : InterfaceCycle bath where
  template := I.template
  tauRef := I.tauRef * ((2 : ℝ) ^ n) ^ I.timeExp
  htauRef := mul_pos I.htauRef (Real.rpow_pos_of_pos (pow_pos two_pos n) _)
  energyRef := I.energyRef * ((2 : ℝ) ^ n) ^ I.energyExp
  henergyRef := mul_pos I.henergyRef (Real.rpow_pos_of_pos (pow_pos two_pos n) _)
  timeExp := I.timeExp
  energyExp := I.energyExp

/-- The rescaled cycle at dyadic shell `n`. -/
def atShell (I : InterfaceCycle bath) (n : ℕ) : RescaledInterfaceCycle bath where
  cycle := (I.scaleAction n).template
  tauScale := (I.scaleAction n).tauRef
  htauScale := (I.scaleAction n).htauRef
  energyScale := (I.scaleAction n).energyRef
  henergyScale := (I.scaleAction n).henergyRef

/-- Identity law of the dyadic scale action (`scaleAction 0 = id`). -/
theorem scaleAction_zero (I : InterfaceCycle bath) :
    I.scaleAction 0 = I := by
  cases I
  simp [scaleAction]

/-- Composition (monoid) law of the dyadic scale action:
`scaleAction n (scaleAction m I) = scaleAction (m + n) I`. -/
theorem scaleAction_add (I : InterfaceCycle bath) (m n : ℕ) :
    (I.scaleAction m).scaleAction n = I.scaleAction (m + n) := by
  have hm : 0 < (2 : ℝ) ^ m := pow_pos two_pos m
  have hn : 0 < (2 : ℝ) ^ n := pow_pos two_pos n
  cases I with
  | mk tpl tauRef htauRef energyRef henergyRef tExp eExp =>
    simp only [scaleAction, mk.injEq, true_and, and_true]
    constructor
    · rw [mul_assoc, ← Real.mul_rpow hm.le hn.le, ← pow_add]
    · rw [mul_assoc, ← Real.mul_rpow hm.le hn.le, ← pow_add]

/-- The dyadic scale action leaves every dimensionless excess quantity of the template strictly
invariant across all shells `n`. -/
theorem scaleAction_dimless_invariant (I : InterfaceCycle bath) (n : ℕ) :
    dimlessWriteExcess (I.atShell n).cycle = dimlessWriteExcess I.template ∧
    dimlessResetExcess (I.atShell n).cycle = dimlessResetExcess I.template ∧
    dimlessTotalExcess (I.atShell n).cycle = dimlessTotalExcess I.template :=
  ⟨rfl, rfl, rfl⟩

end InterfaceCycle

/-- **Self-similar interface (`SelfSimilarInterface`):**
a `SingleBathCascade bath` is driven by one self-similar interface if there exists a single
`InterfaceCycle bath` template whose dyadic rescaling reproduces every shell's dimensionless cycle
shape — both its dimensionless write excess `η_write` and its dimensionless reset excess `η_reset`
on the common bath.

This premise strictly generalizes `IsEfficientCascade` (where `η_write = η_reset = 0`) and is
strictly stronger than `IsUniformExcess` (which constrains only the sum `η_write + η_reset`). -/
structure SelfSimilarInterface {bath : ThermalBath} (S : SingleBathCascade bath) where
  /-- Single write-and-reset cycle template and dyadic scale action on the common bath. -/
  interface : InterfaceCycle bath
  /-- Every shell matches the rescaled template's dimensionless write excess. -/
  write_shape_eq : ∀ n : ℕ,
    dimlessWriteExcess (S.shellCycle n) = dimlessWriteExcess (interface.atShell n).cycle
  /-- Every shell matches the rescaled template's dimensionless reset excess. -/
  reset_shape_eq : ∀ n : ℕ,
    dimlessResetExcess (S.shellCycle n) = dimlessResetExcess (interface.atShell n).cycle

/-- **Discharge of H1'' (`selfSimilar_excessFactor_eq`):**
under a self-similar interface, every shell's `excessFactor n` equals the template's dimensionless
markup `dimlessTotalExcess hSS.interface.template`. -/
theorem selfSimilar_excessFactor_eq {bath : ThermalBath} {S : SingleBathCascade bath}
    (hSS : SelfSimilarInterface S) (n : ℕ) :
    S.excessFactor n = dimlessTotalExcess hSS.interface.template := by
  rw [excessFactor_eq_dimlessTotalExcess S n]
  unfold dimlessTotalExcess
  rw [hSS.write_shape_eq n, hSS.reset_shape_eq n]
  rfl

/-- **Main H1'' theorem (`selfSimilar_implies_uniformExcess`):**
a self-similar interface on a single common thermal bath implies `S.IsUniformExcess`: the per-bit
excess factor is identical across all shells `n`, because excess per bit is a dimensionless
property of the single template and the bath temperature is common. -/
theorem selfSimilar_implies_uniformExcess {bath : ThermalBath} {S : SingleBathCascade bath}
    (hSS : SelfSimilarInterface S) :
    S.IsUniformExcess :=
  ⟨dimlessTotalExcess hSS.interface.template, selfSimilar_excessFactor_eq hSS⟩

/-- Every efficient cascade (`σ_write = σ_reset = 0` at every shell) is realized by a self-similar
interface (with an efficient template). -/
theorem selfSimilar_of_efficient {bath : ThermalBath} {S : SingleBathCascade bath}
    (hEff : S.IsEfficientCascade) :
    Nonempty (SelfSimilarInterface S) := by
  let tpl : BitRegistrationCycle bath := excessBitCycle bath 0 le_rfl
  have hTplEff : IsEfficientCycle tpl :=
    (bitCycle_totalHeat_eq_landauer_iff_efficient tpl).mp (by
      simpa [tpl] using excessBitCycle_totalHeat bath 0 le_rfl)
  let I : InterfaceCycle bath :=
    { template := tpl
      tauRef := 1
      htauRef := one_pos
      energyRef := 1
      henergyRef := one_pos
      timeExp := -((2 : ℝ) / 3)
      energyExp := -((2 : ℝ) / 3) }
  refine ⟨{
    interface := I
    write_shape_eq := fun n => by
      unfold dimlessWriteExcess
      change entropyProduction (S.shellCycle n).write / (bath.k * Real.log 2) =
        entropyProduction tpl.write / (bath.k * Real.log 2)
      rw [(hEff n).1, hTplEff.1]
    reset_shape_eq := fun n => by
      unfold dimlessResetExcess
      change entropyProduction (S.shellCycle n).reset / (bath.k * Real.log 2) =
        entropyProduction tpl.reset / (bath.k * Real.log 2)
      rw [(hEff n).2, hTplEff.2] }⟩

/-- **Derived `-1/3` amplitude law, `-2/3` transfer time, and `3/4` Reynolds cutoff from a
self-similar interface (NO `IsUniformExcess` hypothesis, NO `IsEfficientCascade` hypothesis, NO
`eBit` input, NO K41 input):** -/
theorem selfSimilar_derives_k41 {bath : ThermalBath} {S : SingleBathCascade bath}
    (hSS : SelfSimilarInterface S) :
    let c := dimlessTotalExcess hSS.interface.template
    let ε_eff := c * S.landauerEps
    (∀ n : ℕ, S.excessFactor n = c) ∧
    (∀ n : ℕ, S.u n = (ε_eff / S.cascade.k n) ^ ((1 : ℝ) / 3)) ∧
    (∃ C : ℝ, ∀ n : ℕ, S.u n = C * (S.cascade.k n) ^ (-((1 : ℝ) / 3))) ∧
    (∀ n : ℕ, S.tau n = ε_eff ^ (-((1 : ℝ) / 3)) * (S.cascade.k n) ^ (-((2 : ℝ) / 3))) ∧
    (∀ k_d : ℝ, 0 < k_d →
      (resetRate S.nu k_d = 1 / derivedTau ε_eff k_d ↔
        k_d * S.integralLength = S.reynolds ^ ((3 : ℝ) / 4))) := by
  dsimp only
  have hUnif : S.IsUniformExcess := selfSimilar_implies_uniformExcess hSS
  have hc : ∀ n : ℕ, S.excessFactor n = dimlessTotalExcess hSS.interface.template :=
    selfSimilar_excessFactor_eq hSS
  refine ⟨hc, fun n => ?_, (S.one_third_law_iff_uniform_excess).mpr hUnif, fun n => ?_,
    fun k_d hk_d => ?_⟩
  · rw [S.shell_amplitude_general n, hc n]
  · rw [S.shell_tau_general n, hc n]
  · have hcut := S.cutoff_law_survives_of_uniformExcess hUnif hk_d
    rwa [hc 0] at hcut

/-- **Self-similar interface extended to the resolving cutoff (`SelfSimilarCutoffInterface`):**
every shell cycle AND the resolving-cutoff cycle share the same dimensionless cycle shape as the
single `InterfaceCycle bath` template. -/
structure SelfSimilarCutoffInterface {bath : ThermalBath}
    (SC : SingleBathCutoffCascade bath) extends SelfSimilarInterface SC.toSingleBathCascade where
  /-- The resolving-cutoff cycle matches the template's dimensionless write excess. -/
  cutoff_write_shape_eq :
    dimlessWriteExcess SC.cutoffCycle = dimlessWriteExcess interface.template
  /-- The resolving-cutoff cycle matches the template's dimensionless reset excess. -/
  cutoff_reset_shape_eq :
    dimlessResetExcess SC.cutoffCycle = dimlessResetExcess interface.template

theorem selfSimilarCutoff_implies_uniformExcessCutoff {bath : ThermalBath}
    {SC : SingleBathCutoffCascade bath} (hSS : SelfSimilarCutoffInterface SC) :
    SC.IsUniformExcessCutoff := by
  refine ⟨dimlessTotalExcess hSS.interface.template,
    selfSimilar_excessFactor_eq hSS.toSelfSimilarInterface, ?_⟩
  rw [cycle_totalHeat_div_landauer_eq_dimlessTotalExcess SC.cutoffCycle]
  unfold dimlessTotalExcess
  rw [hSS.cutoff_write_shape_eq, hSS.cutoff_reset_shape_eq]

/-- Derived `K = Re^(3/4)` directly from `SelfSimilarCutoffInterface` (no uniform-excess or
efficiency hypothesis). -/
theorem selfSimilarCutoff_ratio_eq {bath : ThermalBath}
    {SC : SingleBathCutoffCascade bath} (hSS : SelfSimilarCutoffInterface SC) :
    SC.cutoffRatio = SC.reynolds ^ ((3 : ℝ) / 4) :=
  SC.cutoffRatio_eq_of_uniformExcess (selfSimilarCutoff_implies_uniformExcessCutoff hSS)

/-- **Headline interlock theorem with H1'' discharged (`cut_clock_interlock_from_selfSimilar`):**
derives the full ordered heat chain (`M_bh c² / 2 < (1/128) k_B T_H ln 2 · Re^(9/4) ≤ ...`)
with **NO `IsUniformExcess` hypothesis, NO `IsEfficientCascade` hypothesis, NO `eBit` input, and
NO K41 input** — only one thermal bath, zero shell storage, quadratic coupling, one self-similar
interface (`SelfSimilarCutoffInterface`), and the viscous reset law. -/
theorem cut_clock_interlock_from_selfSimilar
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d m t : ℕ} (hd : 1 ≤ d)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    (hOv : CleanOverwriteHypothesis (hawkingBath pc M_bh hM_bh))
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    -- One bath, no storage, quadratic coupling, reset law, and ONE self-similar interface
    -- (ZERO K41 input, ZERO `eBit` input, ZERO `IsUniformExcess` hypothesis!)
    (cascadeBath : ThermalBath)
    (SC : SingleBathCutoffCascade cascadeBath)
    (hSS : SelfSimilarCutoffInterface SC)
    (hRe_gt : horizonInterlockThreshold pc M_bh < SC.reynolds)
    (flowRec : DimFlowRecorder d ⌊SC.cutoffRatio⌋₊ m)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
    (W : ReversibleWhole Omega)
    (C : FiniteCut Omega ({c : Mem // c ∈ tickCells simCut} → Bool) M)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t,
      ∀ o : ({c : Mem // c ∈ tickCells simCut} → Bool),
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh)) :
    let bath := hawkingBath pc M_bh hM_bh
    OrderedHeatChain
      (massEnergy pc M_bh / 2)
      ((1 / 128 : ℝ) * (bath.kT * Real.log 2) * SC.reynolds ^ ((9 : ℝ) / 4))
      ((bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t))
      (min simCut.totalHeat (bridge.run (t + 1)).totalHeat) :=
  cut_clock_interlock_from_landauer_uniform_excess hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal wf hMaint cascadeBath SC
    (selfSimilarCutoff_implies_uniformExcessCutoff hSS) hRe_gt flowRec simCut W C hCap hFresh bridge

/-- **Companion `ω = 9 / 4` interlock corollary from `SelfSimilarCutoffInterface`:** -/
theorem cut_clock_omega_nine_fourths_iff_from_selfSimilar {X CellG : Type*} {d : ℕ} (hd : 1 ≤ d)
    (bath : ThermalBath) (hOv : CleanOverwriteHypothesis bath)
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal_ledger : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat bath p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    (cascadeBath : ℝ → ThermalBath)
    (SC : ∀ R : ℝ, SingleBathCutoffCascade (cascadeBath R))
    (hSS : ∀ R : ℝ, SelfSimilarCutoffInterface (SC R))
    (ω : ℝ)
    (hRe : ∀ᶠ R in atTop, (SC R).reynolds = R)
    (exponent : Tendsto (fun n : ℕ => Real.log (Whole.recordMatrixRank n) / Real.log n)
      atTop (𝓝 ω)) :
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊(SC R).cutoffRatio⌋₊) / Real.log R)
        atTop (𝓝 1) ↔ ω = (d : ℝ) * ((3 : ℝ) / 4)) ∧
    (Tendsto (fun R => Real.log (Whole.maximalRecordSide ⌊(SC R).cutoffRatio⌋₊) / Real.log R)
        atTop (𝓝 1) ↔ ω = (9 : ℝ) / 4) :=
  cut_clock_omega_nine_fourths_iff_from_ledger hd bath hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
    hp_nonneg hp s ms regG hkT hbal_ledger wf hMaint
    (fun R => (SC R).toCascadeCutoffLedger_of_uniformExcess
      (selfSimilarCutoff_implies_uniformExcessCutoff (hSS R)))
    ω hRe exponent

/-! ### Converse Fails: `IsUniformExcess` Is Strictly Weaker Than `SelfSimilarInterface` -/

/-- Constructive binary write-stage process with specified nonnegative excess heat `q ≥ 0`
(dissipated during the copy stage rather than the reset stage). -/
def writeExcessProcess (bath : ThermalBath) (blank : Bool) (q : ℝ) (hq : 0 ≤ q) :
    ThermodynamicProcess (Ω := Bool × Bool) bath where
  initial := ProbDist.uniformBit.prod (ProbDist.pointMass blank)
  final := ProbDist.copyDist ProbDist.uniformBit
  heat := q
  second_law := by
    unfold gibbsEntropy ThermalBath.entropyChange
    rw [shannonEntropy_copyDist, shannonEntropy_prod_pointMass, sub_self, zero_add]
    exact div_nonneg hq bath.hT.le

/-- Constructive binary write-and-reset cycle placing all excess heat `q ≥ 0` into the **write**
stage while running an efficient (zero-excess) reset stage at the Landauer floor `k_B T ln 2`. -/
def writeExcessBitCycle (bath : ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    BitRegistrationCycle bath where
  blank := false
  write := writeExcessProcess bath false q hq
  write_init := rfl
  write_final := rfl
  reset := excessBitReset bath false 0 le_rfl
  reset_init := rfl
  reset_final := rfl

theorem writeExcessBitCycle_totalHeat (bath : ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    (writeExcessBitCycle bath q hq).totalHeat = landauerBitPrice bath + q := by
  simp [writeExcessBitCycle, RegistrationCycle.totalHeat, writeExcessProcess, excessBitReset]
  ring

theorem excessBitCycle_dimless (bath : ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    dimlessWriteExcess (excessBitCycle bath q hq) = 0 ∧
    dimlessResetExcess (excessBitCycle bath q hq) = q / landauerBitPrice bath := by
  have hT : bath.T ≠ 0 := bath.hT.ne'
  have hk : bath.k ≠ 0 := bath.hk.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor
  · unfold dimlessWriteExcess entropyProduction gibbsEntropy ThermalBath.entropyChange
    simp [excessBitCycle, RecordPrice.idealBitCopy, shannonEntropy_copyDist,
      shannonEntropy_prod_pointMass]
  · unfold dimlessResetExcess entropyProduction gibbsEntropy ThermalBath.entropyChange
    simp only [excessBitCycle, excessBitReset, shannonEntropy_pointMass, shannonEntropy_uniformBit]
    unfold landauerBitPrice ThermalBath.kT
    field_simp [hT, hk, hlog]
    ring

theorem writeExcessBitCycle_dimless (bath : ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    dimlessWriteExcess (writeExcessBitCycle bath q hq) = q / landauerBitPrice bath ∧
    dimlessResetExcess (writeExcessBitCycle bath q hq) = 0 := by
  have hT : bath.T ≠ 0 := bath.hT.ne'
  have hk : bath.k ≠ 0 := bath.hk.ne'
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor
  · unfold dimlessWriteExcess entropyProduction gibbsEntropy ThermalBath.entropyChange
      landauerBitPrice ThermalBath.kT
    simp only [writeExcessBitCycle, writeExcessProcess, shannonEntropy_copyDist,
      shannonEntropy_prod_pointMass]
    field_simp [hT, hk, hlog]
    ring
  · unfold dimlessResetExcess entropyProduction gibbsEntropy ThermalBath.entropyChange
    simp only [writeExcessBitCycle, excessBitReset, shannonEntropy_pointMass,
      shannonEntropy_uniformBit]
    unfold landauerBitPrice ThermalBath.kT
    field_simp [hT, hk, hlog]
    ring

/-- **Converse failure (`uniformExcess_not_implies_selfSimilar`):**
`IsUniformExcess` does **NOT** imply `SelfSimilarInterface`, so `SelfSimilarInterface` is genuinely
stronger — not a renaming of `IsUniformExcess`.

**Which premise is weaker:** `IsUniformExcess` is the strictly **weaker** premise (it constrains
only the shell-wise *sum* `η_write(n) + η_reset(n)`), whereas `SelfSimilarInterface` fixes the
full dimensionless cycle shape `(η_write, η_reset)` across all shells. Thus the exact hierarchy is:
`IsEfficientCascade S ⊊ Nonempty (SelfSimilarInterface S) ⊊ S.IsUniformExcess`.

Constructive witness: shell `0` puts excess `q > 0` entirely into its reset stage
(`excessBitCycle bath q`), while shells `n ≥ 1` put the exact same excess `q > 0` entirely into
their write stage (`writeExcessBitCycle bath q`). Every shell has the same total markup
`1 + q / (k_B T ln 2)` (`IsUniformExcess`), yet no single `InterfaceCycle` template can match both
shell `0` and shell `1`. -/
theorem uniformExcess_not_implies_selfSimilar (bath : ThermalBath) (C : ShellCascade)
    {Pi₀ nu q : ℝ} (hPi₀ : 0 < Pi₀) (hnu : 0 < nu) (hq : 0 < q) :
    ∃ S : SingleBathCascade bath,
      S.cascade = C ∧
      S.ledger.recordFlux = Pi₀ ∧
      S.nu = nu ∧
      S.IsUniformExcess ∧
      ¬ Nonempty (SelfSimilarInterface S) ∧
      ¬ S.IsEfficientCascade := by
  have hLpos : 0 < landauerBitPrice bath := landauerBitPrice_pos bath
  let ledger : ShellLedgerCut :=
    { fluxIn := fun _ => Pi₀
      fluxOut := fun _ => Pi₀
      storedRate := fun _ => 0
      hfluxIn0 := hPi₀
      chain_link := fun _ => rfl
      balance := fun _ => by ring
      no_storage := fun _ => rfl }
  let shellCycle : ℕ → BitRegistrationCycle bath := fun n =>
    if n = 0 then excessBitCycle bath q hq.le else writeExcessBitCycle bath q hq.le
  have hHeatEq : ∀ n : ℕ, (shellCycle n).totalHeat = landauerBitPrice bath + q := fun n => by
    dsimp only [shellCycle]
    split_ifs
    · exact excessBitCycle_totalHeat bath q hq.le
    · exact writeExcessBitCycle_totalHeat bath q hq.le
  have hHeatPos : ∀ n : ℕ, 0 < (shellCycle n).totalHeat := fun n => by
    rw [hHeatEq n]; linarith
  let u : ℕ → ℝ := fun n => ((shellCycle n).totalHeat * Pi₀ / C.k n) ^ ((1 : ℝ) / 3)
  let tau : ℕ → ℝ := fun n => 1 / (C.k n * u n)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n =>
    Real.rpow_pos_of_pos (div_pos (mul_pos (hHeatPos n) hPi₀) (C.k_pos n)) _
  have htau_pos : ∀ n : ℕ, 0 < tau n := fun n =>
    div_pos one_pos (mul_pos (C.k_pos n) (hu_pos n))
  have hflux : ∀ n : ℕ, u n ^ 2 / tau n = (shellCycle n).totalHeat * ledger.fluxOut n := fun n => by
    have hkn := C.k_pos n
    have hbase : 0 < (shellCycle n).totalHeat * Pi₀ / C.k n :=
      div_pos (mul_pos (hHeatPos n) hPi₀) hkn
    have hrec : u n ^ 2 / tau n = C.k n * (u n) ^ (3 : ℕ) := by
      dsimp only [tau]
      field_simp [(mul_pos hkn (hu_pos n)).ne']
    have hcube : (u n) ^ (3 : ℕ) = (shellCycle n).totalHeat * Pi₀ / C.k n := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      norm_num
    rw [hrec, hcube]
    change C.k n * ((shellCycle n).totalHeat * Pi₀ / C.k n) = (shellCycle n).totalHeat * Pi₀
    field_simp [hkn.ne']
  let S : SingleBathCascade bath :=
    { cascade := C
      ledger := ledger
      shellCycle := shellCycle
      u := u
      hu := hu_pos
      tau := tau
      htau := htau_pos
      quadratic_tau := fun _ => rfl
      flux_eq := hflux
      nu := nu
      hnu := hnu }
  have hUnif : S.IsUniformExcess := by
    refine ⟨(landauerBitPrice bath + q) / landauerBitPrice bath, fun n => ?_⟩
    unfold SingleBathCascade.excessFactor SingleBathCascade.eBit
    exact congrArg (· / landauerBitPrice bath) (hHeatEq n)
  have hNotSS : ¬ Nonempty (SelfSimilarInterface S) := by
    rintro ⟨hSS⟩
    have h0 := hSS.write_shape_eq 0
    have h1 := hSS.write_shape_eq 1
    have hw0 : dimlessWriteExcess (S.shellCycle 0) = 0 := by
      change dimlessWriteExcess (excessBitCycle bath q hq.le) = 0
      exact (excessBitCycle_dimless bath q hq.le).1
    have hw1 : dimlessWriteExcess (S.shellCycle 1) = q / landauerBitPrice bath := by
      change dimlessWriteExcess (writeExcessBitCycle bath q hq.le) = q / landauerBitPrice bath
      exact (writeExcessBitCycle_dimless bath q hq.le).1
    have hEq : dimlessWriteExcess (S.shellCycle 0) = dimlessWriteExcess (S.shellCycle 1) :=
      h0.trans h1.symm
    rw [hw0, hw1] at hEq
    have hpos : 0 < q / landauerBitPrice bath := div_pos hq hLpos
    linarith
  have hNotEff : ¬ S.IsEfficientCascade := by
    intro hEff
    have h0 := (S.eBit_eq_landauer_iff_efficient).mpr hEff 0
    have h0' : S.eBit 0 = landauerBitPrice bath + q := hHeatEq 0
    linarith
  exact ⟨S, rfl, rfl, rfl, hUnif, hNotSS, hNotEff⟩

/-- Companion strictness witness: `SelfSimilarInterface` strictly generalizes `IsEfficientCascade`
(a single template with `q > 0` satisfies `SelfSimilarInterface` without `IsEfficientCascade`). -/
theorem selfSimilar_not_implies_efficient (bath : ThermalBath) (C : ShellCascade)
    {Pi₀ nu q : ℝ} (hPi₀ : 0 < Pi₀) (hnu : 0 < nu) (hq : 0 < q) :
    ∃ S : SingleBathCascade bath,
      Nonempty (SelfSimilarInterface S) ∧ ¬ S.IsEfficientCascade := by
  have hLpos : 0 < landauerBitPrice bath := landauerBitPrice_pos bath
  let tpl := excessBitCycle bath q hq.le
  have hHeatPos : 0 < tpl.totalHeat := by
    rw [excessBitCycle_totalHeat bath q hq.le]; linarith
  let ledger : ShellLedgerCut :=
    { fluxIn := fun _ => Pi₀
      fluxOut := fun _ => Pi₀
      storedRate := fun _ => 0
      hfluxIn0 := hPi₀
      chain_link := fun _ => rfl
      balance := fun _ => by ring
      no_storage := fun _ => rfl }
  let u : ℕ → ℝ := fun n => (tpl.totalHeat * Pi₀ / C.k n) ^ ((1 : ℝ) / 3)
  let tau : ℕ → ℝ := fun n => 1 / (C.k n * u n)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n =>
    Real.rpow_pos_of_pos (div_pos (mul_pos hHeatPos hPi₀) (C.k_pos n)) _
  have htau_pos : ∀ n : ℕ, 0 < tau n := fun n =>
    div_pos one_pos (mul_pos (C.k_pos n) (hu_pos n))
  have hflux : ∀ n : ℕ, u n ^ 2 / tau n = tpl.totalHeat * ledger.fluxOut n := fun n => by
    have hkn := C.k_pos n
    have hbase : 0 < tpl.totalHeat * Pi₀ / C.k n := div_pos (mul_pos hHeatPos hPi₀) hkn
    have hrec : u n ^ 2 / tau n = C.k n * (u n) ^ (3 : ℕ) := by
      dsimp only [tau]; field_simp [(mul_pos hkn (hu_pos n)).ne']
    have hcube : (u n) ^ (3 : ℕ) = tpl.totalHeat * Pi₀ / C.k n := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num
    rw [hrec, hcube]
    change C.k n * (tpl.totalHeat * Pi₀ / C.k n) = tpl.totalHeat * Pi₀
    field_simp [hkn.ne']
  let S : SingleBathCascade bath :=
    { cascade := C, ledger := ledger, shellCycle := fun _ => tpl,
      u := u, hu := hu_pos, tau := tau, htau := htau_pos,
      quadratic_tau := fun _ => rfl, flux_eq := hflux, nu := nu, hnu := hnu }
  let I : InterfaceCycle bath :=
    { template := tpl, tauRef := 1, htauRef := one_pos, energyRef := 1, henergyRef := one_pos,
      timeExp := -((2 : ℝ) / 3), energyExp := -((2 : ℝ) / 3) }
  refine ⟨S, ⟨{ interface := I, write_shape_eq := fun _ => rfl, reset_shape_eq := fun _ => rfl }⟩, ?_⟩
  intro hEff
  have h0 := (S.eBit_eq_landauer_iff_efficient).mpr hEff 0
  have h0' : S.eBit 0 = landauerBitPrice bath + q := excessBitCycle_totalHeat bath q hq.le
  linarith

/-! ## Section 2: Drifting Markup (`excessFactor n = c · 2^(γ n)`) -/

/-- Dyadic ratio identity: on a `ShellCascade`, `(k_n / k₀)^γ = 2^(γ · n)`. -/
theorem shell_k_ratio_rpow_eq_two_rpow (C : ShellCascade) (γ : ℝ) (n : ℕ) :
    (C.k n / C.k₀) ^ γ = (2 : ℝ) ^ (γ * (n : ℝ)) := by
  have hkratio : C.k n / C.k₀ = (2 : ℝ) ^ n := by
    unfold ShellCascade.k
    field_simp [C.hk₀.ne']
  rw [hkratio, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]

/-- **Part (2a) — Drifting markup scaling (`drifting_markup_scaling`):**
if `excessFactor n = c · 2^(γ n)` with `c > 0`, then:
- velocity amplitude scales as `u_n = u_0 · (k_n / k₀)^(-(1 - γ)/3)`,
- transfer rate scales as `1 / τ_n = (1 / τ_0) · (k_n / k₀)^((2 + γ)/3)`. -/
theorem drifting_markup_scaling {bath : ThermalBath} (S : SingleBathCascade bath)
    {c γ : ℝ} (hc : 0 < c)
    (hDrift : ∀ n : ℕ, S.excessFactor n = c * (2 : ℝ) ^ (γ * (n : ℝ))) :
    (∀ n : ℕ, S.u n = S.u 0 * (S.cascade.k n / S.cascade.k₀) ^ (-((1 - γ) / 3))) ∧
    (∀ n : ℕ, 1 / S.tau n = (1 / S.tau 0) * (S.cascade.k n / S.cascade.k₀) ^ ((2 + γ) / 3)) := by
  have hPow : ∀ n : ℕ, S.excessFactor n = c * (S.cascade.k n / S.cascade.k₀) ^ γ := fun n => by
    rw [hDrift n, shell_k_ratio_rpow_eq_two_rpow]
  have hSc := S.power_law_excess_scaling hc hPow
  refine ⟨hSc.1, fun n => ?_⟩
  have hrPos : 0 < S.cascade.k n / S.cascade.k₀ := div_pos (S.cascade.k_pos n) S.cascade.hk₀
  rw [hSc.2.1 n, one_div, mul_inv, ← one_div, ← Real.rpow_neg hrPos.le, neg_neg]

/-- **Part (2b) — Drifting markup cutoff and 3D cells per tick (`drifting_markup_cutoff_and_cells`):**
for `γ < 4`, balancing viscous reset `ν k_d²` against the drifting transfer rate
`1 / τ_γ(k) = (U / L) · (k L)^((2 + γ)/3)` holds **if and only if**:
- cutoff ratio `k_d L = Re^(3 / (4 - γ))`,
- and in 3D, cells per tick `(k_d L)^3 = Re^(9 / (4 - γ))`. -/
theorem drifting_markup_cutoff_and_cells {U L nu k_d γ : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hk : 0 < k_d) (hγ : γ < 4) :
    let τ_γ : ℝ → ℝ := fun k => (L / U) * (k * L) ^ (-((2 + γ) / 3))
    let Re := U * L / nu
    (resetRate nu k_d = 1 / τ_γ k_d ↔ k_d * L = Re ^ (3 / (4 - γ))) ∧
    (resetRate nu k_d = 1 / τ_γ k_d → (k_d * L) ^ (3 : ℕ) = Re ^ (9 / (4 - γ))) := by
  dsimp only
  have hRe : 0 < U * L / nu := div_pos (mul_pos hU hL) hnu
  have hIff := (SingleBathCascade.power_law_excess_cutoff_iff hU hL hnu hk hγ).1
  refine ⟨hIff, fun hBal => ?_⟩
  have hkdL := hIff.mp hBal
  rw [hkdL, ← Real.rpow_natCast, ← Real.rpow_mul hRe.le]
  congr 1
  push_cast
  ring

/-- **Part (2c) — Exact trichotomy for the 3D register-count exponent `9 / (4 - γ)` (`γ < 4`):**
- `γ > 0 ⟹ 9 / (4 - γ) > 9 / 4` (and `Re^(9 / (4 - γ)) > Re^(9/4)` for `Re > 1`),
- `γ < 0 ⟹ 9 / (4 - γ) < 9 / 4` (and `Re^(9 / (4 - γ)) < Re^(9/4)` for `Re > 1`),
- `γ = 0 ⟹ 9 / (4 - γ) = 9 / 4` (and `Re^(9 / (4 - γ)) = Re^(9/4)`),
- `9 / (4 - γ) = 9 / 4 ↔ γ = 0`. -/
theorem drifting_markup_cell_exponent_trichotomy {γ : ℝ} (hγ : γ < 4) :
    (0 < γ → (9 : ℝ) / 4 < 9 / (4 - γ)) ∧
    (γ < 0 → 9 / (4 - γ) < (9 : ℝ) / 4) ∧
    (γ = 0 → 9 / (4 - γ) = (9 : ℝ) / 4) ∧
    (9 / (4 - γ) = (9 : ℝ) / 4 ↔ γ = 0) ∧
    (∀ Re : ℝ, 1 < Re →
      (0 < γ → Re ^ ((9 : ℝ) / 4) < Re ^ (9 / (4 - γ))) ∧
      (γ < 0 → Re ^ (9 / (4 - γ)) < Re ^ ((9 : ℝ) / 4)) ∧
      (γ = 0 → Re ^ (9 / (4 - γ)) = Re ^ ((9 : ℝ) / 4))) := by
  have h4mγ : 0 < 4 - γ := by linarith
  have hgt : 0 < γ → (9 : ℝ) / 4 < 9 / (4 - γ) := fun hpos =>
    div_lt_div_of_pos_left (by norm_num) h4mγ (by linarith)
  have hlt : γ < 0 → 9 / (4 - γ) < (9 : ℝ) / 4 := fun hneg =>
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have heq : γ = 0 → 9 / (4 - γ) = (9 : ℝ) / 4 := fun h0 => by
    rw [h0]; norm_num
  have hiff : 9 / (4 - γ) = (9 : ℝ) / 4 ↔ γ = 0 := by
    constructor
    · intro h
      have hcross := (div_eq_div_iff h4mγ.ne' (by norm_num : (4 : ℝ) ≠ 0)).mp h
      linarith
    · exact heq
  refine ⟨hgt, hlt, heq, hiff, fun Re hRe => ⟨fun hpos => ?_, fun hneg => ?_, fun h0 => ?_⟩⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt hRe (hgt hpos)
  · exact Real.rpow_lt_rpow_of_exponent_lt hRe (hlt hneg)
  · rw [heq h0]

/-- Finite-band Landauer admissibility of negative drift (`γ < 0`): although an *infinite* cascade
cannot sustain `γ < 0` without eventually crossing `1` (`power_law_excess_landauer_admissible`),
on any finite inertial range `0 ≤ n ≤ N` choosing `c ≥ 2^(-γ N)` keeps `1 ≤ c · 2^(γ n)` for every
shell `n ≤ N`. -/
theorem finite_band_negative_drift_admissible {γ c : ℝ} {N : ℕ}
    (hγ : γ < 0) (hc : (2 : ℝ) ^ (-γ * (N : ℝ)) ≤ c) :
    ∀ n : ℕ, n ≤ N → 1 ≤ c * (2 : ℝ) ^ (γ * (n : ℝ)) := by
  intro n hn
  have h2pos : (0 : ℝ) < 2 := two_pos
  have hnR : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn
  have hprod_le : (2 : ℝ) ^ (γ * (N : ℝ)) ≤ (2 : ℝ) ^ (γ * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  have hinv : (2 : ℝ) ^ (-γ * (N : ℝ)) * (2 : ℝ) ^ (γ * (N : ℝ)) = 1 := by
    rw [← Real.rpow_add h2pos]
    have h0 : -γ * (N : ℝ) + γ * (N : ℝ) = 0 := by ring
    rw [h0, Real.rpow_zero]
  have hposN : 0 < (2 : ℝ) ^ (γ * (N : ℝ)) := Real.rpow_pos_of_pos h2pos _
  have hcpos : 0 < c := lt_of_lt_of_le (Real.rpow_pos_of_pos h2pos _) hc
  calc
    (1 : ℝ) = (2 : ℝ) ^ (-γ * (N : ℝ)) * (2 : ℝ) ^ (γ * (N : ℝ)) := hinv.symm
    _ ≤ c * (2 : ℝ) ^ (γ * (N : ℝ)) := mul_le_mul_of_nonneg_right hc hposN.le
    _ ≤ c * (2 : ℝ) ^ (γ * (n : ℝ)) := mul_le_mul_of_nonneg_left hprod_le hcpos.le

/-! ## Section 3: Two Interfaces — Passive Storage, Extra Reset, Subthreshold, and Active Coupling -/

/-! ### Part (3a): Passive Band-Storing Second Interface

**CONJECTURE (physical instance):** in high-`Re`, moderate-`De` polymer-laden turbulence, elastic
stretching diverts nonlinear fluid flux into polymer modes across the scale band where polymer
relaxation time matches eddy turnover time, steepening the fluid spectrum while preserving `-5/3`
at scales much larger than the band (known mainstream phenomenology: Lumley 1969; Virk 1975;
Tabor & de Gennes 1986; Valente et al. 2014, 2016; Rosti et al. 2023). -/

/-- **Band-storing second interface (`BandStoringCascade`):**
a single-bath fluid shell cascade with a self-similar fluid registration template (uniform markup
`c ≥ 1`), coupled in the shell band `[n₁, n₂]` to a passive second subsystem that stores a fraction
`f n ∈ (0, 1)` of incoming fluid record flux (`f n = 0` outside `[n₁, n₂]`). -/
structure BandStoringCascade (bath : ThermalBath) where
  /-- Dyadic shell cascade `k_n = 2^n k₀`. -/
  cascade : ShellCascade
  /-- Upper (large-scale) and lower (small-scale) shell endpoints of the coupling band `[n₁, n₂]`. -/
  n₁ : ℕ
  n₂ : ℕ
  hn : n₁ ≤ n₂
  /-- Fluid record flux entering shell `n`. -/
  fluxIn : ℕ → ℝ
  /-- Fluid record flux leaving shell `n` to shell `n + 1`. -/
  fluxOut : ℕ → ℝ
  /-- Record rate diverted (stored) into the second interface at shell `n`. -/
  storedRate : ℕ → ℝ
  /-- Storage fraction `f n` diverted to the second interface at shell `n`. -/
  f : ℕ → ℝ
  /-- Positive fluid record flux injected at shell `0`. -/
  hfluxIn0 : 0 < fluxIn 0
  /-- Fluid cascade chain link: `fluxIn (n + 1) = fluxOut n`. -/
  chain_link : ∀ n, fluxIn (n + 1) = fluxOut n
  /-- Shell balance: incoming fluid flux splits into outgoing fluid flux plus stored rate. -/
  balance : ∀ n, fluxIn n = fluxOut n + storedRate n
  /-- Storage fraction law: `storedRate n = f n * fluxIn n`. -/
  stored_eq : ∀ n, storedRate n = f n * fluxIn n
  /-- Strictly positive storage fraction across the band `[n₁, n₂]`. -/
  hf_band_pos : ∀ n, n₁ ≤ n → n ≤ n₂ → 0 < f n
  /-- Strictly sub-unit storage fraction across `[n₁, n₂]` (fluid flux remains positive). -/
  hf_band_lt_one : ∀ n, n₁ ≤ n → n ≤ n₂ → f n < 1
  /-- Zero storage outside `[n₁, n₂]`. -/
  hf_outside : ∀ n, n < n₁ ∨ n₂ < n → f n = 0
  /-- Single self-similar fluid registration template on `bath` (constant `eBit`). -/
  template : BitRegistrationCycle bath
  shellCycle : ℕ → BitRegistrationCycle bath
  write_shape_eq : ∀ n, dimlessWriteExcess (shellCycle n) = dimlessWriteExcess template
  reset_shape_eq : ∀ n, dimlessResetExcess (shellCycle n) = dimlessResetExcess template
  /-- Fluid velocity amplitude `u n > 0` and quadratic transfer time `tau n > 0`. -/
  u : ℕ → ℝ
  hu : ∀ n, 0 < u n
  tau : ℕ → ℝ
  htau : ∀ n, 0 < tau n
  quadratic_tau : ∀ n, tau n = 1 / (cascade.k n * u n)
  /-- Fluid shell energy flux equals `(erasure heat per bit) × (fluid outgoing record flux)`. -/
  flux_eq : ∀ n, u n ^ 2 / tau n = (shellCycle n).totalHeat * fluxOut n
  /-- Kinematic viscosity `ν > 0`. -/
  nu : ℝ
  hnu : 0 < nu

namespace BandStoringCascade

variable {bath : ThermalBath}

/-- Constant fluid per-bit energy price `eBit = template.totalHeat` from the self-similar template. -/
def eBit (B : BandStoringCascade bath) : ℝ :=
  B.template.totalHeat

theorem eBit_pos (B : BandStoringCascade bath) : 0 < B.eBit :=
  lt_of_lt_of_le (landauerBitPrice_pos bath) B.template.totalHeat_ge_landauer

theorem shellCycle_heat_eq (B : BandStoringCascade bath) (n : ℕ) :
    (B.shellCycle n).totalHeat = B.eBit := by
  have hLne : landauerBitPrice bath ≠ 0 := (landauerBitPrice_pos bath).ne'
  have h1 := cycle_totalHeat_div_landauer_eq_dimlessTotalExcess (B.shellCycle n)
  have h2 := cycle_totalHeat_div_landauer_eq_dimlessTotalExcess B.template
  have hdim : dimlessTotalExcess (B.shellCycle n) = dimlessTotalExcess B.template := by
    unfold dimlessTotalExcess
    rw [B.write_shape_eq n, B.reset_shape_eq n]
  rw [hdim, ← h2] at h1
  exact (div_left_inj₀ hLne).mp h1

/-- One-interface baseline energy flux injected at shell `0`: `ε₀ := eBit · fluxIn 0`. -/
def baselineEps (B : BandStoringCascade bath) : ℝ :=
  B.eBit * B.fluxIn 0

theorem baselineEps_pos (B : BandStoringCascade bath) : 0 < B.baselineEps :=
  mul_pos B.eBit_pos B.hfluxIn0

/-- Actual fluid energy flux leaving shell `n`: `ε_f(n) := eBit · fluxOut n`. -/
def fluidEnergyFlux (B : BandStoringCascade bath) (n : ℕ) : ℝ :=
  B.eBit * B.fluxOut n

theorem fluxOut_eq_one_sub_mul_fluxIn (B : BandStoringCascade bath) (n : ℕ) :
    B.fluxOut n = (1 - B.f n) * B.fluxIn n := by
  have hbal := B.balance n
  rw [B.stored_eq n] at hbal
  linarith

theorem f_lt_one (B : BandStoringCascade bath) (n : ℕ) : B.f n < 1 := by
  by_cases h1 : n < B.n₁
  · rw [B.hf_outside n (Or.inl h1)]; exact zero_lt_one
  · by_cases h2 : B.n₂ < n
    · rw [B.hf_outside n (Or.inr h2)]; exact zero_lt_one
    · exact B.hf_band_lt_one n (Nat.not_lt.mp h1) (Nat.not_lt.mp h2)

theorem f_nonneg (B : BandStoringCascade bath) (n : ℕ) : 0 ≤ B.f n := by
  by_cases h1 : n < B.n₁
  · rw [B.hf_outside n (Or.inl h1)]
  · by_cases h2 : B.n₂ < n
    · rw [B.hf_outside n (Or.inr h2)]
    · exact (B.hf_band_pos n (Nat.not_lt.mp h1) (Nat.not_lt.mp h2)).le

theorem fluxIn_and_fluxOut_pos (B : BandStoringCascade bath) :
    ∀ n : ℕ, 0 < B.fluxIn n ∧ 0 < B.fluxOut n := by
  intro n
  induction n with
  | zero =>
    refine ⟨B.hfluxIn0, ?_⟩
    rw [B.fluxOut_eq_one_sub_mul_fluxIn 0]
    exact mul_pos (sub_pos.mpr (B.f_lt_one 0)) B.hfluxIn0
  | succ n ih =>
    have hin : 0 < B.fluxIn (n + 1) := by rw [B.chain_link n]; exact ih.2
    refine ⟨hin, ?_⟩
    rw [B.fluxOut_eq_one_sub_mul_fluxIn (n + 1)]
    exact mul_pos (sub_pos.mpr (B.f_lt_one (n + 1))) hin

theorem fluxIn_pos (B : BandStoringCascade bath) (n : ℕ) : 0 < B.fluxIn n :=
  (B.fluxIn_and_fluxOut_pos n).1

theorem fluxOut_pos (B : BandStoringCascade bath) (n : ℕ) : 0 < B.fluxOut n :=
  (B.fluxIn_and_fluxOut_pos n).2

/-- Outgoing fluid flux is nonincreasing along the entire cascade. -/
theorem fluxOut_antitone (B : BandStoringCascade bath) : Antitone B.fluxOut := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [B.fluxOut_eq_one_sub_mul_fluxIn (n + 1), B.chain_link n]
  have hf := B.f_nonneg (n + 1)
  have hout := B.fluxOut_pos n
  nlinarith

/-- Fluid flux at every shell is bounded above by the injected flux `fluxIn 0`. -/
theorem fluxOut_le_fluxIn0 (B : BandStoringCascade bath) (n : ℕ) :
    B.fluxOut n ≤ B.fluxIn 0 := by
  have h0 : B.fluxOut 0 ≤ B.fluxIn 0 := by
    rw [B.fluxOut_eq_one_sub_mul_fluxIn 0]
    nlinarith [B.f_nonneg 0, B.hfluxIn0]
  exact le_trans (B.fluxOut_antitone (Nat.zero_le n)) h0

/-- Exact fluid amplitude at shell `n`: `u_n = (ε_f(n) / k_n)^(1/3)`. -/
theorem shell_amplitude_eq (B : BandStoringCascade bath) (n : ℕ) :
    B.u n = (B.fluidEnergyFlux n / B.cascade.k n) ^ ((1 : ℝ) / 3) := by
  have hflux : B.u n ^ 2 / B.tau n = B.fluidEnergyFlux n := by
    rw [B.flux_eq n, B.shellCycle_heat_eq n]
    rfl
  exact amplitude_of_quadratic_flux (B.cascade.k_pos n) (B.hu n)
    (mul_pos B.eBit_pos (B.fluxOut_pos n)) (B.quadratic_tau n) hflux

/-- **Above the band (`n < n₁`, large scales):**
fluid record flux stays identically equal to `fluxIn 0` and the exact one-interface `-1/3` law
holds with `ε₀ = eBit · fluxIn 0`. -/
theorem above_band_one_interface_holds (B : BandStoringCascade bath) :
    ∀ n < B.n₁,
      B.fluxIn n = B.fluxIn 0 ∧
      B.fluxOut n = B.fluxIn 0 ∧
      B.fluidEnergyFlux n = B.baselineEps ∧
      B.u n = (B.baselineEps / B.cascade.k n) ^ ((1 : ℝ) / 3) := by
  have hflux_above : ∀ n < B.n₁, B.fluxIn n = B.fluxIn 0 ∧ B.fluxOut n = B.fluxIn 0 := by
    intro n
    induction n with
    | zero =>
      intro h0
      have hf0 : B.f 0 = 0 := B.hf_outside 0 (Or.inl h0)
      have hout : B.fluxOut 0 = B.fluxIn 0 := by
        rw [B.fluxOut_eq_one_sub_mul_fluxIn 0, hf0]; ring
      exact ⟨rfl, hout⟩
    | succ n ih =>
      intro hlt
      have hprev := ih (Nat.lt_of_succ_lt hlt)
      have hin : B.fluxIn (n + 1) = B.fluxIn 0 := by rw [B.chain_link n, hprev.2]
      have hf : B.f (n + 1) = 0 := B.hf_outside (n + 1) (Or.inl hlt)
      have hout : B.fluxOut (n + 1) = B.fluxIn 0 := by
        rw [B.fluxOut_eq_one_sub_mul_fluxIn (n + 1), hf, hin]; ring
      exact ⟨hin, hout⟩
  intro n hn
  have hf := hflux_above n hn
  have hE : B.fluidEnergyFlux n = B.baselineEps := by
    unfold fluidEnergyFlux baselineEps; rw [hf.2]
  have hu : B.u n = (B.baselineEps / B.cascade.k n) ^ ((1 : ℝ) / 3) := by
    rw [B.shell_amplitude_eq n, hE]
  exact ⟨hf.1, hf.2, hE, hu⟩

/-- **Inside the band `[n₁, n₂]` — strict decrease of fluid record flux and energy flux:**
- At every shell `n ∈ [n₁, n₂]`, `fluxOut n < fluxIn n`.
- Across `[n₁, n₂]`, `fluxOut` and `fluidEnergyFlux` are strictly decreasing (`m < n ⟹ fluxOut n < fluxOut m`).
- At every shell `n ≥ n₁` (in particular at the band's lower end `n = n₂`), fluid flux and
  amplitude sit strictly below the one-interface baseline.
- Within `[n₁, n₂]`, the shell-to-shell amplitude decay ratio is strictly steeper than K41's
  `2^(-1/3)`. -/
theorem band_storing_breaks_one_interface (B : BandStoringCascade bath) :
    -- (i) Every band shell strictly drops fluid record flux
    (∀ n, B.n₁ ≤ n → n ≤ B.n₂ → B.fluxOut n < B.fluxIn n) ∧
    -- (ii) Strictly decreasing record flux and energy flux across [n₁, n₂]
    (∀ m n, B.n₁ ≤ m → m < n → n ≤ B.n₂ →
      B.fluxOut n < B.fluxOut m ∧ B.fluidEnergyFlux n < B.fluidEnergyFlux m) ∧
    -- (iii) Fluid amplitude strictly below one-interface value at every n ≥ n₁ (incl. lower end n₂)
    (∀ n, B.n₁ ≤ n → B.u n < (B.baselineEps / B.cascade.k n) ^ ((1 : ℝ) / 3)) ∧
    -- (iv) Steeper decay across the band: u_{n+1} / u_n < 2^(-1/3) for n₁ ≤ n < n₂
    (∀ n, B.n₁ ≤ n → n < B.n₂ → B.u (n + 1) / B.u n < (2 : ℝ) ^ (-((1 : ℝ) / 3))) ∧
    -- (v) The -1/3 law fails inside the band whenever n₁ < n₂
    (B.n₁ < B.n₂ → ¬ ∃ C : ℝ, ∀ n, B.n₁ ≤ n → n ≤ B.n₂ →
      B.u n = C * (B.cascade.k n) ^ (-((1 : ℝ) / 3))) := by
  have hstep : ∀ n, B.n₁ ≤ n → n ≤ B.n₂ → B.fluxOut n < B.fluxIn n := by
    intro n h1 h2
    rw [B.fluxOut_eq_one_sub_mul_fluxIn n]
    have hf := B.hf_band_pos n h1 h2
    have hin := B.fluxIn_pos n
    nlinarith
  have hdec : ∀ m n, B.n₁ ≤ m → m < n → n ≤ B.n₂ →
      B.fluxOut n < B.fluxOut m ∧ B.fluidEnergyFlux n < B.fluidEnergyFlux m := by
    intro m n hm hmn hn2
    have hsucc : B.fluxOut (m + 1) < B.fluxOut m := by
      have hs := hstep (m + 1) (by omega) (by omega)
      rwa [B.chain_link m] at hs
    have hlt : B.fluxOut n < B.fluxOut m :=
      lt_of_le_of_lt (B.fluxOut_antitone (Nat.succ_le_of_lt hmn)) hsucc
    exact ⟨hlt, mul_lt_mul_of_pos_left hlt B.eBit_pos⟩
  have hbelow_flux : ∀ n, B.n₁ ≤ n → B.fluxOut n < B.fluxIn 0 := by
    intro n hn1
    have hlt1 : B.fluxOut B.n₁ < B.fluxIn 0 := by
      have h1 := hstep B.n₁ le_rfl B.hn
      cases h0 : B.n₁ with
      | zero => rw [h0] at h1; exact h1
      | succ k =>
        rw [h0, B.chain_link k] at h1
        exact lt_of_lt_of_le h1 (B.fluxOut_le_fluxIn0 k)
    exact lt_of_le_of_lt (B.fluxOut_antitone hn1) hlt1
  have hbelow_u : ∀ n, B.n₁ ≤ n → B.u n < (B.baselineEps / B.cascade.k n) ^ ((1 : ℝ) / 3) := by
    intro n hn1
    rw [B.shell_amplitude_eq n]
    have hElt : B.fluidEnergyFlux n < B.baselineEps :=
      mul_lt_mul_of_pos_left (hbelow_flux n hn1) B.eBit_pos
    have hdiv : B.fluidEnergyFlux n / B.cascade.k n < B.baselineEps / B.cascade.k n :=
      div_lt_div_of_pos_right hElt (B.cascade.k_pos n)
    exact Real.rpow_lt_rpow
      (div_pos (mul_pos B.eBit_pos (B.fluxOut_pos n)) (B.cascade.k_pos n)).le
      hdiv (by norm_num)
  have hsteep : ∀ n, B.n₁ ≤ n → n < B.n₂ →
      B.u (n + 1) / B.u n < (2 : ℝ) ^ (-((1 : ℝ) / 3)) := by
    intro n hn1 hn2
    have h2pos : (0 : ℝ) < 2 := two_pos
    have hkn := B.cascade.k_pos n
    have hEn : 0 < B.fluidEnergyFlux n := mul_pos B.eBit_pos (B.fluxOut_pos n)
    have hEn1 : 0 < B.fluidEnergyFlux (n + 1) := mul_pos B.eBit_pos (B.fluxOut_pos (n + 1))
    have hElt : B.fluidEnergyFlux (n + 1) < B.fluidEnergyFlux n :=
      (hdec n (n + 1) hn1 (Nat.lt_succ_self n) (Nat.succ_le_of_lt hn2)).2
    rw [B.shell_amplitude_eq (n + 1), B.shell_amplitude_eq n, B.cascade.k_succ n,
      ← Real.div_rpow (div_pos hEn1 (mul_pos h2pos hkn)).le (div_pos hEn hkn).le]
    have hratio :
        (B.fluidEnergyFlux (n + 1) / (2 * B.cascade.k n)) /
          (B.fluidEnergyFlux n / B.cascade.k n) =
        (B.fluidEnergyFlux (n + 1) / B.fluidEnergyFlux n) / 2 := by
      field_simp [hkn.ne', hEn.ne']
    rw [hratio]
    have hlt_half : B.fluidEnergyFlux (n + 1) / B.fluidEnergyFlux n / 2 < (2 : ℝ)⁻¹ := by
      have hlt1 : B.fluidEnergyFlux (n + 1) / B.fluidEnergyFlux n < 1 :=
        (div_lt_one hEn).mpr hElt
      linarith
    have hpow := Real.rpow_lt_rpow (div_pos (div_pos hEn1 hEn) h2pos).le hlt_half
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)
    rwa [Real.inv_rpow h2pos.le, ← Real.rpow_neg h2pos.le] at hpow
  have hfail : B.n₁ < B.n₂ → ¬ ∃ C : ℝ, ∀ n, B.n₁ ≤ n → n ≤ B.n₂ →
      B.u n = C * (B.cascade.k n) ^ (-((1 : ℝ) / 3)) := by
    intro hlt ⟨C, hC⟩
    have hu1 := hC B.n₁ le_rfl B.hn
    have hu2 := hC B.n₂ B.hn le_rfl
    have hamp1 := B.shell_amplitude_eq B.n₁
    have hamp2 := B.shell_amplitude_eq B.n₂
    have hE1pos : 0 < B.fluidEnergyFlux B.n₁ := mul_pos B.eBit_pos (B.fluxOut_pos B.n₁)
    have hE2pos : 0 < B.fluidEnergyFlux B.n₂ := mul_pos B.eBit_pos (B.fluxOut_pos B.n₂)
    have hc1 : B.u B.n₁ * (B.cascade.k B.n₁) ^ ((1 : ℝ) / 3) = C := by
      rw [hu1, mul_assoc, ← Real.rpow_add (B.cascade.k_pos B.n₁)]; norm_num
    have hc2 : B.u B.n₂ * (B.cascade.k B.n₂) ^ ((1 : ℝ) / 3) = C := by
      rw [hu2, mul_assoc, ← Real.rpow_add (B.cascade.k_pos B.n₂)]; norm_num
    have he1 : B.u B.n₁ * (B.cascade.k B.n₁) ^ ((1 : ℝ) / 3) =
        (B.fluidEnergyFlux B.n₁) ^ ((1 : ℝ) / 3) := by
      rw [hamp1, Real.div_rpow hE1pos.le (B.cascade.k_pos B.n₁).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (B.cascade.k_pos B.n₁) _).ne']
    have he2 : B.u B.n₂ * (B.cascade.k B.n₂) ^ ((1 : ℝ) / 3) =
        (B.fluidEnergyFlux B.n₂) ^ ((1 : ℝ) / 3) := by
      rw [hamp2, Real.div_rpow hE2pos.le (B.cascade.k_pos B.n₂).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (B.cascade.k_pos B.n₂) _).ne']
    have hEqPow : (B.fluidEnergyFlux B.n₂) ^ ((1 : ℝ) / 3) =
        (B.fluidEnergyFlux B.n₁) ^ ((1 : ℝ) / 3) := by
      rw [← he2, ← he1, hc1, hc2]
    have hltE : B.fluidEnergyFlux B.n₂ < B.fluidEnergyFlux B.n₁ :=
      (hdec B.n₁ B.n₂ le_rfl hlt le_rfl).2
    have hltPow : (B.fluidEnergyFlux B.n₂) ^ ((1 : ℝ) / 3) <
        (B.fluidEnergyFlux B.n₁) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hE2pos.le hltE (by norm_num)
    linarith
  exact ⟨hstep, hdec, hbelow_u, hsteep, hfail⟩

/-- Below the band (`n ≥ n₂`), the fluid carries strictly depleted flux `ε_low < ε₀`, so its
viscous cutoff wavenumber `k_d_low = (ε_low / ν³)^(1/4)` sits strictly below the one-interface
cutoff `k_d_one = (ε₀ / ν³)^(1/4)` — giving strictly fewer fluid registers than `Re^(9/4)` when
the band starts below the integral shell (`0 < n₁`). -/
theorem below_band_fewer_fluid_registers (B : BandStoringCascade bath) (hpos : 0 < B.n₁) :
    let L := 1 / B.cascade.k₀
    let Re := B.u 0 * L / B.nu
    let k_d_low := (B.fluidEnergyFlux B.n₂ / B.nu ^ 3) ^ ((1 : ℝ) / 4)
    let k_d_one := (B.baselineEps / B.nu ^ 3) ^ ((1 : ℝ) / 4)
    k_d_low < k_d_one ∧
    k_d_one * L = Re ^ ((3 : ℝ) / 4) ∧
    k_d_low * L < Re ^ ((3 : ℝ) / 4) ∧
    (k_d_low * L) ^ (3 : ℕ) < Re ^ ((9 : ℝ) / 4) := by
  dsimp only
  have hL : 0 < 1 / B.cascade.k₀ := div_pos one_pos B.cascade.hk₀
  have hnu3 : 0 < B.nu ^ 3 := pow_pos B.hnu 3
  have hElow_pos : 0 < B.fluidEnergyFlux B.n₂ := mul_pos B.eBit_pos (B.fluxOut_pos B.n₂)
  have h0 := B.above_band_one_interface_holds 0 hpos
  have hElow_lt : B.fluidEnergyFlux B.n₂ < B.baselineEps := by
    have hlt := (B.band_storing_breaks_one_interface).2.2.1 B.n₂ B.hn
    have hamp := B.shell_amplitude_eq B.n₂
    rw [hamp] at hlt
    by_contra hge
    push Not at hge
    have hdiv : B.baselineEps / B.cascade.k B.n₂ ≤ B.fluidEnergyFlux B.n₂ / B.cascade.k B.n₂ :=
      div_le_div_of_nonneg_right hge (B.cascade.k_pos B.n₂).le
    have hpow := Real.rpow_le_rpow (div_pos B.baselineEps_pos (B.cascade.k_pos B.n₂)).le hdiv
      (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    linarith
  have hk_lt : (B.fluidEnergyFlux B.n₂ / B.nu ^ 3) ^ ((1 : ℝ) / 4) <
      (B.baselineEps / B.nu ^ 3) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (div_pos hElow_pos hnu3).le (div_lt_div_of_pos_right hElow_lt hnu3)
      (by norm_num)
  have hEps0_eq : B.baselineEps = B.u 0 ^ 3 / (1 / B.cascade.k₀) := by
    have hflux0 : B.u 0 ^ 2 / B.tau 0 = B.baselineEps := by
      rw [B.flux_eq 0, B.shellCycle_heat_eq 0]
      change B.fluidEnergyFlux 0 = B.baselineEps
      exact h0.2.2.1
    rw [B.quadratic_tau 0, B.cascade.k_zero] at hflux0
    rw [← hflux0]
    field_simp [B.cascade.hk₀.ne', (B.hu 0).ne']
  have hkone_pos : 0 < (B.baselineEps / B.nu ^ 3) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (div_pos B.baselineEps_pos hnu3) _
  have hkone_bal : resetRate B.nu ((B.baselineEps / B.nu ^ 3) ^ ((1 : ℝ) / 4)) =
      1 / derivedTau (B.u 0 ^ 3 / (1 / B.cascade.k₀)) ((B.baselineEps / B.nu ^ 3) ^ ((1 : ℝ) / 4)) := by
    rw [← hEps0_eq]
    exact (cutoff_balance_iff B.baselineEps_pos B.hnu hkone_pos).mpr rfl
  have hkone_Re : (B.baselineEps / B.nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / B.cascade.k₀) =
      (B.u 0 * (1 / B.cascade.k₀) / B.nu) ^ ((3 : ℝ) / 4) :=
    (cutoff_reynolds_iff (B.hu 0) hL B.hnu hkone_pos).mp hkone_bal
  have hklow_Re : (B.fluidEnergyFlux B.n₂ / B.nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / B.cascade.k₀) <
      (B.u 0 * (1 / B.cascade.k₀) / B.nu) ^ ((3 : ℝ) / 4) := by
    rw [← hkone_Re]
    exact mul_lt_mul_of_pos_right hk_lt hL
  have hRe_pos : 0 < B.u 0 * (1 / B.cascade.k₀) / B.nu :=
    div_pos (mul_pos (B.hu 0) hL) B.hnu
  have hcube : ((B.fluidEnergyFlux B.n₂ / B.nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / B.cascade.k₀)) ^ (3 : ℕ) <
      (B.u 0 * (1 / B.cascade.k₀) / B.nu) ^ ((9 : ℝ) / 4) := by
    have hlow_pos : 0 < (B.fluidEnergyFlux B.n₂ / B.nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / B.cascade.k₀) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos hElow_pos hnu3) _) hL
    have h3 : ((B.u 0 * (1 / B.cascade.k₀) / B.nu) ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) =
        (B.u 0 * (1 / B.cascade.k₀) / B.nu) ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRe_pos.le]
      norm_num
    rw [← h3]
    exact pow_lt_pow_left₀ hklow_Re hlow_pos.le (by norm_num)
  exact ⟨hk_lt, hkone_Re, hklow_Re, hcube⟩

/-- Non-vacuity of `BandStoringCascade`: for any bath, dyadic cascade, band `[n₁, n₂]`, uniform
band storage fraction `f₀ ∈ (0, 1)`, positive flux `Π₀`, viscosity `ν`, and fluid template `tpl`,
there exists an explicit `BandStoringCascade bath` witnessing the band-storing break. -/
theorem exists_of_const_fraction (bath : ThermalBath) (C : ShellCascade)
    (tpl : BitRegistrationCycle bath) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    {Pi₀ nu f₀ : ℝ} (hPi₀ : 0 < Pi₀) (hnu : 0 < nu) (hf0 : 0 < f₀) (hf1 : f₀ < 1) :
    ∃ B : BandStoringCascade bath,
      B.cascade = C ∧ B.n₁ = n₁ ∧ B.n₂ = n₂ ∧ B.fluxIn 0 = Pi₀ ∧
      (∀ n, n₁ ≤ n → n ≤ n₂ → B.f n = f₀) := by
  have h1mf : 0 < 1 - f₀ := by linarith
  have hHeatPos : 0 < tpl.totalHeat :=
    lt_of_lt_of_le (landauerBitPrice_pos bath) tpl.totalHeat_ge_landauer
  let f : ℕ → ℝ := fun n => if n₁ ≤ n ∧ n ≤ n₂ then f₀ else 0
  let countBefore : ℕ → ℕ := fun n =>
    if n ≤ n₁ then 0 else min n (n₂ + 1) - n₁
  let fluxIn : ℕ → ℝ := fun n => (1 - f₀) ^ countBefore n * Pi₀
  let fluxOut : ℕ → ℝ := fun n => (1 - f₀) ^ countBefore (n + 1) * Pi₀
  let storedRate : ℕ → ℝ := fun n => f n * fluxIn n
  have hStepCount : ∀ n : ℕ,
      countBefore (n + 1) = countBefore n + (if n₁ ≤ n ∧ n ≤ n₂ then 1 else 0) := by
    intro n
    dsimp only [countBefore]
    by_cases h1 : n₁ ≤ n
    · by_cases h2 : n ≤ n₂
      · have ha : ¬ n + 1 ≤ n₁ := by omega
        simp only [ha, h1, h2, and_self, ↓reduceIte]
        by_cases h0 : n ≤ n₁
        · have heq : n = n₁ := by omega
          subst heq
          simp only [le_refl, ↓reduceIte, zero_add]
          omega
        · simp only [h0, ↓reduceIte]
          omega
      · have ha : ¬ n + 1 ≤ n₁ := by omega
        have hb : ¬ n ≤ n₁ := by omega
        simp only [ha, hb, h1, h2, and_false, ↓reduceIte, add_zero]
        omega
    · have ha : n + 1 ≤ n₁ := by omega
      have hb : n ≤ n₁ := by omega
      simp [ha, hb, h1]
  have hBal : ∀ n : ℕ, fluxIn n = fluxOut n + storedRate n := by
    intro n
    dsimp only [fluxIn, fluxOut, storedRate, f]
    rw [hStepCount n]
    by_cases h : n₁ ≤ n ∧ n ≤ n₂
    · simp only [h.1, h.2, and_self, ↓reduceIte, pow_add, pow_one]
      ring
    · simp only [h, ↓reduceIte, add_zero, zero_mul]
  have hfOutPos : ∀ n : ℕ, 0 < fluxOut n := fun n =>
    mul_pos (pow_pos h1mf _) hPi₀
  let u : ℕ → ℝ := fun n => (tpl.totalHeat * fluxOut n / C.k n) ^ ((1 : ℝ) / 3)
  let tau : ℕ → ℝ := fun n => 1 / (C.k n * u n)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n =>
    Real.rpow_pos_of_pos (div_pos (mul_pos hHeatPos (hfOutPos n)) (C.k_pos n)) _
  have htau_pos : ∀ n : ℕ, 0 < tau n := fun n =>
    div_pos one_pos (mul_pos (C.k_pos n) (hu_pos n))
  let B : BandStoringCascade bath :=
    { cascade := C
      n₁ := n₁
      n₂ := n₂
      hn := hn
      fluxIn := fluxIn
      fluxOut := fluxOut
      storedRate := storedRate
      f := f
      hfluxIn0 := by
        have h0 : countBefore 0 = 0 := by simp [countBefore]
        simpa [fluxIn, h0] using hPi₀
      chain_link := fun _ => rfl
      balance := hBal
      stored_eq := fun _ => rfl
      hf_band_pos := fun n h1 h2 => by simp [f, h1, h2, hf0]
      hf_band_lt_one := fun n h1 h2 => by simp [f, h1, h2, hf1]
      hf_outside := fun n hout => by
        have hnot : ¬ (n₁ ≤ n ∧ n ≤ n₂) := by omega
        simp [f, hnot]
      template := tpl
      shellCycle := fun _ => tpl
      write_shape_eq := fun _ => rfl
      reset_shape_eq := fun _ => rfl
      u := u
      hu := hu_pos
      tau := tau
      htau := htau_pos
      quadratic_tau := fun _ => rfl
      flux_eq := fun n => by
        have hkn := C.k_pos n
        have hbase : 0 < tpl.totalHeat * fluxOut n / C.k n :=
          div_pos (mul_pos hHeatPos (hfOutPos n)) hkn
        have hrec : u n ^ 2 / tau n = C.k n * (u n) ^ (3 : ℕ) := by
          dsimp only [tau]; field_simp [(mul_pos hkn (hu_pos n)).ne']
        have hcube : (u n) ^ (3 : ℕ) = tpl.totalHeat * fluxOut n / C.k n := by
          dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num
        rw [hrec, hcube]
        field_simp [hkn.ne']
      nu := nu
      hnu := hnu }
  refine ⟨B, rfl, rfl, rfl, ?_, fun n h1 h2 => by simp [B, f, h1, h2]⟩
  have h0 : countBefore 0 = 0 := by simp [countBefore]
  simp [B, fluxIn, h0]

end BandStoringCascade

/-! ### Part (3b): Extra Reset Channel (`ν k² + r(k)`) Lowers the Resolving Cutoff

**CONJECTURE (physical instance):** an added passive reset channel (such as mutual friction in
finite-`T` superfluid He II, linear Rayleigh/Ekman drag, or small heavy particle drag; known
phenomenology in Boué et al. 2015, Biferale et al. 2019, Boffetta & Musacchio 2010, Ferrante &
Elghobashi 2003) catches the cascade transfer sooner, lowering `k_d` and reducing the resolved
register count below `Re^(9/4)`. -/

/-- **Part (3b-i) — Universal cutoff-lowering theorem (`extra_reset_strictly_lowers_cutoff`):**
for ANY positive extra reset rate `r(k_two) > 0`, any positive crossing `k_two > 0` where total
reset `ν k² + r(k)` meets transfer `1 / τ(k) = ε^(1/3) k^(2/3)` lies strictly BELOW the
one-interface cutoff `k_one = (ε / ν³)^(1/4)`. -/
theorem extra_reset_strictly_lowers_cutoff {eps nu k_two : ℝ} {r : ℝ → ℝ}
    (heps : 0 < eps) (hnu : 0 < nu) (hk : 0 < k_two)
    (hr : 0 < r k_two)
    (hBal : resetRate nu k_two + r k_two = 1 / derivedTau eps k_two) :
    k_two < (eps / nu ^ 3) ^ ((1 : ℝ) / 4) := by
  rw [derivedTransferRate_eq heps hk] at hBal
  unfold resetRate at hBal
  have hlt : nu * k_two ^ 2 < eps ^ ((1 : ℝ) / 3) * k_two ^ ((2 : ℝ) / 3) := by linarith
  have hk23 : 0 < k_two ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hk _
  have hsplit : k_two ^ (2 : ℕ) = k_two ^ ((4 : ℝ) / 3) * k_two ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hk]; norm_num
  have hlt1 : nu * k_two ^ ((4 : ℝ) / 3) * k_two ^ ((2 : ℝ) / 3) <
      eps ^ ((1 : ℝ) / 3) * k_two ^ ((2 : ℝ) / 3) := by
    calc
      nu * k_two ^ ((4 : ℝ) / 3) * k_two ^ ((2 : ℝ) / 3)
          = nu * (k_two ^ ((4 : ℝ) / 3) * k_two ^ ((2 : ℝ) / 3)) := by ring
      _ = nu * k_two ^ 2 := by rw [← hsplit]
      _ < eps ^ ((1 : ℝ) / 3) * k_two ^ ((2 : ℝ) / 3) := hlt
  have hlt2 : nu * k_two ^ ((4 : ℝ) / 3) < eps ^ ((1 : ℝ) / 3) :=
    lt_of_mul_lt_mul_right hlt1 hk23.le
  have hnu3 : 0 < nu ^ 3 := pow_pos hnu 3
  have hnu_pow : (nu ^ 3) ^ ((1 : ℝ) / 3) = nu := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnu.le]; norm_num
  have hlt3 : k_two ^ ((4 : ℝ) / 3) < (eps / nu ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [Real.div_rpow heps.le hnu3.le, hnu_pow, lt_div_iff₀ hnu]
    linarith
  have hbase : 0 < eps / nu ^ 3 := div_pos heps hnu3
  have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hk _).le hlt3
    (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)
  have hlhs : (k_two ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) = k_two := by
    rw [← Real.rpow_mul hk.le]; norm_num
  have hrhs : ((eps / nu ^ 3) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
      (eps / nu ^ 3) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hbase.le]; norm_num
  rwa [hlhs, hrhs] at hpow

/-- **Part (3b-ii) — Fewer registers under extra reset (`extra_reset_reduces_registers`):**
with `ε = U³ / L` and `Re = U L / ν`, any positive extra reset channel lowers the dimensionless
cutoff strictly below `Re^(3/4)` and the 3D register count strictly below `Re^(9/4)`. -/
theorem extra_reset_reduces_registers {U L nu k_two : ℝ} {r : ℝ → ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hk : 0 < k_two)
    (hr : 0 < r k_two)
    (hBal : resetRate nu k_two + r k_two = 1 / derivedTau (U ^ 3 / L) k_two) :
    let Re := U * L / nu
    k_two * L < Re ^ ((3 : ℝ) / 4) ∧
    (k_two * L) ^ (3 : ℕ) < Re ^ ((9 : ℝ) / 4) := by
  dsimp only
  have heps : 0 < U ^ 3 / L := div_pos (pow_pos hU 3) hL
  have hnu3 : 0 < nu ^ 3 := pow_pos hnu 3
  have hk_lt : k_two < (U ^ 3 / L / nu ^ 3) ^ ((1 : ℝ) / 4) :=
    extra_reset_strictly_lowers_cutoff heps hnu hk hr hBal
  have hkone_pos : 0 < (U ^ 3 / L / nu ^ 3) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (div_pos heps hnu3) _
  have hkone_Re : (U ^ 3 / L / nu ^ 3) ^ ((1 : ℝ) / 4) * L = (U * L / nu) ^ ((3 : ℝ) / 4) :=
    (cutoff_reynolds_iff hU hL hnu hkone_pos).mp
      ((cutoff_balance_iff heps hnu hkone_pos).mpr rfl)
  have hkL_lt : k_two * L < (U * L / nu) ^ ((3 : ℝ) / 4) := by
    rw [← hkone_Re]
    exact mul_lt_mul_of_pos_right hk_lt hL
  have hRe_pos : 0 < U * L / nu := div_pos (mul_pos hU hL) hnu
  have h3 : ((U * L / nu) ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) = (U * L / nu) ^ ((9 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRe_pos.le]; norm_num
  refine ⟨hkL_lt, ?_⟩
  rw [← h3]
  exact pow_lt_pow_left₀ hkL_lt (mul_pos hk hL).le (by norm_num)

/-- **Part (3b-iii) — Existence of the lowered crossing via IVT (`exists_extra_reset_cutoff`):**
for any continuous extra reset rate `r` that is strictly positive at the one-interface cutoff
`k_one` and lies below transfer at some `k_lo ∈ (0, k_one)`, there exists `k_two ∈ (k_lo, k_one)`
solving `ν k_two² + r(k_two) = 1 / τ(k_two)`. -/
theorem exists_extra_reset_cutoff {eps nu k_lo : ℝ} {r : ℝ → ℝ}
    (heps : 0 < eps) (hnu : 0 < nu) (hk_lo : 0 < k_lo)
    (hlo_lt : k_lo < (eps / nu ^ 3) ^ ((1 : ℝ) / 4))
    (hCont : ContinuousOn r (Set.Icc k_lo ((eps / nu ^ 3) ^ ((1 : ℝ) / 4))))
    (hUnder : resetRate nu k_lo + r k_lo < 1 / derivedTau eps k_lo)
    (hr_one : 0 < r ((eps / nu ^ 3) ^ ((1 : ℝ) / 4))) :
    ∃ k_two : ℝ,
      k_lo < k_two ∧
      k_two < (eps / nu ^ 3) ^ ((1 : ℝ) / 4) ∧
      resetRate nu k_two + r k_two = 1 / derivedTau eps k_two := by
  set k_one := (eps / nu ^ 3) ^ ((1 : ℝ) / 4)
  have hk_one_pos : 0 < k_one := Real.rpow_pos_of_pos (div_pos heps (pow_pos hnu 3)) _
  let g : ℝ → ℝ := fun k => nu * k ^ 2 + r k - eps ^ ((1 : ℝ) / 3) * k ^ ((2 : ℝ) / 3)
  have hg_cont : ContinuousOn g (Set.Icc k_lo k_one) := by
    have h1 : ContinuousOn (fun k : ℝ => nu * k ^ 2) (Set.Icc k_lo k_one) :=
      (continuous_const.mul (continuous_pow 2)).continuousOn
    have h2 : ContinuousOn (fun k : ℝ => eps ^ ((1 : ℝ) / 3) * k ^ ((2 : ℝ) / 3))
        (Set.Icc k_lo k_one) := by
      refine continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const ?_)
      intro x hx
      exact Or.inl (lt_of_lt_of_le hk_lo hx.1).ne'
    exact (h1.add hCont).sub h2
  have hg_lo : g k_lo < 0 := by
    dsimp only [g]
    rw [derivedTransferRate_eq heps hk_lo] at hUnder
    unfold resetRate at hUnder
    linarith
  have hg_one : 0 < g k_one := by
    dsimp only [g]
    have hbal := (cutoff_balance_iff heps hnu hk_one_pos).mpr rfl
    rw [derivedTransferRate_eq heps hk_one_pos] at hbal
    unfold resetRate at hbal
    linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (g k_lo) (g k_one) := ⟨hg_lo.le, hg_one.le⟩
  obtain ⟨k_two, hk_mem, hgk⟩ := intermediate_value_Icc hlo_lt.le hg_cont h0mem
  have hk_two_pos : 0 < k_two := lt_of_lt_of_le hk_lo hk_mem.1
  have hk_lo_lt : k_lo < k_two := by
    refine lt_of_le_of_ne hk_mem.1 ?_
    intro hEq
    rw [← hEq] at hgk
    linarith
  have hk_lt_one : k_two < k_one := by
    refine lt_of_le_of_ne hk_mem.2 ?_
    intro hEq
    rw [hEq] at hgk
    linarith
  refine ⟨k_two, hk_lo_lt, hk_lt_one, ?_⟩
  rw [derivedTransferRate_eq heps hk_two_pos]
  unfold resetRate
  dsimp only [g] at hgk
  linarith

/-- Explicit closed-form instance of (3b): an added quadratic reset `r(k) = c_r k²` (`c_r > 0`)
has exact crossing `k_two = (ε / (ν + c_r)³)^(1/4) < (ε / ν³)^(1/4)` and strictly fewer than
`Re^(9/4)` registers. -/
theorem extra_quadratic_reset_exact {U L nu c_r : ℝ}
    (hU : 0 < U) (hL : 0 < L) (hnu : 0 < nu) (hcr : 0 < c_r) :
    let eps := U ^ 3 / L
    let Re := U * L / nu
    let k_two := (eps / (nu + c_r) ^ 3) ^ ((1 : ℝ) / 4)
    0 < k_two ∧
    resetRate nu k_two + c_r * k_two ^ 2 = 1 / derivedTau eps k_two ∧
    k_two * L < Re ^ ((3 : ℝ) / 4) ∧
    (k_two * L) ^ (3 : ℕ) < Re ^ ((9 : ℝ) / 4) := by
  dsimp only
  have heps : 0 < U ^ 3 / L := div_pos (pow_pos hU 3) hL
  have hnu' : 0 < nu + c_r := by linarith
  set k_two := (U ^ 3 / L / (nu + c_r) ^ 3) ^ ((1 : ℝ) / 4)
  have hk_pos : 0 < k_two := Real.rpow_pos_of_pos (div_pos heps (pow_pos hnu' 3)) _
  have hBal : resetRate nu k_two + c_r * k_two ^ 2 = 1 / derivedTau (U ^ 3 / L) k_two := by
    have h1 := (cutoff_balance_iff heps hnu' hk_pos).mpr rfl
    unfold resetRate at h1 ⊢
    linarith
  have hRed := extra_reset_reduces_registers (r := fun k => c_r * k ^ 2) hU hL hnu hk_pos
    (mul_pos hcr (pow_pos hk_pos 2)) hBal
  exact ⟨hk_pos, hBal, hRed.1, hRed.2⟩

/-! ### Part (3c): Subthreshold Second Interface (Gravity-Wave-Like Pass-Through)

**CONJECTURE (physical instance):** a second channel whose coupling remains strictly below
registration threshold everywhere (gravity-wave-like pass-through, or linear subthreshold wave
modes without resonant wave breaking) never writes records, never diverts flux, and never adds
erasure resets — leaving every one-interface law completely unchanged. -/

/-- A second interface gated by a registration threshold `theta`: storage, extra reset, and excess
markup perturbation activate ONLY when the coupling signal reaches or exceeds `theta`. -/
structure GatedSecondInterface where
  /-- Registration threshold `θ`. -/
  theta : ℝ
  /-- Coupling signal amplitude at dyadic shell `n`. -/
  signal : ℕ → ℝ
  /-- Coupling signal amplitude at continuous wavenumber `k`. -/
  signalK : ℝ → ℝ
  /-- Raw storage rate that would be diverted at shell `n` if threshold were crossed. -/
  rawStore : ℕ → ℝ
  /-- Raw extra reset rate that would be added at wavenumber `k` if threshold were crossed. -/
  rawReset : ℝ → ℝ

namespace GatedSecondInterface

/-- Boolean registration indicator at shell `n`: fires iff `theta ≤ signal n`. -/
def fires (G : GatedSecondInterface) (n : ℕ) : Bool :=
  decide (G.theta ≤ G.signal n)

/-- Effective storage diverted from shell `n` (`0` whenever subthreshold). -/
def gatedStore (G : GatedSecondInterface) (n : ℕ) : ℝ :=
  if G.fires n then G.rawStore n else 0

/-- Effective extra reset rate at wavenumber `k` (`0` whenever subthreshold). -/
def gatedReset (G : GatedSecondInterface) (k : ℝ) : ℝ :=
  if G.theta ≤ G.signalK k then G.rawReset k else 0

/-- **Always-subthreshold predicate (`IsSubthreshold`):**
the second interface's coupling never reaches threshold at any shell or positive wavenumber. -/
def IsSubthreshold (G : GatedSecondInterface) : Prop :=
  (∀ n : ℕ, G.signal n < G.theta) ∧ (∀ k : ℝ, 0 < k → G.signalK k < G.theta)

theorem subthreshold_fires_false (G : GatedSecondInterface) (hSub : G.IsSubthreshold) (n : ℕ) :
    G.fires n = false := by
  unfold fires
  simp [(hSub.1 n).not_ge]

theorem subthreshold_gatedStore_zero (G : GatedSecondInterface) (hSub : G.IsSubthreshold) (n : ℕ) :
    G.gatedStore n = 0 := by
  simp [gatedStore, G.subthreshold_fires_false hSub n]

theorem subthreshold_gatedReset_zero (G : GatedSecondInterface) (hSub : G.IsSubthreshold)
    {k : ℝ} (hk : 0 < k) :
    G.gatedReset k = 0 := by
  unfold gatedReset
  simp [(hSub.2 k hk).not_ge]

end GatedSecondInterface

/-- **Part (3c) — Subthreshold pass-through leaves EVERY one-interface conclusion unchanged:**
given any single-bath cascade `S` with a self-similar interface `hSS` and any `GatedSecondInterface`
satisfying `G.IsSubthreshold`:
1. the second interface never fires (`fires n = false`), stores `0`, and adds `0` reset;
2. the coupled ledger's flux, the `-1/3` amplitude law, the `-2/3` transfer time, the `3/4`
   cutoff, and the `9/4` 3D register count all hold **unchanged**! -/
theorem subthreshold_leaves_one_interface_unchanged {bath : ThermalBath}
    {S : SingleBathCascade bath} (hSS : SelfSimilarInterface S)
    (G : GatedSecondInterface) (hSub : G.IsSubthreshold) :
    let c := dimlessTotalExcess hSS.interface.template
    let ε_eff := c * S.landauerEps
    (∀ n : ℕ, G.fires n = false ∧ G.gatedStore n = 0) ∧
    (∀ k : ℝ, 0 < k → resetRate S.nu k + G.gatedReset k = resetRate S.nu k) ∧
    (∀ n : ℕ, S.u n = (ε_eff / S.cascade.k n) ^ ((1 : ℝ) / 3)) ∧
    (∀ n : ℕ, S.tau n = ε_eff ^ (-((1 : ℝ) / 3)) * (S.cascade.k n) ^ (-((2 : ℝ) / 3))) ∧
    (∀ k_d : ℝ, 0 < k_d →
      ((resetRate S.nu k_d + G.gatedReset k_d = 1 / derivedTau ε_eff k_d) ↔
        k_d * S.integralLength = S.reynolds ^ ((3 : ℝ) / 4)) ∧
      ((resetRate S.nu k_d + G.gatedReset k_d = 1 / derivedTau ε_eff k_d) →
        (k_d * S.integralLength) ^ (3 : ℕ) = S.reynolds ^ ((9 : ℝ) / 4))) := by
  dsimp only
  have hK41 := selfSimilar_derives_k41 hSS
  refine ⟨fun n => ⟨G.subthreshold_fires_false hSub n, G.subthreshold_gatedStore_zero hSub n⟩,
    fun k hk => by rw [G.subthreshold_gatedReset_zero hSub hk, add_zero],
    hK41.2.1, hK41.2.2.2.1, fun k_d hk_d => ?_⟩
  rw [G.subthreshold_gatedReset_zero hSub hk_d, add_zero]
  have hiff := hK41.2.2.2.2 k_d hk_d
  refine ⟨hiff, fun hbal => ?_⟩
  rw [hiff.mp hbal, ← Real.rpow_natCast, ← Real.rpow_mul S.reynolds_pos.le]
  norm_num

/-- A subthreshold second interface also preserves the full cut-clock interlock unchanged. -/
theorem subthreshold_preserves_interlock
    {Omega Mem Src M X CellG : Type*}
    [DecidableEq Mem] [Fintype Mem] [Fintype Src] [Fintype M] [Nonempty M]
    {d m t : ℕ} (hd : 1 ≤ d)
    (pc : PhysicalConstants) {M_bh : ℝ} (hM_bh : 0 < M_bh)
    (hOv : CleanOverwriteHypothesis (hawkingBath pc M_bh hM_bh))
    {L mass c₁ c₂ δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    {p : ℕ → ℝ} (hp_nonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2)))
    (s : Geometry.Region X (d + 1)) (ms : MeasurerField s)
    (regG : X → Registration.Registrar CellG)
    (hkT : ∀ x, (regG x).kT = (ms.measurer x).temperature)
    (hbal : ∀ x, registrationLedger (ms.measurer x) (regG x))
    (wf : WeakFieldLimit d s ms)
    (hMaint : ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (maintenanceHeat (hawkingBath pc M_bh hM_bh) p hOv.bitsPerRewrite r₀
        (deriv (deriv (effectivePotential L wf.potential)) r₀) mass δ₀ Δv ε dt)))
    (cascadeBath : ThermalBath)
    (SC : SingleBathCutoffCascade cascadeBath)
    (hSS : SelfSimilarCutoffInterface SC)
    (G : GatedSecondInterface) (hSub : G.IsSubthreshold)
    (hRe_gt : horizonInterlockThreshold pc M_bh < SC.reynolds)
    (flowRec : DimFlowRecorder d ⌊SC.cutoffRatio⌋₊ m)
    (simCut : SimultaneousCutRun Mem Src (hawkingBath pc M_bh hM_bh) m)
    (W : ReversibleWhole Omega)
    (C : FiniteCut Omega ({c : Mem // c ∈ tickCells simCut} → Bool) M)
    (hCap : Fintype.card M ≤ histCount W C t)
    (hFresh : ∀ h ∈ realizedHistories W C t,
      ∀ o : ({c : Mem // c ∈ tickCells simCut} → Bool),
        ∃ w : Omega, history W C t w = h ∧ C.obs (W.T^[t] w) = o)
    (bridge : CutThermodynamicBridge W C Mem (hawkingBath pc M_bh hM_bh)) :
    let bath := hawkingBath pc M_bh hM_bh
    resetRate SC.nu SC.k_d + G.gatedReset SC.k_d = 1 / SC.tau_d ∧
    OrderedHeatChain
      (massEnergy pc M_bh / 2)
      ((1 / 128 : ℝ) * (bath.kT * Real.log 2) * SC.reynolds ^ ((9 : ℝ) / 4))
      ((bath.kT * Real.log 2) * (cutTime W C (t + 1) - cutTime W C t))
      (min simCut.totalHeat (bridge.run (t + 1)).totalHeat) :=
  ⟨by rw [G.subthreshold_gatedReset_zero hSub SC.hk_d, add_zero]; exact SC.cutoff_reset_balance,
   cut_clock_interlock_from_selfSimilar hd pc hM_bh hOv hL hmass hc₁ hc₂ hδ₀ hΔv hε hdt
     hp_nonneg hp s ms regG hkT hbal wf hMaint cascadeBath SC hSS hRe_gt flowRec simCut W C
     hCap hFresh bridge⟩

/-! ### Part (3d) (Addendum): Active Two-Ledger Coupled System

Because a real second
subsystem is often **active** rather than a strictly passive sink), we model a coupled two-ledger
system where the second interface runs its own shell cascade and exchanges record flux with the
fluid in **both directions**:
- **Drain (`exchange n > 0`):** fluid transfers flux to the second ledger (reducing small-scale
  fluid flux and lowering fluid registers below `Re^(9/4)` — e.g. high-`Re` polymer drag reduction,
  known phenomenology in Lumley 1969, Valente et al. 2014, Rosti et al. 2023).
- **Injection (`exchange n < 0`):** the second ledger injects flux back into the fluid at small
  scales (raising small-scale fluid flux and pushing fluid registers **above** `Re^(9/4)` —
  mirroring known phenomenology of polymer deep-dissipation backscatter, Perlekar et al. 2006, 2010;
  Valente et al. 2014; or bubbly/particle wake injection, Lance & Bataille 1991, Lucci et al. 2010,
  Risso 2018).
- **Combined conservation:** under zero storage overall (`fluid + second`), the **sum** of the two
  record fluxes is strictly constant across all shells, so the uniform-markup constant-flux law
  applies to the **combined system**, not to the fluid alone (matching the exact scale-by-scale
  FENE-P inertial budget `Π_f(k) + Π_p(k) = Π_tot` of Valente et al. 2014 and Rosti et al. 2023;
  no novelty claimed over those results). -/

/-- **Active two-ledger coupled shell system (`ActiveTwoLedgerSystem`):**
two shell cascades (fluid and active second interface) on the same dyadic ladder `cascade` and
single common thermal bath `bath`, with bidirectional shell-by-shell exchange `exchange n`
(`exchange n > 0` drains fluid into the second ledger; `exchange n < 0` injects from the second
ledger back into the fluid) and **zero net storage overall**. -/
structure ActiveTwoLedgerSystem (bath : ThermalBath) where
  /-- Common dyadic shell ladder `k_n = 2^n k₀`. -/
  cascade : ShellCascade
  /-- Fluid record flux entering and leaving shell `n`. -/
  fluidIn : ℕ → ℝ
  fluidOut : ℕ → ℝ
  /-- Active second ledger record flux entering and leaving shell `n`. -/
  secondIn : ℕ → ℝ
  secondOut : ℕ → ℝ
  /-- Signed exchange from fluid to second ledger at shell `n`
  (`> 0`: fluid drains into second; `< 0`: second injects back into fluid). -/
  exchange : ℕ → ℝ
  /-- Positive total record flux injected at shell `0`. -/
  hTotal0 : 0 < fluidIn 0 + secondIn 0
  /-- Positive fluid outgoing flux at every resolved shell. -/
  hfluidOut_pos : ∀ n, 0 < fluidOut n
  /-- Chain links along both shell cascades. -/
  fluid_link : ∀ n, fluidIn (n + 1) = fluidOut n
  second_link : ∀ n, secondIn (n + 1) = secondOut n
  /-- Coupled shell balances (zero storage overall: what leaves one ledger enters the other). -/
  fluid_balance : ∀ n, fluidIn n = fluidOut n + exchange n
  second_balance : ∀ n, secondIn n = secondOut n - exchange n
  /-- Per-shell registration cycles of both subsystems on the single common bath `bath`. -/
  fluidCycle : ℕ → BitRegistrationCycle bath
  secondCycle : ℕ → BitRegistrationCycle bath
  /-- Fluid velocity amplitude and quadratic transfer time. -/
  u_f : ℕ → ℝ
  hu_f : ∀ n, 0 < u_f n
  tau_f : ℕ → ℝ
  htau_f : ∀ n, 0 < tau_f n
  quadratic_tau_f : ∀ n, tau_f n = 1 / (cascade.k n * u_f n)
  /-- Fluid shell energy flux equals `(fluid erasure heat per bit) × (fluid record flux)`. -/
  flux_eq_f : ∀ n, u_f n ^ 2 / tau_f n = (fluidCycle n).totalHeat * fluidOut n
  /-- Fluid kinematic viscosity `ν > 0`. -/
  nu : ℝ
  hnu : 0 < nu

namespace ActiveTwoLedgerSystem

variable {bath : ThermalBath}

/-- Combined incoming record flux `Π_tot,in(n) = fluidIn n + secondIn n`. -/
def totalFluxIn (A : ActiveTwoLedgerSystem bath) (n : ℕ) : ℝ :=
  A.fluidIn n + A.secondIn n

/-- Combined outgoing record flux `Π_tot,out(n) = fluidOut n + secondOut n`. -/
def totalFluxOut (A : ActiveTwoLedgerSystem bath) (n : ℕ) : ℝ :=
  A.fluidOut n + A.secondOut n

/-- Fluid shell energy flux `ε_f(n) = (fluidCycle n).totalHeat · fluidOut n`. -/
def fluidEnergyFlux (A : ActiveTwoLedgerSystem bath) (n : ℕ) : ℝ :=
  (A.fluidCycle n).totalHeat * A.fluidOut n

/-- Combined shell energy flux `ε_tot(n) = ε_f(n) + ε_s(n)`. -/
def totalEnergyFlux (A : ActiveTwoLedgerSystem bath) (n : ℕ) : ℝ :=
  (A.fluidCycle n).totalHeat * A.fluidOut n + (A.secondCycle n).totalHeat * A.secondOut n

/-- **Combined ledger conservation (`toTotalShellLedgerCut`):**
with zero storage overall, the sum `fluid + second` forms an exact zero-storage `ShellLedgerCut`
even when the individual fluid and second ledgers exchange flux in either direction. -/
def toTotalShellLedgerCut (A : ActiveTwoLedgerSystem bath) : ShellLedgerCut where
  fluxIn := A.totalFluxIn
  fluxOut := A.totalFluxOut
  storedRate := fun _ => 0
  hfluxIn0 := A.hTotal0
  chain_link := fun n => by
    unfold totalFluxIn totalFluxOut
    rw [A.fluid_link n, A.second_link n]
  balance := fun n => by
    unfold totalFluxIn totalFluxOut
    linarith [A.fluid_balance n, A.second_balance n]
  no_storage := fun _ => rfl

/-- **Constant total record flux across all shells (`totalFlux_constant`):**
`fluidOut n + secondOut n = fluidIn 0 + secondIn 0` for every shell `n`. -/
theorem totalFlux_constant (A : ActiveTwoLedgerSystem bath) (n : ℕ) :
    A.totalFluxOut n = A.totalFluxIn 0 ∧ A.totalFluxIn n = A.totalFluxIn 0 :=
  A.toTotalShellLedgerCut.constant_record_flux n

/-- **Uniform markup applies to the SUM, not to the fluid alone:**
when both subsystems share a common uniform markup `c` on the single bath (for instance, both
coupled to the bath through the same self-similar template):
1. `totalEnergyFlux n = (c · k_B T ln 2) · (fluidIn 0 + secondIn 0)` is **strictly constant**
   across all shells, and the combined effective amplitude `u_tot n := (totalEnergyFlux n / k n)^(1/3)`
   satisfies the exact `-1/3` law and `3/4` / `9/4` cutoff law;
2. by contrast, whenever any shell has nonzero exchange (`exchange n₀ ≠ 0`), the fluid energy flux
   alone is **strictly non-constant** (jumping across shell `n₀`). -/
theorem combined_uniform_markup_applies_to_sum (A : ActiveTwoLedgerSystem bath)
    {c : ℝ} (hc : 1 ≤ c)
    (hFluidMarkup : ∀ n, (A.fluidCycle n).totalHeat / landauerBitPrice bath = c)
    (hSecondMarkup : ∀ n, (A.secondCycle n).totalHeat / landauerBitPrice bath = c) :
    let eBit := c * landauerBitPrice bath
    let ε_tot := eBit * A.totalFluxIn 0
    (∀ n : ℕ, A.totalEnergyFlux n = ε_tot) ∧
    (∀ n : ℕ, (A.totalEnergyFlux n / A.cascade.k n) ^ ((1 : ℝ) / 3) =
      (ε_tot / A.cascade.k n) ^ ((1 : ℝ) / 3)) ∧
    (∀ n₀ : ℕ, A.exchange (n₀ + 1) ≠ 0 → A.fluidEnergyFlux (n₀ + 1) ≠ A.fluidEnergyFlux n₀) := by
  dsimp only
  have hLne : landauerBitPrice bath ≠ 0 := (landauerBitPrice_pos bath).ne'
  have heBit_pos : 0 < c * landauerBitPrice bath :=
    mul_pos (by linarith) (landauerBitPrice_pos bath)
  have hfHeat : ∀ n, (A.fluidCycle n).totalHeat = c * landauerBitPrice bath := fun n =>
    (div_eq_iff hLne).mp (hFluidMarkup n)
  have hsHeat : ∀ n, (A.secondCycle n).totalHeat = c * landauerBitPrice bath := fun n =>
    (div_eq_iff hLne).mp (hSecondMarkup n)
  have hTotE : ∀ n : ℕ, A.totalEnergyFlux n = c * landauerBitPrice bath * A.totalFluxIn 0 := by
    intro n
    unfold totalEnergyFlux
    rw [hfHeat n, hsHeat n, ← mul_add]
    change c * landauerBitPrice bath * A.totalFluxOut n =
      c * landauerBitPrice bath * A.totalFluxIn 0
    rw [(A.totalFlux_constant n).1]
  refine ⟨hTotE, fun n => by rw [hTotE n], fun n₀ hEx => ?_⟩
  unfold fluidEnergyFlux
  rw [hfHeat (n₀ + 1), hfHeat n₀]
  intro hEq
  have hOutEq : A.fluidOut (n₀ + 1) = A.fluidOut n₀ := mul_left_cancel₀ heBit_pos.ne' hEq
  have hbal := A.fluid_balance (n₀ + 1)
  rw [A.fluid_link n₀, hOutEq] at hbal
  exact hEx (by linarith)

/-- Helper constructor for an `ActiveTwoLedgerSystem` with a single-shell exchange `δ` at shell `1`
(`fluidOut 0 = Π_f0`, `fluidOut n = Π_f0 - δ` for `n ≥ 1`, `secondOut n = Π_s0 + δ` for `n ≥ 1`).
Negative `δ` injects from the second ledger into the fluid; positive `δ` drains from the fluid. -/
def mkStepExchange (bath : ThermalBath) (C : ShellCascade) (tpl : BitRegistrationCycle bath)
    {Pi_f0 Pi_s0 delta nu : ℝ}
    (hPf : 0 < Pi_f0) (hTot : 0 < Pi_f0 + Pi_s0) (hRem : 0 < Pi_f0 - delta) (hnu : 0 < nu) :
    ActiveTwoLedgerSystem bath :=
  let fluidIn : ℕ → ℝ := fun n => if n ≤ 1 then Pi_f0 else Pi_f0 - delta
  let fluidOut : ℕ → ℝ := fun n => if n = 0 then Pi_f0 else Pi_f0 - delta
  let secondIn : ℕ → ℝ := fun n => if n ≤ 1 then Pi_s0 else Pi_s0 + delta
  let secondOut : ℕ → ℝ := fun n => if n = 0 then Pi_s0 else Pi_s0 + delta
  let exchange : ℕ → ℝ := fun n => if n = 1 then delta else 0
  have hHeatPos : 0 < tpl.totalHeat :=
    lt_of_lt_of_le (landauerBitPrice_pos bath) tpl.totalHeat_ge_landauer
  have hfOut_pos : ∀ n, 0 < fluidOut n := fun n => by
    dsimp only [fluidOut]; split_ifs <;> assumption
  let u_f : ℕ → ℝ := fun n => (tpl.totalHeat * fluidOut n / C.k n) ^ ((1 : ℝ) / 3)
  let tau_f : ℕ → ℝ := fun n => 1 / (C.k n * u_f n)
  have hu_pos : ∀ n, 0 < u_f n := fun n =>
    Real.rpow_pos_of_pos (div_pos (mul_pos hHeatPos (hfOut_pos n)) (C.k_pos n)) _
  have htau_pos : ∀ n, 0 < tau_f n := fun n =>
    div_pos one_pos (mul_pos (C.k_pos n) (hu_pos n))
  { cascade := C
    fluidIn := fluidIn
    fluidOut := fluidOut
    secondIn := secondIn
    secondOut := secondOut
    exchange := exchange
    hTotal0 := by simpa [fluidIn, secondIn] using hTot
    hfluidOut_pos := hfOut_pos
    fluid_link := fun n => by
      dsimp only [fluidIn, fluidOut]
      cases n <;> simp
    second_link := fun n => by
      dsimp only [secondIn, secondOut]
      cases n <;> simp
    fluid_balance := fun n => by
      dsimp only [fluidIn, fluidOut, exchange]
      rcases n with _ | (_ | m) <;> simp
    second_balance := fun n => by
      dsimp only [secondIn, secondOut, exchange]
      rcases n with _ | (_ | m) <;> simp
    fluidCycle := fun _ => tpl
    secondCycle := fun _ => tpl
    u_f := u_f
    hu_f := hu_pos
    tau_f := tau_f
    htau_f := htau_pos
    quadratic_tau_f := fun _ => rfl
    flux_eq_f := fun n => by
      have hkn := C.k_pos n
      have hbase : 0 < tpl.totalHeat * fluidOut n / C.k n :=
        div_pos (mul_pos hHeatPos (hfOut_pos n)) hkn
      have hrec : u_f n ^ 2 / tau_f n = C.k n * (u_f n) ^ (3 : ℕ) := by
        dsimp only [tau_f]; field_simp [(mul_pos hkn (hu_pos n)).ne']
      have hcube : (u_f n) ^ (3 : ℕ) = tpl.totalHeat * fluidOut n / C.k n := by
        dsimp only [u_f]; rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num
      rw [hrec, hcube]
      field_simp [hkn.ne']
    nu := nu
    hnu := hnu }

/-- **Part (3d-i) — Injection direction (MORE fluid registers than `Re^(9/4)`):**
constructs an `ActiveTwoLedgerSystem` (single bath, uniform self-similar markup `tpl`, constant
total flux `Π_f0 + Π_s0`, nonnegative second-ledger flux `secondOut n ≥ 0`) where the second
ledger injects flux `δ ∈ (0, Π_s0]` back into the fluid at shell `1`:
1. fluid flux rises strictly (`fluidOut n = Π_f0 + δ > Π_f0` for `n ≥ 1`),
2. fluid amplitude rises strictly above the one-interface baseline for all `n ≥ 1`,
3. the fluid `-1/3` law fails,
4. the small-scale fluid viscous cutoff `k_d_inj` exceeds `Re^(3/4) / L` and its 3D register
   count strictly **exceeds** `Re^(9/4)`,
5. while the combined total record flux `fluidOut n + secondOut n = Π_f0 + Π_s0` and total energy
   flux remain **identically constant**. -/
theorem active_second_interface_injects_above_nine_fourths (bath : ThermalBath) (C : ShellCascade)
    (tpl : BitRegistrationCycle bath) {Pi_f0 Pi_s0 delta nu : ℝ}
    (hPf : 0 < Pi_f0) (hPs : 0 < Pi_s0) (hδ0 : 0 < delta) (hδle : delta ≤ Pi_s0) (hnu : 0 < nu) :
    ∃ A : ActiveTwoLedgerSystem bath,
      let L := 1 / C.k₀
      let Re := A.u_f 0 * L / nu
      let ε_small := tpl.totalHeat * (Pi_f0 + delta)
      let k_d_inj := (ε_small / nu ^ 3) ^ ((1 : ℝ) / 4)
      (∀ n : ℕ, 0 ≤ A.secondOut n) ∧
      (∀ n : ℕ, A.totalFluxOut n = Pi_f0 + Pi_s0) ∧
      (∀ n : ℕ, A.totalEnergyFlux n = tpl.totalHeat * (Pi_f0 + Pi_s0)) ∧
      (∀ n : ℕ, 1 ≤ n → A.fluidOut n = Pi_f0 + delta ∧ Pi_f0 < A.fluidOut n) ∧
      (∀ n : ℕ, 1 ≤ n → (tpl.totalHeat * Pi_f0 / C.k n) ^ ((1 : ℝ) / 3) < A.u_f n) ∧
      (¬ ∃ K : ℝ, ∀ n : ℕ, A.u_f n = K * (C.k n) ^ (-((1 : ℝ) / 3))) ∧
      Re ^ ((3 : ℝ) / 4) < k_d_inj * L ∧
      Re ^ ((9 : ℝ) / 4) < (k_d_inj * L) ^ (3 : ℕ) := by
  have hHeatPos : 0 < tpl.totalHeat :=
    lt_of_lt_of_le (landauerBitPrice_pos bath) tpl.totalHeat_ge_landauer
  let A := mkStepExchange bath C tpl (Pi_f0 := Pi_f0) (Pi_s0 := Pi_s0) (delta := -delta)
    hPf (by linarith) (by linarith) hnu
  have hL : 0 < 1 / C.k₀ := div_pos one_pos C.hk₀
  have hnu3 : 0 < nu ^ 3 := pow_pos hnu 3
  have hTotFlux : ∀ n : ℕ, A.totalFluxOut n = Pi_f0 + Pi_s0 := fun n => by
    have h := (A.totalFlux_constant n).1
    simpa [A, mkStepExchange, ActiveTwoLedgerSystem.totalFluxIn] using h
  have hTotE : ∀ n : ℕ, A.totalEnergyFlux n = tpl.totalHeat * (Pi_f0 + Pi_s0) := fun n => by
    unfold ActiveTwoLedgerSystem.totalEnergyFlux
    change tpl.totalHeat * A.fluidOut n + tpl.totalHeat * A.secondOut n =
      tpl.totalHeat * (Pi_f0 + Pi_s0)
    rw [← mul_add]
    change tpl.totalHeat * A.totalFluxOut n = tpl.totalHeat * (Pi_f0 + Pi_s0)
    rw [hTotFlux n]
  have hSecNonneg : ∀ n : ℕ, 0 ≤ A.secondOut n := fun n => by
    change 0 ≤ (if n = 0 then Pi_s0 else Pi_s0 + (-delta))
    split_ifs <;> linarith
  have hfOut1 : ∀ n : ℕ, 1 ≤ n → A.fluidOut n = Pi_f0 + delta ∧ Pi_f0 < A.fluidOut n := by
    intro n hn
    have hne : n ≠ 0 := by omega
    have heq : A.fluidOut n = Pi_f0 + delta := by
      change (if n = 0 then Pi_f0 else Pi_f0 - (-delta)) = Pi_f0 + delta
      simp [hne]
    exact ⟨heq, by linarith⟩
  have huRise : ∀ n : ℕ, 1 ≤ n → (tpl.totalHeat * Pi_f0 / C.k n) ^ ((1 : ℝ) / 3) < A.u_f n := by
    intro n hn
    have hkn := C.k_pos n
    have heq := (hfOut1 n hn).1
    change (tpl.totalHeat * Pi_f0 / C.k n) ^ ((1 : ℝ) / 3) <
      (tpl.totalHeat * A.fluidOut n / C.k n) ^ ((1 : ℝ) / 3)
    rw [heq]
    have hlt : tpl.totalHeat * Pi_f0 / C.k n < tpl.totalHeat * (Pi_f0 + delta) / C.k n :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hHeatPos) hkn
    exact Real.rpow_lt_rpow (div_pos (mul_pos hHeatPos hPf) hkn).le hlt (by norm_num)
  have hNoOneThird : ¬ ∃ K : ℝ, ∀ n : ℕ, A.u_f n = K * (C.k n) ^ (-((1 : ℝ) / 3)) := by
    rintro ⟨K, hK⟩
    have hc0 : A.u_f 0 * (C.k 0) ^ ((1 : ℝ) / 3) = K := by
      rw [hK 0, mul_assoc, ← Real.rpow_add (C.k_pos 0)]; norm_num
    have hc1 : A.u_f 1 * (C.k 1) ^ ((1 : ℝ) / 3) = K := by
      rw [hK 1, mul_assoc, ← Real.rpow_add (C.k_pos 1)]; norm_num
    have he0 : A.u_f 0 * (C.k 0) ^ ((1 : ℝ) / 3) = (tpl.totalHeat * Pi_f0) ^ ((1 : ℝ) / 3) := by
      change (tpl.totalHeat * Pi_f0 / C.k 0) ^ ((1 : ℝ) / 3) * (C.k 0) ^ ((1 : ℝ) / 3) = _
      rw [Real.div_rpow (mul_pos hHeatPos hPf).le (C.k_pos 0).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (C.k_pos 0) _).ne']
    have he1 : A.u_f 1 * (C.k 1) ^ ((1 : ℝ) / 3) =
        (tpl.totalHeat * (Pi_f0 + delta)) ^ ((1 : ℝ) / 3) := by
      have hf1 : A.fluidOut 1 = Pi_f0 + delta := (hfOut1 1 le_rfl).1
      change (tpl.totalHeat * A.fluidOut 1 / C.k 1) ^ ((1 : ℝ) / 3) * (C.k 1) ^ ((1 : ℝ) / 3) = _
      rw [hf1, Real.div_rpow (mul_pos hHeatPos (by linarith)).le (C.k_pos 1).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (C.k_pos 1) _).ne']
    have hltP : (tpl.totalHeat * Pi_f0) ^ ((1 : ℝ) / 3) <
        (tpl.totalHeat * (Pi_f0 + delta)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (mul_pos hHeatPos hPf).le (mul_lt_mul_of_pos_left (by linarith) hHeatPos)
        (by norm_num)
    linarith
  -- Cutoff and 3D register count comparison against Re = A.u_f 0 * L / nu
  have hEps0 : tpl.totalHeat * Pi_f0 = A.u_f 0 ^ 3 / (1 / C.k₀) := by
    have hflux0 := A.flux_eq_f 0
    have hf0 : A.fluidOut 0 = Pi_f0 := rfl
    rw [A.quadratic_tau_f 0, A.cascade.k_zero, hf0] at hflux0
    change A.u_f 0 ^ 2 / (1 / (C.k₀ * A.u_f 0)) = tpl.totalHeat * Pi_f0 at hflux0
    rw [← hflux0]
    field_simp [C.hk₀.ne', (A.hu_f 0).ne']
  have hk0_pos : 0 < (tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hHeatPos hPf) hnu3) _
  have hk0_Re : (tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / C.k₀) =
      (A.u_f 0 * (1 / C.k₀) / nu) ^ ((3 : ℝ) / 4) := by
    have hbal : resetRate nu ((tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4)) =
        1 / derivedTau (A.u_f 0 ^ 3 / (1 / C.k₀)) ((tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4)) := by
      rw [← hEps0]
      exact (cutoff_balance_iff (mul_pos hHeatPos hPf) hnu hk0_pos).mpr rfl
    exact (cutoff_reynolds_iff (A.hu_f 0) hL hnu hk0_pos).mp hbal
  have hk_gt : (tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4) <
      (tpl.totalHeat * (Pi_f0 + delta) / nu ^ 3) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (div_pos (mul_pos hHeatPos hPf) hnu3).le
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hHeatPos) hnu3)
      (by norm_num)
  have hkL_gt : (A.u_f 0 * (1 / C.k₀) / nu) ^ ((3 : ℝ) / 4) <
      (tpl.totalHeat * (Pi_f0 + delta) / nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / C.k₀) := by
    rw [← hk0_Re]
    exact mul_lt_mul_of_pos_right hk_gt hL
  have hRe_pos : 0 < A.u_f 0 * (1 / C.k₀) / nu := div_pos (mul_pos (A.hu_f 0) hL) hnu
  have h94_gt : (A.u_f 0 * (1 / C.k₀) / nu) ^ ((9 : ℝ) / 4) <
      ((tpl.totalHeat * (Pi_f0 + delta) / nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / C.k₀)) ^ (3 : ℕ) := by
    have h3 : ((A.u_f 0 * (1 / C.k₀) / nu) ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) =
        (A.u_f 0 * (1 / C.k₀) / nu) ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRe_pos.le]; norm_num
    rw [← h3]
    exact pow_lt_pow_left₀ hkL_gt (Real.rpow_pos_of_pos hRe_pos _).le (by norm_num)
  exact ⟨A, hSecNonneg, hTotFlux, hTotE, hfOut1, huRise, hNoOneThird, hkL_gt, h94_gt⟩

/-- **Part (3d-ii) — Drain direction (FEWER fluid registers than `Re^(9/4)`):**
constructs an `ActiveTwoLedgerSystem` (same bath, same template, constant total flux `Π_f0 + Π_s0`)
where the fluid drains flux `δ ∈ (0, Π_f0)` into the active second ledger at shell `1`:
1. fluid flux drops strictly (`fluidOut n = Π_f0 - δ < Π_f0` for `n ≥ 1`),
2. fluid amplitude drops strictly below the one-interface baseline for all `n ≥ 1`,
3. the fluid `-1/3` law fails,
4. the small-scale fluid viscous cutoff `k_d_drain` falls strictly below `Re^(3/4) / L` and its 3D
   register count falls strictly **below** `Re^(9/4)`,
5. while the combined total record flux and total energy flux remain **identically constant**. -/
theorem active_second_interface_drains_below_nine_fourths (bath : ThermalBath) (C : ShellCascade)
    (tpl : BitRegistrationCycle bath) {Pi_f0 Pi_s0 delta nu : ℝ}
    (hPf : 0 < Pi_f0) (hPs : 0 ≤ Pi_s0) (hδ0 : 0 < delta) (hδlt : delta < Pi_f0) (hnu : 0 < nu) :
    ∃ A : ActiveTwoLedgerSystem bath,
      let L := 1 / C.k₀
      let Re := A.u_f 0 * L / nu
      let ε_small := tpl.totalHeat * (Pi_f0 - delta)
      let k_d_drain := (ε_small / nu ^ 3) ^ ((1 : ℝ) / 4)
      (∀ n : ℕ, 0 ≤ A.secondOut n) ∧
      (∀ n : ℕ, A.totalFluxOut n = Pi_f0 + Pi_s0) ∧
      (∀ n : ℕ, A.totalEnergyFlux n = tpl.totalHeat * (Pi_f0 + Pi_s0)) ∧
      (∀ n : ℕ, 1 ≤ n → A.fluidOut n = Pi_f0 - delta ∧ A.fluidOut n < Pi_f0) ∧
      (∀ n : ℕ, 1 ≤ n → A.u_f n < (tpl.totalHeat * Pi_f0 / C.k n) ^ ((1 : ℝ) / 3)) ∧
      (¬ ∃ K : ℝ, ∀ n : ℕ, A.u_f n = K * (C.k n) ^ (-((1 : ℝ) / 3))) ∧
      k_d_drain * L < Re ^ ((3 : ℝ) / 4) ∧
      (k_d_drain * L) ^ (3 : ℕ) < Re ^ ((9 : ℝ) / 4) := by
  have hHeatPos : 0 < tpl.totalHeat :=
    lt_of_lt_of_le (landauerBitPrice_pos bath) tpl.totalHeat_ge_landauer
  let A := mkStepExchange bath C tpl (Pi_f0 := Pi_f0) (Pi_s0 := Pi_s0) (delta := delta)
    hPf (by linarith) (by linarith) hnu
  have hL : 0 < 1 / C.k₀ := div_pos one_pos C.hk₀
  have hnu3 : 0 < nu ^ 3 := pow_pos hnu 3
  have hTotFlux : ∀ n : ℕ, A.totalFluxOut n = Pi_f0 + Pi_s0 := fun n => by
    have h := (A.totalFlux_constant n).1
    simpa [A, mkStepExchange, ActiveTwoLedgerSystem.totalFluxIn] using h
  have hTotE : ∀ n : ℕ, A.totalEnergyFlux n = tpl.totalHeat * (Pi_f0 + Pi_s0) := fun n => by
    unfold ActiveTwoLedgerSystem.totalEnergyFlux
    change tpl.totalHeat * A.fluidOut n + tpl.totalHeat * A.secondOut n =
      tpl.totalHeat * (Pi_f0 + Pi_s0)
    rw [← mul_add]
    change tpl.totalHeat * A.totalFluxOut n = tpl.totalHeat * (Pi_f0 + Pi_s0)
    rw [hTotFlux n]
  have hSecNonneg : ∀ n : ℕ, 0 ≤ A.secondOut n := fun n => by
    change 0 ≤ (if n = 0 then Pi_s0 else Pi_s0 + delta)
    split_ifs <;> linarith
  have hfOut1 : ∀ n : ℕ, 1 ≤ n → A.fluidOut n = Pi_f0 - delta ∧ A.fluidOut n < Pi_f0 := by
    intro n hn
    have hne : n ≠ 0 := by omega
    have heq : A.fluidOut n = Pi_f0 - delta := by
      change (if n = 0 then Pi_f0 else Pi_f0 - delta) = Pi_f0 - delta
      simp [hne]
    exact ⟨heq, by linarith⟩
  have huDrop : ∀ n : ℕ, 1 ≤ n → A.u_f n < (tpl.totalHeat * Pi_f0 / C.k n) ^ ((1 : ℝ) / 3) := by
    intro n hn
    have hkn := C.k_pos n
    have heq := (hfOut1 n hn).1
    change (tpl.totalHeat * A.fluidOut n / C.k n) ^ ((1 : ℝ) / 3) <
      (tpl.totalHeat * Pi_f0 / C.k n) ^ ((1 : ℝ) / 3)
    rw [heq]
    have hlt : tpl.totalHeat * (Pi_f0 - delta) / C.k n < tpl.totalHeat * Pi_f0 / C.k n :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hHeatPos) hkn
    exact Real.rpow_lt_rpow (div_pos (mul_pos hHeatPos (by linarith)) hkn).le hlt (by norm_num)
  have hNoOneThird : ¬ ∃ K : ℝ, ∀ n : ℕ, A.u_f n = K * (C.k n) ^ (-((1 : ℝ) / 3)) := by
    rintro ⟨K, hK⟩
    have hc0 : A.u_f 0 * (C.k 0) ^ ((1 : ℝ) / 3) = K := by
      rw [hK 0, mul_assoc, ← Real.rpow_add (C.k_pos 0)]; norm_num
    have hc1 : A.u_f 1 * (C.k 1) ^ ((1 : ℝ) / 3) = K := by
      rw [hK 1, mul_assoc, ← Real.rpow_add (C.k_pos 1)]; norm_num
    have he0 : A.u_f 0 * (C.k 0) ^ ((1 : ℝ) / 3) = (tpl.totalHeat * Pi_f0) ^ ((1 : ℝ) / 3) := by
      change (tpl.totalHeat * Pi_f0 / C.k 0) ^ ((1 : ℝ) / 3) * (C.k 0) ^ ((1 : ℝ) / 3) = _
      rw [Real.div_rpow (mul_pos hHeatPos hPf).le (C.k_pos 0).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (C.k_pos 0) _).ne']
    have he1 : A.u_f 1 * (C.k 1) ^ ((1 : ℝ) / 3) =
        (tpl.totalHeat * (Pi_f0 - delta)) ^ ((1 : ℝ) / 3) := by
      have hf1 : A.fluidOut 1 = Pi_f0 - delta := (hfOut1 1 le_rfl).1
      change (tpl.totalHeat * A.fluidOut 1 / C.k 1) ^ ((1 : ℝ) / 3) * (C.k 1) ^ ((1 : ℝ) / 3) = _
      rw [hf1, Real.div_rpow (mul_pos hHeatPos (by linarith)).le (C.k_pos 1).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (C.k_pos 1) _).ne']
    have hltP : (tpl.totalHeat * (Pi_f0 - delta)) ^ ((1 : ℝ) / 3) <
        (tpl.totalHeat * Pi_f0) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (mul_pos hHeatPos (by linarith)).le
        (mul_lt_mul_of_pos_left (by linarith) hHeatPos) (by norm_num)
    linarith
  have hEps0 : tpl.totalHeat * Pi_f0 = A.u_f 0 ^ 3 / (1 / C.k₀) := by
    have hflux0 := A.flux_eq_f 0
    have hf0 : A.fluidOut 0 = Pi_f0 := rfl
    rw [A.quadratic_tau_f 0, A.cascade.k_zero, hf0] at hflux0
    change A.u_f 0 ^ 2 / (1 / (C.k₀ * A.u_f 0)) = tpl.totalHeat * Pi_f0 at hflux0
    rw [← hflux0]
    field_simp [C.hk₀.ne', (A.hu_f 0).ne']
  have hk0_pos : 0 < (tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hHeatPos hPf) hnu3) _
  have hk0_Re : (tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / C.k₀) =
      (A.u_f 0 * (1 / C.k₀) / nu) ^ ((3 : ℝ) / 4) := by
    have hbal : resetRate nu ((tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4)) =
        1 / derivedTau (A.u_f 0 ^ 3 / (1 / C.k₀)) ((tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4)) := by
      rw [← hEps0]
      exact (cutoff_balance_iff (mul_pos hHeatPos hPf) hnu hk0_pos).mpr rfl
    exact (cutoff_reynolds_iff (A.hu_f 0) hL hnu hk0_pos).mp hbal
  have hk_lt : (tpl.totalHeat * (Pi_f0 - delta) / nu ^ 3) ^ ((1 : ℝ) / 4) <
      (tpl.totalHeat * Pi_f0 / nu ^ 3) ^ ((1 : ℝ) / 4) :=
    Real.rpow_lt_rpow (div_pos (mul_pos hHeatPos (by linarith)) hnu3).le
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hHeatPos) hnu3)
      (by norm_num)
  have hkL_lt : (tpl.totalHeat * (Pi_f0 - delta) / nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / C.k₀) <
      (A.u_f 0 * (1 / C.k₀) / nu) ^ ((3 : ℝ) / 4) := by
    rw [← hk0_Re]
    exact mul_lt_mul_of_pos_right hk_lt hL
  have hRe_pos : 0 < A.u_f 0 * (1 / C.k₀) / nu := div_pos (mul_pos (A.hu_f 0) hL) hnu
  have h94_lt : ((tpl.totalHeat * (Pi_f0 - delta) / nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / C.k₀)) ^ (3 : ℕ) <
      (A.u_f 0 * (1 / C.k₀) / nu) ^ ((9 : ℝ) / 4) := by
    have hlow_pos : 0 < (tpl.totalHeat * (Pi_f0 - delta) / nu ^ 3) ^ ((1 : ℝ) / 4) * (1 / C.k₀) :=
      mul_pos (Real.rpow_pos_of_pos (div_pos (mul_pos hHeatPos (by linarith)) hnu3) _) hL
    have h3 : ((A.u_f 0 * (1 / C.k₀) / nu) ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) =
        (A.u_f 0 * (1 / C.k₀) / nu) ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRe_pos.le]; norm_num
    rw [← h3]
    exact pow_lt_pow_left₀ hkL_lt hlow_pos.le (by norm_num)
  exact ⟨A, hSecNonneg, hTotFlux, hTotE, hfOut1, huDrop, hNoOneThird, hkL_lt, h94_lt⟩

/-- **Part (3d-iii) — Summary two-sided break (`active_two_ledger_two_sided_break`):**
for any single bath, dyadic cascade, and self-similar template, an active second ledger can break
the fluid's `Re^(9/4)` register count in **both** directions (strictly above `Re^(9/4)` under
small-scale injection, strictly below `Re^(9/4)` under small-scale drain) while preserving a
strictly constant total record flux `fluid + second` in both cases. -/
theorem active_two_ledger_two_sided_break (bath : ThermalBath) (C : ShellCascade)
    (tpl : BitRegistrationCycle bath) {Pi₀ nu : ℝ} (hPi₀ : 0 < Pi₀) (hnu : 0 < nu) :
    (∃ A_inj : ActiveTwoLedgerSystem bath,
      (∀ n, A_inj.totalFluxOut n = 2 * Pi₀) ∧
      ((A_inj.u_f 0 * (1 / C.k₀) / nu) ^ ((9 : ℝ) / 4) <
        (((tpl.totalHeat * (3 / 2 * Pi₀) / nu ^ 3) ^ ((1 : ℝ) / 4)) * (1 / C.k₀)) ^ (3 : ℕ))) ∧
    (∃ A_drn : ActiveTwoLedgerSystem bath,
      (∀ n, A_drn.totalFluxOut n = 2 * Pi₀) ∧
      ((((tpl.totalHeat * (1 / 2 * Pi₀) / nu ^ 3) ^ ((1 : ℝ) / 4)) * (1 / C.k₀)) ^ (3 : ℕ) <
        (A_drn.u_f 0 * (1 / C.k₀) / nu) ^ ((9 : ℝ) / 4))) := by
  have hInj := active_second_interface_injects_above_nine_fourths bath C tpl
    (Pi_f0 := Pi₀) (Pi_s0 := Pi₀) (delta := Pi₀ / 2) hPi₀ hPi₀ (by linarith) (by linarith) hnu
  have hDrn := active_second_interface_drains_below_nine_fourths bath C tpl
    (Pi_f0 := Pi₀) (Pi_s0 := Pi₀) (delta := Pi₀ / 2) hPi₀ hPi₀.le (by linarith) (by linarith) hnu
  constructor
  · obtain ⟨A, _, hTot, _, _, _, _, _, h94⟩ := hInj
    refine ⟨A, fun n => by rw [hTot n]; ring, ?_⟩
    have harg : Pi₀ + Pi₀ / 2 = 3 / 2 * Pi₀ := by ring
    rwa [harg] at h94
  · obtain ⟨A, _, hTot, _, _, _, _, _, h94⟩ := hDrn
    refine ⟨A, fun n => by rw [hTot n]; ring, ?_⟩
    have harg : Pi₀ - Pi₀ / 2 = 1 / 2 * Pi₀ := by ring
    rwa [harg] at h94

end ActiveTwoLedgerSystem

/-! ## Section 4: Countermodels (Two Baths with Self-Similar Template; Zero-Coupling Second Interface) -/

/-- **Countermodel 4a (`countermodel_selfSimilar_template_two_baths`):**
even when EVERY shell uses the **exact same dimensionless cycle shape** (same dimensionless write
excess `η_w ≥ 0` and reset excess `η_r ≥ 0` relative to its assigned thermal bath), coupling two
bands `[0, n₁)` and `[n₁, ∞)` to two thermal baths at different temperatures (`bath₁.k = bath₂.k`,
`bath₁.T ≠ bath₂.T`, reusing `BitPriceUniform.TwoBathCascade`) strictly breaks uniform excess (when
measured against `bath₁`), breaks constancy of `eBit`, and breaks the `-1/3` amplitude law. -/
theorem countermodel_selfSimilar_template_two_baths (C : ShellCascade)
    {Pi₀ nu η_r : ℝ} {n₁ : ℕ} (hPi₀ : 0 < Pi₀) (hnu : 0 < nu) (hηr : 0 ≤ η_r) (hn₁ : 0 < n₁)
    (bath₁ bath₂ : ThermalBath) (hkEq : bath₁.k = bath₂.k) (hTne : bath₁.T ≠ bath₂.T) :
    ∃ TB : TwoBathCascade bath₁ bath₂,
      TB.cascade = C ∧
      TB.ledger.recordFlux = Pi₀ ∧
      -- Every shell has the exact same dimensionless template shape (0, η_r) on its own bath
      (∀ n : ℕ, dimlessWriteExcess (TB.shellCycle n) = 0 ∧
        dimlessResetExcess (TB.shellCycle n) = η_r ∧
        dimlessTotalExcess (TB.shellCycle n) = 1 + η_r) ∧
      -- Yet physical per-bit energy jumps across the band boundary n₁
      TB.eBit 0 ≠ TB.eBit n₁ ∧
      -- Uniform excess relative to bath₁ fails
      (¬ ∃ c : ℝ, ∀ n : ℕ, TB.eBit n / landauerBitPrice bath₁ = c) ∧
      -- The -1/3 amplitude law fails
      (¬ ∃ A : ℝ, ∀ n : ℕ, TB.u n = A * (C.k n) ^ (-((1 : ℝ) / 3))) := by
  have hkTne : bath₁.kT ≠ bath₂.kT := by
    unfold ThermalBath.kT
    rw [hkEq]
    intro hEq
    exact hTne (mul_left_cancel₀ bath₂.hk.ne' hEq)
  have hLogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ledger : ShellLedgerCut :=
    { fluxIn := fun _ => Pi₀
      fluxOut := fun _ => Pi₀
      storedRate := fun _ => 0
      hfluxIn0 := hPi₀
      chain_link := fun _ => rfl
      balance := fun _ => by ring
      no_storage := fun _ => rfl }
  let useSecond : ℕ → Bool := fun n => decide (n₁ ≤ n)
  let shellBath : ℕ → ThermalBath := fun n => if useSecond n then bath₂ else bath₁
  let shellCycle : ∀ n : ℕ, BitRegistrationCycle (shellBath n) := fun n =>
    excessBitCycle (shellBath n) (η_r * landauerBitPrice (shellBath n))
      (mul_nonneg hηr (landauerBitPrice_pos _).le)
  have hHeatEq : ∀ n : ℕ, (shellCycle n).totalHeat = (1 + η_r) * landauerBitPrice (shellBath n) := by
    intro n
    dsimp only [shellCycle]
    rw [excessBitCycle_totalHeat]
    ring
  have hHeatPos : ∀ n : ℕ, 0 < (shellCycle n).totalHeat := fun n => by
    rw [hHeatEq n]
    exact mul_pos (by linarith) (landauerBitPrice_pos _)
  let u : ℕ → ℝ := fun n => ((shellCycle n).totalHeat * Pi₀ / C.k n) ^ ((1 : ℝ) / 3)
  let tau : ℕ → ℝ := fun n => 1 / (C.k n * u n)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n =>
    Real.rpow_pos_of_pos (div_pos (mul_pos (hHeatPos n) hPi₀) (C.k_pos n)) _
  have htau_pos : ∀ n : ℕ, 0 < tau n := fun n =>
    div_pos one_pos (mul_pos (C.k_pos n) (hu_pos n))
  have hflux : ∀ n : ℕ, u n ^ 2 / tau n = (shellCycle n).totalHeat * ledger.fluxOut n := fun n => by
    have hkn := C.k_pos n
    have hbase : 0 < (shellCycle n).totalHeat * Pi₀ / C.k n :=
      div_pos (mul_pos (hHeatPos n) hPi₀) hkn
    have hrec : u n ^ 2 / tau n = C.k n * (u n) ^ (3 : ℕ) := by
      dsimp only [tau]; field_simp [(mul_pos hkn (hu_pos n)).ne']
    have hcube : (u n) ^ (3 : ℕ) = (shellCycle n).totalHeat * Pi₀ / C.k n := by
      dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num
    rw [hrec, hcube]
    change C.k n * ((shellCycle n).totalHeat * Pi₀ / C.k n) = (shellCycle n).totalHeat * Pi₀
    field_simp [hkn.ne']
  let TB : TwoBathCascade bath₁ bath₂ :=
    { cascade := C
      ledger := ledger
      useSecond := useSecond
      shellCycle := shellCycle
      u := u
      hu := hu_pos
      tau := tau
      htau := htau_pos
      quadratic_tau := fun _ => rfl
      flux_eq := hflux
      nu := nu
      hnu := hnu }
  have hDim : ∀ n : ℕ, dimlessWriteExcess (TB.shellCycle n) = 0 ∧
      dimlessResetExcess (TB.shellCycle n) = η_r ∧
      dimlessTotalExcess (TB.shellCycle n) = 1 + η_r := fun n => by
    have hd := excessBitCycle_dimless (shellBath n) (η_r * landauerBitPrice (shellBath n))
      (mul_nonneg hηr (landauerBitPrice_pos _).le)
    have hLne : landauerBitPrice (shellBath n) ≠ 0 := (landauerBitPrice_pos _).ne'
    have hwr : dimlessWriteExcess (TB.shellCycle n) = 0 := hd.1
    have hrs : dimlessResetExcess (TB.shellCycle n) = η_r := by
      change dimlessResetExcess (excessBitCycle (shellBath n)
        (η_r * landauerBitPrice (shellBath n)) _) = η_r
      rw [hd.2, mul_div_cancel_right₀ _ hLne]
    refine ⟨hwr, hrs, ?_⟩
    unfold dimlessTotalExcess
    rw [hwr, hrs]; ring
  have h0b : shellBath 0 = bath₁ := by
    have hlt : ¬ n₁ ≤ 0 := by omega
    simp [shellBath, useSecond, hlt]
  have h1b : shellBath n₁ = bath₂ := by
    simp [shellBath, useSecond]
  have he0 : TB.eBit 0 = (1 + η_r) * landauerBitPrice bath₁ := by
    change (shellCycle 0).totalHeat = _
    rw [hHeatEq 0, h0b]
  have he1 : TB.eBit n₁ = (1 + η_r) * landauerBitPrice bath₂ := by
    change (shellCycle n₁).totalHeat = _
    rw [hHeatEq n₁, h1b]
  have heNe : TB.eBit 0 ≠ TB.eBit n₁ := by
    rw [he0, he1]
    intro hEq
    have h1η : (1 + η_r) ≠ 0 := by linarith
    have hLp := mul_left_cancel₀ h1η hEq
    unfold landauerBitPrice at hLp
    exact hkTne (mul_right_cancel₀ hLogPos.ne' hLp)
  have hNoUnif : ¬ ∃ c : ℝ, ∀ n : ℕ, TB.eBit n / landauerBitPrice bath₁ = c := by
    rintro ⟨c, hc⟩
    have hEq := (hc 0).trans (hc n₁).symm
    exact heNe ((div_left_inj₀ (landauerBitPrice_pos bath₁).ne').mp hEq)
  have hNoOneThird : ¬ ∃ A : ℝ, ∀ n : ℕ, TB.u n = A * (C.k n) ^ (-((1 : ℝ) / 3)) := by
    rintro ⟨A, hA⟩
    have hc0 : TB.u 0 * (C.k 0) ^ ((1 : ℝ) / 3) = A := by
      rw [hA 0, mul_assoc, ← Real.rpow_add (C.k_pos 0)]; norm_num
    have hc1 : TB.u n₁ * (C.k n₁) ^ ((1 : ℝ) / 3) = A := by
      rw [hA n₁, mul_assoc, ← Real.rpow_add (C.k_pos n₁)]; norm_num
    have hE0pos : 0 < TB.eBit 0 * Pi₀ := mul_pos (hHeatPos 0) hPi₀
    have hE1pos : 0 < TB.eBit n₁ * Pi₀ := mul_pos (hHeatPos n₁) hPi₀
    have hp0 : TB.u 0 * (C.k 0) ^ ((1 : ℝ) / 3) = (TB.eBit 0 * Pi₀) ^ ((1 : ℝ) / 3) := by
      change (TB.eBit 0 * Pi₀ / C.k 0) ^ ((1 : ℝ) / 3) * (C.k 0) ^ ((1 : ℝ) / 3) = _
      rw [Real.div_rpow hE0pos.le (C.k_pos 0).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (C.k_pos 0) _).ne']
    have hp1 : TB.u n₁ * (C.k n₁) ^ ((1 : ℝ) / 3) = (TB.eBit n₁ * Pi₀) ^ ((1 : ℝ) / 3) := by
      change (TB.eBit n₁ * Pi₀ / C.k n₁) ^ ((1 : ℝ) / 3) * (C.k n₁) ^ ((1 : ℝ) / 3) = _
      rw [Real.div_rpow hE1pos.le (C.k_pos n₁).le,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (C.k_pos n₁) _).ne']
    have hPowEq : (TB.eBit 0 * Pi₀) ^ ((1 : ℝ) / 3) = (TB.eBit n₁ * Pi₀) ^ ((1 : ℝ) / 3) := by
      rw [← hp0, ← hp1, hc0, hc1]
    have hCube0 : ((TB.eBit 0 * Pi₀) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = TB.eBit 0 * Pi₀ := by
      rw [← Real.rpow_mul hE0pos.le]; norm_num
    have hCube1 : ((TB.eBit n₁ * Pi₀) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = TB.eBit n₁ * Pi₀ := by
      rw [← Real.rpow_mul hE1pos.le]; norm_num
    have hProdEq : TB.eBit 0 * Pi₀ = TB.eBit n₁ * Pi₀ := by
      rw [← hCube0, ← hCube1, hPowEq]
    exact heNe (mul_right_cancel₀ hPi₀.ne' hProdEq)
  exact ⟨TB, rfl, rfl, hDim, heNe, hNoUnif, hNoOneThird⟩

/-- Direct reuse of `BitPriceUniform.countermodel_two_baths_explicit` for the efficient
self-similar template (`η_w = η_r = 0`) coupled to two baths at different temperatures. -/
theorem countermodel_efficient_selfSimilar_two_baths (C : ShellCascade) {Pi₀ nu : ℝ}
    (hPi₀ : 0 < Pi₀) (hnu : 0 < nu)
    (bath₁ bath₂ : ThermalBath) (hkEq : bath₁.k = bath₂.k) (hTne : bath₁.T ≠ bath₂.T) :
    ∃ TB : TwoBathCascade bath₁ bath₂,
      TB.IsLocallyEfficient ∧
      TB.eBit 0 ≠ TB.eBit 1 ∧
      ¬ ∃ A : ℝ, ∀ n : ℕ, TB.u n = A * (C.k n) ^ (-((1 : ℝ) / 3)) := by
  obtain ⟨TB, _, _, hEff, _, _, hNe, hNoLaw, _, _⟩ :=
    countermodel_two_baths_explicit C hPi₀ hnu bath₁ bath₂ hkEq hTne
  exact ⟨TB, hEff, hNe, hNoLaw⟩

/-- **Countermodel 4b (`countermodel_zero_coupling_no_change`):**
a second interface with zero coupling (zero exchange `exchange n = 0` in an
`ActiveTwoLedgerSystem`, zero extra reset `r k = 0`, and self-similar fluid cycles) leaves every
one-interface conclusion (`fluxOut`, `-1/3` law, `-2/3` transfer time, `3/4` cutoff, and `9/4`
register count) completely unchanged. -/
theorem countermodel_zero_coupling_no_change {bath : ThermalBath}
    (A : ActiveTwoLedgerSystem bath)
    (hZeroEx : ∀ n : ℕ, A.exchange n = 0)
    (tpl : BitRegistrationCycle bath)
    (hWrite : ∀ n : ℕ, dimlessWriteExcess (A.fluidCycle n) = dimlessWriteExcess tpl)
    (hReset : ∀ n : ℕ, dimlessResetExcess (A.fluidCycle n) = dimlessResetExcess tpl)
    (hF0 : 0 < A.fluidIn 0) :
    let ε_f := tpl.totalHeat * A.fluidIn 0
    let L := 1 / A.cascade.k₀
    let Re := A.u_f 0 * L / A.nu
    (∀ n : ℕ, A.fluidOut n = A.fluidIn 0) ∧
    (∀ n : ℕ, A.u_f n = (ε_f / A.cascade.k n) ^ ((1 : ℝ) / 3)) ∧
    (∀ n : ℕ, A.tau_f n = ε_f ^ (-((1 : ℝ) / 3)) * (A.cascade.k n) ^ (-((2 : ℝ) / 3))) ∧
    (∀ k_d : ℝ, 0 < k_d →
      ((resetRate A.nu k_d + 0 = 1 / derivedTau ε_f k_d) ↔
        k_d * L = Re ^ ((3 : ℝ) / 4)) ∧
      ((resetRate A.nu k_d + 0 = 1 / derivedTau ε_f k_d) →
        (k_d * L) ^ (3 : ℕ) = Re ^ ((9 : ℝ) / 4))) := by
  dsimp only
  let fluidLedger : ShellLedgerCut :=
    { fluxIn := A.fluidIn
      fluxOut := A.fluidOut
      storedRate := A.exchange
      hfluxIn0 := hF0
      chain_link := A.fluid_link
      balance := A.fluid_balance
      no_storage := hZeroEx }
  let S : SingleBathCascade bath :=
    { cascade := A.cascade
      ledger := fluidLedger
      shellCycle := A.fluidCycle
      u := A.u_f
      hu := A.hu_f
      tau := A.tau_f
      htau := A.htau_f
      quadratic_tau := A.quadratic_tau_f
      flux_eq := A.flux_eq_f
      nu := A.nu
      hnu := A.hnu }
  let I : InterfaceCycle bath :=
    { template := tpl
      tauRef := 1
      htauRef := one_pos
      energyRef := 1
      henergyRef := one_pos
      timeExp := -((2 : ℝ) / 3)
      energyExp := -((2 : ℝ) / 3) }
  let hSS : SelfSimilarInterface S :=
    { interface := I
      write_shape_eq := hWrite
      reset_shape_eq := hReset }
  have hK41 := selfSimilar_derives_k41 hSS
  have hEpsEq : dimlessTotalExcess hSS.interface.template * S.landauerEps =
      tpl.totalHeat * A.fluidIn 0 := by
    unfold SingleBathCascade.landauerEps
    change dimlessTotalExcess tpl * (landauerBitPrice bath * A.fluidIn 0) =
      tpl.totalHeat * A.fluidIn 0
    have hdiv := cycle_totalHeat_div_landauer_eq_dimlessTotalExcess tpl
    rw [← hdiv]
    have hLne : landauerBitPrice bath ≠ 0 := (landauerBitPrice_pos bath).ne'
    field_simp [hLne]
  refine ⟨fun n => (fluidLedger.constant_record_flux n).1,
    fun n => by
      have hu := hK41.2.1 n
      rw [hEpsEq] at hu
      exact hu,
    fun n => by
      have ht := hK41.2.2.2.1 n
      rw [hEpsEq] at ht
      exact ht,
    fun k_d hk_d => ?_⟩
  rw [add_zero]
  have hiff := hK41.2.2.2.2 k_d hk_d
  rw [hEpsEq] at hiff
  refine ⟨hiff, fun hbal => ?_⟩
  have hkd : k_d * S.integralLength = S.reynolds ^ ((3 : ℝ) / 4) := hiff.mp hbal
  change (k_d * S.integralLength) ^ (3 : ℕ) = S.reynolds ^ ((9 : ℝ) / 4)
  rw [hkd, ← Real.rpow_natCast, ← Real.rpow_mul S.reynolds_pos.le]
  norm_num

end

end Unification.OneInterface

-- Print foundations for every theorem in Unification.OneInterface
#print axioms Unification.OneInterface.dimlessWriteExcess_nonneg
#print axioms Unification.OneInterface.dimlessResetExcess_nonneg
#print axioms Unification.OneInterface.dimlessTotalExcess_ge_one
#print axioms Unification.OneInterface.cycle_totalHeat_div_landauer_eq_dimlessTotalExcess
#print axioms Unification.OneInterface.excessFactor_eq_dimlessTotalExcess
#print axioms Unification.OneInterface.InterfaceCycle.scaleAction_zero
#print axioms Unification.OneInterface.InterfaceCycle.scaleAction_add
#print axioms Unification.OneInterface.InterfaceCycle.scaleAction_dimless_invariant
#print axioms Unification.OneInterface.selfSimilar_excessFactor_eq
#print axioms Unification.OneInterface.selfSimilar_implies_uniformExcess
#print axioms Unification.OneInterface.selfSimilar_of_efficient
#print axioms Unification.OneInterface.selfSimilar_derives_k41
#print axioms Unification.OneInterface.selfSimilarCutoff_implies_uniformExcessCutoff
#print axioms Unification.OneInterface.selfSimilarCutoff_ratio_eq
#print axioms Unification.OneInterface.cut_clock_interlock_from_selfSimilar
#print axioms Unification.OneInterface.cut_clock_omega_nine_fourths_iff_from_selfSimilar
#print axioms Unification.OneInterface.writeExcessBitCycle_totalHeat
#print axioms Unification.OneInterface.excessBitCycle_dimless
#print axioms Unification.OneInterface.writeExcessBitCycle_dimless
#print axioms Unification.OneInterface.uniformExcess_not_implies_selfSimilar
#print axioms Unification.OneInterface.selfSimilar_not_implies_efficient
#print axioms Unification.OneInterface.shell_k_ratio_rpow_eq_two_rpow
#print axioms Unification.OneInterface.drifting_markup_scaling
#print axioms Unification.OneInterface.drifting_markup_cutoff_and_cells
#print axioms Unification.OneInterface.drifting_markup_cell_exponent_trichotomy
#print axioms Unification.OneInterface.finite_band_negative_drift_admissible
#print axioms Unification.OneInterface.BandStoringCascade.eBit_pos
#print axioms Unification.OneInterface.BandStoringCascade.shellCycle_heat_eq
#print axioms Unification.OneInterface.BandStoringCascade.baselineEps_pos
#print axioms Unification.OneInterface.BandStoringCascade.fluxOut_eq_one_sub_mul_fluxIn
#print axioms Unification.OneInterface.BandStoringCascade.f_lt_one
#print axioms Unification.OneInterface.BandStoringCascade.f_nonneg
#print axioms Unification.OneInterface.BandStoringCascade.fluxIn_and_fluxOut_pos
#print axioms Unification.OneInterface.BandStoringCascade.fluxIn_pos
#print axioms Unification.OneInterface.BandStoringCascade.fluxOut_pos
#print axioms Unification.OneInterface.BandStoringCascade.fluxOut_antitone
#print axioms Unification.OneInterface.BandStoringCascade.fluxOut_le_fluxIn0
#print axioms Unification.OneInterface.BandStoringCascade.shell_amplitude_eq
#print axioms Unification.OneInterface.BandStoringCascade.above_band_one_interface_holds
#print axioms Unification.OneInterface.BandStoringCascade.band_storing_breaks_one_interface
#print axioms Unification.OneInterface.BandStoringCascade.below_band_fewer_fluid_registers
#print axioms Unification.OneInterface.BandStoringCascade.exists_of_const_fraction
#print axioms Unification.OneInterface.extra_reset_strictly_lowers_cutoff
#print axioms Unification.OneInterface.extra_reset_reduces_registers
#print axioms Unification.OneInterface.exists_extra_reset_cutoff
#print axioms Unification.OneInterface.extra_quadratic_reset_exact
#print axioms Unification.OneInterface.GatedSecondInterface.subthreshold_fires_false
#print axioms Unification.OneInterface.GatedSecondInterface.subthreshold_gatedStore_zero
#print axioms Unification.OneInterface.GatedSecondInterface.subthreshold_gatedReset_zero
#print axioms Unification.OneInterface.subthreshold_leaves_one_interface_unchanged
#print axioms Unification.OneInterface.subthreshold_preserves_interlock
#print axioms Unification.OneInterface.ActiveTwoLedgerSystem.totalFlux_constant
#print axioms Unification.OneInterface.ActiveTwoLedgerSystem.combined_uniform_markup_applies_to_sum
#print axioms Unification.OneInterface.ActiveTwoLedgerSystem.active_second_interface_injects_above_nine_fourths
#print axioms Unification.OneInterface.ActiveTwoLedgerSystem.active_second_interface_drains_below_nine_fourths
#print axioms Unification.OneInterface.ActiveTwoLedgerSystem.active_two_ledger_two_sided_break
#print axioms Unification.OneInterface.countermodel_selfSimilar_template_two_baths
#print axioms Unification.OneInterface.countermodel_efficient_selfSimilar_two_baths
#print axioms Unification.OneInterface.countermodel_zero_coupling_no_change
