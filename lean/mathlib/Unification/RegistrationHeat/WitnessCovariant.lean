import Unification.RegistrationHeat.Weighted
import Unification.RegistrationHeat.Witness

/-!
# A covariant witness: emitters whose lost count scales as `|t|`

`capstone_inhabited` (`RegistrationHeat/Witness.lean`) uses one whole emitter per pencil whose
window grows as `t²` under `k ↦ t k`; `covariant_whole_crossings_vanish` shows whole emitters with
`|t|`-scaling cannot carry the area law. This module builds the capstones' hypotheses with
covariant emitters and a real-weighted count (`RegistrationHeat/Weighted.lean`), and it does so
for every horizon geometry that carries the data `WitnessPoint`, so that the same construction
serves a one-point region (here) and an extended region (`RegistrationHeat/WitnessExtended.lean`).

**The data at a point** (`WitnessPoint H`). A registrar density `σ > 0`, a cross-section `A₀ ≥ 0`
before anything crosses, `δA ≥ 0` for every vector and `δA > 0` on the null cone, and `flux_eq`:
`δQ = T_U ln 2 σ δA` on the null cone. `flux_eq` is the null–null component of the field equation
with `η = σ ln 2`; every instance proves it from its `T` and `R`. It is a hypothesis of the
construction, not of the capstones.

**The emitter** (`horizonEmitter`). Thermal at the horizon's `T_U` with the horizon's `ħ`
(`horizonEmitter_ħ`), so it ticks once per `horizonTick = ħ / T_U = 2π / κ` of its own proper time.
It crosses at its own reading `0`.

**Covariant clocks** (`covFamily`, `covLost`). On the pencil of `k` the emitter's clock reads
`|k₀|` per unit of the pencil's label, on the label interval `[0, 1]`, the same for every
generator. `k₀` is the time component of `k` in the local frame, `|k₀| = |u·k|` for the frame's
rest velocity `u = e₀`; that `|k₀|` is the proper time, per unit label, of an emitter at rest in
the frame is a reading, not a theorem. Its lost count is `covTicks k = |k₀| / horizonTick`
(`cov_emitter_elapsed`), positive on the null cone and `covTicks (t k) = |t| covTicks k`
(`covTicks_smul`): the scaling of `continuumBits_smul_rates`. Its weight is
`covWeight k = σ δA(k) horizonTick / |k₀|` (`cov_totalWeight`), and the bits are `σ δA(k)`
(`covLost_bits`).

**THEOREMS.**
* `covWeight_smul`: the weight scales as `|t|` along every null ray: the density law of
  `weight_density_law`, here satisfied. `covBits_smul`: the bits scale as `t²`, as `δA` does.
* `covLost_covariantClocks`, `covLost_atHorizonTick`: every emitter of every null pencil loses the
  same covariant count and has the horizon's `ħ`, so the weight is not a disguised change of `ħ`
  (`Emitter.scale_ħ`).
* `wholeLost`, `wholeCut`: the whole-emitter construction of `Witness.lean`, on any `WitnessPoint`.
* `crossSection`, `pencilRecord`, `covCut`, `wholeCut`: the cross-section and the appending record;
  `covCut_saturated`, `covCut_mergeFree` (and for `wholeCut`).
* `region_capstone_whole`, `region_capstone_covariant`: on any region whose points all carry a
  `WitnessPoint` with one `σ`, every hypothesis of the capstones holds, with the balance, positive
  bits on every null generator, and Einstein's equation obtained from the capstone.
* `WitnessData.point`: the one-point witness of `Witness.lean` is a `WitnessPoint`.
  `capstone_inhabited_covariant`: in every `d ≥ 3` the hypotheses of
  `weighted_einstein_of_horizonSaturated_mergeFree` hold together with covariant clocks at the
  horizon's `ħ`, positive bits on every null generator, the total weight scaling as `|t|`, and
  Einstein's equation.

**NOT SHOWN.** That the clock rate `|k₀|` per unit label and the weight `σ δA horizonTick / |k₀|`
are those of physical matter; they are chosen to meet the hypotheses (the weight is then forced,
`weight_eq_of_area`). That a non-integer weight is a count of registrations by a finite cut (see
`RegistrationHeat/Weighted.lean`). The one-point region of `capstone_inhabited_covariant` has zero
`div` and `extDeriv`; the extended region is in `RegistrationHeat/WitnessExtended.lean`.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real TickCount Horizon Jacobson Matrix Landauer

noncomputable section

variable {d : ℕ}

/-! ## The emitter at the horizon's tick -/

/-- The thermal tick at the horizon's `T_U` with its `ħ` and `k_B = 1`: `ħ / T_U = 2π / κ`. -/
def horizonTick (H : HorizonGeometry d) : ℝ := H.ħ / (1 * H.TU)

theorem horizonTick_pos (H : HorizonGeometry d) : 0 < horizonTick H :=
  div_pos H.ħ_pos (by linarith [horizon_TU_pos H])

/-- The emitter of every pencil: thermal at `T_U`, `k_B = 1`, the horizon's `ħ`, crossing at its
own reading `0`. -/
def horizonEmitter (H : HorizonGeometry d) : Emitter :=
  thermalEmitter (horizon_TU_pos H) H.ħ_pos 0

theorem horizonEmitter_tick (H : HorizonGeometry d) :
    (horizonEmitter H).ledger.thermalTick = horizonTick H := rfl

/-- **THEOREM**. The emitter has the horizon's `ħ`. -/
theorem horizonEmitter_ħ (H : HorizonGeometry d) : (horizonEmitter H).ledger.ħ = H.ħ := rfl

/-- The lost count of a covariant clock on the pencil of `k`: `|k₀| / horizonTick`. -/
def covTicks [NeZero d] (H : HorizonGeometry d) (k : Fin d → ℝ) : ℝ := |k 0| / horizonTick H

/-- **THEOREM**. The covariant lost count is positive on the null cone. -/
theorem covTicks_pos [NeZero d] (H : HorizonGeometry d) {k : Fin d → ℝ} (hk : IsNull k) :
    0 < covTicks H k :=
  div_pos (abs_pos.2 (null_time_ne_zero hk)) (horizonTick_pos H)

/-- **THEOREM** (covariance). `covTicks (t k) = |t| covTicks k`. -/
theorem covTicks_smul [NeZero d] (H : HorizonGeometry d) (k : Fin d → ℝ) (t : ℝ) :
    covTicks H (t • k) = |t| * covTicks H k := by
  simp only [covTicks, Pi.smul_apply, smul_eq_mul, abs_mul]
  ring

/-! ## The data at a point -/

/-- The data a horizon geometry carries for the witness. `flux_eq` is the null–null component of
the field equation with `η = σ ln 2`; each instance proves it. -/
structure WitnessPoint (H : HorizonGeometry d) where
  σ : ℝ
  σ_pos : 0 < σ
  A₀ : ℝ
  A₀_nonneg : 0 ≤ A₀
  deltaA_nonneg : ∀ k, 0 ≤ H.deltaA k
  deltaA_pos : ∀ k, IsNull k → 0 < H.deltaA k
  flux_eq : ∀ k, IsNull k → H.deltaQ k = H.TU * (Real.log 2 * (σ * H.deltaA k))

namespace WitnessPoint

variable {H : HorizonGeometry d} (P : WitnessPoint H)

/-! ### Whole emitters (the construction of `Witness.lean`) -/

/-- The end of the pencil of `k` for one whole emitter: `horizonTick · σ δA(k)`. -/
def wholeStop (k : Fin d → ℝ) : ℝ := horizonTick H * (P.σ * H.deltaA k)

theorem wholeStop_nonneg (k : Fin d → ℝ) : 0 ≤ P.wholeStop k :=
  mul_nonneg (horizonTick_pos H).le (mul_nonneg P.σ_pos.le (P.deltaA_nonneg k))

theorem whole_elapsed (k : Fin d → ℝ) :
    (singleFamily (horizonEmitter H)).pencilCount.elapsed 0 (P.wholeStop k) = P.σ * H.deltaA k := by
  rw [singleFamily_elapsed (horizonEmitter H) (p := 0) (le_refl _) (P.wholeStop_nonneg k),
    horizonEmitter_tick]
  change (P.wholeStop k - 0) / horizonTick H = _
  rw [sub_zero, wholeStop, mul_div_cancel_left₀ _ (horizonTick_pos H).ne']

/-- One whole emitter per pencil, on `[0, horizonTick · σ δA(k)]`. -/
def wholeLost : LostRegistrars H Unit where
  family _ := singleFamily (horizonEmitter H)
  start _ := 0
  stop := P.wholeStop
  start_le := P.wholeStop_nonneg
  kB_eq _ _ _ := rfl
  T_eq _ _ _ := rfl
  flux_is_lost_heat k hk := by
    rw [(singleFamily (horizonEmitter H)).lostHeat_eq (T := H.TU) (horizon_TU_pos H) H.ħ_pos
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => thermalLedger_reversible _ _)
      (P.wholeStop_nonneg k), P.whole_elapsed k]
    exact P.flux_eq k hk

theorem wholeLost_reversible : P.wholeLost.Reversible := fun _ _ _ => thermalLedger_reversible _ _

theorem wholeLost_bits (k : Fin d → ℝ) : P.wholeLost.bits k = P.σ * H.deltaA k := P.whole_elapsed k

theorem wholeLost_bits_pos {k : Fin d → ℝ} (hk : IsNull k) : 0 < P.wholeLost.bits k := by
  rw [wholeLost_bits]; exact mul_pos P.σ_pos (P.deltaA_pos k hk)

/-! ### Covariant clocks with weights -/

variable [NeZero d]

/-- The weight of the pencil of `k`: `σ δA(k) horizonTick / |k₀|`. -/
def covWeight (k : Fin d → ℝ) : ℝ := P.σ * H.deltaA k * horizonTick H / |k 0|

theorem covWeight_nonneg (k : Fin d → ℝ) : 0 ≤ P.covWeight k :=
  div_nonneg (mul_nonneg (mul_nonneg P.σ_pos.le (P.deltaA_nonneg k)) (horizonTick_pos H).le)
    (abs_nonneg _)

/-- The covariant family of the pencil of `k`: one emitter at the horizon's tick, its clock reading
`|k₀|` per unit label, weight `covWeight k`. -/
def covFamily (k : Fin d → ℝ) : WeightedFamily Unit where
  emitters := Finset.univ
  emitter _ := horizonEmitter H
  clock _ s := |k 0| * s
  clock_mono _ := fun _ _ h => mul_le_mul_of_nonneg_left h (abs_nonneg _)
  weight _ := P.covWeight k
  weight_nonneg _ _ := P.covWeight_nonneg k

/-- **THEOREM**. The emitter of the pencil of `k` loses `covTicks k = |k₀| / horizonTick` over
`[0, 1]`. -/
theorem cov_emitter_elapsed (k : Fin d → ℝ) (i : Unit) :
    ((P.covFamily k).emitter i).lost.elapsed ((P.covFamily k).clock i 0)
      ((P.covFamily k).clock i 1) = covTicks H k := by
  have h := (P.covFamily k).emitter_elapsed_crossing (i := i) (p := 0) (q := 1)
    (by change |k 0| * 0 ≤ 0; simp) (by change (0 : ℝ) ≤ |k 0| * 1; simp)
  rw [h]
  change (|k 0| * 1 - 0) / horizonTick H = |k 0| / horizonTick H
  ring

/-- **THEOREM**. The total weight of the pencil of `k` is `covWeight k`. -/
theorem cov_totalWeight (k : Fin d → ℝ) : (P.covFamily k).totalWeight = P.covWeight k := by
  simp [WeightedFamily.totalWeight, covFamily]

/-- **THEOREM**. On a generator with `k₀ ≠ 0` the weighted bits over `[0, 1]` are `σ δA(k)`. -/
theorem cov_elapsed {k : Fin d → ℝ} (hk0 : k 0 ≠ 0) :
    (P.covFamily k).pencilCount.elapsed 0 1 = P.σ * H.deltaA k := by
  rw [(P.covFamily k).pencilBits_common (b := covTicks H k) (fun i _ => P.cov_emitter_elapsed k i),
    cov_totalWeight, covWeight, covTicks]
  have := (horizonTick_pos H).ne'
  have := abs_pos.2 hk0
  field_simp

/-- **The covariant matter count**: on every pencil the covariant family over `[0, 1]`. The field
`flux_is_lost_heat` is proved from `flux_eq`. -/
def covLost : WeightedLostRegistrars H Unit where
  family := P.covFamily
  start _ := 0
  stop _ := 1
  start_le _ := zero_le_one
  kB_eq _ _ _ := rfl
  T_eq _ _ _ := rfl
  flux_is_lost_heat k hk := by
    rw [(P.covFamily k).lostHeat_eq (T := H.TU) (horizon_TU_pos H) H.ħ_pos (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => thermalLedger_reversible _ _) zero_le_one,
      P.cov_elapsed (null_time_ne_zero hk)]
    exact P.flux_eq k hk

theorem covLost_reversible : P.covLost.Reversible := fun _ _ _ => thermalLedger_reversible _ _

/-- **THEOREM**. The covariant bits are `σ δA(k)` on the null cone. -/
theorem covLost_bits {k : Fin d → ℝ} (hk : IsNull k) : P.covLost.bits k = P.σ * H.deltaA k :=
  P.cov_elapsed (null_time_ne_zero hk)

theorem covLost_bits_pos {k : Fin d → ℝ} (hk : IsNull k) : 0 < P.covLost.bits k := by
  rw [P.covLost_bits hk]; exact mul_pos P.σ_pos (P.deltaA_pos k hk)

/-- **THEOREM** (the density law, satisfied). The weight scales as `|t|` along every null ray. -/
theorem covWeight_smul {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    (P.covLost.family (t • k)).totalWeight = |t| * (P.covLost.family k).totalWeight := by
  change (P.covFamily (t • k)).totalWeight = |t| * (P.covFamily k).totalWeight
  rw [cov_totalWeight, cov_totalWeight, covWeight, covWeight, (deltaA_smul H hk ht).2]
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  have := (horizonTick_pos H).ne'
  have := abs_pos.2 (null_time_ne_zero hk)
  have := abs_pos.2 ht
  rw [← sq_abs t]
  field_simp

/-- **THEOREM**. The covariant bits scale as `t²` along every null ray, as `δA` does. -/
theorem covBits_smul {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    P.covLost.bits (t • k) = t ^ 2 * P.covLost.bits k := by
  rw [P.covLost_bits (deltaA_smul H hk ht).1, P.covLost_bits hk, (deltaA_smul H hk ht).2]
  ring

end WitnessPoint

/-- Covariant linear clocks: every emitter of every pencil loses `b k` over the pencil's interval,
`b > 0` on the null cone and `b (t k) = |t| b k`. -/
def WeightedLostRegistrars.CovariantClocks {H : HorizonGeometry d} {ι : Type*}
    (L : WeightedLostRegistrars H ι) (b : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ k, IsNull k → 0 < b k) ∧ (∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → b (t • k) = |t| * b k) ∧
    ∀ k, ∀ i ∈ (L.family k).emitters, ((L.family k).emitter i).lost.elapsed
      ((L.family k).clock i (L.start k)) ((L.family k).clock i (L.stop k)) = b k

/-- Every emitter of every pencil has the horizon's `ħ`, so it ticks at the horizon's thermal tick
`2π / κ` (`LostRegistrars.thermalTick_eq`): no weight is a changed `ħ`. -/
def WeightedLostRegistrars.AtHorizonTick {H : HorizonGeometry d} {ι : Type*}
    (L : WeightedLostRegistrars H ι) : Prop :=
  ∀ k, ∀ i ∈ (L.family k).emitters, ((L.family k).emitter i).ledger.ħ = H.ħ

namespace WitnessPoint

variable {H : HorizonGeometry d} (P : WitnessPoint H)

/-- **THEOREM**. The covariant matter count has covariant linear clocks, `b = covTicks`. -/
theorem covLost_covariantClocks [NeZero d] : P.covLost.CovariantClocks (covTicks H) :=
  ⟨fun _ hk => covTicks_pos H hk, fun k _ t _ => covTicks_smul H k t,
    fun k i _ => P.cov_emitter_elapsed k i⟩

/-- **THEOREM**. Every emitter of the covariant count has the horizon's `ħ`. -/
theorem covLost_atHorizonTick [NeZero d] : P.covLost.AtHorizonTick := fun _ _ _ => rfl

/-! ### The cross-section and the record -/

/-- The cross-section: area `A₀ + s δA(k)` at label `s ∈ [0, 1]`, `σ` registrars per unit area. -/
def crossSection : CrossSection H where
  σ := P.σ
  σ_pos := P.σ_pos
  start _ := 0
  stop _ := 1
  area k s := P.A₀ + s * H.deltaA k
  held k s := P.σ * (P.A₀ + s * H.deltaA k)
  density _ _ := rfl
  area_change _ _ := by ring

theorem h₀_nonneg : 0 ≤ Real.log 2 * (P.σ * P.A₀) :=
  mul_nonneg (Real.log_pos one_lt_two).le (mul_nonneg P.σ_pos.le P.A₀_nonneg)

theorem h₁_nonneg (k : Fin d → ℝ) : 0 ≤ Real.log 2 * (P.σ * H.deltaA k) :=
  mul_nonneg (Real.log_pos one_lt_two).le (mul_nonneg P.σ_pos.le (P.deltaA_nonneg k))

/-- The record's bath: `k_B = 1` at `T_U`. -/
def bath (_P : WitnessPoint H) : ThermalBath := ⟨1, H.TU, one_pos, horizon_TU_pos H⟩

/-- The record's content before anything crosses: entropy `ln 2 σ A₀`. -/
def μ₀ : ProbDist (Fin (entN P.h₀_nonneg + 1)) := entDist P.h₀_nonneg

/-- The label of the pencil of `k`: entropy `ln 2 σ δA(k)`. -/
def ν (k : Fin d → ℝ) : ProbDist (Fin (entN (P.h₁_nonneg k) + 1)) := entDist (P.h₁_nonneg k)

/-- The capacity before the crossing. -/
def cap₀ : ℝ := Real.log 2 * (P.σ * P.A₀)

/-- The capacity after the crossing. -/
def cap₁ (k : Fin d → ℝ) : ℝ := Real.log 2 * (P.σ * (P.A₀ + H.deltaA k))

theorem μ₀_entropy : shannonEntropy P.μ₀ = P.cap₀ := entDist_entropy _

theorem ν_entropy (k : Fin d → ℝ) :
    shannonEntropy (P.ν k) = Real.log 2 * (P.σ * H.deltaA k) := entDist_entropy _

theorem sum_entropy (k : Fin d → ℝ) :
    shannonEntropy P.μ₀ + shannonEntropy (P.ν k) = P.cap₁ k := by
  rw [μ₀_entropy, ν_entropy, cap₀, cap₁]; ring

/-- The record of the pencil of `k`: holds `ln 2 σ A₀` nats, appends a label of `ln 2 σ δA(k)`. -/
def pencilRecord (k : Fin d → ℝ) : PencilRecord where
  R := Fin (entN P.h₀_nonneg + 1) × Fin (entN (P.h₁_nonneg k) + 1)
  β := Fin (entN (P.h₁_nonneg k) + 1)
  bath := P.bath
  hist := appendRecord P.bath P.μ₀ (P.ν k) 0 P.cap₀ (P.cap₁ k) P.μ₀_entropy.le (P.sum_entropy k).le
  p := 0
  q := 1
  hpq := zero_le_one

theorem record_condInfo (k : Fin d → ℝ) :
    (P.pencilRecord k).hist.condInfo (P.pencilRecord k).p (P.pencilRecord k).q =
      Real.log 2 * (P.σ * H.deltaA k) :=
  (appendRecord_condInfo P.bath P.μ₀ (P.ν k) 0 P.cap₀ (P.cap₁ k) P.μ₀_entropy.le
    (P.sum_entropy k).le).trans (P.ν_entropy k)

theorem record_saturated (k : Fin d → ℝ) :
    (P.pencilRecord k).hist.Saturated (P.pencilRecord k).p ∧
      (P.pencilRecord k).hist.Saturated (P.pencilRecord k).q :=
  ⟨appendRecord_saturated_zero P.bath P.μ₀ (P.ν k) 0 P.cap₀ (P.cap₁ k) P.μ₀_entropy.le
      (P.sum_entropy k).le P.μ₀_entropy,
    appendRecord_saturated_one P.bath P.μ₀ (P.ν k) 0 P.cap₀ (P.cap₁ k) P.μ₀_entropy.le
      (P.sum_entropy k).le (P.sum_entropy k)⟩

theorem record_mergeFree (k : Fin d → ℝ) :
    (P.pencilRecord k).hist.MergeFree (P.pencilRecord k).p (P.pencilRecord k).q :=
  appendRecord_mergeFree P.bath P.μ₀ (P.ν k) 0 P.cap₀ (P.cap₁ k) P.μ₀_entropy.le
    (P.sum_entropy k).le

theorem record_cap_start (k : Fin d → ℝ) :
    (P.pencilRecord k).hist.cap (P.pencilRecord k).p =
      Real.log 2 * P.crossSection.held k (P.crossSection.start k) := by
  change P.cap₀ = Real.log 2 * (P.σ * (P.A₀ + 0 * H.deltaA k))
  unfold cap₀; ring

theorem record_cap_stop (k : Fin d → ℝ) :
    (P.pencilRecord k).hist.cap (P.pencilRecord k).q =
      Real.log 2 * P.crossSection.held k (P.crossSection.stop k) := by
  change P.cap₁ k = Real.log 2 * (P.σ * (P.A₀ + 1 * H.deltaA k))
  unfold cap₁; ring

/-- The horizon cut for whole emitters; capacities and lost labels proved. -/
def wholeCut : HorizonCut P.wholeLost P.crossSection where
  pencil := P.pencilRecord
  capacity_start k _ := P.record_cap_start k
  capacity_stop k _ := P.record_cap_stop k
  labels_are_lost k _ := by rw [wholeLost_bits]; exact P.record_condInfo k

theorem wholeCut_saturated : P.wholeCut.HorizonSaturated := fun k _ => P.record_saturated k

theorem wholeCut_mergeFree : P.wholeCut.HorizonMergeFree := fun k _ => P.record_mergeFree k

/-- The weighted horizon cut for the covariant count; capacities and lost labels proved. -/
def covCut [NeZero d] : WeightedHorizonCut P.covLost P.crossSection where
  pencil := P.pencilRecord
  capacity_start k _ := P.record_cap_start k
  capacity_stop k _ := P.record_cap_stop k
  labels_are_lost k hk := by rw [P.covLost_bits hk]; exact P.record_condInfo k

theorem covCut_saturated [NeZero d] : P.covCut.HorizonSaturated := fun k _ => P.record_saturated k

theorem covCut_mergeFree [NeZero d] : P.covCut.HorizonMergeFree := fun k _ => P.record_mergeFree k

/-- **THEOREM**. The whole-emitter balance holds. -/
theorem wholeBalance : RegistrationBalance P.wholeLost P.crossSection := by
  intro k _
  rw [wholeLost_bits]
  change _ = P.σ * (P.A₀ + 1 * _) - P.σ * (P.A₀ + 0 * _)
  ring

/-- **THEOREM**. The covariant weighted balance holds. -/
theorem covBalance [NeZero d] : WeightedBalance P.covLost P.crossSection := by
  intro k hk
  rw [P.covLost_bits hk]
  change _ = P.σ * (P.A₀ + 1 * _) - P.σ * (P.A₀ + 0 * _)
  ring

end WitnessPoint

/-! ## Over a region -/

/-- **THEOREM** (whole emitters on any region of witness points). If every point of a region
carries a `WitnessPoint` with one `σ`, the hypotheses of `einstein_of_horizonSaturated_mergeFree`
hold, with the balance, positive bits on every null generator, and Einstein's equation. -/
theorem region_capstone_whole {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (P : ∀ x, WitnessPoint (F.horizon x)) {σ : ℝ} (hσ : 0 < σ) (hPσ : ∀ x, (P x).σ = σ) :
    (∀ x, (P x).wholeLost.Reversible) ∧ (∀ x, (P x).wholeCut.HorizonSaturated) ∧
      (∀ x, (P x).wholeCut.HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (P x).wholeLost (P x).crossSection) ∧
      (∀ x k, IsNull k → 0 < (P x).wholeLost.bits k) ∧
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  ⟨fun x => (P x).wholeLost_reversible, fun x => (P x).wholeCut_saturated,
    fun x => (P x).wholeCut_mergeFree, fun x => (P x).wholeBalance,
    fun x _ hk => (P x).wholeLost_bits_pos hk,
    einstein_of_horizonSaturated_mergeFree hd F (fun x => (P x).wholeLost)
      (fun x => (P x).crossSection) hσ hPσ (fun x => (P x).wholeLost_reversible)
      (fun x => (P x).wholeCut) (fun x => (P x).wholeCut_saturated)
      (fun x => (P x).wholeCut_mergeFree)⟩

/-- **THEOREM** (covariant clocks on any region of witness points). If every point carries a
`WitnessPoint` with one `σ`, the hypotheses of `weighted_einstein_of_horizonSaturated_mergeFree`
hold, with covariant linear clocks at the horizon's `ħ`, the total weight scaling as `|t|`, the
balance, positive bits on every null generator, and Einstein's equation. -/
theorem region_capstone_covariant {M : Type*} (hd : 3 ≤ d) [NeZero d]
    (F : SpacetimeHorizonField M d) (P : ∀ x, WitnessPoint (F.horizon x)) {σ : ℝ} (hσ : 0 < σ)
    (hPσ : ∀ x, (P x).σ = σ) :
    (∀ x, (P x).covLost.Reversible) ∧ (∀ x, (P x).covCut.HorizonSaturated) ∧
      (∀ x, (P x).covCut.HorizonMergeFree) ∧
      (∀ x, WeightedBalance (P x).covLost (P x).crossSection) ∧
      (∀ x k, IsNull k → 0 < (P x).covLost.bits k) ∧
      (∀ x, (P x).covLost.CovariantClocks (covTicks (F.horizon x))) ∧
      (∀ x, (P x).covLost.AtHorizonTick) ∧
      (∀ x k, IsNull k → ∀ t : ℝ, t ≠ 0 →
        ((P x).covLost.family (t • k)).totalWeight = |t| * ((P x).covLost.family k).totalWeight) ∧
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  ⟨fun x => (P x).covLost_reversible, fun x => (P x).covCut_saturated,
    fun x => (P x).covCut_mergeFree, fun x => (P x).covBalance,
    fun x _ hk => (P x).covLost_bits_pos hk, fun x => (P x).covLost_covariantClocks,
    fun x => (P x).covLost_atHorizonTick, fun x _ hk _ ht => (P x).covWeight_smul hk ht,
    weighted_einstein_of_horizonSaturated_mergeFree hd F (fun x => (P x).covLost)
      (fun x => (P x).crossSection) hσ hPσ (fun x => (P x).covLost_reversible)
      (fun x => (P x).covCut) (fun x => (P x).covCut_saturated)
      (fun x => (P x).covCut_mergeFree)⟩

/-! ## The one-point region -/

/-- **CONSTRUCTION**. The horizon of the one-point witness carries a `WitnessPoint`; `flux_eq` is
proved from `T = ρ e₀e₀` and `R = α T`. -/
def WitnessData.point (W : WitnessData) [NeZero d] : WitnessPoint (W.horizon d) where
  σ := W.σ
  σ_pos := W.σ_pos
  A₀ := W.A₀
  A₀_nonneg := W.A₀_nonneg
  deltaA_nonneg := W.horizon_deltaA_nonneg
  deltaA_pos _ hk := W.horizon_deltaA_pos hk
  flux_eq k _ := by
    change (W.κ * W.c) * (k ⬝ᵥ (dustT W.ρ *ᵥ k)) =
      W.TU * (Real.log 2 * (W.σ * (W.horizon d).deltaA k))
    rw [WitnessData.horizon_deltaA, dust_quad]
    have := W.ħ_pos.ne'; have := W.σ_pos.ne'; have := (Real.log_pos one_lt_two).ne'
    have := Real.pi_pos.ne'
    unfold WitnessData.TU WitnessData.α couplingConstant
    field_simp

/-- **THEOREM** (`capstone_inhabited_covariant`). In every dimension `d ≥ 3` there are a horizon
field on a connected region, weighted matter counts, cross-sections with one `σ > 0` and weighted
horizon cuts, such that: every emitter is reversible at `T_U` with `k_B = 1` and the horizon's `ħ`;
every emitter of every null pencil loses `b k > 0` with `b (t k) = |t| b k` (covariant linear
clocks); the total weight scales as `|t|`; the flux identification, density, area change,
capacities and lost labels hold; every record is saturated and merge-free; the balance holds;
every null pencil loses a positive number of bits; and Einstein's equation holds with coupling
`2π / (ħ σ ln 2)`. The region is one point. -/
theorem capstone_inhabited_covariant {d : ℕ} (hd : 3 ≤ d) :
    ∃ (F : SpacetimeHorizonField Unit d) (L : ∀ x, WeightedLostRegistrars (F.horizon x) Unit)
      (C : ∀ x, CrossSection (F.horizon x)) (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (σ : ℝ)
      (b : Unit → (Fin d → ℝ) → ℝ),
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, WeightedBalance (L x) (C x)) ∧
      (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      (∀ x, (L x).CovariantClocks (b x)) ∧ (∀ x, (L x).AtHorizonTick) ∧
      (∀ x k, IsNull k → ∀ t : ℝ, t ≠ 0 →
        ((L x).family (t • k)).totalWeight = |t| * ((L x).family k).totalWeight) ∧
      ∃ Λ : ℝ, ∀ x : Unit,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have : NeZero d := ⟨by omega⟩
  let F := unitData.field d
  let P : ∀ x : Unit, WitnessPoint (F.horizon x) := fun _ => unitData.point
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    region_capstone_covariant hd F P unitData.σ_pos (fun _ => rfl)
  exact ⟨F, fun x => (P x).covLost, fun x => (P x).crossSection, fun x => (P x).covCut,
    unitData.σ, fun x => covTicks (F.horizon x), unitData.σ_pos, fun _ => rfl, h1, h2, h3, h4, h5,
    h6, h7, h8, h9⟩

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.horizonTick_pos
#print axioms Unification.RegistrationCore.HorizonPencil.horizonEmitter_tick
#print axioms Unification.RegistrationCore.HorizonPencil.horizonEmitter_ħ
#print axioms Unification.RegistrationCore.HorizonPencil.covTicks_pos
#print axioms Unification.RegistrationCore.HorizonPencil.covTicks_smul
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.wholeStop_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.whole_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.wholeLost_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.wholeLost_bits
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.wholeLost_bits_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covWeight_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.cov_emitter_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.cov_totalWeight
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.cov_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covLost_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covLost_bits
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covLost_bits_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covWeight_smul
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covBits_smul
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covLost_covariantClocks
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covLost_atHorizonTick
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.h₀_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.h₁_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.μ₀_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.ν_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.sum_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.record_condInfo
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.record_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.record_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.record_cap_start
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.record_cap_stop
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.wholeCut_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.wholeCut_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covCut_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covCut_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.wholeBalance
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessPoint.covBalance
#print axioms Unification.RegistrationCore.HorizonPencil.region_capstone_whole
#print axioms Unification.RegistrationCore.HorizonPencil.region_capstone_covariant
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_covariant
