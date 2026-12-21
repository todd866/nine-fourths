import Unification.Spine.OscillatorMass
import Unification.AreaCollision
import Unification.Cosmology
import Unification.GravityRecord
import Unification.LowPassEnergy
import Unification.MeasurementCentre
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The physics spine

Record, oscillator and horizon bounds under explicit physical hypotheses.

**Canonical spine entry point:** For the unified seven-item capstone theorem across the whole
repository, see `Unification.Spine.emergent_spacetime` (`Unification/Spine.lean`), which reuses
`classical_cut`, `measurement_ceiling`, and `volume_filling_collides_beyond_explicit_size`
from this module.

1. `vacuum_density_area_bound`: an area budget on bits plus an energy cap per bit gives an
   energy density bounded by `C / L²`. Identifying this with the observed cosmological constant
   is a CONJECTURE.
2. `horizon_record_budget`: the record budget of a horizon is its area in Planck units.
   `G` is an input. The optional `oscillator_scale_bound` connects reciprocal mixing
   to the assumed product count through this budget and a separate mass calibration.
3. `classical_cut` and `measurement_ceiling`: a record that says only which block a state is
   in splits the Shannon entropy, and for a `k`-coordinate cut with `k < n` nothing decodes
   the cut back to the state.
4. `grain_monotone` and `grain_composes`: a coarser grain sees no more energy, and grains
   compose. There is no beta function.
5. `two_rate_exit_times`: two different Hubble rates give two different horizon exit times.
   No claim is made about the observed Hubble tension.

The original five arguments build on `Unification.AreaCollision`,
`Unification.BlackHole`, `Unification.GravityRecord`, `Unification.Cosmology`,
`Unification.LowPassEnergy` and `Unification.MeasurementCentre`. The one exception is the
no-decoding statement for a coordinate cut, which is proved here from a pigeonhole argument.
-/

namespace Unification.PhysicsSpine

open scoped BigOperators

/-! ### 1. Energy density from the area budget -/

/-- **PROVED**, from two premises. Energy density from an area budget, after Cohen, Kaplan and
Nelson (1999).

Premises (each is a hypothesis):
* Area budget: a region of size `L`, with boundary area `a L²`, holds at most `N` independent
  bits, `N ≤ a L² / (4 ℓP² ln 2)`, where `ℓP` is the Planck length.
* Energy cap per bit: each bit carries energy at most `e`, and `e ≤ c / L`.

With the volume taken as `v L³`, the energy density `N e / (v L³)` is at most `C / L²` for the
explicit constant `C = a c / (4 ℓP² ln 2 v)`.

**CONJECTURE.** That this `C / L²` is the observed cosmological constant, or fixes its size.
That identification is not proved and is not formalised. The theorem is arithmetic: it says
what follows from the two premises and nothing about whether they hold. -/
theorem vacuum_density_area_bound {L ℓP a v c e : ℝ} {N : ℕ}
    (hL : 0 < L) (hℓP : 0 < ℓP) (ha : 0 < a) (hv : 0 < v) (hc : 0 ≤ c)
    (hN : (N : ℝ) ≤ a * L ^ 2 / (4 * ℓP ^ 2 * Real.log 2))
    (he : e ≤ c / L) :
    (N : ℝ) * e / (v * L ^ 3) ≤ (a * c / (4 * ℓP ^ 2 * Real.log 2 * v)) / L ^ 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcl : 0 ≤ c / L := div_nonneg hc hL.le
  have hvol : 0 ≤ v * L ^ 3 := mul_nonneg hv.le (pow_nonneg hL.le 3)
  have h1 : (N : ℝ) * e ≤ (N : ℝ) * (c / L) :=
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N)
  have h2 : (N : ℝ) * (c / L) ≤ (a * L ^ 2 / (4 * ℓP ^ 2 * Real.log 2)) * (c / L) :=
    mul_le_mul_of_nonneg_right hN hcl
  have h3 : (a * L ^ 2 / (4 * ℓP ^ 2 * Real.log 2)) * (c / L) / (v * L ^ 3) =
      (a * c / (4 * ℓP ^ 2 * Real.log 2 * v)) / L ^ 2 := by
    field_simp [hL.ne', hℓP.ne', hlog.ne', hv.ne']
  calc
    (N : ℝ) * e / (v * L ^ 3) ≤ ((N : ℝ) * (c / L)) / (v * L ^ 3) :=
      div_le_div_of_nonneg_right h1 hvol
    _ ≤ (a * L ^ 2 / (4 * ℓP ^ 2 * Real.log 2)) * (c / L) / (v * L ^ 3) :=
      div_le_div_of_nonneg_right h2 hvol
    _ = _ := h3

/-- The volume count: the number of cells of side `ℓP` that fill a cube of side `L`, which is
`(L / ℓP)³` rounded up to a whole number of cells. -/
noncomputable def planckCells (L ℓP : ℝ) : ℕ := ⌈(L / ℓP) ^ 3⌉₊

/-- **PROVED**, with an explicit threshold. This is the contrast to `vacuum_density_area_bound`.

Premises: cells of side `ℓP > 0` fill a region of size `L` one per cell, and the boundary
area is `a L²` with `a > 0`.

Conclusion: once `L > a ℓP / (4 ln 2)`, the volume count `(L / ℓP)³` is strictly larger than
the area budget `a L² / (4 ℓP² ln 2)` for the same region. The threshold `a ℓP / (4 ln 2)` is
explicit. So a region filled to one bit per Planck cell holds more bits than its area allows,
and the area budget, not the volume, limits what it can record. -/
theorem volume_count_exceeds_area_budget {L ℓP a : ℝ} (hL : 0 < L) (hℓP : 0 < ℓP) (_ha : 0 < a)
    (hL0 : a * ℓP / (4 * Real.log 2) < L) :
    a * L ^ 2 / (4 * ℓP ^ 2 * Real.log 2) < (L / ℓP) ^ 3 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hD : 0 < 4 * ℓP ^ 2 * Real.log 2 := by positivity
  have hℓ3 : 0 < ℓP ^ 3 := by positivity
  have hD2 : 0 < 4 * Real.log 2 := by positivity
  have hcube : (L / ℓP) ^ 3 = L ^ 3 / ℓP ^ 3 := by rw [div_pow]
  rw [hcube, div_lt_div_iff₀ hD hℓ3]
  have hlt : a * ℓP < L * (4 * Real.log 2) := (div_lt_iff₀ hD2).mp hL0
  calc
    a * L ^ 2 * ℓP ^ 3 = (L ^ 2 * ℓP ^ 2) * (a * ℓP) := by ring
    _ < (L ^ 2 * ℓP ^ 2) * (L * (4 * Real.log 2)) :=
      mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos hL 2) (pow_pos hℓP 2))
    _ = L ^ 3 * (4 * ℓP ^ 2 * Real.log 2) := by ring

/-- The same inequality, counted in whole bits: past the explicit threshold, the area budget of
`Unification.AreaCollision.areaBitBudget` is below the whole-cell volume count `planckCells`.
Premises as in `volume_count_exceeds_area_budget`. **PROVED.** -/
theorem areaBitBudget_lt_planckCells {L ℓP a : ℝ} (ha : 0 < a) (hℓP : 0 < ℓP)
    (hL0 : a * ℓP / (4 * Real.log 2) < L) :
    Unification.AreaCollision.areaBitBudget (a * L ^ 2) ℓP < planckCells L ℓP := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : 0 < L := lt_trans (div_pos (mul_pos ha hℓP) (by positivity)) hL0
  have hreal := volume_count_exceeds_area_budget hL hℓP ha hL0
  have hceil : (L / ℓP) ^ 3 ≤ ((⌈(L / ℓP) ^ 3⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  unfold Unification.AreaCollision.areaBitBudget planckCells
  exact (Nat.floor_lt (by positivity :
    (0 : ℝ) ≤ a * L ^ 2 / (4 * ℓP ^ 2 * Real.log 2))).mpr (hreal.trans_le hceil)

/-- The `Unification.AreaCollision.FixedGrainVolumeRecord` for this reading: grain `ℓP`, one
cell per grain volume, boundary area `a R²`. It is a record of premises, not a theorem. -/
noncomputable def planckGrainModel (a ℓP : ℝ) (ha : 0 < a) (hℓP : 0 < ℓP) :
    Unification.AreaCollision.FixedGrainVolumeRecord where
  grain := ℓP
  grain_pos := hℓP
  density := 1
  density_pos := zero_lt_one
  areaCoefficient := a
  areaCoefficient_nonneg := ha.le
  area := fun R => a * R ^ 2
  area_nonneg := fun R _ => mul_nonneg ha.le (sq_nonneg R)
  area_le := fun R _ => le_rfl
  cellCount := fun R => planckCells R ℓP
  volume_le := by
    intro R _hR
    unfold planckCells
    simpa using Nat.le_ceil ((R / ℓP) ^ 3 : ℝ)

/-- **PROVED.** `Unification.AreaCollision.volume_filling_collides` fits the Planck-grain model
`planckGrainModel`: past some radius, every record of the cell bits into the area-budgeted
alphabet collides. That theorem gives an existential radius; the next theorem makes the
threshold explicit. Premises: the model, which is the pair of premises named in
`volume_count_exceeds_area_budget`. -/
theorem planck_grain_volume_filling_collides (a ℓP : ℝ) (ha : 0 < a) (hℓP : 0 < ℓP) :
    ∃ R₀ : ℝ, ∀ L > R₀,
      ∀ record : Fin (2 ^ (planckGrainModel a ℓP ha hℓP).cellCount L) →
        Fin (2 ^ Unification.AreaCollision.areaBitBudget
          ((planckGrainModel a ℓP ha hℓP).area L) ℓP),
          ∃ i j, i ≠ j ∧ record i = record j :=
  Unification.AreaCollision.volume_filling_collides (planckGrainModel a ℓP ha hℓP) hℓP

/-- **PROVED**, with the explicit threshold. Past `L₀ = a ℓP / (4 ln 2)`, every record of the
volume-counted bits of a region of size `L` into its area-budgeted alphabet has a collision.
This is `planck_grain_volume_filling_collides` with the existential radius replaced by `L₀`.
Premises: as in `volume_count_exceeds_area_budget`. -/
theorem volume_filling_collides_beyond_explicit_size (a ℓP : ℝ) (ha : 0 < a) (hℓP : 0 < ℓP) :
    ∀ L > a * ℓP / (4 * Real.log 2),
      ∀ record : Fin (2 ^ planckCells L ℓP) →
        Fin (2 ^ Unification.AreaCollision.areaBitBudget (a * L ^ 2) ℓP),
          ∃ i j, i ≠ j ∧ record i = record j := by
  intro L hL0 record
  exact Unification.AreaCollision.forced_collision_of_area record
    ((pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mpr
      (areaBitBudget_lt_planckCells ha hℓP hL0))

/-! ### 2. The record budget of a horizon -/

/-- **PROVED.** The Bekenstein–Hawking bit count of a Schwarzschild horizon is its area in
Planck units divided by `ln 2`: `S / (k_B ln 2) = A / (4 ℓP² ln 2)`.
Premises: the formulas `Unification.BlackHole.bhEntropy`, `horizonArea` and `planckArea`, with
`G`, `c`, `ħ`, `k_B` as inputs. This is a computation from `BlackHole.bhBits_eq_area`. -/
theorem bhBits_eq_area_planckUnits (pc : BlackHole.PhysicalConstants) (M : ℝ) :
    BlackHole.bhBits pc M =
      BlackHole.horizonArea pc M / (4 * BlackHole.planckArea pc * Real.log 2) := by
  rw [BlackHole.bhBits_eq_area]
  unfold BlackHole.planckArea
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [pc.hG.ne', pc.hħ.ne', pc.hc.ne', hlog]

/-- **PROVED.** The cap `Unification.GravityRecord.recordCap`, evaluated at the Newton constant
`G / c³`, is the area in Planck units: `A c³ / (4 G ħ) = A / (4 ℓP²)` nats.
Premises: `G`, `c`, `ħ` as inputs. Computation from `GravityRecord.recordCap_blackHole`. -/
theorem recordCap_eq_area_planckUnits (pc : BlackHole.PhysicalConstants) (A : ℝ) :
    GravityRecord.recordCap pc.ħ (pc.G / pc.c ^ 3) A = A / (4 * BlackHole.planckArea pc) := by
  rw [GravityRecord.recordCap_blackHole]
  unfold BlackHole.jacobsonEta BlackHole.planckArea
  field_simp [pc.hG.ne', pc.hc.ne', pc.hħ.ne']

/-- **PROVED.** The record budget of a region is its horizon area in Planck units.

For a Schwarzschild horizon of mass `M > 0` and any finite record `R` of cells, with
`A = horizonArea pc M` and `ℓP² = planckArea pc = ħ G / c³`:
1. A record written within the heat budget `M c² / 2` has at most `A / (4 ℓP² ln 2)` cells.
2. A record with more than `A / (4 ℓP² ln 2)` cells has entropy above the horizon's and costs
   strictly more heat than `M c² / 2`.
3. The Bekenstein–Hawking bit count equals `A / (4 ℓP² ln 2)`, the cap `recordCap` equals
   `A / (4 ℓP²)` nats, and Jacobson's Newton constant built from the entropy density `η` is
   `G / c³`.

Premises: the Schwarzschild area, Hawking temperature and Bekenstein–Hawking entropy formulas;
the Smarr relation `M c² = 2 T_H S`; Landauer's principle for the registrar (`reg.landauer`);
the registrar runs at the Hawking temperature (`hTemp`).

How `G` enters: as an input. `pc.G` sits in the area, in the Planck area, in the entropy and in
the Hawking temperature. The Jacobson conversion (`BlackHole.jacobson_coupling_general`) is used
only to show that `recordCap`'s Newton constant `G / c³` is the one Jacobson builds from `η`.
Nothing here derives `G` from measurement. -/
theorem horizon_record_budget {Cell : Type*} (pc : BlackHole.PhysicalConstants) {M : ℝ}
    (hM : 0 < M) (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M) (R : Registration.Record Cell) :
    (reg.recordHeat R ≤ BlackHole.massEnergy pc M / 2 →
        (R.card : ℝ) ≤ BlackHole.horizonArea pc M / (4 * BlackHole.planckArea pc * Real.log 2)) ∧
    (BlackHole.horizonArea pc M / (4 * BlackHole.planckArea pc * Real.log 2) < (R.card : ℝ) →
        BlackHole.massEnergy pc M / 2 < reg.recordHeat R ∧
          BlackHole.bhEntropy pc M < (R.card : ℝ) * (pc.kB * Real.log 2)) ∧
    (BlackHole.bhBits pc M =
        BlackHole.horizonArea pc M / (4 * BlackHole.planckArea pc * Real.log 2) ∧
      GravityRecord.recordCap pc.ħ (pc.G / pc.c ^ 3) (BlackHole.horizonArea pc M) =
        BlackHole.horizonArea pc M / (4 * BlackHole.planckArea pc) ∧
      Jacobson.newtonG pc.ħ (BlackHole.jacobsonEta pc) = pc.G / pc.c ^ 3) := by
  have hcap := BlackHole.horizon_capacity_cap pc hM reg hTemp R
  have hbh : BlackHole.bhBits pc M =
      BlackHole.horizonArea pc M / (4 * BlackHole.planckArea pc * Real.log 2) :=
    bhBits_eq_area_planckUnits pc M
  refine ⟨fun hbudget => ?_, fun hover => ?_,
    ⟨hbh, recordCap_eq_area_planckUnits pc _, (BlackHole.jacobson_coupling_general pc).1⟩⟩
  · have hle := hcap.2 hbudget
    rw [hbh] at hle
    exact hle
  · have hb : BlackHole.bhBits pc M < (R.card : ℝ) := by
      rw [hbh]
      exact hover
    exact ⟨(hcap.1 hb).2, (hcap.1 hb).1⟩

/-! ### 2a. From a collective spectral gap to the conditional budget

The calibration identifies the rest energy of the whole Schwarzschild
system in Planck units with this mode's half-gap. This is an extra physical
hypothesis. A laboratory gap by itself does not make a horizon. -/

/-- The existing heat bound expressed in total reciprocal coupling power. -/
theorem oscillator_budget {ι Cell : Type*} {g b : ι → ℝ} {S p E a M : ℝ}
    (power : HasSum (fun i => g i ^ 2) S)
    (mode : OscillatorMass.Mode g p (-p) E a b) (ha : a ≠ 0)
    (hM : 0 < M) (calibration : M^2 = E^2 - p^2)
    (reg : Registration.Registrar Cell) (R : Registration.Record Cell)
    (temp : reg.kT = 1 / (8 * Real.pi * M))
    (budget : reg.recordHeat R ≤ M / 2) :
    (R.card : ℝ) ≤ 4 * Real.pi * S / Real.log 2 := by
  have hg : M^2 = S := by linarith only [calibration, mode.product ha power]
  have ht : reg.kT = BlackHole.naturalUnits.kB *
      BlackHole.hawkingTemp BlackHole.naturalUnits M := by
    rw [BlackHole.hawkingTemp_natural]
    simpa [BlackHole.naturalUnits] using temp
  have hb : reg.recordHeat R ≤ BlackHole.massEnergy BlackHole.naturalUnits M / 2 := by
    simpa [BlackHole.massEnergy,BlackHole.naturalUnits] using budget
  have cap := horizon_record_budget BlackHole.naturalUnits hM reg ht R
  have bound := cap.1 hb
  rw [← cap.2.2.1, BlackHole.bhBits_natural, hg] at bound
  exact bound

/-- If all products of the assumed scaling require distinct registered
    cells, quadratic coupling power forces an explicit size bound.
    The exponent and the requirement on distinct cells are both inputs. -/
theorem oscillator_scale_bound {ι Cell : Type*} {g b : ι → ℝ} {S p E a M B : ℝ}
    (power : HasSum (fun i => g i ^ 2) S)
    (mode : OscillatorMass.Mode g p (-p) E a b) (ha : a ≠ 0)
    (hM : 0 < M) (calibration : M^2 = E^2 - p^2)
    (reg : Registration.Registrar Cell) (R : Registration.Record Cell)
    (temp : reg.kT = 1 / (8 * Real.pi * M))
    (budget : reg.recordHeat R ≤ M / 2)
    (W : Registration.WholeProductScaling) {n : ℕ} (hn : 1 ≤ n) (hn0 : W.N0 ≤ n)
    (writes : W.r n ≤ R.card) (growth : S ≤ B * (n : ℝ)^2) :
    W.C * (n : ℝ)^((1 : ℝ)/4) ≤ 4 * Real.pi * B / Real.log 2 := by
  have bound := oscillator_budget power mode ha hM calibration reg R temp budget
  have h := ((W.lower_bound n hn0).trans writes).trans bound
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Registration.rpow_nine_fourths_div_sq n hn, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).mpr
  refine h.trans ?_
  rw [div_mul_eq_mul_div, mul_assoc (4 * Real.pi) B]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left growth (by positivity)) (Real.log_pos one_lt_two).le

/-! ### 3. The classical cut -/

section ClassicalCut

variable {Ω : Type*} [Fintype Ω] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The state conditioned on the record `k`: the probabilities inside one block, renormalised.
It needs the block to be possible (`hk`). -/
noncomputable def condDist (d : Landauer.ProbDist Ω) (blk : Ω → κ) (k : κ)
    (hk : (MeasurementCentre.blockProb d blk).prob k ≠ 0) : Landauer.ProbDist Ω where
  prob x := if blk x = k then d.prob x / (MeasurementCentre.blockProb d blk).prob k else 0
  nonneg x := by
    split_ifs
    · exact div_nonneg (d.nonneg x) ((MeasurementCentre.blockProb d blk).nonneg k)
    · exact le_rfl
  sum_eq_one := by
    calc
      (∑ x : Ω, if blk x = k then
          d.prob x / (MeasurementCentre.blockProb d blk).prob k else 0) =
          (∑ x : Ω, if blk x = k then d.prob x else 0) /
            (MeasurementCentre.blockProb d blk).prob k := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = (MeasurementCentre.blockProb d blk).prob k / (MeasurementCentre.blockProb d blk).prob k := by
        rw [MeasurementCentre.blockProb_prob]
      _ = 1 := div_self hk

theorem condDist_prob (d : Landauer.ProbDist Ω) (blk : Ω → κ) (k : κ)
    (hk : (MeasurementCentre.blockProb d blk).prob k ≠ 0) (x : Ω) :
    (condDist d blk k hk).prob x =
      if blk x = k then d.prob x / (MeasurementCentre.blockProb d blk).prob k else 0 :=
  rfl

/-- **PROVED.** The within-block entropy of `MeasurementCentre` is the Shannon entropy of the
conditional distribution `condDist`, whenever the block is possible.
Premises: finite state and record alphabets; a classical probability distribution `d`; the
record `blk` is a function of the state. -/
theorem innerEntropy_eq_condDist (d : Landauer.ProbDist Ω) (blk : Ω → κ) (k : κ)
    (hk : (MeasurementCentre.blockProb d blk).prob k ≠ 0) :
    MeasurementCentre.innerEntropy d blk k = Landauer.shannonEntropy (condDist d blk k hk) := by
  unfold MeasurementCentre.innerEntropy Landauer.shannonEntropy
  simp only [condDist_prob]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [Real.negMulLog_zero]

/-- **PROVED.** The classical cut. A record that is a block label, that is a function `blk` of
the state, splits the Shannon entropy of the state:
`H(state) = H(record) + E[H(state | record)]`.
Here `H(record)` is the entropy of the block probabilities and the second term is
`∑ k, p k * innerEntropy d blk k`, which by `innerEntropy_eq_condDist` is the mean of the
entropy of the state conditioned on the record.

Premises: finite state and record alphabets; a classical probability distribution `d` on the
states; the record is a function of the state. This is
`MeasurementCentre.shannonEntropy_eq_blockProb_add_inner`, Shannon's grouping property. It does
not say that a quantum measurement makes a state block-diagonal. -/
theorem classical_cut (d : Landauer.ProbDist Ω) (blk : Ω → κ) :
    Landauer.shannonEntropy d = Landauer.shannonEntropy (MeasurementCentre.blockProb d blk) +
      ∑ k : κ, (MeasurementCentre.blockProb d blk).prob k * MeasurementCentre.innerEntropy d blk k :=
  MeasurementCentre.shannonEntropy_eq_blockProb_add_inner d blk

omit [DecidableEq κ] in
/-- **PROVED.** No record alphabet smaller than the state space can be decoded back to the
state. Premises: finite types; the record `blk` is a function of the state; the record alphabet
has fewer letters than the state space has states. Pigeonhole. -/
theorem record_not_invertible (blk : Ω → κ)
    (hcard : Fintype.card κ < Fintype.card Ω) :
    ¬ ∃ dec : κ → Ω, ∀ x, dec (blk x) = x := by
  rintro ⟨dec, hdec⟩
  have hinj : Function.Injective blk := by
    intro x y hxy
    rw [← hdec x, ← hdec y]
    exact congrArg dec hxy
  exact absurd (le_antisymm hcard.le (Fintype.card_le_of_injective blk hinj)) hcard.ne

/-- The `k`-coordinate cut of a bit string of length `n`: keep the first `k` bits. -/
def bitCut {n k : ℕ} (h : k ≤ n) (x : Fin n → Bool) : Fin k → Bool :=
  fun i => x (Fin.castLE h i)

/-- **PROVED.** Measurement ceiling for a coordinate cut. If `k < n`, no function of the
first `k` bits of an `n`-bit string returns the string. Premises: `k < n`; the state is a bit
string of length `n`; the record is its first `k` bits. The proof is the pigeonhole argument of
`record_not_invertible` on `2 ^ k < 2 ^ n`. The ceiling fails at `k = n`, where the cut is the
state. -/
theorem measurement_ceiling {n k : ℕ} (hk : k < n) :
    ¬ ∃ dec : (Fin k → Bool) → (Fin n → Bool), ∀ x, dec (bitCut hk.le x) = x := by
  apply record_not_invertible (blk := bitCut hk.le)
  have h1 : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  have h2 : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  rw [h1, h2]
  exact (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mpr hk

end ClassicalCut

/-! ### 4. Grain -/

/-- **PROVED.** A coarser grain sees no more energy. On a cyclic grid of `N` points, the energy
kept by the cutoff `K` is at most the energy kept by any larger cutoff `L`.
Premises: a finite cyclic grid with `N ≠ 0`; a field `f` on it; `K ≤ L`. This is
`LowPassEnergy.energy_monotone` in words. -/
theorem grain_monotone {N : ℕ} [NeZero N] (f : LowPassEnergy.Grid N) {K L : ℕ} (hKL : K ≤ L) :
    LowPassEnergy.energy K f ≤ LowPassEnergy.energy L f :=
  LowPassEnergy.energy_monotone f hKL

/-- **PROVED.** Grains compose. Applying a grain twice changes nothing: cutting a field to the
modes through `K` and cutting again gives the same field.
Premises: a finite cyclic grid with `N ≠ 0`; a field `f`; a cutoff `K`. This is
`LowPassEnergy.lowPass_idempotent` in words.

No beta function. The grain is a cutoff index, not a length scale. Nothing is differentiated
with respect to it.

**CONJECTURE.** This grain describes the running of couplings in the sense of Wilson (1971). -/
theorem grain_composes {N : ℕ} [NeZero N] (K : ℕ) (f : LowPassEnergy.Grid N) :
    LowPassEnergy.lowPass K (LowPassEnergy.lowPass K f) = LowPassEnergy.lowPass K f :=
  LowPassEnergy.lowPass_idempotent K f

/-- **PROVED.** A coarser grain after a finer one is the coarser grain, coefficient by
coefficient. Premises: a finite cyclic grid with `N ≠ 0`; a field `f`; cutoffs `K ≤ L`. -/
theorem grain_nests {N : ℕ} [NeZero N] {K L : ℕ} (hKL : K ≤ L) (f : LowPassEnergy.Grid N)
    (k : ZMod N) :
    ZMod.dft (LowPassEnergy.lowPass K (LowPassEnergy.lowPass L f)).ofLp k =
      (if LowPassEnergy.wavenumber k ≤ K then ZMod.dft f.ofLp k else 0) := by
  simp only [LowPassEnergy.dft_lowPass]
  split_ifs <;> first | rfl | omega

/-- **PROVED.** The same nesting for the retained energy: measuring the energy through a coarse
cutoff `K` after a fine cutoff `L` gives the energy through `K` alone.
Premises: as `grain_nests`. -/
theorem grain_nests_energy {N : ℕ} [NeZero N] {K L : ℕ} (hKL : K ≤ L) (f : LowPassEnergy.Grid N) :
    LowPassEnergy.energy K (LowPassEnergy.lowPass L f) = LowPassEnergy.energy K f := by
  rw [LowPassEnergy.energy_eq_sum, LowPassEnergy.energy_eq_sum]
  refine congrArg (fun s : ℝ => (N : ℝ)⁻¹ * s) (Finset.sum_congr rfl fun k hk => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  simp only [LowPassEnergy.dft_lowPass, hk.trans hKL, ite_true]

/-! ### 5. Two expansion rates -/

/-- **PROVED.** A faster expansion brings an earlier horizon exit. For a comoving worldline
that starts at `0 < r₀ < r_H`, a Hubble rate `H₂ > H₁ > 0` gives
`t_exit(H₂) < t_exit(H₁)`.
Premises: `0 < r₀ < r_H`; both rates positive, with `H₂` positive as an input the inequality
itself does not need; the de Sitter exit-time formula `Cosmology.horizonExitTime`,
`ln (r_H / r₀) / H`. Both rates are inputs; nothing derives them. -/
theorem faster_expansion_exits_earlier {r₀ rH H₁ H₂ : ℝ} (hr₀ : 0 < r₀) (hr₀H : r₀ < rH)
    (hH₁ : 0 < H₁) (_hH₂ : 0 < H₂) (hlt : H₁ < H₂) :
    Cosmology.horizonExitTime r₀ rH H₂ < Cosmology.horizonExitTime r₀ rH H₁ := by
  unfold Cosmology.horizonExitTime
  have hquot : 1 < rH / r₀ := (one_lt_div hr₀).mpr hr₀H
  exact div_lt_div_of_pos_left (Real.log_pos hquot) hH₁ (lt_of_lt_of_le hlt le_rfl)

/-- **PROVED.** Two different expansion rates give two different horizon exit times. If
`H₁ ≠ H₂`, both positive, and `0 < r₀ < r_H`, then `horizonExitTime r₀ r_H H₁` and
`horizonExitTime r₀ r_H H₂` differ.
Premises: `0 < r₀ < r_H`; `H₁ > 0` and `H₂ > 0` as inputs with `H₁ ≠ H₂`; the exit-time formula
of `Cosmology.horizonExitTime`. The horizon radius is held fixed.

No claim is made about the observed Hubble tension. That the local distance ladder and the
early-universe inference give two values of one rate is an observation this theorem does not
touch. -/
theorem two_rate_exit_times {r₀ rH H₁ H₂ : ℝ} (hr₀ : 0 < r₀) (hr₀H : r₀ < rH)
    (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hne : H₁ ≠ H₂) :
    Cosmology.horizonExitTime r₀ rH H₁ ≠ Cosmology.horizonExitTime r₀ rH H₂ := by
  intro heq
  by_cases hlt : H₁ < H₂
  · exact absurd heq.symm (ne_of_lt (faster_expansion_exits_earlier hr₀ hr₀H hH₁ hH₂ hlt))
  · have hgt : H₂ < H₁ := (hne.symm.le_iff_lt).mp (not_lt.mp hlt)
    exact absurd heq (ne_of_lt (faster_expansion_exits_earlier hr₀ hr₀H hH₂ hH₁ hgt))

end Unification.PhysicsSpine

#print axioms Unification.PhysicsSpine.vacuum_density_area_bound
#print axioms Unification.PhysicsSpine.volume_count_exceeds_area_budget
#print axioms Unification.PhysicsSpine.areaBitBudget_lt_planckCells
#print axioms Unification.PhysicsSpine.planck_grain_volume_filling_collides
#print axioms Unification.PhysicsSpine.volume_filling_collides_beyond_explicit_size
#print axioms Unification.PhysicsSpine.bhBits_eq_area_planckUnits
#print axioms Unification.PhysicsSpine.recordCap_eq_area_planckUnits
#print axioms Unification.PhysicsSpine.horizon_record_budget
#print axioms Unification.PhysicsSpine.condDist_prob
#print axioms Unification.PhysicsSpine.innerEntropy_eq_condDist
#print axioms Unification.PhysicsSpine.classical_cut
#print axioms Unification.PhysicsSpine.record_not_invertible
#print axioms Unification.PhysicsSpine.measurement_ceiling
#print axioms Unification.PhysicsSpine.grain_monotone
#print axioms Unification.PhysicsSpine.grain_composes
#print axioms Unification.PhysicsSpine.grain_nests
#print axioms Unification.PhysicsSpine.grain_nests_energy
#print axioms Unification.PhysicsSpine.faster_expansion_exits_earlier
#print axioms Unification.PhysicsSpine.two_rate_exit_times
#print axioms Unification.PhysicsSpine.oscillator_budget
#print axioms Unification.PhysicsSpine.oscillator_scale_bound
