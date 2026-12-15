import Unification.MeasuredSpacetime
import Unification.PolyaReturns

/-!
# The horizon ledger from records

`Unification.MeasuredSpacetime` proves that the canonical registration ledger
balancing at every point and null direction is equivalent to the field equation
(`einstein_iff_canonical_landauer_ledgers_balance`). This module states
hypotheses about *records* from which that ledger follows by proof, and records
which of them are equivalent to it.

## What is proved

A measurer fixes two quadratic forms on null vectors: the heat `δQ` (stress, by
`heat_flux`) and the area change `δA` (Ricci, by `raychaudhuri_area`). The
hypotheses below add record data per generator and relate it to each form
separately.

1. **Erasure records.** For each generator `k` an `Erasure` is a finite-memory
   thermodynamic process in the measurer's bath. Three separate statements:
   * `HeatIsErasureHeat`: the heat crossing the horizon is the heat of that process
     (mentions heat, not area);
   * `AreaLaw`: the entropy the process removes is `η · δA` (mentions area, not
     heat);
   * `NoExcess`: the process dissipates no more than `T ·` (entropy removed).
   `ledgerBalances_of_erasure` proves the ledger from the three. The inequality
   `T · (entropy removed) ≤ heat` is not assumed: it is `Erasure.landauer`, from
   the Second Law field of the process.
2. **No two of the three suffice.** `unbalanced_heat_and_noExcess`,
   `stressed_area_and_noExcess` and `stressed_heat_and_area` exhibit measurers
   where two statements hold and the ledger fails. `vacuum_records` shows the
   three can hold together.
3. **The conjunction is the ledger.** In the scalar record model (a signed real
   bit count per generator) `ledgerBalances_iff_exists_bits` and
   `einstein_iff_exists_bits` prove that the existence of a bit count that is both
   priced by the heat and laid on the area is *equivalent* to the ledger, hence to
   the field equation. Each half alone holds for every measurer
   (`exists_bitsPriced`, `exists_bitsOnArea`).
4. **One-directional reductions.**
   * `ledgerFloor_of_erasure`: heat identification and the area law as an
     inequality give the one-sided ledger `T η δA ≤ δQ` on every generator, by the
     Second Law.
   * `ledgerBalances_of_fan`: balance on the finite fan `e₀ ± eᵢ`,
     `5e₀ + 3eᵢ + 4eⱼ` gives balance on every null generator.
   * `ledgerBalances_of_floor_and_fan_closure`: the one-sided ledger together with
     one scalar inequality per point (total heat through the fan does not exceed
     its total price) gives the full ledger. This pair is again equivalent to the
     ledger (`ledgerBalances_iff_floor_and_fan_closure`): it is smaller, not
     logically weaker.
5. **Field level.** `ledgersBalance_of_records` and
   `ledgersBalance_of_secondLaw_and_fan_closure` produce exactly the proposition
   `∀ x, registrationLedger (ms.measurer x) (Chain.horizonRegistrar ms.toPencils x)`,
   and `einstein_of_records`, `einstein_of_secondLaw_and_fan_closure` the field
   equation. `three_dimensions_and_einstein_of_records` adds the weak-field orbit
   hypothesis of `PolyaReturns.ledger_maintenance_bounded_iff_d3_srw` and concludes
   three spatial dimensions together with the field equation, with no ledger
   hypothesis and no dimension hypothesis beyond `1 ≤ n`.

## What is not proved

* The converse of `ledgerBalances_of_erasure` for genuine processes (a balanced
  ledger yields erasure processes with prescribed heat and entropy drop) is not
  proved; the converse is proved only in the scalar bit model.
* Nothing here derives the area law or the absence of excess dissipation; they are
  hypotheses.
* Dimension `d ≥ 3` is a hypothesis of `einstein_of_records` and of the fan
  results.
* The premise structure of `Unification.Spine` is not changed here; these theorems
  produce the proposition its ledger field requires.

THESIS. Used as a premise, the balanced ledger is the field equation in another
notation. Any hypothesis that yields it has to connect the heat form to the area
form, so a record hypothesis is a factorisation of the field equation through a
record count rather than an independent source for it. What the factorisation
buys is that each factor relates the record to only one of heat and area, and
that one half of the balance is the Second Law. The measurer's horizon is the edge
of its record. Read that way, gravity is the statement that the records registered across a horizon are paid for at the
bath's price with nothing wasted, and that they sit on the horizon at a fixed
density. The Second Law supplies half of the balance for any record whatever; the
other half is local equilibrium, and one scalar per point is enough to state it.
-/

namespace Unification.LedgerFromRecords

open Matrix
open Unification.Jacobson
open Unification.MeasuredSpacetime

noncomputable section

/-! ### Erasure records -/

/-- A finite-memory thermodynamic process in a given bath: the record data attached
to one horizon generator. -/
structure Erasure (bath : Landauer.ThermalBath) where
  /-- Memory state space. -/
  Ω : Type
  /-- The memory is finite. -/
  [fintype : Fintype Ω]
  /-- The process, with its Second Law field. -/
  proc : Landauer.ThermodynamicProcess (Ω := Ω) bath

attribute [instance] Erasure.fintype

namespace Erasure

variable {bath : Landauer.ThermalBath}

/-- Heat the process delivers to the bath. -/
def heat (e : Erasure bath) : ℝ :=
  e.proc.heat

/-- Shannon entropy removed from the memory, initial minus final, in nats. -/
def entropyDrop (e : Erasure bath) : ℝ :=
  Landauer.shannonEntropy e.proc.initial - Landauer.shannonEntropy e.proc.final

/-- The heat is at least `kT` times the entropy removed. This is
`Landauer.heat_ge_of_second_law` applied to the process. -/
theorem landauer (e : Erasure bath) : bath.kT * e.entropyDrop ≤ e.heat :=
  Landauer.heat_ge_of_second_law e.proc

/-- A process that leaves a one-bit memory in a fixed state and delivers heat
`q ≥ 0` to the bath. -/
def wasteProcess (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    Landauer.ThermodynamicProcess (Ω := Bool) bath where
  initial := Landauer.ProbDist.pointMass false
  final := Landauer.ProbDist.pointMass false
  heat := q
  second_law :=
    Landauer.second_law_of_heat_ge_entropy_drop _ _ <| by
      rw [sub_self, mul_zero]
      exact hq

/-- The erasure record of `wasteProcess`: heat `q`, no entropy removed. -/
def waste (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) : Erasure bath where
  Ω := Bool
  proc := wasteProcess bath q hq

theorem waste_heat (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    (waste bath q hq).heat = q :=
  rfl

theorem waste_entropyDrop (bath : Landauer.ThermalBath) (q : ℝ) (hq : 0 ≤ q) :
    (waste bath q hq).entropyDrop = 0 := by
  unfold entropyDrop
  exact sub_self _

end Erasure

variable {d : ℕ}

/-- The heat crossing the horizon along each null generator is the heat of that
generator's erasure record. -/
def HeatIsErasureHeat (m : Measurer d) (rec : (Fin d → ℝ) → Erasure m.bath) : Prop :=
  ∀ k, IsNull k → m.deltaQ k = (rec k).heat

/-- The entropy removed by each generator's erasure record is `η · δA`. -/
def AreaLaw (m : Measurer d) (rec : (Fin d → ℝ) → Erasure m.bath) : Prop :=
  ∀ k, IsNull k → (rec k).entropyDrop = m.η * m.deltaA k

/-- Each erasure record delivers no more heat than the measurer's temperature times
the entropy it removes. -/
def NoExcess (m : Measurer d) (rec : (Fin d → ℝ) → Erasure m.bath) : Prop :=
  ∀ k, IsNull k → (rec k).heat ≤ m.temperature * (rec k).entropyDrop

/-- One-sided ledger: on every null generator the heat is at least `T η δA`. -/
def LedgerFloor (m : Measurer d) : Prop :=
  ∀ k, IsNull k → m.temperature * m.η * m.deltaA k ≤ m.deltaQ k

/-- If the horizon heat is the heat of an erasure record that removes at least
`η · δA` of entropy, then `T η δA ≤ δQ` on every null generator. The inequality
comes from the Second Law field of the record's process. -/
theorem ledgerFloor_of_erasure (m : Measurer d) (rec : (Fin d → ℝ) → Erasure m.bath)
    (hHeat : HeatIsErasureHeat m rec)
    (hArea : ∀ k, IsNull k → m.η * m.deltaA k ≤ (rec k).entropyDrop) :
    LedgerFloor m := by
  intro k hk
  have h1 := (rec k).landauer
  rw [bath_kT] at h1
  have h2 : m.temperature * (m.η * m.deltaA k) ≤ m.temperature * (rec k).entropyDrop :=
    mul_le_mul_of_nonneg_left (hArea k hk) (temperature_pos m).le
  have h3 : m.temperature * m.η * m.deltaA k = m.temperature * (m.η * m.deltaA k) :=
    mul_assoc _ _ _
  rw [h3, hHeat k hk]
  exact h2.trans h1

/-- **The ledger from erasure records.** If on every null generator the horizon
heat is the heat of an erasure record, that record removes entropy `η · δA`, and it
delivers no more than `T ·` (entropy removed), then `δQ = T η δA` on every null
generator. The reverse inequality `T ·` (entropy removed) `≤` heat is
`Erasure.landauer`. -/
theorem ledgerBalances_of_erasure (m : Measurer d) (rec : (Fin d → ℝ) → Erasure m.bath)
    (hHeat : HeatIsErasureHeat m rec) (hArea : AreaLaw m rec) (hNoExcess : NoExcess m rec) :
    LedgerBalances m := by
  intro k hk
  have hfloor := (rec k).landauer
  rw [bath_kT] at hfloor
  have hheat : (rec k).heat = m.temperature * (rec k).entropyDrop :=
    le_antisymm (hNoExcess k hk) hfloor
  rw [hHeat k hk, hheat, hArea k hk]
  ring

/-! ### No two of the three statements give the ledger -/

/-- The record that does nothing: no heat, no entropy removed. -/
def idleRecord (m : Measurer d) : (Fin d → ℝ) → Erasure m.bath :=
  fun _ => Erasure.waste m.bath 0 le_rfl

theorem idleRecord_heat (m : Measurer d) (k : Fin d → ℝ) : (idleRecord m k).heat = 0 :=
  rfl

theorem idleRecord_entropyDrop (m : Measurer d) (k : Fin d → ℝ) :
    (idleRecord m k).entropyDrop = 0 :=
  Erasure.waste_entropyDrop _ _ _

/-- The idle record has no excess dissipation, for any measurer. -/
theorem idleRecord_noExcess (m : Measurer d) : NoExcess m (idleRecord m) := by
  intro k _
  rw [idleRecord_heat, idleRecord_entropyDrop]
  exact (mul_zero _).ge

private theorem dot_self_nonneg (k : Fin d → ℝ) : 0 ≤ k ⬝ᵥ k :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (k i)

/-- The record that removes no entropy and delivers heat `k ⬝ᵥ k`. -/
def dissipativeRecord (m : Measurer d) : (Fin d → ℝ) → Erasure m.bath :=
  fun k => Erasure.waste m.bath (k ⬝ᵥ k) (dot_self_nonneg k)

theorem dissipativeRecord_heat (m : Measurer d) (k : Fin d → ℝ) :
    (dissipativeRecord m k).heat = k ⬝ᵥ k :=
  rfl

theorem dissipativeRecord_entropyDrop (m : Measurer d) (k : Fin d → ℝ) :
    (dissipativeRecord m k).entropyDrop = 0 :=
  Erasure.waste_entropyDrop _ _ _

/-- Measurer at `ℓ = c = ħ = η = pencil = 1` with stress `T = 1` and Ricci `R = 0`. -/
def stressedMeasurer : Measurer 3 :=
  quadraticMeasurer 3 1 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    1 0 Matrix.isSymm_one Matrix.isSymm_zero

theorem stressedMeasurer_deltaQ (k : Fin 3 → ℝ) (hk : IsNull k) :
    stressedMeasurer.deltaQ k = k ⬝ᵥ k := by
  rw [stressedMeasurer.heat_flux k hk, show stressedMeasurer.T = 1 from rfl, Matrix.one_mulVec,
    show stressedMeasurer.c = 1 from rfl, show stressedMeasurer.ℓ = 1 from rfl,
    show stressedMeasurer.pencil = 1 from rfl, div_one, one_mul, one_mul]

theorem stressedMeasurer_deltaA (k : Fin 3 → ℝ) (hk : IsNull k) :
    stressedMeasurer.deltaA k = 0 := by
  rw [stressedMeasurer.raychaudhuri_area k hk, show stressedMeasurer.R = 0 from rfl,
    Matrix.zero_mulVec, dotProduct_zero, mul_zero]

/-- The ledger of `stressedMeasurer` does not balance: heat is positive on a null
generator and the area change is zero. -/
theorem stressedMeasurer_ledger_fails : ¬ LedgerBalances stressedMeasurer := by
  intro hbal
  have hd : 3 ≤ 3 := by decide
  let i1 : Fin 3 := ⟨1, by decide⟩
  have hi1 : i1.val ≠ 0 := by decide
  have hnull : IsNull ((1 : ℝ) • basisVec (⟨0, by omega⟩ : Fin 3) + (1 : ℝ) • basisVec i1) :=
    isNull_time_add_space hd i1 hi1 1 (by norm_num)
  have h := hbal _ hnull
  rw [stressedMeasurer_deltaQ _ hnull, stressedMeasurer_deltaA _ hnull, mul_zero] at h
  exact (dotProduct_pos_of_isNull hnull).ne' h

theorem unbalancedMeasurer_deltaQ (k : Fin 3 → ℝ) (hk : IsNull k) :
    unbalancedMeasurer.deltaQ k = 0 := by
  rw [unbalancedMeasurer.heat_flux k hk, show unbalancedMeasurer.T = 0 from rfl,
    Matrix.zero_mulVec, dotProduct_zero, mul_zero]

/-- **Heat identification and no excess, without the area law.** On
`unbalancedMeasurer` the idle record carries the horizon heat and has no excess
dissipation, and the ledger fails. -/
theorem unbalanced_heat_and_noExcess :
    HeatIsErasureHeat unbalancedMeasurer (idleRecord unbalancedMeasurer) ∧
      NoExcess unbalancedMeasurer (idleRecord unbalancedMeasurer) ∧
      ¬ LedgerBalances unbalancedMeasurer := by
  refine ⟨fun k hk => ?_, idleRecord_noExcess _, unbalancedMeasurer_ledger_fails⟩
  rw [idleRecord_heat]
  exact unbalancedMeasurer_deltaQ k hk

/-- **Area law and no excess, without heat identification.** On `stressedMeasurer`
the idle record satisfies the area law and has no excess dissipation, and the
ledger fails. -/
theorem stressed_area_and_noExcess :
    AreaLaw stressedMeasurer (idleRecord stressedMeasurer) ∧
      NoExcess stressedMeasurer (idleRecord stressedMeasurer) ∧
      ¬ LedgerBalances stressedMeasurer := by
  refine ⟨fun k hk => ?_, idleRecord_noExcess _, stressedMeasurer_ledger_fails⟩
  rw [idleRecord_entropyDrop, stressedMeasurer_deltaA k hk]
  exact (mul_zero _).symm

/-- **Heat identification and area law, with excess dissipation.** On
`stressedMeasurer` the dissipative record carries the horizon heat and satisfies the
area law, and the ledger fails. -/
theorem stressed_heat_and_area :
    HeatIsErasureHeat stressedMeasurer (dissipativeRecord stressedMeasurer) ∧
      AreaLaw stressedMeasurer (dissipativeRecord stressedMeasurer) ∧
      ¬ LedgerBalances stressedMeasurer := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, stressedMeasurer_ledger_fails⟩
  · rw [dissipativeRecord_heat]
    exact stressedMeasurer_deltaQ k hk
  · rw [dissipativeRecord_entropyDrop, stressedMeasurer_deltaA k hk]
    exact (mul_zero _).symm

/-- **The three statements are jointly satisfiable.** On `vacuumMeasurer` the idle
record satisfies heat identification, the area law and no excess. -/
theorem vacuum_records :
    HeatIsErasureHeat vacuumMeasurer (idleRecord vacuumMeasurer) ∧
      AreaLaw vacuumMeasurer (idleRecord vacuumMeasurer) ∧
      NoExcess vacuumMeasurer (idleRecord vacuumMeasurer) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, idleRecord_noExcess _⟩
  · have h0 : vacuumMeasurer.deltaQ k = 0 := by
      rw [vacuumMeasurer.heat_flux k hk, show vacuumMeasurer.T = 0 from rfl,
        Matrix.zero_mulVec, dotProduct_zero, mul_zero]
    rw [idleRecord_heat]
    exact h0
  · have h0 : vacuumMeasurer.deltaA k = 0 := by
      rw [vacuumMeasurer.raychaudhuri_area k hk, show vacuumMeasurer.R = 0 from rfl,
        Matrix.zero_mulVec, dotProduct_zero, mul_zero]
    rw [idleRecord_entropyDrop, h0]
    exact (mul_zero _).symm

/-! ### The scalar record model: the conjunction is the ledger -/

/-- A signed bit count per generator is priced by the heat: the horizon heat is the
count times `T ln 2`. -/
def BitsPriced (m : Measurer d) (bits : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ k, IsNull k → m.deltaQ k = bits k * (m.temperature * Real.log 2)

/-- A signed bit count per generator lies on the area: it equals
`(η / ln 2) · δA`. -/
def BitsOnArea (m : Measurer d) (bits : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ k, IsNull k → bits k = m.recordBits k

/-- The area bit count times `T ln 2` is `T η δA`. -/
theorem recordBits_price (m : Measurer d) (k : Fin d → ℝ) :
    m.recordBits k * (m.temperature * Real.log 2) = m.temperature * m.η * m.deltaA k := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold Measurer.recordBits
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hlog]
  ring

/-- **The record hypothesis is equivalent to the ledger.** The ledger balances if
and only if some signed bit count is both priced by the heat and laid on the area.
Each half alone is satisfiable for every measurer (`exists_bitsPriced`,
`exists_bitsOnArea`). -/
theorem ledgerBalances_iff_exists_bits (m : Measurer d) :
    LedgerBalances m ↔ ∃ bits : (Fin d → ℝ) → ℝ, BitsPriced m bits ∧ BitsOnArea m bits := by
  constructor
  · intro h
    refine ⟨m.recordBits, fun k hk => ?_, fun _ _ => rfl⟩
    rw [recordBits_price]
    exact h k hk
  · rintro ⟨bits, hP, hA⟩ k hk
    rw [hP k hk, hA k hk]
    exact recordBits_price m k

/-- Every measurer has a bit count priced by its heat. -/
theorem exists_bitsPriced (m : Measurer d) : ∃ bits : (Fin d → ℝ) → ℝ, BitsPriced m bits := by
  have hpos : 0 < m.temperature * Real.log 2 :=
    mul_pos (temperature_pos m) (Real.log_pos one_lt_two)
  exact ⟨fun k => m.deltaQ k / (m.temperature * Real.log 2),
    fun k _ => (div_mul_cancel₀ _ hpos.ne').symm⟩

/-- Every measurer has a bit count laid on its area. -/
theorem exists_bitsOnArea (m : Measurer d) : ∃ bits : (Fin d → ℝ) → ℝ, BitsOnArea m bits :=
  ⟨m.recordBits, fun _ _ => rfl⟩

/-! ### A finite fan of generators suffices -/

/-- The fan of null generators `e₀ + eᵢ`, `e₀ - eᵢ` (`i` spatial) and
`5e₀ + 3eᵢ + 4eⱼ` (`i ≠ j` spatial). -/
inductive InFan {d : ℕ} (hd : 3 ≤ d) : (Fin d → ℝ) → Prop
  | plus (i : Fin d) (hi : i.val ≠ 0) :
      InFan hd ((1 : ℝ) • basisVec ⟨0, by omega⟩ + (1 : ℝ) • basisVec i)
  | minus (i : Fin d) (hi : i.val ≠ 0) :
      InFan hd ((1 : ℝ) • basisVec ⟨0, by omega⟩ + (-1 : ℝ) • basisVec i)
  | pyth (i j : Fin d) (hi : i.val ≠ 0) (hj : j.val ≠ 0) (hij : i ≠ j) :
      InFan hd ((5 : ℝ) • basisVec ⟨0, by omega⟩ + (3 : ℝ) • basisVec i + (4 : ℝ) • basisVec j)

/-- Every fan generator is null. -/
theorem inFan_isNull (hd : 3 ≤ d) {k : Fin d → ℝ} (h : InFan hd k) : IsNull k := by
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hi, hj, hij⟩
  · exact isNull_time_add_space hd i hi 1 (by norm_num)
  · exact isNull_time_add_space hd i hi (-1) (by norm_num)
  · exact isNull_pythagorean hd i j hi hj hij

/-- The fan is a finite set. -/
theorem fan_finite (hd : 3 ≤ d) : {k : Fin d → ℝ | InFan hd k}.Finite := by
  have h1 := Set.finite_range (fun i : Fin d =>
    (1 : ℝ) • basisVec (⟨0, by omega⟩ : Fin d) + (1 : ℝ) • basisVec i)
  have h2 := Set.finite_range (fun i : Fin d =>
    (1 : ℝ) • basisVec (⟨0, by omega⟩ : Fin d) + (-1 : ℝ) • basisVec i)
  have h3 := Set.finite_range (fun p : Fin d × Fin d =>
    (5 : ℝ) • basisVec (⟨0, by omega⟩ : Fin d) + (3 : ℝ) • basisVec p.1 +
      (4 : ℝ) • basisVec p.2)
  refine ((h1.union h2).union h3).subset ?_
  intro k hk
  have hk' : InFan hd k := hk
  rcases hk' with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, j, hi, hj, hij⟩
  · exact Or.inl (Or.inl ⟨i, rfl⟩)
  · exact Or.inl (Or.inr ⟨i, rfl⟩)
  · exact Or.inr ⟨(i, j), rfl⟩

/-- The fan as a finite set of vectors. -/
def fan (hd : 3 ≤ d) : Finset (Fin d → ℝ) :=
  (fan_finite hd).toFinset

theorem mem_fan (hd : 3 ≤ d) (k : Fin d → ℝ) : k ∈ fan hd ↔ InFan hd k :=
  (fan_finite hd).mem_toFinset

/-- In dimension `d ≥ 3`, a symmetric matrix whose quadratic form vanishes on the
fan is a scalar multiple of the Minkowski matrix. -/
theorem symm_eq_smul_minkowski_of_fan_vanish (hd : 3 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hSymm : A.IsSymm)
    (hFan : ∀ k : Fin d → ℝ, InFan hd k → k ⬝ᵥ (A *ᵥ k) = 0) :
    ∃ f : ℝ, A = f • minkowskiMatrix d := by
  let z : Fin d := ⟨0, by omega⟩
  have hdiag_and_tz : ∀ i : Fin d, i.val ≠ 0 → A i i = -A z z ∧ A z i = 0 := by
    intro i hi
    have hpos := hFan _ (InFan.plus i hi)
    have hneg := hFan _ (InFan.minus i hi)
    rw [symm_quad_two hSymm 1 1 z i] at hpos
    rw [symm_quad_two hSymm 1 (-1) z i] at hneg
    constructor <;> linarith
  have hspatial_off : ∀ i j : Fin d, i.val ≠ 0 → j.val ≠ 0 → i ≠ j → A i j = 0 := by
    intro i j hi hj hij
    have hpyth := hFan _ (InFan.pyth i j hi hj hij)
    rw [symm_quad_three hSymm 5 3 4 z i j] at hpyth
    obtain ⟨hii, hzi⟩ := hdiag_and_tz i hi
    obtain ⟨hjj, hzj⟩ := hdiag_and_tz j hj
    linarith
  refine ⟨-A z z, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, minkowskiMatrix]
  by_cases hi : i.val = 0
  · have hiz : i = z := Fin.ext hi
    subst hiz
    by_cases hj : j.val = 0
    · have hjz : j = z := Fin.ext hj
      subst hjz
      simp [z]
    · have hne : z ≠ j := fun h => hj (congrArg Fin.val h.symm)
      rw [Matrix.diagonal_apply_ne _ hne, mul_zero]
      exact (hdiag_and_tz j hj).2
  · by_cases hj : j.val = 0
    · have hjz : j = z := Fin.ext hj
      subst hjz
      have hne : i ≠ z := fun h => hi (congrArg Fin.val h)
      rw [Matrix.diagonal_apply_ne _ hne, mul_zero]
      have hsym : A i z = A z i := congrFun (congrFun hSymm.eq z) i
      rw [hsym]
      exact (hdiag_and_tz i hi).2
    · by_cases hij : i = j
      · subst hij
        simp [hi, (hdiag_and_tz i hi).1]
      · rw [Matrix.diagonal_apply_ne _ hij, mul_zero]
        exact hspatial_off i j hi hj hij

/-- In dimension `d ≥ 3`, a symmetric quadratic form that vanishes on the fan
vanishes on every null vector. -/
theorem null_quad_eq_zero_of_fan (hd : 3 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hSymm : A.IsSymm)
    (hFan : ∀ k : Fin d → ℝ, InFan hd k → k ⬝ᵥ (A *ᵥ k) = 0) :
    ∀ k : Fin d → ℝ, IsNull k → k ⬝ᵥ (A *ᵥ k) = 0 := by
  obtain ⟨f, hf⟩ := symm_eq_smul_minkowski_of_fan_vanish hd A hSymm hFan
  intro k hk
  have hk0 : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  rw [hf, Matrix.smul_mulVec, dotProduct_smul, hk0, smul_zero]

/-- **Balance on the fan gives balance on every null generator.** In dimension
`d ≥ 3`, if `δQ = T η δA` on the fan then the ledger balances. -/
theorem ledgerBalances_of_fan (hd : 3 ≤ d) (m : Measurer d)
    (hFan : ∀ k, InFan hd k → m.deltaQ k = m.temperature * m.η * m.deltaA k) :
    LedgerBalances m := by
  have hSymm : ((m.c / m.ℓ * m.pencil) • m.T -
      (m.temperature * m.η * m.pencil) • m.R).IsSymm :=
    (m.T_symm.smul _).sub (m.R_symm.smul _)
  have hquad : ∀ k : Fin d → ℝ,
      k ⬝ᵥ (((m.c / m.ℓ * m.pencil) • m.T - (m.temperature * m.η * m.pencil) • m.R) *ᵥ k) =
        (m.c / m.ℓ * m.pencil) * (k ⬝ᵥ (m.T *ᵥ k)) -
          (m.temperature * m.η * m.pencil) * (k ⬝ᵥ (m.R *ᵥ k)) := by
    intro k
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hnull := null_quad_eq_zero_of_fan hd _ hSymm (fun k hk => by
    have h1 := m.heat_flux k (inFan_isNull hd hk)
    have h2 := m.raychaudhuri_area k (inFan_isNull hd hk)
    have h3 := hFan k hk
    rw [h1, h2] at h3
    rw [hquad k]
    linear_combination h3)
  intro k hk
  have h0 := hnull k hk
  rw [hquad k] at h0
  rw [m.heat_flux k hk, m.raychaudhuri_area k hk]
  linear_combination h0

/-- **One-sided ledger plus one scalar per point.** In dimension `d ≥ 3`, if
`T η δA ≤ δQ` on every null generator and the total of `δQ - T η δA` over the fan
is at most zero, then the ledger balances. -/
theorem ledgerBalances_of_floor_and_fan_closure (hd : 3 ≤ d) (m : Measurer d)
    (hFloor : LedgerFloor m)
    (hClose : ∑ k ∈ fan hd, (m.deltaQ k - m.temperature * m.η * m.deltaA k) ≤ 0) :
    LedgerBalances m := by
  have hnn : ∀ k ∈ fan hd, 0 ≤ m.deltaQ k - m.temperature * m.η * m.deltaA k := by
    intro k hk
    have h := hFloor k (inFan_isNull hd ((mem_fan hd k).mp hk))
    linarith
  have hsum : ∑ k ∈ fan hd, (m.deltaQ k - m.temperature * m.η * m.deltaA k) = 0 :=
    le_antisymm hClose (Finset.sum_nonneg hnn)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
  refine ledgerBalances_of_fan hd m (fun k hk => ?_)
  have h := hz k ((mem_fan hd k).mpr hk)
  linarith

/-- The ledger balances if and only if the one-sided ledger holds and the fan total
of `δQ - T η δA` is at most zero (`d ≥ 3`). -/
theorem ledgerBalances_iff_floor_and_fan_closure (hd : 3 ≤ d) (m : Measurer d) :
    LedgerBalances m ↔
      LedgerFloor m ∧
        ∑ k ∈ fan hd, (m.deltaQ k - m.temperature * m.η * m.deltaA k) ≤ 0 := by
  constructor
  · intro h
    refine ⟨fun k hk => (h k hk).ge, le_of_eq (Finset.sum_eq_zero fun k hk => ?_)⟩
    rw [h k (inFan_isNull hd ((mem_fan hd k).mp hk))]
    exact sub_self _
  · rintro ⟨hFloor, hClose⟩
    exact ledgerBalances_of_floor_and_fan_closure hd m hFloor hClose

/-- **The ledger from the Second Law and one scalar per point.** In dimension
`d ≥ 3`, if the horizon heat on every null generator is the heat of an erasure
record removing at least `η · δA` of entropy, and the fan total of `δQ - T η δA` is
at most zero, then the ledger balances. No per-generator bound on dissipation is
assumed. -/
theorem ledgerBalances_of_erasure_and_fan_closure (hd : 3 ≤ d) (m : Measurer d)
    (rec : (Fin d → ℝ) → Erasure m.bath)
    (hHeat : HeatIsErasureHeat m rec)
    (hArea : ∀ k, IsNull k → m.η * m.deltaA k ≤ (rec k).entropyDrop)
    (hClose : ∑ k ∈ fan hd, (m.deltaQ k - m.temperature * m.η * m.deltaA k) ≤ 0) :
    LedgerBalances m :=
  ledgerBalances_of_floor_and_fan_closure hd m (ledgerFloor_of_erasure m rec hHeat hArea) hClose

/-! ### Field level: the spine's ledger proposition and the field equation -/

variable {M : Type*} {s : Geometry.Region M d}

/-- The canonical horizon registrar runs at the measurer's temperature. -/
theorem horizonRegistrar_kT_eq (ms : MeasurerField s) (x : M) :
    (Chain.horizonRegistrar ms.toPencils x).kT = (ms.measurer x).temperature := by
  rw [Chain.horizonRegistrar_kT, Chain.horizonBath_kT, ms.measurer_temperature_eq_TU x]

/-- The canonical registration ledger at `x` is the Clausius ledger of the measurer
at `x`. -/
theorem canonical_registrationLedger_iff (ms : MeasurerField s) (x : M) :
    registrationLedger (ms.measurer x) (Chain.horizonRegistrar ms.toPencils x) ↔
      LedgerBalances (ms.measurer x) :=
  registrationLedger_iff_ledger _ _ (horizonRegistrar_kT_eq ms x)

/-- Erasure records over a field of measurers: at each point and generator an
erasure process in that measurer's bath, whose heat is the horizon heat, whose
entropy drop is `η · δA`, and which has no excess dissipation. No field relates
stress to curvature. -/
structure HorizonRecords (ms : MeasurerField s) where
  /-- The erasure record at each point and generator. -/
  erasure : ∀ x, (Fin d → ℝ) → Erasure (ms.measurer x).bath
  /-- Horizon heat is the heat of the record. -/
  heat_is_erasure_heat : ∀ x, HeatIsErasureHeat (ms.measurer x) (erasure x)
  /-- The record removes entropy `η · δA`. -/
  area_law : ∀ x, AreaLaw (ms.measurer x) (erasure x)
  /-- The record has no excess dissipation. -/
  no_excess : ∀ x, NoExcess (ms.measurer x) (erasure x)

/-- **Constructor for the spine's ledger premise.** Erasure records over a field of
measurers give the canonical registration ledger at every point. The conclusion is
the proposition required by the `ledgersBalance` field of `Spine.SpinePremises`. -/
theorem ledgersBalance_of_records (ms : MeasurerField s) (H : HorizonRecords ms) :
    ∀ x, registrationLedger (ms.measurer x) (Chain.horizonRegistrar ms.toPencils x) :=
  fun x => (canonical_registrationLedger_iff ms x).mpr
    (ledgerBalances_of_erasure (ms.measurer x) (H.erasure x)
      (H.heat_is_erasure_heat x) (H.area_law x) (H.no_excess x))

/-- **Field equation from erasure records.** Over a region of dimension `d ≥ 3`,
erasure records over a field of measurers give a constant `Λ` with
`R - ½ (tr_G R) G + Λ G = 8π G_N T`, `G_N = 1/(4 ħ η)`. -/
theorem einstein_of_records (hd : 3 ≤ d) (s : Geometry.Region M d) (ms : MeasurerField s)
    (H : HorizonRecords ms) :
    ∃ Λ : ℝ, ∀ x : M,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x :=
  (einstein_iff_canonical_landauer_ledgers_balance hd s ms).mp (ledgersBalance_of_records ms H)

/-- **Second-Law constructor for the spine's ledger premise.** Over a region of
dimension `d ≥ 3`: if at every point the horizon heat on each null generator is
the heat of an erasure record removing at least `η · δA` of entropy, and at every
point the fan total of `δQ - T η δA` is at most zero, then the canonical
registration ledger balances at every point. -/
theorem ledgersBalance_of_secondLaw_and_fan_closure (hd : 3 ≤ d) (ms : MeasurerField s)
    (rec : ∀ x, (Fin d → ℝ) → Erasure (ms.measurer x).bath)
    (hHeat : ∀ x, HeatIsErasureHeat (ms.measurer x) (rec x))
    (hArea : ∀ x k, IsNull k →
      (ms.measurer x).η * (ms.measurer x).deltaA k ≤ (rec x k).entropyDrop)
    (hClose : ∀ x, ∑ k ∈ fan hd, ((ms.measurer x).deltaQ k -
      (ms.measurer x).temperature * (ms.measurer x).η * (ms.measurer x).deltaA k) ≤ 0) :
    ∀ x, registrationLedger (ms.measurer x) (Chain.horizonRegistrar ms.toPencils x) :=
  fun x => (canonical_registrationLedger_iff ms x).mpr
    (ledgerBalances_of_erasure_and_fan_closure hd (ms.measurer x) (rec x)
      (hHeat x) (hArea x) (hClose x))

/-- **Field equation from the Second Law and one scalar per point.** Under the
hypotheses of `ledgersBalance_of_secondLaw_and_fan_closure` there is a constant `Λ`
with `R - ½ (tr_G R) G + Λ G = 8π G_N T`, `G_N = 1/(4 ħ η)`. -/
theorem einstein_of_secondLaw_and_fan_closure (hd : 3 ≤ d) (s : Geometry.Region M d)
    (ms : MeasurerField s)
    (rec : ∀ x, (Fin d → ℝ) → Erasure (ms.measurer x).bath)
    (hHeat : ∀ x, HeatIsErasureHeat (ms.measurer x) (rec x))
    (hArea : ∀ x k, IsNull k →
      (ms.measurer x).η * (ms.measurer x).deltaA k ≤ (rec x k).entropyDrop)
    (hClose : ∀ x, ∑ k ∈ fan hd, ((ms.measurer x).deltaQ k -
      (ms.measurer x).temperature * (ms.measurer x).η * (ms.measurer x).deltaA k) ≤ 0) :
    ∃ Λ : ℝ, ∀ x : M,
      s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d =
        (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x :=
  (einstein_iff_canonical_landauer_ledgers_balance hd s ms).mp
    (ledgersBalance_of_secondLaw_and_fan_closure hd ms rec hHeat hArea hClose)

/-- **The scalar record hypothesis is equivalent to the spine's ledger premise.**
The canonical registration ledger balances at every point if and only if there is a
signed bit count at every point and generator that is priced by the heat and laid
on the area. -/
theorem ledgersBalance_iff_exists_bits (ms : MeasurerField s) :
    (∀ x, registrationLedger (ms.measurer x) (Chain.horizonRegistrar ms.toPencils x)) ↔
      ∃ bits : M → (Fin d → ℝ) → ℝ,
        (∀ x, BitsPriced (ms.measurer x) (bits x)) ∧
          (∀ x, BitsOnArea (ms.measurer x) (bits x)) := by
  constructor
  · intro h
    refine ⟨fun x => (ms.measurer x).recordBits, fun x k hk => ?_, fun _ _ _ => rfl⟩
    rw [recordBits_price]
    exact (canonical_registrationLedger_iff ms x).mp (h x) k hk
  · rintro ⟨bits, hP, hA⟩ x
    exact (canonical_registrationLedger_iff ms x).mpr
      ((ledgerBalances_iff_exists_bits (ms.measurer x)).mpr ⟨bits x, hP x, hA x⟩)

/-- **The scalar record hypothesis is equivalent to the field equation.** Over a
region of dimension `d ≥ 3`, a signed bit count priced by the heat and laid on the
area exists if and only if there is a constant `Λ` with
`R - ½ (tr_G R) G + Λ G = 8π G_N T`, `G_N = 1/(4 ħ η)`. -/
theorem einstein_iff_exists_bits (hd : 3 ≤ d) (s : Geometry.Region M d)
    (ms : MeasurerField s) :
    (∃ bits : M → (Fin d → ℝ) → ℝ,
        (∀ x, BitsPriced (ms.measurer x) (bits x)) ∧
          (∀ x, BitsOnArea (ms.measurer x) (bits x))) ↔
      ∃ Λ : ℝ, ∀ x : M,
        s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d =
          (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x :=
  (ledgersBalance_iff_exists_bits ms).symm.trans
    (einstein_iff_canonical_landauer_ledgers_balance hd s ms)

/-- **Three spatial dimensions and the field equation from erasure records.** Over
a region of dimension `n + 1` with `1 ≤ n`, given erasure records over a field of
measurers, a weak-field limit, and a circular equilibrium of the effective
potential at which simple-random-walk record-maintenance heat is bounded, the
spatial dimension is `n = 3` and there is a constant `Λ` with
`R - ½ (tr_G R) G + Λ G = 8π G_N T`, `G_N = 1/(4 ħ η)`. The balanced ledger used by
`PolyaReturns.ledger_maintenance_bounded_iff_d3_srw` is supplied by
`ledgersBalance_of_records`. -/
theorem three_dimensions_and_einstein_of_records {X : Type*} {n : ℕ} (hn : 1 ≤ n)
    (bath : Landauer.ThermalBath) (hOv : RecordMaintenanceCost.CleanOverwriteHypothesis bath)
    {L mass δ₀ Δv ε dt : ℝ}
    (hL : 0 < L) (hmass : 0 < mass)
    (hδ₀ : 0 < δ₀) (hΔv : 0 < Δv) (hε : 0 < ε) (hdt : 0 < dt)
    (s : Geometry.Region X (n + 1)) (ms : MeasurerField s) (H : HorizonRecords ms)
    (wf : LedgerOrbit.WeakFieldLimit n s ms)
    (hOrbit : ∃ r₀ : ℝ, 0 < r₀ ∧
      deriv (LedgerOrbit.effectivePotential L wf.potential) r₀ = 0 ∧
      BddAbove (Set.range (RecordMaintenanceCost.maintenanceHeat bath
        (PolyaReturns.srwReturnProb n) hOv.bitsPerRewrite r₀
        (deriv (deriv (LedgerOrbit.effectivePotential L wf.potential)) r₀)
        mass δ₀ Δv ε dt))) :
    n = 3 ∧
      ∃ Λ : ℝ, ∀ x : X,
        s.R x - ((1 / 2 : ℝ) * minkowskiTrace (s.R x)) • minkowskiMatrix (n + 1) +
          Λ • minkowskiMatrix (n + 1) =
          (8 * Real.pi * newtonG ms.ħ ms.η) • s.T x := by
  have hn3 : n = 3 :=
    (PolyaReturns.ledger_maintenance_bounded_iff_d3_srw hn bath hOv hL hmass hδ₀ hΔv hε hdt
      s ms (Chain.horizonRegistrar ms.toPencils) (horizonRegistrar_kT_eq ms)
      (ledgersBalance_of_records ms H) wf).mp hOrbit
  exact ⟨hn3, einstein_of_records (by omega) s ms H⟩

end

end Unification.LedgerFromRecords
