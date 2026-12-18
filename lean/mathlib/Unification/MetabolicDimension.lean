import Unification.PhysicalMatMulFloor
import Unification.OmegaUpper
import Unification.SlowCombinations

/-!
# Metabolic Rate Bounds Represented Dimension

One Landauer is `k_B T ln 2` of heat: the least heat delivered to a bath at temperature `T`
when one unpredictable bit is written and reset. This module counts Landauers per commit for
three ways of holding and pushing forward a state, and compares them.

## Plain statements

* **One dimension.** A fully synchronized system with a single cell that commits one bit per
  tick at rate `f` for a time `t`, returning its cell to blank each tick, delivers at least
  `f * t * k_B T ln 2` of heat: one Landauer per commit (`one_dimensional_floor`).
* **Deterministic bits.** A state held as `D` deterministic bits, all refreshed in one commit,
  costs at least `D * k_B T ln 2` per commit (`deterministic_bit_floor`). With a heat budget
  `Q` per commit, `D ≤ Q / (k_B T ln 2)`: the bound is linear in the budget
  (`deterministic_bits_le`).
* **Matrix representation.** A state held as an `n × n` matrix has `D = n ^ 2` coordinates and
  one commit pushes it forward by a matrix product. Under the library's recorded-process
  hypotheses the product costs at least `(1/2) * k_B T ln 2 * n ^ (9/4)`, which is
  `(1/2) * k_B T ln 2 * D ^ (9/8)` (`matrix_commit_floor_dimension`). With budget `Q` per
  commit, `n ≤ (2 Q / (k_B T ln 2)) ^ (4/9)` and `D ≤ (2 Q / (k_B T ln 2)) ^ (8/9)`
  (`matrix_side_le`, `represented_dimension_le`); with metabolic power `P` and commit rate
  `f` the budget is `Q = P / f` (`represented_dimension_le_power`).
* **Gate by gate.** Evaluating the same product with `n ^ 3` scalar multiplications, each one
  recorded, costs at least `n ^ 3 * k_B T ln 2 = D ^ (3/2) * k_B T ln 2`
  (`gate_by_gate_floor`). The ratio of this cost to the nine-fourths floor is exactly
  `2 * n ^ (3/4)`, which tends to infinity (`gate_cost_over_floor`).
* **Per coordinate.** The floor per represented coordinate is
  `(1/2) * k_B T ln 2 * n ^ (1/4) = (1/2) * k_B T ln 2 * D ^ (1/8)`: strictly increasing and
  unbounded, but slowly (`per_coordinate_floor`).
* **Same budget, two routes.** With budget `Q` per commit the gate-by-gate cost model affords
  matrix side exactly up to `(Q / (k_B T ln 2)) ^ (1/3)`, while the floor leaves room for a
  side up to `(2 Q / (k_B T ln 2)) ^ (4/9)`. The second exceeds the first exactly when
  `Q > k_B T ln 2 / 16`, in particular whenever the budget is at least one Landauer
  (`high_dimension_supports_more`, `gate_side_lt_floor_side_of_le`).
* **Exponent window.** The library proves `2 ≤ ω ≤ 9/4` for its matrix-multiplication
  exponent over the reals (`matrix_exponent_window`); the matching rank lower bound
  `n ^ (9/4) ≤ rank` is the named hypothesis `rankLower` carried by every floor statement here.

THESIS: a cell's metabolic rate bounds the dimension of what it can represent and push forward
per commit. Held as deterministic bits the bound is linear: dimension at most the number of
Landauers per commit. Held as a matrix representation the bound is the `8/9` power of the
number of Landauers per commit (equivalently, heat per commit grows as the `9/8` power of the
represented dimension at a fixed commit rate), and the gap to gate-by-gate evaluation of the
same push grows as `n ^ (3/4)`.

## The extent an organism manages

An organism is coupled to `m` surrounding regions by noisy links (`Interconnect`). Region `k`
has dynamics of dimension `dim k`; its link delivers `capacity k` coordinates per commit, with
`0 ≤ capacity k ≤ dim k`. The tracked dimension is `∑ k, capacity k`.

* An internal matrix representation that holds everything delivered costs at least
  `(1/2) * k_B T ln 2 * (∑ k, capacity k) ^ (9/8)` per commit (`lightCone_heat_floor`).
* With budget `Q` per commit and every link delivering at least `c₀ > 0` coordinates, the
  number of regions is at most `(2 Q / (k_B T ln 2)) ^ (8/9) / c₀` (`lightCone_regions_le`).
* Lowering every link capacity lowers both the tracked dimension and the floor
  (`noisier_links_cheaper_but_narrower`).
* `matrixEquivalentPower bath f D = f * (1/2) * k_B T ln 2 * D ^ (9/8)` is what `D`
  coordinates would cost as matrix mathematics pushed forward `f` times per unit time at the
  floor. It is a lower bound on the power of a recorded matrix process
  (`matrixEquivalentPower_le_power`), strictly increasing in `D` and in `f`, and it inverts:
  `D = (2 P / (f * k_B T ln 2)) ^ (8/9)` (`metabolic_estimate`).
* Ahead in time: `N` internal oscillatory coordinates with frequencies in `[0, F]` carry a
  collective phase that stays within one turn of its start up to time `(2 ^ N - 1) / (N * F)`
  (`slow_phase_horizon`, from `SlowCombinations.exists_slow_collective_phase`).
  `lightCone_extent` states the bound on regions and this horizon together.

THESIS: the region an organism manages is set by its links to the surrounding
high-dimensional dynamics. That dynamics is not directly measurable, but its matrix-equivalent
power is a computable lower estimate of the metabolic rate needed to sustain a representation
of what the links deliver.

## What is and is not shown

* In `lightCone_extent` the two clauses are independent: the only relation used between the
  number `N` of oscillatory coordinates and the represented dimension is `N ≤ n ^ 2`. The
  horizon clause is a statement about free oscillator phases and carries no heat hypothesis.
* `Interconnect` records link capacities as given numbers; no channel model or noise law is
  derived here, and the matrix-equivalent power is an estimate under the floor's hypotheses,
  not a measured metabolic rate.

* The nine-fourths floor is derived from `PhysicalMatMulFloor.recorded_smooth_matmul_heat_floor`
  and keeps all of its hypotheses explicit: the rank lower bound `rankLower`, a jet circuit
  computing the product, a distinct fresh record for each nonlinear interaction on a steady
  finite-memory registrar, and uniform binary cell resets. It is a lower bound under those
  hypotheses. Nothing here says that any cell, or any device, attains it.
* The library also proves that a reversible evaluation with blank reuse falls below the same
  floor for large `n` (`PhysicalMatMulFloor.reversible_matmul_beats_nine_fourths`), so the
  recording hypothesis is load-bearing and the floor does not apply to such processes.
* The side `(2 Q / (k_B T ln 2)) ^ (4/9)` is a ceiling that the floor does not exclude. The
  side `(Q / (k_B T ln 2)) ^ (1/3)` is what the gate-by-gate cost model affords. Comparing
  them says the lower bound leaves room above the gate-by-gate side; it does not exhibit a
  process that fills that room.
* `gateCost`, `matrixFloor` and `perCoordinateFloor` are cost models defined in this file as
  real functions. `gate_by_gate_floor` and `matrix_commit_floor_dimension` tie the first two
  to the library's registrar heat; the ratio, monotonicity and limit statements are about the
  definitions themselves.
* That a living cell's state is an `n × n` matrix pushed forward by one product per commit is
  the modelling frame, not a theorem.
-/

namespace Unification.MetabolicDimension

open Filter Topology
open scoped BigOperators
open Unification.Landauer Unification.RecordPrice Unification.PhysicalMatMulFloor

/-! ### Section 0: the unit and the cost models -/

/-- One Landauer for the bath: `k_B T ln 2`. -/
noncomputable def bitHeat (bath : ThermalBath) : ℝ :=
  bath.kT * Real.log 2

/-- One Landauer is a positive amount of heat. -/
theorem bitHeat_pos (bath : ThermalBath) : 0 < bitHeat bath :=
  mul_pos bath.kT_pos (Real.log_pos one_lt_two)

/-- The nine-fourths floor for pushing a state of matrix side `x` forward once:
    `(1/2) * k_B T ln 2 * x ^ (9/4)`. -/
noncomputable def matrixFloor (bath : ThermalBath) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * bitHeat bath * x ^ (9 / 4 : ℝ)

/-- Gate-by-gate cost model for the same push: `x ^ 3` recorded scalar multiplications at one
    Landauer each. -/
noncomputable def gateCost (bath : ThermalBath) (x : ℝ) : ℝ :=
  x ^ 3 * bitHeat bath

/-- The floor per represented coordinate, as a function of the represented dimension `D`:
    `(1/2) * k_B T ln 2 * D ^ (1/8)`. -/
noncomputable def perCoordinateFloor (bath : ThermalBath) (D : ℝ) : ℝ :=
  (1 / 2 : ℝ) * bitHeat bath * D ^ (1 / 8 : ℝ)

/-! ### Section 1: one synchronized dimension -/

/-- **One Landauer per commit.** A single-cell registrar that returns to its starting memory
    state, resets uniform binary cells, and makes at least `f * t` fresh writes (one bit per
    commit at rate `f` over time `t`) delivers at least `f * t * k_B T ln 2` of heat; for
    `t > 0` its mean power is at least `f * k_B T ln 2`. -/
theorem one_dimensional_floor {bath : ThermalBath} (R : FiniteRegistrarRun (Fin 1) bath)
    (hCycle : R.IsSteadyCycle) (hUniform : R.UniformCellReset) {f t : ℝ}
    (hRate : f * t ≤ (SteadyRegistrar.writes R.ops : ℝ)) :
    f * t * bitHeat bath ≤ R.totalHeat ∧
    (0 < t → f * bitHeat bath ≤ R.totalHeat / t) := by
  have h := (steady_registrar_heat R rfl rfl hCycle hUniform).2.2.2.1
  have h1 : f * t * bitHeat bath ≤ R.totalHeat :=
    (mul_le_mul_of_nonneg_right hRate (bitHeat_pos bath).le).trans h
  refine ⟨h1, fun ht => ?_⟩
  rw [le_div_iff₀ ht]
  calc f * bitHeat bath * t = f * t * bitHeat bath := by ring
    _ ≤ R.totalHeat := h1

/-! ### Section 2: deterministic bits -/

/-- **Deterministic bit cost.** Refreshing `D` unpredictable bits to a fixed word in one commit
    delivers at least `D * k_B T ln 2` of heat. -/
theorem deterministic_bit_floor (D : ℕ) {bath : ThermalBath}
    (x₀ : Fin D → Bool) (proc : ThermodynamicProcess (Ω := Fin D → Bool) bath)
    (hinit : proc.initial = ProbDist.uniformBits D)
    (hfinal : proc.final = ProbDist.pointMass x₀) :
    (D : ℝ) * bitHeat bath ≤ proc.heat :=
  landauer_m_bit_erasure D x₀ proc hinit hfinal

/-- **Linear bound.** With heat budget `Q` per commit, the number of deterministic bits
    refreshed per commit is at most `Q / (k_B T ln 2)`. -/
theorem deterministic_bits_le (D : ℕ) {bath : ThermalBath}
    (x₀ : Fin D → Bool) (proc : ThermodynamicProcess (Ω := Fin D → Bool) bath)
    (hinit : proc.initial = ProbDist.uniformBits D)
    (hfinal : proc.final = ProbDist.pointMass x₀)
    {Q : ℝ} (hQ : proc.heat ≤ Q) :
    (D : ℝ) ≤ Q / bitHeat bath := by
  rw [le_div_iff₀ (bitHeat_pos bath)]
  exact (deterministic_bit_floor D x₀ proc hinit hfinal).trans hQ

/-! ### Section 3: the nine-fourths floor in terms of represented dimension -/

/-- `(x ^ 2) ^ (9/8) = x ^ (9/4)` for `x ≥ 0`. -/
theorem sq_rpow_nine_eighths {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2) ^ (9 / 8 : ℝ) = x ^ (9 / 4 : ℝ) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx]
  norm_num

/-- The floor as a function of the represented dimension `D = x ^ 2`:
    `matrixFloor = (1/2) * k_B T ln 2 * D ^ (9/8)`. -/
theorem matrixFloor_eq_dimension (bath : ThermalBath) {x : ℝ} (hx : 0 ≤ x) :
    matrixFloor bath x = (1 / 2 : ℝ) * bitHeat bath * (x ^ 2) ^ (9 / 8 : ℝ) := by
  rw [sq_rpow_nine_eighths hx]
  rfl

/-- **The floor in terms of dimension.** Under the hypotheses of the library's recorded
    matrix-product floor (rank lower bound `rankLower`, a jet circuit computing the product,
    one distinct fresh record per nonlinear interaction, uniform cell resets), one commit of an
    `n × n` state with `D = n ^ 2` coordinates delivers at least
    `(1/2) * k_B T ln 2 * D ^ (9/8)` of heat. -/
theorem matrix_commit_floor_dimension {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset) :
    matrixFloor bath n ≤ rec.run.totalHeat ∧
    (1 / 2 : ℝ) * bitHeat bath * (((n : ℝ)) ^ 2) ^ (9 / 8 : ℝ) ≤ rec.run.totalHeat := by
  have h : matrixFloor bath n ≤ rec.run.totalHeat :=
    (recorded_smooth_matmul_heat_floor hn rankLower C out hcomp rec hUniform).2
  refine ⟨h, ?_⟩
  rw [← matrixFloor_eq_dimension bath (Nat.cast_nonneg n)]
  exact h

/-! ### Section 4: what a heat budget supports -/

/-- If the nine-fourths floor at side `x` fits inside the budget `Q`, then
    `x ^ (9/4) ≤ 2 Q / L`. -/
theorem rpow_le_of_floor_le {L Q x : ℝ} (hL : 0 < L)
    (h : (1 / 2 : ℝ) * L * x ^ (9 / 4 : ℝ) ≤ Q) :
    x ^ (9 / 4 : ℝ) ≤ 2 * Q / L := by
  rw [le_div_iff₀ hL]
  linarith

/-- Side bound from the floor: `x ≤ (2 Q / L) ^ (4/9)`. -/
theorem side_le_of_floor_le {L Q x : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (h : (1 / 2 : ℝ) * L * x ^ (9 / 4 : ℝ) ≤ Q) :
    x ≤ (2 * Q / L) ^ (4 / 9 : ℝ) := by
  have hpow := rpow_le_of_floor_le hL h
  have h0 : 0 ≤ x ^ (9 / 4 : ℝ) := Real.rpow_nonneg hx _
  calc x = (x ^ (9 / 4 : ℝ)) ^ (4 / 9 : ℝ) := by
        rw [← Real.rpow_mul hx]
        norm_num
    _ ≤ (2 * Q / L) ^ (4 / 9 : ℝ) := Real.rpow_le_rpow h0 hpow (by norm_num)

/-- Dimension bound from the floor: `x ^ 2 ≤ (2 Q / L) ^ (8/9)`. -/
theorem sq_le_of_floor_le {L Q x : ℝ} (hL : 0 < L) (hx : 0 ≤ x)
    (h : (1 / 2 : ℝ) * L * x ^ (9 / 4 : ℝ) ≤ Q) :
    x ^ 2 ≤ (2 * Q / L) ^ (8 / 9 : ℝ) := by
  have hpow := rpow_le_of_floor_le hL h
  have h0 : 0 ≤ x ^ (9 / 4 : ℝ) := Real.rpow_nonneg hx _
  calc x ^ 2 = (x ^ (9 / 4 : ℝ)) ^ (8 / 9 : ℝ) := by
        rw [← Real.rpow_mul hx, ← Real.rpow_two]
        norm_num
    _ ≤ (2 * Q / L) ^ (8 / 9 : ℝ) := Real.rpow_le_rpow h0 hpow (by norm_num)

/-- **Matrix side supported by a budget.** Under the hypotheses of the recorded matrix-product
    floor, a commit whose heat is at most `Q` has side `n ≤ (2 Q / (k_B T ln 2)) ^ (4/9)`. -/
theorem matrix_side_le {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {Q : ℝ} (hQ : rec.run.totalHeat ≤ Q) :
    (n : ℝ) ≤ (2 * Q / bitHeat bath) ^ (4 / 9 : ℝ) := by
  have h := (matrix_commit_floor_dimension hn rankLower C out hcomp rec hUniform).1
  exact side_le_of_floor_le (bitHeat_pos bath) (Nat.cast_nonneg n) (h.trans hQ)

/-- **Represented dimension supported by a budget.** Under the same hypotheses the represented
    dimension `D = n ^ 2` satisfies `D ≤ (2 Q / (k_B T ln 2)) ^ (8/9)`. -/
theorem represented_dimension_le {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {Q : ℝ} (hQ : rec.run.totalHeat ≤ Q) :
    ((n : ℝ)) ^ 2 ≤ (2 * Q / bitHeat bath) ^ (8 / 9 : ℝ) := by
  have h := (matrix_commit_floor_dimension hn rankLower C out hcomp rec hUniform).1
  exact sq_le_of_floor_le (bitHeat_pos bath) (Nat.cast_nonneg n) (h.trans hQ)

/-- **Power and commit rate.** With metabolic power `P` and commit rate `f`, the heat available
    per commit is `P / f`; a commit within that budget has
    `n ≤ (2 (P / f) / (k_B T ln 2)) ^ (4/9)` and `n ^ 2 ≤ (2 (P / f) / (k_B T ln 2)) ^ (8/9)`. -/
theorem represented_dimension_le_power {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {P f : ℝ} (hP : rec.run.totalHeat ≤ P / f) :
    (n : ℝ) ≤ (2 * (P / f) / bitHeat bath) ^ (4 / 9 : ℝ) ∧
    ((n : ℝ)) ^ 2 ≤ (2 * (P / f) / bitHeat bath) ^ (8 / 9 : ℝ) :=
  ⟨matrix_side_le hn rankLower C out hcomp rec hUniform hP,
    represented_dimension_le hn rankLower C out hcomp rec hUniform hP⟩

/-! ### Section 5: gate-by-gate evaluation against the floor -/

/-- **Gate-by-gate floor from the registrar.** If each of the `n ^ 3` scalar multiplications
    writes a distinct fresh record on a steady finite-memory registrar with uniform cell
    resets, the heat is at least `n ^ 3 * k_B T ln 2 = gateCost bath n`. -/
theorem gate_by_gate_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n : ℕ}
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin (n ^ 3))))
    (hUniform : rec.run.UniformCellReset) :
    gateCost bath n ≤ rec.run.totalHeat := by
  have h := (rec.heat_ge_card_mul_landauer hUniform).2
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold gateCost bitHeat
  exact_mod_cast h

/-- The gate count in terms of dimension: `x ^ 3 = (x ^ 2) ^ (3/2)` for `x ≥ 0`. -/
theorem cube_eq_dimension_rpow {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 = (x ^ 2) ^ (3 / 2 : ℝ) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, ← Real.rpow_natCast]
  norm_num

/-- `x ^ 3 = x ^ (9/4) * x ^ (3/4)` for `x > 0`. -/
theorem cube_eq_rpow_mul {x : ℝ} (hx : 0 < x) :
    x ^ 3 = x ^ (9 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  norm_num

/-- The ratio of the gate-by-gate cost to the nine-fourths floor is exactly `2 * x ^ (3/4)`. -/
theorem gate_cost_ratio (bath : ThermalBath) {x : ℝ} (hx : 0 < x) :
    gateCost bath x / matrixFloor bath x = 2 * x ^ (3 / 4 : ℝ) := by
  have hL := bitHeat_pos bath
  have hp : 0 < x ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hden : (1 / 2 : ℝ) * bitHeat bath * x ^ (9 / 4 : ℝ) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) hL) hp).ne'
  unfold gateCost matrixFloor
  rw [cube_eq_rpow_mul hx, div_eq_iff hden]
  ring

/-- **The gap grows as `n ^ (3/4)`.** For every positive side the gate-by-gate cost divided by
    the nine-fourths floor equals `2 * x ^ (3/4)`, and along matrix sides `n` the ratio tends
    to infinity. -/
theorem gate_cost_over_floor (bath : ThermalBath) :
    (∀ x : ℝ, 0 < x → gateCost bath x / matrixFloor bath x = 2 * x ^ (3 / 4 : ℝ)) ∧
    Tendsto (fun n : ℕ => gateCost bath (n : ℝ) / matrixFloor bath (n : ℝ)) atTop atTop := by
  refine ⟨fun x hx => gate_cost_ratio bath hx, ?_⟩
  have h : Tendsto (fun n : ℕ => 2 * ((n : ℝ)) ^ (3 / 4 : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact (gate_cost_ratio bath hn').symm

/-! ### Section 6: cost per represented coordinate -/

/-- **Per-coordinate floor.** Dividing the nine-fourths floor by the `x ^ 2` coordinates gives
    `(1/2) * k_B T ln 2 * D ^ (1/8)` with `D = x ^ 2` (equivalently
    `(1/2) * k_B T ln 2 * x ^ (1/4)`); as a function of `D ≥ 0` it is strictly increasing and
    tends to infinity. -/
theorem per_coordinate_floor (bath : ThermalBath) :
    (∀ x : ℝ, 0 < x →
      matrixFloor bath x / x ^ 2 = perCoordinateFloor bath (x ^ 2) ∧
      perCoordinateFloor bath (x ^ 2) = (1 / 2 : ℝ) * bitHeat bath * x ^ (1 / 4 : ℝ)) ∧
    StrictMonoOn (perCoordinateFloor bath) (Set.Ici 0) ∧
    Tendsto (perCoordinateFloor bath) atTop atTop := by
  have hc : 0 < (1 / 2 : ℝ) * bitHeat bath := mul_pos (by norm_num) (bitHeat_pos bath)
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have h1 : (x ^ 2) ^ (1 / 8 : ℝ) = x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
      norm_num
    have h2 : x ^ (9 / 4 : ℝ) = x ^ 2 * x ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hx]
      norm_num
    refine ⟨?_, ?_⟩
    · unfold matrixFloor perCoordinateFloor
      rw [h1, h2, div_eq_iff (pow_pos hx 2).ne']
      ring
    · unfold perCoordinateFloor
      rw [h1]
  · intro a ha b _ hab
    unfold perCoordinateFloor
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (Set.mem_Ici.mp ha) hab (by norm_num)) hc
  · have h : Tendsto (fun D : ℝ => (1 / 2 : ℝ) * bitHeat bath * D ^ (1 / 8 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8))
    exact h

/-! ### Section 7: the same budget on the two routes -/

/-- Sharp threshold: for `r > 0`, `r ^ (1/3) < (2 r) ^ (4/9)` exactly when `r > 1/16`. -/
theorem gate_side_lt_floor_side_iff {r : ℝ} (hr : 0 < r) :
    r ^ (1 / 3 : ℝ) < (2 * r) ^ (4 / 9 : ℝ) ↔ 1 / 16 < r := by
  have h2r : (0 : ℝ) ≤ 2 * r := by linarith
  have h1 : (r ^ (1 / 3 : ℝ)) ^ (9 : ℝ) = r ^ 3 := by
    rw [← Real.rpow_mul hr.le, ← Real.rpow_natCast]
    norm_num
  have h2 : ((2 * r) ^ (4 / 9 : ℝ)) ^ (9 : ℝ) = (2 * r) ^ 4 := by
    rw [← Real.rpow_mul h2r, ← Real.rpow_natCast]
    norm_num
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg h2r _)
    (by norm_num : (0 : ℝ) < 9), h1, h2]
  constructor
  · intro h
    by_contra hc
    have hc' : r ≤ 1 / 16 := not_lt.mp hc
    nlinarith [mul_nonneg hr3.le (sub_nonneg.mpr hc')]
  · intro h
    nlinarith [mul_pos hr3 (sub_pos.mpr h)]

/-- **Same budget, two routes.** For a heat budget `Q > 0` per commit:
    1. the gate-by-gate side `(Q / L) ^ (1/3)` is below the floor's ceiling
       `(2 Q / L) ^ (4/9)` exactly when `Q > L / 16`, where `L = k_B T ln 2`;
    2. the gate-by-gate cost at side `(Q / L) ^ (1/3)` is exactly `Q`;
    3. any side whose gate-by-gate cost fits in `Q` is at most `(Q / L) ^ (1/3)`;
    4. the nine-fourths floor at side `(2 Q / L) ^ (4/9)` is exactly `Q`. -/
theorem high_dimension_supports_more (bath : ThermalBath) {Q : ℝ} (hQ : 0 < Q) :
    ((Q / bitHeat bath) ^ (1 / 3 : ℝ) < (2 * Q / bitHeat bath) ^ (4 / 9 : ℝ) ↔
      bitHeat bath / 16 < Q) ∧
    gateCost bath ((Q / bitHeat bath) ^ (1 / 3 : ℝ)) = Q ∧
    (∀ x : ℝ, 0 ≤ x → gateCost bath x ≤ Q → x ≤ (Q / bitHeat bath) ^ (1 / 3 : ℝ)) ∧
    matrixFloor bath ((2 * Q / bitHeat bath) ^ (4 / 9 : ℝ)) = Q := by
  have hL := bitHeat_pos bath
  have hr : 0 < Q / bitHeat bath := div_pos hQ hL
  have h2r : 0 < 2 * Q / bitHeat bath := div_pos (by linarith) hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_div_assoc, gate_side_lt_floor_side_iff hr, lt_div_iff₀ hL]
    constructor <;> intro h <;> linarith
  · have hc : ((Q / bitHeat bath) ^ (1 / 3 : ℝ)) ^ 3 = Q / bitHeat bath := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    unfold gateCost
    rw [hc]
    field_simp
  · intro x hx h
    unfold gateCost at h
    have hx3 : x ^ 3 ≤ Q / bitHeat bath := by
      rw [le_div_iff₀ hL]
      exact h
    calc x = (x ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
          norm_num
      _ ≤ (Q / bitHeat bath) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (pow_nonneg hx 3) hx3 (by norm_num)
  · have hc : ((2 * Q / bitHeat bath) ^ (4 / 9 : ℝ)) ^ (9 / 4 : ℝ) = 2 * Q / bitHeat bath := by
      rw [← Real.rpow_mul h2r.le]
      norm_num
    unfold matrixFloor
    rw [hc]
    field_simp

/-- With a budget of at least one Landauer per commit, the gate-by-gate side is strictly below
    the ceiling left by the nine-fourths floor. -/
theorem gate_side_lt_floor_side_of_le (bath : ThermalBath) {Q : ℝ}
    (hQ : bitHeat bath ≤ Q) :
    (Q / bitHeat bath) ^ (1 / 3 : ℝ) < (2 * Q / bitHeat bath) ^ (4 / 9 : ℝ) := by
  have hL := bitHeat_pos bath
  exact (high_dimension_supports_more bath (lt_of_lt_of_le hL hQ)).1.mpr (by linarith)

/-! ### Section 8: the exponent window and the closing statement -/

/-- The library's matrix-multiplication exponent over the reals lies in `[2, 9/4]`. The upper
    side is proved; the matching rank lower bound is the hypothesis `rankLower` used above. -/
theorem matrix_exponent_window :
    2 ≤ OmegaUpper.separatedOmega ℝ ∧ OmegaUpper.separatedOmega ℝ ≤ (9 : ℝ) / 4 :=
  ⟨OmegaUpper.two_le_separatedOmega ℝ, OmegaUpper.separatedOmega_le_nine_fourths ℝ⟩

/-- **Metabolic rate bounds dimension.** One bath and one heat budget `Q` per commit.
    * A commit that refreshes `D` deterministic bits within the budget has
      `D ≤ Q / (k_B T ln 2)`.
    * A commit that pushes an `n × n` state forward by a recorded matrix product within the
      budget (under the hypotheses of the library's floor) has
      `n ≤ (2 Q / (k_B T ln 2)) ^ (4/9)` and `n ^ 2 ≤ (2 Q / (k_B T ln 2)) ^ (8/9)`.
    * Gate-by-gate evaluation of that product costs `2 * n ^ (3/4)` times the floor, and this
      factor tends to infinity with the side. -/
theorem metabolic_rate_bounds_dimension {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {Q : ℝ}
    (D : ℕ) (x₀ : Fin D → Bool) (proc : ThermodynamicProcess (Ω := Fin D → Bool) bath)
    (hinit : proc.initial = ProbDist.uniformBits D)
    (hfinal : proc.final = ProbDist.pointMass x₀)
    (hQbits : proc.heat ≤ Q)
    {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    (hQmatrix : rec.run.totalHeat ≤ Q) :
    (D : ℝ) ≤ Q / bitHeat bath ∧
    (n : ℝ) ≤ (2 * Q / bitHeat bath) ^ (4 / 9 : ℝ) ∧
    ((n : ℝ)) ^ 2 ≤ (2 * Q / bitHeat bath) ^ (8 / 9 : ℝ) ∧
    gateCost bath (n : ℝ) / matrixFloor bath (n : ℝ) = 2 * ((n : ℝ)) ^ (3 / 4 : ℝ) ∧
    Tendsto (fun m : ℕ => gateCost bath (m : ℝ) / matrixFloor bath (m : ℝ)) atTop atTop := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  exact ⟨deterministic_bits_le D x₀ proc hinit hfinal hQbits,
    matrix_side_le hn rankLower C out hcomp rec hUniform hQmatrix,
    represented_dimension_le hn rankLower C out hcomp rec hUniform hQmatrix,
    gate_cost_ratio bath hnpos,
    (gate_cost_over_floor bath).2⟩

/-! ### Section 9: the extent an organism manages -/

/-- The nine-fourths floor as a function of the represented dimension `D`:
    `(1/2) * k_B T ln 2 * D ^ (9/8)`. -/
noncomputable def dimensionFloor (bath : ThermalBath) (D : ℝ) : ℝ :=
  (1 / 2 : ℝ) * bitHeat bath * D ^ (9 / 8 : ℝ)

/-- `matrixFloor` at side `x` is `dimensionFloor` at dimension `x ^ 2`. -/
theorem matrixFloor_eq_dimensionFloor (bath : ThermalBath) {x : ℝ} (hx : 0 ≤ x) :
    matrixFloor bath x = dimensionFloor bath (x ^ 2) :=
  matrixFloor_eq_dimension bath hx

/-- The dimension floor is monotone on nonnegative dimensions. -/
theorem dimensionFloor_mono (bath : ThermalBath) {D D' : ℝ} (hD : 0 ≤ D) (h : D ≤ D') :
    dimensionFloor bath D ≤ dimensionFloor bath D' := by
  unfold dimensionFloor
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD h (by norm_num))
    (mul_pos (by norm_num) (bitHeat_pos bath)).le

/-- The dimension floor is strictly monotone on nonnegative dimensions. -/
theorem dimensionFloor_strictMono (bath : ThermalBath) {D D' : ℝ} (hD : 0 ≤ D) (h : D < D') :
    dimensionFloor bath D < dimensionFloor bath D' := by
  unfold dimensionFloor
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hD h (by norm_num))
    (mul_pos (by norm_num) (bitHeat_pos bath))

/-- Noisy links between an organism's internal system and `m` surrounding regions. Region `k`
    has dynamics of dimension `dim k`; its link delivers `capacity k` coordinates per commit,
    with `0 ≤ capacity k ≤ dim k`. -/
structure Interconnect (m : ℕ) where
  /-- Dimension of the dynamics of region `k`. -/
  dim : Fin m → ℝ
  /-- Coordinates of region `k` delivered inside per commit. -/
  capacity : Fin m → ℝ
  /-- A link delivers a nonnegative number of coordinates. -/
  capacity_nonneg : ∀ k, 0 ≤ capacity k
  /-- A link delivers no more than the region holds. -/
  capacity_le_dim : ∀ k, capacity k ≤ dim k

namespace Interconnect

variable {m : ℕ}

/-- Tracked dimension: what reaches the inside per commit, `∑ k, capacity k`. -/
noncomputable def tracked (I : Interconnect m) : ℝ :=
  ∑ k, I.capacity k

/-- Total dimension of the surrounding dynamics, `∑ k, dim k`. -/
noncomputable def ambient (I : Interconnect m) : ℝ :=
  ∑ k, I.dim k

theorem tracked_nonneg (I : Interconnect m) : 0 ≤ I.tracked :=
  Finset.sum_nonneg fun k _ => I.capacity_nonneg k

/-- The links deliver at most what the regions hold. -/
theorem tracked_le_ambient (I : Interconnect m) : I.tracked ≤ I.ambient :=
  Finset.sum_le_sum fun k _ => I.capacity_le_dim k

/-- If every link delivers at least `c₀` coordinates, the tracked dimension is at least
    `m * c₀`. -/
theorem card_mul_le_tracked (I : Interconnect m) {c₀ : ℝ} (hcap : ∀ k, c₀ ≤ I.capacity k) :
    (m : ℝ) * c₀ ≤ I.tracked := by
  calc (m : ℝ) * c₀ = ∑ _k : Fin m, c₀ := by simp
    _ ≤ I.tracked := Finset.sum_le_sum fun k _ => hcap k

end Interconnect

/-- **Heat floor for the managed extent.** An internal `n × n` representation that holds
    everything the links deliver (`∑ k, capacity k ≤ n ^ 2`) and is pushed forward by a recorded
    matrix product (hypotheses of the library's floor) delivers at least
    `(1/2) * k_B T ln 2 * (∑ k, capacity k) ^ (9/8)` of heat per commit. -/
theorem lightCone_heat_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {m : ℕ} (I : Interconnect m) (hD : I.tracked ≤ ((n : ℝ)) ^ 2) :
    (1 / 2 : ℝ) * bitHeat bath * I.tracked ^ (9 / 8 : ℝ) ≤ rec.run.totalHeat := by
  have h := (matrix_commit_floor_dimension hn rankLower C out hcomp rec hUniform).2
  exact (dimensionFloor_mono bath I.tracked_nonneg hD).trans h

/-- **Regions supported by a budget.** If moreover the heat per commit is at most `Q` and every
    link delivers at least `c₀ > 0` coordinates, the number of regions satisfies
    `m ≤ (2 Q / (k_B T ln 2)) ^ (8/9) / c₀`. -/
theorem lightCone_regions_le {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {m : ℕ} (I : Interconnect m) (hD : I.tracked ≤ ((n : ℝ)) ^ 2)
    {Q : ℝ} (hQ : rec.run.totalHeat ≤ Q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcap : ∀ k, c₀ ≤ I.capacity k) :
    (m : ℝ) ≤ (2 * Q / bitHeat bath) ^ (8 / 9 : ℝ) / c₀ := by
  rw [le_div_iff₀ hc₀]
  exact (I.card_mul_le_tracked hcap).trans
    (hD.trans (represented_dimension_le hn rankLower C out hcomp rec hUniform hQ))

/-- **Noisier links are cheaper but narrower.** Lowering every link capacity lowers the tracked
    dimension and lowers the heat floor for holding what is delivered. -/
theorem noisier_links_cheaper_but_narrower (bath : ThermalBath) {m : ℕ}
    (I I' : Interconnect m) (h : ∀ k, I'.capacity k ≤ I.capacity k) :
    I'.tracked ≤ I.tracked ∧
    dimensionFloor bath I'.tracked ≤ dimensionFloor bath I.tracked := by
  have ht : I'.tracked ≤ I.tracked := Finset.sum_le_sum fun k _ => h k
  exact ⟨ht, dimensionFloor_mono bath I'.tracked_nonneg ht⟩

/-- **Matrix-equivalent power.** What it would cost to hold `D` coordinates as a matrix state
    and push it forward `f` times per unit time at the nine-fourths floor:
    `f * (1/2) * k_B T ln 2 * D ^ (9/8)`. -/
noncomputable def matrixEquivalentPower (bath : ThermalBath) (f D : ℝ) : ℝ :=
  f * dimensionFloor bath D

/-- The matrix-equivalent power is a lower bound on the power of any process that pushes an
    `n × n` state forward `f` times per unit time by recorded matrix products (hypotheses of
    the library's floor), each commit delivering heat `rec.run.totalHeat`. -/
theorem matrixEquivalentPower_le_power {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {f : ℝ} (hf : 0 ≤ f) :
    matrixEquivalentPower bath f (((n : ℝ)) ^ 2) ≤ f * rec.run.totalHeat :=
  mul_le_mul_of_nonneg_left
    (matrix_commit_floor_dimension hn rankLower C out hcomp rec hUniform).2 hf

/-- The estimate inverts: if `P` equals the matrix-equivalent power at commit rate `f > 0` and
    dimension `D ≥ 0`, then `D = (2 P / (f * k_B T ln 2)) ^ (8/9)`. -/
theorem dimension_eq_of_matrixEquivalentPower (bath : ThermalBath) {f D P : ℝ}
    (hf : 0 < f) (hD : 0 ≤ D) (hP : P = matrixEquivalentPower bath f D) :
    D = (2 * P / (f * bitHeat bath)) ^ (8 / 9 : ℝ) := by
  have hL := bitHeat_pos bath
  have hq : 2 * P / (f * bitHeat bath) = D ^ (9 / 8 : ℝ) := by
    rw [hP, div_eq_iff (mul_pos hf hL).ne']
    unfold matrixEquivalentPower dimensionFloor
    ring
  rw [hq, ← Real.rpow_mul hD]
  norm_num

/-- **The metabolic estimate.** The matrix-equivalent power is strictly increasing in the
    represented dimension (at a positive commit rate), strictly increasing in the commit rate
    (at a positive dimension), and determines the dimension:
    `D = (2 P / (f * k_B T ln 2)) ^ (8/9)` when `P` is the estimate. -/
theorem metabolic_estimate (bath : ThermalBath) :
    (∀ f : ℝ, 0 < f → StrictMonoOn (fun D => matrixEquivalentPower bath f D) (Set.Ici 0)) ∧
    (∀ D : ℝ, 0 < D → StrictMono (fun f => matrixEquivalentPower bath f D)) ∧
    (∀ f D : ℝ, 0 < f → 0 ≤ D →
      D = (2 * matrixEquivalentPower bath f D / (f * bitHeat bath)) ^ (8 / 9 : ℝ)) := by
  refine ⟨fun f hf a ha b _ hab => ?_, fun D hD f g hfg => ?_, fun f D hf hD => ?_⟩
  · exact mul_lt_mul_of_pos_left (dimensionFloor_strictMono bath (Set.mem_Ici.mp ha) hab) hf
  · have hpos : 0 < dimensionFloor bath D := by
      unfold dimensionFloor
      exact mul_pos (mul_pos (by norm_num) (bitHeat_pos bath)) (Real.rpow_pos_of_pos hD _)
    exact mul_lt_mul_of_pos_right hfg hpos
  · exact dimension_eq_of_matrixEquivalentPower bath hf hD rfl

/-- A collective phase of `N` free oscillators with frequencies in `[0, F]`, `F > 0`, that
    stays within one turn of its start for every time up to `(2 ^ N - 1) / (N * F)`. -/
theorem slow_phase_horizon {N : ℕ} (hN : 0 < N) {F : ℝ} (hF : 0 < F)
    (freq θ₀ : Fin N → ℝ) (hfreq : ∀ i, 0 ≤ freq i ∧ freq i ≤ F) :
    ∃ k : Fin N → ℤ, k ≠ 0 ∧
      (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ ((2 : ℝ) ^ N - 1) / ((N : ℝ) * F) →
        |(∑ i, (k i : ℝ) * SlowCombinations.freePhase freq θ₀ i t) -
          (∑ i, (k i : ℝ) * SlowCombinations.freePhase freq θ₀ i 0)| ≤ 2 * Real.pi := by
  obtain ⟨k, hk, hcoeff, hslow⟩ :=
    SlowCombinations.exists_slow_collective_phase hN freq θ₀ hfreq
  refine ⟨k, hk, hcoeff, fun t ht htle => ?_⟩
  have ha : 0 < (N : ℝ) * F := mul_pos (by exact_mod_cast hN) hF
  have hb : 0 < (2 : ℝ) ^ N - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hN.ne')
  have hone : t * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) ≤ 1 := by
    calc t * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1))
        ≤ (((2 : ℝ) ^ N - 1) / ((N : ℝ) * F)) * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) :=
          mul_le_mul_of_nonneg_right htle (div_pos ha hb).le
      _ = 1 := by
          have ha' := ha.ne'
          have hb' := hb.ne'
          field_simp
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  calc |(∑ i, (k i : ℝ) * SlowCombinations.freePhase freq θ₀ i t) -
        (∑ i, (k i : ℝ) * SlowCombinations.freePhase freq θ₀ i 0)|
      ≤ 2 * Real.pi * t * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1)) := hslow t ht
    _ = 2 * Real.pi * (t * ((N : ℝ) * F / ((2 : ℝ) ^ N - 1))) := by ring
    _ ≤ 2 * Real.pi * 1 := mul_le_mul_of_nonneg_left hone hpi
    _ = 2 * Real.pi := mul_one _

/-- **The managed extent, in space and ahead in time.** For one organism:
    1. *regions:* with heat budget `Q` per commit, links of capacity at least `c₀ > 0`, and an
       internal matrix representation holding everything delivered, the number of coupled
       regions is at most `(2 Q / (k_B T ln 2)) ^ (8/9) / c₀`;
    2. *horizon:* `N` internal oscillatory coordinates with frequencies in `[0, F]` carry a
       collective phase that stays within one turn of its start for every time up to
       `(2 ^ N - 1) / (N * F)`.
    The hypothesis `hND` says only that the oscillatory coordinates are among the represented
    ones (`N ≤ n ^ 2`); no further relation between `N` and the dimension is used. -/
theorem lightCone_extent {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset)
    {m : ℕ} (I : Interconnect m) (hD : I.tracked ≤ ((n : ℝ)) ^ 2)
    {Q : ℝ} (hQ : rec.run.totalHeat ≤ Q)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcap : ∀ k, c₀ ≤ I.capacity k)
    {N : ℕ} (hN : 0 < N) (hND : N ≤ n ^ 2) {F : ℝ} (hF : 0 < F)
    (freq θ₀ : Fin N → ℝ) (hfreq : ∀ i, 0 ≤ freq i ∧ freq i ≤ F) :
    ((m : ℝ) ≤ (2 * Q / bitHeat bath) ^ (8 / 9 : ℝ) / c₀ ∧
      (N : ℝ) ≤ (2 * Q / bitHeat bath) ^ (8 / 9 : ℝ)) ∧
    ∃ k : Fin N → ℤ, k ≠ 0 ∧
      (∀ i, k i = -1 ∨ k i = 0 ∨ k i = 1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ ((2 : ℝ) ^ N - 1) / ((N : ℝ) * F) →
        |(∑ i, (k i : ℝ) * SlowCombinations.freePhase freq θ₀ i t) -
          (∑ i, (k i : ℝ) * SlowCombinations.freePhase freq θ₀ i 0)| ≤ 2 * Real.pi := by
  have hdim := represented_dimension_le hn rankLower C out hcomp rec hUniform hQ
  have hNle : (N : ℝ) ≤ ((n : ℝ)) ^ 2 := by exact_mod_cast hND
  exact ⟨⟨lightCone_regions_le hn rankLower C out hcomp rec hUniform I hD hQ hc₀ hcap,
      hNle.trans hdim⟩,
    slow_phase_horizon hN hF freq θ₀ hfreq⟩

end Unification.MetabolicDimension
