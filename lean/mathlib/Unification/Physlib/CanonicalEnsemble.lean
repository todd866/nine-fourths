/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Matteo Cipollina, Joseph Tooby-Smith
-/
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Unification.GibbsClausius

/-!
# Port of Physlib's Boltzmann constant, temperature and canonical ensemble

Provenance (ported, finite-microstate specialization):
* `Physlib/StatisticalMechanics/BoltzmannConstant.lean` — `BoltzmannConstant`, `val_pos`,
  `val_nonneg`, `val_ne_zero`;
* `Physlib/Thermodynamics/Temperature/Basic.lean` — `Temperature`, `Temperature.toReal`,
  `Temperature.β`, `Temperature.ofβ`, `Temperature.β_ofβ`, `Temperature.ofβ_β`,
  `Temperature.beta_pos`;
* `Physlib/StatisticalMechanics/CanonicalEnsemble/Basic.lean` — `CanonicalEnsemble`, `hAdd`,
  `nsmul`, `congr`, `mathematicalPartitionFunction`, `partitionFunction`, `probability`,
  `physicalProbability`, `meanEnergy`, `meanSquareEnergy`, `energyVariance`,
  `differentialEntropy`, `thermodynamicEntropy`, `helmholtzFreeEnergy`;
* `Physlib/StatisticalMechanics/CanonicalEnsemble/Lemmas.lean` — `kB_mul_beta`, `log_probability`,
  `differentialEntropy_eq_kB_beta_meanEnergy_add_kB_log_mathZ`,
  `thermodynamicEntropy_eq_differentialEntropy_sub_correction`,
  `helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy`,
  `energyVariance_eq_meanSquareEnergy_sub_meanEnergy_sq`, `heatCapacity`;
* `Physlib/StatisticalMechanics/CanonicalEnsemble/Finite.lean` — `IsFinite`, `shannonEntropy`,
  `probability_le_one`, `sum_probability_eq_one`, `entropy_nonneg`,
  `thermodynamicEntropy_eq_shannonEntropy`, `mathematicalPartitionFunctionBetaReal`,
  `deriv_mathematicalPartitionFunctionBetaReal`, `meanEnergyBetaReal`, `deriv_meanEnergyBetaReal`,
  `fluctuation_dissipation_theorem_finite`.

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Lean `v4.36.0`, Mathlib `v4.36.0`.
Adapted to Lean `v4.34.1` and Mathlib commit `d13f23b7`.

Adaptations:
* every declaration lives under `Unification.Physlib`;
* SI `Dimensionful` wrappers from `Physlib/Units` are omitted; `BoltzmannConstant` and
  `Temperature` retain their exact real/nonnegative-real carriers and `β` duality;
* `CanonicalEnsemble` is specialized to finite counting microstates (`[Fintype ι]`) while keeping
  both the mathematical and semi-classical physical layers (`dof`, `phaseSpaceunit`), so all finite
  sums, free-energy identities, semiclassical corrections and fluctuation-dissipation derivatives
  compile without `v4.36` measure-density tactics;
* the final section proves bridge theorems identifying Physlib's canonical partition function,
  Boltzmann probabilities, mean energy, Helmholtz free energy and thermodynamic entropy with
  `Unification.Landauer`, `Unification.WriteFluctuation` and `Unification.GibbsClausius`.
-/

namespace Unification.Physlib

open scoped NNReal BigOperators

/-! ## A. Boltzmann constant and temperature -/

/-- The Boltzmann constant in an arbitrary system of units. Upstream: `BoltzmannConstant`. -/
structure BoltzmannConstant where
  val : ℝ
  pos : 0 < val

namespace BoltzmannConstant

instance : Coe BoltzmannConstant ℝ := ⟨BoltzmannConstant.val⟩

@[simp] lemma val_pos (kB : BoltzmannConstant) : 0 < (kB : ℝ) := kB.pos
@[simp] lemma val_nonneg (kB : BoltzmannConstant) : 0 ≤ (kB : ℝ) := kB.pos.le
@[simp] lemma val_ne_zero (kB : BoltzmannConstant) : (kB : ℝ) ≠ 0 := kB.pos.ne'

end BoltzmannConstant

/-- Absolute temperature in nonnegative real units. Upstream: `Temperature`. -/
@[ext]
structure Temperature where
  val : ℝ≥0

namespace Temperature

/-- Underlying real temperature. Upstream: `Temperature.toReal`. -/
def toReal (T : Temperature) : ℝ := (T.val : ℝ)

instance : Coe Temperature ℝ≥0 := ⟨Temperature.val⟩
instance : Coe Temperature ℝ := ⟨Temperature.toReal⟩

/-- Inverse temperature `β = 1 / (k_B T)`. Upstream: `Temperature.β`. -/
noncomputable def β (kB : BoltzmannConstant) (T : Temperature) : ℝ≥0 :=
  ⟨1 / (kB.val * T.toReal), div_nonneg zero_le_one (mul_nonneg kB.val_nonneg T.val.2)⟩

lemma β_toReal (kB : BoltzmannConstant) (T : Temperature) :
    (β kB T : ℝ) = 1 / (kB.val * T.toReal) := rfl

/-- Temperature associated with inverse temperature `β`. Upstream: `Temperature.ofβ`. -/
noncomputable def ofβ (kB : BoltzmannConstant) (b : ℝ≥0) : Temperature :=
  ⟨⟨1 / (kB.val * (b : ℝ)), div_nonneg zero_le_one (mul_nonneg kB.val_nonneg b.2)⟩⟩

/-- Upstream: `Temperature.β_ofβ`. -/
@[simp]
lemma β_ofβ (kB : BoltzmannConstant) (b : ℝ≥0) : β kB (ofβ kB b) = b := by
  apply NNReal.coe_injective
  show 1 / (kB.val * (1 / (kB.val * (b : ℝ)))) = (b : ℝ)
  rw [mul_one_div, one_div_div, mul_div_cancel_left₀ _ kB.val_ne_zero]

/-- Upstream: `Temperature.ofβ_β`. -/
@[simp]
lemma ofβ_β (kB : BoltzmannConstant) (T : Temperature) : ofβ kB (β kB T) = T := by
  ext
  show 1 / (kB.val * (1 / (kB.val * T.toReal))) = T.toReal
  rw [mul_one_div, one_div_div, mul_div_cancel_left₀ _ kB.val_ne_zero]

/-- Upstream: `Temperature.beta_pos`. -/
lemma beta_pos (kB : BoltzmannConstant) (T : Temperature) (hT : 0 < T.val) :
    0 < (β kB T : ℝ) := by
  rw [β_toReal]
  have hTr : 0 < T.toReal := by exact_mod_cast hT
  exact one_div_pos.mpr (mul_pos kB.pos hTr)

/-- Upstream: `CanonicalEnsemble.kB_mul_beta`. -/
lemma kB_mul_beta (kB : BoltzmannConstant) (T : Temperature) (hT : 0 < T.val) :
    kB.val * (β kB T : ℝ) = 1 / T.toReal := by
  have hTr : T.toReal ≠ 0 := by
    have hp : 0 < T.toReal := by exact_mod_cast hT
    exact hp.ne'
  rw [β_toReal]
  field_simp [kB.val_ne_zero, hTr]

end Temperature

/-! ## B. Canonical ensemble on finite microstates -/

/-- Canonical ensemble over microstates `ι` with semi-classical phase-space normalization.
Upstream: `CanonicalEnsemble` (counting-measure specialization). -/
@[ext]
structure CanonicalEnsemble (ι : Type*) where
  energy : ι → ℝ
  dof : ℕ := 0
  phaseSpaceunit : ℝ := 1
  hPos : 0 < phaseSpaceunit := by positivity

namespace CanonicalEnsemble

variable {ι ι₁ : Type*}

/-- Composite canonical ensemble of two independent subsystems. Upstream: `instHAdd`. -/
def add (𝓒₁ : CanonicalEnsemble ι) (𝓒₂ : CanonicalEnsemble ι₁) :
    CanonicalEnsemble (ι × ι₁) where
  energy p := 𝓒₁.energy p.1 + 𝓒₂.energy p.2
  dof := 𝓒₁.dof + 𝓒₂.dof
  phaseSpaceunit := 𝓒₁.phaseSpaceunit
  hPos := 𝓒₁.hPos

instance : HAdd (CanonicalEnsemble ι) (CanonicalEnsemble ι₁) (CanonicalEnsemble (ι × ι₁)) :=
  ⟨add⟩

/-- Transport along an equivalence of microstates. Upstream: `CanonicalEnsemble.congr`. -/
def congr (𝓒 : CanonicalEnsemble ι) (e : ι₁ ≃ ι) : CanonicalEnsemble ι₁ where
  energy i := 𝓒.energy (e i)
  dof := 𝓒.dof
  phaseSpaceunit := 𝓒.phaseSpaceunit
  hPos := 𝓒.hPos

/-- `n` distinguishable non-interacting copies. Upstream: `CanonicalEnsemble.nsmul`. -/
def nsmul (n : ℕ) (𝓒 : CanonicalEnsemble ι) : CanonicalEnsemble (Fin n → ι) where
  energy f := ∑ k, 𝓒.energy (f k)
  dof := n * 𝓒.dof
  phaseSpaceunit := 𝓒.phaseSpaceunit
  hPos := 𝓒.hPos

/-- Discrete dimensionless condition (`dof = 0`, `phaseSpaceunit = 1`).
Upstream: `CanonicalEnsemble.IsFinite`. -/
class IsDiscrete (𝓒 : CanonicalEnsemble ι) : Prop where
  dof_eq_zero : 𝓒.dof = 0
  phase_space_unit_eq_one : 𝓒.phaseSpaceunit = 1

section FiniteQuantities

variable [Fintype ι] [Fintype ι₁]
variable (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι) (𝓒₁ : CanonicalEnsemble ι₁)

/-- Mathematical partition function `∑ᵢ exp(-β Eᵢ)`.
Upstream: `CanonicalEnsemble.mathematicalPartitionFunction` (`mathematicalPartitionFunction_of_fintype`). -/
noncomputable def mathematicalPartitionFunction (T : Temperature) : ℝ :=
  ∑ i : ι, Real.exp (-(T.β kB : ℝ) * 𝓒.energy i)

/-- Dimensionless physical partition function `Z = Z_math / h^dof`.
Upstream: `CanonicalEnsemble.partitionFunction`. -/
noncomputable def partitionFunction (T : Temperature) : ℝ :=
  𝓒.mathematicalPartitionFunction kB T / (𝓒.phaseSpaceunit ^ 𝓒.dof)

/-- Boltzmann probability `exp(-β Eᵢ) / Z_math`.
Upstream: `CanonicalEnsemble.probability`. -/
noncomputable def probability (T : Temperature) (i : ι) : ℝ :=
  Real.exp (-(T.β kB : ℝ) * 𝓒.energy i) / 𝓒.mathematicalPartitionFunction kB T

/-- Dimensionless physical probability `pᵢ · h^dof`.
Upstream: `CanonicalEnsemble.physicalProbability`. -/
noncomputable def physicalProbability (T : Temperature) (i : ι) : ℝ :=
  𝓒.probability kB T i * (𝓒.phaseSpaceunit ^ 𝓒.dof)

/-- Mean energy `⟨E⟩ = ∑ᵢ Eᵢ pᵢ`. Upstream: `CanonicalEnsemble.meanEnergy`. -/
noncomputable def meanEnergy (T : Temperature) : ℝ :=
  ∑ i : ι, 𝓒.energy i * 𝓒.probability kB T i

/-- Mean square energy `⟨E²⟩ = ∑ᵢ Eᵢ² pᵢ`. Upstream: `CanonicalEnsemble.meanSquareEnergy`. -/
noncomputable def meanSquareEnergy (T : Temperature) : ℝ :=
  ∑ i : ι, (𝓒.energy i) ^ 2 * 𝓒.probability kB T i

/-- Energy variance `Var(E) = ∑ᵢ (Eᵢ - ⟨E⟩)² pᵢ`. Upstream: `CanonicalEnsemble.energyVariance`. -/
noncomputable def energyVariance (T : Temperature) : ℝ :=
  ∑ i : ι, (𝓒.energy i - 𝓒.meanEnergy kB T) ^ 2 * 𝓒.probability kB T i

/-- Helmholtz free energy `F = -k_B T log Z`. Upstream: `CanonicalEnsemble.helmholtzFreeEnergy`. -/
noncomputable def helmholtzFreeEnergy (T : Temperature) : ℝ :=
  -kB.val * T.toReal * Real.log (𝓒.partitionFunction kB T)

/-- Differential entropy `-k_B ∑ᵢ pᵢ log pᵢ`. Upstream: `CanonicalEnsemble.differentialEntropy`. -/
noncomputable def differentialEntropy (T : Temperature) : ℝ :=
  -kB.val * ∑ i : ι, 𝓒.probability kB T i * Real.log (𝓒.probability kB T i)

/-- Absolute thermodynamic entropy `-k_B ∑ᵢ pᵢ log p_phys,i`.
Upstream: `CanonicalEnsemble.thermodynamicEntropy`. -/
noncomputable def thermodynamicEntropy (T : Temperature) : ℝ :=
  -kB.val * ∑ i : ι, 𝓒.probability kB T i * Real.log (𝓒.physicalProbability kB T i)

/-- Discrete Shannon entropy `-k_B ∑ᵢ pᵢ log pᵢ`. Upstream: `CanonicalEnsemble.shannonEntropy`. -/
noncomputable def shannonEntropy (T : Temperature) : ℝ :=
  -kB.val * ∑ i : ι, 𝓒.probability kB T i * Real.log (𝓒.probability kB T i)

/-- Upstream: `CanonicalEnsemble.mathematicalPartitionFunction_pos_finite`. -/
lemma mathematicalPartitionFunction_pos [Nonempty ι] (T : Temperature) :
    0 < 𝓒.mathematicalPartitionFunction kB T :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Upstream: `CanonicalEnsemble.partitionFunction_pos_finite`. -/
lemma partitionFunction_pos [Nonempty ι] (T : Temperature) :
    0 < 𝓒.partitionFunction kB T :=
  div_pos (𝓒.mathematicalPartitionFunction_pos kB T) (pow_pos 𝓒.hPos _)

/-- Upstream: `CanonicalEnsemble.partitionFunction_of_fintype`. -/
lemma partitionFunction_of_isDiscrete [IsDiscrete 𝓒] (T : Temperature) :
    𝓒.partitionFunction kB T = ∑ i : ι, Real.exp (-(T.β kB : ℝ) * 𝓒.energy i) := by
  simp [partitionFunction, mathematicalPartitionFunction,
    IsDiscrete.dof_eq_zero (𝓒 := 𝓒), IsDiscrete.phase_space_unit_eq_one (𝓒 := 𝓒)]

/-- Upstream: `CanonicalEnsemble.mathematicalPartitionFunction_add`. -/
lemma mathematicalPartitionFunction_add (T : Temperature) :
    (𝓒 + 𝓒₁).mathematicalPartitionFunction kB T =
      𝓒.mathematicalPartitionFunction kB T * 𝓒₁.mathematicalPartitionFunction kB T := by
  unfold mathematicalPartitionFunction
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Real.exp (-(T.β kB : ℝ) * (𝓒.energy i + 𝓒₁.energy j)) = _
  rw [mul_add, Real.exp_add]

/-- Upstream: `CanonicalEnsemble.partitionFunction_add`. -/
lemma partitionFunction_add (T : Temperature) (h : 𝓒.phaseSpaceunit = 𝓒₁.phaseSpaceunit) :
    (𝓒 + 𝓒₁).partitionFunction kB T =
      𝓒.partitionFunction kB T * 𝓒₁.partitionFunction kB T := by
  unfold partitionFunction
  rw [mathematicalPartitionFunction_add]
  change _ / (𝓒.phaseSpaceunit ^ (𝓒.dof + 𝓒₁.dof)) = _
  rw [pow_add, ← h, div_mul_div_comm]

/-- Upstream: `CanonicalEnsemble.helmholtzFreeEnergy_add`. -/
lemma helmholtzFreeEnergy_add [Nonempty ι] [Nonempty ι₁] (T : Temperature)
    (h : 𝓒.phaseSpaceunit = 𝓒₁.phaseSpaceunit) :
    (𝓒 + 𝓒₁).helmholtzFreeEnergy kB T =
      𝓒.helmholtzFreeEnergy kB T + 𝓒₁.helmholtzFreeEnergy kB T := by
  unfold helmholtzFreeEnergy
  rw [partitionFunction_add kB 𝓒 𝓒₁ T h,
    Real.log_mul (𝓒.partitionFunction_pos kB T).ne' (𝓒₁.partitionFunction_pos kB T).ne']
  ring

/-- Upstream: `CanonicalEnsemble.probability_pos`. -/
lemma probability_pos [Nonempty ι] (T : Temperature) (i : ι) :
    0 < 𝓒.probability kB T i :=
  div_pos (Real.exp_pos _) (𝓒.mathematicalPartitionFunction_pos kB T)

/-- Upstream: `CanonicalEnsemble.probability_nonneg_finite`. -/
lemma probability_nonneg [Nonempty ι] (T : Temperature) (i : ι) :
    0 ≤ 𝓒.probability kB T i :=
  (𝓒.probability_pos kB T i).le

/-- Upstream: `CanonicalEnsemble.probability_le_one`. -/
lemma probability_le_one [Nonempty ι] (T : Temperature) (i : ι) :
    𝓒.probability kB T i ≤ 1 := by
  rw [probability, div_le_one (𝓒.mathematicalPartitionFunction_pos kB T),
    mathematicalPartitionFunction]
  exact Finset.single_le_sum (f := fun j => Real.exp (-(T.β kB : ℝ) * 𝓒.energy j))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)

/-- Upstream: `CanonicalEnsemble.sum_probability_eq_one`. -/
lemma sum_probability_eq_one [Nonempty ι] (T : Temperature) :
    ∑ i : ι, 𝓒.probability kB T i = 1 := by
  unfold probability
  rw [← Finset.sum_div]
  exact div_self (𝓒.mathematicalPartitionFunction_pos kB T).ne'

/-- Upstream: `CanonicalEnsemble.probability_add`. -/
lemma probability_add (T : Temperature) (p : ι × ι₁) :
    (𝓒 + 𝓒₁).probability kB T p = 𝓒.probability kB T p.1 * 𝓒₁.probability kB T p.2 := by
  unfold probability
  rw [mathematicalPartitionFunction_add]
  change Real.exp (-(T.β kB : ℝ) * (𝓒.energy p.1 + 𝓒₁.energy p.2)) / _ = _
  rw [mul_add, Real.exp_add, div_mul_div_comm]

/-- Upstream: `CanonicalEnsemble.meanEnergy_add`. -/
lemma meanEnergy_add [Nonempty ι] [Nonempty ι₁] (T : Temperature) :
    (𝓒 + 𝓒₁).meanEnergy kB T = 𝓒.meanEnergy kB T + 𝓒₁.meanEnergy kB T := by
  unfold meanEnergy
  rw [Fintype.sum_prod_type]
  have hrow (i : ι) :
      ∑ j : ι₁, (𝓒.energy i + 𝓒₁.energy j) * (𝓒 + 𝓒₁).probability kB T (i, j) =
        𝓒.energy i * 𝓒.probability kB T i +
          𝓒.probability kB T i * 𝓒₁.meanEnergy kB T := by
    simp_rw [probability_add]
    have hsplit (j : ι₁) :
        (𝓒.energy i + 𝓒₁.energy j) * (𝓒.probability kB T i * 𝓒₁.probability kB T j) =
          (𝓒.energy i * 𝓒.probability kB T i) * 𝓒₁.probability kB T j +
            𝓒.probability kB T i * (𝓒₁.energy j * 𝓒₁.probability kB T j) := by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      𝓒₁.sum_probability_eq_one kB T, mul_one]
    rfl
  change ∑ i : ι, ∑ j : ι₁, (𝓒.energy i + 𝓒₁.energy j) * (𝓒 + 𝓒₁).probability kB T (i, j) = _
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul,
    𝓒.sum_probability_eq_one kB T, one_mul]
  rfl

/-- Upstream: `CanonicalEnsemble.entropy_nonneg`. -/
lemma entropy_nonneg [Nonempty ι] (T : Temperature) :
    0 ≤ 𝓒.shannonEntropy kB T := by
  have hsum : ∑ i : ι, 𝓒.probability kB T i * Real.log (𝓒.probability kB T i) ≤ 0 :=
    Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (𝓒.probability_nonneg kB T i)
        (Real.log_nonpos (𝓒.probability_nonneg kB T i) (𝓒.probability_le_one kB T i))
  unfold shannonEntropy
  nlinarith [kB.val_pos]

/-- Upstream: `CanonicalEnsemble.log_probability`. -/
lemma log_probability [Nonempty ι] (T : Temperature) (i : ι) :
    Real.log (𝓒.probability kB T i) =
      -(T.β kB : ℝ) * 𝓒.energy i - Real.log (𝓒.mathematicalPartitionFunction kB T) := by
  rw [probability, Real.log_div (Real.exp_pos _).ne'
    (𝓒.mathematicalPartitionFunction_pos kB T).ne', Real.log_exp]

/-- Upstream: `CanonicalEnsemble.log_partitionFunction`. -/
lemma log_partitionFunction [Nonempty ι] (T : Temperature) :
    Real.log (𝓒.partitionFunction kB T) =
      Real.log (𝓒.mathematicalPartitionFunction kB T) -
        (𝓒.dof : ℝ) * Real.log 𝓒.phaseSpaceunit := by
  rw [partitionFunction, Real.log_div (𝓒.mathematicalPartitionFunction_pos kB T).ne'
    (pow_pos 𝓒.hPos _).ne', Real.log_pow]

/-- Upstream: `CanonicalEnsemble.differentialEntropy_eq_kB_beta_meanEnergy_add_kB_log_mathZ`. -/
lemma differentialEntropy_eq_kB_beta_meanEnergy_add_kB_log_mathZ [Nonempty ι] (T : Temperature) :
    𝓒.differentialEntropy kB T =
      kB.val * (T.β kB : ℝ) * 𝓒.meanEnergy kB T +
        kB.val * Real.log (𝓒.mathematicalPartitionFunction kB T) := by
  unfold differentialEntropy meanEnergy
  simp_rw [𝓒.log_probability kB T]
  have hterm (i : ι) :
      𝓒.probability kB T i * (-(T.β kB : ℝ) * 𝓒.energy i -
        Real.log (𝓒.mathematicalPartitionFunction kB T)) =
      -(T.β kB : ℝ) * (𝓒.energy i * 𝓒.probability kB T i) -
        𝓒.probability kB T i * Real.log (𝓒.mathematicalPartitionFunction kB T) := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    𝓒.sum_probability_eq_one kB T, one_mul]
  ring

/-- Upstream: `CanonicalEnsemble.thermodynamicEntropy_eq_differentialEntropy_sub_correction`. -/
lemma thermodynamicEntropy_eq_differentialEntropy_sub_correction [Nonempty ι] (T : Temperature) :
    𝓒.thermodynamicEntropy kB T =
      𝓒.differentialEntropy kB T - kB.val * (𝓒.dof : ℝ) * Real.log 𝓒.phaseSpaceunit := by
  unfold thermodynamicEntropy differentialEntropy physicalProbability
  have hlog (i : ι) :
      Real.log (𝓒.probability kB T i * 𝓒.phaseSpaceunit ^ 𝓒.dof) =
        Real.log (𝓒.probability kB T i) + (𝓒.dof : ℝ) * Real.log 𝓒.phaseSpaceunit := by
    rw [Real.log_mul (𝓒.probability_pos kB T i).ne' (pow_pos 𝓒.hPos _).ne', Real.log_pow]
  simp_rw [hlog, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    𝓒.sum_probability_eq_one kB T, one_mul]
  ring

/-- Upstream: `CanonicalEnsemble.thermodynamicEntropy_eq_shannonEntropy`. -/
theorem thermodynamicEntropy_eq_shannonEntropy [IsDiscrete 𝓒] (T : Temperature) :
    𝓒.thermodynamicEntropy kB T = 𝓒.shannonEntropy kB T := by
  unfold thermodynamicEntropy shannonEntropy physicalProbability
  simp [IsDiscrete.dof_eq_zero (𝓒 := 𝓒), IsDiscrete.phase_space_unit_eq_one (𝓒 := 𝓒)]

/-- Fundamental thermodynamic identity `F = U - T S`.
Upstream: `CanonicalEnsemble.helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy`. -/
theorem helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy
    [Nonempty ι] (T : Temperature) (hT : 0 < T.val) :
    𝓒.helmholtzFreeEnergy kB T =
      𝓒.meanEnergy kB T - T.toReal * 𝓒.thermodynamicEntropy kB T := by
  have hTr : T.toReal ≠ 0 := by
    have hp : 0 < T.toReal := by exact_mod_cast hT
    exact hp.ne'
  have hkβT : T.toReal * (kB.val * (T.β kB : ℝ)) = 1 := by
    rw [Temperature.kB_mul_beta kB T hT, mul_one_div, div_self hTr]
  rw [helmholtzFreeEnergy, 𝓒.log_partitionFunction kB T,
    𝓒.thermodynamicEntropy_eq_differentialEntropy_sub_correction kB T,
    𝓒.differentialEntropy_eq_kB_beta_meanEnergy_add_kB_log_mathZ kB T]
  linear_combination 𝓒.meanEnergy kB T * hkβT

/-- Upstream: `CanonicalEnsemble.energyVariance_eq_meanSquareEnergy_sub_meanEnergy_sq`. -/
theorem energyVariance_eq_meanSquareEnergy_sub_meanEnergy_sq [Nonempty ι] (T : Temperature) :
    𝓒.energyVariance kB T = 𝓒.meanSquareEnergy kB T - (𝓒.meanEnergy kB T) ^ 2 := by
  unfold energyVariance meanSquareEnergy
  set U := 𝓒.meanEnergy kB T
  have hterm (i : ι) :
      (𝓒.energy i - U) ^ 2 * 𝓒.probability kB T i =
        (𝓒.energy i) ^ 2 * 𝓒.probability kB T i -
          2 * U * (𝓒.energy i * 𝓒.probability kB T i) +
          U ^ 2 * 𝓒.probability kB T i := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [𝓒.sum_probability_eq_one kB T]
  change _ - 2 * U * U + U ^ 2 * 1 = _
  ring

/-! ## C. β-parameterization and fluctuation-dissipation theorem -/

/-- Partition function `Z(b) = ∑ᵢ exp(-b Eᵢ)` as a function of real `b = β`.
Upstream: `CanonicalEnsemble.mathematicalPartitionFunctionBetaReal`. -/
noncomputable def mathematicalPartitionFunctionBetaReal (b : ℝ) : ℝ :=
  ∑ i : ι, Real.exp (-b * 𝓒.energy i)

/-- Numerator `∑ᵢ Eᵢ exp(-b Eᵢ)` of the mean energy.
Upstream: `CanonicalEnsemble.meanEnergyNumerator`. -/
noncomputable def meanEnergyNumerator (b : ℝ) : ℝ :=
  ∑ i : ι, 𝓒.energy i * Real.exp (-b * 𝓒.energy i)

/-- Boltzmann probability `exp(-b Eᵢ) / Z(b)` at real `b = β`.
Upstream: `CanonicalEnsemble.probabilityBetaReal`. -/
noncomputable def probabilityBetaReal (b : ℝ) (i : ι) : ℝ :=
  Real.exp (-b * 𝓒.energy i) / 𝓒.mathematicalPartitionFunctionBetaReal b

/-- Mean energy `U(b) = ∑ᵢ Eᵢ p_b(i)` at real `b = β`.
Upstream: `CanonicalEnsemble.meanEnergyBetaReal`. -/
noncomputable def meanEnergyBetaReal (b : ℝ) : ℝ :=
  ∑ i : ι, 𝓒.energy i * 𝓒.probabilityBetaReal b i

/-- Parametric mean energy as a function of real temperature `t`.
Upstream: `CanonicalEnsemble.meanEnergyT`. -/
noncomputable def meanEnergyT (t : ℝ) : ℝ :=
  𝓒.meanEnergyBetaReal (1 / (kB.val * t))

/-- Heat capacity `C_V = ∂U/∂T` at temperature `T`.
Upstream: `CanonicalEnsemble.heatCapacity`. -/
noncomputable def heatCapacity (T : Temperature) : ℝ :=
  deriv (𝓒.meanEnergyT kB) T.toReal

lemma mathematicalPartitionFunctionBetaReal_pos [Nonempty ι] (b : ℝ) :
    0 < 𝓒.mathematicalPartitionFunctionBetaReal b :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- `HasDerivAt` of `Z(b)`: `Z'(b) = -∑ᵢ Eᵢ exp(-b Eᵢ)`.
Upstream: `CanonicalEnsemble.deriv_mathematicalPartitionFunctionBetaReal`. -/
lemma hasDerivAt_mathematicalPartitionFunctionBetaReal (b : ℝ) :
    HasDerivAt 𝓒.mathematicalPartitionFunctionBetaReal (-𝓒.meanEnergyNumerator b) b := by
  unfold mathematicalPartitionFunctionBetaReal meanEnergyNumerator
  have hterm (i : ι) :
      HasDerivAt (fun x : ℝ => Real.exp (-x * 𝓒.energy i))
        (-(𝓒.energy i * Real.exp (-b * 𝓒.energy i))) b := by
    have hlin : HasDerivAt (fun x : ℝ => -x * 𝓒.energy i) (-𝓒.energy i) b := by
      simpa using (hasDerivAt_id b).neg.mul_const (𝓒.energy i)
    simpa [mul_comm, neg_mul] using hlin.exp
  simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum fun i _ => hterm i

/-- Upstream: `CanonicalEnsemble.deriv_mathematicalPartitionFunctionBetaReal`. -/
lemma deriv_mathematicalPartitionFunctionBetaReal (b : ℝ) :
    deriv 𝓒.mathematicalPartitionFunctionBetaReal b = -𝓒.meanEnergyNumerator b :=
  (𝓒.hasDerivAt_mathematicalPartitionFunctionBetaReal b).deriv

/-- Mean energy equals `-∂_b log Z(b)`.
Upstream: `CanonicalEnsemble.meanEnergy_eq_neg_deriv_log_mathZ_of_beta`. -/
theorem meanEnergyBetaReal_eq_neg_deriv_log_Z [Nonempty ι] (b : ℝ) :
    𝓒.meanEnergyBetaReal b =
      -deriv (fun x : ℝ => Real.log (𝓒.mathematicalPartitionFunctionBetaReal x)) b := by
  have hZ := (𝓒.hasDerivAt_mathematicalPartitionFunctionBetaReal b).log
    (𝓒.mathematicalPartitionFunctionBetaReal_pos b).ne'
  rw [hZ.deriv]
  unfold meanEnergyBetaReal probabilityBetaReal meanEnergyNumerator
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  ring

lemma hasDerivAt_meanEnergyNumerator (b : ℝ) :
    HasDerivAt 𝓒.meanEnergyNumerator
      (-(∑ i : ι, (𝓒.energy i) ^ 2 * Real.exp (-b * 𝓒.energy i))) b := by
  unfold meanEnergyNumerator
  have hterm (i : ι) :
      HasDerivAt (fun x : ℝ => 𝓒.energy i * Real.exp (-x * 𝓒.energy i))
        (-((𝓒.energy i) ^ 2 * Real.exp (-b * 𝓒.energy i))) b := by
    have hlin : HasDerivAt (fun x : ℝ => -x * 𝓒.energy i) (-𝓒.energy i) b := by
      simpa using (hasDerivAt_id b).neg.mul_const (𝓒.energy i)
    simpa [sq, mul_assoc, mul_comm, mul_left_comm] using hlin.exp.const_mul (𝓒.energy i)
  simpa [Finset.sum_neg_distrib] using HasDerivAt.fun_sum fun i _ => hterm i

/-- `∂U/∂b = U(b)² - ⟨E²⟩_b`. Upstream: `CanonicalEnsemble.deriv_meanEnergyBetaReal`. -/
lemma hasDerivAt_meanEnergyBetaReal [Nonempty ι] (b : ℝ) :
    HasDerivAt 𝓒.meanEnergyBetaReal
      ((𝓒.meanEnergyBetaReal b) ^ 2 -
        ∑ i : ι, (𝓒.energy i) ^ 2 * 𝓒.probabilityBetaReal b i) b := by
  have hZne : 𝓒.mathematicalPartitionFunctionBetaReal b ≠ 0 :=
    (𝓒.mathematicalPartitionFunctionBetaReal_pos b).ne'
  have hquot := (𝓒.hasDerivAt_meanEnergyNumerator b).div
    (𝓒.hasDerivAt_mathematicalPartitionFunctionBetaReal b) hZne
  have hfun : 𝓒.meanEnergyBetaReal =
      𝓒.meanEnergyNumerator / 𝓒.mathematicalPartitionFunctionBetaReal := by
    funext x
    unfold meanEnergyBetaReal probabilityBetaReal meanEnergyNumerator
    simp [Finset.sum_div, mul_div_assoc]
  have hU_eq : 𝓒.meanEnergyBetaReal b =
      𝓒.meanEnergyNumerator b / 𝓒.mathematicalPartitionFunctionBetaReal b :=
    congrFun hfun b
  have hderiv_eq :
      ((-(∑ i : ι, (𝓒.energy i) ^ 2 * Real.exp (-b * 𝓒.energy i))) *
          𝓒.mathematicalPartitionFunctionBetaReal b -
        𝓒.meanEnergyNumerator b * (-𝓒.meanEnergyNumerator b)) /
          (𝓒.mathematicalPartitionFunctionBetaReal b) ^ 2 =
        (𝓒.meanEnergyBetaReal b) ^ 2 -
          ∑ i : ι, (𝓒.energy i) ^ 2 * 𝓒.probabilityBetaReal b i := by
    rw [hU_eq]
    unfold probabilityBetaReal
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    set S := ∑ i : ι, (𝓒.energy i) ^ 2 * Real.exp (-b * 𝓒.energy i)
    field_simp [hZne]
    ring
  rw [← hderiv_eq, hfun]
  exact hquot

/-- Upstream: `CanonicalEnsemble.deriv_meanEnergyBetaReal`. -/
lemma deriv_meanEnergyBetaReal [Nonempty ι] (b : ℝ) :
    deriv 𝓒.meanEnergyBetaReal b =
      (𝓒.meanEnergyBetaReal b) ^ 2 -
        ∑ i : ι, (𝓒.energy i) ^ 2 * 𝓒.probabilityBetaReal b i :=
  (𝓒.hasDerivAt_meanEnergyBetaReal b).deriv

set_option maxHeartbeats 400000 in
/-- Fluctuation-dissipation theorem for finite canonical ensembles: `C_V = Var(E) / (k_B T²)`.
Upstream: `CanonicalEnsemble.fluctuation_dissipation_theorem_finite`. -/
theorem fluctuation_dissipation_theorem_finite [Nonempty ι] (T : Temperature) (hT : 0 < T.val) :
    𝓒.heatCapacity kB T = 𝓒.energyVariance kB T / (kB.val * T.toReal ^ 2) := by
  have hTr : 0 < T.toReal := by exact_mod_cast hT
  have hkT : kB.val * T.toReal ≠ 0 := mul_ne_zero kB.val_ne_zero hTr.ne'
  have hβ : HasDerivAt (fun t : ℝ => 1 / (kB.val * t))
      (-kB.val / (kB.val * T.toReal) ^ 2) T.toReal := by
    have hdiv := (hasDerivAt_const T.toReal (1 : ℝ)).div
      ((hasDerivAt_id T.toReal).const_mul kB.val) hkT
    refine hdiv.congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hprob (i : ι) :
      𝓒.probabilityBetaReal (1 / (kB.val * T.toReal)) i = 𝓒.probability kB T i := rfl
  have hU : 𝓒.meanEnergyBetaReal (1 / (kB.val * T.toReal)) = 𝓒.meanEnergy kB T := rfl
  have hcomp : HasDerivAt (𝓒.meanEnergyT kB)
      (((𝓒.meanEnergyBetaReal (1 / (kB.val * T.toReal))) ^ 2 -
          ∑ i : ι, (𝓒.energy i) ^ 2 * 𝓒.probabilityBetaReal (1 / (kB.val * T.toReal)) i) *
        (-kB.val / (kB.val * T.toReal) ^ 2)) T.toReal :=
    (𝓒.hasDerivAt_meanEnergyBetaReal (1 / (kB.val * T.toReal))).comp T.toReal hβ
  rw [heatCapacity, hcomp.deriv, hU]
  simp_rw [hprob]
  rw [𝓒.energyVariance_eq_meanSquareEnergy_sub_meanEnergy_sq kB T]
  unfold meanSquareEnergy
  field_simp [kB.val_ne_zero, hTr.ne']
  ring

end FiniteQuantities

/-! ## D. Bridges to `Landauer`, `WriteFluctuation` and `GibbsClausius` -/

section Bridges

variable {Ω : Type*} [Fintype Ω]

/-- The Physlib `BoltzmannConstant` of a `Landauer.ThermalBath`. -/
def bathBoltzmann (bath : Landauer.ThermalBath) : BoltzmannConstant :=
  ⟨bath.k, bath.hk⟩

/-- The Physlib `Temperature` of a `Landauer.ThermalBath`. -/
def bathTemperature (bath : Landauer.ThermalBath) : Temperature :=
  ⟨⟨bath.T, bath.hT.le⟩⟩

/-- Discrete canonical ensemble associated with an energy landscape `E : Ω → ℝ`. -/
def ofLandscape (E : Ω → ℝ) : CanonicalEnsemble Ω where
  energy := E
  dof := 0
  phaseSpaceunit := 1

instance (E : Ω → ℝ) : IsDiscrete (ofLandscape E) where
  dof_eq_zero := rfl
  phase_space_unit_eq_one := rfl

lemma bathTemperature_pos (bath : Landauer.ThermalBath) :
    0 < (bathTemperature bath).val := by
  exact_mod_cast bath.hT

/-- Physlib's inverse temperature `β` equals `1 / bath.kT`. -/
theorem beta_eq_inv_kT (bath : Landauer.ThermalBath) :
    ((bathTemperature bath).β (bathBoltzmann bath) : ℝ) = 1 / bath.kT := rfl

/-- Bridge: Physlib's canonical `partitionFunction` equals `WriteFluctuation.partition`. -/
theorem partitionFunction_eq_writeFluctuation (bath : Landauer.ThermalBath) (E : Ω → ℝ) :
    (ofLandscape E).partitionFunction (bathBoltzmann bath) (bathTemperature bath) =
      WriteFluctuation.partition bath E := by
  rw [partitionFunction_of_isDiscrete]
  unfold WriteFluctuation.partition WriteFluctuation.boltzmann
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  change -(1 / bath.kT) * E ω = -E ω / bath.kT
  ring

/-- Bridge: Physlib's canonical `probability` equals `(WriteFluctuation.gibbs bath E).prob`. -/
theorem probability_eq_gibbs [Nonempty Ω] (bath : Landauer.ThermalBath) (E : Ω → ℝ) (ω : Ω) :
    (ofLandscape E).probability (bathBoltzmann bath) (bathTemperature bath) ω =
      (WriteFluctuation.gibbs bath E).prob ω := by
  unfold probability mathematicalPartitionFunction WriteFluctuation.gibbs
    WriteFluctuation.partition WriteFluctuation.boltzmann
  dsimp only [ofLandscape]
  rw [beta_eq_inv_kT]
  congr 1
  · congr 1; ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; ring

/-- Bridge: Physlib's `meanEnergy` equals `GibbsClausius.stateEnergy` of the Gibbs state. -/
theorem meanEnergy_eq_stateEnergy [Nonempty Ω] (bath : Landauer.ThermalBath) (E : Ω → ℝ) :
    (ofLandscape E).meanEnergy (bathBoltzmann bath) (bathTemperature bath) =
      GibbsClausius.stateEnergy (WriteFluctuation.gibbs bath E) E := by
  unfold meanEnergy GibbsClausius.stateEnergy
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [probability_eq_gibbs]
  dsimp only [ofLandscape]
  ring

/-- Bridge: Physlib's `helmholtzFreeEnergy` equals `WriteFluctuation.freeEnergy`. -/
theorem helmholtzFreeEnergy_eq_freeEnergy (bath : Landauer.ThermalBath) (E : Ω → ℝ) :
    (ofLandscape E).helmholtzFreeEnergy (bathBoltzmann bath) (bathTemperature bath) =
      WriteFluctuation.freeEnergy bath E := by
  unfold helmholtzFreeEnergy WriteFluctuation.freeEnergy Landauer.ThermalBath.kT
  rw [partitionFunction_eq_writeFluctuation]
  have hk_eq : (bathBoltzmann bath).val = bath.k := rfl
  have hT_eq : (bathTemperature bath).toReal = bath.T := rfl
  rw [hk_eq, hT_eq]
  ring

/-- Bridge: Physlib's `thermodynamicEntropy` equals `Landauer.gibbsEntropy` of the Gibbs state. -/
theorem thermodynamicEntropy_eq_gibbsEntropy [Nonempty Ω]
    (bath : Landauer.ThermalBath) (E : Ω → ℝ) :
    (ofLandscape E).thermodynamicEntropy (bathBoltzmann bath) (bathTemperature bath) =
      Landauer.gibbsEntropy bath.k (WriteFluctuation.gibbs bath E) := by
  rw [thermodynamicEntropy_eq_shannonEntropy]
  unfold shannonEntropy Landauer.gibbsEntropy
  rw [Landauer.shannonEntropy_eq_neg_sum]
  have hsum : (∑ i : Ω, (ofLandscape E).probability (bathBoltzmann bath) (bathTemperature bath) i *
      Real.log ((ofLandscape E).probability (bathBoltzmann bath) (bathTemperature bath) i)) =
      ∑ i : Ω, (WriteFluctuation.gibbs bath E).prob i *
        Real.log ((WriteFluctuation.gibbs bath E).prob i) := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [probability_eq_gibbs]
  rw [hsum]
  dsimp only [bathBoltzmann]
  ring

/-- Bridge: `GibbsClausius.gibbsEntropy_gibbs` (`S = (U - F) / T`) follows directly from
Physlib's `helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy`. -/
theorem gibbsEntropy_gibbs_of_physlib [Nonempty Ω]
    (bath : Landauer.ThermalBath) (E : Ω → ℝ) :
    Landauer.gibbsEntropy bath.k (WriteFluctuation.gibbs bath E) =
      (GibbsClausius.stateEnergy (WriteFluctuation.gibbs bath E) E -
        WriteFluctuation.freeEnergy bath E) / bath.T := by
  have hF := (ofLandscape E).helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy
    (bathBoltzmann bath) (bathTemperature bath) (bathTemperature_pos bath)
  rw [helmholtzFreeEnergy_eq_freeEnergy, meanEnergy_eq_stateEnergy,
    thermodynamicEntropy_eq_gibbsEntropy] at hF
  change WriteFluctuation.freeEnergy bath E =
    GibbsClausius.stateEnergy (WriteFluctuation.gibbs bath E) E -
      bath.T * Landauer.gibbsEntropy bath.k (WriteFluctuation.gibbs bath E) at hF
  rw [eq_div_iff bath.hT.ne']
  linarith

end Bridges

end CanonicalEnsemble

end Unification.Physlib

#print axioms Unification.Physlib.BoltzmannConstant.val_pos
#print axioms Unification.Physlib.BoltzmannConstant.val_nonneg
#print axioms Unification.Physlib.BoltzmannConstant.val_ne_zero
#print axioms Unification.Physlib.Temperature.ext
#print axioms Unification.Physlib.Temperature.β_toReal
#print axioms Unification.Physlib.Temperature.β_ofβ
#print axioms Unification.Physlib.Temperature.ofβ_β
#print axioms Unification.Physlib.Temperature.beta_pos
#print axioms Unification.Physlib.Temperature.kB_mul_beta
#print axioms Unification.Physlib.CanonicalEnsemble.ext
#print axioms Unification.Physlib.CanonicalEnsemble.mathematicalPartitionFunction_pos
#print axioms Unification.Physlib.CanonicalEnsemble.partitionFunction_pos
#print axioms Unification.Physlib.CanonicalEnsemble.partitionFunction_of_isDiscrete
#print axioms Unification.Physlib.CanonicalEnsemble.mathematicalPartitionFunction_add
#print axioms Unification.Physlib.CanonicalEnsemble.partitionFunction_add
#print axioms Unification.Physlib.CanonicalEnsemble.helmholtzFreeEnergy_add
#print axioms Unification.Physlib.CanonicalEnsemble.probability_pos
#print axioms Unification.Physlib.CanonicalEnsemble.probability_nonneg
#print axioms Unification.Physlib.CanonicalEnsemble.probability_le_one
#print axioms Unification.Physlib.CanonicalEnsemble.sum_probability_eq_one
#print axioms Unification.Physlib.CanonicalEnsemble.probability_add
#print axioms Unification.Physlib.CanonicalEnsemble.meanEnergy_add
#print axioms Unification.Physlib.CanonicalEnsemble.entropy_nonneg
#print axioms Unification.Physlib.CanonicalEnsemble.log_probability
#print axioms Unification.Physlib.CanonicalEnsemble.log_partitionFunction
#print axioms Unification.Physlib.CanonicalEnsemble.differentialEntropy_eq_kB_beta_meanEnergy_add_kB_log_mathZ
#print axioms Unification.Physlib.CanonicalEnsemble.thermodynamicEntropy_eq_differentialEntropy_sub_correction
#print axioms Unification.Physlib.CanonicalEnsemble.thermodynamicEntropy_eq_shannonEntropy
#print axioms Unification.Physlib.CanonicalEnsemble.helmholtzFreeEnergy_eq_meanEnergy_sub_temp_mul_thermodynamicEntropy
#print axioms Unification.Physlib.CanonicalEnsemble.energyVariance_eq_meanSquareEnergy_sub_meanEnergy_sq
#print axioms Unification.Physlib.CanonicalEnsemble.mathematicalPartitionFunctionBetaReal_pos
#print axioms Unification.Physlib.CanonicalEnsemble.hasDerivAt_mathematicalPartitionFunctionBetaReal
#print axioms Unification.Physlib.CanonicalEnsemble.deriv_mathematicalPartitionFunctionBetaReal
#print axioms Unification.Physlib.CanonicalEnsemble.meanEnergyBetaReal_eq_neg_deriv_log_Z
#print axioms Unification.Physlib.CanonicalEnsemble.hasDerivAt_meanEnergyNumerator
#print axioms Unification.Physlib.CanonicalEnsemble.hasDerivAt_meanEnergyBetaReal
#print axioms Unification.Physlib.CanonicalEnsemble.deriv_meanEnergyBetaReal
#print axioms Unification.Physlib.CanonicalEnsemble.fluctuation_dissipation_theorem_finite
#print axioms Unification.Physlib.CanonicalEnsemble.bathTemperature_pos
#print axioms Unification.Physlib.CanonicalEnsemble.beta_eq_inv_kT
#print axioms Unification.Physlib.CanonicalEnsemble.partitionFunction_eq_writeFluctuation
#print axioms Unification.Physlib.CanonicalEnsemble.probability_eq_gibbs
#print axioms Unification.Physlib.CanonicalEnsemble.meanEnergy_eq_stateEnergy
#print axioms Unification.Physlib.CanonicalEnsemble.helmholtzFreeEnergy_eq_freeEnergy
#print axioms Unification.Physlib.CanonicalEnsemble.thermodynamicEntropy_eq_gibbsEntropy
#print axioms Unification.Physlib.CanonicalEnsemble.gibbsEntropy_gibbs_of_physlib
