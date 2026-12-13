import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Registration

/-!
# Landauer's Principle from the Second Law of Thermodynamics

This module derives Landauer's bound `Q ≥ k_B T ln 2` per erased or registered bit
from a single physical principle — the Second Law of Thermodynamics (Clausius
inequality for a finite statistical memory coupled to a single thermal bath) — so that
the `Registrar.landauer` field of `Unification.Registration` becomes a proved theorem
rather than an unproved hypothesis.

## Physical principle entered as a hypothesis
- **Second Law of Thermodynamics (Clausius 1865)**: for any thermodynamic transition of
  a finite memory `Ω` from initial distribution `p` to final distribution `q` delivering
  heat `Q` to a single thermal bath at temperature `T > 0`, the total entropy production
  is nonnegative (`ThermodynamicProcess.second_law`):
  `ΔS_system + ΔS_bath ≥ 0`, with `ΔS_system = k_B (S(q) - S(p))` and `ΔS_bath = Q / T`.
  This is the **only** physical law field in the file.

## Main results
- **(G1) Finite Shannon/Gibbs entropy facts**:
  `shannonEntropy_nonneg`, `shannonEntropy_le_log_card`, `shannonEntropy_pointMass`,
  `shannonEntropy_uniformOn`, `shannonEntropy_uniform`, `shannonEntropy_uniform_fin`,
  `shannonEntropy_uniformBit`, and the corresponding `gibbsEntropy_*` lemmas, together
  with bijection invariance (`shannonEntropy_mapEquiv`), product additivity
  (`shannonEntropy_prod`, `shannonEntropy_pi`, `shannonEntropy_uniformBits`), and
  reversible-copy invariance (`shannonEntropy_copyDist`).
- **(G2) Landauer's bound for a single bit (Landauer 1961, IBM J. Res. Dev. 5:183)**:
  `landauer_bit_erasure` and `landauer_two_state_erasure` prove that erasing a uniformly
  distributed 2-state memory to a point mass delivers heat `Q ≥ k_B T ln 2` to the bath.
- **(G3) General and multi-bit erasure**:
  `heat_ge_of_second_law` proves `Q ≥ k_B T (S(p) - S(q))` for any transition `p ↦ q`;
  `product_erasure_heat_ge` and `landauer_m_bit_erasure` prove that erasing `m`
  independent uniform bits (`2^m` states) to a point mass delivers `Q ≥ m k_B T ln 2`.
- **(G4) Reset-cycle registration (Bennett 1982, Int. J. Theor. Phys. 21:905) and
  construction of `Unification.Registration.Registrar`**:
  a one-bit write-and-reset cycle (`RegistrationCycle`, `BitRegistrationCycle`) has
  `Q_write ≥ 0` (from Clausius applied to the zero-entropy-change copy onto a blank
  cell) and `Q_reset ≥ k_B T ln 2` (from Clausius applied to resetting the cell), so
  `kT * Real.log 2 ≤ cellHeat` (`BitRegistrationCycle.totalHeat_ge_landauer`,
  `MemoryRegistrarModel.cellHeat_ge_landauer`). `MemoryRegistrarModel.toRegistrar` and
  `exists_registrar_of_second_law` construct `Unification.Registration.Registrar` directly
  from the Second Law.
-/

namespace Unification.Landauer

open Finset Filter
open scoped BigOperators

/-! ### Section 1: Finite probability distributions -/

/-- A probability distribution on a finite memory state space `Ω`. -/
structure ProbDist (Ω : Type*) [Fintype Ω] where
  /-- Probability assigned to each microstate `ω : Ω`. -/
  prob : Ω → ℝ
  /-- Nonnegativity of microstate probabilities. -/
  nonneg : ∀ ω : Ω, 0 ≤ prob ω
  /-- Normalization: microstate probabilities sum to `1`. -/
  sum_eq_one : ∑ ω : Ω, prob ω = 1

namespace ProbDist

variable {Ω Ω₁ Ω₂ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

@[ext]
theorem ext {p q : ProbDist Ω} (h : ∀ ω, p.prob ω = q.prob ω) : p = q := by
  cases p
  cases q
  simp only [mk.injEq]
  exact funext h

/-- Every microstate probability in a finite probability distribution is at most `1`. -/
theorem prob_le_one (p : ProbDist Ω) (ω : Ω) : p.prob ω ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ ω)

/-- Any finite type carrying a probability distribution has positive cardinality. -/
theorem card_pos (p : ProbDist Ω) : 0 < Fintype.card Ω := by
  by_contra h
  have hzero : Fintype.card Ω = 0 := Nat.eq_zero_of_not_pos h
  have : IsEmpty Ω := Fintype.card_eq_zero_iff.mp hzero
  have hsum := p.sum_eq_one
  simp at hsum

/-- Real-valued positivity of `|Ω|` for any space carrying a probability distribution. -/
theorem card_pos_real (p : ProbDist Ω) : (0 : ℝ) < (Fintype.card Ω : ℝ) :=
  Nat.cast_pos.mpr p.card_pos

/-- Point mass (Dirac delta) concentrated on a single memory state `ω₀ : Ω`. -/
def pointMass [DecidableEq Ω] (ω₀ : Ω) : ProbDist Ω where
  prob ω := if ω = ω₀ then 1 else 0
  nonneg ω := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Uniform distribution supported on a nonempty finite subset `s : Finset Ω`. -/
noncomputable def uniformOn [DecidableEq Ω] (s : Finset Ω) (hs : s.Nonempty) : ProbDist Ω where
  prob ω := if ω ∈ s then (s.card : ℝ)⁻¹ else 0
  nonneg ω := by
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  sum_eq_one := by
    have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
    simp [Finset.sum_ite_mem, Finset.univ_inter, hcard]

/-- Uniform distribution over the full finite state space `Ω`. -/
noncomputable def uniform [Nonempty Ω] : ProbDist Ω where
  prob _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_eq_one := by
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

/-- Uniform distribution on a single binary memory cell (`Bool`, 2 states). -/
noncomputable def uniformBit : ProbDist Bool := uniform

/-- Pushforward of a probability distribution along an equivalence of state spaces. -/
def mapEquiv (e : Ω₁ ≃ Ω₂) (p : ProbDist Ω₁) : ProbDist Ω₂ where
  prob ω₂ := p.prob (e.symm ω₂)
  nonneg ω₂ := p.nonneg (e.symm ω₂)
  sum_eq_one := by
    rw [← p.sum_eq_one]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Independent product distribution of `p` on `Ω₁` and `q` on `Ω₂`. -/
def prod (p : ProbDist Ω₁) (q : ProbDist Ω₂) : ProbDist (Ω₁ × Ω₂) where
  prob x := p.prob x.1 * q.prob x.2
  nonneg x := mul_nonneg (p.nonneg x.1) (q.nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.sum_eq_one, mul_one]
    exact p.sum_eq_one

/-- Independent product distribution over `m` finite subsystems `Ω : Fin m → Type*`. -/
def pi {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
    (p : ∀ i, ProbDist (Ω i)) : ProbDist (∀ i, Ω i) where
  prob x := ∏ i : Fin m, (p i).prob (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (p i).nonneg (x i)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i ω => (p i).prob ω)]
    simp only [ProbDist.sum_eq_one, Finset.prod_const_one]

/-- Product distribution of `m` independent uniformly distributed binary cells
    (state space `Fin m → Bool` of cardinality `2 ^ m`). -/
noncomputable def uniformBits (m : ℕ) : ProbDist (Fin m → Bool) :=
  pi (fun _ : Fin m => uniformBit)

/-- The `m`-bit uniform product distribution equals the uniform distribution on
    `Fin m → Bool` (`2 ^ m` states). -/
theorem uniformBits_eq_uniform (m : ℕ) :
    uniformBits m = (uniform : ProbDist (Fin m → Bool)) := by
  ext x
  simp [uniformBits, pi, uniformBit, uniform]

/-- Joint distribution on `Ω × Ω` obtained by copying a source state distributed as `p`
    into a memory cell: `P(x, y) = p(x) δ_{y, x}` (Bennett 1982). -/
def copyDist [DecidableEq Ω] (p : ProbDist Ω) : ProbDist (Ω × Ω) where
  prob x := if x.2 = x.1 then p.prob x.1 else 0
  nonneg x := by
    split_ifs
    · exact p.nonneg x.1
    · exact le_rfl
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp [p.sum_eq_one]

end ProbDist

/-! ### Section 2: (G1) Shannon and Gibbs entropy -/

section Entropy

variable {Ω Ω₁ Ω₂ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

/-- Dimensionless Shannon entropy (natural logarithm) of a finite probability distribution:
    `S(p) = ∑ ω, Real.negMulLog (p ω) = - ∑ ω, p ω * Real.log (p ω)`. -/
noncomputable def shannonEntropy (p : ProbDist Ω) : ℝ :=
  ∑ ω : Ω, Real.negMulLog (p.prob ω)

/-- Entropy in bits of a finite distribution, obtained by dividing its entropy in nats by `ln 2`. -/
noncomputable def shannonEntropyBits (p : ProbDist Ω) : ℝ :=
  shannonEntropy p / Real.log 2

/-- Explicit negative-sum formula `S(p) = - ∑ ω, p(ω) log p(ω)`. -/
theorem shannonEntropy_eq_neg_sum (p : ProbDist Ω) :
    shannonEntropy p = - ∑ ω : Ω, p.prob ω * Real.log (p.prob ω) := by
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Real.negMulLog_def]
  ring

/-- Physical Gibbs entropy `S_G(p) = k_B S(p)` with Boltzmann constant `k`. -/
noncomputable def gibbsEntropy (k : ℝ) (p : ProbDist Ω) : ℝ :=
  k * shannonEntropy p

/-- (G1) Nonnegativity of Shannon entropy: `0 ≤ S(p)` for every distribution `p`. -/
theorem shannonEntropy_nonneg (p : ProbDist Ω) : 0 ≤ shannonEntropy p :=
  Finset.sum_nonneg fun ω _ => Real.negMulLog_nonneg (p.nonneg ω) (p.prob_le_one ω)

/-- (G1) Upper bound on Shannon entropy: `S(p) ≤ log |Ω|` for every distribution `p`. -/
theorem shannonEntropy_le_log_card (p : ProbDist Ω) :
    shannonEntropy p ≤ Real.log (Fintype.card Ω : ℝ) := by
  set n : ℝ := (Fintype.card Ω : ℝ)
  have hn : 0 < n := p.card_pos_real
  have hsum :
      ∑ ω : Ω, Real.negMulLog (n * p.prob ω) ≤ ∑ ω : Ω, (1 - n * p.prob ω) :=
    Finset.sum_le_sum fun ω _ =>
      Real.negMulLog_le_one_sub_self (mul_nonneg hn.le (p.nonneg ω))
  have hlhs :
      ∑ ω : Ω, Real.negMulLog (n * p.prob ω) = n * (shannonEntropy p - Real.log n) := by
    simp_rw [Real.negMulLog_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, p.sum_eq_one, one_mul]
    unfold shannonEntropy
    rw [Real.negMulLog_def]
    ring
  have hrhs : ∑ ω : Ω, (1 - n * p.prob ω) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum, p.sum_eq_one, mul_one]
    simp [n]
  rw [hlhs, hrhs] at hsum
  nlinarith

/-- (G1) The Shannon entropy of a point mass is `0`. -/
theorem shannonEntropy_pointMass [DecidableEq Ω] (ω₀ : Ω) :
    shannonEntropy (ProbDist.pointMass ω₀) = 0 := by
  unfold shannonEntropy ProbDist.pointMass
  refine Finset.sum_eq_zero fun ω _ => ?_
  dsimp only
  split_ifs <;> simp

/-- (G1) The Shannon entropy of the uniform distribution on a nonempty subset `s` of size
    `m = s.card` is `Real.log m`. -/
theorem shannonEntropy_uniformOn [DecidableEq Ω] (s : Finset Ω) (hs : s.Nonempty) :
    shannonEntropy (ProbDist.uniformOn s hs) = Real.log (s.card : ℝ) := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  unfold shannonEntropy ProbDist.uniformOn
  dsimp only
  have hite : ∀ ω : Ω,
      Real.negMulLog (if ω ∈ s then (s.card : ℝ)⁻¹ else 0) =
        if ω ∈ s then Real.negMulLog (s.card : ℝ)⁻¹ else 0 := by
    intro ω
    split_ifs <;> simp
  simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [Real.negMulLog, Real.log_inv]
  field_simp [hcard]

/-- (G1) The Shannon entropy of the uniform distribution on a nonempty finite state space
    `Ω` is `Real.log |Ω|`. -/
theorem shannonEntropy_uniform [Nonempty Ω] :
    shannonEntropy (ProbDist.uniform (Ω := Ω)) = Real.log (Fintype.card Ω : ℝ) := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold shannonEntropy ProbDist.uniform
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp [hcard]

/-- (G1) The Shannon entropy of the uniform distribution on `Fin m` (`m ≠ 0`) is `Real.log m`. -/
theorem shannonEntropy_uniform_fin (m : ℕ) [NeZero m] :
    shannonEntropy (ProbDist.uniform (Ω := Fin m)) = Real.log (m : ℝ) := by
  rw [shannonEntropy_uniform]
  simp

/-- (G1) The Shannon entropy of a uniform binary cell (`Bool`) is `Real.log 2`. -/
theorem shannonEntropy_uniformBit :
    shannonEntropy ProbDist.uniformBit = Real.log 2 := by
  unfold ProbDist.uniformBit
  rw [shannonEntropy_uniform]
  norm_num

/-- Nonnegativity of Gibbs entropy for `k ≥ 0`. -/
theorem gibbsEntropy_nonneg {k : ℝ} (hk : 0 ≤ k) (p : ProbDist Ω) :
    0 ≤ gibbsEntropy k p :=
  mul_nonneg hk (shannonEntropy_nonneg p)

/-- Upper bound on Gibbs entropy: `S_G(p) ≤ k log |Ω|` for `k ≥ 0`. -/
theorem gibbsEntropy_le_mul_log_card {k : ℝ} (hk : 0 ≤ k) (p : ProbDist Ω) :
    gibbsEntropy k p ≤ k * Real.log (Fintype.card Ω : ℝ) :=
  mul_le_mul_of_nonneg_left (shannonEntropy_le_log_card p) hk

/-- Gibbs entropy of a point mass is `0`. -/
theorem gibbsEntropy_pointMass [DecidableEq Ω] (k : ℝ) (ω₀ : Ω) :
    gibbsEntropy k (ProbDist.pointMass ω₀) = 0 := by
  simp [gibbsEntropy, shannonEntropy_pointMass]

/-- Gibbs entropy of a uniform distribution on a nonempty subset `s` is `k log |s|`. -/
theorem gibbsEntropy_uniformOn [DecidableEq Ω] (k : ℝ) (s : Finset Ω) (hs : s.Nonempty) :
    gibbsEntropy k (ProbDist.uniformOn s hs) = k * Real.log (s.card : ℝ) := by
  simp [gibbsEntropy, shannonEntropy_uniformOn]

/-- Gibbs entropy of a uniform binary cell is `k log 2`. -/
theorem gibbsEntropy_uniformBit (k : ℝ) :
    gibbsEntropy k ProbDist.uniformBit = k * Real.log 2 := by
  simp [gibbsEntropy, shannonEntropy_uniformBit]

/-- Invariance of Shannon entropy under bijections of the finite state space. -/
theorem shannonEntropy_mapEquiv (e : Ω₁ ≃ Ω₂) (p : ProbDist Ω₁) :
    shannonEntropy (p.mapEquiv e) = shannonEntropy p := by
  unfold shannonEntropy ProbDist.mapEquiv
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-- Additivity of Shannon entropy for independent binary product distributions:
    `S(p × q) = S(p) + S(q)`. -/
theorem shannonEntropy_prod (p : ProbDist Ω₁) (q : ProbDist Ω₂) :
    shannonEntropy (p.prod q) = shannonEntropy p + shannonEntropy q := by
  unfold shannonEntropy ProbDist.prod
  dsimp only
  rw [Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.sum_mul, q.sum_eq_one, one_mul]
  · simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

/-- Additivity of Shannon entropy for `m`-fold independent product distributions:
    `S(∏ᵢ pᵢ) = ∑ᵢ S(pᵢ)`. -/
theorem shannonEntropy_pi :
    ∀ {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] (p : ∀ i, ProbDist (Ω i)),
      shannonEntropy (ProbDist.pi p) = ∑ i : Fin m, shannonEntropy (p i)
  | 0, Ω, _, p => by
      simp [shannonEntropy, ProbDist.pi]
  | m + 1, Ω, _, p => by
      let e : Ω 0 × (∀ i : Fin m, Ω i.succ) ≃ ∀ i : Fin (m + 1), Ω i := Fin.consEquiv Ω
      have hEq :
          ProbDist.pi p =
            ((p 0).prod (ProbDist.pi fun i : Fin m => p i.succ)).mapEquiv e := by
        ext x
        change ∏ i : Fin (m + 1), (p i).prob (x i) =
          (p 0).prob (e.symm x).1 * ∏ i : Fin m, (p i.succ).prob ((e.symm x).2 i)
        rw [Fin.prod_univ_succ]
        rfl
      rw [hEq, shannonEntropy_mapEquiv, shannonEntropy_prod,
        shannonEntropy_pi (fun i : Fin m => p i.succ), Fin.sum_univ_succ]

/-- The Shannon entropy of `m` independent uniform bits is `m * Real.log 2`. -/
theorem shannonEntropy_uniformBits (m : ℕ) :
    shannonEntropy (ProbDist.uniformBits m) = (m : ℝ) * Real.log 2 := by
  unfold ProbDist.uniformBits
  rw [shannonEntropy_pi]
  simp [shannonEntropy_uniformBit]

/-- Copying a source distribution `p` into a memory cell leaves the joint entropy equal
    to `S(p)` (Bennett 1982). -/
theorem shannonEntropy_copyDist [DecidableEq Ω] (p : ProbDist Ω) :
    shannonEntropy (ProbDist.copyDist p) = shannonEntropy p := by
  unfold shannonEntropy ProbDist.copyDist
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hite : ∀ b : Ω,
      Real.negMulLog (if b = a then p.prob a else 0) =
        if b = a then Real.negMulLog (p.prob a) else 0 := by
    intro b
    split_ifs <;> simp
  simp_rw [hite]
  simp

/-- Pairing a source distribution `p` with a blank (point-mass) memory cell has joint
    entropy `S(p)`. -/
theorem shannonEntropy_prod_pointMass [DecidableEq Ω] (p : ProbDist Ω) (blank : Ω) :
    shannonEntropy (p.prod (ProbDist.pointMass blank)) = shannonEntropy p := by
  rw [shannonEntropy_prod, shannonEntropy_pointMass, add_zero]

end Entropy

/-! ### Section 3: Thermal bath and the Second Law (Clausius inequality) -/

/-- A thermal bath at temperature `T > 0` with Boltzmann constant `k > 0`.
    Contains only the positive scale parameters of the reservoir. -/
structure ThermalBath where
  /-- Boltzmann constant `k_B`. -/
  k : ℝ
  /-- Absolute temperature `T` of the thermal bath. -/
  T : ℝ
  /-- Positivity of Boltzmann's constant (`k_B > 0`). -/
  hk : 0 < k
  /-- Positivity of the bath temperature (`T > 0`). -/
  hT : 0 < T

namespace ThermalBath

/-- Thermal energy scale `k_B T` of the bath. -/
def kT (bath : ThermalBath) : ℝ := bath.k * bath.T

/-- Positivity of the thermal energy scale `k_B T > 0`. -/
theorem kT_pos (bath : ThermalBath) : 0 < bath.kT :=
  mul_pos bath.hk bath.hT

/-- Entropy change of the bath when heat `Q` is delivered to it: `ΔS_bath = Q / T`
    (Clausius 1865). -/
noncomputable def entropyChange (bath : ThermalBath) (Q : ℝ) : ℝ :=
  Q / bath.T

end ThermalBath

/-- Multiplying entropy in bits by `kT * ln 2` gives `kT` times the entropy in nats. -/
theorem landauer_mul_shannonEntropyBits {α : Type*} [Fintype α]
    (bath : ThermalBath) (p : ProbDist α) :
    bath.kT * Real.log 2 * shannonEntropyBits p = bath.kT * shannonEntropy p := by
  unfold shannonEntropyBits
  field_simp [(Real.log_pos one_lt_two).ne']

/-- A thermodynamic transition of a finite memory `Ω` from `initial` to `final`,
    delivering heat `heat` (`Q`) to a single thermal bath `bath`.

    The sole physical principle field in this module is `second_law`, expressing the
    Clausius inequality (Clausius 1865): `ΔS_system + ΔS_bath ≥ 0` with
    `ΔS_system = k_B (S(final) - S(initial))` and `ΔS_bath = Q / T`. -/
structure ThermodynamicProcess {Ω : Type*} [Fintype Ω] (bath : ThermalBath) where
  /-- Initial probability distribution over the memory states `Ω`. -/
  initial : ProbDist Ω
  /-- Final probability distribution over the memory states `Ω`. -/
  final : ProbDist Ω
  /-- Heat `Q` delivered to the thermal bath during the transition. -/
  heat : ℝ
  /-- Second Law of Thermodynamics (Clausius inequality, Clausius 1865):
      for a system exchanging heat `Q` with a single bath at temperature `T > 0`,
      total entropy production is nonnegative: `ΔS_system + Q / T ≥ 0`. -/
  second_law :
    gibbsEntropy bath.k final - gibbsEntropy bath.k initial + bath.entropyChange heat ≥ 0

/-! ### Section 4: (G2) & (G3) Landauer's bound and general / multi-bit erasure -/

section Erasure

variable {Ω : Type*} [Fintype Ω]

/-- (G3) General erasure / transition heat bound derived from the Second Law
    (Clausius 1865; Landauer 1961, IBM J. Res. Dev. 5:183):
    mapping `initial` to `final` delivers heat `Q ≥ k_B T (S(initial) - S(final))`
    to the bath. -/
theorem heat_ge_of_second_law {bath : ThermalBath} (proc : ThermodynamicProcess (Ω := Ω) bath) :
    bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final) ≤ proc.heat := by
  have h2 := proc.second_law
  unfold gibbsEntropy ThermalBath.entropyChange at h2
  have hmul :
      0 ≤ bath.T *
        (bath.k * shannonEntropy proc.final - bath.k * shannonEntropy proc.initial +
          proc.heat / bath.T) :=
    mul_nonneg bath.hT.le h2
  have hTne : bath.T ≠ 0 := bath.hT.ne'
  have hsimp :
      bath.T *
          (bath.k * shannonEntropy proc.final - bath.k * shannonEntropy proc.initial +
            proc.heat / bath.T) =
        proc.heat - bath.kT * (shannonEntropy proc.initial - shannonEntropy proc.final) := by
    unfold ThermalBath.kT
    field_simp [hTne]
    ring
  linarith

/-- Explicit `k * T * (S(p) - S(q)) ≤ Q` form of `heat_ge_of_second_law`. -/
theorem heat_ge_k_mul_T_mul_entropy_drop {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) :
    bath.k * bath.T * (shannonEntropy proc.initial - shannonEntropy proc.final) ≤ proc.heat :=
  heat_ge_of_second_law proc

/-- Entropy production is nonnegative once the heat meets the entropy drop.
    This is the converse bookkeeping identity for `heat_ge_of_second_law`: a transition
    whose heat is at least `k_B T (S(initial) - S(final))` satisfies the Clausius field.
    `Unification.GibbsClausius` supplies that heat bound from the Kullback–Leibler gap
    for Gibbs relaxation and for detailed-balance protocols. -/
theorem second_law_of_heat_ge_entropy_drop {bath : ThermalBath}
    (initial final : ProbDist Ω) {heat : ℝ}
    (hQ : bath.kT * (shannonEntropy initial - shannonEntropy final) ≤ heat) :
    gibbsEntropy bath.k final - gibbsEntropy bath.k initial + bath.entropyChange heat ≥ 0 := by
  unfold gibbsEntropy ThermalBath.entropyChange
  have hrew :
      bath.k * shannonEntropy final - bath.k * shannonEntropy initial + heat / bath.T =
        (heat - bath.kT * (shannonEntropy initial - shannonEntropy final)) / bath.T := by
    unfold ThermalBath.kT
    field_simp [bath.hT.ne']
    ring
  rw [hrew]
  exact div_nonneg (sub_nonneg.mpr hQ) bath.hT.le

/-- Erasing any distribution `initial` to a deterministic point mass `ω₀` delivers heat
    at least `k_B T S(initial)` to the bath (Landauer 1961, IBM J. Res. Dev. 5:183). -/
theorem erasure_to_pointMass_heat_ge [DecidableEq Ω] {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) (ω₀ : Ω)
    (hfinal : proc.final = ProbDist.pointMass ω₀) :
    bath.kT * shannonEntropy proc.initial ≤ proc.heat := by
  have h := heat_ge_of_second_law proc
  rw [hfinal, shannonEntropy_pointMass, sub_zero] at h
  exact h

/-- (G2) Landauer's principle for a single bit (Landauer 1961, IBM J. Res. Dev. 5:183):
    erasing a uniformly distributed binary memory cell (`Bool`) to a point mass `b₀`
    delivers heat `Q ≥ k_B T ln 2` to the thermal bath. -/
theorem landauer_bit_erasure {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Bool) bath) (b₀ : Bool)
    (hinit : proc.initial = ProbDist.uniformBit)
    (hfinal : proc.final = ProbDist.pointMass b₀) :
    bath.kT * Real.log 2 ≤ proc.heat := by
  have h := erasure_to_pointMass_heat_ge proc b₀ hfinal
  rw [hinit, shannonEntropy_uniformBit] at h
  exact h

/-- (G2) Landauer's principle for any two-state memory `Ω` (`|Ω| = 2`):
    erasing the uniform distribution on `Ω` to any point mass `ω₀` delivers heat
    `Q ≥ k_B T ln 2` to the bath (Landauer 1961, IBM J. Res. Dev. 5:183). -/
theorem landauer_two_state_erasure [DecidableEq Ω] [Nonempty Ω]
    (hcard : Fintype.card Ω = 2) {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) (ω₀ : Ω)
    (hinit : proc.initial = ProbDist.uniform)
    (hfinal : proc.final = ProbDist.pointMass ω₀) :
    bath.kT * Real.log 2 ≤ proc.heat := by
  have h := erasure_to_pointMass_heat_ge proc ω₀ hfinal
  rw [hinit, shannonEntropy_uniform, hcard] at h
  simpa using h

/-- (G3) Erasing an `m`-fold independent product distribution `∏ᵢ pᵢ` to a point mass
    delivers heat at least `k_B T ∑ᵢ S(pᵢ)` to the bath. -/
theorem product_erasure_heat_ge {m : ℕ} {Ωs : Fin m → Type*}
    [∀ i, Fintype (Ωs i)] [∀ i, DecidableEq (Ωs i)] {bath : ThermalBath}
    (p : ∀ i, ProbDist (Ωs i)) (x₀ : ∀ i, Ωs i)
    (proc : ThermodynamicProcess (Ω := ∀ i, Ωs i) bath)
    (hinit : proc.initial = ProbDist.pi p)
    (hfinal : proc.final = ProbDist.pointMass x₀) :
    bath.kT * (∑ i : Fin m, shannonEntropy (p i)) ≤ proc.heat := by
  have h := erasure_to_pointMass_heat_ge proc x₀ hfinal
  rw [hinit, shannonEntropy_pi] at h
  exact h

/-- (G3) Erasing `m` independent uniformly distributed bits (product distribution on
    `2^m` states `Fin m → Bool`) to a point mass delivers heat `Q ≥ m k_B T ln 2`
    (Landauer 1961, IBM J. Res. Dev. 5:183). -/
theorem landauer_m_bit_erasure (m : ℕ) {bath : ThermalBath}
    (x₀ : Fin m → Bool) (proc : ThermodynamicProcess (Ω := Fin m → Bool) bath)
    (hinit : proc.initial = ProbDist.uniformBits m)
    (hfinal : proc.final = ProbDist.pointMass x₀) :
    (m : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat := by
  have h := erasure_to_pointMass_heat_ge proc x₀ hfinal
  rw [hinit, shannonEntropy_uniformBits] at h
  linarith

/-- (G3) Erasing the uniform distribution on any state space `Ω` of size `2^m` to a
    point mass delivers heat `Q ≥ m k_B T ln 2`. -/
theorem landauer_uniform_pow_two_erasure [DecidableEq Ω] [Nonempty Ω]
    {m : ℕ} (hcard : Fintype.card Ω = 2 ^ m) {bath : ThermalBath}
    (proc : ThermodynamicProcess (Ω := Ω) bath) (ω₀ : Ω)
    (hinit : proc.initial = ProbDist.uniform)
    (hfinal : proc.final = ProbDist.pointMass ω₀) :
    (m : ℝ) * (bath.kT * Real.log 2) ≤ proc.heat := by
  have h := erasure_to_pointMass_heat_ge proc ω₀ hfinal
  rw [hinit, shannonEntropy_uniform, hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  linarith

end Erasure

/-! ### Section 5: (G4) Reset-cycle registration (Bennett 1982) and `Registrar` construction -/

/-- A complete write-and-reset registration cycle for a memory cell with state space `Ω`
    coupled to a thermal bath `bath`, following Bennett (1982, Int. J. Theor. Phys. 21:905)
    and Landauer (1961, IBM J. Res. Dev. 5:183):

    1. **Write (copy) stage (`write`)**: an incoming event distributed as `eventDist` is
       copied into a blank memory cell prepared in reference state `blank`, taking the
       joint `(Source × Memory)` distribution from `eventDist × δ_blank` to
       `copyDist eventDist`. Because the joint entropy is unchanged, the Second Law alone
       forces `0 ≤ write.heat`.
    2. **Reset (erasure) stage (`reset`)**: before the next registration, the memory cell
       (holding the marginal distribution `eventDist`) is reset back to `blank`, forcing
       `k_B T S(eventDist) ≤ reset.heat`.

    Both stages invoke only the single physical field `ThermodynamicProcess.second_law`. -/
structure RegistrationCycle {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (bath : ThermalBath) (eventDist : ProbDist Ω) where
  /-- Standard blank reference state of the memory cell. -/
  blank : Ω
  /-- Write / copy stage on the joint `(Source × Memory)` state space. -/
  write : ThermodynamicProcess (Ω := Ω × Ω) bath
  /-- Before writing, source and blank memory cell are independent. -/
  write_init : write.initial = eventDist.prod (ProbDist.pointMass blank)
  /-- After writing, the memory cell holds a faithful copy of the source event. -/
  write_final : write.final = ProbDist.copyDist eventDist
  /-- Reset / erasure stage returning the memory cell to `blank` for the next event. -/
  reset : ThermodynamicProcess (Ω := Ω) bath
  /-- Before reset, the memory cell holds the recorded event distribution. -/
  reset_init : reset.initial = eventDist
  /-- After reset, the memory cell is back in the deterministic blank state. -/
  reset_final : reset.final = ProbDist.pointMass blank

namespace RegistrationCycle

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {bath : ThermalBath} {eventDist : ProbDist Ω}

/-- Total heat delivered to the bath across one complete write-and-reset cycle. -/
def totalHeat (cycle : RegistrationCycle bath eventDist) : ℝ :=
  cycle.write.heat + cycle.reset.heat

/-- (Bennett 1982) Copying an event into a prepared blank memory cell produces zero
    change in joint `(Source × Memory)` entropy, so the Second Law implies `Q_write ≥ 0`. -/
theorem write_heat_nonneg (cycle : RegistrationCycle bath eventDist) :
    0 ≤ cycle.write.heat := by
  have h := heat_ge_of_second_law cycle.write
  rw [cycle.write_init, cycle.write_final, shannonEntropy_prod_pointMass,
    shannonEntropy_copyDist, sub_self, mul_zero] at h
  exact h

/-- Resetting the memory cell from `eventDist` back to `blank` delivers at least
    `k_B T S(eventDist)` of heat to the bath. -/
theorem reset_heat_ge (cycle : RegistrationCycle bath eventDist) :
    bath.kT * shannonEntropy eventDist ≤ cycle.reset.heat := by
  have h := erasure_to_pointMass_heat_ge cycle.reset cycle.blank cycle.reset_final
  rw [cycle.reset_init] at h
  exact h

/-- Total heat dissipated by one complete registration cycle is at least
    `k_B T S(eventDist)` (Bennett 1982; Landauer 1961). -/
theorem totalHeat_ge (cycle : RegistrationCycle bath eventDist) :
    bath.kT * shannonEntropy eventDist ≤ cycle.totalHeat := by
  unfold totalHeat
  linarith [cycle.write_heat_nonneg, cycle.reset_heat_ge]

end RegistrationCycle

/-- A one-bit write-and-reset registration cycle on a binary memory cell (`Bool`)
    registering a uniformly distributed bit (Bennett 1982). -/
abbrev BitRegistrationCycle (bath : ThermalBath) :=
  RegistrationCycle bath ProbDist.uniformBit

/-- (G4) One-bit registration cycle bound in the exact form `kT * Real.log 2 ≤ cellHeat`
    required by `Unification.Registration.Registrar` (Landauer 1961; Bennett 1982). -/
theorem BitRegistrationCycle.totalHeat_ge_landauer {bath : ThermalBath}
    (cycle : BitRegistrationCycle bath) :
    bath.kT * Real.log 2 ≤ cycle.totalHeat := by
  have h := cycle.totalHeat_ge
  rw [shannonEntropy_uniformBit] at h
  exact h

/-- A statistical-mechanical registrar model: a thermal bath `bath` together with one
    complete binary write-and-reset cycle per record cell `c : Cell`.
    Every cell obeys only the Second Law (`ThermodynamicProcess.second_law`). -/
structure MemoryRegistrarModel (Cell : Type*) where
  /-- Common thermal bath coupled to the registering memory cells. -/
  bath : ThermalBath
  /-- One-bit write-and-reset cycle executed when registering each cell `c : Cell`. -/
  cycle : Cell → BitRegistrationCycle bath

namespace MemoryRegistrarModel

variable {Cell : Type*}

/-- Heat dissipated when registering a single cell `c : Cell` through one full cycle. -/
noncomputable def cellHeat (M : MemoryRegistrarModel Cell) (c : Cell) : ℝ :=
  (M.cycle c).totalHeat

/-- (G4) Per-cell Landauer bound derived from the Second Law in the exact form
    `kT * Real.log 2 ≤ cellHeat` of `Unification.Registration.Registrar.landauer`. -/
theorem cellHeat_ge_landauer (M : MemoryRegistrarModel Cell) (c : Cell) :
    M.bath.kT * Real.log 2 ≤ M.cellHeat c :=
  (M.cycle c).totalHeat_ge_landauer

/-- (G4) Construction of `Unification.Registration.Registrar` from the Second Law and
    the finite reset-cycle memory model: `Registrar.landauer` is now a proved theorem,
    not a physical hypothesis field. -/
noncomputable def toRegistrar (M : MemoryRegistrarModel Cell) :
    Unification.Registration.Registrar Cell where
  kT := M.bath.kT
  hkT := M.bath.kT_pos
  cellHeat := M.cellHeat
  landauer := M.cellHeat_ge_landauer

/-- (G4) Existence theorem constructing a `Unification.Registration.Registrar` with
    matching thermal scale `kT` and per-cell heat from the Second Law plus the finite
    reset-cycle model. -/
theorem exists_registrar_of_second_law (M : MemoryRegistrarModel Cell) :
    ∃ reg : Unification.Registration.Registrar Cell,
      reg.kT = M.bath.kT ∧ ∀ c : Cell, reg.cellHeat c = M.cellHeat c :=
  ⟨M.toRegistrar, rfl, fun _ => rfl⟩

/-- Corollary: writing any finite record `R : Finset Cell` through the Second-Law-derived
    registrar dissipates at least `|R| * k_B T ln 2` of heat. -/
theorem toRegistrar_recordHeat_ge (M : MemoryRegistrarModel Cell) (R : Finset Cell) :
    (R.card : ℝ) * (M.bath.kT * Real.log 2) ≤ M.toRegistrar.recordHeat R :=
  M.toRegistrar.recordHeat_ge_card_mul_landauer R

/-- End-to-end chain with `Unification.Registration`: under `ω = 9/4` whole scaling,
    the heat ratio for registering a whole versus a single `n²` cut diverges to `+∞`
    assuming only the Second Law (Clausius inequality) and `WholeProductScaling`. -/
theorem whole_to_cut_heat_ratio_of_second_law (M : MemoryRegistrarModel Cell)
    (W : Unification.Registration.WholeProductScaling) (whole : ℕ → Finset Cell)
    (hwhole : ∀ n, W.r n ≤ (whole n).card) :
    Tendsto
      (fun n : ℕ =>
        M.toRegistrar.recordHeat (whole n) / M.toRegistrar.minHeat ((n : ℝ) ^ (2 : ℕ)))
      atTop atTop :=
  Unification.Registration.whole_to_cut_heat_ratio_tendsto_atTop M.toRegistrar W whole hwhole

end MemoryRegistrarModel

end Unification.Landauer

#print axioms Unification.Landauer.ProbDist.ext
#print axioms Unification.Landauer.ProbDist.prob_le_one
#print axioms Unification.Landauer.ProbDist.card_pos
#print axioms Unification.Landauer.ProbDist.card_pos_real
#print axioms Unification.Landauer.ProbDist.uniformBits_eq_uniform
#print axioms Unification.Landauer.shannonEntropy_eq_neg_sum
#print axioms Unification.Landauer.shannonEntropy_nonneg
#print axioms Unification.Landauer.shannonEntropy_le_log_card
#print axioms Unification.Landauer.shannonEntropy_pointMass
#print axioms Unification.Landauer.shannonEntropy_uniformOn
#print axioms Unification.Landauer.shannonEntropy_uniform
#print axioms Unification.Landauer.shannonEntropy_uniform_fin
#print axioms Unification.Landauer.shannonEntropy_uniformBit
#print axioms Unification.Landauer.gibbsEntropy_nonneg
#print axioms Unification.Landauer.gibbsEntropy_le_mul_log_card
#print axioms Unification.Landauer.gibbsEntropy_pointMass
#print axioms Unification.Landauer.gibbsEntropy_uniformOn
#print axioms Unification.Landauer.gibbsEntropy_uniformBit
#print axioms Unification.Landauer.shannonEntropy_mapEquiv
#print axioms Unification.Landauer.shannonEntropy_prod
#print axioms Unification.Landauer.shannonEntropy_pi
#print axioms Unification.Landauer.shannonEntropy_uniformBits
#print axioms Unification.Landauer.shannonEntropy_copyDist
#print axioms Unification.Landauer.shannonEntropy_prod_pointMass
#print axioms Unification.Landauer.landauer_mul_shannonEntropyBits
#print axioms Unification.Landauer.ThermalBath.kT_pos
#print axioms Unification.Landauer.heat_ge_of_second_law
#print axioms Unification.Landauer.heat_ge_k_mul_T_mul_entropy_drop
#print axioms Unification.Landauer.second_law_of_heat_ge_entropy_drop
#print axioms Unification.Landauer.erasure_to_pointMass_heat_ge
#print axioms Unification.Landauer.landauer_bit_erasure
#print axioms Unification.Landauer.landauer_two_state_erasure
#print axioms Unification.Landauer.product_erasure_heat_ge
#print axioms Unification.Landauer.landauer_m_bit_erasure
#print axioms Unification.Landauer.landauer_uniform_pow_two_erasure
#print axioms Unification.Landauer.RegistrationCycle.write_heat_nonneg
#print axioms Unification.Landauer.RegistrationCycle.reset_heat_ge
#print axioms Unification.Landauer.RegistrationCycle.totalHeat_ge
#print axioms Unification.Landauer.BitRegistrationCycle.totalHeat_ge_landauer
#print axioms Unification.Landauer.MemoryRegistrarModel.cellHeat_ge_landauer
#print axioms Unification.Landauer.MemoryRegistrarModel.exists_registrar_of_second_law
#print axioms Unification.Landauer.MemoryRegistrarModel.toRegistrar_recordHeat_ge
#print axioms Unification.Landauer.MemoryRegistrarModel.whole_to_cut_heat_ratio_of_second_law
