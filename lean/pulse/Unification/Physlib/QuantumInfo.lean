/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license, reproduced in Bridges/PHYSLIB.md.
Authors: Alex Meiburg, Leonardo A. Lessa
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Port of QuantumInfo's Hermitian matrices, mixed states, POVMs and entropies

Provenance (ported, minimal):
* `QuantumInfo/ForMathlib/HermitianMat/Basic.lean` — `HermitianMat`, `HermitianMat.mat`,
  `HermitianMat.H`, `HermitianMat.ext`, `HermitianMat.diagonal`;
* `QuantumInfo/ForMathlib/HermitianMat/Order.lean` — the Loewner `PartialOrder`,
  `HermitianMat.le_iff`, `HermitianMat.zero_le_iff`;
* `QuantumInfo/ForMathlib/HermitianMat/Trace.lean` — `HermitianMat.trace`;
* `QuantumInfo/ForMathlib/HermitianMat/Inner.lean` — the inner product `⟪A, B⟫ = re Tr[AB]`;
* `QuantumInfo/ClassicalInfo/Prob.lean` — `Prob`;
* `QuantumInfo/ClassicalInfo/Distribution.lean` — `ProbDistribution`, `ProbDistribution.mk'`;
* `QuantumInfo/ClassicalInfo/Entropy.lean` — `H₁`, `Hₛ`;
* `QuantumInfo/States/Mixed/MState.lean` — `MState`, `MState.m`, `MState.psd`, `MState.tr'`,
  `MState.exp_val_ℂ`, `MState.exp_val`, `MState.ofClassical`, `MState.spectrum`;
* `QuantumInfo/Entropy/VonNeumann.lean` — `Sᵥₙ`;
* `QuantumInfo/Measurements/POVM.lean` — `POVM`, `POVM.measure`.

Upstream: https://github.com/leanprover-community/physlib, commit
`1b49d81f276190985bdbfa272af364e2db43965d` (3 December 2026), Lean `v4.36.0`, Mathlib `v4.36.0`.
Adapted to Lean `v4.34.1` and Mathlib commit `d13f23b7`.

Adaptations:
* every declaration lives under `Unification.Physlib`;
* upstream `HermitianMat.trace` and the inner product are generic over an
  `IsMaximalSelfAdjoint R α` instance; for complex matrices (the only case QuantumInfo's states use)
  that instance is `RCLike.re` (upstream `IsMaximalSelfAdjoint.RCLike_selfadjMap`). They are ported
  here specialised to `ℂ`, so `trace A = re (Tr A)` and `⟪A, B⟫ = re (Tr (A B))`;
* `Prob` is `unitInterval`, verbatim.
-/

namespace Unification.Physlib

open Matrix
open scoped ComplexOrder MatrixOrder BigOperators

/-! ## Hermitian matrices -/

/-- The type of Hermitian matrices, as a `Subtype`. Upstream: `HermitianMat`. -/
def HermitianMat (n : Type*) (α : Type*) [AddGroup α] [StarAddMonoid α] :=
  (selfAdjoint (Matrix n n α) : Type _)

namespace HermitianMat

variable {n : Type*}

/-- Upstream: `HermitianMat.mat`. -/
def mat {α : Type*} [AddGroup α] [StarAddMonoid α] : HermitianMat n α → Matrix n n α :=
  Subtype.val

/-- Upstream: `HermitianMat.H`. -/
theorem H {α : Type*} [AddGroup α] [StarAddMonoid α] (A : HermitianMat n α) :
    A.mat.IsHermitian :=
  A.2

/-- Upstream: `HermitianMat.ext`. -/
@[ext] protected lemma ext {α : Type*} [AddGroup α] [StarAddMonoid α] {A B : HermitianMat n α} :
    A.mat = B.mat → A = B :=
  Subtype.ext

instance : AddCommGroup (HermitianMat n ℂ) := AddSubgroup.toAddCommGroup _

@[simp] lemma mat_add (A B : HermitianMat n ℂ) : (A + B).mat = A.mat + B.mat := rfl
@[simp] lemma mat_sub (A B : HermitianMat n ℂ) : (A - B).mat = A.mat - B.mat := rfl
@[simp] lemma mat_zero : (0 : HermitianMat n ℂ).mat = 0 := rfl

lemma mat_finset_sum {ι : Type*} (f : ι → HermitianMat n ℂ) (s : Finset ι) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat :=
  AddSubgroup.val_finsetSum _ _ _

variable [DecidableEq n]

instance : One (HermitianMat n ℂ) := ⟨⟨1, Matrix.isHermitian_one⟩⟩

@[simp] lemma mat_one : (1 : HermitianMat n ℂ).mat = 1 := rfl

/-- The Loewner order. Upstream: `HermitianMat.instPartialOrder` (from `MatrixOrder`). -/
instance : PartialOrder (HermitianMat n ℂ) :=
  inferInstanceAs (PartialOrder (selfAdjoint (Matrix n n ℂ)))

variable [Fintype n]

omit [Fintype n] [DecidableEq n] in
/-- Upstream: `HermitianMat.le_iff`. -/
lemma le_iff {A B : HermitianMat n ℂ} : A ≤ B ↔ (B - A).mat.PosSemidef := by
  change (A.mat ≤ B.mat) ↔ _
  rw [Matrix.le_iff]
  rfl

omit [Fintype n] [DecidableEq n] in
/-- Upstream: `HermitianMat.zero_le_iff`. -/
lemma zero_le_iff {A : HermitianMat n ℂ} : 0 ≤ A ↔ A.mat.PosSemidef := by
  rw [le_iff, sub_zero]

/-- The trace, real-valued. Upstream: `HermitianMat.trace` at `R = ℝ`, `α = ℂ`. -/
noncomputable def trace (A : HermitianMat n ℂ) : ℝ := (A.mat.trace).re

/-- The Hermitian inner product `Tr[AB]`, real-valued. Upstream: `HermitianMat.instInner`. -/
noncomputable instance : Inner ℝ (HermitianMat n ℂ) where
  inner A B := ((A.mat * B.mat).trace).re

open scoped RealInnerProductSpace in
omit [DecidableEq n] in
/-- Upstream: `HermitianMat.inner_def` (at `R = ℝ`, `α = ℂ`). -/
lemma inner_def (A B : HermitianMat n ℂ) : ⟪A, B⟫ = ((A.mat * B.mat).trace).re := rfl

/-- Upstream: `HermitianMat.diagonal`. -/
def diagonal (f : n → ℝ) : HermitianMat n ℂ :=
  ⟨Matrix.diagonal (fun i => (f i : ℂ)),
    by simp [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]⟩

omit [Fintype n] in
@[simp] lemma diagonal_mat (f : n → ℝ) :
    (diagonal f).mat = Matrix.diagonal (fun i => (f i : ℂ)) := rfl

end HermitianMat

/-! ## Classical probability -/

/-- Upstream: `Prob`. -/
abbrev Prob : Type := unitInterval

/-- A distribution on a finite type. Upstream: `ProbDistribution`. -/
def ProbDistribution (α : Type*) [Fintype α] : Type _ :=
  { f : α → Prob // ∑ i, (f i : ℝ) = 1 }

namespace ProbDistribution

variable {α : Type*} [Fintype α]

/-- Upstream: `ProbDistribution.instFunLikeProb`. -/
instance instFunLikeProb : FunLike (ProbDistribution α) α Prob where
  coe p a := p.1 a
  coe_injective _ _ h := Subtype.ext h

/-- Upstream: `ProbDistribution.mk'`. -/
def mk' (f : α → ℝ) (h₁ : ∀ i, 0 ≤ f i) (hN : ∑ i, f i = 1) : ProbDistribution α :=
  have h₃ : ∀ x, f x ≤ 1 := by
    intro x
    rw [← hN]
    exact Finset.single_le_sum (fun i _ => h₁ i) (Finset.mem_univ x)
  ⟨fun i => ⟨f i, ⟨h₁ i, h₃ i⟩⟩, hN⟩

@[simp] lemma mk'_apply (f : α → ℝ) (h₁ : ∀ i, 0 ≤ f i) (hN : ∑ i, f i = 1) (i : α) :
    ((mk' f h₁ hN i : Prob) : ℝ) = f i := rfl

lemma sum_eq_one (p : ProbDistribution α) : ∑ i, ((p i : Prob) : ℝ) = 1 := p.2

end ProbDistribution

/-- The one-event entropy, `H₁(p) = -p ln p` (nats). Upstream: `H₁`. -/
noncomputable def H₁ : Prob → ℝ := fun x => Real.negMulLog x

/-- Shannon entropy of a finite distribution. Upstream: `Hₛ`. -/
noncomputable def Hₛ {α : Type*} [Fintype α] (d : ProbDistribution α) : ℝ :=
  ∑ x, H₁ (d x)

/-! ## Mixed states -/

/-- A mixed quantum state is a PSD Hermitian matrix with trace 1. Upstream: `MState`. -/
@[ext]
structure MState (d : Type*) [Fintype d] [DecidableEq d] where
  M : HermitianMat d ℂ
  nonneg : 0 ≤ M
  tr : M.trace = 1

namespace MState

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Upstream: `MState.m`. -/
def m (ρ : MState d) : Matrix d d ℂ := ρ.M.mat

/-- Upstream: `MState.psd`. -/
lemma psd (ρ : MState d) : ρ.m.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg

/-- Upstream: `MState.tr'`. -/
lemma tr' (ρ : MState d) : ρ.m.trace = 1 := by
  have hre : (ρ.m.trace).re = 1 := ρ.tr
  have him : (ρ.m.trace).im = 0 := by
    have h := ρ.psd.trace_nonneg
    exact (Complex.nonneg_iff.mp h).2.symm
  exact Complex.ext hre him

/-- Upstream: `MState.m_inj`. -/
theorem m_inj : Function.Injective (MState.m (d := d)) :=
  fun _ _ h => by ext1; ext1; exact h

/-- Upstream: `MState.exp_val_ℂ`. -/
noncomputable def exp_val_ℂ (ρ : MState d) (T : Matrix d d ℂ) : ℂ := (T * ρ.m).trace

open scoped RealInnerProductSpace in
/-- The expectation value of an observable. Upstream: `MState.exp_val`. -/
noncomputable def exp_val (ρ : MState d) (T : HermitianMat d ℂ) : ℝ := ⟪ρ.M, T⟫

/-- Mixed state of a classical distribution. Upstream: `MState.ofClassical`. -/
noncomputable def ofClassical (dist : ProbDistribution d) : MState d where
  M := HermitianMat.diagonal (fun x => ((dist x : Prob) : ℝ))
  nonneg := by
    rw [HermitianMat.zero_le_iff, HermitianMat.diagonal_mat, posSemidef_diagonal_iff]
    intro i
    exact_mod_cast (dist i).2.1
  tr := by
    simp only [HermitianMat.trace, HermitianMat.diagonal_mat, trace_diagonal]
    rw [Complex.re_sum]
    simpa using dist.sum_eq_one

/-- The eigenvalue spectrum of a mixed state. Upstream: `MState.spectrum`. -/
noncomputable def spectrum (ρ : MState d) : ProbDistribution d :=
  ProbDistribution.mk'
    (ρ.M.H.eigenvalues ·)
    (ρ.psd.eigenvalues_nonneg ·)
    (by
      have h := ρ.M.H.trace_eq_sum_eigenvalues
      have h2 : (ρ.M.mat.trace) = 1 := ρ.tr'
      rw [h2] at h
      have := congrArg Complex.re h
      simpa [Complex.re_sum] using this.symm)

end MState

/-- Von Neumann entropy of a mixed state. Upstream: `Sᵥₙ`. -/
noncomputable def Sᵥₙ {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) : ℝ :=
  Hₛ ρ.spectrum

/-! ## POVMs -/

/-- A POVM is a finite collection of PSD matrices summing to the identity. Upstream: `POVM`. -/
structure POVM (X : Type*) (d : Type*) [Fintype X] [Fintype d] [DecidableEq d] where
  mats : X → HermitianMat d ℂ
  nonneg : ∀ x, 0 ≤ mats x
  normalized : ∑ x, mats x = 1

namespace POVM

variable {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]

open scoped RealInnerProductSpace in
/-- The outcome distribution of a POVM on a state. Upstream: `POVM.measure`. The nonnegativity
proof is new (upstream uses `HermitianMat.inner_ge_zero`, not ported). -/
noncomputable def measure (Λ : POVM X d) (ρ : MState d) : ProbDistribution X :=
  ProbDistribution.mk'
    (fun x => ⟪Λ.mats x, ρ.M⟫)
    (fun x => by
      rw [HermitianMat.inner_def]
      have hA := HermitianMat.zero_le_iff.mp (Λ.nonneg x)
      have hB := ρ.psd
      obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
      change (Λ.mats x).mat = Cᴴ * C at hC
      have : ((Λ.mats x).mat * ρ.M.mat).trace = (C * ρ.m * Cᴴ).trace := by
        rw [hC, Matrix.mul_assoc, trace_mul_comm]
        simp only [Matrix.mul_assoc]
        rfl
      rw [this]
      exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same C).trace_nonneg).1)
    (by
      simp only [HermitianMat.inner_def]
      rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, ← HermitianMat.mat_finset_sum,
        Λ.normalized, HermitianMat.mat_one, Matrix.one_mul]
      have := ρ.tr
      exact this)

end POVM

end Unification.Physlib

#print axioms Unification.Physlib.HermitianMat.H
#print axioms Unification.Physlib.HermitianMat.ext
#print axioms Unification.Physlib.HermitianMat.mat_add
#print axioms Unification.Physlib.HermitianMat.mat_sub
#print axioms Unification.Physlib.HermitianMat.mat_zero
#print axioms Unification.Physlib.HermitianMat.mat_one
#print axioms Unification.Physlib.HermitianMat.mat_finset_sum
#print axioms Unification.Physlib.HermitianMat.le_iff
#print axioms Unification.Physlib.HermitianMat.zero_le_iff
#print axioms Unification.Physlib.HermitianMat.inner_def
#print axioms Unification.Physlib.HermitianMat.diagonal_mat
#print axioms Unification.Physlib.ProbDistribution.mk'_apply
#print axioms Unification.Physlib.ProbDistribution.sum_eq_one
#print axioms Unification.Physlib.MState.psd
#print axioms Unification.Physlib.MState.tr'
#print axioms Unification.Physlib.MState.m_inj
