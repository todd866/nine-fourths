-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaLowerInternal
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Formal arithmetic complexity of square matrix multiplication

A straight-line computation records the set of available wire values. All
inputs and field constants are initially available. One step adds the value
of one binary gate, with unrestricted reuse. The division rule tests the
denominator in the rational function field, even in positive characteristic.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit

abbrev Pos (n : ℕ) := Fin n × Fin n
abbrev Var (n : ℕ) := Pos n ⊕ Pos n
abbrev Rat (F : Type*) [Field F] (n : ℕ) := FractionRing (MvPolynomial (Var n) F)

def input (F : Type*) [Field F] {n : ℕ} (i : Var n) : Rat F n :=
  algebraMap (MvPolynomial (Var n) F) (Rat F n) (MvPolynomial.X i)

def initial (F : Type*) [Field F] (n : ℕ) : Set (Rat F n) :=
  Set.range (algebraMap F (Rat F n)) ∪ Set.range (input F)

def output (F : Type*) [Field F] {n : ℕ} (p : Pos n) : Rat F n :=
  ∑ k : Fin n, input F (.inl (p.1, k)) * input F (.inr (k, p.2))

inductive Build {K : Type*} [Field K] (S : Set K) : ℕ → Set K → Prop
  | nil : Build S 0 S
  | add {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x + y) T)
  | sub {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x - y) T)
  | mul {m T x y} : Build S m T → x ∈ T → y ∈ T → Build S (m + 1) (insert (x * y) T)
  | div {m T x y} : Build S m T → x ∈ T → y ∈ T → y ≠ 0 → Build S (m + 1) (insert (x / y) T)

def Computes (F : Type*) [Field F] (n m : ℕ) : Prop :=
  ∃ T, Build (initial F n) m T ∧ ∀ p : Pos n, output F p ∈ T

def Admissible (F : Type*) [Field F] (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∃ m : ℕ, Computes F n m ∧ (m : ℝ) ≤ C * (n : ℝ) ^ (s + ε)

def omega (F : Type*) [Field F] : ℝ := sInf {s | Admissible F s}

/-- Coefficient equations for a rank decomposition. The last index is an
output position (row of the left input, column of the right input). -/
def RankLE (F : Type*) [Field F] (n r : ℕ) : Prop :=
  ∃ a b c : Fin r → Pos n → F, ∀ x y z : Pos n,
    ∑ i : Fin r, a i x * b i y * c i z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

end Unification.OmegaNetworks.Circuit
end

/-!
# Rectangular products for block recursion

The side lengths are ordered as rows, columns, inner dimension. The
straight-line circuit rules are shared with the square model.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle

abbrev Pos (i j : ℕ) := Fin i × Fin j
abbrev Var (i j k : ℕ) := Pos i k ⊕ Pos k j
abbrev Rat (F : Type*) [Field F] (i j k : ℕ) := FractionRing (MvPolynomial (Var i j k) F)

def input (F : Type*) [Field F] {i j k : ℕ} (x : Var i j k) : Rat F i j k :=
  algebraMap (MvPolynomial (Var i j k) F) (Rat F i j k) (MvPolynomial.X x)

def initial (F : Type*) [Field F] (i j k : ℕ) : Set (Rat F i j k) :=
  Set.range (algebraMap F (Rat F i j k)) ∪ Set.range (input F)

def output (F : Type*) [Field F] {i j k : ℕ} (p : Pos i j) : Rat F i j k :=
  ∑ l : Fin k, input F (.inl (p.1, l)) * input F (.inr (l, p.2))

def Computes (F : Type*) [Field F] (i j k m : ℕ) : Prop :=
  ∃ T, Build (initial F i j k) m T ∧ ∀ p : Pos i j, output F p ∈ T

def RankLE (F : Type*) [Field F] (i j k r : ℕ) : Prop :=
  ∃ (a : Fin r → Pos i k → F) (b : Fin r → Pos k j → F) (c : Fin r → Pos i j → F),
    ∀ x y z, ∑ l : Fin r, a l x * b l y * c l z =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

end Unification.OmegaNetworks.Circuit.Rectangle
end

/-!
# Partial derivatives at the generic point

Perturb one input by a square-zero variable. Projection to the constant
term is the identity, so every nonzero polynomial maps to a unit. The
perturbation thus extends to rational functions in any characteristic.
-/

noncomputable section

namespace Unification.OmegaNetworks.Circuit

variable {F : Type*} [Field F] {σ : Type}

local notation "P" => MvPolynomial σ F
local notation "K" => FractionRing P

private def shiftedX (i j : σ) : DualNumber K := by
  classical
  exact (algebraMap P K (MvPolynomial.X j), if i = j then 1 else 0)

private def shiftPoly (i : σ) : P →ₐ[F] DualNumber K :=
  MvPolynomial.aeval (shiftedX i)

private theorem fst_shiftPoly (i : σ) (p : P) :
    (shiftPoly i p).fst = algebraMap P K p := by
  have h : (TrivSqZeroExt.fstHom F K K).comp (shiftPoly i) = Algebra.algHom F P K := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, shiftPoly, MvPolynomial.aeval_X]
    rfl
  exact DFunLike.congr_fun h p

private theorem shiftPoly_unit (i : σ) (p : nonZeroDivisors P) :
    IsUnit (shiftPoly (F := F) i p) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, fst_shiftPoly]
  exact IsLocalization.map_units K p

private def shift (i : σ) : K →ₐ[F] DualNumber K :=
  IsLocalization.liftAlgHom (shiftPoly_unit i)

private theorem shift_poly (i : σ) (p : P) :
    shift i (algebraMap P K p) = shiftPoly i p :=
  IsLocalization.lift_eq (shiftPoly_unit i) p

private theorem fst_shift (i : σ) (x : K) : (shift i x).fst = x := by
  have h : (TrivSqZeroExt.fstHom F K K).comp (shift i) = AlgHom.id F K := by
    apply IsLocalization.algHom_ext (nonZeroDivisors P)
    apply AlgHom.ext
    intro p
    change (shift i (algebraMap P K p)).fst = algebraMap P K p
    rw [shift_poly, fst_shiftPoly]
  exact DFunLike.congr_fun h x

/-- Formal partial differentiation on the field of rational functions. -/
def partialD (i : σ) : Derivation F K K where
  toLinearMap := ((TrivSqZeroExt.sndHom K K).restrictScalars F).comp (shift i).toLinearMap
  map_one_eq_zero' := by
    change (shift (F := F) i 1).snd = 0
    simp
  leibniz' x y := by
    change (shift i (x * y)).snd = x * (shift i y).snd + y * (shift i x).snd
    rw [map_mul, DualNumber.snd_mul, fst_shift, fst_shift, mul_comm _ y]

@[simp] theorem partialD_X [DecidableEq σ] (i j : σ) :
    partialD (F := F) i (algebraMap P K (MvPolynomial.X j)) = if i = j then 1 else 0 := by
  change (shift i (algebraMap P K (MvPolynomial.X j))).snd = _
  rw [shift_poly, shiftPoly, MvPolynomial.aeval_X]
  by_cases h : i = j <;> simp [shiftedX, h, TrivSqZeroExt.snd]

end Unification.OmegaNetworks.Circuit
end

/-!
# Bilinearization in the rational function field

Track the matrix of mixed left/right partials of each available wire. A gate
enlarges a common spanning family by at most two outer products. Work at the
generic point, so division never requires choosing a regular point in the
ground field. This also avoids polarization in characteristic two.
-/

noncomputable section
namespace Unification.OmegaNetworks.Circuit.Rectangle

variable {F : Type*} [Field F] {I J K : ℕ}

private abbrev Factors (F : Type*) [Field F] (I J K : ℕ) :=
  (Pos I K → Rat F I J K) × (Pos K J → Rat F I J K)

private def outer (v : Factors F I J K) (i : Pos I K) (j : Pos K J) : Rat F I J K := v.1 i * v.2 j

private def cross (x y : Rat F I J K) : Factors F I J K :=
  (fun i => partialD (.inl i) x, fun j => partialD (.inr j) y)

private def mixed (x : Rat F I J K) (i : Pos I K) (j : Pos K J) : Rat F I J K :=
  partialD (.inl i) (partialD (.inr j) x)

private theorem mixed_mul (x y : Rat F I J K) :
    mixed (x * y) = y • mixed x + (x • mixed y + (outer (cross x y) + outer (cross y x))) := by
  funext i j
  simp only [mixed, Derivation.leibniz, smul_eq_mul, map_add, Pi.add_apply,
    Pi.smul_apply, outer, cross]
  ring

private theorem mixed_output (i : Pos I K) (j : Pos K J) (p : Pos I J) :
    mixed (output F p) i j =
      if i.1 = p.1 ∧ i.2 = j.1 ∧ j.2 = p.2 then 1 else 0 := by
  have hy : partialD (.inr j) (output F p) =
      if j.2 = p.2 then input F (.inl (p.1, j.1)) else 0 := by
    by_cases h : j.2 = p.2 <;>
      simp [output, map_sum, Derivation.leibniz, smul_eq_mul, input, partialD_X,
        Prod.ext_iff, h, mul_ite]
  rw [mixed, hy]
  by_cases h : j.2 = p.2 <;> simp [h, input, partialD_X, Prod.ext_iff]

private def Covered (T : Set (Rat F I J K)) (d : ℕ) : Prop :=
  ∃ v : Fin d → Factors F I J K, ∀ x ∈ T,
    mixed x ∈ Submodule.span (Rat F I J K) (Set.range fun i => outer (v i))

private theorem Covered.step {T : Set (Rat F I J K)} {d : ℕ} (h : Covered T d)
    {z : Rat F I J K} (a b : Rat F I J K)
    (hz : ∀ U : Submodule (Rat F I J K) (Pos I K → Pos K J → Rat F I J K),
      (∀ x ∈ T, mixed x ∈ U) → outer (cross a b) ∈ U → outer (cross b a) ∈ U → mixed z ∈ U) :
    Covered (insert z T) (d + 2) := by
  obtain ⟨v, hv⟩ := h
  let w : Fin (d + 2) → Factors F I J K := Fin.cons (cross a b) (Fin.cons (cross b a) v)
  let U := Submodule.span (Rat F I J K) (Set.range fun i => outer (w i))
  have hw (i) : outer (w i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
  have hold : Submodule.span (Rat F I J K) (Set.range fun i => outer (v i)) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simpa [w] using hw i.succ.succ
  refine ⟨w, ?_⟩
  rintro x (rfl | hx)
  · exact hz U (fun x hx => hold (hv x hx)) (hw 0) (hw (Fin.succ 0))
  · exact hold (hv x hx)

private theorem covered_build {m : ℕ} {T : Set (Rat F I J K)}
    (h : Build (initial F I J K) m T) : Covered T (2 * m) := by
  induction h with
  | nil =>
    refine ⟨Fin.elim0, fun x hx => ?_⟩
    have hz : mixed x = 0 := by
      funext i j
      rcases hx with ⟨c, rfl⟩ | ⟨k, rfl⟩
      · simp [mixed]
      · simp only [mixed, input, partialD_X]
        split_ifs <;> simp
    rw [hz]
    exact Submodule.zero_mem _
  | @add m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu _ _
    have he : mixed (x + y) = mixed x + mixed y := by funext i j; simp [mixed]
    rw [he]
    exact U.add_mem (hu x hx) (hu y hy)
  | @sub m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu _ _
    have he : mixed (x - y) = mixed x - mixed y := by funext i j; simp [mixed]
    rw [he]
    exact U.sub_mem (hu x hx) (hu y hy)
  | @mul m T x y _ hx hy ih =>
    apply ih.step x y
    intro U hu ha hb
    rw [mixed_mul]
    exact U.add_mem (U.smul_mem y (hu x hx)) (U.add_mem (U.smul_mem x (hu y hy)) (U.add_mem ha hb))
  | @div m T x y _ hx hy hne ih =>
    apply ih.step (x / y) y
    intro U hu ha hb
    have hm : mixed ((x / y) * y) ∈ U := by rw [div_mul_cancel₀ _ hne]; exact hu x hx
    rw [mixed_mul] at hm
    have hr := U.sub_mem hm (U.add_mem (U.smul_mem (x / y) (hu y hy)) (U.add_mem ha hb))
    rw [add_sub_cancel_right] at hr
    simpa [smul_smul, hne] using U.smul_mem y⁻¹ hr

/-- The multiplication tensor has rank at most twice the arithmetic cost over
the rational function field of the inputs. -/
theorem bilinearize {m : ℕ} (h : Computes F I J K m) : RankLE (Rat F I J K) I J K (2 * m) := by
  obtain ⟨T, hT, hout⟩ := h
  obtain ⟨v, hv⟩ := covered_build hT
  have hc (p : Pos I J) := (Submodule.mem_span_range_iff_exists_fun _).mp (hv _ (hout p))
  choose c he using hc
  refine ⟨fun l => (v l).1, fun l => (v l).2, fun l p => c p l, ?_⟩
  intro i j p
  rw [← mixed_output i j p, ← he p]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outer]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end Unification.OmegaNetworks.Circuit.Rectangle

namespace Unification.OmegaNetworks.Circuit

theorem bilinearize {F : Type*} [Field F] {n m : ℕ} (h : Computes F n m) :
    RankLE (Rat F n) n (2 * m) :=
  Rectangle.bilinearize h

end Unification.OmegaNetworks.Circuit
end
