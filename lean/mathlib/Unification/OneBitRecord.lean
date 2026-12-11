import Unification.CubeFourier

/-
Adapted from google-research/symmetric-q-stability-lean (Apache License 2.0), files
`YuHalf/Spec.lean` and `QStab/Fourier/Basic.lean`; modified for Lean v4.36 and this library's
conventions.

# The one-bit record of a perturbed cube

A one-bit record is a readout that answers `+1` or `-1` at every point of a binary cube. It is
balanced when it answers `+1` on exactly half the cube. A record reads one axis when its answer
depends on a single coordinate: that is a dictator. Before the record is read, the cube is
perturbed, each coordinate being redrawn as a copy that agrees with probability `(1 + ρ)/2`.

**DEFINITION**. In the record's own terms, a point of the cube is a list `Fin N → Bool`, the
average is `expect`, balancedness is `IsBalanced`, and the perturbation is `noiseOp` with its
kernel `noiseKernel`. A dictator is `IsDictator`: some coordinate `i` with
`f = fun x => sgn (x i)` or `f = fun x => -sgn (x i)`.

**BRIDGE** (balanced Courtade–Kumar inequality; Javanmard, Mirrokni and Woodruff,
arXiv:2612.11578; machine-checked in the source repository, not here). Among balanced one-bit
readouts of the perturbed cube, the entropy bound is attained only by a single-coordinate
readout. In the source's terms, the binary entropy of a balanced readout after perturbation is
at least the entropy of one perturbed coordinate, and for `0 < |ρ| < 1` equality holds exactly
for dictators. The theorems here are the dictionary that statement needs: the record's noise
operator is the operator `T` of `Unification.CubeFourier`, and its averages, balancedness and
dictators are the ones studied there.

**THEOREM**. The noise operator carries a single coordinate to `ρ` times that coordinate
(`T_sgn`), and a single coordinate has average zero. A Boolean readout whose first-level
coefficient on coordinate `i` is `1` is the dictator on `i` (`eq_sgn_of_fc_singleton_eq_one`):
no aggregate of several coordinates reaches that coefficient.

**THESIS**. The most informative one-bit record of a high-dimensional whole reads one axis,
while aggregates concentrate and keep less. Perturbation scales a character on `d` coordinates
by `ρ^d`, so a readout spread over many coordinates loses most of its shape, while a readout of
one coordinate keeps the factor `ρ` and nothing more.

## REPORT

**BRIDGE**. Ported from `YuHalf/Spec.lean`: the definitions `expect`, `IsBalanced`, `IsBoolean`,
`IsBounded`, `IsDictator`, `noiseKernel` and `noiseOp`, kept in namespace `Spec` as in the
source. Ported from `QStab/Fourier/Basic.lean`: the four statements that identify them with the
cube on `Fin N`, `spec_noiseOp_eq`, `spec_expect_eq`, `spec_isBalanced_iff` and
`spec_isDictator_iff`, and the dictator lemmas `T_sgn`, `E_sgn`, `IsDictator.isBoolean_and_balanced`
and `eq_sgn_of_fc_singleton_eq_one`.

Renames: none. `if_neg` is deprecated and appears as `ite_eq_right`. One statement has a
different surface form: the cube's `IsDictator` is written with function equality
(`f = fun x => sgn (x i)`) where the source writes `∀ x, f x = sgn (x i)`. The two are the same
property by function extensionality; the four bridge statements are unchanged.

Not ported: the source's headline propositions and theorems, including the entropy inequality
and its equality case, which belong to the source repository and are cited above; also its
functional `D`, its deficit and its sanity examples. Nothing is weakened.
-/

namespace Unification.OneBitRecord

open Unification.CubeFourier

open Finset

open scoped BigOperators

noncomputable section

/-! ## The record in its own terms -/

namespace Spec

variable {N : ℕ}

/-- **DEFINITION**. The uniform average `expect f = 2^{-N} Σ_{x} f(x)` of a real function on
the cube. -/
def expect (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ N

/-- **DEFINITION**. `f` is balanced: its values sum to zero, which is to say `expect f = 0`. -/
def IsBalanced (f : (Fin N → Bool) → ℝ) : Prop :=
  ∑ x, f x = 0

/-- **DEFINITION**. `f` is Boolean: every value of `f` is `1` or `-1`. -/
def IsBoolean (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- **DEFINITION**. `f` is bounded: every value of `f` lies in `[-1, 1]`. -/
def IsBounded (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- **DEFINITION**. `f` is a dictator (or anti-dictator): `f = x_i` or `f = -x_i` for some
coordinate `i`, where `x_i = 1` if `x i` is `true` and `x_i = -1` if `x i` is `false`. -/
def IsDictator (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)

/-- **DEFINITION**. The perturbation kernel `∏_i k_ρ(x_i, y_i)`, where `k_ρ(a, b) = (1 + ρ)/2`
if `a = b` and `(1 - ρ)/2` otherwise. For `ρ ∈ [-1, 1]` this is the probability that a
`ρ`-correlated copy of `x` equals `y`. -/
def noiseKernel (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- **DEFINITION**. The perturbation `(T_ρ f)(x) = Σ_y noiseKernel ρ x y · f(y)`. -/
def noiseOp (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y

end Spec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **DEFINITION**. `f` is a dictator: it reads one coordinate, up to sign. -/
def IsDictator (f : (ι → Bool) → ℝ) : Prop :=
  ∃ i : ι, f = (fun x => sgn (x i)) ∨ f = (fun x => -sgn (x i))

/-! ## The record and the cube -/

/-- The record's noise operator is `T` on `ι = Fin N`. -/
theorem spec_noiseOp_eq {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    Spec.noiseOp ρ f x = T ρ f x := by
  rfl

/-- The record's average is `E` on `ι = Fin N`. -/
theorem spec_expect_eq {N : ℕ} (f : (Fin N → Bool) → ℝ) : Spec.expect f = E f := by
  rw [Spec.expect, E, Fintype.card_fin]

/-- The record's balancedness is `E f = 0`. -/
theorem spec_isBalanced_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) : Spec.IsBalanced f ↔ E f = 0 := by
  rw [Spec.IsBalanced, E, div_eq_zero_iff]
  constructor
  · exact fun h => Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h (pow_ne_zero _ two_ne_zero)

/-- The record's dictators are dictators. -/
theorem spec_isDictator_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    Spec.IsDictator f ↔ IsDictator f := by
  have h : ∀ b : Bool, (if b then (-1 : ℝ) else 1) = -sgn b := by
    intro b; cases b <;> simp [sgn]
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inl (funext hi)⟩
    · exact ⟨i, Or.inr (funext fun x => by rw [hi x, h])⟩
  · rintro ⟨i, hi | hi⟩
    · refine ⟨i, Or.inl fun x => ?_⟩
      cases hxi : x i <;> simp [hi, sgn, hxi]
    · refine ⟨i, Or.inr fun x => ?_⟩
      cases hxi : x i <;> simp [hi, sgn, hxi]

/-! ## Reading one axis -/

/-- `T_ρ x_i = ρ x_i`. -/
theorem T_sgn (ρ : ℝ) (i : ι) (x : ι → Bool) : T ρ (fun y => sgn (y i)) x = ρ * sgn (x i) := by
  have h : (fun y : ι → Bool => sgn (y i)) = chi {i} := by
    funext y
    rw [chi_singleton]
  rw [h, T_chi, chi_singleton, Finset.card_singleton, pow_one]

/-- `E x_i = 0`. -/
theorem E_sgn (i : ι) : E (fun x : ι → Bool => sgn (x i)) = 0 := by
  have h := E_chi_mul_chi ({i} : Finset ι) (∅ : Finset ι)
  simp only [chi_singleton, chi_empty, mul_one] at h
  rw [h, ite_eq_right (Finset.singleton_ne_empty i)]

/-- Dictators are Boolean and balanced. -/
theorem IsDictator.isBoolean_and_balanced {f : (ι → Bool) → ℝ} (hf : IsDictator f) :
    IsBoolean f ∧ E f = 0 := by
  obtain ⟨i, hi | hi⟩ := hf
  · have hfe : f = fun x => sgn (x i) := hi
    subst hfe
    exact ⟨fun x => sgn_eq_or (x i), E_sgn i⟩
  · have hfe : f = fun x => -sgn (x i) := hi
    subst hfe
    refine ⟨fun x => ?_, ?_⟩
    · rcases sgn_eq_or (x i) with h | h <;> simp [h]
    · have h1 : E (fun x : ι → Bool => -sgn (x i)) = E (fun x => (-1) * sgn (x i)) := by
        congr 1
        funext x
        ring
      rw [h1, E_smul, E_sgn, mul_zero]

/-- A Boolean function with `f̂({i}) = 1` is the dictator `x_i`. -/
theorem eq_sgn_of_fc_singleton_eq_one {f : (ι → Bool) → ℝ} (hf : IsBoolean f) {i : ι}
    (h : fc f {i} = 1) : ∀ x, f x = sgn (x i) := by
  have hle : ∀ x, f x * chi {i} x ≤ 1 := by
    intro x
    rw [chi_singleton]
    rcases hf x with h1 | h1 <;> rcases sgn_eq_or (x i) with h2 | h2 <;> rw [h1, h2] <;> norm_num
  intro x
  by_contra hne
  have hlt : f x * chi {i} x < 1 := by
    rw [chi_singleton]
    rcases hf x with h1 | h1 <;> rcases sgn_eq_or (x i) with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2]; norm_num
    · rw [h1, h2]; norm_num
    · exact absurd (h1.trans h2.symm) hne
  have h3 := E_lt_of_le_of_lt (g := fun _ => (1 : ℝ)) hle x hlt
  rw [E_const] at h3
  unfold fc at h
  linarith

end

end Unification.OneBitRecord
