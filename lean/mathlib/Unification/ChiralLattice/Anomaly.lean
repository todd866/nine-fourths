import Mathlib

/-!
# Anomaly traces, the crossing count and the one-loop coefficients

N. Craig, "Hamiltonian Formulation of Chiral Lattice Gauge Theories" (2026), Eqs. (S109)–(S111) and
p. S107–S108, p. S5, p. S113–S114.

1. **Traces in `Λ²` for every `SU(N)` (`antisym_cube`, `antisym_bilinear`).** For weights `uᵢ` with
   `∑ uᵢ = 0`, `∑_{i<j} (uᵢ + uⱼ)³ = (N - 4) ∑ uᵢ³` and, for two traceless diagonal generators,
   `∑_{i<j} (mᵢ + mⱼ)(hᵢ + hⱼ) = (N - 2) ∑ mᵢ hᵢ`. For `N = 5` these are Eqs. (S109)–(S110):
   `tr₁₀ Z³ = ∑ uᵢ³` and `tr₁₀ Z² = 3 ∑ uᵢ²`, against `tr₅̄ Z³ = -∑ uᵢ³`, `tr₅̄ Z² = ∑ uᵢ²`.
   `su5_cancels`: the cubic traces of `10 ⊕ 5̄` cancel for every traceless diagonal `Z`.
2. **The crossing count (`crossings_ten`, `crossings_fivebar`, `crossings_from_trace`).** For the
   cycle of p. S107–S108, `m = P₄ - P₅` and `h_el = P₄ - P₁`, the weights with `b q = 1` are three
   in the `10` (`24`, `34`, `15`) and one in the `5̄` (`4̄`), no weight has `b q = -1`, and the counts
   are `(5 - 2) tr(m h_el)` and `tr(m h_el)` with `tr(m h_el) = 1`. INPUT (Landau levels, Eq. (S114)):
   each weight with `b q = 1` contributes one unpaired upward crossing per unit of topological
   charge. With it, `(ΔN₁₀, ΔN₅̄) = (3, 1)ν` per generation and `(9ν, 3ν)` for three
   (`zero_mode_counts`), Eq. (S111) and p. 6.
3. **`U(1)_χ` (`chi_mixed`, `chi_traces`, `chi_phase`).** Charges `1, -3` on `10, 5̄`: the mixed
   `SU(5)²U(1)_χ` trace vanishes, `tr χ = -5`, `tr χ³ = -125`, a singlet of charge `5` cancels both;
   at `α = π/2` all fifteen light fields acquire `i`, and the charge-`10` Majorana pair changes sign.
4. **The Standard Model subgroup (`hypercharge_cubic`, `hypercharge_linear`, `mixed_su3`,
   `mixed_su2`, `su3_cubic`, `witten_even`, `chi_eq`, `baryon_lepton_three`).** With
   `Q = (3,2)₁, uᶜ = (3̄,1)₋₄, dᶜ = (3̄,1)₂, ℓ = (1,2)₋₃, eᶜ = (1,1)₆` (subscript `6Y`, p. S113):
   every perturbative anomaly cancels, there are four doublets per generation (Witten's `SU(2)`
   anomaly cancels), `χ = 5(B - L) - 4Y`, and the four crossings per generation (three quarks and a
   lepton) give `ΔB = ΔL = 3` over three generations.
5. **One-loop coefficients (`sum_Y_sq`, `squared_lengths`, `beta_coefficients`).** `∑ Y² = 10/3` per
   generation; `m₅ = 1/10`, `m_Y = 11/36`, `m₂ = m₃ = 1/12`; `24π² B_f = 11 C_A - 2 T_f` gives
   `43, -20, 10, 21` (p. S5, p. S114), with `T(10) = 3 T(5)` from item 1.
-/

namespace Unification.ChiralLattice.Anomaly

open Finset

/-! ## Section 1: traces in the antisymmetric square -/

section Antisym

variable {N : ℕ}

/-- The sum over weights `uᵢ + uⱼ`, `i < j`, of the antisymmetric square of the fundamental. -/
def antisymSum (f : Fin N → Fin N → ℝ) : ℝ :=
  ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2

/-- Twice the sum over `i < j` of a symmetric function is the full double sum less the diagonal. -/
theorem two_antisymSum {f : Fin N → Fin N → ℝ} (hf : ∀ i j, f i j = f j i) :
    2 * antisymSum f = ∑ i, ∑ j, f i j - ∑ i, f i i := by
  unfold antisymSum
  have hsplit : ∑ i, ∑ j, f i j =
      ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2 +
      ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1), f p.1 p.2 +
      ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 = p.2), f p.1 p.2 := by
    rw [← Fintype.sum_prod_type' (f := f)]
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun p : Fin N × Fin N => p.1 < p.2)]
    rw [← Finset.sum_filter_add_sum_filter_not (univ.filter fun p : Fin N × Fin N => ¬ p.1 < p.2)
      (fun p => p.2 < p.1)]
    rw [Finset.filter_filter, Finset.filter_filter, add_assoc]
    congr 2
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨not_lt.mpr h.le, h⟩
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext p; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      · intro h; exact ⟨by rw [h]; exact lt_irrefl _, by rw [h]; exact lt_irrefl _⟩
  have hswap : ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1), f p.1 p.2 =
      ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro p hp; simpa using hp
    · intro p hp; simpa using hp
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; exact hf _ _
  have hdiag : ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 = p.2), f p.1 p.2 =
      ∑ i, f i i := by
    refine (Finset.sum_nbij' (fun i => (i, i)) Prod.fst ?_ ?_ ?_ ?_ ?_).symm
    · intro i _; simp
    · intro p _; simp
    · intro i _; rfl
    · intro p hp; simp only [mem_filter] at hp; exact Prod.ext rfl hp.2
    · intro i _; rfl
  rw [hsplit, hswap, hdiag]; ring

/-- **Eq. (S109) for every `N`.** For weights summing to zero,
`∑_{i<j} (uᵢ + uⱼ)³ = (N - 4) ∑ uᵢ³`. -/
theorem antisym_cube (u : Fin N → ℝ) (hu : ∑ i, u i = 0) :
    antisymSum (fun i j => (u i + u j) ^ 3) = ((N : ℝ) - 4) * ∑ i, u i ^ 3 := by
  have h2 := two_antisymSum (f := fun i j => (u i + u j) ^ 3) (fun i j => by ring)
  have inner : ∀ i, ∑ j, (u i + u j) ^ 3 =
      N * u i ^ 3 + ∑ j, u j ^ 3 + 3 * u i ^ 2 * (∑ j, u j) + 3 * u i * ∑ j, u j ^ 2 := by
    intro i
    rw [show (N : ℝ) * u i ^ 3 = ∑ _j : Fin N, u i ^ 3 by simp, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hexp : ∑ i, ∑ j, (u i + u j) ^ 3 = 2 * N * ∑ i, u i ^ 3 := by
    simp only [inner, hu, mul_zero, add_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdiag : ∑ i, (u i + u i) ^ 3 = 8 * ∑ i, u i ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hdiag] at h2
  linarith

/-- **Eq. (S110) for every `N`, polarised.** For two traceless diagonal generators,
`∑_{i<j} (mᵢ + mⱼ)(hᵢ + hⱼ) = (N - 2) ∑ mᵢ hᵢ`. -/
theorem antisym_bilinear (m h : Fin N → ℝ) (hm : ∑ i, m i = 0) (hh : ∑ i, h i = 0) :
    antisymSum (fun i j => (m i + m j) * (h i + h j)) = ((N : ℝ) - 2) * ∑ i, m i * h i := by
  have h2 := two_antisymSum (f := fun i j => (m i + m j) * (h i + h j)) (fun i j => by ring)
  have inner : ∀ i, ∑ j, (m i + m j) * (h i + h j) =
      N * (m i * h i) + ∑ j, m j * h j + m i * (∑ j, h j) + h i * ∑ j, m j := by
    intro i
    rw [show (N : ℝ) * (m i * h i) = ∑ _j : Fin N, m i * h i by simp, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hexp : ∑ i, ∑ j, (m i + m j) * (h i + h j) = 2 * N * ∑ i, m i * h i := by
    simp only [inner, hm, hh, mul_zero, add_zero]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdiag : ∑ i, (m i + m i) * (h i + h i) = 4 * ∑ i, m i * h i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hdiag] at h2
  linarith

/-- **The `SU(5)` cubic anomaly cancels**: `tr₁₀ Z³ + tr₅̄ Z³ = 0` for every traceless diagonal `Z`. -/
theorem su5_cancels (u : Fin 5 → ℝ) (hu : ∑ i, u i = 0) :
    antisymSum (fun i j => (u i + u j) ^ 3) + ∑ i, (-u i) ^ 3 = 0 := by
  rw [antisym_cube u hu]
  simp only [Odd.neg_pow (by decide : Odd 3), Finset.sum_neg_distrib]
  push_cast; ring

/-- `tr₁₀ Z² = 3 ∑ uᵢ²` (Eq. (S110)) and `tr₅̄ Z² = ∑ uᵢ²`: ratio `3 : 1`. -/
theorem su5_squares (u : Fin 5 → ℝ) (hu : ∑ i, u i = 0) :
    antisymSum (fun i j => (u i + u j) ^ 2) = 3 * ∑ i, u i ^ 2 ∧
      ∑ i, (-u i) ^ 2 = ∑ i, u i ^ 2 := by
  refine ⟨?_, by simp⟩
  have := antisym_bilinear u u hu hu
  simp only [← sq] at this
  rw [this]; push_cast; ring

end Antisym

/-! ## Section 2: the crossing count of the unit cycle -/

/-- `m = P₄ - P₅` (indices `0, …, 4` for colors `1, …, 5`). -/
def mGen : Fin 5 → ℤ := ![0, 0, 0, 1, -1]
/-- `h_el = P₄ - P₁`. -/
def hGen : Fin 5 → ℤ := ![-1, 0, 0, 1, 0]

/-- The weights `ij`, `i < j`, of the `10`. -/
def tenWeights : Finset (Fin 5 × Fin 5) := univ.filter fun p => p.1 < p.2

/-- **Three weights of the `10` have `b q = 1`**: `24`, `34` and `15` (p. S108). -/
theorem crossings_ten :
    tenWeights.filter (fun p => (mGen p.1 + mGen p.2) * (hGen p.1 + hGen p.2) = 1) =
      {(1, 3), (2, 3), (0, 4)} := by decide

/-- No weight of the `10` has `b q = -1`. -/
theorem no_downward_ten :
    tenWeights.filter (fun p => (mGen p.1 + mGen p.2) * (hGen p.1 + hGen p.2) = -1) = ∅ := by
  decide

/-- **One weight of the `5̄` has `b q = 1`**, `4̄`, and none has `b q = -1`. -/
theorem crossings_fivebar :
    univ.filter (fun i : Fin 5 => (-mGen i) * (-hGen i) = 1) = {3} ∧
      univ.filter (fun i : Fin 5 => (-mGen i) * (-hGen i) = -1) = ∅ := by
  decide

/-- The counts are the traces: `(N - 2) tr(m h_el) = 3` in the `10` and `tr(m h_el) = 1` in the `5̄`. -/
theorem crossings_from_trace :
    antisymSum (fun i j => ((mGen i : ℝ) + mGen j) * ((hGen i : ℝ) + hGen j)) =
      ((5 : ℕ) - 2 : ℝ) * ∑ i, (mGen i : ℝ) * hGen i ∧ ∑ i, (mGen i : ℝ) * hGen i = 1 := by
  refine ⟨antisym_bilinear _ _ ?_ ?_, ?_⟩ <;>
    simp [Fin.sum_univ_five, mGen, hGen]

/-- **Crossing counts.** INPUT `hcross`: per unit of topological charge, each weight with `b q = 1`
adds one upward crossing and each with `b q = -1` one downward crossing (Landau levels, Eq. (S114)).
The weights are counted here; the downward count is zero. Then `(ΔN₁₀, ΔN₅̄) = (3ν, ν)` per generation
and `(9ν, 3ν)` over three generations. -/
theorem zero_mode_counts (ν : ℤ) (ΔN₁₀ ΔN₅ : ℤ)
    (hcross : ΔN₁₀ = ν * ((tenWeights.filter
        (fun p => (mGen p.1 + mGen p.2) * (hGen p.1 + hGen p.2) = 1)).card -
        (tenWeights.filter
        (fun p => (mGen p.1 + mGen p.2) * (hGen p.1 + hGen p.2) = -1)).card : ℤ) ∧
      ΔN₅ = ν * ((univ.filter (fun i : Fin 5 => (-mGen i) * (-hGen i) = 1)).card -
        (univ.filter (fun i : Fin 5 => (-mGen i) * (-hGen i) = -1)).card : ℤ)) :
    ΔN₁₀ = 3 * ν ∧ ΔN₅ = ν ∧ 3 * ΔN₁₀ = 9 * ν ∧ 3 * ΔN₅ = 3 * ν := by
  rw [crossings_ten, no_downward_ten, crossings_fivebar.1, crossings_fivebar.2] at hcross
  obtain ⟨h1, h2⟩ := hcross
  simp only [card_singleton, card_empty, Nat.cast_zero, sub_zero, Nat.cast_one] at h1 h2
  rw [show ({(1, 3), (2, 3), (0, 4)} : Finset (Fin 5 × Fin 5)).card = 3 by decide] at h1
  refine ⟨by rw [h1]; push_cast; ring, by rw [h2]; push_cast; ring, by rw [h1]; push_cast; ring,
    by rw [h2]; push_cast; ring⟩

/-! ## Section 3: `U(1)_χ` -/

/-- The mixed `SU(5)² U(1)_χ` trace vanishes: `1 · 3 ∑ uᵢ² + (-3) · ∑ uᵢ² = 0`. -/
theorem chi_mixed (u : Fin 5 → ℝ) (hu : ∑ i, u i = 0) :
    1 * antisymSum (fun i j => (u i + u j) ^ 2) + (-3) * ∑ i, (-u i) ^ 2 = 0 := by
  rw [(su5_squares u hu).1, (su5_squares u hu).2]; ring

/-- `tr χ = -5`, `tr χ³ = -125`, and a singlet of charge `5` cancels both. -/
theorem chi_traces :
    (10 * 1 + 5 * (-3) : ℤ) = -5 ∧ (10 * 1 ^ 3 + 5 * (-3) ^ 3 : ℤ) = -125 ∧
      (-5 + 5 : ℤ) = 0 ∧ (-125 + 5 ^ 3 : ℤ) = 0 := by norm_num

/-- At `α = π/2` the charges `1` and `-3` both give `i`; the charge-`10` Majorana pair gives `-1`. -/
theorem chi_phase :
    Complex.exp (Complex.I * (Real.pi / 2) * 1) = Complex.I ∧
      Complex.exp (Complex.I * (Real.pi / 2) * (-3)) = Complex.I ∧
      Complex.exp (Complex.I * (Real.pi / 2) * 10) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_one, mul_comm, Complex.exp_mul_I]
    simp [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · rw [show Complex.I * (Real.pi / 2) * (-3) = ((-(3 * Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    have hc : Real.cos (-(3 * Real.pi / 2)) = 0 := by
      rw [Real.cos_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    have hs : Real.sin (-(3 * Real.pi / 2)) = 1 := by
      rw [Real.sin_neg, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two, neg_neg]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]; simp
  · rw [show Complex.I * (Real.pi / 2) * 10 = ((5 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    have hc : Real.cos (5 * Real.pi) = -1 := by
      rw [show 5 * Real.pi = Real.pi + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    have hs : Real.sin (5 * Real.pi) = 0 := by
      rw [show 5 * Real.pi = ((5 : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]; simp

/-! ## Section 4: the Standard Model subgroup -/

/-- A left-handed multiplet of one generation: color dimension, color sign (`1` triplet, `-1`
antitriplet, `0` singlet), weak dimension, `6Y`, `3B`, lepton number. -/
structure Multiplet where
  colorDim : ℤ
  colorSign : ℤ
  weakDim : ℤ
  sixY : ℤ
  threeB : ℤ
  lepton : ℤ

/-- `Q, uᶜ, dᶜ, ℓ, eᶜ` (p. S113). -/
def generation : List Multiplet :=
  [⟨3, 1, 2, 1, 1, 0⟩, ⟨3, -1, 1, -4, -1, 0⟩, ⟨3, -1, 1, 2, -1, 0⟩, ⟨1, 0, 2, -3, 0, 1⟩,
    ⟨1, 0, 1, 6, 0, -1⟩]

/-- `∑ (6Y)³ = 0` over the generation: the `U(1)_Y³` anomaly cancels. -/
theorem hypercharge_cubic :
    (generation.map fun f => f.colorDim * f.weakDim * f.sixY ^ 3).sum = 0 := by decide
/-- `∑ 6Y = 0`: the mixed gauge–gravitational anomaly cancels. -/
theorem hypercharge_linear : (generation.map fun f => f.colorDim * f.weakDim * f.sixY).sum = 0 := by
  decide
/-- `SU(3)² U(1)_Y` cancels. -/
theorem mixed_su3 :
    (generation.map fun f => (if f.colorDim = 3 then 1 else 0) * f.weakDim * f.sixY).sum = 0 := by
  decide
/-- `SU(2)² U(1)_Y` cancels. -/
theorem mixed_su2 :
    (generation.map fun f => (if f.weakDim = 2 then 1 else 0) * f.colorDim * f.sixY).sum = 0 := by
  decide
/-- `SU(3)³` cancels: triplets less antitriplets. -/
theorem su3_cubic : (generation.map fun f => f.colorSign * f.weakDim).sum = 0 := by decide
/-- **Witten's anomaly cancels**: four weak doublets per generation. -/
theorem witten_even :
    (generation.map fun f => if f.weakDim = 2 then f.colorDim else 0).sum = 4 := by decide

/-- **`χ = 5(B - L) - 4Y`** reproduces the charges `1` on the `10` (`Q, uᶜ, eᶜ`) and `-3` on the
`5̄` (`dᶜ, ℓ`): in integers, `6χ = 10 (3B) - 30 L - 4 (6Y)`. -/
theorem chi_eq :
    generation.map (fun f => 10 * f.threeB - 30 * f.lepton - 4 * f.sixY) = [6, 6, -18, -18, 6] := by
  decide

/-- A colour index of `Fin 5` (the first three) under `S(U(3) × U(2))`. -/
def isColor (i : Fin 5) : Bool := decide (i.val < 3)

/-- `3B` of a weight `ij` of the `10`: `Q` (one colour, one weak index) `1`, `uᶜ` (two colour) `-1`,
`eᶜ` (two weak) `0`. -/
def tenThreeB (p : Fin 5 × Fin 5) : ℤ :=
  if isColor p.1 && isColor p.2 then -1 else if isColor p.1 || isColor p.2 then 1 else 0
/-- Lepton number of a weight of the `10`: `eᶜ` has `-1`. -/
def tenLepton (p : Fin 5 × Fin 5) : ℤ := if !isColor p.1 && !isColor p.2 then -1 else 0
/-- `3B` of a weight of the `5̄`: `dᶜ` (colour) `-1`. -/
def fiveThreeB (i : Fin 5) : ℤ := if isColor i then -1 else 0
/-- Lepton number of a weight of the `5̄`: `ℓ` (weak) `1`. -/
def fiveLepton (i : Fin 5) : ℤ := if isColor i then 0 else 1

/-- **`ΔB = ΔL = 3`.** The three crossings of the `10` are all quarks `Q` and the crossing of the
`5̄` is the lepton `ℓ`: per generation `3ΔB = 3`, `ΔL = 1`; over three generations `ΔB = ΔL = 3`. -/
theorem baryon_lepton_three :
    3 * (∑ p ∈ tenWeights.filter
        (fun p => (mGen p.1 + mGen p.2) * (hGen p.1 + hGen p.2) = 1), tenThreeB p +
      ∑ i ∈ univ.filter (fun i : Fin 5 => (-mGen i) * (-hGen i) = 1), fiveThreeB i) = 3 * 3 ∧
    3 * (∑ p ∈ tenWeights.filter
        (fun p => (mGen p.1 + mGen p.2) * (hGen p.1 + hGen p.2) = 1), tenLepton p +
      ∑ i ∈ univ.filter (fun i : Fin 5 => (-mGen i) * (-hGen i) = 1), fiveLepton i) = 3 := by
  rw [crossings_ten, crossings_fivebar.1]
  decide

/-! ## Section 5: one-loop coefficients -/

/-- `∑ Y² = 10/3` per generation. -/
theorem sum_Y_sq :
    (((generation.map fun f => f.colorDim * f.weakDim * f.sixY ^ 2).sum : ℤ) : ℚ) / 36 = 10 / 3 := by
  rw [show (generation.map fun f => f.colorDim * f.weakDim * f.sixY ^ 2).sum = 120 by decide]
  norm_num

/-- Squared generator lengths: `m₅ = (1/2)/5`, `m_Y = (3·(1/9) + 2·(1/4) + 1)/6`, `m₂ = m₃ = (1/2)/6`. -/
theorem squared_lengths :
    (1 / 2 : ℚ) / 5 = 1 / 10 ∧ (3 * (1 / 9) + 2 * (1 / 4) + 1 : ℚ) / 6 = 11 / 36 ∧
      (1 / 2 : ℚ) / 6 = 1 / 12 := by norm_num

/-- **`24π² B_f = 11 C_A - 2 T_f`.** With `T(5) = 1/2` and `T(10) = (5 - 2) T(5)` (from
`antisym_bilinear`), and, from `generation`, `T_Y = 3 ∑ Y²`, the number of weak doublets and the
number of colour (anti)triplets counted with weak multiplicity, over three generations:
`43, -20, 10, 21`. -/
theorem beta_coefficients :
    (11 * 5 - 2 * (3 * ((5 - 2) * (1 / 2) + 1 / 2)) : ℚ) = 43 ∧
      (11 * 0 - 2 * (3 * ((((generation.map fun f => f.colorDim * f.weakDim * f.sixY ^ 2).sum : ℤ)
        : ℚ) / 36)) : ℚ) = -20 ∧
      (11 * 2 - 2 * (3 * (((generation.map fun f => if f.weakDim = 2 then f.colorDim else 0).sum
        : ℤ) : ℚ) * (1 / 2)) : ℚ) = 10 ∧
      (11 * 3 - 2 * (3 * (((generation.map fun f => if f.colorDim = 3 then f.weakDim else 0).sum
        : ℤ) : ℚ) * (1 / 2)) : ℚ) = 21 := by
  rw [show (generation.map fun f => f.colorDim * f.weakDim * f.sixY ^ 2).sum = 120 by decide,
    show (generation.map fun f => if f.weakDim = 2 then f.colorDim else 0).sum = 4 by decide,
    show (generation.map fun f => if f.colorDim = 3 then f.weakDim else 0).sum = 4 by decide]
  norm_num

end Unification.ChiralLattice.Anomaly

#print axioms Unification.ChiralLattice.Anomaly.two_antisymSum
#print axioms Unification.ChiralLattice.Anomaly.antisym_cube
#print axioms Unification.ChiralLattice.Anomaly.antisym_bilinear
#print axioms Unification.ChiralLattice.Anomaly.su5_cancels
#print axioms Unification.ChiralLattice.Anomaly.su5_squares
#print axioms Unification.ChiralLattice.Anomaly.crossings_ten
#print axioms Unification.ChiralLattice.Anomaly.no_downward_ten
#print axioms Unification.ChiralLattice.Anomaly.crossings_fivebar
#print axioms Unification.ChiralLattice.Anomaly.crossings_from_trace
#print axioms Unification.ChiralLattice.Anomaly.zero_mode_counts
#print axioms Unification.ChiralLattice.Anomaly.chi_mixed
#print axioms Unification.ChiralLattice.Anomaly.chi_traces
#print axioms Unification.ChiralLattice.Anomaly.chi_phase
#print axioms Unification.ChiralLattice.Anomaly.hypercharge_cubic
#print axioms Unification.ChiralLattice.Anomaly.hypercharge_linear
#print axioms Unification.ChiralLattice.Anomaly.mixed_su3
#print axioms Unification.ChiralLattice.Anomaly.mixed_su2
#print axioms Unification.ChiralLattice.Anomaly.su3_cubic
#print axioms Unification.ChiralLattice.Anomaly.witten_even
#print axioms Unification.ChiralLattice.Anomaly.chi_eq
#print axioms Unification.ChiralLattice.Anomaly.baryon_lepton_three
#print axioms Unification.ChiralLattice.Anomaly.sum_Y_sq
#print axioms Unification.ChiralLattice.Anomaly.squared_lengths
#print axioms Unification.ChiralLattice.Anomaly.beta_coefficients
