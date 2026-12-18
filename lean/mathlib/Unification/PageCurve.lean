import Unification.Collapse
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Unification.Quantum.PartialTrace
import Unification.Quantum.States
import Unification.Quantum.Entanglement
import Unification.Quantum.Preparation
import Unification.Quantum.Dynamics
import Unification.CodeShadow
import Unification.BlackHole

/-!
# Fine-Grained Rényi-2 Entropy, the Page Curve, Lubkin–Page Typicality, and Quantum Code Shadows

This module formalizes finite-dimensional quantum-information foundations for entanglement across
cuts, bipartite evaporation schedules, two-design purity concentration, and quantum
error-correcting code shadows, addressing open direction (c) of `blackholes.tex` while linking
`Unification.Quantum.Entanglement`, `Unification.Quantum.Preparation`,
`Unification.Quantum.Dynamics`, `Unification.CodeShadow`, and `Unification.BlackHole`:

- **Part PC1 (Purity, Rényi-2 entropy, spectral/dimension bounds, and unitary invariance):**
  Defines matrix purity `γ(ρ) = Re Tr(ρᴴ ρ)` and Rényi-2 entropy `S₂(ρ) = -ln γ(ρ)`, proves
  unitary and `Quantum.propagator` invariance, and proves sharp rank and dimension bounds for
  all finite-dimensional density matrices (`1 / |ι| ≤ 1 / rank(ρ) ≤ γ(ρ) ≤ 1` and
  `0 ≤ S₂(ρ) ≤ ln rank(ρ) ≤ ln |ι|`), with exact equality characterizations for pure
  projections (`γ(ρ) = 1 ↔ ρ² = ρ`) and maximally mixed states (`γ(ρ) = 1 / |ι| ↔ ρ = |ι|⁻¹ I`).

- **Part PC2 (Bipartite symmetry, universal Page-triangle bound, and Bell evaporation):**
  Re-exports the right reduced density matrix `reducedRight ψ = Cᵀ (Cᵀ)ᴴ = (Cᴴ C)ᵀ` alongside
  `Quantum.reducedLeft ψ = C Cᴴ`, proves equality of all positive power traces and hence
  exact bipartite purity and Rényi-2 symmetry
  `S₂(ρ_A) = S₂(ρ_B)` for all bipartite vectors, derives the universal Page-triangle bound
  `S₂(ρ_R) ≤ min(k, N - k) ln 2` along any `UnitaryEvaporationSchedule N` (Page 1993), proves
  purity recovery at `k = 0` and `k = N` plus strict sub-thermality after the Page midpoint,
  constructs an explicit Bell-pair schedule `bellEvaporationSchedule N` saturating the Page
  curve identically at every step, and proves coexistence of global purity with maximally mixed
  early/late radiation cuts (`early_late_radiation_coexists_with_purity`).

- **Part PC3 (Exact swap trick and Lubkin–Page two-design theorem):**
  Proves the two-copy swap identity `Re Tr(S_A (ρ_AB ⊗ₖ ρ_AB)) = γ(ρ_B)` and the exact
  Lubkin–Page symmetric-subspace trace identity `(d_A + d_B) / (d_A d_B + 1)` (Lubkin 1978;
  Page 1993), deriving ensemble Rényi-2 lower bounds near maximal thermality.

- **Part PC4 (Knill–Laflamme quantum error-correcting code shadows and qutrit witness):**
  Formalizes general mixed-state partial traces, isometric encodings, and erasure-decoupled
  `QuantumCodeShadow` structures (Knill & Laflamme 1997; Almheiri, Dong & Harlow 2015), proves
  complete marginal indistinguishability across cut `A` (including for encoded H1
  `Quantum.triangleDensity W` states), constructs the explicit `[[3, 1, 2]]` qutrit
  secret-sharing code (Cleve, Gottesman & Lo 1999) where all three single-qutrit marginals are
  maximally mixed while the encoded 3-qutrit state of any pure qutrit has `S₂ = 0`, and bridges
  `UnitaryEvaporationSchedule` to `BlackHole.bhBits` and `BlackHole.bhEntropy`.

## Epistemic Scope
Every physical hypothesis enters as an explicit field of a named `structure` citing its source.
All theorems proved here are exact finite-dimensional quantum-information and linear-algebraic
results; as noted in `blackholes.tex`, finite-dimensional Page-curve and code-shadow theorems
demonstrate mathematical compatibility between unitary global evolution and locally thermal
cuts, and do not by themselves derive bulk quantum gravity, semiclassical gravitational path
integrals, or bulk locality.
-/

namespace Unification.PageCurve

open Matrix
open scoped ComplexOrder MatrixOrder TensorProduct Kronecker BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part PC1: Purity, Rényi-2 Entropy, Rank/Dimension Bounds, and Unitary Invariance -/

/-- Purity `γ(ρ) = Re Tr(ρᴴ ρ)` of a complex square matrix `ρ` (Hilbert–Schmidt squared norm,
reducing to `Re Tr(ρ²)` whenever `ρ` is Hermitian; Lubkin 1978). -/
def purity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  delta% Quantum.purity ρ

/-- `PageCurve.purity` coincides definitionally with `Quantum.purity`. -/
theorem purity_eq_quantum {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρ = Quantum.purity ρ := rfl

/-- Rényi-2 fine-grained entropy `S₂(ρ) = -ln γ(ρ)` in nats (Rényi 1961; Lubkin 1978; Page 1993). -/
def renyiTwo {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  -Real.log (purity ρ)

/-- `PageCurve.renyiTwo` coincides definitionally with `Quantum.renyiTwo`. -/
theorem renyiTwo_eq_quantum {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    renyiTwo ρ = Quantum.renyiTwo ρ := rfl

/-- Entrywise expansion of purity as the sum of squared moduli `∑_{i, j} |ρ_{ij}|²`. -/
theorem purity_eq_sum_normSq {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρ = ∑ i : ι, ∑ j : ι, Complex.normSq (ρ i j) :=
  Quantum.purity_eq_sum_normSq ρ

/-- The complex trace `Tr(ρᴴ ρ)` equals `(purity ρ : ℂ)` with vanishing imaginary part. -/
theorem trace_conjTranspose_mul_self_eq_purity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    (ρᴴ * ρ).trace = (purity ρ : ℂ) :=
  Quantum.trace_conjTranspose_mul_self_eq_purity ρ

/-- Purity is nonnegative for every complex matrix. -/
theorem purity_nonneg {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    0 ≤ purity ρ :=
  Quantum.purity_nonneg ρ

/-- Purity vanishes if and only if the matrix is identically zero. -/
theorem purity_eq_zero_iff {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρ = 0 ↔ ρ = 0 :=
  Quantum.purity_eq_zero_iff ρ

/-- Every nonzero matrix has strictly positive purity. -/
theorem purity_pos_of_ne_zero {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ} (h : ρ ≠ 0) :
    0 < purity ρ :=
  Quantum.purity_pos_of_ne_zero h

/-- For a Hermitian matrix `ρ`, `purity ρ = Re Tr(ρ²)`. -/
theorem purity_of_isHermitian {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ} (h : ρ.IsHermitian) :
    purity ρ = (ρ * ρ).trace.re :=
  Quantum.purity_of_isHermitian h

/-- Purity is invariant under conjugate transposition. -/
theorem purity_conjTranspose {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    purity ρᴴ = purity ρ :=
  Quantum.purity_conjTranspose ρ

/-- Purity is invariant under unitary conjugation `ρ ↦ U ρ Uᴴ`. -/
theorem purity_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    purity (U * ρ * Uᴴ) = purity ρ :=
  Quantum.purity_unitary_conj ρ hU

/-- Rényi-2 entropy is invariant under unitary conjugation `ρ ↦ U ρ Uᴴ`. -/
theorem renyiTwo_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    renyiTwo (U * ρ * Uᴴ) = renyiTwo ρ :=
  Quantum.renyiTwo_unitary_conj ρ hU

/-- Purity is conserved along Hamiltonian unitary time evolution `Quantum.propagator H ℏ t`. -/
theorem purity_propagator_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (ℏ t : ℝ) :
    purity (Quantum.propagator H ℏ t * ρ * (Quantum.propagator H ℏ t)ᴴ) = purity ρ :=
  purity_unitary_conj ρ (Quantum.propagator_unitary hH ℏ t)

/-- Rényi-2 entropy is conserved along Hamiltonian unitary time evolution `Quantum.propagator H ℏ t`. -/
theorem renyiTwo_propagator_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ρ : Matrix ι ι ℂ) (ℏ t : ℝ) :
    renyiTwo (Quantum.propagator H ℏ t * ρ * (Quantum.propagator H ℏ t)ᴴ) = renyiTwo ρ :=
  renyiTwo_unitary_conj ρ (Quantum.propagator_unitary hH ℏ t)

/-- Spectral formula for the purity of a Hermitian matrix: `γ(ρ) = ∑_i λ_i²`. -/
theorem purity_eq_sum_eigenvalues_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (h : ρ.IsHermitian) :
    purity ρ = ∑ i : ι, (h.eigenvalues i) ^ 2 := by
  let U : Matrix ι ι ℂ := (h.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitary (Matrix ι ι ℂ) := h.eigenvectorUnitary.2
  let D : Matrix ι ι ℂ := diagonal (fun i => (h.eigenvalues i : ℂ))
  have hspec : ρ = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
      using h.spectral_theorem
  conv_lhs => rw [hspec]
  rw [purity_unitary_conj D hU, purity_eq_sum_normSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [D, Complex.normSq_ofReal, sq]
  · intro j _ hji
    simp [D, diagonal_apply_ne _ hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The real eigenvalues of a trace-one Hermitian matrix sum to `1`. -/
theorem sum_eigenvalues_of_trace_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (h : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ∑ i : ι, h.eigenvalues i = 1 := by
  have hsum : (∑ i : ι, (h.eigenvalues i : ℂ)) = 1 :=
    h.trace_eq_sum_eigenvalues.symm.trans htr
  have hre := congrArg Complex.re hsum
  simpa using hre

/-- Every density matrix (`PosSemidef`, `trace = 1`) is nonzero and hence has strictly positive
purity. -/
theorem purity_pos_of_density {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (_hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 < purity ρ := by
  refine purity_pos_of_ne_zero ?_
  rintro rfl
  simp at htr

/-- Every eigenvalue of a density matrix lies in `[0, 1]`. -/
theorem eigenvalues_mem_Icc_of_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) (i : ι) :
    0 ≤ hpos.isHermitian.eigenvalues i ∧ hpos.isHermitian.eigenvalues i ≤ 1 := by
  have hnn : ∀ j : ι, 0 ≤ hpos.isHermitian.eigenvalues j := hpos.eigenvalues_nonneg
  refine ⟨hnn i, ?_⟩
  calc
    hpos.isHermitian.eigenvalues i
      ≤ ∑ j : ι, hpos.isHermitian.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    _ = 1 := sum_eigenvalues_of_trace_one hpos.isHermitian htr

/-- Upper bound on purity: every density matrix satisfies `purity ρ ≤ 1`. -/
theorem purity_le_one_of_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    purity ρ ≤ 1 := by
  rw [purity_eq_sum_eigenvalues_sq hpos.isHermitian,
    ← sum_eigenvalues_of_trace_one hpos.isHermitian htr]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨h0, h1⟩ := eigenvalues_mem_Icc_of_density hpos htr i
  nlinarith

/-- A density matrix has unit purity `purity ρ = 1` if and only if it is idempotent (`ρ² = ρ`,
characterizing pure-state rank-one projections). -/
theorem purity_eq_one_iff_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    purity ρ = 1 ↔ ρ * ρ = ρ := by
  let hH := hpos.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ unitary (Matrix ι ι ℂ) := hH.eigenvectorUnitary.2
  have hu1 : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  let D : Matrix ι ι ℂ := diagonal (fun i => (hH.eigenvalues i : ℂ))
  have hspec : ρ = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
      using hH.spectral_theorem
  have hsq : ρ * ρ = U * (D * D) * Uᴴ := by
    calc
      ρ * ρ = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hspec]
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hidem_iff : ρ * ρ = ρ ↔ ∀ i : ι, (hH.eigenvalues i) ^ 2 = hH.eigenvalues i := by
    constructor
    · intro hrr i
      have hDD : D * D = D := by
        calc
          D * D = Uᴴ * (U * (D * D) * Uᴴ) * U := by
            simp only [Matrix.mul_assoc]
            rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
          _ = Uᴴ * (U * D * Uᴴ) * U := by rw [← hsq, hrr, hspec]
          _ = D := by
            simp only [Matrix.mul_assoc]
            rw [hu1, Matrix.mul_one, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
      have hentry := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hDD
      simpa [D, diagonal_mul_diagonal, sq] using hentry
    · intro heig
      have hDD : D * D = D := by
        ext i j
        rw [diagonal_mul_diagonal]
        by_cases hij : i = j
        · subst hij
          simp only [D, diagonal_apply_eq]
          have hi := heig i
          rw [sq] at hi
          exact_mod_cast hi
        · simp [D, diagonal_apply_ne _ hij]
      rw [hsq, hDD, ← hspec]
  rw [hidem_iff, purity_eq_sum_eigenvalues_sq hH]
  have hsum1 := sum_eigenvalues_of_trace_one hH htr
  have hdiff_nonneg : ∀ i : ι, 0 ≤ hH.eigenvalues i - (hH.eigenvalues i) ^ 2 := by
    intro i
    obtain ⟨h0, h1⟩ := eigenvalues_mem_Icc_of_density hpos htr i
    nlinarith
  constructor
  · intro hp1
    have hzero : ∑ i : ι, (hH.eigenvalues i - (hH.eigenvalues i) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsum1, hp1, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hdiff_nonneg i)).mp hzero
    intro i
    linarith [hall i (Finset.mem_univ i)]
  · intro heig
    calc
      ∑ i : ι, (hH.eigenvalues i) ^ 2 = ∑ i : ι, hH.eigenvalues i :=
        Finset.sum_congr rfl fun i _ => heig i
      _ = 1 := hsum1

/-- Exact Hilbert–Schmidt shift identity around the maximally mixed state: for any Hermitian
trace-one matrix `ρ` on a nonempty finite index type `ι`,
`purity (ρ - |ι|⁻¹ • 1) = purity ρ - 1 / |ι|`. -/
theorem purity_sub_inv_card_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) (htr : ρ.trace = 1) :
    purity (ρ - ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) =
      purity ρ - 1 / (Fintype.card ι : ℝ) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set c : ℝ := n⁻¹
  set z : ℂ := ((Fintype.card ι : ℂ)⁻¹)
  have hz_eq : z = (c : ℂ) := by simp [z, c, n]
  let Δ : Matrix ι ι ℂ := ρ - z • (1 : Matrix ι ι ℂ)
  have hΔH : Δ.IsHermitian := by
    change (ρ - z • (1 : Matrix ι ι ℂ))ᴴ = ρ - z • (1 : Matrix ι ι ℂ)
    rw [conjTranspose_sub, hH.eq, conjTranspose_smul, hz_eq, Complex.star_def,
      Complex.conj_ofReal, conjTranspose_one]
  change purity Δ = purity ρ - 1 / n
  rw [purity_of_isHermitian hΔH, purity_of_isHermitian hH]
  have hsq : Δ * Δ = ρ * ρ - (2 * z) • ρ + (z * z) • (1 : Matrix ι ι ℂ) := by
    dsimp [Δ]
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have htr_one : (1 : Matrix ι ι ℂ).trace = (n : ℂ) := by
    simp [n]
  have htrΔ : (Δ * Δ).trace = (ρ * ρ).trace - ((2 * c : ℝ) : ℂ) + ((c ^ 2 * n : ℝ) : ℂ) := by
    rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      htr, htr_one, smul_eq_mul, smul_eq_mul, hz_eq]
    push_cast
    ring
  have hre := congrArg Complex.re htrΔ
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at hre
  rw [hre]
  dsimp [c]
  field_simp [hn_ne]
  ring

/-- Universal dimension lower bound on purity: for every density matrix on a nonempty index
type `ι`, `1 / |ι| ≤ purity ρ`. -/
theorem inv_card_le_purity_of_density {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    1 / (Fintype.card ι : ℝ) ≤ purity ρ := by
  have hnn := purity_nonneg (ρ - ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ))
  rw [purity_sub_inv_card_one hpos.isHermitian htr] at hnn
  linarith

/-- Equality in the dimension lower bound holds if and only if `ρ` is the maximally mixed
state `|ι|⁻¹ • 1`. -/
theorem purity_eq_inv_card_iff_maximallyMixed {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    purity ρ = 1 / (Fintype.card ι : ℝ) ↔
      ρ = ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
  have hshift := purity_sub_inv_card_one hpos.isHermitian htr
  constructor
  · intro hp
    have hz : purity (ρ - ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) = 0 := by
      linarith
    exact sub_eq_zero.mp ((purity_eq_zero_iff _).mp hz)
  · intro hρ
    have hz : purity (ρ - ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)) = 0 := by
      rw [hρ, sub_self, (purity_eq_zero_iff 0).mpr rfl]
    linarith

/-- Every density matrix has strictly positive matrix rank (`0 < ρ.rank`). -/
theorem rank_pos_of_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 < ρ.rank := by
  let hH := hpos.isHermitian
  rw [hH.rank_eq_card_non_zero_eigs]
  have hsum := sum_eigenvalues_of_trace_one hH htr
  have hex : ∃ i : ι, hH.eigenvalues i ≠ 0 := by
    by_contra! hall
    simp [hall] at hsum
  obtain ⟨i, hi⟩ := hex
  exact @Fintype.card_pos _ _ ⟨⟨i, hi⟩⟩

/-- Support-rank lower bound on purity: every density matrix satisfies `(ρ.rank)⁻¹ ≤ purity ρ`. -/
theorem inv_rank_le_purity_of_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (ρ.rank : ℝ)⁻¹ ≤ purity ρ := by
  let hH := hpos.isHermitian
  let S : Finset ι := Finset.univ.filter (fun i : ι => hH.eigenvalues i ≠ 0)
  have hcard : S.card = ρ.rank := by
    rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hr_pos : 0 < (ρ.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_density hpos htr)
  have hr_ne : (ρ.rank : ℝ) ≠ 0 := hr_pos.ne'
  have hsumS : ∑ i ∈ S, hH.eigenvalues i = 1 := by
    rw [← sum_eigenvalues_of_trace_one hH htr]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simpa [S] using hi
  have hsumSqS : ∑ i ∈ S, (hH.eigenvalues i) ^ 2 = purity ρ := by
    rw [purity_eq_sum_eigenvalues_sq hH]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    have hz : hH.eigenvalues i = 0 := by simpa [S] using hi
    simp [hz]
  set r : ℝ := (ρ.rank : ℝ)
  have hsq_nonneg : 0 ≤ ∑ i ∈ S, (hH.eigenvalues i - r⁻¹) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexpand : ∑ i ∈ S, (hH.eigenvalues i - r⁻¹) ^ 2 = purity ρ - r⁻¹ := by
    have hterm : ∀ i : ι, (hH.eigenvalues i - r⁻¹) ^ 2 =
        (hH.eigenvalues i) ^ 2 - 2 * r⁻¹ * hH.eigenvalues i + r⁻¹ ^ 2 := fun i => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hsumSqS, hsumS, hcard, nsmul_eq_mul]
    dsimp [r] at hr_ne ⊢
    field_simp [hr_ne]
    ring
  linarith

/-- Nonnegativity of Rényi-2 entropy for every density matrix: `0 ≤ S₂(ρ)`. -/
theorem renyiTwo_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    0 ≤ renyiTwo ρ := by
  unfold renyiTwo
  have hlog : Real.log (purity ρ) ≤ 0 :=
    Real.log_nonpos (purity_pos_of_density hpos htr).le (purity_le_one_of_density hpos htr)
  linarith

/-- Rényi-2 entropy of a density matrix vanishes if and only if `ρ` is idempotent (`ρ² = ρ`). -/
theorem renyiTwo_eq_zero_iff_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    renyiTwo ρ = 0 ↔ ρ * ρ = ρ := by
  unfold renyiTwo
  rw [neg_eq_zero, Real.log_eq_zero, ← purity_eq_one_iff_idempotent hpos htr]
  have hp : 0 < purity ρ := purity_pos_of_density hpos htr
  constructor
  · rintro (h0 | h1 | hm1)
    · linarith
    · exact h1
    · linarith
  · intro h1
    exact Or.inr (Or.inl h1)

/-- Rank upper bound on Rényi-2 entropy: `S₂(ρ) ≤ ln(rank ρ)`. -/
theorem renyiTwo_le_log_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    renyiTwo ρ ≤ Real.log (ρ.rank : ℝ) := by
  unfold renyiTwo
  have hr_pos : 0 < (ρ.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_density hpos htr)
  have hle := Real.log_le_log (inv_pos.mpr hr_pos) (inv_rank_le_purity_of_density hpos htr)
  rw [Real.log_inv] at hle
  linarith

/-- Dimension upper bound on Rényi-2 entropy: `S₂(ρ) ≤ ln |ι|`. -/
theorem renyiTwo_le_log_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    renyiTwo ρ ≤ Real.log (Fintype.card ι : ℝ) := by
  have hr_pos : 0 < (ρ.rank : ℝ) := Nat.cast_pos.mpr (rank_pos_of_density hpos htr)
  have hcard : (ρ.rank : ℝ) ≤ (Fintype.card ι : ℝ) :=
    Nat.cast_le.mpr (Matrix.rank_le_card_height ρ)
  exact (renyiTwo_le_log_rank hpos htr).trans (Real.log_le_log hr_pos hcard)

/-- Equality `S₂(ρ) = ln |ι|` holds if and only if `ρ` is the maximally mixed state `|ι|⁻¹ • 1`. -/
theorem renyiTwo_eq_log_card_iff_maximallyMixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hpos : ρ.PosSemidef) (htr : ρ.trace = 1) :
    renyiTwo ρ = Real.log (Fintype.card ι : ℝ) ↔
      ρ = ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at htr
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp_pos : 0 < purity ρ := purity_pos_of_density hpos htr
  rw [← purity_eq_inv_card_iff_maximallyMixed hpos htr]
  unfold renyiTwo
  constructor
  · intro heq
    have hlog : Real.log (purity ρ) = Real.log (1 / (Fintype.card ι : ℝ)) := by
      rw [one_div, Real.log_inv]
      linarith
    exact Real.log_injOn_pos hp_pos (one_div_pos.mpr hn_pos) hlog
  · intro hp
    rw [hp, one_div, Real.log_inv, neg_neg]

/-- The maximally mixed matrix `|ι|⁻¹ • 1` on a nonempty finite index type `ι` is a density
matrix with `purity = 1 / |ι|` and `renyiTwo = ln |ι|`. -/
theorem maximallyMixed_properties (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    let ρ : Matrix ι ι ℂ := ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)
    ρ.PosSemidef ∧ ρ.trace = 1 ∧
      purity ρ = 1 / (Fintype.card ι : ℝ) ∧
      renyiTwo ρ = Real.log (Fintype.card ι : ℝ) := by
  intro ρ
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_c_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpos : ρ.PosSemidef := by
    have hc : (0 : ℂ) ≤ ((Fintype.card ι : ℂ)⁻¹) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
      exact_mod_cast (inv_pos.mpr hn_pos).le
    exact Matrix.PosSemidef.one.smul hc
  have htr : ρ.trace = 1 := by
    dsimp [ρ]
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hn_c_ne]
  have hp : purity ρ = 1 / (Fintype.card ι : ℝ) :=
    (purity_eq_inv_card_iff_maximallyMixed hpos htr).mpr rfl
  have hr : renyiTwo ρ = Real.log (Fintype.card ι : ℝ) :=
    (renyiTwo_eq_log_card_iff_maximallyMixed hpos htr).mpr rfl
  exact ⟨hpos, htr, hp, hr⟩

/-! ### Part PC2: Bipartite Purity Symmetry, Page-Triangle Bound, and Bell Evaporation -/

/-- Partial trace of a bipartite pure state over the first factor, giving the reduced density
matrix `Cᵀ (Cᵀ)ᴴ = (Cᴴ C)ᵀ` on `b` dual to `Quantum.reducedLeft ψ = C Cᴴ` on `a`. -/
def reducedRight {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) : Matrix b b ℂ :=
  delta% Quantum.reducedRight ψ

/-- `PageCurve.reducedRight` coincides definitionally with `Quantum.reducedRight`. -/
theorem reducedRight_eq_quantum {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    reducedRight ψ = Quantum.reducedRight ψ := rfl

/-- `reducedRight ψ` is positive semidefinite for every bipartite vector `ψ`. -/
theorem reducedRight_posSemidef {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (reducedRight ψ).PosSemidef :=
  Quantum.reducedRight_posSemidef ψ

/-- The trace of `reducedRight ψ` equals the squared norm of `ψ` in the product basis. -/
theorem reducedRight_trace {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (reducedRight ψ).trace =
      ∑ i : a, ∑ j : b, (Complex.normSq (Quantum.coefficients ψ i j) : ℂ) :=
  Quantum.reducedRight_trace ψ

/-- The matrix rank of `reducedRight ψ` equals `Quantum.schmidtRank ψ`. -/
theorem reducedRight_rank_eq_schmidtRank
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (reducedRight ψ).rank = Quantum.schmidtRank ψ :=
  Quantum.reducedRight_rank_eq_schmidtRank ψ

/-- Left and right reduced density matrices have identical support rank (`rank ρ_A = rank ρ_B`). -/
theorem reducedLeft_rank_eq_reducedRight_rank
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (Quantum.reducedLeft ψ).rank = (reducedRight ψ).rank :=
  Quantum.reducedLeft_rank_eq_reducedRight_rank ψ

-- Mirrors RFT-SIRM's `Matrix.trace_mul_pow_comm_of_ne_zero` from Mathlib PR #44917
-- (Apache-2.0, commit ad49fadc9d42bbf123827c177f2e8649a5e775cf).
private theorem trace_mul_pow_comm_of_ne_zero
    {a b R : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [CommSemiring R]
    (A : Matrix a b R) (B : Matrix b a R) {k : ℕ} (hk : k ≠ 0) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  have moveFactor (n : ℕ) : (A * B) ^ n * A = A * (B * A) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', Matrix.mul_assoc, ih]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [pow_succ, ← Matrix.mul_assoc, moveFactor, Matrix.trace_mul_cycle, ← pow_succ']

/-- The two reductions of any bipartite vector have equal traces of every positive power. -/
theorem bipartite_trace_pow_symm
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) {k : ℕ} (hk : 0 < k) :
    (Quantum.reducedLeft ψ ^ k).trace = (reducedRight ψ ^ k).trace := by
  have hpow : ∀ n : ℕ, ((Quantum.coefficients ψ)ᴴ * Quantum.coefficients ψ)ᵀ ^ n =
      (((Quantum.coefficients ψ)ᴴ * Quantum.coefficients ψ) ^ n)ᵀ := by
    intro n
    induction n with
    | zero => exact Matrix.transpose_one.symm
    | succ n ih => rw [pow_succ, pow_succ', ih, ← Matrix.transpose_mul]
  rw [reducedRight_eq_quantum, Quantum.reducedRight_eq_conjTranspose_mul_self_transpose,
    hpow, Matrix.trace_transpose]
  exact trace_mul_pow_comm_of_ne_zero (Quantum.coefficients ψ) (Quantum.coefficients ψ)ᴴ hk.ne'

-- At exponent zero, the traces count the respective subsystem dimensions.
example (ψ : (Fin 2 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) :
    (Quantum.reducedLeft ψ ^ 0).trace ≠ (reducedRight ψ ^ 0).trace := by
  norm_num [Matrix.trace_one]

/-- Exact bipartite purity symmetry: `γ(ρ_A) = γ(ρ_B)` for every bipartite vector `ψ`. -/
theorem bipartite_purity_symm
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    purity (Quantum.reducedLeft ψ) = purity (reducedRight ψ) := by
  have hL : (Quantum.reducedLeft ψ).IsHermitian :=
    (posSemidef_self_mul_conjTranspose (Quantum.coefficients ψ)).isHermitian
  have hR : (reducedRight ψ).IsHermitian :=
    (reducedRight_posSemidef ψ).isHermitian
  rw [purity_of_isHermitian hL, purity_of_isHermitian hR]
  simpa only [pow_two] using congrArg Complex.re (bipartite_trace_pow_symm ψ (k := 2) (by decide))

/-- Exact bipartite Rényi-2 symmetry: `S₂(ρ_A) = S₂(ρ_B)` for every bipartite vector `ψ`. -/
theorem bipartite_renyiTwo_symm
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    renyiTwo (Quantum.reducedLeft ψ) = renyiTwo (reducedRight ψ) := by
  unfold renyiTwo
  rw [bipartite_purity_symm]

/-- Universal cut-dimension bound on Schmidt rank: `schmidtRank ψ ≤ min |a| |b|`. -/
theorem schmidtRank_le_min_card
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    Quantum.schmidtRank ψ ≤ min (Fintype.card a) (Fintype.card b) :=
  le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _)

/-- For a normalized bipartite vector `ψ`, `S₂(reducedRight ψ) = 0` iff `ψ` is a product state. -/
theorem bipartite_renyiTwo_eq_zero_iff_product
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)}
    (unit : (∑ i : a, ∑ j : b, (Complex.normSq (Quantum.coefficients ψ i j) : ℂ)) = 1) :
    renyiTwo (reducedRight ψ) = 0 ↔ Quantum.IsProduct ψ := by
  obtain ⟨hposL, htrL, _⟩ := Quantum.reduced_pure_iff_product unit
  rw [← bipartite_renyiTwo_symm, renyiTwo_eq_zero_iff_idempotent hposL htrL]
  exact Quantum.reduced_projector_iff_product unit

/-- **Universal Page-triangle bound:** for every normalized bipartite pure state `ψ` on `a ⊗ b`,
`0 ≤ S₂(ρ_B)`, `S₂(ρ_B) = S₂(ρ_A)`, and `S₂(ρ_B) ≤ min(ln |a|, ln |b|)` (Page 1993). -/
theorem bipartite_renyiTwo_page_bound
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)}
    (unit : (∑ i : a, ∑ j : b, (Complex.normSq (Quantum.coefficients ψ i j) : ℂ)) = 1) :
    0 ≤ renyiTwo (reducedRight ψ) ∧
      renyiTwo (reducedRight ψ) = renyiTwo (Quantum.reducedLeft ψ) ∧
      renyiTwo (reducedRight ψ) ≤
        min (Real.log (Fintype.card a : ℝ)) (Real.log (Fintype.card b : ℝ)) := by
  obtain ⟨hposL, htrL, _⟩ := Quantum.reduced_pure_iff_product unit
  have hposR : (reducedRight ψ).PosSemidef := reducedRight_posSemidef ψ
  have htrR : (reducedRight ψ).trace = 1 := (reducedRight_trace ψ).trans unit
  have hsymm : renyiTwo (reducedRight ψ) = renyiTwo (Quantum.reducedLeft ψ) :=
    (bipartite_renyiTwo_symm ψ).symm
  refine ⟨renyiTwo_nonneg hposR htrR, hsymm, le_min ?_ (renyiTwo_le_log_card hposR htrR)⟩
  rw [hsymm]
  exact renyiTwo_le_log_card hposL htrL

/-- Register of `m` computational-basis qubits (`Fin m → Bool`, Hilbert dimension `2^m`). -/
abbrev QubitReg (m : ℕ) : Type := Collapse.Cube m

theorem qubitReg_eq_cube (m : ℕ) : QubitReg m = Collapse.Cube m := rfl

#print axioms qubitReg_eq_cube

/-- Cardinality of an `m`-qubit computational basis is `2^m`. -/
theorem card_qubitReg (m : ℕ) : Fintype.card (QubitReg m) = 2 ^ m := by
  simp [QubitReg, Collapse.Cube]

/-- Coercion equivalence between `((min k (N - k) : ℕ) : ℝ)` and `min (k : ℝ) ((N : ℝ) - (k : ℝ))`
for every step `k : Fin (N + 1)`. -/
private lemma cast_page_min {N : ℕ} (k : Fin (N + 1)) :
    ((min k.val (N - k.val) : ℕ) : ℝ) = (min k.val (N - k.val) : ℝ) := by
  rw [Nat.cast_min, Nat.cast_sub (Nat.lt_succ_iff.mp k.isLt)]

/-- Discrete `N`-qubit unitary evaporation schedule (Page 1993, Phys. Rev. Lett. 71:3743):
at emission step `k ∈ {0, …, N}`, `N - k` qubits remain in the interior register while `k`
qubits have been emitted into the exterior radiation register, and unitary evolution of an
initially pure state maintains a normalized pure bipartite joint state at every step. -/
structure UnitaryEvaporationSchedule (N : ℕ) where
  /-- Pure bipartite joint state on `(N - k)` interior qubits and `k` radiation qubits at step
  `k : Fin (N + 1)` (Page 1993). -/
  state : ∀ k : Fin (N + 1), (QubitReg (N - k.val) → ℂ) ⊗[ℂ] (QubitReg k.val → ℂ)
  /-- Global pure-state normalization across the interior–radiation cut at each step `k`
  (unitarity hypothesis of Page 1993). -/
  normalized : ∀ k : Fin (N + 1),
    (∑ i : QubitReg (N - k.val), ∑ j : QubitReg k.val,
      (Complex.normSq (Quantum.coefficients (state k) i j) : ℂ)) = 1

/-- Universal Page-curve upper envelope `min(k, N - k) ln 2` at step `k` of `N`-qubit
evaporation (Page 1993). -/
def pageCurveUpperBound (N k : ℕ) : ℝ :=
  ((min k (N - k) : ℕ) : ℝ) * Real.log 2

/-- Naive thermal Hawking entropy curve `k ln 2` growing linearly with emitted qubit count `k`
(Hawking 1975, 1976; Page 1993). -/
def hawkingThermalCurve (k : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2

/-- Along any `UnitaryEvaporationSchedule N`, the radiation Rényi-2 entropy at step `k` is
bounded above by the triangular Page curve `min(k, N - k) ln 2`. -/
theorem evaporation_renyiTwo_le_pageCurve {N : ℕ}
    (S : UnitaryEvaporationSchedule N) (k : Fin (N + 1)) :
    renyiTwo (reducedRight (S.state k)) ≤ (min k.val (N - k.val) : ℝ) * Real.log 2 := by
  rw [← cast_page_min k]
  have hbound := (bipartite_renyiTwo_page_bound (S.normalized k)).2.2
  rw [card_qubitReg, card_qubitReg] at hbound
  have hlog : ∀ m : ℕ, Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
    intro m
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog, hlog, min_comm] at hbound
  have hlog2_nonneg : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  have hmin : min ((k.val : ℝ) * Real.log 2) (((N - k.val : ℕ) : ℝ) * Real.log 2) =
      ((min k.val (N - k.val) : ℕ) : ℝ) * Real.log 2 := by
    rw [← min_mul_of_nonneg _ _ hlog2_nonneg, Nat.cast_min]
  exact hbound.trans_eq hmin

/-- At step `k = 0` (prior to radiation emission), the joint state factors as a product and the
radiation Rényi-2 entropy vanishes (`S₂ = 0`). -/
theorem evaporation_start_pure {N : ℕ} (S : UnitaryEvaporationSchedule N) :
    let k₀ : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
    Quantum.IsProduct (S.state k₀) ∧ renyiTwo (reducedRight (S.state k₀)) = 0 := by
  intro k₀
  have hnn := (bipartite_renyiTwo_page_bound (S.normalized k₀)).1
  have hle := evaporation_renyiTwo_le_pageCurve S k₀
  rw [← cast_page_min k₀] at hle
  have hmin0 : ((min k₀.val (N - k₀.val) : ℕ) : ℝ) * Real.log 2 = 0 := by
    simp [k₀]
  rw [hmin0] at hle
  have hz : renyiTwo (reducedRight (S.state k₀)) = 0 := le_antisymm hle hnn
  exact ⟨(bipartite_renyiTwo_eq_zero_iff_product (S.normalized k₀)).mp hz, hz⟩

/-- At step `k = N` (complete evaporation), unitarity forces the joint state to factor as a
product and returns the radiation Rényi-2 entropy to `0`. -/
theorem evaporation_end_pure {N : ℕ} (S : UnitaryEvaporationSchedule N) :
    let kN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    Quantum.IsProduct (S.state kN) ∧ renyiTwo (reducedRight (S.state kN)) = 0 := by
  intro kN
  have hnn := (bipartite_renyiTwo_page_bound (S.normalized kN)).1
  have hle := evaporation_renyiTwo_le_pageCurve S kN
  rw [← cast_page_min kN] at hle
  have hminN : ((min kN.val (N - kN.val) : ℕ) : ℝ) * Real.log 2 = 0 := by
    simp [kN]
  rw [hminN] at hle
  have hz : renyiTwo (reducedRight (S.state kN)) = 0 := le_antisymm hle hnn
  exact ⟨(bipartite_renyiTwo_eq_zero_iff_product (S.normalized kN)).mp hz, hz⟩

/-- Strictly past the Page time (`N < 2 k`), the radiation Rényi-2 entropy of every unitary
evaporation schedule lies strictly below the naive Hawking thermal curve `k ln 2`. -/
theorem evaporation_strict_subthermal_after_page {N : ℕ}
    (S : UnitaryEvaporationSchedule N) (k : Fin (N + 1)) (hpage : N < 2 * k.val) :
    renyiTwo (reducedRight (S.state k)) < (k.val : ℝ) * Real.log 2 := by
  have hle := evaporation_renyiTwo_le_pageCurve S k
  rw [← cast_page_min k] at hle
  have hk_le : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
  have hmin_lt : (min k.val (N - k.val) : ℕ) < k.val := by omega
  have hmul_lt : ((min k.val (N - k.val) : ℕ) : ℝ) * Real.log 2 < (k.val : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmin_lt) (Real.log_pos one_lt_two)
  exact hle.trans_lt hmul_lt

/-- Pad an `r`-qubit computational basis configuration with `false` on idle qubits `i ≥ r`. -/
def embedQubitPrefix {r m : ℕ} (_hr : r ≤ m) (z : QubitReg r) : QubitReg m :=
  fun i => if h : i.val < r then z ⟨i.val, h⟩ else false

/-- Prefix padding of qubit configurations is injective whenever `r ≤ m`. -/
theorem embedQubitPrefix_injective {r m : ℕ} (hr : r ≤ m) :
    Function.Injective (embedQubitPrefix hr) := by
  intro z₁ z₂ heq
  funext s
  have hi : s.val < m := Nat.lt_of_lt_of_le s.isLt hr
  have hs := congrFun heq ⟨s.val, hi⟩
  simpa [embedQubitPrefix, s.isLt] using hs

/-- Coefficient matrix of `r = min(k, N - k)` maximally entangled Bell pairs shared between
the interior `(N - k)`-qubit register and the `k`-qubit radiation register, with idle qubits
fixed to `false`. -/
def bellEvaporationMatrix (N : ℕ) (k : Fin (N + 1)) :
    Matrix (QubitReg (N - k.val)) (QubitReg k.val) ℂ :=
  let r := min k.val (N - k.val)
  let c : ℂ := (((Real.sqrt ((2 : ℝ) ^ r))⁻¹ : ℝ) : ℂ)
  ∑ z : QubitReg r,
    c • Matrix.single
      (embedQubitPrefix (Nat.min_le_right k.val (N - k.val)) z)
      (embedQubitPrefix (Nat.min_le_left k.val (N - k.val)) z) 1

/-- Right Gram matrix `(bellEvaporationMatrix N k)ᴴ * bellEvaporationMatrix N k`: diagonal
projection of rank `2^r` scaled by `2^(-r)`, where `r = min(k, N - k)`. -/
theorem bellEvaporationMatrix_gram (N : ℕ) (k : Fin (N + 1)) :
    let r := min k.val (N - k.val)
    let g := embedQubitPrefix (Nat.min_le_left k.val (N - k.val))
    (bellEvaporationMatrix N k)ᴴ * bellEvaporationMatrix N k =
      ∑ z : QubitReg r, ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) • Matrix.single (g z) (g z) 1 := by
  intro r g
  set f := embedQubitPrefix (Nat.min_le_right k.val (N - k.val))
  have hf_inj : Function.Injective f := embedQubitPrefix_injective _
  set c : ℝ := (Real.sqrt ((2 : ℝ) ^ r))⁻¹
  have hc_sq : ((c : ℂ) * (c : ℂ)) = ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hsq_real : c * c = ((2 : ℝ) ^ r)⁻¹ := by
      dsimp [c]
      rw [← mul_inv, Real.mul_self_sqrt hpow_pos.le]
    exact_mod_cast hsq_real
  change (∑ z₁ : QubitReg r, ((c : ℂ) • Matrix.single (f z₁) (g z₁) (1 : ℂ)))ᴴ *
      (∑ z₂ : QubitReg r, ((c : ℂ) • Matrix.single (f z₂) (g z₂) (1 : ℂ))) = _
  rw [conjTranspose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z₁ _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single z₁]
  · rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_single, star_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_single_same, mul_one, smul_smul, hc_sq]
  · intro z₂ _ hz₂
    have hf_ne : f z₁ ≠ f z₂ := fun h => hz₂.symm (hf_inj h)
    rw [conjTranspose_smul, conjTranspose_single, star_one, Matrix.smul_mul, Matrix.mul_smul]
    simp [hf_ne]
  · intro hz₁
    exact (hz₁ (Finset.mem_univ z₁)).elim

/-- Explicit `N`-qubit Bell-pair evaporation schedule witnessing exact saturation of the
Page curve at every emission step `k ∈ {0, …, N}`. -/
def bellEvaporationSchedule (N : ℕ) : UnitaryEvaporationSchedule N where
  state k := Quantum.coefficients.symm (bellEvaporationMatrix N k)
  normalized k := by
    rw [← reducedRight_trace, reducedRight_eq_quantum,
      Quantum.reducedRight_eq_conjTranspose_mul_self_transpose, Matrix.trace_transpose,
      LinearEquiv.apply_symm_apply, bellEvaporationMatrix_gram, trace_sum]
    have htr_sum :
        (∑ z : QubitReg (min k.val (N - k.val)),
          ((((((2 : ℝ) ^ (min k.val (N - k.val)))⁻¹ : ℝ) : ℂ) •
            Matrix.single (embedQubitPrefix (Nat.min_le_left k.val (N - k.val)) z)
              (embedQubitPrefix (Nat.min_le_left k.val (N - k.val)) z) (1 : ℂ))).trace) =
        ∑ _z : QubitReg (min k.val (N - k.val)),
          (((((2 : ℝ) ^ (min k.val (N - k.val)))⁻¹ : ℝ) : ℂ)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one]
    rw [htr_sum, Finset.sum_const, Finset.card_univ, card_qubitReg, nsmul_eq_mul]
    have hpow_ne : ((2 : ℝ) ^ (min k.val (N - k.val))) ≠ 0 := by positivity
    exact_mod_cast mul_inv_cancel₀ hpow_ne

/-- **Exact Page-curve saturation:** `bellEvaporationSchedule N` achieves
`S₂(ρ_R(k)) = min(k, N - k) ln 2` identically at every emission step `k : Fin (N + 1)`. -/
theorem bellEvaporation_saturates_pageCurve (N : ℕ) (k : Fin (N + 1)) :
    renyiTwo (reducedRight ((bellEvaporationSchedule N).state k)) =
      (min k.val (N - k.val) : ℝ) * Real.log 2 := by
  rw [← cast_page_min k]
  set r := min k.val (N - k.val)
  set g := embedQubitPrefix (Nat.min_le_left k.val (N - k.val))
  have hg_inj : Function.Injective g := embedQubitPrefix_injective _
  have hρ : reducedRight ((bellEvaporationSchedule N).state k) =
      ∑ z : QubitReg r, ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) • Matrix.single (g z) (g z) 1 := by
    rw [reducedRight_eq_quantum, Quantum.reducedRight_eq_conjTranspose_mul_self_transpose]
    dsimp only [bellEvaporationSchedule]
    rw [LinearEquiv.apply_symm_apply, bellEvaporationMatrix_gram]
    simp [Matrix.transpose_sum, Matrix.transpose_single]
    rfl
  have hH : (reducedRight ((bellEvaporationSchedule N).state k)).IsHermitian :=
    (reducedRight_posSemidef _).isHermitian
  have hpurity : purity (reducedRight ((bellEvaporationSchedule N).state k)) =
      ((2 : ℝ) ^ r)⁻¹ := by
    rw [purity_of_isHermitian hH, hρ, Finset.sum_mul]
    have hsq_sum :
        (∑ z₁ : QubitReg r,
          ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) • Matrix.single (g z₁) (g z₁) (1 : ℂ) *
            ∑ z₂ : QubitReg r,
              ((((2 : ℝ) ^ r)⁻¹ : ℝ) : ℂ) • Matrix.single (g z₂) (g z₂) (1 : ℂ)) =
        ∑ z₁ : QubitReg r,
          ((((((2 : ℝ) ^ r)⁻¹) ^ 2 : ℝ) : ℂ) • Matrix.single (g z₁) (g z₁) (1 : ℂ)) := by
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single z₁]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.single_mul_single_same, mul_one,
          smul_smul]
        congr 1
        push_cast
        ring
      · intro z₂ _ hz₂
        have hg_ne : g z₁ ≠ g z₂ := fun h => hz₂.symm (hg_inj h)
        rw [Matrix.smul_mul, Matrix.mul_smul]
        simp [hg_ne]
      · intro hz₁
        exact (hz₁ (Finset.mem_univ z₁)).elim
    rw [hsq_sum, trace_sum]
    have htr_term : ∀ z : QubitReg r,
        (((((((2 : ℝ) ^ r)⁻¹) ^ 2 : ℝ) : ℂ) •
          Matrix.single (g z) (g z) (1 : ℂ))).trace =
          ((((((2 : ℝ) ^ r)⁻¹) ^ 2 : ℝ) : ℂ)) := by
      intro z
      rw [Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one]
    simp_rw [htr_term]
    rw [Finset.sum_const, Finset.card_univ, card_qubitReg, nsmul_eq_mul]
    have hpow_ne : ((2 : ℝ) ^ r) ≠ 0 := by positivity
    have hval : ((2 ^ r : ℕ) : ℝ) * (((2 : ℝ) ^ r)⁻¹) ^ 2 = ((2 : ℝ) ^ r)⁻¹ := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      field_simp [hpow_ne]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, hval]
  unfold renyiTwo
  rw [hpurity, Real.log_inv, neg_neg, Real.log_pow]

/-- Before the Page midpoint (`2 k₂ ≤ N`), `bellEvaporationSchedule N` exhibits strictly
rising radiation entropy (`k₁ < k₂ → S₂(k₁) < S₂(k₂)`). -/
theorem bellEvaporation_strict_rise {N : ℕ} {k₁ k₂ : Fin (N + 1)}
    (hlt : k₁.val < k₂.val) (hpre : 2 * k₂.val ≤ N) :
    renyiTwo (reducedRight ((bellEvaporationSchedule N).state k₁)) <
      renyiTwo (reducedRight ((bellEvaporationSchedule N).state k₂)) := by
  rw [bellEvaporation_saturates_pageCurve, bellEvaporation_saturates_pageCurve,
    ← cast_page_min k₁, ← cast_page_min k₂]
  have hmin1 : min k₁.val (N - k₁.val) = k₁.val := by omega
  have hmin2 : min k₂.val (N - k₂.val) = k₂.val := by omega
  rw [hmin1, hmin2]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (Real.log_pos one_lt_two)

/-- After the Page midpoint (`N ≤ 2 k₁`), `bellEvaporationSchedule N` exhibits strictly
falling radiation entropy (`k₁ < k₂ → S₂(k₂) < S₂(k₁)`), purifying back to `0` at `k = N`. -/
theorem bellEvaporation_strict_fall {N : ℕ} {k₁ k₂ : Fin (N + 1)}
    (hpost : N ≤ 2 * k₁.val) (hlt : k₁.val < k₂.val) :
    renyiTwo (reducedRight ((bellEvaporationSchedule N).state k₂)) <
      renyiTwo (reducedRight ((bellEvaporationSchedule N).state k₁)) := by
  rw [bellEvaporation_saturates_pageCurve, bellEvaporation_saturates_pageCurve,
    ← cast_page_min k₁, ← cast_page_min k₂]
  have hk₂_le : k₂.val ≤ N := Nat.lt_succ_iff.mp k₂.isLt
  have hmin1 : min k₁.val (N - k₁.val) = N - k₁.val := by omega
  have hmin2 : min k₂.val (N - k₂.val) = N - k₂.val := by omega
  rw [hmin1, hmin2]
  have hsub_lt : N - k₂.val < N - k₁.val := by omega
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hsub_lt) (Real.log_pos one_lt_two)

/-- Coordinate vector `a × b → ℂ` of a bipartite tensor `ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)` in the
standard product basis. -/
def bipartiteVec {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) : a × b → ℂ :=
  fun p => Quantum.coefficients ψ p.1 p.2

/-- Joint pure-state density matrix `|ψ⟩⟨ψ|` on `a × b` associated with a bipartite state `ψ`. -/
def jointPureDensity {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) : Matrix (a × b) (a × b) ℂ :=
  delta% Quantum.pureDensity ψ

/-- `PageCurve.jointPureDensity` coincides definitionally with `Quantum.pureDensity`. -/
theorem jointPureDensity_eq_quantum {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    jointPureDensity ψ = Quantum.pureDensity ψ := rfl

/-- Every normalized bipartite state `ψ` induces a pure rank-one projection `jointPureDensity ψ`
on `a × b` with `PosSemidef`, `trace = 1`, `purity = 1`, and `renyiTwo = 0`. -/
theorem jointPureDensity_pure
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)}
    (unit : (∑ i : a, ∑ j : b, (Complex.normSq (Quantum.coefficients ψ i j) : ℂ)) = 1) :
    (jointPureDensity ψ).PosSemidef ∧
      (jointPureDensity ψ).trace = 1 ∧
      jointPureDensity ψ * jointPureDensity ψ = jointPureDensity ψ ∧
      purity (jointPureDensity ψ) = 1 ∧
      renyiTwo (jointPureDensity ψ) = 0 := by
  let v := bipartiteVec ψ
  have hdot : v ⬝ᵥ star v = 1 := by
    change (∑ p : a × b, v p * star (v p)) = 1
    rw [Fintype.sum_prod_type]
    simpa [v, bipartiteVec, Complex.mul_conj] using unit
  have hdot' : star v ⬝ᵥ v = 1 := by
    rw [dotProduct_comm, hdot]
  have hpos : (jointPureDensity ψ).PosSemidef := posSemidef_vecMulVec_self_star v
  have htr : (jointPureDensity ψ).trace = 1 :=
    (trace_vecMulVec v (star v)).trans hdot
  have hidem : jointPureDensity ψ * jointPureDensity ψ = jointPureDensity ψ := by
    change vecMulVec v (star v) * vecMulVec v (star v) = vecMulVec v (star v)
    rw [vecMulVec_mul_vecMulVec, hdot', one_smul]
  have hp : purity (jointPureDensity ψ) = 1 :=
    (purity_eq_one_iff_idempotent hpos htr).mpr hidem
  have hr : renyiTwo (jointPureDensity ψ) = 0 :=
    (renyiTwo_eq_zero_iff_idempotent hpos htr).mpr hidem
  exact ⟨hpos, htr, hidem, hp, hr⟩

/-- Pair-entangled `2m`-qubit radiation state `ψ_rad` modelling `m` early Hawking qubits
maximally entangled with `m` late Hawking qubits (`C = 2^(-m/2) • I`, Page 1993). -/
def pairedRadiationState (m : ℕ) : (QubitReg m → ℂ) ⊗[ℂ] (QubitReg m → ℂ) :=
  Quantum.coefficients.symm
    (((((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ)) • (1 : Matrix (QubitReg m) (QubitReg m) ℂ))

/-- **Coexistence of local thermal cuts with global purity (`early_late_radiation_coexists_with_purity`):**
for any `m ≥ 1`, the `2m`-qubit state `pairedRadiationState m` satisfies simultaneously:
1. Its global `2m`-qubit state `jointPureDensity (pairedRadiationState m)` is pure
   (`purity = 1`, `renyiTwo = 0`),
2. Its early-radiation marginal `Quantum.reducedLeft (pairedRadiationState m)` is the maximally
   mixed state `(2^m)⁻¹ • 1` with maximum entropy `m ln 2 > 0`, and
3. Its late-radiation marginal `reducedRight (pairedRadiationState m)` is the maximally mixed
   state `(2^m)⁻¹ • 1` with maximum entropy `m ln 2 > 0`. -/
theorem early_late_radiation_coexists_with_purity {m : ℕ} (hm : 1 ≤ m) :
    let ψ := pairedRadiationState m
    let ρ_mix : Matrix (QubitReg m) (QubitReg m) ℂ :=
      (((2 ^ m : ℕ) : ℂ)⁻¹) • (1 : Matrix (QubitReg m) (QubitReg m) ℂ)
    (jointPureDensity ψ).PosSemidef ∧
      (jointPureDensity ψ).trace = 1 ∧
      purity (jointPureDensity ψ) = 1 ∧
      renyiTwo (jointPureDensity ψ) = 0 ∧
      Quantum.reducedLeft ψ = ρ_mix ∧
      reducedRight ψ = ρ_mix ∧
      renyiTwo (Quantum.reducedLeft ψ) = (m : ℝ) * Real.log 2 ∧
      renyiTwo (reducedRight ψ) = (m : ℝ) * Real.log 2 ∧
      0 < renyiTwo (reducedRight ψ) := by
  intro ψ ρ_mix
  set c : ℝ := (Real.sqrt ((2 : ℝ) ^ m))⁻¹
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hc_sq : c * c = ((2 : ℝ) ^ m)⁻¹ := by
    dsimp [c]
    rw [← mul_inv, Real.mul_self_sqrt hpow_pos.le]
  have hcoeff : Quantum.coefficients ψ =
      ((c : ℂ) • (1 : Matrix (QubitReg m) (QubitReg m) ℂ)) := by
    dsimp only [ψ, pairedRadiationState]
    exact LinearEquiv.apply_symm_apply _ _
  have hsc : ((c * c : ℝ) : ℂ) = (((2 ^ m : ℕ) : ℂ)⁻¹) := by
    rw [hc_sq]
    push_cast
    rfl
  have hsmul_eq : (((c * c : ℝ) : ℂ) • (1 : Matrix (QubitReg m) (QubitReg m) ℂ)) = ρ_mix := by
    dsimp only [ρ_mix]
    rw [hsc]
  have hleft : Quantum.reducedLeft ψ = ρ_mix := by
    unfold Quantum.reducedLeft
    rw [hcoeff, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, hsmul_eq]
  have hright : reducedRight ψ = ρ_mix := by
    rw [reducedRight_eq_quantum, Quantum.reducedRight_eq_conjTranspose_mul_self_transpose,
      hcoeff, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      ← Complex.ofReal_mul, hsmul_eq]
    simp [ρ_mix, Matrix.transpose_smul, Matrix.transpose_one]
  have hmix_props := maximallyMixed_properties (QubitReg m)
  rw [card_qubitReg] at hmix_props
  obtain ⟨_, htr_mix, _, hrenyi_mix⟩ := hmix_props
  have hlog_pow : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog_pow] at hrenyi_mix
  have hunit : (∑ i : QubitReg m, ∑ j : QubitReg m,
      (Complex.normSq (Quantum.coefficients ψ i j) : ℂ)) = 1 := by
    rw [← reducedRight_trace, hright]
    exact htr_mix
  obtain ⟨hposJ, htrJ, _, hpJ, hrJ⟩ := jointPureDensity_pure hunit
  have hm_pos : 0 < (m : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr hm) (Real.log_pos one_lt_two)
  refine ⟨hposJ, htrJ, hpJ, hrJ, hleft, hright, ?_, ?_, ?_⟩
  · rw [hleft]; exact hrenyi_mix
  · rw [hright]; exact hrenyi_mix
  · rw [hright, hrenyi_mix]; exact hm_pos

/-! ### Part PC3: Exact Swap Trick and Lubkin–Page Two-Design Average Purity Theorem -/

/-- Partial swap operator `S_A` on the two-copy space `(a × b) × (a × b)`, exchanging the left
factor `a` between the two copies while leaving `b` in place (Lubkin 1978; Page 1993). -/
def swapLeft {a b : Type} [DecidableEq a] [DecidableEq b] :
    Matrix ((a × b) × (a × b)) ((a × b) × (a × b)) ℂ :=
  Matrix.of fun p q =>
    if q.1.1 = p.2.1 ∧ q.1.2 = p.1.2 ∧ q.2.1 = p.1.1 ∧ q.2.2 = p.2.2 then 1 else 0

/-- Full two-copy swap operator `S_AB` on `(a × b) × (a × b)`, exchanging both factors between
the two copies. -/
def swapBoth {a b : Type} [DecidableEq a] [DecidableEq b] :
    Matrix ((a × b) × (a × b)) ((a × b) × (a × b)) ℂ :=
  Matrix.of fun p q =>
    if q.1 = p.2 ∧ q.2 = p.1 then 1 else 0

/-- Two-copy tensor power `|ψ⟩⟨ψ| ⊗ₖ |ψ⟩⟨ψ|` of a bipartite state `ψ` on `(a × b) × (a × b)`. -/
def twoCopyDensity {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    Matrix ((a × b) × (a × b)) ((a × b) × (a × b)) ℂ :=
  jointPureDensity ψ ⊗ₖ jointPureDensity ψ

/-- Action of `swapLeft` on the left of any matrix: permutes rows by `((i₁,j₁),(i₂,j₂)) ↦ ((i₂,j₁),(i₁,j₂))`. -/
private lemma swapLeft_mul_apply {a b c : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b]
    (M : Matrix ((a × b) × (a × b)) c ℂ) (p : (a × b) × (a × b)) (r : c) :
    (swapLeft (a := a) (b := b) * M) p r = M ((p.2.1, p.1.2), (p.1.1, p.2.2)) r := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((p.2.1, p.1.2), (p.1.1, p.2.2))]
  · simp [swapLeft]
  · intro q _ hq
    have hnot : ¬ (q.1.1 = p.2.1 ∧ q.1.2 = p.1.2 ∧ q.2.1 = p.1.1 ∧ q.2.2 = p.2.2) := by
      rintro ⟨h1, h2, h3, h4⟩
      apply hq
      rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩
      simp_all
    simp [swapLeft, hnot]
  · intro hp
    exact (hp (Finset.mem_univ _)).elim

/-- Exact complex two-copy swap identity: `Tr(S_A (|ψ⟩⟨ψ| ⊗ₖ |ψ⟩⟨ψ|)) = Tr(ρ_B²)`. -/
theorem swapLeft_twoCopy_trace_eq
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (swapLeft * twoCopyDensity ψ).trace = (reducedRight ψ * reducedRight ψ).trace := by
  let C := Quantum.coefficients ψ
  have htr_step : (swapLeft * twoCopyDensity ψ).trace =
      ∑ p : (a × b) × (a × b), twoCopyDensity ψ ((p.2.1, p.1.2), (p.1.1, p.2.2)) p := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun p _ => swapLeft_mul_apply (twoCopyDensity ψ) p p
  have hlhs' : (swapLeft * twoCopyDensity ψ).trace =
      ∑ i₁ : a, ∑ j₁ : b, ∑ i₂ : a, ∑ j₂ : b,
        (C i₂ j₁ * star (C i₁ j₁)) * (C i₁ j₂ * star (C i₂ j₂)) := by
    rw [htr_step, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rfl
  have hrhs : (reducedRight ψ * reducedRight ψ).trace =
      ∑ j₁ : b, ∑ j₂ : b, ∑ i₁ : a, ∑ i₂ : a,
        (star (C i₁ j₁) * C i₁ j₂) * (star (C i₂ j₂) * C i₂ j₁) := by
    rw [reducedRight_eq_quantum, Quantum.reducedRight_eq_conjTranspose_mul_self_transpose,
      ← Matrix.transpose_mul, Matrix.trace_transpose]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, C]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.mul_sum]
  rw [hlhs', hrhs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  calc
    (∑ i₁ : a, ∑ i₂ : a, ∑ j₂ : b,
        (C i₂ j₁ * star (C i₁ j₁)) * (C i₁ j₂ * star (C i₂ j₂)))
      = ∑ i₁ : a, ∑ j₂ : b, ∑ i₂ : a,
          (C i₂ j₁ * star (C i₁ j₁)) * (C i₁ j₂ * star (C i₂ j₂)) :=
        Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
    _ = ∑ j₂ : b, ∑ i₁ : a, ∑ i₂ : a,
          (C i₂ j₁ * star (C i₁ j₁)) * (C i₁ j₂ * star (C i₂ j₂)) :=
        Finset.sum_comm
    _ = ∑ j₂ : b, ∑ i₁ : a, ∑ i₂ : a,
          (star (C i₁ j₁) * C i₁ j₂) * (star (C i₂ j₂) * C i₂ j₁) := by
        refine Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun i₁ _ =>
            Finset.sum_congr rfl fun i₂ _ => ?_
        ring

/-- **Exact Swap Trick (`swapLeft_twoCopy_trace_eq_purity`):** for every bipartite vector `ψ`,
`Re Tr(S_A (|ψ⟩⟨ψ| ⊗ₖ |ψ⟩⟨ψ|)) = purity (reducedRight ψ)`. -/
theorem swapLeft_twoCopy_trace_eq_purity
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    (swapLeft * twoCopyDensity ψ).trace.re = purity (reducedRight ψ) := by
  rw [swapLeft_twoCopy_trace_eq, purity_of_isHermitian (reducedRight_posSemidef ψ).isHermitian]

/-- Normalized two-copy symmetric-subspace projector `(d (d + 1))⁻¹ • (I + S_AB)` representing
the Haar / complex projective 2-design second moment on `(a × b)` with `d = |a| |b|`
(Lubkin 1978, J. Math. Phys. 19:1028; Page 1993; Dankert et al. 2009). -/
def haarTwoMoment (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Matrix ((a × b) × (a × b)) ((a × b) × (a × b)) ℂ :=
  (((Fintype.card a * Fintype.card b) * (Fintype.card a * Fintype.card b + 1) : ℕ) : ℂ)⁻¹ •
    ((1 : Matrix ((a × b) × (a × b)) ((a × b) × (a × b)) ℂ) + swapBoth)

/-- Trace of the full two-copy swap `swapBoth` equals `|a| |b|`. -/
theorem trace_swapBoth (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    (swapBoth (a := a) (b := b)).trace = ((Fintype.card a * Fintype.card b : ℕ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, swapBoth, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  have hrow : ∀ u : a × b,
      (∑ v : a × b, if u = v ∧ v = u then (1 : ℂ) else 0) = 1 := by
    intro u
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu
      simp [hvu.symm]
    · intro hu
      exact (hu (Finset.mem_univ u)).elim
  simp_rw [hrow]
  simp

/-- Trace of the partial swap `swapLeft` equals `|a| |b|²`. -/
theorem trace_swapLeft (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    (swapLeft (a := a) (b := b)).trace =
      ((Fintype.card a * (Fintype.card b * Fintype.card b) : ℕ) : ℂ) := by
  rw [← Matrix.mul_one (swapLeft (a := a) (b := b))]
  have htr : (swapLeft (a := a) (b := b) * 1).trace =
      ∑ p : (a × b) × (a × b),
        (1 : Matrix ((a × b) × (a × b)) ((a × b) × (a × b)) ℂ)
          ((p.2.1, p.1.2), (p.1.1, p.2.2)) p := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun p _ => swapLeft_mul_apply 1 p p
  rw [htr, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.one_apply]
  have hinner : ∀ (i₁ : a) (j₁ : b),
      (∑ i₂ : a, ∑ j₂ : b,
        if ((i₂, j₁), (i₁, j₂)) = ((i₁, j₁), (i₂, j₂)) then (1 : ℂ) else 0) =
      (Fintype.card b : ℂ) := by
    intro i₁ j₁
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro i₂ _ hi₂
      refine Finset.sum_eq_zero fun j₂ _ => ?_
      simp [hi₂]
    · intro hi₁
      exact (hi₁ (Finset.mem_univ i₁)).elim
  simp_rw [hinner]
  simp

/-- Trace of `swapLeft * swapBoth` equals `|a|² |b|`. -/
theorem trace_swapLeft_mul_swapBoth
    (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    (swapLeft (a := a) (b := b) * swapBoth).trace =
      (((Fintype.card a * Fintype.card a) * Fintype.card b : ℕ) : ℂ) := by
  have htr : (swapLeft (a := a) (b := b) * swapBoth).trace =
      ∑ p : (a × b) × (a × b), swapBoth ((p.2.1, p.1.2), (p.1.1, p.2.2)) p := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_congr rfl fun p _ => swapLeft_mul_apply swapBoth p p
  rw [htr, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, swapBoth, Matrix.of_apply]
  have hinner : ∀ (i₁ : a) (j₁ : b) (i₂ : a),
      (∑ j₂ : b,
        if (i₁, j₁) = (i₁, j₂) ∧ (i₂, j₂) = (i₂, j₁) then (1 : ℂ) else 0) = 1 := by
    intro i₁ j₁ i₂
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro j₂ _ hj₂
      simp [hj₂.symm]
    · intro hj₁
      exact (hj₁ (Finset.mem_univ j₁)).elim
  simp_rw [hinner]
  simp [mul_comm, mul_left_comm]

/-- Normalization of the symmetric-subspace two-design moment: `(haarTwoMoment a b).trace = 1`
whenever `a` and `b` are nonempty. -/
theorem haarTwoMoment_trace (a b : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Nonempty b] :
    (haarTwoMoment a b).trace = 1 := by
  unfold haarTwoMoment
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, trace_swapBoth, smul_eq_mul]
  set dA : ℕ := Fintype.card a
  set dB : ℕ := Fintype.card b
  have hdA : 0 < dA := Fintype.card_pos
  have hdB : 0 < dB := Fintype.card_pos
  have hden_pos : 0 < (dA * dB) * (dA * dB + 1) := by positivity
  have hden_ne : (((dA * dB) * (dA * dB + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hden_pos.ne'
  have hcard : Fintype.card ((a × b) × (a × b)) = (dA * dB) * (dA * dB) := by
    simp [dA, dB]
  rw [hcard]
  have hnum : (((dA * dB) * (dA * dB) : ℕ) : ℂ) + ((dA * dB : ℕ) : ℂ) =
      (((dA * dB) * (dA * dB + 1) : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hnum, inv_mul_cancel₀ hden_ne]

/-- **Exact Lubkin–Page Average Purity Trace Identity (`lubkin_page_trace_identity`):**
for nonempty finite factors `a` and `b` of dimensions `d_A = |a|` and `d_B = |b|`,
`Tr(S_A · haarTwoMoment a b) = (d_A + d_B) / (d_A d_B + 1)` (Lubkin 1978, Eq. 17; Page 1993). -/
theorem lubkin_page_trace_identity (a b : Type) [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Nonempty b] :
    (swapLeft * haarTwoMoment a b).trace =
      ((Fintype.card a + Fintype.card b : ℕ) : ℂ) /
        ((Fintype.card a * Fintype.card b + 1 : ℕ) : ℂ) := by
  unfold haarTwoMoment
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add,
    trace_swapLeft, trace_swapLeft_mul_swapBoth, smul_eq_mul]
  set dA : ℕ := Fintype.card a
  set dB : ℕ := Fintype.card b
  have hdA : (dA : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdB : (dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hden : ((dA : ℂ) * (dB : ℂ) + 1) ≠ 0 := by
    exact_mod_cast (Nat.succ_pos (dA * dB)).ne'
  push_cast
  field_simp [hdA, hdB, hden]
  ring

/-- Finite ensemble of normalized pure bipartite states forming a state 2-design on `a ⊗ b`
(Lubkin 1978; Page 1993; Dankert, Cleve, Emerson & Livine 2009): its uniform average two-copy
density matrix equals `haarTwoMoment a b`. -/
structure TwoDesignEnsemble (a b : Type)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] where
  /-- Number of states in the finite 2-design ensemble. -/
  size : ℕ
  /-- Nonemptiness of the ensemble (`0 < size`). -/
  size_pos : 0 < size
  /-- Pure bipartite state indexed by `m : Fin size`. -/
  state : Fin size → (a → ℂ) ⊗[ℂ] (b → ℂ)
  /-- Every ensemble member is unit-normalized. -/
  normalized : ∀ m : Fin size,
    (∑ i : a, ∑ j : b, (Complex.normSq (Quantum.coefficients (state m) i j) : ℂ)) = 1
  /-- Complex projective 2-design hypothesis (Lubkin 1978; Page 1993; Dankert et al. 2009):
  uniform ensemble average of `|ψ_m⟩⟨ψ_m|^{⊗ 2}` equals the symmetric-subspace moment. -/
  two_design :
    (((size : ℂ)⁻¹) • ∑ m : Fin size, twoCopyDensity (state m)) = haarTwoMoment a b

/-- Ensemble-averaged subsystem-`b` purity `𝔼_m[γ(ρ_B(m))]`. -/
def expectedPurity {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : TwoDesignEnsemble a b) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ m : Fin E.size, purity (reducedRight (E.state m))

/-- Ensemble-averaged subsystem-`b` Rényi-2 entropy `𝔼_m[S₂(ρ_B(m))]`. -/
def expectedRenyiTwo {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : TwoDesignEnsemble a b) : ℝ :=
  (E.size : ℝ)⁻¹ * ∑ m : Fin E.size, renyiTwo (reducedRight (E.state m))

/-- **Lubkin–Page Expected Purity Theorem (`twoDesign_expected_purity`):**
for any `TwoDesignEnsemble a b`, the expected reduced purity equals
`(|a| + |b|) / (|a| |b| + 1)` identically (Lubkin 1978). -/
theorem twoDesign_expected_purity
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : TwoDesignEnsemble a b) :
    expectedPurity E =
      ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) := by
  let m₀ : Fin E.size := ⟨0, E.size_pos⟩
  have hna : Nonempty a := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hn := E.normalized m₀
    simp at hn
  have hnb : Nonempty b := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hn := E.normalized m₀
    simp at hn
  have hmul := congrArg (fun M => (swapLeft * M).trace.re) E.two_design
  have hlhs : (swapLeft * (((E.size : ℂ)⁻¹) • ∑ m : Fin E.size, twoCopyDensity (E.state m))).trace.re =
      expectedPurity E := by
    rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, trace_sum, smul_eq_mul]
    have hsum_eq : (∑ m : Fin E.size, (swapLeft * twoCopyDensity (E.state m)).trace) =
        ((∑ m : Fin E.size, purity (reducedRight (E.state m)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [swapLeft_twoCopy_trace_eq]
      nth_rw 1 [← (reducedRight_posSemidef (E.state m)).isHermitian.eq]
      exact trace_conjTranspose_mul_self_eq_purity (reducedRight (E.state m))
    rw [hsum_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    rfl
  have hrhs : (swapLeft * haarTwoMoment a b).trace.re =
      ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) := by
    rw [lubkin_page_trace_identity]
    have hcast : (((Fintype.card a + Fintype.card b : ℕ) : ℂ) /
        ((Fintype.card a * Fintype.card b + 1 : ℕ) : ℂ)) =
        ((((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
          ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  exact hlhs.symm.trans (hmul.trans hrhs)

/-- **Jensen Rényi-2 Lower Bound (`twoDesign_expected_renyiTwo_ge`):**
for any `TwoDesignEnsemble a b`,
`-ln((|a| + |b|) / (|a| |b| + 1)) ≤ expectedRenyiTwo E` (Page 1993). -/
theorem twoDesign_expected_renyiTwo_ge
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : TwoDesignEnsemble a b) :
    -Real.log (((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1)) ≤
      expectedRenyiTwo E := by
  let m₀ : Fin E.size := ⟨0, E.size_pos⟩
  have hna : Nonempty a := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hn := E.normalized m₀
    simp at hn
  have hnb : Nonempty b := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hn := E.normalized m₀
    simp at hn
  set μ : ℝ := ((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
    ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1)
  have hdA_pos : (0 : ℝ) < Fintype.card a := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_pos : (0 : ℝ) < Fintype.card b := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : 0 < μ := by
    dsimp [μ]
    positivity
  have hμ_eq : expectedPurity E = μ := twoDesign_expected_purity E
  have hsize_pos : (0 : ℝ) < E.size := Nat.cast_pos.mpr E.size_pos
  have hsize_ne : (E.size : ℝ) ≠ 0 := hsize_pos.ne'
  have hpt : ∀ m : Fin E.size,
      -Real.log μ - (purity (reducedRight (E.state m)) / μ - 1) ≤
        renyiTwo (reducedRight (E.state m)) := by
    intro m
    have hposR := reducedRight_posSemidef (E.state m)
    have htrR : (reducedRight (E.state m)).trace = 1 :=
      (reducedRight_trace (E.state m)).trans (E.normalized m)
    have hγ_pos : 0 < purity (reducedRight (E.state m)) :=
      purity_pos_of_density hposR htrR
    have hlog := Real.log_le_sub_one_of_pos (div_pos hγ_pos hμ_pos)
    rw [Real.log_div hγ_pos.ne' hμ_pos.ne'] at hlog
    unfold renyiTwo
    linarith
  have hsum_le : ∑ m : Fin E.size,
      (-Real.log μ - (purity (reducedRight (E.state m)) / μ - 1)) ≤
      ∑ m : Fin E.size, renyiTwo (reducedRight (E.state m)) :=
    Finset.sum_le_sum fun m _ => hpt m
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hsize_pos).le
  have hlhs_eval :
      (E.size : ℝ)⁻¹ * ∑ m : Fin E.size,
        (-Real.log μ - (purity (reducedRight (E.state m)) / μ - 1)) = -Real.log μ := by
    have hsum_pur : ∑ m : Fin E.size, purity (reducedRight (E.state m)) =
        (E.size : ℝ) * μ := by
      unfold expectedPurity at hμ_eq
      calc
        ∑ m : Fin E.size, purity (reducedRight (E.state m))
          = (E.size : ℝ) * ((E.size : ℝ)⁻¹ *
              ∑ m : Fin E.size, purity (reducedRight (E.state m))) := by
            field_simp [hsize_ne]
        _ = (E.size : ℝ) * μ := by rw [hμ_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.sum_div, hsum_pur, nsmul_eq_mul, nsmul_eq_mul]
    field_simp [hsize_ne, hμ_pos.ne']
    ring
  rw [hlhs_eval] at hmul_le
  exact hmul_le

/-- **Lubkin–Page Near-Maximal Entropy Bound (`lubkin_page_near_maximal_bound`):**
for any nonempty finite factors `a` and `b` of dimensions `d_A = |a|` and `d_B = |b|`,
`ln d_B - d_B / d_A ≤ -ln((d_A + d_B) / (d_A d_B + 1))` (Page 1993). When `d_B ≪ d_A`, the
typical Rényi-2 entropy of `b` is exponentially close to maximal thermality `ln d_B`. -/
theorem lubkin_page_near_maximal_bound
    (a b : Type) [Fintype a] [Nonempty a] [Fintype b] [Nonempty b] :
    Real.log (Fintype.card b : ℝ) - (Fintype.card b : ℝ) / (Fintype.card a : ℝ) ≤
      -Real.log (((Fintype.card a : ℝ) + (Fintype.card b : ℝ)) /
        ((Fintype.card a : ℝ) * (Fintype.card b : ℝ) + 1)) := by
  set dA : ℝ := (Fintype.card a : ℝ)
  set dB : ℝ := (Fintype.card b : ℝ)
  have hdA_pos : 0 < dA := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_pos : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  have hprod_pos : 0 < dA * dB := mul_pos hdA_pos hdB_pos
  have hsum_pos : 0 < dA + dB := add_pos hdA_pos hdB_pos
  have hdiv_le : (dA + dB) / (dA * dB + 1) ≤ (dA + dB) / (dA * dB) :=
    div_le_div_of_nonneg_left hsum_pos.le hprod_pos (by linarith)
  have hrew : (dA + dB) / (dA * dB) = dB⁻¹ * (1 + dB / dA) := by
    field_simp [hdA_pos.ne', hdB_pos.ne']
  have h1_pos : 0 < 1 + dB / dA := by positivity
  have hlog1 : Real.log ((dA + dB) / (dA * dB + 1)) ≤
      Real.log (dB⁻¹ * (1 + dB / dA)) :=
    Real.log_le_log (div_pos hsum_pos (by linarith)) (hdiv_le.trans_eq hrew)
  rw [Real.log_mul (inv_pos.mpr hdB_pos).ne' h1_pos.ne', Real.log_inv] at hlog1
  have hlog2 : Real.log (1 + dB / dA) ≤ dB / dA := by
    have h := Real.log_le_sub_one_of_pos h1_pos
    linarith
  linarith

/-- Corollary combining Jensen's inequality and the Lubkin–Page bound: for any
`TwoDesignEnsemble a b`, `ln |b| - |b| / |a| ≤ expectedRenyiTwo E`. -/
theorem twoDesign_expected_renyiTwo_near_maximal
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (E : TwoDesignEnsemble a b) :
    Real.log (Fintype.card b : ℝ) - (Fintype.card b : ℝ) / (Fintype.card a : ℝ) ≤
      expectedRenyiTwo E := by
  let m₀ : Fin E.size := ⟨0, E.size_pos⟩
  have hna : Nonempty a := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hn := E.normalized m₀
    simp at hn
  have hnb : Nonempty b := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hn := E.normalized m₀
    simp at hn
  exact (lubkin_page_near_maximal_bound a b).trans (twoDesign_expected_renyiTwo_ge E)

/-! ### Part PC4: Knill–Laflamme Quantum Code Shadows, `[[3, 1, 2]]` Qutrit Witness, and `bhBits` Bridge -/

-- Expand the canonical definition once so `simp only [partialTraceRight]` and
-- `simp only [partialTraceLeft]` still expose the matrix sums.
/-- Partial trace of a general mixed matrix on `A × B` over the right factor `B`, yielding a
marginal matrix on `A`. -/
def partialTraceRight {A B : Type*} [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  delta% Quantum.partialTraceRight ρ

/-- Tracing out `B` gives the canonical marginal on `A`. -/
theorem partialTraceRight_eq_quantum {A B : Type*} [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTraceRight ρ = Quantum.partialTraceRight ρ := rfl

/-- Partial trace of a general mixed matrix on `A × B` over the left factor `A`, yielding a
marginal matrix on `B`. -/
def partialTraceLeft {A B : Type*} [Fintype A]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  delta% Quantum.partialTraceLeft ρ

/-- Tracing out `A` gives the canonical marginal on `B`. -/
theorem partialTraceLeft_eq_quantum {A B : Type*} [Fintype A]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    partialTraceLeft ρ = Quantum.partialTraceLeft ρ := rfl

/-- `partialTraceRight` preserves the full matrix trace: `Tr_A(Tr_B ρ) = Tr(ρ)`. -/
theorem partialTraceRight_trace {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTraceRight ρ).trace = ρ.trace :=
  Quantum.partialTraceRight_trace ρ

/-- `partialTraceLeft` preserves the full matrix trace: `Tr_B(Tr_A ρ) = Tr(ρ)`. -/
theorem partialTraceLeft_trace {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    (partialTraceLeft ρ).trace = ρ.trace :=
  Quantum.partialTraceLeft_trace ρ

/-- `partialTraceRight` preserves positive semidefiniteness (`ρ ≥ 0 → Tr_B ρ ≥ 0`). -/
theorem partialTraceRight_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceRight ρ).PosSemidef :=
  Quantum.partialTraceRight_posSemidef hρ

/-- `partialTraceLeft` preserves positive semidefiniteness (`ρ ≥ 0 → Tr_A ρ ≥ 0`). -/
theorem partialTraceLeft_posSemidef {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : ρ.PosSemidef) :
    (partialTraceLeft ρ).PosSemidef :=
  Quantum.partialTraceLeft_posSemidef hρ

/-- Partial-trace expectation duality on subsystem `A`:
`Tr((Tr_B ρ) O_A) = Tr(ρ (O_A ⊗ₖ I_B))`. -/
theorem partialTraceRight_mul_trace
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (O_A : Matrix A A ℂ) :
    (partialTraceRight ρ * O_A).trace = (ρ * (O_A ⊗ₖ (1 : Matrix B B ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  calc
    (∑ i₂ : A, (∑ j : B, ρ (i₁, j) (i₂, j)) * O_A i₂ i₁)
      = ∑ i₂ : A, ∑ j : B, ρ (i₁, j) (i₂, j) * O_A i₂ i₁ :=
        Finset.sum_congr rfl fun i₂ _ => Finset.sum_mul _ _ _
    _ = ∑ j : B, ∑ i₂ : A, ρ (i₁, j) (i₂, j) * O_A i₂ i₁ := Finset.sum_comm
    _ = ∑ j₁ : B, ∑ i₂ : A, ∑ j₂ : B,
          ρ (i₁, j₁) (i₂, j₂) * (O_A i₂ i₁ * if j₂ = j₁ then 1 else 0) := by
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_eq_single j₁]
        · simp
        · intro j₂ _ hj₂
          simp [hj₂]
        · intro hj₁
          exact (hj₁ (Finset.mem_univ j₁)).elim

/-- Partial-trace expectation duality on subsystem `B`:
`Tr((Tr_A ρ) O_B) = Tr(ρ (I_A ⊗ₖ O_B))`. -/
theorem partialTraceLeft_mul_trace
    {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (O_B : Matrix B B ℂ) :
    (partialTraceLeft ρ * O_B).trace = (ρ * ((1 : Matrix A A ℂ) ⊗ₖ O_B)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceLeft, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  calc
    (∑ j₂ : B, (∑ i : A, ρ (i, j₁) (i, j₂)) * O_B j₂ j₁)
      = ∑ j₂ : B, ∑ i : A, ρ (i, j₁) (i, j₂) * O_B j₂ j₁ :=
        Finset.sum_congr rfl fun j₂ _ => Finset.sum_mul _ _ _
    _ = ∑ i : A, ∑ j₂ : B, ρ (i, j₁) (i, j₂) * O_B j₂ j₁ := Finset.sum_comm
    _ = ∑ i₁ : A, ∑ i₂ : A, ∑ j₂ : B,
          ρ (i₁, j₁) (i₂, j₂) * ((if i₂ = i₁ then 1 else 0) * O_B j₂ j₁) := by
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro i₂ _ hi₂
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          simp [hi₂]
        · intro hi₁
          exact (hi₁ (Finset.mem_univ i₁)).elim

/-- On a pure bipartite state `ψ`, `partialTraceRight (jointPureDensity ψ)` agrees identically
with `Quantum.reducedLeft ψ`. -/
theorem partialTraceRight_jointPureDensity
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    partialTraceRight (jointPureDensity ψ) = Quantum.reducedLeft ψ :=
  Quantum.partialTraceRight_pureDensity ψ

/-- On a pure bipartite state `ψ`, `partialTraceLeft (jointPureDensity ψ)` agrees identically
with `reducedRight ψ`. -/
theorem partialTraceLeft_jointPureDensity
    {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ : (a → ℂ) ⊗[ℂ] (b → ℂ)) :
    partialTraceLeft (jointPureDensity ψ) = reducedRight ψ :=
  Quantum.partialTraceLeft_pureDensity ψ

/-- Isometric encoding map `ρ_L ↦ V ρ_L Vᴴ` from a logical matrix space `L` into a physical
matrix space `P`. -/
def encode {L P : Type*} [Fintype L] (V : Matrix P L ℂ) (ρ : Matrix L L ℂ) : Matrix P P ℂ :=
  V * ρ * Vᴴ

/-- Isometric encoding preserves positive semidefiniteness, trace, purity, and Rényi-2 entropy. -/
theorem isometry_encode_preserves
    {L P : Type*} [Fintype L] [DecidableEq L] [Fintype P]
    {V : Matrix P L ℂ} (hV : Vᴴ * V = 1) (ρ : Matrix L L ℂ) :
    (ρ.PosSemidef → (encode V ρ).PosSemidef) ∧
      (encode V ρ).trace = ρ.trace ∧
      purity (encode V ρ) = purity ρ ∧
      renyiTwo (encode V ρ) = renyiTwo ρ := by
  have htr : (encode V ρ).trace = ρ.trace := by
    unfold encode
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hpur : purity (encode V ρ) = purity ρ := by
    unfold purity encode
    have hgram : (V * ρ * Vᴴ)ᴴ * (V * ρ * Vᴴ) = (V * (ρᴴ * ρ)) * Vᴴ := by
      calc
        (V * ρ * Vᴴ)ᴴ * (V * ρ * Vᴴ) = V * ρᴴ * (Vᴴ * V) * ρ * Vᴴ := by
          rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
        _ = (V * (ρᴴ * ρ)) * Vᴴ := by
          rw [hV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    rw [hgram, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  refine ⟨fun hpos => hpos.mul_mul_conjTranspose_same V, htr, hpur, ?_⟩
  unfold renyiTwo
  rw [hpur]

/-- Quantum error-correcting code shadow across bipartite physical cut `A × B`
(Knill & Laflamme 1997, Phys. Rev. A 55:900; Almheiri, Dong & Harlow 2015, JHEP 04:163):
an isometric encoding `V : Matrix (A × B) L ℂ` satisfying the Knill–Laflamme erasure-decoupling
condition against subsystem `A`, so every operator localized on `A` acts as a scalar multiple
of the identity inside the code subspace. -/
structure QuantumCodeShadow (L A B : Type)
    [Fintype L] [DecidableEq L] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] where
  /-- Isometric encoding operator from logical space `L` into bipartite physical space `A × B`. -/
  V : Matrix (A × B) L ℂ
  /-- Isometry hypothesis `Vᴴ V = I_L` preserving inner products and spectrum. -/
  isometry : Vᴴ * V = 1
  /-- Knill–Laflamme erasure-decoupling hypothesis against subsystem `A` (Knill & Laflamme 1997;
  Almheiri, Dong & Harlow 2015): every observable `O_A ⊗ₖ I_B` compresses to `c(O_A) • I_L`. -/
  decouple_A : ∃ c : Matrix A A ℂ → ℂ, ∀ O_A : Matrix A A ℂ,
    Vᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * V = c O_A • (1 : Matrix L L ℂ)

/-- Encoding through a `QuantumCodeShadow` preserves `PosSemidef`, `trace`, and exact purity. -/
theorem codeShadow_encode_purity
    {L A B : Type} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Q : QuantumCodeShadow L A B) (ρ : Matrix L L ℂ) :
    (ρ.PosSemidef → (encode Q.V ρ).PosSemidef) ∧
      (encode Q.V ρ).trace = ρ.trace ∧
      purity (encode Q.V ρ) = purity ρ := by
  obtain ⟨hp, ht, hpur, _⟩ := isometry_encode_preserves Q.isometry ρ
  exact ⟨hp, ht, hpur⟩

/-- Encoding through a `QuantumCodeShadow` preserves Rényi-2 entropy identically. -/
theorem codeShadow_encode_renyiTwo
    {L A B : Type} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Q : QuantumCodeShadow L A B) (ρ : Matrix L L ℂ) :
    renyiTwo (encode Q.V ρ) = renyiTwo ρ :=
  (isometry_encode_preserves Q.isometry ρ).2.2.2

/-- **Complete Cut-`A` Indistinguishability (`codeShadow_marginalA_indep_of_state`):**
for any `QuantumCodeShadow L A B` and ANY two trace-one logical states `ρ₁, ρ₂ : Matrix L L ℂ`,
their encoded subsystem-`A` marginals are identical (`Tr_B(V ρ₁ Vᴴ) = Tr_B(V ρ₂ Vᴴ)`), while
their global encoded states preserve the exact purity and Rényi-2 entropy of `ρ₁` and `ρ₂`
(Knill & Laflamme 1997; Almheiri, Dong & Harlow 2015). -/
theorem codeShadow_marginalA_indep_of_state
    {L A B : Type} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Q : QuantumCodeShadow L A B) {ρ₁ ρ₂ : Matrix L L ℂ}
    (h₁ : ρ₁.trace = 1) (h₂ : ρ₂.trace = 1) :
    partialTraceRight (encode Q.V ρ₁) = partialTraceRight (encode Q.V ρ₂) := by
  obtain ⟨c, hc⟩ := Q.decouple_A
  have hexpect : ∀ (ρ : Matrix L L ℂ) (O_A : Matrix A A ℂ),
      (partialTraceRight (encode Q.V ρ) * O_A).trace = c O_A * ρ.trace := by
    intro ρ O_A
    rw [partialTraceRight_mul_trace]
    unfold encode
    have hcyc : ((Q.V * ρ * Q.Vᴴ) * (O_A ⊗ₖ (1 : Matrix B B ℂ))).trace =
        ((Q.Vᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * Q.V) * ρ).trace := by
      calc
        ((Q.V * ρ * Q.Vᴴ) * (O_A ⊗ₖ (1 : Matrix B B ℂ))).trace
          = ((Q.V * ρ) * (Q.Vᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((Q.Vᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ))) * (Q.V * ρ)).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((Q.Vᴴ * (O_A ⊗ₖ (1 : Matrix B B ℂ)) * Q.V) * ρ).trace := by
            simp only [Matrix.mul_assoc]
    rw [hcyc, hc O_A, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  refine Matrix.ext_iff_trace_mul_right.mpr fun O_A => ?_
  rw [hexpect ρ₁ O_A, hexpect ρ₂ O_A, h₁, h₂]

/-- **Protection of H1 Triangle-Content Preparations (`codeShadow_hides_triangleDensity`):**
for any `QuantumCodeShadow L A B` and any two H1 wholes `W₁, W₂ : CodeShadow.SliceTriple L ℂ`
carrying nonzero triangle content (`CodeShadow.HasTriangleContent`), their prepared quantum
states `Quantum.triangleDensity W₁` and `Quantum.triangleDensity W₂` encode to valid density
matrices on `A × B` with identical subsystem-`A` marginals while preserving their exact global
Rényi-2 entropies. -/
theorem codeShadow_hides_triangleDensity
    {L A B : Type} [Fintype L] [DecidableEq L]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Q : QuantumCodeShadow L A B)
    {W₁ W₂ : CodeShadow.SliceTriple L ℂ}
    (hW₁ : CodeShadow.HasTriangleContent W₁)
    (hW₂ : CodeShadow.HasTriangleContent W₂) :
    let ρ₁ := Quantum.triangleDensity W₁
    let ρ₂ := Quantum.triangleDensity W₂
    (encode Q.V ρ₁).PosSemidef ∧
      (encode Q.V ρ₁).trace = 1 ∧
      renyiTwo (encode Q.V ρ₁) = renyiTwo ρ₁ ∧
      renyiTwo (encode Q.V ρ₂) = renyiTwo ρ₂ ∧
      partialTraceRight (encode Q.V ρ₁) = partialTraceRight (encode Q.V ρ₂) := by
  intro ρ₁ ρ₂
  obtain ⟨hpos₁, htr₁⟩ := Quantum.triangle_preparation hW₁
  obtain ⟨_, htr₂⟩ := Quantum.triangle_preparation hW₂
  obtain ⟨hp_enc, htr_enc, _⟩ := codeShadow_encode_purity Q ρ₁
  exact ⟨hp_enc hpos₁, htr_enc.trans htr₁, codeShadow_encode_renyiTwo Q ρ₁,
    codeShadow_encode_renyiTwo Q ρ₂, codeShadow_marginalA_indep_of_state Q htr₁ htr₂⟩

/-- Concrete `[[3, 1, 2]]` three-qutrit quantum secret-sharing encoding matrix
`qutritCodeV : Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3) ℂ` mapping basis qutrit `|j⟩` to
`3^(-1/2) ∑_{k ∈ Fin 3} |k⟩ ⊗ |k + j⟩ ⊗ |2k + j⟩` (Cleve, Gottesman & Lo 1999, Phys. Rev. Lett.
83:648; Almheiri, Dong & Harlow 2015, §2.1). -/
def qutritCodeV : Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3) ℂ :=
  Matrix.of fun p j =>
    if p.2.1 = p.1 + j ∧ p.2.2 = 2 * p.1 + j then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0

private lemma fin3_two_mul (x : Fin 3) : 2 * x = x + x := by
  fin_cases x <;> rfl

private lemma fin3_two_mul_eq_iff (k c : Fin 3) : 2 * k = c ↔ k = 2 * c := by
  fin_cases k <;> fin_cases c <;> decide

private lemma fin3_ab_unique {k₁ k₂ j₁ j₂ : Fin 3}
    (ha : k₁ + j₁ = k₂ + j₂) (hb : 2 * k₁ + j₁ = 2 * k₂ + j₂) :
    k₁ = k₂ ∧ j₁ = j₂ := by
  rw [fin3_two_mul, fin3_two_mul, add_assoc, add_assoc, ha] at hb
  have hk : k₁ = k₂ := add_right_cancel hb
  subst hk
  exact ⟨rfl, add_left_cancel ha⟩

private lemma qutrit_amp_sq :
    (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
  rw [← mul_inv]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = (3 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [hsq]

private lemma qutrit_amp_star_mul :
    star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, qutrit_amp_sq]

private lemma qutrit_amp_mul_star :
    (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
  rw [mul_comm, qutrit_amp_star_mul]

/-- The `[[3, 1, 2]]` qutrit encoding `qutritCodeV` is an exact isometry: `qutritCodeVᴴ * qutritCodeV = 1`. -/
theorem qutritCode_isometry : qutritCodeVᴴ * qutritCodeV = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    qutritCodeV, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hcollapse : ∀ k : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        star (if a = k + j₁ ∧ b = 2 * k + j₁ then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0) *
          (if a = k + j₂ ∧ b = 2 * k + j₂ then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0)) =
      if j₁ = j₂ then (3 : ℂ)⁻¹ else 0 := by
    intro k
    rw [Finset.sum_eq_single (k + j₁)]
    · rw [Finset.sum_eq_single (2 * k + j₁)]
      · by_cases hj : j₁ = j₂
        · subst hj
          simp [qutrit_amp_sq]
        · have hne : k + j₁ ≠ k + j₂ := fun h => hj (add_left_cancel h)
          simp [hj, hne]
      · intro b _ hb
        simp [hb]
      · intro hb
        exact (hb (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ha]
    · intro ha
      exact (ha (Finset.mem_univ _)).elim
  simp_rw [hcollapse]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · simp [hj]

/-- Exact Knill–Laflamme erasure decoupling on qutrit 1: for every `O_A : Matrix (Fin 3) (Fin 3) ℂ`,
`qutritCodeVᴴ * (O_A ⊗ₖ 1) * qutritCodeV = (3⁻¹ * O_A.trace) • 1`. -/
theorem qutritCode_decouple_A (O_A : Matrix (Fin 3) (Fin 3) ℂ) :
    qutritCodeVᴴ * (O_A ⊗ₖ (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)) * qutritCodeV =
      ((3 : ℂ)⁻¹ * O_A.trace) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hmul_right : ∀ (k₁ a b j₂ : Fin 3),
      ((O_A ⊗ₖ (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)) * qutritCodeV) (k₁, (a, b)) j₂ =
        ∑ k₂ : Fin 3, O_A k₁ k₂ * qutritCodeV (k₂, (a, b)) j₂ := by
    intro k₁ a b j₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro p _ hp
      have hp' : (a, b) ≠ p := hp.symm
      simp [hp']
    · intro hp
      exact (hp (Finset.mem_univ _)).elim
  ext j₁ j₂
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Matrix.conjTranspose_apply, hmul_right]
  have hcollapse : ∀ k₁ : Fin 3,
      (∑ a : Fin 3, ∑ b : Fin 3,
        star (qutritCodeV (k₁, (a, b)) j₁) *
          ∑ k₂ : Fin 3, O_A k₁ k₂ * qutritCodeV (k₂, (a, b)) j₂) =
      if j₁ = j₂ then (3 : ℂ)⁻¹ * O_A k₁ k₁ else 0 := by
    intro k₁
    rw [Finset.sum_eq_single (k₁ + j₁)]
    · rw [Finset.sum_eq_single (2 * k₁ + j₁)]
      · have hv1 : qutritCodeV (k₁, (k₁ + j₁, 2 * k₁ + j₁)) j₁ = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
          simp [qutritCodeV]
        rw [hv1, Finset.mul_sum, Finset.sum_eq_single k₁]
        · by_cases hj : j₁ = j₂
          · subst hj
            rw [hv1]
            simp only [ite_true]
            calc
              star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (O_A k₁ k₁ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)
                = (star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * O_A k₁ k₁ := by
                  ring
              _ = (3 : ℂ)⁻¹ * O_A k₁ k₁ := by rw [qutrit_amp_star_mul]
          · have hv2 : qutritCodeV (k₁, (k₁ + j₁, 2 * k₁ + j₁)) j₂ = 0 := by
              have hne : k₁ + j₁ ≠ k₁ + j₂ := fun h => hj (add_left_cancel h)
              simp [qutritCodeV, hne]
            simp [hj, hv2]
        · intro k₂ _ hk₂
          have hv2 : qutritCodeV (k₂, (k₁ + j₁, 2 * k₁ + j₁)) j₂ = 0 := by
            simp only [qutritCodeV, Matrix.of_apply, ite_eq_right_iff]
            rintro ⟨ha, hb⟩
            exact (hk₂ (fin3_ab_unique ha hb).1.symm).elim
          simp [hv2]
        · intro hk₁
          exact (hk₁ (Finset.mem_univ k₁)).elim
      · intro b _ hb
        have hv1 : qutritCodeV (k₁, (k₁ + j₁, b)) j₁ = 0 := by simp [qutritCodeV, hb]
        simp [hv1]
      · intro hb
        exact (hb (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      have hv1 : qutritCodeV (k₁, (a, b)) j₁ = 0 := by simp [qutritCodeV, ha]
      simp [hv1]
    · intro ha
      exact (ha (Finset.mem_univ _)).elim
  simp_rw [hcollapse]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [ite_true, ← Finset.mul_sum, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.trace, Matrix.diag]
  · simp [hj]

/-- Concrete instantiation of `QuantumCodeShadow` by the `[[3, 1, 2]]` qutrit code
(Cleve, Gottesman & Lo 1999; Almheiri, Dong & Harlow 2015). -/
def qutritCodeShadow : QuantumCodeShadow (Fin 3) (Fin 3) (Fin 3 × Fin 3) where
  V := qutritCodeV
  isometry := qutritCode_isometry
  decouple_A := ⟨fun O_A => (3 : ℂ)⁻¹ * O_A.trace, qutritCode_decouple_A⟩

/-- `qutritCodeV` satisfies both defining properties of `QuantumCodeShadow` with decoupling
functional `c(O_A) = 3⁻¹ Tr(O_A)`. -/
theorem qutritCode_is_codeShadow :
    qutritCodeShadow.V = qutritCodeV ∧
      qutritCodeVᴴ * qutritCodeV = 1 ∧
      ∀ O_A : Matrix (Fin 3) (Fin 3) ℂ,
        qutritCodeVᴴ * (O_A ⊗ₖ (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)) * qutritCodeV =
          ((3 : ℂ)⁻¹ * O_A.trace) • (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
  ⟨rfl, qutritCode_isometry, qutritCode_decouple_A⟩

/-- Single-qutrit marginal on qutrit 1 (tracing out qutrits 2 and 3). -/
def qutritMarginal1 (M : Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3 × (Fin 3 × Fin 3)) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  partialTraceRight M

/-- Single-qutrit marginal on qutrit 2 (tracing out qutrits 1 and 3). -/
def qutritMarginal2 (M : Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3 × (Fin 3 × Fin 3)) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  partialTraceRight (partialTraceLeft M)

/-- Single-qutrit marginal on qutrit 3 (tracing out qutrits 1 and 2). -/
def qutritMarginal3 (M : Matrix (Fin 3 × (Fin 3 × Fin 3)) (Fin 3 × (Fin 3 × Fin 3)) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  partialTraceLeft (partialTraceLeft M)

/-- Entry expansion of an encoded 3-qutrit matrix `encode qutritCodeV ρ_L`. -/
private lemma encode_qutritCodeV_apply (ρ_L : Matrix (Fin 3) (Fin 3) ℂ)
    (p₁ p₂ : Fin 3 × (Fin 3 × Fin 3)) :
    encode qutritCodeV ρ_L p₁ p₂ =
      ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
        qutritCodeV p₁ j₁ * ρ_L j₁ j₂ * star (qutritCodeV p₂ j₂) := by
  unfold encode
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_mul]

/-- **All Three Single-Qutrit Cuts Are Maximally Mixed (`qutritCode_all_three_cuts_maximally_mixed`):**
for EVERY trace-one logical qutrit matrix `ρ_L : Matrix (Fin 3) (Fin 3) ℂ`:
1. All three single-qutrit marginals (`qutritMarginal1`, `qutritMarginal2`, `qutritMarginal3`)
   equal the maximally mixed qutrit state `3⁻¹ • I_3`, each with maximum single-qutrit entropy
   `renyiTwo = ln 3 > 0`, and
2. Whenever `ρ_L` is a pure qutrit state (`ρ_L.PosSemidef`, `ρ_L * ρ_L = ρ_L`), the global
   3-qutrit encoded state `encode qutritCodeV ρ_L` is a pure density matrix with
   `purity = 1` and `renyiTwo = 0`! -/
theorem qutritCode_all_three_cuts_maximally_mixed
    {ρ_L : Matrix (Fin 3) (Fin 3) ℂ} (htr : ρ_L.trace = 1) :
    let ρ₃ := encode qutritCodeV ρ_L
    let μ₃ : Matrix (Fin 3) (Fin 3) ℂ := ((3 : ℂ)⁻¹) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
    qutritMarginal1 ρ₃ = μ₃ ∧
      qutritMarginal2 ρ₃ = μ₃ ∧
      qutritMarginal3 ρ₃ = μ₃ ∧
      renyiTwo (qutritMarginal1 ρ₃) = Real.log 3 ∧
      renyiTwo (qutritMarginal2 ρ₃) = Real.log 3 ∧
      renyiTwo (qutritMarginal3 ρ₃) = Real.log 3 ∧
      (ρ_L.PosSemidef → ρ_L * ρ_L = ρ_L →
        ρ₃.PosSemidef ∧ ρ₃.trace = 1 ∧ purity ρ₃ = 1 ∧ renyiTwo ρ₃ = 0) := by
  intro ρ₃ μ₃
  have hm1 : qutritMarginal1 ρ₃ = μ₃ := by
    refine Matrix.ext_iff_trace_mul_right.mpr fun O_A => ?_
    unfold qutritMarginal1
    rw [partialTraceRight_mul_trace]
    have hcyc : (ρ₃ * (O_A ⊗ₖ (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ))).trace =
        ((qutritCodeVᴴ * (O_A ⊗ₖ (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)) *
          qutritCodeV) * ρ_L).trace := by
      dsimp [ρ₃, encode]
      calc
        ((qutritCodeV * ρ_L * qutritCodeVᴴ) * (O_A ⊗ₖ 1)).trace
          = ((qutritCodeV * ρ_L) * (qutritCodeVᴴ * (O_A ⊗ₖ 1))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((qutritCodeVᴴ * (O_A ⊗ₖ 1)) * (qutritCodeV * ρ_L)).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((qutritCodeVᴴ * (O_A ⊗ₖ 1) * qutritCodeV) * ρ_L).trace := by
            simp only [Matrix.mul_assoc]
    rw [hcyc, qutritCode_decouple_A O_A, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      htr, smul_eq_mul, mul_one]
    dsimp [μ₃]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have hm2 : qutritMarginal2 ρ₃ = μ₃ := by
    ext a₁ a₂
    simp only [qutritMarginal2, partialTraceRight, partialTraceLeft, Matrix.of_apply]
    dsimp only [ρ₃]
    simp_rw [encode_qutritCodeV_apply]
    have hswap :
        (∑ b : Fin 3, ∑ k : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
          qutritCodeV (k, (a₁, b)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a₂, b)) j₂)) =
        ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
          qutritCodeV (k, (a₁, b)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a₂, b)) j₂) := by
      rw [Finset.sum_comm]
      calc
        (∑ k : Fin 3, ∑ b : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
            qutritCodeV (k, (a₁, b)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a₂, b)) j₂))
          = ∑ k : Fin 3, ∑ j₁ : Fin 3, ∑ b : Fin 3, ∑ j₂ : Fin 3,
              qutritCodeV (k, (a₁, b)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a₂, b)) j₂) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ j₁ : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3, ∑ j₂ : Fin 3,
              qutritCodeV (k, (a₁, b)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a₂, b)) j₂) :=
            Finset.sum_comm
        _ = ∑ j₁ : Fin 3, ∑ k : Fin 3, ∑ j₂ : Fin 3, ∑ b : Fin 3,
              qutritCodeV (k, (a₁, b)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a₂, b)) j₂) :=
            Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ j₁ j₂ : Fin 3,
        (∑ k : Fin 3, ∑ b : Fin 3,
          qutritCodeV (k, (a₁, b)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a₂, b)) j₂)) =
        if j₁ = j₂ ∧ a₁ = a₂ then (3 : ℂ)⁻¹ * ρ_L j₁ j₁ else 0 := by
      intro j₁ j₂
      rw [Finset.sum_eq_single (a₁ - j₁)]
      · rw [Finset.sum_eq_single (2 * (a₁ - j₁) + j₁)]
        · have hv1 : qutritCodeV (a₁ - j₁, (a₁, 2 * (a₁ - j₁) + j₁)) j₁ =
              ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
            simp [qutritCodeV, sub_add_cancel]
          rw [hv1]
          by_cases hj : j₁ = j₂
          · subst hj
            by_cases ha : a₁ = a₂
            · subst ha
              rw [hv1]
              simp only [and_self, ite_true]
              calc
                (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ρ_L j₁ j₁ * star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹))
                  = ((((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) *
                      ρ_L j₁ j₁ := by ring
                _ = (3 : ℂ)⁻¹ * ρ_L j₁ j₁ := by rw [qutrit_amp_mul_star]
            · have hne : a₂ ≠ a₁ := fun h => ha h.symm
              have hv2 : qutritCodeV (a₁ - j₁, (a₂, 2 * (a₁ - j₁) + j₁)) j₁ = 0 := by
                simp [qutritCodeV, sub_add_cancel, hne]
              simp [ha, hv2]
          · have hne : 2 * (a₁ - j₁) + j₁ ≠ 2 * (a₁ - j₁) + j₂ :=
              fun h => hj (add_left_cancel h)
            have hv2 : qutritCodeV (a₁ - j₁, (a₂, 2 * (a₁ - j₁) + j₁)) j₂ = 0 := by
              simp [qutritCodeV, hne]
            simp [hj, hv2]
        · intro b _ hb
          have hv1 : qutritCodeV (a₁ - j₁, (a₁, b)) j₁ = 0 := by simp [qutritCodeV, hb]
          simp [hv1]
        · intro hb
          exact (hb (Finset.mem_univ _)).elim
      · intro k _ hk
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : a₁ ≠ k + j₁ := fun h => hk (eq_sub_iff_add_eq.mpr h.symm)
        have hv1 : qutritCodeV (k, (a₁, b)) j₁ = 0 := by simp [qutritCodeV, hne]
        simp [hv1]
      · intro hk
        exact (hk (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => hinner j₁ j₂]
    by_cases ha : a₁ = a₂
    · subst ha
      have hdiag : ∀ j₁ : Fin 3,
          (∑ j₂ : Fin 3, if j₁ = j₂ ∧ a₁ = a₁ then (3 : ℂ)⁻¹ * ρ_L j₁ j₁ else 0) =
          (3 : ℂ)⁻¹ * ρ_L j₁ j₁ := by
        intro j₁
        rw [Finset.sum_eq_single j₁]
        · simp
        · intro j₂ _ hj₂
          simp [hj₂.symm]
        · intro hj₁
          exact (hj₁ (Finset.mem_univ j₁)).elim
      rw [Finset.sum_congr rfl fun j₁ _ => hdiag j₁, ← Finset.mul_sum]
      change (3 : ℂ)⁻¹ * ρ_L.trace = μ₃ a₁ a₁
      rw [htr, mul_one]
      simp [μ₃]
    · rw [Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => by simp [ha]]
      simp [μ₃, ha]
  have hm3 : qutritMarginal3 ρ₃ = μ₃ := by
    ext b₁ b₂
    simp only [qutritMarginal3, partialTraceLeft, Matrix.of_apply]
    dsimp only [ρ₃]
    simp_rw [encode_qutritCodeV_apply]
    have hswap :
        (∑ a : Fin 3, ∑ k : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
          qutritCodeV (k, (a, b₁)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a, b₂)) j₂)) =
        ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3,
          qutritCodeV (k, (a, b₁)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a, b₂)) j₂) := by
      rw [Finset.sum_comm]
      calc
        (∑ k : Fin 3, ∑ a : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
            qutritCodeV (k, (a, b₁)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a, b₂)) j₂))
          = ∑ k : Fin 3, ∑ j₁ : Fin 3, ∑ a : Fin 3, ∑ j₂ : Fin 3,
              qutritCodeV (k, (a, b₁)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a, b₂)) j₂) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ j₁ : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3, ∑ j₂ : Fin 3,
              qutritCodeV (k, (a, b₁)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a, b₂)) j₂) :=
            Finset.sum_comm
        _ = ∑ j₁ : Fin 3, ∑ k : Fin 3, ∑ j₂ : Fin 3, ∑ a : Fin 3,
              qutritCodeV (k, (a, b₁)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a, b₂)) j₂) :=
            Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ j₁ j₂ : Fin 3,
        (∑ k : Fin 3, ∑ a : Fin 3,
          qutritCodeV (k, (a, b₁)) j₁ * ρ_L j₁ j₂ * star (qutritCodeV (k, (a, b₂)) j₂)) =
        if j₁ = j₂ ∧ b₁ = b₂ then (3 : ℂ)⁻¹ * ρ_L j₁ j₁ else 0 := by
      intro j₁ j₂
      let k₀ : Fin 3 := 2 * (b₁ - j₁)
      have hk₀_eq : 2 * k₀ + j₁ = b₁ := by
        have h2 : 2 * k₀ = b₁ - j₁ := (fin3_two_mul_eq_iff k₀ (b₁ - j₁)).mpr rfl
        rw [h2, sub_add_cancel]
      rw [Finset.sum_eq_single k₀]
      · rw [Finset.sum_eq_single (k₀ + j₁)]
        · have hv1 : qutritCodeV (k₀, (k₀ + j₁, b₁)) j₁ = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by
            simp [qutritCodeV, hk₀_eq]
          rw [hv1]
          by_cases hj : j₁ = j₂
          · subst hj
            by_cases hb : b₁ = b₂
            · subst hb
              rw [hv1]
              simp only [and_self, ite_true]
              calc
                (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ρ_L j₁ j₁ * star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹))
                  = ((((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) *
                      ρ_L j₁ j₁ := by ring
                _ = (3 : ℂ)⁻¹ * ρ_L j₁ j₁ := by rw [qutrit_amp_mul_star]
            · have hne : b₂ ≠ 2 * k₀ + j₁ := by rwa [hk₀_eq, ne_comm]
              have hv2 : qutritCodeV (k₀, (k₀ + j₁, b₂)) j₁ = 0 := by
                simp [qutritCodeV, hne]
              simp [hb, hv2]
          · have hne : k₀ + j₁ ≠ k₀ + j₂ := fun h => hj (add_left_cancel h)
            have hv2 : qutritCodeV (k₀, (k₀ + j₁, b₂)) j₂ = 0 := by
              simp [qutritCodeV, hne]
            simp [hj, hv2]
        · intro a _ ha
          have hv1 : qutritCodeV (k₀, (a, b₁)) j₁ = 0 := by simp [qutritCodeV, ha]
          simp [hv1]
        · intro ha
          exact (ha (Finset.mem_univ _)).elim
      · intro k _ hk
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : b₁ ≠ 2 * k + j₁ := by
          intro h
          have h2 : 2 * k = b₁ - j₁ := eq_sub_iff_add_eq.mpr h.symm
          exact hk ((fin3_two_mul_eq_iff k (b₁ - j₁)).mp h2)
        have hv1 : qutritCodeV (k, (a, b₁)) j₁ = 0 := by simp [qutritCodeV, hne]
        simp [hv1]
      · intro hk
        exact (hk (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => hinner j₁ j₂]
    by_cases hb : b₁ = b₂
    · subst hb
      have hdiag : ∀ j₁ : Fin 3,
          (∑ j₂ : Fin 3, if j₁ = j₂ ∧ b₁ = b₁ then (3 : ℂ)⁻¹ * ρ_L j₁ j₁ else 0) =
          (3 : ℂ)⁻¹ * ρ_L j₁ j₁ := by
        intro j₁
        rw [Finset.sum_eq_single j₁]
        · simp
        · intro j₂ _ hj₂
          simp [hj₂.symm]
        · intro hj₁
          exact (hj₁ (Finset.mem_univ j₁)).elim
      rw [Finset.sum_congr rfl fun j₁ _ => hdiag j₁, ← Finset.mul_sum]
      change (3 : ℂ)⁻¹ * ρ_L.trace = μ₃ b₁ b₁
      rw [htr, mul_one]
      simp [μ₃]
    · rw [Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => by simp [hb]]
      simp [μ₃, hb]
  have hμ_renyi : renyiTwo μ₃ = Real.log 3 := by
    have hprops := (maximallyMixed_properties (Fin 3)).2.2.2
    simpa [μ₃] using hprops
  refine ⟨hm1, hm2, hm3, ?_, ?_, ?_, ?_⟩
  · rw [hm1]; exact hμ_renyi
  · rw [hm2]; exact hμ_renyi
  · rw [hm3]; exact hμ_renyi
  · intro hpos hidem
    obtain ⟨hp_enc, htr_enc, hpur_enc, hren_enc⟩ :=
      isometry_encode_preserves qutritCode_isometry ρ_L
    have hp1 : purity ρ_L = 1 := (purity_eq_one_iff_idempotent hpos htr).mpr hidem
    have hr0 : renyiTwo ρ_L = 0 := (renyiTwo_eq_zero_iff_idempotent hpos htr).mpr hidem
    exact ⟨hp_enc hpos, htr_enc.trans htr, hpur_enc.trans hp1, hren_enc.trans hr0⟩

/-- Bekenstein–Hawking-bounded `N`-qubit unitary evaporation schedule bridging
`UnitaryEvaporationSchedule N` to `BlackHole.bhBits` and `BlackHole.bhEntropy`
(Bekenstein 1973, 1981; Hawking 1975; Page 1993). As noted in `blackholes.tex`, the inequality
`N ≤ bhBits pc M` enters as an explicit finite-dimensional capacity hypothesis, not as a
first-principles derivation of bulk quantum gravity. -/
structure BekensteinBoundedSchedule (pc : BlackHole.PhysicalConstants) (M : ℝ) (N : ℕ)
    extends UnitaryEvaporationSchedule N where
  /-- Positivity of Schwarzschild mass `M > 0`. -/
  mass_pos : 0 < M
  /-- Bekenstein–Hawking qubit-capacity hypothesis `N ≤ N_BH(M) = S_BH(M) / (k_B ln 2)`
  (Bekenstein 1973; Hawking 1975; Page 1993). -/
  qubit_cap : (N : ℝ) ≤ BlackHole.bhBits pc M

/-- **Bekenstein–Hawking Page-Peak Cap (`bhBits_page_time_cap`):**
for any `BekensteinBoundedSchedule pc M N` and any emission step `k : Fin (N + 1)`:
1. `renyiTwo (reducedRight (B.state k)) ≤ (min k (N - k)) ln 2`,
2. `renyiTwo (reducedRight (B.state k)) ≤ (N / 2) ln 2`,
3. `renyiTwo (reducedRight (B.state k)) ≤ (BlackHole.bhBits pc M / 2) ln 2`, and
4. In thermodynamic entropy units, `k_B · S₂(ρ_R(k)) ≤ S_BH(M) / 2` (half the initial
   Bekenstein–Hawking horizon entropy at the Page peak; Page 1993), returning to `0` at `k = N`. -/
theorem bhBits_page_time_cap {pc : BlackHole.PhysicalConstants} {M : ℝ} {N : ℕ}
    (B : BekensteinBoundedSchedule pc M N) (k : Fin (N + 1)) :
    renyiTwo (reducedRight (B.state k)) ≤ (min k.val (N - k.val) : ℝ) * Real.log 2 ∧
      renyiTwo (reducedRight (B.state k)) ≤ ((N : ℝ) / 2) * Real.log 2 ∧
      renyiTwo (reducedRight (B.state k)) ≤ (BlackHole.bhBits pc M / 2) * Real.log 2 ∧
      pc.kB * renyiTwo (reducedRight (B.state k)) ≤ BlackHole.bhEntropy pc M / 2 ∧
      renyiTwo (reducedRight (B.state ⟨N, Nat.lt_succ_self N⟩)) = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := evaporation_renyiTwo_le_pageCurve B.toUnitaryEvaporationSchedule k
  have hmin_half : (min k.val (N - k.val) : ℝ) ≤ (N : ℝ) / 2 := by
    rw [← cast_page_min k]
    have hk_le : k.val ≤ N := Nat.lt_succ_iff.mp k.isLt
    have hnat : 2 * min k.val (N - k.val) ≤ N := by omega
    have hreal : (2 : ℝ) * ((min k.val (N - k.val) : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hnat
    linarith
  have h2 : renyiTwo (reducedRight (B.state k)) ≤ ((N : ℝ) / 2) * Real.log 2 :=
    h1.trans (mul_le_mul_of_nonneg_right hmin_half hlog2.le)
  have hcap_half : (N : ℝ) / 2 ≤ BlackHole.bhBits pc M / 2 := by
    linarith [B.qubit_cap]
  have h3 : renyiTwo (reducedRight (B.state k)) ≤ (BlackHole.bhBits pc M / 2) * Real.log 2 :=
    h2.trans (mul_le_mul_of_nonneg_right hcap_half hlog2.le)
  have h4 : pc.kB * renyiTwo (reducedRight (B.state k)) ≤ BlackHole.bhEntropy pc M / 2 := by
    have hkB := pc.hkB
    have hmul := mul_le_mul_of_nonneg_left h3 hkB.le
    have hbh : pc.kB * ((BlackHole.bhBits pc M / 2) * Real.log 2) =
        BlackHole.bhEntropy pc M / 2 := by
      unfold BlackHole.bhBits
      field_simp [hkB.ne', hlog2.ne']
    exact hmul.trans_eq hbh
  exact ⟨h1, h2, h3, h4, (evaporation_end_pure B.toUnitaryEvaporationSchedule).2⟩

end

end Unification.PageCurve

-- Foundational audit of every theorem and lemma declared in this module:
#print axioms Unification.PageCurve.purity_eq_sum_normSq
#print axioms Unification.PageCurve.trace_conjTranspose_mul_self_eq_purity
#print axioms Unification.PageCurve.purity_eq_quantum
#print axioms Unification.PageCurve.renyiTwo_eq_quantum
#print axioms Unification.PageCurve.purity_nonneg
#print axioms Unification.PageCurve.purity_eq_zero_iff
#print axioms Unification.PageCurve.purity_pos_of_ne_zero
#print axioms Unification.PageCurve.purity_of_isHermitian
#print axioms Unification.PageCurve.purity_conjTranspose
#print axioms Unification.PageCurve.purity_unitary_conj
#print axioms Unification.PageCurve.renyiTwo_unitary_conj
#print axioms Unification.PageCurve.purity_propagator_invariant
#print axioms Unification.PageCurve.renyiTwo_propagator_invariant
#print axioms Unification.PageCurve.purity_eq_sum_eigenvalues_sq
#print axioms Unification.PageCurve.sum_eigenvalues_of_trace_one
#print axioms Unification.PageCurve.purity_pos_of_density
#print axioms Unification.PageCurve.eigenvalues_mem_Icc_of_density
#print axioms Unification.PageCurve.purity_le_one_of_density
#print axioms Unification.PageCurve.purity_eq_one_iff_idempotent
#print axioms Unification.PageCurve.purity_sub_inv_card_one
#print axioms Unification.PageCurve.inv_card_le_purity_of_density
#print axioms Unification.PageCurve.purity_eq_inv_card_iff_maximallyMixed
#print axioms Unification.PageCurve.rank_pos_of_density
#print axioms Unification.PageCurve.inv_rank_le_purity_of_density
#print axioms Unification.PageCurve.renyiTwo_nonneg
#print axioms Unification.PageCurve.renyiTwo_eq_zero_iff_idempotent
#print axioms Unification.PageCurve.renyiTwo_le_log_rank
#print axioms Unification.PageCurve.renyiTwo_le_log_card
#print axioms Unification.PageCurve.renyiTwo_eq_log_card_iff_maximallyMixed
#print axioms Unification.PageCurve.maximallyMixed_properties
#print axioms Unification.PageCurve.reducedRight_eq_quantum
#print axioms Unification.PageCurve.reducedRight_posSemidef
#print axioms Unification.PageCurve.reducedRight_trace
#print axioms Unification.PageCurve.reducedRight_rank_eq_schmidtRank
#print axioms Unification.PageCurve.reducedLeft_rank_eq_reducedRight_rank
#print axioms Unification.PageCurve.trace_mul_pow_comm_of_ne_zero
#print axioms Unification.PageCurve.bipartite_trace_pow_symm
#print axioms Unification.PageCurve.bipartite_purity_symm
#print axioms Unification.PageCurve.bipartite_renyiTwo_symm
#print axioms Unification.PageCurve.schmidtRank_le_min_card
#print axioms Unification.PageCurve.bipartite_renyiTwo_eq_zero_iff_product
#print axioms Unification.PageCurve.bipartite_renyiTwo_page_bound
#print axioms Unification.PageCurve.card_qubitReg
#print axioms Unification.PageCurve.cast_page_min
#print axioms Unification.PageCurve.evaporation_renyiTwo_le_pageCurve
#print axioms Unification.PageCurve.evaporation_start_pure
#print axioms Unification.PageCurve.evaporation_end_pure
#print axioms Unification.PageCurve.evaporation_strict_subthermal_after_page
#print axioms Unification.PageCurve.embedQubitPrefix_injective
#print axioms Unification.PageCurve.bellEvaporationMatrix_gram
#print axioms Unification.PageCurve.bellEvaporation_saturates_pageCurve
#print axioms Unification.PageCurve.bellEvaporation_strict_rise
#print axioms Unification.PageCurve.bellEvaporation_strict_fall
#print axioms Unification.PageCurve.jointPureDensity_eq_quantum
#print axioms Unification.PageCurve.jointPureDensity_pure
#print axioms Unification.PageCurve.early_late_radiation_coexists_with_purity
#print axioms Unification.PageCurve.swapLeft_mul_apply
#print axioms Unification.PageCurve.swapLeft_twoCopy_trace_eq
#print axioms Unification.PageCurve.swapLeft_twoCopy_trace_eq_purity
#print axioms Unification.PageCurve.trace_swapBoth
#print axioms Unification.PageCurve.trace_swapLeft
#print axioms Unification.PageCurve.trace_swapLeft_mul_swapBoth
#print axioms Unification.PageCurve.haarTwoMoment_trace
#print axioms Unification.PageCurve.lubkin_page_trace_identity
#print axioms Unification.PageCurve.twoDesign_expected_purity
#print axioms Unification.PageCurve.twoDesign_expected_renyiTwo_ge
#print axioms Unification.PageCurve.lubkin_page_near_maximal_bound
#print axioms Unification.PageCurve.twoDesign_expected_renyiTwo_near_maximal
#print axioms Unification.PageCurve.partialTraceRight_eq_quantum
#print axioms Unification.PageCurve.partialTraceLeft_eq_quantum
#print axioms Unification.PageCurve.partialTraceRight_trace
#print axioms Unification.PageCurve.partialTraceLeft_trace
#print axioms Unification.PageCurve.partialTraceRight_posSemidef
#print axioms Unification.PageCurve.partialTraceLeft_posSemidef
#print axioms Unification.PageCurve.partialTraceRight_mul_trace
#print axioms Unification.PageCurve.partialTraceLeft_mul_trace
#print axioms Unification.PageCurve.partialTraceRight_jointPureDensity
#print axioms Unification.PageCurve.partialTraceLeft_jointPureDensity
#print axioms Unification.PageCurve.isometry_encode_preserves
#print axioms Unification.PageCurve.codeShadow_encode_purity
#print axioms Unification.PageCurve.codeShadow_encode_renyiTwo
#print axioms Unification.PageCurve.codeShadow_marginalA_indep_of_state
#print axioms Unification.PageCurve.codeShadow_hides_triangleDensity
#print axioms Unification.PageCurve.fin3_two_mul
#print axioms Unification.PageCurve.fin3_two_mul_eq_iff
#print axioms Unification.PageCurve.fin3_ab_unique
#print axioms Unification.PageCurve.qutrit_amp_sq
#print axioms Unification.PageCurve.qutrit_amp_star_mul
#print axioms Unification.PageCurve.qutrit_amp_mul_star
#print axioms Unification.PageCurve.qutritCode_isometry
#print axioms Unification.PageCurve.qutritCode_decouple_A
#print axioms Unification.PageCurve.qutritCode_is_codeShadow
#print axioms Unification.PageCurve.encode_qutritCodeV_apply
#print axioms Unification.PageCurve.qutritCode_all_three_cuts_maximally_mixed
#print axioms Unification.PageCurve.bhBits_page_time_cap
