import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic
import Unification.Rivals.Interface

/-!
# Rival 2: Wave-Function Realism

Models selected commitments using a complex function on configuration space,
a potential on supplied triples and a separate family of unitary matrices.

`WaveFunctionField N d` assigns an arbitrary complex number to each configuration.
The model imposes no physical locality or separability condition. Independently,
`DiscreteWaveEvolution Q` gives a single density matrix on a finite index type `Q`
and a unitary matrix for each real parameter. It specifies no Hamiltonian, evolution
law or discretisation of the field.

## Results

- The squared modulus is nonnegative. The real vector space `ConfigSpace N d` has
  finrank `N * d`. Equal products give linearly isomorphic spaces, as in the
  regrouping of two triples into three pairs.
- `HamiltonianGrouping` assumes a translation-invariant pair potential on triples.
  The sum over all ordered pairs inherits simultaneous translation invariance.
- `configSpace_finrank_gt_three_and_no_factorised_cut` pairs the real finrank bound
  `3 < Module.finrank ℝ (ConfigSpace N 3)` for `N ≥ 2` with a real-linear matrix
  factorisation obstruction for `n ≥ 2`. The status of three-dimensional space is a
  matter of interpretation.
- `wfr_finite_dim_vs_infinite_whole` pairs real finrank `3 * N` with infinite
  separated border rank of `InfiniteWhole.infMatMulLaw`.
- `linear_unitary_wf_no_entropy_arrow` proves that unitary conjugation preserves
  the global von Neumann entropy of the supplied density matrix.
-/

namespace Unification.Rivals.WaveFunctionRealism

open Matrix Finset
open Unification
open Unification.MeasurementAsErasure

noncomputable section

/-- `N`-particle configuration space in `d` manifest dimensions: `Fin N → Fin d → ℝ`. -/
abbrev ConfigSpace (N d : ℕ) := Fin N → Fin d → ℝ

/-- An arbitrary complex-valued function on `ConfigSpace N d`. -/
structure WaveFunctionField (N d : ℕ) where
  /-- Complex amplitude at each configuration. -/
  psi : ConfigSpace N d → ℂ

/-- Squared modulus `|ψ(q)|²` at a single point `q` of configuration space. -/
def WaveFunctionField.localDensity {N d : ℕ} (wf : WaveFunctionField N d)
    (q : ConfigSpace N d) : ℝ :=
  ‖wf.psi q‖ ^ 2

/-- A pair potential on supplied coordinate triples, invariant under translating
both arguments by the same vector. The grouping into triples is part of the input. -/
structure HamiltonianGrouping (N : ℕ) where
  /-- Pairwise interaction potential between two 3D coordinate triples. -/
  pairPot : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ
  /-- Invariance under a common translation of the two triples. -/
  trans_inv : ∀ (r₁ r₂ a : Fin 3 → ℝ),
    pairPot (fun k => r₁ k + a k) (fun k => r₂ k + a k) = pairPot r₁ r₂

/-- Total interaction potential energy on `ConfigSpace N 3` determined by a
`HamiltonianGrouping`. -/
def HamiltonianGrouping.totalPotential {N : ℕ} (G : HamiltonianGrouping N)
    (q : ConfigSpace N 3) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, G.pairPot (q i) (q j)

/-- Uniform 3D spatial translation acting on all `N` particle triples in `ConfigSpace N 3`. -/
def translate3D {N : ℕ} (a : Fin 3 → ℝ) (q : ConfigSpace N 3) : ConfigSpace N 3 :=
  fun i k => q i k + a k

/-- An abstract density state and pointwise unitary family on an arbitrary finite
index type `Q`. There is no evolution law or prescribed relation to `WaveFunctionField`. -/
structure DiscreteWaveEvolution (Q : Type*) [Fintype Q] [DecidableEq Q] where
  /-- Density matrix indexed by `Q`. -/
  ρ₀ : DensityMatrix Q
  /-- A matrix on `ℂ^Q` for each real parameter. -/
  U : ℝ → Matrix Q Q ℂ
  /-- Each matrix is unitary. -/
  isUnitary : ∀ t : ℝ, (U t)ᴴ * U t = 1

/-! ## Section 1: Configuration spaces and pair potentials -/

/-- **Pointwise nonnegativity of `‖ψ(q)‖²`:** the squared-modulus density `localDensity q`
at every configuration point `q : ConfigSpace N 3` is nonnegative. -/
theorem wfr_local_amplitude_nonneg {N : ℕ} (wf : WaveFunctionField N 3)
    (q : ConfigSpace N 3) :
    0 ≤ wf.localDensity q := by
  unfold WaveFunctionField.localDensity
  positivity

/-- **Dimension of configuration space:** `ConfigSpace N d` is a finite-dimensional
real vector space of exact dimension `N * d` (so `3 * N` for `d = 3`). -/
theorem wfr_finrank_eq_mul (N d : ℕ) :
    Module.finrank ℝ (ConfigSpace N d) = N * d := by
  simp [ConfigSpace, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul]

/-- For `d = 3`, `ConfigSpace N 3` has exact real dimension `3 * N`, strictly exceeding `3`
whenever `N ≥ 2`. -/
theorem wfr_finrank_three_and_strict_gt {N : ℕ} (hN : 2 ≤ N) :
    Module.finrank ℝ (ConfigSpace N 3) = 3 * N ∧ 3 < Module.finrank ℝ (ConfigSpace N 3) := by
  have h := wfr_finrank_eq_mul N 3
  constructor
  · linarith
  · omega

/-- Given the grouping into `N` triples, simultaneous translation of all triples
preserves the sum because it preserves each pair potential. -/
theorem hamiltonian_grouping_translation_invariant {N : ℕ} (G : HamiltonianGrouping N)
    (a : Fin 3 → ℝ) (q : ConfigSpace N 3) :
    G.totalPotential (translate3D a q) = G.totalPotential q := by
  unfold HamiltonianGrouping.totalPotential translate3D
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact G.trans_inv (q i) (q j) a

/-! ## Section 2: Bridge to Nine-Fourths -/

/-- For `N ≥ 2` the real finrank of `ConfigSpace N 3` exceeds three. For `n ≥ 2`,
real-linear input and output maps cannot realise real `n × n` matrix multiplication
through coordinatewise multiplication in `ℝ^(n²)`. Reading these two facts as a rejection
of fundamental three-dimensional space is an ontological interpretation. -/
theorem configSpace_finrank_gt_three_and_no_factorised_cut {N n : ℕ} (hN : 2 ≤ N) (hn : 2 ≤ n) :
    3 < Module.finrank ℝ (ConfigSpace N 3) ∧
    (¬ ∃ (P : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
        (Q : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin (n * n) → ℝ))
        (R : (Fin (n * n) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
        ∀ A B, A * B = R (Whole.diagLaw (Fin (n * n)) ℝ (P A) (Q B))) :=
  ⟨(wfr_finrank_three_and_strict_gt hN).2, Whole.cuts_do_not_fix_whole hn⟩

@[deprecated configSpace_finrank_gt_three_and_no_factorised_cut (since := "2026-12-12")]
alias bridge_3D_not_fundamental := configSpace_finrank_gt_three_and_no_factorised_cut

/-! ## Section 3: Separating Theorems -/

/-- Configuration spaces with equal products `N₁ * d₁ = N₂ * d₂` are linearly
isomorphic over `ℝ`. For example, two triples and three pairs both give six coordinates. -/
theorem bare_config_space_regrouping_ambiguity {N₁ d₁ N₂ d₂ : ℕ}
    (h : N₁ * d₁ = N₂ * d₂) :
    Nonempty (ConfigSpace N₁ d₁ ≃ₗ[ℝ] ConfigSpace N₂ d₂) := by
  have h1 : Module.finrank ℝ (ConfigSpace N₁ d₁) = N₁ * d₁ := wfr_finrank_eq_mul N₁ d₁
  have h2 : Module.finrank ℝ (ConfigSpace N₂ d₂) = N₂ * d₂ := wfr_finrank_eq_mul N₂ d₂
  exact ⟨LinearEquiv.ofFinrankEq (ConfigSpace N₁ d₁) (ConfigSpace N₂ d₂) (by rw [h1, h2, h])⟩

/-- Concrete instance: 2 particles in 3D and 3 particles in 2D share an isomorphic bare
6-dimensional configuration space (`ℝ⁶`). -/
theorem two_particles_3D_equiv_three_particles_2D :
    Nonempty (ConfigSpace 2 3 ≃ₗ[ℝ] ConfigSpace 3 2) :=
  bare_config_space_regrouping_ambiguity (by norm_num)

/-- For every `N`, the real vector space `ConfigSpace N 3` has finrank `3 * N`,
and the trace form `InfiniteWhole.infMatMulLaw` has infinite separated border rank. -/
theorem wfr_finite_dim_vs_infinite_whole (N : ℕ) :
    Module.finrank ℝ (ConfigSpace N 3) = 3 * N ∧
    InfiniteWhole.borderRank InfiniteWhole.infMatMulLaw = ⊤ := by
  refine ⟨?_, InfiniteWhole.infMatMulLaw_borderRank_eq_top⟩
  have h := wfr_finrank_eq_mul N 3
  linarith

/-- Conjugating `ev.ρ₀` by `ev.U t` preserves global von Neumann entropy for every `t`. -/
theorem linear_unitary_wf_no_entropy_arrow {Q : Type*} [Fintype Q] [DecidableEq Q]
    (ev : DiscreteWaveEvolution Q) (t : ℝ) :
    vonNeumannEntropy (unitaryConjDensity (ev.isUnitary t) ev.ρ₀) =
      vonNeumannEntropy ev.ρ₀ :=
  vonNeumann_unitaryConj (ev.isUnitary t) ev.ρ₀

/-- Instantiated ontology profile for Wave-Function Realism. -/
def profile : OntologyProfile where
  name := "Wave-Function Realism"
  citation := "Albert (1996); Ney (2021)"
  arena := .highDimConfigSpace
  upstreamOfSpacetime := true
  dynamics := .linearWaveOrCollapse
  spacetimeOrigin := .emergentFromHamiltonianGrouping
  derivesTimeArrowFromRecords := false
  recordMechanism := .collapseOrBranchingAdded
  derivesLandauerRecordCost := false
  pins := []

end

end Unification.Rivals.WaveFunctionRealism
