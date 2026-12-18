import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.Dequantization
import Unification.GaussianEngine
import Unification.MeasurementAsErasure
import Unification.OmegaBridge
import Unification.Polya
import Unification.TripodRecord
import Unification.WholeHyperbolic

/-!
# Origin of the Effective-Resistance Defect on Finite Trees: Electrical Duality, Gaussian Fields, and Coherent vs. Classical Walks

## Mandatory Framing: Whole → Record

This module follows the **whole → record** direction:

1. **The upstream whole is reversible and interferes (`¬ ZeroSumFree ℂ`).** Records are downstream
   products of cuts — flat, block-diagonal, Landauer-paid, and `ZeroSumFree`.
2. **Target question:** `Unification.WholeHyperbolic` proved that on a balanced weighted `k`-leg
   star `S_k` (`k ≥ 2`), the sum of combinatorial single-leaf bipartite min-cuts gives ratio `2`
   (flat), while on a uniform `k`-leg star `k`-way multiway cut gives ratio `2k/(k-1)` (`= 3` at
   `k = 3`) and the harmonic tripod rate `D_*^{(k)}(S) = W(S) - R_eff(O, ∂S)` gives ratio
   `2k²/(k²-1)` (`= 9/4` at `k = 3`), with `MultiCut ≤ W - a_j < D_*^{(k)} < W` and
   `per / D_*^{(3)} ≤ 9/4` on general stars; it also discharged
   `TripodRecord.WholeBranchingSpectralBridge` conditionally under
   `WholeHyperbolic.ResistanceAdjustedTreePrice`. Where does the effective-resistance defect
   `R_eff(O, ∂S) = (∑ a_i⁻¹)⁻¹` come from in finite models of the whole?
3. **Three candidate routes investigated in finite models (proved theorems AND proved obstructions):**
   - **Section 1 — Route (c): Electrical-network duality (Doyle–Snell 1984; Lyons–Peres 2016):**
     - General finite `ElectricNetwork V`: graph Laplacian `L`, Dirichlet energy `E(f) = ⟨f, L f⟩`,
       discrete Green's first identity, **Dirichlet's principle** (`E(f) = E(h) + E(f - h)`),
       **Tellegen's identity**, and **Thomson's principle** (`P(θ) = E(h) + P(θ - I_h)`).
     - Specialization to `WeightedStar k` (edge resistances `r_i = a_i`, conductances `c_i = a_i⁻¹`):
       - Exact pairwise effective resistance for distinct leaves `i ≠ j`:
         `R_eff(i, j) = a_i + a_j = leafDist i j`;
       - Exact Thomson orthogonal decomposition
         `∑ a_i θ_i² = R_eff(O, ∂S) + ∑ a_i (θ_i - θ*_i)²`, uniquely minimized (for `k ≥ 1`) by the
         Ohm/harmonic split `θ*_i = R_eff(O, ∂S) / a_i` (matching the critical widths `u_i = 1 - θ*_i`);
       - **Uniform-flow Thomson proof of the `9/4` ceiling:** evaluating Thomson's principle at the
         uniform trial flow `θ_unif i = 1 / k` directly yields `R_eff ≤ W / k²` (equality iff all
         arms are equal), giving `((k² - 1)/k²) W ≤ D_*^{(k)}` and `per / D_*^{(3)} ≤ 9/4`;
       - **Star–Mesh (Y–Δ) Schur complement**, **Rayleigh monotonicity** of both `R_eff` and
         `D_*^{(k)}`, and the **three-way flow hierarchy** (`k ≥ 2`)
         `0 < R_eff < a_j` and `MultiCut ≤ W - a_j < D_*^{(k)} < W` for every arm `j`, separating
         classical single-arm routing (`MultiCut`, ratio `2k/(k-1)` on uniform stars), Thomson
         split flow (`D_*`, ratio `2k²/(k²-1)` on uniform stars), and zero-flow total weight `W`
         (equal to the single-leaf min-cut sum, ratio `2`, on balanced stars).
   - **Section 2 — Route (a): Discrete Gaussian Free Field (GFF), `GaussianEngine` mutual
     information, Peschel free-boson formula (Peschel 2003; Calabrese–Cardy 2004), and two obstructions:**
     - Grounded-boundary Dirichlet Green's function `G_{∂S}(O, O) = R_eff(O, ∂S)`, pinned-hub leaf
       covariance `Σ_leaf = diag(a)` with `Tr(Σ_leaf) = W(S)`, yielding the exact variance-difference
       identity `Tr(Σ_leaf) - G_{∂S}(O, O) = D_*^{(k)}(S)`;
     - Matrix Determinant Lemma for the Gaussian star channel `Σ_Y(σ²) = diag(a) + σ² · 1·1ᵀ`,
       exact `GaussianEngine.gaussH` hub-to-boundary mutual information
       `I_Gauss(X_O; Y) = (1/2) log(1 + σ² / R_eff)` (`k ≥ 1`, `σ² > 0`), conductance decomposition
       and positivity of the proposed leaf-cut information formula
       `(1/2) log (((1 + σ² C_B)(1 + σ² C_{Bᶜ})) / (1 + σ² (C_B + C_{Bᶜ}))) > 0`, algebraic rewrite
       and `σ² → ∞` limit of the precision formula `(σ⁻² + R_eff⁻¹)⁻¹ = σ² R_eff / (σ² + R_eff) → R_eff`
       for `k ≥ 1`, `σ² > 0` (read as the Schur-complement posterior variance `Var(X_O | Y)`, with
       Thomson optimality read as Gauss–Markov optimality);
     - Closed-form scalar formula for `peschelHubSympSq k c m ≥ 1/4` with equality iff `c = 0`
       (`k ≥ 1`, `c ≥ 0`, `m > 0`; read as the Peschel free-boson hub symplectic eigenvalue squared
       and entanglement threshold on the uniform star `S_k`);
     - **Two proved obstructions:** (i) *Logarithmic scaling obstruction:* for `k ≥ 2`, `λ > 1`, and
       fixed `σ² > 0`, `D_*^{(k)}` is positively 1-homogeneous and strictly increases under
       `a ↦ λ a`, whereas the Gaussian star-channel mutual information `I_Gauss(·, σ²)` strictly
       *decreases* in `λ`, so `D_*^{(k)}` cannot coincide with that fixed-`σ²` Gaussian channel
       across arm rescalings; (ii) *Single-copy `ℓ²` projection obstruction:* for every `k ≥ 2` and
       every `ℓ²`-unit vector `v : Fin k → ℂ`, `R_eff < ∑ a_i ‖v_i‖²`, so no single-copy diagonal
       `ℓ²` state expectation can subtract `R_eff` from `W` (`ℓ¹`-normalized flux and quadratic
       collision weights provide alternatives that do).
   - **Section 3 — Route (b): Reversible Random Walk, Commute-Time Identities, Cayley-Tree
     Resistance & Pólya Link, and Coherent Continuous-Time Quantum Walk (CTQW) vs. Pinched Shadow:**
     - Reversible Markov transition kernel on `WeightedStar k` (`k ≥ 1` for the probability
       interpretation) with `P(O, i) = θ*_i = R_eff / a_i`, `P(i, O) = 1`, verified row-stochastic
       and in detailed balance with `μ(O) = 1/2`, `μ(i) = θ*_i / 2`; candidate hitting-time formula
       `H(O, i) = 2 C a_i - 1` verified to satisfy the first-step recurrence and algebraic commute
       identities `H(O, i) + 1 = 2 C a_i` and `(1 + H(O, j)) + (1 + H(O, i)) = 2 C d(i, j)`
       (Chandra et al. 1996);
     - Subdivided integer-arm star `S_k(m_1, ..., m_k)` (`k ≥ 1`, `m_i ≥ 1`, `|E| = W(S)`):
       stipulated candidate formulas `p_esc = (1/k) ∑ m_i⁻¹`, `H_exit = W R_eff`, and
       `κ_bdry = 2 W R_eff` verified to satisfy `p_esc = (k R_eff)⁻¹`, `p_esc⁻¹ = k R_eff`, the
       discrete harmonic exit-time recurrence, and `D_*^{(k)} = |E| - κ_bdry / (2 |E|)`;
     - **Cayley-tree resistance & `Unification.Polya` link:** at `k = 2`,
       `cayleyTreeResistance 2 r = r / 2` alongside `¬ Summable Polya.oneDimReturn` (electrical
       interpretation: infinite resistance to infinity / recurrence); for `k ≥ 3`,
       `cayleyTreeResistance k r = ((k-1)/(k(k-2)))(1 - (k-1)⁻ʳ) < (k-1)/(k(k-2))` converging to
       `(k-1)/(k(k-2))` (`= 2/3` at `k = 3`; electrical interpretation: finite resistance to
       infinity / transience);
     - **Coherent CTQW vs. pinched classical shadow on `WeightedStar k`:** Hermitian generator `H_A`
       with couplings `a_i⁻¹/²`, exact frequency `Ω = R_eff⁻¹/²`, explicit unitary 1-parameter group
       `U(t)` (for `k ≥ 1`) satisfying `U(0) = 1`, `U(s) U(t) = U(s + t)`, `U(t) U(t)ᴴ = 1`, and the
       exact Schrödinger derivative `dU/dt = -i H_A U(t)`; complete ballistic transfer `O → |b⟩`
       (normalized for `k ≥ 1`) in time `t_Q = (π / 2) √R_eff`, nonzero dark subspace for `k ≥ 2`
       (destructive interference via `¬ ZeroSumFree ℂ`), and pinching `|b⟩⟨b|` via
       `MeasurementAsErasure.pinchDensity id` recovers the diagonal classical walk distribution
       `diag(θ*)`, drops the arm-weighted purity from `k R_eff` to
       `Tr(A · (pinch ρ_b)²) = R_eff(O, ∂S)` (strict drop for `k ≥ 2`), and for `k ≥ 2` destroys
       strictly positive coherence (`0 < quantumRelEnt`) and strictly lowers unweighted purity.
   - **Section 4 — Unified Conditional Discharge of `ResistanceAdjustedTreePrice` and
     `WholeBranchingSpectralBridge`:**
     Proves all three finite-model defects coincide identically with `R_eff(O, ∂S)`, constructs
     `WholeHyperbolic.ResistanceAdjustedTreePrice` from each of the three routes, and discharges
     `TripodRecord.WholeBranchingSpectralBridge` and `whole_vs_record_geometry_separation`, while
     isolating the exact remaining operational premise (why the upstream whole subtracts precisely
     one copy of `R_eff(O, ∂S)` from `W(S)`).

All theorems are kernel-checked and depend only on the standard three Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace Unification.ResistanceWhole

open Finset Filter Matrix Topology
open scoped BigOperators ComplexOrder MatrixOrder
open Unification.Dequantization
open Unification.GaussianEngine
open Unification.MeasurementAsErasure
open Unification.OmegaBridge
open Unification.Polya
open Unification.TripodRecord
open Unification.WholeHyperbolic

noncomputable section

/-! ## Section 1: Route (c) — Finite Electrical Networks, Dirichlet's & Thomson's Principles -/

section ElectricalDuality

/-- A finite undirected electrical network with symmetric nonnegative edge conductances `cond u v`. -/
structure ElectricNetwork (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Edge conductance `c(u, v) = c(v, u) ≥ 0` (`0` means no edge). -/
  cond : V → V → ℝ
  /-- Undirected symmetry. -/
  cond_symm : ∀ u v, cond u v = cond v u
  /-- Nonnegativity of conductances. -/
  cond_nonneg : ∀ u v, 0 ≤ cond u v
  /-- No self-loops. -/
  cond_self : ∀ v, cond v v = 0

namespace ElectricNetwork

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Graph Laplacian `(L f)(u) = ∑_v c(u, v) (f u - f v)`. -/
def laplacian (N : ElectricNetwork V) (f : V → ℝ) (u : V) : ℝ :=
  ∑ v : V, N.cond u v * (f u - f v)

/-- Symmetric Dirichlet bilinear form `(1/2) ∑_{u, v} c(u, v) (f u - f v) (g u - g v)`. -/
def dirichletForm (N : ElectricNetwork V) (f g : V → ℝ) : ℝ :=
  (1 / 2) * ∑ u : V, ∑ v : V, N.cond u v * (f u - f v) * (g u - g v)

/-- Dirichlet energy `E(f) = (1/2) ∑_{u, v} c(u, v) (f u - f v)²`. -/
def dirichletEnergy (N : ElectricNetwork V) (f : V → ℝ) : ℝ :=
  (1 / 2) * ∑ u : V, ∑ v : V, N.cond u v * (f u - f v) ^ 2

/-- Dirichlet energy equals the diagonal of the Dirichlet bilinear form. -/
theorem dirichletEnergy_eq_dirichletForm (N : ElectricNetwork V) (f : V → ℝ) :
    N.dirichletEnergy f = N.dirichletForm f f := by
  unfold dirichletEnergy dirichletForm
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Dirichlet energy is always nonnegative. -/
theorem dirichletEnergy_nonneg (N : ElectricNetwork V) (f : V → ℝ) :
    0 ≤ N.dirichletEnergy f := by
  unfold dirichletEnergy
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (N.cond_nonneg u v) (sq_nonneg _)

/-- **Discrete Green's first identity (summation by parts on any finite electrical network):**
`∑_u f(u) (L g)(u) = (1/2) ∑_{u, v} c(u, v) (f u - f v) (g u - g v)`. -/
theorem green_first_identity (N : ElectricNetwork V) (f g : V → ℝ) :
    (∑ u : V, f u * N.laplacian g u) = N.dirichletForm f g := by
  unfold laplacian dirichletForm
  have h1 : (∑ u : V, f u * ∑ v : V, N.cond u v * (g u - g v)) =
      ∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  have h2 : (∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v)) =
      ∑ u : V, ∑ v : V, -(N.cond u v * f v * (g u - g v)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [N.cond_symm v u]; ring
  have hdouble :
      2 * (∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v)) =
        ∑ u : V, ∑ v : V, N.cond u v * (f u - f v) * (g u - g v) := by
    calc
      2 * (∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v))
          = (∑ u : V, ∑ v : V, N.cond u v * f u * (g u - g v)) +
            (∑ u : V, ∑ v : V, -(N.cond u v * f v * (g u - g v))) := by
              conv_lhs => rw [two_mul]
              rw [← h2]
      _ = ∑ u : V, ∑ v : V, (N.cond u v * f u * (g u - g v) + -(N.cond u v * f v * (g u - g v))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, N.cond u v * (f u - f v) * (g u - g v) := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [h1, ← hdouble]
  ring

/-- Quadratic-form identity `E(f) = ⟨f, L f⟩`. -/
theorem dirichletEnergy_eq_quadForm (N : ElectricNetwork V) (f : V → ℝ) :
    N.dirichletEnergy f = ∑ u : V, f u * N.laplacian f u := by
  rw [N.dirichletEnergy_eq_dirichletForm, N.green_first_identity]

/-- **Discrete Dirichlet's Principle (Doyle–Snell 1984; Lyons–Peres 2016):**
if `h` is harmonic outside the boundary set `B` (`∀ u ∉ B, L h u = 0`) and `f` agrees with `h`
on `B`, then `E(f) = E(h) + E(f - h)` and hence `E(h) ≤ E(f)`. -/
theorem dirichlet_principle (N : ElectricNetwork V) (B : Finset V) (h f : V → ℝ)
    (hB : ∀ u ∈ B, f u = h u) (hharm : ∀ u ∉ B, N.laplacian h u = 0) :
    N.dirichletEnergy f = N.dirichletEnergy h + N.dirichletEnergy (fun u => f u - h u) ∧
    N.dirichletEnergy h ≤ N.dirichletEnergy f := by
  have hcross : N.dirichletForm (fun u => f u - h u) h = 0 := by
    rw [← N.green_first_identity]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u ∈ B
    · simp [hB u hu]
    · simp [hharm u hu]
  have hpyth : N.dirichletEnergy f =
      N.dirichletEnergy h + N.dirichletEnergy (fun u => f u - h u) := by
    have hexp : N.dirichletEnergy f =
        N.dirichletEnergy h + N.dirichletEnergy (fun u => f u - h u) +
          2 * N.dirichletForm (fun u => f u - h u) h := by
      unfold dirichletEnergy dirichletForm
      have hsum :
          (∑ u : V, ∑ v : V, N.cond u v * (f u - f v) ^ 2) =
            (∑ u : V, ∑ v : V, N.cond u v * (h u - h v) ^ 2) +
            (∑ u : V, ∑ v : V, N.cond u v * ((f u - h u) - (f v - h v)) ^ 2) +
            2 * (∑ u : V, ∑ v : V, N.cond u v * ((f u - h u) - (f v - h v)) * (h u - h v)) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hsum]; ring
    linarith
  exact ⟨hpyth, by linarith [N.dirichletEnergy_nonneg (fun u => f u - h u)]⟩

/-- An antisymmetric current flow `θ` supported on the positive-conductance edges of `N`. -/
def IsFlow (N : ElectricNetwork V) (θ : V → V → ℝ) : Prop :=
  (∀ u v, θ u v = -θ v u) ∧ (∀ u v, N.cond u v = 0 → θ u v = 0)

/-- Divergence (net outflow) of a flow `θ` at vertex `u`: `div θ u = ∑_v θ u v`. -/
def flowDiv (θ : V → V → ℝ) (u : V) : ℝ :=
  ∑ v : V, θ u v

/-- Electrical dissipation (Thomson energy) of a flow `θ`:
`P(θ) = (1/2) ∑_{u, v: c(u,v) ≠ 0} c(u, v)⁻¹ * θ(u, v)²`. -/
def flowEnergy (N : ElectricNetwork V) (θ : V → V → ℝ) : ℝ :=
  (1 / 2) * ∑ u : V, ∑ v : V, if N.cond u v = 0 then 0 else (N.cond u v)⁻¹ * (θ u v) ^ 2

/-- Ohm's-law current flow induced by potential `f`: `I_f(u, v) = c(u, v) (f u - f v)`. -/
def ohmFlow (N : ElectricNetwork V) (f : V → ℝ) (u v : V) : ℝ :=
  N.cond u v * (f u - f v)

theorem flowEnergy_nonneg (N : ElectricNetwork V) (θ : V → V → ℝ) :
    0 ≤ N.flowEnergy θ := by
  unfold flowEnergy
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (N.cond_nonneg u v)) (sq_nonneg _)

theorem ohmFlow_isFlow (N : ElectricNetwork V) (f : V → ℝ) : N.IsFlow (N.ohmFlow f) := by
  refine ⟨fun u v => ?_, fun u v h0 => by simp [ohmFlow, h0]⟩
  unfold ohmFlow
  rw [N.cond_symm u v]; ring

theorem flowDiv_ohmFlow (N : ElectricNetwork V) (f : V → ℝ) (u : V) :
    flowDiv (N.ohmFlow f) u = N.laplacian f u := rfl

theorem flowEnergy_ohmFlow (N : ElectricNetwork V) (f : V → ℝ) :
    N.flowEnergy (N.ohmFlow f) = N.dirichletEnergy f := by
  unfold flowEnergy dirichletEnergy ohmFlow
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs with h0
  · simp [h0]
  · field_simp [h0]

omit [DecidableEq V] in
/-- **Tellegen's identity:** for any potential `f` and antisymmetric flow `θ`,
`∑_u f(u) (div θ)(u) = (1/2) ∑_{u, v} (f u - f v) θ(u, v)`. -/
theorem tellegen_identity (f : V → ℝ) (θ : V → V → ℝ) (hskew : ∀ u v, θ u v = -θ v u) :
    (∑ u : V, f u * flowDiv θ u) = (1 / 2) * ∑ u : V, ∑ v : V, (f u - f v) * θ u v := by
  unfold flowDiv
  have h1 : (∑ u : V, f u * ∑ v : V, θ u v) = ∑ u : V, ∑ v : V, f u * θ u v := by
    refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  have h2 : (∑ u : V, ∑ v : V, f u * θ u v) = ∑ u : V, ∑ v : V, -(f v * θ u v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hskew v u]; ring
  have hdouble :
      2 * (∑ u : V, ∑ v : V, f u * θ u v) = ∑ u : V, ∑ v : V, (f u - f v) * θ u v := by
    calc
      2 * (∑ u : V, ∑ v : V, f u * θ u v)
          = (∑ u : V, ∑ v : V, f u * θ u v) + (∑ u : V, ∑ v : V, -(f v * θ u v)) := by
              conv_lhs => rw [two_mul]
              rw [← h2]
      _ = ∑ u : V, ∑ v : V, (f u * θ u v + -(f v * θ u v)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, (f u - f v) * θ u v := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [h1, ← hdouble]
  ring

/-- **Discrete Thomson's Principle (Doyle–Snell 1984; Lyons–Peres 2016):**
among all flows `θ` with the same vertex divergences as an Ohm current `I_h = ohmFlow h`,
electrical dissipation decomposes orthogonally as `P(θ) = E(h) + P(θ - I_h) ≥ E(h)`.
(Uniqueness of the minimizer requires an additional argument on edges with positive conductance;
see `star_thomson_principle` for the explicit uniqueness equivalence on `WeightedStar k`.) -/
theorem thomson_principle (N : ElectricNetwork V) (h : V → ℝ) (θ : V → V → ℝ)
    (hflow : N.IsFlow θ) (hdiv : ∀ u : V, flowDiv θ u = flowDiv (N.ohmFlow h) u) :
    N.flowEnergy θ = N.dirichletEnergy h + N.flowEnergy (fun u v => θ u v - N.ohmFlow h u v) ∧
    N.dirichletEnergy h ≤ N.flowEnergy θ := by
  let δ : V → V → ℝ := fun u v => θ u v - N.ohmFlow h u v
  have hδ_skew : ∀ u v, δ u v = -δ v u := fun u v => by
    have h1 := hflow.1 u v
    have h2 := (N.ohmFlow_isFlow h).1 u v
    change θ u v - N.ohmFlow h u v = -(θ v u - N.ohmFlow h v u)
    linarith
  have hδ_div : ∀ u, flowDiv δ u = 0 := fun u => by
    unfold flowDiv δ
    rw [Finset.sum_sub_distrib]
    change flowDiv θ u - flowDiv (N.ohmFlow h) u = 0
    linarith [hdiv u]
  have hcross : (1 / 2) * ∑ u : V, ∑ v : V, (h u - h v) * δ u v = 0 := by
    rw [← tellegen_identity h δ hδ_skew]
    refine Finset.sum_eq_zero fun u _ => by simp [hδ_div u]
  have hpyth : N.flowEnergy θ = N.dirichletEnergy h + N.flowEnergy δ := by
    rw [← N.flowEnergy_ohmFlow h]
    have hterm : ∀ u v : V,
        (if N.cond u v = 0 then 0 else (N.cond u v)⁻¹ * (θ u v) ^ 2) =
          (if N.cond u v = 0 then 0 else (N.cond u v)⁻¹ * (N.ohmFlow h u v) ^ 2) +
          (if N.cond u v = 0 then 0 else (N.cond u v)⁻¹ * (δ u v) ^ 2) +
          2 * ((h u - h v) * δ u v) := by
      intro u v
      by_cases hc : N.cond u v = 0
      · have hθ0 : θ u v = 0 := hflow.2 u v hc
        have hI0 : N.ohmFlow h u v = 0 := (N.ohmFlow_isFlow h).2 u v hc
        have hδ0 : δ u v = 0 := by change θ u v - N.ohmFlow h u v = 0; linarith
        simp [hc, hδ0]
      · simp only [hc, ↓reduceIte]
        have hsum : θ u v = N.ohmFlow h u v + δ u v := by change θ u v = N.ohmFlow h u v + (θ u v - N.ohmFlow h u v); ring
        rw [hsum]
        unfold ohmFlow
        field_simp [hc]
        ring
    unfold flowEnergy
    simp_rw [hterm, Finset.sum_add_distrib]
    have hmul : (∑ u : V, ∑ v : V, 2 * ((h u - h v) * δ u v)) =
        2 * (∑ u : V, ∑ v : V, (h u - h v) * δ u v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    rw [hmul]
    linarith
  exact ⟨hpyth, by linarith [N.flowEnergy_nonneg δ]⟩

end ElectricNetwork

/-! ### Specialization to `WeightedStar k` -/

/-- Electrical network of `WeightedStar k`: edge `(none, some i)` has resistance `a_i = S.arm i`
and conductance `c_i = (S.arm i)⁻¹`. -/
def starNetwork {k : ℕ} (S : WeightedStar k) : ElectricNetwork (Option (Fin k)) where
  cond u v :=
    match u, v with
    | none, some i => (S.arm i)⁻¹
    | some i, none => (S.arm i)⁻¹
    | _, _ => 0
  cond_symm u v := by cases u <;> cases v <;> rfl
  cond_nonneg u v := by
    cases u <;> cases v
    · exact le_rfl
    · exact inv_nonneg.mpr (S.harm_pos _).le
    · exact inv_nonneg.mpr (S.harm_pos _).le
    · exact le_rfl
  cond_self v := by cases v <;> rfl

/-- Harmonic / Ohm current split on arm `i` of `WeightedStar k`:
`θ*_i = R_eff(O, ∂S) / a_i = a_i⁻¹ / (∑_j a_j⁻¹)`.
Notice `1 - θ*_i` is identically OpenAI's critical tripod width `u_i`. -/
def ohmSplit {k : ℕ} (S : WeightedStar k) (i : Fin k) : ℝ :=
  S.effResistance / S.arm i

/-- Basic properties of the Ohm current split `θ*_i`: strict positivity, sum `= 1`, and
strictly `< 1` whenever `k ≥ 2`. -/
theorem ohmSplit_props {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    (∀ i : Fin k, 0 < ohmSplit S i) ∧
    (∑ i : Fin k, ohmSplit S i) = 1 ∧
    (2 ≤ k → ∀ i : Fin k, ohmSplit S i < 1) := by
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hsumInv_pos : 0 < ∑ i : Fin k, (S.arm i)⁻¹ := by
    unfold WeightedStar.effResistance at hRpos
    exact inv_pos.mp hRpos
  have hpos : ∀ i : Fin k, 0 < ohmSplit S i := fun i =>
    div_pos hRpos (S.harm_pos i)
  have hsum : (∑ i : Fin k, ohmSplit S i) = 1 := by
    unfold ohmSplit WeightedStar.effResistance
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hsumInv_pos.ne']
  refine ⟨hpos, hsum, fun hk2 i => ?_⟩
  let j : Fin k := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases hi0 : i.val = 0
    · simp [j, hi0] at hv
    · simp [j, hi0] at hv
      exact hi0 hv.symm
  have hpair : ohmSplit S i + ohmSplit S j ≤ ∑ l : Fin k, ohmSplit S l := by
    have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => (hpos l).le
    rw [Finset.sum_pair hji.symm] at hle
    exact hle
  linarith [hpos j]

/-- Grounded-boundary potential (`1` at hub `O`, `0` on leaves `∂S`) has exact Dirichlet energy
equal to the parallel conductance `C_eff(O, ∂S) = R_eff(O, ∂S)⁻¹`. -/
theorem star_dirichlet_hub_grounded {k : ℕ} (S : WeightedStar k) :
    let f : Option (Fin k) → ℝ := fun v => match v with | none => 1 | some _ => 0
    (starNetwork S).dirichletEnergy f = S.effResistance⁻¹ ∧
    (starNetwork S).laplacian f none = S.effResistance⁻¹ := by
  dsimp only
  have hE : (starNetwork S).dirichletEnergy (fun v => match v with | none => 1 | some _ => 0) =
      ∑ i : Fin k, (S.arm i)⁻¹ := by
    unfold ElectricNetwork.dirichletEnergy starNetwork
    simp only [Fintype.sum_option]
    have hinner : ∀ i : Fin k,
        (∑ v : Fin k, (0 : ℝ) * (0 - 0) ^ 2) = 0 := fun _ => by simp
    simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero, one_pow, mul_one,
      zero_sub, neg_sq, Finset.sum_const_zero, add_zero]
    ring
  have hL : (starNetwork S).laplacian (fun v => match v with | none => 1 | some _ => 0) none =
      ∑ i : Fin k, (S.arm i)⁻¹ := by
    unfold ElectricNetwork.laplacian starNetwork
    simp only [Fintype.sum_option, sub_self, mul_zero, zero_add, sub_zero, mul_one]
  unfold WeightedStar.effResistance
  rw [inv_inv]
  exact ⟨hE, hL⟩

/-- **Thomson's Principle on `WeightedStar k`:**
for every unit hub-to-boundary flow `θ : Fin k → ℝ` (`∑ i, θ i = 1`), its electrical dissipation
splits orthogonally around the unique Ohm minimizer `θ* = ohmSplit S`:
`∑ a_i θ_i² = R_eff(O, ∂S) + ∑ a_i (θ_i - θ*_i)² ≥ R_eff(O, ∂S)`,
with equality **if and only if** `θ = ohmSplit S`. -/
theorem star_thomson_principle {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k)
    (θ : Fin k → ℝ) (hunit : (∑ i : Fin k, θ i) = 1) :
    (∑ i : Fin k, S.arm i * (θ i) ^ 2) =
      S.effResistance + ∑ i : Fin k, S.arm i * (θ i - ohmSplit S i) ^ 2 ∧
    S.effResistance ≤ ∑ i : Fin k, S.arm i * (θ i) ^ 2 ∧
    ((∑ i : Fin k, S.arm i * (θ i) ^ 2) = S.effResistance ↔ θ = ohmSplit S) := by
  have hsplit_sum : (∑ i : Fin k, ohmSplit S i) = 1 := (ohmSplit_props hk S).2.1
  have hR_sq : (∑ i : Fin k, S.arm i * (ohmSplit S i) ^ 2) = S.effResistance := by
    have hterm : ∀ i : Fin k, S.arm i * (ohmSplit S i) ^ 2 = S.effResistance * ohmSplit S i := fun i => by
      unfold ohmSplit
      have hi : S.arm i ≠ 0 := (S.harm_pos i).ne'
      field_simp [hi]
    simp_rw [hterm, ← Finset.mul_sum, hsplit_sum, mul_one]
  have hcross : (∑ i : Fin k, S.arm i * (θ i - ohmSplit S i) * ohmSplit S i) = 0 := by
    have hterm : ∀ i : Fin k,
        S.arm i * (θ i - ohmSplit S i) * ohmSplit S i =
          S.effResistance * (θ i - ohmSplit S i) := fun i => by
      unfold ohmSplit
      have hi : S.arm i ≠ 0 := (S.harm_pos i).ne'
      field_simp [hi]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hunit, hsplit_sum, sub_self, mul_zero]
  have hpyth : (∑ i : Fin k, S.arm i * (θ i) ^ 2) =
      S.effResistance + ∑ i : Fin k, S.arm i * (θ i - ohmSplit S i) ^ 2 := by
    have hexp : (∑ i : Fin k, S.arm i * (θ i) ^ 2) =
        (∑ i : Fin k, S.arm i * (ohmSplit S i) ^ 2) +
        (∑ i : Fin k, S.arm i * (θ i - ohmSplit S i) ^ 2) +
        2 * (∑ i : Fin k, S.arm i * (θ i - ohmSplit S i) * ohmSplit S i) := by
      rw [Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hrem_nn : 0 ≤ ∑ i : Fin k, S.arm i * (θ i - ohmSplit S i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (S.harm_pos i).le (sq_nonneg _)
  refine ⟨hpyth, by linarith, ⟨fun heq => ?_, fun heq => by rw [heq, hR_sq]⟩⟩
  have hrem0 : (∑ i : Fin k, S.arm i * (θ i - ohmSplit S i) ^ 2) = 0 := by linarith
  funext i
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (S.harm_pos j).le (sq_nonneg _)).mp hrem0 i (Finset.mem_univ i)
  have hsq0 : (θ i - ohmSplit S i) ^ 2 = 0 :=
    (mul_eq_zero.mp hi0).resolve_left (S.harm_pos i).ne'
  linarith [sq_eq_zero_iff.mp hsq0]

/-- **Variational characterization of `D_*^{(k)}(S) = W(S) - R_eff(O, ∂S)` via Thomson's principle:**
`D_*^{(k)}(S) = max_{∑ θ_i = 1} ∑_i a_i (1 - θ_i²)`, attained at `θ* = ohmSplit S`
(with uniqueness of the maximizer following from `star_thomson_principle`). -/
theorem star_harmonicRate_variational {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    (∀ θ : Fin k → ℝ, (∑ i : Fin k, θ i) = 1 →
      (∑ i : Fin k, S.arm i * (1 - (θ i) ^ 2)) ≤ S.harmonicRate) ∧
    (∑ i : Fin k, S.arm i * (1 - (ohmSplit S i) ^ 2)) = S.harmonicRate := by
  have hrewrite : ∀ θ : Fin k → ℝ,
      (∑ i : Fin k, S.arm i * (1 - (θ i) ^ 2)) =
        S.totalWeight - ∑ i : Fin k, S.arm i * (θ i) ^ 2 := fun θ => by
    unfold WeightedStar.totalWeight
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun θ hunit => ?_, ?_⟩
  · rw [hrewrite]
    unfold WeightedStar.harmonicRate
    linarith [(star_thomson_principle hk S θ hunit).2.1]
  · rw [hrewrite]
    unfold WeightedStar.harmonicRate
    have heq := ((star_thomson_principle hk S (ohmSplit S) (ohmSplit_props hk S).2.1).2.2).mpr rfl
    linarith

/-- **Uniform-Flow Thomson Proof of the `9/4` Ceiling:**
evaluating Thomson's principle on the uniform unit flow `θ_unif i = 1 / k` directly yields:
1. `R_eff(O, ∂S) ≤ W(S) / k²`, with equality **iff** all arms are equal;
2. `((k² - 1) / k²) W(S) ≤ D_*^{(k)}(S)`;
3. At `k = 3`, `cyclePerimeter / harmonicRate ≤ 9 / 4`, with equality **iff** `a₀ = a₁ = a₂`. -/
theorem star_uniformFlow_thomson_ceiling {k : ℕ} (hk : 2 ≤ k) (S : WeightedStar k) :
    let θ_unif : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
    (∑ i : Fin k, θ_unif i) = 1 ∧
    (∑ i : Fin k, S.arm i * (θ_unif i) ^ 2) = S.totalWeight / (k : ℝ) ^ 2 ∧
    S.effResistance ≤ S.totalWeight / (k : ℝ) ^ 2 ∧
    (S.effResistance = S.totalWeight / (k : ℝ) ^ 2 ↔ ∀ i j : Fin k, S.arm i = S.arm j) ∧
    ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight ≤ S.harmonicRate := by
  dsimp only
  set θ_unif : Fin k → ℝ := fun _ => (k : ℝ)⁻¹
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hunit : (∑ i : Fin k, θ_unif i) = 1 := by
    simp [θ_unif, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hkpos.ne']
  have henergy : (∑ i : Fin k, S.arm i * (θ_unif i) ^ 2) = S.totalWeight / (k : ℝ) ^ 2 := by
    unfold WeightedStar.totalWeight
    simp only [θ_unif, ← Finset.sum_mul, inv_pow, div_eq_mul_inv]
  have hthom := star_thomson_principle (by omega) S θ_unif hunit
  have hle : S.effResistance ≤ S.totalWeight / (k : ℝ) ^ 2 := by linarith [hthom.2.1]
  have hiff : S.effResistance = S.totalWeight / (k : ℝ) ^ 2 ↔ ∀ i j : Fin k, S.arm i = S.arm j := by
    rw [← henergy, eq_comm, hthom.2.2]
    constructor
    · intro hfun i j
      have hi : (k : ℝ)⁻¹ = S.effResistance / S.arm i := congrFun hfun i
      have hj : (k : ℝ)⁻¹ = S.effResistance / S.arm j := congrFun hfun j
      have hRpos : 0 < S.effResistance := S.effResistance_pos (by omega)
      have hai : S.arm i ≠ 0 := (S.harm_pos i).ne'
      have haj : S.arm j ≠ 0 := (S.harm_pos j).ne'
      have h1 : S.arm i = (k : ℝ) * S.effResistance := by
        field_simp [hkpos.ne', hai] at hi; linarith
      have h2 : S.arm j = (k : ℝ) * S.effResistance := by
        field_simp [hkpos.ne', haj] at hj; linarith
      linarith
    · intro hall
      funext i
      have hsumInv : (∑ j : Fin k, (S.arm j)⁻¹) = (k : ℝ) * (S.arm i)⁻¹ := by
        have hcongr : (∑ j : Fin k, (S.arm j)⁻¹) = ∑ _j : Fin k, (S.arm i)⁻¹ :=
          Finset.sum_congr rfl fun j _ => by rw [hall j i]
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (k : ℝ)⁻¹ = S.effResistance / S.arm i
      unfold WeightedStar.effResistance
      rw [hsumInv]
      have hai : S.arm i ≠ 0 := (S.harm_pos i).ne'
      field_simp [hkpos.ne', hai]
  have hlow : ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight ≤ S.harmonicRate := by
    unfold WeightedStar.harmonicRate
    have hrew : ((k : ℝ) ^ 2 - 1) / (k : ℝ) ^ 2 * S.totalWeight =
        S.totalWeight - S.totalWeight / (k : ℝ) ^ 2 := by
      field_simp [hkpos.ne']
    linarith
  exact ⟨hunit, henergy, hle, hiff, hlow⟩

/-- **Tripod specialization of the uniform-flow Thomson bound (`k = 3`, `≤ 9/4`):**
`cyclePerimeter / harmonicRate ≤ 9/4`, with equality iff `a₀ = a₁ = a₂`. -/
theorem tripod_thomson_nine_fourths_ceiling (S : WeightedStar 3) :
    S.cyclePerimeter / S.harmonicRate ≤ (9 : ℝ) / 4 ∧
    (S.cyclePerimeter / S.harmonicRate = (9 : ℝ) / 4 ↔
      S.arm 0 = S.arm 1 ∧ S.arm 1 = S.arm 2) := by
  have hc := star_uniformFlow_thomson_ceiling (by omega) S
  have hHpos : 0 < S.harmonicRate := (S.harmonicRate_bounds (by omega)).2.2.1
  have hWpos : 0 < S.totalWeight := S.totalWeight_pos (by omega)
  have h9 : (8 : ℝ) / 9 * S.totalWeight ≤ S.harmonicRate := by
    have h1 := hc.2.2.2.2
    norm_num at h1
    exact h1
  have hle : S.cyclePerimeter / S.harmonicRate ≤ (9 : ℝ) / 4 := by
    unfold WeightedStar.cyclePerimeter
    rw [div_le_iff₀ hHpos]
    linarith
  refine ⟨hle, ?_⟩
  have heq_iff : S.cyclePerimeter / S.harmonicRate = (9 : ℝ) / 4 ↔
      S.effResistance = S.totalWeight / (3 : ℝ) ^ 2 := by
    rw [div_eq_iff hHpos.ne']
    unfold WeightedStar.cyclePerimeter WeightedStar.harmonicRate
    constructor <;> intro h <;> linarith
  rw [heq_iff]
  have h3 := hc.2.2.2.1
  norm_num at h3
  rw [show S.totalWeight / (3 : ℝ) ^ 2 = S.totalWeight / 9 by norm_num, h3]
  constructor
  · intro hall; exact ⟨hall 0 1, hall 1 2⟩
  · rintro ⟨h01, h12⟩ i j
    have hi : S.arm i = S.arm 0 := by
      fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    have hj : S.arm j = S.arm 0 := by
      fin_cases j
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    rw [hi, hj]

/-- **Rayleigh Monotonicity of both `R_eff` and `D_*^{(k)}` on `WeightedStar k`:**
increasing every arm resistance (`a_i ≤ a'_i`) increases both `R_eff(O, ∂S)` and `D_*^{(k)}(S)`
(proved directly via Thomson's principle!). -/
theorem star_rayleigh_monotonicity {k : ℕ} (hk : 1 ≤ k) (S₁ S₂ : WeightedStar k)
    (hle : ∀ i : Fin k, S₁.arm i ≤ S₂.arm i) :
    S₁.effResistance ≤ S₂.effResistance ∧
    S₁.harmonicRate ≤ S₂.harmonicRate := by
  have hsplit1 := ohmSplit_props hk S₁
  have hsplit2 := ohmSplit_props hk S₂
  have hR : S₁.effResistance ≤ S₂.effResistance := by
    have h1 := (star_thomson_principle hk S₁ (ohmSplit S₂) hsplit2.2.1).2.1
    have h2 : (∑ i : Fin k, S₁.arm i * (ohmSplit S₂ i) ^ 2) ≤
        ∑ i : Fin k, S₂.arm i * (ohmSplit S₂ i) ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
    have h3 : (∑ i : Fin k, S₂.arm i * (ohmSplit S₂ i) ^ 2) = S₂.effResistance :=
      ((star_thomson_principle hk S₂ (ohmSplit S₂) hsplit2.2.1).2.2).mpr rfl
    linarith
  have hD : S₁.harmonicRate ≤ S₂.harmonicRate := by
    have h1 := (star_thomson_principle hk S₂ (ohmSplit S₁) hsplit1.2.1).2.1
    have hsq_le : ∀ i : Fin k, (ohmSplit S₁ i) ^ 2 ≤ 1 := fun i => by
      have hpos : 0 ≤ ohmSplit S₁ i := (hsplit1.1 i).le
      have hle1 : ohmSplit S₁ i ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => (hsplit1.1 j).le) (Finset.mem_univ i)
        linarith [hsplit1.2.1]
      nlinarith
    have hdiff : S₂.effResistance - S₁.effResistance ≤ S₂.totalWeight - S₁.totalWeight := by
      have hR1 : (∑ i : Fin k, S₁.arm i * (ohmSplit S₁ i) ^ 2) = S₁.effResistance :=
        ((star_thomson_principle hk S₁ (ohmSplit S₁) hsplit1.2.1).2.2).mpr rfl
      have hstep : (∑ i : Fin k, S₂.arm i * (ohmSplit S₁ i) ^ 2) -
          (∑ i : Fin k, S₁.arm i * (ohmSplit S₁ i) ^ 2) ≤
          (∑ i : Fin k, S₂.arm i) - (∑ i : Fin k, S₁.arm i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        have hdi : 0 ≤ S₂.arm i - S₁.arm i := by linarith [hle i]
        have h1sq : (S₂.arm i - S₁.arm i) * (ohmSplit S₁ i) ^ 2 ≤ S₂.arm i - S₁.arm i := by
          nlinarith [hsq_le i]
        linarith
      unfold WeightedStar.totalWeight
      linarith
    unfold WeightedStar.harmonicRate
    linarith
  exact ⟨hR, hD⟩

/-- **Star–Mesh (Y–Δ / Kron Reduction) Schur-Complement Identity:**
for any boundary potentials `φ : Fin k → ℝ` and hub potential `x : ℝ` (`1 ≤ k`),
the Dirichlet energy of `(x, φ)` on `WeightedStar k` equals the boundary complete-graph energy
with effective pairwise conductances `c^eff_{ij} = R_eff(O, ∂S) / (a_i a_j)` plus the harmonic
deviation `R_eff⁻¹ (x - x_harm)²`, where `x_harm = ∑_i θ*_i φ_i`. -/
theorem star_mesh_schur_complement {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k)
    (φ : Fin k → ℝ) (x : ℝ) :
    let x_harm : ℝ := ∑ i : Fin k, ohmSplit S i * φ i
    (∑ i : Fin k, (S.arm i)⁻¹ * (x - φ i) ^ 2) =
      (1 / 2) * (∑ i : Fin k, ∑ j : Fin k,
        (S.effResistance / (S.arm i * S.arm j)) * (φ i - φ j) ^ 2) +
      S.effResistance⁻¹ * (x - x_harm) ^ 2 := by
  dsimp only
  set x_harm : ℝ := ∑ i : Fin k, ohmSplit S i * φ i
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hC : (∑ i : Fin k, (S.arm i)⁻¹) = S.effResistance⁻¹ := by
    unfold WeightedStar.effResistance; rw [inv_inv]
  have hsum_ohm : (∑ i : Fin k, ohmSplit S i) = 1 := (ohmSplit_props hk S).2.1
  have hsum_c_phi : (∑ i : Fin k, (S.arm i)⁻¹ * φ i) = S.effResistance⁻¹ * x_harm := by
    unfold x_harm ohmSplit
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : S.arm i ≠ 0 := (S.harm_pos i).ne'
    field_simp [hRpos.ne', hi]
  have hmesh :
      (1 / 2) * (∑ i : Fin k, ∑ j : Fin k,
          (S.effResistance / (S.arm i * S.arm j)) * (φ i - φ j) ^ 2) =
        (∑ i : Fin k, (S.arm i)⁻¹ * (φ i) ^ 2) - S.effResistance⁻¹ * x_harm ^ 2 := by
    have hexp : ∀ i j : Fin k,
        (S.effResistance / (S.arm i * S.arm j)) * (φ i - φ j) ^ 2 =
          S.effResistance * ((S.arm j)⁻¹ * ((S.arm i)⁻¹ * (φ i) ^ 2) +
            (S.arm i)⁻¹ * ((S.arm j)⁻¹ * (φ j) ^ 2) -
            2 * (((S.arm i)⁻¹ * φ i) * ((S.arm j)⁻¹ * φ j))) := fun i j => by
      have hi : S.arm i ≠ 0 := (S.harm_pos i).ne'
      have hj : S.arm j ≠ 0 := (S.harm_pos j).ne'
      field_simp [hi, hj]
      ring
    simp_rw [hexp, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin k, ∑ j : Fin k, (S.arm j)⁻¹ * ((S.arm i)⁻¹ * (φ i) ^ 2)) =
        S.effResistance⁻¹ * ∑ i : Fin k, (S.arm i)⁻¹ * (φ i) ^ 2 := by
      have : ∀ i : Fin k, (∑ j : Fin k, (S.arm j)⁻¹ * ((S.arm i)⁻¹ * (φ i) ^ 2)) =
          S.effResistance⁻¹ * ((S.arm i)⁻¹ * (φ i) ^ 2) := fun i => by
        rw [← Finset.sum_mul, hC]
      simp_rw [this, ← Finset.mul_sum]
    have h2 : (∑ i : Fin k, ∑ j : Fin k, (S.arm i)⁻¹ * ((S.arm j)⁻¹ * (φ j) ^ 2)) =
        S.effResistance⁻¹ * ∑ j : Fin k, (S.arm j)⁻¹ * (φ j) ^ 2 := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : (∑ i : Fin k, ∑ j : Fin k, 2 * (((S.arm i)⁻¹ * φ i) * ((S.arm j)⁻¹ * φ j))) =
        2 * (S.effResistance⁻¹ * x_harm) ^ 2 := by
      have : ∀ i : Fin k, (∑ j : Fin k, 2 * (((S.arm i)⁻¹ * φ i) * ((S.arm j)⁻¹ * φ j))) =
          2 * ((S.arm i)⁻¹ * φ i) * (S.effResistance⁻¹ * x_harm) := fun i => by
        rw [← hsum_c_phi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, hsum_c_phi]
      ring
    rw [h1, h2, h3]
    field_simp [hRpos.ne']
    ring
  have hlhs : (∑ i : Fin k, (S.arm i)⁻¹ * (x - φ i) ^ 2) =
      S.effResistance⁻¹ * x ^ 2 - 2 * x * (S.effResistance⁻¹ * x_harm) +
        ∑ i : Fin k, (S.arm i)⁻¹ * (φ i) ^ 2 := by
    have hterm : ∀ i : Fin k,
        (S.arm i)⁻¹ * (x - φ i) ^ 2 =
          (S.arm i)⁻¹ * x ^ 2 - 2 * x * ((S.arm i)⁻¹ * φ i) + (S.arm i)⁻¹ * (φ i) ^ 2 := fun i => by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hC, hsum_c_phi]
  rw [hlhs, hmesh]
  ring

/-- **Three-way flow hierarchy on every `WeightedStar k` (`k ≥ 2`):**
`0 < R_eff(O, ∂S) < a_j` for every arm `j`, placing the Thomson-optimal split flow `D_*^{(k)}`
strictly between classical single-arm routing (`MultiCut ≤ W - a_j`) and zero-flow total weight `W`
(which equals the single-leaf min-cut sum on balanced stars; exact ratios `2k/(k-1)` and
`2k²/(k²-1)` hold on uniform stars). -/
theorem star_three_way_flow_hierarchy {k : ℕ} (hk : 2 ≤ k) (S : WeightedStar k) (j : Fin k) :
    0 < S.effResistance ∧
    S.effResistance < S.arm j ∧
    S.multiwayCut (by omega) ≤ S.totalWeight - S.arm j ∧
    S.totalWeight - S.arm j < S.harmonicRate ∧
    S.harmonicRate < S.totalWeight := by
  have hRpos : 0 < S.effResistance := S.effResistance_pos (by omega)
  have hlt1 : ohmSplit S j < 1 := (ohmSplit_props (by omega) S).2.2 hk j
  have hRlt : S.effResistance < S.arm j := by
    unfold ohmSplit at hlt1
    exact (div_lt_one (S.harm_pos j)).mp hlt1
  have hmulti := (S.multiwayCut_spec (by omega)).1 j
  unfold WeightedStar.harmonicRate
  exact ⟨hRpos, hRlt, hmulti, by linarith, by linarith⟩

/-- **Pairwise leaf effective resistance equals tree geodesic distance:**
for distinct leaves `i ≠ j` of `WeightedStar k`, exhibits an explicit potential `f` whose Ohm
current has divergence `+1` at `some i`, `-1` at `some j`, and `0` elsewhere, with Dirichlet energy
`a_i + a_j = S.leafDist i j`. (Uniqueness of the minimizing unit flow requires an additional
argument via Thomson's principle.) -/
theorem star_pairwise_resistance_eq_leafDist {k : ℕ} (S : WeightedStar k) {i j : Fin k}
    (hij : i ≠ j) :
    let f : Option (Fin k) → ℝ := fun v =>
      match v with
      | none => S.arm j
      | some l => if l = i then S.arm i + S.arm j else if l = j then 0 else S.arm j
    (starNetwork S).dirichletEnergy f = S.leafDist i j ∧
    (starNetwork S).laplacian f (some i) = 1 ∧
    (starNetwork S).laplacian f (some j) = -1 ∧
    (starNetwork S).laplacian f none = 0 ∧
    (∀ l : Fin k, l ≠ i → l ≠ j → (starNetwork S).laplacian f (some l) = 0) := by
  dsimp only
  set f : Option (Fin k) → ℝ := fun v =>
    match v with
    | none => S.arm j
    | some l => if l = i then S.arm i + S.arm j else if l = j then 0 else S.arm j
  have hai : S.arm i ≠ 0 := (S.harm_pos i).ne'
  have haj : S.arm j ≠ 0 := (S.harm_pos j).ne'
  have hji : j ≠ i := hij.symm
  have hLi : (starNetwork S).laplacian f (some i) = 1 := by
    unfold ElectricNetwork.laplacian starNetwork
    simp only [Fintype.sum_option, zero_mul, Finset.sum_const_zero, add_zero, f, ↓reduceIte]
    field_simp [hai]; ring
  have hLj : (starNetwork S).laplacian f (some j) = -1 := by
    unfold ElectricNetwork.laplacian starNetwork
    simp only [Fintype.sum_option, zero_mul, Finset.sum_const_zero, add_zero, f, hji, ↓reduceIte]
    field_simp [haj]; ring
  have hLother : ∀ l : Fin k, l ≠ i → l ≠ j → (starNetwork S).laplacian f (some l) = 0 := by
    intro l hli hlj
    unfold ElectricNetwork.laplacian starNetwork
    simp only [Fintype.sum_option, zero_mul, Finset.sum_const_zero, add_zero, f, hli, hlj,
      ↓reduceIte, sub_self, mul_zero]
  have hLnone : (starNetwork S).laplacian f none = 0 := by
    unfold ElectricNetwork.laplacian starNetwork
    simp only [Fintype.sum_option, zero_mul, zero_add, f]
    have hsplit : (∑ l : Fin k, (S.arm l)⁻¹ *
        (S.arm j - if l = i then S.arm i + S.arm j else if l = j then 0 else S.arm j)) =
        ((S.arm i)⁻¹ * (S.arm j - (S.arm i + S.arm j))) +
        ((S.arm j)⁻¹ * (S.arm j - 0)) := by
      rw [← Finset.sum_subset (s₁ := ({i, j} : Finset (Fin k))) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hij]
        simp [hji]
      · intro l _ hl
        have hli : l ≠ i := fun h => hl (by simp [h])
        have hlj : l ≠ j := fun h => hl (by simp [h])
        simp [hli, hlj]
    rw [hsplit]
    field_simp [hai, haj]
    ring
  have hE : (starNetwork S).dirichletEnergy f = S.leafDist i j := by
    rw [(starNetwork S).dirichletEnergy_eq_quadForm f, Fintype.sum_option, hLnone, mul_zero, zero_add]
    have hsum : (∑ l : Fin k, f (some l) * (starNetwork S).laplacian f (some l)) =
        f (some i) * (starNetwork S).laplacian f (some i) +
        f (some j) * (starNetwork S).laplacian f (some j) := by
      rw [← Finset.sum_subset (s₁ := ({i, j} : Finset (Fin k))) (Finset.subset_univ _)]
      · exact Finset.sum_pair hij
      · intro l _ hl
        have hli : l ≠ i := fun h => hl (by simp [h])
        have hlj : l ≠ j := fun h => hl (by simp [h])
        rw [hLother l hli hlj, mul_zero]
    rw [hsum, hLi, hLj]
    simp only [f, ↓reduceIte, hji, WeightedStar.leafDist, hij]
    ring
  exact ⟨hE, hLi, hLj, hLnone, hLother⟩

end ElectricalDuality

/-! ## Section 2: Route (a) — Discrete GFF, `GaussianEngine` Mutual Information, Peschel Free Bosons, and Obstructions -/

section GaussianRoute

/-- Pinned-hub leaf covariance matrix `Σ_leaf = diag(a₁, ..., a_k)` of the discrete GFF on
`WeightedStar k` (hub field pinned at `φ_O = 0`). -/
def starLeafCov {k : ℕ} (S : WeightedStar k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal S.arm

/-- Grounded-boundary Dirichlet Green's function at the hub: `G_{∂S}(O, O) = (L_{OO})⁻¹`. -/
def gffHubGreen {k : ℕ} (S : WeightedStar k) : ℝ :=
  ((starNetwork S).laplacian (fun v => match v with | none => 1 | some _ => 0) none)⁻¹

/-- **Discrete GFF Green's Function & Variance-Difference Identity:**
1. `G_{∂S}(O, O) = R_eff(O, ∂S)`;
2. `Tr(Σ_leaf) = W(S) = ∑ a_i`;
3. `Tr(Σ_leaf) - G_{∂S}(O, O) = W(S) - R_eff(O, ∂S) = D_*^{(k)}(S)`. -/
theorem gff_green_and_variance_difference {k : ℕ} (S : WeightedStar k) :
    gffHubGreen S = S.effResistance ∧
    (starLeafCov S).trace = S.totalWeight ∧
    (starLeafCov S).trace - gffHubGreen S = S.harmonicRate := by
  have hL := (star_dirichlet_hub_grounded S).2
  have hG : gffHubGreen S = S.effResistance := by
    unfold gffHubGreen
    rw [hL, inv_inv]
  have htr : (starLeafCov S).trace = S.totalWeight := by
    unfold starLeafCov WeightedStar.totalWeight
    rw [Matrix.trace_diagonal]
  exact ⟨hG, htr, by rw [htr, hG]; rfl⟩

/-- Boundary observation covariance matrix `Σ_Y(σ²) = diag(a₁, ..., a_k) + σ² · 1·1ᵀ` of the
Gaussian star graphical model `Y_i = X_O + ε_i` (`X_O ~ N(0, σ²)`, `ε_i ~ N(0, a_i)`). -/
def starObsCov {k : ℕ} (S : WeightedStar k) (σ2 : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal S.arm + Matrix.of fun _ _ => σ2

/-- **Matrix Determinant Lemma on `WeightedStar k`:**
`det(diag(a) + σ² · 1·1ᵀ) = (∏ a_i) * (1 + σ² * ∑ a_i⁻¹) = (∏ a_i) * (1 + σ² / R_eff(O, ∂S))`. -/
theorem starObsCov_det {k : ℕ} (S : WeightedStar k) (σ2 : ℝ) :
    (starObsCov S σ2).det = (∏ i : Fin k, S.arm i) * (1 + σ2 * S.effResistance⁻¹) := by
  let u : Matrix (Fin k) Unit ℝ := Matrix.of fun i _ => σ2 * (S.arm i)⁻¹
  let v : Matrix Unit (Fin k) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hfac : starObsCov S σ2 = Matrix.diagonal S.arm * (1 + u * v) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    ext i j
    simp only [starObsCov, Matrix.add_apply, Matrix.of_apply]
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Fintype.sum_unique, u, v, Matrix.of_apply, mul_one]
    have hi : S.arm i ≠ 0 := (S.harm_pos i).ne'
    have hmul : S.arm i * (σ2 * (S.arm i)⁻¹) = σ2 := by field_simp [hi]
    rw [hmul]
  have hdet1 : (1 + u * v).det = (1 + v * u).det := Matrix.det_one_add_mul_comm u v
  have hdet_unit : (1 + v * u).det = 1 + σ2 * ∑ i : Fin k, (S.arm i)⁻¹ := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, u, v, Matrix.of_apply,
      one_mul, ← Finset.mul_sum]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, hdet1, hdet_unit]
  unfold WeightedStar.effResistance
  rw [inv_inv]

/-- **Exact Gaussian Hub-to-Boundary Mutual Information (`GaussianEngine.gaussH`):**
in the Gaussian star channel `Y_i = X_O + ε_i` (`σ² > 0`, `k ≥ 1`), the exact mutual information
`I(X_O ; Y) = h(Y) - h(Y | X_O) = gaussH (starObsCov S σ²) - gaussH (starLeafCov S)` equals
`(1 / 2) * log (1 + σ² / R_eff(O, ∂S))`. -/
theorem star_gaussian_hub_mutualInfo {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) {σ2 : ℝ}
    (hσ : 0 < σ2) :
    gaussH (starObsCov S σ2) - gaussH (starLeafCov S) =
      (1 / 2) * Real.log (1 + σ2 / S.effResistance) := by
  have hprod_pos : 0 < ∏ i : Fin k, S.arm i := Finset.prod_pos fun i _ => S.harm_pos i
  have hR_pos : 0 < S.effResistance := S.effResistance_pos hk
  have hfac_pos : 0 < 1 + σ2 * S.effResistance⁻¹ := by positivity
  have hdetLeaf : (starLeafCov S).det = ∏ i : Fin k, S.arm i := Matrix.det_diagonal
  have hdetObs : (starObsCov S σ2).det = (∏ i : Fin k, S.arm i) * (1 + σ2 * S.effResistance⁻¹) :=
    starObsCov_det S σ2
  have hconst_pos : 0 < (2 * Real.pi * Real.exp 1) ^ Fintype.card (Fin k) :=
    pow_pos two_pi_e_pos _
  unfold gaussH
  rw [hdetObs, hdetLeaf,
    Real.log_mul hconst_pos.ne' (mul_pos hprod_pos hfac_pos).ne',
    Real.log_mul hprod_pos.ne' hfac_pos.ne',
    Real.log_mul hconst_pos.ne' hprod_pos.ne',
    div_eq_mul_inv]
  ring

/-- **Conductance Decomposition and Positivity of the Proposed Gaussian Cut-Information Formula:**
for nonempty `B` and `Bᶜ` and `σ² > 0`, letting `C_B = ∑_{i ∈ B} a_i⁻¹` and
`C_{Bᶜ} = ∑_{j ∈ Bᶜ} a_j⁻¹`, proves `C_B + C_{Bᶜ} = R_eff⁻¹`, `0 < C_B`, `0 < C_{Bᶜ}`, and strict
positivity of the proposed Gaussian cut-information expression
`(1/2) log (((1 + σ² C_B)(1 + σ² C_{Bᶜ})) / (1 + σ² (C_B + C_{Bᶜ}))) > 0`.
(Equating this expression to an entropy difference `h(Y_B) + h(Y_{Bᶜ}) - h(Y)` is the Gaussian-model
reading, not proved as an identity inside this theorem.) -/
theorem star_gaussian_cut_mutualInfo {k : ℕ} (S : WeightedStar k) (B : Finset (Fin k))
    (hB : B.Nonempty) (hBc : Bᶜ.Nonempty) {σ2 : ℝ} (hσ : 0 < σ2) :
    let C_B : ℝ := ∑ i ∈ B, (S.arm i)⁻¹
    let C_Bc : ℝ := ∑ j ∈ Bᶜ, (S.arm j)⁻¹
    C_B + C_Bc = S.effResistance⁻¹ ∧
    0 < C_B ∧ 0 < C_Bc ∧
    0 < (1 / 2) * Real.log (((1 + σ2 * C_B) * (1 + σ2 * C_Bc)) / (1 + σ2 * (C_B + C_Bc))) := by
  dsimp only
  set C_B : ℝ := ∑ i ∈ B, (S.arm i)⁻¹
  set C_Bc : ℝ := ∑ j ∈ Bᶜ, (S.arm j)⁻¹
  have hsum : C_B + C_Bc = S.effResistance⁻¹ := by
    unfold WeightedStar.effResistance
    rw [inv_inv]
    exact Finset.sum_add_sum_compl B (fun i => (S.arm i)⁻¹)
  obtain ⟨i₀, hi₀⟩ := hB
  obtain ⟨j₀, hj₀⟩ := hBc
  have hCB_pos : 0 < C_B := by
    have hle := Finset.single_le_sum (fun i _ => inv_nonneg.mpr (S.harm_pos i).le) hi₀
    linarith [inv_pos.mpr (S.harm_pos i₀)]
  have hCBc_pos : 0 < C_Bc := by
    have hle := Finset.single_le_sum (fun j _ => inv_nonneg.mpr (S.harm_pos j).le) hj₀
    linarith [inv_pos.mpr (S.harm_pos j₀)]
  have hden_pos : 0 < 1 + σ2 * (C_B + C_Bc) := by positivity
  have hgt1 : 1 < ((1 + σ2 * C_B) * (1 + σ2 * C_Bc)) / (1 + σ2 * (C_B + C_Bc)) := by
    rw [one_lt_div hden_pos]
    have hprod : 0 < σ2 ^ 2 * C_B * C_Bc := by positivity
    nlinarith
  exact ⟨hsum, hCB_pos, hCBc_pos, mul_pos (by norm_num) (Real.log_pos hgt1)⟩

/-- Precision formula `(σ⁻² + R_eff(O, ∂S)⁻¹)⁻¹` (read, for `σ² > 0`, as the conditional posterior
variance `Var(X_O | Y)` of `X_O ~ N(0, σ²)` given leaf observations `Y_i = X_O + ε_i` with
`ε_i ~ N(0, a_i)`). -/
def starPosteriorVar {k : ℕ} (S : WeightedStar k) (σ2 : ℝ) : ℝ :=
  (σ2⁻¹ + S.effResistance⁻¹)⁻¹

/-- **Algebraic Rewrite and Large-`σ²` Limit of `starPosteriorVar`:**
for `1 ≤ k` and `σ² > 0`, `starPosteriorVar S σ²` rewrites as `σ² R_eff / (σ² + R_eff)` and lies
strictly in `(0, R_eff)`, and as `σ² → ∞` it converges to `R_eff(O, ∂S)` (read as the
Schur-complement posterior variance and massless / unpinned GFF limit; at `σ² = 0`, Lean's `0⁻¹ = 0`
convention makes the finite-value rewrite invalid for `k ≥ 1`). -/
theorem star_posteriorVar_tendsto_effResistance {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    (∀ σ2 : ℝ, 0 < σ2 →
      starPosteriorVar S σ2 = σ2 * S.effResistance / (σ2 + S.effResistance) ∧
      0 < starPosteriorVar S σ2 ∧
      starPosteriorVar S σ2 < S.effResistance) ∧
    Tendsto (fun σ2 : ℝ => starPosteriorVar S σ2) atTop (nhds S.effResistance) := by
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hform : ∀ σ2 : ℝ, 0 < σ2 →
      starPosteriorVar S σ2 = σ2 * S.effResistance / (σ2 + S.effResistance) := fun σ2 hσ => by
    unfold starPosteriorVar
    have hden : 0 < σ2 + S.effResistance := by linarith
    field_simp [hσ.ne', hRpos.ne', hden.ne']; ring
  refine ⟨fun σ2 hσ => ?_, ?_⟩
  · rw [hform σ2 hσ]
    have hden : 0 < σ2 + S.effResistance := by linarith
    refine ⟨rfl, by positivity, ?_⟩
    rw [div_lt_iff₀ hden]
    nlinarith
  · have hinv0 : Tendsto (fun σ2 : ℝ => σ2⁻¹) atTop (nhds (0 : ℝ)) := tendsto_inv_atTop_zero
    have hadd : Tendsto (fun σ2 : ℝ => σ2⁻¹ + S.effResistance⁻¹) atTop
        (nhds (0 + S.effResistance⁻¹)) := hinv0.add tendsto_const_nhds
    rw [zero_add] at hadd
    have hinv := hadd.inv₀ (inv_ne_zero hRpos.ne')
    simpa [starPosteriorVar, inv_inv] using hinv

/-- **Peschel Free-Boson Hub Symplectic Eigenvalue Squared on the Uniform `k`-Leg Star**
(Peschel 2003, *J. Phys. A* 36, L205; Audenaert et al. 2002, *Phys. Rev. A* 66, 042327):
for harmonic oscillators on `S_k` with spring stiffness `c ≥ 0` and mass `m > 0`,
`ω₀ = m` and `ω_opt = √((k + 1) c + m²)`, the hub covariance product `ν_O² = Q_{OO} P_{OO}` is
explicitly `1/4 + (k / (4 (k + 1)²)) (√(ω_opt / m) - √(m / ω_opt))²`. -/
def peschelHubSympSq (k : ℕ) (c m : ℝ) : ℝ :=
  let ω₀ := m
  let ω₁ := Real.sqrt (((k : ℝ) + 1) * c + m ^ 2)
  ((1 / 2) * (1 / (((k : ℝ) + 1) * ω₀) + (k : ℝ) / (((k : ℝ) + 1) * ω₁))) *
  ((1 / 2) * (ω₀ / ((k : ℝ) + 1) + (k : ℝ) * ω₁ / ((k : ℝ) + 1)))

/-- **Closed-Form Evaluation and Equality Criterion for `peschelHubSympSq`:**
for `k ≥ 1`, `c ≥ 0`, `m > 0`, proves the scalar identity
`peschelHubSympSq k c m = 1/4 + (k / (4 (k + 1)²)) (√(ω₁ / m) - √(m / ω₁))² ≥ 1/4` and
`peschelHubSympSq k c m = 1/4 ↔ c = 0` (interpreted in the Peschel free-boson star model as the
hub symplectic eigenvalue squared and product-state / unentangled criterion). -/
theorem peschel_hub_symplectic_closed_form {k : ℕ} (hk : 1 ≤ k) {c m : ℝ}
    (hc : 0 ≤ c) (hm : 0 < m) :
    let ω₁ := Real.sqrt (((k : ℝ) + 1) * c + m ^ 2)
    peschelHubSympSq k c m =
      1 / 4 + (k : ℝ) / (4 * ((k : ℝ) + 1) ^ 2) *
        (Real.sqrt (ω₁ / m) - Real.sqrt (m / ω₁)) ^ 2 ∧
    1 / 4 ≤ peschelHubSympSq k c m ∧
    (peschelHubSympSq k c m = 1 / 4 ↔ c = 0) := by
  dsimp only
  set ω₁ := Real.sqrt (((k : ℝ) + 1) * c + m ^ 2)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have harg_pos : 0 < ((k : ℝ) + 1) * c + m ^ 2 := by positivity
  have hω₁_pos : 0 < ω₁ := Real.sqrt_pos.mpr harg_pos
  have hsq_diff : (Real.sqrt (ω₁ / m) - Real.sqrt (m / ω₁)) ^ 2 = ω₁ / m + m / ω₁ - 2 := by
    have hprod : Real.sqrt (ω₁ / m) * Real.sqrt (m / ω₁) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg hω₁_pos.le hm.le)]
      have : ω₁ / m * (m / ω₁) = 1 := by field_simp [hm.ne', hω₁_pos.ne']
      rw [this, Real.sqrt_one]
    calc
      (Real.sqrt (ω₁ / m) - Real.sqrt (m / ω₁)) ^ 2
          = (Real.sqrt (ω₁ / m)) ^ 2 + (Real.sqrt (m / ω₁)) ^ 2 -
              2 * (Real.sqrt (ω₁ / m) * Real.sqrt (m / ω₁)) := by ring
      _ = ω₁ / m + m / ω₁ - 2 := by
            rw [Real.sq_sqrt (div_nonneg hω₁_pos.le hm.le),
              Real.sq_sqrt (div_nonneg hm.le hω₁_pos.le), hprod]; ring
  have hclosed : peschelHubSympSq k c m =
      1 / 4 + (k : ℝ) / (4 * ((k : ℝ) + 1) ^ 2) *
        (Real.sqrt (ω₁ / m) - Real.sqrt (m / ω₁)) ^ 2 := by
    rw [hsq_diff]
    unfold peschelHubSympSq
    dsimp only
    field_simp [hk1_pos.ne', hm.ne', hω₁_pos.ne']
    ring
  have hge : 1 / 4 ≤ peschelHubSympSq k c m := by
    rw [hclosed]
    have hnn : 0 ≤ (k : ℝ) / (4 * ((k : ℝ) + 1) ^ 2) *
        (Real.sqrt (ω₁ / m) - Real.sqrt (m / ω₁)) ^ 2 := by positivity
    linarith
  refine ⟨hclosed, hge, ?_⟩
  rw [hclosed]
  have hcoeff_pos : 0 < (k : ℝ) / (4 * ((k : ℝ) + 1) ^ 2) := by positivity
  constructor
  · intro heq
    have hzero : (Real.sqrt (ω₁ / m) - Real.sqrt (m / ω₁)) ^ 2 = 0 := by nlinarith
    have hdiff0 : Real.sqrt (ω₁ / m) = Real.sqrt (m / ω₁) := by linarith [sq_eq_zero_iff.mp hzero]
    have hsq : ω₁ / m = m / ω₁ := by
      have := congrArg (fun x => x ^ 2) hdiff0
      rwa [Real.sq_sqrt (div_nonneg hω₁_pos.le hm.le),
        Real.sq_sqrt (div_nonneg hm.le hω₁_pos.le)] at this
    have hω_eq_m : ω₁ = m := by
      have hmul : ω₁ ^ 2 = m ^ 2 := by
        have := (div_eq_div_iff hm.ne' hω₁_pos.ne').mp hsq
        nlinarith
      nlinarith [hω₁_pos, hm]
    have hωsq : ω₁ ^ 2 = ((k : ℝ) + 1) * c + m ^ 2 := Real.sq_sqrt harg_pos.le
    rw [hω_eq_m] at hωsq
    nlinarith [hk1_pos]
  · intro hc0
    have hωm : ω₁ = m := by
      simp [ω₁, hc0, Real.sqrt_sq hm.le]
    rw [hωm, div_self hm.ne', sub_self]
    ring

/-- Scale every arm of a `WeightedStar k` by a positive factor `λ > 0`. -/
def scaleStar {k : ℕ} (S : WeightedStar k) (lam : ℝ) (hlam : 0 < lam) : WeightedStar k where
  arm := fun i => lam * S.arm i
  harm_pos := fun i => mul_pos hlam (S.harm_pos i)

/-- **Obstruction 1 for Route (a) — Rescaling Obstruction for the Fixed-`σ²` Gaussian Star Channel:**
for `k ≥ 2`, `λ > 1`, and fixed `σ² > 0`, under arm rescaling `a ↦ λ a`:
1. `D_*^{(k)}(λ S) = λ D_*^{(k)}(S)` is positively 1-homogeneous and **strictly increases**;
2. The fixed-variance Gaussian star-channel mutual information `I_Gauss(λ S, σ²)` **strictly
   decreases** in `λ`.
Hence `D_*^{(k)}(S)` cannot coincide with this fixed-`σ²` Gaussian star-channel mutual information
across arm rescalings. -/
theorem gaussian_entropy_homogeneity_obstruction {k : ℕ} (hk : 2 ≤ k) (S : WeightedStar k)
    {lam σ2 : ℝ} (hlam : 1 < lam) (hσ : 0 < σ2) :
    let S' := scaleStar S lam (by linarith)
    S'.effResistance = lam * S.effResistance ∧
    S'.harmonicRate = lam * S.harmonicRate ∧
    S.harmonicRate < S'.harmonicRate ∧
    (gaussH (starObsCov S' σ2) - gaussH (starLeafCov S')) <
      (gaussH (starObsCov S σ2) - gaussH (starLeafCov S)) := by
  dsimp only
  have hlam_pos : 0 < lam := by linarith
  set S' := scaleStar S lam hlam_pos
  have hRpos : 0 < S.effResistance := S.effResistance_pos (by omega)
  have hHpos : 0 < S.harmonicRate := (S.harmonicRate_bounds hk).2.2.1
  have hR' : S'.effResistance = lam * S.effResistance := by
    unfold WeightedStar.effResistance S' scaleStar
    dsimp only
    simp_rw [mul_inv, ← Finset.mul_sum, mul_inv, inv_inv]
  have hW' : S'.totalWeight = lam * S.totalWeight := by
    unfold WeightedStar.totalWeight S' scaleStar
    dsimp only
    rw [← Finset.mul_sum]
  have hH' : S'.harmonicRate = lam * S.harmonicRate := by
    unfold WeightedStar.harmonicRate
    rw [hW', hR']; ring
  have hHlt : S.harmonicRate < S'.harmonicRate := by
    rw [hH']; nlinarith
  have hIlt : (gaussH (starObsCov S' σ2) - gaussH (starLeafCov S')) <
      (gaussH (starObsCov S σ2) - gaussH (starLeafCov S)) := by
    rw [star_gaussian_hub_mutualInfo (by omega) S' hσ,
      star_gaussian_hub_mutualInfo (by omega) S hσ, hR']
    have h1 : 0 < 1 + σ2 / (lam * S.effResistance) := by positivity
    have h2 : 1 + σ2 / (lam * S.effResistance) < 1 + σ2 / S.effResistance := by
      have hdiv : σ2 / (lam * S.effResistance) < σ2 / S.effResistance := by
        rw [div_lt_div_iff₀ (mul_pos hlam_pos hRpos) hRpos]
        nlinarith [mul_pos hσ hRpos]
      linarith
    have hlog := Real.log_lt_log h1 h2
    linarith
  exact ⟨hR', hH', hHlt, hIlt⟩

/-- **Obstruction 2 for Route (a) — Single-Copy `ℓ²` Spectral Projection Obstruction:**
for every `k ≥ 2` and every `ℓ²`-unit vector `v : Fin k → ℂ` (`∑_i ‖v_i‖² = 1`),
`R_eff(O, ∂S) < ∑_i a_i ‖v_i‖²`, so subtracting `⟨v | diag(a) | v⟩` from `W(S)` strictly
undershoots `D_*^{(k)}(S)` (on uniform stars it gives `MultiCut = (k - 1) w`, ratio `2k/(k-1)`).
Thus a single-copy diagonal `ℓ²` state expectation cannot match `R_eff(O, ∂S)`; `ℓ¹`-normalized
flux (`∑ θ_i = 1`) and quadratic collision weights are alternatives that do. -/
theorem single_copy_l2_projection_obstruction {k : ℕ} (hk : 2 ≤ k) (S : WeightedStar k)
    (v : Fin k → ℂ) (hunit : (∑ i : Fin k, ‖v i‖ ^ 2) = 1) :
    S.effResistance < ∑ i : Fin k, S.arm i * ‖v i‖ ^ 2 ∧
    S.totalWeight - (∑ i : Fin k, S.arm i * ‖v i‖ ^ 2) < S.harmonicRate := by
  have hlt_all : ∀ i : Fin k, S.effResistance < S.arm i := fun i =>
    (star_three_way_flow_hierarchy hk S i).2.1
  have hex : ∃ i₀ : Fin k, 0 < ‖v i₀‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have h0 : (∑ i : Fin k, ‖v i‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (sq_nonneg _)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hlt : (∑ i : Fin k, S.effResistance * ‖v i‖ ^ 2) < ∑ i : Fin k, S.arm i * ‖v i‖ ^ 2 := by
    refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (hlt_all i).le (sq_nonneg _)) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hlt_all i₀) hi₀⟩
  rw [← Finset.mul_sum, hunit, mul_one] at hlt
  unfold WeightedStar.harmonicRate
  exact ⟨hlt, by linarith⟩

end GaussianRoute

/-! ## Section 3: Route (b) — Reversible Walk, Commute Time, Pólya Tree Transience, and Quantum Walk vs. Pinched Shadow -/

section WalkRoute

/-- Reversible random walk transition kernel on `WeightedStar k` (`Option (Fin k)`):
from hub `none` to leaf `some i` with weight `θ*_i = R_eff / a_i`; from leaf `some i` to
hub `none` with weight `1` (row-stochastic probability kernel when `k ≥ 1`). -/
def starTransition {k : ℕ} (S : WeightedStar k) (u v : Option (Fin k)) : ℝ :=
  match u, v with
  | none, some i => ohmSplit S i
  | some _, none => 1
  | _, _ => 0

/-- Candidate stationary distribution of the reversible star walk on `WeightedStar k`:
`μ(O) = 1/2`, `μ(i) = θ*_i / 2` (sums to `1` and satisfies detailed balance when `k ≥ 1`). -/
def starStationary {k : ℕ} (S : WeightedStar k) (u : Option (Fin k)) : ℝ :=
  match u with
  | none => 1 / 2
  | some i => ohmSplit S i / 2

/-- **Reversibility (Detailed Balance) of the Star Transition Kernel (`k ≥ 1`):**
`starTransition S` is entrywise nonnegative and row-stochastic, `starStationary S` sums to `1`,
and `μ(u) P(u, v) = μ(v) P(v, u)` for all vertices `u, v`. -/
theorem star_walk_reversible {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    (∀ u v, 0 ≤ starTransition S u v) ∧
    (∀ u, (∑ v : Option (Fin k), starTransition S u v) = 1) ∧
    (∑ u : Option (Fin k), starStationary S u) = 1 ∧
    (∀ u v, starStationary S u * starTransition S u v =
      starStationary S v * starTransition S v u) := by
  have hprops := ohmSplit_props hk S
  refine ⟨fun u v => ?_, fun u => ?_, ?_, fun u v => ?_⟩
  · cases u <;> cases v <;> simp [starTransition]
    exact (hprops.1 _).le
  · cases u with
    | none =>
      simp [starTransition, Fintype.sum_option, hprops.2.1]
    | some i =>
      simp [starTransition, Fintype.sum_option]
  · simp [starStationary, Fintype.sum_option, ← Finset.sum_div, hprops.2.1]
    ring
  · cases u <;> cases v <;> simp [starStationary, starTransition]
    · ring
    · ring

/-- Candidate hitting-time formula from hub `O` to leaf `i` for the reversible star walk (`k ≥ 1`):
`H(O, i) = 2 C a_i - 1 = 2 / θ*_i - 1`. -/
def starHitHubToLeaf {k : ℕ} (S : WeightedStar k) (i : Fin k) : ℝ :=
  2 * S.effResistance⁻¹ * S.arm i - 1

/-- **First-Step Hitting-Time Recurrence & Algebraic Commute-Time Identities (Chandra et al. 1996;
Doyle–Snell 1984; Lyons–Peres 2016):**
for `k ≥ 1`, verifies that the stipulated candidate formula `H(O, i) = starHitHubToLeaf S i`
satisfies:
1. The first-step recurrence `H(O, i) = θ*_i · 1 + ∑_{j ≠ i} θ*_j · (2 + H(O, i))`;
2. The hub-to-leaf commute identity `H(O, i) + 1 = 2 C a_i` (`C = R_eff(O, ∂S)⁻¹`);
3. For `i ≠ j`, the leaf-to-leaf commute identity `(1 + H(O, j)) + (1 + H(O, i)) = 2 C d(i, j)`.
(Equating `starHitHubToLeaf` to the hitting-time expectation of a stochastic process is the
Markov-chain interpretation, not constructed from a probability space here.) -/
theorem star_walk_hitting_and_commute {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    (∀ i : Fin k,
      starHitHubToLeaf S i =
        ohmSplit S i * 1 +
          ∑ j ∈ ({i} : Finset (Fin k))ᶜ, ohmSplit S j * (2 + starHitHubToLeaf S i)) ∧
    (∀ i : Fin k, starHitHubToLeaf S i + 1 = 2 * S.effResistance⁻¹ * S.arm i) ∧
    (∀ i j : Fin k, i ≠ j →
      (1 + starHitHubToLeaf S j) + (1 + starHitHubToLeaf S i) =
        2 * S.effResistance⁻¹ * S.leafDist i j) := by
  have hsum : (∑ j : Fin k, ohmSplit S j) = 1 := (ohmSplit_props hk S).2.1
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  refine ⟨fun i => ?_, fun i => by unfold starHitHubToLeaf; ring, fun i j hij => ?_⟩
  · have hcompl : (∑ j ∈ ({i} : Finset (Fin k))ᶜ, ohmSplit S j) = 1 - ohmSplit S i := by
      have hpart := Finset.sum_add_sum_compl ({i} : Finset (Fin k)) (ohmSplit S)
      rw [Finset.sum_singleton, hsum] at hpart
      linarith
    rw [← Finset.sum_mul, hcompl]
    unfold starHitHubToLeaf ohmSplit
    have hai : S.arm i ≠ 0 := (S.harm_pos i).ne'
    field_simp [hRpos.ne', hai]
    ring
  · unfold starHitHubToLeaf WeightedStar.leafDist
    simp only [hij, ↓reduceIte]
    ring

/-- **Subdivided Star Candidate Escape, Exit-Time, and Commute Identities (`|E| = W(S)`):**
for `k ≥ 1` and integer arm subdivisions `m_i ≥ 1` (defining a star `S` with `W(S) = ∑ m_i`),
verifies that the stipulated candidate formulas `p_esc = (1/k) ∑ m_i⁻¹`, `H_exit = W(S) R_eff`,
and `κ_bdry = 2 W(S) R_eff` satisfy:
1. `p_esc = 1 / (k R_eff(O, ∂S))`;
2. `p_esc⁻¹ = k R_eff(O, ∂S)` (interpreted as expected hub visits before hitting `∂S`);
3. The discrete harmonic exit-time recurrence
   `H_exit = 1 + (1/k) ∑_i (H_exit (1 - 1/m_i) + (m_i - 1))`;
4. `κ_bdry / (2 W(S)) = R_eff(O, ∂S)` and `W(S) - κ_bdry / (2 W(S)) = D_*^{(k)}(S)`.
(Interpreting `p_esc`, `H_exit`, `κ_bdry` as stochastic escape probability, exit time, and commute
time of the simple random walk on the subdivided star is the Markov-chain reading.) -/
theorem subdivided_star_commute_and_escape {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ)
    (hm : ∀ i, 1 ≤ m i) :
    let S : WeightedStar k :=
      { arm := fun i => (m i : ℝ)
        harm_pos := fun i => by exact_mod_cast (show 0 < m i by have := hm i; omega) }
    let p_esc : ℝ := (1 / (k : ℝ)) * ∑ i : Fin k, ((m i : ℝ))⁻¹
    let H_exit : ℝ := S.totalWeight * S.effResistance
    let κ_bdry : ℝ := 2 * S.totalWeight * S.effResistance
    p_esc = 1 / ((k : ℝ) * S.effResistance) ∧
    p_esc⁻¹ = (k : ℝ) * S.effResistance ∧
    H_exit = 1 + (1 / (k : ℝ)) *
      ∑ i : Fin k, (H_exit * (1 - ((m i : ℝ))⁻¹) + ((m i : ℝ) - 1)) ∧
    κ_bdry / (2 * S.totalWeight) = S.effResistance ∧
    S.totalWeight - κ_bdry / (2 * S.totalWeight) = S.harmonicRate := by
  dsimp only
  set S : WeightedStar k :=
    { arm := fun i => (m i : ℝ)
      harm_pos := fun i => by exact_mod_cast (show 0 < m i by have := hm i; omega) }
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hWpos : 0 < S.totalWeight := S.totalWeight_pos hk
  have hC : (∑ i : Fin k, ((m i : ℝ))⁻¹) = S.effResistance⁻¹ := by
    unfold WeightedStar.effResistance S; dsimp only; rw [inv_inv]
  have hpesc : (1 / (k : ℝ)) * ∑ i : Fin k, ((m i : ℝ))⁻¹ = 1 / ((k : ℝ) * S.effResistance) := by
    rw [hC]; field_simp [hk_pos.ne', hRpos.ne']
  have hG : ((1 / (k : ℝ)) * ∑ i : Fin k, ((m i : ℝ))⁻¹)⁻¹ = (k : ℝ) * S.effResistance := by
    rw [hpesc, one_div, inv_inv]
  have hH : S.totalWeight * S.effResistance =
      1 + (1 / (k : ℝ)) *
        ∑ i : Fin k, (S.totalWeight * S.effResistance * (1 - ((m i : ℝ))⁻¹) + ((m i : ℝ) - 1)) := by
    have hsum1 : (∑ _i : Fin k, (1 : ℝ)) = (k : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hinner :
        (∑ i : Fin k, (S.totalWeight * S.effResistance * (1 - ((m i : ℝ))⁻¹) + ((m i : ℝ) - 1))) =
          (k : ℝ) * (S.totalWeight * S.effResistance) - S.totalWeight + (S.totalWeight - (k : ℝ)) := by
      have hterm : ∀ i : Fin k,
          S.totalWeight * S.effResistance * (1 - ((m i : ℝ))⁻¹) + ((m i : ℝ) - 1) =
            S.totalWeight * S.effResistance - S.totalWeight * S.effResistance * ((m i : ℝ))⁻¹ +
              ((m i : ℝ) - 1) := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hC]
      have hcancel : S.totalWeight * S.effResistance * S.effResistance⁻¹ = S.totalWeight := by
        field_simp [hRpos.ne']
      have hWsum : (∑ i : Fin k, (m i : ℝ)) = S.totalWeight := rfl
      rw [hcancel, hWsum, mul_one]
      ring
    rw [hinner]
    field_simp [hk_pos.ne']
    ring
  have hκ : 2 * S.totalWeight * S.effResistance / (2 * S.totalWeight) = S.effResistance := by
    field_simp [hWpos.ne']
  exact ⟨hpesc, hG, hH, hκ, by rw [hκ]; rfl⟩

/-- Hub-to-`r`-sphere effective resistance of a `k`-regular Cayley tree (`k ≥ 2`) with unit
edge resistances: `R_eff(O, ∂B_r) = ∑_{t=0}^{r-1} 1 / (k (k - 1)^t)`. -/
def cayleyTreeResistance (k r : ℕ) : ℝ :=
  ∑ t ∈ Finset.range r, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) ^ t)

/-- **Cayley-Tree Resistance Formulas & `Unification.Polya` Link:**
1. At `k = 2`, proves `cayleyTreeResistance 2 r = r / 2` for all `r` together with
   `¬ Summable Polya.oneDimReturn` (electrical interpretation: unbounded resistance to infinity /
   recurrence of the 1D walk);
2. For every branching degree `k ≥ 3`, proves
   `cayleyTreeResistance k r = ((k - 1) / (k (k - 2))) (1 - (k - 1)⁻ʳ) < R_∞` and convergence to
   `R_∞ = (k - 1) / (k (k - 2))` as `r → ∞` (`= 2/3` at `k = 3`; electrical interpretation: finite
   resistance to infinity / transience of the branching-tree walk, without formalizing the
   branching-tree stochastic process or a formal `Tendsto ... atTop` statement at `k = 2`). -/
theorem polya_cayley_tree_recurrence_vs_transience :
    (∀ r : ℕ, cayleyTreeResistance 2 r = (r : ℝ) / 2) ∧
    (¬ Summable Polya.oneDimReturn) ∧
    (∀ k : ℕ, 3 ≤ k →
      let R_inf : ℝ := ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2))
      (∀ r : ℕ, cayleyTreeResistance k r = R_inf * (1 - ((k : ℝ) - 1)⁻¹ ^ r)) ∧
      (∀ r : ℕ, cayleyTreeResistance k r < R_inf) ∧
      Tendsto (fun r : ℕ => cayleyTreeResistance k r) atTop (nhds R_inf)) ∧
    (∀ r : ℕ, cayleyTreeResistance 3 r = (2 : ℝ) / 3 * (1 - ((1 : ℝ) / 2) ^ r)) := by
  have hk2 : ∀ r : ℕ, cayleyTreeResistance 2 r = (r : ℝ) / 2 := fun r => by
    unfold cayleyTreeResistance
    simp only [Nat.cast_ofNat]
    have hterm : ∀ t ∈ Finset.range r,
        (1 : ℝ) / ((2 : ℝ) * ((2 : ℝ) - 1) ^ t) = (1 : ℝ) / 2 := fun t _ => by
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hbranch : ∀ k : ℕ, 3 ≤ k →
      let R_inf : ℝ := ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2))
      (∀ r : ℕ, cayleyTreeResistance k r = R_inf * (1 - ((k : ℝ) - 1)⁻¹ ^ r)) ∧
      (∀ r : ℕ, cayleyTreeResistance k r < R_inf) ∧
      Tendsto (fun r : ℕ => cayleyTreeResistance k r) atTop (nhds R_inf) := by
    intro k hk
    dsimp only
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
    set q : ℝ := ((k : ℝ) - 1)⁻¹
    have hq_pos : 0 < q := inv_pos.mpr hk1_pos
    have hq_lt1 : q < 1 := by
      unfold q
      rw [inv_lt_one₀ hk1_pos]
      linarith
    have hformula : ∀ r : ℕ, cayleyTreeResistance k r =
        ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2)) * (1 - q ^ r) := fun r => by
      unfold cayleyTreeResistance
      have hterm : ∀ t : ℕ,
          (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) ^ t) = (k : ℝ)⁻¹ * q ^ t := fun t => by
        unfold q; rw [inv_pow]; field_simp [hk_pos.ne', hk1_pos.ne']
      simp_rw [hterm, ← Finset.mul_sum]
      rw [geom_sum_eq hq_lt1.ne]
      have h1mq : 1 - q = ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
        unfold q; field_simp [hk1_pos.ne']; ring
      have hqm1 : q - 1 = -(((k : ℝ) - 2) / ((k : ℝ) - 1)) := by linarith
      rw [hqm1]
      field_simp [hk_pos.ne', hk1_pos.ne', hk2_pos.ne']
      ring
    have hlt : ∀ r : ℕ, cayleyTreeResistance k r < ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2)) := fun r => by
      rw [hformula r]
      have hRpos : 0 < ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2)) := by positivity
      have hqp : 0 < q ^ r := pow_pos hq_pos r
      nlinarith
    have htend : Tendsto (fun r : ℕ => cayleyTreeResistance k r) atTop
        (nhds (((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2)))) := by
      simp_rw [hformula]
      have h0 : Tendsto (fun r : ℕ => q ^ r) atTop (nhds (0 : ℝ)) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1
      have h1 : Tendsto (fun r : ℕ => 1 - q ^ r) atTop (nhds ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub h0
      have h2 := h1.const_mul (((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 2)))
      simpa using h2
    exact ⟨hformula, hlt, htend⟩
  refine ⟨hk2, Polya.not_summable_oneDimReturn, hbranch, fun r => ?_⟩
  have h3 := (hbranch 3 le_rfl).1 r
  norm_num at h3
  exact h3

/-! ### Coherent Continuous-Time Quantum Walk (CTQW) vs. Pinched Classical Shadow -/

/-- Continuous-time quantum walk Hamiltonian `H_A` on `WeightedStar k` with hub-to-leaf couplings
`g_i = √(a_i⁻¹)` (`|g_i|² = c_i = a_i⁻¹`). -/
def starWalkHam {k : ℕ} (S : WeightedStar k) : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
  Matrix.of fun u v =>
    match u, v with
    | none, some i => (Real.sqrt (S.arm i)⁻¹ : ℂ)
    | some i, none => (Real.sqrt (S.arm i)⁻¹ : ℂ)
    | _, _ => 0

/-- Exact coherent oscillation frequency of `starWalkHam S`:
`Ω = √(∑ a_i⁻¹) = √(R_eff(O, ∂S)⁻¹) = R_eff(O, ∂S)⁻¹/²`. -/
def walkFreq {k : ℕ} (S : WeightedStar k) : ℝ :=
  Real.sqrt S.effResistance⁻¹

/-- Bright boundary state `|b⟩ = ∑_i √(θ*_i) |i⟩` on `Fin k` (normalized when `k ≥ 1`). -/
def brightVec {k : ℕ} (S : WeightedStar k) : Fin k → ℂ :=
  fun i => (Real.sqrt (ohmSplit S i) : ℂ)

/-- Hub basis state `|O⟩` on `Option (Fin k)`. -/
def hubState {k : ℕ} : Option (Fin k) → ℂ :=
  fun u => match u with | none => 1 | some _ => 0

/-- Bright boundary state `|b⟩` lifted to `Option (Fin k)`. -/
def brightState {k : ℕ} (S : WeightedStar k) : Option (Fin k) → ℂ :=
  fun u => match u with | none => 0 | some i => brightVec S i

theorem walkFreq_sq {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    (walkFreq S) ^ 2 = S.effResistance⁻¹ ∧ 0 < walkFreq S := by
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  unfold walkFreq
  exact ⟨Real.sq_sqrt (inv_nonneg.mpr hRpos.le), Real.sqrt_pos.mpr (inv_pos.mpr hRpos)⟩

theorem starWalkHam_isHermitian {k : ℕ} (S : WeightedStar k) :
    (starWalkHam S).IsHermitian := by
  ext u v
  cases u <;> cases v <;> simp [starWalkHam]

theorem hubState_brightState_orthonormal {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    star (@hubState k) ⬝ᵥ (@hubState k) = 1 ∧
    star (brightState S) ⬝ᵥ brightState S = 1 ∧
    star (@hubState k) ⬝ᵥ brightState S = 0 ∧
    star (brightState S) ⬝ᵥ (@hubState k) = 0 := by
  have hprops := ohmSplit_props hk S
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dotProduct, hubState, Fintype.sum_option]
  · simp only [dotProduct, Pi.star_apply, brightState, brightVec, Fintype.sum_option, star_zero,
      mul_zero, zero_add]
    have hterm : ∀ i : Fin k,
        star (Real.sqrt (ohmSplit S i) : ℂ) * (Real.sqrt (ohmSplit S i) : ℂ) =
          (ohmSplit S i : ℂ) := fun i => by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hprops.1 i).le]
    simp_rw [hterm, ← Complex.ofReal_sum, hprops.2.1, Complex.ofReal_one]
  · simp [dotProduct, hubState, brightState, Fintype.sum_option]
  · simp [dotProduct, hubState, brightState, Fintype.sum_option]

/-- **Exact spectral action of `starWalkHam S`:**
`H_A |O⟩ = Ω |b⟩`, `H_A |b⟩ = Ω |O⟩`, and `H_A` annihilates every dark boundary vector
(which exists and is nonzero for every `k ≥ 2`, using additive cancellation `¬ ZeroSumFree ℂ`!). -/
theorem starWalkHam_action_and_dark_state {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    starWalkHam S *ᵥ (@hubState k) = (walkFreq S : ℂ) • brightState S ∧
    starWalkHam S *ᵥ brightState S = (walkFreq S : ℂ) • (@hubState k) ∧
    (∀ v : Option (Fin k) → ℂ, v none = 0 →
      (∑ i : Fin k, (Real.sqrt (S.arm i)⁻¹ : ℂ) * v (some i)) = 0 →
      starWalkHam S *ᵥ v = 0) ∧
    (2 ≤ k → ∃ d : Option (Fin k) → ℂ, d ≠ 0 ∧ d none = 0 ∧
      starWalkHam S *ᵥ d = 0) := by
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hprops := ohmSplit_props hk S
  have hfreq_pos : 0 < walkFreq S := (walkFreq_sq hk S).2
  have hsqrt_rel : ∀ i : Fin k,
      walkFreq S * Real.sqrt (ohmSplit S i) = Real.sqrt (S.arm i)⁻¹ := fun i => by
    unfold walkFreq ohmSplit
    rw [← Real.sqrt_mul (inv_nonneg.mpr hRpos.le)]
    congr 1
    field_simp [hRpos.ne', (S.harm_pos i).ne']
  have hH_hub : starWalkHam S *ᵥ (@hubState k) = (walkFreq S : ℂ) • brightState S := by
    ext u
    cases u with
    | none => simp [Matrix.mulVec, dotProduct, starWalkHam, hubState, brightState, Fintype.sum_option]
    | some i =>
      simp only [Matrix.mulVec, dotProduct, starWalkHam, hubState, brightState, brightVec,
        Fintype.sum_option, Matrix.of_apply, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
        Pi.smul_apply, smul_eq_mul]
      rw [← Complex.ofReal_mul, hsqrt_rel i]
  have hH_bright : starWalkHam S *ᵥ brightState S = (walkFreq S : ℂ) • (@hubState k) := by
    ext u
    cases u with
    | none =>
      simp only [Matrix.mulVec, dotProduct, starWalkHam, hubState, brightState, brightVec,
        Fintype.sum_option, Matrix.of_apply, mul_zero, zero_add, Pi.smul_apply, smul_eq_mul, mul_one]
      have hterm : ∀ i : Fin k,
          (Real.sqrt (S.arm i)⁻¹ : ℂ) * (Real.sqrt (ohmSplit S i) : ℂ) =
            ((walkFreq S * ohmSplit S i : ℝ) : ℂ) := fun i => by
        rw [← Complex.ofReal_mul, ← hsqrt_rel i, mul_assoc, Real.mul_self_sqrt (hprops.1 i).le]
      simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, hprops.2.1, mul_one]
    | some i =>
      simp [Matrix.mulVec, dotProduct, starWalkHam, hubState, brightState, Fintype.sum_option]
  have hdark : ∀ v : Option (Fin k) → ℂ, v none = 0 →
      (∑ i : Fin k, (Real.sqrt (S.arm i)⁻¹ : ℂ) * v (some i)) = 0 →
      starWalkHam S *ᵥ v = 0 := by
    intro v hv0 hsum0
    ext u
    cases u with
    | none =>
      simpa [Matrix.mulVec, dotProduct, starWalkHam, Fintype.sum_option, hv0] using hsum0
    | some i =>
      simp [Matrix.mulVec, dotProduct, starWalkHam, Fintype.sum_option, hv0]
  refine ⟨hH_hub, hH_bright, hdark, fun hk2 => ?_⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  let d : Option (Fin k) → ℂ := fun u =>
    match u with
    | none => 0
    | some i =>
      if i = i₀ then (Real.sqrt (S.arm i₁)⁻¹ : ℂ)
      else if i = i₁ then -(Real.sqrt (S.arm i₀)⁻¹ : ℂ)
      else 0
  have hd_ne : d ≠ 0 := by
    intro h0
    have hval := congrFun h0 (some i₀)
    simp only [d, ↓reduceIte, Pi.zero_apply, Complex.ofReal_eq_zero] at hval
    have hpos : 0 < Real.sqrt (S.arm i₁)⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr (S.harm_pos i₁))
    linarith
  have hd_sum : (∑ i : Fin k, (Real.sqrt (S.arm i)⁻¹ : ℂ) * d (some i)) = 0 := by
    rw [← Finset.sum_subset (s₁ := ({i₀, i₁} : Finset (Fin k))) (Finset.subset_univ _)]
    · rw [Finset.sum_pair h01]
      simp only [d, ↓reduceIte, h01.symm]
      ring
    · intro i _ hi
      have h1 : i ≠ i₀ := fun h => hi (by simp [h])
      have h2 : i ≠ i₁ := fun h => hi (by simp [h])
      simp [d, h1, h2]
  exact ⟨d, hd_ne, rfl, hdark d rfl hd_sum⟩

/-- Explicit unitary evolution operator `U(t) = exp(-i t H_A)` of the continuous-time quantum walk
on `WeightedStar k`, written directly in its `{|O⟩, |b⟩, dark}` spectral decomposition:
`U(t) = cos(Ω t) (|O⟩⟨O| + |b⟩⟨b|) - i sin(Ω t) (|O⟩⟨b| + |b⟩⟨O|) + (1 - |O⟩⟨O| - |b⟩⟨b|)`. -/
def starWalkEvolution {k : ℕ} (S : WeightedStar k) (t : ℝ) :
    Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
  let P_O : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (@hubState k) (star (@hubState k))
  let P_b : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (brightState S) (star (brightState S))
  let X_Ob : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (@hubState k) (star (brightState S)) +
    Matrix.vecMulVec (brightState S) (star (@hubState k))
  let Ω := walkFreq S
  (1 - (P_O + P_b)) +
    ((Real.cos (Ω * t) : ℂ) • (P_O + P_b) - (Complex.I * (Real.sin (Ω * t) : ℂ)) • X_Ob)

/-- Helper: matrix product of two rank-1 operators `(u vᴴ) * (w zᴴ) = (vᴴ · w) • (u zᴴ)`. -/
private lemma vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι]
    (u v w z : ι → ℂ) :
    Matrix.vecMulVec u v * Matrix.vecMulVec w z = (v ⬝ᵥ w) • Matrix.vecMulVec u z := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct]
  have hrew : (∑ x : ι, u a * v x * (w x * z b)) = (∑ x : ι, v x * w x) * (u a * z b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  exact hrew

/-- Helper: `starWalkHam S = Ω • (|O⟩⟨b| + |b⟩⟨O|)`. -/
private lemma starWalkHam_eq_rankTwo {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    starWalkHam S =
      (walkFreq S : ℂ) •
        (Matrix.vecMulVec (@hubState k) (star (brightState S)) +
         Matrix.vecMulVec (brightState S) (star (@hubState k))) := by
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hsqrt_rel : ∀ i : Fin k,
      walkFreq S * Real.sqrt (ohmSplit S i) = Real.sqrt (S.arm i)⁻¹ := fun i => by
    unfold walkFreq ohmSplit
    rw [← Real.sqrt_mul (inv_nonneg.mpr hRpos.le)]
    congr 1
    field_simp [hRpos.ne', (S.harm_pos i).ne']
  ext u v
  cases u <;> cases v
  · simp [starWalkHam, hubState, brightState, Matrix.vecMulVec_apply]
  · simp only [starWalkHam, hubState, brightState, brightVec, Matrix.of_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, smul_eq_mul, one_mul, zero_mul, add_zero,
      ← Complex.ofReal_mul, hsqrt_rel]
  · simp only [starWalkHam, hubState, brightState, brightVec, Matrix.of_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_one, star_zero, smul_eq_mul, mul_one, mul_zero, zero_add,
      ← Complex.ofReal_mul, hsqrt_rel]
  · simp [starWalkHam, hubState, brightState, Matrix.vecMulVec_apply]

/-- Helper: `(u vᵀ) *ᵥ w = (v · w) • u`. -/
private lemma vecMulVec_mulVec {ι : Type*} [Fintype ι] (u v w : ι → ℂ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Helper: abstract product law in the 2D `{Q, X}` algebra for the quantum walk evolution. -/
private lemma trig_algebra_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q X : Matrix ι ι ℂ) (hQQ : Q * Q = Q) (hQX : Q * X = X) (hXQ : X * Q = X) (hXX : X * X = Q)
    (cs ss ct st : ℂ) :
    ((1 - Q) + (cs • Q - (Complex.I * ss) • X)) *
      ((1 - Q) + (ct • Q - (Complex.I * st) • X)) =
      (1 - Q) + ((cs * ct - ss * st) • Q - (Complex.I * (ss * ct + cs * st)) • X) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
    hQQ, hQX, hXQ, hXX]
  have hI2 : Complex.I * st * (Complex.I * ss) = -(ss * st) := by
    calc Complex.I * st * (Complex.I * ss) = Complex.I ^ 2 * (ss * st) := by ring
      _ = -(ss * st) := by rw [Complex.I_sq]; ring
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    (1 : Matrix ι ι ℂ) u v - Q u v + (cs * Q u v - Complex.I * ss * X u v) -
        (Q u v - Q u v + (cs * Q u v - Complex.I * ss * X u v)) +
      (ct * (Q u v - Q u v + (cs * Q u v - Complex.I * ss * X u v)) -
        Complex.I * st * (X u v - X u v + (cs * X u v - Complex.I * ss * Q u v)))
        = (1 : Matrix ι ι ℂ) u v - Q u v +
            (cs * ct + Complex.I * st * (Complex.I * ss)) * Q u v -
            Complex.I * (ss * ct + cs * st) * X u v := by ring
    _ = (1 : Matrix ι ι ℂ) u v - Q u v +
          ((cs * ct - ss * st) * Q u v - Complex.I * (ss * ct + cs * st) * X u v) := by
          rw [hI2]; ring

/-- **Exact Coherent Quantum Walk Dynamics on `WeightedStar k`:**
for `1 ≤ k`, `U(t) = starWalkEvolution S t` satisfies:
1. `U(0) = 1`, group law `U(s) * U(t) = U(s + t)`, and unitarity `U(t) * U(t)ᴴ = 1 ∧ U(t)ᴴ * U(t) = 1`;
2. Exact Schrödinger ODE entrywise: `HasDerivAt (fun t => U(t) u v) ((-I) * (H_A * U(t)) u v) t`;
3. Exact hub evolution `U(t) |O⟩ = cos(Ω t) |O⟩ - i sin(Ω t) |b⟩`;
4. **Ballistic transfer:** at `t_Q = (π / 2) √R_eff`, `U(t_Q) |O⟩ = -i |b⟩` (complete transfer to
   the boundary in time `(π / 2) √R_eff`, compared with the classical diffusive exit scale
   `W · R_eff` in the subdivided integer-arm model of `subdivided_star_commute_and_escape`; by
   contrast, the unsubdivided weighted-star kernel `starTransition` exits the hub in one step). -/
theorem star_quantum_walk_exact_dynamics {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    starWalkEvolution S 0 = 1 ∧
    (∀ s t : ℝ, starWalkEvolution S s * starWalkEvolution S t = starWalkEvolution S (s + t)) ∧
    (∀ t : ℝ, starWalkEvolution S t * (starWalkEvolution S t)ᴴ = 1 ∧
      (starWalkEvolution S t)ᴴ * starWalkEvolution S t = 1) ∧
    (∀ (t : ℝ) (u v : Option (Fin k)),
      HasDerivAt (fun τ => starWalkEvolution S τ u v)
        ((-Complex.I) * (starWalkHam S * starWalkEvolution S t) u v) t) ∧
    (∀ t : ℝ, starWalkEvolution S t *ᵥ (@hubState k) =
      (Real.cos (walkFreq S * t) : ℂ) • (@hubState k) -
      (Complex.I * (Real.sin (walkFreq S * t) : ℂ)) • brightState S) ∧
    (starWalkEvolution S ((Real.pi / 2) * Real.sqrt S.effResistance) *ᵥ (@hubState k) =
      (-Complex.I) • brightState S) := by
  have horth := hubState_brightState_orthonormal hk S
  have hfreq := walkFreq_sq hk S
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  set P_O : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (@hubState k) (star (@hubState k))
  set P_b : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (brightState S) (star (brightState S))
  set Q : Matrix (Option (Fin k)) (Option (Fin k)) ℂ := P_O + P_b
  set X : Matrix (Option (Fin k)) (Option (Fin k)) ℂ :=
    Matrix.vecMulVec (@hubState k) (star (brightState S)) +
    Matrix.vecMulVec (brightState S) (star (@hubState k))
  have hPO_PO : P_O * P_O = P_O := by simp [P_O, vecMulVec_mul_vecMulVec, horth.1]
  have hPb_Pb : P_b * P_b = P_b := by simp [P_b, vecMulVec_mul_vecMulVec, horth.2.1]
  have hPO_Pb : P_O * P_b = 0 := by simp [P_O, P_b, vecMulVec_mul_vecMulVec, horth.2.2.1]
  have hPb_PO : P_b * P_O = 0 := by simp [P_O, P_b, vecMulVec_mul_vecMulVec, horth.2.2.2]
  have hQ_Q : Q * Q = Q := by
    simp [Q, Matrix.add_mul, Matrix.mul_add, hPO_PO, hPb_Pb, hPO_Pb, hPb_PO]
  have hQ_X : Q * X = X := by
    simp [Q, X, P_O, P_b, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec,
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2]
  have hX_Q : X * Q = X := by
    simp [Q, X, P_O, P_b, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec,
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2, add_comm]
  have hX_X : X * X = Q := by
    simp [Q, X, P_O, P_b, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec,
      horth.1, horth.2.1, horth.2.2.1, horth.2.2.2, add_comm]
  have hX_1mQ : X * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hX_Q, sub_self]
  have hQ_H : Qᴴ = Q := by
    ext u v
    simp [Q, P_O, P_b, Matrix.vecMulVec_apply, mul_comm]
  have hX_H : Xᴴ = X := by
    ext u v
    simp [X, Matrix.vecMulVec_apply, mul_comm, add_comm]
  have hU_eq : ∀ t : ℝ, starWalkEvolution S t =
      (1 - Q) + ((Real.cos (walkFreq S * t) : ℂ) • Q -
        (Complex.I * (Real.sin (walkFreq S * t) : ℂ)) • X) := fun _ => rfl
  have hU0 : starWalkEvolution S 0 = 1 := by
    rw [hU_eq 0]
    simp
  have hU_mul : ∀ s t : ℝ, starWalkEvolution S s * starWalkEvolution S t =
      starWalkEvolution S (s + t) := fun s t => by
    rw [hU_eq s, hU_eq t, hU_eq (s + t)]
    have hcos_add : (Real.cos (walkFreq S * (s + t)) : ℂ) =
        (Real.cos (walkFreq S * s) : ℂ) * (Real.cos (walkFreq S * t) : ℂ) -
        (Real.sin (walkFreq S * s) : ℂ) * (Real.sin (walkFreq S * t) : ℂ) := by
      have : walkFreq S * (s + t) = walkFreq S * s + walkFreq S * t := by ring
      rw [this, Real.cos_add]; push_cast; rfl
    have hsin_add : (Real.sin (walkFreq S * (s + t)) : ℂ) =
        (Real.sin (walkFreq S * s) : ℂ) * (Real.cos (walkFreq S * t) : ℂ) +
        (Real.cos (walkFreq S * s) : ℂ) * (Real.sin (walkFreq S * t) : ℂ) := by
      have : walkFreq S * (s + t) = walkFreq S * s + walkFreq S * t := by ring
      rw [this, Real.sin_add]; push_cast; rfl
    rw [hcos_add, hsin_add]
    exact trig_algebra_mul Q X hQ_Q hQ_X hX_Q hX_X _ _ _ _
  have hU_conj : ∀ t : ℝ, (starWalkEvolution S t)ᴴ = starWalkEvolution S (-t) := fun t => by
    rw [hU_eq t, hU_eq (-t)]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hQ_H, hX_H, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, Real.cos_neg, Real.sin_neg]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_neg]
    ring
  have hU_unit : ∀ t : ℝ, starWalkEvolution S t * (starWalkEvolution S t)ᴴ = 1 ∧
      (starWalkEvolution S t)ᴴ * starWalkEvolution S t = 1 := fun t => by
    rw [hU_conj t, hU_mul t (-t), hU_mul (-t) t, add_neg_cancel, neg_add_cancel, hU0]
    exact ⟨rfl, rfl⟩
  have hU_deriv : ∀ (t : ℝ) (u v : Option (Fin k)),
      HasDerivAt (fun τ => starWalkEvolution S τ u v)
        ((-Complex.I) * (starWalkHam S * starWalkEvolution S t) u v) t := by
    intro t u v
    have hHU : starWalkHam S * starWalkEvolution S t =
        (walkFreq S : ℂ) • ((Real.cos (walkFreq S * t) : ℂ) • X -
          (Complex.I * (Real.sin (walkFreq S * t) : ℂ)) • Q) := by
      have hH_X : starWalkHam S = (walkFreq S : ℂ) • X := starWalkHam_eq_rankTwo hk S
      rw [hH_X, hU_eq t, Matrix.smul_mul, Matrix.mul_add, hX_1mQ, zero_add,
        Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hX_Q, hX_X]
    have hRHS : (-Complex.I) * (starWalkHam S * starWalkEvolution S t) u v =
        ((-(Real.sin (walkFreq S * t) * walkFreq S) : ℝ) : ℂ) * Q u v -
          Complex.I * (((Real.cos (walkFreq S * t) * walkFreq S : ℝ) : ℂ) * X u v) := by
      rw [hHU]
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_mul]
      calc
        (-Complex.I) * ((walkFreq S : ℂ) * ((Real.cos (walkFreq S * t) : ℂ) * X u v -
            Complex.I * (Real.sin (walkFreq S * t) : ℂ) * Q u v))
            = Complex.I ^ 2 * ((walkFreq S : ℂ) * (Real.sin (walkFreq S * t) : ℂ) * Q u v) -
              Complex.I * ((walkFreq S : ℂ) * (Real.cos (walkFreq S * t) : ℂ) * X u v) := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hRHS]
    have hlin : HasDerivAt (fun τ : ℝ => walkFreq S * τ) (walkFreq S) t := by
      have h := (hasDerivAt_id t).const_mul (walkFreq S)
      simpa using h
    have hcosR : HasDerivAt (fun τ : ℝ => Real.cos (walkFreq S * τ))
        (-(Real.sin (walkFreq S * t) * walkFreq S)) t := by
      have h := (Real.hasDerivAt_cos (walkFreq S * t)).comp t hlin
      rw [neg_mul] at h
      exact h
    have hsinR : HasDerivAt (fun τ : ℝ => Real.sin (walkFreq S * τ))
        (Real.cos (walkFreq S * t) * walkFreq S) t :=
      (Real.hasDerivAt_sin (walkFreq S * t)).comp t hlin
    have hcosC : HasDerivAt (fun τ : ℝ => (Real.cos (walkFreq S * τ) : ℂ))
        ((-(Real.sin (walkFreq S * t) * walkFreq S) : ℝ) : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hcosR
    have hsinC : HasDerivAt (fun τ : ℝ => (Real.sin (walkFreq S * τ) : ℂ))
        (((Real.cos (walkFreq S * t) * walkFreq S : ℝ) : ℂ)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsinR
    have hterm1 : HasDerivAt (fun τ : ℝ => (Real.cos (walkFreq S * τ) : ℂ) * Q u v)
        (((-(Real.sin (walkFreq S * t) * walkFreq S) : ℝ) : ℂ) * Q u v) t :=
      hcosC.mul_const (Q u v)
    have hterm2 : HasDerivAt (fun τ : ℝ => Complex.I * ((Real.sin (walkFreq S * τ) : ℂ) * X u v))
        (Complex.I * (((Real.cos (walkFreq S * t) * walkFreq S : ℝ) : ℂ) * X u v)) t :=
      (hsinC.mul_const (X u v)).const_mul Complex.I
    have hcomb := (hterm1.sub hterm2).const_add ((1 - Q) u v)
    have hfun : (fun τ : ℝ => starWalkEvolution S τ u v) =
        (fun τ : ℝ => (1 - Q) u v +
          ((Real.cos (walkFreq S * τ) : ℂ) * Q u v -
            Complex.I * ((Real.sin (walkFreq S * τ) : ℂ) * X u v))) := by
      funext τ
      rw [hU_eq τ]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [hfun]
    exact hcomb
  have hU_hub : ∀ t : ℝ, starWalkEvolution S t *ᵥ (@hubState k) =
      (Real.cos (walkFreq S * t) : ℂ) • (@hubState k) -
      (Complex.I * (Real.sin (walkFreq S * t) : ℂ)) • brightState S := fun t => by
    have hPO_hub : P_O *ᵥ (@hubState k) = @hubState k := by
      simp [P_O, vecMulVec_mulVec, horth.1]
    have hPb_hub : P_b *ᵥ (@hubState k) = 0 := by
      simp [P_b, vecMulVec_mulVec, horth.2.2.2]
    have hQ_hub : Q *ᵥ (@hubState k) = @hubState k := by
      simp [Q, Matrix.add_mulVec, hPO_hub, hPb_hub]
    have hX_hub : X *ᵥ (@hubState k) = brightState S := by
      have h1 : Matrix.vecMulVec (@hubState k) (star (brightState S)) *ᵥ (@hubState k) = 0 := by
        simp [vecMulVec_mulVec, horth.2.2.2]
      have h2 : Matrix.vecMulVec (brightState S) (star (@hubState k)) *ᵥ (@hubState k) = brightState S := by
        simp [vecMulVec_mulVec, horth.1]
      simp [X, Matrix.add_mulVec, h1, h2]
    rw [hU_eq t, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, hQ_hub, hX_hub, sub_self, zero_add]
  have hballistic :
      starWalkEvolution S ((Real.pi / 2) * Real.sqrt S.effResistance) *ᵥ (@hubState k) =
        (-Complex.I) • brightState S := by
    rw [hU_hub]
    have harg : walkFreq S * ((Real.pi / 2) * Real.sqrt S.effResistance) = Real.pi / 2 := by
      unfold walkFreq
      rw [mul_left_comm, ← Real.sqrt_mul (inv_nonneg.mpr hRpos.le), inv_mul_cancel₀ hRpos.ne',
        Real.sqrt_one, mul_one]
    rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  exact ⟨hU0, hU_mul, hU_unit, hU_deriv, hU_hub, hballistic⟩

/-- Pure coherent bright boundary density matrix `ρ_b = |b⟩⟨b|` on `Fin k`. -/
def brightDensity {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    MeasurementAsErasure.DensityMatrix (Fin k) where
  mat := Matrix.vecMulVec (brightVec S) (star (brightVec S))
  posSemidef := by
    let colB : Matrix (Fin k) Unit ℂ := Matrix.of fun i _ => brightVec S i
    have heq : Matrix.vecMulVec (brightVec S) (star (brightVec S)) =
        colB * (1 : Matrix Unit Unit ℂ) * colBᴴ := by
      ext i j
      simp [Matrix.vecMulVec_apply, colB, Matrix.mul_apply]
    rw [heq]
    exact Matrix.PosSemidef.one.mul_mul_conjTranspose_same colB
  trace_eq_one := by
    have hprops := ohmSplit_props hk S
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, brightVec]
    have hterm : ∀ i : Fin k,
        (Real.sqrt (ohmSplit S i) : ℂ) * star (Real.sqrt (ohmSplit S i) : ℂ) =
          (ohmSplit S i : ℂ) := fun i => by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hprops.1 i).le]
    simp_rw [hterm, ← Complex.ofReal_sum, hprops.2.1, Complex.ofReal_one]

/-- **Pinching the Coherent Quantum Walk Recovers the Classical Walk and `R_eff(O, ∂S)`:**
pinching `ρ_b = |b⟩⟨b|` in the leaf basis (`MeasurementAsErasure.pinchDensity id`):
1. Yields the exact diagonal classical reversible-walk hub-exit distribution `diag(θ*)`;
2. Drops the arm-weighted purity from `Re Tr(A ρ_b²) = k · R_eff(O, ∂S)` (coherent) to
   `Re Tr(A (pinch ρ_b)²) = R_eff(O, ∂S)` (pinched classical shadow), a strict drop of
   `(k - 1) · R_eff(O, ∂S) > 0` for `k ≥ 2`;
3. For `k ≥ 2`, destroys strictly positive coherence (`0 < quantumRelEnt ρ_b (pinch ρ_b)`) and
   strictly reduces unweighted purity (`purity(pinch ρ_b) < 1 = purity(ρ_b)`). -/
theorem bright_pinch_recovers_classical_walk_and_effResistance {k : ℕ} (hk : 1 ≤ k)
    (S : WeightedStar k) :
    let ρ_b := brightDensity hk S
    let ρ_cl := MeasurementAsErasure.pinchDensity id ρ_b
    let A : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (S.arm i : ℂ))
    ρ_cl.mat = Matrix.diagonal (fun i => (ohmSplit S i : ℂ)) ∧
    ((A * (ρ_b.mat * ρ_b.mat)).trace).re = (k : ℝ) * S.effResistance ∧
    ((A * (ρ_cl.mat * ρ_cl.mat)).trace).re = S.effResistance ∧
    ((A * (ρ_b.mat * ρ_b.mat - ρ_cl.mat * ρ_cl.mat)).trace).re =
      ((k : ℝ) - 1) * S.effResistance ∧
    (2 ≤ k →
      MeasurementAsErasure.purity ρ_cl.mat < MeasurementAsErasure.purity ρ_b.mat ∧
      0 < MeasurementAsErasure.quantumRelEnt ρ_b ρ_cl) := by
  dsimp only
  set ρ_b := brightDensity hk S
  set ρ_cl := MeasurementAsErasure.pinchDensity id ρ_b
  set A : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (S.arm i : ℂ))
  have hprops := ohmSplit_props hk S
  have hRpos : 0 < S.effResistance := S.effResistance_pos hk
  have hcl_diag : ρ_cl.mat = Matrix.diagonal (fun i => (ohmSplit S i : ℂ)) := by
    ext i j
    simp only [ρ_cl, MeasurementAsErasure.pinchDensity_mat, MeasurementAsErasure.pinch_apply,
      id_eq, ρ_b, brightDensity, Matrix.vecMulVec_apply, Pi.star_apply, brightVec,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hprops.1 i).le]
    · simp [hij]
  have hρb_idem : ρ_b.mat * ρ_b.mat = ρ_b.mat := by
    change Matrix.vecMulVec (brightVec S) (star (brightVec S)) *
        Matrix.vecMulVec (brightVec S) (star (brightVec S)) =
      Matrix.vecMulVec (brightVec S) (star (brightVec S))
    rw [vecMulVec_mul_vecMulVec]
    have hnorm : star (brightVec S) ⬝ᵥ brightVec S = 1 := by
      simp only [dotProduct, Pi.star_apply, brightVec]
      have hterm : ∀ i : Fin k,
          star (Real.sqrt (ohmSplit S i) : ℂ) * (Real.sqrt (ohmSplit S i) : ℂ) =
            (ohmSplit S i : ℂ) := fun i => by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hprops.1 i).le]
      simp_rw [hterm, ← Complex.ofReal_sum, hprops.2.1, Complex.ofReal_one]
    rw [hnorm, one_smul]
  have htr_coh : ((A * (ρ_b.mat * ρ_b.mat)).trace).re = (k : ℝ) * S.effResistance := by
    rw [hρb_idem]
    simp only [A, ρ_b, brightDensity, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
      Matrix.vecMulVec_apply, Pi.star_apply, brightVec, Complex.re_sum]
    have hterm : ∀ i : Fin k,
        ((S.arm i : ℂ) * ((Real.sqrt (ohmSplit S i) : ℂ) *
          star (Real.sqrt (ohmSplit S i) : ℂ))).re = S.effResistance := fun i => by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hprops.1 i).le, ← Complex.ofReal_mul, Complex.ofReal_re]
      unfold ohmSplit
      field_simp [(S.harm_pos i).ne']
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htr_cl : ((A * (ρ_cl.mat * ρ_cl.mat)).trace).re = S.effResistance := by
    rw [hcl_diag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Complex.re_sum]
    have hterm : ∀ i : Fin k,
        ((S.arm i : ℂ) * ((ohmSplit S i : ℂ) * (ohmSplit S i : ℂ))).re =
          S.effResistance * ohmSplit S i := fun i => by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      unfold ohmSplit
      field_simp [(S.harm_pos i).ne']
    simp_rw [hterm, ← Finset.mul_sum, hprops.2.1, mul_one]
  have htr_diff : ((A * (ρ_b.mat * ρ_b.mat - ρ_cl.mat * ρ_cl.mat)).trace).re =
      ((k : ℝ) - 1) * S.effResistance := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, htr_coh, htr_cl]
    ring
  refine ⟨hcl_diag, htr_coh, htr_cl, htr_diff, fun hk2 => ?_⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hoff : ρ_b.mat i₀ i₁ ≠ 0 := by
    simp only [ρ_b, brightDensity, Matrix.vecMulVec_apply, Pi.star_apply, brightVec,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ne_eq, Complex.ofReal_eq_zero]
    have h1 : 0 < Real.sqrt (ohmSplit S i₀) := Real.sqrt_pos.mpr (hprops.1 i₀)
    have h2 : 0 < Real.sqrt (ohmSplit S i₁) := Real.sqrt_pos.mpr (hprops.1 i₁)
    positivity
  have hpurity : MeasurementAsErasure.purity ρ_cl.mat < MeasurementAsErasure.purity ρ_b.mat :=
    (MeasurementAsErasure.purity_pinch_lt_iff id ρ_b.isHermitian).mpr ⟨i₀, i₁, h01, hoff⟩
  have hrel : 0 < MeasurementAsErasure.quantumRelEnt ρ_b ρ_cl := by
    rw [← MeasurementAsErasure.vonNeumann_pinch_sub_eq_relEnt id ρ_b]
    have hlt := (MeasurementAsErasure.vonNeumann_pinch_gt_iff id ρ_b).mpr ⟨i₀, i₁, h01, hoff⟩
    linarith
  exact ⟨hpurity, hrel⟩

end WalkRoute

/-! ## Section 4: Unified Convergence of All Three Routes & Conditional Discharge of `WholeBranchingSpectralBridge` -/

section UnifiedDischarge

/-- **Five-Way Identity of the Finite-Tree Resistance Defect:**
on every `WeightedStar k` (`k ≥ 1`), all five quantities from Routes (a), (b), and (c) equal
`R_eff(O, ∂S)` identically:
1. Thomson minimum unit-flow dissipation `∑ a_i (θ*_i)²` (Route c);
2. Grounded-boundary GFF Green's function `G_{∂S}(O, O)` (Route a);
3. Massless GFF posterior variance limit `lim_{σ² → ∞} Var(X_O | Y)` (Route a);
4. Pinched quantum-walk bright-state arm-weighted purity `Re Tr(A (pinch ρ_b)²)` (Route b);
5. Hub-to-boundary parallel effective resistance `S.effResistance` (`WholeHyperbolic`). -/
theorem three_routes_identical_resistance_defect {k : ℕ} (hk : 1 ≤ k) (S : WeightedStar k) :
    let ρ_cl := MeasurementAsErasure.pinchDensity id (brightDensity hk S)
    let A : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => (S.arm i : ℂ))
    (∑ i : Fin k, S.arm i * (ohmSplit S i) ^ 2) = S.effResistance ∧
    gffHubGreen S = S.effResistance ∧
    Tendsto (fun σ2 : ℝ => starPosteriorVar S σ2) atTop (nhds S.effResistance) ∧
    ((A * (ρ_cl.mat * ρ_cl.mat)).trace).re = S.effResistance := by
  dsimp only
  refine ⟨((star_thomson_principle hk S (ohmSplit S) (ohmSplit_props hk S).2.1).2.2).mpr rfl,
    (gff_green_and_variance_difference S).1,
    (star_posteriorVar_tendsto_effResistance hk S).2,
    (bright_pinch_recovers_classical_walk_and_effResistance hk S).2.2.1⟩

/-- **Route (c) Conditional Premise (`ThomsonUnitFlowPrice`):**
a three-site pricing rule preserving pairwise tree resistances `d_{ij} = a_i + a_j` and saving
exactly one Thomson-optimal unit hub-to-boundary flow dissipation `∑ a_i (θ*_i)²` off `W(S)`. -/
structure ThomsonUnitFlowPrice where
  toGeom : WeightedStar 3 → TripodRecord.ThreeSiteGeometry
  hd₁₂ : ∀ S, (toGeom S).d₁₂ = S.arm 0 + S.arm 1
  hd₂₃ : ∀ S, (toGeom S).d₂₃ = S.arm 1 + S.arm 2
  hd₃₁ : ∀ S, (toGeom S).d₃₁ = S.arm 2 + S.arm 0
  hThomson : ∀ S, (toGeom S).sharedRate =
    S.totalWeight - ∑ i : Fin 3, S.arm i * (ohmSplit S i) ^ 2
  citation : String

/-- **Route (a) Conditional Premise (`GffVariancePrice`):**
a three-site pricing rule whose shared-label rate equals total pinned leaf variance minus the
grounded-boundary hub Green's function `Tr(Σ_leaf) - G_{∂S}(O, O)`. -/
structure GffVariancePrice where
  toGeom : WeightedStar 3 → TripodRecord.ThreeSiteGeometry
  hd₁₂ : ∀ S, (toGeom S).d₁₂ = S.arm 0 + S.arm 1
  hd₂₃ : ∀ S, (toGeom S).d₂₃ = S.arm 1 + S.arm 2
  hd₃₁ : ∀ S, (toGeom S).d₃₁ = S.arm 2 + S.arm 0
  hGff : ∀ S, (toGeom S).sharedRate = (starLeafCov S).trace - gffHubGreen S
  citation : String

/-- **Route (b) Conditional Premise (`WalkShadowPurityPrice`):**
a three-site pricing rule whose shared-label rate equals `W(S)` minus the arm-weighted purity
`Re Tr(A (pinch ρ_b)²)` of the pinched quantum-walk bright state. -/
structure WalkShadowPurityPrice where
  toGeom : WeightedStar 3 → TripodRecord.ThreeSiteGeometry
  hd₁₂ : ∀ S, (toGeom S).d₁₂ = S.arm 0 + S.arm 1
  hd₂₃ : ∀ S, (toGeom S).d₂₃ = S.arm 1 + S.arm 2
  hd₃₁ : ∀ S, (toGeom S).d₃₁ = S.arm 2 + S.arm 0
  hWalk : ∀ S, (toGeom S).sharedRate =
    S.totalWeight -
      ((Matrix.diagonal (fun i : Fin 3 => (S.arm i : ℂ)) *
        ((MeasurementAsErasure.pinchDensity id (brightDensity (by omega) S)).mat *
         (MeasurementAsErasure.pinchDensity id (brightDensity (by omega) S)).mat)).trace).re
  citation : String

/-- Any `ThomsonUnitFlowPrice` discharges `WholeHyperbolic.ResistanceAdjustedTreePrice`. -/
def resistancePrice_of_thomson (P : ThomsonUnitFlowPrice) :
    WholeHyperbolic.ResistanceAdjustedTreePrice where
  toGeom := P.toGeom
  hd₁₂ := P.hd₁₂
  hd₂₃ := P.hd₂₃
  hd₃₁ := P.hd₃₁
  hRate S := by
    rw [P.hThomson S, (three_routes_identical_resistance_defect (by omega) S).1]
  citation := P.citation

/-- Any `GffVariancePrice` discharges `WholeHyperbolic.ResistanceAdjustedTreePrice`. -/
def resistancePrice_of_gff (P : GffVariancePrice) :
    WholeHyperbolic.ResistanceAdjustedTreePrice where
  toGeom := P.toGeom
  hd₁₂ := P.hd₁₂
  hd₂₃ := P.hd₂₃
  hd₃₁ := P.hd₃₁
  hRate S := by
    rw [P.hGff S, (gff_green_and_variance_difference S).2.1,
      (gff_green_and_variance_difference S).1]
  citation := P.citation

/-- Any `WalkShadowPurityPrice` discharges `WholeHyperbolic.ResistanceAdjustedTreePrice`. -/
def resistancePrice_of_walkShadow (P : WalkShadowPurityPrice) :
    WholeHyperbolic.ResistanceAdjustedTreePrice where
  toGeom := P.toGeom
  hd₁₂ := P.hd₁₂
  hd₂₃ := P.hd₂₃
  hd₃₁ := P.hd₃₁
  hRate S := by
    rw [P.hWalk S, (three_routes_identical_resistance_defect (by omega) S).2.2.2]
  citation := P.citation

/-- Canonical finite-tree witness of `ThomsonUnitFlowPrice` (and hence of `ResistanceAdjustedTreePrice`
and `WholeBranchingSpectralBridge`). -/
def canonicalThomsonPrice : ThomsonUnitFlowPrice where
  toGeom S := WholeHyperbolic.weightedStarResistancePrice.toGeom S
  hd₁₂ _ := rfl
  hd₂₃ _ := rfl
  hd₃₁ _ := rfl
  hThomson S := by
    change S.harmonicRate = S.totalWeight - ∑ i : Fin 3, S.arm i * (ohmSplit S i) ^ 2
    rw [(three_routes_identical_resistance_defect (by omega) S).1]
    rfl
  citation :=
    "Thomson unit-flow dissipation witness: W(S) - min_{∑ θ = 1} P(θ) = W(S) - R_eff(O, ∂S)."

/-- **Unified Discharge Theorem (via `ThomsonUnitFlowPrice`):**
from `ThomsonUnitFlowPrice`, `TripodRecord.WholeBranchingSpectralBridge` is discharged and yields
the full whole-vs-record geometry separation (`2 < costRatio ≤ 9/4`, attained iff `a₁ = a₂ = a₃`,
vs. flat record ratio `2` and `ZeroSumFree` Boltzmann carrier vs. interfering `¬ ZeroSumFree ℂ`).
The same discharge follows for `GffVariancePrice` and `WalkShadowPurityPrice` by composing
`resistancePrice_of_gff` or `resistancePrice_of_walkShadow` with
`WholeHyperbolic.resistanceAdjusted_yields_whole_vs_record_separation`. -/
theorem thomson_price_discharges_whole_vs_record_separation
    (P : ThomsonUnitFlowPrice)
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    let R := resistancePrice_of_thomson P
    let bridge := WholeHyperbolic.wholeBranchingSpectralBridge_of_resistanceAdjusted R
    let c : TripodRecord.ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
    let gRec := c.toGeometry
    let gWhole := bridge.wholeGeom a₁ a₂ a₃ h₁ h₂ h₃
    (gRec.IsEuclideanFlat ∧ gRec.costRatio = 2) ∧
    (¬ gWhole.IsEuclideanFlat ∧
      gWhole.sharedRate < gRec.sharedRate ∧
      2 < gWhole.costRatio ∧
      gWhole.costRatio ≤ (9 : ℝ) / 4 ∧
      (gWhole.costRatio = (9 : ℝ) / 4 ↔ a₁ = a₂ ∧ a₂ = a₃)) ∧
    (¬ Dequantization.ZeroSumFree ℂ ∧
      Dequantization.ZeroSumFree (Dequantization.BoltzmannSemiring gRec.sharedRate gRec.hRatePos)) :=
  WholeHyperbolic.resistanceAdjusted_yields_whole_vs_record_separation
    (resistancePrice_of_thomson P) h₁ h₂ h₃

end UnifiedDischarge

end

end Unification.ResistanceWhole

/-! ## Axiom Verification (Standard Three Lean Axioms Only) -/

#print axioms Unification.ResistanceWhole.ElectricNetwork.dirichletEnergy_eq_dirichletForm
#print axioms Unification.ResistanceWhole.ElectricNetwork.dirichletEnergy_nonneg
#print axioms Unification.ResistanceWhole.ElectricNetwork.green_first_identity
#print axioms Unification.ResistanceWhole.ElectricNetwork.dirichletEnergy_eq_quadForm
#print axioms Unification.ResistanceWhole.ElectricNetwork.dirichlet_principle
#print axioms Unification.ResistanceWhole.ElectricNetwork.flowEnergy_nonneg
#print axioms Unification.ResistanceWhole.ElectricNetwork.ohmFlow_isFlow
#print axioms Unification.ResistanceWhole.ElectricNetwork.flowDiv_ohmFlow
#print axioms Unification.ResistanceWhole.ElectricNetwork.flowEnergy_ohmFlow
#print axioms Unification.ResistanceWhole.ElectricNetwork.tellegen_identity
#print axioms Unification.ResistanceWhole.ElectricNetwork.thomson_principle
#print axioms Unification.ResistanceWhole.ohmSplit_props
#print axioms Unification.ResistanceWhole.star_dirichlet_hub_grounded
#print axioms Unification.ResistanceWhole.star_thomson_principle
#print axioms Unification.ResistanceWhole.star_harmonicRate_variational
#print axioms Unification.ResistanceWhole.star_uniformFlow_thomson_ceiling
#print axioms Unification.ResistanceWhole.tripod_thomson_nine_fourths_ceiling
#print axioms Unification.ResistanceWhole.star_rayleigh_monotonicity
#print axioms Unification.ResistanceWhole.star_mesh_schur_complement
#print axioms Unification.ResistanceWhole.star_three_way_flow_hierarchy
#print axioms Unification.ResistanceWhole.star_pairwise_resistance_eq_leafDist
#print axioms Unification.ResistanceWhole.gff_green_and_variance_difference
#print axioms Unification.ResistanceWhole.starObsCov_det
#print axioms Unification.ResistanceWhole.star_gaussian_hub_mutualInfo
#print axioms Unification.ResistanceWhole.star_gaussian_cut_mutualInfo
#print axioms Unification.ResistanceWhole.star_posteriorVar_tendsto_effResistance
#print axioms Unification.ResistanceWhole.peschel_hub_symplectic_closed_form
#print axioms Unification.ResistanceWhole.gaussian_entropy_homogeneity_obstruction
#print axioms Unification.ResistanceWhole.single_copy_l2_projection_obstruction
#print axioms Unification.ResistanceWhole.star_walk_reversible
#print axioms Unification.ResistanceWhole.star_walk_hitting_and_commute
#print axioms Unification.ResistanceWhole.subdivided_star_commute_and_escape
#print axioms Unification.ResistanceWhole.polya_cayley_tree_recurrence_vs_transience
#print axioms Unification.ResistanceWhole.walkFreq_sq
#print axioms Unification.ResistanceWhole.starWalkHam_isHermitian
#print axioms Unification.ResistanceWhole.hubState_brightState_orthonormal
#print axioms Unification.ResistanceWhole.starWalkHam_action_and_dark_state
#print axioms Unification.ResistanceWhole.star_quantum_walk_exact_dynamics
#print axioms Unification.ResistanceWhole.bright_pinch_recovers_classical_walk_and_effResistance
#print axioms Unification.ResistanceWhole.three_routes_identical_resistance_defect
#print axioms Unification.ResistanceWhole.thomson_price_discharges_whole_vs_record_separation
