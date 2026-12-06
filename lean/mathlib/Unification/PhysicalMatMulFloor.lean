import Whole.ZeitlinHardness
import Unification.MidpointUnroll
import Unification.RecordPrice
import Unification.WriteResetCycle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Physical Matrix-Multiplication Heat Floor and Its Exact Scope

This module formalizes the smooth 2-jet simulation theorem, the `9/4` Landauer heat floor
under Premise P, its single-tick simultaneous-cut counterpart, and the companion negative
witness for reversible uncomputation with blank reuse.

## Scope stated plainly

The `9/4` Landauer heat floor proved here applies to:
1. **Smooth recorded processes (Premise P):** physical devices whose nonlinear couplings are
   `C²` (Peano 2-jet) binary interactions with free linear superposition, agreeing with
   `A * B` on a neighborhood of `(0, 0)` (or at the 2-jet level), where **each** nonlinear
   interaction writes a distinct fresh record on a steady finite-memory registrar with
   uniform binary cell resets (`RecordPrice.PhysicalRecordSet` + `UniformCellReset`).
2. **Simultaneous single-tick cuts (no time-multiplexing of blanks):** cuts where all `R`
   nonlinear products must occupy distinct record cells simultaneously (`cellOf_injective`)
   and no native blanks exist (each cell must be cleared from an unpredictable prior bit
   before the cut). Here the `9/4` spatial and heat floors hold **even if reversible
   uncomputation (`WriteResetCycle.unwrite_free`) is allowed afterwards**.

The `9/4` heat floor does **NOT** apply to:
3. **Slow reversible black-box multipliers with blank reuse:** when intermediate products
   are computed and reversibly uncomputed on `Src × Scratch` (`WriteResetCycle.unwrite_free`,
   zero forced heat) while reusing a bounded pool of blank scratch cells across time (as in
   an adiabatic reversible 2D Cannon systolic array), only the `n²` output registers of
   bit-width `p_out = 2b + ⌈log₂ n⌉` pay `WriteResetCycle.reset_costs`. The resulting exact
   Landauer heat `n² (2b + ⌈log₂ n⌉) k_B T ln 2` is strictly below `(1/2) (k_B T ln 2) n^(9/4)`
   for all sufficiently large `n` (`reversible_matmul_beats_nine_fourths`).

## Hypotheses kept explicit

- The external matrix-multiplication rank lower bound (`ω = 9/4`):
  `rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ)`
  is passed as an explicit theorem hypothesis, never postulated globally.
- Premise P is passed explicitly as `RecordPrice.PhysicalRecordSet` + `UniformCellReset`
  (in Section 2) or `SimultaneousCutRun` (in Section 4).
-/

namespace Unification.PhysicalMatMulFloor

open Finset Filter Topology
open scoped BigOperators

/-! ### Section 1: Commutative-Ring 2-Jet Circuits and Rank-2 Simulation -/

section AlgebraicJet

/-- Truncated `(s, t)` cross-jet in `K[s, t] / (s², t²)`, representing
    `val0 + s · linA + t · linB + s t · bilin`. -/
structure CrossJet (K : Type*) where
  /-- Constant `(0, 0)` term. -/
  val0 : K
  /-- First-order `s`-term (linear in `A`). -/
  linA : K
  /-- First-order `t`-term (linear in `B`). -/
  linB : K
  /-- Mixed `(1, 1)` cross-term (bilinear in `(A, B)`). -/
  bilin : K

/-- Evaluate the truncated 2-jet of any `C²` binary interaction
    `f(u, v) = c + α u + β v + a u² + b u v + d v²` in `K[s, t] / (s², t²)`.
    Notice that the mixed `s t` term satisfies the exact commutative-ring rank-2 identity
    `(α' u_AB + β' v_AB) + (2 a u_A + b v_A) u_B + (b u_A + 2 d v_A) v_B`,
    requiring neither square roots nor division by `2`. -/
def CrossJet.evalQuad {K : Type*} [CommRing K] (c α β a b d : K) (u v : CrossJet K) :
    CrossJet K where
  val0 := c + α * u.val0 + β * v.val0 +
    a * (u.val0 * u.val0) + b * (u.val0 * v.val0) + d * (v.val0 * v.val0)
  linA := (α + 2 * a * u.val0 + b * v.val0) * u.linA +
    (β + b * u.val0 + 2 * d * v.val0) * v.linA
  linB := (α + 2 * a * u.val0 + b * v.val0) * u.linB +
    (β + b * u.val0 + 2 * d * v.val0) * v.linB
  bilin := (α + 2 * a * u.val0 + b * v.val0) * u.bilin +
    (β + b * u.val0 + 2 * d * v.val0) * v.bilin +
    (2 * a * u.linA + b * v.linA) * u.linB +
    (b * u.linA + 2 * d * v.linA) * v.linB

/-- Straight-line program of `s` binary 2-jet gates over a commutative ring `K` on a `K`-module `V`.
    Each gate takes two affine-linear combinations of the input `x : V` and prior gate outputs,
    and applies an arbitrary degree-2 binary Taylor jet `(c, α, β, a, b, d) ∈ K⁶` representing
    the value, gradient, and Hessian of any `C²` binary physical interaction. -/
inductive JetCircuit (K : Type*) [CommRing K] (V : Type*) [AddCommGroup V] [Module K V] :
    ℕ → Type _
  | nil : JetCircuit K V 0
  | gate {s : ℕ} (prev : JetCircuit K V s)
      (c₁ : K) (ℓ₁ : V →ₗ[K] K) (w₁ : Fin s → K)
      (c₂ : K) (ℓ₂ : V →ₗ[K] K) (w₂ : Fin s → K)
      (c α β a b d : K) : JetCircuit K V (s + 1)

/-- Exact polynomial evaluation of a `JetCircuit` on input `x : V`. -/
def JetCircuit.evalVal {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] :
    {s : ℕ} → JetCircuit K V s → V → (Fin s → K)
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .gate prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ c α β a b d, x =>
      let vals := prev.evalVal x
      let u := c₁ + ℓ₁ x + ∑ j, w₁ j * vals j
      let v := c₂ + ℓ₂ x + ∑ j, w₂ j * vals j
      Fin.snoc vals (c + α * u + β * v + a * (u * u) + b * (u * v) + d * (v * v))

/-- Canonical embedding of `MidpointUnroll.PolySLP` into `JetCircuit` (every multiplication gate
    has 2-jet `(0, 0, 0, 0, 1, 0)`). -/
def JetCircuit.ofPolySLP {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] :
    {s : ℕ} → MidpointUnroll.PolySLP K V s → JetCircuit K V s
  | 0, .nil => .nil
  | _ + 1, .mul prev c₁ ℓ₁ a₁ c₂ ℓ₂ a₂ =>
      .gate (ofPolySLP prev) c₁ ℓ₁ a₁ c₂ ℓ₂ a₂ 0 0 0 0 1 0

/-- `JetCircuit.ofPolySLP` preserves exact gate evaluations of `MidpointUnroll.PolySLP`. -/
theorem JetCircuit.evalVal_ofPolySLP {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {s : ℕ} (P : MidpointUnroll.PolySLP K V s) (x : V) :
    (JetCircuit.ofPolySLP P).evalVal x = P.eval x := by
  induction P with
  | nil => rfl
  | @mul s prev c₁ ℓ₁ a₁ c₂ ℓ₂ a₂ ih =>
    funext i
    induction i using Fin.lastCases with
    | cast i₀ =>
      simp only [ofPolySLP, evalVal, MidpointUnroll.PolySLP.eval, Fin.snoc_castSucc, ih]
    | last =>
      simp only [ofPolySLP, evalVal, MidpointUnroll.PolySLP.eval, Fin.snoc_last, ih]
      ring

/-- Propagated `(A, B)` cross-jet in `K[s, t] / (s², t²)` at each gate of `C : JetCircuit K (A × B) s`. -/
def JetCircuit.evalCrossJet {K A B : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] :
    {s : ℕ} → JetCircuit K (A × B) s → A → B → (Fin s → CrossJet K)
  | 0, .nil, _, _ => Fin.elim0
  | _ + 1, .gate prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ c α β aCoeff bCoeff dCoeff, a, b =>
      let prevJ := prev.evalCrossJet a b
      let u : CrossJet K := {
        val0 := c₁ + ∑ j, w₁ j * (prevJ j).val0
        linA := ℓ₁ (a, 0) + ∑ j, w₁ j * (prevJ j).linA
        linB := ℓ₁ (0, b) + ∑ j, w₁ j * (prevJ j).linB
        bilin := ∑ j, w₁ j * (prevJ j).bilin
      }
      let v : CrossJet K := {
        val0 := c₂ + ∑ j, w₂ j * (prevJ j).val0
        linA := ℓ₂ (a, 0) + ∑ j, w₂ j * (prevJ j).linA
        linB := ℓ₂ (0, b) + ∑ j, w₂ j * (prevJ j).linB
        bilin := ∑ j, w₂ j * (prevJ j).bilin
      }
      Fin.snoc prevJ (CrossJet.evalQuad c α β aCoeff bCoeff dCoeff u v)

/-- Output bilinear `(A, B)` cross-jet of a `JetCircuit` read through linear output weights
    `out : Fin R → W`. Constant and linear readout terms contribute zero to the `(1, 1)` cross-jet. -/
def JetCircuit.bilinearJet {K A B W : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup W] [Module K W]
    {R : ℕ} (C : JetCircuit K (A × B) R) (out : Fin R → W) (a : A) (b : B) : W :=
  ∑ i : Fin R, (C.evalCrossJet a b i).bilin • out i

/-- **Core Rank-2 Induction Lemma:** every gate of a `JetCircuit` of length `s` has constant
    `val0`, linear `linA`/`linB`, and a bilinear cross-jet `bilin` lying in the `K`-linear span
    of `2s` fixed separated bilinear products `u p a * v p b` (`p : Fin s × Fin 2`). -/
theorem JetCircuit.evalCrossJet_decomp {K A B : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {s : ℕ} (C : JetCircuit K (A × B) s) :
    ∃ (g₀ : Fin s → K)
      (gA : Fin s → (A →ₗ[K] K))
      (gB : Fin s → (B →ₗ[K] K))
      (u : Fin s × Fin 2 → (A →ₗ[K] K))
      (v : Fin s × Fin 2 → (B →ₗ[K] K))
      (M : Fin s → (Fin s × Fin 2) → K),
      ∀ (a : A) (b : B) (i : Fin s),
        (C.evalCrossJet a b i).val0 = g₀ i ∧
        (C.evalCrossJet a b i).linA = gA i a ∧
        (C.evalCrossJet a b i).linB = gB i b ∧
        (C.evalCrossJet a b i).bilin = ∑ p : Fin s × Fin 2, M i p * (u p a * v p b) := by
  induction C with
  | nil =>
    exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun p => p.1.elim0, fun p => p.1.elim0,
      fun i => i.elim0, fun _ _ i => i.elim0⟩
  | @gate s prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ c α β aCoeff bCoeff dCoeff ih =>
    obtain ⟨g₀, gA, gB, u, v, M, hprev⟩ := ih
    let u₀ : K := c₁ + ∑ j : Fin s, w₁ j * g₀ j
    let v₀ : K := c₂ + ∑ j : Fin s, w₂ j * g₀ j
    let uA : A →ₗ[K] K := ℓ₁.comp (LinearMap.inl K A B) + ∑ j : Fin s, w₁ j • gA j
    let uB : B →ₗ[K] K := ℓ₁.comp (LinearMap.inr K A B) + ∑ j : Fin s, w₁ j • gB j
    let vA : A →ₗ[K] K := ℓ₂.comp (LinearMap.inl K A B) + ∑ j : Fin s, w₂ j • gA j
    let vB : B →ₗ[K] K := ℓ₂.comp (LinearMap.inr K A B) + ∑ j : Fin s, w₂ j • gB j
    let α' : K := α + 2 * aCoeff * u₀ + bCoeff * v₀
    let β' : K := β + bCoeff * u₀ + 2 * dCoeff * v₀
    let mU (p : Fin s × Fin 2) : K := ∑ j : Fin s, w₁ j * M j p
    let mV (p : Fin s × Fin 2) : K := ∑ j : Fin s, w₂ j * M j p
    let g₀' : Fin (s + 1) → K :=
      Fin.snoc g₀ (c + α * u₀ + β * v₀ + aCoeff * (u₀ * u₀) + bCoeff * (u₀ * v₀) + dCoeff * (v₀ * v₀))
    let gA' : Fin (s + 1) → (A →ₗ[K] K) := Fin.snoc gA (α' • uA + β' • vA)
    let gB' : Fin (s + 1) → (B →ₗ[K] K) := Fin.snoc gB (α' • uB + β' • vB)
    let uNew : Fin 2 → (A →ₗ[K] K) :=
      ![(2 * aCoeff) • uA + bCoeff • vA, bCoeff • uA + (2 * dCoeff) • vA]
    let vNew : Fin 2 → (B →ₗ[K] K) := ![uB, vB]
    let u' : Fin (s + 1) × Fin 2 → (A →ₗ[K] K) := fun p =>
      Fin.lastCases (uNew p.2) (fun k => u (k, p.2)) p.1
    let v' : Fin (s + 1) × Fin 2 → (B →ₗ[K] K) := fun p =>
      Fin.lastCases (vNew p.2) (fun k => v (k, p.2)) p.1
    let M' : Fin (s + 1) → (Fin (s + 1) × Fin 2) → K :=
      Fin.lastCases
        (fun p => Fin.lastCases (1 : K) (fun k => α' * mU (k, p.2) + β' * mV (k, p.2)) p.1)
        (fun i₀ p => Fin.lastCases (0 : K) (fun k => M i₀ (k, p.2)) p.1)
    refine ⟨g₀', gA', gB', u', v', M', fun a b i => ?_⟩
    induction i using Fin.lastCases with
    | cast i₀ =>
      obtain ⟨h0, hA, hB, hAB⟩ := hprev a b i₀
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [JetCircuit.evalCrossJet, g₀', Fin.snoc_castSucc] using h0
      · simpa [JetCircuit.evalCrossJet, gA', Fin.snoc_castSucc] using hA
      · simpa [JetCircuit.evalCrossJet, gB', Fin.snoc_castSucc] using hB
      · simp only [JetCircuit.evalCrossJet, Fin.snoc_castSucc, hAB]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        simp [M', u', v', Fin.lastCases_castSucc, Fin.lastCases_last]
    | last =>
      let prevJ := prev.evalCrossJet a b
      have hu0 : c₁ + ∑ j : Fin s, w₁ j * (prevJ j).val0 = u₀ :=
        congrArg (c₁ + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev a b j).1])
      have hv0 : c₂ + ∑ j : Fin s, w₂ j * (prevJ j).val0 = v₀ :=
        congrArg (c₂ + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev a b j).1])
      have huA : ℓ₁ (a, 0) + ∑ j : Fin s, w₁ j * (prevJ j).linA = uA a := by
        simp only [uA, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact congrArg (ℓ₁ (a, 0) + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev a b j).2.1])
      have huB : ℓ₁ (0, b) + ∑ j : Fin s, w₁ j * (prevJ j).linB = uB b := by
        simp only [uB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inr_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact congrArg (ℓ₁ (0, b) + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev a b j).2.2.1])
      have hvA : ℓ₂ (a, 0) + ∑ j : Fin s, w₂ j * (prevJ j).linA = vA a := by
        simp only [vA, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact congrArg (ℓ₂ (a, 0) + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev a b j).2.1])
      have hvB : ℓ₂ (0, b) + ∑ j : Fin s, w₂ j * (prevJ j).linB = vB b := by
        simp only [vB, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inr_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact congrArg (ℓ₂ (0, b) + ·) (Finset.sum_congr rfl fun j _ => by rw [(hprev a b j).2.2.1])
      have huAB : ∑ j : Fin s, w₁ j * (prevJ j).bilin =
          ∑ p : Fin s × Fin 2, mU p * (u p a * v p b) := by
        have hstep (j : Fin s) : w₁ j * (prevJ j).bilin =
            ∑ p : Fin s × Fin 2, (w₁ j * M j p) * (u p a * v p b) := by
          rw [(hprev a b j).2.2.2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul]
      have hvAB : ∑ j : Fin s, w₂ j * (prevJ j).bilin =
          ∑ p : Fin s × Fin 2, mV p * (u p a * v p b) := by
        have hstep (j : Fin s) : w₂ j * (prevJ j).bilin =
            ∑ p : Fin s × Fin 2, (w₂ j * M j p) * (u p a * v p b) := by
          rw [(hprev a b j).2.2.2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [JetCircuit.evalCrossJet, CrossJet.evalQuad, Fin.snoc_last, g₀']
        change c + α * (c₁ + ∑ j, w₁ j * (prevJ j).val0) + β * (c₂ + ∑ j, w₂ j * (prevJ j).val0) +
            aCoeff * ((c₁ + ∑ j, w₁ j * (prevJ j).val0) * (c₁ + ∑ j, w₁ j * (prevJ j).val0)) +
            bCoeff * ((c₁ + ∑ j, w₁ j * (prevJ j).val0) * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) +
            dCoeff * ((c₂ + ∑ j, w₂ j * (prevJ j).val0) * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) = _
        rw [hu0, hv0]
      · simp only [JetCircuit.evalCrossJet, CrossJet.evalQuad, Fin.snoc_last, gA',
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        change (α + 2 * aCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
              bCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
            (ℓ₁ (a, 0) + ∑ j, w₁ j * (prevJ j).linA) +
          (β + bCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
              2 * dCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
            (ℓ₂ (a, 0) + ∑ j, w₂ j * (prevJ j).linA) = _
        rw [hu0, hv0, huA, hvA]
      · simp only [JetCircuit.evalCrossJet, CrossJet.evalQuad, Fin.snoc_last, gB',
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        change (α + 2 * aCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
              bCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
            (ℓ₁ (0, b) + ∑ j, w₁ j * (prevJ j).linB) +
          (β + bCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
              2 * dCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
            (ℓ₂ (0, b) + ∑ j, w₂ j * (prevJ j).linB) = _
        rw [hu0, hv0, huB, hvB]
      · simp only [JetCircuit.evalCrossJet, CrossJet.evalQuad, Fin.snoc_last]
        rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        simp only [M', u', v', Fin.lastCases_last, Fin.lastCases_castSucc, one_mul]
        have hNew : ∑ t : Fin 2, uNew t a * vNew t b =
            (2 * aCoeff * uA a + bCoeff * vA a) * uB b +
            (bCoeff * uA a + 2 * dCoeff * vA a) * vB b := by
          simp [Fin.sum_univ_two, uNew, vNew, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hNew]
        rw [← Fintype.sum_prod_type (f := fun p : Fin s × Fin 2 =>
          (α' * mU p + β' * mV p) * (u p a * v p b))]
        change (α + 2 * aCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
              bCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) * (∑ j, w₁ j * (prevJ j).bilin) +
            (β + bCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
              2 * dCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) * (∑ j, w₂ j * (prevJ j).bilin) +
            (2 * aCoeff * (ℓ₁ (a, 0) + ∑ j, w₁ j * (prevJ j).linA) +
              bCoeff * (ℓ₂ (a, 0) + ∑ j, w₂ j * (prevJ j).linA)) *
              (ℓ₁ (0, b) + ∑ j, w₁ j * (prevJ j).linB) +
            (bCoeff * (ℓ₁ (a, 0) + ∑ j, w₁ j * (prevJ j).linA) +
              2 * dCoeff * (ℓ₂ (a, 0) + ∑ j, w₂ j * (prevJ j).linA)) *
              (ℓ₂ (0, b) + ∑ j, w₂ j * (prevJ j).linB) = _
        rw [hu0, hv0, huA, huB, hvA, hvB, huAB, hvAB]
        have hProp :
            α' * (∑ p : Fin s × Fin 2, mU p * (u p a * v p b)) +
              β' * (∑ p : Fin s × Fin 2, mV p * (u p a * v p b)) =
            ∑ p : Fin s × Fin 2, (α' * mU p + β' * mV p) * (u p a * v p b) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun p _ => by ring
        change α' * (∑ p : Fin s × Fin 2, mU p * (u p a * v p b)) +
            β' * (∑ p : Fin s × Fin 2, mV p * (u p a * v p b)) +
            (2 * aCoeff * uA a + bCoeff * vA a) * uB b +
            (bCoeff * uA a + 2 * dCoeff * vA a) * vB b = _
        rw [add_assoc, hProp]

/-- Any linear readout of the bilinear cross-jet of an `R`-gate `JetCircuit` admits a
    `Whole.Separated` decomposition indexed by `Fin R × Fin 2`. -/
theorem JetCircuit.separated_bilinearJet {K A B W : Type*} [CommRing K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup W] [Module K W]
    {R : ℕ} (C : JetCircuit K (A × B) R) (out : Fin R → W) :
    Whole.Separated K (C.bilinearJet out) (Fin R × Fin 2) := by
  obtain ⟨_, _, _, u, v, M, hdecomp⟩ := C.evalCrossJet_decomp
  refine ⟨u, v, fun p => ∑ i : Fin R, M i p • out i, fun a b => ?_⟩
  unfold JetCircuit.bilinearJet
  have hterm (i : Fin R) : (C.evalCrossJet a b i).bilin • out i =
      ∑ p : Fin R × Fin 2, (M i p * (u p a * v p b)) • out i := by
    rw [(hdecomp a b i).2.2.2, Finset.sum_smul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (M i p), mul_smul]

/-- **Core Algebraic Simulation Theorem (`jetCircuit_separatedRank_le`):**
    Every `C²` binary interaction injects at most `2` separated bilinear products into the
    `(A, B)` cross-jet; hence if the output bilinear cross-jet of an `R`-gate `JetCircuit`
    computes `n × n` matrix multiplication `A * B`, then `Whole.separatedRank K n ≤ 2 * R`. -/
theorem jetCircuit_separatedRank_le {K : Type*} [CommRing K] {n R : ℕ}
    (C : JetCircuit K (Whole.Square n K × Whole.Square n K) R)
    (out : Fin R → Whole.Square n K)
    (h : ∀ A B, C.bilinearJet out A B = A * B) :
    Whole.separatedRank K n ≤ 2 * R := by
  have hsep : Whole.Separated K (Whole.matMul n K) (Fin R × Fin 2) := by
    obtain ⟨u, v, w, law⟩ := C.separated_bilinearJet out
    refine ⟨u, v, w, fun A B => ?_⟩
    simpa [Whole.matMul, h A B] using law A B
  have hle : Whole.separatedRank K n ≤ Fintype.card (Fin R × Fin 2) :=
    Nat.sInf_le ⟨Fin R × Fin 2, inferInstance, rfl, hsep⟩
  simpa [Fintype.card_prod, Nat.mul_comm] using hle

end AlgebraicJet

/-! ### Section 1b: Analytic Bridge from Real Smooth (`C²` / Peano 2-Jet) Circuits to `JetCircuit` -/

section SmoothBridge

/-- Peano 2-jet of a binary real interaction `f : ℝ → ℝ → ℝ` at operating point `(u₀, v₀)`.
    Every `C²` binary interaction satisfies `HasBinaryJet2` via Taylor's theorem. -/
def HasBinaryJet2 (f : ℝ → ℝ → ℝ) (u₀ v₀ c α β a b d : ℝ) : Prop :=
  (fun p : ℝ × ℝ =>
    f (u₀ + p.1) (v₀ + p.2) -
      (c + α * p.1 + β * p.2 + a * p.1 ^ 2 + b * p.1 * p.2 + d * p.2 ^ 2))
    =o[𝓝 (0 : ℝ × ℝ)] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2

/-- A 2-jet expansion of a real scalar function `g : ℝ × ℝ → ℝ` at `(0, 0)` along `(s, t)`:
    `g (s, t) = g₀ + s gA + t gB + s² gAA + s t gAB + t² gBB + o(s² + t²)`. -/
def HasPlaneJet2 (g : ℝ × ℝ → ℝ) (g₀ gA gB gAA gAB gBB : ℝ) : Prop :=
  (fun p : ℝ × ℝ =>
    g p - (g₀ + gA * p.1 + gB * p.2 + gAA * p.1 ^ 2 + gAB * p.1 * p.2 + gBB * p.2 ^ 2))
    =o[𝓝 (0 : ℝ × ℝ)] fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2

private lemma norm_sq_le_two_mul_sum_sq (p : ℝ × ℝ) :
    ‖p‖ ^ 2 ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
  have h1 : |p.1| ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_abs p.1, sq_nonneg p.2]
  have h2 : |p.2| ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_abs p.2, sq_nonneg p.1]
  have hmax : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
    rw [Prod.norm_def]
    rcases le_total ‖p.1‖ ‖p.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs]; exact h2
    · rw [max_eq_left h, Real.norm_eq_abs]; exact h1
  linarith [sq_nonneg p.1, sq_nonneg p.2]

private lemma sum_sq_le_two_mul_norm_sq (p : ℝ × ℝ) :
    p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
  have h1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
    have : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
    nlinarith [sq_abs p.1, abs_nonneg p.1, norm_nonneg p]
  have h2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
    have : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
    nlinarith [sq_abs p.2, abs_nonneg p.2, norm_nonneg p]
  linarith

private lemma isLittleO_norm_one :
    (fun p : ℝ × ℝ => ‖p‖) =o[𝓝 (0 : ℝ × ℝ)] (fun _ : ℝ × ℝ => (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with p hp
  have hlt : ‖p‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hp
  simpa [Real.norm_of_nonneg (norm_nonneg p)] using hlt.le

private lemma hasPlaneJet2_const (c : ℝ) :
    HasPlaneJet2 (fun _ => c) c 0 0 0 0 0 := by
  unfold HasPlaneJet2
  have h0 : (fun p : ℝ × ℝ => c - (c + 0 * p.1 + 0 * p.2 + 0 * p.1 ^ 2 + 0 * p.1 * p.2 + 0 * p.2 ^ 2)) =
      fun _ => 0 := by ext p; ring
  rw [h0]
  exact Asymptotics.isLittleO_zero _ _

private lemma hasPlaneJet2_fst :
    HasPlaneJet2 (fun p : ℝ × ℝ => p.1) 0 1 0 0 0 0 := by
  unfold HasPlaneJet2
  have h0 : (fun p : ℝ × ℝ => p.1 - (0 + 1 * p.1 + 0 * p.2 + 0 * p.1 ^ 2 + 0 * p.1 * p.2 + 0 * p.2 ^ 2)) =
      fun _ => 0 := by ext p; ring
  rw [h0]
  exact Asymptotics.isLittleO_zero _ _

private lemma hasPlaneJet2_snd :
    HasPlaneJet2 (fun p : ℝ × ℝ => p.2) 0 0 1 0 0 0 := by
  unfold HasPlaneJet2
  have h0 : (fun p : ℝ × ℝ => p.2 - (0 + 0 * p.1 + 1 * p.2 + 0 * p.1 ^ 2 + 0 * p.1 * p.2 + 0 * p.2 ^ 2)) =
      fun _ => 0 := by ext p; ring
  rw [h0]
  exact Asymptotics.isLittleO_zero _ _

private lemma hasPlaneJet2_add {f g : ℝ × ℝ → ℝ} {f₀ fA fB fAA fAB fBB g₀ gA gB gAA gAB gBB : ℝ}
    (hf : HasPlaneJet2 f f₀ fA fB fAA fAB fBB)
    (hg : HasPlaneJet2 g g₀ gA gB gAA gAB gBB) :
    HasPlaneJet2 (fun p => f p + g p)
      (f₀ + g₀) (fA + gA) (fB + gB) (fAA + gAA) (fAB + gAB) (fBB + gBB) := by
  unfold HasPlaneJet2 at *
  convert hf.add hg using 1
  ext p; ring

private lemma hasPlaneJet2_const_mul {f : ℝ × ℝ → ℝ} (c : ℝ) {f₀ fA fB fAA fAB fBB : ℝ}
    (hf : HasPlaneJet2 f f₀ fA fB fAA fAB fBB) :
    HasPlaneJet2 (fun p => c * f p)
      (c * f₀) (c * fA) (c * fB) (c * fAA) (c * fAB) (c * fBB) := by
  unfold HasPlaneJet2 at *
  convert hf.const_mul_left c using 1
  ext p; ring

private lemma hasPlaneJet2_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × ℝ → ℝ)
    (f₀ fA fB fAA fAB fBB : ι → ℝ)
    (hf : ∀ i ∈ s, HasPlaneJet2 (f i) (f₀ i) (fA i) (fB i) (fAA i) (fAB i) (fBB i)) :
    HasPlaneJet2 (fun p => ∑ i ∈ s, f i p)
      (∑ i ∈ s, f₀ i) (∑ i ∈ s, fA i) (∑ i ∈ s, fB i)
      (∑ i ∈ s, fAA i) (∑ i ∈ s, fAB i) (∑ i ∈ s, fBB i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPlaneJet2_const 0
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasPlaneJet2_add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isBigO_quad_sum_sq (a b c : ℝ) :
    (fun p : ℝ × ℝ => a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2) =O[𝓝 (0 : ℝ × ℝ)]
      (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (|a| + |b| + |c|) ?_
  filter_upwards with p
  have h1 : p.1 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.2]
  have h2 : p.2 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg p.1]
  have h12 : |p.1 * p.2| ≤ p.1 ^ 2 + p.2 ^ 2 := by
    have : 2 * |p.1| * |p.2| ≤ |p.1| ^ 2 + |p.2| ^ 2 := by nlinarith [sq_nonneg (|p.1| - |p.2|)]
    rw [abs_mul]; nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]
  have htri1 := abs_add_le (a * p.1 ^ 2 + b * p.1 * p.2) (c * p.2 ^ 2)
  have htri2 := abs_add_le (a * p.1 ^ 2) (b * p.1 * p.2)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc
    |a * p.1 ^ 2 + b * p.1 * p.2 + c * p.2 ^ 2|
      ≤ |a * p.1 ^ 2| + |b * p.1 * p.2| + |c * p.2 ^ 2| := by linarith
    _ = |a| * p.1 ^ 2 + |b| * |p.1 * p.2| + |c| * p.2 ^ 2 := by
        rw [mul_assoc b, abs_mul a, abs_mul b, abs_mul c,
          abs_of_nonneg (sq_nonneg p.1), abs_of_nonneg (sq_nonneg p.2)]
    _ ≤ |a| * (p.1 ^ 2 + p.2 ^ 2) + |b| * (p.1 ^ 2 + p.2 ^ 2) +
          |c| * (p.1 ^ 2 + p.2 ^ 2) := by gcongr
    _ = (|a| + |b| + |c|) * (p.1 ^ 2 + p.2 ^ 2) := by ring

private lemma hasPlaneJet2_delta_isBigO {g : ℝ × ℝ → ℝ} {g₀ gA gB gAA gAB gBB : ℝ}
    (hg : HasPlaneJet2 g g₀ gA gB gAA gAB gBB) :
    (fun p : ℝ × ℝ => g p - g₀) =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => ‖p‖) := by
  let r : ℝ × ℝ → ℝ := fun p =>
    g p - (g₀ + gA * p.1 + gB * p.2 + gAA * p.1 ^ 2 + gAB * p.1 * p.2 + gBB * p.2 ^ 2)
  have hr : r =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := hg.isBigO
  have hlin : (fun p : ℝ × ℝ => gA * p.1 + gB * p.2) =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => ‖p‖) := by
    refine Asymptotics.IsBigO.of_bound (|gA| + |gB|) ?_
    filter_upwards with p
    have h1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
    have h2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg p)]
    calc
      |gA * p.1 + gB * p.2| ≤ |gA * p.1| + |gB * p.2| := abs_add_le _ _
      _ = |gA| * |p.1| + |gB| * |p.2| := by rw [abs_mul, abs_mul]
      _ ≤ |gA| * ‖p‖ + |gB| * ‖p‖ := by gcongr
      _ = (|gA| + |gB|) * ‖p‖ := by ring
  have hsq : (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => ‖p‖) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with p hp
    have hle1 : ‖p‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hp : ‖p‖ < 1).le
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (norm_nonneg p)]
    calc
      p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := sum_sq_le_two_mul_norm_sq p
      _ = 2 * (‖p‖ * ‖p‖) := by ring
      _ ≤ 2 * (1 * ‖p‖) := by gcongr
      _ = 2 * ‖p‖ := by ring
  have hquad := isBigO_quad_sum_sq gAA gAB gBB
  have hsum := hlin.add ((hquad.add hr).trans hsq)
  convert hsum using 1
  ext p; simp only [r]; ring

private lemma hasPlaneJet2_mul_deltas {u v : ℝ × ℝ → ℝ}
    {u₀ uA uB uAA uAB uBB v₀ vA vB vAA vAB vBB : ℝ}
    (hu : HasPlaneJet2 u u₀ uA uB uAA uAB uBB)
    (hv : HasPlaneJet2 v v₀ vA vB vAA vAB vBB) :
    HasPlaneJet2 (fun p => (u p - u₀) * (v p - v₀))
      0 0 0 (uA * vA) (uA * vB + uB * vA) (uB * vB) := by
  let δu : ℝ × ℝ → ℝ := fun p => u p - u₀
  let δv : ℝ × ℝ → ℝ := fun p => v p - v₀
  let lu : ℝ × ℝ → ℝ := fun p => uA * p.1 + uB * p.2
  let lv : ℝ × ℝ → ℝ := fun p => vA * p.1 + vB * p.2
  let qu : ℝ × ℝ → ℝ := fun p => δu p - lu p
  let qv : ℝ × ℝ → ℝ := fun p => δv p - lv p
  have hlu : lu =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => ‖p‖) := by
    refine Asymptotics.IsBigO.of_bound (|uA| + |uB|) ?_
    filter_upwards with p
    have h1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
    have h2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg p)]
    calc |uA * p.1 + uB * p.2| ≤ |uA| * |p.1| + |uB| * |p.2| := by
            simpa [abs_mul] using abs_add_le (uA * p.1) (uB * p.2)
      _ ≤ |uA| * ‖p‖ + |uB| * ‖p‖ := by gcongr
      _ = (|uA| + |uB|) * ‖p‖ := by ring
  have hlv : lv =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => ‖p‖) := by
    refine Asymptotics.IsBigO.of_bound (|vA| + |vB|) ?_
    filter_upwards with p
    have h1 : |p.1| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_fst_le p
    have h2 : |p.2| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using norm_snd_le p
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg p)]
    calc |vA * p.1 + vB * p.2| ≤ |vA| * |p.1| + |vB| * |p.2| := by
            simpa [abs_mul] using abs_add_le (vA * p.1) (vB * p.2)
      _ ≤ |vA| * ‖p‖ + |vB| * ‖p‖ := by gcongr
      _ = (|vA| + |vB|) * ‖p‖ := by ring
  have hqu : qu =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
    have := (isBigO_quad_sum_sq uAA uAB uBB).add hu.isBigO
    convert this using 1
    ext p; simp only [qu, δu, lu]; ring
  have hqv : qv =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
    have := (isBigO_quad_sum_sq vAA vAB vBB).add hv.isBigO
    convert this using 1
    ext p; simp only [qv, δv, lv]; ring
  have hδv : δv =O[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => ‖p‖) := hasPlaneJet2_delta_isBigO hv
  have hnorm_sum_o : (fun p : ℝ × ℝ => ‖p‖ * (p.1 ^ 2 + p.2 ^ 2)) =o[𝓝 (0 : ℝ × ℝ)]
      (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
    simpa [one_mul] using isLittleO_norm_one.mul_isBigO
      (Asymptotics.isBigO_refl (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (𝓝 0))
  have ht1 : (fun p : ℝ × ℝ => lu p * qv p) =o[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (hlu.mul hqv).trans_isLittleO hnorm_sum_o
  have ht2 : (fun p : ℝ × ℝ => qu p * δv p) =o[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
    have := (hδv.mul hqu).trans_isLittleO hnorm_sum_o
    convert this using 1
    ext p; ring
  unfold HasPlaneJet2
  convert ht1.add ht2 using 1
  ext p
  simp only [δu, δv, lu, lv, qu, qv]
  ring

/-- Composition of a `HasBinaryJet2` real interaction `f` with two `HasPlaneJet2` wire functions
    `u, v` preserves `HasPlaneJet2`, with cross-term matching `CrossJet.evalQuad`. -/
theorem hasPlaneJet2_comp_binaryJet2 {f : ℝ → ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    {u₀ uA uB uAA uAB uBB v₀ vA vB vAA vAB vBB c α β a b d : ℝ}
    (hf : HasBinaryJet2 f u₀ v₀ c α β a b d)
    (hu : HasPlaneJet2 u u₀ uA uB uAA uAB uBB)
    (hv : HasPlaneJet2 v v₀ vA vB vAA vAB vBB) :
    HasPlaneJet2 (fun p => f (u p) (v p))
      c
      (α * uA + β * vA)
      (α * uB + β * vB)
      (α * uAA + β * vAA + a * uA ^ 2 + b * uA * vA + d * vA ^ 2)
      (α * uAB + β * vAB + (2 * a * uA + b * vA) * uB + (b * uA + 2 * d * vA) * vB)
      (α * uBB + β * vBB + a * uB ^ 2 + b * uB * vB + d * vB ^ 2) := by
  let δ : ℝ × ℝ → ℝ × ℝ := fun p => (u p - u₀, v p - v₀)
  have hδu := hasPlaneJet2_delta_isBigO hu
  have hδv := hasPlaneJet2_delta_isBigO hv
  have hδ_tendsto : Tendsto δ (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    have h0 : Tendsto (fun p : ℝ × ℝ => ‖p‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0 : ℝ × ℝ)
    have h1 : Tendsto (fun p => u p - u₀) (𝓝 0) (𝓝 0) :=
      hδu.trans_tendsto h0
    have h2 : Tendsto (fun p => v p - v₀) (𝓝 0) (𝓝 0) :=
      hδv.trans_tendsto h0
    have hpair : Tendsto δ (𝓝 (0 : ℝ × ℝ)) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      h1.prodMk_nhds h2
    exact hpair
  have hδsq : (fun p : ℝ × ℝ => (δ p).1 ^ 2 + (δ p).2 ^ 2) =O[𝓝 (0 : ℝ × ℝ)]
      (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
    have h1 : (fun p : ℝ × ℝ => (u p - u₀) ^ 2) =O[𝓝 (0 : ℝ × ℝ)]
        (fun p : ℝ × ℝ => ‖p‖ ^ 2) := by
      simpa [sq] using hδu.mul hδu
    have h2 : (fun p : ℝ × ℝ => (v p - v₀) ^ 2) =O[𝓝 (0 : ℝ × ℝ)]
        (fun p : ℝ × ℝ => ‖p‖ ^ 2) := by
      simpa [sq] using hδv.mul hδv
    have hnormsq : (fun p : ℝ × ℝ => ‖p‖ ^ 2) =O[𝓝 (0 : ℝ × ℝ)]
        (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards with p
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact norm_sq_le_two_mul_sum_sq p
    exact (h1.add h2).trans hnormsq
  have hrem : (fun p : ℝ × ℝ =>
      f (u p) (v p) -
        (c + α * (u p - u₀) + β * (v p - v₀) +
          a * (u p - u₀) ^ 2 + b * (u p - u₀) * (v p - v₀) + d * (v p - v₀) ^ 2))
      =o[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
    have hcomp := (hf.comp_tendsto hδ_tendsto).trans_isBigO hδsq
    convert hcomp using 1
    ext p
    simp only [Function.comp_apply, δ, add_sub_cancel]
  have hdu : HasPlaneJet2 (fun p => u p - u₀) 0 uA uB uAA uAB uBB := by
    simpa [sub_eq_add_neg] using hasPlaneJet2_add hu (hasPlaneJet2_const (-u₀))
  have hdv : HasPlaneJet2 (fun p => v p - v₀) 0 vA vB vAA vAB vBB := by
    simpa [sub_eq_add_neg] using hasPlaneJet2_add hv (hasPlaneJet2_const (-v₀))
  have hdu2 := hasPlaneJet2_mul_deltas hu hu
  have hduv := hasPlaneJet2_mul_deltas hu hv
  have hdv2 := hasPlaneJet2_mul_deltas hv hv
  have hpoly : HasPlaneJet2
      (fun p => c + α * (u p - u₀) + β * (v p - v₀) +
        a * (u p - u₀) ^ 2 + b * (u p - u₀) * (v p - v₀) + d * (v p - v₀) ^ 2)
      c
      (α * uA + β * vA)
      (α * uB + β * vB)
      (α * uAA + β * vAA + a * uA ^ 2 + b * uA * vA + d * vA ^ 2)
      (α * uAB + β * vAB + (2 * a * uA + b * vA) * uB + (b * uA + 2 * d * vA) * vB)
      (α * uBB + β * vBB + a * uB ^ 2 + b * uB * vB + d * vB ^ 2) := by
    have hraw :=
      hasPlaneJet2_add
        (hasPlaneJet2_add
          (hasPlaneJet2_add (hasPlaneJet2_const c) (hasPlaneJet2_const_mul α hdu))
          (hasPlaneJet2_const_mul β hdv))
        (hasPlaneJet2_add
          (hasPlaneJet2_add (hasPlaneJet2_const_mul a hdu2) (hasPlaneJet2_const_mul b hduv))
          (hasPlaneJet2_const_mul d hdv2))
    have hfn :
        (fun p =>
          c + α * (u p - u₀) + β * (v p - v₀) +
            (a * ((u p - u₀) * (u p - u₀)) + b * ((u p - u₀) * (v p - v₀)) +
              d * ((v p - v₀) * (v p - v₀)))) =
        (fun p =>
          c + α * (u p - u₀) + β * (v p - v₀) +
            a * (u p - u₀) ^ 2 + b * (u p - u₀) * (v p - v₀) + d * (v p - v₀) ^ 2) := by
      ext p
      generalize u p - u₀ = x
      generalize v p - v₀ = y
      ring
    have hc0 : c + α * 0 + β * 0 + (a * 0 + b * 0 + d * 0) = c := by ring
    have hcA : 0 + α * uA + β * vA + (a * 0 + b * 0 + d * 0) = α * uA + β * vA := by ring
    have hcB : 0 + α * uB + β * vB + (a * 0 + b * 0 + d * 0) = α * uB + β * vB := by ring
    have hcAA : 0 + α * uAA + β * vAA + (a * (uA * uA) + b * (uA * vA) + d * (vA * vA)) =
        α * uAA + β * vAA + a * uA ^ 2 + b * uA * vA + d * vA ^ 2 := by ring
    have hcAB : 0 + α * uAB + β * vAB +
          (a * (uA * uB + uB * uA) + b * (uA * vB + uB * vA) + d * (vA * vB + vB * vA)) =
        α * uAB + β * vAB + (2 * a * uA + b * vA) * uB + (b * uA + 2 * d * vA) * vB := by ring
    have hcBB : 0 + α * uBB + β * vBB + (a * (uB * uB) + b * (uB * vB) + d * (vB * vB)) =
        α * uBB + β * vBB + a * uB ^ 2 + b * uB * vB + d * vB ^ 2 := by ring
    rw [hfn, hc0, hcA, hcB, hcAA, hcAB, hcBB] at hraw
    exact hraw
  unfold HasPlaneJet2 at hpoly ⊢
  have hsum := hrem.add hpoly
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with p
  exact sub_add_sub_cancel _ _ _

/-- Extracting the unique mixed `(1, 1)` coefficient from `HasPlaneJet2` via the second
    cross-difference `(g(h, h) - g(h, 0) - g(0, h) + g(0, 0)) / h² → gAB` as `h → 0`. -/
theorem hasPlaneJet2_cross_unique {g : ℝ × ℝ → ℝ}
    {g₀ gA gB gAA gAB gBB h₀ hA hB hAA hAB hBB : ℝ}
    (hg : HasPlaneJet2 g g₀ gA gB gAA gAB gBB)
    (hh : HasPlaneJet2 g h₀ hA hB hAA hAB hBB) :
    gAB = hAB := by
  have hdiff : (fun p : ℝ × ℝ =>
      (h₀ - g₀) + (hA - gA) * p.1 + (hB - gB) * p.2 +
        (hAA - gAA) * p.1 ^ 2 + (hAB - gAB) * p.1 * p.2 + (hBB - gBB) * p.2 ^ 2)
      =o[𝓝 (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
    convert hg.sub hh using 1
    ext p; ring
  have hval (s t : ℝ) : Tendsto (fun x : ℝ => (x * s, x * t)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) := by
    have h1' : Tendsto (fun x : ℝ => x * s) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const s
    have h2' : Tendsto (fun x : ℝ => x * t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const t
    exact h1'.prodMk_nhds h2'
  have hdiff_cross : (fun x : ℝ => (hAB - gAB) * x ^ 2) =o[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
    have hc11 := hdiff.comp_tendsto (hval 1 1)
    have hc10 := hdiff.comp_tendsto (hval 1 0)
    have hc01 := hdiff.comp_tendsto (hval 0 1)
    have hc00 := hdiff.comp_tendsto (hval 0 0)
    have h11 : (fun x : ℝ =>
        (h₀ - g₀) + (hA - gA) * x + (hB - gB) * x +
          (hAA - gAA) * x ^ 2 + (hAB - gAB) * x ^ 2 + (hBB - gBB) * x ^ 2)
        =o[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
      have hscale : (fun x : ℝ => (x * 1) ^ 2 + (x * 1) ^ 2) =O[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
        refine Asymptotics.IsBigO.of_bound 2 ?_
        filter_upwards with x
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        linarith
      convert hc11.trans_isBigO hscale using 1
      ext x; simp only [Function.comp_apply]; ring
    have h10 : (fun x : ℝ =>
        (h₀ - g₀) + (hA - gA) * x + (hAA - gAA) * x ^ 2)
        =o[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
      convert hc10 using 1 <;> (ext x; simp only [Function.comp_apply]; ring)
    have h01 : (fun x : ℝ =>
        (h₀ - g₀) + (hB - gB) * x + (hBB - gBB) * x ^ 2)
        =o[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
      convert hc01 using 1 <;> (ext x; simp only [Function.comp_apply]; ring)
    have h00 : (fun _ : ℝ => h₀ - g₀) =o[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
      have hz : (fun x : ℝ => (x * 0) ^ 2 + (x * 0) ^ 2) =O[𝓝 (0 : ℝ)] (fun x : ℝ => x ^ 2) := by
        have : (fun x : ℝ => (x * 0) ^ 2 + (x * 0) ^ 2) = fun _ => 0 := by ext x; ring
        rw [this]; exact Asymptotics.isBigO_zero _ _
      convert hc00.trans_isBigO hz using 1
      ext x; simp only [Function.comp_apply]; ring
    convert ((h11.sub h10).sub h01).add h00 using 1
    ext x; ring
  by_contra hne
  have hpos : 0 < |hAB - gAB| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hbound := (Asymptotics.isLittleO_iff.mp hdiff_cross) (half_pos hpos)
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨ε, hε, hle⟩ := hbound
  have hx : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hspec := hle hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ε / 2)),
    Real.norm_of_nonneg (sq_nonneg (ε / 2))] at hspec
  have hsqpos : 0 < (ε / 2) ^ 2 := by positivity
  nlinarith

/-- A real physical straight-line circuit of `s` smooth (`HasBinaryJet2` / `C²`) binary
    interactions with free affine-linear superposition. -/
inductive SmoothCircuit (V : Type*) [AddCommGroup V] [Module ℝ V] : ℕ → Type _
  | nil : SmoothCircuit V 0
  | gate {s : ℕ} (prev : SmoothCircuit V s)
      (c₁ : ℝ) (ℓ₁ : V →ₗ[ℝ] ℝ) (w₁ : Fin s → ℝ)
      (c₂ : ℝ) (ℓ₂ : V →ₗ[ℝ] ℝ) (w₂ : Fin s → ℝ)
      (f : ℝ → ℝ → ℝ)
      (c α β a b d : ℝ) : SmoothCircuit V (s + 1)

/-- Exact real evaluation of a `SmoothCircuit` on input `x : V`. -/
def SmoothCircuit.eval {V : Type*} [AddCommGroup V] [Module ℝ V] :
    {s : ℕ} → SmoothCircuit V s → V → (Fin s → ℝ)
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .gate prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ f _ _ _ _ _ _, x =>
      let vals := prev.eval x
      Fin.snoc vals (f (c₁ + ℓ₁ x + ∑ j, w₁ j * vals j) (c₂ + ℓ₂ x + ∑ j, w₂ j * vals j))

/-- Every gate of `S` has its declared 2-jet `(c, α, β, a, b, d)` at the operating point
    `(u₀, v₀)` reached when the circuit input is `0`. -/
def SmoothCircuit.IsValidJet {V : Type*} [AddCommGroup V] [Module ℝ V] :
    {s : ℕ} → SmoothCircuit V s → Prop
  | 0, .nil => True
  | _ + 1, .gate prev c₁ _ w₁ c₂ _ w₂ f c α β a b d =>
      prev.IsValidJet ∧
      HasBinaryJet2 f
        (c₁ + ∑ j, w₁ j * prev.eval 0 j)
        (c₂ + ∑ j, w₂ j * prev.eval 0 j)
        c α β a b d

/-- Underlying `JetCircuit` obtained by expanding each smooth gate's 2-jet at its zero-input
    operating point `(u₀, v₀)` into polynomial form `c' + α' u + β' v + a u² + b u v + d v²`. -/
def SmoothCircuit.toJetCircuit {V : Type*} [AddCommGroup V] [Module ℝ V] :
    {s : ℕ} → SmoothCircuit V s → JetCircuit ℝ V s
  | 0, .nil => .nil
  | _ + 1, .gate prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ _ c α β a b d =>
      let u₀ := c₁ + ∑ j, w₁ j * prev.eval 0 j
      let v₀ := c₂ + ∑ j, w₂ j * prev.eval 0 j
      .gate prev.toJetCircuit c₁ ℓ₁ w₁ c₂ ℓ₂ w₂
        (c - α * u₀ - β * v₀ + a * u₀ ^ 2 + b * u₀ * v₀ + d * v₀ ^ 2)
        (α - 2 * a * u₀ - b * v₀)
        (β - b * u₀ - 2 * d * v₀)
        a b d

/-- Every gate of a valid `SmoothCircuit` evaluated along `(s • a, t • b)` has a `HasPlaneJet2`
    expansion whose `(0, 0)`, `(1, 0)`, `(0, 1)`, and `(1, 1)` coefficients agree identically
    with `S.toJetCircuit.evalCrossJet a b`. -/
theorem SmoothCircuit.eval_hasPlaneJet2 {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {s : ℕ} (S : SmoothCircuit (A × B) s) (hS : S.IsValidJet) (a : A) (b : B) :
    ∀ i : Fin s, ∃ gAA gBB : ℝ,
      (S.toJetCircuit.evalCrossJet a b i).val0 = S.eval 0 i ∧
      HasPlaneJet2 (fun p : ℝ × ℝ => S.eval (p.1 • a, p.2 • b) i)
        (S.toJetCircuit.evalCrossJet a b i).val0
        (S.toJetCircuit.evalCrossJet a b i).linA
        (S.toJetCircuit.evalCrossJet a b i).linB
        gAA
        (S.toJetCircuit.evalCrossJet a b i).bilin
        gBB := by
  induction S with
  | nil => intro i; exact i.elim0
  | @gate s prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ f c α β aCoeff bCoeff dCoeff ih =>
    obtain ⟨hprevValid, hfJet⟩ := hS
    have hprev := ih hprevValid
    intro i
    induction i using Fin.lastCases with
    | cast i₀ =>
      obtain ⟨gAA, gBB, h0, hjet⟩ := hprev i₀
      refine ⟨gAA, gBB, ?_, ?_⟩
      · simpa [SmoothCircuit.toJetCircuit, JetCircuit.evalCrossJet, SmoothCircuit.eval,
          Fin.snoc_castSucc] using h0
      · simpa [SmoothCircuit.toJetCircuit, JetCircuit.evalCrossJet, SmoothCircuit.eval,
          Fin.snoc_castSucc] using hjet
    | last =>
      let prevJ := prev.toJetCircuit.evalCrossJet a b
      let u₀ : ℝ := c₁ + ∑ j : Fin s, w₁ j * prev.eval 0 j
      let v₀ : ℝ := c₂ + ∑ j : Fin s, w₂ j * prev.eval 0 j
      have h0eq : ∀ j : Fin s, (prevJ j).val0 = prev.eval 0 j := fun j =>
        (hprev j).choose_spec.choose_spec.1
      have hu0_eq : c₁ + ∑ j : Fin s, w₁ j * (prevJ j).val0 = u₀ :=
        congrArg (c₁ + ·) (Finset.sum_congr rfl fun j _ => by rw [h0eq j])
      have hv0_eq : c₂ + ∑ j : Fin s, w₂ j * (prevJ j).val0 = v₀ :=
        congrArg (c₂ + ·) (Finset.sum_congr rfl fun j _ => by rw [h0eq j])
      have hf0 : f u₀ v₀ = c := by
        have hspec := (Asymptotics.isLittleO_iff.mp hfJet) (by norm_num : (0 : ℝ) < 1)
        have h00 := hspec.self_of_nhds
        change ‖f (u₀ + (0 : ℝ)) (v₀ + (0 : ℝ)) -
            (c + α * 0 + β * 0 + aCoeff * 0 ^ 2 + bCoeff * 0 * 0 + dCoeff * 0 ^ 2)‖ ≤
          1 * ‖(0 : ℝ) ^ 2 + (0 : ℝ) ^ 2‖ at h00
        simp only [add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), norm_zero,
          Real.norm_eq_abs] at h00
        exact sub_eq_zero.mp (abs_nonpos_iff.mp h00)
      let gAA_prev : Fin s → ℝ := fun j => (hprev j).choose
      let gBB_prev : Fin s → ℝ := fun j => (hprev j).choose_spec.choose
      have hjet_prev : ∀ j : Fin s,
          HasPlaneJet2 (fun p : ℝ × ℝ => prev.eval (p.1 • a, p.2 • b) j)
            (prevJ j).val0 (prevJ j).linA (prevJ j).linB
            (gAA_prev j) (prevJ j).bilin (gBB_prev j) :=
        fun j => (hprev j).choose_spec.choose_spec.2
      have hlin1 : HasPlaneJet2 (fun p : ℝ × ℝ => ℓ₁ (p.1 • a, p.2 • b))
          0 (ℓ₁ (a, 0)) (ℓ₁ (0, b)) 0 0 0 := by
        have hdecomp : ∀ p : ℝ × ℝ, ℓ₁ (p.1 • a, p.2 • b) = ℓ₁ (a, 0) * p.1 + ℓ₁ (0, b) * p.2 := by
          intro p
          have hpair : (p.1 • a, p.2 • b) = p.1 • (a, (0 : B)) + p.2 • ((0 : A), b) := by
            ext <;> simp
          rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          ring
        simp_rw [hdecomp]
        have := hasPlaneJet2_add (hasPlaneJet2_const_mul (ℓ₁ (a, 0)) hasPlaneJet2_fst)
          (hasPlaneJet2_const_mul (ℓ₁ (0, b)) hasPlaneJet2_snd)
        convert this using 1 <;> ring
      have hlin2 : HasPlaneJet2 (fun p : ℝ × ℝ => ℓ₂ (p.1 • a, p.2 • b))
          0 (ℓ₂ (a, 0)) (ℓ₂ (0, b)) 0 0 0 := by
        have hdecomp : ∀ p : ℝ × ℝ, ℓ₂ (p.1 • a, p.2 • b) = ℓ₂ (a, 0) * p.1 + ℓ₂ (0, b) * p.2 := by
          intro p
          have hpair : (p.1 • a, p.2 • b) = p.1 • (a, (0 : B)) + p.2 • ((0 : A), b) := by
            ext <;> simp
          rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          ring
        simp_rw [hdecomp]
        have := hasPlaneJet2_add (hasPlaneJet2_const_mul (ℓ₂ (a, 0)) hasPlaneJet2_fst)
          (hasPlaneJet2_const_mul (ℓ₂ (0, b)) hasPlaneJet2_snd)
        convert this using 1 <;> ring
      have huWire :=
        hasPlaneJet2_add (hasPlaneJet2_add (hasPlaneJet2_const c₁) hlin1)
          (hasPlaneJet2_sum Finset.univ
            (fun j p => w₁ j * prev.eval (p.1 • a, p.2 • b) j)
            (fun j => w₁ j * (prevJ j).val0) (fun j => w₁ j * (prevJ j).linA)
            (fun j => w₁ j * (prevJ j).linB) (fun j => w₁ j * gAA_prev j)
            (fun j => w₁ j * (prevJ j).bilin) (fun j => w₁ j * gBB_prev j)
            (fun j _ => hasPlaneJet2_const_mul (w₁ j) (hjet_prev j)))
      have hvWire :=
        hasPlaneJet2_add (hasPlaneJet2_add (hasPlaneJet2_const c₂) hlin2)
          (hasPlaneJet2_sum Finset.univ
            (fun j p => w₂ j * prev.eval (p.1 • a, p.2 • b) j)
            (fun j => w₂ j * (prevJ j).val0) (fun j => w₂ j * (prevJ j).linA)
            (fun j => w₂ j * (prevJ j).linB) (fun j => w₂ j * gAA_prev j)
            (fun j => w₂ j * (prevJ j).bilin) (fun j => w₂ j * gBB_prev j)
            (fun j _ => hasPlaneJet2_const_mul (w₂ j) (hjet_prev j)))
      simp only [add_zero, zero_add] at huWire hvWire
      rw [hu0_eq] at huWire
      rw [hv0_eq] at hvWire
      have hcomp := hasPlaneJet2_comp_binaryJet2 hfJet huWire hvWire
      have hc_id :
          (c - α * u₀ - β * v₀ + aCoeff * u₀ ^ 2 + bCoeff * u₀ * v₀ + dCoeff * v₀ ^ 2) +
            (α - 2 * aCoeff * u₀ - bCoeff * v₀) * u₀ +
            (β - bCoeff * u₀ - 2 * dCoeff * v₀) * v₀ +
            aCoeff * (u₀ * u₀) + bCoeff * (u₀ * v₀) + dCoeff * (v₀ * v₀) = c := by ring
      have hα_id :
          (α - 2 * aCoeff * u₀ - bCoeff * v₀) + 2 * aCoeff * u₀ + bCoeff * v₀ = α := by ring
      have hβ_id :
          (β - bCoeff * u₀ - 2 * dCoeff * v₀) + bCoeff * u₀ + 2 * dCoeff * v₀ = β := by ring
      refine ⟨α * ∑ i, w₁ i * gAA_prev i + β * ∑ i, w₂ i * gAA_prev i +
          aCoeff * (ℓ₁ (a, 0) + ∑ i, w₁ i * (prevJ i).linA) ^ 2 +
          bCoeff * (ℓ₁ (a, 0) + ∑ i, w₁ i * (prevJ i).linA) *
            (ℓ₂ (a, 0) + ∑ i, w₂ i * (prevJ i).linA) +
          dCoeff * (ℓ₂ (a, 0) + ∑ i, w₂ i * (prevJ i).linA) ^ 2,
        α * ∑ i, w₁ i * gBB_prev i + β * ∑ i, w₂ i * gBB_prev i +
          aCoeff * (ℓ₁ (0, b) + ∑ i, w₁ i * (prevJ i).linB) ^ 2 +
          bCoeff * (ℓ₁ (0, b) + ∑ i, w₁ i * (prevJ i).linB) *
            (ℓ₂ (0, b) + ∑ i, w₂ i * (prevJ i).linB) +
          dCoeff * (ℓ₂ (0, b) + ∑ i, w₂ i * (prevJ i).linB) ^ 2, ?_, ?_⟩
      · simp only [SmoothCircuit.toJetCircuit, JetCircuit.evalCrossJet, CrossJet.evalQuad,
          SmoothCircuit.eval, Fin.snoc_last, map_zero, add_zero]
        change (c - α * u₀ - β * v₀ + aCoeff * u₀ ^ 2 + bCoeff * u₀ * v₀ + dCoeff * v₀ ^ 2) +
            (α - 2 * aCoeff * u₀ - bCoeff * v₀) * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
            (β - bCoeff * u₀ - 2 * dCoeff * v₀) * (c₂ + ∑ j, w₂ j * (prevJ j).val0) +
            aCoeff * ((c₁ + ∑ j, w₁ j * (prevJ j).val0) * (c₁ + ∑ j, w₁ j * (prevJ j).val0)) +
            bCoeff * ((c₁ + ∑ j, w₁ j * (prevJ j).val0) * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) +
            dCoeff * ((c₂ + ∑ j, w₂ j * (prevJ j).val0) * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) =
          f u₀ v₀
        rw [hu0_eq, hv0_eq, hf0, hc_id]
      · have hval0_eq :
            ((SmoothCircuit.gate prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ f c α β aCoeff bCoeff dCoeff).toJetCircuit.evalCrossJet
                a b (Fin.last s)).val0 = c := by
          simp only [SmoothCircuit.toJetCircuit, JetCircuit.evalCrossJet, CrossJet.evalQuad,
            Fin.snoc_last]
          change (c - α * u₀ - β * v₀ + aCoeff * u₀ ^ 2 + bCoeff * u₀ * v₀ + dCoeff * v₀ ^ 2) +
              (α - 2 * aCoeff * u₀ - bCoeff * v₀) * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
              (β - bCoeff * u₀ - 2 * dCoeff * v₀) * (c₂ + ∑ j, w₂ j * (prevJ j).val0) +
              aCoeff * ((c₁ + ∑ j, w₁ j * (prevJ j).val0) * (c₁ + ∑ j, w₁ j * (prevJ j).val0)) +
              bCoeff * ((c₁ + ∑ j, w₁ j * (prevJ j).val0) * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) +
              dCoeff * ((c₂ + ∑ j, w₂ j * (prevJ j).val0) * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) = c
          rw [hu0_eq, hv0_eq, hc_id]
        have hlinA_eq :
            ((SmoothCircuit.gate prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ f c α β aCoeff bCoeff dCoeff).toJetCircuit.evalCrossJet
                a b (Fin.last s)).linA =
              α * (ℓ₁ (a, 0) + ∑ i, w₁ i * (prevJ i).linA) +
              β * (ℓ₂ (a, 0) + ∑ i, w₂ i * (prevJ i).linA) := by
          simp only [SmoothCircuit.toJetCircuit, JetCircuit.evalCrossJet, CrossJet.evalQuad,
            Fin.snoc_last]
          change ((α - 2 * aCoeff * u₀ - bCoeff * v₀) +
                2 * aCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
                bCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
              (ℓ₁ (a, 0) + ∑ i, w₁ i * (prevJ i).linA) +
            ((β - bCoeff * u₀ - 2 * dCoeff * v₀) +
                bCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
                2 * dCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
              (ℓ₂ (a, 0) + ∑ i, w₂ i * (prevJ i).linA) = _
          rw [hu0_eq, hv0_eq, hα_id, hβ_id]
        have hlinB_eq :
            ((SmoothCircuit.gate prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ f c α β aCoeff bCoeff dCoeff).toJetCircuit.evalCrossJet
                a b (Fin.last s)).linB =
              α * (ℓ₁ (0, b) + ∑ i, w₁ i * (prevJ i).linB) +
              β * (ℓ₂ (0, b) + ∑ i, w₂ i * (prevJ i).linB) := by
          simp only [SmoothCircuit.toJetCircuit, JetCircuit.evalCrossJet, CrossJet.evalQuad,
            Fin.snoc_last]
          change ((α - 2 * aCoeff * u₀ - bCoeff * v₀) +
                2 * aCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
                bCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
              (ℓ₁ (0, b) + ∑ i, w₁ i * (prevJ i).linB) +
            ((β - bCoeff * u₀ - 2 * dCoeff * v₀) +
                bCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
                2 * dCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
              (ℓ₂ (0, b) + ∑ i, w₂ i * (prevJ i).linB) = _
          rw [hu0_eq, hv0_eq, hα_id, hβ_id]
        have hbilin_eq :
            ((SmoothCircuit.gate prev c₁ ℓ₁ w₁ c₂ ℓ₂ w₂ f c α β aCoeff bCoeff dCoeff).toJetCircuit.evalCrossJet
                a b (Fin.last s)).bilin =
              α * (∑ i, w₁ i * (prevJ i).bilin) +
              β * (∑ i, w₂ i * (prevJ i).bilin) +
              (2 * aCoeff * (ℓ₁ (a, 0) + ∑ i, w₁ i * (prevJ i).linA) +
                bCoeff * (ℓ₂ (a, 0) + ∑ i, w₂ i * (prevJ i).linA)) *
                (ℓ₁ (0, b) + ∑ i, w₁ i * (prevJ i).linB) +
              (bCoeff * (ℓ₁ (a, 0) + ∑ i, w₁ i * (prevJ i).linA) +
                2 * dCoeff * (ℓ₂ (a, 0) + ∑ i, w₂ i * (prevJ i).linA)) *
                (ℓ₂ (0, b) + ∑ i, w₂ i * (prevJ i).linB) := by
          simp only [SmoothCircuit.toJetCircuit, JetCircuit.evalCrossJet, CrossJet.evalQuad,
            Fin.snoc_last]
          change ((α - 2 * aCoeff * u₀ - bCoeff * v₀) +
                2 * aCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
                bCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
              (∑ i, w₁ i * (prevJ i).bilin) +
            ((β - bCoeff * u₀ - 2 * dCoeff * v₀) +
                bCoeff * (c₁ + ∑ j, w₁ j * (prevJ j).val0) +
                2 * dCoeff * (c₂ + ∑ j, w₂ j * (prevJ j).val0)) *
              (∑ i, w₂ i * (prevJ i).bilin) + _ + _ = _
          rw [hu0_eq, hv0_eq, hα_id, hβ_id]
        rw [hval0_eq, hlinA_eq, hlinB_eq, hbilin_eq]
        simpa only [SmoothCircuit.eval, Fin.snoc_last] using hcomp

/-- **Analytic Bridge (Hypotheses H1 + H2):** if a valid real `SmoothCircuit` of `R` binary
    `C²` (Peano 2-jet) interactions with affine-linear readout agrees with `n × n` matrix
    multiplication `A * B` on a neighborhood of `(0, 0)` (in fact, along every `(s • A, t • B)`
    near `(0, 0)`), then its extracted `JetCircuit` has `bilinearJet out A B = A * B`, hence
    `Whole.separatedRank ℝ n ≤ 2 * R`. -/
theorem smoothCircuit_bilinearJet_eq {n R : ℕ}
    (S : SmoothCircuit (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (hS : S.IsValidJet)
    (w₀ : Whole.Square n ℝ)
    (A₀ : (Whole.Square n ℝ × Whole.Square n ℝ) →ₗ[ℝ] Whole.Square n ℝ)
    (out : Fin R → Whole.Square n ℝ)
    (hlocal : ∀ A B : Whole.Square n ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ),
      w₀ + A₀ (p.1 • A, p.2 • B) + ∑ k : Fin R, (S.eval (p.1 • A, p.2 • B) k) • out k =
        (p.1 • A) * (p.2 • B)) :
    ∀ A B : Whole.Square n ℝ, S.toJetCircuit.bilinearJet out A B = A * B := by
  intro A B
  ext i j
  have hjetk := S.eval_hasPlaneJet2 hS A B
  let gAA : Fin R → ℝ := fun k => (hjetk k).choose
  let gBB : Fin R → ℝ := fun k => (hjetk k).choose_spec.choose
  have hjk : ∀ k : Fin R,
      HasPlaneJet2 (fun p : ℝ × ℝ => S.eval (p.1 • A, p.2 • B) k)
        (S.toJetCircuit.evalCrossJet A B k).val0
        (S.toJetCircuit.evalCrossJet A B k).linA
        (S.toJetCircuit.evalCrossJet A B k).linB
        (gAA k)
        (S.toJetCircuit.evalCrossJet A B k).bilin
        (gBB k) := fun k => (hjetk k).choose_spec.choose_spec.2
  have hlin : HasPlaneJet2 (fun p : ℝ × ℝ => A₀ (p.1 • A, p.2 • B) i j)
      0 (A₀ (A, 0) i j) (A₀ (0, B) i j) 0 0 0 := by
    have hdecomp : ∀ p : ℝ × ℝ,
        A₀ (p.1 • A, p.2 • B) i j = A₀ (A, 0) i j * p.1 + A₀ (0, B) i j * p.2 := by
      intro p
      have hpair : (p.1 • A, p.2 • B) =
          p.1 • (A, (0 : Whole.Square n ℝ)) + p.2 • ((0 : Whole.Square n ℝ), B) := by
        ext <;> simp
      rw [hpair, map_add, map_smul, map_smul, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hdecomp]
    have := hasPlaneJet2_add (hasPlaneJet2_const_mul (A₀ (A, 0) i j) hasPlaneJet2_fst)
      (hasPlaneJet2_const_mul (A₀ (0, B) i j) hasPlaneJet2_snd)
    convert this using 1 <;> ring
  have hsum := hasPlaneJet2_sum Finset.univ
    (fun k p => out k i j * S.eval (p.1 • A, p.2 • B) k)
    (fun k => out k i j * (S.toJetCircuit.evalCrossJet A B k).val0)
    (fun k => out k i j * (S.toJetCircuit.evalCrossJet A B k).linA)
    (fun k => out k i j * (S.toJetCircuit.evalCrossJet A B k).linB)
    (fun k => out k i j * gAA k)
    (fun k => out k i j * (S.toJetCircuit.evalCrossJet A B k).bilin)
    (fun k => out k i j * gBB k)
    (fun k _ => hasPlaneJet2_const_mul (out k i j) (hjk k))
  have hlhs := hasPlaneJet2_add (hasPlaneJet2_add (hasPlaneJet2_const (w₀ i j)) hlin) hsum
  have hrhs : HasPlaneJet2
      (fun p : ℝ × ℝ =>
        w₀ i j + A₀ (p.1 • A, p.2 • B) i j +
          ∑ k : Fin R, out k i j * S.eval (p.1 • A, p.2 • B) k)
      0 0 0 0 ((A * B) i j) 0 := by
    unfold HasPlaneJet2
    have hev : (fun p : ℝ × ℝ =>
        (w₀ i j + A₀ (p.1 • A, p.2 • B) i j +
          ∑ k : Fin R, out k i j * S.eval (p.1 • A, p.2 • B) k) -
        (0 + 0 * p.1 + 0 * p.2 + 0 * p.1 ^ 2 + (A * B) i j * p.1 * p.2 + 0 * p.2 ^ 2)) =ᶠ[𝓝 0]
        fun _ => 0 := by
      filter_upwards [hlocal A B] with p hp
      have hij := congrFun (congrFun hp i) j
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.smul_mul, Matrix.mul_smul] at hij
      have hcomm : ∑ k : Fin R, out k i j * S.eval (p.1 • A, p.2 • B) k =
          ∑ k : Fin R, S.eval (p.1 • A, p.2 • B) k * out k i j :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hcomm, hij]
      ring
    exact (Asymptotics.isLittleO_zero _ _).congr' hev.symm EventuallyEq.rfl
  have hEq := hasPlaneJet2_cross_unique hlhs hrhs
  simp only [add_zero, zero_add] at hEq
  simpa [JetCircuit.bilinearJet, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using hEq

/-- Corollary: any valid real `SmoothCircuit` agreeing with `A * B` near `(0, 0)` obeys
    `Whole.separatedRank ℝ n ≤ 2 * R`. -/
theorem smoothCircuit_separatedRank_le {n R : ℕ}
    (S : SmoothCircuit (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (hS : S.IsValidJet)
    (w₀ : Whole.Square n ℝ)
    (A₀ : (Whole.Square n ℝ × Whole.Square n ℝ) →ₗ[ℝ] Whole.Square n ℝ)
    (out : Fin R → Whole.Square n ℝ)
    (hlocal : ∀ A B : Whole.Square n ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ),
      w₀ + A₀ (p.1 • A, p.2 • B) + ∑ k : Fin R, (S.eval (p.1 • A, p.2 • B) k) • out k =
        (p.1 • A) * (p.2 • B)) :
    Whole.separatedRank ℝ n ≤ 2 * R :=
  jetCircuit_separatedRank_le S.toJetCircuit out
    (smoothCircuit_bilinearJet_eq S hS w₀ A₀ out hlocal)

end SmoothBridge

/-! ### Section 2: Thermodynamic `9/4` Heat Floor Under Premise P -/

section RecordedFloor

/-- **Thermodynamic `9/4` Heat Floor Under Premise P (`recorded_smooth_matmul_heat_floor`):**
    Composes:
    1. `jetCircuit_separatedRank_le` (smooth `C²` 2-jet simulation: `separatedRank ℝ n ≤ 2 R`),
    2. the external `ω = 9/4` rank lower bound `rankLower` (explicit hypothesis), and
    3. **Premise P** (`rec : RecordPrice.PhysicalRecordSet Mem bath Finset.univ` +
       `hUniform : rec.run.UniformCellReset`: every one of the `R` nonlinear interactions
       writes a distinct fresh record on a steady finite-memory registrar whose cell resets
       erase uniform binary bits without source access).

    **Scope:** applies to smooth recorded processes satisfying Premise P; does **not** apply to
    reversible black-box multipliers with blank reuse (see `reversible_matmul_beats_nine_fourths`). -/
theorem recorded_smooth_matmul_heat_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset) :
    ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (R : ℝ) ∧
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ rec.run.totalHeat := by
  have hrank : Whole.separatedRank ℝ n ≤ 2 * R :=
    jetCircuit_separatedRank_le C out hcomp
  have hrankR : ((Whole.separatedRank ℝ n : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
    exact_mod_cast hrank
  have hgate : ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (R : ℝ) :=
    (rankLower n hn).trans hrankR
  have hrec := (rec.heat_ge_card_mul_landauer hUniform).2
  simp only [Finset.card_univ, Fintype.card_fin] at hrec
  have hlandauerPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  refine ⟨hgate, ?_⟩
  have hhalf : (1 / 2 : ℝ) * ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ (R : ℝ) := by linarith
  calc
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ)
      = ((1 / 2 : ℝ) * ((n : ℝ)) ^ (9 / 4 : ℝ)) * (bath.kT * Real.log 2) := by ring
    _ ≤ (R : ℝ) * (bath.kT * Real.log 2) :=
        mul_le_mul_of_nonneg_right hhalf hlandauerPos
    _ ≤ rec.run.totalHeat := hrec

/-- End-to-end version of `recorded_smooth_matmul_heat_floor` starting from an actual real
    `SmoothCircuit` agreeing with `A * B` near `(0, 0)` (Hypotheses H1–H4). -/
theorem recorded_smooth_circuit_heat_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (S : SmoothCircuit (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (hS : S.IsValidJet)
    (w₀ : Whole.Square n ℝ)
    (A₀ : (Whole.Square n ℝ × Whole.Square n ℝ) →ₗ[ℝ] Whole.Square n ℝ)
    (out : Fin R → Whole.Square n ℝ)
    (hlocal : ∀ A B : Whole.Square n ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (0 : ℝ × ℝ),
      w₀ + A₀ (p.1 • A, p.2 • B) + ∑ k : Fin R, (S.eval (p.1 • A, p.2 • B) k) • out k =
        (p.1 • A) * (p.2 • B))
    (rec : RecordPrice.PhysicalRecordSet Mem bath (Finset.univ : Finset (Fin R)))
    (hUniform : rec.run.UniformCellReset) :
    ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (R : ℝ) ∧
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ rec.run.totalHeat :=
  recorded_smooth_matmul_heat_floor hn rankLower S.toJetCircuit out
    (smoothCircuit_bilinearJet_eq S hS w₀ A₀ out hlocal) rec hUniform

end RecordedFloor

/-! ### Section 3: Companion Negative Witness — Reversible Uncomputation Beats `9/4` -/

section ReversibleNegativeWitness

/-- Output register bit-width `p_out = 2b + ⌈log₂ n⌉` sufficient to store each exact entry
    `C_{ij} = ∑_{k=1}^n A_{ik} B_{kj}` of the product of two `b`-bit `n × n` integer matrices. -/
def outputBitWidth (b n : ℕ) : ℕ :=
  2 * b + Nat.clog 2 n

/-- A thermodynamic heat-budget trace for reversible matrix multiplication with `M` intermediate
    multiply–uncompute steps (e.g. `M = n³` in a 2D Cannon systolic array) and `n²` output
    registers of bit-width `p_out = outputBitWidth b n`.

    **Scope note:** This structure models the **thermodynamic state-reset
    budget** of the intermediate scratch/output registers (how uncomputing scratch back to
    `scratchBlank` avoids intermediate Landauer heat while resetting `n²` `p_out`-bit outputs);
    it does not formalize the arithmetic array multiplying two matrices `A * B`. -/
structure ReversibleMatMulTrace (Src Scratch : Type*) [Fintype Src] [Fintype Scratch]
    [DecidableEq Scratch] (bath : Landauer.ThermalBath) (b n M : ℕ) where
  /-- Source distribution at each intermediate multiply–uncompute step `k : Fin M`. -/
  stepSrc : Fin M → Landauer.ProbDist Src
  /-- Deterministic intermediate product readout at step `k`. -/
  stepRead : Fin M → Src → Scratch
  /-- Reusable blank state of the scratch register. -/
  scratchBlank : Scratch
  /-- Reversible WRITE of intermediate product `k` into the blank scratch on `Src × Scratch`. -/
  stepWrite : Fin M → Landauer.ThermodynamicProcess (Ω := Src × Scratch) bath
  stepWrite_init : ∀ k, (stepWrite k).initial =
    (stepSrc k).prod (Landauer.ProbDist.pointMass scratchBlank)
  stepWrite_final : ∀ k, (stepWrite k).final =
    FeedbackBound.codeReadoutJoint (stepSrc k) (stepRead k)
  /-- Reversible UNCOMPUTE of intermediate product `k` back to blank on `Src × Scratch`. -/
  stepUnwrite : Fin M → Landauer.ThermodynamicProcess (Ω := Src × Scratch) bath
  stepUnwrite_init : ∀ k, (stepUnwrite k).initial =
    FeedbackBound.codeReadoutJoint (stepSrc k) (stepRead k)
  stepUnwrite_final : ∀ k, (stepUnwrite k).final =
    (stepSrc k).prod (Landauer.ProbDist.pointMass scratchBlank)
  /-- Joint `(source, output)` distribution of each of the `n²` output entries. -/
  outJoint : Fin n × Fin n → Landauer.ProbDist (Src × (Fin (outputBitWidth b n) → Bool))
  /-- Deterministic blank state for resetting each output register between runs. -/
  outBlank : Fin n × Fin n → (Fin (outputBitWidth b n) → Bool)
  /-- Irreversible RESET of each output register on `Fin p_out → Bool` alone (no source access). -/
  outReset : Fin n × Fin n → Landauer.ThermodynamicProcess (Ω := Fin (outputBitWidth b n) → Bool) bath
  outReset_init : ∀ e, (outReset e).initial = FeedbackBound.sndMarginal (outJoint e)
  outReset_final : ∀ e, (outReset e).final = Landauer.ProbDist.pointMass (outBlank e)

namespace ReversibleMatMulTrace

variable {Src Scratch : Type*} [Fintype Src] [Fintype Scratch] [DecidableEq Scratch]
  {bath : Landauer.ThermalBath} {b n M : ℕ}

/-- Total heat across all `M` intermediate write-and-uncompute cycles. -/
def intermediateHeat (T : ReversibleMatMulTrace Src Scratch bath b n M) : ℝ :=
  ∑ k : Fin M, ((T.stepWrite k).heat + (T.stepUnwrite k).heat)

/-- Total heat across all `n²` output register resets. -/
def outputResetHeat (T : ReversibleMatMulTrace Src Scratch bath b n M) : ℝ :=
  ∑ e : Fin n × Fin n, (T.outReset e).heat

/-- Total thermodynamic heat of the reversible matrix-multiplication cycle. -/
def totalHeat (T : ReversibleMatMulTrace Src Scratch bath b n M) : ℝ :=
  T.intermediateHeat + T.outputResetHeat

/-- Every reversible matrix-multiplication trace obeys `0 ≤ intermediateHeat` and
    `∑ e, k_B T · H(out_e) ≤ outputResetHeat ≤ totalHeat`, using `WriteResetCycle.reset_costs`. -/
theorem heat_lower_bounds (T : ReversibleMatMulTrace Src Scratch bath b n M) :
    0 ≤ T.intermediateHeat ∧
    (∑ e : Fin n × Fin n,
      bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal (T.outJoint e))) ≤
        T.outputResetHeat ∧
    (∑ e : Fin n × Fin n,
      bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal (T.outJoint e))) ≤
        T.totalHeat := by
  have hint : 0 ≤ T.intermediateHeat := by
    unfold intermediateHeat
    exact Finset.sum_nonneg fun k _ => add_nonneg
      (WriteResetCycle.write_heat_nonneg (T.stepWrite k) (T.stepWrite_init k) (T.stepWrite_final k))
      (WriteResetCycle.unwrite_heat_nonneg (T.stepUnwrite k) (T.stepUnwrite_init k) (T.stepUnwrite_final k))
  have hout : (∑ e : Fin n × Fin n,
      bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal (T.outJoint e))) ≤
        T.outputResetHeat := by
    unfold outputResetHeat
    exact Finset.sum_le_sum fun e _ =>
      (WriteResetCycle.reset_costs (T.outReset e) (T.outBlank e)
        (T.outReset_init e) (T.outReset_final e)).2.2.1
  exact ⟨hint, hout, by unfold totalHeat; linarith⟩

end ReversibleMatMulTrace

/-- For **any** number `M` of intermediate products (e.g. `M = n³`), there exists a valid
    `ReversibleMatMulTrace` whose `M` intermediate write-and-uncompute cycles dissipate `0` heat
    (via `WriteResetCycle.exists_zero_heat_write` and `WriteResetCycle.unwrite_free`) and whose
    `n²` output resets attain the exact `reset_costs` floor
    `∑ e, k_B T · H(out_e) ≤ n² p_out (k_B T ln 2)`. -/
theorem exists_reversible_matmul_trace {Src Scratch : Type*} [Fintype Src] [Fintype Scratch]
    [DecidableEq Scratch] (bath : Landauer.ThermalBath) (b n M : ℕ)
    (stepSrc : Fin M → Landauer.ProbDist Src)
    (stepRead : Fin M → Src → Scratch)
    (scratchBlank : Scratch)
    (outJoint : Fin n × Fin n → Landauer.ProbDist (Src × (Fin (outputBitWidth b n) → Bool)))
    (outBlank : Fin n × Fin n → (Fin (outputBitWidth b n) → Bool)) :
    ∃ T : ReversibleMatMulTrace Src Scratch bath b n M,
      T.intermediateHeat = 0 ∧
      T.outputResetHeat =
        ∑ e : Fin n × Fin n,
          bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal (outJoint e)) ∧
      T.totalHeat ≤ ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
  classical
  have hW : ∀ k : Fin M, ∃ w : Landauer.ThermodynamicProcess (Ω := Src × Scratch) bath,
      w.initial = (stepSrc k).prod (Landauer.ProbDist.pointMass scratchBlank) ∧
      w.final = FeedbackBound.codeReadoutJoint (stepSrc k) (stepRead k) ∧
      w.heat = 0 :=
    fun k => WriteResetCycle.exists_zero_heat_write bath (stepSrc k) (stepRead k) scratchBlank
  have hU : ∀ k : Fin M, ∃ u : Landauer.ThermodynamicProcess (Ω := Src × Scratch) bath,
      u.initial = FeedbackBound.codeReadoutJoint (stepSrc k) (stepRead k) ∧
      u.final = (stepSrc k).prod (Landauer.ProbDist.pointMass scratchBlank) ∧
      u.heat = 0 ∧
      FeedbackBound.sndMarginal u.final = Landauer.ProbDist.pointMass scratchBlank ∧
      Landauer.shannonEntropy (FeedbackBound.sndMarginal u.initial) -
        Landauer.shannonEntropy (FeedbackBound.sndMarginal u.final) =
          Landauer.shannonEntropy
            (FeedbackBound.sndMarginal (FeedbackBound.codeReadoutJoint (stepSrc k) (stepRead k))) :=
    fun k => WriteResetCycle.unwrite_free bath (stepSrc k) (stepRead k) scratchBlank
  have hR : ∀ e : Fin n × Fin n,
      ∃ r : Landauer.ThermodynamicProcess (Ω := Fin (outputBitWidth b n) → Bool) bath,
        r.initial = FeedbackBound.sndMarginal (outJoint e) ∧
        r.final = Landauer.ProbDist.pointMass (outBlank e) ∧
        r.heat = bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal (outJoint e)) :=
    fun e => WriteResetCycle.reset_cost_is_exact bath (outJoint e) (outBlank e)
  let T : ReversibleMatMulTrace Src Scratch bath b n M := {
    stepSrc := stepSrc
    stepRead := stepRead
    scratchBlank := scratchBlank
    stepWrite := fun k => (hW k).choose
    stepWrite_init := fun k => (hW k).choose_spec.1
    stepWrite_final := fun k => (hW k).choose_spec.2.1
    stepUnwrite := fun k => (hU k).choose
    stepUnwrite_init := fun k => (hU k).choose_spec.1
    stepUnwrite_final := fun k => (hU k).choose_spec.2.1
    outJoint := outJoint
    outBlank := outBlank
    outReset := fun e => (hR e).choose
    outReset_init := fun e => (hR e).choose_spec.1
    outReset_final := fun e => (hR e).choose_spec.2.1
  }
  have hint0 : T.intermediateHeat = 0 := by
    unfold ReversibleMatMulTrace.intermediateHeat
    refine Finset.sum_eq_zero fun k _ => ?_
    have hw0 : (T.stepWrite k).heat = 0 := (hW k).choose_spec.2.2
    have hu0 : (T.stepUnwrite k).heat = 0 := (hU k).choose_spec.2.2.1
    rw [hw0, hu0, add_zero]
  have houtEq : T.outputResetHeat =
      ∑ e : Fin n × Fin n,
        bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal (outJoint e)) := by
    unfold ReversibleMatMulTrace.outputResetHeat
    exact Finset.sum_congr rfl fun e _ => (hR e).choose_spec.2.2
  have houtLe : T.outputResetHeat ≤
      ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
    rw [houtEq]
    have hcard (e : Fin n × Fin n) :
        Landauer.shannonEntropy (FeedbackBound.sndMarginal (outJoint e)) ≤
          (outputBitWidth b n : ℝ) * Real.log 2 := by
      have h := Landauer.shannonEntropy_le_log_card (FeedbackBound.sndMarginal (outJoint e))
      have hcf : (Fintype.card (Fin (outputBitWidth b n) → Bool) : ℝ) =
          (2 : ℝ) ^ (outputBitWidth b n) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [hcf, Real.log_pow] at h
      exact h
    calc
      ∑ e : Fin n × Fin n,
          bath.kT * Landauer.shannonEntropy (FeedbackBound.sndMarginal (outJoint e))
        ≤ ∑ _e : Fin n × Fin n, bath.kT * ((outputBitWidth b n : ℝ) * Real.log 2) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hcard e) bath.kT_pos.le
      _ = ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  refine ⟨T, hint0, houtEq, ?_⟩
  unfold ReversibleMatMulTrace.totalHeat
  rw [hint0, zero_add]
  exact houtLe

/-- Asymptotic dominance: `n² (2b + ⌈log₂ n⌉) < (1/2) n^(9/4)` for all sufficiently large `n`. -/
theorem outputBitWidth_mul_sq_eventually_lt_nine_fourths (b : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((n * n * outputBitWidth b n : ℕ) : ℝ) < (1 / 2 : ℝ) * ((n : ℝ)) ^ (9 / 4 : ℝ) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    have ho := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    simpa [div_eq_mul_inv] using ho.tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => ((2 * b + 1 : ℝ)) / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4))
  have hsum : Tendsto
      (fun x : ℝ => ((2 * b + 1 : ℝ) + Real.log x / Real.log 2) / x ^ (1 / 4 : ℝ))
      atTop (𝓝 0) := by
    have hscaled : Tendsto (fun x : ℝ => (1 / Real.log 2) * (Real.log x / x ^ (1 / 4 : ℝ)))
        atTop (𝓝 0) := by
      simpa using hlog.const_mul (1 / Real.log 2)
    have hadd : Tendsto (fun x : ℝ =>
        ((2 * b + 1 : ℝ)) / x ^ (1 / 4 : ℝ) +
          (1 / Real.log 2) * (Real.log x / x ^ (1 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using hinv.add hscaled
    refine hadd.congr' ?_
    filter_upwards with x
    ring
  have hnat := hsum.comp tendsto_natCast_atTop_atTop
  have hev := hnat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev, eventually_ge_atTop (2 : ℕ)] with n hlt hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpowPos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hnPos _
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
    have hstep : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n).le
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlogle : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hdiv : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2Pos).mpr hlogle
    have hcast : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hstep
    linarith
  have hwidth : (outputBitWidth b n : ℝ) ≤ (2 * b + 1 : ℝ) + Real.log (n : ℝ) / Real.log 2 := by
    unfold outputBitWidth
    push_cast
    linarith
  have hratio : ((2 * b + 1 : ℝ) + Real.log (n : ℝ) / Real.log 2) <
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
    (div_lt_iff₀ hpowPos).mp hlt
  have hlt_width : (outputBitWidth b n : ℝ) < (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
    lt_of_le_of_lt hwidth hratio
  have hnsqPos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := mul_pos hnPos hnPos
  have hmul : (n : ℝ) * (n : ℝ) * (outputBitWidth b n : ℝ) <
      (n : ℝ) * (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) :=
    mul_lt_mul_of_pos_left hlt_width hnsqPos
  have hrpow : (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (9 / 4 : ℝ) := by
    have h2 : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq]
    rw [h2, ← Real.rpow_add hnPos]
    norm_num
  push_cast
  linarith [hmul, hrpow]

/-- **Companion Negative Witness (`reversible_matmul_beats_nine_fourths`):**
    When intermediate products execute reversibly on `Src × Scratch` (`WriteResetCycle.unwrite_free`,
    reusing blank scratch registers across time) and only the `n²` output registers of bit-width
    `p_out = 2b + ⌈log₂ n⌉` reset without source access (`WriteResetCycle.reset_costs`):
    1. For every `n` and **every** intermediate step count `M n` (e.g. `M n = n³` for Cannon's
       2D systolic array), there exists a valid thermodynamic trace with `intermediateHeat = 0`
       and exact output-reset heat `n² p_out (k_B T ln 2)` for uniform `p_out`-bit outputs
       (matching the `reset_costs` floor identically, and upper-bounding any output distribution).
    2. For all sufficiently large `n`, this exact reversible Landauer heat is **strictly below**
       the Premise-P heat floor `(1/2) (k_B T ln 2) n^(9/4)`.

    Together with `recorded_smooth_matmul_heat_floor`, this proves that Premise P (or
    preventing time-multiplexed blank reuse, Section 4) is strictly load-bearing for the
    `9/4` heat floor. -/
theorem reversible_matmul_beats_nine_fourths
    (bath : Landauer.ThermalBath) (b : ℕ) (M : ℕ → ℕ)
    {Src Scratch : ℕ → Type*} [∀ n, Fintype (Src n)] [∀ n, Fintype (Scratch n)]
    [∀ n, DecidableEq (Scratch n)]
    (stepSrc : ∀ n, Fin (M n) → Landauer.ProbDist (Src n))
    (stepRead : ∀ n, Fin (M n) → Src n → Scratch n)
    (scratchBlank : ∀ n, Scratch n)
    (outSrc : ∀ n, Landauer.ProbDist (Src n))
    (outBlank : ∀ n, Fin n × Fin n → (Fin (outputBitWidth b n) → Bool)) :
    (∀ n, ∃ T : ReversibleMatMulTrace (Src n) (Scratch n) bath b n (M n),
      T.intermediateHeat = 0 ∧
      T.outputResetHeat = ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
      T.totalHeat = ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2)) ∧
    (∀ᶠ n : ℕ in atTop,
      ∃ T : ReversibleMatMulTrace (Src n) (Scratch n) bath b n (M n),
        T.intermediateHeat = 0 ∧
        T.totalHeat = ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
        T.totalHeat < (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ)) := by
  have hex : ∀ n, ∃ T : ReversibleMatMulTrace (Src n) (Scratch n) bath b n (M n),
      T.intermediateHeat = 0 ∧
      T.outputResetHeat = ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) ∧
      T.totalHeat = ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
    intro n
    let outJoint : Fin n × Fin n →
        Landauer.ProbDist (Src n × (Fin (outputBitWidth b n) → Bool)) :=
      fun _ => (outSrc n).prod (Landauer.ProbDist.uniformBits (outputBitWidth b n))
    obtain ⟨T, hint0, houtEq, _⟩ :=
      exists_reversible_matmul_trace bath b n (M n) (stepSrc n) (stepRead n) (scratchBlank n)
        outJoint (outBlank n)
    have houtExact : T.outputResetHeat =
        ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2) := by
      rw [houtEq]
      simp only [outJoint, FeedbackBound.sndMarginal_prod, Landauer.shannonEntropy_uniformBits,
        Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring
    refine ⟨T, hint0, houtExact, ?_⟩
    unfold ReversibleMatMulTrace.totalHeat
    rw [hint0, zero_add, houtExact]
  refine ⟨hex, ?_⟩
  have hlandauerPos : 0 < bath.kT * Real.log 2 :=
    mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  filter_upwards [outputBitWidth_mul_sq_eventually_lt_nine_fourths b] with n hlt
  obtain ⟨T, hint0, _, htot⟩ := hex n
  refine ⟨T, hint0, htot, ?_⟩
  rw [htot]
  calc
    ((n * n * outputBitWidth b n : ℕ) : ℝ) * (bath.kT * Real.log 2)
      < ((1 / 2 : ℝ) * ((n : ℝ)) ^ (9 / 4 : ℝ)) * (bath.kT * Real.log 2) :=
        mul_lt_mul_of_pos_right hlt hlandauerPos
    _ = (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ) := by ring

end ReversibleNegativeWitness

/-! ### Section 4: Single-Tick Simultaneous Cut (No Time-Multiplexing of Blanks) -/

section SingleTickSimultaneousCut

/-- A **single-tick simultaneous cut** recording all `R` nonlinear interactions in parallel onto
    distinct physical cells `cellOf : Fin R → Mem` (`cellOf_injective`), forbidding time-multiplexed
    reuse of blank cells within a single tick.

    - **No native blanks:** each cell `cellOf k` starts carrying an unpredictable prior binary
      state (`ProbDist.uniformBit`) and must be prepared (reset on `Bool` alone) to a deterministic
      blank `prepBlank k` before the simultaneous write.
    - **Cold-start vs. sustained multi-tick caveat:** Because `unwrite_final`
      returns the `R` cells to `srcDist.prod (pointMass prepBlank)` at `heat = 0`, repeating
      `writeProc + unwriteProc` on ticks `2..N` pays zero further preparation heat unless prior
      records persist (`PersistentMultiTickCutRun` below). Thus `SimultaneousCutRun` establishes a
      **single cold-start tick** `R · k_B T ln 2` floor, whereas `PersistentMultiTickCutRun`
      establishes the **sustained per-tick** `R · k_B T ln 2` floor. -/
structure SimultaneousCutRun (Mem Src : Type*) [DecidableEq Mem] [Fintype Mem]
    [Fintype Src] (bath : Landauer.ThermalBath) (R : ℕ) where
  /-- Physical memory cell holding simultaneous interaction `k : Fin R` during the cut. -/
  cellOf : Fin R → Mem
  /-- Simultaneous distinctness: no two of the `R` products share a cell in one tick. -/
  cellOf_injective : Function.Injective cellOf
  /-- Deterministic blank state to which each of the `R` distinct cells is prepared. -/
  prepBlank : Fin R → Bool
  /-- Blank-preparation (erasure) process on cell `k` (`Bool` alone, no old-source access). -/
  prepProc : Fin R → Landauer.ThermodynamicProcess (Ω := Bool) bath
  /-- No native blanks: each cell initially holds an unpredictable binary state. -/
  prep_initial : ∀ k, (prepProc k).initial = Landauer.ProbDist.uniformBit
  /-- After preparation, cell `k` sits in the deterministic blank state `prepBlank k`. -/
  prep_final : ∀ k, (prepProc k).final = Landauer.ProbDist.pointMass (prepBlank k)
  /-- Source distribution for the simultaneous single-tick write. -/
  srcDist : Landauer.ProbDist Src
  /-- Simultaneous readout of all `R` binary records in one cut. -/
  readout : Src → (Fin R → Bool)
  /-- Simultaneous WRITE stroke on `Src × (Fin R → Bool)`. -/
  writeProc : Landauer.ThermodynamicProcess (Ω := Src × (Fin R → Bool)) bath
  write_initial : writeProc.initial = srcDist.prod (Landauer.ProbDist.pointMass prepBlank)
  write_final : writeProc.final = FeedbackBound.codeReadoutJoint srcDist readout
  /-- Reversible UNCOMPUTE stroke afterwards on `Src × (Fin R → Bool)` (free under Clausius). -/
  unwriteProc : Landauer.ThermodynamicProcess (Ω := Src × (Fin R → Bool)) bath
  unwrite_initial : unwriteProc.initial = FeedbackBound.codeReadoutJoint srcDist readout
  unwrite_final : unwriteProc.final = srcDist.prod (Landauer.ProbDist.pointMass prepBlank)

namespace SimultaneousCutRun

variable {Mem Src : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
  {bath : Landauer.ThermalBath} {R : ℕ}

/-- Total heat expended preparing the `R` distinct simultaneous blank cells. -/
def prepHeat (cut : SimultaneousCutRun Mem Src bath R) : ℝ :=
  ∑ k : Fin R, (cut.prepProc k).heat

/-- Total heat of the single-tick cut (preparation + simultaneous write + reversible uncompute). -/
def totalHeat (cut : SimultaneousCutRun Mem Src bath R) : ℝ :=
  cut.prepHeat + cut.writeProc.heat + cut.unwriteProc.heat

/-- Spatial floor: recording `R` products simultaneously requires at least `R` distinct cells. -/
theorem card_le_mem (cut : SimultaneousCutRun Mem Src bath R) :
    R ≤ Fintype.card Mem := by
  simpa using Fintype.card_le_of_injective cut.cellOf cut.cellOf_injective

/-- Preparation heat alone is at least `R * (k_B T ln 2)` across the `R` distinct physical
cells `(Finset.univ.image cut.cellOf).card = R` by the Second Law (`no_native_blank`). -/
theorem prepHeat_ge_card_mul_landauer (cut : SimultaneousCutRun Mem Src bath R) :
    (R : ℝ) * (bath.kT * Real.log 2) ≤ cut.prepHeat := by
  have hcard : (Finset.univ.image cut.cellOf).card = R := by
    rw [Finset.card_image_of_injective Finset.univ cut.cellOf_injective, Finset.card_fin]
  unfold prepHeat
  calc
    (R : ℝ) * (bath.kT * Real.log 2)
      = ((Finset.univ.image cut.cellOf).card : ℝ) * (bath.kT * Real.log 2) := by rw [hcard]
    _ = ∑ _k : Fin R, bath.kT * Real.log 2 := by
        rw [hcard]
        simp
    _ ≤ ∑ k : Fin R, (cut.prepProc k).heat := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := Landauer.heat_ge_of_second_law (cut.prepProc k)
        rw [cut.prep_initial k, cut.prep_final k, Landauer.shannonEntropy_uniformBit,
          Landauer.shannonEntropy_pointMass, sub_zero] at h
        exact h

/-- Total heat of the single-tick cut is at least `R * (k_B T ln 2)`, even when the simultaneous
    write and subsequent reversible uncomputation dissipate zero heat. -/
theorem totalHeat_ge_card_mul_landauer (cut : SimultaneousCutRun Mem Src bath R) :
    (R : ℝ) * (bath.kT * Real.log 2) ≤ cut.totalHeat := by
  have hprep := cut.prepHeat_ge_card_mul_landauer
  have hw := WriteResetCycle.write_heat_nonneg cut.writeProc cut.write_initial cut.write_final
  have hu := WriteResetCycle.unwrite_heat_nonneg cut.unwriteProc cut.unwrite_initial cut.unwrite_final
  unfold totalHeat
  linarith

/-- Sharpness witness: on any memory with `R` distinct cells, reversible write and reversible
    uncomputation (`WriteResetCycle.unwrite_free`) attain `writeProc.heat = 0` and
    `unwriteProc.heat = 0`, while blank preparation still locks `totalHeat = R * (k_B T ln 2)`. -/
theorem exists_attaining_floor (cellOf : Fin R → Mem) (hinj : Function.Injective cellOf)
    (srcDist : Landauer.ProbDist Src) (readout : Src → (Fin R → Bool))
    (prepBlank : Fin R → Bool) :
    ∃ cut : SimultaneousCutRun Mem Src bath R,
      cut.writeProc.heat = 0 ∧
      cut.unwriteProc.heat = 0 ∧
      cut.totalHeat = (R : ℝ) * (bath.kT * Real.log 2) := by
  obtain ⟨w, hw1, hw2, hw3⟩ :=
    WriteResetCycle.exists_zero_heat_write bath srcDist readout prepBlank
  obtain ⟨u, hu1, hu2, hu3, _, _⟩ :=
    WriteResetCycle.unwrite_free bath srcDist readout prepBlank
  let prepProc : Fin R → Landauer.ThermodynamicProcess (Ω := Bool) bath := fun k =>
    { initial := Landauer.ProbDist.uniformBit
      final := Landauer.ProbDist.pointMass (prepBlank k)
      heat := bath.kT * Real.log 2
      second_law := by
        exact Landauer.second_law_of_heat_ge_entropy_drop _ _ (le_of_eq (by
          rw [Landauer.shannonEntropy_uniformBit, Landauer.shannonEntropy_pointMass, sub_zero])) }
  refine ⟨⟨cellOf, hinj, prepBlank, prepProc, fun _ => rfl, fun _ => rfl,
    srcDist, readout, w, hw1, hw2, u, hu1, hu2⟩, hw3, hu3, ?_⟩
  unfold totalHeat prepHeat
  simp [prepProc, hw3, hu3]

end SimultaneousCutRun

/-- **Single-Tick Simultaneous Cut `9/4` Floor (`singleTick_simultaneous_matmul_heat_floor`):**
    If an `R`-gate `JetCircuit` computes `n × n` matrix multiplication and all `R` nonlinear
    interactions must be recorded simultaneously in one cut onto distinct cells of `Mem` with
    no native blanks (`SimultaneousCutRun`), then—**even allowing reversible uncomputation
    afterwards** (`WriteResetCycle.unwrite_free`, `unwriteProc.heat = 0`)—the external
    `ω = 9/4` bound forces:
    1. `n^(9/4) ≤ 2 R` nonlinear interactions,
    2. `n^(9/4) ≤ 2 |Mem|` distinct physical record cells in the cut, and
    3. `(1/2) (k_B T ln 2) n^(9/4) ≤ cut.totalHeat`.

    **Scope:** applies to simultaneous single-tick cuts (such as equal-time 3D turbulent cuts
    at the Kolmogorov scale), not to slow multi-tick reversible multipliers that reuse blanks
    across time (`reversible_matmul_beats_nine_fourths`). -/
theorem singleTick_simultaneous_matmul_heat_floor
    {Mem Src : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
    {bath : Landauer.ThermalBath} {n R : ℕ} (hn : 2 ≤ n)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (cut : SimultaneousCutRun Mem Src bath R) :
    ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (R : ℝ) ∧
    ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (Fintype.card Mem : ℝ) ∧
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ cut.totalHeat := by
  have hrank : Whole.separatedRank ℝ n ≤ 2 * R :=
    jetCircuit_separatedRank_le C out hcomp
  have hrankR : ((Whole.separatedRank ℝ n : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by
    exact_mod_cast hrank
  have hgate : ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (R : ℝ) :=
    (rankLower n hn).trans hrankR
  have hmemR : (R : ℝ) ≤ (Fintype.card Mem : ℝ) := by
    exact_mod_cast cut.card_le_mem
  have hmem : ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (Fintype.card Mem : ℝ) := by linarith
  have hheat := cut.totalHeat_ge_card_mul_landauer
  have hlandauerPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hhalf : (1 / 2 : ℝ) * ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ (R : ℝ) := by linarith
  refine ⟨hgate, hmem, ?_⟩
  calc
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ)
      = ((1 / 2 : ℝ) * ((n : ℝ)) ^ (9 / 4 : ℝ)) * (bath.kT * Real.log 2) := by ring
    _ ≤ (R : ℝ) * (bath.kT * Real.log 2) :=
        mul_le_mul_of_nonneg_right hhalf hlandauerPos
    _ ≤ cut.totalHeat := hheat

end SingleTickSimultaneousCut

/-! ### Section 4b: Multi-Tick Blank-Reuse Amortization vs. Persistent Multi-Tick Floor -/

section MultiTickPersistence

/-- **Multi-tick blank-reuse loophole (`multiTick_uncompute_amortizes_to_zero`):**
Whenever a `SimultaneousCutRun` attains reversible write (`writeProc.heat = 0`) and reversible
uncomputation (`unwriteProc.heat = 0`, returning the `R` cells to deterministic blanks
`cut.unwrite_final = cut.write_initial`), repeating `writeProc + unwriteProc` for ticks `2..N`
matches `initial = final` identically with zero further preparation heat. Consequently, cumulative
heat stays pinned at `cut.prepHeat` and the amortized heat per tick tends to `0` as `N → ∞`. -/
theorem multiTick_uncompute_amortizes_to_zero
    {Mem Src : Type*} [DecidableEq Mem] [Fintype Mem] [Fintype Src]
    {bath : Landauer.ThermalBath} {R : ℕ}
    (cut : SimultaneousCutRun Mem Src bath R)
    (hw : cut.writeProc.heat = 0) (hu : cut.unwriteProc.heat = 0) :
    cut.unwriteProc.final = cut.writeProc.initial ∧
    (∀ N : ℕ, 1 ≤ N →
      cut.prepHeat + ∑ _j : Fin (N - 1), (cut.writeProc.heat + cut.unwriteProc.heat) =
        cut.prepHeat) ∧
    Filter.Tendsto
      (fun N : ℕ =>
        (cut.prepHeat + ∑ _j : Fin (N - 1), (cut.writeProc.heat + cut.unwriteProc.heat)) /
          (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hchain : cut.unwriteProc.final = cut.writeProc.initial :=
    cut.unwrite_final.trans cut.write_initial.symm
  have hconst : ∀ N : ℕ,
      cut.prepHeat + ∑ _j : Fin (N - 1), (cut.writeProc.heat + cut.unwriteProc.heat) =
        cut.prepHeat := by
    intro N
    simp [hw, hu]
  refine ⟨hchain, fun N _ => hconst N, ?_⟩
  simp_rw [hconst]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- **Persistent multi-tick cut run (`PersistentMultiTickCutRun`):**
When records persist across `N` consecutive ticks (no free reversible uncomputation of earlier
records), each tick `j : Fin N` must overwrite `R` distinct physical cells `cellOf j k` carrying
at least `1` bit (`ln 2` nats) of unpredictable prior entropy (`prior_entropy_ge`) to fresh
deterministic blanks `targetBlank j k` without accessing the old source. -/
structure PersistentMultiTickCutRun (Mem : Type*) [DecidableEq Mem] [Fintype Mem]
    (bath : Landauer.ThermalBath) (R N : ℕ) where
  /-- Physical cell assigned to interaction `k` at tick `j`. -/
  cellOf : Fin N → Fin R → Mem
  /-- Simultaneous distinctness within each tick `j`. -/
  cellOf_injective : ∀ j : Fin N, Function.Injective (cellOf j)
  /-- Prior binary state distribution held on cell `(j, k)` before tick `j` overwrites it. -/
  priorDist : Fin N → Fin R → Landauer.ProbDist Bool
  /-- Persistence / loss of old-source correlation: ≥ 1 bit (`ln 2` nats) of entropy must go. -/
  prior_entropy_ge : ∀ j k, Real.log 2 ≤ Landauer.shannonEntropy (priorDist j k)
  /-- Target blank bit to which cell `(j, k)` is overwritten. -/
  targetBlank : Fin N → Fin R → Bool
  /-- Local overwrite process on cell `(j, k)` alone (`Bool`). -/
  overwriteProc : Fin N → Fin R → Landauer.ThermodynamicProcess (Ω := Bool) bath
  overwrite_initial : ∀ j k, (overwriteProc j k).initial = priorDist j k
  overwrite_final : ∀ j k, (overwriteProc j k).final =
    Landauer.ProbDist.pointMass (targetBlank j k)

namespace PersistentMultiTickCutRun

/-- Cumulative overwrite heat dissipated over all `N` persistent ticks. -/
def totalHeat {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {R N : ℕ}
    (run : PersistentMultiTickCutRun Mem bath R N) : ℝ :=
  ∑ j : Fin N, ∑ k : Fin R, (run.overwriteProc j k).heat

/-- **Total heat across `N` persistent ticks:** at least `N * R * (k_B T ln 2)`. -/
theorem totalHeat_ge {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {R N : ℕ}
    (run : PersistentMultiTickCutRun Mem bath R N) :
    (N : ℝ) * (R : ℝ) * (bath.kT * Real.log 2) ≤ run.totalHeat := by
  have hTick : ∀ j : Fin N,
      (R : ℝ) * (bath.kT * Real.log 2) ≤ ∑ k : Fin R, (run.overwriteProc j k).heat := by
    intro j
    have hcard : (Finset.univ.image (run.cellOf j)).card = R := by
      rw [Finset.card_image_of_injective Finset.univ (run.cellOf_injective j), Finset.card_fin]
    calc
      (R : ℝ) * (bath.kT * Real.log 2)
        = ((Finset.univ.image (run.cellOf j)).card : ℝ) * (bath.kT * Real.log 2) := by
            rw [hcard]
      _ = ∑ _k : Fin R, bath.kT * Real.log 2 := by
            rw [hcard]
            simp
      _ ≤ ∑ k : Fin R, (run.overwriteProc j k).heat := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h := Landauer.heat_ge_of_second_law (run.overwriteProc j k)
            rw [run.overwrite_initial j k, run.overwrite_final j k,
              Landauer.shannonEntropy_pointMass, sub_zero] at h
            have hEnt : bath.kT * Real.log 2 ≤
                bath.kT * Landauer.shannonEntropy (run.priorDist j k) :=
              mul_le_mul_of_nonneg_left (run.prior_entropy_ge j k) bath.kT_pos.le
            exact hEnt.trans h
  unfold totalHeat
  calc
    (N : ℝ) * (R : ℝ) * (bath.kT * Real.log 2)
      = ∑ _j : Fin N, (R : ℝ) * (bath.kT * Real.log 2) := by simp [mul_assoc]
    _ ≤ ∑ j : Fin N, ∑ k : Fin R, (run.overwriteProc j k).heat :=
        Finset.sum_le_sum fun j _ => hTick j

/-- **Sustained per-tick heat floor:** across any `N ≥ 1` persistent ticks (no blank reuse),
amortized heat per tick stays floored at `R * (k_B T ln 2)`. -/
theorem per_tick_heat_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {R N : ℕ} (hN : 1 ≤ N)
    (run : PersistentMultiTickCutRun Mem bath R N) :
    (R : ℝ) * (bath.kT * Real.log 2) ≤ run.totalHeat / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  rw [le_div_iff₀ hNpos]
  have h := run.totalHeat_ge
  linarith

end PersistentMultiTickCutRun

/-- **Sustained multi-tick `9/4` per-tick floor (`persistent_multiTick_matmul_per_tick_floor`):**
For any `N ≥ 1` persistent recorded ticks of an `R`-gate `JetCircuit` computing `n × n` matrix
multiplication under `rankLower`, the amortized heat per tick stays floored at
`(1/2) (k_B T ln 2) n^(9/4) ≤ run.totalHeat / N`. -/
theorem persistent_multiTick_matmul_per_tick_floor
    {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {n R N : ℕ} (hn : 2 ≤ n) (hN : 1 ≤ N)
    (rankLower : ∀ m : ℕ, 2 ≤ m → ((m : ℝ)) ^ (9 / 4 : ℝ) ≤ ((Whole.separatedRank ℝ m : ℕ) : ℝ))
    (C : JetCircuit ℝ (Whole.Square n ℝ × Whole.Square n ℝ) R)
    (out : Fin R → Whole.Square n ℝ)
    (hcomp : ∀ A B, C.bilinearJet out A B = A * B)
    (run : PersistentMultiTickCutRun Mem bath R N) :
    ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (R : ℝ) ∧
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ run.totalHeat / (N : ℝ) := by
  have hrank : Whole.separatedRank ℝ n ≤ 2 * R := jetCircuit_separatedRank_le C out hcomp
  have hrankR : ((Whole.separatedRank ℝ n : ℕ) : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hrank
  have hgate : ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ 2 * (R : ℝ) := (rankLower n hn).trans hrankR
  have hhalf : (1 / 2 : ℝ) * ((n : ℝ)) ^ (9 / 4 : ℝ) ≤ (R : ℝ) := by linarith
  have hlandauerPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  refine ⟨hgate, ?_⟩
  calc
    (1 / 2 : ℝ) * (bath.kT * Real.log 2) * ((n : ℝ)) ^ (9 / 4 : ℝ)
      = ((1 / 2 : ℝ) * ((n : ℝ)) ^ (9 / 4 : ℝ)) * (bath.kT * Real.log 2) := by ring
    _ ≤ (R : ℝ) * (bath.kT * Real.log 2) := mul_le_mul_of_nonneg_right hhalf hlandauerPos
    _ ≤ run.totalHeat / (N : ℝ) := run.per_tick_heat_floor hN

end MultiTickPersistence

end Unification.PhysicalMatMulFloor

#print axioms Unification.PhysicalMatMulFloor.multiTick_uncompute_amortizes_to_zero
#print axioms Unification.PhysicalMatMulFloor.PersistentMultiTickCutRun.totalHeat_ge
#print axioms Unification.PhysicalMatMulFloor.PersistentMultiTickCutRun.per_tick_heat_floor
#print axioms Unification.PhysicalMatMulFloor.persistent_multiTick_matmul_per_tick_floor

-- Audit coverage for every theorem proved in Unification.PhysicalMatMulFloor
#print axioms Unification.PhysicalMatMulFloor.JetCircuit.evalVal_ofPolySLP
#print axioms Unification.PhysicalMatMulFloor.JetCircuit.evalCrossJet_decomp
#print axioms Unification.PhysicalMatMulFloor.JetCircuit.separated_bilinearJet
#print axioms Unification.PhysicalMatMulFloor.jetCircuit_separatedRank_le
#print axioms Unification.PhysicalMatMulFloor.hasPlaneJet2_comp_binaryJet2
#print axioms Unification.PhysicalMatMulFloor.hasPlaneJet2_cross_unique
#print axioms Unification.PhysicalMatMulFloor.SmoothCircuit.eval_hasPlaneJet2
#print axioms Unification.PhysicalMatMulFloor.smoothCircuit_bilinearJet_eq
#print axioms Unification.PhysicalMatMulFloor.smoothCircuit_separatedRank_le
#print axioms Unification.PhysicalMatMulFloor.recorded_smooth_matmul_heat_floor
#print axioms Unification.PhysicalMatMulFloor.recorded_smooth_circuit_heat_floor
#print axioms Unification.PhysicalMatMulFloor.ReversibleMatMulTrace.heat_lower_bounds
#print axioms Unification.PhysicalMatMulFloor.exists_reversible_matmul_trace
#print axioms Unification.PhysicalMatMulFloor.outputBitWidth_mul_sq_eventually_lt_nine_fourths
#print axioms Unification.PhysicalMatMulFloor.reversible_matmul_beats_nine_fourths
#print axioms Unification.PhysicalMatMulFloor.SimultaneousCutRun.card_le_mem
#print axioms Unification.PhysicalMatMulFloor.SimultaneousCutRun.prepHeat_ge_card_mul_landauer
#print axioms Unification.PhysicalMatMulFloor.SimultaneousCutRun.totalHeat_ge_card_mul_landauer
#print axioms Unification.PhysicalMatMulFloor.SimultaneousCutRun.exists_attaining_floor
#print axioms Unification.PhysicalMatMulFloor.singleTick_simultaneous_matmul_heat_floor
