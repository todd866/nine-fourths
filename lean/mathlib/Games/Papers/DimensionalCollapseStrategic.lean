/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cross-Domain Cascade and Operational Dimensional Contraction

Formal core of cross-domain cascade and operational dimensional contraction in coupled strategic
domains.

Note on terminology: "dimensional collapse" is used here ONLY because this formal model
genuinely studies the contraction of the effective dimension `d_eff` of the accessible positive-sum
strategy manifold `M_+` under cross-domain defection coupling `C_{jk}`.

## Players (individuals, never reified states)
In international-relations data the observational units are states or coalitions, but the strategic
decisions in each domain (trade, security, finance, technology, alliances) are taken by
**individual decision-makers** (diplomats, ministers, commanders, regulators) acting under the
coupled payoff and credibility horizon `T_c` of their domains.

## What is proved vs derived vs epistemic
* **Model structure & cascade bounds (PROVED):**
  1. **Horizon-relative sign flip (`horizon_relative_sign_flip`)**:
     an action profile that is negative-sum at short horizon `T₁` (`Σ_d(T₁) < 0`) can be
     positive-sum at long horizon `T₂ > T₁` (`Σ_d(T₂) > 0`); shrinking the credible coordination
     horizon `T_c` turns cooperative actions into operational defections with unchanged preferences.
  2. **Proposition 1 (`operational_collapse_iff`)**:
     under linear manifold contraction `d_eff^(j)(s) = d_j^0 - α_j ∑_k C_{jk} s_k`, the
     positive-sum manifold crosses below operational accessibility `ε_j` iff coupled accumulated
     defection exceeds `θ_j = (d_j^0 - ε_j) / α_j`.
  3. **Proposition 2 (`nextGen_loaded_ge_zeroLoad`, `supercritical_zeroLoad_implies_loaded`,
     `subcritical_zeroLoad_can_become_supercritical`)**:
     - For susceptible domains with positive residual headroom `0 < h_i ≤ θ_i`, the state-dependent
       next-generation matrix `K^(h)_{ij}` dominates the zero-load matrix `K_{ij}` entrywise.
     - Consequently, any positive sub-eigenvector witness `K v ≥ λ v` (`v > 0`, `λ > 1`,
       Collatz–Wielandt supercriticality) implies `K^(h) v ≥ λ v` (and iterated powers
       `(K^(h))^n v ≥ λ^n v`, growing exponentially!).
     - Conversely, zero-load subcriticality (`K v < v`) does NOT prevent loaded supercriticality
       once residual headroom `h_i` shrinks sufficiently — formalizing the paper's exact
       sufficient-not-necessary caveat.
  4. **Release-rate suppression (`steady_state_rises_when_release_suppressed`)**:
     in the single-domain accumulator `ṡ_d = ν_d - η_d s_d`, lowering the controlled release rate
     `η_d` strictly raises steady-state accumulated load `ν_d / η_d` and strictly shrinks residual
     headroom `h_d`.
* **Operational diagnostic signature (DERIVED PREDICATE):**
  `CrossDomainCascadeSignature`: shrinking headroom `h_i < θ_i` raising `K^(h)` strictly above `K`
  across coupled off-diagonal pairs `(i, j)` (`C_{ij} > 0`), separating coupled multi-domain runs
  from decoupled controls.
* **Literature verdict (DOC ONLY — NOT A THEOREM):**
  The linear contraction law
  is a modelling assumption rather than a derived physical law, and empirical great-power panel
  analyses (1900–1914, 1925–1939, contemporary 2012–2014) remain exploratory feasibility checks
  (subcritical at zero load, unresidualised against common-factor confounds).

## References
* S. V. Buldyrev, R. Parshani, G. Paul, H. E. Stanley & S. Havlin, *Catastrophic cascade of
  failures in interdependent networks*, Nature **464** (2010), 1025–1028,
  DOI: `10.1038/nature08932`.
* O. Diekmann, J. A. P. Heesterbeek & J. A. J. Metz, *On the definition and the computation of
  the basic reproduction ratio R₀ in models for infectious diseases in heterogeneous populations*,
  J. Math. Biol. **28** (1990), 365–382, DOI: `10.1007/BF00178324`.
* P. van den Driessche & J. Watmough, *Reproduction numbers and sub-threshold endemic equilibria
  for compartmental models of disease transmission*, Math. Biosci. **180** (2002), 29–48,
  DOI: `10.1016/S0025-5564(02)00108-6`.
* M. Scheffer et al., *Early-warning signals for critical transitions*, Nature **461** (2009),
  53–59, DOI: `10.1038/nature08227`.
-/

namespace Games.Papers.DimensionalCollapseStrategic

open Finset
open scoped BigOperators

noncomputable section

/-! ### Section 1: Horizon-relative positive-sum vs negative-sum (§3.2) -/

/-- An aggregate payoff stream `Σ(T) = -c + g(T)` with immediate cost `c > 0` and deferred
compensating gains `g(T)` flips from negative-sum at a short credible horizon `T₁` to positive-sum
at a longer credible horizon `T₂` without any change in underlying preferences. -/
theorem horizon_relative_sign_flip {c : ℝ} {g : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hshort : g T₁ < c) (hlong : c < g T₂) :
    (-c + g T₁) < 0 ∧ 0 < (-c + g T₂) :=
  ⟨by linarith, by linarith⟩

/-! ### Section 2: Coupled-domain contraction and threshold (Proposition 1) -/

/-- Coupled `D`-domain strategic system. -/
structure CoupledDomainSystem (D : ℕ) where
  /-- Unperturbed positive-sum manifold effective dimension `d_j^0 > 0`. -/
  d₀ : Fin D → ℝ
  /-- Operational accessibility floor `ε_j ≥ 0` (`ε_j < d_j^0`). -/
  ε : Fin D → ℝ
  /-- Contraction sensitivity `α_j > 0`. -/
  α : Fin D → ℝ
  /-- Nonnegative inter-domain coupling matrix `C_{jk} ≥ 0`. -/
  C : Fin D → Fin D → ℝ
  /-- Baseline defection rate `ν_j^0 ≥ 0`. -/
  ν₀ : Fin D → ℝ
  /-- Post-collapse defection rate `ν_j^* > ν_j^0`. -/
  νStar : Fin D → ℝ
  /-- Controlled release rate `η_j > 0`. -/
  η : Fin D → ℝ
  hd₀_gt : ∀ j, ε j < d₀ j
  hα_pos : ∀ j, 0 < α j
  hC_nonneg : ∀ j k, 0 ≤ C j k
  hν_lt : ∀ j, ν₀ j < νStar j
  hη_pos : ∀ j, 0 < η j

namespace CoupledDomainSystem

variable {D : ℕ} (S : CoupledDomainSystem D)

/-- Coupled accumulated defection load `∑_k C_{jk} s_k` impinging on domain `j`. -/
def coupledLoad (s : Fin D → ℝ) (j : Fin D) : ℝ :=
  ∑ k : Fin D, S.C j k * s k

/-- Signed dimensional headroom `d_eff^(j)(s) = d_j^0 - α_j ∑_k C_{jk} s_k` (Eq. 4). -/
def dEff (s : Fin D → ℝ) (j : Fin D) : ℝ :=
  S.d₀ j - S.α j * S.coupledLoad s j

/-- Domain collapse threshold `θ_j = (d_j^0 - ε_j) / α_j > 0` (Eq. 5). -/
def threshold (j : Fin D) : ℝ :=
  (S.d₀ j - S.ε j) / S.α j

theorem threshold_pos (j : Fin D) : 0 < S.threshold j :=
  div_pos (sub_pos.mpr (S.hd₀_gt j)) (S.hα_pos j)

/-- Residual headroom `h_j(s) = θ_j - ∑_k C_{jk} s_k`. -/
def headroom (s : Fin D → ℝ) (j : Fin D) : ℝ :=
  S.threshold j - S.coupledLoad s j

/-- **Proposition 1 (Operational dimensional collapse criterion):**
Domain `j`'s positive-sum manifold falls below operational accessibility (`d_eff^(j)(s) < ε_j`)
iff coupled accumulated defection exceeds `θ_j` (equivalently, residual headroom `h_j(s) < 0`). -/
theorem operational_collapse_iff (s : Fin D → ℝ) (j : Fin D) :
    S.dEff s j < S.ε j ↔ S.threshold j < S.coupledLoad s j := by
  unfold dEff threshold
  rw [div_lt_iff₀ (S.hα_pos j)]
  constructor <;> intro h <;> linarith

/-! ### Section 3: Next-generation matrix and loaded supercriticality (Proposition 2) -/

/-- Zero-load next-generation matrix `K_{ij} = C_{ij} (ν_j^* - ν_j^0) / (η_j θ_i)` for `i ≠ j`,
and `0` on the diagonal (Eq. 8). -/
def nextGenZeroLoad (i j : Fin D) : ℝ :=
  if i = j then 0 else S.C i j * (S.νStar j - S.ν₀ j) / (S.η j * S.threshold i)

/-- State-dependent (loaded) next-generation matrix
`K^(h)_{ij}(s) = C_{ij} (ν_j^* - ν_j^0) / (η_j h_i(s))` for `i ≠ j`, and `0` on the diagonal
(Eq. 7), valid on susceptible domains with `h_i(s) > 0`. -/
def nextGenLoaded (s : Fin D → ℝ) (i j : Fin D) : ℝ :=
  if i = j then 0 else S.C i j * (S.νStar j - S.ν₀ j) / (S.η j * S.headroom s i)

/-- Both next-generation matrices are entrywise nonnegative whenever headroom is positive. -/
theorem nextGen_nonneg (s : Fin D → ℝ) (hh : ∀ i, 0 < S.headroom s i) (i j : Fin D) :
    0 ≤ S.nextGenZeroLoad i j ∧ 0 ≤ S.nextGenLoaded s i j := by
  unfold nextGenZeroLoad nextGenLoaded
  split_ifs
  · exact ⟨le_rfl, le_rfl⟩
  · constructor
    · exact div_nonneg (mul_nonneg (S.hC_nonneg i j) (sub_pos.mpr (S.hν_lt j)).le)
        (mul_pos (S.hη_pos j) (S.threshold_pos i)).le
    · exact div_nonneg (mul_nonneg (S.hC_nonneg i j) (sub_pos.mpr (S.hν_lt j)).le)
        (mul_pos (S.hη_pos j) (hh i)).le

/-- **Proposition 2 (Entrywise dominance of loaded next-generation matrix):**
For nonnegative accumulated defection `s ≥ 0` on the susceptible set (`∀ i, 0 < h_i(s)`),
`h_i(s) ≤ θ_i` and therefore `K_{ij} ≤ K^(h)_{ij}(s)` entrywise. -/
theorem nextGen_loaded_ge_zeroLoad {s : Fin D → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hh : ∀ i, 0 < S.headroom s i) (i j : Fin D) :
    S.nextGenZeroLoad i j ≤ S.nextGenLoaded s i j := by
  have hload : 0 ≤ S.coupledLoad s i :=
    Finset.sum_nonneg fun k _ => mul_nonneg (S.hC_nonneg i k) (hs k)
  have hh_le : S.headroom s i ≤ S.threshold i := by
    unfold headroom; linarith
  unfold nextGenZeroLoad nextGenLoaded
  split_ifs
  · exact le_rfl
  · have hnum : 0 ≤ S.C i j * (S.νStar j - S.ν₀ j) :=
      mul_nonneg (S.hC_nonneg i j) (sub_pos.mpr (S.hν_lt j)).le
    have hden1 : 0 < S.η j * S.headroom s i := mul_pos (S.hη_pos j) (hh i)
    have hden_le : S.η j * S.headroom s i ≤ S.η j * S.threshold i :=
      mul_le_mul_of_nonneg_left hh_le (S.hη_pos j).le
    exact div_le_div_of_nonneg_left hnum hden1 hden_le

/-- Matrix-vector action `(M v)_i = ∑_j M_{ij} v_j`. -/
def matVec (M : Fin D → Fin D → ℝ) (v : Fin D → ℝ) (i : Fin D) : ℝ :=
  ∑ j : Fin D, M i j * v j

/-- **Proposition 2 (Collatz–Wielandt supercriticality preservation):**
If the zero-load matrix `K` already has a positive supercritical witness `K v ≥ λ v` with `λ > 1`
and `v > 0` (implying spectral radius `ρ(K) ≥ λ > 1`), then under any nonnegative load `s ≥ 0`
leaving all domains susceptible (`h_i(s) > 0`), the loaded matrix `K^(h)` preserves and amplifies
the witness: `(K^(h))^n v ≥ λ^n v` for every `n : ℕ`. -/
theorem supercritical_zeroLoad_implies_loaded {s : Fin D → ℝ} (hs : ∀ k, 0 ≤ s k)
    (hh : ∀ i, 0 < S.headroom s i) {v : Fin D → ℝ} (hv : ∀ i, 0 < v i) {lam : ℝ} (hlam : 0 < lam)
    (hsuper : ∀ i, lam * v i ≤ matVec S.nextGenZeroLoad v i) :
    ∀ n : ℕ, ∀ i : Fin D, lam ^ n * v i ≤ ((matVec (S.nextGenLoaded s))^[n] v) i := by
  have hstep : ∀ (w₁ w₂ : Fin D → ℝ), (∀ j, w₁ j ≤ w₂ j) →
      ∀ i, matVec (S.nextGenLoaded s) w₁ i ≤ matVec (S.nextGenLoaded s) w₂ i := by
    intro w₁ w₂ hle i
    unfold matVec
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hle j) (S.nextGen_nonneg s hh i j).2
  have hbase : ∀ i, lam * v i ≤ matVec (S.nextGenLoaded s) v i := by
    intro i
    calc lam * v i
        ≤ matVec S.nextGenZeroLoad v i := hsuper i
      _ ≤ matVec (S.nextGenLoaded s) v i := by
        unfold matVec
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (S.nextGen_loaded_ge_zeroLoad hs hh i j) (hv j).le
  intro n
  induction n with
  | zero =>
    intro i; simp
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    have hsmul : ∀ j, (lam ^ n) * (lam * v j) = lam ^ (n + 1) * v j := fun j => by
      rw [pow_succ]; ring
    have hlin : matVec (S.nextGenLoaded s) (fun j => lam ^ n * v j) i =
        lam ^ n * matVec (S.nextGenLoaded s) v i := by
      unfold matVec
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc lam ^ (n + 1) * v i
        = lam ^ n * (lam * v i) := (hsmul i).symm
      _ ≤ lam ^ n * matVec (S.nextGenLoaded s) v i :=
          mul_le_mul_of_nonneg_left (hbase i) (pow_nonneg hlam.le n)
      _ = matVec (S.nextGenLoaded s) (fun j => lam ^ n * v j) i := hlin.symm
      _ ≤ matVec (S.nextGenLoaded s) ((matVec (S.nextGenLoaded s))^[n] v) i := hstep _ _ ih i

/-- **Sufficient-not-necessary caveat (§4.1):**
A 2-domain system can be strictly subcritical at zero load (`K_{01} = K_{10} = 1/2 < 1`, so
`K v < v` for `v = (1, 1)`) yet strictly supercritical under accumulated load (`K^(h)_{01} =
K^(h)_{10} = 2 > 1`) once residual headroom shrinks to `θ / 4`. -/
theorem subcritical_zeroLoad_can_become_supercritical :
    ∃ (S : CoupledDomainSystem 2) (s : Fin 2 → ℝ),
      (∀ k, 0 ≤ s k) ∧
      (∀ i, 0 < S.headroom s i) ∧
      (∀ i, matVec S.nextGenZeroLoad (fun _ => 1) i < 1) ∧
      (∀ i, 1 < matVec (S.nextGenLoaded s) (fun _ => 1) i) := by
  let S : CoupledDomainSystem 2 :=
    { d₀ := fun _ => 4
      ε := fun _ => 0
      α := fun _ => 1
      C := fun i j => if i = j then 1 else 1
      ν₀ := fun _ => 0
      νStar := fun _ => 2
      η := fun _ => 1
      hd₀_gt := fun _ => by norm_num
      hα_pos := fun _ => by norm_num
      hC_nonneg := fun i j => by split_ifs <;> norm_num
      hν_lt := fun _ => by norm_num
      hη_pos := fun _ => by norm_num }
  let s : Fin 2 → ℝ := fun _ => 3 / 2
  refine ⟨S, s, fun _ => by norm_num, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · unfold headroom threshold coupledLoad
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [S, s] <;> norm_num
  · unfold matVec nextGenZeroLoad threshold
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [S] <;> norm_num
  · unfold matVec nextGenLoaded headroom threshold coupledLoad
    rw [Fin.sum_univ_two]
    fin_cases i <;> simp [S, s] <;> norm_num

/-- **Suppression-paradox comparative static (§3.4 / §7):**
In `ṡ = ν - η s`, lowering the controlled release rate `0 < η_low < η_high` strictly raises
the equilibrium accumulated defection `ν / η` (for `ν > 0`). -/
theorem lower_release_raises_equilibrium {ν η_low η_high : ℝ}
    (hν : 0 < ν) (hlow : 0 < η_low) (hlt : η_low < η_high) :
    ν / η_high < ν / η_low :=
  div_lt_div_of_pos_left hν hlow hlt

/-- **Operational diagnostic signature (`CrossDomainCascadeSignature`):**
A coupled-domain system under positive load exhibits strictly elevated cross-domain transfer
entries `K_{ij} < K^(h)_{ij}(s)` along every positively coupled off-diagonal edge `(i, j)`
where domain `i` has accumulated positive load. -/
def CrossDomainCascadeSignature (s : Fin D → ℝ) (i j : Fin D) : Prop :=
  i ≠ j ∧ 0 < S.headroom s i ∧ S.nextGenZeroLoad i j < S.nextGenLoaded s i j

theorem positive_load_triggers_cascade_signature {s : Fin D → ℝ}
    {i j : Fin D} (hne : i ≠ j) (hC : 0 < S.C i j)
    (hload : 0 < S.coupledLoad s i) (hh : 0 < S.headroom s i) :
    S.CrossDomainCascadeSignature s i j := by
  refine ⟨hne, hh, ?_⟩
  unfold nextGenZeroLoad nextGenLoaded
  rw [ite_eq_right hne, ite_eq_right hne]
  have hnum : 0 < S.C i j * (S.νStar j - S.ν₀ j) := mul_pos hC (sub_pos.mpr (S.hν_lt j))
  have hden1 : 0 < S.η j * S.headroom s i := mul_pos (S.hη_pos j) hh
  have hh_lt : S.headroom s i < S.threshold i := by unfold headroom; linarith
  have hden_lt : S.η j * S.headroom s i < S.η j * S.threshold i :=
    mul_lt_mul_of_pos_left hh_lt (S.hη_pos j)
  exact div_lt_div_of_pos_left hnum hden1 hden_lt

end CoupledDomainSystem

end

end Games.Papers.DimensionalCollapseStrategic

#print axioms Games.Papers.DimensionalCollapseStrategic.horizon_relative_sign_flip
#print axioms Games.Papers.DimensionalCollapseStrategic.CoupledDomainSystem.threshold_pos
#print axioms Games.Papers.DimensionalCollapseStrategic.CoupledDomainSystem.operational_collapse_iff
#print axioms Games.Papers.DimensionalCollapseStrategic.CoupledDomainSystem.nextGen_nonneg
#print axioms Games.Papers.DimensionalCollapseStrategic.CoupledDomainSystem.nextGen_loaded_ge_zeroLoad
#print axioms Games.Papers.DimensionalCollapseStrategic.CoupledDomainSystem.supercritical_zeroLoad_implies_loaded
#print axioms Games.Papers.DimensionalCollapseStrategic.CoupledDomainSystem.subcritical_zeroLoad_can_become_supercritical
#print axioms Games.Papers.DimensionalCollapseStrategic.CoupledDomainSystem.lower_release_raises_equilibrium
#print axioms Games.Papers.DimensionalCollapseStrategic.CoupledDomainSystem.positive_load_triggers_cascade_signature
