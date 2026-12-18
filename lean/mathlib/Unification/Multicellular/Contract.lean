/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Unification.Multicellular.ComplexityProfile

/-!
# The Multicellular Contract: Cooperation, Cheating, and Integrated Surveillance

Formalizes the multicellular contract as a multi-level conflict between cell-level private
replication and organism-level collective viability, identifying the cheater (cancer) with a
single-axis replicator whose multiscale output profile collapses while the cooperative
organism maintains a rich multi-scale profile. Proves that a contract enforced solely by
low-dimensional surface markers is evadable (marker masquerade: PD-L1 analogue), whereas
integrated multi-axis surveillance with binding counterfactual verification is not.

## Verified Literature Grounding

* C. A. Aktipis, A. M. Boddy, G. Jansen, U. Hibner, M. E. Hochberg, C. C. Maley, and
  G. S. Wilkinson (2015), *"Cancer across the tree of life: cooperation and cheating in
  multicellularity,"* *Philosophical Transactions of the Royal Society B: Biological Sciences*
  **370**(1673), 20140219, doi `10.1098/rstb.2014.0219`.
* R. E. Michod and D. Roze (2001), *"Cooperation and conflict in the evolution of
  multicellularity,"* *Heredity* **86**(1), 1–7, doi `10.1046/j.1365-2540.2001.00808.x`.
* R. E. Michod (2007), *"Evolution of individuality during the transition from unicellular
  to multicellular life,"* *Proceedings of the National Academy of Sciences* **104**(Suppl 1),
  8613–8618, doi `10.1073/pnas.0701489104`.
* K. Kärre, H.-G. Ljunggren, G. Piontek, and R. Kiessling (1986), *"Selective rejection of
  H-2-deficient lymphoma variants suggests alternative immune defence strategy,"* *Nature*
  **319**(6055), 675–678, doi `10.1038/319675a0` (missing-self hypothesis).
* P. Matzinger (1994), *"Tolerance, danger, and the extended family,"* *Annual Review of
  Immunology* **12**, 991–1045, doi `10.1146/annurev.iy.12.040194.005015` (the danger model).
* T. W. McKeithan (1995), *"Kinetic proofreading in T-cell receptor signal transduction,"*
  *Proceedings of the National Academy of Sciences* **92**(11), 5042–5046,
  doi `10.1073/pnas.92.11.5042`.
* Y. Iwai, M. Ishida, Y. Tanaka, T. Okazaki, T. Honjo, and N. Minato (2002), *"Involvement of
  PD-L1 on tumor cells in the escape from host immune system and tumor immunotherapy by PD-L1
  blockade,"* *Proceedings of the National Academy of Sciences* **99**(19), 12293–12297,
  doi `10.1073/pnas.192461099`.

## Main Results

1. **Effective dimension of a cellular objective (`SensitiveOn`, `activeAxes`, `effectiveDim`,
   `IsSingleAxis`):**
   * `single_axis_effectiveDim_eq_one` and `single_axis_blind_to_orthogonal_axes`: a single-axis
     replicator has `effectiveDim = 1` and leaves all `n - 1` orthogonal collective axes
     completely unconstrained.
   * `single_axis_objective_output_collapses_at_coarse_scales`: couples `IsSingleAxis` with
     `BoundedCumulativeDeviation` to prove coarse-scale Sample Entropy collapse.
2. **The multicellular contract and fitness transfer (`MulticellularContract`):**
   * `cooperation_is_restraint_dilemma`: unchecked proliferation strictly maximizes private
     cellular payoff while collapsing collective organism fitness to `0`; restrained cooperation
     at `r = 1 / 2` uniquely maximizes organism viability × fecundity.
   * `fitness_transfer_stabilizes_restraint`: transferring fitness weight `λ` from cell to
     organism above the critical threshold `λ > b / (b + v)` shifts the optimal cell strategy
     strictly into the restrained interior `r*(λ) < 1` (Michod 2007).
   * `cheater_profile_collapses_while_organism_rich`: pairs the single-axis cheater's
     coarse-scale collapse with a rich multi-scale organismal witness retaining strictly positive
     Sample Entropy at scale `τ = 2`.
3. **Marker masquerade vs. integrated surveillance:**
   * `immune_check_flags_single_axis` and `immune_check_clears_complex_objective`.
   * `masquerade_possible_under_self_report` and `pdl1_checkpoint_evasion`: any contract
     enforced solely by low-dimensional self-controlled markers is evadable (PD-L1 analogue).
   * `BindingDimensionCert`, `certified_commitment_implies_effectiveDim_ge`,
     `masquerade_impossible_with_certified_signal`, `single_axis_cannot_forge_certificate`,
     and `markers_are_low_dim_record_of_synapse`: integrated multi-axis verification cannot be
     forged by a single-axis cheater and lowers the uncensored readout MSE floor.

## Epistemic Status

All theorems below are machine-checked from their stated definitions. Identifying biological
cancer cheating, somatic restraint, PD-L1 immune escape, and T-cell immunological synapses
with these formal models is an empirical hypothesis (`ClaimStatus.conjecture`).
-/

namespace Unification.Multicellular.Contract

noncomputable section

open scoped Classical
open Finset
open Unification.Multicellular
open Unification.Multicellular.ComplexityProfile

/-! ## Section 1: Effective Dimension of a Cellular Objective -/

/-- An objective `U : (Fin n → ℝ) → ℝ` is sensitive to coordinate axis `i` if varying
coordinate `i` alone changes the objective value at some state `x`. -/
def SensitiveOn {n : ℕ} (U : (Fin n → ℝ) → ℝ) (i : Fin n) : Prop :=
  ∃ (x : Fin n → ℝ) (v : ℝ), U (Function.update x i v) ≠ U x

/-- The set of coordinate axes to which objective `U` is genuinely sensitive. -/
def activeAxes {n : ℕ} (U : (Fin n → ℝ) → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => SensitiveOn U i

/-- The **effective dimension** of an objective `U : (Fin n → ℝ) → ℝ`: the number of
independent state axes that `U` actually depends on. -/
def effectiveDim {n : ℕ} (U : (Fin n → ℝ) → ℝ) : ℕ :=
  (activeAxes U).card

/-- The set of coordinate axes to which objective `U` is completely blind. -/
def blindAxes {n : ℕ} (U : (Fin n → ℝ) → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ¬ SensitiveOn U i

/-- An objective `U` is **single-axis on `i₀`** (e.g. a cheater cell optimising private
replication alone) if it depends solely on coordinate `i₀` and is non-constant on `i₀`. -/
def IsSingleAxis {n : ℕ} (U : (Fin n → ℝ) → ℝ) (i₀ : Fin n) : Prop :=
  (∀ x y : Fin n → ℝ, x i₀ = y i₀ → U x = U y) ∧ SensitiveOn U i₀

/-- Active axes and blind axes partition all `n` axes of the state space. -/
theorem effectiveDim_add_blindAxes_card {n : ℕ} (U : (Fin n → ℝ) → ℝ) :
    effectiveDim U + (blindAxes U).card = n := by
  unfold effectiveDim activeAxes blindAxes
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => SensitiveOn U i)
  simpa [Finset.card_univ, Fintype.card_fin] using h

/-- Effective dimension never exceeds ambient dimension `n`. -/
theorem effectiveDim_le {n : ℕ} (U : (Fin n → ℝ) → ℝ) :
    effectiveDim U ≤ n := by
  have h := effectiveDim_add_blindAxes_card U
  omega

/-- Any objective sensitive to at least one axis has effective dimension at least `1`. -/
theorem effectiveDim_pos_of_sensitive {n : ℕ} {U : (Fin n → ℝ) → ℝ} {i : Fin n}
    (h : SensitiveOn U i) :
    1 ≤ effectiveDim U := by
  unfold effectiveDim activeAxes
  have hmem : i ∈ Finset.univ.filter (fun j => SensitiveOn U j) := by
    simp [h]
  exact Finset.card_pos.mpr ⟨i, hmem⟩

/-- Any objective factoring through a single axis `i₀` (and non-constant on `i₀`) has
`activeAxes U = {i₀}`. -/
theorem single_axis_activeAxes_eq {n : ℕ} {U : (Fin n → ℝ) → ℝ} {i₀ : Fin n}
    (hsingle : IsSingleAxis U i₀) :
    activeAxes U = {i₀} := by
  ext j
  simp only [activeAxes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨x, v, hne⟩
    by_contra hji
    have hsame : Function.update x j v i₀ = x i₀ := Function.update_of_ne (Ne.symm hji) v x
    exact hne (hsingle.1 _ _ hsame)
  · rintro rfl
    exact hsingle.2

/-- **Single-axis effective dimension equals 1:** any single-axis objective has
`effectiveDim U = 1`. -/
theorem single_axis_effectiveDim_eq_one {n : ℕ} {U : (Fin n → ℝ) → ℝ} {i₀ : Fin n}
    (hsingle : IsSingleAxis U i₀) :
    effectiveDim U = 1 := by
  unfold effectiveDim
  rw [single_axis_activeAxes_eq hsingle]
  simp

/-- **Blindness to all `n - 1` orthogonal axes:** a single-axis objective on `i₀` is invariant
to arbitrary changes along any other axis `j ≠ i₀`, so a single-axis replicator can drive any
orthogonal tissue or organismal homeostasis axis to any value `v` while keeping `U` unchanged,
driving any weighted collective function `w₁ * x i₀ + w₂ * x j` (`w₂ ≠ 0`) to any target value
`targetWhole`. -/
theorem single_axis_blind_to_orthogonal_axes {n : ℕ} {U : (Fin n → ℝ) → ℝ} {i₀ j : Fin n}
    (hsingle : IsSingleAxis U i₀) (hne : j ≠ i₀) (x : Fin n → ℝ) :
    (∀ v : ℝ, U (Function.update x j v) = U x) ∧
    (∀ (w₁ w₂ targetWhole : ℝ), w₂ ≠ 0 →
      ∃ v : ℝ,
        U (Function.update x j v) = U x ∧
        w₁ * (Function.update x j v) i₀ + w₂ * (Function.update x j v) j = targetWhole) := by
  have hinv : ∀ v : ℝ, U (Function.update x j v) = U x := by
    intro v
    exact hsingle.1 _ _ (Function.update_of_ne (Ne.symm hne) v x)
  refine ⟨hinv, ?_⟩
  intro w₁ w₂ targetWhole hw₂
  obtain ⟨v, _, hval⟩ := coordinate_cut_blind_to_dropped_axis (w₁ := w₁) (w₂ := w₂)
    (x₀ := x i₀) (v := targetWhole) hw₂
  refine ⟨v, hinv v, ?_⟩
  rw [Function.update_of_ne (Ne.symm hne), Function.update_self]
  exact hval

/-- Canonical single-axis cheater (cancer) replicator objective on `Fin n → ℝ`: maximizes
only private replication coordinate `0`, blind to all `n - 1` collective somatic axes. -/
def replicatorObjective (n : ℕ) (hn : 0 < n) : (Fin n → ℝ) → ℝ :=
  fun x => x ⟨0, hn⟩

theorem replicatorObjective_isSingleAxis {n : ℕ} (hn : 0 < n) :
    IsSingleAxis (replicatorObjective n hn) ⟨0, hn⟩ := by
  refine ⟨fun x y h => h, ?_⟩
  refine ⟨fun _ => 0, 1, ?_⟩
  simp [replicatorObjective]

theorem replicatorObjective_effectiveDim_eq_one {n : ℕ} (hn : 0 < n) :
    effectiveDim (replicatorObjective n hn) = 1 :=
  single_axis_effectiveDim_eq_one (replicatorObjective_isSingleAxis hn)

/-- **Single-Axis Objective Coupled with Coarse-Scale Output Collapse:**
If a cell optimizes a single-axis objective `U` (`IsSingleAxis U i₀`) and its observed output
process `x` fluctuates with bounded cumulative deviation `B` around a scalar target, then
simultaneously:
1. `effectiveDim U = 1` and `(blindAxes U).card = n - 1`, and
2. for every tolerance `r > 0`, there exists a coarse scale threshold `τ₀ > 0` beyond which
   `sampleEntropy N m r (coarseGrain τ x) = 0` for all `τ ≥ τ₀`, `N`, and `m`. -/
theorem single_axis_objective_output_collapses_at_coarse_scales
    {n : ℕ} {U : (Fin n → ℝ) → ℝ} {i₀ : Fin n} (hsingle : IsSingleAxis U i₀)
    {x : ℕ → ℝ} {target B r : ℝ}
    (hb : BoundedCumulativeDeviation x target B) (hr : 0 < r) :
    effectiveDim U = 1 ∧
      (blindAxes U).card = n - 1 ∧
      ∃ τ₀ : ℕ, 0 < τ₀ ∧ ∀ τ : ℕ, τ₀ ≤ τ → ∀ N m : ℕ,
        sampleEntropy N m r (coarseGrain τ x) = 0 := by
  have heff := single_axis_effectiveDim_eq_one hsingle
  have hsum := effectiveDim_add_blindAxes_card U
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * B / r)
  refine ⟨heff, by omega, k + 1, Nat.succ_pos k, fun τ hτ N m => ?_⟩
  have hτpos : 0 < τ := by omega
  have hcoarse : 4 * B / r < (τ : ℝ) := by
    have : (k : ℝ) < (τ : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  exact (single_axis_bounded_deviation_collapses_at_coarse_scales hb hr hτpos hcoarse N m).2.1

/-! ## Section 2: The Multicellular Contract — Cooperation as Restraint & Fitness Transfer -/

/-- Minimal multicellular fitness trade-off model (Aktipis et al. 2015; Michod & Roze 2001;
Michod 2007):
a cell allocates proliferation effort `r ∈ [0, 1]` (leaving somatic restraint `1 - r`).
* **Cell-level private replication payoff**: `privatePayoff r = repBenefit * r` (maximized at
  unchecked proliferation `r = 1`).
* **Organism-level collective payoff**: `organismPayoff r = orgScale * r * (1 - r)` (product
  of somatic viability `1 - r` and reproductive output `r`, maximized strictly in the interior
  at `r = 1 / 2` and collapsing to `0` at unchecked proliferation `r = 1`). -/
structure MulticellularPayoff where
  /-- Cell-level marginal payoff of private replication (`repBenefit > 0`). -/
  repBenefit : ℝ
  repBenefit_pos : 0 < repBenefit
  /-- Organism-level fitness scale coupling viability and fecundity (`orgScale > 0`). -/
  orgScale : ℝ
  orgScale_pos : 0 < orgScale

namespace MulticellularPayoff

/-- Private cell-level replication payoff at proliferation effort `r`. -/
def privatePayoff (M : MulticellularPayoff) (r : ℝ) : ℝ :=
  M.repBenefit * r

/-- Collective organism-level viability × fecundity payoff at proliferation effort `r`. -/
def organismPayoff (M : MulticellularPayoff) (r : ℝ) : ℝ :=
  M.orgScale * r * (1 - r)

/-- Fitness-transferred composite payoff with organism-level transfer weight `λ ∈ [0, 1]`
(Michod 2007): `W_λ(r) = (1 - λ) * privatePayoff r + λ * organismPayoff r`. -/
def transferredPayoff (M : MulticellularPayoff) (lam r : ℝ) : ℝ :=
  (1 - lam) * M.privatePayoff r + lam * M.organismPayoff r

/-- Interior optimum of `transferredPayoff` when fitness transfer `lam > 0` dominates private
proliferation: `r*(lam) = ((1 - lam) * repBenefit + lam * orgScale) / (2 * lam * orgScale)`. -/
def transferredOptimum (M : MulticellularPayoff) (lam : ℝ) : ℝ :=
  ((1 - lam) * M.repBenefit + lam * M.orgScale) / (2 * lam * M.orgScale)

/-- **Cooperation as Restraint (Multi-Level Social Dilemma):**
1. At the cell level, unchecked proliferation (`r = 1`) strictly dominates every restrained
   cooperative strategy `r ∈ (0, 1)`.
2. At the organism level, unchecked proliferation collapses collective fitness to `0`, whereas
   every restrained strategy `r ∈ (0, 1)` yields strictly positive organism fitness, uniquely
   maximized at `r = 1 / 2`. -/
theorem cooperation_is_restraint_dilemma (M : MulticellularPayoff) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    M.privatePayoff r < M.privatePayoff 1 ∧
      M.organismPayoff 1 = 0 ∧
      0 < M.organismPayoff r ∧
      M.organismPayoff r ≤ M.organismPayoff (1 / 2) ∧
      (r ≠ 1 / 2 → M.organismPayoff r < M.organismPayoff (1 / 2)) := by
  have hpriv : M.privatePayoff r < M.privatePayoff 1 := by
    unfold privatePayoff
    nlinarith [M.repBenefit_pos]
  have horg1 : M.organismPayoff 1 = 0 := by
    unfold organismPayoff; ring
  have horgPos : 0 < M.organismPayoff r := by
    unfold organismPayoff
    have h1r : 0 < 1 - r := by linarith
    exact mul_pos (mul_pos M.orgScale_pos hr0) h1r
  have hdiff : M.organismPayoff (1 / 2) - M.organismPayoff r =
      M.orgScale * (r - 1 / 2) ^ 2 := by
    unfold organismPayoff; ring
  have hle : M.organismPayoff r ≤ M.organismPayoff (1 / 2) := by
    have hsq : 0 ≤ M.orgScale * (r - 1 / 2) ^ 2 := mul_nonneg M.orgScale_pos.le (sq_nonneg _)
    linarith
  have hlt : r ≠ 1 / 2 → M.organismPayoff r < M.organismPayoff (1 / 2) := by
    intro hne
    have hsub : r - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
    have hsq : 0 < M.orgScale * (r - 1 / 2) ^ 2 :=
      mul_pos M.orgScale_pos (sq_pos_of_ne_zero hsub)
    linarith
  exact ⟨hpriv, horg1, horgPos, hle, hlt⟩

/-- **Fitness Transfer Stabilizes Restraint (Michod & Roze 2001; Michod 2007):**
Whenever organism-level fitness transfer weight `lam ∈ (0, 1]` exceeds the critical threshold
`repBenefit / (repBenefit + orgScale)`:
1. The composite payoff's unconstrained maximizer `r* = transferredOptimum M lam` lies
   strictly inside the restrained cooperative interval `(1 / 2, 1)` (or `= 1 / 2` at `lam = 1`).
2. `r*` strictly outperforms unchecked cheater proliferation (`r = 1`) under the transferred
   payoff, by the exact quadratic margin `lam * orgScale * (1 - r*) ^ 2 > 0`.
3. Every proliferation level `r ≠ r*` yields strictly lower transferred payoff than `r*`. -/
theorem fitness_transfer_stabilizes_restraint (M : MulticellularPayoff) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hthresh : M.repBenefit / (M.repBenefit + M.orgScale) < lam) :
    (1 / 2 ≤ M.transferredOptimum lam ∧ M.transferredOptimum lam < 1) ∧
    (∀ r : ℝ, r ≠ M.transferredOptimum lam →
      M.transferredPayoff lam r < M.transferredPayoff lam (M.transferredOptimum lam)) ∧
    M.transferredPayoff lam 1 < M.transferredPayoff lam (M.transferredOptimum lam) := by
  have hden : 0 < 2 * lam * M.orgScale :=
    mul_pos (mul_pos (by norm_num) hlam0) M.orgScale_pos
  have hsumPos : 0 < M.repBenefit + M.orgScale := by linarith [M.repBenefit_pos, M.orgScale_pos]
  have hcrit : M.repBenefit < lam * (M.repBenefit + M.orgScale) :=
    (div_lt_iff₀ hsumPos).mp hthresh
  have hopt_ge : 1 / 2 ≤ M.transferredOptimum lam := by
    unfold transferredOptimum
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden]
    nlinarith [M.repBenefit_pos]
  have hopt_lt : M.transferredOptimum lam < 1 := by
    unfold transferredOptimum
    rw [div_lt_one hden]
    nlinarith
  have hquad : ∀ r : ℝ,
      M.transferredPayoff lam (M.transferredOptimum lam) - M.transferredPayoff lam r =
        lam * M.orgScale * (r - M.transferredOptimum lam) ^ 2 := by
    intro r
    unfold transferredPayoff privatePayoff organismPayoff transferredOptimum
    have hlam_ne : lam ≠ 0 := hlam0.ne'
    have horg_ne : M.orgScale ≠ 0 := M.orgScale_pos.ne'
    field_simp [hlam_ne, horg_ne]
    ring
  have hstrict : ∀ r : ℝ, r ≠ M.transferredOptimum lam →
      M.transferredPayoff lam r < M.transferredPayoff lam (M.transferredOptimum lam) := by
    intro r hne
    have hpos : 0 < lam * M.orgScale * (r - M.transferredOptimum lam) ^ 2 :=
      mul_pos (mul_pos hlam0 M.orgScale_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith [hquad r]
  exact ⟨⟨hopt_ge, hopt_lt⟩, hstrict, hstrict 1 (ne_of_gt hopt_lt)⟩

end MulticellularPayoff

/-- **Cheater Profile Collapses While Organism Profile Is Rich:**
Unites the multicellular replicator cheater with multiscale complexity profiles:
1. For any `n ≥ 2`, `replicatorObjective n` has `effectiveDim = 1` and `n - 1` blind collective
   axes.
2. Any bounded-deviation output process `xCheat` driven by the single-axis replicator collapses
   to `sampleEntropy = 0` beyond scale `τ₀`.
3. On concrete witnesses at scale `τ = 2`, the periodic alternating cheater stream collapses to
   `sampleEntropy = 0`, whereas the rich multi-scale organismal stream `richSampleReal` retains
   strictly positive Sample Entropy. -/
theorem cheater_profile_collapses_while_organism_rich {n : ℕ} (hn : 2 ≤ n)
    {xCheat : ℕ → ℝ} {target B r : ℝ}
    (hb : BoundedCumulativeDeviation xCheat target B) (hr : 0 < r) :
    effectiveDim (replicatorObjective n (by omega)) = 1 ∧
      (blindAxes (replicatorObjective n (by omega))).card = n - 1 ∧
      (∃ τ₀ : ℕ, 0 < τ₀ ∧ ∀ τ : ℕ, τ₀ ≤ τ → ∀ N m : ℕ,
        sampleEntropy N m r (coarseGrain τ xCheat) = 0) ∧
      sampleEntropy 8 1 ((1 : ℝ) / 2) (coarseGrain 2 alternatingReal) = 0 ∧
      0 < sampleEntropy 8 1 ((1 : ℝ) / 2) (coarseGrain 2 richSampleReal) := by
  have hsingle := single_axis_objective_output_collapses_at_coarse_scales
    (replicatorObjective_isSingleAxis (by omega : 0 < n)) hb hr
  have hsep := rich_vs_single_axis_multiscale_separation
  exact ⟨hsingle.1, hsingle.2.1, hsingle.2.2, hsep.1, hsep.2⟩

/-! ## Section 3: Surveillance Check, Marker Masquerade (PD-L1), and Certified Surveillance -/

/-- A **dimension surveillance check** flags any cellular objective whose effective dimension
falls strictly below threshold `τ`. -/
def immuneFlags {n : ℕ} (τ : ℕ) (U : (Fin n → ℝ) → ℝ) : Prop :=
  effectiveDim U < τ

/-- Every single-axis cheater (replication-only cell) is flagged by any check with threshold
`τ ≥ 2`. -/
theorem immune_check_flags_single_axis {n τ : ℕ} {U : (Fin n → ℝ) → ℝ} {i₀ : Fin n}
    (hsingle : IsSingleAxis U i₀) (hτ : 2 ≤ τ) :
    immuneFlags τ U := by
  unfold immuneFlags
  rw [single_axis_effectiveDim_eq_one hsingle]
  omega

/-- Any cooperative cellular objective genuinely sensitive on at least `τ` distinct axes clears
the surveillance check. -/
theorem immune_check_clears_complex_objective {n τ : ℕ} {U : (Fin n → ℝ) → ℝ}
    (S : Finset (Fin n)) (hcard : τ ≤ S.card) (hsens : ∀ i ∈ S, SensitiveOn U i) :
    ¬ immuneFlags τ U := by
  unfold immuneFlags effectiveDim activeAxes
  have hsub : S ⊆ Finset.univ.filter (fun i => SensitiveOn U i) := by
    intro i hi
    simp [hsens i hi]
  have hle : τ ≤ (Finset.univ.filter (fun i => SensitiveOn U i)).card :=
    le_trans hcard (Finset.card_le_card hsub)
  omega

/-- **Marker Masquerade Under Self-Controlled Signals:**
If a surveillance detector `detect : Signal → Bool` acts solely on a low-dimensional surface
signal controlled by the cell itself, and *any* benign signal `sBenign` exists, then every
single-axis cheater (`immuneFlags τ U`) admits a masquerade strategy that evades detection. -/
theorem masquerade_possible_under_self_report {n τ : ℕ} {Signal : Type*}
    (detect : Signal → Bool)
    (hbenign : ∃ sBenign : Signal, detect sBenign = false) :
    ∃ masquerade : ((Fin n → ℝ) → ℝ) → Signal,
      ∀ U : (Fin n → ℝ) → ℝ, immuneFlags τ U → detect (masquerade U) = false := by
  obtain ⟨sBenign, hs⟩ := hbenign
  exact ⟨fun _ => sBenign, fun _ _ => hs⟩

/-- **Quantitative Inhibitory-Marker (PD-L1) Evasion (Iwai et al. 2002):**
When single-shot effector activation depends on a linear score `complexitySignal - pdL1`
exceeding `actThreshold`, a cheater cell controlling its inhibitory surface ligand `pdL1 ≥ 0`
can always choose `pdL1` to suppress activation strictly below threshold. -/
theorem pdl1_checkpoint_evasion (complexitySignal actThreshold : ℝ) :
    ∃ pdL1 : ℝ, 0 ≤ pdL1 ∧ complexitySignal - pdL1 < actThreshold := by
  refine ⟨max 0 (complexitySignal - actThreshold + 1), le_max_left _ _, ?_⟩
  have hge : complexitySignal - actThreshold + 1 ≤ max 0 (complexitySignal - actThreshold + 1) :=
    le_max_right _ _
  linarith

/-- A **Binding Dimension Certificate** (`BindingDimensionCert U τ`) for a cell's committed
multi-axis dynamics `U` at dimension threshold `τ`: exhibits at least `τ` distinct axes
together with verified counterfactual perturbation witnesses demonstrating genuine sensitivity
of `U` along each axis. -/
structure BindingDimensionCert {n : ℕ} (U : (Fin n → ℝ) → ℝ) (τ : ℕ) where
  /-- Set of distinct state axes verified by counterfactual perturbation probes. -/
  witnessAxes : Finset (Fin n)
  /-- At least `τ` distinct axes are verified. -/
  axes_card_ge : τ ≤ witnessAxes.card
  /-- Base evaluation state for each verified axis. -/
  baseState : Fin n → (Fin n → ℝ)
  /-- Perturbed coordinate value for each verified axis. -/
  altVal : Fin n → ℝ
  /-- Verified counterfactual response of `U` on every axis in `witnessAxes`. -/
  verified_response : ∀ i ∈ witnessAxes,
    U (Function.update (baseState i) i (altVal i)) ≠ U (baseState i)

/-- **Soundness of Integrated Counterfactual Surveillance:**
Possessing a valid `BindingDimensionCert U τ` mathematically implies `τ ≤ effectiveDim U`. -/
theorem certified_commitment_implies_effectiveDim_ge {n τ : ℕ} {U : (Fin n → ℝ) → ℝ}
    (cert : BindingDimensionCert U τ) :
    τ ≤ effectiveDim U := by
  unfold effectiveDim activeAxes
  have hsub : cert.witnessAxes ⊆ Finset.univ.filter (fun i => SensitiveOn U i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨cert.baseState i, cert.altVal i, cert.verified_response i hi⟩
  exact le_trans cert.axes_card_ge (Finset.card_le_card hsub)

/-- **Impossibility of Masquerade Under Integrated Certified Surveillance:**
No low-dimensional cheater (`immuneFlags τ U`) can ever produce a valid
`BindingDimensionCert U τ`. -/
theorem masquerade_impossible_with_certified_signal {n τ : ℕ} {U : (Fin n → ℝ) → ℝ}
    (hlow : immuneFlags τ U) :
    IsEmpty (BindingDimensionCert U τ) := by
  refine ⟨fun cert => ?_⟩
  have hge := certified_commitment_implies_effectiveDim_ge cert
  unfold immuneFlags at hlow
  omega

/-- Corollary: no single-axis cheater can forge integrated multi-axis verification at any
threshold `τ ≥ 2`. -/
theorem single_axis_cannot_forge_certificate {n τ : ℕ} {U : (Fin n → ℝ) → ℝ} {i₀ : Fin n}
    (hsingle : IsSingleAxis U i₀) (hτ : 2 ≤ τ) :
    IsEmpty (BindingDimensionCert U τ) :=
  masquerade_impossible_with_certified_signal (immune_check_flags_single_axis hsingle hτ)

/-! ## Section 4: Surface Markers as a Low-Dimensional Record of the Immunological Synapse -/

/-- Low-dimensional surface marker readout visible to a single-shot assay (peptide-MHC
presentation and inhibitory checkpoint display, cf. Kärre et al. 1986; Matzinger 1994). -/
inductive SurfaceMarker : Type
  /-- Surface markers appear normal / self-tolerant. -/
  | normalSelfDisplay
  /-- Missing-self or danger/abnormal surface presentation (Kärre et al. 1986; Matzinger 1994). -/
  | missingSelfOrAbnormal
  deriving DecidableEq, Repr

instance : Fintype SurfaceMarker where
  elems := {.normalSelfDisplay, .missingSelfOrAbnormal}
  complete m := by cases m <;> simp

/-- Target cell state examined during extended immunological synapse contact, pairing
low-dimensional surface markers with genuine multi-scale cellular complexity and interactive
multi-channel synapse verification. -/
structure ImmuneTargetState where
  /-- Low-dimensional surface marker display (peptide-MHC and checkpoint ligands). -/
  surfaceMarker : SurfaceMarker
  /-- Whether the target cell's internal multi-scale dynamics remain genuinely high-dimensional. -/
  highDimComplexity : Bool
  /-- Whether multi-channel interactive probing (kinetic proofreading / binding commitment)
  verifies genuine responsiveness rather than static marker masquerade. -/
  certifiedInteractivePass : Bool
  deriving DecidableEq, Repr

/-- Effector surveillance outcome. -/
inductive ImmuneAction : Type
  /-- Tolerate a genuinely cooperative, complex cell. -/
  | tolerate
  /-- Trigger cytotoxic clearance on an uncertified low-dimensional cheater. -/
  | clearOrHalt
  /-- Inspect / escalate on an anomalous surface marker with intact underlying complexity. -/
  | inspectAndLog
  deriving DecidableEq, Repr

/-- Low-dimensional surface marker readout: observes only `surfaceMarker`. -/
def markerReadout (_ : Unit) (t : ImmuneTargetState) : SurfaceMarker :=
  t.surfaceMarker

/-- Integrated immunological synapse decision rule: clears any cell lacking genuine
high-dimensional complexity or interactive verification; tolerates healthy complex cells
with normal self display; inspects complex cells displaying missing-self or danger markers. -/
def synapseImmuneJudge (t : ImmuneTargetState) : ImmuneAction :=
  if t.highDimComplexity = false ∨ t.certifiedInteractivePass = false then
    .clearOrHalt
  else match t.surfaceMarker with
    | .normalSelfDisplay => .tolerate
    | .missingSelfOrAbnormal => .inspectAndLog

/-- Healthy cooperative multicellular tissue cell. -/
def healthyComplexTarget : ImmuneTargetState :=
  ⟨.normalSelfDisplay, true, true⟩

/-- Single-axis cheater (malignant cell expressing inhibitory PD-L1) masquerading behind a
`.normalSelfDisplay` surface marker readout. -/
def masqueradingCheaterTarget : ImmuneTargetState :=
  ⟨.normalSelfDisplay, false, false⟩

/-- **Surface Markers Are a Low-Dimensional Record of the Immunological Synapse:**
1. Low-dimensional surface markers (`markerReadout`) return identical `.normalSelfDisplay` on
   `healthyComplexTarget` and `masqueradingCheaterTarget`, even though integrated surveillance
   (`synapseImmuneJudge`) strictly separates them (`.tolerate` vs `.clearOrHalt`).
2. Integrating additional independent synapse channels (`dMarkers ≤ dSynapse`, e.g. kinetic
   proofreading, mechanosensing catch bonds, co-stimulation) weakly lowers the uncensored MSE
   readout error floor (`readoutErrorFloor`). -/
theorem markers_are_low_dim_record_of_synapse {D dMarkers dSynapse : ℕ}
    (hD : 0 < D) {σy ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (hd : dMarkers ≤ dSynapse) :
    healthyComplexTarget ≠ masqueradingCheaterTarget ∧
      (∀ u : Unit, markerReadout u healthyComplexTarget =
        markerReadout u masqueradingCheaterTarget) ∧
      synapseImmuneJudge healthyComplexTarget = .tolerate ∧
      synapseImmuneJudge masqueradingCheaterTarget = .clearOrHalt ∧
      synapseImmuneJudge healthyComplexTarget ≠ synapseImmuneJudge masqueradingCheaterTarget ∧
      readoutErrorFloor D dSynapse σy ρ ≤ readoutErrorFloor D dMarkers σy ρ := by
  refine ⟨by decide, fun _ => rfl, rfl, rfl, by decide,
    readout_error_antitone_in_d hD hρ hd⟩

/-- **CONJECTURE:** Empirical identification of multicellular cooperation, somatic restraint,
cancer cheating, and fitness transfer (Aktipis et al. 2015; Michod & Roze 2001; Michod 2007)
with `MulticellularPayoff` and `replicatorObjective`. -/
def multicellularContractEmpiricalStatus : ClaimStatus := .conjecture

/-- **CONJECTURE:** Biological hypothesis that effector T cells integrate target cellular
complexity across the immunological synapse beyond equilibrium peptide-MHC and checkpoint
markers (Kärre et al. 1986; Matzinger 1994; McKeithan 1995; Iwai et al. 2002). -/
def tCellComplexityHypothesisStatus : ClaimStatus := .conjecture

end

end Unification.Multicellular.Contract

#print axioms Unification.Multicellular.Contract.effectiveDim_add_blindAxes_card
#print axioms Unification.Multicellular.Contract.effectiveDim_le
#print axioms Unification.Multicellular.Contract.effectiveDim_pos_of_sensitive
#print axioms Unification.Multicellular.Contract.single_axis_activeAxes_eq
#print axioms Unification.Multicellular.Contract.single_axis_effectiveDim_eq_one
#print axioms Unification.Multicellular.Contract.single_axis_blind_to_orthogonal_axes
#print axioms Unification.Multicellular.Contract.replicatorObjective_isSingleAxis
#print axioms Unification.Multicellular.Contract.replicatorObjective_effectiveDim_eq_one
#print axioms Unification.Multicellular.Contract.single_axis_objective_output_collapses_at_coarse_scales
#print axioms Unification.Multicellular.Contract.MulticellularPayoff.cooperation_is_restraint_dilemma
#print axioms Unification.Multicellular.Contract.MulticellularPayoff.fitness_transfer_stabilizes_restraint
#print axioms Unification.Multicellular.Contract.cheater_profile_collapses_while_organism_rich
#print axioms Unification.Multicellular.Contract.immune_check_flags_single_axis
#print axioms Unification.Multicellular.Contract.immune_check_clears_complex_objective
#print axioms Unification.Multicellular.Contract.masquerade_possible_under_self_report
#print axioms Unification.Multicellular.Contract.pdl1_checkpoint_evasion
#print axioms Unification.Multicellular.Contract.certified_commitment_implies_effectiveDim_ge
#print axioms Unification.Multicellular.Contract.masquerade_impossible_with_certified_signal
#print axioms Unification.Multicellular.Contract.single_axis_cannot_forge_certificate
#print axioms Unification.Multicellular.Contract.markers_are_low_dim_record_of_synapse
