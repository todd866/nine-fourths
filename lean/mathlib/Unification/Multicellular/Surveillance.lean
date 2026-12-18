/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Unification.Multicellular.Contract
import Unification.Landauer
import Unification.Registration

/-!
# Surveillance as Physics: Kinetic Proofreading, Interactive Probing, and Graceful Degradation

Formalizes the physics of multicellular surveillance across three coupled mechanisms:

1. **Multichannel time-integrated kinetic proofreading** (McKeithan 1995; Iwai et al. 2002):
   sequential modification steps over contact length `L` across `C` independent channels amplify
   selectivity exponentially (`q ^ (C * L)`), reject every static surface badge, suppress
   inhibitory-marker (PD-L1) masquerade whenever at least one interactive channel remains
   uncompromised (`b < C`), and pay a Landauer registration heat floor proportional to `C * L`
   (`Unification.Registration.Registrar`).
2. **Interactive perturbation probing and the cost of faking**:
   a fixed masquerade has response diversity at most `1` on every probe suite; an adaptive
   faker matching a reference target of diversity `D` must maintain at least `D` distinct
   response branches, driving faking cost past any finite budget, while a partial faker covering
   `M < K` probes survives `rounds` independent challenges with probability at most `(M / K) ^ rounds → 0`.
3. **Graceful degradation under `ε`-forgeable commitments / markers**:
   when a binding commitment or surface marker is `ε`-forgeable (`EpsBinding`, bounding forgery
   probability by `ε`), combining it with independent interactive probing yields evasion bound
   `ε * pProbe`, which dominates both mechanisms individually, degrades Lipschitz-continuously
   in `ε` with constant `pProbe`, falls back smoothly to exponential probe decay even under
   total binding failure (`ε = 1`), and restores signalling separation under weak binding.

## Verified Literature Grounding

* T. W. McKeithan (1995), *"Kinetic proofreading in T-cell receptor signal transduction,"*
  *Proceedings of the National Academy of Sciences* **92**(11), 5042–5046,
  doi `10.1073/pnas.92.11.5042`.
* Y. Iwai, M. Ishida, Y. Tanaka, T. Okazaki, T. Honjo, and N. Minato (2002), *"Involvement of
  PD-L1 on tumor cells in the escape from host immune system and tumor immunotherapy by PD-L1
  blockade,"* *Proceedings of the National Academy of Sciences* **99**(19), 12293–12297,
  doi `10.1073/pnas.192461099`.
* B. Liu, W. Chen, B. D. Evavold, and C. Zhu (2014), *"Accumulation of dynamic catch bonds
  between TCR and agonist peptide-MHC triggers T cell signaling,"* *Cell* **157**(2), 357–368,
  doi `10.1016/j.cell.2014.02.053`.

## Epistemic Status

All theorems below are machine-checked from their stated definitions and explicit hypotheses
(`Registrar.landauer`, `EpsBinding`). Identifying biological T-cell kinetic proofreading,
mechanosensing catch-bond probing, and tumour PD-L1 escape with these idealized models is an
empirical hypothesis (`ClaimStatus.conjecture`).
-/

namespace Unification.Multicellular.Surveillance

open Finset BigOperators
open Unification.Multicellular
open Unification.Multicellular.Contract
open Unification.Landauer
open Unification.Registration

/-! ## Section 1: Computable Exact Rational Evaluators -/

section ComputableQ

/-- Exact rational per-step proofreading pass probability `kp / (kp + koff)`. -/
def stepPassProbQ (kp koff : ℚ) : ℚ :=
  kp / (kp + koff)

/-- Exact rational `L`-step McKeithan proofreading error ratio `(pFake / pTrue) ^ L`. -/
def proofreadingErrorRatioQ (kp koffTrue koffFake : ℚ) (L : ℕ) : ℚ :=
  (stepPassProbQ kp koffFake / stepPassProbQ kp koffTrue) ^ L

/-- Exact rational multichannel time-integrated error bound `q ^ (C * L)`. -/
def integratedErrorQ (q : ℚ) (C L : ℕ) : ℚ :=
  q ^ (C * L)

/-- Exact rational residual inhibitory-marker evasion bound when `b` of `C` channels are
static/compromised: `q ^ ((C - b) * L)`. -/
def pdl1ResidualEvasionQ (q : ℚ) (C b L : ℕ) : ℚ :=
  q ^ ((C - b) * L)

/-- Exact rational adaptive-faker cost `baseCost + branchCost * D`. -/
def fakerCostQ (baseCost branchCost : ℚ) (diversity : ℕ) : ℚ :=
  baseCost + branchCost * (diversity : ℚ)

/-- Exact rational survival probability `(M / K) ^ t` of a partial faker covering `M` of `K`
probes across `t` independent rounds. -/
def partialFakerSurvivalQ (prepared totalProbes rounds : ℕ) : ℚ :=
  if totalProbes = 0 then 1 else ((prepared : ℚ) / (totalProbes : ℚ)) ^ rounds

/-- Exact rational combined two-mechanism evasion probability `ε * pProbe`. -/
def combinedEvasionProbQ (eps pProbe : ℚ) : ℚ :=
  eps * pProbe

end ComputableQ

/-! ## Section 2: McKeithan Kinetic Proofreading Over Extended Contact -/

noncomputable section

/-- Probability that a single kinetic proofreading step completes before dissociation:
`kp / (kp + koff)`, where `kp > 0` is the forward modification rate and `koff ≥ 0` is the
dissociation rate (McKeithan 1995). -/
def stepPassProb (kp koff : ℝ) : ℝ :=
  kp / (kp + koff)

/-- Probability of completing an `L`-step proofreading chain: `(stepPassProb kp koff) ^ L`. -/
def chainCompletionProb (kp koff : ℝ) (L : ℕ) : ℝ :=
  (stepPassProb kp koff) ^ L

/-- Discrimination error ratio between a fast-dissociating aberrant mimic (`koffFake`) and a
genuinely complex target (`koffTrue`) across an `L`-step contact. -/
def proofreadingErrorRatio (kp koffTrue koffFake : ℝ) (L : ℕ) : ℝ :=
  (stepPassProb kp koffFake / stepPassProb kp koffTrue) ^ L

/-- Single-step ratio simplifies identically to `(kp + koffTrue) / (kp + koffFake)` and lies
strictly in `(0, 1)` whenever `0 < kp` and `0 ≤ koffTrue < koffFake`. -/
theorem proofreading_step_ratio_lt_one {kp koffTrue koffFake : ℝ}
    (hkp : 0 < kp) (ht : 0 ≤ koffTrue) (hlt : koffTrue < koffFake) :
    stepPassProb kp koffFake / stepPassProb kp koffTrue =
        (kp + koffTrue) / (kp + koffFake) ∧
      0 < stepPassProb kp koffFake / stepPassProb kp koffTrue ∧
      stepPassProb kp koffFake / stepPassProb kp koffTrue < 1 := by
  have hdT : 0 < kp + koffTrue := by linarith
  have hdF : 0 < kp + koffFake := by linarith
  have hsimp : stepPassProb kp koffFake / stepPassProb kp koffTrue =
      (kp + koffTrue) / (kp + koffFake) := by
    unfold stepPassProb
    field_simp [hkp.ne', hdT.ne', hdF.ne']
  rw [hsimp]
  refine ⟨rfl, div_pos hdT hdF, ?_⟩
  rw [div_lt_one hdF]
  linarith

/-- **McKeithan (1995) exponential selectivity amplification:**
The `L`-step proofreading error ratio equals `((kp + koffTrue) / (kp + koffFake)) ^ L`. -/
theorem proofreading_error_ratio_eq {kp koffTrue koffFake : ℝ}
    (hkp : 0 < kp) (ht : 0 ≤ koffTrue) (hlt : koffTrue < koffFake) (L : ℕ) :
    proofreadingErrorRatio kp koffTrue koffFake L =
      ((kp + koffTrue) / (kp + koffFake)) ^ L := by
  unfold proofreadingErrorRatio
  rw [(proofreading_step_ratio_lt_one hkp ht hlt).1]

/-! ## Section 3: Multichannel Time-Integrated Error Bounds & Landauer Cost -/

/-- Multichannel time-integrated false-acceptance bound across `C` independent channels
each verified over contact length `L` with per-step discrimination ratio `q ∈ (0, 1)`. -/
def integratedError (q : ℝ) (C L : ℕ) : ℝ :=
  q ^ (C * L)

private lemma pow_strictAnti_of_pos_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m n : ℕ} (hmn : m < n) :
    q ^ n < q ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hpow : q ^ (k + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k)
  have hmpos : 0 < q ^ m := pow_pos hq0 m
  calc
    q ^ (m + k + 1) = q ^ m * q ^ (k + 1) := by rw [Nat.add_assoc, pow_add]
    _ < q ^ m * 1 := mul_lt_mul_of_pos_left hpow hmpos
    _ = q ^ m := mul_one _

private lemma exists_pow_lt_of_pos_lt_one {q δ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ) :
    ∃ n : ℕ, q ^ n < δ := by
  have hr : 0 < (1 - q) / q := div_pos (by linarith) hq0
  have h1r : 1 + (1 - q) / q = 1 / q := by
    field_simp [hq0.ne']
    ring
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / δ) / ((1 - q) / q))
  refine ⟨n + 1, ?_⟩
  have hbern : 1 + ((n + 1 : ℕ) : ℝ) * ((1 - q) / q) ≤ (1 / q) ^ (n + 1) := by
    rw [← h1r]
    exact one_add_mul_le_pow (by linarith) (n + 1)
  have hgt : 1 / δ < 1 + ((n + 1 : ℕ) : ℝ) * ((1 - q) / q) := by
    have hmul := (div_lt_iff₀ hr).mp hn
    have hcast : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_lt.mpr (Nat.lt_succ_self n)
    have hprod : (n : ℝ) * ((1 - q) / q) < ((n + 1 : ℕ) : ℝ) * ((1 - q) / q) :=
      mul_lt_mul_of_pos_right hcast hr
    linarith
  have hinv : 1 / δ < (1 / q) ^ (n + 1) := lt_of_lt_of_le hgt hbern
  have hpow_pos : 0 < q ^ (n + 1) := pow_pos hq0 (n + 1)
  rw [one_div_pow] at hinv
  have hstep : 1 / δ < 1 / q ^ (n + 1) := hinv
  rw [div_lt_div_iff₀ hδ hpow_pos] at hstep
  linarith

/-- **Error bound strictly improves with contact length `L`:**
For any `0 < q < 1` and `C ≥ 1` channels, extending contact length `L₁ < L₂` strictly
reduces `integratedError q C L`. -/
theorem integratedError_strictAnti_contactLength {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {C L₁ L₂ : ℕ} (hC : 0 < C) (hL : L₁ < L₂) :
    integratedError q C L₂ < integratedError q C L₁ := by
  unfold integratedError
  exact pow_strictAnti_of_pos_lt_one hq0 hq1 (Nat.mul_lt_mul_of_pos_left hL hC)

/-- **Error bound strictly improves with channel count `C`:**
For any `0 < q < 1` and contact length `L ≥ 1`, adding independent channels `C₁ < C₂`
strictly reduces `integratedError q C L`. -/
theorem integratedError_strictAnti_channels {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {C₁ C₂ L : ℕ} (hL : 0 < L) (hC : C₁ < C₂) :
    integratedError q C₂ L < integratedError q C₁ L := by
  unfold integratedError
  exact pow_strictAnti_of_pos_lt_one hq0 hq1 (Nat.mul_lt_mul_of_pos_right hC hL)

/-- **Arbitrary precision via either contact length or channel count:**
For any `0 < q < 1` and any target error tolerance `δ > 0`, both contact length `L` and
channel count `C` drive `integratedError q C L` strictly below `δ`. -/
theorem integratedError_vanishes_in_length_and_channels {q δ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ) :
    (∀ C : ℕ, 0 < C → ∃ L : ℕ, integratedError q C L < δ) ∧
      (∀ L : ℕ, 0 < L → ∃ C : ℕ, integratedError q C L < δ) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_pos_lt_one hq0 hq1 hδ
  refine ⟨fun C hC => ⟨n, ?_⟩, fun L hL => ⟨n, ?_⟩⟩
  · unfold integratedError
    have hle : n ≤ C * n := Nat.le_mul_of_pos_left n hC
    have hpow : q ^ (C * n) ≤ q ^ n := pow_le_pow_of_le_one hq0.le hq1.le hle
    exact lt_of_le_of_lt hpow hn
  · unfold integratedError
    have hle : n ≤ n * L := Nat.le_mul_of_pos_right n hL
    have hpow : q ^ (n * L) ≤ q ^ n := pow_le_pow_of_le_one hq0.le hq1.le hle
    exact lt_of_le_of_lt hpow hn

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa hfga
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
                   (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg hfa hih.1, mul_le_mul hfga hih.2 hih.1 hga⟩

/-- **Heterogeneous multi-channel bound:**
If `C` independent channels have individual per-step false-pass ratios `q c ∈ [0, qMax]`,
their joint `L`-step false-pass probability `∏ c, (q c) ^ L` is bounded above by
`integratedError qMax C L = qMax ^ (C * L)`. -/
theorem heterogeneous_channels_bounded_by_max {C L : ℕ} (q : Fin C → ℝ) {qMax : ℝ}
    (hq0 : ∀ c, 0 ≤ q c) (hqle : ∀ c, q c ≤ qMax) :
    ∏ c : Fin C, (q c) ^ L ≤ integratedError qMax C L := by
  unfold integratedError
  calc
    ∏ c : Fin C, (q c) ^ L
        ≤ ∏ _c : Fin C, qMax ^ L :=
          (prod_le_prod_of_nonneg Finset.univ (fun c => (q c) ^ L) (fun _ => qMax ^ L)
            (fun c _ => pow_nonneg (hq0 c) L)
            (fun c _ => pow_le_pow_left₀ (hq0 c) (hqle c) L)).2
    _ = (qMax ^ L) ^ C := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = qMax ^ (C * L) := by rw [← pow_mul, Nat.mul_comm]

/-- **Multichannel MSE readout floor improvement:**
Adding independent channels (`C₁ ≤ C₂`) weakly lowers the uncensored MSE readout error floor
(`readoutErrorFloor`), pairing exponential proofreading selectivity with lower estimation error. -/
theorem multichannel_readout_mse_improves {D C₁ C₂ : ℕ} (hD : 0 < D)
    {σy ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) (hC : C₁ ≤ C₂) :
    readoutErrorFloor D C₂ σy ρ ≤ readoutErrorFloor D C₁ σy ρ :=
  readout_error_antitone_in_d hD hρ hC

/-- **Thermodynamic Price of Integrated Surveillance (Landauer Floor):**
Any physical registrar (`Unification.Registration.Registrar`) executing a finite surveillance
record `R` that irreversibly registers at least `C * L` proofreading steps across `C` channels
and `L` contact ticks dissipates at least `(C * L : ℝ) * (k_B T ln 2)` of heat — pricing
exponential error suppression `q ^ (C * L)` linearly in dissipated free energy. -/
theorem surveillance_registration_heat_ge_landauer {Cell : Type*} (reg : Registrar Cell)
    (R : Record Cell) {C L : ℕ} (hsteps : C * L ≤ R.card) :
    ((C * L : ℕ) : ℝ) * (reg.kT * Real.log 2) ≤ reg.recordHeat R :=
  reg.recordHeat_ge_of_le_card R (Nat.cast_le.mpr hsteps)

/-! ## Section 4: Static Badge Impossibility & the Inhibitory-Marker (PD-L1) Evasion Bound -/

/-- A multichannel contact trace recording observations across `C` channels over `L` sequential
contact steps. -/
abbrev ContactTrace (C L : ℕ) (Val : Type*) := Fin C → Fin L → Val

/-- A **static displayed badge** presents a time-invariant value on every channel throughout
the entire contact (analogous to static surface inhibitory ligand display). -/
def IsStaticBadge {C L : ℕ} {Val : Type*} (trace : ContactTrace C L Val) : Prop :=
  ∀ (c : Fin C) (t₁ t₂ : Fin L), trace c t₁ = trace c t₂

/-- An **integrated dynamic check** requires contact length `L ≥ 2` and genuine temporal or
interactive variation on at least one verified channel during contact. -/
def PassesIntegratedDynamicCheck {C L : ℕ} {Val : Type*} (trace : ContactTrace C L Val) : Prop :=
  2 ≤ L ∧ ∃ (c : Fin C) (t₁ t₂ : Fin L), trace c t₁ ≠ trace c t₂

/-- **Static Displayed Badge Impossibility Theorem:**
No static displayed badge (`IsStaticBadge trace`) can ever pass an integrated dynamic check,
regardless of what values the badge displays across its `C` channels. -/
theorem static_badge_cannot_pass_integrated_check {C L : ℕ} {Val : Type*}
    {trace : ContactTrace C L Val} (hstatic : IsStaticBadge trace) :
    ¬ PassesIntegratedDynamicCheck trace := by
  rintro ⟨_, c, t₁, t₂, hne⟩
  exact hne (hstatic c t₁ t₂)

/-- Residual evasion probability of a masquerader deploying an inhibitory static surface badge
(PD-L1 analogue) that completely compromises `b` surface channels out of `C` total channels
over contact length `L`, leaving `C - b` interactive proofreading channels with per-step error
ratio `q`. -/
def pdl1ResidualEvasion (q : ℝ) (C b L : ℕ) : ℝ :=
  integratedError q (C - b) L

/-- **The Inhibitory-Marker (PD-L1) Evasion Bound (Single-Shot Evasion vs. Integrated Suppression):**
1. Against a single-shot linear checkpoint score `complexitySignal - pdL1`, a cheater controlling
   `pdL1 ≥ 0` always evades detection (`pdl1_checkpoint_evasion`).
2. Against a `C`-channel, length-`L` integrated check where `b < C` static surface channels are
   completely compromised while `C - b ≥ 1` interactive proofreading channels retain per-step
   ratio `q ∈ (0, 1)`:
   * for every `L ≥ 1`, residual evasion is strictly `< 1`;
   * residual evasion strictly decreases as contact length `L` grows;
   * for any target error bound `δ > 0`, finite contact length `L` forces residual evasion
     strictly below `δ`. -/
theorem pdl1_evasion_bound_integrated (complexitySignal actThreshold : ℝ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {C b : ℕ} (hb : b < C) :
    (∃ pdL1 : ℝ, 0 ≤ pdL1 ∧ complexitySignal - pdL1 < actThreshold) ∧
    (∀ L : ℕ, 0 < L → pdl1ResidualEvasion q C b L < 1) ∧
    (∀ {L₁ L₂ : ℕ}, L₁ < L₂ →
      pdl1ResidualEvasion q C b L₂ < pdl1ResidualEvasion q C b L₁) ∧
    (∀ δ : ℝ, 0 < δ → ∃ L : ℕ, pdl1ResidualEvasion q C b L < δ) := by
  have hrem : 0 < C - b := Nat.sub_pos_of_lt hb
  refine ⟨pdl1_checkpoint_evasion complexitySignal actThreshold, ?_, ?_, ?_⟩
  · intro L hL
    unfold pdl1ResidualEvasion integratedError
    exact pow_lt_one₀ hq0.le hq1 (Nat.mul_ne_zero (Nat.ne_of_gt hrem) (Nat.ne_of_gt hL))
  · intro L₁ L₂ hlt
    exact integratedError_strictAnti_contactLength hq0 hq1 hrem hlt
  · intro δ hδ
    exact (integratedError_vanishes_in_length_and_channels hq0 hq1 hδ).1 (C - b) hrem

/-! ## Section 5: Interactive Probing and the Cost of Adaptive Faking -/

/-- Number of distinct responses produced by `responder` across a finite probe suite `probes`. -/
def responseDiversity {Probe Output : Type*} [DecidableEq Output]
    (responder : Probe → Output) (probes : Finset Probe) : ℕ :=
  (probes.image responder).card

/-- A **fixed masquerade** emits a single probe-independent output `y₀` regardless of the
perturbation applied. -/
def IsFixedMasquerade {Probe Output : Type*} (responder : Probe → Output) : Prop :=
  ∃ y₀ : Output, ∀ p : Probe, responder p = y₀

/-- A probe check flags any responder whose response diversity across `probes` falls strictly
below threshold `τ`. -/
def probeFlags {Probe Output : Type*} [DecidableEq Output]
    (τ : ℕ) (responder : Probe → Output) (probes : Finset Probe) : Prop :=
  responseDiversity responder probes < τ

/-- **Fixed Masquerade Detection Theorem:**
Every fixed masquerade has `responseDiversity ≤ 1` on every finite probe suite `probes`, and is
therefore caught (`probeFlags τ`) by every probe check with threshold `τ ≥ 2`. -/
theorem fixed_masquerade_detected {Probe Output : Type*} [DecidableEq Output]
    {responder : Probe → Output} (hfix : IsFixedMasquerade responder)
    (probes : Finset Probe) {τ : ℕ} (hτ : 2 ≤ τ) :
    responseDiversity responder probes ≤ 1 ∧ probeFlags τ responder probes := by
  rcases hfix with ⟨y₀, hy₀⟩
  have hsub : probes.image responder ⊆ ({y₀} : Finset Output) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
    simp [hy₀ p]
  have hle : responseDiversity responder probes ≤ 1 := by
    unfold responseDiversity
    calc
      (probes.image responder).card ≤ ({y₀} : Finset Output).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton y₀
  exact ⟨hle, by unfold probeFlags; omega⟩

/-- Conversely, a genuinely responsive cell producing at least `τ` distinct responses across
`probes` clears the probe check. -/
theorem responsive_agent_clears_probe_check {Probe Output : Type*} [DecidableEq Output]
    {responder : Probe → Output} {probes : Finset Probe} {τ : ℕ}
    (hdiv : τ ≤ responseDiversity responder probes) :
    ¬ probeFlags τ responder probes := by
  unfold probeFlags
  omega

/-- An adaptive faker passes a probe suite `probes` against a reference complex target `target`
if it matches `target` on every probe in `probes`. -/
def PassesProbeSuite {Probe Output : Type*}
    (faker target : Probe → Output) (probes : Finset Probe) : Prop :=
  ∀ p ∈ probes, faker p = target p

/-- **Distinct Response Lower Bound for Adaptive Fakers:**
Any adaptive faker matching `target` on `probes` must realize at least
`responseDiversity target probes` distinct outputs (and at least `probes.card` distinct outputs
whenever `target` is injective on `probes`). -/
theorem adaptive_faker_distinct_outputs_ge_diversity {Probe Output : Type*} [DecidableEq Output]
    {faker target : Probe → Output} {probes : Finset Probe}
    (hpass : PassesProbeSuite faker target probes) :
    responseDiversity target probes ≤ responseDiversity faker probes ∧
      (Set.InjOn target probes → probes.card ≤ responseDiversity faker probes) := by
  have heq : probes.image faker = probes.image target :=
    Finset.image_congr fun p hp => hpass p hp
  have hdiv : responseDiversity faker probes = responseDiversity target probes := by
    unfold responseDiversity
    rw [heq]
  refine ⟨by omega, fun hinj => ?_⟩
  rw [hdiv]
  unfold responseDiversity
  rw [Finset.card_image_of_injOn hinj]

/-- Resource cost incurred by an adaptive faker to maintain `diversity` distinct forged
response branches: fixed overhead `baseCost` plus marginal per-branch cost `branchCost > 0`. -/
def fakerCost (baseCost branchCost : ℝ) (diversity : ℕ) : ℝ :=
  baseCost + branchCost * (diversity : ℝ)

/-- **Cost of Adaptive Faking Grows Strictly and Unboundedly with Probe Diversity:**
1. Strictly increasing in probe diversity `D₁ < D₂`.
2. Any adaptive faker passing `probes` against `target` pays at least
   `fakerCost baseCost branchCost (responseDiversity target probes)`.
3. For any finite metabolic/computational budget `budget`, there exists a finite probe
   diversity `D` making complete faking strictly unaffordable. -/
theorem adaptive_faker_cost_grows_with_probe_diversity {baseCost branchCost : ℝ}
    (hbranch : 0 < branchCost) :
    (∀ {D₁ D₂ : ℕ}, D₁ < D₂ →
      fakerCost baseCost branchCost D₁ < fakerCost baseCost branchCost D₂) ∧
    (∀ {Probe Output : Type*} [DecidableEq Output]
      (faker target : Probe → Output) (probes : Finset Probe),
      PassesProbeSuite faker target probes →
      fakerCost baseCost branchCost (responseDiversity target probes) ≤
        fakerCost baseCost branchCost (responseDiversity faker probes)) ∧
    (∀ budget : ℝ, ∃ D : ℕ, budget < fakerCost baseCost branchCost D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D₁ D₂ hlt
    unfold fakerCost
    have hcast : (D₁ : ℝ) < (D₂ : ℝ) := Nat.cast_lt.mpr hlt
    nlinarith
  · intro Probe Output _ faker target probes hpass
    have hge := (adaptive_faker_distinct_outputs_ge_diversity hpass).1
    unfold fakerCost
    have hcast : (responseDiversity target probes : ℝ) ≤ (responseDiversity faker probes : ℝ) :=
      Nat.cast_le.mpr hge
    nlinarith
  · intro budget
    obtain ⟨n, hn⟩ := exists_nat_gt ((budget - baseCost) / branchCost)
    refine ⟨n, ?_⟩
    unfold fakerCost
    have hmul := (div_lt_iff₀ hbranch).mp hn
    linarith

/-- Survival probability of a partial adaptive faker preparing valid forged responses for only
`prepared` out of `totalProbes` uniformly sampled probes across `rounds` independent challenge
rounds: `(prepared / totalProbes) ^ rounds`. -/
def partialFakerSurvival (prepared totalProbes rounds : ℕ) : ℝ :=
  if totalProbes = 0 then 1 else ((prepared : ℝ) / (totalProbes : ℝ)) ^ rounds

/-- **Partial Faker Detection and Exponential Decay in Probe Rounds:**
If an adaptive faker covers only `prepared < totalProbes` (`0 < totalProbes`):
1. Single-round detection probability is strictly positive (`1 - prepared / totalProbes > 0`).
2. Survival probability over `rounds ≥ 1` is strictly `< 1` and strictly decreasing in `rounds`
   when `0 < prepared`.
3. For any target error tolerance `δ > 0`, finite probe rounds drive survival strictly below `δ`. -/
theorem partial_faker_survival_decays {prepared totalProbes : ℕ}
    (hK : 0 < totalProbes) (hMK : prepared < totalProbes) :
    (0 < (1 : ℝ) - (prepared : ℝ) / (totalProbes : ℝ)) ∧
    (∀ rounds : ℕ, 0 < rounds → partialFakerSurvival prepared totalProbes rounds < 1) ∧
    (0 < prepared → ∀ {r₁ r₂ : ℕ}, r₁ < r₂ →
      partialFakerSurvival prepared totalProbes r₂ <
        partialFakerSurvival prepared totalProbes r₁) ∧
    (∀ δ : ℝ, 0 < δ → ∃ rounds : ℕ,
      partialFakerSurvival prepared totalProbes rounds < δ) := by
  have hKR : (0 : ℝ) < (totalProbes : ℝ) := Nat.cast_pos.mpr hK
  have hK0 : totalProbes ≠ 0 := Nat.ne_of_gt hK
  have hq0 : 0 ≤ (prepared : ℝ) / (totalProbes : ℝ) :=
    div_nonneg (Nat.cast_nonneg prepared) hKR.le
  have hq1 : (prepared : ℝ) / (totalProbes : ℝ) < 1 := by
    rw [div_lt_one hKR]
    exact Nat.cast_lt.mpr hMK
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro rounds hr
    unfold partialFakerSurvival
    rw [ite_eq_right hK0]
    exact pow_lt_one₀ hq0 hq1 (Nat.ne_of_gt hr)
  · intro hM r₁ r₂ hlt
    unfold partialFakerSurvival
    rw [ite_eq_right hK0, ite_eq_right hK0]
    have hqpos : 0 < (prepared : ℝ) / (totalProbes : ℝ) :=
      div_pos (Nat.cast_pos.mpr hM) hKR
    simpa [integratedError, Nat.one_mul] using
      integratedError_strictAnti_contactLength hqpos hq1 (by decide : 0 < 1) hlt
  · intro δ hδ
    by_cases hM : prepared = 0
    · refine ⟨1, ?_⟩
      unfold partialFakerSurvival
      rw [ite_eq_right hK0, hM]
      simpa using hδ
    · have hqpos : 0 < (prepared : ℝ) / (totalProbes : ℝ) :=
        div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)) hKR
      obtain ⟨L, hL⟩ :=
        (integratedError_vanishes_in_length_and_channels hqpos hq1 hδ).1 1 (by decide)
      refine ⟨L, ?_⟩
      unfold partialFakerSurvival
      rw [ite_eq_right hK0]
      simpa [integratedError, Nat.one_mul] using hL

/-! ## Section 6: Graceful Degradation When the Commitment / Marker Is `ε`-Forgeable -/

/-- Alias to `Unification.Landauer.ProbDist` for finite probability distributions over state pairs. -/
abbrev DiscreteProb (α : Type*) [Fintype α] := Unification.Landauer.ProbDist α

/-- Abstract binding commitment and compression scheme for a state readout. -/
structure CompressionScheme (State Summary Comm Cert : Type*) where
  commit : State → Comm
  compress : State → Summary
  prove : State → Cert
  verify : Comm → Summary → Cert → Bool
  complete : ∀ x : State, verify (commit x) (compress x) (prove x) = true

/-- Collision probability of `commit` under a joint distribution `p` on `State × State`. -/
def collisionProb {State Comm : Type*} [Fintype State] [DecidableEq State] [DecidableEq Comm]
    (p : DiscreteProb (State × State)) (commit : State → Comm) : ℝ :=
  ∑ pair : State × State,
    if pair.1 ≠ pair.2 ∧ commit pair.1 = commit pair.2 then p.prob pair else 0

/-- Statistical or physical `ε`-binding hypothesis: commitment collision probability is at most
`ε`. -/
def EpsBinding {State Comm : Type*} [Fintype State] [DecidableEq State] [DecidableEq Comm]
    (p : DiscreteProb (State × State)) (commit : State → Comm) (ε : ℝ) : Prop :=
  collisionProb p commit ≤ ε

/-- Probability of forging a distinct compressed summary on a colliding commitment. -/
def summaryForgeryProb {State Summary Comm Cert : Type*}
    [Fintype State] [DecidableEq Summary] [DecidableEq Comm]
    (p : DiscreteProb (State × State)) (S : CompressionScheme State Summary Comm Cert) : ℝ :=
  ∑ pair : State × State,
    if S.compress pair.1 ≠ S.compress pair.2 ∧ S.commit pair.1 = S.commit pair.2
    then p.prob pair else 0

/-- Because `S.compress` is deterministic, any summary forgery requires a commitment collision,
so `EpsBinding p S.commit ε` bounds summary forgery probability by `ε`. -/
theorem eps_binding_forgery_bound {State Summary Comm Cert : Type*}
    [Fintype State] [DecidableEq State] [DecidableEq Summary] [DecidableEq Comm]
    (p : DiscreteProb (State × State)) (S : CompressionScheme State Summary Comm Cert)
    {ε : ℝ} (hbind : EpsBinding p S.commit ε) :
    summaryForgeryProb p S ≤ ε := by
  have hle : summaryForgeryProb p S ≤ collisionProb p S.commit := by
    unfold summaryForgeryProb collisionProb
    refine Finset.sum_le_sum fun pair _ => ?_
    by_cases hforg : S.compress pair.1 ≠ S.compress pair.2 ∧ S.commit pair.1 = S.commit pair.2
    · have hne : pair.1 ≠ pair.2 := fun heq => hforg.1 (by rw [heq])
      simp [hforg, hne]
    · simp only [hforg, ↓reduceIte]
      split_ifs
      · exact p.nonneg pair
      · exact le_rfl
  exact hle.trans hbind

/-- Combined evasion probability under two independent surveillance mechanisms:
an aberrant target must both forge an `ε`-binding commitment/marker AND survive independent
interactive probing with survival probability `pProbe`. -/
def combinedEvasionProb (ε pProbe : ℝ) : ℝ :=
  ε * pProbe

/-- **Graceful Degradation Under `ε`-Forgeable Commitments / Markers:**
Under `combinedEvasionProb ε pProbe = ε * pProbe`:
1. Exact binding (`ε = 0`) yields zero evasion.
2. For `ε, pProbe ∈ [0, 1]`, combined evasion dominates both mechanisms individually
   (`≤ ε` and `≤ pProbe`), and strictly improves on `ε` whenever `0 < ε` and `pProbe < 1`.
3. Degradation in `ε` is Lipschitz-continuous with constant `pProbe ≤ 1` and monotone in `ε`.
4. Even under total binding failure (`ε = 1`), interactive probing takes over seamlessly and
   drives evasion below any `δ > 0` in finitely many rounds against any partial faker. -/
theorem two_pillar_graceful_degradation {ε pProbe : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hp0 : 0 ≤ pProbe) (hp1 : pProbe ≤ 1) :
    combinedEvasionProb 0 pProbe = 0 ∧
    combinedEvasionProb ε pProbe ≤ ε ∧
    combinedEvasionProb ε pProbe ≤ pProbe ∧
    (0 < ε → pProbe < 1 → combinedEvasionProb ε pProbe < ε) ∧
    (∀ ε₁ ε₂ : ℝ, |combinedEvasionProb ε₁ pProbe - combinedEvasionProb ε₂ pProbe| =
      pProbe * |ε₁ - ε₂|) ∧
    (∀ {ε₁ ε₂ : ℝ}, ε₁ ≤ ε₂ →
      combinedEvasionProb ε₁ pProbe ≤ combinedEvasionProb ε₂ pProbe) ∧
    (∀ {prepared totalProbes : ℕ} {δ : ℝ},
      0 < totalProbes → prepared < totalProbes → 0 < δ →
      ∃ rounds : ℕ,
        combinedEvasionProb 1 (partialFakerSurvival prepared totalProbes rounds) < δ) := by
  refine ⟨by simp [combinedEvasionProb], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold combinedEvasionProb
    nlinarith
  · unfold combinedEvasionProb
    nlinarith
  · intro hεpos hp_lt
    unfold combinedEvasionProb
    nlinarith
  · intro ε₁ ε₂
    unfold combinedEvasionProb
    have hfac : ε₁ * pProbe - ε₂ * pProbe = pProbe * (ε₁ - ε₂) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hp0]
  · intro ε₁ ε₂ hle
    unfold combinedEvasionProb
    exact mul_le_mul_of_nonneg_right hle hp0
  · intro prepared totalProbes δ hK hMK hδ
    obtain ⟨rounds, hr⟩ := (partial_faker_survival_decays hK hMK).2.2.2 δ hδ
    refine ⟨rounds, ?_⟩
    simpa [combinedEvasionProb] using hr

/-- **Probing Restores Expected Signalling Separation Under Weak Binding:**
When commitment/marker binding weakens (`pForge ≤ ε`), pairing it with independent interactive
probing (`pProbe ≥ 0`) lowers effective forgery probability to `pForge * pProbe ≤ ε * pProbe`,
restoring strict deterrence whenever `ε * pProbe * (wageHigh - wageLow) < cAttempt`. -/
theorem probing_restores_separation_under_weak_binding
    {wageLow wageHigh cCert cAttempt pForge ε pProbe : ℝ}
    (hwage : wageLow < wageHigh) (hp0 : 0 ≤ pProbe)
    (hforge_le : pForge ≤ ε)
    (hhigh_cost : cCert < wageHigh - wageLow)
    (hlow_deter : combinedEvasionProb ε pProbe * (wageHigh - wageLow) < cAttempt) :
    wageLow < wageHigh - cCert ∧
      (1 - pForge * pProbe) * wageLow + (pForge * pProbe) * wageHigh - cAttempt < wageLow := by
  refine ⟨by linarith, ?_⟩
  have hgap : 0 < wageHigh - wageLow := by linarith
  have hprod : pForge * pProbe ≤ combinedEvasionProb ε pProbe :=
    mul_le_mul_of_nonneg_right hforge_le hp0
  have hmul : (pForge * pProbe) * (wageHigh - wageLow) ≤
      combinedEvasionProb ε pProbe * (wageHigh - wageLow) :=
    mul_le_mul_of_nonneg_right hprod hgap.le
  linarith

/-- **CONJECTURE:** Empirical identification of T-cell kinetic proofreading and multi-channel
immunological synapse integration (McKeithan 1995; Iwai et al. 2002) with `integratedError`
and `pdl1ResidualEvasion`. -/
def kineticProofreadingEmpiricalStatus : ClaimStatus := .conjecture

/-- **CONJECTURE:** Empirical identification of biophysical mechanosensing and TCR catch-bond
probing (Liu et al. 2014) with `responseDiversity` and `two_pillar_graceful_degradation`. -/
def probingEmpiricalStatus : ClaimStatus := .conjecture

end

end Unification.Multicellular.Surveillance

#print axioms Unification.Multicellular.Surveillance.proofreading_step_ratio_lt_one
#print axioms Unification.Multicellular.Surveillance.proofreading_error_ratio_eq
#print axioms Unification.Multicellular.Surveillance.integratedError_strictAnti_contactLength
#print axioms Unification.Multicellular.Surveillance.integratedError_strictAnti_channels
#print axioms Unification.Multicellular.Surveillance.integratedError_vanishes_in_length_and_channels
#print axioms Unification.Multicellular.Surveillance.heterogeneous_channels_bounded_by_max
#print axioms Unification.Multicellular.Surveillance.multichannel_readout_mse_improves
#print axioms Unification.Multicellular.Surveillance.surveillance_registration_heat_ge_landauer
#print axioms Unification.Multicellular.Surveillance.static_badge_cannot_pass_integrated_check
#print axioms Unification.Multicellular.Surveillance.pdl1_evasion_bound_integrated
#print axioms Unification.Multicellular.Surveillance.fixed_masquerade_detected
#print axioms Unification.Multicellular.Surveillance.responsive_agent_clears_probe_check
#print axioms Unification.Multicellular.Surveillance.adaptive_faker_distinct_outputs_ge_diversity
#print axioms Unification.Multicellular.Surveillance.adaptive_faker_cost_grows_with_probe_diversity
#print axioms Unification.Multicellular.Surveillance.partial_faker_survival_decays
#print axioms Unification.Multicellular.Surveillance.eps_binding_forgery_bound
#print axioms Unification.Multicellular.Surveillance.two_pillar_graceful_degradation
#print axioms Unification.Multicellular.Surveillance.probing_restores_separation_under_weak_binding
