/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Unification.Multicellular.Surveillance

/-!
# Ageing, buffered markers and surveillance bounds

For `0 < α < 1`, a buffered marker exceeds a strictly declining real trajectory at every
`t ≥ 1`. Fixed-window Sample Entropy has finite range, so its sum over fixed scales cannot
decline strictly forever.

The biological interpretations of marker lag and two-sided immunosenescence are conjectural.

## Verified Literature Grounding

* A. A. Cohen, L. Ferrucci, T. Fülöp, D. Gravel, N. Hao, A. Kriete, M. E. Levine,
  L. A. Lipsitz, M. G. M. Olde Rikkert, A. D. Rutenberg, N. Stroustrup, and R. Varadhan
  (2022), *"A complex systems approach to aging biology,"* *Nature Aging* **2**(7), 580–591,
  doi `10.1038/s43587-022-00252-6`.
* L. A. Lipsitz and A. L. Goldberger (1992), *"Loss of 'complexity' and aging: potential
  applications of fractals and chaos theory to senescence,"* *JAMA* **267**(13), 1806–1809,
  doi `10.1001/jama.1992.03480130122036`.
* M. Costa, A. L. Goldberger, and C.-K. Peng (2002), *"Multiscale Entropy Analysis of Complex
  Physiologic Time Series,"* *Physical Review Letters* **89**(6), 068102,
  doi `10.1103/PhysRevLett.89.068102`.

## Main Results

1. **Multi-scale complexity vs. single-scale marker blindness:**
   * `single_scale_marker_misses_multiscale_loss`: two multi-scale profiles share the exact
     same fine-scale readout at scale `0` while differing strictly in aggregate multi-scale
     complexity across coupled timescales.
   * `processMultiscaleComplexity` sums Sample Entropy over `S` scales. For fixed `S, N, m, r`
     the sum has finite range, so perpetual strict decline is impossible
     (`not_strictly_declining_processMultiscaleComplexity`) and the specialization
     `declining_process_marker_overestimates` is vacuous.
2. **Lagging biomarker dynamics (`bufferedMarker`):**
   * `bufferedMarker_ge_of_antitone` and `lagging_marker_overestimates_declining_whole`: along
     any strictly declining complexity trajectory `C`, every exponentially buffered readout
     `M (t + 1) = (1 - α) * M t + α * C (t + 1)` (`0 < α < 1`, `M 0 = C 0`) strictly
     overestimates true complexity (`C t < M t`) at every `t ≥ 1`.
   * `heavier_buffering_increases_marker_lag`: heavier buffering (`0 < α₁ < α₂ < 1`) strictly
     widens the overestimation gap at every `t ≥ 1`.
   * `lagging_marker_false_reassurance_at_threshold`: at every `t ≥ 1`, there exist fragility
     thresholds `θCrit` already crossed by the true whole (`C t < θCrit`) while the lagging
     marker still reads in the normal range (`θCrit < M t`).
   * `treating_marker_at_expense_of_resilience_worsens_whole` compares weighted sums.
     For `couplingWeight > 0` and `0 < δMarker < couplingWeight * δRes`, raising `markerFit`
     by `δMarker` and lowering `resilience` by `δRes` decreases their weighted sum.
     Reading that sum as health is a biological interpretation.
3. **Prodromal fragility state separation (`OrganismState`):**
   * `biomarker_readout_merges_prodromal_fragility`: a normal biomarker panel merges youthful
     robust and prodromal fragile organism states that a multi-scale systems assessment separates.
4. **Two-sided immunosenescence (CONJECTURE):**
   * `immunosenescence_two_sided_degradation` assumes `D > 0`, `ρ² ≤ 1`, nonincreasing
     effector channel count, strictly decreasing healthy complexity and nondecreasing
     malignant complexity. The readout MSE floor weakly increases and the complexity gap
     strictly shrinks.
   * `immunosenescence_degrades_proofreading_and_margin` additionally requires a strict
     drop in effector channel count, `L > 0` and `0 < q < 1`. The proofreading
     false-acceptance bound strictly rises.

## Epistemic Status

All mathematical theorems below are machine-checked from their stated definitions. Identifying
biological ageing with multiscale complexity loss, physiological panels with `bufferedMarker`,
and immunosenescence with simultaneous complexity loss on both sides of the immunological
synapse are explicitly marked CONJECTURE (`ClaimStatus.conjecture`).
-/

namespace Unification.Multicellular.Ageing

noncomputable section

open Finset BigOperators
open Unification.Multicellular
open Unification.Multicellular.ComplexityProfile
open Unification.Multicellular.Surveillance

/-! ## Section 1: Multi-Scale Complexity of the Whole vs. Single-Scale Markers -/

/-- A multi-scale physiological complexity profile across `S` timescales
(cf. Costa, Goldberger & Peng 2002). -/
abbrev MultiScaleProfile (S : ℕ) := Fin S → ℝ

/-- Aggregate multi-scale complexity of the organismal whole: sum of complexity across all
coupled timescales. -/
def multiScaleComplexity {S : ℕ} (p : MultiScaleProfile S) : ℝ :=
  ∑ s : Fin S, p s

/-- A single-scale readout inspects only the finest timescale `0`. -/
def singleScaleMarker {S : ℕ} (hS : 0 < S) (p : MultiScaleProfile S) : ℝ :=
  p ⟨0, hS⟩

/-- Healthy 3-scale physiological profile: sustained complexity across fine, intermediate, and
coarse timescales. -/
def healthyMultiScaleProfile : MultiScaleProfile 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

/-- Degraded / aged 3-scale physiological profile (cf. Costa et al. 2002 uncorrelated fine
variation vs. healthy coupled physiology): matches the fine-scale marker at scale `0`, while
losing complexity at coarser timescales. -/
def degradedMultiScaleProfile : MultiScaleProfile 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (1 : ℝ) / 4
  | ⟨2, _⟩ => (1 : ℝ) / 8

/-- **Single-scale marker misses multi-scale complexity loss:**
`healthyMultiScaleProfile` and `degradedMultiScaleProfile` yield the exact same single-scale
marker at scale `0`, yet their multi-scale complexity differs strictly. More generally, for any
`S ≥ 2` scales and any loss `Δ > 0`, a degraded profile can match scale `0` identically while
losing `Δ` in total multi-scale complexity. -/
theorem single_scale_marker_misses_multiscale_loss :
    singleScaleMarker (by decide : 0 < 3) healthyMultiScaleProfile =
      singleScaleMarker (by decide : 0 < 3) degradedMultiScaleProfile ∧
    multiScaleComplexity degradedMultiScaleProfile <
      multiScaleComplexity healthyMultiScaleProfile ∧
    (∀ {S : ℕ} (hS : 2 ≤ S) (p : MultiScaleProfile S) {Δ : ℝ}, 0 < Δ →
      ∃ q : MultiScaleProfile S,
        singleScaleMarker (by omega : 0 < S) q = singleScaleMarker (by omega : 0 < S) p ∧
        multiScaleComplexity q = multiScaleComplexity p - Δ) := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold multiScaleComplexity
    apply Finset.sum_lt_sum
    · intro s _
      match s with
      | ⟨0, _⟩ => simp [healthyMultiScaleProfile, degradedMultiScaleProfile]
      | ⟨1, _⟩ => simp [healthyMultiScaleProfile, degradedMultiScaleProfile]; norm_num
      | ⟨2, _⟩ => simp [healthyMultiScaleProfile, degradedMultiScaleProfile]; norm_num
    · refine ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
      simp [healthyMultiScaleProfile, degradedMultiScaleProfile]
      norm_num
  · intro S hS p Δ _hΔ
    let idx1 : Fin S := ⟨1, by omega⟩
    let q : MultiScaleProfile S := Function.update p idx1 (p idx1 - Δ)
    refine ⟨q, ?_, ?_⟩
    · unfold singleScaleMarker
      have hne : (⟨0, by omega⟩ : Fin S) ≠ idx1 := by
        intro h
        have := congrArg Fin.val h
        simp [idx1] at this
      exact Function.update_of_ne hne (p idx1 - Δ) p
    · unfold multiScaleComplexity
      have hsum := Finset.sum_update_of_mem (s := (Finset.univ : Finset (Fin S)))
        (f := p) (i := idx1) (b := p idx1 - Δ) (Finset.mem_univ idx1)
      rw [Finset.sdiff_singleton_eq_erase] at hsum
      have hsplit : ∑ x ∈ Finset.univ.erase idx1, p x + p idx1 = ∑ x : Fin S, p x :=
        Finset.sum_erase_add Finset.univ p (Finset.mem_univ idx1)
      dsimp only [q]
      rw [hsum]
      linarith

/-- Aggregate multiscale Sample Entropy of a dynamical process `x : ℕ → ℝ` across `S` scales
(directly coupling `ComplexityProfile.multiscaleEntropyProfile` to `multiScaleComplexity`). -/
def processMultiscaleComplexity (S N m : ℕ) (r : ℝ) (x : ℕ → ℝ) : ℝ :=
  multiScaleComplexity (multiscaleEntropyProfile S N m r x)

theorem processMultiscaleComplexity_nonneg (S N m : ℕ) (r : ℝ) (x : ℕ → ℝ) :
    0 ≤ processMultiscaleComplexity S N m r x := by
  unfold processMultiscaleComplexity multiScaleComplexity multiscaleEntropyProfile
  exact Finset.sum_nonneg fun s _ => sampleEntropy_nonneg N m r (coarseGrain (s.val + 1) x)

/-! ## Section 2: Lagging Markers of a Declining Whole (Time-Evolution Instance) -/

/-- An exponentially buffered readout `M` tracking true organismal complexity `C` with response
rate `α ∈ (0, 1)`:
`M 0 = C 0`, and `M (t + 1) = (1 - α) * M t + α * C (t + 1)`.
Smaller `α` represents heavier physiological buffering and greater readout lag. -/
def bufferedMarker (C : ℕ → ℝ) (α : ℝ) : ℕ → ℝ
  | 0 => C 0
  | t + 1 => (1 - α) * bufferedMarker C α t + α * C (t + 1)

/-- For `0 ≤ α ≤ 1` and a nonincreasing trajectory `C`, the buffered marker satisfies
`C t ≤ bufferedMarker C α t` at every time. -/
theorem bufferedMarker_ge_of_antitone (C : ℕ → ℝ) {α : ℝ} (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hdec : ∀ t, C (t + 1) ≤ C t) :
    ∀ t, C t ≤ bufferedMarker C α t := by
  intro t
  induction t with
  | zero => simp [bufferedMarker]
  | succ t ih =>
    unfold bufferedMarker
    have hstep : C (t + 1) ≤ C t := hdec t
    have hle : C (t + 1) ≤ bufferedMarker C α t := le_trans hstep ih
    nlinarith

/-- **Markers Lag Behind Declining Whole Complexity:**
Whenever true organismal complexity `C` declines strictly (`∀ t, C (t + 1) < C t`) and the
marker is buffered (`0 < α < 1`), the marker strictly overestimates true health at every
positive time `t ≥ 1`: `C t < bufferedMarker C α t`. -/
theorem lagging_marker_overestimates_declining_whole (C : ℕ → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdec : ∀ t, C (t + 1) < C t) :
    ∀ t : ℕ, 1 ≤ t → C t < bufferedMarker C α t := by
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  unfold bufferedMarker
  have hge : C k ≤ bufferedMarker C α k :=
    bufferedMarker_ge_of_antitone C hα0.le hα1.le (fun s => (hdec s).le) k
  have hlt : C (k + 1) < bufferedMarker C α k := lt_of_lt_of_le (hdec k) hge
  have h1α : 0 < 1 - α := by linarith
  nlinarith

/-- **Heavier Buffering Strictly Widens Marker Lag:**
Along a strictly declining complexity trajectory `C`, a more heavily buffered marker (`0 < α₁ < α₂ < 1`)
strictly exceeds the faster-responding marker at every positive time `t ≥ 1`, widening the
overestimation gap `bufferedMarker C α t - C t`. -/
theorem heavier_buffering_increases_marker_lag (C : ℕ → ℝ) {α₁ α₂ : ℝ}
    (hα₁0 : 0 < α₁) (hα₁₂ : α₁ < α₂) (hα₂1 : α₂ < 1)
    (hdec : ∀ t, C (t + 1) < C t) :
    ∀ t : ℕ, 1 ≤ t → bufferedMarker C α₂ t < bufferedMarker C α₁ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [bufferedMarker]
      have h0 : C 1 < C 0 := hdec 0
      nlinarith
    | succ m =>
      have hm : bufferedMarker C α₂ (m + 1) < bufferedMarker C α₁ (m + 1) :=
        ih (Nat.succ_pos m)
      have hge1 : C (m + 1) ≤ bufferedMarker C α₁ (m + 1) :=
        bufferedMarker_ge_of_antitone C hα₁0.le (le_trans hα₁₂.le hα₂1.le)
          (fun s => (hdec s).le) (m + 1)
      have hlt1 : C (m + 2) < bufferedMarker C α₁ (m + 1) := lt_of_lt_of_le (hdec (m + 1)) hge1
      change (1 - α₂) * bufferedMarker C α₂ (m + 1) + α₂ * C (m + 2) <
        (1 - α₁) * bufferedMarker C α₁ (m + 1) + α₁ * C (m + 2)
      nlinarith

/-- **False Reassurance at a Fragility Threshold:**
Along a strictly declining trajectory `C` with buffered marker `M = bufferedMarker C α`
(`0 < α < 1`), at any time `t ≥ 1` there exists a fragility threshold `θCrit` that the true
whole has already crossed (`C t < θCrit`) while the lagging marker still reads normal
(`θCrit < M t`). -/
theorem lagging_marker_false_reassurance_at_threshold (C : ℕ → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hdec : ∀ t, C (t + 1) < C t) {t : ℕ} (ht : 1 ≤ t) :
    ∃ θCrit : ℝ, C t < θCrit ∧ θCrit < bufferedMarker C α t := by
  have hgap := lagging_marker_overestimates_declining_whole C hα0 hα1 hdec t ht
  exact ⟨(C t + bufferedMarker C α t) / 2, by linarith, by linarith⟩

/-- For fixed `S, N, m, r`, no trajectory `traj : ℕ → (ℕ → ℝ)` has strictly declining
fixed-window multiscale Sample Entropy `processMultiscaleComplexity S N m r (traj t)`
at every natural time `t`.

At each scale, both template match counts lie in `{0, …, (N - m) ^ 2}`, so the profile of
counts across `Fin S` ranges over a finite type and determines `processMultiscaleComplexity`.
By the pigeonhole principle, two distinct times yield the same value, contradicting strict
monotonicity. -/
theorem not_strictly_declining_processMultiscaleComplexity (S N m : ℕ) (r : ℝ)
    (traj : ℕ → (ℕ → ℝ)) :
    ¬ ∀ t : ℕ,
      processMultiscaleComplexity S N m r (traj (t + 1)) <
        processMultiscaleComplexity S N m r (traj t) := by
  intro hdec
  let M : ℕ := (N - m) * (N - m) + 1
  let code : ℕ → (Fin S → Fin M × Fin M) := fun t s =>
    let y := coarseGrain (s.val + 1) (traj t)
    have hB : templateMatchCountB N m r y < M := by
      have hle : templateMatchCountB N m r y ≤ (N - m) * (N - m) := by
        classical
        unfold templateMatchCountB matchingPairs
        calc
          _ ≤ (Finset.range (N - m) ×ˢ Finset.range (N - m)).card :=
            Finset.card_le_card fun _ hp => (Finset.mem_filter.mp hp).1
          _ = (N - m) * (N - m) := by simp [Finset.card_product]
      omega
    have hA : templateMatchCountA N m r y < M :=
      lt_of_le_of_lt (templateMatchCountA_le_B N m r y) hB
    (⟨templateMatchCountB N m r y, hB⟩, ⟨templateMatchCountA N m r y, hA⟩)
  obtain ⟨i, j, hij, hcode⟩ := Finite.exists_ne_map_eq_of_infinite code
  have heq :
      processMultiscaleComplexity S N m r (traj i) =
        processMultiscaleComplexity S N m r (traj j) := by
    unfold processMultiscaleComplexity multiScaleComplexity multiscaleEntropyProfile sampleEntropy
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs := congrFun hcode s
    have hB :
        templateMatchCountB N m r (coarseGrain (s.val + 1) (traj i)) =
          templateMatchCountB N m r (coarseGrain (s.val + 1) (traj j)) :=
      congrArg (fun p => p.1.val) hs
    have hA :
        templateMatchCountA N m r (coarseGrain (s.val + 1) (traj i)) =
          templateMatchCountA N m r (coarseGrain (s.val + 1) (traj j)) :=
      congrArg (fun p => p.2.val) hs
    simp only [hA, hB]
  have hanti : StrictAnti (fun t => processMultiscaleComplexity S N m r (traj t)) :=
    strictAnti_nat_of_succ_lt hdec
  exact hij (hanti.injective heq)

/-- **Vacuous specialization to fixed-window Sample Entropy.** For `0 < α < 1`, perpetual
strict decline would put the buffered marker above the sum at each `t ≥ 1`, with a
threshold strictly between them. By `not_strictly_declining_processMultiscaleComplexity`,
however, the hypothesis `hdec` is impossible for fixed `S, N, m, r`, so this specialization
is vacuous. -/
theorem declining_process_marker_overestimates (S N m : ℕ) (r : ℝ)
    (traj : ℕ → (ℕ → ℝ)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdec : ∀ t : ℕ,
      processMultiscaleComplexity S N m r (traj (t + 1)) <
        processMultiscaleComplexity S N m r (traj t)) :
    ∀ t : ℕ, 1 ≤ t →
      let C := fun u => processMultiscaleComplexity S N m r (traj u)
      C t < bufferedMarker C α t ∧
        ∃ θCrit : ℝ, C t < θCrit ∧ θCrit < bufferedMarker C α t := by
  intro t ht
  let C := fun u => processMultiscaleComplexity S N m r (traj u)
  exact ⟨lagging_marker_overestimates_declining_whole C hα0 hα1 hdec t ht,
    lagging_marker_false_reassurance_at_threshold C hα0 hα1 hdec ht⟩

/-- For `couplingWeight > 0` and `0 < δMarker < couplingWeight * δRes`, replacing
`(markerFit, resilience)` by `(markerFit + δMarker, resilience - δRes)` raises the first
coordinate and strictly lowers `markerFit + couplingWeight * resilience`. Interpreting
that sum as organismal health is a biological reading. The inequality assumes no marker
dynamics or target value. -/
theorem treating_marker_at_expense_of_resilience_worsens_whole
    {markerFit resilience couplingWeight δMarker δRes : ℝ}
    (_hc : 0 < couplingWeight) (hδM : 0 < δMarker)
    (hnet : δMarker < couplingWeight * δRes) :
    markerFit < markerFit + δMarker ∧
      (markerFit + δMarker) + couplingWeight * (resilience - δRes) <
        markerFit + couplingWeight * resilience := by
  constructor <;> linarith

/-! ## Section 3: Prodromal Fragility State Separation -/

/-- Low-dimensional biomarker panel readout. -/
inductive BiomarkerStatus : Type
  /-- Standard panel falls within nominal reference intervals. -/
  | normalPanel
  /-- Standard panel is overtly abnormal. -/
  | abnormalPanel
  deriving DecidableEq, Repr

instance : Fintype BiomarkerStatus where
  elems := {.normalPanel, .abnormalPanel}
  complete b := by cases b <;> simp

/-- Full organismal state pairing a lagging low-dimensional biomarker panel with true
multi-scale physiological complexity and network resilience reserve. -/
structure OrganismState where
  /-- Standard lagging biomarker panel (visible to the low-dimensional readout). -/
  biomarkerPanel : BiomarkerStatus
  /-- Whether multi-scale complexity across coupled timescales is intact. -/
  multiscaleIntact : Bool
  /-- Whether compensatory interaction-network resilience reserve is intact. -/
  networkResilienceIntact : Bool
  deriving DecidableEq, Repr

/-- Systems-level functional assessment outcome. -/
inductive ClinicalVerdict : Type
  /-- Organism is genuinely robust; maintain homeostasis. -/
  | maintainHomeostasis
  /-- Subclinical complexity/resilience loss detected despite lagging markers. -/
  | interveneResilience
  /-- Overt biomarker abnormality with preserved reserve; targeted acute support. -/
  | acuteOrganSupport
  deriving DecidableEq, Repr

/-- Low-dimensional readout: inspects only `biomarkerPanel`. -/
def biomarkerReadout (_ : Unit) (o : OrganismState) : BiomarkerStatus :=
  o.biomarkerPanel

/-- High-dimensional systems assessment: flags loss of multi-scale complexity or network
resilience even while the lagging biomarker panel still reads `.normalPanel`. -/
def systemsGeriatricJudge (o : OrganismState) : ClinicalVerdict :=
  if o.multiscaleIntact = false ∨ o.networkResilienceIntact = false then
    .interveneResilience
  else match o.biomarkerPanel with
    | .normalPanel => .maintainHomeostasis
    | .abnormalPanel => .acuteOrganSupport

/-- Youthful / robust organism with intact multi-scale complexity and normal biomarkers. -/
def youthfulRobustOrganism : OrganismState :=
  ⟨.normalPanel, true, true⟩

/-- Prodromal / subclinically fragile organism whose lagging biomarkers still read
`.normalPanel` while multi-scale complexity and network resilience have eroded. -/
def prodromalFragileOrganism : OrganismState :=
  ⟨.normalPanel, false, false⟩

/-- Low-dimensional biomarker panels merge youthful robust and prodromal fragile organisms
that systems-level multi-scale assessment separates. -/
theorem biomarker_readout_merges_prodromal_fragility :
    youthfulRobustOrganism ≠ prodromalFragileOrganism ∧
      (∀ u : Unit, biomarkerReadout u youthfulRobustOrganism =
        biomarkerReadout u prodromalFragileOrganism) ∧
      systemsGeriatricJudge youthfulRobustOrganism = .maintainHomeostasis ∧
      systemsGeriatricJudge prodromalFragileOrganism = .interveneResilience ∧
      systemsGeriatricJudge youthfulRobustOrganism ≠
        systemsGeriatricJudge prodromalFragileOrganism := by
  refine ⟨by decide, fun _ => rfl, rfl, rfl, by decide⟩

/-! ## Section 4: Immunosenescence as Loss on Both Sides of the Synapse (CONJECTURE) -/

/-- Two-sided immunological synapse state pairing effector sensing capacity (`dEffector`:
number of independent channels integrated across the synapse) with multi-scale complexity of
healthy target cells (`dHealthy`) and single-axis cheater/malignant target cells (`dMalignant`). -/
structure SynapseAgeingState where
  /-- Effective readout channel count of the effector cell synapse. -/
  dEffector : ℕ
  /-- Multi-scale complexity of healthy self target cells. -/
  dHealthy : ℝ
  /-- Low-dimensional complexity of single-axis aberrant target cells. -/
  dMalignant : ℝ

/-- Separation margin between healthy self target cells and single-axis aberrant cells. -/
def SynapseAgeingState.complexityGap (s : SynapseAgeingState) : ℝ :=
  s.dHealthy - s.dMalignant

/-- With `D > 0` and `ρ² ≤ 1`, a weak decrease in effector channel count weakly raises
the readout MSE floor. A strict decrease in healthy complexity together with nondecreasing
malignant complexity strictly shrinks the healthy-minus-malignant gap. -/
theorem immunosenescence_two_sided_degradation (young aged : SynapseAgeingState)
    {D : ℕ} (hD : 0 < D) {σy ρ : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (heff : aged.dEffector ≤ young.dEffector)
    (htarget : aged.dHealthy < young.dHealthy)
    (hmal : young.dMalignant ≤ aged.dMalignant) :
    readoutErrorFloor D young.dEffector σy ρ ≤ readoutErrorFloor D aged.dEffector σy ρ ∧
      aged.complexityGap < young.complexityGap := by
  refine ⟨readout_error_antitone_in_d hD hρ heff, ?_⟩
  unfold SynapseAgeingState.complexityGap
  linarith

/-- Assume `D > 0`, `ρ² ≤ 1`, `L > 0` and `0 < q < 1`. If effector channel count and
healthy complexity both drop strictly while malignant complexity does not decrease,
the MSE floor weakly increases, the proofreading false-acceptance bound `integratedError`
strictly rises and the complexity gap strictly shrinks. The bound alone does not
determine the actual false-acceptance rate. -/
theorem immunosenescence_degrades_proofreading_and_margin (young aged : SynapseAgeingState)
    {D L : ℕ} (hD : 0 < D) (hL : 0 < L) {σy ρ q : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (heff : aged.dEffector < young.dEffector)
    (htarget : aged.dHealthy < young.dHealthy)
    (hmal : young.dMalignant ≤ aged.dMalignant) :
    readoutErrorFloor D young.dEffector σy ρ ≤ readoutErrorFloor D aged.dEffector σy ρ ∧
      integratedError q young.dEffector L < integratedError q aged.dEffector L ∧
      aged.complexityGap < young.complexityGap := by
  have hbase := immunosenescence_two_sided_degradation young aged hD (σy := σy) hρ heff.le htarget hmal
  have hkp := integratedError_strictAnti_channels hq0 hq1 hL heff
  exact ⟨hbase.1, hkp, hbase.2⟩

/-- **CONJECTURE:** Empirical identification of physiological ageing, lagging biomarkers,
and resilience decline (Lipsitz & Goldberger 1992; Cohen et al. 2022) with `bufferedMarker`
and `OrganismState`. -/
def ageingEmpiricalStatus : ClaimStatus := .conjecture

/-- **CONJECTURE:** Empirical hypothesis that immunosenescence tracks simultaneous complexity
loss on *both* sides of the immunological synapse — reduced multi-channel sensing capacity on
aged effector cells and reduced multi-scale complexity on ageing target tissues. -/
def immunosenescenceTwoSidedStatus : ClaimStatus := .conjecture

end

end Unification.Multicellular.Ageing

#print axioms Unification.Multicellular.Ageing.single_scale_marker_misses_multiscale_loss
#print axioms Unification.Multicellular.Ageing.processMultiscaleComplexity_nonneg
#print axioms Unification.Multicellular.Ageing.bufferedMarker_ge_of_antitone
#print axioms Unification.Multicellular.Ageing.lagging_marker_overestimates_declining_whole
#print axioms Unification.Multicellular.Ageing.heavier_buffering_increases_marker_lag
#print axioms Unification.Multicellular.Ageing.lagging_marker_false_reassurance_at_threshold
#print axioms Unification.Multicellular.Ageing.not_strictly_declining_processMultiscaleComplexity
#print axioms Unification.Multicellular.Ageing.declining_process_marker_overestimates
#print axioms Unification.Multicellular.Ageing.treating_marker_at_expense_of_resilience_worsens_whole
#print axioms Unification.Multicellular.Ageing.biomarker_readout_merges_prodromal_fragility
#print axioms Unification.Multicellular.Ageing.immunosenescence_two_sided_degradation
#print axioms Unification.Multicellular.Ageing.immunosenescence_degrades_proofreading_and_margin
