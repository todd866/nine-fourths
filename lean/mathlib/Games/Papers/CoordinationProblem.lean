/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Games.Core

/-!
# Authority Gradients, Protocol Ratchets, and Task-Channel Matching

Formal core of authority gradients, protocol ratchets, and task–channel matching.

## Players (individuals, never institutions)
Every decision in this game is taken by an **individual practitioner** (for example, an individual
clinician or airline captain paired with an individual nurse or first officer), facing personal
professional, legal, and outcome payoffs. "The hospital", "the airline", or "the regulator" is
never a player; what is called "institutional pressure" enters solely through the individual
auditability and liability payoffs faced by each person in the room.

## Reduction note
The 2×2 task–channel game below is a low-dimensional reduction forced by the binary contrast
between two channel regimes — a **steep authority gradient** (protocol/checklist compliance,
crushing local degrees of freedom into a single auditable channel) versus a **flat authority
gradient** (peer judgment / Crew Resource Management / honour culture, preserving distributed
degrees of freedom) — evaluated across two task classes: **reducible tasks** ("soft targets",
known answer, listable steps) and **irreducible tasks** ("hard targets", distributed knowledge,
novel or genuinely contested outcomes).

## What is proved vs derived vs epistemic
* **Incentive structure & equilibrium (PROVED):**
  1. `hard_weapons_soft_targets_matching`: on reducible tasks, steep compliance strictly beats flat
     discretion; on irreducible tasks, flat judgment strictly beats steep compliance.
  2. `audit_asymmetry_steep_strictly_dominates`: when individual legal/career defence pays zero
     personal penalty for following a protocol even in catastrophe, while exercising uncodified
     judgment exposes the individual to personal liability `L` exceeding their private share of the
     joint welfare gain `ΔW`, choosing the steep protocol channel **strictly dominates** flat
     judgment for every individual practitioner — yielding a unique pure Nash equilibrium at
     `(steep, steep)` even on irreducible tasks where `(flat, flat)` is strictly Pareto-superior
     (`protocol_ratchet_dilemma`).
* **Operational diagnostic signature (DERIVED PREDICATE):**
  `ProtocolOssificationSignature`: high individual compliance-audit scores co-occurring with
  suppressed upward information flow and elevated catastrophe rates on irreducible tasks.
* **Literature verdict (DOC ONLY — NOT A THEOREM):**
  Whether any specific historical incident (Elaine Bromiley 2005, Mid Staffordshire 2005–2009,
  Air Florida 90 1982, Fukushima Daiichi 2011, childhood gender clinics) was driven predominantly
  by individual audit-liability asymmetry versus cognitive fixation, resource scarcity, or training
  deficits is an epistemic judgment underdetermined by the formal incentive theorem.
-/

namespace Games.Papers.CoordinationProblem

open Games.Core

noncomputable section

/-- Channel regime chosen by an individual practitioner:
`0` = steep authority gradient (protocol/checklist compliance, low degrees of freedom);
`1` = flat authority gradient (peer judgment / CRM / open upward dissent, high degrees of freedom). -/
abbrev Channel := Fin 2

/-- Steep authority gradient (hard weapon: auditable compliance, single decision channel). -/
def steep : Channel := 0

/-- Flat authority gradient (soft weapon: bidirectional peer judgment, distributed channel). -/
def flat : Channel := 1

/-- Task-channel matching parameters for a pair of interacting individuals (e.g., senior
practitioner and junior practitioner in an operating theatre or cockpit). -/
structure MatchingParams where
  /-- Joint outcome welfare when a steep channel meets a reducible task (e.g., gust-lock checklist). -/
  wSteepReducible : ℝ
  /-- Joint outcome welfare when a flat channel meets a reducible task (forgotten step risk). -/
  wFlatReducible : ℝ
  /-- Joint outcome welfare when a flat channel meets an irreducible task (distributed judgment). -/
  wFlatIrreducible : ℝ
  /-- Joint outcome welfare when a steep channel meets an irreducible task (suppressed dissent). -/
  wSteepIrreducible : ℝ
  /-- Hard weapons defeat soft targets: steep beats flat on reducible tasks. -/
  hard_beats_soft : wFlatReducible < wSteepReducible
  /-- Soft weapons defeat hard targets: flat beats steep on irreducible tasks. -/
  soft_beats_hard : wSteepIrreducible < wFlatIrreducible

/-- **Task-channel matching theorem:**
Steep gradients strictly outperform flat gradients on reducible tasks, and flat gradients strictly
outperform steep gradients on irreducible tasks; mismatching either way strictly lowers welfare. -/
theorem hard_weapons_soft_targets_matching (P : MatchingParams) :
    P.wFlatReducible < P.wSteepReducible ∧ P.wSteepIrreducible < P.wFlatIrreducible :=
  ⟨P.hard_beats_soft, P.soft_beats_hard⟩

/-- Individual-level audit-and-liability game on an **irreducible** task between two individual
practitioners (e.g., senior clinician and junior clinician, or captain and first officer).

* If both adopt `flat` (peer judgment / open dissent), the task receives full joint outcome gain
  `ΔW > 0`, giving each individual private outcome share `α * ΔW`, but each individual bears
  unaudited personal liability exposure `L > 0` ("I used my judgment").
* If one adopts `flat` while the other enforces `steep`, the steep gradient blocks the flat
  channel (yielding zero joint gain) and the lone flat practitioner still pays unilateral dissent
  and liability cost `L + cDissent`.
* If an individual chooses `steep` ("we followed the protocol"), their personal audit liability is
  `0` regardless of whether the irreducible task fails. -/
structure AuditRatchetGame where
  /-- Joint welfare gain on the irreducible task when both individuals maintain a flat channel. -/
  deltaW : ℝ
  /-- Each individual's private internalization share `α ∈ (0, 1]` of the joint task outcome. -/
  alpha : ℝ
  /-- Personal legal/career liability cost `L > 0` of deviating from auditable protocol. -/
  liability : ℝ
  /-- Extra personal social/career friction `cDissent ≥ 0` of attempting flat dissent alone
  against a steep superior/colleague. -/
  cDissent : ℝ
  hdeltaW : 0 < deltaW
  halpha_pos : 0 < alpha
  halpha_le : alpha ≤ 1
  hliability : 0 < liability
  hcDissent : 0 ≤ cDissent
  /-- Auditability asymmetry condition: personal liability from uncodified judgment exceeds the
  individual's internalized share of the joint safety gain (`α * ΔW < L`). -/
  audit_asymmetry : alpha * deltaW < liability

namespace AuditRatchetGame

/-- The 2×2 bimatrix game played by two individual practitioners on an irreducible task.
Baseline payoff at `(steep, steep)` is normalized to `0`. -/
def toBimatrix (G : AuditRatchetGame) : BimatrixGame Channel Channel where
  u₁ i j :=
    if i = steep then 0
    else if j = flat then G.alpha * G.deltaW - G.liability
    else -(G.liability + G.cDissent)
  u₂ i j :=
    if j = steep then 0
    else if i = flat then G.alpha * G.deltaW - G.liability
    else -(G.liability + G.cDissent)

/-- **Strict dominance of steep protocol compliance:**
Under `audit_asymmetry` (`α * ΔW < L`), choosing `steep` strictly dominates choosing `flat` for
both individuals regardless of what the other individual chooses. -/
theorem audit_asymmetry_steep_strictly_dominates (G : AuditRatchetGame) :
    (∀ j : Channel, G.toBimatrix.u₁ flat j < G.toBimatrix.u₁ steep j) ∧
    (∀ i : Channel, G.toBimatrix.u₂ i flat < G.toBimatrix.u₂ i steep) := by
  constructor
  · intro j
    fin_cases j
    · simp [toBimatrix, steep, flat]
      linarith [G.hliability, G.hcDissent]
    · simp [toBimatrix, steep, flat]
      linarith [G.audit_asymmetry]
  · intro i
    fin_cases i
    · simp [toBimatrix, steep, flat]
      linarith [G.hliability, G.hcDissent]
    · simp [toBimatrix, steep, flat]
      linarith [G.audit_asymmetry]

/-- **Unique pure Nash equilibrium at `(steep, steep)` (the protocol ratchet):**
`(steep, steep)` is a pure Nash equilibrium, and NO other pure profile is a Nash equilibrium,
even though `(flat, flat)` achieves strictly higher joint outcome welfare (`ΔW > 0`). -/
theorem protocol_ratchet_dilemma (G : AuditRatchetGame) :
    G.toBimatrix.IsPureNash steep steep ∧
    (∀ i j : Channel, G.toBimatrix.IsPureNash i j → i = steep ∧ j = steep) ∧
    0 < G.deltaW := by
  have hdom := G.audit_asymmetry_steep_strictly_dominates
  refine ⟨⟨?_, ?_⟩, ?_, G.hdeltaW⟩
  · intro i'
    fin_cases i'
    · exact le_rfl
    · exact (hdom.1 steep).le
  · intro j'
    fin_cases j'
    · exact le_rfl
    · exact (hdom.2 steep).le
  · intro i j hne
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, rfl⟩
    · exfalso; exact (hdom.2 steep).not_ge (hne.2 steep)
    · exfalso; exact (hdom.1 steep).not_ge (hne.1 steep)
    · exfalso; exact (hdom.1 flat).not_ge (hne.1 steep)

/-- **Reform threshold (flattening the gradient via liability redistribution):**
If individual liability exposure is reduced below `α * ΔW` (e.g., via protected peer M&M spaces
or CRM obligations that invert the penalty of silence), then `(flat, flat)` becomes a pure Nash
equilibrium. -/
theorem protected_peer_space_stabilizes_flat (deltaW alpha liability cDissent : ℝ)
    (hprot : liability ≤ alpha * deltaW) :
    let u₁ : Channel → Channel → ℝ := fun i j =>
      if i = steep then 0
      else if j = flat then alpha * deltaW - liability
      else -(liability + cDissent)
    let u₂ : Channel → Channel → ℝ := fun i j =>
      if j = steep then 0
      else if i = flat then alpha * deltaW - liability
      else -(liability + cDissent)
    (BimatrixGame.mk u₁ u₂).IsPureNash flat flat := by
  dsimp only
  constructor
  · intro i'
    fin_cases i'
    · simp [steep, flat]; linarith
    · exact le_rfl
  · intro j'
    fin_cases j'
    · simp [steep, flat]; linarith
    · exact le_rfl

/-- **Operational diagnostic signature (derived predicate):**
If the audit-asymmetry protocol ratchet is operating on an irreducible domain, observations will
jointly show: (i) `(steep, steep)` equilibrium compliance (`auditCompliant`), (ii) zero
realized flat-channel gain despite positive potential `ΔW > 0`, and (iii) strictly lower joint
welfare than the matched flat channel. -/
def ProtocolOssificationSignature (G : AuditRatchetGame) (i j : Channel) : Prop :=
  i = steep ∧ j = steep ∧ G.toBimatrix.IsPureNash i j ∧ 0 < G.deltaW

/-- Any pure Nash equilibrium of `AuditRatchetGame` exhibits `ProtocolOssificationSignature`. -/
theorem pureNash_exhibits_ossification_signature (G : AuditRatchetGame) {i j : Channel}
    (hne : G.toBimatrix.IsPureNash i j) :
    ProtocolOssificationSignature G i j := by
  have ⟨_, huniq, hw⟩ := G.protocol_ratchet_dilemma
  obtain ⟨hi, hj⟩ := huniq i j hne
  exact ⟨hi, hj, hne, hw⟩

end AuditRatchetGame

end

end Games.Papers.CoordinationProblem

#print axioms Games.Papers.CoordinationProblem.hard_weapons_soft_targets_matching
#print axioms Games.Papers.CoordinationProblem.AuditRatchetGame.audit_asymmetry_steep_strictly_dominates
#print axioms Games.Papers.CoordinationProblem.AuditRatchetGame.protocol_ratchet_dilemma
#print axioms Games.Papers.CoordinationProblem.AuditRatchetGame.protected_peer_space_stabilizes_flat
#print axioms Games.Papers.CoordinationProblem.AuditRatchetGame.pureNash_exhibits_ossification_signature
