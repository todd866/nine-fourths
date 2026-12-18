import Unification.RegistrationHeat.KrausBound
import Unification.RegistrationHeat.QuantumCut
import Unification.RegistrationHeat.Saturation

/-!
# The quantum heat law for a record of fixed capacity with correlated labels

`QuantumCut.lean` proved, for a record whose joint law with the arriving labels is a free input,
`heat + k_B T ΔH(record) ≥ k_B T (ΔS_vN − Σₖ I(labelₖ; recordₖ))`, and listed the statement
without the mutual-information term as NOT SHOWN. This module derives the joint law of the record
and the labels from the history itself and proves the statement without that term.

**Classical strong subadditivity** (Shannon, finite).
* `condEntropy_le_push`: conditioning on a function of the condition never lowers the conditional
  entropy, `H(b | a) ≤ H(b | f a)` (Gibbs's inequality, as for `condEntropy_eq_iff_indep`).
* `shannonEntropy_strong_subadditivity`: `H(X, Y, Z) + H(Y) ≤ H(X, Y) + H(Y, Z)`.

**The record of a quantum history** (`QuantumHistory.recJoint`, `QuantumCutRecord`). A quantum
history (`QuantumHistory`: a unitary, then a pinching onto the blocks a cut distinguishes, at every
step) is registered by a finite cut with memory `M`. Its outcomes `b₀ b₁ …` have their sequential
law `seqDist` (`KrausBound.lean`); the memory starts with content drawn from `ν`, independent of the
system's state, and at step `k` absorbs the outcome `b_k` by the cut's update `u k`. So the memory at
step `k` is the function `cutMemAt u k m₀ (b₀ … b_{k−1})` of its initial content and the earlier
outcomes, and the joint law of (memory, outcome) at step `k` is a theorem, not an input
(`recJoint`). Its outcome marginal is the block distribution of the pinching (`recJoint_snd`), and
its memory marginal at `k + 1` is the image of the step-`k` law under the update (`recLaw_succ`).
* `condEntropy_seqJoint_le_recJoint`: `H(b_k | b₀ … b_{k−1}) ≤ H(b_k | memory_k)`. The memory is a
  function of (initial content, earlier outcomes), and the initial content is independent of the
  outcomes, so strong subadditivity applies.

**NAMED HYPOTHESIS** `QuantumCutRecord`: at every step one `Landauer.ThermodynamicProcess` (second
law only) takes the law of (memory, outcome) to the updated memory with the outcome's carrier left at
`slot`. That is the same physical input as `CutRegistrar`.

**THEOREMS** (between the start and step `t`):
* `QuantumCutRecord.entropy_le_condInfo`: `S(ρ_t) − S(ρ₀) ≤ Σ_{k<t} H(b_k | memory_k)`.
* `QuantumCutRecord.quantum_clausius`: `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN`. No
  mutual-information term, and the labels may be correlated with the memory.
* `quantum_clausius_sub_capacity`: `heat ≥ k_B T (ΔS_vN − (ln |M| − H(ν)))`, so `heat ≥
  k_B T (ΔS_vN − ln |M|)`; `quantum_clausius_of_full`: with the memory full at the start
  (`H(ν) = ln |M|`), `heat ≥ k_B T ΔS_vN`, in bits `k_B T ln 2 · Δ entropyCount`.
* `QuantumCutRecord.heat_ge_outcomes`: over any stretch `[p, q)`, `heat + k_B T ΔH(memory) ≥
  k_B T (H(b₀ … b_{q−1}) − H(b₀ … b_{p−1}))`.

**Which term cannot be removed** (`mutualInfo_term_needed`). In `CorrRecordedQuantumHistory` the
joint law of (record, label) is a free input. For every state with coherence across the blocks of
a pinching there is such a history whose record already holds a copy of each label: it absorbs the
label at zero heat with no change of its entropy, while the pinching produces entropy. So there
`heat + k_B T ΔH(record) < k_B T ΔS_vN`, and the term `Σ I(label; record)` of
`quantum_clausius_corr` is exactly what is lost. The record of `QuantumCutRecord` cannot do this:
its content is a function of its initial content, which is independent of the system, and of
outcomes already produced. `coherentPair` gives a qubit state with that coherence.

**NOT SHOWN.** The von Neumann form over a stretch `[p, q)` with `p > 0`: the memory at `p` is
correlated with the earlier outcomes, and `S(ρ_q) − S(ρ_p) ≤ H(b_p … b_{q−1} | b₀ … b_{p−1})` is not
proved here. The statement is proved from the start of the history (`quantum_clausius`) and, for a
stretch, in terms of the outcomes' Shannon entropy (`heat_ge_outcomes`). `QuantumStretch.lean`
proves the stretch form from quantum strong subadditivity (`KrausGainConvex`), and with no
hypothesis up to the label information of the first `p` steps that did not become entropy.
-/

namespace Unification.RegistrationCore

open MeasurementAsErasure Matrix Landauer Finset
open scoped ComplexOrder

noncomputable section

/-! ## Classical strong subadditivity -/

section SSA

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

/-- An expectation under a pushforward is an expectation under the original law. -/
theorem sum_pushDist_mul (F : Ω → Ω') (p : ProbDist Ω) (g : Ω' → ℝ) :
    ∑ y, (pushDist F p).prob y * g y = ∑ x, p.prob x * g (F x) := by
  simp only [pushDist_prob, Finset.sum_mul]
  rw [← Finset.sum_fiberwise univ F (fun x => p.prob x * g (F x))]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
    rw [(Finset.mem_filter.1 hx).2]

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

/-- The first marginal of `(f a, b)` is the image of the first marginal under `f`. -/
theorem fstDist_push_map_fst (J : ProbDist (α × β)) (f : α → γ) :
    fstDist (pushDist (fun x => (f x.1, x.2)) J) = pushDist f (fstDist J) := by
  unfold fstDist
  rw [pushDist_pushDist, pushDist_pushDist]
  rfl

omit [DecidableEq α] in
/-- **THEOREM** (conditioning on less never lowers conditional entropy). For a joint law `J` of
`(a, b)` and any `f`, `H(b | a) ≤ H(b | f a)`. -/
theorem condEntropy_le_push (J : ProbDist (α × β)) (f : α → γ) [DecidableEq α] :
    condEntropy J ≤ condEntropy (pushDist (fun x => (f x.1, x.2)) J) := by
  set F : α × β → γ × β := fun x => (f x.1, x.2) with hF
  set K := pushDist F J with hK
  set P := fstDist J with hP
  set Q := fstDist K with hQ
  have hQP : Q = pushDist f P := fstDist_push_map_fst J f
  -- The conditional entropy of `K` as an expectation under `J`.
  have hcK : condEntropy K = ∑ x, -(J.prob x * Real.log (K.prob (F x) / Q.prob (F x).1)) := by
    unfold condEntropy
    have := sum_pushDist_mul F J (fun y => -Real.log (K.prob y / Q.prob y.1))
    simp only [mul_neg] at this
    rw [← hK] at this
    simpa only [Finset.sum_neg_distrib] using this
  -- The Gibbs term.
  set t : α × β → ℝ := fun x => P.prob x.1 * K.prob (F x) / Q.prob (f x.1) with ht
  have hJK : ∀ x, J.prob x ≤ K.prob (F x) := fun x => le_pushDist_prob F J x
  have hJP : ∀ x, J.prob x ≤ P.prob x.1 := fun x => le_pushDist_prob Prod.fst J x
  have hPQ : ∀ a, P.prob a ≤ Q.prob (f a) := fun a => by rw [hQP]; exact le_pushDist_prob f P a
  have hterm : ∀ x, -(J.prob x * Real.log (J.prob x / P.prob x.1)) ≤
      -(J.prob x * Real.log (K.prob (F x) / Q.prob (F x).1)) + (t x - J.prob x) := by
    intro x
    rcases (J.nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, neg_zero, zero_add, sub_zero, ht]
      exact div_nonneg (mul_nonneg (P.nonneg _) (K.nonneg _)) (Q.nonneg _)
    · have hPp : 0 < P.prob x.1 := hpos.trans_le (hJP x)
      have hKp : 0 < K.prob (F x) := hpos.trans_le (hJK x)
      have hQp : 0 < Q.prob (f x.1) := hPp.trans_le (hPQ x.1)
      have hr : 0 < P.prob x.1 * K.prob (F x) / (J.prob x * Q.prob (f x.1)) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hr
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hPp.ne' hKp.ne',
        Real.log_mul hpos.ne' hQp.ne'] at hlog
      have h2 := mul_le_mul_of_nonneg_left hlog hpos.le
      have h3 : J.prob x * (P.prob x.1 * K.prob (F x) / (J.prob x * Q.prob (f x.1)) - 1) =
          t x - J.prob x := by
        simp only [ht]; field_simp
      change -(J.prob x * Real.log (J.prob x / P.prob x.1)) ≤
        -(J.prob x * Real.log (K.prob (F x) / Q.prob (f x.1))) + (t x - J.prob x)
      rw [Real.log_div hpos.ne' hPp.ne', Real.log_div hKp.ne' hQp.ne']
      nlinarith
  -- The Gibbs terms sum to at most one.
  have hsumK : ∀ a, ∑ b, K.prob (f a, b) = Q.prob (f a) := fun a => by
    rw [hQ]; unfold fstDist; rw [pushDist_fst_prob]
  have htsum : ∑ x, t x ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hrow : ∀ a, ∑ b, t (a, b) ≤ P.prob a := by
      intro a
      simp only [ht]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      change (P.prob a * ∑ b, K.prob (f a, b)) / Q.prob (f a) ≤ P.prob a
      rw [hsumK]
      rcases (Q.nonneg (f a)).eq_or_lt with h0 | hpos
      · rw [← h0, div_zero]; exact P.nonneg a
      · rw [mul_div_assoc, div_self hpos.ne', mul_one]
    calc ∑ a, ∑ b, t (a, b) ≤ ∑ a, P.prob a := Finset.sum_le_sum fun a _ => hrow a
      _ = 1 := P.sum_eq_one
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ (univ : Finset (α × β))) => hterm x
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, J.sum_eq_one, ← hcK] at hsum
  unfold condEntropy at hsum ⊢
  linarith

/-- **THEOREM** (classical strong subadditivity). For a joint law `P` of `(X, Y, Z)`,
`H(X, Y, Z) + H(Y) ≤ H(X, Y) + H(Y, Z)`. -/
theorem shannonEntropy_strong_subadditivity (P : ProbDist (α × β × γ)) :
    shannonEntropy P + shannonEntropy (pushDist (fun x => x.2.1) P) ≤
      shannonEntropy (pushDist (fun x => (x.1, x.2.1)) P) +
        shannonEntropy (pushDist (fun x => x.2) P) := by
  set g : α × β × γ → (α × β) × γ := fun x => ((x.1, x.2.1), x.2.2) with hg
  have hinj : Function.Injective g := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [hg, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  set J := pushDist g P with hJ
  have hHJ : shannonEntropy J = shannonEntropy P := shannonEntropy_push_of_injective hinj P
  have hfJ : fstDist J = pushDist (fun x => (x.1, x.2.1)) P := by
    unfold fstDist; rw [hJ, pushDist_pushDist]; rfl
  set K := pushDist (fun y : (α × β) × γ => (y.1.2, y.2)) J with hK
  have hKe : K = pushDist (fun x => x.2) P := by
    rw [hK, hJ, pushDist_pushDist]; rfl
  have hfK : fstDist K = pushDist (fun x => x.2.1) P := by
    unfold fstDist; rw [hK, hJ, pushDist_pushDist, pushDist_pushDist]; rfl
  have h1 := shannonEntropy_eq_add_condEntropy J
  have h2 := shannonEntropy_eq_add_condEntropy K
  have h3 := condEntropy_le_push J (fun a : α × β => a.2)
  rw [← hK] at h3
  rw [hHJ, hfJ] at h1
  rw [hfK] at h2
  rw [← hKe]
  linarith

end SSA

/-! ## Products and pushforwards -/

section ProdPush

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ]

omit [DecidableEq β] in
/-- Pushing the second factor of a product forward. -/
theorem pushDist_prod_map_snd (p : ProbDist α) (q : ProbDist β) (g : β → γ) :
    pushDist (fun z : α × β => (z.1, g z.2)) (p.prod q) = p.prod (pushDist g q) := by
  ext x
  simp only [pushDist_prob, ProbDist.prod]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_eq_single x.1]
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : g b = x.2
    · simp [h]
    · have hne : (x.1, g b) ≠ x := fun he => h (by rw [← he])
      simp [h, hne]
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Prod.ext_iff, ha]
  · simp

end ProdPush

/-! ## The record of a quantum history -/

section Record

variable {ι β M : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype M]
  [DecidableEq M]

/-- The memory of a finite cut after it has absorbed the outcomes `b₀ … b_{k−1}`, from initial
content `m`, by the updates `u`. -/
def cutMemAt (u : ℕ → M → β → M) : (k : ℕ) → M → (Fin k → β) → M
  | 0, m, _ => m
  | k + 1, m, b => u k (cutMemAt u k m (Fin.init b)) (b (Fin.last k))

omit [Fintype β] [DecidableEq β] [Fintype M] [DecidableEq M] in
theorem cutMemAt_succ (u : ℕ → M → β → M) (k : ℕ) (m : M) (b : Fin (k + 1) → β) :
    cutMemAt u (k + 1) m b = u k (cutMemAt u k m (Fin.init b)) (b (Fin.last k)) := rfl

namespace QuantumHistory

variable (H : QuantumHistory ι β) (ν : ProbDist M) (u : ℕ → M → β → M)

/-- The law of the memory at step `k`: initial content drawn from `ν`, independent of the system,
and the outcomes `b₀ … b_{k−1}` with their sequential law. -/
def recLaw (k : ℕ) : ProbDist M :=
  pushDist (fun z : M × (Fin k → β) => cutMemAt u k z.1 z.2) (ν.prod (H.seqDist k))

/-- The joint law of (memory, outcome) at step `k`, derived from the history. -/
def recJoint (k : ℕ) : ProbDist (M × β) :=
  pushDist (fun z : M × (Fin (k + 1) → β) => (cutMemAt u k z.1 (Fin.init z.2), z.2 (Fin.last k)))
    (ν.prod (H.seqDist (k + 1)))

/-- The joint law of ((initial content, earlier outcomes), outcome) at step `k`. -/
def recFullJoint (k : ℕ) : ProbDist ((M × (Fin k → β)) × β) :=
  pushDist (fun z : M × (Fin (k + 1) → β) => ((z.1, Fin.init z.2), z.2 (Fin.last k)))
    (ν.prod (H.seqDist (k + 1)))

theorem recLaw_zero : H.recLaw ν u 0 = ν := by
  unfold recLaw
  exact fstDist_prod ν _

theorem fstDist_recFullJoint (k : ℕ) : fstDist (H.recFullJoint ν k) = ν.prod (H.seqDist k) := by
  unfold fstDist recFullJoint
  rw [pushDist_pushDist]
  change pushDist (fun z : M × (Fin (k + 1) → β) => (z.1, Fin.init z.2)) _ = _
  rw [pushDist_prod_map_snd, H.seqDist_init]

theorem recJoint_eq_push (k : ℕ) :
    H.recJoint ν u k =
      pushDist (fun y : (M × (Fin k → β)) × β => (cutMemAt u k y.1.1 y.1.2, y.2))
        (H.recFullJoint ν k) := by
  unfold recJoint recFullJoint
  rw [pushDist_pushDist]
  rfl

/-- **THEOREM**. The memory marginal of `recJoint k` is the memory's law at step `k`. -/
theorem fstDist_recJoint (k : ℕ) : fstDist (H.recJoint ν u k) = H.recLaw ν u k := by
  rw [recJoint_eq_push]
  refine (fstDist_push_map_fst (H.recFullJoint ν k)
    (fun a : M × (Fin k → β) => cutMemAt u k a.1 a.2)).trans ?_
  rw [fstDist_recFullJoint]
  rfl

/-- **THEOREM** (the arriving label is the pinching's outcome). The outcome marginal of
`recJoint k` is the block distribution of the state before the pinching of step `k`. -/
theorem sndDist_recJoint (k : ℕ) : sndDist (H.recJoint ν u k) = blockDist (H.blk k) (H.pre k) := by
  unfold sndDist recJoint
  rw [pushDist_pushDist]
  have : (Prod.snd ∘ fun z : M × (Fin (k + 1) → β) =>
      (cutMemAt u k z.1 (Fin.init z.2), z.2 (Fin.last k))) =
      (fun b : Fin (k + 1) → β => b (Fin.last k)) ∘ Prod.snd := rfl
  rw [this, ← pushDist_pushDist]
  change pushDist _ (sndDist (ν.prod (H.seqDist (k + 1)))) = _
  rw [sndDist_prod, H.seqDist_last]

/-- **THEOREM** (the memory step is the cut's update). The memory's law at step `k + 1` is the
image of the law of (memory, outcome) at step `k` under the update `u k`. -/
theorem recLaw_succ (k : ℕ) :
    H.recLaw ν u (k + 1) = pushDist (fun p : M × β => u k p.1 p.2) (H.recJoint ν u k) := by
  unfold recLaw recJoint
  rw [pushDist_pushDist]
  rfl

/-- **THEOREM** (strong subadditivity applied to the history). The outcome of step `k` carries at
least as much information beyond the memory as beyond all earlier outcomes:
`H(b_k | b₀ … b_{k−1}) ≤ H(b_k | memory_k)`. -/
theorem condEntropy_seqJoint_le_recJoint (k : ℕ) :
    condEntropy (H.seqJoint k) ≤ condEntropy (H.recJoint ν u k) := by
  have hinj : Function.Injective
      (fun z : M × (Fin (k + 1) → β) => ((z.1, Fin.init z.2), z.2 (Fin.last k))) := by
    rintro ⟨m, b⟩ ⟨m', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    rw [← Fin.snoc_init_self b, ← Fin.snoc_init_self b', h1, h2]
  have hG : condEntropy (H.recFullJoint ν k) = condEntropy (H.seqJoint k) := by
    have h1 := shannonEntropy_eq_add_condEntropy (H.recFullJoint ν k)
    have h2 : shannonEntropy (H.recFullJoint ν k) = shannonEntropy ν +
        shannonEntropy (H.seqDist (k + 1)) := by
      unfold recFullJoint
      rw [shannonEntropy_push_of_injective hinj, shannonEntropy_prod]
    rw [fstDist_recFullJoint, shannonEntropy_prod] at h1
    have h3 := H.seqDist_succ k
    linarith
  rw [← hG, recJoint_eq_push]
  exact condEntropy_le_push (H.recFullJoint ν k) (fun a : M × (Fin k → β) => cutMemAt u k a.1 a.2)

end QuantumHistory

/-- **NAMED HYPOTHESIS: the physical process of a quantum cut's registrations.** A quantum history
registered by a finite cut with memory `M`: initial content drawn from `init`, independent of the
system; update `u k` at step `k`. At every step a second-law process on (memory, outcome carrier)
takes the derived law of (memory, outcome), `recJoint`, to the updated memory, with the outcome's
carrier left at `slot`. -/
structure QuantumCutRecord (bath : ThermalBath) (ι β M : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β] [Fintype M] [DecidableEq M] where
  /-- The quantum history. -/
  hist : QuantumHistory ι β
  /-- The law of the memory's initial content. -/
  init : ProbDist M
  /-- The cut's update at each step. -/
  u : ℕ → M → β → M
  /-- Where the outcome's carrier is left once the outcome is in the memory. -/
  slot : β
  /-- The process carrying out step `k`. -/
  proc : ℕ → ThermodynamicProcess (Ω := M × β) bath
  initial_eq : ∀ k, (proc k).initial = hist.recJoint init u k
  final_eq : ∀ k, (proc k).final = (hist.recLaw init u (k + 1)).prod (ProbDist.pointMass slot)

namespace QuantumCutRecord

variable {bath : ThermalBath} (Q : QuantumCutRecord bath ι β M)

/-- The registrations as a record history with correlated labels. -/
def toHistory : CorrRecordHistory bath M β where
  joint := Q.hist.recJoint Q.init Q.u
  absorb k p := Q.u k p.1 p.2
  slot := Q.slot
  proc := Q.proc
  initial_eq := Q.initial_eq
  final_eq k := by rw [QuantumHistory.fstDist_recJoint]; exact Q.final_eq k
  rec_succ k := by rw [QuantumHistory.fstDist_recJoint]; exact Q.hist.recLaw_succ Q.init Q.u k

/-- The same registrations as a `CorrRecordedQuantumHistory`. -/
def toCorr : CorrRecordedQuantumHistory bath ι β M where
  hist := Q.hist
  record := Q.toHistory
  label_eq k := Q.hist.sndDist_recJoint Q.init Q.u k

theorem toHistory_record (k : ℕ) : Q.toHistory.record k = Q.hist.recLaw Q.init Q.u k :=
  Q.hist.fstDist_recJoint Q.init Q.u k

theorem toHistory_record_zero : Q.toHistory.record 0 = Q.init := by
  rw [toHistory_record, QuantumHistory.recLaw_zero]

/-- **THEOREM** (the entropy produced is at most what the labels add beyond the memory). Over the
first `t` steps, `S(ρ_t) − S(ρ₀) ≤ Σ_{k<t} H(b_k | memory_k)`. -/
theorem entropy_le_condInfo (t : ℕ) :
    vonNeumannEntropy (Q.hist.state t) - vonNeumannEntropy Q.hist.ρ₀ ≤ Q.toHistory.condInfo 0 t := by
  have h := (Q.hist.entropy_le_sum_condEntropy t).1
  have h2 : ∑ k ∈ Finset.range t, condEntropy (Q.hist.seqJoint k) ≤ Q.toHistory.condInfo 0 t := by
    rw [CorrRecordHistory.condInfo, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_le_sum fun k _ => Q.hist.condEntropy_seqJoint_le_recJoint Q.init Q.u k
  linarith

/-- **THEOREM** (quantum Clausius for a record of fixed capacity, correlated labels). From the start
to step `t`, `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN`. No mutual-information term. -/
theorem quantum_clausius (t : ℕ) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state t) - vonNeumannEntropy Q.hist.ρ₀) -
      (shannonEntropy (Q.toHistory.record t) - shannonEntropy Q.init)) ≤ Q.toHistory.heat 0 t := by
  have h1 := Q.toHistory.heat_ge (Nat.zero_le t)
  rw [toHistory_record_zero] at h1
  have h2 := Q.entropy_le_condInfo t
  have := bath.kT_pos
  nlinarith

/-- **THEOREM** (with the capacity). `heat ≥ k_B T (ΔS_vN − (ln |M| − H(ν)))`, and so
`heat ≥ k_B T (ΔS_vN − ln |M|)`. -/
theorem quantum_clausius_sub_capacity (t : ℕ) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state t) - vonNeumannEntropy Q.hist.ρ₀) -
        (Real.log (Fintype.card M : ℝ) - shannonEntropy Q.init)) ≤ Q.toHistory.heat 0 t ∧
      bath.kT * ((vonNeumannEntropy (Q.hist.state t) - vonNeumannEntropy Q.hist.ρ₀) -
        Real.log (Fintype.card M : ℝ)) ≤ Q.toHistory.heat 0 t := by
  have h := Q.quantum_clausius t
  have h1 := shannonEntropy_le_log_card (Q.toHistory.record t)
  have h2 := shannonEntropy_nonneg Q.init
  have := bath.kT_pos
  constructor <;> nlinarith

/-- **THEOREM** (the full record: `δQ ≥ T dS`). If the memory starts full, `H(ν) = ln |M|`, then
`heat ≥ k_B T ΔS_vN`, in bits `heat ≥ k_B T ln 2 · Δ entropyCount`. -/
theorem quantum_clausius_of_full (hfull : shannonEntropy Q.init = Real.log (Fintype.card M : ℝ))
    (t : ℕ) :
    bath.kT * (vonNeumannEntropy (Q.hist.state t) - vonNeumannEntropy Q.hist.ρ₀) ≤
        Q.toHistory.heat 0 t ∧
      bath.kT * Real.log 2 * Q.hist.entropyCount.elapsed 0 t ≤ Q.toHistory.heat 0 t := by
  have h := (Q.quantum_clausius_sub_capacity t).1
  rw [hfull, sub_self, sub_zero] at h
  refine ⟨h, ?_⟩
  rw [QuantumHistory.entropyCount_elapsed]
  have e : bath.kT * Real.log 2 *
      ((vonNeumannEntropy (Q.hist.state t) - vonNeumannEntropy (Q.hist.state 0)) / Real.log 2) =
      bath.kT * (vonNeumannEntropy (Q.hist.state t) - vonNeumannEntropy Q.hist.ρ₀) := by
    field_simp [(Real.log_pos one_lt_two).ne']; rfl
  rw [e]; exact h

/-- **THEOREM** (any stretch, in the outcomes' entropy). Between steps `p ≤ q`,
`heat + k_B T ΔH(memory) ≥ k_B T (H(b₀ … b_{q−1}) − H(b₀ … b_{p−1}))`. -/
theorem heat_ge_outcomes {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((shannonEntropy (Q.hist.seqDist q) - shannonEntropy (Q.hist.seqDist p)) -
      (shannonEntropy (Q.toHistory.record q) - shannonEntropy (Q.toHistory.record p))) ≤
      Q.toHistory.heat p q := by
  have h1 := Q.toHistory.heat_ge hpq
  have h2 : shannonEntropy (Q.hist.seqDist q) - shannonEntropy (Q.hist.seqDist p) ≤
      Q.toHistory.condInfo p q := by
    rw [Q.hist.seqDist_eq_sum, Q.hist.seqDist_eq_sum, ← Finset.sum_range_add_sum_Ico _ hpq,
      add_sub_cancel_left]
    exact Finset.sum_le_sum fun k _ => Q.hist.condEntropy_seqJoint_le_recJoint Q.init Q.u k
  have := bath.kT_pos
  nlinarith

end QuantumCutRecord

end Record

/-! ## Which term cannot be removed when the joint law is free -/

section Counterexample

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

theorem pushDist_id' (p : ProbDist β) : pushDist (fun b => b) p = p := by
  ext y
  rw [pushDist_prob, Finset.filter_eq']
  simp

/-- The law of a label together with a copy of it. -/
def copyJoint (p : ProbDist β) : ProbDist (β × β) := pushDist (fun b => (b, b)) p

theorem fstDist_copyJoint (p : ProbDist β) : fstDist (copyJoint p) = p := by
  unfold fstDist copyJoint; rw [pushDist_pushDist]; exact pushDist_id' p

theorem sndDist_copyJoint (p : ProbDist β) : sndDist (copyJoint p) = p := by
  unfold sndDist copyJoint; rw [pushDist_pushDist]; exact pushDist_id' p

theorem shannonEntropy_copyJoint (p : ProbDist β) : shannonEntropy (copyJoint p) = shannonEntropy p :=
  shannonEntropy_push_of_injective (fun _ _ h => (Prod.mk.inj h).1) p

/-- A record that holds a copy of every label before it arrives: at every step the joint law of
(record, label) is `copyJoint p`, and absorbing the label writes the label. Each step is done by
the second-law process that exports exactly `k_B T (H(initial) − H(final))`. -/
def copyRecord (bath : ThermalBath) (p : ProbDist β) (slot : β) : CorrRecordHistory bath β β where
  joint _ := copyJoint p
  absorb _ x := x.2
  slot := slot
  proc _ := tightProcess bath (copyJoint p) (p.prod (ProbDist.pointMass slot))
  initial_eq _ := rfl
  final_eq _ := by rw [fstDist_copyJoint]; rfl
  rec_succ _ := by
    rw [fstDist_copyJoint]
    unfold copyJoint; rw [pushDist_pushDist]; exact (pushDist_id' p).symm

theorem copyRecord_heat (bath : ThermalBath) (p : ProbDist β) (slot : β) :
    (copyRecord bath p slot).heat 0 1 = 0 := by
  simp only [CorrRecordHistory.heat, Nat.Ico_zero_eq_range, Finset.range_one,
    Finset.sum_singleton, copyRecord, tightProcess]
  rw [shannonEntropy_copyJoint, shannonEntropy_prod_pointMass, sub_self, mul_zero]

theorem copyRecord_record (bath : ThermalBath) (p : ProbDist β) (slot : β) (k : ℕ) :
    (copyRecord bath p slot).record k = p := fstDist_copyJoint p

/-- The history that pinches onto the same blocks at every step, with no unitary. -/
def QuantumHistory.repeated (ρ₀ : DensityMatrix ι) (blk : ι → β) : QuantumHistory ι β where
  ρ₀ := ρ₀
  U _ := 1
  unitary _ := by simp
  blk _ := blk

theorem QuantumHistory.repeated_pre_mat (ρ₀ : DensityMatrix ι) (blk : ι → β) (k : ℕ) :
    ((QuantumHistory.repeated ρ₀ blk).pre k).mat = ((QuantumHistory.repeated ρ₀ blk).state k).mat := by
  change unitaryConj 1 _ = _
  simp [unitaryConj]

/-- **THEOREM**. Repeating one pinching leaves its block distribution as it was at the start. -/
theorem QuantumHistory.repeated_blockDist (ρ₀ : DensityMatrix ι) (blk : ι → β) (k : ℕ) :
    blockDist blk ((QuantumHistory.repeated ρ₀ blk).pre k) = blockDist blk ρ₀ := by
  have hpre : ∀ k, blockDist blk ((QuantumHistory.repeated ρ₀ blk).pre k) =
      blockDist blk ((QuantumHistory.repeated ρ₀ blk).state k) := fun k => by
    ext b; simp only [blockDist_prob, QuantumHistory.repeated_pre_mat]
  induction k with
  | zero => rw [hpre]; rfl
  | succ k ih =>
    rw [hpre, QuantumHistory.state_succ]
    change blockDist blk (pinchDensity blk _) = _
    rw [blockDist_pinch, ih]

/-- **THEOREM** (the mutual-information term cannot be dropped when the joint law is free). For
every state `ρ₀` with an entry between two different blocks of `blk`, there is a quantum history
whose labels are those of a `CorrRecordHistory` (`CorrRecordedQuantumHistory`) with
`heat + k_B T ΔH(record) < k_B T ΔS_vN` over the first step; its mutual-information term is
positive. The record holds a copy of each label before it arrives. -/
theorem mutualInfo_term_needed (bath : ThermalBath) (ρ₀ : DensityMatrix ι) (blk : ι → β)
    (hcoh : ∃ i j : ι, blk i ≠ blk j ∧ ρ₀.mat i j ≠ 0) :
    ∃ Q : CorrRecordedQuantumHistory bath ι β β,
      Q.record.heat 0 1 + bath.kT * (shannonEntropy (Q.record.record 1) -
          shannonEntropy (Q.record.record 0)) <
        bath.kT * (vonNeumannEntropy (Q.hist.state 1) - vonNeumannEntropy (Q.hist.state 0)) ∧
      0 < Q.record.sharedInfo 0 1 := by
  obtain ⟨i, j, hij, hne⟩ := hcoh
  let Q : CorrRecordedQuantumHistory bath ι β β :=
    { hist := QuantumHistory.repeated ρ₀ blk
      record := copyRecord bath (blockDist blk ρ₀) (blk i)
      label_eq := fun k => by
        change sndDist (copyJoint _) = _
        rw [sndDist_copyJoint]
        exact (QuantumHistory.repeated_blockDist ρ₀ blk k).symm }
  have hS : vonNeumannEntropy (Q.hist.state 0) < vonNeumannEntropy (Q.hist.state 1) := by
    rw [QuantumHistory.state_succ, ← QuantumHistory.entropy_pre]
    refine (vonNeumann_pinch_gt_iff _ _).2 ⟨i, j, hij, ?_⟩
    rw [QuantumHistory.repeated_pre_mat]
    exact hne
  have hheat : Q.record.heat 0 1 = 0 := copyRecord_heat bath _ _
  have hrec : ∀ k, Q.record.record k = blockDist blk ρ₀ := copyRecord_record bath _ _
  have hk := bath.kT_pos
  refine ⟨Q, ?_, ?_⟩
  · rw [hheat, hrec, hrec, sub_self, mul_zero, add_zero]
    exact mul_pos hk (sub_pos.2 hS)
  · have h := Q.quantum_clausius_corr (Nat.zero_le 1)
    rw [hheat, hrec, hrec, sub_self, sub_zero] at h
    by_contra hle'
    have hle := not_lt.1 hle'
    have : 0 < vonNeumannEntropy (Q.hist.state 1) - vonNeumannEntropy (Q.hist.state 0) -
        Q.record.sharedInfo 0 1 := by linarith
    have := mul_pos hk this
    linarith

/-- The amplitude `1/√2`. -/
def halfAmp : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem halfAmp_mul_star : halfAmp * star halfAmp = 1 / 2 := by
  unfold halfAmp
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

/-- The qubit state `|+⟩⟨+|`: every entry `1/2`. -/
def coherentPair : DensityMatrix Bool where
  mat := Matrix.vecMulVec (fun _ => halfAmp) (star fun _ => halfAmp)
  posSemidef := Matrix.posSemidef_vecMulVec_self_star _
  trace_eq_one := by
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply, halfAmp_mul_star,
      Fintype.univ_bool]
    norm_num

theorem coherentPair_mat (i j : Bool) : coherentPair.mat i j = 1 / 2 := by
  simp only [coherentPair, Matrix.vecMulVec_apply, Pi.star_apply, halfAmp_mul_star]

/-- **THEOREM** (the qubit case). For `|+⟩` pinched in the basis `{|0⟩, |1⟩}`, a record that holds
a copy of the label has `heat + k_B T ΔH(record) < k_B T ΔS_vN`. -/
theorem mutualInfo_term_needed_qubit (bath : ThermalBath) :
    ∃ Q : CorrRecordedQuantumHistory bath Bool Bool Bool,
      Q.record.heat 0 1 + bath.kT * (shannonEntropy (Q.record.record 1) -
          shannonEntropy (Q.record.record 0)) <
        bath.kT * (vonNeumannEntropy (Q.hist.state 1) - vonNeumannEntropy (Q.hist.state 0)) ∧
      0 < Q.record.sharedInfo 0 1 :=
  mutualInfo_term_needed bath coherentPair id
    ⟨false, true, Bool.false_ne_true, by rw [coherentPair_mat]; norm_num⟩

end Counterexample

end

end Unification.RegistrationCore

/-! ## The quantum step, in the form the horizon cut consumes -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson MeasurementAsErasure

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι} {C : CrossSection H}

/-- **NAMED HYPOTHESIS: the horizon record is a quantum cut's memory.** For every null generator
`k`, the record of the pencil of `k` (`HorizonCut.pencil`) is the memory of a finite cut that
registers the outcomes of a quantum history on `ℂ^V` (`QuantumCutRecord`), from the start of that
history (`start_zero`). -/
structure QuantumHorizonCut (Hc : HorizonCut L C) (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The quantum cut whose memory is the record of the pencil of `k`. -/
  quantum : (k : Fin d → ℝ) →
    QuantumCutRecord (Hc.pencil k).bath V (Hc.pencil k).β (Hc.pencil k).R
  start_zero : ∀ k, IsNull k → (Hc.pencil k).p = 0
  realises : ∀ k, IsNull k → (Hc.pencil k).hist.toCorrRecordHistory = (quantum k).toHistory

namespace QuantumHorizonCut

variable {Hc : HorizonCut L C} {V : Type*} [Fintype V] [DecidableEq V]
  (Qh : QuantumHorizonCut Hc V)

/-- The von Neumann entropy produced by the quantum history of the pencil of `k` over the pencil. -/
noncomputable def entropyProduced (k : Fin d → ℝ) : ℝ :=
  vonNeumannEntropy ((Qh.quantum k).hist.state (Hc.pencil k).q) -
    vonNeumannEntropy (Qh.quantum k).hist.ρ₀

/-- **THEOREM** (the quantum step). On every null generator, the von Neumann entropy produced by the
pencil's quantum history is at most `ln 2 ×` the bits the crossing matter loses. -/
theorem entropy_le_bits {k : Fin d → ℝ} (hk : IsNull k) :
    Qh.entropyProduced k ≤ Real.log 2 * L.bits k := by
  have h1 := (Qh.quantum k).entropy_le_condInfo (Hc.pencil k).q
  have h2 : (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q =
      (Qh.quantum k).toHistory.condInfo 0 (Hc.pencil k).q := by
    have := congrArg (fun G => CorrRecordHistory.condInfo G 0 (Hc.pencil k).q) (Qh.realises k hk)
    rw [Qh.start_zero k hk]
    exact this
  rw [← h2, Hc.labels_are_lost k hk] at h1
  exact h1

/-- **THEOREM** (the horizon's heat bounded by the quantum entropy produced). Saturated at the start
of the pencil of a null `k`, the record exports at least `k_B T (ΔS_vN − ln 2 · σ δA)`. This is
`HorizonCut.heat_ge` with `entropy_le_bits`. -/
theorem heat_ge {k : Fin d → ℝ} (hk : IsNull k) (hs : Hc.SaturatedStart k) :
    (Hc.pencil k).bath.kT * (Qh.entropyProduced k - Real.log 2 * (C.σ * H.deltaA k)) ≤
      Hc.heat k := by
  have h1 := Hc.heat_ge hk hs
  have h2 := Qh.entropy_le_bits hk
  have := (Hc.pencil k).bath.kT_pos
  nlinarith

/-- **THEOREM** (the balance bounds the quantum entropy by the area). If the balance holds, the von
Neumann entropy produced by the quantum history of every null pencil is at most `ln 2 · σ δA`. -/
theorem entropy_le_area (hB : RegistrationBalance L C) {k : Fin d → ℝ} (hk : IsNull k) :
    Qh.entropyProduced k ≤ Real.log 2 * (C.σ * H.deltaA k) := by
  have h := Qh.entropy_le_bits hk
  rwa [hB k hk, C.gained_eq hk] at h

end QuantumHorizonCut

/-- **THEOREM** (Einstein's equation bounds the quantum entropy of what crosses). Over a connected
region (`SpacetimeHorizonField`), with matter and geometry counts at every point under the
hypotheses of `balance_iff_einstein` (reversible emitters, one `σ`), and every horizon record a
quantum cut's memory: if Einstein's equation holds with some `Λ` and coupling
`2π / (ħ σ ln 2)`, then at every point and on every null generator the von Neumann entropy produced
by the pencil's quantum history is at most `ln 2 · σ δA`. -/
theorem entropy_le_area_of_einstein {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x)) {V : Type*} [Fintype V] [DecidableEq V]
    (Qh : ∀ x, QuantumHorizonCut (Hc x) V)
    (hE : ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) :
    ∀ x k, IsNull k → (Qh x).entropyProduced k ≤ Real.log 2 * (σ * (F.horizon x).deltaA k) := by
  intro x k hk
  have hB := (balance_iff_einstein hd F L C hσ hCσ hR).2 hE x
  have h := (Qh x).entropy_le_area hB hk
  rwa [hCσ x] at h

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.sum_pushDist_mul
#print axioms Unification.RegistrationCore.condEntropy_le_push
#print axioms Unification.RegistrationCore.shannonEntropy_strong_subadditivity
#print axioms Unification.RegistrationCore.pushDist_prod_map_snd
#print axioms Unification.RegistrationCore.QuantumHistory.fstDist_recJoint
#print axioms Unification.RegistrationCore.QuantumHistory.sndDist_recJoint
#print axioms Unification.RegistrationCore.QuantumHistory.recLaw_succ
#print axioms Unification.RegistrationCore.QuantumHistory.condEntropy_seqJoint_le_recJoint
#print axioms Unification.RegistrationCore.QuantumCutRecord.entropy_le_condInfo
#print axioms Unification.RegistrationCore.QuantumCutRecord.quantum_clausius
#print axioms Unification.RegistrationCore.QuantumCutRecord.quantum_clausius_sub_capacity
#print axioms Unification.RegistrationCore.QuantumCutRecord.quantum_clausius_of_full
#print axioms Unification.RegistrationCore.QuantumCutRecord.heat_ge_outcomes
#print axioms Unification.RegistrationCore.QuantumHistory.repeated_blockDist
#print axioms Unification.RegistrationCore.mutualInfo_term_needed
#print axioms Unification.RegistrationCore.mutualInfo_term_needed_qubit
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonCut.entropy_le_bits
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonCut.heat_ge
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonCut.entropy_le_area
#print axioms Unification.RegistrationCore.HorizonPencil.entropy_le_area_of_einstein
