import Unification.RegistrationHeat.Law
import Unification.RegistrationCoreCuts
import Unification.MeasurementAsErasure
import Unification.MixingEntropy

/-!
# The heat of a collapse: thermodynamics of registration in a finite cut

Two finite models of one thing: a registration is a collapse, and a collapse is where heat is paid.

**Classical cut** (`TimeFromReversibleWhole.FiniteCut`, counted by `RegistrationCore.cutCount`).
At step `k` with realised observation `o`, the update `m ↦ C.u m o` sends the compatible memory
states `A` to `A.image (C.u · o)`. Start from the uniform distribution on `A` (the memory holds
the states apart and has no preference among them) and let the step be carried out by any
thermodynamic process (`Landauer.ThermodynamicProcess`, whose one physical field is the second
law) from that distribution to its image under the update.

* `collapse_heat_ge` (**Landauer per tick**): every such process exports at least
  `k_B T ln 2 × stepMergedBitsAt`, the bits the update merges.
* `collapse_free_iff`: some such process exports zero heat exactly when the update is injective on
  `A`: nothing is merged.
* `cut_step_heat_ge`: at every step there is a realised observation at which every implementing
  process pays at least `k_B T ln 2 ×` the advance of the cut's count.
* `collapseEntropy_eq_zero_iff`, `cut_no_tick_iff_no_entropy`: a step removes no entropy from the
  memory exactly when it merges nothing; the count does not advance exactly when no realised
  branch removes entropy. Zero ticks ⇔ zero entropy produced.
* `cut_tick_iff_heat`: the count advances at a step exactly when some realised branch of the step
  cannot be implemented without exporting heat. With `tick_iff_collapse`: tick ⇔ collapse ⇔ heat.

**Quantum history** (`QuantumHistory`). At each step a density matrix is conjugated by a unitary
`U k` and then pinched onto blocks `blk k` (`MeasurementAsErasure.pinchDensity`: the cut keeps the
block-diagonal part). `entropyCount` is the von Neumann entropy produced since the start, in bits;
it is a `TickCount` because pinching never lowers the entropy and unitaries preserve it
(`MeasurementAsErasure.vonNeumann_pinch_ge`, `vonNeumann_unitaryConj`).

* `quantum_tick_iff_collapse`: the count advances at step `k` exactly when the state before the
  pinching has a nonzero entry between two different blocks: coherence that the cut identifies
  away.
* `quantum_change_without_time`: with one block at every step (no measurement) the state is
  conjugated by `U k` at every step and the count is zero throughout.
* `quantumHeat`: the reversible ledger `heat = T k_B × (entropy produced)`;
  `quantumHeat_eq` gives that formula and `quantum_heat_pos_iff` says heat is exported at step `k`
  exactly when there was coherence across blocks.

**WHOLE.** The pinching is the partial trace of one unitary system–pointer interaction
(`MeasurementAsErasure.partialTraceRight_measurementDilation`), which leaves the joint entropy
unchanged (`MeasurementAsErasure.countermodel_unitary_no_cut`). The entropy produced here is
produced in the shadow; nothing is lost from the whole.

**The ledger here is the reversible one.** `quantumHeat` takes the Clausius relation with
equality. The inequality is proved in `RegistrationHeat/QuantumBound.lean`: a pinching produces at
most the label's information, `S(P ρ) − S(ρ) ≤ H(p)` (`vonNeumann_pinch_sub_le`), and when the
labels enter a record of finite capacity the second law makes every implementation export at least
this ledger's heat once the record is full (`RecordedQuantumHistory.quantum_heat_law`). The
oscillator form, from which the blocks come, is `RegistrationHeat/Oscillator.lean`.
-/

namespace Unification.RegistrationCore

open Landauer Finset

/-! ## Entropy of a pushforward -/

section Push

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']

/-- The distribution of `f ω` when `ω` has distribution `p`. -/
noncomputable def pushDist (f : Ω → Ω') (p : ProbDist Ω) : ProbDist Ω' where
  prob y := ∑ x ∈ univ.filter (fun x => f x = y), p.prob x
  nonneg y := sum_nonneg fun x _ => p.nonneg x
  sum_eq_one := by rw [Finset.sum_fiberwise univ f p.prob, p.sum_eq_one]

/-- **THEOREM**. A distribution supported on a nonempty finset `B` has entropy at most
`log |B|`. -/
theorem shannonEntropy_le_log_card_of_support {Ω : Type*} [Fintype Ω] (q : ProbDist Ω)
    (B : Finset Ω) (hB : B.Nonempty) (hsupp : ∀ x ∉ B, q.prob x = 0) :
    shannonEntropy q ≤ Real.log (B.card : ℝ) := by
  have hn : (0 : ℝ) < B.card := Nat.cast_pos.2 hB.card_pos
  have hS : shannonEntropy q = ∑ x ∈ B, Real.negMulLog (q.prob x) := by
    unfold shannonEntropy
    refine (Finset.sum_subset (subset_univ B) fun x _ hx => ?_).symm
    rw [hsupp x hx, Real.negMulLog_zero]
  have hsum : ∑ x ∈ B, q.prob x = 1 := by
    rw [← q.sum_eq_one]
    exact Finset.sum_subset (subset_univ B) fun x _ hx => hsupp x hx
  have hJ := MixtureKraft.negMulLog_finset_sum_ge B (w := fun _ => (B.card : ℝ)⁻¹)
    (x := q.prob) (fun _ _ => inv_nonneg.2 hn.le)
    (by rw [sum_const, nsmul_eq_mul]; field_simp) (fun x _ => q.nonneg x)
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one, Real.negMulLog, Real.log_inv,
    ← hS] at hJ
  have : (B.card : ℝ)⁻¹ * shannonEntropy q ≤ (B.card : ℝ)⁻¹ * Real.log (B.card : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left this (inv_pos.2 hn)

theorem pushDist_uniformOn_prob [DecidableEq Ω] (f : Ω → Ω') (A : Finset Ω) (hA : A.Nonempty)
    (y : Ω') :
    (pushDist f (ProbDist.uniformOn A hA)).prob y =
      ((A.filter fun x => f x = y).card : ℝ) * (A.card : ℝ)⁻¹ := by
  simp only [pushDist, ProbDist.uniformOn]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  have : univ.filter (fun x => f x = y) ∩ A = A.filter (fun x => f x = y) := by
    ext x; simp [and_comm]
  rw [this]

/-- **THEOREM** (a merge cannot raise entropy above the image). The image of the uniform
distribution on `A` has entropy at most `log |f A|`. -/
theorem shannonEntropy_push_uniformOn_le [DecidableEq Ω] (f : Ω → Ω') (A : Finset Ω)
    (hA : A.Nonempty) :
    shannonEntropy (pushDist f (ProbDist.uniformOn A hA)) ≤ Real.log ((A.image f).card : ℝ) := by
  refine shannonEntropy_le_log_card_of_support _ _ (hA.image f) fun y hy => ?_
  rw [pushDist_uniformOn_prob]
  have : A.filter (fun x => f x = y) = ∅ := by
    ext x
    simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx hfx
    exact hy (Finset.mem_image.2 ⟨x, hx, hfx⟩)
  simp [this]

/-- **THEOREM**. If `f` is injective on `A`, the image of the uniform distribution on `A` is the
uniform distribution on `f A`, and the entropy is unchanged. -/
theorem shannonEntropy_push_uniformOn_of_injOn [DecidableEq Ω] (f : Ω → Ω') (A : Finset Ω)
    (hA : A.Nonempty) (hinj : Set.InjOn f (A : Set Ω)) :
    shannonEntropy (pushDist f (ProbDist.uniformOn A hA)) = Real.log (A.card : ℝ) := by
  have hcard : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have heq : pushDist f (ProbDist.uniformOn A hA) = ProbDist.uniformOn (A.image f) (hA.image f) := by
    ext y
    rw [pushDist_uniformOn_prob]
    simp only [ProbDist.uniformOn, hcard]
    split_ifs with hy
    · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hy
      have : A.filter (fun x => f x = f x₀) = {x₀} := by
        ext x
        simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hx, h⟩ => hinj hx hx₀ h, by rintro rfl; exact ⟨hx₀, rfl⟩⟩
      simp [this]
    · have : A.filter (fun x => f x = y) = ∅ := by
        ext x
        simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hfx
        exact hy (Finset.mem_image.2 ⟨x, hx, hfx⟩)
      simp [this]
  rw [heq, shannonEntropy_uniformOn, hcard]

end Push

/-! ## Landauer per tick in a finite cut -/

section Cut

open TimeFromReversibleWhole

variable {Omega O M : Type*} [Fintype M] [DecidableEq M]

/-- A thermodynamic process carries out step `k` of the cut on the branch `o`: it takes the
uniform distribution on the compatible memory states to its image under the update. -/
def Implements {bath : ThermalBath} (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (k : ℕ) (o : O) (proc : ThermodynamicProcess (Ω := M) bath) : Prop :=
  ∃ hA : (compatibleMem W C m₀ k o).Nonempty,
    proc.initial = ProbDist.uniformOn _ hA ∧ proc.final = pushDist (fun m => C.u m o) proc.initial

theorem postUpdateMem_eq (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ)
    (o : O) : postUpdateMem W C m₀ k o = (compatibleMem W C m₀ k o).image (fun m => C.u m o) := by
  unfold postUpdateMem; congr; exact Subsingleton.elim _ _

/-- **THEOREM** (Landauer per tick). Every process that carries out step `k` on branch `o`
exports at least `k_B T ln 2` per bit the update merges. -/
theorem collapse_heat_ge {bath : ThermalBath} (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) (proc : ThermodynamicProcess (Ω := M) bath)
    (himp : Implements W C m₀ k o proc) :
    bath.kT * Real.log 2 * stepMergedBitsAt W C m₀ k o ≤ proc.heat := by
  obtain ⟨hA, hinit, hfinal⟩ := himp
  have h1 := heat_ge_of_second_law proc
  rw [hfinal, hinit, shannonEntropy_uniformOn] at h1
  have h2 := shannonEntropy_push_uniformOn_le (fun m => C.u m o) _ hA
  rw [← postUpdateMem_eq] at h2
  have hpost : (0 : ℝ) < (postUpdateMem W C m₀ k o).card := by
    rw [postUpdateMem_eq]; exact Nat.cast_pos.2 (hA.image _).card_pos
  have hpre : (0 : ℝ) < (compatibleMem W C m₀ k o).card := Nat.cast_pos.2 hA.card_pos
  have hbits : Real.log 2 * stepMergedBitsAt W C m₀ k o =
      Real.log ((compatibleMem W C m₀ k o).card : ℝ) -
        Real.log ((postUpdateMem W C m₀ k o).card : ℝ) := by
    unfold stepMergedBitsAt Real.logb
    field_simp [(Real.log_pos one_lt_two).ne']
  calc bath.kT * Real.log 2 * stepMergedBitsAt W C m₀ k o
      = bath.kT * (Real.log ((compatibleMem W C m₀ k o).card : ℝ) -
          Real.log ((postUpdateMem W C m₀ k o).card : ℝ)) := by rw [mul_assoc, hbits]
    _ ≤ bath.kT * (Real.log ((compatibleMem W C m₀ k o).card : ℝ) -
          shannonEntropy (pushDist (fun m => C.u m o) (ProbDist.uniformOn _ hA))) :=
        mul_le_mul_of_nonneg_left (by linarith) bath.kT_pos.le
    _ ≤ proc.heat := h1

/-- **THEOREM** (a reversible step is free, and only a reversible step). On a branch with
compatible memory states, some process carries out the step with zero heat exactly when the
update is injective on those states: nothing is merged. -/
theorem collapse_free_iff (bath : ThermalBath) (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) (o : O) (hA : (compatibleMem W C m₀ k o).Nonempty) :
    (∃ proc : ThermodynamicProcess (Ω := M) bath, Implements W C m₀ k o proc ∧ proc.heat = 0) ↔
      Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M) := by
  constructor
  · rintro ⟨proc, himp, h0⟩
    have h := collapse_heat_ge W C m₀ k o proc himp
    rw [h0] at h
    have hb := stepMergedBitsAt_nonneg W C m₀ k o
    have hc := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
    have : stepMergedBitsAt W C m₀ k o = 0 := by
      by_contra hne
      have := mul_pos hc (lt_of_le_of_ne hb (Ne.symm hne))
      linarith
    exact (stepMergedBitsAt_eq_zero_iff_injOn W C m₀ k o).1 this
  · intro hinj
    set U := ProbDist.uniformOn _ hA
    have hS := shannonEntropy_push_uniformOn_of_injOn (fun m => C.u m o) _ hA hinj
    refine ⟨⟨U, pushDist (fun m => C.u m o) U, 0, ?_⟩, ⟨hA, rfl, rfl⟩, rfl⟩
    refine second_law_of_heat_ge_entropy_drop _ _ ?_
    rw [hS, shannonEntropy_uniformOn, sub_self, mul_zero]

/-- **THEOREM** (Landauer per tick of the count). At every step there is a realised observation
at which every process carrying out the step exports at least `k_B T ln 2 ×` the advance of the
cut's count. -/
theorem cut_step_heat_ge [Nonempty Omega] (bath : ThermalBath) (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) (k : ℕ) :
    ∃ o ∈ realizedObs W C k, ∀ proc : ThermodynamicProcess (Ω := M) bath,
      Implements W C m₀ k o proc →
        bath.kT * Real.log 2 * (cutCount W C m₀).elapsed k (k + 1) ≤ proc.heat := by
  obtain ⟨o, ho, heq⟩ := exists_realizedObs_eq_stepMergedBits W C m₀ k
  have hel : (cutCount W C m₀).elapsed k (k + 1) = stepMergedBits W C m₀ k := by
    simp [TickCount.elapsed, cutCount, updateCutTime_succ]
  refine ⟨o, ho, fun proc himp => ?_⟩
  rw [hel, ← heq]
  exact collapse_heat_ge W C m₀ k o proc himp

/-- **THEOREM** (tick ⇔ heat). The cut's count advances at step `k` exactly when some realised
branch of the step cannot be carried out without exporting heat. -/
theorem cut_tick_iff_heat (bath : ThermalBath) (W : ForwardWhole Omega) (C : FiniteCut Omega O M)
    (m₀ : M) (k : ℕ) :
    0 < (cutCount W C m₀).elapsed k (k + 1) ↔
      ∃ o ∈ realizedObs W C k, ∀ proc : ThermodynamicProcess (Ω := M) bath,
        Implements W C m₀ k o proc → 0 < proc.heat := by
  rw [tick_iff_collapse]
  constructor
  · rintro ⟨o, ho, hnot⟩
    refine ⟨o, ho, fun proc himp => ?_⟩
    have h := collapse_heat_ge W C m₀ k o proc himp
    have hb : 0 < stepMergedBitsAt W C m₀ k o :=
      lt_of_le_of_ne (stepMergedBitsAt_nonneg W C m₀ k o)
        (fun h0 => hnot ((stepMergedBitsAt_eq_zero_iff_injOn W C m₀ k o).1 h0.symm))
    have := mul_pos (mul_pos bath.kT_pos (Real.log_pos one_lt_two)) hb
    linarith
  · rintro ⟨o, ho, hpay⟩
    refine ⟨o, ho, fun hinj => ?_⟩
    obtain ⟨proc, himp, h0⟩ := (collapse_free_iff bath W C m₀ k o
      (compatibleMem_nonempty_of_mem_realizedObs W C m₀ k ho)).2 hinj
    exact (hpay proc himp).ne' h0

/-- The entropy a step removes from the cut's memory on branch `o`, starting from the uniform
distribution on the compatible states. -/
noncomputable def collapseEntropy (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (k : ℕ) (o : O) (hA : (compatibleMem W C m₀ k o).Nonempty) : ℝ :=
  shannonEntropy (ProbDist.uniformOn _ hA) -
    shannonEntropy (pushDist (fun m => C.u m o) (ProbDist.uniformOn _ hA))

/-- **THEOREM**. A step removes no entropy on branch `o` exactly when its update is injective on
the compatible states. -/
theorem collapseEntropy_eq_zero_iff (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (k : ℕ) (o : O) (hA : (compatibleMem W C m₀ k o).Nonempty) :
    collapseEntropy W C m₀ k o hA = 0 ↔
      Set.InjOn (fun m => C.u m o) (compatibleMem W C m₀ k o : Set M) := by
  unfold collapseEntropy
  constructor
  · intro h0
    rw [shannonEntropy_uniformOn] at h0
    have h2 := shannonEntropy_push_uniformOn_le (fun m => C.u m o) _ hA
    have hpre : (0 : ℝ) < (compatibleMem W C m₀ k o).card := Nat.cast_pos.2 hA.card_pos
    have hle : ((compatibleMem W C m₀ k o).card : ℝ) ≤
        (((compatibleMem W C m₀ k o).image (fun m => C.u m o)).card : ℝ) :=
      (Real.log_le_log_iff hpre (Nat.cast_pos.2 (hA.image _).card_pos)).1 (by linarith)
    have hcard := le_antisymm (Finset.card_image_le) (by exact_mod_cast hle)
    exact Finset.injOn_of_card_image_eq hcard
  · intro hinj
    rw [shannonEntropy_push_uniformOn_of_injOn _ _ hA hinj, shannonEntropy_uniformOn, sub_self]

/-- **THEOREM** (zero ticks ⇔ zero entropy produced). The cut's count does not advance at step `k`
exactly when the step removes no entropy from the memory on any realised branch. -/
theorem cut_no_tick_iff_no_entropy (W : ForwardWhole Omega) (C : FiniteCut Omega O M) (m₀ : M)
    (k : ℕ) :
    (cutCount W C m₀).elapsed k (k + 1) = 0 ↔
      ∀ (o : O) (ho : o ∈ realizedObs W C k),
        collapseEntropy W C m₀ k o (compatibleMem_nonempty_of_mem_realizedObs W C m₀ k ho) = 0 := by
  have hel : (cutCount W C m₀).elapsed k (k + 1) = stepMergedBits W C m₀ k := by
    simp [TickCount.elapsed, cutCount, updateCutTime_succ]
  rw [hel, stepMergedBits_eq_zero_iff]
  exact forall_congr' fun o => ⟨fun h ho => (collapseEntropy_eq_zero_iff W C m₀ k o _).2 (h ho),
    fun h ho => (collapseEntropy_eq_zero_iff W C m₀ k o _).1 (h ho)⟩

/-- The cut's Landauer ledger: heat `k_B T ln 2` per bit merged, at the bath's temperature.
`cut_step_heat_ge` shows every implementation of each step pays at least this. -/
noncomputable def cutHeat (bath : ThermalBath) {ħ : ℝ} (hħ : 0 < ħ) (W : ForwardWhole Omega)
    (C : FiniteCut Omega O M) (m₀ : M) : RegistrationHeat ℕ :=
  RegistrationHeat.ofCount (cutCount W C m₀) bath.hk bath.hT hħ

end Cut

/-! ## A quantum history: unitaries and pinchings -/

section Quantum

open MeasurementAsErasure Matrix

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]

/-- A finite quantum history: at step `k` the state is conjugated by the unitary `U k`, and the
cut then keeps its block-diagonal part for the blocks `blk k`. -/
structure QuantumHistory (ι β : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The initial state. -/
  ρ₀ : DensityMatrix ι
  /-- The reversible part of each step. -/
  U : ℕ → Matrix ι ι ℂ
  unitary : ∀ k, (U k)ᴴ * U k = 1
  /-- The blocks the cut distinguishes at each step. -/
  blk : ℕ → ι → β

namespace QuantumHistory

variable (H : QuantumHistory ι β)

/-- The state after `t` steps. -/
def state : ℕ → DensityMatrix ι
  | 0 => H.ρ₀
  | k + 1 => pinchDensity (H.blk k) (unitaryConjDensity (H.unitary k) (state k))

/-- The state at step `k` after the unitary, before the pinching. -/
def pre (k : ℕ) : DensityMatrix ι := unitaryConjDensity (H.unitary k) (H.state k)

theorem state_succ (k : ℕ) : H.state (k + 1) = pinchDensity (H.blk k) (H.pre k) := rfl

theorem entropy_pre (k : ℕ) : vonNeumannEntropy (H.pre k) = vonNeumannEntropy (H.state k) :=
  vonNeumann_unitaryConj (H.unitary k) _

theorem entropy_succ_ge (k : ℕ) :
    vonNeumannEntropy (H.state k) ≤ vonNeumannEntropy (H.state (k + 1)) := by
  rw [state_succ, ← entropy_pre]; exact vonNeumann_pinch_ge _ _

/-- The quantum history's count: von Neumann entropy produced since the start, in bits. -/
noncomputable def entropyCount : TickCount ℕ where
  count t := (vonNeumannEntropy (H.state t) - vonNeumannEntropy H.ρ₀) / Real.log 2
  mono := monotone_nat_of_le_succ fun k =>
    div_le_div_of_nonneg_right (by linarith [H.entropy_succ_ge k]) (Real.log_pos one_lt_two).le

theorem entropyCount_elapsed (p q : ℕ) :
    H.entropyCount.elapsed p q =
      (vonNeumannEntropy (H.state q) - vonNeumannEntropy (H.state p)) / Real.log 2 := by
  simp only [TickCount.elapsed, entropyCount]; ring

theorem entropyCount_step (k : ℕ) :
    H.entropyCount.elapsed k (k + 1) =
      (vonNeumannEntropy (pinchDensity (H.blk k) (H.pre k)) - vonNeumannEntropy (H.pre k)) /
        Real.log 2 := by
  rw [entropyCount_elapsed, state_succ, entropy_pre]

/-- **THEOREM** (a quantum tick is a collapse). The count advances at step `k` exactly when the
state before the pinching has a nonzero entry between two different blocks. -/
theorem quantum_tick_iff_collapse (k : ℕ) :
    0 < H.entropyCount.elapsed k (k + 1) ↔
      ∃ i j : ι, H.blk k i ≠ H.blk k j ∧ (H.pre k).mat i j ≠ 0 := by
  rw [entropyCount_step, div_pos_iff_of_pos_right (Real.log_pos one_lt_two), sub_pos]
  exact vonNeumann_pinch_gt_iff _ _

/-- **THEOREM**. The count does not advance at step `k` exactly when the state before the
pinching is already block-diagonal: the pinching leaves it as it is. -/
theorem quantum_no_tick_iff (k : ℕ) :
    H.entropyCount.elapsed k (k + 1) = 0 ↔ IsBlockDiagonal (H.blk k) (H.pre k).mat := by
  rw [entropyCount_step, div_eq_zero_iff, or_iff_left (Real.log_pos one_lt_two).ne', sub_eq_zero]
  exact vonNeumann_pinch_eq_iff _ _

/-- **THEOREM** (quantum change without time). If every step distinguishes only one block, every
step conjugates the state by its unitary and the count is zero throughout. -/
theorem quantum_change_without_time (hone : ∀ k i j, H.blk k i = H.blk k j) :
    (∀ k, (H.state (k + 1)).mat = H.U k * (H.state k).mat * (H.U k)ᴴ) ∧
      ∀ t, H.entropyCount.count t = 0 := by
  have hpinch : ∀ k, (H.state (k + 1)).mat = (H.pre k).mat := fun k => by
    rw [state_succ, pinchDensity_mat]
    exact (pinch_eq_self_iff _ _).2 fun i j h => absurd (hone k i j) h
  refine ⟨fun k => hpinch k, fun t => ?_⟩
  have hS : ∀ t, vonNeumannEntropy (H.state t) = vonNeumannEntropy H.ρ₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      have : H.state (k + 1) = H.pre k := DensityMatrix.ext (hpinch k)
      rw [this, entropy_pre, ih]
  simp [entropyCount, hS t]

/-- The quantum history's ledger: the entropy produced at the cut is exported at temperature
`T`, `heat = T · k_B ×` (entropy produced, in nats). Reversible by construction. -/
noncomputable def quantumHeat {kB T ħ : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) :
    RegistrationHeat ℕ :=
  RegistrationHeat.ofCount H.entropyCount hk hT hħ

theorem quantumHeat_reversible {kB T ħ : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) :
    (H.quantumHeat hk hT hħ).Reversible :=
  RegistrationHeat.ofCount_reversible _ hk hT hħ

/-- **THEOREM**. The heat of the quantum history between two moments is `T k_B ΔS`, with `ΔS` the
von Neumann entropy produced. -/
theorem quantumHeat_eq {kB T ħ : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) (p q : ℕ) :
    (H.quantumHeat hk hT hħ).heat q - (H.quantumHeat hk hT hħ).heat p =
      T * kB * (vonNeumannEntropy (H.state q) - vonNeumannEntropy (H.state p)) := by
  simp only [quantumHeat, RegistrationHeat.ofCount, entropyCount]
  field_simp [(Real.log_pos one_lt_two).ne']
  ring

/-- **THEOREM**. Heat is exported at step `k` exactly when the state had coherence across the
blocks the cut distinguishes. -/
theorem quantum_heat_pos_iff {kB T ħ : ℝ} (hk : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) (k : ℕ) :
    0 < (H.quantumHeat hk hT hħ).heat (k + 1) - (H.quantumHeat hk hT hħ).heat k ↔
      ∃ i j : ι, H.blk k i ≠ H.blk k j ∧ (H.pre k).mat i j ≠ 0 := by
  rw [RegistrationHeat.heat_pos_iff _ (Nat.le_succ k)]
  exact H.quantum_tick_iff_collapse k

end QuantumHistory

end Quantum

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.shannonEntropy_le_log_card_of_support
#print axioms Unification.RegistrationCore.shannonEntropy_push_uniformOn_le
#print axioms Unification.RegistrationCore.shannonEntropy_push_uniformOn_of_injOn
#print axioms Unification.RegistrationCore.collapse_heat_ge
#print axioms Unification.RegistrationCore.collapse_free_iff
#print axioms Unification.RegistrationCore.cut_step_heat_ge
#print axioms Unification.RegistrationCore.cut_tick_iff_heat
#print axioms Unification.RegistrationCore.collapseEntropy_eq_zero_iff
#print axioms Unification.RegistrationCore.cut_no_tick_iff_no_entropy
#print axioms Unification.RegistrationCore.QuantumHistory.quantum_tick_iff_collapse
#print axioms Unification.RegistrationCore.QuantumHistory.quantum_no_tick_iff
#print axioms Unification.RegistrationCore.QuantumHistory.quantum_change_without_time
#print axioms Unification.RegistrationCore.QuantumHistory.quantumHeat_eq
#print axioms Unification.RegistrationCore.QuantumHistory.quantum_heat_pos_iff
