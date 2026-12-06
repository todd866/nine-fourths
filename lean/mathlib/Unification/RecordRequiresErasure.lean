import Unification.TimeFromReversibleWhole
import Unification.MovingSurfaceArrow
import Unification.WriteResetCycle
import Unification.PhysicalMatMulFloor

/-!
# Recording Requires Erasure

Formalizes cut-and-record erasure accounting:

1. **`record_requires_erasure` (Clean records merge all prior memory states):**
   For a finite cut `C : TimeFromReversibleWhole.FiniteCut Omega O M` whose update produces a
   clean record (`IsCleanRecord C f`: `C.u m o = f o` for all `m : M`, `o : O`) on a nontrivial
   finite memory (`2 ≤ |M|`), every fixed-observation slice `m ↦ C.u m o` is constant, merges all
   `|M|` prior memory states (`log₂ |M| ≥ 1` merged bits per write), admits no left inverse, and
   under any globally reversible joint map `F : (Omega × M) ≃ (Omega × M)` realizing the write at
   `w : Omega`, injects all `|M|` prior memory states into the unread whole `Omega`
   (`TimeFromReversibleWhole.erased_goes_to_whole`). Coupled through `CleanWriteBridge` (or
   directly via `Landauer.ThermodynamicProcess` from uniform prior to `pointMass (f o)`), each
   clean write costs at least `k_B T ln 2 * log₂ |M|` (and at least `k_B T ln 2`) of heat.

2. **`no_native_blank` (A non-constant initial record has no free blank):**
   If the initial memory state of a cut is not independent of the whole — formalized
   combinatorially as a non-constant map `initMem : Omega → M`, and information-theoretically on
   a finite source `S` with full-support distribution `pS` as non-constant `initFin : S → M` —
   then:
   - any preparation map `prep : M → M` sending realized initial states to a fixed blank state
     `blank : M` merges distinct prior states (non-injective, no left inverse) and exports that
     distinction into `Omega` under any globally reversible joint evolution;
   - the initial `(source, memory)` joint distribution has strictly positive mutual information
     `0 < mutualInfo q₀` (it is not a product distribution) and every reset process on `M` alone
     producing `pointMass blank` pays strictly positive Landauer heat
     `0 < k_B T · I ≤ reset.heat` (`WriteResetCycle.reset_costs`);
   - in finite-memory registrar runs (`RecordPrice.FiniteRegistrarRun`) starting with no initial
     blanks (`start = Finset.univ`), no write can precede a reset and `writes ≤ resets` with zero
     capacity slack: blanks are obtained only by prior resets.

3. **`write_free_only_onto_blank` (Free writes require a blank; `R`-record heat floor):**
   `WriteResetCycle`'s zero-heat write on `Src × M` applies to an uncorrelated prior memory state
   `qM : ProbDist M` **if and only if** `qM` is a deterministic blank (`∃ blank, qM = pointMass blank`);
   otherwise every clean write pays at least `k_B T · H(qM) > 0`. Combining this with
   `no_native_blank` shows that any run producing `R` clean records with no initial blanks —
   whether by reset-then-write (`CleanRecordRun`), direct clean overwrite (`DirectCleanRecordRun`),
   simultaneous single-tick cut (`PhysicalMatMulFloor.SimultaneousCutRun`), or a registrar run
   starting full (`RecordPrice.FiniteRegistrarRun` with `start = Finset.univ`) — dissipates at
   least `k_B T ln 2 * R * (bits per record)`.

4. **Instantiation on `MovingSurfaceArrow`'s shift surface:**
   Reusing `MovingSurfaceArrow.shift` and `MovingSurfaceArrow.surfaceRead` directly, a finite
   surface cleanly recording coordinates of `(ℤ → A)` inherits automatic richness
   (`surfaceRead_surjective`), pays at least one Landauer bit-equivalent (`k_B T ln 2`) for every
   new coordinate it records, has no native blank from any substrate coordinate, and has its cut
   clock `TimeFromReversibleWhole.cutTime` bounded above at every step `t` by its total recorded
   bits (`t * log₂ |A|` and `t * log₂ |M|`) and hence by its cumulative Landauer heat.

All statements and docstrings concern cuts and their finite records.
-/

namespace Unification.RecordRequiresErasure

open Finset Filter
open scoped BigOperators

/-! ### Section 1: Clean Records Require Erasure (`record_requires_erasure`) -/

section CleanRecord

variable {Omega O M : Type*} [Fintype M]

/-- A finite cut `C` produces a **clean record** via `f : O → M` if the post-update memory state
depends on the incoming observation alone (`C.u m o = f o` for every prior memory state `m` and
observation `o`). -/
def IsCleanRecord (C : TimeFromReversibleWhole.FiniteCut Omega O M) (f : O → M) : Prop :=
  ∀ (m : M) (o : O), C.u m o = f o

/-- Explicit bridge from the merged-fiber bit count `log₂ |M|` of a clean write at cut `C` to
a `RecordPrice.FiniteRegistrarRun` coupled to `bath`. -/
structure CleanWriteBridge
    (C : TimeFromReversibleWhole.FiniteCut Omega O M)
    (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
    (bath : Landauer.ThermalBath) where
  /-- Registrar run implementing a single clean write for observation `o : O`. -/
  writeRun : O → RecordPrice.FiniteRegistrarRun Cell bath
  /-- Physical bridge: merging all `|M|` prior memory states during a clean write erases at least
  `log₂ |M|` bits of Shannon entropy in the registrar. -/
  mergedFiber_le_erasedBits :
    ∀ o : O, Real.logb 2 (Fintype.card M : ℝ) ≤ (writeRun o).erasedBits

/-- Any finite memory with at least two states holds at least `1` bit (`1 ≤ log₂ |M|`). -/
theorem logb_card_ge_one (hM : 2 ≤ Fintype.card M) :
    1 ≤ Real.logb 2 (Fintype.card M : ℝ) := by
  have h2 : (2 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hM
  calc
    (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
    _ ≤ Real.logb 2 (Fintype.card M : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two two_pos h2

/-- Bit-to-nat identity for the Landauer price of `log₂ |M|` bits:
`k_B T ln 2 * log₂ |M| = k_B T * ln |M|`. -/
theorem landauer_mul_logb_card_eq (bath : Landauer.ThermalBath) :
    bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) =
      bath.kT * Real.log (Fintype.card M : ℝ) := by
  have hlogNe : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold Real.logb
  field_simp [hlogNe]

/-- After any positive number of steps, a clean record cut holds only the readout of the most
recent observation, independent of its initial memory state `m₀`. -/
theorem recordAt_clean_succ (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M) (f : O → M)
    (hClean : IsCleanRecord C f) (m₀ : M) (t : ℕ) (w : Omega) :
    TimeFromReversibleWhole.recordAt W C m₀ (t + 1) w = f (C.obs (W.T^[t] w)) := by
  simp only [TimeFromReversibleWhole.recordAt, TimeFromReversibleWhole.foldHistory,
    TimeFromReversibleWhole.history, Fin.val_last]
  exact hClean _ _

/-- **Combinatorial & whole-export core of `record_requires_erasure`:**
For a clean record (`C.u m o = f o`) on a finite memory with `2 ≤ |M|`:
1. Every fixed-observation slice `fun m => C.u m o` is constant with value `f o`;
2. Its merged fiber over `f o` is the entire memory `Finset.univ` (size `|M|`, bit count
   `log₂ |M| ≥ 1`);
3. Every fixed-observation slice is non-injective and admits no left inverse `M → M`;
4. Under any globally reversible joint map `F : (Omega × M) ≃ (Omega × M)` whose memory
   component implements the clean write at `w : Omega` (`∀ m, (F (w, m)).2 = f (C.obs w)`),
   all `|M|` prior memory states inject into `Omega` via `m ↦ (F (w, m)).1`. -/
theorem clean_record_slice_merges_all [DecidableEq M]
    (C : TimeFromReversibleWhole.FiniteCut Omega O M) (f : O → M)
    (hClean : IsCleanRecord C f) (hM : 2 ≤ Fintype.card M) :
    (∀ o : O,
      (∀ m : M, C.u m o = f o) ∧
      Finset.univ.filter (fun m : M => C.u m o = f o) = Finset.univ ∧
      (Finset.univ.filter (fun m : M => C.u m o = f o)).card = Fintype.card M ∧
      1 ≤ Real.logb 2 (Fintype.card M : ℝ) ∧
      ¬ Function.Injective (fun m : M => C.u m o) ∧
      ¬ ∃ inv : M → M, Function.LeftInverse inv (fun m : M => C.u m o)) ∧
    (∀ (F : (Omega × M) ≃ (Omega × M)) (w : Omega),
      (∀ m : M, (F (w, m)).2 = f (C.obs w)) →
      Function.Injective (fun m : M => (F (w, m)).1)) := by
  have hlt : 1 < Fintype.card M := by omega
  obtain ⟨m₁, m₂, hmne⟩ := Fintype.one_lt_card_iff.mp hlt
  refine ⟨fun o => ?_, fun F w hFw m a hEq => ?_⟩
  · have hfilt : Finset.univ.filter (fun m : M => C.u m o = f o) = Finset.univ := by
      ext m
      simp [hClean m o]
    have hcard : (Finset.univ.filter (fun m : M => C.u m o = f o)).card = Fintype.card M := by
      rw [hfilt, Finset.card_univ]
    have hNotInj : ¬ Function.Injective (fun m : M => C.u m o) := by
      intro hInj
      exact hmne (hInj ((hClean m₁ o).trans (hClean m₂ o).symm))
    exact ⟨fun m => hClean m o, hfilt, hcard, logb_card_ge_one hM, hNotInj,
      TimeFromReversibleWhole.no_leftInverse_of_not_injective hNotInj⟩
  · by_contra hne
    exact TimeFromReversibleWhole.erased_goes_to_whole F hne ((hFw m).trans (hFw a).symm) hEq

/-- **Direct Second-Law floor for a single clean write (no external bridge):**
Any thermodynamic process on the finite memory `M` taking the uniform prior (`log₂ |M|` bits) to
the deterministic clean-record state `pointMass (f o)` dissipates at least
`k_B T ln 2 * log₂ |M|` (and at least `k_B T ln 2` when `2 ≤ |M|`). -/
theorem clean_record_process_heat_ge [DecidableEq M]
    {bath : Landauer.ThermalBath}
    (C : TimeFromReversibleWhole.FiniteCut Omega O M) (f : O → M)
    (_hClean : IsCleanRecord C f) (hM : 2 ≤ Fintype.card M) (o : O)
    (proc : Landauer.ThermodynamicProcess (Ω := M) bath)
    (hInit : proc.initial = @Landauer.ProbDist.uniform M _ (Fintype.card_pos_iff.mp (by omega)))
    (hFinal : proc.final = Landauer.ProbDist.pointMass (f o)) :
    bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ proc.heat ∧
    bath.kT * Real.log 2 ≤ proc.heat := by
  let _ : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have hSecond := Landauer.heat_ge_of_second_law proc
  rw [hInit, hFinal, Landauer.shannonEntropy_uniform, Landauer.shannonEntropy_pointMass,
    sub_zero] at hSecond
  have hbits : bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ proc.heat := by
    rw [landauer_mul_logb_card_eq]
    exact hSecond
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hge1 : bath.kT * Real.log 2 ≤ bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (logb_card_ge_one hM) hlandPos
  exact ⟨hbits, hge1.trans hbits⟩

/-- **Theorem 1 (`record_requires_erasure`):**
A clean record (`C.u m o = f o` for all `m, o`) on a finite memory `M` with `2 ≤ |M|`:
1. Makes every fixed-observation slice `m ↦ C.u m o` constant, merging all `|M|` prior states
   (erased bit count `log₂ |M| ≥ 1`, non-injective, no left inverse);
2. Under any globally reversible joint map `F : (Omega × M) ≃ (Omega × M)` realizing the clean
   write at `w : Omega`, injects all `|M|` prior memory states into the unread whole `Omega`
   (`erased_goes_to_whole`);
3. Through `CleanWriteBridge`, forces heat per clean write at least `k_B T ln 2 * log₂ |M|`
   (both in `resetHeat` and `totalHeat`, hence at least `k_B T ln 2` per write). -/
theorem record_requires_erasure [DecidableEq M]
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (C : TimeFromReversibleWhole.FiniteCut Omega O M) (f : O → M)
    (hClean : IsCleanRecord C f) (hM : 2 ≤ Fintype.card M)
    (bridge : CleanWriteBridge C Cell bath) :
    (∀ o : O,
      (∀ m : M, C.u m o = f o) ∧
      (Finset.univ.filter (fun m : M => C.u m o = f o)).card = Fintype.card M ∧
      1 ≤ Real.logb 2 (Fintype.card M : ℝ) ∧
      ¬ Function.Injective (fun m : M => C.u m o) ∧
      ¬ ∃ inv : M → M, Function.LeftInverse inv (fun m : M => C.u m o)) ∧
    (∀ (F : (Omega × M) ≃ (Omega × M)) (w : Omega),
      (∀ m : M, (F (w, m)).2 = f (C.obs w)) →
      Function.Injective (fun m : M => (F (w, m)).1)) ∧
    (∀ o : O,
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ (bridge.writeRun o).resetHeat ∧
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ (bridge.writeRun o).totalHeat ∧
      bath.kT * Real.log 2 ≤ (bridge.writeRun o).totalHeat) := by
  have hComb := clean_record_slice_merges_all C f hClean hM
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hge1 : bath.kT * Real.log 2 ≤ bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (logb_card_ge_one hM) hlandPos
  refine ⟨fun o => ?_, hComb.2, fun o => ?_⟩
  · obtain ⟨hconst, _, hcard, hlog, hnotInj, hnoInv⟩ := hComb.1 o
    exact ⟨hconst, hcard, hlog, hnotInj, hnoInv⟩
  · have hL := TimeFromReversibleWhole.landauer_of_merged_bits
      (bridge.writeRun o) (bridge.mergedFiber_le_erasedBits o)
    exact ⟨hL.1, hL.2, hge1.trans hL.2⟩

end CleanRecord

/-! ### Section 2: No Native Blanks (`no_native_blank`) -/

section NoNativeBlank

variable {Omega S M : Type*} [Fintype M]

/-- If a finite source carries a full-support distribution `pS` and an initial record map
`initFin : S → M` is non-constant, then the resulting `(source, memory)` joint distribution
`q₀ = codeReadoutJoint pS initFin` has:
1. a non-point-mass memory marginal `sndMarginal q₀`,
2. strictly positive marginal memory entropy `0 < H(sndMarginal q₀)`,
3. strictly positive mutual information `0 < I(S; M) = H(sndMarginal q₀)`, and
4. genuine statistical dependence (`q₀ ≠ fstMarginal q₀ × sndMarginal q₀`). -/
theorem nonconstant_initial_record_info_pos [Fintype S] [DecidableEq M]
    (pS : Landauer.ProbDist S) (hSupp : ∀ s : S, 0 < pS.prob s)
    (initFin : S → M) (hNonConst : ∃ s₁ s₂ : S, initFin s₁ ≠ initFin s₂) :
    let q₀ := FeedbackBound.codeReadoutJoint pS initFin
    (¬ ∃ b : M, FeedbackBound.sndMarginal q₀ = Landauer.ProbDist.pointMass b) ∧
    0 < Landauer.shannonEntropy (FeedbackBound.sndMarginal q₀) ∧
    0 < FeedbackBound.mutualInfo q₀ ∧
    q₀ ≠ (FeedbackBound.fstMarginal q₀).prod (FeedbackBound.sndMarginal q₀) := by
  dsimp only
  set q₀ := FeedbackBound.codeReadoutJoint pS initFin
  obtain ⟨s₁, s₂, hne⟩ := hNonConst
  have hprob_ge : ∀ s : S, pS.prob s ≤ (FeedbackBound.sndMarginal q₀).prob (initFin s) := by
    intro s
    have h1 := Finset.single_le_sum
      (f := fun w : S => pS.prob w * (Landauer.ProbDist.pointMass (initFin w)).prob (initFin s))
      (fun w _ => mul_nonneg (pS.nonneg w)
        ((Landauer.ProbDist.pointMass (initFin w)).nonneg (initFin s)))
      (Finset.mem_univ s)
    have h2 : pS.prob s * (Landauer.ProbDist.pointMass (initFin s)).prob (initFin s) =
        pS.prob s := by
      simp [Landauer.ProbDist.pointMass]
    rw [h2] at h1
    exact h1
  have hNotPoint : ¬ ∃ b : M, FeedbackBound.sndMarginal q₀ = Landauer.ProbDist.pointMass b := by
    rintro ⟨b, hb⟩
    have hEqb : ∀ s : S, initFin s = b := by
      intro s
      by_contra hsb
      have h0 : (FeedbackBound.sndMarginal q₀).prob (initFin s) = 0 := by
        rw [hb]
        simp [Landauer.ProbDist.pointMass, hsb]
      have hpos : 0 < (FeedbackBound.sndMarginal q₀).prob (initFin s) :=
        lt_of_lt_of_le (hSupp s) (hprob_ge s)
      linarith
    exact hne ((hEqb s₁).trans (hEqb s₂).symm)
  have hEntPos : 0 < Landauer.shannonEntropy (FeedbackBound.sndMarginal q₀) :=
    WriteResetCycle.shannonEntropy_pos_iff.mpr hNotPoint
  have hMIPos : 0 < FeedbackBound.mutualInfo q₀ := by
    rwa [FeedbackBound.mutualInfo_codeReadoutJoint]
  have hDep : q₀ ≠ (FeedbackBound.fstMarginal q₀).prod (FeedbackBound.sndMarginal q₀) := by
    intro hIndep
    have h0 := (FeedbackBound.mutualInfo_eq_zero_iff q₀).mpr hIndep
    linarith
  exact ⟨hNotPoint, hEntPos, hMIPos, hDep⟩

omit [Fintype M] in
/-- **Combinatorial `no_native_blank` (arbitrary `Omega`):**
If the initial memory state `initMem : Omega → M` is non-constant (carries information about
`Omega`), then any preparation map `prep : M → M` producing a fixed blank state `blank : M` on
all realized initial states merges distinct prior states (`¬ Function.Injective prep`, no left
inverse), and any globally reversible joint map `F : (Omega × M) ≃ (Omega × M)` merging those
states into `blank` exports their distinction into `Omega`. -/
theorem no_native_blank_combinatorial (initMem : Omega → M)
    (hNonConst : ∃ w₁ w₂ : Omega, initMem w₁ ≠ initMem w₂) :
    (∀ (prep : M → M) (blank : M),
      (∀ w : Omega, prep (initMem w) = blank) →
      (∃ m₁ m₂ : M, m₁ ≠ m₂ ∧ prep m₁ = blank ∧ prep m₂ = blank) ∧
      ¬ Function.Injective prep ∧
      ¬ ∃ inv : M → M, Function.LeftInverse inv prep) ∧
    (∀ (F : (Omega × M) ≃ (Omega × M)) (blank : M),
      (∀ w : Omega, (F (w, initMem w)).2 = blank) →
      ∃ w₁ w₂ : Omega, initMem w₁ ≠ initMem w₂ ∧
        (F (w₁, initMem w₁)).1 ≠ (F (w₂, initMem w₂)).1) := by
  obtain ⟨w₁, w₂, hne⟩ := hNonConst
  refine ⟨fun prep blank hprep => ?_, fun F blank hF => ?_⟩
  · have hNotInj : ¬ Function.Injective prep := by
      intro hInj
      exact hne (hInj ((hprep w₁).trans (hprep w₂).symm))
    exact ⟨⟨initMem w₁, initMem w₂, hne, hprep w₁, hprep w₂⟩, hNotInj,
      TimeFromReversibleWhole.no_leftInverse_of_not_injective hNotInj⟩
  · exact ⟨w₁, w₂, hne,
      TimeFromReversibleWhole.erased_goes_to_whole F hne ((hF w₁).trans (hF w₂).symm)⟩

/-- **Registrar `no_native_blank` (blanks are obtained only by prior resets):**
When a finite memory `Cell` starts with no native blanks (`start = Finset.univ`, every cell
already occupied):
1. No write can execute first (`SteadyRegistrar.run Finset.univ (Op.write c :: os) = none`);
2. Every valid `RecordPrice.FiniteRegistrarRun` satisfies `writes ≤ resets` (zero capacity slack);
3. Under `UniformCellReset`, total heat is at least `writes * (k_B T ln 2)` even without
   `IsSteadyCycle`. -/
theorem no_native_blank_registrar {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} :
    (∀ (c : Cell) (os : List (SteadyRegistrar.Op Cell)),
      SteadyRegistrar.run (Finset.univ : Finset Cell) (SteadyRegistrar.Op.write c :: os) = none) ∧
    (∀ R : RecordPrice.FiniteRegistrarRun Cell bath,
      R.start = Finset.univ →
      SteadyRegistrar.writes R.ops ≤ SteadyRegistrar.resets R.ops ∧
      (R.UniformCellReset →
        (SteadyRegistrar.writes R.ops : ℝ) * (bath.kT * Real.log 2) ≤ R.totalHeat)) := by
  refine ⟨fun c os => by simp [SteadyRegistrar.run, SteadyRegistrar.step], fun R hFull => ?_⟩
  have hbal := SteadyRegistrar.run_balance R.ops R.start R.final R.valid
  rw [hFull, Finset.card_univ] at hbal
  have hle : R.final.card ≤ Fintype.card Cell := Finset.card_le_univ _
  have hwr : SteadyRegistrar.writes R.ops ≤ SteadyRegistrar.resets R.ops := by omega
  refine ⟨hwr, fun hUnif => ?_⟩
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hcast : (SteadyRegistrar.writes R.ops : ℝ) ≤ (SteadyRegistrar.resets R.ops : ℝ) := by
    exact_mod_cast hwr
  exact (mul_le_mul_of_nonneg_right hcast hlandPos).trans
    (R.totalHeat_ge_resets_mul_landauer hUnif)

/-- **Theorem 2 (`no_native_blank`):**
Combining the combinatorial, information-theoretic/thermodynamic, and registrar layers:
1. If `initMem : Omega → M` is non-constant, producing a fixed blank state `blank : M` forces a
   non-injective merge (no left inverse) and exports the merged distinction to `Omega` under any
   globally reversible joint map;
2. On a finite source `S` with full-support distribution `pS` and non-constant `initFin : S → M`,
   the initial joint state `q₀ = codeReadoutJoint pS initFin` carries strictly positive mutual
   information `0 < I(S; M)` (not independent of `S`), and every reset process on `M` alone
   producing `pointMass blank` incurs strictly positive Landauer heat
   `0 < k_B T · I(S; M) ≤ reset.heat`;
3. On any finite registrar memory `Cell` with no initial blanks (`start = Finset.univ`), no write
   can precede a reset and `writes ≤ resets`. -/
theorem no_native_blank [Fintype S] [DecidableEq M]
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (initMem : Omega → M) (hNonConst : ∃ w₁ w₂ : Omega, initMem w₁ ≠ initMem w₂)
    (pS : Landauer.ProbDist S) (hSupp : ∀ s : S, 0 < pS.prob s)
    (initFin : S → M) (hNonConstFin : ∃ s₁ s₂ : S, initFin s₁ ≠ initFin s₂) :
    let q₀ := FeedbackBound.codeReadoutJoint pS initFin
    (∀ (prep : M → M) (blank : M),
      (∀ w : Omega, prep (initMem w) = blank) →
      ¬ Function.Injective prep ∧
      ¬ ∃ inv : M → M, Function.LeftInverse inv prep) ∧
    (∀ (F : (Omega × M) ≃ (Omega × M)) (blank : M),
      (∀ w : Omega, (F (w, initMem w)).2 = blank) →
      ∃ w₁ w₂ : Omega, initMem w₁ ≠ initMem w₂ ∧
        (F (w₁, initMem w₁)).1 ≠ (F (w₂, initMem w₂)).1) ∧
    (0 < FeedbackBound.mutualInfo q₀ ∧
      q₀ ≠ (FeedbackBound.fstMarginal q₀).prod (FeedbackBound.sndMarginal q₀) ∧
      ∀ (blank : M) (reset : Landauer.ThermodynamicProcess (Ω := M) bath),
        reset.initial = FeedbackBound.sndMarginal q₀ →
        reset.final = Landauer.ProbDist.pointMass blank →
        0 < bath.kT * FeedbackBound.mutualInfo q₀ ∧
        bath.kT * FeedbackBound.mutualInfo q₀ ≤ reset.heat ∧
        0 < reset.heat) ∧
    ((∀ (c : Cell) (os : List (SteadyRegistrar.Op Cell)),
        SteadyRegistrar.run (Finset.univ : Finset Cell)
          (SteadyRegistrar.Op.write c :: os) = none) ∧
      ∀ R : RecordPrice.FiniteRegistrarRun Cell bath,
        R.start = Finset.univ →
        SteadyRegistrar.writes R.ops ≤ SteadyRegistrar.resets R.ops) := by
  dsimp only
  set q₀ := FeedbackBound.codeReadoutJoint pS initFin
  have hComb := no_native_blank_combinatorial initMem hNonConst
  have hInfo := nonconstant_initial_record_info_pos pS hSupp initFin hNonConstFin
  have hReg := no_native_blank_registrar (Cell := Cell) (bath := bath)
  refine ⟨fun prep blank hprep => ⟨(hComb.1 prep blank hprep).2.1, (hComb.1 prep blank hprep).2.2⟩,
    hComb.2, ⟨hInfo.2.2.1, hInfo.2.2.2, fun blank reset hInit hFinal => ?_⟩,
    ⟨hReg.1, fun R hFull => (hReg.2 R hFull).1⟩⟩
  have hCost := (WriteResetCycle.reset_costs reset blank hInit hFinal).2.2.1
  have hMI_eq : FeedbackBound.mutualInfo q₀ =
      Landauer.shannonEntropy (FeedbackBound.sndMarginal q₀) :=
    FeedbackBound.mutualInfo_codeReadoutJoint pS initFin
  have hPos : 0 < bath.kT * FeedbackBound.mutualInfo q₀ := mul_pos bath.kT_pos hInfo.2.2.1
  have hLe : bath.kT * FeedbackBound.mutualInfo q₀ ≤ reset.heat := by
    rw [hMI_eq]
    exact hCost
  exact ⟨hPos, hLe, lt_of_lt_of_le hPos hLe⟩

/-- **Contrast (native blank available):** When `initMem` is already constant at `blank`,
`prep = id` is bijective (no merge) and the constant-record distribution `pointMass blank`
carries zero entropy and zero mutual information. -/
theorem constant_initial_record_zero_cost [Fintype S] [DecidableEq M]
    (pS : Landauer.ProbDist S) (blank : M) :
    Function.Injective (id : M → M) ∧
    FeedbackBound.sndMarginal (FeedbackBound.codeReadoutJoint pS (fun _ => blank)) =
      Landauer.ProbDist.pointMass blank ∧
    FeedbackBound.mutualInfo (FeedbackBound.codeReadoutJoint pS (fun _ => blank)) = 0 := by
  have hsnd :
      FeedbackBound.sndMarginal (FeedbackBound.codeReadoutJoint pS (fun _ => blank)) =
        Landauer.ProbDist.pointMass blank := by
    ext m
    simp [FeedbackBound.sndMarginal, FeedbackBound.codeReadoutJoint,
      FeedbackBound.channelJoint, ← Finset.sum_mul, pS.sum_eq_one]
  refine ⟨Function.injective_id, hsnd, ?_⟩
  rw [FeedbackBound.mutualInfo_codeReadoutJoint, hsnd, Landauer.shannonEntropy_pointMass]

end NoNativeBlank

/-! ### Section 3: Free Write Applies Only Onto a Blank; `R`-Record Heat Floor -/

section WriteFreeOnlyOntoBlank

variable {Src M : Type*} [Fintype Src] [Fintype M] [DecidableEq M]

/-- **Theorem 3a (`write_free_only_onto_blank`):**
For a clean write on `Src × M` taking an uncorrelated `(source, memory)` product distribution
`p.prod qM` to `codeReadoutJoint p read`:
1. Every thermodynamic process implementing the write dissipates at least `k_B T · H(qM)`;
2. A zero-heat (`heat = 0`) write exists **if and only if** `qM` is a deterministic blank
   (`∃ blank : M, qM = ProbDist.pointMass blank`, matching `WriteResetCycle.exists_zero_heat_write`);
3. Whenever `qM` is not a point mass, every such write dissipates strictly positive heat
   `0 < w.heat`. -/
theorem write_free_only_onto_blank (bath : Landauer.ThermalBath)
    (p : Landauer.ProbDist Src) (qM : Landauer.ProbDist M) (read : Src → M) :
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × M) bath,
      w.initial = p.prod qM →
      w.final = FeedbackBound.codeReadoutJoint p read →
      bath.kT * Landauer.shannonEntropy qM ≤ w.heat) ∧
    ((∃ w : Landauer.ThermodynamicProcess (Ω := Src × M) bath,
        w.initial = p.prod qM ∧
        w.final = FeedbackBound.codeReadoutJoint p read ∧
        w.heat = 0) ↔
      ∃ blank : M, qM = Landauer.ProbDist.pointMass blank) ∧
    ((¬ ∃ blank : M, qM = Landauer.ProbDist.pointMass blank) →
      ∀ w : Landauer.ThermodynamicProcess (Ω := Src × M) bath,
        w.initial = p.prod qM →
        w.final = FeedbackBound.codeReadoutJoint p read →
        0 < w.heat) := by
  have hBound : ∀ w : Landauer.ThermodynamicProcess (Ω := Src × M) bath,
      w.initial = p.prod qM →
      w.final = FeedbackBound.codeReadoutJoint p read →
      bath.kT * Landauer.shannonEntropy qM ≤ w.heat := by
    intro w hInit hFinal
    have hSecond := Landauer.heat_ge_of_second_law w
    rw [hInit, hFinal, Landauer.shannonEntropy_prod,
      WriteResetCycle.shannonEntropy_codeReadoutJoint, add_sub_cancel_left] at hSecond
    exact hSecond
  refine ⟨hBound, ⟨?_, ?_⟩, fun hNoBlank w hInit hFinal => ?_⟩
  · rintro ⟨w, hInit, hFinal, hZero⟩
    have hLe : bath.kT * Landauer.shannonEntropy qM ≤ 0 := by
      simpa [hZero] using hBound w hInit hFinal
    have hEntNonneg : 0 ≤ Landauer.shannonEntropy qM := Landauer.shannonEntropy_nonneg qM
    have hEntLe : Landauer.shannonEntropy qM ≤ 0 := by
      nlinarith [bath.kT_pos]
    exact WriteResetCycle.shannonEntropy_eq_zero_iff.mp (le_antisymm hEntLe hEntNonneg)
  · rintro ⟨blank, rfl⟩
    exact WriteResetCycle.exists_zero_heat_write bath p read blank
  · have hEntPos : 0 < Landauer.shannonEntropy qM :=
      WriteResetCycle.shannonEntropy_pos_iff.mpr hNoBlank
    exact lt_of_lt_of_le (mul_pos bath.kT_pos hEntPos) (hBound w hInit hFinal)

/-- A run producing `R` clean records on finite registers of type `M` with no initial blanks,
where each record `k : Fin R` starts in a prior memory state `priorDist k` carrying at least `b`
bits of entropy (`b * ln 2 ≤ H(priorDist k)`), is reset on `M` alone to a blank `blank k`, and is
then written on `Src × M` via a clean readout `readout k`. -/
structure CleanRecordRun (Src M : Type*) [Fintype Src] [Fintype M] [DecidableEq M]
    (bath : Landauer.ThermalBath) (R : ℕ) (b : ℝ) where
  /-- Prior memory distribution before record `k` (no native blank). -/
  priorDist : Fin R → Landauer.ProbDist M
  /-- Each prior memory state carries at least `b` bits of entropy. -/
  prior_entropy_ge : ∀ k : Fin R, b * Real.log 2 ≤ Landauer.shannonEntropy (priorDist k)
  /-- Blank state prepared by resetting register `k`. -/
  blank : Fin R → M
  /-- Reset stroke on `M` alone preparing `blank k` from `priorDist k`. -/
  prepProc : Fin R → Landauer.ThermodynamicProcess (Ω := M) bath
  prep_initial : ∀ k : Fin R, (prepProc k).initial = priorDist k
  prep_final : ∀ k : Fin R, (prepProc k).final = Landauer.ProbDist.pointMass (blank k)
  /-- Source distribution observed at record `k`. -/
  srcDist : Fin R → Landauer.ProbDist Src
  /-- Clean readout written into register `k`. -/
  readout : Fin R → Src → M
  /-- Write stroke on `Src × M` writing `readout k` onto the prepared blank `blank k`. -/
  writeProc : Fin R → Landauer.ThermodynamicProcess (Ω := Src × M) bath
  write_initial : ∀ k : Fin R,
    (writeProc k).initial = (srcDist k).prod (Landauer.ProbDist.pointMass (blank k))
  write_final : ∀ k : Fin R,
    (writeProc k).final = FeedbackBound.codeReadoutJoint (srcDist k) (readout k)

namespace CleanRecordRun

variable {Src M : Type*} [Fintype Src] [Fintype M] [DecidableEq M]
  {bath : Landauer.ThermalBath} {R : ℕ} {b : ℝ}

/-- Total heat dissipated preparing blanks across all `R` records. -/
def prepHeat (run : CleanRecordRun Src M bath R b) : ℝ :=
  ∑ k : Fin R, (run.prepProc k).heat

/-- Total heat dissipated during the `R` write strokes onto prepared blanks. -/
def writeHeat (run : CleanRecordRun Src M bath R b) : ℝ :=
  ∑ k : Fin R, (run.writeProc k).heat

/-- Total heat dissipated across the entire `R`-record run. -/
def totalHeat (run : CleanRecordRun Src M bath R b) : ℝ :=
  run.prepHeat + run.writeHeat

/-- **Theorem 3b (`CleanRecordRun.totalHeat_ge`):**
Over any run producing `R` clean records with no initial blanks (each prior register carrying at
least `b` bits of entropy), preparation heat and total heat are at least
`k_B T ln 2 * R * b`. -/
theorem totalHeat_ge (run : CleanRecordRun Src M bath R b) :
    0 ≤ run.writeHeat ∧
    bath.kT * Real.log 2 * (R : ℝ) * b ≤ run.prepHeat ∧
    bath.kT * Real.log 2 * (R : ℝ) * b ≤ run.totalHeat := by
  have hWrite : 0 ≤ run.writeHeat :=
    Finset.sum_nonneg fun k _ =>
      WriteResetCycle.write_heat_nonneg (run.writeProc k) (run.write_initial k) (run.write_final k)
  have hPrep : bath.kT * Real.log 2 * (R : ℝ) * b ≤ run.prepHeat := by
    unfold prepHeat
    calc
      bath.kT * Real.log 2 * (R : ℝ) * b
          = ∑ _k : Fin R, bath.kT * (b * Real.log 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      _ ≤ ∑ k : Fin R, (run.prepProc k).heat := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hSecond := Landauer.heat_ge_of_second_law (run.prepProc k)
            rw [run.prep_initial k, run.prep_final k, Landauer.shannonEntropy_pointMass,
              sub_zero] at hSecond
            exact (mul_le_mul_of_nonneg_left (run.prior_entropy_ge k) bath.kT_pos.le).trans hSecond
  exact ⟨hWrite, hPrep, by unfold totalHeat; linarith⟩

end CleanRecordRun

/-- A run producing `R` clean records by **direct clean overwrite** on `Src × M` (without a
separate reset stroke), where each prior register distribution `priorDist k` carries at least `b`
bits of entropy (`b * ln 2 ≤ H(priorDist k)`). -/
structure DirectCleanRecordRun (Src M : Type*) [Fintype Src] [Fintype M] [DecidableEq M]
    (bath : Landauer.ThermalBath) (R : ℕ) (b : ℝ) where
  /-- Prior memory distribution overwritten at step `k`. -/
  priorDist : Fin R → Landauer.ProbDist M
  /-- Each prior register carries at least `b` bits of entropy. -/
  prior_entropy_ge : ∀ k : Fin R, b * Real.log 2 ≤ Landauer.shannonEntropy (priorDist k)
  /-- Source distribution observed at step `k`. -/
  srcDist : Fin R → Landauer.ProbDist Src
  /-- Clean readout written at step `k`. -/
  readout : Fin R → Src → M
  /-- Direct clean overwrite process taking `(srcDist k) × (priorDist k)` to `codeReadoutJoint`. -/
  overwriteProc : Fin R → Landauer.ThermodynamicProcess (Ω := Src × M) bath
  overwrite_initial : ∀ k : Fin R, (overwriteProc k).initial = (srcDist k).prod (priorDist k)
  overwrite_final : ∀ k : Fin R,
    (overwriteProc k).final = FeedbackBound.codeReadoutJoint (srcDist k) (readout k)

/-- Total heat over a `DirectCleanRecordRun`. -/
def DirectCleanRecordRun.totalHeat {Src M : Type*} [Fintype Src] [Fintype M] [DecidableEq M]
    {bath : Landauer.ThermalBath} {R : ℕ} {b : ℝ}
    (run : DirectCleanRecordRun Src M bath R b) : ℝ :=
  ∑ k : Fin R, (run.overwriteProc k).heat

/-- Direct clean overwrite pays the exact same `k_B T ln 2 * R * b` Landauer floor, via
`write_free_only_onto_blank`. -/
theorem DirectCleanRecordRun.totalHeat_ge {Src M : Type*} [Fintype Src] [Fintype M] [DecidableEq M]
    {bath : Landauer.ThermalBath} {R : ℕ} {b : ℝ}
    (run : DirectCleanRecordRun Src M bath R b) :
    bath.kT * Real.log 2 * (R : ℝ) * b ≤ run.totalHeat := by
  unfold DirectCleanRecordRun.totalHeat
  calc
    bath.kT * Real.log 2 * (R : ℝ) * b
        = ∑ _k : Fin R, bath.kT * (b * Real.log 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    _ ≤ ∑ k : Fin R, (run.overwriteProc k).heat := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hW := (write_free_only_onto_blank bath (run.srcDist k) (run.priorDist k)
            (run.readout k)).1 (run.overwriteProc k) (run.overwrite_initial k)
            (run.overwrite_final k)
          exact (mul_le_mul_of_nonneg_left (run.prior_entropy_ge k) bath.kT_pos.le).trans hW

/-- **Combining `no_native_blank` with `CleanRecordRun`:**
If every register begins carrying a non-constant initial record `initFin : OldSrc → M` of a
full-support source `pOld`, let `b = I(OldSrc; M) / ln 2` be the bits per record carried before
preparation. Then `0 < b`, total heat over `R` clean records is at least `k_B T ln 2 * R * b`,
and total heat is strictly positive whenever `1 ≤ R`. -/
theorem clean_record_run_of_no_native_blank {OldSrc : Type*} [Fintype OldSrc]
    {bath : Landauer.ThermalBath} {R : ℕ}
    (pOld : Landauer.ProbDist OldSrc) (hSupp : ∀ s : OldSrc, 0 < pOld.prob s)
    (initFin : OldSrc → M) (hNonConst : ∃ s₁ s₂ : OldSrc, initFin s₁ ≠ initFin s₂)
    (run : CleanRecordRun Src M bath R
      (FeedbackBound.mutualInfo (FeedbackBound.codeReadoutJoint pOld initFin) / Real.log 2)) :
    let b := FeedbackBound.mutualInfo (FeedbackBound.codeReadoutJoint pOld initFin) / Real.log 2
    0 < b ∧
    bath.kT * Real.log 2 * (R : ℝ) * b ≤ run.totalHeat ∧
    (1 ≤ R → 0 < run.totalHeat) := by
  dsimp only
  let b := FeedbackBound.mutualInfo (FeedbackBound.codeReadoutJoint pOld initFin) / Real.log 2
  have hInfo := nonconstant_initial_record_info_pos pOld hSupp initFin hNonConst
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hbPos : 0 < b := div_pos hInfo.2.2.1 hlogPos
  have hFloor : bath.kT * Real.log 2 * (R : ℝ) * b ≤ run.totalHeat := run.totalHeat_ge.2.2
  refine ⟨hbPos, hFloor, fun hR => ?_⟩
  have hRPos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hPos : 0 < bath.kT * Real.log 2 * (R : ℝ) * b :=
    mul_pos (mul_pos (mul_pos bath.kT_pos hlogPos) hRPos) hbPos
  exact lt_of_lt_of_le hPos hFloor

/-- **Full-register uniform `CleanRecordRun` (`b = log₂ |M|` bits per record):**
When `2 ≤ |M|` and each prior register carries `log₂ |M|` bits of entropy, total heat over `R`
clean records is at least `k_B T ln 2 * R * log₂ |M|` (and at least `k_B T ln 2 * R`). -/
theorem clean_record_run_uniform_heat_floor {bath : Landauer.ThermalBath} {R : ℕ}
    (hM : 2 ≤ Fintype.card M)
    (run : CleanRecordRun Src M bath R (Real.logb 2 (Fintype.card M : ℝ))) :
    bath.kT * Real.log 2 * (R : ℝ) * Real.logb 2 (Fintype.card M : ℝ) ≤ run.totalHeat ∧
    bath.kT * Real.log 2 * (R : ℝ) ≤ run.totalHeat := by
  have hFloor := run.totalHeat_ge.2.2
  have hNonneg : 0 ≤ bath.kT * Real.log 2 * (R : ℝ) :=
    mul_nonneg (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le (Nat.cast_nonneg R)
  have h1 : bath.kT * Real.log 2 * (R : ℝ) ≤
      bath.kT * Real.log 2 * (R : ℝ) * Real.logb 2 (Fintype.card M : ℝ) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left (logb_card_ge_one hM) hNonneg
  exact ⟨hFloor, h1.trans hFloor⟩

/-- **Link to `PhysicalMatMulFloor.SimultaneousCutRun`:**
Every single-tick simultaneous cut of `R` binary records with no native blanks dissipates at least
`k_B T ln 2 * R * 1` of heat (even with `WriteResetCycle.unwrite_free` allowed afterwards). -/
theorem simultaneousCutRun_no_blank_heat_floor {Mem : Type*} [DecidableEq Mem] [Fintype Mem]
    {bath : Landauer.ThermalBath} {R : ℕ}
    (cut : PhysicalMatMulFloor.SimultaneousCutRun Mem Src bath R) :
    bath.kT * Real.log 2 * (R : ℝ) * 1 ≤ cut.totalHeat := by
  have h := cut.totalHeat_ge_card_mul_landauer
  linarith

/-- **Link to `RecordPrice.FiniteRegistrarRun` with no initial blanks (`start = Finset.univ`):**
Any valid registrar run starting full (`start = Finset.univ`) that produces `R` fresh binary
records under `UniformCellReset` dissipates at least `k_B T ln 2 * R * 1` of heat. -/
theorem registrar_no_initial_blanks_heat_floor {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath} {R : ℕ}
    (run : RecordPrice.FiniteRegistrarRun Cell bath)
    (hFull : run.start = Finset.univ)
    (hWrites : SteadyRegistrar.writes run.ops = R)
    (hUnif : run.UniformCellReset) :
    bath.kT * Real.log 2 * (R : ℝ) * 1 ≤ run.totalHeat := by
  have h := ((no_native_blank_registrar (Cell := Cell) (bath := bath)).2 run hFull).2 hUnif
  rw [hWrites] at h
  linarith

end WriteFreeOnlyOntoBlank

/-! ### Section 4: Instantiation on `MovingSurfaceArrow`'s Bilateral-Shift Surface -/

section MovingSurfaceLink

variable {A M : Type*}

/-- The reversible whole `(ℤ → A)` driven by `MovingSurfaceArrow.shift A` (reused directly). -/
def movingSurfaceWhole (A : Type*) : TimeFromReversibleWhole.ReversibleWhole (ℤ → A) where
  T := MovingSurfaceArrow.shift A

/-- A finite moving-surface cut reading coordinate `0` of `(ℤ → A)` and writing a clean record
`f : A → M` into finite surface memory `M`. -/
def movingSurfaceCut (A M : Type*) [Fintype M] (f : A → M) :
    TimeFromReversibleWhole.FiniteCut (ℤ → A) A M where
  obs ω := ω 0
  u _ a := f a

/-- `movingSurfaceCut A M f` is a clean record cut for `f`. -/
theorem movingSurfaceCut_isCleanRecord [Fintype M] (f : A → M) :
    IsCleanRecord (movingSurfaceCut A M f) f :=
  fun _ _ => rfl

/-- Along `movingSurfaceWhole A`, the length-`t` observation history of `movingSurfaceCut` is
identically `MovingSurfaceArrow.surfaceRead A t`. -/
theorem movingSurfaceCut_history_eq_surfaceRead [Fintype M] (f : A → M) (t : ℕ) (ω : ℤ → A) :
    TimeFromReversibleWhole.history (movingSurfaceWhole A) (movingSurfaceCut A M f) t ω =
      MovingSurfaceArrow.surfaceRead A t ω := by
  ext i
  change ((MovingSurfaceArrow.shift A)^[i.val] ω) 0 = ω (i.val : ℤ)
  have hpow : ((MovingSurfaceArrow.shift A)^[i.val] ω) 0 =
      (((MovingSurfaceArrow.shift A) ^ i.val) ω) 0 := by
    rw [Equiv.Perm.coe_pow]
  rw [hpow, MovingSurfaceArrow.shift_iterate_apply A i.val ω 0, zero_add]

/-- Every length-`t` history is realized by `movingSurfaceCut` via
`MovingSurfaceArrow.surfaceRead_surjective`. -/
theorem movingSurfaceCut_realizedHistories_univ [Nonempty A] [Fintype M] (f : A → M) (t : ℕ) :
    TimeFromReversibleWhole.realizedHistories (movingSurfaceWhole A) (movingSurfaceCut A M f) t =
      Set.univ := by
  ext h
  simp only [TimeFromReversibleWhole.realizedHistories, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨ω, hω⟩ := MovingSurfaceArrow.surfaceRead_surjective A t h
  exact ⟨ω, (movingSurfaceCut_history_eq_surfaceRead f t ω).trans hω⟩

/-- The realized history count of `movingSurfaceCut` at step `t` is exactly `|A|^t`. -/
theorem movingSurfaceCut_histCount [Fintype A] [Nonempty A] [Fintype M] (f : A → M) (t : ℕ) :
    TimeFromReversibleWhole.histCount (movingSurfaceWhole A) (movingSurfaceCut A M f) t =
      (Fintype.card A) ^ t := by
  unfold TimeFromReversibleWhole.histCount
  rw [movingSurfaceCut_realizedHistories_univ f t]
  simp [Fintype.card_fin]

/-- Automatic richness of `movingSurfaceCut` whenever `2 ≤ |A|`, directly from
`MovingSurfaceArrow.surfaceRead_surjective`. -/
theorem movingSurfaceCut_richHistory [Fintype A] [Fintype M]
    (hA : 2 ≤ Fintype.card A) (f : A → M) :
    TimeFromReversibleWhole.RichHistory (movingSurfaceWhole A) (movingSurfaceCut A M f) := by
  let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  refine ⟨TimeFromReversibleWhole.finiteStepHistories_of_fintype _ _, fun N => ⟨N + 1, ?_⟩⟩
  rw [movingSurfaceCut_histCount f (N + 1)]
  have h2pow : 2 ^ (N + 1) ≤ (Fintype.card A) ^ (N + 1) := Nat.pow_le_pow_left hA (N + 1)
  have hlt : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self
  exact lt_of_lt_of_le hlt h2pow

/-- Exact formula for `TimeFromReversibleWhole.cutTime` on the moving surface:
`cutTime t = max 0 (t * log₂ |A| - log₂ |M|)`. -/
theorem movingSurfaceCut_cutTime_eq [Fintype A] [Fintype M]
    (hA : 2 ≤ Fintype.card A) (f : A → M) (t : ℕ) :
    TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) t =
      max 0 ((t : ℝ) * Real.logb 2 (Fintype.card A : ℝ) -
        Real.logb 2 (Fintype.card M : ℝ)) := by
  let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  unfold TimeFromReversibleWhole.cutTime TimeFromReversibleWhole.mergedBitsLower
  rw [movingSurfaceCut_histCount f t, Nat.cast_pow, Real.logb_pow]

/-- **Clock bounded above by total recorded bits:**
At every step `t`, the moving surface's clock `TimeFromReversibleWhole.cutTime` is bounded above
by the total coordinate bits `t * log₂ |A|` read by the surface; and whenever `|A| ≤ |M|` (for
instance whenever the coordinate encoding `f : A → M` is injective), it is also bounded above by
the total clean-record bits `t * log₂ |M|` written into the surface memory. -/
theorem movingSurface_cutTime_le_recordedBits [Fintype A] [Fintype M]
    (hA : 2 ≤ Fintype.card A) (hM : 2 ≤ Fintype.card M) (f : A → M) (t : ℕ) :
    TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) t ≤
      (t : ℝ) * Real.logb 2 (Fintype.card A : ℝ) ∧
    (Fintype.card A ≤ Fintype.card M →
      TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) t ≤
        (t : ℝ) * Real.logb 2 (Fintype.card M : ℝ)) := by
  have hlogA : 0 ≤ Real.logb 2 (Fintype.card A : ℝ) := by
    have h1 := logb_card_ge_one hA
    linarith
  have hlogM : 0 ≤ Real.logb 2 (Fintype.card M : ℝ) := by
    have h1 := logb_card_ge_one hM
    linarith
  have htA : 0 ≤ (t : ℝ) * Real.logb 2 (Fintype.card A : ℝ) :=
    mul_nonneg (Nat.cast_nonneg t) hlogA
  have hleA : TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) t ≤
      (t : ℝ) * Real.logb 2 (Fintype.card A : ℝ) := by
    rw [movingSurfaceCut_cutTime_eq hA f t]
    exact max_le htA (by linarith)
  refine ⟨hleA, fun hAM => ?_⟩
  have hApos : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast (show 0 < Fintype.card A by omega)
  have hAM_R : (Fintype.card A : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hAM
  have hlogAM : Real.logb 2 (Fintype.card A : ℝ) ≤ Real.logb 2 (Fintype.card M : ℝ) :=
    Real.logb_le_logb_of_le one_lt_two hApos hAM_R
  exact hleA.trans (mul_le_mul_of_nonneg_left hlogAM (Nat.cast_nonneg t))

/-- Reading any substrate coordinate `k₀ : ℤ` through an injective map `f : A → M` on a nontrivial
alphabet (`2 ≤ |A|`) yields a non-constant initial memory map on `(ℤ → A)`. -/
theorem movingSurface_initMem_nonconstant [Fintype A]
    (hA : 2 ≤ Fintype.card A) {f : A → M} (hf : Function.Injective f) (k₀ : ℤ) :
    ∃ ω₁ ω₂ : ℤ → A, f (ω₁ k₀) ≠ f (ω₂ k₀) := by
  obtain ⟨a₁, a₂, hne⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card A by omega)
  exact ⟨fun _ => a₁, fun _ => a₂, fun h => hne (hf h)⟩

/-- **Theorem 4 (`movingSurface_record_requires_erasure`):**
Instantiates Theorems (1)–(3) for `MovingSurfaceArrow`'s surface reading `MovingSurfaceArrow.shift`
on `(ℤ → A)` through a faithful coordinate encoding `f : A → M` (`Function.Injective f`) with
`2 ≤ |A|`:
1. **Per-coordinate erasure and Landauer price (Theorem 1):** Every new coordinate `a : A` cleanly
   recorded onto `M` merges all `|M|` prior surface states (`log₂ |M| ≥ 1` bit), exports all `|M|`
   prior states to `(ℤ → A)` under any globally reversible joint map realizing the write, and
   costs at least one Landauer bit-equivalent (`k_B T ln 2 ≤ k_B T ln 2 * log₂ |M| ≤ heat`).
2. **No native blank on the surface (Theorem 2):** Reading any substrate coordinate `k₀ : ℤ` as
   initial surface state is non-constant on `(ℤ → A)` (and on `A` under any full-support `pA`),
   so preparing a fixed blank `blank : M` requires a non-injective merge (no left inverse) and
   strictly positive Landauer heat `0 < reset.heat`.
3. **Free write only onto blank & `R`-coordinate heat floor (Theorem 3):** Writing a coordinate
   is free (`heat = 0`) iff the register is blank (`pointMass blank`); over `R` new coordinates
   with no initial blanks (`surfRun`), total heat satisfies
   `k_B T ln 2 * R ≤ k_B T ln 2 * R * log₂ |M| ≤ surfRun.totalHeat`.
4. **Surface clock bounded by total recorded bits and heat:** Automatic richness holds via
   `MovingSurfaceArrow.surfaceRead_surjective`, and at step `R`:
   - `cutTime R ≤ R * log₂ |A|` (total recorded coordinate bits),
   - `cutTime R ≤ R * log₂ |M|` (total recorded memory bits), and
   - `k_B T ln 2 * cutTime R ≤ surfRun.totalHeat`. -/
theorem movingSurface_record_requires_erasure [Fintype A] [Fintype M] [DecidableEq M]
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (hA : 2 ≤ Fintype.card A) {f : A → M} (hf : Function.Injective f)
    (bridge : CleanWriteBridge (movingSurfaceCut A M f) Cell bath)
    (k₀ : ℤ) (pA : Landauer.ProbDist A) (hSupp : ∀ a : A, 0 < pA.prob a)
    {R : ℕ} (surfRun : CleanRecordRun A M bath R (Real.logb 2 (Fintype.card M : ℝ))) :
    (∀ a : A,
      (Finset.univ.filter (fun m : M => (movingSurfaceCut A M f).u m a = f a)).card =
        Fintype.card M ∧
      1 ≤ Real.logb 2 (Fintype.card M : ℝ) ∧
      ¬ Function.Injective (fun m : M => (movingSurfaceCut A M f).u m a) ∧
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ (bridge.writeRun a).totalHeat ∧
      bath.kT * Real.log 2 ≤ (bridge.writeRun a).totalHeat) ∧
    (∀ (F : ((ℤ → A) × M) ≃ ((ℤ → A) × M)) (ω : ℤ → A),
      (∀ m : M, (F (ω, m)).2 = f ((movingSurfaceCut A M f).obs ω)) →
      Function.Injective (fun m : M => (F (ω, m)).1)) ∧
    ((∀ (prep : M → M) (blank : M),
        (∀ ω : ℤ → A, prep (f (ω k₀)) = blank) →
        ¬ Function.Injective prep ∧
        ¬ ∃ inv : M → M, Function.LeftInverse inv prep) ∧
      (∀ (blank : M) (reset : Landauer.ThermodynamicProcess (Ω := M) bath),
        reset.initial = FeedbackBound.sndMarginal (FeedbackBound.codeReadoutJoint pA f) →
        reset.final = Landauer.ProbDist.pointMass blank →
        0 < reset.heat)) ∧
    ((∀ qM : Landauer.ProbDist M,
        (∃ w : Landauer.ThermodynamicProcess (Ω := A × M) bath,
          w.initial = pA.prod qM ∧
          w.final = FeedbackBound.codeReadoutJoint pA f ∧
          w.heat = 0) ↔
        ∃ blank : M, qM = Landauer.ProbDist.pointMass blank) ∧
      bath.kT * Real.log 2 * (R : ℝ) * Real.logb 2 (Fintype.card M : ℝ) ≤ surfRun.totalHeat ∧
      bath.kT * Real.log 2 * (R : ℝ) ≤ surfRun.totalHeat) ∧
    (TimeFromReversibleWhole.RichHistory (movingSurfaceWhole A) (movingSurfaceCut A M f) ∧
      TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) R ≤
        (R : ℝ) * Real.logb 2 (Fintype.card A : ℝ) ∧
      TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) R ≤
        (R : ℝ) * Real.logb 2 (Fintype.card M : ℝ) ∧
      bath.kT * Real.log 2 *
        TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) R ≤
        surfRun.totalHeat) := by
  have hAM : Fintype.card A ≤ Fintype.card M := Fintype.card_le_of_injective f hf
  have hM : 2 ≤ Fintype.card M := le_trans hA hAM
  have hRec := record_requires_erasure (movingSurfaceCut A M f) f
    (movingSurfaceCut_isCleanRecord f) hM bridge
  have hNonConstW : ∃ ω₁ ω₂ : ℤ → A, f (ω₁ k₀) ≠ f (ω₂ k₀) :=
    movingSurface_initMem_nonconstant hA hf k₀
  have hNonConstA : ∃ a₁ a₂ : A, f a₁ ≠ f a₂ := by
    obtain ⟨a₁, a₂, hne⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card A by omega)
    exact ⟨a₁, a₂, fun h => hne (hf h)⟩
  have hBlank := no_native_blank (Cell := Cell) (bath := bath)
    (fun ω : ℤ → A => f (ω k₀)) hNonConstW pA hSupp f hNonConstA
  have hRun := clean_record_run_uniform_heat_floor hM surfRun
  have hClk := movingSurface_cutTime_le_recordedBits hA hM f R
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hClkHeat :
      bath.kT * Real.log 2 *
        TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) R ≤
        surfRun.totalHeat := by
    calc
      bath.kT * Real.log 2 *
          TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A M f) R
          ≤ bath.kT * Real.log 2 * ((R : ℝ) * Real.logb 2 (Fintype.card M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hClk.2 hAM) hlandPos
      _ = bath.kT * Real.log 2 * (R : ℝ) * Real.logb 2 (Fintype.card M : ℝ) := by ring
      _ ≤ surfRun.totalHeat := hRun.1
  refine ⟨fun a => ?_, hRec.2.1, ⟨hBlank.1, fun blank reset hInit hFinal =>
      (hBlank.2.2.1.2.2 blank reset hInit hFinal).2.2⟩,
    ⟨fun qM => (write_free_only_onto_blank bath pA qM f).2.1, hRun.1, hRun.2⟩,
    ⟨movingSurfaceCut_richHistory hA f, hClk.1, hClk.2 hAM, hClkHeat⟩⟩
  obtain ⟨_, hcard, hlog, hnotInj, _⟩ := hRec.1 a
  obtain ⟨_, htot, hbit⟩ := hRec.2.2 a
  exact ⟨hcard, hlog, hnotInj, htot, hbit⟩

/-- Canonical specialization of `movingSurface_record_requires_erasure` where the surface memory
stores the read coordinate directly (`M = A`, `f = id`). -/
theorem movingSurface_identity_record_requires_erasure [Fintype A] [DecidableEq A]
    {Cell : Type*} [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (hA : 2 ≤ Fintype.card A)
    (bridge : CleanWriteBridge (movingSurfaceCut A A id) Cell bath)
    (k₀ : ℤ) (pA : Landauer.ProbDist A) (hSupp : ∀ a : A, 0 < pA.prob a)
    {R : ℕ} (surfRun : CleanRecordRun A A bath R (Real.logb 2 (Fintype.card A : ℝ))) :
    (∀ a : A, bath.kT * Real.log 2 ≤ (bridge.writeRun a).totalHeat) ∧
    (∀ (prep : A → A) (blank : A),
      (∀ ω : ℤ → A, prep (ω k₀) = blank) → ¬ Function.Injective prep) ∧
    bath.kT * Real.log 2 * (R : ℝ) ≤ surfRun.totalHeat ∧
    TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A A id) R ≤
      (R : ℝ) * Real.logb 2 (Fintype.card A : ℝ) ∧
    bath.kT * Real.log 2 *
      TimeFromReversibleWhole.cutTime (movingSurfaceWhole A) (movingSurfaceCut A A id) R ≤
      surfRun.totalHeat := by
  have h := movingSurface_record_requires_erasure hA Function.injective_id bridge k₀ pA hSupp
    surfRun
  exact ⟨fun a => (h.1 a).2.2.2.2,
    fun prep blank hprep => (h.2.2.1.1 prep blank hprep).1,
    h.2.2.2.1.2.2,
    h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2⟩

end MovingSurfaceLink

end Unification.RecordRequiresErasure

-- Audit coverage for every theorem in Unification.RecordRequiresErasure
#print axioms Unification.RecordRequiresErasure.logb_card_ge_one
#print axioms Unification.RecordRequiresErasure.landauer_mul_logb_card_eq
#print axioms Unification.RecordRequiresErasure.recordAt_clean_succ
#print axioms Unification.RecordRequiresErasure.clean_record_slice_merges_all
#print axioms Unification.RecordRequiresErasure.clean_record_process_heat_ge
#print axioms Unification.RecordRequiresErasure.record_requires_erasure
#print axioms Unification.RecordRequiresErasure.nonconstant_initial_record_info_pos
#print axioms Unification.RecordRequiresErasure.no_native_blank_combinatorial
#print axioms Unification.RecordRequiresErasure.no_native_blank_registrar
#print axioms Unification.RecordRequiresErasure.no_native_blank
#print axioms Unification.RecordRequiresErasure.constant_initial_record_zero_cost
#print axioms Unification.RecordRequiresErasure.write_free_only_onto_blank
#print axioms Unification.RecordRequiresErasure.CleanRecordRun.totalHeat_ge
#print axioms Unification.RecordRequiresErasure.DirectCleanRecordRun.totalHeat_ge
#print axioms Unification.RecordRequiresErasure.clean_record_run_of_no_native_blank
#print axioms Unification.RecordRequiresErasure.clean_record_run_uniform_heat_floor
#print axioms Unification.RecordRequiresErasure.simultaneousCutRun_no_blank_heat_floor
#print axioms Unification.RecordRequiresErasure.registrar_no_initial_blanks_heat_floor
#print axioms Unification.RecordRequiresErasure.movingSurfaceCut_isCleanRecord
#print axioms Unification.RecordRequiresErasure.movingSurfaceCut_history_eq_surfaceRead
#print axioms Unification.RecordRequiresErasure.movingSurfaceCut_realizedHistories_univ
#print axioms Unification.RecordRequiresErasure.movingSurfaceCut_histCount
#print axioms Unification.RecordRequiresErasure.movingSurfaceCut_richHistory
#print axioms Unification.RecordRequiresErasure.movingSurfaceCut_cutTime_eq
#print axioms Unification.RecordRequiresErasure.movingSurface_cutTime_le_recordedBits
#print axioms Unification.RecordRequiresErasure.movingSurface_initMem_nonconstant
#print axioms Unification.RecordRequiresErasure.movingSurface_record_requires_erasure
#print axioms Unification.RecordRequiresErasure.movingSurface_identity_record_requires_erasure
