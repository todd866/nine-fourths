import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.AlignmentArrow
import Unification.StosszahlFromErasure

/-!
# Codes from Collisions: Chemical Registers, Template Replication, Error Threshold, and Phase Alignment

This module extends the spine (`TimeFromReversibleWhole`, `RecordRequiresErasure`,
`StosszahlFromErasure`, `AlignmentArrow`) into chemistry and the origin of life.
It formalizes three core claims in a finite chemical/molecular register:
1. **Codes form from collisions:** dimensional collapse (`|M| < |Omega|`) at a finite cut of a
   reversible reaction-network microdynamics forces collisions; the collision classes (fibers of
   the cut) **are** the code.
2. **Recording / template replication requires erasure:** copying a code word into a full
   register (no native blank) erases its prior content at Landauer cost `≥ k_B T ln 2 * log₂ |M|`
   (for a uniform full register accepting every word) and `≥ k_B T ln 2 * H_bits(p)` on average
   for word distribution `p`.
3. **The cut's clock is its merge count, coupled to error thresholds and oscillator alignment:**
   the error threshold for noisy length-`L` copying is a pure Second-Law / information ledger
   inequality (`L * H₂(e) ≤ log₂ σ`, compared quantitatively with Eigen's classical dynamical
   hypothesis `σ (1 - e)^L ≥ 1`), and phase-attracting autocatalytic cycles (`K > 0`,
   `AlignmentArrow`) export phase-volume contraction whose rate bounds below the code's copy
   heat rate when the cycles synchronise.

## Main results

1. **Part 1 — Molecular/chemical register & code formation from collisions:**
   - `ChemicalRegister Omega M` packages a reversible reaction-network microdynamics
     `micro : Omega ≃ Omega` (`TimeFromReversibleWhole.ReversibleWhole Omega`) observed through a
     finite cut `obs : Omega → M` into a finite code alphabet `M`, lifting directly to
     `TimeFromReversibleWhole.FiniteCut Omega M M` (which is a clean-record cut in the sense of
     `RecordRequiresErasure.IsCleanRecord`).
   - `collisionKernel obs := Setoid.ker obs`, `collisionClass obs m`, `codeImage obs`, and
     `codePartition obs` define the code as the partition of `Omega` into collision classes.
   - `collisionClass_card_gt_one_iff`: every class with `> 1` element is a genuine collision.
   - `forced_collision_of_collapse`: dimensional collapse `|M| < |Omega|` forces a collision
     (pigeonhole), forces a nontrivial class of size `> 1`, forces a quantitative fiber lower
     bound `log₂ |Omega| - log₂ |M| > 0` (`TimeFromReversibleWhole.exists_merged_fiber_logb_ge`),
     and yields positive Landauer compression heat (`TimeFromReversibleWhole.landauer_per_merge_process`).
   - `codePartition_isPartition`, `same_codeClass_iff_collisionKernel`, and
     `codeWordCount_eq_card_image`: the collision classes form a partition of `Omega`, the code
     is **exact**ly the kernel of `obs` (`Quotient (collisionKernel obs) ≃ {m // m ∈ codeImage obs}`),
     and the number of code words is `|codeImage obs|`.
   - `chemicalCut_clock_and_export`: ties the register to `TimeFromReversibleWhole.cutTime`
     (merge-count clock) and `TimeFromReversibleWhole.erased_goes_to_whole`.

2. **Part 2 — Template replication into a full register:**
   - `codeReadoutJoint_id_eq_copyDist`: faithful template copying (`read = id`) produces
     `Landauer.ProbDist.copyDist`.
   - `copy_into_full_register_heat_ge_log_card`: copying a code word into a full uniform register
     (no native blank, accepting every word in `M`) costs `≥ k_B T ln 2 * log₂ |M|` per copy (both
     for direct overwrite on `M × M`, reset-then-copy `CleanRecordRun`, and `CleanWriteBridge`).
   - `copy_into_full_register_heat_ge_entropy`: with a full register holding word distribution `p`,
     average heat per copy is `≥ k_B T ln 2 * StosszahlFromErasure.entropyBits p`, strictly
     positive whenever `p` is not a point mass. Instantiated on `codeWordDist obs pOmega`
     (the code-word distribution pushed forward from microstates through the collision cut).

3. **Part 3 — Error threshold as a ledger statement (Eigen-type information inequality):**
   - `binEntropyBits e := MovingSurfaceArrow.binEntropy e / Real.log 2` (`H₂(e)` in bits).
   - `errorPatternDist`, `noisyCopyDist`, and `bscJoint`: exact binary symmetric copier on length-`L`
     words (`Fin L → Bool`) with independent per-symbol error `e ∈ [0, 1]`:
     * `entropyBits (noisyCopyDist w e) = L * H₂(e)` (exact noise entropy per copy),
     * `(noisyCopyDist w e).prob w = (1 - e) ^ L` (exact master retention probability),
     * `mutualInfoBits (bscJoint uniform e) = L * (1 - H₂(e))` (BSC channel capacity).
   - `ledger_error_threshold` (pure information + Second Law, zero dynamical assumptions):
     restoring the noisy offspring distribution `noisyCopyDist w e` to the sharp master class
     `pointMass w` dissipates at least `k_B T ln 2 * (L * H₂(e))`; hence whenever the available
     erasure / selection budget per copy is at most `log₂ σ` bits (`≤ k_B T ln σ`),
     `L * H₂(e) ≤ log₂ σ`.
   - Exact comparison with classical Eigen (1971): `err_div_log_two_le_neg_logb_one_sub` and
     `neg_logb_one_sub_le_binEntropyBits` prove `e / ln 2 ≤ -log₂(1 - e) ≤ H₂(e)` on `(0, 1/2]`.
     `EigenQuasispeciesHypothesis` names the classical dynamical steady-state survival hypothesis
     `1 ≤ σ * (1 - e)^L` explicitly, deriving `L * (-log₂(1 - e)) ≤ log₂ σ` and `L * e ≤ ln σ`;
     conversely, `ledger_threshold_implies_eigen_survival` proves that the ledger bound
     `L * H₂(e) ≤ log₂ σ` implies `1 ≤ σ * (1 - e)^L`.

4. **Part 4 — Alignment link (`AlignmentArrow` → synchronised autocatalytic copy heat):**
   - `AutocatalyticCyclePopulation` models `N` coupled autocatalytic chemical cycles as Kuramoto
     oscillators with `K > 0` (`AlignmentArrow.kuramotoField`).
   - `SynchronisedCopyBridge` states the explicit coupling hypothesis that the phase-volume
     contraction exported over duration `dt > 0` is paid by the erased distinctions of `R`
     full-register code copies (`(-sys.dS_osc) * dt ≤ R * H(p)`).
   - `alignment_contraction_bounds_copy_heat` and `full_synchrony_contraction_bounds_copy_heat`
     give one direct chain from `AlignmentArrow.kuramoto_divergence`,
     `AlignmentArrow.contraction_iff_coherent`, and `AlignmentArrow.liouville_export` to the
     code's template-copying heat rate:
     `0 < k_B T * K * (N r² - 1) ≤ (k_B T ln 2 * R * H_bits(p)) / dt ≤ copyRun.totalHeat / dt`
     (and `0 < k_B T * K * (N - 1) ≤ copyRun.totalHeat / dt` at full phase alignment), plus the
     `TimeFromReversibleWhole.cutTime` companion via `AlignmentArrow.cutTime_alignment_heat_rate`.

5. **Part 5 — Countermodels:**
   - `injective_cut_no_collisions_no_code` and `injective_cut_countermodel_witness`: an injective
     cut (in particular `|M| = |Omega|`) has zero collisions, every collision class is a singleton,
     the kernel is equality, `(codePartition obs).card = |Omega|`, and `cutTime = 0` at every `t`.
   - `native_blank_copies_at_zero_heat`, `native_blank_R_copies_zero_heat`, and
     `copy_zero_heat_iff_native_blank`: a register with a native blank copies any template
     distribution at literally zero heat (`heat = 0`), and zero-heat copying exists **iff** a
     native blank is present.
   - `uncoupled_cycles_no_alignment_bound`: with `K = 0`, oscillator phase contraction vanishes
     and removes the alignment lower bound (`AlignmentArrow.zero_coupling_no_arrow`).
-/

namespace Unification.CodesFromCollisions

open Finset Filter
open scoped BigOperators Topology

/-! ## Part 1: Molecular/Chemical Register and Code Formation from Collisions -/

section ChemicalRegisterCode

variable {Omega M : Type*} [Fintype Omega] [DecidableEq Omega] [Fintype M] [DecidableEq M]

/-- A finite molecular/chemical register: a reversible microdynamics `micro` on a finite
reaction-network configuration space `Omega`, observed through a finite cut `obs : Omega → M`
into a finite code alphabet `M`. -/
structure ChemicalRegister (Omega M : Type*) [Fintype Omega] [Fintype M] where
  /-- Reversible microdynamics on the reaction-network state space `Omega`. -/
  micro : Omega ≃ Omega
  /-- Coarse-graining / observation cut mapping microstates to code symbols in `M`. -/
  obs : Omega → M

/-- The reaction-network microdynamics viewed as a `TimeFromReversibleWhole.ReversibleWhole`. -/
def ChemicalRegister.toWhole (R : ChemicalRegister Omega M) :
    TimeFromReversibleWhole.ReversibleWhole Omega where
  T := R.micro

/-- The observation cut of a chemical register viewed as a clean-record
`TimeFromReversibleWhole.FiniteCut Omega M M`. -/
def ChemicalRegister.toFiniteCut (R : ChemicalRegister Omega M) :
    TimeFromReversibleWhole.FiniteCut Omega M M where
  obs := R.obs
  u _ m := m

omit [DecidableEq Omega] [DecidableEq M] in
/-- The chemical register's cut is a clean-record cut (`RecordRequiresErasure.IsCleanRecord`). -/
theorem ChemicalRegister.toFiniteCut_isCleanRecord (R : ChemicalRegister Omega M) :
    RecordRequiresErasure.IsCleanRecord R.toFiniteCut id :=
  fun _ _ => rfl

/-- The kernel equivalence relation of the observation map `obs : Omega → M`:
two microstates are equivalent iff they collide under `obs`. -/
def collisionKernel (obs : Omega → M) : Setoid Omega :=
  Setoid.ker obs

/-- The collision class (fiber) of a code symbol `m : M` under `obs : Omega → M`. -/
def collisionClass (obs : Omega → M) (m : M) : Finset Omega :=
  Finset.univ.filter (fun w : Omega => obs w = m)

/-- The image of the observation cut: the realized alphabet of active code words in `M`. -/
def codeImage (obs : Omega → M) : Finset M :=
  Finset.univ.image obs

/-- **The code induced by the cut:** the finite partition of `Omega` into nonempty collision
classes `{collisionClass obs m | m ∈ codeImage obs}`. -/
def codePartition (obs : Omega → M) : Finset (Finset Omega) :=
  (codeImage obs).image (collisionClass obs)

omit [DecidableEq Omega] [Fintype M] in
@[simp]
theorem mem_collisionClass (obs : Omega → M) (m : M) (w : Omega) :
    w ∈ collisionClass obs m ↔ obs w = m := by
  simp [collisionClass]

omit [DecidableEq Omega] [Fintype M] in
@[simp]
theorem mem_codeImage (obs : Omega → M) (m : M) :
    m ∈ codeImage obs ↔ ∃ w : Omega, obs w = m := by
  simp [codeImage]

omit [DecidableEq Omega] [Fintype M] in
/-- A collision class `collisionClass obs m` is nonempty iff `m ∈ codeImage obs`. -/
theorem collisionClass_nonempty_iff (obs : Omega → M) (m : M) :
    (collisionClass obs m).Nonempty ↔ m ∈ codeImage obs := by
  simp [Finset.Nonempty, collisionClass, codeImage]

omit [DecidableEq Omega] [Fintype M] in
/-- Distinct code words have disjoint collision classes. -/
theorem disjoint_collisionClass (obs : Omega → M) {m₁ m₂ : M} (hne : m₁ ≠ m₂) :
    Disjoint (collisionClass obs m₁) (collisionClass obs m₂) :=
  Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => hne (h₁.symm.trans h₂)

omit [DecidableEq Omega] [Fintype M] in
/-- On `codeImage obs`, the map `m ↦ collisionClass obs m` is injective. -/
theorem collisionClass_injOn_codeImage (obs : Omega → M) :
    Set.InjOn (collisionClass obs) (codeImage obs : Set M) := by
  intro m₁ hm₁ m₂ hm₂ hEq
  obtain ⟨w, hw⟩ := (mem_codeImage obs m₁).mp hm₁
  have hw₁ : w ∈ collisionClass obs m₁ := (mem_collisionClass obs m₁ w).mpr hw
  rw [hEq, mem_collisionClass] at hw₁
  exact hw.symm.trans hw₁

omit [DecidableEq Omega] [Fintype M] in
/-- **Every class with `> 1` element is a collision:**
`1 < |collisionClass obs m|` iff two distinct microstates `w₁ ≠ w₂` both map to `m`. -/
theorem collisionClass_card_gt_one_iff (obs : Omega → M) (m : M) :
    1 < (collisionClass obs m).card ↔
      ∃ w₁ w₂ : Omega, w₁ ≠ w₂ ∧ obs w₁ = m ∧ obs w₂ = m := by
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨w₁, hw₁, w₂, hw₂, hne⟩
    exact ⟨w₁, w₂, hne, (mem_collisionClass obs m w₁).mp hw₁,
      (mem_collisionClass obs m w₂).mp hw₂⟩
  · rintro ⟨w₁, w₂, hne, h₁, h₂⟩
    exact ⟨w₁, (mem_collisionClass obs m w₁).mpr h₁,
      w₂, (mem_collisionClass obs m w₂).mpr h₂, hne⟩

omit [Fintype M] in
/-- **Code classes partition `Omega` (`codePartition_isPartition`):**
1. Every code class `c ∈ codePartition obs` is nonempty;
2. Distinct code classes in `codePartition obs` are pairwise disjoint;
3. Their union is all of `Omega` (`(codePartition obs).biUnion id = Finset.univ`);
4. The sum of collision-class sizes equals `|Omega|`. -/
theorem codePartition_isPartition (obs : Omega → M) :
    (∀ c ∈ codePartition obs, c.Nonempty) ∧
    (∀ c₁ ∈ codePartition obs, ∀ c₂ ∈ codePartition obs, c₁ ≠ c₂ → Disjoint c₁ c₂) ∧
    ((codePartition obs).biUnion id = Finset.univ) ∧
    (∑ m ∈ codeImage obs, (collisionClass obs m).card = Fintype.card Omega) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨m, hm, rfl⟩
    exact (collisionClass_nonempty_iff obs m).mpr hm
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨m₂, _, rfl⟩
    have hm : m₁ ≠ m₂ := fun h => hne (by rw [h])
    exact disjoint_collisionClass obs hm
  · ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, id_eq]
    refine ⟨collisionClass obs (obs w), ?_, (mem_collisionClass obs (obs w) w).mpr rfl⟩
    exact Finset.mem_image.mpr ⟨obs w, (mem_codeImage obs (obs w)).mpr ⟨w, rfl⟩, rfl⟩
  · have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset Omega)) (t := codeImage obs) (f := obs)
      (fun w _ => (mem_codeImage obs (obs w)).mpr ⟨w, rfl⟩)
    simpa [collisionClass] using hpart.symm

omit [Fintype M] in
/-- **The code is exactly the kernel of the observation:**
two microstates lie in the same class of `codePartition obs` iff they are equivalent under
`collisionKernel obs = Setoid.ker obs` (i.e. `obs w₁ = obs w₂`). -/
theorem same_codeClass_iff_collisionKernel (obs : Omega → M) (w₁ w₂ : Omega) :
    (∃ c ∈ codePartition obs, w₁ ∈ c ∧ w₂ ∈ c) ↔ (collisionKernel obs).r w₁ w₂ := by
  constructor
  · rintro ⟨c, hc, hw₁, hw₂⟩
    rcases Finset.mem_image.mp hc with ⟨m, _, rfl⟩
    exact ((mem_collisionClass obs m w₁).mp hw₁).trans ((mem_collisionClass obs m w₂).mp hw₂).symm
  · intro hker
    refine ⟨collisionClass obs (obs w₁), ?_, (mem_collisionClass obs (obs w₁) w₁).mpr rfl,
      (mem_collisionClass obs (obs w₁) w₂).mpr hker.symm⟩
    exact Finset.mem_image.mpr ⟨obs w₁, (mem_codeImage obs (obs w₁)).mpr ⟨w₁, rfl⟩, rfl⟩

/-- Explicit equivalence between the kernel quotient `Quotient (collisionKernel obs)` and the
realized code alphabet `{m : M // m ∈ codeImage obs}`. -/
noncomputable def codeQuotientEquivImage (obs : Omega → M) :
    Quotient (collisionKernel obs) ≃ {m : M // m ∈ codeImage obs} where
  toFun := Quotient.lift (fun w => ⟨obs w, (mem_codeImage obs (obs w)).mpr ⟨w, rfl⟩⟩)
    (fun _ _ h => Subtype.ext h)
  invFun m := Quotient.mk (collisionKernel obs) (Classical.choose ((mem_codeImage obs m.1).mp m.2))
  left_inv q := by
    refine Quotient.inductionOn q fun w => ?_
    apply Quotient.sound
    exact Classical.choose_spec ((mem_codeImage obs (obs w)).mp
      ((mem_codeImage obs (obs w)).mpr ⟨w, rfl⟩))
  right_inv m := by
    apply Subtype.ext
    exact Classical.choose_spec ((mem_codeImage obs m.1).mp m.2)

/-- **Number of code words equals `|image|`:**
1. The cardinality of the code partition equals `(codeImage obs).card`;
2. The cardinality of the kernel quotient `Quotient (collisionKernel obs)` equals `(codeImage obs).card`;
3. `(codeImage obs).card ≤ Fintype.card M`, with equality iff `obs` is surjective. -/
theorem codeWordCount_eq_card_image (obs : Omega → M) :
    (codePartition obs).card = (codeImage obs).card ∧
    Nat.card (Quotient (collisionKernel obs)) = (codeImage obs).card ∧
    (codeImage obs).card ≤ Fintype.card M ∧
    ((codeImage obs).card = Fintype.card M ↔ Function.Surjective obs) := by
  have hpartCard : (codePartition obs).card = (codeImage obs).card :=
    Finset.card_image_of_injOn (collisionClass_injOn_codeImage obs)
  have hquotCard : Nat.card (Quotient (collisionKernel obs)) = (codeImage obs).card := by
    rw [Nat.card_congr (codeQuotientEquivImage obs), Nat.card_eq_fintype_card, Fintype.card_coe]
  have hle : (codeImage obs).card ≤ Fintype.card M := Finset.card_le_univ _
  have hsurj : (codeImage obs).card = Fintype.card M ↔ Function.Surjective obs := by
    rw [Finset.card_eq_iff_eq_univ]
    constructor
    · intro huniv m
      have hm : m ∈ codeImage obs := by rw [huniv]; exact Finset.mem_univ m
      exact (mem_codeImage obs m).mp hm
    · intro hs
      ext m
      simp only [Finset.mem_univ, iff_true, mem_codeImage]
      exact hs m
  exact ⟨hpartCard, hquotCard, hle, hsurj⟩

/-- **Theorem 1 (`forced_collision_of_collapse` — Dimensional Collapse Forces Collisions):**
For a chemical register `R : ChemicalRegister Omega M` with dimensional collapse
`|M| < |Omega|` (and nonempty alphabet `M`):
1. **Pigeonhole collision:** there exist distinct microstates `w₁ ≠ w₂` with `R.obs w₁ = R.obs w₂`
   (so `R.obs` is non-injective);
2. **Nontrivial code class:** some collision class has size `> 1` (and every class with size `> 1`
   consists of colliding microstates by `collisionClass_card_gt_one_iff`);
3. **Quantitative bit floor (via `TimeFromReversibleWhole.exists_merged_fiber_logb_ge`):**
   some code word `m : M` merges a collision class of at least `log₂ |Omega| - log₂ |M| > 0` bits;
4. **Compression heat floor (via `TimeFromReversibleWhole.landauer_per_merge_process`):**
   any `Landauer.ThermodynamicProcess` compressing uniform microstates on `Omega` into entropy
   `≤ ln |M|` dissipates at least `k_B T ln 2 * (log₂ |Omega| - log₂ |M|) > 0` of heat. -/
theorem forced_collision_of_collapse [Nonempty M]
    (R : ChemicalRegister Omega M)
    (hCollapse : Fintype.card M < Fintype.card Omega) :
    (∃ w₁ w₂ : Omega, w₁ ≠ w₂ ∧ R.obs w₁ = R.obs w₂) ∧
    ¬ Function.Injective R.obs ∧
    (∃ m : M, 1 < (collisionClass R.obs m).card) ∧
    (∃ m : M,
      0 < (collisionClass R.obs m).card ∧
      0 < Real.logb 2 (Fintype.card Omega : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ∧
      Real.logb 2 (Fintype.card Omega : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ≤
        Real.logb 2 ((collisionClass R.obs m).card : ℝ)) ∧
    (∀ (bath : Landauer.ThermalBath)
      (proc : Landauer.ThermodynamicProcess (Ω := Omega) bath),
      proc.initial = @Landauer.ProbDist.uniform Omega _ (Fintype.card_pos_iff.mp (by omega)) →
      Landauer.shannonEntropy proc.final ≤ Real.log (Fintype.card M : ℝ) →
      0 < bath.kT * Real.log 2 *
          (Real.logb 2 (Fintype.card Omega : ℝ) - Real.logb 2 (Fintype.card M : ℝ)) ∧
      bath.kT * Real.log 2 *
          (Real.logb 2 (Fintype.card Omega : ℝ) - Real.logb 2 (Fintype.card M : ℝ)) ≤
        proc.heat) := by
  have hMpos : 0 < Fintype.card M := Fintype.card_pos
  have hOpos : 0 < Fintype.card Omega := lt_trans hMpos hCollapse
  have hMR : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr hMpos
  have hLtR : (Fintype.card M : ℝ) < (Fintype.card Omega : ℝ) := by exact_mod_cast hCollapse
  have hLogPos :
      0 < Real.logb 2 (Fintype.card Omega : ℝ) - Real.logb 2 (Fintype.card M : ℝ) :=
    sub_pos.mpr (Real.logb_lt_logb one_lt_two hMR hLtR)
  obtain ⟨w₁, w₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt R.obs hCollapse
  have hNotInj : ¬ Function.Injective R.obs := fun hInj => hne (hInj heq)
  have hClassGt : ∃ m : M, 1 < (collisionClass R.obs m).card :=
    ⟨R.obs w₁, (collisionClass_card_gt_one_iff R.obs (R.obs w₁)).mpr ⟨w₁, w₂, hne, rfl, heq.symm⟩⟩
  have hUnivCard : (Finset.univ : Finset Omega).card = Fintype.card Omega := Finset.card_univ
  obtain ⟨m, hmPos, hmLog⟩ := TimeFromReversibleWhole.exists_merged_fiber_logb_ge
    (Finset.univ : Finset Omega) (by simpa [hUnivCard] using hOpos) R.obs
  have hQuant :
      ∃ m : M,
        0 < (collisionClass R.obs m).card ∧
        0 < Real.logb 2 (Fintype.card Omega : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ∧
        Real.logb 2 (Fintype.card Omega : ℝ) - Real.logb 2 (Fintype.card M : ℝ) ≤
          Real.logb 2 ((collisionClass R.obs m).card : ℝ) := by
    refine ⟨m, ?_, hLogPos, ?_⟩
    · simpa [collisionClass] using hmPos
    · simpa [collisionClass, hUnivCard] using hmLog
  refine ⟨⟨w₁, w₂, hne, heq⟩, hNotInj, hClassGt, hQuant, fun bath proc hInit hFinal => ?_⟩
  let _ : Nonempty Omega := Fintype.card_pos_iff.mp hOpos
  have hUnivNE : (Finset.univ : Finset Omega).Nonempty := Finset.univ_nonempty
  have hUnifEq : Landauer.ProbDist.uniform = Landauer.ProbDist.uniformOn Finset.univ hUnivNE := by
    ext w
    simp [Landauer.ProbDist.uniform, Landauer.ProbDist.uniformOn]
  have hProc := TimeFromReversibleWhole.landauer_per_merge_process (M := M) proc
    Finset.univ hUnivNE (hInit.trans hUnifEq) hFinal
  simp only [Finset.card_univ] at hProc
  have hLandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos (Real.log_pos one_lt_two)
  exact ⟨mul_pos hLandPos hLogPos, hProc⟩

omit [DecidableEq Omega] in
/-- **Tie to the Spine (`TimeFromReversibleWhole.cutTime` and `erased_goes_to_whole`):**
1. At step `t = 1`, the number of realized histories of `R.toFiniteCut` equals the number of
   active code words `|codeImage R.obs|`;
2. The cut's clock `cutTime R.toWhole R.toFiniteCut t` is nonnegative, starts at `0`, and is
   monotone nondecreasing in `t`;
3. For `2 ≤ |M|`, every clean write at the chemical cut merges all `|M|` prior register states
   and exports them injectively into `Omega` under any globally reversible joint evolution
   `F : (Omega × M) ≃ (Omega × M)`. -/
theorem chemicalCut_clock_and_export [Nonempty M] (R : ChemicalRegister Omega M) :
    TimeFromReversibleWhole.histCount R.toWhole R.toFiniteCut 1 = (codeImage R.obs).card ∧
    TimeFromReversibleWhole.cutTime R.toWhole R.toFiniteCut 0 = 0 ∧
    Monotone (TimeFromReversibleWhole.cutTime R.toWhole R.toFiniteCut) ∧
    (2 ≤ Fintype.card M →
      ∀ (F : (Omega × M) ≃ (Omega × M)) (w : Omega),
        (∀ m : M, (F (w, m)).2 = R.obs w) →
        Function.Injective (fun m : M => (F (w, m)).1)) := by
  have hFin : TimeFromReversibleWhole.FiniteStepHistories R.toWhole R.toFiniteCut :=
    TimeFromReversibleWhole.finiteStepHistories_of_fintype _ _
  have hHist1 :
      TimeFromReversibleWhole.histCount R.toWhole R.toFiniteCut 1 = (codeImage R.obs).card := by
    unfold TimeFromReversibleWhole.histCount TimeFromReversibleWhole.realizedHistories
    let e : (Fin 1 → M) ≃ M := Equiv.funUnique (Fin 1) M
    have himg :
        e '' Set.range (TimeFromReversibleWhole.history R.toWhole R.toFiniteCut 1) =
          (codeImage R.obs : Set M) := by
      ext m
      simp only [Set.mem_image, Set.mem_range, Finset.mem_coe, mem_codeImage]
      constructor
      · rintro ⟨h, ⟨w, rfl⟩, rfl⟩
        exact ⟨w, rfl⟩
      · rintro ⟨w, rfl⟩
        exact ⟨TimeFromReversibleWhole.history R.toWhole R.toFiniteCut 1 w, ⟨w, rfl⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ e.injective, himg, Set.ncard_coe_finset]
  refine ⟨hHist1,
    TimeFromReversibleWhole.cutTime_zero R.toWhole R.toFiniteCut,
    TimeFromReversibleWhole.cutTime_mono R.toWhole R.toFiniteCut hFin,
    fun hM F w hFw => ?_⟩
  exact (RecordRequiresErasure.clean_record_slice_merges_all R.toFiniteCut id
    R.toFiniteCut_isCleanRecord hM).2 F w hFw

end ChemicalRegisterCode

/-! ## Part 2: Template Replication into a Full Register (No Native Blanks) -/

section TemplateReplication

variable {Omega M : Type*} [Fintype M] [DecidableEq M]

/-- Faithful template copying (`FeedbackBound.codeReadoutJoint p id`) is identically
`Landauer.ProbDist.copyDist p`. -/
theorem codeReadoutJoint_id_eq_copyDist (p : Landauer.ProbDist M) :
    FeedbackBound.codeReadoutJoint p id = Landauer.ProbDist.copyDist p := by
  ext ⟨a, b⟩
  unfold FeedbackBound.codeReadoutJoint FeedbackBound.channelJoint Landauer.ProbDist.copyDist
    Landauer.ProbDist.pointMass
  dsimp only [id_eq]
  split_ifs <;> ring

/-- Pushforward code-word distribution on `M` induced by a microstate distribution `pOmega` on
`Omega` through the collision cut `obs : Omega → M`: each code word `m` receives the total
probability of its collision class `collisionClass obs m`. -/
def codeWordDist [Fintype Omega] (obs : Omega → M) (pOmega : Landauer.ProbDist Omega) :
    Landauer.ProbDist M :=
  FeedbackBound.sndMarginal (FeedbackBound.codeReadoutJoint pOmega obs)

/-- Exact collision-class formula for `codeWordDist`:
`(codeWordDist obs pOmega).prob m = ∑ w ∈ collisionClass obs m, pOmega.prob w`. -/
theorem codeWordDist_prob_eq_sum_collisionClass [Fintype Omega] [DecidableEq Omega]
    (obs : Omega → M) (pOmega : Landauer.ProbDist Omega) (m : M) :
    (codeWordDist obs pOmega).prob m = ∑ w ∈ collisionClass obs m, pOmega.prob w := by
  unfold codeWordDist FeedbackBound.sndMarginal FeedbackBound.codeReadoutJoint
    FeedbackBound.channelJoint Landauer.ProbDist.pointMass collisionClass
  dsimp only
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : obs w = m
  · simp [h]
  · have h' : m ≠ obs w := fun hm => h hm.symm
    simp [h, h']

/-- The Shannon entropy (in bits) of the induced code-word distribution `codeWordDist obs pOmega`
equals the mutual information `mutualInfoBits` between microstates `Omega` and the cut `M`. -/
theorem entropyBits_codeWordDist_eq_mutualInfoBits [Fintype Omega]
    (obs : Omega → M) (pOmega : Landauer.ProbDist Omega) :
    StosszahlFromErasure.entropyBits (codeWordDist obs pOmega) =
      StosszahlFromErasure.mutualInfoBits (FeedbackBound.codeReadoutJoint pOmega obs) := by
  unfold StosszahlFromErasure.entropyBits StosszahlFromErasure.mutualInfoBits codeWordDist
  rw [FeedbackBound.mutualInfo_codeReadoutJoint]

omit [DecidableEq M] in
/-- Bit-to-nat identity for `StosszahlFromErasure.entropyBits`:
`k_B T ln 2 * entropyBits p = k_B T * shannonEntropy p`. -/
theorem landauer_mul_entropyBits_eq (bath : Landauer.ThermalBath) (p : Landauer.ProbDist M) :
    bath.kT * Real.log 2 * StosszahlFromErasure.entropyBits p =
      bath.kT * Landauer.shannonEntropy p := by
  have hlogNe : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold StosszahlFromErasure.entropyBits
  field_simp [hlogNe]

/-- **Theorem 2a (`copy_into_full_register_heat_ge_entropy` — Distribution-Dependent Copy Heat):**
Copying a template word (distributed as `pTemplate`) into a **full** daughter register whose
previous content has code-word distribution `p` (no native blank):
1. **Direct overwrite on `M × M`:** every thermodynamic process taking `pTemplate.prod p` to
   `Landauer.ProbDist.copyDist pTemplate` dissipates heat
   `≥ k_B T ln 2 * StosszahlFromErasure.entropyBits p` (strictly positive iff `p` is not a point mass);
2. **Reset-then-copy cycle (`Landauer.RegistrationCycle bath p`):** every full copy-and-reset
   cycle for word distribution `p` dissipates total heat
   `≥ k_B T ln 2 * StosszahlFromErasure.entropyBits p`;
3. **Multi-copy average (`RecordRequiresErasure.CleanRecordRun` & `DirectCleanRecordRun`):**
   over `R ≥ 1` copies into full registers each holding at least `H_bits(p)` bits of prior
   entropy, the average heat per copy satisfies
   `k_B T ln 2 * StosszahlFromErasure.entropyBits p ≤ totalHeat / R`. -/
theorem copy_into_full_register_heat_ge_entropy (bath : Landauer.ThermalBath)
    (pTemplate p : Landauer.ProbDist M) :
    (∀ proc : Landauer.ThermodynamicProcess (Ω := M × M) bath,
      proc.initial = pTemplate.prod p →
      proc.final = Landauer.ProbDist.copyDist pTemplate →
      bath.kT * Real.log 2 * StosszahlFromErasure.entropyBits p ≤ proc.heat ∧
      ((¬ ∃ b : M, p = Landauer.ProbDist.pointMass b) → 0 < proc.heat)) ∧
    (∀ cycle : Landauer.RegistrationCycle bath p,
      bath.kT * Real.log 2 * StosszahlFromErasure.entropyBits p ≤ cycle.totalHeat) ∧
    (∀ {R : ℕ}, 0 < R →
      (∀ run : RecordRequiresErasure.CleanRecordRun M M bath R
          (StosszahlFromErasure.entropyBits p),
        bath.kT * Real.log 2 * StosszahlFromErasure.entropyBits p ≤ run.totalHeat / (R : ℝ)) ∧
      (∀ run : RecordRequiresErasure.DirectCleanRecordRun M M bath R
          (StosszahlFromErasure.entropyBits p),
        bath.kT * Real.log 2 * StosszahlFromErasure.entropyBits p ≤ run.totalHeat / (R : ℝ))) := by
  have hRW := RecordRequiresErasure.write_free_only_onto_blank bath pTemplate p id
  refine ⟨fun proc hInit hFinal => ?_, fun cycle => ?_, fun {R} hR => ⟨fun run => ?_, fun run => ?_⟩⟩
  · have hFinal' : proc.final = FeedbackBound.codeReadoutJoint pTemplate id :=
      hFinal.trans (codeReadoutJoint_id_eq_copyDist pTemplate).symm
    have hBound := hRW.1 proc hInit hFinal'
    rw [← landauer_mul_entropyBits_eq] at hBound
    exact ⟨hBound, fun hNoBlank => hRW.2.2 hNoBlank proc hInit hFinal'⟩
  · rw [landauer_mul_entropyBits_eq]
    exact cycle.totalHeat_ge
  · have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
    rw [le_div_iff₀ hRpos]
    have hTot := run.totalHeat_ge.2.2
    linarith
  · have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
    rw [le_div_iff₀ hRpos]
    have hTot := run.totalHeat_ge
    linarith

/-- **Theorem 2b (`copy_into_full_register_heat_ge_log_card` — Full Register Accepting Every Word):**
When a full daughter register on alphabet `M` (`2 ≤ |M|`) can initially hold any code word
uniformly (`Landauer.ProbDist.uniform`, `log₂ |M|` bits of prior entropy):
1. **Direct template overwrite (`M × M`):** every process taking `pTemplate.prod uniform` to
   `copyDist pTemplate` dissipates at least `k_B T ln 2 * log₂ |M|` (and `≥ k_B T ln 2`);
2. **Reset-then-copy cycle (`RegistrationCycle bath uniform`):** total heat per copy is at least
   `k_B T ln 2 * log₂ |M|`;
3. **`R`-copy run (`CleanRecordRun` / `DirectCleanRecordRun`):** total heat over `R` copies is
   at least `k_B T ln 2 * R * log₂ |M|`, and for `R > 0`, average heat per copy is at least
   `k_B T ln 2 * log₂ |M|`;
4. **Clean-write bridge on the chemical register (`RecordRequiresErasure.record_requires_erasure`):**
   for every code word `m : M`, both `resetHeat` and `totalHeat` are at least
   `k_B T ln 2 * log₂ |M|`. -/
theorem copy_into_full_register_heat_ge_log_card [Fintype Omega]
    (bath : Landauer.ThermalBath) (hM : 2 ≤ Fintype.card M)
    (pTemplate : Landauer.ProbDist M) :
    letI : Nonempty M := Fintype.card_pos_iff.mp (by omega)
    (∀ proc : Landauer.ThermodynamicProcess (Ω := M × M) bath,
      proc.initial = pTemplate.prod Landauer.ProbDist.uniform →
      proc.final = Landauer.ProbDist.copyDist pTemplate →
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ proc.heat ∧
      bath.kT * Real.log 2 ≤ proc.heat) ∧
    (∀ cycle : Landauer.RegistrationCycle bath (Landauer.ProbDist.uniform (Ω := M)),
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ cycle.totalHeat) ∧
    (∀ {R : ℕ}
      (run : RecordRequiresErasure.CleanRecordRun M M bath R (Real.logb 2 (Fintype.card M : ℝ))),
      bath.kT * Real.log 2 * (R : ℝ) * Real.logb 2 (Fintype.card M : ℝ) ≤ run.totalHeat ∧
      (0 < R →
        bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ run.totalHeat / (R : ℝ))) ∧
    (∀ (reg : ChemicalRegister Omega M)
      (Cell : Type*) [DecidableEq Cell] [Fintype Cell]
      (bridge : RecordRequiresErasure.CleanWriteBridge reg.toFiniteCut Cell bath) (m : M),
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ (bridge.writeRun m).resetHeat ∧
      bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) ≤ (bridge.writeRun m).totalHeat) := by
  let _ : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have hUnifBits :
      StosszahlFromErasure.entropyBits (Landauer.ProbDist.uniform (Ω := M)) =
        Real.logb 2 (Fintype.card M : ℝ) := by
    unfold StosszahlFromErasure.entropyBits Real.logb
    rw [Landauer.shannonEntropy_uniform]
  have hMain := copy_into_full_register_heat_ge_entropy bath pTemplate Landauer.ProbDist.uniform
  rw [hUnifBits] at hMain
  have hLandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hGe1 : bath.kT * Real.log 2 ≤ bath.kT * Real.log 2 * Real.logb 2 (Fintype.card M : ℝ) := by
    simpa [mul_one] using
      mul_le_mul_of_nonneg_left (RecordRequiresErasure.logb_card_ge_one hM) hLandPos
  refine ⟨fun proc hInit hFinal => ?_, hMain.2.1, fun {R} run => ?_,
    fun reg Cell _ _ bridge m => ?_⟩
  · have h1 := (hMain.1 proc hInit hFinal).1
    exact ⟨h1, hGe1.trans h1⟩
  · refine ⟨(RecordRequiresErasure.clean_record_run_uniform_heat_floor hM run).1, fun hR => ?_⟩
    exact (hMain.2.2 hR).1 run
  · have hRec := RecordRequiresErasure.record_requires_erasure reg.toFiniteCut id
      reg.toFiniteCut_isCleanRecord hM bridge
    exact ⟨(hRec.2.2 m).1, (hRec.2.2 m).2.1⟩

/-- **Instantiation on a chemical register's collision-induced code-word distribution:**
if microstates follow a full-support distribution `pOmega` and `R.obs` produces at least two
distinct code words (`∃ w₁ w₂, R.obs w₁ ≠ R.obs w₂`), then copying any template into a full
register carrying `codeWordDist R.obs pOmega` pays strictly positive heat
`0 < k_B T ln 2 * H_bits(codeWordDist R.obs pOmega) ≤ proc.heat`. -/
theorem copy_collision_codeWordDist_heat_pos [Fintype Omega]
    (bath : Landauer.ThermalBath) (R : ChemicalRegister Omega M)
    (pOmega : Landauer.ProbDist Omega) (hSupp : ∀ w : Omega, 0 < pOmega.prob w)
    (hTwoWords : ∃ w₁ w₂ : Omega, R.obs w₁ ≠ R.obs w₂)
    (pTemplate : Landauer.ProbDist M)
    (proc : Landauer.ThermodynamicProcess (Ω := M × M) bath)
    (hInit : proc.initial = pTemplate.prod (codeWordDist R.obs pOmega))
    (hFinal : proc.final = Landauer.ProbDist.copyDist pTemplate) :
    0 < bath.kT * Real.log 2 * StosszahlFromErasure.entropyBits (codeWordDist R.obs pOmega) ∧
    bath.kT * Real.log 2 * StosszahlFromErasure.entropyBits (codeWordDist R.obs pOmega) ≤
      proc.heat ∧
    0 < proc.heat := by
  have hInfo := RecordRequiresErasure.nonconstant_initial_record_info_pos pOmega hSupp R.obs hTwoWords
  have hCopy := (copy_into_full_register_heat_ge_entropy bath pTemplate
    (codeWordDist R.obs pOmega)).1 proc hInit hFinal
  have hEntPos : 0 < bath.kT * Real.log 2 *
      StosszahlFromErasure.entropyBits (codeWordDist R.obs pOmega) := by
    rw [landauer_mul_entropyBits_eq]
    exact mul_pos bath.kT_pos hInfo.2.1
  exact ⟨hEntPos, hCopy.1, hCopy.2 hInfo.1⟩

end TemplateReplication

/-! ## Part 3: Error Threshold as a Ledger Statement (Eigen-Type Information Inequality) -/

section ErrorThreshold

/-- Binary Shannon entropy in **bits** (`H₂(e) = MovingSurfaceArrow.binEntropy e / ln 2`). -/
noncomputable def binEntropyBits (e : ℝ) : ℝ :=
  MovingSurfaceArrow.binEntropy e / Real.log 2

/-- Explicit base-2 logarithm formula: `H₂(e) = -(e log₂ e + (1 - e) log₂ (1 - e))`. -/
theorem binEntropyBits_eq_logb (e : ℝ) :
    binEntropyBits e = -(e * Real.logb 2 e + (1 - e) * Real.logb 2 (1 - e)) := by
  unfold binEntropyBits MovingSurfaceArrow.binEntropy Real.logb
  ring

/-- Symmetry of binary entropy in bits: `H₂(1 - e) = H₂(e)`. -/
theorem binEntropyBits_symm (e : ℝ) : binEntropyBits (1 - e) = binEntropyBits e := by
  unfold binEntropyBits
  rw [MovingSurfaceArrow.binEntropy_symm]

/-- Bernoulli error distribution on a single binary symbol (`Bool`): `prob true = e` (copy error)
and `prob false = 1 - e` (faithful symbol copy). -/
def bernoulliDist (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) : Landauer.ProbDist Bool where
  prob b := if b then e else 1 - e
  nonneg b := by cases b <;> dsimp <;> linarith
  sum_eq_one := by
    rw [Fintype.sum_bool]
    dsimp
    ring

/-- The Shannon entropy (in nats) of `bernoulliDist e` equals `MovingSurfaceArrow.binEntropy e`. -/
theorem shannonEntropy_bernoulliDist (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Landauer.shannonEntropy (bernoulliDist e he0 he1) = MovingSurfaceArrow.binEntropy e := by
  unfold Landauer.shannonEntropy bernoulliDist MovingSurfaceArrow.binEntropy
  rw [Fintype.sum_bool]
  simp only [Real.negMulLog_def, ↓reduceIte, Bool.false_eq_true]
  ring

/-- The Shannon entropy (in bits) of `bernoulliDist e` equals `binEntropyBits e` (`H₂(e)`). -/
theorem entropyBits_bernoulliDist (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    StosszahlFromErasure.entropyBits (bernoulliDist e he0 he1) = binEntropyBits e := by
  unfold StosszahlFromErasure.entropyBits binEntropyBits
  rw [shannonEntropy_bernoulliDist]

/-- Nonnegativity of `H₂(e)` for `0 ≤ e ≤ 1`. -/
theorem binEntropyBits_nonneg {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    0 ≤ binEntropyBits e := by
  rw [← entropyBits_bernoulliDist e he0 he1]
  exact StosszahlFromErasure.entropyBits_nonneg _

/-- Upper bound `H₂(e) ≤ 1` for `0 ≤ e ≤ 1`. -/
theorem binEntropyBits_le_one {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    binEntropyBits e ≤ 1 := by
  rw [← entropyBits_bernoulliDist e he0 he1]
  unfold StosszahlFromErasure.entropyBits
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_one hlog]
  have h := Landauer.shannonEntropy_le_log_card (bernoulliDist e he0 he1)
  simpa using h

/-- Strict positivity `0 < H₂(e)` for `0 < e < 1`. -/
theorem binEntropyBits_pos {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    0 < binEntropyBits e := by
  rw [← entropyBits_bernoulliDist e he0.le he1.le]
  unfold StosszahlFromErasure.entropyBits
  refine div_pos ?_ (Real.log_pos one_lt_two)
  rw [WriteResetCycle.shannonEntropy_pos_iff]
  rintro ⟨b, hb⟩
  cases b
  · have h := congrArg (fun d => d.prob true) hb
    simp [bernoulliDist, Landauer.ProbDist.pointMass] at h
    linarith
  · have h := congrArg (fun d => d.prob false) hb
    simp [bernoulliDist, Landauer.ProbDist.pointMass] at h
    linarith

/-- Independent copy-error pattern distribution over binary words of length `L`:
each coordinate `i : Fin L` flips independently with probability `e`. -/
def errorPatternDist (L : ℕ) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Landauer.ProbDist (Fin L → Bool) :=
  Landauer.ProbDist.pi (fun _ : Fin L => bernoulliDist e he0 he1)

/-- The Shannon entropy (in bits) of the length-`L` independent copy-error pattern is
identically `L * H₂(e)`. -/
theorem entropyBits_errorPatternDist (L : ℕ) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    StosszahlFromErasure.entropyBits (errorPatternDist L e he0 he1) =
      (L : ℝ) * binEntropyBits e := by
  unfold StosszahlFromErasure.entropyBits errorPatternDist
  rw [Landauer.shannonEntropy_pi]
  simp only [shannonEntropy_bernoulliDist, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, binEntropyBits]
  ring

/-- Bitwise XOR shift by a fixed word `w : Fin L → Bool` is a self-inverse bijection. -/
def xorWordEquiv {L : ℕ} (w : Fin L → Bool) : (Fin L → Bool) ≃ (Fin L → Bool) where
  toFun err i := Bool.xor (w i) (err i)
  invFun y i := Bool.xor (w i) (y i)
  left_inv err := by
    funext i
    dsimp only
    cases w i <;> cases err i <;> rfl
  right_inv y := by
    funext i
    dsimp only
    cases w i <;> cases y i <;> rfl

/-- Noisy offspring word distribution produced by copying master word `w : Fin L → Bool`
through a copier with independent per-symbol error rate `e`. -/
def noisyCopyDist {L : ℕ} (w : Fin L → Bool) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Landauer.ProbDist (Fin L → Bool) :=
  (errorPatternDist L e he0 he1).mapEquiv (xorWordEquiv w)

/-- The Shannon entropy (in bits) of the noisy offspring distribution around master word `w` is
identically `L * H₂(e)`. -/
theorem entropyBits_noisyCopyDist {L : ℕ} (w : Fin L → Bool) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    StosszahlFromErasure.entropyBits (noisyCopyDist w e he0 he1) =
      (L : ℝ) * binEntropyBits e := by
  unfold noisyCopyDist
  rw [StosszahlFromErasure.entropyBits_mapEquiv, entropyBits_errorPatternDist]

/-- The exact master-sequence copy probability (fidelity `Q`) under `noisyCopyDist w e` is
identically `(1 - e) ^ L`. -/
theorem noisyCopyDist_prob_master {L : ℕ} (w : Fin L → Bool) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (noisyCopyDist w e he0 he1).prob w = (1 - e) ^ L := by
  unfold noisyCopyDist Landauer.ProbDist.mapEquiv errorPatternDist Landauer.ProbDist.pi
    xorWordEquiv bernoulliDist
  dsimp only
  simp

/-- Reversible binary symmetric channel (BSC) bijection `(template, error) ↦ (template, template ⊕ error)`. -/
def bscJointEquiv (L : ℕ) :
    ((Fin L → Bool) × (Fin L → Bool)) ≃ ((Fin L → Bool) × (Fin L → Bool)) where
  toFun p := (p.1, fun i => Bool.xor (p.1 i) (p.2 i))
  invFun p := (p.1, fun i => Bool.xor (p.1 i) (p.2 i))
  left_inv p := by
    cases p with
    | mk x err =>
      refine Prod.ext rfl ?_
      funext i
      dsimp only
      cases x i <;> cases err i <;> rfl
  right_inv p := by
    cases p with
    | mk x y =>
      refine Prod.ext rfl ?_
      funext i
      dsimp only
      cases x i <;> cases y i <;> rfl

/-- Joint `(Template × NoisyCopy)` distribution of an `L`-bit BSC(e) template copier. -/
def bscJoint {L : ℕ} (pX : Landauer.ProbDist (Fin L → Bool))
    (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    Landauer.ProbDist ((Fin L → Bool) × (Fin L → Bool)) :=
  (pX.prod (errorPatternDist L e he0 he1)).mapEquiv (bscJointEquiv L)

/-- Joint entropy of the `L`-bit noisy copier equals `H_bits(pX) + L * H₂(e)`. -/
theorem entropyBits_bscJoint {L : ℕ} (pX : Landauer.ProbDist (Fin L → Bool))
    (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    StosszahlFromErasure.entropyBits (bscJoint pX e he0 he1) =
      StosszahlFromErasure.entropyBits pX + (L : ℝ) * binEntropyBits e := by
  unfold bscJoint
  rw [StosszahlFromErasure.entropyBits_mapEquiv, StosszahlFromErasure.entropyBits_prod,
    entropyBits_errorPatternDist]

/-- The template marginal of `bscJoint pX e` is `pX`. -/
theorem fstMarginal_bscJoint {L : ℕ} (pX : Landauer.ProbDist (Fin L → Bool))
    (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    FeedbackBound.fstMarginal (bscJoint pX e he0 he1) = pX := by
  ext x
  unfold FeedbackBound.fstMarginal bscJoint Landauer.ProbDist.mapEquiv Landauer.ProbDist.prod
    bscJointEquiv
  simp only [Equiv.coe_fn_symm_mk]
  rw [← Finset.mul_sum]
  have hsum :
      (∑ y : Fin L → Bool, (errorPatternDist L e he0 he1).prob (fun i => Bool.xor (x i) (y i))) =
        1 := by
    rw [Fintype.sum_equiv (xorWordEquiv x)
      (fun y => (errorPatternDist L e he0 he1).prob (fun i => Bool.xor (x i) (y i)))
      (fun err => (errorPatternDist L e he0 he1).prob err) (fun _ => rfl)]
    exact (errorPatternDist L e he0 he1).sum_eq_one
  rw [hsum, mul_one]

/-- **Information-theoretic channel bound for an `L`-bit noisy copier:**
1. For any template distribution `pX`, the retained mutual information `I_bits(Template; Copy)`
   equals `H_bits(Copy) - L * H₂(e)` and satisfies `I_bits(Template; Copy) ≤ L * (1 - H₂(e))`;
2. For a uniform template `pX = uniform`, `Copy` is also uniform and
   `I_bits(Template; Copy) = L * (1 - H₂(e))` (exact BSC capacity), while `L * H₂(e)` bits of
   conditional copy noise are discarded / equivocated per copy. -/
theorem bsc_mutualInfoBits_bound (L : ℕ) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (∀ pX : Landauer.ProbDist (Fin L → Bool),
      StosszahlFromErasure.mutualInfoBits (bscJoint pX e he0 he1) =
        StosszahlFromErasure.entropyBits (FeedbackBound.sndMarginal (bscJoint pX e he0 he1)) -
          (L : ℝ) * binEntropyBits e ∧
      StosszahlFromErasure.mutualInfoBits (bscJoint pX e he0 he1) ≤
        (L : ℝ) * (1 - binEntropyBits e)) ∧
    StosszahlFromErasure.mutualInfoBits
      (bscJoint (L := L) Landauer.ProbDist.uniform e he0 he1) =
      (L : ℝ) * (1 - binEntropyBits e) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard : Fintype.card (Fin L → Bool) = 2 ^ L := by simp
  have hMaxBits : ∀ q : Landauer.ProbDist (Fin L → Bool),
      StosszahlFromErasure.entropyBits q ≤ (L : ℝ) := by
    intro q
    unfold StosszahlFromErasure.entropyBits
    rw [div_le_iff₀ hlogPos]
    have h := Landauer.shannonEntropy_le_log_card q
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
    exact h
  have hGen : ∀ pX : Landauer.ProbDist (Fin L → Bool),
      StosszahlFromErasure.mutualInfoBits (bscJoint pX e he0 he1) =
        StosszahlFromErasure.entropyBits (FeedbackBound.sndMarginal (bscJoint pX e he0 he1)) -
          (L : ℝ) * binEntropyBits e := by
    intro pX
    rw [StosszahlFromErasure.mutualInfoBits_eq_sub, fstMarginal_bscJoint, entropyBits_bscJoint]
    ring
  refine ⟨fun pX => ⟨hGen pX, ?_⟩, ?_⟩
  · rw [hGen pX]
    have hle := hMaxBits (FeedbackBound.sndMarginal (bscJoint pX e he0 he1))
    linarith
  · rw [hGen Landauer.ProbDist.uniform]
    have hsnd :
        FeedbackBound.sndMarginal (bscJoint (L := L) Landauer.ProbDist.uniform e he0 he1) =
          Landauer.ProbDist.uniform := by
      ext y
      unfold FeedbackBound.sndMarginal bscJoint Landauer.ProbDist.mapEquiv Landauer.ProbDist.prod
        Landauer.ProbDist.uniform bscJointEquiv
      simp only [Equiv.coe_fn_symm_mk]
      rw [← Finset.mul_sum]
      have hsum :
          (∑ x : Fin L → Bool,
            (errorPatternDist L e he0 he1).prob (fun i => Bool.xor (x i) (y i))) = 1 := by
        have hcomm :
            ∀ x : Fin L → Bool, (fun i => Bool.xor (x i) (y i)) = xorWordEquiv y x := by
          intro x
          funext i
          change Bool.xor (x i) (y i) = Bool.xor (y i) (x i)
          exact Bool.xor_comm _ _
        simp_rw [hcomm]
        rw [Fintype.sum_equiv (xorWordEquiv y) _
          (fun err => (errorPatternDist L e he0 he1).prob err) (fun _ => rfl)]
        exact (errorPatternDist L e he0 he1).sum_eq_one
      rw [hsum, mul_one]
    rw [hsnd]
    unfold StosszahlFromErasure.entropyBits
    rw [Landauer.shannonEntropy_uniform, hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
    field_simp [hlogNe]

/-- **Pure Ledger Error Threshold (`ledger_error_threshold` — Zero Dynamical Assumptions):**
Consider a noisy copier with independent per-symbol error `e ∈ [0, 1]` on binary words of length
`L`, producing offspring distribution `noisyCopyDist w e` around master word `w`.
1. **Landauer floor to keep the master class sharp:** any thermodynamic selection/proofreading
   process `proc` taking `noisyCopyDist w e` back to `pointMass w` (erasing the discarded mutant
   alternatives) dissipates heat at least `k_B T ln 2 * (L * H₂(e))`;
2. **Eigen-type ledger inequality:** if the available erasure / selective-advantage budget per
   copy is at most `log₂ σ` bits (`proc.heat ≤ k_B T ln 2 * log₂ σ`, equivalently
   `proc.heat ≤ k_B T ln σ` for `σ > 0`), then:
   `(L : ℝ) * binEntropyBits e ≤ Real.logb 2 σ`,
   and when `0 < e < 1`, `L ≤ Real.logb 2 σ / binEntropyBits e`.

This theorem is a pure information + Second-Law ledger inequality; no population-dynamical
equation is assumed. -/
theorem ledger_error_threshold {L : ℕ} (w : Fin L → Bool) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    {bath : Landauer.ThermalBath}
    (proc : Landauer.ThermodynamicProcess (Ω := Fin L → Bool) bath)
    (hInit : proc.initial = noisyCopyDist w e he0 he1)
    (hFinal : proc.final = Landauer.ProbDist.pointMass w) :
    bath.kT * Real.log 2 * ((L : ℝ) * binEntropyBits e) ≤ proc.heat ∧
    (∀ σ : ℝ,
      proc.heat ≤ bath.kT * Real.log 2 * Real.logb 2 σ →
      (L : ℝ) * binEntropyBits e ≤ Real.logb 2 σ ∧
      (0 < e → e < 1 → (L : ℝ) ≤ Real.logb 2 σ / binEntropyBits e)) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLandPos : 0 < bath.kT * Real.log 2 := mul_pos bath.kT_pos hlogPos
  have hHeat : bath.kT * Real.log 2 * ((L : ℝ) * binEntropyBits e) ≤ proc.heat := by
    have h2 := Landauer.erasure_to_pointMass_heat_ge proc w hFinal
    rw [hInit, ← landauer_mul_entropyBits_eq bath (noisyCopyDist w e he0 he1),
      entropyBits_noisyCopyDist] at h2
    exact h2
  refine ⟨hHeat, fun σ hBudget => ?_⟩
  have hIneq : (L : ℝ) * binEntropyBits e ≤ Real.logb 2 σ := by
    nlinarith [hHeat, hBudget, hLandPos]
  refine ⟨hIneq, fun hePos heLt => ?_⟩
  exact (le_div_iff₀ (binEntropyBits_pos hePos heLt)).mpr hIneq

/-- Pure elementary bound: for `0 ≤ e < 1`, `e / ln 2 ≤ -log₂(1 - e)`. -/
theorem err_div_log_two_le_neg_logb_one_sub {e : ℝ} (he1 : e < 1) :
    e / Real.log 2 ≤ -Real.logb 2 (1 - e) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1e : 0 < 1 - e := by linarith
  have hlog : Real.log (1 - e) ≤ -e := by
    linarith [Real.log_le_sub_one_of_pos h1e]
  unfold Real.logb
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) hlogPos.le

/-- Pure information inequality relating exact-copy surprisal `-log₂(1 - e)` to binary entropy
`H₂(e)`: for `0 < e ≤ 1/2`, `-log₂(1 - e) ≤ H₂(e)` (with strict inequality for `0 < e < 1/2`).
Equivalently, erasing the full mutant cloud (`L * H₂(e)` bits) is at least as demanding as
covering the exact-retention surprisal `-L log₂(1 - e)`. -/
theorem neg_logb_one_sub_le_binEntropyBits {e : ℝ} (he0 : 0 < e) (heHalf : e ≤ 1 / 2) :
    -Real.logb 2 (1 - e) ≤ binEntropyBits e ∧
    (e < 1 / 2 → -Real.logb 2 (1 - e) < binEntropyBits e) := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1e : 0 < 1 - e := by linarith
  have hdiff :
      binEntropyBits e - (-Real.logb 2 (1 - e)) =
        e * (Real.log ((1 - e) / e) / Real.log 2) := by
    unfold binEntropyBits MovingSurfaceArrow.binEntropy Real.logb
    rw [Real.log_div h1e.ne' he0.ne']
    ring
  have hratio_ge : 1 ≤ (1 - e) / e := by
    rw [one_le_div he0]
    linarith
  have hle : -Real.logb 2 (1 - e) ≤ binEntropyBits e := by
    have hlog_nonneg : 0 ≤ Real.log ((1 - e) / e) := Real.log_nonneg hratio_ge
    have hterm : 0 ≤ e * (Real.log ((1 - e) / e) / Real.log 2) :=
      mul_nonneg he0.le (div_nonneg hlog_nonneg hlogPos.le)
    linarith
  refine ⟨hle, fun hlt => ?_⟩
  have hratio_gt : 1 < (1 - e) / e := by
    rw [one_lt_div he0]
    linarith
  have hlog_pos : 0 < Real.log ((1 - e) / e) := Real.log_pos hratio_gt
  have hterm : 0 < e * (Real.log ((1 - e) / e) / Real.log 2) :=
    mul_pos he0 (div_pos hlog_pos hlogPos)
  linarith

/-- **Explicit dynamical hypothesis for the classical Eigen (1971) error threshold:**
in deterministic quasispecies dynamics neglecting back-mutation, with master selective advantage
`σ > 1` (`A_master / A_mutant`) and exact copy fidelity `Q = (1 - e)^L = (noisyCopyDist w e).prob w`,
the master class persists in steady state iff `σ * (1 - e)^L ≥ 1`.

Stated explicitly as a hypothesis structure rather than a global postulate. -/
structure EigenQuasispeciesHypothesis (L : ℕ) (e σ : ℝ) where
  /-- Per-symbol error rate is nonnegative. -/
  he0 : 0 ≤ e
  /-- Per-symbol error rate is strictly below `1`. -/
  he1 : e < 1
  /-- Selective advantage `σ` is positive (typically `σ > 1`). -/
  hσ : 0 < σ
  /-- Eigen (1971) dynamical steady-state survival condition (no back-mutation): `σ (1 - e)^L ≥ 1`. -/
  master_survival : 1 ≤ σ * (1 - e) ^ L

/-- **Classical Eigen Error Threshold (derived from `EigenQuasispeciesHypothesis`):**
Under Eigen's explicit dynamical survival hypothesis `1 ≤ σ * (1 - e)^L`:
1. Exact logarithmic threshold: `L * (-log₂(1 - e)) ≤ log₂ σ`;
2. Classical linear threshold: `L * e ≤ ln σ` (i.e. `L * (e / ln 2) ≤ log₂ σ`). -/
theorem eigen_threshold_of_quasispecies {L : ℕ} {e σ : ℝ}
    (H : EigenQuasispeciesHypothesis L e σ) :
    (L : ℝ) * (-Real.logb 2 (1 - e)) ≤ Real.logb 2 σ ∧
    (L : ℝ) * (e / Real.log 2) ≤ Real.logb 2 σ ∧
    (L : ℝ) * e ≤ Real.log σ := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1e : 0 < 1 - e := by linarith [H.he1]
  have hpowPos : 0 < (1 - e) ^ L := pow_pos h1e L
  have hlog_ge : 0 ≤ Real.log (σ * (1 - e) ^ L) := Real.log_nonneg H.master_survival
  rw [Real.log_mul H.hσ.ne' hpowPos.ne', Real.log_pow] at hlog_ge
  have hExactNat : (L : ℝ) * (-Real.log (1 - e)) ≤ Real.log σ := by linarith
  have hExactBits : (L : ℝ) * (-Real.logb 2 (1 - e)) ≤ Real.logb 2 σ := by
    unfold Real.logb
    have hdiv : ((L : ℝ) * (-Real.log (1 - e))) / Real.log 2 ≤ Real.log σ / Real.log 2 :=
      div_le_div_of_nonneg_right hExactNat hlogPos.le
    simpa [mul_div_assoc, neg_div] using hdiv
  have hLinBits : (L : ℝ) * (e / Real.log 2) ≤ Real.logb 2 σ :=
    (mul_le_mul_of_nonneg_left (err_div_log_two_le_neg_logb_one_sub H.he1)
      (Nat.cast_nonneg L)).trans hExactBits
  have hLinNat : (L : ℝ) * e ≤ Real.log σ := by
    have h1 : Real.log (1 - e) ≤ -e := by linarith [Real.log_le_sub_one_of_pos h1e]
    have h2 : (L : ℝ) * e ≤ (L : ℝ) * (-Real.log (1 - e)) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg L)
    exact h2.trans hExactNat
  exact ⟨hExactBits, hLinBits, hLinNat⟩

/-- **Ledger-to-Eigen Sufficiency Bridge:**
Whenever `0 < e ≤ 1/2` and `0 < σ`, the pure information/ledger error threshold
`L * H₂(e) ≤ log₂ σ` strictly dominates Eigen's retention surprisal and implies the classical
Eigen survival inequality `1 ≤ σ * (1 - e)^L` (equivalently `1 ≤ σ * (noisyCopyDist w e).prob w`). -/
theorem ledger_threshold_implies_eigen_survival {L : ℕ} (w : Fin L → Bool)
    {e σ : ℝ} (he0 : 0 < e) (heHalf : e ≤ 1 / 2) (hσ : 0 < σ)
    (hLedger : (L : ℝ) * binEntropyBits e ≤ Real.logb 2 σ) :
    1 ≤ σ * (1 - e) ^ L ∧
    1 ≤ σ * (noisyCopyDist w e he0.le (by linarith)).prob w := by
  have hlogPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1e : 0 < 1 - e := by linarith
  have hpowPos : 0 < (1 - e) ^ L := pow_pos h1e L
  have hSurp : (L : ℝ) * (-Real.logb 2 (1 - e)) ≤ Real.logb 2 σ :=
    (mul_le_mul_of_nonneg_left (neg_logb_one_sub_le_binEntropyBits he0 heHalf).1
      (Nat.cast_nonneg L)).trans hLedger
  have hNat : 0 ≤ Real.log (σ * (1 - e) ^ L) := by
    rw [Real.log_mul hσ.ne' hpowPos.ne', Real.log_pow]
    unfold Real.logb at hSurp
    have hmul := mul_le_mul_of_nonneg_right hSurp hlogPos.le
    have hlogNe : Real.log 2 ≠ 0 := hlogPos.ne'
    have hlhs : (L : ℝ) * -(Real.log (1 - e) / Real.log 2) * Real.log 2 =
        -(L : ℝ) * Real.log (1 - e) := by field_simp [hlogNe]
    have hrhs : Real.log σ / Real.log 2 * Real.log 2 = Real.log σ := by field_simp [hlogNe]
    rw [hlhs, hrhs] at hmul
    linarith
  have hSurv : 1 ≤ σ * (1 - e) ^ L := by
    have hexp := Real.exp_le_exp.mpr hNat
    rw [Real.exp_zero, Real.exp_log (mul_pos hσ hpowPos)] at hexp
    exact hexp
  refine ⟨hSurv, ?_⟩
  rw [noisyCopyDist_prob_master]
  exact hSurv

end ErrorThreshold

/-! ## Part 4: Alignment Link (`AlignmentArrow` → Synchronised Autocatalytic Copy Heat) -/

section AlignmentLink

/-- A population of `N` coupled autocatalytic chemical cycles modeled as Kuramoto phase
oscillators with attractive coupling `K > 0` (`AlignmentArrow`). -/
structure AutocatalyticCyclePopulation (N : ℕ) where
  /-- At least two coupled cycles (`2 ≤ N`). -/
  hN : 2 ≤ N
  /-- Attractive phase coupling strength `K > 0` (shared substrate / chemical entrainment). -/
  K : ℝ
  /-- Attractiveness presupposition (`K > 0`). -/
  hK : 0 < K
  /-- Intrinsic cycle frequencies `ω : Fin N → ℝ`. -/
  ω : Fin N → ℝ
  /-- Current phase configuration `θ : Fin N → ℝ`. -/
  θ : Fin N → ℝ

/-- Instantaneous Kuramoto phase-space contraction rate `-div F(θ) = K (N r² - 1)` of the
autocatalytic cycle population (in nats per unit time). -/
noncomputable def AutocatalyticCyclePopulation.contractionRate {N : ℕ}
    (pop : AutocatalyticCyclePopulation N) : ℝ :=
  -AlignmentArrow.vecDiv (AlignmentArrow.kuramotoField pop.K pop.ω) pop.θ

/-- Exact order-parameter formula for the autocatalytic population's contraction rate:
`contractionRate = K * (N * r² - 1)` (`AlignmentArrow.kuramoto_divergence`). -/
theorem AutocatalyticCyclePopulation.contractionRate_eq {N : ℕ}
    (pop : AutocatalyticCyclePopulation N) :
    pop.contractionRate = pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1) := by
  unfold contractionRate
  rw [(AlignmentArrow.kuramoto_divergence (by have := pop.hN; omega) pop.K pop.ω pop.θ).2]
  ring

/-- Explicit physical coupling hypothesis tying a synchronised population of autocatalytic
oscillators (`AlignmentArrow.LiouvilleKuramotoSystem`) over window `dt > 0` to `R` full-register
code copies (`RecordRequiresErasure.CleanRecordRun`) carrying prior word distribution `p`:
the phase-volume contraction exported over duration `dt` (`(-sys.dS_osc) * dt` nats) is bounded
above by the code-erasure entropy `R * H(p)` paid by the `R` template copies. -/
structure SynchronisedCopyBridge {N : ℕ} (pop : AutocatalyticCyclePopulation N)
    (sys : AlignmentArrow.LiouvilleKuramotoSystem pop.K pop.ω pop.θ)
    (M : Type*) [Fintype M] [DecidableEq M]
    (bath : Landauer.ThermalBath) (R : ℕ) (p : Landauer.ProbDist M) where
  /-- Positive observation / cycle window `dt > 0`. -/
  dt : ℝ
  /-- Positivity of `dt`. -/
  hdt : 0 < dt
  /-- Full-register template-copying run producing `R` copies over window `dt`. -/
  copyRun : RecordRequiresErasure.CleanRecordRun M M bath R (StosszahlFromErasure.entropyBits p)
  /-- Explicit coupling ledger: phase contraction exported over `dt` (nats) is bounded above
  by the `R`-copy erasure entropy `R * H(p)` (nats). -/
  contraction_le_copyEntropy : (-sys.dS_osc) * dt ≤ (R : ℝ) * Landauer.shannonEntropy p

/-- **Theorem 4a (`alignment_contraction_bounds_copy_heat` — One Chain from `AlignmentArrow` to Copy Heat):**
For a population `pop` of `N ≥ 2` phase-attracting autocatalytic cycles (`K > 0`) above the
coherence threshold (`1 < N * r²`), coupled through `LiouvilleKuramotoSystem` and
`SynchronisedCopyBridge` to `R` full-register code copies over window `dt > 0`:
1. Phase-space volume strictly contracts: `div F < 0` and `0 < K (N r² - 1) = -dS_osc`;
2. The exported entropy rate to the unread whole is at least `K (N r² - 1)` nats per unit time;
3. **Contraction bounds below copy heat rate:**
   `0 < k_B T * K (N r² - 1) ≤ (k_B T ln 2 * R * H_bits(p)) / dt ≤ copyRun.totalHeat / dt`. -/
theorem alignment_contraction_bounds_copy_heat {N : ℕ}
    (pop : AutocatalyticCyclePopulation N)
    (hCoh : 1 < (N : ℝ) * AlignmentArrow.orderParamSq pop.θ)
    (sys : AlignmentArrow.LiouvilleKuramotoSystem pop.K pop.ω pop.θ)
    {M : Type*} [Fintype M] [DecidableEq M]
    {bath : Landauer.ThermalBath} {R : ℕ} {p : Landauer.ProbDist M}
    (bridge : SynchronisedCopyBridge pop sys M bath R p) :
    AlignmentArrow.vecDiv (AlignmentArrow.kuramotoField pop.K pop.ω) pop.θ < 0 ∧
    0 < pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1) ∧
    pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1) ≤ sys.dS_whole ∧
    bath.kT * (pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1)) ≤
      (bath.kT * Real.log 2 * (R : ℝ) * StosszahlFromErasure.entropyBits p) / bridge.dt ∧
    (bath.kT * Real.log 2 * (R : ℝ) * StosszahlFromErasure.entropyBits p) / bridge.dt ≤
      bridge.copyRun.totalHeat / bridge.dt ∧
    0 < bath.kT * (pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1)) ∧
    bath.kT * (pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1)) ≤
      bridge.copyRun.totalHeat / bridge.dt := by
  have hN1 : 1 ≤ N := by have := pop.hN; omega
  have hContr := AlignmentArrow.contraction_iff_coherent hN1 pop.hK pop.ω pop.θ
  have hDivNeg : AlignmentArrow.vecDiv (AlignmentArrow.kuramotoField pop.K pop.ω) pop.θ < 0 :=
    hContr.1.mpr hCoh
  have hRatePos : 0 < pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1) :=
    mul_pos pop.hK (sub_pos.mpr hCoh)
  have hdS : sys.dS_osc = -(pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1)) := by
    rw [sys.liouville_entropy_rate,
      (AlignmentArrow.kuramoto_divergence hN1 pop.K pop.ω pop.θ).2]
    ring
  have hExport : pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1) ≤ sys.dS_whole := by
    linarith [sys.global_reversibility, hdS]
  have hCoup :
      pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1) * bridge.dt ≤
        (R : ℝ) * Landauer.shannonEntropy p := by
    have hneg : -sys.dS_osc = pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1) := by
      linarith
    simpa [hneg] using bridge.contraction_le_copyEntropy
  have hMidEq :
      bath.kT * ((R : ℝ) * Landauer.shannonEntropy p) =
        bath.kT * Real.log 2 * (R : ℝ) * StosszahlFromErasure.entropyBits p := by
    have hbit := landauer_mul_entropyBits_eq bath p
    calc
      bath.kT * ((R : ℝ) * Landauer.shannonEntropy p)
          = (R : ℝ) * (bath.kT * Landauer.shannonEntropy p) := by ring
      _ = (R : ℝ) * (bath.kT * Real.log 2 * StosszahlFromErasure.entropyBits p) := by rw [hbit]
      _ = bath.kT * Real.log 2 * (R : ℝ) * StosszahlFromErasure.entropyBits p := by ring
  have hStep1 :
      bath.kT * (pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1)) ≤
        (bath.kT * Real.log 2 * (R : ℝ) * StosszahlFromErasure.entropyBits p) / bridge.dt := by
    rw [le_div_iff₀ bridge.hdt, ← hMidEq]
    have hmul := mul_le_mul_of_nonneg_left hCoup bath.kT_pos.le
    linarith
  have hStep2 :
      (bath.kT * Real.log 2 * (R : ℝ) * StosszahlFromErasure.entropyBits p) / bridge.dt ≤
        bridge.copyRun.totalHeat / bridge.dt :=
    div_le_div_of_nonneg_right bridge.copyRun.totalHeat_ge.2.2 bridge.hdt.le
  have hHeatPos : 0 < bath.kT * (pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1)) :=
    mul_pos bath.kT_pos hRatePos
  exact ⟨hDivNeg, hRatePos, hExport, hStep1, hStep2, hHeatPos, hStep1.trans hStep2⟩

/-- **Theorem 4b (`full_synchrony_contraction_bounds_copy_heat`):**
At full phase alignment (`AlignmentArrow.FullPhaseAlignment pop.θ`) of `N ≥ 2` autocatalytic cycles
with `K > 0`, the exported contraction rate reaches `K * (N - 1) > 0` and bounds below the
copying heat rate `copyRun.totalHeat / dt` directly:
`0 < k_B T * K * (N - 1) ≤ copyRun.totalHeat / dt`. -/
theorem full_synchrony_contraction_bounds_copy_heat {N : ℕ}
    (pop : AutocatalyticCyclePopulation N)
    (hAligned : AlignmentArrow.FullPhaseAlignment pop.θ)
    (sys : AlignmentArrow.LiouvilleKuramotoSystem pop.K pop.ω pop.θ)
    {M : Type*} [Fintype M] [DecidableEq M]
    {bath : Landauer.ThermalBath} {R : ℕ} {p : Landauer.ProbDist M}
    (bridge : SynchronisedCopyBridge pop sys M bath R p) :
    0 < bath.kT * (pop.K * ((N : ℝ) - 1)) ∧
    pop.K * ((N : ℝ) - 1) ≤ sys.dS_whole ∧
    bath.kT * (pop.K * ((N : ℝ) - 1)) ≤ bridge.copyRun.totalHeat / bridge.dt := by
  have hN1 : 1 ≤ N := by have := pop.hN; omega
  have hr1 : AlignmentArrow.orderParamSq pop.θ = 1 :=
    (AlignmentArrow.orderParamSq_eq_one_iff_aligned hN1 pop.θ).mpr hAligned
  have hCoh : 1 < (N : ℝ) * AlignmentArrow.orderParamSq pop.θ := by
    rw [hr1, mul_one]
    exact_mod_cast (show 1 < N by have := pop.hN; omega)
  have hChain := alignment_contraction_bounds_copy_heat pop hCoh sys bridge
  rw [hr1, mul_one] at hChain
  exact ⟨hChain.2.2.2.2.2.1, hChain.2.2.1, hChain.2.2.2.2.2.2⟩

/-- **Theorem 4c (`registrar_and_cutTime_alignment_chain` — Direct `AlignmentArrow.liouville_export` & `cutTime` Link):**
Ties a chemical register's `TimeFromReversibleWhole.cutTime` and a `RecordPrice.FiniteRegistrarRun`
directly to `AlignmentArrow.liouville_export` and `AlignmentArrow.cutTime_alignment_heat_rate`:
1. Through `AlignmentArrow.KuramotoRegistrarExport`, the bath heat rate of the code registrar
   is at least `k_B T * K (N r² - 1)`;
2. Through `TimeFromReversibleWhole.CutThermodynamicBridge` on `R.toWhole` / `R.toFiniteCut`,
   whenever `cutTime` accumulates at least `contractionRate * dt / ln 2` merged bits by step `t`,
   the chemical cut's registrar heat rate is likewise bounded below by `k_B T * K (N r² - 1)`. -/
theorem registrar_and_cutTime_alignment_chain {N : ℕ}
    (pop : AutocatalyticCyclePopulation N)
    (sys : AlignmentArrow.LiouvilleKuramotoSystem pop.K pop.ω pop.θ)
    {Omega M Cell : Type*} [Fintype Omega] [Fintype M] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (reg : AlignmentArrow.KuramotoRegistrarExport sys Cell bath)
    (chem : ChemicalRegister Omega M)
    (cutBridge : TimeFromReversibleWhole.CutThermodynamicBridge
      chem.toWhole chem.toFiniteCut Cell bath)
    {t : ℕ} {dt : ℝ} (hdt : 0 < dt)
    (hCut : pop.contractionRate * dt / Real.log 2 ≤
      TimeFromReversibleWhole.cutTime chem.toWhole chem.toFiniteCut t) :
    bath.kT * (pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1)) ≤
      reg.run.totalHeat / reg.dt ∧
    bath.kT * (pop.K * ((N : ℝ) * AlignmentArrow.orderParamSq pop.θ - 1)) ≤
      (cutBridge.run t).totalHeat / dt := by
  have hN1 : 1 ≤ N := by have := pop.hN; omega
  have hLiouv := AlignmentArrow.liouville_export hN1 sys reg
  have hCutHeat := AlignmentArrow.cutTime_alignment_heat_rate hN1
    chem.toWhole chem.toFiniteCut cutBridge pop.K pop.ω pop.θ hdt hCut
  exact ⟨hLiouv.2.2.2.2, hCutHeat.2⟩

end AlignmentLink

/-! ## Part 5: Countermodels (Injective Cut Has No Code; Native Blank Copies at Zero Heat) -/

section Countermodels

variable {Omega M : Type*} [Fintype Omega] [DecidableEq Omega] [Fintype M] [DecidableEq M]

/-- **Countermodel 1 (`injective_cut_no_collisions_no_code`):**
When the observation cut `R.obs : Omega → M` is injective (in particular when `|M| = |Omega|`
and `R.obs` is bijective — no dimensional collapse):
1. **No collisions:** `∀ w₁ w₂, R.obs w₁ = R.obs w₂ → w₁ = w₂`, equivalently
   `¬ ∃ w₁ w₂, w₁ ≠ w₂ ∧ R.obs w₁ = R.obs w₂`;
2. **No nontrivial collision classes (no code compression):** every collision class has size `≤ 1`
   (`¬ ∃ m : M, 1 < (collisionClass R.obs m).card`) and `collisionClass R.obs (R.obs w) = {w}`;
3. **Trivial kernel:** `(collisionKernel R.obs).r w₁ w₂ ↔ w₁ = w₂`;
4. **No reduction in cardinality:** `(codePartition R.obs).card = Fintype.card Omega`;
5. **Zero merge-count clock forever:** when `|M| = |Omega|` (with `Nonempty M`),
   `TimeFromReversibleWhole.cutTime R.toWhole R.toFiniteCut t = 0` for **every** step `t : ℕ`. -/
theorem injective_cut_no_collisions_no_code
    (R : ChemicalRegister Omega M)
    (hInj : Function.Injective R.obs) :
    (¬ ∃ w₁ w₂ : Omega, w₁ ≠ w₂ ∧ R.obs w₁ = R.obs w₂) ∧
    (∀ m : M, (collisionClass R.obs m).card ≤ 1) ∧
    (¬ ∃ m : M, 1 < (collisionClass R.obs m).card) ∧
    (∀ w : Omega, collisionClass R.obs (R.obs w) = {w}) ∧
    (∀ w₁ w₂ : Omega, (collisionKernel R.obs).r w₁ w₂ ↔ w₁ = w₂) ∧
    (codePartition R.obs).card = Fintype.card Omega ∧
    (Fintype.card M = Fintype.card Omega → ∀ [Nonempty M] (t : ℕ),
      TimeFromReversibleWhole.cutTime R.toWhole R.toFiniteCut t = 0) := by
  have hNoColl : ¬ ∃ w₁ w₂ : Omega, w₁ ≠ w₂ ∧ R.obs w₁ = R.obs w₂ := by
    rintro ⟨w₁, w₂, hne, heq⟩
    exact hne (hInj heq)
  have hSing : ∀ w : Omega, collisionClass R.obs (R.obs w) = {w} := by
    intro w
    ext x
    simp only [mem_collisionClass, Finset.mem_singleton]
    exact ⟨fun h => hInj h, fun h => by rw [h]⟩
  have hCardLeOne : ∀ m : M, (collisionClass R.obs m).card ≤ 1 := by
    intro m
    by_cases hm : m ∈ codeImage R.obs
    · obtain ⟨w, rfl⟩ := (mem_codeImage R.obs m).mp hm
      rw [hSing w, Finset.card_singleton]
    · have hempty : collisionClass R.obs m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        exact hm ((mem_codeImage R.obs m).mpr ⟨w, (mem_collisionClass R.obs m w).mp hw⟩)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le 1
  have hNoGtOne : ¬ ∃ m : M, 1 < (collisionClass R.obs m).card := by
    rintro ⟨m, hm⟩
    have hle := hCardLeOne m
    omega
  have hKer : ∀ w₁ w₂ : Omega, (collisionKernel R.obs).r w₁ w₂ ↔ w₁ = w₂ := fun w₁ w₂ =>
    ⟨fun h => hInj h, fun h => by rw [h]⟩
  have hPartCard : (codePartition R.obs).card = Fintype.card Omega := by
    rw [(codeWordCount_eq_card_image R.obs).1]
    unfold codeImage
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ]
  refine ⟨hNoColl, hCardLeOne, hNoGtOne, hSing, hKer, hPartCard, fun hCardEq _ t => ?_⟩
  unfold TimeFromReversibleWhole.cutTime TimeFromReversibleWhole.mergedBitsLower
  have hHistLe :
      TimeFromReversibleWhole.histCount R.toWhole R.toFiniteCut t ≤ Fintype.card M := by
    unfold TimeFromReversibleWhole.histCount TimeFromReversibleWhole.realizedHistories
    rw [hCardEq, ← Set.image_univ]
    calc
      (TimeFromReversibleWhole.history R.toWhole R.toFiniteCut t '' Set.univ).ncard
          ≤ (Set.univ : Set Omega).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Omega := by simp
  have hRawLe :
      Real.logb 2 (TimeFromReversibleWhole.histCount R.toWhole R.toFiniteCut t : ℝ) -
        Real.logb 2 (Fintype.card M : ℝ) ≤ 0 := by
    by_cases h0 : TimeFromReversibleWhole.histCount R.toWhole R.toFiniteCut t = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      have hM1 : (1 : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
      linarith [Real.logb_nonneg one_lt_two hM1]
    · have hPos : (0 : ℝ) < (TimeFromReversibleWhole.histCount R.toWhole R.toFiniteCut t : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hLeR :
          (TimeFromReversibleWhole.histCount R.toWhole R.toFiniteCut t : ℝ) ≤
            (Fintype.card M : ℝ) := by
        exact_mod_cast hHistLe
      linarith [Real.logb_le_logb_of_le one_lt_two hPos hLeR]
  exact max_eq_left hRawLe

/-- Concrete finite witness of Countermodel 1 on `Omega = Fin n`, `M = Fin n` (`1 ≤ n`,
`|M| = |Omega|`, `obs = id`): zero collisions, singleton classes, and `cutTime = 0` for all `t`. -/
theorem injective_cut_countermodel_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ R : ChemicalRegister (Fin n) (Fin n),
      Fintype.card (Fin n) = Fintype.card (Fin n) ∧
      (¬ ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧ R.obs w₁ = R.obs w₂) ∧
      (¬ ∃ m : Fin n, 1 < (collisionClass R.obs m).card) ∧
      (codePartition R.obs).card = n ∧
      (∀ t : ℕ, TimeFromReversibleWhole.cutTime R.toWhole R.toFiniteCut t = 0) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let R : ChemicalRegister (Fin n) (Fin n) := ⟨Equiv.refl (Fin n), id⟩
  have h := injective_cut_no_collisions_no_code R Function.injective_id
  refine ⟨R, rfl, h.1, h.2.2.1, ?_, h.2.2.2.2.2.2 rfl⟩
  simpa using h.2.2.2.2.2.1

/-- **Countermodel 2a (`native_blank_copies_at_zero_heat`):**
A daughter register prepared with a native blank (`Landauer.ProbDist.pointMass blank`) copies
**any** template code-word distribution `p` (even maximal entropy `uniform` on an arbitrarily
large alphabet `M`) at literally **zero heat** (`proc.heat = 0`). -/
theorem native_blank_copies_at_zero_heat (bath : Landauer.ThermalBath)
    (p : Landauer.ProbDist M) (blank : M) :
    ∃ proc : Landauer.ThermodynamicProcess (Ω := M × M) bath,
      proc.initial = p.prod (Landauer.ProbDist.pointMass blank) ∧
      proc.final = Landauer.ProbDist.copyDist p ∧
      proc.heat = 0 := by
  obtain ⟨proc, hInit, hFinal, hZero⟩ := WriteResetCycle.exists_zero_heat_write bath p id blank
  exact ⟨proc, hInit, hFinal.trans (codeReadoutJoint_id_eq_copyDist p), hZero⟩

/-- **Countermodel 2b (`native_blank_R_copies_zero_heat`):**
With `R` fresh native-blank daughter registers, copying `R` template words (from arbitrary
distributions `p : Fin R → ProbDist M`) admits a valid family of thermodynamic processes whose
total dissipated heat is identically `0`. -/
theorem native_blank_R_copies_zero_heat (bath : Landauer.ThermalBath) (R : ℕ)
    (p : Fin R → Landauer.ProbDist M) (blank : Fin R → M) :
    ∃ procs : Fin R → Landauer.ThermodynamicProcess (Ω := M × M) bath,
      (∀ k : Fin R, (procs k).initial = (p k).prod (Landauer.ProbDist.pointMass (blank k))) ∧
      (∀ k : Fin R, (procs k).final = Landauer.ProbDist.copyDist (p k)) ∧
      (∑ k : Fin R, (procs k).heat) = 0 := by
  choose procs hInit hFinal hZero using fun k : Fin R =>
    native_blank_copies_at_zero_heat bath (p k) (blank k)
  exact ⟨procs, hInit, hFinal, Finset.sum_eq_zero fun k _ => hZero k⟩

/-- **Sharp dichotomy (`copy_zero_heat_iff_native_blank`):**
Faithfully copying template distribution `p` into a daughter register with prior content `qM`
admits a zero-heat thermodynamic process **if and only if** `qM` is a native blank
(`∃ blank : M, qM = pointMass blank`). -/
theorem copy_zero_heat_iff_native_blank (bath : Landauer.ThermalBath)
    (p qM : Landauer.ProbDist M) :
    (∃ proc : Landauer.ThermodynamicProcess (Ω := M × M) bath,
      proc.initial = p.prod qM ∧
      proc.final = Landauer.ProbDist.copyDist p ∧
      proc.heat = 0) ↔
    ∃ blank : M, qM = Landauer.ProbDist.pointMass blank := by
  have h := (RecordRequiresErasure.write_free_only_onto_blank bath p qM id).2.1
  simpa [codeReadoutJoint_id_eq_copyDist] using h

/-- **Countermodel 3 (`uncoupled_cycles_no_alignment_bound`):**
Dropping attractive coupling (`K = 0`) among `N ≥ 1` autocatalytic cycles eliminates phase-space
contraction (`div F = 0` for all `θ`) and admits a zero-export, zero-heat registrar realization
(`AlignmentArrow.zero_coupling_no_arrow`). -/
theorem uncoupled_cycles_no_alignment_bound {N : ℕ} (hN : 1 ≤ N)
    (ω θ : Fin N → ℝ) (bath : Landauer.ThermalBath) {dt : ℝ} (hdt : 0 < dt) :
    AlignmentArrow.vecDiv (AlignmentArrow.kuramotoField 0 ω) θ = 0 ∧
    ∃ (sys : AlignmentArrow.LiouvilleKuramotoSystem 0 ω θ)
      (reg : AlignmentArrow.KuramotoRegistrarExport sys Bool bath),
      sys.dS_osc = 0 ∧ sys.dS_whole = 0 ∧ reg.dt = dt ∧ reg.run.totalHeat = 0 := by
  have h := AlignmentArrow.zero_coupling_no_arrow hN ω θ bath hdt
  obtain ⟨sys, reg, hosc, hwhole, hdtEq, _, htot⟩ := h.2.2.2
  exact ⟨h.2.1, sys, reg, hosc, hwhole, hdtEq, htot⟩

end Countermodels

end Unification.CodesFromCollisions

-- Audit coverage for every theorem in Unification.CodesFromCollisions
#print axioms Unification.CodesFromCollisions.ChemicalRegister.toFiniteCut_isCleanRecord
#print axioms Unification.CodesFromCollisions.mem_collisionClass
#print axioms Unification.CodesFromCollisions.mem_codeImage
#print axioms Unification.CodesFromCollisions.collisionClass_nonempty_iff
#print axioms Unification.CodesFromCollisions.disjoint_collisionClass
#print axioms Unification.CodesFromCollisions.collisionClass_injOn_codeImage
#print axioms Unification.CodesFromCollisions.collisionClass_card_gt_one_iff
#print axioms Unification.CodesFromCollisions.codePartition_isPartition
#print axioms Unification.CodesFromCollisions.same_codeClass_iff_collisionKernel
#print axioms Unification.CodesFromCollisions.codeWordCount_eq_card_image
#print axioms Unification.CodesFromCollisions.forced_collision_of_collapse
#print axioms Unification.CodesFromCollisions.chemicalCut_clock_and_export
#print axioms Unification.CodesFromCollisions.codeReadoutJoint_id_eq_copyDist
#print axioms Unification.CodesFromCollisions.codeWordDist_prob_eq_sum_collisionClass
#print axioms Unification.CodesFromCollisions.entropyBits_codeWordDist_eq_mutualInfoBits
#print axioms Unification.CodesFromCollisions.landauer_mul_entropyBits_eq
#print axioms Unification.CodesFromCollisions.copy_into_full_register_heat_ge_entropy
#print axioms Unification.CodesFromCollisions.copy_into_full_register_heat_ge_log_card
#print axioms Unification.CodesFromCollisions.copy_collision_codeWordDist_heat_pos
#print axioms Unification.CodesFromCollisions.binEntropyBits_eq_logb
#print axioms Unification.CodesFromCollisions.binEntropyBits_symm
#print axioms Unification.CodesFromCollisions.shannonEntropy_bernoulliDist
#print axioms Unification.CodesFromCollisions.entropyBits_bernoulliDist
#print axioms Unification.CodesFromCollisions.binEntropyBits_nonneg
#print axioms Unification.CodesFromCollisions.binEntropyBits_le_one
#print axioms Unification.CodesFromCollisions.binEntropyBits_pos
#print axioms Unification.CodesFromCollisions.entropyBits_errorPatternDist
#print axioms Unification.CodesFromCollisions.entropyBits_noisyCopyDist
#print axioms Unification.CodesFromCollisions.noisyCopyDist_prob_master
#print axioms Unification.CodesFromCollisions.entropyBits_bscJoint
#print axioms Unification.CodesFromCollisions.fstMarginal_bscJoint
#print axioms Unification.CodesFromCollisions.bsc_mutualInfoBits_bound
#print axioms Unification.CodesFromCollisions.ledger_error_threshold
#print axioms Unification.CodesFromCollisions.err_div_log_two_le_neg_logb_one_sub
#print axioms Unification.CodesFromCollisions.neg_logb_one_sub_le_binEntropyBits
#print axioms Unification.CodesFromCollisions.eigen_threshold_of_quasispecies
#print axioms Unification.CodesFromCollisions.ledger_threshold_implies_eigen_survival
#print axioms Unification.CodesFromCollisions.AutocatalyticCyclePopulation.contractionRate_eq
#print axioms Unification.CodesFromCollisions.alignment_contraction_bounds_copy_heat
#print axioms Unification.CodesFromCollisions.full_synchrony_contraction_bounds_copy_heat
#print axioms Unification.CodesFromCollisions.registrar_and_cutTime_alignment_chain
#print axioms Unification.CodesFromCollisions.injective_cut_no_collisions_no_code
#print axioms Unification.CodesFromCollisions.injective_cut_countermodel_witness
#print axioms Unification.CodesFromCollisions.native_blank_copies_at_zero_heat
#print axioms Unification.CodesFromCollisions.native_blank_R_copies_zero_heat
#print axioms Unification.CodesFromCollisions.copy_zero_heat_iff_native_blank
#print axioms Unification.CodesFromCollisions.uncoupled_cycles_no_alignment_bound
