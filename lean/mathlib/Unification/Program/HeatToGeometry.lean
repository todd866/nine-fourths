import Unification.Program.QuantumToHeat
import Unification.RegistrationHeat.Whole
import Unification.RegistrationHeat.WholeField
import Unification.RegistrationHeat.WholePrime

/-!
# Stage 2 (heat → geometry): the cuts of `Whole` advanced by registration ticks

Premises 0 and 33 of `docs/ONTOLOGY.md`, applied to the thermodynamics-to-gravity transition.
A sequence of cuts `W : Whole d A M` is driven by the selective `HeatStep β` stream emitted
by Stage 1 (`pointGeometryProgram`, `regionGeometryProgram`). Its internal state `n : ℕ` is
the cut index: it advances `n ↦ n + 1` **only** on a step where Stage 1 registered
(`h.registered`, i.e. `0 < h.surprisalHeat`, equivalently `0 < p < 1`), and stays at `n`
when no registration occurred. At each step it carries `h` forward and emits the `CutBook`
of the cut index `n'` reached.

**Proved.**
* `pointGeometryProgram_stateAfter`, `regionGeometryProgram_stateAfter`: after running any
  heat history `hs`, the cut index reached equals `registrationCount hs`.
* `pointGeometryProgram_stateAfter_zero_of_no_reg`,
  `regionGeometryProgram_stateAfter_zero_of_no_reg`: a history with no registration leaves
  the geometry at cut `0`.
* `pointGeometryProgram_stateReversible`, `regionGeometryProgram_stateReversible`: for every
  fixed input `h : HeatStep β`, the transition `n ↦ n + h.tick` is injective on `ℕ`.
  On a registering step (`h.registered`), `pointGeometryProgram_hasForwardArrow` and
  `regionGeometryProgram_hasForwardArrow` are structural embeddings of `Nat.succ` (`0` has
  no predecessor on `ℕ`, independent of `W`). On a non-registering step (`¬ h.registered`),
  `pointGeometryProgram_noForwardArrow_of_not_registered` proves there is no forward arrow
  (premise 0: no registration, no time).
* `pointGeometry_cut_books`, `regionGeometry_cut_books`: at every step `k` of a run and
  every frame `u`, with no assumptions beyond `Ball`, the emitted `CutBook` satisfies
  Landauer's identity `linksLost u = heat u - waste u`, `0 ≤ waste u`, and
  `linksLost u ≤ gained u ≤ heat u`.
* `pointGeometry_consequences`: under the named INPUTs `PointInputs` (`Whole.Area`,
  `Whole.Balanced`) and any sequence of heat histories `seq` whose registration count tends
  to infinity, the cuts `pointCutReached W (seq m)` reached by `pointGeometryProgram` satisfy
  all conclusions of `Whole.consequences` along the run: unique symmetric `T` read by the
  run's heats, `G + Λ g = 8πG T`, time-time order-face identity, Landauer floor in every
  reached cut and met in the limit, vanishing mutual information, unique blind reading at
  every reached cut costing nothing in the limit, nonnegative energy of `T` under
  `W.LinksHotter`, and unbounded single-cut error at every reached cut once `T` is not a
  multiple of the metric. (Note: `G + Λ g = 8πG T`, the order-face identity, and the
  `W.LinksHotter` clause state properties of the limiting tensor `T` determined by the run.)
* `pointGeometry_not_equation`: whenever the cuts shrink (`ℓ n → 0`) and a registering
  `HeatStep` exists, `pointGeometryProgram β W` equals no memoryless equation.
* `regionGeometry_field_equation`: over a four-dimensional region `U`, under the named
  INPUTs `FieldInputs` (`LinkField`, `Whole.Links`, `Whole.Balanced`) and any sequence of
  heat histories `seq` whose registration count tends to infinity, there exists a symmetric,
  conserved tensor field `T : Tensor 4` such that at every `p ∈ U` the cuts
  `regionCutReached W (seq m)` reached by `regionGeometryProgram` converge to `T` (via their
  matter heats) and to `G - Λ` (via their link deficits) in every rest frame, with
  `G + Λ g = 8πG T` and one `Λ` across `U`. Uniqueness is proved on `U`: at every `p ∈ U`,
  both the frame matrix `(inp.F p)ᵀ * atPoint p T * inp.F p` and the pointwise tensor
  `atPoint p T` itself are uniquely determined by the run's matter heats (hence on
  `U = Set.univ` this determines `T` everywhere; outside a proper subset `U ⊂ Vec 4`, `T`
  is not constrained by the cuts on `U`). (Note: symmetry, `divTensor = 0`, and the
  algebraic identity `G + Λ g = 8πG T` are statements about this limiting field `T`.)
* `fieldInputs_inhabited_dust`: inhabits `FieldInputs` (and `PointInputs`) using
  `Whole.dust_universe` (Einstein's static universe filled with prime-oscillator dust), so no
  hypothesis structure is vacuous.

**INPUT.** Every physical assumption is collected explicitly in `PointInputs` (`Whole.Area`,
`Whole.Balanced`) or `FieldInputs` (`LinkField`, `Whole.Links`, `Whole.Balanced`).

**Decoupling caveat.** `regionGeometryProgram` collapses each incoming `HeatStep β` to a
single global 1-bit registration indicator `h.tick ∈ {0, 1}`, advancing every point
`p : Vec 4` in lockstep. Under `hgrow`, `regionGeometry_field_equation` is subsequence
convergence along that spatially uniform tick index into a pre-given family `W`; Stage 2
does not use the heat magnitude, `bath.kT`, or conditional density matrices to derive
`(W p n).U`, `(W p n).ρ`, `(W p n).ℓ`, or point-dependent clock rates.

**READING.** The sequence of shrinking balls advanced by Stage 1's registration ticks is the
second stage of the bridge: unregistered steps do not advance the geometric cut, each finite
cut records Landauer's books, and the field equation emerges as the limit of the cuts
reached as the registration count grows without bound.
-/

namespace Unification.Program

open Unification.RegistrationCore Unification.Geometry Filter Topology Matrix
open Unification.Jacobson (minkowskiMatrix minkowskiTrace IsNull)
open Unification.EntanglementEquilibrium (IsRestFrame einstein_of_restFrame_contractions)
open CutEquilibrium (z0)
open EntropyFirstLaw (modEnergy)

noncomputable section

/-! ## Observable books emitted by one cut -/

/-- The thermodynamic and entanglement books of one cut of a `Whole d A M`. -/
structure CutBook (d : ℕ) where
  /-- Ball radius `ℓ` of this cut. -/
  radius : ℝ
  /-- Weight `w = areaDeficitCoefficient d ℓ` of this cut. -/
  weight : ℝ
  /-- Entanglement lost by the links in each frame. -/
  linksLost : (Fin d → ℝ) → ℝ
  /-- Entropy gained by the matter in each frame. -/
  gained : (Fin d → ℝ) → ℝ
  /-- Heat taken by the matter (over its temperature) in each frame. -/
  heat : (Fin d → ℝ) → ℝ
  /-- Waste (matter relative entropy + final mutual information) in each frame. -/
  waste : (Fin d → ℝ) → ℝ
  /-- Unbalanced heat of links and matter in each frame. -/
  unbalanced : (Fin d → ℝ) → ℝ
  /-- Entropy cost of the blind reading in each frame. -/
  readCost : (Fin d → ℝ) → ℝ
  /-- Final mutual information between links and matter in each frame. -/
  mutualInfo : (Fin d → ℝ) → ℝ

/-- Extract the cut-`n` books from a `Whole d A M`. -/
def CutBook.ofWhole {d : ℕ} {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] (W : Whole d A M) (n : ℕ) : CutBook d where
  radius := (W n).ℓ
  weight := W.w n
  linksLost := (W n).linksLost
  gained := (W n).gained
  heat := (W n).heat
  waste := (W n).waste
  unbalanced := (W n).unbalanced
  readCost := (W n).readCost
  mutualInfo u := CutStationarity.mutualInfo ((W n).after u)

/-- **THEOREM (Landauer books in every cut, zero assumptions).** For every cut `n` and every
frame `u`, `linksLost u = heat u - waste u`, `0 ≤ waste u`, and
`linksLost u ≤ gained u ≤ heat u`. -/
theorem CutBook.ofWhole_books {d : ℕ} {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] (W : Whole d A M) (n : ℕ) (u : Fin d → ℝ) :
    let b := CutBook.ofWhole W n
    b.linksLost u = b.heat u - b.waste u ∧
      0 ≤ b.waste u ∧
      b.linksLost u ≤ b.gained u ∧ b.gained u ≤ b.heat u :=
  ⟨(W n).books u, (W n).waste_nonneg u, (W n).gained_bounds u⟩

private theorem unique_symm_of_run_heat {d : ℕ} (hd : 2 ≤ d)
    {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    {W : Whole d A M}
    {ħ : ℝ} {T t : Matrix (Fin d) (Fin d) ℝ} {idx : ℕ → ℕ}
    (hT : W.Reads ħ T) (hgrow : Tendsto idx atTop atTop)
    (ht : t.IsSymm)
    (hlim : ∀ u, IsRestFrame u →
      Tendsto (fun m => ħ / (2 * Real.pi) * (CutBook.ofWhole W (idx m)).heat u /
        (CutBook.ofWhole W (idx m)).weight) atTop (𝓝 (u ⬝ᵥ (t *ᵥ u)))) :
    t = T := by
  have hdiff : ∀ u, IsRestFrame u → u ⬝ᵥ ((t - T) *ᵥ u) = 0 := by
    intro u hu
    have hTlim : Tendsto (fun m => ħ / (2 * Real.pi) * (CutBook.ofWhole W (idx m)).heat u /
        (CutBook.ofWhole W (idx m)).weight) atTop (𝓝 (u ⬝ᵥ (T *ᵥ u))) :=
      (tendsto_sub_nhds_zero_iff.mp (hT.2 u hu)).comp hgrow
    have heq := tendsto_nhds_unique (hlim u hu) hTlim
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero]
    exact heq
  have hzero := einstein_of_restFrame_contractions hd (ht.sub hT.1) 0 hdiff
  simp only [zero_smul, add_zero, sub_eq_zero] at hzero
  exact hzero

/-! ## Single-point Stage 2 program -/

section Point

variable {d : ℕ} {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- **Stage 2 program at one point.** Consumes a `HeatStep β` from Stage 1: advances the cut
index `n ↦ n + 1` iff Stage 1 registered (`0 < h.surprisalHeat`), leaving `n` unchanged
otherwise, and emits `(h, CutBook.ofWhole W n')`. -/
def pointGeometryProgram (β : Type*) [Fintype β] (W : Whole d A M) :
    Mealy ℕ (HeatStep β) (HeatStep β × CutBook d) where
  init := 0
  step n h :=
    let n' := n + h.tick
    (n', (h, CutBook.ofWhole W n'))

theorem pointGeometryProgram_stateReversible (β : Type*) [Fintype β] (W : Whole d A M) :
    (pointGeometryProgram β W).StateReversible :=
  fun _ _ _ h => Nat.add_right_cancel h

theorem pointGeometryProgram_reversible (β : Type*) [Fintype β] (W : Whole d A M) :
    (pointGeometryProgram β W).Reversible :=
  (pointGeometryProgram_stateReversible β W).reversible

/-- Structural forward-arrow witness: driven by a fixed **registering** input `h`
(`h.registered`), `pointGeometryProgram` steps by `n ↦ n + 1`, embedding `Nat.succ` into
`Metatime.InjectiveWhole` (`0` has no predecessor on `ℕ`, independent of `W`). -/
theorem pointGeometryProgram_hasForwardArrow {β : Type*} [Fintype β] (W : Whole d A M)
    (h : HeatStep β) (hreg : h.registered) :
    ((pointGeometryProgram β W).toInjectiveWhole
      (pointGeometryProgram_stateReversible β W) h).HasIntrinsicForwardArrow := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj 0
  simp only [Mealy.toInjectiveWhole, pointGeometryProgram, HeatStep.tick_of_registered hreg] at hn
  exact Nat.succ_ne_zero n hn

/-- On a non-registering input `h` (`¬ h.registered`), `pointGeometryProgram` does not
advance the cut index (`n ↦ n`), so there is no intrinsic forward arrow (premise 0: no
registration, no time). -/
theorem pointGeometryProgram_noForwardArrow_of_not_registered {β : Type*} [Fintype β]
    (W : Whole d A M) (h : HeatStep β) (hnot : ¬ h.registered) :
    ¬ ((pointGeometryProgram β W).toInjectiveWhole
      (pointGeometryProgram_stateReversible β W) h).HasIntrinsicForwardArrow := by
  intro harrow
  apply harrow
  intro n
  refine ⟨n, ?_⟩
  simp [Mealy.toInjectiveWhole, pointGeometryProgram, HeatStep.tick_of_not_registered hnot]

@[simp] theorem pointGeometryProgram_init (β : Type*) [Fintype β] (W : Whole d A M) :
    (pointGeometryProgram β W).init = 0 := rfl

@[simp] theorem pointGeometryProgram_step (β : Type*) [Fintype β] (W : Whole d A M)
    (n : ℕ) (h : HeatStep β) :
    (pointGeometryProgram β W).step n h = (n + h.tick, (h, CutBook.ofWhole W (n + h.tick))) := rfl

theorem pointGeometryProgram_runFrom_fst (β : Type*) [Fintype β] (W : Whole d A M)
    (n : ℕ) (hs : List (HeatStep β)) :
    ((pointGeometryProgram β W).runFrom n hs).2.map Prod.fst = hs := by
  induction hs generalizing n with
  | nil => rfl
  | cons h hs ih => simp only [Mealy.runFrom_cons, pointGeometryProgram_step, List.map_cons, ih]

/-- Running `pointGeometryProgram` preserves the incoming `HeatStep` stream in its first
output coordinate. -/
theorem pointGeometryProgram_run_fst (β : Type*) [Fintype β] (W : Whole d A M)
    (hs : List (HeatStep β)) :
    ((pointGeometryProgram β W).run hs).map Prod.fst = hs :=
  pointGeometryProgram_runFrom_fst β W 0 hs

theorem pointGeometryProgram_runFrom_state (β : Type*) [Fintype β] (W : Whole d A M)
    (n : ℕ) (hs : List (HeatStep β)) :
    ((pointGeometryProgram β W).runFrom n hs).1 = n + registrationCount hs := by
  induction hs generalizing n with
  | nil => simp
  | cons h hs ih =>
    simp only [Mealy.runFrom_cons, pointGeometryProgram_step, ih, registrationCount_cons]
    omega

/-- **THEOREM (Cut reached equals registration count).** After running any heat history `hs`,
`pointGeometryProgram`'s cut index equals `registrationCount hs`. -/
theorem pointGeometryProgram_stateAfter (β : Type*) [Fintype β] (W : Whole d A M)
    (hs : List (HeatStep β)) :
    (pointGeometryProgram β W).stateAfter hs = registrationCount hs := by
  unfold Mealy.stateAfter
  simpa using pointGeometryProgram_runFrom_state β W 0 hs

/-- **THEOREM (No registration, no cut advance).** A heat history with no registered step
leaves `pointGeometryProgram` at cut `0`. -/
theorem pointGeometryProgram_stateAfter_zero_of_no_reg (β : Type*) [Fintype β] (W : Whole d A M)
    (hs : List (HeatStep β)) (h0 : ∀ h ∈ hs, ¬ h.registered) :
    (pointGeometryProgram β W).stateAfter hs = 0 := by
  rw [pointGeometryProgram_stateAfter, registrationCount_eq_zero_of_all_not_registered h0]

theorem pointGeometryProgram_runFrom_getElem (β : Type*) [Fintype β] (W : Whole d A M)
    (n : ℕ) (hs : List (HeatStep β)) (k : ℕ) (hk : k < hs.length) :
    (((pointGeometryProgram β W).runFrom n hs).2[k]'(by rw [Mealy.runFrom_length]; exact hk)).2 =
      CutBook.ofWhole W (n + registrationCount (hs.take (k + 1))) := by
  induction hs generalizing n k with
  | nil => cases hk
  | cons h hs ih =>
    cases k with
    | zero =>
      simp [pointGeometryProgram_step]
    | succ k =>
      simp only [Mealy.runFrom_cons, pointGeometryProgram_step, List.getElem_cons_succ,
        List.take_succ_cons, registrationCount_cons]
      rw [ih (n + h.tick) k (by simpa using hk)]
      congr 1
      omega

/-- The `k`-th output of `pointGeometryProgram` on `hs` carries the `CutBook` of cut
`registrationCount (hs.take (k + 1))`. -/
theorem pointGeometryProgram_output_cut (β : Type*) [Fintype β] (W : Whole d A M)
    (hs : List (HeatStep β)) (k : ℕ) (hk : k < hs.length) :
    (((pointGeometryProgram β W).run hs)[k]'(by rw [Mealy.run_length]; exact hk)).2 =
      CutBook.ofWhole W (registrationCount (hs.take (k + 1))) := by
  change (((pointGeometryProgram β W).runFrom 0 hs).2[k]'(by rw [Mealy.runFrom_length]; exact hk)).2 = _
  simpa only [Nat.zero_add] using pointGeometryProgram_runFrom_getElem β W 0 hs k hk

/-- The cut reached by `pointGeometryProgram` after running `hs`. -/
def pointCutReached {β : Type*} [Fintype β] (W : Whole d A M) (hs : List (HeatStep β)) :
    CutBook d :=
  CutBook.ofWhole W ((pointGeometryProgram β W).stateAfter hs)

/-- On any nonempty history `hs`, `pointCutReached W hs` is the `CutBook` in the last output
emitted by `(pointGeometryProgram β W).run hs`. -/
theorem pointCutReached_eq_getLast {β : Type*} [Fintype β] (W : Whole d A M)
    {hs : List (HeatStep β)} (hne : hs ≠ []) :
    pointCutReached W hs =
      (((pointGeometryProgram β W).run hs).getLast
        (by intro h; apply hne; have := congrArg List.length h; simp at this; exact this)).2 := by
  have hlen : 0 < hs.length := List.length_pos_of_ne_nil hne
  have hlast_idx : hs.length - 1 < hs.length := by omega
  have hrun_len : ((pointGeometryProgram β W).run hs).length = hs.length := Mealy.run_length _ hs
  rw [List.getLast_eq_getElem]
  have hcut := pointGeometryProgram_output_cut β W hs (hs.length - 1) hlast_idx
  have hsub : hs.length - 1 + 1 = hs.length := by omega
  rw [hsub, List.take_length] at hcut
  simp only [hrun_len]
  rw [hcut, pointCutReached, pointGeometryProgram_stateAfter]

/-- **THEOREM (Landauer books in every emitted cut).** Every output emitted by
`pointGeometryProgram` obeys Landauer's books with no assumptions. -/
theorem pointGeometry_cut_books {β : Type*} [Fintype β] (W : Whole d A M)
    (hs : List (HeatStep β)) (k : ℕ) (hk : k < hs.length) (u : Fin d → ℝ) :
    let b := (((pointGeometryProgram β W).run hs)[k]'(by rw [Mealy.run_length]; exact hk)).2
    b.linksLost u = b.heat u - b.waste u ∧
      0 ≤ b.waste u ∧
      b.linksLost u ≤ b.gained u ∧ b.gained u ≤ b.heat u := by
  dsimp only
  rw [pointGeometryProgram_output_cut β W hs k hk]
  exact CutBook.ofWhole_books W (registrationCount (hs.take (k + 1))) u

/-- **NAMED INPUTS at one point** for the heat → geometry limit (`Whole.consequences`). -/
structure PointInputs (d : ℕ) {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] (W : Whole d A M) (ħ η : ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (Λ : ℝ) : Prop where
  hd : 2 ≤ d
  hħ : 0 < ħ
  hη : 0 < η
  hG : G.IsSymm
  /-- INPUT (premise 18 extended to small spheres): links lost match area deficit. -/
  area : W.Area η G Λ
  /-- INPUT (no numbered premise): heats of links and matter balance in the limit. -/
  balanced : W.Balanced

/-- **THEOREM (Stage 2 at one point: run-limit satisfies `Whole.consequences`).**
Under the named `PointInputs` and any sequence of heat histories `seq` whose registration
count (`(pointGeometryProgram β W).stateAfter (seq m)`) tends to infinity, let
`b m := pointCutReached W (seq m)` be the cut reached by the run. Then there exists a unique
symmetric tensor `T` such that:
1. `T` is the unique symmetric matrix read by the run's heats `ħ/(2π) * (b m).heat u / (b m).weight`
   in every rest frame as `m → ∞`, and obeys `G + Λ g = 8πG T` and the time-time order-face
   identity (algebraic relations on the limiting tensor `T`);
2. Landauer's floor holds in every reached cut `b m` and is met in the limit along `seq`;
3. mutual information per unit weight vanishes along `seq`;
4. at every reached cut `n m`, the blind reading is unique, leaves heat unchanged, costs at
   most waste, and its cost per unit weight vanishes along `seq`;
5. under `W.LinksHotter` (a property of the underlying `Whole`), `T` has nonnegative energy
   on all rest frames and null vectors;
6. once `T` is not a multiple of the metric, every single reached cut `b m` has unbounded
   heat error across rest frames. -/
theorem pointGeometry_consequences {β : Type*} [Fintype β] {W : Whole d A M} {ħ η : ℝ}
    {G : Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ}
    (inp : PointInputs d W ħ η G Λ) (seq : ℕ → List (HeatStep β))
    (hgrow : Tendsto (fun m => (pointGeometryProgram β W).stateAfter (seq m)) atTop atTop) :
    let n : ℕ → ℕ := fun m => (pointGeometryProgram β W).stateAfter (seq m)
    let b : ℕ → CutBook d := fun m => pointCutReached W (seq m)
    ∃ T : Matrix (Fin d) (Fin d) ℝ,
      ((∀ t, (t.IsSymm ∧ ∀ u, IsRestFrame u →
          Tendsto (fun m => ħ / (2 * Real.pi) * (b m).heat u / (b m).weight) atTop
            (𝓝 (u ⬝ᵥ (t *ᵥ u)))) ↔ t = T) ∧
        G + Λ • minkowskiMatrix d = Whole.α ħ η • T ∧
        ((d : ℝ) - 2) * G (z0 inp.hd) (z0 inp.hd) + minkowskiTrace G =
          Whole.α ħ η * (((d : ℝ) - 2) * T (z0 inp.hd) (z0 inp.hd) + minkowskiTrace T) - 2 * Λ) ∧
      ((∀ m u, (b m).linksLost u ≤ (b m).gained u ∧ (b m).gained u ≤ (b m).heat u) ∧
        ∀ u, IsRestFrame u →
          Tendsto (fun m => ((b m).heat u - (b m).linksLost u) / (b m).weight) atTop (𝓝 0)) ∧
      (∀ u, IsRestFrame u →
        Tendsto (fun m => (b m).mutualInfo u / (b m).weight) atTop (𝓝 0)) ∧
      ((∀ m u, (∀ read, Ball.Blind (W (n m)).ρ read → read ((W (n m)).matter u).mat = ((W (n m)).seen u).mat) ∧
        modEnergy (W (n m)).ρ ((W (n m)).seen u) - modEnergy (W (n m)).ρ (W (n m)).ρ = (b m).heat u ∧
        0 ≤ (b m).readCost u ∧ (b m).readCost u ≤ (b m).waste u) ∧
        ∀ u, IsRestFrame u →
          Tendsto (fun m => (b m).readCost u / (b m).weight) atTop (𝓝 0)) ∧
      (W.LinksHotter → (∀ u, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u)) ∧
        ∀ k, IsNull k → 0 ≤ k ⬝ᵥ (T *ᵥ k)) ∧
      ((¬ ∃ c : ℝ, T = c • minkowskiMatrix d) →
        ∀ m C, ∃ u, IsRestFrame u ∧
          C < |ħ / (2 * Real.pi) * (b m).heat u / (b m).weight - u ⬝ᵥ (T *ᵥ u)|) := by
  dsimp only
  obtain ⟨T, ⟨hreads, hein, hord⟩, ⟨hfloor, hland⟩, hmi, ⟨hblind, hrc⟩, hhot, hnocut⟩ :=
    Whole.consequences inp.hd inp.hħ inp.hη inp.hG inp.area inp.balanced
  have hTreads : W.Reads ħ T := (hreads T).mpr rfl
  refine ⟨T, ⟨fun t => ⟨fun ⟨ht, hlim⟩ => unique_symm_of_run_heat inp.hd hTreads hgrow ht hlim,
      fun heq => by
        subst heq
        exact ⟨hTreads.1, fun u hu => (tendsto_sub_nhds_zero_iff.mp (hTreads.2 u hu)).comp hgrow⟩⟩,
    hein, hord⟩,
    ⟨fun m u => hfloor _ u, fun u hu => (hland u hu).comp hgrow⟩,
    fun u hu => (hmi u hu).comp hgrow,
    ⟨fun m u => hblind _ u, fun u hu => (hrc u hu).comp hgrow⟩,
    hhot,
    fun hnot m C => hnocut hnot _ C⟩

/-- Whenever the cuts shrink (`ℓ n → 0`) and `h` is a registering `HeatStep`,
`pointGeometryProgram β W` is not a memoryless equation: repeated copies of `h` advance the
cut index and emit strictly shrinking radii on the same input `h`. -/
theorem pointGeometry_not_equation {β : Type*} [Fintype β] (W : Whole d A M)
    (h : HeatStep β) (hreg : h.registered)
    (hsmall : Tendsto (fun n => (W n).ℓ) atTop (𝓝 0)) :
    ¬ IsEquation (pointGeometryProgram β W) := by
  rintro ⟨f, hf⟩
  have hev := hsmall.eventually (gt_mem_nhds (W 1).ℓ_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hlt : (W (N + 2)).ℓ < (W 1).ℓ := hN (N + 2) (by omega)
  set xs := List.replicate (N + 2) h with hxs
  have hrep : ∀ k : ℕ, registrationCount (List.replicate k h) = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, registrationCount_cons, HeatStep.tick_of_registered hreg, ih]
      omega
  have h0 : (((pointGeometryProgram β W).run xs)[0]'(by rw [Mealy.run_length]; simp [hxs])).2.radius =
      (W 1).ℓ := by
    rw [pointGeometryProgram_output_cut β W xs 0 (by simp [hxs])]
    simp only [hxs, List.take_replicate, min_eq_left (by omega : 1 ≤ N + 2), hrep]
    rfl
  have h1 : (((pointGeometryProgram β W).run xs)[N + 1]'(by rw [Mealy.run_length]; simp [hxs])).2.radius =
      (W (N + 2)).ℓ := by
    rw [pointGeometryProgram_output_cut β W xs (N + 1) (by simp [hxs])]
    simp only [hxs, List.take_replicate, min_eq_left (by omega : N + 2 ≤ N + 2), hrep]
    rfl
  have heq0 : (((pointGeometryProgram β W).run xs)[0]'(by rw [Mealy.run_length]; simp [hxs])) = f h := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by rw [Mealy.run_length]; simp [hxs]), hf xs]
    simp [hxs]
  have heq1 : (((pointGeometryProgram β W).run xs)[N + 1]'(by rw [Mealy.run_length]; simp [hxs])) = f h := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by rw [Mealy.run_length]; simp [hxs]), hf xs]
    simp [hxs]
  rw [heq0] at h0
  rw [heq1] at h1
  linarith

end Point

/-! ## Four-dimensional region Stage 2 program -/

section Region

variable {A M : Vec 4 → ℕ → Type*} [∀ p n, Fintype (A p n)] [∀ p n, DecidableEq (A p n)]
  [∀ p n, Fintype (M p n)] [∀ p n, DecidableEq (M p n)]

/-- **Stage 2 program over a four-dimensional chart.** Consumes a `HeatStep β` from Stage 1:
advances the cut index `n ↦ n + 1` iff Stage 1 registered (`0 < h.surprisalHeat`), and emits
`(h, fun p => CutBook.ofWhole (W p) n')`. -/
def regionGeometryProgram (β : Type*) [Fintype β] (W : ∀ p, Whole 4 (A p) (M p)) :
    Mealy ℕ (HeatStep β) (HeatStep β × (Vec 4 → CutBook 4)) where
  init := 0
  step n h :=
    let n' := n + h.tick
    (n', (h, fun p => CutBook.ofWhole (W p) n'))

theorem regionGeometryProgram_stateReversible (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) :
    (regionGeometryProgram β W).StateReversible :=
  fun _ _ _ h => Nat.add_right_cancel h

theorem regionGeometryProgram_reversible (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) :
    (regionGeometryProgram β W).Reversible :=
  (regionGeometryProgram_stateReversible β W).reversible

/-- Structural forward-arrow witness: driven by a fixed registering input `h`,
`regionGeometryProgram` steps by `n ↦ n + 1`, embedding `Nat.succ` (`0` has no predecessor
on `ℕ`, independent of `W`). -/
theorem regionGeometryProgram_hasForwardArrow {β : Type*} [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (h : HeatStep β) (hreg : h.registered) :
    ((regionGeometryProgram β W).toInjectiveWhole
      (regionGeometryProgram_stateReversible β W) h).HasIntrinsicForwardArrow := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj 0
  simp only [Mealy.toInjectiveWhole, regionGeometryProgram, HeatStep.tick_of_registered hreg] at hn
  exact Nat.succ_ne_zero n hn

theorem regionGeometryProgram_noForwardArrow_of_not_registered {β : Type*} [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (h : HeatStep β) (hnot : ¬ h.registered) :
    ¬ ((regionGeometryProgram β W).toInjectiveWhole
      (regionGeometryProgram_stateReversible β W) h).HasIntrinsicForwardArrow := by
  intro harrow
  apply harrow
  intro n
  refine ⟨n, ?_⟩
  simp [Mealy.toInjectiveWhole, regionGeometryProgram, HeatStep.tick_of_not_registered hnot]

@[simp] theorem regionGeometryProgram_init (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) :
    (regionGeometryProgram β W).init = 0 := rfl

@[simp] theorem regionGeometryProgram_step (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (n : ℕ) (h : HeatStep β) :
    (regionGeometryProgram β W).step n h =
      (n + h.tick, (h, fun p => CutBook.ofWhole (W p) (n + h.tick))) := rfl

theorem regionGeometryProgram_runFrom_fst (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (n : ℕ) (hs : List (HeatStep β)) :
    ((regionGeometryProgram β W).runFrom n hs).2.map Prod.fst = hs := by
  induction hs generalizing n with
  | nil => rfl
  | cons h hs ih => simp only [Mealy.runFrom_cons, regionGeometryProgram_step, List.map_cons, ih]

theorem regionGeometryProgram_run_fst (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (hs : List (HeatStep β)) :
    ((regionGeometryProgram β W).run hs).map Prod.fst = hs :=
  regionGeometryProgram_runFrom_fst β W 0 hs

theorem regionGeometryProgram_runFrom_state (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (n : ℕ) (hs : List (HeatStep β)) :
    ((regionGeometryProgram β W).runFrom n hs).1 = n + registrationCount hs := by
  induction hs generalizing n with
  | nil => simp
  | cons h hs ih =>
    simp only [Mealy.runFrom_cons, regionGeometryProgram_step, ih, registrationCount_cons]
    omega

/-- **THEOREM (Cut reached over chart equals registration count).** -/
theorem regionGeometryProgram_stateAfter (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (hs : List (HeatStep β)) :
    (regionGeometryProgram β W).stateAfter hs = registrationCount hs := by
  unfold Mealy.stateAfter
  simpa using regionGeometryProgram_runFrom_state β W 0 hs

/-- **THEOREM (No registration, no cut advance over chart).** -/
theorem regionGeometryProgram_stateAfter_zero_of_no_reg (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (hs : List (HeatStep β))
    (h0 : ∀ h ∈ hs, ¬ h.registered) :
    (regionGeometryProgram β W).stateAfter hs = 0 := by
  rw [regionGeometryProgram_stateAfter, registrationCount_eq_zero_of_all_not_registered h0]

theorem regionGeometryProgram_runFrom_getElem (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (n : ℕ) (hs : List (HeatStep β))
    (k : ℕ) (hk : k < hs.length) :
    (((regionGeometryProgram β W).runFrom n hs).2[k]'(by rw [Mealy.runFrom_length]; exact hk)).2 =
      fun p => CutBook.ofWhole (W p) (n + registrationCount (hs.take (k + 1))) := by
  induction hs generalizing n k with
  | nil => cases hk
  | cons h hs ih =>
    cases k with
    | zero => simp [regionGeometryProgram_step]
    | succ k =>
      simp only [Mealy.runFrom_cons, regionGeometryProgram_step, List.getElem_cons_succ,
        List.take_succ_cons, registrationCount_cons]
      rw [ih (n + h.tick) k (by simpa using hk)]
      funext p
      congr 1
      omega

theorem regionGeometryProgram_output_cut (β : Type*) [Fintype β]
    (W : ∀ p, Whole 4 (A p) (M p)) (hs : List (HeatStep β)) (k : ℕ) (hk : k < hs.length) :
    (((regionGeometryProgram β W).run hs)[k]'(by rw [Mealy.run_length]; exact hk)).2 =
      fun p => CutBook.ofWhole (W p) (registrationCount (hs.take (k + 1))) := by
  change (((regionGeometryProgram β W).runFrom 0 hs).2[k]'(by rw [Mealy.runFrom_length]; exact hk)).2 = _
  simpa only [Nat.zero_add] using regionGeometryProgram_runFrom_getElem β W 0 hs k hk

/-- The field of cut books reached by `regionGeometryProgram` after running `hs`. -/
def regionCutReached {β : Type*} [Fintype β] (W : ∀ p, Whole 4 (A p) (M p))
    (hs : List (HeatStep β)) : Vec 4 → CutBook 4 :=
  fun p => CutBook.ofWhole (W p) ((regionGeometryProgram β W).stateAfter hs)

/-- On any nonempty history `hs`, `regionCutReached W hs` equals the field of cut books in
the last output emitted by `(regionGeometryProgram β W).run hs`. -/
theorem regionCutReached_eq_getLast {β : Type*} [Fintype β] (W : ∀ p, Whole 4 (A p) (M p))
    {hs : List (HeatStep β)} (hne : hs ≠ []) :
    regionCutReached W hs =
      (((regionGeometryProgram β W).run hs).getLast
        (by intro h; apply hne; have := congrArg List.length h; simp at this; exact this)).2 := by
  have hlen : 0 < hs.length := List.length_pos_of_ne_nil hne
  have hlast_idx : hs.length - 1 < hs.length := by omega
  have hrun_len : ((regionGeometryProgram β W).run hs).length = hs.length := Mealy.run_length _ hs
  rw [List.getLast_eq_getElem]
  have hcut := regionGeometryProgram_output_cut β W hs (hs.length - 1) hlast_idx
  have hsub : hs.length - 1 + 1 = hs.length := by omega
  rw [hsub, List.take_length] at hcut
  simp only [hrun_len]
  rw [hcut]
  unfold regionCutReached
  rw [regionGeometryProgram_stateAfter]

/-- **THEOREM (Landauer books in every emitted cut across the chart, zero assumptions).** -/
theorem regionGeometry_cut_books {β : Type*} [Fintype β] (W : ∀ p, Whole 4 (A p) (M p))
    (hs : List (HeatStep β)) (k : ℕ) (hk : k < hs.length) (p : Vec 4) (u : Fin 4 → ℝ) :
    let b := (((regionGeometryProgram β W).run hs)[k]'(by rw [Mealy.run_length]; exact hk)).2 p
    b.linksLost u = b.heat u - b.waste u ∧
      0 ≤ b.waste u ∧
      b.linksLost u ≤ b.gained u ∧ b.gained u ≤ b.heat u := by
  dsimp only
  rw [regionGeometryProgram_output_cut β W hs k hk]
  exact CutBook.ofWhole_books (W p) (registrationCount (hs.take (k + 1))) u

/-- **NAMED INPUTS on a four-dimensional region `U`** for `field_equation_of_links`. -/
structure FieldInputs (U : Set (Vec 4)) (W : ∀ p, Whole 4 (A p) (M p)) where
  /-- INPUT (premises 1, 6, 18 + additivity & smoothness): link count across surface elements. -/
  S : LinkCone.LinkField
  /-- Units: Planck constant `ħ > 0` and entanglement per unit area `η > 0`. -/
  ħ : ℝ
  η : ℝ
  hħ : 0 < ħ
  hη : 0 < η
  /-- INPUT (no numbered premise): one cosmological constant `Λ` serving every point of `U`. -/
  Λ : ℝ
  /-- Choice of unit view at each point (always exists by `LinkField.exists_frame`). -/
  F : Vec 4 → Matrix (Fin 4) (Fin 4) ℝ
  view : ∀ p ∈ U, S.Frame η p (F p)
  /-- INPUT (premise 18 extended to small spheres + equal volume): what leaves links no longer
  crosses the sphere. -/
  links : ∀ p ∈ U,
    (W p).Links η ((F p)ᵀ * atPoint p (Curvature.einsteinTrace (S.metric hη)) * F p)
      (S.ruleAt p (F p)) Λ
  /-- INPUT (no numbered premise): heats of links and matter balance in the limit. -/
  balanced : ∀ p ∈ U, (W p).Balanced

/-- Extract `PointInputs` at any point `p ∈ U` from `FieldInputs`. -/
theorem FieldInputs.pointInputs {U : Set (Vec 4)} {W : ∀ p, Whole 4 (A p) (M p)}
    (inp : FieldInputs U W) {p : Vec 4} (hp : p ∈ U) :
    PointInputs 4 (W p) inp.ħ inp.η
      ((inp.F p)ᵀ * atPoint p (Curvature.einsteinTrace (inp.S.metric inp.hη)) * inp.F p) inp.Λ where
  hd := by norm_num
  hħ := inp.hħ
  hη := inp.hη
  hG := Whole.frame_symm (Whole.einsteinTrace_symm (inp.S.metric inp.hη)) p (inp.F p)
  area := Whole.area_of_links inp.hη (LinkCone.LinkField.counts_area (inp.view p hp)) (inp.links p hp)
  balanced := inp.balanced p hp

private theorem atPoint_eq_of_frame_eq {F A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hdet : IsUnit F.det) (h : Fᵀ * A * F = Fᵀ * B * F) : A = B := by
  have hF : IsUnit F := (Matrix.isUnit_iff_isUnit_det F).mpr hdet
  have hFT : IsUnit Fᵀ := (Matrix.isUnit_iff_isUnit_det Fᵀ).mpr (by rwa [Matrix.det_transpose])
  exact hFT.mul_left_cancel (hF.mul_right_cancel h)

/-- **THEOREM (Stage 2 over a chart: run-limit field equation with one `Λ` and conserved `T`).**
Under the named `FieldInputs` and any sequence of heat histories `seq` whose registration
count (`(regionGeometryProgram β W).stateAfter (seq m)`) tends to infinity, let
`b m := regionCutReached W (seq m)` be the cut field reached by the run. Then there exists a
symmetric, conserved tensor field `T : Tensor 4` such that:
* at every `p ∈ U`, the run's reached cuts `b m p` uniquely determine the frame matrix
  `(inp.F p)ᵀ * atPoint p T * inp.F p` via their matter heats in every rest frame as `m → ∞`;
* at every `p ∈ U`, `atPoint p T` itself is uniquely determined among all symmetric tensor
  fields whose frame matrices are read by the run's matter heats on `U` (because `inp.F p`
  is invertible by `inp.view p hp`); on `U = Set.univ` this uniquely fixes `T` everywhere,
  whereas outside a proper subset `U ⊂ Vec 4`, `T` is not constrained by the cuts on `U`;
* at every `p ∈ U` and rest frame `u`, the link deficit `(b m p).linksLost u / (inp.η * (b m p).weight)`
  converges to `u ⬝ᵥ (G_p *ᵥ u) - inp.Λ` as `m → ∞`;
* `G + Λ g = 8πG T` holds at every `p ∈ U` with Newton's constant `1/(4ħη)` and one `Λ`.
(Note: `T.IsSymm`, `divTensor = 0`, and the algebraic identity `G + Λ g = 8πG T` are
statements about this limiting tensor field `T`.) -/
theorem regionGeometry_field_equation {β : Type*} [Fintype β] {U : Set (Vec 4)}
    {W : ∀ p, Whole 4 (A p) (M p)} (inp : FieldInputs U W)
    (seq : ℕ → List (HeatStep β))
    (hgrow : Tendsto (fun m => (regionGeometryProgram β W).stateAfter (seq m)) atTop atTop) :
    let b : ℕ → Vec 4 → CutBook 4 := fun m => regionCutReached W (seq m)
    ∃ T : Tensor 4, T.IsSymm ∧ (∀ a, divTensor (inp.S.metric inp.hη) T a = 0) ∧
      (∀ p ∈ U, ∀ t, (t.IsSymm ∧ ∀ u, IsRestFrame u →
          Tendsto (fun m => inp.ħ / (2 * Real.pi) * (b m p).heat u / (b m p).weight) atTop
            (𝓝 (u ⬝ᵥ (t *ᵥ u)))) ↔
        t = (inp.F p)ᵀ * atPoint p T * inp.F p) ∧
      (∀ p ∈ U, ∀ T' : Tensor 4, T'.IsSymm →
        (∀ u, IsRestFrame u →
          Tendsto (fun m => inp.ħ / (2 * Real.pi) * (b m p).heat u / (b m p).weight) atTop
            (𝓝 (u ⬝ᵥ (((inp.F p)ᵀ * atPoint p T' * inp.F p) *ᵥ u)))) →
        atPoint p T' = atPoint p T) ∧
      (∀ p ∈ U, ∀ u, IsRestFrame u →
        Tendsto (fun m => (b m p).linksLost u / (inp.η * (b m p).weight)) atTop
          (𝓝 (u ⬝ᵥ (((inp.F p)ᵀ * atPoint p (Curvature.einsteinTrace (inp.S.metric inp.hη)) *
            inp.F p) *ᵥ u) - inp.Λ))) ∧
      ∀ p ∈ U, ∀ a c,
        ev p (Curvature.einsteinTrace (inp.S.metric inp.hη) a c) +
          inp.Λ * ev p ((inp.S.metric inp.hη).g a c) =
        8 * Real.pi * Unification.Jacobson.newtonG inp.ħ inp.η * ev p (T a c) := by
  dsimp only
  obtain ⟨T, hTsymm, hdiv, hreads, hfield⟩ :=
    field_equation_of_links inp.S inp.hħ inp.hη W inp.F inp.view inp.links inp.balanced
  have hframe_uniq : ∀ p ∈ U, ∀ t, (t.IsSymm ∧ ∀ u, IsRestFrame u →
        Tendsto (fun m => inp.ħ / (2 * Real.pi) * (regionCutReached W (seq m) p).heat u /
          (regionCutReached W (seq m) p).weight) atTop (𝓝 (u ⬝ᵥ (t *ᵥ u)))) ↔
      t = (inp.F p)ᵀ * atPoint p T * inp.F p := by
    intro p hp t
    have hTp : (W p).Reads inp.ħ ((inp.F p)ᵀ * atPoint p T * inp.F p) := (hreads p hp _).mpr rfl
    constructor
    · rintro ⟨ht, hlim⟩
      exact unique_symm_of_run_heat (by norm_num) hTp hgrow ht hlim
    · intro heq
      subst heq
      exact ⟨hTp.1, fun u hu => (tendsto_sub_nhds_zero_iff.mp (hTp.2 u hu)).comp hgrow⟩
  refine ⟨T, hTsymm, hdiv, hframe_uniq, ?_, ?_, hfield⟩
  · intro p hp T' hT'symm hlim
    have hmat_eq : (inp.F p)ᵀ * atPoint p T' * inp.F p = (inp.F p)ᵀ * atPoint p T * inp.F p :=
      (hframe_uniq p hp _).mp ⟨Whole.frame_symm hT'symm p (inp.F p), hlim⟩
    exact atPoint_eq_of_frame_eq (inp.view p hp).1 hmat_eq
  · intro p hp u hu
    have harea := ((inp.pointInputs hp).area u hu).comp hgrow
    have hsub : Tendsto (fun _ : ℕ => u ⬝ᵥ (((inp.F p)ᵀ *
        atPoint p (Curvature.einsteinTrace (inp.S.metric inp.hη)) * inp.F p) *ᵥ u) - inp.Λ)
        atTop (𝓝 (u ⬝ᵥ (((inp.F p)ᵀ *
        atPoint p (Curvature.einsteinTrace (inp.S.metric inp.hη)) * inp.F p) *ᵥ u) - inp.Λ)) :=
      tendsto_const_nhds
    have hlim := hsub.sub harea
    rw [sub_zero] at hlim
    refine hlim.congr fun m => ?_
    change u ⬝ᵥ (((inp.F p)ᵀ * atPoint p (Curvature.einsteinTrace (inp.S.metric inp.hη)) *
      inp.F p) *ᵥ u) - inp.Λ -
      (u ⬝ᵥ (((inp.F p)ᵀ * atPoint p (Curvature.einsteinTrace (inp.S.metric inp.hη)) *
      inp.F p) *ᵥ u) - inp.Λ - (regionCutReached W (seq m) p).linksLost u /
        (inp.η * (regionCutReached W (seq m) p).weight)) = _
    ring

end Region

/-! ## Inhabitation: Einstein's static universe filled with prime-oscillator dust -/

/-- **THEOREM (Inhabitation of `FieldInputs` and `PointInputs`).** For any nonempty finite
set of primes `P`, any `N ≥ 1`, any coldness `β > 0`, and any radius `a ≠ 0`, `FieldInputs`
is inhabited on the entire chart `Set.univ` by `Whole.dust_universe` (Einstein's static
universe with prime-oscillator dust). -/
theorem fieldInputs_inhabited_dust {P : Finset Nat.Primes} (hP : P.Nonempty) {N : ℕ} (hN : 1 ≤ N)
    {β : ℝ} (hβ : 0 < β) {a : ℝ} (ha : a ≠ 0) :
    ∃ (W : Vec 4 → Whole 4 (fun _ => FoldThermo.Config P N) (fun _ => FoldThermo.Config P N))
      (inp : FieldInputs Set.univ W),
      inp.ħ = 1 ∧ inp.η = 1 ∧ inp.Λ = 1 / a ^ 2 := by
  obtain ⟨S, F, W, _, _, h⟩ := Whole.dust_universe hP hN hβ ha
  refine ⟨W,
    { S := S
      ħ := 1
      η := 1
      hħ := one_pos
      hη := one_pos
      Λ := 1 / a ^ 2
      F := F
      view := fun p _ => (h p).1
      links := fun p _ => (h p).2.1
      balanced := fun p _ => (h p).2.2.1 },
    rfl, rfl, rfl⟩

end

end Unification.Program

#print axioms Unification.Program.CutBook.ofWhole_books
#print axioms Unification.Program.pointGeometryProgram_stateAfter
#print axioms Unification.Program.pointGeometryProgram_stateAfter_zero_of_no_reg
#print axioms Unification.Program.pointGeometryProgram_hasForwardArrow
#print axioms Unification.Program.pointGeometryProgram_noForwardArrow_of_not_registered
#print axioms Unification.Program.pointCutReached_eq_getLast
#print axioms Unification.Program.pointGeometry_cut_books
#print axioms Unification.Program.pointGeometry_consequences
#print axioms Unification.Program.pointGeometry_not_equation
#print axioms Unification.Program.regionGeometryProgram_stateAfter
#print axioms Unification.Program.regionGeometryProgram_stateAfter_zero_of_no_reg
#print axioms Unification.Program.regionCutReached_eq_getLast
#print axioms Unification.Program.regionGeometry_cut_books
#print axioms Unification.Program.regionGeometry_field_equation
#print axioms Unification.Program.fieldInputs_inhabited_dust
