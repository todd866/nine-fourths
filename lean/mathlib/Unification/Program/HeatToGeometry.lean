import Unification.Program.NotEquation
import Unification.RegistrationHeat.Whole
import Unification.RegistrationHeat.WholeField
import Unification.RegistrationHeat.WholePrime

/-!
# Stage 2 (heat → geometry): the cuts of `Whole` as a program over metatime

Premise 33 of `docs/ONTOLOGY.md`, applied to the thermodynamics-to-gravity transition.
A sequence of cuts `W : Whole d A M` is read as a stateful, state-reversible program over
metatime (`pointGeometryProgram`, `regionGeometryProgram`): internal state `n : ℕ` advances
`n ↦ n + 1` (carrying an intrinsic forward arrow of metatime via `Metatime.InjectiveWhole`,
with no clock), emitting at step `n` the heat and entanglement books `CutBook` of cut `n`.

**Proved.**
* `pointGeometryProgram_stateReversible`, `pointGeometryProgram_hasForwardArrow`,
  `regionGeometryProgram_stateReversible`, `regionGeometryProgram_hasForwardArrow`: advancing
  through cuts in metatime is state-reversible and carries an intrinsic forward arrow
  (`0` has no predecessor).
* `pointGeometry_cut_books`, `regionGeometry_cut_books`: at every cut `n` and every frame `u`,
  with no assumptions beyond `Ball`, the emitted books satisfy Landauer's identity
  `linksLost u = heat u - waste u`, `0 ≤ waste u`, and `linksLost u ≤ gained u ≤ heat u`.
* `pointGeometry_consequences`: under the named INPUTs `PointInputs` (`Whole.Area`,
  `Whole.Balanced`), the limit of the program's outputs along metatime satisfies the full
  conclusions of `Whole.consequences` (unique symmetric `T`, `G + Λ g = 8πG T`, Landauer
  floor met in the limit, vanishing mutual information, unique blind reading costing nothing
  in the limit, and no finite cut sufficient when `T` is not a multiple of the metric).
* `pointGeometry_not_equation`: whenever the cuts shrink (`ℓ n → 0`), the single-point cut
  program on `Unit` equals no memoryless equation.
* `regionGeometry_field_equation`: over a four-dimensional region `U`, under the named
  INPUTs `FieldInputs` (`LinkField`, `Whole.Links`, `Whole.Balanced`), the limit of the
  program's outputs along metatime gives a unique symmetric, conserved tensor field `T` with
  `G + Λ g = 8πG T` and one `Λ` across `U` (`field_equation_of_links`), plus `Whole.consequences`
  at every point.
* `fieldInputs_inhabited_dust`: inhabits `FieldInputs` (and `PointInputs`) using
  `Whole.dust_universe` (Einstein's static universe filled with prime-oscillator dust), so no
  hypothesis structure is vacuous.

**INPUT.** Every physical assumption is collected explicitly in `PointInputs` (`Whole.Area`,
`Whole.Balanced`) or `FieldInputs` (`LinkField`, `Whole.Links`, `Whole.Balanced`).

**READING.** The sequence of shrinking balls over metatime is the second stage of the
bridge: each finite cut records Landauer's books, while the field equation emerges only as
the limit of the program's output sequence.
-/

namespace Unification.Program

open Unification.RegistrationCore Unification.Geometry Filter Topology Matrix
open Unification.Jacobson (minkowskiMatrix minkowskiTrace IsNull)
open Unification.EntanglementEquilibrium (IsRestFrame)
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

/-! ## Single-point Stage 2 program -/

section Point

variable {d : ℕ} {A M : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, DecidableEq (A n)]
  [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]

/-- **Stage 2 program at one point.** Advances metatime `n ↦ n + 1` on each incoming packet
`x : γ` (carried forward unchanged for composition with Stage 1) and emits cut `n`'s books. -/
def pointGeometryProgram (γ : Type*) (W : Whole d A M) : Mealy ℕ γ (γ × CutBook d) where
  init := 0
  step n x := (n + 1, (x, CutBook.ofWhole W n))

theorem pointGeometryProgram_stateReversible (γ : Type*) (W : Whole d A M) :
    (pointGeometryProgram γ W).StateReversible :=
  fun _ _ _ h => Nat.succ.inj h

theorem pointGeometryProgram_reversible (γ : Type*) (W : Whole d A M) :
    (pointGeometryProgram γ W).Reversible :=
  (pointGeometryProgram_stateReversible γ W).reversible

/-- Driven by any fixed input `x`, advancing cuts in metatime is an `InjectiveWhole` with an
intrinsic forward arrow (`0` has no predecessor). -/
theorem pointGeometryProgram_hasForwardArrow {γ : Type*} (W : Whole d A M) (x : γ) :
    ((pointGeometryProgram γ W).toInjectiveWhole (pointGeometryProgram_stateReversible γ W) x).HasIntrinsicForwardArrow := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj 0
  exact Nat.succ_ne_zero n hn

@[simp] theorem pointGeometryProgram_init (γ : Type*) (W : Whole d A M) :
    (pointGeometryProgram γ W).init = 0 := rfl

@[simp] theorem pointGeometryProgram_step (γ : Type*) (W : Whole d A M) (n : ℕ) (x : γ) :
    (pointGeometryProgram γ W).step n x = (n + 1, (x, CutBook.ofWhole W n)) := rfl

theorem pointGeometryProgram_runFrom_fst (γ : Type*) (W : Whole d A M) (n : ℕ) (xs : List γ) :
    ((pointGeometryProgram γ W).runFrom n xs).2.map Prod.fst = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [Mealy.runFrom_cons, pointGeometryProgram_step, List.map_cons, ih]

/-- Running `pointGeometryProgram` preserves the incoming stream in its first output
coordinate. -/
theorem pointGeometryProgram_run_fst (γ : Type*) (W : Whole d A M) (xs : List γ) :
    ((pointGeometryProgram γ W).run xs).map Prod.fst = xs :=
  pointGeometryProgram_runFrom_fst γ W 0 xs

theorem pointGeometryProgram_runFrom_state (γ : Type*) (W : Whole d A M) (n : ℕ) (xs : List γ) :
    ((pointGeometryProgram γ W).runFrom n xs).1 = n + xs.length := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [Mealy.runFrom_cons, pointGeometryProgram_step, ih, List.length_cons]
    omega

theorem pointGeometryProgram_runFrom_getElem (γ : Type*) (W : Whole d A M) (n : ℕ) (xs : List γ)
    (k : ℕ) (hk : k < xs.length) :
    (((pointGeometryProgram γ W).runFrom n xs).2[k]'(by rw [Mealy.runFrom_length]; exact hk)).2 =
      CutBook.ofWhole W (n + k) := by
  induction xs generalizing n k with
  | nil => cases hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp [pointGeometryProgram_step]
    | succ k =>
      simp only [Mealy.runFrom_cons, pointGeometryProgram_step, List.getElem_cons_succ]
      rw [ih (n + 1) k (by simpa using hk)]
      congr 1
      omega

/-- The `k`-th output of `pointGeometryProgram` on any history of length `> k` carries cut
`k`'s books. -/
theorem pointGeometryProgram_output_cut (γ : Type*) (W : Whole d A M) (xs : List γ) (k : ℕ)
    (hk : k < xs.length) :
    (((pointGeometryProgram γ W).run xs)[k]'(by rw [Mealy.run_length]; exact hk)).2 =
      CutBook.ofWhole W k := by
  change (((pointGeometryProgram γ W).runFrom 0 xs).2[k]'(by rw [Mealy.runFrom_length]; exact hk)).2 = _
  simpa only [Nat.zero_add] using pointGeometryProgram_runFrom_getElem γ W 0 xs k hk

/-- **THEOREM (Landauer books in every emitted cut).** Every output emitted by
`pointGeometryProgram` obeys Landauer's books with no assumptions. -/
theorem pointGeometry_cut_books {γ : Type*} (W : Whole d A M) (xs : List γ) (k : ℕ)
    (hk : k < xs.length) (u : Fin d → ℝ) :
    let b := (((pointGeometryProgram γ W).run xs)[k]'(by rw [Mealy.run_length]; exact hk)).2
    b.linksLost u = b.heat u - b.waste u ∧
      0 ≤ b.waste u ∧
      b.linksLost u ≤ b.gained u ∧ b.gained u ≤ b.heat u := by
  dsimp only
  rw [pointGeometryProgram_output_cut γ W xs k hk]
  exact CutBook.ofWhole_books W k u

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

/-- **THEOREM (Stage 2 at one point: limit output satisfies `Whole.consequences`).**
Under the named `PointInputs`, the sequence of cut books emitted by `pointGeometryProgram`
along metatime yields a unique symmetric tensor `T` satisfying `G + Λ g = 8πG T`, Landauer's
floor in every cut and met in the limit, vanishing mutual information, unique blind reading
costing nothing in the limit, nonnegative energy if `LinksHotter`, and failure of every
single finite cut once `T` is not a multiple of the metric. -/
theorem pointGeometry_consequences {W : Whole d A M} {ħ η : ℝ} {G : Matrix (Fin d) (Fin d) ℝ}
    {Λ : ℝ} (inp : PointInputs d W ħ η G Λ) :
    ∃ T : Matrix (Fin d) (Fin d) ℝ,
      ((∀ t, W.Reads ħ t ↔ t = T) ∧ G + Λ • minkowskiMatrix d = Whole.α ħ η • T ∧
        ((d : ℝ) - 2) * G (z0 inp.hd) (z0 inp.hd) + minkowskiTrace G =
          Whole.α ħ η * (((d : ℝ) - 2) * T (z0 inp.hd) (z0 inp.hd) + minkowskiTrace T) - 2 * Λ) ∧
      ((∀ n u, (CutBook.ofWhole W n).linksLost u ≤ (CutBook.ofWhole W n).gained u ∧
          (CutBook.ofWhole W n).gained u ≤ (CutBook.ofWhole W n).heat u) ∧
        Whole.Vanishes fun n u =>
          ((CutBook.ofWhole W n).heat u - (CutBook.ofWhole W n).linksLost u) /
            (CutBook.ofWhole W n).weight) ∧
      Whole.Vanishes (fun n u => (CutBook.ofWhole W n).mutualInfo u / (CutBook.ofWhole W n).weight) ∧
      ((∀ n u, (∀ read, Ball.Blind (W n).ρ read → read ((W n).matter u).mat = ((W n).seen u).mat) ∧
        modEnergy (W n).ρ ((W n).seen u) - modEnergy (W n).ρ (W n).ρ = (CutBook.ofWhole W n).heat u ∧
        0 ≤ (CutBook.ofWhole W n).readCost u ∧
        (CutBook.ofWhole W n).readCost u ≤ (CutBook.ofWhole W n).waste u) ∧
        Whole.Vanishes fun n u => (CutBook.ofWhole W n).readCost u / (CutBook.ofWhole W n).weight) ∧
      (W.LinksHotter → (∀ u, IsRestFrame u → 0 ≤ u ⬝ᵥ (T *ᵥ u)) ∧
        ∀ k, IsNull k → 0 ≤ k ⬝ᵥ (T *ᵥ k)) ∧
      ((¬ ∃ c : ℝ, T = c • minkowskiMatrix d) →
        ∀ n C, ∃ u, IsRestFrame u ∧ C < |W.heatErr ħ T n u|) :=
  Whole.consequences inp.hd inp.hħ inp.hη inp.hG inp.area inp.balanced

/-- Whenever the cuts shrink (`ℓ n → 0`), `pointGeometryProgram Unit W` is not a memoryless
equation: later cuts strictly shrink below cut `0`'s positive radius on the same input `()`. -/
theorem pointGeometry_not_equation (W : Whole d A M)
    (hsmall : Tendsto (fun n => (W n).ℓ) atTop (𝓝 0)) :
    ¬ IsEquation (pointGeometryProgram Unit W) := by
  rintro ⟨f, hf⟩
  have hev := hsmall.eventually (gt_mem_nhds (W 0).ℓ_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hlt : (W (N + 1)).ℓ < (W 0).ℓ := hN (N + 1) (Nat.le_succ N)
  set xs := List.replicate (N + 2) () with hxs
  have h0 : (((pointGeometryProgram Unit W).run xs)[0]'(by rw [Mealy.run_length]; simp [hxs])).2.radius =
      (W 0).ℓ := by
    rw [pointGeometryProgram_output_cut Unit W xs 0 (by simp [hxs])]; rfl
  have h1 : (((pointGeometryProgram Unit W).run xs)[N + 1]'(by rw [Mealy.run_length]; simp [hxs])).2.radius =
      (W (N + 1)).ℓ := by
    rw [pointGeometryProgram_output_cut Unit W xs (N + 1) (by simp [hxs])]; rfl
  have heq0 : (((pointGeometryProgram Unit W).run xs)[0]'(by rw [Mealy.run_length]; simp [hxs])) = f () := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by rw [Mealy.run_length]; simp [hxs]), hf xs]
    simp [hxs]
  have heq1 : (((pointGeometryProgram Unit W).run xs)[N + 1]'(by rw [Mealy.run_length]; simp [hxs])) = f () := by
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

/-- **Stage 2 program over a four-dimensional chart.** Advances metatime `n ↦ n + 1` on each
incoming packet `x : γ` and emits the field of cut-`n` books across the chart. -/
def regionGeometryProgram (γ : Type*) (W : ∀ p, Whole 4 (A p) (M p)) :
    Mealy ℕ γ (γ × (Vec 4 → CutBook 4)) where
  init := 0
  step n x := (n + 1, (x, fun p => CutBook.ofWhole (W p) n))

theorem regionGeometryProgram_stateReversible (γ : Type*) (W : ∀ p, Whole 4 (A p) (M p)) :
    (regionGeometryProgram γ W).StateReversible :=
  fun _ _ _ h => Nat.succ.inj h

theorem regionGeometryProgram_reversible (γ : Type*) (W : ∀ p, Whole 4 (A p) (M p)) :
    (regionGeometryProgram γ W).Reversible :=
  (regionGeometryProgram_stateReversible γ W).reversible

theorem regionGeometryProgram_hasForwardArrow {γ : Type*} (W : ∀ p, Whole 4 (A p) (M p)) (x : γ) :
    ((regionGeometryProgram γ W).toInjectiveWhole (regionGeometryProgram_stateReversible γ W) x).HasIntrinsicForwardArrow := by
  intro hsurj
  obtain ⟨n, hn⟩ := hsurj 0
  exact Nat.succ_ne_zero n hn

@[simp] theorem regionGeometryProgram_step (γ : Type*) (W : ∀ p, Whole 4 (A p) (M p))
    (n : ℕ) (x : γ) :
    (regionGeometryProgram γ W).step n x = (n + 1, (x, fun p => CutBook.ofWhole (W p) n)) := rfl

theorem regionGeometryProgram_runFrom_fst (γ : Type*) (W : ∀ p, Whole 4 (A p) (M p))
    (n : ℕ) (xs : List γ) :
    ((regionGeometryProgram γ W).runFrom n xs).2.map Prod.fst = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => simp only [Mealy.runFrom_cons, regionGeometryProgram_step, List.map_cons, ih]

theorem regionGeometryProgram_run_fst (γ : Type*) (W : ∀ p, Whole 4 (A p) (M p)) (xs : List γ) :
    ((regionGeometryProgram γ W).run xs).map Prod.fst = xs :=
  regionGeometryProgram_runFrom_fst γ W 0 xs

theorem regionGeometryProgram_runFrom_getElem (γ : Type*) (W : ∀ p, Whole 4 (A p) (M p))
    (n : ℕ) (xs : List γ) (k : ℕ) (hk : k < xs.length) :
    (((regionGeometryProgram γ W).runFrom n xs).2[k]'(by rw [Mealy.runFrom_length]; exact hk)).2 =
      fun p => CutBook.ofWhole (W p) (n + k) := by
  induction xs generalizing n k with
  | nil => cases hk
  | cons x xs ih =>
    cases k with
    | zero => simp [regionGeometryProgram_step]
    | succ k =>
      simp only [Mealy.runFrom_cons, regionGeometryProgram_step, List.getElem_cons_succ]
      rw [ih (n + 1) k (by simpa using hk)]
      funext p
      congr 1
      omega

theorem regionGeometryProgram_output_cut (γ : Type*) (W : ∀ p, Whole 4 (A p) (M p))
    (xs : List γ) (k : ℕ) (hk : k < xs.length) :
    (((regionGeometryProgram γ W).run xs)[k]'(by rw [Mealy.run_length]; exact hk)).2 =
      fun p => CutBook.ofWhole (W p) k := by
  change (((regionGeometryProgram γ W).runFrom 0 xs).2[k]'(by rw [Mealy.runFrom_length]; exact hk)).2 = _
  simpa only [Nat.zero_add] using regionGeometryProgram_runFrom_getElem γ W 0 xs k hk

/-- **THEOREM (Landauer books in every emitted cut across the chart, zero assumptions).** -/
theorem regionGeometry_cut_books {γ : Type*} (W : ∀ p, Whole 4 (A p) (M p)) (xs : List γ)
    (k : ℕ) (hk : k < xs.length) (p : Vec 4) (u : Fin 4 → ℝ) :
    let b := (((regionGeometryProgram γ W).run xs)[k]'(by rw [Mealy.run_length]; exact hk)).2 p
    b.linksLost u = b.heat u - b.waste u ∧
      0 ≤ b.waste u ∧
      b.linksLost u ≤ b.gained u ∧ b.gained u ≤ b.heat u := by
  dsimp only
  rw [regionGeometryProgram_output_cut γ W xs k hk]
  exact CutBook.ofWhole_books (W p) k u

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

/-- **THEOREM (Stage 2 over a chart: field equation with one `Λ` and conserved `T`).**
Under the named `FieldInputs`, the limit of the outputs of `regionGeometryProgram` gives a
unique symmetric, conserved tensor field `T : Tensor 4` that the heat reads at every point
of `U`, satisfying `G + Λ g = 8πG T` with Newton's constant `1/(4ħη)` and one `Λ`. -/
theorem regionGeometry_field_equation {U : Set (Vec 4)} {W : ∀ p, Whole 4 (A p) (M p)}
    (inp : FieldInputs U W) :
    ∃ T : Tensor 4, T.IsSymm ∧ (∀ b, divTensor (inp.S.metric inp.hη) T b = 0) ∧
      (∀ p ∈ U, ∀ t, (W p).Reads inp.ħ t ↔ t = (inp.F p)ᵀ * atPoint p T * inp.F p) ∧
      ∀ p ∈ U, ∀ a b,
        ev p (Curvature.einsteinTrace (inp.S.metric inp.hη) a b) +
          inp.Λ * ev p ((inp.S.metric inp.hη).g a b) =
        8 * Real.pi * Unification.Jacobson.newtonG inp.ħ inp.η * ev p (T a b) :=
  field_equation_of_links inp.S inp.hħ inp.hη W inp.F inp.view inp.links inp.balanced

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
#print axioms Unification.Program.pointGeometryProgram_hasForwardArrow
#print axioms Unification.Program.pointGeometry_cut_books
#print axioms Unification.Program.pointGeometry_consequences
#print axioms Unification.Program.pointGeometry_not_equation
#print axioms Unification.Program.regionGeometry_cut_books
#print axioms Unification.Program.regionGeometry_field_equation
#print axioms Unification.Program.fieldInputs_inhabited_dust
