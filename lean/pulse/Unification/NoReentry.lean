import Unification.PulseSectors

/-!
# No re-entry, irreversibility of exit, and scale filtration of laws

This module formalizes the no-reentry and wavelength-graded dark-matter parts of item 7 of
`SPINE_TARGET.md`, building on `Unification.FixedSector` and `Unification.PulseSectors`.

1. **Group symmetry forbids one-way exit (`group_no_exit`)**: when the allowed changes form a
   group `G` acting on `S`, any set `C ⊆ S` closed under the action going forward is also closed
   going backward (`b.act g s ∈ C → s ∈ C`), its complement `Cᶜ` is forward-closed, and membership
   in `C` is invariant under every finite sequence of changes. Consequently `ForwardClosed b C ↔
   ForwardClosed b Cᶜ ↔ b.IsLaw (fun s => s ∈ C)`.
2. **Monoid no-reentry (`no_reentry`)**: for a monoid action `b : Bulk M S` and a code-forming
   layer `L : CodeLayer S Code R` whose compatible states are `L.compatibleSet = {s | L.record s =
   L.decode (L.code s)}`, if the incompatible complement `L.compatibleSetᶜ` is forward-closed then
   no finite sequence of allowed changes takes an incompatible state back into `L.compatibleSet`.
   A concrete 4-element monoid (`ExitMonoid`) acting on `Bool × Bool` exhibits reversible mobile
   motion inside `C` alongside irreversible shedding out of `C` with no return
   (`exitBulk_exit_without_return`).
3. **Exit without return requires irreversibility (`exit_needs_irreversible`)**: as a direct
   corollary of `group_no_exit`, exit without return is impossible whenever every allowed change
   is invertible (either for a group bulk or a monoid bulk whose elements are all units). More
   sharply, any single step that exits a no-reentry set cannot even have a left inverse
   (`exit_step_not_left_invertible`).
4. **Scale filtration of laws and dark-matter persistence (`ScaleFiltration`, `CompatibleDownTo`,
   `dmDark_persists_no_reentry`)**: a linear order `Λ` of wavelength scales (larger = longer =
   coarser) indexes quotient maps `q ℓ : S → Q ℓ` such that every coarser quotient factors through
   every finer one. Laws are antitone in scale (`lawsAt_antitone`), while state compatibility with
   a spacetime sector `C₀` (agreement on the scale-`ℓ` quotient, equivalently on every scale-`ℓ`
   law) is monotone upward in wavelength (`compatibleAt_mono`, `compatibleDownTo_mono`).
   In a concrete shell-tower model over `OrderDual ℕ` (with `OrderDual.toDual 0` as the coarsest
   gravity scale and infinitely many finer scales below it), an ordinary state can shed into a
   dark-matter state that remains compatible at the gravity scale, incompatible at every finer
   scale, actively mobile under the forward dynamics, and permanently unable to re-enter full
   compatibility.
-/

namespace Unification.NoReentry

open Unification.FixedSector
open Unification.PulseSectors

/-! ## 1. Forward closure and `group_no_exit` -/

section ForwardClosure

variable {M S : Type*} [Monoid M]

/-- A subset `C ⊆ S` is forward-closed under a bulk `b` if every allowed change maps `C`
into itself. -/
def ForwardClosed (b : Bulk M S) (C : Set S) : Prop :=
  ∀ (m : M) (s : S), s ∈ C → b.act m s ∈ C

/-- Forward closure under single allowed changes extends to arbitrary finite sequences. -/
theorem forwardClosed_applySeq (b : Bulk M S) {C : Set S} (hC : ForwardClosed b C)
    (w : List M) {s : S} (hs : s ∈ C) :
    applySeq b w s ∈ C := by
  induction w generalizing s with
  | nil => exact hs
  | cons m ms ih => exact ih (hC m s hs)

/-- Conversely, closure under all finite sequences implies single-step forward closure. -/
theorem forwardClosed_iff_applySeq (b : Bulk M S) (C : Set S) :
    ForwardClosed b C ↔ ∀ (w : List M) (s : S), s ∈ C → applySeq b w s ∈ C := by
  constructor
  · intro hC w s hs
    exact forwardClosed_applySeq b hC w hs
  · intro hseq m s hs
    exact hseq [m] s hs

/-- Any predicate that is a law of the bulk has both itself and its complement forward-closed. -/
theorem forwardClosed_of_isLaw (b : Bulk M S) (C : Set S) (hlaw : b.IsLaw (fun s => s ∈ C)) :
    ForwardClosed b C ∧ ForwardClosed b Cᶜ := by
  refine ⟨fun m s hs => ?_, fun m s hs => ?_⟩
  · exact Eq.mp (hlaw m s).symm hs
  · intro hmem
    exact hs (Eq.mp (hlaw m s) hmem)

end ForwardClosure

section GroupNoExit

variable {G S : Type*} [Group G]

/-- If the allowed changes form a group acting on `S`, any set `C` closed under the action going
forward is also closed going backward (`b.act g s ∈ C → s ∈ C`). Equivalently, its complement
`Cᶜ` is forward-closed, and membership in `C` is invariant under every finite sequence of allowed
changes: nothing can leave a closed compatible set or re-enter it from outside. -/
theorem group_no_exit (b : Bulk G S) (C : Set S) (hclosed : ForwardClosed b C) :
    (∀ (g : G) (s : S), b.act g s ∈ C → s ∈ C) ∧
      ForwardClosed b Cᶜ ∧
      (∀ (w : List G) (s : S), applySeq b w s ∈ C ↔ s ∈ C) := by
  have hback : ∀ (g : G) (s : S), b.act g s ∈ C → s ∈ C := by
    intro g s hgs
    have hinv := hclosed g⁻¹ (b.act g s) hgs
    rw [← b.act_mul, inv_mul_cancel, b.act_one] at hinv
    exact hinv
  have hcompl : ForwardClosed b Cᶜ := by
    intro g s hs hmem
    exact hs (hback g s hmem)
  have hseq : ∀ (w : List G) (s : S), applySeq b w s ∈ C ↔ s ∈ C := by
    intro w s
    constructor
    · intro hw
      by_contra hs
      exact forwardClosed_applySeq b hcompl w hs hw
    · intro hs
      exact forwardClosed_applySeq b hclosed w hs
  exact ⟨hback, hcompl, hseq⟩

/-- Under a group action, `C` is forward-closed if and only if its complement `Cᶜ` is
forward-closed. -/
theorem group_forwardClosed_iff_compl (b : Bulk G S) (C : Set S) :
    ForwardClosed b C ↔ ForwardClosed b Cᶜ := by
  constructor
  · intro h
    exact (group_no_exit b C h).2.1
  · intro h
    have hcc := (group_no_exit b Cᶜ h).2.1
    simpa only [compl_compl] using hcc

/-- Under a group action, forward closure of `C` is equivalent to membership in `C` being a
law of the bulk. -/
theorem group_forwardClosed_iff_isLaw (b : Bulk G S) (C : Set S) :
    ForwardClosed b C ↔ b.IsLaw (fun s => s ∈ C) := by
  constructor
  · intro h g s
    exact propext ⟨(group_no_exit b C h).1 g s, h g s⟩
  · intro h
    exact (forwardClosed_of_isLaw b C h).1

end GroupNoExit

/-! ## 2. Code-layer compatibility, `no_reentry`, and concrete monoid example -/

section NoReentry

/-- A code-forming layer on bulk states `S`: a coarse code map `code : S → Code`, a code-layer
readout `decode : Code → R`, and the bulk record `record : S → R`. A state is compatible with the
code layer when its record factors through `code` via `decode`. -/
structure CodeLayer (S Code R : Type*) where
  code : S → Code
  decode : Code → R
  record : S → R

namespace CodeLayer

variable {S Code R : Type*}

/-- The set of states compatible with a code layer: those where the record factors through
the code layer (`record s = decode (code s)`). -/
def compatibleSet (L : CodeLayer S Code R) : Set S :=
  { s : S | L.record s = L.decode (L.code s) }

theorem mem_compatibleSet_iff (L : CodeLayer S Code R) (s : S) :
    s ∈ L.compatibleSet ↔ L.record s = L.decode (L.code s) :=
  Iff.rfl

/-- Every state is compatible iff the record factors globally through `code` via `decode`. -/
theorem compatibleSet_eq_univ_iff (L : CodeLayer S Code R) :
    L.compatibleSet = Set.univ ↔ L.record = L.decode ∘ L.code := by
  constructor
  · intro h
    funext s
    have hs : s ∈ L.compatibleSet := by rw [h]; trivial
    exact hs
  · intro h
    ext s
    simp [compatibleSet, h]

/-- When a code layer's `code` is a pulse's fixed-sector projection `b.toFixed`, global state
compatibility yields `PulseSectors.CompatibleRecord`. -/
theorem compatibleRecord_of_univ {M : Type*} [Monoid M] (b : Bulk M S)
    (L : CodeLayer S b.OrbitQuotient R) (hcode : L.code = b.toFixed)
    (huniv : L.compatibleSet = Set.univ) :
    CompatibleRecord b L.record := by
  refine ⟨L.decode, ?_⟩
  rw [← hcode]
  exact (L.compatibleSet_eq_univ_iff).mp huniv

end CodeLayer

variable {M S Code R : Type*} [Monoid M]

/-- Set-level no re-entry: if the complement of `C` is forward-closed under a monoid action,
then no finite sequence of allowed changes takes a state outside `C` back into `C`. -/
theorem no_reentry_set (b : Bulk M S) (C : Set S) (hcompl : ForwardClosed b Cᶜ)
    {s : S} (hs : s ∉ C) (w : List M) :
    applySeq b w s ∉ C :=
  forwardClosed_applySeq b hcompl w hs

/-- No re-entry for a code-forming layer: with `C = L.compatibleSet` the states whose records
factor through the code layer, if `Cᶜ` is forward-closed under the monoid action then no finite
sequence of allowed changes takes a state outside `C` back into `C`. -/
theorem no_reentry (b : Bulk M S) (L : CodeLayer S Code R)
    (hcompl : ForwardClosed b L.compatibleSetᶜ)
    {s : S} (hs : s ∉ L.compatibleSet) (w : List M) :
    applySeq b w s ∉ L.compatibleSet :=
  no_reentry_set b L.compatibleSet hcompl hs w

/-- Exit without return for a subset `C ⊆ S` under a bulk `b`:
1. some compatible state leaves `C` under an allowed change, and
2. no finite sequence of allowed changes takes any state outside `C` back into `C`. -/
def ExitWithoutReturn (b : Bulk M S) (C : Set S) : Prop :=
  (∃ s ∈ C, ∃ m : M, b.act m s ∉ C) ∧
  (∀ s, s ∉ C → ∀ w : List M, applySeq b w s ∉ C)

theorem exitWithoutReturn_iff_compl_forwardClosed (b : Bulk M S) (C : Set S) :
    ExitWithoutReturn b C ↔
      (∃ s ∈ C, ∃ m : M, b.act m s ∉ C) ∧ ForwardClosed b Cᶜ := by
  constructor
  · rintro ⟨hexit, hret⟩
    exact ⟨hexit, fun m s hs => hret s hs [m]⟩
  · rintro ⟨hexit, hcompl⟩
    exact ⟨hexit, fun s hs w => no_reentry_set b C hcompl hs w⟩

end NoReentry

/-! ### Concrete monoid example: exit without return -/

section ConcreteExitExample

/-- A 4-element monoid combining reversible mobile toggles (`Flip`) with an irreversible
shedding flag (`shed = true` absorbs under logical OR). -/
@[ext]
structure ExitMonoid where
  flip : Flip
  shed : Bool
  deriving DecidableEq

namespace ExitMonoid

instance : Monoid ExitMonoid where
  mul a b := ⟨a.flip * b.flip, a.shed || b.shed⟩
  one := ⟨Flip.keep, false⟩
  mul_assoc a b c := by
    apply ExitMonoid.ext
    · exact mul_assoc a.flip b.flip c.flip
    · exact Bool.or_assoc a.shed b.shed c.shed
  one_mul a := by
    apply ExitMonoid.ext
    · exact one_mul a.flip
    · exact Bool.false_or a.shed
  mul_one a := by
    apply ExitMonoid.ext
    · exact mul_one a.flip
    · exact Bool.or_false a.shed

/-- Reversible mobile toggle (keeps compatible states compatible). -/
def mobileToggle : ExitMonoid := ⟨Flip.toggle, false⟩

/-- Irreversible shedding change (pushes any state out of the code-forming layer). -/
def shedOp : ExitMonoid := ⟨Flip.keep, true⟩

private theorem flip_smul_not (f : Flip) (x : Bool) : f • (!x) = !(f • x) := by
  cases f <;> cases x <;> rfl

/-- Action of `ExitMonoid` on `Bool × Bool` (`(codeBit, recordBit)`):
* when `shed = false`, both bits toggle together (`Flip`), preserving agreement `record = code`;
* when `shed = true`, the record bit is forced to `!(f • code)`, exiting the compatible set. -/
instance : MulAction ExitMonoid (Bool × Bool) where
  smul m s :=
    if m.shed then (m.flip • s.1, !(m.flip • s.1))
    else (m.flip • s.1, m.flip • s.2)
  one_smul s := by
    cases s with | mk c r =>
    rfl
  mul_smul a b s := by
    cases a with | mk fa sa =>
    cases b with | mk fb sb =>
    cases s with | mk c r =>
    cases sa <;> cases sb
    · change ((fa * fb) • c, (fa * fb) • r) = (fa • (fb • c), fa • (fb • r))
      rw [mul_smul, mul_smul]
    · change ((fa * fb) • c, !((fa * fb) • c)) = (fa • (fb • c), fa • (!(fb • c)))
      rw [mul_smul, flip_smul_not]
    · change ((fa * fb) • c, !((fa * fb) • c)) = (fa • (fb • c), !(fa • (fb • c)))
      rw [mul_smul]
    · change ((fa * fb) • c, !((fa * fb) • c)) = (fa • (fb • c), !(fa • (fb • c)))
      rw [mul_smul]

end ExitMonoid

/-- Concrete monoid bulk on `Bool × Bool` exhibiting exit without return. -/
def exitBulk : Bulk ExitMonoid (Bool × Bool) :=
  Bulk.ofAction ExitMonoid (Bool × Bool)

/-- Code layer on `Bool × Bool`: `code = Prod.fst`, `record = Prod.snd`, `decode = id`.
A state `(c, r)` is compatible iff `r = c`. -/
def exitCodeLayer : CodeLayer (Bool × Bool) Bool Bool where
  code := Prod.fst
  decode := id
  record := Prod.snd

theorem exitCodeLayer_mem_iff (s : Bool × Bool) :
    s ∈ exitCodeLayer.compatibleSet ↔ s.2 = s.1 :=
  Iff.rfl

/-- The incompatible complement `{ (c, r) | r ≠ c }` is forward-closed under `exitBulk`. -/
theorem exitBulk_compl_forwardClosed :
    ForwardClosed exitBulk exitCodeLayer.compatibleSetᶜ := by
  rintro ⟨f, sh⟩ ⟨c, r⟩ hne
  change ¬ (exitBulk.act ⟨f, sh⟩ (c, r)).2 = (exitBulk.act ⟨f, sh⟩ (c, r)).1
  have hne' : r ≠ c := hne
  cases sh
  · cases f <;> cases c <;> cases r <;> first | exact (hne' rfl).elim | decide
  · cases f <;> cases c <;> cases r <;> decide

/-- Concrete exit-without-return theorem:
1. reversible mobile motion (`mobileToggle`) moves `(false, false)` to `(true, true)` while
   staying inside `exitCodeLayer.compatibleSet`;
2. `shedOp` moves `(false, false) ∈ C` out of `C`;
3. no finite sequence of allowed changes ever returns any state outside `C` back into `C`;
4. `ExitWithoutReturn exitBulk exitCodeLayer.compatibleSet` holds. -/
theorem exitBulk_exit_without_return :
    ((false, false) ∈ exitCodeLayer.compatibleSet ∧
      exitBulk.act ExitMonoid.mobileToggle (false, false) ∈ exitCodeLayer.compatibleSet ∧
      exitBulk.act ExitMonoid.mobileToggle (false, false) ≠ (false, false)) ∧
    exitBulk.act ExitMonoid.shedOp (false, false) ∉ exitCodeLayer.compatibleSet ∧
    (∀ s, s ∉ exitCodeLayer.compatibleSet →
      ∀ w : List ExitMonoid, applySeq exitBulk w s ∉ exitCodeLayer.compatibleSet) ∧
    ExitWithoutReturn exitBulk exitCodeLayer.compatibleSet := by
  have hmem₀ : (false, false) ∈ exitCodeLayer.compatibleSet := rfl
  have hmob_mem : exitBulk.act ExitMonoid.mobileToggle (false, false) ∈
      exitCodeLayer.compatibleSet := rfl
  have hmob_ne : exitBulk.act ExitMonoid.mobileToggle (false, false) ≠ (false, false) := by
    decide
  have hexit : exitBulk.act ExitMonoid.shedOp (false, false) ∉ exitCodeLayer.compatibleSet := by
    change (true : Bool) ≠ false
    decide
  have hnoret : ∀ s, s ∉ exitCodeLayer.compatibleSet →
      ∀ w : List ExitMonoid, applySeq exitBulk w s ∉ exitCodeLayer.compatibleSet :=
    fun s hs w => no_reentry exitBulk exitCodeLayer exitBulk_compl_forwardClosed hs w
  exact ⟨⟨hmem₀, hmob_mem, hmob_ne⟩, hexit, hnoret,
    ⟨⟨(false, false), hmem₀, ExitMonoid.shedOp, hexit⟩, hnoret⟩⟩

end ConcreteExitExample

/-! ## 3. `exit_needs_irreversible`: exit without return requires non-invertible changes -/

section ExitNeedsIrreversible

/-- Corollary of `group_no_exit`: for a group bulk, exit without return is impossible. -/
theorem group_no_exit_without_return {G S : Type*} [Group G] (b : Bulk G S) (C : Set S) :
    ¬ ExitWithoutReturn b C := by
  intro h
  obtain ⟨⟨s, hsC, g, hgs⟩, hcompl⟩ := (exitWithoutReturn_iff_compl_forwardClosed b C).mp h
  have hback := (group_no_exit b Cᶜ hcompl).1 g s hgs
  exact hback hsC

/-- Restrict a monoid bulk `b : Bulk M S` to the group of units `Mˣ`. -/
def toUnitsBulk {M S : Type*} [Monoid M] (b : Bulk M S) : Bulk Mˣ S where
  action :=
    { smul := fun u s => b.act (u : M) s
      one_smul := fun s => b.act_one s
      mul_smul := fun u v s => b.act_mul (u : M) (v : M) s }

/-- Exit without return is impossible when every allowed change is invertible (corollary of
`group_no_exit` via the group of units `Mˣ`). -/
theorem exit_needs_irreversible {M S : Type*} [Monoid M] (b : Bulk M S) (C : Set S)
    (hinv : ∀ m : M, IsUnit m) :
    ¬ ExitWithoutReturn b C := by
  intro h
  obtain ⟨⟨s, hsC, m, hms⟩, hcompl⟩ := (exitWithoutReturn_iff_compl_forwardClosed b C).mp h
  have hcomplUnits : ForwardClosed (toUnitsBulk b) Cᶜ :=
    fun u x hx => hcompl (u : M) x hx
  obtain ⟨u, rfl⟩ := hinv m
  exact (group_no_exit (toUnitsBulk b) Cᶜ hcomplUnits).1 u s hms hsC

/-- Contrapositive form: any bulk exhibiting exit without return must contain at least one
non-invertible (irreversible) allowed change. -/
theorem exists_irreversible_of_exitWithoutReturn {M S : Type*} [Monoid M] (b : Bulk M S)
    (C : Set S) (h : ExitWithoutReturn b C) :
    ∃ m : M, ¬ IsUnit m := by
  by_contra hall
  push Not at hall
  exact exit_needs_irreversible b C hall h

/-- Sharp per-step form: any single allowed change `m` that takes a compatible state `s ∈ C` into
a forward-closed incompatible complement `Cᶜ` cannot even have a left inverse in `M`. -/
theorem exit_step_not_left_invertible {M S : Type*} [Monoid M] (b : Bulk M S) (C : Set S)
    (hcompl : ForwardClosed b Cᶜ) {s : S} (hs : s ∈ C) {m : M} (hexit : b.act m s ∉ C) :
    ∀ m' : M, m' * m ≠ 1 := by
  intro m' hmul
  have hret : b.act m' (b.act m s) ∈ C := by
    rw [← b.act_mul, hmul, b.act_one]
    exact hs
  exact hcompl m' (b.act m s) hexit hret

end ExitNeedsIrreversible

/-! ## 4. Scale filtration of laws and dark-matter example -/

section ScaleFiltration

/-- A scale-indexed filtration of quotients on a state space `S`, indexed by a linear order `Λ`
of wavelength scales where larger `ℓ` means longer wavelength (coarser scale).
Each coarser quotient `q ℓ₂` factors through every finer quotient `q ℓ₁` (`ℓ₁ ≤ ℓ₂`). -/
structure ScaleFiltration (Λ : Type*) [LinearOrder Λ] (S : Type*) where
  /-- Observable quotient space at wavelength scale `ℓ`. -/
  Q : Λ → Type*
  /-- Quotient map at wavelength scale `ℓ`. -/
  q : (ℓ : Λ) → S → Q ℓ
  /-- Coarsening map from a finer scale `ℓ₁` to a coarser scale `ℓ₂` (`ℓ₁ ≤ ℓ₂`). -/
  coarsen : ∀ {ℓ₁ ℓ₂ : Λ}, ℓ₁ ≤ ℓ₂ → Q ℓ₁ → Q ℓ₂
  /-- Every coarser quotient factors through every finer quotient. -/
  factor : ∀ {ℓ₁ ℓ₂ : Λ} (h : ℓ₁ ≤ ℓ₂) (s : S), coarsen h (q ℓ₁ s) = q ℓ₂ s

namespace ScaleFiltration

variable {Λ S : Type*} [LinearOrder Λ]

/-- A function `f : S → V` is a law at wavelength scale `ℓ` if it factors through the scale-`ℓ`
quotient `F.q ℓ`. -/
def IsLawAt (F : ScaleFiltration Λ S) (ℓ : Λ) {V : Type*} (f : S → V) : Prop :=
  ∃ g : F.Q ℓ → V, f = g ∘ F.q ℓ

/-- The set of `V`-valued laws at wavelength scale `ℓ`. -/
def lawsAt (F : ScaleFiltration Λ S) (ℓ : Λ) (V : Type*) : Set (S → V) :=
  { f | F.IsLawAt ℓ f }

/-- The scale-`ℓ` quotient map itself is a law at scale `ℓ`. -/
theorem q_isLawAt (F : ScaleFiltration Λ S) (ℓ : Λ) : F.IsLawAt ℓ (F.q ℓ) :=
  ⟨id, rfl⟩

/-- Laws are antitone in wavelength scale: every coarser-scale law (`ℓ₂`) is also a law at
every finer scale (`ℓ₁ ≤ ℓ₂`). -/
theorem lawsAt_antitone (F : ScaleFiltration Λ S) {ℓ₁ ℓ₂ : Λ} (h : ℓ₁ ≤ ℓ₂) (V : Type*) :
    F.lawsAt ℓ₂ V ⊆ F.lawsAt ℓ₁ V := by
  rintro f ⟨g, rfl⟩
  refine ⟨g ∘ F.coarsen h, ?_⟩
  funext s
  simp [Function.comp_apply, F.factor h s]

/-- Build a `ScaleFiltration` from a scale-indexed family of pulses (`FixedSector.Bulk`) on a
common state space `S` whose orbit equivalence relations coarsen as wavelength increases. -/
def ofBulks (M : Λ → Type*) [∀ ℓ, Monoid (M ℓ)] (b : (ℓ : Λ) → Bulk (M ℓ) S)
    (hcoarse : ∀ {ℓ₁ ℓ₂ : Λ}, ℓ₁ ≤ ℓ₂ → ∀ s t : S, (b ℓ₁).orbitRel s t → (b ℓ₂).orbitRel s t) :
    ScaleFiltration Λ S where
  Q ℓ := (b ℓ).OrbitQuotient
  q ℓ := (b ℓ).toFixed
  coarsen h := Quotient.lift (b _).toFixed (fun _ _ hrel => Quotient.sound (hcoarse h _ _ hrel))
  factor _ _ := rfl

/-- For a pulse-generated scale filtration, being a law at scale `ℓ` coincides with
`FixedSector.Bulk.IsLaw` for the scale-`ℓ` pulse. -/
theorem ofBulks_isLawAt_iff (M : Λ → Type*) [∀ ℓ, Monoid (M ℓ)] (b : (ℓ : Λ) → Bulk (M ℓ) S)
    (hcoarse : ∀ {ℓ₁ ℓ₂ : Λ}, ℓ₁ ≤ ℓ₂ → ∀ s t : S, (b ℓ₁).orbitRel s t → (b ℓ₂).orbitRel s t)
    (ℓ : Λ) {V : Type*} (f : S → V) :
    (ofBulks M b hcoarse).IsLawAt ℓ f ↔ (b ℓ).IsLaw f :=
  ((b ℓ).record_stable_iff f).symm

/-- A state `s : S` is compatible with a reference sector `C₀` at scale `ℓ` if it agrees with
some state of `C₀` on the scale-`ℓ` quotient `F.q ℓ`. -/
def CompatibleAt (F : ScaleFiltration Λ S) (C₀ : Set S) (ℓ : Λ) (s : S) : Prop :=
  ∃ c ∈ C₀, F.q ℓ s = F.q ℓ c

/-- Compatibility of `s` with `C₀` at scale `ℓ` is equivalent to agreeing with some `c ∈ C₀`
on every scale-`ℓ` law. -/
theorem compatibleAt_iff_agrees_on_laws {Λ : Type*} [LinearOrder Λ] {S : Type*}
    (F : ScaleFiltration Λ S) (C₀ : Set S) (ℓ : Λ) (s : S) :
    F.CompatibleAt C₀ ℓ s ↔
      ∃ c ∈ C₀, ∀ (f : S → F.Q ℓ), F.IsLawAt ℓ f → f s = f c := by
  constructor
  · rintro ⟨c, hc, hq⟩
    refine ⟨c, hc, ?_⟩
    rintro f ⟨g, rfl⟩
    exact congrArg g hq
  · rintro ⟨c, hc, hall⟩
    exact ⟨c, hc, hall (F.q ℓ) (F.q_isLawAt ℓ)⟩

/-- Compatibility at a finer (shorter) scale `ℓ₁` implies compatibility at every coarser
(longer) scale `ℓ₂ ≥ ℓ₁`, forced directly by the quotient factorization `F.factor`. -/
theorem compatibleAt_mono (F : ScaleFiltration Λ S) (C₀ : Set S) {ℓ₁ ℓ₂ : Λ}
    (h : ℓ₁ ≤ ℓ₂) {s : S} (hs : F.CompatibleAt C₀ ℓ₁ s) :
    F.CompatibleAt C₀ ℓ₂ s := by
  obtain ⟨c, hc, hq⟩ := hs
  refine ⟨c, hc, ?_⟩
  rw [← F.factor h s, ← F.factor h c, hq]

/-- A state `s : S` is compatible with `C₀` down to crossover wavelength `ℓstar` if it is
compatible at every scale `μ ≥ ℓstar` (every coarse quotient above the crossover). -/
def CompatibleDownTo (F : ScaleFiltration Λ S) (C₀ : Set S) (ℓstar : Λ) (s : S) : Prop :=
  ∀ μ : Λ, ℓstar ≤ μ → F.CompatibleAt C₀ μ s

/-- The set of states compatible with `C₀` down to crossover wavelength `ℓstar`. -/
def compatibleDownToSet (F : ScaleFiltration Λ S) (C₀ : Set S) (ℓstar : Λ) : Set S :=
  { s : S | F.CompatibleDownTo C₀ ℓstar s }

/-- A state is fully compatible with `C₀` if it is compatible at every scale in `Λ`. -/
def FullyCompatible (F : ScaleFiltration Λ S) (C₀ : Set S) (s : S) : Prop :=
  ∀ ℓ : Λ, F.CompatibleAt C₀ ℓ s

/-- The set of states fully compatible with `C₀`. -/
def fullyCompatibleSet (F : ScaleFiltration Λ S) (C₀ : Set S) : Set S :=
  { s : S | F.FullyCompatible C₀ s }

/-- Every state in the reference sector `C₀` is fully compatible. -/
theorem mem_imp_fullyCompatible (F : ScaleFiltration Λ S) (C₀ : Set S) {s : S} (hs : s ∈ C₀) :
    F.FullyCompatible C₀ s :=
  fun _ => ⟨s, hs, rfl⟩

/-- Because coarser quotients factor through finer ones, compatibility down to `ℓstar` is
equivalent to compatibility at `ℓstar` itself. -/
theorem compatibleDownTo_iff_compatibleAt (F : ScaleFiltration Λ S) (C₀ : Set S) (ℓstar : Λ)
    (s : S) :
    F.CompatibleDownTo C₀ ℓstar s ↔ F.CompatibleAt C₀ ℓstar s := by
  constructor
  · intro h
    exact h ℓstar (le_refl ℓstar)
  · intro h μ hle
    exact F.compatibleAt_mono C₀ hle h

/-- Monotonicity of compatibility in the crossover scale `ℓstar`:
compatible at/down to a finer (shorter) scale `ℓ₁` implies compatible down to every coarser
(longer) scale `ℓ₂ ≥ ℓ₁`. -/
theorem compatibleDownTo_mono (F : ScaleFiltration Λ S) (C₀ : Set S) {ℓ₁ ℓ₂ : Λ}
    (h : ℓ₁ ≤ ℓ₂) {s : S} (hs : F.CompatibleDownTo C₀ ℓ₁ s) :
    F.CompatibleDownTo C₀ ℓ₂ s :=
  fun μ hμ => hs μ (le_trans h hμ)

/-- Set-inclusion form of `compatibleDownTo_mono`. -/
theorem compatibleDownToSet_mono (F : ScaleFiltration Λ S) (C₀ : Set S) {ℓ₁ ℓ₂ : Λ}
    (h : ℓ₁ ≤ ℓ₂) :
    F.compatibleDownToSet C₀ ℓ₁ ⊆ F.compatibleDownToSet C₀ ℓ₂ :=
  fun _ hs => F.compatibleDownTo_mono C₀ h hs

/-- Full compatibility implies compatibility down to every crossover scale `ℓstar`. -/
theorem fullyCompatible_imp_downTo (F : ScaleFiltration Λ S) (C₀ : Set S) (ℓstar : Λ) {s : S}
    (hs : F.FullyCompatible C₀ s) :
    F.CompatibleDownTo C₀ ℓstar s :=
  fun μ _ => hs μ

/-- General dark-matter persistence principle: if forward dynamics `b` preserves compatibility at
a coarsest scale `ℓ_top` while keeping the incompatible complement at every finer scale `ℓ < ℓ_top`
forward-closed, then any state compatible at `ℓ_top` and incompatible at every finer scale persists
in that exact regime along every finite sequence of allowed changes, with no re-entry to any finer
scale or to full compatibility. -/
theorem coarse_compatible_finer_no_reentry {M : Type*} [Monoid M]
    (F : ScaleFiltration Λ S) (b : Bulk M S) (C₀ : Set S) (ℓ_top : Λ)
    (hcoarse_closed : ForwardClosed b (F.compatibleDownToSet C₀ ℓ_top))
    (hfiner_closed : ∀ ℓ : Λ, ℓ < ℓ_top → ForwardClosed b (F.compatibleDownToSet C₀ ℓ)ᶜ)
    (hexists_finer : ∃ ℓ : Λ, ℓ < ℓ_top)
    {s : S} (hcompat : F.CompatibleDownTo C₀ ℓ_top s)
    (hincompat : ∀ ℓ : Λ, ℓ < ℓ_top → ¬ F.CompatibleDownTo C₀ ℓ s)
    (w : List M) :
    F.CompatibleDownTo C₀ ℓ_top (applySeq b w s) ∧
      (∀ ℓ : Λ, ℓ < ℓ_top → ¬ F.CompatibleDownTo C₀ ℓ (applySeq b w s)) ∧
      ¬ F.FullyCompatible C₀ (applySeq b w s) ∧
      applySeq b w s ∉ C₀ := by
  have htop : F.CompatibleDownTo C₀ ℓ_top (applySeq b w s) :=
    forwardClosed_applySeq b hcoarse_closed w hcompat
  have hfin : ∀ ℓ : Λ, ℓ < ℓ_top → ¬ F.CompatibleDownTo C₀ ℓ (applySeq b w s) :=
    fun ℓ hlt => no_reentry_set b (F.compatibleDownToSet C₀ ℓ) (hfiner_closed ℓ hlt)
      (hincompat ℓ hlt) w
  have hnotfull : ¬ F.FullyCompatible C₀ (applySeq b w s) := by
    intro hfull
    obtain ⟨ℓ, hlt⟩ := hexists_finer
    exact hfin ℓ hlt (F.fullyCompatible_imp_downTo C₀ ℓ hfull)
  have hnotmem : applySeq b w s ∉ C₀ :=
    fun hmem => hnotfull (F.mem_imp_fullyCompatible C₀ hmem)
  exact ⟨htop, hfin, hnotfull, hnotmem⟩

end ScaleFiltration

/-! ### Concrete dark-matter model on an infinite wavelength ladder (`OrderDual ℕ`)

Scales are indexed by `OrderDual ℕ`:
* `dmGravityScale = OrderDual.toDual 0` is the coarsest (longest wavelength) gravity scale.
* `OrderDual.toDual n` (`n ≥ 1`) are strictly finer (shorter wavelength) scales, resolving the
  gravity coordinate plus the first `n` shell-code bits (inspired by the shell-truncation tower
  in `BulkSpine.Sectors`).
* Forward dynamics `DMMonoid` combines reversible mobile toggles (`Flip`) with irreversible
  shell-shedding masks (`ℕ → Bool` under pointwise `&&`), conserving the gravity channel `grav`
  as a global law.
-/

section DarkMatterExample

/-- Wavelength scale order: `OrderDual.toDual 0` is the coarsest (gravity) scale; larger `n`
corresponds to strictly shorter (finer) wavelengths. -/
abbrev DMScale := OrderDual ℕ

/-- The coarsest (gravity) wavelength scale. -/
def dmGravityScale : DMScale := OrderDual.toDual 0

theorem dmGravityScale_isTop (ℓ : DMScale) : ℓ ≤ dmGravityScale :=
  Nat.zero_le (OrderDual.ofDual ℓ)

theorem dmScale_lt_gravity_iff (ℓ : DMScale) :
    ℓ < dmGravityScale ↔ 0 < OrderDual.ofDual ℓ :=
  Iff.rfl

/-- State space of the dark-matter scale-filtration model:
* `grav` is the shared coarsest (gravity / record-budget) coordinate;
* `shells k` is the code bit at finer wavelength scale `OrderDual.toDual (k + 1)`;
* `mobile` is an active mobile degree of freedom invisible to the fixed-sector quotients. -/
@[ext]
structure DMState where
  grav : Bool
  shells : ℕ → Bool
  mobile : Bool

/-- Forward-dynamics monoid: reversible mobile toggles (`Flip`) paired with irreversible
scale-shedding masks (`ℕ → Bool` under pointwise `&&`). -/
@[ext]
structure DMMonoid where
  flip : Flip
  mask : ℕ → Bool

namespace DMMonoid

instance : Monoid DMMonoid where
  mul a b := ⟨a.flip * b.flip, fun k => a.mask k && b.mask k⟩
  one := ⟨Flip.keep, fun _ => true⟩
  mul_assoc a b c := by
    apply DMMonoid.ext
    · exact mul_assoc a.flip b.flip c.flip
    · funext k
      exact Bool.and_assoc (a.mask k) (b.mask k) (c.mask k)
  one_mul a := by
    apply DMMonoid.ext
    · exact one_mul a.flip
    · funext k
      exact Bool.true_and (a.mask k)
  mul_one a := by
    apply DMMonoid.ext
    · exact mul_one a.flip
    · funext k
      exact Bool.and_true (a.mask k)

instance : MulAction DMMonoid DMState where
  smul m s := ⟨s.grav, fun k => m.mask k && s.shells k, m.flip • s.mobile⟩
  one_smul s := by
    apply DMState.ext
    · rfl
    · funext k
      exact Bool.true_and (s.shells k)
    · exact one_smul Flip s.mobile
  mul_smul a b s := by
    apply DMState.ext
    · rfl
    · funext k
      exact Bool.and_assoc (a.mask k) (b.mask k) (s.shells k)
    · exact mul_smul a.flip b.flip s.mobile

/-- Pure reversible mobile evolution (preserves all shells and gravity). -/
def mobileStep : DMMonoid := ⟨Flip.toggle, fun _ => true⟩

/-- Irreversible shedding of all finer shells (leaves gravity intact). -/
def shedAll : DMMonoid := ⟨Flip.keep, fun _ => false⟩

/-- Irreversible shedding of all shells strictly finer than depth `k`. -/
def shedBelow (k : ℕ) : DMMonoid := ⟨Flip.keep, fun i => decide (i < k)⟩

end DMMonoid

/-- Bulk dynamics of the dark-matter scale model. -/
def dmBulk : Bulk DMMonoid DMState :=
  Bulk.ofAction DMMonoid DMState

/-- Scale-indexed filtration on `DMState`:
at scale `ℓ = OrderDual.toDual n`, the quotient retains `s.grav` and the first `n` shell bits.
At `dmGravityScale` (`n = 0`), `Fin 0 → Bool` is a subsingleton, so the quotient sees ONLY `grav`. -/
def dmFiltration : ScaleFiltration DMScale DMState where
  Q ℓ := Bool × (Fin (OrderDual.ofDual ℓ) → Bool)
  q _ s := (s.grav, fun i => s.shells i.val)
  coarsen h p := (p.1, fun i => p.2 (Fin.castLE h i))
  factor _ _ := rfl

/-- The ordinary, fully code-forming spacetime sector: all finer shell codes are active (`true`). -/
def dmOrdinary : Set DMState :=
  { s : DMState | ∀ k : ℕ, s.shells k = true }

/-- A canonical ordinary spacetime state with gravity value `g` and mobile bit `x`. -/
def dmOrdinaryState (g x : Bool) : DMState :=
  ⟨g, fun _ => true, x⟩

/-- A canonical dark-matter state with gravity value `g` and mobile bit `x`: all finer shell
codes have shed (`false`). -/
def dmDarkState (g x : Bool) : DMState :=
  ⟨g, fun _ => false, x⟩

/-- A crossover state compatible down to scale `OrderDual.toDual k` and incompatible at every
finer scale. -/
def dmCrossoverState (g : Bool) (k : ℕ) (x : Bool) : DMState :=
  ⟨g, fun i => decide (i < k), x⟩

/-- The gravity coordinate is a nonconstant law of `dmBulk`. -/
theorem dmGravity_isLaw :
    dmBulk.IsLaw (fun s => s.grav) ∧
      (dmDarkState false false).grav ≠ (dmDarkState true false).grav :=
  ⟨fun _ _ => rfl, by decide⟩

/-- The coarsest (gravity) scale quotient is a law of `dmBulk`. -/
theorem dmGravityQuotient_isLaw :
    dmBulk.IsLaw (dmFiltration.q dmGravityScale) := by
  intro m s
  exact Prod.ext rfl (funext fun i => Fin.elim0 i)

/-- Exact characterization of compatibility at scale `ℓ`: a state is compatible with `dmOrdinary`
at scale `OrderDual.toDual n` iff its first `n` shells are `true`. -/
theorem dmCompatibleAt_iff (ℓ : DMScale) (s : DMState) :
    dmFiltration.CompatibleAt dmOrdinary ℓ s ↔
      ∀ i : Fin (OrderDual.ofDual ℓ), s.shells i.val = true := by
  constructor
  · rintro ⟨c, hc, hq⟩ i
    have hfun : (fun j : Fin (OrderDual.ofDual ℓ) => s.shells j.val) =
        (fun j : Fin (OrderDual.ofDual ℓ) => c.shells j.val) :=
      congrArg Prod.snd hq
    rw [congrFun hfun i]
    exact hc i.val
  · intro hall
    refine ⟨dmOrdinaryState s.grav false, fun _ => rfl, ?_⟩
    refine Prod.ext rfl (funext fun i => ?_)
    exact hall i

/-- Exact characterization of full compatibility in the dark-matter model: full compatibility
across all scales coincides with membership in `dmOrdinary`. -/
theorem dmFullyCompatible_iff (s : DMState) :
    dmFiltration.FullyCompatible dmOrdinary s ↔ s ∈ dmOrdinary := by
  constructor
  · intro hfull k
    have hk := (dmCompatibleAt_iff (OrderDual.toDual (k + 1)) s).mp
      (hfull (OrderDual.toDual (k + 1))) ⟨k, Nat.lt_succ_self k⟩
    exact hk
  · exact dmFiltration.mem_imp_fullyCompatible dmOrdinary

/-- Every state is compatible at the coarsest (gravity) scale `dmGravityScale`. -/
theorem dmCompatible_gravity (s : DMState) :
    dmFiltration.CompatibleDownTo dmOrdinary dmGravityScale s := by
  rw [dmFiltration.compatibleDownTo_iff_compatibleAt, dmCompatibleAt_iff]
  intro i
  exact Fin.elim0 i

/-- At every wavelength scale `ℓ`, the incompatible complement `(compatibleDownToSet ℓ)ᶜ` is
forward-closed under `dmBulk`. -/
theorem dm_compl_forwardClosed (ℓ : DMScale) :
    ForwardClosed dmBulk (dmFiltration.compatibleDownToSet dmOrdinary ℓ)ᶜ := by
  intro m s hs hmem
  apply hs
  rw [ScaleFiltration.compatibleDownToSet, Set.mem_ofPred_eq,
    dmFiltration.compatibleDownTo_iff_compatibleAt, dmCompatibleAt_iff] at hmem ⊢
  intro i
  have hi : m.mask i.val && s.shells i.val = true := hmem i
  exact (Bool.and_eq_true _ _).mp hi |>.2

/-- Strict grading of the infinite wavelength ladder: for every `k : ℕ`, `dmCrossoverState g k x`
is compatible down to `OrderDual.toDual k` and incompatible at every strictly finer scale. -/
theorem dmCrossover_graded (g : Bool) (k : ℕ) (x : Bool) :
    dmFiltration.CompatibleDownTo dmOrdinary (OrderDual.toDual k) (dmCrossoverState g k x) ∧
      ∀ ℓ : DMScale, ℓ < OrderDual.toDual k →
        ¬ dmFiltration.CompatibleDownTo dmOrdinary ℓ (dmCrossoverState g k x) := by
  refine ⟨?_, ?_⟩
  · rw [dmFiltration.compatibleDownTo_iff_compatibleAt, dmCompatibleAt_iff]
    intro i
    exact decide_eq_true i.isLt
  · intro ℓ hlt hcomp
    rw [dmFiltration.compatibleDownTo_iff_compatibleAt, dmCompatibleAt_iff] at hcomp
    have hlt' : k < OrderDual.ofDual ℓ := hlt
    have hk := hcomp ⟨k, hlt'⟩
    simp [dmCrossoverState] at hk

/-- Dark-matter shedding and persistence theorem:
1. Starting from an ordinary spacetime state `dmOrdinaryState g x ∈ dmOrdinary` (fully compatible),
   one shedding step `DMMonoid.shedAll` produces `dmDarkState g x`, exhibiting `ExitWithoutReturn`
   from full compatibility (`dmOrdinary`).
2. `dmDarkState g x` is compatible at the coarsest (gravity) scale `dmGravityScale` and
   incompatible at every finer scale `ℓ < dmGravityScale`.
3. Under every finite sequence `w : List DMMonoid` of forward dynamics, `dmDarkState g x` persists:
   it preserves its gravity coordinate `g`, remains compatible at `dmGravityScale`, remains
   incompatible at every finer scale `ℓ < dmGravityScale`, and never re-enters full compatibility
   or `dmOrdinary`.
4. Persistence is not stasis: the dark-matter state can still change under `DMMonoid.mobileStep`. -/
theorem dmDark_persists_no_reentry (g x : Bool) :
    (dmBulk.act DMMonoid.shedAll (dmOrdinaryState g x) = dmDarkState g x ∧
      ExitWithoutReturn dmBulk (dmFiltration.fullyCompatibleSet dmOrdinary)) ∧
    (dmFiltration.CompatibleDownTo dmOrdinary dmGravityScale (dmDarkState g x) ∧
      ∀ ℓ : DMScale, ℓ < dmGravityScale →
        ¬ dmFiltration.CompatibleDownTo dmOrdinary ℓ (dmDarkState g x)) ∧
    (∀ w : List DMMonoid,
      (applySeq dmBulk w (dmDarkState g x)).grav = g ∧
      dmFiltration.CompatibleDownTo dmOrdinary dmGravityScale
        (applySeq dmBulk w (dmDarkState g x)) ∧
      (∀ ℓ : DMScale, ℓ < dmGravityScale →
        ¬ dmFiltration.CompatibleDownTo dmOrdinary ℓ (applySeq dmBulk w (dmDarkState g x))) ∧
      ¬ dmFiltration.FullyCompatible dmOrdinary (applySeq dmBulk w (dmDarkState g x)) ∧
      applySeq dmBulk w (dmDarkState g x) ∉ dmOrdinary) ∧
    (dmBulk.act DMMonoid.mobileStep (dmDarkState g x) ≠ dmDarkState g x) := by
  have hshed : dmBulk.act DMMonoid.shedAll (dmOrdinaryState g x) = dmDarkState g x := by
    apply DMState.ext
    · rfl
    · funext k
      rfl
    · rfl
  have hdark_compat :
      dmFiltration.CompatibleDownTo dmOrdinary dmGravityScale (dmDarkState g x) :=
    dmCompatible_gravity (dmDarkState g x)
  have hdark_incompat :
      ∀ ℓ : DMScale, ℓ < dmGravityScale →
        ¬ dmFiltration.CompatibleDownTo dmOrdinary ℓ (dmDarkState g x) := by
    intro ℓ hlt hcomp
    rw [dmFiltration.compatibleDownTo_iff_compatibleAt, dmCompatibleAt_iff] at hcomp
    have h0 : 0 < OrderDual.ofDual ℓ := hlt
    have hfalse := hcomp ⟨0, h0⟩
    simp [dmDarkState] at hfalse
  have hpersist : ∀ w : List DMMonoid,
      dmFiltration.CompatibleDownTo dmOrdinary dmGravityScale
        (applySeq dmBulk w (dmDarkState g x)) ∧
      (∀ ℓ : DMScale, ℓ < dmGravityScale →
        ¬ dmFiltration.CompatibleDownTo dmOrdinary ℓ (applySeq dmBulk w (dmDarkState g x))) ∧
      ¬ dmFiltration.FullyCompatible dmOrdinary (applySeq dmBulk w (dmDarkState g x)) ∧
      applySeq dmBulk w (dmDarkState g x) ∉ dmOrdinary := by
    intro w
    exact dmFiltration.coarse_compatible_finer_no_reentry dmBulk dmOrdinary dmGravityScale
      (fun _ _ _ => dmCompatible_gravity _)
      (fun ℓ _ => dm_compl_forwardClosed ℓ)
      ⟨OrderDual.toDual 1, Nat.zero_lt_one⟩
      hdark_compat hdark_incompat w
  have hexit_full : ExitWithoutReturn dmBulk (dmFiltration.fullyCompatibleSet dmOrdinary) := by
    rw [exitWithoutReturn_iff_compl_forwardClosed]
    refine ⟨⟨dmOrdinaryState g x, dmFiltration.mem_imp_fullyCompatible dmOrdinary (fun _ => rfl),
      DMMonoid.shedAll, ?_⟩, ?_⟩
    · rw [hshed]
      exact (hpersist []).2.2.1
    · intro m s hs hmem
      apply hs
      rw [ScaleFiltration.fullyCompatibleSet, Set.mem_ofPred_eq, dmFullyCompatible_iff] at hmem ⊢
      intro k
      exact (Bool.and_eq_true _ _).mp (hmem k) |>.2
  have hgrav : ∀ w : List DMMonoid, (applySeq dmBulk w (dmDarkState g x)).grav = g :=
    fun w => laws_invariant_within_pulse dmBulk dmGravity_isLaw.1 w (dmDarkState g x)
  have hmobile : dmBulk.act DMMonoid.mobileStep (dmDarkState g x) ≠ dmDarkState g x := by
    intro heq
    have hm : Flip.toggle • x = x := congrArg DMState.mobile heq
    cases x <;> simp [HSMul.hSMul, SMul.smul] at hm
  exact ⟨⟨hshed, hexit_full⟩, ⟨hdark_compat, hdark_incompat⟩,
    fun w => ⟨hgrav w, (hpersist w).1, (hpersist w).2.1, (hpersist w).2.2.1, (hpersist w).2.2.2⟩,
    hmobile⟩

end DarkMatterExample

end ScaleFiltration

end Unification.NoReentry
