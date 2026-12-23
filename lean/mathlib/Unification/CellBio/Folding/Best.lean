import Unification.CellBio.Folding.ManyFolds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Why a fold made at the phase change is the best one

Premise 27 (docs/ONTOLOGY.md): held at a phase change, a system finds the optimal
configuration and is then collapsed onto it. Premise 20: a record is written when enough
lines up.

The whole goes through states `h 0, h 1, …`. `wants i` is the value fold `f i` should
have, and `aligned` counts the folds that have it together. A fold is written at the
first state in which at least `θ` line up. Low `θ`: it writes early. High `θ`: it never
writes. **The edge** is the highest `θ` at which it writes at all, and that is what "at
the phase change" means here.

* `written_ge`, `waits`: what is written has at least `θ` lined up, and a higher `θ`
  waits at least as long.
* `edge_best`: **at the edge, what is written has as many lined up as any state the whole
  goes through.** Nothing compares them. Anything worse does not write.
* `edge_best_of_all`: if the whole goes through every pattern it can have, that is the
  best there is. `edge_all`: and when the wanted pattern respects every relation, it is
  the whole pattern.
* `below_edge`: below the edge a worse one can be written.

**What "best" means.** The most wanted folds at once, each counted alike.

**Taken, not derived.** That writing takes a threshold of alignment (premise 20), that a
chain is held at the edge (premise 27), and, for the best of all, that the whole goes
through every pattern (`Roams`). What holds a real chain at the edge is not here.

**The order is not a time.** `h 0, h 1, …` is the order in which the whole passes through
its states. It does so in the reversible part, upstream of time (premise 39), so "first"
and "waits" are about that order. Only the fold that is written counts. `OneMove` shows
that the best state is one motion away, however many patterns there are.
-/

namespace Unification.CellBio.Folding.Best

variable {ι W K : Type*} [AddCommGroup W] [AddCommGroup K] [Fintype ι] [DecidableEq K]

/-- How many wanted folds the state has together. -/
def aligned (f : ι → W →+ K) (wants : ι → K) (w : W) : ℕ :=
  (Finset.univ.filter fun i => f i w = wants i).card

/-- The whole writes at threshold `θ` somewhere along its way. -/
def Writes (f : ι → W →+ K) (wants : ι → K) (h : ℕ → W) (θ : ℕ) : Prop :=
  ∃ n, θ ≤ aligned f wants (h n)

/-- The first step at which it writes. -/
noncomputable def written {f : ι → W →+ K} {wants : ι → K} {h : ℕ → W} {θ : ℕ}
    (hw : Writes f wants h θ) : ℕ := Nat.find hw

/-- **The edge**: it writes at `θ`, and at nothing higher. -/
def Edge (f : ι → W →+ K) (wants : ι → K) (h : ℕ → W) (θ : ℕ) : Prop :=
  Writes f wants h θ ∧ ¬ Writes f wants h (θ + 1)

/-- The whole goes through every pattern of these folds that it can have. -/
def Roams (f : ι → W →+ K) (h : ℕ → W) : Prop := ∀ w, ∃ n, ∀ i, f i (h n) = f i w

variable {f : ι → W →+ K} {wants : ι → K} {h : ℕ → W} {θ θ' : ℕ}

theorem written_ge (hw : Writes f wants h θ) : θ ≤ aligned f wants (h (written hw)) :=
  Nat.find_spec hw

/-- A higher threshold waits at least as long. -/
theorem waits (hθ : θ ≤ θ') (hw : Writes f wants h θ) (hw' : Writes f wants h θ') :
    written hw ≤ written hw' :=
  Nat.find_min' hw (hθ.trans (written_ge hw'))

/-- There is always an edge. -/
theorem exists_edge (f : ι → W →+ K) (wants : ι → K) (h : ℕ → W) :
    ∃ θ, Edge f wants h θ := by
  classical
  by_contra hno
  have hall : ∀ θ, Writes f wants h θ := fun θ => by
    induction θ with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ θ ih => exact by_contra fun hn => hno ⟨θ, ih, hn⟩
  obtain ⟨n, hn⟩ := hall (Fintype.card ι + 1)
  have : aligned f wants (h n) ≤ Fintype.card ι := Finset.card_filter_le _ _
  omega

/-- **At the edge the fold written is the best the whole goes through.** -/
theorem edge_best (he : Edge f wants h θ) (n : ℕ) :
    aligned f wants (h n) ≤ aligned f wants (h (written he.1)) := by
  by_contra hlt
  exact he.2 ⟨n, by have := written_ge he.1; omega⟩

/-- **And the best there is**, if the whole goes through every pattern it can have. -/
theorem edge_best_of_all (hr : Roams f h) (he : Edge f wants h θ) (w : W) :
    aligned f wants w ≤ aligned f wants (h (written he.1)) := by
  obtain ⟨n, hn⟩ := hr w
  have : aligned f wants w = aligned f wants (h n) := by simp only [aligned, hn]
  exact this ▸ edge_best he n

/-- **Nothing given up** when the wanted pattern can be had at all. `ManyFolds.reachable_iff`
says when that is. -/
theorem edge_all (hr : Roams f h) (he : Edge f wants h θ) (hc : ∃ w, ∀ i, f i w = wants i)
    (i : ι) : f i (h (written he.1)) = wants i := by
  obtain ⟨w, hw⟩ := hc
  have h1 : aligned f wants w = Fintype.card ι := by simp [aligned, hw]
  have h2 := edge_best_of_all hr he w
  have h3 : (Finset.univ.filter fun i => f i (h (written he.1)) = wants i) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_filter_le _ _) (h1 ▸ h2))
  have := h3 ▸ Finset.mem_univ i
  exact (Finset.mem_filter.1 this).2

/-- Two folds of a whole with two modes. -/
def two : Bool → (ZMod 2 × ZMod 2) →+ ZMod 2
  | true => AddMonoidHom.fst _ _
  | false => AddMonoidHom.snd _ _

/-- **Below the edge a worse fold can be written**: at threshold 1 it is written with one
of the two wanted folds, though the next state has both. -/
theorem below_edge : ∃ (h : ℕ → ZMod 2 × ZMod 2) (hw : Writes two (fun _ => 1) h 1),
    aligned two (fun _ => 1) (h (written hw)) = 1 ∧ aligned two (fun _ => 1) (h 1) = 2 := by
  have h0 : aligned two (fun _ => 1) ((1, 0) : ZMod 2 × ZMod 2) = 1 := by decide
  have h1 : aligned two (fun _ => 1) ((1, 1) : ZMod 2 × ZMod 2) = 2 := by decide
  have hw : Writes two (fun _ => 1) (fun n => ((1, n) : ZMod 2 × ZMod 2)) 1 :=
    ⟨0, by simpa using h0.ge⟩
  have hz : written hw = 0 := Nat.le_zero.1 (Nat.find_min' hw (by simpa using h0.ge))
  exact ⟨_, hw, by rw [hz]; simpa using h0, by simpa using h1⟩

#print axioms exists_edge
#print axioms edge_best_of_all
#print axioms edge_all
#print axioms below_edge

end Unification.CellBio.Folding.Best
