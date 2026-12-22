import DimensionalUnification.Hangs.Cut
import DimensionalUnification.Whole

/-!
# The record and the whole are one thing

There is one state. A record is not a second system that the whole drives, or that acts back on it. It is that same state, read at
some of its modes. So this file has no type for a record. It has a state and its readings (`part`).

* `undivided`: the readings together **are** the whole. Every state is given by its finite readings, and every family of finite
  readings that agree where they overlap is a state. Nothing stands behind them.
* `open_part`: yet no finite reading is enough. What one reading leaves open is as big as the whole, whatever was read.
* `both_sides_share`: a cut of a wave has two sides with one spectrum, apart from zero. So the entropy belongs to the cut. Neither
  side has it first.

**Not shown.** This says that they are one at any moment. How the one state changes when a record is made is in `Record`,
`Making` and `Mutual`, for an amplitude over these states. Why it changes so is open: `Whole.flow` is a fixed history that turns each
mode by itself. A reading here gives the exact phases of finitely many modes.
-/

namespace DimensionalUnification.Undivided

open DimensionalUnification.Whole Matrix Module

noncomputable section

/-! ## One state and its readings -/

/-- The one state, read at the modes `s`. -/
def part (s : Finset Nat.Primes) (x : State) : s → ModePhase := fun p => x p

/-- Finite readings that agree where they overlap. -/
def Agreeing : Type :=
  {f : (s : Finset Nat.Primes) → s → ModePhase // ∀ (s t : Finset Nat.Primes) (h : s ⊆ t) (p : s), f t ⟨p.1, h p.2⟩ = f s p}

instance : TopologicalSpace Agreeing := instTopologicalSpaceSubtype

/-- **The readings together are the whole.** Nothing is left over on either side. -/
def undivided : State ≃ₜ Agreeing where
  toFun x := ⟨fun s => part s x, fun _ _ _ _ => rfl⟩
  invFun f p := f.1 {p} ⟨p, Finset.mem_singleton_self p⟩
  left_inv _ := rfl
  right_inv f := Subtype.ext <| funext fun s => funext fun p =>
    (f.2 {p.1} s (Finset.singleton_subset_iff.mpr p.2) ⟨p.1, Finset.mem_singleton_self _⟩).symm
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_pi fun p => continuous_apply p.1) _
  continuous_invFun := continuous_pi fun p =>
    (continuous_apply (⟨p, Finset.mem_singleton_self p⟩ : ({p} : Finset Nat.Primes))).comp
      ((continuous_apply ({p} : Finset Nat.Primes)).comp continuous_subtype_val)

/-- The modes that a reading leaves open are as many as all the modes. -/
theorem unread_equiv (s : Finset Nat.Primes) : Nonempty ({p : Nat.Primes // p ∉ s} ≃ Nat.Primes) := by
  have : Infinite {p : Nat.Primes // p ∉ s} := s.finite_toSet.infinite_compl.to_subtype
  exact nonempty_equiv_of_countable

/-- The states with one reading are given by the phases that were not read. -/
def fiber (s : Finset Nat.Primes) (v : s → ModePhase) :
    {x : State // part s x = v} ≃ₜ ({p : Nat.Primes // p ∉ s} → ModePhase) where
  toFun x p := x.1 p
  invFun y := ⟨fun p => if h : p ∈ s then v ⟨p, h⟩ else y ⟨p, h⟩, funext fun p => by simp [part]⟩
  left_inv x := Subtype.ext <| funext fun p => by
    by_cases h : p ∈ s
    · simp only [h, dite_true]
      exact (congrFun x.2 ⟨p, h⟩).symm
    · simp [h]
  right_inv y := funext fun p => by simp [p.2]
  continuous_toFun := continuous_pi fun p => (continuous_apply p.1).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun p => by
    by_cases h : p ∈ s
    · simpa only [h, dite_true] using continuous_const
    · simpa only [h, dite_false] using continuous_apply _) _

/-- **What one reading leaves open is as big as the whole**, whatever was read. -/
theorem open_part (s : Finset Nat.Primes) (v : s → ModePhase) : Nonempty ({x : State // part s x = v} ≃ₜ State) := by
  obtain ⟨e⟩ := unread_equiv s
  exact ⟨(fiber s v).trans (Homeomorph.piCongrLeft (Y := fun _ => ModePhase) e)⟩

/-! ## The two sides of a cut -/

/-- What goes round one way and what goes round the other have the same eigenvectors, up to the map between them. -/
def eigenEquiv {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (g : W →ₗ[ℂ] V)
    {μ : ℂ} (hμ : μ ≠ 0) : End.eigenspace (g ∘ₗ f) μ ≃ₗ[ℂ] End.eigenspace (f ∘ₗ g) μ where
  toFun v := ⟨f v, End.mem_eigenspace_iff.mpr (by
    have := End.mem_eigenspace_iff.mp v.2
    simp only [LinearMap.comp_apply] at this ⊢
    rw [this, map_smul])⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)
  invFun w := ⟨μ⁻¹ • g w, End.mem_eigenspace_iff.mpr (by
    have := End.mem_eigenspace_iff.mp w.2
    simp only [LinearMap.comp_apply] at this ⊢
    rw [map_smul, map_smul, this, map_smul, smul_comm])⟩
  left_inv v := Subtype.ext (by
    have := End.mem_eigenspace_iff.mp v.2
    simp only [LinearMap.comp_apply] at this
    change μ⁻¹ • g (f v) = v
    rw [this, inv_smul_smul₀ hμ])
  right_inv w := Subtype.ext (by
    have := End.mem_eigenspace_iff.mp w.2
    simp only [LinearMap.comp_apply] at this
    change f (μ⁻¹ • g w) = w
    rw [map_smul, this, inv_smul_smul₀ hμ])

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype B] [DecidableEq B]

/-- The wave as a map from readings to the other side. -/
def out (ψ : B → H) : (B → ℂ) →ₗ[ℂ] H := Fintype.linearCombination ℂ ψ

/-- The wave as a map from the other side to readings. -/
def back (ψ : B → H) : H →ₗ[ℂ] (B → ℂ) := LinearMap.pi fun i => (innerSL ℂ (ψ i)).toLinearMap

/-- The state of the other side of the cut. -/
def unseen (ψ : B → H) : H →ₗ[ℂ] H := out ψ ∘ₗ back ψ

theorem back_out (ψ : B → H) : back ψ ∘ₗ out ψ = toLin' (Cut.seen ψ)ᵀ := by
  ext i j
  simp [back, out, Cut.seen, gram_apply, Fintype.linearCombination_apply_single]

/-- **The two sides of a cut share one spectrum**, with multiplicity, apart from zero. The other side may have any dimension. -/
theorem both_sides_share (ψ : B → H) {μ : ℂ} (hμ : μ ≠ 0) :
    finrank ℂ (End.eigenspace (toLin' (Cut.seen ψ)) μ) = finrank ℂ (End.eigenspace (unseen ψ) μ) := by
  rw [unseen, ← (eigenEquiv (out ψ) (back ψ) hμ).finrank_eq, back_out]
  have key : ∀ M : Matrix B B ℂ, (M - μ • 1).rank + finrank ℂ (End.eigenspace (toLin' M) μ) = Fintype.card B := fun M => by
    have h := LinearMap.finrank_range_add_finrank_ker (toLin' (M - μ • 1))
    rw [finrank_fintype_fun_eq_card] at h
    have e : toLin' M - μ • 1 = toLin' (M - μ • 1) := by rw [map_sub, map_smul, toLin'_one]; rfl
    rw [End.eigenspace_def, e, ← h, Matrix.rank, ← toLin'_apply']
  have h1 := key (Cut.seen ψ)
  have h2 := key (Cut.seen ψ)ᵀ
  have h3 : ((Cut.seen ψ)ᵀ - μ • 1).rank = (Cut.seen ψ - μ • 1).rank := by
    rw [← rank_transpose (Cut.seen ψ - μ • 1), transpose_sub, transpose_smul, transpose_one]
  omega

end

end DimensionalUnification.Undivided

#print axioms DimensionalUnification.Undivided.undivided
#print axioms DimensionalUnification.Undivided.open_part
#print axioms DimensionalUnification.Undivided.both_sides_share
