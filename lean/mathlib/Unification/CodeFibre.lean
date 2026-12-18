import Mathlib.Logic.Equiv.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# What a readout-preserving permutation can and cannot detect

A readout `obs : Ω → M` partitions its carrier into fibres. A permutation `σ` of the
carrier with `obs ∘ σ = obs` moves states only inside those fibres: it leaves the
readout pointwise unchanged and rearranges everything the readout discards.

This module fixes which statistics such a permutation can move. A statistic that
factors through the readout is invariant under every one of them, so comparing it
with its value after the permutation can never show anything
(`invariant_of_factors`). Conversely, invariance under all of them forces the
statistic to be constant on each fibre (`eq_of_invariant`), the witness being a
transposition of two states in one fibre. Together these give an exact
characterisation (`invariant_iff_constant_on_fibres`), whose contrapositive is the
useful direction: a statistic that some readout-preserving permutation changes
cannot be a function of the readout (`not_factors_of_shuffle_changes`).

The second section takes two readouts on one carrier and records when the joint
record separates strictly more than the first alone.

**THESIS.** Read `obs` as translation, so that the fibres are the synonymy classes
of the genetic code and a readout-preserving permutation is a synonymous shuffle,
which holds the translated protein pointwise fixed. Then
`not_factors_of_shuffle_changes` is the inference drawn whenever a signal survives
such a shuffle less often than it occurs: the signal is not a function of the
protein, so it is carried by what translation discards. Nothing here identifies a
particular sequence feature with a particular statistic, and nothing here shows
that any organism uses its fibres for anything. See `docs/CONJECTURES.md`.
-/

namespace Unification.CodeFibre

variable {Ω M α : Type*}

/-- `Preserves obs σ`: the permutation `σ` leaves the readout `obs` pointwise
unchanged, so it moves states only within a fibre. Under the reading of `obs` as
translation, a synonymous shuffle. -/
def Preserves (obs : Ω → M) (σ : Equiv.Perm Ω) : Prop := ∀ w, obs (σ w) = obs w

/-- `Factors obs T`: the statistic `T` is a function of the readout alone. -/
def Factors (obs : Ω → M) (T : Ω → α) : Prop := ∃ h : M → α, T = h ∘ obs

section Detection

variable {obs : Ω → M} {T : Ω → α}

/-- The identity preserves every readout, so the notion is never empty. -/
theorem preserves_refl (obs : Ω → M) : Preserves obs (Equiv.refl Ω) := fun _ => rfl

/-- Two states in one fibre can be exchanged without disturbing the readout. This
transposition is the witness used to prove `eq_of_invariant`. -/
theorem preserves_swap [DecidableEq Ω] {w₁ w₂ : Ω} (h : obs w₁ = obs w₂) :
    Preserves obs (Equiv.swap w₁ w₂) := by
  intro w
  rcases eq_or_ne w w₁ with rfl | h1
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne w w₂ with rfl | h2
  · rw [Equiv.swap_apply_right]; exact h
  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **Zero power.** A statistic that factors through the readout takes the same
value after every readout-preserving permutation. A control built by applying such
a permutation can therefore never move it. -/
theorem invariant_of_factors (hT : Factors obs T) {σ : Equiv.Perm Ω}
    (hσ : Preserves obs σ) (w : Ω) : T (σ w) = T w := by
  obtain ⟨h, rfl⟩ := hT
  simp only [Function.comp_apply, hσ w]

/-- **The converse.** Invariance under every readout-preserving permutation forces
the statistic to agree on any two states the readout cannot tell apart. Note this
concludes constancy on fibres, not `Factors obs T`, which would additionally need a
choice of value off the image. -/
theorem eq_of_invariant [DecidableEq Ω]
    (hT : ∀ σ : Equiv.Perm Ω, Preserves obs σ → ∀ w, T (σ w) = T w)
    {w₁ w₂ : Ω} (h : obs w₁ = obs w₂) : T w₁ = T w₂ := by
  have h2 := hT _ (preserves_swap h) w₁
  rw [Equiv.swap_apply_left] at h2
  exact h2.symm

/-- The two directions together: the readout-preserving permutations detect exactly
the statistics that are not constant on the readout's fibres. -/
theorem invariant_iff_constant_on_fibres [DecidableEq Ω] :
    (∀ σ : Equiv.Perm Ω, Preserves obs σ → ∀ w, T (σ w) = T w) ↔
      ∀ w₁ w₂, obs w₁ = obs w₂ → T w₁ = T w₂ := by
  constructor
  · intro h _ _ he
    exact eq_of_invariant h he
  · intro h σ hσ w
    exact h _ _ (hσ w)

/-- **The inference.** If some readout-preserving permutation changes the statistic,
the statistic is not a function of the readout, so it depends on what the readout
discards. This is the contrapositive of `invariant_of_factors`. -/
theorem not_factors_of_shuffle_changes {σ : Equiv.Perm Ω} (hσ : Preserves obs σ)
    {w : Ω} (hne : T (σ w) ≠ T w) : ¬ Factors obs T :=
  fun hT => hne (invariant_of_factors hT hσ w)

/-- A statistic constant on fibres that is nevertheless moved by a
readout-preserving permutation cannot exist. -/
theorem not_moved_of_constant_on_fibres
    (hfib : ∀ w₁ w₂, obs w₁ = obs w₂ → T w₁ = T w₂) {σ : Equiv.Perm Ω}
    (hσ : Preserves obs σ) (w : Ω) : T (σ w) = T w :=
  hfib _ _ (hσ w)

end Detection

section TwoCodes

variable {f : Ω → M} {g : Ω → α}

/-- The joint record of two readouts separates two states exactly when at least one
of the two does. -/
theorem joint_separates_iff {w₁ w₂ : Ω} :
    ((f w₁, g w₁) ≠ (f w₂, g w₂)) ↔ (f w₁ ≠ f w₂ ∨ g w₁ ≠ g w₂) := by
  rw [Ne, Prod.mk.injEq, not_and_or]

/-- Two states in one fibre of `f` on which the second readout `g` differs are
separated by the joint record and not by `f`. This exhibits one such pair; it is not
a statement that the joint partition refines `f`'s everywhere. -/
theorem joint_separates_within_fibre {w₁ w₂ : Ω} (hf : f w₁ = f w₂) (hg : g w₁ ≠ g w₂) :
    f w₁ = f w₂ ∧ (f w₁, g w₁) ≠ (f w₂, g w₂) :=
  ⟨hf, joint_separates_iff.2 (Or.inr hg)⟩

end TwoCodes

end Unification.CodeFibre
