import Unification.HilbertHydrodynamics.ContinuousSpine
import Unification.HilbertHydrodynamics.TraceResolution

/-!
# What the observed trace identifies

Even if two admissible descriptions use different primes, for
nonnegative initial data with a positive fundamental, equality of the
measured energy on an open positive window fixes the full real
rotating-frame path. Conversely, every such input has a common solution
for any two calibrated prime labels. The bare energy trace cannot tell
those labels apart.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Set

theorem driven_path {p : Nat.Primes} {F : ℕ → PairSpace → PairSpace}
    (hf : UnitBonds p F) {x : ℝ → l2} (hx : Driven F x) :
    x = stream (x 0) :=
  evolution_unique ((driven_iff hf x).mp hx) (stream_evolves (x 0)) (stream_zero _).symm

theorem trace_forces_path {p q : Nat.Primes} {F G : ℕ → PairSpace → PairSpace}
    (hf : UnitBonds p F) (hg : UnitBonds q G) {x y : ℝ → l2}
    (hx : Driven F x) (hy : Driven G y) (hu : Prepared (x 0)) (hv : Prepared (y 0))
    {I : Set ℝ} (ho : IsOpen I) (hp : I ⊆ Ioi 0) (hne : I.Nonempty)
    (he : EqOn (fun t => (x t 0)^2) (fun t => (y t 0)^2) I) : x = y := by
  have h₁ := driven_path hf hx
  have h₂ := driven_path hg hy
  have h : x 0 = y 0 := by
    apply trace_injective hu hv ho hp hne
    intro t ht
    change (stream (x 0) t 0)^2 = (stream (y 0) t 0)^2
    rw [← h₁, ← h₂]
    exact he ht
  exact h₁.trans ((congrArg stream h).trans h₂.symm)

theorem common_path {p q : Nat.Primes} {F G : ℕ → PairSpace → PairSpace}
    (hf : UnitBonds p F) (hg : UnitBonds q G) (u : l2) :
    ∃! x : ℝ → l2, x 0 = u ∧ Driven F x ∧ Driven G x := by
  obtain ⟨x,⟨hx,hd⟩,hu⟩ := driven_unique hf u
  exact ⟨x, ⟨hx, hd, (driven_iff hg _).mpr ((driven_iff hf _).mp hd)⟩,
    fun y h => hu y ⟨h.1,h.2.1⟩⟩

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.driven_path
#print axioms HilbertSpine.Harmonic.trace_forces_path
#print axioms HilbertSpine.Harmonic.common_path
