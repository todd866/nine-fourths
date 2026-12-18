import Unification.HilbertHydrodynamics.BoundarySignal
import Unification.BitFromIt.FiniteLifts

/-!
# The octave ladder in real Hilbert space

Cell j pairs successive coefficients of the standard basis at 2j and 2j+1.
Exactly the finite-energy ladders arise this way, with all signs retained.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts

def pairModes (u : l2) : Ladder := fun j => (u (2*j), u (2*j+1))

theorem pair_energy (u : l2) : Energy (pairModes u) (‖u‖ ^ 2) := by
  have hs : HasSum (fun i => u i ^ 2) (‖u‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.hasSum_norm (p := 2) (by norm_num) u
  have ha : Summable (fun j : ℕ => u (2*j) ^ 2) :=
    hs.summable.comp_injective (i := fun j : ℕ => 2*j) (by intro j k h; dsimp only at h; omega)
  have hb : Summable (fun j : ℕ => u (2*j+1) ^ 2) :=
    hs.summable.comp_injective (i := fun j : ℕ => 2*j+1) (by intro j k h; dsimp only at h; omega)
  have h := HasSum.even_add_odd (f := fun i => u i ^ 2) ha.hasSum hb.hasSum
  rw [Energy, ← h.unique hs]
  exact ha.hasSum.add hb.hasSum

theorem pair_injective : Function.Injective pairModes := by
  intro u v h
  apply lp.ext
  funext i
  obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, i = 2*j ∨ i = 2*j+1 := ⟨i/2, by omega⟩
  · exact congrArg Prod.fst (congrFun h j)
  · exact congrArg Prod.snd (congrFun h j)

theorem pair_onto {x : Ladder} {E : ℝ} (he : Energy x E) :
    ∃ u : l2, pairModes u = x := by
  let f : ℕ → ℝ := fun i => if i % 2 = 0 then (x (i/2)).1 else (x (i/2)).2
  have lo (j : ℕ) : f (2*j) = (x j).1 := by
    dsimp only [f]
    rw [ite_eq_left (show (2*j) % 2 = 0 by omega), show 2*j/2 = j by omega]
  have hi (j : ℕ) : f (2*j+1) = (x j).2 := by
    dsimp only [f]
    rw [ite_eq_right (show (2*j+1) % 2 ≠ 0 by omega), show (2*j+1)/2 = j by omega]
  have hs : Summable (fun i => f i ^ 2) := by
    apply Summable.even_add_odd
    · simp only [lo]
      exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_right (sq_nonneg _)) he.summable
    · simp only [hi]
      exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_left (sq_nonneg _)) he.summable
  have hf : Memℓp f 2 := by
    apply memℓp_gen
    simpa [Real.norm_eq_abs, sq_abs] using hs
  refine ⟨⟨f, hf⟩, ?_⟩
  funext j
  exact Prod.ext (lo j) (hi j)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.pair_energy
#print axioms HilbertSpine.Harmonic.pair_injective
#print axioms HilbertSpine.Harmonic.pair_onto
