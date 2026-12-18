import Unification.HilbertHydrodynamics.ContinuousFront

/-!
# Observability from one exact energy trace

For initial data with nonnegative entries and a positive fundamental
(the hypothesis `Prepared`), equality on an open time interval lets us
differentiate at its interior points. Under that hypothesis the
coordinate being divided out at each step is strictly positive.
Repeating the argument identifies every coordinate on the same interval,
then the inverse flow identifies the initial data.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Set Filter Topology

def Prepared (u : l2) : Prop := (∀ i, 0 ≤ u i) ∧ 0 < u 0

def firstTrace (u : l2) (t : ℝ) : ℝ := (stream u t 0) ^ 2

theorem prepared_pos {u : l2} (hu : Prepared u) (i : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < stream u t i :=
  instant_transfer (stream_evolves u) (by rw [stream_zero]; exact hu.1)
    (by rw [stream_zero]; exact hu.2) i ht

theorem trace_coordinates {u v : l2} (hu : Prepared u) (hv : Prepared v)
    {I : Set ℝ} (ho : IsOpen I) (hp : I ⊆ Ioi 0) (he : EqOn (firstTrace u) (firstTrace v) I)
    (i : ℕ) : ∀ t ∈ I, stream u t i = stream v t i ∧
      incoming (stream u t) (stream u t) i = incoming (stream v t) (stream v t) i := by
  induction i with
  | zero =>
    intro t ht
    exact ⟨(sq_eq_sq₀ (prepared_pos hu 0 (hp ht)).le (prepared_pos hv 0 (hp ht)).le).mp
      (he ht), rfl⟩
  | succ i ih =>
    intro t ht
    have eq : (fun s => stream v s i) =ᶠ[𝓝 t] (fun s => stream u s i) :=
      Filter.mem_of_superset (ho.mem_nhds ht) fun s hs => (ih s hs).1.symm
    have d := ((entry_deriv (stream_evolves u) i t).congr_of_eventuallyEq eq).unique
      (entry_deriv (stream_evolves v) i t)
    obtain ⟨hi, hprev⟩ := ih t ht
    rw [← hprev, ← hi] at d
    exact ⟨mul_left_cancel₀ (prepared_pos hu i (hp ht)).ne' (sub_right_inj.mp d),
      by simp only [incoming, hi]⟩

theorem trace_injective {u v : l2} (hu : Prepared u) (hv : Prepared v)
    {I : Set ℝ} (ho : IsOpen I) (hp : I ⊆ Ioi 0) (hne : I.Nonempty)
    (he : EqOn (firstTrace u) (firstTrace v) I) : u = v := by
  obtain ⟨t, ht⟩ := hne
  apply (simultaneous t).injective
  change stream u t = stream v t
  apply lp.ext
  funext i
  exact (trace_coordinates hu hv ho hp he i t ht).1

theorem trace_distinguishes {u v : l2} (hu : Prepared u) (hv : Prepared v)
    (hne : u ≠ v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ t ∈ Ioo a b, firstTrace u t ≠ firstTrace v t := by
  by_contra! h
  exact hne (trace_injective hu hv isOpen_Ioo (fun _ ht => ha.trans_lt ht.1)
    (nonempty_Ioo.mpr hab) fun t ht => h t ht)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.prepared_pos
#print axioms HilbertSpine.Harmonic.trace_coordinates
#print axioms HilbertSpine.Harmonic.trace_injective
#print axioms HilbertSpine.Harmonic.trace_distinguishes
