import Unification.PrimeTransport
import Mathlib.Data.Nat.Dist

/-!
# Two layers of adjacent swaps on a half-line

Place the signed sites in the order 0, −1, 1, −2, 2, … on each channel.
The first layer fixes the endpoint and swaps positions (1,2), (3,4), …
The second swaps (0,1), (2,3), … . A datum moves inwards on the even
positions, passes through zero and moves outwards on the odd positions.
The two layers exchange chart coordinates. In normalised prime phases
each exchange also changes the local phase convention.

Adjacency refers to this chosen ordering of the slots. It imposes no
condition on the numerical distances between primes.
-/

noncomputable section
namespace Unification.PrimeTransport

open ChannelBound

def firstPair (j : ℤ) : ℤ := -j

def secondPair (j : ℤ) : ℤ := -j - 1

theorem firstPair_involutive : Function.Involutive firstPair := by
  intro j
  simp [firstPair]

theorem secondPair_involutive : Function.Involutive secondPair := by
  intro j
  unfold secondPair
  omega

def position (j : ℤ) : ℕ :=
  if 0 ≤ j then (2*j).toNat else (-2*j-1).toNat

theorem position_bijective : Function.Bijective position := by
  constructor
  · intro j k h
    unfold position at h
    split_ifs at h <;> omega
  · intro n
    refine ⟨if n % 2 = 0 then ((n/2 : ℕ) : ℤ) else -((n/2 : ℕ) : ℤ) - 1, ?_⟩
    unfold position
    split_ifs <;> omega

def positionEquiv : ℤ ≃ ℕ := Equiv.ofBijective position position_bijective

theorem firstPair_idle : position 0 = 0 ∧ firstPair 0 = 0 := by
  simp [position, firstPair]

theorem firstPair_adjacent {j : ℤ} (hj : j ≠ 0) :
    Nat.dist (position j) (position (firstPair j)) = 1 := by
  unfold Nat.dist position firstPair
  split_ifs <;> omega

theorem secondPair_adjacent (j : ℤ) :
    Nat.dist (position j) (position (secondPair j)) = 1 := by
  unfold Nat.dist position secondPair
  split_ifs <;> omega

/-- The alternating pairings cover all the edges of the half-line. -/
theorem folded_edges (n : ℕ) :
    position (n : ℤ) = 2*n ∧
    position (secondPair n) = 2*n+1 ∧
    position (firstPair (secondPair n)) = 2*n+2 := by
  unfold position secondPair firstPair
  split_ifs <;> omega

/-- A value moves first to its partner in the first layer, then in the second. -/
theorem wire_iterate (n : ℕ) (j : ℤ) :
    (secondPair ∘ firstPair)^[n] j = j - (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.comp_apply]
    unfold firstPair secondPair
    omega

theorem wire_reflection (n : ℕ) (j : ℤ) :
    position ((secondPair ∘ firstPair)^[n] j) =
      if (n : ℤ) ≤ j then 2*(j-n).toNat else 2*((n : ℤ)-j).toNat-1 := by
  rw [wire_iterate]
  unfold position
  split_ifs <;> omega

/-- Every pair of sites on one wire lies on a single two-sided trajectory. -/
theorem wire_connected (j k : ℤ) :
    (∃ n : ℕ, (secondPair ∘ firstPair)^[n] j = k) ∨
    (∃ n : ℕ, (secondPair ∘ firstPair)^[n] k = j) := by
  rcases le_total k j with h | h
  · exact Or.inl ⟨(j-k).toNat, by rw [wire_iterate]; omega⟩
  · exact Or.inr ⟨(k-j).toNat, by rw [wire_iterate]; omega⟩

variable {d : ℕ}

def reindex (f : ℤ → ℤ) (x : CubeRecord d) : CubeRecord d := fun j => x (f j)

theorem reindex_involutive {f : ℤ → ℤ} (hf : Function.Involutive f) :
    Function.Involutive (reindex (d := d) f) := by
  intro x
  funext j
  simp only [reindex, hf j]

theorem reindex_continuous (f : ℤ → ℤ) :
    Continuous (reindex (d := d) f) :=
  continuous_pi fun j => continuous_apply (f j)

/-- Reading a value backwards through the two swaps reverses their order. -/
theorem reindex_layers (x : CubeRecord d) :
    reindex secondPair (reindex firstPair x) = cubeShift d x := by
  funext j
  change x (firstPair (secondPair j)) = x (j+1)
  congr 1
  unfold firstPair secondPair
  omega

variable (σ : ℝ) (h : 1 < σ) (a : ℝ) [NeZero d]

def layer (f : ℤ → ℤ) (z : ↥(carrier σ h a d)) : ↥(carrier σ h a d) :=
  chart σ h a d (reindex f ((chart σ h a d).symm z))

theorem layer_continuous (f : ℤ → ℤ) :
    Continuous (layer σ h a (d := d) f) :=
  (chart σ h a d).continuous.comp ((reindex_continuous f).comp (chart σ h a d).symm.continuous)

theorem layer_involutive {f : ℤ → ℤ} (hf : Function.Involutive f) :
    Function.Involutive (layer σ h a (d := d) f) := by
  intro z
  unfold layer
  rw [Homeomorph.symm_apply_apply, reindex_involutive hf, Homeomorph.apply_symm_apply]

/-- The new normalised phase uses just its partner's value and a fixed
ratio of unit gauges at the two ends of the edge. -/
theorem layer_normal (f : ℤ → ℤ) (z : ↥(carrier σ h a d)) (j : ℤ) (i : Fin d) :
    normal σ h (layer σ h a f z).val j i =
      gauge a j i * (gauge a (f j) i)⁻¹ * normal σ h z.val (f j) i := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  have hg : gauge a (f j) i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [gauge_unit]; exact one_ne_zero)
  rw [layer, Homeomorph.symm_apply_apply, normal_chart, normal_chart, mul_assoc,
    inv_mul_cancel_left₀ hg]
  rfl

theorem step_folded (x : CubeRecord d) :
    chart σ h a d (reindex secondPair (reindex firstPair x)) =
      step σ h a d (chart σ h a d x) := by
  rw [reindex_layers, step_chart]

theorem step_layers (z : ↥(carrier σ h a d)) :
    layer σ h a secondPair (layer σ h a firstPair z) = step σ h a d z := by
  unfold layer
  rw [Homeomorph.symm_apply_apply, step_folded, Homeomorph.apply_symm_apply]

/-- Each detector channel transports its own datum along the reflected wire. -/
theorem wire_traversal (z : ↥(carrier σ h a d)) (n : ℕ) (j : ℤ) (i : Fin d) :
    (chart σ h a d).symm ((step σ h a d)^[n] z) ((secondPair ∘ firstPair)^[n] j) i =
      (chart σ h a d).symm z j i := by
  obtain ⟨x,rfl⟩ := (chart σ h a d).surjective z
  rw [step_iterate, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, wire_iterate]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((cubeShift d)^[n] x) (j - ((n+1 : ℕ) : ℤ) + 1) i = _
    rw [show j - ((n+1 : ℕ) : ℤ) + 1 = j - n by omega]
    exact ih

end Unification.PrimeTransport

#print axioms Unification.PrimeTransport.firstPair_involutive
#print axioms Unification.PrimeTransport.secondPair_involutive
#print axioms Unification.PrimeTransport.position_bijective
#print axioms Unification.PrimeTransport.firstPair_idle
#print axioms Unification.PrimeTransport.firstPair_adjacent
#print axioms Unification.PrimeTransport.secondPair_adjacent
#print axioms Unification.PrimeTransport.folded_edges
#print axioms Unification.PrimeTransport.wire_iterate
#print axioms Unification.PrimeTransport.wire_reflection
#print axioms Unification.PrimeTransport.wire_connected
#print axioms Unification.PrimeTransport.reindex_involutive
#print axioms Unification.PrimeTransport.reindex_continuous
#print axioms Unification.PrimeTransport.reindex_layers
#print axioms Unification.PrimeTransport.layer_continuous
#print axioms Unification.PrimeTransport.layer_involutive
#print axioms Unification.PrimeTransport.layer_normal
#print axioms Unification.PrimeTransport.step_folded
#print axioms Unification.PrimeTransport.step_layers
#print axioms Unification.PrimeTransport.wire_traversal
