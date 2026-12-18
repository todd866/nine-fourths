import Unification.HilbertHydrodynamics.UnrecordedResponse
import Unification.HilbertHydrodynamics.TraceSpine

/-!
# Matched prime frequencies and direct response without a register

The model uses a particular resonant interaction. Both ladders have
the same carrier at each index, and the half-difference drives the
calibrated bonds. The mathematical partner is a whole Hilbert state.
These results do not characterize consciousness or agency.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Bath Unification.BitFromIt.FiniteLifts Filter Topology Set

/-- Compatibility of subtraction with the two free rotations, at all times. -/
def carrierCompatible (p q : Nat.Primes) : Prop :=
  ∀ (j : ℕ) (t : ℝ) (a b : ℂ),
    rotor t (freq p j) * a - rotor t (freq q j) * b = rotor t (freq p j) * (a-b)

theorem carrier_match (p q : Nat.Primes) : carrierCompatible p q ↔ p = q := by
  constructor
  · intro h
    have e : freq p 0 = freq q 0 := by
      apply rotor_injective
      intro t
      simpa using (h 0 t 0 1).symm
    simp only [freq, pow_zero, pow_one] at e
    apply Subtype.ext
    apply Nat.cast_injective (R := ℝ)
    exact Real.strictMonoOn_log.injOn (show (0:ℝ) < p.val by exact_mod_cast p.property.pos)
      (show (0:ℝ) < q.val by exact_mod_cast q.property.pos) e
  · rintro rfl j t a b
    exact (mul_sub _ _ _).symm

theorem coupled_bonds {p : Nat.Primes} {F : ℕ → PairSpace → PairSpace}
    (hf : UnitBonds p F) (m d : l2) (t : ℝ) :
    ∃ v : l2, HasDerivAt (fun s => (coupled s (mixPair m d)).1) v t ∧
      HasDerivAt (fun s => (coupled s (mixPair m d)).2) (-v) t ∧
      ∀ i, (v i : ℂ) = incident F (splitPair (coupled t (mixPair m d))).2 i := by
  obtain ⟨h₁,h₂⟩ := coupled_rate m d t
  refine ⟨_, h₁, h₂, fun i => ?_⟩
  rw [coupled_mix, split_mix]
  exact (incident_eq hf _ i).symm

/-- If the difference has nonnegative entries and a positive fundamental, the relative energy
record does distinguish the input when the partner is specified. -/
theorem relative_identification {w u v : l2}
    (hu : Prepared (splitPair (u,w)).2) (hv : Prepared (splitPair (v,w)).2)
    {I : Set ℝ} (ho : IsOpen I) (hp : I ⊆ Ioi 0) (hne : I.Nonempty)
    (he : EqOn (firstTrace (splitPair (u,w)).2) (firstTrace (splitPair (v,w)).2) I) :
    u = v := by
  have d := trace_injective hu hv ho hp hne he
  change (1/2:ℝ) • (u-w) = (1/2:ℝ) • (v-w) at d
  have h := congrArg (fun x : l2 => (2:ℝ) • x) d
  simpa only [smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num, one_smul, sub_left_inj] using h

theorem observer_spine (p : Nat.Primes) (w : l2) (k : ℕ) :
    (∀ q, carrierCompatible p q ↔ p = q) ∧
    (∀ F, UnitBonds p F → ∀ (m d : l2) (t : ℝ),
      ∃ v : l2, HasDerivAt (fun s => (coupled s (mixPair m d)).1) v t ∧
        HasDerivAt (fun s => (coupled s (mixPair m d)).2) (-v) t ∧
        ∀ i, (v i : ℂ) = incident F (splitPair (coupled t (mixPair m d))).2 i) ∧
    (∀ z t, coupled (-t) (coupled t z) = z ∧ jointEnergy (coupled t z) = jointEnergy z ∧
      dist (coupled t z).1 (coupled t z).2 = dist z.1 z.2) ∧
    (∀ m d : l2, (∀ i, 0 ≤ d i) → ∀ i,
      Tendsto (fun t => (coupled t (mixPair m d)).2 i) atTop (𝓝 (m i))) ∧
    (encounter w k).2 = w ∧ (encounter w (k+1)).2 = w ∧
    prefixTrace k (encounter w k) = prefixTrace k (encounter w (k+1)) ∧
    Tendsto (fun t => (coupled t (encounter w k)).2 k -
      (coupled t (encounter w (k+1))).2 k) atTop (𝓝 1) :=
  ⟨carrier_match p, fun _ hf => coupled_bonds hf, fun z t =>
    ⟨coupled_inverse z t,coupled_energy z t,coupled_distance z t⟩,
    fun m _ ha i => (local_agreement m ha i).2, (encounter_start w k).2,
    (encounter_start w (k+1)).2, identical_pair_trace w k, partner_difference w k⟩

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.carrier_match
#print axioms HilbertSpine.Harmonic.coupled_bonds
#print axioms HilbertSpine.Harmonic.relative_identification
#print axioms HilbertSpine.Harmonic.observer_spine
