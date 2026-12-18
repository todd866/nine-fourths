import Unification.HilbertHydrodynamics.HistoryCut
import Unification.HilbertHydrodynamics.LadderProjection

/-!
# One Hilbert orbit for the reversible whole, the finite cut and the registrar

The prime fixes the physical frequency scale under the assumed octave
law. It does not select the sampled nonlinear gate. Its population,
the energy projected onto fixed modes and the memory all use the same
orbit of the same real vector.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology Unification.BitFromIt.FiniteLifts
open Unification.TimeFromReversibleWhole Unification.AgencyClause
open scoped RealInnerProductSpace

variable {M : Type} [Fintype M]

def hilbertWhole : ReversibleWhole l2 := ⟨hilbertCycle⟩

def hilbertCut (update : M → ℝ → M) : FiniteCut l2 ℝ M where
  obs u := u 0 ^ 2
  u := update

def hilbertRegistrar (update : M → ℝ → M) (m : M) (k : ℕ) :
    AgencyInterface l2 ℝ M ℝ where
  step := hilbertCycle
  invariant u := ‖u‖ ^ 2
  invariant_step u := congrArg (fun r : ℝ => r^2) (orbit_norm u 1)
  readout u := (registrar k (foldHistory (energyCut update) m)).readout (pairModes u)
  commit u := (hilbertCycle u) 0 ^ 2

theorem hilbert_fundamental (u : l2) (n : ℕ) :
    (hilbertCycle^[n] u) 0 ^ 2 = readEnergy (pairModes u) n := by
  rw [readEnergy, aAt, ← orbit_pairs]
  rfl

theorem same_memory (update : M → ℝ → M) (m : M) (t : ℕ) (u : l2) :
    recordAt hilbertWhole (hilbertCut update) m t u =
      recordAt harmonicWhole (energyCut update) m t (pairModes u) := by
  have folds (r : ℕ) (h : Fin r → ℝ) :
      foldHistory (hilbertCut update) m h = foldHistory (energyCut update) m h := by
    induction r with
    | zero => rfl
    | succ r ih => rw [foldHistory, foldHistory, ih]; rfl
  rw [recordAt, folds, record_samples]
  apply congrArg (fun samples : Fin t → ℝ => foldHistory (energyCut update) m samples)
  funext i
  exact hilbert_fundamental u i.val

theorem present_record (update : M → ℝ → M) (m : M) (k : ℕ) (u : l2) :
    (hilbertRegistrar update m k).readout (hilbertCycle^[k] u) =
      recordAt hilbertWhole (hilbertCut update) m (k+1) u ∧
    (hilbertRegistrar update m k).commit (hilbertCycle^[k] u) =
      readEnergy (pairModes u) (k+1) := by
  constructor
  · change (registrar k (foldHistory (energyCut update) m)).readout
      (pairModes (hilbertCycle^[k] u)) = _
    rw [orbit_pairs, registrar_cut_matches, same_memory]
  · rw [← hilbert_fundamental, Function.iterate_succ_apply']
    rfl

theorem finite_registrar_limit (update : M → ℝ → M) (m : M) (k : ℕ) (f : M → ℝ) :
    ∃ u : l2, ‖u‖ ^ 2 = 8/3 ∧ Aligned (pairModes u) ∧ u 0 = 1 ∧
      f (recordAt hilbertWhole (hilbertCut update) m (k+1) u) ≠
        (hilbertRegistrar update m k).commit (hilbertCycle^[k] u) := by
  obtain ⟨x, he, ha, h₀, h⟩ := finite_history_cut update m k f
  obtain ⟨u, rfl⟩ := pair_onto he
  refine ⟨u, (pair_energy u).unique he, ha, h₀, ?_⟩
  rw [same_memory, (present_record update m k u).2]
  exact h

theorem calibrated_orbit {u v : l2} {p q : Nat.Primes} (ha : Aligned (pairModes u))
    (hu : 0 < u 0) (hv : 0 ≤ v 0)
    (h : ∀ n : ℕ, (hilbertCycle^[n] u) 0 ^ 2 = (hilbertCycle^[n] v) 0 ^ 2)
    (hp : population p (pairModes u) = population q (pairModes v)) :
    u = v ∧ p = q := by
  have recs : ∀ n, readEnergy (pairModes u) n = readEnergy (pairModes v) n := by
    intro n
    rw [← hilbert_fundamental, ← hilbert_fundamental, h n]
  obtain ⟨e, eq⟩ := joint_identification (pair_energy u) (pair_energy v) ha hu hv recs hp
  exact ⟨pair_injective e, eq⟩

theorem orbit_gap {u : l2} (ha : Aligned (pairModes u)) :
    Tendsto (fun n : ℕ => dist u (hilbertCycle^[n] u) ^ 2) atTop (𝓝 (2 * ‖u‖ ^ 2)) := by
  simp only [dist_eq_norm, norm_sub_sq_real, orbit_norm]
  have h := ((tendsto_const_nhds (x := ‖u‖ ^ 2)).sub
    ((weak_escape ha u).const_mul 2)).add_const (‖u‖ ^ 2)
  rw [show ‖u‖ ^ 2 - 2 * (0 : ℝ) + ‖u‖ ^ 2 = 2 * ‖u‖ ^ 2 by ring] at h
  exact h

theorem basis_seed : pairModes (stdBasis 0) = seed := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp [pairModes, seed]
  · rw [seed, ite_eq_right hj]
    exact Prod.ext (stdBasis_apply_ne (show 2*j ≠ 0 by omega))
      (stdBasis_apply_ne (show 2*j+1 ≠ 0 by omega))

theorem seed_gap :
    Tendsto (fun n : ℕ => dist (stdBasis 0) (hilbertCycle^[n] (stdBasis 0)) ^ 2)
      atTop (𝓝 2) := by
  have he := pair_energy (stdBasis 0)
  rw [basis_seed] at he
  have h := orbit_gap (u := stdBasis 0) (by rw [basis_seed]; exact seed_ready.2)
  rw [he.unique seed_ready.1, mul_one] at h
  exact h

theorem oscillator_spine (p : Nat.Primes) {u : l2} (ha : Aligned (pairModes u))
    (update : M → ℝ → M) (m : M) :
    (∀ n : ℕ, ‖hilbertCycle^[n] u‖ = ‖u‖) ∧
    Tendsto (fun n : ℕ => dist u (hilbertCycle^[n] u) ^ 2) atTop (𝓝 (2 * ‖u‖ ^ 2)) ∧
    (∀ n : ℕ, Tendsto (fun j => ‖finiteTrunc j (hilbertCycle^[n] u)‖ ^ 2)
      atTop (𝓝 (‖u‖ ^ 2))) ∧
    (∀ j : ℕ, Tendsto (fun n : ℕ => ‖finiteTrunc j (hilbertCycle^[n] u)‖ ^ 2)
      atTop (𝓝 0)) ∧
    (∀ v : l2, Tendsto (fun n : ℕ => ⟪v, hilbertCycle^[n] u⟫) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => population p (pairModes (hilbertCycle^[n] u))) atTop (𝓝 0) ∧
    ∀ k : ℕ, (hilbertRegistrar update m k).readout (hilbertCycle^[k] u) =
      recordAt hilbertWhole (hilbertCut update) m (k+1) u := by
  refine ⟨orbit_norm u, orbit_gap ha, recover_energy u, projection_decay ha, weak_escape ha, ?_,
    fun k => (present_record update m k u).1⟩
  simp only [orbit_pairs]
  exact population_limit p (pair_energy u) ha

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.hilbert_fundamental
#print axioms HilbertSpine.Harmonic.same_memory
#print axioms HilbertSpine.Harmonic.present_record
#print axioms HilbertSpine.Harmonic.finite_registrar_limit
#print axioms HilbertSpine.Harmonic.calibrated_orbit
#print axioms HilbertSpine.Harmonic.orbit_gap
#print axioms HilbertSpine.Harmonic.basis_seed
#print axioms HilbertSpine.Harmonic.seed_gap
#print axioms HilbertSpine.Harmonic.oscillator_spine
