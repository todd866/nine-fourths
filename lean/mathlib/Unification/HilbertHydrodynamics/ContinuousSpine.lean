import Unification.HilbertHydrodynamics.ContinuousReadout
import Unification.HilbertHydrodynamics.ContinuousFront
import Unification.HilbertHydrodynamics.FlowRefinement
import Unification.HilbertHydrodynamics.OscillatorSpine

/-!
# Two realizations of the calibrated prime octave law

Each bond obeys the prime rotation symmetry, the quadratic and energy
conditions, and the same unit calibration. We now specify how to combine
bonds. Summing the incident contributions simultaneously gives the unique
continuous evolution. The old two-layer cycle approaches it upon refinement.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Filter Topology Unification.BitFromIt.FiniteLifts
open scoped RealInnerProductSpace

def UnitBonds (p : Nat.Primes) (F : ℕ → PairSpace → PairSpace) : Prop :=
  ∀ i, Quadratic (F i) ∧ Matches p i (F i) ∧ Tangent (F i) ∧ (F i (1,0)).2 = 1

theorem unit_bonds (p : Nat.Primes) : UnitBonds p (fun _ => law 1) := by
  intro i
  obtain ⟨hq,hm,ht⟩ := (generator p i (law 1)).mpr ⟨1,rfl⟩
  exact ⟨hq, hm, ht, by simp [law]⟩

def incident (F : ℕ → PairSpace → PairSpace) (u : l2) : ℕ → ℂ
  | 0 => (F 0 (u 0, u 1)).1
  | i+1 => (F i (u i, u (i+1))).2 + (F (i+1) (u (i+1), u (i+2))).1

def Driven (F : ℕ → PairSpace → PairSpace) (x : ℝ → l2) : Prop :=
  ∀ t, ∃ v : l2, HasDerivAt x v t ∧ ∀ i, (v i : ℂ) = incident F (x t) i

theorem incident_eq {p : Nat.Primes} {F : ℕ → PairSpace → PairSpace}
    (hf : UnitBonds p F) (u : l2) (i : ℕ) :
    incident F u i = (velocity u i : ℂ) := by
  have h (j : ℕ) := calibrated (hf j).1 (hf j).2.1 (hf j).2.2.1 (hf j).2.2.2
  cases i with
  | zero => simp only [incident, h, velocity, exchange_apply, incoming, zero_sub]
  | succ j =>
    simp only [incident, h, velocity, exchange_apply, incoming]
    rw [← Complex.ofReal_add, sq, sub_eq_add_neg]

theorem driven_iff {p : Nat.Primes} {F : ℕ → PairSpace → PairSpace}
    (hf : UnitBonds p F) (x : ℝ → l2) : Driven F x ↔ Evolves x := by
  constructor
  · intro hd t
    obtain ⟨v,hv,he⟩ := hd t
    have eq : v = velocity (x t) := by
      apply lp.ext
      funext i
      exact Complex.ofReal_injective ((he i).trans (incident_eq hf _ _))
    exact eq ▸ hv
  · exact fun hx t => ⟨_,hx t,fun i => (incident_eq hf _ i).symm⟩

theorem driven_unique {p : Nat.Primes} {F : ℕ → PairSpace → PairSpace}
    (hf : UnitBonds p F) (u : l2) : ∃! x : ℝ → l2, x 0 = u ∧ Driven F x := by
  refine ⟨stream u, ⟨stream_zero u, (driven_iff hf _).mpr (stream_evolves u)⟩, ?_⟩
  intro y hy
  exact evolution_unique ((driven_iff hf _).mp hy.2) (stream_evolves u)
    (hy.1.trans (stream_zero u).symm)

theorem refinement_limit (u : l2) {T : ℝ} (ht : 0 < T) :
    Tendsto (refineCycle u T) atTop (𝓝 (stream u T)) := by
  apply strong_of_same_norm _ (refine_coordinate u ht)
  intro n
  rw [refineCycle, scaled_repeat, stream_norm]

theorem stream_mode_energy {u : l2} (ha : ∀ i, 0 ≤ u i) (i : ℕ) :
    Tendsto (fun t => (stream u t i) ^ 2) atTop (𝓝 0) := by
  have d (m : ℕ) := continuous_cut_escape (stream_evolves u)
    (by rwa [stream_zero]) m
  simpa only [modeCut_succ, add_sub_cancel_left, sub_zero] using (d (i+1)).sub (d i)

theorem stream_population (p : Nat.Primes) {u : l2} (ha : ∀ i, 0 ≤ u i) :
    Tendsto (fun t => population p (pairModes (stream u t))) atTop (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  have h (n : ℕ) := profile_sum (pair_energy (stream u (s n)))
  have arg : Tendsto (fun j : ℕ => 2*j) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => by dsimp; omega) tendsto_id
  refine Chain.weighted_escape (f := fun n => profile (pairModes (stream u (s n))))
    (w := fun j => (freq p (2*j))⁻¹) (M := ‖u‖^2)
    (fun n j => (profile_bounds _ _).1) (fun n => (h n).1)
    (fun n => by simpa only [stream_norm] using (h n).2) ?_
    (fun j => inv_nonneg.mpr (freq_pos _ _).le)
    (tendsto_inv_atTop_zero.comp ((freq_high p).comp arg))
  intro j
  have q := (stream_mode_energy ha (2*j)).add ((stream_mode_energy ha (2*j+1)).div_const 2)
  simpa only [zero_div, add_zero, Function.comp_def, profile, pairModes] using q.comp hs

theorem shared_gap {u : l2} (ha : ∀ i, 0 ≤ u i) :
    Tendsto (fun n : ℕ => dist u (hilbertCycle^[n] u) ^ 2) atTop (𝓝 (2 * ‖u‖ ^ 2)) ∧
    Tendsto (fun t => dist u (stream u t) ^ 2) atTop (𝓝 (2 * ‖u‖ ^ 2)) :=
  ⟨orbit_gap (fun j => ⟨ha (2*j),ha (2*j+1)⟩), stream_gap ha⟩

theorem continuous_spine {p : Nat.Primes} {F : ℕ → PairSpace → PairSpace}
    (hf : UnitBonds p F) {u : l2} (ha : ∀ i, 0 ≤ u i) :
    (∀ x : ℝ → l2, x 0 = u ∧ Driven F x ↔ x = stream u) ∧
    (∀ s t, stream (stream u s) t = stream u (s+t)) ∧
    (∀ t, ‖stream u t‖ = ‖u‖) ∧
    (∀ T, 0 < T → Tendsto (refineCycle u T) atTop (𝓝 (stream u T))) ∧
    (∀ m, Tendsto (fun t => ‖finiteTrunc m (stream u t)‖ ^ 2) atTop (𝓝 0)) ∧
    (∀ v : l2, Tendsto (fun t => ⟪v, stream u t⟫) atTop (𝓝 0)) ∧
    Tendsto (fun t => dist u (stream u t) ^ 2) atTop (𝓝 (2 * ‖u‖ ^ 2)) ∧
    Tendsto (fun t => population p (pairModes (stream u t))) atTop (𝓝 0) := by
  have h : stream u 0 = u ∧ Driven F (stream u) :=
    ⟨stream_zero u, (driven_iff hf _).mpr (stream_evolves u)⟩
  exact ⟨fun x => ⟨fun hx => (driven_unique hf u).unique hx h, fun he => he.symm ▸ h⟩,
    stream_add u, stream_norm u, fun _ ht => refinement_limit u ht, stream_projection ha,
    stream_weak ha, stream_gap ha, stream_population p ha⟩

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.unit_bonds
#print axioms HilbertSpine.Harmonic.incident_eq
#print axioms HilbertSpine.Harmonic.driven_iff
#print axioms HilbertSpine.Harmonic.driven_unique
#print axioms HilbertSpine.Harmonic.refinement_limit
#print axioms HilbertSpine.Harmonic.stream_mode_energy
#print axioms HilbertSpine.Harmonic.stream_population
#print axioms HilbertSpine.Harmonic.shared_gap
#print axioms HilbertSpine.Harmonic.continuous_spine
