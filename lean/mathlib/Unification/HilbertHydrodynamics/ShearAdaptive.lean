import Unification.HilbertHydrodynamics.ShearRecovery

/-!
# Adaptive sampling of the reciprocal band

Record each query time and all three exact readings, newest first.
The next time, decoder and stopping rule may be arbitrary deterministic
functions of that transcript. Only the run with zero readings needs to
terminate. Its finite query set determines an adversarial unit input.
-/

noncomputable section
namespace HilbertSpine.ShearSector

abbrev BandSample := ℝ × (ℝ × ℝ × ℝ)

def sampleHistory (next : List BandSample → ℝ) (read : ℝ → ℝ × ℝ × ℝ) :
    ℕ → List BandSample
  | 0 => []
  | k + 1 =>
    let history := sampleHistory next read k
    let t := next history
    (t, read t) :: history

/-- A unit input can reproduce every prefix of the zero transcript while
remaining below any prescribed positive tolerance on a compact window. -/
theorem adaptive_window (b g ω γ : ℝ) (m : ℕ) (next : List BandSample → ℝ)
    (decode : List BandSample → Band) (K : Set ℝ) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Band, ‖u‖ = 1 ∧
      (∀ k ≤ m, sampleHistory next (fun t => bandObservation b g ω γ t u) k =
        sampleHistory next 0 k) ∧
      (∀ t ∈ K, ‖bandObservation b g ω γ t u‖ < ε) ∧
      1 ≤ ‖decode (sampleHistory next (fun t => bandObservation b g ω γ t u) m) - u‖ := by
  classical
  let S := (Finset.range m).image (fun k => next (sampleHistory next 0 k))
  obtain ⟨u, hu, hz, hs, he⟩ :=
    ambiguous_unit b g ω γ K hK S hε (decode (sampleHistory next 0 m))
  have replay (k : ℕ) (hk : k ≤ m) :
      sampleHistory next (fun t => bandObservation b g ω γ t u) k =
        sampleHistory next 0 k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hmem : next (sampleHistory next 0 k) ∈ S :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      simp only [sampleHistory, ih (Nat.le_of_succ_le hk), hz _ hmem, Pi.zero_apply]
  exact ⟨u, hu, replay, hs, by rw [replay m le_rfl]; exact he⟩

theorem adaptive_schedule (b g ω γ : ℝ) (m : ℕ) (next : List BandSample → ℝ)
    (decode : List BandSample → Band) :
    ∃ u : Band, ‖u‖ = 1 ∧
      1 ≤ ‖decode (sampleHistory next (fun t => bandObservation b g ω γ t u) m) - u‖ := by
  obtain ⟨u, hu, _, _, he⟩ := adaptive_window b g ω γ m next decode ∅
    isCompact_empty (by norm_num : (0 : ℝ) < 1)
  exact ⟨u, hu, he⟩

def FirstStop (next : List BandSample → ℝ) (stop : List BandSample → Prop)
    (read : ℝ → ℝ × ℝ × ℝ) (m : ℕ) : Prop :=
  stop (sampleHistory next read m) ∧ ∀ k < m, ¬ stop (sampleHistory next read k)

/-- The same input forces the same first stopping time as the zero input.
No global bound on the number of queries is required. -/
theorem adaptive_stop (b g ω γ : ℝ) (next : List BandSample → ℝ)
    (stop : List BandSample → Prop) (decode : List BandSample → Band)
    {m : ℕ} (hm : FirstStop next stop 0 m) :
    ∃ u : Band, ‖u‖ = 1 ∧ FirstStop next stop (fun t => bandObservation b g ω γ t u) m ∧
      1 ≤ ‖decode (sampleHistory next (fun t => bandObservation b g ω γ t u) m) - u‖ := by
  obtain ⟨u, hu, replay, _, he⟩ := adaptive_window b g ω γ m next decode ∅
    isCompact_empty (by norm_num : (0 : ℝ) < 1)
  refine ⟨u, hu, ⟨?_, ?_⟩, he⟩
  · rw [replay m le_rfl]
    exact hm.1
  · intro k hk
    rw [replay k hk.le]
    exact hm.2 k hk

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.adaptive_window
#print axioms HilbertSpine.ShearSector.adaptive_schedule
#print axioms HilbertSpine.ShearSector.adaptive_stop
