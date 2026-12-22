import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Stability on a compact range of preparation times

Two preparations separated by at least a prescribed amount have a positive
lower bound on their sampled separation. This bound can depend on
both the chosen time range and the requested accuracy.
-/

namespace HilbertSpine.ShearSector

/-- Exact identification by a fixed finite collection of continuous readings
gives uniform control of the inferred time on any compact set. -/
theorem compact_sample_stability (Y : ℝ → ℝ → ℝ) (S : Finset ℝ)
    (hcont : ∀ t, Continuous (fun s => Y s t))
    (hinj : ∀ s r, (∀ t ∈ S, Y s t = Y r t) → s = r)
    (K : Set ℝ) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ K, ∀ r ∈ K,
      (∀ t ∈ S, |Y s t - Y r t| < ε) → |s - r| < δ := by
  let f : ℝ → ↥S → ℝ := fun s t => Y s t
  have hf : Continuous f := continuous_pi fun t => hcont t
  let B : Set (ℝ × ℝ) := (K ×ˢ K) ∩ {x | δ ≤ |x.1 - x.2|}
  have hB : IsCompact B :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).abs)
  by_cases hne : B.Nonempty
  · have hc : Continuous (fun x : ℝ × ℝ => dist (f x.1) (f x.2)) :=
      (hf.comp continuous_fst).dist (hf.comp continuous_snd)
    obtain ⟨x, hx, hmin⟩ := hB.exists_isMinOn hne hc.continuousOn
    have hp : 0 < dist (f x.1) (f x.2) := by
      apply dist_pos.mpr
      intro h
      have he := hinj x.1 x.2 fun t ht => congrFun h ⟨t, ht⟩
      have hd : δ ≤ |x.1 - x.2| := hx.2
      rw [he, sub_self, abs_zero] at hd
      exact hδ.not_ge hd
    refine ⟨_, hp, ?_⟩
    intro s hs r hr hy
    by_contra! hsr
    have hl : dist (f s) (f r) < dist (f x.1) (f x.2) := by
      rw [dist_pi_lt_iff hp]
      intro t
      rw [Real.dist_eq]
      exact hy t t.property
    have hsrB : (s, r) ∈ B := ⟨⟨hs, hr⟩, hsr⟩
    have hbound := hmin hsrB
    exact hl.not_ge hbound
  · refine ⟨1, zero_lt_one, ?_⟩
    intro s hs r hr _
    exact lt_of_not_ge fun hsr => hne ⟨(s, r), ⟨hs, hr⟩, hsr⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.compact_sample_stability
