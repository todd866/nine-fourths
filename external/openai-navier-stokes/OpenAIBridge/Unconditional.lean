import OpenAIBridge.Flow
import OpenAIBridge.Rate

/-!
# OpenAI's blowup flow is global in emergent time, unconditionally

**THEOREM.** `openai_flow_emergent_unconditional`: for every viscosity `ν > 0`, OpenAI's
viscosity-`ν` flow `uν (t, x) = ν u (ν t, x)` on `[0, 1/ν)` has these properties:
* its data are the data of their Clay statement (C), so there is no global smooth finite-energy
  solution;
* it solves the viscosity-`ν` Navier–Stokes equation with that force;
* for every Premise P clock `w = κ (L sup_x ‖uν‖ / ν)³ + w₀`, the inverse `σ` of
  `t ↦ ∫₀ᵗ w` maps `[0, ∞)` strictly increasingly onto `[0, 1/ν)`, and
  `v (τ, x) = uν (σ τ, x)` solves the emergent-time Navier–Stokes equation
  `∂_τ v = (−(uν·∇)uν + νΔuν − ∇pν + fν)(σ τ, x) / w (σ τ)` for every `τ > 0` and every `x`.

No Leray hypothesis is needed. Registered time diverges because the speed at the origin is
`j (1 − t)^{-(1/2+h)}` near `t = 1` (`Rate.selected_compact_candidate_rate`), and
`3 (1/2 + h) ≥ 1`.
-/

noncomputable section

namespace OpenAIBridge.Unconditional

open Set Filter
open NavierStokes NavierStokes.ProblemStatement NavierStokes.ComparatorBridge
open OpenAIBridge.EmergentTime OpenAIBridge.Flow
open scoped ContDiff

/-- The rescaled speed bound: from `c (1 − s)^{-β} ≤ ‖u (s, 0)‖` on `[t₀, 1)` to
`ν c ν^{-β} (1/ν − t)^{-β} ≤ sup_x ‖uν (t, x)‖` on `[t₀/ν, 1/ν)`. -/
lemma rescaled_rate {u : VelocityField} {p : PressureField} {f : VelocityField}
    (h : R3CompactCandidate.Properties u p f) {ν : ℝ} (hν : 0 < ν) {c β t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hlow : ∀ t ∈ Ico t₀ 1, c * (1 - t) ^ (-β) ≤ ‖u (t, 0)‖) :
    ∀ t ∈ Ico (t₀ / ν) (1 / ν),
      ν * c * ν ^ (-β) * (1 / ν - t) ^ (-β) ≤ speed (rescale ν ν u) t := by
  intro t ht
  obtain ⟨K, hK, hKz⟩ := h.velocity_support
  have hs : ν * t ∈ Ico t₀ 1 := by
    refine ⟨?_, ?_⟩
    · have := ht.1
      rwa [div_le_iff₀ hν, mul_comm] at this
    · have := ht.2
      rwa [lt_div_iff₀ hν, mul_comm] at this
  have hs' : ν * t ∈ Ico (0 : ℝ) 1 := ⟨ht₀.trans hs.1, hs.2⟩
  -- The speed dominates the value at the origin.
  have hcont : Continuous fun y => rescale ν ν u (t, y) := by
    have : Continuous fun y => u (ν * t, y) :=
      h.velocity_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hs', mem_univ _⟩)
    exact this.const_smul ν
  have hz : ∀ y, y ∉ K → rescale ν ν u (t, y) = 0 := by
    intro y hy
    simp [rescale, hKz (ν * t) hs' y hy]
  have hle : ‖rescale ν ν u (t, 0)‖ ≤ speed (rescale ν ν u) t :=
    le_ciSup (speed_bddAbove hK hcont hz) 0
  have hval : ‖rescale ν ν u (t, 0)‖ = ν * ‖u (ν * t, 0)‖ := by
    simp [rescale, norm_smul, Real.norm_of_nonneg hν.le]
  refine le_trans ?_ hle
  rw [hval]
  have hgap : 0 < 1 - ν * t := sub_pos.mpr hs.2
  have hsplit : 1 / ν - t = (1 - ν * t) / ν := by field_simp
  have hνb : 0 < ν ^ (-β) := Real.rpow_pos_of_pos hν _
  rw [hsplit, Real.div_rpow hgap.le hν.le]
  have : ν * c * ν ^ (-β) * ((1 - ν * t) ^ (-β) / ν ^ (-β)) = ν * (c * (1 - ν * t) ^ (-β)) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (hlow _ hs) hν.le

/-- **THEOREM** (OpenAI's blowup is global in emergent time, unconditionally). For every
viscosity `ν > 0` there are OpenAI's velocity `u`, pressure `p` and force `f` such that the
viscosity-`ν` data of their Clay statement (C) admit no global smooth finite-energy solution,
`uν = rescale ν ν u` solves the viscosity-`ν` Navier–Stokes equation with force
`fν = rescaledForce ν f` on `(0, 1/ν) × ℝ³`, and for every Premise P clock
`w = κ (L sup_x ‖uν‖ / ν)³ + w₀` the inverse `σ` of `t ↦ ∫₀ᵗ w` is a strictly increasing
bijection `[0, ∞) → [0, 1/ν)` along which `v (τ, x) = uν (σ τ, x)` solves the emergent-time
Navier–Stokes equation at every `τ > 0` and every `x`. -/
theorem openai_flow_emergent_unconditional (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField,
      R3CompactCandidate.Properties u p f ∧
      ¬ (∃ v q, Comparator.NavierStokesExistenceAndSmoothnessRn ν (fun _ => 0)
          (toComparator (rescaledForce ν f)) v q) ∧
      (∀ t ∈ Ioo 0 (1 / ν), ∀ x, temporalDerivative (rescale ν ν u) t x =
        nsRHS ν (rescale ν ν u) (rescale (ν ^ 2) ν p) (rescaledForce ν f) t x) ∧
      ∀ κ L w₀ : ℝ, 0 < κ → 0 < L → 0 < w₀ →
        ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Ici 0) ∧
          MapsTo σ (Ici 0) (Ico 0 (1 / ν)) ∧ SurjOn σ (Ici 0) (Ico 0 (1 / ν)) ∧
          (∀ t ∈ Ico 0 (1 / ν),
            σ (∫ s in (0 : ℝ)..t, cubeRate κ L ν w₀ (speed (rescale ν ν u)) s) = t) ∧
          (∀ τ > 0, HasDerivAt σ (cubeRate κ L ν w₀ (speed (rescale ν ν u)) (σ τ))⁻¹ τ) ∧
          ∀ τ > 0, ∀ x, HasDerivAt (fun τ' => rescale ν ν u (σ τ', x))
            ((cubeRate κ L ν w₀ (speed (rescale ν ν u)) (σ τ))⁻¹ •
              nsRHS ν (rescale ν ν u) (rescale (ν ^ 2) ν p) (rescaledForce ν f) (σ τ) x) τ := by
  obtain ⟨u, p, f, hp, c, hc, β, hβ, t₀, ht₀, hlow⟩ := Rate.selected_compact_candidate_rate
  obtain ⟨-, -, hno, -, -, heq, -, hem⟩ := emergent_of_properties hp ν hν
  refine ⟨u, p, f, hp, hno, heq, fun κ L w₀ hκ hL hw₀ => ?_⟩
  exact hem κ L w₀ (ν * c * ν ^ (-β)) β (t₀ / ν) hκ hL hw₀
    (by have := Real.rpow_pos_of_pos hν (-β); positivity) (by linarith)
    ⟨div_nonneg ht₀.1 hν.le, div_lt_div_of_pos_right ht₀.2 hν⟩
    (rescaled_rate hp hν ht₀.1 hlow)

/-- The emergent-time fields: `v (τ, x) = uν (σ τ, x)` and likewise for pressure and force. -/
def emergentField {V : Type*} (σ : ℝ → ℝ) (g : SpaceTime → V) : SpaceTime → V :=
  fun z => g (σ z.1, z.2)

/-- **THEOREM** (the emergent-time Navier–Stokes equation, closed form). For every `ν > 0`,
OpenAI's statement-(C) data at viscosity `ν` admit no global smooth finite-energy solution, and
for every Premise P clock there is a strictly increasing bijection `σ : [0, ∞) → [0, 1/ν)` such
that `v = uν ∘ σ`, `q = pν ∘ σ`, `g = fν ∘ σ` satisfy, for every `τ > 0` and `x`,

    ∂_τ v (τ, x) = (−(v·∇)v + νΔv − ∇q + g)(τ, x) / (κ (L sup_y ‖v (τ, y)‖ / ν)³ + w₀),

with `v (0, ·) = 0` and `div v = 0` for all `τ ≥ 0`. Every quantity on the right is evaluated on
the emergent-time fields at `τ`. The solution exists for all `τ ∈ [0, ∞)`. -/
theorem openai_emergent_solution (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField,
      R3CompactCandidate.Properties u p f ∧
      ¬ (∃ v q, Comparator.NavierStokesExistenceAndSmoothnessRn ν (fun _ => 0)
          (toComparator (rescaledForce ν f)) v q) ∧
      ∀ κ L w₀ : ℝ, 0 < κ → 0 < L → 0 < w₀ →
        ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Ici 0) ∧
          MapsTo σ (Ici 0) (Ico 0 (1 / ν)) ∧ SurjOn σ (Ici 0) (Ico 0 (1 / ν)) ∧
          (∀ x, emergentField σ (rescale ν ν u) (0, x) = 0) ∧
          (∀ τ ≥ 0, ∀ x, spatialDivergence (emergentField σ (rescale ν ν u)) τ x = 0) ∧
          ∀ τ > 0, ∀ x, HasDerivAt (fun τ' => emergentField σ (rescale ν ν u) (τ', x))
            ((cubeRate κ L ν w₀ (speed (emergentField σ (rescale ν ν u))) τ)⁻¹ •
              nsRHS ν (emergentField σ (rescale ν ν u))
                (emergentField σ (rescale (ν ^ 2) ν p))
                (emergentField σ (rescaledForce ν f)) τ x) τ := by
  obtain ⟨u, p, f, hp, hno, -, hem⟩ := openai_flow_emergent_unconditional ν hν
  refine ⟨u, p, f, hp, hno, fun κ L w₀ hκ hL hw₀ => ?_⟩
  obtain ⟨σ, h0, hmono, hmaps, hsurj, -, -, hd⟩ := hem κ L w₀ hκ hL hw₀
  refine ⟨σ, h0, hmono, hmaps, hsurj, ?_, ?_, fun τ hτ x => hd τ hτ x⟩
  · intro x
    simp [emergentField, h0, rescale, hp.zero_initial_velocity x]
  · intro τ hτ x
    have hm := hmaps hτ
    have hνt : ν * σ τ ∈ Ico (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hν.le hm.1, ?_⟩
      have := hm.2
      rwa [lt_div_iff₀ hν, mul_comm] at this
    change spatialDivergence (rescale ν ν u) (σ τ) x = 0
    rw [rescale_divergence, hp.divergence_free _ hνt x, mul_zero]

end OpenAIBridge.Unconditional

#print axioms OpenAIBridge.Unconditional.openai_flow_emergent_unconditional
#print axioms OpenAIBridge.Unconditional.openai_emergent_solution
