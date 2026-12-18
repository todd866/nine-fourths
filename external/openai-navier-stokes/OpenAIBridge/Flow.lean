import NavierStokes.R3ActualCandidate
import NavierStokes.R3FiniteEnergyComparison
import NavierStokes.ComparatorR3Theorem
import OpenAIBridge.EmergentTime

/-!
# OpenAI's Navier–Stokes blowup flow in emergent time

OpenAI's `NavierStokesAndEuler` (commit `8937a8f4`) constructs a smooth, compactly supported
velocity `u` with pressure `p` and force `f` on `[0, 1) × ℝ³` that solves the viscosity-one
Navier–Stokes equation and has unbounded speed as `t → 1⁻`
(`R3CompactCandidate.selected_compact_candidate`). For viscosity `ν > 0` its Clay statement (C),
`NavierStokes.Comparator.navier_stokes_breakdown_R3`, uses zero initial velocity and the force
`fν = rescaledForce ν f`, `fν (t, x) = ν² f (ν t, x)`. The matching viscosity-`ν` flow is
`uν (t, x) = ν u (ν t, x)` on `[0, 1/ν)` (`rescale ν ν u`), with pressure `ν² p (ν t, x)`.

**THEOREM.**
* `speed_continuousOn`: the peak speed `M(t) = sup_x ‖u (t, x)‖` of a field that is continuous
  on `[0, T) × ℝ³` and supported in a fixed compact set is continuous on `[0, T)`.
* `emergent_of_field`: for such a field, smooth on `[0, T) × ℝ³`, with time derivative `G`, the
  Premise P clock `w(t) = κ (L M(t) / ν)³ + w₀` has divergent registered time `∫₀ᵗ w` as soon as
  `M(t) ≥ A (T − t)^{-α}` on a final interval with `α ≥ 1/3`. Then `σ`, the inverse of
  `t ↦ ∫₀ᵗ w`, is a strictly increasing bijection `[0, ∞) → [0, T)`, and
  `v (τ, x) = u (σ τ, x)` satisfies `∂_τ v (τ, x) = G (σ τ, x) / w (σ τ)` for all `τ > 0`, `x`.
* `openai_flow_emergent`: for every `ν > 0`, OpenAI's flow `uν` solves the viscosity-`ν`
  Navier–Stokes equation with the force of their statement (C), which admits no global smooth
  finite-energy solution, and *if* its peak speed obeys a power lower bound
  `A (1/ν − t)^{-α} ≤ M(t)` near `1/ν` with `α ≥ 1/3` (Leray's bound is `α = 1/2`), then `uν` is
  a global solution of the emergent-time Navier–Stokes equation
  `∂_τ v = (−(v·∇)v + νΔv − ∇p + fν) / w` on `τ ∈ (0, ∞)`.
* `openai_flow_emergent_leray`: the same with Leray's hypothesis
  `∀ t ∈ [0, 1/ν), A (1/ν − t)^{-1/2} ≤ M(t)`.

**PREMISES.** The lower rate on the peak speed is a hypothesis here. OpenAI's library proves
only that the speed is unbounded near the blowup time (`SpeedUnboundedAtOne`). Leray's bound
holds for every smooth Navier–Stokes solution that blows up, but it is not proved in either
library at this commit.
-/

noncomputable section

namespace OpenAIBridge.Flow

open Set Filter MeasureTheory
open NavierStokes NavierStokes.ProblemStatement NavierStokes.ComparatorBridge
open OpenAIBridge.EmergentTime
open scoped ContDiff Topology

/-- The peak speed `sup_x ‖u (t, x)‖`. -/
def speed (u : VelocityField) (t : ℝ) : ℝ := ⨆ x : Space, ‖u (t, x)‖

lemma speed_nonneg (u : VelocityField) (t : ℝ) : 0 ≤ speed u t :=
  Real.iSup_nonneg fun _ => norm_nonneg _

/-- For a field supported in a compact set `K`, the peak speed is a supremum over `{0} ∪ K`. -/
lemma speed_eq_sSup {u : VelocityField} {K : Set Space} (hK : IsCompact K) {t : ℝ}
    (hc : Continuous fun x => u (t, x)) (hz : ∀ x, x ∉ K → u (t, x) = 0) :
    speed u t = sSup ((fun x => ‖u (t, x)‖) '' insert 0 K) := by
  set g : Space → ℝ := fun x => ‖u (t, x)‖
  have hbdd : BddAbove (g '' insert 0 K) :=
    ((hK.insert 0).image (continuous_norm.comp hc)).bddAbove
  have hne : (g '' insert 0 K).Nonempty := ⟨_, mem_image_of_mem g (mem_insert 0 K)⟩
  have hle : ∀ x, g x ≤ sSup (g '' insert 0 K) := by
    intro x
    by_cases hx : x ∈ K
    · exact le_csSup hbdd (mem_image_of_mem g (mem_insert_of_mem 0 hx))
    · have h0 : g x = 0 := by simp [g, hz x hx]
      rw [h0]
      exact (norm_nonneg _).trans (le_csSup hbdd (mem_image_of_mem g (mem_insert 0 K)))
  show iSup g = _
  apply le_antisymm
  · exact ciSup_le hle
  · refine csSup_le hne ?_
    rintro _ ⟨x, -, rfl⟩
    exact le_ciSup ⟨_, forall_mem_range.2 hle⟩ x

lemma speed_bddAbove {u : VelocityField} {K : Set Space} (hK : IsCompact K) {t : ℝ}
    (hc : Continuous fun x => u (t, x)) (hz : ∀ x, x ∉ K → u (t, x) = 0) :
    BddAbove (range fun x => ‖u (t, x)‖) := by
  obtain ⟨B, hB⟩ := ((hK.insert 0).image (continuous_norm.comp hc)).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y ∈ K
  · exact hB (mem_image_of_mem _ (mem_insert_of_mem 0 hy))
  · simp only [hz y hy, norm_zero]
    exact (norm_nonneg _).trans (hB (mem_image_of_mem _ (mem_insert 0 K)))

/-- **THEOREM**. The peak speed of a field continuous on `[0, T) × ℝ³` and supported in a fixed
compact set is continuous on `[0, T)`. -/
theorem speed_continuousOn {u : VelocityField} {T : ℝ} {K : Set Space} (hK : IsCompact K)
    (hc : ContinuousOn u (Ico 0 T ×ˢ univ))
    (hz : ∀ t ∈ Ico 0 T, ∀ x, x ∉ K → u (t, x) = 0) :
    ContinuousOn (speed u) (Ico 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hu : Continuous fun q : Ico (0 : ℝ) T × Space => u (q.1.1, q.2) :=
    hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.2, mem_univ _⟩)
  have hg : Continuous ↿(fun (t : Ico (0 : ℝ) T) (x : Space) => ‖u (t.1, x)‖) :=
    continuous_norm.comp hu
  have hs := (hK.insert 0).continuous_sSup hg
  convert hs using 1
  funext t
  exact speed_eq_sSup hK
    (hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨t.2, mem_univ _⟩))
    (hz t.1 t.2)

/-- A field smooth on `[0, T) × ℝ³` has its ordinary time derivative at interior times. -/
lemma hasDerivAt_time {u : VelocityField} {T : ℝ} (hs : ContDiffOn ℝ ∞ u (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : Space) :
    HasDerivAt (fun s => u (s, x)) (temporalDerivative u t x) t := by
  have h : ContDiffAt ℝ ∞ u (t, x) :=
    hs.contDiffAt (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) Filter.univ_mem)
  have hd : DifferentiableAt ℝ (fun s => u (s, x)) t :=
    (h.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  exact hd.hasDerivAt

/-- **THEOREM** (emergent time for a compactly supported smooth field). Let `u` be smooth on
`[0, T) × ℝ³`, supported in a fixed compact set, with time derivative `G` at interior times, and
let its peak speed satisfy `M(t) ≥ A (T − t)^{-α}` on `[t₀, T)` with `α ≥ 1/3`. Write
`w = κ (L M / ν)³ + w₀` for the Premise P clock. Then there is a change of clock `σ`, the inverse
of `t ↦ ∫₀ᵗ w`, mapping `[0, ∞)` strictly increasingly onto `[0, T)`, with `σ' = 1 / w(σ)`, and
`∂_τ u (σ τ, x) = G (σ τ) x / w (σ τ)` at every `τ > 0` and every `x`. -/
theorem emergent_of_field {u : VelocityField} {T : ℝ} (hT : 0 < T)
    (hs : ContDiffOn ℝ ∞ u (Ico 0 T ×ˢ univ)) {K : Set Space} (hK : IsCompact K)
    (hz : ∀ t ∈ Ico 0 T, ∀ x, x ∉ K → u (t, x) = 0) {G : ℝ → Space → Space}
    (hG : ∀ t ∈ Ioo 0 T, ∀ x, temporalDerivative u t x = G t x)
    {κ L ν w₀ A α t₀ : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hν : 0 < ν) (hw₀ : 0 < w₀)
    (hA : 0 < A) (hα : 1 / 3 ≤ α) (ht₀ : t₀ ∈ Ico 0 T)
    (hlow : ∀ t ∈ Ico t₀ T, A * (T - t) ^ (-α) ≤ speed u t) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Ici 0) ∧
      MapsTo σ (Ici 0) (Ico 0 T) ∧ SurjOn σ (Ici 0) (Ico 0 T) ∧
      (∀ t ∈ Ico 0 T, σ (∫ s in (0 : ℝ)..t, cubeRate κ L ν w₀ (speed u) s) = t) ∧
      (∀ τ > 0, HasDerivAt σ (cubeRate κ L ν w₀ (speed u) (σ τ))⁻¹ τ) ∧
      ∀ τ > 0, ∀ x, HasDerivAt (fun τ' => u (σ τ', x))
        ((cubeRate κ L ν w₀ (speed u) (σ τ))⁻¹ • G (σ τ) x) τ := by
  have hM : ContinuousOn (speed u) (Ico 0 T) := speed_continuousOn hK hs.continuousOn hz
  let R : Rate := cubeClock hT hκ hL hν hw₀ hM (fun t _ => speed_nonneg u t)
  have hdiv : Tendsto (regTime R) (𝓝[<] R.T) atTop :=
    cube_clock_diverges hT hκ hL hν hw₀ hA hα hM _ ht₀ hlow
  obtain ⟨h0, hmono, hmaps, hsurj, hderiv⟩ := sigma_bijective hdiv
  refine ⟨sigma R, h0, hmono, hmaps, hsurj, fun t ht => sigma_regTime hdiv ht, hderiv, ?_⟩
  refine emergent_pointwise hdiv (u := u) (G := G) ?_
  intro t ht x
  rw [← hG t ht x]
  exact hasDerivAt_time hs ht x

/-! ### OpenAI's flow -/

/-- The viscosity-`ν` Navier–Stokes right-hand side `−(u·∇)u + νΔu − ∇p + f`. -/
def nsRHS (ν : ℝ) (u : VelocityField) (p : PressureField) (f : VelocityField)
    (t : ℝ) (x : Space) : Space :=
  f (t, x) - advection u t x + ν • spatialLaplacian u t x - pressureGradient p t x

/-- The viscosity-`ν` flow `uν (t, x) = ν u (ν t, x)` is smooth on `[0, 1/ν) × ℝ³`. -/
lemma rescale_smoothOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} (hg : ContDiffOn ℝ ∞ g preSingularDomain) {ν : ℝ} (hν : 0 < ν)
    (a : ℝ) : ContDiffOn ℝ ∞ (rescale a ν g) (Ico 0 (1 / ν) ×ˢ univ) := by
  apply (hg.comp ((contDiff_fst.const_smul ν).prodMk contDiff_snd).contDiffOn ?_).const_smul a
  intro z hz
  refine ⟨⟨mul_nonneg hν.le hz.1.1, ?_⟩, mem_univ _⟩
  have := hz.1.2
  change ν * z.1 < 1
  rwa [lt_div_iff₀ hν, mul_comm] at this

/-- **THEOREM**. The viscosity-`ν` flow solves the viscosity-`ν` Navier–Stokes equation with
OpenAI's statement-(C) force `rescaledForce ν f`, on `(0, 1/ν)`. -/
theorem rescaled_equation {u : VelocityField} {p : PressureField} {f : VelocityField}
    (h : R3CompactCandidate.Properties u p f) {ν : ℝ} (hν : 0 < ν) {t : ℝ}
    (ht : t ∈ Ioo 0 (1 / ν)) (x : Space) :
    temporalDerivative (rescale ν ν u) t x =
      nsRHS ν (rescale ν ν u) (rescale (ν ^ 2) ν p) (rescaledForce ν f) t x := by
  have hνt : ν * t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hν ht.1, ?_⟩
    have := ht.2
    rwa [lt_div_iff₀ hν, mul_comm] at this
  have hdiff : DifferentiableAt ℝ (fun s => u (s, x)) (ν * t) := by
    have hs : ContDiffOn ℝ ∞ u (Ico 0 1 ×ˢ univ) := h.velocity_smooth
    exact (hasDerivAt_time hs hνt x).differentiableAt
  have heq := h.navier_stokes (ν * t) hνt x
  unfold navierStokesResidual at heq
  rw [nsRHS, rescale_temporalDerivative _ _ _ _ _ hdiff, rescale_advection, rescale_laplacian,
    rescale_gradient]
  have hf : rescaledForce ν f (t, x) = ν ^ 2 • f (ν * t, x) := rfl
  rw [hf, ← heq]
  simp only [smul_add, smul_sub, smul_smul]
  have : ν * ν = ν ^ 2 := by ring
  rw [this]
  abel

/-- The conclusions of `openai_flow_emergent` for any flow with OpenAI's compact candidate
properties. -/
theorem emergent_of_properties {u : VelocityField} {p : PressureField} {f : VelocityField}
    (h : R3CompactCandidate.Properties u p f) (ν : ℝ) (hν : 0 < ν) :
    Comparator.InitialVelocityConditionDecay (fun _ : Space => (0 : Space)) ∧
    Comparator.ForceConditionDecay (toComparator (rescaledForce ν f)) ∧
    ¬ (∃ v q, Comparator.NavierStokesExistenceAndSmoothnessRn ν (fun _ => 0)
        (toComparator (rescaledForce ν f)) v q) ∧
    ContDiffOn ℝ ∞ (rescale ν ν u) (Ico 0 (1 / ν) ×ˢ univ) ∧
    (∀ x, rescale ν ν u (0, x) = 0) ∧
    (∀ t ∈ Ioo 0 (1 / ν), ∀ x, temporalDerivative (rescale ν ν u) t x =
      nsRHS ν (rescale ν ν u) (rescale (ν ^ 2) ν p) (rescaledForce ν f) t x) ∧
    (∀ C : ℝ, ¬ ∀ t ∈ Ico 0 (1 / ν), speed (rescale ν ν u) t ≤ C) ∧
    ∀ κ L w₀ A α t₀ : ℝ, 0 < κ → 0 < L → 0 < w₀ → 0 < A → 1 / 3 ≤ α →
      t₀ ∈ Ico 0 (1 / ν) →
      (∀ t ∈ Ico t₀ (1 / ν), A * (1 / ν - t) ^ (-α) ≤ speed (rescale ν ν u) t) →
      ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Ici 0) ∧
        MapsTo σ (Ici 0) (Ico 0 (1 / ν)) ∧ SurjOn σ (Ici 0) (Ico 0 (1 / ν)) ∧
        (∀ t ∈ Ico 0 (1 / ν),
          σ (∫ s in (0 : ℝ)..t, cubeRate κ L ν w₀ (speed (rescale ν ν u)) s) = t) ∧
        (∀ τ > 0, HasDerivAt σ (cubeRate κ L ν w₀ (speed (rescale ν ν u)) (σ τ))⁻¹ τ) ∧
        ∀ τ > 0, ∀ x, HasDerivAt (fun τ' => rescale ν ν u (σ τ', x))
          ((cubeRate κ L ν w₀ (speed (rescale ν ν u)) (σ τ))⁻¹ •
            nsRHS ν (rescale ν ν u) (rescale (ν ^ 2) ν p) (rescaledForce ν f) (σ τ) x) τ := by
  have hT : (0 : ℝ) < 1 / ν := by positivity
  have hs := rescale_smoothOn h.velocity_smooth hν ν
  obtain ⟨K, hK, hKz⟩ := h.velocity_support
  have hz : ∀ t ∈ Ico 0 (1 / ν), ∀ x, x ∉ K → rescale ν ν u (t, x) = 0 := by
    intro t ht x hx
    have hνt : ν * t ∈ Ico (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hν.le ht.1, ?_⟩
      have := ht.2
      rwa [lt_div_iff₀ hν, mul_comm] at this
    simp [rescale, hKz (ν * t) hνt x hx]
  refine ⟨zero_initial_condition_decay, ?_, ?_, hs, ?_,
    fun t ht x => rescaled_equation h hν ht x, ?_, ?_⟩
  · obtain ⟨S, hS, hsupp⟩ := h.force_support
    exact CompactSpatialForceDecay.forceConditionDecay hS
      (rescale_smooth h.force_smooth (ν ^ 2) hν.le)
      (CompactSpatialForceDecay.rescale_supported hsupp (ν ^ 2) hν.le)
      (rescale_support h.force_time_support (ν ^ 2) hν)
  · rintro ⟨v, q, hv⟩
    exact compact_candidate_excludes_global_solution h (normalized_solution_Rn hν hv)
  · intro x
    simp [rescale, h.zero_initial_velocity x]
  · -- Unbounded speed: a bound `C` on `[0, 1/ν)` bounds `‖u‖` by `C / ν` on `[0, 1)`.
    intro C hC
    have hb : ∃ C' : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : Space, ‖u (t, x)‖ ≤ C' := by
      refine ⟨C / ν, fun t ht x => ?_⟩
      have ht' : t / ν ∈ Ico 0 (1 / ν) :=
        ⟨div_nonneg ht.1 hν.le, div_lt_div_of_pos_right ht.2 hν⟩
      have hcont : Continuous fun y => rescale ν ν u (t / ν, y) :=
        hs.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ => ⟨ht', mem_univ _⟩)
      have hbdd : BddAbove (range fun y => ‖rescale ν ν u (t / ν, y)‖) :=
        speed_bddAbove hK hcont (hz _ ht')
      have hle : ‖rescale ν ν u (t / ν, x)‖ ≤ C := (le_ciSup hbdd x).trans (hC _ ht')
      have hval : rescale ν ν u (t / ν, x) = ν • u (t, x) := by
        simp [rescale, mul_div_cancel₀ t hν.ne']
      rw [hval, norm_smul, Real.norm_of_nonneg hν.le] at hle
      rw [le_div_iff₀ hν]
      linarith
    exact unbounded_speed_excludes_uniform_bound h.speed_unbounded hb
  · intro κ L w₀ A α t₀ hκ hL hw₀ hA hα ht₀ hlow
    exact emergent_of_field hT hs hK hz (fun t ht x => rescaled_equation h hν ht x)
      hκ hL hν hw₀ hA hα ht₀ hlow

/-- **THEOREM** (OpenAI's flow in emergent time). For every viscosity `ν > 0` there are
OpenAI's velocity `u`, pressure `p` and force `f` (the compact whole-space flow of
`R3CompactCandidate.selected_compact_candidate`), such that:
* their viscosity-`ν` data, zero initial velocity and force `fν = rescaledForce ν f`, satisfy
  the hypotheses of Clay statement (C) and admit no global smooth finite-energy solution, which
  is OpenAI's `navier_stokes_breakdown_R3`;
* `uν = rescale ν ν u` is smooth on `[0, 1/ν) × ℝ³`, vanishes at `t = 0`, solves the
  viscosity-`ν` Navier–Stokes equation with force `fν` on `(0, 1/ν) × ℝ³`, and has unbounded
  speed near `1/ν`;
* for every Premise P clock `w = κ (L M / ν)³ + w₀` and every power lower bound
  `A (1/ν − t)^{-α} ≤ M(t)` on `[t₀, 1/ν)` with `α ≥ 1/3`, the change of clock `σ` inverting
  `∫₀ᵗ w` maps `[0, ∞)` strictly increasingly onto `[0, 1/ν)`, and `v (τ, x) = uν (σ τ, x)`
  solves `∂_τ v = (−(uν·∇)uν + νΔuν − ∇pν + fν)(σ τ, x) / w (σ τ)` for every `τ > 0` and `x`. -/
theorem openai_flow_emergent (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField,
      R3CompactCandidate.Properties u p f ∧
      Comparator.InitialVelocityConditionDecay (fun _ : Space => (0 : Space)) ∧
      Comparator.ForceConditionDecay (toComparator (rescaledForce ν f)) ∧
      ¬ (∃ v q, Comparator.NavierStokesExistenceAndSmoothnessRn ν (fun _ => 0)
          (toComparator (rescaledForce ν f)) v q) ∧
      ContDiffOn ℝ ∞ (rescale ν ν u) (Ico 0 (1 / ν) ×ˢ univ) ∧
      (∀ x, rescale ν ν u (0, x) = 0) ∧
      (∀ t ∈ Ioo 0 (1 / ν), ∀ x, temporalDerivative (rescale ν ν u) t x =
        nsRHS ν (rescale ν ν u) (rescale (ν ^ 2) ν p) (rescaledForce ν f) t x) ∧
      (∀ C : ℝ, ¬ ∀ t ∈ Ico 0 (1 / ν), speed (rescale ν ν u) t ≤ C) ∧
      ∀ κ L w₀ A α t₀ : ℝ, 0 < κ → 0 < L → 0 < w₀ → 0 < A → 1 / 3 ≤ α →
        t₀ ∈ Ico 0 (1 / ν) →
        (∀ t ∈ Ico t₀ (1 / ν), A * (1 / ν - t) ^ (-α) ≤ speed (rescale ν ν u) t) →
        ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Ici 0) ∧
          MapsTo σ (Ici 0) (Ico 0 (1 / ν)) ∧ SurjOn σ (Ici 0) (Ico 0 (1 / ν)) ∧
          (∀ t ∈ Ico 0 (1 / ν),
            σ (∫ s in (0 : ℝ)..t, cubeRate κ L ν w₀ (speed (rescale ν ν u)) s) = t) ∧
          (∀ τ > 0, HasDerivAt σ (cubeRate κ L ν w₀ (speed (rescale ν ν u)) (σ τ))⁻¹ τ) ∧
          ∀ τ > 0, ∀ x, HasDerivAt (fun τ' => rescale ν ν u (σ τ', x))
            ((cubeRate κ L ν w₀ (speed (rescale ν ν u)) (σ τ))⁻¹ •
              nsRHS ν (rescale ν ν u) (rescale (ν ^ 2) ν p) (rescaledForce ν f) (σ τ) x) τ := by
  obtain ⟨u, p, f, h⟩ := R3CompactCandidate.selected_compact_candidate
  exact ⟨u, p, f, h, emergent_of_properties h ν hν⟩

/-- **THEOREM** (OpenAI's flow in emergent time, under Leray's bound). For every `ν > 0`, the
viscosity-`ν` OpenAI flow `uν` on `[0, 1/ν)` with the statement-(C) force is a global solution
of the emergent-time Navier–Stokes equation on `τ ∈ (0, ∞)`, *provided* it obeys Leray's lower
bound `A (1/ν − t)^{-1/2} ≤ sup_x ‖uν (t, x)‖`. -/
theorem openai_flow_emergent_leray (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField,
      R3CompactCandidate.Properties u p f ∧
      ¬ (∃ v q, Comparator.NavierStokesExistenceAndSmoothnessRn ν (fun _ => 0)
          (toComparator (rescaledForce ν f)) v q) ∧
      ∀ κ L w₀ : ℝ, 0 < κ → 0 < L → 0 < w₀ →
        (∃ A > 0, ∀ t ∈ Ico 0 (1 / ν),
          A * (1 / ν - t) ^ (-(1 / 2 : ℝ)) ≤ speed (rescale ν ν u) t) →
        ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMonoOn σ (Ici 0) ∧
          MapsTo σ (Ici 0) (Ico 0 (1 / ν)) ∧ SurjOn σ (Ici 0) (Ico 0 (1 / ν)) ∧
          ∀ τ > 0, ∀ x, HasDerivAt (fun τ' => rescale ν ν u (σ τ', x))
            ((cubeRate κ L ν w₀ (speed (rescale ν ν u)) (σ τ))⁻¹ •
              nsRHS ν (rescale ν ν u) (rescale (ν ^ 2) ν p) (rescaledForce ν f) (σ τ) x) τ := by
  obtain ⟨u, p, f, h, -, -, hno, -, -, -, -, hem⟩ := openai_flow_emergent ν hν
  refine ⟨u, p, f, h, hno, fun κ L w₀ hκ hL hw₀ ⟨A, hA, hlow⟩ => ?_⟩
  obtain ⟨σ, h0, hmono, hmaps, hsurj, -, -, hd⟩ := hem κ L w₀ A (1 / 2) 0 hκ hL hw₀ hA
    (by norm_num) ⟨le_rfl, by positivity⟩ hlow
  exact ⟨σ, h0, hmono, hmaps, hsurj, hd⟩

end OpenAIBridge.Flow

#print axioms OpenAIBridge.Flow.speed_continuousOn
#print axioms OpenAIBridge.Flow.emergent_of_field
#print axioms OpenAIBridge.Flow.rescaled_equation
#print axioms OpenAIBridge.Flow.openai_flow_emergent
#print axioms OpenAIBridge.Flow.openai_flow_emergent_leray
