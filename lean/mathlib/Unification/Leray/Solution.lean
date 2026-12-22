import Unification.Leray.HeatKernel

/-!
# Smooth compactly supported Navier–Stokes solutions on ℝ³ and their peak speed

The solution class for Leray's lower bound. A `Solution ν T` is a velocity `u`, a pressure `p`
and a force `f` on `[0, T) × ℝ³` with

* `u`, `p` jointly `C^∞` on `[0, T) × ℝ³`, `f` jointly `C^∞` and bounded;
* `∂ₜu + (u·∇)u − ν Δu + ∇p = f` for `0 < t < T`, and `∇·u = 0` for `0 ≤ t < T`;
* one compact set `K` containing the spatial support of every slice `u(t)`, `0 ≤ t < T`.

This is the class of OpenAI's September 2026 construction (`CandidateProperties` in its
`NavierStokes/R3/ProblemStatement.lean`, Apache-2.0), with the singular time `T` in place of `1`
and the energy and pressure-support conditions dropped (they are not used).

With `f = 0` the class is expected to contain only `u = 0`: unique continuation for the
vorticity equation forces a solution that vanishes off `K` to vanish (not formalised; see
`Unification.Leray.DuhamelProof`). With a force it has non-zero members
(`exists_forced_solution` in `Unification.Leray.ForcedExample`).

The peak speed is `S.speed t = ⨆ x, ‖u(t, x)‖ = ‖u(t)‖_∞`.

**THEOREM** (`norm_le_speed`, `speed_nonneg`). `‖u(t, x)‖ ≤ ‖u(t)‖_∞` and `0 ≤ ‖u(t)‖_∞`.

**THEOREM** (`speed_continuousOn`). `t ↦ ‖u(t)‖_∞` is continuous on `[0, T)`. The common compact
support makes the supremum one over a compact set (`IsCompact.continuous_sSup`).
-/

namespace Unification.Leray

open Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

/-- The Navier–Stokes residual `∂ₜu + (u·∇)u − ν Δu + ∇p` at `(t, x)`, with
`Δu = ∑ᵢ ∂ᵢ²u` in the standard basis. -/
def nsResidual (ν : ℝ) (u : ℝ → Space → Space) (p : ℝ → Space → ℝ) (t : ℝ) (x : Space) :
    Space :=
  deriv (fun τ => u τ x) t + fderiv ℝ (u t) x (u t x) -
    ν • (∑ i : Fin 3, iteratedFDeriv ℝ 2 (u t) x
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)]) +
    gradient (p t) x

/-- The divergence `∇·u(t)` at `x`: the trace of the spatial derivative. -/
def divergence (u : ℝ → Space → Space) (t : ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ) : Space)
    (fderiv ℝ (u t) x (EuclideanSpace.single i (1 : ℝ)))

/-- A smooth Navier–Stokes solution on `[0, T) × ℝ³` with viscosity `ν`, compactly supported in
space uniformly in time, driven by a smooth bounded force. -/
structure Solution (ν T : ℝ) where
  u : ℝ → Space → Space
  p : ℝ → Space → ℝ
  f : ℝ → Space → Space
  ν_pos : 0 < ν
  T_pos : 0 < T
  u_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2) (Ico 0 T ×ˢ univ)
  p_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Space => p z.1 z.2) (Ico 0 T ×ˢ univ)
  f_smooth : ContDiff ℝ ∞ (fun z : ℝ × Space => f z.1 z.2)
  f_bounded : ∃ Fmax : ℝ, ∀ t x, ‖f t x‖ ≤ Fmax
  /-- One compact set holds the spatial support of every slice. -/
  K : Set Space
  K_compact : IsCompact K
  u_support : ∀ t ∈ Ico 0 T, ∀ x ∉ K, u t x = 0
  divergence_free : ∀ t ∈ Ico 0 T, ∀ x, divergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo 0 T, ∀ x, nsResidual ν u p t x = f t x

namespace Solution

variable {ν T : ℝ} (S : Solution ν T)

/-- The peak speed `‖u(t)‖_∞ = ⨆ x, ‖u(t, x)‖`. -/
def speed (t : ℝ) : ℝ := ⨆ x, ‖S.u t x‖

/-- The support set with the origin added, so that it is nonempty. -/
def K₀ : Set Space := insert 0 S.K

lemma K₀_compact : IsCompact S.K₀ := S.K_compact.insert 0

lemma K₀_nonempty : S.K₀.Nonempty := ⟨0, mem_insert _ _⟩

lemma u_continuousOn : ContinuousOn (fun z : ℝ × Space => S.u z.1 z.2) (Ico 0 T ×ˢ univ) :=
  S.u_smooth.continuousOn

lemma slice_continuous {t : ℝ} (ht : t ∈ Ico 0 T) : Continuous (S.u t) := by
  have h := S.u_continuousOn
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : ContinuousOn (fun y : Space => S.u t y) univ :=
    h.comp (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨ht, trivial⟩)
  exact (hc x trivial).continuousAt Filter.univ_mem

lemma bddAbove_image {t : ℝ} (ht : t ∈ Ico 0 T) :
    BddAbove ((fun x => ‖S.u t x‖) '' S.K₀) :=
  (S.K₀_compact.image (S.slice_continuous ht).norm).bddAbove

lemma norm_le_sSup {t : ℝ} (ht : t ∈ Ico 0 T) (x : Space) :
    ‖S.u t x‖ ≤ sSup ((fun x => ‖S.u t x‖) '' S.K₀) := by
  by_cases hx : x ∈ S.K₀
  · exact le_csSup (S.bddAbove_image ht) ⟨x, hx, rfl⟩
  · have hxK : x ∉ S.K := fun h => hx (mem_insert_of_mem _ h)
    rw [S.u_support t ht x hxK, norm_zero]
    exact (norm_nonneg _).trans (le_csSup (S.bddAbove_image ht) ⟨0, mem_insert _ _, rfl⟩)

lemma bddAbove_range {t : ℝ} (ht : t ∈ Ico 0 T) : BddAbove (range fun x => ‖S.u t x‖) :=
  ⟨_, by rintro _ ⟨x, rfl⟩; exact S.norm_le_sSup ht x⟩

/-- `‖u(t)‖_∞` is the supremum over the compact support set. -/
lemma speed_eq_sSup {t : ℝ} (ht : t ∈ Ico 0 T) :
    S.speed t = sSup ((fun x => ‖S.u t x‖) '' S.K₀) := by
  refine le_antisymm (ciSup_le (S.norm_le_sSup ht)) ?_
  refine csSup_le (S.K₀_nonempty.image _) ?_
  rintro _ ⟨x, -, rfl⟩
  exact le_ciSup (S.bddAbove_range ht) x

/-- **THEOREM**. `‖u(t, x)‖ ≤ ‖u(t)‖_∞`. -/
theorem norm_le_speed {t : ℝ} (ht : t ∈ Ico 0 T) (x : Space) : ‖S.u t x‖ ≤ S.speed t :=
  le_ciSup (S.bddAbove_range ht) x

/-- **THEOREM**. `0 ≤ ‖u(t)‖_∞`. -/
theorem speed_nonneg {t : ℝ} (ht : t ∈ Ico 0 T) : 0 ≤ S.speed t :=
  (norm_nonneg _).trans (S.norm_le_speed ht 0)

/-- **THEOREM**. The peak speed is continuous on `[0, T)`. -/
theorem speed_continuousOn : ContinuousOn (S.speed) (Ico 0 T) := by
  intro t ht
  -- work on `[0, t₁]` with `t < t₁ < T`, clamping time into it
  obtain ⟨t₁, htt₁, ht₁T⟩ := exists_between ht.2
  have h0t₁ : (0 : ℝ) ≤ t₁ := ht.1.trans htt₁.le
  let π₁ : ℝ → Icc (0 : ℝ) t₁ := projIcc 0 t₁ h0t₁
  let g : ℝ → Space → ℝ := fun τ x => ‖S.u (π₁ τ : ℝ) x‖
  have hg : Continuous (fun z : ℝ × Space => g z.1 z.2) := by
    have hsub : MapsTo (fun z : ℝ × Space => ((π₁ z.1 : ℝ), z.2)) univ (Ico 0 T ×ˢ univ) :=
      fun z _ => ⟨⟨(π₁ z.1).2.1, lt_of_le_of_lt (π₁ z.1).2.2 ht₁T⟩, trivial⟩
    have hc : Continuous (fun z : ℝ × Space => ((π₁ z.1 : ℝ), z.2)) := by
      have : Continuous fun τ : ℝ => (π₁ τ : ℝ) := continuous_subtype_val.comp continuous_projIcc
      fun_prop
    have := (S.u_continuousOn.comp hc.continuousOn hsub)
    exact (continuousOn_univ.mp this).norm
  have hcs := S.K₀_compact.continuous_sSup (f := g) hg
  have heq : ∀ τ ∈ Icc 0 t₁, S.speed τ = sSup (g τ '' S.K₀) := by
    intro τ hτ
    have hτ' : τ ∈ Ico 0 T := ⟨hτ.1, lt_of_le_of_lt hτ.2 ht₁T⟩
    rw [S.speed_eq_sSup hτ']
    simp only [g, π₁, projIcc_of_mem h0t₁ hτ]
  have hev : S.speed =ᶠ[𝓝[Ico 0 T] t] fun τ => sSup (g τ '' S.K₀) := by
    filter_upwards [inter_mem_nhdsWithin (Ico 0 T) (Iio_mem_nhds htt₁), self_mem_nhdsWithin]
      with τ hτ hτ'
    exact heq τ ⟨hτ'.1, hτ.2.le⟩
  exact (hcs.continuousAt.continuousWithinAt).congr_of_eventuallyEq hev
    (heq t ⟨ht.1, htt₁.le⟩)

end Solution

end

end Unification.Leray

#print axioms Unification.Leray.Solution.norm_le_speed
#print axioms Unification.Leray.Solution.speed_nonneg
#print axioms Unification.Leray.Solution.speed_continuousOn
