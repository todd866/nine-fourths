import Unification.ModeRepertoire

/-!
# Retention under changing detuning

Use the phase measured from the chosen branch and the memory in its
orientation. Shifting the phase by π and negating the memory preserves
the two equations. The result concerns a prepared sign and makes no
assumption that the varying input eventually settles.
-/

namespace ModeLock
open Set Filter Real
open scoped Topology
noncomputable section

private theorem backward {f : ℝ → ℝ} {t d a : ℝ} (ht : 0 < t)
    (prev : ∀ x ∈ Ioo 0 t, a < f x) (hit : f t = a)
    (der : HasDerivAt f d t) (pos : 0 < d) : False := by
  have rise := (hasDerivAt_iff_tendsto_slope_left_right.mp der).1.eventually
    (lt_mem_nhds pos)
  obtain ⟨x,hx,h⟩ := ((show ∀ᶠ x in 𝓝[<] t, x ∈ Ioo 0 t from
    Ioo_mem_nhdsLT ht).and rise).exists
  have good : 0 < slope f t x := h
  rw [slope_comm] at good
  exact (prev x hx).not_ge (((slope_pos_iff_of_le hx.2.le).mp good).le.trans hit.le)

/-- Either coordinate may hit the edge first. At a corner it suffices
that the first coordinate points strictly inside. -/
theorem corner {f g : ℝ → ℝ} {a : ℝ} (cf : Continuous f) (cg : Continuous g)
    (start : a < f 0 ∧ a < g 0)
    (edge : ∀ t : ℝ, 0 < t → f t = a → a ≤ g t → ∃ d, HasDerivAt f d t ∧ 0 < d)
    (side : ∀ t : ℝ, 0 < t → a < f t → g t = a → ∃ d, HasDerivAt g d t ∧ 0 < d) :
    ∀ t : ℝ, 0 ≤ t → a < f t ∧ a < g t := by
  intro y hy
  by_contra bad
  let S := Ici (0 : ℝ) ∩ ({x | f x ≤ a} ∪ {x | g x ≤ a})
  have ne : S.Nonempty := ⟨y,hy,by
    change f y ≤ a ∨ g y ≤ a
    by_contra! h
    exact bad h⟩
  have closed : IsClosed S := isClosed_Ici.inter
    ((isClosed_le cf continuous_const).union (isClosed_le cg continuous_const))
  have below : BddBelow S := ⟨0,fun _ hx => hx.1⟩
  let t := sInf S
  have here : t ∈ S := closed.csInf_mem ne below
  have ht : 0 < t := by
    refine lt_of_le_of_ne here.1 ?_
    intro e
    have h : (0 : ℝ) ∈ S := e.symm ▸ here
    exact h.2.elim start.1.not_ge start.2.not_ge
  have prev : ∀ x ∈ Ioo 0 t, a < f x ∧ a < g x := by
    intro x hx
    exact ⟨lt_of_not_ge fun h => hx.2.not_ge (csInf_le below ⟨hx.1.le, Or.inl h⟩),
      lt_of_not_ge fun h => hx.2.not_ge (csInf_le below ⟨hx.1.le, Or.inr h⟩)⟩
  have early : ∀ᶠ x in 𝓝[<] t, a < f x ∧ a < g x :=
    (show ∀ᶠ x in 𝓝[<] t, x ∈ Ioo 0 t from Ioo_mem_nhdsLT ht).mono prev
  have hf : a ≤ f t := ge_of_tendsto
    (cf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (early.mono fun _ h => h.1.le)
  have hg : a ≤ g t := ge_of_tendsto
    (cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (early.mono fun _ h => h.2.le)
  rcases hf.eq_or_lt with h|h
  · obtain ⟨d,hd,hp⟩ := edge t ht h.symm hg
    exact backward ht (fun x hx => (prev x hx).1) h.symm hd hp
  · have hit := (here.2.resolve_left h.not_ge).antisymm hg
    obtain ⟨d,hd,hp⟩ := side t ht h hit
    exact backward ht (fun x hx => (prev x hx).2) hit hd hp

/-- At detuning strictly below half the gain, neither the oriented
phase cosine nor the signed memory leaves the prepared region. -/
theorem retention {K a : ℝ} {φ m δ : ℝ → ℝ}
    (unit : a^2 = 1/2) (ha : 0 < a) (gain : 0 < K)
    (phase : Continuous φ) (memory : Continuous m)
    (start : a < cos (φ 0) ∧ a < m 0)
    (motion : ∀ t : ℝ, 0 < t → HasDerivAt φ (δ t - K*m t*sin (φ t)) t)
    (filterLaw : ∀ t : ℝ, 0 < t → HasDerivAt m (cos (φ t) - m t) t)
    (bounded : ∀ t : ℝ, 0 < t → |δ t| < K/2) :
    ∀ t : ℝ, 0 ≤ t → a < cos (φ t) ∧ a < m t := by
  refine corner (continuous_cos.comp phase) memory start ?_ ?_
  · intro t ht hit hm
    refine ⟨_, (motion t ht).cos, ?_⟩
    change cos (φ t) = a at hit
    have sq : sin (φ t)^2 = 1/2 := by
      have h := sin_sq_add_cos_sq (φ t)
      rw [hit,unit] at h
      linarith
    have hsin : |sin (φ t)| = a := by
      nlinarith [sq_abs (sin (φ t)), abs_nonneg (sin (φ t))]
    have h := mul_lt_mul_of_pos_left (bounded t ht) ha
    have upper := le_abs_self (sin (φ t)*δ t)
    rw [abs_mul, hsin] at upper
    have lower := mul_le_mul_of_nonneg_left hm gain.le
    linear_combination upper + h + lower/2 - K*m t*sq
  · intro t ht h hit
    exact ⟨_, filterLaw t ht, sub_pos.mpr (hit.trans_lt h)⟩

/-- Any gain that affords the required determinant margin at the
largest constant detuning also allows the time-varying sign test. -/
theorem headroom {K D L : ℝ} (gain : 0 < K) (pos : 0 < L)
    (feasible : branch K D L true) :
    D < K/2 := by
  have h := (branch_iff gain pos true).mp feasible
  nlinarith [sq_pos_of_pos pos]

open scoped Matrix

/-- Many relations may use the same oscillator coordinates. If injecting
a vector of torques and then reading it acts as the identity, each
collective phase obeys its own scalar equation. -/
theorem project {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (R : Matrix I J ℝ) (P : Matrix J I ℝ) (separate : R * P = 1)
    (θ : ℝ → J → ℝ) (ω : J → ℝ) (q : I → ℝ) (t : ℝ)
    (motion : ∀ j, HasDerivAt (fun x => θ x j) ((ω - P *ᵥ q) j) t) (i : I) :
    HasDerivAt (fun x => (R *ᵥ θ x) i) ((R *ᵥ ω) i - q i) t := by
  have h : R *ᵥ (ω - P *ᵥ q) = R *ᵥ ω - q := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, separate, Matrix.one_mulVec]
  change HasDerivAt _ ((R *ᵥ ω - q) i) _
  rw [← h]
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (motion j).const_mul (R i j)

/-- Any prescribed vector of collective coordinates has a real phase
lift. This says nothing about the cost of preparing it. -/
theorem lift_phases {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (R : Matrix I J ℝ) (P : Matrix J I ℝ) (separate : R * P = 1)
    (x : I → ℝ) : ∃ θ : J → ℝ, R *ᵥ θ = x := by
  exact ⟨P *ᵥ x, by rw [Matrix.mulVec_mulVec, separate, Matrix.one_mulVec]⟩

end
end ModeLock
