import Unification.DepositedFeedback.Phases

namespace Unification.DepositedFeedback

/-- Each independently chosen sign selects one of two antipodal phases. -/
noncomputable def signPhases {n : ℕ} (s : Fin (n+1) → Bool) : PhaseTuple n :=
  fun i => if s i then 1 else -1

/-- Every signed preparation has the same scalar observation at every time. -/
theorem signed_scalar_trace {n : ℕ} (ω : PhaseTuple n) (s : Fin (n+1) → Bool) :
    (fun t : ℕ => ((advance (phaseRotation ω))^[t] (org (phasePoint (signPhases s)))).x) =
    fun _ => 1 := by
  funext t
  rw [maintained_phase_orbit]
  rfl

private theorem opposite_sign_coordinate {n : ℕ} (s q : Fin (n+1) → Bool)
    (i : Fin (n+1)) (hi : s i ≠ q i) :
    dist (phasePoint (signPhases s) i) (phasePoint (signPhases q) i) =
      2 / Real.sqrt (n+1 : ℝ) := by
  change dist ((Real.sqrt (n+1 : ℝ))⁻¹ • ((signPhases s i : Circle) : ℂ))
    ((Real.sqrt (n+1 : ℝ))⁻¹ • ((signPhases q i : Circle) : ℂ)) = _
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  cases hs : s i <;> cases hq : q i <;> simp [signPhases, hs, hq] at hi ⊢ <;>
    norm_num [div_eq_mul_inv, mul_comm]

/-- Distinct sign patterns stay separated in the moving carrier at every time. -/
theorem signed_bulk_separation {n : ℕ} (ω : PhaseTuple n) (s q : Fin (n+1) → Bool)
    (hsq : s ≠ q) (t : ℕ) :
    2 / Real.sqrt (n+1 : ℝ) ≤
      dist ((advance (phaseRotation ω))^[t] (org (phasePoint (signPhases s)))).y
        ((advance (phaseRotation ω))^[t] (org (phasePoint (signPhases q)))).y := by
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ q i := by
    by_contra! h
    exact hsq (funext h)
  rw [advance_org_iterate _ _ (phasePoint_norm _), advance_org_iterate _ _ (phasePoint_norm _)]
  change _ ≤ dist ((phaseRotation ω : PhaseBulk n → PhaseBulk n)^[t] (phasePoint (signPhases s)))
    ((phaseRotation ω : PhaseBulk n → PhaseBulk n)^[t] (phasePoint (signPhases q)))
  induction t with
  | zero =>
    rw [← opposite_sign_coordinate s q i hi]
    exact PiLp.dist_apply_le _ _ i
  | succ t ih =>
    simpa only [Function.iterate_succ_apply', LinearIsometryEquiv.dist_map] using ih

/-- Exactly this many distinct signed bulk states occur at each observation time. -/
theorem signed_bulk_card {n : ℕ} (ω : PhaseTuple n) (t : ℕ) :
    Nat.card (Set.range (fun s : Fin (n+1) → Bool =>
      ((advance (phaseRotation ω))^[t] (org (phasePoint (signPhases s)))).y)) = 2^(n+1) := by
  let f := fun s : Fin (n+1) → Bool =>
    ((advance (phaseRotation ω))^[t] (org (phasePoint (signPhases s)))).y
  have hf : Function.Injective f := by
    intro s q heq
    by_contra h
    have hsep := signed_bulk_separation ω s q h t
    change _ ≤ dist (f s) (f q) at hsep
    rw [heq, dist_self] at hsep
    exact (not_le_of_gt (by positivity)) hsep
  change Nat.card (Set.range f) = _
  rw [Nat.card_congr (Equiv.ofInjective f hf).symm, Nat.card_eq_fintype_card]
  simp

end Unification.DepositedFeedback
