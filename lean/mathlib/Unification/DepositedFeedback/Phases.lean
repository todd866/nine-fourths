import Unification.DepositedFeedback.Transport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle

namespace Unification.DepositedFeedback

/-- A phase for every physically populated mode. -/
abbrev PhaseTuple (n : ℕ) := Fin (n+1) → Circle

abbrev PhaseBulk (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))

private noncomputable def rawPhases {n : ℕ} (p : PhaseTuple n) : PhaseBulk n :=
  WithLp.toLp 2 (fun i => (p i : ℂ))

private theorem rawPhases_norm {n : ℕ} (p : PhaseTuple n) :
    ‖rawPhases p‖ = Real.sqrt (n+1 : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  simp [rawPhases, PiLp.toLp_apply]

/-- Normalisation fixes the total squared norm at one for every number of modes. -/
noncomputable def phasePoint {n : ℕ} (p : PhaseTuple n) : PhaseBulk n :=
  (Real.sqrt (n+1 : ℝ))⁻¹ • rawPhases p

theorem phasePoint_norm {n : ℕ} (p : PhaseTuple n) : ‖phasePoint p‖ = 1 := by
  have h : 0 < Real.sqrt (n+1 : ℝ) := by positivity
  rw [phasePoint, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
    rawPhases_norm, inv_mul_cancel₀ h.ne']

theorem phasePoint_coordinate_norm {n : ℕ} (p : PhaseTuple n) (i : Fin (n+1)) :
    ‖phasePoint p i‖ = (Real.sqrt (n+1 : ℝ))⁻¹ := by
  change ‖(Real.sqrt (n+1 : ℝ))⁻¹ • (p i : ℂ)‖ = _
  simp [Real.norm_eq_abs]

theorem phasePoint_injective (n : ℕ) : Function.Injective (@phasePoint n) := by
  intro p q h
  have hpos : 0 < Real.sqrt (n+1 : ℝ) := by positivity
  have hraw : rawPhases p = rawPhases q :=
    (smul_right_injective _ (inv_ne_zero hpos.ne')) h
  funext i
  exact Subtype.ext (congrArg (fun z : PhaseBulk n => z i) hraw)

/-- The freely chosen phases form an embedded product of circles, including its topology. -/
theorem phasePoint_closed_embedding (n : ℕ) : Topology.IsClosedEmbedding (@phasePoint n) := by
  apply Continuous.isClosedEmbedding _ (phasePoint_injective n)
  unfold phasePoint rawPhases
  fun_prop

/-- An autonomous isometry with a separately specified fixed rotation on each mode. -/
noncomputable def phaseRotation {n : ℕ} (ω : PhaseTuple n) : PhaseBulk n ≃ₗᵢ[ℝ] PhaseBulk n where
  toFun z := WithLp.toLp 2 (fun i => (ω i : ℂ) * z i)
  invFun z := WithLp.toLp 2 (fun i => ((ω i)⁻¹ : Circle) * z i)
  left_inv z := by
    ext i
    change ((ω i)⁻¹ : Circle) * ((ω i : ℂ) * z i) = z i
    simp
  right_inv z := by
    ext i
    change (ω i : ℂ) * (((ω i)⁻¹ : Circle) * z i) = z i
    simp
  map_add' z w := by ext i; exact mul_add _ _ _
  map_smul' a z := by
    ext i
    change (ω i : ℂ) * (a • z i) = a • ((ω i : ℂ) * z i)
    exact mul_smul_comm _ _ _
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [PiLp.toLp_apply]

theorem phaseRotation_phasePoint {n : ℕ} (ω p : PhaseTuple n) :
    phaseRotation ω (phasePoint p) = phasePoint (ω * p) := by
  ext i
  change (ω i : ℂ) * ((Real.sqrt (n+1 : ℝ))⁻¹ • (p i : ℂ)) =
    (Real.sqrt (n+1 : ℝ))⁻¹ • ((ω i : ℂ) * (p i : ℂ))
  exact mul_smul_comm _ _ _

theorem phaseRotation_iterate {n : ℕ} (ω p : PhaseTuple n) (t : ℕ) :
    (phaseRotation ω : PhaseBulk n → PhaseBulk n)^[t] (phasePoint p) =
      phasePoint (ω ^ t * p) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, phaseRotation_phasePoint, pow_succ']
    simp only [mul_assoc]

/-- Along each maintained orbit, the same saturated scalar accompanies the full phase
tuple. Every coordinate remains populated at the same amplitude. -/
theorem maintained_phase_orbit {n : ℕ} (ω p : PhaseTuple n) (t : ℕ) :
    (advance (phaseRotation ω))^[t] (org (phasePoint p)) = org (phasePoint (ω ^ t * p)) := by
  rw [advance_org_iterate _ _ (phasePoint_norm p), phaseRotation_iterate]

theorem maintained_phase_amplitudes {n : ℕ} (ω p : PhaseTuple n) (t : ℕ) :
    let s := (advance (phaseRotation ω))^[t] (org (phasePoint p))
    s.x = 1 ∧ ∀ i, ‖s.y i‖ = (Real.sqrt (n+1 : ℝ))⁻¹ := by
  dsimp only
  rw [maintained_phase_orbit]
  exact ⟨rfl, phasePoint_coordinate_norm _⟩

/-- A nontrivial rotation changes that same mode on every update. -/
theorem nontrivial_mode_moves {n : ℕ} (ω p : PhaseTuple n) (i : Fin (n+1))
    (hω : ω i ≠ 1) (t : ℕ) :
    ((advance (phaseRotation ω))^[t+1] (org (phasePoint p))).y i ≠
    ((advance (phaseRotation ω))^[t] (org (phasePoint p))).y i := by
  rw [maintained_phase_orbit, maintained_phase_orbit]
  intro h
  have hpos : 0 < Real.sqrt (n+1 : ℝ) := by positivity
  change (Real.sqrt (n+1 : ℝ))⁻¹ • (((ω i)^(t+1) * p i : Circle) : ℂ) =
    (Real.sqrt (n+1 : ℝ))⁻¹ • (((ω i)^t * p i : Circle) : ℂ) at h
  have he : (ω i)^(t+1) * p i = (ω i)^t * p i :=
    Subtype.ext ((smul_right_injective _ (inv_ne_zero hpos.ne')) h)
  exact hω (by simpa [pow_succ'] using mul_right_cancel he)


/-- Starting from the same phase tuple in two carriers and a blank deposit,
two free formation steps suffice. The subsequent orbit retains every phase. -/
theorem phase_orbit_from_blank {n : ℕ} (ω p : PhaseTuple n) (t : ℕ) :
    let U := phaseRotation ω
    let u := phasePoint p
    (advance U)^[t] (advance U (advance U ⟨0, u, u⟩)) =
      org (phasePoint (ω ^ (t+2) * p)) := by
  dsimp only
  rw [wipe_deposit_recovers _ _ (phasePoint_norm p), phaseRotation_phasePoint,
    phaseRotation_phasePoint, maintained_phase_orbit]
  congr 2
  rw [pow_add]
  simp [pow_two, mul_assoc]

/-- Removing just the return coupling multiplies the amplitude of each mode by
one half per tick, under exactly the same diagonal rotation. -/
theorem cut_phase_amplitudes {n : ℕ} (ω p : PhaseTuple n) (t : ℕ) (i : Fin (n+1)) :
    ‖((noReturn (phaseRotation ω))^[t] (org (phasePoint p))).y i‖ =
      (1/2 : ℝ)^t * (Real.sqrt (n+1 : ℝ))⁻¹ := by
  rw [(noReturn_vectors _ _ (phasePoint_norm p) t).1, phaseRotation_iterate]
  change ‖(1/2 : ℝ)^t • phasePoint (ω ^ t * p) i‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), phasePoint_coordinate_norm]

end Unification.DepositedFeedback
