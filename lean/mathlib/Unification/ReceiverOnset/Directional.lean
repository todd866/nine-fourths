import Unification.ReceiverOnset.Turnover
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Basic

/-!
# Formation and inheritance of a directionally selective receiver
-/

namespace Unification.ReceiverOnset.Directional

/-- A scalar carrier and two vector-valued coordinates. The update uses
only their inner product and linear combinations, and chooses no input axis. -/
@[ext] structure Field (E : Type*) where
  x : ℝ
  y : E
  r : E

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial saturation at the unit ball. -/
noncomputable def ball (v : E) : E := (max 1 ‖v‖)⁻¹ • v

noncomputable def evolve (s : Field E) : Field E :=
  ⟨clip (s.x / 2 + 4 * inner ℝ s.y s.r),
    ball ((1 / 2 : ℝ) • s.y + (4 * s.x) • s.r),
    ball ((1 / 2 : ℝ) • s.r + (4 * s.x) • s.y)⟩

noncomputable def liftState (u : E) (s : State) : Field E :=
  ⟨s.x, s.y • u, s.r • u⟩

private theorem radial_scalar (a : ℝ) : (max 1 |a|)⁻¹ * a = clip a := by
  rcases le_total 1 a with h | h
  · rw [abs_of_nonneg (by linarith), max_eq_right h, inv_mul_cancel₀ (by linarith), clip_of_one_le h]
  rcases le_total a (-1) with h' | h'
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), inv_neg, neg_mul,
      inv_mul_cancel₀ (by linarith), clip_of_le_neg_one h']
  · rw [max_eq_left (abs_le.mpr ⟨h', h⟩), inv_one, one_mul, clip_of_mem h' h]

theorem ball_smul_unit (u : E) (hu : ‖u‖ = 1) (a : ℝ) :
    ball (a • u) = (clip a) • u := by
  simp only [ball, norm_smul, Real.norm_eq_abs, hu, mul_one, smul_smul, radial_scalar]

theorem evolve_lift (u : E) (hu : ‖u‖ = 1) (s : State) :
    evolve (liftState u s) = liftState u (step s) := by
  apply Field.ext <;> dsimp [evolve, liftState, step]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    congr 1; ring
  · rw [smul_smul, smul_smul, ← add_smul, ball_smul_unit u hu,
      show (1 / 2 : ℝ) * s.y = s.y / 2 by ring]
  · rw [smul_smul, smul_smul, ← add_smul, ball_smul_unit u hu,
      show (1 / 2 : ℝ) * s.r = s.r / 2 by ring]

/-- Every input direction, across an interval of nonzero amplitudes, is
recorded by the receiver in two iterations of the same rotation-neutral law. -/
theorem form_direction (u : E) (hu : ‖u‖ = 1) {x y : ℝ}
    (hx : 3 / 4 ≤ x) (hx' : x ≤ 1) (hy : 3 / 4 ≤ y) (hy' : y ≤ 1) :
    evolve (evolve (liftState u (blank x y))) = liftState u trained := by
  rw [evolve_lift u hu, evolve_lift u hu, acquire_pos hx hx' hy hy']

/-- Starting directly from a vector in the acquisition annulus and a zero
receiver, the two-step record stores the direction of that input vector. -/
theorem form_from_vector {x : ℝ} {v : E} (hx : 3 / 4 ≤ x) (hx' : x ≤ 1)
    (hv : 3 / 4 ≤ ‖v‖) (hv' : ‖v‖ ≤ 1) :
    evolve (evolve (⟨x, v, 0⟩ : Field E)) = liftState (‖v‖⁻¹ • v) trained := by
  have hvpos : 0 < ‖v‖ := by linarith
  have unit : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  have initial : (⟨x, v, 0⟩ : Field E) = liftState (‖v‖⁻¹ • v) (blank x ‖v‖) := by
    simp [liftState, blank, smul_smul, hvpos.ne']
  rw [initial, form_direction _ unit hx hx' hv hv']

end Unification.ReceiverOnset.Directional

/-! ## Invariance under changes of input basis -/

namespace Unification.ReceiverOnset.Directional

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Transport both vector coordinates through the same choice of reference
frame, preserving the scalar drive. -/
def mapField (f : E →ₗᵢ[ℝ] F) (s : Field E) : Field F := ⟨s.x, f s.y, f s.r⟩

/-- The dynamics commute with every linear isometry, even away from the
initial acquisition face. Reflections, rotations and isometric embeddings all
preserve the law. -/
theorem evolve_isometry (f : E →ₗᵢ[ℝ] F) (s : Field E) :
    evolve (mapField f s) = mapField f (evolve s) := by
  have hb (z : E) : f (ball z) = ball (f z) := by simp [ball]
  apply Field.ext <;> simp [evolve, mapField, f.inner_map_map, hb]

end Unification.ReceiverOnset.Directional

/-! ## Discrimination and inheritance -/

namespace Unification.ReceiverOnset.Directional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The two-step formation experiment starts with the receiver exactly zero. -/
noncomputable def formedAlong (u : E) : Field E := evolve (evolve (liftState u (blank 1 1)))

theorem formedAlong_eq (u : E) (hu : ‖u‖ = 1) : formedAlong u = liftState u trained :=
  form_direction u hu (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Replace both carriers by standard controls, keep the receiver, and measure the
first carrier after a real evolution step. Unit probes are applied at amplitude 1/8. -/
noncomputable def weakProbeOutput (s : Field E) (p : E) : ℝ :=
  (evolve ⟨0, (1/8 : ℝ) • p, s.r⟩).x

private theorem weakProbe_formed (u p : E) (hu : ‖u‖ = 1) :
    weakProbeOutput (formedAlong u) p = clip ((1/2 : ℝ) * inner ℝ p u) := by
  rw [formedAlong_eq u hu]
  simp only [weakProbeOutput, evolve, liftState, trained, one_smul, zero_div, zero_add,
    real_inner_smul_left]
  congr 1; ring

/-- The acquired null field is precisely the entire hyperplane perpendicular to
the founder direction, including probes above the clipping range. -/
theorem acquired_response_zero_iff (u p : E) (hu : ‖u‖ = 1) :
    weakProbeOutput (formedAlong u) p = 0 ↔ inner ℝ p u = 0 := by
  rw [weakProbe_formed u p hu]
  by_cases hlo : (1/2 : ℝ) * inner ℝ p u ≤ -1
  · rw [clip_of_le_neg_one hlo]
    constructor <;> intro h <;> linarith
  by_cases hhi : 1 ≤ (1/2 : ℝ) * inner ℝ p u
  · rw [clip_of_one_le hhi]
    constructor <;> intro h <;> linarith
  rw [clip_of_mem (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

/-- Orthogonal histories selectively open different input directions. Both tests
use the same two probes and reset both carriers before reading either receiver. -/
theorem orthogonal_histories_select_probes (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    weakProbeOutput (formedAlong u) u = 1/2 ∧ weakProbeOutput (formedAlong v) u = 0 ∧
    weakProbeOutput (formedAlong u) v = 0 ∧ weakProbeOutput (formedAlong v) v = 1/2 := by
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm u v, huv]
  rw [weakProbe_formed u u hu, weakProbe_formed v u hv, weakProbe_formed u v hu,
    weakProbe_formed v v hv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hu, hv, huv, hvu]
  norm_num [clip]

/-- The sets of probes eliciting zero response differ, even though both receivers
started neutral and used exactly the same constitutive law. -/
theorem acquired_probe_null_sets_differ (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ u v = 0) :
    {p | weakProbeOutput (formedAlong u) p = 0} ≠
      {p | weakProbeOutput (formedAlong v) p = 0} := by
  obtain ⟨hmatch, hone, _⟩ := orthogonal_histories_select_probes u v hu hv huv
  intro heq
  have hmem : u ∈ {p | weakProbeOutput (formedAlong v) p = 0} := hone
  rw [← heq] at hmem
  change weakProbeOutput (formedAlong u) u = 0 at hmem
  linarith

/-- In the real plane the two axes supply explicit, incompatible receptive fields. -/
theorem concrete_plane_selectivity :
    weakProbeOutput (formedAlong (1 : ℂ)) 1 = 1/2 ∧
    weakProbeOutput (formedAlong Complex.I) 1 = 0 ∧
    weakProbeOutput (formedAlong (1 : ℂ)) Complex.I = 0 ∧
    weakProbeOutput (formedAlong Complex.I) Complex.I = 1/2 := by
  apply orthogonal_histories_select_probes <;> norm_num [Complex.inner]

/-- The old and fresh compartment each receive half the same receiver vector.
The fresh carrier input is independent of the directional history. -/
noncomputable def partitionField (s : Field E) : Field E × Field E :=
  (⟨s.x, s.y, (1/2 : ℝ) • s.r⟩, ⟨1, 0, (1/2 : ℝ) • s.r⟩)

theorem partition_field_conserves (s : Field E) :
    (partitionField s).1.r + (partitionField s).2.r = s.r := by
  change (1/2 : ℝ) • s.r + (1/2 : ℝ) • s.r = s.r
  rw [← add_smul]; norm_num

private theorem partition_lift (u : E) (s : State) :
    partitionField (liftState u s) =
      (liftState u (partitionReceiver s).1, liftState u (partitionReceiver s).2) := by
  simp [partitionField, partitionReceiver, liftState, smul_smul, div_eq_mul_inv, mul_comm]

/-- Follow either the retained parent or the fresh daughter, maturing each by two
applications of the autonomous vector law between imposed divisions. -/
noncomputable def followFieldFissions : List Bool → Field E → Field E
  | [], s => s
  | branch :: rest, s =>
      let pair := partitionField s
      let young := if branch then pair.2 else pair.1
      followFieldFissions rest (evolve (evolve young))

private theorem follow_field_lift (u : E) (hu : ‖u‖ = 1) (path : List Bool) (s : State) :
    followFieldFissions path (liftState u s) = liftState u (followFissions path s) := by
  induction path generalizing s with
  | nil => rfl
  | cons branch rest ih =>
    cases branch <;> simp [followFieldFissions, followFissions, partition_lift,
      evolve_lift u hu, ih]

/-- Every finite lineage from a neutral receiver that experienced direction `u`
recovers that same direction without further directional input at division. -/
theorem direction_persists_through_partition (u : E) (hu : ‖u‖ = 1) (path : List Bool) :
    followFieldFissions path (formedAlong u) = liftState u trained := by
  rw [formedAlong_eq u hu, follow_field_lift u hu, all_fission_lineages_recover path (Or.inl rfl)]

end Unification.ReceiverOnset.Directional

#print axioms Unification.ReceiverOnset.Directional.form_from_vector
