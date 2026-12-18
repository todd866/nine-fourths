import Unification.RegistrationHeat.LightSubstrate
import Unification.RegistrationHeat.Weighted
import Unification.RegistrationCoreKinematics

/-!
# Light seen from the record: null as a corollary, the horizon's count, the phase field

`RegistrationHeat/LightSubstrate.lean` defines light from the substrate: the pattern the record
does not measure, which keeps no count until it is absorbed. This module draws what follows in the
record's own descriptions. Kinematic and stress-tensor statements here are corollaries or
COMPARISONS; none is a starting point.

**1. Timeless ⇒ null** (corollary, in the record's flat `1+1` kinematics of
`RegistrationCoreKinematics`, which is an INPUT: the record represents a pattern that moves
uniformly by a worldline `x = x₀ + v t` with `|v| ≤ 1` and own count `inertialCount v`).
* `timeless_iff_signal_speed` (THEOREM): over any stretch of positive length such a pattern keeps
  count zero exactly when `|v| = 1`. The record's unit signal speed is the speed of what keeps no
  count.
* `timeless_iff_null_interval` (THEOREM): between two of its events the pattern's count is zero
  exactly when the interval between them is zero.
* `doppler_count_ratio` (COMPARISON): an emitter at rest and an absorber at velocity `v` exchanging
  cycles along the record's rays: the emitter's ticks over the absorber's ticks between the
  receptions of two cycles are `(1 − v) / √(1 − v²)`, whose square is `(1 − v) / (1 + v)`. That
  is the relativistic Doppler ratio, here a ratio of two counts.

**2. The horizon's count** (`RegistrationHeat/Pencil.lean`, `Weighted.lean`).
* `emitter_not_timeless` (THEOREM): no `Emitter` keeps count zero over every stretch. An
  unabsorbed pattern is not an emitter of any pencil.
* `timeless_heat_zero`, `timeless_terms_vanish` (THEOREMS): a ledger whose count does not
  advance exports no heat; in a weighted sum of ledgers, the members that keep no count contribute
  nothing, so the sum is the sum over the members that register. READING, with
  `emitter_not_timeless`: under the named hypothesis `flux_is_lost_heat`, light crossing a pencil
  unabsorbed adds nothing to `δQ`; the horizon charges light only through the registrations of
  what absorbs it.
* `streamTensor`, `streamTensor_contract`, `streamTensor_nonneg`, `streamTensor_traceless`
  (COMPARISON): the rank-one form `n (Gk)(Gk)ᵀ` with `n ≥ 0` has `T(k', k') = n g(k, k')² ≥ 0` on
  every vector and, for null `k`, zero Minkowski trace. This is the form of the Maxwell plane-wave
  stress tensor. That the absorptions of a stream are counted with this form is NOT SHOWN.

**3. The phase field** (premise 15 read on phases: only differences of registered phases are
registered, so each registered mode's phase origin is unmeasured).
* On the lattice `ℤ^d`, with values in any additive commutative group (`ℝ`, or the circle
  `AddCircle`): a link field `A` (the phase the unmeasured pattern carries from site `x` to
  `x + e_μ`), a change of phase origins `θ` acting by `A ↦ A + θ(x + e_μ) − θ(x)`, and the loop
  phase of each plaquette `curv A x μ ν`.
* `curv_gauge` (THEOREM): the loop phase does not depend on the phase origins.
  `curv_pure_gauge` (THEOREM): a link field made only of origin changes has zero loop phase.
  `cube_identity` (THEOREM, the lattice `dF = 0`): around every elementary cube, the oriented sum
  of the loop phases of its faces is zero, for every link field.
* `Clocks.shiftInvariant_iff_factors_through_cycles` (existing) is the converse on pair data: a
  function of the pair phases that does not depend on the origins is a function of the loop
  products. `Clocks.entry_not_shiftInvariant`: a single pair phase is not.

**NOT SHOWN.** The sourced half `d*F = J` (it needs a dynamics for the links; no action is assumed
here); polarisation; spin 1; why the group is `U(1)`; that the link phase is the transport by an
unmeasured pattern of `LightSubstrate` (a READING); the `k ⊗ k` form of a stream's absorption
count.
-/

namespace Unification.RegistrationCore.LightRecord

open Real Matrix

noncomputable section

/-! ## 1. Timeless ⇒ null -/

section Null

open Kinematics

variable {τ₀ : ℝ} (hτ₀ : 0 < τ₀)

/-- **THEOREM** (the unit signal speed is the speed of the unmeasured). A uniformly moving pattern
with `|v| ≤ 1` keeps count zero over a stretch of positive length exactly when `|v| = 1`. -/
theorem timeless_iff_signal_speed {v : ℝ} (hv : |v| ≤ 1) {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    (inertialCount v τ₀ hτ₀).elapsed t₁ t₂ = 0 ↔ |v| = 1 := by
  rw [inertialCount_elapsed]
  constructor
  · intro h0
    have hpos : 0 < t₂ - t₁ := sub_pos.2 h
    have hr : properRate v = 0 := by
      rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right hτ₀.ne') with h1 | h1
      · exact absurd h1 hpos.ne'
      · exact h1
    have hsq := properRate_sq hv
    rw [hr] at hsq
    have : v ^ 2 = 1 := by nlinarith
    have h2 : |v| ^ 2 = 1 := by rw [sq_abs]; exact this
    nlinarith [abs_nonneg v]
  · intro h1
    rw [properRate_eq_zero h1]; simp

/-- **THEOREM** (timeless ⇔ null). Between two of its events a uniformly moving pattern with
`|v| ≤ 1` keeps count zero exactly when the interval between the events is zero. -/
theorem timeless_iff_null_interval {v : ℝ} (hv : |v| ≤ 1) (x₀ : ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    (inertialCount v τ₀ hτ₀).elapsed t₁ t₂ = 0 ↔
      interval t₁ (x₀ + v * t₁) t₂ (x₀ + v * t₂) = 0 := by
  rw [inertialCount_elapsed_eq_interval hτ₀ hv x₀ h, div_eq_zero_iff, or_iff_left hτ₀.ne']
  have hi : 0 ≤ interval t₁ (x₀ + v * t₁) t₂ (x₀ + v * t₂) := by
    have : interval t₁ (x₀ + v * t₁) t₂ (x₀ + v * t₂) = (t₂ - t₁) ^ 2 * (1 - v ^ 2) := by
      simp only [interval]; ring
    rw [this]
    have : v ^ 2 ≤ 1 := by
      have := sq_abs v; nlinarith [abs_nonneg v]
    exact mul_nonneg (sq_nonneg _) (by linarith)
  exact Real.sqrt_eq_zero hi

/-- The label at which a ray emitted rightward from the origin at label `te` meets the absorber
`x = x₀ + v t`. -/
def reception (v x₀ te : ℝ) : ℝ := (te + x₀) / (1 - v)

theorem reception_on_ray {v : ℝ} (hv : |v| < 1) (x₀ te : ℝ) :
    reception v x₀ te - te = x₀ + v * reception v x₀ te := by
  have h : 1 - v ≠ 0 := by
    have := (abs_lt.1 hv).2; linarith
  unfold reception
  field_simp
  ring

/-- **COMPARISON** (Doppler as a count ratio). An emitter at rest at the origin and an absorber at
velocity `v`. Between two emissions at labels `te₁ < te₂`, the emitter's count over the absorber's
count between the two receptions is `(1 − v) / √(1 − v²)`. -/
theorem doppler_count_ratio {v : ℝ} (hv : |v| < 1) (x₀ : ℝ) {te₁ te₂ : ℝ} (h : te₁ < te₂) :
    (inertialCount 0 τ₀ hτ₀).elapsed te₁ te₂ /
        (inertialCount v τ₀ hτ₀).elapsed (reception v x₀ te₁) (reception v x₀ te₂) =
      (1 - v) / properRate v ∧
    ((1 - v) / properRate v) ^ 2 = (1 - v) / (1 + v) := by
  have hp := properRate_pos hv
  have h1 : 0 < 1 - v := by have := (abs_lt.1 hv).2; linarith
  have h2 : 0 < 1 + v := by have := (abs_lt.1 hv).1; linarith
  have hd : 0 < te₂ - te₁ := sub_pos.2 h
  refine ⟨?_, ?_⟩
  · have hd' := hd.ne'
    have h1' := h1.ne'
    have hp' := hp.ne'
    rw [inertialCount_elapsed, inertialCount_elapsed, properRate_zero]
    unfold reception
    field_simp
    rw [show te₂ + x₀ - (te₁ + x₀) = te₂ - te₁ by ring, div_self hd']
  · rw [div_pow, properRate_sq hv.le]
    have : 1 - v ^ 2 = (1 - v) * (1 + v) := by ring
    rw [this]
    field_simp

end Null

/-! ## 2. The horizon's count -/

section Horizon

open HorizonPencil

/-- **THEOREM**. No emitter keeps count zero over every stretch. -/
theorem emitter_not_timeless (E : Emitter) : ¬ ∀ p q, E.ledger.count.elapsed p q = 0 := by
  intro h
  have h1 := h 0 1
  simp only [TickCount.elapsed, E.at_thermal_tick] at h1
  have := E.tick_pos
  have : (1 : ℝ) / E.ledger.thermalTick = 0 := by simpa using h1
  rw [div_eq_zero_iff] at this
  rcases this with h0 | h0
  · exact one_ne_zero h0
  · exact (E.tick_pos).ne' h0

/-- **THEOREM**. A ledger whose count does not advance exports no heat over any stretch. -/
theorem timeless_heat_zero {P : Type*} [Preorder P] (R : RegistrationHeat P)
    (h : ∀ p q, R.count.elapsed p q = 0) {p q : P} (hpq : p ≤ q) : R.heat q - R.heat p = 0 :=
  R.paid_only_registered p q hpq (h p q)

/-- **THEOREM** (unabsorbed light adds nothing to a pencil's heat). In a weighted sum of ledgers'
heat over a stretch, the members that keep no count contribute nothing. -/
theorem timeless_terms_vanish {ι P : Type*} [Preorder P] (s : Finset ι) (w : ι → ℝ)
    (L : ι → RegistrationHeat P) (light : ι → Prop) [DecidablePred light]
    (hlight : ∀ i ∈ s, light i → ∀ p q, (L i).count.elapsed p q = 0) {p q : P} (hpq : p ≤ q) :
    ∑ i ∈ s, w i * ((L i).heat q - (L i).heat p) =
      ∑ i ∈ s.filter (fun i => ¬ light i), w i * ((L i).heat q - (L i).heat p) := by
  rw [← Finset.sum_filter_add_sum_filter_not s light]
  have h0 : ∑ i ∈ s.filter light, w i * ((L i).heat q - (L i).heat p) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨his, hli⟩ := Finset.mem_filter.1 hi
    rw [timeless_heat_zero (L i) (hlight i his hli) hpq, mul_zero]
  rw [h0, zero_add]

open Jacobson

/-- The lowered null vector `G k`. -/
def lower {d : ℕ} (k : Fin d → ℝ) : Fin d → ℝ := minkowskiMatrix d *ᵥ k

/-- **COMPARISON**. The rank-one stream form `n (G k)(G k)ᵀ`. -/
def streamTensor {d : ℕ} (n : ℝ) (k : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  n • vecMulVec (lower k) (lower k)

theorem lower_dot {d : ℕ} (k k' : Fin d → ℝ) : lower k ⬝ᵥ k' = minkowskiForm k k' := by
  simp only [lower, minkowskiForm, minkowskiMatrix, mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem streamTensor_contract {d : ℕ} (n : ℝ) (k k' : Fin d → ℝ) :
    k' ⬝ᵥ (streamTensor n k *ᵥ k') = n * minkowskiForm k k' ^ 2 := by
  simp only [streamTensor, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, lower_dot,
    op_smul_eq_mul, smul_eq_mul]
  rw [dotProduct_comm, lower_dot]
  ring

/-- **COMPARISON**. With `n ≥ 0` the stream form is nonnegative on every vector. -/
theorem streamTensor_nonneg {d : ℕ} {n : ℝ} (hn : 0 ≤ n) (k k' : Fin d → ℝ) :
    0 ≤ k' ⬝ᵥ (streamTensor n k *ᵥ k') := by
  rw [streamTensor_contract]; positivity

/-- **COMPARISON**. For null `k` the stream form has zero Minkowski trace. -/
theorem streamTensor_traceless {d : ℕ} (n : ℝ) {k : Fin d → ℝ} (hk : IsNull k) :
    minkowskiTrace (streamTensor n k) = 0 := by
  have h : minkowskiTrace (streamTensor n k) = n * minkowskiForm k k := by
    simp only [minkowskiTrace, streamTensor, lower, minkowskiMatrix, Matrix.trace, Matrix.diag,
      diagonal_mul, Matrix.smul_apply, vecMulVec_apply, mulVec_diagonal, minkowskiForm,
      dotProduct, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [h, hk.1, mul_zero]

end Horizon

/-! ## 3. The phase field on the lattice -/

section Field

variable {d : ℕ} {G : Type*} [AddCommGroup G]

/-- The site reached from `x` by one step along `μ`. -/
def step (x : Fin d → ℤ) (μ : Fin d) : Fin d → ℤ := x + Pi.single μ 1

theorem step_comm (x : Fin d → ℤ) (μ ν : Fin d) : step (step x μ) ν = step (step x ν) μ := by
  simp only [step]; abel

/-- A change of phase origins `θ` acting on a link field `A`. -/
def regauge (θ : (Fin d → ℤ) → G) (A : (Fin d → ℤ) → Fin d → G) : (Fin d → ℤ) → Fin d → G :=
  fun x μ => A x μ + θ (step x μ) - θ x

/-- The loop phase around the plaquette at `x` in the plane `(μ, ν)`. -/
def curv (A : (Fin d → ℤ) → Fin d → G) (x : Fin d → ℤ) (μ ν : Fin d) : G :=
  A x μ + A (step x μ) ν - A (step x ν) μ - A x ν

/-- **THEOREM** (the loop phase is registered). It does not depend on the phase origins. -/
theorem curv_gauge (θ : (Fin d → ℤ) → G) (A : (Fin d → ℤ) → Fin d → G) (x : Fin d → ℤ)
    (μ ν : Fin d) : curv (regauge θ A) x μ ν = curv A x μ ν := by
  simp only [curv, regauge, step_comm x μ ν]
  abel

/-- **THEOREM**. A link field made only of changes of origin has zero loop phase. -/
theorem curv_pure_gauge (θ : (Fin d → ℤ) → G) (x : Fin d → ℤ) (μ ν : Fin d) :
    curv (regauge θ 0) x μ ν = 0 := by
  rw [curv_gauge]; simp [curv]

/-- **THEOREM** (the cube identity, the lattice `dF = 0`). Around every elementary cube the
oriented sum of the loop phases of its faces is zero. -/
theorem cube_identity (A : (Fin d → ℤ) → Fin d → G) (x : Fin d → ℤ) (μ ν l : Fin d) :
    (curv A (step x μ) ν l - curv A x ν l) + (curv A (step x ν) l μ - curv A x l μ) +
      (curv A (step x l) μ ν - curv A x μ ν) = 0 := by
  simp only [curv]
  rw [step_comm x ν μ, step_comm x l μ, step_comm x l ν]
  abel

end Field

end

end Unification.RegistrationCore.LightRecord

#print axioms Unification.RegistrationCore.LightRecord.timeless_iff_signal_speed
#print axioms Unification.RegistrationCore.LightRecord.timeless_iff_null_interval
#print axioms Unification.RegistrationCore.LightRecord.reception_on_ray
#print axioms Unification.RegistrationCore.LightRecord.doppler_count_ratio
#print axioms Unification.RegistrationCore.LightRecord.emitter_not_timeless
#print axioms Unification.RegistrationCore.LightRecord.timeless_heat_zero
#print axioms Unification.RegistrationCore.LightRecord.timeless_terms_vanish
#print axioms Unification.RegistrationCore.LightRecord.lower_dot
#print axioms Unification.RegistrationCore.LightRecord.streamTensor_contract
#print axioms Unification.RegistrationCore.LightRecord.streamTensor_nonneg
#print axioms Unification.RegistrationCore.LightRecord.streamTensor_traceless
#print axioms Unification.RegistrationCore.LightRecord.step_comm
#print axioms Unification.RegistrationCore.LightRecord.curv_gauge
#print axioms Unification.RegistrationCore.LightRecord.curv_pure_gauge
#print axioms Unification.RegistrationCore.LightRecord.cube_identity
