import Unification.RegistrationCore
import Unification.RegistrationCoreKinematics
import Unification.RegistrationHeat.LinkCrofton
import Unification.RegistrationHeat.AreaMetricLorentz
import Unification.Geometry.FrameGramSchmidt

/-!
# The lapse is the clock rate (section AB of `docs/archive/REGISTRATION_HEAT_LOG.md`)

Section W proved that the link counts of one spatial slice fix a positive-definite 3-metric `h`
and no lapse (`AreaMetricLorentz.static_links_no_lapse`). Premise 1 says where the lapse is:
"Time emerges from registration. Clock rates depend on mass and energy." Premise 6 says every
registering system keeps its own count and two systems compare counts. So the lapse is not a
property of the exchange links. It is the ratio of a record's count to another record's count.
This module assembles the two pieces.

**§1 The rate field from counts.** `StaticRates A R N`: the count `A x` of the record at rest at
the place `x` advances, over every stretch of the whole's change, `N x > 0` times as fast as the
count `R` of a reference record. It is the existing clock comparison of `RegistrationCore`:
`staticRates_iff_shares` says it is exactly `R.Shares (A x) (N x) (N x)` at every place, a shared
clock with one fixed ratio (premise 6: the records register each other's counts).
* `redshift` (THEOREM): records at rest at `x` and `y` share a clock at the exact ratio
  `N x / N y`. Gravitational redshift is a ratio of counts.
* `rate_unique`, `rates_unique_up_to_scale`, `reference_change` (THEOREMS): the counts fix `N`;
  changing the reference record multiplies `N` by one positive constant and changes nothing else.
* `thermalRates` (THEOREM, witness): thermal clocks of tick lengths `τ x` satisfy `StaticRates`
  with `N x = τ_ref / τ x` (`RegistrationCore.thermal_shares`).
* `tolman_iff` (THEOREM): a record at `x` that registers one tick per `τ x` of its place's
  standard count ticks alike at every place exactly when `τ x / N x` is the same everywhere:
  with `T = ħ/τ`, the Tolman–Ehrenfest relation `T(x) N(x) = const` as a statement about counts.

**§2 Assembly at a point (static, zero shift).** `assemble N h = −N² (dx⁰)² + h`.
* `isLorentzian_assemble` (THEOREM): `N ≠ 0`, `h` positive definite ⇒ Lorentzian (via the
  Gram–Schmidt `Geometry.FrameGramSchmidt.lorentz` on a constant family).
* `slice_gram` (THEOREM): every 2-plane in the slice `x⁰ = 0` has the area `h` gives it.
* `static_rate_sq`, `moving_rate_sq` (THEOREMS): along the record at rest `−g(e₀, e₀) = N²`; a
  record moving with label velocity `w` has `−g = N² (1 − v²)`, `v² = h(w, w)/N²`, and its rate
  is `N · Kinematics.properRate v` (`moving_rate`): the static ratio of §1 times the kinematic
  ratio of section M's `CountRatioIsProperRate`.
* `LinkLapse` (the two named inputs together): link distributions `μ x` whose Crofton counts are
  the areas of a positive-definite `h x` (section W), and counts with `StaticRates`.
  `LinkLapse.assembled` (THEOREM): the assembled metric is Lorentzian at every place, its slice
  areas are the link counts, and static records tick in ratio `N x / N y`.
  `LinkLapse.ofIsotropic` builds one from isotropic link distributions (W's
  `isotropic_links_metric`).
* `assemble_unique` (THEOREM, uniqueness): a static zero-shift metric field whose slice is
  spacelike, whose slice areas are those of `h`, and whose static clock ratios are those of `N`
  is `assemble (c N) h` for one constant `c > 0`, which is `assemble N h` with `x⁰ ↦ c x⁰`
  (`assemble_smul`). The constant is the choice of reference record.

**§3 Tilted cross-sections.** `tilted_gram` (THEOREM): the plane on a slice vector `u` and
`w + s e₀` has squared area `gram_h(u, w) − s² N² h(u, u)`; for `h`-orthonormal `u, w` it is
`1 − s² N²` (`tilted_unit`) and zero exactly at `s N = ±1` (`tilted_null_iff`). With `N` the
clock rate this is the count a moving cross-section must read.

**§4 Against D¹⁷.** `cone_fixes_lapse`, `slices_fix_conformal` (THEOREMS): with `h` fixed by the
slice counts, the light cone fixes `N`, and the slice areas fix the conformal factor of the
assembled metric. D¹⁷'s count metric had the cone and no scale; here the scale is `h`.

**§5 The shift.** `assembleShift N β h = −N² (dx⁰)² + h(dx + β dx⁰, dx + β dx⁰)`.
* `shift_slice_gram` (THEOREM): slice areas see neither `N` nor `β`.
* `shift_rate_sq`, `shift_rate_eq_iff` (THEOREMS): the record moving with label velocity `w` has
  `−g = N² − h(w + β, w + β) ≤ N²`, with equality exactly at `w = −β`.
* `rates_fix_lapse_shift` (THEOREM): the rates of the records moving with every velocity at a
  place fix `N²` and `β`. The shift is the velocity of the record whose count runs fastest.

**Not shown here.** That the exchange or the registrations supply `StaticRates` (it is an input);
what in the exchange would carry a shift; the field equation for `N` (that is
`Geometry.StaticEinstein`).
-/

namespace Unification.RegistrationCore.LapseRate

open Matrix Unification.Jacobson MeasureTheory
open Unification.RegistrationCore.AreaMetricLorentz (IsLorentzian)

/-! ## §1 The rate field from counts -/

section Counts

variable {X P : Type*} [Preorder P]

/-- **NAMED HYPOTHESIS** (static records). The count `A x` of the record at rest at `x` advances,
over every stretch of the whole's change, `N x > 0` times as fast as the reference count `R`. -/
structure StaticRates (A : X → TickCount P) (R : TickCount P) (N : X → ℝ) : Prop where
  pos : ∀ x, 0 < N x
  ratio : ∀ x p q, p ≤ q → (A x).elapsed p q = N x * R.elapsed p q

/-- **THEOREM**. `StaticRates` is the library's shared clock at one fixed ratio, place by place. -/
theorem staticRates_iff_shares (A : X → TickCount P) (R : TickCount P) (N : X → ℝ) :
    StaticRates A R N ↔ ∀ x, 0 < N x ∧ R.Shares (A x) (N x) (N x) := by
  constructor
  · intro h x
    refine ⟨h.pos x, h.pos x, h.pos x, fun p q hpq => ?_⟩
    rw [h.ratio x p q hpq]; exact ⟨le_rfl, le_rfl⟩
  · intro h
    refine ⟨fun x => (h x).1, fun x p q hpq => ?_⟩
    obtain ⟨-, -, -, H⟩ := h x
    exact le_antisymm (H p q hpq).2 (H p q hpq).1

/-- **THEOREM** (gravitational redshift as a count ratio). Records at rest at `x` and `y` share a
clock at the exact ratio `N x / N y`: over every stretch, `x` registers `N x / N y` ticks per tick
of `y`. -/
theorem redshift {A : X → TickCount P} {R : TickCount P} {N : X → ℝ} (h : StaticRates A R N)
    (x y : X) : (A y).Shares (A x) (N x / N y) (N x / N y) := by
  have hy := h.pos y
  have hq : 0 < N x / N y := div_pos (h.pos x) hy
  refine ⟨hq, hq, fun p q hpq => ?_⟩
  have e : (A x).elapsed p q = N x / N y * (A y).elapsed p q := by
    rw [h.ratio x p q hpq, h.ratio y p q hpq]; field_simp
  rw [e]; exact ⟨le_rfl, le_rfl⟩

/-- **THEOREM**. The exact count identity behind `redshift`. -/
theorem redshift_eq {A : X → TickCount P} {R : TickCount P} {N : X → ℝ} (h : StaticRates A R N)
    (x y : X) {p q : P} (hpq : p ≤ q) :
    (A x).elapsed p q * N y = (A y).elapsed p q * N x := by
  rw [h.ratio x p q hpq, h.ratio y p q hpq]; ring

/-- **THEOREM**. If the reference record advances over some stretch, the counts fix `N`. -/
theorem rate_unique {A : X → TickCount P} {R : TickCount P} {N N' : X → ℝ}
    (h : StaticRates A R N) (h' : StaticRates A R N')
    (hR : ∃ p q, p ≤ q ∧ R.elapsed p q ≠ 0) : N = N' := by
  obtain ⟨p, q, hpq, hne⟩ := hR
  funext x
  have := (h.ratio x p q hpq).symm.trans (h'.ratio x p q hpq)
  exact mul_right_cancel₀ hne this

/-- **THEOREM** (the reference record is a choice of unit). If the reference count `R` advances
`c > 0` times as fast as another count `R'`, the same records satisfy `StaticRates` against `R'`
with `c N`. -/
theorem reference_change {A : X → TickCount P} {R R' : TickCount P} {N : X → ℝ}
    (h : StaticRates A R N) {c : ℝ} (hc : 0 < c)
    (hR : ∀ p q, p ≤ q → R.elapsed p q = c * R'.elapsed p q) :
    StaticRates A R' (fun x => c * N x) :=
  ⟨fun x => mul_pos hc (h.pos x), fun x p q hpq => by
    rw [h.ratio x p q hpq, hR p q hpq]; ring⟩

/-- **THEOREM** (unique up to the reference). Two reference records give rate fields that differ
by one positive constant, provided some record advances over some stretch. -/
theorem rates_unique_up_to_scale {A : X → TickCount P} {R R' : TickCount P} {N N' : X → ℝ}
    (h : StaticRates A R N) (h' : StaticRates A R' N') {x₀ : X}
    (hA : ∃ p q, p ≤ q ∧ (A x₀).elapsed p q ≠ 0) : ∃ c, 0 < c ∧ ∀ x, N' x = c * N x := by
  obtain ⟨p, q, hpq, hne⟩ := hA
  have e₀ := h.ratio x₀ p q hpq
  have e₀' := h'.ratio x₀ p q hpq
  have hRne : R.elapsed p q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e₀; exact hne e₀
  have hR'ne : R'.elapsed p q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e₀'; exact hne e₀'
  refine ⟨N' x₀ / N x₀, div_pos (h'.pos x₀) (h.pos x₀), fun x => ?_⟩
  have ex := (h.ratio x p q hpq).symm.trans (h'.ratio x p q hpq)
  have ex₀ := e₀.symm.trans e₀'
  have hN₀ := (h.pos x₀).ne'
  field_simp
  have : N' x * R'.elapsed p q * N x₀ = N' x₀ * R'.elapsed p q * N x := by
    rw [← ex, ← ex₀]; ring
  have := mul_right_cancel₀ hR'ne (by linear_combination this :
    (N' x * N x₀) * R'.elapsed p q = (N' x₀ * N x) * R'.elapsed p q)
  linarith

/-- **THEOREM** (witness). Thermal clocks of tick lengths `τ x` against a thermal reference of
tick length `τr` satisfy `StaticRates` with `N x = τr / τ x`. -/
theorem thermalRates (τ : X → ℝ) (hτ : ∀ x, 0 < τ x) {τr : ℝ} (hr : 0 < τr) :
    StaticRates (fun x => thermalCount (τ x) (hτ x)) (thermalCount τr hr) (fun x => τr / τ x) :=
  (staticRates_iff_shares _ _ _).2 fun x =>
    ⟨div_pos hr (hτ x), thermal_shares hr (hτ x)⟩

/-- A record at a place that registers one tick per `τ` of that place's count `A`. -/
noncomputable def perTicks (A : TickCount P) (τ : ℝ) (hτ : 0 < τ) : TickCount P :=
  ⟨fun p => A.count p / τ, fun _ _ hpq => div_le_div_of_nonneg_right (A.mono hpq) hτ.le⟩

/-- **THEOREM** (Tolman–Ehrenfest as counts). Let the records at rest satisfy `StaticRates`, and
let the record at `x` register one tick per `τ x` of its place's count. If the reference advances
over some stretch, all of these records tick alike over every stretch exactly when
`τ x · N y = τ y · N x` for all places: with `T = ħ/τ`, `T(x) N(x)` is the same everywhere. -/
theorem tolman_iff {A : X → TickCount P} {R : TickCount P} {N : X → ℝ} (h : StaticRates A R N)
    (τ : X → ℝ) (hτ : ∀ x, 0 < τ x) (hR : ∃ p q, p ≤ q ∧ R.elapsed p q ≠ 0) :
    (∀ x y p q, p ≤ q → (perTicks (A x) (τ x) (hτ x)).elapsed p q =
        (perTicks (A y) (τ y) (hτ y)).elapsed p q) ↔
      ∀ x y, τ x * N y = τ y * N x := by
  have el : ∀ x p q, p ≤ q → (perTicks (A x) (τ x) (hτ x)).elapsed p q =
      N x / τ x * R.elapsed p q := fun x p q hpq => by
    have := h.ratio x p q hpq
    simp only [TickCount.elapsed, perTicks] at this ⊢
    rw [div_sub_div_same, this]; ring
  constructor
  · intro H x y
    obtain ⟨p, q, hpq, hne⟩ := hR
    have e := H x y p q hpq
    rw [el x p q hpq, el y p q hpq] at e
    have e' := mul_right_cancel₀ hne e
    have := (hτ x).ne'; have := (hτ y).ne'
    field_simp at e'
    linarith
  · intro H x y p q hpq
    rw [el x p q hpq, el y p q hpq]
    have := (hτ x).ne'; have := (hτ y).ne'
    congr 1
    field_simp
    linarith [H x y]

end Counts

/-! ## §2 Assembly at a point -/

section Assembly

/-- `−N² (dx⁰)² + h`, zero shift. -/
def assemble (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (-N ^ 2) (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => h a b) j) i

@[simp] theorem assemble_00 (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : assemble N h 0 0 = -N ^ 2 :=
  rfl
@[simp] theorem assemble_0s (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3) :
    assemble N h 0 b.succ = 0 := rfl
@[simp] theorem assemble_s0 (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3) :
    assemble N h a.succ 0 = 0 := rfl
@[simp] theorem assemble_ss (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    assemble N h a.succ b.succ = h a b := rfl

/-- **THEOREM**. The quadratic form of the assembled metric: on `(s, u)` and `(t, w)` it is
`−N² s t + u·h w`. -/
theorem form_assemble (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (s t : ℝ) (u w : Fin 3 → ℝ) :
    (Fin.cons s u : Fin 4 → ℝ) ⬝ᵥ assemble N h *ᵥ (Fin.cons t w : Fin 4 → ℝ) =
      -N ^ 2 * s * t + u ⬝ᵥ h *ᵥ w := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, assemble_00,
    assemble_0s, assemble_s0, assemble_ss, Fin.sum_univ_zero]
  ring

theorem assemble_symm {N : ℝ} {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.IsSymm) :
    (assemble N h).IsSymm := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · rfl
  · rfl
  · rfl
  · simp only [transpose_apply, assemble_ss]
    exact congrFun (congrFun hh.eq a) b

theorem schur_assemble (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    Geometry.FrameGramSchmidt.schur (assemble N h) = h := by
  ext k l
  simp [Geometry.FrameGramSchmidt.schur]

theorem posForm_of_posDef {n : ℕ} {h : Matrix (Fin n) (Fin n) ℝ} (hh : h.PosDef) :
    Geometry.FrameGramSchmidt.PosForm h := fun v hv => by
  have := hh.dotProduct_mulVec_pos hv
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum] at this
  unfold Geometry.FrameGramSchmidt.qf
  refine this.trans_eq (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_)
  ring

/-- **THEOREM**. A symmetric `(n+1) × (n+1)` form with `g₀₀ < 0` and positive-definite Schur
complement is Lorentzian (Gram–Schmidt, `Geometry.FrameGramSchmidt.lorentz`, on a constant family). -/
theorem isLorentzian_of_split {n : ℕ} {g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hs : g.IsSymm)
    (h0 : g 0 0 < 0) (hS : Geometry.FrameGramSchmidt.PosForm (Geometry.FrameGramSchmidt.schur g)) :
    IsLorentzian g := by
  obtain ⟨L, -, hL⟩ := Geometry.FrameGramSchmidt.lorentz (X := ℝ) (fun _ => g)
    (fun _ _ => contDiff_const) (fun _ => hs) (fun _ => h0) (fun _ => hS)
  have hL0 := hL 0
  have hη : (minkowskiMatrix (n + 1)).det ≠ 0 := by
    unfold minkowskiMatrix
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> norm_num
  have hdet : (L 0).det ≠ 0 := by
    intro h0'
    apply hη
    rw [← hL0, det_mul, det_mul, det_transpose, h0']; ring
  have hu : IsUnit (L 0).det := isUnit_iff_ne_zero.2 hdet
  refine ⟨(L 0)⁻¹, (isUnit_nonsing_inv_det_iff).2 hu, ?_⟩
  rw [← hL0]
  have hLi : (L 0) * (L 0)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hLiT : ((L 0)⁻¹)ᵀ * (L 0)ᵀ = 1 := by rw [← transpose_mul, hLi, transpose_one]
  calc g = (((L 0)⁻¹)ᵀ * (L 0)ᵀ) * g * ((L 0) * (L 0)⁻¹) := by rw [hLiT, hLi, one_mul, mul_one]
    _ = ((L 0)⁻¹)ᵀ * ((L 0)ᵀ * g * L 0) * (L 0)⁻¹ := by simp only [Matrix.mul_assoc]

/-- **THEOREM**. `−N² (dx⁰)² + h` is Lorentzian for `N ≠ 0` and positive-definite `h`. -/
theorem isLorentzian_assemble {N : ℝ} (hN : N ≠ 0) {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hh : h.PosDef) : IsLorentzian (assemble N h) := by
  have hs : h.IsSymm := by simpa [IsSymm, IsHermitian] using hh.1
  refine isLorentzian_of_split (assemble_symm hs) ?_ ?_
  · rw [assemble_00]; have := pow_pos (abs_pos.2 hN) 2; rw [sq_abs] at this; linarith
  · rw [schur_assemble]; exact posForm_of_posDef hh

/-- **THEOREM** (slice areas). Every 2-plane in the slice `x⁰ = 0` has, in the assembled metric,
the squared area `h` gives it. -/
theorem slice_gram (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    AreaMetricLorentz.gram (assemble N h) (Fin.cons 0 u) (Fin.cons 0 w) = AreaMetric.gram h u w := by
  simp only [AreaMetricLorentz.gram, AreaMetric.gram, form_assemble]; ring

/-- **THEOREM**. Along the record at rest, `−g(e₀, e₀) = N²`. -/
theorem static_rate_sq (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    -((Fin.cons 1 0 : Fin 4 → ℝ) ⬝ᵥ assemble N h *ᵥ (Fin.cons 1 0 : Fin 4 → ℝ)) = N ^ 2 := by
  rw [form_assemble]; simp

/-- **THEOREM**. A record moving with label velocity `w`: `−g = N² − h(w, w)`. -/
theorem moving_rate_sq (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ) :
    -((Fin.cons 1 w : Fin 4 → ℝ) ⬝ᵥ assemble N h *ᵥ (Fin.cons 1 w : Fin 4 → ℝ)) =
      N ^ 2 - w ⬝ᵥ h *ᵥ w := by
  rw [form_assemble]; ring

open Kinematics in
/-- **THEOREM** (the static ratio times the kinematic ratio). For `N > 0` and a record moving with
label velocity `w` (`h(w, w) ≥ 0`), local speed `v = √(h(w, w))/N`: its proper rate `√(−g)` is
`N · properRate v`, the factor of §1 times the factor of section M's `CountRatioIsProperRate`. -/
theorem moving_rate {N : ℝ} (hN : 0 < N) (h : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ)
    (hw : 0 ≤ w ⬝ᵥ h *ᵥ w) :
    Real.sqrt (-((Fin.cons 1 w : Fin 4 → ℝ) ⬝ᵥ assemble N h *ᵥ (Fin.cons 1 w : Fin 4 → ℝ))) =
      N * properRate (Real.sqrt (w ⬝ᵥ h *ᵥ w) / N) := by
  rw [moving_rate_sq, properRate, div_pow, Real.sq_sqrt hw]
  rw [show N ^ 2 - w ⬝ᵥ h *ᵥ w = N ^ 2 * (1 - w ⬝ᵥ h *ᵥ w / N ^ 2) by field_simp]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le]

/-- `diag(c, 1, 1, 1)`: the relabelling `x⁰ ↦ c x⁰`. -/
def timeScale (c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := diagonal (Fin.cons c 1)

/-- **THEOREM**. Rescaling the label `x⁰` by `c` multiplies the lapse by `c`. -/
theorem assemble_smul (c N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    assemble (c * N) h = (timeScale c)ᵀ * assemble N h * timeScale c := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩ <;>
  simp [timeScale, diagonal_transpose, mul_diagonal, diagonal_mul]
  ring

/-- **THEOREM** (uniqueness up to the reference record). Let `N, M > 0` and `h` positive definite
at every place, and let `h'` be the spatial block of another static zero-shift metric field
`assemble (M x) (h' x)` whose slice is spacelike. If its slice areas are those of `h` and its
static clocks tick in the ratios `N x / N y`, then `M = c N` for one `c > 0` and the metric field
is `assemble (N x) (h x)` with `x⁰ ↦ c x⁰`. -/
theorem assemble_unique {X : Type*} [Nonempty X] {N M : X → ℝ} (hN : ∀ x, 0 < N x)
    (hM : ∀ x, 0 < M x) {h h' : X → Matrix (Fin 3) (Fin 3) ℝ} (hh : ∀ x, (h x).PosDef)
    (hspace : ∀ x (u : Fin 3 → ℝ), u ≠ 0 →
      0 < (Fin.cons 0 u : Fin 4 → ℝ) ⬝ᵥ assemble (M x) (h' x) *ᵥ (Fin.cons 0 u : Fin 4 → ℝ))
    (hsym : ∀ x, (h' x).IsSymm)
    (hA : ∀ x u w, AreaMetricLorentz.gram (assemble (M x) (h' x)) (Fin.cons 0 u) (Fin.cons 0 w) =
      AreaMetricLorentz.gram (assemble (N x) (h x)) (Fin.cons 0 u) (Fin.cons 0 w))
    (hratio : ∀ x y, M x * N y = M y * N x) :
    ∃ c, 0 < c ∧ ∀ x, assemble (M x) (h' x) = (timeScale c)ᵀ * assemble (N x) (h x) * timeScale c := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨M x₀ / N x₀, div_pos (hM x₀) (hN x₀), fun x => ?_⟩
  have hpd : (h' x).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
    · simpa [IsHermitian] using (hsym x).eq
    · have := hspace x u hu
      rw [form_assemble] at this
      simpa using this
  have hh' : h' x = h x := by
    refine AreaMetric.metric_of_areas_unique hpd (hh x) fun u w => ?_
    have := hA x u w
    rwa [slice_gram, slice_gram] at this
  have hMx : M x = M x₀ / N x₀ * N x := by
    have := hratio x x₀; have := (hN x₀).ne'; field_simp; linarith
  rw [hh', hMx, assemble_smul]

end Assembly

/-! ## The two inputs together: link counts and clock counts -/

section Links

open LinkCrofton

/-- **The two named inputs at once.** At every place `x`: link distributions `μ x` whose Crofton
counts are the areas of a positive-definite `h x` (section W), and record counts with
`StaticRates` (premises 1 and 6). -/
structure LinkLapse (X P : Type*) [Preorder P] where
  μ : X → Measure (Fin 3 → ℝ)
  h : X → Matrix (Fin 3) (Fin 3) ℝ
  h_pd : ∀ x, (h x).PosDef
  links : ∀ x u v, AreaMetric.gram (h x) u v = linkCount (μ x) (u ⨯₃ v) ^ 2
  A : X → TickCount P
  R : TickCount P
  N : X → ℝ
  rates : StaticRates A R N

namespace LinkLapse

variable {X P : Type*} [Preorder P] (L : LinkLapse X P)

/-- The assembled metric at `x`. -/
def metric (x : X) : Matrix (Fin 4) (Fin 4) ℝ := assemble (L.N x) (L.h x)

/-- **THEOREM** (assembly). At every place the assembled metric is Lorentzian, every 2-plane in
the slice has as its squared area the squared link count through it, the record at rest has
`−g(e₀, e₀) = N²`, and records at rest at `x` and `y` share a clock at ratio `N x / N y`. -/
theorem assembled (x : X) :
    IsLorentzian (L.metric x) ∧
      (∀ u w, AreaMetricLorentz.gram (L.metric x) (Fin.cons 0 u) (Fin.cons 0 w) =
        linkCount (L.μ x) (u ⨯₃ w) ^ 2) ∧
      -((Fin.cons 1 0 : Fin 4 → ℝ) ⬝ᵥ L.metric x *ᵥ (Fin.cons 1 0 : Fin 4 → ℝ)) = L.N x ^ 2 ∧
      ∀ y, (L.A y).Shares (L.A x) (L.N x / L.N y) (L.N x / L.N y) :=
  ⟨isLorentzian_assemble (L.rates.pos x).ne' (L.h_pd x),
    fun u w => by rw [metric, slice_gram, L.links],
    static_rate_sq _ _,
    fun y => redshift L.rates x y⟩

/-- **THEOREM** (construction). Isotropic link distributions with positive count at every place,
and record counts with `StaticRates`, give a `LinkLapse` (W's `isotropic_links_metric`). -/
noncomputable def ofIsotropic (μ : X → Measure (Fin 3 → ℝ)) (hμ : ∀ x, Isotropic (μ x))
    (hc : ∀ x, 0 < linkCount (μ x) e₀) (A : X → TickCount P) (R : TickCount P) (N : X → ℝ)
    (hN : StaticRates A R N) : LinkLapse X P where
  μ := μ
  h x := Classical.choose (isotropic_links_metric (hμ x) (hc x))
  h_pd x := (Classical.choose_spec (isotropic_links_metric (hμ x) (hc x))).1
  links x u v := (Classical.choose_spec (isotropic_links_metric (hμ x) (hc x))).2 u v
  A := A
  R := R
  N := N
  rates := hN

end LinkLapse

/-- **THEOREM** (inhabited). The uniform ball of link directions at every place and thermal
clocks of any positive tick lengths give a `LinkLapse`. -/
theorem linkLapse_inhabited (X : Type*) (τ : X → ℝ) (hτ : ∀ x, 0 < τ x) :
    Nonempty (LinkLapse X ℝ) :=
  ⟨LinkLapse.ofIsotropic (fun _ => ballDirections) (fun _ => ballDirections_isotropic)
    (fun _ => ballDirections_count_pos) _ _ _ (thermalRates τ hτ one_pos)⟩

end Links

/-! ## §3 Tilted cross-sections -/

section Tilt

/-- **THEOREM** (the count on a tilted cross-section). The 2-plane on the slice vector `u` and the
tilted vector `w + s e₀` has squared area `gram_h(u, w) − s² N² h(u, u)`. -/
theorem tilted_gram (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : h.IsSymm) (s : ℝ)
    (u w : Fin 3 → ℝ) :
    AreaMetricLorentz.gram (assemble N h) (Fin.cons 0 u) (Fin.cons s w) =
      AreaMetric.gram h u w - s ^ 2 * N ^ 2 * (u ⬝ᵥ h *ᵥ u) := by
  have _ := hh
  simp only [AreaMetricLorentz.gram, AreaMetric.gram, form_assemble]; ring

/-- **THEOREM**. For `h`-orthonormal `u, w` the tilted count is `1 − s² N²`. -/
theorem tilted_unit (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : h.IsSymm) (s : ℝ)
    {u w : Fin 3 → ℝ} (hu : u ⬝ᵥ h *ᵥ u = 1) (hw : w ⬝ᵥ h *ᵥ w = 1) (huw : u ⬝ᵥ h *ᵥ w = 0) :
    AreaMetricLorentz.gram (assemble N h) (Fin.cons 0 u) (Fin.cons s w) = 1 - s ^ 2 * N ^ 2 := by
  rw [tilted_gram N h hh, AreaMetric.gram, hu, hw, huw]; ring

/-- **THEOREM**. The tilted plane turns null exactly at `s N = ±1`, where it contains the light
direction `w ± e₀/N`; the count the assembled metric assigns it falls to zero there. -/
theorem tilted_null_iff (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hh : h.IsSymm) (s : ℝ)
    {u w : Fin 3 → ℝ} (hu : u ⬝ᵥ h *ᵥ u = 1) (hw : w ⬝ᵥ h *ᵥ w = 1) (huw : u ⬝ᵥ h *ᵥ w = 0) :
    AreaMetricLorentz.gram (assemble N h) (Fin.cons 0 u) (Fin.cons s w) = 0 ↔
      s * N = 1 ∨ s * N = -1 := by
  rw [tilted_unit N h hh s hu hw huw]
  constructor
  · intro e
    have : (s * N - 1) * (s * N + 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (e | e)
    · linear_combination (-(s * N) - 1) * e
    · linear_combination (1 - s * N) * e

end Tilt

/-! ## §4 Against D¹⁷: the cone and the slice fix the metric -/

section Cone

theorem posDef_00_pos {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) : 0 < h 0 0 := by
  have := hh.dotProduct_mulVec_pos (x := Pi.single 0 1) (by simp)
  simpa [dotProduct, mulVec, Pi.single_apply] using this

/-- **THEOREM** (the light cone fixes the lapse once `h` is fixed). For `N, M > 0` and
positive-definite `h`: if `assemble N h` and `assemble M h` have the same null vectors, `N = M`. -/
theorem cone_fixes_lapse {N M : ℝ} (hN : 0 < N) (hM : 0 < M) {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hh : h.PosDef)
    (hcone : ∀ v : Fin 4 → ℝ, v ⬝ᵥ assemble N h *ᵥ v = 0 → v ⬝ᵥ assemble M h *ᵥ v = 0) :
    N = M := by
  have h00 := posDef_00_pos hh
  set w : Fin 3 → ℝ := Pi.single 0 (N / Real.sqrt (h 0 0))
  have hww : w ⬝ᵥ h *ᵥ w = N ^ 2 := by
    simp only [w, dotProduct, mulVec, Pi.single_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero]
    have hsq := Real.sq_sqrt h00.le
    have hne : √(h 0 0) ≠ 0 := (Real.sqrt_pos.2 h00).ne'
    field_simp
    rw [hsq]
  have hnull := hcone (Fin.cons 1 w) (by rw [form_assemble, hww]; ring)
  rw [form_assemble, hww] at hnull
  have : M ^ 2 = N ^ 2 := by linarith
  have := (sq_eq_sq₀ hM.le hN.le).1 this
  exact this.symm

/-- **THEOREM**. Under a positive-definite `h`, the slice plane on `e₀, e₁` has positive squared
area `h₀₀ h₁₁ − h₀₁²`. -/
theorem gram01_pos {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) :
    0 < AreaMetric.gram h (Pi.single 0 1) (Pi.single 1 1) := by
  have h00 := posDef_00_pos hh
  have hs : h 1 0 = h 0 1 := by
    have := (show h.IsSymm by simpa [IsSymm, IsHermitian] using hh.1)
    exact congrFun (congrFun this.eq 0) 1
  have hv : (![h 0 1, -h 0 0, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro e
    have := congrFun e 1
    simp at this
    linarith
  have := hh.dotProduct_mulVec_pos hv
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three] at this
  simp only [AreaMetric.gram, dotProduct, mulVec, Fin.sum_univ_three, Pi.single_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul] at this ⊢
  simp only [hs] at this ⊢
  have key : 0 < h 0 0 * (h 0 0 * h 1 1 - h 0 1 ^ 2) := by nlinarith
  exact pos_of_mul_pos_right key h00.le |> fun h' => by nlinarith

/-- **THEOREM** (the slice areas fix the conformal factor). If `Ω > 0` and `Ω · assemble N h`
gives every slice 2-plane the same area as `assemble N h`, with `h` positive definite, then
`Ω = 1`. The cone alone (D¹⁷) fixes the metric up to `Ω`; the link counts fix `Ω`. -/
theorem slices_fix_conformal {Ω N : ℝ} (hΩ : 0 < Ω) {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hh : h.PosDef)
    (hA : ∀ u w, AreaMetricLorentz.gram (Ω • assemble N h) (Fin.cons 0 u) (Fin.cons 0 w) =
      AreaMetricLorentz.gram (assemble N h) (Fin.cons 0 u) (Fin.cons 0 w)) : Ω = 1 := by
  have h00 := posDef_00_pos hh
  set u : Fin 3 → ℝ := Pi.single 0 1
  set w : Fin 3 → ℝ := Pi.single 1 1
  have e := hA u w
  rw [AreaMetricLorentz.gram_smul, slice_gram] at e
  have hg : 0 < AreaMetric.gram h u w := gram01_pos hh
  have : (Ω ^ 2 - 1) * AreaMetric.gram h u w = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · nlinarith
  · exact absurd h1 hg.ne'

/-- **THEOREM** (the cone and the slices fix the assembled metric). Two assembled metrics with
`N, M > 0` and positive-definite spatial blocks, the same slice areas and the same null vectors,
are equal. -/
theorem cone_slices_fix {N M : ℝ} (hN : 0 < N) (hM : 0 < M) {h h' : Matrix (Fin 3) (Fin 3) ℝ}
    (hh : h.PosDef) (hh' : h'.PosDef)
    (hA : ∀ u w, AreaMetricLorentz.gram (assemble M h') (Fin.cons 0 u) (Fin.cons 0 w) =
      AreaMetricLorentz.gram (assemble N h) (Fin.cons 0 u) (Fin.cons 0 w))
    (hcone : ∀ v : Fin 4 → ℝ, v ⬝ᵥ assemble N h *ᵥ v = 0 → v ⬝ᵥ assemble M h' *ᵥ v = 0) :
    assemble M h' = assemble N h := by
  have e : h' = h := AreaMetric.metric_of_areas_unique hh' hh fun u w => by
    have := hA u w; rwa [slice_gram, slice_gram] at this
  subst e
  rw [cone_fixes_lapse hN hM hh hcone]

end Cone

/-! ## §5 The shift -/

section Shift

/-- `−N² (dx⁰)² + h(dx + β dx⁰, dx + β dx⁰)`. -/
def assembleShift (N : ℝ) (β : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases (-N ^ 2 + β ⬝ᵥ h *ᵥ β) (fun b => (β ᵥ* h) b) j)
      (fun a => Fin.cases ((h *ᵥ β) a) (fun b => h a b) j) i

/-- **THEOREM**. The form of the shifted metric: on `(s, u)` and `(t, w)` it is
`−N² s t + (u + s β)·h (w + t β)`. -/
theorem form_shift (N : ℝ) (β : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (s t : ℝ)
    (u w : Fin 3 → ℝ) :
    (Fin.cons s u : Fin 4 → ℝ) ⬝ᵥ assembleShift N β h *ᵥ (Fin.cons t w : Fin 4 → ℝ) =
      -N ^ 2 * s * t + (u + s • β) ⬝ᵥ h *ᵥ (w + t • β) := by
  simp only [dotProduct, mulVec, vecMul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    assembleShift, of_apply, Fin.cases_zero, Fin.cases_succ, Fin.sum_univ_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **THEOREM**. Zero shift is `assemble`. -/
theorem assembleShift_zero (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    assembleShift N 0 h = assemble N h := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩ <;>
  simp [assembleShift]

/-- **THEOREM**. Slice areas see neither the lapse nor the shift. -/
theorem shift_slice_gram (N : ℝ) (β : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ)
    (u w : Fin 3 → ℝ) :
    AreaMetricLorentz.gram (assembleShift N β h) (Fin.cons 0 u) (Fin.cons 0 w) =
      AreaMetric.gram h u w := by
  simp only [AreaMetricLorentz.gram, AreaMetric.gram, form_shift, zero_smul, add_zero]; ring

/-- **THEOREM**. A record moving with label velocity `w` has `−g = N² − h(w + β, w + β)`. -/
theorem shift_rate_sq (N : ℝ) (β : Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ) :
    -((Fin.cons 1 w : Fin 4 → ℝ) ⬝ᵥ assembleShift N β h *ᵥ (Fin.cons 1 w : Fin 4 → ℝ)) =
      N ^ 2 - (w + β) ⬝ᵥ h *ᵥ (w + β) := by
  rw [form_shift, one_smul]; ring

/-- **THEOREM**. No record ticks faster than `N`, and only the one moving with `w = −β` reaches
it (`h` positive definite). -/
theorem shift_rate_eq_iff (N : ℝ) (β : Fin 3 → ℝ) {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef)
    (w : Fin 3 → ℝ) :
    -((Fin.cons 1 w : Fin 4 → ℝ) ⬝ᵥ assembleShift N β h *ᵥ (Fin.cons 1 w : Fin 4 → ℝ)) ≤ N ^ 2 ∧
      (-((Fin.cons 1 w : Fin 4 → ℝ) ⬝ᵥ assembleShift N β h *ᵥ (Fin.cons 1 w : Fin 4 → ℝ)) =
        N ^ 2 ↔ w = -β) := by
  rw [shift_rate_sq]
  have hnn : 0 ≤ (w + β) ⬝ᵥ h *ᵥ (w + β) := by
    by_cases h0 : w + β = 0
    · rw [h0]; simp
    · have := hh.dotProduct_mulVec_pos h0; simpa using this.le
  refine ⟨by linarith, ⟨fun e => ?_, fun e => ?_⟩⟩
  · have h0 : (w + β) ⬝ᵥ h *ᵥ (w + β) = 0 := by linarith
    by_contra hne
    have : w + β ≠ 0 := fun h' => hne (eq_neg_of_add_eq_zero_left h')
    have := hh.dotProduct_mulVec_pos this
    simp only [star_trivial] at this
    linarith
  · rw [e, neg_add_cancel]; simp

/-- **THEOREM** (the rates of moving records fix lapse and shift). If the records moving with every
label velocity `w` at a place tick at the same rates in two shifted metrics with the same
positive-definite `h`, the lapses agree up to sign and the shifts agree. -/
theorem rates_fix_lapse_shift {N N' : ℝ} {β β' : Fin 3 → ℝ} {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hh : h.PosDef)
    (hr : ∀ w : Fin 3 → ℝ,
      (Fin.cons 1 w : Fin 4 → ℝ) ⬝ᵥ assembleShift N β h *ᵥ (Fin.cons 1 w : Fin 4 → ℝ) =
        (Fin.cons 1 w : Fin 4 → ℝ) ⬝ᵥ assembleShift N' β' h *ᵥ (Fin.cons 1 w : Fin 4 → ℝ)) :
    N ^ 2 = N' ^ 2 ∧ β = β' := by
  have hs : h.IsSymm := by simpa [IsSymm, IsHermitian] using hh.1
  have e1 := hr (-β)
  have e2 := hr (-β')
  simp only [form_shift, one_smul, neg_add_cancel] at e1 e2
  have q0 : (0 : Fin 3 → ℝ) ⬝ᵥ h *ᵥ 0 = 0 := by simp
  rw [q0] at e1 e2
  have hsym : ∀ a : Fin 3 → ℝ, (-a) ⬝ᵥ h *ᵥ (-a) = a ⬝ᵥ h *ᵥ a := fun a => by
    simp [mulVec_neg, dotProduct_neg]
  have hd1 : -β + β' = β' - β := by abel
  have hd2 : -β' + β = -(β' - β) := by abel
  rw [hd1] at e1
  rw [hd2, hsym] at e2
  set q := (β' - β) ⬝ᵥ h *ᵥ (β' - β) with hq
  have hz : q = 0 := by linarith
  have hbe : β' - β = 0 := by
    by_contra hne
    have := hh.dotProduct_mulVec_pos hne
    simp only [star_trivial] at this
    linarith
  exact ⟨by linarith, (sub_eq_zero.1 hbe).symm⟩

end Shift

end Unification.RegistrationCore.LapseRate

#print axioms Unification.RegistrationCore.LapseRate.StaticRates
#print axioms Unification.RegistrationCore.LapseRate.staticRates_iff_shares
#print axioms Unification.RegistrationCore.LapseRate.redshift
#print axioms Unification.RegistrationCore.LapseRate.redshift_eq
#print axioms Unification.RegistrationCore.LapseRate.rate_unique
#print axioms Unification.RegistrationCore.LapseRate.reference_change
#print axioms Unification.RegistrationCore.LapseRate.rates_unique_up_to_scale
#print axioms Unification.RegistrationCore.LapseRate.thermalRates
#print axioms Unification.RegistrationCore.LapseRate.perTicks
#print axioms Unification.RegistrationCore.LapseRate.tolman_iff
#print axioms Unification.RegistrationCore.LapseRate.assemble
#print axioms Unification.RegistrationCore.LapseRate.form_assemble
#print axioms Unification.RegistrationCore.LapseRate.assemble_symm
#print axioms Unification.RegistrationCore.LapseRate.schur_assemble
#print axioms Unification.RegistrationCore.LapseRate.posForm_of_posDef
#print axioms Unification.RegistrationCore.LapseRate.isLorentzian_of_split
#print axioms Unification.RegistrationCore.LapseRate.isLorentzian_assemble
#print axioms Unification.RegistrationCore.LapseRate.slice_gram
#print axioms Unification.RegistrationCore.LapseRate.static_rate_sq
#print axioms Unification.RegistrationCore.LapseRate.moving_rate_sq
#print axioms Unification.RegistrationCore.LapseRate.moving_rate
#print axioms Unification.RegistrationCore.LapseRate.timeScale
#print axioms Unification.RegistrationCore.LapseRate.assemble_smul
#print axioms Unification.RegistrationCore.LapseRate.assemble_unique
#print axioms Unification.RegistrationCore.LapseRate.LinkLapse
#print axioms Unification.RegistrationCore.LapseRate.LinkLapse.metric
#print axioms Unification.RegistrationCore.LapseRate.LinkLapse.assembled
#print axioms Unification.RegistrationCore.LapseRate.LinkLapse.ofIsotropic
#print axioms Unification.RegistrationCore.LapseRate.linkLapse_inhabited
#print axioms Unification.RegistrationCore.LapseRate.tilted_gram
#print axioms Unification.RegistrationCore.LapseRate.tilted_unit
#print axioms Unification.RegistrationCore.LapseRate.tilted_null_iff
#print axioms Unification.RegistrationCore.LapseRate.posDef_00_pos
#print axioms Unification.RegistrationCore.LapseRate.cone_fixes_lapse
#print axioms Unification.RegistrationCore.LapseRate.gram01_pos
#print axioms Unification.RegistrationCore.LapseRate.slices_fix_conformal
#print axioms Unification.RegistrationCore.LapseRate.cone_slices_fix
#print axioms Unification.RegistrationCore.LapseRate.assembleShift
#print axioms Unification.RegistrationCore.LapseRate.form_shift
#print axioms Unification.RegistrationCore.LapseRate.assembleShift_zero
#print axioms Unification.RegistrationCore.LapseRate.shift_slice_gram
#print axioms Unification.RegistrationCore.LapseRate.shift_rate_sq
#print axioms Unification.RegistrationCore.LapseRate.shift_rate_eq_iff
#print axioms Unification.RegistrationCore.LapseRate.rates_fix_lapse_shift
