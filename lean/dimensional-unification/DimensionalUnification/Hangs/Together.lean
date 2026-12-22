import DimensionalUnification.Hangs.AreaCount
import DimensionalUnification.Hangs.Cut
import DimensionalUnification.Hangs.Matter
import DimensionalUnification.Hangs.PrimePairs
import DimensionalUnification.Hangs.RecordCone
import DimensionalUnification.Hangs.Unruh

/-!
# The chain with its inputs derived

The core is one theorem with a list of inputs. Here is the same chain for a real metric, with the second law, the perfect reset,
the curvature identities, the focusing of light, the horizon's temperature and the area law all taken off that list, and with
nothing asked about waste. Each is a theorem in another file of this folder. It is said four times, each time from one step
earlier.

* `einstein_iff`: in any dimension from three up, for any conserved energy.
* `Gravity.einstein`: from a field that a record reads, for any record with `m ≥ 2` directions. That is a metric with one direction of
  time and `m` of space. The energy is conserved because the matter obeys a wave equation.
* `Premises.einstein`: the same for a synchronised record, with the number of its registrations.
* `Premises.einstein_of_primes`: from a registration between prime modes. Then `m = 3`. No premise names three, four or `9/4`.

`Expanding.gravity_holds` and `Expanding.primes_hold` show that the premises hold together.

**What it starts from.**
1. A registration whose holders are each one prime mode, and share one exact phase (`PrimePairs.PrimeRegistration`). It is there
   to say how many directions there are, and nothing else uses it.
2. A synchronised record with shared separations, and one direction for each of the registration's `m` indices (`SyncRecord`). It
   is the record of that registration: the two merge the same histories.
3. A smooth field of matrices that the record reads: at each point, along the record's count and its directions, it is an
   interval that sees no more than the record does, and for which a full turn is light-like (`ReadBy`). `readBy_iff`: this asks
   exactly for a smooth metric with one direction of time and as many of space as the record has directions. So that there is a
   metric is assumed, and what the record gives is the number.
4. A scalar field that obeys its wave equation in the metric this gives (`ReadBy.metric`).
5. The correlations of a vacuum near a horizon: a function of the interval alone, analytic except at time-like separation, that
   grows without bound towards the light cone (`IsVacuum`). At each point, a bath at a temperature at which they are thermal along
   the horizon's boost (`IsThermal`).
6. A limit on the entropy of a view that is cut along a patch of horizon, the same for every horizon. It adds over parts, is finite
   on bounded parts and not zero, and has no special place (`Capacity`). Nothing has to be registered there, and the limit need not
   be reached.

**What it says.** There are two holders and three directions, and the record holds `n^(9/4)` registrations. There is one `η > 0`
such that the limit on a horizon is `η` times area. Take the whole as a wave, and a horizon as a cut of it: one side is seen and the
other is not. At every null crossing the wave can bring the view the energy `δQ` that crosses, while the limit changes by `η δA`,
with the vacuum leaving the least room under it (`Cut.Holds`), **exactly when** the metric's own curvature obeys Einstein's
equation with one `Λ` and `G = 1/(4ħη)`. Here `δQ` is the energy of the boost that flows through a small patch of horizon and `δA`
is what the patch gains, to leading order in its size (`energy_through`, `area_gained`).

Synchronisation and shared separations are used for the number of registrations only. `Gravity.einstein` asks for neither.

Nothing is asked about waste. That what is seen is in a thermal state follows from its correlations (`Cut.gibbs_of_thermal`), and
that its entropy then changes by `δQ/T` is a theorem (`Cut.Change.first_law`). `Gravity.reversible` says the same of finite exchanges
with a record, for a measurer who keeps one.

**What is still a physical identification** and not a theorem: that the energy which crosses is the energy of the view (`δQ`), that the
limit on a view goes by the area of the cut (`η δA`), and that the vacuum leaves the least room under that limit. The view here has
finitely many levels, and is tied to the vacuum of premise 5 by its temperature only.
-/

namespace DimensionalUnification.Together

open MeasureTheory Matrix Filter Topology
open DimensionalUnification.S3 DimensionalUnification.S6 DimensionalUnification.Geometry DimensionalUnification.Unruh
open DimensionalUnification.FirstLaw DimensionalUnification.Cut DimensionalUnification.PrimePairs
open DimensionalUnification.Geometry.Spacetime (Approached)
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## What crosses, and the area gained -/

/-- **What crosses.** The boost energy that flows through the piece of horizon within `ℓ` before `p` is `κ T_ab k^a k^b` for each
unit of `ℓ²/2`, as `ℓ → 0`. -/
theorem energy_through (S : Spacetime d) (κ : ℝ) {p k : Vec d} (hk : IsNull k) {γ : ℝ → Vec d}
    (hγ : Reaches γ p ((S.frame p).E *ᵥ k)) :
    Tendsto (fun ℓ => (∫ s in (-ℓ)..0, κ * -s * ev (γ s) (flux S.T (S.rays p k hk).k)) / (ℓ ^ 2 / 2)) (𝓝[>] 0)
      (𝓝 (κ * (k ⬝ᵥ (S.That p *ᵥ k)))) := by
  have h := heat_of_patch S.T (S.rays p k hk).k (S.rays p k hk).tangent κ hγ
  rwa [quad_frame] at h

/-- **The area gained.** The area of the same piece of horizon grows by `R_ab k^a k^b` for each unit of `ℓ²/2`, as `ℓ → 0`. -/
theorem area_gained (S : Spacetime d) {p k : Vec d} (hk : IsNull k) {γ : ℝ → Vec d}
    (hγ : Reaches γ p ((S.frame p).E *ᵥ k)) :
    Tendsto (fun ℓ => (∫ s in (-ℓ)..0, ev (γ s) (expansion S.metric (S.rays p k hk).k)) / (ℓ ^ 2 / 2)) (𝓝[>] 0)
      (𝓝 (S.deltaA 1 p k)) := by
  have h := area_of_patch (S.rays p k hk) hγ
  rw [quad_frame] at h
  rwa [S.deltaA_eq 1 p k hk, one_mul]

/-- **Einstein's equation, with the core's inputs derived.** The stress tensor is any conserved one. Energy and area are for each
unit of the patch (`energy_through`, `area_gained`). -/
theorem einstein_iff (hd : 3 ≤ d) (S : Spacetime d) {ħ : ℝ} (hħ : 0 < ħ) {κ : Vec d → ℝ} (hκ : ∀ p, 0 < κ p)
    {W : ℂ → ℂ} (vacuum : IsVacuum W) (bath : Vec d → ThermalBath)
    (thermal : ∀ p, IsThermal (fun z => W (sep 1 (κ p) z)) (ħ / (bath p).kT)) (N : Capacity (d - 2)) :
    ∃ η : ℝ, 0 < η ∧ (∀ P, (N.most P).toReal = η * (volume P).toReal) ∧
      ((∀ p k, IsNull k → Holds (bath p) (κ p * (k ⬝ᵥ (S.That p *ᵥ k))) (η * S.deltaA 1 p k)) ↔
        ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
          C (8 * Real.pi * newtonG ħ η) * S.T a b) := by
  obtain ⟨η, hη, harea⟩ := N.eq_area
  let K : Scales d := ⟨ħ, hħ, η, hη, 1, one_pos, κ, hκ⟩
  refine ⟨η, hη, harea, ?_⟩
  rw [← S.einstein_iff_cut K hd]
  refine forall_congr' fun p => forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [holds_iff, holds_iff, (bath_unique S K p one_pos vacuum (bath p)).mp (thermal p)]
  change _ ↔ κ p * 1 * (k ⬝ᵥ (S.That p *ᵥ k)) = _
  rw [mul_one]
  exact Iff.rfl

/-! ## Starting from the record -/

/-- **A field that a record reads.** `g p` is a matrix at each point `p`, smooth in `p`. `E p` lays the record's count and its `m`
directions out at `p`. Along them `g p` is an interval that sees no more than the record does, for which a full turn is light-like
(`RecordCone.RecordInterval`), in units where a tick of the count has interval `-1`. `readBy_iff` says how much this asks. -/
structure ReadBy {m : ℕ} (T : ℝ) (L : Fin m → ℝ) (g : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) where
  smooth : ∀ a b, ContDiff ℝ ∞ fun p => g p a b
  E : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  interval : ∀ p, RecordCone.RecordInterval T L ((E p)ᵀ * g p * E p)
  tick : ∀ p, ((E p)ᵀ * g p * E p) 0 0 = -1

namespace ReadBy

variable {m : ℕ} {T : ℝ} {L : Fin m → ℝ} {g : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  (R : ReadBy T L g) (pos : 0 < T ∧ ∀ X, 0 < L X)

/-- The record's count and directions at `p`, with each phase in units of `T / L X`: a full turn is then `T` long in each. -/
def axes (p : Vec (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := R.E p * diagonal (Fin.cons 1 fun X => L X / T)

include R pos

/-- Along them the field is Minkowski's matrix. -/
theorem orthonormal (p : Vec (m + 1)) : (R.axes p)ᵀ * g p * R.axes p = minkowskiMatrix (m + 1) := by
  have h := (R.interval p).interval_eq fun X => (pos.2 X).ne'
  rw [R.tick p, neg_neg, one_smul] at h
  have e : ∀ D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      Dᵀ * (R.E p)ᵀ * g p * (R.E p * D) = Dᵀ * ((R.E p)ᵀ * g p * R.E p) * D := fun D => by simp only [Matrix.mul_assoc]
  rw [axes, transpose_mul, e, h, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, RecordCone.minkowskiMatrix_eq]
  congr 1
  funext i
  refine Fin.cases (by simp) (fun X => ?_) i
  have h1 := (pos.2 X).ne'
  have h2 := pos.1.ne'
  simp only [Fin.cons_succ]
  field_simp

theorem det_ne_zero (p : Vec (m + 1)) : (R.axes p).det ≠ 0 ∧ (g p).det ≠ 0 := by
  have h := congrArg det (R.orthonormal pos p)
  have hη : (minkowskiMatrix (m + 1)).det ≠ 0 := by
    rw [minkowskiMatrix, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs <;> norm_num
  rw [det_mul, det_mul, det_transpose] at h
  rw [← h] at hη
  exact ⟨right_ne_zero_of_mul hη, right_ne_zero_of_mul (left_ne_zero_of_mul hη)⟩

theorem symmetric (p : Vec (m + 1)) : (g p).IsSymm := by
  have hE : IsUnit (R.axes p).det := isUnit_iff_ne_zero.mpr (R.det_ne_zero pos p).1
  have hEt : IsUnit (R.axes p)ᵀ.det := by rwa [det_transpose]
  have h : (R.axes p)ᵀ * (g p)ᵀ * R.axes p = (R.axes p)ᵀ * g p * R.axes p := by
    have := congrArg transpose (R.orthonormal pos p)
    rwa [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, (minkowskiMatrix_isSymm _).eq,
      ← R.orthonormal pos p] at this
  have h1 := congrArg (· * (R.axes p)⁻¹) h
  simp only [mul_nonsing_inv_cancel_right _ _ hE] at h1
  have h2 := congrArg (((R.axes p)ᵀ)⁻¹ * ·) h1
  simp only [nonsing_inv_mul_cancel_left _ _ hEt] at h2
  exact h2

/-- **The metric.** The field is symmetric and has an inverse because the record's interval does, in any record. -/
def metric : Metric (m + 1) := Metric.ofComponents g R.smooth (R.symmetric pos) fun p => (R.det_ne_zero pos p).2

/-- **The record's directions are its frame.** So it has one direction of time, which is the count, and `m` of space. -/
def frame (p : Vec (m + 1)) : PointFrame (R.metric pos) p where
  E := R.axes p
  orthonormal := R.orthonormal pos p

end ReadBy

section

variable {m : ℕ} {T : ℝ} {L : Fin m → ℝ} (pos : 0 < T ∧ ∀ X, 0 < L X)
  {g : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (smooth : ∀ a b, ContDiff ℝ ∞ fun p => g p a b)
  (E : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hE : ∀ p, (E p)ᵀ * g p * E p = minkowskiMatrix (m + 1))

/-- **Any record reads any smooth metric of that shape.** Given a frame at each point, lay a full turn of each direction out as long
as the count. -/
def ReadBy.ofFrame : ReadBy T L g :=
  have key : ∀ p, (E p * diagonal (Fin.cons 1 fun X => T / L X))ᵀ * g p * (E p * diagonal (Fin.cons 1 fun X => T / L X)) =
      diagonal (Fin.cons (-1) fun X => (T / L X) ^ 2) := fun p => by
    have e : ∀ D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, (E p * D)ᵀ * g p * (E p * D) = Dᵀ * ((E p)ᵀ * g p * E p) * D :=
      fun D => by simp only [transpose_mul, Matrix.mul_assoc]
    rw [e, hE, RecordCone.minkowskiMatrix_eq, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    refine Fin.cases (by simp) (fun X => ?_) i
    simp only [Fin.cons_succ]
    ring
  { smooth := smooth
    E := fun p => E p * diagonal (Fin.cons 1 fun X => T / L X)
    interval := fun p => by
      rw [key]
      exact .of_diagonal fun X => by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 (pos.2 X).ne')]
    tick := fun p => by rw [key, diagonal_apply_eq, Fin.cons_zero] }

/-- Its axes are that frame. -/
theorem ReadBy.axes_ofFrame (p : Vec (m + 1)) : (ReadBy.ofFrame pos smooth E hE).axes p = E p := by
  have h : (fun i => (Fin.cons 1 fun X => T / L X : Fin (m + 1) → ℝ) i *
      (Fin.cons 1 fun X => L X / T : Fin (m + 1) → ℝ) i) = 1 := by
    funext i
    refine Fin.cases (by simp) (fun X => ?_) i
    have h1 := (pos.2 X).ne'
    have h2 := pos.1.ne'
    simp only [Fin.cons_succ, Pi.one_apply]
    field_simp
  change E p * diagonal (Fin.cons 1 fun X => T / L X) * diagonal (Fin.cons 1 fun X => L X / T) = E p
  rw [Matrix.mul_assoc, diagonal_mul_diagonal, h, diagonal_one', Matrix.mul_one]

end

/-- **What `ReadBy` asks.** A record reads a field exactly when the field is a smooth metric with one direction of time and as many
of space as the record has directions. So that there is a metric is assumed. What the record gives is the number of its
directions, and which they are. -/
theorem readBy_iff {m : ℕ} {T : ℝ} {L : Fin m → ℝ} (pos : 0 < T ∧ ∀ X, 0 < L X)
    {g : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} :
    Nonempty (ReadBy T L g) ↔ (∀ a b, ContDiff ℝ ∞ fun p => g p a b) ∧
      ∀ p, ∃ E : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, Eᵀ * g p * E = minkowskiMatrix (m + 1) := by
  constructor
  · rintro ⟨R⟩
    exact ⟨R.smooth, fun p => ⟨R.axes p, R.orthonormal pos p⟩⟩
  · rintro ⟨smooth, h⟩
    choose E hE using h
    exact ⟨.ofFrame pos smooth E hE⟩

/-! ## Gravity, for any record -/

/-- **What the gravity half starts from**, for any record with the count `T` and `m` directions of extent `L`. Nothing is asked about
synchronisation. -/
structure Gravity {m : ℕ} (T : ℝ) (L : Fin m → ℝ) (pos : 0 < T ∧ ∀ X, 0 < L X) where
  /-- A smooth field that the record reads as an interval, at each point. -/
  g : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  reads : ReadBy T L g
  /-- Matter: a scalar field that obeys its wave equation. -/
  φ : Scalar (m + 1)
  U : ℝ → ℝ
  smooth : ContDiff ℝ ∞ U
  obeys : wave (reads.metric pos) φ = after (deriv U) (smooth_deriv smooth) φ
  ħ : ℝ
  ħ_pos : 0 < ħ
  /-- The strength of the boost at each point. -/
  κ : Vec (m + 1) → ℝ
  κ_pos : ∀ p, 0 < κ p
  /-- The correlations of a vacuum near a horizon, as a function of the interval. -/
  W : ℂ → ℂ
  vacuum : IsVacuum W
  /-- The bath at each point is one at whose temperature that vacuum is thermal along the boost. -/
  bath : Vec (m + 1) → ThermalBath
  thermal : ∀ p, IsThermal (fun z => W (sep 1 (κ p) z)) (ħ / (bath p).kT)
  /-- The most entropy that a view cut along a patch of horizon can have. The patch has `m - 1` directions. The limit adds over its
  parts, has no special place, and is one for all horizons. -/
  limit : Capacity (m - 1)

namespace Gravity

variable {m : ℕ} {T : ℝ} {L : Fin m → ℝ} {pos : 0 < T ∧ ∀ X, 0 < L X} (S : Gravity T L pos)

/-- The matter, with the metric and the frame that the record gives. -/
def matter : ScalarField (m + 1) where
  metric := S.reads.metric pos
  frame := S.reads.frame pos
  φ := S.φ
  U := S.U
  smooth := S.smooth
  obeys := S.obeys

/-- The spacetime that this is: the metric that the record gives, with the stress tensor of the matter. -/
abbrev spacetime : Spacetime (m + 1) := S.matter.spacetime

/-- The energy that crosses the horizon at `p` along `k`, for each unit of the patch (`energy_through`). -/
def heat (p k : Vec (m + 1)) : ℝ := S.κ p * (k ⬝ᵥ (S.spacetime.That p *ᵥ k))

theorem heat_nonneg (p : Vec (m + 1)) {k : Vec (m + 1)} (hk : IsNull k) : 0 ≤ S.heat p k := by
  rw [heat, S.matter.energy_eq p hk]
  exact mul_nonneg (S.κ_pos p).le (sq_nonneg _)

/-- The area gained there for each unit of the patch (`area_gained`), from the focusing of light by the metric's own curvature. -/
def area (p k : Vec (m + 1)) : ℝ := S.spacetime.deltaA 1 p k

/-- **From what a record reads to Einstein's equation.** The field is a metric with one direction of time and `m` of space. The
most entropy that a view cut along a horizon can have is `η` times its area. And at every null crossing the vacuum leaves the least
room under that limit, against a wave that brings the energy that crosses, **exactly when** the metric obeys Einstein's equation. -/
theorem einstein (hm : 2 ≤ m) :
    ∃ η : ℝ, 0 < η ∧ (∀ P, (S.limit.most P).toReal = η * (volume P).toReal) ∧
      ((∀ p k, IsNull k → Holds (S.bath p) (S.heat p k) (η * S.area p k)) ↔
        ∃ Λ : ℝ, ∀ a b, einsteinTensor S.spacetime.metric a b + C Λ * S.spacetime.metric.g a b =
          C (8 * Real.pi * newtonG S.ħ η) * S.spacetime.T a b) :=
  einstein_iff (by omega) S.spacetime S.ħ_pos S.κ_pos S.vacuum S.bath S.thermal S.limit

/-- **The same crossings, as exchanges.** A thermal record absorbs what crosses, with the entropy `A`, exactly when finite reversible
exchanges approach it for a patch of every size `c`. Each clears a quantum record. Its entropy tends to `c A`, and the waste to
zero. -/
theorem reversible (p : Vec (m + 1)) {k : Vec (m + 1)} (hk : IsNull k) (A : ℝ) :
    Absorbed (S.bath p) (S.heat p k) A ↔ ∀ c > 0, Approached (S.bath p) (c * S.heat p k) (c * A) := by
  have hc : ∀ c > 0, (Absorbed (S.bath p) (S.heat p k) A ↔ Approached (S.bath p) (c * S.heat p k) (c * A)) := fun c hc => by
    rw [← absorbed_iff_approached (mul_nonneg hc.le (S.heat_nonneg p hk)), absorbed_iff, absorbed_iff, mul_left_comm,
      mul_right_inj' hc.ne']
  exact ⟨fun h c h0 => (hc c h0).mp h, fun h => (hc 1 one_pos).mpr (h 1 one_pos)⟩

end Gravity

/-! ## The record -/

open DimensionalUnification.S6b Finset

variable {m : ℕ}

/-- **A synchronised record** of a job with `m` indices, so of `n^m` histories. It has one direction for each index, and it writes
every phase that its counts pass through. -/
structure SyncRecord (m : ℕ) where
  n : ℕ
  [n_ne : NeZero n]
  many : 1 < n
  /-- The extent of each direction. -/
  L : Fin m → ℕ
  [L_ne : ∀ X, NeZero (L X)]
  record : (Fin m → ZMod n) → Phase L
  ζ : Fin m → ℂ
  root : ∀ X, IsPrimitiveRoot (ζ X) (L X)
  /-- Along each direction, a registration's own count separates the phases and does not wind. -/
  sync : ∀ a ∈ univ.image record, ∀ X,
    Separates (ζ X) (L X) (univ.filter (record · = a)).card ∧ NoWinding (ζ X) (univ.filter (record · = a)).card
  r : Phase L
  written : r ∈ univ.image record
  /-- Every phase that a registration's own count passes through is written. -/
  shared : SeparationsShared (univ.image record : Set (Phase L)) (univ.filter (record · = r)).card

attribute [instance] SyncRecord.n_ne SyncRecord.L_ne

/-- The count of a registration: how many histories leave it. -/
def SyncRecord.count (R : SyncRecord m) : ℝ := (univ.filter (R.record · = R.r)).card

theorem SyncRecord.positive (R : SyncRecord m) : 0 < R.count ∧ ∀ X, 0 < (R.L X : ℝ) := by
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 R.written
  exact ⟨Nat.cast_pos.mpr (Finset.card_pos.2 ⟨x, by simp [hx]⟩), fun X => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))⟩

/-- **Everything that the chain from a record to Einstein's equation starts from.** A synchronised record with `m` directions, and what
it reads. The two halves share the record: its count, its directions and their extents. -/
structure Premises (m : ℕ) extends SyncRecord m, Gravity toSyncRecord.count (fun X => (L X : ℝ)) toSyncRecord.positive

namespace Premises

variable (S : Premises m)

/-- **From a record to Einstein's equation.** The record is synchronised and shares its separations, so it holds `n^(m²/(m+1))`
registrations. For what it reads, `Gravity.einstein` says the rest. -/
theorem einstein (hm : 2 ≤ m) :
    Real.logb S.n (univ.image S.record).card = m * m / (m + 1) ∧
      ∃ η : ℝ, 0 < η ∧ (∀ P, (S.limit.most P).toReal = η * (volume P).toReal) ∧
        ((∀ p k, IsNull k → Holds (S.bath p) (S.heat p k) (η * S.area p k)) ↔
          ∃ Λ : ℝ, ∀ a b, einsteinTensor S.spacetime.metric a b + C Λ * S.spacetime.metric.g a b =
            C (8 * Real.pi * newtonG S.ħ η) * S.spacetime.T a b) :=
  ⟨(routeB_of_sync (by omega) S.many S.record S.root S.sync S.written S.shared).1, S.toGravity.einstein hm⟩

/-- **From prime modes to Einstein's equation.** The record is that of a registration `J` whose holders are prime modes in one exact
phase: the two merge the same histories. Then there are two holders and three directions, and the record holds `n^(9/4)`
registrations. So the metric has one direction of time and three of space, and `einstein` says the rest. -/
theorem einstein_of_primes {H : Type*} [Fintype H] [DecidableEq H] (J : PrimeRegistration H (Fin m) S.n)
    (same : ∀ x y, S.record x = S.record y ↔ J.toRegistration.record x = J.toRegistration.record y) :
    Fintype.card H = 2 ∧ m = 3 ∧ Real.logb S.n (univ.image S.record).card = 9 / 4 ∧
      ∃ η : ℝ, 0 < η ∧ (∀ P, (S.limit.most P).toReal = η * (volume P).toReal) ∧
        ((∀ p k, IsNull k → Holds (S.bath p) (S.heat p k) (η * S.area p k)) ↔
          ∃ Λ : ℝ, ∀ a b, einsteinTensor S.spacetime.metric a b + C Λ * S.spacetime.metric.g a b =
            C (8 * Real.pi * newtonG S.ħ η) * S.spacetime.T a b) := by
  obtain ⟨two, three, hw⟩ := nine_fourths_of_primes J S.many S.record same S.root S.sync S.written S.shared
  exact ⟨two, three, hw, (S.einstein (by omega)).2⟩

end Premises

end

end DimensionalUnification.Together

#print axioms DimensionalUnification.Together.energy_through
#print axioms DimensionalUnification.Together.area_gained
#print axioms DimensionalUnification.Together.einstein_iff
#print axioms DimensionalUnification.Together.readBy_iff
#print axioms DimensionalUnification.Together.Gravity.einstein
#print axioms DimensionalUnification.Together.Gravity.reversible
#print axioms DimensionalUnification.Together.Premises.einstein
#print axioms DimensionalUnification.Together.Premises.einstein_of_primes
