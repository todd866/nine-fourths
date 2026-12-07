import Unification.InfiniteWhole
import Unification.Simultaneity
import Unification.Clocks
import Unification.Hinge
import Unification.Quantum.Dynamics

/-!
# Change and Intrinsic Arrow Upstream of Records (Metatime)

A completed write has an integer index. The real argument of a trajectory labels its
states before any writes are counted. The distinction matters even for an observer with
an arbitrarily large finite bandwidth.

This module separates two distinct theses upstream of measurement:
1. **Upstream change without records** (`change_without_records`,
   `unitary_change_without_records`, `silent_change_on_arc`): continuous change occurs
   between completed records. However, unitary evolution is **time-symmetric**
   (`unitary_change_time_symmetric`: reversing `t ↦ -t` produces the unitary orbit of `-H`),
   so unitary evolution alone gives upstream *change*, not an upstream *arrow of time*.
2. **Intrinsic forward arrow of the whole** (`ForwardWhole`, `InjectiveWhole`,
   `InjectiveWhole.HasIntrinsicForwardArrow`, `non_surjective_injective_whole_arrow_and_export`):
   a forward-only injective, non-surjective evolution `T : Omega → Omega` carries an
   intrinsic forward arrow (points outside `Set.range T` have no backward preimage under any
   positive iterate `T^[t]`, so no backward inverse exists) and preserves all whole-state
   distinctions (`Function.Injective (T^[t])`). A separate lemma says an arbitrary injective
   `F : Omega × M → Omega × M` exports merged memories into its whole component. That `F` is
   not `T`, and it is not the cut update. The extension tied to a cut's `C.u` is
   `TimeFromReversibleWhole.cutExportExtension`. `growingHistoryWhole` exhibits a concrete
   growing-history witness on `List Bool × (ℕ → Bool)`.

The local obstruction concerns continuous paths in a metric state space. A discontinuous
history can jump exactly when its counter ticks. The continuum measurement bound concerns
separated-product descriptions of a law, and the relativistic obstruction concerns clocks
required to work in every inertial frame. Neither of these two bounds by itself asserts
that a particular trajectory changes.
-/

namespace Unification.Metatime

open Set MeasureTheory Matrix
open scoped Matrix.Norms.Elementwise
open CodeShadow (SliceTriple HasTriangleContent)
open InfiniteWhole (BoundedRateChannel)

/-- A registrar accumulates work in units of one completed record. Its own elapsed
time bounds that work. This is the cumulative version of the finite-bandwidth model in
`CodeTiming.CodeLayer`. It allows partial progress between integer writes. -/
structure RegisteredClock where
  /-- Cumulative work since initialisation, measured in records. -/
  work : ℝ → ℝ
  work_nonneg : ∀ t, 0 ≤ work t
  work_mono : Monotone work
  /-- Elapsed time of this observer's channel. -/
  ownTime : ℝ → ℝ
  time_mono : Monotone ownTime
  channel : BoundedRateChannel
  /-- Finite service rate in the observer's time, as in `InfiniteWhole.BoundedRateChannel`. -/
  rate_bound : ∀ s t, s ≤ t → work t - work s ≤ channel.rate * (ownTime t - ownTime s)

/-- The completed writes are numbered 1 through the integer part of cumulative work.
Write number `n` occurs in `(s,t]` precisely when `count s < n ∧ n ≤ count t`. -/
noncomputable def RegisteredClock.count (C : RegisteredClock) (t : ℝ) : ℕ := ⌊C.work t⌋₊

/-- A completed record is never unwritten. -/
theorem RegisteredClock.count_mono (C : RegisteredClock) : Monotone C.count :=
  Nat.floor_mono.comp C.work_mono

/-- From an empty accumulator, even the completed integer writes obey the real-valued
bandwidth budget over the observer's actual elapsed time. -/
theorem RegisteredClock.count_from_reset (C : RegisteredClock) {s t : ℝ} (hst : s ≤ t)
    (hreset : C.work s = 0) : (C.count t : ℝ) ≤ C.channel.rate * (C.ownTime t - C.ownTime s) := by
  have h := C.rate_bound s t hst
  rw [hreset, sub_zero] at h
  exact (Nat.floor_le (C.work_nonneg t)).trans h

/-- Record indices written between two observations. -/
noncomputable def RegisteredClock.writes (C : RegisteredClock) (s t : ℝ) : Finset ℕ :=
  Finset.Ioc (C.count s) (C.count t)

/-- Counting the distinct events recovers the counter increment. In a unit window,
rounding the bandwidth up accounts for a partially written record at the start. -/
theorem RegisteredClock.writes_in_unit (C : RegisteredClock) {s t : ℝ} (hst : s ≤ t)
    (hunit : C.ownTime t - C.ownTime s ≤ 1) :
    C.count s + (C.writes s t).card = C.count t ∧ (C.writes s t).card ≤ ⌈C.channel.rate⌉₊ := by
  have hr := (C.rate_bound s t hst).trans (mul_le_mul_of_nonneg_left hunit C.channel.rate_pos.le)
  rw [mul_one] at hr
  have hwork : C.work t ≤ C.work s + (⌈C.channel.rate⌉₊ : ℕ) :=
    (sub_le_iff_le_add'.mp hr).trans (add_le_add_right (Nat.le_ceil _) _)
  have hc := Nat.floor_mono hwork
  rw [Nat.floor_add_natCast (C.work_nonneg s)] at hc
  change C.count t ≤ C.count s + ⌈C.channel.rate⌉₊ at hc
  have hm := C.count_mono hst
  simp only [writes, Nat.card_Ioc]
  omega

/-- A complete parameter assigns a real label from which the trajectory state can be read. -/
def Complete {X : Type*} (x : ℝ → X) (p : ℝ → ℝ) : Prop :=
  ∃ stateAt : ℝ → X, ∀ t, stateAt (p t) = x t

/-- A registered parameter reads only the number of writes completed so far. -/
def Registered (C : RegisteredClock) (p : ℝ → ℝ) : Prop :=
  ∃ read : ℕ → ℝ, ∀ t, read (C.count t) = p t

/-- The endpoints differ and the state differs from its initial value on a set of
positive Lebesgue measure inside the record-free interval. Monotonicity makes equal endpoint counts sufficient. -/
def SilentChange {X : Type*} [MetricSpace X] (x : ℝ → X) (C : RegisteredClock) : Prop :=
  ∃ s t : ℝ, s < t ∧ 0 < volume {u ∈ Ioo s t | x u ≠ x s} ∧
    C.count s = C.count t ∧ 0 < dist (x s) (x t)

/-- With distinct endpoints, continuity at the final endpoint gives an interval of
positive length throughout which the state differs from its initial value. -/
theorem positive_measure_of_displacement {X : Type*} [MetricSpace X] {x : ℝ → X}
    {s t : ℝ} (hst : s < t) (hx : ContinuousWithinAt x (Icc s t) t) (hne : x s ≠ x t) :
    0 < volume {u ∈ Ioo s t | x u ≠ x s} := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hx _ (dist_pos.mpr hne)
  have hleft : max s (t - δ) < t := max_lt hst (sub_lt_self _ hδ)
  have hvol : 0 < volume (Ioo (max s (t - δ)) t) := by
    simpa [Real.volume_Ioo] using sub_pos.mpr hleft
  refine hvol.trans_le (measure_mono ?_)
  intro u hu
  have hsu := (le_max_left s (t - δ)).trans_lt hu.1
  have hδu := (le_max_right s (t - δ)).trans_lt hu.1
  refine ⟨⟨hsu, hu.2⟩, fun he => ?_⟩
  have hd : dist u t < δ := by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.2)]; linarith
  have h := hclose ⟨hsu.le, hu.2.le⟩ hd
  simp [he] at h

/-- The counter used by structural synchronisation. Its only possible record is empty. -/
def syncClock : RegisteredClock where
  work := fun _ => ((∅ : Finset Unit).card : ℝ)
  work_nonneg := fun _ => Nat.cast_nonneg _
  work_mono := monotone_const
  ownTime := id
  time_mono := monotone_id
  channel := ⟨1, zero_lt_one⟩
  rate_bound := by intro s t h; simpa using h

/-- Scalar transport on the row leg couples isomorphic slice triples at each time. -/
noncomputable def rescaleSync {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : SliceTriple ι ℝ) (t : ℝ) : InfiniteWhole.BaseSliceSync W (Real.exp t • W) where
  A := 1
  hA01 := by simp
  hA02 := by simp
  P := Matrix.GeneralLinearGroup.scalar ι (Units.mk0 _ (Real.exp_pos t).ne')
  Q := 1
  map_slices := by
    intro i
    simp [InfiniteWhole.mixSlices_one, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]

/-- M1. Starting at any triangle-bearing law, positive scalar transport gives a continuous
injective history of synchronised laws. The empty synchronisation record stays fixed. -/
theorem change_without_records {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : SliceTriple ι ℝ} (hW : HasTriangleContent W) :
    ∃ x : ℝ → SliceTriple ι ℝ, x 0 = W ∧ Continuous x ∧ Function.Injective x ∧
      (∀ t, Nonempty (InfiniteWhole.BaseSliceSync W (x t)) ∧ HasTriangleContent (x t)) ∧
      SilentChange x syncClock := by
  have hne : W ≠ 0 := by
    rintro rfl
    exact hW (by simp [CodeShadow.triangleObstruction, Whole.separatingTest])
  have hinj : Function.Injective (fun t => Real.exp t • W) :=
    (smul_left_injective ℝ hne).comp Real.exp_injective
  refine ⟨_, by simp, Real.continuous_exp.smul continuous_const, hinj, fun t => ?_, ?_⟩
  · exact ⟨⟨rescaleSync W t⟩, (CodeShadow.hasTriangleContent_smul_iff (Real.exp_pos t).ne' W).2 hW⟩
  · exact ⟨0, 1, zero_lt_one, positive_measure_of_displacement zero_lt_one
      ((Real.continuous_exp.smul continuous_const).continuousAt.continuousWithinAt)
      (hinj.ne zero_ne_one), rfl, dist_pos.mpr (hinj.ne zero_ne_one)⟩

open scoped Matrix.Norms.Elementwise in
/-- A second M1 witness uses an actual unitary orbit. For a Hermitian Hamiltonian with
nonzero initial commutator, the von Neumann derivative at zero forbids a constant state
history, even with the observer disconnected. Units are chosen so that ℏ = 1.

**Scope note (change, not arrow):** this theorem establishes upstream *change* without
records, not an upstream *arrow of time*, because the unitary orbit is time-symmetric
(`unitary_change_time_symmetric`). For an intrinsic upstream arrow of time, see
`InjectiveWhole.HasIntrinsicForwardArrow` and `non_surjective_injective_whole_arrow_and_export`
(discrete injective non-surjective whole with export) and `metatime_arrow_witness` (continuous
forward-only semigroup with `SilentChange`) below. -/
theorem unitary_change_without_records {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hc : H * ρ ≠ ρ * H) :
    let U := Quantum.propagator H 1
    SilentChange (fun t => U t * ρ * (U t)ᴴ) syncClock := by
  let U := Quantum.propagator H 1
  let x := fun t => U t * ρ * (U t)ᴴ
  have hx0 : x 0 = ρ := by simp [x, U, Quantum.propagator]
  have hd := Quantum.unitary_orbit_deriv hH ρ 1 0
  change HasDerivAt x ((-Complex.I / (1 : ℂ)) • (H * x 0 - x 0 * H)) 0 at hd
  have hm : ∃ t, x t ≠ x 0 := by
    by_contra! h
    have flat : HasDerivAt x 0 0 := by
      rw [show x = fun _ => ρ from funext (fun t => (h t).trans hx0)]
      exact hasDerivAt_const _ _
    have hz := hd.unique flat
    rw [hx0, div_one, smul_eq_zero] at hz
    exact hz.elim (neg_ne_zero.mpr Complex.I_ne_zero) (sub_ne_zero.mpr hc)
  obtain ⟨t, ht⟩ := hm
  have ht0 : t ≠ 0 := fun h => ht (congrArg x h)
  have hx (u : ℝ) : ContinuousAt x u := (Quantum.unitary_orbit_deriv hH ρ 1 u).continuousAt
  rcases lt_or_gt_of_ne ht0 with h | h
  · exact ⟨t, 0, h, positive_measure_of_displacement h (hx 0).continuousWithinAt ht, rfl,
      dist_pos.mpr ht⟩
  · exact ⟨0, t, h, positive_measure_of_displacement h (hx t).continuousWithinAt ht.symm, rfl,
      dist_pos.mpr ht.symm⟩

/-- **Time-symmetry of `unitary_change_without_records`:**
Reversing `t ↦ -t` turns the unitary orbit generated by `H` into the unitary orbit generated
by `-H` (still Hermitian, with `(-H) * ρ ≠ ρ * (-H)`), which equally exhibits `SilentChange`
against `syncClock`. Thus unitary orbits prove upstream change without records, not an
intrinsic arrow of time. -/
theorem unitary_change_time_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hc : H * ρ ≠ ρ * H) :
    (-H).IsHermitian ∧ (-H) * ρ ≠ ρ * (-H) ∧
    (∀ t : ℝ, Quantum.propagator (-H) 1 t = Quantum.propagator H 1 (-t)) ∧
    SilentChange
      (fun t => Quantum.propagator H 1 (-t) * ρ * (Quantum.propagator H 1 (-t))ᴴ)
      syncClock := by
  have hNegH : (-H).IsHermitian := by
    change (-H)ᴴ = -H
    rw [Matrix.conjTranspose_neg, hH.eq]
  have hNegC : (-H) * ρ ≠ ρ * (-H) := by
    intro h
    apply hc
    have h' : -(H * ρ) = -(ρ * H) := by simpa [neg_mul, mul_neg] using h
    exact neg_injective h'
  have hProp : ∀ t : ℝ, Quantum.propagator (-H) 1 t = Quantum.propagator H 1 (-t) := by
    intro t
    simp [Quantum.propagator, Quantum.hamiltonianGenerator, smul_neg, neg_smul]
  have hSil := unitary_change_without_records hNegH hNegC
  refine ⟨hNegH, hNegC, hProp, ?_⟩
  simpa only [hProp] using hSil

/-! ### Forward-Only & Non-Surjective Injective Wholes (Intrinsic Upstream Arrow) -/

/-- A forward-only whole: an arbitrary state type `Omega` equipped with a forward evolution
map `T : Omega → Omega`, assuming neither injectivity nor surjectivity. -/
structure ForwardWhole (Omega : Type*) where
  /-- Forward one-step evolution on the whole. -/
  T : Omega → Omega

/-- An injective whole: a forward-only evolution `T : Omega → Omega` that loses no whole-state
distinctions (`Function.Injective T`), without requiring surjectivity (invertibility).

When `T` is non-surjective (`HasIntrinsicForwardArrow`), the whole carries an intrinsic
forward arrow of time (metatime: change upstream of measurement) while still preserving
every distinction and exporting every erased cut distinction into `Omega`. -/
structure InjectiveWhole (Omega : Type*) extends ForwardWhole Omega where
  /-- Forward evolution preserves all distinctions in the whole. -/
  injective : Function.Injective T

/-- Intrinsic forward arrow of an `InjectiveWhole`: evolution `T` is non-surjective, so
there exist whole states outside `Set.range T` that have no backward step under `T`. -/
def InjectiveWhole.HasIntrinsicForwardArrow {Omega : Type*} (W : InjectiveWhole Omega) : Prop :=
  ¬ Function.Surjective W.T

/-- Every iterate `W.T^[t]` of an `InjectiveWhole` is injective. -/
theorem InjectiveWhole.iterate_injective {Omega : Type*} (W : InjectiveWhole Omega) (t : ℕ) :
    Function.Injective (W.T^[t]) :=
  W.injective.iterate t

/-- Under a globally **injective** joint evolution `F : Omega × M → Omega × M` (surjectivity
not required), merging two distinct cut-memory states `m₁ ≠ m₂` forces the unread whole
component to distinguish their images. -/
theorem erased_goes_to_whole_of_injective {Omega M : Type*}
    {F : Omega × M → Omega × M} (hF : Function.Injective F)
    {w₁ w₂ : Omega} {m₁ m₂ : M}
    (hm : m₁ ≠ m₂)
    (hMerge : (F (w₁, m₁)).2 = (F (w₂, m₂)).2) :
    (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1 := by
  intro hWhole
  have hPair : (w₁, m₁) = (w₂, m₂) := hF (Prod.ext hWhole hMerge)
  exact hm (congrArg Prod.snd hPair)

/-- For any globally injective `F : Omega × M → Omega × M`, fixed whole state `w`, and target
cut memory `m'`, the entire fiber of memory states merged into `m'` injects into `Omega`. -/
theorem erased_fiber_injects_into_whole_of_injective {Omega M : Type*}
    {F : Omega × M → Omega × M} (hF : Function.Injective F)
    (w : Omega) (m' : M) :
    Function.Injective (fun m : {m : M // (F (w, m)).2 = m'} => (F (w, m.1)).1) := by
  intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hEq
  by_contra hne
  have hmNe : m₁ ≠ m₂ := fun h => hne (Subtype.ext h)
  exact erased_goes_to_whole_of_injective hF hmNe (hm₁.trans hm₂.symm) hEq

/-- **Metatime arrow, and a separate export lemma
(`non_surjective_injective_whole_arrow_and_export`):**
A non-surjective injective whole `W : InjectiveWhole Omega` (`W.HasIntrinsicForwardArrow`)
has the following properties. Items 1–2 are about `W.T`. Item 3 is about an independently
supplied injective `F`, not about `W.T` and not about a cut update.
1. **Intrinsic forward arrow (no backward step outside `Set.range W.T`):** there exists
   `w₀ : Omega` with no preimage under `W.T` and indeed no preimage under `W.T^[t]` for any
   `t ≥ 1`; consequently `W.T^[t]` has no right inverse (no backward step map on `Omega`).
2. **No loss of distinctions in the whole:** every forward iterate `W.T^[t]` is injective.
3. **Export for an arbitrary injective joint map:** for any memory type `M` and any globally
   injective (possibly non-surjective) `F : Omega × M → Omega × M`, merging `m₁ ≠ m₂`
   distinguishes `(F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1`, and every merged memory fiber injects
   into `Omega`. An extension whose memory projection is a cut update `C.u` and whose whole
   component is `W.T` is `TimeFromReversibleWhole.cutExportExtension`. -/
theorem non_surjective_injective_whole_arrow_and_export {Omega : Type*}
    (W : InjectiveWhole Omega) (hArrow : W.HasIntrinsicForwardArrow) :
    (∃ w₀ : Omega,
      (∀ w : Omega, W.T w ≠ w₀) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ w : Omega, W.T^[t] w ≠ w₀)) ∧
    (∀ t : ℕ, 1 ≤ t → ¬ ∃ inv : Omega → Omega, Function.RightInverse inv (W.T^[t])) ∧
    (∀ t : ℕ, Function.Injective (W.T^[t])) ∧
    (∀ (M : Type*) (F : Omega × M → Omega × M), Function.Injective F →
      (∀ {w₁ w₂ : Omega} {m₁ m₂ : M},
        m₁ ≠ m₂ → (F (w₁, m₁)).2 = (F (w₂, m₂)).2 →
        (F (w₁, m₁)).1 ≠ (F (w₂, m₂)).1) ∧
      (∀ (w : Omega) (m' : M),
        Function.Injective (fun m : {m : M // (F (w, m)).2 = m'} => (F (w, m.1)).1))) := by
  have hEx : ∃ w₀ : Omega, ∀ w : Omega, W.T w ≠ w₀ := by
    by_contra hAll
    push Not at hAll
    exact hArrow hAll
  obtain ⟨w₀, hw₀⟩ := hEx
  have hIter : ∀ t : ℕ, 1 ≤ t → ∀ w : Omega, W.T^[t] w ≠ w₀ := by
    intro t ht w hEq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Function.iterate_succ_apply'] at hEq
    exact hw₀ (W.T^[k] w) hEq
  refine ⟨⟨w₀, hw₀, hIter⟩, ?_, W.iterate_injective, fun M F hF =>
    ⟨fun hm hMerge => erased_goes_to_whole_of_injective hF hm hMerge,
     fun w m' => erased_fiber_injects_into_whole_of_injective hF w m'⟩⟩
  rintro t ht ⟨inv, hinv⟩
  exact hIter t ht (inv w₀) (hinv w₀)

/-- Concrete growing-history metatime whole on `List Bool × (ℕ → Bool)`: each step appends the
head of the future stream onto the growing past history and shifts the future stream forward.
`T` is injective (zero loss) and non-surjective (empty past `[]` has no preimage). -/
def growingHistoryWhole : InjectiveWhole (List Bool × (ℕ → Bool)) where
  T p := (p.2 0 :: p.1, fun k => p.2 (k + 1))
  injective := by
    rintro ⟨h₁, f₁⟩ ⟨h₂, f₂⟩ heq
    simp only [Prod.mk.injEq, List.cons.injEq] at heq
    rcases heq with ⟨⟨hf0, hh⟩, hfsucc⟩
    refine Prod.ext hh (funext fun k => ?_)
    cases k with
    | zero => exact hf0
    | succ k => exact congrFun hfsucc k

/-- `growingHistoryWhole` carries an intrinsic forward arrow (the empty past `([], _)` lies
outside `Set.range growingHistoryWhole.T`). -/
theorem growingHistoryWhole_hasIntrinsicForwardArrow :
    growingHistoryWhole.HasIntrinsicForwardArrow := by
  intro hSurj
  obtain ⟨⟨h, f⟩, heq⟩ := hSurj ([], fun _ => false)
  have hnil : f 0 :: h = [] := congrArg Prod.fst heq
  exact List.cons_ne_nil _ _ hnil

/-- Concrete non-surjective injective joint evolution on `growingHistoryWhole × Bool` that
overwrites the 1-bit cut memory with the incoming bit `future 0` while exporting the erased
old memory bit `m` into the growing past history of the whole. -/
def growingHistoryExportStep :
    (List Bool × (ℕ → Bool)) × Bool → (List Bool × (ℕ → Bool)) × Bool
  | ((hist, future), m) => ((m :: future 0 :: hist, fun k => future (k + 1)), future 0)

theorem growingHistoryExportStep_injective : Function.Injective growingHistoryExportStep := by
  rintro ⟨⟨h₁, f₁⟩, m₁⟩ ⟨⟨h₂, f₂⟩, m₂⟩ heq
  simp only [growingHistoryExportStep, Prod.mk.injEq, List.cons.injEq] at heq
  rcases heq with ⟨⟨⟨hm, hf0, hh⟩, hfsucc⟩, _⟩
  refine Prod.ext (Prod.ext hh (funext fun k => ?_)) hm
  cases k with
  | zero => exact hf0
  | succ k => exact congrFun hfsucc k

/-- Concrete witness of a non-surjective injective whole with an intrinsic forward arrow and
an explicit non-surjective injective joint step that overwrites a 1-bit cut memory while
exporting the erased bit into the growing whole. -/
theorem growingHistoryWhole_arrow_and_export_witness :
    growingHistoryWhole.HasIntrinsicForwardArrow ∧
    Function.Injective growingHistoryExportStep ∧
    ¬ Function.Surjective growingHistoryExportStep ∧
    ∀ (hist : List Bool) (future : ℕ → Bool),
      (growingHistoryExportStep ((hist, future), false)).2 =
        (growingHistoryExportStep ((hist, future), true)).2 ∧
      (growingHistoryExportStep ((hist, future), false)).1 ≠
        (growingHistoryExportStep ((hist, future), true)).1 := by
  refine ⟨growingHistoryWhole_hasIntrinsicForwardArrow, growingHistoryExportStep_injective, ?_,
    fun hist future => ⟨rfl, ?_⟩⟩
  · intro hSurj
    obtain ⟨⟨⟨h, f⟩, m⟩, heq⟩ := hSurj (([], fun _ => false), false)
    have hnil : m :: f 0 :: h = [] := congrArg (fun x => x.1.1) heq
    exact List.cons_ne_nil _ _ hnil
  · intro heq
    exact Bool.false_ne_true (by simpa [growingHistoryExportStep] using congrArg Prod.fst heq)

/-- On any continuous arc with different endpoints some positive displacement falls between
writes, even if the observer is active. Distances from the first endpoint cover a real
interval, whereas only finitely many counter values occur before the second endpoint. -/
theorem silent_change_on_arc {X : Type*} [MetricSpace X] {x : ℝ → X}
    (C : RegisteredClock) {a b : ℝ} (hab : a < b) (hx : ContinuousOn x (Icc a b))
    (hne : x a ≠ x b) :
    ∃ s ∈ Icc a b, ∃ t ∈ Icc a b, s < t ∧ C.count s = C.count t ∧ x s ≠ x t := by
  classical
  by_contra! h
  let I := Icc a b
  let sample (n : ℕ) := if hn : ∃ t ∈ I, C.count t = n then hn.choose else a
  have same {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (he : C.count s = C.count t) :
      x s = x t := by
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact h s hs t ht hlt he
    · rfl
    · exact (h t ht s hs hgt he.symm).symm
  have sampled (t : ℝ) (ht : t ∈ I) : x (sample (C.count t)) = x t := by
    have hn : ∃ s ∈ I, C.count s = C.count t := ⟨t, ht, rfl⟩
    simpa only [sample, dite_eq_left hn] using same hn.choose_spec.1 ht hn.choose_spec.2
  let d (t : ℝ) := dist (x a) (x t)
  have hd : ContinuousOn d I := (continuous_const.dist continuous_id).comp_continuousOn hx
  have cover := intermediate_value_Icc hab.le hd
  have finiteDistances := (Set.finite_le_nat (C.count b)).image (fun n => d (sample n))
  apply (Icc_infinite (show d a < d b by simpa [d] using dist_pos.mpr hne))
  apply finiteDistances.subset
  intro r hr
  obtain ⟨t, ht, rfl⟩ := cover hr
  exact ⟨C.count t, C.count_mono ht.2, congrArg (dist (x a)) (sampled t ht)⟩

/-- Any change hidden in a single count fibre defeats every count-based decoder. Each
monotone calibration is itself monotone, many-to-one, and flat on every write-free interval. -/
theorem parameters_of_silent_change {X : Type*} [MetricSpace X] {x : ℝ → X}
    {C : RegisteredClock} (h : SilentChange x C) :
    (∃ p : ℝ → ℝ, StrictMono p ∧ Complete x p) ∧
    (∀ p, Complete x p → ¬ Registered C p) ∧
    (∀ read : ℕ → ℝ, Monotone read →
      Monotone (read ∘ C.count) ∧ ¬ Function.Injective (read ∘ C.count) ∧
      ∀ a b, C.count a = C.count b → ∀ t ∈ Icc a b, read (C.count t) = read (C.count a)) := by
  obtain ⟨s, t, hst, _, hc, hd⟩ := h
  refine ⟨⟨id, strictMono_id, x, fun _ => rfl⟩, ?_, ?_⟩
  · rintro p ⟨stateAt, hp⟩ ⟨read, hr⟩
    exact (dist_pos.mp hd) (by rw [← hp s, ← hp t, ← hr s, ← hr t, hc])
  · intro read hr
    refine ⟨hr.comp C.count_mono, fun hi => hst.ne (hi (congrArg read hc)), ?_⟩
    intro a b he u hu
    exact congrArg read (le_antisymm ((C.count_mono hu.2).trans he.ge) (C.count_mono hu.1))

/-- M2 concerns exact separated-product records of the continuum law and a time budget
uniform in Fourier resolution. A fixed finite truncation may fit within its own budget. -/
def ContinuumObstruction (ch : BoundedRateChannel) : Prop :=
  (¬ ∃ (cells : ℕ) (dt : ℝ), (cells : ℝ) ≤ ch.rate * dt ∧
    InfiniteWhole.HasBorderRankLe cells InfiniteWhole.fullSymTriadLaw) ∧
  ∀ budget : ℝ, ∃ T : Triads.Truncation, ¬ ∃ (cells : ℕ) (dt : ℝ),
    dt ≤ budget ∧ (cells : ℝ) ≤ ch.rate * dt ∧
      InfiniteWhole.HasBorderRankLe cells (InfiniteWhole.truncSymTriadLaw T)

/-- M2. For each deadline, a finite truncation already exceeds it. -/
theorem change_beyond_every_record (ch : BoundedRateChannel) : ContinuumObstruction ch := by
  refine ⟨fun ⟨n, _, _, hn⟩ => InfiniteWhole.fullSymTriadLaw_no_finite_borderRank n hn, fun budget => ?_⟩
  obtain ⟨T, hT⟩ := InfiniteWhole.continuum_measurement_time_unbounded ch budget
  exact ⟨T, fun ⟨n, dt, ht, hr, hn⟩ => (hT n dt hn hr).not_ge ht⟩

/-- Conditions excluded across frames and across parts. The first clause quantifies over
all event counters and calibrations. The second describes exactly the invariant readouts on
nonzero pair data and excludes decoding an off-diagonal entry from any such readout. -/
def GlobalObstruction (ι : Type*) [Fintype ι] : Prop :=
  (∀ (count : Simultaneity.Event → ℕ) (read : ℕ → ℝ),
    (∀ v e, read (count (Simultaneity.boost v e)) = read (count e)) →
    ¬ ∀ x t u : ℝ, t < u → read (count (t, x)) < read (count (u, x))) ∧
  ∀ F : Clocks.NonzeroPairData ι ℝ → ℝ, Clocks.ShiftInvariant F →
    (∃ g : ((m : ℕ) → (Fin (m + 1) → ι) → ℝ) → ℝ,
      ∀ X, F X = g (fun _ c => Clocks.cycleProd X.val c)) ∧
    ∀ i j : ι, i ≠ j → ¬ Function.Injective F ∧
      ¬ ∃ decode : ℝ → ℝ, ∀ X, decode (F X) = X.val i j

/-- M3. A calibration valid in every boosted frame cannot order events at every fixed
position. Across parts, loop records cannot supply the missing individual entries. -/
theorem no_global_registered_time (ι : Type*) [Fintype ι] : GlobalObstruction ι := by
  classical
  refine ⟨fun count read hi ho => Simultaneity.no_central_clock.false ⟨read ∘ count, hi, ho⟩, ?_⟩
  intro F hF
  refine ⟨(Clocks.shiftInvariant_iff_factors_through_cycles F).mp hF, ?_⟩
  intro i j hij
  have missing : ¬ ∃ decode : ℝ → ℝ, ∀ X, decode (F X) = X.val i j := by
    rintro ⟨decode, hd⟩
    apply Clocks.entry_not_shiftInvariant (K := ℝ) hij
    intro u X
    exact (hd _).symm.trans ((congrArg decode (hF u X)).trans (hd X))
  refine ⟨fun hi => missing ?_, missing⟩
  let _ : Nonempty (Clocks.NonzeroPairData ι ℝ) := ⟨Clocks.onePairData ι ℝ⟩
  exact ⟨fun r => (Function.invFun F r).val i j, fun X =>
    congrArg (fun Y : Clocks.NonzeroPairData ι ℝ => Y.val i j) (Function.leftInverse_invFun hi X)⟩

/-- Consequences for one whole, its history, its observer and the observer's finite-rate
channel. The continuum and frame claims retain their own physical domains.

**Scope note:** this structure bundles independent components (`W` for
triangle synchronisation, `x` for continuous silent change, `C`, continuum, and global clock)
without requiring `x` to be a trajectory of `W` or `flow` (likewise in
`metatime_from_triangle_and_record` and `metatime_from_nine_fourths`). `synchronisation` and
`silent` establish upstream *change* without records, while an upstream *arrow of time* is
captured separately by `InjectiveWhole.HasIntrinsicForwardArrow`,
`non_surjective_injective_whole_arrow_and_export`, and `metatime_arrow_witness`. -/
structure MetatimeDescription {ι : Type*} [Fintype ι] {X : Type*} [MetricSpace X]
    (W : SliceTriple ι ℝ) (x : ℝ → X) (C : RegisteredClock)
    [DecidableEq ι] : Prop where
  synchronisation : ∃ y : ℝ → SliceTriple ι ℝ, y 0 = W ∧ Continuous y ∧ Function.Injective y ∧
    (∀ t, Nonempty (InfiniteWhole.BaseSliceSync W (y t)) ∧ HasTriangleContent (y t)) ∧
    SilentChange y syncClock
  silent : SilentChange x C
  parameter : ∃ p : ℝ → ℝ, StrictMono p ∧ Complete x p
  necessary : ∀ p, Complete x p → ¬ Registered C p
  projection : ∀ read : ℕ → ℝ, Monotone read →
    Monotone (read ∘ C.count) ∧ ¬ Function.Injective (read ∘ C.count) ∧
    ∀ a b, C.count a = C.count b → ∀ t ∈ Icc a b, read (C.count t) = read (C.count a)
  continuum : ContinuumObstruction C.channel
  globalClock : GlobalObstruction ι

/-- M4. Given triangle content and a continuous state arc with positive displacement,
derive the local loss of state information, exhibit an ordered complete parameter, and
exclude the continuum and global clock alternatives by M2 and M3. -/
theorem metatime_necessary {ι X : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace X]
    {W : SliceTriple ι ℝ} (hW : HasTriangleContent W) (x : ℝ → X)
    (C : RegisteredClock) {a b : ℝ}
    (hab : a < b) (hx : ContinuousOn x (Icc a b)) (hne : x a ≠ x b) :
    MetatimeDescription W x C := by
  obtain ⟨s, hsab, t, htab, hst, hc, hne'⟩ := silent_change_on_arc C hab hx hne
  have hs : SilentChange x C :=
    ⟨s, t, hst, positive_measure_of_displacement hst
      ((hx t htab).mono (Icc_subset_Icc hsab.1 htab.2)) hne', hc, dist_pos.mpr hne'⟩
  obtain ⟨hp, hn, hr⟩ := parameters_of_silent_change hs
  exact ⟨change_without_records hW, hs, hp, hn, hr, change_beyond_every_record C.channel,
    no_global_registered_time ι⟩

/-- M5. Starting with an empty accumulator, a completed record requires at least one
threshold of accumulated change and positive change somewhere. Below threshold, the
integer clock stays at zero even if the underlying trajectory moves. -/
theorem experience_and_threshold (L : CodeTiming.CodeLayer) {v : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : IntervalIntegrable v volume a b) (hn : ∀ t ∈ Icc a b, 0 ≤ v t) :
    (0 < L.recordsWritten v a b → L.threshold ≤ CodeTiming.CodeLayer.accumulatedChange v a b ∧
      ∃ t ∈ Icc a b, CodeTiming.SuppliesChange v t) ∧
    (CodeTiming.CodeLayer.accumulatedChange v a b < L.threshold → L.recordsWritten v a b = 0) := by
  have enough (h : 1 ≤ L.recordsWritten v a b) := ((Nat.one_le_floor_iff _).mp h :
    1 ≤ L.registeredTime v a b).trans (L.registeredTime_le_accumulatedChange_div hab hv hn)
  have threshold (h : 1 ≤ L.recordsWritten v a b) :
      L.threshold ≤ CodeTiming.CodeLayer.accumulatedChange v a b := by
    simpa using (le_div_iff₀ L.threshold_pos).mp (enough h)
  exact ⟨fun h => ⟨threshold h, CodeTiming.exists_conscious_of_recordsWritten_pos L hab hn h⟩,
    fun h => Nat.eq_zero_of_not_pos (fun hp => h.not_ge (threshold hp))⟩

/-- A continuously active code layer can accumulate fractional registered time before
writing its first integer record. The unit-speed history is conscious throughout this
positive-length interval and its state differs at every pair of distinct times. -/
theorem subthreshold_experience (L : CodeTiming.CodeLayer) :
    ∃ b : ℝ, 0 < b ∧
      (∀ t ∈ Icc 0 b, CodeTiming.HasMetricSpeed (fun s : ℝ => s) 1 t ∧
        CodeTiming.SuppliesChange (fun _ : ℝ => 1) t ∧ L.recordsWritten (fun _ => 1) 0 t = 0) ∧
      0 < L.registeredTime (fun _ => 1) 0 b := by
  let b := L.threshold / 2
  have hb : 0 < b := half_pos L.threshold_pos
  refine ⟨b, hb, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, zero_lt_one, ?_⟩
    · unfold CodeTiming.HasMetricSpeed
      apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : h ≠ 0 := hh
      simp [abs_ne_zero.mpr hh']
    · apply (experience_and_threshold L ht.1 intervalIntegrable_const (fun _ _ => zero_le_one)).2
      simp only [CodeTiming.CodeLayer.accumulatedChange, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one]
      exact ht.2.trans_lt (half_lt_self L.threshold_pos)
  · simpa [CodeTiming.CodeLayer.registeredTime, intervalIntegral.integral_const, smul_eq_mul]
      using mul_pos hb ((L.registeredRate_pos_iff 1).mpr zero_lt_one)

/-- A finite separating witness gives the metatime description, and the K41
record gives the write-time bound in the same clock. -/
theorem metatime_from_triangle_and_record {Cell X ι : Type*} [MetricSpace X]
    [Fintype ι] [DecidableEq ι] {W : CodeShadow.SliceTriple ι ℝ}
    (hW : CodeShadow.HasTriangleContent W)
    (scaling : Turbulence.KolmogorovScaling) (record : Registration.Record Cell)
    (hRecord : scaling.recordCells ≤ (record.card : ℝ))
    (x : ℝ → X) (C : RegisteredClock)
    {a b : ℝ} (hab : a < b) (hx : ContinuousOn x (Icc a b)) (hne : x a ≠ x b) :
    MetatimeDescription W x C ∧
    ∀ s t : ℝ, s ≤ t → C.work s = 0 → record.card ≤ C.count t →
      scaling.Re ^ ((9 : ℝ) / 4) / C.channel.rate ≤ C.ownTime t - C.ownTime s := by
  refine ⟨metatime_necessary hW x C hab hx hne, fun s t hst hreset hcells => ?_⟩
  exact (div_le_iff₀' C.channel.rate_pos).mpr
    (((Hinge.record_card_ge_re_nine_fourths scaling record hRecord).trans
      (Nat.cast_le.mpr hcells)).trans (C.count_from_reset hst hreset))

/-- H1 and Kolmogorov's 1941 cell bound yield a write-time lower bound of Re^(9/4)/B.
The same flow supplies the triangle witness for M1–M4 on any continuously changing arc. -/
theorem metatime_from_nine_fourths {Cell X : Type*} [MetricSpace X] {flow : Hinge.Flow Cell}
    (h1 : Hinge.H1 flow) (x : ℝ → X) (C : RegisteredClock)
    {a b : ℝ} (hab : a < b) (hx : ContinuousOn x (Icc a b)) (hne : x a ≠ x b) :
    MetatimeDescription (Triads.nsSlicesR flow.trunc) x C ∧
    ∀ s t : ℝ, s ≤ t → C.work s = 0 → flow.record.card ≤ C.count t →
      flow.scaling.Re ^ ((9 : ℝ) / 4) / C.channel.rate ≤ C.ownTime t - C.ownTime s :=
  metatime_from_triangle_and_record h1.hasTriangleContent flow.scaling.toKolmogorovScaling
    flow.record h1.record_resolves_kolmogorov x C hab hx hne

/-- Forward-only semigroup translation on `{x : ℝ // 0 ≤ x}`: models change with an intrinsic
forward arrow (`Injective` yet non-`Surjective` for every `t > 0`, no inverse flow on the domain). -/
def forwardArrowFlow (t : ℝ) (ht : 0 ≤ t) (s : {x : ℝ // 0 ≤ x}) : {x : ℝ // 0 ≤ x} :=
  ⟨s.1 + t, add_nonneg s.2 ht⟩

/-- **Metatime + intrinsic forward arrow witness (`metatime_arrow_witness`):**
The forward semigroup `forwardArrowFlow t ht` on `{x : ℝ // 0 ≤ x}` satisfies:
1. Semigroup composition (`forwardArrowFlow (s + t) = forwardArrowFlow t ∘ forwardArrowFlow s`);
2. For every positive elapsed parameter `t > 0`, `forwardArrowFlow t ht.le` is injective yet
   **not surjective** (an intrinsic arrow of time upstream of any cut);
3. For every `RegisteredClock C` and any positive interval `[a, b]` (`a < b`), the continuous
   trajectory `t ↦ t` exhibits genuine `SilentChange` between clock ticks (`C.count s = C.count u`
   with `s ≠ u`). -/
theorem metatime_arrow_witness (C : RegisteredClock) {a b : ℝ} (hab : a < b) :
    (∀ s t : ℝ, (hs : 0 ≤ s) → (ht : 0 ≤ t) → ∀ x : {r : ℝ // 0 ≤ r},
      forwardArrowFlow (s + t) (add_nonneg hs ht) x =
        forwardArrowFlow t ht (forwardArrowFlow s hs x)) ∧
    (∀ {t : ℝ} (ht : 0 < t),
      Function.Injective (forwardArrowFlow t ht.le) ∧
      ¬ Function.Surjective (forwardArrowFlow t ht.le)) ∧
    SilentChange (fun r : ℝ => r) C := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t hs ht x
    ext
    simp [forwardArrowFlow, add_assoc]
  · intro t ht
    refine ⟨fun x y hxy => Subtype.ext (by
      have hval := congrArg Subtype.val hxy
      simpa [forwardArrowFlow] using hval), ?_⟩
    intro hSurj
    obtain ⟨x, hx⟩ := hSurj ⟨0, le_rfl⟩
    have hxval := congrArg Subtype.val hx
    simp only [forwardArrowFlow] at hxval
    linarith [x.2]
  · obtain ⟨s, hsab, t, htab, hst, hc, hne⟩ :=
      silent_change_on_arc C hab continuous_id.continuousOn hab.ne
    exact ⟨s, t, hst, positive_measure_of_displacement hst
      (continuous_id.continuousAt.continuousWithinAt) hne, hc, dist_pos.mpr hne⟩

end Unification.Metatime

#print axioms Unification.Metatime.metatime_arrow_witness

#print axioms Unification.Metatime.RegisteredClock.count_mono
#print axioms Unification.Metatime.RegisteredClock.count_from_reset
#print axioms Unification.Metatime.RegisteredClock.writes_in_unit
#print axioms Unification.Metatime.positive_measure_of_displacement
#print axioms Unification.Metatime.change_without_records
#print axioms Unification.Metatime.unitary_change_without_records
#print axioms Unification.Metatime.unitary_change_time_symmetric
#print axioms Unification.Metatime.InjectiveWhole.iterate_injective
#print axioms Unification.Metatime.erased_goes_to_whole_of_injective
#print axioms Unification.Metatime.erased_fiber_injects_into_whole_of_injective
#print axioms Unification.Metatime.non_surjective_injective_whole_arrow_and_export
#print axioms Unification.Metatime.growingHistoryWhole_hasIntrinsicForwardArrow
#print axioms Unification.Metatime.growingHistoryExportStep_injective
#print axioms Unification.Metatime.growingHistoryWhole_arrow_and_export_witness
#print axioms Unification.Metatime.silent_change_on_arc
#print axioms Unification.Metatime.parameters_of_silent_change
#print axioms Unification.Metatime.change_beyond_every_record
#print axioms Unification.Metatime.no_global_registered_time
#print axioms Unification.Metatime.metatime_necessary
#print axioms Unification.Metatime.experience_and_threshold
#print axioms Unification.Metatime.subthreshold_experience
#print axioms Unification.Metatime.metatime_from_nine_fourths
#print axioms Unification.Metatime.metatime_from_triangle_and_record
