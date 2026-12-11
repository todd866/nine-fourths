import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Subpath

/-!
# Discrete phase winding and the rectangular Stokes formula

Closed discrete phase paths have integer winding, and rectangular lattice sums satisfy a
branch-cut correction formula.

`winding` sums the steps wrapped into `(-π, π]` and divides by `2π`. The endpoint phases
of a closed path may differ by any integer multiple of `2π`. Its winding is unchanged when
the original wrapped steps have magnitude less than `π/2` and the wrapped displacement at
each vertex to another closed path has magnitude less than `π/4`.

Each interior edge with wrapped difference `π` adds one to the sum of plaquette vorticities
relative to the boundary winding of a nonempty rectangle. On `[0, 2) × [0, 1)`, `cutField`
has total vorticity `2` and boundary winding `1`. Empty rectangles have boundary winding zero.

`vertexArgWinding` applies discrete winding to the arguments of the projected vertices in
the plane. If every straight edge misses the axis, `projectedAngleLoop_windingNumber` identifies
this integer with the continuous winding of the projected polygon's angle loop. A comparison
with the linking integral for two closed spatial curves would require a separate theorem.

Sampling one counterclockwise turn in at least three equal steps gives discrete winding one.
The corresponding continuous angle loop has winding number one. In four dimensions
`circleLoop_contracts_off_lineZ` gives an explicit contraction of the unit circle in the
complement of the line `{x = y = w = 0}`.
-/

namespace Unification.CodimTwo

open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

/-! ### Wrapped phase -/

/-- Representative of `x` in the interval `(-π, π]`. -/
def wrap (x : ℝ) : ℝ :=
  toIocMod Real.two_pi_pos (-Real.pi) x

lemma wrap_eq_sub_mul (x : ℝ) :
    wrap x = x - toIocDiv Real.two_pi_pos (-Real.pi) x * (2 * Real.pi) := by
  have h := self_sub_toIocMod Real.two_pi_pos (-Real.pi) x
  rw [zsmul_eq_mul] at h
  rw [wrap]
  linarith

lemma wrap_mem (x : ℝ) : -Real.pi < wrap x ∧ wrap x ≤ Real.pi := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) x
  rw [Set.mem_Ioc, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  simpa [wrap] using h

lemma wrap_zero : wrap 0 = 0 := by
  rw [wrap, toIocMod_eq_self]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma wrap_pi : wrap Real.pi = Real.pi := by
  rw [wrap, toIocMod_eq_self]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  exact ⟨by linarith [Real.pi_pos], le_rfl⟩

lemma wrap_neg_pi : wrap (-Real.pi) = Real.pi := by
  rw [wrap]
  refine (toIocMod_eq_iff Real.two_pi_pos).2 ⟨?_, ⟨-1, ?_⟩⟩
  · rw [Set.mem_Ioc, show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  · simp only [zsmul_eq_mul]
    ring

lemma wrap_neg_of_ne {x : ℝ} (h : wrap x ≠ Real.pi) : wrap (-x) = -wrap x := by
  let n : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) x
  have hx : wrap x = x - (n : ℝ) * (2 * Real.pi) := wrap_eq_sub_mul x
  have hw := wrap_mem x
  have hlt : wrap x < Real.pi := lt_of_le_of_ne hw.2 h
  have hmem : -wrap x ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [Set.mem_Ioc]
    exact ⟨by linarith [hlt], by linarith [hw.1]⟩
  rw [wrap]
  refine (toIocMod_eq_iff Real.two_pi_pos).2 ⟨hmem, ⟨-n, ?_⟩⟩
  simp only [zsmul_eq_mul]
  push_cast
  linarith [hx]

lemma wrap_neg_of_eq {x : ℝ} (h : wrap x = Real.pi) : wrap (-x) = Real.pi := by
  let n : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) x
  have hx : Real.pi = x - (n : ℝ) * (2 * Real.pi) := by
    have hx0 := wrap_eq_sub_mul x
    rwa [h] at hx0
  have hmem : Real.pi ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [Set.mem_Ioc, show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [wrap]
  refine (toIocMod_eq_iff Real.two_pi_pos).2 ⟨hmem, ⟨-n - 1, ?_⟩⟩
  simp only [zsmul_eq_mul]
  push_cast
  linarith [hx]

/-- An edge on the branch cut contributes `2π`; every other edge cancels with its reverse. -/
def branchCut (x : ℝ) : ℝ :=
  if wrap x = Real.pi then 1 else 0

lemma wrap_add_wrap_neg (x : ℝ) :
    wrap x + wrap (-x) = (2 * Real.pi) * branchCut x := by
  by_cases h : wrap x = Real.pi
  · rw [branchCut, ite_eq_left h, wrap_neg_of_eq h, h]
    ring
  · rw [branchCut, ite_eq_right h, wrap_neg_of_ne h]
    ring

lemma wrap_eq_of_sub_twoPi {x y : ℝ} {m : ℤ}
    (h : y - x = (m : ℝ) * (2 * Real.pi)) : wrap x = wrap y := by
  rw [wrap, wrap]
  exact (toIocMod_eq_toIocMod Real.two_pi_pos (a := -Real.pi) (b := x) (c := y)).2
    ⟨m, by simpa [zsmul_eq_mul] using h⟩

lemma eq_zero_of_abs_twoPi_lt {m : ℤ} {x : ℝ}
    (hx : x = (m : ℝ) * (2 * Real.pi)) (habs : |x| < 2 * Real.pi) : m = 0 := by
  have hpos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hmul : |(m : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
    simpa [hx, abs_mul, abs_of_pos hpos] using habs
  have hm : |(m : ℝ)| < 1 :=
    lt_of_mul_lt_mul_right (by simpa [one_mul] using hmul) hpos.le
  have : |m| < 1 := by exact_mod_cast hm
  exact Int.abs_lt_one_iff.mp this

lemma abs_add_four (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
  have h1 : |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
  have h2 : |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
  have h3 : |a + b| ≤ |a| + |b| := abs_add_le _ _
  linarith

lemma int_not_isMax (n : ℤ) : ¬ IsMax n :=
  (Order.lt_succ_iff_not_isMax).mp (by rw [Order.succ_eq_add_one]; omega)

/-! ### Closed phase paths -/

/-- `θ (last)` and `θ 0` differ by an integer multiple of `2π`. -/
def PhaseClosed {N : ℕ} (θ : Fin (N + 1) → ℝ) : Prop :=
  ∃ m : ℤ, θ (Fin.last N) - θ 0 = (m : ℝ) * (2 * Real.pi)

/-- Sum of wrapped steps, divided by `2π`. -/
def winding {N : ℕ} (θ : Fin (N + 1) → ℝ) : ℝ :=
  (∑ k : Fin N, wrap (θ k.succ - θ k.castSucc)) / (2 * Real.pi)

lemma sum_range_sub_any (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (f (i + 1) - f i) = f n - f 0 := by
  refine sum_range_induction (fun i => f (i + 1) - f i) (fun i => f i - f 0) (by simp) n ?_
  intro k _
  ring

lemma sum_steps_telescope {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0 := by
  let fN : ℕ → ℝ := fun k => if hk : k < N + 1 then f ⟨k, hk⟩ else 0
  have hterm : ∀ k : Fin N, f k.succ - f k.castSucc = fN ((k : ℕ) + 1) - fN (k : ℕ) := by
    intro k
    have hk : (k : ℕ) < N := k.isLt
    have hk1 : (k : ℕ) + 1 < N + 1 := Nat.succ_lt_succ hk
    have hk0 : (k : ℕ) < N + 1 := Nat.lt_succ_of_lt hk
    simp only [fN, dite_eq_left hk1, dite_eq_left hk0]
    congr 1
  rw [sum_congr rfl fun k _ => hterm k]
  rw [Fin.sum_univ_eq_sum_range fun k => fN (k + 1) - fN k]
  rw [sum_range_sub_any fN N]
  have hN : fN N = f (Fin.last N) := by
    simp only [fN, dite_eq_left (Nat.lt_succ_self N)]
    exact congr_arg f (Fin.ext (Fin.val_last N).symm)
  have h0 : fN 0 = f 0 := by
    simp [fN]
  rw [hN, h0]

lemma sum_wrap_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, wrap (f i) =
      ∑ i ∈ s, f i -
        (∑ i ∈ s, (toIocDiv Real.two_pi_pos (-Real.pi) (f i) : ℝ)) * (2 * Real.pi) := by
  simp_rw [wrap_eq_sub_mul]
  rw [sum_sub_distrib, sum_mul]

lemma exists_winding_integer {ι : Type*} (s : Finset ι) (f : ι → ℝ) {m : ℤ}
    (hsum : ∑ i ∈ s, f i = (m : ℝ) * (2 * Real.pi)) :
    ∃ n : ℤ, (∑ i ∈ s, wrap (f i)) / (2 * Real.pi) = (n : ℝ) := by
  rw [sum_wrap_eq, hsum]
  refine ⟨m - ∑ i ∈ s, toIocDiv Real.two_pi_pos (-Real.pi) (f i), ?_⟩
  have hne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  rw [← Int.cast_sum, ← sub_mul, mul_div_cancel_right₀ _ hne]
  push_cast
  ring

/-- **THEOREM**. The winding of a closed phase path is an integer. -/
theorem winding_integer {N : ℕ} {θ : Fin (N + 1) → ℝ} (hθ : PhaseClosed θ) :
    ∃ n : ℤ, winding θ = (n : ℝ) := by
  obtain ⟨m, hm⟩ := hθ
  have hsum : ∑ k : Fin N, (θ k.succ - θ k.castSucc) = (m : ℝ) * (2 * Real.pi) := by
    rw [sum_steps_telescope θ, hm]
  simpa [winding] using
    exists_winding_integer univ (fun k : Fin N => θ k.succ - θ k.castSucc) hsum

lemma wrap_step_eq {δ δ' u₀ u₁ : ℝ}
    (hδ : |wrap δ| < Real.pi / 2)
    (hu₀ : |wrap u₀| < Real.pi / 4) (hu₁ : |wrap u₁| < Real.pi / 4)
    (hrel : δ' = δ + u₁ - u₀) :
    wrap δ' - wrap δ = wrap u₁ - wrap u₀ := by
  set nδ : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) δ
  set nδ' : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) δ'
  set nu₀ : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) u₀
  set nu₁ : ℤ := toIocDiv Real.two_pi_pos (-Real.pi) u₁
  have hexpr : wrap δ' - wrap δ - wrap u₁ + wrap u₀ =
      ((nδ - nδ' + nu₁ - nu₀ : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [wrap_eq_sub_mul δ, wrap_eq_sub_mul δ', wrap_eq_sub_mul u₀, wrap_eq_sub_mul u₁]
    simp only [nδ, nδ', nu₀, nu₁]
    rw [hrel]
    push_cast
    ring
  have habs : |wrap δ' - wrap δ - wrap u₁ + wrap u₀| < 2 * Real.pi := by
    have hform : wrap δ' - wrap δ - wrap u₁ + wrap u₀ =
        wrap δ' + -wrap δ + -wrap u₁ + wrap u₀ := by ring
    have htri := abs_add_four (wrap δ') (-wrap δ) (-wrap u₁) (wrap u₀)
    rw [← hform, abs_neg, abs_neg] at htri
    have hw := wrap_mem δ'
    have hδ' : |wrap δ'| ≤ Real.pi := abs_le.mpr ⟨hw.1.le, hw.2⟩
    linarith
  have hm0 : nδ - nδ' + nu₁ - nu₀ = 0 :=
    eq_zero_of_abs_twoPi_lt hexpr habs
  rw [hm0] at hexpr
  simp only [Int.cast_zero, zero_mul] at hexpr
  linarith

/-- **THEOREM**. Two phase paths closed modulo `2π` have equal winding if each wrapped step
of the original path has magnitude less than `π/2` and the wrapped displacement between paths
at each vertex has magnitude less than `π/4`. -/
theorem winding_stable {N : ℕ} {θ θ' : Fin (N + 1) → ℝ}
    (hθ : PhaseClosed θ) (hθ' : PhaseClosed θ')
    (hstep : ∀ k : Fin N, |wrap (θ k.succ - θ k.castSucc)| < Real.pi / 2)
    (hclose : ∀ k : Fin (N + 1), |wrap (θ' k - θ k)| < Real.pi / 4) :
    winding θ' = winding θ := by
  have hstepwise : ∀ k : Fin N,
      wrap (θ' k.succ - θ' k.castSucc) - wrap (θ k.succ - θ k.castSucc) =
        wrap (θ' k.succ - θ k.succ) - wrap (θ' k.castSucc - θ k.castSucc) := by
    intro k
    apply wrap_step_eq (hstep k) (hclose k.castSucc) (hclose k.succ)
    ring
  have hdiff :
      (∑ k : Fin N, wrap (θ' k.succ - θ' k.castSucc)) -
        ∑ k : Fin N, wrap (θ k.succ - θ k.castSucc) =
      ∑ k : Fin N, (wrap (θ' k.succ - θ k.succ) - wrap (θ' k.castSucc - θ k.castSucc)) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => hstepwise k
  rw [sum_steps_telescope fun k => wrap (θ' k - θ k)] at hdiff
  obtain ⟨m, hm⟩ := hθ
  obtain ⟨m', hm'⟩ := hθ'
  have hends : wrap (θ' (Fin.last N) - θ (Fin.last N)) = wrap (θ' 0 - θ 0) := by
    apply wrap_eq_of_sub_twoPi (m := m - m')
    have hsub : (θ' 0 - θ 0) - (θ' (Fin.last N) - θ (Fin.last N)) =
        ((m - m' : ℤ) : ℝ) * (2 * Real.pi) := by
      have hrearr : (θ' 0 - θ 0) - (θ' (Fin.last N) - θ (Fin.last N)) =
          (θ (Fin.last N) - θ 0) - (θ' (Fin.last N) - θ' 0) := by ring
      rw [hrearr, hm, hm']
      push_cast
      ring
    simpa using hsub
  rw [hends, sub_self] at hdiff
  have hnum : ∑ k : Fin N, wrap (θ' k.succ - θ' k.castSucc) =
      ∑ k : Fin N, wrap (θ k.succ - θ k.castSucc) := by linarith
  unfold winding
  rw [hnum]

/-! ### Lattice vortices -/

/-- Sum of the four wrapped edge differences around the unit square at `(i, j)`, counterclockwise. -/
def plaquetteWrap (φ : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  wrap (φ (i + 1, j) - φ (i, j)) +
    wrap (φ (i + 1, j + 1) - φ (i + 1, j)) +
    wrap (φ (i, j + 1) - φ (i + 1, j + 1)) +
    wrap (φ (i, j) - φ (i, j + 1))

/-- Plaquette vorticity, in units of `2π`. -/
def plaquetteVorticity (φ : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  plaquetteWrap φ i j / (2 * Real.pi)

/-- Four oriented edge sums along the sides of the rectangle. -/
def boundaryWrapOpen (φ : ℤ × ℤ → ℝ) (a b c d : ℤ) : ℝ :=
  (∑ i ∈ Ico a b, wrap (φ (i + 1, c) - φ (i, c))) +
    (∑ j ∈ Ico c d, wrap (φ (b, j + 1) - φ (b, j))) +
    (∑ i ∈ Ico a b, wrap (φ (i, d) - φ (i + 1, d))) +
    (∑ j ∈ Ico c d, wrap (φ (a, j) - φ (a, j + 1)))

/-- Wrapped boundary sum for a nonempty rectangle, or `0` for an empty rectangle. -/
def boundaryWrap (φ : ℤ × ℤ → ℝ) (a b c d : ℤ) : ℝ :=
  if a < b ∧ c < d then boundaryWrapOpen φ a b c d else 0

/-- Winding of `φ` along the rectangle boundary. -/
def boundaryWinding (φ : ℤ × ℤ → ℝ) (a b c d : ℤ) : ℝ :=
  boundaryWrap φ a b c d / (2 * Real.pi)

/-- Sum of plaquette vorticities over `[a, b) × [c, d)`. -/
def rectVorticity (φ : ℤ × ℤ → ℝ) (a b c d : ℤ) : ℝ :=
  ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, plaquetteVorticity φ i j

/-- Number of interior edges whose wrapped difference equals `π`. -/
def interiorCut (φ : ℤ × ℤ → ℝ) (a b c d : ℤ) : ℝ :=
  (∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d, branchCut (φ (i + 1, j) - φ (i, j))) +
    (∑ i ∈ Ico (a + 1) b, ∑ j ∈ Ico c d, branchCut (φ (i, j + 1) - φ (i, j)))

/-- **THEOREM**. The vorticity of one plaquette is an integer. -/
theorem plaquette_vorticity_integer (φ : ℤ × ℤ → ℝ) (i j : ℤ) :
    ∃ n : ℤ, plaquetteVorticity φ i j = (n : ℝ) := by
  let f : ℕ → ℝ := fun k =>
    if k = 0 then φ (i + 1, j) - φ (i, j)
    else if k = 1 then φ (i + 1, j + 1) - φ (i + 1, j)
    else if k = 2 then φ (i, j + 1) - φ (i + 1, j + 1)
    else if k = 3 then φ (i, j) - φ (i, j + 1)
    else 0
  have hsum : ∑ k ∈ range 4, f k = (0 : ℤ) * (2 * Real.pi) := by
    simp [f, sum_range_succ]
  have hwrap : plaquetteWrap φ i j = ∑ k ∈ range 4, wrap (f k) := by
    simp [plaquetteWrap, f, sum_range_succ]
  obtain ⟨n, hn⟩ := exists_winding_integer (range 4) f hsum
  refine ⟨n, ?_⟩
  simpa [plaquetteVorticity, hwrap] using hn

lemma sum_Ico_split_left {a b : ℤ} (hab : a < b) (g : ℤ → ℝ) :
    ∑ j ∈ Ico a b, g j = g a + ∑ j ∈ Ico (a + 1) b, g j := by
  have hI : Ico a b = insert a (Ico (a + 1) b) :=
    (insert_Ico_add_one_left_eq_Ico hab).symm
  have hnot : a ∉ Ico (a + 1) b := by simp [mem_Ico]
  rw [hI, sum_insert hnot]

lemma sum_Ico_split_right {a b : ℤ} (hab : a ≤ b) (g : ℤ → ℝ) :
    ∑ j ∈ Ico a (b + 1), g j = g b + ∑ j ∈ Ico a b, g j := by
  have hI : Ico a (b + 1) = insert b (Ico a b) :=
    (insert_Ico_right_eq_Ico_add_one_of_not_isMax hab (int_not_isMax b)).symm
  have hnot : b ∉ Ico a b := by simp [mem_Ico]
  rw [hI, sum_insert hnot]

lemma sum_shift_one {a b : ℤ} (g : ℤ → ℝ) :
    ∑ j ∈ Ico a b, g (j + 1) = ∑ j ∈ Ico (a + 1) (b + 1), g j :=
  sum_Ico_add' g a b 1

lemma sum_Ico_telescope_nat (f : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    ∑ i ∈ Ico a (a + (n : ℤ)), (f (i + 1) - f i) = f (a + (n : ℤ)) - f a := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero, Ico_self, sum_empty, sub_self]
  | succ n ih =>
    have hle : a ≤ a + (n : ℤ) := by omega
    have hcomm : a + ((n + 1 : ℕ) : ℤ) = a + (n : ℤ) + 1 := by
      push_cast
      ring
    have hI : Ico a (a + ((n + 1 : ℕ) : ℤ)) =
        insert (a + (n : ℤ)) (Ico a (a + (n : ℤ))) := by
      rw [hcomm]
      exact (insert_Ico_right_eq_Ico_add_one_of_not_isMax hle (int_not_isMax _)).symm
    have hmem : a + (n : ℤ) ∉ Ico a (a + (n : ℤ)) := by simp [mem_Ico]
    rw [hI, sum_insert hmem, ih]
    have hpt : f (a + (n : ℤ) + 1) = f (a + ((n + 1 : ℕ) : ℤ)) := by
      congr 1
      push_cast
      ring
    rw [hpt]
    ring

lemma sum_Ico_telescope (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (f (i + 1) - f i) = f b - f a := by
  have hn : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  have hb : b = a + (b - a) := by ring
  rw [← hn] at hb
  rw [hb]
  exact sum_Ico_telescope_nat f a (b - a).toNat

lemma sum_Ico_telescope_rev (f : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (f i - f (i + 1)) = f a - f b := by
  have h : ∑ i ∈ Ico a b, (f i - f (i + 1)) =
      -∑ i ∈ Ico a b, (f (i + 1) - f i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [h, sum_Ico_telescope f hab]
  ring

lemma boundary_raw_zero (φ : ℤ × ℤ → ℝ) {a b c d : ℤ} (hab : a < b) (hcd : c < d) :
    (∑ i ∈ Ico a b, (φ (i + 1, c) - φ (i, c))) +
      (∑ j ∈ Ico c d, (φ (b, j + 1) - φ (b, j))) +
      (∑ i ∈ Ico a b, (φ (i, d) - φ (i + 1, d))) +
      (∑ j ∈ Ico c d, (φ (a, j) - φ (a, j + 1))) = 0 := by
  rw [sum_Ico_telescope (fun t => φ (t, c)) (le_of_lt hab),
    sum_Ico_telescope (fun t => φ (b, t)) (le_of_lt hcd),
    sum_Ico_telescope_rev (fun t => φ (t, d)) (le_of_lt hab),
    sum_Ico_telescope_rev (fun t => φ (a, t)) (le_of_lt hcd)]
  ring

/-- **THEOREM**. The winding of a rectangular boundary is an integer. -/
theorem boundary_winding_integer (φ : ℤ × ℤ → ℝ) (a b c d : ℤ) :
    ∃ n : ℤ, boundaryWinding φ a b c d = (n : ℝ) := by
  by_cases hab : a < b
  · by_cases hcd : c < d
    · rw [boundaryWinding, boundaryWrap, ite_eq_left ⟨hab, hcd⟩]
      have h1 := sum_wrap_eq (Ico a b) (fun i => φ (i + 1, c) - φ (i, c))
      have h2 := sum_wrap_eq (Ico c d) (fun j => φ (b, j + 1) - φ (b, j))
      have h3 := sum_wrap_eq (Ico a b) (fun i => φ (i, d) - φ (i + 1, d))
      have h4 := sum_wrap_eq (Ico c d) (fun j => φ (a, j) - φ (a, j + 1))
      simp_rw [← Int.cast_sum] at h1 h2 h3 h4
      set n1 : ℤ := ∑ i ∈ Ico a b,
        toIocDiv Real.two_pi_pos (-Real.pi) (φ (i + 1, c) - φ (i, c))
      set n2 : ℤ := ∑ j ∈ Ico c d,
        toIocDiv Real.two_pi_pos (-Real.pi) (φ (b, j + 1) - φ (b, j))
      set n3 : ℤ := ∑ i ∈ Ico a b,
        toIocDiv Real.two_pi_pos (-Real.pi) (φ (i, d) - φ (i + 1, d))
      set n4 : ℤ := ∑ j ∈ Ico c d,
        toIocDiv Real.two_pi_pos (-Real.pi) (φ (a, j) - φ (a, j + 1))
      refine ⟨-(n1 + n2 + n3 + n4), ?_⟩
      have hopen : boundaryWrapOpen φ a b c d =
          (∑ i ∈ Ico a b, wrap (φ (i + 1, c) - φ (i, c))) +
          (∑ j ∈ Ico c d, wrap (φ (b, j + 1) - φ (b, j))) +
          (∑ i ∈ Ico a b, wrap (φ (i, d) - φ (i + 1, d))) +
          (∑ j ∈ Ico c d, wrap (φ (a, j) - φ (a, j + 1))) := rfl
      rw [hopen, h1, h2, h3, h4, div_eq_iff Real.two_pi_pos.ne']
      have hraw := boundary_raw_zero φ hab hcd
      generalize hr1 : ∑ i ∈ Ico a b, (φ (i + 1, c) - φ (i, c)) = r1 at hraw ⊢
      generalize hr2 : ∑ j ∈ Ico c d, (φ (b, j + 1) - φ (b, j)) = r2 at hraw ⊢
      generalize hr3 : ∑ i ∈ Ico a b, (φ (i, d) - φ (i + 1, d)) = r3 at hraw ⊢
      generalize hr4 : ∑ j ∈ Ico c d, (φ (a, j) - φ (a, j + 1)) = r4 at hraw ⊢
      suffices r1 + r2 + r3 + r4 - ((n1 : ℝ) + (n2 : ℝ) + (n3 : ℝ) + (n4 : ℝ)) * (2 * Real.pi) =
          ((-(n1 + n2 + n3 + n4) : ℤ) : ℝ) * (2 * Real.pi) by
        convert this using 1
        ring
      rw [hraw]
      push_cast
      ring
    · rw [boundaryWinding, boundaryWrap, ite_eq_right (fun h => hcd h.2)]
      exact ⟨0, by simp⟩
  · rw [boundaryWinding, boundaryWrap, ite_eq_right (fun h => hab h.1)]
    exact ⟨0, by simp⟩

lemma horiz_edges (φ : ℤ × ℤ → ℝ) (a b : ℤ) {c d : ℤ} (hcd : c < d) :
    (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j) - φ (i, j))) +
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j + 1) - φ (i + 1, j + 1))) =
      (∑ i ∈ Ico a b, wrap (φ (i + 1, c) - φ (i, c))) +
      (∑ i ∈ Ico a b, wrap (φ (i, d) - φ (i + 1, d))) +
      ∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d,
        (wrap (φ (i + 1, j) - φ (i, j)) + wrap (φ (i, j) - φ (i + 1, j))) := by
  have hc : c + 1 ≤ d := by omega
  have hbot : ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j) - φ (i, j)) =
      ∑ i ∈ Ico a b, wrap (φ (i + 1, c) - φ (i, c)) +
        ∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d, wrap (φ (i + 1, j) - φ (i, j)) := by
    have hinner : ∀ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j) - φ (i, j)) =
        wrap (φ (i + 1, c) - φ (i, c)) +
          ∑ j ∈ Ico (c + 1) d, wrap (φ (i + 1, j) - φ (i, j)) := by
      intro i _
      exact sum_Ico_split_left hcd fun j => wrap (φ (i + 1, j) - φ (i, j))
    rw [sum_congr rfl hinner, sum_add_distrib]
  have htop : ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j + 1) - φ (i + 1, j + 1)) =
      ∑ i ∈ Ico a b, wrap (φ (i, d) - φ (i + 1, d)) +
        ∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d, wrap (φ (i, j) - φ (i + 1, j)) := by
    have hinner : ∀ i ∈ Ico a b,
        ∑ j ∈ Ico c d, wrap (φ (i, j + 1) - φ (i + 1, j + 1)) =
          wrap (φ (i, d) - φ (i + 1, d)) +
            ∑ j ∈ Ico (c + 1) d, wrap (φ (i, j) - φ (i + 1, j)) := by
      intro i _
      rw [sum_shift_one fun j => wrap (φ (i, j) - φ (i + 1, j))]
      exact sum_Ico_split_right hc fun j => wrap (φ (i, j) - φ (i + 1, j))
    rw [sum_congr rfl hinner, sum_add_distrib]
  have hint :
      (∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d, wrap (φ (i + 1, j) - φ (i, j))) +
        (∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d, wrap (φ (i, j) - φ (i + 1, j))) =
      ∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d,
        (wrap (φ (i + 1, j) - φ (i, j)) + wrap (φ (i, j) - φ (i + 1, j))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
  rw [hbot, htop, ← hint]
  abel

lemma vert_edges (φ : ℤ × ℤ → ℝ) {a b : ℤ} (hab : a < b) (c d : ℤ) :
    (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j + 1) - φ (i + 1, j))) +
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j) - φ (i, j + 1))) =
      (∑ j ∈ Ico c d, wrap (φ (b, j + 1) - φ (b, j))) +
      (∑ j ∈ Ico c d, wrap (φ (a, j) - φ (a, j + 1))) +
      ∑ i ∈ Ico (a + 1) b, ∑ j ∈ Ico c d,
        (wrap (φ (i, j + 1) - φ (i, j)) + wrap (φ (i, j) - φ (i, j + 1))) := by
  have ha : a + 1 ≤ b := by omega
  let up (i : ℤ) : ℝ := ∑ j ∈ Ico c d, wrap (φ (i, j + 1) - φ (i, j))
  let down (i : ℤ) : ℝ := ∑ j ∈ Ico c d, wrap (φ (i, j) - φ (i, j + 1))
  have hright : ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j + 1) - φ (i + 1, j)) =
      ∑ i ∈ Ico a b, up (i + 1) := by
    simp only [up]
  have hleft : ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j) - φ (i, j + 1)) =
      ∑ i ∈ Ico a b, down i := by
    simp only [down]
  have hup : ∑ i ∈ Ico a b, up (i + 1) = up b + ∑ i ∈ Ico (a + 1) b, up i := by
    rw [sum_shift_one up, sum_Ico_split_right ha up]
  have hdown : ∑ i ∈ Ico a b, down i = down a + ∑ i ∈ Ico (a + 1) b, down i :=
    sum_Ico_split_left hab down
  have hint : (∑ i ∈ Ico (a + 1) b, up i) + ∑ i ∈ Ico (a + 1) b, down i =
      ∑ i ∈ Ico (a + 1) b, (up i + down i) := by
    rw [← sum_add_distrib]
  have hpair : ∑ i ∈ Ico (a + 1) b, (up i + down i) =
      ∑ i ∈ Ico (a + 1) b, ∑ j ∈ Ico c d,
        (wrap (φ (i, j + 1) - φ (i, j)) + wrap (φ (i, j) - φ (i, j + 1))) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [up, down, ← sum_add_distrib]
  rw [hright, hleft, hup, hdown]
  have hassoc :
      up b + ∑ i ∈ Ico (a + 1) b, up i + (down a + ∑ i ∈ Ico (a + 1) b, down i) =
        up b + down a +
          (∑ i ∈ Ico (a + 1) b, up i + ∑ i ∈ Ico (a + 1) b, down i) := by
    abel
  rw [hassoc, hint, hpair]

lemma pair_to_cut (s t : Finset ℤ) (Δ : ℤ → ℤ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, (wrap (Δ i j) + wrap (-Δ i j)) =
      (2 * Real.pi) * ∑ i ∈ s, ∑ j ∈ t, branchCut (Δ i j) := by
  simp_rw [wrap_add_wrap_neg]
  have hinner (i : ℤ) :
      ∑ j ∈ t, (2 * Real.pi) * branchCut (Δ i j) =
        (2 * Real.pi) * ∑ j ∈ t, branchCut (Δ i j) :=
    (mul_sum t (fun j => branchCut (Δ i j)) (2 * Real.pi)).symm
  simp_rw [hinner]
  exact (mul_sum s (fun i => ∑ j ∈ t, branchCut (Δ i j)) (2 * Real.pi)).symm

lemma plaquette_sum_split (φ : ℤ × ℤ → ℝ) (a b c d : ℤ) :
    ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, plaquetteWrap φ i j =
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j) - φ (i, j))) +
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j + 1) - φ (i + 1, j))) +
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j + 1) - φ (i + 1, j + 1))) +
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j) - φ (i, j + 1))) := by
  simp_rw [plaquetteWrap, sum_add_distrib]

lemma plaquette_wrap_sum_eq (φ : ℤ × ℤ → ℝ) {a b c d : ℤ} (hab : a < b) (hcd : c < d) :
    ∑ i ∈ Ico a b, ∑ j ∈ Ico c d, plaquetteWrap φ i j =
      boundaryWrapOpen φ a b c d + (2 * Real.pi) * interiorCut φ a b c d := by
  have hsplit := plaquette_sum_split φ a b c d
  have hH := horiz_edges φ a b hcd
  have hV := vert_edges φ hab c d
  have hord :
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j) - φ (i, j))) +
        (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j + 1) - φ (i + 1, j))) +
        (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j + 1) - φ (i + 1, j + 1))) +
        (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j) - φ (i, j + 1))) =
      ((∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j) - φ (i, j))) +
        (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j + 1) - φ (i + 1, j + 1)))) +
      ((∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i + 1, j + 1) - φ (i + 1, j))) +
        (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, wrap (φ (i, j) - φ (i, j + 1)))) := by
    abel
  rw [hsplit, hord, hH, hV]
  have hHint :
      ∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d,
        (wrap (φ (i + 1, j) - φ (i, j)) + wrap (φ (i, j) - φ (i + 1, j))) =
      ∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d,
        (wrap (φ (i + 1, j) - φ (i, j)) + wrap (-(φ (i + 1, j) - φ (i, j)))) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    congr 1
    ring
  have hVint :
      ∑ i ∈ Ico (a + 1) b, ∑ j ∈ Ico c d,
        (wrap (φ (i, j + 1) - φ (i, j)) + wrap (φ (i, j) - φ (i, j + 1))) =
      ∑ i ∈ Ico (a + 1) b, ∑ j ∈ Ico c d,
        (wrap (φ (i, j + 1) - φ (i, j)) + wrap (-(φ (i, j + 1) - φ (i, j)))) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 1
    congr 1
    ring
  rw [hHint, hVint,
    pair_to_cut (Ico a b) (Ico (c + 1) d) (fun i j => φ (i + 1, j) - φ (i, j)),
    pair_to_cut (Ico (a + 1) b) (Ico c d) (fun i j => φ (i, j + 1) - φ (i, j))]
  simp only [boundaryWrapOpen, interiorCut]
  simp_rw [add_comm (_ : ℤ) 1]
  ring

/-- **THEOREM**. On a rectangle of positive width and height, plaquette vorticities sum to
the boundary winding plus the number of interior edges on the branch cut `wrap = π`. -/
theorem discrete_stokes_cut (φ : ℤ × ℤ → ℝ) {a b c d : ℤ} (hab : a < b) (hcd : c < d) :
    rectVorticity φ a b c d = boundaryWinding φ a b c d + interiorCut φ a b c d := by
  have hdiv : rectVorticity φ a b c d =
      (∑ i ∈ Ico a b, ∑ j ∈ Ico c d, plaquetteWrap φ i j) / (2 * Real.pi) := by
    simp_rw [rectVorticity, plaquetteVorticity, ← sum_div]
  rw [hdiv, plaquette_wrap_sum_eq φ hab hcd, boundaryWinding, boundaryWrap, ite_eq_left ⟨hab, hcd⟩,
    add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- **THEOREM**. If no interior edge has wrapped difference `π`, the sum of plaquette vorticities
equals the winding of the boundary. -/
theorem discrete_stokes (φ : ℤ × ℤ → ℝ) (a b c d : ℤ)
    (hH : ∀ i ∈ Ico a b, ∀ j ∈ Ico (c + 1) d, wrap (φ (i + 1, j) - φ (i, j)) ≠ Real.pi)
    (hV : ∀ i ∈ Ico (a + 1) b, ∀ j ∈ Ico c d, wrap (φ (i, j + 1) - φ (i, j)) ≠ Real.pi) :
    rectVorticity φ a b c d = boundaryWinding φ a b c d := by
  by_cases hab : a < b
  · by_cases hcd : c < d
    · rw [discrete_stokes_cut φ hab hcd]
      have hcut1 : ∑ i ∈ Ico a b, ∑ j ∈ Ico (c + 1) d,
          branchCut (φ (i + 1, j) - φ (i, j)) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        refine sum_eq_zero fun j hj => ?_
        rw [branchCut, ite_eq_right (hH i hi j hj)]
      have hcut2 : ∑ i ∈ Ico (a + 1) b, ∑ j ∈ Ico c d,
          branchCut (φ (i, j + 1) - φ (i, j)) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        refine sum_eq_zero fun j hj => ?_
        rw [branchCut, ite_eq_right (hV i hi j hj)]
      simp [interiorCut, hcut1, hcut2]
    · have hle : d ≤ c := le_of_not_gt hcd
      rw [rectVorticity, boundaryWinding, boundaryWrap, Ico_eq_empty_of_le hle,
        ite_eq_right (fun h => hcd h.2)]
      simp
  · have hle : b ≤ a := le_of_not_gt hab
    rw [rectVorticity, boundaryWinding, boundaryWrap, Ico_eq_empty_of_le hle,
      ite_eq_right (fun h => hab h.1)]
    simp

/-! ### The branch cut is necessary -/

/-- Phase equal to `π` at `(1, 1)` and `0` elsewhere. -/
def cutField (p : ℤ × ℤ) : ℝ :=
  if p = (1, 1) then Real.pi else 0

lemma cut_pi : cutField (1, 1) = Real.pi := by simp [cutField]

lemma cut_zero {p : ℤ × ℤ} (h : p ≠ (1, 1)) : cutField p = 0 := by simp [cutField, h]

lemma ico_zero_one : Ico (0 : ℤ) 1 = {0} := by
  ext n
  simp only [mem_Ico, mem_singleton]
  omega

lemma ico_zero_two : Ico (0 : ℤ) 2 = {0, 1} := by
  ext n
  simp only [mem_Ico, mem_insert, mem_singleton]
  omega

/-- **THEOREM**. Without the branch-cut hypothesis, discrete Stokes fails: on `[0, 2) × [0, 1)`
the phase that equals `π` only at `(1, 1)` has plaquette vorticities summing to `2` and boundary
winding `1`. -/
theorem cutField_stokes_values :
    rectVorticity cutField 0 2 0 1 = 2 ∧ boundaryWinding cutField 0 2 0 1 = 1 := by
  have h00 : cutField (0, 0) = 0 := cut_zero (by decide)
  have h10 : cutField (1, 0) = 0 := cut_zero (by decide)
  have h20 : cutField (2, 0) = 0 := cut_zero (by decide)
  have h01 : cutField (0, 1) = 0 := cut_zero (by decide)
  have h21 : cutField (2, 1) = 0 := cut_zero (by decide)
  have h11 : cutField (1, 1) = Real.pi := cut_pi
  have hv00 : plaquetteVorticity cutField 0 0 = 1 := by
    have : plaquetteWrap cutField 0 0 = 2 * Real.pi := by
      unfold plaquetteWrap
      simp only [zero_add]
      rw [h10, h00, h11, h01]
      simp only [sub_self, sub_zero, zero_sub, wrap_zero, wrap_pi, wrap_neg_pi]
      ring
    rw [plaquetteVorticity, this, div_self Real.two_pi_pos.ne']
  have hv10 : plaquetteVorticity cutField 1 0 = 1 := by
    have : plaquetteWrap cutField 1 0 = 2 * Real.pi := by
      unfold plaquetteWrap
      simp only [zero_add, show (1 : ℤ) + 1 = 2 by norm_num]
      rw [h20, h10, h21, h11]
      simp only [sub_self, sub_zero, zero_sub, wrap_zero, wrap_pi, wrap_neg_pi]
      ring
    rw [plaquetteVorticity, this, div_self Real.two_pi_pos.ne']
  have hv : rectVorticity cutField 0 2 0 1 = 2 := by
    rw [rectVorticity, ico_zero_two, ico_zero_one, sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp only [sum_singleton, hv00, hv10]
    norm_num
  have hb : boundaryWinding cutField 0 2 0 1 = 1 := by
    rw [boundaryWinding, boundaryWrap,
      ite_eq_left (by omega : (0 : ℤ) < 2 ∧ (0 : ℤ) < 1),
      boundaryWrapOpen, ico_zero_two, ico_zero_one,
      sum_pair (by decide : (0 : ℤ) ≠ 1), sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp only [sum_singleton, zero_add, show (1 : ℤ) + 1 = 2 by norm_num]
    rw [h10, h00, h20, h21, h01, h11]
    simp only [sub_self, sub_zero, zero_sub, wrap_zero, wrap_pi, wrap_neg_pi,
      add_zero, zero_add]
    field_simp [Real.two_pi_pos.ne']
    ring
  exact ⟨hv, hb⟩

/-- The uncorrected equality fails on the two-plaquette example. -/
theorem discrete_stokes_fails_on_cut :
    rectVorticity cutField 0 2 0 1 ≠ boundaryWinding cutField 0 2 0 1 := by
  rw [cutField_stokes_values.1, cutField_stokes_values.2]
  norm_num

/-! ### Winding of projected vertex arguments -/

/-- `(x, y)` projection of a point of `ℝ³`. -/
def xy (v : ℝ × ℝ × ℝ) : ℂ :=
  ⟨v.1, v.2.1⟩

/-- The point is not on the `z`-axis. -/
def offZAxis (v : ℝ × ℝ × ℝ) : Prop :=
  xy v ≠ 0

/-- A closed sequence of vertices in `ℝ³` whose projections to the `xy`-plane are nonzero. -/
structure AxisLoop (N : ℕ) where
  vert : Fin (N + 1) → ℝ × ℝ × ℝ
  closed : vert (Fin.last N) = vert 0
  offAxis : ∀ k, offZAxis (vert k)

/-- Argument of the `(x, y)` projection. -/
def axisAngle {N : ℕ} (γ : AxisLoop N) (k : Fin (N + 1)) : ℝ :=
  Complex.arg (xy (γ.vert k))

/-- Discrete winding of the arguments of the projected vertices. -/
def vertexArgWinding {N : ℕ} (γ : AxisLoop N) : ℝ :=
  winding (axisAngle γ)

@[deprecated vertexArgWinding (since := "2026-12-11")]
alias linkingNumber := vertexArgWinding

lemma axis_phase_closed {N : ℕ} (γ : AxisLoop N) : PhaseClosed (axisAngle γ) := by
  refine ⟨0, ?_⟩
  simp [axisAngle, γ.closed]

/-- **THEOREM**. For a closed vertex sequence with every vertex off the z-axis, the arguments
of the projected vertices have integer winding. -/
theorem vertexArgWinding_integer {N : ℕ} (γ : AxisLoop N) :
    ∃ n : ℤ, vertexArgWinding γ = (n : ℝ) := by
  simpa [vertexArgWinding] using winding_integer (axis_phase_closed γ)

@[deprecated vertexArgWinding_integer (since := "2026-12-11")]
alias linking_via_axis := vertexArgWinding_integer

/-- For two closed vertex sequences with every vertex off the z-axis, the projected vertex
arguments have equal winding under the angular bounds of `winding_stable`. -/
theorem vertexArgWinding_stable {N : ℕ} (γ γ' : AxisLoop N)
    (hstep : ∀ k : Fin N, |wrap (axisAngle γ k.succ - axisAngle γ k.castSucc)| < Real.pi / 2)
    (hpert : ∀ k : Fin (N + 1), |wrap (axisAngle γ' k - axisAngle γ k)| < Real.pi / 4) :
    vertexArgWinding γ' = vertexArgWinding γ :=
  winding_stable (axis_phase_closed γ) (axis_phase_closed γ') hstep hpert

-- Preserve the argument names and order of the original two-sided stability theorem.
private theorem vertexArgWinding_stable_of_both_step_bounds {N : ℕ} (γ γ' : AxisLoop N)
    (hstep : ∀ k : Fin N, |wrap (axisAngle γ k.succ - axisAngle γ k.castSucc)| < Real.pi / 2)
    (hstep' : ∀ k : Fin N, |wrap (axisAngle γ' k.succ - axisAngle γ' k.castSucc)| < Real.pi / 2)
    (hpert : ∀ k : Fin (N + 1), |wrap (axisAngle γ' k - axisAngle γ k)| < Real.pi / 4) :
    vertexArgWinding γ' = vertexArgWinding γ := by
  have _ := hstep'
  exact vertexArgWinding_stable γ γ' hstep hpert

@[deprecated vertexArgWinding_stable +typeChanged (since := "2026-12-11")]
alias linking_via_axis_stable := vertexArgWinding_stable_of_both_step_bounds

/-- Every interpolated edge has nonzero projection to the plane. -/
def EdgesOffAxis {N : ℕ} (γ : AxisLoop N) : Prop :=
  ∀ k : Fin N, (0 : ℂ) ∉ segment ℝ (xy (γ.vert k.castSucc)) (xy (γ.vert k.succ))

private lemma segment_ne_zero {a b : ℂ} (h : 0 ∉ segment ℝ a b) (t : unitInterval) :
    Path.segment a b t ≠ 0 :=
  fun he => h (he ▸ (Path.range_segment a b ▸ Set.mem_range_self t))

-- Dividing by the initial vertex sends the edge to a segment from 1 in the slit plane,
-- where the principal argument is a continuous real lift of the relative angle.
private lemma edge_div_mem_slitPlane {a b : ℂ} (ha : a ≠ 0) (h : 0 ∉ segment ℝ a b)
    (t : unitInterval) : Path.segment a b t / a ∈ Complex.slitPlane := by
  have hb : b / a ∈ Complex.slitPlane := by
    by_contra hn
    rw [Complex.mem_slitPlane_iff, not_or] at hn
    apply h
    rw [mem_segment_iff_sameRay, zero_sub, sub_zero, SameRay.sameRay_comm,
      Complex.sameRay_iff_arg_div_eq_zero, div_neg, Complex.arg_eq_zero_iff]
    simpa using ⟨le_of_not_gt hn.1, not_ne_iff.mp hn.2⟩
  have ht := Complex.starConvex_one_slitPlane.segment_subset hb
    ((Path.range_segment 1 (b / a)) ▸ Set.mem_range_self t)
  convert ht using 1
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Complex.real_smul,
    add_div, mul_div_assoc, div_self ha, mul_one]

private def projectedAngleEdge {a b : ℂ} (h : 0 ∉ segment ℝ a b) :
    Path (a.arg : Real.Angle) (b.arg : Real.Angle) where
  toFun t := (Path.segment a b t).arg
  source' := by simp
  target' := by simp
  continuous_toFun := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (Complex.continuousAt_arg_coe_angle (segment_ne_zero h t)).comp
      (Path.segment a b).continuous.continuousAt

/-- The angle loop obtained by following the straight projected edges of the polygon in order. -/
def projectedAngleLoop {N : ℕ} (γ : AxisLoop N) (h : EdgesOffAxis γ) :
    Path (axisAngle γ 0 : Real.Angle) (axisAngle γ 0 : Real.Angle) :=
  (Path.concat (fun i => (axisAngle γ i : Real.Angle)) (fun k => projectedAngleEdge (h k))).cast
    rfl (by simp [axisAngle, γ.closed])

private lemma edge_arg_change {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (b / a).arg = wrap (b.arg - a.arg) := by
  change (b / a).arg = ((↑(b.arg - a.arg) : Real.Angle)).toReal
  rw [Real.Angle.coe_sub, ← Complex.arg_div_coe_angle hb ha, Complex.arg_coe_angle_toReal_eq_arg]

private lemma concat_apply_coe {N : ℕ} {u : Fin (N + 1) → ℝ} {v : Fin (N + 1) → Real.Angle}
    (f : (k : Fin N) → Path (u k.castSucc) (u k.succ))
    (g : (k : Fin N) → Path (v k.castSucc) (v k.succ))
    (hv : ∀ i, (u i : Real.Angle) = v i)
    (he : ∀ k t, (f k t : Real.Angle) = g k t) (t : unitInterval) :
    (Path.concat u f t : Real.Angle) = Path.concat v g t := by
  induction N generalizing t with
  | zero => simpa using hv 0
  | succ n ih =>
    erw [Path.concat_succ, Path.concat_succ, Path.trans_apply, Path.trans_apply]
    split
    · exact ih (fun k => f k.castSucc) (fun k => g k.castSucc) (fun i => hv i.castSucc)
        (fun k => he k.castSucc) _
    · exact he _ _

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- If every edge misses the axis, the continuous winding of the polygon's projected angles
equals the discrete winding of its vertex arguments. -/
theorem projectedAngleLoop_windingNumber {N : ℕ} (γ : AxisLoop N) (h : EdgesOffAxis γ) :
    (AddCircle.windingNumber (.of (.mk (projectedAngleLoop γ h))) : ℝ) = vertexArgWinding γ := by
  let θ := axisAngle γ
  let δ (k : Fin N) := wrap (θ k.succ - θ k.castSucc)
  -- Lift the vertices by accumulating the wrapped increments from the initial argument.
  let u (i : Fin (N + 1)) := θ 0 + Fin.partialSum δ i
  have hstep (k : Fin N) : u k.succ = u k.castSucc + δ k := by
    simp [u, Fin.partialSum_succ, add_assoc]
  have hu (i) : (u i : Real.Angle) = (θ i : Real.Angle) := by
    induction i using Fin.inductionOn with
    | zero => simp [u]
    | succ j ih => simp [hstep, ih, δ, wrap]
  let f (k : Fin N) : Path (u k.castSucc) (u k.succ) := {
    toFun := fun t => u k.castSucc +
      ((Path.segment (xy (γ.vert k.castSucc)) (xy (γ.vert k.succ)) t) / xy (γ.vert k.castSucc)).arg
    continuous_toFun := continuous_const.add (Complex.continuousOn_arg.comp_continuous
      ((Path.segment _ _).continuous.div_const _) (edge_div_mem_slitPlane (γ.offAxis _) (h k)))
    source' := by simp
    target' := by simp [hstep, δ, θ, axisAngle, edge_arg_change (γ.offAxis _) (γ.offAxis _)] }
  let F := Path.concat u f
  have hlift : (fun x : ℝ => (x : Real.Angle)) ∘ F = projectedAngleLoop γ h := by
    funext t
    apply concat_apply_coe f (fun k => projectedAngleEdge (h k)) hu
    intro k t
    let z := Path.segment (xy (γ.vert k.castSucc)) (xy (γ.vert k.succ)) t
    change (↑(u k.castSucc + (z / xy (γ.vert k.castSucc)).arg) : Real.Angle) = z.arg
    rw [Real.Angle.coe_add, hu, Complex.arg_div_coe_angle (segment_ne_zero (h k) t) (γ.offAxis _)]
    change (↑(xy (γ.vert k.castSucc)).arg : Real.Angle) + (_ - _) = _
    abel
  refine (AddCircle.windingNumber_eq_div (projectedAngleLoop γ h) F.toContinuousMap hlift).trans ?_
  change (F 1 - F 0) / _ = (∑ k, δ k) / _
  rw [F.target, F.source, ← sum_steps_telescope u]
  simp only [hstep, add_sub_cancel_left]

/-! ### One turn of the unit circle and its contraction off a line in four dimensions -/

/-- Point of `ℝ⁴`, coordinates `(x, y, z, w)`. -/
abbrev R4 := ℝ × ℝ × ℝ × ℝ

/-- The line `{x = y = w = 0}`. -/
def lineZ (p : R4) : Prop :=
  p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2.2 = 0

/-- The unit circle in the `xy`-plane. -/
def circleLoop (t : ℝ) : R4 :=
  (Real.cos t, Real.sin t, 0, 0)

/-- Homotopy from `circleLoop` to the constant point `(0, 0, 0, 1)`. -/
def unwind (s t : ℝ) : R4 :=
  ((1 - s) * Real.cos t, (1 - s) * Real.sin t, 0, s)

lemma circle_arg (t : ℝ) : Complex.arg (⟨Real.cos t, Real.sin t⟩ : ℂ) = wrap t := by
  rw [Complex.mk_eq_add_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_cos_add_sin_mul_I_eq_toIocMod, wrap]

/-- For `N > 0`, the lifted phases from `0` to `2π` in `N` equal steps. For `N = 0`, the
only phase is `0`. -/
def circlePhase (N : ℕ) (k : Fin (N + 1)) : ℝ := 2 * Real.pi * k.val / N

/-- One counterclockwise turn sampled in at least three equal steps has winding one. -/
theorem circlePhase_winding_one {N : ℕ} (hN : 3 ≤ N) : winding (circlePhase N) = 1 := by
  have hn : (2 : ℝ) < N := by exact_mod_cast (show 2 < N from hN)
  have hp : 0 < (N : ℝ) := by linarith
  have hwrap : wrap (2 * Real.pi / N) = 2 * Real.pi / N := by
    apply Real.Angle.toReal_coe_eq_self_iff.mpr
    constructor
    · linarith [div_pos Real.two_pi_pos hp, Real.pi_pos]
    · exact (div_le_iff₀ hp).mpr (by nlinarith [mul_lt_mul_of_pos_left hn Real.pi_pos])
  have hstep (k : Fin N) :
      wrap (circlePhase N k.succ - circlePhase N k.castSucc) = 2 * Real.pi / N := by
    have h : circlePhase N k.succ - circlePhase N k.castSucc = 2 * Real.pi / N := by
      simp only [circlePhase, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [h, hwrap]
  simp only [winding, hstep, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hp.ne', Real.pi_ne_zero]

/-- Principal argument of the first two coordinates of the unit circle. -/
def circleArg (t : ℝ) : ℝ := Complex.arg ⟨(circleLoop t).1, (circleLoop t).2.1⟩

/-- The vertex arguments of the unit circle sampled over one counterclockwise turn in at
least three equal steps have winding one. -/
theorem circleLoop_winding_one {N : ℕ} (hN : 3 ≤ N) :
    winding (fun k => circleArg (circlePhase N k)) = 1 := by
  rw [← circlePhase_winding_one hN]
  unfold winding
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [circleArg, circleLoop, circle_arg]
  let a := circlePhase N k.succ
  let b := circlePhase N k.castSucc
  change (↑(wrap a - wrap b) : Real.Angle).toReal = (↑(a - b) : Real.Angle).toReal
  exact congrArg Real.Angle.toReal (by simp [wrap])

/-- One continuous turn in the angle circle, with lift `t ↦ 2πt` on the unit interval. -/
def circleAngleLoop : Path (0 : Real.Angle) 0 := AddCircle.zsmulLoop (2 * Real.pi) 0 1

lemma circleAngleLoop_apply (t : unitInterval) :
    circleAngleLoop t = (circleArg (2 * Real.pi * t) : Real.Angle) := by
  change (↑((1 : ℤ) • ((t : ℝ) * (2 * Real.pi)) + 0) : Real.Angle) = _
  simp only [one_zsmul, add_zero, circleArg, circleLoop, circle_arg, wrap, Real.Angle.coe_toIocMod]
  rw [mul_comm (2 * Real.pi) (t : ℝ)]

/-- The continuous projected angle loop of the unit circle has winding number one. -/
theorem circleAngle_windingNumber_one :
    AddCircle.windingNumber (.of (.mk circleAngleLoop)) = 1 :=
  AddCircle.windingNumber_zsmulLoop 0 1

/-- **THEOREM**. In `ℝ⁴` the loop `(cos t, sin t, 0, 0)` around the line `{x = y = w = 0}`
is null-homotopic in the complement. The homotopy misses the line for every real parameter,
is continuous, and is `2π`-periodic in the loop coordinate. -/
theorem circleLoop_contracts_off_lineZ :
    (∀ t, unwind 0 t = circleLoop t) ∧
      (∀ t, unwind 1 t = ((0, 0, 0, 1) : R4)) ∧
      (∀ s t, ¬ lineZ (unwind s t)) ∧
      (∀ s t, unwind s (t + 2 * Real.pi) = unwind s t) ∧
      Continuous (fun st : ℝ × ℝ => unwind st.1 st.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [unwind, circleLoop, sub_zero, one_mul]
  · intro t
    simp [unwind, sub_self, zero_mul]
  · intro s t hline
    rcases hline with ⟨hx, hy, hw⟩
    simp only [unwind] at hx hy hw
    rw [hw, sub_zero, one_mul] at hx hy
    have hsq : Real.cos t ^ 2 + Real.sin t ^ 2 = 0 := by
      rw [hx, hy]
      ring
    rw [Real.cos_sq_add_sin_sq] at hsq
    exact one_ne_zero hsq
  · intro s t
    simp [unwind, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk continuous_const ?_))
    · exact (continuous_const.sub continuous_fst).mul (Real.continuous_cos.comp continuous_snd)
    · exact (continuous_const.sub continuous_fst).mul (Real.continuous_sin.comp continuous_snd)
    · exact continuous_fst

@[deprecated circleLoop_contracts_off_lineZ (since := "2026-12-11")]
alias codim_high_unwinds := circleLoop_contracts_off_lineZ

#print axioms winding_integer
#print axioms winding_stable
#print axioms plaquette_vorticity_integer
#print axioms boundary_winding_integer
#print axioms discrete_stokes_cut
#print axioms discrete_stokes
#print axioms cutField_stokes_values
#print axioms discrete_stokes_fails_on_cut
#print axioms vertexArgWinding_integer
#print axioms vertexArgWinding_stable
#print axioms projectedAngleLoop_windingNumber
#print axioms circlePhase_winding_one
#print axioms circleLoop_winding_one
#print axioms circleAngle_windingNumber_one
#print axioms circleLoop_contracts_off_lineZ

end

end Unification.CodimTwo
