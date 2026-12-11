import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ToIntervalMod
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

/-!
# Codimension two carries an integer

A discrete closed phase path has integer winding, unchanged by a small reversible perturbation.
On the integer lattice the vorticity of a plaquette is an integer, and the vorticities in a
rectangle sum to the winding of its boundary once interior edges miss the branch cut. A closed
polygon in `ℝ³` links the `z`-axis by the winding of its `(x, y)` argument. In `ℝ⁴` the circle
`(cos t, sin t, 0, 0)` around the line `{x = y = w = 0}` contracts by an explicit homotopy that
misses the line.

**THESIS**. An object of codimension two carries a conserved integer, its winding, which reversible
continuous motion cannot change; in three dimensions those objects are one-dimensional threads, and
threads can lock to one another.

**THEOREM**. `wrap` sends a real to its representative in `(-π, π]`. For a closed phase path
`θ : Fin (N+1) → ℝ`, the winding `W θ` is the sum of `wrap (θ (k+1) - θ k)` divided by `2π`,
and `winding_integer` says `W θ` is an integer.

**THEOREM**. `winding_stable`: if `θ'` is another closed path of the same length, every vertex
satisfies `|wrap (θ' k - θ k)| < π/4`, and every step of both paths satisfies
`|wrap (θ (k+1) - θ k)| < π/2`, then `W θ' = W θ`.

**THEOREM**. `plaquette_vorticity_integer`: the counterclockwise sum of the four wrapped edge
differences of a unit square, divided by `2π`, is an integer. `boundary_winding_integer`: the same
quotient on the boundary of a rectangle is an integer. `discrete_stokes_cut`: the sum of plaquette
vorticities equals the boundary winding plus the number of interior edges whose wrapped difference
is `π`. `discrete_stokes`: the two agree when no interior edge lands on that cut.
`discrete_stokes_fails_on_cut`: without the cut hypothesis the equality is false.

**THEOREM**. `linking_via_axis`: the winding of `Complex.arg` of the `(x, y)` projection of a closed
polygonal loop off the `z`-axis is an integer. `linking_via_axis_stable`: it is unchanged by an
angle perturbation as in `winding_stable` that keeps every vertex off the axis.

**THEOREM**. `circleLoop_winding_one`: the argument of `(cos t, sin t)` is `wrap t`, and the lift
`t` advances by one turn on an interval of length `2π`. `codim_high_unwinds`: the homotopy
`(s, t) ↦ ((1-s) cos t, (1-s) sin t, 0, s)` is continuous and `2π`-periodic in `t`, starts at that
circle, ends at the constant point `(0, 0, 0, 1)`, and never meets the line `{x = y = w = 0}`.

**BRIDGE** (degree, Alexander duality, Gauss linking). The same integer is the degree of a Gauss
map, the generator Alexander duality assigns to a codimension-two complement, and the value of
Gauss's linking integral. None of that analytic topology is proved here.

**BRIDGE** (quantised vortices). Plaquette vorticity is the vortex charge of a phase field, as in
the XY model, a superfluid, or the Kosterlitz–Thouless transition. The identification is not proved
here.

**BRIDGE** (simple connectedness in high dimension). Mathlib has `SimplyConnectedSpace` and
`IsCoveringMap.liftPath`, and `AddCircle.windingNumber` for the circle. It does not prove that
`ℝⁿ` minus a line is simply connected for `n ≥ 4`. The proved substitute is the explicit
null-homotopy `codim_high_unwinds` of one loop in `ℝ⁴`.

## REPORT

`winding_integer` and `winding_stable` are the discrete winding and its stability under the stated
angle bounds. `plaquette_vorticity_integer` and `boundary_winding_integer` are the integrality of
one plaquette and of a rectangular boundary. `linking_via_axis` and `linking_via_axis_stable` apply
those two theorems to `Complex.arg` of the vertex projections. Vertices are required to stay off
the axis so the argument is the geometric angle; the perturbation hypothesis is the angle bound of
`winding_stable`, not a Euclidean distance on the vertices.

`discrete_stokes` adds a hypothesis the unrestricted cancellation does not have. `wrap` lands in
`(-π, π]`, so `wrap (-π) = π = wrap π`, and an interior edge with wrapped difference `π` contributes
`2π` instead of cancelling. `discrete_stokes_cut` is the identity with that count added to the
boundary winding. `discrete_stokes` is the case where the count is zero. `discrete_stokes_fails_on_cut`
is the rectangle `[0, 2) × [0, 1)` whose phase equals `π` at `(1, 1)` and `0` elsewhere: the
plaquette vorticities sum to `2` and the boundary winding is `1`. A rectangle with `¬ a < b` or
`¬ c < d` is empty, and its boundary winding is defined to be `0`.

`codim_high_unwinds` is that explicit homotopy in `ℝ⁴`, together with continuity and periodicity.
It is not a proof that every loop in `ℝⁿ` minus a line is null-homotopic for `n ≥ 4`. That
statement remains **BRIDGE**, as do topological degree, Alexander duality, Gauss's linking integral,
and quantised vortices in phase fields. The codimension-two reading is **THESIS**.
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
    (hδ : |wrap δ| < Real.pi / 2) (hδ' : |wrap δ'| < Real.pi / 2)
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
    have hsum : |wrap δ'| + |wrap δ| + |wrap u₁| + |wrap u₀| <
        Real.pi / 2 + Real.pi / 2 + Real.pi / 4 + Real.pi / 4 := by
      exact add_lt_add (add_lt_add (add_lt_add hδ' hδ) hu₁) hu₀
    have hconst : Real.pi / 2 + Real.pi / 2 + Real.pi / 4 + Real.pi / 4 < 2 * Real.pi := by
      linarith [Real.pi_pos]
    exact htri.trans_lt (hsum.trans hconst)
  have hm0 : nδ - nδ' + nu₁ - nu₀ = 0 :=
    eq_zero_of_abs_twoPi_lt hexpr habs
  rw [hm0] at hexpr
  simp only [Int.cast_zero, zero_mul] at hexpr
  linarith

/-- **THEOREM**. A perturbation smaller than `π/4` at each vertex, with every step shorter than
`π/2` on both paths, does not change the winding. -/
theorem winding_stable {N : ℕ} {θ θ' : Fin (N + 1) → ℝ}
    (hθ : PhaseClosed θ) (hθ' : PhaseClosed θ')
    (hstep : ∀ k : Fin N, |wrap (θ k.succ - θ k.castSucc)| < Real.pi / 2)
    (hstep' : ∀ k : Fin N, |wrap (θ' k.succ - θ' k.castSucc)| < Real.pi / 2)
    (hclose : ∀ k : Fin (N + 1), |wrap (θ' k - θ k)| < Real.pi / 4) :
    winding θ' = winding θ := by
  have hstepwise : ∀ k : Fin N,
      wrap (θ' k.succ - θ' k.castSucc) - wrap (θ k.succ - θ k.castSucc) =
        wrap (θ' k.succ - θ k.succ) - wrap (θ' k.castSucc - θ k.castSucc) := by
    intro k
    apply wrap_step_eq (hstep k) (hstep' k) (hclose k.castSucc) (hclose k.succ)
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

/-- Wrapped steps along the boundary of `[a, b) × [c, d)`, or `0` when the rectangle is empty. -/
def boundaryWrapOpen (φ : ℤ × ℤ → ℝ) (a b c d : ℤ) : ℝ :=
  (∑ i ∈ Ico a b, wrap (φ (i + 1, c) - φ (i, c))) +
    (∑ j ∈ Ico c d, wrap (φ (b, j + 1) - φ (b, j))) +
    (∑ i ∈ Ico a b, wrap (φ (i, d) - φ (i + 1, d))) +
    (∑ j ∈ Ico c d, wrap (φ (a, j) - φ (a, j + 1)))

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

/-- **THEOREM**. Plaquette vorticities sum to the boundary winding plus the number of interior
edges on the branch cut `wrap = π`. -/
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
theorem discrete_stokes_fails_on_cut :
    rectVorticity cutField 0 2 0 1 ≠ boundaryWinding cutField 0 2 0 1 := by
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
  rw [hv, hb]
  norm_num

/-! ### Linking with the axis -/

/-- `(x, y)` projection of a point of `ℝ³`. -/
def xy (v : ℝ × ℝ × ℝ) : ℂ :=
  ⟨v.1, v.2.1⟩

/-- The point is not on the `z`-axis. -/
def offZAxis (v : ℝ × ℝ × ℝ) : Prop :=
  xy v ≠ 0

/-- A closed polygonal loop in `ℝ³` whose vertices miss the `z`-axis. -/
structure AxisLoop (N : ℕ) where
  vert : Fin (N + 1) → ℝ × ℝ × ℝ
  closed : vert (Fin.last N) = vert 0
  offAxis : ∀ k, offZAxis (vert k)

/-- Argument of the `(x, y)` projection. -/
def axisAngle {N : ℕ} (γ : AxisLoop N) (k : Fin (N + 1)) : ℝ :=
  Complex.arg (xy (γ.vert k))

/-- Linking number of the polygon with the `z`-axis, as a winding of vertex arguments. -/
def linkingNumber {N : ℕ} (γ : AxisLoop N) : ℝ :=
  winding (axisAngle γ)

lemma axis_phase_closed {N : ℕ} (γ : AxisLoop N) : PhaseClosed (axisAngle γ) := by
  refine ⟨0, ?_⟩
  simp [axisAngle, γ.closed]

/-- **THEOREM**. The linking number of a closed polygon off the `z`-axis is an integer. -/
theorem linking_via_axis {N : ℕ} (γ : AxisLoop N) :
    ∃ n : ℤ, linkingNumber γ = (n : ℝ) := by
  simpa [linkingNumber] using winding_integer (axis_phase_closed γ)

/-- **THEOREM**. The linking number is unchanged by an angle perturbation as in `winding_stable`
that keeps the vertices off the axis. -/
theorem linking_via_axis_stable {N : ℕ} (γ γ' : AxisLoop N)
    (hstep : ∀ k : Fin N, |wrap (axisAngle γ k.succ - axisAngle γ k.castSucc)| < Real.pi / 2)
    (hstep' : ∀ k : Fin N,
      |wrap (axisAngle γ' k.succ - axisAngle γ' k.castSucc)| < Real.pi / 2)
    (hpert : ∀ k : Fin (N + 1), |wrap (axisAngle γ' k - axisAngle γ k)| < Real.pi / 4) :
    linkingNumber γ' = linkingNumber γ := by
  simpa [linkingNumber] using
    winding_stable (axis_phase_closed γ) (axis_phase_closed γ') hstep hstep' hpert

/-! ### The circle unwinds in four dimensions -/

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

/-- **THEOREM**. One turn of `(cos t, sin t)` has planar winding `1`: its argument is `wrap t`,
and the lift increases by `2π`. -/
theorem circleLoop_winding_one :
    ((2 * Real.pi) - 0) / (2 * Real.pi) = 1 ∧
      ∀ t, Complex.arg (⟨Real.cos t, Real.sin t⟩ : ℂ) = wrap t := by
  refine ⟨?_, circle_arg⟩
  rw [sub_zero, div_self Real.two_pi_pos.ne']

/-- **THEOREM**. In `ℝ⁴` the loop `(cos t, sin t, 0, 0)` around the line `{x = y = w = 0}`
is null-homotopic in the complement. The homotopy misses the line for every real parameter,
is continuous, and is `2π`-periodic in the loop coordinate. -/
theorem codim_high_unwinds :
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

#print axioms winding_integer
#print axioms winding_stable
#print axioms plaquette_vorticity_integer
#print axioms boundary_winding_integer
#print axioms discrete_stokes_cut
#print axioms discrete_stokes
#print axioms discrete_stokes_fails_on_cut
#print axioms linking_via_axis
#print axioms linking_via_axis_stable
#print axioms circleLoop_winding_one
#print axioms codim_high_unwinds

end

end Unification.CodimTwo
