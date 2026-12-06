import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Box Isoperimetric Form `S² / (16 V)` and Dimensional Record Counts

This module formalizes the closed geometric form of OpenAI's exact rectangular
matrix-multiplication exponent and compares its `d`-cube generalization against
the scaling exponents observed in `d`-dimensional turbulence records.

## Upstream Source Attribution
- Rectangular matrix-multiplication exponent formula:
  OpenAI, *The matrix multiplication exponent is nine fourths* and
  *Euclidean geometry in the asymptotic spectrum of tensors* (24 November 2026),
  `https://github.com/openai/math` (Apache-2.0 license, unrefereed preprints;
  `lean/docs/107.md`, `lean/ComparatorChallenges/MatrixExponent.lean:121–131`,
  `lean/OAI/LinearAlgebra/MatrixExponent/Rectangle/Model.lean`).
  For positive weights `(a, b, c)` sorted as `x ≥ y ≥ z > 0`,
  `ω(a, b, c) = x + y + (max ((x + y) * z - x * y) 0)² / (4 * x * y * z)`.

## Mandatory Framing (Whole → Record) and Epistemic Status
- **PROVED THEOREMS (pure algebra and real analysis; standard Lean axioms
  `propext`, `Classical.choice`, `Quot.sound` only):**
  - **Part (a):** In the active regime `(x + y) * z ≥ x * y` for positive sorted
    weights `x, y, z > 0`, OpenAI's rectangular formula simplifies identically to
    `(x * y + y * z + z * x)² / (4 * x * y * z) = S² / (16 * V)` for a box with
    sides `(x, y, z)`, surface area `S = 2 * (x * y + y * z + z * x)`, and volume
    `V = x * y * z` (`rectOmegaSorted_active_eq_boxForm3`, `rectOmega_active_eq_boxForm3`).
    In the inactive regime `(x + y) * z ≤ x * y`, it equals the output/flattening
    floor `x + y` (`rectOmegaSorted_inactive`, `rectOmega_inactive`).
    For a scaled `d`-cube of side `λ > 0`, `S_d(λ)² / (16 * V_d(λ)) = (d² / 4) * λ^(d - 2)`,
    which is positively homogeneous of degree `1` in `λ` **if and only if `d = 3`**
    (`scaledCubeBoxForm_homogeneous_deg_one_iff`).
  - **Part (b):** Defining the unit `d`-cube isoperimetric exponent
    `cubeBoxExp d = S² / (16 * V) = d² / 4`, the K41 `d`-family `k41Exp d = 3 * d / 4`,
    and the 2D direct-enstrophy-cascade hypothesis `TwoDEnstrophyHypothesis`
    (Kraichnan 1967, `doi:10.1063/1.1762301`; Kraichnan 1971,
    `doi:10.1017/S0022112071001216`; Constantin–Foias–Temam 1988,
    `doi:10.1016/0167-2789(88)90022-X`, with logarithmic correction leaving the
    power-law exponent invariant, `log_correction_preserves_exponent`):
    - `cubeBoxExp d = k41Exp d ↔ d = 0 ∨ d = 3` (`cubeBoxExp_eq_k41Exp_iff`),
    - The piecewise turbulence exponent (`2D` enstrophy value at `d = 2`, K41
      value elsewhere) agrees with `cubeBoxExp d` at both `d = 2` (both `1`) and
      `d = 3` (both `9 / 4`), and in fact iff `d ∈ {0, 2, 3}`
      (`turbulencePiecewiseExp_eq_cubeBoxExp_at_two_and_three`,
      `turbulencePiecewiseExp_eq_cubeBoxExp_iff`).
  - **Part (c):** For the `(1, 1, t)` slice (`0 < t ≤ 1`), the active branch equals
    `(2 * t + 1)² / (4 * t) = 2 + (2 * t - 1)² / (4 * t)`, the inactive plateau
    equals `2` for `0 < t ≤ 1 / 2`, and the strict switch-on occurs at `t = 1 / 2`,
    matching OpenAI's exact dual exponent `α = 1 / 2`
    (`rectSlice_active`, `rectSlice_inactive`, `rectSlice_strict_gt_two_iff`,
    `rectSlice_dual_isGreatest`).
  - **Part (d) Countermodels:** At `d = 4`, K41 gives `3` whereas the 4-cube box
    form gives `4` (`countermodel_d4_diff`); in fact `k41Exp d < cubeBoxExp d`
    for every `d ≥ 4` (`countermodel_d_ge_4`), and the *a priori* 2D Grashof
    bound `G^(2/3)` under `G ~ Re²` gives exponent `4 / 3 > 1 = cubeBoxExp 2`
    (`countermodel_grashof_2d_exceeds_boxForm`).

- **CONJECTURE (Physics identification — NOT proved in Lean):**
  *Direction is strictly whole → record: the upstream whole has no spatial
  dimension; OpenAI's `ω` is the asymptotic rank cost of the whole's trilinear
  computation `tr(ABC)` (three index sets), and a turbulent flow's cell count is
  hypothesized to be the shadow of that computation registered on a `d`-dimensional
  record. Identifying the three index
  weights `(a, b, c)` of `tr(ABC)` with the axes of our 3D record, identifying
  the base size `N` with `Re`, or reading the `(1, 1, t)` threshold `t = 1 / 2`
  as a quasi-2D thin-layer constraint threshold are all physical **CONJECTURES**.
  Fluid-mechanics exponents enter only as empirical/PDE record data via explicit
  hypothesis structures, never as the upstream mechanism.*
-/

namespace Unification.BoxForm

open Filter Topology

/-! ## Part (a): Closed Geometric Form of OpenAI's Rectangular Exponent -/

section RectangularBoxForm

/-- OpenAI's rectangular matrix-multiplication exponent formula evaluated on
    sorted positive weights `x ≥ y ≥ z > 0`
    (`github.com/openai/math`, Apache-2.0, `lean/docs/107.md`,
    `ComparatorChallenges/MatrixExponent.lean:121–131`). -/
noncomputable def rectOmegaSorted (x y z : ℝ) : ℝ :=
  x + y + (max ((x + y) * z - x * y) 0) ^ 2 / (4 * x * y * z)

/-- OpenAI's rectangular matrix-multiplication exponent formula on arbitrary
    positive real weights `(a, b, c)`, sorting them into descending order
    `x ≥ y ≥ z` before applying `rectOmegaSorted`
    (`github.com/openai/math`, Apache-2.0, `ComparatorChallenges/MatrixExponent.lean:128–131`). -/
noncomputable def rectOmega (a b c : ℝ) : ℝ :=
  let x := max a (max b c)
  let z := min a (min b c)
  let y := a + b + c - x - z
  rectOmegaSorted x y z

/-- Surface area `S = 2 (a b + b c + c a)` of a 3-box with side lengths `a, b, c`. -/
def boxSurface3 (a b c : ℝ) : ℝ :=
  2 * (a * b + b * c + c * a)

/-- Volume `V = a b c` of a 3-box with side lengths `a, b, c`. -/
def boxVolume3 (a b c : ℝ) : ℝ :=
  a * b * c

/-- The closed geometric box isoperimetric form `S² / (16 V)` for a 3-box
    with side lengths `(a, b, c)`. -/
noncomputable def boxForm3 (a b c : ℝ) : ℝ :=
  (boxSurface3 a b c) ^ 2 / (16 * boxVolume3 a b c)

/-- Algebraic simplification: `S² / (16 V) = (a b + b c + c a)² / (4 a b c)`. -/
theorem boxForm3_eq (a b c : ℝ) :
    boxForm3 a b c = (a * b + b * c + c * a) ^ 2 / (4 * a * b * c) := by
  unfold boxForm3 boxSurface3 boxVolume3
  have h1 : (2 * (a * b + b * c + c * a)) ^ 2 = 4 * (a * b + b * c + c * a) ^ 2 := by ring
  have h2 : 16 * (a * b * c) = 4 * (4 * a * b * c) := by ring
  rw [h1, h2]
  exact mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)

/-- Core algebraic identity: for positive reals `x, y, z > 0`,
    `x + y + ((x + y) z - x y)² / (4 x y z) = (x y + y z + z x)² / (4 x y z)`. -/
theorem active_algebraic_identity {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x + y + ((x + y) * z - x * y) ^ 2 / (4 * x * y * z) =
      (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) := by
  have hden : 4 * x * y * z ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- **Part (a), active regime (sorted):** For positive reals `x, y, z > 0`
    satisfying the active-regime threshold `(x + y) * z ≥ x * y`, OpenAI's
    rectangular formula equals `(x y + y z + z x)² / (4 x y z)`. -/
theorem rectOmegaSorted_active {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hact : x * y ≤ (x + y) * z) :
    rectOmegaSorted x y z = (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) := by
  unfold rectOmegaSorted
  rw [max_eq_left (sub_nonneg.mpr hact)]
  exact active_algebraic_identity hx hy hz

/-- **Part (a), box form (sorted active regime):** In the active regime
    `(x + y) * z ≥ x * y`, `rectOmegaSorted x y z = S² / (16 V) = boxForm3 x y z`. -/
theorem rectOmegaSorted_active_eq_boxForm3 {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hact : x * y ≤ (x + y) * z) :
    rectOmegaSorted x y z = boxForm3 x y z := by
  rw [rectOmegaSorted_active hx hy hz hact, boxForm3_eq]

/-- **Part (a), inactive regime (sorted):** When `(x + y) * z ≤ x * y`, the
    excess vanishes and `rectOmegaSorted x y z = x + y` (the output/flattening floor). -/
theorem rectOmegaSorted_inactive {x y z : ℝ} (hinact : (x + y) * z ≤ x * y) :
    rectOmegaSorted x y z = x + y := by
  unfold rectOmegaSorted
  rw [max_eq_right (sub_nonpos.mpr hinact)]
  ring

/-- Helper: sorting `(a, b, c)` into `(x, y, z)` preserves the elementary symmetric
    polynomials `x y + y z + z x` and `x y z`, as well as strict positivity. -/
private lemma sorted_triple_props (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let x := max a (max b c)
    let z := min a (min b c)
    let y := a + b + c - x - z
    0 < x ∧ 0 < y ∧ 0 < z ∧
      x * y + y * z + z * x = a * b + b * c + c * a ∧
      x * y * z = a * b * c := by
  dsimp only
  set x := max a (max b c) with hx_def
  set z := min a (min b c) with hz_def
  set y := a + b + c - x - z with hy_def
  have hcases :
      (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
      (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
      (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) := by
    rcases le_total a b with hab | hba <;>
      rcases le_total b c with hbc | hcb <;>
      rcases le_total a c with hac | hca
    · -- a ≤ b ≤ c
      right; right; right; right; right
      have hx : x = c := by rw [hx_def, max_eq_right hbc, max_eq_right hac]
      have hz : z = a := by rw [hz_def, min_eq_left hbc, min_eq_left hab]
      exact ⟨hx, by rw [hy_def, hx, hz]; ring, hz⟩
    · -- a ≤ b ≤ c ≤ a ⇒ a = b = c
      left
      have heq1 : a = b := by linarith
      have heq2 : b = c := by linarith
      have hx : x = a := by rw [hx_def, ← heq2, ← heq1, max_self, max_self]
      have hz : z = c := by rw [hz_def, ← heq2, ← heq1, min_self, min_self]
      exact ⟨hx, by rw [hy_def, hx, hz]; linarith, hz⟩
    · -- a ≤ c ≤ b
      right; right; right; left
      have hx : x = b := by rw [hx_def, max_eq_left hcb, max_eq_right hab]
      have hz : z = a := by rw [hz_def, min_eq_right hcb, min_eq_left hac]
      exact ⟨hx, by rw [hy_def, hx, hz]; ring, hz⟩
    · -- c ≤ a ≤ b
      right; right; left
      have hx : x = b := by rw [hx_def, max_eq_left hcb, max_eq_right hab]
      have hz : z = c := by rw [hz_def, min_eq_right hcb, min_eq_right hca]
      exact ⟨hx, by rw [hy_def, hx, hz]; ring, hz⟩
    · -- b ≤ a ≤ c
      right; right; right; right; left
      have hx : x = c := by rw [hx_def, max_eq_right hbc, max_eq_right hac]
      have hz : z = b := by rw [hz_def, min_eq_left hbc, min_eq_right hba]
      exact ⟨hx, by rw [hy_def, hx, hz]; ring, hz⟩
    · -- b ≤ c ≤ a
      right; left
      have hx : x = a := by rw [hx_def, max_eq_right hbc, max_eq_left hca]
      have hz : z = b := by rw [hz_def, min_eq_left hbc, min_eq_right hba]
      exact ⟨hx, by rw [hy_def, hx, hz]; ring, hz⟩
    · -- c ≤ b ≤ a ≤ c ⇒ a = b = c
      left
      have heq1 : a = b := by linarith
      have heq2 : b = c := by linarith
      have hx : x = a := by rw [hx_def, ← heq2, ← heq1, max_self, max_self]
      have hz : z = c := by rw [hz_def, ← heq2, ← heq1, min_self, min_self]
      exact ⟨hx, by rw [hy_def, hx, hz]; linarith, hz⟩
    · -- c ≤ b ≤ a
      left
      have hx : x = a := by rw [hx_def, max_eq_left hcb, max_eq_left hba]
      have hz : z = c := by rw [hz_def, min_eq_right hcb, min_eq_right hca]
      exact ⟨hx, by rw [hy_def, hx, hz]; ring, hz⟩
  rcases hcases with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
      ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;>
    rw [hx, hy, hz] <;>
    exact ⟨by assumption, by assumption, by assumption, by ring, by ring⟩

/-- **Part (a), unsorted active regime:** For any positive reals `a, b, c > 0`
    whose sorted weights `(x, y, z)` lie in the active regime `x * y ≤ (x + y) * z`,
    `rectOmega a b c = boxForm3 a b c = (a b + b c + c a)² / (4 a b c)`. -/
theorem rectOmega_active_eq_boxForm3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hact :
      let x := max a (max b c)
      let z := min a (min b c)
      let y := a + b + c - x - z
      x * y ≤ (x + y) * z) :
    rectOmega a b c = boxForm3 a b c := by
  have ⟨hx, hy, hz, hsym2, hsym3⟩ := sorted_triple_props a b c ha hb hc
  unfold rectOmega
  rw [rectOmegaSorted_active hx hy hz hact, boxForm3_eq]
  have h4 : 4 * max a (max b c) * (a + b + c - max a (max b c) - min a (min b c)) *
      min a (min b c) = 4 * a * b * c := by
    calc
      4 * max a (max b c) * (a + b + c - max a (max b c) - min a (min b c)) *
          min a (min b c)
          = 4 * (max a (max b c) * (a + b + c - max a (max b c) - min a (min b c)) *
              min a (min b c)) := by ring
      _ = 4 * (a * b * c) := by rw [hsym3]
      _ = 4 * a * b * c := by ring
  rw [hsym2, h4]

/-- **Part (a), unsorted inactive regime:** When the sorted weights `(x, y, z)`
    satisfy `(x + y) * z ≤ x * y`, `rectOmega a b c` equals `x + y`. -/
theorem rectOmega_inactive {a b c : ℝ}
    (hinact :
      let x := max a (max b c)
      let z := min a (min b c)
      let y := a + b + c - x - z
      (x + y) * z ≤ x * y) :
    rectOmega a b c =
      max a (max b c) + (a + b + c - max a (max b c) - min a (min b c)) := by
  unfold rectOmega
  exact rectOmegaSorted_inactive hinact

/-- Square (unit-cube) case: `rectOmega 1 1 1 = 9 / 4` and `boxForm3 1 1 1 = 9 / 4`. -/
theorem rectOmega_unit_cube : rectOmega 1 1 1 = (9 : ℝ) / 4 ∧ boxForm3 1 1 1 = (9 : ℝ) / 4 := by
  have h1 : rectOmega 1 1 1 = boxForm3 1 1 1 := by
    apply rectOmega_active_eq_boxForm3 (by norm_num) (by norm_num) (by norm_num)
    norm_num
  have h2 : boxForm3 1 1 1 = (9 : ℝ) / 4 := by
    rw [boxForm3_eq]
    norm_num
  exact ⟨h1.trans h2, h2⟩

/-- **Homogeneity diagnostic across dimensions:** For a `d`-cube of side `λ > 0`,
    surface area `S_d(λ) = 2 d λ^(d - 1)` and volume `V_d(λ) = λ^d`, so the box
    isoperimetric form `S_d(λ)² / (16 V_d(λ))` scales as `(d² / 4) * λ^(d - 2)`. -/
noncomputable def scaledCubeBoxForm (d : ℕ) (lam : ℝ) : ℝ :=
  (2 * (d : ℝ) * lam ^ ((d : ℝ) - 1)) ^ 2 / (16 * lam ^ (d : ℝ))

theorem scaledCubeBoxForm_eq (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    scaledCubeBoxForm d lam = ((d : ℝ) ^ 2 / 4) * lam ^ ((d : ℝ) - 2) := by
  unfold scaledCubeBoxForm
  have hpow : (lam ^ ((d : ℝ) - 1)) ^ 2 / lam ^ (d : ℝ) = lam ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast (lam ^ ((d : ℝ) - 1)) 2, ← Real.rpow_mul hlam.le,
      ← Real.rpow_sub hlam]
    congr 1
    ring
  calc
    (2 * (d : ℝ) * lam ^ ((d : ℝ) - 1)) ^ 2 / (16 * lam ^ (d : ℝ))
        = ((d : ℝ) ^ 2 / 4) * ((lam ^ ((d : ℝ) - 1)) ^ 2 / lam ^ (d : ℝ)) := by ring
    _ = ((d : ℝ) ^ 2 / 4) * lam ^ ((d : ℝ) - 2) := by rw [hpow]

/-- Positive homogeneity of degree `1` in the leg weight scale `λ` (required for
    any asymptotic tensor rank exponent `ω(λ a) = λ ω(a)`) holds for the `d`-cube
    box form **if and only if `d = 3`** (for positive dimension `d ≥ 1`). -/
theorem scaledCubeBoxForm_homogeneous_deg_one_iff {d : ℕ} (hd : 1 ≤ d) :
    (∀ lam : ℝ, 0 < lam → scaledCubeBoxForm d lam = lam * scaledCubeBoxForm d 1) ↔ d = 3 := by
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    rw [scaledCubeBoxForm_eq d (by norm_num : (0 : ℝ) < 2),
      scaledCubeBoxForm_eq d (by norm_num : (0 : ℝ) < 1)] at h2
    simp only [Real.one_rpow, mul_one] at h2
    have hd_pos : (0 : ℝ) < (d : ℝ) ^ 2 / 4 := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    have hpow_eq : (2 : ℝ) ^ ((d : ℝ) - 2) = (2 : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have hmul : ((d : ℝ) ^ 2 / 4) * (2 : ℝ) ^ ((d : ℝ) - 2) = ((d : ℝ) ^ 2 / 4) * 2 := by
        linarith
      exact mul_left_cancel₀ hd_pos.ne' hmul
    have hlog := congrArg Real.log hpow_eq
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp : (d : ℝ) - 2 = 1 := mul_right_cancel₀ hlog2_pos.ne' hlog
    have hd3 : (d : ℝ) = 3 := by linarith
    exact_mod_cast hd3
  · rintro rfl lam hlam
    rw [scaledCubeBoxForm_eq 3 hlam, scaledCubeBoxForm_eq 3 (by norm_num : (0 : ℝ) < 1)]
    norm_num
    ring

end RectangularBoxForm

/-! ## Part (b): The `d`-Cube Box Form vs. K41 and 2D Enstrophy Exponents -/

section DimensionalFamilies

/-- Surface area `S_d = 2 d` of the unit `d`-cube `[0, 1]^d`. -/
def unitCubeSurface (d : ℝ) : ℝ := 2 * d

/-- Volume `V_d = 1` of the unit `d`-cube `[0, 1]^d`. -/
def unitCubeVolume : ℝ := 1

/-- The `d`-cube isoperimetric box exponent `S_d² / (16 V_d) = d² / 4`.
    CONJECTURE (physics reading): evaluating this at leg count `d` models the
    record's cell-count exponent as the shadow of an upstream tensor computation. -/
noncomputable def cubeBoxExp (d : ℝ) : ℝ :=
  (unitCubeSurface d) ^ 2 / (16 * unitCubeVolume)

theorem cubeBoxExp_eq (d : ℝ) : cubeBoxExp d = d ^ 2 / 4 := by
  unfold cubeBoxExp unitCubeSurface unitCubeVolume
  ring

/-- The Kolmogorov 1941 (K41) forward-energy-cascade cell-count exponent
    `3 d / 4` in `d` spatial dimensions (Kolmogorov 1941, `doi:10.1098/rspa.1991.0075`;
    Landau–Lifshitz 1987, `doi:10.1016/B978-0-08-033933-7.50011-8`). -/
noncomputable def k41Exp (d : ℝ) : ℝ := 3 * d / 4

/-- **Part (b), uniqueness on the K41 family (real `d`):**
    `d² / 4 = 3 d / 4 ↔ d = 0 ∨ d = 3`. -/
theorem cubeBoxExp_eq_k41Exp_iff (d : ℝ) :
    cubeBoxExp d = k41Exp d ↔ d = 0 ∨ d = 3 := by
  rw [cubeBoxExp_eq, k41Exp]
  constructor
  · intro h
    have hfac : d * (d - 3) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | h3
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- **Part (b), uniqueness on the K41 family (natural `d`):**
    `cubeBoxExp d = k41Exp d ↔ d = 0 ∨ d = 3`. -/
theorem cubeBoxExp_eq_k41Exp_nat_iff (d : ℕ) :
    cubeBoxExp (d : ℝ) = k41Exp (d : ℝ) ↔ d = 0 ∨ d = 3 := by
  rw [cubeBoxExp_eq_k41Exp_iff]
  constructor
  · rintro (h0 | h3)
    · left; exact_mod_cast h0
    · right; exact_mod_cast h3
  · rintro (rfl | rfl)
    · left; norm_num
    · right; norm_num

/-- Hypothesis structure recording the 2D direct-enstrophy-cascade scaling data
    from the 2D turbulence literature:
    - Kraichnan (1967), *Phys. Fluids* 10, 1417–1423 (`doi:10.1063/1.1762301`);
    - Leith (1968), *Phys. Fluids* 11, 671–672 (`doi:10.1063/1.1691968`);
    - Batchelor (1969), *Phys. Fluids* 12, II-233–II-239 (`doi:10.1063/1.1692443`);
    - Kraichnan (1971), *J. Fluid Mech.* 47, 525–535 (`doi:10.1017/S0022112071001216`)
      (log correction `E(k) ~ η^(2/3) k^(-3) (ln(k/k_1))^(-1/3)`, leaving the
      power-law exponent unchanged);
    - Constantin, Foias & Temam (1988), *Physica D* 30, 284–296
      (`doi:10.1016/0167-2789(88)90022-X`), dissipation-scale bound
      `d(A) ≤ c (L / ℓ_η)² (1 + ln (L / ℓ_η))^(1/3)` evaluated at `η ~ U³ / L³`. -/
structure TwoDEnstrophyHypothesis where
  /-- Per-axis Kraichnan dissipation wavenumber exponent `α_2D` in `k_η L ~ Re^(α_2D)`. -/
  cutoffExp : ℝ
  /-- Power-law exponent `α_2D = 1 / 2` from `k_η = (η / ν³)^(1/6)` with `η ~ U³ / L³`. -/
  hCutoff : cutoffExp = 1 / 2
  /-- Power of the logarithmic correction `(ln Re)^γ` in `N_2D ~ Re^(2 α_2D) (ln Re)^γ`
      (`γ = 1 / 3` in Kraichnan 1971 and Constantin–Foias–Temam 1988; `γ = 0` in Kraichnan 1967). -/
  logCorrPower : ℝ
  /-- Citation tag recording the primary source for the hypothesis. -/
  source : String

/-- Canonical witness for the Kraichnan (1967, 1971) / Constantin–Foias–Temam (1988)
    2D direct-enstrophy-cascade scaling hypothesis (`k_η L ~ Re^(1/2) (ln Re)^(1/6)`,
    `N_2D ~ Re^1 (ln Re)^(1/3)`). -/
noncomputable def kraichnanEnstrophyHypothesis : TwoDEnstrophyHypothesis where
  cutoffExp := 1 / 2
  hCutoff := rfl
  logCorrPower := 1 / 3
  source :=
    "Kraichnan 1967 (doi:10.1063/1.1762301); Kraichnan 1971 (doi:10.1017/S0022112071001216); " ++
    "Constantin-Foias-Temam 1988 (doi:10.1016/0167-2789(88)90022-X)"

/-- The 2D enstrophy family cell-count exponent `d * cutoffExp` (giving `2 * (1/2) = 1`
    at `d = 2`). -/
def enstrophyCellExp (h : TwoDEnstrophyHypothesis) (d : ℕ) : ℝ :=
  (d : ℝ) * h.cutoffExp

theorem enstrophyCellExp_two (h : TwoDEnstrophyHypothesis) :
    enstrophyCellExp h 2 = 1 := by
  unfold enstrophyCellExp
  rw [h.hCutoff]
  norm_num

/-- **Logarithmic correction invariance (Part A §1.2):** For any power-law exponent
    `p` and any logarithmic correction power `γ` (such as `p = 1`, `γ = 1 / 3` in
    Kraichnan 1971 and Constantin–Foias–Temam 1988), multiplying `Re^p` by
    `(ln Re)^γ` leaves the asymptotic power-law exponent unchanged:
    `ln(Re^p * (ln Re)^γ) / ln Re → p` as `Re → ∞`. -/
theorem log_correction_preserves_exponent (p γ : ℝ) :
    Tendsto (fun Re : ℝ => Real.log (Re ^ p * (Real.log Re) ^ γ) / Real.log Re)
      atTop (𝓝 p) := by
  have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    exact h.congr (fun x => by rw [Real.rpow_one])
  have hcomp : Tendsto (fun Re : ℝ => Real.log (Real.log Re) / Real.log Re) atTop (𝓝 0) :=
    hlog_div.comp Real.tendsto_log_atTop
  have hlim : Tendsto (fun Re : ℝ => p + γ * (Real.log (Real.log Re) / Real.log Re))
      atTop (𝓝 p) := by
    have hmul : Tendsto (fun Re : ℝ => γ * (Real.log (Real.log Re) / Real.log Re))
        atTop (𝓝 (γ * 0)) := hcomp.const_mul γ
    rw [mul_zero] at hmul
    simpa [add_zero] using hmul.const_add p
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with Re hRe
  have hRe_pos : 0 < Re := lt_trans (Real.exp_pos 1) hRe
  have hlog_gt_one : 1 < Real.log Re := by
    have := Real.log_lt_log (Real.exp_pos 1) hRe
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log Re := lt_trans zero_lt_one hlog_gt_one
  have hRp_pos : 0 < Re ^ p := Real.rpow_pos_of_pos hRe_pos p
  have hlg_pos : 0 < (Real.log Re) ^ γ := Real.rpow_pos_of_pos hlog_pos γ
  rw [Real.log_mul hRp_pos.ne' hlg_pos.ne', Real.log_rpow hRe_pos, Real.log_rpow hlog_pos]
  field_simp [hlog_pos.ne']

/-- Piecewise turbulence record exponent across spatial dimensions `d`:
    2D direct enstrophy cascade (`enstrophyCellExp h 2 = 1`) at `d = 2`,
    and K41 forward energy cascade (`k41Exp d = 3 d / 4`) for `d ≠ 2`. -/
noncomputable def turbulencePiecewiseExp (h : TwoDEnstrophyHypothesis) (d : ℕ) : ℝ :=
  if d = 2 then enstrophyCellExp h 2 else k41Exp (d : ℝ)

/-- **Part (b), agreement at `d = 2` and `d = 3`:** Under `TwoDEnstrophyHypothesis`,
    the piecewise turbulence exponent matches the `d`-cube box form `d² / 4`
    at **both** `d = 2` (value `1`) and `d = 3` (value `9 / 4`). -/
theorem turbulencePiecewiseExp_eq_cubeBoxExp_at_two_and_three (h : TwoDEnstrophyHypothesis) :
    turbulencePiecewiseExp h 2 = cubeBoxExp 2 ∧
      turbulencePiecewiseExp h 3 = cubeBoxExp 3 ∧
      cubeBoxExp 2 = 1 ∧
      cubeBoxExp 3 = (9 : ℝ) / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold turbulencePiecewiseExp
    simp only [↓reduceIte, enstrophyCellExp_two h, cubeBoxExp_eq]
    norm_num
  · unfold turbulencePiecewiseExp
    simp only [show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, k41Exp, cubeBoxExp_eq]
    norm_num
  · rw [cubeBoxExp_eq]; norm_num
  · rw [cubeBoxExp_eq]; norm_num

/-- Complete characterization of where the piecewise turbulence exponent matches
    the `d`-cube box form: precisely `d ∈ {0, 2, 3}`. -/
theorem turbulencePiecewiseExp_eq_cubeBoxExp_iff (h : TwoDEnstrophyHypothesis) (d : ℕ) :
    turbulencePiecewiseExp h d = cubeBoxExp (d : ℝ) ↔ d = 0 ∨ d = 2 ∨ d = 3 := by
  by_cases hd2 : d = 2
  · subst hd2
    constructor
    · intro _; exact Or.inr (Or.inl rfl)
    · intro _
      simpa using (turbulencePiecewiseExp_eq_cubeBoxExp_at_two_and_three h).1
  · unfold turbulencePiecewiseExp
    simp only [hd2, ↓reduceIte]
    rw [eq_comm, cubeBoxExp_eq_k41Exp_nat_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rintro (h0 | h2 | h3)
      · exact Or.inl h0
      · exact h2.elim
      · exact Or.inr h3

end DimensionalFamilies

/-! ## Part (c): The `(1, 1, t)` Rectangular Slice and Dual-Exponent Switch-On -/

section RectangularSlice

/-- The `(1, 1, t)` slice of OpenAI's rectangular exponent formula for `t > 0`.
    CONJECTURE (physics reading): compressing one leg of a 3-leg record to weight
    `t ∈ (0, 1]` stays on the flat 2-leg output floor `2` until the sharp
    threshold `t = 1 / 2`. -/
noncomputable def rectSlice (t : ℝ) : ℝ :=
  rectOmegaSorted 1 1 t

/-- For `0 < t ≤ 1`, the unsorted `rectOmega 1 1 t` coincides with `rectSlice t`. -/
theorem rectOmega_one_one_eq_rectSlice {t : ℝ} (ht1 : t ≤ 1) :
    rectOmega 1 1 t = rectSlice t := by
  unfold rectOmega rectSlice
  dsimp only
  have hmax : max (1 : ℝ) (max 1 t) = 1 := by
    rw [max_eq_left ht1, max_self]
  have hmin : min (1 : ℝ) (min 1 t) = t := by
    rw [min_eq_right ht1, min_eq_right ht1]
  rw [hmax, hmin]
  have hy : (1 : ℝ) + 1 + t - 1 - t = 1 := by ring
  rw [hy]

/-- **Part (c), inactive plateau (`0 < t ≤ 1 / 2`):** `rectSlice t = 2`. -/
theorem rectSlice_inactive {t : ℝ} (ht : t ≤ 1 / 2) :
    rectSlice t = 2 := by
  unfold rectSlice
  have hinact : ((1 : ℝ) + 1) * t ≤ 1 * 1 := by linarith
  rw [rectOmegaSorted_inactive hinact]
  norm_num

/-- **Part (c), active branch (`t ≥ 1 / 2`):**
    `rectSlice t = (2 * t + 1)² / (4 * t) = 2 + (2 * t - 1)² / (4 * t)`. -/
theorem rectSlice_active {t : ℝ} (ht : 1 / 2 ≤ t) :
    rectSlice t = (2 * t + 1) ^ 2 / (4 * t) ∧
      rectSlice t = 2 + (2 * t - 1) ^ 2 / (4 * t) := by
  have ht_pos : 0 < t := by linarith
  have hact : (1 : ℝ) * 1 ≤ (1 + 1) * t := by linarith
  have hbox : rectSlice t = (2 * t + 1) ^ 2 / (4 * t) := by
    unfold rectSlice
    rw [rectOmegaSorted_active zero_lt_one zero_lt_one ht_pos hact]
    congr 1 <;> ring
  have hexcess : rectSlice t = 2 + (2 * t - 1) ^ 2 / (4 * t) := by
    rw [hbox]
    have h4t : 4 * t ≠ 0 := by positivity
    field_simp [h4t]
    ring
  exact ⟨hbox, hexcess⟩

/-- Values at the switch-on threshold `t = 1 / 2` and at the square point `t = 1`. -/
theorem rectSlice_endpoints :
    rectSlice (1 / 2) = 2 ∧ rectSlice 1 = (9 : ℝ) / 4 := by
  refine ⟨rectSlice_inactive le_rfl, ?_⟩
  rw [(rectSlice_active (by norm_num : (1 : ℝ) / 2 ≤ 1)).1]
  norm_num

/-- **Part (c), exact switch-on at `t = 1 / 2`:** For `t > 0`,
    `rectSlice t > 2 ↔ 1 / 2 < t`. -/
theorem rectSlice_strict_gt_two_iff {t : ℝ} (ht_pos : 0 < t) :
    2 < rectSlice t ↔ 1 / 2 < t := by
  constructor
  · intro hgt
    by_contra hle
    have hle' : t ≤ 1 / 2 := not_lt.mp hle
    rw [rectSlice_inactive hle'] at hgt
    exact lt_irrefl 2 hgt
  · intro hhalf
    rw [(rectSlice_active hhalf.le).2]
    have hnum : 0 < (2 * t - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hden : 0 < 4 * t := by positivity
    have hq : 0 < (2 * t - 1) ^ 2 / (4 * t) := div_pos hnum hden
    linarith

/-- For `t > 0`, `rectSlice t = 2 ↔ t ≤ 1 / 2`. -/
theorem rectSlice_eq_two_iff {t : ℝ} (ht_pos : 0 < t) :
    rectSlice t = 2 ↔ t ≤ 1 / 2 := by
  constructor
  · intro heq
    by_contra hgt
    have hgt' : 1 / 2 < t := not_le.mp hgt
    have := (rectSlice_strict_gt_two_iff ht_pos).mpr hgt'
    linarith
  · exact rectSlice_inactive

/-- **Dual exponent match (`α = 1 / 2`):** The supremum (indeed maximum) of
    `t ∈ (0, 1]` where `rectSlice t = 2` is exactly `1 / 2`, matching OpenAI's
    formalized dual matrix-multiplication exponent `α = 1 / 2`. -/
theorem rectSlice_dual_isGreatest :
    IsGreatest {t : ℝ | t ∈ Set.Ioc (0 : ℝ) 1 ∧ rectSlice t = 2} ((1 : ℝ) / 2) := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, rectSlice_inactive le_rfl⟩, ?_⟩
  intro t ⟨⟨ht_pos, _⟩, heq⟩
  exact (rectSlice_eq_two_iff ht_pos).mp heq

end RectangularSlice

/-! ## Part (d): Countermodels (`d = 4` Divergence and 2D Grashof Caveat) -/

section Countermodels

/-- **Part (d), `d = 4` countermodel:** Under K41 forward-energy-cascade scaling
    (consistent with 4D DNS: Suzuki et al. 2005, `doi:10.1063/1.2001692`;
    Gotoh et al. 2007, `doi:10.1103/PhysRevE.75.016310`;
    Berera, Ho & Clark 2020, `doi:10.1063/5.0022929`), the 4D turbulence exponent
    is `3`, whereas the 4-cube box form gives `4` — a strict gap of `1`. -/
theorem countermodel_d4_diff (h : TwoDEnstrophyHypothesis) :
    k41Exp 4 = 3 ∧
      cubeBoxExp 4 = 4 ∧
      turbulencePiecewiseExp h 4 = 3 ∧
      k41Exp 4 ≠ cubeBoxExp 4 ∧
      cubeBoxExp 4 - k41Exp 4 = 1 := by
  have hk : k41Exp 4 = 3 := by unfold k41Exp; norm_num
  have hb : cubeBoxExp 4 = 4 := by rw [cubeBoxExp_eq]; norm_num
  have hp : turbulencePiecewiseExp h 4 = 3 := by
    unfold turbulencePiecewiseExp
    simp only [show (4 : ℕ) ≠ 2 by omega, ↓reduceIte]
    exact hk
  exact ⟨hk, hb, hp, by linarith, by linarith⟩

/-- For every integer dimension `d ≥ 4`, both `k41Exp d` and `turbulencePiecewiseExp h d`
    are strictly smaller than `cubeBoxExp d = d² / 4`. -/
theorem countermodel_d_ge_4 (h : TwoDEnstrophyHypothesis) {d : ℕ} (hd : 4 ≤ d) :
    k41Exp (d : ℝ) < cubeBoxExp (d : ℝ) ∧
      turbulencePiecewiseExp h d < cubeBoxExp (d : ℝ) := by
  have hd_r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlt : k41Exp (d : ℝ) < cubeBoxExp (d : ℝ) := by
    rw [cubeBoxExp_eq, k41Exp]
    nlinarith
  have hne2 : d ≠ 2 := by omega
  have hp : turbulencePiecewiseExp h d = k41Exp (d : ℝ) := by
    unfold turbulencePiecewiseExp
    simp [hne2]
  exact ⟨hlt, hp ▸ hlt⟩

/-- At `d = 1`, `cubeBoxExp 1 = 1 / 4 ≠ 3 / 4 = k41Exp 1` (and also `≠ 1`, the 1D Burgers
    shock-thickness exponent). -/
theorem countermodel_d1_diff :
    cubeBoxExp 1 = (1 : ℝ) / 4 ∧ k41Exp 1 = (3 : ℝ) / 4 ∧ cubeBoxExp 1 ≠ k41Exp 1 := by
  rw [cubeBoxExp_eq, k41Exp]
  norm_num

/-- **2D *a priori* Grashof-bound caveat (Part A §1.3):**
    The Constantin–Foias–Temam (1988, `doi:10.1016/0167-2789(88)90022-X`)
    *a priori* Grashof bound `d(A) ≤ c G^(2/3) (1 + ln G)^(1/3)` combined with
    turbulent forcing `G ~ Re²` (Doering & Foias 2002, `doi:10.1017/S0022112002001386`)
    gives Reynolds exponent `(2 / 3) * 2 = 4 / 3`, strictly above `cubeBoxExp 2 = 1`.
    Matching `cubeBoxExp 2 = 1` specifically uses the Kraichnan direct-enstrophy-cascade
    dissipation rate `η ~ U³ / L³` in `CFT`'s `(L / ℓ_η)²` bound, not the *a priori*
    Grashof bound alone. -/
theorem countermodel_grashof_2d_exceeds_boxForm :
    ((2 : ℝ) / 3) * 2 = (4 : ℝ) / 3 ∧ cubeBoxExp 2 < ((2 : ℝ) / 3) * 2 := by
  rw [cubeBoxExp_eq]
  norm_num

end Countermodels

end Unification.BoxForm

/-! ## Axiom Verification (Standard Three Lean Axioms Only) -/

#print axioms Unification.BoxForm.rectOmegaSorted_active
#print axioms Unification.BoxForm.rectOmegaSorted_active_eq_boxForm3
#print axioms Unification.BoxForm.rectOmegaSorted_inactive
#print axioms Unification.BoxForm.rectOmega_active_eq_boxForm3
#print axioms Unification.BoxForm.rectOmega_inactive
#print axioms Unification.BoxForm.scaledCubeBoxForm_homogeneous_deg_one_iff
#print axioms Unification.BoxForm.cubeBoxExp_eq_k41Exp_iff
#print axioms Unification.BoxForm.log_correction_preserves_exponent
#print axioms Unification.BoxForm.turbulencePiecewiseExp_eq_cubeBoxExp_at_two_and_three
#print axioms Unification.BoxForm.turbulencePiecewiseExp_eq_cubeBoxExp_iff
#print axioms Unification.BoxForm.rectSlice_active
#print axioms Unification.BoxForm.rectSlice_inactive
#print axioms Unification.BoxForm.rectSlice_strict_gt_two_iff
#print axioms Unification.BoxForm.rectSlice_dual_isGreatest
#print axioms Unification.BoxForm.countermodel_d4_diff
#print axioms Unification.BoxForm.countermodel_d_ge_4
#print axioms Unification.BoxForm.countermodel_grashof_2d_exceeds_boxForm
