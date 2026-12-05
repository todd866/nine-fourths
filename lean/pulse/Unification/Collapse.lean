import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.InformationTheory.Hamming
import Unification.Clocks
import Unification.Hinge
import Unification.Landauer
import Unification.Metatime
import Unification.Turbulence
import Whole.RecordMatch

/-!
# Collapse and the loss of registered change

The finite-dimensional comparison uses the matrix-side cut floor from the record match.
The high-dimensional result concerns uniform binary cubes. The connection to a
gravitational collapse is a reading of the model. The Schwarzschild pressure calculation
is separate.
-/

namespace Unification.Collapse

open Filter Topology
open scoped BigOperators

/-- The matrix-side cut floor in the record match: the left encoding of matrix
multiplication is injective by testing against the identity matrix. -/
theorem matrix_record_cut_floor (n : ℕ) : n^2 ≤ Whole.recordMatrixRank n := by
  obtain ⟨P, _, _, law⟩ := (Whole.record_rank_le_iff n _).mp (le_refl (Whole.recordMatrixRank n))
  have hinj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro A hA
    simpa [Whole.recordMatMul, Whole.channelProduct, hA] using law A 1
  simpa [Whole.recordMat, Module.finrank_matrix, pow_two] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- The Kolmogorov-based record exponent is `3d/(6α-2)`. With diffusive damping it
is `3d/4`, and it exceeds the matrix-side cut exponent 2 from `Whole.RecordMatch`
precisely when the rational dimension exceeds `8/3`. The damping balance uses
`α > 1/3`, as in `least_dimension_with_excess`. -/
theorem dimension_dial (d α : ℚ) :
    Turbulence.cellExpRat d α = 3 * d / (6 * α - 2) ∧
    Turbulence.cellExpRat d 1 = 3 * d / 4 ∧
    (2 < (3 * d / 4 : ℚ) ↔ 8 / 3 < d) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Turbulence.cellExpRat Turbulence.sideExp
    ring
  · rw [Turbulence.cellExpRat, Turbulence.sideExp_one]
    ring
  · constructor <;> intro h <;> linarith

/-- For damping order `α > 1/3`, the least natural dimension whose record exponent
exceeds 2 is one more than the floor of `2(6α-2)/3`. -/
theorem least_dimension_with_excess {α : ℚ} (hα : 1 / 3 < α) (d : ℕ) :
    2 < Turbulence.cellExp d α ↔ ⌊2 * (6 * α - 2) / 3⌋₊ + 1 ≤ d := by
  have hden : 0 < 6 * α - 2 := by linarith
  rw [Turbulence.cellExp, Turbulence.sideExp, ← mul_div_assoc, lt_div_iff₀ hden]
  rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (by positivity)]
  exact (div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)).symm

/-- With diffusive damping, 3 is the least natural dimension above the matrix-side cut
exponent 2 in the record match. The excesses at dimensions 3, 2 and 1 are `1/4`,
`-1/2` and `-5/4`, respectively. -/
theorem three_is_least_dimension_with_excess (d : ℕ) :
    (2 < Turbulence.cellExp d 1 ↔ 3 ≤ d) ∧
    Turbulence.cellExp 3 1 - 2 = 1 / 4 ∧
    Turbulence.cellExp 2 1 - 2 = -1 / 2 ∧
    Turbulence.cellExp 1 1 - 2 = -5 / 4 := by
  refine ⟨?_, ?_⟩
  · have hf : ⌊(2 * (6 * 1 - 2) / 3 : ℚ)⌋₊ = 2 := by
      apply Nat.floor_eq_iff (by norm_num : (0 : ℚ) ≤ 2 * (6 * 1 - 2) / 3) |>.mpr
      norm_num
    have h := least_dimension_with_excess (α := 1) (by norm_num) d
    rw [hf] at h
    exact h
  · norm_num [Turbulence.cellExp, Turbulence.sideExp_one]

/-- A loop visiting three different parts requires at least three parts. -/
theorem distinct_triangle_card {k : ℕ} {i j l : Fin k}
    (hij : i ≠ j) (hjl : j ≠ l) (hli : l ≠ i) : 3 ≤ k := by
  simp only [ne_eq, Fin.ext_iff] at hij hjl hli
  omega

/-- The records of loops of length one and two. For Hermitian pair data the
off-diagonal records are squared magnitudes. -/
def loopRecords {k : ℕ} {K : Type*} [Field K]
    (X : Clocks.PairData (Fin k) K) (e : Fin k × Fin k) : K :=
  if e.1 = e.2 then X e.1 e.1 else Clocks.twoCycle X e.1 e.2

/-- Complex polynomials in the directed pair entries. -/
abbrev PairPolynomial (k : ℕ) := MvPolynomial (Fin k × Fin k) ℂ

/-- Clock invariance under independent unit-circle phases on the parts. -/
def PhaseInvariant {k : ℕ} (p : PairPolynomial k) : Prop :=
  ∀ (u : Fin k → Circle) (X : Clocks.PairData (Fin k) ℂ),
    MvPolynomial.eval (fun e => Clocks.shiftAction (fun i => (u i).toUnits) X e.1 e.2) p =
      MvPolynomial.eval (fun e => X e.1 e.2) p

/-- The invariant is itself a polynomial in the one- and two-loop records. -/
def ShortLoopPolynomial {k : ℕ} (p : PairPolynomial k) : Prop :=
  ∃ q : PairPolynomial k, ∀ X : Clocks.PairData (Fin k) ℂ,
    MvPolynomial.eval (fun e => X e.1 e.2) p = MvPolynomial.eval (loopRecords X) q

private def partShift {k : ℕ} (i : Fin k) (z : ℂˣ) : Clocks.ClockShift (Fin k) ℂ :=
  fun j => if j = i then z else 1

open scoped LaurentPolynomial in
private theorem phase_invariance_extends_at_one_part {k : ℕ} {p : PairPolynomial k}
    (h : PhaseInvariant p) (i : Fin k) (X : Clocks.PairData (Fin k) ℂ) (z : ℂˣ) :
    MvPolynomial.eval (fun e => Clocks.shiftAction (partShift i z) X e.1 e.2) p =
      MvPolynomial.eval (fun e => X e.1 e.2) p := by
  let v (e : Fin k × Fin k) : ℂ[T;T⁻¹] :=
    (if e.1 = i then LaurentPolynomial.T 1 else 1) *
      LaurentPolynomial.C (X e.1 e.2) * (if e.2 = i then LaurentPolynomial.T (-1) else 1)
  let q : ℂ[T;T⁻¹] := p.eval₂ LaurentPolynomial.C v -
    LaurentPolynomial.C (MvPolynomial.eval (fun e => X e.1 e.2) p)
  let evaluate (w : ℂˣ) := LaurentPolynomial.eval₂ (RingHom.id ℂ) w
  have hval (w : ℂˣ) : evaluate w q =
      MvPolynomial.eval (fun e => Clocks.shiftAction (partShift i w) X e.1 e.2) p -
        MvPolynomial.eval (fun e => X e.1 e.2) p := by
    simp only [q, evaluate, map_sub, MvPolynomial.hom_eval₂, LaurentPolynomial.eval₂_C,
      RingHom.id_apply]
    congr 1
    have hC : (LaurentPolynomial.eval₂ (RingHom.id ℂ) w).comp LaurentPolynomial.C =
        RingHom.id ℂ := by ext r; simp
    rw [hC, MvPolynomial.eval₂_id]
    apply congrArg (fun a => MvPolynomial.eval a p)
    funext e
    by_cases h₁ : e.1 = i <;> by_cases h₂ : e.2 = i <;>
      simp [v, Clocks.shiftAction, partShift, h₁, h₂]
    · rw [mul_right_comm, mul_inv_cancel₀ w.ne_zero, one_mul]
    · exact mul_comm _ _
  have hphase (w : Circle) : evaluate w.toUnits q = 0 := by
    rw [hval, sub_eq_zero]
    have hg : (fun j => (if j = i then w else 1).toUnits) = partShift i w.toUnits := by
      funext j
      by_cases hj : j = i <;> simp [partShift, hj]
    simpa only [hg] using h (fun j => if j = i then w else 1) X
  obtain ⟨n, r, hr⟩ := LaurentPolynomial.exists_T_pow q
  have heval (w : ℂˣ) : r.eval (w : ℂ) = evaluate w q * (w : ℂ)^n := by
    change Polynomial.eval₂ (RingHom.id ℂ) (w : ℂ) r = _
    rw [← LaurentPolynomial.eval₂_toLaurent, hr, map_mul, LaurentPolynomial.eval₂_T_n]
  have hrzero : r = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hπ : 0 < Real.pi := Real.pi_pos
    have hinj : Set.InjOn (fun x : ℝ => (Circle.exp x : ℂ)) (Set.Icc 0 Real.pi) := by
      intro a ha b hb hab
      exact Circle.exp_injOn_Icc (by linarith) ha hb (Circle.coe_injective hab)
    refine ((Set.Icc_infinite hπ).image hinj).mono ?_
    rintro _ ⟨x, _, rfl⟩
    change r.eval (Circle.exp x : ℂ) = 0
    have hx := heval (Circle.exp x).toUnits
    rw [hphase, zero_mul] at hx
    exact hx
  have hz := heval z
  rw [hrzero, Polynomial.eval_zero, eq_comm, mul_eq_zero] at hz
  exact sub_eq_zero.mp ((hval z).symm.trans (hz.resolve_right (pow_ne_zero _ z.ne_zero)))

/-- With at most two parts, a phase-invariant polynomial factors polynomially through
diagonal entries and two-cycles, including on data with zero entries. Only loops
visiting three distinct parts are excluded. Reading: a system and apparatus without
a third shared reference cannot register an independent three-part loop. -/
theorem triangle_needs_three_parts {k : ℕ} (hk : k ≤ 2) {p : PairPolynomial k}
    (h : PhaseInvariant p) : ShortLoopPolynomial p := by
  classical
  let v (e : Fin k × Fin k) : PairPolynomial k :=
    if e.1 < e.2 then 1 else MvPolynomial.X e
  let w (e : Fin k × Fin k) : PairPolynomial k :=
    if e.1 < e.2 then 1 else if e.1 = e.2 then MvPolynomial.X e
      else MvPolynomial.X e * MvPolynomial.X e.swap
  have heq : p = p.eval₂ MvPolynomial.C w := by
    apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
      (fun _ => Set.finite_singleton (0 : ℂ) |>.infinite_compl)
    intro X hX
    rw [← MvPolynomial.eval_assoc]
    have hx (a b : Fin k) : X (a, b) ≠ 0 := by simpa using hX (a, b) (by simp)
    rcases em (∃ a b : Fin k, a < b) with ⟨a, b, hab⟩ | hn
    · let Y : Clocks.PairData (Fin k) ℂ := fun i j => X (i, j)
      let z : ℂˣ := (Units.mk0 (X (a, b)) (hx a b))⁻¹
      have uniqueUpper {i j : Fin k} (hij : i < j) : i = a ∧ j = b := by
        simp only [Fin.ext_iff, Fin.lt_def] at *
        constructor <;> omega
      have hnormalize : MvPolynomial.eval X ∘ w =
          fun e => Clocks.shiftAction (partShift a z) Y e.1 e.2 := by
        funext e
        rcases e with ⟨i, j⟩
        rcases lt_trichotomy i j with hij | rfl | hji
        · obtain ⟨rfl, rfl⟩ := uniqueUpper hij
          simp [w, hij, Y, z, Clocks.shiftAction, partShift, hij.ne',
            hx, inv_mul_cancel₀]
        · simpa [w, Function.comp_def, Y, Clocks.diagEntry] using
            (Clocks.diagEntry_shiftAction (partShift a z) Y i).symm
        · obtain ⟨rfl, rfl⟩ := uniqueUpper hji
          simp [w, hji.not_gt, hji.ne', Y, z, Clocks.shiftAction, partShift]
      rw [hnormalize]
      exact (phase_invariance_extends_at_one_part h a Y z).symm
    · have hv : MvPolynomial.eval X ∘ w = X := by
        funext e
        have hd : e.1 = e.2 := le_antisymm
          (le_of_not_gt (fun hh => hn ⟨_, _, hh⟩)) (le_of_not_gt (fun hh => hn ⟨_, _, hh⟩))
        simp [w, hd]
      rw [hv]
  refine ⟨p.eval₂ MvPolynomial.C v, fun X => ?_⟩
  rw [← MvPolynomial.eval_assoc]
  conv_lhs => rw [heq]
  rw [← MvPolynomial.eval_assoc]
  apply congrArg (fun a => MvPolynomial.eval a p)
  funext e
  by_cases hu : e.1 < e.2 <;> by_cases hd : e.1 = e.2 <;>
    simp [w, v, loopRecords, Clocks.twoCycle, hu, hd]

/-- The binary cube, with its two signs encoded by booleans. -/
abbrev Cube (d : ℕ) := Fin d → Bool

/-- Uniform expectation on the binary cube. -/
noncomputable def cubeMean {d : ℕ} (f : Cube d → ℝ) : ℝ :=
  (∑ x, f x) / (2 : ℝ) ^ d

private theorem mean_const (d : ℕ) (a : ℝ) : cubeMean (d := d) (fun _ => a) = a := by
  simp [cubeMean, mul_comm]

private theorem mean_mono {d : ℕ} {f g : Cube d → ℝ} (h : ∀ x, f x ≤ g x) :
    cubeMean f ≤ cubeMean g := by
  unfold cubeMean
  gcongr with x
  exact h x

private theorem mean_add {d : ℕ} (f g : Cube d → ℝ) :
    cubeMean (fun x => f x + g x) = cubeMean f + cubeMean g := by
  simp [cubeMean, Finset.sum_add_distrib, add_div]

private theorem mean_sub {d : ℕ} (f g : Cube d → ℝ) :
    cubeMean (fun x => f x - g x) = cubeMean f - cubeMean g := by
  simp [cubeMean, Finset.sum_sub_distrib, sub_div]

private theorem mean_mul_left {d : ℕ} (a : ℝ) (f : Cube d → ℝ) :
    cubeMean (fun x => a * f x) = a * cubeMean f := by
  simp [cubeMean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_succ {d : ℕ} (f : Cube (d + 1) → ℝ) :
    cubeMean f = (cubeMean (fun x => f (Fin.cons false x)) +
      cubeMean (fun x => f (Fin.cons true x))) / 2 := by
  unfold cubeMean
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => Bool)).sum_comp f, Fintype.sum_prod_type]
  simp [Fin.consEquiv, pow_succ, ← add_div, div_div, add_comm]

/-- Every change confined to one coordinate changes the readout by at most `b`. -/
def BoundedDifferences {d : ℕ} (f : Cube d → ℝ) (b : ℝ) : Prop :=
  ∀ (i : Fin d) (x y : Cube d), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ b

/-- Variance under the uniform measure, as a finite sum of squared deviations. -/
noncomputable def cubeVariance {d : ℕ} (f : Cube d → ℝ) : ℝ :=
  cubeMean (fun x => (f x - cubeMean f)^2)

private theorem variance_second_moment {d : ℕ} (f : Cube d → ℝ) :
    cubeVariance f = cubeMean (fun x => (f x)^2) - (cubeMean f)^2 := by
  unfold cubeVariance
  simp_rw [sub_sq]
  rw [mean_add, mean_sub, mean_const]
  have h : cubeMean (fun x => 2 * f x * cubeMean f) =
      (2 * cubeMean f) * cubeMean f := by
    simp_rw [show ∀ x, 2 * f x * cubeMean f = (2 * cubeMean f) * f x by intro; ring]
    rw [mean_mul_left]
  rw [h]
  ring

/-- Tensorizing the two-point variance gives `Var f ≤ d b²/4` for a uniform binary
cube and every readout with single-coordinate sensitivity at most `b`. -/
theorem cube_variance_le {d : ℕ} {f : Cube d → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (h : BoundedDifferences f b) :
    cubeVariance f ≤ (d : ℝ) * b^2 / 4 := by
  induction d with
  | zero =>
    let x₀ : Cube 0 := Fin.elim0
    have hf : f = fun _ => f x₀ := funext fun x => congrArg f (Subsingleton.elim x x₀)
    rw [variance_second_moment, hf]
    simp only [mean_const, sub_self, Nat.cast_zero, zero_mul, zero_div, le_refl]
  | succ d ih =>
    let g (v : Bool) (x : Cube d) := f (Fin.cons v x)
    have htail (v : Bool) : BoundedDifferences (g v) b := by
      intro i x y hxy
      apply h i.succ
      intro j
      refine Fin.cases (by simp) (fun l hl => ?_) j
      exact hxy l (by simpa using hl)
    have hhead (x : Cube d) : |g false x - g true x| ≤ b := by
      apply h 0
      intro j
      exact Fin.cases (fun hj => (hj rfl).elim) (fun _ _ => by simp) j
    have hgap : |cubeMean (g false) - cubeMean (g true)| ≤ b := by
      apply abs_le.mpr
      rw [← mean_sub]
      constructor
      · simpa only [mean_const] using mean_mono (f := fun _ => -b)
          (fun x => (abs_le.mp (hhead x)).1)
      · simpa only [mean_const] using mean_mono (g := fun _ => b)
          (fun x => (abs_le.mp (hhead x)).2)
    have hsplit : cubeVariance f =
        (cubeVariance (g false) + cubeVariance (g true)) / 2 +
          (cubeMean (g false) - cubeMean (g true))^2 / 4 := by
      rw [variance_second_moment f, mean_succ f, mean_succ (fun x => (f x)^2),
        variance_second_moment (g false), variance_second_moment (g true)]
      ring
    have hsq : (cubeMean (g false) - cubeMean (g true))^2 ≤ b^2 := by
      rw [← sq_abs (cubeMean (g false) - cubeMean (g true))]
      exact (sq_le_sq₀ (abs_nonneg _) hb).mpr hgap
    rw [hsplit, Nat.cast_succ]
    linarith [ih (htail false), ih (htail true)]

/-- At coordinate sensitivity `c/d`, the variance bound is `c²/(4d)`. -/
theorem cube_variance_normalized {d : ℕ} (hd : 0 < d) {f : Cube d → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : BoundedDifferences f (c / d)) :
    cubeVariance f ≤ c^2 / (4 * d) := by
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  convert cube_variance_le (div_nonneg hc hdp.le) hf using 1
  field_simp

private noncomputable def indicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

/-- Uniform probability of an event, as the mean of its indicator. -/
noncomputable def cubeProbability {d : ℕ} (event : Cube d → Prop) : ℝ :=
  cubeMean (fun x => indicator (event x))

private theorem probability_nonneg {d : ℕ} (event : Cube d → Prop) :
    0 ≤ cubeProbability event := by
  rw [← mean_const d 0]
  apply mean_mono
  intro x
  by_cases hx : event x <;> simp [indicator, hx]

/-- Chebyshev's bound for a fixed positive resolution `δ` and sensitivity `c/d`. -/
theorem cube_chebyshev {d : ℕ} (hd : 0 < d) {f : Cube d → ℝ} {c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hf : BoundedDifferences f (c / d)) :
    cubeProbability (fun x => δ ≤ |f x - cubeMean f|) ≤ c^2 / (4 * d * δ^2) := by
  classical
  have htail : δ^2 * cubeProbability (fun x => δ ≤ |f x - cubeMean f|) ≤ cubeVariance f := by
    rw [cubeProbability, ← mean_mul_left, cubeVariance]
    apply mean_mono
    intro x
    by_cases hx : δ ≤ |f x - cubeMean f|
    · simpa [indicator, hx, sq_abs] using pow_le_pow_left₀ hδ.le hx 2
    · simp [indicator, hx, sq_nonneg]
  rw [← div_div, le_div_iff₀ (sq_pos_of_pos hδ)]
  exact (by simpa only [mul_comm] using htail : _ ≤ cubeVariance f).trans (cube_variance_normalized hd hc hf)

/-- The central bin has fixed radius `δ` around the mean, with one overflow bin. -/
noncomputable def tailRecord {d : ℕ} (f : Cube d → ℝ) (δ : ℝ) (x : Cube d) : Bool :=
  decide (δ ≤ |f x - cubeMean f|)

/-- Distribution of a binary record read from the uniform cube. -/
noncomputable def binaryRecordDist {d : ℕ} (record : Cube d → Bool) : Landauer.ProbDist Bool where
  prob b := cubeProbability (fun x => record x = b)
  nonneg _ := probability_nonneg _
  sum_eq_one := by
    rw [Fintype.sum_bool, cubeProbability, cubeProbability, ← mean_add, ← mean_const d 1]
    congr 1
    funext x
    cases record x <;> simp [indicator]

/-- A fixed central-bin radius and sensitivity at most `c/d` force both overflow
probability and the binary record's Shannon entropy (in nats) to zero. -/
theorem concentration_kills_information (f : (d : ℕ) → Cube d → ℝ) {c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hf : ∀ d, BoundedDifferences (f d) (c / d)) :
    Tendsto (fun d => cubeProbability (fun x => δ ≤ |f d x - cubeMean (f d)|))
      atTop (𝓝 0) ∧
    Tendsto (fun d => Landauer.shannonEntropy (binaryRecordDist (tailRecord (f d) δ)))
      atTop (𝓝 0) := by
  let p (d : ℕ) := cubeProbability (fun x => δ ≤ |f d x - cubeMean (f d)|)
  have upper : Tendsto (fun d : ℕ => c^2 / (4 * d * δ^2)) atTop (𝓝 0) := by
    convert tendsto_const_div_atTop_nhds_zero_nat (c^2 / (4 * δ^2)) using 1
    ext d
    simp only [div_div]
    ring_nf
  have hp : Tendsto p atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (Eventually.of_forall (fun _ => probability_nonneg _)) (by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
        exact cube_chebyshev hd hc hδ (hf d))
  have htrue (d : ℕ) : (binaryRecordDist (tailRecord (f d) δ)).prob true = p d := by
    simp only [binaryRecordDist, p, tailRecord, decide_eq_true_eq]
  have hfalse (d : ℕ) : (binaryRecordDist (tailRecord (f d) δ)).prob false = 1 - p d := by
    have h := (binaryRecordDist (tailRecord (f d) δ)).sum_eq_one
    rw [Fintype.sum_bool, htrue] at h
    linarith
  refine ⟨hp, ?_⟩
  have hl := (Real.continuous_negMulLog.continuousAt.tendsto.comp hp)
  have hr := (Real.continuous_negMulLog.continuousAt.tendsto.comp (tendsto_const_nhds.sub hp :
    Tendsto (fun d => 1 - p d) atTop (𝓝 (1 - 0))))
  simpa [Landauer.shannonEntropy, Fintype.sum_bool, hfalse, htrue] using hl.add hr

private theorem probability_compl {d : ℕ} (event : Cube d → Prop) :
    cubeProbability (fun x => ¬ event x) = 1 - cubeProbability event := by
  classical
  apply eq_sub_of_add_eq
  rw [cubeProbability, cubeProbability, ← mean_add, ← mean_const d 1]
  congr 1
  funext x
  by_cases hx : event x <;> simp [indicator, hx]

/-- The antipodal involution preserves the uniform cube measure. -/
def antipode (d : ℕ) : Cube d ≃ Cube d where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- A state and its antipode differ at every coordinate. -/
theorem antipode_distance {d : ℕ} (x : Cube d) : hammingDist x (antipode d x) = d := by
  classical
  have h (i : Fin d) : x i ≠ antipode d x i := by
    change x i ≠ !x i
    cases x i <;> decide
  simp [hammingDist, h]

private theorem disagreement_le_two_tails {d : ℕ} {Record : Type*}
    (f : Cube d → ℝ) (δ : ℝ) (record : Cube d → Record) (central : Record)
    (hcentral : ∀ x, |f x - cubeMean f| < δ → record x = central) :
    cubeProbability (fun x => record x ≠ record (antipode d x)) ≤
      2 * cubeProbability (fun x => δ ≤ |f x - cubeMean f|) := by
  classical
  let tail (x : Cube d) := indicator (δ ≤ |f x - cubeMean f|)
  have hmean : cubeMean (tail ∘ antipode d) = cubeMean tail := by
    unfold cubeMean
    simpa only [Function.comp_apply] using congrArg (fun s : ℝ => s / 2^d)
      ((antipode d).sum_comp tail)
  calc
    _ ≤ cubeMean (fun x => tail x + (tail ∘ antipode d) x) := by
      apply mean_mono
      intro x
      by_cases hx : δ ≤ |f x - cubeMean f| <;>
        by_cases hy : δ ≤ |f (antipode d x) - cubeMean f|
      · by_cases he : record x ≠ record (antipode d x) <;> norm_num [tail, indicator, hx, hy, he]
      · by_cases he : record x ≠ record (antipode d x) <;> norm_num [tail, indicator, hx, hy, he]
      · by_cases he : record x ≠ record (antipode d x) <;> norm_num [tail, indicator, hx, hy, he]
      · have he := (hcentral x (lt_of_not_ge hx)).trans
          (hcentral (antipode d x) (lt_of_not_ge hy)).symm
        simp [tail, indicator, hx, hy, he]
    _ = _ := by rw [mean_add, hmean, two_mul]; rfl

/-- A probabilistic counterpart to `Metatime.SilentChange`: antipodes differ in all
`d` coordinates, yet every readout with sensitivity at most `1/d` and every
quantizer constant within radius `δ > 0` of its mean report the same bin with
probability tending to one. This concerns two endpoints under the antipodal coupling. -/
theorem infinite_whole_changes_unregistered {Record : Type*}
    (f : (d : ℕ) → Cube d → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ d, BoundedDifferences (f d) (1 / d))
    (record : (d : ℕ) → Cube d → Record) (central : ℕ → Record)
    (hcentral : ∀ d x, |f d x - cubeMean (f d)| < δ → record d x = central d) :
    (∀ d (x : Cube d), hammingDist x (antipode d x) = d) ∧
    Tendsto (fun d => cubeProbability (fun x => record d x ≠ record d (antipode d x)))
      atTop (𝓝 0) ∧
    Tendsto (fun d => cubeProbability (fun x => record d x = record d (antipode d x)))
      atTop (𝓝 1) := by
  refine ⟨fun _ => antipode_distance, ?_⟩
  have hp := (concentration_kills_information f zero_le_one hδ hf).1
  have hupper : Tendsto (fun d => 2 * cubeProbability (fun x => δ ≤ |f d x - cubeMean (f d)|))
      atTop (𝓝 0) := by simpa using hp.const_mul (2 : ℝ)
  have hdiff : Tendsto (fun d => cubeProbability
      (fun x => record d x ≠ record d (antipode d x))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall (fun _ => probability_nonneg _))
      (Eventually.of_forall (fun d => disagreement_le_two_tails (f d) δ (record d)
        (central d) (hcentral d)))
  refine ⟨hdiff, ?_⟩
  have hcompl (d : ℕ) := probability_compl (fun x => record d x ≠ record d (antipode d x))
  have hsame := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff
  simpa only [sub_zero, ← hcompl, not_not] using hsame

/-- A two-endpoint collapse readout with fixed resolution and one observation window
per sampled antipodal pair. The sensitivity bound is mathematical. Premise P is the
separate bridge to registered time. -/
structure CollapseReadout where
  readout : (d : ℕ) → Cube d → ℝ
  resolution : ℝ
  resolution_pos : 0 < resolution
  sensitivity : ∀ d, BoundedDifferences (readout d) (1 / d)
  clock : (d : ℕ) → Cube d → Metatime.RegisteredClock
  /-- Premise P (author, 3 December 2026, using `Metatime.RegisteredClock.writes`):
  in the unit observation window the registrar can complete at most one write
  when the two snapshots yield different bins, and zero when they agree. -/
  premiseP : ∀ d x, ((clock d x).writes 0 1).card ≤
    if tailRecord (readout d) resolution x = tailRecord (readout d) resolution (antipode d x)
    then 0 else 1

/-- The comparison starts with H1's turbulent triad and its K41 spacetime record.
The diffusive exponents give excess `1/4`, `-1/2` and `-5/4` at dimensions
3, 2 and 1. Phase-invariant polynomials on at most two parts use only the short
loops. In the separate high-dimensional cube limit, entropy and expected completed
writes go to zero while antipodes differ in every coordinate. Premise P is exactly
the rule bounding writes by bin changes. The dimension sequence and cube limit are
an interpretation of collapse; the theorem supplies no dynamics connecting them. -/
theorem collapse_ends_registered_time {Cell : Type*} {flow : Hinge.Flow Cell}
    (h1 : Hinge.H1 flow) (model : CollapseReadout) :
    CodeShadow.HasTriangleContent (Triads.nsSlicesR flow.trunc) ∧
    flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ (flow.record.card : ℝ) ∧
    Turbulence.cellExp 3 1 - 2 = 1 / 4 ∧
    Turbulence.cellExp 2 1 - 2 = -1 / 2 ∧
    Turbulence.cellExp 1 1 - 2 = -5 / 4 ∧
    (∀ k ≤ 2, ∀ p : PairPolynomial k, PhaseInvariant p → ShortLoopPolynomial p) ∧
    (∀ d (x : Cube d), hammingDist x (antipode d x) = d) ∧
    Tendsto (fun d => Landauer.shannonEntropy
      (binaryRecordDist (tailRecord (model.readout d) model.resolution))) atTop (𝓝 0) ∧
    Tendsto (fun d => cubeMean (fun x => (((model.clock d x).writes 0 1).card : ℝ))) atTop (𝓝 0) := by
  obtain ⟨_, h₃, h₂, h₁⟩ := three_is_least_dimension_with_excess 3
  have hsilent := infinite_whole_changes_unregistered model.readout
    model.resolution_pos model.sensitivity (fun d => tailRecord (model.readout d) model.resolution)
    (fun _ => false) (fun d x hx => by simp [tailRecord, not_le.mpr hx])
  refine ⟨h1.hasTriangleContent, Hinge.record_card_ge_re_nine_fourths _ _ h1.record_resolves_kolmogorov, h₃, h₂, h₁,
    fun _ hk _ hp => triangle_needs_three_parts hk hp, hsilent.1,
    (concentration_kills_information model.readout zero_le_one model.resolution_pos
      model.sensitivity).2, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsilent.2.1
  · exact Eventually.of_forall fun d => by
      rw [← mean_const d 0]
      exact mean_mono fun _ => Nat.cast_nonneg _
  · apply Eventually.of_forall
    intro d
    apply mean_mono
    intro x
    have hwrite := model.premiseP d x
    by_cases hbin : tailRecord (model.readout d) model.resolution x =
      tailRecord (model.readout d) model.resolution (antipode d x)
    · simp [indicator, hbin] at *
      exact_mod_cast hwrite
    · simp [indicator, hbin] at *
      exact_mod_cast hwrite

/-- The surface lapse for an interior Schwarzschild model in units `G = c = 1`. -/
noncomputable def surfaceFactor (M R : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * M / R)

/-- Data of a uniform-density Schwarzschild interior at fixed positive mass. Density
may vary with radius across the family of stars. `pressureFormula` is the interior
Schwarzschild central-pressure formula (Schwarzschild 1916, Buchdahl 1959), assumed
on its domain where the surface is exterior and the denominator is nonzero. -/
structure UniformDensityPressure (M : ℝ) where
  density : ℝ → ℝ
  pressure : ℝ → ℝ
  densityPositive : ∀ R > 0, 0 < density R
  densityContinuous : ContinuousAt density (9 * M / 4)
  /-- Schwarzschild (1916), as used by Buchdahl (1959): the formula applies on the
  static domain with a nonzero denominator. -/
  pressureFormula : ∀ R, 2 * M < R → 3 * surfaceFactor M R - 1 ≠ 0 →
    pressure R = density R * (1 - surfaceFactor M R) / (3 * surfaceFactor M R - 1)

/-- Finiteness means the physical formula is defined, including at its denominator. -/
def FinitePositiveCentralPressure {M : ℝ} (model : UniformDensityPressure M) (R : ℝ) : Prop :=
  2 * M < R ∧ 3 * surfaceFactor M R - 1 ≠ 0 ∧ 0 < model.pressure R

/-- For positive mass and radius, a surface lapse exceeding one third is equivalent
to a radius exceeding `9M/4`. -/
theorem surfaceFactor_gt_third {M R : ℝ} (hR : 0 < R) :
    1 / 3 < surfaceFactor M R ↔ 9 * M / 4 < R := by
  unfold surfaceFactor
  have hnon := Real.sqrt_nonneg (1 - 2 * M / R)
  constructor
  · intro hs
    have hrad := Real.sqrt_pos.mp (show 0 < Real.sqrt (1 - 2 * M / R) by linarith)
    have hsq := Real.sq_sqrt hrad.le
    have hm : 2 * M / R < 8 / 9 := by nlinarith
    have := (div_lt_iff₀ hR).mp hm
    linarith
  · intro h
    have hm : 2 * M / R < 8 / 9 := (div_lt_iff₀ hR).mpr (by linarith)
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - 2 * M / R by linarith)
    by_contra! hs
    nlinarith

private theorem surfaceFactor_lt_one {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    (hstatic : 2 * M < R) : surfaceFactor M R < 1 := by
  have hmul : 0 < 2 * M / R := by positivity
  have hcompact : 2 * M / R < 1 := (div_lt_iff₀ hR).mpr (by simpa using hstatic)
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hcompact.le)
  unfold surfaceFactor
  nlinarith

/-- Buchdahl (1959), uniform density: the assumed Schwarzschild formula has finite,
positive central pressure precisely above `9M/4` (which implies `2M < R`).
The general bound for regular isotropic fluid spheres with outward nonincreasing
density is cited from Buchdahl, Phys. Rev. 116 (1959), 1027–1034.
The radius ratio has no asserted relation to the exponent `ω = 9/4`. -/
theorem buchdahl_uniform_density {M R : ℝ} (hM : 0 < M) (hR : 0 < R)
    (model : UniformDensityPressure M) :
    FinitePositiveCentralPressure model R ↔ 2 * M < R ∧ 9 * M / 4 < R := by
  rw [← surfaceFactor_gt_third hR]
  constructor
  · rintro ⟨hstatic, hden, hp⟩
    have hnum := sub_pos.mpr (surfaceFactor_lt_one hM hR hstatic)
    rw [model.pressureFormula R hstatic hden] at hp
    have hpos := (div_pos_iff.mp hp).resolve_right
      (fun h => (not_lt_of_ge (mul_pos (model.densityPositive R hR) hnum).le) h.1)
    exact ⟨hstatic, by linarith [hpos.2]⟩
  · rintro ⟨hstatic, hs⟩
    have hden : 0 < 3 * surfaceFactor M R - 1 := by linarith
    have hnum := sub_pos.mpr (surfaceFactor_lt_one hM hR hstatic)
    exact ⟨hstatic, hden.ne', by
      rw [model.pressureFormula R hstatic hden.ne']
      exact div_pos (mul_pos (model.densityPositive R hR) hnum) hden⟩

/-- For the uniform-density formula, approaching the limiting radius from above
sends the central pressure to positive infinity. The density has a positive,
continuous limit at the radius, as it does at fixed mass. -/
theorem buchdahl_pressure_diverges {M : ℝ} (hM : 0 < M) (model : UniformDensityPressure M) :
    Tendsto model.pressure (𝓝[>] (9 * M / 4)) atTop := by
  let R₀ : ℝ := 9 * M / 4
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hlapse : surfaceFactor M R₀ = 1 / 3 := by
    unfold surfaceFactor
    rw [show 1 - 2 * M / R₀ = (1 / 3 : ℝ)^2 by
      dsimp [R₀]
      field_simp
      ring, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hcont : ContinuousAt (surfaceFactor M) R₀ := by
    unfold surfaceFactor
    exact (continuousAt_const.sub (continuousAt_const.div continuousAt_id hR₀.ne')).sqrt
  have hnum : Tendsto (fun R => model.density R * (1 - surfaceFactor M R))
      (𝓝[>] R₀) (𝓝 (model.density R₀ * (1 - 1 / 3))) := by
    rw [← hlapse]
    exact (model.densityContinuous.mul (continuousAt_const.sub hcont)).continuousWithinAt
  have hden : Tendsto (fun R => 3 * surfaceFactor M R - 1) (𝓝[>] R₀) (𝓝 0) := by
    have hz : 3 * surfaceFactor M R₀ - 1 = 0 := by rw [hlapse]; norm_num
    rw [← hz]
    exact ((continuousAt_const.mul hcont).sub continuousAt_const).continuousWithinAt
  have hright : ∀ᶠ R in 𝓝[>] R₀, R₀ < R := self_mem_nhdsWithin
  have hpos : ∀ᶠ R in 𝓝[>] R₀, 0 < 3 * surfaceFactor M R - 1 := by
    filter_upwards [hright] with R h
    have := (surfaceFactor_gt_third (hR₀.trans h)).mpr h
    linarith
  have hinv := (tendsto_nhdsWithin_iff.mpr ⟨hden, hpos⟩ :
    Tendsto (fun R => 3 * surfaceFactor M R - 1) (𝓝[>] R₀) (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  have hprod := hnum.pos_mul_atTop
    (mul_pos (model.densityPositive R₀ hR₀) (by norm_num)) hinv
  apply hprod.congr'
  filter_upwards [hright, hpos] with R h hp
  rw [model.pressureFormula R (by dsimp [R₀] at h; linarith) hp.ne', div_eq_mul_inv]
  rfl

end Unification.Collapse

#print axioms Unification.Collapse.matrix_record_cut_floor
#print axioms Unification.Collapse.dimension_dial
#print axioms Unification.Collapse.least_dimension_with_excess
#print axioms Unification.Collapse.three_is_least_dimension_with_excess
#print axioms Unification.Collapse.distinct_triangle_card
#print axioms Unification.Collapse.phase_invariance_extends_at_one_part
#print axioms Unification.Collapse.triangle_needs_three_parts
#print axioms Unification.Collapse.mean_const
#print axioms Unification.Collapse.mean_mono
#print axioms Unification.Collapse.mean_add
#print axioms Unification.Collapse.mean_sub
#print axioms Unification.Collapse.mean_mul_left
#print axioms Unification.Collapse.mean_succ
#print axioms Unification.Collapse.variance_second_moment
#print axioms Unification.Collapse.cube_variance_le
#print axioms Unification.Collapse.cube_variance_normalized
#print axioms Unification.Collapse.probability_nonneg
#print axioms Unification.Collapse.cube_chebyshev
#print axioms Unification.Collapse.concentration_kills_information
#print axioms Unification.Collapse.probability_compl
#print axioms Unification.Collapse.antipode_distance
#print axioms Unification.Collapse.disagreement_le_two_tails
#print axioms Unification.Collapse.infinite_whole_changes_unregistered
#print axioms Unification.Collapse.collapse_ends_registered_time
#print axioms Unification.Collapse.surfaceFactor_gt_third
#print axioms Unification.Collapse.surfaceFactor_lt_one
#print axioms Unification.Collapse.buchdahl_uniform_density
#print axioms Unification.Collapse.buchdahl_pressure_diverges
