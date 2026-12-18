import Unification.RegistrationHeat.WitnessCovariant
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A witness on an extended region with non-constant fields

`capstone_inhabited` and `capstone_inhabited_covariant` use a one-point region, where
`SpacetimeHorizonField`'s `div` and `extDeriv` are the zero maps and conservation, the contracted
Bianchi identity and metric compatibility hold as `0 = 0`. This module gives a region with
infinitely many points, difference operators that act on every field, and `T`, `R` that vary.

**Why a lattice, and not ℝ with the Fréchet derivative.** `SpacetimeDiffGeom` asks for `div`,
`extDeriv` as linear maps on *all* functions `M → ℝ`, and for `connected_const` for *all* of them.
Mathlib's `deriv` fails both on `M = ℝ`: it is not additive (`deriv_not_additive`, from the step
function `step` and `id − step`, neither differentiable at `0`), so no linear map has it as its
underlying function, nor as a component of a linear `extDeriv` (`no_linearMap_eq_deriv`,
`no_extDeriv_component_deriv`); and it vanishes everywhere on `step`, which is not
constant (`deriv_step`, `step_not_const`). The missing piece for a continuum witness is a form of
`SpacetimeDiffGeom` whose operators act on a space of differentiable fields; it is not built here.

**The region** (`LatticeData`, `LatticeData.field`). Points `(m, n) ∈ ℤ × ℤ`: `m` labels the
frame's timelike direction `x⁰`, `n` one spatial direction `x^j` (`j ≠ 0`), spacing `h > 0`. The
differences are `Δ₀ f (m, n) = (f (m, n) − f (m − 1, n)) / h` and
`Δ₁ f (m, n) = (f (m, n + 1) − f (m, n)) / h`; `extDeriv f = (Δ₀ f) e⁰ + (Δ₁ f) e^j` and
`(div A)_b = −Δ₀ A_{0b} + Δ₁ A_{jb}` (the signs are `g^{00} = −1`, `g^{jj} = 1`).

**The fields.** `T (m, n) = ρ(n) e₀e₀ + g(n − m) ℓℓ`: static dust with a density that varies along
`x^j`, and a null pulse with profile `g` moving along `+x^j` (`ℓ = −e⁰ + e^j`, null). `R` is the
trace-reversed `T`: `R = α (T − tr_G T / (d − 2) G)`, `α = 2π / (ħ σ ln 2)` (`traceReversed`).

**THEOREMS.**
* `metric_compat`: `div (f G) = extDeriv f` for every field `f`.
* `conservation`: `div T = 0`. The two differences cancel for the pulse (`Δ₀` and `Δ₁` of
  `g(n − m)` are opposite) and `Δ₀` of the static density is zero; `space_term_ne_zero`: the
  spatial term alone is not zero.
* `bianchi_of_traceReversed` (any region, any linear operators with metric compatibility and
  `div T = 0`): the trace-reversed `R` satisfies `div R = ½ extDeriv (tr_G R)`. On the lattice:
  `trace_R`: `tr_G R = 2 α ρ(n) / (d − 2)`; `extDeriv_trace_R_ne_zero`, `div_R_ne_zero`: both sides
  of the identity are nonzero when `ρ` varies.
* `connected`: a field with `extDeriv f = 0` is constant on `ℤ × ℤ`.
* `T_ne_time`, `T_ne_space`, `R_ne_space`: `T` changes along both labels and `R` along `x^j`.
* `point`: every point carries a `WitnessPoint` (`flux_eq` from `R = traceReversed T`).
* `capstone_inhabited_extended`: on this region, whole emitters (`LostRegistrars`, `HorizonCut`)
  satisfy every hypothesis of `einstein_of_horizonSaturated_mergeFree`, with positive bits and
  Einstein's equation. `capstone_inhabited_extended_covariant`: the same for covariant clocks
  with weights and `weighted_einstein_of_horizonSaturated_mergeFree`.

**NOT SHOWN.** That `R` is the Ricci tensor of a metric: it is chosen as the trace-reversed `T`, so
that Einstein's equation holds; the contracted Bianchi identity is proved for this `R` from
conservation and metric compatibility, not from a metric. A continuum region (see above). The
derivative operators are difference quotients on a lattice; that the region's points are
registration sites is a reading.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real Jacobson Matrix

noncomputable section

variable {d : ℕ}

/-! ## The trace-reversed curvature satisfies the contracted Bianchi identity -/

theorem minkowskiTrace_sub_smul (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    minkowskiTrace (A - c • minkowskiMatrix d) = minkowskiTrace A - c * d := by
  unfold minkowskiTrace
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    minkowskiMatrix_mul_self, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

theorem minkowskiTrace_smul' (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    minkowskiTrace (c • A) = c * minkowskiTrace A := by
  unfold minkowskiTrace
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- The trace-reversed tensor `α (T − tr_G T / (d − 2) G)`. -/
def traceReversed (α : ℝ) (T : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  α • (T - (minkowskiTrace T / ((d : ℝ) - 2)) • minkowskiMatrix d)

/-- **THEOREM** (Bianchi for the trace-reversed tensor). On any region with linear `div`,
`extDeriv` satisfying metric compatibility, if `div T = 0` then `R = α (T − tr T/(d−2) G)` satisfies
the contracted Bianchi identity `div R = ½ extDeriv (tr_G R)`, in `d ≥ 3`. -/
theorem bianchi_of_traceReversed {M : Type*} (hd : 3 ≤ d)
    (div : (M → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (M → Fin d → ℝ))
    (extDeriv : (M → ℝ) →ₗ[ℝ] (M → Fin d → ℝ))
    (hmc : ∀ f, div (scalarMetricField d f) = extDeriv f)
    (T : M → Matrix (Fin d) (Fin d) ℝ) (hT : div T = 0) (α : ℝ) :
    div (fun x => traceReversed α (T x)) =
      (1 / 2 : ℝ) • extDeriv (fun x => minkowskiTrace (traceReversed α (T x))) := by
  set s : M → ℝ := fun x => minkowskiTrace (T x) / ((d : ℝ) - 2)
  have hR : (fun x => traceReversed α (T x)) = α • (T - scalarMetricField d s) := by
    funext x; rfl
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have htr : (fun x => minkowskiTrace (traceReversed α (T x))) = (-2 * α) • s := by
    funext x
    simp only [traceReversed, minkowskiTrace_smul', minkowskiTrace_sub_smul, Pi.smul_apply,
      smul_eq_mul, s]
    field_simp
    ring
  rw [hR, htr, map_smul, map_sub, hT, hmc, map_smul, smul_smul, zero_sub, smul_neg, ← neg_smul]
  congr 1
  ring

/-! ## The lattice region -/

/-- The data of the lattice witness. `j` is the spatial direction, `h` the spacing, `ρ` the static
dust density along `x^j`, `g` the profile of the null pulse; the rest as in `WitnessData`. -/
structure LatticeData (d : ℕ) [NeZero d] where
  j : Fin d
  j_ne : j ≠ 0
  three_le : 3 ≤ d
  h : ℝ
  h_pos : 0 < h
  ρ : ℤ → ℝ
  ρ_pos : ∀ n, 0 < ρ n
  g : ℤ → ℝ
  g_nonneg : ∀ u, 0 ≤ g u
  σ : ℝ
  ħ : ℝ
  κ : ℝ
  c : ℝ
  A₀ : ℝ
  σ_pos : 0 < σ
  ħ_pos : 0 < ħ
  κ_pos : 0 < κ
  c_pos : 0 < c
  A₀_nonneg : 0 ≤ A₀

namespace LatticeData

variable [NeZero d] (D : LatticeData d)

/-! ### The difference operators -/

/-- The difference along the timelike label, backward: `(f (m, n) − f (m − 1, n)) / h`. -/
def Δ₀ (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ := (f x - f (x.1 - 1, x.2)) / D.h

/-- The difference along `x^j`, forward: `(f (m, n + 1) − f (m, n)) / h`. -/
def Δ₁ (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : ℝ := (f (x.1, x.2 + 1) - f x) / D.h

/-- The differential: `(Δ₀ f) e⁰ + (Δ₁ f) e^j`. -/
def extDerivFun (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : Fin d → ℝ :=
  Pi.single 0 (D.Δ₀ f x) + Pi.single D.j (D.Δ₁ f x)

/-- The divergence: `(div A)_b = −Δ₀ A_{0b} + Δ₁ A_{jb}`. -/
def divFun (A : ℤ × ℤ → Matrix (Fin d) (Fin d) ℝ) (x : ℤ × ℤ) (b : Fin d) : ℝ :=
  -D.Δ₀ (fun y => A y 0 b) x + D.Δ₁ (fun y => A y D.j b) x

/-- The differential as a linear map. -/
def extDeriv : (ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ → Fin d → ℝ) where
  toFun := D.extDerivFun
  map_add' f f' := by
    funext x i
    simp only [extDerivFun, Δ₀, Δ₁, Pi.add_apply, Pi.single_apply]
    split_ifs <;> ring
  map_smul' a f := by
    funext x i
    simp only [extDerivFun, Δ₀, Δ₁, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
      RingHom.id_apply]
    split_ifs <;> ring

/-- The divergence as a linear map. -/
def div : (ℤ × ℤ → Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (ℤ × ℤ → Fin d → ℝ) where
  toFun := D.divFun
  map_add' A A' := by
    funext x b
    simp only [divFun, Δ₀, Δ₁, Pi.add_apply, Matrix.add_apply]
    ring
  map_smul' a A := by
    funext x b
    simp only [divFun, Δ₀, Δ₁, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem extDeriv_apply (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : D.extDeriv f x = D.extDerivFun f x := rfl

theorem div_apply (A : ℤ × ℤ → Matrix (Fin d) (Fin d) ℝ) (x : ℤ × ℤ) (b : Fin d) :
    D.div A x b = D.divFun A x b := rfl

theorem j_val_ne : D.j.val ≠ 0 := fun h => D.j_ne (Fin.ext (by simpa using h))

theorem G_zero (b : Fin d) : minkowskiMatrix d 0 b = if b = 0 then -1 else 0 := by
  rw [minkowskiMatrix, Matrix.diagonal_apply]
  by_cases hb : b = 0
  · subst hb; simp
  · simp [hb, Ne.symm hb]

theorem G_j (b : Fin d) : minkowskiMatrix d D.j b = if b = D.j then 1 else 0 := by
  rw [minkowskiMatrix, Matrix.diagonal_apply]
  by_cases hb : b = D.j
  · subst hb; simp [D.j_val_ne]
  · simp [hb, Ne.symm hb]

theorem extDerivFun_zero (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : D.extDerivFun f x 0 = D.Δ₀ f x := by
  simp [extDerivFun, Pi.single_apply, D.j_ne.symm]

theorem extDerivFun_j (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) : D.extDerivFun f x D.j = D.Δ₁ f x := by
  simp [extDerivFun, Pi.single_apply, D.j_ne]

/-- **THEOREM** (metric compatibility). `div (f G) = extDeriv f` for every field `f`. -/
theorem metric_compat (f : ℤ × ℤ → ℝ) : D.div (scalarMetricField d f) = D.extDeriv f := by
  funext x b
  rw [div_apply, extDeriv_apply]
  simp only [divFun, scalarMetricField, Matrix.smul_apply, smul_eq_mul, G_zero, D.G_j]
  by_cases hb0 : b = 0
  · subst hb0
    rw [D.extDerivFun_zero]
    simp only [Ne.symm D.j_ne, ite_false, Δ₀, Δ₁, ite_true]
    ring
  · by_cases hbj : b = D.j
    · subst hbj
      rw [D.extDerivFun_j]
      simp only [hb0, ite_true, ite_false, Δ₀, Δ₁, D.j_ne]
      ring
    · simp only [hb0, hbj, ite_false, extDerivFun, Pi.add_apply, Pi.single_apply, Δ₀, Δ₁]
      ring

/-- **THEOREM** (connectedness). On `ℤ × ℤ` a field with zero differential is constant. -/
theorem int_const {f : ℤ → ℝ} (hf : ∀ n, f (n + 1) = f n) (n : ℤ) : f n = f 0 := by
  refine Int.induction_on n rfl (fun i ih => by rw [hf, ih]) (fun i ih => ?_)
  have := hf (-(i : ℤ) - 1)
  rw [show -(i : ℤ) - 1 + 1 = -i by ring] at this
  rw [← ih, ← this]

theorem connected (f : ℤ × ℤ → ℝ) (hf : D.extDeriv f = 0) : ∃ c : ℝ, ∀ x, f x = c := by
  have hh := D.h_pos.ne'
  have h0 : ∀ x, f x = f (x.1 - 1, x.2) := fun x => by
    have := congrFun (congrFun hf x) 0
    rw [extDeriv_apply, extDerivFun_zero] at this
    have := (div_eq_zero_iff.1 this).resolve_right hh
    linarith
  have h1 : ∀ x : ℤ × ℤ, f (x.1, x.2 + 1) = f x := fun x => by
    have := congrFun (congrFun hf x) D.j
    rw [extDeriv_apply, extDerivFun_j] at this
    have := (div_eq_zero_iff.1 this).resolve_right hh
    linarith
  refine ⟨f (0, 0), fun ⟨m, n⟩ => ?_⟩
  have hm : f (m, n) = f (0, n) := int_const (f := fun m => f (m, n))
    (fun m => by have := h0 (m + 1, n); simpa using this) m
  have hn : f (0, n) = f (0, 0) := int_const (f := fun n => f (0, n)) (fun n => h1 (0, n)) n
  rw [hm, hn]

/-! ### The fields -/

/-- The pulse direction, lower index: `ℓ = −e⁰ + e^j`. -/
def ℓ : Fin d → ℝ := Pi.single 0 (-1) + Pi.single D.j 1

theorem ℓ_zero : D.ℓ 0 = -1 := by simp [ℓ, Pi.single_apply, D.j_ne.symm]

theorem ℓ_j : D.ℓ D.j = 1 := by simp [ℓ, Pi.single_apply, D.j_ne]

/-- The stress-energy at `(m, n)`: `ρ(n) e₀e₀ + g(n − m) ℓℓ`. -/
def Tat (x : ℤ × ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  dustT (D.ρ x.2) + D.g (x.2 - x.1) • vecMulVec D.ℓ D.ℓ

theorem dustT_j_row (ρ : ℝ) (b : Fin d) : dustT ρ D.j b = 0 := by
  simp [dustT, Matrix.diagonal_apply, Pi.single_apply, D.j_ne]

theorem Tat_zero_row (x : ℤ × ℤ) (b : Fin d) :
    D.Tat x 0 b = dustT (D.ρ x.2) 0 b - D.g (x.2 - x.1) * D.ℓ b := by
  simp only [Tat, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, D.ℓ_zero, smul_eq_mul]
  ring

theorem Tat_j_row (x : ℤ × ℤ) (b : Fin d) : D.Tat x D.j b = D.g (x.2 - x.1) * D.ℓ b := by
  simp only [Tat, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, D.ℓ_j, smul_eq_mul,
    D.dustT_j_row]
  ring

/-- **THEOREM** (conservation). `div T = 0`: the static density has zero timelike difference, and
the two differences of the pulse `g(n − m)` cancel. -/
theorem conservation : D.div D.Tat = 0 := by
  funext x b
  obtain ⟨m, n⟩ := x
  rw [div_apply]
  simp only [divFun, Δ₀, Δ₁, D.Tat_zero_row, D.Tat_j_row, Pi.zero_apply]
  rw [show n - (m - 1) = n + 1 - m by ring]
  ring

/-- **THEOREM** (the spatial term alone is not zero). Where the pulse profile changes, the
difference of `T_{jj}` along `x^j` is not zero, so `conservation` is a cancellation. -/
theorem space_term_ne_zero (hg : D.g 1 ≠ D.g 0) :
    D.Δ₁ (fun y => D.Tat y D.j D.j) (0, 0) ≠ 0 := by
  simp only [Δ₁, D.Tat_j_row, D.ℓ_j, mul_one]
  intro h
  have := (div_eq_zero_iff.1 h).resolve_right D.h_pos.ne'
  apply hg
  simpa using sub_eq_zero.1 this

theorem ℓ_dotProduct (k : Fin d → ℝ) : D.ℓ ⬝ᵥ k = -k 0 + k D.j := by
  simp [ℓ, dotProduct, Pi.single_apply, Finset.sum_add_distrib, add_mul]

theorem quad_vecMulVec (v k : Fin d → ℝ) : k ⬝ᵥ (vecMulVec v v *ᵥ k) = (v ⬝ᵥ k) ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **THEOREM**. `k·T k = ρ(n) k₀² + g(n − m) (ℓ·k)²`. -/
theorem quad (x : ℤ × ℤ) (k : Fin d → ℝ) :
    k ⬝ᵥ (D.Tat x *ᵥ k) = D.ρ x.2 * k 0 ^ 2 + D.g (x.2 - x.1) * (D.ℓ ⬝ᵥ k) ^ 2 := by
  rw [Tat, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, dust_quad,
    quad_vecMulVec, smul_eq_mul]

theorem quad_nonneg (x : ℤ × ℤ) (k : Fin d → ℝ) : 0 ≤ k ⬝ᵥ (D.Tat x *ᵥ k) := by
  rw [D.quad]
  have := D.ρ_pos x.2; have := D.g_nonneg (x.2 - x.1)
  positivity

theorem quad_pos (x : ℤ × ℤ) {k : Fin d → ℝ} (hk : IsNull k) : 0 < k ⬝ᵥ (D.Tat x *ᵥ k) := by
  rw [D.quad]
  have h1 : 0 < D.ρ x.2 * k 0 ^ 2 :=
    mul_pos (D.ρ_pos x.2) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (null_time_ne_zero hk)).symm)
  have h2 : 0 ≤ D.g (x.2 - x.1) * (D.ℓ ⬝ᵥ k) ^ 2 := mul_nonneg (D.g_nonneg _) (sq_nonneg _)
  linarith

theorem Tat_symm (x : ℤ × ℤ) : (D.Tat x).IsSymm :=
  (dustT_symm _).add (Matrix.IsSymm.smul (transpose_vecMulVec D.ℓ D.ℓ) _)

/-- The coupling `2π / (ħ σ ln 2)`. -/
def α : ℝ := couplingConstant D.ħ (D.σ * Real.log 2)

theorem α_pos : 0 < D.α := by
  have := D.ħ_pos; have := D.σ_pos; have := Real.log_pos one_lt_two; have := Real.pi_pos
  unfold α couplingConstant; positivity

/-- The Unruh temperature `ħ κ / 2π`. -/
def TU : ℝ := D.ħ * D.κ / (2 * Real.pi)

/-- The curvature at `(m, n)`: the trace-reversed `T`. -/
def Rat (x : ℤ × ℤ) : Matrix (Fin d) (Fin d) ℝ := traceReversed D.α (D.Tat x)

theorem Rat_symm (x : ℤ × ℤ) : (D.Rat x).IsSymm :=
  ((D.Tat_symm x).sub ((minkowskiMatrix_isSymm d).smul _)).smul _

/-- **THEOREM**. On the null cone `k·R k = α k·T k`. -/
theorem Rat_quad_null (x : ℤ × ℤ) {k : Fin d → ℝ} (hk : IsNull k) :
    k ⬝ᵥ (D.Rat x *ᵥ k) = D.α * (k ⬝ᵥ (D.Tat x *ᵥ k)) := by
  have h0 : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  rw [Rat, traceReversed, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec,
    dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, h0, smul_zero, sub_zero, smul_eq_mul]

/-- The local horizon at `(m, n)`. `δA k = c α k·T k` for every `k`, equal to `c k·R k` on the
null cone (`Rat_quad_null`). -/
def horizonAt (x : ℤ × ℤ) : HorizonGeometry d where
  T := D.Tat x
  R := D.Rat x
  T_symm := D.Tat_symm x
  R_symm := D.Rat_symm x
  η := D.σ * Real.log 2
  η_pos := densityEta_pos D.σ_pos
  ħ := D.ħ
  ħ_pos := D.ħ_pos
  κ := D.κ
  κ_pos := D.κ_pos
  c := D.c
  c_pos := D.c_pos
  deltaQ k := (D.κ * D.c) * (k ⬝ᵥ (D.Tat x *ᵥ k))
  deltaA k := D.c * (D.α * (k ⬝ᵥ (D.Tat x *ᵥ k)))
  TU := D.TU
  heat_flux _ _ := rfl
  unruh_temp := rfl
  raychaudhuri_area k hk := by rw [D.Rat_quad_null x hk]

/-- **The lattice region**: `ℤ × ℤ` with the difference operators, `T` and the trace-reversed
`R`. Conservation, the contracted Bianchi identity, metric compatibility and connectedness are
proved. -/
def field : SpacetimeHorizonField (ℤ × ℤ) d where
  T := D.Tat
  R := D.Rat
  div := D.div
  extDeriv := D.extDeriv
  div_T_eq_zero := D.conservation
  contracted_bianchi :=
    bianchi_of_traceReversed D.three_le D.div D.extDeriv D.metric_compat D.Tat D.conservation D.α
  div_scalar_metric := D.metric_compat
  connected_const := D.connected
  η := D.σ * Real.log 2
  η_pos := densityEta_pos D.σ_pos
  ħ := D.ħ
  ħ_pos := D.ħ_pos
  c := D.c
  c_pos := D.c_pos
  horizon := D.horizonAt
  horizon_T _ := rfl
  horizon_R _ := rfl
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- **CONSTRUCTION**. Every point of the lattice carries a `WitnessPoint`. -/
def point (x : ℤ × ℤ) : WitnessPoint (D.field.horizon x) where
  σ := D.σ
  σ_pos := D.σ_pos
  A₀ := D.A₀
  A₀_nonneg := D.A₀_nonneg
  deltaA_nonneg k := mul_nonneg D.c_pos.le (mul_nonneg D.α_pos.le (D.quad_nonneg x k))
  deltaA_pos k hk := mul_pos D.c_pos (mul_pos D.α_pos (D.quad_pos x hk))
  flux_eq k _ := by
    change (D.κ * D.c) * (k ⬝ᵥ (D.Tat x *ᵥ k)) =
      D.TU * (Real.log 2 * (D.σ * (D.c * (D.α * (k ⬝ᵥ (D.Tat x *ᵥ k))))))
    have := D.ħ_pos.ne'; have := D.σ_pos.ne'; have := (Real.log_pos one_lt_two).ne'
    have := Real.pi_pos.ne'
    unfold TU α couplingConstant
    field_simp

/-! ### The fields are not constant, and the identities are not `0 = 0` -/

theorem Tat_jj (x : ℤ × ℤ) : D.Tat x D.j D.j = D.g (x.2 - x.1) := by
  rw [D.Tat_j_row, D.ℓ_j, mul_one]

/-- **THEOREM**. `T` changes along the timelike label where the pulse profile does. -/
theorem T_ne_time (hg : D.g 0 ≠ D.g (-1)) : D.Tat (0, 0) ≠ D.Tat (1, 0) := fun h => by
  have := congrFun (congrFun h D.j) D.j
  rw [D.Tat_jj, D.Tat_jj] at this
  exact hg (by simpa using this)

/-- **THEOREM**. `T` changes along `x^j` where the pulse profile does. -/
theorem T_ne_space (hg : D.g 0 ≠ D.g 1) : D.Tat (0, 0) ≠ D.Tat (0, 1) := fun h => by
  have := congrFun (congrFun h D.j) D.j
  rw [D.Tat_jj, D.Tat_jj] at this
  exact hg (by simpa using this)

theorem minkowskiTrace_dustT (ρ : ℝ) : minkowskiTrace (dustT (d := d) ρ) = -ρ := by
  rw [minkowskiTrace_eq]
  have : ∀ i ∈ Finset.univ.erase (0 : Fin d), dustT (d := d) ρ i i = 0 := fun i hi => by
    simp [dustT, Pi.single_apply, Finset.ne_of_mem_erase hi]
  rw [Finset.sum_eq_zero this]
  simp [dustT]

theorem minkowskiTrace_ℓℓ : minkowskiTrace (vecMulVec D.ℓ D.ℓ) = 0 := by
  unfold minkowskiTrace
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  change minkowskiForm D.ℓ D.ℓ = 0
  rw [minkowskiForm_eq, D.ℓ_zero]
  have : ∀ i ∈ Finset.univ.erase (0 : Fin d), D.ℓ i * D.ℓ i = if i = D.j then 1 else 0 :=
    fun i hi => by
      have hi0 := Finset.ne_of_mem_erase hi
      by_cases hij : i = D.j
      · subst hij; rw [D.ℓ_j]; simp
      · simp [ℓ, Pi.single_apply, hi0, hij]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.univ.erase (0 : Fin d)) D.j]
  simp [D.j_ne]

/-- **THEOREM**. `tr_G R = 2 α ρ(n) / (d − 2)` at `(m, n)`. -/
theorem trace_R (x : ℤ × ℤ) :
    minkowskiTrace (D.Rat x) = 2 * D.α * D.ρ x.2 / ((d : ℝ) - 2) := by
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast D.three_le
    linarith
  have hT : minkowskiTrace (D.Tat x) = -D.ρ x.2 := by
    rw [Tat]
    unfold minkowskiTrace
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul]
    have h1 := minkowskiTrace_dustT (d := d) (D.ρ x.2)
    have h2 := D.minkowskiTrace_ℓℓ
    unfold minkowskiTrace at h1 h2
    rw [h1, h2, smul_zero, add_zero]
  rw [Rat, traceReversed, minkowskiTrace_smul', minkowskiTrace_sub_smul, hT]
  field_simp
  ring

/-- **THEOREM** (Bianchi is not `0 = 0`). Where the dust density changes along `x^j`, the
differential of `tr_G R` is not zero. -/
theorem extDeriv_trace_R_ne_zero (hρ : D.ρ 1 ≠ D.ρ 0) :
    D.extDeriv (fun x => minkowskiTrace (D.Rat x)) ≠ 0 := fun h => by
  have := congrFun (congrFun h (0, 0)) D.j
  rw [extDeriv_apply, extDerivFun_j] at this
  simp only [Δ₁, D.trace_R, Pi.zero_apply] at this
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast D.three_le
    linarith
  have h1 := (div_eq_zero_iff.1 this).resolve_right D.h_pos.ne'
  have h2 : 2 * D.α * D.ρ 1 = 2 * D.α * D.ρ 0 := by
    have := sub_eq_zero.1 h1
    simp only [zero_add] at this
    field_simp at this
    linarith
  exact hρ (mul_left_cancel₀ (mul_pos two_pos D.α_pos).ne' h2)

/-- **THEOREM**. Where the dust density changes along `x^j`, `div R ≠ 0`. -/
theorem div_R_ne_zero (hρ : D.ρ 1 ≠ D.ρ 0) : D.div D.Rat ≠ 0 := fun h => by
  apply D.extDeriv_trace_R_ne_zero hρ
  have hb := D.field.contracted_bianchi
  change D.div D.Rat = (1 / 2 : ℝ) • D.extDeriv (fun x => minkowskiTrace (D.Rat x)) at hb
  rw [h] at hb
  have := congrArg (fun v => (2 : ℝ) • v) hb
  simp only [smul_zero, smul_smul] at this
  norm_num at this
  exact this.symm

/-- **THEOREM**. Where the dust density changes along `x^j`, `R` does. -/
theorem R_ne_space (hρ : D.ρ 1 ≠ D.ρ 0) : D.Rat (0, 0) ≠ D.Rat (0, 1) := fun h => by
  have := congrArg minkowskiTrace h
  rw [D.trace_R, D.trace_R] at this
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast D.three_le
    linarith
  have h2 : 2 * D.α * D.ρ 0 = 2 * D.α * D.ρ 1 := by
    simpa [div_left_inj' hd2] using this
  exact hρ (mul_left_cancel₀ (mul_pos two_pos D.α_pos).ne' h2).symm

end LatticeData

/-- The lattice data with `ρ(n) = 1 + n²`, a pulse `g(u) = 1` at `u = 0` and `0` elsewhere, spacing
`1` and every constant `1`, in the spatial direction `1`. -/
def unitLattice (d : ℕ) [NeZero d] (hd : 3 ≤ d) : LatticeData d where
  j := ⟨1, by omega⟩
  j_ne := fun h => by simpa using congrArg Fin.val h
  three_le := hd
  h := 1
  h_pos := one_pos
  ρ n := 1 + (n : ℝ) ^ 2
  ρ_pos n := by positivity
  g u := if u = 0 then 1 else 0
  g_nonneg u := by split_ifs <;> norm_num
  σ := 1
  ħ := 1
  κ := 1
  c := 1
  A₀ := 1
  σ_pos := one_pos
  ħ_pos := one_pos
  κ_pos := one_pos
  c_pos := one_pos
  A₀_nonneg := zero_le_one

theorem unitLattice_ρ [NeZero d] (hd : 3 ≤ d) : (unitLattice d hd).ρ 1 ≠ (unitLattice d hd).ρ 0 := by
  simp [unitLattice]

theorem unitLattice_g [NeZero d] (hd : 3 ≤ d) :
    (unitLattice d hd).g 0 ≠ (unitLattice d hd).g (-1) ∧
      (unitLattice d hd).g 0 ≠ (unitLattice d hd).g 1 ∧
      (unitLattice d hd).g 1 ≠ (unitLattice d hd).g 0 := by
  simp [unitLattice]

/-- The lattice operators of a region: `extDeriv` and `div` are the difference quotients with
spacing `h` along the timelike label and along `x^j`. -/
def LatticeOperators (F : SpacetimeHorizonField (ℤ × ℤ) d) [NeZero d] (h : ℝ) (j : Fin d) : Prop :=
  (∀ (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ), F.extDeriv f x =
      Pi.single 0 ((f x - f (x.1 - 1, x.2)) / h) + Pi.single j ((f (x.1, x.2 + 1) - f x) / h)) ∧
    ∀ (A : ℤ × ℤ → Matrix (Fin d) (Fin d) ℝ) (x : ℤ × ℤ) (b : Fin d), F.div A x b =
      -((A x 0 b - A (x.1 - 1, x.2) 0 b) / h) + (A (x.1, x.2 + 1) j b - A x j b) / h

theorem LatticeData.field_operators [NeZero d] (D : LatticeData d) :
    LatticeOperators D.field D.h D.j :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- **THEOREM** (`capstone_inhabited_extended`: whole emitters on an extended region). In every
`d ≥ 3` there is a horizon field on `ℤ × ℤ` whose `extDeriv` and `div` are difference quotients
(`LatticeOperators`, spacing `h > 0`, spatial direction `j ≠ 0`), whose `T` changes along both
labels and `R` along `x^j`, with `div R ≠ 0` and `extDeriv (tr R) ≠ 0` (so the contracted Bianchi
identity it satisfies is not `0 = 0`), and whole-emitter matter counts, cross-sections with one
`σ > 0` and horizon cuts at every point satisfying every hypothesis of
`einstein_of_horizonSaturated_mergeFree`, the balance, positive bits on every null generator, and
Einstein's equation. -/
theorem capstone_inhabited_extended {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : SpacetimeHorizonField (ℤ × ℤ) d) (h : ℝ) (j : Fin d),
      0 < h ∧ j ≠ 0 ∧ LatticeOperators F h j ∧
      F.T (0, 0) ≠ F.T (1, 0) ∧ F.T (0, 0) ≠ F.T (0, 1) ∧ F.R (0, 0) ≠ F.R (0, 1) ∧
      F.div F.R ≠ 0 ∧ F.extDeriv (fun x => minkowskiTrace (F.R x)) ≠ 0 ∧
      ∃ (L : ∀ x, LostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
        (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
        0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
        (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
        (∀ x, RegistrationBalance (L x) (C x)) ∧
        (∀ x k, IsNull k → 0 < (L x).bits k) ∧
        ∃ Λ : ℝ, ∀ x : ℤ × ℤ,
          F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
            Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have hne : NeZero d := ⟨by omega⟩
  set D := unitLattice d hd
  obtain ⟨g1, g2, g3⟩ := unitLattice_g (d := d) hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    region_capstone_whole hd D.field D.point D.σ_pos (fun _ => rfl)
  exact ⟨hne, D.field, D.h, D.j, D.h_pos, D.j_ne, D.field_operators, D.T_ne_time g1,
    D.T_ne_space g2, D.R_ne_space (unitLattice_ρ hd), D.div_R_ne_zero (unitLattice_ρ hd),
    D.extDeriv_trace_R_ne_zero (unitLattice_ρ hd),
    fun x => (D.point x).wholeLost, fun x => (D.point x).crossSection,
    fun x => (D.point x).wholeCut, D.σ, D.σ_pos, fun _ => rfl, h1, h2, h3, h4, h5, h6⟩

/-- **THEOREM** (`capstone_inhabited_extended_covariant`: covariant clocks on an extended region).
The region of `capstone_inhabited_extended`, with weighted matter counts whose emitters all have
the horizon's `ħ` and lose `b k > 0` with `b (t k) = |t| b k` (covariant linear clocks), the total
weight scaling as `|t|`, weighted horizon cuts, and every hypothesis of
`weighted_einstein_of_horizonSaturated_mergeFree`, the balance, positive bits on every null
generator, and Einstein's equation. -/
theorem capstone_inhabited_extended_covariant {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : SpacetimeHorizonField (ℤ × ℤ) d) (h : ℝ) (j : Fin d),
      0 < h ∧ j ≠ 0 ∧ LatticeOperators F h j ∧
      F.T (0, 0) ≠ F.T (1, 0) ∧ F.T (0, 0) ≠ F.T (0, 1) ∧ F.R (0, 0) ≠ F.R (0, 1) ∧
      F.div F.R ≠ 0 ∧ F.extDeriv (fun x => minkowskiTrace (F.R x)) ≠ 0 ∧
      ∃ (L : ∀ x, WeightedLostRegistrars (F.horizon x) Unit)
        (C : ∀ x, CrossSection (F.horizon x)) (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (σ : ℝ)
        (b : ℤ × ℤ → (Fin d → ℝ) → ℝ),
        0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
        (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
        (∀ x, WeightedBalance (L x) (C x)) ∧
        (∀ x k, IsNull k → 0 < (L x).bits k) ∧
        (∀ x, (L x).CovariantClocks (b x)) ∧ (∀ x, (L x).AtHorizonTick) ∧
        (∀ x k, IsNull k → ∀ t : ℝ, t ≠ 0 →
          ((L x).family (t • k)).totalWeight = |t| * ((L x).family k).totalWeight) ∧
        ∃ Λ : ℝ, ∀ x : ℤ × ℤ,
          F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
            Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have hne : NeZero d := ⟨by omega⟩
  set D := unitLattice d hd
  obtain ⟨g1, g2, g3⟩ := unitLattice_g (d := d) hd
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    region_capstone_covariant hd D.field D.point D.σ_pos (fun _ => rfl)
  exact ⟨hne, D.field, D.h, D.j, D.h_pos, D.j_ne, D.field_operators, D.T_ne_time g1,
    D.T_ne_space g2, D.R_ne_space (unitLattice_ρ hd), D.div_R_ne_zero (unitLattice_ρ hd),
    D.extDeriv_trace_R_ne_zero (unitLattice_ρ hd),
    fun x => (D.point x).covLost, fun x => (D.point x).crossSection,
    fun x => (D.point x).covCut, D.σ, fun x => covTicks (D.field.horizon x), D.σ_pos,
    fun _ => rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## Why not ℝ with `deriv` -/

/-- The step function: `1` on `[0, ∞)`, `0` below. -/
def step (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

theorem not_continuousAt_step : ¬ ContinuousAt step 0 := by
  intro h
  rw [Metric.continuousAt_iff] at h
  obtain ⟨δ, hδ, H⟩ := h (1 / 2) (by norm_num)
  have hx : dist (-δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]
    linarith
  have := H hx
  have hn : ¬ (0 : ℝ) ≤ -δ / 2 := by linarith
  simp only [step, hn, ite_false, le_refl, ite_true, Real.dist_eq] at this
  norm_num at this

/-- **THEOREM**. `deriv step = 0` everywhere. -/
theorem deriv_step (x : ℝ) : deriv step x = 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have : step =ᶠ[nhds x] fun _ => 0 :=
      (eventually_lt_nhds hx).mono fun y hy => by simp [step, not_le.2 hy]
    rw [this.deriv_eq, deriv_const]
  · exact deriv_zero_of_not_differentiableAt fun h => not_continuousAt_step h.continuousAt
  · have : step =ᶠ[nhds x] fun _ => 1 :=
      (eventually_gt_nhds hx).mono fun y hy => by simp [step, hy.le]
    rw [this.deriv_eq, deriv_const]

/-- **THEOREM**. The step function is not constant. -/
theorem step_not_const : ¬ ∃ c : ℝ, ∀ x, step x = c := fun ⟨c, hc⟩ => by
  have h0 := hc 0; have h1 := hc (-1)
  norm_num [step] at h0 h1
  linarith

/-- **THEOREM** (`deriv` is not additive on all functions). `deriv (step + (id − step)) 0 = 1`,
while `deriv step 0 + deriv (id − step) 0 = 0`. -/
theorem deriv_not_additive :
    deriv (step + (id - step)) 0 ≠ deriv step 0 + deriv (id - step) 0 := by
  have hsum : step + (id - step) = id := by funext x; simp
  have h2 : deriv (id - step) 0 = 0 := deriv_zero_of_not_differentiableAt fun h => by
    have : DifferentiableAt ℝ (id - (id - step)) 0 := differentiableAt_id.sub h
    rw [show id - (id - step) = step by funext x; simp] at this
    exact not_continuousAt_step this.continuousAt
  rw [hsum, deriv_id, deriv_step, h2]
  norm_num

/-- **THEOREM** (the continuum obstruction). No linear map on `ℝ → ℝ` has `deriv` as its function,
and `deriv` vanishes on the non-constant `step`. With `no_extDeriv_component_deriv`: on `M = ℝ` the
field `extDeriv` of `SpacetimeDiffGeom` cannot have `deriv` as a component, and an operator that
agreed with `deriv` on `step` would fail `connected_const`. -/
theorem no_linearMap_eq_deriv :
    (¬ ∃ D : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ), ∀ f, ⇑D f = deriv f) ∧
      (deriv step = 0 ∧ ¬ ∃ c : ℝ, ∀ x, step x = c) := by
  refine ⟨fun ⟨D, hD⟩ => deriv_not_additive ?_, funext deriv_step, step_not_const⟩
  have := congrFun (D.map_add step (id - step)) 0
  rw [hD, Pi.add_apply, hD, hD] at this
  exact this

/-- **THEOREM** (the continuum obstruction for `extDeriv`). On `M = ℝ`, no linear map
`(ℝ → ℝ) → (ℝ → Fin d → ℝ)` has `deriv` as its component along any one direction `i`. -/
theorem no_extDeriv_component_deriv (i : Fin d) :
    ¬ ∃ E : (ℝ → ℝ) →ₗ[ℝ] (ℝ → Fin d → ℝ), ∀ f x, E f x i = deriv f x := fun ⟨E, hE⟩ => by
  apply deriv_not_additive
  have := congrFun (congrFun (E.map_add step (id - step)) 0) i
  rw [Pi.add_apply, Pi.add_apply, hE, hE, hE] at this
  exact this

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.minkowskiTrace_sub_smul
#print axioms Unification.RegistrationCore.HorizonPencil.minkowskiTrace_smul'
#print axioms Unification.RegistrationCore.HorizonPencil.bianchi_of_traceReversed
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.extDeriv_apply
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.div_apply
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.j_val_ne
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.G_zero
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.G_j
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.extDerivFun_zero
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.extDerivFun_j
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.metric_compat
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.int_const
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.connected
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.ℓ_zero
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.ℓ_j
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.dustT_j_row
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.Tat_zero_row
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.Tat_j_row
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.conservation
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.space_term_ne_zero
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.ℓ_dotProduct
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.quad_vecMulVec
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.quad
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.quad_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.quad_pos
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.Tat_symm
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.α_pos
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.Rat_symm
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.Rat_quad_null
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.Tat_jj
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.T_ne_time
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.T_ne_space
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.minkowskiTrace_dustT
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.minkowskiTrace_ℓℓ
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.trace_R
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.extDeriv_trace_R_ne_zero
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.div_R_ne_zero
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.R_ne_space
#print axioms Unification.RegistrationCore.HorizonPencil.unitLattice_ρ
#print axioms Unification.RegistrationCore.HorizonPencil.unitLattice_g
#print axioms Unification.RegistrationCore.HorizonPencil.LatticeData.field_operators
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_extended
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_extended_covariant
#print axioms Unification.RegistrationCore.HorizonPencil.not_continuousAt_step
#print axioms Unification.RegistrationCore.HorizonPencil.deriv_step
#print axioms Unification.RegistrationCore.HorizonPencil.step_not_const
#print axioms Unification.RegistrationCore.HorizonPencil.deriv_not_additive
#print axioms Unification.RegistrationCore.HorizonPencil.no_linearMap_eq_deriv
#print axioms Unification.RegistrationCore.HorizonPencil.no_extDeriv_component_deriv
