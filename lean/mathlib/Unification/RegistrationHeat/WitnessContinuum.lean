import Unification.RegistrationHeat.FieldCapstone
import Unification.RegistrationHeat.WitnessExtended
import Unification.Geometry.SmoothRegion

/-!
# A continuum witness: smooth fields on ℝᵈ with real derivatives

`capstone_inhabited_extended` (`RegistrationHeat/WitnessExtended.lean`) carries the capstones'
hypotheses on the lattice `ℤ × ℤ`. Here the region is `ℝᵈ` itself, with the operators of
`Geometry/SmoothRegion.lean`: `extDeriv f = (∂_b f)_b` and `(div A)_b = Σ_a G^{aa} ∂_a A_{ab}`,
Fréchet derivatives of smooth fields, in the frame's coordinates (`G = diag(−1, 1, …, 1)`).

**The fields** (`ContinuumData`). `T(x) = ρ(x^j) e₀e₀ + g(x^j − x⁰) ℓℓ`, `ℓ = −e⁰ + e^j` null:
static dust whose density varies smoothly along `x^j`, plus a null pulse of smooth profile `g ≥ 0`
moving along `+x^j`. `R = α (T − tr_G T/(d − 2) G)`, `α = 2π/(ħ σ ln 2)` (`traceReversed`).
The instance `unitContinuum` has `ρ(s) = 1 + s²`, `g(s) = s²`, constants `1`.

**THEOREMS.**
* `partial_entry`: `∂_c T_{ab}(x) = [e₀e₀]_{ab} ρ′(x^j) δ_{cj} + ℓ_a ℓ_b g′(x^j − x⁰)(δ_{cj} − δ_{c0})`.
* `conservation`: `div T = 0`. The dust term has no `∂₀`; the two derivatives of the pulse cancel.
  `space_term`: the `∂_j` term of `(div T)_j` alone is `g′(x^j − x⁰)`, nonzero where the profile
  changes, so the conservation law is a cancellation of nonzero terms.
* `bianchi`: the contracted Bianchi identity for `R`, from conservation and metric compatibility
  (`field_bianchi_of_traceReversed`).
* `trace_R`, `extDeriv_trace_R`: `tr_G R = 2α ρ(x^j)/(d − 2)`, and its `x^j`-derivative is
  `2α ρ′(x^j)/(d − 2)`; `extDeriv_trace_R_ne_zero`, `div_R_ne_zero`: both sides of the identity
  are nonzero where `ρ′ ≠ 0`.
* `region`: the `FieldHorizonField` on `ℝᵈ`; connectedness is Mathlib's mean-value argument.
* `point`: every point carries a `WitnessPoint`.
* `capstone_inhabited_continuum`: in every `d ≥ 3`, on `ℝᵈ` with real derivatives, non-constant
  smooth `T` and `R`, `div R ≠ 0` and `extDeriv (tr R) ≠ 0`, whole-emitter counts, cross-sections
  and cuts satisfy every hypothesis of `field_einstein_of_horizonSaturated_mergeFree`, with
  positive bits and Einstein's equation. `capstone_inhabited_continuum_covariant`: the same with
  covariant weighted counts and `field_weighted_einstein_of_horizonSaturated_mergeFree`.

**NOT SHOWN.** That `R` is the Ricci tensor of a metric: here it is the trace-reversed `T`, and the
operators are those of the flat frame coordinates. `Geometry/ConformalFRW.lean` and
`RegistrationHeat/WitnessMetric.lean` give a witness whose `R` is computed from a metric.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real Jacobson Jacobson.SmoothRegion Matrix
open scoped ContDiff Topology

noncomputable section

variable {d : ℕ}

/-- The data of the continuum witness. -/
structure ContinuumData (d : ℕ) [NeZero d] where
  j : Fin d
  j_ne : j ≠ 0
  three_le : 3 ≤ d
  ρ : ℝ → ℝ
  ρ_smooth : ContDiff ℝ ∞ ρ
  ρ_pos : ∀ s, 0 < ρ s
  g : ℝ → ℝ
  g_smooth : ContDiff ℝ ∞ g
  g_nonneg : ∀ s, 0 ≤ g s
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

namespace ContinuumData

variable [NeZero d] (D : ContinuumData d)

/-- The region: all of `ℝᵈ`. -/
abbrev Pt (d : ℕ) := ↥(Set.univ : Set (Fin d → ℝ))

theorem j_val_ne : D.j.val ≠ 0 := fun h => D.j_ne (Fin.ext (by simpa using h))

/-- The coordinate `x^j`. -/
def pj : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) D.j

/-- The null coordinate `u = x^j − x⁰`. -/
def pu : (Fin d → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) D.j -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) 0

theorem pj_apply (y : Fin d → ℝ) : D.pj y = y D.j := rfl

theorem pu_apply (y : Fin d → ℝ) : D.pu y = y D.j - y 0 := rfl

/-- The pulse direction `ℓ = −e⁰ + e^j`. -/
def ℓ : Fin d → ℝ := Pi.single 0 (-1) + Pi.single D.j 1

theorem ℓ_zero : D.ℓ 0 = -1 := by simp [ℓ, Pi.single_apply, D.j_ne.symm]

theorem ℓ_j : D.ℓ D.j = 1 := by simp [ℓ, Pi.single_apply, D.j_ne]

theorem ℓ_other {c : Fin d} (h0 : c ≠ 0) (hj : c ≠ D.j) : D.ℓ c = 0 := by
  simp [ℓ, Pi.single_apply, h0, hj]

/-- The stress-energy at `x`: `ρ(x^j) e₀e₀ + g(x^j − x⁰) ℓℓ`. -/
def Tat (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  dustT (D.ρ (x D.j)) + D.g (x D.j - x 0) • vecMulVec D.ℓ D.ℓ

/-- The dust pattern `[e₀e₀]_{ab}`. -/
def e00 (a b : Fin d) : ℝ := dustT (d := d) 1 a b

theorem dustT_apply (r : ℝ) (a b : Fin d) : dustT (d := d) r a b = e00 a b * r := by
  simp only [e00, dustT, Matrix.diagonal_apply, Pi.single_apply]
  split_ifs <;> ring

/-- The entry `T_{ab}` as a function on `ℝᵈ`. -/
def entryFun (a b : Fin d) (y : Fin d → ℝ) : ℝ :=
  e00 a b * D.ρ (D.pj y) + (D.ℓ a * D.ℓ b) * D.g (D.pu y)

theorem Tat_apply (y : Fin d → ℝ) (a b : Fin d) : D.Tat y a b = D.entryFun a b y := by
  simp only [Tat, entryFun, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    dustT_apply, pj_apply, pu_apply]
  ring

theorem entryFun_smooth (a b : Fin d) : ContDiff ℝ ∞ (D.entryFun a b) :=
  (contDiff_const.mul (D.ρ_smooth.comp D.pj.contDiff)).add
    (contDiff_const.mul (D.g_smooth.comp D.pu.contDiff))

theorem entryFun_hasFDerivAt (a b : Fin d) (x : Fin d → ℝ) :
    HasFDerivAt (D.entryFun a b)
      (e00 a b • (deriv D.ρ (D.pj x) • D.pj) +
        (D.ℓ a * D.ℓ b) • (deriv D.g (D.pu x) • D.pu)) x := by
  have hρ := ((D.ρ_smooth.differentiable (by simp)) (D.pj x)).hasDerivAt.comp_hasFDerivAt x
    D.pj.hasFDerivAt
  have hg := ((D.g_smooth.differentiable (by simp)) (D.pu x)).hasDerivAt.comp_hasFDerivAt x
    D.pu.hasFDerivAt
  exact (hρ.const_mul (e00 a b)).add (hg.const_mul (D.ℓ a * D.ℓ b))

/-- **THEOREM** (the partial derivatives of `T`). -/
theorem partial_entry (a b c : Fin d) (x : Fin d → ℝ) :
    fderiv ℝ (D.entryFun a b) x (Pi.single c 1) =
      e00 a b * deriv D.ρ (x D.j) * (if D.j = c then 1 else 0) +
        D.ℓ a * D.ℓ b * deriv D.g (x D.j - x 0) *
          ((if D.j = c then 1 else 0) - (if (0 : Fin d) = c then 1 else 0)) := by
  rw [(D.entryFun_hasFDerivAt a b x).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul,
    pj_apply, pu_apply, Pi.single_apply]
  ring

/-! ### The region's fields are smooth -/

theorem T_mem : (fun x : Pt d => D.Tat x) ∈ tensors (Set.univ : Set (Fin d → ℝ)) :=
  fun a b => mem_scalars_of_contDiff _ (D.entryFun_smooth a b) fun x => D.Tat_apply x a b

/-- The coupling `2π / (ħ σ ln 2)`. -/
def α : ℝ := couplingConstant D.ħ (D.σ * Real.log 2)

theorem α_pos : 0 < D.α := by
  have := D.ħ_pos; have := D.σ_pos; have := Real.log_pos one_lt_two; have := Real.pi_pos
  unfold α couplingConstant; positivity

/-- The curvature at `x`: the trace-reversed `T`. -/
def Rat (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := traceReversed D.α (D.Tat x)

theorem R_mem : (fun x : Pt d => D.Rat x) ∈ tensors (Set.univ : Set (Fin d → ℝ)) := by
  have htr := trace_mem _ _ D.T_mem
  have hs := (scalars _).smul_mem (1 / ((d : ℝ) - 2)) htr
  have hm := metric_mem _ _ hs
  have h := (tensors _).smul_mem D.α ((tensors _).sub_mem D.T_mem hm)
  convert h using 1
  funext x
  simp only [Rat, traceReversed, Pi.smul_apply, Pi.sub_apply, scalarMetricField, smul_eq_mul]
  congr 2
  rw [div_eq_inv_mul, one_div]

/-! ### Conservation -/

theorem div_T_apply (x : Pt d) (b : Fin d) :
    div isOpen_univ ⟨fun x : Pt d => D.Tat x, D.T_mem⟩ x b =
      ∑ c, eta c * fderiv ℝ (D.entryFun c b) x (Pi.single c 1) := by
  change ∑ c, eta c * partialL isOpen_univ c (entry _ c b) x = _
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show entry ⟨fun x : Pt d => D.Tat x, D.T_mem⟩ c b =
    ⟨fun x : Pt d => D.Tat x c b, D.T_mem c b⟩ from rfl,
    partialL_of_contDiff isOpen_univ _ (D.entryFun c b) (fun y => D.Tat_apply y c b)]

theorem e00_j (b : Fin d) : e00 D.j b = 0 := by
  simp [e00, dustT, Matrix.diagonal_apply, Pi.single_apply, D.j_ne]

/-- **THEOREM** (conservation). `div T = 0`. -/
theorem conservation : div isOpen_univ ⟨fun x : Pt d => D.Tat x, D.T_mem⟩ = 0 := by
  funext x b
  rw [D.div_T_apply, Pi.zero_apply, Pi.zero_apply]
  rw [Fintype.sum_eq_add 0 D.j D.j_ne.symm]
  · simp only [D.partial_entry, D.e00_j, D.ℓ_zero, D.ℓ_j, D.j_ne, D.j_ne.symm, ite_true,
      ite_false, eta, Fin.val_zero, D.j_val_ne]
    ring
  · intro c ⟨h0, hj⟩
    simp only [D.partial_entry, Ne.symm h0, Ne.symm hj, ite_false]
    ring

/-- **THEOREM** (conservation is a cancellation). The `∂_j` term of `(div T)_j` is
`g′(x^j − x⁰)`. -/
theorem space_term (x : Fin d → ℝ) :
    eta D.j * fderiv ℝ (D.entryFun D.j D.j) x (Pi.single D.j 1) = deriv D.g (x D.j - x 0) := by
  simp only [D.partial_entry, D.e00_j, D.ℓ_j, D.j_ne.symm, ite_true, ite_false, eta,
    D.j_val_ne]
  ring

/-! ### The region -/

/-- The trace of `T`: the pulse is traceless. -/
theorem minkowskiTrace_ℓℓ : minkowskiTrace (vecMulVec D.ℓ D.ℓ) = 0 := by
  rw [minkowskiTrace_eq_sum, Fintype.sum_eq_add 0 D.j D.j_ne.symm]
  · simp only [vecMulVec_apply, D.ℓ_zero, D.ℓ_j, eta, Fin.val_zero, D.j_val_ne, ite_true,
      ite_false]
    ring
  · intro c ⟨h0, hj⟩
    simp [vecMulVec_apply, D.ℓ_other h0 hj]

theorem trace_T (x : Fin d → ℝ) : minkowskiTrace (D.Tat x) = -D.ρ (x D.j) := by
  rw [Tat]
  unfold minkowskiTrace
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul]
  have h1 := LatticeData.minkowskiTrace_dustT (d := d) (D.ρ (x D.j))
  have h2 := D.minkowskiTrace_ℓℓ
  unfold minkowskiTrace at h1 h2
  rw [h1, h2, smul_zero, add_zero]

include D in
theorem d_sub_two_pos : (0 : ℝ) < (d : ℝ) - 2 := by
  have : (3 : ℝ) ≤ d := by exact_mod_cast D.three_le
  linarith

/-- **THEOREM**. `tr_G R = 2α ρ(x^j)/(d − 2)`. -/
theorem trace_R (x : Fin d → ℝ) :
    minkowskiTrace (D.Rat x) = 2 * D.α * D.ρ (x D.j) / ((d : ℝ) - 2) := by
  have hd2 := D.d_sub_two_pos.ne'
  rw [Rat, traceReversed, minkowskiTrace_smul', minkowskiTrace_sub_smul, D.trace_T]
  field_simp
  ring

theorem traceR_mem : (fun x : Pt d => minkowskiTrace (D.Rat x)) ∈
    scalars (Set.univ : Set (Fin d → ℝ)) :=
  trace_mem _ _ D.R_mem

/-- **THEOREM** (Bianchi). `div R = ½ extDeriv (tr_G R)`. -/
theorem bianchi :
    div isOpen_univ ⟨fun x : Pt d => D.Rat x, D.R_mem⟩ =
      (1 / 2 : ℝ) • extDeriv isOpen_univ ⟨_, D.traceR_mem⟩ :=
  field_bianchi_of_traceReversed D.three_le _ _ (trace_mem _) (metric_mem _) _ _
    (metric_compat isOpen_univ) (fun x : Pt d => D.Tat x) D.T_mem D.conservation D.α D.R_mem
    D.traceR_mem

/-- **THEOREM** (the `x^j`-derivative of `tr_G R`). -/
theorem extDeriv_trace_R (x : Pt d) :
    extDeriv isOpen_univ ⟨_, D.traceR_mem⟩ x D.j =
      2 * D.α * deriv D.ρ ((x : Fin d → ℝ) D.j) / ((d : ℝ) - 2) := by
  change partialL isOpen_univ D.j ⟨_, D.traceR_mem⟩ x = _
  have hF : ∀ y : Pt d, minkowskiTrace (D.Rat y) = (2 * D.α / ((d : ℝ) - 2)) * D.ρ (D.pj y) :=
    fun y => by rw [D.trace_R, pj_apply]; ring
  rw [partialL_of_contDiff isOpen_univ _ (fun y => (2 * D.α / ((d : ℝ) - 2)) * D.ρ (D.pj y)) hF]
  have hρ := ((D.ρ_smooth.differentiable (by simp)) (D.pj x)).hasDerivAt.comp_hasFDerivAt
    (x : Fin d → ℝ) D.pj.hasFDerivAt
  have hT : HasFDerivAt (fun y => (2 * D.α / ((d : ℝ) - 2)) * D.ρ (D.pj y))
      ((2 * D.α / ((d : ℝ) - 2)) • (deriv D.ρ (D.pj x) • D.pj)) (x : Fin d → ℝ) :=
    hρ.const_mul _
  rw [hT.fderiv]
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, pj_apply, Pi.single_eq_same]
  ring

/-- **THEOREM** (Bianchi is not `0 = 0`). Where `ρ′ ≠ 0`, `extDeriv (tr_G R) ≠ 0`. -/
theorem extDeriv_trace_R_ne_zero (x : Pt d) (hρ : deriv D.ρ ((x : Fin d → ℝ) D.j) ≠ 0) :
    extDeriv isOpen_univ ⟨_, D.traceR_mem⟩ ≠ 0 := fun h => by
  have := congrFun (congrFun h x) D.j
  rw [D.extDeriv_trace_R, Pi.zero_apply, Pi.zero_apply] at this
  have h2 := D.α_pos; have h3 := D.d_sub_two_pos
  have : 2 * D.α * deriv D.ρ ((x : Fin d → ℝ) D.j) = 0 := by
    rcases div_eq_zero_iff.1 this with h | h
    · exact h
    · exact absurd h h3.ne'
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact hρ h

/-- **THEOREM**. Where `ρ′ ≠ 0`, `div R ≠ 0`. -/
theorem div_R_ne_zero (x : Pt d) (hρ : deriv D.ρ ((x : Fin d → ℝ) D.j) ≠ 0) :
    div isOpen_univ ⟨fun x : Pt d => D.Rat x, D.R_mem⟩ ≠ 0 := by
  rw [D.bianchi]
  intro h
  apply D.extDeriv_trace_R_ne_zero x hρ
  have := congrArg (fun v => (2 : ℝ) • v) h
  simpa [smul_smul] using this

theorem quad (x : Fin d → ℝ) (k : Fin d → ℝ) :
    k ⬝ᵥ (D.Tat x *ᵥ k) = D.ρ (x D.j) * k 0 ^ 2 + D.g (x D.j - x 0) * (D.ℓ ⬝ᵥ k) ^ 2 := by
  rw [Tat, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, dust_quad,
    LatticeData.quad_vecMulVec, smul_eq_mul]

theorem quad_nonneg (x : Fin d → ℝ) (k : Fin d → ℝ) : 0 ≤ k ⬝ᵥ (D.Tat x *ᵥ k) := by
  rw [D.quad]
  have := D.ρ_pos (x D.j); have := D.g_nonneg (x D.j - x 0)
  positivity

theorem quad_pos (x : Fin d → ℝ) {k : Fin d → ℝ} (hk : IsNull k) : 0 < k ⬝ᵥ (D.Tat x *ᵥ k) := by
  rw [D.quad]
  have h1 : 0 < D.ρ (x D.j) * k 0 ^ 2 :=
    mul_pos (D.ρ_pos _) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (null_time_ne_zero hk)).symm)
  have h2 : 0 ≤ D.g (x D.j - x 0) * (D.ℓ ⬝ᵥ k) ^ 2 := mul_nonneg (D.g_nonneg _) (sq_nonneg _)
  linarith

theorem Tat_symm (x : Fin d → ℝ) : (D.Tat x).IsSymm :=
  (dustT_symm _).add (Matrix.IsSymm.smul (transpose_vecMulVec D.ℓ D.ℓ) _)

theorem Rat_symm (x : Fin d → ℝ) : (D.Rat x).IsSymm :=
  ((D.Tat_symm x).sub ((minkowskiMatrix_isSymm d).smul _)).smul _

theorem Rat_quad_null (x : Fin d → ℝ) {k : Fin d → ℝ} (hk : IsNull k) :
    k ⬝ᵥ (D.Rat x *ᵥ k) = D.α * (k ⬝ᵥ (D.Tat x *ᵥ k)) := by
  have h0 : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  rw [Rat, traceReversed, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec,
    dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, h0, smul_zero, sub_zero, smul_eq_mul]

/-- The Unruh temperature `ħ κ / 2π`. -/
def TU : ℝ := D.ħ * D.κ / (2 * Real.pi)

/-- The local horizon at `x`. -/
def horizonAt (x : Fin d → ℝ) : HorizonGeometry d where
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

/-- **The continuum region**: `ℝᵈ` with Fréchet derivatives of smooth fields, `T` and the
trace-reversed `R`. Conservation, the contracted Bianchi identity, metric compatibility and
connectedness are proved. -/
def region : FieldHorizonField (Pt d) d where
  toFieldDiffGeom := fieldGeom isOpen_univ isPreconnected_univ (fun x : Pt d => D.Tat x)
    (fun x : Pt d => D.Rat x) D.T_mem D.R_mem D.conservation D.bianchi
  η := D.σ * Real.log 2
  η_pos := densityEta_pos D.σ_pos
  ħ := D.ħ
  ħ_pos := D.ħ_pos
  c := D.c
  c_pos := D.c_pos
  horizon x := D.horizonAt x
  horizon_T _ := rfl
  horizon_R _ := rfl
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- **CONSTRUCTION**. Every point of the continuum region carries a `WitnessPoint`. -/
def point (x : Pt d) : WitnessPoint (D.region.horizon x) where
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

/-! ### The fields are not constant -/

theorem Tat_jj (x : Fin d → ℝ) : D.Tat x D.j D.j = D.g (x D.j - x 0) := by
  rw [D.Tat_apply, entryFun, D.e00_j, D.ℓ_j, pj_apply, pu_apply]; ring

/-- **THEOREM**. `T` changes along `x^j` where the pulse profile does. -/
theorem T_ne_space (hg : D.g 1 ≠ D.g 0) : D.Tat 0 ≠ D.Tat (Pi.single D.j 1) := fun h => by
  have := congrFun (congrFun h D.j) D.j
  rw [D.Tat_jj, D.Tat_jj] at this
  apply hg
  simpa [Pi.single_apply, D.j_ne.symm] using this.symm

/-- **THEOREM**. `T` changes along `x⁰` where the pulse profile does. -/
theorem T_ne_time (hg : D.g (-1) ≠ D.g 0) : D.Tat 0 ≠ D.Tat (Pi.single 0 1) := fun h => by
  have := congrFun (congrFun h D.j) D.j
  rw [D.Tat_jj, D.Tat_jj] at this
  apply hg
  simpa [Pi.single_apply, D.j_ne] using this.symm

/-- **THEOREM**. `R` changes along `x^j` where the density does. -/
theorem R_ne_space (hρ : D.ρ 1 ≠ D.ρ 0) : D.Rat 0 ≠ D.Rat (Pi.single D.j 1) := fun h => by
  have := congrArg minkowskiTrace h
  rw [D.trace_R, D.trace_R] at this
  have h2 := D.α_pos.ne'; have h3 := D.d_sub_two_pos.ne'
  apply hρ
  simp only [Pi.zero_apply, Pi.single_eq_same] at this
  field_simp at this
  exact this.symm

end ContinuumData

/-! ## The instance and the theorem -/

/-- The instance: `ρ(s) = 1 + s²`, `g(s) = s²`, `j = 1`, every constant `1`, `A₀ = 0`. -/
def unitContinuum (d : ℕ) [NeZero d] (hd : 3 ≤ d) : ContinuumData d where
  j := ⟨1, by omega⟩
  j_ne h := by simpa using congrArg Fin.val h
  three_le := hd
  ρ s := 1 + s ^ 2
  ρ_smooth := contDiff_const.add (contDiff_id.pow 2)
  ρ_pos s := by positivity
  g s := s ^ 2
  g_smooth := contDiff_id.pow 2
  g_nonneg s := sq_nonneg s
  σ := 1
  ħ := 1
  κ := 1
  c := 1
  A₀ := 0
  σ_pos := one_pos
  ħ_pos := one_pos
  κ_pos := one_pos
  c_pos := one_pos
  A₀_nonneg := le_rfl

theorem deriv_unit_ρ (s : ℝ) : deriv (fun s : ℝ => 1 + s ^ 2) s = 2 * s := by
  have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).const_add 1
  exact h.deriv

namespace ContinuumData

variable [NeZero d] (D : ContinuumData d)

/-- **THEOREM** (the continuum capstone for any data whose density and pulse vary). -/
theorem capstone (hd : 3 ≤ d) (hg : D.g 1 ≠ D.g 0) (hρ : D.ρ 1 ≠ D.ρ 0)
    (hρ' : deriv D.ρ 1 ≠ 0) :
    ∃ (F : FieldHorizonField (Pt d) d)
      (L : ∀ x, LostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ) (x₀ x₁ : Pt d),
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      F.T x₀ ≠ F.T x₁ ∧ F.R x₀ ≠ F.R x₁ ∧
      F.div ⟨F.R, F.R_mem⟩ ≠ 0 ∧ F.extDeriv ⟨_, F.trace_mem F.R F.R_mem⟩ ≠ 0 ∧
      ∃ Λ : ℝ, ∀ x,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    field_region_capstone_whole hd D.region D.point D.σ_pos (fun _ => rfl)
  have hx : (Pi.single D.j (1 : ℝ) : Fin d → ℝ) D.j = 1 := Pi.single_eq_same _ _
  have hρ'' : deriv D.ρ (((⟨Pi.single D.j 1, Set.mem_univ _⟩ : Pt d) : Fin d → ℝ) D.j) ≠ 0 := by
    show deriv D.ρ ((Pi.single D.j (1 : ℝ) : Fin d → ℝ) D.j) ≠ 0
    rw [hx]; exact hρ'
  exact ⟨D.region, fun x => (D.point x).wholeLost, fun x => (D.point x).crossSection,
    fun x => (D.point x).wholeCut, D.σ, ⟨0, Set.mem_univ _⟩, ⟨Pi.single D.j 1, Set.mem_univ _⟩, D.σ_pos,
    fun _ => rfl, h1, h2, h3, h4, h5, D.T_ne_space hg, D.R_ne_space hρ,
    D.div_R_ne_zero _ hρ'', D.extDeriv_trace_R_ne_zero _ hρ'', h6⟩

end ContinuumData

theorem unitContinuum_ρ (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    (unitContinuum d hd).ρ = fun s => 1 + s ^ 2 := rfl

theorem unitContinuum_g (d : ℕ) [NeZero d] (hd : 3 ≤ d) :
    (unitContinuum d hd).g = fun s => s ^ 2 := rfl

/-- **THEOREM** (`capstone_inhabited_continuum`). In every dimension `d ≥ 3` there are a region
of admissible fields on `ℝᵈ`, with `div` and `extDeriv` the Fréchet derivatives of smooth fields,
smooth `T` and `R` that are not constant, `div R ≠ 0` and `extDeriv (tr_G R) ≠ 0`, and at every
point whole-emitter matter counts, cross-sections with one `σ > 0` and horizon cuts satisfying
every hypothesis of `field_einstein_of_horizonSaturated_mergeFree`: reversible emitters, every
record saturated and merge-free, the balance, positive bits on every null generator, and
Einstein's equation with coupling `2π/(ħσ ln 2)`. -/
theorem capstone_inhabited_continuum {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : FieldHorizonField (ContinuumData.Pt d) d)
      (L : ∀ x, LostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ) (x₀ x₁ : ContinuumData.Pt d),
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      F.T x₀ ≠ F.T x₁ ∧ F.R x₀ ≠ F.R x₁ ∧
      F.div ⟨F.R, F.R_mem⟩ ≠ 0 ∧ F.extDeriv ⟨_, F.trace_mem F.R F.R_mem⟩ ≠ 0 ∧
      ∃ Λ : ℝ, ∀ x,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have : NeZero d := ⟨by omega⟩
  refine ⟨this, ?_⟩
  apply (unitContinuum d hd).capstone hd
  · rw [unitContinuum_g]; norm_num
  · rw [unitContinuum_ρ]; norm_num
  · rw [unitContinuum_ρ, deriv_unit_ρ]; norm_num

/-- **THEOREM** (`capstone_inhabited_continuum_covariant`). The same continuum region with
covariant weighted counts at the horizon's `ħ` (total weight scaling as `|t|`) and every hypothesis
of `field_weighted_einstein_of_horizonSaturated_mergeFree`. -/
theorem capstone_inhabited_continuum_covariant {d : ℕ} (hd : 3 ≤ d) :
    ∃ (_ : NeZero d) (F : FieldHorizonField (ContinuumData.Pt d) d)
      (L : ∀ x, WeightedLostRegistrars (F.horizon x) Unit) (C : ∀ x, CrossSection (F.horizon x))
      (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (σ : ℝ),
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, WeightedBalance (L x) (C x)) ∧ (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      (∀ x, (L x).CovariantClocks (covTicks (F.horizon x))) ∧ (∀ x, (L x).AtHorizonTick) ∧
      (∀ x k, IsNull k → ∀ t : ℝ, t ≠ 0 →
        ((L x).family (t • k)).totalWeight = |t| * ((L x).family k).totalWeight) ∧
      ∃ Λ : ℝ, ∀ x,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    field_region_capstone_covariant hd (unitContinuum d hd).region (unitContinuum d hd).point
      (unitContinuum d hd).σ_pos (fun _ => rfl)
  exact ⟨this, (unitContinuum d hd).region, fun x => ((unitContinuum d hd).point x).covLost,
    fun x => ((unitContinuum d hd).point x).crossSection,
    fun x => ((unitContinuum d hd).point x).covCut, (unitContinuum d hd).σ,
    (unitContinuum d hd).σ_pos, fun _ => rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.j_val_ne
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.pj_apply
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.pu_apply
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.ℓ_zero
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.ℓ_j
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.ℓ_other
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.dustT_apply
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.Tat_apply
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.entryFun_smooth
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.entryFun_hasFDerivAt
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.partial_entry
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.T_mem
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.α_pos
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.R_mem
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.div_T_apply
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.e00_j
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.conservation
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.space_term
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.minkowskiTrace_ℓℓ
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.trace_T
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.d_sub_two_pos
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.trace_R
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.traceR_mem
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.bianchi
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.extDeriv_trace_R
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.extDeriv_trace_R_ne_zero
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.div_R_ne_zero
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.quad
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.quad_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.quad_pos
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.Tat_symm
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.Rat_symm
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.Rat_quad_null
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.Tat_jj
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.T_ne_space
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.T_ne_time
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.R_ne_space
#print axioms Unification.RegistrationCore.HorizonPencil.deriv_unit_ρ
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumData.capstone
#print axioms Unification.RegistrationCore.HorizonPencil.unitContinuum_ρ
#print axioms Unification.RegistrationCore.HorizonPencil.unitContinuum_g
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_continuum
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited_continuum_covariant
