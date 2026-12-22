import Unification.RegistrationHeat.RindlerModes

/-!
# A finite cut has no direction of its own (section AW)

Section AW of `docs/archive/REGISTRATION_HEAT_LOG.md`. Rung: a finite cut, faithful density matrices
on `ℂ^ι` (`MeasurementAsErasure.DensityMatrix`, `ModularFlow.Faithful`). Nothing here is a statement
about an infinite algebra; the infinite comparison (Connes's cocycle theorem, the `T` invariant,
type III) is in the log and is not formalised.

**§1. The modular automorphism group of a state.** For a faithful state `φ`, `φ^{it}`
(`itPow`, built from section T's `modPow`) is a unitary (`uPow`), and the modular automorphism is
`σ^φ_t = Ad(φ^{it})`, `x ↦ φ^{it} x φ^{−it}` (`modAut`, a `StarAlgEquiv`, so a
*-automorphism by construction). Proved: `modAut_add`, `modAut_zero` (a one-parameter group),
`modAut_state`, `trace_modAut` (`φ` is invariant), and KMS at `β = 1` in the trace form
`tr(φ x σ_{−i}(y)) = tr(φ y x)` (`kms_modular`), with `β = 1` the only value for a state that is
not maximally mixed (`kms_modular_iff`). `σ^φ_t` is section T's `recordFlow φ (−t)`
(`modFlowC_eq_recordFlow`): the same flow, run with the opposite sign convention for the label,
so that `σ` is the one used in the cocycle theorem.

**§2. The cocycle.** For two faithful states, `u_t = ψ^{it} φ^{−it}` (`cocycle`) is unitary,
`σ^ψ_t = Ad(u_t) ∘ σ^φ_t` (`modAut_cocycle`), and `u_{s+t} = u_s σ^φ_s(u_t)` (`cocycle_add`);
also `u_0 = 1`, `u = 1` for `ψ = φ`, and the chain rule `(Dχ : Dφ) = (Dχ : Dψ)(Dψ : Dφ)`.

**§3. No direction of its own.**
(a) Every `σ^φ_t` is inner (`modAut_isInner`); any two states' flows agree modulo inner
automorphisms at every `t` (`outerEq_modAut`), and each agrees with the identity
(`outerEq_modAut_refl`). The set of `t` at which the flow is inner is all of `ℝ` for every state
(`innerTimes_eq_univ`): the finite instance of Connes's `T` invariant.
(b) The state `φ⁻¹/tr(φ⁻¹)` (`revState`, a faithful state, `revState_mat`) has modular flow
`σ^φ_{−t}` (`modAut_revState`, `modFlowC_revState`); it is KMS for `σ^φ` at `β = −1`
and at no other `β` (`kms_rev_iff`). Which way the flow runs is fixed by the state.
(c) On a prime cut (section Y) the reversed state of `ρ_β` is `ρ_{−β}` (`revState_gibbs`), and
`σ^{ρ_β}_t` is the oscillators' reversible flow at `−βt` (`modAut_gibbs`): the sign of `β` is the
direction. Every `β`, either sign, is a state of the finite cut. The whole integer ladder carries
a state only for `β > 1`, so never for both `β` and `−β` (`ladder_one_sign`); and AJ's pair state
across the horizon is normalisable only when the continuation's ratio has `t² < 1`
(`continued_normalised_lt_one`). The capstone `finite_cut_no_direction` puts these together.

These are standard finite-dimensional facts (Tomita–Takesaki and the Connes cocycle for a full
matrix algebra); the Lean formalises known arguments.
-/

namespace Unification.RegistrationCore.ModularCocycle

open MeasurementAsErasure Matrix
open Unification.RegistrationCore.ModularFlow
open scoped ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## §1. The modular automorphism group -/

/-- The spectral calculus commutes with `star` (complex conjugation of the function). -/
theorem star_spec (ρ : DensityMatrix ι) (g : ℝ → ℂ) :
    star (spec ρ g) = spec ρ (fun x => star (g x)) := by
  unfold spec
  rw [star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose (diagonal _),
    diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

/-- `φ^{it}` for real `t`. -/
def itPow (φ : DensityMatrix ι) (t : ℝ) : Matrix ι ι ℂ := modPow φ (Complex.I * t)

theorem star_itPow (φ : DensityMatrix ι) (t : ℝ) : star (itPow φ t) = itPow φ (-t) := by
  unfold itPow modPow
  rw [star_spec]
  congr 1; funext x
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

theorem itPow_add (φ : DensityMatrix ι) (s t : ℝ) :
    itPow φ (s + t) = itPow φ s * itPow φ t := by
  unfold itPow; rw [← modPow_add]; congr 1; push_cast; ring

theorem itPow_zero (φ : DensityMatrix ι) : itPow φ 0 = 1 := by
  unfold itPow; simp [modPow_zero]

theorem itPow_mul_neg (φ : DensityMatrix ι) (t : ℝ) : itPow φ t * itPow φ (-t) = 1 := by
  rw [← itPow_add, add_neg_cancel, itPow_zero]

theorem itPow_neg_mul (φ : DensityMatrix ι) (t : ℝ) : itPow φ (-t) * itPow φ t = 1 := by
  rw [← itPow_add, neg_add_cancel, itPow_zero]

theorem itPow_mem_unitary (φ : DensityMatrix ι) (t : ℝ) :
    itPow φ t ∈ unitary (Matrix ι ι ℂ) :=
  Unitary.mem_iff.mpr ⟨by rw [star_itPow, itPow_neg_mul], by rw [star_itPow, itPow_mul_neg]⟩

/-- `φ^{it}` as an element of the unitary group. -/
def uPow (φ : DensityMatrix ι) (t : ℝ) : unitary (Matrix ι ι ℂ) :=
  ⟨itPow φ t, itPow_mem_unitary φ t⟩

theorem uPow_coe (φ : DensityMatrix ι) (t : ℝ) : (uPow φ t : Matrix ι ι ℂ) = itPow φ t := rfl

theorem uPow_add (φ : DensityMatrix ι) (s t : ℝ) : uPow φ (s + t) = uPow φ s * uPow φ t :=
  Subtype.ext (itPow_add φ s t)

/-- The **modular automorphism** `σ^φ_t = Ad(φ^{it})`: `x ↦ φ^{it} x φ^{−it}`. A
*-automorphism of the matrix algebra by construction (`Unitary.conjStarAlgAut`). -/
def modAut (φ : DensityMatrix ι) (t : ℝ) : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (uPow φ t)

theorem modAut_apply (φ : DensityMatrix ι) (t : ℝ) (x : Matrix ι ι ℂ) :
    modAut φ t x = itPow φ t * x * itPow φ (-t) := by
  rw [modAut, Unitary.conjStarAlgAut_apply, uPow_coe, star_itPow]

/-- **THEOREM** (a one-parameter group). `σ_{s+t} = σ_s ∘ σ_t`. -/
theorem modAut_add (φ : DensityMatrix ι) (s t : ℝ) (x : Matrix ι ι ℂ) :
    modAut φ (s + t) x = modAut φ s (modAut φ t x) := by
  rw [modAut, uPow_add, Unitary.conjStarAlgAut_mul_apply]; rfl

theorem modAut_zero (φ : DensityMatrix ι) (x : Matrix ι ι ℂ) : modAut φ 0 x = x := by
  rw [modAut_apply, neg_zero, itPow_zero, Matrix.one_mul, Matrix.mul_one]

/-- The flow at a complex label, `σ_z(x) = φ^{iz} x φ^{−iz}` (the analytic continuation). -/
def modFlowC (φ : DensityMatrix ι) (z : ℂ) (x : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  modPow φ (Complex.I * z) * x * modPow φ (-(Complex.I * z))

/-- `σ_z` is section T's `recordFlow` at `−z`: the same flow, labelled the other way. -/
theorem modFlowC_eq_recordFlow (φ : DensityMatrix ι) (z : ℂ) (x : Matrix ι ι ℂ) :
    modFlowC φ z x = recordFlow φ (-z) x := by
  unfold modFlowC recordFlow
  rw [show -(Complex.I * -z) = Complex.I * z by ring, show Complex.I * -z = -(Complex.I * z) by ring]

theorem modAut_eq_modFlowC (φ : DensityMatrix ι) (t : ℝ) (x : Matrix ι ι ℂ) :
    modAut φ t x = modFlowC φ t x := by
  rw [modAut_apply, modFlowC, itPow, itPow]
  congr 2; push_cast; ring

/-- **THEOREM** (the state is invariant under its own flow). -/
theorem modAut_state {φ : DensityMatrix ι} (hf : Faithful φ) (t : ℝ) :
    modAut φ t φ.mat = φ.mat := by
  rw [modAut_eq_modFlowC, modFlowC_eq_recordFlow, recordFlow_state hf]

/-- **THEOREM** (every expectation in `φ` is invariant). -/
theorem trace_modAut {φ : DensityMatrix ι} (hf : Faithful φ) (t : ℝ) (x : Matrix ι ι ℂ) :
    (φ.mat * modAut φ t x).trace = (φ.mat * x).trace := by
  rw [modAut_eq_modFlowC, modFlowC_eq_recordFlow, trace_recordFlow hf]

/-- **THEOREM** (KMS at `β = 1`). `tr(φ x σ_{−i}(y)) = tr(φ y x)`, `σ_{−i}(y) = φ y φ^{−1}`. -/
theorem kms_modular {φ : DensityMatrix ι} (hf : Faithful φ) (x y : Matrix ι ι ℂ) :
    (φ.mat * x * modFlowC φ (-Complex.I) y).trace = (φ.mat * y * x).trace := by
  rw [modFlowC_eq_recordFlow, neg_neg]; exact kms hf x y

/-- **THEOREM** (the KMS `β` is the state's). For a faithful state with two different eigenvalues,
`tr(φ x σ_{−iβ}(y)) = tr(φ y x)` holds for all `x, y` exactly when `β = 1`. -/
theorem kms_modular_iff {φ : DensityMatrix ι} (hf : Faithful φ) (hnt : ∃ i j, ew φ i ≠ ew φ j)
    (β : ℝ) :
    (∀ x y : Matrix ι ι ℂ, (φ.mat * x * modFlowC φ (-((β : ℂ) * Complex.I)) y).trace =
      (φ.mat * y * x).trace) ↔ β = 1 := by
  simp_rw [modFlowC_eq_recordFlow, neg_neg]; exact kms_iff hf hnt β

/-! ## §2. The Connes cocycle of two states -/

/-- The **cocycle** `u_t = (Dψ : Dφ)_t = ψ^{it} φ^{−it}`, a unitary. -/
def cocycle (ψ φ : DensityMatrix ι) (t : ℝ) : unitary (Matrix ι ι ℂ) :=
  uPow ψ t * star (uPow φ t)

theorem cocycle_coe (ψ φ : DensityMatrix ι) (t : ℝ) :
    (cocycle ψ φ t : Matrix ι ι ℂ) = itPow ψ t * itPow φ (-t) := by
  show itPow ψ t * star (itPow φ t) = _
  rw [star_itPow]

/-- **THEOREM**. `σ^ψ_t = Ad(u_t) ∘ σ^φ_t`. -/
theorem modAut_cocycle (ψ φ : DensityMatrix ι) (t : ℝ) (x : Matrix ι ι ℂ) :
    modAut ψ t x = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (cocycle ψ φ t) (modAut φ t x) := by
  rw [modAut, modAut, ← Unitary.conjStarAlgAut_mul_apply, cocycle, mul_assoc,
    Unitary.star_mul_self, mul_one]

/-- **THEOREM** (the cocycle identity). `u_{s+t} = u_s σ^φ_s(u_t)`. -/
theorem cocycle_add (ψ φ : DensityMatrix ι) (s t : ℝ) :
    (cocycle ψ φ (s + t) : Matrix ι ι ℂ) =
      (cocycle ψ φ s : Matrix ι ι ℂ) * modAut φ s (cocycle ψ φ t) := by
  rw [cocycle_coe, cocycle_coe, cocycle_coe, modAut_apply, itPow_add,
    show -(s + t) = -t + -s by ring, itPow_add]
  calc itPow ψ s * itPow ψ t * (itPow φ (-t) * itPow φ (-s))
      = itPow ψ s * (itPow φ (-s) * itPow φ s) * itPow ψ t * itPow φ (-t) * itPow φ (-s) := by
        rw [itPow_neg_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem cocycle_zero (ψ φ : DensityMatrix ι) : cocycle ψ φ 0 = 1 := by
  apply Subtype.ext
  rw [cocycle_coe, neg_zero, itPow_zero, itPow_zero, Matrix.one_mul]; rfl

theorem cocycle_self (φ : DensityMatrix ι) (t : ℝ) : cocycle φ φ t = 1 := by
  rw [cocycle, Unitary.mul_star_self]

/-- **THEOREM** (chain rule). `(Dχ : Dφ)_t = (Dχ : Dψ)_t (Dψ : Dφ)_t`. -/
theorem cocycle_chain (χ ψ φ : DensityMatrix ι) (t : ℝ) :
    cocycle χ φ t = cocycle χ ψ t * cocycle ψ φ t := by
  simp only [cocycle]
  rw [mul_assoc, ← mul_assoc (star (uPow ψ t)), Unitary.star_mul_self, one_mul]

/-! ## §3(a). Every modular automorphism of a finite cut is inner -/

/-- A *-automorphism is **inner** when it is `Ad(u)` for a unitary `u` of the algebra. -/
def IsInner (α : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∃ u : unitary (Matrix ι ι ℂ), ∀ x, α x = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u x

/-- Two *-automorphisms are **equal modulo inner automorphisms** when `α = Ad(u) ∘ β`. -/
def OuterEq (α β : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∃ u : unitary (Matrix ι ι ℂ), ∀ x, α x = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (β x)

/-- **THEOREM**. Every `σ^φ_t` is inner, implemented by `φ^{it}` from the algebra itself. -/
theorem modAut_isInner (φ : DensityMatrix ι) (t : ℝ) : IsInner (modAut φ t) :=
  ⟨uPow φ t, fun _ => rfl⟩

/-- **THEOREM**. Modulo inner automorphisms each `σ^φ_t` is the identity. -/
theorem outerEq_modAut_refl (φ : DensityMatrix ι) (t : ℝ) :
    OuterEq (modAut φ t) (StarAlgEquiv.refl ℂ (Matrix ι ι ℂ)) :=
  ⟨uPow φ t, fun _ => rfl⟩

/-- **THEOREM** (state independence modulo inner). Any two states' modular automorphisms at the
same `t` agree modulo the inner automorphism `Ad(u_t)` of their cocycle. -/
theorem outerEq_modAut (ψ φ : DensityMatrix ι) (t : ℝ) : OuterEq (modAut ψ t) (modAut φ t) :=
  ⟨cocycle ψ φ t, modAut_cocycle ψ φ t⟩

/-- The labels at which the modular automorphism is inner (Connes's `T` set). -/
def innerTimes (φ : DensityMatrix ι) : Set ℝ := {t | IsInner (modAut φ t)}

/-- **THEOREM** (the finite `T` invariant). For every state of a finite cut the modular
automorphism is inner at every label: `T = ℝ`, the same for every state. -/
theorem innerTimes_eq_univ (φ : DensityMatrix ι) : innerTimes φ = Set.univ :=
  Set.eq_univ_of_forall fun t => modAut_isInner φ t

/-! ## §3(b). Reversal: the backward flow is the modular flow of `∝ φ⁻¹` -/

theorem nonempty_of_state (φ : DensityMatrix ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := φ.trace_eq_one
  simp [Matrix.trace] at this

/-- `tr φ⁻¹ = Σ_i p_i⁻¹`. -/
def revNorm (φ : DensityMatrix ι) : ℝ := ∑ i, (ew φ i)⁻¹

theorem revNorm_pos {φ : DensityMatrix ι} (hf : Faithful φ) : 0 < revNorm φ := by
  have := nonempty_of_state φ
  exact Finset.sum_pos (fun i _ => inv_pos.mpr (hf.ew_pos i)) Finset.univ_nonempty

/-- The weights of the reversed state, `p_i⁻¹ / tr φ⁻¹`. -/
def revWeight (φ : DensityMatrix ι) (i : ι) : ℝ := (revNorm φ)⁻¹ * (ew φ i)⁻¹

theorem revWeight_pos {φ : DensityMatrix ι} (hf : Faithful φ) (i : ι) : 0 < revWeight φ i :=
  mul_pos (inv_pos.mpr (revNorm_pos hf)) (inv_pos.mpr (hf.ew_pos i))

def revMat (φ : DensityMatrix ι) : Matrix ι ι ℂ :=
  spec φ (fun x => (((revNorm φ)⁻¹ * x⁻¹ : ℝ) : ℂ))

theorem revMat_eq (φ : DensityMatrix ι) :
    revMat φ = eb φ * diagonal (fun i => ((revWeight φ i : ℝ) : ℂ)) * star (eb φ) := rfl

theorem revMat_posDef {φ : DensityMatrix ι} (hf : Faithful φ) : (revMat φ).PosDef := by
  rw [revMat_eq, Matrix.star_eq_conjTranspose]
  refine Matrix.PosDef.mul_mul_conjTranspose_same
    (posDef_diagonal_iff.mpr fun i => Complex.zero_lt_real.mpr (revWeight_pos hf i)) ?_
  intro x y hxy
  have h := congrArg (fun v => v ᵥ* star (eb φ)) hxy
  simpa only [Matrix.vecMul_vecMul, eb_mul_star, Matrix.vecMul_one] using h

theorem revMat_trace {φ : DensityMatrix ι} (hf : Faithful φ) : (revMat φ).trace = 1 := by
  rw [revMat_eq, ModularFlow.trace_conj, trace_diagonal, ← Complex.ofReal_sum]
  simp only [revWeight, ← Finset.mul_sum]
  rw [← revNorm, inv_mul_cancel₀ (revNorm_pos hf).ne', Complex.ofReal_one]

/-- The **reversed state** `φ⁻¹ / tr φ⁻¹`. -/
def revState (φ : DensityMatrix ι) (hf : Faithful φ) : DensityMatrix ι where
  mat := revMat φ
  posSemidef := (revMat_posDef hf).posSemidef
  trace_eq_one := revMat_trace hf

theorem revState_faithful {φ : DensityMatrix ι} (hf : Faithful φ) :
    Faithful (revState φ hf) := revMat_posDef hf

/-- **THEOREM**. The reversed state is `φ⁻¹` normalised: `(tr φ⁻¹)⁻¹ φ^{−1}`. -/
theorem revState_mat {φ : DensityMatrix ι} (hf : Faithful φ) :
    (revState φ hf).mat = (((revNorm φ)⁻¹ : ℝ) : ℂ) • modPow φ (-1) := by
  show revMat φ = _
  rw [revMat, modPow, spec_smul]
  refine spec_congr φ fun i => ?_
  have hp := hf.ew_pos i
  rw [show (-1 : ℂ) * ((Real.log (ew φ i) : ℝ) : ℂ) = ((-Real.log (ew φ i) : ℝ) : ℂ) by
    push_cast; ring, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hp]
  push_cast; ring

/-- **THEOREM**. `(φ⁻¹/tr φ⁻¹)^z = (tr φ⁻¹)^{−z} φ^{−z}`. -/
theorem modPow_revState {φ : DensityMatrix ι} (hf : Faithful φ) (z : ℂ) :
    modPow (revState φ hf) z =
      Complex.exp (-(z * ((Real.log (revNorm φ) : ℝ) : ℂ))) • modPow φ (-z) := by
  have h := StationaryWholeClock.spectralMapC_eq_of_unitary_diag (revState φ hf).isHermitian
    (eb_star_mul φ) (eb_mul_star φ) (revWeight φ) (revMat_eq φ)
    (fun x => Complex.exp (z * ((Real.log x : ℝ) : ℂ)))
  rw [modPow]
  change StationaryWholeClock.spectralMapC (revState φ hf).isHermitian
    (fun x => Complex.exp (z * ((Real.log x : ℝ) : ℂ))) = _
  rw [h, modPow, spec_smul, spec]
  refine congrArg (fun D => eb φ * D * star (eb φ)) (congrArg diagonal (funext fun i => ?_))
  have hp := hf.ew_pos i
  have hc := revNorm_pos hf
  rw [revWeight, Real.log_mul (inv_ne_zero hc.ne') (inv_ne_zero hp.ne'), Real.log_inv,
    Real.log_inv, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **THEOREM** (reversal, complex labels). `σ^{φ⁻¹}_z = σ^φ_{−z}`. -/
theorem modFlowC_revState {φ : DensityMatrix ι} (hf : Faithful φ) (z : ℂ) (x : Matrix ι ι ℂ) :
    modFlowC (revState φ hf) z x = modFlowC φ (-z) x := by
  unfold modFlowC
  rw [modPow_revState, modPow_revState, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Complex.exp_add,
    show -(Complex.I * z * ((Real.log (revNorm φ) : ℝ) : ℂ)) +
      -(-(Complex.I * z) * ((Real.log (revNorm φ) : ℝ) : ℂ)) = 0 by ring,
    Complex.exp_zero, one_smul, neg_neg, show Complex.I * -z = -(Complex.I * z) by ring, neg_neg]

/-- **THEOREM** (reversal). The modular flow of the state `∝ φ⁻¹` is `φ`'s flow run backward:
`σ^{φ⁻¹}_t = σ^φ_{−t}`. -/
theorem modAut_revState {φ : DensityMatrix ι} (hf : Faithful φ) (t : ℝ) (x : Matrix ι ι ℂ) :
    modAut (revState φ hf) t x = modAut φ (-t) x := by
  rw [modAut_eq_modFlowC, modFlowC_revState, modAut_eq_modFlowC]; push_cast; rfl

/-- If `φ` is not maximally mixed, neither is its reversal. -/
theorem rev_nontrivial {φ : DensityMatrix ι} (hf : Faithful φ) (h : ∃ i j, ew φ i ≠ ew φ j) :
    ∃ i j, ew (revState φ hf) i ≠ ew (revState φ hf) j := by
  by_contra hc
  push Not at hc
  obtain ⟨i, j, hij⟩ := h
  set a := ew (revState φ hf) i
  have h1 : (revState φ hf).mat = (a : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [mat_eq_spec, spec_congr _ (h := fun _ => (a : ℂ) * 1) (fun k => by rw [hc k i, mul_one]),
      ← spec_smul, spec_one]
  have h2 : diagonal (fun k => ((revWeight φ k : ℝ) : ℂ)) = (a : ℂ) • (1 : Matrix ι ι ℂ) := by
    have e : star (eb φ) * (revState φ hf).mat * eb φ =
        diagonal (fun k => ((revWeight φ k : ℝ) : ℂ)) := by
      show star (eb φ) * revMat φ * eb φ = _
      rw [revMat_eq]
      calc star (eb φ) * (eb φ * diagonal (fun k => ((revWeight φ k : ℝ) : ℂ)) * star (eb φ)) *
            eb φ = (star (eb φ) * eb φ) * diagonal (fun k => ((revWeight φ k : ℝ) : ℂ)) *
              (star (eb φ) * eb φ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [eb_star_mul, Matrix.one_mul, Matrix.mul_one]
    rw [← e, h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, eb_star_mul]
  have hi := congrFun (congrFun h2 i) i
  have hj := congrFun (congrFun h2 j) j
  simp only [diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at hi hj
  have hw : revWeight φ i = revWeight φ j := by exact_mod_cast hi.trans hj.symm
  have hc0 := (inv_pos.mpr (revNorm_pos hf)).ne'
  rw [revWeight, revWeight, mul_right_inj' hc0, _root_.inv_inj] at hw
  exact hij hw

/-- **THEOREM** (the reversed state is KMS at `β = −1` for `φ`'s flow, and at no other `β`). For
a faithful `φ` with two different eigenvalues, `tr(φ̃ x σ^φ_{−iβ}(y)) = tr(φ̃ y x)` for all `x, y`,
where `φ̃ = φ⁻¹/tr φ⁻¹`, exactly when `β = −1`. -/
theorem kms_rev_iff {φ : DensityMatrix ι} (hf : Faithful φ) (hnt : ∃ i j, ew φ i ≠ ew φ j)
    (β : ℝ) :
    (∀ x y : Matrix ι ι ℂ, ((revState φ hf).mat * x * modFlowC φ (-((β : ℂ) * Complex.I)) y).trace
      = ((revState φ hf).mat * y * x).trace) ↔ β = -1 := by
  have hflow : ∀ y, modFlowC φ (-((β : ℂ) * Complex.I)) y =
      modFlowC (revState φ hf) (-(((-β : ℝ) : ℂ) * Complex.I)) y := by
    intro y; rw [modFlowC_revState]; congr 1; push_cast; ring
  simp_rw [hflow]
  rw [kms_modular_iff (revState_faithful hf) (rev_nontrivial hf hnt) (-β)]
  constructor <;> intro h <;> linarith

/-! ## §3(c). The sign of `β` is the direction, and it is fixed by the state -/

section Cut

open Unification.RegistrationCore.FoldThermo

variable [Nonempty ι]

/-- **THEOREM**. On a cut with energies `E`, `σ^{ρ_β}_t` is the oscillators' reversible flow at
`−βt`: the sign of `β` sets which way the cut's own flow turns the oscillators. -/
theorem modAut_gibbs (E : ι → ℝ) (β t : ℝ) (x : Matrix ι ι ℂ) :
    modAut (gibbs E β) t x = oscFlow E (-((β : ℂ) * t)) x := by
  rw [modAut_eq_modFlowC, modFlowC_eq_recordFlow, recordFlow_gibbs]
  congr 1; ring

/-- **THEOREM**. `σ^{ρ_{−β}}_t = σ^{ρ_β}_{−t}`. -/
theorem modAut_gibbs_neg (E : ι → ℝ) (β t : ℝ) (x : Matrix ι ι ℂ) :
    modAut (gibbs E (-β)) t x = modAut (gibbs E β) (-t) x := by
  rw [modAut_gibbs, modAut_gibbs]; congr 1; push_cast; ring

/-- **THEOREM**. The reversed state of `ρ_β` is `ρ_{−β}`: on a finite cut both signs of `β` are
faithful states, and they are each other's reversal. -/
theorem revState_gibbs (E : ι → ℝ) (β : ℝ) :
    (revState (gibbs E β) (gibbs_faithful E β)).mat = (gibbs E (-β)).mat := by
  set k : ℝ := (revNorm (gibbs E β))⁻¹ * (partition E β * partition E (-β))
  have hA : (revState (gibbs E β) (gibbs_faithful E β)).mat = (k : ℂ) • (gibbs E (-β)).mat := by
    rw [revState_mat, modPow_gibbs]
    ext c d
    by_cases hcd : c = d
    · subst hcd
      have hg : (gibbs E (-β)).mat c c = ((prob E (-β) c : ℝ) : ℂ) := by
        simp [gibbs]
      rw [Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq, hg, smul_eq_mul, smul_eq_mul]
      rw [show (-1 : ℂ) * ((Real.log (prob E β c) : ℝ) : ℂ) =
          ((-Real.log (prob E β c) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        Real.exp_neg, Real.exp_log (prob_pos E β c)]
      have key : (prob E β c)⁻¹ = partition E β * partition E (-β) * prob E (-β) c := by
        have hZ' := (partition_pos E (-β)).ne'
        rw [prob, prob, weight, weight, inv_div, div_eq_mul_inv, ← Real.exp_neg]
        field_simp
      rw [key]
      simp only [k]
      push_cast; ring
    · simp [Matrix.smul_apply, diagonal_apply_ne _ hcd, gibbs]
  have htr := congrArg Matrix.trace hA
  rw [(revState _ _).trace_eq_one, Matrix.trace_smul, (gibbs E (-β)).trace_eq_one, smul_eq_mul,
    mul_one] at htr
  rw [hA, ← htr, one_smul]

end Cut

/-- **THEOREM** (the whole integer ladder carries one sign). The ladder of all integers, energies
`log n`, has a normalisable state at `β` only when `β > 1`; so its `β` is positive and its
reversal `−β` is not a state of the ladder. -/
theorem ladder_one_sign {β : ℝ} (h : Summable (Unification.Primes.boltzmannWeight β)) :
    0 < β ∧ ¬ Summable (Unification.Primes.boltzmannWeight (-β)) := by
  have hβ := (Unification.CondensationAxis.partition_summable_iff β).mp h
  refine ⟨by linarith, fun h' => ?_⟩
  have := (Unification.CondensationAxis.partition_summable_iff (-β)).mp h'
  linarith

/-- **THEOREM** (AJ: the whole's pair is normalisable only one way). A pair continued through the
horizon with ratio `t` (`RindlerModes.Continued`) and normalised on its diagonal has `t² < 1`.
The other way round see `continued_inv_not_normalised`. -/
theorem continued_normalised_lt_one {t : ℝ} {ψ : RindlerModes.Pair}
    (hψ : RindlerModes.Continued t ψ) (hnorm : HasSum (fun n => ψ n n ^ 2) 1) : t ^ 2 < 1 := by
  have hd : ∀ n, ψ n n ^ 2 = ψ 0 0 ^ 2 * (t ^ 2) ^ n := by
    intro n; rw [(RindlerModes.continued_iff t ψ).mp hψ n n, ite_eq_left rfl, ← pow_mul]; ring
  have h00 : ψ 0 0 ^ 2 ≠ 0 := by
    intro h0
    have hz : (fun n => ψ n n ^ 2) = fun _ => (0 : ℝ) :=
      funext fun n => by rw [hd n, h0, zero_mul]
    rw [hz] at hnorm
    exact one_ne_zero (hnorm.unique hasSum_zero)
  have hs : Summable (fun n : ℕ => (t ^ 2) ^ n) :=
    (summable_mul_left_iff h00).mp (hnorm.summable.congr hd)
  rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at hs
  exact hs

/-- **THEOREM**. If a pair with ratio `t ≠ 0` is normalisable, no pair continued with the
reciprocal ratio `t⁻¹` (the half-turn taken the other way) is: only one direction of the
continuation gives the whole a state. -/
theorem continued_inv_not_normalised {t : ℝ} (ht : t ≠ 0) (hlt : t ^ 2 < 1)
    {ψ : RindlerModes.Pair} (hψ : RindlerModes.Continued t⁻¹ ψ) :
    ¬ HasSum (fun n => ψ n n ^ 2) 1 := by
  intro hnorm
  have h := continued_normalised_lt_one hψ hnorm
  have hpos : 0 < t ^ 2 := by positivity
  rw [inv_pow] at h
  have := (inv_lt_one₀ hpos).mp h
  linarith

/-- **THEOREM** (capstone: a finite cut has no direction of its own). For every faithful state
`φ` of a finite cut:
1. every modular automorphism `σ^φ_t` is inner, at every `t` (`T = ℝ`), and any other faithful
   state's `σ^ψ_t` equals `Ad(u_t) ∘ σ^φ_t` with `u` the cocycle;
2. the state `φ⁻¹/tr φ⁻¹` is a faithful state of the same cut whose flow is `σ^φ_{−t}`.
So nothing in the algebra of the cut distinguishes the forward flow from the backward one; the
direction is carried by the state chosen. -/
theorem finite_cut_no_direction {φ : DensityMatrix ι} (hf : Faithful φ) :
    innerTimes φ = Set.univ ∧
      (∀ (ψ : DensityMatrix ι) (t : ℝ) (x : Matrix ι ι ℂ),
        modAut ψ t x = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (cocycle ψ φ t) (modAut φ t x)) ∧
      Faithful (revState φ hf) ∧
      (∀ (t : ℝ) (x : Matrix ι ι ℂ), modAut (revState φ hf) t x = modAut φ (-t) x) :=
  ⟨innerTimes_eq_univ φ, fun ψ t x => modAut_cocycle ψ φ t x, revState_faithful hf,
    fun t x => modAut_revState hf t x⟩

end

end Unification.RegistrationCore.ModularCocycle

#print axioms Unification.RegistrationCore.ModularCocycle.star_spec
#print axioms Unification.RegistrationCore.ModularCocycle.star_itPow
#print axioms Unification.RegistrationCore.ModularCocycle.itPow_add
#print axioms Unification.RegistrationCore.ModularCocycle.itPow_zero
#print axioms Unification.RegistrationCore.ModularCocycle.itPow_mul_neg
#print axioms Unification.RegistrationCore.ModularCocycle.itPow_neg_mul
#print axioms Unification.RegistrationCore.ModularCocycle.itPow_mem_unitary
#print axioms Unification.RegistrationCore.ModularCocycle.uPow_coe
#print axioms Unification.RegistrationCore.ModularCocycle.uPow_add
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_apply
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_add
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_zero
#print axioms Unification.RegistrationCore.ModularCocycle.modFlowC_eq_recordFlow
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_eq_modFlowC
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_state
#print axioms Unification.RegistrationCore.ModularCocycle.trace_modAut
#print axioms Unification.RegistrationCore.ModularCocycle.kms_modular
#print axioms Unification.RegistrationCore.ModularCocycle.kms_modular_iff
#print axioms Unification.RegistrationCore.ModularCocycle.cocycle_coe
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_cocycle
#print axioms Unification.RegistrationCore.ModularCocycle.cocycle_add
#print axioms Unification.RegistrationCore.ModularCocycle.cocycle_zero
#print axioms Unification.RegistrationCore.ModularCocycle.cocycle_self
#print axioms Unification.RegistrationCore.ModularCocycle.cocycle_chain
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_isInner
#print axioms Unification.RegistrationCore.ModularCocycle.outerEq_modAut_refl
#print axioms Unification.RegistrationCore.ModularCocycle.outerEq_modAut
#print axioms Unification.RegistrationCore.ModularCocycle.innerTimes_eq_univ
#print axioms Unification.RegistrationCore.ModularCocycle.nonempty_of_state
#print axioms Unification.RegistrationCore.ModularCocycle.revNorm_pos
#print axioms Unification.RegistrationCore.ModularCocycle.revWeight_pos
#print axioms Unification.RegistrationCore.ModularCocycle.revMat_eq
#print axioms Unification.RegistrationCore.ModularCocycle.revMat_posDef
#print axioms Unification.RegistrationCore.ModularCocycle.revMat_trace
#print axioms Unification.RegistrationCore.ModularCocycle.revState_faithful
#print axioms Unification.RegistrationCore.ModularCocycle.revState_mat
#print axioms Unification.RegistrationCore.ModularCocycle.modPow_revState
#print axioms Unification.RegistrationCore.ModularCocycle.modFlowC_revState
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_revState
#print axioms Unification.RegistrationCore.ModularCocycle.rev_nontrivial
#print axioms Unification.RegistrationCore.ModularCocycle.kms_rev_iff
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_gibbs
#print axioms Unification.RegistrationCore.ModularCocycle.modAut_gibbs_neg
#print axioms Unification.RegistrationCore.ModularCocycle.revState_gibbs
#print axioms Unification.RegistrationCore.ModularCocycle.ladder_one_sign
#print axioms Unification.RegistrationCore.ModularCocycle.continued_normalised_lt_one
#print axioms Unification.RegistrationCore.ModularCocycle.continued_inv_not_normalised
#print axioms Unification.RegistrationCore.ModularCocycle.finite_cut_no_direction
