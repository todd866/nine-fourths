import Unification.Jacobson

/-!
# Jacobson's field-level step on a space of admissible fields

`Jacobson.SpacetimeDiffGeom` takes `div` and `extDeriv` as linear maps on *all* functions
`M → Matrix` and `M → ℝ`, and asks `connected_const` for all of them. A derivative is not defined
on all functions, so no derivative operator on a continuum region can fill those fields
(`RegistrationHeat/WitnessExtended.lean`, `no_linearMap_eq_deriv`). This module states the same
field-level step with the operators defined only on a submodule of admissible fields: smooth fields
in the instances (`Geometry/SmoothRegion.lean`, `Geometry/ConformalFRW.lean`).

**The structure** (`FieldDiffGeom M d`). Submodules `scalars ⊆ (M → ℝ)` and
`tensors ⊆ (M → Matrix)`, with `T, R ∈ tensors`, the trace of every admissible tensor field
admissible (`trace_mem`), and `f G` admissible for every admissible `f` (`metric_mem`). `div` and
`extDeriv` are linear maps on `tensors` and `scalars`. The four identities of
`SpacetimeDiffGeom` are asked only for admissible fields. `FieldHorizonField` adds the local
horizon at every point, as `SpacetimeHorizonField` does.

**THEOREMS.**
* `FieldDiffGeom.scalar_mem_of_eq`: if `α T = R + f G` pointwise and `d ≠ 0`, the scalar `f` is
  admissible (it is `tr_G (α T − R) / d`). This is what lets the integration step run on a
  restricted class of fields: the `f` that the null-cone algebra produces is not an arbitrary
  function.
* `FieldDiffGeom.bianchi_determines_scalar`, `einstein_of_proportional_and_bianchi`: the
  field-level step of Jacobson's argument, for admissible fields.
* `field_jacobson_einstein_equation`, `field_clausius_of_einstein_field`,
  `field_clausius_iff_einstein`: Clausius at every local horizon ⇔ Einstein's equation with some
  `Λ`, over a `FieldHorizonField`.
* `SpacetimeDiffGeom.toField`, `SpacetimeHorizonField.toField`: the all-functions structure is
  the instance with both submodules `⊤`. `clausius_iff_einstein_of_field` recovers
  `Jacobson.clausius_iff_einstein` from the field version.
* `field_bianchi_of_traceReversed`: on any `FieldDiffGeom`-type operators with metric
  compatibility, a conserved admissible `T` has trace-reversed `R` satisfying the contracted
  Bianchi identity.
* `field_conservation_of_einstein`: conversely, with the contracted Bianchi identity for `R`,
  `α T = R − ½ (tr_G R) G` and `α ≠ 0` give `div T = 0`; conservation is derived.
-/

namespace Unification.Jacobson

open Matrix

variable {M : Type*} {d : ℕ}

/-- **STRUCTURE** (Jacobson's field-level data on admissible fields). As `SpacetimeDiffGeom`, but
`div` and `extDeriv` are linear maps on submodules `tensors` and `scalars`, and conservation, the
contracted Bianchi identity, metric compatibility and connectedness are asked only of admissible
fields. -/
structure FieldDiffGeom (M : Type*) (d : ℕ) where
  /-- Stress-energy tensor field (frame components). -/
  T : M → Matrix (Fin d) (Fin d) ℝ
  /-- Ricci tensor field (frame components). -/
  R : M → Matrix (Fin d) (Fin d) ℝ
  /-- Admissible scalar fields. -/
  scalars : Submodule ℝ (M → ℝ)
  /-- Admissible tensor fields. -/
  tensors : Submodule ℝ (M → Matrix (Fin d) (Fin d) ℝ)
  T_mem : T ∈ tensors
  R_mem : R ∈ tensors
  /-- The trace of an admissible tensor field is admissible. -/
  trace_mem : ∀ A ∈ tensors, (fun x => minkowskiTrace (A x)) ∈ scalars
  /-- `f G` is admissible for admissible `f`. -/
  metric_mem : ∀ f ∈ scalars, scalarMetricField d f ∈ tensors
  /-- Divergence on admissible tensor fields. -/
  div : tensors →ₗ[ℝ] (M → Fin d → ℝ)
  /-- Differential on admissible scalar fields. -/
  extDeriv : scalars →ₗ[ℝ] (M → Fin d → ℝ)
  /-- Conservation `∇ᵃ T_{ab} = 0`. -/
  div_T_eq_zero : div ⟨T, T_mem⟩ = 0
  /-- Contracted Bianchi identity `∇ᵃ R_{ab} = ½ ∂_b tr_G R`. -/
  contracted_bianchi :
    div ⟨R, R_mem⟩ = (1 / 2 : ℝ) • extDeriv ⟨_, trace_mem R R_mem⟩
  /-- Metric compatibility `∇ᵃ (f g_{ab}) = ∂_b f` for admissible `f`. -/
  div_scalar_metric : ∀ (f : M → ℝ) (hf : f ∈ scalars),
    div ⟨scalarMetricField d f, metric_mem f hf⟩ = extDeriv ⟨f, hf⟩
  /-- Connectedness: an admissible scalar field with zero differential is constant. -/
  connected_const : ∀ (f : M → ℝ) (hf : f ∈ scalars), extDeriv ⟨f, hf⟩ = 0 →
    ∃ c : ℝ, ∀ x, f x = c

namespace FieldDiffGeom

variable (S : FieldDiffGeom M d)

theorem minkowskiTrace_smul_metric (c : ℝ) :
    minkowskiTrace (c • minkowskiMatrix d) = c * d := by
  unfold minkowskiTrace
  rw [Matrix.mul_smul, Matrix.trace_smul, minkowskiMatrix_mul_self, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]

/-- **THEOREM** (the scalar of the null-cone algebra is admissible). If `α T = R + f G` at every
point and `d ≠ 0`, then `f = tr_G (α T − R) / d` is an admissible scalar field. -/
theorem scalar_mem_of_eq (hd : d ≠ 0) (α : ℝ) (f : M → ℝ)
    (hEq : ∀ x, α • S.T x = S.R x + f x • minkowskiMatrix d) : f ∈ S.scalars := by
  have hA : α • S.T - S.R ∈ S.tensors := S.tensors.sub_mem (S.tensors.smul_mem α S.T_mem) S.R_mem
  have htr := S.scalars.smul_mem (1 / (d : ℝ)) (S.trace_mem _ hA)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  convert htr using 1
  funext x
  have hx : (α • S.T - S.R) x = f x • minkowskiMatrix d := by
    simp only [Pi.sub_apply, Pi.smul_apply, hEq x]; abel
  simp only [Pi.smul_apply, smul_eq_mul, hx, minkowskiTrace_smul_metric]
  field_simp

/-- **THEOREM** (Jacobson's integration step, on admissible fields). If `α T = R + f G` at every
point, `d ≠ 0`, conservation, the contracted Bianchi identity, metric compatibility and
connectedness give `f = −½ tr_G R + Λ` for one constant `Λ`. -/
theorem bianchi_determines_scalar (hd : d ≠ 0) (α : ℝ) (f : M → ℝ)
    (hEq : ∀ x, α • S.T x = S.R x + f x • minkowskiMatrix d) :
    ∃ Λ : ℝ, ∀ x : M, f x = -(1 / 2 : ℝ) * minkowskiTrace (S.R x) + Λ := by
  have hf : f ∈ S.scalars := S.scalar_mem_of_eq hd α f hEq
  have htr := S.trace_mem S.R S.R_mem
  have hfield : (α • (⟨S.T, S.T_mem⟩ : S.tensors)) =
      ⟨S.R, S.R_mem⟩ + ⟨scalarMetricField d f, S.metric_mem f hf⟩ := by
    apply Subtype.ext
    funext x
    exact hEq x
  have hDiv := congrArg S.div hfield
  rw [map_smul, map_add, S.div_T_eq_zero, smul_zero, S.contracted_bianchi,
    S.div_scalar_metric] at hDiv
  have hsum : (⟨f, hf⟩ : S.scalars) + (1 / 2 : ℝ) • ⟨_, htr⟩ =
      ⟨f + (1 / 2 : ℝ) • (fun x => minkowskiTrace (S.R x)),
        S.scalars.add_mem hf (S.scalars.smul_mem _ htr)⟩ := rfl
  have hZero : S.extDeriv ⟨f + (1 / 2 : ℝ) • (fun x => minkowskiTrace (S.R x)),
      S.scalars.add_mem hf (S.scalars.smul_mem _ htr)⟩ = 0 := by
    rw [← hsum, map_add, map_smul, add_comm]
    exact hDiv.symm
  obtain ⟨Λ, hΛ⟩ := S.connected_const _ _ hZero
  refine ⟨Λ, fun x => ?_⟩
  have hx := hΛ x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
  linarith

/-- **THEOREM** (Einstein's equation from pointwise proportionality, on admissible fields). -/
theorem einstein_of_proportional_and_bianchi (hd : d ≠ 0) (α : ℝ) (f : M → ℝ)
    (hEq : ∀ x, α • S.T x = S.R x + f x • minkowskiMatrix d) :
    ∃ Λ : ℝ, ∀ x : M,
      S.R x - ((1 / 2 : ℝ) * minkowskiTrace (S.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = α • S.T x := by
  obtain ⟨Λ, hΛ⟩ := S.bianchi_determines_scalar hd α f hEq
  refine ⟨Λ, fun x => ?_⟩
  have hx := hEq x
  rw [hΛ x, add_smul, neg_mul, neg_smul] at hx
  rw [hx, sub_eq_add_neg, add_assoc]

end FieldDiffGeom

/-- **STRUCTURE** (a region of admissible fields with a local horizon at every point). As
`SpacetimeHorizonField`, over `FieldDiffGeom`. -/
structure FieldHorizonField (M : Type*) (d : ℕ) extends FieldDiffGeom M d where
  η : ℝ
  η_pos : 0 < η
  ħ : ℝ
  ħ_pos : 0 < ħ
  c : ℝ
  c_pos : 0 < c
  horizon : M → HorizonGeometry d
  horizon_T : ∀ x : M, (horizon x).T = T x
  horizon_R : ∀ x : M, (horizon x).R = R x
  horizon_η : ∀ x : M, (horizon x).η = η
  horizon_ħ : ∀ x : M, (horizon x).ħ = ħ
  horizon_c : ∀ x : M, (horizon x).c = c

/-- **THEOREM** (Jacobson's Einstein equation over admissible fields). Clausius at every null
generator of every point, `d ≥ 3`: Einstein's equation with some `Λ` and coupling `2π/(ħη)`. -/
theorem field_jacobson_einstein_equation (hd : 3 ≤ d) (F : FieldHorizonField M d)
    (hClausius : ∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) :
    ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x := by
  have hPoint : ∀ x : M,
      ∃ f : ℝ, couplingConstant F.ħ F.η • F.T x = F.R x + f • minkowskiMatrix d := by
    intro x
    let Hx : HorizonThermo d :=
      { toHorizonGeometry := F.horizon x
        clausius := fun k hk => by
          rw [F.horizon_η x]
          exact hClausius x k hk }
    obtain ⟨f, hf, _⟩ := jacobson_pointwise hd Hx
    refine ⟨f, ?_⟩
    have hf' : couplingConstant (F.horizon x).ħ (F.horizon x).η •
        (F.horizon x).T = (F.horizon x).R + f • minkowskiMatrix d := hf
    rwa [F.horizon_ħ x, F.horizon_η x, F.horizon_T x, F.horizon_R x] at hf'
  choose f hf using hPoint
  exact F.toFieldDiffGeom.einstein_of_proportional_and_bianchi (by omega)
    (couplingConstant F.ħ F.η) f hf

/-- **THEOREM** (the converse over admissible fields). Einstein's equation with some `Λ` at every
point gives Clausius at every null generator of every point. -/
theorem field_clausius_of_einstein_field (F : FieldHorizonField M d)
    (hEin : ∃ Λ : ℝ, ∀ x : M,
      F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x) :
    ∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k := by
  obtain ⟨Λ, hΛ⟩ := hEin
  intro x k hk
  have hpoint : (F.horizon x).deltaQ k =
      (F.horizon x).TU * (F.horizon x).η * (F.horizon x).deltaA k := by
    apply clausius_of_einstein_pointwise (F.horizon x) ⟨Λ, ?_⟩ k hk
    rw [F.horizon_R x, F.horizon_T x, F.horizon_ħ x, F.horizon_η x]
    exact hΛ x
  rwa [F.horizon_η x] at hpoint

/-- **THEOREM** (Clausius ⇔ Einstein over admissible fields). -/
theorem field_clausius_iff_einstein (hd : 3 ≤ d) (F : FieldHorizonField M d) :
    (∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) ↔
      (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x) :=
  ⟨field_jacobson_einstein_equation hd F, field_clausius_of_einstein_field F⟩

/-! ## The all-functions structure is the instance with both submodules `⊤` -/

/-- **CONSTRUCTION**. `SpacetimeDiffGeom` as a `FieldDiffGeom` in which every field is
admissible. -/
def SpacetimeDiffGeom.toField (S : SpacetimeDiffGeom M d) : FieldDiffGeom M d where
  T := S.T
  R := S.R
  scalars := ⊤
  tensors := ⊤
  T_mem := Submodule.mem_top
  R_mem := Submodule.mem_top
  trace_mem _ _ := Submodule.mem_top
  metric_mem _ _ := Submodule.mem_top
  div := S.div ∘ₗ (⊤ : Submodule ℝ (M → Matrix (Fin d) (Fin d) ℝ)).subtype
  extDeriv := S.extDeriv ∘ₗ (⊤ : Submodule ℝ (M → ℝ)).subtype
  div_T_eq_zero := S.div_T_eq_zero
  contracted_bianchi := S.contracted_bianchi
  div_scalar_metric f _ := S.div_scalar_metric f
  connected_const f _ h := S.connected_const f h

/-- **CONSTRUCTION**. `SpacetimeHorizonField` as a `FieldHorizonField`. -/
def SpacetimeHorizonField.toField (F : SpacetimeHorizonField M d) : FieldHorizonField M d where
  toFieldDiffGeom := F.toSpacetimeDiffGeom.toField
  η := F.η
  η_pos := F.η_pos
  ħ := F.ħ
  ħ_pos := F.ħ_pos
  c := F.c
  c_pos := F.c_pos
  horizon := F.horizon
  horizon_T := F.horizon_T
  horizon_R := F.horizon_R
  horizon_η := F.horizon_η
  horizon_ħ := F.horizon_ħ
  horizon_c := F.horizon_c

/-- **THEOREM** (corollary). `Jacobson.clausius_iff_einstein` is the field version at the
all-functions instance. -/
theorem clausius_iff_einstein_of_field (hd : 3 ≤ d) (F : SpacetimeHorizonField M d) :
    (∀ x : M, ∀ k : Fin d → ℝ, IsNull k →
      (F.horizon x).deltaQ k = (F.horizon x).TU * F.η * (F.horizon x).deltaA k) ↔
      (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ F.η • F.T x) :=
  field_clausius_iff_einstein hd F.toField

/-! ## The trace-reversed tensor on admissible fields -/

theorem minkowskiTrace_traceReversed_aux (hd : 3 ≤ d) (α : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    minkowskiTrace (α • (A - (minkowskiTrace A / ((d : ℝ) - 2)) • minkowskiMatrix d)) =
      (-2 * α) * (minkowskiTrace A / ((d : ℝ) - 2)) := by
  have hd2 : (d : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold minkowskiTrace
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
    Matrix.trace_smul, minkowskiMatrix_mul_self, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul]
  field_simp
  ring

/-- **THEOREM** (Bianchi for the trace-reversed tensor, admissible fields). Let `div` and
`extDeriv` be linear on submodules of admissible fields, with traces and `f G` admissible and
metric compatibility. If an admissible `T` has `div T = 0`, then
`R = α (T − tr_G T / (d − 2) G)` is admissible and `div R = ½ extDeriv (tr_G R)`, in `d ≥ 3`. -/
theorem field_bianchi_of_traceReversed (hd : 3 ≤ d)
    (scalars : Submodule ℝ (M → ℝ)) (tensors : Submodule ℝ (M → Matrix (Fin d) (Fin d) ℝ))
    (trace_mem : ∀ A ∈ tensors, (fun x => minkowskiTrace (A x)) ∈ scalars)
    (metric_mem : ∀ f ∈ scalars, scalarMetricField d f ∈ tensors)
    (div : tensors →ₗ[ℝ] (M → Fin d → ℝ)) (extDeriv : scalars →ₗ[ℝ] (M → Fin d → ℝ))
    (hmc : ∀ (f : M → ℝ) (hf : f ∈ scalars),
      div ⟨scalarMetricField d f, metric_mem f hf⟩ = extDeriv ⟨f, hf⟩)
    (T : M → Matrix (Fin d) (Fin d) ℝ) (hTm : T ∈ tensors) (hT : div ⟨T, hTm⟩ = 0) (α : ℝ)
    (hRm : (fun x => α • (T x - (minkowskiTrace (T x) / ((d : ℝ) - 2)) • minkowskiMatrix d))
      ∈ tensors)
    (htrm : (fun x => minkowskiTrace
      (α • (T x - (minkowskiTrace (T x) / ((d : ℝ) - 2)) • minkowskiMatrix d))) ∈ scalars) :
    div ⟨_, hRm⟩ = (1 / 2 : ℝ) • extDeriv ⟨_, htrm⟩ := by
  set s : M → ℝ := fun x => minkowskiTrace (T x) / ((d : ℝ) - 2) with hs
  have hsm : s ∈ scalars := by
    have h := scalars.smul_mem (1 / ((d : ℝ) - 2)) (trace_mem T hTm)
    convert h using 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, s]
    ring
  have hR : (⟨_, hRm⟩ : tensors) =
      α • ((⟨T, hTm⟩ : tensors) - ⟨scalarMetricField d s, metric_mem s hsm⟩) := by
    apply Subtype.ext
    funext x
    rfl
  have htr : (⟨_, htrm⟩ : scalars) = (-2 * α) • (⟨s, hsm⟩ : scalars) := by
    apply Subtype.ext
    funext x
    exact minkowskiTrace_traceReversed_aux hd α (T x)
  rw [hR, htr, map_smul, map_sub, hT, hmc s hsm, map_smul, smul_smul, zero_sub, smul_neg,
    ← neg_smul]
  congr 1
  ring

/-- **THEOREM** (conservation from the Bianchi identity). Let `div` and `extDeriv` be linear on
admissible fields with metric compatibility, and let an admissible `R` satisfy the contracted
Bianchi identity. If `α ≠ 0` and `α T = R − ½ (tr_G R) G` at every point for an admissible `T`,
then `div T = 0`. In the metric instance (`Geometry/ConformalFRW.lean`) the Bianchi identity is
the metric's, so conservation of the matter is derived, not assumed. -/
theorem field_conservation_of_einstein
    (scalars : Submodule ℝ (M → ℝ)) (tensors : Submodule ℝ (M → Matrix (Fin d) (Fin d) ℝ))
    (trace_mem : ∀ A ∈ tensors, (fun x => minkowskiTrace (A x)) ∈ scalars)
    (metric_mem : ∀ f ∈ scalars, scalarMetricField d f ∈ tensors)
    (div : tensors →ₗ[ℝ] (M → Fin d → ℝ)) (extDeriv : scalars →ₗ[ℝ] (M → Fin d → ℝ))
    (hmc : ∀ (f : M → ℝ) (hf : f ∈ scalars),
      div ⟨scalarMetricField d f, metric_mem f hf⟩ = extDeriv ⟨f, hf⟩)
    (R : M → Matrix (Fin d) (Fin d) ℝ) (hRm : R ∈ tensors)
    (hB : div ⟨R, hRm⟩ = (1 / 2 : ℝ) • extDeriv ⟨_, trace_mem R hRm⟩)
    (T : M → Matrix (Fin d) (Fin d) ℝ) (hTm : T ∈ tensors) {α : ℝ} (hα : α ≠ 0)
    (hEq : ∀ x, α • T x = R x - ((1 / 2 : ℝ) * minkowskiTrace (R x)) • minkowskiMatrix d) :
    div ⟨T, hTm⟩ = 0 := by
  have htr := trace_mem R hRm
  have hs : (1 / 2 : ℝ) • (fun x => minkowskiTrace (R x)) ∈ scalars := scalars.smul_mem _ htr
  have hT : (⟨T, hTm⟩ : tensors) =
      α⁻¹ • ((⟨R, hRm⟩ : tensors) - ⟨scalarMetricField d _, metric_mem _ hs⟩) := by
    apply Subtype.ext; funext x
    change T x = α⁻¹ • (R x - ((1 / 2 : ℝ) • (fun x => minkowskiTrace (R x))) x • minkowskiMatrix d)
    rw [Pi.smul_apply, smul_eq_mul, ← hEq x, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hsc : (⟨(1 / 2 : ℝ) • (fun x => minkowskiTrace (R x)), hs⟩ : scalars) =
      (1 / 2 : ℝ) • ⟨_, htr⟩ := rfl
  rw [hT, map_smul, map_sub, hB, hmc _ hs, hsc, map_smul, sub_self, smul_zero]

end Unification.Jacobson

#print axioms Unification.Jacobson.FieldDiffGeom.minkowskiTrace_smul_metric
#print axioms Unification.Jacobson.FieldDiffGeom.scalar_mem_of_eq
#print axioms Unification.Jacobson.FieldDiffGeom.bianchi_determines_scalar
#print axioms Unification.Jacobson.FieldDiffGeom.einstein_of_proportional_and_bianchi
#print axioms Unification.Jacobson.field_jacobson_einstein_equation
#print axioms Unification.Jacobson.field_clausius_of_einstein_field
#print axioms Unification.Jacobson.field_clausius_iff_einstein
#print axioms Unification.Jacobson.clausius_iff_einstein_of_field
#print axioms Unification.Jacobson.minkowskiTrace_traceReversed_aux
#print axioms Unification.Jacobson.field_bianchi_of_traceReversed
#print axioms Unification.Jacobson.field_conservation_of_einstein
