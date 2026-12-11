/-
Vendored unchanged from google-deepmind/formal-papers (PaperLib), Apache License 2.0,
path `PaperLib/Dynamics/Ergodic/DyadicSolenoid.lean`, retrieved 2026-12-10.
No changes were needed to build it here.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The Dyadic Solenoid as the Natural Invertible Extension of Circle Doubling

This file constructs the *dyadic solenoid* $X_2$ as the natural invertible measure-preserving
extension of the circle-doubling endomorphism $T_2(t) = 2t \pmod{1}$ on `UnitAddCircle = ℝ ⧸ ℤ`
(Einsiedler–Ward, Chapter 2; Halmos; Walters), together with its canonical Haar probability
measure and its adelic topological group realizations:
$$X_2 \cong (\mathbb{R} \times \mathbb{Z}_2) / \delta_{\mathbb{Z}}(\mathbb{Z}) \cong
  (\mathbb{R} \times \mathbb{Q}_2) / \delta(\mathbb{Z}[1/2]).$$

## Main declarations

- `Dynamics.dyadicSolenoid`: the inverse-limit subgroup
  $\{x \in \mathbb{T}^{\mathbb{Z}} \mid \forall k \in \mathbb{Z},\, x_{k+1} = 2 x_k\}$ of
  `ℤ → UnitAddCircle`, with `isClosed_dyadicSolenoid`, `CompactSpace dyadicSolenoid`,
  `SecondCountableTopology dyadicSolenoid`, and `Nontrivial dyadicSolenoid`.
- `Dynamics.dyadicSolenoidShift`: the continuous additive group automorphism
  `dyadicSolenoid ≃ₜ+ dyadicSolenoid` given by the left shift `(x ↦ fun k ↦ x (k + 1))`, which
  agrees with coordinatewise doubling `x ↦ 2 • x`.
- `Dynamics.dyadicSolenoidProj`: the continuous surjective coordinate-zero factor projection
  `dyadicSolenoid →+ UnitAddCircle`, satisfying the factor semiconjugacy
  `dyadicSolenoidProj (dyadicSolenoidShift x) = 2 • dyadicSolenoidProj x` and separating points
  under backward iterates `dyadicSolenoidShift.symm^[n]`.
- `Dynamics.dyadicSolenoidHaarMeasure`: the normalized Haar probability measure on
  `dyadicSolenoid`, with `measurePreserving_dyadicSolenoidShift`,
  `measurePreserving_dyadicSolenoidShift_symm`, `measurePreserving_dyadicSolenoidProj`, and
  `Dynamics.measurePreserving_two_nsmul_unitAddCircle`.
- `Dynamics.dyadicRationals`, `Dynamics.dyadicDiagHom`, `Dynamics.intDyadicDiagHom`: the ring
  $\mathbb{Z}[1/2] \subset \mathbb{Q}$ and its discrete diagonal embeddings into
  $\mathbb{R} \times \mathbb{Q}_2$ and $\mathbb{R} \times \mathbb{Z}_2$.
- `Dynamics.dyadicSolenoidEquivAdelicInt`, `Dynamics.adelicIntEquivAdelic`,
  `Dynamics.dyadicSolenoidEquivAdelic`, `Dynamics.dyadicSolenoidEquivAdelic_semiconj`:
  continuous additive group isomorphisms identifying the dyadic solenoid with the compact adelic
  quotients and conjugating `dyadicSolenoidShift` to multiplication by $2$.
-/

public section

open scoped Topology
open MeasureTheory Set

namespace Dynamics

section InverseLimit

/-- The *dyadic solenoid* $X_2 = \{x \in \mathbb{T}^{\mathbb{Z}} \mid \forall k \in \mathbb{Z},\,
x_{k+1} = 2 x_k\}$ realized as a closed additive subgroup of `ℤ → UnitAddCircle`. -/
def dyadicSolenoid : AddSubgroup (ℤ → UnitAddCircle) where
  carrier := {x | ∀ k : ℤ, x (k + 1) = 2 • x k}
  zero_mem' k := by simp
  add_mem' {x y} hx hy k := by simp [hx k, hy k, smul_add]
  neg_mem' {x} hx k := by simp [hx k, smul_neg]

theorem dyadicSolenoid_def :
    (dyadicSolenoid : Set (ℤ → UnitAddCircle)) = {x | ∀ k : ℤ, x (k + 1) = 2 • x k} := by rfl

@[simp, grind =]
theorem mem_dyadicSolenoid_iff {x : ℤ → UnitAddCircle} :
    x ∈ dyadicSolenoid ↔ ∀ k : ℤ, x (k + 1) = 2 • x k := by rfl

/-- The dyadic solenoid is closed in the product space `ℤ → UnitAddCircle`. -/
theorem isClosed_dyadicSolenoid : IsClosed (dyadicSolenoid : Set (ℤ → UnitAddCircle)) := by
  have hset : (dyadicSolenoid : Set (ℤ → UnitAddCircle)) =
      ⋂ k : ℤ, {x : ℤ → UnitAddCircle | x (k + 1) = 2 • x k} := by
    ext x
    simp
  rw [hset]
  refine isClosed_iInter fun k ↦ isClosed_eq (continuous_apply (k + 1)) ?_
  have hcont : Continuous (fun x : ℤ → UnitAddCircle ↦ x k + x k) :=
    (continuous_apply k).add (continuous_apply k)
  simpa only [two_nsmul] using hcont

/-- The dyadic solenoid is compact as a closed subset of the compact product
`ℤ → UnitAddCircle`. -/
instance : CompactSpace dyadicSolenoid :=
  isCompact_iff_compactSpace.mp isClosed_dyadicSolenoid.isCompact

/-- The dyadic solenoid is second-countable as a subspace of `ℤ → UnitAddCircle`. -/
instance : SecondCountableTopology dyadicSolenoid :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Concrete nontrivial point of the dyadic solenoid, obtained by projecting
$k \mapsto 2^{k - 1} \pmod{1}$. -/
private noncomputable def dyadicSolenoidNontrivialPoint : dyadicSolenoid :=
  ⟨fun k ↦ (((2 : ℝ) ^ (k - 1) : ℝ) : UnitAddCircle), fun k ↦ by
    change (((2 : ℝ) ^ (k + 1 - 1) : ℝ) : UnitAddCircle) =
      2 • (((2 : ℝ) ^ (k - 1) : ℝ) : UnitAddCircle)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    have hpow : (2 : ℝ) ^ (k + 1 - 1) = (2 : ℝ) * (2 : ℝ) ^ (k - 1) := by
      have : k + 1 - 1 = 1 + (k - 1) := by omega
      rw [this, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    simpa only [Nat.cast_ofNat] using hpow⟩

/-- The dyadic solenoid is nontrivial, witnessed by `(2^(k - 1) mod 1)_{k ∈ ℤ} ≠ 0`. -/
instance : Nontrivial dyadicSolenoid := by
  refine ⟨⟨dyadicSolenoidNontrivialPoint, 0, fun h ↦ ?_⟩⟩
  have h0 : dyadicSolenoidNontrivialPoint.1 0 = 0 := congr_fun (congrArg Subtype.val h) 0
  change (((2 : ℝ) ^ ((0 : ℤ) - 1) : ℝ) : UnitAddCircle) = 0 at h0
  rw [AddCircle.coe_eq_zero_iff] at h0
  rcases h0 with ⟨m, hm⟩
  rw [zsmul_eq_mul, mul_one, zero_sub, zpow_neg_one] at hm
  have h2m : (2 : ℝ) * (m : ℝ) = 1 := by linarith
  have h2mZ : (2 : ℤ) * m = 1 := by exact_mod_cast h2m
  omega

/-- The invertible shift automorphism on the dyadic solenoid, shifting coordinates by `+1`
(equivalently, multiplying every coordinate by `2`). -/
def dyadicSolenoidShift : dyadicSolenoid ≃ₜ+ dyadicSolenoid where
  toFun x := ⟨fun k ↦ x.1 (k + 1), fun k ↦ (mem_dyadicSolenoid_iff.mp x.2) (k + 1)⟩
  invFun x := ⟨fun k ↦ x.1 (k - 1), fun k ↦ by
    change x.1 (k + 1 - 1) = 2 • x.1 (k - 1)
    rw [add_sub_cancel_right]
    have h := (mem_dyadicSolenoid_iff.mp x.2) (k - 1)
    rwa [sub_add_cancel] at h⟩
  left_inv x := by
    ext k
    simp
  right_inv x := by
    ext k
    simp
  map_add' x y := by
    ext k
    rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    exact (continuous_apply (k + 1)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    exact (continuous_apply (k - 1)).comp continuous_subtype_val

theorem dyadicSolenoidShift_def (x : dyadicSolenoid) :
    dyadicSolenoidShift x =
      ⟨fun k ↦ x.1 (k + 1), mem_dyadicSolenoid_iff.mpr fun k ↦
        (mem_dyadicSolenoid_iff.mp x.2) (k + 1)⟩ := by rfl

@[simp, grind =]
theorem dyadicSolenoidShift_apply_coe (x : dyadicSolenoid) (k : ℤ) :
    (dyadicSolenoidShift x).1 k = x.1 (k + 1) := by rfl

@[simp, grind =]
theorem dyadicSolenoidShift_symm_apply_coe (x : dyadicSolenoid) (k : ℤ) :
    (dyadicSolenoidShift.symm x).1 k = x.1 (k - 1) := by rfl

/-- On the dyadic solenoid, the left shift equals coordinatewise doubling `x ↦ 2 • x`. -/
theorem dyadicSolenoidShift_eq_two_nsmul (x : dyadicSolenoid) :
    dyadicSolenoidShift x = 2 • x := by
  ext k
  exact (mem_dyadicSolenoid_iff.mp x.2) k

/-- Coordinate-zero factor projection `π₀ : X₂ →+ UnitAddCircle`. -/
def dyadicSolenoidProj : dyadicSolenoid →+ UnitAddCircle where
  toFun x := x.1 0
  map_zero' := rfl
  map_add' _ _ := rfl

theorem dyadicSolenoidProj_def (x : dyadicSolenoid) :
    dyadicSolenoidProj x = x.1 0 := by rfl

@[simp, grind =]
theorem dyadicSolenoidProj_apply (x : dyadicSolenoid) :
    dyadicSolenoidProj x = x.1 0 := by rfl

/-- The coordinate-zero projection `dyadicSolenoidProj` is continuous. -/
theorem continuous_dyadicSolenoidProj : Continuous dyadicSolenoidProj :=
  (continuous_apply (0 : ℤ)).comp continuous_subtype_val

/-- The coordinate-zero projection `dyadicSolenoidProj` is surjective onto `UnitAddCircle`. -/
theorem surjective_dyadicSolenoidProj : Function.Surjective dyadicSolenoidProj := by
  intro t
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨⟨fun k ↦ (((2 : ℝ) ^ k * s : ℝ) : UnitAddCircle), fun k ↦ ?_⟩, ?_⟩
  · change (((2 : ℝ) ^ (k + 1) * s : ℝ) : UnitAddCircle) =
      2 • (((2 : ℝ) ^ k * s : ℝ) : UnitAddCircle)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    ring
  · simp [dyadicSolenoidProj_apply]

/-- **Factor semiconjugacy.** The coordinate-zero projection intertwines `dyadicSolenoidShift` with
circle doubling `t ↦ 2 • t`. -/
theorem dyadicSolenoidProj_semiconj :
    Function.Semiconj dyadicSolenoidProj dyadicSolenoidShift (fun t : UnitAddCircle ↦ 2 • t) :=
  fun x ↦ (mem_dyadicSolenoid_iff.mp x.2) 0

/-- Iterated factor semiconjugacy between `dyadicSolenoidShift^[n]` and circle doubling
`(2 • ·)^[n]`. -/
theorem dyadicSolenoidProj_semiconj_iterate (n : ℕ) :
    Function.Semiconj dyadicSolenoidProj (dyadicSolenoidShift^[n])
      ((fun t : UnitAddCircle ↦ 2 • t)^[n]) :=
  dyadicSolenoidProj_semiconj.iterate_right n

/-- Action of the `n`-th backward iterate `dyadicSolenoidShift.symm^[n]` on coordinate `k`. -/
theorem dyadicSolenoidShift_symm_iterate_apply_coe (n : ℕ) (x : dyadicSolenoid) (k : ℤ) :
    (dyadicSolenoidShift.symm^[n] x).1 k = x.1 (k - n) := by
  induction n generalizing x k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, dyadicSolenoidShift_symm_apply_coe, ih]
    exact congrArg x.1 (by push_cast; ring)

/-- **Past coordinates separate points of the solenoid.** Two points of `dyadicSolenoid` coincide
if all backward projections `dyadicSolenoidProj (dyadicSolenoidShift.symm^[n] x)` coincide. -/
theorem dyadicSolenoid_ext_of_proj_symm_iterate_eq {x y : dyadicSolenoid}
    (h : ∀ n : ℕ, dyadicSolenoidProj (dyadicSolenoidShift.symm^[n] x) =
      dyadicSolenoidProj (dyadicSolenoidShift.symm^[n] y)) :
    x = y := by
  ext k
  cases k with
  | ofNat m =>
    change x.1 (m : ℤ) = y.1 (m : ℤ)
    induction m with
    | zero => simpa [dyadicSolenoidProj_apply] using h 0
    | succ m ih =>
      rw [Nat.cast_succ, (mem_dyadicSolenoid_iff.mp x.2) m, (mem_dyadicSolenoid_iff.mp y.2) m, ih]
  | negSucc m =>
    have hm := h (m + 1)
    simp only [dyadicSolenoidProj_apply, dyadicSolenoidShift_symm_iterate_apply_coe,
      zero_sub] at hm
    exact hm

end InverseLimit

section HaarMeasure

/-- Normalized Haar probability measure on the compact abelian group `dyadicSolenoid`. -/
noncomputable def dyadicSolenoidHaarMeasure : Measure dyadicSolenoid :=
  Measure.addHaarMeasure ⊤

/-- Definitional unfolding of `dyadicSolenoidHaarMeasure`. -/
theorem dyadicSolenoidHaarMeasure_def :
    dyadicSolenoidHaarMeasure = Measure.addHaarMeasure ⊤ := by rfl

/-- `dyadicSolenoidHaarMeasure` is a Haar measure on `dyadicSolenoid`. -/
instance : Measure.IsAddHaarMeasure dyadicSolenoidHaarMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure (Measure.addHaarMeasure ⊤))

/-- `dyadicSolenoidHaarMeasure` is a probability measure on `dyadicSolenoid`. -/
instance : IsProbabilityMeasure dyadicSolenoidHaarMeasure :=
  ⟨Measure.addHaarMeasure_self⟩

/-- **Circle doubling preserves Haar measure.** The endomorphism `t ↦ 2 • t` on `UnitAddCircle`
preserves `AddCircle.haarAddCircle`. -/
theorem measurePreserving_two_nsmul_unitAddCircle :
    MeasurePreserving (fun t : UnitAddCircle ↦ 2 • t)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  let f : UnitAddCircle →+ UnitAddCircle :=
    { toFun := fun t ↦ 2 • t
      map_zero' := by simp
      map_add' := fun x y ↦ smul_add 2 x y }
  have hcont : Continuous f := by
    have : (f : UnitAddCircle → UnitAddCircle) = fun t ↦ t + t := funext fun t ↦ two_nsmul t
    rw [this]
    exact continuous_id.add continuous_id
  have hsurj : Function.Surjective f := fun t ↦ by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨((s / 2 : ℝ) : UnitAddCircle), ?_⟩
    change 2 • ((s / 2 : ℝ) : UnitAddCircle) = (s : UnitAddCircle)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  exact AddMonoidHom.measurePreserving (f := f) hcont hsurj (by simp)

/-- **Measure preservation of the dyadic solenoid shift.** -/
theorem measurePreserving_dyadicSolenoidShift :
    MeasurePreserving dyadicSolenoidShift
      dyadicSolenoidHaarMeasure dyadicSolenoidHaarMeasure :=
  AddMonoidHom.measurePreserving (f := dyadicSolenoidShift.toAddMonoidHom)
    dyadicSolenoidShift.continuous dyadicSolenoidShift.surjective (by simp)

/-- **Measure preservation of the inverse dyadic solenoid shift.** -/
theorem measurePreserving_dyadicSolenoidShift_symm :
    MeasurePreserving dyadicSolenoidShift.symm
      dyadicSolenoidHaarMeasure dyadicSolenoidHaarMeasure :=
  AddMonoidHom.measurePreserving (f := dyadicSolenoidShift.symm.toAddMonoidHom)
    dyadicSolenoidShift.symm.continuous dyadicSolenoidShift.symm.surjective (by simp)

/-- **Measure preservation of the factor projection onto circle doubling.** The coordinate-zero
projection `dyadicSolenoidProj` is a measure-preserving factor from
`(dyadicSolenoid, dyadicSolenoidHaarMeasure, dyadicSolenoidShift)` onto
`(UnitAddCircle, AddCircle.haarAddCircle, (2 • ·))`. -/
theorem measurePreserving_dyadicSolenoidProj :
    MeasurePreserving dyadicSolenoidProj
      dyadicSolenoidHaarMeasure AddCircle.haarAddCircle :=
  AddMonoidHom.measurePreserving (f := dyadicSolenoidProj)
    continuous_dyadicSolenoidProj surjective_dyadicSolenoidProj (by simp)

end HaarMeasure

section AdelicRealization

/-- The subring $\mathbb{Z}[1/2] \subset \mathbb{Q}$ of dyadic rationals. -/
def dyadicRationals : Subring ℚ :=
  Subring.closure {(1 / 2 : ℚ)}

theorem dyadicRationals_def : dyadicRationals = Subring.closure {(1 / 2 : ℚ)} := by rfl

private def dyadicSubringAux : Subring ℚ where
  carrier := {r : ℚ | ∃ (a : ℤ) (n : ℕ), r = (a : ℚ) / (2 : ℚ) ^ n}
  mul_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    refine ⟨a * b, n + m, ?_⟩
    push_cast
    rw [pow_add, div_mul_div_comm]
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    refine ⟨a * 2 ^ m + b * 2 ^ n, n + m, ?_⟩
    push_cast
    rw [pow_add, div_add_div _ _ (by positivity) (by positivity)]
    ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, n, rfl⟩
    exact ⟨-a, n, by push_cast; ring⟩

@[simp, grind =]
theorem mem_dyadicRationals_iff {r : ℚ} :
    r ∈ dyadicRationals ↔ ∃ (a : ℤ) (n : ℕ), r = (a : ℚ) / (2 : ℚ) ^ n := by
  constructor
  · intro hr
    have hle : dyadicRationals ≤ dyadicSubringAux := by
      rw [dyadicRationals_def, Subring.closure_le]
      rintro x hx
      simp only [mem_singleton_iff] at hx
      exact ⟨1, 1, by rw [hx]; ring⟩
    exact hle hr
  · rintro ⟨a, n, rfl⟩
    have h1 : (a : ℚ) ∈ dyadicRationals := intCast_mem _ a
    have h2 : ((1 / 2 : ℚ) ^ n) ∈ dyadicRationals :=
      pow_mem (Subring.subset_closure (mem_singleton _)) n
    have hmul : (a : ℚ) * (1 / 2 : ℚ) ^ n ∈ dyadicRationals := mul_mem h1 h2
    simpa [div_eq_mul_inv, one_div, inv_pow] using hmul

/-- Diagonal embedding $\delta : \mathbb{Z}[1/2] \to \mathbb{R} \times \mathbb{Q}_2$. -/
noncomputable def dyadicDiagHom : dyadicRationals →+ ℝ × ℚ_[2] :=
  (AddMonoidHom.prod (Rat.castHom ℝ).toAddMonoidHom (Rat.castHom ℚ_[2]).toAddMonoidHom).comp
    dyadicRationals.subtype.toAddMonoidHom

/-- Definitional unfolding of `dyadicDiagHom`. -/
theorem dyadicDiagHom_def :
    dyadicDiagHom =
      (AddMonoidHom.prod (Rat.castHom ℝ).toAddMonoidHom (Rat.castHom ℚ_[2]).toAddMonoidHom).comp
        dyadicRationals.subtype.toAddMonoidHom := by rfl

@[simp, grind =]
theorem dyadicDiagHom_apply (q : dyadicRationals) :
    dyadicDiagHom q = ((q.1 : ℝ), (q.1 : ℚ_[2])) := by rfl

/-- Diagonal embedding $\delta_{\mathbb{Z}} : \mathbb{Z} \to \mathbb{R} \times \mathbb{Z}_2$. -/
noncomputable def intDyadicDiagHom : ℤ →+ ℝ × ℤ_[2] :=
  AddMonoidHom.prod (Int.castAddHom ℝ) (Int.castAddHom ℤ_[2])

/-- Definitional unfolding of `intDyadicDiagHom`. -/
theorem intDyadicDiagHom_def :
    intDyadicDiagHom = AddMonoidHom.prod (Int.castAddHom ℝ) (Int.castAddHom ℤ_[2]) := by rfl

@[simp, grind =]
theorem intDyadicDiagHom_apply (m : ℤ) :
    intDyadicDiagHom m = ((m : ℝ), (m : ℤ_[2])) := by rfl

private lemma exists_int_eq_of_dyadic_norm_le_one (a : ℤ) (n : ℕ) (r : ℚ)
    (hr : r = (a : ℚ) / (2 : ℚ) ^ n) (hnorm : ‖(r : ℚ_[2])‖ ≤ 1) :
    ∃ m : ℤ, r = m := by
  have hdvd : ((2 : ℕ) : ℤ) ^ n ∣ a := by
    rw [← Padic.norm_int_le_pow_iff_dvd (p := 2) a n]
    have ha : (a : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) ^ n * (r : ℚ_[2]) := by
      have : (a : ℚ) = (2 : ℚ) ^ n * r := by rw [hr, mul_div_cancel₀ _ (by positivity)]
      exact_mod_cast this
    rw [ha, norm_mul]
    calc ‖((2 : ℕ) : ℚ_[2]) ^ n‖ * ‖(r : ℚ_[2])‖
      _ ≤ ‖((2 : ℕ) : ℚ_[2]) ^ n‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
        rw [mul_one, norm_pow, Padic.norm_p]
        simp only [Nat.cast_ofNat, inv_pow, zpow_neg, zpow_natCast]
  obtain ⟨m, rfl⟩ := hdvd
  refine ⟨m, ?_⟩
  rw [hr]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]

/-- The diagonal embedding `dyadicDiagHom` is injective. -/
theorem injective_dyadicDiagHom : Function.Injective dyadicDiagHom := by
  intro x y hxy
  ext
  exact Rat.cast_injective (α := ℝ) (congrArg Prod.fst hxy)

/-- The diagonal image $\delta(\mathbb{Z}[1/2])$ is a discrete subgroup of
$\mathbb{R} \times \mathbb{Q}_2$. -/
theorem discreteTopology_dyadicDiagHom_range : DiscreteTopology dyadicDiagHom.range := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have hU : IsOpen (Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : ℚ_[2]) 1) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  suffices h :
      (Subtype.val ⁻¹' (Set.Ioo (-1 : ℝ) 1 ×ˢ Metric.ball (0 : ℚ_[2]) 1) :
        Set dyadicDiagHom.range) = {0} by
    rw [← h]
    exact isOpen_induced hU
  ext ⟨_, ⟨q, rfl⟩⟩
  simp only [mem_preimage, mem_prod, mem_Ioo, Metric.mem_ball, dist_zero_right,
    mem_singleton_iff, Subtype.ext_iff]
  change (-1 < (q.1 : ℝ) ∧ (q.1 : ℝ) < 1) ∧ ‖(q.1 : ℚ_[2])‖ < 1 ↔ dyadicDiagHom q = 0
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨a, n, hq⟩ := mem_dyadicRationals_iff.mp q.2
    obtain ⟨m, hm⟩ := exists_int_eq_of_dyadic_norm_le_one a n q.1 hq h3.le
    have hq_real : (q.1 : ℝ) = (m : ℝ) := by exact_mod_cast hm
    have hm1 : ((-1 : ℤ) : ℝ) < (m : ℝ) := by simpa [hq_real] using h1
    have hm2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by simpa [hq_real] using h2
    have hm0 : m = 0 := by
      have : -1 < m := Int.cast_lt.mp hm1
      have : m < 1 := Int.cast_lt.mp hm2
      omega
    have hq0 : q = 0 := by ext; simp [hm, hm0]
    simp [hq0]
  · intro h
    have hq0 : q = 0 := injective_dyadicDiagHom (by simpa using h)
    subst hq0
    simp

/-- The quotient $(\mathbb{R} \times \mathbb{Z}_2) / \delta_{\mathbb{Z}}(\mathbb{Z})$ is
compact. -/
theorem compactSpace_quot_intDyadicDiagHom :
    CompactSpace ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) := by
  rw [← isCompact_univ_iff]
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℤ_[2])) :=
    isCompact_Icc.prod isCompact_univ
  have hsurj :
      (QuotientAddGroup.mk : ℝ × ℤ_[2] → (ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set ℤ_[2])) = Set.univ := by
    ext q
    simp only [mem_image, mem_prod, mem_Icc, mem_univ, and_true, iff_true]
    obtain ⟨⟨s, z⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨(Int.fract s, z - ⌊s⌋), ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    refine ⟨⌊s⌋, ?_⟩
    ext <;> simp only [intDyadicDiagHom_apply, Int.fract, Prod.neg_mk, neg_sub, Prod.mk_add_mk,
      sub_add_cancel]
  rw [← hsurj]
  exact hK.image QuotientAddGroup.continuous_mk

private noncomputable def inclRealPadicInt : ℝ × ℤ_[2] →+ ℝ × ℚ_[2] :=
  (AddMonoidHom.id ℝ).prodMap (PadicInt.Coe.ringHom (p := 2)).toAddMonoidHom

private lemma intDyadicDiagHom_le_comap :
    intDyadicDiagHom.range ≤ dyadicDiagHom.range.comap inclRealPadicInt := by
  rintro _ ⟨m, rfl⟩
  refine ⟨⟨m, intCast_mem _ m⟩, ?_⟩
  ext <;> simp [dyadicDiagHom_apply, intDyadicDiagHom_apply, inclRealPadicInt]

private noncomputable def quotMapIntToRat :
    ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) →+ ((ℝ × ℚ_[2]) ⧸ dyadicDiagHom.range) :=
  QuotientAddGroup.map intDyadicDiagHom.range dyadicDiagHom.range inclRealPadicInt
    intDyadicDiagHom_le_comap

private lemma continuous_quotMapIntToRat : Continuous quotMapIntToRat := by
  rw [(QuotientAddGroup.isQuotientMap_mk intDyadicDiagHom.range).continuous_iff]
  exact QuotientAddGroup.continuous_mk.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private lemma injective_quotMapIntToRat : Function.Injective quotMapIntToRat := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨⟨s, z⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  change QuotientAddGroup.mk (inclRealPadicInt (s, z)) = 0 at hq
  rw [QuotientAddGroup.eq_zero_iff] at hq
  obtain ⟨r, hr⟩ := hq
  have hs : (r.1 : ℝ) = s := congrArg Prod.fst hr
  have hz : (r.1 : ℚ_[2]) = (z : ℚ_[2]) := congrArg Prod.snd hr
  obtain ⟨a, n, hr_eq⟩ := mem_dyadicRationals_iff.mp r.2
  have hnorm : ‖(r.1 : ℚ_[2])‖ ≤ 1 := by
    rw [hz]
    exact PadicInt.norm_le_one z
  obtain ⟨m, hm⟩ := exists_int_eq_of_dyadic_norm_le_one a n r.1 hr_eq hnorm
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨m, ?_⟩
  ext
  · simp [intDyadicDiagHom_apply, ← hs, hm]
  · simp [intDyadicDiagHom_apply, ← hz, hm]

private lemma surjective_quotMapIntToRat : Function.Surjective quotMapIntToRat := by
  intro q
  obtain ⟨⟨s, r⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖((2 : ℕ) : ℚ_[2]) ^ n * r‖ ≤ 1 := by
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 (show (0 : ℝ) < (‖r‖ + 1)⁻¹ by positivity)
    refine ⟨n, ?_⟩
    rw [norm_mul, norm_pow, Padic.norm_p]
    have h1 : ((2 : ℕ) : ℝ)⁻¹ ^ n = ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
      simp only [Nat.cast_ofNat, inv_pow, zpow_neg, zpow_natCast]
    rw [h1]
    calc ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) * ‖r‖
      _ ≤ (‖r‖ + 1)⁻¹ * ‖r‖ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
      _ ≤ (‖r‖ + 1)⁻¹ * (‖r‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let y : ℤ_[2] := ⟨((2 : ℕ) : ℚ_[2]) ^ n * r, hn⟩
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n y)
  let q_dyad : dyadicRationals := ⟨(y.appr n : ℚ) / (2 : ℚ) ^ n,
    mem_dyadicRationals_iff.mpr ⟨y.appr n, n, by push_cast; rfl⟩⟩
  have hr_eq : r - (q_dyad.1 : ℚ_[2]) = (z : ℚ_[2]) := by
    apply mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0)))
    calc ((2 : ℕ) : ℚ_[2]) ^ n * (r - (q_dyad.1 : ℚ_[2]))
      _ = ((2 : ℕ) : ℚ_[2]) ^ n * r -
          ((2 : ℕ) : ℚ_[2]) ^ n * ((y.appr n : ℚ) / (2 : ℚ) ^ n : ℚ_[2]) := by
        simp [q_dyad, mul_sub]
      _ = (y : ℚ_[2]) - (y.appr n : ℚ_[2]) := by
        congr 1
        have : (2 : ℚ) ^ n * ((y.appr n : ℚ) / (2 : ℚ) ^ n) = (y.appr n : ℚ) :=
          mul_div_cancel₀ _ (by positivity)
        exact_mod_cast this
      _ = (((y - (y.appr n : ℤ_[2])) : ℤ_[2]) : ℚ_[2]) := by push_cast; rfl
      _ = ((2 : ℕ) : ℚ_[2]) ^ n * (z : ℚ_[2]) := by rw [hz]; push_cast; rfl
  refine ⟨QuotientAddGroup.mk (s - q_dyad.1, z), ?_⟩
  change QuotientAddGroup.mk (inclRealPadicInt (s - q_dyad.1, z)) = QuotientAddGroup.mk (s, r)
  rw [QuotientAddGroup.eq]
  refine ⟨q_dyad, ?_⟩
  ext
  · simp [dyadicDiagHom_apply, inclRealPadicInt]
  · change (q_dyad.1 : ℚ_[2]) = -(z : ℚ_[2]) + r
    linear_combination -hr_eq

/-- Continuous additive group isomorphism
$(\mathbb{R} \times \mathbb{Z}_2) / \delta_{\mathbb{Z}}(\mathbb{Z}) \simeq_{t+}
 (\mathbb{R} \times \mathbb{Q}_2) / \delta(\mathbb{Z}[1/2])$. -/
noncomputable def adelicIntEquivAdelic :
    ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) ≃ₜ+ ((ℝ × ℚ_[2]) ⧸ dyadicDiagHom.range) :=
  have : CompactSpace ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) :=
    compactSpace_quot_intDyadicDiagHom
  have : DiscreteTopology dyadicDiagHom.range := discreteTopology_dyadicDiagHom_range
  let eAdd : ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) ≃+ ((ℝ × ℚ_[2]) ⧸ dyadicDiagHom.range) :=
    AddEquiv.ofBijective quotMapIntToRat ⟨injective_quotMapIntToRat, surjective_quotMapIntToRat⟩
  let eHomeo : ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) ≃ₜ ((ℝ × ℚ_[2]) ⧸ dyadicDiagHom.range) :=
    Continuous.homeoOfEquivCompactToT2 (f := eAdd.toEquiv) continuous_quotMapIntToRat
  { eAdd, eHomeo with }

/-- Definitional characterization of `adelicIntEquivAdelic` as the quotient map induced by
`(s, z) ↦ (s, (z : ℚ_[2]))`. -/
theorem adelicIntEquivAdelic_def (q : (ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) :
    adelicIntEquivAdelic q =
      QuotientAddGroup.map intDyadicDiagHom.range dyadicDiagHom.range
        ((AddMonoidHom.id ℝ).prodMap (PadicInt.Coe.ringHom (p := 2)).toAddMonoidHom)
        (by
          rintro _ ⟨m, rfl⟩
          refine ⟨⟨m, intCast_mem _ m⟩, ?_⟩
          ext <;> simp) q := by rfl

@[simp, grind =]
theorem adelicIntEquivAdelic_mk (s : ℝ) (z : ℤ_[2]) :
    adelicIntEquivAdelic (QuotientAddGroup.mk (s, z)) =
      QuotientAddGroup.mk (s, (z : ℚ_[2])) := by rfl

/-- The adelic quotient $(\mathbb{R} \times \mathbb{Q}_2) / \delta(\mathbb{Z}[1/2])$ is
compact. -/
theorem compactSpace_quot_dyadicDiagHom :
    CompactSpace ((ℝ × ℚ_[2]) ⧸ dyadicDiagHom.range) := by
  have : CompactSpace ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) :=
    compactSpace_quot_intDyadicDiagHom
  exact adelicIntEquivAdelic.toHomeomorph.compactSpace

/-! ### Explicit isomorphism between `dyadicSolenoid` and `(ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range` -/

private noncomputable def dyadicPowHom (n : ℕ) : ℤ →+ UnitAddCircle :=
  zmultiplesHom UnitAddCircle ((((2 : ℝ) ^ n)⁻¹ : ℝ) : UnitAddCircle)

private lemma dyadicPowHom_apply (n : ℕ) (m : ℤ) :
    dyadicPowHom n m = (((m : ℝ) * ((2 : ℝ) ^ n)⁻¹ : ℝ) : UnitAddCircle) := by
  change m • ((((2 : ℝ) ^ n)⁻¹ : ℝ) : UnitAddCircle) = _
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

private lemma dyadicPowHom_eq_zero_iff (n : ℕ) (m : ℤ) :
    dyadicPowHom n m = 0 ↔ ((2 : ℕ) : ℤ) ^ n ∣ m := by
  rw [dyadicPowHom_apply, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    refine ⟨k, ?_⟩
    have hk' : (m : ℝ) = (2 : ℝ) ^ n * (k : ℝ) := by
      calc (m : ℝ) = (m : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := by
            rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
        _ = (2 : ℝ) ^ n * (k : ℝ) := by rw [← hk]; ring
    exact_mod_cast hk'
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    push_cast
    rw [mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]

private lemma dyadicPowHom_two_pow (n : ℕ) : dyadicPowHom n ((2 ^ n : ℕ) : ℤ) = 0 := by
  rw [dyadicPowHom_eq_zero_iff]
  exact ⟨1, by push_cast; ring⟩

private noncomputable def zmodPowToCircle (n : ℕ) : ZMod (2 ^ n) →+ UnitAddCircle :=
  ZMod.lift (2 ^ n) ⟨dyadicPowHom n, dyadicPowHom_two_pow n⟩

private lemma zmodPowToCircle_intCast (n : ℕ) (m : ℤ) :
    zmodPowToCircle n (m : ZMod (2 ^ n)) = dyadicPowHom n m :=
  ZMod.lift_coe (2 ^ n) ⟨dyadicPowHom n, dyadicPowHom_two_pow n⟩ m

private lemma injective_zmodPowToCircle (n : ℕ) : Function.Injective (zmodPowToCircle n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hval : (a.val : ZMod (2 ^ n)) = a := ZMod.natCast_zmod_val a
  rw [← hval, ← Int.cast_natCast, zmodPowToCircle_intCast, dyadicPowHom_eq_zero_iff] at ha
  rw [← hval, ← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using ha

private noncomputable def padicToCircle (n : ℕ) : ℤ_[2] →+ UnitAddCircle :=
  (zmodPowToCircle n).comp (PadicInt.toZModPow n).toAddMonoidHom

private lemma continuous_padicToCircle (n : ℕ) : Continuous (padicToCircle n) := by
  apply IsLocallyConstant.continuous
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z₀
  filter_upwards [Metric.ball_mem_nhds z₀ (show (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) by positivity)]
    with z hz
  change zmodPowToCircle n (PadicInt.toZModPow n z) = zmodPowToCircle n (PadicInt.toZModPow n z₀)
  congr 1
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact (Metric.mem_ball.mp hz).le

private lemma padicToCircle_zero (z : ℤ_[2]) : padicToCircle 0 z = 0 := by
  have h0 : (PadicInt.toZModPow 0 z).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt _)
  have hz : PadicInt.toZModPow 0 z = 0 := by
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow 0 z), h0, Nat.cast_zero]
  change zmodPowToCircle 0 (PadicInt.toZModPow 0 z) = 0
  rw [hz, map_zero]

private lemma padicToCircle_intCast (n : ℕ) (m : ℤ) :
    padicToCircle n (m : ℤ_[2]) = ((((2 : ℝ) ^ n)⁻¹ * (m : ℝ) : ℝ) : UnitAddCircle) := by
  change zmodPowToCircle n (PadicInt.toZModPow n (m : ℤ_[2])) = _
  rw [map_intCast, zmodPowToCircle_intCast, dyadicPowHom_apply, mul_comm]

private lemma two_nsmul_dyadicPowHom_succ (n : ℕ) (m : ℤ) :
    2 • dyadicPowHom (n + 1) m = dyadicPowHom n m := by
  rw [dyadicPowHom_apply, dyadicPowHom_apply, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  congr 1
  push_cast
  ring

private lemma two_nsmul_padicToCircle_succ (n : ℕ) (z : ℤ_[2]) :
    2 • padicToCircle (n + 1) z = padicToCircle n z := by
  set m : ℤ := ↑((PadicInt.toZModPow (n + 1) z).val)
  have hm1 : (m : ZMod (2 ^ (n + 1))) = PadicInt.toZModPow (n + 1) z := by
    simp [m]
  have hm0 : (m : ZMod (2 ^ n)) = PadicInt.toZModPow n z := by
    rw [← PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n) z, ← hm1,
      ZMod.cast_intCast (pow_dvd_pow 2 (Nat.le_succ n))]
  change 2 • zmodPowToCircle (n + 1) (PadicInt.toZModPow (n + 1) z) =
    zmodPowToCircle n (PadicInt.toZModPow n z)
  rw [← hm1, ← hm0, zmodPowToCircle_intCast, zmodPowToCircle_intCast, two_nsmul_dyadicPowHom_succ]

private noncomputable def realScaleToCircle (c : ℝ) : ℝ →+ UnitAddCircle :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
    (LinearMap.mulLeft ℝ c).toAddMonoidHom

private lemma continuous_realScaleToCircle (c : ℝ) : Continuous (realScaleToCircle c) :=
  QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_id)

private noncomputable def solenoidCoordHom : ℤ → (ℝ × ℤ_[2] →+ UnitAddCircle)
  | Int.ofNat n => (realScaleToCircle ((2 : ℝ) ^ n)).comp (AddMonoidHom.fst ℝ ℤ_[2])
  | Int.negSucc m =>
      (realScaleToCircle (((2 : ℝ) ^ (m + 1))⁻¹)).comp (AddMonoidHom.fst ℝ ℤ_[2]) -
        (padicToCircle (m + 1)).comp (AddMonoidHom.snd ℝ ℤ_[2])

private lemma continuous_solenoidCoordHom (k : ℤ) : Continuous (solenoidCoordHom k) := by
  cases k with
  | ofNat n =>
    exact (continuous_realScaleToCircle _).comp continuous_fst
  | negSucc m =>
    exact ((continuous_realScaleToCircle _).comp continuous_fst).sub
      ((continuous_padicToCircle (m + 1)).comp continuous_snd)

private lemma solenoidCoordHom_ofNat (n : ℕ) (s : ℝ) (z : ℤ_[2]) :
    solenoidCoordHom (n : ℤ) (s, z) = (((2 : ℝ) ^ n * s : ℝ) : UnitAddCircle) := rfl

private lemma solenoidCoordHom_neg_nat (n : ℕ) (s : ℝ) (z : ℤ_[2]) :
    solenoidCoordHom (-(n : ℤ)) (s, z) =
      ((((2 : ℝ) ^ n)⁻¹ * s : ℝ) : UnitAddCircle) - padicToCircle n z := by
  cases n with
  | zero =>
    change (((2 : ℝ) ^ 0 * s : ℝ) : UnitAddCircle) = _
    rw [padicToCircle_zero, sub_zero]
    simp
  | succ m => rfl

private lemma solenoidCoordHom_mem_dyadicSolenoid (p : ℝ × ℤ_[2]) (k : ℤ) :
    solenoidCoordHom (k + 1) p = 2 • solenoidCoordHom k p := by
  rcases p with ⟨s, z⟩
  cases k with
  | ofNat n =>
    change solenoidCoordHom ((n + 1 : ℕ) : ℤ) (s, z) = 2 • solenoidCoordHom (n : ℤ) (s, z)
    rw [solenoidCoordHom_ofNat, solenoidCoordHom_ofNat, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  | negSucc m =>
    have hk1 : Int.negSucc m + 1 = -(m : ℤ) := by omega
    have hk0 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [hk1, hk0, solenoidCoordHom_neg_nat, solenoidCoordHom_neg_nat, smul_sub,
      two_nsmul_padicToCircle_succ]
    congr 1
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring

private noncomputable def adelicIntToSolenoidHom : ℝ × ℤ_[2] →+ dyadicSolenoid :=
  (AddMonoidHom.pi solenoidCoordHom).codRestrict dyadicSolenoid solenoidCoordHom_mem_dyadicSolenoid

private lemma intDyadicDiagHom_le_ker :
    intDyadicDiagHom.range ≤ adelicIntToSolenoidHom.ker := by
  rintro _ ⟨m, rfl⟩
  rw [AddMonoidHom.mem_ker]
  ext k
  change solenoidCoordHom k (m, m) = 0
  cases k with
  | ofNat n =>
    change solenoidCoordHom (n : ℤ) (m, m) = 0
    rw [solenoidCoordHom_ofNat, AddCircle.coe_eq_zero_iff]
    exact ⟨2 ^ n * m, by rw [zsmul_eq_mul, mul_one]; push_cast; ring⟩
  | negSucc n =>
    change solenoidCoordHom (-((n + 1 : ℕ) : ℤ)) (m, m) = 0
    rw [solenoidCoordHom_neg_nat, padicToCircle_intCast, sub_self]

private noncomputable def quotAdelicIntToSolenoid :
    ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) →+ dyadicSolenoid :=
  QuotientAddGroup.lift intDyadicDiagHom.range adelicIntToSolenoidHom intDyadicDiagHom_le_ker

private lemma continuous_quotAdelicIntToSolenoid :
    Continuous quotAdelicIntToSolenoid := by
  rw [(QuotientAddGroup.isQuotientMap_mk intDyadicDiagHom.range).continuous_iff]
  exact Continuous.subtype_mk (continuous_pi continuous_solenoidCoordHom) _

private lemma injective_quotAdelicIntToSolenoid :
    Function.Injective quotAdelicIntToSolenoid := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨⟨s, z⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  change adelicIntToSolenoidHom (s, z) = 0 at hq
  have h0 : solenoidCoordHom 0 (s, z) = 0 := congr_fun (congrArg Subtype.val hq) 0
  change (((2 : ℝ) ^ 0 * s : ℝ) : UnitAddCircle) = 0 at h0
  rw [pow_zero, one_mul, AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hm
  have hsub : adelicIntToSolenoidHom ((s, z) - intDyadicDiagHom m) = 0 := by
    rw [map_sub, hq, zero_sub, neg_eq_zero]
    exact intDyadicDiagHom_le_ker ⟨m, rfl⟩
  have hzm : z - m = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_zero]
    apply injective_zmodPowToCircle n
    rw [map_zero]
    have hn : solenoidCoordHom (-(n : ℤ)) (s - m, z - m) = 0 :=
      congr_fun (congrArg Subtype.val hsub) (-(n : ℤ))
    rw [solenoidCoordHom_neg_nat, hm, sub_self, mul_zero, QuotientAddGroup.mk_zero,
      zero_sub, neg_eq_zero] at hn
    exact hn
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨m, ?_⟩
  ext
  · exact hm
  · simp [intDyadicDiagHom_apply, (sub_eq_zero.mp hzm).symm]

private lemma surjective_quotAdelicIntToSolenoid :
    Function.Surjective quotAdelicIntToSolenoid := by
  intro x
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x.1 0)
  have hx_ofNat : ∀ n : ℕ, x.1 (n : ℤ) = (((2 : ℝ) ^ n * s : ℝ) : UnitAddCircle) := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, pow_zero, one_mul]
      exact hs.symm
    | succ n ih =>
      rw [Nat.cast_succ, (mem_dyadicSolenoid_iff.mp x.2) (n : ℤ), ih,
        ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      congr 1
      push_cast
      ring
  let d : ℕ → UnitAddCircle :=
    fun n ↦ ((((2 : ℝ) ^ n)⁻¹ * s : ℝ) : UnitAddCircle) - x.1 (-(n : ℤ))
  have hd_zero : d 0 = 0 := by
    simp [d, hs]
  have hd_step : ∀ n : ℕ, 2 • d (n + 1) = d n := by
    intro n
    have hx_neg : x.1 (-(n : ℤ)) = 2 • x.1 (-((n + 1 : ℕ) : ℤ)) := by
      have := (mem_dyadicSolenoid_iff.mp x.2) (-((n + 1 : ℕ) : ℤ))
      have hidx : (-((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) := by omega
      rwa [hidx] at this
    dsimp only [d]
    rw [smul_sub, ← hx_neg]
    congr 1
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    ring
  have hd_pow : ∀ n : ℕ, (2 ^ n) • d n = 0 := by
    intro n
    induction n with
    | zero => simp [hd_zero]
    | succ n ih => rw [pow_succ, mul_smul, hd_step n, ih]
  have hex_f : ∀ n : ℕ, ∃ m : ℤ, dyadicPowHom n m = d n := by
    intro n
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (d n)
    have hr0 : (((2 : ℝ) ^ n * r : ℝ) : UnitAddCircle) = 0 := by
      have := hd_pow n
      rw [← hr, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul] at this
      simpa using this
    rw [AddCircle.coe_eq_zero_iff] at hr0
    obtain ⟨m, hm⟩ := hr0
    rw [zsmul_eq_mul, mul_one] at hm
    refine ⟨m, ?_⟩
    rw [dyadicPowHom_apply, hm, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
    exact hr
  choose f hf using hex_f
  have hdvd : ∀ n : ℕ, ((2 : ℕ) : ℤ) ^ n ∣ f (n + 1) - f n := by
    intro n
    rw [← dyadicPowHom_eq_zero_iff, map_sub, ← two_nsmul_dyadicPowHom_succ, hf (n + 1), hf n,
      hd_step n, sub_self]
  let z : ℤ_[2] := PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 2 hdvd)
  have hψ : ∀ n : ℕ, padicToCircle n z = d n := by
    intro n
    change zmodPowToCircle n (PadicInt.toZModPow n z) = d n
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 2 hdvd n, zmodPowToCircle_intCast, hf n]
  refine ⟨QuotientAddGroup.mk (s, z), ?_⟩
  ext k
  change solenoidCoordHom k (s, z) = x.1 k
  cases k with
  | ofNat n =>
    change solenoidCoordHom (n : ℤ) (s, z) = x.1 (n : ℤ)
    rw [solenoidCoordHom_ofNat, hx_ofNat n]
  | negSucc m =>
    change solenoidCoordHom (-((m + 1 : ℕ) : ℤ)) (s, z) = x.1 (-((m + 1 : ℕ) : ℤ))
    rw [solenoidCoordHom_neg_nat, hψ (m + 1)]
    dsimp [d]
    abel

/-- **Integral adelic realization of the dyadic solenoid:**
$X_2 \simeq_{t+} (\mathbb{R} \times \mathbb{Z}_2) / \delta_{\mathbb{Z}}(\mathbb{Z})$. -/
noncomputable def dyadicSolenoidEquivAdelicInt :
    dyadicSolenoid ≃ₜ+ ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) :=
  have : CompactSpace ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) :=
    compactSpace_quot_intDyadicDiagHom
  let eAdd : ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) ≃+ dyadicSolenoid :=
    AddEquiv.ofBijective quotAdelicIntToSolenoid
      ⟨injective_quotAdelicIntToSolenoid, surjective_quotAdelicIntToSolenoid⟩
  let eHomeo : ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) ≃ₜ dyadicSolenoid :=
    Continuous.homeoOfEquivCompactToT2 (f := eAdd.toEquiv) continuous_quotAdelicIntToSolenoid
  ({ eAdd, eHomeo with } : ((ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) ≃ₜ+ dyadicSolenoid).symm

/-- Evaluation of `dyadicSolenoidEquivAdelicInt.symm` on cosets `[(s, z)]` at nonnegative
coordinates `n : ℕ`. -/
@[simp]
theorem dyadicSolenoidEquivAdelicInt_symm_mk_apply_nat (s : ℝ) (z : ℤ_[2]) (n : ℕ) :
    (dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (s, z))).1 (n : ℤ) =
      (((2 : ℝ) ^ n * s : ℝ) : UnitAddCircle) := by rfl

/-- Evaluation of `dyadicSolenoidEquivAdelicInt.symm` on cosets `[(s, z)]` at nonpositive
coordinates `-(n : ℤ)`. -/
@[simp]
theorem dyadicSolenoidEquivAdelicInt_symm_mk_apply_neg_nat (s : ℝ) (z : ℤ_[2]) (n : ℕ) :
    (dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (s, z))).1 (-(n : ℤ)) =
      (((s - ((PadicInt.toZModPow n z).val : ℝ)) / (2 : ℝ) ^ n : ℝ) : UnitAddCircle) := by
  change solenoidCoordHom (-(n : ℤ)) (s, z) = _
  rw [solenoidCoordHom_neg_nat]
  have hpadic : padicToCircle n z =
      ((((PadicInt.toZModPow n z).val : ℝ) * ((2 : ℝ) ^ n)⁻¹ : ℝ) : UnitAddCircle) := by
    change zmodPowToCircle n (PadicInt.toZModPow n z) = _
    have hval : (((PadicInt.toZModPow n z).val : ℤ) : ZMod (2 ^ n)) = PadicInt.toZModPow n z := by
      simp
    rw [← hval, zmodPowToCircle_intCast, dyadicPowHom_apply]
    simp
  rw [hpadic, ← QuotientAddGroup.mk_sub]
  congr 1
  ring

/-- Coordinate `0` of `dyadicSolenoidEquivAdelicInt.symm [(s, z)]` is `s mod 1`. -/
@[simp]
theorem dyadicSolenoidEquivAdelicInt_symm_mk_apply_zero (s : ℝ) (z : ℤ_[2]) :
    (dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (s, z))).1 0 =
      (s : UnitAddCircle) := by
  rw [← Nat.cast_zero, dyadicSolenoidEquivAdelicInt_symm_mk_apply_nat]
  simp

/-- The coordinate-zero projection of `dyadicSolenoidEquivAdelicInt.symm [(s, z)]` is `s mod 1`. -/
theorem dyadicSolenoidProj_dyadicSolenoidEquivAdelicInt_symm_mk (s : ℝ) (z : ℤ_[2]) :
    dyadicSolenoidProj (dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (s, z))) =
      (s : UnitAddCircle) := by
  simp

/-- Definitional characterization of `dyadicSolenoidEquivAdelicInt` on cosets `[(s, z)]`. -/
theorem dyadicSolenoidEquivAdelicInt_def (x : dyadicSolenoid) (s : ℝ) (z : ℤ_[2]) :
    dyadicSolenoidEquivAdelicInt x = QuotientAddGroup.mk (s, z) ↔
      (∀ n : ℕ, x.1 (n : ℤ) = (((2 : ℝ) ^ n * s : ℝ) : UnitAddCircle)) ∧
      (∀ n : ℕ, x.1 (-(n : ℤ)) =
        (((s - ((PadicInt.toZModPow n z).val : ℝ)) / (2 : ℝ) ^ n : ℝ) : UnitAddCircle)) := by
  rw [← ContinuousAddEquiv.eq_symm_apply]
  constructor
  · rintro rfl
    exact ⟨fun n ↦ dyadicSolenoidEquivAdelicInt_symm_mk_apply_nat s z n,
      fun n ↦ dyadicSolenoidEquivAdelicInt_symm_mk_apply_neg_nat s z n⟩
  · rintro ⟨hpos, hneg⟩
    ext k
    cases k with
    | ofNat n =>
      exact (hpos n).trans (dyadicSolenoidEquivAdelicInt_symm_mk_apply_nat s z n).symm
    | negSucc m =>
      change x.1 (-((m + 1 : ℕ) : ℤ)) =
        (dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (s, z))).1 (-((m + 1 : ℕ) : ℤ))
      exact (hneg (m + 1)).trans
        (dyadicSolenoidEquivAdelicInt_symm_mk_apply_neg_nat s z (m + 1)).symm

/-- **Adelic realization of the dyadic solenoid:**
$X_2 \simeq_{t+} (\mathbb{R} \times \mathbb{Q}_2) / \delta(\mathbb{Z}[1/2])$. -/
noncomputable def dyadicSolenoidEquivAdelic :
    dyadicSolenoid ≃ₜ+ ((ℝ × ℚ_[2]) ⧸ dyadicDiagHom.range) :=
  dyadicSolenoidEquivAdelicInt.trans adelicIntEquivAdelic

/-- Definitional unfolding of `dyadicSolenoidEquivAdelic`. -/
theorem dyadicSolenoidEquivAdelic_def :
    dyadicSolenoidEquivAdelic = dyadicSolenoidEquivAdelicInt.trans adelicIntEquivAdelic := by rfl

@[simp, grind =]
theorem dyadicSolenoidEquivAdelic_apply (x : dyadicSolenoid) :
    dyadicSolenoidEquivAdelic x = adelicIntEquivAdelic (dyadicSolenoidEquivAdelicInt x) := by rfl

/-- Evaluation of `dyadicSolenoidEquivAdelic.symm` on integral adelic cosets
`[(s, (z : ℚ_[2]))]`. -/
@[simp]
theorem dyadicSolenoidEquivAdelic_symm_mk_padicInt (s : ℝ) (z : ℤ_[2]) :
    dyadicSolenoidEquivAdelic.symm (QuotientAddGroup.mk (s, (z : ℚ_[2]))) =
      dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (s, z)) := by
  rw [← adelicIntEquivAdelic_mk s z, dyadicSolenoidEquivAdelic_def]
  exact congrArg dyadicSolenoidEquivAdelicInt.symm
    (adelicIntEquivAdelic.symm_apply_apply (QuotientAddGroup.mk (s, z)))

/-- **Adelic doubling formula.** Multiplication by $2$ on
$(\mathbb{R} \times \mathbb{Q}_2) / \delta(\mathbb{Z}[1/2])$ acts coordinatewise as
$(s, r) \mapsto (2s, 2r)$. -/
theorem two_nsmul_mk_adelic (s : ℝ) (r : ℚ_[2]) :
    (2 : ℕ) • (QuotientAddGroup.mk (s, r) : (ℝ × ℚ_[2]) ⧸ dyadicDiagHom.range) =
      QuotientAddGroup.mk (2 * s, 2 * r) := by
  rw [← QuotientAddGroup.mk_nsmul]
  congr 1
  ext <;> simp [two_mul]

/-- **Topological group conjugacy of the solenoid shift with adelic doubling.** -/
theorem dyadicSolenoidEquivAdelic_semiconj (x : dyadicSolenoid) :
    dyadicSolenoidEquivAdelic (dyadicSolenoidShift x) =
      (2 : ℕ) • dyadicSolenoidEquivAdelic x := by
  rw [dyadicSolenoidShift_eq_two_nsmul, map_nsmul]

end AdelicRealization

end Dynamics

end
