import Mathlib.Analysis.Normed.Module.HahnBanach
import Unification.GlobalMarkov.OpNorm

/-!
# The ordered norm `‖X‖_{A:C|B}`

For `X` on `A ⊗ B ⊗ C`,
`‖X‖_{A:C|B} = inf { ∑ⱼ ‖Lⱼ‖ ‖Rⱼ‖ : X = ∑ⱼ (Lⱼ ⊗ 1_C)(1_A ⊗ Rⱼ) }`
with `Lⱼ` on `AB`, `Rⱼ` on `BC`, and `‖·‖` the operator norm (Kim, eq. 8).
A decomposition is a finite list of pairs `(Lⱼ, Rⱼ)`.

Proved here: every operator has a decomposition (`exists_decomp`); the ordered norm is a
norm (`orderedNorm_add_le`, `orderedNorm_smul`, `orderedNorm_eq_zero_iff`, packaged as the
`NormedSpace` on the synonym `OrderedOps`); it dominates the operator norm
(`opNorm_le_orderedNorm`); it is invariant under `U_AB · X · U_BC` for unitaries
(`orderedNorm_unitary_mul_mul_unitary`) and equals one on `U_AB U_BC`
(`orderedNorm_unitary_product`); and a linear functional is bounded by `c` in the ordered
norm exactly when it is bounded by `c ‖L‖ ‖R‖` on ordered products (`dual_bound_iff`, the
content of eq. 10). By Hahn–Banach the ordered norm of `X` is attained by such a
functional (`exists_dual_functional`).
-/

namespace Unification.GlobalMarkov

open Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

variable (A B C : Type*) [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- A finite ordered decomposition: the list of pairs `(Lⱼ, Rⱼ)`. -/
abbrev Decomp := List (Matrix (A × B) (A × B) ℂ × Matrix (B × C) (B × C) ℂ)

variable {A B C}

/-- The operator `∑ⱼ (Lⱼ ⊗ 1)(1 ⊗ Rⱼ)` a decomposition represents. -/
def Decomp.eval (d : Decomp A B C) : Matrix (A × B × C) (A × B × C) ℂ :=
  (d.map fun p => liftAB C p.1 * liftBC A p.2).sum

/-- Its cost `∑ⱼ ‖Lⱼ‖ ‖Rⱼ‖`. -/
def Decomp.cost (d : Decomp A B C) : ℝ :=
  (d.map fun p => ‖p.1‖ * ‖p.2‖).sum

@[simp] theorem Decomp.eval_nil : Decomp.eval ([] : Decomp A B C) = 0 := rfl
@[simp] theorem Decomp.cost_nil : Decomp.cost ([] : Decomp A B C) = 0 := rfl

@[simp] theorem Decomp.eval_cons (p) (d : Decomp A B C) :
    Decomp.eval (p :: d) = liftAB C p.1 * liftBC A p.2 + d.eval := by
  simp [Decomp.eval]

@[simp] theorem Decomp.cost_cons (p) (d : Decomp A B C) :
    Decomp.cost (p :: d) = ‖p.1‖ * ‖p.2‖ + d.cost := by
  simp [Decomp.cost]

theorem Decomp.eval_append (d e : Decomp A B C) : (d ++ e).eval = d.eval + e.eval := by
  simp [Decomp.eval]

theorem Decomp.cost_append (d e : Decomp A B C) : (d ++ e).cost = d.cost + e.cost := by
  simp [Decomp.cost]

theorem Decomp.cost_nonneg (d : Decomp A B C) : 0 ≤ d.cost := by
  induction d with
  | nil => simp
  | cons p d ih =>
    rw [Decomp.cost_cons]
    exact add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ih

/-- Each decomposition's operator is bounded in operator norm by its cost. -/
theorem Decomp.opNorm_eval_le (d : Decomp A B C) : ‖d.eval‖ ≤ d.cost := by
  induction d with
  | nil => simp
  | cons p d ih =>
    rw [Decomp.eval_cons, Decomp.cost_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    refine (l2_opNorm_mul _ _).trans ?_
    exact mul_le_mul (opNorm_liftAB_le _) (opNorm_liftBC_le _) (norm_nonneg _) (norm_nonneg _)

/-! ### Existence of decompositions -/

/-- `(L ⊗ 1_C)(1_A ⊗ R)` entrywise. -/
theorem liftAB_mul_liftBC_apply (L : Matrix (A × B) (A × B) ℂ) (R : Matrix (B × C) (B × C) ℂ)
    (z w : A × B × C) :
    (liftAB C L * liftBC A R) z w = ∑ b, L (z.1, z.2.1) (w.1, b) * R (b, z.2.2) w.2 := by
  simp only [Matrix.mul_apply, liftAB_apply, liftBC_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The slice `(a,b),(a',b') ↦ X (a,b,c) (a',b',c')`. -/
def slice (X : Matrix (A × B × C) (A × B × C) ℂ) (c c' : C) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => X (p.1, p.2, c) (q.1, q.2, c')

/-- The matrix unit `|b,c⟩⟨b,c'|` on `BC`. -/
def unitBC (b : B) (c c' : C) : Matrix (B × C) (B × C) ℂ :=
  Matrix.of fun q q' => if q = (b, c) ∧ q' = (b, c') then 1 else 0

/-- The canonical decomposition `X = ∑_{c,c',b} (slice ⊗ 1)(1 ⊗ |b c⟩⟨b c'|)`. -/
def canonicalDecomp (X : Matrix (A × B × C) (A × B × C) ℂ) : Decomp A B C :=
  (Finset.univ : Finset (C × C × B)).toList.map fun t =>
    (Matrix.of fun p q => if q.2 = t.2.2 then slice X t.1 t.2.1 p q else 0,
      unitBC t.2.2 t.1 t.2.1)

theorem canonicalDecomp_eval (X : Matrix (A × B × C) (A × B × C) ℂ) :
    (canonicalDecomp X).eval = X := by
  unfold canonicalDecomp Decomp.eval
  rw [List.map_map, Finset.sum_map_toList]
  ext z w
  rw [Matrix.sum_apply]
  simp only [Function.comp_apply, liftAB_mul_liftBC_apply, Matrix.of_apply, unitBC, slice,
    Prod.mk.injEq, ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Fintype.sum_prod_type]
  obtain ⟨a, b, c⟩ := z
  obtain ⟨a', b', c'⟩ := w
  simp only [and_assoc, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single c' (fun x _ hx => Finset.sum_eq_zero fun x1 _ =>
    ite_eq_right_iff.mpr fun h => absurd h.2.symm hx) (by simp)]
  rw [Finset.sum_eq_single b' (fun x1 _ hx => ite_eq_right_iff.mpr fun h => absurd h.1.symm hx)
    (by simp)]
  simp

theorem exists_decomp (X : Matrix (A × B × C) (A × B × C) ℂ) : ∃ d : Decomp A B C, d.eval = X :=
  ⟨canonicalDecomp X, canonicalDecomp_eval X⟩

/-! ### The ordered norm -/

/-- **The ordered norm** `‖X‖_{A:C|B}` (Kim, eq. 8). -/
def orderedNorm (X : Matrix (A × B × C) (A × B × C) ℂ) : ℝ :=
  sInf (Decomp.cost '' {d : Decomp A B C | d.eval = X})

theorem costs_nonempty (X : Matrix (A × B × C) (A × B × C) ℂ) :
    (Decomp.cost '' {d : Decomp A B C | d.eval = X}).Nonempty :=
  let ⟨d, hd⟩ := exists_decomp X; ⟨d.cost, d, hd, rfl⟩

theorem costs_bddBelow (X : Matrix (A × B × C) (A × B × C) ℂ) :
    BddBelow (Decomp.cost '' {d : Decomp A B C | d.eval = X}) :=
  ⟨0, by rintro _ ⟨d, -, rfl⟩; exact d.cost_nonneg⟩

theorem orderedNorm_le_cost {X : Matrix (A × B × C) (A × B × C) ℂ} {d : Decomp A B C}
    (hd : d.eval = X) : orderedNorm X ≤ d.cost :=
  csInf_le (costs_bddBelow X) ⟨d, hd, rfl⟩

theorem le_orderedNorm {X : Matrix (A × B × C) (A × B × C) ℂ} {c : ℝ}
    (h : ∀ d : Decomp A B C, d.eval = X → c ≤ d.cost) : c ≤ orderedNorm X :=
  le_csInf (costs_nonempty X) (by rintro _ ⟨d, hd, rfl⟩; exact h d hd)

theorem orderedNorm_nonneg (X : Matrix (A × B × C) (A × B × C) ℂ) : 0 ≤ orderedNorm X :=
  le_orderedNorm fun d _ => d.cost_nonneg

/-- The ordered norm dominates the operator norm. -/
theorem opNorm_le_orderedNorm (X : Matrix (A × B × C) (A × B × C) ℂ) : ‖X‖ ≤ orderedNorm X :=
  le_orderedNorm fun d hd => hd ▸ d.opNorm_eval_le

/-- A single ordered product: `‖(L ⊗ 1)(1 ⊗ R)‖_{A:C|B} ≤ ‖L‖ ‖R‖`. -/
theorem orderedNorm_mul_le (L : Matrix (A × B) (A × B) ℂ) (R : Matrix (B × C) (B × C) ℂ) :
    orderedNorm (liftAB C L * liftBC A R) ≤ ‖L‖ * ‖R‖ := by
  have := orderedNorm_le_cost (X := liftAB C L * liftBC A R) (d := [(L, R)]) (by simp)
  simpa using this

theorem orderedNorm_zero : orderedNorm (0 : Matrix (A × B × C) (A × B × C) ℂ) = 0 :=
  le_antisymm (orderedNorm_le_cost (d := []) rfl) (orderedNorm_nonneg _)

theorem orderedNorm_add_le (X Y : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm (X + Y) ≤ orderedNorm X + orderedNorm Y := by
  have h : ∀ d e : Decomp A B C, d.eval = X → e.eval = Y → orderedNorm (X + Y) ≤ d.cost + e.cost :=
    fun d e hd he => (orderedNorm_le_cost (d := d ++ e) (by rw [Decomp.eval_append, hd, he])).trans
      (Decomp.cost_append d e).le
  have h2 : ∀ e : Decomp A B C, e.eval = Y → orderedNorm (X + Y) - e.cost ≤ orderedNorm X :=
    fun e he => le_orderedNorm fun d hd => by linarith [h d e hd he]
  have h3 : orderedNorm (X + Y) - orderedNorm X ≤ orderedNorm Y :=
    le_orderedNorm fun e he => by linarith [h2 e he]
  linarith

/-- Scaling every left factor. -/
def Decomp.smul (c : ℂ) (d : Decomp A B C) : Decomp A B C := d.map fun p => (c • p.1, p.2)

theorem Decomp.eval_smul (c : ℂ) (d : Decomp A B C) : (d.smul c).eval = c • d.eval := by
  induction d with
  | nil => simp [Decomp.smul]
  | cons p d ih =>
    simp only [Decomp.smul, List.map_cons, Decomp.eval_cons] at ih ⊢
    rw [ih, liftAB_smul, Matrix.smul_mul, smul_add]

theorem Decomp.cost_smul (c : ℂ) (d : Decomp A B C) : (d.smul c).cost = ‖c‖ * d.cost := by
  induction d with
  | nil => simp [Decomp.smul]
  | cons p d ih =>
    simp only [Decomp.smul, List.map_cons, Decomp.cost_cons] at ih ⊢
    rw [ih, norm_smul]; ring

theorem orderedNorm_smul_le (c : ℂ) (X : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm (c • X) ≤ ‖c‖ * orderedNorm X := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [orderedNorm_zero]
  have : orderedNorm (c • X) / ‖c‖ ≤ orderedNorm X := le_orderedNorm fun d hd => by
    rw [div_le_iff₀ (norm_pos_iff.mpr hc), mul_comm, ← Decomp.cost_smul]
    exact orderedNorm_le_cost (by rw [Decomp.eval_smul, hd])
  rwa [div_le_iff₀ (norm_pos_iff.mpr hc), mul_comm] at this

theorem orderedNorm_smul (c : ℂ) (X : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm (c • X) = ‖c‖ * orderedNorm X := by
  refine le_antisymm (orderedNorm_smul_le c X) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [orderedNorm_nonneg]
  have h := orderedNorm_smul_le c⁻¹ (c • X)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, norm_inv] at h
  rwa [le_inv_mul_iff₀ (norm_pos_iff.mpr hc)] at h

theorem orderedNorm_neg (X : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm (-X) = orderedNorm X := by
  rw [← neg_one_smul ℂ X, orderedNorm_smul]; simp

theorem orderedNorm_eq_zero_iff (X : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm X = 0 ↔ X = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ orderedNorm_zero⟩
  have := opNorm_le_orderedNorm X
  rw [h] at this
  exact norm_le_zero_iff.mp this

theorem orderedNorm_sub_le (X Y : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm (X - Y) ≤ orderedNorm X + orderedNorm Y := by
  rw [sub_eq_add_neg]
  exact (orderedNorm_add_le _ _).trans_eq (by rw [orderedNorm_neg])

/-! ### The ordered norm as a norm -/

variable (A B C) in
/-- Operators on `ABC` normed by `‖·‖_{A:C|B}`. -/
def OrderedOps := Matrix (A × B × C) (A × B × C) ℂ

instance : AddCommGroup (OrderedOps A B C) := inferInstanceAs (AddCommGroup (Matrix _ _ ℂ))
instance : Module ℂ (OrderedOps A B C) := inferInstanceAs (Module ℂ (Matrix _ _ ℂ))
instance : Norm (OrderedOps A B C) := ⟨fun X => orderedNorm (A := A) (B := B) (C := C) X⟩

theorem orderedOps_core : NormedSpace.Core ℂ (OrderedOps A B C) where
  norm_nonneg X := orderedNorm_nonneg (A := A) (B := B) (C := C) X
  norm_smul c X := orderedNorm_smul (A := A) (B := B) (C := C) c X
  norm_triangle X Y := orderedNorm_add_le (A := A) (B := B) (C := C) X Y
  norm_eq_zero_iff X := orderedNorm_eq_zero_iff (A := A) (B := B) (C := C) X

instance : NormedAddCommGroup (OrderedOps A B C) := NormedAddCommGroup.ofCore orderedOps_core
instance : NormedSpace ℂ (OrderedOps A B C) := NormedSpace.ofCore orderedOps_core

/-! ### Invariance under `U_AB · X · U_BC` -/

/-- Multiplying every left factor by `U` on the left and every right factor by `V` on the
right. -/
def Decomp.mulLR (U : Matrix (A × B) (A × B) ℂ) (V : Matrix (B × C) (B × C) ℂ)
    (d : Decomp A B C) : Decomp A B C :=
  d.map fun p => (U * p.1, p.2 * V)

theorem Decomp.eval_mulLR (U : Matrix (A × B) (A × B) ℂ) (V : Matrix (B × C) (B × C) ℂ)
    (d : Decomp A B C) : (d.mulLR U V).eval = liftAB C U * d.eval * liftBC A V := by
  induction d with
  | nil => simp [Decomp.mulLR]
  | cons p d ih =>
    simp only [Decomp.mulLR, List.map_cons, Decomp.eval_cons] at ih ⊢
    rw [ih, ← liftAB_mul, ← liftBC_mul, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc]

theorem Decomp.cost_mulLR_le (U : Matrix (A × B) (A × B) ℂ) (V : Matrix (B × C) (B × C) ℂ)
    (d : Decomp A B C) : (d.mulLR U V).cost ≤ ‖U‖ * ‖V‖ * d.cost := by
  induction d with
  | nil => simp [Decomp.mulLR]
  | cons p d ih =>
    simp only [Decomp.mulLR, List.map_cons, Decomp.cost_cons] at ih ⊢
    rw [mul_add]
    refine add_le_add ?_ ih
    calc ‖U * p.1‖ * ‖p.2 * V‖ ≤ (‖U‖ * ‖p.1‖) * (‖p.2‖ * ‖V‖) :=
          mul_le_mul (l2_opNorm_mul _ _) (l2_opNorm_mul _ _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖U‖ * ‖V‖ * (‖p.1‖ * ‖p.2‖) := by ring

theorem orderedNorm_mul_mul_le (U : Matrix (A × B) (A × B) ℂ) (V : Matrix (B × C) (B × C) ℂ)
    (X : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm (liftAB C U * X * liftBC A V) ≤ ‖U‖ * ‖V‖ * orderedNorm X := by
  rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg U) (norm_nonneg V)) with h0 | hpos
  · -- `‖U‖ ‖V‖ = 0` forces `U = 0` or `V = 0`.
    rcases mul_eq_zero.mp h0.symm with hU | hV
    · rw [norm_eq_zero.mp hU, show liftAB C (0 : Matrix (A × B) (A × B) ℂ) = 0 by
        ext; simp]
      simp [orderedNorm_zero]
    · rw [norm_eq_zero.mp hV, show liftBC A (0 : Matrix (B × C) (B × C) ℂ) = 0 by
        ext; simp]
      simp [orderedNorm_zero]
  have : orderedNorm (liftAB C U * X * liftBC A V) / (‖U‖ * ‖V‖) ≤ orderedNorm X :=
    le_orderedNorm fun d hd => by
      rw [div_le_iff₀ hpos, mul_comm]
      exact (orderedNorm_le_cost (d := d.mulLR U V) (by rw [Decomp.eval_mulLR, hd])).trans
        (Decomp.cost_mulLR_le U V d)
  rwa [div_le_iff₀ hpos, mul_comm] at this

/-- **Invariance.** `‖U_AB X U_BC‖_{A:C|B} = ‖X‖_{A:C|B}` for unitaries. -/
theorem orderedNorm_unitary_mul_mul_unitary [Nonempty A] [Nonempty B] [Nonempty C]
    {U : Matrix (A × B) (A × B) ℂ} {V : Matrix (B × C) (B × C) ℂ}
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (X : Matrix (A × B × C) (A × B × C) ℂ) :
    orderedNorm (liftAB C U * X * liftBC A V) = orderedNorm X := by
  have nU := opNorm_eq_one_of_isometry hU
  have nV := opNorm_eq_one_of_isometry hV
  have nU' := opNorm_eq_one_of_isometry (U := Uᴴ) (by rw [conjTranspose_conjTranspose, hU'])
  have nV' := opNorm_eq_one_of_isometry (U := Vᴴ) (by rw [conjTranspose_conjTranspose, hV'])
  refine le_antisymm ?_ ?_
  · simpa [nU, nV] using orderedNorm_mul_mul_le U V X
  · have h := orderedNorm_mul_mul_le Uᴴ Vᴴ (liftAB C U * X * liftBC A V)
    have e : liftAB C Uᴴ * (liftAB C U * X * liftBC A V) * liftBC A Vᴴ = X := by
      simp only [← Matrix.mul_assoc, liftAB_mul, hU, liftAB_one, Matrix.one_mul]
      rw [Matrix.mul_assoc, liftBC_mul, hV', liftBC_one, Matrix.mul_one]
    rw [e, nU', nV'] at h
    simpa using h

/-- `‖U_AB U_BC‖_{A:C|B} = 1` for unitaries. -/
theorem orderedNorm_unitary_product [Nonempty A] [Nonempty B] [Nonempty C]
    {U : Matrix (A × B) (A × B) ℂ} {V : Matrix (B × C) (B × C) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    orderedNorm (liftAB C U * liftBC A V) = 1 := by
  refine le_antisymm ?_ ?_
  · have := orderedNorm_mul_le U V
    rwa [opNorm_eq_one_of_isometry hU, opNorm_eq_one_of_isometry hV, mul_one] at this
  · have hW : (liftAB C U * liftBC A V)ᴴ * (liftAB C U * liftBC A V) = 1 := by
      rw [conjTranspose_mul, liftAB_conjTranspose, liftBC_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (liftAB C Uᴴ), liftAB_mul, hU, liftAB_one, Matrix.one_mul,
        liftBC_mul, hV, liftBC_one]
    rw [← opNorm_eq_one_of_isometry hW]
    exact opNorm_le_orderedNorm _

/-! ### Dual characterisation (eq. 10) -/

/-- **Eq. (10).** A linear functional obeys `|ℓ(X)| ≤ c ‖X‖_{A:C|B}` for all `X` exactly
when `|ℓ(L R)| ≤ c ‖L‖ ‖R‖` on all ordered products. -/
theorem dual_bound_iff (ℓ : Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] ℂ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ X, ‖ℓ X‖ ≤ c * orderedNorm X) ↔
      ∀ L R, ‖ℓ (liftAB C L * liftBC A R)‖ ≤ c * (‖L‖ * ‖R‖) := by
  refine ⟨fun h L R => (h _).trans (mul_le_mul_of_nonneg_left (orderedNorm_mul_le L R) hc),
    fun h X => ?_⟩
  have hd : ∀ d : Decomp A B C, ‖ℓ d.eval‖ ≤ c * d.cost := by
    intro d
    induction d with
    | nil => simp
    | cons p d ih =>
      rw [Decomp.eval_cons, Decomp.cost_cons, map_add, mul_add]
      exact (norm_add_le _ _).trans (add_le_add (h p.1 p.2) ih)
  rcases eq_or_lt_of_le hc with rfl | hpos
  · obtain ⟨d, rfl⟩ := exists_decomp X
    simpa using hd d
  have : ‖ℓ X‖ / c ≤ orderedNorm X := le_orderedNorm fun d hdX => by
    rw [div_le_iff₀ hpos, mul_comm]; exact hdX ▸ hd d
  rwa [div_le_iff₀ hpos, mul_comm] at this

/-- **Norm duality.** The ordered norm of `X` is attained by a functional that is bounded by
`‖L‖ ‖R‖` on ordered products. -/
theorem exists_dual_functional (X : Matrix (A × B × C) (A × B × C) ℂ) :
    ∃ ℓ : Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] ℂ,
      (∀ L R, ‖ℓ (liftAB C L * liftBC A R)‖ ≤ ‖L‖ * ‖R‖) ∧ ℓ X = orderedNorm X := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℂ (show OrderedOps A B C from X)
  let ℓ : Matrix (A × B × C) (A × B × C) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => g (show OrderedOps A B C from Y)
      map_add' := fun Y Z => g.map_add (show OrderedOps A B C from Y) _
      map_smul' := fun c Y => g.map_smul c (show OrderedOps A B C from Y) }
  refine ⟨ℓ, ?_, hgx⟩
  have hb : ∀ Y, ‖ℓ Y‖ ≤ 1 * orderedNorm Y := fun Y =>
    (g.le_opNorm (show OrderedOps A B C from Y)).trans
      (mul_le_mul_of_nonneg_right hg (orderedNorm_nonneg (A := A) (B := B) (C := C) Y))
  intro L R
  simpa using (dual_bound_iff ℓ zero_le_one).mp hb L R

end

end Unification.GlobalMarkov
