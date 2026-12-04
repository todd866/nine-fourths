import Unification.RecordAnomalyD

/-!
# Planar fields on a record domain have no vortex stretching

`Unification.RecordAnomalyD` writes a Fourier (closed-triad) field on a record domain of dimension
`d` and proves `stretching_positive_of_three_le`: for every `d ≥ 3` there is a real,
divergence-free, closed-triad field whose inviscid enstrophy production, which is its vortex
stretching, equals `2`. That module defines the planar condition `IsPlanar` and the frame
`frame2` but states no planar theorem. This module states and proves the planar half, for the
same quantity `RecordAnomalyD.vortexStretching`:

* `stretching_zero_of_isPlanar`: on a record domain of any dimension, a real, divergence-free
  field whose wavevectors and whose velocities (real and imaginary parts) lie in one common
  2-plane has `vortexStretching = 0` and `enstrophyProduction = 0`;
* `stretching_zero_of_dim_two`: on a record domain of dimension `2` every real, divergence-free
  field is planar, so the same vanishing holds for every such field;
* `stretching_zero_of_plane_embedded`: the same for a field carried by the plane of the first
  two coordinates of a record domain of any dimension;
* `stretching_dichotomy`: the planar half and the `d ≥ 3` half of `RecordAnomalyD` together.

In every statement the dimension is that of the record domain on which the field is written,
and of nothing else.

## Method

With a unit orthonormal frame `(e₁, e₂)` of the plane, a velocity transverse to its wavevector
`k ≠ 0` is a complex multiple of the in-plane normal `n(k) = (k · e₂) e₁ − (k · e₁) e₂`. Each
closed triad `(p, q, r)` then contributes a fixed complex factor times a real cubic form in the
coordinates of `(p, q, r)`, and the sum of that form over the six permutations of the triad
vanishes when `p + q + r = 0`. Since the set of closed triads is invariant under those
permutations, the entire triad sum is zero: for a planar field the trilinear form itself
vanishes, not only its real part. Triads containing the zero wavevector are handled directly.

The hypotheses `IsIncomp` and `IsReal` are used. The transversality is what makes a planar
velocity a multiple of `n(k)`, and `IsReal` is what turns the trilinear form into the bilinear
triad sum that the symmetrisation needs.
-/

namespace Unification.PlanarNoStretching

open Unification.RecordAnomalyD Finset
open scoped BigOperators

noncomputable section

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

-- `normalize` is ambiguous in this file (a root-level constant shares the name), so the
-- normalisation of `Unification.RecordAnomalyD` is exported under this namespace.
export Unification.RecordAnomalyD (normalize)

/-! ## Fourier algebra on a `d`-dimensional record domain

The lemmas of `Unification.RecordAnomalyD` are private there, so the ones used here are repeated.
-/

section Algebra

variable {d : ℕ}

private lemma cDot_comm (u v : VecD d) : cDot u v = cDot v u := by
  unfold cDot
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma cDot_add_right (u v₁ v₂ : VecD d) :
    cDot u (v₁ + v₂) = cDot u v₁ + cDot u v₂ := by
  simp [cDot, mul_add, Finset.sum_add_distrib]

private lemma cDot_smul_left (α : ℂ) (u v : VecD d) : cDot (α • u) v = α * cDot u v := by
  unfold cDot
  simp [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma cDot_smul_right (α : ℂ) (u v : VecD d) :
    cDot u (α • v) = α * cDot u v := by
  unfold cDot
  simp [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma cDot_zero_left (v : VecD d) : cDot 0 v = 0 := by simp [cDot]

private lemma cDot_zero_right (u : VecD d) : cDot u 0 = 0 := by simp [cDot]

private lemma cDot_sum_right {ι : Type*} (s : Finset ι) (u : VecD d) (f : ι → VecD d) :
    cDot u (∑ i ∈ s, f i) = ∑ i ∈ s, cDot u (f i) := by
  unfold cDot
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private lemma kDot_zero_right (k : WaveVecD d) : kDot k 0 = 0 := by simp [kDot]

private lemma kDot_neg (k : WaveVecD d) (v : VecD d) : kDot (-k) v = -kDot k v := by
  simp [kDot, Finset.sum_neg_distrib]

private lemma kDot_add_right (k : WaveVecD d) (u v : VecD d) :
    kDot k (u + v) = kDot k u + kDot k v := by
  simp [kDot, mul_add, Finset.sum_add_distrib]

private lemma kDot_smul (k : WaveVecD d) (α : ℂ) (v : VecD d) :
    kDot k (α • v) = α * kDot k v := by
  unfold kDot
  simp [Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma waveNormSq_neg (k : WaveVecD d) : waveNormSq (-k) = waveNormSq k := by
  simp [waveNormSq]

private lemma vecConj_vecConj (v : VecD d) : vecConj (vecConj v) = v := by
  ext j; simp [vecConj]

private lemma vecConj_int_smul (n : ℤ) (v : VecD d) :
    vecConj ((n : ℂ) • v) = (n : ℂ) • vecConj v := by
  ext j
  simp only [vecConj, Pi.smul_apply, smul_eq_mul, map_mul, map_intCast]

private lemma leray_zero (k : WaveVecD d) : leray k 0 = 0 := by
  ext j; simp [leray, kDot_zero_right]

private lemma leray_add (k : WaveVecD d) (u v : VecD d) :
    leray k (u + v) = leray k u + leray k v := by
  ext j
  simp only [leray, Pi.add_apply, kDot_add_right]
  ring

private lemma leray_smul (k : WaveVecD d) (α : ℂ) (v : VecD d) :
    leray k (α • v) = α • leray k v := by
  ext j
  simp only [leray, Pi.smul_apply, smul_eq_mul, kDot_smul]
  ring

private lemma leray_sum {ι : Type*} (s : Finset ι) (k : WaveVecD d) (f : ι → VecD d) :
    leray k (∑ i ∈ s, f i) = ∑ i ∈ s, leray k (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [leray_zero]
  | cons a s ha ih => simp [Finset.sum_insert ha, leray_add, ih]

private lemma leray_neg (k : WaveVecD d) (v : VecD d) : leray (-k) v = leray k v := by
  ext j
  simp only [leray, kDot_neg, waveNormSq_neg, Pi.neg_apply, Int.cast_neg]
  ring

private lemma cDot_leray_of_incomp {k : WaveVecD d} {c : VecD d}
    (hc : kDot k c = 0) (v : VecD d) : cDot c (leray k v) = cDot c v := by
  calc
    cDot c (leray k v)
      = ∑ j : Fin d, (c j * v j - (kDot k v / (waveNormSq k : ℂ)) * ((k j : ℂ) * c j)) := by
          unfold cDot leray
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = cDot c v - (kDot k v / (waveNormSq k : ℂ)) * kDot k c := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          unfold cDot kDot
          rfl
    _ = cDot c v := by rw [hc, mul_zero, sub_zero]

/-- The trilinear form of a `d`-dimensional record domain as a sum over closed triads. -/
private lemma triForm_eq_triad_sum (T : TruncD d) (a b c : ModeField T) :
    triForm T a b c =
      ∑ t ∈ closedTriads T,
        Complex.I * kDot t.2.1.1 (a t.1) *
          cDot (vecConj (c (T.neg t.2.2))) (leray t.2.2.1 (b t.2.1)) := by
  unfold triForm closedTriads
  rw [← Equiv.sum_comp T.negEquiv]
  have hstep :
      (∑ r : T.K, cDot (vecConj (c (T.neg r))) (navierQuad T a b (T.neg r))) =
        ∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (a p) *
              cDot (vecConj (c (T.neg r))) (leray r.1 (b q))
          else 0 := by
    trans (∑ r : T.K, ∑ p : T.K, ∑ q : T.K,
        if p.1 + q.1 + r.1 = 0 then
          Complex.I * kDot q.1 (a p) *
            cDot (vecConj (c (T.neg r))) (leray r.1 (b q))
        else 0)
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold navierQuad advectRaw
      rw [TruncD.neg_val, leray_neg, leray_sum, cDot_sum_right]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [leray_sum, cDot_sum_right]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hiff : (p.1 + q.1 = -r.1) ↔ (p.1 + q.1 + r.1 = 0) := by
        constructor <;> intro h
        · rw [h, neg_add_cancel]
        · exact eq_neg_of_add_eq_zero_left h
      by_cases h : p.1 + q.1 + r.1 = 0
      · simp only [hiff.mpr h, neg_add_cancel, ↓reduceIte, leray_smul, cDot_smul_right]
      · simp only [h, mt hiff.mp h, ↓reduceIte, leray_zero, cDot_zero_right]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  dsimp only [TruncD.negEquiv, Equiv.coe_fn_mk]
  rw [hstep, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]

private lemma triForm_eq_triad_sum_of_solenoidal_real (T : TruncD d) (a b : ModeField T)
    {c : ModeField T} (hcI : IsIncomp T c) (hcR : IsReal T c) :
    triForm T a b c =
      ∑ t ∈ closedTriads T,
        Complex.I * kDot t.2.1.1 (a t.1) * cDot (b t.2.1) (c t.2.2) := by
  rw [triForm_eq_triad_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcr : vecConj (c (T.neg t.2.2)) = c t.2.2 := by
    rw [hcR t.2.2, vecConj_vecConj]
  rw [hcr, cDot_leray_of_incomp (hcI t.2.2), cDot_comm]

private lemma negLaplacianMode_isIncomp (T : TruncD d) {u : ModeField T}
    (huI : IsIncomp T u) : IsIncomp T (negLaplacianMode T u) := by
  intro k
  simp [negLaplacianMode, kDot_smul, huI k]

private lemma negLaplacianMode_isReal (T : TruncD d) {u : ModeField T}
    (huR : IsReal T u) : IsReal T (negLaplacianMode T u) := by
  intro k
  simp only [negLaplacianMode, TruncD.neg_val, waveNormSq_neg, huR k, vecConj_int_smul]

end Algebra

/-! ## Real scalar products, normalisation and the frame of a plane -/

section Geometry

variable {d : ℕ}

private lemma realDot_comm (x y : Fin d → ℝ) : realDot x y = realDot y x := by
  unfold realDot
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma realDot_add_left (x y z : Fin d → ℝ) :
    realDot (x + y) z = realDot x z + realDot y z := by
  unfold realDot
  simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma realDot_add_right (x y z : Fin d → ℝ) :
    realDot x (y + z) = realDot x y + realDot x z := by
  rw [realDot_comm, realDot_add_left, realDot_comm x y, realDot_comm x z]

private lemma realDot_sub_right (x y z : Fin d → ℝ) :
    realDot x (fun i => y i - z i) = realDot x y - realDot x z := by
  unfold realDot
  simp [mul_sub, Finset.sum_sub_distrib]

private lemma realDot_smul_left (c : ℝ) (x y : Fin d → ℝ) :
    realDot (fun i => c * x i) y = c * realDot x y := by
  unfold realDot
  simp [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private lemma realDot_smul_right (c : ℝ) (x y : Fin d → ℝ) :
    realDot x (fun i => c * y i) = c * realDot x y := by
  rw [realDot_comm, realDot_smul_left, realDot_comm]

private lemma realDot_zero_left (y : Fin d → ℝ) : realDot 0 y = 0 := by
  simp [realDot]

private lemma realDot_zero_right (x : Fin d → ℝ) : realDot x 0 = 0 := by
  simp [realDot]

private lemma realDot_self_nonneg (x : Fin d → ℝ) : 0 ≤ realDot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma realDot_self_eq_zero {x : Fin d → ℝ} (h : realDot x x = 0) : x = 0 := by
  ext i
  have h0 : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp h0

private lemma normalize_of_zero {v : Fin d → ℝ} (h : realDot v v = 0) :
    normalize v = 0 := by
  ext i
  simp [normalize, h]

private lemma normalize_self_dot (v : Fin d → ℝ) :
    realDot (normalize v) (normalize v) = if realDot v v = 0 then 0 else 1 := by
  by_cases h : realDot v v = 0
  · rw [normalize_of_zero h, realDot_zero_left, h]
    exact (ite_eq_left (rfl : (0 : ℝ) = 0)).symm
  · unfold normalize realDot
    have hsum : ¬ (∑ i : Fin d, v i * v i = 0) := by
      simpa [realDot] using h
    have hfun :
        (fun i => if ∑ j : Fin d, v j * v j = 0 then (0 : ℝ)
          else v i / Real.sqrt (∑ j : Fin d, v j * v j)) =
        fun i => v i / Real.sqrt (∑ j : Fin d, v j * v j) := by
      ext i
      exact ite_eq_right hsum
    rw [hfun, ite_eq_right hsum]
    simp_rw [div_mul_div_comm]
    rw [← Finset.sum_div]
    have hs2 : Real.sqrt (∑ i : Fin d, v i * v i) * Real.sqrt (∑ i : Fin d, v i * v i) =
        ∑ i : Fin d, v i * v i := by
      rw [← sq, Real.sq_sqrt (by simpa [realDot] using realDot_self_nonneg v)]
    rw [hs2]
    exact div_self hsum

private lemma frame_ortho (b1 b2 : Fin d → ℝ) :
    realDot (frame2 b1 b2).1 (frame2 b1 b2).2 = 0 := by
  show realDot (normalize b1)
      (normalize (fun i => b2 i - realDot b2 (normalize b1) * (normalize b1) i)) = 0
  set e1 := normalize b1
  set v2 := fun i => b2 i - realDot b2 e1 * e1 i
  have hself := normalize_self_dot b1
  have horth : realDot e1 v2 = 0 := by
    unfold realDot
    have hterm : ∀ i, e1 i * v2 i = e1 i * b2 i - realDot b2 e1 * (e1 i * e1 i) := by
      intro i
      simp [v2]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change realDot e1 b2 - realDot b2 e1 * realDot e1 e1 = 0
    rw [realDot_comm e1 b2]
    by_cases h0 : realDot b1 b1 = 0
    · have he0 : e1 = 0 := normalize_of_zero h0
      simp [he0, realDot]
    · simp only [h0, ite_false] at hself
      rw [hself, mul_one, sub_self]
  by_cases hv : realDot v2 v2 = 0
  · rw [normalize_of_zero hv, realDot_zero_right]
  · rw [show normalize v2 = fun i => (Real.sqrt (realDot v2 v2))⁻¹ * v2 i by
      ext i
      rw [normalize, ite_eq_right hv, div_eq_mul_inv]
      ring]
    rw [realDot_smul_right, horth, mul_zero]

private lemma frame_norm1 (b1 b2 : Fin d → ℝ) :
    realDot (frame2 b1 b2).1 (frame2 b1 b2).1 = 0 ∨
      realDot (frame2 b1 b2).1 (frame2 b1 b2).1 = 1 := by
  unfold frame2
  rw [normalize_self_dot]
  by_cases h : realDot b1 b1 = 0 <;> simp [h]

private lemma frame_norm2 (b1 b2 : Fin d → ℝ) :
    realDot (frame2 b1 b2).2 (frame2 b1 b2).2 = 0 ∨
      realDot (frame2 b1 b2).2 (frame2 b1 b2).2 = 1 := by
  unfold frame2
  rw [normalize_self_dot]
  by_cases h : realDot (fun i => b2 i - realDot b2 (normalize b1) * normalize b1 i)
      (fun i => b2 i - realDot b2 (normalize b1) * normalize b1 i) = 0 <;> simp [h]

private lemma span_trans {a b c e v : Fin d → ℝ}
    (ha : VecInSpan c e a) (hb : VecInSpan c e b) (hv : VecInSpan a b v) :
    VecInSpan c e v := by
  rcases ha with ⟨a1, a2, rfl⟩
  rcases hb with ⟨b1, b2, rfl⟩
  rcases hv with ⟨x, y, rfl⟩
  refine ⟨x * a1 + y * b1, x * a2 + y * b2, ?_⟩
  ext i
  ring

private lemma span_src_normalize (v : Fin d → ℝ) : VecInSpan (normalize v) 0 v := by
  by_cases h : realDot v v = 0
  · refine ⟨0, 0, ?_⟩
    ext i
    have hv0 := realDot_self_eq_zero h
    simp [hv0]
  · refine ⟨Real.sqrt (realDot v v), 0, ?_⟩
    ext i
    have hs0 : Real.sqrt (realDot v v) ≠ 0 := by
      intro hz
      apply h
      have hs := Real.sq_sqrt (realDot_self_nonneg v)
      rw [hz, sq, mul_zero] at hs
      exact hs.symm
    rw [normalize, ite_eq_right h]
    simp only [Pi.zero_apply, mul_zero, add_zero]
    exact (mul_div_cancel₀ (v i) hs0).symm

private lemma span_add {b1 b2 v w : Fin d → ℝ}
    (hv : VecInSpan b1 b2 v) (hw : VecInSpan b1 b2 w) : VecInSpan b1 b2 (v + w) := by
  rcases hv with ⟨x, y, rfl⟩
  rcases hw with ⟨x', y', rfl⟩
  refine ⟨x + x', y + y', ?_⟩
  ext i
  simp [Pi.add_apply]
  ring

private lemma span_frame (b1 b2 v : Fin d → ℝ) (hv : VecInSpan b1 b2 v) :
    VecInSpan (frame2 b1 b2).1 (frame2 b1 b2).2 v := by
  unfold frame2
  set e1 := normalize b1
  set v2 := fun i => b2 i - realDot b2 e1 * e1 i
  set e2 := normalize v2
  have hb1 : VecInSpan e1 e2 b1 := by
    rcases span_src_normalize b1 with ⟨c, _, hb⟩
    refine ⟨c, 0, ?_⟩
    simpa using hb
  have hv2 : VecInSpan e1 e2 v2 := by
    rcases span_src_normalize v2 with ⟨c, _, hb⟩
    refine ⟨0, c, ?_⟩
    simpa using hb
  have he1s : VecInSpan e1 e2 (fun i => realDot b2 e1 * e1 i) := by
    refine ⟨realDot b2 e1, 0, ?_⟩
    ext i
    simp
  have hb2 : VecInSpan e1 e2 b2 := by
    have hadd := span_add hv2 he1s
    have heq : v2 + (fun i => realDot b2 e1 * e1 i) = b2 := by
      ext i
      simp [v2, Pi.add_apply]
    rw [← heq]
    exact hadd
  exact span_trans hb1 hb2 hv

end Geometry

/-! ## Six-fold symmetrisation of a sum over closed triads -/

section Permute

variable {X : Type*} [DecidableEq X]

/-- Exchange the first two modes of a triad: `(p, q, r) ↦ (q, p, r)`. -/
private def swapT : X × X × X ≃ X × X × X where
  toFun t := (t.2.1, t.1, t.2.2)
  invFun t := (t.2.1, t.1, t.2.2)
  left_inv t := rfl
  right_inv t := rfl

/-- Cycle the modes of a triad: `(p, q, r) ↦ (r, p, q)`. -/
private def cycT : X × X × X ≃ X × X × X where
  toFun t := (t.2.2, t.1, t.2.1)
  invFun t := (t.2.1, t.2.2, t.1)
  left_inv t := rfl
  right_inv t := rfl

@[simp] private lemma swapT_apply (t : X × X × X) : swapT t = (t.2.1, t.1, t.2.2) := rfl

@[simp] private lemma cycT_apply (t : X × X × X) : cycT t = (t.2.2, t.1, t.2.1) := rfl

/-- Re-indexing a sum over closed triads by a permutation of the modes. -/
private lemma sum_closedTriads_comp {d : ℕ} (T : TruncD d) (G : T.K × T.K × T.K → ℂ)
    (E : T.K × T.K × T.K ≃ T.K × T.K × T.K)
    (hE : ∀ t, (E t).1.1 + (E t).2.1.1 + (E t).2.2.1 = t.1.1 + t.2.1.1 + t.2.2.1) :
    ∑ t ∈ closedTriads T, G t = ∑ t ∈ closedTriads T, G (E t) := by
  unfold closedTriads
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp E
      (fun t : T.K × T.K × T.K => if t.1.1 + t.2.1.1 + t.2.2.1 = 0 then G t else 0)]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : t.1.1 + t.2.1.1 + t.2.2.1 = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [hE t]; exact h)]
  · rw [ite_eq_right h, ite_eq_right (by rw [hE t]; exact h)]

/-- The sum of a function over the six permutations of a triple. -/
private def sixSum (G : X × X × X → ℂ) (t : X × X × X) : ℂ :=
  G t + G (cycT t) + G (cycT (cycT t)) + G (swapT t) + G (swapT (cycT t)) + G (swapT (cycT (cycT t)))

/-- If a function on triples vanishes after summing over the six permutations of each closed
triad, then its sum over the closed triads vanishes: the sum is invariant under re-indexing by
each permutation, so six times it equals the symmetrised sum. -/
private lemma sum_eq_zero_of_six {d : ℕ} (T : TruncD d) (G : T.K × T.K × T.K → ℂ)
    (h : ∀ t ∈ closedTriads T, sixSum G t = 0) :
    ∑ t ∈ closedTriads T, G t = 0 := by
  have hperm : ∀ E : T.K × T.K × T.K ≃ T.K × T.K × T.K,
      (∀ t, (E t).1.1 + (E t).2.1.1 + (E t).2.2.1 = t.1.1 + t.2.1.1 + t.2.2.1) →
      ∑ t ∈ closedTriads T, G t = ∑ t ∈ closedTriads T, G (E t) := sum_closedTriads_comp T G
  have e1 : (∑ t ∈ closedTriads T, G t) = ∑ t ∈ closedTriads T, G (cycT t) :=
    hperm cycT (by intro t; simp only [cycT_apply]; ac_rfl)
  have e2 : (∑ t ∈ closedTriads T, G t) = ∑ t ∈ closedTriads T, G (cycT (cycT t)) :=
    hperm (cycT.trans cycT) (by
      intro t; simp only [Equiv.trans_apply, cycT_apply]; ac_rfl)
  have e3 : (∑ t ∈ closedTriads T, G t) = ∑ t ∈ closedTriads T, G (swapT t) :=
    hperm swapT (by intro t; simp only [swapT_apply]; ac_rfl)
  have e4 : (∑ t ∈ closedTriads T, G t) = ∑ t ∈ closedTriads T, G (swapT (cycT t)) := by
    simpa only [Equiv.trans_apply] using
      hperm (cycT.trans swapT) (by
        intro t; simp only [Equiv.trans_apply, swapT_apply, cycT_apply]; ac_rfl)
  have e5 : (∑ t ∈ closedTriads T, G t) = ∑ t ∈ closedTriads T, G (swapT (cycT (cycT t))) := by
    simpa only [Equiv.trans_apply] using
      hperm ((cycT.trans cycT).trans swapT) (by
        intro t; simp only [Equiv.trans_apply, swapT_apply, cycT_apply]; ac_rfl)
  have key : ((6 : ℂ)) * ∑ t ∈ closedTriads T, G t = ∑ t ∈ closedTriads T, sixSum G t := by
    simp only [sixSum, Finset.sum_add_distrib]
    rw [← e1, ← e2, ← e3, ← e4, ← e5]
    ring
  rw [Finset.sum_eq_zero h] at key
  exact (mul_eq_zero.mp key).resolve_left (by norm_num)

end Permute

/-! ## Coordinates in a unit orthonormal frame -/

section Frame

variable {d : ℕ} {e1 e2 : Fin d → ℝ}

/-- Decomposition of a vector of the span of an orthogonal frame whose vectors are zero or
unit vectors. -/
private lemma recompose_ortho {e1 e2 v : Fin d → ℝ}
    (h1 : realDot e1 e1 = 0 ∨ realDot e1 e1 = 1)
    (h2 : realDot e2 e2 = 0 ∨ realDot e2 e2 = 1)
    (ho : realDot e1 e2 = 0) (hv : VecInSpan e1 e2 v) :
    v = fun i => realDot v e1 * e1 i + realDot v e2 * e2 i := by
  rcases hv with ⟨x, y, rfl⟩
  have hx : realDot (fun i => x * e1 i + y * e2 i) e1 = x * realDot e1 e1 := by
    have hsplit : realDot (fun i => x * e1 i + y * e2 i) e1 =
        realDot (fun i => x * e1 i) e1 + realDot (fun i => y * e2 i) e1 := by
      unfold realDot
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsplit, realDot_smul_left, realDot_smul_left, realDot_comm e2 e1, ho, mul_zero, add_zero]
  have hy : realDot (fun i => x * e1 i + y * e2 i) e2 = y * realDot e2 e2 := by
    have hsplit : realDot (fun i => x * e1 i + y * e2 i) e2 =
        realDot (fun i => x * e1 i) e2 + realDot (fun i => y * e2 i) e2 := by
      unfold realDot
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsplit, realDot_smul_left, realDot_smul_left, ho, mul_zero, zero_add]
  ext i
  rw [hx, hy]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [realDot_self_eq_zero h1, realDot_self_eq_zero h2]
    simp [realDot]
  · rw [realDot_self_eq_zero h1, h2]
    simp [realDot]
  · rw [realDot_self_eq_zero h2, h1]
    simp [realDot]
  · rw [h1, h2]
    ring

/-- Decomposition of a vector of the span in a unit orthonormal frame. -/
private lemma recompose_unit (h11 : realDot e1 e1 = 1) (h22 : realDot e2 e2 = 1)
    (h12 : realDot e1 e2 = 0) {v : Fin d → ℝ} (hv : VecInSpan e1 e2 v) :
    v = fun i => realDot v e1 * e1 i + realDot v e2 * e2 i :=
  recompose_ortho (Or.inr h11) (Or.inr h22) h12 hv

/-- A real vector lies on the line through `b`. -/
private def MemLine (b v : Fin d → ℝ) : Prop := ∃ x : ℝ, v = x • b

private lemma memLine_of_span₂ {e1 e2 v : Fin d → ℝ} (he0 : e1 = 0) (hv : VecInSpan e1 e2 v) :
    MemLine e2 v := by
  obtain ⟨x, y, rfl⟩ := hv
  exact ⟨y, by ext i; simp [he0]⟩

private lemma memLine_of_span₁ {e1 e2 v : Fin d → ℝ} (he0 : e2 = 0) (hv : VecInSpan e1 e2 v) :
    MemLine e1 v := by
  obtain ⟨x, y, rfl⟩ := hv
  exact ⟨x, by ext i; simp [he0]⟩

private lemma realDot_combo_left (x y : ℝ) (f g w : Fin d → ℝ) :
    realDot (fun i => x * f i + y * g i) w = x * realDot f w + y * realDot g w := by
  have h : (fun i => x * f i + y * g i) = (fun i => x * f i) + (fun i => y * g i) := rfl
  rw [h, realDot_add_left, realDot_smul_left, realDot_smul_left]

private lemma realDot_combo_right (x y : ℝ) (f g w : Fin d → ℝ) :
    realDot w (fun i => x * f i + y * g i) = x * realDot w f + y * realDot w g := by
  rw [realDot_comm, realDot_combo_left, realDot_comm f w, realDot_comm g w]

private lemma realDot_combo (f g : Fin d → ℝ) (h11 : realDot f f = 1) (hgg : realDot g g = 1)
    (hfg : realDot f g = 0) (x y x' y' : ℝ) :
    realDot (fun i => x * f i + y * g i) (fun i => x' * f i + y' * g i) = x * x' + y * y' := by
  rw [realDot_combo_left, realDot_combo_right, realDot_combo_right, realDot_comm g f, h11, hgg,
    hfg]
  ring

/-- The in-plane normal of `k`: `n(k) = (k · e₂) e₁ − (k · e₁) e₂`. -/
private def normalVec (k e1 e2 : Fin d → ℝ) : Fin d → ℝ :=
  fun i => realDot k e2 * e1 i - realDot k e1 * e2 i

private lemma normalVec_eq (k : Fin d → ℝ) :
    normalVec k e1 e2 = fun i => realDot k e2 * e1 i + (-(realDot k e1)) * e2 i := by
  ext i
  simp only [normalVec]
  ring

private lemma dot_normal (k x : Fin d → ℝ) :
    realDot x (normalVec k e1 e2) = realDot k e2 * realDot x e1 - realDot k e1 * realDot x e2 := by
  rw [realDot_comm, normalVec_eq, realDot_combo_left, realDot_comm e1 x, realDot_comm e2 x]
  ring

private lemma normal_dot_normal (h11 : realDot e1 e1 = 1) (h22 : realDot e2 e2 = 1)
    (h12 : realDot e1 e2 = 0) (a b : Fin d → ℝ) :
    realDot (normalVec a e1 e2) (normalVec b e1 e2) =
      realDot a e1 * realDot b e1 + realDot a e2 * realDot b e2 := by
  rw [normalVec_eq, normalVec_eq, realDot_combo e1 e2 h11 h22 h12]
  ring

private lemma dot_self (h11 : realDot e1 e1 = 1) (h22 : realDot e2 e2 = 1)
    (h12 : realDot e1 e2 = 0) {c : Fin d → ℝ} (hc : VecInSpan e1 e2 c) :
    realDot c c = (realDot c e1) ^ 2 + (realDot c e2) ^ 2 := by
  have h1 := realDot_combo_left (realDot c e1) (realDot c e2) e1 e2 c
  rw [← recompose_unit h11 h22 h12 hc, realDot_comm e1 c, realDot_comm e2 c] at h1
  rw [h1]
  ring

/-- Decomposition of a vector of the plane into its normal and parallel parts relative to a
vector `k` of the plane. -/
private lemma smul_eq_normal_add_parallel (h11 : realDot e1 e1 = 1) (h22 : realDot e2 e2 = 1)
    (h12 : realDot e1 e2 = 0) {k x : Fin d → ℝ} (hk : VecInSpan e1 e2 k)
    (hx : VecInSpan e1 e2 x) :
    (realDot k k) • x = (realDot (normalVec k e1 e2) x) • normalVec k e1 e2 + (realDot k x) • k := by
  obtain ⟨k1, k2, hk'⟩ : ∃ k1 k2, k = fun i => k1 * e1 i + k2 * e2 i :=
    ⟨_, _, recompose_unit h11 h22 h12 hk⟩
  obtain ⟨x1, x2, hx'⟩ : ∃ x1 x2, x = fun i => x1 * e1 i + x2 * e2 i :=
    ⟨_, _, recompose_unit h11 h22 h12 hx⟩
  subst hk'
  subst hx'
  rw [normalVec_eq]
  simp only [realDot_combo e1 e2 h11 h22 h12, realDot_combo_left, h11, h22, h12,
    realDot_comm e2 e1, mul_one, mul_zero, add_zero]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The six-permutation identity of the plane: for `a + b + c = 0` in the plane, with `n` the
in-plane normal, the sum over the permutations of `(p, q, r) ↦ (q · n p)(n q · n r)(r · r)` is
zero. -/
private lemma six_normal_zero (h11 : realDot e1 e1 = 1) (h22 : realDot e2 e2 = 1)
    (h12 : realDot e1 e2 = 0) {a b c : Fin d → ℝ} (ha : VecInSpan e1 e2 a)
    (hb : VecInSpan e1 e2 b) (hc : VecInSpan e1 e2 c) (hsum : a + b + c = 0) :
    realDot b (normalVec a e1 e2) * realDot (normalVec b e1 e2) (normalVec c e1 e2) *
        realDot c c +
      realDot a (normalVec c e1 e2) * realDot (normalVec a e1 e2) (normalVec b e1 e2) *
        realDot b b +
      realDot c (normalVec b e1 e2) * realDot (normalVec c e1 e2) (normalVec a e1 e2) *
        realDot a a +
      realDot a (normalVec b e1 e2) * realDot (normalVec a e1 e2) (normalVec c e1 e2) *
        realDot c c +
      realDot c (normalVec a e1 e2) * realDot (normalVec c e1 e2) (normalVec b e1 e2) *
        realDot b b +
      realDot b (normalVec c e1 e2) * realDot (normalVec b e1 e2) (normalVec a e1 e2) *
        realDot a a = 0 := by
  have hz : ∀ w : Fin d → ℝ, realDot a w + realDot b w + realDot c w = 0 := by
    intro w
    have h := congrArg (fun x : Fin d → ℝ => realDot x w) hsum
    rw [realDot_add_left, realDot_add_left, realDot_zero_left] at h
    linarith
  have hc1 : realDot c e1 = -realDot a e1 - realDot b e1 := by linarith [hz e1]
  have hc2 : realDot c e2 = -realDot a e2 - realDot b e2 := by linarith [hz e2]
  simp only [normal_dot_normal h11 h22 h12 b c, normal_dot_normal h11 h22 h12 c b,
    normal_dot_normal h11 h22 h12 a c, normal_dot_normal h11 h22 h12 a b,
    normal_dot_normal h11 h22 h12 b a, normal_dot_normal h11 h22 h12 c a,
    dot_self h11 h22 h12 ha, dot_self h11 h22 h12 hb, dot_self h11 h22 h12 hc]
  simp only [dot_normal]
  rw [hc1, hc2]
  ring

end Frame

/-! ## Wavevectors as real vectors, and planar complex velocities -/

section Wave

variable {d : ℕ}

/-- A wavevector read as a real vector on the record domain. -/
private def ofW (k : WaveVecD d) : Fin d → ℝ := fun i => (k i : ℝ)

private lemma ofW_eq_zero_iff (k : WaveVecD d) : ofW k = 0 ↔ k = 0 := by
  constructor
  · intro h
    ext i
    have h' := congrFun h i
    simp only [ofW, Pi.zero_apply] at h'
    exact Int.cast_eq_zero.mp h'
  · rintro rfl
    ext i
    simp [ofW]

private lemma vec_re_im (v : VecD d) : v = ofR (reVec v) + Complex.I • ofR (imVec v) := by
  ext i
  simp only [ofR, reVec, imVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Complex.ext ?_ ?_
  · simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  · simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]

private lemma ofR_smul (c : ℝ) (x : Fin d → ℝ) : ofR (c • x) = (c : ℂ) • ofR x := by
  ext i
  simp [ofR]

@[simp] private lemma ofR_zero : ofR (0 : Fin d → ℝ) = 0 := by
  ext i
  rfl

private lemma kDot_ofR (k : WaveVecD d) (n : Fin d → ℝ) :
    kDot k (ofR n) = ((realDot (ofW k) n : ℝ) : ℂ) := by
  unfold kDot ofR realDot ofW
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact_mod_cast rfl

private lemma cDot_ofR (m n : Fin d → ℝ) : cDot (ofR m) (ofR n) = ((realDot m n : ℝ) : ℂ) := by
  unfold cDot ofR realDot
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact_mod_cast rfl

private lemma kDot_eq_re_im (k : WaveVecD d) (v : VecD d) :
    kDot k v = ((realDot (ofW k) (reVec v) : ℝ) : ℂ) +
      Complex.I * ((realDot (ofW k) (imVec v) : ℝ) : ℂ) := by
  conv_lhs => rw [vec_re_im v]
  rw [kDot_add_right, kDot_smul, kDot_ofR, kDot_ofR]

private lemma waveNormSq_eq_realDot (k : WaveVecD d) :
    ((waveNormSq k : ℤ) : ℝ) = realDot (ofW k) (ofW k) := by
  unfold waveNormSq realDot ofW
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => Int.cast_mul _ _

private lemma waveNormSq_coe (k : WaveVecD d) :
    ((waveNormSq k : ℤ) : ℂ) = ((realDot (ofW k) (ofW k) : ℝ) : ℂ) := by
  exact_mod_cast waveNormSq_eq_realDot k

/-- A complex vector of the plane, transverse to a nonzero vector `k` of the plane, is a complex
multiple of the in-plane normal of `k`. -/
private lemma exists_smul_normal {e1 e2 : Fin d → ℝ} (h11 : realDot e1 e1 = 1)
    (h22 : realDot e2 e2 = 1) (h12 : realDot e1 e2 = 0) {k : Fin d → ℝ} (hk0 : k ≠ 0)
    (hkP : VecInSpan e1 e2 k) {v : VecD d} (hr : VecInSpan e1 e2 (reVec v))
    (hi : VecInSpan e1 e2 (imVec v))
    (hdiv : ((realDot k (reVec v) : ℝ) : ℂ) + Complex.I * ((realDot k (imVec v) : ℝ) : ℂ) = 0) :
    ∃ lam : ℂ, v = lam • ofR (normalVec k e1 e2) := by
  have hN : realDot k k ≠ 0 := fun h => hk0 (realDot_self_eq_zero h)
  have hkr : realDot k (reVec v) = 0 := by
    have h := (Complex.ext_iff.mp hdiv).1
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_self, add_zero] at h
    linarith
  have hki : realDot k (imVec v) = 0 := by
    have h := (Complex.ext_iff.mp hdiv).2
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, mul_zero, add_zero, one_mul] at h
    linarith
  have hxr := smul_eq_normal_add_parallel h11 h22 h12 hkP hr
  have hxi := smul_eq_normal_add_parallel h11 h22 h12 hkP hi
  rw [hkr, zero_smul, add_zero] at hxr
  rw [hki, zero_smul, add_zero] at hxi
  have hxr' : reVec v =
      ((realDot k k)⁻¹ * realDot (normalVec k e1 e2) (reVec v)) • normalVec k e1 e2 := by
    have h := congrArg (fun w : Fin d → ℝ => (realDot k k)⁻¹ • w) hxr
    rw [smul_smul, inv_mul_cancel₀ hN, one_smul, smul_smul] at h
    exact h
  have hxi' : imVec v =
      ((realDot k k)⁻¹ * realDot (normalVec k e1 e2) (imVec v)) • normalVec k e1 e2 := by
    have h := congrArg (fun w : Fin d → ℝ => (realDot k k)⁻¹ • w) hxi
    rw [smul_smul, inv_mul_cancel₀ hN, one_smul, smul_smul] at h
    exact h
  refine ⟨(((realDot k k)⁻¹ * realDot (normalVec k e1 e2) (reVec v) : ℝ) : ℂ) +
    Complex.I * (((realDot k k)⁻¹ * realDot (normalVec k e1 e2) (imVec v) : ℝ) : ℂ), ?_⟩
  rw [add_smul, ← smul_smul, ← ofR_smul, ← ofR_smul, ← hxr', ← hxi']
  conv_lhs => rw [vec_re_im v]

end Wave

/-! ## The contribution of one closed triad -/

section Triad

variable {d : ℕ}

/-- Contribution of the closed triad `(a, b, c)` to the trilinear form with the
negative-Laplacian mode as third argument. -/
private def triadTerm (T : TruncD d) (u : ModeField T) (a b c : T.K) : ℂ :=
  Complex.I * kDot b.1 (u a) * cDot (u b) (negLaplacianMode T u c)

private lemma triadTerm_zero_second (T : TruncD d) (u : ModeField T) (a b c : T.K)
    (h : b.1 = 0) : triadTerm T u a b c = 0 := by
  unfold triadTerm
  rw [h]
  simp [kDot]

private lemma triadTerm_zero_third (T : TruncD d) (u : ModeField T) (a b c : T.K)
    (h : c.1 = 0) : triadTerm T u a b c = 0 := by
  unfold triadTerm
  simp [negLaplacianMode, h, waveNormSq, cDot]

private lemma triadTerm_incomp_second (T : TruncD d) {u : ModeField T} (huI : IsIncomp T u)
    (a b c : T.K) (h : b.1 = -a.1) : triadTerm T u a b c = 0 := by
  unfold triadTerm
  rw [h, kDot_neg, huI a]
  simp

/-- In a triad with `c = -b`, exchanging the second and third mode changes the sign. -/
private lemma triadTerm_swap23 (T : TruncD d) (u : ModeField T) (a b c : T.K)
    (h : c.1 = -b.1) : triadTerm T u a b c + triadTerm T u a c b = 0 := by
  unfold triadTerm
  rw [negLaplacianMode, negLaplacianMode, h, waveNormSq_neg, kDot_neg, cDot_smul_right,
    cDot_smul_right, cDot_comm (u c) (u b)]
  ring

/-- Value of one triad when every velocity is a complex multiple of the in-plane normal of its
wavevector. -/
private lemma triadTerm_eq_of_smul {T : TruncD d} {u : ModeField T} {e1 e2 : Fin d → ℝ}
    {a b c : T.K} {la lb lc : ℂ}
    (ha : u a = la • ofR (normalVec (ofW a.1) e1 e2))
    (hb : u b = lb • ofR (normalVec (ofW b.1) e1 e2))
    (hc : u c = lc • ofR (normalVec (ofW c.1) e1 e2)) :
    triadTerm T u a b c =
      Complex.I * (la * lb * lc *
        ((realDot (ofW b.1) (normalVec (ofW a.1) e1 e2) *
          realDot (normalVec (ofW b.1) e1 e2) (normalVec (ofW c.1) e1 e2) *
          realDot (ofW c.1) (ofW c.1) : ℝ))) := by
  unfold triadTerm
  simp only [negLaplacianMode, ha, hb, hc, kDot_smul, kDot_ofR, cDot_smul_left, cDot_smul_right,
    cDot_ofR, waveNormSq_coe]
  push_cast
  ring

end Triad

/-! ## Planarity with respect to a frame, and the degenerate plane -/

section Main

variable {d : ℕ}

/-- A field carried by a single line of the record domain has no vortex stretching: a
divergence-free velocity on that line is zero at every nonzero wavevector, and a triad of zero
wavevectors carries the factor `|r|² = 0`. -/
private lemma triForm_eq_zero_of_collinear (T : TruncD d) {u : ModeField T} (huI : IsIncomp T u)
    (b : Fin d → ℝ)
    (h : ∀ k : T.K, MemLine b (ofW k.1) ∧ MemLine b (reVec (u k)) ∧ MemLine b (imVec (u k))) :
    triForm T u u (negLaplacianMode T u) = 0 := by
  have hmode : ∀ k : T.K, k.1 ≠ 0 → u k = 0 := by
    intro k hk0
    obtain ⟨α, hα⟩ := (h k).1
    obtain ⟨β, hβ⟩ := (h k).2.1
    obtain ⟨γ, hγ⟩ := (h k).2.2
    have hα' : ofW k.1 = fun i => α * b i := by rw [hα]; rfl
    have hβ' : reVec (u k) = fun i => β * b i := by rw [hβ]; rfl
    have hγ' : imVec (u k) = fun i => γ * b i := by rw [hγ]; rfl
    have hα0 : α ≠ 0 := by
      intro h0
      apply hk0
      ext i
      have h1 := congrFun hα' i
      rw [h0, zero_mul] at h1
      have hi : ((k.1 i : ℤ) : ℝ) = 0 := h1
      have h2 := Int.cast_eq_zero.mp hi
      simp [h2]
    have hdiv := huI k
    rw [kDot_eq_re_im, hα', hβ', hγ', realDot_smul_left, realDot_smul_right, realDot_smul_left,
      realDot_smul_right] at hdiv
    by_cases hbb : realDot b b = 0
    · have hb0 : b = 0 := realDot_self_eq_zero hbb
      rw [hb0, smul_zero] at hβ hγ
      rw [vec_re_im (u k), hβ, hγ]
      simp
    · have hr := congrArg Complex.re hdiv
      have him := congrArg Complex.im hdiv
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
        zero_mul, mul_zero, sub_zero, sub_self, add_zero, one_mul, zero_add] at hr him
      have hr' := RCLike.ofReal_eq_zero.mp hr
      have him' := RCLike.ofReal_eq_zero.mp him
      have hβ0 : β = 0 := by
        rcases mul_eq_zero.mp hr' with h | h
        · exact absurd h hα0
        · rcases mul_eq_zero.mp h with h | h
          · exact h
          · exact absurd h hbb
      have hγ0 : γ = 0 := by
        rcases mul_eq_zero.mp him' with h | h
        · exact absurd h hα0
        · rcases mul_eq_zero.mp h with h | h
          · exact h
          · exact absurd h hbb
      rw [hβ0, zero_smul] at hβ
      rw [hγ0, zero_smul] at hγ
      rw [vec_re_im (u k), hβ, hγ]
      simp
  rw [triForm_eq_triad_sum]
  refine Finset.sum_eq_zero fun t ht => ?_
  rcases t with ⟨p, q, r⟩
  dsimp only
  simp only [negLaplacianMode, TruncD.neg_val, waveNormSq_neg]
  by_cases hp : p.1 = 0
  · by_cases hq : q.1 = 0
    · by_cases hr : r.1 = 0
      · rw [hr]
        simp [waveNormSq, vecConj, cDot]
      · rw [hmode (T.neg r) (by rw [TruncD.neg_val]; exact neg_ne_zero.mpr hr)]
        simp [vecConj, cDot]
    · rw [hmode q hq]
      simp [leray_zero, cDot_zero_right]
  · rw [hmode p hp]
    simp [kDot_zero_right]

/-- The trilinear form vanishes for a planar real divergence-free field written in a unit
orthonormal frame of its plane. -/
private lemma triForm_eq_zero_of_frame (T : TruncD d) {u : ModeField T} (huI : IsIncomp T u)
    (huR : IsReal T u) {e1 e2 : Fin d → ℝ} (h11 : realDot e1 e1 = 1) (h22 : realDot e2 e2 = 1)
    (h12 : realDot e1 e2 = 0)
    (h : ∀ k : T.K, VecInSpan e1 e2 (ofW k.1) ∧ VecInSpan e1 e2 (reVec (u k)) ∧
      VecInSpan e1 e2 (imVec (u k))) :
    triForm T u u (negLaplacianMode T u) = 0 := by
  rw [triForm_eq_triad_sum_of_solenoidal_real T u u (negLaplacianMode_isIncomp T huI)
    (negLaplacianMode_isReal T huR)]
  refine sum_eq_zero_of_six T (fun t =>
    Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (negLaplacianMode T u t.2.2)) ?_
  intro t ht
  rcases t with ⟨p, q, r⟩
  have hcl : p.1 + q.1 + r.1 = 0 := by simpa [closedTriads] using ht
  simp only [sixSum, cycT_apply, swapT_apply]
  change triadTerm T u p q r + triadTerm T u r p q + triadTerm T u q r p +
    triadTerm T u q p r + triadTerm T u p r q + triadTerm T u r q p = 0
  by_cases h0 : p.1 = 0 ∨ q.1 = 0 ∨ r.1 = 0
  · rcases h0 with hp | hq | hr
    · have hqr : r.1 = -q.1 := by linear_combination hcl - hp
      rw [triadTerm_zero_second T u r p q hp, triadTerm_incomp_second T huI q r p hqr,
        triadTerm_zero_second T u q p r hp, triadTerm_zero_third T u r q p hp]
      linear_combination triadTerm_swap23 T u p q r hqr
    · have hpr : p.1 = -r.1 := by linear_combination hcl - hq
      rw [triadTerm_zero_third T u r p q hq, triadTerm_zero_second T u p q r hq,
        triadTerm_zero_third T u p r q hq, triadTerm_zero_second T u r q p hq]
      linear_combination triadTerm_swap23 T u q r p hpr
    · have hpq : q.1 = -p.1 := by linear_combination hcl - hr
      rw [triadTerm_zero_third T u p q r hr, triadTerm_zero_second T u q r p hr,
        triadTerm_zero_third T u q p r hr, triadTerm_zero_second T u p r q hr]
      linear_combination triadTerm_swap23 T u r p q hpq
  · push Not at h0
    obtain ⟨lp, hlp⟩ := exists_smul_normal h11 h22 h12 (fun hz => h0.1 ((ofW_eq_zero_iff p.1).mp hz))
      (h p).1 (h p).2.1 (h p).2.2 (by rw [← kDot_eq_re_im]; exact huI p)
    obtain ⟨lq, hlq⟩ := exists_smul_normal h11 h22 h12 (fun hz => h0.2.1 ((ofW_eq_zero_iff q.1).mp hz))
      (h q).1 (h q).2.1 (h q).2.2 (by rw [← kDot_eq_re_im]; exact huI q)
    obtain ⟨lr, hlr⟩ := exists_smul_normal h11 h22 h12 (fun hz => h0.2.2 ((ofW_eq_zero_iff r.1).mp hz))
      (h r).1
      (h r).2.1 (h r).2.2 (by rw [← kDot_eq_re_im]; exact huI r)
    rw [triadTerm_eq_of_smul hlp hlq hlr, triadTerm_eq_of_smul hlr hlp hlq,
      triadTerm_eq_of_smul hlq hlr hlp, triadTerm_eq_of_smul hlq hlp hlr,
      triadTerm_eq_of_smul hlp hlr hlq, triadTerm_eq_of_smul hlr hlq hlp]
    have hsum : ofW p.1 + ofW q.1 + ofW r.1 = 0 := by
      funext i
      have hi := congrFun hcl i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      show ((p.1 i : ℤ) : ℝ) + ((q.1 i : ℤ) : ℝ) + ((r.1 i : ℤ) : ℝ) = 0
      exact_mod_cast hi
    have hE := six_normal_zero h11 h22 h12 (h p).1 (h q).1 (h r).1 hsum
    have hE' := congrArg (fun x : ℝ => (x : ℂ)) hE
    push_cast at hE' ⊢
    linear_combination Complex.I * lp * lq * lr * hE'

end Main

/-! ## The planar half -/

/-- **Planar half, trilinear form.** For a real, divergence-free planar field written on a
record domain of any dimension `d`, the trilinear form of that record domain paired with the
negative-Laplacian mode is zero: not only the real part that enters the enstrophy production,
but the entire sum over closed triads. -/
theorem triForm_eq_zero_of_isPlanar (T : TruncD d) {u : ModeField T} (huI : IsIncomp T u)
    (huR : IsReal T u) (hP : IsPlanar T u) :
    triForm T u u (negLaplacianMode T u) = 0 := by
  obtain ⟨b1, b2, hk, hr, hi⟩ := hP
  have hb1 := frame_norm1 b1 b2
  have hb2 := frame_norm2 b1 b2
  by_cases h1 : realDot (frame2 b1 b2).1 (frame2 b1 b2).1 = 0
  · have he0 : (frame2 b1 b2).1 = 0 := realDot_self_eq_zero h1
    exact triForm_eq_zero_of_collinear T huI (frame2 b1 b2).2 fun k =>
      ⟨memLine_of_span₂ he0 (span_frame b1 b2 _ (hk k)),
       memLine_of_span₂ he0 (span_frame b1 b2 _ (hr k)),
       memLine_of_span₂ he0 (span_frame b1 b2 _ (hi k))⟩
  · by_cases h2 : realDot (frame2 b1 b2).2 (frame2 b1 b2).2 = 0
    · have he0 : (frame2 b1 b2).2 = 0 := realDot_self_eq_zero h2
      exact triForm_eq_zero_of_collinear T huI (frame2 b1 b2).1 fun k =>
        ⟨memLine_of_span₁ he0 (span_frame b1 b2 _ (hk k)),
         memLine_of_span₁ he0 (span_frame b1 b2 _ (hr k)),
         memLine_of_span₁ he0 (span_frame b1 b2 _ (hi k))⟩
    · exact triForm_eq_zero_of_frame T huI huR (hb1.resolve_left h1) (hb2.resolve_left h2)
        (frame_ortho b1 b2) fun k =>
        ⟨span_frame b1 b2 _ (hk k), span_frame b1 b2 _ (hr k), span_frame b1 b2 _ (hi k)⟩

/-- Every real vector of the record domain supported on the first two coordinates lies in the
plane of the first two coordinate axes. -/
private lemma span_first_two (v : Fin d → ℝ) (hv : ∀ i : Fin d, 2 ≤ (i : ℕ) → v i = 0) :
    VecInSpan (fun i => if (i : ℕ) = 0 then (1 : ℝ) else 0)
      (fun i => if (i : ℕ) = 1 then (1 : ℝ) else 0) v := by
  by_cases hd : 1 < d
  · have hd0 : 0 < d := by omega
    refine ⟨v ⟨0, hd0⟩, v ⟨1, hd⟩, ?_⟩
    ext i
    by_cases h0 : (i : ℕ) = 0
    · have hi : i = ⟨0, hd0⟩ := Fin.ext h0
      subst hi
      simp
    · by_cases h1 : (i : ℕ) = 1
      · have hi : i = ⟨1, hd⟩ := Fin.ext h1
        subst hi
        simp
      · simp [hv i (by omega), h0, h1]
  · by_cases hd0 : 0 < d
    · have h1 : d = 1 := by omega
      subst h1
      refine ⟨v ⟨0, hd0⟩, 0, ?_⟩
      ext i
      have hi : i = ⟨0, hd0⟩ := Fin.ext (by omega)
      subst hi
      simp
    · have h0 : d = 0 := by omega
      subst h0
      exact ⟨0, 0, funext fun i => i.elim0⟩

/-- A field whose wavevectors and velocities vanish on every coordinate of the record domain
beyond the first two is planar. On a record domain of dimension `2` the hypothesis is vacuous,
so every field there is planar; the same holds on a record domain of dimension `0` or `1`. -/
theorem isPlanar_of_supported_on_first_two (T : TruncD d) (u : ModeField T)
    (h : ∀ k : T.K, ∀ i : Fin d, 2 ≤ (i : ℕ) → k.1 i = 0 ∧ u k i = 0) :
    IsPlanar T u := by
  refine ⟨fun i => if (i : ℕ) = 0 then (1 : ℝ) else 0, fun i => if (i : ℕ) = 1 then (1 : ℝ) else 0,
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · refine span_first_two _ fun i hi => ?_
    simp [(h k i hi).1]
  · refine span_first_two _ fun i hi => ?_
    simp [reVec, (h k i hi).2]
  · refine span_first_two _ fun i hi => ?_
    simp [imVec, (h k i hi).2]

/-- **Planar half of the dichotomy.** A field is written on a record domain of some dimension
`d`. If it is divergence-free (`IsIncomp`), real (`IsReal`), and its wavevectors and the real
and imaginary parts of its velocities lie in one common 2-plane of that record domain
(`IsPlanar`), then its vortex stretching is zero, and so is its inviscid enstrophy production.
The dimension is that of the record domain; the plane may be any 2-plane of it, and it may be
degenerate (a line or a point). -/
theorem stretching_zero_of_isPlanar (T : TruncD d) {u : ModeField T} (huI : IsIncomp T u)
    (huR : IsReal T u) (hP : IsPlanar T u) :
    vortexStretching T u = 0 ∧ enstrophyProduction T u = 0 := by
  have h : enstrophyProduction T u = 0 := by
    unfold enstrophyProduction
    rw [triForm_eq_zero_of_isPlanar T huI huR hP]
    simp
  exact ⟨h, h⟩

/-- **Record domain of dimension 2.** Every real, divergence-free field written on a record
domain of dimension `2` has zero vortex stretching and zero inviscid enstrophy production:
every field there is planar. -/
theorem stretching_zero_of_dim_two (T : TruncD 2) {u : ModeField T} (huI : IsIncomp T u)
    (huR : IsReal T u) :
    vortexStretching T u = 0 ∧ enstrophyProduction T u = 0 :=
  stretching_zero_of_isPlanar T huI huR (isPlanar_of_supported_on_first_two T u fun k i hi => by
    have hlt := i.isLt
    omega)

/-- **A plane embedded in a record domain of any dimension.** A real, divergence-free field
whose wavevectors and velocities vanish on every coordinate of the record domain beyond the
first two has zero vortex stretching and zero inviscid enstrophy production, whatever the
dimension `d` of the record domain. -/
theorem stretching_zero_of_plane_embedded (T : TruncD d) {u : ModeField T} (huI : IsIncomp T u)
    (huR : IsReal T u)
    (h : ∀ k : T.K, ∀ i : Fin d, 2 ≤ (i : ℕ) → k.1 i = 0 ∧ u k i = 0) :
    vortexStretching T u = 0 ∧ enstrophyProduction T u = 0 :=
  stretching_zero_of_isPlanar T huI huR (isPlanar_of_supported_on_first_two T u h)

/-- **Record domain of dimension 0 or 1.** Every real, divergence-free field written on a
record domain of dimension at most `1` has zero vortex stretching and zero inviscid enstrophy
production. -/
theorem stretching_zero_of_dim_le_one (hd : d ≤ 1) (T : TruncD d) {u : ModeField T}
    (huI : IsIncomp T u) (huR : IsReal T u) :
    vortexStretching T u = 0 ∧ enstrophyProduction T u = 0 :=
  stretching_zero_of_plane_embedded T huI huR fun k i hi => by
    have hlt := i.isLt
    omega

/-- **Dichotomy for vortex stretching, by the dimension of the record domain.**

`d` is the dimension of the record domain on which the fields are written, and the statement
is about fields written on that record domain only.

* On a record domain of any dimension, vortex stretching is identically zero for every real,
  divergence-free field whose wavevectors and velocities lie in one 2-plane of the record
  domain.
* On a record domain of dimension `2`, and likewise on one of dimension `0` or `1`, it is zero
  for every real, divergence-free field.
* On a record domain of every dimension `d ≥ 3` it is not identically zero: some real,
  divergence-free closed-triad field has vortex stretching `2`, and that field is not planar.

The two halves are about the same quantity, `RecordAnomalyD.vortexStretching` on a
`RecordAnomalyD.TruncD d`. -/
theorem stretching_dichotomy (d : ℕ) :
    ((∀ (T : TruncD d) (u : ModeField T), IsIncomp T u → IsReal T u → IsPlanar T u →
        vortexStretching T u = 0 ∧ enstrophyProduction T u = 0) ∧
     (d = 2 → ∀ (T : TruncD d) (u : ModeField T), IsIncomp T u → IsReal T u →
        vortexStretching T u = 0 ∧ enstrophyProduction T u = 0) ∧
     (d ≤ 1 → ∀ (T : TruncD d) (u : ModeField T), IsIncomp T u → IsReal T u →
        vortexStretching T u = 0 ∧ enstrophyProduction T u = 0)) ∧
    (3 ≤ d → ∃ (T : TruncD d) (u : ModeField T),
        IsIncomp T u ∧ IsReal T u ∧ ¬ IsPlanar T u ∧ vortexStretching T u = 2) := by
  refine ⟨⟨fun T u huI huR hP => stretching_zero_of_isPlanar T huI huR hP, fun hd => ?_,
    fun hd => ?_⟩, fun hd => ?_⟩
  · subst hd
    exact fun T u huI huR => stretching_zero_of_dim_two T huI huR
  · intro T u huI huR
    exact stretching_zero_of_dim_le_one hd T huI huR
  · obtain ⟨T, u, hI, hR, _, hE, hV, _⟩ :=
      RecordAnomalyD.stretching_positive_of_three_le d hd
    refine ⟨T, u, hI, hR, fun hP => ?_, hV⟩
    have hz := (stretching_zero_of_isPlanar T hI hR hP).1
    linarith

end

end Unification.PlanarNoStretching

#print axioms Unification.PlanarNoStretching.triForm_eq_zero_of_isPlanar
#print axioms Unification.PlanarNoStretching.stretching_zero_of_isPlanar
#print axioms Unification.PlanarNoStretching.stretching_zero_of_dim_two
#print axioms Unification.PlanarNoStretching.stretching_zero_of_plane_embedded
#print axioms Unification.PlanarNoStretching.stretching_zero_of_dim_le_one
#print axioms Unification.PlanarNoStretching.stretching_dichotomy
