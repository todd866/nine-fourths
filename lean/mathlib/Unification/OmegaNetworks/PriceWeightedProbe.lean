-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceMenus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

section
/-!
# Interpolation at auxiliary marks

Clearing common denominators converts vanishing at the auxiliary marks to
a polynomial identity. Evaluating it at a pole of maximal order isolates
one coefficient. This argument works in every characteristic.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

open Finset Polynomial

variable {F A B : Type*} [Field F] [Fintype A]

theorem span_of_separates (v : B → A → F)
    (h : ∀ c : A → F, (∀ b, ∑ i, c i * v b i = 0) → c = 0) :
    Submodule.span F (Set.range v) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨φ, hφ, hz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn)
    inferInstance
  let c i := φ (Pi.basisFun F A i)
  have he (x : A → F) : ∑ i, c i * x i = φ x := by
    conv_rhs => rw [← (Pi.basisFun F A).sum_repr x, map_sum]
    simp only [map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm, c]
  have hc : c = 0 := h c fun b => by
    rw [he, ← Submodule.mem_bot F, ← hz]
    exact ⟨v b, Submodule.subset_span ⟨b, rfl⟩, rfl⟩
  apply hφ
  apply LinearMap.ext
  intro x
  simp [← he, hc]

/-- The total pole order suffices, even if the bound varies by site. -/
theorem span_of_pole_orders [Fintype B] (a : A ↪ F × ℕ) (z : B ↪ F)
    (V : Finset F) (q : F → ℕ) (hV : ∀ i, (a i).1 ∈ V) (ha : ∀ i, (a i).2 < q (a i).1)
    (hz : ∀ j i, z j ≠ (a i).1) (hcard : (∑ x ∈ V, q x) ≤ Fintype.card B) :
    Submodule.span F (Set.range (fun j i => (z j - (a i).1)⁻¹ ^ ((a i).2 + 1))) = ⊤ := by
  classical
  apply span_of_separates
  intro c hc
  by_contra hne
  let s := univ.filter fun i => c i ≠ 0
  have hs : s.Nonempty := by
    contrapose! hne
    funext i
    have : i ∉ s := by rw [hne]; simp
    simpa [s] using this
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun t => (a t).2) hs
  let d := Function.update q (a i).1 ((a i).2 + 1)
  have hdi : d (a i).1 = (a i).2 + 1 := Function.update_self _ _ _
  have hdq (x : F) : d x ≤ q x := by
    by_cases h : x = (a i).1
    · subst x; rw [hdi]; exact ha i
    · simp [d, h]
  let m j := d (a j).1 - ((a j).2 + 1)
  have hm (j : A) (hj : j ∈ s) : (a j).2 + 1 + m j = d (a j).1 := by
    apply Nat.add_sub_of_le
    by_cases h : (a j).1 = (a i).1
    · rw [h, hdi]; exact Nat.succ_le_succ (hmax j hj)
    · rw [show d (a j).1 = q (a j).1 from Function.update_of_ne h _ _]; exact ha j
  let p (j : A) := C (c j) * (X - C (a j).1) ^ (m j) *
    ∏ x ∈ V.erase (a j).1, (X - C x) ^ d x
  let P := ∑ j ∈ s, p j
  have hdeg (x : F) (k : ℕ) : ((X - C x) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, natDegree_X_sub_C, mul_one]
  have hpdeg (j : A) (hj : j ∈ s) : (p j).natDegree < ∑ x ∈ V, q x := calc
    _ ≤ m j + ∑ x ∈ V.erase (a j).1, d x := by
      apply natDegree_mul_le.trans
      apply Nat.add_le_add
      · exact (natDegree_C_mul_le _ _).trans_eq (hdeg _ _)
      · refine (natDegree_prod_le _ _).trans_eq ?_
        simp only [hdeg]
    _ < ∑ x ∈ V, d x := by
      rw [← add_sum_erase V d (hV j)]
      have := hm j hj
      omega
    _ ≤ _ := sum_le_sum fun x _ => hdq x
  have hd : P.natDegree < ∑ x ∈ V, q x := by
    have hb : P.natDegree ≤ (∑ x ∈ V, q x) - 1 :=
      natDegree_sum_le_of_forall_le _ _ (fun j hj => Nat.le_sub_one_of_lt (hpdeg j hj))
    have := hpdeg i hi
    omega
  have ev (x : F) (j : A) :
      (p j).eval x = c j * (x - (a j).1) ^ (m j) *
        ∏ y ∈ V.erase (a j).1, (x - y) ^ d y := by
    simp [p, eval_prod]
  have he (b : B) : P.eval (z b) = 0 := by
    have hc' : ∑ j ∈ s, c j * (z b - (a j).1)⁻¹ ^ ((a j).2 + 1) = 0 := by
      rw [← hc b]
      apply sum_subset (subset_univ _)
      intro j _ hj
      have : c j = 0 := by simpa [s] using hj
      simp [this]
    rw [show P = ∑ j ∈ s, p j from rfl, eval_finsetSum]
    calc
      _ = (∑ j ∈ s, c j * (z b - (a j).1)⁻¹ ^ ((a j).2 + 1)) *
          ∏ x ∈ V, (z b - x) ^ d x := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j hj
        have hp : (z b - (a j).1) ^ d (a j).1 =
            (z b - (a j).1) ^ ((a j).2 + 1) * (z b - (a j).1) ^ (m j) := by
          rw [← pow_add, hm j hj]
        rw [ev, ← mul_prod_erase V (fun x => (z b - x) ^ d x) (hV j), hp, inv_pow]
        simp only [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ (sub_ne_zero.mpr (hz b j)))]
      _ = 0 := by rw [hc', zero_mul]
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P z.injective he (hd.trans_le hcard)
  have hv : P.eval (a i).1 = (p i).eval (a i).1 := by
    rw [show P = ∑ j ∈ s, p j from rfl, eval_finsetSum]
    apply sum_eq_single_of_mem i hi
    intro j hj hji
    rw [ev]
    by_cases h : (a j).1 = (a i).1
    · have hn : (a j).2 ≠ (a i).2 := fun he => hji (a.injective (Prod.ext h he))
      have hmj : m j ≠ 0 := by have := hm j hj; rw [h, hdi] at this; omega
      simp [h, hmj]
    · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h, hV i⟩) (by simp [hdi]), mul_zero]
  have hn : (p i).eval (a i).1 ≠ 0 := by
    rw [ev, show m i = 0 by simp [m, hdi], pow_zero, mul_one]
    refine mul_ne_zero (mem_filter.mp hi).2 (prod_ne_zero_iff.mpr ?_)
    intro x hx
    exact pow_ne_zero _ (sub_ne_zero.mpr (mem_erase.mp hx).1.symm)
  exact hn (by rw [← hv, hp, eval_zero])

end Unification.OmegaNetworks.Compression.Sphere
end

/-! # Preparing a coefficient tensor at one auxiliary site -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral.Tensor

variable {F A : Type} [Field F] [Fintype A] [DecidableEq A] [Nonempty A]

private theorem place_single (U : Tensor F A) (s : A ⊕ Unit) :
    place (fun _ => s) U ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_bound U
  have bound := place_mono (fun _ : A => s) (hn.trans (natCast_le (Nat.le_succ n)))
  have hs : Finset.univ.image (fun _ : A => s) = {s, s} := by
    ext t
    simp [eq_comm]
  rw [← shared_all F (n + 1), place_shared, hs, ← wire, wire_self F s (Nat.succ_pos n)] at bound
  exact bound

variable {g : Tensor F (A ⊕ Unit) →+* ℝ}

theorem preparation (hg : Monotone g) (U : Raw F A) :
    Real.log (g (pad Unit (ofRaw U))) ≤
      ∑ i, dist g (.inl i) (.inr ()) * Real.log (Fintype.card (U.leg i)) := by
  by_cases h : ofRaw U = 0
  · rw [h, (padding Unit).zero, map_zero, Real.log_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (dist_nonneg g hg _ _) (by positivity)
  let p : A → A ⊕ Unit := fun _ => .inr ()
  have h0 := hg (place_single (ofRaw U) (.inr ()))
  have hcost : Real.log (g (place p (ofRaw U))) ≤ 0 :=
    Real.log_nonpos (price_place_pos g hg p h).le (by simpa using h0)
  have hs := (abs_sub_le_iff.mp (price_transport g hg U h Sum.inl p)).1
  rw [place_inl] at hs
  exact (le_sub_iff_add_le.mpr (add_le_of_nonpos_right hcost)).trans hs

/-- Sending all legs of a common binary label costs at least one bit. -/
theorem preparation_lower (hg : Monotone g) {f : Tensor F A →+* ℝ}
    (he : ∀ T, g (pad Unit T) = f T) :
    1 ≤ ∑ i, dist g (.inl i) (.inr ()) := by
  have h := preparation hg (Raw.diag F A (Fin 2))
  rw [he, diag_fin, map_natCast] at h
  change Real.log (2 : ℕ) ≤ ∑ i, dist g (.inl i) (.inr ()) * Real.log (Fintype.card (Fin 2)) at h
  rw [Fintype.card_fin, ← Finset.sum_mul] at h
  exact (le_mul_iff_one_le_left (Real.log_pos (by norm_num))).mp h

end Unification.OmegaNetworks.Compression.Spectral.Tensor
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Sphere

variable (R : Type*) [CommRing R] {r : ℕ}

theorem fusion_reflect (a x b : List (Mode r)) :
    fusion R a x b =
      pairSum (pairing R) (marks .origin b ++ marks .dual x.reverse ++ marks .infinity a.reverse) := by
  let l := marks .origin a ++ marks .middle x ++ marks .infinity b.reverse
  have he : (l.map reflect).reverse =
      marks .origin b ++ marks .dual x.reverse ++ marks .infinity a.reverse := by
    simp [l, marks, List.map_map, Function.comp_def, reflect, Chart.reflect]
  rw [← he, pairSum_reverse (pairing_skew R), pairSum_map]
  simp only [pairing_reflect, neg_neg]
  rfl

private theorem transform (x p : List (Mode r)) :
    ∃ g : Wedge r →₀ R,
      (∀ y ∈ g.support, energy y.val ≤ energy p + energy x ∧
        y.val.length = p.length + x.length) ∧
      ∀ a b : List (Mark r),
        pairSum (pairing R) (a ++ marks .middle p ++ marks .dual x ++ b) =
          Finsupp.linearCombination R
            (fun y : Wedge r => pairSum (pairing R) (a ++ marks .middle y.val ++ b)) g := by
  refine substitute_modes (pairing_skew R) (pairing_self R)
    (fun i => (.dual, i)) (fun i => (.middle, i)) (fun i => 2 * i.2 + 1) ?_ x p
  intro z
  refine ⟨Finset.range (z.2 + 1), lower R z.2, fun f => (z.1, f), ?_, pairing_lower R z⟩
  simp only [Finset.mem_range]
  omega

/-- Matrix coefficient with a superposition of middle states. -/
def entry (a b : Wedge r) : (Wedge r →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (fun x => fusion R a.val x.val b.val)

/-- The same operator transposes every fusion matrix. Each output of a
basis input preserves exterior degree and weakly lowers energy. -/
theorem seam (r : ℕ) :
    ∃ S : (Wedge r →₀ R) →ₗ[R] (Wedge r →₀ R),
      (∀ x y : Wedge r, y ∈ (S (Finsupp.single x 1)).support →
        energy y.val ≤ energy x.val ∧ y.val.length = x.val.length) ∧
      ∀ a b : Wedge r, entry R a b = (entry R b a).comp S := by
  choose g hg he using fun x : Wedge r => transform R x.val.reverse []
  refine ⟨Finsupp.linearCombination R g, ?_, ?_⟩
  · intro x y hy
    simp only [Finsupp.linearCombination_single, one_smul] at hy
    simpa [energy] using hg x y hy
  · intro a b
    apply Finsupp.lhom_ext
    intro x t
    simp only [entry, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul]
    rw [fusion_reflect]
    simpa only [marks, List.map_nil, List.append_nil, fusion] using
      congrArg (t • ·) (he x (marks .origin b.val) (marks .infinity a.val.reverse))

end Unification.OmegaNetworks.Compression.Sphere
end

section
namespace Unification.OmegaNetworks.Compression.Sphere

/-- The empty wedge is the only state at zero energy. -/
def vac (r : ℕ) : Level r 0 := ⟨⟨[], by simp⟩, rfl⟩

theorem eq_vac {r : ℕ} (x : Level r 0) : x = vac r := by
  apply Subtype.ext
  apply Subtype.ext
  have h := x.2
  cases e : x.val.val with
  | nil => rfl
  | cons i s => simp [e, energy] at h

instance (r : ℕ) : Unique (Level r 0) where
  default := vac r
  uniq := eq_vac

end Unification.OmegaNetworks.Compression.Sphere
end

section
/-!
# Auxiliary marks of bounded weight

A probe is an even ordered subset of the auxiliary marks, with just the
lowest mode at each selected mark. Removing all probe-probe contractions
uses only shorter probe lists. Linear combinations then implement arbitrary
covectors. Coordinate covectors detect a longest nonzero word.
-/

namespace Unification.OmegaNetworks.Compression.Sphere

open Finset

abbrev Probe (n d : ℕ) :=
  {w : Wedge n // (∀ x ∈ w.val, x.2 = 0) ∧ w.val.length ≤ d ∧ w.val.length % 2 = 0}

variable {F A I : Type*} [Field F] {n d : ℕ}

def mark (a : A → F × ℕ) (i : A) : Site F 1 := ((a i).1, 0, (a i).2)

def probeEval (a : A → F × ℕ) (z : Fin n → F) (w : Probe n d) (xs : List A) : F :=
  pairSum fieldKernel (w.val.val.map (fun j => (z j.1, 0, j.2)) ++ xs.map (mark a))

private theorem ordered_mem (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (p : List (Fin n)) (hp : p.length ≤ d) :
    (fun i => pairSum fieldKernel (p.map (fun j => (z j, 0, 0)) ++ (xs i).map (mark a))) ∈ M := by
  classical
  by_cases ho : p.length % 2 = 0
  · let q := p.map (fun j => (j, 0))
    let g (j : Mode n) : Site F 1 := (z j.1, 0, j.2)
    obtain ⟨v, hv, h⟩ := normalize F q
    have ok (w : Wedge n) (hw : w ∈ v.support) :
        (fun i => pairSum fieldKernel (w.val.map g ++ (xs i).map (mark a))) ∈ M := by
      have hperm := hv w hw
      have hl : w.val.length = p.length := by rw [← hperm.length_eq]; simp [q]
      have hz (x) (hx : x ∈ w.val) : x.2 = 0 := by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mpr hx)
        rfl
      exact hM ⟨w, hz, hl.trans_le hp, by rw [hl, ho]⟩
    convert M.sum_mem (fun w hw => M.smul_mem (v w) (ok w hw)) using 1
    funext i
    simpa [q, g, Function.comp_def, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
      using h _ (alternates_map fieldKernel_skew fieldKernel_self g ((xs i).map (mark a)))
  · convert M.zero_mem using 1
    funext i
    apply pairSum_odd
    simp only [List.length_append, List.length_map]
    have := heven i
    omega

private abbrev Entry (A F : Type*) := (A → F) ⊕ A

private def test (a : A → F × ℕ) : Entry A F → Entry A F → F
  | .inl _, .inl _ => 0
  | .inl f, .inr j => -f j
  | .inr j, .inl f => f j
  | .inr i, .inr j => fieldKernel (mark a i) (mark a j)

private theorem test_skew (a : A → F × ℕ) (x y : Entry A F) :
    test a y x = - test a x y := by
  cases x <;> cases y <;> simp [test]
  exact fieldKernel_skew _ _

private def pole (a : A → F × ℕ) (z : F) (i : A) : F :=
  (z - (a i).1)⁻¹ ^ ((a i).2 + 1)

private theorem pole_eq (a : A → F × ℕ) (z : F) (i : A) :
    fieldKernel (mark a i) (z, 0, 0) = pole a z i := by
  simp [fieldKernel, coeff, mark, pole]

private theorem remove_pairs (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (p : List (Fin n)) (hp : p.length ≤ d) :
    (fun i => pairSum (test a)
      (p.map (fun j => .inl (pole a (z j))) ++ (xs i).map .inr)) ∈ M := by
  let f : Fin n ⊕ A → Site F 1 := Sum.elim (fun j => (z j, 0, 0)) (mark a)
  let g : Fin n ⊕ A → Entry A F := Sum.elim (fun j => .inl (pole a (z j))) .inr
  let k x y := fieldKernel (f x) (f y)
  let l x y := test a (g x) (g y) - k x y
  let X (i : I) : List (Fin n ⊕ A) := (xs i).map .inr
  let Y : List (Fin n ⊕ A) := p.map .inl
  have skip (i : I) (x y : Fin n ⊕ A) (hy : y ∈ X i) : l x y = 0 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hy
    cases x with
    | inl j =>
      change -pole a (z j) s - fieldKernel (z j, 0, 0) (mark a s) = 0
      rw [fieldKernel_skew, pole_eq, sub_self]
    | inr j => exact sub_self _
  have hv := partial_mem M l (fun i q => pairSum k (q ++ X i)) Y (by
    intro q hq
    obtain ⟨q, hqp, rfl⟩ := List.sublist_map_iff.mp hq
    have hw := ordered_mem a z xs M heven hM q (hqp.length_le.trans hp)
    convert hw using 1
    funext i
    unfold k
    rw [← pairSum_map fieldKernel f]
    simp [X, f, Function.comp_def])
  convert hv using 1
  funext i
  rw [← pairSum_add_append l k _ _ (skip i)]
  simp only [l, sub_add_cancel]
  rw [← pairSum_map (test a) g]
  simp [X, Y, g, Function.comp_def]

private theorem covectors_mem (a : A → F × ℕ) (z : Fin n → F) (xs : I → List A)
    (M : Submodule F (I → F)) (heven : ∀ i, (xs i).length % 2 = 0)
    (hM : ∀ w : Probe n d, (fun i => probeEval a z w (xs i)) ∈ M)
    (q : List (A → F)) (hc : ∀ f ∈ q, f ∈ Submodule.span F (Set.range (fun j => pole a (z j))))
    (p : List (Fin n)) (hp : p.length + q.length ≤ d) :
    (fun i => pairSum (test a) (p.map (fun j => .inl (pole a (z j))) ++ q.map .inl ++
      (xs i).map .inr)) ∈ M := by
  classical
  induction q generalizing p with
  | nil => simpa using remove_pairs a z xs M heven hM p hp
  | cons f q ih =>
    obtain ⟨hf, hq⟩ := List.forall_mem_cons.mp hc
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hf
    have he (s : Entry A F) :
        test a (.inl f) s = ∑ j, c j * test a (.inl (pole a (z j))) s := by
      cases s with
      | inl _ => simp [test]
      | inr i =>
        simpa [test, Finset.sum_apply] using congrArg Neg.neg (congrFun hc.symm i)
    have hj (j : Fin n) : (p ++ [j]).length + q.length ≤ d := by
      simp only [List.length_cons, List.length_append, List.length_nil] at hp ⊢
      omega
    convert M.sum_mem (fun j (_ : j ∈ univ) => M.smul_mem (c j) (ih hq _ (hj j))) using 1
    funext i
    simpa [Finset.sum_apply] using pairSum_linear (test_skew a) he
      (p.map (fun j => .inl (pole a (z j)))) (q.map .inl ++ (xs i).map .inr)

/-- A triangular family of interpolated covectors detects one monomial
under a total weight budget. Values on heavier slots are unrestricted. -/
theorem weighted_probe [DecidableEq A] (a : A → F × ℕ) (z : Fin n → F) (w : A → ℝ)
    (hw : ∀ i, 0 < w i) (xs : List A) (hn : xs.Nodup) (hl : xs.length ≤ d)
    (he : xs.length % 2 = 0) (row : A → A → F)
    (hr : ∀ i j, w j ≤ w i → -row i j = if i = j then 1 else 0)
    (hc : ∀ i ∈ xs, ∃ c : Fin n → F, ∀ j, ∑ k, c k * (z k - (a j).1)⁻¹ ^ ((a j).2 + 1) = row i j) :
    ∃ c : Probe n d →₀ F, ∀ ys : List A, (xs.Perm ys → xs = ys) →
      (ys.map w).sum ≤ (xs.map w).sum →
      ∑ p ∈ c.support, c p * probeEval a z p ys = if xs = ys then 1 else 0 := by
  classical
  let E := {s : List A // s.length % 2 = 0}
  let T (p : Probe n d) (ys : E) := probeEval a z p ys.val
  let M := (Finsupp.linearCombination F T).range
  have hM (p : Probe n d) : T p ∈ M := by
    refine ⟨Finsupp.single p 1, ?_⟩
    simp
  have mem : ∀ f ∈ xs.reverse.map row, f ∈ Submodule.span F (Set.range (fun j => pole a (z j))) := by
    simp only [List.forall_mem_map, List.mem_reverse]
    intro i hi
    obtain ⟨c, he⟩ := hc i hi
    refine (Submodule.mem_span_range_iff_exists_fun F).mpr ⟨c, funext fun j => ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pole] using he j
  obtain ⟨c, h⟩ := covectors_mem a z (fun y : E => y.val) M (fun y => y.property)
    hM (xs.reverse.map row) mem [] (by simpa using hl)
  refine ⟨c, fun ys hp hs => ?_⟩
  by_cases hy : ys.length % 2 = 0
  · have piv := pairSum_pivot (test a) (fun i => .inl (row i)) .inr w (fun _ => True)
      (fun i _ => hw i) (fun _ _ => rfl) (fun i j _ _ => hr i j)
      xs ys (by simp) (by simp) hn hp hs
    rw [← piv]
    simpa [T, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Function.comp_def]
      using congrFun h ⟨ys, hy⟩
  · have ne : xs ≠ ys := fun e => hy (e ▸ he)
    rw [ite_eq_right ne]
    refine sum_eq_zero fun p _ => mul_eq_zero_of_right _ ?_
    apply pairSum_odd
    simp only [List.length_append, List.length_map]
    have := p.property.2.2
    omega

end Unification.OmegaNetworks.Compression.Sphere
end
