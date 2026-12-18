-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceInterpolation
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Extracting base-field coefficients

Linear functionals on the ambient field commute with restrictions over
the base. They give additive evaluations, prior to imposing valuation
cutoffs on the functionals.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral

variable (E K : Type) [Field E] [Field K] [Algebra E K]

def constants : Subring K := (algebraMap E K).range

variable {E K} {S : Type} [Fintype S] [Nonempty S] (l : K →ₗ[E] E)

def sampleRaw (A : Raw K S) : Raw E S := Raw.ofTable A.leg (fun x => l (A.coeff x))

theorem sample_coeff (A : Raw K S) (x : ∀ s, A.leg s) :
    (sampleRaw l A).coeff x = l (A.coeff x) := Raw.coeff_ofTable _ _ _

theorem Restricts.sample {A B : Raw K S} (h : Restricts (constants E K) A B) :
    (sampleRaw l A).Restricts (sampleRaw l B) := by
  classical
  obtain ⟨L, hl, h⟩ := h
  choose M he using hl
  refine (Raw.restricts_iff _ _).mpr ⟨M, fun x => ?_⟩
  change (∀ s, B.leg s) at x
  erw [sample_coeff, h, A.expand, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∀ s, A.leg s) at y
  erw [sample_coeff]
  rw [show (∏ s, L s (x s) (y s)) = algebraMap E K (∏ s, M s (x s) (y s)) by
    rw [map_prod]
    exact Finset.prod_congr rfl fun s _ => (he s _ _).symm]
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

omit [Nonempty S] in
private theorem side {X Y : S → Type}
    {I J : Type} [Fintype I] [Fintype J]
    (a : I → (s : S) → X s → K) (b : J → (s : S) → X s → E)
    (h : ∀ x : ∀ s, X s, l (∑ i, ∏ s, a i s (x s)) = ∑ j, ∏ s, b j s (x s))
    (x : ∀ s, X s ⊕ Y s) :
    l (∑ i, ∏ s, Sum.elim (a i s) (fun _ => 0) (x s)) =
      ∑ j, ∏ s, Sum.elim (b j s) (fun _ => 0) (x s) := by
  classical
  by_cases hx : ∀ s, ∃ u, x s = .inl u
  · choose u hu using hx
    simpa only [hu, Sum.elim_inl] using h u
  push Not at hx
  obtain ⟨s, hs⟩ := hx
  cases he : x s with
  | inl v => exact (hs _ he).elim
  | inr v =>
    rw [Finset.sum_eq_zero, map_zero, Finset.sum_eq_zero]
    all_goals exact fun _ _ => Finset.prod_eq_zero (Finset.mem_univ s) (by rw [he]; rfl)

private theorem sample_add (A B : Raw K S) :
    sampleRaw l (A + B) ≈ sampleRaw l A + sampleRaw l B := by
  let X := sampleRaw l A
  let Y := sampleRaw l B
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  change (∀ s, A.leg s ⊕ B.leg s) at x
  erw [sample_coeff]
  change l (∑ i : A.term ⊕ B.term, ∏ s, (A + B).factor i s (x s)) =
    ∑ j : X.term ⊕ Y.term, ∏ s, (X + Y).factor j s (x s)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, map_add]
  refine congrArg₂ (· + ·) (side l A.factor X.factor (fun u => (sample_coeff l A u).symm) x) ?_
  have he := side l B.factor Y.factor (fun u => (sample_coeff l B u).symm) (fun s => (x s).swap)
  convert he using 1
  · refine congrArg l (Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_)
    cases x s <;> rfl
  · refine Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_
    cases x s <;> rfl

def sample : ITensor (constants E K) S →+ Tensor E S where
  toFun := Quotient.map (sampleRaw l) fun _ _ h => ⟨h.1.sample l, h.2.sample l⟩
  map_zero' := Tensor.ofRaw_eq (Raw.equiv_coeff (fun _ => Equiv.refl _) fun x =>
    (x (Classical.arbitrary S)).elim)
  map_add' x y := Quotient.inductionOn₂ x y fun a b => Tensor.ofRaw_eq (sample_add l a b)

theorem sample_mono : Monotone (sample (S := S) l) :=
  fun x y => Quotient.inductionOn₂ x y fun _ _ h => Restricts.sample l h

theorem sample_table (X : S → Type) [∀ s, Fintype (X s)] (f : (∀ s, X s) → K) :
    sample l (ITensor.table (constants E K) X f) =
      Tensor.ofRaw (Raw.ofTable X fun x => l (f x)) := by
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [sample_coeff, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

end Unification.OmegaNetworks.Compression.Valued
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Spectral

variable {K L S : Type} [Field K] [Field L] [Fintype S]

namespace Raw

def map (A : Raw K S) (f : K →+* L) : Raw L S :=
  ⟨A.leg, A.term, fun i s x => f (A.factor i s x)⟩

@[simp] theorem coeff_map (A : Raw K S) (f : K →+* L) (x : ∀ s, A.leg s) :
    (A.map f).coeff x = f (A.coeff x) := by
  change (∑ i : A.term, ∏ s, f (A.factor i s (x s))) = _
  simp only [coeff, map_sum, map_prod]

end Raw
end Unification.OmegaNetworks.Compression.Spectral
end

/-! # Changing coefficients and extending base-field tensors -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued

open Spectral
variable {E K S : Type} [Field E] [Field K] [Fintype S]
variable {R : Subring E} {O : Subring K}

theorem Restricts.map {A B : Raw E S} (h : Restricts R A B) (f : E →+* K)
    (hf : ∀ x ∈ R, f x ∈ O) : Restricts O (A.map f) (B.map f) := by
  obtain ⟨P, hp, he⟩ := h
  refine ⟨fun s x y => f (P s x y), fun s x y => hf _ (hp s x y), fun x => ?_⟩
  change ∀ s, B.leg s at x
  change (B.map f).coeff x = ∑ i : A.term, ∏ s, ∑ y, f (P s (x s) y) * f (A.factor i s y)
  rw [Raw.coeff_map, he]
  simp only [map_sum, map_prod, map_mul]

namespace ITensor

def map (f : E →+* K) (hf : ∀ x ∈ R, f x ∈ O) : ITensor R S →+* ITensor O S where
  toFun := Quotient.map (fun A => A.map f) fun _ _ h => ⟨h.1.map f hf, h.2.map f hf⟩
  map_zero' := ofRaw_eq (relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i => Empty.elim i)
  map_one' := ofRaw_eq (relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun _ _ _ => map_one f)
  map_mul' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    exact ofRaw_eq (relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun _ _ _ => map_mul f _ _)
  map_add' X Y := by
    refine Quotient.inductionOn₂ X Y fun A B => ?_
    refine ofRaw_eq (relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_)
    rintro (i | i) s (x | x)
    · rfl
    · exact map_zero f
    · exact map_zero f
    · rfl

theorem map_mono (f : E →+* K) (hf : ∀ x ∈ R, f x ∈ O) : Monotone (map (S := S) f hf) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => Restricts.map h f hf

def top : Tensor K S →+* ITensor (⊤ : Subring K) S where
  toFun := Quotient.map id fun _ _ h => ⟨top_restricts h.1, top_restricts h.2⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := Quotient.inductionOn₂ x y fun _ _ => rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ => rfl

theorem top_mono : Monotone (top (K := K) (S := S)) :=
  fun X Y => Quotient.inductionOn₂ X Y fun _ _ h => top_restricts h

variable [Algebra E K]

def fromBase (hO : constants E K ≤ O) : Tensor E S →+* ITensor O S :=
  (map (algebraMap E K) (fun x _ => hO ⟨x, rfl⟩)).comp top

theorem fromBase_mono (hO : constants E K ≤ O) : Monotone (fromBase (S := S) hO) :=
  (map_mono (algebraMap E K) (fun x _ => hO ⟨x, rfl⟩)).comp top_mono

variable [Nonempty S] (l : K →ₗ[E] E)

theorem sample_mul (a : Tensor E S) (b : ITensor (constants E K) S) :
    sample l (fromBase le_rfl a * b) = a * sample l b := by
  refine Quotient.inductionOn₂ a b fun A B => ?_
  apply Tensor.ofRaw_eq
  refine Raw.equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [sample_coeff, Raw.coeff_mul, Raw.coeff_mul, sample_coeff, Raw.coeff_map,
    ← Algebra.smul_def, map_smul, smul_eq_mul]
  rfl

theorem sample_scalar (c : K) (m : K →ₗ[E] E) (h : ∀ x, l (c * x) = m x)
    (a : ITensor (constants E K) S) : sample l (scalar _ _ c * a) = sample m a := by
  refine Quotient.inductionOn a fun A => ?_
  change sample l (scalar _ _ c * ofRaw A) = sample m (ofRaw A)
  rw [← table_coeff (constants E K) A, ← scalar_table, sample_table, sample_table]
  simp only [Pi.smul_apply, smul_eq_mul, h]

end ITensor
end Unification.OmegaNetworks.Compression.Valued
end

/-!
# Filtered linear measurements

Take a supremum over any subspace of the base-field dual. The
resulting functional remains additive on block sums. Indeed along
a line through two witnesses, power interpolation shows that all
but finitely many parameters nearly achieve both bounds.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral Filter

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Fintype S] [Nonempty S]
  (f : Tensor E S →+* ℝ) (hf : Monotone f)
local notation "T" => ITensor (constants E K) S
local notation "D" => (K →ₗ[E] E)

private theorem generic_line (hf : Monotone f) (X : T) (l m : D) {r : ℝ} {c : E}
    (h : r < f (sample (l + c • m) X)) :
    ∀ᶠ a : E in cofinite, r < f (sample (l + a • m) X) := by
  classical
  revert h
  refine Quotient.inductionOn X fun A h => ?_
  let L (a : E) := ITensor.table ⊤ A.leg (fun x => (l + a • m) (A.coeff x))
  have hL : ITensor.Family L 1 := by
    refine ⟨A.leg, inferInstance, fun x => Polynomial.C (l (A.coeff x)) +
      Polynomial.X * Polynomial.C (m (A.coeff x)), ?_, ?_⟩
    · intro x
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact Polynomial.natDegree_mul_le.trans (by simp)
    · intro t
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  let g := f.comp (ITensor.forget ⊤)
  have hg : Monotone g := hf.comp (ITensor.forget_mono _)
  change r < g (L c) at h
  change ∀ᶠ a : E in cofinite, r < g (L a)
  rw [eventually_cofinite]
  by_contra hn
  let _ : Infinite {a : E // ¬ r < g (L a)} := Set.Infinite.to_subtype hn
  exact h.not_ge (hL.bound g hg (fun a : {a : E // ¬ r < g (L a)} => a.val)
    Subtype.val_injective (fun _ => trivial) (fun _ _ => trivial)
    (fun a => le_of_not_gt a.property) c trivial)

theorem sample_bounded (hf : Monotone f) (A : T) : ∃ C : ℝ, ∀ l : D, f (sample l A) ≤ C := by
  refine Quotient.inductionOn A fun A => ?_
  refine ⟨(∏ s, Fintype.card (A.leg s) : ℕ), fun l => ?_⟩
  have h := hf (Tensor.le_dimension (sampleRaw l A))
  rw [map_natCast] at h
  exact h

variable (U : Submodule E (K →ₗ[E] E))

def best (A : T) : ℝ := sSup {r : ℝ | ∃ l : K →ₗ[E] E, l ∈ U ∧ f (sample l A) = r}

theorem best_le (A : T) {r : ℝ} (h : ∀ l ∈ U, f (sample l A) ≤ r) : best f U A ≤ r := by
  refine csSup_le ⟨_, 0, U.zero_mem, rfl⟩ ?_
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

include hf

theorem le_best (A : T) (l : D) (hl : l ∈ U) : f (sample l A) ≤ best f U A := by
  obtain ⟨C, hC⟩ := sample_bounded f hf A
  refine le_csSup ⟨C, ?_⟩ ⟨l, hl, rfl⟩
  rintro _ ⟨m, _, rfl⟩
  exact hC m

theorem best_nonneg (A : T) : 0 ≤ best f U A := by
  refine le_trans ?_ (le_best f hf U A _ U.zero_mem)
  rw [← map_zero f]
  exact hf (Tensor.zero_le _)

theorem best_mono : Monotone (best f U) := fun _ _ h =>
  best_le f U _ fun l hl => (hf (sample_mono l h)).trans (le_best f hf U _ l hl)

theorem best_zero : best f U 0 = 0 :=
  le_antisymm (best_le f U _ fun _ _ => by simp) (best_nonneg f hf U _)

theorem best_mul (A : Tensor E S) (B : T) :
    best f U (ITensor.fromBase le_rfl A * B) = f A * best f U B := by
  have h : 0 ≤ f A := by simpa using hf (Tensor.zero_le A)
  apply le_antisymm
  · refine best_le f U _ fun l hl => ?_
    rw [ITensor.sample_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (le_best f hf U B l hl) h
  · rcases h.eq_or_lt with he | hp
    · rw [← he, zero_mul]
      exact best_nonneg f hf U _
    rw [mul_comm, ← le_div_iff₀ hp]
    refine best_le f U _ fun l hl => ?_
    rw [le_div_iff₀ hp, mul_comm, ← map_mul, ← ITensor.sample_mul]
    exact le_best f hf U _ l hl

theorem best_add [Infinite E] (A B : T) : best f U (A + B) = best f U A + best f U B := by
  apply le_antisymm
  · refine best_le f U _ fun l hl => ?_
    rw [map_add, map_add]
    exact add_le_add (le_best f hf U A l hl) (le_best f hf U B l hl)
  · apply le_sub_iff_add_le.mp
    refine best_le f U A fun l hl => ?_
    apply le_sub_comm.mp
    refine best_le f U B fun m hm => ?_
    rw [le_sub_iff_add_le']
    refine le_of_forall_pos_le_add fun ε he => ?_
    have ha := generic_line f hf A l (m - l) (c := 0) (r := f (sample l A) - ε / 2)
      (by simp only [zero_smul, add_zero]; linarith)
    have hb := generic_line f hf B l (m - l) (c := 1) (r := f (sample m B) - ε / 2)
      (by simp only [one_smul, add_sub_cancel]; linarith)
    obtain ⟨c, h₁, h₂⟩ := (ha.and hb).exists
    have h₃ := le_best f hf U (A + B) _ (U.add_mem hl (U.smul_mem c (U.sub_mem hm hl)))
    rw [map_add, map_add] at h₃
    linarith

end Unification.OmegaNetworks.Compression.Valued
end

/-! # Linear forms killing entries above a valuation cutoff -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral

variable {E K S : Type} [Field E] [Field K] [Algebra E K] [Fintype S] [Nonempty S]
    (v : AddValuation K (WithTop ℚ))

def cutoff (E : Type) [Field E] [Algebra E K] (r : ℚ) : Submodule E (K →ₗ[E] E) where
  carrier := {l | ∀ x, (r : WithTop ℚ) < v x → l x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hl hm x h := by rw [LinearMap.add_apply, hl x h, hm x h, add_zero]
  smul_mem' a _ hl x h := by rw [LinearMap.smul_apply, hl x h, smul_zero]

def integralRing : Subring K where
  carrier := {x | 0 ≤ v x}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := v.map_le_add
  neg_mem' h := by simpa only [Set.mem_ofPred_eq, v.map_neg] using h
  mul_mem' h g := by simpa only [Set.mem_ofPred_eq, v.map_mul] using add_nonneg h g

private theorem separates (hb : constants E K ≤ integralRing v) :
    ∃ l ∈ cutoff v E 0, l 1 ≠ 0 := by
  let V : Submodule E K :=
    { carrier := {x | 0 < v x}
      zero_mem' := by simp
      add_mem' := v.map_lt_add
      smul_mem' := by
        intro c x hx
        change 0 < v (c • x)
        rw [Algebra.smul_def, v.map_mul]
        exact lt_of_lt_of_le hx (le_add_of_nonneg_left (hb ⟨c, rfl⟩)) }
  have h : (1 : K) ∉ V := by simp [V]
  obtain ⟨l, hl, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨l, fun x hx => ?_, hl⟩
  have hv : l x ∈ V.map l := ⟨x, hx, rfl⟩
  simpa only [he, Submodule.mem_bot] using hv

variable (f : Tensor E S →+* ℝ) (hf : Monotone f)
local notation "T" => ITensor (constants E K) S

include hf

theorem best_unit (hb : constants E K ≤ integralRing v) : 0 < best f (cutoff v E 0) 1 := by
  obtain ⟨l, hl, he⟩ := separates v hb
  have h : sample (S := S) l 1 ≠ 0 := by
    intro h
    have ht := (Tensor.ofRaw_eq_zero (sampleRaw l (1 : Raw K S))).mp h (fun _ => ())
    erw [sample_coeff] at ht
    change l (∑ _ : Unit, ∏ _ : S, (1 : K)) = 0 at ht
    simp only [Finset.prod_const_one, Fintype.sum_unique] at ht
    exact he ht
  have hh := hf (Tensor.one_le _ h)
  rw [map_one] at hh
  exact zero_lt_one.trans_le (hh.trans (le_best f hf _ _ _ hl))

theorem best_shift {r s : ℚ} (c : K) (hc : (r : WithTop ℚ) ≤ v c) (A : T) :
    best f (cutoff v E s) (ITensor.scalar _ _ c * A) ≤ best f (cutoff v E (s - r)) A := by
  refine best_le f _ _ fun l hl => ?_
  let m := l.comp (LinearMap.mulLeft E c)
  have hm : m ∈ cutoff v E (s - r) := by
    intro x hx
    apply hl
    have hh := WithTop.add_lt_add_left (WithTop.coe_ne_top (a := r)) hx
    rw [← WithTop.coe_add, add_sub_cancel] at hh
    change (s : WithTop ℚ) < v (c * x)
    rw [v.map_mul]
    exact hh.trans_le (add_le_add_left hc _)
  rw [ITensor.sample_scalar l c m (fun _ => rfl)]
  exact le_best f hf _ _ _ hm

omit hf in
theorem exists_floor (c : K) : ∃ n : ℕ, (↑(-(n : ℚ)) : WithTop ℚ) ≤ v c := by
  rcases eq_or_ne (v c) ⊤ with h | h
  · exact ⟨0, by rw [h]; exact le_top⟩
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨n, hn⟩ := exists_nat_ge (-q)
  exact ⟨n, hq ▸ WithTop.coe_le_coe.mpr (neg_le.mp hn)⟩

theorem best_floor (A : T) : ∃ n : ℕ, ∀ r : ℚ, r < -(n : ℚ) → best f (cutoff v E r) A = 0 := by
  classical
  refine Quotient.inductionOn A fun a => ?_
  choose n hn using fun x => exists_floor v (a.coeff x)
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun r hr => le_antisymm (best_le _ _ _ fun l hl => ?_) (best_nonneg f hf _ _)⟩
  have ht : sample l (ITensor.ofRaw a) = 0 := by
    refine (Tensor.ofRaw_eq_zero _).mpr fun x => ?_
    change (∀ s, a.leg s) at x
    rw [sample_coeff]
    apply hl
    have he : (n x : ℚ) ≤ N := Nat.cast_le.mpr (hN ⟨x, rfl⟩)
    exact (WithTop.coe_lt_coe.mpr (hr.trans_le (neg_le_neg he))).trans_le (hn x)
  change f (sample l (ITensor.ofRaw a)) ≤ 0
  rw [ht, map_zero]

end Unification.OmegaNetworks.Compression.Valued
end
