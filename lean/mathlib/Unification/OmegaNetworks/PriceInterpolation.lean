-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Lagrange

/-!
# Removing polynomial overhead from tensor-power inequalities

A fixed polynomial factor cannot compensate for a strictly smaller exponential
base. The exponent of the overhead may be any fixed nonnegative real number.
This estimate also applies to the cost of interpolation.
-/

namespace Unification.OmegaNetworks.States

open Filter Asymptotics

/-- Remove a fixed real polynomial overhead from an inequality valid for every
positive tensor power. This statement includes zero exponential bases. -/
theorem le_of_pow_le_polynomial_mul_pow
    (A B C q : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hC : 0 < C) (_hq : 0 ≤ q)
    (h : ∀ N : ℕ, 1 ≤ N →
      B ^ N ≤ C * ((N : ℝ) + 1) ^ q * A ^ N) : B ≤ A := by
  by_contra hnot
  have hAB : A < B := lt_of_not_ge hnot
  have hBpos : 0 < B := hA.trans_lt hAB
  obtain ⟨k, hqk⟩ := exists_nat_ge q
  have hnorm : ‖A‖ < B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hA] using hAB
  have hsmall : ∀ᶠ N : ℕ in atTop,
      ‖(C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N)‖ ≤
        (1 / 2 : ℝ) * ‖B ^ N‖ :=
    ((isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt k hnorm).const_mul_left
      (C * (2 : ℝ) ^ k)).def (by norm_num)
  obtain ⟨N, hN, hsmallN⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
  have hNreal : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hpoly : ((N : ℝ) + 1) ^ q ≤ (2 : ℝ) ^ k * (N : ℝ) ^ k := by
    calc
      ((N : ℝ) + 1) ^ q ≤ ((N : ℝ) + 1) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hqk
      _ = ((N : ℝ) + 1) ^ k := Real.rpow_natCast _ _
      _ ≤ (2 * (N : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = (2 : ℝ) ^ k * (N : ℝ) ^ k := mul_pow _ _ _
  have hlarge : B ^ N ≤ (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by
    calc
      B ^ N ≤ C * ((N : ℝ) + 1) ^ q * A ^ N := h N hN
      _ ≤ C * ((2 : ℝ) ^ k * (N : ℝ) ^ k) * A ^ N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC.le)
          (pow_nonneg hA N)
      _ = (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by ring
  have hnonneg : 0 ≤ (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) := by
    positivity
  have hsmall' : (C * (2 : ℝ) ^ k) * ((N : ℝ) ^ k * A ^ N) ≤
      (1 / 2 : ℝ) * B ^ N := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg (pow_nonneg hBpos.le N)] using hsmallN
  have hBN : 0 < B ^ N := pow_pos hBpos N
  linarith

end Unification.OmegaNetworks.States

/-! # Evaluating tensor prices on coordinate arrays -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor
open Spectral

variable {K S : Type} [Field K] [Fintype S] (O : Subring K)

/-- Forgetting integrality makes every permitted restriction an ordinary one. -/
def forget : ITensor O S →+* Tensor K S where
  toFun := Quotient.map id fun _ _ h => ⟨h.1.forget, h.2.forget⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' A B := Quotient.inductionOn₂ A B fun _ _ => rfl
  map_mul' A B := Quotient.inductionOn₂ A B fun _ _ => rfl

theorem forget_mono : Monotone (forget (S := S) O) :=
  fun x y => Quotient.inductionOn₂ x y fun _ _ h => h.forget

variable [Nonempty S] (X Y : S → Type) [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]

theorem table_mul (A : (∀ s, X s) → K) (B : (∀ s, Y s) → K) :
    table O (fun s => X s × Y s) (fun x => A (fun s => (x s).1) * B (fun s => (x s).2)) =
      table O X A * table O Y B := by
  apply ofRaw_eq
  refine equiv_coeff (fun _ => Equiv.refl _) fun x => ?_
  erw [Raw.coeff_mul, Raw.coeff_ofTable, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

theorem scalar_table (c : K) (A : (∀ s, X s) → K) :
    table O X (c • A) = scalar O S c * table O X A := by
  apply ofRaw_eq
  refine equiv_coeff (fun s => (Equiv.punitProd (X s)).symm) fun x => ?_
  erw [Raw.coeff_mul, Raw.coeff_ofTable, Raw.coeff_ofTable, Raw.coeff_ofTable]
  rfl

theorem scalar_le_one (c : K) (hc : c ∈ O) : scalar O S c ≤ 1 := by
  classical
  refine ⟨fun s _ _ => Raw.weight c s, ?_, fun x => ?_⟩
  · intro s _ _
    dsimp only [Raw.weight]
    split_ifs <;> simp [hc]
  · erw [Raw.coeff_ofTable]
    change c = ∑ _ : Unit, ∏ s : S, ∑ _ : Unit, Raw.weight c s * 1
    simp [Raw.weight]

end Unification.OmegaNetworks.Compression.Valued.ITensor
end

/-!
# Interpolation at integral nodes

Pairwise unit differences keep the interpolation weights integral.
The linear overhead in degree disappears on taking tensor powers.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor
open Spectral

variable {K S : Type} [Field K] [Fintype S] [Nonempty S] {O : Subring K}

def Family (A : K → ITensor O S) (d : ℕ) : Prop :=
  ∃ (X : S → Type) (_ : ∀ s, Fintype (X s)) (P : (∀ s, X s) → Polynomial K),
    (∀ b, (P b).natDegree ≤ d) ∧ ∀ x, A x = table O X (fun b => (P b).eval x)

variable {A B : K → ITensor O S} {d e : ℕ}

theorem Family.mul (ha : Family A d) (hb : Family B e) :
    Family (fun x => A x * B x) (d + e) := by
  obtain ⟨X, _, P, hp, he⟩ := ha
  obtain ⟨Y, _, Q, hq, hf⟩ := hb
  refine ⟨fun s => X s × Y s, inferInstance, fun b => P (fun s => (b s).1) * Q (fun s => (b s).2),
    fun b => Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _)), fun x => ?_⟩
  simp only [Polynomial.eval_mul, he, hf, ← table_mul]

theorem Family.pow (h : Family A d) (n : ℕ) :
    Family (fun x => A x ^ n) (n * d) := by
  induction n with
  | zero =>
    refine ⟨fun _ => Unit, inferInstance, fun _ => 1, by simp, fun x => ?_⟩
    simp only [pow_zero, Polynomial.eval_one]
    exact scalar_one.symm
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using ih.mul h

theorem table_sum_le {I : Type*} (X : S → Type) [∀ s, Fintype (X s)]
    (t : Finset I) (A : I → (∀ s, X s) → K) :
    table O X (∑ i ∈ t, A i) ≤ ∑ i ∈ t, table O X (A i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [table_zero]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (table_add O X _ _).trans ?_
    rw [add_comm (table O X (A i)), add_comm (table O X (A i))]
    exact add_le_add_right _ _ _ ih

theorem Family.weighted {I : Type*} [Fintype I] [DecidableEq I]
    (h : Family A d) (hn : d < Fintype.card I) (v : I → K) (hv : Function.Injective v)
    (x : K) : A x ≤ ∑ i, scalar O S ((Lagrange.basis Finset.univ v i).eval x) * A (v i) := by
  obtain ⟨X, _, P, hp, he⟩ := h
  let L (i : I) := (Lagrange.basis Finset.univ v i).eval x
  have E : (fun b => (P b).eval x) = ∑ i, L i • (fun b => (P b).eval (v i)) := by
    funext b
    have hd : (P b).degree < (Finset.univ : Finset I).card := by
      rw [Finset.card_univ]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ((hp b).trans_lt hn))
    have hz := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate hv.injOn hd)
    simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L, mul_comm] using hz
  rw [he, E]
  simp only [he]
  simpa only [scalar_table] using
    table_sum_le (O := O) X Finset.univ (fun i => L i • (fun b => (P b).eval (v i)))

theorem Family.interpolate (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    {V : Subring K} (hV : ∀ c ∈ V, f (scalar O S c) ≤ 1)
    {n : ℕ} (hn : d < n) (v : Fin n → K) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ V) (hu : ∀ i j, (v i - v j)⁻¹ ∈ V) (x : K) (hx : x ∈ V) :
    f (A x) ≤ ∑ i, f (A (v i)) := by
  let L (i : Fin n) := (Lagrange.basis Finset.univ v i).eval x
  have hL (i : Fin n) : L i ∈ V := by
    simp only [L, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact V.prod_mem fun j _ => V.mul_mem (hu i j) (V.sub_mem hx (hi j))
  have e := hf (h.weighted (by simpa using hn) v hv x)
  rw [map_sum] at e
  refine e.trans (Finset.sum_le_sum fun i _ => ?_)
  rw [f.map_mul]
  have hp : 0 ≤ f (A (v i)) := by simpa using hf (zero_le (A (v i)))
  exact mul_le_of_le_one_left hp (hV _ (hL i))

/-- The price at an integral parameter cannot exceed a uniform bound
on an infinite set of nodes having pairwise unit differences. -/
theorem Family.bound_scalar (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    {V : Subring K} (hV : ∀ c ∈ V, f (scalar O S c) ≤ 1)
    {J : Type*} [Infinite J] (v : J → K) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ V) (hu : ∀ i j, (v i - v j)⁻¹ ∈ V)
    {r : ℝ} (hr : ∀ j, f (A (v j)) ≤ r) (x : K) (hx : x ∈ V) : f (A x) ≤ r := by
  have hz (B : ITensor O S) : 0 ≤ f B := by simpa using hf (zero_le B)
  have hr0 := (hz _).trans (hr (Classical.arbitrary J))
  refine States.le_of_pow_le_polynomial_mul_pow r (f (A x)) (d + 1) 1 hr0 (hz _)
    (by positivity) zero_le_one fun n _ => ?_
  let w : Fin (n * d + 1) ↪ J := Fin.valEmbedding.trans (Infinite.natEmbedding J)
  have he := (h.pow n).interpolate f hf hV (Nat.lt_succ_self (n * d)) (v ∘ w)
    (hv.comp w.injective) (fun i => hi (w i)) (fun i j => hu (w i) (w j)) x hx
  rw [Real.rpow_one]
  calc
    _ ≤ ∑ i, f (A (v (w i))) ^ n := by simpa only [map_pow, Function.comp_apply] using he
    _ ≤ ∑ _i : Fin (n * d + 1), r ^ n :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hz _) (hr _) _
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 n)
      push_cast
      linarith

theorem Family.bound (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    {J : Type*} [Infinite J] (v : J → K) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ O) (hu : ∀ i j, (v i - v j)⁻¹ ∈ O)
    {r : ℝ} (hr : ∀ j, f (A (v j)) ≤ r) (x : K) (hx : x ∈ O) : f (A x) ≤ r :=
  h.bound_scalar f hf (fun c hc => by simpa using hf (scalar_le_one O c hc)) v hv hi hu hr x hx

end Unification.OmegaNetworks.Compression.Valued.ITensor
end

/-!
# Interpolation of assisted costs

The one-copy envelope is additive. This permits bounding closures
of powers without asking a single extension to minimize at different
interpolation nodes.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.ExtensionData

variable {S T : Type*} [CommSemiring S] [CommSemiring T] [PartialOrder S] [PartialOrder T]
  {pad : S → T} {f : S →+* ℝ} (H : ExtensionData pad f)

include H

theorem aided_nonneg (A : T) : 0 ≤ assisted pad f A := by
  obtain ⟨g, hg, _, he⟩ := (H.assisted_minimum A).1
  rw [← he, ← map_zero g]
  exact hg (H.zero _)

theorem test_iff (A : T) (r : ℝ) : assisted pad f A ≤ r ↔
    ∀ n : ℕ, ∀ s, pad s ≤ A ^ n → f s ≤ r ^ n := by
  obtain ⟨g, hg, he, e⟩ := (H.assisted_minimum A).1
  refine ⟨fun h n s hs => ?_, fun h => ?_⟩
  · rw [← he]
    refine (hg hs).trans ?_
    rw [map_pow, e]
    exact pow_le_pow_left₀ (H.aided_nonneg A) h _
  · obtain ⟨p, hp, ep, hr⟩ := (H.extension_iff (fun _ : Unit => A) (fun _ => r)).mpr
      (by intro w s hs; simpa [List.prod_replicate] using h w.length s (by simpa [List.prod_replicate] using hs))
    exact ((H.assisted_minimum _).2 ⟨p, hp, ep, rfl⟩).trans (hr ())

theorem test_with_loss (A : T) {r C : ℝ} (hr : 0 ≤ r) (hc : 0 < C)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ s, pad s ≤ A ^ n → f s ≤ C * ((n : ℝ) + 1) * r ^ n) :
    assisted pad f A ≤ r := by
  refine (H.test_iff A r).mpr fun n s hs => ?_
  by_cases hn : n = 0
  · subst n
    rw [pow_zero, ← H.padLaw.one] at hs
    simpa using H.mono ((H.padLaw.le_iff _ _).mp hs)
  have hg : 0 ≤ f s := by
    rw [← map_zero f]
    exact H.mono ((H.padLaw.le_iff _ _).mp (H.padLaw.zero.symm ▸ H.zero _))
  have he (m : ℕ) : pad (s ^ m) ≤ (A ^ n) ^ m := by
    induction m with
    | zero => rw [pow_zero, pow_zero, H.padLaw.one]
    | succ m ih =>
      rw [pow_succ, H.padLaw.mul, pow_succ']
      exact (H.mul _ _ _ hs).trans (by rw [mul_comm]; exact H.mul _ _ _ ih)
  refine States.le_of_pow_le_polynomial_mul_pow (r ^ n) (f s) (C * (n + 1)) 1 (pow_nonneg hr _)
    hg (by positivity) zero_le_one fun m hm => ?_
  have e := h (n * m) (Nat.mul_pos (by omega) hm) _ (by rw [pow_mul]; exact he m)
  rw [map_pow, pow_mul, Nat.cast_mul] at e
  rw [Real.rpow_one, mul_assoc C]
  refine e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc.le) (by positivity))
  linarith

end Unification.OmegaNetworks.Compression.Prices.ExtensionData

namespace Unification.OmegaNetworks.Compression.Valued.ITensor
open Prices

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U] {O : Subring K}
  {A : K → ITensor O (S ⊕ U)} {d : ℕ} (h : Family A d)
  (f : ITensor O S →+* ℝ) (hf : Monotone f)

theorem Family.test_nodes (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    (n : ℕ) (x : K) {s : ITensor O S} (hs : pad U s ≤ A x ^ n)
    {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → K) (hi : Function.Injective v) (hd : n * d < Fintype.card I) :
    f s ≤ ∑ i, f (scalar O S ((Lagrange.basis Finset.univ v i).eval x)) *
      assisted (pad U) f (A (v i)) ^ n := by
  let H := extensionData (U := U) f hf
  obtain ⟨M, h1, hm, he, hc⟩ := H.padLaw.envelope H.add H.mul H.zero H.upper f hf
  have ep (s : ITensor O S) : f s = M (pad U s) := by
    simpa only [mul_one, h1] using (he s 1).symm
  have ht := hm ((h.pow n).weighted hd v hi x)
  rw [map_sum] at ht
  refine ((ep s).trans_le ((hm hs).trans ht)).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← pad_scalar, he]
  refine mul_le_mul_of_nonneg_left ((hc _ _).mpr ?_) (by rw [← map_zero f]; exact hf (zero_le _))
  exact (H.test_iff _ _).mp le_rfl n

end Unification.OmegaNetworks.Compression.Valued.ITensor
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor
open Prices

variable {K S U : Type} [Field K] [Fintype S] [Nonempty S] [Fintype U]
    {O : Subring K} {A : K → ITensor O (S ⊕ U)} {d : ℕ}

/-- A uniform bound at infinitely many integral nodes with unit differences
extends to every integral argument, even with joint closures of powers. -/
theorem Family.assisted_bound (h : Family A d) (f : ITensor O S →+* ℝ) (hf : Monotone f)
    {J : Type*} [Infinite J] (v : J → K) (hv : Function.Injective v)
    (hi : ∀ i, v i ∈ O) (hu : ∀ i j, (v i - v j)⁻¹ ∈ O)
    {r : ℝ} (hr : ∀ j, assisted (pad U) f (A (v j)) ≤ r) (x : K) (hx : x ∈ O) :
    assisted (pad U) f (A x) ≤ r := by
  let H := extensionData (U := U) f hf
  have hp := (H.aided_nonneg _).trans (hr (Classical.arbitrary J))
  refine H.test_with_loss _ hp (show 0 < (d : ℝ) + 1 by positivity) fun n _ s hs => ?_
  let w : Fin (n * d + 1) ↪ J := Fin.valEmbedding.trans (Infinite.natEmbedding J)
  have hl (i : Fin (n * d + 1)) : (Lagrange.basis Finset.univ (v ∘ w) i).eval x ∈ O := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact O.prod_mem fun j _ => O.mul_mem (hu _ _) (O.sub_mem hx (hi _))
  refine (h.test_nodes f hf n x hs (v ∘ w) (hv.comp w.injective) (by simp)).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n * d + 1), r ^ n := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hz := H.aided_nonneg (A (v (w i)))
      have hb := hf (scalar_le_one O _ (hl i))
      rw [map_one] at hb
      exact (mul_le_of_le_one_left (pow_nonneg hz _) hb).trans (pow_le_pow_left₀ hz (hr _) _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp n)
      push_cast
      linarith

end Unification.OmegaNetworks.Compression.Valued.ITensor
end
