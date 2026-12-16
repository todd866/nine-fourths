-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PricePeaks

/-!
# A finite obstruction on the open valuation disk

For a fixed tuple of parameters, any joint price at a maximizing
translation controls a joint price at translation zero. If its new
sites have distance zero from one another, their restrictions are
equal. A single site can then serve the entire tuple. Testing all
finite tuples recovers a simultaneous price on the open disk.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0

open Filter
open scoped Topology

def disk (E : Type*) [Field E] : AddSubgroup (K0 E) where
  carrier := {z | 0 < val E z}
  zero_mem' := by simp
  add_mem' := (val E).map_lt_add
  neg_mem' {z} h := by simpa using h

abbrev G (E : Type*) [Field E] := Multiplicative (disk E)

variable {E : Type*} [Field E]

def idx (g : G E) : K0 E := (Multiplicative.toAdd g : disk E).val

def shift (z : K0 E) : G E := if h : 0 < val E z then Multiplicative.ofAdd ⟨z, h⟩ else 1

theorem idx_pos (g : G E) : 0 < val E (idx g) := (Multiplicative.toAdd g).property

@[simp] theorem idx_one : idx (1 : G E) = 0 := rfl
@[simp] theorem idx_mul (g h : G E) : idx (g * h) = idx g + idx h := rfl
@[simp] theorem idx_inv (g : G E) : idx g⁻¹ = -idx g := rfl

theorem idx_injective : Function.Injective (idx (E := E)) := by
  intro a b h
  exact Multiplicative.toAdd.injective (Subtype.ext h)

@[simp] theorem idx_shift {z : K0 E} (h : 0 < val E z) : idx (shift z) = z := by
  rw [shift, dite_eq_left h]
  rfl

end Unification.OmegaNetworks.Compression.Prices.Motion.K0
end

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral ITensor Prices Motion K0 Assignment

variable {F E S I : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S]

namespace Problem
variable (H : Problem F E S I)

/-- Some finite tuple forces a positive distance in every joint
assignment at every maximizing translation. -/
def Separated : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U)
    (x : U → G E), ∀ y ∈ RingOf E, H.Peak (idx ∘ x) y →
    ∀ g, H.Joint (translate (idx ∘ x) y) g →
      ∃ i j : U, 0 < Assignment.dist H.inc g (.inr i) (.inr j)

private theorem joint_collapse {U : Type} [Fintype U] [DecidableEq U] [Nonempty U]
    (h : ¬ H.Separated) (x : U → G E) :
    ∃ g : Assignment H.f Unit, ∀ i u, g.val (H.A i (idx (x u))) ≤ H.q i := by
  unfold Separated at h
  push Not at h
  obtain ⟨y, _, peak, k, joint, zero⟩ := h U inferInstance inferInstance inferInstance x
  obtain ⟨g, hg, hb⟩ := H.controls peak k joint (RingOf E).zero_mem
  have hv (i j : U) : Assignment.dist H.inc g (.inr i) (.inr j) = 0 := by
    have hw := hb (Tensor.wire F (.inr i) (.inr j) 2)
    rw [Tensor.price_wire _ (g.point_mono H.inc) _ _ (by decide),
      Tensor.price_wire _ (k.point_mono H.inc) _ _ (by decide)] at hw
    exact le_antisymm (((Real.rpow_le_rpow_left_iff (by norm_num)).mp hw).trans (zero i j))
      (Assignment.dist_nonneg _ _ _ _)
  let j := Classical.arbitrary U
  refine ⟨g.atSite j, fun i u => ?_⟩
  rw [show g.atSite j = g.atSite u from pull_eq H.inc g _ _ (fun _ => hv j u)]
  have e := hg u (some i)
  change (g.atSite u).val (H.A i (idx (x u) + 0)) ≤ H.q i at e
  simpa only [add_zero] using e

theorem collapse (h : ¬ H.Separated) :
    ∃ g : Assignment H.f Unit, ∀ i z, 0 < val E z → g.val (H.A i z) ≤ H.q i := by
  classical
  let A (j : I × G E) := H.A j.1 (idx j.2)
  let p (j : I × G E) := H.q j.1
  have ht (w : List (I × G E)) : assisted (pad Unit) H.f (w.map A).prod ≤ (w.map p).prod := by
    let L := insert 1 (w.map Prod.snd).toFinset
    let _ : Nonempty ↥L := ⟨⟨1, Finset.mem_insert_self _ _⟩⟩
    obtain ⟨g, hg⟩ := H.joint_collapse h (fun x : L => x.val)
    refine ((assisted_minimum H.f H.mono _).2 ⟨g.val, g.mono, g.old, rfl⟩).trans ?_
    have aux (v : List (I × G E)) (hv : ∀ j ∈ v, j.2 ∈ L) :
        g.val (v.map A).prod ≤ (v.map p).prod := by
      induction v with
      | nil => simp
      | cons j v ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [g.val.map_mul]
        have hj := hg j.1 ⟨j.2, hv j (by simp)⟩
        exact mul_le_mul hj (ih (fun j h => hv _ (by simp [h]))) (g.nonneg _) ((g.nonneg _).trans hj)
    exact aux w fun j hj => Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, hj, rfl⟩))
  obtain ⟨g, hg⟩ := (Assignment.exists_iff H.mono A p).mpr ht
  exact ⟨g, fun i z hz => by simpa only [A, p, idx_shift hz] using hg (i, shift z)⟩

end Problem

theorem diskSync_of_collapse (inc : constants F (K0 E) ≤ RingOf E)
    (f : ITensor (RingOf E) S →+* ℝ) (hf : Monotone f)
    (hs : ∀ c (q : ℚ), val E c = ↑q → f (scalar _ _ c) = Real.exp (-(q : ℝ)))
    (h : ∀ (I : Type) [Fintype I] (H : Problem F E S I), ¬ H.Separated) :
    DiskSync f := by
  intro I _ A ha p q hp feas
  have hh x (hx : x ∈ RingOf E) : ∃ g : Assignment f Unit, g.Supports (fun i => A i x) p := by
    obtain ⟨g, hg, he, hp⟩ := feas x hx
    exact ⟨⟨g, hg, he⟩, hp⟩
  let o := Classical.arbitrary S
  obtain ⟨r, hr, hmin⟩ := pin_exists inc o hf (fun (x : RingOf E) i => A i x.val) q (fun x => by
    obtain ⟨g, hg⟩ := hh x.val x.property
    exact ⟨g, fun i => (hg i).trans (hp i).le⟩)
  let H : Problem F E S I :=
    { inc := inc, f := f, mono := hf, scal := hs, o := o, A := A, poly := ha, p := p, q := q
      slack := hp, feasible := hh, r := r, bound := hr
      least := ⟨fun x hx => hmin.1 ⟨x, hx⟩, fun _ hv => hmin.2 (fun x => hv x.val x.property)⟩ }
  obtain ⟨g, hg⟩ := H.collapse (h I H)
  exact ⟨g.val, g.mono, g.old, hg⟩

end Unification.OmegaNetworks.Compression.Valued
end

namespace Unification.OmegaNetworks.Compression.Valued

open Prices Motion K0

/-- Failed finite price tests over a countable infinite field force
separation in a finite system over an uncountable extension. -/
theorem separated_of_not_finiteTests {F : Type} [Field F] [Infinite F] [Countable F]
    (fail : ¬ FiniteTests F) :
    ∃ (E : Type) (_ : Field E) (_ : Uncountable E) (_ : Algebra F (K0 E))
      (S I : Type) (_ : Fintype S) (_ : Nonempty S) (_ : DecidableEq S) (_ : Fintype I)
      (H : Problem F E S I), H.Separated := by
  obtain ⟨E, _, _, _, inc, S, _, _, _, f, hf, hs, bad⟩ := obstruction_of_not_finiteTests fail
  by_contra none
  apply bad
  refine diskSync_of_collapse inc f hf hs fun I _ H sep => ?_
  exact none ⟨E, inferInstance, inferInstance, inferInstance, S, I, inferInstance,
    inferInstance, inferInstance, inferInstance, H, sep⟩

end Unification.OmegaNetworks.Compression.Valued
