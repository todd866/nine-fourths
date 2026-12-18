-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceAssignments
import Unification.OmegaNetworks.PriceDisk
import Mathlib.Order.Filter.Cocardinal

/-! # Generic maxima of polynomial price tests on the valuation disk -/

namespace Unification.OmegaNetworks.Compression.Prices.Motion.K0
open Filter

theorem cocountable_neBot (E : Type) [Uncountable E] : (cocountable (α := E)).NeBot := by
  constructor
  intro h
  have he : (∅ : Set E) ∈ cocountable := by simp [h]
  exact Set.not_countable_univ (by simpa using mem_cocountable.mp he)

theorem cocountable_countable (E : Type) : CountableInterFilter (cocountable (α := E)) :=
  cardinalInterFilter_aleph_one_iff.mp inferInstance

end Unification.OmegaNetworks.Compression.Prices.Motion.K0

/-! Generic constants maximize assisted values throughout the valuation disk. -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.ITensor

open Prices Motion K0 Finset Filter
open scoped Classical

variable {E S U : Type} [Field E] [Fintype S] [Nonempty S] [Fintype U]

variable {A : K0 E → ITensor (integralRing (K0.val E)) (S ⊕ U)} {d : ℕ} (h : Family A d)
    (f : ITensor (integralRing (K0.val E)) S →+* ℝ) (hf : Monotone f)

include h hf

theorem Family.assisted_generic (x : K0 E) (hx : 0 ≤ val E x) (r : ℝ)
    (hr : r < assisted (pad U) f (A x)) :
    ∀ᶠ c : E in cofinite, r < assisted (pad U) f (A (C c)) := by
  rw [eventually_cofinite]
  by_contra hi
  let B := {c : E | ¬ r < assisted (pad U) f (A (C c))}
  let _ : Infinite B := (show B.Infinite from hi).to_subtype
  have hc (a : E) : C a ∈ integralRing (K0.val E) := by
    change 0 ≤ val E (C a)
    by_cases ha : a = 0 <;> simp [ha]
  apply hr.not_ge
  refine h.assisted_bound f hf (fun a : B => C a.val) (fun _ _ h => Subtype.ext (C.injective h))
    (fun a => hc a.val) ?_ (fun a => le_of_not_gt a.property) x hx
  intro i j
  rw [← map_sub, ← map_inv₀]
  exact hc _

theorem Family.assisted_max :
    ∀ᶠ c : E in cocountable, ∀ x : K0 E, 0 ≤ val E x →
      assisted (pad U) f (A x) ≤ assisted (pad U) f (A (C c)) := by
  have countable (p : E → ℚ → Prop) (hp : ∀ q, ∀ᶠ c in cocountable, p c q) :
      ∀ᶠ c in cocountable, ∀ q, p c q := by
    apply mem_cocountable.mpr
    have h := Set.countable_iUnion (fun q => mem_cocountable.mp (hp q))
    refine h.mono fun c hc => ?_
    change ¬ (∀ q, p c q) at hc
    obtain ⟨q, hq⟩ := not_forall.mp hc
    exact Set.mem_iUnion.mpr ⟨q, hq⟩
  let g x := assisted (pad U) f (A x)
  have hm : ∀ᶠ c : E in cocountable, ∀ r : ℚ, (∃ x, 0 ≤ val E x ∧ (r : ℝ) < g x) →
      (r : ℝ) < g (C c) := by
    apply countable
    intro r
    by_cases he : ∃ x, 0 ≤ val E x ∧ (r : ℝ) < g x
    · obtain ⟨x, hx, hr⟩ := he
      have hs := h.assisted_generic f hf x hx r hr
      have he' : ∀ᶠ c : E in cocountable, (r : ℝ) < g (C c) :=
        mem_cocountable.mpr (mem_cofinite.mp hs).countable
      exact he'.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  refine hm.mono fun c hc x hx => ?_
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
  exact hr.not_gt (hc r ⟨x, hx, hr'⟩)

end Unification.OmegaNetworks.Compression.Valued.ITensor
end

/-! # Families of tensor products on a valuation disk -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral Prices Motion K0 ITensor Filter

variable {E K S U : Type} [Field E] [Field K] [Fintype S] [Fintype U] [Nonempty S] {O : Subring K}

theorem countable_tensor [Countable K] : Countable (Tensor K S) := by
  classical
  let B := Σ d : S → ℕ, ((∀ i, Fin (d i)) → K)
  let repr (b : B) := Tensor.ofRaw (Raw.ofTable (fun i => Fin (b.1 i)) b.2)
  have hs : Function.Surjective repr := by
    intro A
    refine Quotient.inductionOn A fun a => ?_
    let d s := Fintype.card (a.leg s)
    let f s : Fin (d s) ≃ a.leg s := (Fintype.equivFin _).symm
    let b : B := ⟨d, fun x => a.coeff (fun s => f s (x s))⟩
    refine ⟨b, Tensor.ofRaw_eq (Raw.equiv_coeff f ?_)⟩
    exact fun x => Raw.coeff_ofTable _ _ x
  exact hs.countable

namespace ITensor
variable {A : K → ITensor O S} {d : ℕ}

theorem Family.constant (A : ITensor O S) : ∃ d, Family (fun _ => A) d := by
  refine Quotient.inductionOn A fun a => ?_
  refine ⟨0, a.leg, inferInstance, fun i => Polynomial.C (a.coeff i), by simp, fun x => ?_⟩
  simp only [Polynomial.eval_C, table_coeff]
  rfl

theorem Family.affine (h : Family A d) (a b : K) : ∃ e, Family (fun s => A (a + b * s)) e := by
  obtain ⟨X, _, P, _, h⟩ := h
  let q := Polynomial.C a + Polynomial.C b * Polynomial.X
  have e (x : K) : q.eval x = a + b * x := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  simpa only [Polynomial.eval_comp, e, h] using of_polynomial (O := O) X (fun i => (P i).comp q)

theorem Family.place [Nonempty U] [DecidableEq S] [DecidableEq U]
    (h : Family A d) (e : S → U) : ∃ n, Family (fun x => ITensor.place e (A x)) n := by
  obtain ⟨X, _, P, _, hp⟩ := h
  let L u := ∀ i : Raw.Fiber e u, X i
  let R (a : ∀ u, L u) := P (fun s => a (e s) ⟨s, rfl⟩)
  have eq (x) : ITensor.place e (A x) = table O L (fun a => (R a).eval x) := by
    rw [hp]
    refine ofRaw_eq (equiv_coeff (fun _ => Equiv.refl _) fun z => ?_)
    erw [Raw.coeff_group, Raw.coeff_ofTable, Raw.coeff_ofTable]
    rfl
  simpa only [eq] using of_polynomial (O := O) L R

end ITensor

abbrev RingOf (E : Type) [Field E] : Subring (K0 E) := integralRing (val E)

theorem C_mem (c : E) : C c ∈ RingOf E := by
  change 0 ≤ val E (C c)
  by_cases h : c = 0 <;> simp [h]

end Unification.OmegaNetworks.Compression.Valued
end

/-!
# Pinning a finite system of polynomial inequalities

Use distance to an anchor as the objective. The minimal uniform
radius on the closed unit disk is also pointwise minimal at generic
parameters. We retain strict slack for continuity on smaller disks.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued
open Spectral Prices Motion K0 ITensor Assignment Filter

variable (F E S I : Type) [Field F] [Field E] [Algebra F (K0 E)]
  [Fintype S] [DecidableEq S] [Nonempty S]

structure Problem where
  inc : constants F (K0 E) ≤ RingOf E
  f : ITensor (RingOf E) S →+* ℝ
  mono : Monotone f
  scal : ∀ (x : K0 E) (r : ℚ), val E x = ↑r → f (scalar _ _ x) = Real.exp (-(r : ℝ))
  o : S
  A : I → K0 E → ITensor (RingOf E) (S ⊕ Unit)
  poly : ∀ i, ∃ d, Family (A i) d
  p : I → ℝ
  q : I → ℝ
  slack : ∀ i, p i < q i
  feasible : ∀ x ∈ RingOf E, ∃ g : Assignment f Unit, g.Supports (fun i => A i x) p
  r : ℝ
  bound : 0 ≤ r ∧ r ≤ 1
  least : IsLeast
    {v | ∀ x ∈ RingOf E, ∃ g : Assignment f Unit,
      g.Supports (pinned inc o (fun i => A i x)) (bounds q v)} r

namespace Problem
variable {F E S I} (H : Problem F E S I) {U : Type} [Fintype U] [DecidableEq U]

def pin (j : Option I) (x : K0 E) := pinned H.inc H.o (fun i => H.A i x) j

theorem poly_pin (j : Option I) : ∃ d, Family (H.pin j) d := by
  cases j with
  | none => exact Family.constant _
  | some i => exact H.poly i

def cap := bounds H.q H.r

def minimal (x : K0 E) : Prop :=
  ∀ g : Assignment H.f Unit, g.Supports (fun i => H.A i x) H.q → H.r ≤ radius H.inc H.o g

def Joint (z : U → K0 E) (g : Assignment H.f U) : Prop :=
  ∀ i, (g.atSite i).Supports (fun j => H.pin j (z i)) H.cap

theorem joint_exists (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) :
    ∃ g, H.Joint z g := separate H.mono _ _ (fun i => H.least.1 _ (hz i))

theorem joint_pull {V : Type} [Fintype V] [DecidableEq V] {z : U → K0 E}
    {g : Assignment H.f U} (hg : H.Joint z g) (e : V → U) : H.Joint (z ∘ e) (g.pull e) := by
  intro i
  rw [pull_atSite]
  exact hg (e i)

theorem generic_minimal [Fintype I] (z : K0 E) (hz : z ∈ RingOf E) :
    ∀ᶠ c : E in cocountable, H.minimal (z + C c) := by
  have := cocountable_countable E
  let A (w : List (Option I)) (x : K0 E) := (w.map (fun i => H.pin i (z + x))).prod
  have hA (w : List (Option I)) : ∃ d, Family (A w) d := by
    obtain ⟨d, h⟩ := Family.list_prod H.pin H.poly_pin w
    simpa only [one_mul] using h.affine z 1
  have ht : ∀ᶠ c : E in cocountable, ∀ w, ∀ x ∈ RingOf E,
      assisted (pad Unit) H.f (A w x) ≤ assisted (pad Unit) H.f (A w (C c)) :=
    eventually_countable_forall.mpr fun w => (hA w).choose_spec.assisted_max H.f H.mono
  refine ht.mono fun c hc g hg => H.least.2 fun x hx => ?_
  let r := radius H.inc H.o g
  have hv := (pinned_iff H.inc H.o g _ _ r).mpr ⟨hg, le_rfl⟩
  have hs := (Assignment.exists_iff H.mono _ _).mp ⟨g, hv⟩
  refine (Assignment.exists_iff H.mono _ _).mpr fun w => ?_
  have hd := hc w (x - z) ((RingOf E).sub_mem hx hz)
  simp only [A, add_sub_cancel] at hd
  exact hd.trans (hs w)

end Problem
end Unification.OmegaNetworks.Compression.Valued
end

/-!
# Generic joint profiles

For each finite list of shifts, attach the original constraints at each
site and use every ordinary tensor as a probe. There are only countably
many words of tests over the countable ground field. Outside a countable
set of translations the closed-power tests are simultaneously maximal.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Valued.Problem
open Spectral ITensor Prices Motion K0 Assignment Filter

variable {F E S I U V : Type} [Field F] [Field E] [Algebra F (K0 E)]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype U] [DecidableEq U]
    (H : Problem F E S I)

abbrev Test (F S I U : Type) [Field F] [Fintype S] [Fintype U] :=
  (U × Option I) ⊕ Tensor F (S ⊕ U)

def test (z : U → K0 E) : Test F S I U → ITensor (RingOf E) (S ⊕ U)
  | .inl (i, j) => ITensor.place (Sum.map id (fun _ => i)) (H.pin j (z i))
  | .inr A => fromBase H.inc A

def scores (p : Tensor F (S ⊕ U) → ℝ) : Test F S I U → ℝ
  | .inl (_, j) => H.cap j
  | .inr A => p A

def measure (z : U → K0 E) (w : List (Test F S I U)) : ℝ :=
  assisted (pad U) H.f (w.map (H.test z)).prod

theorem supports_iff (z : U → K0 E) (p : Tensor F (S ⊕ U) → ℝ) :
    (∃ g : Assignment H.f U, H.Joint z g ∧ ∀ A, g.point H.inc A ≤ p A) ↔
      ∀ w, H.measure z w ≤ (w.map (H.scores p)).prod := by
  refine Iff.trans ?_ (Assignment.exists_iff H.mono (H.test z) (H.scores p))
  constructor
  · rintro ⟨g, hg, hp⟩
    exact ⟨g, fun j => match j with
      | .inl (i, j) => hg i j
      | .inr A => hp A⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, fun i j => hg (.inl (i, j)), fun A => hg (.inr A)⟩

theorem test_family (a b : U → K0 E) (w : List (Test F S I U)) :
    ∃ d, Family (fun x => (w.map (H.test (fun i => a i + b i * x))).prod) d := by
  refine Family.list_prod (fun j x => H.test (fun i => a i + b i * x) j) ?_ w
  rintro (⟨i, j⟩|B)
  · obtain ⟨d, h⟩ := H.poly_pin j
    obtain ⟨e, h⟩ := h.affine (a i) (b i)
    exact h.place (Sum.map id (fun _ => i))
  · exact Family.constant _

def translate (z : U → K0 E) (x : K0 E) := fun i => z i + x

def Peak (z : U → K0 E) (x : K0 E) : Prop :=
  (∀ i, H.minimal (translate z x i)) ∧
  ∀ w y, y ∈ RingOf E → H.measure (translate z y) w ≤ H.measure (translate z x) w

theorem controls {z : U → K0 E} {x y : K0 E} (hx : H.Peak z x)
    (g : Assignment H.f U) (hg : H.Joint (translate z x) g) (hy : y ∈ RingOf E) :
    ∃ h : Assignment H.f U, H.Joint (translate z y) h ∧ ∀ A, h.point H.inc A ≤ g.point H.inc A := by
  refine (H.supports_iff _ _).mpr fun w => (hx.2 w y hy).trans ?_
  exact (H.supports_iff _ _).mp ⟨g, hg, fun _ => le_rfl⟩ w

variable [Fintype I] [Countable F]

theorem generic_peak (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) :
    ∀ᶠ c : E in cocountable, H.Peak z (C c) := by
  have := cocountable_countable E
  have := countable_tensor (K := F) (S := S ⊕ U)
  have hmin := eventually_all.mpr (fun i => H.generic_minimal (z i) (hz i))
  have hw (w : List (Test F S I U)) : ∀ᶠ c : E in cocountable,
      ∀ y ∈ RingOf E, H.measure (translate z y) w ≤ H.measure (translate z (C c)) w := by
    obtain ⟨d, hd⟩ := H.test_family z (fun _ => 1) w
    simp only [one_mul] at hd
    exact hd.assisted_max H.f H.mono
  exact hmin.and (eventually_countable_forall.mpr hw)

variable [Uncountable E]

private theorem model_exists (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) :
    ∃ (g : Assignment H.f U) (x : K0 E), x ∈ RingOf E ∧ H.Peak z x ∧ H.Joint (translate z x) g := by
  have := cocountable_neBot E
  obtain ⟨c, hc⟩ := (H.generic_peak z hz).exists
  obtain ⟨g, hg⟩ := H.joint_exists _ (fun i => (RingOf E).add_mem (hz i) (C_mem c))
  exact ⟨g, C c, C_mem c, hc, hg⟩

/-- A chosen joint evaluation. Only integral shifts are used. -/
def model (z : U → K0 E) : Assignment H.f U := by
  have : Nonempty (Assignment H.f U) :=
    ⟨(H.joint_exists (fun _ => 0) (fun _ => (RingOf E).zero_mem)).choose⟩
  exact Classical.epsilon (fun g => ∃ x ∈ RingOf E, H.Peak z x ∧ H.Joint (translate z x) g)

theorem model_peak (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) :
    ∃ x ∈ RingOf E, H.Peak z x ∧ H.Joint (translate z x) (H.model z) :=
  Classical.epsilon_spec (H.model_exists z hz)

def price (z : U → K0 E) := (H.model z).point H.inc

theorem price_controls (z : U → K0 E) (hz : ∀ i, z i ∈ RingOf E) {y : K0 E}
    (hy : y ∈ RingOf E) :
    ∃ g : Assignment H.f U, H.Joint (translate z y) g ∧ ∀ A, g.point H.inc A ≤ H.price z A := by
  obtain ⟨x, _, hx, hg⟩ := H.model_peak z hz
  exact H.controls hx _ hg hy

end Unification.OmegaNetworks.Compression.Valued.Problem
end
