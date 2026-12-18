-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the circuit exponent and finite tests.
import Unification.OmegaNetworks.CompressPrices
import Unification.OmegaNetworks.Exponent
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Field extension and finite tests for a shared price

A strict saving persists over the algebraic closure. To obtain an exact
shared price there, it suffices to solve every finite family of inequalities
with arbitrarily small positive slack. The implication from failure of those
finite tests to an exponent lower bound is an explicit hypothesis.
-/

namespace Unification.OmegaNetworks

open OmegaUpper

/-- Mapping the coefficients of each square decomposition preserves its rank bound. -/
theorem Circuit.omega_le_of_algebra (F K : Type*) [Field F] [Field K] [Algebra F K] :
    Circuit.omega K ≤ Circuit.omega F := by
  rw [omega_eq_separatedOmega, omega_eq_separatedOmega]
  by_contra! bad
  obtain ⟨n, r, hn, ⟨a, b, c, eq⟩, hs⟩ := separatedOmega_lt_iff_rank.mp bad
  apply lt_irrefl (separatedOmega K)
  refine separatedOmega_lt_iff_rank.mpr ⟨n, r, hn, ?_, hs⟩
  let f := algebraMap F K
  refine ⟨fun i x => f (a i x), fun i y => f (b i y), fun i z => f (c i z), fun x y z => ?_⟩
  simpa only [map_sum, map_mul, apply_ite f, map_zero, map_one] using congrArg f (eq x y z)

namespace Compression.Prices

open Spectral Filter Topology

variable {F : Type} [Field F]

/-- Passing all finite tests with arbitrarily small slack suffices. -/
private theorem finite_slack {S I J : Type} [Fintype S] [Nonempty S]
    (f : Tensor F S →+* ℝ) (hf : Monotone f)
    (A : I → J → Tensor F (S ⊕ Unit)) (p : I → ℝ)
    (h : ∀ (L : Finset I) (ε : ℝ), 0 < ε →
      ∃ g : Tensor F (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
        ∀ i ∈ L, ∀ j, g (A i j) ≤ p i + ε) :
    ∃ g : Tensor F (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
      ∀ i j, g (A i j) ≤ p i := by
  classical
  let X (i : I × J) := A i.1 i.2
  let P (i : I × J) := p i.1
  have test (w : List (I × J)) (T : Tensor F S) (ht : Tensor.pad Unit T ≤ (w.map X).prod) :
      f T ≤ (w.map P).prod := by
    let L := (w.map Prod.fst).toFinset
    let q (ε : ℝ) := (w.map (fun i => P i + ε)).prod
    have hm (ε : ℝ) (hε : 0 < ε) : f T ≤ q ε := by
      obtain ⟨g, hg, he, hb⟩ := h L ε hε
      have hw (u : List (I × J)) (hu : ∀ i ∈ u, i.1 ∈ L) :
          g (u.map X).prod ≤ (u.map (fun i => P i + ε)).prod := by
        induction u with
        | nil => simp
        | cons i u ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [g.map_mul]
          have hn (B : Tensor F (S ⊕ Unit)) : 0 ≤ g B := by simpa using hg (Tensor.zero_le B)
          have hl := hb i.1 (hu i (by simp)) i.2
          exact mul_le_mul hl (ih (fun a ha => hu a (by simp [ha]))) (hn _) ((hn _).trans hl)
      exact ((he _).symm.trans_le (hg ht)).trans
        (hw w fun i hi => List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
    have hc : Continuous q := by
      unfold q
      fun_prop
    have hh : f T ≤ q 0 := ge_of_tendsto (hc.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)) (eventually_mem_nhdsWithin.mono hm)
    simpa only [q, add_zero] using hh
  obtain ⟨g, hg, he, hb⟩ := (Tensor.extension_iff f hf X P).mpr test
  exact ⟨g, hg, he, fun i j => hb (i, j)⟩

/-- Only finitely many families must be bounded at once. The same extension
must work for every allowed parameter of each selected family. -/
def FiniteTests (F : Type) [Field F] : Prop :=
  ∀ (S I : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (f : Tensor F S →+* ℝ), Monotone f →
    ∀ (B : Finset F) (X : I → S ⊕ Unit → Type) [∀ i s, Fintype (X i s)]
      (P : ∀ i, (∀ s, X i s) → Polynomial F) (p : I → ℝ),
      (∀ s ∉ B, ∀ w : List I, ∀ T, Tensor.pad Unit T ≤
        (w.map (fun i => evalFamily (X i) (P i) s)).prod → f T ≤ (w.map p).prod) →
      ∀ (L : Finset I) (ε : ℝ), 0 < ε →
        ∃ g : Tensor F (S ⊕ Unit) →+* ℝ, Monotone g ∧ (∀ T, g (Tensor.pad Unit T) = f T) ∧
          ∀ i ∈ L, ∀ s ∉ B, g (evalFamily (X i) (P i) s) ≤ p i + ε

/-- The finite tests with slack characterize a shared price. -/
theorem sharedPrice_iff_finiteTests : SharedPrice F ↔ FiniteTests F := by
  constructor
  · intro h S I _ _ _ f hf B X _ P p test L ε hε
    obtain ⟨g, hg, he, hb⟩ := h S I f hf B X P p test
    exact ⟨g, hg, he, fun i _ s hs => (hb i s hs).trans (le_add_of_nonneg_right hε.le)⟩
  · intro h S I _ _ _ f hf B X _ P p test
    obtain ⟨g, hg, he, hb⟩ := finite_slack f hf
      (fun i (s : {z : F // z ∉ B}) => evalFamily (X i) (P i) s.val) p (by
        intro L ε hε
        obtain ⟨g, hg, he, hb⟩ := h S I f hf B X P p test L ε hε
        exact ⟨g, hg, he, fun i hi s => hb i hi s.val s.property⟩)
    exact ⟨g, hg, he, fun i s hs => hb i ⟨s, hs⟩⟩

/-- A sufficient remaining lower bound on countably infinite algebraically closed fields. -/
def ContactBound : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Infinite K] [Countable K],
    ¬ FiniteTests K → 9 / 4 ≤ Circuit.omega K

/-- Given the contact bound, a finite field with a saving has a shared
price over its algebraic closure. -/
theorem ContactBound.sharedPrice [Finite F] (contact : ContactBound)
    (saving : Circuit.omega F < 9 / 4) : SharedPrice (AlgebraicClosure F) := by
  let K := AlgebraicClosure F
  have : Countable K := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max F K).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  apply sharedPrice_iff_finiteTests.mpr
  by_contra fail
  exact ((Circuit.omega_le_of_algebra F K).trans_lt saving).not_ge (contact K fail)

end Compression.Prices
end Unification.OmegaNetworks
