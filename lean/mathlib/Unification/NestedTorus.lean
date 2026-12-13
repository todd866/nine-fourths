import Unification.PrimePhaseCycles
import Unification.Spine.Torus
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Nested clocks on a torus

**Unproved bridge.** For rationally independent frequencies, limiting continuous-time
averages of continuous observables are independent of the starting phase.

A clock counts turns modulo one. Each independent integer relation between frequencies
removes one direction of motion. Such a relation is a lock. The orbit from zero stays
in the subtorus defined by the locks, and the starting phase selects its translate.
A nontrivial integer-linear phase reading is conserved for all time exactly when
its coefficients form a nonzero lock.

**BRIDGE** (Kronecker–Weyl). A continuous linear flow fills its orbit closure uniformly.
From zero the closure is the subtorus cut out by all integer locks, of dimension equal
to the rational rank of the frequencies. From another start the ergodic component is
the corresponding translate.

**BRIDGE** (arithmetic). In a number-field tower, primes above a rational prime describe
how that clock splits one level up. For a Galois extension of the rationals, Artin
factorization expresses its Dedekind zeta function as the Riemann zeta function times
the nontrivial Artin L-functions, each raised to its character degree. At unramified
primes the Frobenius class records the splitting law and Chebotarev gives its density.

**THESIS**. A living system might maintain a hierarchy of clocks, with a historically
chosen set of locks contributing to its identity.

## REPORT

**THEOREM**. The rational span of the integer locks is the kernel of the frequency map.
Its dimension plus the frequency rank counts all clocks. An independent layer has full
rank and zero lock lattice, including every finite family of distinct prime logarithms.
For two internally independent layers the rank loss is the dimension of their shared span.
Counting an arbitrary independent subset of the relations would only bound that loss. For any
finite tower in which each layer is internally rationally independent, the losses add
when each layer is compared with the span of all earlier ones.
Lock phases are conserved on the circle and distinguish the subtori through zero.

The proofs use `Fintype.linearCombination`, `IsLocalization.exist_integer_multiples_of_finite`,
`LinearMap.finrank_range_add_finrank_ker`, `Submodule.finrank_sup_add_finrank_inf_eq`,
`PrimePhaseCycles.modeEnergy_linearIndependent` and `AddCircle.coe_eq_zero_iff`.
The orbit-closure identification, equidistribution and number-field interpretation are
**BRIDGE**. All dimension statements here concern finite rational spans.
-/

namespace Unification.NestedTorus

open scoped BigOperators
open Submodule

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- **DEFINITION**. The rank counts independent frequencies. -/
def frequencyRank (ω : ι → ℝ) : ℕ :=
  Module.finrank ℚ (span ℚ (Set.range ω))

/-- **DEFINITION**. Integer combinations of frequencies whose sum is zero. -/
def lockLattice (ω : ι → ℝ) : Submodule ℤ (ι → ℤ) :=
  LinearMap.ker (Fintype.linearCombination ℤ ω)

/-- **DEFINITION**. The same integer locks viewed as generators over the rationals. -/
def lockSpan (ω : ι → ℝ) : Submodule ℚ (ι → ℚ) :=
  span ℚ (Set.range fun k : lockLattice ω => fun i => (k.val i : ℚ))

private theorem cast_lock_iff (ω : ι → ℝ) (k : ι → ℤ) :
    (fun i => (k i : ℚ)) ∈ LinearMap.ker (Fintype.linearCombination ℚ ω) ↔
      k ∈ lockLattice ω := by
  simp [lockLattice, LinearMap.mem_ker, Fintype.linearCombination_apply, Algebra.smul_def]

/-- **THEOREM**. Clearing a common denominator turns every rational relation into a lock. -/
theorem lockSpan_eq_ker (ω : ι → ℝ) :
    lockSpan ω = LinearMap.ker (Fintype.linearCombination ℚ ω) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact (cast_lock_iff ω k).mpr k.property
  · intro q hq
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose k hk using hd
    have hdq : (fun i => (k i : ℚ)) = ((d.val : ℚ) • q) := by
      funext i
      simpa [zsmul_eq_mul] using hk i
    have hkLock : k ∈ lockLattice ω :=
      (cast_lock_iff ω k).mp (hdq ▸ Submodule.smul_mem _ _ hq)
    have hd0 : (d.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero d
    apply ((lockSpan ω).smul_mem_iff hd0).mp
    rw [← hdq]
    exact subset_span ⟨⟨k, hkLock⟩, rfl⟩

/-- **THEOREM**. Each independent lock removes exactly one frequency direction. -/
theorem frequencyRank_add_lockRank (ω : ι → ℝ) :
    frequencyRank ω + Module.finrank ℚ (lockSpan ω) = Fintype.card ι := by
  rw [frequencyRank, ← Fintype.range_linearCombination, lockSpan_eq_ker]
  simpa using (Fintype.linearCombination ℚ ω).finrank_range_add_finrank_ker

/-- **THEOREM**. A single independent layer has no integer locks and has full rank. -/
theorem independent_layer {ω : ι → ℝ} (h : LinearIndependent ℚ ω) :
    lockLattice ω = ⊥ ∧ frequencyRank ω = Fintype.card ι := by
  have hi : LinearIndependent ℤ ω := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr h
  exact ⟨LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hi),
    finrank_span_eq_card h⟩

omit [Fintype ι] in
/-- **THEOREM**. Any finite family of distinct prime logarithms gives an independent layer. -/
theorem primeLog_independent (p : ι → Nat.Primes) (hp : Function.Injective p) :
    LinearIndependent ℚ (fun i => Real.log (p i : ℕ)) :=
  PrimePhaseCycles.modeEnergy_linearIndependent.comp p hp

/-- **THEOREM**. For internally independent layers, each shared rational direction
represents one independent cross-layer lock. A basis of the intersection counts all of them. -/
theorem nested_rank {a b m : ℕ} {u : Fin a → ℝ} {v : Fin b → ℝ}
    (hu : LinearIndependent ℚ u) (hv : LinearIndependent ℚ v)
    (hm : Module.finrank ℚ (span ℚ (Set.range u) ⊓ span ℚ (Set.range v) : Submodule ℚ ℝ) = m) :
    frequencyRank (Sum.elim u v) = a + b - m := by
  let := FiniteDimensional.span_of_finite ℚ (Set.finite_range u)
  let := FiniteDimensional.span_of_finite ℚ (Set.finite_range v)
  have h := finrank_sup_add_finrank_inf_eq (span ℚ (Set.range u)) (span ℚ (Set.range v))
  rw [hm, finrank_span_eq_card hu, finrank_span_eq_card hv, Fintype.card_fin,
    Fintype.card_fin] at h
  rw [frequencyRank, Set.Sum.elim_range, span_union]
  omega

/-- **DEFINITION**. The rational directions available after the first `j` layers. -/
def prefixSpan (layers : ℕ → Finset ℝ) (j : ℕ) : Submodule ℚ ℝ :=
  span ℚ (((Finset.range j).biUnion layers : Finset ℝ) : Set ℝ)

/-- **THEOREM**. At each stage count the overlap with *all* earlier layers. Adding those
losses back to the final rank recovers the total number of clocks in the independent layers. -/
theorem nested_rank_tower (layers : ℕ → Finset ℝ) (K : ℕ)
    (hind : ∀ j < K, LinearIndepOn ℚ id (layers j : Set ℝ)) :
    Module.finrank ℚ (prefixSpan layers K) +
      ∑ j ∈ Finset.range K, Module.finrank ℚ
        (span ℚ (layers j : Set ℝ) ⊓ prefixSpan layers j : Submodule ℚ ℝ) =
      ∑ j ∈ Finset.range K, (layers j).card := by
  induction K with
  | zero =>
    have empty : prefixSpan layers 0 = ⊥ := by simp [prefixSpan]
    rw [empty]
    simp
  | succ K ih =>
    have prev := ih fun j hj => hind j (Nat.lt_succ_of_lt hj)
    have step : prefixSpan layers (K + 1) = span ℚ (layers K : Set ℝ) ⊔ prefixSpan layers K := by
      simp only [prefixSpan, Finset.range_add_one, Finset.biUnion_insert, Finset.coe_union, span_union]
    let := FiniteDimensional.span_of_finite ℚ (layers K).finite_toSet
    let : FiniteDimensional ℚ (prefixSpan layers K) :=
      FiniteDimensional.span_of_finite ℚ ((Finset.range K).biUnion layers).finite_toSet
    have rank := finrank_sup_add_finrank_inf_eq (span ℚ (layers K : Set ℝ)) (prefixSpan layers K)
    rw [← step, finrank_span_finset_eq_card (hind K (Nat.lt_succ_self K))] at rank
    simp only [Finset.sum_range_succ]
    omega

/-- **DEFINITION**. Real time advances each clock by its frequency in turns per unit time. -/
def flow (ω : ι → ℝ) (t : ℝ) : ι → AddCircle (1 : ℝ) := fun i => ↑(t * ω i)

/-- **DEFINITION**. Phases annihilated modulo one by every integer lock. In real
representatives this requires the weighted sum to be an integer. -/
abbrev lockSubtorus (L : Submodule ℤ (ι → ℤ)) : Set (ι → AddCircle (1 : ℝ)) :=
  Spine.Torus.annihilator L

/-- The lock subtorus of an integer lattice is its unit-torus annihilator. -/
theorem lockSubtorus_eq_annihilator (L : Submodule ℤ (ι → ℤ)) :
    lockSubtorus L = Spine.Torus.annihilator L := rfl

private theorem phase_flow (ω : ι → ℝ) (k : ι → ℤ) (t : ℝ) :
    ∑ i, k i • flow ω t i =
      ((t * Fintype.linearCombination ℤ ω k : ℝ) : AddCircle (1 : ℝ)) := by
  let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change ∑ i, k i • π (t * ω i) = π _
  rw [Fintype.linearCombination_apply, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]

/-- **THEOREM**. The orbit from zero stays in the subtorus selected by its locks. -/
theorem flow_mem_lockSubtorus (ω : ι → ℝ) (t : ℝ) : flow ω t ∈ lockSubtorus (lockLattice ω) := by
  intro k hk
  unfold Spine.Torus.χ
  rw [phase_flow, (show Fintype.linearCombination ℤ ω k = 0 from hk), mul_zero, AddCircle.coe_zero]

/-- **THEOREM**. Starting at any phase preserves its initial reading on each lock. -/
theorem lock_phase_conserved (ω : ι → ℝ) (θ : ι → AddCircle (1 : ℝ))
    (k : ι → ℤ) (hk : k ∈ lockLattice ω) (t : ℝ) :
    ∑ i, k i • (θ i + flow ω t i) = ∑ i, k i • θ i := by
  have h : ∑ i, k i • flow ω t i = 0 := flow_mem_lockSubtorus ω t k hk
  simp only [smul_add, Finset.sum_add_distrib, h, add_zero]

/-- **THEOREM**. A vector outside the lock lattice reads a half-turn at some time.
Thus testing phases on the subtorus recovers every integer lock. -/
theorem mem_lock_iff_annihilates (ω : ι → ℝ) (k : ι → ℤ) :
    k ∈ lockLattice ω ↔ ∀ θ ∈ lockSubtorus (lockLattice ω), ∑ i, k i • θ i = 0 := by
  refine ⟨fun hk _ hθ => hθ k hk, fun h => ?_⟩
  by_contra hk
  have hn : Fintype.linearCombination ℤ ω k ≠ 0 := hk
  let t := (1 / 2 : ℝ) / Fintype.linearCombination ℤ ω k
  have he := h _ (flow_mem_lockSubtorus ω t)
  rw [phase_flow, div_mul_cancel₀ _ hn, AddCircle.coe_eq_zero_iff] at he
  obtain ⟨z, hz⟩ := he
  rw [zsmul_eq_mul, mul_one] at hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hz1 : (z : ℝ) < 1 := by linarith
  have hpos : 0 < z := by exact_mod_cast hz0
  have hlt : z < 1 := by exact_mod_cast hz1
  omega

/-- **THEOREM**. Different frequency lock lattices select different subtori, even at equal rank. -/
theorem lockSubtorus_eq_iff (u v : ι → ℝ) :
    lockSubtorus (lockLattice u) = lockSubtorus (lockLattice v) ↔ lockLattice u = lockLattice v := by
  refine ⟨fun h => ?_, congrArg lockSubtorus⟩
  ext k
  rw [mem_lock_iff_annihilates, mem_lock_iff_annihilates, h]

#print axioms cast_lock_iff
#print axioms lockSpan_eq_ker
#print axioms frequencyRank_add_lockRank
#print axioms independent_layer
#print axioms primeLog_independent
#print axioms nested_rank
#print axioms nested_rank_tower
#print axioms phase_flow
#print axioms lockSubtorus_eq_annihilator
#print axioms flow_mem_lockSubtorus
#print axioms lock_phase_conserved
#print axioms mem_lock_iff_annihilates
#print axioms lockSubtorus_eq_iff

end

end Unification.NestedTorus
