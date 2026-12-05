import Unification.Collapse
import Unification.FeedbackBound
import Unification.InfiniteWhole

/-!
# The complexity engine: laws of one expansion-then-collapse cycle

The working substance of the complexity engine is a whole that is never read; the only
measurable quantity is the record a readout writes from it. This module assembles the laws of
one cycle on the simplest model, the binary state cube `Cube n` (`Unification.Collapse.Cube`),
from declarations that already exist in the library:

* records are written by a deterministic readout `rho` of a uniformly drawn cube state, as
  `FeedbackBound.codeReadoutJoint`;
* heat is priced by `Landauer.heat_ge_of_second_law` (Clausius inequality);
* the work a record can steer is bounded by `FeedbackBound.steering_advantage_le_info`;
* coupling is `Clocks.sameOrbit_equivalence` and `InfiniteWhole.TrilinearSync`.

Laws proved here:

1. `collapse_no_new_classes`: a map `sigma : R → R'` applied to a record never increases the
   number of record classes.
2. `expansion_preserves_record_info`: expanding `Cube n` to `Cube (n + k)` keeps the information
   the record carries about the state exactly, while the entropy of the state rises by
   `k log 2`.
3. `cycle_direction`: the composite law of one expansion-then-collapse cycle: the unread
   entropy `H - I` rises on expansion by exactly `k log 2`, record classes cannot increase on
   collapse, and a Clausius process that lowers the entropy of the record pays heat
   `k_B T · (entropy drop)` to the bath.
4. `carnot_efficiency` and `carnot_work_bound`: a rank-`r` record carries at most the fraction
   `r / n` of the entropy of a uniform `Cube n`, and steers at most that fraction of work.
5. `coupling_equivalence` and `coupling_equivalence_trilinear`: being coupled in phase is an
   equivalence relation on each of the two models stated.
-/


namespace Unification.ComplexityEngine

open Landauer FeedbackBound Collapse

open scoped BigOperators

noncomputable section

/-! ### The state cube, expanded -/

/-- Entropy of the uniform law on the state cube `Cube m`: `m log 2` (one bit per coordinate). -/
theorem shannonEntropy_uniform_cube (m : ℕ) :
    shannonEntropy (ProbDist.uniform : ProbDist (Cube m)) = (m : ℝ) * Real.log 2 := by
  rw [← ProbDist.uniformBits_eq_uniform, shannonEntropy_uniformBits]

/-- Projection of the expanded cube `Cube (n + k)` onto its first `n` bits. It forgets the `k`
    bits that an expansion created. -/
def cubeProject (n k : ℕ) : Cube (n + k) → Cube n := fun y i => y (Fin.castAdd k i)

/-- The `k` new bits of a state of the expanded cube `Cube (n + k)`. -/
def cubeTail (n k : ℕ) : Cube (n + k) → Cube k := fun y j => y (Fin.natAdd n j)

/-- Embedding of `Cube n` into the expanded cube `Cube (n + k)`, with the `k` new bits set to
    `false`. -/
def cubeExpand (n k : ℕ) : Cube n → Cube (n + k) :=
  fun x i => if h : (i : ℕ) < n then x ⟨i, h⟩ else false

/-- Reassembling a cube state and `k` new bits into a state of the expanded cube. -/
def cubeJoin (n k : ℕ) (x : Cube n) (t : Cube k) : Cube (n + k) :=
  fun i => if h : (i : ℕ) < n then x ⟨i, h⟩ else t ⟨i - n, by omega⟩

/-- A joined state read on one of the original `n` bits returns that bit of the cube state. -/
theorem cubeJoin_apply_of_lt {n k : ℕ} {x : Cube n} {t : Cube k} {i : Fin (n + k)}
    (h : (i : ℕ) < n) : cubeJoin n k x t i = x ⟨i, h⟩ :=
  dite_eq_left h

/-- A joined state read on one of the `k` new bits returns that bit of the new bits. -/
theorem cubeJoin_apply_of_ge {n k : ℕ} {x : Cube n} {t : Cube k} {i : Fin (n + k)}
    (h : ¬ (i : ℕ) < n) : cubeJoin n k x t i = t ⟨i - n, by omega⟩ :=
  dite_eq_right h

/-- Projecting an embedded state returns it unchanged: expansion followed by projection loses
    nothing of the original state. -/
theorem cubeProject_cubeExpand (n k : ℕ) (x : Cube n) : cubeProject n k (cubeExpand n k x) = x := by
  funext i
  show (if h : (i : ℕ) < n then x ⟨i, h⟩ else false) = x i
  exact dite_eq_left i.isLt

/-- Projecting a joined state returns the cube state it was built from. -/
theorem cubeProject_cubeJoin (n k : ℕ) (x : Cube n) (t : Cube k) :
    cubeProject n k (cubeJoin n k x t) = x := by
  funext i
  show cubeJoin n k x t (Fin.castAdd k i) = x i
  refine Eq.trans (cubeJoin_apply_of_lt (by simp)) ?_
  apply congrArg x
  apply Fin.ext
  show (Fin.castAdd k i : ℕ) = (i : ℕ)
  rfl

/-- The new bits of a joined state are the new bits it was built from. -/
theorem cubeTail_cubeJoin (n k : ℕ) (x : Cube n) (t : Cube k) :
    cubeTail n k (cubeJoin n k x t) = t := by
  funext j
  show cubeJoin n k x t (Fin.natAdd n j) = t j
  rw [cubeJoin_apply_of_ge (x := x) (t := t) (i := Fin.natAdd n j) (by
    show ¬ (n + (j : ℕ) < n)
    omega)]
  apply congrArg t
  apply Fin.ext
  simp

/-- The expanded cube `Cube (n + k)` is the original cube `Cube n` times the cube `Cube k` of
    new bits: a state is its projection followed by its new bits. -/
def cubeSplit (n k : ℕ) : Cube (n + k) ≃ Cube n × Cube k :=
  Equiv.mk (toFun := fun y => (cubeProject n k y, cubeTail n k y))
    (invFun := fun p => cubeJoin n k p.1 p.2)
    (left_inv := by
      intro y
      apply funext
      intro i
      show cubeJoin n k (cubeProject n k y) (cubeTail n k y) i = y i
      by_cases h : (i : ℕ) < n
      · refine Eq.trans (cubeJoin_apply_of_lt h) ?_
        apply congrArg y
        apply Fin.ext
        rfl
      · refine Eq.trans (cubeJoin_apply_of_ge (x := cubeProject n k y) (t := cubeTail n k y) h) ?_
        apply congrArg y
        apply Fin.ext
        show n + ((i : ℕ) - n) = (i : ℕ)
        omega)
    (right_inv := by
      intro p
      show (cubeProject n k (cubeJoin n k p.1 p.2), cubeTail n k (cubeJoin n k p.1 p.2)) = (p.1, p.2)
      rw [cubeProject_cubeJoin, cubeTail_cubeJoin])

/-- Summing over the expanded cube is summing over the original cube and the new bits. -/
theorem sum_cube_split (n k : ℕ) (F : Cube (n + k) → ℝ) :
    ∑ y : Cube (n + k), F y = ∑ p : Cube n × Cube k, F (cubeJoin n k p.1 p.2) :=
  Fintype.sum_equiv (cubeSplit n k) F (fun p => F (cubeJoin n k p.1 p.2))
    (fun y => by
      show F y = F ((cubeSplit n k).symm ((cubeSplit n k) y))
      rw [Equiv.symm_apply_apply])

/-- One over the size of the expanded cube, counted once per new-bit string, is one over the
    size of the original cube: `|Cube k| / |Cube (n + k)| = 1 / |Cube n|`. -/
theorem uniform_cube_inv_mul_card (n k : ℕ) :
    ((Fintype.card (Cube (n + k)) : ℕ) : ℝ)⁻¹ * ((Fintype.card (Cube k) : ℕ) : ℝ)
      = ((Fintype.card (Cube n) : ℕ) : ℝ)⁻¹ := by
  have hc : Fintype.card (Cube (n + k)) = Fintype.card (Cube n) * Fintype.card (Cube k) := by
    simp only [Cube, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_add]
  rw [hc]
  simp only [Cube, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, mul_inv_rev, mul_comm ((2 : ℝ) ^ k)⁻¹ ((2 : ℝ) ^ n)⁻¹, mul_assoc,
    inv_mul_cancel₀ ((pow_pos (by norm_num : (0 : ℝ) < 2) k).ne'), mul_one]

/-- **Expansion keeps the record distribution.** Let `rho` be a readout of `Cube n`. The record
    that `rho` writes from a uniformly drawn state of the expanded cube `Cube (n + k)` (read
    through the projection onto `Cube n`) has exactly the distribution of the record `rho`
    writes from a uniformly drawn state of `Cube n`. -/
theorem sndMarginal_codeReadoutJoint_uniform_cubeProject (n k : ℕ) {R : Type*} [Fintype R]
    [DecidableEq R] (rho : Cube n → R) :
    sndMarginal (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube (n + k))) (rho ∘ cubeProject n k)) =
      sndMarginal (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube n)) rho) := by
  classical
  ext r
  show (∑ y : Cube (n + k), (ProbDist.uniform : ProbDist (Cube (n + k))).prob y *
      (ProbDist.pointMass ((rho ∘ cubeProject n k) y)).prob r) =
    (∑ x : Cube n, (ProbDist.uniform : ProbDist (Cube n)).prob x * (ProbDist.pointMass (rho x)).prob r)
  rw [sum_cube_split n k, Fintype.sum_prod_type]
  dsimp only
  simp only [cubeProject_cubeJoin, Function.comp_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- the summand does not depend on the new bits: every joined state is equally likely
  have hu : ∀ y : Cube (n + k),
      (ProbDist.uniform : ProbDist (Cube (n + k))).prob y =
        ((Fintype.card (Cube (n + k)) : ℕ) : ℝ)⁻¹ := fun _ => rfl
  simp only [hu, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [show (ProbDist.uniform : ProbDist (Cube n)).prob x = ((Fintype.card (Cube n) : ℕ) : ℝ)⁻¹ from rfl]
  -- `|Cube k| / |Cube (n + k)| = 1 / |Cube n|`, multiplied through by the constant summand
  linear_combination ((ProbDist.pointMass (rho x)).prob r) * uniform_cube_inv_mul_card n k

/-! ### Records, and what expansion does to them -/

/-- Entropy of the record that the readout `rho` writes from a uniformly drawn state of
    `Cube n`. By `mutualInfo_codeReadoutJoint` it is also the information the record carries
    about the state. -/
def recordEntropy {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (rho : Cube n → R) : ℝ :=
  shannonEntropy (sndMarginal (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube n)) rho))

/-- Unread entropy of the cube under the readout `rho`: the entropy `H` of the state minus
    the information `I` the record carries about it. -/
def unreadEntropy {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R] (rho : Cube n → R) : ℝ :=
  shannonEntropy (ProbDist.uniform : ProbDist (Cube n))
    - mutualInfo (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube n)) rho)

/-- **Expansion preserves the record and raises the unread entropy.** For any readout `rho` of
    `Cube n`, reading the expanded cube `Cube (n + k)` through the projection onto `Cube n`:
    * writes a record with exactly the entropy the record had before the expansion, and (by
      `mutualInfo_codeReadoutJoint`) carrying exactly the same information about the state;
    * leaves the unread entropy `H - I` larger by exactly `k log 2`;
    * because the entropy of the uniform state rises by exactly `k log 2`. -/
theorem expansion_preserves_record_info (n k : ℕ) {R : Type*} [Fintype R] [DecidableEq R]
    (rho : Cube n → R) :
    recordEntropy (rho ∘ cubeProject n k) = recordEntropy rho ∧
      unreadEntropy (rho ∘ cubeProject n k) = unreadEntropy rho + (k : ℝ) * Real.log 2 ∧
      shannonEntropy (ProbDist.uniform : ProbDist (Cube (n + k))) =
        shannonEntropy (ProbDist.uniform : ProbDist (Cube n)) + (k : ℝ) * Real.log 2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold recordEntropy
    rw [sndMarginal_codeReadoutJoint_uniform_cubeProject n k rho]
  · unfold unreadEntropy
    rw [mutualInfo_codeReadoutJoint, mutualInfo_codeReadoutJoint,
      sndMarginal_codeReadoutJoint_uniform_cubeProject n k rho,
      shannonEntropy_uniform_cube (n + k), shannonEntropy_uniform_cube n]
    push_cast
    ring
  · rw [shannonEntropy_uniform_cube (n + k), shannonEntropy_uniform_cube n]
    push_cast
    ring

/-! ### Collapse -/

/-- **Collapse creates no new classes.** However a record is further collapsed (`rho : S → R`
    followed by `sigma : R → R'`), the collapsed record takes no more distinct values than
    the record `rho` wrote. The statement holds for any choice of `Fintype` instance on the two
    ranges. -/
theorem collapse_no_new_classes {S R R' : Type*} [Fintype S] [Fintype R] [Fintype R']
    (rho : S → R) (sigma : R → R')
    [Fintype (Set.range rho)] [Fintype (Set.range (sigma ∘ rho))] :
    Fintype.card (Set.range (sigma ∘ rho)) ≤ Fintype.card (Set.range rho) := by
  classical
  have hsub : Set.range (sigma ∘ rho) ⊆ sigma '' Set.range rho := by
    rintro _ ⟨x, rfl⟩
    exact ⟨rho x, ⟨x, rfl⟩, rfl⟩
  -- an image is no larger than its source, for any `Fintype` instances on the two sets
  have himage := Set.ncard_image_le (f := sigma) (s := Set.range rho) (Set.finite_range rho)
  rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard] at himage
  exact (Set.card_le_card hsub).trans himage

/-- One expansion-then-collapse cycle of the complexity engine on the state cube. The readout
    `rho` writes the record before the expansion; the expanded state is read through the
    projection, so the record is unchanged; the collapse map `sigma` merges record classes;
    and the Clausius process `proc` carries out the relaxation of the collapsed record,
    starting from the class distribution the collapse produces. -/
structure ExpansionCollapseCycle (n k : ℕ) (R R' : Type*) [Fintype R] [Fintype R']
    [DecidableEq R] [DecidableEq R'] (bath : ThermalBath) where
  /-- Readout writing the record from a state of `Cube n`. -/
  rho : Cube n → R
  /-- Collapse map merging record classes. -/
  sigma : R → R'
  /-- Clausius transition realising the relaxation of the collapsed record. -/
  proc : ThermodynamicProcess (Ω := R') bath
  /-- The transition starts from the record-class distribution the collapse produces. -/
  proc_initial : proc.initial =
    sndMarginal (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube n)) (sigma ∘ rho))

/-- **Direction of one cycle** (the main law). On a single expansion-then-collapse cycle:
    * the unread entropy `H - I` rises on the expansion by exactly `k log 2`;
    * the collapse cannot increase the number of record classes;
    * any Clausius process that lowers the entropy of the record (the entropy drop is positive)
      delivers heat at least `k_B T · (entropy drop)` to the bath, and so delivers strictly
      positive heat. The cycle has a direction: entropy flows into the unread state on
      expansion, and returning the record to a lower-entropy state is paid for in heat.
    Scope of the heat clause: `proc` is the record's own entropy-lowering relaxation with no
    access to the source (a reset of an unknown record, Landauer). A correlated WRITE (copying
    from a source still available) raises the record's information at zero modelled heat and can
    be undone reversibly (`WriteRate`'s copy theorem; Sagawa and Ueda 2009). It is
    not covered by this clause and must not be charged twice. The full cycle is expand, write,
    reset. -/
theorem cycle_direction (n k : ℕ) {R R' : Type*} [Fintype R] [Fintype R'] [DecidableEq R]
    [DecidableEq R'] {bath : ThermalBath} (c : ExpansionCollapseCycle n k R R' bath) :
    unreadEntropy (c.rho ∘ cubeProject n k) = unreadEntropy c.rho + (k : ℝ) * Real.log 2 ∧
      Fintype.card (Set.range (c.sigma ∘ c.rho)) ≤ Fintype.card (Set.range c.rho) ∧
      (0 < shannonEntropy c.proc.initial - shannonEntropy c.proc.final →
        bath.kT * (shannonEntropy c.proc.initial - shannonEntropy c.proc.final) ≤ c.proc.heat ∧
          0 < c.proc.heat) := by
  refine ⟨(expansion_preserves_record_info n k c.rho).2.1, collapse_no_new_classes c.rho c.sigma, ?_⟩
  intro hdrop
  have hQ := heat_ge_of_second_law c.proc
  exact ⟨hQ, lt_of_lt_of_le (mul_pos bath.kT_pos hdrop) hQ⟩

/-! ### Carnot bound -/

/-- **Carnot bound for a rank-`r` record.** For a uniformly drawn state `X` of `Cube n`
    (`n ≠ 0`) and any readout `rho : Cube n → (Fin r → Bool)`, the fraction of the state's
    entropy that the record carries is at most `r / n`: a record of `r` bits carries at most
    `r log 2` nats of the `n log 2` available. -/
theorem carnot_efficiency (n r : ℕ) [NeZero n] (rho : Cube n → (Fin r → Bool)) :
    mutualInfo (codeReadoutJoint (ProbDist.uniform : ProbDist (Cube n)) rho) /
        shannonEntropy (ProbDist.uniform : ProbDist (Cube n)) ≤ (r : ℝ) / (n : ℝ) := by
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpos : 0 < shannonEntropy (ProbDist.uniform : ProbDist (Cube n)) := by
    rw [shannonEntropy_uniform_cube n]
    exact mul_pos (Nat.cast_pos.mpr hnpos) (Real.log_pos one_lt_two)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnpos.ne'
  rw [div_le_iff₀ hpos, shannonEntropy_uniform_cube n, div_eq_mul_inv]
  refine (mutualInfo_le_codeBits _).trans_eq ?_
  linear_combination (-(r : ℝ) * Real.log 2) * mul_inv_cancel₀ hn

/-- **Work form of the Carnot bound.** In any `Hinge.H2Coherent` system whose whole is the
    uniform cube `Cube n`, the extractable-work advantage that a closed-loop process gains
    over its open-loop ceiling `-ΔF` is at most `k_B T · H(X) · (codeBits / n)`: the record can
    steer at most the fraction `codeBits / n` of `k_B T` times the entropy of the state. This
    is `steering_advantage_le_info` with its information bound rewritten as a fraction of the
    state entropy `n log 2`. -/
theorem carnot_work_bound {Cell State Shadow B K : Type*}
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    {n : ℕ} [NeZero n]
    {system : Hinge.IntelligentSystem Cell State Shadow}
    (hc : Hinge.H2Coherent system B K)
    (closed replay : FeedbackProcess (X := Cube n) (M := Fin hc.codeBits → Bool) hc.bath)
    (hE₀ : replay.E₀ = closed.E₀) (hE₁ : replay.E₁ = closed.E₁)
    (replayDist : ProbDist (Fin hc.codeBits → Bool))
    (hReplay : replay.joint = (WriteFluctuation.gibbs hc.bath replay.E₀).prod replayDist) :
    closed.meanWorkExt - (-closed.deltaF) ≤
      hc.bath.kT * shannonEntropy (ProbDist.uniform : ProbDist (Cube n)) *
        ((hc.codeBits : ℝ) / (n : ℝ)) := by
  -- `Cube n` is nonempty for every `n` (the all-false state), which `steering_advantage_le_info`
  -- needs of the whole; `gibbs` is `WriteFluctuation.gibbs`, as in that theorem's statement.
  have : Nonempty (Cube n) := ⟨fun _ => false⟩
  have h := steering_advantage_le_info hc closed replay hE₀ hE₁ replayDist hReplay
  dsimp only at h
  obtain ⟨-, -, hadv, hbits⟩ := h
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  calc closed.meanWorkExt - (-closed.deltaF)
      ≤ hc.bath.kT * mutualInfo (closed.joint.mapEquiv (Equiv.prodComm _ _)) := hadv
    _ ≤ (hc.codeBits : ℝ) * (hc.bath.kT * Real.log 2) := hbits
    _ = hc.bath.kT * shannonEntropy (ProbDist.uniform : ProbDist (Cube n)) *
          ((hc.codeBits : ℝ) / (n : ℝ)) := by
      rw [shannonEntropy_uniform_cube n, div_eq_mul_inv]
      linear_combination
        (-(hc.codeBits : ℝ) * hc.bath.kT * Real.log 2) * mul_inv_cancel₀ hn

/-! ### L0: coupling is an equivalence on the models -/

/-- **Coupling in phase is an equivalence on the clock model** (`Unification.Clocks`). The
    model: parts indexed by a type `ι`, pair data `X : ι → ι → K` over a field `K`, and a
    clock-origin shift `u : ι → Kˣ` acting by `X i j ↦ u i * X i j * (u j)⁻¹`. Two pair-data
    arrays are coupled when they differ only by such a shift (`Clocks.SameOrbit`), so they
    agree on every loop product. Being coupled is reflexive, symmetric and transitive. -/
theorem coupling_equivalence {ι K : Type*} [Field K] :
    Equivalence (Clocks.SameOrbit (ι := ι) (K := K)) :=
  Clocks.sameOrbit_equivalence

/-- Two trilinear wholes on the same three real vector spaces are coupled when there is a
    synchronisation between them: invertible linear maps, one per leg, carrying one law
    identically onto the other (`InfiniteWhole.TrilinearSync`). -/
def TrilinearCoupled {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L₁ L₂ : InfiniteWhole.TrilinearLaw U V W) : Prop :=
  Nonempty (InfiniteWhole.TrilinearSync L₁ L₂)

/-- **Coupling in phase is an equivalence on the trilinear model**
    (`Unification.InfiniteWhole`, part J7). The model: trilinear laws `U × V × W → ℝ` on real
    vector spaces, coupled by per-leg invertible linear maps. The identity synchronisation,
    the inverse synchronisation and composition of synchronisations give reflexivity,
    symmetry and transitivity; composition is `TrilinearSync.trans`. -/
theorem coupling_equivalence_trilinear {U V W : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] :
    Equivalence (TrilinearCoupled (U := U) (V := V) (W := W)) :=
  ⟨fun L => ⟨InfiniteWhole.TrilinearSync.refl L⟩,
   fun h => h.elim fun s => ⟨s.symm⟩,
   fun h₁ h₂ => h₁.elim fun s₁ => h₂.elim fun s₂ => ⟨s₁.trans s₂⟩⟩

end

end Unification.ComplexityEngine

#print axioms Unification.ComplexityEngine.shannonEntropy_uniform_cube
#print axioms Unification.ComplexityEngine.cubeProject_cubeExpand
#print axioms Unification.ComplexityEngine.cubeJoin_apply_of_lt
#print axioms Unification.ComplexityEngine.cubeJoin_apply_of_ge
#print axioms Unification.ComplexityEngine.cubeProject_cubeJoin
#print axioms Unification.ComplexityEngine.cubeTail_cubeJoin
#print axioms Unification.ComplexityEngine.sum_cube_split
#print axioms Unification.ComplexityEngine.uniform_cube_inv_mul_card
#print axioms Unification.ComplexityEngine.sndMarginal_codeReadoutJoint_uniform_cubeProject
#print axioms Unification.ComplexityEngine.expansion_preserves_record_info
#print axioms Unification.ComplexityEngine.collapse_no_new_classes
#print axioms Unification.ComplexityEngine.cycle_direction
#print axioms Unification.ComplexityEngine.carnot_efficiency
#print axioms Unification.ComplexityEngine.carnot_work_bound
#print axioms Unification.ComplexityEngine.coupling_equivalence
#print axioms Unification.ComplexityEngine.coupling_equivalence_trilinear
