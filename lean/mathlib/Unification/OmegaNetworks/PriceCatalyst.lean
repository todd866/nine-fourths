-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local tensor and price definitions.
import Unification.OmegaNetworks.PriceElimination
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Quot
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

namespace Unification.OmegaNetworks.States

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

theorem state_natCast {T : S} {k : ℕ} {f : S → ℝ}
    (hf : f ∈ stateSet T k) (n : ℕ) : f (n : S) = (n : ℝ) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using hf.1
  | succ n ih =>
    rw [Nat.cast_succ, hf.2.2.1, ih, hf.2.1, Nat.cast_succ]

/-- The coordinate box uses ordinary rank only as a finite upper bound. -/
def coordinateBox (R : S → ℕ) : Set (S → ℝ) :=
  {f | ∀ s, f s ∈ Icc 0 (R s : ℝ)}

omit [CommSemiring S] [PartialOrder S] in
theorem coordinateBox_isCompact (R : S → ℕ) : IsCompact (coordinateBox R) :=
  isCompact_pi_infinite fun _ => isCompact_Icc

theorem stateSet_subset_coordinateBox (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    stateSet T k ⊆ coordinateBox R := by
  intro f hf s
  constructor
  · simpa only [hf.1] using hf.2.2.2.1 (hzero s)
  · simpa only [state_natCast hf] using hf.2.2.2.1 (hR s)

theorem stateSet_isCompact (T : S) (k : ℕ) (R : S → ℕ)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    IsCompact (stateSet T k) :=
  (coordinateBox_isCompact R).of_isClosed_subset (stateSet_isClosed T k)
    (stateSet_subset_coordinateBox T k R hzero hR)

/-- Compactness gives an actual finite subsystem when no state exists. -/
theorem finite_inconsistent_subsystem (T : S) (k : ℕ) (R : S → ℕ)
    (hnone : stateSet T k = ∅) :
    ∃ F : Finset (StateConstraint S),
      ¬ ∃ f ∈ coordinateBox R, ∀ c ∈ F, c.Holds T k f := by
  have hempty : (coordinateBox R ∩
      ⋂ c : StateConstraint S, {f | c.Holds T k f}) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro f ⟨_, hf⟩
    have hstate : f ∈ stateSet T k := (mem_stateSet_iff T k f).mpr
      (by simpa only [mem_iInter, mem_ofPred_eq] using hf)
    rw [hnone] at hstate
    exact hstate
  obtain ⟨F, hF⟩ := (coordinateBox_isCompact R).elim_finite_subfamily_closed
    (fun c : StateConstraint S => {f | c.Holds T k f})
    (fun c => c.isClosed T k) (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  refine ⟨F, ?_⟩
  rintro ⟨f, hf, hconstraints⟩
  have hmem : f ∈ coordinateBox R ∩
      ⋂ c ∈ F, {f | c.Holds T k f} :=
    ⟨hf, by simpa only [mem_iInter, mem_ofPred_eq] using hconstraints⟩
  exact Set.disjoint_left.mp hF hmem.1 hmem.2

end Unification.OmegaNetworks.States

/-! The compactness obstruction can be restricted to finitely many coordinates,
including the unit. Outside those coordinates, zero is a valid box coordinate.
This is the concrete finite-dimensional input to rational linear elimination. -/

namespace Unification.OmegaNetworks.States

open Set

variable {S : Type*} [CommSemiring S] [PartialOrder S]

noncomputable def StateConstraint.coordinates (T : S) : StateConstraint S → Finset S := by
  classical
  exact fun c => match c with
    | .zero => {0}
    | .one => {1}
    | .add x y => {x + y, x, y}
    | .order x y _ => {x, y}
    | .detect s => {T * s, s}

theorem StateConstraint.holds_congr (T : S) (k : ℕ) (c : StateConstraint S)
    {f g : S → ℝ} (h : ∀ x ∈ c.coordinates T, f x = g x) :
    c.Holds T k f ↔ c.Holds T k g := by
  classical
  cases c with
  | zero => simp only [StateConstraint.Holds, h 0 (by simp [StateConstraint.coordinates])]
  | one => simp only [StateConstraint.Holds, h 1 (by simp [StateConstraint.coordinates])]
  | add x y =>
    simp only [StateConstraint.Holds, h (x + y) (by simp [StateConstraint.coordinates]),
      h x (by simp [StateConstraint.coordinates]), h y (by simp [StateConstraint.coordinates])]
  | order x y hxy =>
    simp only [StateConstraint.Holds, h x (by simp [StateConstraint.coordinates]),
      h y (by simp [StateConstraint.coordinates])]
  | detect s =>
    simp only [StateConstraint.Holds, h (T * s) (by simp [StateConstraint.coordinates]),
      h s (by simp [StateConstraint.coordinates])]

/-- A finite obstruction includes only these coordinate bounds. No infinite
system is passed silently to the finite rational cone theorem. -/
theorem finite_coordinate_obstruction (T : S) (k : ℕ) (R : S → ℕ)
    (hnone : stateSet T k = ∅) :
    ∃ (F : Finset (StateConstraint S)) (U : Finset S),
      0 ∈ U ∧ 1 ∈ U ∧
      (∀ c ∈ F, c.coordinates T ⊆ U) ∧
      ¬ ∃ f : S → ℝ, (∀ s ∈ U, f s ∈ Icc 0 (R s : ℝ)) ∧
        ∀ c ∈ F, c.Holds T k f := by
  classical
  obtain ⟨F, hF⟩ := finite_inconsistent_subsystem T k R hnone
  let U : Finset S := {0, 1} ∪ F.biUnion (fun c => c.coordinates T)
  have hsub : ∀ c ∈ F, c.coordinates T ⊆ U := by
    intro c hc x hx
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨c, hc, hx⟩))
  refine ⟨F, U, by simp [U], by simp [U], hsub, ?_⟩
  rintro ⟨f, hbox, hconstraints⟩
  let g : S → ℝ := fun s => if s ∈ U then f s else 0
  apply hF
  refine ⟨g, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ U
    · simpa only [g, ite_eq_left hs] using hbox s hs
    · simp only [g, ite_eq_right hs, mem_Icc, le_refl, true_and]
      positivity
  · intro c hc
    apply (c.holds_congr T k (f := f) (g := g) ?_).mp (hconstraints c hc)
    intro x hx
    simp only [g, ite_eq_left (hsub c hc hx)]

end Unification.OmegaNetworks.States

/-!
# Catalysts in the additive-state obstruction

All comparisons retain the catalyst. In particular the multiplicative induction
below keeps a single copy of `s`. It neither cancels `s` nor substitutes `s^j`.
The hypotheses are elementary ordered-semiring laws, to be instantiated by the
concrete tensor restriction semiring.
-/

namespace Unification.OmegaNetworks.States

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- The stable equality supplied by a cleared finite additive certificate. -/
def StableEquality (a b : S) : Prop := ∃ c : S, a + c = b + c

omit [PartialOrder S] in
theorem StableEquality.refl (a : S) : StableEquality a a := ⟨0, rfl⟩

omit [PartialOrder S] in
theorem StableEquality.symm {a b : S} (h : StableEquality a b) :
    StableEquality b a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

omit [PartialOrder S] in
theorem StableEquality.trans {a b c : S}
    (hab : StableEquality a b) (hbc : StableEquality b c) :
    StableEquality a c := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hbc
  refine ⟨u + v, ?_⟩
  calc
    a + (u + v) = (a + u) + v := by ring
    _ = (b + u) + v := by rw [hu]
    _ = (b + v) + u := by ring
    _ = (c + v) + u := by rw [hv]
    _ = c + (u + v) := by ring

omit [PartialOrder S] in
theorem StableEquality.add {a b c d : S}
    (hab : StableEquality a b) (hcd : StableEquality c d) :
    StableEquality (a + c) (b + d) := by
  obtain ⟨u, hu⟩ := hab
  obtain ⟨v, hv⟩ := hcd
  refine ⟨u + v, ?_⟩
  calc
    a + c + (u + v) = (a + u) + (c + v) := by ring
    _ = (b + u) + (d + v) := by rw [hu, hv]
    _ = b + d + (u + v) := by ring

theorem stable_certificate_to_catalyst
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {m k : ℕ} {T s x y : S} (hxy : x ≤ y)
    (hstable : StableEquality ((m : S) + y + T * s) (x + (k : S) * s)) :
    ∃ D : S, D + (m : S) + T * s ≤ D + (k : S) * s := by
  obtain ⟨c, hc⟩ := hstable
  refine ⟨y + c, ?_⟩
  calc
    y + c + (m : S) + T * s = ((m : S) + y + T * s) + c := by ring
    _ = (x + (k : S) * s) + c := hc
    _ = x + ((k : S) * s + c) := by ring
    _ ≤ y + ((k : S) * s + c) := hadd _ _ _ hxy
    _ = y + c + (k : S) * s := by ring

omit [PartialOrder S] in
theorem additiveMap_natCast (F : S →+ ℕ) (hF : F 1 = 1) (n : ℕ) :
    F (n : S) = n := by
  induction n with
  | zero => simp only [Nat.cast_zero, F.map_zero]
  | succ n ih => rw [Nat.cast_succ, F.map_add, ih, hF]

/-- Additive flattening rank, not ordinary tensor rank, rules out `s = 0`. -/
theorem catalyst_nonzero (F : S →+ ℕ) (hF : F 1 = 1) (hmono : Monotone F)
    {D T s : S} {m k : ℕ} (hm : 0 < m)
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) : s ≠ 0 := by
  intro hs
  subst s
  have h' := hmono h
  simp only [mul_zero, add_zero, F.map_add, additiveMap_natCast F hF] at h'
  omega

/-- Additive iteration retains one fixed `D`, while both gains scale with `n`. -/
theorem catalyst_additive_iteration
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {D T s : S} {m k : ℕ}
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) (n : ℕ) :
    D + (n : S) * (m : S) + (n : S) * (T * s) ≤
      D + (n : S) * ((k : S) * s) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ n ih =>
    rw [Nat.cast_succ]
    calc
      D + ((n : S) + 1) * (m : S) + ((n : S) + 1) * (T * s) =
          (D + (m : S) + T * s) + ((n : S) * (m : S) + (n : S) * (T * s)) := by ring
      _ ≤ (D + (k : S) * s) + ((n : S) * (m : S) + (n : S) * (T * s)) :=
        hadd _ _ _ h
      _ = (D + (n : S) * (m : S) + (n : S) * (T * s)) + (k : S) * s := by ring
      _ ≤ (D + (n : S) * ((k : S) * s)) + (k : S) * s := hadd _ _ _ ih
      _ = D + ((n : S) + 1) * ((k : S) * s) := by ring

/-- Absorb the fixed catalyst using its rank bound and `1 ≤ s`. -/
theorem catalyst_absorbed_comparison
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a)
    {D T s : S} {m k r : ℕ} (hD : D ≤ (r : S)) (hs : 1 ≤ s)
    (h : D + (m : S) + T * s ≤ D + (k : S) * s) (n : ℕ) :
    (n : S) * T * s ≤ ((n * k + r : ℕ) : S) * s := by
  have hDs : D ≤ (r : S) * s :=
    hD.trans (by simpa only [mul_one] using hmul 1 s (r : S) hs)
  calc
    (n : S) * T * s = 0 + ((n : S) * (T * s)) := by ring
    _ ≤ (D + (n : S) * (m : S)) + ((n : S) * (T * s)) :=
      hadd _ _ _ (hzero _)
    _ ≤ D + (n : S) * ((k : S) * s) := catalyst_additive_iteration hadd h n
    _ ≤ (r : S) * s + (n : S) * ((k : S) * s) := hadd _ _ _ hDs
    _ = ((n * k + r : ℕ) : S) * s := by rw [Nat.cast_add, Nat.cast_mul]; ring

/-- Iteration of a catalytic multiplicative comparison does not cancel the tensor. -/
theorem catalytic_power_iteration
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    {a b s : S} (h : b * s ≤ a * s) (j : ℕ) :
    b ^ j * s ≤ a ^ j * s := by
  induction j with
  | zero => simp only [pow_zero, one_mul, le_refl]
  | succ j ih =>
    calc
      b ^ (j + 1) * s = b ^ j * (b * s) := by ring
      _ ≤ b ^ j * (a * s) := hmul _ _ _ h
      _ = a * (b ^ j * s) := by ring
      _ ≤ a * (a ^ j * s) := hmul _ _ _ ih
      _ = a ^ (j + 1) * s := by ring

end Unification.OmegaNetworks.States

/-!
# The stable additive group of a commutative semiring

Pairs represent formal differences. Two pairs agree if their cross sums become
equal after adding one common catalyst. This relation works without cancellation
in the original semiring.
-/

namespace Unification.OmegaNetworks.States

variable {S : Type*} [CommSemiring S]

private def stablePairRel (p q : S × S) : Prop :=
  ∃ c : S, p.1 + q.2 + c = q.1 + p.2 + c

private theorem stablePairRel_refl (p : S × S) : stablePairRel p p :=
  ⟨0, rfl⟩

private theorem stablePairRel_symm {p q : S × S}
    (h : stablePairRel p q) : stablePairRel q p := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

private theorem stablePairRel_trans {p q r : S × S}
    (hpq : stablePairRel p q) (hqr : stablePairRel q r) :
    stablePairRel p r := by
  obtain ⟨c, hc⟩ := hpq
  obtain ⟨d, hd⟩ := hqr
  refine ⟨q.2 + c + d, ?_⟩
  calc
    p.1 + r.2 + (q.2 + c + d) = (p.1 + q.2 + c) + (r.2 + d) := by ring
    _ = (q.1 + p.2 + c) + (r.2 + d) := by rw [hc]
    _ = (q.1 + r.2 + d) + (p.2 + c) := by ring
    _ = (r.1 + q.2 + d) + (p.2 + c) := by rw [hd]
    _ = r.1 + p.2 + (q.2 + c + d) := by ring

private def stablePairSetoid (S : Type*) [CommSemiring S] : Setoid (S × S) where
  r := stablePairRel
  iseqv := ⟨stablePairRel_refl, stablePairRel_symm, stablePairRel_trans⟩

/-- The additive group obtained by identifying formal differences whose cross
sums agree after adjoining one common catalyst. -/
def StableGroup (S : Type*) [CommSemiring S] := Quotient (stablePairSetoid S)

namespace StableGroup

/-- The formal difference represented by `(a, b)`. -/
def mk (a b : S) : StableGroup S := Quotient.mk _ (a, b)

@[simp]
theorem mk_eq_mk_iff (a b c d : S) :
    mk a b = mk c d ↔ ∃ u : S, a + d + u = c + b + u :=
  Quotient.eq

private theorem stablePairRel_add {p p' q q' : S × S}
    (hp : stablePairRel p p') (hq : stablePairRel q q') :
    stablePairRel (p.1 + q.1, p.2 + q.2) (p'.1 + q'.1, p'.2 + q'.2) := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨d, hd⟩ := hq
  refine ⟨c + d, ?_⟩
  change (p.1 + q.1) + (p'.2 + q'.2) + (c + d) =
    (p'.1 + q'.1) + (p.2 + q.2) + (c + d)
  calc
    (p.1 + q.1) + (p'.2 + q'.2) + (c + d) =
        (p.1 + p'.2 + c) + (q.1 + q'.2 + d) := by ring
    _ = (p'.1 + p.2 + c) + (q'.1 + q.2 + d) := by rw [hc, hd]
    _ = (p'.1 + q'.1) + (p.2 + q.2) + (c + d) := by ring

private theorem stablePairRel_swap {p q : S × S}
    (h : stablePairRel p q) : stablePairRel (p.2, p.1) (q.2, q.1) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  change p.2 + q.1 + c = q.2 + p.1 + c
  simpa only [add_comm] using hc.symm

instance : Zero (StableGroup S) := ⟨mk 0 0⟩

instance : Add (StableGroup S) :=
  ⟨Quotient.map₂ (fun p q : S × S => (p.1 + q.1, p.2 + q.2))
    (fun _ _ hp _ _ hq => stablePairRel_add hp hq)⟩

instance : Neg (StableGroup S) :=
  ⟨Quotient.map (fun p : S × S => (p.2, p.1))
    (fun _ _ h => stablePairRel_swap h)⟩

@[simp]
theorem mk_zero_zero : mk (0 : S) 0 = 0 := rfl

@[simp]
theorem mk_add (a b c d : S) : mk a b + mk c d = mk (a + c) (b + d) := rfl

@[simp]
theorem mk_neg (a b : S) : -mk a b = mk b a := rfl

instance : AddCommGroup (StableGroup S) where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc x y z := by
    refine Quotient.inductionOn₃ x y z ?_
    intro p q r
    change mk ((p.1 + q.1) + r.1) ((p.2 + q.2) + r.2) =
      mk (p.1 + (q.1 + r.1)) (p.2 + (q.2 + r.2))
    simp only [add_assoc]
  zero_add x := by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (0 + p.1) (0 + p.2) = mk p.1 p.2
    simp only [zero_add]
  add_zero x := by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (p.1 + 0) (p.2 + 0) = mk p.1 p.2
    simp only [add_zero]
  add_comm x y := by
    refine Quotient.inductionOn₂ x y ?_
    intro p q
    change mk (p.1 + q.1) (p.2 + q.2) = mk (q.1 + p.1) (q.2 + p.2)
    simp only [add_comm]
  neg_add_cancel x := by
    refine Quotient.inductionOn x ?_
    intro p
    change mk (p.2 + p.1) (p.1 + p.2) = mk 0 0
    apply Quotient.sound
    exact ⟨0, by change (p.2 + p.1) + 0 + 0 = 0 + (p.1 + p.2) + 0; ring⟩
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Every stable group element is represented by one pair. -/
theorem exists_mk (x : StableGroup S) : ∃ a b : S, x = mk a b := by
  refine Quotient.inductionOn x ?_
  intro p
  exact ⟨p.1, p.2, rfl⟩

/-- The canonical additive map into the stable group. -/
def embed : S →+ StableGroup S where
  toFun a := mk a 0
  map_zero' := rfl
  map_add' a b := by
    change mk (a + b) 0 = mk (a + b) (0 + 0)
    rw [zero_add]

@[simp]
theorem embed_apply (a : S) : embed a = mk a 0 := rfl

/-- Equality of embedded semiring elements is exactly stable equality. -/
theorem embed_eq_embed_iff (a b : S) :
    embed a = embed b ↔ StableEquality a b := by
  change mk a 0 = mk b 0 ↔ ∃ c : S, a + c = b + c
  rw [mk_eq_mk_iff]
  simp only [add_zero]

/-- A pair is zero exactly when its two entries are stably equal. -/
theorem mk_eq_zero_iff (a b : S) : mk a b = 0 ↔ StableEquality a b := by
  change mk a b = mk 0 0 ↔ ∃ c : S, a + c = b + c
  rw [mk_eq_mk_iff]
  simp only [zero_add, add_zero]

/-- Formal pairs are differences of canonical embedded elements. -/
theorem mk_eq_sub_embed (a b : S) : mk a b = embed a - embed b := by
  rw [sub_eq_add_neg]
  change mk a b = mk (a + 0) (0 + b)
  simp only [add_zero, zero_add]

end StableGroup

end Unification.OmegaNetworks.States

/-! Integer cone certificates evaluate in the actual additive group completion.
The resulting equality supplies a catalyst. No cancellation law for the
underlying semiring is imposed. -/

open scoped BigOperators

namespace Unification.OmegaNetworks.States.AdditiveCone

universe u

section Evaluation

variable {G : Type*} [AddCommGroup G] {n : ℕ}

def evaluate (v : Fin n → G) (z : Fin n → ℤ) : G := ∑ k, z k • v k

theorem evaluate_add (v : Fin n → G) (a b : Fin n → ℤ) :
    evaluate v (fun k => a k + b k) = evaluate v a + evaluate v b := by
  simp [evaluate, add_zsmul, Finset.sum_add_distrib]

theorem evaluate_scalar (v : Fin n → G) (c : ℤ) (a : Fin n → ℤ) :
    evaluate v (fun k => c * a k) = c • evaluate v a := by
  simp [evaluate, mul_smul, Finset.smul_sum]

theorem evaluate_sum {ι : Type*} [Fintype ι]
    (v : Fin n → G) (a : ι → Fin n → ℤ) :
    evaluate v (fun k => ∑ i, a i k) = ∑ i, evaluate v (a i) := by
  simp only [evaluate, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem evaluate_certificate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : Fin n → G) (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ)
    (unit : Fin n → ℤ) (m : ℤ) (c : ι → ℤ) (d : κ → ℤ)
    (h : ∀ k, -m * unit k = (∑ i, c i * g i k) + ∑ j, d j * r j k) :
    (-m) • evaluate v unit =
      (∑ i, c i • evaluate v (g i)) + ∑ j, d j • evaluate v (r j) := by
  have h' := congrArg (evaluate v) (funext h)
  simpa only [evaluate_scalar, evaluate_add, evaluate_sum] using h'

end Evaluation

section Stable

open Unification.OmegaNetworks.States

variable {S : Type*} [CommSemiring S] [PartialOrder S]

private theorem nsmul_le_nsmul_of_add
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    {a b : S} (h : a ≤ b) (n : ℕ) : n • a ≤ n • b := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [succ_nsmul]
      exact (hadd _ _ _ ih).trans (by
        simpa only [add_comm] using hadd _ _ (n • b) h)

private theorem sum_le_sum_of_add {ι : Type*}
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (F : Finset ι) (a b : ι → S) (h : ∀ i ∈ F, a i ≤ b i) :
    ∑ i ∈ F, a i ≤ ∑ i ∈ F, b i := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      apply (hadd _ _ _ (h i (Finset.mem_insert_self _ _))).trans
      have hF := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      simpa only [add_comm] using hadd _ _ (b i) hF

omit [PartialOrder S] in
private theorem embed_natCast (m : ℕ) :
    StableGroup.embed (S := S) (m : S) = m • StableGroup.embed (S := S) 1 := by
  have h := (StableGroup.embed (S := S)).map_nsmul m 1
  simpa only [nsmul_eq_mul, mul_one] using h

omit [PartialOrder S] in
/-- Rearranging a group-completion equality gives precisely the stable equality
required by the catalytic argument. -/
theorem stable_of_group_balance (m k : ℕ) (T s x y : S)
    (h : (-((m : ℕ) : ℤ)) • StableGroup.embed (S := S) 1 =
      (StableGroup.embed y - StableGroup.embed x) +
        (StableGroup.embed (T * s) - StableGroup.embed ((k : S) * s))) :
    StableEquality ((m : S) + y + T * s) (x + (k : S) * s) := by
  apply (StableGroup.embed_eq_embed_iff _ _).mp
  rw [(StableGroup.embed (S := S)).map_add ((m : S) + y) (T * s),
    (StableGroup.embed (S := S)).map_add (m : S) y,
    (StableGroup.embed (S := S)).map_add x ((k : S) * s)]
  have hm : (-((m : ℕ) : ℤ)) • StableGroup.embed (S := S) 1 =
      -StableGroup.embed (S := S) (m : S) := by
    rw [neg_smul, natCast_zsmul, ← embed_natCast]
  rw [hm] at h
  have h' := congrArg (fun z => StableGroup.embed (S := S) (m : S) +
    StableGroup.embed x + StableGroup.embed ((k : S) * s) + z) h
  have heq : StableGroup.embed x + StableGroup.embed ((k : S) * s) =
      StableGroup.embed (S := S) (m : S) + StableGroup.embed y +
        StableGroup.embed (T * s) := by
    convert h' using 1 <;> abel
  exact heq.symm

/-- Evaluate and combine a finite integer cone certificate.  Each row consists
of a monotonicity difference and a detection difference. Either summand may be
zero. The unrestricted additive-relation coefficients disappear only because
their images have been proved to be zero in the group completion. -/
theorem stable_certificate_of_integer_cone
    {ι κ : Type u} [Fintype ι] [Fintype κ] {n : ℕ}
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (v : Fin n → S) (g : ι → Fin n → ℤ) (r : κ → Fin n → ℤ)
    (unit : Fin n → ℤ) (m k : ℕ) (T : S)
    (c : ι → ℤ) (d : κ → ℤ) (hc : ∀ i, 0 ≤ c i)
    (x y s : ι → S) (hxy : ∀ i, x i ≤ y i)
    (hunit : evaluate (fun j => StableGroup.embed (v j)) unit = StableGroup.embed 1)
    (hg : ∀ i, evaluate (fun j => StableGroup.embed (v j)) (g i) =
      (StableGroup.embed (y i) - StableGroup.embed (x i)) +
      (StableGroup.embed (T * s i) - StableGroup.embed ((k : S) * s i)))
    (hr : ∀ j, evaluate (fun j => StableGroup.embed (v j)) (r j) = 0)
    (hcertificate : ∀ j, -((m : ℕ) : ℤ) * unit j =
      (∑ i, c i * g i j) + ∑ q, d q * r q j) :
    ∃ X Y s' : S, X ≤ Y ∧
      StableEquality ((m : S) + Y + T * s') (X + (k : S) * s') := by
  classical
  let cN : ι → ℕ := fun i => (c i).toNat
  have hcN (i : ι) : (cN i : ℤ) = c i := Int.toNat_of_nonneg (hc i)
  let X : S := ∑ i, cN i • x i
  let Y : S := ∑ i, cN i • y i
  let s' : S := ∑ i, cN i • s i
  refine ⟨X, Y, s', ?_, ?_⟩
  · exact sum_le_sum_of_add hadd Finset.univ _ _
      (fun i hi => nsmul_le_nsmul_of_add hadd (hxy i) (cN i))
  · apply stable_of_group_balance m k T s' X Y
    have heq := evaluate_certificate (fun j => StableGroup.embed (v j))
      g r unit (m : ℤ) c d hcertificate
    simp only [hunit, hr, smul_zero, Finset.sum_const_zero, add_zero] at heq
    rw [heq]
    simp_rw [hg]
    have hscale (i : ι) (z : StableGroup S) : c i • z = cN i • z := by
      rw [← hcN i, natCast_zsmul]
    simp_rw [hscale, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hsum (a : ι → S) : (∑ i, cN i • StableGroup.embed (a i)) =
        StableGroup.embed (∑ i, cN i • a i) := by
      simp only [map_sum, map_nsmul]
    rw [hsum y, hsum x, hsum (fun i => T * s i), hsum (fun i => (k : S) * s i)]
    have hmul (a : S) : (∑ i, cN i • (a * s i)) = a * s' := by
      dsimp [s']
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [nsmul_eq_mul]
      ring
    rw [hmul T, hmul (k : S)]

end Stable

end Unification.OmegaNetworks.States.AdditiveCone

/-!
# From absence of additive states to an actual catalyst

Finite coordinate bounds and state constraints are encoded by integer vectors.
Their integer cone certificate is evaluated in the stable additive group, so
the final inequality retains the catalyst and requires no cancellation in `S`.
-/

open scoped BigOperators

namespace Unification.OmegaNetworks.States

open Unification.OmegaNetworks.States.AdditiveCone

namespace FiniteStateEncoding

variable {S : Type*} [CommSemiring S] [PartialOrder S]

noncomputable def coordinateEquiv (U : Finset S) :=
  Fintype.equivFin {s : S // s ∈ U}

noncomputable def coordinate (U : Finset S)
    (j : Fin (Fintype.card {s : S // s ∈ U})) : S :=
  ((coordinateEquiv U).symm j).val

noncomputable def basis (U : Finset S) (s : S) :
    Fin (Fintype.card {s : S // s ∈ U}) → ℤ := by
  classical
  exact if hs : s ∈ U then Pi.single (coordinateEquiv U ⟨s, hs⟩) 1 else 0

def realEvaluate {n : ℕ} (L : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  ∑ j, (z j : ℝ) * L j

theorem realEvaluate_sub {n : ℕ} (L : Fin n → ℝ) (a b : Fin n → ℤ) :
    realEvaluate L (fun j => a j - b j) = realEvaluate L a - realEvaluate L b := by
  simp [realEvaluate, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem realEvaluate_scalar {n : ℕ} (L : Fin n → ℝ) (c : ℤ) (a : Fin n → ℤ) :
    realEvaluate L (fun j => c * a j) = (c : ℝ) * realEvaluate L a := by
  simp [realEvaluate, Int.cast_mul, mul_assoc, Finset.mul_sum]

theorem evaluate_sub {G : Type*} [AddCommGroup G] {n : ℕ}
    (v : Fin n → G) (a b : Fin n → ℤ) :
    evaluate v (fun j => a j - b j) = evaluate v a - evaluate v b := by
  simp only [evaluate, sub_eq_add_neg, add_zsmul, neg_zsmul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

omit [CommSemiring S] [PartialOrder S] in
theorem evaluate_basis_index {G : Type*} [AddCommGroup G]
    (U : Finset S) (v : Fin (Fintype.card {s : S // s ∈ U}) → G)
    (s : S) (hs : s ∈ U) :
    evaluate v (basis U s) = v (coordinateEquiv U ⟨s, hs⟩) := by
  classical
  rw [basis, dite_eq_left hs]
  unfold evaluate
  rw [Fintype.sum_eq_single (coordinateEquiv U ⟨s, hs⟩),
    Pi.single_eq_same, one_zsmul]
  intro j hj
  rw [Pi.single_eq_of_ne hj, zero_zsmul]

omit [PartialOrder S] in
theorem evaluate_basis (U : Finset S) (s : S) (hs : s ∈ U) :
    evaluate (fun j => StableGroup.embed (coordinate U j)) (basis U s) =
      StableGroup.embed s := by
  rw [evaluate_basis_index U _ s hs]
  simp [coordinate]

omit [PartialOrder S] in
theorem embed_nat_mul (n : ℕ) (s : S) :
    (n : ℤ) • StableGroup.embed s = StableGroup.embed ((n : S) * s) := by
  rw [natCast_zsmul]
  simpa only [nsmul_eq_mul] using ((StableGroup.embed (S := S)).map_nsmul n s).symm

abbrev InequalityIndex (U : Finset S) (F : Finset (StateConstraint S)) :=
  {s : S // s ∈ U} ⊕ ({s : S // s ∈ U} ⊕ {c : StateConstraint S // c ∈ F})

noncomputable def inequality (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → Fin (Fintype.card {s : S // s ∈ U}) → ℤ
  | .inl s => basis U s.val
  | .inr (.inl s) => fun j => (R s.val : ℤ) * basis U 1 j - basis U s.val j
  | .inr (.inr c) => match c.val with
    | .order x y _ => fun j => basis U y j - basis U x j
    | .detect s => fun j => basis U (T * s) j - (k : ℤ) * basis U s j
    | _ => 0

noncomputable def relation (U : Finset S) (F : Finset (StateConstraint S)) :
    {c : StateConstraint S // c ∈ F} → Fin (Fintype.card {s : S // s ∈ U}) → ℤ
  | ⟨.zero, _⟩ => basis U 0
  | ⟨.add x y, _⟩ => fun j => basis U (x + y) j - basis U x j - basis U y j
  | _ => 0

def leftElement (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inl _ => 0
  | .inr (.inl s) => s.val
  | .inr (.inr c) => match c.val with
    | .order x _ _ => x
    | _ => 0

def rightElement (R : S → ℕ) (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inl s => s.val
  | .inr (.inl s) => (R s.val : S)
  | .inr (.inr c) => match c.val with
    | .order _ y _ => y
    | _ => 0

def detectionElement (U : Finset S) (F : Finset (StateConstraint S)) :
    InequalityIndex U F → S
  | .inr (.inr ⟨.detect s, _⟩) => s
  | _ => 0

theorem left_le_right (R : S → ℕ) (U : Finset S) (F : Finset (StateConstraint S))
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S)) :
    ∀ i, leftElement U F i ≤ rightElement R U F i := by
  rintro (s | (s | ⟨c, hc⟩))
  · exact hzero s.val
  · exact hR s.val
  · cases c <;> simp only [leftElement, rightElement, le_refl]
    assumption

theorem inequality_evaluate (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S)) (h1 : 1 ∈ U)
    (hcoords : ∀ c ∈ F, c.coordinates T ⊆ U) :
    ∀ i, evaluate (fun j => StableGroup.embed (coordinate U j))
        (inequality T k R U F i) =
      (StableGroup.embed (rightElement R U F i) -
        StableGroup.embed (leftElement U F i)) +
      (StableGroup.embed (T * detectionElement U F i) -
        StableGroup.embed ((k : S) * detectionElement U F i)) := by
  rintro (s | (s | ⟨c, hc⟩))
  · simpa only [inequality, rightElement, leftElement, detectionElement,
      mul_zero, map_zero, sub_zero, sub_self, add_zero] using evaluate_basis U s.val s.property
  · simp only [inequality, rightElement, leftElement, detectionElement,
      evaluate_sub, evaluate_scalar, evaluate_basis U 1 h1,
      evaluate_basis U s.val s.property, embed_nat_mul, mul_one,
      mul_zero, map_zero, sub_self, add_zero]
  · cases c with
    | zero => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | one => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | add x y => simp [inequality, rightElement, leftElement, detectionElement, evaluate]
    | order x y hxy =>
      have hx : x ∈ U := hcoords (.order x y hxy) hc (by simp [StateConstraint.coordinates])
      have hy : y ∈ U := hcoords (.order x y hxy) hc (by simp [StateConstraint.coordinates])
      simp only [inequality, rightElement, leftElement, detectionElement,
        evaluate_sub, evaluate_basis U x hx, evaluate_basis U y hy,
        mul_zero, map_zero, sub_self, add_zero]
    | detect s =>
      have hs : s ∈ U := hcoords (.detect s) hc (by simp [StateConstraint.coordinates])
      have hTs : T * s ∈ U := hcoords (.detect s) hc (by simp [StateConstraint.coordinates])
      simp only [inequality, rightElement, leftElement, detectionElement,
        evaluate_sub, evaluate_scalar, evaluate_basis U s hs,
        evaluate_basis U (T * s) hTs, embed_nat_mul, map_zero, sub_self, zero_add]

theorem relation_evaluate (T : S) (U : Finset S) (F : Finset (StateConstraint S))
    (h0 : 0 ∈ U) (hcoords : ∀ c ∈ F, c.coordinates T ⊆ U) :
    ∀ c, evaluate (fun j => StableGroup.embed (coordinate U j)) (relation U F c) = 0 := by
  rintro ⟨c, hc⟩
  cases c with
  | zero => simpa only [relation, map_zero] using evaluate_basis U 0 h0
  | one => simp [relation, evaluate]
  | add x y =>
    have hx : x ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    have hy : y ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    have hxy : x + y ∈ U := hcoords (.add x y) hc (by simp [StateConstraint.coordinates])
    simp only [relation, evaluate_sub, evaluate_basis U x hx,
      evaluate_basis U y hy, evaluate_basis U (x + y) hxy]
    rw [(StableGroup.embed (S := S)).map_add x y]
    abel
  | order x y hxy => simp [relation, evaluate]
  | detect s => simp [relation, evaluate]

theorem no_normalized_functional (T : S) (k : ℕ) (R : S → ℕ)
    (U : Finset S) (F : Finset (StateConstraint S))
    (hinconsistent : ¬ ∃ f : S → ℝ,
      (∀ s ∈ U, f s ∈ Set.Icc 0 (R s : ℝ)) ∧ ∀ c ∈ F, c.Holds T k f) :
    ¬ ∃ L : Fin (Fintype.card {s : S // s ∈ U}) → ℝ,
      realEvaluate L (basis U 1) = 1 ∧
      (∀ i, 0 ≤ realEvaluate L (inequality T k R U F i)) ∧
      (∀ c, realEvaluate L (relation U F c) = 0) := by
  rintro ⟨L, hunit, hineq, hrel⟩
  let f : S → ℝ := fun s => realEvaluate L (basis U s)
  apply hinconsistent
  refine ⟨f, ?_, ?_⟩
  · intro s hs
    have hlo := hineq (.inl ⟨s, hs⟩)
    have hhi := hineq (.inr (.inl ⟨s, hs⟩))
    change 0 ≤ f s at hlo
    change 0 ≤ realEvaluate L (fun j => (R s : ℤ) * basis U 1 j - basis U s j) at hhi
    rw [realEvaluate_sub, realEvaluate_scalar, hunit] at hhi
    simp only [Int.cast_natCast, mul_one] at hhi
    exact ⟨hlo, by change f s ≤ (R s : ℝ); change 0 ≤ (R s : ℝ) - f s at hhi; linarith⟩
  · intro c hc
    cases c with
    | zero => exact hrel ⟨.zero, hc⟩
    | one => exact hunit
    | add x y =>
      have h := hrel ⟨.add x y, hc⟩
      change realEvaluate L (fun j => basis U (x + y) j - basis U x j - basis U y j) = 0 at h
      rw [realEvaluate_sub, realEvaluate_sub] at h
      change f (x + y) - f x - f y = 0 at h
      change f (x + y) = f x + f y
      linarith
    | order x y hxy =>
      have h := hineq (.inr (.inr ⟨.order x y hxy, hc⟩))
      change 0 ≤ realEvaluate L (fun j => basis U y j - basis U x j) at h
      rw [realEvaluate_sub] at h
      change 0 ≤ f y - f x at h
      change f x ≤ f y
      linarith
    | detect s =>
      have h := hineq (.inr (.inr ⟨.detect s, hc⟩))
      change 0 ≤ realEvaluate L (fun j => basis U (T * s) j - (k : ℤ) * basis U s j) at h
      rw [realEvaluate_sub, realEvaluate_scalar] at h
      simp only [Int.cast_natCast] at h
      change 0 ≤ f (T * s) - (k : ℝ) * f s at h
      change (k : ℝ) * f s ≤ f (T * s)
      linarith

end FiniteStateEncoding

variable {S : Type*} [CommSemiring S] [PartialOrder S]

/-- Failure of the normalized additive monotone state space produces a genuine
strict positive integer gain with one catalyst. All finite encoding and cone
steps are proved from the given semiring and order hypotheses. -/
theorem catalyst_of_no_state (T : S) (k : ℕ) (R : S → ℕ)
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hzero : ∀ s : S, 0 ≤ s) (hR : ∀ s : S, s ≤ (R s : S))
    (hnone : stateSet T k = ∅) :
    ∃ m : ℕ, 0 < m ∧ ∃ D s : S, D + (m : S) + T * s ≤ D + (k : S) * s := by
  classical
  obtain ⟨F, U, h0, h1, hcoords, hbad⟩ := finite_coordinate_obstruction T k R hnone
  let g := FiniteStateEncoding.inequality T k R U F
  let r := FiniteStateEncoding.relation U F
  let unit := FiniteStateEncoding.basis U (1 : S)
  obtain ⟨m, hm, c, d, hc, hcertificate⟩ :=
    integer_cone_certificate_of_no_state g r unit
      (FiniteStateEncoding.no_normalized_functional T k R U F hbad)
  have hmNat : 0 < m.toNat := by omega
  have hmCast : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm)
  obtain ⟨X, Y, s, hXY, hstable⟩ := stable_certificate_of_integer_cone hadd
    (FiniteStateEncoding.coordinate U) g r unit m.toNat k T c d hc
    (FiniteStateEncoding.leftElement U F) (FiniteStateEncoding.rightElement R U F)
    (FiniteStateEncoding.detectionElement U F)
    (FiniteStateEncoding.left_le_right R U F hzero hR)
    (FiniteStateEncoding.evaluate_basis U 1 h1)
    (FiniteStateEncoding.inequality_evaluate T k R U F h1 hcoords)
    (FiniteStateEncoding.relation_evaluate T U F h0 hcoords)
    (by simpa only [hmCast] using hcertificate)
  obtain ⟨D, hD⟩ := stable_certificate_to_catalyst hadd hXY hstable
  exact ⟨m.toNat, hmNat, D, s, hD⟩

end Unification.OmegaNetworks.States
