import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Clocks, Shift Invariance, and Orbit Sections

Formalization of Assignment A (`Clocks.lean`) for the unification library:

* Parts are indexed by a finite type `ι` (`[Fintype ι]`), and pair data is a matrix
  `X : ι → ι → K` over a field `K`.
* A clock-origin shift `u : ι → Kˣ` acts by conjugation `X i j ↦ u i * X i j * (u j)⁻¹`.
  Here `Kˣ` is the full gauge group at each part. Physical complex clock shifts use
  only units of norm one, so the entry magnitudes are additional orbit invariants.
* `(A1)` A function `F` on nonzero pair data is invariant under every clock-origin shift iff it
  factors through the loop products — equivalently, through all cycle products `cycleProd X c`,
  or (for `|ι| ≥ 1` with base part `i₀`) through the triangles `X i₀ i * X i j * X j i₀` through
  `i₀` together with the diagonal `X i i`.
* `(A2)` For `|ι| ≥ 2` and `i ≠ j` (over any field with a nontrivial unit, in particular any
  characteristic-zero field such as `ℚ`, `ℝ`, `ℂ`), the coordinate entry `X i j` is not
  shift-invariant: there exists a clock shift changing it. Thus a part-by-part state requires a
  central clock to exist.
* `(A3)` Given a `CentralClock` (a section of the shift action backed by a physical
  `SyncProcess`, following Einstein 1905 §1), every entry `i, j` becomes a well-defined function
  of the clock-shift orbit, and the resulting `|ι|²`-entry state faithfully recovers the orbit
  and preserves all loop products.
-/

namespace Unification.Clocks

open scoped BigOperators

section ShiftAction

variable {ι K : Type*} [Field K]

/-- Pair data indexed by parts `ι` with values in a field `K`. -/
abbrev PairData (ι K : Type*) := ι → ι → K

/-- Pair data whose entries are all nonzero. -/
abbrev NonzeroPairData (ι K : Type*) [Zero K] := { X : PairData ι K // ∀ i j, X i j ≠ 0 }

/-- A clock-origin shift assigns a nonzero gauge factor `u i ∈ Kˣ` to each part `i : ι`. -/
abbrev ClockShift (ι K : Type*) [Monoid K] := ι → Kˣ

/-- Action of a clock-origin shift `u : ι → Kˣ` on pair data `X : ι → ι → K`:
`X i j ↦ u i * X i j * (u j)⁻¹`. -/
def shiftAction (u : ClockShift ι K) (X : PairData ι K) : PairData ι K :=
  fun i j => (u i : K) * X i j * ((u j)⁻¹ : K)

/-- The trivial all-one pair-data array (always nonzero over a field). -/
def onePairData (ι K : Type*) [Field K] : NonzeroPairData ι K :=
  ⟨fun _ _ => 1, fun _ _ => one_ne_zero⟩

theorem shiftAction_ne_zero (u : ClockShift ι K) {X : PairData ι K}
    (hX : ∀ i j, X i j ≠ 0) (i j : ι) :
    shiftAction u X i j ≠ 0 := by
  unfold shiftAction
  exact mul_ne_zero (mul_ne_zero (Units.ne_zero (u i)) (hX i j)) (inv_ne_zero (Units.ne_zero (u j)))

/-- Action of a clock-origin shift restricted to nonzero pair data. -/
def shiftActionNZ (u : ClockShift ι K) (X : NonzeroPairData ι K) : NonzeroPairData ι K :=
  ⟨shiftAction u X.1, shiftAction_ne_zero u X.2⟩

theorem shiftAction_one (X : PairData ι K) :
    shiftAction (1 : ClockShift ι K) X = X := by
  funext i j
  simp [shiftAction]

theorem shiftAction_mul (u v : ClockShift ι K) (X : PairData ι K) :
    shiftAction (u * v) X = shiftAction u (shiftAction v X) := by
  funext i j
  simp only [shiftAction, Pi.mul_apply, Units.val_mul, mul_inv_rev]
  ring

theorem shiftAction_inv_cancel (u : ClockShift ι K) (X : PairData ι K) :
    shiftAction u⁻¹ (shiftAction u X) = X := by
  rw [← shiftAction_mul, inv_mul_cancel, shiftAction_one]

theorem shiftAction_cancel_inv (u : ClockShift ι K) (X : PairData ι K) :
    shiftAction u (shiftAction u⁻¹ X) = X := by
  rw [← shiftAction_mul, mul_inv_cancel, shiftAction_one]

theorem shiftActionNZ_one (X : NonzeroPairData ι K) :
    shiftActionNZ (1 : ClockShift ι K) X = X :=
  Subtype.ext (shiftAction_one X.1)

theorem shiftActionNZ_mul (u v : ClockShift ι K) (X : NonzeroPairData ι K) :
    shiftActionNZ (u * v) X = shiftActionNZ u (shiftActionNZ v X) :=
  Subtype.ext (shiftAction_mul u v X.1)

/-- Two pair-data arrays lie in the same clock-shift orbit when one is a shift of the other. -/
def SameOrbit (X Y : PairData ι K) : Prop :=
  ∃ u : ClockShift ι K, shiftAction u X = Y

theorem sameOrbit_refl (X : PairData ι K) : SameOrbit X X :=
  ⟨1, shiftAction_one X⟩

theorem sameOrbit_symm {X Y : PairData ι K} (h : SameOrbit X Y) : SameOrbit Y X := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u⁻¹, shiftAction_inv_cancel u X⟩

theorem sameOrbit_trans {X Y Z : PairData ι K} (hXY : SameOrbit X Y) (hYZ : SameOrbit Y Z) :
    SameOrbit X Z := by
  rcases hXY with ⟨u, rfl⟩
  rcases hYZ with ⟨v, rfl⟩
  exact ⟨v * u, shiftAction_mul v u X⟩

theorem sameOrbit_equivalence : Equivalence (SameOrbit (ι := ι) (K := K)) :=
  ⟨sameOrbit_refl, fun h => sameOrbit_symm h, fun h₁ h₂ => sameOrbit_trans h₁ h₂⟩

/-- Setoid on `PairData ι K` given by clock-shift equivalence. -/
def orbitSetoid (ι K : Type*) [Field K] : Setoid (PairData ι K) where
  r := SameOrbit
  iseqv := sameOrbit_equivalence

/-- The orbit space of pair data modulo clock-origin shifts. -/
abbrev Orbit (ι K : Type*) [Field K] := Quotient (orbitSetoid ι K)

/-- Quotient map sending pair data `X` to its clock-shift orbit. -/
def orbitOf (X : PairData ι K) : Orbit ι K :=
  Quotient.mk (orbitSetoid ι K) X

theorem orbitOf_shiftAction (u : ClockShift ι K) (X : PairData ι K) :
    orbitOf (shiftAction u X) = orbitOf X :=
  Quotient.sound (sameOrbit_symm ⟨u, rfl⟩)

theorem orbitOf_eq_iff {X Y : PairData ι K} :
    orbitOf X = orbitOf Y ↔ SameOrbit X Y :=
  Quotient.eq

/-- A function on nonzero pair data is shift-invariant if it is unchanged by every
clock-origin shift. -/
def ShiftInvariant {α : Type*} (F : NonzeroPairData ι K → α) : Prop :=
  ∀ (u : ClockShift ι K) (X : NonzeroPairData ι K), F (shiftActionNZ u X) = F X

/-- A function on all pair data is shift-invariant if it is unchanged by every
clock-origin shift. -/
def ShiftInvariantAll {α : Type*} (F : PairData ι K → α) : Prop :=
  ∀ (u : ClockShift ι K) (X : PairData ι K), F (shiftAction u X) = F X

theorem shiftInvariant_of_sameOrbit {α : Type*} {F : NonzeroPairData ι K → α}
    (hF : ShiftInvariant F) {X Y : NonzeroPairData ι K} (h : SameOrbit X.1 Y.1) :
    F X = F Y := by
  rcases h with ⟨u, hu⟩
  have hXY : shiftActionNZ u X = Y := Subtype.ext hu
  rw [← hXY, hF u X]

/-- On nonzero pair data (with at least one part), the shift relating two arrays in the same
orbit is unique up to a common global scalar `c : Kˣ`. -/
theorem shift_unique_up_to_global_scalar (i₀ : ι) (X : NonzeroPairData ι K)
    (u v : ClockShift ι K) (h : shiftAction u X.1 = shiftAction v X.1) :
    ∃ c : Kˣ, ∀ i : ι, u i = c * v i := by
  refine ⟨u i₀ * (v i₀)⁻¹, fun i => ?_⟩
  have hij := congrFun (congrFun h i) i₀
  simp only [shiftAction] at hij
  have hX : X.1 i i₀ ≠ 0 := X.2 i i₀
  have hval : (u i : K) * ((u i₀)⁻¹ : K) = (v i : K) * ((v i₀)⁻¹ : K) := by
    have h1 : ((u i : K) * ((u i₀)⁻¹ : K)) * X.1 i i₀ =
        ((v i : K) * ((v i₀)⁻¹ : K)) * X.1 i i₀ := by
      calc
        ((u i : K) * ((u i₀)⁻¹ : K)) * X.1 i i₀ = (u i : K) * X.1 i i₀ * ((u i₀)⁻¹ : K) := by ring
        _ = (v i : K) * X.1 i i₀ * ((v i₀)⁻¹ : K) := hij
        _ = ((v i : K) * ((v i₀)⁻¹ : K)) * X.1 i i₀ := by ring
    exact mul_right_cancel₀ hX h1
  apply Units.ext
  have hvu : (u i₀ : K) ≠ 0 := Units.ne_zero _
  have hvv : (v i₀ : K) ≠ 0 := Units.ne_zero _
  simp only [Units.val_mul, Units.val_inv_eq_inv_val] at hval ⊢
  field_simp at hval ⊢
  exact hval

end ShiftAction

section LoopProducts

variable {ι K : Type*} [Field K]

/-- Diagonal (1-cycle) entry `X i i`. -/
def diagEntry (X : PairData ι K) (i : ι) : K := X i i

/-- Directed 2-cycle product `X i j * X j i`. -/
def twoCycle (X : PairData ι K) (i j : ι) : K := X i j * X j i

/-- Closed directed triangle product `X i j * X j k * X k i`. -/
def triangle (X : PairData ι K) (i j k : ι) : K := X i j * X j k * X k i

/-- Cyclic successor permutation `r ↦ (r + 1) mod (m + 1)` on `Fin (m + 1)`. -/
def cycleNext {m : ℕ} : Equiv.Perm (Fin (m + 1)) where
  toFun r := ⟨(r.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  invFun r := ⟨(r.val + m) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  left_inv r := by
    apply Fin.ext
    dsimp only
    have hr : r.val < m + 1 := r.isLt
    rw [Nat.mod_add_mod, show r.val + 1 + m = r.val + (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  right_inv r := by
    apply Fin.ext
    dsimp only
    have hr : r.val < m + 1 := r.isLt
    rw [Nat.mod_add_mod, show r.val + m + 1 = r.val + (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Closed loop product `∏ r, X (c r) (c (r + 1))` around a cycle `c : Fin (m + 1) → ι`. -/
def cycleProd (X : PairData ι K) {m : ℕ} (c : Fin (m + 1) → ι) : K :=
  ∏ r : Fin (m + 1), X (c r) (c (cycleNext r))

theorem diagEntry_shiftAction (u : ClockShift ι K) (X : PairData ι K) (i : ι) :
    diagEntry (shiftAction u X) i = diagEntry X i := by
  simp only [diagEntry, shiftAction]
  have hu : (u i : K) ≠ 0 := Units.ne_zero (u i)
  field_simp

theorem twoCycle_shiftAction (u : ClockShift ι K) (X : PairData ι K) (i j : ι) :
    twoCycle (shiftAction u X) i j = twoCycle X i j := by
  simp only [twoCycle, shiftAction]
  have hui : (u i : K) ≠ 0 := Units.ne_zero (u i)
  have huj : (u j : K) ≠ 0 := Units.ne_zero (u j)
  field_simp

theorem triangle_shiftAction (u : ClockShift ι K) (X : PairData ι K) (i j k : ι) :
    triangle (shiftAction u X) i j k = triangle X i j k := by
  simp only [triangle, shiftAction]
  have hui : (u i : K) ≠ 0 := Units.ne_zero (u i)
  have huj : (u j : K) ≠ 0 := Units.ne_zero (u j)
  have huk : (u k : K) ≠ 0 := Units.ne_zero (u k)
  field_simp

theorem cycleProd_shiftAction (u : ClockShift ι K) (X : PairData ι K) {m : ℕ}
    (c : Fin (m + 1) → ι) :
    cycleProd (shiftAction u X) c = cycleProd X c := by
  unfold cycleProd shiftAction
  calc
    ∏ r : Fin (m + 1), (u (c r) : K) * X (c r) (c (cycleNext r)) * ((u (c (cycleNext r)))⁻¹ : K)
      = (∏ r : Fin (m + 1), (u (c r) : K)) *
        (∏ r : Fin (m + 1), X (c r) (c (cycleNext r))) *
        (∏ r : Fin (m + 1), ((u (c (cycleNext r)))⁻¹ : K)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = (∏ r : Fin (m + 1), (u (c r) : K)) *
        (∏ r : Fin (m + 1), ((u (c (cycleNext r)))⁻¹ : K)) *
        (∏ r : Fin (m + 1), X (c r) (c (cycleNext r))) := by ring
    _ = (∏ r : Fin (m + 1), (u (c r) : K)) *
        (∏ r : Fin (m + 1), ((u (c r))⁻¹ : K)) *
        (∏ r : Fin (m + 1), X (c r) (c (cycleNext r))) := by
          congr 2
          exact Fintype.prod_equiv cycleNext
            (fun r => ((u (c (cycleNext r)))⁻¹ : K))
            (fun r => ((u (c r))⁻¹ : K))
            (fun _ => rfl)
    _ = (∏ r : Fin (m + 1), ((u (c r) : K) * ((u (c r))⁻¹ : K))) *
        (∏ r : Fin (m + 1), X (c r) (c (cycleNext r))) := by
          rw [Finset.prod_mul_distrib]
    _ = ∏ r : Fin (m + 1), X (c r) (c (cycleNext r)) := by
          have h1 : ∀ r : Fin (m + 1), (u (c r) : K) * ((u (c r))⁻¹ : K) = 1 := fun r =>
            mul_inv_cancel₀ (Units.ne_zero _)
          simp only [h1, Finset.prod_const_one, one_mul]

theorem cycleProd_len1 (X : PairData ι K) (i : ι) :
    cycleProd X (fun _ : Fin 1 => i) = diagEntry X i := by
  simp [cycleProd, diagEntry]

theorem cycleProd_len3 (X : PairData ι K) (i j k : ι) :
    cycleProd X (fun r : Fin 3 =>
      match r with
      | ⟨0, _⟩ => i
      | ⟨1, _⟩ => j
      | ⟨2, _⟩ => k) = triangle X i j k := by
  simp [cycleProd, triangle, Fin.prod_univ_three, cycleNext, mul_assoc]

end LoopProducts

section OrbitCharacterization

variable {ι K : Type*} [Field K]

/-- **(A1, orbit core)** For nonzero pair data with a chosen base part `i₀ : ι`, two arrays lie
in the same clock-shift orbit iff they agree on the base diagonal entry `X i₀ i₀` and on all
closed triangles `X i₀ i * X i j * X j i₀` passing through `i₀`. -/
theorem sameOrbit_iff_baseTriangles_and_baseDiag (i₀ : ι) (X Y : NonzeroPairData ι K) :
    SameOrbit X.1 Y.1 ↔
      diagEntry X.1 i₀ = diagEntry Y.1 i₀ ∧
      ∀ i j : ι, triangle X.1 i₀ i j = triangle Y.1 i₀ i j := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact ⟨(diagEntry_shiftAction u X.1 i₀).symm,
      fun i j => (triangle_shiftAction u X.1 i₀ i j).symm⟩
  · rintro ⟨hdiag, htri⟩
    let u : ClockShift ι K := fun k =>
      Units.mk0 (X.1 i₀ k / Y.1 i₀ k) (div_ne_zero (X.2 i₀ k) (Y.2 i₀ k))
    refine ⟨u, ?_⟩
    funext i j
    simp only [shiftAction, u, Units.val_mk0]
    have hX00 : X.1 i₀ i₀ ≠ 0 := X.2 i₀ i₀
    have hX0j : X.1 i₀ j ≠ 0 := X.2 i₀ j
    have hXj0 : X.1 j i₀ ≠ 0 := X.2 j i₀
    have hY0i : Y.1 i₀ i ≠ 0 := Y.2 i₀ i
    have hY0j : Y.1 i₀ j ≠ 0 := Y.2 i₀ j
    -- Recover the 2-cycle identity `X i₀ j * X j i₀ = Y i₀ j * Y j i₀` from `triangle i₀ i₀ j`.
    have htwo : X.1 i₀ j * X.1 j i₀ = Y.1 i₀ j * Y.1 j i₀ := by
      have htri0 := htri i₀ j
      simp only [triangle, diagEntry] at htri0 hdiag
      rw [← hdiag] at htri0
      have htri0' : X.1 i₀ i₀ * (X.1 i₀ j * X.1 j i₀) = X.1 i₀ i₀ * (Y.1 i₀ j * Y.1 j i₀) := by
        simpa only [mul_assoc] using htri0
      exact mul_left_cancel₀ hX00 htri0'
    -- Combine with `triangle i₀ i j` to obtain the cross-multiplied entry equality.
    have hcross : X.1 i₀ i * X.1 i j * Y.1 i₀ j = Y.1 i j * Y.1 i₀ i * X.1 i₀ j := by
      have htri_ij := htri i j
      simp only [triangle] at htri_ij
      have hmul : (X.1 i₀ i * X.1 i j * Y.1 i₀ j) * X.1 j i₀ =
          (Y.1 i j * Y.1 i₀ i * X.1 i₀ j) * X.1 j i₀ := by
        calc
          (X.1 i₀ i * X.1 i j * Y.1 i₀ j) * X.1 j i₀
            = (X.1 i₀ i * X.1 i j * X.1 j i₀) * Y.1 i₀ j := by ring
          _ = (Y.1 i₀ i * Y.1 i j * Y.1 j i₀) * Y.1 i₀ j := by rw [htri_ij]
          _ = Y.1 i₀ i * Y.1 i j * (Y.1 i₀ j * Y.1 j i₀) := by ring
          _ = Y.1 i₀ i * Y.1 i j * (X.1 i₀ j * X.1 j i₀) := by rw [← htwo]
          _ = (Y.1 i j * Y.1 i₀ i * X.1 i₀ j) * X.1 j i₀ := by ring
      exact mul_right_cancel₀ hXj0 hmul
    field_simp
    calc
      X.1 i₀ i * X.1 i j * Y.1 i₀ j = Y.1 i j * Y.1 i₀ i * X.1 i₀ j := hcross
      _ = Y.1 i₀ i * X.1 i₀ j * Y.1 i j := by ring

/-- **(A1, orbit characterization by base triangles and diagonal)** Two nonzero pair-data arrays
lie in the same clock-shift orbit iff they agree on the diagonal `X i i` and on all triangles
through a fixed base part `i₀`. -/
theorem sameOrbit_iff_baseTriangles_and_diag (i₀ : ι) (X Y : NonzeroPairData ι K) :
    SameOrbit X.1 Y.1 ↔
      (∀ i : ι, diagEntry X.1 i = diagEntry Y.1 i) ∧
      ∀ i j : ι, triangle X.1 i₀ i j = triangle Y.1 i₀ i j := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact ⟨fun i => (diagEntry_shiftAction u X.1 i).symm,
      fun i j => (triangle_shiftAction u X.1 i₀ i j).symm⟩
  · rintro ⟨hdiag, htri⟩
    exact (sameOrbit_iff_baseTriangles_and_baseDiag i₀ X Y).mpr ⟨hdiag i₀, htri⟩

/-- **(A1, orbit characterization by all triangles and diagonal)** Two nonzero pair-data arrays
lie in the same clock-shift orbit iff they agree on all diagonal entries and all triangles. -/
theorem sameOrbit_iff_triangles_and_diag (X Y : NonzeroPairData ι K) :
    SameOrbit X.1 Y.1 ↔
      (∀ i : ι, diagEntry X.1 i = diagEntry Y.1 i) ∧
      ∀ i j k : ι, triangle X.1 i j k = triangle Y.1 i j k := by
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact ⟨fun i => (diagEntry_shiftAction u X.1 i).symm,
      fun i j k => (triangle_shiftAction u X.1 i j k).symm⟩
  · rintro ⟨hdiag, htri⟩
    by_cases hne : Nonempty ι
    · obtain ⟨i₀⟩ := hne
      exact (sameOrbit_iff_baseTriangles_and_diag i₀ X Y).mpr ⟨hdiag, fun i j => htri i₀ i j⟩
    · refine ⟨1, ?_⟩
      funext i
      exact (hne ⟨i⟩).elim

/-- **(A1, orbit characterization by all loop products)** Two nonzero pair-data arrays lie in the
same orbit under the full `Kˣ` gauge group iff every directed loop product agrees on them. -/
theorem sameOrbit_iff_cycles (X Y : NonzeroPairData ι K) :
    SameOrbit X.1 Y.1 ↔
      ∀ (m : ℕ) (c : Fin (m + 1) → ι), cycleProd X.1 c = cycleProd Y.1 c := by
  constructor
  · rintro ⟨u, hu⟩ m c
    rw [← hu]
    exact (cycleProd_shiftAction u X.1 c).symm
  · intro hcyc
    rw [sameOrbit_iff_triangles_and_diag]
    refine ⟨fun i => ?_, fun i j k => ?_⟩
    · have h1 := hcyc 0 (fun _ => i)
      simpa [cycleProd_len1] using h1
    · have h3 := hcyc 2 (fun r : Fin 3 =>
        match r with
        | ⟨0, _⟩ => i
        | ⟨1, _⟩ => j
        | ⟨2, _⟩ => k)
      simpa [cycleProd_len3] using h3

/-- Generic factorization principle: if a map `inv` is shift-invariant and separates orbits on
nonzero pair data, then a function `F` is shift-invariant iff it factors through `inv`. -/
theorem shiftInvariant_iff_factors_of_separating {α β : Type*}
    (inv : NonzeroPairData ι K → β)
    (hinv_eq : ∀ X Y, inv X = inv Y ↔ SameOrbit X.1 Y.1)
    (F : NonzeroPairData ι K → α) :
    ShiftInvariant F ↔ ∃ g : β → α, ∀ X, F X = g (inv X) := by
  classical
  constructor
  · intro hF
    refine ⟨fun b => if h : ∃ X : NonzeroPairData ι K, inv X = b
        then F h.choose else F (onePairData ι K), fun X => ?_⟩
    dsimp only
    split_ifs with hex
    · exact shiftInvariant_of_sameOrbit hF ((hinv_eq X hex.choose).mp hex.choose_spec.symm)
    · exact (hex ⟨X, rfl⟩).elim
  · rintro ⟨g, hg⟩ u X
    rw [hg (shiftActionNZ u X), hg X]
    congr 1
    exact (hinv_eq (shiftActionNZ u X) X).mpr (sameOrbit_symm ⟨u, rfl⟩)

/-- **(A1, base triangles + diagonal factorization)** For finite `ι` with a base part `i₀ : ι`,
a function `F` on nonzero pair data is invariant under every clock-origin shift iff it factors
through the diagonal entries and the triangles through `i₀`. -/
theorem shiftInvariant_iff_factors_through_baseTriangles_and_diag
    [Fintype ι] {α : Type*} (i₀ : ι) (F : NonzeroPairData ι K → α) :
    ShiftInvariant F ↔
      ∃ g : (ι → K) × (ι → ι → K) → α,
        ∀ X : NonzeroPairData ι K, F X = g (diagEntry X.1, triangle X.1 i₀) := by
  apply shiftInvariant_iff_factors_of_separating
    (fun X => (diagEntry X.1, triangle X.1 i₀))
  intro X Y
  rw [Prod.mk.injEq, funext_iff, funext_iff]
  simp only [funext_iff]
  exact (sameOrbit_iff_baseTriangles_and_diag i₀ X Y).symm

/-- **(A1, cardinality-hypothesis form)** Whenever `1 ≤ Fintype.card ι`, there exists a base part
`i₀` such that shift-invariant functions on nonzero pair data are precisely those factoring through
the diagonal and the triangles through `i₀`. -/
theorem exists_base_shiftInvariant_iff_factors [Fintype ι] (hcard : 1 ≤ Fintype.card ι)
    {α : Type*} (F : NonzeroPairData ι K → α) :
    ∃ i₀ : ι, ShiftInvariant F ↔
      ∃ g : (ι → K) × (ι → ι → K) → α,
        ∀ X : NonzeroPairData ι K, F X = g (diagEntry X.1, triangle X.1 i₀) := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
  exact ⟨i₀, shiftInvariant_iff_factors_through_baseTriangles_and_diag i₀ F⟩

/-- **(A1, all triangles + diagonal factorization)** For finite `ι`, a function `F` on nonzero pair
data is shift-invariant iff it factors through the diagonal and all closed triangles
`X i j * X j k * X k i`. -/
theorem shiftInvariant_iff_factors_through_triangles_and_diag
    [Fintype ι] {α : Type*} (F : NonzeroPairData ι K → α) :
    ShiftInvariant F ↔
      ∃ g : (ι → K) × (ι → ι → ι → K) → α,
        ∀ X : NonzeroPairData ι K, F X = g (diagEntry X.1, triangle X.1) := by
  apply shiftInvariant_iff_factors_of_separating
    (fun X => (diagEntry X.1, triangle X.1))
  intro X Y
  rw [Prod.mk.injEq, funext_iff, funext_iff]
  simp only [funext_iff]
  exact (sameOrbit_iff_triangles_and_diag X Y).symm

/-- **(A1, all loop products factorization)** For finite `ι`, a function `F` on nonzero pair data
is shift-invariant iff it factors through the family of all closed cycle products `cycleProd`. -/
theorem shiftInvariant_iff_factors_through_cycles
    [Fintype ι] {α : Type*} (F : NonzeroPairData ι K → α) :
    ShiftInvariant F ↔
      ∃ g : ((m : ℕ) → (Fin (m + 1) → ι) → K) → α,
        ∀ X : NonzeroPairData ι K, F X = g (fun _ c => cycleProd X.1 c) := by
  refine shiftInvariant_iff_factors_of_separating
    (β := (m : ℕ) → (Fin (m + 1) → ι) → K)
    (fun X _ c => cycleProd X.1 c) ?_ F
  intro X Y
  constructor
  · intro h
    rw [sameOrbit_iff_cycles]
    intro m c
    exact congrFun (congrFun h m) c
  · intro h
    funext m c
    exact (sameOrbit_iff_cycles X Y).mp h m c

end OrbitCharacterization

section PhaseShifts

/-- Physical complex clock shifts have unit modulus and preserve each entry's magnitude. -/
theorem norm_shiftAction_of_phase {ι : Type*} (u : ClockShift ι ℂ)
    (hu : ∀ i, ‖(u i : ℂ)‖ = 1) (X : PairData ι ℂ) (i j : ι) :
    ‖shiftAction u X i j‖ = ‖X i j‖ := by
  simp [shiftAction, ← div_eq_mul_inv, hu]

/-- The all-ones array and `!![1, 2; 1/2, 1]` have the same directed loop products.
Their `(0, 1)` entries have different magnitudes, which distinguishes their phase orbits. -/
theorem equal_cycles_not_phase_orbit :
    let X : PairData (Fin 2) ℂ := (onePairData (Fin 2) ℂ).val
    let Y : PairData (Fin 2) ℂ := ![![1, 2], ![1 / 2, 1]]
    (∀ (m : ℕ) (c : Fin (m + 1) → Fin 2), cycleProd X c = cycleProd Y c) ∧
      ¬ ∃ u : ClockShift (Fin 2) ℂ, (∀ i, ‖(u i : ℂ)‖ = 1) ∧ shiftAction u X = Y := by
  dsimp only
  let g : ClockShift (Fin 2) ℂ := ![Units.mk0 2 (by norm_num), 1]
  have hg : shiftAction g (onePairData (Fin 2) ℂ).val = ![![1, 2], ![1 / 2, 1]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [shiftAction, g, onePairData, one_div]
  constructor
  · intro m c
    rw [← hg, cycleProd_shiftAction]
  · rintro ⟨u, hu, hY⟩
    have h := norm_shiftAction_of_phase u hu (onePairData (Fin 2) ℂ).val 0 1
    rw [hY] at h
    have hOne : ‖(1 : ℂ)‖ = 1 := by simpa only [Nat.cast_one] using Complex.norm_natCast 1
    norm_num [onePairData, hOne] at h

end PhaseShifts

section NonInvarianceOfEntries

variable {ι K : Type*} [DecidableEq ι] [Field K]

/-- A nontrivial shift at the source clock changes each nonzero off-diagonal entry from it. -/
theorem shiftAction_localized_ne (c : Kˣ) (hc : c ≠ 1) {i j : ι} (hij : i ≠ j)
    (X : PairData ι K) (hX : X i j ≠ 0) :
    shiftAction (fun k => if k = i then c else 1) X i j ≠ X i j := by
  simp only [shiftAction, hij.symm, ↓reduceIte, Units.val_one, inv_one, mul_one]
  intro heq
  have hc1 : (c : K) = 1 := by
    have hmul : (c : K) * X i j = 1 * X i j := by simpa using heq
    exact mul_right_cancel₀ hX hmul
  exact hc (Units.ext hc1)

/-- **(A2, pointwise shift)** Given a nontrivial unit `c ≠ 1` in `Kˣ` (possible whenever `|K| ≥ 3`,
in particular in every characteristic-zero field), two distinct parts `i ≠ j`, and pair data with
`X i j ≠ 0`, there is a clock-origin shift that strictly changes `X i j`. -/
theorem exists_shift_changing_entry (c : Kˣ) (hc : c ≠ 1) {i j : ι} (hij : i ≠ j)
    (X : PairData ι K) (hX : X i j ≠ 0) :
    ∃ u : ClockShift ι K, shiftAction u X i j ≠ X i j :=
  ⟨_, shiftAction_localized_ne c hc hij X hX⟩

/-- **(A2, non-invariance of off-diagonal entries over any field with `|K| ≥ 3`)** For `i ≠ j`,
the coordinate readout `X ↦ X i j` on nonzero pair data is not shift-invariant. -/
theorem entry_not_shiftInvariant_of_unit (c : Kˣ) (hc : c ≠ 1) {i j : ι} (hij : i ≠ j) :
    ¬ ShiftInvariant (fun X : NonzeroPairData ι K => X.1 i j) := by
  intro hinv
  obtain ⟨u, hu⟩ := exists_shift_changing_entry c hc hij (onePairData ι K).1 one_ne_zero
  exact hu (hinv u (onePairData ι K))

/-- **(A2, characteristic-zero fields)** Over any field of characteristic zero (`ℚ`, `ℝ`, `ℂ`),
for any `i ≠ j` and any nonzero pair data `X`, there is a clock shift changing `X i j`, and the
entry function `X ↦ X i j` is not shift-invariant. -/
theorem entry_not_shiftInvariant [CharZero K] {i j : ι} (hij : i ≠ j) :
    ¬ ShiftInvariant (fun X : NonzeroPairData ι K => X.1 i j) := by
  have h2ne0 : (2 : K) ≠ 0 := by norm_num
  have h2ne1 : Units.mk0 (2 : K) h2ne0 ≠ 1 := by
    intro h
    have hval : (2 : K) = 1 := congrArg Units.val h
    have h11 : (1 : K) + 1 = 1 + 0 := by
      rw [one_add_one_eq_two, add_zero]
      exact hval
    exact one_ne_zero (add_left_cancel h11)
  exact entry_not_shiftInvariant_of_unit (Units.mk0 (2 : K) h2ne0) h2ne1 hij

/-- **(A2, `|ι| ≥ 2` form)** Whenever `2 ≤ Fintype.card ι` and `[CharZero K]`, there exist
distinct parts `i ≠ j` whose pair entry `X ↦ X i j` fails to be shift-invariant. -/
theorem exists_noninvariant_entry_of_card_ge_two [Fintype ι] [CharZero K]
    (hcard : 2 ≤ Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧ ¬ ShiftInvariant (fun X : NonzeroPairData ι K => X.1 i j) := by
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact ⟨i, j, hij, entry_not_shiftInvariant hij⟩

end NonInvarianceOfEntries

section CentralClockSection

/-- Physical synchronising process establishing a common clock-origin convention across parts `ι`.

Physical principle (Einstein 1905, *Zur Elektrodynamik bewegter Körper*, §1): simultaneity
between spatially separated parts is not a priori given; it exists only where a physical
synchronising process connects the parts. -/
structure SyncProcess (ι : Type*) where
  /-- Type of physical signal or coupling carrier implementing synchronisation
  (Einstein 1905, §1). -/
  carrier : Type
  /-- Witness that the synchronising carrier is physically realised (Einstein 1905, §1). -/
  realised : Nonempty carrier
  /-- Binary relation recording which ordered pairs of parts are synchronised by the process
  (Einstein 1905, §1). -/
  connects : ι → ι → Prop
  /-- Every ordered pair of parts is linked by the synchronising process, allowing a common
  clock convention across all of `ι` (Einstein 1905, §1). -/
  all_connected : ∀ i j : ι, connects i j

/-- A central clock on pair data over parts `ι` and field `K`: a choice of gauge-fixed
representative per clock-shift orbit (a section of the shift action), backed by a physical
synchronising process (Einstein 1905, §1). -/
structure CentralClock (ι K : Type*) [Field K] where
  /-- Physical synchronising process that establishes the shared origin convention
  (Einstein 1905, §1). -/
  sync : SyncProcess ι
  /-- Representative-picking map fixing clock origins on each orbit. -/
  fix : PairData ι K → PairData ι K
  /-- The gauge-fixed representative lies in the same clock-shift orbit as the original array. -/
  fix_sameOrbit : ∀ X : PairData ι K, SameOrbit X (fix X)
  /-- The gauge-fixed representative is invariant under every clock-origin shift. -/
  fix_shiftInvariant : ∀ (u : ClockShift ι K) (X : PairData ι K),
    fix (shiftAction u X) = fix X

variable {ι K : Type*} [Field K]

theorem CentralClock.fix_eq_of_sameOrbit (C : CentralClock ι K) {X Y : PairData ι K}
    (h : SameOrbit X Y) : C.fix X = C.fix Y := by
  rcases h with ⟨u, rfl⟩
  exact (C.fix_shiftInvariant u X).symm

theorem CentralClock.fix_idempotent (C : CentralClock ι K) (X : PairData ι K) :
    C.fix (C.fix X) = C.fix X :=
  (C.fix_eq_of_sameOrbit (C.fix_sameOrbit X)).symm

/-- Given a `CentralClock`, the full `|ι| × |ι|` matrix state descends to a well-defined function
on the clock-shift orbit space. -/
def CentralClock.stateOfOrbit (C : CentralClock ι K) : Orbit ι K → PairData ι K :=
  Quotient.lift C.fix (fun _ _ h => C.fix_eq_of_sameOrbit h)

/-- **(A3, entry readout)** Given a `CentralClock`, every single entry `(i, j)` becomes a
well-defined function on the orbit space. -/
def CentralClock.entryOfOrbit (C : CentralClock ι K) (i j : ι) : Orbit ι K → K :=
  fun q => C.stateOfOrbit q i j

theorem CentralClock.stateOfOrbit_orbitOf (C : CentralClock ι K) (X : PairData ι K) :
    C.stateOfOrbit (orbitOf X) = C.fix X := rfl

theorem CentralClock.entryOfOrbit_orbitOf (C : CentralClock ι K) (i j : ι) (X : PairData ι K) :
    C.entryOfOrbit i j (orbitOf X) = C.fix X i j := rfl

/-- **(A3, faithful section)** The `|ι|²`-entry state produced by a `CentralClock` is a right
inverse to the orbit projection: every orbit is recovered from its clocked entries. -/
theorem CentralClock.orbitOf_stateOfOrbit (C : CentralClock ι K) (q : Orbit ι K) :
    orbitOf (C.stateOfOrbit q) = q := by
  refine Quotient.inductionOn q (fun X => ?_)
  exact Quotient.sound (sameOrbit_symm (C.fix_sameOrbit X))

/-- **(A3, injectivity of the clocked state)** Distinct orbits produce distinct clocked
`|ι| × |ι|` arrays. -/
theorem CentralClock.stateOfOrbit_injective (C : CentralClock ι K) :
    Function.Injective C.stateOfOrbit := by
  intro q₁ q₂ h
  have h1 := C.orbitOf_stateOfOrbit q₁
  have h2 := C.orbitOf_stateOfOrbit q₂
  rw [h] at h1
  exact h1.symm.trans h2

/-- **(A3, entry shift-invariance)** After fixing a `CentralClock`, each individual entry `(i, j)`
is shift-invariant and depends only on the orbit. -/
theorem CentralClock.entry_shiftInvariant (C : CentralClock ι K) (i j : ι) :
    ShiftInvariantAll (fun X => C.fix X i j) := by
  intro u X
  exact congrFun (congrFun (C.fix_shiftInvariant u X) i) j

/-- **(A3, loop preservation)** Fixing a `CentralClock` preserves every closed loop product
(in particular every triangle and diagonal entry). -/
theorem CentralClock.fix_preserves_cycles (C : CentralClock ι K) (X : PairData ι K)
    {m : ℕ} (c : Fin (m + 1) → ι) :
    cycleProd (C.fix X) c = cycleProd X c := by
  rcases C.fix_sameOrbit X with ⟨u, hu⟩
  rw [← hu]
  exact cycleProd_shiftAction u X c

/-- **(A3, existence from a synchronising process)** Any physical `SyncProcess ι` induces a
`CentralClock` (using choice to pick one representative per orbit). -/
noncomputable def CentralClock.ofSync (sync : SyncProcess ι) : CentralClock ι K where
  sync := sync
  fix X := Quotient.out (orbitOf X)
  fix_sameOrbit X := sameOrbit_symm (Quotient.exact (Quotient.out_eq (orbitOf X)))
  fix_shiftInvariant u X := by
    rw [orbitOf_shiftAction]

/-- Explicit master-clock gauge fixing on nonzero pair data relative to a base part `i₀ : ι`:
shifts by `u k = X i₀ k`, sending `X i j ↦ X i₀ i * X i j * (X i₀ j)⁻¹`. -/
def masterClockFix (i₀ : ι) (X : NonzeroPairData ι K) : NonzeroPairData ι K :=
  shiftActionNZ (fun k => Units.mk0 (X.1 i₀ k) (X.2 i₀ k)) X

theorem masterClockFix_sameOrbit (i₀ : ι) (X : NonzeroPairData ι K) :
    SameOrbit X.1 (masterClockFix i₀ X).1 :=
  ⟨fun k => Units.mk0 (X.1 i₀ k) (X.2 i₀ k), rfl⟩

theorem masterClockFix_shiftInvariant (i₀ : ι) (u : ClockShift ι K) (X : NonzeroPairData ι K) :
    masterClockFix i₀ (shiftActionNZ u X) = masterClockFix i₀ X := by
  apply Subtype.ext
  funext i j
  simp only [masterClockFix, shiftActionNZ, shiftAction, Units.val_mk0]
  have hX0j : X.1 i₀ j ≠ 0 := X.2 i₀ j
  have hui₀ : (u i₀ : K) ≠ 0 := Units.ne_zero _
  have hui : (u i : K) ≠ 0 := Units.ne_zero _
  have huj : (u j : K) ≠ 0 := Units.ne_zero _
  field_simp

theorem masterClockFix_baseRow (i₀ : ι) (X : NonzeroPairData ι K) (j : ι) :
    (masterClockFix i₀ X).1 i₀ j = diagEntry X.1 i₀ := by
  simp only [masterClockFix, shiftActionNZ, shiftAction, diagEntry, Units.val_mk0]
  have hX0j : X.1 i₀ j ≠ 0 := X.2 i₀ j
  field_simp

end CentralClockSection

end Unification.Clocks

-- Foundation audit for every theorem in Unification.Clocks
#print axioms Unification.Clocks.shiftAction_ne_zero
#print axioms Unification.Clocks.shiftAction_one
#print axioms Unification.Clocks.shiftAction_mul
#print axioms Unification.Clocks.shiftAction_inv_cancel
#print axioms Unification.Clocks.shiftAction_cancel_inv
#print axioms Unification.Clocks.shiftActionNZ_one
#print axioms Unification.Clocks.shiftActionNZ_mul
#print axioms Unification.Clocks.sameOrbit_refl
#print axioms Unification.Clocks.sameOrbit_symm
#print axioms Unification.Clocks.sameOrbit_trans
#print axioms Unification.Clocks.sameOrbit_equivalence
#print axioms Unification.Clocks.orbitOf_shiftAction
#print axioms Unification.Clocks.orbitOf_eq_iff
#print axioms Unification.Clocks.shiftInvariant_of_sameOrbit
#print axioms Unification.Clocks.shift_unique_up_to_global_scalar
#print axioms Unification.Clocks.diagEntry_shiftAction
#print axioms Unification.Clocks.twoCycle_shiftAction
#print axioms Unification.Clocks.triangle_shiftAction
#print axioms Unification.Clocks.cycleProd_shiftAction
#print axioms Unification.Clocks.cycleProd_len1
#print axioms Unification.Clocks.cycleProd_len3
#print axioms Unification.Clocks.sameOrbit_iff_baseTriangles_and_baseDiag
#print axioms Unification.Clocks.sameOrbit_iff_baseTriangles_and_diag
#print axioms Unification.Clocks.sameOrbit_iff_triangles_and_diag
#print axioms Unification.Clocks.sameOrbit_iff_cycles
#print axioms Unification.Clocks.shiftInvariant_iff_factors_of_separating
#print axioms Unification.Clocks.shiftInvariant_iff_factors_through_baseTriangles_and_diag
#print axioms Unification.Clocks.exists_base_shiftInvariant_iff_factors
#print axioms Unification.Clocks.shiftInvariant_iff_factors_through_triangles_and_diag
#print axioms Unification.Clocks.shiftInvariant_iff_factors_through_cycles
#print axioms Unification.Clocks.norm_shiftAction_of_phase
#print axioms Unification.Clocks.equal_cycles_not_phase_orbit
#print axioms Unification.Clocks.shiftAction_localized_ne
#print axioms Unification.Clocks.exists_shift_changing_entry
#print axioms Unification.Clocks.entry_not_shiftInvariant_of_unit
#print axioms Unification.Clocks.entry_not_shiftInvariant
#print axioms Unification.Clocks.exists_noninvariant_entry_of_card_ge_two
#print axioms Unification.Clocks.CentralClock.fix_eq_of_sameOrbit
#print axioms Unification.Clocks.CentralClock.fix_idempotent
#print axioms Unification.Clocks.CentralClock.stateOfOrbit_orbitOf
#print axioms Unification.Clocks.CentralClock.entryOfOrbit_orbitOf
#print axioms Unification.Clocks.CentralClock.orbitOf_stateOfOrbit
#print axioms Unification.Clocks.CentralClock.stateOfOrbit_injective
#print axioms Unification.Clocks.CentralClock.entry_shiftInvariant
#print axioms Unification.Clocks.CentralClock.fix_preserves_cycles
#print axioms Unification.Clocks.masterClockFix_sameOrbit
#print axioms Unification.Clocks.masterClockFix_shiftInvariant
#print axioms Unification.Clocks.masterClockFix_baseRow
