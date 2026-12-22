import DimensionalUnification.Core.Chain
import DimensionalUnification.Hangs.IsotropyFromSync

/-!
# The record's directions carry the horizon's light cone

`S6b` has a record with a count and `m` phase directions. The core has a horizon in a spacetime of dimension `d` with
Minkowski's cone. This file joins them: the core's cone and its dimension come from the record.

A displacement in the record is a count together with a phase along each direction, all in ticks: a vector on `Fin (m + 1)`
with the count first. An interval on displacements is a symmetric matrix `g`. Two things are asked of it (`RecordInterval`):

* `blind`: it does not tell a phase from its reverse. The record cannot either: reversing one direction leaves the relation
  "registers" unchanged (`registers_reverse`, proved).
* `light`: a full turn is light-like. Along each direction the count `T` passes while the phase runs through its extent `L X`.

**Results.**
* `interval_eq`: such an interval is `-t² + ∑ (T / L X)² x²` up to a factor. There is one time direction and `m` space
  directions, whatever the extents are.
* `minkowski_iff`: in ticks it is Minkowski's exactly when `T = L X` in every direction. By `S6b.count_eq_extent` that is
  synchronisation.
* `einstein_of_record`: for a synchronised record with three directions, the count of registrations grows as `n^(9/4)`, and no
  light-like crossing wastes heat exactly when Einstein's equation holds for the record's own interval. The core's hypothesis
  `3 ≤ d` is not assumed: `d` is three directions and a count.

**What this leaves assumed.** That there is an interval and that it is quadratic (a smooth limit of the record); `light`; that
the horizon's frame at each point is the record's count and directions; and the inputs of `S6b` and of the core. The number
three is an input of `S6b`; `ThreeSlots` gets it from a registration between two holders.
-/

namespace DimensionalUnification.RecordCone

open DimensionalUnification.S6
open Matrix

noncomputable section

/-! ## 1. The record cannot tell a phase from its reverse -/

section Reverse

variable {m : ℕ} {L : Fin m → ℕ} [∀ X, NeZero (L X)]

/-- Reverse the phase along `X`. -/
def reverse (X : Fin m) (c : S6b.Phase L) : S6b.Phase L := Function.update c X (-c X)

omit [∀ X, NeZero (L X)] in
theorem reverse_reverse (X : Fin m) (c : S6b.Phase L) : reverse X (reverse X c) = c := by
  simp [reverse]

omit [∀ X, NeZero (L X)] in
/-- **The relation "registers" is unchanged when a phase is reversed**, in a record with every combination written and every
extent equal to the count. -/
theorem registers_reverse {T : ℕ} (hT : ∀ X, L X = T) (X : Fin m) (r c : S6b.Phase L) :
    S6b.Registers Set.univ T (reverse X r) (reverse X c) ↔ S6b.Registers Set.univ T r c := by
  have key : ∀ r c : S6b.Phase L, S6b.Registers Set.univ T r c →
      S6b.Registers Set.univ T (reverse X r) (reverse X c) := by
    rintro r c ⟨-, Y, k, hk, rfl⟩
    refine ⟨Set.mem_univ _, Y, ?_⟩
    by_cases hY : Y = X
    · subst hY
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ⟨0, hk, by simp⟩
      · refine ⟨T - k, by omega, ?_⟩
        funext Z
        by_cases hZ : Z = Y
        · subst hZ
          have h0 : ((T : ℕ) : ZMod (L Z)) = 0 := by rw [← hT Z]; exact ZMod.natCast_self _
          simp [reverse, S6b.axis, Nat.cast_sub hk.le, h0]
          ring
        · simp [reverse, S6b.axis, hZ]
    · refine ⟨k, hk, ?_⟩
      funext Z
      by_cases hZ : Z = X
      · subst hZ
        simp [reverse, S6b.axis, Ne.symm hY]
      · simp [reverse, hZ]
  refine ⟨fun h => ?_, key r c⟩
  simpa only [reverse_reverse] using key _ _ h

end Reverse

/-! ## 2. The interval -/

variable {m : ℕ}

/-- The interval of a displacement. -/
def quad {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ := v ⬝ᵥ (g *ᵥ v)

/-- One full turn along `X`: the count `T` passes while the phase runs through its extent. -/
def turn (T : ℝ) (L : Fin m → ℝ) (X : Fin m) : Fin (m + 1) → ℝ := Pi.single 0 T + Pi.single X.succ (L X)

/-- An interval on the record's displacements that sees no more than the record does. -/
structure RecordInterval (T : ℝ) (L : Fin m → ℝ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Prop where
  symm : g.IsSymm
  /-- It does not tell a phase from its reverse. -/
  blind : ∀ (X : Fin m) v, quad g (Function.update v X.succ (-v X.succ)) = quad g v
  /-- A full turn is light-like. -/
  light : ∀ X, quad g (turn T L X) = 0

theorem quad_pair {d : ℕ} {g : Matrix (Fin d) (Fin d) ℝ} (hg : g.IsSymm) {i j : Fin d} (a b : ℝ) :
    quad g (Pi.single i a + Pi.single j b) = a ^ 2 * g i i + 2 * a * b * g i j + b ^ 2 * g j j := by
  have hs : g j i = g i j := hg.apply i j
  simp only [quad, mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single, Pi.smul_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, col_apply, hs]
  ring

variable {T : ℝ} {L : Fin m → ℝ} {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}

namespace RecordInterval

theorem off_diag (h : RecordInterval T L g) {i : Fin (m + 1)} {X : Fin m} (hi : i ≠ X.succ) : g i X.succ = 0 := by
  have h1 := h.blind X (Pi.single i 1 + Pi.single X.succ 1)
  have e : Function.update (Pi.single i 1 + Pi.single X.succ 1 : Fin (m + 1) → ℝ) X.succ
      (-(Pi.single i 1 + Pi.single X.succ 1 : Fin (m + 1) → ℝ) X.succ) = Pi.single i 1 + Pi.single X.succ (-1) := by
    funext j
    by_cases hj : j = X.succ
    · subst hj; simp [Ne.symm hi]
    · simp [hj]
  rw [e, quad_pair h.symm, quad_pair h.symm] at h1
  linarith

/-- **The interval is forced up to a factor**: one time direction, and in every other direction the same sign. -/
theorem interval_eq (h : RecordInterval T L g) (hL : ∀ X, L X ≠ 0) :
    g = (-g 0 0) • diagonal (Fin.cons (-1) fun X => (T / L X) ^ 2) := by
  ext i j
  rw [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    refine Fin.cases ?_ (fun X => ?_) i
    · simp
    · have h1 := h.light X
      rw [turn, quad_pair h.symm, h.off_diag (Fin.succ_ne_zero X).symm] at h1
      have := hL X
      rw [Fin.cons_succ]
      field_simp
      linarith
  · rw [ite_eq_right hij, mul_zero]
    revert hij
    refine Fin.cases (fun hij => ?_) (fun X hij => h.off_diag hij) j
    revert hij
    refine Fin.cases (fun hij => absurd rfl hij) (fun X hij => ?_) i
    rw [← h.symm.apply, h.off_diag (Ne.symm hij)]

end RecordInterval

theorem minkowskiMatrix_eq (m : ℕ) : minkowskiMatrix (m + 1) = diagonal (Fin.cons (-1) fun _ => 1) := by
  unfold minkowskiMatrix
  congr 1
  funext i
  refine Fin.cases (by simp) (fun X => by simp) i

namespace RecordInterval

/-- **In ticks the interval is Minkowski's exactly when the record is synchronised**: the count equals every extent. -/
theorem minkowski_iff (h : RecordInterval T L g) (hT : 0 < T) (hL : ∀ X, 0 < L X) (h0 : g 0 0 = -1) :
    g = minkowskiMatrix (m + 1) ↔ ∀ X, T = L X := by
  have e := h.interval_eq fun X => (hL X).ne'
  rw [h0, neg_neg, one_smul] at e
  rw [e, minkowskiMatrix_eq, diagonal_injective.eq_iff]
  constructor
  · intro hd X
    have := congrFun hd X.succ
    rw [Fin.cons_succ, Fin.cons_succ] at this
    have hp := div_pos hT (hL X)
    exact (div_eq_one_iff_eq (hL X).ne').1 (by nlinarith)
  · intro hs
    congr 1
    funext X
    rw [hs X, div_self (hL X).ne', one_pow]

/-- Such intervals exist, whatever the extents are. -/
theorem of_diagonal {s : Fin m → ℝ} (h : ∀ X, T ^ 2 = s X * L X ^ 2) : RecordInterval T L (diagonal (Fin.cons (-1) s)) where
  symm := isSymm_diagonal _
  blind X v := by
    simp only [quad, mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = X.succ
    · subst hi; simp
    · simp [hi]
  light X := by
    rw [turn, quad_pair (isSymm_diagonal _), diagonal_apply_eq, diagonal_apply_eq, diagonal_apply_ne _ (Fin.succ_ne_zero X).symm,
      Fin.cons_zero, Fin.cons_succ]
    linarith [h X]

/-- Minkowski's is one for every synchronised record. -/
theorem minkowski (T : ℝ) : RecordInterval T (fun _ : Fin m => T) (minkowskiMatrix (m + 1)) :=
  minkowskiMatrix_eq m ▸ of_diagonal fun _ => (one_mul _).symm

end RecordInterval

/-! ## 3. The join -/

open DimensionalUnification.S6b Finset in
/-- **The record and the horizon joined.** A record of `n³` histories with three directions, synchronised and
with shared separations, and an interval that sees no more than the record does, in units where a tick of count has interval
`-1`. Then `V = n^(9/4)`, and no light-like crossing wastes heat exactly when Einstein's equation holds for that interval. -/
theorem einstein_of_record {n : ℕ} [NeZero n] (hn : 1 < n) {L : Fin 3 → ℕ} [∀ X, NeZero (L X)]
    (φ : (Fin 3 → ZMod n) → Phase L) {ζ : Fin 3 → ℂ} (hζ : ∀ X, IsPrimitiveRoot (ζ X) (L X))
    (hsync : ∀ c ∈ univ.image φ, ∀ X,
      Separates (ζ X) (L X) (univ.filter (φ · = c)).card ∧ NoWinding (ζ X) (univ.filter (φ · = c)).card)
    {r : Phase L} (hr : r ∈ univ.image φ)
    (hsh : SeparationsShared (univ.image φ : Set (Phase L)) (univ.filter (φ · = r)).card)
    {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : RecordInterval (m := 3) ((univ.filter (φ · = r)).card : ℝ) (fun X => (L X : ℝ)) g) (h0 : g 0 0 = -1)
    {M : Type*} {F : SpacetimeHorizonField M 4} (R : Chain.Registers F) :
    Real.logb n (univ.image φ).card = 9 / 4 ∧
      ∃ cone : ∀ k, quad g k = 0 ∧ k ≠ 0 ↔ IsNull k,
        (∀ x k (hk : quad g k = 0 ∧ k ≠ 0), (R.crossing x k ((cone k).1 hk)).waste = 0) ↔
          ∃ Λ : ℝ, ∀ x : M, F.R x - ((1 / 2 : ℝ) * (g * F.R x).trace) • g + Λ • g =
            (8 * Real.pi * newtonG F.ħ F.η) • F.T x := by
  refine ⟨(nine_fourths_of_sync hn φ hζ hsync hr hsh).1, ?_⟩
  have hT : 0 < (univ.filter (φ · = r)).card := by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hr
    exact Finset.card_pos.2 ⟨x, by simp [hx]⟩
  have hL : ∀ X, 0 < L X := fun X => Nat.pos_of_ne_zero (NeZero.ne _)
  have hTL : ∀ X, (univ.filter (φ · = r)).card = L X := fun X =>
    (count_eq_extent (hζ X) (hL X) hT).1 (hsync r hr X)
  obtain rfl : g = minkowskiMatrix 4 :=
    (hg.minkowski_iff (by exact_mod_cast hT) (fun X => by exact_mod_cast hL X) h0).2 fun X => by exact_mod_cast hTL X
  refine ⟨fun k => Iff.rfl, ?_⟩
  exact R.einstein_iff_nothing_wasted (by norm_num)

end

end DimensionalUnification.RecordCone

#print axioms DimensionalUnification.RecordCone.registers_reverse
#print axioms DimensionalUnification.RecordCone.RecordInterval.interval_eq
#print axioms DimensionalUnification.RecordCone.RecordInterval.minkowski_iff
#print axioms DimensionalUnification.RecordCone.RecordInterval.minkowski
#print axioms DimensionalUnification.RecordCone.einstein_of_record
