import DimensionalUnification.Hangs.RecordCone

/-!
# Area counts registrations exactly when the record is synchronised

The core assumes that horizon area counts what crossings register (`Chain.Registers.area_counts`). That is a statement about a
change. Under it lies a static one: a patch of the record holds as many registrations as its area. This file derives the
static one.

A patch is `a` steps along one direction by `b` along another. `RecordCone` gives it an area, by the record's own interval. The
record gives it a number of registrations.

* `patch_card`, `patch_written`: a synchronised record with shared separations holds exactly `a b` registrations on the patch,
  one for each combination.
* `area_eq`: the area of the patch is `(T / L X)(T / L Y) a b`.
* `area_counts_iff`: with three or more directions, area equals the number of registrations on every patch exactly when
  `T = L X` in every direction. That is synchronisation, and by `RecordCone.minkowski_iff` it is also Minkowski's interval. With two
  directions it is not enough: `two_directions_fail`.

**What this leaves of `area_counts`.** The change. A synchronised record is full: every combination is written, so it cannot
register more without more patch. That a crossing adds patch for exactly what it registers, and that the horizon's area is this area,
stay assumed. The record here is flat; nothing is said about curvature.
-/

namespace DimensionalUnification.AreaFromSync

open DimensionalUnification.S6 DimensionalUnification.RecordCone
open Matrix Finset

noncomputable section

/-! ## 1. The registrations on a patch -/

section Count

variable {m : ℕ} {L : Fin m → ℕ} [∀ X, NeZero (L X)]

/-- The combinations within `a` steps along `X` and `b` steps along `Y` of `c`. -/
def patch (c : S6b.Phase L) (X Y : Fin m) (a b : ℕ) : Finset (S6b.Phase L) :=
  (range a ×ˢ range b).image fun p => c + p.1 • S6b.axis L X + p.2 • S6b.axis L Y

omit [∀ X, NeZero (L X)] in
/-- A patch within the extents holds `a b` combinations. -/
theorem patch_card (c : S6b.Phase L) {X Y : Fin m} (hXY : X ≠ Y) {a b : ℕ} (ha : a ≤ L X) (hb : b ≤ L Y) :
    (patch c X Y a b).card = a * b := by
  rw [patch, card_image_of_injOn, card_product, card_range, card_range]
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' h
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  have cast : ∀ {Z : Fin m} {k k' : ℕ}, k < L Z → k' < L Z → (k : ZMod (L Z)) = k' → k = k' := fun hk hk' e => by
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at e
  have h1 := congrFun h X
  have h2 := congrFun h Y
  simp only [Pi.add_apply, Pi.smul_apply, S6b.axis, Pi.single_eq_same, Pi.single_eq_of_ne hXY,
    Pi.single_eq_of_ne hXY.symm, smul_zero, add_zero, nsmul_one, add_right_inj] at h1 h2
  exact Prod.ext (cast (hp.1.trans_le ha) (hp'.1.trans_le ha) h1) (cast (hp.2.trans_le hb) (hp'.2.trans_le hb) h2)

/-- In a synchronised record with shared separations all of them are registrations. -/
theorem patch_written {S : Set (S6b.Phase L)} {T : ℕ} (hT : ∀ X, L X = T) (hsh : S6b.SeparationsShared S T)
    {r : S6b.Phase L} (hr : r ∈ S) (c : S6b.Phase L) (X Y : Fin m) (a b : ℕ) : (patch c X Y a b : Set (S6b.Phase L)) ⊆ S :=
  fun _ _ => S6b.all_written hT hsh hr _

end Count

/-! ## 2. The area of a patch -/

variable {m : ℕ} {T : ℝ} {L : Fin m → ℝ} {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}

/-- The area spanned by two displacements, by the interval `g`. -/
def area (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (u v : Fin (m + 1) → ℝ) : ℝ :=
  √(quad g u * quad g v - (u ⬝ᵥ (g *ᵥ v)) ^ 2)

/-- **The area of a patch of the record**, in ticks. -/
theorem area_eq (h : RecordInterval T L g) (h0 : g 0 0 = -1) (hT : 0 < T) (hL : ∀ X, 0 < L X) {X Y : Fin m} (hXY : X ≠ Y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    area g (Pi.single X.succ a) (Pi.single Y.succ b) = T / L X * (T / L Y) * (a * b) := by
  have e := h.interval_eq fun X => (hL X).ne'
  rw [h0, neg_neg, one_smul] at e
  have hne : X.succ ≠ Y.succ := fun h => hXY (Fin.succ_injective _ h)
  have hX := div_pos hT (hL X)
  have hY := div_pos hT (hL Y)
  rw [area, show quad g (Pi.single X.succ a) * quad g (Pi.single Y.succ b) -
      ((Pi.single X.succ a : Fin (m + 1) → ℝ) ⬝ᵥ (g *ᵥ Pi.single Y.succ b)) ^ 2 =
      (T / L X * (T / L Y) * (a * b)) ^ 2 by
    rw [e]
    simp only [quad, mulVec_diagonal, single_dotProduct, Pi.single_eq_same, Pi.single_eq_of_ne hne, Fin.cons_succ]
    ring]
  exact Real.sqrt_sq (by positivity)

/-- **Area counts registrations exactly when the record is synchronised**, in a record of three or more directions. -/
theorem area_counts_iff (h : RecordInterval T L g) (h0 : g 0 0 = -1) (hT : 0 < T) (hL : ∀ X, 0 < L X) (hm : 3 ≤ m) :
    (∀ X Y : Fin m, X ≠ Y → ∀ a b : ℕ, area g (Pi.single X.succ (a : ℝ)) (Pi.single Y.succ (b : ℝ)) = (a * b : ℕ)) ↔
      ∀ X, T = L X := by
  constructor
  · intro hA
    have p : ∀ X Y : Fin m, X ≠ Y → T / L X * (T / L Y) = 1 := fun X Y hXY => by
      have := hA X Y hXY 1 1
      rw [area_eq h h0 hT hL hXY (by simp) (by simp)] at this
      simpa using this
    intro X
    obtain ⟨Y, hY⟩ := Finset.exists_mem_ne (s := (univ : Finset (Fin m))) (by simp; omega) X
    obtain ⟨Z, hZ, hZX⟩ := Finset.exists_mem_ne (s := (univ : Finset (Fin m)).erase Y) (by simp; omega) X
    have hZY : Z ≠ Y := (mem_erase.1 hZ).1
    have h1 := p X Y hY.2.symm
    have h2 := p X Z hZX.symm
    have h3 := p Y Z hZY.symm
    have hx := div_pos hT (hL X)
    have : (T / L X) ^ 2 = 1 := by
      calc (T / L X) ^ 2 = (T / L X) ^ 2 * (T / L Y * (T / L Z)) := by rw [h3, mul_one]
        _ = (T / L X * (T / L Y)) * (T / L X * (T / L Z)) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    exact (div_eq_one_iff_eq (hL X).ne').1 (by nlinarith)
  · intro hs X Y hXY a b
    rw [area_eq h h0 hT hL hXY (by positivity) (by positivity), ← hs X, ← hs Y, div_self hT.ne']
    push_cast
    ring

/-- So area counts registrations exactly when the record's interval is Minkowski's. -/
theorem area_counts_iff_minkowski (h : RecordInterval T L g) (h0 : g 0 0 = -1) (hT : 0 < T) (hL : ∀ X, 0 < L X) (hm : 3 ≤ m) :
    (∀ X Y : Fin m, X ≠ Y → ∀ a b : ℕ, area g (Pi.single X.succ (a : ℝ)) (Pi.single Y.succ (b : ℝ)) = (a * b : ℕ)) ↔
      g = minkowskiMatrix (m + 1) :=
  (area_counts_iff h h0 hT hL hm).trans (h.minkowski_iff hT hL h0).symm

/-- With two directions area can count registrations on every patch without synchronisation: `T = 2`, extents `1` and `4`. -/
theorem two_directions_fail : ∃ (T : ℝ) (L : Fin 2 → ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ), RecordInterval T L g ∧ g 0 0 = -1 ∧
    (∀ X Y : Fin 2, X ≠ Y → ∀ a b : ℕ, area g (Pi.single X.succ (a : ℝ)) (Pi.single Y.succ (b : ℝ)) = (a * b : ℕ)) ∧
      ¬ ∀ X, T = L X := by
  have hI : RecordInterval (2 : ℝ) (![1, 4] : Fin 2 → ℝ) (diagonal (![-1, 4, 1 / 4] : Fin 3 → ℝ)) :=
    { symm := isSymm_diagonal _
      blind := fun X v => by
        fin_cases X <;> simp [quad, mulVec_diagonal, dotProduct, Fin.sum_univ_three, Function.update]
      light := fun X => by
        fin_cases X <;> simp [quad, turn, mulVec_diagonal, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;> norm_num }
  refine ⟨2, ![1, 4], _, hI, by simp, fun X Y hXY a b => ?_, fun h => by have := h 0; norm_num at this⟩
  rw [area_eq hI (by simp) (by norm_num) (fun X => by fin_cases X <;> norm_num) hXY (by positivity) (by positivity)]
  fin_cases X <;> fin_cases Y <;> simp at hXY ⊢ <;> ring

end

end DimensionalUnification.AreaFromSync

#print axioms DimensionalUnification.AreaFromSync.patch_card
#print axioms DimensionalUnification.AreaFromSync.patch_written
#print axioms DimensionalUnification.AreaFromSync.area_eq
#print axioms DimensionalUnification.AreaFromSync.area_counts_iff
#print axioms DimensionalUnification.AreaFromSync.area_counts_iff_minkowski
#print axioms DimensionalUnification.AreaFromSync.two_directions_fail
