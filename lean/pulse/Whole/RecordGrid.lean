import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Pi.Interval
import Mathlib.Tactic

/-! Characters and real-data interpolation on a finite rectangular Fourier grid. -/

namespace Whole
open scoped BigOperators ComplexConjugate
open Finset Filter Topology

abbrev Wave := Fin 3 → ℤ
abbrev FourierVector := Fin 3 → ℂ
abbrev RectGrid (n : Fin 3 → ℕ) := ∀ i, ZMod (n i)
abbrev CubeMode (K : ℕ) := ↥(Finset.Icc (fun _ : Fin 3 => -(K : ℤ)) (fun _ => (K : ℤ)))
abbrev FourierTable (K : ℕ) := CubeMode K → FourierVector
abbrev quadSide (K : ℕ) (_ : Fin 3) := 3*K+1

/-- The Fourier character at a site of a rectangular grid. -/
noncomputable def gridPhase (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (s : RectGrid n) (k : Wave) : ℂ :=
  ∏ i, ZMod.stdAddChar ((k i : ZMod (n i)) * s i)

theorem gridPhase_add (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (s : RectGrid n) (p q : Wave) :
    gridPhase n s (p+q) = gridPhase n s p * gridPhase n s q := by
  simp [gridPhase, add_mul, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem gridPhase_orthogonality (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (k : Wave) :
    (∑ s : RectGrid n, gridPhase n s k) =
      if (∀ i, (k i : ZMod (n i)) = 0) then (∏ i, (n i : ℂ)) else 0 := by
  classical
  have one (i : Fin 3) : (∑ t : ZMod (n i), ZMod.stdAddChar ((k i : ZMod (n i))*t)) =
      if (k i : ZMod (n i)) = 0 then (n i : ℂ) else 0 := by
    split_ifs with h
    · simp [h, AddChar.map_zero_eq_one, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar _ h)
  unfold gridPhase
  rw [← Fintype.prod_sum (fun i (t : ZMod (n i)) => ZMod.stdAddChar ((k i : ZMod (n i))*t))]
  simp_rw [one]
  split_ifs with h
  · simp [h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Representative frequencies of a rectangular grid. -/
def centeredWave {n : Fin 3 → ℕ} (p : RectGrid n) : Wave := fun i => (p i).valMinAbs

noncomputable def gridVolume (n : Fin 3 → ℕ) : ℂ := ∏ i, (n i : ℂ)

theorem gridVolume_ne_zero (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] : gridVolume n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.cast_ne_zero.mpr (NeZero.ne _)

theorem phase_finite_duality (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (s t p : RectGrid n) :
    gridPhase n t (-(centeredWave p)) * gridPhase n s (centeredWave p) =
      gridPhase n p (centeredWave (s-t)) := by
  simp only [gridPhase, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply, Int.cast_neg, centeredWave, ZMod.coe_valMinAbs,
    Pi.sub_apply, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- Centered trigonometric interpolation of prescribed real grid values. -/
noncomputable def interpolateGrid (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    (RectGrid n → ℝ) →ₗ[ℝ] (RectGrid n → ℂ) where
  toFun a p := (gridVolume n)⁻¹ *
    ∑ t, (a t : ℂ) * gridPhase n t (-(centeredWave p))
  map_add' a b := by ext; simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c a := by
    funext p
    simp [Complex.real_smul, mul_assoc, ← Finset.mul_sum, mul_left_comm]

theorem interpolateGrid_at_site (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (a : RectGrid n → ℝ) (s : RectGrid n) :
    (∑ p, interpolateGrid n a p * gridPhase n s (centeredWave p)) = (a s : ℂ) := by
  classical
  change (∑ p, (gridVolume n)⁻¹ * _ * _) = _
  simp only [mul_assoc (gridVolume n)⁻¹, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have f (t p : RectGrid n) : (a t : ℂ) * gridPhase n t (-centeredWave p) * gridPhase n s (centeredWave p) =
      (a t : ℂ) * gridPhase n p (centeredWave (s-t)) := by rw [mul_assoc, phase_finite_duality]
  simp_rw [f, ← Finset.mul_sum, gridPhase_orthogonality, centeredWave, ZMod.coe_valMinAbs, Pi.sub_apply]
  have test (t : RectGrid n) : (∀ i, s i - t i = 0) ↔ s = t := by simp only [sub_eq_zero, funext_iff]
  simp_rw [test, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (gridVolume n)⁻¹ * ((a s : ℂ) * gridVolume n) = _
  rw [mul_left_comm, inv_mul_cancel₀ (gridVolume_ne_zero n), mul_one]

abbrev RetainedSite (n : Fin 3 → ℕ) := {s : RectGrid n // s 2 ≠ 0}

/-- On each vertical line fill the omitted plane with the negative sum. -/
noncomputable def fillPlane (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    (RetainedSite n → ℝ) →ₗ[ℝ] (RectGrid n → ℝ) where
  toFun a s := if h : s 2 ≠ 0 then a ⟨s,h⟩ else
    -∑ t : {t : ZMod (n 2) // t ≠ 0}, a ⟨Function.update s 2 t.val, by simpa using t.property⟩
  map_add' a b := by
    funext s
    by_cases h : s 2 = 0 <;> simp [h, Finset.sum_add_distrib]
    abel
  map_smul' c a := by funext s; by_cases h : s 2 = 0 <;> simp [h, Finset.mul_sum]

theorem fillPlane_line_sum (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] (a : RetainedSite n → ℝ) (s : RectGrid n) :
    ∑ t : ZMod (n 2), fillPlane n a (Function.update s 2 t) = 0 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod (n 2)))]
  have rest : (∑ t ∈ Finset.univ.erase (0 : ZMod (n 2)), fillPlane n a (Function.update s 2 t)) =
      ∑ t : {t : ZMod (n 2) // t ≠ 0}, a ⟨Function.update s 2 t.val, by simpa using t.property⟩ := by
    apply Finset.sum_bij (fun t ht => (⟨t,(Finset.mem_erase.mp ht).1⟩ : {t : ZMod (n 2) // t ≠ 0}))
    · simp
    · intro x _ y _ eq; exact congrArg Subtype.val eq
    · intro t _; exact ⟨t.val,Finset.mem_erase.mpr ⟨t.property,Finset.mem_univ _⟩,rfl⟩
    · intro t ht; simp [fillPlane, (Finset.mem_erase.mp ht).1]
  rw [rest]
  simp [fillPlane, Function.update_idem]

/-- The volume of the retained rectangular grid, with the last zero plane removed. -/
theorem retained_site_count (n : Fin 3 → ℕ) [∀ i, NeZero (n i)] :
    Fintype.card (RetainedSite n) = n 0 * n 1 * (n 2-1) := by
  let e : RetainedSite n ≃ ZMod (n 0) × ZMod (n 1) × {t : ZMod (n 2) // t ≠ 0} :=
    { toFun := fun s => (s.val 0,s.val 1,⟨s.val 2,s.property⟩)
      invFun := fun ⟨i,j,t⟩ => ⟨Fin.cons i (Fin.cons j (Fin.cons t.val finZeroElim)),t.property⟩
      left_inv := fun s => Subtype.ext (by funext i; fin_cases i <;> rfl)
      right_inv := fun ⟨_,_,_⟩ => rfl }
  rw [Fintype.card_congr e]
  simp [ZMod.card, mul_assoc]

end Whole
