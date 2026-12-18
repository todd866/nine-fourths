import Unification.HilbertHydrodynamics.PrimeSampling
import Unification.HilbertHydrodynamics.IntensityForecast
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.PSeries

/-!
# A fixed detector on the whole prime spectrum

The same sampling interval and a square-summable detector work at every
history length. A reference component gives a nonzero common record.
All preparations used below have finite support and the same squared norm.
-/

noncomputable section
namespace HilbertSpine.Observation
open Unification.Primes Bath
open scoped Matrix

/-- Invert a finite family of samples after accounting for detector weights.
Rescaling to unit squared norm leaves one positive real pulse. -/
theorem pulse {n : ℕ} (z : Fin n → ℂ) (hz : Function.Injective z)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (target : Fin n) :
    ∃ (c : Fin n → ℂ) (a : ℝ), 0 < a ∧ ∑ j, ‖c j‖ ^ 2 = 1 ∧
      ∀ k : Fin n, ∑ j, (w j : ℂ) * c j * z j ^ k.val =
        if k = target then (a : ℂ) else 0 := by
  let A := (Matrix.vandermonde z)ᵀ
  have inv : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, show A = (Matrix.vandermonde z)ᵀ from rfl,
      Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  obtain ⟨u, hu⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr inv)
    (fun k => if k = target then 1 else 0)
  let v (j : Fin n) := u j / (w j : ℂ)
  have hu' (k : Fin n) :
      ∑ j, (w j : ℂ) * v j * z j ^ k.val = if k = target then 1 else 0 := by
    have undo (j : Fin n) : (w j : ℂ) * v j = u j :=
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hw j).ne')
    simp_rw [undo]
    simpa only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply, mul_comm] using congrFun hu k
  have exists_pos : ∃ i, v i ≠ 0 := by
    by_contra! h
    simpa [h] using hu' target
  obtain ⟨i, hi⟩ := exists_pos
  let E := ∑ j, ‖v j‖ ^ 2
  have pos : 0 < E := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) _⟩
  let a := (Real.sqrt E)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos_of_pos pos)
  refine ⟨fun j => (a : ℂ) * v j, a, ha, ?_, ?_⟩
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      mul_pow, ← Finset.mul_sum]
    exact show a^2 * E = 1 from by
      rw [show a = (Real.sqrt E)⁻¹ from rfl, inv_pow, Real.sq_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  · intro k
    calc
      _ = (a : ℂ) * ∑ j, (w j : ℂ) * v j * z j ^ k.val := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [hu']; split <;> simp

/-- These weights are fixed independently of the clock and preparation. -/
def weight (p : Nat.Primes) := (p.val : ℝ)⁻¹

theorem weight_pos (p : Nat.Primes) : 0 < weight p :=
  inv_pos.mpr (by exact_mod_cast p.property.pos)

theorem square_summable : Summable (fun p => weight p ^ 2) := by
  simpa [weight, inv_pow, Function.comp_def] using ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective
    (show Function.Injective (fun i : Nat.Primes => i.val) from Subtype.val_injective))

theorem reference (r : Nat.Primes) : node r r = 1 := by
  unfold node rotor period
  rw [div_mul_cancel₀ _ (modeEnergy_pos r).ne']
  push_cast
  rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- Absolute phases are evolved with the original reversible bath rotor. -/
def read (r : Nat.Primes) (c : Nat.Primes → ℂ) (k : ℕ) :=
  ∑' p, (weight p : ℂ) * c p * rotor (k * period r) (modeEnergy p)

def family (e : ℕ ↪ Nat.Primes) (n : ℕ) : Option (Fin n) ↪ Nat.Primes where
  toFun i := e (i.elim 0 fun j => j.val + 1)
  inj' := by
    intro i j h
    have g := e.injective h
    cases i <;> cases j <;> simp_all [Fin.ext_iff]

def prepare {n : ℕ} (e : ℕ ↪ Nat.Primes) (v : Fin n → ℂ) : Nat.Primes → ℂ :=
  Function.extend (family e n) (fun i => i.elim 1 v) (fun _ => 0)

theorem prepared_norm {n : ℕ} (e : ℕ ↪ Nat.Primes) (v : Fin n → ℂ)
    (hv : ∑ j, ‖v j‖ ^ 2 = 1) : HasSum (fun p => ‖prepare e v p‖ ^ 2) 2 := by
  apply ((family e n).injective.hasSum_iff ?_).mp
  · convert hasSum_fintype ((fun p => ‖prepare e v p‖ ^ 2) ∘ family e n) using 1
    rw [Fintype.sum_option]
    simp [Function.comp, prepare, (family e n).injective.extend_apply, hv]
    norm_num
  · intro p hp
    simp [prepare, Function.extend_apply' _ _ _ hp]

theorem prepared_read {n : ℕ} (e : ℕ ↪ Nat.Primes) (v : Fin n → ℂ) (k : ℕ) :
    read (e 0) (prepare e v) k = (weight (e 0) : ℂ) +
      ∑ j, (weight (e (j.val + 1)) : ℂ) * v j * node (e 0) (e (j.val + 1)) ^ k := by
  unfold read
  rw [← (family e n).injective.tsum_eq, tsum_fintype, Fintype.sum_option]
  · simp only [prepare, (family e n).injective.extend_apply, sample]
    change (weight (e 0) : ℂ) * 1 * node (e 0) (e 0) ^ k + _ = _
    rw [reference, one_pow, mul_one, mul_one]
    rfl
  · intro p hp
    by_contra hx
    apply hp
    simp [prepare, Function.extend_apply' _ _ _ hx]

/-- The finite-horizon theorem applied to this same weighted detector
on a fixed truncation with n side modes and one reference. -/
theorem prepared_sufficient {n : ℕ} (e : ℕ ↪ Nat.Primes) (x y : Fin n → ℂ)
    (h : ∀ k < (n+1)^2, ‖read (e 0) (prepare e x) k‖ ^ 2 =
      ‖read (e 0) (prepare e y) k‖ ^ 2) :
    ∀ k, ‖read (e 0) (prepare e x) k‖ ^ 2 = ‖read (e 0) (prepare e y) k‖ ^ 2 := by
  let z (i : Option (Fin n)) := node (e 0) (family e n i)
  let b (v : Fin n → ℂ) (i : Option (Fin n)) := (weight (family e n i) : ℂ) * i.elim 1 v
  have rep (v : Fin n → ℂ) (k : ℕ) :
      ‖read (e 0) (prepare e v) k‖ ^ 2 = intensity z (b v) k := by
    rw [prepared_read, intensity, Fintype.sum_option]
    have nz : z none = 1 := reference (e 0)
    rw [nz, one_pow, mul_one, show b v none = (weight (e 0) : ℂ) * 1 from rfl, mul_one]
    rfl
  simp_rw [rep] at h ⊢
  exact sufficient z (b x) (b y) (by simpa using h)

set_option maxHeartbeats 500000 in
/-- Fix the enumeration before choosing the record length. The same
detector, reference, sample interval, total weight and bright history
are compatible with opposite rankings of the next two sample times. -/
theorem bright_history (e : ℕ ↪ Nat.Primes) (m : ℕ) :
    ∃ x y : Nat.Primes → ℂ,
      HasSum (fun p => ‖x p‖ ^ 2) 2 ∧ HasSum (fun p => ‖y p‖ ^ 2) 2 ∧
      (∀ k < m, read (e 0) x k = (weight (e 0) : ℂ) ∧
        read (e 0) y k = (weight (e 0) : ℂ)) ∧
      ‖read (e 0) x (m+1)‖ ^ 2 < ‖read (e 0) x m‖ ^ 2 ∧
      ‖read (e 0) y m‖ ^ 2 < ‖read (e 0) y (m+1)‖ ^ 2 := by
  let z (j : Fin (m+2)) := node (e 0) (e (j.val+1))
  have hz : Function.Injective z := by
    intro i j h
    exact Fin.ext (Nat.succ.inj (e.injective (separated (e 0) h)))
  have make (t : ℕ) (ht : t < m + 2) : ∃ x : Nat.Primes → ℂ,
      HasSum (fun p => ‖x p‖ ^ 2) 2 ∧
      (∀ k < m + 2, k ≠ t → read (e 0) x k = (weight (e 0) : ℂ)) ∧
      ‖(weight (e 0) : ℂ)‖ ^ 2 < ‖read (e 0) x t‖ ^ 2 := by
    obtain ⟨v, a, ha, hv, step⟩ := pulse z hz (fun j => weight (e (j.val+1)))
      (fun _ => weight_pos _) ⟨t, ht⟩
    refine ⟨prepare e v, prepared_norm e v hv, ?_, ?_⟩
    · intro k hk hkt
      have h := step ⟨k, hk⟩
      rw [ite_eq_right (by simp [Fin.ext_iff, hkt])] at h
      rw [prepared_read, h, add_zero]
    · have h := step ⟨t, ht⟩
      rw [ite_eq_left rfl] at h
      rw [prepared_read, h, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      nlinarith [mul_pos (weight_pos (e 0)) ha]
  obtain ⟨x, hx, ox, ax⟩ := make m (by omega)
  obtain ⟨y, hy, oy, ay⟩ := make (m+1) (by omega)
  refine ⟨x, y, hx, hy, fun k hk =>
    ⟨ox k (by omega) (by omega), oy k (by omega) (by omega)⟩, ?_, ?_⟩
  · rw [ox (m+1) (by omega) (by omega)]
    exact ax
  · rw [oy m (by omega) (by omega)]
    exact ay

/-- Even access to the complex record cannot give a perfect ranking rule
of fixed finite history length over all these preparations. -/
theorem no_fixed_predictor (r : ℕ ↪ Nat.Primes) (m : ℕ) :
    ¬ ∃ choose : (Fin m → ℂ) → Bool, ∀ x : Nat.Primes → ℂ,
      HasSum (fun p => ‖x p‖ ^ 2) 2 →
      (choose (fun k => read (r 0) x k.val) = true ↔
        ‖read (r 0) x (m+1)‖ ^ 2 < ‖read (r 0) x m‖ ^ 2) := by
  rintro ⟨choose, works⟩
  obtain ⟨x, y, hx, hy, past, ax, ay⟩ := bright_history r m
  have eq : (fun k : Fin m => read (r 0) x k.val) = (fun k => read (r 0) y k.val) :=
    funext fun k => (past k.val k.isLt).1.trans (past k.val k.isLt).2.symm
  have got := (works x hx).mpr ax
  rw [eq] at got
  exact (not_lt_of_ge ay.le) ((works y hy).mp got)

end HilbertSpine.Observation

#print axioms HilbertSpine.Observation.pulse
#print axioms HilbertSpine.Observation.weight_pos
#print axioms HilbertSpine.Observation.square_summable
#print axioms HilbertSpine.Observation.reference
#print axioms HilbertSpine.Observation.prepared_norm
#print axioms HilbertSpine.Observation.prepared_read
#print axioms HilbertSpine.Observation.bright_history
#print axioms HilbertSpine.Observation.no_fixed_predictor
#print axioms HilbertSpine.Observation.prepared_sufficient
