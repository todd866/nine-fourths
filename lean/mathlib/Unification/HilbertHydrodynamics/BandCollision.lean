import Unification.HilbertHydrodynamics.ResonantGate

/-!
# A closed oscillator band with one coupling port

Coordinates are divided by the fixed profile of the port. In these
coordinates the port is constant and its projection is a weighted mean.
Only values on the finite set of sites enter the observed dynamics.
-/

noncomputable section
namespace HilbertSpine.Band
open Scattering
open scoped ComplexConjugate

structure Frame where
  sites : Finset ℕ
  μ : ℕ → ℝ
  positive : ∀ j, 0 < μ j
  total : ∑ j ∈ sites, μ j = 1
  phase : ℕ → ℂ
  unit : ∀ j, ‖phase j‖ = 1

abbrev Field := ℕ → ℂ
abbrev Device := ℂ × Field

def mean (B : Frame) (s : Field) : ℂ := ∑ j ∈ B.sites, (B.μ j : ℂ) * s j

def power (B : Frame) (s : Field) : ℝ := ∑ j ∈ B.sites, B.μ j * ‖s j‖ ^ 2

def observe (B : Frame) (s : Field) (k : ℤ) : ℂ :=
  mean B (fun j => B.phase j ^ k * s j)

def moment (B : Frame) (k : ℤ) := mean B (fun j => B.phase j ^ k)

theorem phase_ne (B : Frame) (j : ℕ) : B.phase j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [B.unit]; exact one_ne_zero)

theorem mean_shift (B : Frame) (s : Field) (d : ℂ) :
    mean B (fun j => s j + d) = mean B s + d := by
  have one : ∑ j ∈ B.sites, (B.μ j : ℂ) = 1 := by exact_mod_cast B.total
  simp only [mean, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, one, one_mul]

theorem power_shift (B : Frame) (s : Field) (d : ℂ) :
    power B (fun j => s j + d) - power B s =
      ‖mean B s + d‖ ^ 2 - ‖mean B s‖ ^ 2 := by
  let cross (x : ℂ) := 2 * ((x * conj d).re)
  have shift (x : ℂ) : ‖x + d‖ ^ 2 - ‖x‖ ^ 2 = ‖d‖ ^ 2 + cross x := by
    simp only [cross, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have distribute : ∑ j ∈ B.sites, B.μ j * cross (s j) = cross (mean B s) := by
    simp only [cross, mean, Finset.sum_mul, Complex.re_sum, mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [shift, power, power, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, shift, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    B.total, one_mul, distribute]

/-- Scatter and then evolve freely. The other coordinates are left
unchanged by scattering in the orthogonal complement of the port. -/
def step (B : Frame) (z : ℂ) (v : Device) : Device :=
  let y := mean B v.2
  let pair := mix z (v.1, y)
  (pair.1, fun j => B.phase j * (v.2 j + (pair.2 - y)))

def back (B : Frame) (z : ℂ) (v : Device) : Device :=
  let s := fun j => v.2 j / B.phase j
  let q := mean B s
  let pair := mix (-z) (v.1, q)
  (pair.1, fun j => s j + (pair.2 - q))

theorem replace_port (x y : ℂ) : x + (y - x) = y := by ring

theorem reverse_step (B : Frame) (z : ℂ) (v : Device) : back B z (step B z v) = v := by
  have rev (u : ℂ × ℂ) : mix (-z) ((mix z u).1, (mix z u).2) = u := undo z u
  simp only [back, step, mul_div_cancel_left₀ _ (phase_ne B _), mean_shift,
    replace_port, rev]
  apply Prod.ext
  · rfl
  · funext j
    dsimp only
    ring

theorem redo_step (B : Frame) (z : ℂ) (v : Device) : step B z (back B z v) = v := by
  have rev (u : ℂ × ℂ) : mix z (mix (-z) u) = u := by simpa using undo (-z) u
  simp only [back, step, mean_shift, replace_port, rev]
  apply Prod.ext
  · rfl
  · funext j
    dsimp only
    field_simp [phase_ne B]
    ring

/-- The inverse uses all band amplitudes. No cells are cleared. -/
def reversible (B : Frame) (z : ℂ) : Device ≃ Device where
  toFun := step B z
  invFun := back B z
  left_inv := reverse_step B z
  right_inv := redo_step B z

theorem balance_step (B : Frame) (z : ℂ) (v : Device) :
    ‖(step B z v).1‖ ^ 2 + power B (step B z v).2 = ‖v.1‖ ^ 2 + power B v.2 := by
  let p := mix z (v.1, mean B v.2)
  have hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = ‖v.1‖ ^ 2 + ‖mean B v.2‖ ^ 2 :=
    balance z (v.1, mean B v.2)
  have h := power_shift B v.2 (p.2 - mean B v.2)
  rw [replace_port] at h
  have ph : power B (step B z v).2 =
      power B (fun j => v.2 j + (p.2 - mean B v.2)) := by
    simp only [power, step, p, norm_mul, B.unit, one_mul]
  rw [ph]
  change ‖p.1‖ ^ 2 + _ = _
  linarith

theorem observe_zero (B : Frame) (s : Field) : observe B s 0 = mean B s := by
  simp [observe]

/-- The memory carried into the next reading splits into a free
translation and the overlap with the pulse just emitted. -/
theorem observe_step (B : Frame) (z : ℂ) (v : Device) (k : ℤ) :
    observe B (step B z v).2 k = observe B v.2 (k+1) +
      moment B (k+1) * ((mix z (v.1, mean B v.2)).2 - mean B v.2) := by
  simp only [observe, step, moment]
  unfold mean
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [zpow_add₀ (phase_ne B j), zpow_one]
  ring

def agrees (B : Frame) (u v : Device) :=
  u.1 = v.1 ∧ ∀ j ∈ B.sites, u.2 j = v.2 j

theorem on_sites (B : Frame) (z : ℂ) {u v : Device} (h : agrees B u v) :
    agrees B (step B z u) (step B z v) ∧ agrees B (back B z u) (back B z v) := by
  have me : mean B u.2 = mean B v.2 :=
    Finset.sum_congr rfl (fun j hj => congrArg ((B.μ j : ℂ) * ·) (h.2 j hj))
  have pre : mean B (fun j => u.2 j / B.phase j) = mean B (fun j => v.2 j / B.phase j) := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    rw [h.2 j hj]
  constructor
  · refine ⟨?_, fun j hj => ?_⟩
    · simp only [step, me, h.1]
    · simp only [step, me, h.1, h.2 j hj]
  · refine ⟨?_, fun j hj => ?_⟩
    · simp only [back, pre, h.1]
    · simp only [back, pre, h.1, h.2 j hj]

def run (B : Frame) (z : ℕ → ℂ) (v : Device) : ℕ → Device
  | 0 => v
  | n+1 => step B (z n) (run B z v n)

theorem run_balance (B : Frame) (z : ℕ → ℂ) (v : Device) (n : ℕ) :
    ‖(run B z v n).1‖ ^ 2 + power B (run B z v n).2 = ‖v.1‖ ^ 2 + power B v.2 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (balance_step B (z n) (run B z v n)).trans ih

end HilbertSpine.Band

#print axioms HilbertSpine.Band.phase_ne
#print axioms HilbertSpine.Band.mean_shift
#print axioms HilbertSpine.Band.power_shift
#print axioms HilbertSpine.Band.replace_port
#print axioms HilbertSpine.Band.reverse_step
#print axioms HilbertSpine.Band.redo_step
#print axioms HilbertSpine.Band.balance_step
#print axioms HilbertSpine.Band.observe_zero
#print axioms HilbertSpine.Band.observe_step
#print axioms HilbertSpine.Band.on_sites
#print axioms HilbertSpine.Band.run_balance
