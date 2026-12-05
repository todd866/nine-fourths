import Unification.WeakEntrainment
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Locking of two oscillators

The Adler phase reduction describes the relative phase in a record of two coupled
oscillators. For symmetric coupling `K` the relative phase rate is `Δω − 2K sin φ`.
-/

namespace Unification.TwoOscillatorLock

open WeakEntrainment (adlerRate)

/-- The Adler phase-reduction hypothesis for a real lift of the relative phase. -/
def AdlerModel (Δω K : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt φ (adlerRate Δω (2 * K) (φ t)) t

/-- With zero coupling, a fixed phase exists exactly at zero detuning. -/
theorem adler_fixed_point_zero_coupling (Δω : ℝ) :
    (∃ φ, adlerRate Δω (2 * 0) φ = 0) ↔ Δω = 0 := by
  simp [adlerRate]

/-- The Adler equation admits a fixed relative phase exactly when the coupling magnitude
is at least half the detuning magnitude. The threshold includes equality. -/
theorem adler_fixed_point_iff (Δω K : ℝ) :
    (∃ φ, adlerRate Δω (2 * K) φ = 0) ↔ |Δω| ≤ 2 * |K| := by
  by_cases hK : K = 0
  · simpa [hK] using adler_fixed_point_zero_coupling Δω
  constructor
  · rintro ⟨φ, hφ⟩
    by_contra! hweak
    have hnonneg : 0 ≤ 2 * |K| := by positivity
    have hno := WeakEntrainment.adler_no_lock hnonneg hweak
    by_cases hsign : 0 ≤ K
    · exact hno φ (by simpa [abs_of_nonneg hsign] using hφ)
    · exact hno (-φ) (by
        simpa only [adlerRate, Real.sin_neg, abs_of_neg (lt_of_not_ge hsign), mul_neg,
          neg_mul, neg_neg] using hφ)
  · intro hbound
    have hcoef : 2 * K ≠ 0 := mul_ne_zero (by norm_num) hK
    have hratio : |Δω / (2 * K)| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hcoef), abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact hbound
    have hsin := Real.sin_arcsin (abs_le.mp hratio).1 (abs_le.mp hratio).2
    refine ⟨Real.arcsin (Δω / (2 * K)), ?_⟩
    rw [adlerRate, hsin, mul_comm (2 * K), div_mul_cancel₀ _ hcoef, sub_self]

/-- When the detuning magnitude exceeds twice the coupling magnitude, the phase rate
never vanishes and has the sign of the detuning at every phase.

Reading: the phase slips without a locked phase record. -/
theorem adler_no_lock_drift {Δω K : ℝ} (hweak : 2 * |K| < |Δω|) :
    (∀ φ, adlerRate Δω (2 * K) φ ≠ 0) ∧
      ((0 < Δω ∧ ∀ φ, 0 < adlerRate Δω (2 * K) φ) ∨
       (Δω < 0 ∧ ∀ φ, adlerRate Δω (2 * K) φ < 0)) := by
  refine ⟨fun φ hφ => hweak.not_ge ((adler_fixed_point_iff Δω K).mp ⟨φ, hφ⟩), ?_⟩
  have hbound (φ : ℝ) : |2 * K * Real.sin φ| ≤ 2 * |K| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_of_le_one_right (by positivity)
      (abs_le.mpr ⟨Real.neg_one_le_sin φ, Real.sin_le_one φ⟩)
  rcases lt_or_ge 0 Δω with hpos | hnonpos
  · rw [abs_of_pos hpos] at hweak
    refine Or.inl ⟨hpos, fun φ => sub_pos.mpr ?_⟩
    exact (le_abs_self _).trans_lt ((hbound φ).trans_lt hweak)
  · rw [abs_of_nonpos hnonpos] at hweak
    have hneg : Δω < 0 := by linarith [abs_nonneg K]
    refine Or.inr ⟨hneg, fun φ => sub_neg.mpr ?_⟩
    calc
      Δω < -(2 * |K|) := by linarith
      _ ≤ -|2 * K * Real.sin φ| := neg_le_neg (hbound φ)
      _ ≤ 2 * K * Real.sin φ := neg_abs_le _

/-- The spectral condition for asymptotic stability of the real linear flow `x' = A x`.
The roots of the complex characteristic polynomial count both eigenvalues with multiplicity. -/
def IsHurwitz (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ z ∈ (A.map Complex.ofRealHom).charpoly.roots, z.re < 0

/-- Both eigenvalue real parts are negative exactly when the trace is negative and
the determinant is positive. -/
theorem hurwitz_iff_trace_det (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsHurwitz A ↔ A.trace < 0 ∧ 0 < A.det := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofRealHom
  have hcard : B.charpoly.roots.card = 2 := by
    rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨z₁, z₂, hroots⟩ := Multiset.card_eq_two.mp hcard
  have htraceMap : (A.trace : ℂ) = B.trace := AddMonoidHom.map_trace Complex.ofRealHom A
  have hdetMap : (A.det : ℂ) = B.det := Complex.ofRealHom.map_det A
  have hsum : (A.trace : ℂ) = z₁ + z₂ := by
    simpa [hroots] using htraceMap.trans (Matrix.trace_eq_sum_roots_charpoly B)
  have hprod : (A.det : ℂ) = z₁ * z₂ := by
    simpa [hroots] using hdetMap.trans (Matrix.det_eq_prod_roots_charpoly B)
  have htrace : A.trace = z₁.re + z₂.re := by
    simpa only [Complex.ofReal_re, Complex.add_re] using congrArg Complex.re hsum
  have him : z₂.im = -z₁.im := by
    have h := congrArg Complex.im hsum
    simp only [Complex.ofReal_im, Complex.add_im] at h
    linarith
  have hdet : A.det = z₁.re * z₂.re + z₁.im ^ 2 := by
    have h := congrArg Complex.re hprod
    simp only [Complex.ofReal_re, Complex.mul_re, him] at h
    linear_combination h
  have hprodIm : z₁.im * (z₂.re - z₁.re) = 0 := by
    have h := congrArg Complex.im hprod
    simp only [Complex.ofReal_im, Complex.mul_im, him] at h
    linear_combination -h
  have hneg : IsHurwitz A ↔ z₁.re < 0 ∧ z₂.re < 0 := by
    change (∀ z ∈ B.charpoly.roots, z.re < 0) ↔ _
    simp [hroots]
  rw [hneg, htrace, hdet]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨add_neg h₁ h₂, add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg h₁ h₂) (sq_nonneg _)⟩
  · rintro ⟨htr, hdt⟩
    rcases mul_eq_zero.mp hprodIm with h₁ | hsame
    · have hreal : 0 < z₁.re * z₂.re := by simpa [h₁] using hdt
      rcases mul_pos_iff.mp hreal with hpos | hneg
      · exact (htr.not_gt (add_pos hpos.1 hpos.2)).elim
      · exact hneg
    · have heq := sub_eq_zero.mp hsame
      constructor <;> linarith

/-- The trace-zero linear flow fails the spectral condition for an attracting equilibrium.

Reading: mutual measurement that settles to a locked phase requires dissipation in this
model. Dissipation exports distinctions from the phase record. See
[Huygens's letter to Constantyn Huygens (26 February 1665)](https://www.dbnl.org/tekst/huyg003oeuv05_01/huyg003oeuv05_01_0138.php)
and Pikovsky, Rosenblum, and Kurths,
[*Synchronization: A Universal Concept in Nonlinear Sciences* (2001), §1.1](https://assets.cambridge.org/97805215/92857/excerpt/9780521592857_excerpt.pdf). -/
theorem hamiltonian_no_attractor (A : Matrix (Fin 2) (Fin 2) ℝ) (htrace : A.trace = 0) :
    ¬ IsHurwitz A := by
  intro h
  have hneg := ((hurwitz_iff_trace_det A).mp h).1
  exact (lt_irrefl 0) (htrace ▸ hneg)

end Unification.TwoOscillatorLock

#print axioms Unification.TwoOscillatorLock.adler_fixed_point_zero_coupling
#print axioms Unification.TwoOscillatorLock.adler_fixed_point_iff
#print axioms Unification.TwoOscillatorLock.adler_no_lock_drift
#print axioms Unification.TwoOscillatorLock.hurwitz_iff_trace_det
#print axioms Unification.TwoOscillatorLock.hamiltonian_no_attractor
