import Unification.HilbertHydrodynamics.ContinuousFront
import Unification.HilbertHydrodynamics.BondEstimate

/-!
# How fast can a discrepancy reach the fundamental?

The two incoming products at a site use only its nearest neighbours.
On the ball of radius two, one differentiation multiplies the local
error bound by at most eight. An exponential envelope in time pays
for a factor of two per extra matching coordinate.
-/

noncomputable section
namespace HilbertSpine.Harmonic
open Unification.BitFromIt.FiniteLifts Set

def allowance (n : ℕ) (t : ℝ) := 4 * Real.exp (16*t) * (1/2 : ℝ)^n

theorem allowance_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (allowance (n+1)) (8 * allowance n t) t := by
  have d := (((hasDerivAt_id' t).const_mul 16).exp.const_mul 4).mul_const ((1/2:ℝ)^(n+1))
  apply d.congr_deriv
  unfold allowance
  rw [pow_succ]
  ring

theorem allowance_upper {f d : ℝ → ℝ} (n : ℕ) (hf : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (d t) t) (hb : ∀ t ≥ 0, d t ≤ 8 * allowance n t)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ allowance (n+1) t := by
  have h (s : ℝ) : HasDerivAt (fun r => allowance (n+1) r - f r)
      (8 * allowance n s - d s) s := (allowance_deriv n s).sub (hd s)
  have hm : MonotoneOn (fun s => allowance (n+1) s - f s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (h s).continuousAt.continuousWithinAt
    · exact fun s _ => (h s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(h s).deriv]
      exact sub_nonneg.mpr (hb s (interior_subset hs))
  have h0 : 0 ≤ allowance (n+1) 0 := by unfold allowance; positivity
  have he := hm self_mem_Ici ht ht
  dsimp only at he
  rw [hf, sub_zero] at he
  exact sub_nonneg.mp (h0.trans he)

theorem local_rate {x y : l2} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) (i : ℕ) {D : ℝ}
    (h : ∀ j ≤ i+1, |x j - y j| ≤ D) :
    |velocity x i - velocity y i| ≤ 8 * D := by
  have hb (j : ℕ) := (entry_le x j).trans hx
  have hc (j : ℕ) := (entry_le y j).trans hy
  have a : |incoming x x i - incoming y y i| ≤ 2 * 2 * D := by
    cases i with
    | zero =>
      have hd := (abs_nonneg _).trans (h 0 (by omega))
      simp only [incoming, sub_zero, abs_zero]
      positivity
    | succ j => exact compare_product (h j (by omega)) (h j (by omega)) (hb j) (hc j)
  have b := compare_product (h i (by omega)) (h (i+1) le_rfl) (hb (i+1)) (hc i)
  rw [velocity, exchange_apply, velocity, exchange_apply, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))

theorem window_entry {u v : l2} (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (n i : ℕ)
    (h : ∀ j < i+n, u j = v j) {t : ℝ} (ht : 0 ≤ t) :
    |stream u t i - stream v t i| ≤ allowance n t := by
  have ux (s : ℝ) := (stream_norm u s).le.trans hu
  have vy (s : ℝ) := (stream_norm v s).le.trans hv
  induction n generalizing i t with
  | zero =>
    refine (abs_sub _ _).trans ((add_le_add ((entry_le _ i).trans (ux t))
      ((entry_le _ i).trans (vy t))).trans ?_)
    rw [allowance, pow_zero, mul_one]
    linarith [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 16*t)]
  | succ n ih =>
    let f := fun s => stream u s i - stream v s i
    let d := fun s => velocity (stream u s) i - velocity (stream v s) i
    have hd (s : ℝ) : HasDerivAt f (d s) s :=
      (entry_deriv (stream_evolves u) i s).sub (entry_deriv (stream_evolves v) i s)
    have h0 : f 0 = 0 := by simp only [f, stream_zero, h i (by omega), sub_self]
    have hb (s : ℝ) (hs : 0 ≤ s) : |d s| ≤ 8 * allowance n s := by
      refine local_rate (ux s) (vy s) i ?_
      intro j hj
      exact ih j (fun k hk => h k (by omega)) hs
    change |f t| ≤ _
    apply abs_le'.mpr
    exact ⟨allowance_upper n h0 hd (fun s hs => (le_abs_self _).trans (hb s hs)) ht,
      allowance_upper (f := fun s => -f s) (d := fun s => -d s) n (by simp [h0])
        (fun s => (hd s).neg) (fun s hs => (neg_le_abs _).trans (hb s hs)) ht⟩

theorem window_locality {u v : l2} (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) (n : ℕ)
    (h : ∀ i < n, u i = v i) {t : ℝ} (ht : 0 ≤ t) :
    |(stream u t 0)^2 - (stream v t 0)^2| ≤ 16 * Real.exp (16*t) * (1/2 : ℝ)^n := by
  have a := window_entry hu hv n 0 (by simpa using h) ht
  rw [sq, sq]
  refine (compare_product a a ((entry_le _ _).trans ((stream_norm u t).le.trans hu))
    ((entry_le _ _).trans ((stream_norm v t).le.trans hv))).trans ?_
  unfold allowance
  exact le_of_eq (by ring)

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.allowance_deriv
#print axioms HilbertSpine.Harmonic.allowance_upper
#print axioms HilbertSpine.Harmonic.local_rate
#print axioms HilbertSpine.Harmonic.window_entry
#print axioms HilbertSpine.Harmonic.window_locality
