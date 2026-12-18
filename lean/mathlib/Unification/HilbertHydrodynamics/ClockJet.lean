import Unification.HilbertHydrodynamics.ShearGlobal
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The exact initial data resolved by a finite oscillator jet

For equal initial detector positions and velocities, suppose the states
agree through site m from the left. A change at site m+1 first affects
the position at derivative order m+2 if its coefficient 2g(−b)^m is
nonzero. This exact statement gives no finite-precision guarantee.
-/

noncomputable section
namespace HilbertSpine.ShearSector

def clockRow (b g ω γ : ℝ) : ℕ → (Band × ℝ × ℝ) →L[ℝ] ℝ
  | 0 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ Band (ℝ × ℝ))
  | k + 1 => (clockRow b g ω γ k).comp (bandGenerator b g ω γ)

variable {b g ω γ : ℝ} {x y : ℝ → Band} {q p r s : ℝ → ℝ}

theorem clockRow_deriv (hx : BandSolves b g ω γ x q p) (k : ℕ) (t : ℝ) :
    iteratedDeriv k q t = clockRow b g ω γ k (x t, q t, p t) := by
  induction k generalizing t with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k q =
      (fun a => clockRow b g ω γ k (x a, q a, p a)) from funext ih]
    exact ((clockRow b g ω γ k).hasFDerivAt.comp_hasDerivAt t (band_hasDerivAt hx t)).deriv

theorem clock_front (b g ω γ : ℝ) (m : ℕ) (u v : Band × ℝ × ℝ)
    (hq : u.2.1 = v.2.1) (hp : u.2.2 = v.2.2)
    (h : ∀ j : ℤ, j ≤ (m : ℤ) → u.1 j = v.1 j) :
    clockRow b g ω γ (m + 2) u - clockRow b g ω γ (m + 2) v =
      2 * g * (-b)^m * (u.1 ((m : ℤ) + 1) - v.1 ((m : ℤ) + 1)) := by
  induction m generalizing u v with
  | zero =>
    change 2 * g * u.1 1 - ω^2 * u.2.1 - γ * u.2.2 -
      (2 * g * v.1 1 - ω^2 * v.2.1 - γ * v.2.2) =
      2 * g * (-b)^0 * (u.1 1 - v.1 1)
    rw [hq, hp]
    ring
  | succ m ih =>
    let G := bandGenerator b g ω γ
    have comp (z : Band × ℝ × ℝ) (j : ℤ) :
        (G z).1 j = b * (z.1 (j + -1) - z.1 (j + 1)) - g * z.2.2 * tooth j := rfl
    have hp' : (G u).2.2 = (G v).2.2 := by
      change 2 * g * u.1 1 - ω^2 * u.2.1 - γ * u.2.2 =
        2 * g * v.1 1 - ω^2 * v.2.1 - γ * v.2.2
      rw [h 1 (by omega), hq, hp]
    have h' (j : ℤ) (hj : j ≤ (m : ℤ)) : (G u).1 j = (G v).1 j := by
      rw [comp, comp, h (j + -1) (by omega), h (j + 1) (by omega), hp]
    change clockRow b g ω γ (m + 2) (G u) - clockRow b g ω γ (m + 2) (G v) = _
    rw [ih (G u) (G v) hp hp' h', comp, comp, h ((m : ℤ) + 1 + -1) (by omega), hp, pow_succ]
    push_cast
    ring

theorem jet_front (hx : BandSolves b g ω γ x q p) (hy : BandSolves b g ω γ y r s)
    (m : ℕ) (hq : q 0 = r 0) (hp : p 0 = s 0)
    (h : ∀ j : ℤ, j ≤ (m : ℤ) → x 0 j = y 0 j) :
    iteratedDeriv (m + 2) q 0 - iteratedDeriv (m + 2) r 0 =
      2 * g * (-b)^m * (x 0 ((m : ℤ) + 1) - y 0 ((m : ℤ) + 1)) := by
  rw [clockRow_deriv hx, clockRow_deriv hy]
  exact clock_front b g ω γ m (x 0, q 0, p 0) (y 0, r 0, s 0) hq hp h

/-- If the entire initial left half is fixed, each additional derivative
resolves exactly one more site to the right. -/
theorem jet_prefix (hx : BandSolves b g ω γ x q p) (hy : BandSolves b g ω γ y r s)
    (hb : b ≠ 0) (hg : g ≠ 0) (hl : ∀ j : ℤ, j ≤ 0 → x 0 j = y 0 j) (m : ℕ) :
    (∀ k : ℕ, k ≤ m + 1 → iteratedDeriv k q 0 = iteratedDeriv k r 0) ↔
      q 0 = r 0 ∧ p 0 = s 0 ∧ ∀ j : ℤ, j ≤ (m : ℤ) → x 0 j = y 0 j := by
  induction m with
  | zero =>
    constructor
    · intro h
      have hq := h 0 (by decide)
      have hp := h 1 (by decide)
      rw [iteratedDeriv_zero, iteratedDeriv_zero] at hq
      rw [clockRow_deriv hx, clockRow_deriv hy] at hp
      exact ⟨hq, hp, hl⟩
    · rintro ⟨hq, hp, _⟩ k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [iteratedDeriv_zero, iteratedDeriv_zero, hq]
      · rw [clockRow_deriv hx, clockRow_deriv hy]
        exact hp
  | succ m ih =>
    constructor
    · intro h
      obtain ⟨hq, hp, ha⟩ := ih.mp (fun k hk => h k (by omega))
      refine ⟨hq, hp, ?_⟩
      intro j hj
      by_cases he : j ≤ (m : ℤ)
      · exact ha j he
      have hd := jet_front hx hy m hq hp ha
      rw [h (m + 2) (by omega), sub_self] at hd
      have hne : 2 * g * (-b)^m ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hg) (pow_ne_zero m (neg_ne_zero.mpr hb))
      rw [show j = (m : ℤ) + 1 by omega]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hne)
    · rintro ⟨hq, hp, ha⟩ k hk
      have hprev (j : ℤ) (hj : j ≤ (m : ℤ)) : x 0 j = y 0 j := ha j (by omega)
      by_cases he : k ≤ m + 1
      · exact ih.mpr ⟨hq, hp, hprev⟩ k he
      have hd := jet_front hx hy m hq hp hprev
      rw [ha ((m : ℤ) + 1) (by omega), sub_self, mul_zero] at hd
      rw [show k = m + 2 by omega]
      exact sub_eq_zero.mp hd

theorem jet_iff (hx : BandSolves b g ω γ x q p) (hy : BandSolves b g ω γ y r s)
    (hb : b ≠ 0) (hg : g ≠ 0)
    (hx0 : ∀ j : ℤ, j ≤ 0 → x 0 j = 0) (hy0 : ∀ j : ℤ, j ≤ 0 → y 0 j = 0) (m : ℕ) :
    (∀ k : ℕ, k ≤ m + 1 → iteratedDeriv k q 0 = iteratedDeriv k r 0) ↔
      q 0 = r 0 ∧ p 0 = s 0 ∧ ∀ j : ℤ, 1 ≤ j → j ≤ (m : ℤ) → x 0 j = y 0 j := by
  have hl (j : ℤ) (hj : j ≤ 0) : x 0 j = y 0 j := (hx0 j hj).trans (hy0 j hj).symm
  rw [jet_prefix hx hy hb hg hl m]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h j _ hj => h j hj, ?_⟩
  intro h j hj
  by_cases hn : j ≤ 0
  · exact hl j hn
  · exact h j (by omega) hj

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.clockRow_deriv
#print axioms HilbertSpine.ShearSector.clock_front
#print axioms HilbertSpine.ShearSector.jet_front
#print axioms HilbertSpine.ShearSector.jet_prefix
#print axioms HilbertSpine.ShearSector.jet_iff
