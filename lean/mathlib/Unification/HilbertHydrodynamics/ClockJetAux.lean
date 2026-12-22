import Unification.HilbertHydrodynamics.ClockJet
import Unification.HilbertHydrodynamics.ShearApproximation

/-!
# Locality of the Galerkin clock jet

Only finitely many input coordinates enter any fixed derivative of the
sensor position. Thus the first n+2 jet entries, including order zero,
are exactly preserved at the initial instant by the radius-n band cut.
-/

noncomputable section
namespace HilbertSpine.ShearSector

theorem clockRow_local (b g ω γ : ℝ) (k : ℕ) (u v : BandState)
    (hq : u.2.1 = v.2.1) (hp : u.2.2 = v.2.2)
    (h : ∀ j : ℤ, |j| + 1 ≤ (k : ℤ) → u.1 j = v.1 j) :
    clockRow b g ω γ k u = clockRow b g ω γ k v := by
  induction k generalizing u v with
  | zero => exact hq
  | succ k ih =>
    cases k with
    | zero => exact hp
    | succ k =>
      let G := bandGenerator b g ω γ
      have ha : (G u).2.2 = (G v).2.2 := by
        change 2 * g * u.1 1 - ω^2 * u.2.1 - γ * u.2.2 =
          2 * g * v.1 1 - ω^2 * v.2.1 - γ * v.2.2
        rw [h 1 (by rw [abs_one]; omega), hq, hp]
      refine ih (G u) (G v) hp ha ?_
      intro j hj
      have he := le_abs_self j
      have hn := neg_le_abs j
      have comp (z : BandState) :
          (G z).1 j = b * (z.1 (j + -1) - z.1 (j + 1)) - g * z.2.2 * tooth j := rfl
      rw [comp, comp, hp, h (j + -1) (by rw [← le_sub_iff_add_le, abs_le]; omega),
        h (j + 1) (by rw [← le_sub_iff_add_le, abs_le]; omega)]

theorem clockRow_cut (b g ω γ : ℝ) (z : BandState) (n k : ℕ) (hk : k ≤ n + 1) :
    clockRow b g ω γ k (stateCut n z) = clockRow b g ω γ k z := by
  refine clockRow_local b g ω γ k _ _ rfl rfl ?_
  intro j hj
  change bandCut n z.1 j = z.1 j
  rw [bandCut_apply, ite_eq_left (by omega)]

theorem approximation_jet_path (b g ω γ : ℝ) (z : BandState) (n k : ℕ)
    (hk : k ≤ n + 1) (t : ℝ) :
    iteratedDeriv k (fun s => (approximation b g ω γ z n s).2.1) t =
      clockRow b g ω γ k (approximation b g ω γ z n t) := by
  induction k generalizing t with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    have hk' : k ≤ n + 1 := by omega
    rw [iteratedDeriv_succ, funext (fun s => ih hk' s)]
    have hd := ((clockRow b g ω γ k).hasFDerivAt.comp_hasDerivAt t
      (approximation_deriv b g ω γ z n t)).deriv
    exact hd.trans (clockRow_cut b g ω γ _ n k hk')

theorem approximation_clockRow (b g ω γ : ℝ) (z : BandState) (n k : ℕ) (hk : k ≤ n + 1) :
    iteratedDeriv k (fun t => (approximation b g ω γ z n t).2.1) 0 =
      clockRow b g ω γ k z := by
  rw [approximation_jet_path b g ω γ z n k hk, approximation_zero, clockRow_cut b g ω γ z n k hk]

theorem approximation_jet {b g ω γ : ℝ} {x : ℝ → Band} {q p : ℝ → ℝ}
    (hx : BandSolves b g ω γ x q p) (n k : ℕ) (hk : k ≤ n + 1) :
    iteratedDeriv k (fun t => (approximation b g ω γ (x 0, q 0, p 0) n t).2.1) 0 =
      iteratedDeriv k q 0 := by
  rw [approximation_clockRow b g ω γ _ n k hk, clockRow_deriv hx]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.clockRow_local
#print axioms HilbertSpine.ShearSector.clockRow_cut
#print axioms HilbertSpine.ShearSector.approximation_jet_path
#print axioms HilbertSpine.ShearSector.approximation_clockRow
#print axioms HilbertSpine.ShearSector.approximation_jet
