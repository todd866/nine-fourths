import Unification.HilbertHydrodynamics.ShearMirror
import Unification.HilbertHydrodynamics.ShearVisibility

/-!
# The exact information in one oscillator trace

The staggered reflection M fixes the sensor. For nonzero shear and
coupling, over any nonempty open time window, position alone determines precisely the sum x + Mx
together with the initial sensor state. The antisymmetric component
can carry energy forever without producing a signal. Under the
same nonzero shear and coupling, an adjacent coefficient observed on
the same window removes that ambiguity.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Set

variable {b g ω γ : ℝ} {x y : ℝ → Band} {q p r w : ℝ → ℝ} {J : Set ℝ}

theorem mirror_evolution (h : BandSolves b g ω γ x q p) :
    BandSolves b g ω γ (fun t => bandMirror (x t)) q p := by
  intro t
  obtain ⟨dx, dq, dp⟩ := h t
  have d := bandMirror.hasFDerivAt.comp_hasDerivAt t dx
  rw [map_sub, map_smul, bandMirror_commute, map_smul, bandMirror_tooth] at d
  exact ⟨d, dq, by simpa only [bandMirror_one] using dp⟩

theorem sum_evolution (h : BandSolves b g ω γ x q p) (k : BandSolves b g ω γ y r w) :
    BandSolves b g ω γ (x + y) (q + r) (p + w) := by
  intro t
  obtain ⟨dx,dq,dp⟩ := h t
  obtain ⟨dy,dr,dw⟩ := k t
  refine ⟨?_, dq.add dr, ?_⟩
  · convert dx.add dy using 1
    simp only [Pi.add_apply, map_add, mul_add, add_smul, smul_sub, smul_add]
    abel
  · convert dp.add dw using 1
    change 2*g*(x t 1 + y t 1) - ω^2*(q t + r t) - γ*(p t + w t) = _
    ring

theorem position_velocity (h : BandSolves b g ω γ x q p) (k : BandSolves b g ω γ y r w)
    (ho : IsOpen J) (hq : EqOn q r J) : EqOn p w J :=
  fun t ht => same_derivative ho ht hq (h t).2.1 (k t).2.1

/-- A second exact observation at the adjacent site suffices, even if
the window omits the initial time. -/
theorem two_traces (h : BandSolves b g ω γ x q p) (k : BandSolves b g ω γ y r w)
    (hb : b ≠ 0) (hg : g ≠ 0) (ho : IsOpen J) (hn : J.Nonempty)
    (hq : EqOn q r J) (ha : EqOn (fun t => x t 2) (fun t => y t 2) J) :
    x = y ∧ q = r ∧ p = w := by
  obtain ⟨t,ht⟩ := hn
  have hp := position_velocity h k ho hq
  exact band_unique h k (adjacent_visible h k hb hg ho hq hp ha ht) (hq ht) (hp ht)

def mirrorSum (x : ℝ → Band) := x + fun t => bandMirror (x t)

theorem mirror_read (x : ℝ → Band) (t : ℝ) :
    mirrorSum x t 2 = x t 2 - x t 0 := by
  change x t 2 + bandMirror (x t) 2 = _
  rw [bandMirror_apply, sub_self]
  norm_num [sub_eq_add_neg]

theorem same_summary (h : BandSolves b g ω γ x q p) (k : BandSolves b g ω γ y r w)
    (hb : b ≠ 0) (hg : g ≠ 0) (ho : IsOpen J) (hn : J.Nonempty)
    (hq : EqOn q r J) : mirrorSum x = mirrorSum y ∧ q = r ∧ p = w := by
  have hp := position_velocity h k ho hq
  have h₁ := pickup_visible h k hg ho hq hp
  have h₂ : EqOn (fun t => mirrorSum x t 2) (fun t => mirrorSum y t 2) J := by
    intro t ht
    have hd := same_derivative ho ht h₁ (band_component h 1 t) (band_component k 1 t)
    rw [hp ht] at hd
    have he := mul_left_cancel₀ hb (sub_left_inj.mp hd)
    change x t 0 - x t 2 = y t 0 - y t 2 at he
    change mirrorSum x t 2 = mirrorSum y t 2
    rw [mirror_read, mirror_read]
    linarith
  have dq : EqOn (q+q) (r+r) J := fun _ ht => congrArg₂ (· + ·) (hq ht) (hq ht)
  obtain ⟨hx, hq', hp'⟩ := two_traces (sum_evolution h (mirror_evolution h))
    (sum_evolution k (mirror_evolution k)) hb hg ho hn dq h₂
  refine ⟨hx, ?_, ?_⟩
  · funext t
    have e : q t + q t = r t + r t := congrFun hq' t
    linarith
  · funext t
    have e : p t + p t = w t + w t := congrFun hp' t
    linarith

/-- An equivalence, with both directions using the same sensor and shear.
Even a very short open interval is sufficient in the exact model. -/
theorem trace_iff (h : BandSolves b g ω γ x q p) (k : BandSolves b g ω γ y r w)
    (hb : b ≠ 0) (hg : g ≠ 0) (ho : IsOpen J) (hn : J.Nonempty) :
    EqOn q r J ↔ mirrorSum x 0 = mirrorSum y 0 ∧ q 0 = r 0 ∧ p 0 = w 0 := by
  constructor
  · intro hq
    obtain ⟨hx, hq', hp⟩ := same_summary h k hb hg ho hn hq
    rw [hx, hq', hp]
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨hx,hq,hp⟩
    have h' := sum_evolution h (mirror_evolution h)
    have k' := sum_evolution k (mirror_evolution k)
    have e : (q+q) = (r+r) := (band_unique h' k' hx
      (by simp only [Pi.add_apply, hq]) (by simp only [Pi.add_apply, hp])).2.1
    intro t _
    have et : q t + q t = r t + r t := congrFun e t
    linarith

theorem still_solution (b g ω γ : ℝ) : BandSolves b g ω γ 0 0 0 := by
  intro t
  simp only [Pi.zero_apply, map_zero, sub_zero, smul_zero, mul_zero,
    zero_smul, lp.coeFn_zero]
  exact ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩

/-- Odd initial data never move a resting sensor, even when it is damped.
Consequently their full band energy persists for all real times. -/
theorem silent_energy (h : BandSolves b g ω γ x q p)
    (odd : bandMirror (x 0) = -x 0) (hq : q 0 = 0) (hp : p 0 = 0) :
    q = 0 ∧ p = 0 ∧ ∀ t, ‖x t‖^2 = ‖x 0‖^2 := by
  have he := sum_evolution h (mirror_evolution h)
  have h0 : (x + fun t => bandMirror (x t)) 0 = 0 := by
    change x 0 + bandMirror (x 0) = 0
    rw [odd, add_neg_cancel]
  obtain ⟨_,eq,ep⟩ := band_unique he (still_solution b g ω γ) h0
    (by simp [hq]) (by simp [hp])
  have Q : q = 0 := by
    funext t
    have e : q t + q t = 0 := congrFun eq t
    change q t = 0
    linarith
  have P : p = 0 := by
    funext t
    have e : p t + p t = 0 := congrFun ep t
    change p t = 0
    linarith
  refine ⟨Q,P,?_⟩
  have hd (t : ℝ) : HasDerivAt (fun s => ‖x s‖^2) 0 t := by
    simpa [P, Q, sensorEnergy] using band_power h t
  intro t
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

/-- Each vector of the linearly independent family in ShearMirror is
nonzero, is supported on a remote pair of sites and admits a global
solution with a zero sensor trace and no loss of band energy. -/
theorem silent_family (b g ω γ : ℝ) (K : ℕ) :
    ∃ x, x 0 = blindVector K ∧ BandSolves b g ω γ x 0 0 ∧
      ∀ t, ‖x t‖^2 = ‖blindVector K‖^2 := by
  obtain ⟨x,q,p,hx,hq,hp,h⟩ := band_exists b g ω γ (blindVector K) 0 0
  obtain ⟨rfl,rfl,he⟩ := silent_energy h (by rw [hx, blindVector_odd]) hq hp
  rw [hx] at he
  exact ⟨x,hx,h,he⟩

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.mirror_evolution
#print axioms HilbertSpine.ShearSector.sum_evolution
#print axioms HilbertSpine.ShearSector.position_velocity
#print axioms HilbertSpine.ShearSector.two_traces
#print axioms HilbertSpine.ShearSector.mirror_read
#print axioms HilbertSpine.ShearSector.same_summary
#print axioms HilbertSpine.ShearSector.trace_iff
#print axioms HilbertSpine.ShearSector.still_solution
#print axioms HilbertSpine.ShearSector.silent_energy
#print axioms HilbertSpine.ShearSector.silent_family
