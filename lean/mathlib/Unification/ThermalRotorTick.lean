import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
import Unification.WriteRate

/-! # Rephasing of the thermal planar rotor

The unit angular shift connects state n to state n+1 in the rotor with
energy ε n². Its dimensionless transition phase is recorded using x=t/τ,
where τ=πℏ/ε. A sector with inertia rescaled so that its energy scale is
aε has the same phase formula with x multiplied by a. At finite positive
temperature every transition has positive Gibbs weight. The results below
classify coincidence of the transition phases, independent of their weights.
-/

namespace Unification.ThermalRotorTick

noncomputable section

def energy (ε : ℝ) (n : ℤ) : ℝ := ε * (n : ℝ)^2

theorem unit_shift_gap (ε : ℝ) (n : ℤ) :
    energy ε (n+1) - energy ε n = ε * (2 * (n : ℝ) + 1) := by
  push_cast [energy]
  ring

def tick (ε ℏ : ℝ) : ℝ := Real.pi * ℏ / ε

/-- The self-dual inverse temperature is β*=π/ε; its thermal energy is 1/β*. -/
theorem thermal_energy_mul_tick {ε ℏ : ℝ} (hε : 0 < ε) :
    (Real.pi / ε)⁻¹ * tick ε ℏ = ℏ := by
  unfold tick
  field_simp [Real.pi_ne_zero, hε.ne']

def phase (a x : ℝ) (n : ℤ) : Circle :=
  Circle.exp (-Real.pi * (a * x * (2 * (n : ℝ) + 1)))

theorem phase_at_time {ε ℏ : ℝ} (hε : 0 < ε) (hℏ : 0 < ℏ) (a t : ℝ) (n : ℤ) :
    phase a (t / tick ε ℏ) n =
      Circle.exp (-a * (energy ε (n+1) - energy ε n) * t / ℏ) := by
  rw [unit_shift_gap]
  unfold phase tick
  congr 1
  field_simp [Real.pi_ne_zero, hε.ne', hℏ.ne']

private theorem phase_eq_iff (a b x : ℝ) (n j : ℤ) :
    phase a x n = phase b x j ↔ ∃ k : ℤ,
      a*x*(2*(n : ℝ)+1) - b*x*(2*(j : ℝ)+1) = 2*(k : ℝ) := by
  unfold phase
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨-k, ?_⟩
    push_cast
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination -h
  · rintro ⟨k,h⟩
    refine ⟨-k, ?_⟩
    push_cast
    linear_combination -Real.pi*h

def Aligned (a x : ℝ) : Prop := ∀ n : ℤ, phase a x n = phase a x 0

/-- Coincidence of all lines in a single sector has primitive scaled period one. -/
theorem aligned_iff (a x : ℝ) :
    Aligned a x ↔ ∃ k : ℤ, a*x = (k : ℝ) := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (phase_eq_iff a a x 1 0).1 (h 1)
    refine ⟨k, ?_⟩
    norm_num at hk
    linarith
  · rintro ⟨k,hk⟩ n
    apply (phase_eq_iff a a x n 0).2
    use k*n
    rw [hk]
    push_cast
    ring

theorem rotor_rephases_iff {ε ℏ : ℝ} (hε : 0 < ε) (hℏ : 0 < ℏ) (t : ℝ) :
    Aligned 1 (t / tick ε ℏ) ↔ ∃ k : ℤ, t = (k : ℝ) * tick ε ℏ := by
  have ht : 0 < tick ε ℏ := by unfold tick; positivity
  simp_rw [aligned_iff, one_mul, div_eq_iff ht.ne']

/-- For `ε > 0` and `ℏ > 0`, the rotor tick is the least positive alignment time in the unit
sector and the least nonnegative zero of the equal-weight overlap for rotor levels zero and one. -/
theorem tick_isLeast_alignment_and_first_write {ε ℏ : ℝ} (hε : 0 < ε) (hℏ : 0 < ℏ) :
    IsLeast {t : ℝ | 0 < t ∧ Aligned 1 (t / tick ε ℏ)} (tick ε ℏ) ∧
    IsLeast {t : ℝ | 0 ≤ t ∧ WriteRate.overlap Landauer.ProbDist.uniformBit
      (fun b : Bool => if b then energy ε 1 else energy ε 0) ℏ t = 0} (tick ε ℏ) := by
  constructor
  · have hτ : 0 < tick ε ℏ := by unfold tick; positivity
    refine ⟨⟨hτ, (rotor_rephases_iff hε hℏ _).2 ⟨1, by simp⟩⟩, ?_⟩
    rintro t ⟨ht, ha⟩
    obtain ⟨k, rfl⟩ := (rotor_rephases_iff hε hℏ t).1 ha
    have hk : 0 < k := by exact_mod_cast pos_of_mul_pos_left ht hτ.le
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    simpa using mul_le_mul_of_nonneg_right hk' hτ.le
  · let E := fun b : Bool => if b then energy ε 1 else energy ε 0
    have hgap : E true ≠ E false := by simpa [E, energy] using hε.ne'
    have hwrite := WriteRate.two_level_first_write E hℏ hgap
    have hspread : WriteRate.energySpread Landauer.ProbDist.uniformBit E = ε / 2 := by
      rw [WriteRate.two_level_energySpread]
      simp [E, energy]; positivity
    rw [hspread, show 2 * (ε / 2) = ε by ring] at hwrite
    exact hwrite

#print axioms tick_isLeast_alignment_and_first_write

/-- Every transition in all three sectors is compared to one common phase. -/
def ControlAligned (x : ℝ) : Prop :=
  ∀ (a : ℝ), (a = 1/256 ∨ a = 1 ∨ a = 256) →
    ∀ n : ℤ, phase a x n = phase 1 x 0

private theorem phase_at_even_scale (a x : ℝ) (k : ℤ) (h : a*x = 2*(k : ℝ)) (n : ℤ) :
    phase a x n = 1 := by
  apply Circle.exp_eq_one.2
  refine ⟨-(k*(2*n+1)), ?_⟩
  rw [h]
  push_cast
  ring

/-- A direct sum with energies scaled by 1/256, 1 and 256 first returns to
a common transition phase at 512 times the pure rotor beat period. -/
theorem control_rephases_iff (x : ℝ) :
    ControlAligned x ↔ ∃ k : ℤ, x = 512*(k : ℝ) := by
  constructor
  · intro h
    have hs : Aligned (1/256) x := fun n =>
      (h _ (Or.inl rfl) n).trans (h _ (Or.inl rfl) 0).symm
    obtain ⟨m,hm⟩ := (aligned_iff _ _).1 hs
    obtain ⟨j,hj⟩ := (phase_eq_iff _ _ x 0 0).1 (h _ (Or.inl rfl) 0)
    norm_num at hj
    have hm' : x = 256*(m : ℝ) := by linarith
    have z : 255*m = -2*j := by
      have v : (255 : ℝ)*m = -2*j := by linarith
      exact_mod_cast v
    have evenm : m = 2*(m/2) := by omega
    use m/2
    rw [hm', show (m : ℝ) = 2*((m/2 : ℤ) : ℝ) by exact_mod_cast evenm]
    ring
  · rintro ⟨k,rfl⟩ a ha n
    have h1 (i : ℤ) : phase 1 (512*(k : ℝ)) i = 1 := by
      apply phase_at_even_scale _ _ (256*k)
      push_cast
      ring
    rw [h1 0]
    rcases ha with rfl|rfl|rfl
    · apply phase_at_even_scale _ _ k
      ring
    · exact h1 n
    · apply phase_at_even_scale _ _ (65536*k)
      push_cast
      ring

/-- A normalized positive average of phase factors has unit magnitude exactly
when all contributing lines coincide. This applies to the infinite Gibbs
ensemble as well as to the direct sum of the three sectors. -/
theorem unit_contrast_iff {ι : Type*} (i₀ : ι) (p : ι → ℝ) (z : ι → Circle)
    (hp : ∀ i, 0 < p i) (hs : HasSum p 1) {C : ℂ}
    (hc : HasSum (fun i => (p i : ℂ) * (z i : ℂ)) C) :
    ‖C‖ = 1 ↔ ∀ i, z i = z i₀ := by
  constructor
  · intro hn
    have hsq : Complex.normSq C = 1 := by simp [Complex.normSq_eq_norm_sq, hn]
    have hr : HasSum (fun i => p i * ((z i : ℂ) * star C).re) 1 := by
      have h := Complex.hasSum_re (hc.mul_right (star C))
      simpa [mul_assoc, Complex.mul_conj, hsq, Complex.mul_re] using h
    let d := fun i => p i - p i * ((z i : ℂ) * star C).re
    have hd : HasSum d 0 := by simpa [d] using hs.sub hr
    have hdpos (i : ι) : 0 ≤ d i := by
      have hbound := Complex.re_le_norm ((z i : ℂ) * star C)
      simp [hn] at hbound
      exact sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_left hbound (hp i).le)
    have he (i : ι) : (z i : ℂ) = C := by
      have hle := hd.summable.le_tsum i (fun j _ => hdpos j)
      rw [hd.tsum_eq] at hle
      have hz : d i = 0 := le_antisymm hle (hdpos i)
      have hprod : p i * (1 - ((z i : ℂ) * star C).re) = 0 := by
        simpa only [mul_sub, mul_one] using hz
      have hreal := (mul_eq_zero.mp hprod).resolve_left (hp i).ne'
      apply sub_eq_zero.mp
      apply Complex.normSq_eq_zero.mp
      rw [Complex.normSq_sub, Circle.normSq_coe, hsq]
      change 1 + 1 - 2 * ((z i : ℂ) * star C).re = 0
      linarith only [hreal]
    intro i
    exact Subtype.ext ((he i).trans (he i₀).symm)
  · intro h
    have constant : HasSum (fun i => (p i : ℂ) * (z i : ℂ)) (z i₀ : ℂ) := by
      simp_rw [h]
      simpa using (Complex.hasSum_ofReal.mpr hs).mul_right (z i₀ : ℂ)
    simp [hc.unique constant]

/-- Perfect measured contrast for the unit angular shift in the pure rotor. -/
theorem rotor_contrast_iff {ε ℏ : ℝ} (hε : 0 < ε) (hℏ : 0 < ℏ)
    (t : ℝ) (p : ℤ → ℝ) (hp : ∀ i, 0 < p i) (hs : HasSum p 1) {C : ℂ}
    (hc : HasSum (fun n => (p n : ℂ) * (phase 1 (t / tick ε ℏ) n : ℂ)) C) :
    ‖C‖ = 1 ↔ ∃ k : ℤ, t = (k : ℝ) * tick ε ℏ :=
  (unit_contrast_iff 0 p _ hp hs hc).trans (rotor_rephases_iff hε hℏ t)

abbrev ControlSector := {a : ℝ // a = 1/256 ∨ a = 1 ∨ a = 256}

/-- Perfect measured contrast for the three-sector control. The weights may
include the distinct shell multiplicities and the Gibbs factor at any
positive finite temperature. Time x is expressed in pure-rotor periods. -/
theorem control_contrast_iff (x : ℝ) (p : ControlSector × ℤ → ℝ)
    (hp : ∀ i, 0 < p i) (hs : HasSum p 1) {C : ℂ}
    (hc : HasSum (fun i : ControlSector × ℤ =>
      (p i : ℂ) * (phase i.1.val x i.2 : ℂ)) C) :
    ‖C‖ = 1 ↔ ∃ k : ℤ, x = 512*(k : ℝ) := by
  let ref : ControlSector × ℤ := (⟨1, Or.inr (Or.inl rfl)⟩, 0)
  have measured := unit_contrast_iff ref p
    (fun i : ControlSector × ℤ => phase i.1.val x i.2) hp hs hc
  rw [measured, ← control_rephases_iff]
  constructor
  · intro h a ha n
    exact h (⟨a, ha⟩, n)
  · intro h i
    exact h i.1.val i.1.property i.2

/-- The global angle shift adds one to every rotor charge. Its kinetic gap
depends only on the total charge and the number of rotors. -/
theorem collective_shift_gap {N : ℕ} (ε : ℝ) (q : Fin N → ℤ) :
    (∑ j, energy ε (q j + 1)) - (∑ j, energy ε (q j)) =
      ε * (2 * ((∑ j, q j : ℤ) : ℝ) + N) := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [unit_shift_gap]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

private theorem total_charge_surjective {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∃ q : Fin N → ℤ, ∑ j, q j = m := by
  classical
  use fun j => if j = ⟨0, hN⟩ then m else 0
  simp

def collectivePhase {N : ℕ} (x : ℝ) (q : Fin N → ℤ) : Circle :=
  Circle.exp (-Real.pi * x * (2 * ((∑ j, q j : ℤ) : ℝ) + N))

private theorem collectivePhase_factor {N : ℕ} (x : ℝ) (q : Fin N → ℤ) :
    collectivePhase x q = phase 1 x (∑ j, q j) *
      Circle.exp (-Real.pi * x * ((N : ℝ) - 1)) := by
  unfold collectivePhase phase
  rw [← Circle.exp_add]
  congr 1
  ring

/-- Every total charge occurs for a nonempty rotor ensemble. The common
offset N affects the phase at the tick but leaves its recurrence time fixed.
An interaction extends this selection rule when it commutes with both the
global shift and total charge; the operator hypotheses are external here. -/
theorem collective_rephases_iff {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (∀ q : Fin N → ℤ, collectivePhase x q = collectivePhase x (fun _ => 0 : Fin N → ℤ)) ↔
      ∃ k : ℤ, x = (k : ℝ) := by
  have singly := aligned_iff 1 x
  rw [one_mul] at singly
  rw [← singly]
  simp_rw [collectivePhase_factor, Finset.sum_const_zero, mul_left_inj]
  constructor
  · intro h m
    obtain ⟨q, hq⟩ := total_charge_surjective hN m
    simpa only [hq] using h q
  · intro h q
    exact h _

end
end Unification.ThermalRotorTick
