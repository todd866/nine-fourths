import Unification.HilbertHydrodynamics.ShearTruncated

/-!
# Physical energy of the bilateral shear embedding

Each real coordinate contributes a conjugate pair of Fourier waves.
The factor one half in kinetic energy cancels that multiplicity. The
constant shear contributes b², including when the band is empty.
The infinite identity is a sum over the entire three-dimensional lattice.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification Unification.Triads Unification.PhaseCascade Unification.PrimeOrbitStates

theorem band_mode_energy (b : ℝ) (u : ℤ → ℝ) (k : Wave) :
    modeNormSq (W b u k) = (bandPlus u k ^ 2 + bandPlus u (-k) ^ 2) +
      ((if k = carrier then b^2 else 0) + (if k = -carrier then b^2 else 0)) := by
  have signalSq : Complex.normSq (S u k) = bandPlus u k ^ 2 + bandPlus u (-k) ^ 2 := by
    by_cases hk : k ∈ Set.range R
    · obtain ⟨j,rfl⟩ := hk
      simp [S, band_plus_off u (band_separated j), sq]
    · simp [S, band_plus_off u hk, sq]
  have shearSq : Complex.normSq (shear b k) =
      (if k = carrier then b^2 else 0) + (if k = -carrier then b^2 else 0) := by
    by_cases hk : k = carrier
    · subst k
      have hne : carrier ≠ -carrier := by
        intro h
        have e : (2 : ℤ) = -2 := congrFun h 2
        norm_num at e
      simp [shear, hne, sq]
    · simp only [shear, ite_eq_right hk]
      split_ifs <;> simp [sq]
  simp [modeNormSq, W, Fin.sum_univ_succ, signalSq, shearSq]

theorem band_plus_sum (u : Band) :
    HasSum (fun k : Wave => bandPlus u k ^ 2) (‖u‖ ^ 2) := by
  have hat (j : ℤ) : bandPlus u (R j) = u j := band_injective.extend_apply _ _ _
  apply (band_injective.hasSum_iff ?_).mp
  · simpa [Function.comp_def, hat, Real.norm_eq_abs, sq_abs] using
      lp.hasSum_norm (p := 2) (by norm_num) u
  · intro k hk
    simp [band_plus_off u hk]

theorem band_total_energy (b : ℝ) (u : Band) :
    HasSum (fun k : Wave => (1 / 2 : ℝ) * modeNormSq (W b u k)) (b^2 + ‖u‖^2) := by
  have hp := band_plus_sum u
  have hn : HasSum (fun k : Wave => bandPlus u (-k) ^ 2) (‖u‖ ^ 2) :=
    (Equiv.neg Wave).hasSum_iff.mpr hp
  have hc := (hasSum_ite_eq carrier (b^2)).add (hasSum_ite_eq (-carrier) (b^2))
  simp_rw [band_mode_energy]
  convert ((hp.add hn).add hc).mul_left (1 / 2 : ℝ) using 1
  ring

/-- No boundary correction is needed for a state already supported in the mask. -/
theorem band_energy (T : Truncation) (hc : carrier ∈ T.K) (b : ℝ) (u : Band)
    (hk : ∀ j, R j ∉ T.K → u j = 0) :
    flowEnergy T (bandField T b u) = b^2 + ‖u‖^2 := by
  have hz (k : Wave) (h : k ∉ T.K) : bandPlus u k = 0 := by
    by_cases hr : k ∈ Set.range R
    · obtain ⟨j,rfl⟩ := hr
      exact (show bandPlus u (R j) = u j from band_injective.extend_apply _ _ j).trans (hk j h)
    exact band_plus_off u hr
  calc
    _ = ∑ k : T.K, (1 / 2 : ℝ) * modeNormSq (W b u k.val) := by
      rw [← Finset.mul_sum]
      rfl
    _ = ∑ k ∈ T.K, (1 / 2 : ℝ) * modeNormSq (W b u k) :=
      Finset.sum_coe_sort T.K (fun k => (1 / 2 : ℝ) * modeNormSq (W b u k))
    _ = b^2 + ‖u‖^2 := by
      rw [← (band_total_energy b u).tsum_eq]
      symm
      apply tsum_eq_sum
      intro k h
      have hn : -k ∉ T.K := fun he => h (by simpa using T.neg_mem he)
      have hp : k ≠ carrier := by rintro rfl; exact h hc
      have hm : k ≠ -carrier := by rintro rfl; exact h (T.neg_mem hc)
      simp [band_mode_energy, hz k h, hz (-k) hn, hp, hm]

theorem band_joint_energy (T : Truncation) (hc : carrier ∈ T.K) (b ω : ℝ) (u : Band)
    (hk : ∀ j, R j ∉ T.K → u j = 0) (q p : ℝ) :
    jointEnergy T ω (bandField T b u) q p = b^2 + ‖u‖^2 + sensorEnergy ω q p := by
  rw [jointEnergy, band_energy T hc b u hk]

/-- With the same carrier, the physical squared distance on the full
lattice (in kinetic-energy units) equals the squared band distance. -/
theorem band_distance (b : ℝ) (u v : Band) :
    HasSum (fun k : Wave => (1 / 2 : ℝ) * modeNormSq (W b u k - W b v k)) (‖u - v‖^2) := by
  have plus (k : Wave) : bandPlus (u - v : Band) k = bandPlus u k - bandPlus v k := by
    by_cases hk : k ∈ Set.range R
    · obtain ⟨j,rfl⟩ := hk
      have atR (w : Band) : bandPlus w (R j) = w j := band_injective.extend_apply _ _ _
      rw [atR, atR, atR]
      rfl
    rw [band_plus_off _ hk, band_plus_off _ hk, band_plus_off _ hk, sub_zero]
  have diff (k : Wave) : W b u k - W b v k = W 0 (u - v : Band) k := by
    funext i
    fin_cases i
    · change S u k - S v k = S (u - v : Band) k
      unfold S
      rw [plus k, plus (-k)]
      push_cast
      ring
    · simp [W, shear]
    · simp [W]
  simp_rw [diff]
  simpa using band_total_energy 0 (u - v)

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.band_mode_energy
#print axioms HilbertSpine.ShearSector.band_plus_sum
#print axioms HilbertSpine.ShearSector.band_total_energy
#print axioms HilbertSpine.ShearSector.band_energy
#print axioms HilbertSpine.ShearSector.band_joint_energy
#print axioms HilbertSpine.ShearSector.band_distance
