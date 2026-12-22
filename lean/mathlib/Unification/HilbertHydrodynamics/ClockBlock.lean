import Unification.HilbertHydrodynamics.ClockPreparation
import Unification.HilbertHydrodynamics.ClockJetAux

/-!
# The four populated clock sites through index five

The radius-ten cube contains band indices -5 through 5. The prepared
band vanishes on the nonpositive indices and at one. Positions of the
reciprocal detector are therefore linear measurements on four real
coefficients. The harmonic at four is retained in this accounting.
-/

noncomputable section
namespace HilbertSpine.ShearSector

abbrev ClockBlock := Fin 4 → ℝ

def clockEmbed : ClockBlock →L[ℝ] Band :=
  ∑ i : Fin 4, (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℝ) 2 (i.val + 2)).comp
    (ContinuousLinearMap.proj i)

theorem clockEmbed_apply (a : ClockBlock) (j : ℤ) :
    clockEmbed a j = ∑ i : Fin 4, if j = (i.val : ℤ) + 2 then a i else 0 := by
  have he : clockEmbed a = ∑ i : Fin 4, lp.single 2 ((i.val : ℤ)+2) (a i) := by
    simp only [clockEmbed, sum_apply, ContinuousLinearMap.comp_apply,
      lp.singleContinuousLinearMap_apply, ContinuousLinearMap.proj_apply]
  rw [he]
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Pi.single_apply]

theorem clockEmbed_at (a : ClockBlock) (i : Fin 4) :
    clockEmbed a ((i.val : ℤ) + 2) = a i := by
  rw [clockEmbed_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    rw [ite_eq_right_iff]
    intro he
    exact (hk (Fin.ext (by omega))).elim
  · simp

theorem clockEmbed_out (a : ClockBlock) {j : ℤ} (hj : j < 2 ∨ 5 < j) :
    clockEmbed a j = 0 := by
  rw [clockEmbed_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact ite_eq_right (by omega)

def clockBlock (σ : ℝ) (h : 1 < σ) (s : ℝ) : ClockBlock :=
  fun i => primeBand σ h s ((i.val : ℤ) + 2)

theorem clockBlock_continuous (σ : ℝ) (h : 1 < σ) :
    Continuous (clockBlock σ h) := by
  refine continuous_pi fun i => ?_
  have he (s : ℝ) : clockBlock σ h s i =
      Real.sin (s * Real.log ((i.val + 2 : ℕ) : ℝ)) * Real.sqrt (Unification.PrimeOrbitStates.weight σ (i.val + 2)) := by
    simpa only [clockBlock, Nat.cast_add, Nat.cast_ofNat] using primeBand_at σ h s (i.val + 2)
  simp_rw [he]
  exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).mul continuous_const

theorem clockBlock_cut (σ : ℝ) (h : 1 < σ) (s : ℝ) :
    clockEmbed (clockBlock σ h s) = bandCut 5 (primeBand σ h s) := by
  apply lp.ext
  funext j
  change clockEmbed _ j = bandCut 5 _ j
  simp only [bandCut_apply, abs_le]
  by_cases hj : j < 2 ∨ 5 < j
  · rw [clockEmbed_out _ hj]
    split
    · by_cases h1 : j = 1
      · rw [h1, primeBand_one]
      exact (primeBand_left σ h s j (by omega)).symm
    · rfl
  · let i : Fin 4 := ⟨(j-2).toNat, by omega⟩
    have hi : (i.val : ℤ) + 2 = j := by dsimp [i]; omega
    rw [ite_eq_left (by omega : -((5 : ℕ) : ℤ) ≤ j ∧ j ≤ ((5 : ℕ) : ℤ)), ← hi, clockEmbed_at]
    rfl

theorem clockBlock_injective (σ : ℝ) (h : 1 < σ) :
    Function.Injective (clockBlock σ h) := by
  intro s t e
  exact primeBand_identifies σ h (congrFun e 0) (congrFun e 1) (congrFun e 3)

/-- A single spring-position measurement in the actual cube evolution. -/
def clockSample (b g ω γ t : ℝ) : ClockBlock →L[ℝ] ℝ :=
  let U := (ContinuousLinearMap.inl ℝ Band (ℝ × ℝ)).comp clockEmbed
  let A := (stateCut 5).comp (bandGenerator b g ω γ)
  (clockRow b g ω γ 0).comp ((NormedSpace.exp (t • A)).comp ((stateCut 5).comp U))

theorem clockSample_apply (b g ω γ t : ℝ) (a : ClockBlock) :
    clockSample b g ω γ t a =
      (approximation b g ω γ (clockEmbed a, 0, 0) 5 t).2.1 := rfl

def clockPosition (σ : ℝ) (h : 1 < σ) (b g ω γ s t : ℝ) : ℝ :=
  (approximation b g ω γ (primeBand σ h s, 0, 0) 5 t).2.1

theorem clockPosition_sample (σ : ℝ) (h : 1 < σ) (b g ω γ s t : ℝ) :
    clockPosition σ h b g ω γ s t = clockSample b g ω γ t (clockBlock σ h s) := by
  rw [clockSample_apply, clockBlock_cut]
  have hc (u : Band) : bandCut 5 (bandCut 5 u) = bandCut 5 u := by
    apply lp.ext
    funext j
    change bandCut 5 _ j = bandCut 5 _ j
    simp only [bandCut_apply]
    split <;> simp_all
  simp only [clockPosition, approximation, stateCut_apply, hc]

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.clockEmbed_apply
#print axioms HilbertSpine.ShearSector.clockEmbed_at
#print axioms HilbertSpine.ShearSector.clockEmbed_out
#print axioms HilbertSpine.ShearSector.clockBlock_continuous
#print axioms HilbertSpine.ShearSector.clockBlock_cut
#print axioms HilbertSpine.ShearSector.clockBlock_injective
#print axioms HilbertSpine.ShearSector.clockSample_apply
#print axioms HilbertSpine.ShearSector.clockPosition_sample
