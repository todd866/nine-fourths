import Mathlib.Analysis.Calculus.Deriv.Comp
import Unification.Clocks
import Unification.Quantum.States

/-!
# Complex structure and unregistered phase

For nonzero complex pair data, individual off-diagonal phases are the part no clock-free
record holds. Magnitudes and loop phases are what it can hold, with diagonal phases included
as loops of length one.

A continuous unregistered phase with no nonzero vector fixed by the whole action forces a
commuting complex structure. Theorem 1 proves this for a generator whose square is a negative
scalar multiple of the identity. In the general finite-dimensional case, the real circle representation
decomposes into isotypic summands. The absence of fixed vectors excludes the trivial summand.
On the summand of frequency \(n>0\), the generator squares to \(-n^2\) times the identity,
so dividing the generator there by \(n\) gives the complex structure on that summand.

This is consistent with the experimental refutation of real-number quantum theory in
networks with independent sources. Renou et al. established the distinguishing predictions
and proposed the test (Nature 600, 625–629, 2021, doi:10.1038/s41586-021-04160-4).
Li et al. carried out the network test (Phys. Rev. Lett. 128, 040402, 2022,
doi:10.1103/PhysRevLett.128.040402).
-/

namespace Unification.ComplexUnregistered

open Clocks
open scoped InnerProductSpace

/-- A one-parameter group with generator squaring to `-c • 1`, for `c > 0`, has a commuting
complex structure. The derivative hypothesis identifies the generator at the identity.
The square hypothesis already excludes nonzero fixed vectors. -/
theorem complexStructure_of_unregisteredPhase
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (R : ℝ → V →ₗ[ℝ] V) (hadd : ∀ s t, R (s + t) = R s * R t)
    (A : V →ₗ[ℝ] V) (hgen : ∀ v : V, HasDerivAt (fun t => R t v) (A v) 0)
    {c : ℝ} (hc : 0 < c) (hA : A * A = -(c • 1)) :
    ∃ J : V →ₗ[ℝ] V, J * J = -1 ∧ ∀ t, Commute J (R t) := by
  have hcomm (t : ℝ) : Commute A (R t) := by
    apply LinearMap.ext
    intro v
    let T := LinearMap.toContinuousLinearMap (R t)
    have hleft := hgen (R t v)
    have hright := T.hasFDerivAt.comp_hasDerivAt 0 (hgen v)
    have hfun : (fun s => T (R s v)) = fun s => R s (R t v) := by
      funext s
      change (R t * R s) v = (R s * R t) v
      rw [← hadd, ← hadd, add_comm t s]
    change HasDerivAt (fun s => T (R s v)) (T (A v)) 0 at hright
    rw [hfun] at hright
    exact hleft.unique hright
  refine ⟨(√c)⁻¹ • A, ?_, fun t => (hcomm t).smul_left _⟩
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hA, smul_neg, smul_smul]
  rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne', one_smul]

/-- For a nonzero entry, divide out its magnitude to obtain its unit phase. -/
noncomputable def entryPhases {ι : Type*} (X : PairData ι ℂ) : PairData ι ℂ :=
  fun i j => X i j / (‖X i j‖ : ℂ)

/-- Entry magnitudes and all directed loop products of the unit phases. -/
noncomputable def phaseRecord {ι : Type*} (X : NonzeroPairData ι ℂ) :
    (ι → ι → ℝ) × ((m : ℕ) → (Fin (m + 1) → ι) → ℂ) :=
  (fun i j => ‖X.1 i j‖, fun _ c => cycleProd (entryPhases X.1) c)

private theorem entry_polar {ι : Type*} (X : NonzeroPairData ι ℂ) (i j : ι) :
    X.1 i j = (‖X.1 i j‖ : ℂ) * entryPhases X.1 i j ∧ ‖entryPhases X.1 i j‖ = 1 := by
  have hn : ‖X.1 i j‖ ≠ 0 := norm_ne_zero_iff.mpr (X.2 i j)
  have hn' : (‖X.1 i j‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold entryPhases
  constructor
  · rw [mul_div_left_comm, div_self hn', mul_one]
  · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hn]

private theorem entryPhases_shiftAction {ι : Type*} (u : ClockShift ι ℂ)
    (hu : ∀ i, ‖(u i : ℂ)‖ = 1) (X : PairData ι ℂ) :
    entryPhases (shiftAction u X) = shiftAction u (entryPhases X) := by
  funext i j
  rw [entryPhases, norm_shiftAction_of_phase u hu]
  simp only [shiftAction, entryPhases, div_eq_mul_inv]
  ring

private theorem cycleProd_eq_magnitudes_mul_phases {ι : Type*} (X : NonzeroPairData ι ℂ)
    {m : ℕ} (c : Fin (m + 1) → ι) :
    cycleProd X.1 c =
      cycleProd (fun i j => (‖X.1 i j‖ : ℂ)) c * cycleProd (entryPhases X.1) c := by
  unfold cycleProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ => (entry_polar X (c r) (c (cycleNext r))).1

/-- Polar decomposition separates magnitudes from the individual phases. Every off-diagonal
phase can move under a clock shift. Equality of the magnitudes and loop phases is equivalent to
lying in the same phase-only orbit, so these data determine every clock-free record. -/
theorem record_split {ι : Type*} :
    (∀ (X : NonzeroPairData ι ℂ) i j,
      X.1 i j = (‖X.1 i j‖ : ℂ) * entryPhases X.1 i j ∧ ‖entryPhases X.1 i j‖ = 1) ∧
    (∀ (X : NonzeroPairData ι ℂ) i j, i ≠ j →
      ∃ u : ClockShift ι ℂ, (∀ k, ‖(u k : ℂ)‖ = 1) ∧
        entryPhases (shiftAction u X.1) i j ≠ entryPhases X.1 i j) ∧
    (∀ X Y : NonzeroPairData ι ℂ, phaseRecord X = phaseRecord Y ↔
      ∃ u : ClockShift ι ℂ, (∀ k, ‖(u k : ℂ)‖ = 1) ∧ shiftAction u X.1 = Y.1) := by
  classical
  refine ⟨entry_polar, ?_, ?_⟩
  · intro X i j hij
    let u : ClockShift ι ℂ := fun k => if k = i then -1 else 1
    have hu (k : ι) : ‖(u k : ℂ)‖ = 1 := by
      by_cases h : k = i <;> simp [u, h]
    refine ⟨u, hu, ?_⟩
    rw [entryPhases_shiftAction u hu]
    have hn : entryPhases X.1 i j ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [(entry_polar X i j).2]; exact one_ne_zero)
    have hneg : (-1 : ℂˣ) ≠ 1 := by
      intro h
      have he := congrArg (Units.val : ℂˣ → ℂ) h
      norm_num at he
    exact shiftAction_localized_ne (-1) hneg hij (entryPhases X.1) hn
  · intro X Y
    constructor
    · intro h
      have hm : ∀ i j, ‖X.1 i j‖ = ‖Y.1 i j‖ :=
        fun i j => congrFun (congrFun (congrArg Prod.fst h) i) j
      have hcycle : ∀ (m : ℕ) (c : Fin (m + 1) → ι), cycleProd X.1 c = cycleProd Y.1 c := by
        intro m c
        have hp := congrFun (congrFun (congrArg Prod.snd h) m) c
        change cycleProd (entryPhases X.1) c = cycleProd (entryPhases Y.1) c at hp
        rw [cycleProd_eq_magnitudes_mul_phases X, cycleProd_eq_magnitudes_mul_phases Y, hp]
        simp only [cycleProd, hm]
      obtain ⟨u, hu⟩ := (sameOrbit_iff_cycles X Y).mpr hcycle
      by_cases hι : Nonempty ι
      · obtain ⟨i₀⟩ := hι
        -- Dividing by a common shift leaves the action unchanged.
        let v : ClockShift ι ℂ := fun i => u i / u i₀
        refine ⟨v, ?_, ?_⟩
        · intro i
          have hnorm := congrArg norm (congrFun (congrFun hu i) i₀)
          simp only [shiftAction, ← div_eq_mul_inv, norm_div, norm_mul, ← hm] at hnorm
          have hn : ‖(u i₀ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
          have heq : ‖(u i : ℂ)‖ * ‖X.1 i i₀‖ = ‖(u i₀ : ℂ)‖ * ‖X.1 i i₀‖ := by
            simpa only [mul_comm ‖X.1 i i₀‖] using (div_eq_iff hn).mp hnorm
          have hv := mul_right_cancel₀ (norm_ne_zero_iff.mpr (X.2 i i₀)) heq
          simp [v, div_eq_mul_inv, hv, hn]
        · rw [← hu]
          funext i j
          have heq : v i / v j = u i / u j := by simp [v, div_div_div_cancel_right]
          simpa only [shiftAction, div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val,
            mul_right_comm] using congrArg (fun a : ℂˣ => (a : ℂ) * X.1 i j) heq
      · exact ⟨1, fun i => (hι ⟨i⟩).elim, funext fun i => (hι ⟨i⟩).elim⟩
    · rintro ⟨u, hu, heq⟩
      apply Prod.ext
      · funext i j
        change ‖X.1 i j‖ = ‖Y.1 i j‖
        rw [← heq, norm_shiftAction_of_phase u hu]
      · funext m c
        change cycleProd (entryPhases X.1) c = cycleProd (entryPhases Y.1) c
        rw [← heq, entryPhases_shiftAction u hu, cycleProd_shiftAction]

/-- Independent diagonal phases leave each squared overlap with the measured basis
unchanged and hence preserve the pure-state Born probability for that outcome. -/
theorem born_discards_phase {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) (i : ι) :
    let ψ' : EuclideanSpace ℂ ι := WithLp.toLp 2 fun j => u j * ψ j
    let e := EuclideanSpace.basisFun ι ℂ i
    ‖⟪e, ψ'⟫_ℂ‖ ^ 2 = ‖⟪e, ψ⟫_ℂ‖ ^ 2 ∧
      (Matrix.vecMulVec ψ'.ofLp (star ψ'.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace =
        (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace := by
  let ψ' : EuclideanSpace ℂ ι := WithLp.toLp 2 fun j => u j * ψ j
  let e := EuclideanSpace.basisFun ι ℂ i
  have hnorm : ‖u i * ψ i‖ = ‖ψ i‖ := by rw [norm_mul, hu, one_mul]
  have hprob : ‖⟪e, ψ'⟫_ℂ‖ ^ 2 = ‖⟪e, ψ⟫_ℂ‖ ^ 2 := by
    simp only [e, EuclideanSpace.basisFun_inner]
    exact congrArg (fun r : ℝ => r ^ 2) hnorm
  refine ⟨hprob, ?_⟩
  change (Matrix.vecMulVec ψ'.ofLp (star ψ'.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace =
    (Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) * Matrix.vecMulVec e.ofLp (star e.ofLp)).trace
  rw [Quantum.pure_born_probability ψ' e, Quantum.pure_born_probability ψ e]
  simp only [Complex.normSq_eq_norm_sq, norm_inner_symm (𝕜 := ℂ) _ e, hprob]

end Unification.ComplexUnregistered

#print axioms Unification.ComplexUnregistered.complexStructure_of_unregisteredPhase
#print axioms Unification.ComplexUnregistered.entry_polar
#print axioms Unification.ComplexUnregistered.entryPhases_shiftAction
#print axioms Unification.ComplexUnregistered.cycleProd_eq_magnitudes_mul_phases
#print axioms Unification.ComplexUnregistered.record_split
#print axioms Unification.ComplexUnregistered.born_discards_phase
