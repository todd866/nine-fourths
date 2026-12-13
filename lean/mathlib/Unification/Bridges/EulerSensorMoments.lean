import Unification.AdvectedEulerSensor
import Unification.DeffPhase

/-!
# Exact sampled moments of the two-mode vorticity sensor

At the `N` sample times `t_j = 2πj/N` (`0 ≤ j < N`) with `N ≥ 13`, the
unit-speed sensor has mean square 1 and fourth moment 9/4. Its two cosines give
four Fourier coefficients of 1/2. The pair sums lie in the interval from −6 to 6,
so the grid distinguishes them all. The 36 matching ordered quartets each
contribute 1/16.
-/

namespace Unification.Bridges.EulerSensorMoments

open AdvectedEulerSensor DeffPhase Complex
open scoped BigOperators ComplexConjugate

private def mode (i : Fin 4) (_ : Fin 1) : ℤ := ![2, -2, 3, -3] i

private theorem bounds (i : Fin 4) (j : Fin 1) : -3 ≤ mode i j ∧ mode i j ≤ 3 := by
  fin_cases i <;> norm_num [mode]

private noncomputable abbrev synthesis {N : ℕ} [NeZero N] :=
  field (N := N) (gridMode ∘ mode) (fun _ => (1 / 2 : ℂ))

private theorem sample_eq {N : ℕ} [NeZero N] (x : Fin 1 → ZMod N) :
    synthesis x = (sensor 1 (2 * Real.pi * ((x 0).val : ℝ) / N) : ℂ) := by
  let t : ℝ := 2 * Real.pi * ((x 0).val : ℝ) / N
  have character (k : ℤ) :
      gridChar (gridMode (fun _ : Fin 1 => k)) x = exp (((k : ℂ) * t) * I) := by
    simp only [gridChar, AddChar.compAddMonoidHom_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Fin.sum_univ_one, gridMode]
    have hx : (k : ZMod N) * x 0 = ((k * ((x 0).val : ℤ) : ℤ) : ZMod N) := by simp
    rw [hx, ZMod.stdAddChar_coe]
    dsimp [t]
    push_cast
    congr 1
    ring
  change field _ _ x = (sensor 1 t : ℂ)
  rw [sensor_record]
  simp only [field, Fin.sum_univ_four, Function.comp_apply, mul_one, ofReal_add,
    ofReal_cos, ofReal_mul, ofReal_ofNat, Complex.cos]
  change (1 / 2 : ℂ) * gridChar (gridMode (fun _ : Fin 1 => (2 : ℤ))) x +
    1 / 2 * gridChar (gridMode (fun _ : Fin 1 => (-2 : ℤ))) x +
    1 / 2 * gridChar (gridMode (fun _ : Fin 1 => (3 : ℤ))) x +
    1 / 2 * gridChar (gridMode (fun _ : Fin 1 => (-3 : ℤ))) x = _
  simp only [character, Int.cast_neg, Int.cast_ofNat, neg_mul]
  ring

private theorem quartet_count :
    (∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
      if mode p.1 + mode p.2 = mode q.1 + mode q.2 then 1 else 0 : ℕ) = 36 := by
  decide

private theorem quartet_weight :
    (∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
      if mode p.1 + mode p.2 = mode q.1 + mode q.2 then (1 / 16 : ℂ) else 0) = 9 / 4 := by
  have count := congrArg (fun c : ℕ => (c : ℂ) / 16) quartet_count
  push_cast at count
  simpa only [Finset.sum_div, ite_div, zero_div, show (36 / 16 : ℂ) = 9 / 4 by norm_num]
    using count

/-- Sampling the unit-speed sensor at the N equally spaced times 2πj/N gives
mean square 1 and fourth moment 9/4 whenever N ≥ 13. -/
theorem sampled_moments (N : ℕ) (hN : 13 ≤ N) :
    let v (j : Fin N) := sensor 1 (2 * Real.pi * (j.val : ℝ) / N)
    (∑ j, v j ^ 2) / N = 1 ∧ (∑ j, v j ^ 4) / N = 9 / 4 := by
  cases N with
  | zero => omega
  | succ n =>
    let N := n + 1
    let v (j : Fin N) := sensor 1 (2 * Real.pi * (j.val : ℝ) / N)
    have realField (x : Fin 1 → ZMod N) : conj (synthesis x) = synthesis x := by
      rw [sample_eq, conj_ofReal]
    have reindex (m : ℕ) :
        (∑ x : Fin 1 → ZMod N, synthesis x ^ m) / (Fintype.card (Fin 1 → ZMod N) : ℂ) =
          ((∑ j, v j ^ m) / N : ℝ) := by
      push_cast
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one]
      congr 1
      exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod N)) _ _ fun x => by
        rw [sample_eq]
        rfl
    have hinj : Function.Injective mode := by
      intro i j hij
      have := congrFun hij (0 : Fin 1)
      fin_cases i <;> fin_cases j <;> simp_all [mode]
    have second := scalar_parseval mode _ hinj bounds (N := N) (by dsimp [N]; omega) realField
    have fourth := scalar_quartets mode _ bounds (N := N) (by dsimp [N]; omega) realField
    rw [reindex] at second fourth
    constructor
    · norm_num at second
      exact_mod_cast second
    · have weight : (1 / 2 : ℂ) * (1 / 2) * conj (1 / 2) * conj (1 / 2) = 1 / 16 := by
        norm_num [map_ofNat]
      rw [weight, quartet_weight] at fourth
      exact Complex.ofReal_injective (fourth.trans (by push_cast; rfl))

/-- The 13 samples at times 2πj/13 have mean square 1 and fourth moment 9/4. -/
theorem sampled_moments_thirteen :
    let v (j : Fin 13) := sensor 1 (2 * Real.pi * (j.val : ℝ) / 13)
    (∑ j, v j ^ 2) / 13 = 1 ∧ (∑ j, v j ^ 4) / 13 = 9 / 4 := by
  simpa using sampled_moments 13 (by decide)

#print axioms sampled_moments
#print axioms sampled_moments_thirteen

end Unification.Bridges.EulerSensorMoments
