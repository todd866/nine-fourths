import DimensionalUnification.Whole
import DimensionalUnification.Core.Chain

/-!
# What a crossing registers is read off the whole

The core's first step copies a state with finitely many levels. Here that state is a reading of the infinite whole. A state of the
whole is an amplitude `ψ` on the torus of all the prime modes (`Whole.State`). It has infinitely many degrees of freedom, and no
clock, position or metric. A record sees a few modes, each to one of `N` steps of a turn, and the Born weight of a reading is the
share of `|ψ|²` on it (`weights`).

* `share`: the whole gives every reading of `d` modes the same share, `1 / N ^ d`. So with the whole undisturbed (`|ψ| = 1`) such
  a record holds `d log N` (`undisturbed`): the same for each mode, whichever modes they are. Records of different modes therefore
  add (`undisturbed_add`). It comes from the whole, whose modes are separate circles, and is no assumption about records. That one
  history of the whole spends its labels in these shares is `Whole.flow_uniform_haar` (for continuous readings); that is where the
  independence of the `log p` is used.
* `crossing_from_whole`: every crossing of the core is such a reading, of one mode. So the core loses nothing by starting from the
  whole: record, heat and Einstein's equation then follow as before.

**Not shown.** Which state the whole is in at a horizon, or which modes a horizon reads. `crossing_from_whole` fits the state to
the crossing. That there is an amplitude on the torus at all, with Born weights, is quantum mechanics put in by hand.
-/

namespace DimensionalUnification.WholeRecord

open MeasureTheory DimensionalUnification.Whole DimensionalUnification.S0 DimensionalUnification.S3 DimensionalUnification.Chain Function

noncomputable section

/-! ## Reading a mode -/

/-- Which of the `N` steps of a turn a phase is in. -/
def step (N : ℕ) [NeZero N] : ModePhase → ZMod N :=
  Periodic.lift (f := fun x : ℝ => ((⌊x * N / (2 * Real.pi)⌋ : ℤ) : ZMod N)) fun x => by
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have e : (x + 2 * Real.pi) * N / (2 * Real.pi) = x * N / (2 * Real.pi) + (N : ℤ) := by
      push_cast; field_simp
    change ((⌊(x + 2 * Real.pi) * N / (2 * Real.pi)⌋ : ℤ) : ZMod N) = _
    rw [e, Int.floor_add_intCast]
    simp

variable {N : ℕ} [NeZero N]

theorem step_coe (x : ℝ) : step N (x : ModePhase) = ((⌊x * N / (2 * Real.pi)⌋ : ℤ) : ZMod N) := rfl

/-- The phase `k` steps round. -/
def turn (k : ZMod N) : ModePhase := ((2 * Real.pi * k.val / N : ℝ) : ModePhase)

theorem step_turn (k : ZMod N) (θ : ModePhase) : step N (turn k + θ) = k + step N θ := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    have e : (2 * Real.pi * k.val / N + x) * N / (2 * Real.pi) = ((k.val : ℤ) : ℝ) + x * N / (2 * Real.pi) := by
      push_cast; field_simp
    change step N (((2 * Real.pi * k.val / N + x : ℝ)) : ModePhase) = k + step N (x : ModePhase)
    rw [step_coe, step_coe, e, Int.floor_intCast_add]
    push_cast
    rw [ZMod.natCast_zmod_val]

theorem measurable_step : Measurable (step N) := by
  refine measurable_from_quotient.2 ?_
  have : Measurable fun x : ℝ => ⌊x * N / (2 * Real.pi)⌋ := Int.measurable_floor.comp (by fun_prop)
  exact (measurable_from_top (f := fun z : ℤ => (z : ZMod N))).comp this

/-! ## Reading the whole -/

variable {d : ℕ}

/-- What a record of the modes `p` reads of a state of the whole. -/
def read (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (θ : State) : Fin d → ZMod N := fun X => step N (θ (p X))

theorem measurable_read (p : Fin d → Nat.Primes) : Measurable (read N p) :=
  measurable_pi_iff.2 fun X => measurable_step.comp (measurable_pi_apply (p X))

theorem measurableSet_read (p : Fin d → Nat.Primes) (c : Fin d → ZMod N) : MeasurableSet (read N p ⁻¹' {c}) :=
  measurable_read p (measurableSet_singleton c)

/-- The readings share out the whole. -/
theorem sum_integral_read (p : Fin d → Nat.Primes) {f : State → ℝ} (hf : Integrable f haar) :
    ∑ c : Fin d → ZMod N, ∫ θ in read N p ⁻¹' {c}, f θ ∂haar = ∫ θ, f θ ∂haar := by
  rw [← integral_iUnion_fintype (fun c => measurableSet_read p c)
    (fun a b hab => Set.disjoint_left.2 fun θ h1 h2 => hab (h1.symm.trans h2)) (fun _ => hf.integrableOn),
    ← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, setIntegral_univ]

/-- **THEOREM** (the whole favours no reading). Every reading of `d` distinct modes has the share `1 / N ^ d`. -/
theorem share {p : Fin d → Nat.Primes} (hp : Injective p) (c : Fin d → ZMod N) :
    haar.real (read N p ⁻¹' {c}) = 1 / (N : ℝ) ^ d := by
  have same : ∀ c, haar.real (read N p ⁻¹' {c}) = haar.real (read N p ⁻¹' {0}) := fun c => by
    let g : State := extend p (fun X => turn (c X)) 0
    have e : (fun θ => g + θ) ⁻¹' (read N p ⁻¹' {c}) = read N p ⁻¹' {0} := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, read, Pi.add_apply, Pi.zero_apply, g,
        hp.extend_apply, step_turn, add_eq_left]
    rw [← e, measureReal_def, measureReal_def, measure_preimage_add]
  have h := sum_integral_read (N := N) p (f := fun _ => 1) (integrable_const _)
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one, same, Finset.sum_const, Finset.card_univ,
    probReal_univ, nsmul_eq_mul, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  push_cast at h
  have hN : (N : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  rw [same, eq_div_iff hN, mul_comm]
  exact h

/-- **The Born weights of a record of the whole**: the share of `|ψ|²` on each reading. -/
def weights (N : ℕ) [NeZero N] (p : Fin d → Nat.Primes) (ψ : State → ℂ) (h : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1) :
    ProbDist (Fin d → ZMod N) where
  prob c := ∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ) ∂haar
  nonneg _ := integral_nonneg fun _ => Complex.normSq_nonneg _
  sum_eq_one := by
    refine (sum_integral_read p ?_).trans h
    by_contra hne
    rw [integral_undef hne] at h
    exact zero_ne_one h

/-- **THEOREM** (the undisturbed whole). A record of `d` distinct modes holds `d log N`, whichever modes they are. -/
theorem undisturbed {p : Fin d → Nat.Primes} (hp : Injective p) :
    shannonEntropy (weights N p (fun _ => 1) (by simp)) = d * Real.log N := by
  have hN : (N : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  have w : ∀ c, (weights N p (fun _ => 1) (by simp)).prob c = 1 / (N : ℝ) ^ d := fun c => by
    simp only [weights, map_one, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one, share hp]
  simp only [shannonEntropy, w, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, one_div, Real.log_inv, Real.log_pow]
  push_cast
  field_simp

/-- Records of different modes add: what `d + e` modes hold is what the first `d` hold and what the other `e` hold. -/
theorem undisturbed_add {e : ℕ} {p : Fin d → Nat.Primes} {q : Fin e → Nat.Primes} (hp : Injective p) (hq : Injective q)
    (hpq : ∀ X Y, p X ≠ q Y) :
    shannonEntropy (weights N (Fin.append p q) (fun _ => 1) (by simp)) =
      shannonEntropy (weights N p (fun _ => 1) (by simp)) + shannonEntropy (weights N q (fun _ => 1) (by simp)) := by
  rw [undisturbed (Fin.append_injective_iff.2 ⟨hp, hq, hpq⟩), undisturbed hp, undisturbed hq]
  push_cast
  ring

/-! ## The core starts from the whole -/

/-- **THEOREM** (every record is a reading of the whole). Any weights on the readings are those of some state of the whole. -/
theorem exists_state {p : Fin d → Nat.Primes} (hp : Injective p) (P : ProbDist (Fin d → ZMod N)) :
    ∃ (ψ : State → ℂ) (h : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1), weights N p ψ h = P := by
  let ψ : State → ℂ := fun θ => ((Real.sqrt (P.prob (read N p θ) * (N : ℝ) ^ d) : ℝ) : ℂ)
  have hpos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))) _
  have sq : ∀ θ, Complex.normSq (ψ θ) = P.prob (read N p θ) * (N : ℝ) ^ d := fun θ => by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt (mul_nonneg (P.nonneg _) hpos.le)]
  have hw : ∀ c, ∫ θ in read N p ⁻¹' {c}, Complex.normSq (ψ θ) ∂haar = P.prob c := fun c => by
    rw [setIntegral_congr_fun (g := fun _ => P.prob c * (N : ℝ) ^ d) (measurableSet_read p c)
      fun θ hθ => by rw [sq, show read N p θ = c from hθ]]
    rw [setIntegral_const, smul_eq_mul, share hp]
    field_simp
  have hint : Integrable (fun θ => Complex.normSq (ψ θ)) haar := by
    simp only [sq]
    refine Integrable.of_bound (((Measurable.of_discrete (f := fun c => P.prob c * (N : ℝ) ^ d)).comp
      (measurable_read p)).aestronglyMeasurable) (∑ c, P.prob c * (N : ℝ) ^ d) (.of_forall fun θ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (P.nonneg _) hpos.le)]
    exact Finset.single_le_sum (f := fun c => P.prob c * (N : ℝ) ^ d) (fun c _ => mul_nonneg (P.nonneg c) hpos.le)
      (Finset.mem_univ _)
  refine ⟨ψ, ?_, ?_⟩
  · rw [← sum_integral_read (N := N) p hint]
    simp only [hw, P.sum_eq_one]
  · cases P
    simp only [weights, hw]

/-- **THEOREM** (nothing is lost). Every crossing of the core is a reading of the whole, through one mode of any choice: the
entropy it registers is that of the reading. -/
theorem crossing_from_whole {bath : ThermalBath} (X : Crossing bath) (p : Fin 1 → Nat.Primes) :
    ∃ (_ : NeZero X.n) (ψ : State → ℂ) (h : ∫ θ, Complex.normSq (ψ θ) ∂haar = 1),
      shannonEntropy (weights X.n p ψ h) = X.registered := by
  have hn : NeZero X.n := ⟨fun e => (Fin.cast e X.blank).elim0⟩
  let i : (Fin 1 → ZMod X.n) ≃ Fin X.n := (Equiv.funUnique (Fin 1) _).trans (ZMod.finEquiv X.n).symm.toEquiv
  let P : ProbDist (Fin 1 → ZMod X.n) :=
    { prob := fun c => (bornDist X.ψ X.unit).prob (i c)
      nonneg := fun _ => ProbDist.nonneg _ _
      sum_eq_one := (i.sum_comp _).trans (ProbDist.sum_eq_one _) }
  obtain ⟨ψ, h, e⟩ := exists_state (injective_of_subsingleton p) P
  refine ⟨hn, ψ, h, ?_⟩
  rw [e, shannonEntropy, Crossing.registered, shannonEntropy]
  exact congrArg _ (i.sum_comp fun j => (bornDist X.ψ X.unit).prob j * Real.log ((bornDist X.ψ X.unit).prob j))

end

end DimensionalUnification.WholeRecord

#print axioms DimensionalUnification.WholeRecord.share
#print axioms DimensionalUnification.WholeRecord.undisturbed
#print axioms DimensionalUnification.WholeRecord.exists_state
#print axioms DimensionalUnification.WholeRecord.crossing_from_whole
