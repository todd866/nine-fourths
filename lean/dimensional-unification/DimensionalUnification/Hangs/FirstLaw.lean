import DimensionalUnification.Hangs.Einstein

/-!
# Why a crossing wastes nothing

The core says that Einstein's equation holds exactly when no crossing wastes heat. Why should none? Because a horizon is in its
thermal state, and what crosses is a small change of it.

What a change wastes is the energy it brings beyond `k_B T` times the entropy it brings. For a record that starts in its thermal
state this is `k_B T` times its relative entropy to that state (`SmallChange.balance`). It is never negative, and it is zero when
nothing has changed. So it has no part of first order (`SmallChange.waste_rate`), and to first order the energy is `k_B T` times
the entropy (`SmallChange.clausius`).

* `absorbed_iff`: a record in its thermal state can take in the energy `Q` while its entropy rises by `A`, to first order, exactly
  when `Q = k_B T A`.
* `absorbed_iff_approached`: for energy that is not negative, this is the same as being a limit of finite exchanges whose waste
  goes to zero (`Spacetime.Approached`).
* `Spacetime.einstein_iff_absorbed`: at every horizon let a record in its thermal state take in the energy that crosses, `δQ`,
  while its entropy rises by `η δA`. That is possible at all of them **exactly when** Einstein's equation holds. Nothing is asked
  about waste, and nothing about the sign of the energy.

So what is left to identify is about one thing, the record that stands at the horizon: what crosses goes into it, and its entropy
rises by `η` times the area gained.

The first law of a thermal state is well known (for entanglement: Blanco, Casini, Hung and Myers 2013), and Jacobson's second
derivation of Einstein's equation (2015) uses it in this way. A thermal record here has finitely many states.
-/

namespace DimensionalUnification.FirstLaw

open DimensionalUnification.S0 DimensionalUnification.S1 DimensionalUnification.S3 DimensionalUnification.SecondLaw

noncomputable section

/-- **A small change of a thermal record.** `state x` is the record after a change of size `x`. At `x = 0` it is in its thermal
state at the temperature of `b`. At a horizon `x` is the size of the patch that is crossed. -/
structure SmallChange (b : ThermalBath) where
  B : Type
  [fin : Fintype B]
  [non : Nonempty B]
  /-- The energy of each state of the record. -/
  level : B → ℝ
  state : ℝ → ProbDist B
  thermal : state 0 = gibbsDist level (1 / b.kT)
  smooth : ∀ i, DifferentiableAt ℝ (fun x => (state x).prob i) 0

attribute [instance] SmallChange.fin SmallChange.non

namespace SmallChange

variable {b : ThermalBath} (X : SmallChange b)

def energy (x : ℝ) : ℝ := meanEnergy X.level (X.state x)

def entropy (x : ℝ) : ℝ := shannonEntropy (X.state x)

/-- What the change wastes: `k_B T` times the relative entropy to the thermal state. -/
def waste (x : ℝ) : ℝ := b.kT * relEntropy (X.state x) (X.state 0)

/-- **The first law, exactly.** The energy that a change brings is `k_B T` times the entropy that it brings, plus its waste. -/
theorem balance (x : ℝ) :
    X.energy x - X.energy 0 = b.kT * (X.entropy x - X.entropy 0) + X.waste x := by
  have hkT := b.hkT.ne'
  have h1 := ReversibleExchange.relEntropy_gibbs X.level (1 / b.kT) (X.state x)
  have h2 := shannonEntropy_gibbsDist X.level (1 / b.kT)
  rw [← X.thermal] at h1 h2
  unfold waste energy entropy
  rw [h1, h2]
  field_simp
  ring

theorem prob_pos (i : X.B) : 0 < (X.state 0).prob i := by
  rw [X.thermal]
  exact gibbsDist_pos _ _ i

theorem waste_nonneg (x : ℝ) : 0 ≤ X.waste x :=
  mul_nonneg b.hkT.le (gibbs_ineq_nonneg _ _ X.prob_pos)

theorem waste_zero : X.waste 0 = 0 := by
  rw [waste, relEntropy_self, mul_zero]

/-- **A small change of a thermal record wastes nothing, to first order.** The waste is never negative and starts from zero. -/
theorem waste_rate : HasDerivAt X.waste 0 0 := by
  have hd : DifferentiableAt ℝ X.waste 0 := by
    unfold waste relEntropy
    refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ =>
      (X.smooth i).mul (((X.smooth i).div_const _).log ?_)) _
    rw [div_self (X.prob_pos i).ne']
    exact one_ne_zero
  have hmin : IsLocalMin X.waste 0 := Filter.Eventually.of_forall fun x => by
    rw [X.waste_zero]
    exact X.waste_nonneg x
  have h := hd.hasDerivAt
  rwa [hmin.deriv_eq_zero] at h

/-- **Heat is temperature times entropy, to first order.** -/
theorem clausius {Q A : ℝ} (hQ : HasDerivAt X.energy Q 0) (hA : HasDerivAt X.entropy A 0) : Q = b.kT * A := by
  have h1 := ((hA.sub_const (X.entropy 0)).const_mul b.kT).add X.waste_rate
  have h2 := hQ.sub_const (X.energy 0)
  rw [add_zero] at h1
  exact h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall X.balance))

theorem entropy_differentiable : DifferentiableAt ℝ X.entropy 0 := by
  unfold entropy shannonEntropy
  exact (DifferentiableAt.fun_sum fun i _ => (X.smooth i).mul ((X.smooth i).log (X.prob_pos i).ne')).neg

end SmallChange

/-- A record in its thermal state at the temperature of `b` **absorbs** the energy `Q` with the entropy `A`: some small change of
some thermal record brings them, to first order. -/
def Absorbed (b : ThermalBath) (Q A : ℝ) : Prop :=
  ∃ X : SmallChange b, HasDerivAt X.energy Q 0 ∧ HasDerivAt X.entropy A 0

/-- A record with two levels, one unit of energy apart, and a change that brings the energy `Q`. -/
theorem exists_change (b : ThermalBath) (Q : ℝ) : ∃ X : SmallChange b, HasDerivAt X.energy Q 0 := by
  let E : Bool → ℝ := fun i => if i then 1 else 0
  set g := gibbsDist E (1 / b.kT) with hg
  have h1 : 0 < g.prob true := gibbsDist_pos _ _ _
  have h0 : 0 < g.prob false := gibbsDist_pos _ _ _
  have hsum : g.prob true + g.prob false = 1 := by rw [← Fintype.sum_bool]; exact g.sum_eq_one
  set m := min (g.prob true) (g.prob false) with hm
  have hmpos : 0 < m := lt_min h1 h0
  have hm1 : m ≤ g.prob true := min_le_left _ _
  have hm0 : m ≤ g.prob false := min_le_right _ _
  -- a change of the upper level's share that stays between `0` and `1`
  let y : ℝ → ℝ := fun x => m * Real.sin (Q / m * x)
  have hy1 : ∀ x, -m ≤ y x := fun x => by nlinarith [Real.neg_one_le_sin (Q / m * x)]
  have hy2 : ∀ x, y x ≤ m := fun x => by nlinarith [Real.sin_le_one (Q / m * x)]
  have hy0 : y 0 = 0 := by simp [y]
  have hy : HasDerivAt y Q 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul (Q / m)).sin).const_mul m
    simp only [id, mul_zero, Real.cos_zero, one_mul, mul_one] at h
    rwa [mul_div_cancel₀ _ hmpos.ne'] at h
  let X : SmallChange b :=
    { B := Bool
      level := E
      state := fun x =>
        { prob := fun i => if i then g.prob true + y x else g.prob false - y x
          nonneg := fun i => by
            cases i
            · simpa using le_trans (hy2 x) hm0
            · simpa using by linarith [hy1 x]
          sum_eq_one := by
            rw [Fintype.sum_bool]
            simp only [ite_true, Bool.false_eq_true, ite_false]
            linarith }
      thermal := by
        ext i
        cases i <;> simp [hy0, hg, E]
      smooth := fun i => by
        cases i
        · simpa using hy.differentiableAt.const_sub (g.prob false)
        · simpa using hy.differentiableAt.const_add (g.prob true) }
  refine ⟨X, ?_⟩
  have hE : X.energy = fun x => g.prob true + y x := funext fun x => by
    simp [SmallChange.energy, meanEnergy, X, E]
  rw [hE]
  exact hy.const_add _

/-- **A thermal record absorbs `Q` with `A` exactly when `Q = k_B T A`.** -/
theorem absorbed_iff {b : ThermalBath} {Q A : ℝ} : Absorbed b Q A ↔ Q = b.kT * A := by
  refine ⟨fun ⟨X, hQ, hA⟩ => X.clausius hQ hA, fun h => ?_⟩
  obtain ⟨X, hX⟩ := exists_change b Q
  have hS := X.entropy_differentiable.hasDerivAt
  have hA : deriv X.entropy 0 = A := mul_left_cancel₀ b.hkT.ne' ((X.clausius hX hS).symm.trans h)
  exact ⟨X, hX, hA ▸ hS⟩

open DimensionalUnification.Geometry.Spacetime in
/-- **Two readings of one crossing.** Energy that is not negative is absorbed by a thermal record exactly when it is approached by
finite reversible exchanges whose waste goes to zero. -/
theorem absorbed_iff_approached {b : ThermalBath} {Q A : ℝ} (hQ : 0 ≤ Q) : Absorbed b Q A ↔ Approached b Q A := by
  rw [absorbed_iff, approached_iff]
  exact ⟨fun h => ⟨h, (mul_nonneg_iff_of_pos_left b.hkT).mp (h ▸ hQ)⟩, And.left⟩

end

end DimensionalUnification.FirstLaw

namespace DimensionalUnification.Geometry.Spacetime

open DimensionalUnification.S6 DimensionalUnification.Chain DimensionalUnification.FirstLaw

variable {d : ℕ} (S : Spacetime d) (K : Scales d)

/-- **Einstein's equation says that horizons are thermal records.** At every null crossing some record in its thermal state, at the
horizon's temperature, takes in the energy that crosses while its entropy rises by `η δA`, to first order in the size of the
patch, **exactly when** the metric's own curvature obeys Einstein's equation with one `Λ` and `G = 1/(4ħη)`. The stress tensor is
any conserved one. -/
theorem einstein_iff_absorbed (hd : 3 ≤ d) :
    (∀ p k, IsNull k → Absorbed (S.bath K p) (S.heatAcross K p k) (S.areaEntropy K p k)) ↔
      ∃ Λ : ℝ, ∀ a b, einsteinTensor S.metric a b + C Λ * S.metric.g a b =
        C (8 * Real.pi * newtonG K.ħ K.η) * S.T a b := by
  rw [← S.clausius_iff_einstein K hd]
  refine forall_congr' fun p => forall_congr' fun k => imp_congr_right fun _ => ?_
  rw [absorbed_iff, areaEntropy, ← mul_assoc]
  exact Iff.rfl

end DimensionalUnification.Geometry.Spacetime

#print axioms DimensionalUnification.FirstLaw.SmallChange.waste_rate
#print axioms DimensionalUnification.FirstLaw.absorbed_iff
#print axioms DimensionalUnification.FirstLaw.absorbed_iff_approached
#print axioms DimensionalUnification.Geometry.Spacetime.einstein_iff_absorbed
