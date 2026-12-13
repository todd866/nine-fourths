import Unification.RegistrationSpine.RecordTests

/-!
# Recovering an interval response from composition of records

The input is a continuous scalar reading of signed differences of records.
Its joint excess on combining two inputs adds under subdivision of either
input. No metric, tensor, horizon or spacetime region is a hypothesis.
-/
namespace Unification.RegistrationSpine.Composition
open RecordCone RecordTests Jacobson Matrix
noncomputable section

/-- A rule for merging records. This is an additional physical hypothesis
on a response, including on differences and repeated inputs. -/
def Pairwise (F : V → ℝ) : Prop :=
  ∀ x y z : V, F (x+y+z) + F x + F y + F z = F (x+y) + F (x+z) + F (y+z)

def interaction (F : V → ℝ) (x y : V) := (F (x+y) - F x - F y)/2
def remainder (F : V → ℝ) (x : V) := F x - interaction F x x
def table (F : V → ℝ) : Form := Matrix.of fun i j => interaction F (basisVec i) (basisVec j)

variable {F : V → ℝ}

theorem swap (F : V → ℝ) (x y : V) : interaction F x y = interaction F y x := by
  unfold interaction
  rw [add_comm y x]
  ring

theorem subdivide (h : Pairwise F) (x y z : V) :
    interaction F (x+y) z = interaction F x z + interaction F y z := by
  unfold interaction
  linarith [h x y z]

theorem remainder_add (h : Pairwise F) (x y : V) :
    remainder F (x+y) = remainder F x + remainder F y := by
  unfold remainder
  rw [subdivide h,swap F x (x+y),swap F y (x+y),subdivide h,subdivide h,swap F y x]
  unfold interaction
  ring

/-- Expand a continuous additive response by the four observable channels. -/
theorem channels {f : V → ℝ} (c : Continuous f) (h : ∀ x y, f (x+y) = f x + f y) (x : V) :
    f x = ∑ i, x i * f (basisVec i) := by
  let L : V →L[ℝ] ℝ := (AddMonoidHom.mk' f h).toRealLinearMap c
  have e : ∑ i : Fin 4, x i • basisVec i = x := by
    simpa [basisVec,← Pi.single_smul] using (Finset.univ_sum_single x)
  calc
    f x = L (∑ i : Fin 4, x i • basisVec i) := by rw [e]; rfl
    _ = ∑ i, x i * f (basisVec i) := by rw [map_sum]; simp only [map_smul]; rfl

theorem table_symm (F : V → ℝ) : (table F).IsSymm :=
  Matrix.IsSymm.ext (fun i j => swap F (basisVec j) (basisVec i))

theorem expansion (c : Continuous F) (h : Pairwise F) (x y : V) :
    interaction F x y = x ⬝ᵥ (table F *ᵥ y) := by
  have left : ∀ a b, interaction F a b = ∑ i, a i * interaction F (basisVec i) b := by
    intro a b
    exact channels (f := fun z => interaction F z b)
      (by unfold interaction; fun_prop) (fun p q => subdivide h p q b) a
  rw [left]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [swap F _ y,left]
  change _ = ∑ j, interaction F (basisVec i) (basisVec j) * y j
  exact Finset.sum_congr rfl fun j _ => by rw [swap F (basisVec j),mul_comm]

/-- Four repeat measurements eliminate a possible linear contribution.
Each repeated input is the sum of two identical single-pulse records. -/
def Repeats (F : V → ℝ) : Prop :=
  (∀ i : Fin 4, i ≠ 0 → F (axis i 1 + axis i 1) = 0) ∧
  F (axis 1 (-1) + axis 1 (-1)) = 0

theorem repeat_cancels {x : V} (a : F x = 0) (b : F (x+x) = 0) :
    remainder F x = 0 := by
  unfold remainder interaction
  rw [a,b]
  norm_num

theorem no_linear (c : Continuous F) (h : Pairwise F) {t : ℝ}
    (p : Nine t (fun x => F x = 0)) (r : Repeats F) (k : V) : remainder F k = 0 := by
  have plus : ∀ i : Fin 4, i ≠ 0 → remainder F (basisVec 0) + remainder F (basisVec i) = 0 := by
    intro i hi
    have e := repeat_cancels (p.1 i hi).1 (r.1 i hi)
    simpa only [axis,one_smul,remainder_add h] using e
  have minus := repeat_cancels (p.1 1 (by decide)).2 r.2
  have zero : remainder F 0 = 0 := by
    have e := remainder_add h 0 0
    rw [add_zero] at e
    linarith
  have cancel := remainder_add h (basisVec 1) (-basisVec 1)
  rw [add_neg_cancel,zero] at cancel
  simp only [axis,one_smul,neg_one_smul,remainder_add h] at minus
  have base : remainder F (basisVec 0) = 0 := by
    linarith [plus 1 (by decide)]
  have cont : Continuous (remainder F) := by unfold remainder interaction; fun_prop
  rw [channels cont (remainder_add h)]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = 0
  · rw [hi,base,mul_zero]
  · have e := plus i hi
    rw [base,zero_add] at e
    rw [e,mul_zero]

/-- Thirteen tests leave only a multiple of the operational interval.
The balanced reading is not among the tests. -/
theorem from_composition (c : Continuous F) (h : Pairwise F) {t : ℝ}
    (ht : Resolves t) (p : Nine t (fun x => F x = 0)) (r : Repeats F)
    {k : V} {lo hi : ℝ} (b : Brackets k lo hi) :
    F k = F (balanced 1) * (lo * hi) := by
  have eq : ∀ x, F x = quad (table F) x := by
    intro x
    exact (sub_eq_zero.mp (no_linear c h p r x)).trans (expansion c h x x)
  have z : Nine t (fun x => quad (table F) x = 0) :=
    transfer p (fun x e => (eq x).symm.trans e)
  rw [eq k,eq (balanced 1)]
  exact interval_response (table_symm F) ht z b

/-- A doubled pulse is itself attainable by a single preparation. -/
theorem doubled {u v : Orientation.Axis} (rank : 0 < Orientation.det (Orientation.crossRead u v))
    (x : V) (h : Captured u v x) : Captured u v (x+x) := by
  rw [captured_iff u v rank] at h ⊢
  have e : gap (x+x) = 4*gap x := by simp only [gap,Pi.add_apply]; ring
  exact ⟨add_nonneg h.1 h.1,e.trans (by rw [h.2,mul_zero])⟩

/-- Equilibrium on all unsigned preparations is equivalent to thirteen
specified checks, for a continuous response with pairwise composition. -/
theorem thirteen_iff (u v : Orientation.Axis) (rank : 0 < Orientation.det (Orientation.crossRead u v))
    (c : Continuous F) (h : Pairwise F) :
    (Nine (tilt u v) (fun x => F x = 0) ∧ Repeats F) ↔
      ∀ k, Captured u v k → F k = 0 := by
  constructor
  · rintro ⟨p,r⟩ k hk
    obtain ⟨hi,b⟩ := (bracket_boundary u v rank k).mp hk
    rw [from_composition c h (tilt_resolves u v rank) p r b,zero_mul,mul_zero]
  · intro every
    have cap := nine_captured u v rank (tilt u v)
    exact ⟨transfer cap every,
      (fun i hi => every _ (doubled rank _ (cap.1 i hi).1)),
      every _ (doubled rank _ (cap.1 1 (by decide)).2)⟩

/-- Calibrate the sign by a positive joint response to the unit balanced
pair. The intensity order and the sign of the response then recover
addability. The response alone cannot distinguish opposite directions. -/
theorem order_from_response (c : Continuous F) (h : Pairwise F) {t : ℝ}
    (ht : Resolves t) (p : Nine t (fun x => F x = 0)) (r : Repeats F)
    (pos : 0 < F (balanced 1)) (x y : V) :
    Before x y ↔ x 0 ≤ y 0 ∧ 0 ≤ F (y-x) := by
  unfold Before
  rw [generated_iff,Pi.sub_apply,sub_nonneg,
      from_composition c h ht p r (bracket_values (y-x)),
      (bracket_interval (bracket_values (y-x))).2]
  exact and_congr_right fun _ =>
    ⟨mul_nonneg pos.le,fun e => nonneg_of_mul_nonneg_right e pos⟩

/-- The hypotheses are compatible with nonzero response. -/
theorem interval_example (u v : Orientation.Axis) (rank : 0 < Orientation.det (Orientation.crossRead u v)) :
    Continuous gap ∧ Pairwise gap ∧ (∀ k, Captured u v k → gap k = 0) ∧
      gap (balanced 1) = 1 := by
  refine ⟨by unfold gap; fun_prop,?_,fun k hk => ((captured_iff u v rank k).mp hk).2,?_⟩
  · intro x y z
    simp only [gap,Pi.add_apply]
    ring
  · norm_num [gap,balanced]

/-- If the third-order restriction is dropped, even all single-pulse
measurements plus balanced calibration do not identify the interval. -/
theorem cubic_counterexample (u v : Orientation.Axis)
    (rank : 0 < Orientation.det (Orientation.crossRead u v)) :
    ∃ G : V → ℝ, Continuous G ∧ (∀ k, Captured u v k → G k = 0) ∧
      G (balanced 1) = 1 ∧ G (balanced 2) = 8 ∧ ¬ Pairwise G := by
  refine ⟨fun k => k 0 * gap k,by unfold gap; fun_prop,?_,?_,?_,?_⟩
  · intro k hk
    simp [((captured_iff u v rank k).mp hk).2]
  · norm_num [gap,balanced]
  · norm_num [gap,balanced]
  · intro h
    have e := h (balanced 1) (balanced 1) (balanced 1)
    norm_num [gap,balanced] at e

end
end Unification.RegistrationSpine.Composition
#print axioms Unification.RegistrationSpine.Composition.swap
#print axioms Unification.RegistrationSpine.Composition.subdivide
#print axioms Unification.RegistrationSpine.Composition.remainder_add
#print axioms Unification.RegistrationSpine.Composition.channels
#print axioms Unification.RegistrationSpine.Composition.table_symm
#print axioms Unification.RegistrationSpine.Composition.expansion
#print axioms Unification.RegistrationSpine.Composition.repeat_cancels
#print axioms Unification.RegistrationSpine.Composition.no_linear
#print axioms Unification.RegistrationSpine.Composition.from_composition
#print axioms Unification.RegistrationSpine.Composition.doubled
#print axioms Unification.RegistrationSpine.Composition.thirteen_iff
#print axioms Unification.RegistrationSpine.Composition.order_from_response
#print axioms Unification.RegistrationSpine.Composition.interval_example
#print axioms Unification.RegistrationSpine.Composition.cubic_counterexample
