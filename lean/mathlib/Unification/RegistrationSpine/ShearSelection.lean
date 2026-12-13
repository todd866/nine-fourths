import Unification.RegistrationSpine.ReversibleShear

/-!
# A bounded interaction under reversible probe mixing forces silence

The second difference of a pair interaction measures exactly the
interaction of two pulses coupled to the same missing direction.
The argument needs no equilibrium, integration, continuity or dimension
bound. Doubling is used only to recover the raw scalar from the interaction.
-/
namespace Unification.RegistrationSpine.ShearSelection
open DetectorSelection ReversibleShear
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {F : (E → ℝ) → ℝ}

omit [AddCommGroup E] [Module ℂ E] in
theorem multiples (h : PairLaw F) (r s : E → ℝ) (n : ℕ) :
    cross F (n • r) s = n * cross F r s := by
  induction n with
  | zero =>
    have z := DetectorSelection.split h 0 0 s
    rw [add_zero] at z
    rw [zero_smul,Nat.cast_zero,zero_mul]
    linarith
  | succ n ih =>
    rw [succ_nsmul,DetectorSelection.split h,ih,Nat.cast_succ]
    ring

/-- Second difference about the original setting. Only one pulse
is varied. When q misses v, this is also a joint substitution. -/
theorem drift (h : PairLaw F) {v : E} {u : Pulse E} (hu : u v = 1)
    (p q : Pulse E) (n : ℕ) :
    score F (pull v p n u) q + score F (pull v p (-(n:ℂ)) u) q - 2*score F u q =
      2*(n:ℝ)^2*score F p q := by
  unfold score
  rw [← DetectorSelection.split h,symmetric hu,DetectorSelection.split h,
    multiples h,DetectorSelection.split h,DetectorSelection.split h,Nat.cast_pow]
  ring

/-- If neither signed replacement shifts the score by more than ε,
the original hidden interaction is at most ε/n² in absolute value. -/
theorem finite_bound (h : PairLaw F) {v : E} {u : Pulse E} (hu : u v = 1)
    {p q : Pulse E} {n : ℕ} {ε : ℝ}
    (a : |score F (pull v p n u) q - score F u q| ≤ ε)
    (b : |score F (pull v p (-(n:ℂ)) u) q - score F u q| ≤ ε) :
    (n:ℝ)^2 * |score F p q| ≤ ε := by
  have e := drift h hu p q n
  rw [abs_le] at a b
  rw [← abs_of_nonneg (sq_nonneg (n:ℝ)),← abs_mul,abs_le]
  constructor <;> linarith

theorem shared_zero (h : PairLaw F) (st : Bounded F)
    {v : E} (nv : v ≠ 0) {p q : Pulse E} (pv : p v = 0) (qv : q v = 0) :
    score F p q = 0 := by
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_eq_one ℂ nv
  obtain ⟨M,m⟩ := st v p pv u q
  have bound (t : ℤ) :
      |score F (pull v p t u) q - score F u q| ≤ M + |score F u q| := by
    have b := m t
    rw [fixed qv] at b
    exact (abs_sub _ _).trans (add_le_add_left b _)
  by_contra ne
  have pos := abs_pos.mpr ne
  obtain ⟨n,big⟩ := exists_nat_gt (max 1 ((M + |score F u q|) / |score F p q|))
  have one := lt_of_le_of_lt (le_max_left _ _) big
  have large := (div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) big)
  have a := bound n
  have b := bound (-(n:ℤ))
  rw [Int.cast_natCast] at a
  rw [Int.cast_neg,Int.cast_natCast] at b
  have c := finite_bound h hu a b
  exact large.not_ge ((mul_le_mul_of_nonneg_right (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2)
    pos.le).trans c)

def Quiet (F : (E → ℝ) → ℝ) : Prop :=
  ∀ {v : E}, v ≠ 0 → ∀ {p q : Pulse E}, p v = 0 → q v = 0 → score F p q = 0

theorem blind_cross (h : PairLaw F) (st : Quiet F) {v : E} (nv : v ≠ 0)
    {r s : E → ℝ} (a : Built r) (b : Built s) (rv : r v = 0) (sv : s v = 0) :
    cross F r s = 0 := by
  have nn {x : E → ℝ} (hx : Built x) : 0 ≤ x v := by
    induction hx with
    | one p => exact Complex.normSq_nonneg _
    | add _ _ a b => exact add_nonneg a b
  have decompose {x y : E → ℝ} (xg : Built x) (yg : Built y) (z : (x+y) v = 0) :
      x v = 0 ∧ y v = 0 := by
    have xp := nn xg
    have yp := nn yg
    simp only [Pi.add_apply] at z
    constructor <;> linarith
  have left {x : E → ℝ} (hx : Built x) (xv : x v = 0)
      (p : Pulse E) (pv : p v = 0) : cross F x (intensity p) = 0 := by
    induction hx with
    | one q => exact st nv (Complex.normSq_eq_zero.mp xv) pv
    | add hx hy i j =>
      obtain ⟨l,k⟩ := decompose hx hy xv
      rw [DetectorSelection.split h,i l,j k,add_zero]
  induction b with
  | one p => exact left a rv p (Complex.normSq_eq_zero.mp sv)
  | @add x y hx hy i j =>
    obtain ⟨l,k⟩ := decompose hx hy sv
    rw [swap,DetectorSelection.split h,swap F x,swap F y,i l,j k,add_zero]

theorem of_quiet (mixing : HasShear E) (h : PairLaw F)
    (dbl : ∀ r, F (r+r) = 4 * F r) (st : Quiet F)
    (live : ∃ r, Built r ∧ F r ≠ 0) : Admissible F := by
  refine ⟨missed mixing,?_,h,live⟩
  rintro r hr ⟨v,nv,rv⟩
  have e := blind_cross h st nv hr hr rv rv
  rw [cross,dbl] at e
  linarith

/-- A nontrivial mix, a live record and bounded interaction suffice.
The doubling and pair laws are supplied by the phase array. -/
theorem admissible (mixing : HasShear E) (h : PairLaw F)
    (dbl : ∀ r, F (r+r) = 4 * F r) (st : Bounded F)
    (live : ∃ r, Built r ∧ F r ≠ 0) : Admissible F :=
  of_quiet mixing h dbl (by intro v nv p q pv qv; exact shared_zero h st nv pv qv) live

end
end Unification.RegistrationSpine.ShearSelection
#print axioms Unification.RegistrationSpine.ShearSelection.multiples
#print axioms Unification.RegistrationSpine.ShearSelection.drift
#print axioms Unification.RegistrationSpine.ShearSelection.finite_bound
#print axioms Unification.RegistrationSpine.ShearSelection.shared_zero
#print axioms Unification.RegistrationSpine.ShearSelection.blind_cross
#print axioms Unification.RegistrationSpine.ShearSelection.of_quiet
#print axioms Unification.RegistrationSpine.ShearSelection.admissible
