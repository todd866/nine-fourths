import Unification.HilbertHydrodynamics.HarmonicPair

/-!
# Local consistency of the rescaled gate

The same estimates hold for both signs. The reference pair (A,B) lets a
second layer start at a different state and still use the original slope.
-/

noncomputable section
namespace HilbertSpine.Harmonic

def Bond (h a b l u : ℝ) : Prop := gate (h*a, h*b) = (h*l, h*u)

theorem bond_algebra {h a b l u : ℝ} (hh : 0 < h) (hg : Bond h a b l u) :
    l * (size (h*a) (h*b) + h*b) = a ∧ u - b = h * a * l := by
  have L : lower (h*a) (h*b) = h*l := congrArg Prod.fst hg
  have U : upper (h*a) (h*b) = h*u := congrArg Prod.snd hg
  constructor
  · apply mul_left_cancel₀ hh.ne'
    rw [← mul_assoc, ← L, lower_mul]
  · have hu : upper (h*a) (h*b) = h*b + (h*a) * lower (h*a) (h*b) := by
      rw [upper, lower, sq, mul_div_assoc]
    rw [U, L] at hu
    apply mul_left_cancel₀ hh.ne'
    linear_combination hu

theorem bond_balance {h a b l u : ℝ} (hh : 0 < h) (hg : Bond h a b l u) :
    l ^ 2 + u ^ 2 = a ^ 2 + b ^ 2 := by
  have L : lower (h*a) (h*b) = h*l := congrArg Prod.fst hg
  have U : upper (h*a) (h*b) = h*u := congrArg Prod.snd hg
  have e := balance (h*a) (h*b)
  rw [L, U] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
  linear_combination e

theorem bond_radius {h R a b : ℝ} (hh : 0 < h) (hr : 0 ≤ R)
    (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |size (h*a) (h*b) - 1| ≤ 2 * h^2 * R^2 ∧
    |size (h*a) (h*b) - 1| ≤ 2 * h * R := by
  let r := size (h*a) (h*b)
  have h1 : 1 ≤ r := by
    have : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith only [this, show r^2 = _ from size_sq (h*a) (h*b),
      sq_nonneg (h*a), sq_nonneg (h*b)]
  have h2 : r ^ 2 ≤ 1 + 2 * h^2 * R^2 := by
    have A : a^2 ≤ R^2 := sq_le_sq.mpr (ha.trans (le_abs_self _))
    have B : b^2 ≤ R^2 := sq_le_sq.mpr (hb.trans (le_abs_self _))
    rw [show r^2 = _ from size_sq (h*a) (h*b), mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_left A (sq_nonneg h),
      mul_le_mul_of_nonneg_left B (sq_nonneg h)]
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  constructor
  · nlinarith only [h1, h2]
  · have hp := mul_nonneg hh.le hr
    nlinarith only [h1, h2, hp, sq_nonneg (h*R)]

theorem bond_increment {h R a b l u : ℝ} (hh : 0 < h) (hr : 0 ≤ R)
    (hg : Bond h a b l u) (ha : |a| ≤ R) (hb : |b| ≤ R) (hl : |l| ≤ R) :
    |l-a| ≤ 3*h*R^2 ∧ |u-b| ≤ 3*h*R^2 := by
  have h1 := (bond_algebra hh hg).1
  have hs := (bond_radius hh hr ha hb).2
  constructor
  · rw [show l - a = -(l * ((size (h*a) (h*b) - 1) + h*b)) by linear_combination h1,
      abs_neg, abs_mul]
    have e : |h*b| ≤ h*R := by rw [abs_mul, abs_of_pos hh]; gcongr
    exact (mul_le_mul hl ((abs_add_le _ _).trans (add_le_add hs e)) (abs_nonneg _) hr).trans
      (le_of_eq (by ring))
  · rw [(bond_algebra hh hg).2, abs_mul, abs_mul, abs_of_pos hh]
    calc
      _ ≤ h * R * R := by gcongr
      _ ≤ _ := by nlinarith only [mul_nonneg hh.le (sq_nonneg R)]

theorem compare_product {a b A B D R : ℝ} (ha : |a-A| ≤ D) (hb : |b-B| ≤ D)
    (hb' : |b| ≤ R) (hA : |A| ≤ R) : |a*b - A*B| ≤ 2 * R * D := by
  have hd := (abs_nonneg _).trans ha
  have hr := (abs_nonneg _).trans hb'
  rw [show a*b - A*B = (a-A)*b + A*(b-B) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc
    _ ≤ D*R + R*D := by gcongr
    _ = _ := by ring

theorem bond_error {h R a b l u A B D : ℝ} (hh : 0 < h) (hr : 0 ≤ R)
    (hg : Bond h a b l u) (ha : |a| ≤ R) (hb : |b| ≤ R) (hl : |l| ≤ R)
    (hA : |A| ≤ R) (da : |a-A| ≤ D) (db : |b-B| ≤ D) :
    |l-a+h*A*B| ≤ 8*h^2*R^3 + 2*h*R*D ∧
    |u-b-h*A^2| ≤ 8*h^2*R^3 + 2*h*R*D := by
  have hstep : 0 ≤ 3*h*R^2 := by positivity
  have dl : |l-A| ≤ 3*h*R^2 + D :=
    (abs_sub_le l a A).trans (add_le_add (bond_increment hh hr hg ha hb hl).1 da)
  have c := compare_product dl (db.trans (le_add_of_nonneg_left hstep)) hb hA
  have d := compare_product dl (da.trans (le_add_of_nonneg_left hstep)) ha hA
  have hs := (bond_radius hh hr ha hb).1
  constructor
  · have eq : l-a+h*A*B = -(l*(size (h*a) (h*b)-1) + h*(l*b-A*B)) := by
      linear_combination (bond_algebra hh hg).1
    rw [eq, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hh]
    calc
      _ ≤ R * (2*h^2*R^2) + h*(2 * R * (3*h*R^2+D)) := by gcongr
      _ = _ := by ring
  · rw [(bond_algebra hh hg).2, show h*a*l-h*A^2 = h*(l*a-A*A) by ring,
      abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left d hh.le).trans
      (by nlinarith only [mul_nonneg (sq_nonneg h) (pow_nonneg hr 3)])

end HilbertSpine.Harmonic

#print axioms HilbertSpine.Harmonic.bond_algebra
#print axioms HilbertSpine.Harmonic.bond_balance
#print axioms HilbertSpine.Harmonic.bond_radius
#print axioms HilbertSpine.Harmonic.bond_increment
#print axioms HilbertSpine.Harmonic.compare_product
#print axioms HilbertSpine.Harmonic.bond_error
