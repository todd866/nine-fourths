import Unification.CellBio.Fungi.YieldCurve

/-!
# What changing partners can explain

All founders enter pairs with equal weight. A mixed pair contributes
the average of its two members' outputs. Pairing may depend on the
population composition. Only the three composition-specific outputs
are held fixed across populations.
-/

noncomputable section
namespace CellBio.Fungi.GroupYield

/-- The fraction v in mixed pairs can be arbitrary. The remaining
weights are determined by conservation of founders. -/
def paired (a h d x v : ℝ) := (1-x-v/2)*a + v*h + (x-v/2)*d

theorem conserved (a h d u v w : ℝ) (hw : u+v+w = 1) :
    u*a + v*h + w*d = paired a h d (w+v/2) v := by
  unfold paired
  rw [show u = 1-v-w by linarith]
  ring

theorem independent (a b c d x : ℝ) :
    paired a ((b+c)/2) d x (2*x*(1-x)) = PairOutput.total a b c d x := by
  unfold paired PairOutput.total
  ring

theorem gap (a h d x v : ℝ) :
    paired a h d x v - ((1-x)*a+x*d) = v*(h-(a+d)/2) := by
  unfold paired
  ring

/-- Even arbitrary changes of partner frequencies cannot put the two
mixtures strictly on opposite sides of the pure-population chord. -/
theorem same_side (a h d x y : ℝ) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ (paired a h d x v - ((1-x)*a+x*d)) *
        (paired a h d y w - ((1-y)*a+y*d)) := by
  rw [gap, gap, mul_mul_mul_comm]
  exact mul_nonneg (mul_nonneg hv hw) (mul_self_nonneg _)

/-- Output per founder under three independent draws. The four entries
are means conditional on seeing zero, one, two or three focal founders. -/
def triple (a b c d x : ℝ) :=
  (1-x)^3*a + 3*x*(1-x)^2*b + 3*x^2*(1-x)*c + x^3*d

theorem triple_gap (a b c d x : ℝ) :
    triple a b c d x - ((1-x)*a+x*d) =
      x*(1-x)*((1-x)*(3*b-2*a-d)+x*(3*c-a-2*d)) := by
  unfold triple
  ring

/-- The same curve also arises from independent pairs with a mixed
output that depends linearly on the surrounding composition. Biological
use requires checking that this output stays nonnegative. -/
theorem contextual_pair (a b c d x : ℝ) :
    triple a b c d x =
      paired a ((1-x)*((3*b-a)/2)+x*((3*c-d)/2)) d x (2*x*(1-x)) := by
  unfold triple paired
  ring

#print axioms conserved
#print axioms independent
#print axioms gap
#print axioms same_side
#print axioms triple_gap
#print axioms contextual_pair
end CellBio.Fungi.GroupYield
