import Unification.RegistrationSpine.PhaseBalance

/-!
# Branch parity alone cannot select the number of channels

One reference with as many opposite leaves as desired passes the
odd-path test. The small-loop calculation produces one positive
coefficient and one negative coefficient per leaf.
-/
namespace Unification.RegistrationSpine.BranchFreedom
open Real Filter PhaseBalance
open scoped Topology
noncomputable section

variable {ι : Type*}

def phases : Option ι → ℝ
  | none => -(π/2)
  | some _ => π/2

theorem direct (i : ι) : Chain phases 1 none (some i) := by
  refine ⟨none,rfl,?_⟩
  unfold RelationOnly.pair RelationOnly.weight
  simp only [phases,show π/2 - -(π/2) = π by ring,cos_pi]
  norm_num

variable [Fintype ι]

/-- Exactly the per-channel finite formula of SmallSignal.finite. -/
def loop (x : Option ι → ℝ) (h : ℝ) : ℝ :=
  ∑ i, h * x i * (cos (phases i + h * x i) - cos (phases i))

theorem any_width (x : Option ι → ℝ) :
    Tendsto (fun h => loop x h / h^2) (𝓝[≠] 0)
      (𝓝 (x none ^2 - ∑ i : ι, x (some i)^2)) := by
  have split (f : Option ι → ℝ) (b : ℝ) : (∑ i, f i) / b = ∑ i, f i / b := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
  have target : x none ^2 - ∑ i : ι, x (some i)^2 =
      ∑ i : Option ι, x i * (-sin (phases i) * x i) := by
    rw [Fintype.sum_option]
    simp [phases,sq,sub_eq_add_neg,Finset.sum_neg_distrib]
  rw [target]
  simp only [loop,split]
  exact tendsto_finsetSum _ fun i _ => SmallSignal.one_limit (phases i) (x i) (x i)

end
end Unification.RegistrationSpine.BranchFreedom
#print axioms Unification.RegistrationSpine.BranchFreedom.direct
#print axioms Unification.RegistrationSpine.BranchFreedom.any_width
