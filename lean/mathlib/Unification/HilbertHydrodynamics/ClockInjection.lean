import Unification.HilbertHydrodynamics.OrbitSector
import Unification.HilbertHydrodynamics.ShearBilateral

/-!
# A real quadrature of the arithmetic orbit on the bilateral shear band

The preparation reads a complex ray, retains one real component and
places site n at vertical wavenumber 2n. The opposite quadrature is
accounted for separately. This is a choice of initial conditions.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification.PrimeOrbitStates

def channelData (F : ℂ →L[ℝ] ℝ) (x : State) (j : ℤ) : ℝ :=
  if 0 ≤ j then F (x j.toNat) else 0

theorem channel_sum (F : ℂ →L[ℝ] ℝ) (x : State) {a : ℝ} :
    HasSum (fun j => ‖channelData F x j‖ ^ 2) a ↔
      HasSum (fun n => ‖F (x n)‖ ^ 2) a := by
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := by
    intro i j h
    change (i : ℤ) = j at h
    exact_mod_cast h
  have he : ∀ j : ℤ, j ∉ Set.range (fun n : ℕ => (n : ℤ)) →
      ‖channelData F x j‖ ^ 2 = 0 := by
    intro j hj
    have h : ¬ 0 ≤ j := fun hp => hj ⟨j.toNat, Int.toNat_of_nonneg hp⟩
    simp [channelData, h]
  simpa only [Function.comp_def, channelData, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
    using (hi.hasSum_iff (a := a) he).symm

theorem channel_summable (F : ℂ →L[ℝ] ℝ) (x : State) :
    Summable (fun n => ‖F (x n)‖ ^ 2) := by
  have hs : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x
  refine (hs.summable.mul_left (‖F‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) ?_
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm (x n)) 2

def channelState (F : ℂ →L[ℝ] ℝ) (x : State) : Band :=
  ⟨channelData F x, by
    apply memℓp_gen
    simpa using ((channel_sum F x).mpr (channel_summable F x).hasSum).summable⟩

theorem channel_energy (F : ℂ →L[ℝ] ℝ) (x : State) :
    HasSum (fun n => ‖F (x n)‖ ^ 2) (‖channelState F x‖ ^ 2) := by
  apply (channel_sum F x).mp
  change HasSum (fun j => ‖channelState F x j‖ ^ 2) _
  simpa using lp.hasSum_norm (p := 2) (by norm_num) (channelState F x)

theorem channel_bound (F : ℂ →L[ℝ] ℝ) (x : State) :
    ‖channelState F x‖ ≤ ‖F‖ * ‖x‖ := by
  have hx : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖F‖ * ‖x‖)).mp
  rw [mul_pow]
  refine hasSum_le ?_ (channel_energy F x) (hx.mul_left (‖F‖ ^ 2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (F.le_opNorm (x n)) 2

def channel (F : ℂ →L[ℝ] ℝ) : State →L[ℝ] Band :=
  LinearMap.mkContinuous
    ({ toFun := channelState F
       map_add' := by
         intro x y
         apply lp.ext
         funext j
         change channelData F (x + y) j = channelData F x j + channelData F y j
         simp [channelData, ite_add_ite]
       map_smul' := by
         intro c x
         apply lp.ext
         funext j
         change channelData F (c • x) j = c • channelData F x j
         unfold channelData
         split
         · exact map_smul F c (x j.toNat)
         · exact (smul_zero c).symm } : State →ₗ[ℝ] Band)
    ‖F‖ (channel_bound F)

theorem channel_at (F : ℂ →L[ℝ] ℝ) (x : State) (n : ℕ) :
    channel F x n = F (x n) := by
  change channelData F x n = _
  simp [channelData]

theorem channel_negative (F : ℂ →L[ℝ] ℝ) (x : State) {j : ℤ} (hj : j < 0) :
    channel F x j = 0 := by
  change channelData F x j = _
  simp [channelData, hj.not_ge]

def sineChannel : State →L[ℝ] Band := channel (-Complex.imCLM)
def cosineChannel : State →L[ℝ] Band := channel Complex.reCLM

theorem split_energy (x : State) :
    ‖sineChannel x‖ ^ 2 + ‖cosineChannel x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hx : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) x
  have h := (channel_energy (-Complex.imCLM) x).add (channel_energy Complex.reCLM x)
  refine h.unique ?_
  have he (n : ℕ) : ‖(-Complex.imCLM) (x n)‖ ^ 2 + ‖Complex.reCLM (x n)‖ ^ 2 = ‖x n‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two, add_comm]
  simp_rw [he]
  exact hx

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.channel_sum
#print axioms HilbertSpine.ShearSector.channel_summable
#print axioms HilbertSpine.ShearSector.channel_energy
#print axioms HilbertSpine.ShearSector.channel_bound
#print axioms HilbertSpine.ShearSector.channel_at
#print axioms HilbertSpine.ShearSector.channel_negative
#print axioms HilbertSpine.ShearSector.split_energy
