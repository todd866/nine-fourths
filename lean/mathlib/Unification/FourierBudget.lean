import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Enstrophy and the cumulative size of a Fourier reconstruction

Conditional estimate on a finite time interval. A sum of vector modes
approximates the velocity at a point of maximum speed, with a bound on
its squared coefficient norms. The differential inequality on enstrophy
is an input. No choice of modes or self-similar profile is prescribed.
-/
namespace Unification.FourierBudget
open Real Set MeasureTheory Filter Topology
noncomputable section

variable {ι V : Type*} [NormedAddCommGroup V]

/-- For Fourier waves the vectors can be evaluated at a moving peak.
On the unit-volume torus the square sum is bounded by initial energy. -/
def Captures (S : Finset ι) (v : V) (E ε : ℝ) : Prop :=
  ∃ a : ι → V, ‖v - ∑ i ∈ S, a i‖ ≤ ε ∧ ∑ i ∈ S, ‖a i‖^2 ≤ E

theorem peak_bound {S : Finset ι} {v : V} {E ε : ℝ} (h : Captures S v E ε) :
    ‖v‖^2 ≤ 2 * ε^2 + 2 * E * (S.card : ℝ) := by
  obtain ⟨a,ha,he⟩ := h
  have hc : (∑ i ∈ S, ‖a i‖)^2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖a i‖^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖a i‖)
  have hs := hc.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg S.card))
  have ht : ‖v‖ ≤ ε + ∑ i ∈ S, ‖a i‖ := calc
    _ = ‖v - ∑ i ∈ S, a i + ∑ i ∈ S, a i‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ha (norm_sum_le _ _))
  have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (ε - ∑ i ∈ S, ‖a i‖)]

def count (S : ℝ → Finset ι) (t : ℝ) : ℝ := (S t).card
def cost (S : ℝ → Finset ι) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, count S s

/-- Z is the squared L² norm of the velocity gradient. The initial
energy cap E is the squared L² norm of the initial velocity. -/
structure Estimate (ν E ε T : ℝ) (S : ℝ → Finset ι) (v : ℝ → V) (Z D : ℝ → ℝ) : Prop where
  viscosity : 0 < ν
  energy : 0 < E
  nonneg : ∀ s ∈ Ico 0 T, 0 ≤ Z s
  continuous : ContinuousOn Z (Ico 0 T)
  continuousD : ContinuousOn D (Ico 0 T)
  derivative : ∀ s ∈ Ioo 0 T, HasDerivAt Z (D s) s
  growth : ∀ s ∈ Ico 0 T, ν * D s ≤ ‖v s‖^2 * Z s
  capture : ∀ s ∈ Ico 0 T, Captures (S s) (v s) E ε
  integrable : ∀ t ∈ Ico 0 T, IntervalIntegrable (count S) volume 0 t

variable {ν E ε T : ℝ} {S : ℝ → Finset ι} {v : ℝ → V} {Z D : ℝ → ℝ}

theorem logarithmic_growth (h : Estimate ν E ε T S v Z D) {s : ℝ} (hs : s ∈ Ico 0 T) :
    ν * (D s / (1 + Z s)) ≤ 2 * ε^2 + 2 * E * count S s := by
  have hz := h.nonneg s hs
  apply le_trans _ (peak_bound (h.capture s hs))
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1 + Z s)]
  exact (h.growth s hs).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))

theorem budget (h : Estimate ν E ε T S v Z D) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ν * log (1 + Z t) - ν * log (1 + Z 0) ≤ 2 * ε^2 * t + 2 * E * cost S t := by
  have ht0 := ht.1
  have sub : Icc 0 t ⊆ Ico 0 T := fun _ hs => ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < 1 + Z s := by
    linarith [h.nonneg s (sub hs)]
  let F := fun s => ν * log (1 + Z s)
  let G := fun s => ν * (D s / (1 + Z s))
  have hz := continuousOn_const (c := (1:ℝ)) |>.add (h.continuous.mono sub)
  have hc : ContinuousOn F (Icc 0 t) :=
    continuousOn_const.mul (hz.log (fun s hs => (hp s hs).ne'))
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt F (G s) s :=
    (((h.derivative s ⟨hs.1,hs.2.trans ht.2⟩).const_add 1).log
      (hp s (Ioo_subset_Icc_self hs)).ne').const_mul ν
  have hg : ContinuousOn G (Icc 0 t) :=
    continuousOn_const.mul ((h.continuousD.mono sub).div hz (fun s hs => (hp s hs).ne'))
  have gi : IntervalIntegrable G volume 0 t := hg.intervalIntegrable_of_Icc ht0
  have mi := (h.integrable t ht).const_mul (2*E)
  have ci : IntervalIntegrable (fun _ => 2*ε^2) volume 0 t := intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on ht0 gi (ci.add mi)
    (fun s hs => logarithmic_growth h (sub hs))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hc hd gi,
    intervalIntegral.integral_add ci mi,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at hi
  simpa only [F,cost,smul_eq_mul,sub_zero,mul_comm t] using hi

/-- If enstrophy tends to infinity at a finite endpoint, every such
locally integrable mode count must have divergent cumulative cost. -/
theorem divergent_cost (h : Estimate ν E ε T S v Z D) (ht : 0 < T)
    (hz : Tendsto Z (𝓝[<] T) atTop) :
    Tendsto (cost S) (𝓝[<] T) atTop := by
  apply tendsto_atTop.2
  intro B
  let M := (ν * log (1+Z 0) + 2*ε^2*T + 2*E*B) / ν
  filter_upwards [Ioo_mem_nhdsLT ht,hz.eventually (eventually_ge_atTop (exp M))] with t hT hm
  have hmem : t ∈ Ico 0 T := ⟨hT.1.le,hT.2⟩
  have hl : M ≤ log (1+Z t) := by
    rw [le_log_iff_exp_le (by linarith [h.nonneg t hmem] : 0 < 1+Z t)]
    change exp M ≤ Z t at hm
    linarith
  unfold M at hl
  rw [div_le_iff₀ h.viscosity] at hl
  have he := h.energy
  apply le_of_mul_le_mul_left _ (show 0 < 2 * E by positivity)
  linarith [budget h hmem,mul_le_mul_of_nonneg_left hT.2.le
    (by positivity : 0 ≤ 2*ε^2)]

end
end Unification.FourierBudget

#print axioms Unification.FourierBudget.peak_bound
#print axioms Unification.FourierBudget.logarithmic_growth
#print axioms Unification.FourierBudget.budget
#print axioms Unification.FourierBudget.divergent_cost
