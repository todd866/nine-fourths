import Unification.HilbertHydrodynamics.ShearWork
import Unification.HilbertHydrodynamics.ShearReciprocal

/-!
# Energy of the coupled fluid and oscillator

When the oscillator is driven by the same real pairing as the reaction
force, the two exchange terms cancel. The conclusions hold on a local
interval of the coupled Galerkin trajectory.
-/

noncomputable section
namespace HilbertSpine.ShearSector

open Unification.Triads Filter Set
open scoped Topology

def sensorEnergy (ω q p : ℝ) := (p^2 + ω^2 * q^2) / 2

def jointEnergy (T : Truncation) (ω : ℝ) (u : ModeField T) (q p : ℝ) :=
  flowEnergy T u + sensorEnergy ω q p

theorem sensor_power (ω γ force : ℝ) {q p : ℝ → ℝ} {t : ℝ}
    (hq : HasDerivAt q (p t) t)
    (hp : HasDerivAt p (force - ω^2 * q t - γ * p t) t) :
    HasDerivAt (fun s => sensorEnergy ω (q s) (p s))
      (force * p t - γ * (p t)^2) t := by
  unfold sensorEnergy
  convert ((hp.fun_pow 2).fun_add ((hq.fun_pow 2).const_mul (ω^2))).div_const 2 using 1
  norm_num
  ring

variable {T : Truncation} {ν g ω γ : ℝ} {e : ModeField T}
  {u : ℝ → ModeField T} {q p : ℝ → ℝ}

/-- All coupling power is internal. Only viscosity and oscillator damping
remain in the derivative of the joint energy. -/
theorem joint_power (h : Coupled T ν g ω γ e (work T e) u q p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => jointEnergy T ω (u s) (q s) (p s))
      (-ν * flowDiss T (u t) - γ * (p t)^2) t := by
  unfold Coupled at h
  filter_upwards [h] with t ht
  obtain ⟨hi, hr, hu, hq, hp⟩ := ht
  have hf := fluid_power T ν (g * p t) e hi hr hu
  have hs := sensor_power ω γ (g * work T e (u t)) hq hp
  unfold jointEnergy
  convert hf.fun_add hs using 1
  ring

/-- With both losses switched off, energy is constant on a whole
neighbourhood of the initial time. -/
theorem joint_conserved (h : Coupled T 0 g ω 0 e (work T e) u q p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), jointEnergy T ω (u t) (q t) (p t) =
      jointEnergy T ω (u 0) (q 0) (p 0) := by
  let E := fun s => jointEnergy T ω (u s) (q s) (p s)
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt E 0 t := by
    simpa only [E, neg_zero, zero_mul, sub_zero] using joint_power h
  obtain ⟨a, b, h0, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hd
  have he : ∀ t ∈ Ioo a b, HasDerivAt E 0 t := fun _ ht => hs ht
  filter_upwards [Ioo_mem_nhds h0.1 h0.2] with t ht
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hso => (he s hso).differentiableAt.differentiableWithinAt)
    (fun s hso => (he s hso).deriv) ht h0

/-- For nonnegative viscosity and damping, sufficiently early forward
measurements cannot exceed the initial joint energy. -/
theorem joint_nonincrease (h : Coupled T ν g ω γ e (work T e) u q p)
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), jointEnergy T ω (u t) (q t) (p t) ≤
      jointEnergy T ω (u 0) (q 0) (p 0) := by
  let E := fun s => jointEnergy T ω (u s) (q s) (p s)
  let rate := fun t => -ν * flowDiss T (u t) - γ * (p t)^2
  obtain ⟨a, b, h0, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (joint_power h)
  have he : ∀ t ∈ Ioo a b, HasDerivAt E (rate t) t := fun _ ht => hs ht
  have ha : AntitoneOn E (Ioo a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := rate) (convex_Ioo a b)
      (fun s ho => (he s ho).continuousAt.continuousWithinAt)
      (fun s ho => (he s (interior_subset ho)).hasDerivWithinAt) ?_
    intro s _
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν)
      (flowDiss_nonneg T (u s))).trans (mul_nonneg hγ (sq_nonneg (p s))))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h0.1 h0.2),
    self_mem_nhdsWithin] with t ht ht0
  exact ha h0 ht (le_of_lt ht0)

end HilbertSpine.ShearSector

#print axioms HilbertSpine.ShearSector.sensor_power
#print axioms HilbertSpine.ShearSector.joint_power
#print axioms HilbertSpine.ShearSector.joint_conserved
#print axioms HilbertSpine.ShearSector.joint_nonincrease
