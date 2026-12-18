import Unification.Hinge
import Unification.PhysicsSpine
import Unification.Spine.PhaseMoments

/-!
# Oscillator readout and resolution

These conditional results compare different readout models under a shared
horizon budget. The physical calibrations remain explicit. Import this file
to test the models independently of the spacetime capstone.
-/

namespace Unification.Spine

open Filter Topology Set
open scoped ComplexOrder

/-- Necessary coupling power if the flow's full resolution fits the
    Schwarzschild heat budget. Only the resolution clause of H1 is needed.
    Calibrating the bright gap to the whole mass is a separate assumption.
    This uses the Kolmogorov cell count, independently of product scaling. -/
theorem oscillator_resolution {ι Cell : Type*} {flow : Hinge.Flow Cell}
    {g b : ι → ℝ} {S p E a M : ℝ}
    (resolves : flow.scaling.recordCells ≤ (flow.record.card : ℝ))
    (power : HasSum (fun i => g i ^ 2) S)
    (mode : OscillatorMass.Mode g p (-p) E a b) (ha : a ≠ 0)
    (hM : 0 < M) (calibration : M^2 = E^2 - p^2)
    (reg : Registration.Registrar Cell) (temp : reg.kT = 1 / (8 * Real.pi * M))
    (budget : reg.recordHeat flow.record ≤ M / 2) :
    flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ 4 * Real.pi * S / Real.log 2 :=
  (Hinge.record_card_ge_re_nine_fourths flow.scaling.toKolmogorovScaling flow.record resolves).trans
    (PhysicsSpine.oscillator_budget power mode ha hM calibration reg flow.record temp budget)

/-- With the above physical calibration, a network with unequal
    endpoint gains must supply enough imbalance to resolve the flow.
    There is no premise here identifying a signed spatial momentum. -/
theorem network_resolution {V Cell : Type*} [Fintype V] [DecidableEq V]
    {flow : Hinge.Flow Cell} {N : ResistanceWhole.ElectricNetwork V}
    {u v E : ℝ} {f : V → ℝ} {z : V → V → ℝ}
    (resolves : flow.scaling.recordCells ≤ (flow.record.card : ℝ))
    (net : OscillatorMass.NetworkMode N u v E f z) (huv : 0 ≤ u*v) (hne : u ≠ v)
    (reg : Registration.Registrar Cell) (temp : reg.kT = 1 / (8 * Real.pi * |u-v|))
    (budget : reg.recordHeat flow.record ≤ |u-v| / 2) :
    flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ 4 * Real.pi * (u-v)^2 / Real.log 2 := by
  obtain ⟨a,b,h,ha⟩ := net.toBright huv hne
  have power : HasSum (fun _ : Unit => (u-v)^2) ((u-v)^2) := by simp
  apply oscillator_resolution (flow := flow) resolves power h ha
    (abs_pos.mpr (sub_ne_zero.mpr hne)) _ reg temp budget
  rw [sq_abs]
  linarith only [h.product ha power]

/-- A common roughness coefficient fixes the scale. If the resulting
    half-gap is used as the whole Schwarzschild mass, the existing
    resolution bound gives this lower bound on distinguishability.
    The temperature, heat and resolution conditions remain inputs. -/
theorem tree_resolution {V Cell : Type*} [Fintype V] [DecidableEq V]
    {flow : Hinge.Flow Cell} {N : ResistanceWhole.ElectricNetwork V}
    (hw : 0 < OscillatorMass.weight N (fun _ => 1))
    (resolves : flow.scaling.recordCells ≤ (flow.record.card : ℝ))
    (L : RecordTree.Link) (n : ℕ)
    (reg : Registration.Registrar Cell)
    (temp : reg.kT = 1 / (8 * Real.pi * |RecordTree.leftGain L n-RecordTree.rightGain L n|))
    (budget : reg.recordHeat flow.record ≤ |RecordTree.leftGain L n-RecordTree.rightGain L n| / 2) :
    Real.log (1 + flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 / (4 * Real.pi)) ≤
      RecordTree.score L n := by
  obtain ⟨hp,hne,he⟩ := RecordTree.shared L n
  have bound := network_resolution (flow := flow) resolves
    (OscillatorMass.uniform hw (RecordTree.leftGain L n) (RecordTree.rightGain L n)) (by rw [hp]; norm_num) hne reg temp budget
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hRe := flow.scaling.hRe
  rw [he]
  apply Real.log_le_log (by positivity)
  gcongr
  rw [div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ hlog] at bound
  linarith only [bound]

/-- In the positive diagonal model this conditional resolution test
    limits the coherence left by ignoring one child report. -/
theorem phase_resolution {V Cell : Type*} [Fintype V] [DecidableEq V]
    {flow : Hinge.Flow Cell} {N : ResistanceWhole.ElectricNetwork V}
    (hw : 0 < OscillatorMass.weight N (fun _ => 1))
    (resolves : flow.scaling.recordCells ≤ (flow.record.card : ℝ))
    (L : RecordTree.Link) (n : ℕ)
    (reg : Registration.Registrar Cell)
    (temp : reg.kT = 1 / (8 * Real.pi * |RecordTree.leftGain L n-RecordTree.rightGain L n|))
    (budget : reg.recordHeat flow.record ≤ |RecordTree.leftGain L n-RecordTree.rightGain L n| / 2)
    (v : PhaseRecord.Record) :
    (1 + flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 / (4 * Real.pi)) *
      PhaseRecord.coherence (PhaseRecord.unread L n v) ≤ PhaseRecord.coherence v := by
  have h := tree_resolution (flow := flow) hw resolves L n reg temp budget
  rw [(RecordTree.shared L n).2.2] at h
  have hRe := flow.scaling.hRe
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have e := (Real.log_le_log_iff (by positivity) (by positivity)).mp h
  have hC : 0 ≤ PhaseRecord.coherence (PhaseRecord.unread L n v) :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨loss,_,cal⟩ := PhaseRecord.loss L n v
  linarith only [loss,cal,mul_le_mul_of_nonneg_right e hC]

/-- The two connections out of the root already limit resolution at
    every depth. A larger number of descendants cannot remove this bound. -/
theorem tree_link_bound {V Cell : Type*} [Fintype V] [DecidableEq V]
    {flow : Hinge.Flow Cell} {N : ResistanceWhole.ElectricNetwork V}
    (hw : 0 < OscillatorMass.weight N (fun _ => 1))
    (resolves : flow.scaling.recordCells ≤ (flow.record.card : ℝ))
    (L : RecordTree.Link) (n : ℕ)
    (reg : Registration.Registrar Cell)
    (temp : reg.kT = 1 / (8 * Real.pi * |RecordTree.leftGain L n-RecordTree.rightGain L n|))
    (budget : reg.recordHeat flow.record ≤ |RecordTree.leftGain L n-RecordTree.rightGain L n| / 2) :
    flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 * (1-L.q^2) ≤ 4 * Real.pi * L.q^2 := by
  have h := tree_resolution (flow := flow) hw resolves L n reg temp budget
  obtain ⟨cap,first⟩ := RecordTree.score_cap L n
  rw [first,← Real.log_inv] at cap
  have hRe := flow.scaling.hRe
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hq : 0 < 1-L.q^2 := by nlinarith [L.pos,L.lt]
  have e := (Real.log_le_log_iff (by positivity) (inv_pos.mpr hq)).mp (h.trans cap)
  rw [← one_div,le_div_iff₀ hq,add_mul,one_mul,div_mul_eq_mul_div] at e
  have d := (div_le_iff₀ (by positivity : 0 < 4*Real.pi)).mp
    (show flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 * (1-L.q^2) / (4*Real.pi) ≤ L.q^2
      by linarith only [e])
  rw [mul_comm (4*Real.pi)]
  exact d

/-- A specified relaxation gives the two sums as a limiting readout.
The coherent extension still requires independent symmetry and calibration
tests. The gain parameter is free. -/
theorem alignment_coordinates {I : Type*} [Fintype I] (z : PhaseAlignment.State I)
    (hc : PhaseAlignment.Centred z) (hn : ¬ PhaseAlignment.Balanced z)
    (g : ℝ) (hg : 1 < g) :
    ∃ (D : ChannelSelection.Kernel I) (G : ChannelSelection.Change D),
      G.g G.a = g ∧
      (∀ i j, Tendsto (fun n => PhaseAlignment.response (PhaseAlignment.run z n) i j)
        atTop (𝓝 (D.K i j))) ∧
      (∀ s x, ChannelSelection.power D s x =
        ChannelSelection.total s (ChannelSelection.left G) x *
        ChannelSelection.total s (ChannelSelection.right G) x) ∧
      (∀ F : PhaseRecord.Form, (∀ v, PhaseRecord.eval F (PhaseRecord.quarter v) =
          PhaseRecord.eval F v) →
        (∀ v, PhaseRecord.eval F (PhaseRecord.mix v) = PhaseRecord.eval F v) →
        (∀ s : Finset I, PhaseRecord.eval F (ChannelSelection.diagonal G s (fun _ => 1)) =
          4 * ChannelSelection.power D s (fun _ => 1)) →
        ∀ v, PhaseRecord.eval F v = PhaseRecord.det v) := by
  obtain ⟨w,_,_,_,lim,⟨p⟩,gs⟩ := PhaseAlignment.selection z hc hn
  obtain ⟨G,eq⟩ := gs g hg
  exact ⟨_,G,eq,lim,ChannelSelection.compressed G (ChannelSelection.four_point p),
    ChannelSelection.coherent_extension G p⟩

/-- If the two principal power fractions are taken as the two report
probabilities, then the same resolution test caps the intensity released
in one update and limits tolerance to readout error over any finite
window. The identification of a gap with mass, the temperature and
the heat budget remain separate hypotheses. -/
theorem alignment_resolution {V Cell I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {flow : Hinge.Flow Cell} {N : ResistanceWhole.ElectricNetwork V}
    (hw : 0 < OscillatorMass.weight N (fun _ => 1))
    (resolves : flow.scaling.recordCells ≤ (flow.record.card : ℝ))
    (z : PhaseAlignment.State I) (hd : PhaseAlignment.d z = 0)
    (hb : 0 < PhaseAlignment.b z) (gt : PhaseAlignment.b z < PhaseAlignment.a z)
    (L : RecordTree.Link) (calibration : L = PhaseAlignment.powerLink z hb gt)
    (n : ℕ) (reg : Registration.Registrar Cell)
    (temp : reg.kT = 1 / (8 * Real.pi * |RecordTree.leftGain L n-RecordTree.rightGain L n|))
    (budget : reg.recordHeat flow.record ≤ |RecordTree.leftGain L n-RecordTree.rightGain L n| / 2) :
    (1 + flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 / (4 * Real.pi)) *
      (PhaseAlignment.energy z - PhaseAlignment.energy (PhaseAlignment.step z)) ≤
      3 * PhaseAlignment.energy z / 4 ∧
    ∀ (k : ℕ) (B : ℝ), PhaseAlignment.Resolves z (PhaseAlignment.mirror z) k B →
      3 * (1 + flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 / (4 * Real.pi)) * B <
        2 * PhaseAlignment.energy z := by
  have bound := tree_link_bound (flow := flow) hw resolves L n reg temp budget
  have le : flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 / (4 * Real.pi) ≤
      RecordTree.localGapSq L := by
    rw [RecordTree.first_gap]
    exact (div_le_div_iff₀ (by positivity) (by nlinarith [L.pos,L.lt])).mpr
      (by rw [mul_comm (L.q^2)]; exact bound)
  have hp : 0 < PhaseAlignment.energy z := add_pos (hb.trans gt) hb
  have nn : 0 ≤ PhaseAlignment.energy z - PhaseAlignment.energy (PhaseAlignment.step z) := by
    rw [PhaseAlignment.loss z hp]
    positivity
  rw [calibration] at le
  have release := (mul_le_mul_of_nonneg_right (add_le_add_right le 1) nn).trans_eq
    (PhaseAlignment.gap_release z hd hb gt)
  refine ⟨release,?_⟩
  intro k B resolved
  have thresh := (PhaseAlignment.mirror_threshold z hp k B).mp resolved
  have first := PhaseAlignment.silent_cost z hp 1
  rw [PhaseAlignment.run,PhaseAlignment.run] at first
  have cap : 9 * B < 8 * (PhaseAlignment.energy z - PhaseAlignment.energy (PhaseAlignment.step z)) := by
    linarith only [thresh,first,PhaseAlignment.silent_cost z hp k,PhaseAlignment.window_bound z hp k]
  have hRe := flow.scaling.hRe
  have pos := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have coeff : 0 < 1 + flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 / (4 * Real.pi) := by
    positivity
  linarith only [mul_lt_mul_of_pos_left cap coeff,release]

/-- The gain ratio determined by the comparison kernel bounds the
    possible target at every depth under the same physical assumptions
    as tree_resolution. No normalisation of microscopic mode count enters. -/
theorem channel_resolution {V Cell I P : Type*} [Fintype V] [DecidableEq V]
    {flow : Hinge.Flow Cell} {N : ResistanceWhole.ElectricNetwork V}
    (hw : 0 < OscillatorMass.weight N (fun _ => 1))
    (resolves : flow.scaling.recordCells ≤ (flow.record.card : ℝ))
    {D : ChannelSelection.Kernel I} (G : ChannelSelection.Change D)
    (p : ChannelSelection.Probes D P) (n : ℕ)
    (reg : Registration.Registrar Cell)
    (temp : reg.kT = 1 / (8 * Real.pi *
      |RecordTree.leftGain (ChannelSelection.link G) n-RecordTree.rightGain (ChannelSelection.link G) n|))
    (budget : reg.recordHeat flow.record ≤
      |RecordTree.leftGain (ChannelSelection.link G) n-RecordTree.rightGain (ChannelSelection.link G) n| / 2) :
    (∀ s x, ChannelSelection.diagonal G s (fun i => G.g i*x i) =
      PhaseRecord.lift (ChannelSelection.link G) (ChannelSelection.diagonal G s x)) ∧
    flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 / (4 * Real.pi) ≤
      ((G.g G.a-G.g G.b)/2)^2 := by
  refine ⟨ChannelSelection.intertwines G (ChannelSelection.four_point p),?_⟩
  let L := ChannelSelection.link G
  have u := tree_link_bound (flow := flow) hw resolves L n reg temp budget
  rw [← (ChannelSelection.gain_recovery G).2.2,RecordTree.first_gap]
  have hz : 0 < 1-L.q^2 := by nlinarith [L.pos,L.lt]
  rw [div_le_div_iff₀ (by positivity) hz]
  linarith only [u]

/-- At or below the reconstruction threshold no registrar, even one
    chosen afresh for each depth, can keep resolving a fixed positive
    target at all sufficiently deep single layers under these budgets. -/
theorem tree_obstruction {V Cell : Type*} [Fintype V] [DecidableEq V]
    {flow : Hinge.Flow Cell} {N : ResistanceWhole.ElectricNetwork V}
    (hw : 0 < OscillatorMass.weight N (fun _ => 1)) (L : RecordTree.Link)
    (h : 2*L.q^2 ≤ 1) :
    ∀ᶠ n in atTop, ∀ reg : Registration.Registrar Cell,
      reg.kT = 1 / (8 * Real.pi * |RecordTree.leftGain L n-RecordTree.rightGain L n|) →
      reg.recordHeat flow.record ≤ |RecordTree.leftGain L n-RecordTree.rightGain L n| / 2 →
      (flow.record.card : ℝ) < flow.scaling.recordCells := by
  have hRe := flow.scaling.hRe
  have hp := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have p : 0 < Real.log (1 + flow.scaling.Re ^ ((9 : ℝ) / 4) * Real.log 2 / (4 * Real.pi)) :=
    Real.log_pos (lt_add_of_pos_right _ (by positivity))
  filter_upwards [(RecordTree.individual_fades L h).eventually (gt_mem_nhds p)]
    with n hn reg temp budget
  exact lt_of_not_ge fun resolves =>
    (not_le.mpr hn) (tree_resolution (flow := flow) hw resolves L n reg temp budget)

end Unification.Spine

#print axioms Unification.Spine.oscillator_resolution
#print axioms Unification.Spine.network_resolution
#print axioms Unification.Spine.tree_resolution
#print axioms Unification.Spine.phase_resolution
#print axioms Unification.Spine.tree_link_bound
#print axioms Unification.Spine.alignment_coordinates
#print axioms Unification.Spine.alignment_resolution
#print axioms Unification.Spine.channel_resolution
#print axioms Unification.Spine.tree_obstruction
