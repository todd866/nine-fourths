import Unification.Spine.PhaseAlignment
import Unification.Chain
import Unification.Quantum
import Unification.InfiniteWhole
import Unification.Metatime
import Unification.Collapse
import Unification.PhysicsSpine
import Unification.PhaseCascade
import Unification.KerrNewman
import Unification.PageCurve
import Unification.Cosmology
import Unification.Primes
import Unification.Correspondence
import Unification.Synchrony
import Unification.SteadyRegistrar

/-!
# The spine: `Chain.unification` extended by the later bridges

`Chain.unification` conjoins four bridges (no central clock, the turbulent whole,
Einstein's equation from registration heat, the code layer) under P, H1, H2 and the
named principles. The library has since proved more from the same hypotheses:
quantum description (`Quantum`), the continuum's lack of any finite record
(`InfiniteWhole`), the necessity of metatime (`Metatime`), the collapse reading
(`Collapse`), Schwarzschild black-hole thermodynamics in heat-per-bit currency (`BlackHole`), the
primes as a code (`Primes`), and the answers to the outside referee: the ideal matrix fluid
is a quantum system and viscosity decoheres it (`Correspondence`), wholes synchronise
without records (`Synchrony`), and the heat bound is scoped to bounded memory
(`SteadyRegistrar`), which still diverges like `n^{1/4}` against an `n²` cut. This file
adds them to the spine.

What is shared, and what is not:

* `quantum`, `continuum`, `metatime`, `collapse` and `horizonRecord` are all driven by the
  same turbulent `flow` and the same `h1 : Hinge.H1 flow` that drive bridge 2 of
  `Chain.unification`: the quantum laws hold for that flow's own Navier–Stokes slices, its
  own Fourier truncation sits inside the continuum law that has no finite record, its own
  Kolmogorov record bounds the metatime write-time and the horizon cost.
* `continuumHeat` and `steadyHeat` price in the same registrar `M_reg` (and its bath) as
  bridge 2. `wholesSync` takes the separating-test witness of each synchronising law from
  this flow's H1 (`Synchrony.separatingWitness_of_hinge`).
* Two links are new theorems here rather than citations: `turbulent_record_exceeds_horizon`
  (the K41 record of an H1 flow against the Bekenstein–Hawking capacity, via Smarr and
  Landauer) and `turbulent_truncation_in_continuum`.
* `evaporation` and `primes` share no hypothesis with the flow. They are included because
  they are stated in the same currency (heat per registered bit) and the same code
  vocabulary; they are unconditional within their own files.

As with `Chain.unification`, the result is a conditional theorem and a conjunction. It
proves that the bridges hold together under one set of hypotheses; it does not prove P,
H1 or H2, and apart from the two cross-links above it adds no derivation from one bridge's
conclusion to another's inputs. `CollapseReadout.premiseP` and the collapse docstring's
caveat (no dynamics connects the dimension sequence and the cube limit) carry over.
-/

namespace Unification.Spine

open Filter Topology Set
open scoped ComplexOrder

/-- **Turbulent record against a horizon.** Under H1 the record of a turbulent flow holds at
least `Re^(9/4)` cells (Kolmogorov 1941). If that exceeds the Bekenstein–Hawking capacity
of a Schwarzschild horizon of mass `M`, then any registrar working at the Hawking
temperature writes the record with Gibbs bit entropy above the horizon entropy, and pays
more heat than the Smarr budget `M c² / 2`. Inputs: H1, Landauer (in `Registration`),
Bekenstein–Hawking and Smarr (in `BlackHole`). -/
theorem turbulent_record_exceeds_horizon {Cell : Type*} {flow : Hinge.Flow Cell}
    (h1 : Hinge.H1 flow) (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell) (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcap : BlackHole.bhBits pc M < flow.scaling.Re ^ ((9 : ℝ) / 4)) :
    BlackHole.bhEntropy pc M < (flow.record.card : ℝ) * (pc.kB * Real.log 2) ∧
      BlackHole.massEnergy pc M / 2 < reg.recordHeat flow.record := by
  have cap := PhysicsSpine.horizon_record_budget pc hM reg hTemp flow.record
  have excess := hcap.trans_le
    (Hinge.record_card_ge_re_nine_fourths _ _ h1.record_resolves_kolmogorov)
  rw [cap.2.2.1] at excess
  exact (cap.2.1 excess).symm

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

/-- **Turbulent record against a rotating, charged horizon.** Extending
`turbulent_record_exceeds_horizon` from Schwarzschild to subextremal Kerr–Newman (`a² + q² < m²`):
once `Re^(9/4)` exceeds `KerrNewman.knBits`, any registrar at the Kerr–Newman Hawking temperature
writes `flow.record` with Gibbs bit entropy above `knEntropy` and pays strictly more heat than the
work-adjusted Smarr thermal budget `(M c² - 2 Ω_H J - Φ_H Q) / 2`. -/
theorem turbulent_record_exceeds_kerrNewman {Cell : Type*} {flow : Hinge.Flow Cell}
    (h1 : Hinge.H1 flow) (pc : BlackHole.PhysicalConstants) {M a Q : ℝ} (hM : 0 < M)
    (hsub : a ^ 2 + (KerrNewman.chargeLength pc Q) ^ 2 < (KerrNewman.gravRadius pc M) ^ 2)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * KerrNewman.knTemp pc M a (KerrNewman.chargeLength pc Q))
    (hcap : KerrNewman.knBits pc M a (KerrNewman.chargeLength pc Q) <
      flow.scaling.Re ^ ((9 : ℝ) / 4)) :
    let q := KerrNewman.chargeLength pc Q
    KerrNewman.knEntropy pc M a q < (flow.record.card : ℝ) * (pc.kB * Real.log 2) ∧
      (BlackHole.massEnergy pc M - 2 * KerrNewman.horizonOmega pc M a q * (M * a * pc.c) -
        KerrNewman.horizonPhi pc M a q Q * Q) / 2 < reg.recordHeat flow.record :=
  (KerrNewman.kn_horizon_capacity_cap pc hM hsub reg hTemp flow.record).1
    (hcap.trans_le
      (Hinge.record_card_ge_re_nine_fourths _ _ h1.record_resolves_kolmogorov))

/-- **The turbulent truncation inside the continuum.** The Fourier truncation of any H1 flow
is a restriction of the continuum symmetric triad law, and that law has no finite border
rank: the finite whole the flow carries is a cut of a whole with no finite record. -/
theorem turbulent_truncation_in_continuum {Cell : Type*} (flow : Hinge.Flow Cell) :
    InfiniteWhole.IsRestriction (InfiniteWhole.truncSymTriadLaw flow.trunc)
        InfiniteWhole.fullSymTriadLaw ∧
      ∀ r : ℕ, ¬ InfiniteWhole.HasBorderRankLe r InfiniteWhole.fullSymTriadLaw :=
  ⟨InfiniteWhole.truncSymTriadLaw_isRestriction_full flow.trunc,
    InfiniteWhole.fullSymTriadLaw_no_finite_borderRank⟩

/-- The bridges proved after `Chain.unification`, for one H1 flow and one registrar. Each
field names the theorem that proves it; `type_of%` makes the field exactly that theorem's
statement, so nothing is restated by hand. -/
structure LaterBridges {Cell : Type*} {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
    (M_reg : Landauer.MemoryRegistrarModel Cell) (X : Type*) [MetricSpace X] : Prop where
  /-- (5) Quantum description (`Quantum.galerkin_quantum`): clock records are closed loops,
  states are density matrices, the Born rule, unitary von Neumann dynamics with
  `ħ_N = 2π/N`, conserved Casimirs, the multiplication-tensor rank gap, and a state
  prepared from this flow's own triangle content. -/
  quantum : Quantum.FiniteQuantumLaws 2 (Triads.nsSlicesC flow.trunc)
  /-- (6) No finite record (`InfiniteWhole`): this flow's truncation is a cut of the
  continuum law, which has no finite border rank. -/
  continuum : InfiniteWhole.IsRestriction (InfiniteWhole.truncSymTriadLaw flow.trunc)
      InfiniteWhole.fullSymTriadLaw ∧
    ∀ r : ℕ, ¬ InfiniteWhole.HasBorderRankLe r InfiniteWhole.fullSymTriadLaw
  /-- (6') In the registrar of bridge 2, recording the continuum at a bounded rate costs
  unbounded heat and unbounded time (`continuum_registration_heat_and_time_unbounded`). -/
  continuumHeat : ∀ (ch : InfiniteWhole.BoundedRateChannel) (Q T_max : ℝ),
    type_of% (InfiniteWhole.continuum_registration_heat_and_time_unbounded
      M_reg.toRegistrar ch Q T_max)
  /-- (7) Metatime is necessary (`Metatime.metatime_from_nine_fourths`): on any continuous
  arc of change, a registered clock misses a stretch of positive measure; no count-based
  parameter orders the change; and writing this flow's record takes at least
  `Re^(9/4)/B` of the clock's own time. -/
  metatime : ∀ (x : ℝ → X) (C : Metatime.RegisteredClock) {a b : ℝ} (hab : a < b)
    (hx : ContinuousOn x (Icc a b)) (hne : x a ≠ x b),
    type_of% (Metatime.metatime_from_nine_fourths h1 x C hab hx hne)
  /-- (8) Collapse (`Collapse.collapse_ends_registered_time`), for every readout obeying
  premise P. An interpretation of collapse; no dynamics connects its two limits. -/
  collapse : ∀ model : Collapse.CollapseReadout,
    type_of% (Collapse.collapse_ends_registered_time h1 model)
  /-- (9) A horizon cannot hold this flow's record within its Smarr budget once
  `Re^(9/4)` exceeds its Bekenstein–Hawking bits (`turbulent_record_exceeds_horizon`). -/
  horizonRecord : ∀ (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * BlackHole.hawkingTemp pc M)
    (hcap : BlackHole.bhBits pc M < flow.scaling.Re ^ ((9 : ℝ) / 4)),
    type_of% (turbulent_record_exceeds_horizon h1 pc hM reg hTemp hcap)
  /-- (10) Along the Schwarzschild equilibrium family `dE/dN_BH = k_B T_H ln 2`, realised by an
  ideal one-bit erasure at `T_H` with zero excess entropy
  (`BlackHole.evaporation_at_landauer_bound`). Independent of the flow. -/
  evaporation : ∀ (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M),
    type_of% (BlackHole.evaporation_at_landauer_bound pc hM)
  /-- (11) Counting as a code (`Primes.primes_bridge`): unique factorisation as an
  infinite-dimensional code with a rate-independent shadow, the Riemann gas, and the
  matrix Euler product over closed walks. Independent of the flow. -/
  primes : ∀ {β : ℝ} (hβ : 1 < β) (Mp : Landauer.MemoryRegistrarModel Nat.Primes)
    (S : Finset Nat.Primes) {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (u : Clocks.ClockShift V ℝ) {k : ℕ} (hk : 0 < k),
    type_of% (Primes.primes_bridge hβ Mp S A u hk)
  /-- (12) The ideal matrix fluid is a quantum system (`Correspondence.fluid_is_quantum`):
  one correspondence, conjugation by the fluid's own transport, makes its state a density
  matrix obeying the von Neumann equation with `ħ_N = 2π/N`, its Casimirs conserved records
  and its transported interventions the effects, with constant Born probabilities. -/
  fluidQuantum : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : Correspondence.ZeitlinFluid ι) (G : Correspondence.Propagator F)
    {f : Matrix ι ι ℂ → Matrix ι ι ℂ} (hf : Correspondence.ConjEquivariant f)
    (hpos : (f (F.hamiltonian 0)).PosSemidef) (htr : (f (F.hamiltonian 0)).trace ≠ 0),
    type_of% (Correspondence.fluid_is_quantum F G hf hpos htr)
  /-- (13) Viscosity decoheres (`Correspondence.ViscousZeitlinFluid.viscosity_decoheres`):
  across any instant where the viscous term acts, enstrophy strictly falls, no unitary
  conjugation links the endpoints, the spectrum changes and purity strictly falls. -/
  viscosity : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : Correspondence.ViscousZeitlinFluid ι) {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hL : F.L (F.W t₀) ≠ 0) {ε : ℝ} (hε : ε ≠ 0)
    (hc : (1 + (ε : ℂ) • F.hamiltonian 0).trace ≠ 0),
    type_of% (F.viscosity_decoheres ha hb hL hε hc)
  /-- (14) Synchronisation without records, vector form
  (`Synchrony.CoupledPair.pair_synchronises_without_records`): the synchrony error decays as
  `e^{−2κt}` while a clocked readout of the mean below threshold writes nothing and costs no
  registration heat; the coupling's energy is accounted for separately. -/
  pairSync : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Synchrony.CoupledPair E) (R : Synchrony.ClockedReadout (E × E))
    (hR : R.monitor = Synchrony.CoupledPair.meanMonitor) (hbelow : ‖S.mean 0‖ < R.threshold)
    (reg : Registration.Registrar ℝ),
    type_of% (S.pair_synchronises_without_records R hR hbelow reg)
  /-- (15) Two matrix wholes synchronise dynamically (`Synchrony.wholes_synchronise_dynamically`),
  with the separating-test witness of each law supplied by this flow's H1
  (`Synchrony.separatingWitness_of_hinge`) whenever the flow's response slices restrict to it. -/
  wholesSync : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : Synchrony.CoadvectedPair ι)
    {U : ℝ → Matrix ι ι ℂ} (hU : ∀ t, HasDerivAt U (S.B t * U t) t) (h0 : U 0 = 1)
    (L₁ L₂ : InfiniteWhole.TrilinearLaw (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ))
    (hres₁ : InfiniteWhole.IsRestriction
      (InfiniteWhole.sliceTripleLaw (Triads.nsSlicesR flow.trunc)) L₁)
    (hres₂ : InfiniteWhole.IsRestriction
      (InfiniteWhole.sliceTripleLaw (Triads.nsSlicesR flow.trunc)) L₂),
    type_of% (Synchrony.wholes_synchronise_dynamically S hU h0 L₁ L₂
      (Synchrony.separatingWitness_of_hinge h1 hres₁)
      (Synchrony.separatingWitness_of_hinge h1 hres₂))
  /-- (16) Scope of the heat bound (`SteadyRegistrar.steady_registration_heat`), in the bath of
  bridge 2's registrar: a finite memory in steady state pays `≥ (w − C) kT ln 2`, tending to
  `kT ln 2` per event; with memory at least `w`, zero heat is possible. -/
  steadyHeat : ∀ {C : Type} [DecidableEq C] [Fintype C] [Nonempty C],
    type_of% (SteadyRegistrar.steady_registration_heat (Cell := C) M_reg.bath)
  /-- Exact cycle validation on the registrar's cells. A batch of writes followed by
  its resets in reverse succeeds precisely for distinct, initially blank addresses,
  and restores the occupied set. For bit-addressed inputs the list-distinctness
  companion gives a circuit-size lower bound for deciding this condition. -/
  registrarCycleValidity : ∀ [DecidableEq Cell] (xs : List Cell) (s final : Finset Cell),
    type_of% (SteadyRegistrar.run_roundTrip_iff xs s final)
  /-- (16b) Bounded memory does not evade `ω = 9/4`
  (`SteadyRegistrar.bounded_whole_ratio_tendsto`): runs on one fixed finite memory whose write
  counts carry a `WholeProductScaling` whole have reset-heat over the `n²` cut's Landauer heat
  tending to `+∞`. The capacity enters only as `|Cell| / n²`. -/
  boundedRatio : ∀ {C : Type} [DecidableEq C] [Fintype C]
    (runs : ℕ → SteadyRegistrar.SteadyRegistrar C) (W : Registration.WholeProductScaling)
    (hwrite : ∀ n, W.r n ≤ (SteadyRegistrar.writes (runs n).ops : ℝ)),
    type_of% (SteadyRegistrar.bounded_whole_ratio_tendsto runs W hwrite)
  /-- (17) Fourier phase statistics and surrogate zero-cascade (`PhaseCascade.phase_cascade_synthesis`),
  on this flow's truncation: translation averaging kills single-mode phases and open triples while
  preserving closed triads, forward cascade requires coherent cross-cutoff closed triads,
  phase-randomised and sign-symmetric spectrum-matched ensembles have zero expected cascade,
  viscosity damps net high-scale power, and 1D collinear shear collapses to `S = 0` against this
  flow's `S ≠ 0`. -/
  phaseCascade : ∀ (regime : PhaseCascade.InertialCascadeRegime flow),
    type_of% (PhaseCascade.phase_cascade_synthesis regime)
  /-- (18) Rotating and charged Kerr–Newman horizons (`turbulent_record_exceeds_kerrNewman`,
  `KerrNewman.smarr_kerr_newman`, `KerrNewman.kn_evaporation_at_landauer_bound`): this flow's
  record against the work-adjusted Kerr–Newman Smarr budget, the general Smarr identity, and
  `∂E/∂N_BH|_{J,Q} = k_B T_H ln 2` along the subextremal equilibrium family. -/
  kerrNewman : ∀ (pc : BlackHole.PhysicalConstants) {M a Q : ℝ} (hM : 0 < M)
    (hsub : a ^ 2 + (KerrNewman.chargeLength pc Q) ^ 2 < (KerrNewman.gravRadius pc M) ^ 2)
    (reg : Registration.Registrar Cell)
    (hTemp : reg.kT = pc.kB * KerrNewman.knTemp pc M a (KerrNewman.chargeLength pc Q))
    (hcap : KerrNewman.knBits pc M a (KerrNewman.chargeLength pc Q) <
      flow.scaling.Re ^ ((9 : ℝ) / 4)),
    type_of% (turbulent_record_exceeds_kerrNewman h1 pc hM hsub reg hTemp hcap) ∧
      type_of% (KerrNewman.smarr_kerr_newman pc hM hsub.le) ∧
      type_of% (KerrNewman.kn_evaporation_at_landauer_bound pc hM hsub)
  /-- (19) Quantum code-shadow decoupling of this flow's prepared triangle state and the
  Bekenstein–Hawking Rényi-2 Page-curve bound (`PageCurve.codeShadow_hides_triangleDensity`,
  `PageCurve.bhBits_page_time_cap`). -/
  pageCurve : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Q : PageCurve.QuantumCodeShadow (Fin 2) A B)
    {W₂ : CodeShadow.SliceTriple (Fin 2) ℂ} (hW₂ : CodeShadow.HasTriangleContent W₂)
    {pc : BlackHole.PhysicalConstants} {M : ℝ} {N : ℕ}
    (sched : PageCurve.BekensteinBoundedSchedule pc M N) (k : Fin (N + 1)),
    type_of% (PageCurve.codeShadow_hides_triangleDensity Q
      (Triads.galerkin_separatingTest_complex_ne_zero flow.trunc h1.has_triad) hW₂) ∧
      type_of% (PageCurve.bhBits_page_time_cap sched k)
  /-- (20) Cosmological horizons (`Cosmology.cosmic_turbulence_reynolds_cap`,
  `Cosmology.friedmann_first_equation_of_registration_and_continuity`): when this flow's record
  fits inside a de Sitter patch of cosmological constant `Λ > 0`, `Re ≤ N_dS(Λ)^(4/9)`; and
  apparent-horizon registration-heat balance with fluid continuity yields the First Friedmann
  equation with a unique emergent `Λ`. -/
  cosmology : ∀ {pc : BlackHole.PhysicalConstants} {Λ : ℝ} (hΛ : 0 < Λ)
    (hcap : (flow.record.card : ℝ) ≤ Cosmology.deSitterBits pc Λ)
    (U : Cosmology.ConservedFLRW pc)
    (reg : ℝ → Registration.Registrar Cell)
    (hTemp : ∀ t : ℝ, (reg t).kT = (Cosmology.apparentBath U.toFLRWHistory t).kT)
    (hBalance : ∀ t : ℝ,
      Cosmology.apparentHeatFlux U.toFLRWHistory t =
        (reg t).minHeat (deriv (Cosmology.apparentBits U.toFLRWHistory) t)),
    type_of% (Cosmology.cosmic_turbulence_reynolds_cap ⟨hΛ, flow, h1, hcap⟩) ∧
      type_of% (Cosmology.friedmann_first_equation_of_registration_and_continuity
        U reg hTemp hBalance)

/-- **Demoted conjunction bundle (`laterBridges_bundle`):**
    **Conjunction notice:** This theorem constructs the 20-field `Prop`-structure `LaterBridges`
    by packaging independent bridge theorems (`Quantum`, `InfiniteWhole`, `Metatime`, `Collapse`,
    `BlackHole`, `Primes`, `Correspondence`, `Synchrony`, `SteadyRegistrar`, `PhaseCascade`,
    `KerrNewman`, `PageCurve`, `Cosmology`) side by side. Several fields (`evaporation`, `primes`,
    `fluidQuantum`, `viscosity`, `pairSync`) share zero hypotheses with `flow` or `M_reg`, so no
    honest single-conclusion chain composes all 20 fields simultaneously.

    For genuine single-conclusion cross-domain chains, see `Unification.Interlock.cut_clock_interlock`
    and `Unification.InterlockChains`. -/
theorem laterBridges_bundle {Cell : Type*} {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
    (M_reg : Landauer.MemoryRegistrarModel Cell) (X : Type*) [MetricSpace X] :
    LaterBridges h1 M_reg X where
  quantum := Quantum.galerkin_quantum flow.trunc h1.has_triad
  continuum := turbulent_truncation_in_continuum flow
  continuumHeat ch Q T_max :=
    InfiniteWhole.continuum_registration_heat_and_time_unbounded M_reg.toRegistrar ch Q T_max
  metatime x C _ _ hab hx hne := Metatime.metatime_from_nine_fourths h1 x C hab hx hne
  collapse model := Collapse.collapse_ends_registered_time h1 model
  horizonRecord pc _ hM reg hTemp hcap := turbulent_record_exceeds_horizon h1 pc hM reg hTemp hcap
  evaporation pc _ hM := BlackHole.evaporation_at_landauer_bound pc hM
  primes hβ Mp S _ _ _ A u _ hk := Primes.primes_bridge hβ Mp S A u hk
  fluidQuantum F G _ hf hpos htr := Correspondence.fluid_is_quantum F G hf hpos htr
  viscosity F _ _ _ ha hb hL _ hε hc := F.viscosity_decoheres ha hb hL hε hc
  pairSync S R hR hbelow reg := S.pair_synchronises_without_records R hR hbelow reg
  wholesSync S _ hU h0 L₁ L₂ hres₁ hres₂ :=
    Synchrony.wholes_synchronise_dynamically S hU h0 L₁ L₂
      (Synchrony.separatingWitness_of_hinge h1 hres₁)
      (Synchrony.separatingWitness_of_hinge h1 hres₂)
  steadyHeat := SteadyRegistrar.steady_registration_heat M_reg.bath
  registrarCycleValidity := SteadyRegistrar.run_roundTrip_iff
  boundedRatio runs W hwrite := SteadyRegistrar.bounded_whole_ratio_tendsto runs W hwrite
  phaseCascade regime := PhaseCascade.phase_cascade_synthesis regime
  kerrNewman pc _ _ _ hM hsub reg hTemp hcap :=
    ⟨turbulent_record_exceeds_kerrNewman h1 pc hM hsub reg hTemp hcap,
      KerrNewman.smarr_kerr_newman pc hM hsub.le,
      KerrNewman.kn_evaporation_at_landauer_bound pc hM hsub⟩
  pageCurve Q _ hW₂ _ _ _ sched k :=
    ⟨PageCurve.codeShadow_hides_triangleDensity Q
      (Triads.galerkin_separatingTest_complex_ne_zero flow.trunc h1.has_triad) hW₂,
      PageCurve.bhBits_page_time_cap sched k⟩
  cosmology hΛ hcap U reg hTemp hBalance :=
    ⟨Cosmology.cosmic_turbulence_reynolds_cap ⟨hΛ, flow, h1, hcap⟩,
      Cosmology.friedmann_first_equation_of_registration_and_continuity U reg hTemp hBalance⟩

@[deprecated laterBridges_bundle (since := "v0.4")]
alias laterBridges := laterBridges_bundle

/-- The matrix-multiplication slice witness lives inside the skew-Hermitian Zeitlin
law, using the existing restriction on its three legs. -/
theorem zeitlin_separatingWitness {Cell : Type*} {m : ℕ} {flow : Hinge.Flow Cell}
    (hZ : Hinge.H1_zeitlin m flow) :
    InfiniteWhole.HasSeparatingWitness (InfiniteWhole.zeitlinLaw (2 * m)) :=
  (InfiniteWhole.matMulLaw_hasSeparatingWitness hZ.side_ge_two).of_restriction
    (InfiniteWhole.matMulLaw_isRestriction_zeitlinLaw m)

/-- The embedded square product supplies the finite-size border-rank lower
bound for the structure-preserving bracket. -/
theorem zeitlin_borderRank_ge {Cell : Type*} {m : ℕ} {flow : Hinge.Flow Cell}
    (hZ : Hinge.H1_zeitlin m flow) :
    ((m ^ 2 + 1 : ℕ) : ℕ∞) ≤ InfiniteWhole.borderRank (InfiniteWhole.zeitlinLaw (2 * m)) :=
  InfiniteWhole.zeitlinLaw_borderRank_ge hZ.side_ge_two

/-- The K41 record of the Zeitlin variant gives bridge 2's one-flow heat bounds. -/
theorem zeitlin_registration {Cell : Type*} {m : ℕ} {flow : Hinge.Flow Cell}
    (hZ : Hinge.H1_zeitlin m flow) (reg : Registration.Registrar Cell) :
    reg.kT * Real.log 2 * flow.scaling.Re ^ ((9 : ℝ) / 4) ≤ reg.recordHeat flow.record ∧
    flow.scaling.Re ^ ((1 : ℝ) / 4) ≤
      reg.recordHeat flow.record / reg.minHeat (flow.scaling.Re ^ (2 : ℕ)) :=
  ⟨Turbulence.turbulent_recordHeat_ge_landauer reg flow.scaling.toKolmogorovScaling
      flow.record hZ.record_resolves_kolmogorov,
    Chain.turbulent_whole_to_cut_ratio_ge_of_record reg (flow := flow)
      hZ.record_resolves_kolmogorov⟩

/-- A Zeitlin witness supplies the metatime description with its own slices.
The write-time lower bound is the K41 bound of the same record. -/
theorem zeitlin_metatime {Cell X : Type*} [MetricSpace X] {m : ℕ}
    {flow : Hinge.Flow Cell} (hZ : Hinge.H1_zeitlin m flow)
    (x : ℝ → X) (C : Metatime.RegisteredClock)
    {a b : ℝ} (hab : a < b) (hx : ContinuousOn x (Icc a b)) (hne : x a ≠ x b) :
    Metatime.MetatimeDescription (InfiniteWhole.matMulWitness m hZ.side_ge_two) x C ∧
    ∀ s t : ℝ, s ≤ t → C.work s = 0 → flow.record.card ≤ C.count t →
      flow.scaling.Re ^ ((9 : ℝ) / 4) / C.channel.rate ≤ C.ownTime t - C.ownTime s :=
  Metatime.metatime_from_triangle_and_record
    (InfiniteWhole.matMulWitness_separatingTest_ne_zero hZ.side_ge_two)
    flow.scaling.toKolmogorovScaling flow.record hZ.record_resolves_kolmogorov
    x C hab hx hne

/-- The co-advected pair preserves the Zeitlin separating witness when its two laws
    restrict to the chosen matrix bracket. The two restriction maps play the same
    role as the Fourier-slice restriction maps in `LaterBridges.wholesSync`. -/
theorem zeitlin_wholesSync {Cell ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {flow : Hinge.Flow Cell} (hZ : Hinge.H1_zeitlin m flow)
    (S : Synchrony.CoadvectedPair ι) {U : ℝ → Matrix ι ι ℂ}
    (hU : ∀ t, HasDerivAt U (S.B t * U t) t) (h0 : U 0 = 1)
    (L₁ L₂ : InfiniteWhole.TrilinearLaw (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix ι ι ℂ))
    (hres₁ : InfiniteWhole.IsRestriction (InfiniteWhole.zeitlinLaw (2 * m)) L₁)
    (hres₂ : InfiniteWhole.IsRestriction (InfiniteWhole.zeitlinLaw (2 * m)) L₂) :
    type_of% (Synchrony.wholes_synchronise_dynamically S hU h0 L₁ L₂
      ((zeitlin_separatingWitness hZ).of_restriction hres₁)
      ((zeitlin_separatingWitness hZ).of_restriction hres₂)) :=
  Synchrony.wholes_synchronise_dynamically S hU h0 L₁ L₂
    ((zeitlin_separatingWitness hZ).of_restriction hres₁)
    ((zeitlin_separatingWitness hZ).of_restriction hres₂)

/-- **Demoted conjunction bundle (`spine_bundle`):**
    **Conjunction notice:** This theorem is an `And.intro` bundle conjoining
    `Chain.unification_bundle` (4 separate bridges) with `LaterBridges` (20 mostly independent
    bridges spanning primes, Kerr–Newman evaporation, Zeitlin viscosity, Page curves, code timing,
    and cosmology). No honest single-conclusion derivation requires all of these independent
    domain hypotheses simultaneously.

    For genuine single-conclusion cross-domain chains satisfying `I1–I3`, see
    `Unification.Interlock.cut_clock_interlock` and `Unification.InterlockChains`. -/
theorem spine_bundle
    {n : ℕ} (hn : 2 ≤ n) {Obs : Type*} (α β : ℝ)
    {Cell State Shadow M : Type*} {d : ℕ} (hd : 3 ≤ d)
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    (M_reg : Landauer.MemoryRegistrarModel Cell)
    {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
    {flows : ℕ → Hinge.Flow Cell} (ladder : Hinge.ReynoldsLadder flows)
    (s : Geometry.Region M d) (l : Geometry.Pencils s)
    (hClausiusBits : ∀ x u, Jacobson.IsNull u →
      l.deltaQ x u = (Chain.horizonRegistrar l x).minHeat (Chain.horizonBits l x u))
    {system : Hinge.IntelligentSystem Cell State Shadow} (h2 : Hinge.H2 system)
    (X : Type*) [MetricSpace X] :
    type_of% (Chain.unification_bundle (Obs := Obs) hn α β hd M_reg h1 ladder s l hClausiusBits h2) ∧
      LaterBridges h1 M_reg X :=
  ⟨Chain.unification_bundle hn α β hd M_reg h1 ladder s l hClausiusBits h2,
    laterBridges_bundle h1 M_reg X⟩

@[deprecated spine_bundle (since := "v0.4")]
alias spine := spine_bundle

/-- **Demoted conjunction bundle (`spine_zeitlin_bundle`):**
    **Conjunction notice:** This theorem is a 4-way `And.intro` bundle extending `spine_bundle`
    with `zeitlin_separatingWitness` and `hZ.commutator_restriction`. Because it wraps the
    independent bridges of `Chain.unification_bundle` and `LaterBridges`, no honest
    single-conclusion chain consumes all of its hypotheses simultaneously.

    For genuine single-conclusion cross-domain chains, see `Unification.Interlock.cut_clock_interlock`
    and `Unification.InterlockChains`. -/
theorem spine_zeitlin_bundle
    {n : ℕ} (hn : 2 ≤ n) {Obs : Type*} (α β : ℝ)
    {Cell State Shadow M : Type*} {d : ℕ} (hd : 3 ≤ d)
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    (M_reg : Landauer.MemoryRegistrarModel Cell)
    {m : ℕ} {flow : Hinge.Flow Cell} (hZ : Hinge.H1_zeitlin m flow)
    (htriad : Triads.witnessK ⊆ flow.trunc.K)
    {flows : ℕ → Hinge.Flow Cell} (ladder : Hinge.ReynoldsLadder flows)
    (s : Geometry.Region M d) (l : Geometry.Pencils s)
    (hClausiusBits : ∀ x u, Jacobson.IsNull u →
      l.deltaQ x u = (Chain.horizonRegistrar l x).minHeat (Chain.horizonBits l x u))
    {system : Hinge.IntelligentSystem Cell State Shadow} (h2 : Hinge.H2 system)
    (X : Type*) [MetricSpace X] :
    let h1 := hZ.toH1 htriad
    type_of% (Chain.unification_bundle (Obs := Obs) hn α β hd M_reg h1 ladder s l hClausiusBits h2) ∧
      LaterBridges h1 M_reg X ∧
      InfiniteWhole.HasSeparatingWitness (InfiniteWhole.zeitlinLaw (2 * m)) ∧
      type_of% (hZ.commutator_restriction) := by
  obtain ⟨chain, later⟩ := spine_bundle (Obs := Obs) hn α β hd M_reg (hZ.toH1 htriad)
    ladder s l hClausiusBits h2 X
  exact ⟨chain, later, zeitlin_separatingWitness hZ, hZ.commutator_restriction⟩

@[deprecated spine_zeitlin_bundle (since := "v0.4")]
alias spine_zeitlin := spine_zeitlin_bundle

/-- **Demoted conjunction bundle (`spine_of_coherent_bundle`):**
    **Conjunction notice:** This theorem projects `H2Coherent` to `H2` via
    `Hinge.h2coherent_implies_h2` and returns the full `spine_bundle` conjunction
    (`Chain.unification_bundle ∧ LaterBridges`). No honest single-conclusion chain consumes all of
    the independent bridges bundled here simultaneously.

    For genuine single-conclusion cross-domain chains, see `Unification.Interlock.cut_clock_interlock`
    and `Unification.InterlockChains`. -/
theorem spine_of_coherent_bundle
    {n : ℕ} (hn : 2 ≤ n) {Obs : Type*} (α β : ℝ)
    {Cell State Shadow B K M : Type*} {d : ℕ} (hd : 3 ≤ d)
    [PseudoMetricSpace State] [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Shadow] [Module ℝ Shadow] [Module.Finite ℝ Shadow]
    [Fintype B] [Nonempty B] [DecidableEq B]
    [Fintype K] [Nonempty K] [DecidableEq K]
    (M_reg : Landauer.MemoryRegistrarModel Cell)
    {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
    {flows : ℕ → Hinge.Flow Cell} (ladder : Hinge.ReynoldsLadder flows)
    (s : Geometry.Region M d) (l : Geometry.Pencils s)
    (hClausiusBits : ∀ x u, Jacobson.IsNull u →
      l.deltaQ x u = (Chain.horizonRegistrar l x).minHeat (Chain.horizonBits l x u))
    {system : Hinge.IntelligentSystem Cell State Shadow}
    (hc : Hinge.H2Coherent system B K)
    (X : Type*) [MetricSpace X] :
    type_of% (Chain.unification_bundle (Obs := Obs) hn α β hd M_reg h1 ladder s l hClausiusBits
        (Hinge.h2coherent_implies_h2 hc)) ∧
      LaterBridges h1 M_reg X :=
  spine_bundle hn α β hd M_reg h1 ladder s l hClausiusBits (Hinge.h2coherent_implies_h2 hc) X

@[deprecated spine_of_coherent_bundle (since := "v0.4")]
alias spine_of_coherent := spine_of_coherent_bundle

end Unification.Spine

#print axioms Unification.Spine.alignment_coordinates
#print axioms Unification.Spine.alignment_resolution
#print axioms Unification.Spine.channel_resolution
#print axioms Unification.Spine.phase_resolution
#print axioms Unification.Spine.tree_obstruction
#print axioms Unification.Spine.tree_link_bound
#print axioms Unification.Spine.tree_resolution
#print axioms Unification.Spine.network_resolution
#print axioms Unification.Spine.oscillator_resolution
#print axioms Unification.Spine.turbulent_record_exceeds_horizon
#print axioms Unification.Spine.turbulent_record_exceeds_kerrNewman
#print axioms Unification.Spine.turbulent_truncation_in_continuum
#print axioms Unification.Spine.laterBridges_bundle
#print axioms Unification.Spine.spine_bundle
#print axioms Unification.Spine.zeitlin_separatingWitness
#print axioms Unification.Spine.zeitlin_metatime
#print axioms Unification.Spine.spine_zeitlin_bundle
#print axioms Unification.Spine.zeitlin_borderRank_ge
#print axioms Unification.Spine.zeitlin_registration
#print axioms Unification.Spine.zeitlin_wholesSync
#print axioms Unification.Spine.spine_of_coherent_bundle
