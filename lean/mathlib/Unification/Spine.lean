import Unification.Chain
import Unification.Quantum
import Unification.InfiniteWhole
import Unification.Metatime
import Unification.Collapse
import Unification.BlackHole
import Unification.Primes

/-!
# The spine: `Chain.unification` extended by the later bridges

`Chain.unification` conjoins four bridges (no central clock, the turbulent whole,
Einstein's equation from registration heat, the code layer) under P, H1, H2 and the
named principles. The library has since proved more from the same hypotheses:
quantum description (`Quantum`), the continuum's lack of any finite record
(`InfiniteWhole`), the necessity of metatime (`Metatime`), the collapse reading
(`Collapse`), black-hole thermodynamics at the Landauer bound (`BlackHole`) and the
primes as a code (`Primes`). This file adds them to the spine.

What is shared, and what is not:

* `quantum`, `continuum`, `metatime`, `collapse` and `horizonRecord` are all driven by the
  same turbulent `flow` and the same `h1 : Hinge.H1 flow` that drive bridge 2 of
  `Chain.unification`: the quantum laws hold for that flow's own Navier–Stokes slices, its
  own Fourier truncation sits inside the continuum law that has no finite record, its own
  Kolmogorov record bounds the metatime write-time and the horizon cost.
* `continuumHeat` prices the continuum in the same registrar `M_reg` as bridge 2.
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
      BlackHole.massEnergy pc M / 2 < reg.recordHeat flow.record :=
  (BlackHole.horizon_capacity_cap pc hM reg hTemp flow.record).1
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
  /-- (10) Hawking evaporation runs exactly at the Landauer bound, one `k T_H ln 2` per
  horizon bit (`BlackHole.evaporation_at_landauer_bound`). Independent of the flow. -/
  evaporation : ∀ (pc : BlackHole.PhysicalConstants) {M : ℝ} (hM : 0 < M),
    type_of% (BlackHole.evaporation_at_landauer_bound pc hM)
  /-- (11) Counting as a code (`Primes.primes_bridge`): unique factorisation as an
  infinite-dimensional code with a rate-independent shadow, the Riemann gas, and the
  matrix Euler product over closed walks. Independent of the flow. -/
  primes : ∀ {β : ℝ} (hβ : 1 < β) (Mp : Landauer.MemoryRegistrarModel Nat.Primes)
    (S : Finset Nat.Primes) {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (u : Clocks.ClockShift V ℝ) {k : ℕ} (hk : 0 < k),
    type_of% (Primes.primes_bridge hβ Mp S A u hk)

/-- The later bridges hold for every H1 flow and registrar. -/
theorem laterBridges {Cell : Type*} {flow : Hinge.Flow Cell} (h1 : Hinge.H1 flow)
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

/-- **The spine.** Under the hypotheses of `Chain.unification` (P through the registrar,
H1, H2, the named principles), the four bridges of `Chain.unification` hold together with
the later bridges (5)–(11) for the same turbulent flow and the same registrar. -/
theorem spine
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
    type_of% (Chain.unification (Obs := Obs) hn α β hd M_reg h1 ladder s l hClausiusBits h2) ∧
      LaterBridges h1 M_reg X :=
  ⟨Chain.unification hn α β hd M_reg h1 ladder s l hClausiusBits h2, laterBridges h1 M_reg X⟩

end Unification.Spine

#print axioms Unification.Spine.turbulent_record_exceeds_horizon
#print axioms Unification.Spine.turbulent_truncation_in_continuum
#print axioms Unification.Spine.laterBridges
#print axioms Unification.Spine.spine
