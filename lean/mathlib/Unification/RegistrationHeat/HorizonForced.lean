import Unification.RegistrationHeat.CutEntropy
import Unification.RegistrationHeat.HorizonCollapse
import Unification.RegistrationHeat.LostCapacity
import Unification.RegistrationHeat.FoldThermo
import Unification.RegistrationHeat.AlignmentThreshold

/-!
# At a horizon: forced registrations, lost capacity and the entropy of the cut, on one whole

Section AG of `docs/archive/REGISTRATION_HEAT_LOG.md`. Premise 24 (author, 19 December 2026): "Light
has no clock rate. It is a non-interacting oscillator in every way except gravity. Gravity does not
influence anything hard enough to force a registration, except at an event horizon." With premise 18
(at a horizon the exchange causes a dimensional collapse to a measurement, and the result is an
area) and premise 6 (the inside count runs on while the outside count stops).

Three numbers were computed in three separate models and found equal for maximally entangled
links, with no theorem linking them: (i) the registrations **forced** on every finite record that
reads a one-way-forever inflow (section P, `HorizonCollapse.horizon_links_count_ge`:
`t · |Y| · log₂ |S|` less the memory); (ii) the outside's **lost capacity** for the energy that
crossed (section AC, `LostCapacity.lostCapacity_eq`); (iii) the **entropy of the cut** (section Z,
`CutEntropy.cut_entropy`). This file puts all three on one history and proves how they are related.

**The model.** Every link end is a copy of one mode (section P (b): exchange conserves energy only
between modes with one energy function, `ExchangeSpace.exchange_conserves_iff`), with energies
`E : S → ℝ`. A link is a pure pair `ψ` (rows: the end that crosses). The cut's own state for a link
end at inverse temperature `β` is `gibbs E β` (section Y); its own generator is
`K_β = β H + ln Z(β)` (`FoldThermo.modHam_gibbs`) and its KMS period is `β`
(`FoldThermo.kms_period_iff`). The **unfolded** state `gibbs E 0` (fold 1: no distinguishable
states; one symmetric state on the hot side) is the reference. Per crossing of a link whose
crossing end has state `σ`:

* forced (P), in nats: `ln |S|`, the count of the contents the record must be able to hold;
* lost capacity (AC), in nats: `⟨K_β⟩_σ`, the energy that crossed measured from the zero the cut's
  own state fixes (`k_B T ⟨K_β⟩_σ = ⟨H⟩_σ − F_β`), divided by `k_B T`
  (`capacity_eq_lostCapacity`, `capacity_eq_heat_above_free_energy`);
* entropy of the cut (Z), in nats: `S(σ)`, the link's entanglement (`cut_entropy`).

**§1. The chain, per crossing.** `forced_eq_entropy_add_info`: `ln |S| = S(σ) + D(σ ‖ ρ₀)`, the
second term being section Y's information `I(σ)` (`FoldThermo.info_eq_relEnt`);
`capacity_eq_entropy_add_relEnt`: `⟨K_β⟩_σ = S(σ) + D(σ ‖ ρ_β)` (section T's first law). So
forced `≥` entropy (equality iff `σ = ρ₀`: the link is maximally entangled) and capacity `≥`
entropy (equality iff `σ = ρ_β`). Forced against capacity has no fixed order:
`forced_sub_capacity` gives `D(σ ‖ ρ₀) − D(σ ‖ ρ_β)`, and `capacity_gt_forced`,
`capacity_lt_forced` are witnesses of both signs. At the unfolded reference capacity **is** forced
for every crossing (`capacity_unfolded`); for crossings in the cut's own state forced exceeds
capacity by exactly the information `I(ρ_β)` (`forced_sub_capacity_equilibrium`). All three agree
exactly when `σ = ρ₀ = ρ_β` (`all_three_eq_iff`).

**§2. One history.** `crossGraph`: links `Fin N × Y`; at stage `t` the links of steps `k < t`
have one end beyond the cut. `outside_entropy`: the outside's entropy is the sum of the crossed
ends' entropies. `history_forced`, `history_capacity`, `history_unfolded`: the chain summed.
`horizon_whole`: every finite record that keeps what crosses (section P) has count at least the
cut's entropy gain plus the crossings' information, in bits, less its memory.

**§3. Whose record (premise 6).** `outside_kraus_blind`: any instrument acting beyond the cut
(a registration, a bath, a unitary) leaves the outside's state unchanged; `outside_sees_entropy`:
the outside's state is the same whether or not a record beyond made the forced registrations,
and its entropy is the cut's.

**§4. "Not hard enough, except at a horizon" (premise 24).** `threshold_unfolded`: at the unfolded
reference the energy that crosses pays exactly the floor price of the forced bits.
`forced_alignment`, `no_hot_horizon_record`: joined to section X under its named hypothesis
`CoherentSupply`, a one-way cut forces payable labels at a rate fixed by the forced count, and a
supply that never pays a bit cannot carry a record that keeps what crosses.

**§5. Area.** `area_routes_gap`, `area_routes_agree_iff`: an area statement in capacity and one in
the cut's entropy differ by `a Σ D(σ_l ‖ ρ_β)/ln 2`; they are one statement exactly when every
crossing is in the cut's state; at the unfolded reference, exactly when every crossed link is
maximally entangled (`maxEnt_iff`).

Rung: finite cuts and a finite history. The ontology's modes are infinite-dimensional.
-/

namespace Unification.RegistrationCore.HorizonForced

open MeasurementAsErasure Matrix Finset
open Unification.RegistrationCore.ModularFlow (Faithful modHam)
open Unification.RegistrationCore.EntropyFirstLaw (modEnergy relEnt_eq relEnt_nonneg
  ker_of_faithful entropy_eq_modEnergy)
open Unification.RegistrationCore.FoldThermo (gibbs gibbs_faithful partition weight energy
  modEnergy_gibbs unfolded info info_eq_relEnt gibbs_eq_unfolded_iff)
open Unification.EntanglementSharedStructure (IsPureState reducedLeft)

noncomputable section

/-! ## §1. The chain, per crossing -/

section PerCrossing

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (E : S → ℝ)

omit [DecidableEq S] [Nonempty S] in
/-- The unfolded state's partition function is the number of states. -/
theorem partition_zero : partition E 0 = Fintype.card S := by
  simp [partition, weight]

/-- **THEOREM** (the unfolded generator is a constant). Every state `σ` has modular energy
`ln |S|` measured by the unfolded state's generator: at `β = 0` the cut's own energy is a count of
states. -/
theorem modEnergy_unfolded (σ : DensityMatrix S) :
    modEnergy (unfolded E) σ = Real.log (Fintype.card S) := by
  rw [modEnergy_gibbs, partition_zero]; ring

/-- `S(ρ₀) = ln |S|`. -/
theorem entropy_unfolded : vonNeumannEntropy (unfolded E) = Real.log (Fintype.card S) := by
  rw [entropy_eq_modEnergy, modEnergy_unfolded]

/-- **THEOREM** (forced = entropy + information). `ln |S| = S(σ) + D(σ ‖ ρ₀)`: the forced count of
a crossing, in nats, is the entropy it adds to the cut plus the information `I(σ) = D(σ ‖ ρ₀)`
(section Y, `info_eq_relEnt`) that the crossing end carried. -/
theorem forced_eq_entropy_add_info (σ : DensityMatrix S) :
    Real.log (Fintype.card S) = vonNeumannEntropy σ + quantumRelEnt σ (unfolded E) := by
  rw [relEnt_eq, modEnergy_unfolded]; ring

/-- The same with section Y's `info`. -/
theorem forced_eq_entropy_add_info' (σ : DensityMatrix S) :
    Real.log (Fintype.card S) = vonNeumannEntropy σ + info E σ := by
  rw [info_eq_relEnt]; exact forced_eq_entropy_add_info E σ

/-- **THEOREM**. The entropy a crossing adds is at most the forced count: `S(σ) ≤ ln |S|`. -/
theorem entropy_le_forced (σ : DensityMatrix S) :
    vonNeumannEntropy σ ≤ Real.log (Fintype.card S) := by
  have := relEnt_nonneg (gibbs_faithful (fun _ : S => (0 : ℝ)) 0) σ
  rw [forced_eq_entropy_add_info (fun _ : S => (0 : ℝ)) σ]; linarith

/-- **THEOREM** (equality case). `S(σ) = ln |S|` exactly when `σ` is the unfolded state. -/
theorem entropy_eq_forced_iff (σ : DensityMatrix S) :
    vonNeumannEntropy σ = Real.log (Fintype.card S) ↔ σ = unfolded E := by
  rw [forced_eq_entropy_add_info E σ,
    ← (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful (gibbs_faithful E 0) σ)).2]
  constructor <;> intro h <;> linarith

/-- **THEOREM** (capacity = entropy + relative entropy; section T's first law). Measured by the
cut's own generator at `β`, the modular energy of the crossing end is the entropy it adds plus
`D(σ ‖ ρ_β)`. -/
theorem capacity_eq_entropy_add_relEnt (β : ℝ) (σ : DensityMatrix S) :
    modEnergy (gibbs E β) σ = vonNeumannEntropy σ + quantumRelEnt σ (gibbs E β) := by
  rw [relEnt_eq]; ring

/-- **THEOREM**. The entropy a crossing adds is at most its capacity. -/
theorem entropy_le_capacity (β : ℝ) (σ : DensityMatrix S) :
    vonNeumannEntropy σ ≤ modEnergy (gibbs E β) σ := by
  have := relEnt_nonneg (gibbs_faithful E β) σ
  rw [capacity_eq_entropy_add_relEnt E β σ]; linarith

/-- **THEOREM** (equality case). Capacity = entropy exactly when the crossing end is in the cut's
own state `ρ_β`. -/
theorem capacity_eq_entropy_iff (β : ℝ) (σ : DensityMatrix S) :
    modEnergy (gibbs E β) σ = vonNeumannEntropy σ ↔ σ = gibbs E β := by
  rw [capacity_eq_entropy_add_relEnt E β σ,
    ← (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful (gibbs_faithful E β) σ)).2]
  constructor <;> intro h <;> linarith

/-- The capacity in nats is nonnegative. -/
theorem capacity_nonneg (β : ℝ) (σ : DensityMatrix S) : 0 ≤ modEnergy (gibbs E β) σ :=
  (Unification.EntanglementSharedStructure.vonNeumannEntropy_nonneg σ).trans
    (entropy_le_capacity E β σ)

/-- **THEOREM** (forced against capacity). `ln |S| − ⟨K_β⟩_σ = D(σ ‖ ρ₀) − D(σ ‖ ρ_β)`. Either
sign occurs (`capacity_gt_forced`, `capacity_lt_forced`). -/
theorem forced_sub_capacity (β : ℝ) (σ : DensityMatrix S) :
    Real.log (Fintype.card S) - modEnergy (gibbs E β) σ =
      quantumRelEnt σ (unfolded E) - quantumRelEnt σ (gibbs E β) := by
  rw [forced_eq_entropy_add_info E σ, capacity_eq_entropy_add_relEnt E β σ]; ring

/-- **THEOREM** (at the unfolded reference, capacity is the forced count). For every crossing state,
`⟨K_0⟩_σ = ln |S|`. -/
theorem capacity_unfolded (σ : DensityMatrix S) :
    modEnergy (gibbs E 0) σ = Real.log (Fintype.card S) :=
  modEnergy_unfolded E σ

/-- **THEOREM** (crossings in the cut's own state). If the crossing end is in the cut's state `ρ_β`,
forced exceeds capacity by exactly the information `I(ρ_β)` of that state (section Y), which is
nonnegative and zero exactly when `β = 0` or the energy does not distinguish states. -/
theorem forced_sub_capacity_equilibrium (β : ℝ) :
    Real.log (Fintype.card S) - modEnergy (gibbs E β) (gibbs E β) = info E (gibbs E β) ∧
      0 ≤ info E (gibbs E β) ∧
      (info E (gibbs E β) = 0 ↔ β = 0 ∨ ∀ c d, E c = E d) := by
  refine ⟨?_, ?_, FoldThermo.info_eq_zero_iff E β⟩
  · rw [forced_sub_capacity, info_eq_relEnt,
      (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful (gibbs_faithful E β) _)).2.2 rfl]
    ring
  · rw [info_eq_relEnt]; exact relEnt_nonneg (gibbs_faithful E 0) _

/-- **THEOREM** (all three agree). Forced = capacity = entropy for a crossing exactly when the
crossing end is unfolded and the cut's state is unfolded. -/
theorem all_three_eq_iff (β : ℝ) (σ : DensityMatrix S) :
    (vonNeumannEntropy σ = Real.log (Fintype.card S) ∧
        modEnergy (gibbs E β) σ = vonNeumannEntropy σ) ↔
      σ = unfolded E ∧ gibbs E β = unfolded E := by
  rw [entropy_eq_forced_iff E σ, capacity_eq_entropy_iff E β σ]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h1.trans h2.symm⟩

/-- **THEOREM** (the capacity is AC's lost capacity). For any `k_B, T > 0`, the lost capacity of the
heat `k_B T ⟨K_β⟩_σ` is `⟨K_β⟩_σ / ln 2` bits. -/
theorem capacity_eq_lostCapacity {kB T : ℝ} (hk : 0 < kB) (hT : 0 < T) (β : ℝ)
    (σ : DensityMatrix S) :
    LostCapacity.lostCapacity kB T (kB * T * modEnergy (gibbs E β) σ) =
      modEnergy (gibbs E β) σ / Real.log 2 := by
  rw [LostCapacity.lostCapacity_eq hk hT
    (mul_nonneg (mul_pos hk hT).le (capacity_nonneg E β σ)), LostCapacity.floorPrice]
  have := (mul_pos hk hT).ne'
  have := (Real.log_pos one_lt_two).ne'
  field_simp

/-- **THEOREM** (what the capacity counts). For `β > 0`, with `k_B = 1` and the cut's temperature
`T = 1/β`: `T ⟨K_β⟩_σ = ⟨H⟩_σ − F_β`, the energy of the crossing end above the cut's free energy
`F_β = −T ln Z(β)`. -/
theorem capacity_eq_heat_above_free_energy {β : ℝ} (hβ : 0 < β) (σ : DensityMatrix S) :
    (1 / β) * modEnergy (gibbs E β) σ =
      energy E σ - (-(1 / β) * Real.log (partition E β)) := by
  rw [modEnergy_gibbs]
  field_simp
  ring

/-- **THEOREM** (the bits of the chain, in AC's ledger). For `β > 0`, the lost capacity at the
cut's temperature `1/β` of the energy above the free energy is `⟨K_β⟩_σ / ln 2`. -/
theorem capacity_bits_at_temperature {β : ℝ} (hβ : 0 < β) (σ : DensityMatrix S) :
    LostCapacity.lostCapacity 1 (1 / β) (energy E σ - (-(1 / β) * Real.log (partition E β))) =
      modEnergy (gibbs E β) σ / Real.log 2 := by
  have h := capacity_eq_lostCapacity E one_pos (one_div_pos.2 hβ) β σ
  rw [one_mul] at h
  rw [← capacity_eq_heat_above_free_energy E hβ σ]
  exact h

/-- **THEOREM** (counting against weighting). P's forced count counts the contents a record must be
able to hold; a record that reads the crossing end in a basis (blocks `blk`) sees labels whose
entropy is that of the pinched state. The three are ordered: `S(σ) ≤ S(Pσ) ≤ ln |S|`, the first gap
being exactly `D(σ ‖ Pσ)` (`vonNeumann_pinch_sub_eq_relEnt`), and zero exactly when `σ` is
block-diagonal for the reading (`vonNeumann_pinch_eq_iff`). -/
theorem label_entropy_chain {β' : Type*} [Fintype β'] [DecidableEq β'] (blk : S → β')
    (σ : DensityMatrix S) :
    vonNeumannEntropy σ ≤ vonNeumannEntropy (pinchDensity blk σ) ∧
      vonNeumannEntropy (pinchDensity blk σ) ≤ Real.log (Fintype.card S) ∧
      vonNeumannEntropy (pinchDensity blk σ) - vonNeumannEntropy σ =
        quantumRelEnt σ (pinchDensity blk σ) ∧
      (vonNeumannEntropy (pinchDensity blk σ) = vonNeumannEntropy σ ↔ IsBlockDiagonal blk σ.mat) :=
  ⟨vonNeumann_pinch_ge blk σ, entropy_le_forced (pinchDensity blk σ),
    vonNeumann_pinch_sub_eq_relEnt blk σ, vonNeumann_pinch_eq_iff blk σ⟩

end PerCrossing

/-! ### Witnesses: a product link, and both orders of forced and capacity -/

section Witness

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The product link `|c⟩|c⟩`: both ends in the state `c`, no entanglement. -/
def basisLink (c : S) : Matrix S S ℂ :=
  diagonal fun d => (((if d = c then 1 else 0 : ℝ)) : ℂ)

theorem basisLink_mul (c : S) : basisLink c * (basisLink c)ᴴ = basisLink c := by
  ext i j
  by_cases h : i = j
  · subst h; by_cases hc : i = c <;> simp [basisLink, diagonal_conjTranspose, hc]
  · simp [basisLink, diagonal_conjTranspose, h]

theorem basisLink_pure (c : S) : IsPureState (basisLink c) := by
  unfold IsPureState
  rw [basisLink_mul, basisLink, trace_diagonal, Finset.sum_eq_single c] <;> simp_all

/-- The crossing end of the product link. -/
def basisEnd (c : S) : DensityMatrix S := reducedLeft (basisLink c) (basisLink_pure c)

theorem basisEnd_mat (c : S) : (basisEnd c).mat = basisLink c := by
  rw [basisEnd, Unification.EntanglementSharedStructure.reducedLeft_mat, basisLink_mul]

/-- **THEOREM**. A product link adds no entropy to the cut when it crosses. -/
theorem basisEnd_entropy (c : S) : vonNeumannEntropy (basisEnd c) = 0 := by
  have hH : (diagonal fun d => (((if d = c then 1 else 0 : ℝ)) : ℂ)).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro _; exact Complex.conj_ofReal _
  rw [vonNeumannEntropy_eq_specEntropy, specEntropy_congr _ hH (basisEnd_mat c),
    specEntropy_diagonal]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases h : d = c <;> simp [h]

/-- **THEOREM** (strictness: forced > entropy). With at least two states, a product link's crossing
forces `ln |S| > 0` nats and adds no entropy. -/
theorem forced_gt_entropy (hS : 2 ≤ Fintype.card S) (c : S) :
    vonNeumannEntropy (basisEnd c) < Real.log (Fintype.card S) := by
  rw [basisEnd_entropy]
  exact Real.log_pos (by exact_mod_cast hS)

/-- The energy of the product link's crossing end is `E c`. -/
theorem energy_basisEnd (E : S → ℝ) (c : S) :
    FoldThermo.energy E (basisEnd c) = E c := by
  rw [FoldThermo.energy, basisEnd_mat, basisLink, FoldThermo.ham, diagonal_mul_diagonal,
    trace_diagonal, Finset.sum_eq_single c]
  · simp
  · intro d _ hd; simp [hd]
  · simp

/-- One link end with two states and energies `0` (`false`) and `1` (`true`). -/
def boolE : Bool → ℝ := fun b => if b then 1 else 0

theorem partition_boolE (β : ℝ) : partition boolE β = Real.exp (-β) + 1 := by
  simp [partition, weight, boolE]

/-- **THEOREM** (witness: capacity > forced). At any `β > 0`, the crossing of the product link in the
excited state carries capacity `ln (1 + e^β) > ln 2`, the forced count. -/
theorem capacity_gt_forced {β : ℝ} (hβ : 0 < β) :
    Real.log (Fintype.card Bool) < modEnergy (gibbs boolE β) (basisEnd true) := by
  rw [modEnergy_gibbs, energy_basisEnd, partition_boolE, Fintype.card_bool]
  have he : Real.log (Real.exp β) = β := Real.log_exp β
  have h1 : β * boolE true + Real.log (Real.exp (-β) + 1) = Real.log (1 + Real.exp β) := by
    rw [show boolE true = 1 from rfl, mul_one]
    conv_lhs => rw [← he]
    rw [← Real.log_mul (Real.exp_pos β).ne' (by positivity)]
    congr 1
    rw [mul_add, ← Real.exp_add]; simp
  rw [h1]
  exact Real.log_lt_log (by norm_num) (by push_cast; linarith [Real.one_lt_exp_iff.2 hβ])

/-- **THEOREM** (witness: capacity < forced). At any `β > 0`, the crossing of the product link in the
ground state carries capacity `ln (1 + e^{−β}) < ln 2`. -/
theorem capacity_lt_forced {β : ℝ} (hβ : 0 < β) :
    modEnergy (gibbs boolE β) (basisEnd false) < Real.log (Fintype.card Bool) := by
  rw [modEnergy_gibbs, energy_basisEnd, partition_boolE, Fintype.card_bool]
  rw [show boolE false = 0 from rfl, mul_zero, zero_add]
  have : Real.exp (-β) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact Real.log_lt_log (by positivity) (by push_cast; linarith)

end Witness

/-! ## §2. One history: the exchange, the inflow and the three counts -/

section History

open CutEntropy TimeFromReversibleWhole HorizonCollapse

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **The exchange at stage `t`.** Links `Fin N × Y`: `|Y|` links cross at each of `N` steps. Site
`true` is outside the cut, site `false` beyond it; sites carry modes and have no position. The
staying end (`true`) of link `(k, y)` is outside throughout; its crossing end (`false`) is outside
until step `k` and beyond from stage `k + 1` on: at stage `t` it has crossed exactly when `k < t`.
What has crossed does not come back. -/
def crossGraph (Y : Type*) (N t : ℕ) : ExchangeGraph Bool (Fin N × Y) :=
  ⟨fun l b => b || decide (t ≤ l.1.val)⟩

/-- The links whose crossing end is beyond the cut at stage `t`. -/
def crossed (Y : Type*) [Fintype Y] (N t : ℕ) : Finset (Fin N × Y) :=
  univ.filter fun l => l.1.val < t

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}

omit [DecidableEq Y] in
theorem cutLinks_crossGraph (t : ℕ) :
    (crossGraph Y N t).cutLinks {true} = crossed Y N t := by
  ext l
  simp [ExchangeGraph.cutLinks, crossGraph, crossed]

omit [DecidableEq Y] in
theorem card_crossed {t : ℕ} (ht : t ≤ N) : (crossed Y N t).card = t * Fintype.card Y := by
  have h : crossed Y N t = (univ.filter fun k : Fin N => k.val < t) ×ˢ (univ : Finset Y) := by
    ext l; simp [crossed]
  rw [h, Finset.card_product, Fin.card_filter_val_lt, Finset.card_univ, min_eq_right ht]

omit [DecidableEq Y] in
theorem crossed_mono {p q : ℕ} (hpq : p ≤ q) : crossed Y N p ⊆ crossed Y N q := by
  intro l hl
  simp only [crossed, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  omega

variable (E : S → ℝ) (ψ : Fin N × Y → Matrix S S ℂ) (hψ : ∀ l, IsPureState (ψ l))

/-- The state of link `l`'s crossing end (rows of `ψ l`). -/
def crossEnd (l : Fin N × Y) : DensityMatrix S := reducedLeft (ψ l) (hψ l)

omit [Nonempty S] [Fintype Y] [DecidableEq Y] in
/-- The crossing end's entropy is the link's entanglement. -/
theorem crossEnd_entropy (l : Fin N × Y) :
    vonNeumannEntropy (crossEnd ψ hψ l) = linkEntropy (ψ l) := rfl

/-- **The entropy of the cut** at stage `t` (section Z): the outside's reduced state's entropy. -/
def entropyNats (t : ℕ) : ℝ := vonNeumannEntropy ((crossGraph Y N t).reduced {true} ψ hψ)

/-- **The forced count** at stage `t` (section P), in nats: `ln |S|` per crossed link. -/
def forcedNats (S Y : Type*) [Fintype S] [Fintype Y] (N t : ℕ) : ℝ :=
  (crossed Y N t).card * Real.log (Fintype.card S)

/-- **The lost capacity** at stage `t` (section AC), in nats: the crossed ends' modular energy,
measured by the cut's own generator at `β`. -/
def capacityNats (β : ℝ) (t : ℕ) : ℝ :=
  ∑ l ∈ crossed Y N t, modEnergy (gibbs E β) (crossEnd ψ hψ l)

omit [Nonempty S] in
/-- **THEOREM** (the entropy of the cut is the crossings' entanglement; `cut_entropy`). -/
theorem outside_entropy (t : ℕ) :
    entropyNats ψ hψ t = ∑ l ∈ crossed Y N t, vonNeumannEntropy (crossEnd ψ hψ l) := by
  rw [entropyNats, ExchangeGraph.cut_entropy, cutLinks_crossGraph]; rfl

omit [Nonempty S] in
/-- Before anything crosses, the outside holds both ends of every link: entropy `0`. -/
theorem entropyNats_zero : entropyNats ψ hψ 0 = 0 := by
  rw [outside_entropy]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [crossed] at hl

omit [Nonempty S] in
/-- **THEOREM** (the second law of a one-way cut, `second_law_of_one_way`). -/
theorem entropyNats_mono {p q : ℕ} (hpq : p ≤ q) : entropyNats ψ hψ p ≤ entropyNats ψ hψ q :=
  ExchangeGraph.second_law_of_one_way {true} (fun t => crossGraph Y N t)
    (fun t => by rw [cutLinks_crossGraph, cutLinks_crossGraph]; exact crossed_mono (by omega))
    ψ hψ hpq

/-- **THEOREM** (forced = entropy + information, along the history). -/
theorem history_forced (t : ℕ) :
    forcedNats S Y N t =
      entropyNats ψ hψ t + ∑ l ∈ crossed Y N t, quantumRelEnt (crossEnd ψ hψ l) (unfolded E) := by
  rw [outside_entropy, ← Finset.sum_add_distrib, forcedNats, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun l _ => forced_eq_entropy_add_info E _

/-- **THEOREM** (capacity = entropy + relative entropy, along the history). -/
theorem history_capacity (β : ℝ) (t : ℕ) :
    capacityNats E ψ hψ β t =
      entropyNats ψ hψ t + ∑ l ∈ crossed Y N t, quantumRelEnt (crossEnd ψ hψ l) (gibbs E β) := by
  rw [outside_entropy, ← Finset.sum_add_distrib, capacityNats]
  exact Finset.sum_congr rfl fun l _ => capacity_eq_entropy_add_relEnt E β _

omit [DecidableEq Y] in
/-- **THEOREM** (at the unfolded reference the lost capacity is the forced count, exactly). -/
theorem history_unfolded (t : ℕ) : capacityNats E ψ hψ 0 t = forcedNats S Y N t := by
  rw [capacityNats, forcedNats, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun l _ => capacity_unfolded E _

/-- **THEOREM**. Along the history, entropy `≤` forced and entropy `≤` capacity. -/
theorem history_le (β : ℝ) (t : ℕ) :
    entropyNats ψ hψ t ≤ forcedNats S Y N t ∧ entropyNats ψ hψ t ≤ capacityNats E ψ hψ β t := by
  rw [history_forced E ψ hψ, history_capacity E ψ hψ]
  constructor
  · linarith [Finset.sum_nonneg fun l (_ : l ∈ crossed Y N t) =>
      relEnt_nonneg (gibbs_faithful E 0) (crossEnd ψ hψ l)]
  · linarith [Finset.sum_nonneg fun l (_ : l ∈ crossed Y N t) =>
      relEnt_nonneg (gibbs_faithful E β) (crossEnd ψ hψ l)]

omit [Fintype Y] [DecidableEq Y] in
/-- **THEOREM** (maximal entanglement). A crossing end is unfolded exactly when its link carries the
maximal entanglement `ln |S|`. -/
theorem maxEnt_iff (l : Fin N × Y) :
    crossEnd ψ hψ l = unfolded E ↔ linkEntropy (ψ l) = Real.log (Fintype.card S) := by
  rw [← crossEnd_entropy, entropy_eq_forced_iff E]

/-- **THEOREM** (equality case: entropy = forced). Exactly when every crossed link is maximally
entangled. -/
theorem history_entropy_eq_forced_iff (t : ℕ) :
    entropyNats ψ hψ t = forcedNats S Y N t ↔
      ∀ l ∈ crossed Y N t, linkEntropy (ψ l) = Real.log (Fintype.card S) := by
  rw [history_forced (fun _ : S => (0 : ℝ)) ψ hψ]
  have h0 : ∀ l ∈ crossed Y N t, 0 ≤ quantumRelEnt (crossEnd ψ hψ l) (unfolded (fun _ : S => (0 : ℝ))) :=
    fun l _ => relEnt_nonneg (gibbs_faithful (fun _ : S => (0 : ℝ)) 0) _
  rw [show (entropyNats ψ hψ t = entropyNats ψ hψ t + _ ↔ _ = (0 : ℝ)) from
    ⟨fun h => by linarith, fun h => by linarith⟩, Finset.sum_eq_zero_iff_of_nonneg h0]
  refine forall₂_congr fun l _ => ?_
  rw [← maxEnt_iff (fun _ : S => (0 : ℝ)),
    (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful (gibbs_faithful (fun _ : S => (0 : ℝ)) 0) _)).2]

/-- **THEOREM** (equality case: entropy = capacity). Exactly when every crossed end is in the cut's
own state `ρ_β`. -/
theorem history_capacity_eq_entropy_iff (β : ℝ) (t : ℕ) :
    capacityNats E ψ hψ β t = entropyNats ψ hψ t ↔
      ∀ l ∈ crossed Y N t, crossEnd ψ hψ l = gibbs E β := by
  rw [history_capacity E ψ hψ]
  have h0 : ∀ l ∈ crossed Y N t, 0 ≤ quantumRelEnt (crossEnd ψ hψ l) (gibbs E β) :=
    fun l _ => relEnt_nonneg (gibbs_faithful E β) _
  rw [show (entropyNats ψ hψ t + _ = entropyNats ψ hψ t ↔ _ = (0 : ℝ)) from
    ⟨fun h => by linarith, fun h => by linarith⟩, Finset.sum_eq_zero_iff_of_nonneg h0]
  refine forall₂_congr fun l _ => ?_
  rw [(quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful (gibbs_faithful E β) _)).2]

omit [DecidableEq S] [Nonempty S] [DecidableEq Y] in
/-- Section P's forced bits `t · |Y| · log₂ |S|` are the forced nats over `ln 2`, for `t ≤ N`. -/
theorem forced_bits_eq {t : ℕ} (ht : t ≤ N) :
    (t : ℝ) * (Fintype.card Y * Real.logb 2 (Fintype.card S)) = forcedNats S Y N t / Real.log 2 := by
  rw [forcedNats, card_crossed ht, Real.logb]
  push_cast; ring

/-- **THEOREM** (the three counts on one whole). Let a record of any finite memory `M` read the
content that crosses (the inflow's layer `0`, with alphabet `Y → S`: the basis states of the `|Y|`
crossing ends of a step) and keep its latest observation. Then by stage `t ≤ N` its count is at
least the forced bits, which are exactly the cut's entropy gain plus the crossings' information
(section Y), both in bits, and exactly the lost capacity at the unfolded reference:

`count ≥ (S_out(t) + Σ_l I(σ_l)) / ln 2 − log₂ |M| = capacity₀(t)/ln 2 − log₂ |M|`. -/
theorem horizon_whole {M : Type*} [Fintype M] [DecidableEq M]
    (C : FiniteCut (ℤ → (Y → S)) (Y → S) M) (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C)
    (m₀ : M) {t : ℕ} (ht : t ≤ N) :
    (entropyNats ψ hψ t + ∑ l ∈ crossed Y N t, info E (crossEnd ψ hψ l)) / Real.log 2 -
        Real.logb 2 (Fintype.card M) ≤ (cutCount inflowWhole C m₀).count t ∧
      (entropyNats ψ hψ t + ∑ l ∈ crossed Y N t, info E (crossEnd ψ hψ l)) =
        capacityNats E ψ hψ 0 t := by
  have hP := horizon_links_count_ge C hobs hK m₀ t
  have hI : ∑ l ∈ crossed Y N t, info E (crossEnd ψ hψ l) =
      ∑ l ∈ crossed Y N t, quantumRelEnt (crossEnd ψ hψ l) (unfolded E) :=
    Finset.sum_congr rfl fun l _ => info_eq_relEnt E _
  rw [hI, ← history_forced E, history_unfolded]
  refine ⟨?_, rfl⟩
  rw [forced_bits_eq (S := S) ht] at hP
  exact hP

end History

/-! ## §3. Whose record: the outside sees the crossings only as the entropy of the cut -/

section Whose

variable {A B κ : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype κ]

/-- The outside's state after an instrument with Kraus operators `K b` has acted on the ends beyond
the cut, for a pure whole with coefficient matrix `C` (rows: the outside's ends, columns: the ends
beyond): `Σ_b (C K_bᵀ)(C K_bᵀ)ᴴ`. A registration made beyond (a pinching, with its heat paid into a
bath held beyond), a unitary, or nothing at all are cases. -/
def outsideAfter (C : Matrix A B ℂ) (K : κ → Matrix B B ℂ) : Matrix A A ℂ :=
  ∑ b, (C * (K b)ᵀ) * (C * (K b)ᵀ)ᴴ

omit [Fintype A] [DecidableEq A] in
/-- **THEOREM** (outside-blind to what happens beyond; COMPARISON: no-signalling). For every Kraus
family acting beyond the cut, the outside's state is unchanged: `Σ_b (C K_bᵀ)(C K_bᵀ)ᴴ = C Cᴴ`. -/
theorem outside_kraus_blind (C : Matrix A B ℂ) (K : κ → Matrix B B ℂ)
    (hK : ∑ b, (K b)ᴴ * K b = 1) : outsideAfter C K = C * Cᴴ := by
  unfold outsideAfter
  have h : ∀ b, (C * (K b)ᵀ) * (C * (K b)ᵀ)ᴴ = C * ((K b)ᴴ * K b)ᵀ * Cᴴ := by
    intro b
    rw [conjTranspose_mul, transpose_mul, conjTranspose_transpose_eq_transpose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl (fun b _ => h b), ← Matrix.sum_mul, ← Matrix.mul_sum, ← transpose_sum,
    hK, transpose_one, Matrix.mul_one]

end Whose

section WhoseHistory

open CutEntropy

variable {S : Type*} [Fintype S] [DecidableEq S] {Y : Type*} [Fintype Y] [DecidableEq Y] {N : ℕ}
  (ψ : Fin N × Y → Matrix S S ℂ) (hψ : ∀ l, IsPureState (ψ l))

/-- **THEOREM** (whose record: premise 6). At every stage, whatever instrument acts on the ends
beyond the cut (in particular, whether or not a record there makes the forced registrations and
pays for them), the outside's state is the cut's reduced state, and its entropy is the sum of the
crossed links' entanglement. So the outside's own state shows the crossings only as the entropy of
the cut. -/
theorem outside_sees_entropy {κ : Type*} [Fintype κ] (t : ℕ)
    (K : κ → Matrix (∀ l, (crossGraph Y N t).Rest {true} l → S)
      (∀ l, (crossGraph Y N t).Rest {true} l → S) ℂ) (hK : ∑ b, (K b)ᴴ * K b = 1) :
    outsideAfter ((crossGraph Y N t).cutCoeff {true} ψ) K =
        ((crossGraph Y N t).reduced {true} ψ hψ).mat ∧
      entropyNats ψ hψ t = ∑ l ∈ crossed Y N t, linkEntropy (ψ l) :=
  ⟨outside_kraus_blind _ K hK, outside_entropy ψ hψ t⟩

end WhoseHistory

/-! ## §4. "Not hard enough, except at a horizon" (premise 24) -/

section Threshold

open TimeFromReversibleWhole HorizonCollapse AlignmentThreshold

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- **THEOREM** (the threshold is met at every crossing, with equality, at the unfolded reference).
The energy that crosses, `k_B T ⟨K_0⟩_σ`, is exactly the floor price `k_B T ln 2` of the
`log₂ |S|` bits the crossing forces, for every crossing state `σ` and every `k_B, T`. -/
theorem threshold_unfolded (E : S → ℝ) (kB T : ℝ) (σ : DensityMatrix S) :
    kB * T * modEnergy (unfolded E) σ =
      LostCapacity.floorPrice kB T * Real.logb 2 (Fintype.card S) := by
  rw [modEnergy_unfolded, LostCapacity.floorPrice, Real.logb]
  have := (Real.log_pos one_lt_two).ne'
  field_simp

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

open Classical in
/-- **THEOREM** (a one-way cut forces alignment; joined to section X). Let a record `R` of the
modes' labels satisfy section X's NAMED HYPOTHESIS `CoherentSupply` with whole bits, and let its
count over the first `t` windows after `p` be at least the count of a finite record that reads what
crosses the cut and keeps its latest observation (the identification of the two models is this
condition in the statement; X (f) lists it as NOT SHOWN in general). Then the forced bits less the
memory are at most the window budget `κ (Σ |a_i|)² / (k_B T ln 2)` times the number of windows among
the first `t` that contain a payable label. -/
theorem forced_alignment {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq M] {Mo : Modes ι}
    {R : RegistrationHeat ℝ} (Sup : CoherentSupply Mo R) (hW : WholeBits R)
    (C : FiniteCut (ℤ → (Y → S)) (Y → S) M) (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C)
    (m₀ : M) (p : ℝ)
    (hjoin : ∀ t : ℕ, (cutCount inflowWhole C m₀).count t ≤ R.count.elapsed p (p + t * Sup.τ))
    (t : ℕ) :
    t * (Fintype.card Y * Real.logb 2 (Fintype.card S)) - Real.logb 2 (Fintype.card M) ≤
      Sup.κ * Mo.ceiling / R.bitCost * ((Finset.range t).filter (Sup.AlignedWindow p)).card :=
  (horizon_links_count_ge C hobs hK m₀ t).trans ((hjoin t).trans (Sup.count_le_alignedWindows hW p t))

/-- **THEOREM** (a supply that never pays cannot carry a record of what crosses). If the bit costs
more than the cut can take even at full alignment (`κ (Σ |a_i|)² < k_B T ln 2`), no record under
`CoherentSupply` with whole bits counts at least what a finite record of a one-way cut is forced to
count, once a link has at least two states and some link crosses. -/
theorem no_hot_horizon_record {ι M : Type*} [Fintype ι] [Fintype M] [DecidableEq M] [Nonempty Y]
    (hS : 2 ≤ Fintype.card S) {Mo : Modes ι} {R : RegistrationHeat ℝ} (Sup : CoherentSupply Mo R)
    (hW : WholeBits R) (hhot : Sup.κ * Mo.ceiling < R.bitCost)
    (C : FiniteCut (ℤ → (Y → S)) (Y → S) M) (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C)
    (m₀ : M) (p : ℝ) :
    ¬ ∀ t : ℕ, (cutCount inflowWhole C m₀).count t ≤ R.count.elapsed p (p + t * Sup.τ) := by
  intro hjoin
  have hc : 0 < (Fintype.card Y : ℝ) * Real.logb 2 (Fintype.card S) :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (Real.logb_pos one_lt_two (by exact_mod_cast hS))
  obtain ⟨t, ht⟩ := exists_nat_gt (Real.logb 2 (Fintype.card M) / ((Fintype.card Y : ℝ) *
    Real.logb 2 (Fintype.card S)))
  rw [div_lt_iff₀ hc] at ht
  have h1 := horizon_links_count_ge C hobs hK m₀ t
  have h2 := hjoin t
  have h3 := Sup.hot_bath_no_record hW hhot (p := p) (q := p + t * Sup.τ)
    (by nlinarith [Sup.τ_pos, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  linarith

end Threshold

/-! ## §5. Area: the capacity route and the entropy route -/

section Area

open CutEntropy

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {Y : Type*} [Fintype Y]
  [DecidableEq Y] {N : ℕ} (E : S → ℝ) (ψ : Fin N × Y → Matrix S S ℂ) (hψ : ∀ l, IsPureState (ψ l))

/-- **THEOREM** (the exact gap between the two area statements). With area `a` per registered bit,
the area the lost capacity calls for and the area the cut's entropy calls for differ by
`a Σ_l D(σ_l ‖ ρ_β) / ln 2`. -/
theorem area_routes_gap (a β : ℝ) (t : ℕ) :
    a * (capacityNats E ψ hψ β t / Real.log 2) - a * (entropyNats ψ hψ t / Real.log 2) =
      a * (∑ l ∈ crossed Y N t, quantumRelEnt (crossEnd ψ hψ l) (gibbs E β)) / Real.log 2 := by
  rw [history_capacity E ψ hψ]; ring

/-- **THEOREM** (the two area statements are one exactly when every crossing is in the cut's own
state). -/
theorem area_routes_agree_iff {a : ℝ} (ha : 0 < a) (β : ℝ) (t : ℕ) :
    a * (capacityNats E ψ hψ β t / Real.log 2) = a * (entropyNats ψ hψ t / Real.log 2) ↔
      ∀ l ∈ crossed Y N t, crossEnd ψ hψ l = gibbs E β := by
  rw [← history_capacity_eq_entropy_iff E ψ hψ β t]
  have := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h; field_simp at h; exact h
  · intro h; rw [h]

/-- **THEOREM** (at the unfolded reference: one statement exactly at maximal entanglement, and the
gap is `a Σ_l (ln |S| − E(ψ_l)) / ln 2`). -/
theorem area_routes_unfolded {a : ℝ} (ha : 0 < a) (t : ℕ) :
    (a * (capacityNats E ψ hψ 0 t / Real.log 2) - a * (entropyNats ψ hψ t / Real.log 2) =
        a * (∑ l ∈ crossed Y N t, (Real.log (Fintype.card S) - linkEntropy (ψ l))) /
          Real.log 2) ∧
      (a * (capacityNats E ψ hψ 0 t / Real.log 2) = a * (entropyNats ψ hψ t / Real.log 2) ↔
        ∀ l ∈ crossed Y N t, linkEntropy (ψ l) = Real.log (Fintype.card S)) := by
  refine ⟨?_, ?_⟩
  · rw [history_unfolded, outside_entropy, forcedNats, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul]
    simp only [crossEnd_entropy]
    ring
  · rw [history_unfolded, ← history_entropy_eq_forced_iff ψ hψ t]
    have := (Real.log_pos one_lt_two).ne'
    constructor
    · intro h; field_simp at h; exact h.symm
    · intro h; rw [h]

end Area

end

end Unification.RegistrationCore.HorizonForced

#print axioms Unification.RegistrationCore.HorizonForced.partition_zero
#print axioms Unification.RegistrationCore.HorizonForced.modEnergy_unfolded
#print axioms Unification.RegistrationCore.HorizonForced.entropy_unfolded
#print axioms Unification.RegistrationCore.HorizonForced.forced_eq_entropy_add_info
#print axioms Unification.RegistrationCore.HorizonForced.forced_eq_entropy_add_info'
#print axioms Unification.RegistrationCore.HorizonForced.entropy_le_forced
#print axioms Unification.RegistrationCore.HorizonForced.entropy_eq_forced_iff
#print axioms Unification.RegistrationCore.HorizonForced.capacity_eq_entropy_add_relEnt
#print axioms Unification.RegistrationCore.HorizonForced.entropy_le_capacity
#print axioms Unification.RegistrationCore.HorizonForced.capacity_eq_entropy_iff
#print axioms Unification.RegistrationCore.HorizonForced.capacity_nonneg
#print axioms Unification.RegistrationCore.HorizonForced.forced_sub_capacity
#print axioms Unification.RegistrationCore.HorizonForced.capacity_unfolded
#print axioms Unification.RegistrationCore.HorizonForced.forced_sub_capacity_equilibrium
#print axioms Unification.RegistrationCore.HorizonForced.all_three_eq_iff
#print axioms Unification.RegistrationCore.HorizonForced.capacity_eq_lostCapacity
#print axioms Unification.RegistrationCore.HorizonForced.capacity_eq_heat_above_free_energy
#print axioms Unification.RegistrationCore.HorizonForced.capacity_bits_at_temperature
#print axioms Unification.RegistrationCore.HorizonForced.label_entropy_chain
#print axioms Unification.RegistrationCore.HorizonForced.basisLink_mul
#print axioms Unification.RegistrationCore.HorizonForced.basisLink_pure
#print axioms Unification.RegistrationCore.HorizonForced.basisEnd_mat
#print axioms Unification.RegistrationCore.HorizonForced.basisEnd_entropy
#print axioms Unification.RegistrationCore.HorizonForced.forced_gt_entropy
#print axioms Unification.RegistrationCore.HorizonForced.energy_basisEnd
#print axioms Unification.RegistrationCore.HorizonForced.partition_boolE
#print axioms Unification.RegistrationCore.HorizonForced.capacity_gt_forced
#print axioms Unification.RegistrationCore.HorizonForced.capacity_lt_forced
#print axioms Unification.RegistrationCore.HorizonForced.cutLinks_crossGraph
#print axioms Unification.RegistrationCore.HorizonForced.card_crossed
#print axioms Unification.RegistrationCore.HorizonForced.crossed_mono
#print axioms Unification.RegistrationCore.HorizonForced.crossEnd_entropy
#print axioms Unification.RegistrationCore.HorizonForced.outside_entropy
#print axioms Unification.RegistrationCore.HorizonForced.entropyNats_zero
#print axioms Unification.RegistrationCore.HorizonForced.entropyNats_mono
#print axioms Unification.RegistrationCore.HorizonForced.history_forced
#print axioms Unification.RegistrationCore.HorizonForced.history_capacity
#print axioms Unification.RegistrationCore.HorizonForced.history_unfolded
#print axioms Unification.RegistrationCore.HorizonForced.history_le
#print axioms Unification.RegistrationCore.HorizonForced.maxEnt_iff
#print axioms Unification.RegistrationCore.HorizonForced.history_entropy_eq_forced_iff
#print axioms Unification.RegistrationCore.HorizonForced.history_capacity_eq_entropy_iff
#print axioms Unification.RegistrationCore.HorizonForced.forced_bits_eq
#print axioms Unification.RegistrationCore.HorizonForced.horizon_whole
#print axioms Unification.RegistrationCore.HorizonForced.outside_kraus_blind
#print axioms Unification.RegistrationCore.HorizonForced.outside_sees_entropy
#print axioms Unification.RegistrationCore.HorizonForced.threshold_unfolded
#print axioms Unification.RegistrationCore.HorizonForced.forced_alignment
#print axioms Unification.RegistrationCore.HorizonForced.no_hot_horizon_record
#print axioms Unification.RegistrationCore.HorizonForced.area_routes_gap
#print axioms Unification.RegistrationCore.HorizonForced.area_routes_agree_iff
#print axioms Unification.RegistrationCore.HorizonForced.area_routes_unfolded
