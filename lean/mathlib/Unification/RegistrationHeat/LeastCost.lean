import Unification.RegistrationHeat.EmitterRecord

/-!
# Does "the universe pays for no clock" select the horizon's record?

Premise 13 of `docs/ONTOLOGY.md`: "A clock costs, and the universe does not pay for one. Running a
clock is registration, and registration has a thermodynamic cost. [...] The universe would not pay
it unless it had to, and it does not have to: the whole changes reversibly and only what is
registered is paid for."

The premise names one cost, that of registration, and one rule: nothing is paid that does not have
to be. It does not say in which unit registrations are counted, nor whether ordering the writes of
a record that never ticks is itself a cost. So it is formalised twice, and both forms are applied
to the family of horizon records the earlier modules inhabit (stored fraction `θ`, lost ticks per
gained registrar `ℓ`, write map, branch S or D, bath).

**§1 The forced heat of a horizon record (form H: least forced heat).** On the pencil of a null
`k` the record exports at least `forcedHeat = k_B T (1 − θ) ln 2 · bits` (`heat_ge_forcedHeat`),
and this is the largest floor the library proves: the saturation floor `k_B T ln 2 (bits − σ δA)`
of `HorizonCut.heat_ge` lies below it (`saturationFloor_le_forcedHeat`). A tight record pays
exactly this floor (`heat_eq_forcedHeat_of_tight`; the cell record of `EmitterRecord` is tight,
`cell_heat_eq`). Per crossing bit it is `k_B T ln 2 (1 − θ)` (`forcedHeat_eq_perBit`); at
`k_B T = T_U` it is `(1 − θ) δQ` (`forcedHeat_eq_flux`). It does not depend on the cross-section
(`forcedHeat_congr`): `ℓ`, the branch and `σ` do not enter. On a pencil that loses bits it is zero
exactly when `θ = 1` (`forcedHeat_eq_zero_iff`), and strictly falls as `θ` rises
(`forcedHeat_lt_iff`).

**§2 Form H as a selection.** `LeastForcedHeat S m`: `m` is in the family `S` and no member of
`S` has a lower forced heat on any null pencil. A member with `θ = 1` is selected in every family
containing it (`least_of_one`); the witness of D⁗ is such a member (`witness_least`). THEOREMS: if
`S` contains a merge-free member, no member with `θ k ≠ 1` on a pencil that loses bits is selected
(`not_least_of_merging`), and
every selected member is merge-free on every null pencil (`least_mergeFree`), keeps at most one
lost tick per gained registrar (`least_ell_le_one`), and the two branches coincide for it: its
record is saturated at the end exactly when the balance holds (`least_saturatedStop_iff_balance`).
Consequence: Einstein's equation at `σ` holds for selected members exactly when every record is
saturated at the end of its pencil (`einstein_iff_saturatedStop_of_least`); for a constant `ℓ` the
balance holds at the density `ℓ σ` (`least_balance_rescaled`), so the coupling is
`2π/(ħσℓ ln 2)` and `θ` does not enter it. The principle does **not** select
`ℓ`: on one pencil, merge-free records with `ℓ = 1` and with `ℓ < 1` both export zero heat
(`slackRecord_facts`), the floor of every record.

**§3 The clock counted (form R: least registrations, the clock included).** Per readout of one
history (`readoutCost`): the readout cut's own registrations at the readout step, plus one clock
slot if its own count never advances (a write the record does not register is ordered by a clock,
`separated_record_needs_clock`, one slot per write, `ClockedLayout.work_le`). THEOREMS: a
separated readout costs `1` (`readoutCost_of_injective`); a merging one costs its unregistered
bits (`readoutCost_of_not_injective`), `log₂ T` for uniform classes of size `T`
(`readoutCost_uniform`); so the separated readout with its clock is cheaper than every uniform
merging readout with `T > 2` and equal at `T = 2` (`separated_le_uniform`). Over all readouts of
`N ≥ 3` histories the least cost is `log₂ N − log₂ (N − 1) < 1`, reached exactly by the readouts
that write `N − 1` cells (`readoutCost_ge`, `pairMerge_registrations`, `pairMerge_cost`). A readout of
the `n³` histories into `R(n)` cells eventually costs more than the separated readout with its
clock (`rankReadout_cost_gt_separated`).
On the count record of a pencil (`a` ticks written, `b` merged) the cost with `c` clock
registrations per write is `b + c a` (`countRecord_cost`); at the library's clock, `c = 1`, it is
`a + b` for every split: flat in `θ` (`countRecord_cost_flat`); with `c < 1` it falls as more is
written, with `c > 1` it rises (`countRecord_cost_lt_iff`). Which steps tick is a theorem
(`countRecord_step_merged`).

**READING (not a theorem).** Form H selects the merge-free record and leaves `ℓ`; form R with the
library's clock selects neither the merge-free record nor the `R(n)` record per readout, and is
flat in the count accounting.
-/

namespace Unification.RegistrationCore

open Landauer Finset

noncomputable section

/-! ## 1. The cell record pays exactly its merge -/

section Tight

variable {β : Type} [Fintype β] [DecidableEq β] {M₀ κ : Type} [Fintype M₀] [DecidableEq M₀]
  [Fintype κ] [DecidableEq κ] (J : ℕ) (g : ℕ → β → κ) (μ₀ : ProbDist M₀) (c₀ : κ)
  (lab : ProbDist β) (bath : ThermalBath) (b₀ : β) (cap : ℕ → ℝ)
  (hcap : ∀ k, shannonEntropy (cellLaw J g μ₀ c₀ lab k) ≤ cap k)

/-- **THEOREM** (the cell record is tight). Every step of the cell record exports exactly
`k_B T ×` what it merges: over every stretch, heat `= k_B T · mergedInfo`. The floor
`heat_ge_merged` is attained. -/
theorem cell_heat_eq (p q : ℕ) :
    (cellRecord J g μ₀ c₀ lab bath b₀ cap hcap).heat p q =
      bath.kT * (cellRecord J g μ₀ c₀ lab bath b₀ cap hcap).mergedInfo p q := by
  unfold CorrRecordHistory.heat HorizonRecord.mergedInfo HorizonRecord.merged
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change bath.kT * (shannonEntropy ((cellLaw J g μ₀ c₀ lab k).prod lab) -
      shannonEntropy ((fstDist ((cellLaw J g μ₀ c₀ lab (k + 1)).prod lab)).prod
        (ProbDist.pointMass b₀))) = bath.kT * (shannonEntropy ((cellLaw J g μ₀ c₀ lab k).prod lab) -
      shannonEntropy (fstDist ((cellLaw J g μ₀ c₀ lab (k + 1)).prod lab)))
  rw [shannonEntropy_prod (fstDist _) (ProbDist.pointMass b₀), shannonEntropy_pointMass, add_zero]

end Tight

/-! ### Merge-free records with slack: zero heat at every `ℓ ≤ 1` -/

section Slack

variable {M₀ : Type} [Fintype M₀] [DecidableEq M₀] (a : ℕ) (μ₀ : ProbDist M₀) (e : ℝ)

/-- Capacity of one bit per written tick plus a slack `e` gained at the first step: the
cross-section gains `e` nats of room that nothing crossing fills. -/
def capSlack : ℕ → ℝ := fun k =>
  shannonEntropy μ₀ + (min k a : ℕ) * Real.log 2 + if k = 0 then 0 else e

theorem capSlack_ge (he : 0 ≤ e) (k : ℕ) :
    shannonEntropy (cellLaw (a + 0) (countWrite a) μ₀ false (uniformHist Bool) k) ≤
      capSlack a μ₀ e k := by
  rw [countLaw_entropy]; unfold capSlack
  split_ifs <;> linarith

/-- The count record of `a` fair ticks, all written (`θ = 1`), with slack `e` in its capacity. -/
def slackRecord (bath : ThermalBath) (he : 0 ≤ e) : HorizonRecord bath (M₀ × (Fin (a + 0) → Bool)) Bool :=
  cellRecord (a + 0) (countWrite a) μ₀ false (uniformHist Bool) bath false (capSlack a μ₀ e)
    (capSlack_ge a μ₀ e he)

/-- **THEOREM** (two merge-free records with different `ℓ`, both at zero heat). The count record of
`a ≥ 1` fair ticks, all written, with slack `e ≥ 0`: saturated at the start; absorbs `a ln 2`;
merges nothing; exports zero heat; its capacity grows by `a ln 2 + e`; it is saturated at the end
exactly when `e = 0`. Its lost ticks per registrar of capacity gained (`ln 2` each),
`ℓ = a ln 2/(a ln 2 + e)`, is `1`
at `e = 0` and below `1` for `e > 0`; the heat is the same, zero, the floor of every record
(`heat_ge_merged`, `mergedInfo_nonneg`). -/
theorem slackRecord_facts (bath : ThermalBath) (he : 0 ≤ e) (ha : 1 ≤ a) :
    (slackRecord a μ₀ e bath he).Saturated 0 ∧
      (slackRecord a μ₀ e bath he).condInfo 0 a = a * Real.log 2 ∧
      (slackRecord a μ₀ e bath he).mergedInfo 0 a = 0 ∧
      (slackRecord a μ₀ e bath he).heat 0 a = 0 ∧
      (slackRecord a μ₀ e bath he).cap a - (slackRecord a μ₀ e bath he).cap 0 =
        a * Real.log 2 + e ∧
      ((slackRecord a μ₀ e bath he).Saturated a ↔ e = 0) := by
  have hent : ∀ k, shannonEntropy ((slackRecord a μ₀ e bath he).record k) =
      shannonEntropy μ₀ + (min k a : ℕ) * Real.log 2 := fun k => by
    unfold slackRecord; rw [cell_record_entropy, ← cellLaw_entropy, countLaw_entropy]
  have hcap : ∀ k, (slackRecord a μ₀ e bath he).cap k = capSlack a μ₀ e k := fun _ => rfl
  have hcond : (slackRecord a μ₀ e bath he).condInfo 0 a = a * Real.log 2 := by
    unfold slackRecord
    rw [show a = a + 0 from rfl, cell_condInfo, uniformHist_entropy]; simp
  have hmerged : (slackRecord a μ₀ e bath he).mergedInfo 0 a = 0 := by
    have h := (slackRecord a μ₀ e bath he).entropy_gain_eq (Nat.zero_le a)
    rw [hent, hent, hcond] at h
    simp at h; linarith
  have ha0 : a ≠ 0 := by omega
  refine ⟨?_, hcond, hmerged, ?_, ?_, ?_⟩
  · unfold HorizonRecord.Saturated; rw [hent, hcap]; simp [capSlack]
  · unfold slackRecord at hmerged ⊢
    rw [cell_heat_eq, hmerged, mul_zero]
  · rw [hcap, hcap]; unfold capSlack; simp [ha0]; ring
  · unfold HorizonRecord.Saturated; rw [hent, hcap]; unfold capSlack
    simp only [ha0, ite_false, min_self]
    constructor <;> intro h <;> linarith

end Slack

end

end Unification.RegistrationCore

/-! ## 2. The forced heat of a horizon record -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson Matrix

noncomputable section

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι}

namespace HorizonCut

variable {C : CrossSection H} (Hc : HorizonCut L C)

/-- The forced heat on the pencil of `k` for a record that keeps the fraction `θ k`:
`k_B T (1 − θ k) ln 2 · bits`, with `T` the record's bath. -/
def forcedHeat (θ : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) : ℝ :=
  (Hc.pencil k).bath.kT * ((1 - θ k) * (Real.log 2 * L.bits k))

variable {Hc}

/-- **THEOREM**. Under the merging law the record of a null pencil exports at least its forced
heat. -/
theorem heat_ge_forcedHeat {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) : Hc.forcedHeat θ k ≤ Hc.heat k :=
  heat_ge_merging hθ hk

/-- **THEOREM**. The forced heat is `k_B T ×` the information merged. -/
theorem forcedHeat_eq_merged {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) : Hc.forcedHeat θ k = (Hc.pencil k).bath.kT * Hc.merged k := by
  unfold forcedHeat; rw [merged_eq hθ hk]

theorem forcedHeat_nonneg {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) : 0 ≤ Hc.forcedHeat θ k := by
  rw [forcedHeat_eq_merged hθ hk]
  exact mul_nonneg (Hc.pencil k).bath.kT_pos.le ((Hc.pencil k).hist.mergedInfo_nonneg _ _)

/-- **THEOREM** (the merge floor is the larger one). Saturated at the start, the floor
`k_B T ln 2 (bits − σ δA)` of `HorizonCut.heat_ge` is at most the forced heat. -/
theorem saturationFloor_le_forcedHeat {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ)
    {k : Fin d → ℝ} (hk : IsNull k) (hs : Hc.SaturatedStart k) :
    (Hc.pencil k).bath.kT * (Real.log 2 * (L.bits k - C.σ * H.deltaA k)) ≤ Hc.forcedHeat θ k := by
  have h := theta_bits_le_gained hθ hk hs
  rw [C.gained_eq hk] at h
  unfold forcedHeat
  have hl := Real.log_pos one_lt_two
  have hkT := (Hc.pencil k).bath.kT_pos
  apply mul_le_mul_of_nonneg_left _ hkT.le
  nlinarith

/-- **THEOREM** (the floor is attained). A record whose steps are tight on the pencil (heat `=
k_B T ×` merged) exports exactly its forced heat. -/
theorem heat_eq_forcedHeat_of_tight {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (ht : Hc.heat k = (Hc.pencil k).bath.kT * Hc.merged k) :
    Hc.heat k = Hc.forcedHeat θ k := by
  rw [ht, forcedHeat_eq_merged hθ hk]

/-- **THEOREM** (per crossing bit). The forced heat is `k_B T ln 2 (1 − θ)` per lost bit. -/
theorem forcedHeat_eq_perBit (θ : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) :
    Hc.forcedHeat θ k = ((Hc.pencil k).bath.kT * Real.log 2 * (1 - θ k)) * L.bits k := by
  unfold forcedHeat; ring

/-- **THEOREM**. With reversible emitters and the record's bath at `k_B T = T_U`, the forced heat
is `(1 − θ) δQ`. -/
theorem forcedHeat_eq_flux (θ : (Fin d → ℝ) → ℝ) (hR : L.Reversible) {k : Fin d → ℝ}
    (hk : IsNull k) (hT : (Hc.pencil k).bath.kT = H.TU) :
    Hc.forcedHeat θ k = (1 - θ k) * H.deltaQ k := by
  unfold forcedHeat; rw [hT, L.heat_law hR k hk]; ring

/-- **THEOREM** (the forced heat does not see the cross-section). Two horizon cuts on the same
matter count, over any two cross-sections, whose records of the pencil of `k` have the same bath
temperature and keep the same fraction there, have the same forced heat. So `ℓ`, `σ` and the
branch (S or D) do not enter it. -/
theorem forcedHeat_congr {C' : CrossSection H} (Hc' : HorizonCut L C') {θ θ' : (Fin d → ℝ) → ℝ}
    {k : Fin d → ℝ} (hT : (Hc.pencil k).bath.kT = (Hc'.pencil k).bath.kT) (hθ : θ k = θ' k) :
    Hc.forcedHeat θ k = Hc'.forcedHeat θ' k := by
  unfold forcedHeat; rw [hT, hθ]

/-- **THEOREM** (zero exactly when nothing is merged). On a null pencil that loses bits, the
forced heat is zero exactly when `θ = 1`. -/
theorem forcedHeat_eq_zero_iff (θ : (Fin d → ℝ) → ℝ) {k : Fin d → ℝ} (hb : L.bits k ≠ 0) :
    Hc.forcedHeat θ k = 0 ↔ θ k = 1 := by
  rw [forcedHeat_eq_perBit]
  have hkT := (Hc.pencil k).bath.kT_pos.ne'
  have hl := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd h3 hkT
        · exact absurd h3 hl
      · linarith
    · exact absurd h1 hb
  · intro h; rw [h]; ring

/-- **THEOREM** (strictly falling in `θ`). On a pencil that loses bits, at one bath, a record that
keeps more is forced to pay strictly less. -/
theorem forcedHeat_lt_iff {C' : CrossSection H} (Hc' : HorizonCut L C') (θ θ' : (Fin d → ℝ) → ℝ)
    {k : Fin d → ℝ} (hb : 0 < L.bits k) (hT : (Hc.pencil k).bath.kT = (Hc'.pencil k).bath.kT) :
    Hc.forcedHeat θ k < Hc'.forcedHeat θ' k ↔ θ' k < θ k := by
  rw [forcedHeat_eq_perBit, forcedHeat_eq_perBit, hT]
  have hc : 0 < (Hc'.pencil k).bath.kT * Real.log 2 :=
    mul_pos (Hc'.pencil k).bath.kT_pos (Real.log_pos one_lt_two)
  constructor
  · intro h
    have := lt_of_mul_lt_mul_right h hb.le
    have := lt_of_mul_lt_mul_left this hc.le
    linarith
  · intro h
    apply mul_lt_mul_of_pos_right _ hb
    apply mul_lt_mul_of_pos_left _ hc
    linarith

end HorizonCut

/-! ## 3. Form H as a selection principle -/

/-- **A member of the horizon family on the matter count `L`.** A cross-section, a horizon cut over
it, a stored fraction obeyed on every null pencil (`MergingLaw`), and saturation at the start of
every null pencil (`SaturatedStart`). `θ`, the write map that fixes it (D⁷), the cross-section (so
`ℓ` and the branch) and each pencil's bath are free. -/
structure Member (L : LostRegistrars H ι) where
  C : CrossSection H
  cut : HorizonCut L C
  θ : (Fin d → ℝ) → ℝ
  law : cut.MergingLaw θ
  sat : ∀ k, IsNull k → cut.SaturatedStart k

namespace Member

/-- The member's forced heat on the pencil of `k`. -/
def forced (m : Member L) (k : Fin d → ℝ) : ℝ := m.cut.forcedHeat m.θ k

/-- The member merges nothing on any null pencil. -/
def MergeFreeEverywhere (m : Member L) : Prop := m.cut.HorizonMergeFree

end Member

/-- **The selection principle, form H** (premise 13: nothing is paid that does not have to be,
and what is paid is the heat of what is registered). `m` is selected in the family `S` when it
belongs to `S` and on every null pencil no member of `S` is forced to pay less. A definition of
the principle, not a hypothesis about the horizon. -/
def LeastForcedHeat (S : Set (Member L)) (m : Member L) : Prop :=
  m ∈ S ∧ ∀ m' ∈ S, ∀ k, IsNull k → m.forced k ≤ m'.forced k

/-- **THEOREM**. Under its merging law, a member that keeps everything (`θ = 1` on every null
pencil) has zero forced heat. -/
theorem Member.forced_eq_zero_of_one (m : Member L) (h1 : ∀ k, IsNull k → m.θ k = 1)
    {k : Fin d → ℝ} (hk : IsNull k) : m.forced k = 0 := by
  unfold Member.forced HorizonCut.forcedHeat; rw [h1 k hk]; ring

/-- **THEOREM** (form H selects the merge-free record). If the family contains a member that keeps
everything it absorbs, every selected member merges nothing on every null pencil, and on every
null pencil that loses bits its stored fraction is `1`. -/
theorem least_mergeFree {S : Set (Member L)} {m : Member L} (hm : LeastForcedHeat S m)
    {m₀ : Member L} (h₀ : m₀ ∈ S) (h₀1 : ∀ k, IsNull k → m₀.θ k = 1) :
    m.MergeFreeEverywhere ∧ ∀ k, IsNull k → L.bits k ≠ 0 → m.θ k = 1 := by
  have hz : ∀ k, IsNull k → m.forced k = 0 := fun k hk =>
    le_antisymm ((hm.2 m₀ h₀ k hk).trans (m₀.forced_eq_zero_of_one h₀1 hk).le)
      (HorizonCut.forcedHeat_nonneg m.law hk)
  refine ⟨fun k hk => ?_, fun k hk hb => (HorizonCut.forcedHeat_eq_zero_iff m.θ hb).1 (hz k hk)⟩
  have h := hz k hk
  unfold Member.forced at h
  rw [HorizonCut.forcedHeat_eq_merged m.law hk] at h
  have hm0 : m.cut.merged k = 0 := by
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (m.cut.pencil k).bath.kT_pos.ne'
    · exact h1
  exact ((m.cut.pencil k).hist.mergeFree_iff _ _).2 hm0

/-- **THEOREM** (at most one lost tick per gained registrar). A selected member, in a family with a
merge-free member, on a null pencil whose cross-section gains `W > 0` registrars and loses
`W ℓ` bits: `ℓ ≤ 1`. -/
theorem least_ell_le_one {S : Set (Member L)} {m : Member L} (hm : LeastForcedHeat S m)
    {m₀ : Member L} (h₀ : m₀ ∈ S) (h₀1 : ∀ k, IsNull k → m₀.θ k = 1) {k : Fin d → ℝ}
    (hk : IsNull k) {W ℓ : ℝ} (hW : 0 < W) (hg : m.C.gained k = W) (hb : L.bits k = W * ℓ) :
    ℓ ≤ 1 := by
  by_cases hl : ℓ = 0
  · rw [hl]; norm_num
  have hb0 : L.bits k ≠ 0 := by rw [hb]; exact mul_ne_zero hW.ne' hl
  have h1 := (least_mergeFree hm h₀ h₀1).2 k hk hb0
  have h := HorizonCut.theta_le_inv_ell m.law hk (m.sat k hk) hW hg hb
  rwa [h1, one_mul] at h

/-- **THEOREM** (the branches coincide for a selected member). For a selected member, in a family
with a merge-free member, on every null pencil: the record is saturated at the end exactly when
the balance holds there. Branch S (saturated at the end) and branch D (the balance) are one
condition. -/
theorem least_saturatedStop_iff_balance {S : Set (Member L)} {m : Member L}
    (hm : LeastForcedHeat S m) {m₀ : Member L} (h₀ : m₀ ∈ S) (h₀1 : ∀ k, IsNull k → m₀.θ k = 1)
    {k : Fin d → ℝ} (hk : IsNull k) :
    m.cut.SaturatedStop k ↔ L.bits k = m.C.gained k := by
  rw [m.cut.balance_at_iff hk]
  exact ((m.cut.pencil k).hist.growth_eq_info_iff_saturated (m.cut.pencil k).hpq (m.sat k hk)
    ((least_mergeFree hm h₀ h₀1).1 k hk)).symm

/-- **THEOREM** (the coupling is set by `ℓ`). A member whose matter count is `ℓ` times the
cross-section's gain on every null pencil, with one `ℓ > 0`, balances the cross-section at the
density `ℓ σ`. No selection is used: for a selected member `θ = 1` drops out, and what is left of
the coupling is `ℓ` (`least_ell_le_one`: `ℓ ≤ 1`). -/
theorem least_balance_rescaled {m : Member L} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hb : ∀ k, IsNull k → L.bits k = ℓ * m.C.gained k) :
    RegistrationBalance L (m.C.rescale hℓ) := fun k hk => by
  rw [CrossSection.rescale_gained, hb k hk]

/-- A cut saturated at the start of every null pencil and merge-free on every null pencil, as a
member of the family with `θ = 1`. -/
def Member.ofMergeFree {C : CrossSection H} (Hc : HorizonCut L C)
    (hs : ∀ k, IsNull k → Hc.SaturatedStart k) (hm : Hc.HorizonMergeFree) : Member L where
  C := C
  cut := Hc
  θ := fun _ => 1
  law k hk := by
    unfold HorizonRecord.MergesFraction
    rw [((Hc.pencil k).hist.mergeFree_iff _ _).1 (hm k hk)]; ring
  sat := hs

/-- **THEOREM** (the principle is not empty). A member that keeps everything is selected in every
family that contains it. -/
theorem least_of_one {S : Set (Member L)} {m : Member L} (hm : m ∈ S)
    (h1 : ∀ k, IsNull k → m.θ k = 1) : LeastForcedHeat S m :=
  ⟨hm, fun m' _ _ hk => (m.forced_eq_zero_of_one h1 hk).le.trans
    (HorizonCut.forcedHeat_nonneg m'.law hk)⟩

/-- **THEOREM** (a merging record is not selected). In a family with a merge-free member, a member
whose record keeps `θ k ≠ 1` on a null pencil that loses bits is not selected. In particular the
records of D⁵ and D⁷ with `θ = 3/4`, `ln R(n)/ln n³` or `R(n)/n³` are excluded wherever bits
cross. -/
theorem not_least_of_merging {S : Set (Member L)} {m : Member L} {m₀ : Member L} (h₀ : m₀ ∈ S)
    (h₀1 : ∀ k, IsNull k → m₀.θ k = 1) {k : Fin d → ℝ} (hk : IsNull k) (hb : L.bits k ≠ 0)
    (hθ : m.θ k ≠ 1) : ¬ LeastForcedHeat S m := fun hm =>
  hθ ((least_mergeFree hm h₀ h₀1).2 k hk hb)

/-- **THEOREM** (the witness is selected). In the witness of D⁗ (`WitnessData`), the horizon cut is
a merge-free member, and it is selected in every family of members on its matter count that
contains it. -/
theorem witness_least (W : WitnessData) [NeZero d] (S : Set (Member (W.lost d)))
    (hS : Member.ofMergeFree (W.cut (d := d)) (fun k hk => (W.cut_saturated k hk).1)
      W.cut_mergeFree ∈ S) :
    LeastForcedHeat S (Member.ofMergeFree (W.cut (d := d)) (fun k hk => (W.cut_saturated k hk).1)
      W.cut_mergeFree) :=
  least_of_one hS fun _ _ => rfl

section Capstone

variable {ι : Type*}

/-- **THEOREM** (Einstein's equation under form H). Hypotheses 1–3 of
`einstein_iff_deficit_eq_merged` (`d ≥ 3`, `SpacetimeHorizonField`, reversible `LostRegistrars`
with the named flux identification) and, at every point `x`, a family `S x` of horizon members on
`L x` that contains a merge-free member, with a member `m x` selected by `LeastForcedHeat` whose
cross-section has the density `σ`. Then Einstein's equation with coupling `2π/(ħ σ ln 2)` holds
exactly when every selected record is saturated at the end of every null pencil. -/
theorem einstein_iff_saturatedStop_of_least {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d) (L : ∀ x, LostRegistrars (F.horizon x) ι) {σ : ℝ}
    (hσ : 0 < σ) (hR : ∀ x, (L x).Reversible) (S : ∀ x, Set (Member (L x)))
    (m : ∀ x, Member (L x)) (hm : ∀ x, LeastForcedHeat (S x) (m x))
    (m₀ : ∀ x, Member (L x)) (h₀ : ∀ x, m₀ x ∈ S x) (h₀1 : ∀ x k, IsNull k → (m₀ x).θ k = 1)
    (hCσ : ∀ x, (m x).C.σ = σ) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (m x).cut.SaturatedStop k :=
  einstein_iff_saturated_of_mergeFree hd F L (fun x => (m x).C) hσ hCσ hR (fun x => (m x).cut)
    (fun x => (m x).sat) (fun x => (least_mergeFree (hm x) (h₀ x) (h₀1 x)).1)

end Capstone

end

end Unification.RegistrationCore.HorizonPencil

/-! ## 4. Form R: registrations, the clock counted -/

namespace Unification.MergingRecord

open Unification.RegistrationCore Filter

noncomputable section

section Readout

variable {H κ : Type*} [Fintype H] [DecidableEq H] [Fintype κ] [DecidableEq κ]

open Classical in
/-- Clock slots charged to one readout: one if the readout cut's own count never advances (its
write is registered by no tick of its own; for writes made at one readout step it is ordered by a
clock, `separated_record_needs_clock`, one slot per write at the least, `ClockedLayout.work_le`),
none otherwise. Writes presented one per step need no clock (`HorizonClock.arrival_count_zero`). -/
def clockSlots (f : H → κ) : ℝ := if ∀ t, (readoutCount f).count t = 0 then 1 else 0

/-- **Form R of premise 13, per readout.** The registrations one readout of a history costs, in
bits: the readout cut's own tick at the readout step, plus the clock slots it needs. -/
def readoutCost (f : H → κ) : ℝ := (readoutCount f).elapsed 1 2 + clockSlots f

theorem clockSlots_eq (f : H → κ) [Decidable (Function.Injective f)] :
    clockSlots f = if Function.Injective f then 1 else 0 := by
  unfold clockSlots
  by_cases h : Function.Injective f
  · rw [if_pos ((readoutCount_zero_iff f).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((readoutCount_zero_iff f).1 h')), if_neg h]

/-- **THEOREM** (a separated readout costs one clock slot). -/
theorem readoutCost_of_injective [Nonempty H] {f : H → κ} (hf : Function.Injective f) :
    readoutCost f = 1 := by
  classical
  unfold readoutCost
  rw [readout_elapsed_eq, (unregisteredBits_eq_zero_iff f).2 hf, clockSlots_eq, if_pos hf,
    zero_add]

/-- **THEOREM** (a merging readout costs its unregistered bits and no clock). -/
theorem readoutCost_of_not_injective [Nonempty H] {f : H → κ} (hf : ¬ Function.Injective f) :
    readoutCost f = unregisteredBits f := by
  classical
  unfold readoutCost
  rw [readout_elapsed_eq, clockSlots_eq, if_neg hf, add_zero]

theorem not_injective_of_uniform [Nonempty H] {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) (h2 : 2 ≤ T) : ¬ Function.Injective f := by
  intro hf
  obtain ⟨x⟩ := ‹Nonempty H›
  have hc : f x ∈ written f := Finset.mem_image_of_mem f (Finset.mem_univ x)
  have h1 := (fibre_card_le_one_iff f).2 hf (f x)
  rw [hT _ hc] at h1
  omega

/-- **THEOREM** (uniform classes). A readout whose written cells all hold `T ≥ 2` histories costs
`log₂ T`. -/
theorem readoutCost_uniform [Nonempty H] {f : H → κ} {T : ℕ}
    (hT : ∀ c ∈ written f, (fibre f c).card = T) (h2 : 2 ≤ T) :
    readoutCost f = Real.logb 2 T := by
  rw [readoutCost_of_not_injective (not_injective_of_uniform hT h2), unregisteredBits_uniform hT]

/-- **THEOREM** (the separated readout with its clock against merging). For a separated readout
`f₁` and a readout `f₂` with uniform classes of size `T ≥ 2` (of any histories): the separated
one costs no more, and the two cost the same exactly when `T = 2`. So per readout, form R prefers
the separated record with its clock to every uniform merging record with `T > 2`. -/
theorem separated_le_uniform {H' κ' : Type*} [Fintype H'] [DecidableEq H'] [Fintype κ']
    [DecidableEq κ'] [Nonempty H] [Nonempty H'] {f₁ : H → κ} (hf₁ : Function.Injective f₁)
    {f₂ : H' → κ'} {T : ℕ} (hT : ∀ c ∈ written f₂, (fibre f₂ c).card = T) (h2 : 2 ≤ T) :
    readoutCost f₁ ≤ readoutCost f₂ ∧ (readoutCost f₁ = readoutCost f₂ ↔ T = 2) := by
  rw [readoutCost_of_injective hf₁, readoutCost_uniform hT h2]
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; simpa using hT2
  · constructor
    · intro h
      have h' : Real.logb 2 (T : ℝ) = 1 := h.symm
      rw [Real.logb_eq_iff_rpow_eq two_pos (by norm_num) (by linarith), Real.rpow_one] at h'
      exact_mod_cast h'.symm
    · intro h; subst h; norm_num

/-! ### The least readout cost -/

/-- **THEOREM** (the floor of form R per readout). Every readout of `N ≥ 3` equally weighted
histories costs at least `log₂ N − log₂ (N − 1)`, with equality exactly when it writes `N − 1`
cells. -/
theorem readoutCost_ge [Nonempty H] (hN : 3 ≤ Fintype.card H) (f : H → κ) :
    Real.logb 2 (Fintype.card H) - Real.logb 2 ((Fintype.card H - 1 : ℕ) : ℝ) ≤ readoutCost f ∧
      (Real.logb 2 (Fintype.card H) - Real.logb 2 ((Fintype.card H - 1 : ℕ) : ℝ) = readoutCost f ↔
        registrations f = Fintype.card H - 1) := by
  set N := Fintype.card H with hNdef
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  -- the floor is below one bit
  have hlt1 : Real.logb 2 N - Real.logb 2 ((N - 1 : ℕ) : ℝ) < 1 := by
    rw [hN1, ← Real.logb_div (by linarith) hpos.ne']
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (div_pos (by linarith) hpos), Real.rpow_one,
      div_lt_iff₀ hpos]
    linarith
  by_cases hf : Function.Injective f
  · rw [readoutCost_of_injective hf]
    refine ⟨hlt1.le, ?_⟩
    have hr := (registrations_eq_card_iff f).2 hf
    constructor
    · intro h; linarith
    · intro h; omega
  · rw [readoutCost_of_not_injective hf]
    unfold unregisteredBits
    have hr := registrations_le_card f
    have hne : registrations f ≠ N := fun h => hf ((registrations_eq_card_iff f).1 h)
    have hr0 := registrations_pos f
    have hrle : registrations f ≤ N - 1 := by omega
    have hr0' : (0 : ℝ) < registrations f := by exact_mod_cast hr0
    have hmono : Real.logb 2 (registrations f : ℝ) ≤ Real.logb 2 ((N - 1 : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two hr0' (by exact_mod_cast hrle)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro h
      have : Real.logb 2 (registrations f : ℝ) = Real.logb 2 ((N - 1 : ℕ) : ℝ) := by linarith
      have := Real.logb_injOn_pos one_lt_two hr0' (by
        show (0 : ℝ) < ((N - 1 : ℕ) : ℝ); rw [hN1]; exact hpos) this
      exact_mod_cast this
    · intro h; rw [h]

/-- The readout that merges exactly one pair: `y` is written into the cell of `x`. -/
def pairMerge (x y : H) : H → H := fun z => if z = y then x else z

theorem pairMerge_registrations {x y : H} (hxy : x ≠ y) :
    registrations (pairMerge x y) = Fintype.card H - 1 := by
  have hw : written (pairMerge x y) = Finset.univ.erase y := by
    ext c
    simp only [written, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true, pairMerge]
    constructor
    · rintro ⟨z, hz⟩
      split_ifs at hz with h
      · rw [← hz]; exact hxy
      · rw [← hz]; exact h
    · intro hc; exact ⟨c, by rw [if_neg hc]⟩
  unfold registrations
  rw [hw, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]

/-- **THEOREM** (form R selects the one-pair merge, per readout). For `N ≥ 3` equally weighted
histories, the readout that merges one pair reaches the floor `log₂ N − log₂ (N − 1) < 1`: it is
cheaper than the separated readout with its clock (cost `1`) and than every uniform merging
readout (cost `log₂ T ≥ 1`). -/
theorem pairMerge_cost [Nonempty H] (hN : 3 ≤ Fintype.card H) {x y : H} (hxy : x ≠ y) :
    readoutCost (pairMerge x y) =
        Real.logb 2 (Fintype.card H) - Real.logb 2 ((Fintype.card H - 1 : ℕ) : ℝ) ∧
      readoutCost (pairMerge x y) < 1 := by
  have h := (readoutCost_ge hN (pairMerge x y)).2.2 (pairMerge_registrations hxy)
  refine ⟨h.symm, ?_⟩
  have hinj : Function.Injective (id : H → H) := Function.injective_id
  rw [← readoutCost_of_injective hinj]
  have hlt : readoutCost (pairMerge x y) ≠ readoutCost (id : H → H) := by
    intro he
    have h1 := (readoutCost_ge hN (id : H → H)).2.1 (h.trans he)
    rw [(registrations_eq_card_iff _).2 hinj] at h1
    omega
  exact lt_of_le_of_ne (h ▸ (readoutCost_ge hN (id : H → H)).1) hlt

/-! ### The record of the cheapest whole, per readout -/

open TimeFromCancellation NineFourthsTime in
/-- **THEOREM**. For all large `n`, `log₂ (n³/R(n)) > 1`, with `R(n)` the fewest terms of a whole
over `ℝ`. It uses only the proved upper bound `separatedOmega ℝ ≤ 9/4`. -/
theorem logb_bestTicks_eventually_gt_one :
    ∀ᶠ n : ℕ in atTop, 1 < Real.logb 2 (bestTicks ℝ n) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hprod := (RegistrationCore.log_bestTicks_tendsto_of_matMulExponent rfl).pos_mul_atTop
    (by linarith [OmegaUpper.separatedOmega_le_nine_fourths ℝ]) hlog
  filter_upwards [hprod.eventually_gt_atTop (Real.log 2), hlog.eventually_gt_atTop 0,
    eventually_ge_atTop 1] with n hn hpos hn1
  have hb : 0 < bestTicks ℝ n :=
    div_pos (pow_pos (by exact_mod_cast hn1) 3) (separatedRank_pos ℝ hn1)
  rw [div_mul_cancel₀ _ hpos.ne'] at hn
  rw [Real.lt_logb_iff_rpow_lt one_lt_two hb, Real.rpow_one]
  exact (Real.log_lt_log_iff two_pos hb).1 hn

open TimeFromCancellation NineFourthsTime in
/-- **THEOREM** (the `R(n)` record per readout costs more than the separated record with its
clock). A readout of the `n³` histories into `R(n)` cells, whenever `log₂ (n³/R(n)) > 1`
(`logb_bestTicks_eventually_gt_one`), merges, costs `log₂ (n³/R(n))`, and so costs strictly more
than the separated readout of the same histories with its clock. -/
theorem rankReadout_cost_gt_separated {n : ℕ} (hn : 1 ≤ n) {κ' : Type*} [Fintype κ']
    [DecidableEq κ'] {f : Triple n → κ'} (hf : registrations f = Whole.separatedRank ℝ n)
    (hgt : 1 < Real.logb 2 (bestTicks ℝ n)) :
    ¬ Function.Injective f ∧ readoutCost f = Real.logb 2 (bestTicks ℝ n) ∧
      readoutCost (id : Triple n → Triple n) < readoutCost f := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hR := separatedRank_pos ℝ hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (3 : ℕ) := pow_pos (by exact_mod_cast hn) 3
  have hu : unregisteredBits f = Real.logb 2 (bestTicks ℝ n) := by
    unfold unregisteredBits bestTicks
    rw [hf, card_triple, Real.logb_div hn0.ne' hR.ne']
    push_cast; ring
  have hninj : ¬ Function.Injective f := fun hi => by
    have := (unregisteredBits_eq_zero_iff f).2 hi
    rw [hu] at this; linarith
  refine ⟨hninj, by rw [readoutCost_of_not_injective hninj, hu], ?_⟩
  rw [readoutCost_of_injective Function.injective_id, readoutCost_of_not_injective hninj, hu]
  exact hgt

end Readout

end

end Unification.MergingRecord

/-! ## 5. The count record with its clock -/

namespace Unification.RegistrationCore

open Landauer Finset

noncomputable section

section CountClock

variable {M₀ : Type} [Fintype M₀] [DecidableEq M₀] (a b : ℕ) (μ₀ : ProbDist M₀)
  (bath : ThermalBath)

/-- **THEOREM** (which ticks the count record merges). At step `j < a + b` the count record merges
nothing if `j < a` (the tick is written) and one bit otherwise (the tick is left blank). -/
theorem countRecord_step_merged {j : ℕ} (hj : j < a + b) :
    (countRecordTick a b μ₀ bath).merged j = if j < a then 0 else Real.log 2 := by
  unfold HorizonRecord.merged
  change shannonEntropy ((cellLaw (a + b) (countWrite a) μ₀ false (uniformHist Bool) j).prod
      (uniformHist Bool)) - shannonEntropy (fstDist ((cellLaw (a + b) (countWrite a) μ₀ false
        (uniformHist Bool) (j + 1)).prod (uniformHist Bool))) = _
  rw [fstDist_prod, shannonEntropy_prod, cellLaw_entropy_succ, if_pos hj, countWrite_entropy,
    uniformHist_entropy]
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  split_ifs <;> ring

open Classical in
/-- **Form R on a record.** Over its steps `[0, J)`: the record's own registrations in bits
(merged information over `ln 2`, one tick per merged bit), plus `c` clock registrations for each
step at which it merges nothing (the charge D⁹ tests; `c = 1` is one slot per write,
`ClockedLayout.work_le`). Arrivals presented one per step need no clock
(`HorizonClock.arrival_count_zero`), where `c = 0`. -/
def recordCost {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β] [DecidableEq β]
    (c : ℝ) (Hr : HorizonRecord bath R β) (J : ℕ) : ℝ :=
  Hr.mergedInfo 0 J / Real.log 2 + c * ((Finset.range J).filter (fun j => Hr.merged j = 0)).card

/-- **THEOREM** (the count record's cost with its clock). The count record of `a + b` fair ticks,
`a` written and `b` merged, costs `b + c a` registrations: `b` of its own and `c` per written
tick. -/
theorem countRecord_cost (c : ℝ) :
    recordCost bath c (countRecordTick a b μ₀ bath) (a + b) = b + c * a := by
  classical
  have hl := (Real.log_pos one_lt_two).ne'
  have hm : (countRecordTick a b μ₀ bath).mergedInfo 0 (a + b) = b * Real.log 2 :=
    (countRecordTick_branchD a b μ₀ bath).2.2.2
  have hf : (Finset.range (a + b)).filter (fun j => (countRecordTick a b μ₀ bath).merged j = 0) =
      Finset.range a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h0⟩
      rw [countRecord_step_merged a b μ₀ bath hj] at h0
      by_contra hja
      rw [if_neg hja] at h0
      exact hl h0
    · intro hja
      exact ⟨by omega, by rw [countRecord_step_merged a b μ₀ bath (by omega), if_pos hja]⟩
  unfold recordCost
  rw [hm, hf, Finset.card_range]
  field_simp

/-- **THEOREM** (flat at the library's clock). With one clock registration per write (`c = 1`)
the count record of `N` arriving ticks costs `N` registrations however many it writes: the cost
does not depend on the stored fraction `θ = a/(a + b)`. -/
theorem countRecord_cost_flat {a' b' : ℕ} (h : a + b = a' + b') :
    recordCost bath 1 (countRecordTick a b μ₀ bath) (a + b) =
      recordCost bath 1 (countRecordTick a' b' μ₀ bath) (a' + b') := by
  rw [countRecord_cost, countRecord_cost]
  have : ((a : ℝ) + b) = a' + b' := by exact_mod_cast h
  linarith

/-- **THEOREM** (away from the library's clock). For `N = a + b = a' + b'` arriving ticks and
`a < a'` written: with `c < 1` the record that writes more costs strictly less (the minimiser
writes every tick, `θ = 1`); with `c > 1` it costs strictly more (the minimiser writes none,
`θ = 0`). -/
theorem countRecord_cost_lt_iff {a' b' : ℕ} (h : a + b = a' + b') (hlt : a < a') (c : ℝ) :
    (recordCost bath c (countRecordTick a' b' μ₀ bath) (a' + b') <
        recordCost bath c (countRecordTick a b μ₀ bath) (a + b) ↔ c < 1) ∧
      (recordCost bath c (countRecordTick a b μ₀ bath) (a + b) <
        recordCost bath c (countRecordTick a' b' μ₀ bath) (a' + b') ↔ 1 < c) := by
  rw [countRecord_cost, countRecord_cost]
  have h' : ((a : ℝ) + b) = a' + b' := by exact_mod_cast h
  have hl : (a : ℝ) < a' := by exact_mod_cast hlt
  constructor
  · constructor
    · intro hc; nlinarith
    · intro hc; nlinarith
  · constructor
    · intro hc; nlinarith
    · intro hc; nlinarith

end CountClock

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.cell_heat_eq
#print axioms Unification.RegistrationCore.capSlack_ge
#print axioms Unification.RegistrationCore.slackRecord_facts
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.heat_ge_forcedHeat
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.forcedHeat_eq_merged
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.forcedHeat_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.saturationFloor_le_forcedHeat
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.heat_eq_forcedHeat_of_tight
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.forcedHeat_eq_perBit
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.forcedHeat_eq_flux
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.forcedHeat_congr
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.forcedHeat_eq_zero_iff
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.forcedHeat_lt_iff
#print axioms Unification.RegistrationCore.HorizonPencil.Member.forced_eq_zero_of_one
#print axioms Unification.RegistrationCore.HorizonPencil.least_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.least_ell_le_one
#print axioms Unification.RegistrationCore.HorizonPencil.least_saturatedStop_iff_balance
#print axioms Unification.RegistrationCore.HorizonPencil.least_balance_rescaled
#print axioms Unification.RegistrationCore.HorizonPencil.least_of_one
#print axioms Unification.RegistrationCore.HorizonPencil.not_least_of_merging
#print axioms Unification.RegistrationCore.HorizonPencil.witness_least
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_iff_saturatedStop_of_least
#print axioms Unification.MergingRecord.clockSlots_eq
#print axioms Unification.MergingRecord.readoutCost_of_injective
#print axioms Unification.MergingRecord.readoutCost_of_not_injective
#print axioms Unification.MergingRecord.not_injective_of_uniform
#print axioms Unification.MergingRecord.readoutCost_uniform
#print axioms Unification.MergingRecord.separated_le_uniform
#print axioms Unification.MergingRecord.readoutCost_ge
#print axioms Unification.MergingRecord.pairMerge_registrations
#print axioms Unification.MergingRecord.pairMerge_cost
#print axioms Unification.MergingRecord.logb_bestTicks_eventually_gt_one
#print axioms Unification.MergingRecord.rankReadout_cost_gt_separated
#print axioms Unification.RegistrationCore.countRecord_step_merged
#print axioms Unification.RegistrationCore.countRecord_cost
#print axioms Unification.RegistrationCore.countRecord_cost_flat
#print axioms Unification.RegistrationCore.countRecord_cost_lt_iff
