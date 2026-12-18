import Unification.RegistrationHeat.Saturation

/-!
# A real-weighted matter count

`LostRegistrars` (`RegistrationHeat/Pencil.lean`) counts the registrations lost across a null
pencil as a sum over a finite set of emitters: the number of emitters is a natural number.
`covariant_whole_crossings_vanish` (`RegistrationHeat/Witness.lean`) shows that if each emitter's
lost count scales as `|t|` under `k ↦ t k`, a natural number of emitters cannot carry the area law
on the whole null cone. Here the number of emitters becomes real: each emitter `i` carries a
weight `w i ≥ 0`, and the pencil's count is `Σ w i × (lost count of i)`.

**What a weight counts.** `w i` is the number of registrars that emitter `i` stands for: registrars
with one clock and one crossing, counted as a density per unit cross-section times the pencil's
cross-section (the reading of `ContinuumPencils` in `RegistrationHeat/Balance.lean`, where the
crossings are `n A` per unit label). For `w i ∈ ℕ` the weight is a multiplicity of whole emitters,
and the weighted count is the count of a family of whole emitters (`WeightedFamily.expand_count`).
A formal equivalent of a weight `w > 0`, proved here (`Emitter.scale_lost`,
`Emitter.scale_ħ`) is a single emitter whose ledger has `ħ / w` in place of `ħ`: it registers `w`
times per thermal tick of the original. A weight is therefore also a registration rate (premise 1
of `docs/ONTOLOGY.md`: a clock rate is a registration rate), but then the emitter's tick is not
the horizon's `2π / κ` (`LostRegistrars.thermalTick_eq` needs the horizon's `ħ`).

**THEOREMS.**
* `countWSum`, `countWSum_elapsed`, `ledgerWSum`, `ledgerWSum_reversible`: a nonnegative weighted
  sum of counts is a count; of ledgers at one temperature, a ledger (Clausius and
  `paid_only_registered` both survive weights `≥ 0`).
* `WeightedFamily`: an `EmitterFamily` with weights. `pencilCount`, `pencilCount_elapsed`,
  `pencilLedger_count`, `lostHeat_ge`, `lostHeat_eq`: the heat law for the weighted count.
  `pencilBits_common`: if every emitter loses the same `b` over the interval, the bits are
  (total weight) × `b`.
* `WeightedFamily.ofFamily_count`, `ofFamily_lostHeat`: weights `1` give the old count and heat.
  `expand_count`, `expand_lostHeat`: weights `m i ∈ ℕ` give the count and heat of the whole family
  with `m i` copies of emitter `i`.
* `WeightedLostRegistrars`, with the **NAMED HYPOTHESIS** `flux_is_lost_heat` (the flux is the
  weighted lost heat). `heat_ge`, `heat_law`, `nullEnergy`, `toPencilRegistration`,
  `area_law_of_density`, `density_of_area_law`, `einstein_of_lost_registrations`.
* `WeightedBalance`, `weighted_balance_iff_clausius`, `weighted_balance_iff_einstein`: the balance
  over a region is Einstein's equation, as for whole emitters.
* `WeightedHorizonCut` (the same **NAMED HYPOTHESES** as `HorizonCut`: one bit per registrar,
  labels are lost bits), `balance_iff`, `balance_of_saturated_mergeFree`;
  `weighted_einstein_iff_deficit_eq_merged`, `weighted_einstein_of_horizonSaturated_mergeFree`.
* Corollaries for whole emitters (weights `1`): `LostRegistrars.toWeighted_bits`,
  `LostRegistrars.heat_law_of_weighted`, `einstein_of_lost_registrations_of_weighted`,
  `balance_iff_einstein_of_weighted`, `einstein_iff_deficit_eq_merged_of_weighted`,
  `einstein_of_horizonSaturated_mergeFree_of_weighted`: the old capstones are the weighted ones at
  weight `1`.
* **The density law** (`weight_density_law`, `WeightedLostRegistrars.density_law`): if on every null
  pencil the bits are a total weight `W k` times a per-emitter lost count `b k > 0` with
  `b (t k) = |t| b k`, and the area law holds, then `W (t k) = |t| W k` and
  `W k = η δA(k) / (ln 2 · b k)`: the number of crossings per pencil scales as the normalisation of
  the generator. A natural-number `W` cannot do that (`covariant_whole_crossings_vanish`).

**NOT SHOWN.** That a non-integer weight is a count of registrations made by a finite cut. No
premise of `docs/ONTOLOGY.md` says what a fractional registrar is; the density reading above uses
the pencil's cross-section, a spacetime (downstream) area, and the rate reading changes the
emitter's tick away from the horizon's.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real TickCount Horizon Jacobson Matrix

/-! ## Weighted sums of counts and ledgers -/

section Ledgers

variable {P : Type*} [Preorder P] {ι : Type*}

/-- The weighted sum of a finite family of counts, with weights `w i ≥ 0`. -/
noncomputable def countWSum (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (A : ι → TickCount P) : TickCount P :=
  ⟨fun p => ∑ i ∈ s, w i * (A i).count p, fun _ _ h =>
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((A i).mono h) (hw i hi)⟩

/-- **THEOREM**. Ticks of a weighted sum are the weighted sum of the ticks. -/
theorem countWSum_elapsed (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (A : ι → TickCount P) (p q : P) :
    (countWSum s w hw A).elapsed p q = ∑ i ∈ s, w i * (A i).elapsed p q := by
  simp only [countWSum, TickCount.elapsed, ← Finset.sum_sub_distrib, mul_sub]

/-- **THEOREM**. Weights `1` give the unweighted sum. -/
theorem countWSum_one (s : Finset ι) (A : ι → TickCount P) :
    countWSum s (fun _ => 1) (fun _ _ => zero_le_one) A = countSum s A := by
  apply tickCount_ext
  funext p
  simp [countWSum, countSum]

/-- A finite family of ledgers at one `k_B` and one temperature `T`, summed with weights `≥ 0`. -/
noncomputable def ledgerWSum (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (L : ι → RegistrationHeat P) {kB T ħ : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ)
    (hk : ∀ i ∈ s, (L i).kB = kB) (hTi : ∀ i ∈ s, (L i).T = T) : RegistrationHeat P where
  count := countWSum s w hw fun i => (L i).count
  kB := kB
  kB_pos := hkB
  T := T
  T_pos := hT
  ħ := ħ
  ħ_pos := hħ
  heat p := ∑ i ∈ s, w i * (L i).heat p
  clausius p q h := by
    rw [countWSum_elapsed, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 := (L i).clausius p q h
    rw [hk i hi, hTi i hi] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hw i hi)
    calc T * (kB * Real.log 2 * (w i * (L i).count.elapsed p q))
        = w i * (T * (kB * Real.log 2 * (L i).count.elapsed p q)) := by ring
      _ ≤ w i * ((L i).heat q - (L i).heat p) := h2
      _ = w i * (L i).heat q - w i * (L i).heat p := by ring
  paid_only_registered p q h h0 := by
    rw [countWSum_elapsed] at h0
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hw i hi) ((L i).count.elapsed_nonneg h)).1 h0
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases mul_eq_zero.1 (h0' i hi) with hw0 | hc
    · rw [hw0]; ring
    · rw [← mul_sub, (L i).paid_only_registered p q h hc, mul_zero]

/-- **THEOREM**. A weighted sum of reversible ledgers is reversible. -/
theorem ledgerWSum_reversible (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (L : ι → RegistrationHeat P) {kB T ħ : ℝ} (hkB : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ)
    (hk : ∀ i ∈ s, (L i).kB = kB) (hTi : ∀ i ∈ s, (L i).T = T)
    (hR : ∀ i ∈ s, (L i).Reversible) : (ledgerWSum s w hw L hkB hT hħ hk hTi).Reversible := by
  intro p q h
  change ∑ i ∈ s, w i * (L i).heat q - ∑ i ∈ s, w i * (L i).heat p =
    T * (kB * Real.log 2 * (countWSum s w hw fun i => (L i).count).elapsed p q)
  rw [countWSum_elapsed, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 := hR i hi p q h
  unfold RegistrationHeat.entropy at h1
  rw [hk i hi, hTi i hi] at h1
  rw [← mul_sub, h1]
  ring

end Ledgers

/-! ## A weight is a registration rate: one emitter with `ħ / w` -/

/-- A ledger whose count and heat are multiplied by `w > 0`, with `ħ / w` in place of `ħ`. -/
noncomputable def scaleLedger (E : RegistrationHeat ℝ) {w : ℝ} (hw : 0 < w) :
    RegistrationHeat ℝ where
  count := ⟨fun τ => w * E.count.count τ, fun _ _ h => mul_le_mul_of_nonneg_left (E.count.mono h) hw.le⟩
  kB := E.kB
  kB_pos := E.kB_pos
  T := E.T
  T_pos := E.T_pos
  ħ := E.ħ / w
  ħ_pos := div_pos E.ħ_pos hw
  heat τ := w * E.heat τ
  clausius p q h := by
    have h1 := mul_le_mul_of_nonneg_left (E.clausius p q h) hw.le
    simp only [TickCount.elapsed] at h1 ⊢
    nlinarith [h1]
  paid_only_registered p q h h0 := by
    simp only [TickCount.elapsed] at h0
    have hc : E.count.elapsed p q = 0 := by
      simp only [TickCount.elapsed]
      have : w * (E.count.count q - E.count.count p) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hw.ne'
    have := E.paid_only_registered p q h hc
    rw [← mul_sub, this, mul_zero]

/-- An emitter whose ledger is scaled by `w > 0` (`scaleLedger`). It still ticks once per thermal
tick of its own ledger, which is `1 / w` of the original's. -/
noncomputable def Emitter.scale (E : Emitter) {w : ℝ} (hw : 0 < w) : Emitter where
  ledger := scaleLedger E.ledger hw
  at_thermal_tick τ := by
    change w * E.ledger.count.count τ = τ / ((E.ledger.ħ / w) / (E.ledger.kB * E.ledger.T))
    rw [E.at_thermal_tick τ]
    unfold RegistrationHeat.thermalTick
    have := E.ledger.ħ_pos.ne'; have := E.ledger.kB_pos.ne'; have := E.ledger.T_pos.ne'
    have := hw.ne'
    field_simp
  cross := E.cross

/-- **THEOREM**. The scaled emitter's `ħ` is the original's divided by `w`. -/
theorem Emitter.scale_ħ (E : Emitter) {w : ℝ} (hw : 0 < w) :
    (E.scale hw).ledger.ħ = E.ledger.ħ / w := rfl

/-- **THEOREM** (a weight is `ħ / w`). The lost count of the emitter with `ħ / w` is `w` times the
original's lost count, at every reading. -/
theorem Emitter.scale_lost (E : Emitter) {w : ℝ} (hw : 0 < w) (τ : ℝ) :
    (E.scale hw).lost.count τ = w * E.lost.count τ := by
  simp only [Emitter.lost, lostCount]
  change (τ - min τ E.cross) / ((E.ledger.ħ / w) / (E.ledger.kB * E.ledger.T)) =
    w * ((τ - min τ E.cross) / (E.ledger.ħ / (E.ledger.kB * E.ledger.T)))
  have := E.ledger.ħ_pos.ne'; have := E.ledger.kB_pos.ne'; have := E.ledger.T_pos.ne'
  have := hw.ne'
  field_simp

/-! ## A weighted family of emitters -/

/-- Emitters crossing one pencil, each standing for `weight i ≥ 0` registrars. -/
structure WeightedFamily (ι : Type*) extends EmitterFamily ι where
  weight : ι → ℝ
  weight_nonneg : ∀ i ∈ emitters, 0 ≤ weight i

namespace WeightedFamily

variable {ι : Type*} (F : WeightedFamily ι)

/-- **The weighted pencil count**: `Σ w i ×` (emitter `i`'s lost count read along the label). -/
noncomputable def pencilCount : TickCount ℝ :=
  countWSum F.emitters F.weight F.weight_nonneg F.lostAlong

/-- **THEOREM**. The weighted bits over an interval are `Σ w i ×` each emitter's lost-count
increment on its own clock. -/
theorem pencilCount_elapsed (p q : ℝ) :
    F.pencilCount.elapsed p q =
      ∑ i ∈ F.emitters, F.weight i * (F.emitter i).lost.elapsed (F.clock i p) (F.clock i q) :=
  countWSum_elapsed _ _ _ _ p q

/-- The total weight of the family: the real number of registrars crossing. -/
noncomputable def totalWeight : ℝ := ∑ i ∈ F.emitters, F.weight i

/-- **THEOREM**. If every emitter loses the same `b` over `[p, q]`, the bits are
(total weight) × `b`. -/
theorem pencilBits_common {p q b : ℝ}
    (hb : ∀ i ∈ F.emitters, (F.emitter i).lost.elapsed (F.clock i p) (F.clock i q) = b) :
    F.pencilCount.elapsed p q = F.totalWeight * b := by
  rw [pencilCount_elapsed, totalWeight, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [hb i hi]

/-- Heat exported up to the label `s` for the lost registrations, weighted. -/
noncomputable def lostHeat (s : ℝ) : ℝ :=
  ∑ i ∈ F.emitters, F.weight i * (F.emitter i).lostHeat.heat (F.clock i s)

/-- The weighted pencil ledger. -/
noncomputable def pencilLedger {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T) : RegistrationHeat ℝ :=
  ledgerWSum F.emitters F.weight F.weight_nonneg
    (fun i => ledgerReparam (F.emitter i).lostHeat (F.clock i) (F.clock_mono i))
    one_pos hT hħ hk hTi

/-- **THEOREM**. The weighted ledger's count is the weighted pencil count. -/
theorem pencilLedger_count {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T) :
    (F.pencilLedger hT hħ hk hTi).count = F.pencilCount := by
  apply tickCount_ext
  funext s
  change ∑ i ∈ F.emitters, F.weight i * (F.emitter i).lostHeat.count.count (F.clock i s) =
    ∑ i ∈ F.emitters, F.weight i * (F.emitter i).lost.count (F.clock i s)
  simp only [Emitter.lost_count]

/-- **THEOREM** (Clausius for the weighted pencil). `T ln 2 · bits ≤` the weighted lost heat. -/
theorem lostHeat_ge {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T) {p q : ℝ} (hpq : p ≤ q) :
    T * (Real.log 2 * F.pencilCount.elapsed p q) ≤ F.lostHeat q - F.lostHeat p := by
  have := (F.pencilLedger hT hħ hk hTi).clausius p q hpq
  rw [pencilLedger_count] at this
  change T * (1 * Real.log 2 * _) ≤ F.lostHeat q - F.lostHeat p at this
  rwa [one_mul] at this

/-- **THEOREM** (the heat law, weighted). With reversible emitters the weighted lost heat is
exactly `T ln 2 ·` the weighted bits. -/
theorem lostHeat_eq {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T)
    (hR : ∀ i ∈ F.emitters, (F.emitter i).ledger.Reversible) {p q : ℝ} (hpq : p ≤ q) :
    F.lostHeat q - F.lostHeat p = T * (Real.log 2 * F.pencilCount.elapsed p q) := by
  have := ledgerWSum_reversible F.emitters F.weight F.weight_nonneg
    (fun i => ledgerReparam (F.emitter i).lostHeat (F.clock i) (F.clock_mono i))
    one_pos hT hħ hk hTi
    (fun i hi => ledgerReparam_reversible (lostLedger_reversible (hR i hi) _) _ _) p q hpq
  have hc := congrArg (fun A : TickCount ℝ => A.elapsed p q) (F.pencilLedger_count hT hħ hk hTi)
  change F.lostHeat q - F.lostHeat p =
    T * (1 * Real.log 2 * (F.pencilLedger hT hħ hk hTi).count.elapsed p q) at this
  rw [this, hc, one_mul]

end WeightedFamily

/-! ## Whole emitters as weights in ℕ -/

namespace WeightedFamily

variable {ι : Type*}

/-- An unweighted family as a weighted one, every weight `1`. -/
def ofFamily (F : EmitterFamily ι) : WeightedFamily ι :=
  { F with weight := fun _ => 1, weight_nonneg := fun _ _ => zero_le_one }

/-- **THEOREM**. At weight `1` the weighted count is the old count. -/
theorem ofFamily_count (F : EmitterFamily ι) : (ofFamily F).pencilCount = F.pencilCount :=
  countWSum_one _ _

/-- **THEOREM**. At weight `1` the weighted lost heat is the old lost heat. -/
theorem ofFamily_lostHeat (F : EmitterFamily ι) (s : ℝ) :
    (ofFamily F).lostHeat s = F.lostHeat s := by
  simp [lostHeat, ofFamily, EmitterFamily.lostHeat]

/-- A family with natural-number weights `m i`. -/
def ofNat (F : EmitterFamily ι) (m : ι → ℕ) : WeightedFamily ι :=
  { F with weight := fun i => (m i : ℝ), weight_nonneg := fun _ _ => Nat.cast_nonneg _ }

/-- The whole family with `m i` copies of emitter `i`. -/
def expand (F : EmitterFamily ι) (m : ι → ℕ) : EmitterFamily (Σ i, Fin (m i)) where
  emitters := F.emitters.sigma fun _ => Finset.univ
  emitter x := F.emitter x.1
  clock x := F.clock x.1
  clock_mono x := F.clock_mono x.1

/-- **THEOREM** (weights in ℕ are whole emitters). The count with weights `m i ∈ ℕ` is the count
of the whole family with `m i` copies of each emitter. -/
theorem expand_count (F : EmitterFamily ι) (m : ι → ℕ) :
    (expand F m).pencilCount = (ofNat F m).pencilCount := by
  apply tickCount_ext
  funext s
  change ∑ x ∈ F.emitters.sigma (fun _ => Finset.univ), (F.lostAlong x.1).count s =
    ∑ i ∈ F.emitters, (m i : ℝ) * (F.lostAlong i).count s
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **THEOREM**. The same for the lost heat. -/
theorem expand_lostHeat (F : EmitterFamily ι) (m : ι → ℕ) (s : ℝ) :
    (expand F m).lostHeat s = (ofNat F m).lostHeat s := by
  change ∑ x ∈ F.emitters.sigma (fun _ => Finset.univ),
      (F.emitter x.1).lostHeat.heat (F.clock x.1 s) =
    ∑ i ∈ F.emitters, (m i : ℝ) * (F.emitter i).lostHeat.heat (F.clock i s)
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end WeightedFamily

/-! ## The weighted matter count at a horizon -/

variable {d : ℕ}

/-- For every null generator `k`, a weighted family of emitters crossing its pencil and an
interval of the pencil's label, every emitter at `T_U` with `k_B = 1`, and the **NAMED
HYPOTHESIS** `flux_is_lost_heat`: the flux `δQ` across the pencil is the weighted heat its emitters
export for the registrations the outside can no longer make. -/
structure WeightedLostRegistrars (H : HorizonGeometry d) (ι : Type*) where
  family : (Fin d → ℝ) → WeightedFamily ι
  start : (Fin d → ℝ) → ℝ
  stop : (Fin d → ℝ) → ℝ
  start_le : ∀ k, start k ≤ stop k
  kB_eq : ∀ k, ∀ i ∈ (family k).emitters, ((family k).emitter i).ledger.kB = 1
  T_eq : ∀ k, ∀ i ∈ (family k).emitters, ((family k).emitter i).ledger.T = H.TU
  /-- **NAMED HYPOTHESIS** (the flux is lost heat, weighted). -/
  flux_is_lost_heat : ∀ k, IsNull k →
    H.deltaQ k = (family k).lostHeat (stop k) - (family k).lostHeat (start k)

namespace WeightedLostRegistrars

variable {H : HorizonGeometry d} {ι : Type*} (L : WeightedLostRegistrars H ι)

/-- The weighted bits lost across the pencil of `k` over its interval. -/
noncomputable def bits (k : Fin d → ℝ) : ℝ :=
  (L.family k).pencilCount.elapsed (L.start k) (L.stop k)

theorem bits_nonneg (k : Fin d → ℝ) : 0 ≤ L.bits k :=
  (L.family k).pencilCount.elapsed_nonneg (L.start_le k)

/-- **THEOREM** (the heat law, inequality). `δQ ≥ T_U ln 2 · bits` on every null generator. -/
theorem heat_ge (k : Fin d → ℝ) (hk : IsNull k) : H.TU * (Real.log 2 * L.bits k) ≤ H.deltaQ k := by
  rw [L.flux_is_lost_heat k hk]
  exact (L.family k).lostHeat_ge (horizon_TU_pos H) H.ħ_pos (L.kB_eq k) (L.T_eq k) (L.start_le k)

/-- Every emitter's ledger is reversible. -/
def Reversible : Prop :=
  ∀ k, ∀ i ∈ (L.family k).emitters, ((L.family k).emitter i).ledger.Reversible

/-- **THEOREM** (the heat law). With reversible emitters, `δQ = T_U ln 2 · bits` on every null
generator. -/
theorem heat_law (hR : L.Reversible) (k : Fin d → ℝ) (hk : IsNull k) :
    H.deltaQ k = H.TU * (Real.log 2 * L.bits k) := by
  rw [L.flux_is_lost_heat k hk]
  exact (L.family k).lostHeat_eq (horizon_TU_pos H) H.ħ_pos (L.kB_eq k) (L.T_eq k) (hR k)
    (L.start_le k)

/-- **THEOREM**. The weighted flux identification implies the null energy condition. -/
theorem nullEnergy (L : WeightedLostRegistrars H ι) (k : Fin d → ℝ) (hk : IsNull k) :
    NullEnergy H k := by
  have h1 := L.heat_ge k hk
  have h2 := mul_nonneg (horizon_TU_pos H).le
    (mul_nonneg (Real.log_pos one_lt_two).le (L.bits_nonneg k))
  rw [H.heat_flux k hk] at h1
  unfold NullEnergy
  by_contra hn
  push Not at hn
  have := mul_neg_of_pos_of_neg (mul_pos H.κ_pos H.c_pos) hn
  linarith

/-- **CONSTRUCTION**. The weighted bits instantiate `PencilRegistration.bits`; only the area law is
an input. -/
noncomputable def toPencilRegistration (hR : L.Reversible)
    (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k) : PencilRegistration H where
  bits := L.bits
  heat_law := L.heat_law hR
  area_law := area

/-- **NAMED HYPOTHESIS** (lost bits per unit area, weighted): `bits = σ δA` on every null `k`. -/
def LostBitsPerArea (σ : ℝ) : Prop := ∀ k, IsNull k → L.bits k = σ * H.deltaA k

/-- **THEOREM**. A density of `σ` weighted lost bits per unit area gives the area law with
`η = σ ln 2`. -/
theorem area_law_of_density {σ : ℝ} (hσ : L.LostBitsPerArea σ) (hη : H.η = σ * Real.log 2) :
    ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k := by
  intro k hk; rw [hσ k hk, hη]; ring

/-- **THEOREM**. The area law is a density of `η / ln 2` weighted lost bits per unit area. -/
theorem density_of_area_law (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k) :
    L.LostBitsPerArea (H.η / Real.log 2) := by
  intro k hk
  have := (Real.log_pos one_lt_two).ne'
  rw [div_mul_eq_mul_div, eq_div_iff this, ← area k hk, mul_comm]

/-- **THEOREM** (Einstein from weighted lost registrations). In `d ≥ 3`: the weighted bits, the
named flux identification, reversible emitters at `T_U` and `σ` bits per unit area change (named),
with `η = σ ln 2`, give `(2π / ħη) T = R + f G` for a unique `f`. -/
theorem einstein_of_lost_registrations (hd : 3 ≤ d) (hR : L.Reversible) {σ : ℝ}
    (hσ : L.LostBitsPerArea σ) (hη : H.η = σ * Real.log 2) :
    ∃! f : ℝ, couplingConstant H.ħ H.η • H.T = H.R + f • minkowskiMatrix d :=
  einstein_of_registration hd (L.toPencilRegistration hR (L.area_law_of_density hσ hη))

end WeightedLostRegistrars

/-- Whole emitters as a weighted count, every weight `1`. -/
def LostRegistrars.toWeighted {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι) :
    WeightedLostRegistrars H ι where
  family k := WeightedFamily.ofFamily (L.family k)
  start := L.start
  stop := L.stop
  start_le := L.start_le
  kB_eq := L.kB_eq
  T_eq := L.T_eq
  flux_is_lost_heat k hk := by
    rw [WeightedFamily.ofFamily_lostHeat, WeightedFamily.ofFamily_lostHeat]
    exact L.flux_is_lost_heat k hk

namespace LostRegistrars

variable {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)

/-- **THEOREM**. At weight `1` the weighted bits are the whole-emitter bits. -/
theorem toWeighted_bits (k : Fin d → ℝ) : L.toWeighted.bits k = L.bits k := by
  change (WeightedFamily.ofFamily (L.family k)).pencilCount.elapsed (L.start k) (L.stop k) = _
  rw [WeightedFamily.ofFamily_count]; rfl

theorem toWeighted_reversible (hR : L.Reversible) : L.toWeighted.Reversible := hR

/-- **THEOREM** (corollary, weight `1`). `LostRegistrars.heat_law` from the weighted heat law. -/
theorem heat_law_of_weighted (hR : L.Reversible) (k : Fin d → ℝ) (hk : IsNull k) :
    H.deltaQ k = H.TU * (Real.log 2 * L.bits k) := by
  rw [← L.toWeighted_bits]; exact L.toWeighted.heat_law (L.toWeighted_reversible hR) k hk

/-- **THEOREM** (corollary, weight `1`). `einstein_of_lost_registrations` from the weighted one. -/
theorem einstein_of_lost_registrations_of_weighted (hd : 3 ≤ d) (hR : L.Reversible) {σ : ℝ}
    (hσ : L.LostBitsPerArea σ) (hη : H.η = σ * Real.log 2) :
    ∃! f : ℝ, couplingConstant H.ħ H.η • H.T = H.R + f • minkowskiMatrix d :=
  L.toWeighted.einstein_of_lost_registrations hd (L.toWeighted_reversible hR)
    (fun k hk => by rw [L.toWeighted_bits]; exact hσ k hk) hη

end LostRegistrars

/-! ## The weighted balance -/

section Balance

variable {H : HorizonGeometry d} {ι : Type*}

/-- **THE BALANCE**, weighted: on every null generator the weighted lost bits equal the registrars
the cross-section gains. An input wherever it is used as one. -/
def WeightedBalance (L : WeightedLostRegistrars H ι) (C : CrossSection H) : Prop :=
  ∀ k, IsNull k → L.bits k = C.gained k

/-- **THEOREM**. With reversible emitters and the named flux identification, the weighted balance is
Jacobson's Clausius relation with `η = σ ln 2`. -/
theorem weighted_balance_iff_clausius (L : WeightedLostRegistrars H ι) (C : CrossSection H)
    (hR : L.Reversible) :
    WeightedBalance L C ↔
      ∀ k, IsNull k → H.deltaQ k = H.TU * (C.σ * Real.log 2) * H.deltaA k := by
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [L.heat_law hR k hk, C.gained_eq hk]
  have hT := horizon_TU_pos H
  have hl := Real.log_pos one_lt_two
  constructor
  · intro h; rw [h]; ring
  · intro h
    have : H.TU * Real.log 2 * L.bits k = H.TU * Real.log 2 * (C.σ * H.deltaA k) := by
      linarith
    exact mul_left_cancel₀ (mul_pos hT hl).ne' this

/-- **THEOREM** (Einstein's equation ⇔ the weighted balance, over a region). As
`balance_iff_einstein`, with weighted matter counts. -/
theorem weighted_balance_iff_einstein {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, WeightedLostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible) :
    (∀ x, WeightedBalance (L x) (C x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have key := clausius_iff_einstein hd (fieldWithEta F (σ * Real.log 2) (densityEta_pos hσ))
  refine Iff.trans ?_ key
  refine forall_congr' fun x => ?_
  rw [weighted_balance_iff_clausius (L x) (C x) (hR x), hCσ x]
  rfl

/-- **THEOREM** (corollary, weight `1`). `balance_iff_einstein` from the weighted one. -/
theorem balance_iff_einstein_of_weighted {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible) :
    (∀ x, RegistrationBalance (L x) (C x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  rw [← weighted_balance_iff_einstein hd F (fun x => (L x).toWeighted) C hσ hCσ
    (fun x => (L x).toWeighted_reversible (hR x))]
  refine forall_congr' fun x => forall_congr' fun k => forall_congr' fun _ => ?_
  rw [(L x).toWeighted_bits]

end Balance

/-! ## The weighted horizon cut and the capstones -/

/-- **The horizon as a record of what crosses**, for a weighted matter count. The same two
**NAMED HYPOTHESES** as `HorizonCut`: one bit per registrar at each end (`capacity_start`,
`capacity_stop`) and `labels_are_lost` (the information absorbed is `ln 2 ×` the weighted bits). -/
structure WeightedHorizonCut {H : HorizonGeometry d} {ι : Type*} (L : WeightedLostRegistrars H ι)
    (C : CrossSection H) where
  pencil : (Fin d → ℝ) → PencilRecord
  capacity_start : ∀ k, IsNull k →
    (pencil k).hist.cap (pencil k).p = Real.log 2 * C.held k (C.start k)
  capacity_stop : ∀ k, IsNull k →
    (pencil k).hist.cap (pencil k).q = Real.log 2 * C.held k (C.stop k)
  labels_are_lost : ∀ k, IsNull k →
    (pencil k).hist.condInfo (pencil k).p (pencil k).q = Real.log 2 * L.bits k

namespace WeightedHorizonCut

variable {H : HorizonGeometry d} {ι : Type*} {L : WeightedLostRegistrars H ι}
  {C : CrossSection H} (Hc : WeightedHorizonCut L C)

/-- **NAMED HYPOTHESIS** form: the record of the pencil of `k` is saturated at its start. -/
def SaturatedStart (k : Fin d → ℝ) : Prop := (Hc.pencil k).hist.Saturated (Hc.pencil k).p

/-- **NAMED HYPOTHESIS** form: saturated at its end. -/
def SaturatedStop (k : Fin d → ℝ) : Prop := (Hc.pencil k).hist.Saturated (Hc.pencil k).q

/-- **NAMED HYPOTHESIS** form: the record of the pencil of `k` merges nothing. -/
def MergeFree (k : Fin d → ℝ) : Prop :=
  (Hc.pencil k).hist.MergeFree (Hc.pencil k).p (Hc.pencil k).q

/-- **NAMED HYPOTHESIS** `HorizonSaturated`, weighted cut. -/
def HorizonSaturated : Prop := ∀ k, IsNull k → Hc.SaturatedStart k ∧ Hc.SaturatedStop k

/-- **NAMED HYPOTHESIS** `HorizonMergeFree`, weighted cut. -/
def HorizonMergeFree : Prop := ∀ k, IsNull k → Hc.MergeFree k

/-- The record's deficit at the end of the pencil of `k`. -/
noncomputable def deficitStop (k : Fin d → ℝ) : ℝ := (Hc.pencil k).hist.deficit (Hc.pencil k).q

/-- The information merged on the pencil of `k`. -/
noncomputable def merged (k : Fin d → ℝ) : ℝ :=
  (Hc.pencil k).hist.mergedInfo (Hc.pencil k).p (Hc.pencil k).q

/-- **THEOREM**. On a null generator the weighted balance is: capacity growth = information
absorbed. -/
theorem balance_at_iff {k : Fin d → ℝ} (hk : IsNull k) :
    L.bits k = C.gained k ↔
      (Hc.pencil k).hist.cap (Hc.pencil k).q - (Hc.pencil k).hist.cap (Hc.pencil k).p =
        (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q := by
  have hg : (Hc.pencil k).hist.cap (Hc.pencil k).q - (Hc.pencil k).hist.cap (Hc.pencil k).p =
      Real.log 2 * (C.σ * H.deltaA k) := by
    rw [Hc.capacity_start k hk, Hc.capacity_stop k hk, ← C.gained_eq hk, CrossSection.gained]
    ring
  rw [hg, Hc.labels_are_lost k hk, C.gained_eq hk]
  have hl := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h; rw [h]
  · intro h; exact (mul_left_cancel₀ hl h).symm

/-- **THEOREM** (the weighted balance, exactly). Saturated at the start of every null pencil, the
weighted balance holds exactly when every end deficit equals the merged information. -/
theorem balance_iff (hs : ∀ k, IsNull k → Hc.SaturatedStart k) :
    WeightedBalance L C ↔ ∀ k, IsNull k → Hc.deficitStop k = Hc.merged k :=
  forall_congr' fun k => forall_congr' fun hk =>
    (Hc.balance_at_iff hk).trans ((Hc.pencil k).hist.growth_eq_info_iff (Hc.pencil k).hpq (hs k hk))

/-- **THEOREM**. Saturated at both ends and merge-free on every null pencil ⇒ the weighted
balance. -/
theorem balance_of_saturated_mergeFree
    (h : ∀ k, IsNull k → Hc.SaturatedStart k ∧ Hc.SaturatedStop k ∧ Hc.MergeFree k) :
    WeightedBalance L C := fun k hk =>
  (Hc.balance_at_iff hk).2 <| (Hc.pencil k).hist.growth_eq_info_of_saturated_mergeFree
    (Hc.pencil k).hpq (h k hk).1 (h k hk).2.1 (h k hk).2.2

end WeightedHorizonCut

/-- A whole-emitter horizon cut as a weighted one. -/
def HorizonCut.toWeighted {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι}
    {C : CrossSection H} (Hc : HorizonCut L C) : WeightedHorizonCut L.toWeighted C where
  pencil := Hc.pencil
  capacity_start := Hc.capacity_start
  capacity_stop := Hc.capacity_stop
  labels_are_lost k hk := by rw [L.toWeighted_bits]; exact Hc.labels_are_lost k hk

section Capstone

variable {ι : Type*}

/-- **THEOREM** (capstone, weighted). As `einstein_iff_deficit_eq_merged`, with weighted matter
counts: on a connected region of dimension `d ≥ 3` with reversible weighted emitters, the named
density, area change, capacities and lost labels, one `σ > 0`, and every null pencil's record
saturated at its start, Einstein's equation with some `Λ` and coupling `2π / (ħ σ ln 2)` holds at
every point exactly when every end deficit equals the merged information. -/
theorem weighted_einstein_iff_deficit_eq_merged {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, WeightedLostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, WeightedHorizonCut (L x) (C x))
    (hs : ∀ x k, IsNull k → (Hc x).SaturatedStart k) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (Hc x).deficitStop k = (Hc x).merged k :=
  (weighted_balance_iff_einstein hd F L C hσ hCσ hR).symm.trans
    (forall_congr' fun x => (Hc x).balance_iff (hs x))

/-- **THEOREM** (capstone in the named hypotheses, weighted). As
`einstein_of_horizonSaturated_mergeFree`, with weighted matter counts. -/
theorem weighted_einstein_of_horizonSaturated_mergeFree {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, WeightedLostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x))
    {σ : ℝ} (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, WeightedHorizonCut (L x) (C x)) (hS : ∀ x, (Hc x).HorizonSaturated)
    (hM : ∀ x, (Hc x).HorizonMergeFree) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  (weighted_balance_iff_einstein hd F L C hσ hCσ hR).1 fun x =>
    (Hc x).balance_of_saturated_mergeFree fun k hk => ⟨(hS x k hk).1, (hS x k hk).2, hM x k hk⟩

/-- **THEOREM** (corollary, weight `1`). `einstein_iff_deficit_eq_merged` from the weighted one. -/
theorem einstein_iff_deficit_eq_merged_of_weighted {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x))
    (hs : ∀ x k, IsNull k → (Hc x).SaturatedStart k) :
    (∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x) ↔
      ∀ x k, IsNull k → (Hc x).deficitStop k = (Hc x).merged k :=
  weighted_einstein_iff_deficit_eq_merged hd F (fun x => (L x).toWeighted) C hσ hCσ
    (fun x => (L x).toWeighted_reversible (hR x)) (fun x => (Hc x).toWeighted) hs

/-- **THEOREM** (corollary, weight `1`). `einstein_of_horizonSaturated_mergeFree` from the weighted
one. -/
theorem einstein_of_horizonSaturated_mergeFree_of_weighted {M : Type*} (hd : 3 ≤ d)
    (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible)
    (Hc : ∀ x, HorizonCut (L x) (C x)) (hS : ∀ x, (Hc x).HorizonSaturated)
    (hM : ∀ x, (Hc x).HorizonMergeFree) :
    ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x :=
  weighted_einstein_of_horizonSaturated_mergeFree hd F (fun x => (L x).toWeighted) C hσ hCσ
    (fun x => (L x).toWeighted_reversible (hR x)) (fun x => (Hc x).toWeighted) hS hM

end Capstone

/-! ## The density law -/

/-- **THEOREM** (the density law). Suppose on every null generator the bits are a total weight
`W k` times a per-emitter lost count `b k > 0`, the per-emitter count is covariant along rays,
`b (t k) = |t| b k`, and the area law `ln 2 · bits = η δA` holds on every null generator. Then
`W (t k) = |t| W k` for every null `k` and `t ≠ 0`: the number of crossings per pencil scales
as the normalisation of the generator. -/
theorem weight_density_law (H : HorizonGeometry d) (W b : (Fin d → ℝ) → ℝ)
    (hb : ∀ k, IsNull k → 0 < b k)
    (hcov : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → b (t • k) = |t| * b k)
    (area : ∀ k, IsNull k → Real.log 2 * (W k * b k) = H.η * H.deltaA k)
    {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) : W (t • k) = |t| * W k := by
  obtain ⟨htk, sc⟩ := deltaA_smul H hk ht
  have e1 := area _ htk
  rw [sc, hcov k hk t ht] at e1
  have e2 := area k hk
  have hl := Real.log_pos one_lt_two
  have hbk := hb k hk
  have hat : 0 < |t| := abs_pos.2 ht
  have : Real.log 2 * b k * |t| * W (t • k) = Real.log 2 * b k * |t| * (|t| * W k) := by
    have h3 : H.η * (t ^ 2 * H.deltaA k) = |t| ^ 2 * (H.η * H.deltaA k) := by
      rw [sq_abs]; ring
    rw [h3, ← e2] at e1
    linarith
  exact mul_left_cancel₀ (mul_pos (mul_pos hl hbk) hat).ne' this

/-- **THEOREM** (the weight is fixed). Under the area law, `W k = η δA(k) / (ln 2 · b k)`. -/
theorem weight_eq_of_area (H : HorizonGeometry d) {W b : (Fin d → ℝ) → ℝ} {k : Fin d → ℝ}
    (hb : 0 < b k) (area : Real.log 2 * (W k * b k) = H.η * H.deltaA k) :
    W k = H.η * H.deltaA k / (Real.log 2 * b k) := by
  have hl := Real.log_pos one_lt_two
  rw [eq_div_iff (mul_pos hl hb).ne', ← area]; ring

/-- **THEOREM** (the density law for a weighted matter count). If on every null pencil every
emitter loses the same `b k > 0` over the pencil's interval, `b` is covariant along rays, and the
area law holds, the total weight of the pencil's family scales as `|t|` along every null ray. -/
theorem WeightedLostRegistrars.density_law {H : HorizonGeometry d} {ι : Type*}
    (L : WeightedLostRegistrars H ι) (b : (Fin d → ℝ) → ℝ) (hb : ∀ k, IsNull k → 0 < b k)
    (hcov : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → b (t • k) = |t| * b k)
    (hcommon : ∀ k, ∀ i ∈ (L.family k).emitters, ((L.family k).emitter i).lost.elapsed
      ((L.family k).clock i (L.start k)) ((L.family k).clock i (L.stop k)) = b k)
    (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k)
    {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    (L.family (t • k)).totalWeight = |t| * (L.family k).totalWeight :=
  weight_density_law H (fun k => (L.family k).totalWeight) b hb hcov
    (fun k hk => by
      rw [← (L.family k).pencilBits_common (hcommon k)]; exact area k hk) hk ht

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.countWSum_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.countWSum_one
#print axioms Unification.RegistrationCore.HorizonPencil.ledgerWSum_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.scale_ħ
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.scale_lost
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.pencilCount_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.pencilBits_common
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.pencilLedger_count
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.lostHeat_ge
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.lostHeat_eq
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.ofFamily_count
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.ofFamily_lostHeat
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.expand_count
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedFamily.expand_lostHeat
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.bits_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.heat_ge
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.heat_law
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.nullEnergy
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.area_law_of_density
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.density_of_area_law
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.einstein_of_lost_registrations
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.toWeighted_bits
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.toWeighted_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.heat_law_of_weighted
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.einstein_of_lost_registrations_of_weighted
#print axioms Unification.RegistrationCore.HorizonPencil.weighted_balance_iff_clausius
#print axioms Unification.RegistrationCore.HorizonPencil.weighted_balance_iff_einstein
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_einstein_of_weighted
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedHorizonCut.balance_at_iff
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedHorizonCut.balance_iff
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedHorizonCut.balance_of_saturated_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.weighted_einstein_iff_deficit_eq_merged
#print axioms Unification.RegistrationCore.HorizonPencil.weighted_einstein_of_horizonSaturated_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_iff_deficit_eq_merged_of_weighted
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_of_horizonSaturated_mergeFree_of_weighted
#print axioms Unification.RegistrationCore.HorizonPencil.weight_density_law
#print axioms Unification.RegistrationCore.HorizonPencil.weight_eq_of_area
#print axioms Unification.RegistrationCore.HorizonPencil.WeightedLostRegistrars.density_law
