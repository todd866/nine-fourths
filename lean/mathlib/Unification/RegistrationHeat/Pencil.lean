import Unification.RegistrationHeat.Horizon

/-!
# A pencil's bits are the registrations its crossing emitters lose

`Horizon.PencilRegistration` has a field `bits` per pencil and two inputs on it, the heat law
and the area law. Here `bits` is built from registrations, the heat law becomes a theorem, and
the area law is split into what the count proves and what it does not.

**What is counted, per emitter.** An emitter is a registration clock with its own heat ledger,
ticking at its thermal tick `ħ / (k_B T)` in its own proper time, and the reading of its own
clock at which it crosses the horizon. After that reading its count runs on; the outside record
of it does not advance again (`Horizon.lostCount_eq`). The emitter's lost count is its own count
made after the crossing: exactly the registrations of it that the outside can no longer make.

**The pencil.** A finite family of emitters, each with its own clock read along the pencil's
label (the affine parameter of the generator: a label for moments on the horizon, not a time).
`pencilCount`, the sum of the emitters' lost counts read along that label, is a `TickCount`
(`pencilCount`), and `pencilCount_elapsed` gives its increment over an interval as the sum of
the emitters' increments.

**THEOREMS (the count).**
* `emitter_elapsed_not_crossed`, `emitter_elapsed_crossing`, `emitter_elapsed_behind`: an
  emitter not yet across by the end of the interval contributes nothing; one crossing inside it
  contributes its own ticks from the crossing to the end; one already behind contributes every
  tick of its own count over the interval.
* `pencilBits_of_bifurcation`: if no emitter is behind at the start (the pencil starts at its
  bifurcation), only the emitters crossing in the interval contribute, each with its ticks
  after crossing. `pencilBits_uniform`: with a common tick and a common own-time window after
  crossing, the bits are (number crossing) × (window / tick).

**THEOREMS (the heat law).**
* `ledgerReparam`, `ledgerSum` (with `ledgerSum_reversible`): a ledger read along a relabelled
  history is a ledger; a finite family of ledgers at one temperature sums to a ledger.
* `lostLedger`: the part of an emitter's own ledger after its crossing is a `RegistrationHeat`
  whose count is its lost count (`Emitter.lost_count`): the heat law for lost registrations is
  the emitter's own heat law, restricted.
* `pencilLedger`, `pencilLedger_count`: the pencil's ledger, whose count is `pencilCount`.
* `LostRegistrars`: for every null generator a family and an interval, all emitters at `T_U`
  with `k_B = 1`, plus the **NAMED HYPOTHESIS** `flux_is_lost_heat`: the energy flux `δQ`
  across the pencil is the heat its emitters export for their lost registrations.
  `LostRegistrars.heat_ge`: `δQ ≥ T_U ln 2 · bits` for every null `k`;
  `LostRegistrars.heat_law`: with every emitter reversible, `δQ = T_U ln 2 · bits`.
  `LostRegistrars.toPencilRegistration`: these bits instantiate `PencilRegistration.bits`, with
  the heat law proved; only the area law is still an input.
* `LostRegistrars.thermalTick_eq`: an emitter at `T_U` with the horizon's `ħ` ticks once per
  `2π / κ` of its own proper time.

**THEOREMS (the null energy condition).**
* `LostRegistrars.nullEnergy`: the identification `flux_is_lost_heat` implies `NullEnergy` along
  every null generator. `flux_ne_lostHeat`: where the null energy condition fails along `k`, no
  family of emitters at `T_U` has the flux across that pencil as the heat of its lost
  registrations. The count itself stays monotone there (`pencilCount` is a `TickCount` with no
  energy condition); what fails is the identification of the flux with lost heat.
* `area_law_fails_of_shrinking`: where the area shrinks (`δA < 0`), no count of lost
  registrations satisfies `ln 2 · bits = η δA`.

**THEOREMS (the area law).**
* `integer_crossings_vanish` (sharp obstruction): if each crossing emitter loses the same `b > 0`
  bits whatever the generator, the number crossing is a natural number, and the area law holds
  on the whole null cone, then no emitter crosses any pencil and `δA = 0` on every null `k`.
  So a registrar density counted in whole registrars cannot give the area law on the whole cone;
  the per-emitter window has to depend on the normalisation of the generator. The reason is
  `deltaA_smul`: rescaling a null generator by `t` multiplies `δA` by `t²`.
  `LostRegistrars.uniform_crossings_vanish`: the same for emitters with one common tick and one
  common window after crossing (`pencilBits_uniform`).
* `LostBitsPerArea` (**NAMED HYPOTHESIS**): `bits = σ δA` on every null `k`, `σ` lost bits per
  unit area change. `area_law_of_density`: it gives the area law with `η = σ ln 2`;
  `density_of_area_law`: the area law gives it with `σ = η / ln 2`. `einstein_of_lost_registrations`:
  the lost-registration bits, the named flux identification, reversible emitters and the
  density give `(2π / ħη) T = R + f G` for a unique `f` in `d ≥ 3`, with `η = σ ln 2`.

**THEOREMS (the history).**
* `EmitterFamily.pencilCount_unending`: once an emitter whose clock reads past every bound is in
  the family, the pencil's count exceeds every bound. The pencil's count is a `TickCount` on the
  whole label, not on two moments.
* `LostRegistrars.pencilHeat_elapsed`: the two-moment ledger `pencilHeat` of `Horizon.lean` counts,
  between its moments, exactly the history's bits between `start k` and `stop k`.

**NOT SHOWN.** That the lost bits are proportional to Jacobson's area change `δA = c (k·R k)`.
The count proves locality in the interval (only crossing emitters count, `pencilBits_of_bifurcation`)
and, on a lattice cut, proportionality to the cross-section rather than to the volume
(`RegistrationHeat/AreaCut.lean`). Identifying that cross-section count with `δA` is
`LostBitsPerArea`; the density `σ` is an input and it fixes `η`.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real TickCount Horizon Jacobson Matrix

/-! ## Sums and relabellings of counts and ledgers -/

section Ledgers

variable {P Q : Type*} [Preorder P] [Preorder Q] {ι : Type*}

theorem tickCount_ext {A B : TickCount P} (h : A.count = B.count) : A = B := by
  cases A; cases B; cases h; rfl

/-- The sum of a finite family of counts. -/
noncomputable def countSum (s : Finset ι) (A : ι → TickCount P) : TickCount P :=
  ⟨fun p => ∑ i ∈ s, (A i).count p, fun _ _ h => Finset.sum_le_sum fun i _ => (A i).mono h⟩

/-- **THEOREM**. Ticks of a sum are the sum of the ticks. -/
theorem countSum_elapsed (s : Finset ι) (A : ι → TickCount P) (p q : P) :
    (countSum s A).elapsed p q = ∑ i ∈ s, (A i).elapsed p q := by
  simp [countSum, TickCount.elapsed, Finset.sum_sub_distrib]

/-- A ledger read along a relabelled history. -/
noncomputable def ledgerReparam (R : RegistrationHeat P) (φ : Q → P) (hφ : Monotone φ) :
    RegistrationHeat Q where
  count := R.count.reparam φ hφ
  kB := R.kB
  kB_pos := R.kB_pos
  T := R.T
  T_pos := R.T_pos
  ħ := R.ħ
  ħ_pos := R.ħ_pos
  heat q := R.heat (φ q)
  clausius p q h := R.clausius (φ p) (φ q) (hφ h)
  paid_only_registered _ _ h h0 := R.paid_only_registered _ _ (hφ h) h0

theorem ledgerReparam_reversible {R : RegistrationHeat P} (hR : R.Reversible) (φ : Q → P)
    (hφ : Monotone φ) : (ledgerReparam R φ hφ).Reversible :=
  fun p q h => hR (φ p) (φ q) (hφ h)

/-- A finite family of ledgers at one `k_B` and one temperature `T`, summed. -/
noncomputable def ledgerSum (s : Finset ι) (L : ι → RegistrationHeat P) {kB T ħ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) (hk : ∀ i ∈ s, (L i).kB = kB)
    (hTi : ∀ i ∈ s, (L i).T = T) : RegistrationHeat P where
  count := countSum s fun i => (L i).count
  kB := kB
  kB_pos := hkB
  T := T
  T_pos := hT
  ħ := ħ
  ħ_pos := hħ
  heat p := ∑ i ∈ s, (L i).heat p
  clausius p q h := by
    rw [countSum_elapsed, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have := (L i).clausius p q h
    rwa [hk i hi, hTi i hi] at this
  paid_only_registered p q h h0 := by
    rw [countSum_elapsed] at h0
    have h0' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (L i).count.elapsed_nonneg h).1 h0
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i hi => (L i).paid_only_registered p q h (h0' i hi)

/-- **THEOREM**. A sum of reversible ledgers is reversible. -/
theorem ledgerSum_reversible (s : Finset ι) (L : ι → RegistrationHeat P) {kB T ħ : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hħ : 0 < ħ) (hk : ∀ i ∈ s, (L i).kB = kB)
    (hTi : ∀ i ∈ s, (L i).T = T) (hR : ∀ i ∈ s, (L i).Reversible) :
    (ledgerSum s L hkB hT hħ hk hTi).Reversible := by
  intro p q h
  change ∑ i ∈ s, (L i).heat q - ∑ i ∈ s, (L i).heat p =
    T * (kB * Real.log 2 * (countSum s fun i => (L i).count).elapsed p q)
  rw [countSum_elapsed, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := hR i hi p q h
  unfold RegistrationHeat.entropy at this
  rwa [hk i hi, hTi i hi] at this

end Ledgers

/-! ## What one emitter loses -/

/-- The part of a count made after the reading `τh` of its own clock. -/
noncomputable def after (A : TickCount ℝ) (τh : ℝ) : TickCount ℝ :=
  ⟨fun τ => A.count (max τ τh) - A.count τh, fun _ _ h => by
    have := A.mono (max_le_max h (le_refl τh))
    linarith⟩

/-- **THEOREM**. For a thermal count, the part made after the crossing is `lostCount`: the
registrations the outside record never receives. -/
theorem after_insideCount {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (τh : ℝ) :
    after (insideCount τ₀ hτ₀) τh = lostCount τ₀ hτ₀ τh := by
  apply tickCount_ext
  funext τ
  simp only [after, insideCount, thermalCount, lostCount]
  rcases le_total τ τh with h | h
  · simp [max_eq_right h, min_eq_left h]
  · rw [max_eq_left h, min_eq_right h]; ring

/-- The part of a ledger after the reading `τh`: the heat exported for registrations made after
the crossing. -/
noncomputable def lostLedger (E : RegistrationHeat ℝ) (τh : ℝ) : RegistrationHeat ℝ where
  count := after E.count τh
  kB := E.kB
  kB_pos := E.kB_pos
  T := E.T
  T_pos := E.T_pos
  ħ := E.ħ
  ħ_pos := E.ħ_pos
  heat τ := E.heat (max τ τh) - E.heat τh
  clausius p q h := by
    have := E.clausius _ _ (max_le_max h (le_refl τh))
    simp only [TickCount.elapsed, after] at this ⊢
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact this
  paid_only_registered p q h h0 := by
    have := E.paid_only_registered _ _ (max_le_max h (le_refl τh)) (by
      simp only [TickCount.elapsed, after] at h0 ⊢; linarith)
    linarith

/-- **THEOREM**. The lost part of a reversible ledger is reversible. -/
theorem lostLedger_reversible {E : RegistrationHeat ℝ} (hE : E.Reversible) (τh : ℝ) :
    (lostLedger E τh).Reversible := by
  intro p q h
  have := hE _ _ (max_le_max h (le_refl τh))
  simp only [lostLedger, RegistrationHeat.entropy, TickCount.elapsed, after] at this ⊢
  rw [show E.heat (max q τh) - E.heat τh - (E.heat (max p τh) - E.heat τh) =
    E.heat (max q τh) - E.heat (max p τh) by ring, this]
  ring

/-- An emitter: a registration clock with its own heat ledger on its own proper time, ticking at
its thermal tick `ħ / (k_B T)`, and the reading of its own clock at which it crosses. -/
structure Emitter where
  /-- The emitter's own ledger: its count of registrations and the heat it exports. -/
  ledger : RegistrationHeat ℝ
  /-- It ticks once per thermal tick of its own proper time. -/
  at_thermal_tick : ∀ τ, ledger.count.count τ = τ / ledger.thermalTick
  /-- The reading of its own clock at which it crosses the horizon. -/
  cross : ℝ

namespace Emitter

variable (E : Emitter)

theorem tick_pos : 0 < E.ledger.thermalTick :=
  div_pos E.ledger.ħ_pos (mul_pos E.ledger.kB_pos E.ledger.T_pos)

/-- Registrations of the emitter the outside can no longer make. -/
noncomputable def lost : TickCount ℝ := lostCount E.ledger.thermalTick E.tick_pos E.cross

/-- The emitter's ledger for its lost registrations. -/
noncomputable def lostHeat : RegistrationHeat ℝ := lostLedger E.ledger E.cross

theorem count_eq_inside : E.ledger.count = insideCount E.ledger.thermalTick E.tick_pos :=
  tickCount_ext (funext E.at_thermal_tick)

/-- **THEOREM**. The lost-heat ledger counts exactly the lost registrations: the heat law for the
registrations the outside can no longer make is the emitter's own heat law after its crossing. -/
theorem lost_count : E.lostHeat.count = E.lost := by
  rw [lostHeat, lostLedger]
  simp only
  rw [count_eq_inside, after_insideCount]
  rfl

end Emitter

/-! ## A family of emitters crossing one pencil -/

/-- Emitters crossing one pencil. `clock i s` is the reading of emitter `i`'s own clock at the
pencil's label `s`. -/
structure EmitterFamily (ι : Type*) where
  emitters : Finset ι
  emitter : ι → Emitter
  clock : ι → ℝ → ℝ
  clock_mono : ∀ i, Monotone (clock i)

namespace EmitterFamily

variable {ι : Type*} (F : EmitterFamily ι)

/-- Emitter `i`'s lost count read along the pencil's label. -/
noncomputable def lostAlong (i : ι) : TickCount ℝ := (F.emitter i).lost.reparam (F.clock i) (F.clock_mono i)

/-- **The pencil's count**: registrations of its emitters the outside can no longer make, read
along the pencil's label. A `TickCount` with no energy condition. -/
noncomputable def pencilCount : TickCount ℝ := countSum F.emitters F.lostAlong

/-- **THEOREM**. The pencil's bits over an interval are the sum of its emitters' lost-count
increments over that interval, each read on its own clock. -/
theorem pencilCount_elapsed (p q : ℝ) :
    F.pencilCount.elapsed p q =
      ∑ i ∈ F.emitters, (F.emitter i).lost.elapsed (F.clock i p) (F.clock i q) :=
  countSum_elapsed _ _ p q

/-- **THEOREM**. An emitter not across by the end of the interval contributes nothing. -/
theorem emitter_elapsed_not_crossed {i : ι} {p q : ℝ} (hpq : p ≤ q)
    (h : F.clock i q ≤ (F.emitter i).cross) :
    (F.emitter i).lost.elapsed (F.clock i p) (F.clock i q) = 0 := by
  simp only [TickCount.elapsed, Emitter.lost]
  rw [lostCount_before _ _ h, lostCount_before _ _ ((F.clock_mono i hpq).trans h), sub_zero]

/-- **THEOREM**. An emitter crossing inside the interval contributes its own ticks from the
crossing to the end of the interval. -/
theorem emitter_elapsed_crossing {i : ι} {p q : ℝ} (hp : F.clock i p ≤ (F.emitter i).cross)
    (hq : (F.emitter i).cross ≤ F.clock i q) :
    (F.emitter i).lost.elapsed (F.clock i p) (F.clock i q) =
      (F.clock i q - (F.emitter i).cross) / (F.emitter i).ledger.thermalTick := by
  simp only [TickCount.elapsed, Emitter.lost]
  rw [lostCount_before _ _ hp, sub_zero]
  simp [lostCount, min_eq_right hq]

/-- **THEOREM**. An emitter already behind at the start contributes every tick of its own count
over the interval: its count runs on, and none of it reaches the outside. -/
theorem emitter_elapsed_behind {i : ι} {p q : ℝ} (hpq : p ≤ q)
    (h : (F.emitter i).cross ≤ F.clock i p) :
    (F.emitter i).lost.elapsed (F.clock i p) (F.clock i q) =
      (F.clock i q - F.clock i p) / (F.emitter i).ledger.thermalTick := by
  simp only [Emitter.lost]
  rw [lostCount_after _ _ h (F.clock_mono i hpq)]
  simp only [TickCount.elapsed, insideCount, thermalCount]
  ring

/-- The emitters across by the label `q`. -/
noncomputable def crossedBy (q : ℝ) : Finset ι :=
  F.emitters.filter fun i => (F.emitter i).cross ≤ F.clock i q

/-- **THEOREM** (only crossings count). If no emitter is behind at the start of the interval, the
pencil's bits are the sum, over the emitters crossing in the interval, of each one's own ticks
from its crossing to the end of the interval. -/
theorem pencilBits_of_bifurcation {p q : ℝ} (hpq : p ≤ q)
    (hstart : ∀ i ∈ F.emitters, F.clock i p ≤ (F.emitter i).cross) :
    F.pencilCount.elapsed p q =
      ∑ i ∈ F.crossedBy q,
        (F.clock i q - (F.emitter i).cross) / (F.emitter i).ledger.thermalTick := by
  rw [pencilCount_elapsed, crossedBy, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  split_ifs with hc
  · exact F.emitter_elapsed_crossing (hstart i hi) hc
  · exact F.emitter_elapsed_not_crossed hpq (not_le.1 hc).le

/-- **THEOREM**. With a common tick `τ₀` and a common window `Δ` of own proper time from crossing
to the end of the interval, the pencil's bits are (number crossing) × `Δ / τ₀`. -/
theorem pencilBits_uniform {p q : ℝ} (hpq : p ≤ q)
    (hstart : ∀ i ∈ F.emitters, F.clock i p ≤ (F.emitter i).cross) {τ₀ Δ : ℝ}
    (htick : ∀ i ∈ F.crossedBy q, (F.emitter i).ledger.thermalTick = τ₀)
    (hwin : ∀ i ∈ F.crossedBy q, F.clock i q - (F.emitter i).cross = Δ) :
    F.pencilCount.elapsed p q = (F.crossedBy q).card * (Δ / τ₀) := by
  rw [F.pencilBits_of_bifurcation hpq hstart,
    Finset.sum_congr rfl fun i hi => by rw [hwin i hi, htick i hi], Finset.sum_const,
    nsmul_eq_mul]

/-- Heat exported up to the label `s` for the registrations the outside can no longer make. -/
noncomputable def lostHeat (s : ℝ) : ℝ :=
  ∑ i ∈ F.emitters, (F.emitter i).lostHeat.heat (F.clock i s)

/-- The pencil's ledger: its emitters' lost-heat ledgers, read along the label and summed. -/
noncomputable def pencilLedger {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T) : RegistrationHeat ℝ :=
  ledgerSum F.emitters
    (fun i => ledgerReparam (F.emitter i).lostHeat (F.clock i) (F.clock_mono i))
    one_pos hT hħ hk hTi

/-- **THEOREM**. The pencil ledger's count is the pencil's count of lost registrations. -/
theorem pencilLedger_count {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T) : (F.pencilLedger hT hħ hk hTi).count = F.pencilCount := by
  apply tickCount_ext
  funext s
  change ∑ i ∈ F.emitters, (F.emitter i).lostHeat.count.count (F.clock i s) =
    ∑ i ∈ F.emitters, (F.emitter i).lost.count (F.clock i s)
  simp only [Emitter.lost_count]

theorem pencilLedger_heat {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T) (s : ℝ) : (F.pencilLedger hT hħ hk hTi).heat s = F.lostHeat s := rfl

/-- **THEOREM** (Clausius for the pencil). The heat exported for lost registrations over an
interval is at least `T ln 2` times the pencil's bits (`k_B = 1`). -/
theorem lostHeat_ge {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T) {p q : ℝ} (hpq : p ≤ q) :
    T * (Real.log 2 * F.pencilCount.elapsed p q) ≤ F.lostHeat q - F.lostHeat p := by
  have := (F.pencilLedger hT hħ hk hTi).clausius p q hpq
  rw [pencilLedger_count] at this
  change T * (1 * Real.log 2 * _) ≤ F.lostHeat q - F.lostHeat p at this
  rwa [one_mul] at this

/-- **THEOREM**. With every emitter reversible, the heat exported for lost registrations is
exactly `T ln 2` times the pencil's bits. -/
theorem lostHeat_eq {T : ℝ} (hT : 0 < T) {ħ : ℝ} (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T)
    (hR : ∀ i ∈ F.emitters, (F.emitter i).ledger.Reversible) {p q : ℝ}
    (hpq : p ≤ q) : F.lostHeat q - F.lostHeat p = T * (Real.log 2 * F.pencilCount.elapsed p q) := by
  have := ledgerSum_reversible F.emitters
    (fun i => ledgerReparam (F.emitter i).lostHeat (F.clock i) (F.clock_mono i))
    one_pos hT hħ hk hTi
    (fun i hi => ledgerReparam_reversible (lostLedger_reversible (hR i hi) _) _ _) p q hpq
  have hc := congrArg (fun A : TickCount ℝ => A.elapsed p q) (F.pencilLedger_count hT hħ hk hTi)
  change F.lostHeat q - F.lostHeat p =
    T * (1 * Real.log 2 * (F.pencilLedger hT hħ hk hTi).count.elapsed p q) at this
  rw [this, hc, one_mul]

end EmitterFamily

/-! ## The heat law at the horizon, derived -/

variable {d : ℕ}

/-- For every null generator `k` of a local Rindler horizon, a family of emitters crossing its
pencil and an interval `start k ≤ stop k` of the pencil's label, every emitter at the Unruh
temperature with `k_B = 1`. -/
structure LostRegistrars (H : HorizonGeometry d) (ι : Type*) where
  family : (Fin d → ℝ) → EmitterFamily ι
  start : (Fin d → ℝ) → ℝ
  stop : (Fin d → ℝ) → ℝ
  start_le : ∀ k, start k ≤ stop k
  kB_eq : ∀ k, ∀ i ∈ (family k).emitters, ((family k).emitter i).ledger.kB = 1
  T_eq : ∀ k, ∀ i ∈ (family k).emitters, ((family k).emitter i).ledger.T = H.TU
  /-- **NAMED HYPOTHESIS** (the flux is lost heat): the energy flux `δQ` across the pencil is the
  heat its emitters export, over the interval, for the registrations the outside can no longer
  make. -/
  flux_is_lost_heat : ∀ k, IsNull k →
    H.deltaQ k = (family k).lostHeat (stop k) - (family k).lostHeat (start k)

namespace LostRegistrars

variable {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)

/-- The pencil's bits: registrations lost across the pencil of `k` over its interval. -/
noncomputable def bits (k : Fin d → ℝ) : ℝ :=
  (L.family k).pencilCount.elapsed (L.start k) (L.stop k)

theorem bits_nonneg (k : Fin d → ℝ) : 0 ≤ L.bits k :=
  (L.family k).pencilCount.elapsed_nonneg (L.start_le k)

/-- **THEOREM** (the heat law, inequality). `δQ ≥ T_U ln 2 · bits` along every null generator. -/
theorem heat_ge (k : Fin d → ℝ) (hk : IsNull k) : H.TU * (Real.log 2 * L.bits k) ≤ H.deltaQ k := by
  rw [L.flux_is_lost_heat k hk]
  exact (L.family k).lostHeat_ge (horizon_TU_pos H) H.ħ_pos (L.kB_eq k) (L.T_eq k) (L.start_le k)

/-- Every emitter's ledger is reversible (equilibrium). -/
def Reversible : Prop := ∀ k, ∀ i ∈ (L.family k).emitters, ((L.family k).emitter i).ledger.Reversible

/-- **THEOREM** (the heat law). With reversible emitters, `δQ = T_U ln 2 · bits` along every null
generator: `PencilRegistration.heat_law` derived from the emitters' own ledgers and the named
flux identification. -/
theorem heat_law (hR : L.Reversible) (k : Fin d → ℝ) (hk : IsNull k) :
    H.deltaQ k = H.TU * (Real.log 2 * L.bits k) := by
  rw [L.flux_is_lost_heat k hk]
  exact (L.family k).lostHeat_eq (horizon_TU_pos H) H.ħ_pos (L.kB_eq k) (L.T_eq k) (hR k)
    (L.start_le k)

/-- **THEOREM**. An emitter at `T_U` whose ledger uses the horizon's `ħ` ticks once per `2π / κ`
of its own proper time. -/
theorem thermalTick_eq {k : Fin d → ℝ} {i : ι} (hi : i ∈ (L.family k).emitters)
    (hħ : ((L.family k).emitter i).ledger.ħ = H.ħ) :
    ((L.family k).emitter i).ledger.thermalTick = 2 * Real.pi / H.κ := by
  rw [RegistrationHeat.thermalTick, hħ, L.kB_eq k i hi, L.T_eq k i hi, H.unruh_temp, one_mul]
  have := H.ħ_pos.ne'; have := H.κ_pos.ne'; have := Real.pi_pos.ne'
  field_simp

/-- **CONSTRUCTION**. The pencil's lost-registration bits instantiate `PencilRegistration.bits`;
the heat law is `heat_law`, and the area law is the remaining input. -/
noncomputable def toPencilRegistration (hR : L.Reversible)
    (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k) : PencilRegistration H where
  bits := L.bits
  heat_law := L.heat_law hR
  area_law := area

theorem toPencilRegistration_bits (hR : L.Reversible)
    (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k) :
    (L.toPencilRegistration hR area).bits = L.bits := rfl


end LostRegistrars

/-! ## The null energy condition -/

/-- **THEOREM**. If the flux across the pencil of `k` is the heat a family of emitters at `T_U`
exports for its lost registrations over some interval, the null energy condition holds along `k`. -/
theorem nullEnergy_of_lostHeat (H : HorizonGeometry d) {k : Fin d → ℝ} (hk : IsNull k)
    {ι : Type*} (F : EmitterFamily ι) (hkB : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hT : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = H.TU) {p q : ℝ} (hpq : p ≤ q)
    (hQ : H.deltaQ k = F.lostHeat q - F.lostHeat p) : NullEnergy H k := by
  have h1 := F.lostHeat_ge (horizon_TU_pos H) H.ħ_pos hkB hT hpq
  have h2 := mul_nonneg (horizon_TU_pos H).le
    (mul_nonneg (Real.log_pos one_lt_two).le (F.pencilCount.elapsed_nonneg hpq))
  rw [← hQ, H.heat_flux k hk] at h1
  unfold NullEnergy
  by_contra hn
  push Not at hn
  have := mul_neg_of_pos_of_neg (mul_pos H.κ_pos H.c_pos) hn
  linarith

/-- **THEOREM**. The named flux identification implies the null energy condition along every null
generator. -/
theorem LostRegistrars.nullEnergy {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (k : Fin d → ℝ) (hk : IsNull k) : NullEnergy H k :=
  nullEnergy_of_lostHeat H hk (L.family k) (L.kB_eq k) (L.T_eq k) (L.start_le k)
    (L.flux_is_lost_heat k hk)

/-- **THEOREM**. Where the null energy condition fails along `k`, no family of emitters at the
Unruh temperature has the flux across that pencil as the heat of its lost registrations, over any
interval. The pencil's count is still a `TickCount`; the identification is what fails. -/
theorem flux_ne_lostHeat (H : HorizonGeometry d) {k : Fin d → ℝ} (hk : IsNull k)
    (hN : ¬ NullEnergy H k) {ι : Type*} (F : EmitterFamily ι)
    (hkB : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hT : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = H.TU) {p q : ℝ} (hpq : p ≤ q) :
    H.deltaQ k ≠ F.lostHeat q - F.lostHeat p :=
  fun hQ => hN (nullEnergy_of_lostHeat H hk F hkB hT hpq hQ)

/-- **THEOREM**. Where the area of the pencil shrinks, no count of registrations satisfies the
area law over any interval: a count never runs backwards. -/
theorem area_law_fails_of_shrinking (H : HorizonGeometry d) {k : Fin d → ℝ}
    (hA : H.deltaA k < 0) (A : TickCount ℝ) {p q : ℝ} (hpq : p ≤ q) :
    Real.log 2 * A.elapsed p q ≠ H.η * H.deltaA k := by
  have h1 := mul_nonneg (Real.log_pos one_lt_two).le (A.elapsed_nonneg hpq)
  have h2 := mul_neg_of_pos_of_neg H.η_pos hA
  intro h; linarith

/-! ## The area law -/

/-- **THEOREM**. Rescaling a null generator by `t ≠ 0` gives a null generator and multiplies the
first-order area change by `t²`. -/
theorem deltaA_smul (H : HorizonGeometry d) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ}
    (ht : t ≠ 0) : IsNull (t • k) ∧ H.deltaA (t • k) = t ^ 2 * H.deltaA k := by
  have scale (R : Matrix (Fin d) (Fin d) ℝ) :
      (t • k) ⬝ᵥ (R *ᵥ (t • k)) = t ^ 2 * (k ⬝ᵥ (R *ᵥ k)) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have htk : IsNull (t • k) := by
    refine ⟨?_, smul_ne_zero ht hk.2⟩
    unfold minkowskiForm
    rw [scale, show k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 from hk.1, mul_zero]
  refine ⟨htk, ?_⟩
  rw [H.raychaudhuri_area _ htk, H.raychaudhuri_area _ hk, scale, mul_left_comm]

/-- **THEOREM** (obstruction: whole registrars cannot carry the area law on the whole cone). If
the bits lost across every null pencil are a natural number `N k` of registrars times one fixed
`b > 0` bits each, and the area law `ln 2 · bits = η δA` holds on every null generator, then no
registrar crosses any pencil and `δA = 0` along every null generator. -/
theorem integer_crossings_vanish (H : HorizonGeometry d) {b : ℝ} (hb : 0 < b)
    (N : (Fin d → ℝ) → ℕ)
    (area : ∀ k, IsNull k → Real.log 2 * ((N k : ℝ) * b) = H.η * H.deltaA k)
    (k : Fin d → ℝ) (hk : IsNull k) : N k = 0 ∧ H.deltaA k = 0 := by
  have hl := Real.log_pos one_lt_two
  have ha : 0 < Real.log 2 * b := mul_pos hl hb
  have hA : ∀ k, IsNull k → H.η * H.deltaA k = Real.log 2 * b * N k := by
    intro k hk; rw [← area k hk]; ring
  have hN : N k = 0 := by
    let t : ℝ := ((N k : ℝ) + 1)⁻¹
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨htk, sc⟩ := deltaA_smul H hk ht.ne'
    have eq : (N (t • k) : ℝ) = t ^ 2 * N k := by
      apply mul_left_cancel₀ ha.ne'
      rw [← hA _ htk, sc, mul_left_comm, hA _ hk]; ring
    have small : (N (t • k) : ℝ) < 1 := by
      rw [eq]
      change ((N k : ℝ) + 1)⁻¹ ^ 2 * N k < 1
      rw [inv_pow, inv_mul_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (N k)]
    have zero : N (t • k) = 0 := Nat.lt_one_iff.mp (by exact_mod_cast small)
    rw [zero, Nat.cast_zero] at eq
    exact_mod_cast (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ ht.ne')
  refine ⟨hN, ?_⟩
  have := hA k hk
  rw [hN, Nat.cast_zero, mul_zero] at this
  exact (mul_eq_zero.mp this).resolve_left H.η_pos.ne'

namespace LostRegistrars

variable {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)

/-- **THEOREM** (the obstruction for crossing emitters). If every pencil starts at its
bifurcation and every emitter crossing it has one common tick `τ₀` and one common window `Δ`
after crossing, the same for every generator, and the area law holds on every null generator,
then no emitter crosses any null pencil and `δA = 0` along every null generator. -/
theorem uniform_crossings_vanish {τ₀ Δ : ℝ} (hτ₀ : 0 < τ₀) (hΔ : 0 < Δ)
    (hstart : ∀ k, ∀ i ∈ (L.family k).emitters,
      (L.family k).clock i (L.start k) ≤ ((L.family k).emitter i).cross)
    (htick : ∀ k, ∀ i ∈ (L.family k).crossedBy (L.stop k),
      ((L.family k).emitter i).ledger.thermalTick = τ₀)
    (hwin : ∀ k, ∀ i ∈ (L.family k).crossedBy (L.stop k),
      (L.family k).clock i (L.stop k) - ((L.family k).emitter i).cross = Δ)
    (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k)
    (k : Fin d → ℝ) (hk : IsNull k) :
    (L.family k).crossedBy (L.stop k) = ∅ ∧ H.deltaA k = 0 := by
  have hbits : ∀ k, L.bits k = ((L.family k).crossedBy (L.stop k)).card * (Δ / τ₀) := fun k =>
    (L.family k).pencilBits_uniform (L.start_le k) (hstart k) (htick k) (hwin k)
  obtain ⟨h0, hA⟩ := integer_crossings_vanish H (div_pos hΔ hτ₀)
    (fun k => ((L.family k).crossedBy (L.stop k)).card)
    (fun k hk => by rw [← hbits k]; exact area k hk) k hk
  exact ⟨Finset.card_eq_zero.mp h0, hA⟩

/-- **NAMED HYPOTHESIS** (lost bits per unit area): the bits lost across every null pencil are
`σ` times its area change. -/
def LostBitsPerArea (σ : ℝ) : Prop := ∀ k, IsNull k → L.bits k = σ * H.deltaA k

/-- **THEOREM**. A density of `σ` lost bits per unit area gives the area law with
`η = σ ln 2`. -/
theorem area_law_of_density {σ : ℝ} (hσ : L.LostBitsPerArea σ) (hη : H.η = σ * Real.log 2) :
    ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k := by
  intro k hk; rw [hσ k hk, hη]; ring

/-- **THEOREM**. Conversely, the area law is a density of `η / ln 2` lost bits per unit area. -/
theorem density_of_area_law (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k) :
    L.LostBitsPerArea (H.η / Real.log 2) := by
  intro k hk
  have := (Real.log_pos one_lt_two).ne'
  rw [div_mul_eq_mul_div, eq_div_iff this, ← area k hk, mul_comm]

/-- **THEOREM** (Einstein from lost registrations). In dimension `d ≥ 3`: the pencils' bits are
the registrations their emitters lose, the flux is the heat of those registrations (named), the
emitters are reversible at `T_U`, and the bits are `σ` per unit area change (named), with
`η = σ ln 2`. Then `(2π / ħη) T = R + f G` for a unique `f`. -/
theorem einstein_of_lost_registrations (hd : 3 ≤ d) (hR : L.Reversible) {σ : ℝ}
    (hσ : L.LostBitsPerArea σ) (hη : H.η = σ * Real.log 2) :
    ∃! f : ℝ, couplingConstant H.ħ H.η • H.T = H.R + f • minkowskiMatrix d :=
  einstein_of_registration hd (L.toPencilRegistration hR (L.area_law_of_density hσ hη))

end LostRegistrars

/-! ## The pencil as a history -/

theorem lostCount_nonneg {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (τh τ : ℝ) : 0 ≤ (lostCount τ₀ hτ₀ τh).count τ :=
  div_nonneg (sub_nonneg.2 (min_le_left τ τh)) hτ₀.le

/-- **THEOREM** (the pencil's count is unending). If one emitter of the family has a clock that
reads past every value along the pencil's label, the pencil's count of lost registrations exceeds
every bound: after its crossing that emitter's count runs on and none of it reaches the outside. -/
theorem EmitterFamily.pencilCount_unending {ι : Type*} (F : EmitterFamily ι) {i : ι}
    (hi : i ∈ F.emitters) (hclock : ∀ K : ℝ, ∃ s, K ≤ F.clock i s) : F.pencilCount.Unending := by
  intro K
  obtain ⟨τ, hτ⟩ := lostCount_unending (F.emitter i).tick_pos (F.emitter i).cross K
  obtain ⟨s, hs⟩ := hclock τ
  refine ⟨s, lt_of_lt_of_le hτ ?_⟩
  have h1 : (lostCount _ (F.emitter i).tick_pos (F.emitter i).cross).count τ ≤
      (F.lostAlong i).count s := (lostCount _ (F.emitter i).tick_pos (F.emitter i).cross).mono hs
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun j => (F.lostAlong j).count s)
    (fun j _ => lostCount_nonneg (F.emitter j).tick_pos _ _) hi

/-- **THEOREM** (two moments of the history). With reversible emitters and the area law, the
two-moment ledger `pencilHeat` of `Horizon.lean` for the resulting `HorizonThermo` counts, between
its two moments, exactly the bits of the history `pencilCount` between `start k` and `stop k`. -/
theorem LostRegistrars.pencilHeat_elapsed {H : HorizonGeometry d} {ι : Type*}
    (L : LostRegistrars H ι) (hR : L.Reversible)
    (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k) {k : Fin d → ℝ}
    (hk : IsNull k) (hN : NullEnergy (L.toPencilRegistration hR area).toThermo.toHorizonGeometry k) :
    (pencilHeat (L.toPencilRegistration hR area).toThermo hk hN).count.elapsed false true =
      (L.family k).pencilCount.elapsed (L.start k) (L.stop k) := by
  have hl := (Real.log_pos one_lt_two).ne'
  change (if true = true then H.η * H.deltaA k / Real.log 2 else 0) -
    (if false = true then H.η * H.deltaA k / Real.log 2 else 0) = L.bits k
  simp only [ite_true, Bool.false_eq_true, ite_false, sub_zero]
  rw [← area k hk]
  field_simp

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.tickCount_ext
#print axioms Unification.RegistrationCore.HorizonPencil.countSum_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.ledgerReparam_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.ledgerSum_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.after_insideCount
#print axioms Unification.RegistrationCore.HorizonPencil.lostLedger_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.tick_pos
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.count_eq_inside
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.lost_count
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.pencilCount_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.emitter_elapsed_not_crossed
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.emitter_elapsed_crossing
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.emitter_elapsed_behind
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.pencilBits_of_bifurcation
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.pencilBits_uniform
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.pencilLedger_count
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.pencilLedger_heat
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.lostHeat_ge
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.lostHeat_eq
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.bits_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.heat_ge
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.heat_law
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.thermalTick_eq
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.toPencilRegistration_bits
#print axioms Unification.RegistrationCore.HorizonPencil.nullEnergy_of_lostHeat
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.nullEnergy
#print axioms Unification.RegistrationCore.HorizonPencil.flux_ne_lostHeat
#print axioms Unification.RegistrationCore.HorizonPencil.area_law_fails_of_shrinking
#print axioms Unification.RegistrationCore.HorizonPencil.deltaA_smul
#print axioms Unification.RegistrationCore.HorizonPencil.integer_crossings_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.uniform_crossings_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.area_law_of_density
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.density_of_area_law
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.einstein_of_lost_registrations
#print axioms Unification.RegistrationCore.HorizonPencil.lostCount_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.pencilCount_unending
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.pencilHeat_elapsed
