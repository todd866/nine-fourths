import Unification.RegistrationHeat.TickAction
import Unification.RegistrationHeat.LightRecord

/-!
# Radiation at a horizon, and absorption as the join of light and matter

Section L of `docs/archive/REGISTRATION_HEAT_LOG.md` proved that light (the pattern the record does
not read) keeps no count and pays no heat until it is absorbed, so that under `flux_is_lost_heat`
light crossing a horizon unabsorbed adds nothing to `δQ`; it left open whether the horizon's ledger
counts absorptions beyond the cut or the pricing fails for radiation. This module decides it in the
continuum form of the horizon ledger (`HorizonPencil.ContinuumPencils`), and joins light and matter
at absorption.

**§1. A stream crossing the pencils.** `StreamPencils`: crossings are patterns at density `N`, each
with energy `e` along a covector `ℓ`, on a horizon geometry whose `T` is the matter they make,
`T = N e ℓℓ` (the input `T_eq`, as in `MatterSubstrate.MatterPencils`). For `ℓ` the lowered null
vector of `k_L` this is `LightRecord.streamTensor` (`T_eq_stream`): nonnegative on every vector and
traceless (`stream_nonneg`, `stream_traceless`).

**§2. Unabsorbed: the pricing fails, by proof.** If the ledger charges each crossing its own
registrations after the crossing (the emitter clock `r` of the continuum ledger), light keeps none
(`LightSubstrate.unregistered_count_zero`; `r = 0`), so its count is zero (`unabsorbed_bits_zero`).
Then `flux_is_lost_heat` fails on every generator the stream crosses (`unabsorbed_flux_fails`), and
under the area law with `σ ≠ 0` the stream does not focus the horizon (`unabsorbed_no_focus`): the
null–null part of the field equation fails for every coupling `α ≠ 0`
(`unabsorbed_not_einstein`).

**§3. Absorbed beyond the cut.** `Absorbers`: the ledger instead charges each crossing pattern the
registrations its absorber makes of it beyond the cut. Inputs: the fraction `f` of crossing
patterns absorbed beyond the cut; the absorber reads both the energy it receives and the horizon's
temperature on its own clock, so both are divided by the same count ratio `D k > 0` (the content of
`LightSubstrate.received_over_emitted`: received rates are emitted rates times a ratio of counts);
and the **NAMED HYPOTHESIS** `ledger`: the horizon's count per crossing is the absorber's
registrations of it at Landauer's floor, `f · e_A / (t_A ln 2)` (the saturated case of
`TickAction.bits_le_budget`). `AbsorbedBeyond` is `f = 1`.
* `absorbed_bits_rate`: the count ratio cancels: bits per crossing `= f κ e (ℓ·k) / (T_U ln 2)`.
* `T_as_absorbed_count`: `f · k·T k = (ħ ln 2 / 2π) · (n r / τ₀)`: the null–null stress the
  ledger sees is the action `ħ ln 2 / 2π` per absorption bit, the same action per bit as matter
  (`MatterSubstrate.MatterPencils.flux_iff_action`).
* `covariant`: the absorption count is quadratic along every null ray (D″'s `Covariant`).
* `flux_iff_absorbed`: on every generator the stream crosses, `δQ = T_U ln 2 · bits` holds exactly
  when `f = 1`. `flux_all`: under `AbsorbedBeyond` it holds on the whole cone, with no condition on
  any action (unlike matter, whose own ticks need `act = ħ ln 2 / 2π`).
* `area_law_iff_fraction`: the area law reads `f (2π / ħ ln 2) k·T k = σ k·R k`: the curvature the
  ledger sources is `f` times the stream's.
* `exists_absorbers`: every stream geometry carries such a ledger for every `f`; the inputs are
  consistent.

**§4. Absorption: light becomes matter.** `absorption_bookkeeping`: when the absorber's cut grows
`s ⊆ S`, the energy moved `ΔE = tied S − tied s = free s − free S ≥ 0`, tied + free conserved
(`MatterSubstrate.absorb`, `tied_mono`); the absorber's ledger pays at least `k_B T ln 2` per bit
it gains; under the NAMED HYPOTHESIS that the heat is drawn from `ΔE` (`hpaid`) it gains at most
`ΔE / (k_B T ln 2)` bits, and one bit needs `ΔE ≥ k_B T ln 2` (`one_bit_threshold`). The count does
not fix `ΔE`: rescaling the pattern by `c` multiplies `ΔE` by `‖c‖²` with the same modes registered
(`moved_smul`).

**§5. Delayed absorption.** `Delay d`: a reversible whole `Bool × Bool × Fin (d + 2)`, registered
bit, light bit, and an unread stage that fixes where the swap happens. Along each history that
starts at stage `0`,
the registered bit keeps its value for `d` steps and takes up the light at step `d + 1`
(`Delay.read_before`, `Delay.read_after`). The record's count over its ensemble is not delayed:
it merges one bit at every step after the first (`Delay.count`), because in a whole with no clock
every step is the absorbing step of some history. In general: no whole schedules an absorption at
the same step `d ≥ 1` for every history (`no_scheduled_absorption`), and an overwrite record of a
reversible whole whose count is zero after two steps keeps count zero for ever
(`no_delayed_count`). "Count zero for `d` steps, then one bit" holds per history of the read
sector, not for the record's count.

**§6. The expansion the fractional ledger sources.** The ledger fixes only the null–null equation;
on a flat homogeneous expansion it is `Ḣ = −4πG Σ f_i (ρ_i + p_i)` (`Expansion.NullNull`, NAMED
HYPOTHESIS with the FRW COMPARISON). While the fractions are fixed, `3H² − 8πG Σ f_i ρ_i` is a
constant (`Expansion.lambdaEff_const`); where a species stops being charged it jumps by `8πG ρ` of
that species at that point (`Expansion.lambda_jump`, `Expansion.stop_one_jump`); and the Friedmann
equation in `f · ρ` agrees with the null–null equation exactly where `Σ ḟ_i ρ_i = 0`
(`Expansion.naive_nullNull_iff`).
-/

namespace Unification.RegistrationCore.RadiationHorizon

open Unification.RegistrationCore Unification.RegistrationCore.HorizonPencil Jacobson Matrix
open Unification.MatterSubstrate TimeFromReversibleWhole LightSubstrate

noncomputable section

variable {d : ℕ}

/-! ## §1. A stream crossing the pencils -/

/-- Continuum pencils crossed by a stream of patterns: `N` per unit volume, each with energy `e`
along the covector `ℓ`, so `N (ℓ·k)` crossings per unit label per unit cross-section of the pencil
of `k`; the geometry's matter is the stream (`T_eq`). The field `r` of the continuum ledger is what
the ledger charges per crossing; what it is, is the question of §2 and §3. -/
structure StreamPencils (H : HorizonGeometry d) extends ContinuumPencils H where
  N : ℝ
  e : ℝ
  ℓ : Fin d → ℝ
  /-- The geometry's matter is the stream. -/
  T_eq : H.T = matterT (N * e) ℓ
  n_eq : ∀ k, n k = N * (ℓ ⬝ᵥ k)

namespace StreamPencils

variable {H : HorizonGeometry d} (P : StreamPencils H)

/-- **THEOREM**. `k·T k = N e (ℓ·k)²`. -/
theorem null_stress (k : Fin d → ℝ) : k ⬝ᵥ (H.T *ᵥ k) = P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2 := by
  rw [P.T_eq, matterT_null]

end StreamPencils

/-- **THEOREM**. For `ℓ` the lowered null vector of `k_L`, the stream's matter is
`LightRecord.streamTensor`. -/
theorem T_eq_stream (ρ : ℝ) (kL : Fin d → ℝ) :
    matterT ρ (LightRecord.lower kL) = LightRecord.streamTensor ρ kL := rfl

/-- **THEOREM**. A stream of nonnegative density along a lowered vector is nonnegative on every
vector. -/
theorem stream_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (kL k : Fin d → ℝ) :
    0 ≤ k ⬝ᵥ (matterT ρ (LightRecord.lower kL) *ᵥ k) := by
  rw [T_eq_stream]; exact LightRecord.streamTensor_nonneg hρ kL k

/-- **THEOREM**. A stream along a lowered null vector is traceless. -/
theorem stream_traceless (ρ : ℝ) {kL : Fin d → ℝ} (hkL : IsNull kL) :
    minkowskiTrace (matterT ρ (LightRecord.lower kL)) = 0 := by
  rw [T_eq_stream]; exact LightRecord.streamTensor_traceless ρ hkL

/-! ## §2. Unabsorbed: the pricing fails -/

namespace StreamPencils

variable {H : HorizonGeometry d} (P : StreamPencils H)

/-- **THEOREM**. If the ledger charges each crossing its own registrations after the crossing and
the patterns keep none (`r = 0`: light), the pencil's count is zero. -/
theorem unabsorbed_bits_zero (hr : ∀ k, P.r k = 0) (k : Fin d → ℝ) : P.bits k = 0 := by
  rw [P.bits_eq_weight, hr]; simp

/-- **THEOREM** (obstruction). With that ledger, `flux_is_lost_heat` fails on every null generator
the stream crosses with nonzero stress. -/
theorem unabsorbed_flux_fails (hr : ∀ k, P.r k = 0) {k : Fin d → ℝ} (hk : IsNull k)
    (hT : P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2 ≠ 0) :
    ¬ H.deltaQ k = H.TU * (Real.log 2 * P.bits k) := by
  rw [P.flux_iff hk, P.null_stress, hr]
  simp only [mul_zero, zero_div]
  exact mul_ne_zero H.κ_pos.ne' hT

/-- **THEOREM** (obstruction). With that ledger and the area law `bits = σ δA`, `σ ≠ 0`, the
stream does not focus the horizon: `k·R k = 0`. -/
theorem unabsorbed_no_focus (hr : ∀ k, P.r k = 0) {σ : ℝ} (hσ : σ ≠ 0) {k : Fin d → ℝ}
    (hk : IsNull k) (harea : P.bits k = σ * H.deltaA k) : k ⬝ᵥ (H.R *ᵥ k) = 0 := by
  rw [P.unabsorbed_bits_zero hr, H.raychaudhuri_area k hk] at harea
  rcases mul_eq_zero.1 harea.symm with h | h
  · exact absurd h hσ
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h H.c_pos.ne'
    · exact h

/-- **THEOREM** (obstruction). With that ledger and the area law, the null–null part of the field
equation `α k·T k = k·R k` fails for every coupling `α ≠ 0` on every generator the stream crosses. -/
theorem unabsorbed_not_einstein (hr : ∀ k, P.r k = 0) {σ : ℝ} (hσ : σ ≠ 0) {k : Fin d → ℝ}
    (hk : IsNull k) (harea : P.bits k = σ * H.deltaA k) (hT : P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2 ≠ 0)
    {α : ℝ} (hα : α ≠ 0) : α * (k ⬝ᵥ (H.T *ᵥ k)) ≠ k ⬝ᵥ (H.R *ᵥ k) := by
  rw [P.unabsorbed_no_focus hr hσ hk harea, P.null_stress]
  exact mul_ne_zero hα hT

end StreamPencils

/-! ## §3. Absorbed beyond the cut -/

/-- Absorbers beyond the cut for a stream. For each generator `k`: the absorber's count ratio `D k`
(its ticks per tick of the outside's count), and the energy `eA k` it receives and the temperature
`tA k` it reads on its own clock, both the outside's values divided by `D k`. `f` is the fraction of
crossing patterns absorbed beyond the cut. The field `ledger` is the **NAMED HYPOTHESIS**: the
horizon's count per crossing is the absorber's registrations of what it receives, at Landauer's
floor. -/
structure Absorbers {H : HorizonGeometry d} (P : StreamPencils H) where
  f : ℝ
  D : (Fin d → ℝ) → ℝ
  eA : (Fin d → ℝ) → ℝ
  tA : (Fin d → ℝ) → ℝ
  D_pos : ∀ k, 0 < D k
  /-- The boost energy per crossing per unit weight, `κ e (ℓ·k)`, read on the absorber's clock. -/
  received_energy : ∀ k, eA k * D k = H.κ * (P.e * (P.ℓ ⬝ᵥ k))
  /-- The horizon's temperature read on the absorber's clock. -/
  received_temp : ∀ k, tA k * D k = H.TU
  /-- **NAMED HYPOTHESIS** (the ledger counts absorptions beyond the cut, at the floor). -/
  ledger : ∀ k, P.r k / P.τ₀ = f * (eA k / (tA k * Real.log 2))

namespace Absorbers

variable {H : HorizonGeometry d} {P : StreamPencils H} (A : Absorbers P)

/-- **NAMED HYPOTHESIS** `AbsorbedBeyond`: every crossing pattern is registered beyond the cut. -/
def AbsorbedBeyond : Prop := A.f = 1

/-- **THEOREM** (the count ratio cancels). The bits per crossing are
`f κ e (ℓ·k) / (T_U ln 2)`, whatever the absorber's motion. -/
theorem absorbed_bits_rate (k : Fin d → ℝ) :
    P.r k / P.τ₀ = A.f * (H.κ * (P.e * (P.ℓ ⬝ᵥ k)) / (H.TU * Real.log 2)) := by
  rw [A.ledger k, ← A.received_energy k, ← A.received_temp k]
  have hD := (A.D_pos k).ne'
  congr 1
  rw [mul_assoc, mul_comm (A.D k) (Real.log 2), ← mul_assoc, mul_div_mul_right _ _ hD]

/-- **THEOREM** (`T(k,k)` is an absorption count). `f · k·T k = (ħ ln 2 / 2π) · (n r / τ₀)`. -/
theorem T_as_absorbed_count (k : Fin d → ℝ) :
    A.f * (k ⬝ᵥ (H.T *ᵥ k)) = H.ħ * Real.log 2 / (2 * Real.pi) * (P.n k * P.r k / P.τ₀) := by
  rw [show P.n k * P.r k / P.τ₀ = P.n k * (P.r k / P.τ₀) by ring, A.absorbed_bits_rate, P.n_eq,
    P.null_stress, H.unruh_temp]
  have hpi := Real.pi_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have := H.κ_pos.ne'; have := H.ħ_pos.ne'
  field_simp

include A in
/-- **THEOREM**. The absorption count is covariant along every null ray. -/
theorem covariant : P.Covariant := by
  intro k _ t _
  have h1 := A.absorbed_bits_rate (t • k)
  have h2 := A.absorbed_bits_rate k
  have hτ := P.τ₀_pos.ne'
  rw [div_eq_iff hτ] at h1 h2
  rw [h1, h2, P.n_eq, P.n_eq, dotProduct_smul, smul_eq_mul]
  ring

/-- **THEOREM** (radiation at the horizon). On a null generator the stream crosses with nonzero
stress, `δQ = T_U ln 2 · bits` holds exactly when every crossing pattern is absorbed beyond the
cut (`f = 1`). -/
theorem flux_iff_absorbed {k : Fin d → ℝ} (hk : IsNull k)
    (hT : P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2 ≠ 0) :
    H.deltaQ k = H.TU * (Real.log 2 * P.bits k) ↔ A.AbsorbedBeyond := by
  rw [P.flux_iff hk, mul_div_assoc, A.absorbed_bits_rate, P.n_eq, P.null_stress, AbsorbedBeyond]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hTU := horizon_TU_pos H
  have key : H.κ * (P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2) -
      H.TU * Real.log 2 * (P.N * (P.ℓ ⬝ᵥ k) *
        (A.f * (H.κ * (P.e * (P.ℓ ⬝ᵥ k)) / (H.TU * Real.log 2)))) =
      H.κ * (P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2) * (1 - A.f) := by
    field_simp
  rw [← sub_eq_zero, key, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h (mul_ne_zero H.κ_pos.ne' hT)
    · exact h.symm
  · intro h; exact Or.inr h.symm

/-- **THEOREM**. Under `AbsorbedBeyond`, `flux_is_lost_heat` holds for the stream on every null
generator. -/
theorem flux_all (hA : A.AbsorbedBeyond) :
    ∀ k, IsNull k → H.deltaQ k = H.TU * (Real.log 2 * P.bits k) := by
  intro k hk
  by_cases hT : P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2 = 0
  · rw [P.flux_iff hk, mul_div_assoc, A.absorbed_bits_rate, P.n_eq, P.null_stress, hT]
    have : P.N * (P.ℓ ⬝ᵥ k) * (A.f * (H.κ * (P.e * (P.ℓ ⬝ᵥ k)) / (H.TU * Real.log 2))) =
        A.f * H.κ / (H.TU * Real.log 2) * (P.N * P.e * (P.ℓ ⬝ᵥ k) ^ 2) := by ring
    rw [this, hT]; simp
  · exact (A.flux_iff_absorbed hk hT).2 hA

/-- **THEOREM** (what the ledger sources). The area law `bits = σ δA` reads
`f (2π / (ħ ln 2)) k·T k = σ k·R k`: the curvature sourced is `f` times the stream's stress. -/
theorem area_law_iff_fraction (σ : ℝ) {k : Fin d → ℝ} (hk : IsNull k) :
    P.bits k = σ * H.deltaA k ↔
      A.f * (2 * Real.pi / (H.ħ * Real.log 2)) * (k ⬝ᵥ (H.T *ᵥ k)) = σ * (k ⬝ᵥ (H.R *ᵥ k)) := by
  rw [ContinuumPencils.area_law_iff _ σ hk]
  have h := A.T_as_absorbed_count k
  have hpi := Real.pi_pos
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hħ := H.ħ_pos
  have e : P.n k * P.r k / P.τ₀ =
      A.f * (2 * Real.pi / (H.ħ * Real.log 2)) * (k ⬝ᵥ (H.T *ᵥ k)) := by
    rw [mul_assoc, mul_comm _ (k ⬝ᵥ (H.T *ᵥ k)), ← mul_assoc, h]
    field_simp
  rw [e]

end Absorbers

/-- **THEOREM** (the inputs are consistent). For every horizon geometry whose matter is a stream
`N ε ℓℓ` and every fraction `f`, there are stream pencils and absorbers with that fraction. -/
theorem exists_absorbers (H : HorizonGeometry d) {N ε : ℝ} {ℓ : Fin d → ℝ}
    (hT : H.T = matterT (N * ε) ℓ) (f : ℝ) :
    ∃ (P : StreamPencils H) (A : Absorbers P), A.f = f := by
  refine ⟨⟨⟨fun k => N * (ℓ ⬝ᵥ k),
      fun k => f * (H.κ * (ε * (ℓ ⬝ᵥ k)) / (H.TU * Real.log 2)), 1, 2 * H.c, 1, one_pos, ?_⟩,
      N, ε, ℓ, hT, fun _ => rfl⟩,
    ⟨f, fun _ => 1, fun k => H.κ * (ε * (ℓ ⬝ᵥ k)), fun _ => H.TU, fun _ => one_pos,
      fun _ => mul_one _, fun _ => mul_one _, fun _ => div_one _⟩, rfl⟩
  rw [pencilWeight_eq]; ring

/-! ## §4. Absorption: light becomes matter -/

section Bookkeeping

variable {ι : Type*} [Fintype ι]

/-- The energy moved from free to tied when the absorber's cut grows from `s` to `S`. -/
def moved (s S : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) : ℝ :=
  tied S κ a - tied s κ a

/-- **THEOREM** (absorption bookkeeping). When the absorber's cut grows from `s` to `S`: the energy
moved is what the free part loses, it is `≥ 0`, and tied + free is unchanged. The absorber's ledger
over the absorbing stretch pays at least `k_B T ln 2` per bit gained. If its heat over that stretch
is drawn from the moved energy (`hpaid`, a NAMED HYPOTHESIS), it gains at most
`ΔE / (k_B T ln 2)` bits, with equality exactly when all of `ΔE` leaves as heat at the floor. -/
theorem absorption_bookkeeping {κ : ι → Nat.Primes →₀ ℤ} (hκ : PositiveModes κ)
    {s S : Finset Nat.Primes} (hsS : s ⊆ S) (a : ι → ℂ) {P : Type*} [Preorder P]
    (R : RegistrationHeat P) {p q : P} (hpq : p ≤ q) :
    moved s S κ a = free s κ a - free S κ a ∧ 0 ≤ moved s S κ a ∧
      tied S κ a + free S κ a = tied s κ a + free s κ a ∧
      R.bitCost * R.count.elapsed p q ≤ R.heat q - R.heat p ∧
      (R.heat q - R.heat p ≤ moved s S κ a →
        R.count.elapsed p q ≤ moved s S κ a / R.bitCost ∧
        (R.count.elapsed p q = moved s S κ a / R.bitCost ↔
          R.heat q - R.heat p = moved s S κ a ∧
            R.heat q - R.heat p = R.bitCost * R.count.elapsed p q)) := by
  refine ⟨absorb s S κ a, sub_nonneg.2 (tied_mono hκ hsS a), ?_, R.heat_ge_bitCost hpq,
    fun hpaid => ⟨TickAction.bits_le_budget R hpq hpaid, TickAction.bits_eq_budget_iff R hpq hpaid⟩⟩
  rw [tied_add_free, tied_add_free]

/-- **THEOREM** (a threshold). If the absorber gains at least one bit over the stretch and its
heat is drawn from the moved energy, the moved energy is at least `k_B T ln 2`. -/
theorem one_bit_threshold {P : Type*} [Preorder P] (R : RegistrationHeat P) {p q : P} (hpq : p ≤ q)
    {ΔE : ℝ} (hpaid : R.heat q - R.heat p ≤ ΔE) (hbit : 1 ≤ R.count.elapsed p q) :
    R.bitCost ≤ ΔE := by
  have h := R.heat_ge_bitCost hpq
  have hb := R.bitCost_pos
  nlinarith

/-- **THEOREM** (the count does not fix the energy). Rescaling the pattern by `c` multiplies the
moved energy by `‖c‖²`; which modes are registered does not depend on the amplitudes. -/
theorem moved_smul (s S : Finset Nat.Primes) (κ : ι → Nat.Primes →₀ ℤ) (a : ι → ℂ) (c : ℂ) :
    moved s S κ (c • a) = ‖c‖ ^ 2 * moved s S κ a := by
  simp only [moved, tied_smul]; ring

end Bookkeeping

/-! ## §5. Delayed absorption -/

/-- **THEOREM** (no scheduled absorption). In no whole does every history reach a set `A` first at
the same step `d ≥ 1`: the state reached at step `d` is itself a history that is in `A` at step `0`.
A schedule common to all histories would be a clock in the whole. -/
theorem no_scheduled_absorption {Omega : Type*} [Nonempty Omega] (W : ForwardWhole Omega)
    (A : Set Omega) {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∀ w, W.T^[d] w ∈ A ∧ ∀ j < d, W.T^[j] w ∉ A := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty Omega›
  exact (h (W.T^[d] w)).2 0 (by omega) (h w).1

/-- **THEOREM** (no delayed count). An overwrite record of a whole whose step is onto, with count
zero after two steps, keeps count zero for ever. -/
theorem no_delayed_count {Omega M : Type*} [Fintype M] (W : ForwardWhole Omega)
    (hT : Function.Surjective W.T) (C : FiniteCut Omega M M) (hu : ∀ m o, C.u m o = o) (m₀ : M)
    (h2 : (cutCount W C m₀).count 2 = 0) (t : ℕ) : (cutCount W C m₀).count t = 0 := by
  have h1 : stepMergedBits W C m₀ 1 = 0 := by
    have := TickAction.overwrite_count_eq W hT C hu m₀ 1
    rw [h2] at this; simpa using this.symm
  cases t with
  | zero => simp [cutCount, updateCutTime]
  | succ t => rw [TickAction.overwrite_count_eq W hT C hu m₀, h1, mul_zero]

namespace Delay

variable (d : ℕ)

/-- The delay line: registered bit, light bit, and an unread stage. At stage `d` the registered bit
takes up the light (a swap); the stage advances by one at every step. Nothing here is a position in
a space: the stage is a coordinate of the whole that the record does not read. -/
def step (x : Bool × Bool × Fin (d + 2)) : Bool × Bool × Fin (d + 2) :=
  if x.2.2.val = d then (x.2.1, x.1, x.2.2 + 1) else (x.1, x.2.1, x.2.2 + 1)

/-- The delay-line whole. -/
def whole : ForwardWhole (Bool × Bool × Fin (d + 2)) := ⟨step d⟩

theorem step_injective : Function.Injective (step d) := by
  rintro ⟨r, l, c⟩ ⟨r', l', c'⟩ h
  have hc : c = c' := by
    have h3 := congrArg (fun x => x.2.2) h
    unfold step at h3
    split_ifs at h3 <;> exact add_right_cancel h3
  subst hc
  unfold step at h
  split_ifs at h <;> simp_all

/-- **THEOREM**. The delay line is reversible: its step is a bijection. -/
theorem step_bijective : Function.Bijective (step d) :=
  (step_injective d).bijective_of_finite

/-- The overwrite record of the registered bit. -/
def rec : FiniteCut (Bool × Bool × Fin (d + 2)) Bool Bool := ⟨Prod.fst, fun _ o => o⟩

theorem iterate_before (r l : Bool) : ∀ j (hj : j ≤ d),
    (step d)^[j] (r, l, 0) = (r, l, ⟨j, by omega⟩)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', iterate_before r l j (by omega)]
    have hne : ¬ (j = d) := by omega
    simp only [step, hne, ite_false, Prod.mk.injEq, true_and]
    ext; simp [Fin.val_add]; omega

/-- **THEOREM** (unread for `d` steps). Along the history from stage `0`, the registered bit
keeps its value for the first `d` steps. -/
theorem read_before (r l : Bool) {j : ℕ} (hj : j ≤ d) :
    (rec d).obs ((whole d).T^[j] (r, l, 0)) = r := by
  simp only [whole, rec]; rw [iterate_before d r l j hj]

/-- **THEOREM** (absorbed at step `d + 1`). Along the same history, after step `d` the registered
bit is the light bit. -/
theorem read_after (r l : Bool) : (rec d).obs ((whole d).T^[d + 1] (r, l, 0)) = l := by
  simp only [whole, rec]
  rw [Function.iterate_succ_apply', iterate_before d r l d le_rfl]
  simp [step]

theorem compat (o : Bool) : compatibleMem (whole d) (rec d) false 1 o = Finset.univ := by
  ext m
  simp only [Finset.mem_univ, iff_true]
  rw [mem_compatibleMem]
  have key : ∀ w, recordAtF (whole d) (rec d) false 1 w = (rec d).obs w := fun w => by
    rw [recordAtF_overwrite (rec d) (fun _ _ => rfl)]; rfl
  by_cases hm : m = o
  · subst hm
    refine ⟨(m, m, ⟨d, by omega⟩), key _, ?_⟩
    simp [whole, rec, step]
  · refine ⟨(m, o, ⟨d, by omega⟩), key _, ?_⟩
    simp [whole, rec, step]

theorem stepAt (o : Bool) : stepMergedBitsAt (whole d) (rec d) false 1 o = 1 := by
  unfold stepMergedBitsAt
  have hpost : postUpdateMem (whole d) (rec d) false 1 o = {o} := by
    unfold postUpdateMem
    rw [compat]
    ext m; simp [rec]
  rw [hpost, compat]
  simp

theorem step_one : stepMergedBits (whole d) (rec d) false 1 = 1 := by
  have hreal : true ∈ realizedObs (whole d) (rec d) 1 := ⟨(true, true, 0), by
    simp only [Function.iterate_one]
    show (step d (true, true, 0)).1 = true
    unfold step; split_ifs <;> rfl⟩
  apply le_antisymm
  · unfold stepMergedBits
    apply csSup_le (Set.Nonempty.image _ ⟨true, hreal⟩)
    rintro _ ⟨o, _, rfl⟩
    exact (stepAt d o).le
  · rw [← stepAt d true]
    exact stepMergedBitsAt_le_stepMergedBits (whole d) (rec d) false 1 hreal

/-- **THEOREM** (the record's count is not delayed). Over the record's ensemble of histories the
count merges one bit at every step after the first: after `t + 1` steps it is `t`. -/
theorem count (t : ℕ) : (cutCount (whole d) (rec d) false).count (t + 1) = t := by
  rw [TickAction.overwrite_count_eq (whole d) (step_bijective d).2 (rec d) (fun _ _ => rfl),
    step_one, mul_one]

end Delay

/-! ## §6. The expansion the fractional ledger sources

The ledger of §3 fixes the null–null part of the field equation and nothing else. On a spatially
flat homogeneous expansion that part is `Ḣ = −4πG Σ_i f_i (ρ_i + p_i)` (`NullNull`, a NAMED
HYPOTHESIS carrying the COMPARISON with flat FRW geometry). The expansion rate itself is fixed only
up to a constant: `3H² − 8πG Σ f_i ρ_i` is constant while the fractions are fixed
(`lambdaEff_const`) and jumps by `8πG Σ (f₁ − f₂) ρ` where they change (`lambda_jump`). For light
charged until its last absorption and not after, the jump is `8πG ρ_γ` at that point
(`stop_one_jump`). The Friedmann equation with `f · ρ` agrees with the null–null equation exactly
where `Σ ḟ_i ρ_i = 0` (`naive_nullNull_iff`). The numbers these give for nucleosynthesis and the
microwave background are in `docs/UNABSORBED_LIGHT.md`. -/

namespace Expansion

open Set

variable {ι : Type*} [Fintype ι]


variable {ι : Type*} [Fintype ι]

/-- **NAMED HYPOTHESIS** `NullNull`: §3's field equation in its null–null form
(`Absorbers.area_law_iff_fraction`, with `σ` normalised so that the coupling is `8πG`) on a comoving
null vector of a spatially flat homogeneous expansion. Species `i` has density `ρ i`, pressure
`p i`, and is charged with the fraction `f i`; `Hd` is the rate of change of the expansion rate `H`
along the comoving label. COMPARISON (standard flat FRW geometry, not built here):
`k·R k = −2 Ḣ (k⁰)²` and `k·T_i k = (ρ_i + p_i)(k⁰)²`, so the null–null equation is
`Ḣ = −4πG Σ f_i (ρ_i + p_i)`. Nothing else of the field equation is assumed: the ledger fixes only
the null–null part. -/
def NullNull (G : ℝ) (f : ι → ℝ) (Hd : ℝ) (ρ p : ι → ℝ) : Prop :=
  Hd = -(4 * Real.pi * G) * ∑ i, f i * (ρ i + p i)

/-- `3H² − 8πG Σ f_i ρ_i`: what is left of `3H²` after the charged densities. It plays the part of the
cosmological constant (COMPARISON: `3H² = 8πG ρ + Λ`). -/
def lambdaEff (G : ℝ) (f : ι → ℝ) (H : ℝ → ℝ) (ρ : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  3 * H t ^ 2 - 8 * Real.pi * G * ∑ i, f i * ρ i t

/-- **THEOREM**. With each density changed only by the expansion (`ρ̇_i = −3H(ρ_i + p_i)`) and the
null–null equation for fixed fractions `f`, `lambdaEff` has derivative zero (within any set). -/
theorem lambdaEff_hasDerivWithinAt_zero {G : ℝ} {f : ι → ℝ} {H : ℝ → ℝ} {Hd : ℝ}
    {ρ p : ι → ℝ → ℝ} {ρd : ι → ℝ} {s : Set ℝ} {t : ℝ}
    (hH : HasDerivWithinAt H Hd s t) (hρ : ∀ i, HasDerivWithinAt (ρ i) (ρd i) s t)
    (hcons : ∀ i, ρd i = -3 * H t * (ρ i t + p i t))
    (hnn : NullNull G f Hd (fun i => ρ i t) (fun i => p i t)) :
    HasDerivWithinAt (lambdaEff G f H ρ) 0 s t := by
  have h1 := (hH.pow 2).const_mul 3
  have h2 := (HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i _ => (hρ i).const_mul (f i))).const_mul (8 * Real.pi * G)
  have h := h1.sub h2
  unfold lambdaEff
  convert h using 1
  have hs : ∑ i, f i * ρd i = -3 * H t * ∑ i, f i * (ρ i t + p i t) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [hcons]; ring)
  unfold NullNull at hnn
  rw [hs, hnn]; push_cast; ring

/-- **THEOREM** (a fixed ledger keeps a constant). On a stretch `[a, b]` of the label where the
fractions are fixed, `3H² − 8πG Σ f_i ρ_i` is constant. Only right derivatives are used, so the
stretch may end where the fractions change. -/
theorem lambdaEff_const {G : ℝ} {f : ι → ℝ} {H Hd : ℝ → ℝ} {ρ p ρd : ι → ℝ → ℝ} {a b : ℝ}
    (hHc : ContinuousOn H (Icc a b)) (hρc : ∀ i, ContinuousOn (ρ i) (Icc a b))
    (hH : ∀ t ∈ Ico a b, HasDerivWithinAt H (Hd t) (Ici t) t)
    (hρ : ∀ i, ∀ t ∈ Ico a b, HasDerivWithinAt (ρ i) (ρd i t) (Ici t) t)
    (hcons : ∀ i, ∀ t ∈ Ico a b, ρd i t = -3 * H t * (ρ i t + p i t))
    (hnn : ∀ t ∈ Ico a b, NullNull G f (Hd t) (fun i => ρ i t) (fun i => p i t)) :
    ∀ t ∈ Icc a b, lambdaEff G f H ρ t = lambdaEff G f H ρ a := by
  refine constant_of_has_deriv_right_zero ?_ (fun t ht =>
    lambdaEff_hasDerivWithinAt_zero (hH t ht) (fun i => hρ i t ht) (fun i => hcons i t ht)
      (hnn t ht))
  exact (continuousOn_const.mul (hHc.pow 2)).sub (continuousOn_const.mul
    (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hρc i)))

/-- **THEOREM** (the jump). If the fractions are `f₁` on `[a, t_d]` and `f₂` on `[t_d, b]`, with the
expansion rate and the densities continuous at `t_d`, the constant after exceeds the constant before by
`8πG Σ_i (f₁ i − f₂ i) ρ_i(t_d)`. -/
theorem lambda_jump {G : ℝ} {f₁ f₂ : ι → ℝ} {H : ℝ → ℝ} {ρ : ι → ℝ → ℝ} {a td b s t : ℝ}
    (h₁ : ∀ x ∈ Icc a td, lambdaEff G f₁ H ρ x = lambdaEff G f₁ H ρ a)
    (h₂ : ∀ x ∈ Icc td b, lambdaEff G f₂ H ρ x = lambdaEff G f₂ H ρ td)
    (hs : s ∈ Icc a td) (ht : t ∈ Icc td b) :
    lambdaEff G f₂ H ρ t - lambdaEff G f₁ H ρ s = 8 * Real.pi * G * ∑ i, (f₁ i - f₂ i) * ρ i td := by
  rw [h₂ t ht, h₁ s hs, ← h₁ td ⟨hs.1.trans hs.2, le_rfl⟩]
  unfold lambdaEff
  simp only [sub_mul, Finset.sum_sub_distrib]; ring

/-- **THEOREM** (light that stops being charged). If one species `γ` is charged in full before `t_d`
and not at all after (every other fraction unchanged), the constant jumps by exactly `8πG ρ_γ(t_d)`:
the density the species had when it stopped being charged stays in the expansion as a constant
term. -/
theorem stop_one_jump [DecidableEq ι] {G : ℝ} {f₁ f₂ : ι → ℝ} {H : ℝ → ℝ} {ρ : ι → ℝ → ℝ}
    {a td b s t : ℝ} (γ : ι) (hf : ∀ i, f₁ i - f₂ i = if i = γ then 1 else 0)
    (h₁ : ∀ x ∈ Icc a td, lambdaEff G f₁ H ρ x = lambdaEff G f₁ H ρ a)
    (h₂ : ∀ x ∈ Icc td b, lambdaEff G f₂ H ρ x = lambdaEff G f₂ H ρ td)
    (hs : s ∈ Icc a td) (ht : t ∈ Icc td b) :
    lambdaEff G f₂ H ρ t - lambdaEff G f₁ H ρ s = 8 * Real.pi * G * ρ γ td := by
  rw [lambda_jump h₁ h₂ hs ht]
  simp [hf]

/-- **THEOREM** (the naive Friedmann equation). Suppose `3H² = 8πG Σ_i f_i ρ_i + Λ` for every label,
with fractions `f_i` that may change. Where `H ≠ 0` and `G ≠ 0`, the null–null equation holds
exactly when `Σ_i ḟ_i ρ_i = 0`. So the Friedmann equation with `f · ρ` is not what the ledger
sources while a fraction changes. -/
theorem naive_nullNull_iff {G Λ : ℝ} {f : ι → ℝ → ℝ} {fd : ι → ℝ} {H : ℝ → ℝ} {Hd : ℝ}
    {ρ p : ι → ℝ → ℝ} {ρd : ι → ℝ} {t : ℝ}
    (hH : HasDerivAt H Hd t) (hρ : ∀ i, HasDerivAt (ρ i) (ρd i) t)
    (hf : ∀ i, HasDerivAt (f i) (fd i) t)
    (hcons : ∀ i, ρd i = -3 * H t * (ρ i t + p i t))
    (hnaive : ∀ s, 3 * H s ^ 2 = 8 * Real.pi * G * ∑ i, f i s * ρ i s + Λ)
    (hG : G ≠ 0) (hHt : H t ≠ 0) :
    NullNull G (fun i => f i t) Hd (fun i => ρ i t) (fun i => p i t) ↔
      ∑ i, fd i * ρ i t = 0 := by
  have h1 := (hH.pow 2).const_mul 3
  have h2 := ((HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hf i).mul (hρ i))).const_mul (8 * Real.pi * G)).add_const Λ
  have h1' : HasDerivAt (fun s => 8 * Real.pi * G * ∑ i, (f i * ρ i) s + Λ)
      (3 * (↑2 * H t ^ (2 - 1) * Hd)) t := by
    convert h1 using 1; funext s; simp only [Pi.pow_apply, Pi.mul_apply]; exact (hnaive s).symm
  have e := h1'.unique h2
  have hs : ∑ i, (fd i * ρ i t + f i t * ρd i) =
      ∑ i, fd i * ρ i t + -3 * H t * ∑ i, f i t * (ρ i t + p i t) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl (fun i _ => by rw [hcons]; ring)
  rw [hs] at e
  push_cast at e
  have hpi := Real.pi_pos.ne'
  unfold NullNull
  constructor
  · intro hn
    rw [hn] at e
    have : 8 * Real.pi * G * ∑ i, fd i * ρ i t = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exfalso; simp_all
    · exact h
  · intro h0
    rw [h0] at e
    have : (6 * H t) * Hd = (6 * H t) * (-(4 * Real.pi * G) * ∑ i, f i t * (ρ i t + p i t)) := by
      linear_combination e
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hHt) this

end Expansion

end

end Unification.RegistrationCore.RadiationHorizon

#print axioms Unification.RegistrationCore.RadiationHorizon.StreamPencils.null_stress
#print axioms Unification.RegistrationCore.RadiationHorizon.T_eq_stream
#print axioms Unification.RegistrationCore.RadiationHorizon.stream_nonneg
#print axioms Unification.RegistrationCore.RadiationHorizon.stream_traceless
#print axioms Unification.RegistrationCore.RadiationHorizon.StreamPencils.unabsorbed_bits_zero
#print axioms Unification.RegistrationCore.RadiationHorizon.StreamPencils.unabsorbed_flux_fails
#print axioms Unification.RegistrationCore.RadiationHorizon.StreamPencils.unabsorbed_no_focus
#print axioms Unification.RegistrationCore.RadiationHorizon.StreamPencils.unabsorbed_not_einstein
#print axioms Unification.RegistrationCore.RadiationHorizon.Absorbers.absorbed_bits_rate
#print axioms Unification.RegistrationCore.RadiationHorizon.Absorbers.T_as_absorbed_count
#print axioms Unification.RegistrationCore.RadiationHorizon.Absorbers.covariant
#print axioms Unification.RegistrationCore.RadiationHorizon.Absorbers.flux_iff_absorbed
#print axioms Unification.RegistrationCore.RadiationHorizon.Absorbers.flux_all
#print axioms Unification.RegistrationCore.RadiationHorizon.Absorbers.area_law_iff_fraction
#print axioms Unification.RegistrationCore.RadiationHorizon.exists_absorbers
#print axioms Unification.RegistrationCore.RadiationHorizon.absorption_bookkeeping
#print axioms Unification.RegistrationCore.RadiationHorizon.one_bit_threshold
#print axioms Unification.RegistrationCore.RadiationHorizon.moved_smul
#print axioms Unification.RegistrationCore.RadiationHorizon.no_scheduled_absorption
#print axioms Unification.RegistrationCore.RadiationHorizon.no_delayed_count
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.step_injective
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.step_bijective
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.iterate_before
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.read_before
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.read_after
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.compat
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.stepAt
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.step_one
#print axioms Unification.RegistrationCore.RadiationHorizon.Delay.count
#print axioms Unification.RegistrationCore.RadiationHorizon.Expansion.lambdaEff_hasDerivWithinAt_zero
#print axioms Unification.RegistrationCore.RadiationHorizon.Expansion.lambdaEff_const
#print axioms Unification.RegistrationCore.RadiationHorizon.Expansion.lambda_jump
#print axioms Unification.RegistrationCore.RadiationHorizon.Expansion.stop_one_jump
#print axioms Unification.RegistrationCore.RadiationHorizon.Expansion.naive_nullNull_iff
