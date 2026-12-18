import Unification.RegistrationHeat.Saturation

/-!
# A witness for the unification capstones

The capstones `balance_iff_einstein` (`RegistrationHeat/Balance.lean`) and
`einstein_of_horizonSaturated_mergeFree`, `einstein_iff_deficit_eq_merged`
(`RegistrationHeat/Saturation.lean`) are implications from many named hypotheses. This module
shows that all of those hypotheses hold together, with nonzero lost bits on every null generator,
on one concrete horizon field, so that the capstones are not vacuous.

**1. A thermal emitter** (`thermalLedger`, `thermalEmitter`). A clock with `k_B = 1` at temperature
`T` registers once per thermal tick `τ₀ = ħ / T` of its own proper time; its heat is
`T ln 2 ×` its count, so its ledger is reversible (`thermalLedger_reversible`). One such emitter
per pencil (`singleFamily`) loses `(q − cross) / τ₀` registrations over a label interval `[p, q]`
it crosses inside (`singleFamily_elapsed`).

**2. The geometry** (`WitnessData.field`, with the data `WitnessData`). A one-point region in dimension `d ≥ 3`, with dust
`T = ρ e₀ e₀` (`dustT`) and Ricci curvature `R = α T`, `α = 2π / (ħ σ ln 2)`. Then
`k·T k = ρ k₀²` (`dust_quad`), which is positive on every null `k` (`null_time_ne_zero`), and
Einstein's equation holds with `Λ = ½ tr_G R` (`WitnessData.einstein_direct`). On one point the region's
divergence and differential are the zero maps; conservation, the contracted Bianchi identity,
metric compatibility and connectedness then hold as the identities `0 = 0` and "a function on
one point is constant". `constantCurvature_deltaA_zero`: a constant-curvature geometry
(`R = f G`, de Sitter-like) has `k·R k = 0` on the null cone, so it would only give zero bits.

**3. The matter count** (`WitnessData.lost`). For every null generator `k` one whole thermal emitter at
`T_U`, `k_B = 1`, reversible, crossing at label `0`, read on a label interval `[0, τ₀ σ δA(k)]`.
`flux_is_lost_heat` is proved, not assumed (`WitnessData.lost`); the bits are `σ δA(k)`
(`WitnessData.lost_bits`), positive on every null generator (`WitnessData.lost_bits_pos`), and
the balance holds (`WitnessData.balance`).

**4. The cross-section and the record** (`WitnessData.crossSection`, `WitnessData.cut`). Area `A₀ + s δA(k)` at
label `s ∈ [0, 1]`, `σ` registrars per unit area. The record of each pencil holds, before anything
crosses, a distribution with entropy `ln 2 σ A₀`; the crossing label has entropy `ln 2 σ δA(k)`;
the update appends the label to the record (injective), so it merges nothing. Both entropies are
real numbers, reached by a distribution on finitely many states through the intermediate value
theorem (`exists_probDist_entropy`). The capacity `ln 2 × held` is proved to bound the record's
entropy at every step (`entropy_le` is a theorem here), and the record is saturated at both ends
(`WitnessData.cut_saturated`, `WitnessData.cut_mergeFree`).

**THEOREM** `WitnessData.capstone_hypotheses` (for every choice of the data) and
`capstone_inhabited`: there is a horizon field in every dimension `d ≥ 3`, with matter
counts, cross-sections and horizon records at every point satisfying every hypothesis of
`einstein_of_horizonSaturated_mergeFree` and of `balance_iff_einstein`, the balance, nonzero bits on
every null generator, and Einstein's equation (obtained from the capstone).

**Where the obstructions bite.** `integer_crossings_vanish`, `uniform_crossings_vanish` and
`evenly_spaced_vanish` assume that each emitter's lost bits are one fixed number, or one fixed
clock rate and density, for every generator. `LostRegistrars` does not require that: each pencil
has its own interval. In the witness the interval of `k` is `τ₀ σ δA(k)`, which scales as `t²`
under `k ↦ t k`. `covariant_whole_crossings_vanish`: if instead each whole emitter's lost bits
scale as `|t|` (a clock rate per unit label scaling as `|t|` on a window fixed in label, the
scaling of `continuumBits_smul_rates`), a natural number of emitters cannot carry the area law on
the whole cone: the number crossing would have to scale as `|t|`. Under that covariance only a
real-valued number of crossings works (`ContinuumPencils.exists_area_law`), and
`WitnessData.lost_bits_smul` records that the witness's emitter is not covariant in that sense.
`HorizonCut.deltaA_eq_zero_of_finite` assumes that every capacity is `ln` of a natural number.
The witness's records have finitely many states, but their capacity is `ln 2 σ × area`, not `ln` of
the state count; `entropy_le` is proved from the chosen distributions, so that obstruction does not
apply.

**NOT SHOWN.** A witness on a region with more than one point, with `div` and `extDeriv` the
derivatives of non-constant fields. A witness in which each emitter's lost bits are covariant
(`|t|`) and the matter count is still `LostRegistrars` (by `covariant_whole_crossings_vanish`
this needs a real-weighted family, not defined here). Both are now built:
`capstone_inhabited_covariant` (`RegistrationHeat/WitnessCovariant.lean`, weighted counts from
`RegistrationHeat/Weighted.lean`) and `capstone_inhabited_extended`,
`capstone_inhabited_extended_covariant` (`RegistrationHeat/WitnessExtended.lean`, a lattice
region). That a capacity `ln 2 σ × area`, below
`ln` of the state count, is the capacity of a physical record. The witness is a consistency proof:
the window `τ₀ σ δA(k)` and the label entropy `ln 2 σ δA(k)` are chosen to meet the hypotheses;
nothing here derives them.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real TickCount Horizon Jacobson Matrix Landauer

noncomputable section

/-! ## 1. A thermal emitter -/

/-- The ledger of a clock at temperature `T` with `k_B = 1`, registering once per thermal tick
`ħ / T` of its own proper time: count `τ / (ħ / T)`, heat `T ln 2 ×` count. -/
def thermalLedger {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ) : RegistrationHeat ℝ :=
  RegistrationHeat.ofCount (thermalCount (ħ / (1 * T)) (div_pos hħ (by linarith))) one_pos hT hħ

/-- **THEOREM**. The thermal ledger is reversible: `δQ = T dS` exactly. -/
theorem thermalLedger_reversible {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ) :
    (thermalLedger hT hħ).Reversible :=
  RegistrationHeat.ofCount_reversible _ _ _ _

theorem thermalLedger_thermalTick {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ) :
    (thermalLedger hT hħ).thermalTick = ħ / (1 * T) := rfl

/-- A thermal emitter at temperature `T`, crossing at the reading `cross` of its own clock. -/
def thermalEmitter {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ) (cross : ℝ) : Emitter where
  ledger := thermalLedger hT hħ
  at_thermal_tick _ := rfl
  cross := cross

/-- One emitter crossing a pencil, its clock reading the pencil's label. -/
def singleFamily (E : Emitter) : EmitterFamily Unit where
  emitters := Finset.univ
  emitter _ := E
  clock _ := id
  clock_mono _ := monotone_id

/-- **THEOREM**. One emitter crossing inside `[p, q]` loses `(q − cross) / τ₀` registrations. -/
theorem singleFamily_elapsed (E : Emitter) {p q : ℝ} (hp : p ≤ E.cross) (hq : E.cross ≤ q) :
    (singleFamily E).pencilCount.elapsed p q = (q - E.cross) / E.ledger.thermalTick := by
  rw [EmitterFamily.pencilCount_elapsed]
  simp only [singleFamily, Finset.univ_unique, Finset.sum_singleton]
  exact (singleFamily E).emitter_elapsed_crossing (i := ()) hp hq

/-! ## A distribution with any entropy -/

/-- The mixture `(1 − t) δ₀ + t · uniform` on `Fin (N + 1)`, as a function of `t`. -/
def mixProb (N : ℕ) (t : ℝ) (i : Fin (N + 1)) : ℝ :=
  (1 - t) * (if i = 0 then 1 else 0) + t / (N + 1)

/-- The mixture as a distribution, for `t ∈ [0, 1]`. -/
def mixDist (N : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ProbDist (Fin (N + 1)) where
  prob := mixProb N t
  nonneg i := by
    unfold mixProb
    have : (0 : ℝ) ≤ if i = 0 then 1 else 0 := by split_ifs <;> norm_num
    have : 0 ≤ t / (N + 1) := div_nonneg h0 (by positivity)
    nlinarith
  sum_eq_one := by
    unfold mixProb
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ (0 : Fin (N + 1))]
    simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring

/-- **THEOREM** (every entropy is reached). For every `h ≥ 0` there is a distribution on finitely
many states with Shannon entropy exactly `h` nats. -/
theorem exists_probDist_entropy {h : ℝ} (hh : 0 ≤ h) :
    ∃ N : ℕ, ∃ μ : ProbDist (Fin (N + 1)), shannonEntropy μ = h := by
  set N : ℕ := ⌈Real.exp h⌉₊
  set f : ℝ → ℝ := fun t => ∑ i : Fin (N + 1), Real.negMulLog (mixProb N t i)
  have hcont : Continuous f := by
    refine continuous_finsetSum _ fun i _ => Real.continuous_negMulLog.comp ?_
    unfold mixProb
    fun_prop
  have hf0 : f 0 = 0 := by
    simp only [f, mixProb]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> simp
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hf1 : f 1 = Real.log (N + 1) := by
    simp only [f, mixProb, sub_self, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.negMulLog]
    push_cast
    rw [one_div, Real.log_inv]
    field_simp
  have hle : h ≤ Real.log (N + 1) := by
    rw [Real.le_log_iff_exp_le hN]
    have := Nat.le_ceil (Real.exp h)
    linarith
  obtain ⟨t, ⟨ht0, ht1⟩, hft⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
    (show h ∈ Set.Icc (f 0) (f 1) by rw [hf0, hf1]; exact ⟨hh, hle⟩)
  exact ⟨N, mixDist N ht0 ht1, hft⟩

/-! ## 2. The geometry -/

variable {d : ℕ}

/-- Dust at rest in the local frame: `T = ρ e₀ e₀`. -/
def dustT [NeZero d] (ρ : ℝ) : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Pi.single 0 ρ)

theorem dustT_symm [NeZero d] (ρ : ℝ) : (dustT (d := d) ρ).IsSymm := Matrix.isSymm_diagonal _

/-- **THEOREM**. For dust, `k·T k = ρ k₀²`. -/
theorem dust_quad [NeZero d] (ρ : ℝ) (k : Fin d → ℝ) : k ⬝ᵥ (dustT ρ *ᵥ k) = ρ * k 0 ^ 2 := by
  simp only [dustT, Matrix.mulVec_diagonal, dotProduct]
  rw [Finset.sum_eq_single (0 : Fin d)]
  · simp only [Pi.single_eq_same]; ring
  · intro i _ hi; simp [hi]
  · simp

/-- **THEOREM**. A null vector has a nonzero time component. -/
theorem null_time_ne_zero [NeZero d] {k : Fin d → ℝ} (hk : IsNull k) : k 0 ≠ 0 := by
  intro h0
  apply hk.2
  have hf := hk.1
  rw [minkowskiForm_eq, h0] at hf
  simp only [mul_zero, neg_zero, zero_add] at hf
  have hsq : ∀ i ∈ Finset.univ.erase (0 : Fin d), k i * k i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (k i)).1 hf
  funext i
  by_cases hi : i = 0
  · subst hi; exact h0
  · exact mul_self_eq_zero.1 (hsq i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩))

/-- **THEOREM** (constant curvature is not enough). If `R = f G` (de Sitter-like), `δA = 0` on every
null generator. -/
theorem constantCurvature_deltaA_zero (H : HorizonGeometry d) {f : ℝ}
    (hR : H.R = f • minkowskiMatrix d) {k : Fin d → ℝ} (hk : IsNull k) : H.deltaA k = 0 := by
  have h0 : k ⬝ᵥ (minkowskiMatrix d *ᵥ k) = 0 := hk.1
  rw [H.raychaudhuri_area k hk, hR, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, h0]
  ring

/-- **THEOREM**. Under the balance on a constant-curvature geometry, no null pencil loses a bit. -/
theorem constantCurvature_bits_zero {H : HorizonGeometry d} {ι : Type*} (L : LostRegistrars H ι)
    (C : CrossSection H) (hB : RegistrationBalance L C) {f : ℝ}
    (hR : H.R = f • minkowskiMatrix d) {k : Fin d → ℝ} (hk : IsNull k) : L.bits k = 0 := by
  rw [hB k hk, C.gained_eq hk, constantCurvature_deltaA_zero H hR hk, mul_zero]

/-- The data of the witness: dust density `ρ`, registrar density `σ`, `ħ`, boost parameter `κ`,
pencil weight `c` and the cross-section's area `A₀` before anything crosses. -/
structure WitnessData where
  ρ : ℝ
  σ : ℝ
  ħ : ℝ
  κ : ℝ
  c : ℝ
  A₀ : ℝ
  ρ_pos : 0 < ρ
  σ_pos : 0 < σ
  ħ_pos : 0 < ħ
  κ_pos : 0 < κ
  c_pos : 0 < c
  A₀_nonneg : 0 ≤ A₀

namespace WitnessData

variable (W : WitnessData)

/-- The coupling `2π / (ħ σ ln 2)`. -/
def α : ℝ := couplingConstant W.ħ (W.σ * Real.log 2)

theorem α_pos : 0 < W.α := by
  have := W.ħ_pos; have := W.σ_pos; have := Real.log_pos one_lt_two; have := Real.pi_pos
  unfold α couplingConstant; positivity

/-- The Unruh temperature `ħ κ / 2π`. -/
def TU : ℝ := W.ħ * W.κ / (2 * Real.pi)

theorem TU_pos : 0 < W.TU := by
  have := W.ħ_pos; have := W.κ_pos; have := Real.pi_pos; unfold TU; positivity

/-- The thermal tick at `T_U` with `k_B = 1`. -/
def τ₀ : ℝ := W.ħ / (1 * W.TU)

theorem τ₀_pos : 0 < W.τ₀ := div_pos W.ħ_pos (by linarith [W.TU_pos])

/-- The Ricci curvature `R = α T`. -/
def ricci [NeZero d] : Matrix (Fin d) (Fin d) ℝ := W.α • dustT W.ρ

/-- The local horizon of the witness. -/
def horizon (d : ℕ) [NeZero d] : HorizonGeometry d where
  T := dustT W.ρ
  R := W.ricci
  T_symm := dustT_symm _
  R_symm := (dustT_symm _).smul _
  η := W.σ * Real.log 2
  η_pos := densityEta_pos W.σ_pos
  ħ := W.ħ
  ħ_pos := W.ħ_pos
  κ := W.κ
  κ_pos := W.κ_pos
  c := W.c
  c_pos := W.c_pos
  deltaQ k := (W.κ * W.c) * (k ⬝ᵥ (dustT W.ρ *ᵥ k))
  deltaA k := W.c * (k ⬝ᵥ (W.ricci *ᵥ k))
  TU := W.TU
  heat_flux _ _ := rfl
  unruh_temp := rfl
  raychaudhuri_area _ _ := rfl

/-- **THEOREM**. `δA(k) = c α ρ k₀²`. -/
theorem horizon_deltaA [NeZero d] (k : Fin d → ℝ) :
    (W.horizon d).deltaA k = W.c * W.α * W.ρ * k 0 ^ 2 := by
  change W.c * (k ⬝ᵥ ((W.α • dustT W.ρ) *ᵥ k)) = _
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dust_quad]
  ring

theorem horizon_deltaA_nonneg [NeZero d] (k : Fin d → ℝ) : 0 ≤ (W.horizon d).deltaA k := by
  rw [horizon_deltaA]
  have := W.c_pos; have := W.α_pos; have := W.ρ_pos
  positivity

/-- **THEOREM**. `δA > 0` on every null generator: `k·R k = α ρ k₀² > 0` on the whole null cone. -/
theorem horizon_deltaA_pos [NeZero d] {k : Fin d → ℝ} (hk : IsNull k) :
    0 < (W.horizon d).deltaA k := by
  rw [horizon_deltaA]
  have := W.c_pos; have := W.α_pos; have := W.ρ_pos
  have : 0 < k 0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (null_time_ne_zero hk)).symm
  positivity

/-- The witness region: one point, carrying the horizon of the witness. Its divergence and
differential are the zero maps. -/
def field (d : ℕ) [NeZero d] : SpacetimeHorizonField Unit d where
  T _ := dustT W.ρ
  R _ := W.ricci
  div := 0
  extDeriv := 0
  div_T_eq_zero := rfl
  contracted_bianchi := by simp
  div_scalar_metric _ := rfl
  connected_const f _ := ⟨f (), fun _ => rfl⟩
  η := W.σ * Real.log 2
  η_pos := densityEta_pos W.σ_pos
  ħ := W.ħ
  ħ_pos := W.ħ_pos
  c := W.c
  c_pos := W.c_pos
  horizon _ := W.horizon d
  horizon_T _ := rfl
  horizon_R _ := rfl
  horizon_η _ := rfl
  horizon_ħ _ := rfl
  horizon_c _ := rfl

/-- **THEOREM** (Einstein's equation holds in the witness, directly). With `Λ = ½ tr_G R`,
`R − ½ (tr R) G + Λ G = (2π / ħ σ ln 2) T`. -/
theorem einstein_direct [NeZero d] :
    ∃ Λ : ℝ, ∀ x : Unit,
      (W.field d).R x - ((1 / 2 : ℝ) * minkowskiTrace ((W.field d).R x)) • minkowskiMatrix d +
        Λ • minkowskiMatrix d = couplingConstant (W.field d).ħ (W.σ * Real.log 2) • (W.field d).T x :=
  ⟨(1 / 2 : ℝ) * minkowskiTrace (W.ricci (d := d)), fun _ => by
    show W.ricci - ((1 / 2 : ℝ) * minkowskiTrace (W.ricci (d := d))) • minkowskiMatrix d +
      ((1 / 2 : ℝ) * minkowskiTrace (W.ricci (d := d))) • minkowskiMatrix d = W.α • dustT W.ρ
    rw [sub_add_cancel]; rfl⟩

/-! ## 3. The matter count -/

/-- The emitter of every pencil: thermal at `T_U`, `k_B = 1`, crossing at its own reading `0`. -/
def emitter : Emitter := thermalEmitter W.TU_pos W.ħ_pos 0

theorem emitter_thermalTick : W.emitter.ledger.thermalTick = W.τ₀ := rfl

/-- The end of the pencil of `k`: `τ₀ σ δA(k)`. -/
def stopLabel [NeZero d] (k : Fin d → ℝ) : ℝ := W.τ₀ * (W.σ * (W.horizon d).deltaA k)

theorem stopLabel_nonneg [NeZero d] (k : Fin d → ℝ) : 0 ≤ W.stopLabel k :=
  mul_nonneg W.τ₀_pos.le (mul_nonneg W.σ_pos.le (W.horizon_deltaA_nonneg k))

theorem lost_elapsed [NeZero d] (k : Fin d → ℝ) :
    (singleFamily W.emitter).pencilCount.elapsed 0 (W.stopLabel k) =
      W.σ * (W.horizon d).deltaA k := by
  rw [singleFamily_elapsed W.emitter (p := 0) (le_refl _) (W.stopLabel_nonneg k), emitter_thermalTick]
  change (W.stopLabel k - 0) / W.τ₀ = _
  have := W.τ₀_pos.ne'
  unfold stopLabel
  field_simp
  ring

/-- **The witness's matter count.** One whole thermal emitter per null pencil, at `T_U` with
`k_B = 1`, on the interval `[0, τ₀ σ δA(k)]`. The field `flux_is_lost_heat` is proved. -/
def lost (d : ℕ) [NeZero d] : LostRegistrars (W.horizon d) Unit where
  family _ := singleFamily W.emitter
  start _ := 0
  stop k := W.stopLabel k
  start_le k := W.stopLabel_nonneg k
  kB_eq _ _ _ := rfl
  T_eq _ _ _ := rfl
  flux_is_lost_heat k _ := by
    rw [(singleFamily W.emitter).lostHeat_eq (T := W.TU) W.TU_pos W.ħ_pos (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => thermalLedger_reversible _ _) (W.stopLabel_nonneg k),
      W.lost_elapsed k]
    change (W.κ * W.c) * (k ⬝ᵥ (dustT W.ρ *ᵥ k)) = W.TU * (Real.log 2 * (W.σ * (W.horizon d).deltaA k))
    rw [horizon_deltaA, dust_quad]
    have := W.ħ_pos.ne'; have := W.σ_pos.ne'; have := (Real.log_pos one_lt_two).ne'
    have := Real.pi_pos.ne'
    unfold TU α couplingConstant
    field_simp

/-- **THEOREM**. The witness's emitters are reversible. -/
theorem lost_reversible [NeZero d] : (W.lost d).Reversible :=
  fun _ _ _ => thermalLedger_reversible _ _

/-- **THEOREM**. The witness's bits on the pencil of `k` are `σ δA(k)`. -/
theorem lost_bits [NeZero d] (k : Fin d → ℝ) : (W.lost d).bits k = W.σ * (W.horizon d).deltaA k :=
  W.lost_elapsed k

/-- **THEOREM** (nonzero bits). Every null pencil of the witness loses a positive number of bits. -/
theorem lost_bits_pos [NeZero d] {k : Fin d → ℝ} (hk : IsNull k) : 0 < (W.lost d).bits k := by
  rw [lost_bits]; exact mul_pos W.σ_pos (W.horizon_deltaA_pos hk)

/-! ## 4. The cross-section -/

/-- The witness's cross-section: area `A₀ + s δA(k)` at label `s ∈ [0, 1]`, `σ` registrars per unit
area. Its density and area change are proved. -/
def crossSection (d : ℕ) [NeZero d] : CrossSection (W.horizon d) where
  σ := W.σ
  σ_pos := W.σ_pos
  start _ := 0
  stop _ := 1
  area k s := W.A₀ + s * (W.horizon d).deltaA k
  held k s := W.σ * (W.A₀ + s * (W.horizon d).deltaA k)
  density _ _ := rfl
  area_change _ _ := by ring

/-- **THEOREM** (the balance holds in the witness). -/
theorem balance [NeZero d] : RegistrationBalance (W.lost d) (W.crossSection d) := by
  intro k _
  rw [lost_bits]
  change _ = W.σ * (W.A₀ + 1 * _) - W.σ * (W.A₀ + 0 * _)
  ring

end WitnessData

/-! ## 5. The horizon record: append the label, merge nothing -/

section Append

variable {R₀ β : Type} [Fintype R₀] [DecidableEq R₀] [Fintype β] [DecidableEq β]

/-- The joint law of (record, label) at each step: at step `0` the record holds `μ₀` with an
empty label slot `b₀` and the label `ν` arrives; from step `1` on the record holds `μ₀ × ν` and
the arriving label is the blank `b₀`. -/
def appendJoint (μ₀ : ProbDist R₀) (ν : ProbDist β) (b₀ : β) : ℕ → ProbDist ((R₀ × β) × β)
  | 0 => (μ₀.prod (ProbDist.pointMass b₀)).prod ν
  | _ + 1 => (μ₀.prod ν).prod (ProbDist.pointMass b₀)

/-- The update: at step `0` the label is written into the slot; from step `1` on the record is
kept. -/
def appendAbsorb : ℕ → (R₀ × β) × β → R₀ × β
  | 0 => fun x => (x.1.1, x.2)
  | _ + 1 => Prod.fst

/-- **THEOREM**. Writing the label into the empty slot gives the record `μ₀ × ν`. -/
theorem push_append (μ₀ : ProbDist R₀) (ν : ProbDist β) (b₀ : β) :
    pushDist (fun x : (R₀ × β) × β => (x.1.1, x.2)) ((μ₀.prod (ProbDist.pointMass b₀)).prod ν) =
      μ₀.prod ν := by
  ext ⟨r, b⟩
  simp only [pushDist_prob, ProbDist.prod, ProbDist.pointMass, Finset.sum_filter,
    Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
  simp

/-- The record history that appends one label to a record. -/
def appendHistory (bath : ThermalBath) (μ₀ : ProbDist R₀) (ν : ProbDist β) (b₀ : β) :
    CorrRecordHistory bath (R₀ × β) β where
  joint := appendJoint μ₀ ν b₀
  absorb := appendAbsorb
  slot := b₀
  proc k := tightProcess bath (appendJoint μ₀ ν b₀ k)
    ((fstDist (appendJoint μ₀ ν b₀ (k + 1))).prod (ProbDist.pointMass b₀))
  initial_eq _ := rfl
  final_eq _ := rfl
  rec_succ k := by
    cases k with
    | zero =>
      change fstDist ((μ₀.prod ν).prod (ProbDist.pointMass b₀)) =
        pushDist (fun x : (R₀ × β) × β => (x.1.1, x.2)) ((μ₀.prod (ProbDist.pointMass b₀)).prod ν)
      rw [fstDist_prod, push_append]
    | succ k =>
      change fstDist ((μ₀.prod ν).prod (ProbDist.pointMass b₀)) =
        fstDist ((μ₀.prod ν).prod (ProbDist.pointMass b₀))
      rfl

theorem appendHistory_record_zero (bath : ThermalBath) (μ₀ : ProbDist R₀) (ν : ProbDist β)
    (b₀ : β) : (appendHistory bath μ₀ ν b₀).record 0 = μ₀.prod (ProbDist.pointMass b₀) :=
  fstDist_prod _ _

theorem appendHistory_record_succ (bath : ThermalBath) (μ₀ : ProbDist R₀) (ν : ProbDist β)
    (b₀ : β) (k : ℕ) : (appendHistory bath μ₀ ν b₀).record (k + 1) = μ₀.prod ν :=
  fstDist_prod _ _

/-- The appending record with capacity `cap₀` before step `0` and `cap₁` after. The bound
`entropy_le` is proved from `H(μ₀) ≤ cap₀` and `H(μ₀) + H(ν) ≤ cap₁`. -/
def appendRecord (bath : ThermalBath) (μ₀ : ProbDist R₀) (ν : ProbDist β) (b₀ : β) (cap₀ cap₁ : ℝ)
    (h₀ : shannonEntropy μ₀ ≤ cap₀) (h₁ : shannonEntropy μ₀ + shannonEntropy ν ≤ cap₁) :
    HorizonRecord bath (R₀ × β) β where
  toCorrRecordHistory := appendHistory bath μ₀ ν b₀
  cap k := if k = 0 then cap₀ else cap₁
  entropy_le k := by
    cases k with
    | zero =>
      change shannonEntropy ((appendHistory bath μ₀ ν b₀).record 0) ≤ _
      rw [appendHistory_record_zero, shannonEntropy_prod, shannonEntropy_pointMass, add_zero]
      simpa using h₀
    | succ k =>
      change shannonEntropy ((appendHistory bath μ₀ ν b₀).record (k + 1)) ≤ _
      rw [appendHistory_record_succ, shannonEntropy_prod]
      simpa using h₁

variable (bath : ThermalBath) (μ₀ : ProbDist R₀) (ν : ProbDist β) (b₀ : β) (cap₀ cap₁ : ℝ)
  (h₀ : shannonEntropy μ₀ ≤ cap₀) (h₁ : shannonEntropy μ₀ + shannonEntropy ν ≤ cap₁)

theorem appendRecord_cap_zero : (appendRecord bath μ₀ ν b₀ cap₀ cap₁ h₀ h₁).cap 0 = cap₀ := rfl

theorem appendRecord_cap_one : (appendRecord bath μ₀ ν b₀ cap₀ cap₁ h₀ h₁).cap 1 = cap₁ := rfl

/-- **THEOREM**. The information the appending record absorbs over `[0, 1)` is `H(ν)`. -/
theorem appendRecord_condInfo :
    (appendRecord bath μ₀ ν b₀ cap₀ cap₁ h₀ h₁).condInfo 0 1 = shannonEntropy ν := by
  simp only [CorrRecordHistory.condInfo, Nat.Ico_zero_eq_range, Finset.range_one,
    Finset.sum_singleton]
  exact condEntropy_prod _ _

/-- **THEOREM**. The appending record merges nothing over `[0, 1)`. -/
theorem appendRecord_mergeFree : (appendRecord bath μ₀ ν b₀ cap₀ cap₁ h₀ h₁).MergeFree 0 1 := by
  intro k hk
  have : k = 0 := by simpa using hk
  subst this
  change shannonEntropy ((μ₀.prod (ProbDist.pointMass b₀)).prod ν) -
    shannonEntropy ((appendHistory bath μ₀ ν b₀).record 1) = 0
  rw [appendHistory_record_succ, shannonEntropy_prod, shannonEntropy_prod, shannonEntropy_prod,
    shannonEntropy_pointMass]
  ring

/-- **THEOREM**. The appending record is saturated before step `0` exactly when `H(μ₀) = cap₀`. -/
theorem appendRecord_saturated_zero (h : shannonEntropy μ₀ = cap₀) :
    (appendRecord bath μ₀ ν b₀ cap₀ cap₁ h₀ h₁).Saturated 0 := by
  change shannonEntropy ((appendHistory bath μ₀ ν b₀).record 0) = cap₀
  rw [appendHistory_record_zero, shannonEntropy_prod, shannonEntropy_pointMass, add_zero, h]

/-- **THEOREM**. The appending record is saturated after step `0` when `H(μ₀) + H(ν) = cap₁`. -/
theorem appendRecord_saturated_one (h : shannonEntropy μ₀ + shannonEntropy ν = cap₁) :
    (appendRecord bath μ₀ ν b₀ cap₀ cap₁ h₀ h₁).Saturated 1 := by
  change shannonEntropy ((appendHistory bath μ₀ ν b₀).record (0 + 1)) = cap₁
  rw [appendHistory_record_succ, shannonEntropy_prod, h]

end Append

/-- The number of states of a distribution with entropy `h` (`exists_probDist_entropy`), less one. -/
def entN {h : ℝ} (hh : 0 ≤ h) : ℕ := (exists_probDist_entropy hh).choose

/-- A distribution with entropy `h` on finitely many states. -/
def entDist {h : ℝ} (hh : 0 ≤ h) : ProbDist (Fin (entN hh + 1)) :=
  (exists_probDist_entropy hh).choose_spec.choose

theorem entDist_entropy {h : ℝ} (hh : 0 ≤ h) : shannonEntropy (entDist hh) = h :=
  (exists_probDist_entropy hh).choose_spec.choose_spec

namespace WitnessData

variable (W : WitnessData)

theorem h₀_nonneg : 0 ≤ Real.log 2 * (W.σ * W.A₀) :=
  mul_nonneg (Real.log_pos one_lt_two).le (mul_nonneg W.σ_pos.le W.A₀_nonneg)

theorem h₁_nonneg [NeZero d] (k : Fin d → ℝ) : 0 ≤ Real.log 2 * (W.σ * (W.horizon d).deltaA k) :=
  mul_nonneg (Real.log_pos one_lt_two).le (mul_nonneg W.σ_pos.le (W.horizon_deltaA_nonneg k))

/-- The record's bath: `k_B = 1` at `T_U`. -/
def bath : ThermalBath := ⟨1, W.TU, one_pos, W.TU_pos⟩

/-- The record's content before anything crosses: entropy `ln 2 σ A₀`. -/
def μ₀ : ProbDist (Fin (entN W.h₀_nonneg + 1)) := entDist W.h₀_nonneg

/-- The label of the pencil of `k`: entropy `ln 2 σ δA(k)`. -/
def ν [NeZero d] (k : Fin d → ℝ) : ProbDist (Fin (entN (W.h₁_nonneg (d := d) k) + 1)) :=
  entDist (W.h₁_nonneg k)

/-- The capacity before the crossing, `ln 2 σ A₀`. -/
def cap₀ : ℝ := Real.log 2 * (W.σ * W.A₀)

/-- The capacity after the crossing, `ln 2 σ (A₀ + δA(k))`. -/
def cap₁ [NeZero d] (k : Fin d → ℝ) : ℝ := Real.log 2 * (W.σ * (W.A₀ + (W.horizon d).deltaA k))

theorem μ₀_entropy : shannonEntropy W.μ₀ = W.cap₀ := entDist_entropy _

theorem ν_entropy [NeZero d] (k : Fin d → ℝ) :
    shannonEntropy (W.ν k) = Real.log 2 * (W.σ * (W.horizon d).deltaA k) := entDist_entropy _

theorem sum_entropy [NeZero d] (k : Fin d → ℝ) :
    shannonEntropy W.μ₀ + shannonEntropy (W.ν k) = W.cap₁ k := by
  rw [μ₀_entropy, ν_entropy, cap₀, cap₁]; ring

/-- The record of the pencil of `k`: before the crossing it holds `ln 2 σ A₀` nats; the crossing
label carries `ln 2 σ δA(k)` nats and is appended. Capacity `ln 2 σ ×` area at each end. -/
def pencilRecord [NeZero d] (k : Fin d → ℝ) : PencilRecord where
  R := Fin (entN W.h₀_nonneg + 1) × Fin (entN (W.h₁_nonneg (d := d) k) + 1)
  β := Fin (entN (W.h₁_nonneg (d := d) k) + 1)
  bath := W.bath
  hist := appendRecord W.bath W.μ₀ (W.ν k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
    (W.sum_entropy k).le
  p := 0
  q := 1
  hpq := zero_le_one

/-- **The witness's horizon cut.** The one-bit-per-registrar capacities and the lost-label
identification are proved. -/
def cut [NeZero d] : HorizonCut (W.lost d) (W.crossSection d) where
  pencil k := W.pencilRecord k
  capacity_start k _ := by
    change W.cap₀ = Real.log 2 * (W.σ * (W.A₀ + 0 * (W.horizon d).deltaA k))
    unfold cap₀; ring
  capacity_stop k _ := by
    change W.cap₁ k = Real.log 2 * (W.σ * (W.A₀ + 1 * (W.horizon d).deltaA k))
    unfold cap₁; ring
  labels_are_lost k _ := by
    rw [lost_bits]
    exact (appendRecord_condInfo W.bath W.μ₀ (W.ν k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
      (W.sum_entropy k).le).trans (W.ν_entropy k)

/-- **THEOREM**. The witness's horizon record is saturated at both ends of every null pencil. -/
theorem cut_saturated [NeZero d] : (W.cut (d := d)).HorizonSaturated := fun k _ =>
  ⟨appendRecord_saturated_zero W.bath W.μ₀ (W.ν k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
      (W.sum_entropy k).le W.μ₀_entropy,
    appendRecord_saturated_one W.bath W.μ₀ (W.ν k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
      (W.sum_entropy k).le (W.sum_entropy k)⟩

/-- **THEOREM**. The witness's horizon record merges nothing on any null pencil. -/
theorem cut_mergeFree [NeZero d] : (W.cut (d := d)).HorizonMergeFree := fun k _ =>
  appendRecord_mergeFree W.bath W.μ₀ (W.ν k) 0 W.cap₀ (W.cap₁ k) W.μ₀_entropy.le
    (W.sum_entropy k).le

/-- **THEOREM** (every hypothesis of the capstones holds in the witness). For every choice of the
witness data and every `d ≥ 3`: one `σ > 0`, reversible emitters at `T_U` with the flux
identification (`LostRegistrars`), the cross-section's density and area change (`CrossSection`),
the horizon cut's capacities and lost labels (`HorizonCut`), `HorizonSaturated`,
`HorizonMergeFree`, the balance, positive bits on every null generator, and Einstein's equation
as the conclusion of `einstein_of_horizonSaturated_mergeFree`. -/
theorem capstone_hypotheses (hd : 3 ≤ d) [NeZero d] :
    (∀ _ : Unit, (W.crossSection d).σ = W.σ) ∧ (∀ _ : Unit, (W.lost d).Reversible) ∧
      (∀ _ : Unit, (W.cut (d := d)).HorizonSaturated) ∧
      (∀ _ : Unit, (W.cut (d := d)).HorizonMergeFree) ∧
      (∀ _ : Unit, RegistrationBalance (W.lost d) (W.crossSection d)) ∧
      (∀ _ : Unit, ∀ k, IsNull k → 0 < (W.lost d).bits k) ∧
      ∃ Λ : ℝ, ∀ x : Unit,
        (W.field d).R x - ((1 / 2 : ℝ) * minkowskiTrace ((W.field d).R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant (W.field d).ħ (W.σ * Real.log 2) • (W.field d).T x :=
  ⟨fun _ => rfl, fun _ => W.lost_reversible, fun _ => W.cut_saturated, fun _ => W.cut_mergeFree,
    fun _ => W.balance, fun _ _ hk => W.lost_bits_pos hk,
    einstein_of_horizonSaturated_mergeFree hd (W.field d) (fun _ => W.lost d)
      (fun _ => W.crossSection d) W.σ_pos (fun _ => rfl) (fun _ => W.lost_reversible)
      (fun _ => W.cut) (fun _ => W.cut_saturated) (fun _ => W.cut_mergeFree)⟩

end WitnessData

/-- The witness data with every constant `1`. -/
def unitData : WitnessData :=
  ⟨1, 1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos, zero_le_one⟩

/-- **THEOREM** (`capstone_inhabited`: the capstones' hypotheses hold together). In every dimension
`d ≥ 3` there are a horizon field `F` on a connected region, matter counts `L`, cross-sections `C`
with one density `σ > 0` and horizon cuts `Hc` at every point, such that: the emitters are
reversible at `T_U` with `k_B = 1` and the flux identification; the density, area change,
capacities and lost-label identification hold; every horizon record is saturated
(`HorizonSaturated`) and merge-free (`HorizonMergeFree`); the balance holds; every null pencil loses
a positive number of bits; and Einstein's equation holds with coupling `2π / (ħ σ ln 2)`. -/
theorem capstone_inhabited {d : ℕ} (hd : 3 ≤ d) :
    ∃ (F : SpacetimeHorizonField Unit d) (L : ∀ x, LostRegistrars (F.horizon x) Unit)
      (C : ∀ x, CrossSection (F.horizon x)) (Hc : ∀ x, HorizonCut (L x) (C x)) (σ : ℝ),
      0 < σ ∧ (∀ x, (C x).σ = σ) ∧ (∀ x, (L x).Reversible) ∧
      (∀ x, (Hc x).HorizonSaturated) ∧ (∀ x, (Hc x).HorizonMergeFree) ∧
      (∀ x, RegistrationBalance (L x) (C x)) ∧
      (∀ x k, IsNull k → 0 < (L x).bits k) ∧
      ∃ Λ : ℝ, ∀ x : Unit,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := unitData.capstone_hypotheses hd
  exact ⟨unitData.field d, fun _ => unitData.lost d, fun _ => unitData.crossSection d,
    fun _ => unitData.cut, unitData.σ, unitData.σ_pos, h1, h2, h3, h4, h5, h6, h7⟩

/-! ## Where whole emitters fail: covariance -/

/-- **THEOREM** (obstruction: covariant whole emitters). Suppose the bits lost across every null
pencil are a natural number `N k` of emitters times a per-emitter amount `b k > 0`, and each
emitter's amount is covariant along rays, `b (t k) = |t| b k` (a clock rate per unit label scaling
as `|t|`, as in `continuumBits_smul_rates`). If the area law holds on every null generator, no
emitter crosses any null pencil and `δA = 0` on every null generator. -/
theorem covariant_whole_crossings_vanish (H : HorizonGeometry d) (N : (Fin d → ℝ) → ℕ)
    (b : (Fin d → ℝ) → ℝ) (hb : ∀ k, IsNull k → 0 < b k)
    (hcov : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → b (t • k) = |t| * b k)
    (area : ∀ k, IsNull k → Real.log 2 * ((N k : ℝ) * b k) = H.η * H.deltaA k)
    (k : Fin d → ℝ) (hk : IsNull k) : N k = 0 ∧ H.deltaA k = 0 := by
  have hl := Real.log_pos one_lt_two
  have hN : N k = 0 := by
    set t : ℝ := ((N k : ℝ) + 1)⁻¹
    have ht : 0 < t := by positivity
    obtain ⟨htk, sc⟩ := deltaA_smul H hk ht.ne'
    have e1 := area _ htk
    rw [sc, hcov k hk t ht.ne', abs_of_pos ht] at e1
    have e2 := area k hk
    have hbk := hb k hk
    -- `ln 2 · N(t k) · t · b k = t² · ln 2 · N k · b k`, so `N(t k) = t · N k`.
    have eq : (N (t • k) : ℝ) = t * N k := by
      have : Real.log 2 * b k * t * (N (t • k) : ℝ) = Real.log 2 * b k * t * (t * N k) := by
        have : H.η * (t ^ 2 * H.deltaA k) = t ^ 2 * (H.η * H.deltaA k) := by ring
        rw [this, ← e2] at e1
        linarith
      exact mul_left_cancel₀ (mul_pos (mul_pos hl hbk) ht).ne' this
    have small : (N (t • k) : ℝ) < 1 := by
      rw [eq]
      change ((N k : ℝ) + 1)⁻¹ * N k < 1
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith
    have zero : N (t • k) = 0 := Nat.lt_one_iff.mp (by exact_mod_cast small)
    rw [zero, Nat.cast_zero] at eq
    exact_mod_cast (mul_eq_zero.mp eq.symm).resolve_left ht.ne'
  refine ⟨hN, ?_⟩
  have := area k hk
  rw [hN, Nat.cast_zero, zero_mul, mul_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left H.η_pos.ne'

/-- **THEOREM** (the witness's emitter is not covariant). In the witness the one emitter of the
pencil of `k` loses `σ δA(k)` bits, which scales as `t²` along every null ray, not as `|t|`. -/
theorem WitnessData.lost_bits_smul (W : WitnessData) [NeZero d] {k : Fin d → ℝ} (hk : IsNull k)
    {t : ℝ} (ht : t ≠ 0) : (W.lost d).bits (t • k) = t ^ 2 * (W.lost d).bits k := by
  rw [W.lost_bits, W.lost_bits, (deltaA_smul _ hk ht).2]
  ring

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.thermalLedger_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.thermalLedger_thermalTick
#print axioms Unification.RegistrationCore.HorizonPencil.singleFamily_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.exists_probDist_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.dustT_symm
#print axioms Unification.RegistrationCore.HorizonPencil.dust_quad
#print axioms Unification.RegistrationCore.HorizonPencil.null_time_ne_zero
#print axioms Unification.RegistrationCore.HorizonPencil.constantCurvature_deltaA_zero
#print axioms Unification.RegistrationCore.HorizonPencil.constantCurvature_bits_zero
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.α_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.TU_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.τ₀_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.horizon_deltaA
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.horizon_deltaA_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.horizon_deltaA_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.einstein_direct
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.emitter_thermalTick
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.stopLabel_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_elapsed
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_bits
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_bits_pos
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.balance
#print axioms Unification.RegistrationCore.HorizonPencil.push_append
#print axioms Unification.RegistrationCore.HorizonPencil.appendHistory_record_zero
#print axioms Unification.RegistrationCore.HorizonPencil.appendHistory_record_succ
#print axioms Unification.RegistrationCore.HorizonPencil.appendRecord_cap_zero
#print axioms Unification.RegistrationCore.HorizonPencil.appendRecord_cap_one
#print axioms Unification.RegistrationCore.HorizonPencil.appendRecord_condInfo
#print axioms Unification.RegistrationCore.HorizonPencil.appendRecord_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.appendRecord_saturated_zero
#print axioms Unification.RegistrationCore.HorizonPencil.appendRecord_saturated_one
#print axioms Unification.RegistrationCore.HorizonPencil.entDist_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.h₀_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.h₁_nonneg
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.μ₀_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.ν_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.sum_entropy
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.cut_saturated
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.cut_mergeFree
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.capstone_hypotheses
#print axioms Unification.RegistrationCore.HorizonPencil.capstone_inhabited
#print axioms Unification.RegistrationCore.HorizonPencil.covariant_whole_crossings_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.WitnessData.lost_bits_smul
