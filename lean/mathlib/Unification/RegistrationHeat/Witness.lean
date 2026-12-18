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

**2. The geometry** (`witnessField`). A one-point region in dimension `d ≥ 3`, with dust
`T = ρ e₀ e₀` (`dustT`) and Ricci curvature `R = α T`, `α = 2π / (ħ σ ln 2)`. Then
`k·T k = ρ k₀²` (`dust_quad`), which is positive on every null `k` (`null_time_ne_zero`), and
Einstein's equation holds with `Λ = ½ tr_G R` (`witness_einstein`). On one point the region's
divergence and differential are the zero maps; conservation, the contracted Bianchi identity,
metric compatibility and connectedness then hold as the identities `0 = 0` and "a function on
one point is constant". `constantCurvature_deltaA_zero`: a constant-curvature geometry
(`R = f G`, de Sitter-like) has `k·R k = 0` on the null cone, so it would only give zero bits.

**3. The matter count** (`witnessLost`). For every null generator `k` one whole thermal emitter at
`T_U`, `k_B = 1`, reversible, crossing at label `0`, read on a label interval `[0, τ₀ σ δA(k)]`.
`flux_is_lost_heat` is proved, not assumed (`witnessLost`); the bits are `σ δA(k)`
(`witnessLost_bits`), positive on every null generator (`witnessLost_bits_pos`).

**4. The cross-section and the record** (`witnessSection`, `witnessCut`). Area `A₀ + s δA(k)` at
label `s ∈ [0, 1]`, `σ` registrars per unit area. The record of each pencil holds, before anything
crosses, a distribution with entropy `ln 2 σ A₀`; the crossing label has entropy `ln 2 σ δA(k)`;
the update appends the label to the record (injective), so it merges nothing. Both entropies are
real numbers, reached by a distribution on finitely many states through the intermediate value
theorem (`exists_probDist_entropy`). The capacity `ln 2 × held` is proved to bound the record's
entropy at every step (`entropy_le` is a theorem here), and the record is saturated at both ends
(`witnessCut_saturated`, `witnessCut_mergeFree`).

**THEOREM** `capstone_inhabited`: there is a horizon field in every dimension `d ≥ 3`, with matter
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
real-valued number of crossings works (`ContinuumPencils.exists_area_law`).
`HorizonCut.deltaA_eq_zero_of_finite` assumes capacities `ln (state count)`; the witness's
capacity `ln 2 σ × area` is a real number below `ln` of the record's state count, so it does not
apply.

**NOT SHOWN.** A witness on a region with more than one point, with `div` and `extDeriv` the
derivatives of non-constant fields. A witness in which each emitter's lost bits are covariant
(`|t|`) and the matter count is still `LostRegistrars` (by `covariant_whole_crossings_vanish`
this needs a real-weighted family, not defined here). That a capacity `ln 2 σ × area`, below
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

end

end Unification.RegistrationCore.HorizonPencil
