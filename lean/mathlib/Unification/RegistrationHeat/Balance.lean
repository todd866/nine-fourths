import Unification.RegistrationHeat.AreaCut

/-!
# The horizon balance: Einstein's equation is a balance of two registration counts

Two counts are kept apart here, and the physics is the statement that they are equal.

* **MATTER SIDE** (`LostRegistrars.bits`, `RegistrationHeat/Pencil.lean`): the registrations
  lost with the emitters that cross the pencil of a null generator `k`, each counted on its own
  clock after its own crossing. A `TickCount` increment: never negative.
* **GEOMETRY SIDE** (`CrossSection.gained`, defined here): the change, over the pencil, of the
  number of registrars held on the horizon's cross-section, under the two **NAMED HYPOTHESES**
  `CrossSection.density` (registrars at `σ` per unit area) and `CrossSection.area_change` (the
  cross-section's area changes by Raychaudhuri's `δA = c (k·R k)`). A signed number.

No relation between the two is built into either definition.

**THE BALANCE** (`RegistrationBalance`, a **NAMED HYPOTHESIS** when used as an input): on every
null generator the two counts are equal. `balance_iff_area_law`: in entropy units it is
`ln 2 · bits = η δA` with `η = σ ln 2`.

**THEOREMS.**
* (a) `wedge_integral`, `continuumBits_eq`: an emitter crossing at label `s` of a pencil ending at
  `ε` loses `r (ε − s)/τ₀` ticks (`lostTicksAt`, as in `emitter_elapsed_crossing`); with crossings
  at density `ν` per unit label on `[0, ε]` the total is `ν r ε² / (2 τ₀)`, quadratic in the
  extent (`continuumBits_smul`), the scaling of `δA` under `k ↦ t k` (`deltaA_smul`).
  `continuumBits_eq_weight`: it is (crossings × ticks per unit label, per unit area) times
  Jacobson's pencil weight `∫ (ε − s) ds dA`, the same weight `c` that multiplies `δA` and `δQ`.
  `ContinuumPencils.exists_area_law`: on every horizon geometry with `k·R k ≥ 0` on the null cone
  there is a continuum of crossings, covariant under rescaling, whose bits satisfy the area law
  on the whole cone (for `σ > 0`, nonzero wherever `δA ≠ 0`). Contrast `integer_crossings_vanish`.
* (a, the finite family) `EmitterFamily.pencilBits_linear`, `pencilBits_evenly_spaced`: `N`
  emitters crossing evenly spaced lose exactly `N r (q − p)/(2 τ₀)` bits.
  `evenly_spaced_eq_continuum`: at `N = ν (q − p)` this is the continuum count and also
  `N² · r / (2 ν τ₀)`. `LostRegistrars.evenly_spaced_vanish` (obstruction): whole emitters,
  evenly spaced at one density per unit label for every generator, cannot carry the area law on
  the whole cone unless nothing crosses. Real-valued lost ticks alone do not remove the
  obstruction; a real-valued number of crossings (a density) does.
* (b) `CrossSection.gained_eq`: the geometry count is `σ δA`. `CrossSection.lattice`: the lattice
  instance, one registrar per site of spacing `a`, `σ = 1 / a²`.
* (c) `clausius_of_balance`, `balance_of_clausius`, `balance_iff_clausius`: with reversible
  emitters and the named flux identification, the balance is Jacobson's Clausius relation with
  `η = σ ln 2`. `balance_iff_einstein_pointwise`, `einstein_unique_of_balance`: the balance holds
  on every null generator exactly when `(2π / ħ σ ln 2) T = R + f G` for some (then unique) `f`
  (`d ≥ 3`). `balance_iff_einstein`, `balance_iff_einstein_standard`: over a connected region
  with conservation and the contracted Bianchi identity, the balance at every point holds exactly
  when Einstein's equation holds with a cosmological constant and `G_N = 1 / (4 ħ σ ln 2)`
  (`newtonG_density`).
* (c, what kind of statement) `balance_iff_null_einstein`: the balance is, on the null cone,
  `(2π / ħ σ ln 2) k·T k = k·R k`, the null–null component of Einstein's equation.
  `balance_not_from_matter`: the matter side's hypotheses do not involve `R`; a geometry with the
  same matter and doubled curvature satisfies all of them, and no cross-section count at the
  same density balances there. `balance_density_unique`: the balance fixes `σ`.
* (d) `CrossSection.gained_neg_of_shrinking`, `balance_fails_of_shrinking`: where `δA < 0` the
  geometry count is negative and the matter count is not, so the balance fails.
  `balance_nullConvergence`: the balance implies `k·R k ≥ 0` on the null cone.
* (e) `EmitterFamily.lostHeat_linear`, `lostHeat_eq_boostFlux`, `energy_of_boostFlux`: an
  emitter's lost heat is its Landauer cost per tick times `r (q − s)/τ₀`, which is Jacobson's
  boost weight `(q − s)`; it equals the boost-weighted energy `κ E (q − s)` exactly when
  `κ E = T ln 2 · r / τ₀` (**NAMED HYPOTHESIS** form `EnergyIsTickCost`).
  `flux_is_lost_heat_of_boost`: the flux identification follows from that and from `δQ` being
  the boost-weighted energy of the crossing emitters (`FluxIsBoostEnergy`, named).
  `ContinuumPencils.flux_iff`: in the continuum the identification holds exactly when
  `κ k·T k = T_U ln 2 · n r / τ₀`, a local statement independent of the pencil's extent.

**NOT SHOWN.** That the balance holds: it is equivalent to the field equation, given the rest.
That the lost registrations of crossing matter are held on the cross-section (a conservation of
registrations across the horizon); `lostCount_eq` only splits an emitter's count into the outside
record and the lost part, and says nothing about where the lost part is held. A signed form of
the balance where `δA < 0`. The flux identification itself: it is reduced to `FluxIsBoostEnergy`
and `EnergyIsTickCost`, both still inputs.
-/

namespace Unification.RegistrationCore.HorizonPencil

open Real TickCount Horizon Jacobson Matrix

/-! ## (a) The count over a pencil of extent `ε` -/

/-- **THEOREM**. `∫₀^ε (ε − s) ds = ε² / 2`. -/
theorem wedge_integral (ε : ℝ) : ∫ s in (0 : ℝ)..ε, (ε - s) = ε ^ 2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul]
  ring

/-- Ticks lost by an emitter whose clock reads `r` per unit label, ticking every `τ₀`, crossing at
label `s` of a pencil ending at label `ε`: `r (ε − s) / τ₀` (the value of
`emitter_elapsed_crossing` for a linear clock, `EmitterFamily.pencilBits_linear`). -/
noncomputable def lostTicksAt (r τ₀ ε s : ℝ) : ℝ := r * (ε - s) / τ₀

/-- The continuum count: crossings at density `ν` per unit label on `[0, ε]`, each losing
`lostTicksAt r τ₀ ε s` ticks. -/
noncomputable def continuumBits (ν r τ₀ ε : ℝ) : ℝ := ν * ∫ s in (0 : ℝ)..ε, lostTicksAt r τ₀ ε s

/-- **THEOREM**. The continuum count is `ν r ε² / (2 τ₀)`. -/
theorem continuumBits_eq (ν r τ₀ ε : ℝ) : continuumBits ν r τ₀ ε = ν * r * ε ^ 2 / (2 * τ₀) := by
  unfold continuumBits lostTicksAt
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, wedge_integral]
  ring

/-- **THEOREM** (quadratic in the extent). Stretching the pencil's extent by `|t|` multiplies the
continuum count by `t²`, as rescaling the generator by `t` multiplies `δA` (`deltaA_smul`). -/
theorem continuumBits_smul (ν r τ₀ ε t : ℝ) :
    continuumBits ν r τ₀ (|t| * ε) = t ^ 2 * continuumBits ν r τ₀ ε := by
  rw [continuumBits_eq, continuumBits_eq, mul_pow, sq_abs]
  ring

/-- **THEOREM** (the same in the generator's own label). Keeping the window `ε` and reading the
generator `t k`, whose label runs `1/|t|` as fast, the density per unit label and the clock rate
per unit label are both multiplied by `|t|`; the count is multiplied by `t²`. -/
theorem continuumBits_smul_rates (ν r τ₀ ε t : ℝ) :
    continuumBits (|t| * ν) (|t| * r) τ₀ ε = t ^ 2 * continuumBits ν r τ₀ ε := by
  rw [continuumBits_eq, continuumBits_eq, ← sq_abs t]
  ring

/-- Jacobson's pencil weight `∫ (ε − s) ds dA` for cross-section `A` and extent `ε`; with `λ = s − ε`
the affine parameter vanishing at the end of the pencil, this is `∫ (−λ) dλ dA`. -/
noncomputable def pencilWeight (A ε : ℝ) : ℝ := A * ∫ s in (0 : ℝ)..ε, (ε - s)

theorem pencilWeight_eq (A ε : ℝ) : pencilWeight A ε = A * (ε ^ 2 / 2) := by
  rw [pencilWeight, wedge_integral]

/-- **THEOREM** (one weight). With `n` crossings per unit label per unit cross-section and
cross-section `A`, the continuum count is `(n r / τ₀)` times Jacobson's pencil weight: the same
weight that multiplies `k·R k` in `δA` and `k·T k` in `δQ`. -/
theorem continuumBits_eq_weight (n A r τ₀ ε : ℝ) :
    continuumBits (n * A) r τ₀ ε = n * r / τ₀ * pencilWeight A ε := by
  rw [continuumBits_eq, pencilWeight_eq]
  ring

/-! ## (a) A finite family with linear clocks -/

namespace EmitterFamily

variable {ι : Type*} (F : EmitterFamily ι)

/-- **THEOREM**. If the pencil starts at its bifurcation, every emitter is across by `q`, all tick
at `τ₀` and each clock reads `r` per unit label from the emitter's crossing label `s i`, the
pencil's bits are `∑ r (q − s i) / τ₀`. -/
theorem pencilBits_linear {p q : ℝ} (hpq : p ≤ q)
    (hstart : ∀ i ∈ F.emitters, F.clock i p ≤ (F.emitter i).cross)
    (hend : ∀ i ∈ F.emitters, (F.emitter i).cross ≤ F.clock i q) {τ₀ r : ℝ}
    (htick : ∀ i ∈ F.emitters, (F.emitter i).ledger.thermalTick = τ₀) (s : ι → ℝ)
    (hlin : ∀ i ∈ F.emitters, F.clock i q - (F.emitter i).cross = r * (q - s i)) :
    F.pencilCount.elapsed p q = ∑ i ∈ F.emitters, lostTicksAt r τ₀ q (s i) := by
  have hall : F.crossedBy q = F.emitters := Finset.filter_true_of_mem fun i hi => hend i hi
  rw [F.pencilBits_of_bifurcation hpq hstart, hall]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hlin i hi, htick i hi, lostTicksAt]

end EmitterFamily

/-- **THEOREM**. `∑_{j < N} (j + 1/2) = N² / 2`. -/
theorem sum_range_add_half (N : ℕ) : ∑ j ∈ Finset.range N, ((j : ℝ) + 1 / 2) = (N : ℝ) ^ 2 / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Evenly spaced crossing labels: `N` emitters at the midpoints of `N` equal parts of `[p, q]`. -/
noncomputable def evenLabel (N : ℕ) (p q : ℝ) (j : ℕ) : ℝ := p + ((j : ℝ) + 1 / 2) * (q - p) / N

/-- **THEOREM**. Evenly spaced, the lost ticks sum to `N r (q − p) / (2 τ₀)`: half of what `N`
emitters would lose if all crossed at the start. -/
theorem sum_evenly_spaced (N : ℕ) (r τ₀ p q : ℝ) :
    ∑ j ∈ Finset.range N, lostTicksAt r τ₀ q (evenLabel N p q j) = N * r * (q - p) / (2 * τ₀) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h : ∀ j ∈ Finset.range N, lostTicksAt r τ₀ q (evenLabel N p q j) =
      r * (q - p) / τ₀ - r * (q - p) / (τ₀ * N) * ((j : ℝ) + 1 / 2) := by
    intro j _
    unfold lostTicksAt evenLabel
    field_simp
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, sum_range_add_half]
  field_simp
  ring

namespace EmitterFamily

/-- **THEOREM** (the finite count). `N` emitters crossing evenly spaced in `[p, q]`, under the
hypotheses of `pencilBits_linear`, lose exactly `N r (q − p) / (2 τ₀)` bits. -/
theorem pencilBits_evenly_spaced (F : EmitterFamily ℕ) {N : ℕ} (hF : F.emitters = Finset.range N)
    {p q : ℝ} (hpq : p ≤ q)
    (hstart : ∀ i ∈ F.emitters, F.clock i p ≤ (F.emitter i).cross)
    (hend : ∀ i ∈ F.emitters, (F.emitter i).cross ≤ F.clock i q) {τ₀ r : ℝ}
    (htick : ∀ i ∈ F.emitters, (F.emitter i).ledger.thermalTick = τ₀)
    (hlin : ∀ i ∈ F.emitters, F.clock i q - (F.emitter i).cross = r * (q - evenLabel N p q i)) :
    F.pencilCount.elapsed p q = N * r * (q - p) / (2 * τ₀) := by
  rw [F.pencilBits_linear hpq hstart hend htick _ hlin, hF, sum_evenly_spaced]

end EmitterFamily

/-- **THEOREM**. If the number of evenly spaced crossings is a density `ν` per unit label times
the extent, the finite count equals the continuum count, and it is `N²` times `r / (2 ν τ₀)`. -/
theorem evenly_spaced_eq_continuum {N : ℕ} {ν r τ₀ p q : ℝ} (hν : ν ≠ 0)
    (hN : (N : ℝ) = ν * (q - p)) :
    (N : ℝ) * r * (q - p) / (2 * τ₀) = continuumBits ν r τ₀ (q - p) ∧
      (N : ℝ) * r * (q - p) / (2 * τ₀) = (N : ℝ) ^ 2 * (r / (2 * ν * τ₀)) := by
  rw [continuumBits_eq]
  have hqp : q - p = N / ν := by rw [hN]; field_simp
  constructor
  · rw [hN]; ring
  · rw [hqp]; field_simp

variable {d : ℕ}

/-- **THEOREM** (obstruction for whole emitters at a fixed density). If the bits lost across every
null pencil are `N k ²` times one fixed `b > 0`, with `N k` a natural number, and the area law
holds on every null generator, then `N k = 0` and `δA = 0` on every null generator. -/
theorem square_crossings_vanish (H : HorizonGeometry d) {b : ℝ} (hb : 0 < b)
    (N : (Fin d → ℝ) → ℕ)
    (area : ∀ k, IsNull k → Real.log 2 * ((N k : ℝ) ^ 2 * b) = H.η * H.deltaA k)
    (k : Fin d → ℝ) (hk : IsNull k) : N k = 0 ∧ H.deltaA k = 0 := by
  obtain ⟨h0, hA⟩ := integer_crossings_vanish H hb (fun k => N k ^ 2)
    (fun k hk => by push_cast; exact area k hk) k hk
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h0, hA⟩

namespace LostRegistrars

variable {H : HorizonGeometry d} (L : LostRegistrars H ℕ)

/-- **THEOREM** (obstruction: evenly spaced whole emitters). Suppose every null pencil has `N k`
emitters, evenly spaced in its interval, starting at the bifurcation and all across by the end,
with one tick `τ₀`, one clock rate `r` per unit label and one density `ν` of crossings per unit
label (`N k = ν × extent`), the same for every generator. If the area law holds on every null
generator, nothing crosses any null pencil and `δA = 0` on the whole null cone. The lost ticks are
real-valued, but their sum is `N k ²` times a fixed amount, so `square_crossings_vanish` applies. -/
theorem evenly_spaced_vanish (N : (Fin d → ℝ) → ℕ) {ν r τ₀ : ℝ} (hν : 0 < ν) (hr : 0 < r)
    (hτ₀ : 0 < τ₀)
    (hF : ∀ k, (L.family k).emitters = Finset.range (N k))
    (hstart : ∀ k, ∀ i ∈ (L.family k).emitters,
      (L.family k).clock i (L.start k) ≤ ((L.family k).emitter i).cross)
    (hend : ∀ k, ∀ i ∈ (L.family k).emitters,
      ((L.family k).emitter i).cross ≤ (L.family k).clock i (L.stop k))
    (htick : ∀ k, ∀ i ∈ (L.family k).emitters, ((L.family k).emitter i).ledger.thermalTick = τ₀)
    (hlin : ∀ k, ∀ i ∈ (L.family k).emitters, (L.family k).clock i (L.stop k) -
      ((L.family k).emitter i).cross = r * (L.stop k - evenLabel (N k) (L.start k) (L.stop k) i))
    (hdens : ∀ k, (N k : ℝ) = ν * (L.stop k - L.start k))
    (area : ∀ k, IsNull k → Real.log 2 * L.bits k = H.η * H.deltaA k)
    (k : Fin d → ℝ) (hk : IsNull k) : N k = 0 ∧ H.deltaA k = 0 := by
  have hbits : ∀ k, L.bits k = (N k : ℝ) ^ 2 * (r / (2 * ν * τ₀)) := fun k => by
    rw [LostRegistrars.bits, (L.family k).pencilBits_evenly_spaced (hF k) (L.start_le k)
      (hstart k) (hend k) (htick k) (hlin k)]
    exact (evenly_spaced_eq_continuum hν.ne' (hdens k)).2
  exact square_crossings_vanish H (b := r / (2 * ν * τ₀)) (by positivity) N
    (fun k hk => by rw [← hbits k]; exact area k hk)
    k hk

end LostRegistrars

/-! ## (a) The continuum is consistent with the area law on the whole cone -/

/-- Continuum pencils on a horizon geometry: for each null generator `k`, crossings at density
`n k` per unit label per unit cross-section, each emitter's clock reading `r k` per unit label and
ticking every `τ₀`, on a pencil of cross-section `A` and extent `ε`. The field `weight_eq` is the
**NAMED HYPOTHESIS** that Jacobson's pencil weight `c` is this pencil's `∫ (ε − s) ds dA`. -/
structure ContinuumPencils (H : HorizonGeometry d) where
  n : (Fin d → ℝ) → ℝ
  r : (Fin d → ℝ) → ℝ
  τ₀ : ℝ
  A : ℝ
  ε : ℝ
  τ₀_pos : 0 < τ₀
  /-- **NAMED HYPOTHESIS** (one weight). -/
  weight_eq : H.c = pencilWeight A ε

namespace ContinuumPencils

variable {H : HorizonGeometry d} (P : ContinuumPencils H)

/-- The continuum matter count on the pencil of `k`. -/
noncomputable def bits (k : Fin d → ℝ) : ℝ := continuumBits (P.n k * P.A) (P.r k) P.τ₀ P.ε

/-- **THEOREM**. The continuum count is `(n r / τ₀) · c`. -/
theorem bits_eq_weight (k : Fin d → ℝ) : P.bits k = P.n k * P.r k / P.τ₀ * H.c := by
  rw [bits, continuumBits_eq_weight, P.weight_eq]

/-- **THEOREM** (the weight cancels). On a null generator the continuum count satisfies
`bits = σ δA` exactly when `n r / τ₀ = σ k·R k`: a local statement, free of the pencil's size. -/
theorem area_law_iff (σ : ℝ) {k : Fin d → ℝ} (hk : IsNull k) :
    P.bits k = σ * H.deltaA k ↔ P.n k * P.r k / P.τ₀ = σ * (k ⬝ᵥ (H.R *ᵥ k)) := by
  rw [bits_eq_weight, H.raychaudhuri_area k hk]
  have hc := H.c_pos.ne'
  constructor
  · intro h; apply mul_right_cancel₀ hc; linarith
  · intro h; rw [h]; ring

/-- Covariance along rays: rescaling the generator by `t ≠ 0` multiplies (crossings per unit
label) × (clock rate per unit label) by `t²` (each by `|t|` when the label runs `1/|t|` as fast). -/
def Covariant : Prop :=
  ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → P.n (t • k) * P.r (t • k) = t ^ 2 * (P.n k * P.r k)

/-- **THEOREM**. Under covariance the continuum count is quadratic along every null ray. -/
theorem bits_smul (hP : P.Covariant) {k : Fin d → ℝ} (hk : IsNull k) {t : ℝ} (ht : t ≠ 0) :
    P.bits (t • k) = t ^ 2 * P.bits k := by
  rw [bits_eq_weight, bits_eq_weight, hP k hk t ht]
  ring

/-- **THEOREM** (the area law propagates along rays). Under covariance, if the continuum count
satisfies the area law on a null generator, it satisfies it on every nonzero rescaling. -/
theorem area_law_smul (hP : P.Covariant) {σ : ℝ} {k : Fin d → ℝ} (hk : IsNull k)
    (h : P.bits k = σ * H.deltaA k) {t : ℝ} (ht : t ≠ 0) :
    P.bits (t • k) = σ * H.deltaA (t • k) := by
  rw [P.bits_smul hP hk ht, h, (deltaA_smul H hk ht).2]
  ring

/-- **THEOREM** (consistency on the whole cone). For every horizon geometry with `k·R k ≥ 0` on the
null cone and every `σ`, there are covariant continuum pencils with nonnegative density on every
null generator whose count is `σ δA` on every null generator. -/
theorem exists_area_law (H : HorizonGeometry d) {σ : ℝ} (hσ : 0 ≤ σ)
    (hR : ∀ k, IsNull k → 0 ≤ k ⬝ᵥ (H.R *ᵥ k)) :
    ∃ P : ContinuumPencils H, P.Covariant ∧ (∀ k, IsNull k → 0 ≤ P.n k) ∧
      ∀ k, IsNull k → P.bits k = σ * H.deltaA k := by
  refine ⟨⟨fun k => σ * (k ⬝ᵥ (H.R *ᵥ k)), fun _ => 1, 1, 2 * H.c, 1, one_pos, ?_⟩, ?_, ?_, ?_⟩
  · rw [pencilWeight_eq]; ring
  · intro k _ t _
    simp only [mul_one, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  · intro k hk; exact mul_nonneg hσ (hR k hk)
  · intro k hk
    rw [area_law_iff _ σ hk]
    simp

end ContinuumPencils


/-! ## (b) The geometry side: registrars held on the cross-section -/

/-- The horizon's cross-section, read along each pencil. `held k s` is the number of registrars
the cross-section of the pencil of `k` holds at label `s` (real-valued: a density times an area),
`area k s` its area, and `[start k, stop k]` the interval of label. Two fields are
**NAMED HYPOTHESES**: `density` (registrars at `σ` per unit area) and `area_change` (over the
interval the area changes by Raychaudhuri's `δA`). Nothing here refers to the matter crossing. -/
structure CrossSection (H : HorizonGeometry d) where
  σ : ℝ
  σ_pos : 0 < σ
  start : (Fin d → ℝ) → ℝ
  stop : (Fin d → ℝ) → ℝ
  area : (Fin d → ℝ) → ℝ → ℝ
  held : (Fin d → ℝ) → ℝ → ℝ
  /-- **NAMED HYPOTHESIS** (density): `σ` registrars per unit area of cross-section. -/
  density : ∀ k s, held k s = σ * area k s
  /-- **NAMED HYPOTHESIS** (area change): the cross-section's area changes by `δA = c (k·R k)`. -/
  area_change : ∀ k, IsNull k → area k (stop k) - area k (start k) = H.deltaA k

namespace CrossSection

variable {H : HorizonGeometry d} (C : CrossSection H)

/-- **The geometry count**: registrars the cross-section gains over the interval (signed). -/
noncomputable def gained (k : Fin d → ℝ) : ℝ := C.held k (C.stop k) - C.held k (C.start k)

/-- **THEOREM**. The geometry count is `σ δA` on every null generator. -/
theorem gained_eq {k : Fin d → ℝ} (hk : IsNull k) : C.gained k = C.σ * H.deltaA k := by
  rw [gained, C.density, C.density, ← mul_sub, C.area_change k hk]

/-- **THEOREM** (d). Where the area shrinks, the geometry count is negative. -/
theorem gained_neg_of_shrinking {k : Fin d → ℝ} (hk : IsNull k) (hA : H.deltaA k < 0) :
    C.gained k < 0 := by
  rw [C.gained_eq hk]; exact mul_neg_of_pos_of_neg C.σ_pos hA

/-- **CONSTRUCTION** (lattice). One registrar per site of a cross-section of spacing `a`: `held` is
the number of sites, the area is `a²` per site, so `density` holds with `σ = 1 / a²`. The area
change is still the input `area_change`. -/
noncomputable def lattice {a : ℝ} (ha : 0 < a) (sites : (Fin d → ℝ) → ℝ → ℕ)
    (start stop : (Fin d → ℝ) → ℝ)
    (area_change : ∀ k, IsNull k →
      a ^ 2 * (sites k (stop k) : ℝ) - a ^ 2 * (sites k (start k) : ℝ) = H.deltaA k) :
    CrossSection H where
  σ := 1 / a ^ 2
  σ_pos := by positivity
  start := start
  stop := stop
  area k s := a ^ 2 * (sites k s : ℝ)
  held k s := sites k s
  density k s := by field_simp
  area_change := area_change

/-- **THEOREM**. On the lattice the geometry count is the change in the number of sites. -/
theorem lattice_gained {a : ℝ} (ha : 0 < a) (sites : (Fin d → ℝ) → ℝ → ℕ)
    (start stop : (Fin d → ℝ) → ℝ) (hA) (k : Fin d → ℝ) :
    (lattice (H := H) ha sites start stop hA).gained k =
      (sites k (stop k) : ℝ) - sites k (start k) := rfl

end CrossSection

/-! ## (c) The balance -/

section Balance

variable {H : HorizonGeometry d} {ι : Type*}

/-- **THE BALANCE**: on every null generator, the registrations lost with the crossing matter
equal the registrars the horizon's cross-section gains. An input wherever it is used as one. -/
def RegistrationBalance (L : LostRegistrars H ι) (C : CrossSection H) : Prop :=
  ∀ k, IsNull k → L.bits k = C.gained k

/-- **THEOREM**. In entropy units the balance is the area law with `η = σ ln 2`. -/
theorem balance_iff_area_law (L : LostRegistrars H ι) (C : CrossSection H) :
    RegistrationBalance L C ↔
      ∀ k, IsNull k → Real.log 2 * L.bits k = C.σ * Real.log 2 * H.deltaA k := by
  have hl := (Real.log_pos one_lt_two).ne'
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [C.gained_eq hk]
  constructor
  · intro h; rw [h]; ring
  · intro h; apply mul_left_cancel₀ hl; linarith

/-- The same local horizon with its entropy density replaced by `η`. -/
def geometryWithEta (H : HorizonGeometry d) (η : ℝ) (hη : 0 < η) : HorizonGeometry d :=
  { H with η := η, η_pos := hη }

theorem densityEta_pos {σ : ℝ} (hσ : 0 < σ) : 0 < σ * Real.log 2 :=
  mul_pos hσ (Real.log_pos one_lt_two)

/-- **THEOREM** (balance ⇒ Clausius). With reversible emitters and the named flux identification
of `L`, the balance gives Jacobson's Clausius relation `δQ = T_U η δA` with `η = σ ln 2`. -/
theorem clausius_of_balance (L : LostRegistrars H ι) (C : CrossSection H) (hR : L.Reversible)
    (hB : RegistrationBalance L C) :
    ∀ k, IsNull k → H.deltaQ k = H.TU * (C.σ * Real.log 2) * H.deltaA k := by
  intro k hk
  rw [L.heat_law hR k hk, hB k hk, C.gained_eq hk]
  ring

/-- **THEOREM** (Clausius ⇒ balance). With reversible emitters and the named flux identification,
the Clausius relation with `η = σ ln 2` gives the balance. -/
theorem balance_of_clausius (L : LostRegistrars H ι) (C : CrossSection H) (hR : L.Reversible)
    (hC : ∀ k, IsNull k → H.deltaQ k = H.TU * (C.σ * Real.log 2) * H.deltaA k) :
    RegistrationBalance L C := by
  intro k hk
  have h1 := L.heat_law hR k hk
  rw [hC k hk] at h1
  have hT := horizon_TU_pos H
  have hl := Real.log_pos one_lt_two
  rw [C.gained_eq hk]
  have : H.TU * Real.log 2 * L.bits k = H.TU * Real.log 2 * (C.σ * H.deltaA k) := by
    linarith
  exact mul_left_cancel₀ (mul_pos hT hl).ne' this

/-- **THEOREM**. Given reversible emitters and the named flux identification, the balance is
Jacobson's Clausius relation with `η = σ ln 2`. -/
theorem balance_iff_clausius (L : LostRegistrars H ι) (C : CrossSection H) (hR : L.Reversible) :
    RegistrationBalance L C ↔
      ∀ k, IsNull k → H.deltaQ k = H.TU * (C.σ * Real.log 2) * H.deltaA k :=
  ⟨clausius_of_balance L C hR, balance_of_clausius L C hR⟩

/-- **THEOREM** (Einstein ⇔ balance, at a point). In dimension `d ≥ 3`, with reversible emitters
at `T_U` and the named flux identification of `L`, and the named density and area-change
hypotheses of `C`: the two counts balance on every null generator exactly when
`(2π / ħ σ ln 2) T = R + f G` for some `f`. -/
theorem balance_iff_einstein_pointwise (hd : 3 ≤ d) (L : LostRegistrars H ι) (C : CrossSection H)
    (hR : L.Reversible) :
    RegistrationBalance L C ↔
      ∃ f : ℝ, couplingConstant H.ħ (C.σ * Real.log 2) • H.T = H.R + f • minkowskiMatrix d :=
  (balance_iff_clausius L C hR).trans
    (clausius_iff_proportional_plus_metric hd (geometryWithEta H _ (densityEta_pos C.σ_pos)))

/-- **THEOREM** (the scalar is unique). Under the balance, the `f` of
`balance_iff_einstein_pointwise` is unique. -/
theorem einstein_unique_of_balance (hd : 3 ≤ d) (L : LostRegistrars H ι) (C : CrossSection H)
    (hR : L.Reversible) (hB : RegistrationBalance L C) :
    ∃! f : ℝ, couplingConstant H.ħ (C.σ * Real.log 2) • H.T = H.R + f • minkowskiMatrix d :=
  jacobson_pointwise hd ⟨geometryWithEta H _ (densityEta_pos C.σ_pos), clausius_of_balance L C hR hB⟩

/-- **THEOREM** (what kind of statement the balance is). With reversible emitters and the named
flux identification, the balance holds exactly when, on every null generator,
`(2π / ħ σ ln 2) k·T k = k·R k`: the null–null component of Einstein's equation. -/
theorem balance_iff_null_einstein (L : LostRegistrars H ι) (C : CrossSection H)
    (hR : L.Reversible) :
    RegistrationBalance L C ↔ ∀ k, IsNull k →
      couplingConstant H.ħ (C.σ * Real.log 2) * (k ⬝ᵥ (H.T *ᵥ k)) = k ⬝ᵥ (H.R *ᵥ k) := by
  rw [balance_iff_clausius L C hR]
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [H.heat_flux k hk, H.unruh_temp, H.raychaudhuri_area k hk]
  have hκ := H.κ_pos.ne'; have hc := H.c_pos.ne'; have hħ := H.ħ_pos.ne'
  have hpi := Real.pi_pos.ne'; have hσ := C.σ_pos.ne'
  have hl := (Real.log_pos one_lt_two).ne'
  unfold couplingConstant
  constructor
  · intro h
    field_simp at h
    field_simp
    linarith
  · intro h
    rw [← h]
    field_simp

/-- **THEOREM** (the balance fixes the density). Two cross-section counts that both balance the
same matter count on a null generator with `δA ≠ 0` have the same `σ`. -/
theorem balance_density_unique (L : LostRegistrars H ι) (C₁ C₂ : CrossSection H)
    (h₁ : RegistrationBalance L C₁) (h₂ : RegistrationBalance L C₂) {k : Fin d → ℝ}
    (hk : IsNull k) (hA : H.deltaA k ≠ 0) : C₁.σ = C₂.σ := by
  have := (h₁ k hk).symm.trans (h₂ k hk)
  rw [C₁.gained_eq hk, C₂.gained_eq hk] at this
  exact mul_right_cancel₀ hA this

/-! ### The balance over a region -/

/-- The region with its entropy density replaced by `η` at every point. -/
def fieldWithEta {M : Type*} (F : SpacetimeHorizonField M d) (η : ℝ)
    (hη : 0 < η) : SpacetimeHorizonField M d where
  toSpacetimeDiffGeom := F.toSpacetimeDiffGeom
  η := η
  η_pos := hη
  ħ := F.ħ
  ħ_pos := F.ħ_pos
  c := F.c
  c_pos := F.c_pos
  horizon x := geometryWithEta (F.horizon x) η hη
  horizon_T x := F.horizon_T x
  horizon_R x := F.horizon_R x
  horizon_η _ := rfl
  horizon_ħ x := F.horizon_ħ x
  horizon_c x := F.horizon_c x

/-- **THEOREM**. `G_N = 1 / (4 ħ σ ln 2)` at `η = σ ln 2`. -/
theorem newtonG_density (ħ σ : ℝ) : newtonG ħ (σ * Real.log 2) = 1 / (4 * ħ * σ * Real.log 2) := by
  unfold newtonG; ring_nf

/-- **THEOREM** (Einstein's equation ⇔ the balance, over a region). On a connected region `M` of
dimension `d ≥ 3` with `SpacetimeHorizonField` (conservation `∇T = 0`, the contracted Bianchi
identity, metric compatibility and connectedness are its fields): suppose at every point `x` the
matter count `L x` has reversible emitters at `T_U` and the named flux identification, and the
geometry count `C x` has the named density and area-change hypotheses with one density `σ`.
Then the two counts balance on every null generator at every point exactly when Einstein's
equation `R − ½ (tr R) G + Λ G = (2π / ħ σ ln 2) T` holds at every point for some `Λ`. -/
theorem balance_iff_einstein {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible) :
    (∀ x, RegistrationBalance (L x) (C x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d = couplingConstant F.ħ (σ * Real.log 2) • F.T x := by
  have key := clausius_iff_einstein hd (fieldWithEta F (σ * Real.log 2) (densityEta_pos hσ))
  refine Iff.trans ?_ key
  refine forall_congr' fun x => ?_
  rw [balance_iff_clausius (L x) (C x) (hR x), hCσ x]
  rfl

/-- **THEOREM** (the same in Newton's units). The coupling is `8π G_N` with
`G_N = newtonG ħ (σ ln 2) = 1 / (4 ħ σ ln 2)` (`newtonG_density`). -/
theorem balance_iff_einstein_standard {M : Type*} (hd : 3 ≤ d) (F : SpacetimeHorizonField M d)
    (L : ∀ x, LostRegistrars (F.horizon x) ι) (C : ∀ x, CrossSection (F.horizon x)) {σ : ℝ}
    (hσ : 0 < σ) (hCσ : ∀ x, (C x).σ = σ) (hR : ∀ x, (L x).Reversible) :
    (∀ x, RegistrationBalance (L x) (C x)) ↔
      ∃ Λ : ℝ, ∀ x : M,
        F.R x - ((1 / 2 : ℝ) * minkowskiTrace (F.R x)) • minkowskiMatrix d +
          Λ • minkowskiMatrix d =
            (8 * Real.pi * (1 / (4 * F.ħ * σ * Real.log 2))) • F.T x := by
  rw [← newtonG_density, ← couplingConstant_eq_eight_pi_newtonG]
  exact balance_iff_einstein hd F L C hσ hCσ hR

/-! ### The balance is not a consequence of the matter side -/

/-- The same local horizon with curvature `R'` and its Raychaudhuri area change. Matter, flux,
temperature and the pencil weight are unchanged. -/
def geometryWithRicci (H : HorizonGeometry d) (R' : Matrix (Fin d) (Fin d) ℝ)
    (hR' : R'.IsSymm) : HorizonGeometry d where
  __ := H
  R := R'
  R_symm := hR'
  deltaA k := H.c * (k ⬝ᵥ (R' *ᵥ k))
  raychaudhuri_area _ _ := rfl

/-- A matter count carried to another geometry with the same temperature and flux. -/
def LostRegistrars.transport (L : LostRegistrars H ι) (H' : HorizonGeometry d)
    (hTU : H'.TU = H.TU) (hQ : ∀ k, H'.deltaQ k = H.deltaQ k) : LostRegistrars H' ι where
  family := L.family
  start := L.start
  stop := L.stop
  start_le := L.start_le
  kB_eq := L.kB_eq
  T_eq k i hi := by rw [hTU]; exact L.T_eq k i hi
  flux_is_lost_heat k hk := by rw [hQ]; exact L.flux_is_lost_heat k hk

theorem LostRegistrars.transport_bits (L : LostRegistrars H ι) (H' : HorizonGeometry d)
    (hTU : H'.TU = H.TU) (hQ : ∀ k, H'.deltaQ k = H.deltaQ k) :
    (L.transport H' hTU hQ).bits = L.bits := rfl

theorem LostRegistrars.transport_reversible (L : LostRegistrars H ι) (H' : HorizonGeometry d)
    (hTU : H'.TU = H.TU) (hQ : ∀ k, H'.deltaQ k = H.deltaQ k) (hR : L.Reversible) :
    (L.transport H' hTU hQ).Reversible := hR

/-- **THEOREM** (the balance is not a consequence of the matter side). Suppose the balance holds
for `L` and `C` and some null pencil loses a nonzero number of bits. The geometry with the same
matter, flux and temperature and doubled curvature `2 R` carries the same matter count (with every
hypothesis of `LostRegistrars`, and reversible if `L` is), and no cross-section count on it with
the same density balances it. -/
theorem balance_not_from_matter (L : LostRegistrars H ι) (C : CrossSection H)
    (hB : RegistrationBalance L C) {k : Fin d → ℝ} (hk : IsNull k) (hbits : L.bits k ≠ 0)
    (C' : CrossSection (geometryWithRicci H ((2 : ℝ) • H.R) (H.R_symm.smul 2))) (hσ : C'.σ = C.σ) :
    ¬ RegistrationBalance (L.transport (geometryWithRicci H ((2 : ℝ) • H.R) (H.R_symm.smul 2))
      rfl fun _ => rfl) C' := by
  intro hB'
  have h1 := hB k hk
  have h2 := hB' k hk
  rw [C.gained_eq hk] at h1
  rw [C'.gained_eq hk, hσ] at h2
  change L.bits k = C.σ * (H.c * (k ⬝ᵥ (((2 : ℝ) • H.R) *ᵥ k))) at h2
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h2
  rw [H.raychaudhuri_area k hk] at h1
  apply hbits
  linarith

/-! ## (d) Where the area shrinks -/

/-- **THEOREM**. Where `δA < 0` on a null generator, the two counts cannot balance: the matter count
is a `TickCount` increment, never negative, and the geometry count is negative. -/
theorem balance_fails_of_shrinking (L : LostRegistrars H ι) (C : CrossSection H) {k : Fin d → ℝ}
    (hk : IsNull k) (hA : H.deltaA k < 0) : ¬ RegistrationBalance L C := fun hB => by
  have h1 := L.bits_nonneg k
  have h2 := C.gained_neg_of_shrinking hk hA
  rw [hB k hk] at h1
  linarith

/-- **THEOREM** (the balance implies the null convergence condition). Under the balance,
`k·R k ≥ 0` on every null generator. (The null energy condition `k·T k ≥ 0` already follows from the
flux identification alone, `LostRegistrars.nullEnergy`.) -/
theorem balance_nullConvergence (L : LostRegistrars H ι) (C : CrossSection H)
    (hB : RegistrationBalance L C) (k : Fin d → ℝ) (hk : IsNull k) : 0 ≤ k ⬝ᵥ (H.R *ᵥ k) := by
  have h1 := L.bits_nonneg k
  rw [hB k hk, C.gained_eq hk, H.raychaudhuri_area k hk] at h1
  by_contra hn
  push Not at hn
  have := mul_neg_of_pos_of_neg (mul_pos C.σ_pos H.c_pos) hn
  nlinarith [this]

end Balance

/-! ## (e) The flux identification and the boost weight -/

namespace EmitterFamily

variable {ι : Type*} (F : EmitterFamily ι)

/-- **THEOREM** (lost heat is boost-weighted). Reversible emitters at `T`, `k_B = 1`, under the
hypotheses of `pencilBits_linear`: the heat exported over `[p, q]` for lost registrations is
`∑ T ln 2 · r (q − s i) / τ₀`. Each emitter's share is weighted by `q − s i`, its label distance to
the end of the pencil: Jacobson's boost weight `−λ` with `λ = s − q`. -/
theorem lostHeat_linear {T ħ : ℝ} (hT : 0 < T) (hħ : 0 < ħ)
    (hk : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hTi : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = T)
    (hRev : ∀ i ∈ F.emitters, (F.emitter i).ledger.Reversible) {p q : ℝ} (hpq : p ≤ q)
    (hstart : ∀ i ∈ F.emitters, F.clock i p ≤ (F.emitter i).cross)
    (hend : ∀ i ∈ F.emitters, (F.emitter i).cross ≤ F.clock i q) {τ₀ r : ℝ}
    (htick : ∀ i ∈ F.emitters, (F.emitter i).ledger.thermalTick = τ₀) (s : ι → ℝ)
    (hlin : ∀ i ∈ F.emitters, F.clock i q - (F.emitter i).cross = r * (q - s i)) :
    F.lostHeat q - F.lostHeat p = ∑ i ∈ F.emitters, T * Real.log 2 * lostTicksAt r τ₀ q (s i) := by
  rw [F.lostHeat_eq hT hħ hk hTi hRev hpq, F.pencilBits_linear hpq hstart hend htick s hlin,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end EmitterFamily

/-- Jacobson's boost-weighted energy of the emitters `S` crossing at labels `s i` with energies
`E i`, on a pencil ending at `q`, for boost parameter `κ`: `∑ κ E i (q − s i)`. -/
noncomputable def boostFlux {ι : Type*} (S : Finset ι) (κ : ℝ) (E s : ι → ℝ) (q : ℝ) : ℝ :=
  ∑ i ∈ S, κ * E i * (q - s i)

/-- The per-emitter identity: `κ E = T ln 2 · r / τ₀`, boost energy times `κ` equals the Landauer
cost per tick times ticks per unit label. A **NAMED HYPOTHESIS** wherever it is assumed. -/
def EnergyIsTickCost {ι : Type*} (S : Finset ι) (κ T r τ₀ : ℝ) (E : ι → ℝ) : Prop :=
  ∀ i ∈ S, κ * E i = T * Real.log 2 * (r / τ₀)

/-- **THEOREM**. At the Unruh temperature `T = ħ κ / 2π` with the thermal tick `τ₀ = ħ / T`
(`k_B = 1`), `EnergyIsTickCost` for one emitter reads `E = (ln 2 / 2π) T r`. -/
theorem energyIsTickCost_unruh {ħ κ T τ₀ r E : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ)
    (hT : T = ħ * κ / (2 * Real.pi)) (hτ₀ : τ₀ = ħ / T) :
    κ * E = T * Real.log 2 * (r / τ₀) ↔ E = Real.log 2 / (2 * Real.pi) * T * r := by
  have hpi := Real.pi_pos
  have hTpos : 0 < T := by rw [hT]; positivity
  subst hτ₀
  rw [hT]
  constructor
  · intro h
    apply mul_left_cancel₀ hκ.ne'
    rw [h]; field_simp
  · intro h
    rw [h]; field_simp

/-- **THEOREM**. Each emitter's lost heat equals its boost-weighted energy when `EnergyIsTickCost`
holds: summed, `lostHeat_linear` is `boostFlux`. -/
theorem lostTicks_eq_boost {ι : Type*} {S : Finset ι} {κ T r τ₀ : ℝ} {E : ι → ℝ}
    (hE : EnergyIsTickCost S κ T r τ₀ E) (s : ι → ℝ) (q : ℝ) :
    ∑ i ∈ S, T * Real.log 2 * lostTicksAt r τ₀ q (s i) = boostFlux S κ E s q := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hE i hi, lostTicksAt]
  ring

/-- **THEOREM** (the converse, one energy). If every crossing emitter has the same energy `E`, the
total weight `∑ (q − s i)` is nonzero and the lost heat equals the boost-weighted energy, then
`κ E = T ln 2 · r / τ₀`. -/
theorem energy_of_boostFlux {ι : Type*} {S : Finset ι} {κ T r τ₀ E q : ℝ} (s : ι → ℝ)
    (hw : ∑ i ∈ S, (q - s i) ≠ 0)
    (h : ∑ i ∈ S, T * Real.log 2 * lostTicksAt r τ₀ q (s i) = boostFlux S κ (fun _ => E) s q) :
    κ * E = T * Real.log 2 * (r / τ₀) := by
  unfold boostFlux lostTicksAt at h
  have e1 : ∑ i ∈ S, T * Real.log 2 * (r * (q - s i) / τ₀) =
      T * Real.log 2 * (r / τ₀) * ∑ i ∈ S, (q - s i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have e2 : ∑ i ∈ S, κ * E * (q - s i) = κ * E * ∑ i ∈ S, (q - s i) := by rw [Finset.mul_sum]
  rw [e1, e2] at h
  exact (mul_right_cancel₀ hw h).symm

/-- `δQ` along `k` is the boost-weighted energy of the emitters `S` crossing at labels `s i` with
energies `E i` on a pencil ending at `q`. A **NAMED HYPOTHESIS** wherever it is assumed: it says the
matter crossing the pencil is these emitters. -/
def FluxIsBoostEnergy (H : HorizonGeometry d) (k : Fin d → ℝ) {ι : Type*} (S : Finset ι)
    (E s : ι → ℝ) (q : ℝ) : Prop :=
  H.deltaQ k = boostFlux S H.κ E s q

/-- **THEOREM** (the flux identification, reduced). For a pencil of a local horizon: if the
emitters are reversible at `T_U` with `k_B = 1`, start at the bifurcation, are all across by the
end, tick at `τ₀` with clocks reading `r` per unit label from their crossing labels `s i`, and
satisfy the two **NAMED HYPOTHESES** `FluxIsBoostEnergy` (`hQ`: `δQ` is the boost-weighted energy
of the crossing emitters) and `EnergyIsTickCost` (`hE`), then `δQ` is the heat they export for
their lost registrations: the field `flux_is_lost_heat` of `LostRegistrars` for this pencil. -/
theorem flux_is_lost_heat_of_boost (H : HorizonGeometry d) {ι : Type*} (F : EmitterFamily ι)
    (k : Fin d → ℝ) (hkB : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hT : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = H.TU)
    (hRev : ∀ i ∈ F.emitters, (F.emitter i).ledger.Reversible) {p q : ℝ} (hpq : p ≤ q)
    (hstart : ∀ i ∈ F.emitters, F.clock i p ≤ (F.emitter i).cross)
    (hend : ∀ i ∈ F.emitters, (F.emitter i).cross ≤ F.clock i q) {τ₀ r : ℝ}
    (htick : ∀ i ∈ F.emitters, (F.emitter i).ledger.thermalTick = τ₀) (s : ι → ℝ)
    (hlin : ∀ i ∈ F.emitters, F.clock i q - (F.emitter i).cross = r * (q - s i)) (E : ι → ℝ)
    (hQ : FluxIsBoostEnergy H k F.emitters E s q)
    (hE : EnergyIsTickCost F.emitters H.κ H.TU r τ₀ E) :
    H.deltaQ k = F.lostHeat q - F.lostHeat p := by
  rw [F.lostHeat_linear (horizon_TU_pos H) H.ħ_pos hkB hT hRev hpq hstart hend htick s hlin,
    lostTicks_eq_boost hE]
  exact hQ

namespace ContinuumPencils

variable {H : HorizonGeometry d} (P : ContinuumPencils H)

/-- **THEOREM** (the flux identification in the continuum). On a null generator, the flux
`δQ = κ c (k·T k)` equals the reversible lost heat `T_U ln 2 · bits` of the continuum pencil
exactly when `κ (k·T k) = T_U ln 2 · n r / τ₀`. The weight `c` cancels: the identification is a
local statement, the same for every extent of the pencil. -/
theorem flux_iff {k : Fin d → ℝ} (hk : IsNull k) :
    H.deltaQ k = H.TU * (Real.log 2 * P.bits k) ↔
      H.κ * (k ⬝ᵥ (H.T *ᵥ k)) = H.TU * Real.log 2 * (P.n k * P.r k / P.τ₀) := by
  rw [H.heat_flux k hk, P.bits_eq_weight]
  have hc := H.c_pos.ne'
  constructor
  · intro h; apply mul_right_cancel₀ hc; linarith
  · intro h
    have : H.κ * H.c * (k ⬝ᵥ (H.T *ᵥ k)) = H.κ * (k ⬝ᵥ (H.T *ᵥ k)) * H.c := by ring
    rw [this, h]; ring

end ContinuumPencils

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.HorizonPencil.wedge_integral
#print axioms Unification.RegistrationCore.HorizonPencil.continuumBits_eq
#print axioms Unification.RegistrationCore.HorizonPencil.continuumBits_smul
#print axioms Unification.RegistrationCore.HorizonPencil.continuumBits_smul_rates
#print axioms Unification.RegistrationCore.HorizonPencil.pencilWeight_eq
#print axioms Unification.RegistrationCore.HorizonPencil.continuumBits_eq_weight
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.pencilBits_linear
#print axioms Unification.RegistrationCore.HorizonPencil.sum_range_add_half
#print axioms Unification.RegistrationCore.HorizonPencil.sum_evenly_spaced
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.pencilBits_evenly_spaced
#print axioms Unification.RegistrationCore.HorizonPencil.evenly_spaced_eq_continuum
#print axioms Unification.RegistrationCore.HorizonPencil.square_crossings_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.evenly_spaced_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumPencils.bits_eq_weight
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumPencils.area_law_iff
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumPencils.bits_smul
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumPencils.area_law_smul
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumPencils.exists_area_law
#print axioms Unification.RegistrationCore.HorizonPencil.CrossSection.gained_eq
#print axioms Unification.RegistrationCore.HorizonPencil.CrossSection.gained_neg_of_shrinking
#print axioms Unification.RegistrationCore.HorizonPencil.CrossSection.lattice_gained
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_area_law
#print axioms Unification.RegistrationCore.HorizonPencil.densityEta_pos
#print axioms Unification.RegistrationCore.HorizonPencil.clausius_of_balance
#print axioms Unification.RegistrationCore.HorizonPencil.balance_of_clausius
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_clausius
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_einstein_pointwise
#print axioms Unification.RegistrationCore.HorizonPencil.einstein_unique_of_balance
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_null_einstein
#print axioms Unification.RegistrationCore.HorizonPencil.balance_density_unique
#print axioms Unification.RegistrationCore.HorizonPencil.newtonG_density
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_einstein
#print axioms Unification.RegistrationCore.HorizonPencil.balance_iff_einstein_standard
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.transport_bits
#print axioms Unification.RegistrationCore.HorizonPencil.LostRegistrars.transport_reversible
#print axioms Unification.RegistrationCore.HorizonPencil.balance_not_from_matter
#print axioms Unification.RegistrationCore.HorizonPencil.balance_fails_of_shrinking
#print axioms Unification.RegistrationCore.HorizonPencil.balance_nullConvergence
#print axioms Unification.RegistrationCore.HorizonPencil.EmitterFamily.lostHeat_linear
#print axioms Unification.RegistrationCore.HorizonPencil.energyIsTickCost_unruh
#print axioms Unification.RegistrationCore.HorizonPencil.lostTicks_eq_boost
#print axioms Unification.RegistrationCore.HorizonPencil.energy_of_boostFlux
#print axioms Unification.RegistrationCore.HorizonPencil.flux_is_lost_heat_of_boost
#print axioms Unification.RegistrationCore.HorizonPencil.ContinuumPencils.flux_iff
