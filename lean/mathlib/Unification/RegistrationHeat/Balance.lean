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
  on the whole cone, nonzero wherever `δA ≠ 0`. Contrast `integer_crossings_vanish`.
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

#print axioms wedge_integral
end Unification.RegistrationCore.HorizonPencil
