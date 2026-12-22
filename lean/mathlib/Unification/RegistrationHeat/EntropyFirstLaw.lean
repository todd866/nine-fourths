import Unification.RegistrationHeat.ModularFlow
import Unification.RegistrationHeat.TickAction

/-!
# The exact first law of a record's entropy, and saturation to first order

Section T of `docs/archive/REGISTRATION_HEAT_LOG.md`, continued. Rung: a finite cut, density
matrices on `ℂ^ι`.

**§1. The exact first law** (`first_law`). For density matrices `σ, ρ`, with `K = −ln ρ` the record's
modular Hamiltonian (`ModularFlow.modHam`) and `⟨K⟩_σ = Re tr(σ K)` (`modEnergy ρ σ`),

  `S(σ) − S(ρ) = (⟨K⟩_σ − ⟨K⟩_ρ) − D(σ ‖ ρ)`,

an identity (no faithfulness needed). With `ρ` faithful, Klein's inequality
(`MeasurementAsErasure.quantumRelEnt_nonneg_and_eq_zero_iff`) gives

* `entropy_gain_le`: entropy gained `≤` modular energy gained;
* `entropy_gain_eq_iff`: equality exactly when `σ = ρ`. Every nonzero change of state falls short,
  and the shortfall is exactly the relative entropy.

**§2. The shortfall is second order.** `relEnt_le_chiSq`: `D(σ ‖ ρ) ≤ χ²(σ, ρ) =
Re tr((σ − ρ) ρ^{−1} (σ − ρ))` (from `ln x ≤ x − 1` in the two eigenbases). Along a line
`σ = ρ + ε δ` (`relEnt_le_line`): `0 ≤ D(σ ‖ ρ) ≤ ε² · Re tr(δ ρ^{−1} δ)`, and
`chiDir_le`: `Re tr(δ ρ^{−1} δ) ≤ ‖δ‖²_HS / p_min`, an explicit constant from the least eigenvalue.
`relEnt_div_tendsto`: `D(ρ_ε ‖ ρ)/ε → 0`.

**§3. In bits, with `ModularIsBoost`** (`bits_first_law`): the entropy a record gains, in bits, is
`(2π / ln 2) · δ⟨B⟩/ħ − D(σ ‖ ρ)/ln 2`, `B` the boost charge. Section N's budget bound
(`TickAction.bits_le_boostCharge`) is this with the deficit dropped; here the deficit is identified.

**§4. The horizon ledger** (`ModularLedger`, NAMED HYPOTHESES `ticks_are_entropy`,
`charge_is_boost`). If each crossing emitter's lost ticks are the bits the horizon record's state
gains from its crossing, and its boost charge `E (q − s)` is the change of the record's `⟨B⟩`, then:

* `lostHeat_eq_boost_sub` (exact, per emitter): `T_U ln 2 · lost ticks = κ E (q − s) − T_U D(σ_i ‖ ρ)`;
* `energyIsTickCost_iff_unchanged`: `EnergyIsTickCost` holds exactly when no crossing changes the
  record's state: as an exact equality it fails for every perturbation;
* `flux_eq_lostHeat_add`: with `FluxIsBoostEnergy`, `δQ = lost heat + T_U Σ_i D(σ_i ‖ ρ)`: the pencil's
  `flux_is_lost_heat` holds up to `T_U Σ D`, which is `≥ 0` and second order in the change of state
  (`deficit_le_line`).

**§5. A registration in another basis** (`pinch_modEnergy_eq`): the pinching does not change the
pinched state's modular energy, `⟨K_{Pρ}⟩_ρ = ⟨K_{Pρ}⟩_{Pρ}`, so by the first law the whole entropy a
registration produces is relative entropy, `S(Pρ) − S(ρ) = D(ρ ‖ Pρ)` (the library's
`vonNeumann_pinch_sub_eq_relEnt`).

COMPARISON (no proof uses it): §1 is the standard identity behind the "first law of entanglement"
(`δS = δ⟨K⟩` to first order; Blanco–Casini–Hung–Myers 2013) and behind Casini's Bekenstein bound
(2008, `S − S₀ ≤ ⟨K⟩ − ⟨K⟩₀` from positivity of relative entropy); Jacobson (2015) uses it for
entanglement equilibrium. Here it is formalised for finite cuts; these are formalisations of known
arguments.
-/

namespace Unification.RegistrationCore.EntropyFirstLaw

open MeasurementAsErasure Matrix Filter Unification.RegistrationCore.ModularFlow
open scoped ComplexOrder Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## §1. The exact first law -/

/-- The modular energy `⟨K_ρ⟩_σ = Re tr(σ K_ρ)` of `σ`, measured by `ρ`'s generator. -/
def modEnergy (ρ σ : DensityMatrix ι) : ℝ := ((σ.mat * modHam ρ).trace).re

/-- **THEOREM**. `S(ρ) = ⟨K_ρ⟩_ρ`. -/
theorem entropy_eq_modEnergy (ρ : DensityMatrix ι) : vonNeumannEntropy ρ = modEnergy ρ ρ := by
  rw [vonNeumannEntropy_eq_neg_trace_log, modEnergy, modHam, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re]

/-- **THEOREM**. `D(σ ‖ ρ) = ⟨K_ρ⟩_σ − S(σ)`. -/
theorem relEnt_eq (ρ σ : DensityMatrix ι) :
    quantumRelEnt σ ρ = modEnergy ρ σ - vonNeumannEntropy σ := by
  rw [quantumRelEnt, vonNeumannEntropy_eq_neg_trace_log, modEnergy, modHam, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  ring

/-- **THEOREM** (the exact first law). `S(σ) − S(ρ) = (⟨K⟩_σ − ⟨K⟩_ρ) − D(σ ‖ ρ)`. -/
theorem first_law (ρ σ : DensityMatrix ι) :
    vonNeumannEntropy σ - vonNeumannEntropy ρ =
      (modEnergy ρ σ - modEnergy ρ ρ) - quantumRelEnt σ ρ := by
  rw [relEnt_eq, entropy_eq_modEnergy ρ]; ring

theorem ker_of_faithful {ρ : DensityMatrix ι} (hf : Faithful ρ) (σ : DensityMatrix ι) :
    ∀ v : ι → ℂ, ρ.mat *ᵥ v = 0 → σ.mat *ᵥ v = 0 := by
  intro v hv
  by_contra hne
  have hv0 : v ≠ 0 := by rintro rfl; exact hne (Matrix.mulVec_zero _)
  have := hf.dotProduct_mulVec_pos hv0
  rw [hv, dotProduct_zero] at this
  exact lt_irrefl _ this

theorem relEnt_nonneg {ρ : DensityMatrix ι} (hf : Faithful ρ) (σ : DensityMatrix ι) :
    0 ≤ quantumRelEnt σ ρ :=
  (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful hf σ)).1

/-- **THEOREM** (the budget, with the deficit identified). Entropy gained `≤` modular energy gained. -/
theorem entropy_gain_le {ρ : DensityMatrix ι} (hf : Faithful ρ) (σ : DensityMatrix ι) :
    vonNeumannEntropy σ - vonNeumannEntropy ρ ≤ modEnergy ρ σ - modEnergy ρ ρ := by
  rw [first_law]; linarith [relEnt_nonneg hf σ]

/-- **THEOREM** (saturation only without change). Equality exactly when `σ = ρ`. -/
theorem entropy_gain_eq_iff {ρ : DensityMatrix ι} (hf : Faithful ρ) (σ : DensityMatrix ι) :
    vonNeumannEntropy σ - vonNeumannEntropy ρ = modEnergy ρ σ - modEnergy ρ ρ ↔ σ = ρ := by
  rw [first_law, ← (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful hf σ)).2]
  constructor <;> intro h <;> linarith

/-! ## §2. The deficit is second order -/

/-- The trace pairing of two spectral functions, in the two eigenbases. -/
theorem re_trace_spec_mul_spec (σ ρ : DensityMatrix ι) (a b : ℝ → ℝ) :
    ((spec σ (fun x => ((a x : ℝ) : ℂ)) * spec ρ (fun x => ((b x : ℝ) : ℂ))).trace).re =
      ∑ i, ∑ j, ‖ovl σ ρ i j‖ ^ 2 * (a (ew σ i) * b (ew ρ j)) := by
  set U := eb σ
  set V := eb ρ
  set C : Matrix ι ι ℂ := ovl σ ρ
  have hC : C = star U * V := rfl
  have hCstar : star C = star V * U := by
    simp [hC, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
  have htr : (spec σ (fun x => ((a x : ℝ) : ℂ)) * spec ρ (fun x => ((b x : ℝ) : ℂ))).trace =
      (diagonal (fun i => ((a (ew σ i) : ℝ) : ℂ)) * C *
        diagonal (fun j => ((b (ew ρ j) : ℝ) : ℂ)) * star C).trace := by
    unfold spec
    rw [hCstar, hC]
    rw [show U * diagonal (fun i => ((a (ew σ i) : ℝ) : ℂ)) * star U *
        (V * diagonal (fun j => ((b (ew ρ j) : ℝ) : ℂ)) * star V) =
        U * (diagonal (fun i => ((a (ew σ i) : ℝ) : ℂ)) * (star U * V) *
        diagonal (fun j => ((b (ew ρ j) : ℝ) : ℂ)) * star V) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply]
  have hnorm : C i j * star (C i j) = ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hterm : ((a (ew σ i) : ℝ) : ℂ) * C i j * ((b (ew ρ j) : ℝ) : ℂ) * star (C i j) =
      ((‖C i j‖ ^ 2 * (a (ew σ i) * b (ew ρ j)) : ℝ) : ℂ) := by
    calc ((a (ew σ i) : ℝ) : ℂ) * C i j * ((b (ew ρ j) : ℝ) : ℂ) * star (C i j)
        = ((a (ew σ i) : ℝ) : ℂ) * ((b (ew ρ j) : ℝ) : ℂ) * (C i j * star (C i j)) := by ring
      _ = _ := by rw [hnorm]; push_cast; ring
  rw [hterm, Complex.ofReal_re]

/-- `χ²(σ, ρ) = Re tr((σ − ρ) ρ^{−1} (σ − ρ))`. -/
def chiSq (σ ρ : DensityMatrix ι) : ℝ :=
  (((σ.mat - ρ.mat) * modPow ρ (-1) * (σ.mat - ρ.mat)).trace).re

/-- `ρ^{−1}` as a real spectral function. -/
theorem modPow_neg_one_eq {ρ : DensityMatrix ι} (hf : Faithful ρ) :
    modPow ρ (-1) = spec ρ (fun x => ((x⁻¹ : ℝ) : ℂ)) := by
  unfold modPow
  refine spec_congr ρ fun i => ?_
  rw [show (-1 : ℂ) * ((Real.log (ew ρ i) : ℝ) : ℂ) = ((-Real.log (ew ρ i) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log (hf.ew_pos i)]

theorem chiSq_eq {ρ : DensityMatrix ι} (hf : Faithful ρ) (σ : DensityMatrix ι) :
    chiSq σ ρ = ((σ.mat * σ.mat * modPow ρ (-1)).trace).re - 1 := by
  set R := modPow ρ (-1)
  have hRρ : R * ρ.mat = 1 := modPow_neg_one_mul hf
  have hρR : ρ.mat * R = 1 := mul_modPow_neg_one hf
  have hexp : (σ.mat - ρ.mat) * R * (σ.mat - ρ.mat) =
      σ.mat * R * σ.mat - σ.mat * (R * ρ.mat) - (ρ.mat * R) * σ.mat + (ρ.mat * R) * ρ.mat := by
    noncomm_ring
  unfold chiSq
  rw [hexp, hRρ, hρR, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_sub, σ.trace_eq_one, ρ.trace_eq_one,
    show (σ.mat * R * σ.mat).trace = (σ.mat * σ.mat * R).trace by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; ring

/-- The `χ²` in the two eigenbases. -/
theorem chiSq_eq_sum {ρ : DensityMatrix ι} (hf : Faithful ρ) (σ : DensityMatrix ι) :
    chiSq σ ρ = ∑ i, ∑ j, ‖ovl σ ρ i j‖ ^ 2 * (ew σ i ^ 2 * (ew ρ j)⁻¹) - 1 := by
  rw [chiSq_eq hf, modPow_neg_one_eq hf, mat_eq_spec σ, spec_mul]
  rw [show (fun x : ℝ => (x : ℂ) * (x : ℂ)) = (fun x : ℝ => ((x ^ 2 : ℝ) : ℂ)) by
    funext x; push_cast; ring, re_trace_spec_mul_spec]

theorem log_gap_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * Real.log p - p * Real.log q ≤ p ^ 2 * q⁻¹ - p := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  · have hpq : 0 < p / q := div_pos hp' hq
    have h := Real.log_le_sub_one_of_pos hpq
    rw [Real.log_div hp'.ne' hq.ne'] at h
    have := mul_le_mul_of_nonneg_left h hp
    calc p * Real.log p - p * Real.log q = p * (Real.log p - Real.log q) := by ring
      _ ≤ p * (p / q - 1) := this
      _ = p ^ 2 * q⁻¹ - p := by rw [div_eq_mul_inv]; ring

/-- **THEOREM** (the deficit is bounded by `χ²`). `D(σ ‖ ρ) ≤ χ²(σ, ρ)` for faithful `ρ`. -/
theorem relEnt_le_chiSq {ρ : DensityMatrix ι} (hf : Faithful ρ) (σ : DensityMatrix ι) :
    quantumRelEnt σ ρ ≤ chiSq σ ρ := by
  rw [quantumRelEnt_eq_sum, chiSq_eq_sum hf]
  have hone : (1 : ℝ) = ∑ i, ∑ j, ‖ovl σ ρ i j‖ ^ 2 * ew σ i := by
    rw [← σ.sum_eigenvalues_eq_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ovl_row, one_mul]
  rw [hone, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have key := mul_le_mul_of_nonneg_left (log_gap_le (eig_nonneg σ i) (hf.ew_pos j))
    (sq_nonneg ‖ovl σ ρ i j‖)
  calc _ = ‖ovl σ ρ i j‖ ^ 2 * (ew σ i * Real.log (ew σ i) - ew σ i * Real.log (ew ρ j)) := by ring
    _ ≤ _ := key
    _ = _ := by ring

/-- The direction constant `Re tr(δ ρ^{−1} δ)`. -/
def chiDir (ρ : DensityMatrix ι) (δ : Matrix ι ι ℂ) : ℝ := ((δ * modPow ρ (-1) * δ).trace).re

theorem chiSq_line {ρ σ : DensityMatrix ι} {δ : Matrix ι ι ℂ} {ε : ℝ}
    (h : σ.mat = ρ.mat + (ε : ℂ) • δ) : chiSq σ ρ = ε ^ 2 * chiDir ρ δ := by
  unfold chiSq chiDir
  rw [h, add_sub_cancel_left]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring

/-- **THEOREM** (quadratic bound along a line). If `σ = ρ + ε δ` with `ρ` faithful,
`0 ≤ D(σ ‖ ρ) ≤ ε² · Re tr(δ ρ^{−1} δ)`. -/
theorem relEnt_le_line {ρ σ : DensityMatrix ι} (hf : Faithful ρ) {δ : Matrix ι ι ℂ} {ε : ℝ}
    (h : σ.mat = ρ.mat + (ε : ℂ) • δ) :
    0 ≤ quantumRelEnt σ ρ ∧ quantumRelEnt σ ρ ≤ ε ^ 2 * chiDir ρ δ :=
  ⟨relEnt_nonneg hf σ, chiSq_line h ▸ relEnt_le_chiSq hf σ⟩

/-- **THEOREM** (an explicit constant). For Hermitian `δ` and `0 < m ≤` every eigenvalue of `ρ`,
`Re tr(δ ρ^{−1} δ) ≤ Re tr(δ δ) / m` (the squared Hilbert–Schmidt norm over the least eigenvalue). -/
theorem chiDir_le {ρ : DensityMatrix ι} (hf : Faithful ρ) {δ : Matrix ι ι ℂ} (hδ : δ.IsHermitian)
    {m : ℝ} (hm : 0 < m) (hmin : ∀ j, m ≤ ew ρ j) :
    chiDir ρ δ ≤ ((δ * δ).trace).re / m := by
  set U := eb ρ
  set X := star U * δ * U
  have hδX : δ = U * X * star U := by
    simp only [X, ← Matrix.mul_assoc]
    rw [eb_mul_star, Matrix.one_mul, Matrix.mul_assoc, eb_mul_star, Matrix.mul_one]
  have hXH : X.IsHermitian := by
    simpa [X, Matrix.star_eq_conjTranspose] using isHermitian_conjTranspose_mul_mul U hδ
  have hdiag : ∀ j, ((X * X) j j).re = ∑ i, ‖X j i‖ ^ 2 := by
    intro j
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij : X i j = star (X j i) := by
      conv_lhs => rw [← hXH]
      rfl
    rw [hij, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hnn : ∀ j, 0 ≤ ((X * X) j j).re := fun j => by
    rw [hdiag]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold chiDir
  rw [modPow_neg_one_eq hf, hδX]
  unfold spec
  rw [conj_mul_conj, conj_mul_conj, ModularFlow.trace_conj, conj_mul_conj, ModularFlow.trace_conj]
  rw [show (X * diagonal (fun i => (((ew ρ i)⁻¹ : ℝ) : ℂ)) * X).trace =
      (diagonal (fun i => (((ew ρ i)⁻¹ : ℝ) : ℂ)) * (X * X)).trace by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm]]
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum, Complex.re_ofReal_mul]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hf.ew_pos j) hm).mpr (hmin j)) (hnn j)

/-- **THEOREM** (first-order saturation). For a family `ρ_ε` that is `ρ + ε δ` near `ε = 0`,
`D(ρ_ε ‖ ρ)/ε → 0` as `ε → 0`. -/
theorem relEnt_div_tendsto {ρ : DensityMatrix ι} (hf : Faithful ρ) (δ : Matrix ι ι ℂ)
    (fam : ℝ → DensityMatrix ι) (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • δ) :
    Tendsto (fun ε => quantumRelEnt (fam ε) ρ / ε) (𝓝[≠] 0) (𝓝 0) := by
  have hc : Tendsto (fun ε : ℝ => chiDir ρ δ * |ε|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => chiDir ρ δ * |ε|) (𝓝 0) (𝓝 (chiDir ρ δ * |0|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rw [abs_zero, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [nhdsWithin_le_nhds hfam, self_mem_nhdsWithin] with ε hε hne
  obtain ⟨h0, h1⟩ := relEnt_le_line hf hε
  have hne' : ε ≠ 0 := hne
  have hpos : 0 < |ε| := abs_pos.mpr hne'
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h0, div_le_iff₀ hpos]
  calc quantumRelEnt (fam ε) ρ ≤ ε ^ 2 * chiDir ρ δ := h1
    _ = chiDir ρ δ * |ε| * |ε| := by rw [← sq_abs]; ring

/-! ## §3. In bits, with `ModularIsBoost` -/

/-- The boost charge `⟨B⟩_σ = Re tr(σ B)`. -/
def boostCharge {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) (σ : DensityMatrix ι) : ℝ :=
  ((σ.mat * M.boost).trace).re

/-- **THEOREM**. Under `ModularIsBoost` the modular energy gained is `2π/ħ` times the boost charge
gained (the scalar shift cancels because traces are `1`). -/
theorem modEnergy_change {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) (σ : DensityMatrix ι) :
    modEnergy ρ σ - modEnergy ρ ρ = 2 * Real.pi / M.ħ * (boostCharge M σ - boostCharge M ρ) := by
  have key : ∀ τ : DensityMatrix ι,
      modEnergy ρ τ = 2 * Real.pi / M.ħ * boostCharge M τ + M.shift := by
    intro τ
    rw [modEnergy, M.modHam_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, τ.trace_eq_one, smul_eq_mul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, mul_one, Complex.ofReal_re, boostCharge]
  rw [key, key]; ring

/-- **THEOREM** (the first law in bits). Under `ModularIsBoost`, the entropy the record gains, in
bits, is `(2π / ln 2) · δ⟨B⟩/ħ − D(σ ‖ ρ)/ln 2`. -/
theorem bits_first_law {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) (σ : DensityMatrix ι) :
    (vonNeumannEntropy σ - vonNeumannEntropy ρ) / Real.log 2 =
      2 * Real.pi / Real.log 2 * ((boostCharge M σ - boostCharge M ρ) / M.ħ) -
        quantumRelEnt σ ρ / Real.log 2 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hħ := M.ħ_pos.ne'
  rw [first_law, modEnergy_change]
  field_simp

/-- **THEOREM** (the saturated budget, to first order). Bits gained `≤ (2π / ln 2) δ⟨B⟩/ħ`, with
equality exactly when the state does not change. -/
theorem bits_le_boost {ρ : DensityMatrix ι} (hf : Faithful ρ) (M : ModularIsBoost ρ)
    (σ : DensityMatrix ι) :
    (vonNeumannEntropy σ - vonNeumannEntropy ρ) / Real.log 2 ≤
      2 * Real.pi / Real.log 2 * ((boostCharge M σ - boostCharge M ρ) / M.ħ) ∧
    ((vonNeumannEntropy σ - vonNeumannEntropy ρ) / Real.log 2 =
      2 * Real.pi / Real.log 2 * ((boostCharge M σ - boostCharge M ρ) / M.ħ) ↔ σ = ρ) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [bits_first_law M]
  have h0 := relEnt_nonneg hf σ
  refine ⟨by linarith [div_nonneg h0 hl.le], ?_⟩
  rw [← (quantumRelEnt_nonneg_and_eq_zero_iff (ker_of_faithful hf σ)).2]
  constructor
  · intro h
    have : quantumRelEnt σ ρ / Real.log 2 = 0 := by linarith
    exact (div_eq_zero_iff.mp this).resolve_right hl.ne'
  · intro h; rw [h, zero_div, sub_zero]

/-- **THEOREM** (N's floor form). Under `ModularIsBoost`, at `T = ħκ/2π` the ceiling
`(2π / ln 2) δ⟨B⟩/ħ` is the Landauer floor count `κ δ⟨B⟩ / (T ln 2)` of the boost energy
(`TickAction.unruh_floor_bits`), so bits gained `= κ δ⟨B⟩/(T ln 2) − D(σ ‖ ρ)/ln 2`. -/
theorem bits_first_law_floor {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) (σ : DensityMatrix ι)
    {T : ℝ} (hT : T = M.ħ * M.κ / (2 * Real.pi)) :
    (vonNeumannEntropy σ - vonNeumannEntropy ρ) / Real.log 2 =
      M.κ * (boostCharge M σ - boostCharge M ρ) / (T * Real.log 2) -
        quantumRelEnt σ ρ / Real.log 2 := by
  rw [bits_first_law M, TickAction.unruh_floor_bits M.ħ_pos M.κ_pos hT]

/-! ## §4. The horizon ledger -/

open Unification.RegistrationCore.HorizonPencil Unification.Jacobson

/-- The horizon record's state `ρ` (faithful, `ModularIsBoost`), and for each emitter `i` of `S`
crossing at label `s i` with energy `E i` on a pencil ending at `q`, the record's state `after i`
once it has crossed. Two **NAMED HYPOTHESES**:
* `ticks_are_entropy`: the emitter's lost ticks (`lostTicksAt r τ₀ q (s i)`) are the bits the
  record's state gains from its crossing;
* `charge_is_boost`: the boost charge it brings, `E i (q − s i)`, is the change of the record's
  `⟨B⟩`. -/
structure ModularLedger {ρ : DensityMatrix ι} (M : ModularIsBoost ρ) {J : Type*} (S : Finset J)
    (r τ₀ q : ℝ) (E s : J → ℝ) where
  after : J → DensityMatrix ι
  ticks_are_entropy : ∀ i ∈ S, lostTicksAt r τ₀ q (s i) =
    (vonNeumannEntropy (after i) - vonNeumannEntropy ρ) / Real.log 2
  charge_is_boost : ∀ i ∈ S, boostCharge M (after i) - boostCharge M ρ = E i * (q - s i)

namespace ModularLedger

variable {ρ : DensityMatrix ι} {M : ModularIsBoost ρ} {J : Type*} {S : Finset J} {r τ₀ q : ℝ}
  {E s : J → ℝ} (L : ModularLedger M S r τ₀ q E s)

/-- **THEOREM** (exact, per emitter). The lost ticks are the saturated count less the relative
entropy in bits: `lost = (2π / ln 2) E (q − s)/ħ − D(σ_i ‖ ρ)/ln 2`. -/
theorem lostTicks_eq {i : J} (hi : i ∈ S) :
    lostTicksAt r τ₀ q (s i) = 2 * Real.pi / Real.log 2 * (E i * (q - s i) / M.ħ) -
      quantumRelEnt (L.after i) ρ / Real.log 2 := by
  rw [L.ticks_are_entropy i hi, bits_first_law M, L.charge_is_boost i hi]

/-- **THEOREM** (exact). At `T = ħκ/2π`: `T ln 2 · lost ticks = κ E (q − s) − T · D(σ_i ‖ ρ)`. -/
theorem lostHeat_eq_boost_sub {T : ℝ} (hT : T = M.ħ * M.κ / (2 * Real.pi)) {i : J} (hi : i ∈ S) :
    T * Real.log 2 * lostTicksAt r τ₀ q (s i) =
      M.κ * E i * (q - s i) - T * quantumRelEnt (L.after i) ρ := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hħ := M.ħ_pos.ne'
  have hpi := Real.pi_pos.ne'
  rw [L.lostTicks_eq hi, hT]; field_simp

/-- **THEOREM**. Under the ledger, `EnergyIsTickCost` at `T = ħκ/2π` holds exactly when no crossing
changes the record's state. -/
theorem energyIsTickCost_iff_unchanged (hf : Faithful ρ) {T : ℝ}
    (hT : T = M.ħ * M.κ / (2 * Real.pi)) (hw : ∀ i ∈ S, q - s i ≠ 0) :
    EnergyIsTickCost S M.κ T r τ₀ E ↔ ∀ i ∈ S, L.after i = ρ := by
  rw [TickAction.energyIsTickCost_iff_bits M.ħ_pos M.κ_pos hT E s hw]
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine forall₂_congr fun i hi => ?_
  rw [L.lostTicks_eq hi, ← (quantumRelEnt_nonneg_and_eq_zero_iff
    (ker_of_faithful hf (L.after i))).2]
  constructor
  · intro h
    have : quantumRelEnt (L.after i) ρ / Real.log 2 = 0 := by linarith
    exact (div_eq_zero_iff.mp this).resolve_right hl.ne'
  · intro h; rw [h, zero_div, sub_zero]

/-- **THEOREM** (the flux identification with its error). For a pencil of a local horizon with the
hypotheses of `flux_is_lost_heat_of_boost`, except that `EnergyIsTickCost` is replaced by the
modular ledger (`ModularIsBoost` with the horizon's `κ`, `ħ`): `δQ` is the lost heat plus
`T_U Σ_i D(σ_i ‖ ρ)`. -/
theorem flux_eq_lostHeat_add {d : ℕ} (H : HorizonGeometry d) (hκ : M.κ = H.κ) (hħ : M.ħ = H.ħ)
    (F : EmitterFamily J) (L : ModularLedger M F.emitters r τ₀ q E s)
    (k : Fin d → ℝ) (hkB : ∀ i ∈ F.emitters, (F.emitter i).ledger.kB = 1)
    (hT : ∀ i ∈ F.emitters, (F.emitter i).ledger.T = H.TU)
    (hRev : ∀ i ∈ F.emitters, (F.emitter i).ledger.Reversible) {p : ℝ} (hpq : p ≤ q)
    (hstart : ∀ i ∈ F.emitters, F.clock i p ≤ (F.emitter i).cross)
    (hend : ∀ i ∈ F.emitters, (F.emitter i).cross ≤ F.clock i q)
    (htick : ∀ i ∈ F.emitters, (F.emitter i).ledger.thermalTick = τ₀)
    (hlin : ∀ i ∈ F.emitters, F.clock i q - (F.emitter i).cross = r * (q - s i))
    (hQ : FluxIsBoostEnergy H k F.emitters E s q) :
    H.deltaQ k = F.lostHeat q - F.lostHeat p +
      H.TU * ∑ i ∈ F.emitters, quantumRelEnt (L.after i) ρ := by
  have hTU : H.TU = M.ħ * M.κ / (2 * Real.pi) := by rw [H.unruh_temp, hκ, hħ]
  rw [F.lostHeat_linear (horizon_TU_pos H) H.ħ_pos hkB hT hRev hpq hstart hend htick s hlin,
    hQ, boostFlux, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [L.lostHeat_eq_boost_sub hTU hi, hκ]; ring

/-- **THEOREM** (the error is second order). If each crossing moves the record's state along a line,
`σ_i = ρ + ε_i δ_i`, the error of `flux_eq_lostHeat_add` lies in `[0, T Σ ε_i² Re tr(δ_i ρ^{−1} δ_i)]`. -/
theorem deficit_le_line (hf : Faithful ρ) {T : ℝ} (hT0 : 0 ≤ T) (δ : J → Matrix ι ι ℂ) (ε : J → ℝ)
    (hline : ∀ i ∈ S, (L.after i).mat = ρ.mat + (ε i : ℂ) • δ i) :
    0 ≤ T * ∑ i ∈ S, quantumRelEnt (L.after i) ρ ∧
      T * ∑ i ∈ S, quantumRelEnt (L.after i) ρ ≤ T * ∑ i ∈ S, ε i ^ 2 * chiDir ρ (δ i) := by
  refine ⟨mul_nonneg hT0 (Finset.sum_nonneg fun i _ => relEnt_nonneg hf _), ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi => (relEnt_le_line hf (hline i hi)).2) hT0

end ModularLedger

/-! ## §5. A registration in another basis -/

/-- **THEOREM**. A pinching does not change the pinched state's modular energy:
`⟨K_{Pρ}⟩_ρ = ⟨K_{Pρ}⟩_{Pρ}`. With the first law, the whole entropy a registration produces is
relative entropy (`vonNeumann_pinch_sub_eq_relEnt`). -/
theorem pinch_modEnergy_eq {β : Type*} [Fintype β] [DecidableEq β] (blk : ι → β)
    (ρ : DensityMatrix ι) :
    modEnergy (pinchDensity blk ρ) ρ = modEnergy (pinchDensity blk ρ) (pinchDensity blk ρ) := by
  have h1 := first_law (pinchDensity blk ρ) ρ
  have h2 := vonNeumann_pinch_sub_eq_relEnt blk ρ
  linarith

end

end Unification.RegistrationCore.EntropyFirstLaw

#print axioms Unification.RegistrationCore.EntropyFirstLaw.entropy_eq_modEnergy
#print axioms Unification.RegistrationCore.EntropyFirstLaw.relEnt_eq
#print axioms Unification.RegistrationCore.EntropyFirstLaw.first_law
#print axioms Unification.RegistrationCore.EntropyFirstLaw.ker_of_faithful
#print axioms Unification.RegistrationCore.EntropyFirstLaw.relEnt_nonneg
#print axioms Unification.RegistrationCore.EntropyFirstLaw.entropy_gain_le
#print axioms Unification.RegistrationCore.EntropyFirstLaw.entropy_gain_eq_iff
#print axioms Unification.RegistrationCore.EntropyFirstLaw.re_trace_spec_mul_spec
#print axioms Unification.RegistrationCore.EntropyFirstLaw.modPow_neg_one_eq
#print axioms Unification.RegistrationCore.EntropyFirstLaw.chiSq_eq
#print axioms Unification.RegistrationCore.EntropyFirstLaw.chiSq_eq_sum
#print axioms Unification.RegistrationCore.EntropyFirstLaw.log_gap_le
#print axioms Unification.RegistrationCore.EntropyFirstLaw.relEnt_le_chiSq
#print axioms Unification.RegistrationCore.EntropyFirstLaw.chiSq_line
#print axioms Unification.RegistrationCore.EntropyFirstLaw.relEnt_le_line
#print axioms Unification.RegistrationCore.EntropyFirstLaw.chiDir_le
#print axioms Unification.RegistrationCore.EntropyFirstLaw.relEnt_div_tendsto
#print axioms Unification.RegistrationCore.EntropyFirstLaw.modEnergy_change
#print axioms Unification.RegistrationCore.EntropyFirstLaw.bits_first_law
#print axioms Unification.RegistrationCore.EntropyFirstLaw.bits_le_boost
#print axioms Unification.RegistrationCore.EntropyFirstLaw.bits_first_law_floor
#print axioms Unification.RegistrationCore.EntropyFirstLaw.ModularLedger.lostTicks_eq
#print axioms Unification.RegistrationCore.EntropyFirstLaw.ModularLedger.lostHeat_eq_boost_sub
#print axioms Unification.RegistrationCore.EntropyFirstLaw.ModularLedger.energyIsTickCost_iff_unchanged
#print axioms Unification.RegistrationCore.EntropyFirstLaw.ModularLedger.flux_eq_lostHeat_add
#print axioms Unification.RegistrationCore.EntropyFirstLaw.ModularLedger.deficit_le_line
#print axioms Unification.RegistrationCore.EntropyFirstLaw.pinch_modEnergy_eq
