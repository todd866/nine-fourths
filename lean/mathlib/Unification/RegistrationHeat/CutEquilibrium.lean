import Unification.RegistrationHeat.CutEntropy
import Unification.RegistrationHeat.EntropyFirstLaw
import Unification.EntanglementEquilibrium

/-!
# Gravity without registration: the exchange's cut entropy in entanglement equilibrium

Section Z of `docs/REGISTRATION_HEAT.md`, continued from `RegistrationHeat/CutEntropy.lean`.
Rung: finite cuts (density matrices on finite index types); the geometry at one point (matrices
on `Fin d`), as in `EntanglementEquilibrium`.

**§1. Matter and light: the first-order entropy is the modular energy, registered or not.**
`entropy_hasDerivAt` (THEOREM; formalisation of the first law of entanglement, Blanco–Casini–Hung–
Myers 2013): for a faithful state `ρ` and any family equal to `ρ + ε δ` near `ε = 0`, the entropy
`ε ↦ S(ρ_ε)` has derivative `Re tr(δ K_ρ)` at `0`, `K_ρ = −ln ρ`. Under `ModularIsBoost ρ`
(NAMED HYPOTHESIS, section T) the derivative is `(2π/ħ) Re tr(δ B)`, the boost-charge change
(`matter_hasDerivAt`). No hypothesis of either theorem mentions a record, a registration or an
absorber: an unread pattern changes `S` to first order by its modular energy.

**§2. Stationarity.** `stationary_iff`: the entropy is stationary along the family exactly when its
modular energy does not change at first order. `max_entropy_at_fixed_modEnergy`: a faithful state
has the greatest entropy among all states whose modular energy (measured by its own generator) is no
greater, and it is the only one with that entropy. So every state is in equilibrium against its own
flow; stationarity of a variation is then the statement that the variation keeps the modular energy
fixed, which the first law does not supply.

**§3. Rest frames whose boost grows, and two consequences.** `quad_coef_zero`,
`symm_eq_smul_of_probes_bounded`, `symm_eq_smul_of_restFrame_bounded` (THEOREM): a symmetric form
bounded on the rest frames is a multiple of the Minkowski metric. `lattice_const` and
`symm_eq_smul_of_restFrame_lattice` (THEOREM): a symmetric form whose value on every rest frame lies
in a lattice `c ℤ` is a multiple of the metric.

**§4. The ball** (`ExchangeBall`): a ball's link sector is an exchange with uniform links of
entanglement `E` and area per link `a` (`CutEntropy`), its matter sector a faithful state with a
perturbation per rest frame. `deltaS_area_eq` (THEOREM, from `CutEntropy.cut_entropy_uniform`):
`δS_area = (E/a) δA`, `δA = a · δ(links cut)`. `deltaS_matter_eq` (THEOREM, from §1):
`δS_matter = (2π/ħ) δ⟨B⟩`. NAMED HYPOTHESES: `ExactLinkDeficit` / `LinkDeficit` (Jacobson's
area-deficit formula for the link count, exactly / to within `τ`), `BallModularEnergy`
(Casini–Huerta–Myers: the ball's modular energy is the conformal-Killing energy), `Equilibrium`
(Jacobson's stationarity, `δS_area + δS_matter = 0` in every rest frame).

* `toBallVariation`, `einstein_without_registration`: with the exact deficit, a `BallVariation` and
  Einstein's equation with `G_N = a/(4ħE)` (through `entanglement_equilibrium_einstein`).
* `exact_link_deficit_forces_metric`: the exact deficit in every rest frame forces
  `G_ab + λ g_ab ∝ g_ab`, because link counts are integers and the deficit formula is continuous in
  the frame. With `Equilibrium`, `T_ab ∝ g_ab` (`exact_link_deficit_stress`): exact link counting
  leaves only vacuum energy.
* `einstein_within_links`: with the deficit to within `τ` (one link: `τ = a`), Einstein's
  equation holds **exactly**, with a cosmological term `Λ` within `τ / coef` of `λ + αX`.
-/

namespace Unification.RegistrationCore.CutEquilibrium

open MeasurementAsErasure Matrix Filter Topology
open Unification.RegistrationCore.ModularFlow
open Unification.RegistrationCore.EntropyFirstLaw
open Unification.EntanglementEquilibrium
open Unification.Jacobson (minkowskiMatrix minkowskiForm basisVec minkowskiMatrix_isSymm
  symm_quad_two symm_quad_three)

noncomputable section

/-! ## §1. The first-order entropy of a perturbed state -/

section FirstOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along `ρ + ε δ` the modular energy measured by `ρ` is affine in `ε`. -/
theorem modEnergy_line (ρ σ : DensityMatrix ι) (δ : Matrix ι ι ℂ) (ε : ℝ)
    (h : σ.mat = ρ.mat + (ε : ℂ) • δ) :
    modEnergy ρ σ = modEnergy ρ ρ + ε * ((δ * modHam ρ).trace).re := by
  rw [modEnergy, modEnergy, h, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]

/-- **THEOREM** (the first law of entanglement at first order; a formalisation of the known
result). For a faithful `ρ` and a family equal to `ρ + ε δ` near `ε = 0`, the entropy has derivative
`Re tr(δ K_ρ)` at `ε = 0`. -/
theorem entropy_hasDerivAt {ρ : DensityMatrix ι} (hf : Faithful ρ) (δ : Matrix ι ι ℂ)
    (fam : ℝ → DensityMatrix ι) (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • δ) :
    HasDerivAt (fun ε => vonNeumannEntropy (fam ε)) ((δ * modHam ρ).trace.re) 0 := by
  have h0 : fam 0 = ρ := DensityMatrix.ext (by simpa using hfam.self_of_nhds)
  rw [hasDerivAt_iff_tendsto_slope]
  have hD := relEnt_div_tendsto hf δ fam hfam
  have hlim : Tendsto (fun ε => (δ * modHam ρ).trace.re - quantumRelEnt (fam ε) ρ / ε)
      (𝓝[≠] 0) (𝓝 ((δ * modHam ρ).trace.re)) := by
    simpa using (tendsto_const_nhds (x := (δ * modHam ρ).trace.re)).sub hD
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hfam, self_mem_nhdsWithin] with ε hε hne
  have hne' : ε ≠ 0 := hne
  rw [slope_def_field, h0, sub_zero, first_law, modEnergy_line ρ (fam ε) δ ε hε]
  field_simp
  ring

/-- **THEOREM**. Along such a family the perturbation is traceless. -/
theorem trace_eq_zero_of_line {ρ : DensityMatrix ι} (δ : Matrix ι ι ℂ) (fam : ℝ → DensityMatrix ι)
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • δ) : δ.trace = 0 := by
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • δ ∧ ε ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds hfam).and self_mem_nhdsWithin
  obtain ⟨ε, hε, hne⟩ := hev.exists
  have hne' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
  have h := congrArg Matrix.trace hε
  rw [(fam ε).trace_eq_one, Matrix.trace_add, ρ.trace_eq_one, Matrix.trace_smul, smul_eq_mul] at h
  have : (ε : ℂ) * δ.trace = 0 := by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left hne'

/-- **THEOREM** (matter and light, to first order). Under `ModularIsBoost ρ` the entropy of a
family `ρ + ε δ` has derivative `(2π/ħ) Re tr(δ B)` at `0`: `2π/ħ` times the change of the boost
charge. The statement has no hypothesis about records, registration or absorption. -/
theorem matter_hasDerivAt {ρ : DensityMatrix ι} (hf : Faithful ρ) (M : ModularIsBoost ρ)
    (δ : Matrix ι ι ℂ) (fam : ℝ → DensityMatrix ι)
    (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • δ) :
    HasDerivAt (fun ε => vonNeumannEntropy (fam ε))
      (2 * Real.pi / M.ħ * ((δ * M.boost).trace.re)) 0 := by
  have h := entropy_hasDerivAt hf δ fam hfam
  have htr := trace_eq_zero_of_line δ fam hfam
  have hK : ((δ * modHam ρ).trace).re = 2 * Real.pi / M.ħ * ((δ * M.boost).trace.re) := by
    rw [M.modHam_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr, smul_zero, add_zero,
      smul_eq_mul, Complex.re_ofReal_mul]
  rw [← hK]
  exact h

/-! ## §2. Stationarity -/

/-- **THEOREM**. The entropy is stationary along the family exactly when its modular energy does
not change at first order. -/
theorem stationary_iff {ρ : DensityMatrix ι} (hf : Faithful ρ) (δ : Matrix ι ι ℂ)
    (fam : ℝ → DensityMatrix ι) (hfam : ∀ᶠ ε in 𝓝 (0 : ℝ), (fam ε).mat = ρ.mat + (ε : ℂ) • δ) :
    deriv (fun ε => vonNeumannEntropy (fam ε)) 0 = 0 ↔ (δ * modHam ρ).trace.re = 0 := by
  rw [(entropy_hasDerivAt hf δ fam hfam).deriv]

/-- **THEOREM** (every state is in equilibrium against its own flow). A faithful state has the
greatest entropy among all states whose modular energy, measured by its own generator, is no
greater; and it is the only state with that entropy among them. -/
theorem max_entropy_at_fixed_modEnergy {ρ : DensityMatrix ι} (hf : Faithful ρ)
    (σ : DensityMatrix ι) (hE : modEnergy ρ σ ≤ modEnergy ρ ρ) :
    vonNeumannEntropy σ ≤ vonNeumannEntropy ρ ∧
      (vonNeumannEntropy σ = vonNeumannEntropy ρ → σ = ρ) := by
  have hle := entropy_gain_le hf σ
  refine ⟨by linarith, fun hS => ?_⟩
  refine (entropy_gain_eq_iff hf σ).1 ?_
  have : modEnergy ρ σ - modEnergy ρ ρ = 0 := by linarith
  rw [this, hS, sub_self]

end FirstOrder

/-! ## §3. Rest frames whose boost grows -/

section Probes

/-- **THEOREM**. If `k² Q + R + T/k²` is bounded for all `k ≥ 1`, then `Q = 0`. -/
theorem quad_coef_zero (Q R T B : ℝ) (h : ∀ k : ℝ, 1 ≤ k → |k ^ 2 * Q + R + T / k ^ 2| ≤ B) :
    Q = 0 := by
  by_contra hQ
  have hQp : 0 < |Q| := abs_pos.mpr hQ
  set k : ℝ := max 1 ((B + |R| + |T| + 1) / |Q|) with hk
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkQ : B + |R| + |T| + 1 ≤ k * |Q| := by
    have := le_max_right 1 ((B + |R| + |T| + 1) / |Q|)
    rw [← hk, div_le_iff₀ hQp] at this
    exact this
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hk2pos : 0 < k ^ 2 := by positivity
  have hT : |T / k ^ 2| ≤ |T| := by
    rw [abs_div, abs_of_pos hk2pos]
    exact div_le_self (abs_nonneg _) (by nlinarith)
  have hb := h k hk1
  have htri : |k ^ 2 * Q| ≤ |k ^ 2 * Q + R + T / k ^ 2| + |R| + |T / k ^ 2| := by
    have e : k ^ 2 * Q = (k ^ 2 * Q + R + T / k ^ 2) - R - T / k ^ 2 := by ring
    calc |k ^ 2 * Q| = |(k ^ 2 * Q + R + T / k ^ 2) - R - T / k ^ 2| := by rw [← e]
      _ ≤ |(k ^ 2 * Q + R + T / k ^ 2) - R| + |T / k ^ 2| := abs_sub _ _
      _ ≤ |k ^ 2 * Q + R + T / k ^ 2| + |R| + |T / k ^ 2| := by
          linarith [abs_sub (k ^ 2 * Q + R + T / k ^ 2) R]
  have habs : |k ^ 2 * Q| = k ^ 2 * |Q| := by rw [abs_mul, abs_of_pos hk2pos]
  have hkk : k * |Q| ≤ k ^ 2 * |Q| := mul_le_mul_of_nonneg_right hk2 hQp.le
  linarith

variable {d : ℕ}

/-- The boost coefficients `a_k = (k² + 1)/(2k)`, `b_k = (k² − 1)/(2k)`, with `a_k² − b_k² = 1`. -/
def boostA (k : ℝ) : ℝ := (k ^ 2 + 1) / (2 * k)

def boostB (k : ℝ) : ℝ := (k ^ 2 - 1) / (2 * k)

theorem boostA_sq_sub (k : ℝ) (hk : k ≠ 0) : boostA k ^ 2 - boostB k ^ 2 = 1 := by
  unfold boostA boostB; field_simp; ring

theorem boostA_pos {k : ℝ} (hk : 0 < k) : 0 < boostA k := by unfold boostA; positivity

/-- The time direction `e₀`. -/
abbrev z0 (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

/-- **THEOREM**. `a e₀ + b eᵢ` with `a > 0`, `a² − b² = 1`, `i` spatial, is a rest frame. -/
theorem isRestFrame_two (hd : 2 ≤ d) (i : Fin d) (hi : i.val ≠ 0) (a b : ℝ) (ha : 0 < a)
    (hab : a ^ 2 - b ^ 2 = 1) : IsRestFrame (a • basisVec (z0 hd) + b • basisVec i) := by
  have hiz : i ≠ z0 hd := fun h => hi (congrArg Fin.val h)
  constructor
  · unfold IsUnitTimelike minkowskiForm
    rw [symm_quad_two (minkowskiMatrix_isSymm d) a b (z0 hd) i]
    have hzz : minkowskiMatrix d (z0 hd) (z0 hd) = -1 := by simp [minkowskiMatrix]
    have hii : minkowskiMatrix d i i = 1 := by simp [minkowskiMatrix, hi]
    have hzi : minkowskiMatrix d (z0 hd) i = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hiz.symm]
    rw [hzz, hii, hzi]
    linarith
  · rw [timeCoord, dite_eq_left (by omega : 0 < d)]
    have hval : ((a • basisVec (z0 hd) + b • basisVec i) (⟨0, by omega⟩ : Fin d)) = a := by
      simp [basisVec, hiz.symm]
    rw [hval]
    exact ha

/-- **THEOREM**. `a e₀ + b eᵢ + c eⱼ` with `a > 0`, `a² − b² − c² = 1`, `i ≠ j` spatial, is a rest
frame. -/
theorem isRestFrame_three (hd : 2 ≤ d) (i j : Fin d) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (hij : i ≠ j) (a b c : ℝ) (ha : 0 < a) (habc : a ^ 2 - b ^ 2 - c ^ 2 = 1) :
    IsRestFrame (a • basisVec (z0 hd) + b • basisVec i + c • basisVec j) := by
  have hiz : i ≠ z0 hd := fun h => hi (congrArg Fin.val h)
  have hjz : j ≠ z0 hd := fun h => hj (congrArg Fin.val h)
  constructor
  · unfold IsUnitTimelike minkowskiForm
    rw [symm_quad_three (minkowskiMatrix_isSymm d) a b c (z0 hd) i j]
    have hzz : minkowskiMatrix d (z0 hd) (z0 hd) = -1 := by simp [minkowskiMatrix]
    have hii : minkowskiMatrix d i i = 1 := by simp [minkowskiMatrix, hi]
    have hjj : minkowskiMatrix d j j = 1 := by simp [minkowskiMatrix, hj]
    have hzi : minkowskiMatrix d (z0 hd) i = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hiz.symm]
    have hzj : minkowskiMatrix d (z0 hd) j = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hjz.symm]
    have hij0 : minkowskiMatrix d i j = 0 := by
      simp [minkowskiMatrix, Matrix.diagonal_apply_ne _ hij]
    rw [hzz, hii, hjj, hzi, hzj, hij0]
    linarith
  · rw [timeCoord, dite_eq_left (by omega : 0 < d)]
    have hval : ((a • basisVec (z0 hd) + b • basisVec i + c • basisVec j)
        (⟨0, by omega⟩ : Fin d)) = a := by
      simp [basisVec, hiz.symm, hjz.symm]
    rw [hval]
    exact ha

/-- The boost probe along spatial `i`, sign `s`, at `k`. -/
def boostProbe (hd : 2 ≤ d) (i : Fin d) (s k : ℝ) : Fin d → ℝ :=
  boostA k • basisVec (z0 hd) + (s * boostB k) • basisVec i

/-- The tilted probe along `(3/5) eᵢ + (4/5) eⱼ` at `k`. -/
def tiltProbe (hd : 2 ≤ d) (i j : Fin d) (k : ℝ) : Fin d → ℝ :=
  boostA k • basisVec (z0 hd) + ((3 / 5) * boostB k) • basisVec i +
    ((4 / 5) * boostB k) • basisVec j

theorem boostProbe_rest (hd : 2 ≤ d) (i : Fin d) (hi : i.val ≠ 0) {s : ℝ} (hs : s ^ 2 = 1)
    {k : ℝ} (hk : 0 < k) : IsRestFrame (boostProbe hd i s k) :=
  isRestFrame_two hd i hi _ _ (boostA_pos hk) (by
    rw [mul_pow, hs, one_mul]; exact boostA_sq_sub k hk.ne')

theorem tiltProbe_rest (hd : 2 ≤ d) (i j : Fin d) (hi : i.val ≠ 0) (hj : j.val ≠ 0)
    (hij : i ≠ j) {k : ℝ} (hk : 0 < k) : IsRestFrame (tiltProbe hd i j k) :=
  isRestFrame_three hd i j hi hj hij _ _ _ (boostA_pos hk) (by
    have := boostA_sq_sub k hk.ne'; nlinarith)

theorem boostProbe_quad (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (i : Fin d)
    (s k : ℝ) (hk : k ≠ 0) :
    boostProbe hd i s k ⬝ᵥ (M *ᵥ boostProbe hd i s k) =
      k ^ 2 * (M (z0 hd) (z0 hd) / 4 + s * M (z0 hd) i / 2 + s ^ 2 * M i i / 4) +
        (M (z0 hd) (z0 hd) / 2 - s ^ 2 * M i i / 2) +
          (M (z0 hd) (z0 hd) / 4 - s * M (z0 hd) i / 2 + s ^ 2 * M i i / 4) / k ^ 2 := by
  rw [boostProbe, symm_quad_two hM, boostA, boostB]
  field_simp
  ring

theorem tiltProbe_quad (hd : 2 ≤ d) {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (i j : Fin d)
    (k : ℝ) (hk : k ≠ 0) (hzz : M (z0 hd) (z0 hd) = 0) (hzi : M (z0 hd) i = 0)
    (hzj : M (z0 hd) j = 0) (hii : M i i = 0) (hjj : M j j = 0) :
    tiltProbe hd i j k ⬝ᵥ (M *ᵥ tiltProbe hd i j k) =
      k ^ 2 * (6 / 25 * M i j) + (-(12 / 25) * M i j) + (6 / 25 * M i j) / k ^ 2 := by
  rw [tiltProbe, symm_quad_three hM, hzz, hzi, hzj, hii, hjj, boostB]
  field_simp
  ring

/-- **THEOREM**. A symmetric form whose values on the boost and tilted probes are bounded is a
multiple of the Minkowski metric: `M = −M₀₀ G`. -/
theorem symm_eq_smul_of_probes_bounded (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (B : ℝ)
    (hb : ∀ i : Fin d, i.val ≠ 0 → ∀ s : ℝ, s ^ 2 = 1 → ∀ k : ℝ, 1 ≤ k →
      |boostProbe hd i s k ⬝ᵥ (M *ᵥ boostProbe hd i s k)| ≤ B)
    (ht : ∀ i j : Fin d, i.val ≠ 0 → j.val ≠ 0 → i ≠ j → ∀ k : ℝ, 1 ≤ k →
      |tiltProbe hd i j k ⬝ᵥ (M *ᵥ tiltProbe hd i j k)| ≤ B) :
    M = (-M (z0 hd) (z0 hd)) • minkowskiMatrix d := by
  set c := M (z0 hd) (z0 hd)
  set P := M + c • minkowskiMatrix d with hP
  have hPs : P.IsSymm := by
    rw [hP, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, hM.eq,
      (minkowskiMatrix_isSymm d).eq]
  have hgzz : minkowskiMatrix d (z0 hd) (z0 hd) = -1 := by simp [minkowskiMatrix]
  have hPzz : P (z0 hd) (z0 hd) = 0 := by simp [hP, hgzz, c]
  -- on rest frames `uᵀ P u = uᵀ M u − c`
  have hPq : ∀ u, IsRestFrame u → u ⬝ᵥ (P *ᵥ u) = u ⬝ᵥ (M *ᵥ u) - c := by
    intro u hu
    rw [hP, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hG : u ⬝ᵥ (minkowskiMatrix d *ᵥ u) = -1 := hu.1
    rw [hG]; ring
  have hbound : ∀ u, IsRestFrame u → |u ⬝ᵥ (M *ᵥ u)| ≤ B →
      |u ⬝ᵥ (P *ᵥ u)| ≤ B + |c| := by
    intro u hu h
    rw [hPq u hu]
    calc |u ⬝ᵥ (M *ᵥ u) - c| ≤ |u ⬝ᵥ (M *ᵥ u)| + |c| := abs_sub _ _
      _ ≤ B + |c| := by linarith
  -- spatial axes
  have hdiag : ∀ i : Fin d, i.val ≠ 0 → P i i = 0 ∧ P (z0 hd) i = 0 := by
    intro i hi
    have hcoef : ∀ s : ℝ, s ^ 2 = 1 →
        P (z0 hd) (z0 hd) / 4 + s * P (z0 hd) i / 2 + s ^ 2 * P i i / 4 = 0 := by
      intro s hs
      refine quad_coef_zero _ (P (z0 hd) (z0 hd) / 2 - s ^ 2 * P i i / 2)
        (P (z0 hd) (z0 hd) / 4 - s * P (z0 hd) i / 2 + s ^ 2 * P i i / 4) (B + |c|) ?_
      intro k hk
      have hk0 : (0 : ℝ) < k := by linarith
      rw [← boostProbe_quad hd hPs i s k hk0.ne']
      exact hbound _ (boostProbe_rest hd i hi hs hk0) (hb i hi s hs k hk)
    have h1 := hcoef 1 (by norm_num)
    have h2 := hcoef (-1) (by norm_num)
    rw [hPzz] at h1 h2
    constructor <;> nlinarith
  have hoff : ∀ i j : Fin d, i.val ≠ 0 → j.val ≠ 0 → i ≠ j → P i j = 0 := by
    intro i j hi hj hij
    obtain ⟨hii, hzi⟩ := hdiag i hi
    obtain ⟨hjj, hzj⟩ := hdiag j hj
    have h := quad_coef_zero (6 / 25 * P i j) (-(12 / 25) * P i j) (6 / 25 * P i j) (B + |c|)
      (fun k hk => by
        have hk0 : (0 : ℝ) < k := by linarith
        rw [← tiltProbe_quad hd hPs i j k hk0.ne' hPzz hzi hzj hii hjj]
        exact hbound _ (tiltProbe_rest hd i j hi hj hij hk0) (ht i j hi hj hij k hk))
    linarith
  have hP0 : P = 0 := by
    ext i j
    simp only [Matrix.zero_apply]
    by_cases hi : i.val = 0
    · have hiz : i = z0 hd := Fin.ext hi
      subst hiz
      by_cases hj : j.val = 0
      · have hjz : j = z0 hd := Fin.ext hj
        subst hjz
        exact hPzz
      · exact (hdiag j hj).2
    · by_cases hj : j.val = 0
      · have hjz : j = z0 hd := Fin.ext hj
        subst hjz
        rw [show P i (z0 hd) = P (z0 hd) i from congrFun (congrFun hPs.eq (z0 hd)) i]
        exact (hdiag i hi).2
      · by_cases hij : i = j
        · subst hij; exact (hdiag i hi).1
        · exact hoff i j hi hj hij
  have := eq_neg_of_add_eq_zero_left (hP ▸ hP0 : M + c • minkowskiMatrix d = 0)
  rw [this, neg_smul]

/-- **THEOREM**. A symmetric form bounded on the rest frames is a multiple of the Minkowski
metric. -/
theorem symm_eq_smul_of_restFrame_bounded (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (B : ℝ) (h : ∀ u, IsRestFrame u → |u ⬝ᵥ (M *ᵥ u)| ≤ B) :
    M = (-M (z0 hd) (z0 hd)) • minkowskiMatrix d :=
  symm_eq_smul_of_probes_bounded hd M hM B
    (fun i hi s hs k hk => h _ (boostProbe_rest hd i hi hs (by linarith)))
    (fun i j hi hj hij k hk => h _ (tiltProbe_rest hd i j hi hj hij (by linarith)))

/-- **THEOREM**. A function continuous on `[1, ∞)` with values in a lattice `c ℤ`, `c > 0`, is
constant there. -/
theorem lattice_const (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Ici 1)) {c : ℝ} (hc0 : 0 < c)
    (h : ∀ k, 1 ≤ k → ∃ n : ℤ, f k = c * n) : ∀ k, 1 ≤ k → f k = f 1 := by
  intro k hk
  by_contra hne
  obtain ⟨n1, h1⟩ := h 1 le_rfl
  obtain ⟨n2, h2⟩ := h k hk
  have hsub : Set.Icc 1 k ⊆ Set.Ici 1 := fun x hx => hx.1
  have hcont : ContinuousOn f (Set.Icc 1 k) := hc.mono hsub
  have hn : n1 ≠ n2 := by
    rintro rfl; exact hne (by rw [h1, h2])
  -- a value between the two that is not in the lattice
  have key : ∀ v, v ∈ f '' Set.Icc 1 k → ∀ m : ℤ, v = c * (m + 1 / 2) → False := by
    rintro v ⟨t, ht, rfl⟩ m hm
    obtain ⟨n, hn'⟩ := h t ht.1
    have : (n : ℝ) = m + 1 / 2 := by
      have := hn'.symm.trans hm
      exact mul_left_cancel₀ hc0.ne' this
    have h2 : (2 * n : ℤ) = 2 * m + 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 2 * m + 1)
    omega
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hlt' : (n1 : ℝ) + 1 ≤ n2 := by exact_mod_cast hlt
    refine key (c * (n1 + 1 / 2)) (intermediate_value_Icc hk hcont ⟨?_, ?_⟩) n1 rfl
    · rw [h1]; nlinarith
    · rw [h2]; nlinarith
  · have hgt' : (n2 : ℝ) + 1 ≤ n1 := by exact_mod_cast hgt
    refine key (c * (n2 + 1 / 2)) (intermediate_value_Icc' hk hcont ⟨?_, ?_⟩) n2 rfl
    · rw [h2]; nlinarith
    · rw [h1]; nlinarith

theorem continuousOn_quadForm (f g h : ℝ) :
    ContinuousOn (fun k : ℝ => k ^ 2 * f + g + h / k ^ 2) (Set.Ici 1) := by
  refine ContinuousOn.add
    (((continuous_pow 2).mul continuous_const).add continuous_const).continuousOn ?_
  refine ContinuousOn.div continuousOn_const (continuous_pow 2).continuousOn ?_
  intro k hk
  have : (1 : ℝ) ≤ k := hk
  exact pow_ne_zero 2 (by linarith : (0 : ℝ) < k).ne'

/-- **THEOREM** (lattice-valued forms). A symmetric form whose value on every rest frame lies in a
lattice `c ℤ` (`c > 0`) is a multiple of the Minkowski metric. -/
theorem symm_eq_smul_of_restFrame_lattice (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) {c : ℝ} (hc : 0 < c)
    (h : ∀ u, IsRestFrame u → ∃ n : ℤ, u ⬝ᵥ (M *ᵥ u) = c * n) :
    M = (-M (z0 hd) (z0 hd)) • minkowskiMatrix d := by
  -- along each probe family the value is constant, equal to its value `M₀₀` at `k = 1`
  have hk1A : boostA 1 = 1 := by norm_num [boostA]
  have hk1B : boostB 1 = 0 := by norm_num [boostB]
  refine symm_eq_smul_of_probes_bounded hd M hM |M (z0 hd) (z0 hd)| ?_ ?_
  · intro i hi s hs k hk
    set F := fun k : ℝ => k ^ 2 * (M (z0 hd) (z0 hd) / 4 + s * M (z0 hd) i / 2 + s ^ 2 * M i i / 4) +
        (M (z0 hd) (z0 hd) / 2 - s ^ 2 * M i i / 2) +
          (M (z0 hd) (z0 hd) / 4 - s * M (z0 hd) i / 2 + s ^ 2 * M i i / 4) / k ^ 2 with hF
    have hval : ∀ k, 1 ≤ k → boostProbe hd i s k ⬝ᵥ (M *ᵥ boostProbe hd i s k) = F k :=
      fun k hk => boostProbe_quad hd hM i s k (by linarith : (0 : ℝ) < k).ne'
    have hconst := lattice_const F (continuousOn_quadForm _ _ _) hc (fun k hk => by
      rw [← hval k hk]; exact h _ (boostProbe_rest hd i hi hs (by linarith)))
    rw [hval k hk, hconst k hk, ← hval 1 le_rfl, boostProbe, hk1A, hk1B, mul_zero, zero_smul,
      add_zero, one_smul, Unification.Jacobson.basisVec_dotProduct_mulVec]
  · intro i j hi hj hij k hk
    -- the tilted family through `e₀`
    set F := fun k : ℝ => tiltProbe hd i j k ⬝ᵥ (M *ᵥ tiltProbe hd i j k) with hF
    have hpoly : ∀ k : ℝ, k ≠ 0 → F k =
        k ^ 2 * (M (z0 hd) (z0 hd) / 4 + 3 / 5 * M (z0 hd) i / 2 + 4 / 5 * M (z0 hd) j / 2 +
          (9 / 25 * M i i + 16 / 25 * M j j + 24 / 25 * M i j) / 4) +
        (M (z0 hd) (z0 hd) / 2 - (9 / 25 * M i i + 16 / 25 * M j j + 24 / 25 * M i j) / 2) +
        (M (z0 hd) (z0 hd) / 4 - 3 / 5 * M (z0 hd) i / 2 - 4 / 5 * M (z0 hd) j / 2 +
          (9 / 25 * M i i + 16 / 25 * M j j + 24 / 25 * M i j) / 4) / k ^ 2 := by
      intro k hk0
      simp only [hF, tiltProbe, symm_quad_three hM, boostA, boostB]
      field_simp
      ring
    have hcont : ContinuousOn F (Set.Ici 1) :=
      (continuousOn_quadForm _ _ _).congr fun k hk => hpoly k (by
        have : (1 : ℝ) ≤ k := hk; linarith : (0 : ℝ) < k).ne'
    have hconst := lattice_const F hcont hc (fun k hk =>
      h _ (tiltProbe_rest hd i j hi hj hij (by linarith)))
    rw [show tiltProbe hd i j k ⬝ᵥ (M *ᵥ tiltProbe hd i j k) = F k from rfl, hconst k hk, hF]
    simp only [tiltProbe, hk1A, hk1B, mul_zero, zero_smul, add_zero, one_smul,
      Unification.Jacobson.basisVec_dotProduct_mulVec, le_refl]

end Probes

/-! ## §4. The ball: Einstein's equation from the exchange with no registration -/

section Ball

open Unification.RegistrationCore.CutEntropy
open Unification.EntanglementSharedStructure (IsPureState)

/-- A small ball in the exchange route (Jacobson 2016 with the link sector built from the exchange).

* Geometry at the centre: `G_ab`, `T_ab`, `ħ`, `ℓ`, `λ`, `X` as in `BallVariation`.
* Link sector: an exchange (`graph₀`, region `ball₀`) for the maximally symmetric reference, and
  for each rest frame `u` the exchange and region of the varied geometry (`graph u`, `ball u`);
  one pure link state `ψ`, every link of entanglement `E > 0` (`uniform`), and the area per link
  `a > 0`.
* Matter sector: a faithful state `ρ` with `ModularIsBoost ρ` (NAMED HYPOTHESIS, section T) at the
  same `ħ`, and for each rest frame a perturbation `δ u`, realised by states `fam u ε` equal to
  `ρ + ε δ u` near `ε = 0`. -/
structure ExchangeBall (d : ℕ) (V L S ι : Type*) [DecidableEq V] [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι] where
  einstein : Matrix (Fin d) (Fin d) ℝ
  stress : Matrix (Fin d) (Fin d) ℝ
  einstein_symm : einstein.IsSymm
  stress_symm : stress.IsSymm
  ħ : ℝ
  ħ_pos : 0 < ħ
  ℓ : ℝ
  ℓ_pos : 0 < ℓ
  referenceCurvature : ℝ
  X : ℝ
  graph₀ : ExchangeGraph V L
  graph : (Fin d → ℝ) → ExchangeGraph V L
  ball₀ : Finset V
  ball : (Fin d → ℝ) → Finset V
  ψ : L → Matrix S S ℂ
  ψ_pure : ∀ l, IsPureState (ψ l)
  E : ℝ
  E_pos : 0 < E
  uniform : ∀ l, linkEntropy (ψ l) = E
  a : ℝ
  a_pos : 0 < a
  ρ : DensityMatrix ι
  faithful : Faithful ρ
  modular : ModularIsBoost ρ
  modular_ħ : modular.ħ = ħ
  δ : (Fin d → ℝ) → Matrix ι ι ℂ
  fam : (Fin d → ℝ) → ℝ → DensityMatrix ι
  line : ∀ u, ∀ᶠ ε in 𝓝 (0 : ℝ), (fam u ε).mat = ρ.mat + (ε : ℂ) • δ u

namespace ExchangeBall

variable {d : ℕ} {V L S ι : Type*} [DecidableEq V] [Fintype L] [DecidableEq L] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι] (B : ExchangeBall d V L S ι)

/-- Links cut by the ball's boundary in the varied geometry, less those in the reference. -/
def linkGain (u : Fin d → ℝ) : ℤ :=
  ((B.graph u).cutLinks (B.ball u)).card - (B.graph₀.cutLinks B.ball₀).card

/-- The area change: `a` times the link gain (section R's area). -/
def deltaA (u : Fin d → ℝ) : ℝ := B.a * B.linkGain u

/-- The change of the link sector's entropy: the entropies of the two regions' reduced states. -/
def deltaS_area (u : Fin d → ℝ) : ℝ :=
  vonNeumannEntropy ((B.graph u).reduced (B.ball u) B.ψ B.ψ_pure) -
    vonNeumannEntropy (B.graph₀.reduced B.ball₀ B.ψ B.ψ_pure)

/-- The change of the boost charge, `Re tr(δ B)` (the modular energy without `2π/ħ`). -/
def deltaK (u : Fin d → ℝ) : ℝ := ((B.δ u * B.modular.boost).trace).re

/-- The first-order change of the matter sector's entropy: the derivative at `ε = 0`. -/
def deltaS_matter (u : Fin d → ℝ) : ℝ := deriv (fun ε => vonNeumannEntropy (B.fam u ε)) 0

/-- Entropy per unit area, `η = E / a`. -/
def η : ℝ := B.E / B.a

theorem η_pos : 0 < B.η := div_pos B.E_pos B.a_pos

theorem deltaA_eq_area (u : Fin d → ℝ) :
    B.deltaA u = (B.graph u).area (B.ball u) B.a - B.graph₀.area B.ball₀ B.a := by
  simp only [deltaA, linkGain, ExchangeGraph.area]
  push_cast
  ring

/-- **THEOREM** (from `CutEntropy.cut_entropy_uniform`). The link sector's entropy change is `E`
times the link gain. -/
theorem deltaS_area_links (u : Fin d → ℝ) : B.deltaS_area u = B.E * B.linkGain u := by
  rw [deltaS_area, ExchangeGraph.cut_entropy_uniform _ _ _ _ B.uniform,
    ExchangeGraph.cut_entropy_uniform _ _ _ _ B.uniform, linkGain]
  push_cast
  ring

/-- **THEOREM** (`area_entropy` of `BallVariation`, derived). `δS_area = η δA`, `η = E / a`. -/
theorem deltaS_area_eq (u : Fin d → ℝ) : B.deltaS_area u = B.η * B.deltaA u := by
  rw [deltaS_area_links, η, deltaA]
  field_simp [B.a_pos.ne']

/-- **THEOREM** (`matter_entropy` of `BallVariation`, derived to first order from the first law
under `ModularIsBoost`). `δS_matter = (2π/ħ) δ⟨K⟩`. -/
theorem deltaS_matter_eq (u : Fin d → ℝ) :
    B.deltaS_matter u = 2 * Real.pi / B.ħ * B.deltaK u := by
  rw [deltaS_matter, (matter_hasDerivAt B.faithful B.modular (B.δ u) (B.fam u) (B.line u)).deriv,
    B.modular_ħ]
  rfl

/-- The combination `G_ab + λ g_ab` contracted with `u`. -/
abbrev curvQuad (u : Fin d → ℝ) : ℝ :=
  u ⬝ᵥ ((B.einstein + B.referenceCurvature • minkowskiMatrix d) *ᵥ u)

/-- **NAMED HYPOTHESIS** (`ExactLinkDeficit`). Jacobson's fixed-volume area deficit (2016,
eq. (22)) holds exactly for the link-count area in every rest frame:
`δA = −(Ω_{d−2} ℓ^d/(d² − 1)) (G_ab + λ g_ab) u^a u^b`. -/
def ExactLinkDeficit : Prop :=
  ∀ u, IsRestFrame u → B.deltaA u = -areaDeficitCoefficient d B.ℓ * B.curvQuad u

/-- **NAMED HYPOTHESIS** (`LinkDeficit τ`). The same, to within `τ` (one link: `τ = a`). -/
def LinkDeficit (τ : ℝ) : Prop :=
  ∀ u, IsRestFrame u → |B.deltaA u + areaDeficitCoefficient d B.ℓ * B.curvQuad u| ≤ τ

/-- **NAMED HYPOTHESIS** (`BallModularEnergy`; known physics, Casini–Huerta–Myers 2011 for a ball
in a conformal vacuum, Jacobson 2016 eq. (21)). The boost charge of the ball's matter changes by
`(Ω_{d−2} ℓ^d/(d² − 1)) (T_ab u^a u^b + X)`. -/
def BallModularEnergy : Prop :=
  ∀ u, IsRestFrame u →
    B.deltaK u = areaDeficitCoefficient d B.ℓ * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)

/-- **NAMED HYPOTHESIS** (`Equilibrium`; Jacobson's maximal vacuum entanglement). In every rest
frame the ball's entropy, link sector plus matter sector, is stationary at first order:
`δS_area + δS_matter = 0`. -/
def Equilibrium : Prop := ∀ u, IsRestFrame u → B.deltaS_area u + B.deltaS_matter u = 0

/-- **THEOREM** (the join). With the exact deficit and the ball's modular energy, the exchange
ball is a `BallVariation`: `area_entropy` and `matter_entropy` are theorems, not fields. -/
def toBallVariation (hD : B.ExactLinkDeficit) (hK : B.BallModularEnergy) : BallVariation d where
  einstein := B.einstein
  stress := B.stress
  einstein_symm := B.einstein_symm
  stress_symm := B.stress_symm
  η := B.η
  η_pos := B.η_pos
  ħ := B.ħ
  ħ_pos := B.ħ_pos
  ℓ := B.ℓ
  ℓ_pos := B.ℓ_pos
  referenceCurvature := B.referenceCurvature
  X := B.X
  deltaA := B.deltaA
  deltaS_area := B.deltaS_area
  deltaK := B.deltaK
  deltaS_matter := B.deltaS_matter
  area_entropy := fun u _ => B.deltaS_area_eq u
  area_deficit := hD
  modular_hamiltonian := hK
  matter_entropy := fun u _ => B.deltaS_matter_eq u

/-- **THEOREM**. `G_N = 1/(4ħη) = a/(4ħE)`: the area per link over four `ħ` times the entanglement
per link. -/
theorem newtonG_eq : Unification.Jacobson.newtonG B.ħ B.η = B.a / (4 * B.ħ * B.E) := by
  simp only [Unification.Jacobson.newtonG, η]
  field_simp [B.a_pos.ne', B.E_pos.ne', B.ħ_pos.ne']

/-- **THEOREM** (Einstein's equation from the exchange with no registration, exact deficit).
Hypotheses: `ExactLinkDeficit`, `BallModularEnergy`, `Equilibrium`, and the fields of
`ExchangeBall` (`ModularIsBoost`, uniform links). `G_ab + (λ + 8πG X) g_ab = 8πG T_ab`,
`G = a/(4ħE)`. See `exact_link_deficit_forces_metric` for what exactness costs. -/
theorem einstein_without_registration (hd : 2 ≤ d) (hD : B.ExactLinkDeficit)
    (hK : B.BallModularEnergy) (hEq : B.Equilibrium) :
    B.einstein + (B.referenceCurvature +
        8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.X) • minkowskiMatrix d =
      (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress :=
  entanglement_equilibrium_einstein hd (B.toBallVariation hD hK) hEq

theorem curvQuad_symm : (B.einstein + B.referenceCurvature • minkowskiMatrix d).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, B.einstein_symm.eq,
    (minkowskiMatrix_isSymm d).eq]

/-- **THEOREM** (what exact link counting costs). If the link-count area obeys the deficit formula
exactly in every rest frame, then `G_ab + λ g_ab` is a multiple of `g_ab`: the link gain is an
integer, and the formula is continuous in the frame. -/
theorem exact_link_deficit_forces_metric (hd : 2 ≤ d) (hD : B.ExactLinkDeficit) :
    ∃ c : ℝ, B.einstein + B.referenceCurvature • minkowskiMatrix d = c • minkowskiMatrix d := by
  have hcoef := areaDeficitCoefficient_pos hd B.ℓ_pos
  refine ⟨_, symm_eq_smul_of_restFrame_lattice hd _ B.curvQuad_symm
    (c := B.a / areaDeficitCoefficient d B.ℓ) (div_pos B.a_pos hcoef) fun u hu => ?_⟩
  refine ⟨-B.linkGain u, ?_⟩
  have h := hD u hu
  simp only [deltaA] at h
  push_cast
  field_simp
  linarith

/-- **THEOREM**. With the exact deficit and `Equilibrium`, the stress is a multiple of the metric:
exact link counting in every rest frame leaves room only for vacuum energy. -/
theorem exact_link_deficit_stress (hd : 2 ≤ d) (hD : B.ExactLinkDeficit)
    (hK : B.BallModularEnergy) (hEq : B.Equilibrium) :
    ∃ c : ℝ, B.stress = c • minkowskiMatrix d := by
  obtain ⟨c, hc⟩ := B.exact_link_deficit_forces_metric hd hD
  have hE := B.einstein_without_registration hd hD hK hEq
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η
  have hα : 0 < α := by
    have : 0 < Unification.Jacobson.newtonG B.ħ B.η := by
      simp only [Unification.Jacobson.newtonG]; have := B.η_pos; have := B.ħ_pos; positivity
    positivity
  refine ⟨(c + α * B.X) / α, ?_⟩
  have h2 : B.einstein + (B.referenceCurvature + α * B.X) • minkowskiMatrix d =
      (c + α * B.X) • minkowskiMatrix d := by
    rw [add_smul, ← add_assoc, hc, add_smul]
  rw [h2] at hE
  have h3 : B.stress = α⁻¹ • ((c + α * B.X) • minkowskiMatrix d) := by
    rw [hE, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  rw [h3, smul_smul, div_eq_inv_mul]

/-- **THEOREM** (Einstein's equation from the exchange, the deficit to within `τ`). With
`LinkDeficit τ` (one link: `τ = a`), `BallModularEnergy` and `Equilibrium`, Einstein's equation
holds exactly, `G_ab + Λ g_ab = 8πG T_ab` with `G = a/(4ħE)`, and the cosmological term is fixed to
within `τ / coef` of Jacobson's value `λ + 8πG X`, `coef = Ω_{d−2} ℓ^d/(d² − 1)`. The link
granularity enters only the cosmological term. -/
theorem einstein_within_links (hd : 2 ≤ d) {τ : ℝ} (hD : B.LinkDeficit τ)
    (hK : B.BallModularEnergy) (hEq : B.Equilibrium) :
    ∃ Λ : ℝ, B.einstein + Λ • minkowskiMatrix d =
        (8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η) • B.stress ∧
      |Λ - (B.referenceCurvature + 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η * B.X)| ≤
        τ / areaDeficitCoefficient d B.ℓ := by
  set α := 8 * Real.pi * Unification.Jacobson.newtonG B.ħ B.η with hαdef
  set coef := areaDeficitCoefficient d B.ℓ with hcoefdef
  have hcoef : 0 < coef := areaDeficitCoefficient_pos hd B.ℓ_pos
  have hαη : α * B.η = 2 * Real.pi / B.ħ := by
    rw [hαdef, Unification.Jacobson.newtonG]
    field_simp [B.η_pos.ne', B.ħ_pos.ne']
    ring
  set N := B.einstein + B.referenceCurvature • minkowskiMatrix d - α • B.stress with hN
  have hNs : N.IsSymm := by
    rw [hN, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, B.curvQuad_symm.eq,
      B.stress_symm.eq]
  have hNq : ∀ u, u ⬝ᵥ (N *ᵥ u) = B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) := by
    intro u
    rw [hN, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  -- in every rest frame `|uᵀ N u − αX| ≤ τ / coef`
  have hfr : ∀ u, IsRestFrame u → |u ⬝ᵥ (N *ᵥ u) - α * B.X| ≤ τ / coef := by
    intro u hu
    have hs := hEq u hu
    rw [B.deltaS_area_eq, B.deltaS_matter_eq, hK u hu] at hs
    have hA : B.deltaA u = -(α * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
      have hη := B.η_pos
      have : B.η * (B.deltaA u + α * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) = 0 := by
        have e : B.η * (α * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) =
            2 * Real.pi / B.ħ * (coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) := by
          rw [← hαη]; ring
        rw [mul_add, e]; linarith
      have := (mul_eq_zero.mp this).resolve_left hη.ne'
      linarith
    have hd' := hD u hu
    rw [hA] at hd'
    rw [le_div_iff₀ hcoef, hNq]
    have e : (B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) - α * B.X) * coef =
        -(α * coef * (u ⬝ᵥ (B.stress *ᵥ u) + B.X)) + coef * B.curvQuad u := by ring
    calc |B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) - α * B.X| * coef
        = |(B.curvQuad u - α * (u ⬝ᵥ (B.stress *ᵥ u)) - α * B.X) * coef| := by
          rw [abs_mul, abs_of_pos hcoef]
      _ = _ := by rw [e]
      _ ≤ τ := hd'
  -- so `uᵀ N u` is bounded on rest frames, and `N` is a multiple of the metric
  have hNb := symm_eq_smul_of_restFrame_bounded hd N hNs (τ / coef + |α * B.X|) fun u hu => by
    have h := hfr u hu
    calc |u ⬝ᵥ (N *ᵥ u)| = |(u ⬝ᵥ (N *ᵥ u) - α * B.X) + α * B.X| := by ring_nf
      _ ≤ |u ⬝ᵥ (N *ᵥ u) - α * B.X| + |α * B.X| := abs_add_le _ _
      _ ≤ τ / coef + |α * B.X| := by linarith
  set c := N (z0 hd) (z0 hd)
  refine ⟨B.referenceCurvature + c, ?_, ?_⟩
  · -- `G + λ g − α T = −c g`
    have h1 : B.einstein + B.referenceCurvature • minkowskiMatrix d - α • B.stress =
        (-c) • minkowskiMatrix d := hNb
    rw [add_smul, ← add_assoc]
    rw [sub_eq_iff_eq_add] at h1
    rw [h1, neg_smul]
    abel
  · -- evaluate at `e₀`: `e₀ᵀ N e₀ = c`
    have h := hfr _ (isRestFrame_time hd)
    rw [Unification.Jacobson.basisVec_dotProduct_mulVec] at h
    have e : B.referenceCurvature + c - (B.referenceCurvature + α * B.X) =
        N ⟨0, by omega⟩ ⟨0, by omega⟩ - α * B.X := by ring
    rw [e]
    exact h

end ExchangeBall

end Ball

end

end Unification.RegistrationCore.CutEquilibrium

#print axioms Unification.RegistrationCore.CutEquilibrium.modEnergy_line
#print axioms Unification.RegistrationCore.CutEquilibrium.entropy_hasDerivAt
#print axioms Unification.RegistrationCore.CutEquilibrium.trace_eq_zero_of_line
#print axioms Unification.RegistrationCore.CutEquilibrium.matter_hasDerivAt
#print axioms Unification.RegistrationCore.CutEquilibrium.stationary_iff
#print axioms Unification.RegistrationCore.CutEquilibrium.max_entropy_at_fixed_modEnergy
#print axioms Unification.RegistrationCore.CutEquilibrium.quad_coef_zero
#print axioms Unification.RegistrationCore.CutEquilibrium.boostA_sq_sub
#print axioms Unification.RegistrationCore.CutEquilibrium.boostA_pos
#print axioms Unification.RegistrationCore.CutEquilibrium.isRestFrame_two
#print axioms Unification.RegistrationCore.CutEquilibrium.isRestFrame_three
#print axioms Unification.RegistrationCore.CutEquilibrium.boostProbe_rest
#print axioms Unification.RegistrationCore.CutEquilibrium.tiltProbe_rest
#print axioms Unification.RegistrationCore.CutEquilibrium.boostProbe_quad
#print axioms Unification.RegistrationCore.CutEquilibrium.tiltProbe_quad
#print axioms Unification.RegistrationCore.CutEquilibrium.symm_eq_smul_of_probes_bounded
#print axioms Unification.RegistrationCore.CutEquilibrium.symm_eq_smul_of_restFrame_bounded
#print axioms Unification.RegistrationCore.CutEquilibrium.lattice_const
#print axioms Unification.RegistrationCore.CutEquilibrium.continuousOn_quadForm
#print axioms Unification.RegistrationCore.CutEquilibrium.symm_eq_smul_of_restFrame_lattice
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.η_pos
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.deltaA_eq_area
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.deltaS_area_links
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.deltaS_area_eq
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.deltaS_matter_eq
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.newtonG_eq
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.einstein_without_registration
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.curvQuad_symm
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.exact_link_deficit_forces_metric
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.exact_link_deficit_stress
#print axioms Unification.RegistrationCore.CutEquilibrium.ExchangeBall.einstein_within_links
