import Mathlib

/-!
# The mirror threshold, the doublers and the handedness phase

N. Craig, "Hamiltonian Formulation of Chiral Lattice Gauge Theories" (2026), Eqs. (6), (7), (10),
(S32), (S34), (S7) and p. 4.

1. **The helicity block (`helicity_block`, `block_eigen`).** On a helicity eigenvector `σ·k u = λ r u`
   the charged `(R, L′)` block `[[σ·k, b], [b, -v σ·k]]` of Eq. (6) acts as the `2 × 2` matrix
   `[[λ r, b], [b, -v λ r]]`. For `λ² = 1` its eigenvalues are `λ u₋ r ± √(b² + u₊² r²)`,
   `u± = (1 ± v)/2` (p. S25).
2. **The minimum (`low_ge_gamma`, `low_attains_gamma`).** For `0 < v` and `0 ≤ b`, the lower branch
   `E_low(r) = √(b² + u₊² r²) - u₋ r` (Eq. (S34) before the factor `δ`) is at least `b √v / u₊` for
   every `r ≥ 0`, with equality at `r = u₋ b / (u₊ √v)` (p. S26), which lies in `r ≥ 0` for
   `v ≤ 1` (`kMir_nonneg`). So `E_mir = (δ b/a) · 2√v/(1+v)`,
   Eq. (7). `minimiser_pos`: for `0 < v < 1` and `b > 0` the minimiser is positive, so unequal speeds
   move the minimum off zero momentum.
3. **The paper's numbers (`gamma_value`, `kmir_value`).** At `v = 0.19`, `b₀ = 0.218`,
   `δ = 62204 × 10⁻⁴⁸` (Eq. (S32)): `9.934 × 10⁻⁴⁵ < γ < 9.9343 × 10⁻⁴⁵` (paper: `≃ 9.93424 × 10⁻⁴⁵`)
   and `0.3404 < k_mir < 0.3405 < 0.72` (paper: `≃ 0.34042`, inside the window `|k| ≤ 0.72`).
   That this minimum lies "below all competing mirror excitations" (S3B) is not formalised.
4. **Doublers (`net_chirality_zero`, `wilson_lifts_doublers`).** The free corner count, not the
   interacting Nielsen–Ninomiya theorem of Sec. S6: if the chirality signs at `0` and `π` cancel,
   the chiralities of the `2^D` corners of the Brillouin zone sum to zero in every dimension
   `D ≥ 1`; for the naive operator `sin`, the signs are `cos 0 = 1`, `cos π = -1`. Any Wilson
   function `d₁ ≥ 0` with `d₁ 0 = 0 < d₁ π` vanishes, summed over the axes, at exactly one corner,
   so it lifts the other `2^D - 1` (seven for `D = 3`). The paper's own `d₁` vanishes on
   `|t| ≤ 1.25` (p. S6); only these two properties are used.
5. **Eq. (10) (`practical_dirac_ge`).** `1 + 2 ∑ (1 - cos kᵢ) ≥ 1`: the practical Dirac fermion costs
   at least `1/a`.
6. **Handedness (`rotation_phase_three_halves`, `rotation_phase_half`).** With the phase
   `exp(-i (2π/3) h)` of the rotation about the body diagonal, total helicities `±3/2` both give `-1`,
   and `-1/2` gives `e^{iπ/3}`, which differs from the reflected theory's `e^{-iπ/3}` (p. 4).
-/

namespace Unification.ChiralLattice.Spectrum

open Matrix

/-! ## Section 1: the helicity block -/

/-- The charged `(R, L′)` block of Eq. (6) with `σ · k` replaced by an operator `S` over any
commutative ring (`ℂ` for the Pauli matrices). -/
def chargedBlock {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] (S : Matrix n n R) (b v : R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks S (b • 1) (b • 1) (-v • S)

/-- **The block on a helicity eigenvector.** If `S u = h u`, then `(α u, β u)` is mapped to
`((h α + b β) u, (b α - v h β) u)`: the `2 × 2` matrix `[[h, b], [b, -v h]]`. -/
theorem helicity_block {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (S : Matrix n n R) (b v h α β : R) (u : n → R) (hu : S *ᵥ u = h • u) :
    chargedBlock S b v *ᵥ Sum.elim (α • u) (β • u) =
      Sum.elim ((h * α + b * β) • u) ((b * α - v * h * β) • u) := by
  ext (i | i)
  · simp only [chargedBlock, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_smul, hu, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [chargedBlock, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply,
      Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_smul, hu, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.neg_mulVec, Pi.neg_apply]
    ring

/-- `u₋ = (1 - v)/2`. -/
noncomputable def uMinus (v : ℝ) : ℝ := (1 - v) / 2
/-- `u₊ = (1 + v)/2`. -/
noncomputable def uPlus (v : ℝ) : ℝ := (1 + v) / 2

/-- **The helicity-`λ` energies** (p. S25). For `λ² = 1`, `e` is an eigenvalue of
`[[λ r, b], [b, -v λ r]]` exactly when `e = λ u₋ r ± √(b² + u₊² r²)`. -/
theorem block_eigen {lam r b v e : ℝ} (hlam : lam ^ 2 = 1) :
    (lam * r - e) * (-v * lam * r - e) - b ^ 2 = 0 ↔
      e = lam * uMinus v * r + Real.sqrt (b ^ 2 + uPlus v ^ 2 * r ^ 2) ∨
        e = lam * uMinus v * r - Real.sqrt (b ^ 2 + uPlus v ^ 2 * r ^ 2) := by
  have hs : Real.sqrt (b ^ 2 + uPlus v ^ 2 * r ^ 2) ^ 2 = b ^ 2 + uPlus v ^ 2 * r ^ 2 :=
    Real.sq_sqrt (by positivity)
  have key : (lam * r - e) * (-v * lam * r - e) - b ^ 2 =
      (e - lam * uMinus v * r) ^ 2 - Real.sqrt (b ^ 2 + uPlus v ^ 2 * r ^ 2) ^ 2 := by
    rw [hs]; unfold uMinus uPlus
    linear_combination (-(v * r ^ 2) - r ^ 2 * (1 - v) ^ 2 / 4) * hlam
  rw [key, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-! ## Section 2: the minimum of the lower branch -/

/-- The lower branch `E_low(r) = √(b² + u₊² r²) - u₋ r`, Eq. (S34) without the factor `δ`. -/
noncomputable def eLow (b v r : ℝ) : ℝ := Real.sqrt (b ^ 2 + uPlus v ^ 2 * r ^ 2) - uMinus v * r

/-- The threshold `b √v / u₊`; times `δ/a` it is `E_mir` of Eq. (7). -/
noncomputable def gammaOf (b v : ℝ) : ℝ := b * Real.sqrt v / uPlus v

/-- Eq. (7) in the paper's form: `b √v / u₊ = b · 2√v/(1 + v)`. -/
theorem gammaOf_eq (b v : ℝ) : gammaOf b v = b * (2 * Real.sqrt v / (1 + v)) := by
  unfold gammaOf uPlus; rw [div_div_eq_mul_div]; ring

/-- **The mirror threshold is a lower bound.** For `0 < v`, `0 ≤ b` and every `r ≥ 0`,
`E_low(r) ≥ b √v / u₊`. -/
theorem low_ge_gamma {b v r : ℝ} (hv : 0 < v) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    gammaOf b v ≤ eLow b v r := by
  unfold eLow gammaOf
  set q := Real.sqrt v with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hv
  have hqq : q ^ 2 = v := Real.sq_sqrt hv.le
  have hup : 0 < uPlus v := by unfold uPlus; linarith
  have hv' : uPlus v ^ 2 - uMinus v ^ 2 = v := by unfold uPlus uMinus; ring
  have key : (b * q + uPlus v * uMinus v * r) ^ 2 + (b * uMinus v - uPlus v * r * q) ^ 2 =
      uPlus v ^ 2 * (b ^ 2 + uPlus v ^ 2 * r ^ 2) := by
    have : q ^ 2 = uPlus v ^ 2 - uMinus v ^ 2 := by rw [hqq, hv']
    linear_combination (b ^ 2 + uPlus v ^ 2 * r ^ 2) * this
  have hx : b * q / uPlus v + uMinus v * r = (b * q + uPlus v * uMinus v * r) / uPlus v := by
    field_simp
  have hsq : (b * q / uPlus v + uMinus v * r) ^ 2 ≤ b ^ 2 + uPlus v ^ 2 * r ^ 2 := by
    rw [hx, div_pow, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b * uMinus v - uPlus v * r * q)]
  have hlhs := (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  linarith

/-- The minimiser `k_mir = u₋ b / (u₊ √v)` (p. S26). -/
noncomputable def kMir (b v : ℝ) : ℝ := uMinus v * b / (uPlus v * Real.sqrt v)

/-- **The bound is attained** at `k_mir`: `E_low(k_mir) = b √v / u₊`. -/
theorem low_attains_gamma {b v : ℝ} (hv : 0 < v) (hb : 0 ≤ b) :
    eLow b v (kMir b v) = gammaOf b v := by
  unfold eLow gammaOf kMir
  set q := Real.sqrt v with hq
  have hq0 : 0 < q := Real.sqrt_pos.mpr hv
  have hqq : q ^ 2 = v := Real.sq_sqrt hv.le
  have hup : 0 < uPlus v := by unfold uPlus; linarith
  have hv' : uPlus v ^ 2 - uMinus v ^ 2 = v := by unfold uPlus uMinus; ring
  have hroot : b ^ 2 + uPlus v ^ 2 * (uMinus v * b / (uPlus v * q)) ^ 2 = (b * uPlus v / q) ^ 2 := by
    field_simp
    nlinarith [hv', hqq]
  rw [hroot, Real.sqrt_sq (by positivity)]
  field_simp
  nlinarith [hv', hqq]

/-- For `0 < v ≤ 1` and `b ≥ 0` the minimiser lies in `r ≥ 0`, where `low_ge_gamma` applies. -/
theorem kMir_nonneg {b v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hb : 0 ≤ b) : 0 ≤ kMir b v := by
  unfold kMir uMinus uPlus
  have := Real.sqrt_pos.mpr hv
  apply div_nonneg <;> [apply mul_nonneg; apply mul_nonneg] <;> first | linarith | positivity

/-- The minimiser is positive when `0 < v < 1` and `0 < b`: unequal speeds move the minimum away from
zero momentum. -/
theorem minimiser_pos {b v : ℝ} (hv : 0 < v) (hv1 : v < 1) (hb : 0 < b) : 0 < kMir b v := by
  unfold kMir uMinus uPlus
  have := Real.sqrt_pos.mpr hv
  apply div_pos <;> [apply mul_pos; apply mul_pos] <;> first | linarith | positivity

/-! ## Section 3: the paper's numbers, Eq. (S32) -/

/-- `√0.19` lies in `(0.43588, 0.43589)`. -/
theorem sqrt019_bounds : (0.43588 : ℝ) < Real.sqrt 0.19 ∧ Real.sqrt 0.19 < 0.43589 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The paper's threshold.** `γ = δ b₀ √v / u₊` at `v = 0.19`, `b₀ = 0.218`, `δ = 62204 × 10⁻⁴⁸`
lies in `(9.934 × 10⁻⁴⁵, 9.9343 × 10⁻⁴⁵)`. -/
theorem gamma_value :
    (9.934e-45 : ℝ) < 62204e-48 * gammaOf 0.218 0.19 ∧
      62204e-48 * gammaOf 0.218 0.19 < (9.9343e-45 : ℝ) := by
  obtain ⟨h1, h2⟩ := sqrt019_bounds
  unfold gammaOf uPlus
  constructor
  · rw [show (62204e-48 : ℝ) * (0.218 * Real.sqrt 0.19 / ((1 + 0.19) / 2)) =
      (62204e-48 * 0.218 / ((1 + 0.19) / 2)) * Real.sqrt 0.19 by ring]
    nlinarith
  · rw [show (62204e-48 : ℝ) * (0.218 * Real.sqrt 0.19 / ((1 + 0.19) / 2)) =
      (62204e-48 * 0.218 / ((1 + 0.19) / 2)) * Real.sqrt 0.19 by ring]
    nlinarith

/-- At the paper's numbers `b₀ √v / u₊ < 1/2`. -/
theorem gamma_lt_half : gammaOf 0.218 0.19 < 1 / 2 := by
  obtain ⟨_, h2⟩ := sqrt019_bounds
  unfold gammaOf uPlus
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

/-- **The minimiser at the paper's numbers**: `0.3404 < k_mir < 0.3405`, inside `|k| ≤ 0.72`. -/
theorem kmir_value : (0.3404 : ℝ) < kMir 0.218 0.19 ∧ kMir 0.218 0.19 < 0.3405 := by
  obtain ⟨h1, h2⟩ := sqrt019_bounds
  have hs : 0 < Real.sqrt 0.19 := by linarith
  unfold kMir uMinus uPlus
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

/-! ## Section 4: the corners of the Brillouin zone -/

/-- The momentum at a corner: `π` along the axes marked `true`, `0` along the others. -/
noncomputable def corner {D : ℕ} (s : Fin D → Bool) (i : Fin D) : ℝ := if s i then Real.pi else 0

/-- The naive lattice Weyl operator `-∑ σᵢ sin kᵢ` vanishes at every corner. -/
theorem naive_zeros {D : ℕ} (s : Fin D → Bool) (i : Fin D) : Real.sin (corner s i) = 0 := by
  unfold corner; split_ifs <;> simp

/-- **The free corner count.** If the chirality signs at `0` and `π` cancel, `g false + g true = 0`,
the chiralities `∏ᵢ g (sᵢ)` of the `2^D` corners sum to zero for every `D ≥ 1`. -/
theorem net_chirality_zero {D : ℕ} (hD : 1 ≤ D) (g : Bool → ℝ) (hg : g false + g true = 0) :
    ∑ s : Fin D → Bool, ∏ i, g (s i) = 0 := by
  have h : ∏ _i : Fin D, ∑ b : Bool, g b = ∑ s : Fin D → Bool, ∏ i, g (s i) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [← h, Fintype.sum_bool, add_comm, hg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact zero_pow (by omega)

/-- For the naive operator the chirality at a corner is `∏ᵢ cos kᵢ`; these sum to zero. -/
theorem naive_net_chirality {D : ℕ} (hD : 1 ≤ D) :
    ∑ s : Fin D → Bool, ∏ i, Real.cos (corner s i) = 0 := by
  have := net_chirality_zero hD (fun b => if b then Real.cos Real.pi else Real.cos 0) (by simp)
  convert this using 3 with s _ i _
  unfold corner; split_ifs <;> rfl

/-- **The Wilson term lifts every doubler.** For `d₁ ≥ 0` with `d₁ 0 = 0 < d₁ π`, the Wilson mass
`∑ᵢ d₁ (kᵢ)` vanishes at a corner exactly when the corner is the origin. -/
theorem wilson_lifts_doublers {D : ℕ} (d₁ : ℝ → ℝ) (hnn : ∀ t, 0 ≤ d₁ t) (h0 : d₁ 0 = 0)
    (hπ : 0 < d₁ Real.pi) (s : Fin D → Bool) :
    ∑ i, d₁ (corner s i) = 0 ↔ s = fun _ => false := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn _)]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ _)
    unfold corner at hi
    cases hs : s i
    · rfl
    · rw [hs] at hi; simp at hi; linarith
  · rintro rfl i _
    simp [corner, h0]

/-- The number of corners where the Wilson term vanishes is one; `2^D - 1` doublers are lifted. -/
theorem wilson_doubler_count {D : ℕ} (d₁ : ℝ → ℝ) (hnn : ∀ t, 0 ≤ d₁ t) (h0 : d₁ 0 = 0)
    (hπ : 0 < d₁ Real.pi) :
    (Finset.univ.filter fun s : Fin D → Bool => ∑ i, d₁ (corner s i) = 0).card = 1 ∧
      (Finset.univ.filter fun s : Fin D → Bool => ∑ i, d₁ (corner s i) ≠ 0).card = 2 ^ D - 1 := by
  have hset : (Finset.univ.filter fun s : Fin D → Bool => ∑ i, d₁ (corner s i) = 0) =
      {fun _ => false} := by
    ext s; simp [wilson_lifts_doublers d₁ hnn h0 hπ]
  refine ⟨by rw [hset, Finset.card_singleton], ?_⟩
  rw [Finset.filter_not, hset, Finset.card_univ_sdiff]
  simp

/-- Eq. (10): the practical Dirac fermion has `a² E_D² = 1 + 2 ∑ (1 - cos kᵢ) ≥ 1`. -/
theorem practical_dirac_ge {D : ℕ} (k : Fin D → ℝ) : 1 ≤ 1 + 2 * ∑ i, (1 - Real.cos (k i)) := by
  have : 0 ≤ ∑ i, (1 - Real.cos (k i)) :=
    Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (k i)]
  linarith

/-! ## Section 5: the handedness phase -/

/-- The phase of the `2π/3` rotation about the body diagonal on total helicity `h`. -/
noncomputable def rotationPhase (h : ℝ) : ℂ := Complex.exp (-(Complex.I * ((2 * Real.pi / 3 * h : ℝ) : ℂ)))

/-- **Helicities `±3/2` both give `-1`.** -/
theorem rotation_phase_three_halves : rotationPhase (3 / 2) = -1 ∧ rotationPhase (-3 / 2) = -1 := by
  unfold rotationPhase
  constructor
  · rw [show (2 * Real.pi / 3 * (3 / 2) : ℝ) = Real.pi by ring]
    rw [show -(Complex.I * (Real.pi : ℂ)) = ((-Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · rw [show (2 * Real.pi / 3 * (-3 / 2) : ℝ) = -Real.pi by ring]
    rw [show -(Complex.I * ((-Real.pi : ℝ) : ℂ)) = ((Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- **Helicity `-1/2` gives `e^{iπ/3}`, and the reflected `+1/2` gives `e^{-iπ/3}`; they differ.** -/
theorem rotation_phase_half :
    rotationPhase (-1 / 2) = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) ∧
      rotationPhase (1 / 2) = Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) ∧
      rotationPhase (-1 / 2) ≠ rotationPhase (1 / 2) := by
  have h1 : rotationPhase (-1 / 2) = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    unfold rotationPhase; congr 1; push_cast; ring
  have h2 : rotationPhase (1 / 2) = Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
    unfold rotationPhase; congr 1; push_cast; ring
  refine ⟨h1, h2, fun h => ?_⟩
  rw [h1, h2] at h
  have him := congrArg Complex.im h
  rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  have hpos : 0 < Real.sin (Real.pi / 3) := by
    rw [Real.sin_pi_div_three]; positivity
  linarith

end Unification.ChiralLattice.Spectrum

#print axioms Unification.ChiralLattice.Spectrum.helicity_block
#print axioms Unification.ChiralLattice.Spectrum.block_eigen
#print axioms Unification.ChiralLattice.Spectrum.gammaOf_eq
#print axioms Unification.ChiralLattice.Spectrum.low_ge_gamma
#print axioms Unification.ChiralLattice.Spectrum.low_attains_gamma
#print axioms Unification.ChiralLattice.Spectrum.kMir_nonneg
#print axioms Unification.ChiralLattice.Spectrum.minimiser_pos
#print axioms Unification.ChiralLattice.Spectrum.gamma_value
#print axioms Unification.ChiralLattice.Spectrum.gamma_lt_half
#print axioms Unification.ChiralLattice.Spectrum.kmir_value
#print axioms Unification.ChiralLattice.Spectrum.naive_zeros
#print axioms Unification.ChiralLattice.Spectrum.net_chirality_zero
#print axioms Unification.ChiralLattice.Spectrum.naive_net_chirality
#print axioms Unification.ChiralLattice.Spectrum.wilson_lifts_doublers
#print axioms Unification.ChiralLattice.Spectrum.wilson_doubler_count
#print axioms Unification.ChiralLattice.Spectrum.practical_dirac_ge
#print axioms Unification.ChiralLattice.Spectrum.rotation_phase_three_halves
#print axioms Unification.ChiralLattice.Spectrum.rotation_phase_half
