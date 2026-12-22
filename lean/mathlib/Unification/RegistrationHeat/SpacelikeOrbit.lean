import Mathlib
import Unification.RegistrationHeat.FrameBlindArea

/-!
# The tilted count, from frame-blindness and additivity

Section AY of `docs/archive/REGISTRATION_HEAT_LOG.md`. Section AQ proved that an area form recording
no frame is the Lorentzian area form up to one scale, with an INPUT: the squared count of a surface
element is a quadratic form in its bivector. AQ's mismatch 1 noted that Binet's argument (AI) does
not carry this over, because the Lorentzian unit set is not compact. Here the input is replaced, on
spacelike elements, by two weaker statements about the count: it records no frame, and it is
additive.

A surface element is a bivector `b = (e, m)` (`AreaMetricLorentz.biv`): `e = (b₀₁, b₀₂, b₀₃)`,
`m = (b₂₃, b₃₁, b₁₂)`. It is spacelike when `e · m = 0` and `|e|² < |m|²` (`Spacelike η`,
`spacelike_eta_iff`); horizon cross-sections and the surfaces of small balls are such elements.
The count `c` is a function on them.

**§1 Objects.** `Spacelike g b`: Plücker pairing zero and `g`'s area form positive;
`spacelike_biv_iff`: for `u ∧ v` this is `gram_g(u, v) > 0`. `frames`: the products of AQ's six
families; `frames_lorentz`: they preserve `η` and have determinant `1`; `spacelike_map`: they keep
elements spacelike.

**§2 Transitivity (THEOREM 1).** `orbit`: every spacelike `b` is carried by a product of the six
families to `√(|m|² − |e|²) · e₂ ∧ e₃`. Two rotations take `m` to the `x¹` direction
(`rotate_m`); a rotation about `x¹` turns `e`, now orthogonal to `m`, into the `x²` direction, and
the boost along `x³` (the direction of `e × m`) at speed `|e| / |m|` removes `e` (`boost_e`), as for
a field with `E ⊥ B`, `|B| > |E|`. The explicit actions are `rot1_act`, `rot3_act`, `boost3_act`.
Orientation: `rot3_pi_reverses`, the rotation by `π` about `x³` reverses `e₂ ∧ e₃`.
`spacelike_eq_biv`, `spacelike_eq_biv_of`: every spacelike `b` is a surface element `u ∧ v` (the
converse of Plücker on spacelike elements, for `η` and for any Lorentzian `g`).

**§3 The count is the Lorentzian area (THEOREM 2).** `count_eq_orbit`: frame-blindness alone makes
`c b` a function of `|m|² − |e|²`. `count_eq`: with homogeneity, `c b = c(e₂ ∧ e₃) · √(|m|² − |e|²)`;
`count_sq`: `c² = c(e₂ ∧ e₃)² · C(η)` on spacelike elements, AQ's quadratic form derived;
`count_area`: `c(u ∧ v) = c(e₂ ∧ e₃) √(gram_η(u, v))`.

**§4 Discharge (THEOREM 3).** `count_metric` is AQ's `frame_blind_metric` with the input removed:
the squared counts of spacelike elements are the squared areas of `c(e₂ ∧ e₃) · η` and of no other
Lorentzian metric. `count_area_of`: the same for the frames of any Lorentzian `g`.
`tiltLawCount_iff_frameBlind` is AQ's `tiltLaw_iff_frameBlind` with the input removed: for a
nonnegative homogeneous count, the tilt law on spacelike elements holds exactly when the count
records no frame of `−N² dx⁰² + h` and reads `h` on the slice. `slice_frame_count`,
`blind_links_count`: the join to AI, so the `3 + 1` area form on spacelike elements follows from
`DirectionBlind` (slice), frame-blindness and homogeneity.

**§5 Homogeneity from additivity.** `RayAdditive`: `c((s + t) b) = c(s b) + c(t b)` for `s, t > 0`.
`cauchy_pos` (Cauchy's equation, nonnegative form); `homogeneous_of_additive`: a nonnegative,
frame-blind, ray-additive count is homogeneous (the sign comes from frame-blindness, since `b` and
`−b` lie on one orbit); `count_eq_of_additive`.

**§6 Sharpness (THEOREM 4).** `fun_frameBlind`: `f(C(η)(b))` records no frame for every `f`;
`sharp`: `c = C(η)` is frame-blind and positive on spacelike elements, not homogeneous, and no
multiple of `√C(η)`, so additivity is needed. `blindness_needed`: `|m|` is homogeneous and is no
multiple of `√C(η)`, so frame-blindness is needed.

What still differs from AQ: the count is defined on spacelike elements only. AQ's quadratic form
also assigns values to null and timelike elements and to non-simple bivectors. None of AQ's
conclusions about the metric needs them: a Lorentzian metric is fixed by its spacelike areas
(`LinkMetricField.lorentz_unique_exact`), and the tilt law is stated on the planes it counts.

READING (premises 18, 22, 6): frame-blindness of the count, as in AQ. Homogeneity is additivity
of a count: the element `(s + t) b` is the disjoint pieces `s b` and `t b` in one plane, and the
counts of disjoint pieces add (`RayAdditive`). No hypothesis structure is added.
-/

namespace Unification.RegistrationCore.SpacelikeOrbit

open Matrix Unification.Jacobson
open Unification.RegistrationCore.AreaMetricLorentz
open Unification.RegistrationCore.FrameBlindArea
open Unification.RegistrationCore.BlindIsotropy (qf)

local notation "η" => (minkowskiMatrix 4 : Matrix (Fin 4) (Fin 4) ℝ)

/-! ## §1 Spacelike surface elements and the maps of the six families -/

section Objects

/-- A spacelike element for `g`: the Plücker pairing vanishes (`e · m = 0` for `η`) and the area
form of `g` is positive. For `η` this is `e · m = 0` and `|e|² < |m|²` (`spacelike_eta_iff`). -/
def Spacelike (g : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin 6 → ℝ) : Prop :=
  qf plE b = 0 ∧ 0 < qf (compound g) b

/-- **THEOREM**. For `η`: `b = (e, m)` is spacelike exactly when `e · m = 0` and `|e|² < |m|²`. -/
theorem spacelike_eta_iff (b : Fin 6 → ℝ) : Spacelike η b ↔
    b 0 * b 3 + b 1 * b 4 + b 2 * b 5 = 0 ∧
      b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 < b 3 ^ 2 + b 4 ^ 2 + b 5 ^ 2 := by
  have h1 := qf_plE b
  have h2 := qf_etaC b
  simp only [etaC] at h2
  unfold Spacelike
  rw [h1, h2]
  constructor
  · rintro ⟨a, c⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, c⟩; exact ⟨by linarith, by linarith⟩

/-- **THEOREM**. A surface element `u ∧ v` is spacelike for a symmetric `g` exactly when its squared
area `gram g u v` is positive. -/
theorem spacelike_biv_iff {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm) (u v : Fin 4 → ℝ) :
    Spacelike g (biv u v) ↔ 0 < gram g u v := by
  unfold Spacelike
  rw [gram_eq_compound hg, plE_simple]
  simp [qf]

/-- The unit element `e₂ ∧ e₃` of the slice. -/
theorem single3_eq : (Pi.single 3 1 : Fin 6 → ℝ) = biv (e 2) (e 3) := biv_e23.symm

theorem spacelike_single3 : Spacelike η (Pi.single 3 1) := by
  rw [spacelike_eta_iff]; simp

theorem qf_etaC_single3 : qf etaC (Pi.single 3 1) = 1 := by
  rw [qf_etaC]; simp

/-- The maps generated by the six families (every finite product of boosts along the axes and
rotations about them). -/
noncomputable def frames : Submonoid (Matrix (Fin 4) (Fin 4) ℝ) := Submonoid.closure stdFrames

/-- **THEOREM**. Every product of the six families preserves `η` and has determinant `1`. -/
theorem frames_lorentz {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : L ∈ frames) :
    Lᵀ * η * L = η ∧ L.det = 1 := by
  induction hL using Submonoid.closure_induction with
  | mem x hx => exact stdFrames_lorentz hx
  | one => simp
  | mul x y _ _ hx hy =>
    refine ⟨?_, by rw [det_mul, hx.2, hy.2, one_mul]⟩
    calc (x * y)ᵀ * η * (x * y) = yᵀ * (xᵀ * η * x) * y := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = η := by rw [hx.1, hy.1]

theorem mem_frames {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : L ∈ stdFrames) : L ∈ frames :=
  Submonoid.subset_closure hL

/-- **THEOREM**. A map that preserves `g` preserves its area form on bivectors. -/
theorem qf_compound_map {g L : Matrix (Fin 4) (Fin 4) ℝ} (hL : Lᵀ * g * L = g) (b : Fin 6 → ℝ) :
    qf (compound g) (compound L *ᵥ b) = qf (compound g) b := by
  rw [qf_congr, compound_congr, hL]

/-- **THEOREM**. A map of determinant `1` preserves the Plücker pairing. -/
theorem qf_plE_map {L : Matrix (Fin 4) (Fin 4) ℝ} (hd : L.det = 1) (b : Fin 6 → ℝ) :
    qf plE (compound L *ᵥ b) = qf plE b := by
  rw [qf_congr, plE_congr, hd, one_smul]

/-- **THEOREM**. Maps of determinant `1` preserving `g` carry `g`-spacelike elements to
`g`-spacelike elements. -/
theorem spacelike_map {g L : Matrix (Fin 4) (Fin 4) ℝ} (hL : Lᵀ * g * L = g) (hd : L.det = 1)
    {b : Fin 6 → ℝ} (hb : Spacelike g b) : Spacelike g (compound L *ᵥ b) :=
  ⟨by rw [qf_plE_map hd]; exact hb.1, by rw [qf_compound_map hL]; exact hb.2⟩

theorem spacelike_smul {g : Matrix (Fin 4) (Fin 4) ℝ} {b : Fin 6 → ℝ} (hb : Spacelike g b)
    {s : ℝ} (hs : s ≠ 0) : Spacelike g (s • b) :=
  ⟨by rw [BlindIsotropy.qf_smul, hb.1, mul_zero],
    by rw [BlindIsotropy.qf_smul]; exact mul_pos (pow_pos (abs_pos.2 hs) 2 |>.trans_eq
      (sq_abs s)) hb.2⟩

end Objects

/-! ## §2 Transitivity: every spacelike element is carried to `√(|m|² − |e|²) e₂ ∧ e₃` -/

section Orbit

/-- **THEOREM**. The rotation by `θ` about `x¹` turns `e` and `m` alike in the `23`-plane. -/
theorem rot1_act (θ : ℝ) (b : Fin 6 → ℝ) : compound (rot1 θ) *ᵥ b =
    ![b 0, Real.cos θ * b 1 - Real.sin θ * b 2, Real.sin θ * b 1 + Real.cos θ * b 2,
      b 3, Real.cos θ * b 4 - Real.sin θ * b 5, Real.sin θ * b 4 + Real.cos θ * b 5] := by
  ext i
  fin_cases i <;> simp [compound, pairs, rot1, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    (ring_nf; try (simp [Real.sin_sq]; ring))

/-- **THEOREM**. The rotation by `θ` about `x³` turns `e` and `m` alike in the `12`-plane. -/
theorem rot3_act (θ : ℝ) (b : Fin 6 → ℝ) : compound (rot3 θ) *ᵥ b =
    ![Real.cos θ * b 0 - Real.sin θ * b 1, Real.sin θ * b 0 + Real.cos θ * b 1, b 2,
      Real.cos θ * b 3 - Real.sin θ * b 4, Real.sin θ * b 3 + Real.cos θ * b 4, b 5] := by
  ext i
  fin_cases i <;> simp [compound, pairs, rot3, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    (ring_nf; try (simp [Real.sin_sq]; ring))

/-- **THEOREM**. The boost of rapidity `φ` along `x³` mixes `e₂` with `m₁` and `e₁` with `m₂`. -/
theorem boost3_act (φ : ℝ) (b : Fin 6 → ℝ) : compound (boost3 φ) *ᵥ b =
    ![Real.cosh φ * b 0 + Real.sinh φ * b 4, Real.cosh φ * b 1 - Real.sinh φ * b 3, b 2,
      Real.cosh φ * b 3 - Real.sinh φ * b 1, Real.cosh φ * b 4 + Real.sinh φ * b 0, b 5] := by
  ext i
  fin_cases i <;> simp [compound, pairs, boost3, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    (ring_nf; try (simp [Real.cosh_sq]; ring))

/-- **THEOREM** (orientation). The rotation by `π` about `x³` reverses `e₂ ∧ e₃`. -/
theorem rot3_pi_reverses : compound (rot3 Real.pi) *ᵥ Pi.single 3 1 = -Pi.single 3 1 := by
  rw [rot3_act]; ext i; fin_cases i <;> simp

/-- A rotation angle that takes `(x, y)` to `(√(x² + y²), 0)`. -/
theorem angle (x y : ℝ) : ∃ θ : ℝ, Real.cos θ * x - Real.sin θ * y = √(x ^ 2 + y ^ 2) ∧
    Real.sin θ * x + Real.cos θ * y = 0 := by
  by_cases h : x = 0 ∧ y = 0
  · exact ⟨0, by simp [h.1, h.2]⟩
  · set z : ℂ := ⟨x, -y⟩
    have hz : z ≠ 0 := by
      intro hz; apply h; constructor
      · simpa [z] using congrArg Complex.re hz
      · simpa [z] using congrArg Complex.im hz
    have hn : ‖z‖ = √(x ^ 2 + y ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [z]; ring_nf
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hre : z.re = x := rfl
    have him : z.im = -y := rfl
    refine ⟨Complex.arg z, ?_, ?_⟩
    · rw [Complex.cos_arg hz, Complex.sin_arg, hre, him, ← hn]
      have := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
      rw [← hn] at this
      field_simp
      nlinarith
    · rw [Complex.cos_arg hz, Complex.sin_arg, hre, him]
      field_simp
      ring

/-- A rapidity that removes `ε` against `μ` when `ε² < μ²`, `μ > 0` (speed `ε / μ`). -/
theorem boost_angle {ε μ : ℝ} (h : ε ^ 2 < μ ^ 2) (hμ : 0 < μ) :
    ∃ φ : ℝ, Real.cosh φ * ε - Real.sinh φ * μ = 0 ∧
      Real.cosh φ * μ - Real.sinh φ * ε = √(μ ^ 2 - ε ^ 2) := by
  set r := √(μ ^ 2 - ε ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = μ ^ 2 - ε ^ 2 := Real.sq_sqrt (by linarith)
  refine ⟨Real.arsinh (ε / r), ?_⟩
  have hs : Real.sinh (Real.arsinh (ε / r)) = ε / r := Real.sinh_arsinh _
  have hc : Real.cosh (Real.arsinh (ε / r)) = μ / r := by
    rw [Real.cosh_arsinh]
    rw [show 1 + (ε / r) ^ 2 = (μ / r) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (div_nonneg hμ.le hr0.le)
  rw [hs, hc]
  constructor
  · field_simp; ring
  · field_simp; linarith

/-- Rotations take `m` to the positive `x¹` direction: `m = (μ, 0, 0)`, `μ ≥ 0`. -/
theorem rotate_m (b : Fin 6 → ℝ) : ∃ L ∈ frames,
    (compound L *ᵥ b) 4 = 0 ∧ (compound L *ᵥ b) 5 = 0 ∧ 0 ≤ (compound L *ᵥ b) 3 := by
  obtain ⟨θ₁, h11, h12⟩ := angle (b 4) (b 5)
  obtain ⟨θ₂, h21, h22⟩ := angle (b 3) (√(b 4 ^ 2 + b 5 ^ 2))
  refine ⟨rot3 θ₂ * rot1 θ₁, mul_mem (mem_frames (by simp [stdFrames]))
    (mem_frames (by simp [stdFrames])), ?_⟩
  rw [compound_mul, ← mulVec_mulVec, rot1_act, rot3_act]
  simp only [Matrix.cons_val, h11, h12]
  simp [h21, h22, Real.sqrt_nonneg]

/-- **THEOREM** (the second half of the orbit). A spacelike element with `m = (μ, 0, 0)`, `μ ≥ 0`, is
carried by a rotation about `x¹` and a boost along `x³` to `√(μ² − |e|²) e₂ ∧ e₃`. -/
theorem boost_e {b : Fin 6 → ℝ} (hb : Spacelike η b) (h4 : b 4 = 0) (h5 : b 5 = 0)
    (h3 : 0 ≤ b 3) : ∃ L ∈ frames, compound L *ᵥ b = √(qf etaC b) • Pi.single 3 1 := by
  obtain ⟨hE, hC⟩ := (spacelike_eta_iff b).1 hb
  rw [h4, h5] at hE hC
  have h3p : 0 < b 3 := by
    rcases h3.lt_or_eq with h | h
    · exact h
    · rw [← h] at hC; nlinarith [sq_nonneg (b 0), sq_nonneg (b 1), sq_nonneg (b 2)]
  have h0 : b 0 = 0 := by
    have : b 0 * b 3 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  obtain ⟨θ, hθ1, hθ2⟩ := angle (b 1) (b 2)
  set ε := √(b 1 ^ 2 + b 2 ^ 2) with hε
  have hε2 : ε ^ 2 = b 1 ^ 2 + b 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : ε ^ 2 < b 3 ^ 2 := by rw [hε2]; nlinarith [sq_nonneg (b 0)]
  obtain ⟨φ, hφ1, hφ2⟩ := boost_angle hlt h3p
  have hq : qf etaC b = b 3 ^ 2 - ε ^ 2 := by
    rw [qf_etaC, hε2, h0, h4, h5]; ring
  refine ⟨boost3 φ * rot1 θ, mul_mem (mem_frames (by simp [stdFrames]))
    (mem_frames (by simp [stdFrames])), ?_⟩
  rw [compound_mul, ← mulVec_mulVec, rot1_act, boost3_act, hq]
  ext i
  fin_cases i <;> simp [h0, h4, h5, hθ1, hθ2, hφ1, hφ2]

/-- **THEOREM 1 (transitivity).** Every spacelike simple bivector `b = (e, m)` (`e · m = 0`,
`|m|² > |e|²`) is carried by a product of the six families to `√(|m|² − |e|²) · e₂ ∧ e₃`. Two
rotations take `m` to the `x¹` direction, a third turns `e` (now orthogonal to `m`) into the
`x²` direction, and the boost along `e × m` (the `x³` axis) at speed `|e| / |m|` removes `e`. -/
theorem orbit {b : Fin 6 → ℝ} (hb : Spacelike η b) :
    ∃ L ∈ frames, compound L *ᵥ b = √(qf etaC b) • Pi.single 3 1 := by
  obtain ⟨L₁, hL₁, h4, h5, h3⟩ := rotate_m b
  have hl := frames_lorentz hL₁
  have hb' := spacelike_map hl.1 hl.2 hb
  obtain ⟨L₂, hL₂, H⟩ := boost_e hb' h4 h5 h3
  refine ⟨L₂ * L₁, mul_mem hL₂ hL₁, ?_⟩
  rw [compound_mul, ← mulVec_mulVec, H]
  congr 2
  exact qf_compound_map hl.1 b

/-- **THEOREM** (the converse of Plücker, spacelike case). Every spacelike `b` (`e · m = 0`,
`|e|² < |m|²`) is a surface element `u ∧ v`. -/
theorem spacelike_eq_biv {b : Fin 6 → ℝ} (hb : Spacelike η b) : ∃ u v, b = biv u v := by
  obtain ⟨L, hL, H⟩ := orbit hb
  have hd : IsUnit L.det := by rw [(frames_lorentz hL).2]; exact isUnit_one
  refine ⟨L⁻¹ *ᵥ (√(qf etaC b) • e 2), L⁻¹ *ᵥ e 3, ?_⟩
  rw [biv_mulVec, show biv (√(qf etaC b) • e 2) (e 3) = √(qf etaC b) • Pi.single 3 1 by
    ext i; fin_cases i <;> simp [biv], ← H, mulVec_mulVec, ← compound_mul,
    nonsing_inv_mul L hd, compound_one, one_mulVec]

end Orbit

/-! ## §3 The count is the Lorentzian area -/

section Count

/-- A count of spacelike elements records no frame of the six families: each boost and rotation
leaves the count of every spacelike element unchanged. -/
def BlindSix (c : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ L ∈ stdFrames, ∀ b, Spacelike η b → c (compound L *ᵥ b) = c b

/-- A count of `g`-spacelike elements records no frame of `g`: every map of determinant `1` that
preserves `g` leaves the count of every `g`-spacelike element unchanged. -/
def CountFrameBlind (c : (Fin 6 → ℝ) → ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * g * L = g → L.det = 1 →
    ∀ b, Spacelike g b → c (compound L *ᵥ b) = c b

/-- A count of `g`-spacelike elements is homogeneous: `c (s b) = |s| c b` for `s ≠ 0`. -/
def Homogeneous (g : Matrix (Fin 4) (Fin 4) ℝ) (c : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ (s : ℝ) (b : Fin 6 → ℝ), Spacelike g b → s ≠ 0 → c (s • b) = |s| * c b

/-- **THEOREM**. Frame-blindness for `η` gives frame-blindness for the six families. -/
theorem blindSix_of_frameBlind {c : (Fin 6 → ℝ) → ℝ} (hc : CountFrameBlind c η) : BlindSix c :=
  fun L hL => hc L (stdFrames_lorentz hL).1 (stdFrames_lorentz hL).2

/-- **THEOREM**. A count unchanged by the six families is unchanged by every product of them. -/
theorem blind_frames {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c) :
    ∀ L ∈ frames, ∀ b, Spacelike η b → c (compound L *ᵥ b) = c b := by
  intro L hL
  induction hL using Submonoid.closure_induction with
  | mem x hx => exact hc x hx
  | one => intro b _; rw [compound_one, one_mulVec]
  | mul x y _ hy hx' hy' =>
    intro b hb
    have hl := frames_lorentz hy
    rw [compound_mul, ← mulVec_mulVec, hx' _ (spacelike_map hl.1 hl.2 hb), hy' b hb]

/-- **THEOREM** (orientation from frame-blindness alone). `c(−e₂ ∧ e₃) = c(e₂ ∧ e₃)`: the rotation
by `π` about `x³` reverses the element. -/
theorem count_neg_single3 {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c) :
    c (-Pi.single 3 1) = c (Pi.single 3 1) := by
  rw [← rot3_pi_reverses]
  exact hc _ (by simp [stdFrames]) _ spacelike_single3

/-- **THEOREM** (frame-blindness alone). A count unchanged by the six families depends on a spacelike
element only through its Lorentzian squared area: `c b = c (√(|m|² − |e|²) e₂ ∧ e₃)`. -/
theorem count_eq_orbit {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c) {b : Fin 6 → ℝ}
    (hb : Spacelike η b) : c b = c (√(qf etaC b) • Pi.single 3 1) := by
  obtain ⟨L, hL, H⟩ := orbit hb
  rw [← H, blind_frames hc L hL b hb]

/-- **THEOREM 2 (the count is the Lorentzian area).** A count of spacelike elements that the six
families leave unchanged and that is homogeneous is `c(e₂ ∧ e₃) · √(|m|² − |e|²)`. -/
theorem count_eq {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c) (hh : Homogeneous η c)
    {b : Fin 6 → ℝ} (hb : Spacelike η b) : c b = c (Pi.single 3 1) * √(qf etaC b) := by
  have hr : 0 < √(qf etaC b) := Real.sqrt_pos.2 (by simpa [Spacelike, etaC] using hb.2)
  rw [count_eq_orbit hc hb, hh _ _ spacelike_single3 hr.ne', abs_of_pos hr, mul_comm]

/-- **THEOREM** (the squared count is AQ's quadratic form). `c² = k · C(η)` on spacelike elements,
`k = c(e₂ ∧ e₃)²`. -/
theorem count_sq {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c) (hh : Homogeneous η c)
    {b : Fin 6 → ℝ} (hb : Spacelike η b) : c b ^ 2 = c (Pi.single 3 1) ^ 2 * qf etaC b := by
  rw [count_eq hc hh hb, mul_pow, Real.sq_sqrt (by simpa [Spacelike, etaC] using hb.2.le)]

/-- **THEOREM** (the same on surface elements). For every spacelike `u ∧ v`,
`c(u ∧ v) = c(e₂ ∧ e₃) · √(gram_η(u, v))`. -/
theorem count_area {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c) (hh : Homogeneous η c)
    {u v : Fin 4 → ℝ} (huv : 0 < gram η u v) :
    c (biv u v) = c (Pi.single 3 1) * √(gram η u v) := by
  rw [count_eq hc hh ((spacelike_biv_iff minkowski4_symm u v).2 huv), gram_eta_biv]

end Count

/-! ## §4 Discharge of AQ's input -/

section Discharge

/-- **THEOREM** (AQ's `frame_blind_metric` with the input removed, spacelike elements). If the count
of spacelike elements is unchanged by the six families, homogeneous, and `c(e₂ ∧ e₃) > 0`, the
squared counts of spacelike surface elements are the squared areas of `c(e₂ ∧ e₃) · η`, which is
Lorentzian, and of no other Lorentzian metric. -/
theorem count_metric {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c) (hh : Homogeneous η c)
    (hc0 : 0 < c (Pi.single 3 1)) :
    IsLorentzian (c (Pi.single 3 1) • η) ∧
      (∀ u v, 0 < gram η u v → c (biv u v) ^ 2 = gram (c (Pi.single 3 1) • η) u v) ∧
      ∀ g : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzian g →
        (∀ u v, 0 < gram η u v → c (biv u v) ^ 2 = gram g u v) →
        g = c (Pi.single 3 1) • η := by
  have hL : IsLorentzian (c (Pi.single 3 1) • η) := isLorentzian_smul hc0 isLorentzian_eta
  have hA : ∀ u v, 0 < gram η u v → c (biv u v) ^ 2 = gram (c (Pi.single 3 1) • η) u v := by
    intro u v huv
    rw [count_area hc hh huv, gram_smul, mul_pow, Real.sq_sqrt huv.le]
  refine ⟨hL, hA, fun g hg H => ?_⟩
  refine LinkMetricField.lorentz_unique_exact (by norm_num) hL hg fun u v huv => ?_
  have huv' : 0 < gram η u v := by
    rw [gram_smul] at huv; exact pos_of_mul_pos_right huv (sq_nonneg _)
  rw [← H u v huv', hA u v huv']

/-- `g = Pᵀ η P` sends `g`-spacelike elements to `η`-spacelike ones by `C₂(P)`. -/
theorem spacelike_transport {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsUnit P.det)
    (b : Fin 6 → ℝ) : Spacelike (Pᵀ * η * P) b ↔ Spacelike η (compound P *ᵥ b) := by
  have hE : qf plE (compound P *ᵥ b) = P.det * qf plE b := by
    rw [qf_congr, plE_congr, qf_smul']
  have hC : qf (compound η) (compound P *ᵥ b) = qf (compound (Pᵀ * η * P)) b := by
    rw [qf_congr, compound_congr]
  unfold Spacelike
  rw [hE, hC, mul_eq_zero]
  simp [hP.ne_zero]

theorem compound_inv_cancel {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsUnit P.det) (b : Fin 6 → ℝ) :
    compound P⁻¹ *ᵥ (compound P *ᵥ b) = b := by
  rw [mulVec_mulVec, ← compound_mul, nonsing_inv_mul P hP, compound_one, one_mulVec]

theorem compound_cancel_inv {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsUnit P.det) (b : Fin 6 → ℝ) :
    compound P *ᵥ (compound P⁻¹ *ᵥ b) = b := by
  rw [mulVec_mulVec, ← compound_mul, mul_nonsing_inv P hP, compound_one, one_mulVec]

/-- **THEOREM** (the converse of Plücker for any Lorentzian `g`, spacelike case). -/
theorem spacelike_eq_biv_of {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g)
    {b : Fin 6 → ℝ} (hb : Spacelike g b) : ∃ u v, b = biv u v := by
  obtain ⟨P, hP, rfl⟩ := hg
  obtain ⟨u, v, H⟩ := spacelike_eq_biv ((spacelike_transport hP b).1 hb)
  refine ⟨P⁻¹ *ᵥ u, P⁻¹ *ᵥ v, ?_⟩
  rw [biv_mulVec, ← H, compound_inv_cancel hP]

/-- **THEOREM** (the count is the area of any Lorentzian `g` whose frames it does not record). If a
homogeneous count of `g`-spacelike elements records no frame of a Lorentzian `g`, then for one
`k`, `c(u ∧ v) = k √(gram_g(u, v))` on every `g`-spacelike surface element. -/
theorem count_area_of {c : (Fin 6 → ℝ) → ℝ} {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsLorentzian g) (hc : CountFrameBlind c g) (hh : Homogeneous g c) :
    ∃ k : ℝ, ∀ u v, 0 < gram g u v → c (biv u v) = k * √(gram g u v) := by
  obtain ⟨P, hP, rfl⟩ := hg
  have hPiP : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have hPPi : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  have hdet : P⁻¹.det * P.det = 1 := by rw [← det_mul, hPiP, det_one]
  set c' : (Fin 6 → ℝ) → ℝ := fun b => c (compound P⁻¹ *ᵥ b) with hc'
  have hsp : ∀ b, Spacelike η b → Spacelike (Pᵀ * η * P) (compound P⁻¹ *ᵥ b) := fun b hb =>
    (spacelike_transport hP _).2 (by rw [compound_cancel_inv hP]; exact hb)
  have hblind : BlindSix c' := by
    intro L hL b hb
    obtain ⟨hη, hd⟩ := stdFrames_lorentz hL
    have hpres : (P⁻¹ * L * P)ᵀ * (Pᵀ * η * P) * (P⁻¹ * L * P) = Pᵀ * η * P := by
      calc (P⁻¹ * L * P)ᵀ * (Pᵀ * η * P) * (P⁻¹ * L * P)
          = Pᵀ * (Lᵀ * ((P⁻¹)ᵀ * Pᵀ) * η * (P * P⁻¹) * L) * P := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = Pᵀ * η * P := by
            rw [show (P⁻¹)ᵀ * Pᵀ = 1 by rw [← transpose_mul, hPPi, transpose_one], hPPi,
              Matrix.mul_one, Matrix.mul_one, hη]
    have hdL : (P⁻¹ * L * P).det = 1 := by rw [det_mul, det_mul, hd, mul_one, hdet]
    have key := hc (P⁻¹ * L * P) hpres hdL _ (hsp b hb)
    simp only [hc']
    rw [← key, mulVec_mulVec, mulVec_mulVec, ← compound_mul, ← compound_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, hPPi, Matrix.mul_one]
  have hhom : Homogeneous η c' := by
    intro s b hb hs
    simp only [hc']
    rw [mulVec_smul, hh s _ (hsp b hb) hs]
  refine ⟨c' (Pi.single 3 1), fun u v huv => ?_⟩
  rw [gram_congr] at huv ⊢
  have := count_area hblind hhom huv
  simp only [hc'] at this
  rw [← this, ← biv_mulVec, mulVec_mulVec, mulVec_mulVec, hPiP, one_mulVec, one_mulVec]

/-- AQ's tilt law for a count, on the elements it counts: the plane on a slice vector `u` and the
tilted `w + s e₀`, when spacelike (`gram_h(u, w) − s² N² h(u, u) > 0`), has squared count
`gram_h(u, w) − s² N² h(u, u)`. -/
def TiltLawCount (c : (Fin 6 → ℝ) → ℝ) (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (u w : Fin 3 → ℝ) (s : ℝ), 0 < AreaMetric.gram h u w - s ^ 2 * N ^ 2 * (u ⬝ᵥ h *ᵥ u) →
    c (biv (Fin.cons 0 u) (Fin.cons s w)) ^ 2 =
      AreaMetric.gram h u w - s ^ 2 * N ^ 2 * (u ⬝ᵥ h *ᵥ u)

/-- **THEOREM** (every spacelike element contains a slice direction). A homogeneous count whose
square is the squared area of a symmetric `g` on spacelike planes through a slice direction has
that square on every `g`-spacelike surface element. -/
theorem sq_of_slice {c : (Fin 6 → ℝ) → ℝ} {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm)
    (hh : Homogeneous g c)
    (H : ∀ (u w : Fin 3 → ℝ) (s : ℝ), 0 < gram g (Fin.cons 0 u) (Fin.cons s w) →
      c (biv (Fin.cons 0 u) (Fin.cons s w)) ^ 2 = gram g (Fin.cons 0 u) (Fin.cons s w))
    {u v : Fin 4 → ℝ} (huv : 0 < gram g u v) : c (biv u v) ^ 2 = gram g u v := by
  have slice : ∀ x y : Fin 4 → ℝ, x 0 = 0 → 0 < gram g x y → c (biv x y) ^ 2 = gram g x y := by
    intro x y hx hxy
    have ex : x = Fin.cons 0 (Fin.tail x) := by rw [← hx, Fin.cons_self_tail]
    have ey : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [ex, ey] at hxy ⊢; exact H _ _ _ hxy
  by_cases hu : u 0 = 0
  · exact slice u v hu huv
  · have hb : biv u v = (u 0)⁻¹ • biv (v 0 • u - u 0 • v) u := by
      rw [biv_comb, smul_smul, inv_mul_cancel₀ hu, one_smul]
    have hx : (v 0 • u - u 0 • v) 0 = 0 := by simp; ring
    have hgx : gram g (v 0 • u - u 0 • v) u = (u 0) ^ 2 * gram g u v := by
      rw [gram_eq_compound hg, gram_eq_compound hg, biv_comb]
      exact BlindIsotropy.qf_smul _ _ _
    have hpos : 0 < gram g (v 0 • u - u 0 • v) u := by
      rw [hgx]; exact mul_pos (pow_pos (abs_pos.2 hu) 2 |>.trans_eq (sq_abs _)) huv
    have hsp := (spacelike_biv_iff hg _ _).2 hpos
    rw [hb, hh _ _ hsp (inv_ne_zero hu), mul_pow, slice _ _ hx hpos, hgx, sq_abs, inv_pow]
    field_simp

/-- **THEOREM** (AQ's `tiltLaw_iff_frameBlind` with the input removed). For `N ≠ 0`, positive-definite
`h` and a nonnegative homogeneous count of the spacelike elements of `g = −N² dx⁰² + h`: the tilt
law on spacelike elements holds exactly when the count records no frame of `g` and reads `h` on
the slice. -/
theorem tiltLawCount_iff_frameBlind {c : (Fin 6 → ℝ) → ℝ} {N : ℝ} (hN : N ≠ 0)
    {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef)
    (hc0 : ∀ b, Spacelike (LapseRate.assemble N h) b → 0 ≤ c b)
    (hhom : Homogeneous (LapseRate.assemble N h) c) :
    TiltLawCount c N h ↔ CountFrameBlind c (LapseRate.assemble N h) ∧
      ∀ u w : Fin 3 → ℝ, 0 < AreaMetric.gram h u w →
        c (biv (Fin.cons 0 u) (Fin.cons 0 w)) ^ 2 = AreaMetric.gram h u w := by
  have hs : h.IsSymm := by simpa [IsSymm, IsHermitian] using hh.1
  have hgs := LapseRate.assemble_symm (N := N) hs
  have hL := LapseRate.isLorentzian_assemble hN hh
  constructor
  · intro H
    have hsq : ∀ u v, 0 < gram (LapseRate.assemble N h) u v →
        c (biv u v) ^ 2 = gram (LapseRate.assemble N h) u v := fun u v huv =>
      sq_of_slice hgs hhom (fun u w s hp => by
        rw [LapseRate.tilted_gram N h hs] at hp ⊢; exact H u w s hp) huv
    refine ⟨?_, fun u w hp => ?_⟩
    · intro L hLg hd b hb
      obtain ⟨u, v, rfl⟩ := spacelike_eq_biv_of hL hb
      have hb' := spacelike_map hLg hd hb
      rw [← biv_mulVec] at hb' ⊢
      have p1 := (spacelike_biv_iff hgs _ _).1 hb
      have p2 := (spacelike_biv_iff hgs _ _).1 hb'
      have e1 := hsq _ _ p1
      have e2 := hsq _ _ p2
      have hq : gram (LapseRate.assemble N h) (L *ᵥ u) (L *ᵥ v) =
          gram (LapseRate.assemble N h) u v := by
        rw [← gram_congr, hLg]
      rw [hq] at e2
      have n1 := hc0 _ hb
      have n2 := hc0 _ hb'
      nlinarith [sq_nonneg (c (biv (L *ᵥ u) (L *ᵥ v)) - c (biv u v)),
        sq_nonneg (c (biv (L *ᵥ u) (L *ᵥ v)) + c (biv u v))]
    · have := H u w 0 (by simpa using hp)
      simpa using this
  · rintro ⟨hfb, hslice⟩
    obtain ⟨k, hk⟩ := count_area_of hL hfb hhom
    have hk2 : k ^ 2 = 1 := by
      have p := gram3_pos hh
      have p' : 0 < gram (LapseRate.assemble N h) (Fin.cons 0 (Pi.single 0 1))
          (Fin.cons 0 (Pi.single 1 1)) := by rw [LapseRate.slice_gram]; exact p
      have h1 := hslice _ _ p
      rw [hk _ _ p', mul_pow, Real.sq_sqrt p'.le, LapseRate.slice_gram] at h1
      have : (k ^ 2 - 1) * AreaMetric.gram h (Pi.single 0 1) (Pi.single 1 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · linarith
      · linarith
    intro u w s hp
    rw [← LapseRate.tilted_gram N h hs] at hp ⊢
    rw [hk _ _ hp, mul_pow, hk2, one_mul, Real.sq_sqrt hp.le]

/-- **THEOREM** (the slice fixes the scale, for a count). If a homogeneous count records no frame of a
static Lorentzian `−N² dx⁰² + h'` and its squares on the crossed slice elements (`u × w ≠ 0`) are the
squared areas of a positive-definite `h`, then for one `N' > 0` the squared count of every spacelike
surface element is its squared area for `−N'² dx⁰² + h`; that metric is Lorentzian, the only
Lorentzian metric with these squared counts on these elements, and the count obeys the tilt law with
lapse `N'`. -/
theorem slice_frame_count {c : (Fin 6 → ℝ) → ℝ} {N : ℝ} (hN : N ≠ 0)
    {h h' : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) (hh' : h'.PosDef)
    (hfb : CountFrameBlind c (LapseRate.assemble N h'))
    (hhom : Homogeneous (LapseRate.assemble N h') c)
    (hslice : ∀ u w : Fin 3 → ℝ, u ⨯₃ w ≠ 0 →
      c (biv (Fin.cons 0 u) (Fin.cons 0 w)) ^ 2 = AreaMetric.gram h u w) :
    ∃ N' : ℝ, 0 < N' ∧ IsLorentzian (LapseRate.assemble N' h) ∧
      (∀ u v, 0 < gram (LapseRate.assemble N' h) u v →
        c (biv u v) ^ 2 = gram (LapseRate.assemble N' h) u v) ∧
      (∀ g : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzian g →
        (∀ u v, 0 < gram (LapseRate.assemble N' h) u v → c (biv u v) ^ 2 = gram g u v) →
        g = LapseRate.assemble N' h) ∧
      TiltLawCount c N' h := by
  have hs : h.IsSymm := by simpa [IsSymm, IsHermitian] using hh.1
  have hs' : h'.IsSymm := by simpa [IsSymm, IsHermitian] using hh'.1
  have hg's := LapseRate.assemble_symm (N := N) hs'
  obtain ⟨k, hk⟩ := count_area_of (LapseRate.isLorentzian_assemble hN hh') hfb hhom
  set Q : Matrix (Fin 6) (Fin 6) ℝ := k ^ 2 • compound (LapseRate.assemble N h') with hQdef
  have hQ : Q.IsSymm := by
    unfold IsSymm; rw [hQdef, transpose_smul, (compound_symm hg's).eq]
  have hQfb : FrameBlind Q (LapseRate.assemble N h') := by
    have := frameBlind_of_form (LapseRate.assemble N h') (k ^ 2) 0
    rwa [zero_smul, add_zero] at this
  have hqQ : ∀ u v, qf Q (biv u v) = k ^ 2 * gram (LapseRate.assemble N h') u v := by
    intro u v; rw [hQdef, qf_smul', gram_eq_compound hg's]
  have hsliceQ : ∀ u w : Fin 3 → ℝ,
      qf Q (biv (Fin.cons 0 u) (Fin.cons 0 w)) = AreaMetric.gram h u w := by
    intro u w
    rw [hqQ, LapseRate.slice_gram]
    by_cases hx : u ⨯₃ w = 0
    · rw [AreaMetric.gram_eq_adjugate hs, AreaMetric.gram_eq_adjugate hs', hx]; simp
    · have hp : 0 < AreaMetric.gram h' u w := by
        rw [AreaMetric.gram_eq_adjugate hs']
        exact (AreaMetric.adjugate_posDef hh').dotProduct_mulVec_pos hx
      have hp' : 0 < gram (LapseRate.assemble N h') (Fin.cons 0 u) (Fin.cons 0 w) := by
        rw [LapseRate.slice_gram]; exact hp
      rw [← hslice u w hx, hk _ _ hp', mul_pow, Real.sq_sqrt hp'.le, LapseRate.slice_gram]
  obtain ⟨N', hN', hL, hQA, -⟩ := slice_frame_metric hQ hN hh hh' hQfb hsliceQ
  have csq : ∀ u v, 0 < gram (LapseRate.assemble N' h) u v →
      c (biv u v) ^ 2 = gram (LapseRate.assemble N' h) u v := by
    intro u v hp
    rw [← hQA, hqQ] at hp ⊢
    have hp' : 0 < gram (LapseRate.assemble N h') u v := by
      by_contra hle
      nlinarith [sq_nonneg k, not_lt.1 hle]
    rw [hk _ _ hp', mul_pow, Real.sq_sqrt hp'.le]
  refine ⟨N', hN', hL, csq, fun g hg H => ?_, fun u w s hp => ?_⟩
  · exact LinkMetricField.lorentz_unique_exact (by norm_num) hL hg fun u v hp => by
      rw [← H u v hp, csq u v hp]
  · rw [← LapseRate.tilted_gram N' h hs] at hp ⊢
    exact csq _ _ hp

/-- **THEOREM** (the `3 + 1` statement joined to AI, with AQ's input removed). Let the exchange in the
slice `x⁰ = 0` cross every surface and record no direction (AI's `DirectionBlind`), let a homogeneous
count of spacelike elements read the slice's link counts on crossed slice elements, and let it record
no frame of some static Lorentzian `−N² dx⁰² + h'`. Then the slice's link counts are the areas of a
positive-definite `h`, every spacelike surface element has the squared count of its squared area
for `−N'² dx⁰² + h` with one `N' > 0`, that metric is the only Lorentzian one with these counts, and
the count obeys the tilt law with lapse `N'`. -/
theorem blind_links_count {μ : MeasureTheory.Measure (Fin 3 → ℝ)}
    (hpos : ∀ x, x ≠ 0 → 0 < LinkCrofton.linkCount μ x) (hb : BlindIsotropy.DirectionBlind μ)
    {c : (Fin 6 → ℝ) → ℝ} {N : ℝ} (hN : N ≠ 0) {h' : Matrix (Fin 3) (Fin 3) ℝ} (hh' : h'.PosDef)
    (hfb : CountFrameBlind c (LapseRate.assemble N h'))
    (hhom : Homogeneous (LapseRate.assemble N h') c)
    (hslice : ∀ u w : Fin 3 → ℝ, u ⨯₃ w ≠ 0 →
      c (biv (Fin.cons 0 u) (Fin.cons 0 w)) = LinkCrofton.linkCount μ (u ⨯₃ w)) :
    ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧
      (∀ u w, AreaMetric.gram h u w = LinkCrofton.linkCount μ (u ⨯₃ w) ^ 2) ∧
      ∃ N' : ℝ, 0 < N' ∧ IsLorentzian (LapseRate.assemble N' h) ∧
        (∀ u v, 0 < gram (LapseRate.assemble N' h) u v →
          c (biv u v) ^ 2 = gram (LapseRate.assemble N' h) u v) ∧
        (∀ g : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzian g →
          (∀ u v, 0 < gram (LapseRate.assemble N' h) u v → c (biv u v) ^ 2 = gram g u v) →
          g = LapseRate.assemble N' h) ∧
        TiltLawCount c N' h := by
  obtain ⟨h, hh, hA⟩ := BlindIsotropy.blind_links_metric hpos hb
  exact ⟨h, hh, hA, slice_frame_count hN hh hh' hfb hhom fun u w hx => by rw [hslice u w hx, hA]⟩

end Discharge

/-! ## §5 Homogeneity from additivity -/

section Additive

/-- A count is additive along each ray of spacelike elements: the element `(s + t) b` is made of the
disjoint pieces `s b` and `t b` in the same plane, and counts of disjoint pieces add. -/
def RayAdditive (c : (Fin 6 → ℝ) → ℝ) : Prop :=
  ∀ b, Spacelike η b → ∀ s t : ℝ, 0 < s → 0 < t → c ((s + t) • b) = c (s • b) + c (t • b)

/-- **THEOREM** (Cauchy, nonnegative form). A function on the positive reals that is nonnegative and
additive is linear. -/
theorem cauchy_pos {f : ℝ → ℝ} (hf0 : ∀ s, 0 < s → 0 ≤ f s)
    (hadd : ∀ s t, 0 < s → 0 < t → f (s + t) = f s + f t) {s : ℝ} (hs : 0 < s) :
    f s = s * f 1 := by
  have mono : ∀ x y, 0 < x → x ≤ y → f x ≤ f y := by
    intro x y hx hxy
    rcases hxy.lt_or_eq with h | h
    · have := hadd x (y - x) hx (by linarith)
      rw [add_sub_cancel] at this
      linarith [hf0 (y - x) (by linarith)]
    · rw [h]
  have nat : ∀ n : ℕ, ∀ x, 0 < x → f ((n + 1) * x) = (n + 1) * f x := by
    intro n
    induction n with
    | zero => intro x _; simp
    | succ n ih =>
      intro x hx
      push_cast
      rw [show ((n : ℝ) + 1 + 1) * x = (n + 1) * x + x by ring,
        hadd _ _ (by positivity) hx, ih x hx]
      ring
  have f1 : 0 ≤ f 1 := hf0 1 one_pos
  have fs : 0 ≤ f s := hf0 s hs
  have bound : ∀ n : ℕ, |f s - s * f 1| * (n + 1) ≤ f 1 := by
    intro n
    set m := ⌊((n : ℝ) + 1) * s⌋₊ with hm
    have hm1 : (m : ℝ) ≤ (n + 1) * s := Nat.floor_le (by positivity)
    have hm2 : ((n : ℝ) + 1) * s < m + 1 := Nat.lt_floor_add_one _
    have up : (n + 1) * f s ≤ (m + 1) * f 1 := by
      rw [← nat n s hs]
      have := nat m 1 one_pos
      rw [mul_one] at this
      rw [← this]
      exact mono _ _ (by positivity) hm2.le
    have low : (m : ℝ) * f 1 ≤ (n + 1) * f s := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
      · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have := nat k 1 one_pos
        rw [mul_one] at this
        rw [hk]; push_cast
        rw [← this, ← nat n s hs]
        exact mono _ _ (by positivity) (by rw [hk] at hm1; push_cast at hm1; exact hm1)
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← abs_of_pos hn, ← abs_mul, abs_le]
    have a1 := mul_le_mul_of_nonneg_right hm1 f1
    have a2 := mul_le_mul_of_nonneg_right hm2.le f1
    constructor <;> nlinarith
  by_contra hne
  have hd : 0 < |f s - s * f 1| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / |f s - s * f 1|)
  have := bound n
  rw [div_lt_iff₀ hd] at hn
  nlinarith

/-- **THEOREM** (additivity gives homogeneity). A nonnegative count of spacelike elements that the
six families leave unchanged and that is additive along rays is homogeneous: `c (s b) = |s| c b`.
Positive `s` is Cauchy's equation; negative `s` is orientation, which frame-blindness supplies
(`b` and `−b` lie on one orbit). -/
theorem homogeneous_of_additive {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c)
    (h0 : ∀ b, Spacelike η b → 0 ≤ c b) (hadd : RayAdditive c) : Homogeneous η c := by
  intro s b hb hs
  have pos : ∀ t : ℝ, 0 < t → c (t • b) = t * c b := by
    intro t ht
    have := cauchy_pos (f := fun t => c (t • b)) (fun t ht => h0 _ (spacelike_smul hb ht.ne'))
      (fun s t hs ht => hadd b hb s t hs ht) ht
    simpa using this
  have hneg : ∀ x, Spacelike η x → c (-x) = c x := by
    intro x hx
    have hx' : Spacelike η (-x) := by
      simpa using spacelike_smul hx (s := -1) (by norm_num)
    have hq : qf etaC (-x) = qf etaC x := by
      rw [show -x = (-1 : ℝ) • x by simp, BlindIsotropy.qf_smul]; norm_num
    rw [count_eq_orbit hc hx', count_eq_orbit hc hx, hq]
  rcases hs.lt_or_gt with hlt | hgt
  · rw [show s • b = -((-s) • b) by simp, hneg _ (spacelike_smul hb (by linarith : -s ≠ 0)),
      pos _ (by linarith), abs_of_neg hlt]
  · rw [pos _ hgt, abs_of_pos hgt]

/-- **THEOREM 2′ (the count from frame-blindness and additivity).** A nonnegative count of
spacelike elements that the six families leave unchanged and that is additive along rays is
`c(e₂ ∧ e₃) · √(|m|² − |e|²)`. -/
theorem count_eq_of_additive {c : (Fin 6 → ℝ) → ℝ} (hc : BlindSix c)
    (h0 : ∀ b, Spacelike η b → 0 ≤ c b) (hadd : RayAdditive c) {b : Fin 6 → ℝ}
    (hb : Spacelike η b) : c b = c (Pi.single 3 1) * √(qf etaC b) :=
  count_eq hc (homogeneous_of_additive hc h0 hadd) hb

end Additive

/-! ## §6 Sharpness: frame-blindness without additivity -/

section Sharp

/-- **THEOREM** (any function of the Lorentzian squared area records no frame). For every `f`,
`b ↦ f(C(η)(b))` records no frame of `η`. -/
theorem fun_frameBlind (f : ℝ → ℝ) : CountFrameBlind (fun b => f (qf etaC b)) η := by
  intro L hL _ b _
  exact congrArg f (qf_compound_map hL b)

/-- **THEOREM 4 (sharpness).** The count `c(b) = C(η)(b) = |m|² − |e|²` is positive on spacelike
elements and records no frame, and it is not homogeneous: `c(2 e₂ ∧ e₃) = 4 ≠ 2 = 2 c(e₂ ∧ e₃)`.
So it is no multiple of `√(|m|² − |e|²)`: additivity is needed for theorem 2. -/
theorem sharp :
    CountFrameBlind (fun b => qf etaC b) η ∧ (∀ b, Spacelike η b → 0 < qf etaC b) ∧
      ¬ Homogeneous η (fun b => qf etaC b) ∧
      ¬ ∃ k : ℝ, ∀ b, Spacelike η b → qf etaC b = k * √(qf etaC b) := by
  have h2 : qf etaC ((2 : ℝ) • Pi.single 3 1) = 4 := by
    rw [BlindIsotropy.qf_smul, qf_etaC_single3]; norm_num
  refine ⟨fun_frameBlind id, fun b hb => hb.2, fun H => ?_, fun ⟨k, hk⟩ => ?_⟩
  · have := H 2 _ spacelike_single3 (by norm_num)
    simp only at this
    rw [h2, qf_etaC_single3] at this; norm_num at this
  · have a1 := hk _ spacelike_single3
    have a2 := hk _ (spacelike_smul spacelike_single3 (s := 2) (by norm_num))
    rw [qf_etaC_single3, Real.sqrt_one, mul_one] at a1
    rw [h2, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), ← a1] at a2
    norm_num at a2

/-- **THEOREM** (frame-blindness is needed too). The count `|m|` (the Euclidean norm of the part of
the element in the slice) is homogeneous and is no multiple of `√(|m|² − |e|²)`: at
`b = (0, 1, 0, 2, 0, 0)` it is `2`, while the area is `√3`. -/
theorem blindness_needed :
    Homogeneous η (fun b => √(b 3 ^ 2 + b 4 ^ 2 + b 5 ^ 2)) ∧
      ¬ ∃ k : ℝ, ∀ b, Spacelike η b → √(b 3 ^ 2 + b 4 ^ 2 + b 5 ^ 2) = k * √(qf etaC b) := by
  refine ⟨fun s b _ _ => ?_, fun ⟨k, hk⟩ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (s * b 3) ^ 2 + (s * b 4) ^ 2 + (s * b 5) ^ 2 = s ^ 2 * (b 3 ^ 2 + b 4 ^ 2 + b 5 ^ 2)
      by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]
  · have a1 := hk _ spacelike_single3
    rw [qf_etaC_single3] at a1
    simp at a1
    set b : Fin 6 → ℝ := ![0, 1, 0, 2, 0, 0]
    have hb : Spacelike η b := by rw [spacelike_eta_iff]; simp [b]
    have a2 := hk b hb
    rw [qf_etaC, ← a1] at a2
    simp [b] at a2
    norm_num at a2
    have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith

end Sharp

end Unification.RegistrationCore.SpacelikeOrbit

#print axioms Unification.RegistrationCore.SpacelikeOrbit.spacelike_eta_iff
#print axioms Unification.RegistrationCore.SpacelikeOrbit.spacelike_biv_iff
#print axioms Unification.RegistrationCore.SpacelikeOrbit.single3_eq
#print axioms Unification.RegistrationCore.SpacelikeOrbit.spacelike_single3
#print axioms Unification.RegistrationCore.SpacelikeOrbit.qf_etaC_single3
#print axioms Unification.RegistrationCore.SpacelikeOrbit.frames_lorentz
#print axioms Unification.RegistrationCore.SpacelikeOrbit.mem_frames
#print axioms Unification.RegistrationCore.SpacelikeOrbit.qf_compound_map
#print axioms Unification.RegistrationCore.SpacelikeOrbit.qf_plE_map
#print axioms Unification.RegistrationCore.SpacelikeOrbit.spacelike_map
#print axioms Unification.RegistrationCore.SpacelikeOrbit.spacelike_smul
#print axioms Unification.RegistrationCore.SpacelikeOrbit.rot1_act
#print axioms Unification.RegistrationCore.SpacelikeOrbit.rot3_act
#print axioms Unification.RegistrationCore.SpacelikeOrbit.boost3_act
#print axioms Unification.RegistrationCore.SpacelikeOrbit.rot3_pi_reverses
#print axioms Unification.RegistrationCore.SpacelikeOrbit.angle
#print axioms Unification.RegistrationCore.SpacelikeOrbit.boost_angle
#print axioms Unification.RegistrationCore.SpacelikeOrbit.rotate_m
#print axioms Unification.RegistrationCore.SpacelikeOrbit.boost_e
#print axioms Unification.RegistrationCore.SpacelikeOrbit.orbit
#print axioms Unification.RegistrationCore.SpacelikeOrbit.spacelike_eq_biv
#print axioms Unification.RegistrationCore.SpacelikeOrbit.blindSix_of_frameBlind
#print axioms Unification.RegistrationCore.SpacelikeOrbit.blind_frames
#print axioms Unification.RegistrationCore.SpacelikeOrbit.count_neg_single3
#print axioms Unification.RegistrationCore.SpacelikeOrbit.count_eq_orbit
#print axioms Unification.RegistrationCore.SpacelikeOrbit.count_eq
#print axioms Unification.RegistrationCore.SpacelikeOrbit.count_sq
#print axioms Unification.RegistrationCore.SpacelikeOrbit.count_area
#print axioms Unification.RegistrationCore.SpacelikeOrbit.count_metric
#print axioms Unification.RegistrationCore.SpacelikeOrbit.spacelike_transport
#print axioms Unification.RegistrationCore.SpacelikeOrbit.compound_inv_cancel
#print axioms Unification.RegistrationCore.SpacelikeOrbit.compound_cancel_inv
#print axioms Unification.RegistrationCore.SpacelikeOrbit.spacelike_eq_biv_of
#print axioms Unification.RegistrationCore.SpacelikeOrbit.count_area_of
#print axioms Unification.RegistrationCore.SpacelikeOrbit.sq_of_slice
#print axioms Unification.RegistrationCore.SpacelikeOrbit.tiltLawCount_iff_frameBlind
#print axioms Unification.RegistrationCore.SpacelikeOrbit.slice_frame_count
#print axioms Unification.RegistrationCore.SpacelikeOrbit.blind_links_count
#print axioms Unification.RegistrationCore.SpacelikeOrbit.cauchy_pos
#print axioms Unification.RegistrationCore.SpacelikeOrbit.homogeneous_of_additive
#print axioms Unification.RegistrationCore.SpacelikeOrbit.count_eq_of_additive
#print axioms Unification.RegistrationCore.SpacelikeOrbit.fun_frameBlind
#print axioms Unification.RegistrationCore.SpacelikeOrbit.sharp
#print axioms Unification.RegistrationCore.SpacelikeOrbit.blindness_needed
