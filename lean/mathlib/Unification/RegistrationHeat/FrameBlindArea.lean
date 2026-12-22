import Mathlib
import Unification.RegistrationHeat.AreaMetricLorentz
import Unification.RegistrationHeat.LapseRate
import Unification.RegistrationHeat.BlindIsotropy
import Unification.RegistrationHeat.LinkMetricField

/-!
# Areas that record no frame, in `3 + 1` (section AQ of `docs/archive/REGISTRATION_HEAT_LOG.md`)

Section AI proved that an exchange that records no direction counts areas as one positive-definite
metric does (`BlindIsotropy.blind_iff_metric`), that a quadratic form on vectors that records no
frame is the Lorentz form (`lorentz_of_transitive`), and the area version with time only in
`2 + 1` (`area_form_2p1`). Here is the area version in `3 + 1`, joined to W's slice counts and to
AB's tilt law.

A surface element through a point is a simple bivector `b = u ∧ v` with coordinates
`(b₀₁, b₀₂, b₀₃, b₂₃, b₃₁, b₁₂)` (`AreaMetricLorentz.biv`): the electric part
`e = (b₀₁, b₀₂, b₀₃)` and the magnetic part `m = (b₂₃, b₃₁, b₁₂)`. A linear map `Λ` acts on
bivectors by its second compound `C₂(Λ)` (`biv_mulVec`: `Λu ∧ Λv = C₂(Λ)(u ∧ v)`; as
antisymmetric matrices, `wedge_mulVec`: `B ↦ Λ B Λᵀ`).

Known mathematics, formalised here: the quadratic forms on `Λ²ℝ⁴` unchanged by the Lorentz maps of
determinant `1` are spanned by the induced form `C(η)` and the Plücker (volume) pairing `E`; these
are the two invariants `|m|² − |e|²` and `e · m` of a field strength.

**§1 Objects.**
* `etaC = C₂(η)`; `qf_etaC`: `C(η)(b) = −|e|² + |m|²`; `gram_eta_biv`: it is the Lorentzian
  squared area of `u ∧ v` (spacelike positive, the convention of `gram_eta3`).
* `qf_plE`: `E(b) = 2 e · m`; `plE_simple`: `E` vanishes on every simple bivector (Plücker).
  Only this direction is proved; that `E(b) = 0` forces `b` simple is not used.
* `compound_mul`, `compound_transpose`, `compound_one` (Cauchy–Binet for `2 × 2` minors);
  `compound_congr`: `C₂(Λ)ᵀ C₂(g) C₂(Λ) = C₂(Λᵀ g Λ)`; `plE_congr`: `C₂(Λ)ᵀ E C₂(Λ) = det Λ · E`.

**§2 Invariant forms.**
* `invariant_of_three` (THEOREM): a symmetric `Q` on bivectors unchanged by three maps, the
  rotations by `π/2` about `x¹` and `x²` and the boost of rapidity `ln 2` along `x¹`, is
  `Q = Q₃₃ C(η) + Q₀₃ E`. The two rotations leave `α₁|e|² + α₂|m|² + α₃ e·m`; the boost mixes `e`
  and `m` and forces `α₁ = −α₂`.
* `invariant_forms` (THEOREM): the same for `Q` unchanged by the six one-parameter families
  `stdFrames` (boosts along the three axes at every rapidity, rotations about them at every
  angle). `frameBlind_of_form` (THEOREM, converse): `α C₂(g) + β E` is unchanged by every map of
  determinant `1` that preserves `g`. `frameBlind_eta_iff`: unchanged by the six families ⇔
  unchanged by every Lorentz map of determinant `1` ⇔ `Q = α C(η) + β E`.

**§3 Areas.**
* `frame_blind_area` (THEOREM): if the squared area of every surface element is a quadratic form
  `Q` in its bivector and `Q` records no frame, every squared area is `Q(e₂ ∧ e₃)` times the
  Lorentzian squared area: the `β E` part never shows on a surface element.
  `frame_blind_metric`: with `Q(e₂ ∧ e₃) > 0` the areas are those of `√Q(e₂ ∧ e₃) · η`, a
  Lorentzian metric, and of no other Lorentzian metric.
* `frame_blind_area_of` (THEOREM): the same for the frames of any Lorentzian `g` (`FrameBlind Q g`):
  every squared area is `α · gram g`.
* `slice_frame_metric` (THEOREM): if `Q` records no frame of a static `−N² dx⁰² + h'` and reads a
  positive-definite `h` on the slice `x⁰ = 0`, every squared area is that of `−N'² dx⁰² + h` for
  one `N' > 0`, the only Lorentzian metric with these areas. The slice fixes `h` and the scale;
  the frames fix the rest.
* `blind_links_frame_blind` (THEOREM, the `3 + 1` statement joined to AI): a slice exchange that
  crosses every surface and records no direction, read by a `Q` that records no frame, gives
  areas that are those of exactly one Lorentzian metric `−N'² dx⁰² + h`, `h` the slice's blind
  metric, and AB's tilt law with lapse `N'`.

**§4 AB's tilt law.**
* `TiltLaw Q N h`: the plane on a slice vector `u` and the tilted `w + s e₀` has squared count
  `gram_h(u, w) − s² N² h(u, u)` (AB's `tilted_gram`).
* `agree_of_slice`, `tiltLaw_iff` (THEOREMS): every 2-plane contains a slice direction, so the tilt
  law on such planes is the Lorentzian area of `−N² dx⁰² + h` on every surface element.
* `tiltLaw_iff_frameBlind` (THEOREM): for `N ≠ 0` and positive-definite `h`, **AB's tilt law ⇔
  the area form records no frame of `−N² dx⁰² + h` and reads `h` on the slice.**
* `tilted_unit_count`: under the tilt law, `1 − s² N²` for `h`-orthonormal `u, w`.

INPUT (named, not a structure): the squared count of a surface element is a quadratic form `Q` in
its bivector. Within a slice this is a theorem of AI (a seminorm count that records no direction is
quadratic, `blind_iff_metric`); for time-tilted elements it is the hypothesis `Q` of every theorem
here.
-/

namespace Unification.RegistrationCore.FrameBlindArea

open Matrix Unification.Jacobson
open Unification.RegistrationCore.AreaMetricLorentz
open Unification.RegistrationCore.BlindIsotropy (qf)

/-! ## §1 Objects -/

section Objects

/-- The induced area form of `η`: the second compound of the Minkowski matrix. -/
def etaC : Matrix (Fin 6) (Fin 6) ℝ := compound (minkowskiMatrix 4)

theorem minkowski4_symm : (minkowskiMatrix 4 : Matrix (Fin 4) (Fin 4) ℝ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiMatrix]

/-- **THEOREM**. `C(η) = diag(−1, −1, −1, 1, 1, 1)`. -/
theorem etaC_eq : etaC = diagonal ![-1, -1, -1, 1, 1, 1] := by
  ext A B; fin_cases A <;> fin_cases B <;> simp [etaC, compound, pairs, minkowskiMatrix]

/-- **THEOREM**. `C(η)(b) = −|e|² + |m|²`. -/
theorem qf_etaC (b : Fin 6 → ℝ) :
    qf etaC b = -(b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) + (b 3 ^ 2 + b 4 ^ 2 + b 5 ^ 2) := by
  rw [etaC_eq]
  simp [qf, dotProduct, mulVec, diagonal, Fin.sum_univ_succ]
  ring

/-- **THEOREM**. `E(b) = 2 e · m`. -/
theorem qf_plE (b : Fin 6 → ℝ) : qf plE b = 2 * (b 0 * b 3 + b 1 * b 4 + b 2 * b 5) := by
  simp [qf, dotProduct, mulVec, plE, Fin.sum_univ_succ]
  ring

/-- **THEOREM**. The Lorentzian squared area of `u ∧ v` is `C(η)` of its bivector. -/
theorem gram_eta_biv (u v : Fin 4 → ℝ) :
    gram (minkowskiMatrix 4) u v = qf etaC (biv u v) :=
  gram_eq_compound minkowski4_symm u v

/-- **THEOREM** (Plücker). `E` vanishes on every simple bivector. -/
theorem plE_simple (u v : Fin 4 → ℝ) : qf plE (biv u v) = 0 := plucker_biv u v

/-- **THEOREM**. The coordinates of `biv` are the entries of the antisymmetric matrix `u ∧ v`. -/
theorem biv_eq_wedge (u v : Fin 4 → ℝ) (A : Fin 6) :
    biv u v A = wedge u v (pairs A).1 (pairs A).2 := by
  fin_cases A <;> simp [biv, wedge, pairs]

/-- **THEOREM** (the action on bivectors as antisymmetric matrices). `Λu ∧ Λv = Λ (u ∧ v) Λᵀ`. -/
theorem wedge_mulVec (L : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    wedge (L *ᵥ u) (L *ᵥ v) = L * wedge u v * Lᵀ := by
  ext i j
  simp only [wedge, mulVec, dotProduct, Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  ring

/-- **THEOREM** (the same in coordinates). `Λu ∧ Λv = C₂(Λ)(u ∧ v)`. -/
theorem biv_mulVec (L : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    biv (L *ᵥ u) (L *ᵥ v) = compound L *ᵥ biv u v := by
  ext I
  fin_cases I <;> simp [biv, compound, pairs, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 4000000 in
/-- **THEOREM** (Cauchy–Binet for `2 × 2` minors). `C₂(AB) = C₂(A) C₂(B)`. -/
theorem compound_mul (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    compound (A * B) = compound A * compound B := by
  ext I J
  simp only [compound, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases I <;> fin_cases J <;> simp [pairs] <;> ring

theorem compound_transpose (A : Matrix (Fin 4) (Fin 4) ℝ) :
    compound Aᵀ = (compound A)ᵀ := by
  ext I J
  fin_cases I <;> fin_cases J <;> simp [compound, pairs] <;> ring

theorem compound_one : compound (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
  ext I J
  fin_cases I <;> fin_cases J <;> simp [compound, pairs, Matrix.one_apply]

/-- **THEOREM**. `C₂(Λ)ᵀ C₂(g) C₂(Λ) = C₂(Λᵀ g Λ)`. -/
theorem compound_congr (L g : Matrix (Fin 4) (Fin 4) ℝ) :
    (compound L)ᵀ * compound g * compound L = compound (Lᵀ * g * L) := by
  rw [compound_mul, compound_mul, compound_transpose]

set_option maxHeartbeats 4000000 in
/-- **THEOREM**. `C₂(Λ)ᵀ E C₂(Λ) = det Λ · E`: the Plücker pairing is the volume form. -/
theorem plE_congr (L : Matrix (Fin 4) (Fin 4) ℝ) :
    (compound L)ᵀ * plE * compound L = L.det • plE := by
  rw [det4]
  ext I J
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases I <;> fin_cases J <;> simp [compound, pairs, plE] <;> ring

/-- `qf Q (M b) = qf (Mᵀ Q M) b`. -/
theorem qf_congr {n : ℕ} (Q M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    qf Q (M *ᵥ b) = qf (Mᵀ * Q * M) b := by
  simp only [qf]
  rw [← mulVec_mulVec, dotProduct_mulVec (M *ᵥ b), dotProduct_mulVec b, ← mulVec_transpose,
    ← mulVec_transpose, transpose_mul, transpose_transpose, ← mulVec_mulVec]

theorem qf_add {n : ℕ} (Q Q' : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    qf (Q + Q') b = qf Q b + qf Q' b := by
  simp [qf, add_mulVec, dotProduct_add]

theorem qf_smul' {n : ℕ} (c : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    qf (c • Q) b = c * qf Q b := by
  simp [qf, smul_mulVec, dotProduct_smul]

/-- Two symmetric matrices with the same quadratic form are equal. -/
theorem eq_of_qf {n : ℕ} {Q Q' : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) (hQ' : Q'.IsSymm)
    (H : ∀ b, qf Q b = qf Q' b) : Q = Q' := by
  have key : ∀ a b, a ⬝ᵥ Q *ᵥ b = a ⬝ᵥ Q' *ᵥ b := by
    intro a b
    have h1 := H (a + b)
    have h2 := H a
    have h3 := H b
    have sQ : b ⬝ᵥ Q *ᵥ a = a ⬝ᵥ Q *ᵥ b := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
    have sQ' : b ⬝ᵥ Q' *ᵥ a = a ⬝ᵥ Q' *ᵥ b := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQ'.eq, dotProduct_comm]
    simp only [qf, mulVec_add, dotProduct_add, add_dotProduct] at h1 h2 h3
    linarith
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  simpa [mulVec, dotProduct, Pi.single_apply] using this

theorem congr_symm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (M : Matrix (Fin n) (Fin n) ℝ) : (Mᵀ * Q * M).IsSymm := by
  unfold IsSymm; rw [transpose_mul, transpose_mul, transpose_transpose, hQ.eq, Matrix.mul_assoc]

/-- An invariant quadratic form gives a matrix identity. -/
theorem invariant_eq {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (H : ∀ b, qf Q (M *ᵥ b) = qf Q b) : Mᵀ * Q * M = Q :=
  eq_of_qf (congr_symm hQ M) hQ fun b => by rw [← qf_congr, H]

theorem etaC_symm : etaC.IsSymm := compound_symm minkowski4_symm

end Objects

/-! ## §2 Invariant forms -/

section Invariant

/-- The boost of rapidity `φ` along `x¹`. -/
noncomputable def boost1 (φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh φ, Real.sinh φ, 0, 0; Real.sinh φ, Real.cosh φ, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The boost of rapidity `φ` along `x²`. -/
noncomputable def boost2 (φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh φ, 0, Real.sinh φ, 0; 0, 1, 0, 0; Real.sinh φ, 0, Real.cosh φ, 0; 0, 0, 0, 1]

/-- The boost of rapidity `φ` along `x³`. -/
noncomputable def boost3 (φ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh φ, 0, 0, Real.sinh φ; 0, 1, 0, 0; 0, 0, 1, 0; Real.sinh φ, 0, 0, Real.cosh φ]

/-- The rotation by `θ` about `x¹` (in the `23`-plane). -/
noncomputable def rot1 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, Real.cos θ, -Real.sin θ; 0, 0, Real.sin θ, Real.cos θ]

/-- The rotation by `θ` about `x²` (in the `31`-plane). -/
noncomputable def rot2 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, Real.cos θ, 0, Real.sin θ; 0, 0, 1, 0; 0, -Real.sin θ, 0, Real.cos θ]

/-- The rotation by `θ` about `x³` (in the `12`-plane). -/
noncomputable def rot3 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, Real.cos θ, -Real.sin θ, 0; 0, Real.sin θ, Real.cos θ, 0; 0, 0, 0, 1]

/-- The six one-parameter families: boosts along the three axes at every rapidity and rotations
about them at every angle. -/
noncomputable def stdFrames : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  Set.range boost1 ∪ Set.range boost2 ∪ Set.range boost3 ∪
    Set.range rot1 ∪ Set.range rot2 ∪ Set.range rot3

/-- A form on bivectors records no frame of `g`: every map of determinant `1` preserving `g`
preserves it. -/
def FrameBlind (Q : Matrix (Fin 6) (Fin 6) ℝ) (g : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * g * L = g → L.det = 1 →
    ∀ b, qf Q (compound L *ᵥ b) = qf Q b

/-- **THEOREM**. Every member of the six families preserves `η` and has determinant `1`. -/
theorem stdFrames_lorentz {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : L ∈ stdFrames) :
    Lᵀ * minkowskiMatrix 4 * L = minkowskiMatrix 4 ∧ L.det = 1 := by
  simp only [stdFrames, Set.mem_union, Set.mem_range] at hL
  rcases hL with ((((⟨φ, rfl⟩ | ⟨φ, rfl⟩) | ⟨φ, rfl⟩) | ⟨θ, rfl⟩) | ⟨θ, rfl⟩) | ⟨θ, rfl⟩
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | (rw [det4]; simp [boost1, boost2, boost3, rot1, rot2, rot3];
        first | nlinarith [Real.cosh_sq_sub_sinh_sq φ] | nlinarith [Real.cos_sq_add_sin_sq θ])
    | (ext i j; fin_cases i <;> fin_cases j <;>
        simp [boost1, boost2, boost3, rot1, rot2, rot3, minkowskiMatrix, Matrix.mul_apply,
          Fin.sum_univ_succ] <;>
        first | nlinarith [Real.cosh_sq_sub_sinh_sq φ] | nlinarith [Real.cos_sq_add_sin_sq θ])

def R1 : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
def R2 : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0]
noncomputable def B1 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![5/4, 3/4, 0, 0; 3/4, 5/4, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem rot1_half : rot1 (Real.pi / 2) = R1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot1, R1]

theorem rot2_half : rot2 (Real.pi / 2) = R2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2, R2]

theorem boost1_log2 : boost1 (Real.log 2) = B1 := by
  have hc : Real.cosh (Real.log 2) = 5 / 4 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hs : Real.sinh (Real.log 2) = 3 / 4 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp [boost1, B1, hc, hs]

def CR1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 1, 0]
def CR2 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0;
    0, 0, 0, -1, 0, 0]
noncomputable def CB1 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 0, 0, 0, 0; 0, 5/4, 0, 0, 0, 3/4; 0, 0, 5/4, 0, -3/4, 0; 0, 0, 0, 1, 0, 0;
    0, 0, -3/4, 0, 5/4, 0; 0, 3/4, 0, 0, 0, 5/4]

theorem compound_R1 : compound R1 = CR1 := by
  ext A B; fin_cases A <;> fin_cases B <;> simp [compound, pairs, R1, CR1]
theorem compound_R2 : compound R2 = CR2 := by
  ext A B; fin_cases A <;> fin_cases B <;> simp [compound, pairs, R2, CR2]
theorem compound_B1 : compound B1 = CB1 := by
  ext A B; fin_cases A <;> fin_cases B <;> simp [compound, pairs, B1, CB1] <;> norm_num

set_option maxHeartbeats 4000000 in
/-- The linear algebra behind `invariant_of_three`. -/
theorem invariant_core {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm)
    (h1 : CR1ᵀ * Q * CR1 = Q)
    (h2 : CR2ᵀ * Q * CR2 = Q)
    (h3 : CB1ᵀ * Q * CB1 = Q) :
    Q = Q 3 3 • etaC + Q 0 3 • plE := by
  have s : ∀ A B, Q B A = Q A B := fun A B => by simpa using congrFun (congrFun hQ A) B
  have q1_00 := congrFun (congrFun h1 0) 0
  have q1_01 := congrFun (congrFun h1 0) 1
  have q1_02 := congrFun (congrFun h1 0) 2
  have q1_03 := congrFun (congrFun h1 0) 3
  have q1_04 := congrFun (congrFun h1 0) 4
  have q1_05 := congrFun (congrFun h1 0) 5
  have q1_11 := congrFun (congrFun h1 1) 1
  have q1_12 := congrFun (congrFun h1 1) 2
  have q1_13 := congrFun (congrFun h1 1) 3
  have q1_14 := congrFun (congrFun h1 1) 4
  have q1_15 := congrFun (congrFun h1 1) 5
  have q1_22 := congrFun (congrFun h1 2) 2
  have q1_23 := congrFun (congrFun h1 2) 3
  have q1_24 := congrFun (congrFun h1 2) 4
  have q1_25 := congrFun (congrFun h1 2) 5
  have q1_33 := congrFun (congrFun h1 3) 3
  have q1_34 := congrFun (congrFun h1 3) 4
  have q1_35 := congrFun (congrFun h1 3) 5
  have q1_44 := congrFun (congrFun h1 4) 4
  have q1_45 := congrFun (congrFun h1 4) 5
  have q1_55 := congrFun (congrFun h1 5) 5
  have q2_00 := congrFun (congrFun h2 0) 0
  have q2_01 := congrFun (congrFun h2 0) 1
  have q2_02 := congrFun (congrFun h2 0) 2
  have q2_03 := congrFun (congrFun h2 0) 3
  have q2_04 := congrFun (congrFun h2 0) 4
  have q2_05 := congrFun (congrFun h2 0) 5
  have q2_11 := congrFun (congrFun h2 1) 1
  have q2_12 := congrFun (congrFun h2 1) 2
  have q2_13 := congrFun (congrFun h2 1) 3
  have q2_14 := congrFun (congrFun h2 1) 4
  have q2_15 := congrFun (congrFun h2 1) 5
  have q2_22 := congrFun (congrFun h2 2) 2
  have q2_23 := congrFun (congrFun h2 2) 3
  have q2_24 := congrFun (congrFun h2 2) 4
  have q2_25 := congrFun (congrFun h2 2) 5
  have q2_33 := congrFun (congrFun h2 3) 3
  have q2_34 := congrFun (congrFun h2 3) 4
  have q2_35 := congrFun (congrFun h2 3) 5
  have q2_44 := congrFun (congrFun h2 4) 4
  have q2_45 := congrFun (congrFun h2 4) 5
  have q2_55 := congrFun (congrFun h2 5) 5
  have q3_00 := congrFun (congrFun h3 0) 0
  have q3_01 := congrFun (congrFun h3 0) 1
  have q3_02 := congrFun (congrFun h3 0) 2
  have q3_03 := congrFun (congrFun h3 0) 3
  have q3_04 := congrFun (congrFun h3 0) 4
  have q3_05 := congrFun (congrFun h3 0) 5
  have q3_11 := congrFun (congrFun h3 1) 1
  have q3_12 := congrFun (congrFun h3 1) 2
  have q3_13 := congrFun (congrFun h3 1) 3
  have q3_14 := congrFun (congrFun h3 1) 4
  have q3_15 := congrFun (congrFun h3 1) 5
  have q3_22 := congrFun (congrFun h3 2) 2
  have q3_23 := congrFun (congrFun h3 2) 3
  have q3_24 := congrFun (congrFun h3 2) 4
  have q3_25 := congrFun (congrFun h3 2) 5
  have q3_33 := congrFun (congrFun h3 3) 3
  have q3_34 := congrFun (congrFun h3 3) 4
  have q3_35 := congrFun (congrFun h3 3) 5
  have q3_44 := congrFun (congrFun h3 4) 4
  have q3_45 := congrFun (congrFun h3 4) 5
  have q3_55 := congrFun (congrFun h3 5) 5
  clear h1 h2 h3
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, transpose_apply, CR1, CR2,
    CB1, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at *
  norm_num at *
  simp only [s 1 0, s 2 0, s 3 0, s 4 0, s 5 0, s 2 1, s 3 1, s 4 1, s 5 1, s 3 2, s 4 2, s 5 2,
    s 4 3, s 5 3, s 5 4] at *
  ext A B
  fin_cases A <;> fin_cases B <;>
    simp [etaC, compound, pairs, plE, minkowskiMatrix, s 1 0, s 2 0, s 3 0, s 4 0, s 5 0, s 2 1,
      s 3 1, s 4 1, s 5 1, s 3 2, s 4 2, s 5 2, s 4 3, s 5 3, s 5 4] <;>
    linarith

/-- **THEOREM** (three maps suffice). A symmetric form on bivectors unchanged by the rotations by
`π/2` about `x¹` and `x²` and the boost of rapidity `ln 2` along `x¹` is `Q₃₃ C(η) + Q₀₃ E`. -/
theorem invariant_of_three {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm)
    (h1 : ∀ b, qf Q (compound R1 *ᵥ b) = qf Q b) (h2 : ∀ b, qf Q (compound R2 *ᵥ b) = qf Q b)
    (h3 : ∀ b, qf Q (compound B1 *ᵥ b) = qf Q b) : Q = Q 3 3 • etaC + Q 0 3 • plE := by
  rw [compound_R1] at h1; rw [compound_R2] at h2; rw [compound_B1] at h3
  exact invariant_core hQ (invariant_eq hQ h1) (invariant_eq hQ h2) (invariant_eq hQ h3)

/-- **THEOREM** (the converse, any `g`). `α C₂(g) + β E` records no frame of `g`. -/
theorem frameBlind_of_form (g : Matrix (Fin 4) (Fin 4) ℝ) (α β : ℝ) :
    FrameBlind (α • compound g + β • plE) g := by
  intro L hL hdet b
  rw [qf_congr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, compound_congr, hL, plE_congr, hdet, one_smul]

/-- **THEOREM** (invariant forms on bivectors, `3 + 1`). A symmetric form on bivectors unchanged
by the six one-parameter families of boosts and rotations is `α C(η) + β E`. -/
theorem invariant_forms {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm)
    (hinv : ∀ L ∈ stdFrames, ∀ b, qf Q (compound L *ᵥ b) = qf Q b) :
    Q = Q 3 3 • etaC + Q 0 3 • plE := by
  refine invariant_of_three hQ ?_ ?_ ?_
  · rw [← rot1_half]; exact hinv _ (by simp [stdFrames])
  · rw [← rot2_half]; exact hinv _ (by simp [stdFrames])
  · rw [← boost1_log2]; exact hinv _ (by simp [stdFrames])

/-- **THEOREM**. For a symmetric form on bivectors the following agree: unchanged by the six
families; unchanged by every Lorentz map of determinant `1` (`FrameBlind Q η`);
`α C(η) + β E`. -/
theorem frameBlind_eta_iff {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm) :
    ((∀ L ∈ stdFrames, ∀ b, qf Q (compound L *ᵥ b) = qf Q b) ↔ FrameBlind Q (minkowskiMatrix 4))
    ∧ (FrameBlind Q (minkowskiMatrix 4) ↔ ∃ α β : ℝ, Q = α • etaC + β • plE) := by
  have h3 : (∃ α β : ℝ, Q = α • etaC + β • plE) → FrameBlind Q (minkowskiMatrix 4) := by
    rintro ⟨α, β, rfl⟩; exact frameBlind_of_form _ α β
  have h1 : (∀ L ∈ stdFrames, ∀ b, qf Q (compound L *ᵥ b) = qf Q b) →
      ∃ α β : ℝ, Q = α • etaC + β • plE := fun H => ⟨_, _, invariant_forms hQ H⟩
  have h2 : FrameBlind Q (minkowskiMatrix 4) →
      ∀ L ∈ stdFrames, ∀ b, qf Q (compound L *ᵥ b) = qf Q b := fun H L hL =>
    H L (stdFrames_lorentz hL).1 (stdFrames_lorentz hL).2
  exact ⟨⟨fun H => h3 (h1 H), h2⟩, ⟨fun H => h1 (h2 H), h3⟩⟩

end Invariant

/-! ## §3 Areas -/

section Areas

theorem biv_e23 : biv (e 2) (e 3) = Pi.single 3 1 := by
  ext A; fin_cases A <;> simp [biv]

theorem qf_single {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    qf Q (Pi.single i 1) = Q i i := by
  simp [qf, mulVec, dotProduct, Pi.single_apply]

/-- **THEOREM** (areas that record no frame, `3 + 1`). If the squared area of every surface element
is a symmetric quadratic form `Q` in its bivector and `Q` is unchanged by the six families of
boosts and rotations, every squared area is the squared area of the unit `23`-plane times the
Lorentzian squared area. -/
theorem frame_blind_area {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm)
    (hinv : ∀ L ∈ stdFrames, ∀ b, qf Q (compound L *ᵥ b) = qf Q b) (u v : Fin 4 → ℝ) :
    qf Q (biv u v) = qf Q (biv (e 2) (e 3)) * gram (minkowskiMatrix 4) u v := by
  have H := invariant_forms hQ hinv
  rw [biv_e23, qf_single, gram_eta_biv]
  conv_lhs => rw [H]
  rw [qf_add, qf_smul', qf_smul', plE_simple, mul_zero, add_zero]

theorem isLorentzian_smul {c : ℝ} (hc : 0 < c) {g : Matrix (Fin 4) (Fin 4) ℝ}
    (hg : IsLorentzian g) : IsLorentzian (c • g) := by
  obtain ⟨P, hP, rfl⟩ := hg
  refine ⟨Real.sqrt c • P, ?_, ?_⟩
  · rw [det_smul]
    exact (IsUnit.mk0 _ (pow_ne_zero _ (Real.sqrt_pos.2 hc).ne')).mul hP
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Real.mul_self_sqrt hc.le]

theorem isLorentzian_eta : IsLorentzian (minkowskiMatrix 4 : Matrix (Fin 4) (Fin 4) ℝ) :=
  ⟨1, by simp, by simp⟩

/-- **THEOREM** (one Lorentzian metric). With the unit `23`-plane crossed (`Q(e₂ ∧ e₃) > 0`), the
areas of a frame-blind area form are those of `√Q(e₂ ∧ e₃) · η`, which is Lorentzian, and of no
other Lorentzian metric. -/
theorem frame_blind_metric {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm)
    (hinv : ∀ L ∈ stdFrames, ∀ b, qf Q (compound L *ᵥ b) = qf Q b)
    (hα : 0 < qf Q (biv (e 2) (e 3))) :
    IsLorentzian (Real.sqrt (qf Q (biv (e 2) (e 3))) • minkowskiMatrix 4) ∧
      (∀ u v, qf Q (biv u v) =
        gram (Real.sqrt (qf Q (biv (e 2) (e 3))) • minkowskiMatrix 4) u v) ∧
      ∀ g : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzian g → (∀ u v, qf Q (biv u v) = gram g u v) →
        g = Real.sqrt (qf Q (biv (e 2) (e 3))) • minkowskiMatrix 4 := by
  have hL := isLorentzian_smul (Real.sqrt_pos.2 hα) isLorentzian_eta
  have hA : ∀ u v, qf Q (biv u v) =
      gram (Real.sqrt (qf Q (biv (e 2) (e 3))) • minkowskiMatrix 4) u v := fun u v => by
    rw [gram_smul, Real.sq_sqrt hα.le, frame_blind_area hQ hinv]
  refine ⟨hL, hA, fun g hg H => ?_⟩
  exact LinkMetricField.lorentz_unique_exact (by norm_num) hL hg fun u v _ => by rw [← H, hA]

/-- **THEOREM** (the frames of any Lorentzian metric). If `Q` records no frame of a Lorentzian `g`,
every squared area is one constant times the squared area of `g`. -/
theorem frame_blind_area_of {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm)
    {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : IsLorentzian g) (hfb : FrameBlind Q g) :
    ∃ α : ℝ, ∀ u v, qf Q (biv u v) = α * gram g u v := by
  obtain ⟨P, hP, rfl⟩ := hg
  have hPiP : P⁻¹ * P = 1 := nonsing_inv_mul P hP
  have hPPi : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  have hdet : P⁻¹.det * P.det = 1 := by rw [← det_mul, hPiP, det_one]
  have hT : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← transpose_mul, hPiP, transpose_one]
  set Q' := (compound P⁻¹)ᵀ * Q * compound P⁻¹ with hQ'def
  have hQ' : Q'.IsSymm := congr_symm hQ _
  have hinv : ∀ L ∈ stdFrames, ∀ b, qf Q' (compound L *ᵥ b) = qf Q' b := by
    intro L hL b
    obtain ⟨hη, hd⟩ := stdFrames_lorentz hL
    have hpres : (P⁻¹ * L * P)ᵀ * (Pᵀ * minkowskiMatrix 4 * P) * (P⁻¹ * L * P) =
        Pᵀ * minkowskiMatrix 4 * P := by
      calc (P⁻¹ * L * P)ᵀ * (Pᵀ * minkowskiMatrix 4 * P) * (P⁻¹ * L * P)
          = Pᵀ * (Lᵀ * ((P⁻¹)ᵀ * Pᵀ) * minkowskiMatrix 4 * (P * P⁻¹) * L) * P := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = Pᵀ * minkowskiMatrix 4 * P := by
            rw [show (P⁻¹)ᵀ * Pᵀ = 1 by rw [← transpose_mul, hPPi, transpose_one], hPPi,
              Matrix.mul_one, Matrix.mul_one, hη]
    have hdL : (P⁻¹ * L * P).det = 1 := by
      rw [det_mul, det_mul, hd, mul_one, hdet]
    have key := hfb (P⁻¹ * L * P) hpres hdL (compound P⁻¹ *ᵥ b)
    rw [mulVec_mulVec, ← compound_mul, Matrix.mul_assoc, Matrix.mul_assoc, hPPi, Matrix.mul_one]
      at key
    rw [hQ'def, ← qf_congr, ← qf_congr, mulVec_mulVec, ← compound_mul, key]
  have H := invariant_forms hQ' hinv
  refine ⟨Q' 3 3, fun u v => ?_⟩
  have hb : biv u v = compound P⁻¹ *ᵥ biv (P *ᵥ u) (P *ᵥ v) := by
    rw [biv_mulVec, mulVec_mulVec, ← compound_mul, hPiP, compound_one, one_mulVec]
  rw [hb, qf_congr, gram_congr, gram_eta_biv, ← hQ'def]
  conv_lhs => rw [H]
  rw [qf_add, qf_smul', qf_smul', plE_simple, mul_zero, add_zero]

/-! ### The slice and the frames together -/

open LapseRate in
theorem assemble_abs (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : assemble |N| h = assemble N h := by
  simp [assemble, sq_abs]

open LapseRate in
theorem smul_assemble {c : ℝ} (hc : 0 ≤ c) (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) :
    c • assemble N h = assemble (Real.sqrt c * N) (c • h) := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩ <;>
  simp [mul_pow, Real.sq_sqrt hc]

theorem gram3_smul (c : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    AreaMetric.gram (c • g) u v = c ^ 2 * AreaMetric.gram g u v := by
  simp only [AreaMetric.gram, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring

/-- **THEOREM**. A positive-definite `h` gives the unit `12`-plane of the slice a positive area. -/
theorem gram3_pos {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) :
    0 < AreaMetric.gram h (Pi.single 0 1) (Pi.single 1 1) := by
  have hs : h.IsSymm := by simpa [IsSymm, IsHermitian] using hh.1
  rw [AreaMetric.gram_eq_adjugate hs]
  have hx : (Pi.single 0 1 : Fin 3 → ℝ) ⨯₃ Pi.single 1 1 ≠ 0 := by
    intro h0; have := congrFun h0 2; simp [cross_apply] at this
  simpa using (AreaMetric.adjugate_posDef hh).dotProduct_mulVec_pos hx

/-- **THEOREM** (the slice fixes the scale). If `Q` records no frame of a static Lorentzian
`−N² dx⁰² + h'` and its counts on the slice `x⁰ = 0` are the areas of a positive-definite `h`,
then every squared area is that of `−N'² dx⁰² + h` for one `N' > 0`; that metric is Lorentzian
and is the only Lorentzian metric with these areas. -/
theorem slice_frame_metric {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm) {N : ℝ} (hN : N ≠ 0)
    {h h' : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) (hh' : h'.PosDef)
    (hfb : FrameBlind Q (LapseRate.assemble N h'))
    (hslice : ∀ u w : Fin 3 → ℝ,
      qf Q (biv (Fin.cons 0 u) (Fin.cons 0 w)) = AreaMetric.gram h u w) :
    ∃ N' : ℝ, 0 < N' ∧ IsLorentzian (LapseRate.assemble N' h) ∧
      (∀ u v, qf Q (biv u v) = gram (LapseRate.assemble N' h) u v) ∧
      ∀ g : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzian g → (∀ u v, qf Q (biv u v) = gram g u v) →
        g = LapseRate.assemble N' h := by
  obtain ⟨α, hα⟩ := frame_blind_area_of hQ (LapseRate.isLorentzian_assemble hN hh') hfb
  have hs : ∀ u w : Fin 3 → ℝ, α * AreaMetric.gram h' u w = AreaMetric.gram h u w := by
    intro u w; rw [← hslice, hα, LapseRate.slice_gram]
  have hαpos : 0 < α := by
    have h1 := hs (Pi.single 0 1) (Pi.single 1 1)
    have p1 := gram3_pos hh
    have p2 := gram3_pos hh'
    by_contra hle
    have hle' := not_lt.1 hle
    nlinarith
  set c := Real.sqrt α with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 hαpos
  have hc2 : c ^ 2 = α := Real.sq_sqrt hαpos.le
  have hhc : h = c • h' := by
    refine AreaMetric.metric_of_areas_unique hh (hh'.smul hcpos) fun u w => ?_
    rw [gram3_smul, hc2, hs]
  refine ⟨Real.sqrt c * |N|, mul_pos (Real.sqrt_pos.2 hcpos) (abs_pos.2 hN), ?_⟩
  have hmet : LapseRate.assemble (Real.sqrt c * |N|) h = c • LapseRate.assemble N h' := by
    rw [hhc, smul_assemble hcpos.le]; simp [LapseRate.assemble, mul_pow, sq_abs]
  have hL : IsLorentzian (LapseRate.assemble (Real.sqrt c * |N|) h) :=
    LapseRate.isLorentzian_assemble (mul_pos (Real.sqrt_pos.2 hcpos) (abs_pos.2 hN)).ne' hh
  have hA : ∀ u v, qf Q (biv u v) = gram (LapseRate.assemble (Real.sqrt c * |N|) h) u v := by
    intro u v; rw [hmet, gram_smul, hc2, hα]
  refine ⟨hL, hA, fun g hg H => ?_⟩
  exact LinkMetricField.lorentz_unique_exact (by norm_num) hL hg fun u v _ => by rw [← H, hA]

end Areas

/-! ## §4 AB's tilt law -/

section Tilt

/-- AB's tilt law for an area form: the plane on a slice vector `u` and the tilted vector
`w + s e₀` has squared count `gram_h(u, w) − s² N² h(u, u)` (`LapseRate.tilted_gram`). -/
def TiltLaw (Q : Matrix (Fin 6) (Fin 6) ℝ) (N : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (u w : Fin 3 → ℝ) (s : ℝ), qf Q (biv (Fin.cons 0 u) (Fin.cons s w)) =
    AreaMetric.gram h u w - s ^ 2 * N ^ 2 * (u ⬝ᵥ h *ᵥ u)

theorem biv_comb (u v : Fin 4 → ℝ) : biv (v 0 • u - u 0 • v) u = u 0 • biv u v := by
  ext A; fin_cases A <;> simp [biv] <;> ring

/-- **THEOREM** (every surface element contains a slice direction). Two quadratic forms on
bivectors that agree on every `u ∧ v` with `u⁰ = 0` agree on every simple bivector. -/
theorem agree_of_slice {Q Q' : Matrix (Fin 6) (Fin 6) ℝ}
    (H : ∀ (u w : Fin 3 → ℝ) (s : ℝ),
      qf Q (biv (Fin.cons 0 u) (Fin.cons s w)) = qf Q' (biv (Fin.cons 0 u) (Fin.cons s w)))
    (u v : Fin 4 → ℝ) : qf Q (biv u v) = qf Q' (biv u v) := by
  have slice : ∀ x y : Fin 4 → ℝ, x 0 = 0 → qf Q (biv x y) = qf Q' (biv x y) := by
    intro x y hx
    have ex : x = Fin.cons 0 (Fin.tail x) := by rw [← hx, Fin.cons_self_tail]
    have ey : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
    rw [ex, ey]; exact H _ _ _
  by_cases hu : u 0 = 0
  · exact slice u v hu
  · have hb : biv u v = (u 0)⁻¹ • biv (v 0 • u - u 0 • v) u := by
      rw [biv_comb, smul_smul, inv_mul_cancel₀ hu, one_smul]
    have hx : (v 0 • u - u 0 • v) 0 = 0 := by simp; ring
    rw [hb, BlindIsotropy.qf_smul, BlindIsotropy.qf_smul, slice _ _ hx]

/-- **THEOREM** (the tilt law is the Lorentzian area). For symmetric `h`, AB's tilt law on every
plane through a slice direction is the statement that every surface element has the squared area
of `−N² dx⁰² + h`. -/
theorem tiltLaw_iff {Q : Matrix (Fin 6) (Fin 6) ℝ} {N : ℝ} {h : Matrix (Fin 3) (Fin 3) ℝ}
    (hh : h.IsSymm) :
    TiltLaw Q N h ↔ ∀ u v, qf Q (biv u v) = gram (LapseRate.assemble N h) u v := by
  have hg := LapseRate.assemble_symm (N := N) hh
  constructor
  · intro H u v
    rw [gram_eq_compound hg]
    refine agree_of_slice (fun u w s => ?_) u v
    rw [H, ← LapseRate.tilted_gram N h hh]; exact gram_eq_compound hg _ _
  · intro H u w s
    rw [H, LapseRate.tilted_gram N h hh]

/-- **THEOREM** (AB's tilt law ⇔ no frame recorded). For `N ≠ 0` and positive-definite `h`, an area
form obeys AB's tilt law exactly when it records no frame of `−N² dx⁰² + h` and reads `h` on the
slice. -/
theorem tiltLaw_iff_frameBlind {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm) {N : ℝ}
    (hN : N ≠ 0) {h : Matrix (Fin 3) (Fin 3) ℝ} (hh : h.PosDef) :
    TiltLaw Q N h ↔ FrameBlind Q (LapseRate.assemble N h) ∧
      ∀ u w : Fin 3 → ℝ, qf Q (biv (Fin.cons 0 u) (Fin.cons 0 w)) = AreaMetric.gram h u w := by
  have hs : h.IsSymm := by simpa [IsSymm, IsHermitian] using hh.1
  have hg := LapseRate.assemble_symm (N := N) hs
  constructor
  · intro H
    refine ⟨?_, fun u w => by rw [H]; ring⟩
    have hA := (tiltLaw_iff hs).1 H
    have hD : (Q - compound (LapseRate.assemble N h)).IsSymm := by
      unfold IsSymm; rw [transpose_sub, hQ.eq, (compound_symm hg).eq]
    have h0 := quad_zero_on_simple hD fun u v => by
      rw [sub_mulVec, dotProduct_sub, ← qf, ← qf, hA, gram_eq_compound hg, sub_self]
    have hQe : Q = (1 : ℝ) • compound (LapseRate.assemble N h) +
        (Q - compound (LapseRate.assemble N h)) 0 3 • plE := by
      rw [one_smul, ← h0]; abel
    rw [hQe]; exact frameBlind_of_form _ _ _
  · rintro ⟨hfb, hslice⟩
    obtain ⟨α, hα⟩ := frame_blind_area_of hQ (LapseRate.isLorentzian_assemble hN hh) hfb
    have hα1 : α = 1 := by
      have h1 := hslice (Pi.single 0 1) (Pi.single 1 1)
      rw [hα, LapseRate.slice_gram] at h1
      have p := gram3_pos hh
      have : (α - 1) * AreaMetric.gram h (Pi.single 0 1) (Pi.single 1 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · linarith
      · linarith
    exact (tiltLaw_iff hs).2 fun u v => by rw [hα, hα1, one_mul]

/-- **THEOREM** (the unit tilted count). Under AB's tilt law the plane on `h`-orthonormal `u, w`
tilted by `s` has squared count `1 − s² N²` (zero exactly at `s N = ±1`, where the plane
contains a light direction: AB's `tilted_null_iff`). -/
theorem tilted_unit_count {Q : Matrix (Fin 6) (Fin 6) ℝ} {N : ℝ} {h : Matrix (Fin 3) (Fin 3) ℝ}
    (H : TiltLaw Q N h) (s : ℝ) {u w : Fin 3 → ℝ} (hu : u ⬝ᵥ h *ᵥ u = 1)
    (hw : w ⬝ᵥ h *ᵥ w = 1) (huw : u ⬝ᵥ h *ᵥ w = 0) :
    qf Q (biv (Fin.cons 0 u) (Fin.cons s w)) = 1 - s ^ 2 * N ^ 2 := by
  rw [H, AreaMetric.gram, hu, hw, huw]; ring

/-- **THEOREM** (the `3 + 1` statement, joined to AI). Let the exchange in the slice `x⁰ = 0` cross
every surface and record no direction (AI's `DirectionBlind`), let the area form `Q` read the
slice's link counts on slice planes, and let `Q` record no frame of some static Lorentzian
`−N² dx⁰² + h'`. Then the slice's link counts are the areas of a positive-definite `h`, every
surface element has the squared area of `−N'² dx⁰² + h` for one `N' > 0`, that metric is the
only Lorentzian metric with these areas, and AB's tilt law holds with lapse `N'`. -/
theorem blind_links_frame_blind {μ : MeasureTheory.Measure (Fin 3 → ℝ)}
    (hpos : ∀ x, x ≠ 0 → 0 < LinkCrofton.linkCount μ x) (hb : BlindIsotropy.DirectionBlind μ)
    {Q : Matrix (Fin 6) (Fin 6) ℝ} (hQ : Q.IsSymm) {N : ℝ} (hN : N ≠ 0)
    {h' : Matrix (Fin 3) (Fin 3) ℝ} (hh' : h'.PosDef)
    (hfb : FrameBlind Q (LapseRate.assemble N h'))
    (hslice : ∀ u w : Fin 3 → ℝ,
      qf Q (biv (Fin.cons 0 u) (Fin.cons 0 w)) = LinkCrofton.linkCount μ (u ⨯₃ w) ^ 2) :
    ∃ h : Matrix (Fin 3) (Fin 3) ℝ, h.PosDef ∧
      (∀ u w, AreaMetric.gram h u w = LinkCrofton.linkCount μ (u ⨯₃ w) ^ 2) ∧
      ∃ N' : ℝ, 0 < N' ∧ IsLorentzian (LapseRate.assemble N' h) ∧
        (∀ u v, qf Q (biv u v) = gram (LapseRate.assemble N' h) u v) ∧
        (∀ g : Matrix (Fin 4) (Fin 4) ℝ, IsLorentzian g →
          (∀ u v, qf Q (biv u v) = gram g u v) → g = LapseRate.assemble N' h) ∧
        TiltLaw Q N' h := by
  obtain ⟨h, hh, hA⟩ := BlindIsotropy.blind_links_metric hpos hb
  obtain ⟨N', hN', hL, hQA, huniq⟩ := slice_frame_metric hQ hN hh hh' hfb
    fun u w => by rw [hslice, hA]
  have hs : h.IsSymm := by simpa [IsSymm, IsHermitian] using hh.1
  exact ⟨h, hh, hA, N', hN', hL, hQA, huniq, (tiltLaw_iff hs).2 hQA⟩

end Tilt

end Unification.RegistrationCore.FrameBlindArea

#print axioms Unification.RegistrationCore.FrameBlindArea.minkowski4_symm
#print axioms Unification.RegistrationCore.FrameBlindArea.etaC_eq
#print axioms Unification.RegistrationCore.FrameBlindArea.qf_etaC
#print axioms Unification.RegistrationCore.FrameBlindArea.qf_plE
#print axioms Unification.RegistrationCore.FrameBlindArea.gram_eta_biv
#print axioms Unification.RegistrationCore.FrameBlindArea.plE_simple
#print axioms Unification.RegistrationCore.FrameBlindArea.biv_eq_wedge
#print axioms Unification.RegistrationCore.FrameBlindArea.wedge_mulVec
#print axioms Unification.RegistrationCore.FrameBlindArea.biv_mulVec
#print axioms Unification.RegistrationCore.FrameBlindArea.compound_mul
#print axioms Unification.RegistrationCore.FrameBlindArea.compound_transpose
#print axioms Unification.RegistrationCore.FrameBlindArea.compound_one
#print axioms Unification.RegistrationCore.FrameBlindArea.compound_congr
#print axioms Unification.RegistrationCore.FrameBlindArea.plE_congr
#print axioms Unification.RegistrationCore.FrameBlindArea.qf_congr
#print axioms Unification.RegistrationCore.FrameBlindArea.qf_add
#print axioms Unification.RegistrationCore.FrameBlindArea.qf_smul'
#print axioms Unification.RegistrationCore.FrameBlindArea.eq_of_qf
#print axioms Unification.RegistrationCore.FrameBlindArea.congr_symm
#print axioms Unification.RegistrationCore.FrameBlindArea.invariant_eq
#print axioms Unification.RegistrationCore.FrameBlindArea.etaC_symm
#print axioms Unification.RegistrationCore.FrameBlindArea.stdFrames_lorentz
#print axioms Unification.RegistrationCore.FrameBlindArea.rot1_half
#print axioms Unification.RegistrationCore.FrameBlindArea.rot2_half
#print axioms Unification.RegistrationCore.FrameBlindArea.boost1_log2
#print axioms Unification.RegistrationCore.FrameBlindArea.compound_R1
#print axioms Unification.RegistrationCore.FrameBlindArea.compound_R2
#print axioms Unification.RegistrationCore.FrameBlindArea.compound_B1
#print axioms Unification.RegistrationCore.FrameBlindArea.invariant_core
#print axioms Unification.RegistrationCore.FrameBlindArea.invariant_of_three
#print axioms Unification.RegistrationCore.FrameBlindArea.frameBlind_of_form
#print axioms Unification.RegistrationCore.FrameBlindArea.invariant_forms
#print axioms Unification.RegistrationCore.FrameBlindArea.frameBlind_eta_iff
#print axioms Unification.RegistrationCore.FrameBlindArea.biv_e23
#print axioms Unification.RegistrationCore.FrameBlindArea.qf_single
#print axioms Unification.RegistrationCore.FrameBlindArea.frame_blind_area
#print axioms Unification.RegistrationCore.FrameBlindArea.isLorentzian_smul
#print axioms Unification.RegistrationCore.FrameBlindArea.isLorentzian_eta
#print axioms Unification.RegistrationCore.FrameBlindArea.frame_blind_metric
#print axioms Unification.RegistrationCore.FrameBlindArea.frame_blind_area_of
#print axioms Unification.RegistrationCore.FrameBlindArea.assemble_abs
#print axioms Unification.RegistrationCore.FrameBlindArea.smul_assemble
#print axioms Unification.RegistrationCore.FrameBlindArea.gram3_smul
#print axioms Unification.RegistrationCore.FrameBlindArea.gram3_pos
#print axioms Unification.RegistrationCore.FrameBlindArea.slice_frame_metric
#print axioms Unification.RegistrationCore.FrameBlindArea.biv_comb
#print axioms Unification.RegistrationCore.FrameBlindArea.agree_of_slice
#print axioms Unification.RegistrationCore.FrameBlindArea.tiltLaw_iff
#print axioms Unification.RegistrationCore.FrameBlindArea.tiltLaw_iff_frameBlind
#print axioms Unification.RegistrationCore.FrameBlindArea.tilted_unit_count
#print axioms Unification.RegistrationCore.FrameBlindArea.blind_links_frame_blind
