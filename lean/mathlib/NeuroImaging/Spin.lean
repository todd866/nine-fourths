import NeuroImaging.Ontology
import Unification.Physlib.CanonicalEnsemble
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spin-1/2 Zeeman Physics, Larmor Precession, and Curie Magnetisation

Standard NMR/MRI single-spin and thermal-ensemble physics:
* Nuclear gyromagnetic ratio table (`Nucleus`, `nucleusSpec`) for `¹H`, `¹³C`, `²³Na`, `³¹P`,
  `¹⁹F`, and `¹²⁹Xe`, with exact rational `γ/(2π)` values in `MHz / T` for golden-vector checks.
* Larmor angular frequency `ω = γ B₀` (`larmorOmega`) and exact precession as rotation of the
  Bloch expectation vector (`precession_expectation_is_rotZ`).
* Thermal equilibrium polarisation from the two-level Boltzmann distribution
  (`Unification.Physlib.CanonicalEnsemble`), yielding `P = tanh(ħ γ B₀ / (2 k_B T))`
  (`boltzmann_polarisation_eq_tanh`), the sharp high-temperature bound
  `|tanh x - x| ≤ |x|³ / 3` (`tanh_high_temp_error`), and the Curie-law net magnetisation
  `M₀ ≈ n ħ² γ² B₀ / (4 k_B T)` with explicit error bound (`equilibriumM0_curie_error`).

## Whole–record ontology reading

* Free Larmor precession is unitary conjugation (`larmorUnitary`), preserving purity and having
  a two-sided CPTP inverse (`larmor_precession_is_reversible_whole`): precession is reversible
  evolution of the coherent whole, not record formation.
* Thermal equilibrium (`thermalEquilibriumDensity`) is diagonal in the Zeeman basis (zero
  transverse coherence), fixed by complete dephasing (`thermalEquilibrium_isDiag`): it is the
  incoherent baseline prior to RF excitation.

## Standard references

* R. K. Harris, E. D. Becker, S. M. Cabral de Menezes, R. Goodfellow, and P. Granger,
  *NMR nomenclature: Nuclear spin properties and conventions for chemical shifts (IUPAC
  Recommendations 2001)*, Pure Appl. Chem. 73(11), 1795–1818 (2001),
  DOI `10.1351/pac200173111795`.
* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN 978-0-471-72085-0, Ch. 1–2.
* M. H. Levitt, *Spin Dynamics: Basics of Nuclear Magnetic Resonance*, 2nd ed., Wiley (2008),
  ISBN 978-0-470-51117-6, Ch. 1–2, 11.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*,
  Academic Press / Elsevier (2004), ISBN 978-0-12-092861-3, Appendix I.
-/

namespace NeuroImaging.Spin

open Matrix
open Unification
open NeuroImaging.Ontology
open scoped BigOperators ComplexOrder

/-! ## 1. Three-dimensional magnetisation vectors and exact rotations -/

/-- A 3-component real magnetisation or Bloch vector `(M_x, M_y, M_z)`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Construct a `Vec3` from its `(x, y, z)` components. -/
def mkVec3 (x y z : ℝ) : Vec3 := ![x, y, z]

@[simp] theorem mkVec3_zero (x y z : ℝ) : mkVec3 x y z 0 = x := rfl
@[simp] theorem mkVec3_one (x y z : ℝ) : mkVec3 x y z 1 = y := rfl
@[simp] theorem mkVec3_two (x y z : ℝ) : mkVec3 x y z 2 = z := rfl

/-- Squared Euclidean norm `M_x² + M_y² + M_z²`. -/
def normSq3 (v : Vec3) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Squared transverse magnitude `M_x² + M_y²`. -/
def transverseNormSq (v : Vec3) : ℝ := v 0 ^ 2 + v 1 ^ 2

/-- Clockwise rotation about `+z` by angle `φ` (matching Larmor precession `dM/dt = γ M × B₀ ẑ`
for `φ = γ B₀ t`, i.e. `M_+(t) = M_+(0) exp(-i φ)`). -/
noncomputable def rotZ (φ : ℝ) (v : Vec3) : Vec3 :=
  mkVec3 (v 0 * Real.cos φ + v 1 * Real.sin φ)
         (-v 0 * Real.sin φ + v 1 * Real.cos φ)
         (v 2)

/-- Right-handed rotation about `+x` by flip angle `α` (sending `(0, 0, M₀)` to
`(0, -M₀ sin α, M₀ cos α)` or equivalently in the rotating frame under `B₁ x̂`). -/
noncomputable def rotX (α : ℝ) (v : Vec3) : Vec3 :=
  mkVec3 (v 0)
         (v 1 * Real.cos α - v 2 * Real.sin α)
         (v 1 * Real.sin α + v 2 * Real.cos α)

/-- Right-handed rotation about `+y` by flip angle `α` (sending `(0, 0, M₀)` to
`(M₀ sin α, 0, M₀ cos α)`). -/
noncomputable def rotY (α : ℝ) (v : Vec3) : Vec3 :=
  mkVec3 (v 0 * Real.cos α + v 2 * Real.sin α)
         (v 1)
         (-v 0 * Real.sin α + v 2 * Real.cos α)

theorem rotZ_zero (v : Vec3) : rotZ 0 v = v := by
  ext i
  fin_cases i <;> simp [rotZ, mkVec3]

theorem rotZ_add (φ₁ φ₂ : ℝ) (v : Vec3) : rotZ φ₂ (rotZ φ₁ v) = rotZ (φ₁ + φ₂) v := by
  ext i
  fin_cases i <;> simp [rotZ, mkVec3, Real.cos_add, Real.sin_add] <;> ring

theorem rotZ_preserves_transverseNormSq (φ : ℝ) (v : Vec3) :
    transverseNormSq (rotZ φ v) = transverseNormSq v := by
  unfold transverseNormSq rotZ mkVec3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc := Real.sin_sq_add_cos_sq φ
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem rotZ_preserves_normSq3 (φ : ℝ) (v : Vec3) : normSq3 (rotZ φ v) = normSq3 v := by
  unfold normSq3
  have ht := rotZ_preserves_transverseNormSq φ v
  unfold transverseNormSq at ht
  simp only [rotZ, mkVec3, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at ht ⊢
  linarith

theorem rotX_zero (v : Vec3) : rotX 0 v = v := by
  ext i
  fin_cases i <;> simp [rotX, mkVec3]

theorem rotX_add (α₁ α₂ : ℝ) (v : Vec3) : rotX α₂ (rotX α₁ v) = rotX (α₁ + α₂) v := by
  ext i
  fin_cases i <;> simp [rotX, mkVec3, Real.cos_add, Real.sin_add] <;> ring

theorem rotX_preserves_normSq3 (α : ℝ) (v : Vec3) : normSq3 (rotX α v) = normSq3 v := by
  unfold normSq3 rotX mkVec3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hsc := Real.sin_sq_add_cos_sq α
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

theorem rotY_zero (v : Vec3) : rotY 0 v = v := by
  ext i
  fin_cases i <;> simp [rotY, mkVec3]

theorem rotY_add (α₁ α₂ : ℝ) (v : Vec3) : rotY α₂ (rotY α₁ v) = rotY (α₁ + α₂) v := by
  ext i
  fin_cases i <;> simp [rotY, mkVec3, Real.cos_add, Real.sin_add] <;> ring

theorem rotY_preserves_normSq3 (α : ℝ) (v : Vec3) : normSq3 (rotY α v) = normSq3 v := by
  unfold normSq3 rotY mkVec3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hsc := Real.sin_sq_add_cos_sq α
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]

/-! ## 2. MRI-relevant nuclei and gyromagnetic ratio table -/

/-- Six standard NMR/MRI nuclei: `¹H`, `¹³C`, `²³Na`, `³¹P`, `¹⁹F`, and `¹²⁹Xe`. -/
inductive Nucleus : Type
  | H1
  | C13
  | Na23
  | P31
  | F19
  | Xe129
  deriving DecidableEq, Repr

/-- Tabulated nuclear spin parameters:
* `spinTwice` is `2I` (so `1` for spin-`1/2`, `3` for spin-`3/2`).
* `gammaBarMHzPerT` is the signed reduced gyromagnetic ratio `γ / (2π)` in `MHz / T`,
  cited from Harris et al. (IUPAC 2001) and Bernstein, King & Zhou (2004). -/
structure NucleusSpec where
  spinTwice : ℕ
  gammaBarMHzPerT : ℚ
  deriving DecidableEq, Repr

/-- Tabulated nuclear spin and gyromagnetic ratio `γ / (2π)` in `MHz / T`.
Sources: Harris et al. (2001), *Pure Appl. Chem.* 73(11):1795–1818; Bernstein, King & Zhou
(2004), Appendix I. Note that `²³Na` is quadrupolar (spin `3/2`) and `¹²⁹Xe` has a negative
magnetic moment (`γ < 0`). -/
def nucleusSpec : Nucleus → NucleusSpec
  | .H1    => ⟨1, 42577478 / 1000000⟩   -- 42.577478 MHz/T (spin 1/2)
  | .C13   => ⟨1, 107084 / 10000⟩       -- 10.7084   MHz/T (spin 1/2)
  | .Na23  => ⟨3, 11262 / 1000⟩         -- 11.262    MHz/T (spin 3/2)
  | .P31   => ⟨1, 17235 / 1000⟩         -- 17.235    MHz/T (spin 1/2)
  | .F19   => ⟨1, 40078 / 1000⟩         -- 40.078    MHz/T (spin 1/2)
  | .Xe129 => ⟨1, -11777 / 1000⟩        -- -11.777   MHz/T (spin 1/2)

/-- Reduced gyromagnetic ratio `γ / (2π)` in `MHz / T` as an exact rational. -/
def gammaBarMHzPerT (n : Nucleus) : ℚ := (nucleusSpec n).gammaBarMHzPerT

/-- Angular gyromagnetic ratio `γ = 2π (γ̄ · 10⁶)` in `rad / (s · T)`. -/
noncomputable def gammaRadPerST (n : Nucleus) : ℝ :=
  2 * Real.pi * ((gammaBarMHzPerT n : ℝ) * (10 : ℝ) ^ (6 : ℕ))

/-- Every tabulated nucleus has a nonzero gyromagnetic ratio. -/
theorem gammaBarMHzPerT_ne_zero (n : Nucleus) : gammaBarMHzPerT n ≠ 0 := by
  cases n <;> norm_num [gammaBarMHzPerT, nucleusSpec]

/-- Every tabulated nucleus except `²³Na` is spin-`1/2` (`2I = 1`). -/
theorem nucleus_spinHalf_check :
    (nucleusSpec .H1).spinTwice = 1 ∧
    (nucleusSpec .C13).spinTwice = 1 ∧
    (nucleusSpec .Na23).spinTwice = 3 ∧
    (nucleusSpec .P31).spinTwice = 1 ∧
    (nucleusSpec .F19).spinTwice = 1 ∧
    (nucleusSpec .Xe129).spinTwice = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. Larmor frequency and exact spin-1/2 precession -/

/-- Larmor angular frequency `ω₀ = γ B₀` in `rad / s`. -/
def larmorOmega (γ B0 : ℝ) : ℝ := γ * B0

/-- Larmor precession frequency `f₀ = (γ / 2π) B₀` in `MHz` for field `B₀` in Tesla. -/
noncomputable def larmorFreqMHz (n : Nucleus) (B0 : ℝ) : ℝ :=
  (gammaBarMHzPerT n : ℝ) * B0

/-- Computable rational Larmor frequency `f₀ = (γ / 2π) B₀` in `MHz` for golden-vector checks. -/
def larmorFreqMHzQ (n : Nucleus) (B0 : ℚ) : ℚ :=
  gammaBarMHzPerT n * B0

theorem larmorOmega_eq_two_pi_freq (n : Nucleus) (B0 : ℝ) :
    larmorOmega (gammaRadPerST n) B0 = 2 * Real.pi * (larmorFreqMHz n B0 * (10 : ℝ) ^ (6 : ℕ)) := by
  unfold larmorOmega gammaRadPerST larmorFreqMHz
  ring

/-- Zeeman Hamiltonian `H = -(ħ ω / 2) σ_z` for a spin-1/2 particle in `B₀ ẑ`. -/
noncomputable def zeemanHamiltonian (ħ ω : ℝ) : DephasingChannel.QubitMatrix :=
  -(((ħ * ω / 2 : ℝ) : ℂ)) • pauliZ

/-- Unitary time-evolution operator `U(t) = exp(-i H t / ħ) = exp(i (ω t / 2) σ_z)`
for free Larmor precession at angular frequency `ω`. -/
noncomputable def larmorUnitary (ω t : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  phaseRotationUnitary (ω * t)

/-- **Exact Larmor precession of the Bloch expectation vector:**
Unitary evolution `ρ(t) = U(t) ρ(0) U(t)ᴴ` under `larmorUnitary (larmorOmega γ B0) t`
acts on `blochDensity (v 0) (v 1) (v 2)` as the exact spatial rotation `rotZ (γ B₀ t) v`. -/
theorem precession_expectation_is_rotZ (γ B0 t : ℝ) (v : Vec3) :
    (Physlib.CPTPMap.ofUnitary (larmorUnitary (larmorOmega γ B0) t)).map
        (blochDensity (v 0) (v 1) (v 2)) =
      blochDensity (rotZ (larmorOmega γ B0 * t) v 0)
        (rotZ (larmorOmega γ B0 * t) v 1) (rotZ (larmorOmega γ B0 * t) v 2) := by
  simpa [larmorUnitary, rotZ, mkVec3] using
    phaseRotation_blochDensity (larmorOmega γ B0 * t) (v 0) (v 1) (v 2)

/-- **Ontology reading (Larmor precession is a reversible whole evolution):**
Free Larmor precession has a two-sided CPTP inverse and preserves density-matrix purity;
it is reversible evolution of the upstream whole, not record formation. -/
theorem larmor_precession_is_reversible_whole (γ B0 t : ℝ) :
    (∃ Ψ : Physlib.CPTPMap (Fin 2) (Fin 2),
      (∀ X, Ψ.map ((Physlib.CPTPMap.ofUnitary (larmorUnitary (larmorOmega γ B0) t)).map X) = X) ∧
      (∀ Y, (Physlib.CPTPMap.ofUnitary (larmorUnitary (larmorOmega γ B0) t)).map (Ψ.map Y) = Y)) ∧
    (∀ ρ : DephasingChannel.QubitMatrix,
      Correspondence.ViscousZeitlinFluid.purity
        ((Physlib.CPTPMap.ofUnitary (larmorUnitary (larmorOmega γ B0) t)).map ρ) =
      Correspondence.ViscousZeitlinFluid.purity ρ) :=
  phaseRotationUnitary_reversible (larmorOmega γ B0 * t)

/-! ## 4. Boltzmann thermal polarisation, high-temperature limit, and Curie law -/

/-- Two-level Zeeman spin-1/2 canonical ensemble in `Unification.Physlib.CanonicalEnsemble`,
with spin-up energy `-ħ γ B₀ / 2` and spin-down energy `+ħ γ B₀ / 2`. -/
noncomputable def zeemanEnsemble (ħ γ B0 : ℝ) : Physlib.CanonicalEnsemble (Fin 2) where
  energy := ![-(ħ * γ * B0 / 2), ħ * γ * B0 / 2]

/-- Equilibrium spin-1/2 polarisation `P(x) = tanh x`, where `x = ħ γ B₀ / (2 k_B T)`. -/
noncomputable def thermalPolarisation (x : ℝ) : ℝ := Real.tanh x

/-- **Boltzmann thermal polarisation equals `tanh(ħ γ B₀ / (2 k_B T))`:**
computed directly from `Unification.Physlib.CanonicalEnsemble.probability`. -/
theorem boltzmann_polarisation_eq_tanh (kB : Physlib.BoltzmannConstant) (T : Physlib.Temperature)
    (hT : 0 < T.val) (ħ γ B0 : ℝ) :
    (zeemanEnsemble ħ γ B0).probability kB T 0 -
      (zeemanEnsemble ħ γ B0).probability kB T 1 =
      thermalPolarisation (ħ * γ * B0 / (2 * kB.val * T.toReal)) := by
  have hTr : 0 < T.toReal := by exact_mod_cast hT
  have hx :
      (T.β kB : ℝ) * (ħ * γ * B0 / 2) = ħ * γ * B0 / (2 * kB.val * T.toReal) := by
    rw [Physlib.Temperature.β_toReal]
    field_simp [kB.val_ne_zero, hTr.ne']
  set x : ℝ := ħ * γ * B0 / (2 * kB.val * T.toReal)
  have h0 : -(T.β kB : ℝ) * (zeemanEnsemble ħ γ B0).energy 0 = x := by
    simp only [zeemanEnsemble, Matrix.cons_val_zero]
    linarith
  have h1 : -(T.β kB : ℝ) * (zeemanEnsemble ħ γ B0).energy 1 = -x := by
    simp only [zeemanEnsemble, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  unfold Physlib.CanonicalEnsemble.probability Physlib.CanonicalEnsemble.mathematicalPartitionFunction
    thermalPolarisation
  rw [Fin.sum_univ_two, h0, h1, ← sub_div, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  field_simp [hpos.ne']

/-- Auxiliary derivative of `tanh`: `d/dx tanh x = 1 - tanh² x`. -/
private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have hsinh : HasDerivAt Real.sinh (Real.cosh x) x := by
    have hf : (fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2) = Real.sinh := by
      funext t; exact (Real.sinh_eq t).symm
    rw [← hf, Real.cosh_eq]
    convert ((Real.hasDerivAt_exp x).sub hneg).div_const 2 using 1
    ring
  have hcosh : HasDerivAt Real.cosh (Real.sinh x) x := by
    have hf : (fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2) = Real.cosh := by
      funext t; exact (Real.cosh_eq t).symm
    rw [← hf, Real.sinh_eq]
    convert ((Real.hasDerivAt_exp x).add hneg).div_const 2 using 1
  have h := hsinh.div hcosh hcosh_ne
  have hfun : (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh := by
    funext t
    exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfun] at h
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have hid := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh_ne]

/-- **High-temperature expansion bound for `x ≥ 0`:**
`0 ≤ x - tanh x ≤ x³ / 3`. -/
theorem tanh_high_temp_nonneg_bound {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.tanh x ∧ x - Real.tanh x ≤ x ^ 3 / 3 := by
  have hcont_tanh : Continuous Real.tanh :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tanh t).continuousAt
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hmono1 : MonotoneOn (fun t : ℝ => t - Real.tanh t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub hcont_tanh).continuousOn
    · intro t _
      exact ((hasDerivAt_id t).sub (hasDerivAt_tanh t)).differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt (fun s : ℝ => s - Real.tanh s) (1 - (1 - Real.tanh t ^ 2)) t :=
        (hasDerivAt_id t).sub (hasDerivAt_tanh t)
      rw [hd.deriv]
      nlinarith [sq_nonneg (Real.tanh t)]
  have h1 : 0 ≤ x - Real.tanh x := by
    have h := hmono1 h0mem hx hx
    simpa [Real.tanh_zero] using h
  have htanh_le : ∀ t : ℝ, 0 ≤ t → Real.tanh t ≤ t := by
    intro t ht
    have h := hmono1 h0mem ht ht
    simp only [sub_zero, Real.tanh_zero] at h
    linarith
  have htanh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.tanh t := by
    intro t ht
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (by linarith) (Real.cosh_pos t).le
  have hmono2 : MonotoneOn (fun t : ℝ => t ^ 3 / 3 - (t - Real.tanh t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 3).div_const 3).sub (continuous_id.sub hcont_tanh)).continuousOn
    · intro t _
      have hd1 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1
        ring
      exact (hd1.sub ((hasDerivAt_id t).sub (hasDerivAt_tanh t))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := by
        rw [interior_Ici] at ht
        exact ht.le
      have hd1 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_pow 3 t).div_const (3 : ℝ)) using 1
        ring
      have hd : HasDerivAt (fun s : ℝ => s ^ 3 / 3 - (s - Real.tanh s))
          (t ^ 2 - (1 - (1 - Real.tanh t ^ 2))) t :=
        hd1.sub ((hasDerivAt_id t).sub (hasDerivAt_tanh t))
      rw [hd.deriv]
      have hle := htanh_le t ht0
      have hnn := htanh_nonneg t ht0
      nlinarith
  have h2 : x - Real.tanh x ≤ x ^ 3 / 3 := by
    have h := hmono2 h0mem hx hx
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero,
      Real.tanh_zero] at h
    linarith
  exact ⟨h1, h2⟩

/-- **High-temperature limit `tanh x ≈ x` with exact cubic error bound:**
for every `x : ℝ`, `|tanh x - x| ≤ |x|³ / 3`. -/
theorem tanh_high_temp_error (x : ℝ) :
    |Real.tanh x - x| ≤ |x| ^ 3 / 3 := by
  by_cases hx : 0 ≤ x
  · obtain ⟨hlo, hhi⟩ := tanh_high_temp_nonneg_bound hx
    rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg hlo]
    exact hhi
  · have hneg : 0 ≤ -x := by linarith
    obtain ⟨hlo, hhi⟩ := tanh_high_temp_nonneg_bound hneg
    rw [Real.tanh_neg] at hlo hhi
    have heq : Real.tanh x - x = -x - -Real.tanh x := by ring
    rw [abs_of_neg (lt_of_not_ge hx), heq, abs_of_nonneg hlo]
    exact hhi

/-- Exact equilibrium longitudinal magnetisation for a spin-1/2 ensemble of number density `n`:
`M₀ = n (ħ γ / 2) tanh(ħ γ B₀ / (2 k_B T))`. -/
noncomputable def equilibriumM0 (n ħ γ B0 kT : ℝ) : ℝ :=
  n * (ħ * γ / 2) * Real.tanh (ħ * γ * B0 / (2 * kT))

/-- High-temperature Curie-law equilibrium magnetisation:
`M₀,Curie = n ħ² γ² B₀ / (4 k_B T)`. -/
noncomputable def curieM0 (n ħ γ B0 kT : ℝ) : ℝ :=
  n * ħ ^ 2 * γ ^ 2 * B0 / (4 * kT)

/-- Computable rational Curie-law equilibrium magnetisation for golden-vector checks. -/
def curieM0Q (n ħ γ B0 kT : ℚ) : ℚ :=
  n * ħ ^ 2 * γ ^ 2 * B0 / (4 * kT)

/-- **Curie-law error bound:** for `n ≥ 0` and `k_B T > 0`, the exact Brillouin/Boltzmann
spin-1/2 magnetisation differs from the Curie-law linearisation by at most
`n (|ħ γ| / 2) |ħ γ B₀ / (2 k_B T)|³ / 3`. -/
theorem equilibriumM0_curie_error {n ħ γ B0 kT : ℝ} (hn : 0 ≤ n) (hkT : 0 < kT) :
    |equilibriumM0 n ħ γ B0 kT - curieM0 n ħ γ B0 kT| ≤
      n * (|ħ * γ| / 2) * (|ħ * γ * B0 / (2 * kT)| ^ 3 / 3) := by
  set x : ℝ := ħ * γ * B0 / (2 * kT)
  have hcurie : curieM0 n ħ γ B0 kT = n * (ħ * γ / 2) * x := by
    unfold curieM0
    dsimp only [x]
    field_simp [hkT.ne']
    ring
  rw [equilibriumM0, hcurie, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hn,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcoeff : 0 ≤ n * (|ħ * γ| / 2) :=
    mul_nonneg hn (div_nonneg (abs_nonneg _) (by norm_num))
  exact mul_le_mul_of_nonneg_left (tanh_high_temp_error x) hcoeff

/-- Thermal equilibrium spin-1/2 density matrix `blochDensity 0 0 (tanh x)`. -/
noncomputable def thermalEquilibriumDensity (x : ℝ) : DephasingChannel.QubitMatrix :=
  blochDensity 0 0 (thermalPolarisation x)

/-- Thermal equilibrium has `|tanh x| < 1`, so its density matrix is positive semidefinite,
diagonal in the Zeeman basis, and invariant under complete dephasing. -/
theorem thermalEquilibrium_isDiag_and_psd (x : ℝ) :
    (thermalEquilibriumDensity x).IsDiag ∧
    (thermalEquilibriumDensity x).PosSemidef ∧
    Physlib.qubitDephasing (thermalEquilibriumDensity x) = thermalEquilibriumDensity x := by
  have habs : |Real.tanh x| < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
      div_lt_one (Real.cosh_pos x)]
    have hsq : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq x]
    nlinarith [abs_nonneg (Real.sinh x), Real.cosh_pos x, sq_abs (Real.sinh x)]
  have hball : (0 : ℝ) ^ 2 + 0 ^ 2 + (thermalPolarisation x) ^ 2 ≤ 1 := by
    unfold thermalPolarisation
    nlinarith [abs_nonneg (Real.tanh x), sq_abs (Real.tanh x), habs]
  refine ⟨?_, blochDensity_posSemidef hball, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [thermalEquilibriumDensity, blochDensity]
  · exact (completeDephasing_blockDiagonalises 0 0 (thermalPolarisation x)).2.1

end NeuroImaging.Spin

#print axioms NeuroImaging.Spin.rotZ_add
#print axioms NeuroImaging.Spin.rotZ_preserves_normSq3
#print axioms NeuroImaging.Spin.rotX_add
#print axioms NeuroImaging.Spin.rotX_preserves_normSq3
#print axioms NeuroImaging.Spin.rotY_add
#print axioms NeuroImaging.Spin.rotY_preserves_normSq3
#print axioms NeuroImaging.Spin.gammaBarMHzPerT_ne_zero
#print axioms NeuroImaging.Spin.larmorOmega_eq_two_pi_freq
#print axioms NeuroImaging.Spin.precession_expectation_is_rotZ
#print axioms NeuroImaging.Spin.larmor_precession_is_reversible_whole
#print axioms NeuroImaging.Spin.boltzmann_polarisation_eq_tanh
#print axioms NeuroImaging.Spin.tanh_high_temp_nonneg_bound
#print axioms NeuroImaging.Spin.tanh_high_temp_error
#print axioms NeuroImaging.Spin.equilibriumM0_curie_error
#print axioms NeuroImaging.Spin.thermalEquilibrium_isDiag_and_psd
