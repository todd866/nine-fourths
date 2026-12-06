import NeuroImaging.Ontology
import Whole.RecordGrid
import Whole.RecordFourier
import Whole.RecordRank
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spatial Encoding Gradients, k-Space, Nyquist Aliasing, Partial Fourier, and SNR

Standard MRI spatial encoding and Fourier reconstruction:
* Linear field gradients and k-space trajectories `k(t) = γ ∫ G dt` (rad/m) and
  `k̄(t) = (γ / 2π) ∫ G dt` (cycles/m), both discrete (`kRadDiscrete`, `kCyclesDiscrete`,
  computable rational `kStepQ`) and continuum (`ContinuumKSpaceTrajectory`).
* Finite 1D DFT k-space encoding (`kSpaceSignal1D`, `reconstructImage1D`, reusing Mathlib's
  `ZMod.dft`) and 3D rectangular-grid k-space encoding (`kSpaceSignal3D`, `reconstructImage3D`,
  reusing `Whole.RecordGrid.gridPhase` and `Whole.RecordGrid.gridPhase_orthogonality`).
* Field of view `FOV = 1 / Δk`, resolution `Δx = 1 / (2 k_max)` (`fov`, `resolution`,
  `fov_eq_N_mul_resolution`, computable rationals `fovQ`, `resolutionQ`).
* Nyquist sampling and exact wrap-around aliasing (`aliasing_wrapAround`, `nyquist_no_aliasing`,
  `aliasing_creates_record_collision`): undersampling k-space by factor `r` produces the exact
  `r`-fold spatial wrap-around sum.
* Partial Fourier / Hermitian conjugate symmetry for real-valued objects
  (`kSpace1D_hermitian_symmetry`, `kSpace3D_hermitian_symmetry`,
  `partialFourier_reconstructs_real_object`).
* Signal-to-noise ratio scaling with voxel volume `ΔV` and `√T_acq`
  (`snrVoxel`, `snr_scales_voxelVolume_and_sqrt_time`, `uncorrelated_avg_variance`,
  `snr_discrete_averages`, `JohnsonNyquistNoiseModel`). Throughout this module, "thermal noise"
  means strictly **measurement thermal noise** (receiver coil / sample Johnson–Nyquist thermal
  fluctuations), not natural biological variation.

## Whole–record ontology reading

* A finite `N`-sample k-space acquisition is a finite registration (`ImageRegistration`) mapping
  the spatially extended spin-density whole into an `N`-cell record (`ImageRecord`).
* By `Whole.diagonal_record_lower` (`kSpace_channel_rank_lower`), resolving `N` independent
  voxels requires at least `N` separated channels; undersampling (`r ≥ 2`) collapses distinct
  spatial wholes into the same finite record (aliasing collisions,
  `aliasing_creates_record_collision`).
* Writing the `N`-sample k-space record in a thermal registrar at `kT > 0` dissipates at least
  `N kT ln 2` of heat (`kSpace_registration_landauer_floor`).

## Standard references

* R. W. Brown, Y.-C. N. Cheng, E. M. Haacke, M. R. Thompson, and R. Venkatesan,
  *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, 2nd ed.,
  Wiley-Blackwell (2014), ISBN 978-0-471-72085-0, Ch. 9–15.
* M. A. Bernstein, K. F. King, and X. J. Zhou, *Handbook of MRI Pulse Sequences*,
  Academic Press / Elsevier (2004), ISBN 978-0-12-092861-3, Ch. 11–13.
* P. T. Callaghan, *Principles of Nuclear Magnetic Resonance Microscopy*,
  Oxford University Press (1991/1993), ISBN 978-0-19-853997-1, Ch. 3.
* W. A. Edelstein, G. H. Glover, C. J. Hardy, and R. W. Redington,
  *The intrinsic signal-to-noise ratio in NMR imaging*, Magn. Reson. Med. 3(4), 604–618 (1986),
  DOI `10.1002/mrm.1910030413`.
-/

namespace NeuroImaging.KSpace

open Unification
open NeuroImaging.Ontology
open scoped BigOperators

/-! ## 1. Spatial encoding gradients and k-space trajectories -/

/-- Discrete piecewise-constant k-space coordinate in radians per metre:
`k = γ ∑_i G_i Δt_i`. -/
def kRadDiscrete (γ : ℝ) {m : ℕ} (G dt : Fin m → ℝ) : ℝ :=
  γ * ∑ i : Fin m, G i * dt i

/-- Discrete piecewise-constant k-space coordinate in cycles per metre:
`k̄ = (γ / 2π) ∑_i G_i Δt_i`. -/
def kCyclesDiscrete (γBar : ℝ) {m : ℕ} (G dt : Fin m → ℝ) : ℝ :=
  γBar * ∑ i : Fin m, G i * dt i

/-- Computable rational single-step k-space increment `Δk = γ̄ G Δt` (cycles / m). -/
def kStepQ (γBar G dt : ℚ) : ℚ := γBar * G * dt

/-- Continuum k-space trajectory hypothesis `k(0) = 0` and `dk/dt = γ G(t)` (rad / m). -/
structure ContinuumKSpaceTrajectory (γ : ℝ) (G k : ℝ → ℝ) : Prop where
  init_zero : k 0 = 0
  deriv_eq : ∀ t : ℝ, HasDerivAt k (γ * G t) t

/-- Under a constant gradient `G(t) = G₀`, a continuum k-space trajectory satisfies
`k(t) = γ G₀ t`. -/
theorem continuumKSpace_constant_gradient {γ G₀ : ℝ} {k : ℝ → ℝ}
    (hk : ContinuumKSpaceTrajectory γ (fun _ => G₀) k) (t : ℝ) :
    k t = γ * G₀ * t := by
  let d : ℝ → ℝ := fun s => k s - γ * G₀ * s
  have hd : ∀ s : ℝ, HasDerivAt d 0 s := by
    intro s
    have hlin : HasDerivAt (fun u => γ * G₀ * u) (γ * G₀) s := by
      simpa using (hasDerivAt_id s).const_mul (γ * G₀)
    convert (hk.deriv_eq s).sub hlin using 1
    ring
  have hconst : d t = d 0 :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simp only [d, hk.init_zero, mul_zero, sub_zero] at hconst
  linarith

/-! ## 2. FOV and spatial resolution conventions -/

/-- Field of view `FOV = 1 / Δk` for k-space sample spacing `Δk` (cycles / m). -/
noncomputable def fov (Δk : ℝ) : ℝ := 1 / Δk

/-- Nominal spatial resolution `Δx = 1 / (2 k_max)` for maximum k-space extent `k_max`
(cycles / m). -/
noncomputable def resolution (kMax : ℝ) : ℝ := 1 / (2 * kMax)

/-- Computable rational field of view `FOV = 1 / Δk`. -/
def fovQ (Δk : ℚ) : ℚ := 1 / Δk

/-- Computable rational nominal resolution `Δx = 1 / (2 k_max)`. -/
def resolutionQ (kMax : ℚ) : ℚ := 1 / (2 * kMax)

/-- Standard MRI grid identity: for `N` k-space samples spaced by `Δk > 0` with symmetric extent
`k_max = N Δk / 2`, `FOV = N · Δx`. -/
theorem fov_eq_N_mul_resolution {N : ℕ} (hN : 0 < N) {Δk : ℝ} (hΔk : 0 < Δk) :
    fov Δk = (N : ℝ) * resolution ((N : ℝ) * Δk / 2) := by
  unfold fov resolution
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hΔk.ne', hN0]

/-! ## 3. Finite 1D and 3D DFT k-space encoding and inversion -/

/-- 1D finite k-space signal `S[k] = ∑_x ρ[x] exp(-2π i k x / N)` on `ZMod N`, reusing
Mathlib's `ZMod.dft`. -/
noncomputable def kSpaceSignal1D (N : ℕ) [NeZero N] (ρ : ZMod N → ℂ) : ZMod N → ℂ :=
  ZMod.dft (N := N) (E := ℂ) ρ

/-- 1D finite inverse DFT image reconstruction `ρ̂[x] = N⁻¹ ∑_k S[k] exp(+2π i k x / N)`,
reusing `(ZMod.dft).symm`. -/
noncomputable def reconstructImage1D (N : ℕ) [NeZero N] (S : ZMod N → ℂ) : ZMod N → ℂ :=
  (ZMod.dft (N := N) (E := ℂ)).symm S

theorem kSpaceSignal1D_apply (N : ℕ) [NeZero N] (ρ : ZMod N → ℂ) (k : ZMod N) :
    kSpaceSignal1D N ρ k = ∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) * ρ x := by
  simp [kSpaceSignal1D, ZMod.dft_apply]

/-- **Exact 1D finite DFT inversion:** full `N`-point k-space sampling reconstructs any
`N`-voxel object `ρ` identically. -/
theorem dft1D_inversion (N : ℕ) [NeZero N] (ρ : ZMod N → ℂ) :
    reconstructImage1D N (kSpaceSignal1D N ρ) = ρ :=
  (ZMod.dft (N := N) (E := ℂ)).symm_apply_apply ρ

/-- 3D finite k-space signal on `Whole.RectGrid n`, reusing `Whole.gridPhase`. -/
noncomputable def kSpaceSignal3D (n : Fin 3 → ℕ) [∀ i, NeZero (n i)]
    (ρ : Whole.RectGrid n → ℂ) (k : Whole.Wave) : ℂ :=
  ∑ s : Whole.RectGrid n, ρ s * Whole.gridPhase n s (-k)

/-- 3D finite inverse DFT reconstruction on `Whole.RectGrid n`, reusing `Whole.gridVolume`,
`Whole.gridPhase`, and `Whole.centeredWave`. -/
noncomputable def reconstructImage3D (n : Fin 3 → ℕ) [∀ i, NeZero (n i)]
    (S : Whole.RectGrid n → ℂ) (s : Whole.RectGrid n) : ℂ :=
  (Whole.gridVolume n)⁻¹ * ∑ p : Whole.RectGrid n, S p * Whole.gridPhase n s (Whole.centeredWave p)

/-- **Exact 3D finite DFT inversion** via `Whole.RecordGrid.phase_finite_duality` and
`Whole.RecordGrid.gridPhase_orthogonality`. -/
theorem kSpace3D_inversion (n : Fin 3 → ℕ) [∀ i, NeZero (n i)]
    (ρ : Whole.RectGrid n → ℂ) (s : Whole.RectGrid n) :
    reconstructImage3D n (fun p => kSpaceSignal3D n ρ (Whole.centeredWave p)) s = ρ s := by
  classical
  unfold reconstructImage3D kSpaceSignal3D
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ t p : Whole.RectGrid n,
      ρ t * Whole.gridPhase n t (-Whole.centeredWave p) *
        Whole.gridPhase n s (Whole.centeredWave p) =
      ρ t * Whole.gridPhase n p (Whole.centeredWave (s - t)) := by
    intro t p
    rw [mul_assoc, Whole.phase_finite_duality]
  simp_rw [hterm, ← Finset.mul_sum, Whole.gridPhase_orthogonality, Whole.centeredWave,
    ZMod.coe_valMinAbs, Pi.sub_apply]
  have htest : ∀ t : Whole.RectGrid n, (∀ i, s i - t i = 0) ↔ s = t := by
    intro t
    simp only [sub_eq_zero, funext_iff]
  simp_rw [htest, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (Whole.gridVolume n)⁻¹ * (ρ s * Whole.gridVolume n) = ρ s
  rw [mul_left_comm, inv_mul_cancel₀ (Whole.gridVolume_ne_zero n), mul_one]

/-! ## 4. Nyquist sampling and aliasing as exact spatial wrap-around -/

/-- Fold (wrap around) a wider object `ρ` on `ZMod (r * N)` onto the reduced `N`-voxel FOV by
summing all `r` aliased copies separated by multiples of `N`. -/
def foldObject (r N : ℕ) [NeZero r] [NeZero N] (ρ : ZMod (r * N) → ℂ) (x : ZMod N) : ℂ :=
  ∑ j : Fin r, ρ (((j.val * N + x.val : ℕ) : ZMod (r * N)))

/-- Undersample the `(r * N)`-point k-space signal at stride `r` (keeping only `N` k-space
samples `k_wide = r * k`, corresponding to a FOV shrunk by factor `r`). -/
def undersampleKSpace (r N : ℕ) [NeZero r] [NeZero N]
    (S : ZMod (r * N) → ℂ) (k : ZMod N) : ℂ :=
  S (((r * k.val : ℕ) : ZMod (r * N)))

/-- Bijection between `Fin r × ZMod N` and `ZMod (r * N)` via Euclidean division by `N`. -/
private def gridSplitEquiv (r N : ℕ) [NeZero r] [NeZero N] :
    Fin r × ZMod N ≃ ZMod (r * N) where
  toFun p := ((p.1.val * N + p.2.val : ℕ) : ZMod (r * N))
  invFun y :=
    let hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    let hy : y.val < r * N := ZMod.val_lt y
    (⟨y.val / N, Nat.div_lt_of_lt_mul (by linarith [mul_comm r N])⟩,
      ((y.val % N : ℕ) : ZMod N))
  left_inv p := by
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hp1 : p.1.val < r := p.1.isLt
    have hp2 : p.2.val < N := ZMod.val_lt p.2
    have hlt : p.1.val * N + p.2.val < r * N := by
      have h1 : (p.1.val + 1) * N ≤ r * N := Nat.mul_le_mul_right N hp1
      linarith
    have hval : (((p.1.val * N + p.2.val : ℕ) : ZMod (r * N))).val = p.1.val * N + p.2.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · simp only [hval]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hp2, zero_add]
    · simp only [hval]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2, ZMod.natCast_zmod_val]
  right_inv y := by
    have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    have hmod : (((y.val % N : ℕ) : ZMod N)).val = y.val % N := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hN)]
    simp only [hmod]
    have hdiv : y.val / N * N + y.val % N = y.val := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod y.val N
    rw [hdiv, ZMod.natCast_zmod_val]

/-- Key character identity for stride-`r` k-space undersampling:
`exp(-2π i (j N + x) (r k) / (r N)) = exp(-2π i x k / N)`. -/
private theorem stdAddChar_undersample (r N : ℕ) [NeZero r] [NeZero N]
    (j : Fin r) (x k : ZMod N) :
    ZMod.stdAddChar (-(((j.val * N + x.val : ℕ) : ZMod (r * N)) *
        ((r * k.val : ℕ) : ZMod (r * N)))) =
      ZMod.stdAddChar (-(x * k)) := by
  have : NeZero (r * N) := ⟨mul_ne_zero (NeZero.ne r) (NeZero.ne N)⟩
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hL :
      -(((j.val * N + x.val : ℕ) : ZMod (r * N)) * ((r * k.val : ℕ) : ZMod (r * N))) =
        ((-( (j.val * N + x.val : ℤ) * (r * k.val : ℤ) ) : ℤ) : ZMod (r * N)) := by
    push_cast
    rfl
  have hR : -(x * k) = ((-( (x.val : ℤ) * (k.val : ℤ) ) : ℤ) : ZMod N) := by
    push_cast
    simp
  rw [hL, hR, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  have hsplit :
      2 * (Real.pi : ℂ) * Complex.I *
          ((-( (j.val * N + x.val : ℤ) * (r * k.val : ℤ) ) : ℤ) : ℂ) / ((r * N : ℕ) : ℂ) =
        ((-(j.val * k.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          2 * (Real.pi : ℂ) * Complex.I * ((-( (x.val : ℤ) * (k.val : ℤ) ) : ℤ) : ℂ) / (N : ℂ) := by
    push_cast
    field_simp [hr, hN]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- **Aliasing as wrap-around (k-space form):**
Undersampling the `(r * N)`-point k-space signal at stride `r` equals the `N`-point DFT of the
`r`-fold wrapped-around object `foldObject r N ρ`. -/
theorem undersampleKSpace_eq_dft_fold (r N : ℕ) [NeZero r] [NeZero N]
    (ρ : ZMod (r * N) → ℂ) :
    undersampleKSpace r N (kSpaceSignal1D (r * N) ρ) =
      kSpaceSignal1D N (foldObject r N ρ) := by
  have : NeZero (r * N) := ⟨mul_ne_zero (NeZero.ne r) (NeZero.ne N)⟩
  funext k
  unfold undersampleKSpace
  rw [kSpaceSignal1D_apply, kSpaceSignal1D_apply]
  rw [← Fintype.sum_equiv (gridSplitEquiv r N) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold foldObject
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ZMod.stdAddChar (-(((j.val * N + x.val : ℕ) : ZMod (r * N)) *
      ((r * k.val : ℕ) : ZMod (r * N)))) * _ = _
  rw [stdAddChar_undersample]
  rfl

/-- **Aliasing wrap-around theorem:**
Reconstructing an `N`-voxel image from stride-`r` undersampled k-space data of an `(r * N)`-voxel
object yields the exact aliased wrap-around sum `∑_{j < r} ρ(x + j N)`. -/
theorem aliasing_wrapAround (r N : ℕ) [NeZero r] [NeZero N]
    (ρ : ZMod (r * N) → ℂ) (x : ZMod N) :
    reconstructImage1D N (undersampleKSpace r N (kSpaceSignal1D (r * N) ρ)) x =
      foldObject r N ρ x := by
  rw [undersampleKSpace_eq_dft_fold, dft1D_inversion]

/-- **Nyquist condition (no aliasing):**
If the object `ρ` is supported within a single FOV (`ρ(x + j N) = 0` for all `j ≠ 0`),
then `N`-point reconstruction from stride-`r` k-space recovers `ρ(x)` exactly with zero wrap-around. -/
theorem nyquist_no_aliasing (r N : ℕ) [NeZero r] [NeZero N]
    (ρ : ZMod (r * N) → ℂ) (x : ZMod N)
    (hsupport : ∀ j : Fin r, j.val ≠ 0 → ρ (((j.val * N + x.val : ℕ) : ZMod (r * N))) = 0) :
    reconstructImage1D N (undersampleKSpace r N (kSpaceSignal1D (r * N) ρ)) x =
      ρ ((x.val : ℕ) : ZMod (r * N)) := by
  rw [aliasing_wrapAround]
  unfold foldObject
  let j0 : Fin r := ⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩
  rw [Finset.sum_eq_single j0]
  · simp [j0]
  · intro j _ hj
    apply hsupport j
    intro hval
    exact hj (Fin.ext hval)
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **Ontology reading (undersampling produces record collisions):**
Whenever `r ≥ 2`, two distinct spatial objects on `ZMod (r * N)` (a point source at `0` versus a
point source shifted by one FOV `N`) produce the exact same `N`-point undersampled k-space record. -/
theorem aliasing_creates_record_collision {r N : ℕ} [NeZero r] [NeZero N] (hr : 2 ≤ r) :
    ∃ ρ₁ ρ₂ : ZMod (r * N) → ℂ,
      ρ₁ ≠ ρ₂ ∧
      undersampleKSpace r N (kSpaceSignal1D (r * N) ρ₁) =
        undersampleKSpace r N (kSpaceSignal1D (r * N) ρ₂) := by
  have : NeZero (r * N) := ⟨mul_ne_zero (NeZero.ne r) (NeZero.ne N)⟩
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  let e0 : ZMod (r * N) := 0
  let eN : ZMod (r * N) := (N : ZMod (r * N))
  have hne : e0 ≠ eN := by
    intro heq
    have hval := congrArg ZMod.val heq
    have hlt : N < r * N := by nlinarith
    simp only [e0, eN, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval
    omega
  let ρ₁ : ZMod (r * N) → ℂ := fun y => if y = e0 then 1 else 0
  let ρ₂ : ZMod (r * N) → ℂ := fun y => if y = eN then 1 else 0
  refine ⟨ρ₁, ρ₂, ?_, ?_⟩
  · intro h
    have h0 := congrFun h e0
    simp [ρ₁, ρ₂, hne] at h0
  · rw [undersampleKSpace_eq_dft_fold, undersampleKSpace_eq_dft_fold]
    congr 1
    funext x
    unfold foldObject
    have hfold1 : (∑ j : Fin r, ρ₁ (((j.val * N + x.val : ℕ) : ZMod (r * N)))) =
        if x = 0 then 1 else 0 := by
      let j0 : Fin r := ⟨0, by omega⟩
      have h0 : e0 = gridSplitEquiv r N (j0, 0) := by simp [gridSplitEquiv, e0, j0]
      by_cases hx : x = 0
      · subst hx
        simp only [ite_true]
        rw [Finset.sum_eq_single j0]
        · simp [ρ₁, e0, j0]
        · intro j _ hj
          have hne' : gridSplitEquiv r N (j, 0) ≠ gridSplitEquiv r N (j0, 0) :=
            fun h => hj (congrArg Prod.fst ((gridSplitEquiv r N).injective h))
          change (if gridSplitEquiv r N (j, 0) = e0 then (1 : ℂ) else 0) = 0
          rw [h0]
          simp only [hne', ite_false]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hx, ite_false]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne' : gridSplitEquiv r N (j, x) ≠ gridSplitEquiv r N (j0, 0) :=
          fun h => hx (congrArg Prod.snd ((gridSplitEquiv r N).injective h))
        change (if gridSplitEquiv r N (j, x) = e0 then (1 : ℂ) else 0) = 0
        rw [h0]
        simp only [hne', ite_false]
    have hfold2 : (∑ j : Fin r, ρ₂ (((j.val * N + x.val : ℕ) : ZMod (r * N)))) =
        if x = 0 then 1 else 0 := by
      let j1 : Fin r := ⟨1, by omega⟩
      have h1 : eN = gridSplitEquiv r N (j1, 0) := by simp [gridSplitEquiv, eN, j1]
      by_cases hx : x = 0
      · subst hx
        simp only [ite_true]
        rw [Finset.sum_eq_single j1]
        · simp [ρ₂, eN, j1]
        · intro j _ hj
          have hne' : gridSplitEquiv r N (j, 0) ≠ gridSplitEquiv r N (j1, 0) :=
            fun h => hj (congrArg Prod.fst ((gridSplitEquiv r N).injective h))
          change (if gridSplitEquiv r N (j, 0) = eN then (1 : ℂ) else 0) = 0
          rw [h1]
          simp only [hne', ite_false]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hx, ite_false]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne' : gridSplitEquiv r N (j, x) ≠ gridSplitEquiv r N (j1, 0) :=
          fun h => hx (congrArg Prod.snd ((gridSplitEquiv r N).injective h))
        change (if gridSplitEquiv r N (j, x) = eN then (1 : ℂ) else 0) = 0
        rw [h1]
        simp only [hne', ite_false]
    rw [hfold1, hfold2]

/-! ## 5. Partial Fourier and Hermitian conjugate symmetry -/

/-- Helper: complex conjugation of `ZMod.stdAddChar a` equals `ZMod.stdAddChar (-a)`. -/
private theorem star_stdAddChar (N : ℕ) [NeZero N] (a : ZMod N) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have ha : a = ((a.val : ℤ) : ZMod N) := by simp
  have hna : -a = ((-(a.val : ℤ) : ℤ) : ZMod N) := by
    conv_lhs => rw [ha]
    push_cast
    rfl
  conv_lhs => rw [ha, ZMod.stdAddChar_coe]
  conv_rhs => rw [hna, ZMod.stdAddChar_coe]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
    Int.cast_neg, Int.cast_natCast]
  ring

/-- **1D Hermitian conjugate symmetry (partial Fourier):**
For any real-valued 1D object `ρ : ZMod N → ℝ`, its k-space signal obeys `S[-k] = star S[k]`. -/
theorem kSpace1D_hermitian_symmetry (N : ℕ) [NeZero N] (ρ : ZMod N → ℝ) (k : ZMod N) :
    star (kSpaceSignal1D N (fun x => (ρ x : ℂ)) k) =
      kSpaceSignal1D N (fun x => (ρ x : ℂ)) (-k) := by
  rw [kSpaceSignal1D_apply, kSpaceSignal1D_apply, Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_stdAddChar]
  congr 2
  ring

/-- Helper: complex conjugation of `Whole.gridPhase n s k` equals `Whole.gridPhase n s (-k)`. -/
private theorem star_gridPhase (n : Fin 3 → ℕ) [∀ i, NeZero (n i)]
    (s : Whole.RectGrid n) (k : Whole.Wave) :
    star (Whole.gridPhase n s k) = Whole.gridPhase n s (-k) := by
  unfold Whole.gridPhase
  rw [Complex.star_def, map_prod (starRingEnd ℂ)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.star_def, star_stdAddChar]
  congr 1
  simp [Pi.neg_apply]

/-- **3D Hermitian conjugate symmetry (partial Fourier):**
For any real-valued 3D object `ρ : Whole.RectGrid n → ℝ`, its 3D k-space signal obeys
`S[-k] = star S[k]`. -/
theorem kSpace3D_hermitian_symmetry (n : Fin 3 → ℕ) [∀ i, NeZero (n i)]
    (ρ : Whole.RectGrid n → ℝ) (k : Whole.Wave) :
    star (kSpaceSignal3D n (fun s => (ρ s : ℂ)) k) =
      kSpaceSignal3D n (fun s => (ρ s : ℂ)) (-k) := by
  unfold kSpaceSignal3D
  rw [Complex.star_def, map_sum (starRingEnd ℂ)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_gridPhase]

/-- **Partial Fourier exact reconstruction:**
If a half-grid `H : Finset (ZMod N)` covers at least one member of every conjugate pair
`{k, -k}`, then any half-grid acquisition `S_half` agreeing with `kSpaceSignal1D` of a
real-valued object `ρ` on `H` extends by Hermitian conjugation to reconstruct `ρ` identically. -/
theorem partialFourier_reconstructs_real_object (N : ℕ) [NeZero N]
    (H : Finset (ZMod N)) (hcover : ∀ k : ZMod N, k ∈ H ∨ -k ∈ H)
    (ρ : ZMod N → ℝ) (Shalf : ∀ k : ZMod N, k ∈ H → ℂ)
    (hmatch : ∀ (k : ZMod N) (hk : k ∈ H),
      Shalf k hk = kSpaceSignal1D N (fun x => (ρ x : ℂ)) k) :
    let Sfull : ZMod N → ℂ := fun k =>
      if hk : k ∈ H then Shalf k hk
      else star (Shalf (-k) ((hcover k).resolve_left hk))
    reconstructImage1D N Sfull = fun x => (ρ x : ℂ) := by
  dsimp only
  have hEq : (fun k => if hk : k ∈ H then Shalf k hk
      else star (Shalf (-k) ((hcover k).resolve_left hk))) =
      kSpaceSignal1D N (fun x => (ρ x : ℂ)) := by
    funext k
    split_ifs with hk
    · exact hmatch k hk
    · rw [hmatch (-k) ((hcover k).resolve_left hk), kSpace1D_hermitian_symmetry, neg_neg]
  rw [hEq, dft1D_inversion]

/-! ## 6. SNR scaling with voxel volume and `√(sampling time)` (receiver thermal noise) -/

/-- Exact finite-sum variance reduction under averaging `M` independent, zero-mean, uncorrelated
measurement thermal-noise samples each of variance `σ²`: `Var((1/M) ∑ ε_j) = σ² / M`.
Here "thermal noise" refers strictly to receiver / Johnson–Nyquist measurement thermal noise,
not natural biological variation. -/
theorem uncorrelated_avg_variance {M : ℕ} (hM : 0 < M) (σsq : ℝ) :
    ((1 / (M : ℝ)) ^ 2) * (∑ _j : Fin M, σsq) = σsq / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM0]

/-- Standard MRI voxel SNR scaling law `SNR = κ · ΔV · √T_acq / σ₀`, where `ΔV` is voxel
volume, `T_acq` is total signal sampling time, `κ` is sequence/coil sensitivity, and `σ₀` is
measurement thermal-noise spectral amplitude (Johnson–Nyquist receiver noise). -/
noncomputable def snrVoxel (κ ΔV T_acq σ0 : ℝ) : ℝ :=
  κ * ΔV * Real.sqrt T_acq / σ0

/-- Computable rational squared SNR `SNR² = (κ ΔV)² T_acq / σ₀²` for golden-vector checks. -/
def snrSqQ (κ ΔV T_acq σ0 : ℚ) : ℚ :=
  (κ * ΔV) ^ 2 * T_acq / σ0 ^ 2

/-- **SNR scaling with voxel volume and `√(sampling time)`:**
Scaling voxel volume by `cV ≥ 0` and total sampling time by `cT ≥ 0` scales SNR by
`cV · √cT`. -/
theorem snr_scales_voxelVolume_and_sqrt_time (κ ΔV T_acq σ0 : ℝ)
    {cV cT : ℝ} (hcT : 0 ≤ cT) :
    snrVoxel κ (cV * ΔV) (cT * T_acq) σ0 = cV * Real.sqrt cT * snrVoxel κ ΔV T_acq σ0 := by
  unfold snrVoxel
  rw [Real.sqrt_mul hcT]
  ring

/-- **Finite averaging SNR gain:**
Averaging `N_avg > 0` repeated measurements with uncorrelated measurement thermal noise of
per-acquisition standard deviation `σ > 0` boosts SNR by `√N_avg`. -/
theorem snr_discrete_averages {signal σ : ℝ} (hσ : 0 < σ) {Navg : ℕ} (hN : 0 < Navg) :
    signal / Real.sqrt (σ ^ 2 / (Navg : ℝ)) = Real.sqrt (Navg : ℝ) * (signal / σ) := by
  have hNpos : (0 : ℝ) < (Navg : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hsq : Real.sqrt (Navg : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  field_simp [hσ.ne', hsq]

/-- **Continuum hypothesis structure for Johnson–Nyquist measurement thermal noise:**
States the physical scope of the MRI receiver thermal-noise floor `σ² = 4 k_B T R_eff BW`,
with readout bandwidth `BW = 1 / Δt` and `N_acq = T_acq / Δt` total samples, yielding
`SNR ∝ ΔV · √T_acq` (Edelstein et al. 1986; Brown et al. 2014 Ch. 15). -/
structure JohnsonNyquistNoiseModel where
  kBT : ℝ
  Reff : ℝ
  BW : ℝ
  hkBT : 0 < kBT
  hReff : 0 < Reff
  hBW : 0 < BW
  noiseVariance : ℝ
  johnson_nyquist : noiseVariance = 4 * kBT * Reff * BW

/-! ## 7. Ontology reading: finite k-space registration, rank, and Landauer floor -/

/-- A full `N`-point k-space acquisition registers the spatially extended spin density into the
finite `N`-cell k-space record `Finset.univ : ImageRecord (ZMod N)`. -/
def kSpaceRegistration (N : ℕ) [NeZero N] : ImageRegistration (ZMod N → ℂ) (ZMod N) where
  toRecord _ := Finset.univ

/-- **Landauer floor for `N`-sample k-space registration:**
Writing an `N`-sample k-space record in a thermal registrar at `kT > 0` dissipates at least
`N · kT · log 2` of heat. -/
theorem kSpace_registration_landauer_floor (N : ℕ) [NeZero N]
    (reg : Registration.Registrar (ZMod N)) (ρ : ZMod N → ℂ) :
    (N : ℝ) * (reg.kT * Real.log 2) ≤ (kSpaceRegistration N).heat reg ρ := by
  have h := imageRecord_landauer_floor reg ((kSpaceRegistration N).toRecord ρ)
  simpa [kSpaceRegistration, Registration.RecordMap.heat, ZMod.card] using h

/-- **Channel-rank lower bound for voxel resolution:**
Separating `N` independent voxel channels through a diagonal `d`-channel record requires `N ≤ d`
(direct consequence of `Whole.diagonal_record_lower`). -/
theorem kSpace_channel_rank_lower {N d : ℕ}
    (h : Whole.RecordRestriction (Whole.channelProduct (Fin N)) (Whole.channelProduct (Fin d))) :
    N ≤ d :=
  finite_voxel_channel_lower h

end NeuroImaging.KSpace

#print axioms NeuroImaging.KSpace.continuumKSpace_constant_gradient
#print axioms NeuroImaging.KSpace.fov_eq_N_mul_resolution
#print axioms NeuroImaging.KSpace.kSpaceSignal1D_apply
#print axioms NeuroImaging.KSpace.dft1D_inversion
#print axioms NeuroImaging.KSpace.kSpace3D_inversion
#print axioms NeuroImaging.KSpace.undersampleKSpace_eq_dft_fold
#print axioms NeuroImaging.KSpace.aliasing_wrapAround
#print axioms NeuroImaging.KSpace.nyquist_no_aliasing
#print axioms NeuroImaging.KSpace.aliasing_creates_record_collision
#print axioms NeuroImaging.KSpace.kSpace1D_hermitian_symmetry
#print axioms NeuroImaging.KSpace.kSpace3D_hermitian_symmetry
#print axioms NeuroImaging.KSpace.partialFourier_reconstructs_real_object
#print axioms NeuroImaging.KSpace.uncorrelated_avg_variance
#print axioms NeuroImaging.KSpace.snr_scales_voxelVolume_and_sqrt_time
#print axioms NeuroImaging.KSpace.snr_discrete_averages
#print axioms NeuroImaging.KSpace.kSpace_registration_landauer_floor
#print axioms NeuroImaging.KSpace.kSpace_channel_rank_lower
