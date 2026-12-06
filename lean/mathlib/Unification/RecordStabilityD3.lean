import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Unification.Polya
import Unification.RecordLocalityD3

/-!
# Three Spatial Dimensions from Record Stability (`d = 3`)

This module formalizes the mathematical spine of the record-stability bracketing of spatial
dimension `d = 3`.

## Records-and-cuts reading (CONJECTURE)

The physical identification of these mathematical stability criteria with the persistence of
physical records in spacetime is a **CONJECTURE** (records-and-cuts reading):

1. **Transience (`d ≥ 3`, lower bound):** A written mark is not endlessly overwritten by its own
   diffusive spread. Importing the combinatorial simple random walk on `ℤ^d` directly from
   `Unification.Polya`, `Summable (Polya.returnProb d)` holds **if and only if `d > 2`**
   (`transient_iff_polya`), with zero assumed return-probability asymptotic. We also keep the
   parametric local-CLT `p n ~ c · n^(-d/2)` lemma `transience_iff` for general diffusive sequences.
2. **Bound stability (`d ≤ 3`, upper bound):** Bound records hold together under central
   attraction. Using the physically exact attractive radial Green's potential
   `vEffGreen L d r = L^2 / (2 r^2) + RecordLocalityD3.attractiveGreenPotential d r` on `r > 0`:
   - `d = 1`: linear confining potential `r` (formally stable minimum at `r₀ = L^(2/3)`; note
     `SO(1)` has no rotational angular momentum and 1D is nonlocal/all-to-all);
   - `d = 2`: logarithmic potential `log r`, which **does** possess a unique strictly stable
     circular orbit at `r₀ = L` with `V_eff''(L) = 2 / L^2 > 0` (`ehrenfest_d2_log_stable`);
   - `d ≥ 3`: power-law potential `-r^(2 - d)` (`vEff L d`), which admits a circular orbit that
     is a strict local minimum (positive second derivative at the critical radius) if and only if
     `d < 4` (`ehrenfest_circular_stable_iff`, `ehrenfest_strict_local_min_iff`). At `d = 4`, the
     centrifugal and attractive powers coincide (`r^(-2)`): for `L^2 ≠ 2` there is no critical
     radius at all, and for `L^2 = 2` the effective potential vanishes identically on `(0, ∞)` with
     zero second derivative and zero energy (`ehrenfest_d4_degenerate`), so no strict local minimum
     or negative-energy bound circular orbit exists.
   Across **all** integer spatial dimensions `d ≥ 1`, `vEffGreen L d` admits a stable circular
   orbit if and only if `d < 4` (`ehrenfest_green_stable_iff`, `ehrenfest_green_strict_local_min_iff`).
3. **Unique bracket (`d = 3`):** For integer spatial dimensions `d ≥ 1`, combining combinatorial
   Pólya transience (`Summable (Polya.returnProb d)`, killing `d = 1, 2`) and radial Green's
   orbital stability (`vEffGreen L d`, killing `d ≥ 4`) uniquely selects `d = 3`
   (`record_stable_dimension_polya_green`, `record_stable_dimension_polya_green_strict_min`).
   (Whole-to-record framing: spatial dimension belongs to the record, not to the whole.)

## Additional documented citations (not formalized here)

Two further classical dimension-selecting results support the same `d = 3` records-and-cuts
conjecture and are left as documented citations:

- **Topological records (`d = 3`):** Nontrivial tame knots of `S¹` exist in `ℝ³` and untie in
  `ℝ^d` for all `d ≥ 4` (codimension `d - 1 ≥ 3`; E. C. Zeeman 1963; D. Rolfsen 1976/2003); in 3D
  ideal fluid dynamics, vortex-line linking is measured by conserved helicity (H. K. Moffatt 1969).
- **Sharp signal propagation (odd `d ≥ 3`):** Huygens' strong principle (no trailing wake inside
  the light cone) holds for the standard wave equation only in odd spatial dimensions `d ≥ 3`
  (J. Hadamard 1923; R. Courant & D. Hilbert 1962; L. C. Evans 2010).

## Credits

- **G. Pólya (1921)**, *Mathematische Annalen* 84, 149–160 (random-walk recurrence/transience).
- **P. Ehrenfest (1917/1918)**, *Proc. KNAW* 20(I), 200–209; **Ehrenfest (1920)**, *Ann. Phys.*
  366(5), 440–446 (instability of central-force orbits for `d ≥ 4`).
- **F. R. Tangherlini (1963)**, *Il Nuovo Cimento* 27(3), 636–651 (`d`-dimensional Schwarzschild
  and hydrogen stability).
- **M. Tegmark (1997)**, *Class. Quantum Grav.* 14(4), L69–L75 (compilation of dimensional
  stability constraints).
-/

namespace Unification.RecordStabilityD3

open Filter Topology
open scoped Asymptotics

noncomputable section

/-! ## 1. Ehrenfest effective-potential stability (`d ≥ 3`, `L > 0`) -/

/-- Normalized `d ≥ 3` attractive power-law central potential `V(r) = -r^(2 - d)` for `r > 0`.
Note: for `d = 1, 2` this power-law formula is NOT the radial Green's potential (it is repulsive
in 1D and constant in 2D); use `RecordLocalityD3.attractiveGreenPotential` / `vEffGreen` when
quantifying over all integer dimensions `d ≥ 1`. -/
def potential (d r : ℝ) : ℝ :=
  -(r ^ (2 - d))

/-- Effective radial potential `V_eff(r) = L^2 / (2 r^2) + V(r)` for the `d ≥ 3` power-law
potential `potential d`. For all integer spatial dimensions `d ≥ 1` (including linear 1D and
logarithmic 2D radial Green's functions), use `vEffGreen`. -/
def vEff (L d r : ℝ) : ℝ :=
  L ^ 2 / (2 * r ^ 2) + potential d r

/-- Analytic formula for the first radial derivative `V_eff'(r)` on `r > 0`. -/
def vEffDeriv (L d r : ℝ) : ℝ :=
  -(L ^ 2) * r ^ (-3 : ℝ) + (d - 2) * r ^ (1 - d)

/-- Analytic formula for the second radial derivative `V_eff''(r)` on `r > 0`. -/
def vEffSecondDeriv (L d r : ℝ) : ℝ :=
  3 * L ^ 2 * r ^ (-4 : ℝ) - (d - 2) * (d - 1) * r ^ (-d)

lemma hasDerivAt_centrifugal {L r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => L ^ 2 / (2 * x ^ 2)) (-(L ^ 2) * r ^ (-3 : ℝ)) r := by
  have hrne : r ≠ 0 := hr.ne'
  have hpow : HasDerivAt (fun x : ℝ => x ^ (2 : ℕ)) (2 * r ^ (1 : ℕ)) r := by
    simpa using hasDerivAt_pow 2 r
  have hden : HasDerivAt (fun x : ℝ => 2 * x ^ (2 : ℕ)) (2 * (2 * r ^ (1 : ℕ))) r :=
    hpow.const_mul 2
  have hden_ne : 2 * r ^ (2 : ℕ) ≠ 0 := by positivity
  have hinv := (hden.inv hden_ne).const_mul (L ^ 2)
  have hfun : (fun y : ℝ => L ^ 2 * (fun x : ℝ => 2 * x ^ (2 : ℕ))⁻¹ y) =
      (fun x : ℝ => L ^ 2 / (2 * x ^ (2 : ℕ))) := by
    funext x
    simp [div_eq_mul_inv]
  rw [hfun] at hinv
  convert hinv using 1
  have hr3 : r ^ (-3 : ℝ) = (r ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [hr3]
  field_simp [hrne]

lemma hasDerivAt_potential {d r : ℝ} (hr : 0 < r) :
    HasDerivAt (potential d) ((d - 2) * r ^ (1 - d)) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (2 - d)) ((2 - d) * r ^ ((2 - d) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hfun : potential d = -(fun x : ℝ => x ^ (2 - d)) := by
    funext x
    rfl
  rw [hfun]
  convert h1.neg using 1
  have hexp : (2 - d) - 1 = 1 - d := by ring
  rw [hexp]
  ring

/-- The effective potential `vEff L d` is differentiable on `(0, ∞)` with derivative `vEffDeriv`. -/
theorem hasDerivAt_vEff {L d r : ℝ} (hr : 0 < r) :
    HasDerivAt (vEff L d) (vEffDeriv L d r) r := by
  unfold vEff vEffDeriv
  exact (hasDerivAt_centrifugal hr).add (hasDerivAt_potential hr)

/-- Exact first derivative of `vEff L d` at any positive radius `r > 0`. -/
theorem deriv_vEff {L d r : ℝ} (hr : 0 < r) :
    deriv (vEff L d) r = vEffDeriv L d r :=
  (hasDerivAt_vEff hr).deriv

/-- The first derivative formula `vEffDeriv L d` has derivative `vEffSecondDeriv L d` on `(0, ∞)`. -/
theorem hasDerivAt_vEffDeriv {L d r : ℝ} (hr : 0 < r) :
    HasDerivAt (vEffDeriv L d) (vEffSecondDeriv L d r) r := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-3 : ℝ)) ((-3 : ℝ) * r ^ ((-3 : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (1 - d)) ((1 - d) * r ^ ((1 - d) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hsum := (h1.const_mul (-(L ^ 2))).add (h2.const_mul (d - 2))
  have hfun : vEffDeriv L d =
      (fun y : ℝ => -(L ^ 2) * y ^ (-3 : ℝ)) + (fun y : ℝ => (d - 2) * y ^ (1 - d)) := by
    funext x
    rfl
  rw [hfun]
  convert hsum using 1
  unfold vEffSecondDeriv
  have he1 : (-3 : ℝ) - 1 = -4 := by norm_num
  have he2 : (1 - d) - 1 = -d := by ring
  rw [he1, he2]
  ring

/-- Exact second derivative of `vEff L d` at any positive radius `r > 0`. -/
theorem deriv_deriv_vEff {L d r : ℝ} (hr : 0 < r) :
    deriv (deriv (vEff L d)) r = vEffSecondDeriv L d r := by
  have heq : deriv (vEff L d) =ᶠ[𝓝 r] vEffDeriv L d := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact deriv_vEff hx
  rw [heq.deriv_eq]
  exact (hasDerivAt_vEffDeriv hr).deriv

/-- A positive radius `r₀ > 0` is a critical point of `vEff L d` if and only if
`L^2 = (d - 2) * r₀^(4 - d)`. -/
theorem vEff_deriv_eq_zero_iff {L d r₀ : ℝ} (hr₀ : 0 < r₀) :
    deriv (vEff L d) r₀ = 0 ↔ L ^ 2 = (d - 2) * r₀ ^ (4 - d) := by
  rw [deriv_vEff hr₀, vEffDeriv]
  have hpos : 0 < r₀ ^ (3 : ℝ) := Real.rpow_pos_of_pos hr₀ 3
  have hmul : r₀ ^ (3 : ℝ) * (-(L ^ 2) * r₀ ^ (-3 : ℝ) + (d - 2) * r₀ ^ (1 - d)) =
      -(L ^ 2) + (d - 2) * r₀ ^ (4 - d) := by
    have h1 : r₀ ^ (3 : ℝ) * r₀ ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_add hr₀]
      norm_num
    have h2 : r₀ ^ (3 : ℝ) * r₀ ^ (1 - d) = r₀ ^ (4 - d) := by
      rw [← Real.rpow_add hr₀]
      congr 1
      ring
    calc
      r₀ ^ (3 : ℝ) * (-(L ^ 2) * r₀ ^ (-3 : ℝ) + (d - 2) * r₀ ^ (1 - d))
        = -(L ^ 2) * (r₀ ^ (3 : ℝ) * r₀ ^ (-3 : ℝ)) +
            (d - 2) * (r₀ ^ (3 : ℝ) * r₀ ^ (1 - d)) := by ring
      _ = -(L ^ 2) + (d - 2) * r₀ ^ (4 - d) := by rw [h1, h2]; ring
  constructor
  · intro h
    have h0 : -(L ^ 2) + (d - 2) * r₀ ^ (4 - d) = 0 := by rw [← hmul, h, mul_zero]
    linarith
  · intro h
    have h0 : r₀ ^ (3 : ℝ) * (-(L ^ 2) * r₀ ^ (-3 : ℝ) + (d - 2) * r₀ ^ (1 - d)) = 0 := by
      rw [hmul, h]
      ring
    exact (mul_eq_zero.mp h0).resolve_left hpos.ne'

/-- At any critical radius `r₀ > 0`, the second derivative of `vEff L d` factors exactly as
`(d - 2) * (4 - d) * r₀^(-d)`. -/
theorem vEff_second_deriv_at_crit {L d r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcrit : deriv (vEff L d) r₀ = 0) :
    deriv (deriv (vEff L d)) r₀ = (d - 2) * (4 - d) * r₀ ^ (-d) := by
  have hLsq : L ^ 2 = (d - 2) * r₀ ^ (4 - d) := (vEff_deriv_eq_zero_iff hr₀).mp hcrit
  rw [deriv_deriv_vEff hr₀, vEffSecondDeriv, hLsq]
  have hpow : r₀ ^ (4 - d) * r₀ ^ (-4 : ℝ) = r₀ ^ (-d) := by
    rw [← Real.rpow_add hr₀]
    congr 1
    ring
  calc
    3 * ((d - 2) * r₀ ^ (4 - d)) * r₀ ^ (-4 : ℝ) - (d - 2) * (d - 1) * r₀ ^ (-d)
      = 3 * (d - 2) * (r₀ ^ (4 - d) * r₀ ^ (-4 : ℝ)) - (d - 2) * (d - 1) * r₀ ^ (-d) := by ring
    _ = 3 * (d - 2) * r₀ ^ (-d) - (d - 2) * (d - 1) * r₀ ^ (-d) := by rw [hpow]
    _ = (d - 2) * (4 - d) * r₀ ^ (-d) := by ring

/-- At any critical radius `r₀ > 0`, the circular-orbit energy equals `((d - 4) / 2) * r₀^(2 - d)`:
strictly negative (bound) iff `d < 4`, zero at `d = 4`, and positive (unbound) for `d > 4`. -/
theorem vEff_at_crit {L d r₀ : ℝ} (hr₀ : 0 < r₀) (hcrit : deriv (vEff L d) r₀ = 0) :
    vEff L d r₀ = ((d - 4) / 2) * r₀ ^ (2 - d) := by
  have hLsq : L ^ 2 = (d - 2) * r₀ ^ (4 - d) := (vEff_deriv_eq_zero_iff hr₀).mp hcrit
  unfold vEff potential
  rw [hLsq]
  have hr2 : r₀ ^ (2 : ℕ) = r₀ ^ (2 : ℝ) := (Real.rpow_natCast r₀ 2).symm
  have hdiv : r₀ ^ (4 - d) / r₀ ^ (2 : ℝ) = r₀ ^ (2 - d) := by
    rw [← Real.rpow_sub hr₀]
    congr 1
    ring
  rw [hr2]
  calc
    (d - 2) * r₀ ^ (4 - d) / (2 * r₀ ^ (2 : ℝ)) + -(r₀ ^ (2 - d))
      = ((d - 2) / 2) * (r₀ ^ (4 - d) / r₀ ^ (2 : ℝ)) - r₀ ^ (2 - d) := by ring
    _ = ((d - 2) / 2) * r₀ ^ (2 - d) - r₀ ^ (2 - d) := by rw [hdiv]
    _ = ((d - 4) / 2) * r₀ ^ (2 - d) := by ring

/-- At any critical radius `r₀ > 0` for `d ≥ 3`, the second derivative `V_eff''(r₀)` is strictly
positive if and only if `d < 4`. -/
theorem ehrenfest_second_deriv_pos_iff {L d r₀ : ℝ} (hd : 3 ≤ d) (hr₀ : 0 < r₀)
    (hcrit : deriv (vEff L d) r₀ = 0) :
    0 < deriv (deriv (vEff L d)) r₀ ↔ d < 4 := by
  rw [vEff_second_deriv_at_crit hr₀ hcrit]
  have hd2 : 0 < d - 2 := by linarith
  have hpow : 0 < r₀ ^ (-d) := Real.rpow_pos_of_pos hr₀ (-d)
  constructor
  · intro hpos
    by_contra hlt
    have hge : 4 ≤ d := le_of_not_gt hlt
    have hle : (d - 2) * (4 - d) * r₀ ^ (-d) ≤ 0 := by
      have : (d - 2) * (4 - d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd2.le (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg this hpow.le
    linarith
  · intro hlt
    have h4d : 0 < 4 - d := by linarith
    positivity

/-- For `d ≥ 3` with `d ≠ 4` and `L > 0`, there is a unique positive critical radius
`r₀ = (L^2 / (d - 2))^(1 / (4 - d))`. -/
theorem ehrenfest_crit_exists_unique {L d : ℝ} (hd : 3 ≤ d) (hd4 : d ≠ 4) (hL : 0 < L) :
    ∃! r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L d) r₀ = 0 := by
  have hd2 : 0 < d - 2 := by linarith
  have h4d : 4 - d ≠ 0 := sub_ne_zero.mpr hd4.symm
  let r₀ : ℝ := (L ^ 2 / (d - 2)) ^ ((4 - d)⁻¹)
  have hbase : 0 < L ^ 2 / (d - 2) := div_pos (sq_pos_of_pos hL) hd2
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hbase _
  refine ⟨r₀, ⟨hr₀, ?_⟩, ?_⟩
  · rw [vEff_deriv_eq_zero_iff hr₀]
    have hpow : r₀ ^ (4 - d) = L ^ 2 / (d - 2) := by
      dsimp [r₀]
      rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ h4d, Real.rpow_one]
    rw [hpow]
    field_simp [hd2.ne']
  · rintro r ⟨hr, hcrit⟩
    have hLsq : L ^ 2 = (d - 2) * r ^ (4 - d) := (vEff_deriv_eq_zero_iff hr).mp hcrit
    have hrpow : r ^ (4 - d) = L ^ 2 / (d - 2) := by
      rw [hLsq]
      field_simp [hd2.ne']
    calc
      r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ = r ^ ((4 - d) * (4 - d)⁻¹) := by rw [mul_inv_cancel₀ h4d]
      _ = (r ^ (4 - d)) ^ ((4 - d)⁻¹) := Real.rpow_mul hr.le _ _
      _ = r₀ := by rw [hrpow]

/-- Explicit handling of the degenerate boundary dimension `d = 4`:
- if `L^2 ≠ 2`, `vEff L 4` has no positive critical radius at all;
- if `L^2 = 2`, `vEff L 4` vanishes identically on `(0, ∞)` with zero first and second derivatives;
- in every case (`L > 0`), there is no positive critical radius with positive second derivative,
  no negative-energy critical radius (no circular bound orbit), and no strict local minimum. -/
theorem ehrenfest_d4_degenerate {L : ℝ} (_hL : 0 < L) :
    (L ^ 2 ≠ 2 → ∀ r : ℝ, 0 < r → deriv (vEff L 4) r ≠ 0) ∧
    (L ^ 2 = 2 → ∀ r : ℝ, 0 < r →
      vEff L 4 r = 0 ∧ deriv (vEff L 4) r = 0 ∧ deriv (deriv (vEff L 4)) r = 0) ∧
    (¬ ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L 4) r₀ = 0 ∧ 0 < deriv (deriv (vEff L 4)) r₀) ∧
    (¬ ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L 4) r₀ = 0 ∧ vEff L 4 r₀ < 0) ∧
    (¬ ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff L 4 r₀ < vEff L 4 r) := by
  have h1 : L ^ 2 ≠ 2 → ∀ r : ℝ, 0 < r → deriv (vEff L 4) r ≠ 0 := by
    intro hne r hr hcrit
    have h := (vEff_deriv_eq_zero_iff hr).mp hcrit
    norm_num at h
    exact hne h
  have h2 : L ^ 2 = 2 → ∀ r : ℝ, 0 < r →
      vEff L 4 r = 0 ∧ deriv (vEff L 4) r = 0 ∧ deriv (deriv (vEff L 4)) r = 0 := by
    intro heq r hr
    have hcrit : deriv (vEff L 4) r = 0 := by
      rw [vEff_deriv_eq_zero_iff hr]
      norm_num [heq]
    have hv : vEff L 4 r = 0 := by
      rw [vEff_at_crit hr hcrit]
      norm_num
    have h2d : deriv (deriv (vEff L 4)) r = 0 := by
      rw [vEff_second_deriv_at_crit hr hcrit]
      norm_num
    exact ⟨hv, hcrit, h2d⟩
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · rintro ⟨r₀, hr₀, hcrit, hpos⟩
    have h0 : deriv (deriv (vEff L 4)) r₀ = 0 := by
      rw [vEff_second_deriv_at_crit hr₀ hcrit]
      norm_num
    linarith
  · rintro ⟨r₀, hr₀, hcrit, hneg⟩
    have h0 : vEff L 4 r₀ = 0 := by
      rw [vEff_at_crit hr₀ hcrit]
      norm_num
    linarith
  · rintro ⟨r₀, hr₀, hstrict⟩
    have hmin : IsLocalMin (vEff L 4) r₀ := by
      filter_upwards [hstrict] with r hr
      by_cases heq : r = r₀
      · subst heq; exact le_rfl
      · exact (hr heq).le
    have hcrit : deriv (vEff L 4) r₀ = 0 := hmin.deriv_eq_zero
    have hL2 : L ^ 2 = 2 := by
      have h := (vEff_deriv_eq_zero_iff hr₀).mp hcrit
      norm_num at h
      exact h
    rcases Metric.eventually_nhds_iff.mp (hstrict.and (Ioi_mem_nhds hr₀)) with ⟨ε, hε, hball⟩
    let r₁ : ℝ := r₀ + ε / 2
    have hdist : dist r₁ r₀ < ε := by
      rw [Real.dist_eq]
      dsimp [r₁]
      rw [show r₀ + ε / 2 - r₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
    have ⟨hlt, hr₁⟩ := hball hdist
    have hne : r₁ ≠ r₀ := by dsimp [r₁]; linarith
    have hv0 : vEff L 4 r₀ = 0 := (h2 hL2 r₀ hr₀).1
    have hv1 : vEff L 4 r₁ = 0 := (h2 hL2 r₁ hr₁).1
    have := hlt hne
    linarith

/-- Sign of `V_eff'(r)` relative to a critical radius `r₀ > 0` for `3 ≤ d < 4`: strictly negative
on `(0, r₀)` and strictly positive on `(r₀, ∞)`, making `r₀` a strict global minimum on `(0, ∞)`. -/
theorem ehrenfest_strict_global_min_of_lt_four {L d r₀ : ℝ} (hd : 3 ≤ d) (hd4 : d < 4)
    (hr₀ : 0 < r₀) (hcrit : deriv (vEff L d) r₀ = 0) :
    ∀ r : ℝ, 0 < r → r ≠ r₀ → vEff L d r₀ < vEff L d r := by
  have hd2 : 0 < d - 2 := by linarith
  have h4d : 0 < 4 - d := by linarith
  have hLsq : L ^ 2 = (d - 2) * r₀ ^ (4 - d) := (vEff_deriv_eq_zero_iff hr₀).mp hcrit
  have hcont : ContinuousOn (vEff L d) (Set.Ioi 0) := fun x hx =>
    (hasDerivAt_vEff hx).continuousAt.continuousWithinAt
  have hderiv_sign : ∀ x : ℝ, 0 < x →
      deriv (vEff L d) x = x ^ (-3 : ℝ) * ((d - 2) * (x ^ (4 - d) - r₀ ^ (4 - d))) := by
    intro x hx
    rw [deriv_vEff hx, vEffDeriv, hLsq]
    have hpow : x ^ (-3 : ℝ) * x ^ (4 - d) = x ^ (1 - d) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    calc
      -((d - 2) * r₀ ^ (4 - d)) * x ^ (-3 : ℝ) + (d - 2) * x ^ (1 - d)
        = -((d - 2) * r₀ ^ (4 - d)) * x ^ (-3 : ℝ) +
            (d - 2) * (x ^ (-3 : ℝ) * x ^ (4 - d)) := by rw [hpow]
      _ = x ^ (-3 : ℝ) * ((d - 2) * (x ^ (4 - d) - r₀ ^ (4 - d))) := by ring
  have hanti : StrictAntiOn (vEff L d) (Set.Ioc 0 r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀)
      (hcont.mono Set.Ioc_subset_Ioi_self) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [hderiv_sign x hx.1]
    have hpowlt : x ^ (4 - d) < r₀ ^ (4 - d) := Real.rpow_lt_rpow hx.1.le hx.2 h4d
    have hneg : (d - 2) * (x ^ (4 - d) - r₀ ^ (4 - d)) < 0 :=
      mul_neg_of_pos_of_neg hd2 (sub_neg.mpr hpowlt)
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) hneg
  have hmono : StrictMonoOn (vEff L d) (Set.Ici r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici r₀)
      (hcont.mono fun x hx => lt_of_lt_of_le hr₀ hx) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hr₀ hx
    rw [hderiv_sign x hx0]
    have hpowlt : r₀ ^ (4 - d) < x ^ (4 - d) := Real.rpow_lt_rpow hr₀.le hx h4d
    have hpos : 0 < (d - 2) * (x ^ (4 - d) - r₀ ^ (4 - d)) :=
      mul_pos hd2 (sub_pos.mpr hpowlt)
    exact mul_pos (Real.rpow_pos_of_pos hx0 _) hpos
  intro r hr hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hr, hlt.le⟩ ⟨hr₀, le_rfl⟩ hlt
  · exact hmono (Set.mem_Ici.mpr (le_refl r₀)) (Set.mem_Ici.mpr hgt.le) hgt

/-- **Ehrenfest (1917) circular-orbit stability theorem (second-derivative form):**
For real spatial dimension `d ≥ 3`, angular momentum `L > 0`, and normalized attractive potential
`V(r) = -r^(2 - d)`, the effective potential `V_eff(r) = L^2 / (2 r^2) + V(r)` admits a positive
critical radius `r₀ > 0` with strictly positive second derivative `V_eff''(r₀) > 0` if and only if
`d < 4`. -/
theorem ehrenfest_circular_stable_iff {d L : ℝ} (hd : 3 ≤ d) (hL : 0 < L) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L d) r₀ = 0 ∧
      0 < deriv (deriv (vEff L d)) r₀) ↔ d < 4 := by
  constructor
  · rintro ⟨r₀, hr₀, hcrit, hpos⟩
    exact (ehrenfest_second_deriv_pos_iff hd hr₀ hcrit).mp hpos
  · intro hd4
    obtain ⟨r₀, ⟨hr₀, hcrit⟩, _⟩ := ehrenfest_crit_exists_unique hd (ne_of_lt hd4) hL
    exact ⟨r₀, hr₀, hcrit, (ehrenfest_second_deriv_pos_iff hd hr₀ hcrit).mpr hd4⟩

/-- **Ehrenfest (1917) circular-orbit stability theorem (strict local minimum form):**
For `d ≥ 3` and `L > 0`, `V_eff(r)` has a strict local minimum at a positive critical radius `r₀ > 0`
if and only if `d < 4`. For `d = 4`, no strict local minimum exists (flat if `L^2 = 2`, no critical
point if `L^2 ≠ 2`); for `d > 4`, the unique critical point is a strict local maximum
(`V_eff''(r₀) < 0`). -/
theorem ehrenfest_strict_local_min_iff {d L : ℝ} (hd : 3 ≤ d) (hL : 0 < L) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L d) r₀ = 0 ∧
      ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff L d r₀ < vEff L d r) ↔ d < 4 := by
  constructor
  · rintro ⟨r₀, hr₀, hcrit, hstrict⟩
    by_contra hlt
    have hge : 4 ≤ d := le_of_not_gt hlt
    rcases eq_or_lt_of_le hge with rfl | hd4
    · exact (ehrenfest_d4_degenerate hL).2.2.2.2 ⟨r₀, hr₀, hstrict⟩
    · -- For `d > 4`, `V_eff'(r) < 0` for all `r > r₀`, contradicting a local minimum at `r₀`.
      have hd2 : 0 < d - 2 := by linarith
      have hd4' : 0 < d - 4 := by linarith
      have hLsq : L ^ 2 = (d - 2) * r₀ ^ (4 - d) := (vEff_deriv_eq_zero_iff hr₀).mp hcrit
      have hcont : ContinuousOn (vEff L d) (Set.Ici r₀) := fun x hx =>
        (hasDerivAt_vEff (lt_of_lt_of_le hr₀ hx)).continuousAt.continuousWithinAt
      have hanti : StrictAntiOn (vEff L d) (Set.Ici r₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici r₀) hcont ?_
        intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 < x := lt_trans hr₀ hx
        rw [deriv_vEff hx0, vEffDeriv, hLsq]
        have hpow : x ^ (-3 : ℝ) * x ^ (4 - d) = x ^ (1 - d) := by
          rw [← Real.rpow_add hx0]
          congr 1
          ring
        have hrewrite :
            -((d - 2) * r₀ ^ (4 - d)) * x ^ (-3 : ℝ) + (d - 2) * x ^ (1 - d) =
              x ^ (-3 : ℝ) * ((d - 2) * (x ^ (4 - d) - r₀ ^ (4 - d))) := by
          calc
            -((d - 2) * r₀ ^ (4 - d)) * x ^ (-3 : ℝ) + (d - 2) * x ^ (1 - d)
              = -((d - 2) * r₀ ^ (4 - d)) * x ^ (-3 : ℝ) +
                  (d - 2) * (x ^ (-3 : ℝ) * x ^ (4 - d)) := by rw [hpow]
            _ = x ^ (-3 : ℝ) * ((d - 2) * (x ^ (4 - d) - r₀ ^ (4 - d))) := by ring
        rw [hrewrite]
        have hlt_pos : r₀ ^ (d - 4) < x ^ (d - 4) := Real.rpow_lt_rpow hr₀.le hx hd4'
        have hlt_neg : x ^ (4 - d) < r₀ ^ (4 - d) := by
          have hx_neg : x ^ (4 - d) = (x ^ (d - 4))⁻¹ := by
            rw [show 4 - d = -(d - 4) by ring, Real.rpow_neg hx0.le]
          have hr_neg : r₀ ^ (4 - d) = (r₀ ^ (d - 4))⁻¹ := by
            rw [show 4 - d = -(d - 4) by ring, Real.rpow_neg hr₀.le]
          rw [hx_neg, hr_neg]
          exact inv_strictAnti₀ (Real.rpow_pos_of_pos hr₀ _) hlt_pos
        exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx0 _)
          (mul_neg_of_pos_of_neg hd2 (sub_neg.mpr hlt_neg))
      rcases Metric.eventually_nhds_iff.mp hstrict with ⟨ε, hε, hball⟩
      let r₁ : ℝ := r₀ + ε / 2
      have hr₁_gt : r₀ < r₁ := by dsimp [r₁]; linarith
      have hdist : dist r₁ r₀ < ε := by
        rw [Real.dist_eq]
        dsimp [r₁]
        rw [show r₀ + ε / 2 - r₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]
        linarith
      have h1 : vEff L d r₀ < vEff L d r₁ := hball hdist (ne_of_gt hr₁_gt)
      have h2 : vEff L d r₁ < vEff L d r₀ :=
        hanti (Set.mem_Ici.mpr (le_refl r₀)) (Set.mem_Ici.mpr hr₁_gt.le) hr₁_gt
      linarith
  · intro hd4
    obtain ⟨r₀, ⟨hr₀, hcrit⟩, _⟩ := ehrenfest_crit_exists_unique hd (ne_of_lt hd4) hL
    refine ⟨r₀, hr₀, hcrit, ?_⟩
    filter_upwards [Ioi_mem_nhds hr₀] with r hr hne
    exact ehrenfest_strict_global_min_of_lt_four hd hd4 hr₀ hcrit r hr hne

/-! ## 1b. True radial Green's effective potential for all integer `d ≥ 1` (`d = 1` linear, `d = 2` log) -/

/-- Physically exact `ℕ`-indexed effective radial potential on `r > 0` using the true attractive
radial Green's potential `RecordLocalityD3.attractiveGreenPotential d`:
- `d = 1`: `L^2 / (2 r^2) + r` (linear confining potential; note `SO(1)` has no angular momentum),
- `d = 2`: `L^2 / (2 r^2) + Real.log r` (logarithmic potential; stable circular orbit at `r₀ = L`),
- `d ≥ 3`: `L^2 / (2 r^2) - r^(2 - d) = vEff L (d : ℝ) r`. -/
def vEffGreen (L : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  L ^ 2 / (2 * r ^ 2) + RecordLocalityD3.attractiveGreenPotential d r

theorem vEffGreen_of_ge_three {d : ℕ} (hd : 3 ≤ d) (L r : ℝ) :
    vEffGreen L d r = vEff L (d : ℝ) r := by
  unfold vEffGreen vEff potential
  rw [RecordLocalityD3.attractiveGreenPotential_of_ge_three hd]

theorem hasDerivAt_vEffGreen_one {L r : ℝ} (hr : 0 < r) :
    HasDerivAt (vEffGreen L 1) (-(L ^ 2) * r ^ (-3 : ℝ) + 1) r := by
  unfold vEffGreen
  exact (hasDerivAt_centrifugal hr).add
    (RecordLocalityD3.hasDerivAt_attractiveGreenPotential (by omega : 1 ≤ 1) hr)

theorem deriv_vEffGreen_one {L r : ℝ} (hr : 0 < r) :
    deriv (vEffGreen L 1) r = -(L ^ 2) * r ^ (-3 : ℝ) + 1 :=
  (hasDerivAt_vEffGreen_one hr).deriv

theorem deriv_deriv_vEffGreen_one {L r : ℝ} (hr : 0 < r) :
    deriv (deriv (vEffGreen L 1)) r = 3 * L ^ 2 * r ^ (-4 : ℝ) := by
  have heq : deriv (vEffGreen L 1) =ᶠ[𝓝 r] fun x : ℝ => -(L ^ 2) * x ^ (-3 : ℝ) + 1 := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact deriv_vEffGreen_one hx
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-3 : ℝ)) ((-3 : ℝ) * r ^ ((-3 : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun x : ℝ => -(L ^ 2) * x ^ (-3 : ℝ) + 1)
      (-(L ^ 2) * ((-3 : ℝ) * r ^ ((-3 : ℝ) - 1)) + 0) r :=
    (h1.const_mul (-(L ^ 2))).add (hasDerivAt_const r (1 : ℝ))
  rw [h2.deriv]
  have hexp : (-3 : ℝ) - 1 = -4 := by norm_num
  rw [hexp]
  ring

/-- In `d = 1`, the linear Green's effective potential `L^2 / (2 r^2) + r` (`L > 0`) has a unique
positive critical radius `r₀ = L^(2/3)` with strictly positive second derivative `3 L^2 r₀^(-4)`
and a strict global minimum on `(0, ∞)`. (Physical caveat: `SO(1)` is trivial, so there is no
rotational angular momentum in 1D; the linear potential is confining regardless.) -/
theorem ehrenfest_d1_linear_stable {L : ℝ} (hL : 0 < L) :
    let r₀ : ℝ := (L ^ 2) ^ ((1 : ℝ) / 3)
    0 < r₀ ∧
    deriv (vEffGreen L 1) r₀ = 0 ∧
    deriv (deriv (vEffGreen L 1)) r₀ = 3 * L ^ 2 * r₀ ^ (-4 : ℝ) ∧
    0 < deriv (deriv (vEffGreen L 1)) r₀ ∧
    (∀ r : ℝ, 0 < r → r ≠ r₀ → vEffGreen L 1 r₀ < vEffGreen L 1 r) := by
  intro r₀
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos hL2 _
  have hr₀3 : r₀ ^ (3 : ℝ) = L ^ 2 := by
    dsimp [r₀]
    rw [← Real.rpow_mul hL2.le]
    norm_num
  have hcrit : deriv (vEffGreen L 1) r₀ = 0 := by
    rw [deriv_vEffGreen_one hr₀, ← hr₀3]
    have hinv : r₀ ^ (3 : ℝ) * r₀ ^ (-3 : ℝ) = 1 := by
      rw [← Real.rpow_add hr₀]
      norm_num
    linarith
  have h2d : deriv (deriv (vEffGreen L 1)) r₀ = 3 * L ^ 2 * r₀ ^ (-4 : ℝ) :=
    deriv_deriv_vEffGreen_one hr₀
  have h2d_pos : 0 < deriv (deriv (vEffGreen L 1)) r₀ := by
    rw [h2d]
    have hpow : 0 < r₀ ^ (-4 : ℝ) := Real.rpow_pos_of_pos hr₀ _
    positivity
  have hderiv_sign : ∀ x : ℝ, 0 < x →
      deriv (vEffGreen L 1) x = x ^ (-3 : ℝ) * (x ^ (3 : ℝ) - r₀ ^ (3 : ℝ)) := by
    intro x hx
    rw [deriv_vEffGreen_one hx, ← hr₀3]
    have hxinv : x ^ (-3 : ℝ) * x ^ (3 : ℝ) = 1 := by
      rw [← Real.rpow_add hx]
      norm_num
    calc
      -(r₀ ^ (3 : ℝ)) * x ^ (-3 : ℝ) + 1
        = -(r₀ ^ (3 : ℝ)) * x ^ (-3 : ℝ) + x ^ (-3 : ℝ) * x ^ (3 : ℝ) := by rw [hxinv]
      _ = x ^ (-3 : ℝ) * (x ^ (3 : ℝ) - r₀ ^ (3 : ℝ)) := by ring
  have hcont : ContinuousOn (vEffGreen L 1) (Set.Ioi 0) := fun x hx =>
    (hasDerivAt_vEffGreen_one hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (vEffGreen L 1) (Set.Ioc 0 r₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r₀)
      (hcont.mono Set.Ioc_subset_Ioi_self) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [hderiv_sign x hx.1]
    have hlt : x ^ (3 : ℝ) < r₀ ^ (3 : ℝ) := Real.rpow_lt_rpow hx.1.le hx.2 (by norm_num)
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) (sub_neg.mpr hlt)
  have hmono : StrictMonoOn (vEffGreen L 1) (Set.Ici r₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici r₀)
      (hcont.mono fun x hx => lt_of_lt_of_le hr₀ hx) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hr₀ hx
    rw [hderiv_sign x hx0]
    have hlt : r₀ ^ (3 : ℝ) < x ^ (3 : ℝ) := Real.rpow_lt_rpow hr₀.le hx (by norm_num)
    exact mul_pos (Real.rpow_pos_of_pos hx0 _) (sub_pos.mpr hlt)
  refine ⟨hr₀, hcrit, h2d, h2d_pos, fun r hr hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hr, hlt.le⟩ ⟨hr₀, le_rfl⟩ hlt
  · exact hmono (Set.mem_Ici.mpr (le_refl r₀)) (Set.mem_Ici.mpr hgt.le) hgt

theorem hasDerivAt_vEffGreen_two {L r : ℝ} (hr : 0 < r) :
    HasDerivAt (vEffGreen L 2) (-(L ^ 2) * r ^ (-3 : ℝ) + r⁻¹) r := by
  unfold vEffGreen
  exact (hasDerivAt_centrifugal hr).add
    (RecordLocalityD3.hasDerivAt_attractiveGreenPotential (by omega : 1 ≤ 2) hr)

theorem deriv_vEffGreen_two {L r : ℝ} (hr : 0 < r) :
    deriv (vEffGreen L 2) r = -(L ^ 2) * r ^ (-3 : ℝ) + r⁻¹ :=
  (hasDerivAt_vEffGreen_two hr).deriv

theorem deriv_deriv_vEffGreen_two {L r : ℝ} (hr : 0 < r) :
    deriv (deriv (vEffGreen L 2)) r = 3 * L ^ 2 * r ^ (-4 : ℝ) - r ^ (-2 : ℝ) := by
  have heq : deriv (vEffGreen L 2) =ᶠ[𝓝 r] fun x : ℝ => -(L ^ 2) * x ^ (-3 : ℝ) + x⁻¹ := by
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact deriv_vEffGreen_two hx
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-3 : ℝ)) ((-3 : ℝ) * r ^ ((-3 : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
  have h3 : HasDerivAt (fun x : ℝ => -(L ^ 2) * x ^ (-3 : ℝ) + x⁻¹)
      (-(L ^ 2) * ((-3 : ℝ) * r ^ ((-3 : ℝ) - 1)) + -(r ^ 2)⁻¹) r :=
    (h1.const_mul (-(L ^ 2))).add h2
  rw [h3.deriv]
  have hexp1 : (-3 : ℝ) - 1 = -4 := by norm_num
  have hr2 : r ^ (-2 : ℝ) = (r ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [hexp1, hr2]
  ring

/-- **2D Logarithmic Circular Orbit Stability:**
In `d = 2`, the true radial Green's effective potential `L^2 / (2 r^2) + log r` (`L > 0`) **does**
possess a unique, strictly stable circular orbit at `r₀ = L`, with `V_eff''(L) = 2 / L^2 > 0` and
strict global minimum on `(0, ∞)`. (This corrects the bogus `d = 2` power-law formula `-r^0 = -1`;
`d = 2` is excluded by Pólya recurrence, NOT by orbital instability.) -/
theorem ehrenfest_d2_log_stable {L : ℝ} (hL : 0 < L) :
    0 < L ∧
    deriv (vEffGreen L 2) L = 0 ∧
    deriv (deriv (vEffGreen L 2)) L = 2 * L ^ (-2 : ℝ) ∧
    0 < deriv (deriv (vEffGreen L 2)) L ∧
    (∀ r : ℝ, 0 < r → r ≠ L → vEffGreen L 2 L < vEffGreen L 2 r) := by
  have hL3 : L ^ (-3 : ℝ) = (L ^ (3 : ℕ))⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL.le, Real.rpow_natCast]
  have hL4 : L ^ (-4 : ℝ) = (L ^ (4 : ℕ))⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL.le, Real.rpow_natCast]
  have hL2 : L ^ (-2 : ℝ) = (L ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hL.le, Real.rpow_natCast]
  have hcrit : deriv (vEffGreen L 2) L = 0 := by
    rw [deriv_vEffGreen_two hL, hL3]
    field_simp [hL.ne']
    ring
  have h2d : deriv (deriv (vEffGreen L 2)) L = 2 * L ^ (-2 : ℝ) := by
    rw [deriv_deriv_vEffGreen_two hL, hL4, hL2]
    field_simp [hL.ne']
    ring
  have h2d_pos : 0 < deriv (deriv (vEffGreen L 2)) L := by
    rw [h2d]
    have hpow : 0 < L ^ (-2 : ℝ) := Real.rpow_pos_of_pos hL _
    positivity
  have hderiv_sign : ∀ x : ℝ, 0 < x →
      deriv (vEffGreen L 2) x = x ^ (-3 : ℝ) * (x ^ 2 - L ^ 2) := by
    intro x hx
    rw [deriv_vEffGreen_two hx]
    have hx3 : x ^ (-3 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
    rw [hx3]
    field_simp [hx.ne']
    ring
  have hcont : ContinuousOn (vEffGreen L 2) (Set.Ioi 0) := fun x hx =>
    (hasDerivAt_vEffGreen_two hx).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (vEffGreen L 2) (Set.Ioc 0 L) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 L)
      (hcont.mono Set.Ioc_subset_Ioi_self) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [hderiv_sign x hx.1]
    have hlt : x ^ 2 < L ^ 2 := sq_lt_sq' (by linarith [hx.1]) hx.2
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx.1 _) (sub_neg.mpr hlt)
  have hmono : StrictMonoOn (vEffGreen L 2) (Set.Ici L) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici L)
      (hcont.mono fun x hx => lt_of_lt_of_le hL hx) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans hL hx
    rw [hderiv_sign x hx0]
    have hlt : L ^ 2 < x ^ 2 := sq_lt_sq' (by linarith) hx
    exact mul_pos (Real.rpow_pos_of_pos hx0 _) (sub_pos.mpr hlt)
  refine ⟨hL, hcrit, h2d, h2d_pos, fun r hr hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hr, hlt.le⟩ ⟨hL, le_rfl⟩ hlt
  · exact hmono (Set.mem_Ici.mpr (le_refl L)) (Set.mem_Ici.mpr hgt.le) hgt

/-- **Ehrenfest stability across ALL integer spatial dimensions `d ≥ 1` using the true radial
Green's potential (`vEffGreen`):**
For `1 ≤ d` and `L > 0`, `vEffGreen L d` admits a positive critical radius `r₀ > 0` with strictly
positive second derivative `V_eff''(r₀) > 0` **if and only if `d < 4`** (holding in `d = 1, 2, 3`,
failing at `d = 4` and `d ≥ 5`). -/
theorem ehrenfest_green_stable_iff {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
      0 < deriv (deriv (vEffGreen L d)) r₀) ↔ d < 4 := by
  rcases d with _ | _ | _ | k
  · omega
  · constructor
    · intro _; omega
    · intro _
      have h1 := ehrenfest_d1_linear_stable hL
      exact ⟨(L ^ 2) ^ ((1 : ℝ) / 3), h1.1, h1.2.1, h1.2.2.2.1⟩
  · constructor
    · intro _; omega
    · intro _
      have h2 := ehrenfest_d2_log_stable hL
      exact ⟨L, h2.1, h2.2.1, h2.2.2.2.1⟩
  · have hd3 : 3 ≤ k + 3 := by omega
    have hfun : vEffGreen L (k + 3) = vEff L ((k + 3 : ℕ) : ℝ) :=
      funext (vEffGreen_of_ge_three hd3 L)
    rw [hfun, ehrenfest_circular_stable_iff (by exact_mod_cast hd3) hL]
    norm_cast

/-- Strict-local-minimum form of `ehrenfest_green_stable_iff` across all integer `d ≥ 1`. -/
theorem ehrenfest_green_strict_local_min_iff {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    (∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
      ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEffGreen L d r₀ < vEffGreen L d r) ↔ d < 4 := by
  rcases d with _ | _ | _ | k
  · omega
  · constructor
    · intro _; omega
    · intro _
      have h1 := ehrenfest_d1_linear_stable hL
      refine ⟨(L ^ 2) ^ ((1 : ℝ) / 3), h1.1, h1.2.1, ?_⟩
      filter_upwards [Ioi_mem_nhds h1.1] with r hr hne
      exact h1.2.2.2.2 r hr hne
  · constructor
    · intro _; omega
    · intro _
      have h2 := ehrenfest_d2_log_stable hL
      refine ⟨L, h2.1, h2.2.1, ?_⟩
      filter_upwards [Ioi_mem_nhds h2.1] with r hr hne
      exact h2.2.2.2.2 r hr hne
  · have hd3 : 3 ≤ k + 3 := by omega
    have hfun : vEffGreen L (k + 3) = vEff L ((k + 3 : ℕ) : ℝ) :=
      funext (vEffGreen_of_ge_three hd3 L)
    rw [hfun, ehrenfest_strict_local_min_iff (by exact_mod_cast hd3) hL]
    norm_cast

/-! ## 2. Pólya transience criterion from local-CLT return asymptotics -/

/-- **Pólya (1921) transience criterion (two-sided asymptotic form):**
Given a return-probability sequence `p : ℕ → ℝ` obeying an eventual two-sided power-law bound
`c₁ · n^(-d/2) ≤ p n ≤ c₂ · n^(-d/2)` with `c₁, c₂ > 0` (the local-CLT return-probability
asymptotic for a diffusive spread in `d` spatial dimensions), the expected number of returns is
finite (`Summable p`, transience) if and only if `d > 2`.

In the records-and-cuts reading (CONJECTURE), `Summable p` means a written mark is not revisited
infinitely often by its own spread. -/
theorem transience_iff {d c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) {p : ℕ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-(d / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-(d / 2))) :
    Summable p ↔ 2 < d := by
  have hpseries : Summable (fun n : ℕ => ((n : ℝ) ^ (d / 2))⁻¹) ↔ 2 < d := by
    rw [Real.summable_nat_rpow_inv]
    constructor <;> intro h <;> linarith
  rcases eventually_atTop.mp (hp.and (eventually_ge_atTop 1)) with ⟨N, hN⟩
  have htail : ∀ k : ℕ,
      c₁ * (((k + N : ℕ) : ℝ) ^ (d / 2))⁻¹ ≤ p (k + N) ∧
      p (k + N) ≤ c₂ * (((k + N : ℕ) : ℝ) ^ (d / 2))⁻¹ := by
    intro k
    have hk := (hN (k + N) (Nat.le_add_left N k)).1
    rwa [Real.rpow_neg (Nat.cast_nonneg (k + N))] at hk
  rw [← hpseries, ← summable_nat_add_iff (f := p) N,
    ← summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ (d / 2))⁻¹) N]
  constructor
  · intro hsum
    have hlow : Summable (fun k : ℕ => c₁ * (((k + N : ℕ) : ℝ) ^ (d / 2))⁻¹) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg hc₁.le (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
        (fun k => (htail k).1)
        hsum
    exact (summable_mul_left_iff hc₁.ne').mp hlow
  · intro hsum
    have hup : Summable (fun k : ℕ => c₂ * (((k + N : ℕ) : ℝ) ^ (d / 2))⁻¹) :=
      hsum.mul_left c₂
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => (htail k).2) hup
    exact le_trans
      (mul_nonneg hc₁.le (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (htail k).1

/-- Corollary of `transience_iff` when the return probability satisfies the asymptotic equivalence
`p n ~ c · n^(-d/2)` (`c > 0`). -/
theorem transience_iff_isEquivalent {d c : ℝ} (hc : 0 < c) {p : ℕ → ℝ}
    (hp : p ~[atTop] fun n : ℕ => c * (n : ℝ) ^ (-(d / 2))) :
    Summable p ↔ 2 < d := by
  have hlo := hp.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
  have htwo : ∀ᶠ n : ℕ in atTop,
      (c / 2) * (n : ℝ) ^ (-(d / 2)) ≤ p n ∧ p n ≤ (3 * c / 2) * (n : ℝ) ^ (-(d / 2)) := by
    filter_upwards [hlo, eventually_ge_atTop 1] with n hn hge
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hge
    have hpos : 0 < c * (n : ℝ) ^ (-(d / 2)) := mul_pos hc (Real.rpow_pos_of_pos hn0 _)
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hpos, abs_le] at hn
    constructor <;> linarith
  exact transience_iff (half_pos hc) (by linarith) htwo

/-! ## 3. Three spatial dimensions from transience + bound stability (`d = 3`) -/

/-- Transience dimension predicate (`d > 2`): in the records-and-cuts reading (CONJECTURE),
a written mark is not revisited infinitely often by its own diffusive spread (Pólya 1921). -/
def transient (d : ℕ) : Prop :=
  2 < d

/-- Bound-stability dimension predicate (`d < 4`): in the records-and-cuts reading (CONJECTURE),
bound records hold together under central attraction (Ehrenfest 1917, Tangherlini 1963). -/
def boundStable (d : ℕ) : Prop :=
  d < 4

/-- Tie-in of `transient d` to Pólya's transience criterion (`transience_iff`). -/
theorem transient_iff_summable {d : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {p : ℕ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2))) :
    transient d ↔ Summable p := by
  rw [transience_iff hc₁ hc₂ hp, transient]
  norm_cast

/-- Tie-in of `boundStable d` to Ehrenfest's effective-potential stability theorem
(`ehrenfest_circular_stable_iff`) for `d ≥ 3`. -/
theorem boundStable_iff_ehrenfest {d : ℕ} (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L) :
    boundStable d ↔
      ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L (d : ℝ)) r₀ = 0 ∧
        0 < deriv (deriv (vEff L (d : ℝ))) r₀ := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [ehrenfest_circular_stable_iff hdR hL, boundStable]
  norm_cast

/-- **Record-stable dimension theorem (integer `d ≥ 1`):**
For integer spatial dimension `d ≥ 1`, a dimension is both transient (`d > 2`) and bound-stable
(`d < 4`) if and only if `d = 3`.

**CONJECTURE (physical identification):** Identifying transience with non-overwrite of written
marks and Ehrenfest/Tangherlini orbital stability with persistence of bound records brackets
physical record-bearing space to `d = 3` (Pólya 1921, Ehrenfest 1917, Tangherlini 1963,
Tegmark 1997). -/
theorem record_stable_dimension {d : ℕ} (_hd : 1 ≤ d) :
    (transient d ∧ boundStable d) ↔ d = 3 := by
  unfold transient boundStable
  omega

/-- Tie-in of `transient d` directly to the combinatorial simple random walk on `ℤ^d` from
`Unification.Polya` (`Polya.not_summable_returnProb_iff`), with zero assumed return-probability
asymptotic. -/
theorem transient_iff_polya (d : ℕ) :
    transient d ↔ Summable (Polya.returnProb d) := by
  have hnot := Polya.not_summable_returnProb_iff d
  unfold transient
  constructor
  · intro hgt
    by_contra hns
    have hle : d ≤ 2 := hnot.mp hns
    omega
  · intro hsum
    by_contra hle
    have hns : ¬ Summable (Polya.returnProb d) := hnot.mpr (by omega)
    exact hns hsum

/-- **Record-stable dimension theorem (discharged combinatorial Pólya + true radial Green's
potential):**
For integer spatial dimension `d ≥ 1` and angular momentum `L > 0`, combining:
1. transience of the combinatorial simple random walk on `ℤ^d` (`Summable (Polya.returnProb d)`,
   proved in `Unification.Polya` with zero assumed `n^(-d/2)` asymptotic — killing `d = 1, 2`), and
2. circular-orbit stability under the true `d`-dimensional attractive radial Green's potential
   `vEffGreen L d` (`r` in 1D, `log r` in 2D, `-r^(2 - d)` in `d ≥ 3` — killing `d ≥ 4`),
uniquely selects `d = 3`.

**CONJECTURE (physical identification):** Identifying Pólya transience and central-force orbital
stability with persistence of physical records in a spatial record is a CONJECTURE. -/
theorem record_stable_dimension_polya_green {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    (Summable (Polya.returnProb d) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
        0 < deriv (deriv (vEffGreen L d)) r₀) ↔ d = 3 := by
  rw [← transient_iff_polya d, ehrenfest_green_stable_iff hd hL]
  exact record_stable_dimension hd

/-- Strict-local-minimum variant of `record_stable_dimension_polya_green`. -/
theorem record_stable_dimension_polya_green_strict_min {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    (Summable (Polya.returnProb d) ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEffGreen L d) r₀ = 0 ∧
        ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEffGreen L d r₀ < vEffGreen L d r) ↔ d = 3 := by
  rw [← transient_iff_polya d, ehrenfest_green_strict_local_min_iff hd hL]
  exact record_stable_dimension hd

/-- Parametric local-CLT / `d ≥ 3`-potential variant retained for downstream compatibility:
for any integer dimension `d ≥ 1`, angular momentum `L > 0`, and return-probability sequence `p`
obeying `c₁ · n^(-d/2) ≤ p n ≤ c₂ · n^(-d/2)` eventually (`c₁, c₂ > 0`), `p` is summable
(transience, forcing `d ≥ 3` where `vEff` coincides with `vEffGreen`) and `vEff` has a stable
circular orbit (`V_eff''(r₀) > 0`) if and only if `d = 3`.
Prefer `record_stable_dimension_polya_green` when working with the exact simple random walk and
true radial Green's potentials across all `d ≥ 1` (see also `ehrenfest_d2_log_stable` and
`twoD_log_potential_has_stable_circular_orbit` for the 2D logarithmic potential). -/
theorem record_stable_dimension_analytic {d : ℕ} (hd : 1 ≤ d) {L c₁ c₂ : ℝ}
    (hL : 0 < L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {p : ℕ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2))) :
    (Summable p ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L (d : ℝ)) r₀ = 0 ∧
        0 < deriv (deriv (vEff L (d : ℝ))) r₀) ↔ d = 3 := by
  constructor
  · rintro ⟨hsum, hstab⟩
    have ht : transient d := (transient_iff_summable hc₁ hc₂ hp).mpr hsum
    have hd3 : 3 ≤ d := ht
    have hb : boundStable d := (boundStable_iff_ehrenfest hd3 hL).mpr hstab
    exact (record_stable_dimension hd).mp ⟨ht, hb⟩
  · rintro rfl
    have ht : transient 3 := by unfold transient; omega
    have hb : boundStable 3 := by unfold boundStable; omega
    exact ⟨(transient_iff_summable hc₁ hc₂ hp).mp ht,
      (boundStable_iff_ehrenfest ht hL).mp hb⟩

/-- Strict-local-minimum variant of `record_stable_dimension_analytic`: `Summable p` and existence
of a strict local minimum of `V_eff` at a positive critical radius hold simultaneously if and only
if `d = 3`. -/
theorem record_stable_dimension_strict_min {d : ℕ} (hd : 1 ≤ d) {L c₁ c₂ : ℝ}
    (hL : 0 < L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {p : ℕ → ℝ}
    (hp : ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ) ^ (-((d : ℝ) / 2)) ≤ p n ∧ p n ≤ c₂ * (n : ℝ) ^ (-((d : ℝ) / 2))) :
    (Summable p ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ deriv (vEff L (d : ℝ)) r₀ = 0 ∧
        ∀ᶠ r in 𝓝 r₀, r ≠ r₀ → vEff L (d : ℝ) r₀ < vEff L (d : ℝ) r) ↔ d = 3 := by
  constructor
  · rintro ⟨hsum, hmin⟩
    have ht : transient d := (transient_iff_summable hc₁ hc₂ hp).mpr hsum
    have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d from ht)
    have hd4R : (d : ℝ) < 4 := (ehrenfest_strict_local_min_iff hdR hL).mp hmin
    have hb : boundStable d := by exact_mod_cast hd4R
    exact (record_stable_dimension hd).mp ⟨ht, hb⟩
  · rintro rfl
    have ht : transient 3 := by unfold transient; omega
    exact ⟨(transient_iff_summable hc₁ hc₂ hp).mp ht,
      (ehrenfest_strict_local_min_iff (by norm_num) hL).mpr (by norm_num)⟩

/-- True 2D effective radial potential `V_eff,2D(r) = L²/(2r²) + κ ln r` from the 2D logarithmic
Green's function `κ ln r`. -/
def vEff2D (L κ r : ℝ) : ℝ :=
  L ^ 2 / (2 * r ^ 2) + κ * Real.log r

/-- **Honesty check for `d = 2` (`twoD_log_potential_has_stable_circular_orbit`):**
Unlike the formal placeholder `vEff L 2 r = L²/(2r²) - 1`, the true 2D gravitational/electrostatic
logarithmic potential `vEff2D L κ r = L²/(2r²) + κ ln r` (`L, κ > 0`) **does** possess a linearly
stable circular orbit at `r₀ = L / √κ > 0`, with `V_eff''(r₀) = 2 κ² / L² > 0`. Thus `d = 2` is
excluded by recurrence/non-locality (`L1`), NOT by Ehrenfest orbital instability. -/
theorem twoD_log_potential_has_stable_circular_orbit {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ) :
    let r₀ : ℝ := L / Real.sqrt κ
    0 < r₀ ∧
    deriv (vEff2D L κ) r₀ = 0 ∧
    deriv (deriv (vEff2D L κ)) r₀ = 2 * κ ^ 2 / L ^ 2 ∧
    0 < deriv (deriv (vEff2D L κ)) r₀ := by
  intro r₀
  have hsqrt : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
  have hr₀ : 0 < r₀ := div_pos hL hsqrt
  have hDeriv1 : ∀ r : ℝ, 0 < r →
      HasDerivAt (vEff2D L κ) (-(L ^ 2) * r ^ (-3 : ℝ) + κ / r) r := by
    intro r hr
    have hrne : r ≠ 0 := hr.ne'
    have h1 : HasDerivAt (fun x : ℝ => L ^ 2 / (2 * x ^ 2)) (-(L ^ 2) * r ^ (-3 : ℝ)) r := by
      have hp : HasDerivAt (fun x : ℝ => (L ^ 2 / 2) * x ^ (-2 : ℝ))
          ((L ^ 2 / 2) * ((-2 : ℝ) * r ^ ((-2 : ℝ) - 1))) r :=
        ((Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hrne)).const_mul (L ^ 2 / 2))
      have heq : (fun x : ℝ => (L ^ 2 / 2) * x ^ (-2 : ℝ)) =ᶠ[𝓝 r]
          (fun x : ℝ => L ^ 2 / (2 * x ^ 2)) := by
        filter_upwards [Ioi_mem_nhds hr] with x hx
        have hxne : x ≠ 0 := hx.ne'
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le]
        norm_num
        field_simp [hxne]
      refine hp.congr_of_eventuallyEq heq.symm |> fun h => ?_
      convert h using 1
      norm_num
      ring
    have h2 : HasDerivAt (fun x : ℝ => κ * Real.log x) (κ / r) r := by
      convert (Real.hasDerivAt_log hrne).const_mul κ using 1
      ring
    exact h1.add h2
  have hEq1 : deriv (vEff2D L κ) =ᶠ[𝓝 r₀] (fun r : ℝ => -(L ^ 2) * r ^ (-3 : ℝ) + κ / r) := by
    filter_upwards [Ioi_mem_nhds hr₀] with r hr
    exact (hDeriv1 r hr).deriv
  have hd1_val : deriv (vEff2D L κ) r₀ = -(L ^ 2) * r₀ ^ (-3 : ℝ) + κ / r₀ :=
    (hDeriv1 r₀ hr₀).deriv
  have hd1_zero : deriv (vEff2D L κ) r₀ = 0 := by
    rw [hd1_val]
    have hsqrt_sq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
    rw [show r₀ ^ (-3 : ℝ) = (r₀ ^ 3)⁻¹ by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le]; norm_num]
    dsimp [r₀]
    field_simp [hL.ne', hsqrt.ne']
    nlinarith [hsqrt_sq]
  have hd2_at : HasDerivAt (fun r : ℝ => -(L ^ 2) * r ^ (-3 : ℝ) + κ / r)
      (3 * L ^ 2 * r₀ ^ (-4 : ℝ) - κ / r₀ ^ 2) r₀ := by
    have h1 : HasDerivAt (fun x : ℝ => -(L ^ 2) * x ^ (-3 : ℝ))
        (-(L ^ 2) * ((-3 : ℝ) * r₀ ^ ((-3 : ℝ) - 1))) r₀ :=
      (Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl hr₀.ne')).const_mul _
    have h2 : HasDerivAt (fun x : ℝ => κ * x⁻¹) (κ * (-(r₀ ^ 2)⁻¹)) r₀ :=
      (hasDerivAt_inv hr₀.ne').const_mul κ
    have h2' : HasDerivAt (fun x : ℝ => κ / x) (-κ / r₀ ^ 2) r₀ := by
      simpa [div_eq_mul_inv] using h2
    convert h1.add h2' using 1
    norm_num
    ring
  have hd2_val : deriv (deriv (vEff2D L κ)) r₀ = 3 * L ^ 2 * r₀ ^ (-4 : ℝ) - κ / r₀ ^ 2 := by
    rw [hEq1.deriv_eq]
    exact hd2_at.deriv
  have hd2_eq : deriv (deriv (vEff2D L κ)) r₀ = 2 * κ ^ 2 / L ^ 2 := by
    rw [hd2_val]
    have hsqrt_sq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
    rw [show r₀ ^ (-4 : ℝ) = (r₀ ^ 4)⁻¹ by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr₀.le]; norm_num]
    dsimp [r₀]
    field_simp [hL.ne', hsqrt.ne']
    nlinarith [hsqrt_sq, mul_self_nonneg κ]
  refine ⟨hr₀, hd1_zero, hd2_eq, ?_⟩
  rw [hd2_eq]
  positivity

end

end Unification.RecordStabilityD3

#print axioms Unification.RecordStabilityD3.hasDerivAt_vEff
#print axioms Unification.RecordStabilityD3.deriv_vEff
#print axioms Unification.RecordStabilityD3.hasDerivAt_vEffDeriv
#print axioms Unification.RecordStabilityD3.deriv_deriv_vEff
#print axioms Unification.RecordStabilityD3.vEff_deriv_eq_zero_iff
#print axioms Unification.RecordStabilityD3.vEff_second_deriv_at_crit
#print axioms Unification.RecordStabilityD3.vEff_at_crit
#print axioms Unification.RecordStabilityD3.ehrenfest_second_deriv_pos_iff
#print axioms Unification.RecordStabilityD3.ehrenfest_crit_exists_unique
#print axioms Unification.RecordStabilityD3.ehrenfest_d4_degenerate
#print axioms Unification.RecordStabilityD3.ehrenfest_strict_global_min_of_lt_four
#print axioms Unification.RecordStabilityD3.ehrenfest_circular_stable_iff
#print axioms Unification.RecordStabilityD3.ehrenfest_strict_local_min_iff
#print axioms Unification.RecordStabilityD3.transience_iff
#print axioms Unification.RecordStabilityD3.transience_iff_isEquivalent
#print axioms Unification.RecordStabilityD3.transient_iff_summable
#print axioms Unification.RecordStabilityD3.boundStable_iff_ehrenfest
#print axioms Unification.RecordStabilityD3.record_stable_dimension
#print axioms Unification.RecordStabilityD3.record_stable_dimension_analytic
#print axioms Unification.RecordStabilityD3.record_stable_dimension_strict_min
#print axioms Unification.RecordStabilityD3.ehrenfest_d1_linear_stable
#print axioms Unification.RecordStabilityD3.ehrenfest_d2_log_stable
#print axioms Unification.RecordStabilityD3.ehrenfest_green_stable_iff
#print axioms Unification.RecordStabilityD3.ehrenfest_green_strict_local_min_iff
#print axioms Unification.RecordStabilityD3.transient_iff_polya
#print axioms Unification.RecordStabilityD3.record_stable_dimension_polya_green
#print axioms Unification.RecordStabilityD3.record_stable_dimension_polya_green_strict_min
#print axioms Unification.RecordStabilityD3.twoD_log_potential_has_stable_circular_orbit
