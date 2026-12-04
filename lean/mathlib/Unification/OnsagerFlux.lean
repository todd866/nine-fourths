import Unification.Triads
import Unification.RecordAnomalyD
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The Energy-Conserving Half of Onsager's Conjecture in Fourier / Shell Flux Form

This module formalises in Lean the Fourier / Littlewood–Paley shell-flux proof of the
energy-conserving half of Onsager's conjecture on a periodic torus of arbitrary record-domain
dimension `d : ℕ`, first on arbitrary negation-closed finite Fourier truncations (`Finset`) and
then extended to square-summable infinite Fourier series (`ℓ²(ℤᵈ)`):

- **Bridges (cited plainly):**
  - Constantin, P., E, W. and Titi, E. S. (1994), "Onsager's conjecture on the energy conservation
    for solutions of Euler's equation", *Comm. Math. Phys.* 165, 207–209,
    doi:10.1007/BF02099744.
  - Cheskidov, A., Constantin, P., Friedlander, S. and Shvydkoy, R. (2008), "Energy conservation
    and Onsager's conjecture for the Euler equations", *Nonlinearity* 21, 1233–1252,
    doi:10.1088/0951-7715/21/6/005.

- **Framing (record-domain dimension and grain):**
  Dimension belongs to the record domain: the torus `𝕋ᵈ` is a record domain of dimension `d`, and
  every definition and theorem below holds for general `d : ℕ` while specialising definitionally
  (`rfl`) at `d = 3` to `Unification.Triads`.
  In the record reading, persistent dissipation needs structure at arbitrarily fine scales: a
  field with a finite grain (finitely many active Fourier modes bounded by `K₀`) has zero energy
  flux `Π_K = 0` for all `K` beyond its grain (and zero nonlinear mode generation above `2 K₀`),
  while a field whose dyadic shell amplitudes decay faster than `K_n^{-1/3}` (`α > 1/3`) has
  `Π_K → 0` as `K → ∞` and therefore cannot carry a dissipative flux anomaly.

- **Main results:**
  1. **Energy flux `Π_K` and scale-transfer identity (`energyFlux`, `energyFlux3_eq_energyFlux`,
     `energyFlux_eq_neg_highPass`, `energyFlux_eq_symm_triad_sum`):**
     Using the piecewise-linear Littlewood–Paley radial low-pass weight `w_K(k)` (`= 1` for
     `|k| ≤ K`, `= 0` for `|k| ≥ 2K`, Lipschitz constant `1 / K`), we define `Π_K(u)` via the
     Euler trilinear form `triForm` over closed triads `p + q + r = 0` (matching
     `Unification.Triads.triForm` at `d = 3`). Inviscid energy conservation gives
     `Π_K(u) = -Re T(u, u, highPass K u)`, and incompressibility (`k · û(k) = 0`) symmetrises
     `Π_K(u)` into a commutator difference `w_K(r) - w_K(q)` bounded on every triad by
     `min(|p|, |q|, |r|) ‖û(p)‖₂ ‖û(q)‖₂ ‖û(r)‖₂`.
  2. **Finite-grain corollaries (`navierQuad_eq_zero_above_two_mul`,
     `energyFlux_eq_zero_above_grain`, `energyFlux_eq_zero_above_two_mul_grain`,
     `energyFluxInf_eq_zero_above_two_mul_grain`):**
     If `û(k) = 0` for `|k| > K₀`, the quadratic Euler nonlinearity `navierQuad T u u k` vanishes
     for all `|k| > 2 K₀` (exact triad generation cutoff `2 K₀`), and the energy flux `Π_K(u)`
     vanishes for all `K ≥ K₀` with `K > 0` — hence in particular for all `K > 2 K₀` (`K₀ ≥ 0`).
  3. **Dyadic shell locality bound (`young_triad_shell_bound`, `energyFlux_abs_le_localized_shells`,
     `energyFlux_abs_le_window_mul_K`):**
     Defining the Fourier `ℓ^{3/2}` shell amplitude `A_n(u) = (∑_{k ∈ Δ_n} ‖û(k)‖₂^{3/2})^{2/3}`
     (Hausdorff–Young Fourier partner of `‖u_n‖_{L³(𝕋ᵈ)}`), Young's convolution inequality on
     closed triads and the CCFS locality estimate yield
     `|Π_K(u)| ≤ 416 ∑_n 2^{-(2/3)|n - J|} A_n(u)³ K_n` (`K_n = 2ⁿ`, `2^J ≤ K < 2^{J+1}`).
  4. **Besov-type decay `K^{1 - 3α}` and vanishing flux for `α > 1/3`
     (`energyFlux_abs_le_besov`, `uniform_energyFlux_tendsto_zero_of_besov`,
     `energyFluxInf_abs_le_besov`, `energyFluxInf_tendsto_zero_of_besov`,
     `no_flux_anomaly_inf_of_besov`):**
     Under the genuine coefficient decay hypothesis `A_n(u) ≤ M K_n^{-α}`, for `0 < α < 1` and
     `K ≥ 1` we prove `|Π_K(u)| ≤ C'(α) M³ K^{1 - 3α}` uniformly across all finite truncations
     and record dimensions `d`, and for all `α > 1/3` we prove `lim_{K → ∞} Π_K(u) = 0` both
     uniformly across truncation families and for square-summable infinite Fourier fields on `𝕋ᵈ`.
-/

namespace Unification.OnsagerFlux

open Finset Filter Unification.RecordAnomalyD
open scoped BigOperators Topology

noncomputable section

open Classical

set_option linter.unusedSectionVars false

/-! ## Section 1: Wavenumbers, Mode Norms, and Littlewood–Paley Radial Cutoffs -/

/-- Euclidean wavenumber magnitude `|k| = √(∑_j k_j²)` on the `d`-dimensional torus dual `ℤᵈ`. -/
def waveNorm {d : ℕ} (k : WaveVecD d) : ℝ :=
  Real.sqrt (waveNormSq k : ℝ)

/-- Euclidean vector norm `‖v‖₂ = √(∑_j |v_j|²)` of a complex Fourier velocity mode `v ∈ ℂᵈ`. -/
def modeNorm {d : ℕ} (v : VecD d) : ℝ :=
  Real.sqrt (∑ j : Fin d, Complex.normSq (v j))

theorem waveNormSq_nonneg {d : ℕ} (k : WaveVecD d) : 0 ≤ waveNormSq k :=
  Finset.sum_nonneg fun j _ => mul_self_nonneg (k j)

theorem waveNormSq_cast_eq {d : ℕ} (k : WaveVecD d) :
    (waveNormSq k : ℝ) = ∑ j : Fin d, (k j : ℝ) ^ 2 := by
  unfold waveNormSq
  push_cast
  refine Finset.sum_congr rfl fun j _ => by ring

theorem waveNorm_nonneg {d : ℕ} (k : WaveVecD d) : 0 ≤ waveNorm k :=
  Real.sqrt_nonneg _

@[simp]
theorem waveNorm_zero {d : ℕ} : waveNorm (0 : WaveVecD d) = 0 := by
  simp [waveNorm, waveNormSq]

@[simp]
theorem waveNorm_neg {d : ℕ} (k : WaveVecD d) : waveNorm (-k) = waveNorm k := by
  unfold waveNorm waveNormSq
  simp

theorem sq_waveNorm {d : ℕ} (k : WaveVecD d) :
    waveNorm k ^ 2 = (waveNormSq k : ℝ) :=
  Real.sq_sqrt (by exact_mod_cast waveNormSq_nonneg k)

theorem abs_coord_le_waveNorm {d : ℕ} (k : WaveVecD d) (j : Fin d) :
    |(k j : ℝ)| ≤ waveNorm k := by
  have hle : (k j : ℝ) ^ 2 ≤ (waveNormSq k : ℝ) := by
    rw [waveNormSq_cast_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) (Finset.mem_univ j)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle

/-- Every nonzero integer wavevector `k ∈ ℤᵈ \ {0}` has Euclidean magnitude `|k| ≥ 1`. -/
theorem waveNorm_ge_one_of_ne_zero {d : ℕ} {k : WaveVecD d} (hk : k ≠ 0) :
    1 ≤ waveNorm k := by
  have hne : ∃ j : Fin d, k j ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  rcases hne with ⟨j₀, hj₀⟩
  have hpos : (1 : ℤ) ≤ waveNormSq k := by
    have h1 : 1 ≤ k j₀ * k j₀ := by
      have hpos' : 0 < k j₀ * k j₀ := mul_self_pos.mpr hj₀
      omega
    have hle : k j₀ * k j₀ ≤ waveNormSq k :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (k j)) (Finset.mem_univ j₀)
    omega
  have hposR : (1 : ℝ) ≤ (waveNormSq k : ℝ) := by exact_mod_cast hpos
  simpa [waveNorm] using Real.sqrt_le_sqrt hposR

/-- Triangle inequality `|p + q| ≤ |p| + |q|` on `ℤᵈ`. -/
theorem waveNorm_add_le {d : ℕ} (p q : WaveVecD d) :
    waveNorm (p + q) ≤ waveNorm p + waveNorm q := by
  have hcs : (∑ j : Fin d, (p j : ℝ) * (q j : ℝ)) ^ 2 ≤
      (∑ j : Fin d, (p j : ℝ) ^ 2) * (∑ j : Fin d, (q j : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (p j : ℝ)) (fun j => (q j : ℝ))
  have hdot : ∑ j : Fin d, (p j : ℝ) * (q j : ℝ) ≤ waveNorm p * waveNorm q := by
    have h1 : ∑ j : Fin d, (p j : ℝ) * (q j : ℝ) ≤
        |(∑ j : Fin d, (p j : ℝ) * (q j : ℝ))| := le_abs_self _
    have h2 : |(∑ j : Fin d, (p j : ℝ) * (q j : ℝ))| ≤ waveNorm p * waveNorm q := by
      unfold waveNorm
      have hp_nn : (0 : ℝ) ≤ (waveNormSq p : ℝ) := by exact_mod_cast waveNormSq_nonneg p
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hp_nn]
      apply Real.sqrt_le_sqrt
      simpa [waveNormSq_cast_eq] using hcs
    exact h1.trans h2
  have hsq : waveNorm (p + q) ^ 2 ≤ (waveNorm p + waveNorm q) ^ 2 := by
    rw [sq_waveNorm, waveNormSq_cast_eq]
    have hexp : (∑ j : Fin d, ((p + q) j : ℝ) ^ 2) =
        (∑ j : Fin d, (p j : ℝ) ^ 2) + 2 * (∑ j : Fin d, (p j : ℝ) * (q j : ℝ)) +
          (∑ j : Fin d, (q j : ℝ) ^ 2) := by
      simp only [Pi.add_apply, Int.cast_add]
      calc
        ∑ j : Fin d, ((p j : ℝ) + (q j : ℝ)) ^ 2
            = ∑ j : Fin d, ((p j : ℝ) ^ 2 + 2 * ((p j : ℝ) * (q j : ℝ)) + (q j : ℝ) ^ 2) :=
              Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin d, (p j : ℝ) ^ 2) + 2 * (∑ j : Fin d, (p j : ℝ) * (q j : ℝ)) +
              (∑ j : Fin d, (q j : ℝ) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, ← waveNormSq_cast_eq p, ← waveNormSq_cast_eq q, ← sq_waveNorm p, ← sq_waveNorm q]
    nlinarith [waveNorm_nonneg p, waveNorm_nonneg q]
  nlinarith [waveNorm_nonneg (p + q), waveNorm_nonneg p, waveNorm_nonneg q]

/-- Reverse triangle inequality `||r| - |q|| ≤ |r - q|` on `ℤᵈ`. -/
theorem abs_waveNorm_sub_le {d : ℕ} (r q : WaveVecD d) :
    |waveNorm r - waveNorm q| ≤ waveNorm (r - q) := by
  have h1 : waveNorm r ≤ waveNorm (r - q) + waveNorm q := by
    simpa [sub_add_cancel] using waveNorm_add_le (r - q) q
  have h2 : waveNorm q ≤ waveNorm (q - r) + waveNorm r := by
    simpa [sub_add_cancel] using waveNorm_add_le (q - r) r
  have h3 : waveNorm (q - r) = waveNorm (r - q) := by
    have hn : q - r = -(r - q) := by abel
    rw [hn, waveNorm_neg]
  rw [abs_le]
  constructor <;> linarith

/-- In a closed triad `p + q + r = 0`, `||r| - |q|| ≤ |p|`. -/
theorem abs_waveNorm_sub_le_of_triad {d : ℕ} {p q r : WaveVecD d} (h : p + q + r = 0) :
    |waveNorm r - waveNorm q| ≤ waveNorm p := by
  have hr : r = -(p + q) := eq_neg_of_add_eq_zero_right h
  have hq : q = -(p + r) := by
    have h' : p + r + q = 0 := by rw [add_right_comm]; exact h
    exact eq_neg_of_add_eq_zero_right h'
  have h1 : waveNorm r ≤ waveNorm p + waveNorm q := by
    rw [hr, waveNorm_neg]
    exact waveNorm_add_le p q
  have h2 : waveNorm q ≤ waveNorm p + waveNorm r := by
    rw [hq, waveNorm_neg]
    exact waveNorm_add_le p r
  rw [abs_le]
  constructor <;> linarith

theorem modeNorm_nonneg {d : ℕ} (v : VecD d) : 0 ≤ modeNorm v :=
  Real.sqrt_nonneg _

@[simp]
theorem modeNorm_zero {d : ℕ} : modeNorm (0 : VecD d) = 0 := by
  simp [modeNorm]

theorem sq_modeNorm {d : ℕ} (v : VecD d) :
    modeNorm v ^ 2 = ∑ j : Fin d, Complex.normSq (v j) :=
  Real.sq_sqrt (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (v j))

@[simp]
theorem modeNorm_vecConj {d : ℕ} (v : VecD d) : modeNorm (vecConj v) = modeNorm v := by
  simp [modeNorm, vecConj]

theorem modeNorm_eq_zero_iff {d : ℕ} (v : VecD d) : modeNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : ∑ j : Fin d, Complex.normSq (v j) = 0 := by
      have := sq_modeNorm v
      nlinarith
    ext j
    have hj : Complex.normSq (v j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (v i)).mp hsq j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj
  · rintro rfl
    exact modeNorm_zero

/-- Cauchy–Schwarz bound `‖u · v‖ ≤ ‖u‖₂ ‖v‖₂` on `ℂᵈ`. -/
theorem norm_cDot_le {d : ℕ} (u v : VecD d) :
    ‖cDot u v‖ ≤ modeNorm u * modeNorm v := by
  have htri : ‖cDot u v‖ ≤ ∑ j : Fin d, ‖u j‖ * ‖v j‖ := by
    unfold cDot
    exact (norm_sum_le Finset.univ _).trans
      (Finset.sum_le_sum fun j _ => by rw [norm_mul])
  have hcs : (∑ j : Fin d, ‖u j‖ * ‖v j‖) ^ 2 ≤
      (∑ j : Fin d, ‖u j‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖u j‖) (fun j => ‖v j‖)
  have hns_u : (∑ j : Fin d, ‖u j‖ ^ 2) = ∑ j : Fin d, Complex.normSq (u j) :=
    Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq (u j)).symm
  have hns_v : (∑ j : Fin d, ‖v j‖ ^ 2) = ∑ j : Fin d, Complex.normSq (v j) :=
    Finset.sum_congr rfl fun j _ => (Complex.normSq_eq_norm_sq (v j)).symm
  have hsum_nn : 0 ≤ ∑ j : Fin d, ‖u j‖ * ‖v j‖ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hle : ∑ j : Fin d, ‖u j‖ * ‖v j‖ ≤ modeNorm u * modeNorm v := by
    unfold modeNorm
    rw [← Real.sqrt_sq hsum_nn,
      ← Real.sqrt_mul (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (u j))]
    apply Real.sqrt_le_sqrt
    simpa [hns_u, hns_v] using hcs
  exact htri.trans hle

/-- Cauchy–Schwarz bound `‖k · v‖ ≤ |k| ‖v‖₂` between `k ∈ ℤᵈ` and `v ∈ ℂᵈ`. -/
theorem norm_kDot_le {d : ℕ} (k : WaveVecD d) (v : VecD d) :
    ‖kDot k v‖ ≤ waveNorm k * modeNorm v := by
  let kc : VecD d := fun j => (k j : ℂ)
  have heq : kDot k v = cDot kc v := rfl
  have hkn : modeNorm kc = waveNorm k := by
    unfold modeNorm waveNorm
    congr 1
    rw [waveNormSq_cast_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [kc, Complex.normSq_intCast, sq]
  rw [heq, ← hkn]
  exact norm_cDot_le kc v

/-- Piecewise-linear Littlewood–Paley radial low-pass weight `w_K(k) = max(0, min(1, 2 - |k|/K))`.
Equals `1` on `|k| ≤ K`, `0` on `|k| ≥ 2K`, and has Lipschitz constant `1 / K` across `[K, 2K]`. -/
def lowPassWeight (K : ℝ) {d : ℕ} (k : WaveVecD d) : ℝ :=
  max 0 (min 1 (2 - waveNorm k / K))

theorem lowPassWeight_nonneg (K : ℝ) {d : ℕ} (k : WaveVecD d) :
    0 ≤ lowPassWeight K k :=
  le_max_left _ _

theorem lowPassWeight_le_one (K : ℝ) {d : ℕ} (k : WaveVecD d) :
    lowPassWeight K k ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

@[simp]
theorem lowPassWeight_neg (K : ℝ) {d : ℕ} (k : WaveVecD d) :
    lowPassWeight K (-k) = lowPassWeight K k := by
  simp [lowPassWeight]

theorem lowPassWeight_eq_one_of_le {K : ℝ} (hK : 0 < K) {d : ℕ} {k : WaveVecD d}
    (hk : waveNorm k ≤ K) :
    lowPassWeight K k = 1 := by
  unfold lowPassWeight
  have hdiv : waveNorm k / K ≤ 1 := (div_le_one hK).mpr hk
  have hmin : min 1 (2 - waveNorm k / K) = 1 := min_eq_left (by linarith)
  rw [hmin]
  exact max_eq_right (by norm_num)

theorem lowPassWeight_eq_zero_of_ge {K : ℝ} (hK : 0 < K) {d : ℕ} {k : WaveVecD d}
    (hk : 2 * K ≤ waveNorm k) :
    lowPassWeight K k = 0 := by
  unfold lowPassWeight
  have hdiv : 2 ≤ waveNorm k / K := (le_div_iff₀ hK).mpr hk
  have hmin : min 1 (2 - waveNorm k / K) = 2 - waveNorm k / K := min_eq_right (by linarith)
  rw [hmin]
  exact max_eq_left (by linarith)

theorem abs_lowPassWeight_sub_le_one (K : ℝ) {d : ℕ} (r q : WaveVecD d) :
    |lowPassWeight K r - lowPassWeight K q| ≤ 1 := by
  have hr0 := lowPassWeight_nonneg K r
  have hr1 := lowPassWeight_le_one K r
  have hq0 := lowPassWeight_nonneg K q
  have hq1 := lowPassWeight_le_one K q
  rw [abs_le]
  constructor <;> linarith

/-- Lipschitz bound `|w_K(r) - w_K(q)| ≤ ||r| - |q|| / K` for `K > 0`. -/
theorem abs_lowPassWeight_sub_le {K : ℝ} (hK : 0 < K) {d : ℕ} (r q : WaveVecD d) :
    |lowPassWeight K r - lowPassWeight K q| ≤ |waveNorm r - waveNorm q| / K := by
  unfold lowPassWeight
  set a := 2 - waveNorm r / K
  set b := 2 - waveNorm q / K
  have hclamp : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
    rcases le_total 1 a with ha1 | ha1 <;>
    rcases le_total 1 b with hb1 | hb1
    · simp [min_eq_left ha1, min_eq_left hb1]
    · rw [min_eq_left ha1, min_eq_right hb1]
      rcases le_total 0 b with hb0 | hb0
      · rw [max_eq_right (by norm_num), max_eq_right hb0]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_right (by norm_num), max_eq_left hb0]
        rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]
        linarith
    · rw [min_eq_right ha1, min_eq_left hb1]
      rcases le_total 0 a with ha0 | ha0
      · rw [max_eq_right ha0, max_eq_right (by norm_num)]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left ha0, max_eq_right (by norm_num)]
        rw [abs_of_nonpos (by norm_num), abs_of_nonpos (by linarith)]
        linarith
    · rw [min_eq_right ha1, min_eq_right hb1]
      rcases le_total 0 a with ha0 | ha0 <;>
      rcases le_total 0 b with hb0 | hb0
      · rw [max_eq_right ha0, max_eq_right hb0]
      · rw [max_eq_right ha0, max_eq_left hb0, sub_zero]
        rw [abs_of_nonneg ha0, abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left ha0, max_eq_right hb0]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · simp [max_eq_left ha0, max_eq_left hb0]
  have hab : |a - b| = |waveNorm r - waveNorm q| / K := by
    have hdiff : a - b = -(waveNorm r - waveNorm q) / K := by
      dsimp [a, b]
      ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos hK]
  exact hclamp.trans_eq hab

/-- Low-pass Littlewood–Paley projection `(S_{≤ K} û)(k) = w_K(k) û(k)` on a finite truncation `T`. -/
def lowPass {d : ℕ} (T : TruncD d) (K : ℝ) (u : ModeField T) : ModeField T :=
  fun k => (lowPassWeight K k.1 : ℂ) • u k

/-- Complementary high-pass projection `(S_{> K} û)(k) = (1 - w_K(k)) û(k)`. -/
def highPass {d : ℕ} (T : TruncD d) (K : ℝ) (u : ModeField T) : ModeField T :=
  fun k => ((1 - lowPassWeight K k.1 : ℝ) : ℂ) • u k

theorem lowPass_add_highPass {d : ℕ} (T : TruncD d) (K : ℝ) (u : ModeField T) :
    lowPass T K u + highPass T K u = u := by
  ext k j
  simp only [lowPass, highPass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

theorem lowPass_isIncomp {d : ℕ} (T : TruncD d) (K : ℝ) {u : ModeField T} (hu : IsIncomp T u) :
    IsIncomp T (lowPass T K u) := by
  intro k
  unfold lowPass kDot
  simp only [Pi.smul_apply, smul_eq_mul]
  have hk0 : ∑ j : Fin d, (k.1 j : ℂ) * u k j = 0 := hu k
  calc
    ∑ j : Fin d, (k.1 j : ℂ) * ((lowPassWeight K k.1 : ℂ) * u k j)
        = (lowPassWeight K k.1 : ℂ) * ∑ j : Fin d, (k.1 j : ℂ) * u k j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hk0, mul_zero]

theorem lowPass_isReal {d : ℕ} (T : TruncD d) (K : ℝ) {u : ModeField T} (hu : IsReal T u) :
    IsReal T (lowPass T K u) := by
  intro k
  ext j
  simp [lowPass, vecConj, hu k, lowPassWeight_neg]

theorem highPass_isIncomp {d : ℕ} (T : TruncD d) (K : ℝ) {u : ModeField T} (hu : IsIncomp T u) :
    IsIncomp T (highPass T K u) := by
  intro k
  unfold highPass kDot
  simp only [Pi.smul_apply, smul_eq_mul]
  have hk0 : ∑ j : Fin d, (k.1 j : ℂ) * u k j = 0 := hu k
  calc
    ∑ j : Fin d, (k.1 j : ℂ) * (((1 - lowPassWeight K k.1 : ℝ) : ℂ) * u k j)
        = ((1 - lowPassWeight K k.1 : ℝ) : ℂ) * ∑ j : Fin d, (k.1 j : ℂ) * u k j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hk0, mul_zero]

theorem highPass_isReal {d : ℕ} (T : TruncD d) (K : ℝ) {u : ModeField T} (hu : IsReal T u) :
    IsReal T (highPass T K u) := by
  intro k
  ext j
  simp [highPass, vecConj, hu k, lowPassWeight_neg]

/-! ## Section 2: Energy Flux `Π_K`, Scale-Transfer Balance, and `Unification.Triads` Equivalence -/

/-- The Euler energy flux `Π_K(u)` across wavenumber `K` on a `d`-dimensional torus record domain:
the rate at which the closed-triad Euler nonlinearity transfers kinetic energy out of low-pass
modes (`≤ K`) into high-pass modes (`> K`). -/
def energyFlux {d : ℕ} (T : TruncD d) (K : ℝ) (u : ModeField T) : ℝ :=
  (triForm T u u (lowPass T K u)).re

/-- Canonical embedding of a 3D `Unification.Triads.Truncation` as a `TruncD 3`. -/
def truncOfTriads (T : Unification.Triads.Truncation) : TruncD 3 :=
  ⟨T.K, T.neg_mem⟩

/-- 3D energy flux defined directly in terms of `Unification.Triads.triForm`. -/
def energyFlux3 (T : Unification.Triads.Truncation) (K : ℝ)
    (u : Unification.Triads.ModeField T) : ℝ :=
  (Unification.Triads.triForm T u u (fun k => (lowPassWeight K k.1 : ℂ) • u k)).re

/-- Definitional agreement between `energyFlux3` (`Unification.Triads`) and `energyFlux` at `d = 3`. -/
theorem energyFlux3_eq_energyFlux (T : Unification.Triads.Truncation) (K : ℝ)
    (u : Unification.Triads.ModeField T) :
    energyFlux3 T K u = energyFlux (truncOfTriads T) K u :=
  rfl

private lemma kDot_neg_d {d : ℕ} (k : WaveVecD d) (v : VecD d) : kDot (-k) v = -kDot k v := by
  simp [kDot, Finset.sum_neg_distrib]

private lemma kDot_add_left_d {d : ℕ} (p q : WaveVecD d) (v : VecD d) :
    kDot (p + q) v = kDot p v + kDot q v := by
  simp [kDot, add_mul, Finset.sum_add_distrib]

private lemma cDot_comm_d {d : ℕ} (u v : VecD d) : cDot u v = cDot v u := by
  unfold cDot
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma cDot_leray_of_incomp_d {d : ℕ} {k : WaveVecD d} {c : VecD d}
    (hc : kDot k c = 0) (v : VecD d) : cDot c (leray k v) = cDot c v := by
  calc
    cDot c (leray k v)
        = ∑ j : Fin d, (c j * v j - (kDot k v / (waveNormSq k : ℂ)) * ((k j : ℂ) * c j)) := by
          unfold cDot leray
          exact Finset.sum_congr rfl fun j _ => by ring
    _ = cDot c v - (kDot k v / (waveNormSq k : ℂ)) * kDot k c := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          rfl
    _ = cDot c v := by rw [hc, mul_zero, sub_zero]

private lemma triForm_eq_triad_sum_d {d : ℕ} (T : TruncD d) (a b c : ModeField T) :
    triForm T a b c =
      ∑ t ∈ closedTriads T,
        Complex.I * kDot t.2.1.1 (a t.1) *
          cDot (vecConj (c (T.neg t.2.2))) (leray t.2.2.1 (b t.2.1)) := by
  unfold triForm closedTriads
  rw [← Equiv.sum_comp T.negEquiv]
  have hstep :
      (∑ r : T.K, cDot (vecConj (c (T.neg r))) (navierQuad T a b (T.neg r))) =
        ∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (a p) *
              cDot (vecConj (c (T.neg r))) (leray r.1 (b q))
          else 0 := by
    trans (∑ r : T.K, ∑ p : T.K, ∑ q : T.K,
        if p.1 + q.1 + r.1 = 0 then
          Complex.I * kDot q.1 (a p) *
            cDot (vecConj (c (T.neg r))) (leray r.1 (b q))
        else 0)
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold navierQuad advectRaw
      have hleray_neg : ∀ v : VecD d, leray (-r.1) v = leray r.1 v := by
        intro v; ext j
        have hwn : waveNormSq (-r.1) = waveNormSq r.1 := by simp [waveNormSq]
        simp only [leray, kDot_neg_d, hwn, Pi.neg_apply, Int.cast_neg]
        ring
      have hleray_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → VecD d),
          leray r.1 (∑ i ∈ s, f i) = ∑ i ∈ s, leray r.1 (f i) := by
        intro ι s f
        induction s using Finset.cons_induction with
        | empty => ext j; simp [leray, kDot]
        | cons x s hx ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          ext j
          simp only [leray, Pi.add_apply, kDot, mul_add, Finset.sum_add_distrib]
          ring
      have hcDot_sum : ∀ {ι : Type} (s : Finset ι) (u₀ : VecD d) (f : ι → VecD d),
          cDot u₀ (∑ i ∈ s, f i) = ∑ i ∈ s, cDot u₀ (f i) := by
        intro ι s u₀ f
        unfold cDot
        simp only [Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [TruncD.neg_val, hleray_neg]
      rw [hleray_sum Finset.univ, hcDot_sum Finset.univ]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hleray_sum Finset.univ, hcDot_sum Finset.univ]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hiff : (p.1 + q.1 = -r.1) ↔ (p.1 + q.1 + r.1 = 0) := by
        constructor <;> intro h
        · rw [h, neg_add_cancel]
        · exact eq_neg_of_add_eq_zero_left h
      by_cases h : p.1 + q.1 + r.1 = 0
      · simp only [hiff.mpr h, neg_add_cancel, ↓reduceIte]
        have hleray_smul : ∀ (α : ℂ) (v : VecD d), leray r.1 (α • v) = α • leray r.1 v := by
          intro α v; ext j
          have hksm : kDot r.1 (α • v) = α * kDot r.1 v := by
            unfold kDot
            simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          simp only [leray, Pi.smul_apply, smul_eq_mul, hksm]
          ring
        have hcDot_smul : ∀ (α : ℂ) (u₀ v : VecD d), cDot u₀ (α • v) = α * cDot u₀ v := by
          intro α u₀ v
          unfold cDot
          simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hleray_smul, hcDot_smul]
      · simp only [h, mt hiff.mp h, ↓reduceIte]
        have hzero : leray r.1 0 = 0 := by ext j; simp [leray, kDot]
        rw [hzero]
        simp [cDot]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  dsimp only [TruncD.negEquiv, Equiv.coe_fn_mk]
  rw [hstep, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]

/-- Closed-triad representation of `triForm` on solenoidal real fields in dimension `d`. -/
theorem triForm_eq_triad_sum_of_solenoidal_real_d {d : ℕ} (T : TruncD d) (a b : ModeField T)
    {c : ModeField T} (hcI : IsIncomp T c) (hcR : IsReal T c) :
    triForm T a b c =
      ∑ t ∈ closedTriads T,
        Complex.I * kDot t.2.1.1 (a t.1) * cDot (b t.2.1) (c t.2.2) := by
  rw [triForm_eq_triad_sum_d]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcr : vecConj (c (T.neg t.2.2)) = c t.2.2 := by
    rw [hcR t.2.2]
    ext j; simp [vecConj]
  rw [hcr, cDot_leray_of_incomp_d (hcI t.2.2), cDot_comm_d]

/-- Skew-symmetry `T(a, b, c) = -T(a, c, b)` on solenoidal real fields in dimension `d`. -/
theorem triForm_skew_last_two_d {d : ℕ} (T : TruncD d) {a b c : ModeField T}
    (haI : IsIncomp T a) (hbI : IsIncomp T b) (hbR : IsReal T b)
    (hcI : IsIncomp T c) (hcR : IsReal T c) :
    triForm T a b c = -triForm T a c b := by
  rw [triForm_eq_triad_sum_of_solenoidal_real_d T a b hcI hcR,
    triForm_eq_triad_sum_of_solenoidal_real_d T a c hbI hbR]
  unfold closedTriads
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
  let swap : (T.K × T.K × T.K) ≃ (T.K × T.K × T.K) :=
    { toFun := fun t => (t.1, t.2.2, t.2.1)
      invFun := fun t => (t.1, t.2.2, t.2.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp swap]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only [swap, Equiv.coe_fn_mk]
  have hiff : (t.1.1 + t.2.2.1 + t.2.1.1 = 0) ↔ (t.1.1 + t.2.1.1 + t.2.2.1 = 0) := by
    rw [add_right_comm]
  by_cases h : t.1.1 + t.2.1.1 + t.2.2.1 = 0
  · simp only [h, hiff.mpr h, ↓reduceIte]
    have hq : t.2.2.1 = -(t.1.1 + t.2.1.1) := eq_neg_of_add_eq_zero_right h
    have hdot : kDot t.2.2.1 (a t.1) = -kDot t.2.1.1 (a t.1) := by
      rw [hq, kDot_neg_d, kDot_add_left_d, haI t.1, zero_add]
    rw [hdot, cDot_comm_d (b t.2.2) (c t.2.1)]
    ring
  · simp only [h, mt hiff.mp h, ↓reduceIte, neg_zero]

/-- Inviscid energy conservation `T(a, u, u) = 0` on solenoidal real fields in dimension `d`. -/
theorem energy_conservation_d {d : ℕ} (T : TruncD d) {a u : ModeField T}
    (haI : IsIncomp T a) (huI : IsIncomp T u) (huR : IsReal T u) :
    triForm T a u u = 0 := by
  have h := triForm_skew_last_two_d T haI huI huR huI huR
  have h2 : (2 : ℂ) * triForm T a u u = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Scale-transfer identity: for any solenoidal real velocity field `u`, the energy flux out of
low-pass modes (`≤ K`) equals minus the nonlinear energy input into high-pass modes (`> K`). -/
theorem energyFlux_eq_neg_highPass {d : ℕ} (T : TruncD d) (K : ℝ) {u : ModeField T}
    (huI : IsIncomp T u) (huR : IsReal T u) :
    energyFlux T K u = -(triForm T u u (highPass T K u)).re := by
  have hadd : triForm T u u (lowPass T K u) + triForm T u u (highPass T K u) =
      triForm T u u u := by
    have hsplit : triForm T u u u = triForm T u u (lowPass T K u + highPass T K u) := by
      rw [lowPass_add_highPass T K u]
    rw [hsplit]
    unfold triForm
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold cDot vecConj
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hzero : triForm T u u u = 0 := energy_conservation_d T huI huI huR
  rw [hzero] at hadd
  have hneg : triForm T u u (lowPass T K u) = -triForm T u u (highPass T K u) :=
    eq_neg_of_add_eq_zero_left hadd
  unfold energyFlux
  rw [hneg, Complex.neg_re]

/-- Individual symmetrised closed-triad flux contribution at cutoff `K` on triad `t = (p, q, r)`. -/
def triadFluxTerm {d : ℕ} (T : TruncD d) (K : ℝ) (u : ModeField T)
    (t : T.K × T.K × T.K) : ℝ :=
  (1 / 2 : ℝ) * (lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1) *
    (Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)).re

/-- Symmetrised closed-triad commutator representation of the energy flux `Π_K(u)`:
`Π_K(u) = ∑_{p+q+r=0} ½ (w_K(r) - w_K(q)) Re(i (û(p) · q) (û(q) · û(r)))`. -/
theorem energyFlux_eq_symm_triad_sum {d : ℕ} (T : TruncD d) (K : ℝ) {u : ModeField T}
    (huI : IsIncomp T u) (huR : IsReal T u) :
    energyFlux T K u = ∑ t ∈ closedTriads T, triadFluxTerm T K u t := by
  have hlowI : IsIncomp T (lowPass T K u) := lowPass_isIncomp T K huI
  have hlowR : IsReal T (lowPass T K u) := lowPass_isReal T K huR
  have hexp : triForm T u u (lowPass T K u) =
      ∑ t ∈ closedTriads T,
        (lowPassWeight K t.2.2.1 : ℂ) *
          (Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)) := by
    rw [triForm_eq_triad_sum_of_solenoidal_real_d T u u hlowI hlowR]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold lowPass cDot
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hswap : (∑ t ∈ closedTriads T,
        (lowPassWeight K t.2.2.1 : ℂ) *
          (Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2))) =
      ∑ t ∈ closedTriads T,
        -(lowPassWeight K t.2.1.1 : ℂ) *
          (Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)) := by
    unfold closedTriads
    rw [Finset.sum_filter, Finset.sum_filter]
    let swap : (T.K × T.K × T.K) ≃ (T.K × T.K × T.K) :=
      { toFun := fun t => (t.1, t.2.2, t.2.1)
        invFun := fun t => (t.1, t.2.2, t.2.1)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp swap]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [swap, Equiv.coe_fn_mk]
    have hiff : (t.1.1 + t.2.2.1 + t.2.1.1 = 0) ↔ (t.1.1 + t.2.1.1 + t.2.2.1 = 0) := by
      rw [add_right_comm]
    by_cases h : t.1.1 + t.2.1.1 + t.2.2.1 = 0
    · simp only [h, hiff.mpr h, ↓reduceIte]
      have hr : t.2.2.1 = -(t.1.1 + t.2.1.1) := eq_neg_of_add_eq_zero_right h
      have hdot : kDot t.2.2.1 (u t.1) = -kDot t.2.1.1 (u t.1) := by
        rw [hr, kDot_neg_d, kDot_add_left_d, huI t.1, zero_add]
      rw [hdot, cDot_comm_d (u t.2.2) (u t.2.1)]
      ring
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  have havg : triForm T u u (lowPass T K u) =
      ∑ t ∈ closedTriads T,
        (((1 / 2 : ℝ) * (lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1) : ℝ) : ℂ) *
          (Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)) := by
    have h2 : (2 : ℂ) * triForm T u u (lowPass T K u) =
        ∑ t ∈ closedTriads T,
          ((lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1 : ℝ) : ℂ) *
            (Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)) := by
      calc
        (2 : ℂ) * triForm T u u (lowPass T K u)
            = triForm T u u (lowPass T K u) + triForm T u u (lowPass T K u) := two_mul _
        _ = (∑ t ∈ closedTriads T,
              (lowPassWeight K t.2.2.1 : ℂ) *
                (Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2))) +
            (∑ t ∈ closedTriads T,
              -(lowPassWeight K t.2.1.1 : ℂ) *
                (Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2))) := by
              rw [hexp, ← hswap]
        _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              push_cast
              ring
    calc
      triForm T u u (lowPass T K u)
          = (1 / 2 : ℂ) * ((2 : ℂ) * triForm T u u (lowPass T K u)) := by ring
      _ = _ := by
            rw [h2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            push_cast
            ring
  unfold energyFlux triadFluxTerm
  rw [havg, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Support and universal pointwise bound on `triadFluxTerm`:
whenever `triadFluxTerm T K u t ≠ 0` on a closed triad `t = (p, q, r)` (`K > 0`),
all three wavevectors are nonzero, `min(|q|, |r|) < 2K`, `K < max(|q|, |r|)`, and
`|triadFluxTerm T K u t| ≤ min(|p|, min(|q|, |r|)) ‖û(p)‖₂ ‖û(q)‖₂ ‖û(r)‖₂`. -/
theorem triadFluxTerm_support_and_le {d : ℕ} {T : TruncD d} {K : ℝ} (hK : 0 < K)
    {u : ModeField T} (huI : IsIncomp T u)
    {t : T.K × T.K × T.K} (ht : t ∈ closedTriads T) :
    (triadFluxTerm T K u t ≠ 0 →
      t.1.1 ≠ 0 ∧ t.2.1.1 ≠ 0 ∧ t.2.2.1 ≠ 0 ∧
      min (waveNorm t.2.1.1) (waveNorm t.2.2.1) < 2 * K ∧
      K < max (waveNorm t.2.1.1) (waveNorm t.2.2.1)) ∧
    |triadFluxTerm T K u t| ≤
      min (waveNorm t.1.1) (min (waveNorm t.2.1.1) (waveNorm t.2.2.1)) *
        (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) := by
  have hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht).2
  have hdot_eq : kDot t.2.1.1 (u t.1) = -kDot t.2.2.1 (u t.1) := by
    have hq : t.2.1.1 = -(t.1.1 + t.2.2.1) := by
      have h' : t.1.1 + t.2.2.1 + t.2.1.1 = 0 := by rw [add_right_comm]; exact hpqr
      exact eq_neg_of_add_eq_zero_right h'
    rw [hq, kDot_neg_d, kDot_add_left_d, huI t.1, zero_add]
  have hsupp : triadFluxTerm T K u t ≠ 0 →
      t.1.1 ≠ 0 ∧ t.2.1.1 ≠ 0 ∧ t.2.2.1 ≠ 0 ∧
      min (waveNorm t.2.1.1) (waveNorm t.2.2.1) < 2 * K ∧
      K < max (waveNorm t.2.1.1) (waveNorm t.2.2.1) := by
    intro hne
    have hw_ne : lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1 ≠ 0 := by
      intro hw0
      apply hne
      simp [triadFluxTerm, hw0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hp0
      apply hw_ne
      have hqr : t.2.2.1 = -t.2.1.1 := by
        have h0 : t.2.1.1 + t.2.2.1 = 0 := by simpa [hp0] using hpqr
        exact eq_neg_of_add_eq_zero_right h0
      rw [hqr, lowPassWeight_neg, sub_self]
    · intro hq0
      apply hne
      have hk0 : kDot (0 : WaveVecD d) (u t.1) = 0 := by simp [kDot]
      simp [triadFluxTerm, hq0, hk0]
    · intro hr0
      apply hne
      have hk0 : kDot (0 : WaveVecD d) (u t.1) = 0 := by simp [kDot]
      simp [triadFluxTerm, hdot_eq, hr0, hk0]
    · by_contra hge
      push Not at hge
      have hq_ge : 2 * K ≤ waveNorm t.2.1.1 := (le_min_iff.mp hge).1
      have hr_ge : 2 * K ≤ waveNorm t.2.2.1 := (le_min_iff.mp hge).2
      apply hw_ne
      rw [lowPassWeight_eq_zero_of_ge hK hr_ge, lowPassWeight_eq_zero_of_ge hK hq_ge, sub_self]
    · by_contra hle
      push Not at hle
      have hq_le : waveNorm t.2.1.1 ≤ K := (max_le_iff.mp hle).1
      have hr_le : waveNorm t.2.2.1 ≤ K := (max_le_iff.mp hle).2
      apply hw_ne
      rw [lowPassWeight_eq_one_of_le hK hr_le, lowPassWeight_eq_one_of_le hK hq_le, sub_self]
  refine ⟨hsupp, ?_⟩
  by_cases hne : triadFluxTerm T K u t = 0
  · rw [hne, abs_zero]
    positivity [waveNorm_nonneg t.1.1, waveNorm_nonneg t.2.1.1, waveNorm_nonneg t.2.2.1,
      modeNorm_nonneg (u t.1), modeNorm_nonneg (u t.2.1), modeNorm_nonneg (u t.2.2)]
  · obtain ⟨_, _, _, hmin_lt, _⟩ := hsupp hne
    have hdot_le : ‖kDot t.2.1.1 (u t.1)‖ ≤
        min (waveNorm t.2.1.1) (waveNorm t.2.2.1) * modeNorm (u t.1) := by
      have h1 : ‖kDot t.2.1.1 (u t.1)‖ ≤ waveNorm t.2.1.1 * modeNorm (u t.1) :=
        norm_kDot_le t.2.1.1 (u t.1)
      have h2 : ‖kDot t.2.1.1 (u t.1)‖ ≤ waveNorm t.2.2.1 * modeNorm (u t.1) := by
        rw [hdot_eq, norm_neg]
        exact norm_kDot_le t.2.2.1 (u t.1)
      rcases min_cases (waveNorm t.2.1.1) (waveNorm t.2.2.1) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        simpa [hm]
    have hre_le : |(Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)).re| ≤
        min (waveNorm t.2.1.1) (waveNorm t.2.2.1) *
          (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) := by
      calc
        |(Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)).re|
            ≤ ‖Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)‖ :=
              Complex.abs_re_le_norm _
        _ = ‖kDot t.2.1.1 (u t.1)‖ * ‖cDot (u t.2.1) (u t.2.2)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
        _ ≤ (min (waveNorm t.2.1.1) (waveNorm t.2.2.1) * modeNorm (u t.1)) *
              (modeNorm (u t.2.1) * modeNorm (u t.2.2)) :=
              mul_le_mul hdot_le (norm_cDot_le _ _) (norm_nonneg _)
                (mul_nonneg (le_min (waveNorm_nonneg _) (waveNorm_nonneg _)) (modeNorm_nonneg _))
        _ = min (waveNorm t.2.1.1) (waveNorm t.2.2.1) *
              (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) := by ring
    have hw_coeff : (1 / 2 : ℝ) * |lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1| *
        min (waveNorm t.2.1.1) (waveNorm t.2.2.1) ≤
        min (waveNorm t.1.1) (min (waveNorm t.2.1.1) (waveNorm t.2.2.1)) := by
      rcases le_total (waveNorm t.1.1) (min (waveNorm t.2.1.1) (waveNorm t.2.2.1)) with hp | hp
      · rw [min_eq_left hp]
        have hlip : |lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1| ≤
            waveNorm t.1.1 / K :=
          (abs_lowPassWeight_sub_le hK t.2.2.1 t.2.1.1).trans
            (div_le_div_of_nonneg_right (abs_waveNorm_sub_le_of_triad hpqr) hK.le)
        have hmin_nn : 0 ≤ min (waveNorm t.2.1.1) (waveNorm t.2.2.1) :=
          le_min (waveNorm_nonneg _) (waveNorm_nonneg _)
        calc
          (1 / 2 : ℝ) * |lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1| *
              min (waveNorm t.2.1.1) (waveNorm t.2.2.1)
              ≤ (1 / 2 : ℝ) * (waveNorm t.1.1 / K) * (2 * K) := by
                have h1 : |lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1| *
                    min (waveNorm t.2.1.1) (waveNorm t.2.2.1) ≤
                    (waveNorm t.1.1 / K) * (2 * K) :=
                  mul_le_mul hlip hmin_lt.le hmin_nn (div_nonneg (waveNorm_nonneg _) hK.le)
                linarith
          _ = waveNorm t.1.1 := by field_simp [hK.ne']
      · rw [min_eq_right hp]
        have h1 : |lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1| ≤ 1 :=
          abs_lowPassWeight_sub_le_one K t.2.2.1 t.2.1.1
        have hmin_nn : 0 ≤ min (waveNorm t.2.1.1) (waveNorm t.2.2.1) :=
          le_min (waveNorm_nonneg _) (waveNorm_nonneg _)
        nlinarith
    unfold triadFluxTerm
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hprod_nn : 0 ≤ modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2) := by
      positivity [modeNorm_nonneg (u t.1), modeNorm_nonneg (u t.2.1), modeNorm_nonneg (u t.2.2)]
    calc
      (1 / 2 : ℝ) * |lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1| *
          |(Complex.I * kDot t.2.1.1 (u t.1) * cDot (u t.2.1) (u t.2.2)).re|
          ≤ (1 / 2 : ℝ) * |lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1| *
              (min (waveNorm t.2.1.1) (waveNorm t.2.2.1) *
                (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2))) :=
            mul_le_mul_of_nonneg_left hre_le (by positivity)
      _ = ((1 / 2 : ℝ) * |lowPassWeight K t.2.2.1 - lowPassWeight K t.2.1.1| *
            min (waveNorm t.2.1.1) (waveNorm t.2.2.1)) *
            (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) := by ring
      _ ≤ min (waveNorm t.1.1) (min (waveNorm t.2.1.1) (waveNorm t.2.2.1)) *
            (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) :=
            mul_le_mul_of_nonneg_right hw_coeff hprod_nn

/-! ## Section 3: Finite-Grain Cutoff Theorems (`2 K₀` Triad Cutoff and `K₀` Flux Cutoff) -/

/-- A velocity field `u` has *finite grain* `K₀` if every Fourier mode strictly above `K₀`
vanishes (`|k| > K₀ → û(k) = 0`). -/
def HasFiniteGrain {d : ℕ} (T : TruncD d) (u : ModeField T) (K₀ : ℝ) : Prop :=
  ∀ k : T.K, K₀ < waveNorm k.1 → u k = 0

/-- **Exact quadratic triad generation cutoff (`2 K₀`):**
If `u` has no active Fourier modes beyond `K₀`, then the Euler quadratic nonlinearity
`navierQuad T u u k` vanishes identically at every wavevector `k` with `|k| > 2 K₀`
(since any triad pair `p + q = k` satisfies `|k| ≤ |p| + |q|`). -/
theorem navierQuad_eq_zero_above_two_mul {d : ℕ} (T : TruncD d) {u : ModeField T} {K₀ : ℝ}
    (hgrain : HasFiniteGrain T u K₀) {k : T.K} (hk : 2 * K₀ < waveNorm k.1) :
    navierQuad T u u k = 0 := by
  have hadv : advectRaw T u u k = 0 := by
    unfold advectRaw
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hpq
    · have hsum : waveNorm k.1 ≤ waveNorm p.1 + waveNorm q.1 := by
        rw [← hpq]
        exact waveNorm_add_le p.1 q.1
      by_cases hp : K₀ < waveNorm p.1
      · rw [hgrain p hp]
        ext j; simp [kDot]
      · have hq : K₀ < waveNorm q.1 := by linarith
        rw [hgrain q hq, smul_zero]
    · rfl
  unfold navierQuad
  rw [hadv]
  ext j
  simp [leray, kDot]

/-- **Sharp finite-grain energy-flux cutoff (`K ≥ K₀`):**
If `u` is divergence-free, real, and has no modes beyond `K₀`, then `lowPass T K u = u` for all
`K ≥ K₀` (`K > 0`), so `Π_K(u) = 0` for all `K ≥ K₀` (`K > 0`). -/
theorem energyFlux_eq_zero_above_grain {d : ℕ} (T : TruncD d) {u : ModeField T} {K₀ K : ℝ}
    (huI : IsIncomp T u) (huR : IsReal T u) (hgrain : HasFiniteGrain T u K₀)
    (hKpos : 0 < K) (hK : K₀ ≤ K) :
    energyFlux T K u = 0 := by
  have hlow : lowPass T K u = u := by
    ext k j
    by_cases hk : waveNorm k.1 ≤ K₀
    · have hw : lowPassWeight K k.1 = 1 := lowPassWeight_eq_one_of_le hKpos (hk.trans hK)
      simp [lowPass, hw]
    · push Not at hk
      simp [lowPass, hgrain k hk]
  unfold energyFlux
  rw [hlow, energy_conservation_d T huI huI huR, Complex.zero_re]

/-- **Finite-grain corollary (`K > 2 K₀`):**
If `u` is divergence-free, real, and has no modes beyond `K₀` (`K₀ ≥ 0`), then `Π_K(u) = 0`
for all `K > 2 K₀`. -/
theorem energyFlux_eq_zero_above_two_mul_grain {d : ℕ} (T : TruncD d) {u : ModeField T}
    {K₀ K : ℝ} (hK₀ : 0 ≤ K₀) (huI : IsIncomp T u) (huR : IsReal T u)
    (hgrain : HasFiniteGrain T u K₀) (hK : 2 * K₀ < K) :
    energyFlux T K u = 0 :=
  energyFlux_eq_zero_above_grain T huI huR hgrain (by linarith) (by linarith)

/-! ## Section 4: Dyadic Shells, `ℓ^{3/2}` Shell Amplitudes, and CCFS Flux Locality -/

/-- Characteristic wavenumber `K_n = 2ⁿ` of the `n`-th dyadic shell. -/
def shellWavenumber (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n

theorem shellWavenumber_pos (n : ℕ) : 0 < shellWavenumber n := by
  unfold shellWavenumber
  positivity

theorem shellWavenumber_ge_one (n : ℕ) : 1 ≤ shellWavenumber n :=
  one_le_pow₀ (by norm_num)

/-- Membership in the `n`-th dyadic wavenumber shell `Δ_n = {k ∈ ℤᵈ : 2ⁿ / 2 < |k| ≤ 2ⁿ}`. -/
def inDyadicShell (n : ℕ) {d : ℕ} (k : WaveVecD d) : Prop :=
  (2 : ℝ) ^ n / 2 < waveNorm k ∧ waveNorm k ≤ (2 : ℝ) ^ n

private lemma nat_le_two_pow (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      calc
        (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
        _ ≤ 2 * (2 : ℝ) ^ m := by linarith
        _ = (2 : ℝ) ^ (m + 1) := by ring

private lemma exists_pow_two_ge (x : ℝ) : ∃ n : ℕ, x ≤ (2 : ℝ) ^ n := by
  obtain ⟨m, hm⟩ := exists_nat_gt x
  exact ⟨m, hm.le.trans (nat_le_two_pow m)⟩

/-- Unique dyadic shell index assigned to any nonzero integer wavevector `k ∈ ℤᵈ \ {0}` (`0` at `k = 0`). -/
def shellIndex {d : ℕ} (k : WaveVecD d) : ℕ :=
  if k = 0 then 0 else Nat.find (exists_pow_two_ge (waveNorm k))

theorem inDyadicShell_shellIndex {d : ℕ} {k : WaveVecD d} (hk : k ≠ 0) :
    inDyadicShell (shellIndex k) k := by
  unfold shellIndex
  simp only [hk, ↓reduceIte]
  set h := exists_pow_two_ge (waveNorm k)
  have hup : waveNorm k ≤ (2 : ℝ) ^ Nat.find h := Nat.find_spec h
  refine ⟨?_, hup⟩
  rcases hn : Nat.find h with _ | m
  · have hge1 : 1 ≤ waveNorm k := waveNorm_ge_one_of_ne_zero hk
    linarith
  · have hlt : m < Nat.find h := hn ▸ Nat.lt_succ_self m
    have hmin : ¬ waveNorm k ≤ (2 : ℝ) ^ m := Nat.find_min h hlt
    push Not at hmin
    have hpow : (2 : ℝ) ^ (m + 1) / 2 = (2 : ℝ) ^ m := by ring
    linarith

theorem inDyadicShell_unique {d : ℕ} {k : WaveVecD d} {n m : ℕ}
    (hn : inDyadicShell n k) (hm : inDyadicShell m k) : n = m := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exfalso
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m / 2 := by
      have hle : n + 1 ≤ m := hlt
      have hp : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hle
      linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n by ring]
    linarith [hn.2, hm.1]
  · rfl
  · exfalso
    have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n / 2 := by
      have hle : m + 1 ≤ n := hgt
      have hp : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hle
      linarith [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring]
    linarith [hm.2, hn.1]

/-- Every nonzero wavevector `k ∈ ℤᵈ \ {0}` belongs to a unique dyadic shell `Δ_n`. -/
theorem exists_unique_dyadicShell {d : ℕ} {k : WaveVecD d} (hk : k ≠ 0) :
    ∃! n : ℕ, inDyadicShell n k :=
  ⟨shellIndex k, inDyadicShell_shellIndex hk,
    fun _ hm => inDyadicShell_unique hm (inDyadicShell_shellIndex hk)⟩

/-- Retained wavevectors of `T` lying in the `n`-th dyadic shell `Δ_n`. -/
def shellModes {d : ℕ} (T : TruncD d) (n : ℕ) : Finset T.K :=
  Finset.univ.filter (fun k => inDyadicShell n k.1)

/-- Raw `3/2`-power mode sum `∑_{k ∈ Δ_n} ‖û(k)‖₂^{3/2}` on shell `n`. -/
def shellSum32 {d : ℕ} (T : TruncD d) (u : ModeField T) (n : ℕ) : ℝ :=
  ∑ k ∈ shellModes T n, (Real.sqrt (modeNorm (u k))) ^ 3

/-- Fourier-`ℓ^{3/2}` dyadic shell amplitude `A_n(u) = (∑_{k ∈ Δ_n} ‖û(k)‖₂^{3/2})^{2/3}`
(the Hausdorff–Young Fourier partner of the physical-space shell `L³(𝕋ᵈ)` norm). -/
def shellAmp {d : ℕ} (T : TruncD d) (u : ModeField T) (n : ℕ) : ℝ :=
  (shellSum32 T u n) ^ ((2 : ℝ) / 3)

theorem shellSum32_nonneg {d : ℕ} (T : TruncD d) (u : ModeField T) (n : ℕ) :
    0 ≤ shellSum32 T u n :=
  Finset.sum_nonneg fun k _ => by positivity

theorem shellAmp_nonneg {d : ℕ} (T : TruncD d) (u : ModeField T) (n : ℕ) :
    0 ≤ shellAmp T u n :=
  Real.rpow_nonneg (shellSum32_nonneg T u n) _

theorem shellAmp_cube {d : ℕ} (T : TruncD d) (u : ModeField T) (n : ℕ) :
    (shellAmp T u n) ^ 3 = (shellSum32 T u n) ^ 2 := by
  unfold shellAmp
  have hnn := shellSum32_nonneg T u n
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]
  norm_num

theorem shellAmp_eq_rpow_three_halves {d : ℕ} (T : TruncD d) (u : ModeField T) (n : ℕ) :
    shellAmp T u n =
      (∑ k ∈ shellModes T n, (modeNorm (u k)) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) := by
  unfold shellAmp shellSum32
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnn := modeNorm_nonneg (u k)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hnn]
  norm_num

/-- Closed triads `(p, q, r) ∈ closedTriads T` with `p ∈ Δ_i`, `q ∈ Δ_j`, `r ∈ Δ_m`. -/
def shellTriads {d : ℕ} (T : TruncD d) (i j m : ℕ) : Finset (T.K × T.K × T.K) :=
  (closedTriads T).filter (fun t =>
    inDyadicShell i t.1.1 ∧ inDyadicShell j t.2.1.1 ∧ inDyadicShell m t.2.2.1)

private lemma am_gm_three {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  have hid : 2 * (x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z)) =
      (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  have hnn : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith

private lemma sum_shellTriads_pair12_le {d : ℕ} (T : TruncD d) (i j m : ℕ)
    {f g : T.K → ℝ} (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k) :
    (∑ t ∈ shellTriads T i j m, f t.1 * g t.2.1) ≤
      (∑ p ∈ shellModes T i, f p) * (∑ q ∈ shellModes T j, g q) := by
  let π : T.K × T.K × T.K → T.K × T.K := fun t => (t.1, t.2.1)
  have hinj : Set.InjOn π (shellTriads T i j m : Set (T.K × T.K × T.K)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hp : t₁.1 = t₂.1 := (Prod.ext_iff.mp heq).1
    have hq : t₁.2.1 = t₂.2.1 := (Prod.ext_iff.mp heq).2
    have h1 : t₁.1.1 + t₁.2.1.1 + t₁.2.2.1 = 0 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
    have h2 : t₂.1.1 + t₂.2.1.1 + t₂.2.2.1 = 0 :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
    have hr : t₁.2.2 = t₂.2.2 := by
      apply Subtype.ext
      have hr1 := eq_neg_of_add_eq_zero_right h1
      have hr2 := eq_neg_of_add_eq_zero_right h2
      rw [hr1, hr2, hp, hq]
    exact Prod.ext hp (Prod.ext hq hr)
  have hsub : (shellTriads T i j m).image π ⊆ shellModes T i ×ˢ shellModes T j := by
    intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨t, ht, rfl⟩
    obtain ⟨_, hi, hj, _⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  calc
    ∑ t ∈ shellTriads T i j m, f t.1 * g t.2.1
        = ∑ pq ∈ (shellTriads T i j m).image π, f pq.1 * g pq.2 :=
          (Finset.sum_image (f := fun pq : T.K × T.K => f pq.1 * g pq.2) hinj).symm
    _ ≤ ∑ pq ∈ shellModes T i ×ˢ shellModes T j, f pq.1 * g pq.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun pq _ _ => mul_nonneg (hf pq.1) (hg pq.2)
    _ = (∑ p ∈ shellModes T i, f p) * (∑ q ∈ shellModes T j, g q) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm

private lemma sum_shellTriads_pair13_le {d : ℕ} (T : TruncD d) (i j m : ℕ)
    {f h : T.K → ℝ} (hf : ∀ k, 0 ≤ f k) (hh : ∀ k, 0 ≤ h k) :
    (∑ t ∈ shellTriads T i j m, f t.1 * h t.2.2) ≤
      (∑ p ∈ shellModes T i, f p) * (∑ r ∈ shellModes T m, h r) := by
  let π : T.K × T.K × T.K → T.K × T.K := fun t => (t.1, t.2.2)
  have hinj : Set.InjOn π (shellTriads T i j m : Set (T.K × T.K × T.K)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hp : t₁.1 = t₂.1 := (Prod.ext_iff.mp heq).1
    have hr : t₁.2.2 = t₂.2.2 := (Prod.ext_iff.mp heq).2
    have h1 : t₁.1.1 + t₁.2.2.1 + t₁.2.1.1 = 0 := by
      rw [add_right_comm]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
    have h2 : t₂.1.1 + t₂.2.2.1 + t₂.2.1.1 = 0 := by
      rw [add_right_comm]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
    have hq : t₁.2.1 = t₂.2.1 := by
      apply Subtype.ext
      have hq1 := eq_neg_of_add_eq_zero_right h1
      have hq2 := eq_neg_of_add_eq_zero_right h2
      rw [hq1, hq2, hp, hr]
    exact Prod.ext hp (Prod.ext hq hr)
  have hsub : (shellTriads T i j m).image π ⊆ shellModes T i ×ˢ shellModes T m := by
    intro pr hpr
    rcases Finset.mem_image.mp hpr with ⟨t, ht, rfl⟩
    obtain ⟨_, hi, _, hm⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  calc
    ∑ t ∈ shellTriads T i j m, f t.1 * h t.2.2
        = ∑ pr ∈ (shellTriads T i j m).image π, f pr.1 * h pr.2 :=
          (Finset.sum_image (f := fun pr : T.K × T.K => f pr.1 * h pr.2) hinj).symm
    _ ≤ ∑ pr ∈ shellModes T i ×ˢ shellModes T m, f pr.1 * h pr.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun pr _ _ => mul_nonneg (hf pr.1) (hh pr.2)
    _ = (∑ p ∈ shellModes T i, f p) * (∑ r ∈ shellModes T m, h r) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm

private lemma sum_shellTriads_pair23_le {d : ℕ} (T : TruncD d) (i j m : ℕ)
    {g h : T.K → ℝ} (hg : ∀ k, 0 ≤ g k) (hh : ∀ k, 0 ≤ h k) :
    (∑ t ∈ shellTriads T i j m, g t.2.1 * h t.2.2) ≤
      (∑ q ∈ shellModes T j, g q) * (∑ r ∈ shellModes T m, h r) := by
  let π : T.K × T.K × T.K → T.K × T.K := fun t => (t.2.1, t.2.2)
  have hinj : Set.InjOn π (shellTriads T i j m : Set (T.K × T.K × T.K)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hq : t₁.2.1 = t₂.2.1 := (Prod.ext_iff.mp heq).1
    have hr : t₁.2.2 = t₂.2.2 := (Prod.ext_iff.mp heq).2
    have h1 : t₁.2.1.1 + t₁.2.2.1 + t₁.1.1 = 0 := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2
      abel_nf at this ⊢; exact this
    have h2 : t₂.2.1.1 + t₂.2.2.1 + t₂.1.1 = 0 := by
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
      abel_nf at this ⊢; exact this
    have hp : t₁.1 = t₂.1 := by
      apply Subtype.ext
      have hp1 := eq_neg_of_add_eq_zero_right h1
      have hp2 := eq_neg_of_add_eq_zero_right h2
      rw [hp1, hp2, hq, hr]
    exact Prod.ext hp (Prod.ext hq hr)
  have hsub : (shellTriads T i j m).image π ⊆ shellModes T j ×ˢ shellModes T m := by
    intro qr hqr
    rcases Finset.mem_image.mp hqr with ⟨t, ht, rfl⟩
    obtain ⟨_, _, hj, hm⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  calc
    ∑ t ∈ shellTriads T i j m, g t.2.1 * h t.2.2
        = ∑ qr ∈ (shellTriads T i j m).image π, g qr.1 * h qr.2 :=
          (Finset.sum_image (f := fun qr : T.K × T.K => g qr.1 * h qr.2) hinj).symm
    _ ≤ ∑ qr ∈ shellModes T j ×ˢ shellModes T m, g qr.1 * h qr.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun qr _ _ => mul_nonneg (hg qr.1) (hh qr.2)
    _ = (∑ q ∈ shellModes T j, g q) * (∑ r ∈ shellModes T m, h r) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm

/-- **Young's `ℓ^{3/2}` trilinear convolution inequality on closed triads:**
`∑_{p ∈ Δ_i, q ∈ Δ_j, r ∈ Δ_m, p+q+r=0} ‖û(p)‖₂ ‖û(q)‖₂ ‖û(r)‖₂ ≤ A_i(u) A_j(u) A_m(u)`,
with universal constant `1` across all record-domain dimensions `d`. -/
theorem young_triad_shell_bound {d : ℕ} (T : TruncD d) (u : ModeField T) (i j m : ℕ) :
    (∑ t ∈ shellTriads T i j m,
      modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) ≤
      shellAmp T u i * shellAmp T u j * shellAmp T u m := by
  set Si := shellSum32 T u i
  set Sj := shellSum32 T u j
  set Sm := shellSum32 T u m
  by_cases hSi : Si = 0
  · have hzero : ∑ t ∈ shellTriads T i j m,
        modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hi : t.1 ∈ shellModes T i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
      have hterm0 : (Real.sqrt (modeNorm (u t.1))) ^ 3 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity).mp hSi t.1 hi
      have hsqrt0 : Real.sqrt (modeNorm (u t.1)) = 0 := eq_zero_of_pow_eq_zero hterm0
      have hm0 : modeNorm (u t.1) = 0 := by
        rw [← Real.sq_sqrt (modeNorm_nonneg (u t.1)), hsqrt0]; ring
      simp [hm0]
    rw [hzero]
    positivity [shellAmp_nonneg T u i, shellAmp_nonneg T u j, shellAmp_nonneg T u m]
  by_cases hSj : Sj = 0
  · have hzero : ∑ t ∈ shellTriads T i j m,
        modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hj : t.2.1 ∈ shellModes T j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2.1⟩
      have hterm0 : (Real.sqrt (modeNorm (u t.2.1))) ^ 3 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity).mp hSj t.2.1 hj
      have hsqrt0 : Real.sqrt (modeNorm (u t.2.1)) = 0 := eq_zero_of_pow_eq_zero hterm0
      have hm0 : modeNorm (u t.2.1) = 0 := by
        rw [← Real.sq_sqrt (modeNorm_nonneg (u t.2.1)), hsqrt0]; ring
      simp [hm0]
    rw [hzero]
    positivity [shellAmp_nonneg T u i, shellAmp_nonneg T u j, shellAmp_nonneg T u m]
  by_cases hSm : Sm = 0
  · have hzero : ∑ t ∈ shellTriads T i j m,
        modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hm : t.2.2 ∈ shellModes T m :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2.2⟩
      have hterm0 : (Real.sqrt (modeNorm (u t.2.2))) ^ 3 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by positivity).mp hSm t.2.2 hm
      have hsqrt0 : Real.sqrt (modeNorm (u t.2.2)) = 0 := eq_zero_of_pow_eq_zero hterm0
      have hm0 : modeNorm (u t.2.2) = 0 := by
        rw [← Real.sq_sqrt (modeNorm_nonneg (u t.2.2)), hsqrt0]; ring
      simp [hm0]
    rw [hzero]
    positivity [shellAmp_nonneg T u i, shellAmp_nonneg T u j, shellAmp_nonneg T u m]
  have hSi_pos : 0 < Si := lt_of_le_of_ne (shellSum32_nonneg T u i) (Ne.symm hSi)
  have hSj_pos : 0 < Sj := lt_of_le_of_ne (shellSum32_nonneg T u j) (Ne.symm hSj)
  have hSm_pos : 0 < Sm := lt_of_le_of_ne (shellSum32_nonneg T u m) (Ne.symm hSm)
  set ri := Si ^ ((1 : ℝ) / 3)
  set rj := Sj ^ ((1 : ℝ) / 3)
  set rm := Sm ^ ((1 : ℝ) / 3)
  have hri_pos : 0 < ri := Real.rpow_pos_of_pos hSi_pos _
  have hrj_pos : 0 < rj := Real.rpow_pos_of_pos hSj_pos _
  have hrm_pos : 0 < rm := Real.rpow_pos_of_pos hSm_pos _
  have hri_cube : ri ^ 3 = Si := by
    dsimp [ri]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hSi_pos.le]; norm_num
  have hrj_cube : rj ^ 3 = Sj := by
    dsimp [rj]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hSj_pos.le]; norm_num
  have hrm_cube : rm ^ 3 = Sm := by
    dsimp [rm]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hSm_pos.le]; norm_num
  have hri_sq : ri ^ 2 = shellAmp T u i := by
    dsimp [ri, shellAmp, Si]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hSi_pos.le]
    congr 1; norm_num
  have hrj_sq : rj ^ 2 = shellAmp T u j := by
    dsimp [rj, shellAmp, Sj]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hSj_pos.le]
    congr 1; norm_num
  have hrm_sq : rm ^ 2 = shellAmp T u m := by
    dsimp [rm, shellAmp, Sm]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hSm_pos.le]
    congr 1; norm_num
  let a : T.K → ℝ := fun p => Real.sqrt (modeNorm (u p)) / ri
  let b : T.K → ℝ := fun q => Real.sqrt (modeNorm (u q)) / rj
  let c : T.K → ℝ := fun r => Real.sqrt (modeNorm (u r)) / rm
  have ha3 : ∑ p ∈ shellModes T i, a p ^ 3 = 1 := by
    have : (∑ p ∈ shellModes T i, a p ^ 3) = Si / ri ^ 3 := by
      dsimp [a, Si, shellSum32]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ => div_pow _ _ 3
    rw [this, hri_cube, div_self hSi_pos.ne']
  have hb3 : ∑ q ∈ shellModes T j, b q ^ 3 = 1 := by
    have : (∑ q ∈ shellModes T j, b q ^ 3) = Sj / rj ^ 3 := by
      dsimp [b, Sj, shellSum32]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun q _ => div_pow _ _ 3
    rw [this, hrj_cube, div_self hSj_pos.ne']
  have hc3 : ∑ r ∈ shellModes T m, c r ^ 3 = 1 := by
    have : (∑ r ∈ shellModes T m, c r ^ 3) = Sm / rm ^ 3 := by
      dsimp [c, Sm, shellSum32]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun r _ => div_pow _ _ 3
    rw [this, hrm_cube, div_self hSm_pos.ne']
  have hnorm_sum : (∑ t ∈ shellTriads T i j m, a t.1 ^ 2 * b t.2.1 ^ 2 * c t.2.2 ^ 2) ≤ 1 := by
    have hpt : ∀ t ∈ shellTriads T i j m,
        a t.1 ^ 2 * b t.2.1 ^ 2 * c t.2.2 ^ 2 ≤
          (a t.1 ^ 3 * b t.2.1 ^ 3 + a t.1 ^ 3 * c t.2.2 ^ 3 + b t.2.1 ^ 3 * c t.2.2 ^ 3) / 3 := by
      intro t _
      have ha_nn : 0 ≤ a t.1 := div_nonneg (Real.sqrt_nonneg _) hri_pos.le
      have hb_nn : 0 ≤ b t.2.1 := div_nonneg (Real.sqrt_nonneg _) hrj_pos.le
      have hc_nn : 0 ≤ c t.2.2 := div_nonneg (Real.sqrt_nonneg _) hrm_pos.le
      have ham := am_gm_three (mul_nonneg ha_nn hb_nn) (mul_nonneg ha_nn hc_nn)
        (mul_nonneg hb_nn hc_nn)
      linarith [show (a t.1 * b t.2.1) * (a t.1 * c t.2.2) * (b t.2.1 * c t.2.2) =
          a t.1 ^ 2 * b t.2.1 ^ 2 * c t.2.2 ^ 2 by ring,
        show (a t.1 * b t.2.1) ^ 3 + (a t.1 * c t.2.2) ^ 3 + (b t.2.1 * c t.2.2) ^ 3 =
          a t.1 ^ 3 * b t.2.1 ^ 3 + a t.1 ^ 3 * c t.2.2 ^ 3 + b t.2.1 ^ 3 * c t.2.2 ^ 3 by ring]
    have h12 := sum_shellTriads_pair12_le T i j m
      (f := fun p => a p ^ 3) (g := fun q => b q ^ 3)
      (fun p => pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hri_pos.le) 3)
      (fun q => pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hrj_pos.le) 3)
    have h13 := sum_shellTriads_pair13_le T i j m
      (f := fun p => a p ^ 3) (h := fun r => c r ^ 3)
      (fun p => pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hri_pos.le) 3)
      (fun r => pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hrm_pos.le) 3)
    have h23 := sum_shellTriads_pair23_le T i j m
      (g := fun q => b q ^ 3) (h := fun r => c r ^ 3)
      (fun q => pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hrj_pos.le) 3)
      (fun r => pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hrm_pos.le) 3)
    rw [ha3, hb3, mul_one] at h12
    rw [ha3, hc3, mul_one] at h13
    rw [hb3, hc3, mul_one] at h23
    calc
      ∑ t ∈ shellTriads T i j m, a t.1 ^ 2 * b t.2.1 ^ 2 * c t.2.2 ^ 2
          ≤ ∑ t ∈ shellTriads T i j m,
              (a t.1 ^ 3 * b t.2.1 ^ 3 + a t.1 ^ 3 * c t.2.2 ^ 3 +
                b t.2.1 ^ 3 * c t.2.2 ^ 3) / 3 := Finset.sum_le_sum hpt
      _ = ((∑ t ∈ shellTriads T i j m, a t.1 ^ 3 * b t.2.1 ^ 3) +
            (∑ t ∈ shellTriads T i j m, a t.1 ^ 3 * c t.2.2 ^ 3) +
            (∑ t ∈ shellTriads T i j m, b t.2.1 ^ 3 * c t.2.2 ^ 3)) / 3 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ 1 := by linarith
  have hscale : (∑ t ∈ shellTriads T i j m,
      modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) =
      (ri ^ 2 * rj ^ 2 * rm ^ 2) *
        (∑ t ∈ shellTriads T i j m, a t.1 ^ 2 * b t.2.1 ^ 2 * c t.2.2 ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [a, b, c]
    have hp : Real.sqrt (modeNorm (u t.1)) ^ 2 = modeNorm (u t.1) :=
      Real.sq_sqrt (modeNorm_nonneg _)
    have hq : Real.sqrt (modeNorm (u t.2.1)) ^ 2 = modeNorm (u t.2.1) :=
      Real.sq_sqrt (modeNorm_nonneg _)
    have hr : Real.sqrt (modeNorm (u t.2.2)) ^ 2 = modeNorm (u t.2.2) :=
      Real.sq_sqrt (modeNorm_nonneg _)
    field_simp [hri_pos.ne', hrj_pos.ne', hrm_pos.ne']
    rw [hp, hq, hr]
  rw [hscale, hri_sq, hrj_sq, hrm_sq]
  have hprod_amp : 0 ≤ shellAmp T u i * shellAmp T u j * shellAmp T u m := by
    positivity [shellAmp_nonneg T u i, shellAmp_nonneg T u j, shellAmp_nonneg T u m]
  exact (mul_le_mul_of_nonneg_left hnorm_sum hprod_amp).trans_eq (mul_one _)

private lemma exists_pow_two_succ_gt (K : ℝ) : ∃ m : ℕ, K < (2 : ℝ) ^ (m + 1) := by
  obtain ⟨m, hm⟩ := exists_nat_gt K
  refine ⟨m, hm.trans_le ?_⟩
  have := nat_le_two_pow m
  linarith [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by ring,
    show (0 : ℝ) < (2 : ℝ) ^ m by positivity]

/-- Dyadic shell index `J = ⌊log₂ K⌋` associated to cutoff `K ≥ 1` (`2^J ≤ K < 2^{J+1}`). -/
def dyadicIndex (K : ℝ) : ℕ :=
  if 1 ≤ K then Nat.find (exists_pow_two_succ_gt K) else 0

theorem dyadicIndex_spec {K : ℝ} (hK : 1 ≤ K) :
    (2 : ℝ) ^ dyadicIndex K ≤ K ∧ K < (2 : ℝ) ^ (dyadicIndex K + 1) := by
  unfold dyadicIndex
  simp only [hK, ↓reduceIte]
  set h := exists_pow_two_succ_gt K
  refine ⟨?_, Nat.find_spec h⟩
  rcases hJ : Nat.find h with _ | J'
  · simpa using hK
  · have hlt : J' < Nat.find h := hJ ▸ Nat.lt_succ_self J'
    have hmin : ¬ K < (2 : ℝ) ^ (J' + 1) := Nat.find_min h hlt
    linarith

/-- Largest dyadic shell index occupied by a finite truncation `T`. -/
def maxShell {d : ℕ} (T : TruncD d) : ℕ :=
  T.K.sup shellIndex

/-- Upper shell summation index covering both `maxShell T` and `J + 3`. -/
def activeShellCutoff {d : ℕ} (T : TruncD d) (J : ℕ) : ℕ :=
  max (maxShell T) (J + 3)

theorem shellIndex_le_activeShellCutoff {d : ℕ} (T : TruncD d) (J : ℕ) (k : T.K) :
    shellIndex k.1 ≤ activeShellCutoff T J :=
  (Finset.le_sup k.2).trans (le_max_left _ _)

private def permTriple (idx : Fin 6) (n₁ n₂ n₃ : ℕ) : ℕ × ℕ × ℕ :=
  match idx with
  | ⟨0, _⟩ => (n₁, n₂, n₃)
  | ⟨1, _⟩ => (n₁, n₃, n₂)
  | ⟨2, _⟩ => (n₂, n₁, n₃)
  | ⟨3, _⟩ => (n₂, n₃, n₁)
  | ⟨4, _⟩ => (n₃, n₁, n₂)
  | ⟨5, _⟩ => (n₃, n₂, n₁)

private lemma exists_permTriple_sorted (i j m : ℕ) :
    let n₁ := min i (min j m)
    let n₃ := max i (max j m)
    let n₂ := i + j + m - n₁ - n₃
    n₁ ≤ n₂ ∧ n₂ ≤ n₃ ∧ ∃ idx : Fin 6, permTriple idx n₁ n₂ n₃ = (i, j, m) := by
  intro n₁ n₃ n₂
  rcases le_or_gt i j with hij | hji <;>
  rcases le_or_gt j m with hjm | hmj <;>
  rcases le_or_gt i m with him | hmi
  · have h1 : n₁ = i := by simp [n₁, min_eq_left hij, min_eq_left hjm]
    have h3 : n₃ = m := by simp [n₃, max_eq_right hjm, max_eq_right him]
    have h2 : n₂ = j := by dsimp [n₂]; omega
    exact ⟨by omega, by omega, ⟨0, by decide⟩, by simp [permTriple, h1, h2, h3]⟩
  · omega
  · have h1 : n₁ = i := by simp [n₁, min_eq_left him, min_eq_right hmj.le]
    have h3 : n₃ = j := by simp [n₃, max_eq_left hmj.le, max_eq_right hij]
    have h2 : n₂ = m := by dsimp [n₂]; omega
    exact ⟨by omega, by omega, ⟨1, by decide⟩, by simp [permTriple, h1, h2, h3]⟩
  · have h1 : n₁ = m := by simp [n₁, min_eq_right hmj.le, min_eq_right hmi.le]
    have h3 : n₃ = j := by simp [n₃, max_eq_left hmj.le, max_eq_right hij]
    have h2 : n₂ = i := by dsimp [n₂]; omega
    exact ⟨by omega, by omega, ⟨3, by decide⟩, by simp [permTriple, h1, h2, h3]⟩
  · have h1 : n₁ = j := by simp [n₁, min_eq_left hjm, min_eq_right hji.le]
    have h3 : n₃ = m := by simp [n₃, max_eq_right hjm, max_eq_right him]
    have h2 : n₂ = i := by dsimp [n₂]; omega
    exact ⟨by omega, by omega, ⟨2, by decide⟩, by simp [permTriple, h1, h2, h3]⟩
  · have h1 : n₁ = j := by simp [n₁, min_eq_left hjm, min_eq_right hji.le]
    have h3 : n₃ = i := by simp [n₃, max_eq_right hjm, max_eq_left hmi.le]
    have h2 : n₂ = m := by dsimp [n₂]; omega
    exact ⟨by omega, by omega, ⟨4, by decide⟩, by simp [permTriple, h1, h2, h3]⟩
  · omega
  · have h1 : n₁ = m := by simp [n₁, min_eq_right hmj.le, min_eq_right hmi.le]
    have h3 : n₃ = i := by simp [n₃, max_eq_left hmj.le, max_eq_left hji.le]
    have h2 : n₂ = j := by dsimp [n₂]; omega
    exact ⟨by omega, by omega, ⟨5, by decide⟩, by simp [permTriple, h1, h2, h3]⟩

private lemma pow_two_strictMono {a b : ℕ} (h : (2 : ℝ) ^ a < (2 : ℝ) ^ b) : a < b := by
  by_contra hge
  push Not at hge
  have hle : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) hge
  linarith

/-- **Two-scale dyadic shell flux bound (`|Π_K(u)|`):**
For every record-domain dimension `d`, finite truncation `T`, solenoidal real field `u`, and
wavenumber `K ≥ 1` (`J = dyadicIndex K`, `M = activeShellCutoff T J`),
`|Π_K(u)| ≤ 6 ∑_{n₁ ≤ J+2} ∑_{J ≤ n₂ ≤ M} 2^{n₁} A_{n₁}(u) A_{n₂}(u) (A_{n₂}(u) + A_{n₂+1}(u))`. -/
theorem energyFlux_abs_le_two_scale_shells {d : ℕ} (T : TruncD d) {K : ℝ} (hK : 1 ≤ K)
    {u : ModeField T} (huI : IsIncomp T u) (huR : IsReal T u) :
    let J := dyadicIndex K
    let M := activeShellCutoff T J
    |energyFlux T K u| ≤
      6 * ∑ n₁ ∈ Finset.range (J + 3), ∑ n₂ ∈ Finset.Ico J (M + 1),
        shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ *
          (shellAmp T u n₂ + shellAmp T u (n₂ + 1)) := by
  intro J M
  have hKpos : 0 < K := by linarith
  obtain ⟨hKJ_lo, hKJ_hi⟩ := dyadicIndex_spec hK
  rw [energyFlux_eq_symm_triad_sum T K huI huR]
  let active := (closedTriads T).filter (fun t => triadFluxTerm T K u t ≠ 0)
  have hsum_active : |∑ t ∈ closedTriads T, triadFluxTerm T K u t| ≤
      ∑ t ∈ active, |triadFluxTerm T K u t| := by
    have heq : (∑ t ∈ closedTriads T, triadFluxTerm T K u t) =
        ∑ t ∈ active, triadFluxTerm T K u t := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨ht, hne⟩)
    rw [heq]
    exact Finset.abs_sum_le_sum_abs _ _
  -- Group active triads by their unique triple of dyadic shell indices `(i, j, m)`.
  let τ : T.K × T.K × T.K → ℕ × ℕ × ℕ :=
    fun t => (shellIndex t.1.1, shellIndex t.2.1.1, shellIndex t.2.2.1)
  let validShells : Finset (ℕ × ℕ × ℕ) := active.image τ
  have hpart : (∑ t ∈ active, |triadFluxTerm T K u t|) =
      ∑ ijm ∈ validShells, ∑ t ∈ active.filter (fun t => τ t = ijm), |triadFluxTerm T K u t| :=
    (Finset.sum_fiberwise_of_maps_to (fun _ ht => Finset.mem_image_of_mem τ ht) _).symm
  -- Bound each valid shell fiber by `2^{min(i,j,m)} A_i A_j A_m`.
  let F : ℕ × ℕ × ℕ → ℝ := fun ijm =>
    shellWavenumber (min ijm.1 (min ijm.2.1 ijm.2.2)) *
      (shellAmp T u ijm.1 * shellAmp T u ijm.2.1 * shellAmp T u ijm.2.2)
  have hF_nn : ∀ ijm, 0 ≤ F ijm := fun ijm => by
    dsimp [F]
    positivity [shellWavenumber_pos (min ijm.1 (min ijm.2.1 ijm.2.2)),
      shellAmp_nonneg T u ijm.1, shellAmp_nonneg T u ijm.2.1, shellAmp_nonneg T u ijm.2.2]
  have hfiber_le : ∀ ijm ∈ validShells,
      (∑ t ∈ active.filter (fun t => τ t = ijm), |triadFluxTerm T K u t|) ≤ F ijm := by
    intro ijm _
    have hsub_shell : active.filter (fun t => τ t = ijm) ⊆
        shellTriads T ijm.1 ijm.2.1 ijm.2.2 := by
      intro t ht
      obtain ⟨ht_act, hτ⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht_cl, hne⟩ := Finset.mem_filter.mp ht_act
      obtain ⟨hp0, hq0, hr0, _, _⟩ := (triadFluxTerm_support_and_le hKpos huI ht_cl).1 hne
      have hi : shellIndex t.1.1 = ijm.1 := congrArg Prod.fst hτ
      have hj : shellIndex t.2.1.1 = ijm.2.1 := congrArg (Prod.fst ∘ Prod.snd) hτ
      have hm : shellIndex t.2.2.1 = ijm.2.2 := congrArg (Prod.snd ∘ Prod.snd) hτ
      refine Finset.mem_filter.mpr ⟨ht_cl, ?_, ?_, ?_⟩
      · rw [← hi]; exact inDyadicShell_shellIndex hp0
      · rw [← hj]; exact inDyadicShell_shellIndex hq0
      · rw [← hm]; exact inDyadicShell_shellIndex hr0
    have hpt_le : ∀ t ∈ active.filter (fun t => τ t = ijm),
        |triadFluxTerm T K u t| ≤
          shellWavenumber (min ijm.1 (min ijm.2.1 ijm.2.2)) *
            (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) := by
      intro t ht
      have ht_sh := hsub_shell ht
      obtain ⟨ht_cl, hi, hj, hm⟩ := Finset.mem_filter.mp ht_sh
      have hbase := (triadFluxTerm_support_and_le hKpos huI ht_cl).2
      have hmin_wn : min (waveNorm t.1.1) (min (waveNorm t.2.1.1) (waveNorm t.2.2.1)) ≤
          shellWavenumber (min ijm.1 (min ijm.2.1 ijm.2.2)) := by
        unfold shellWavenumber
        rcases min_cases ijm.1 (min ijm.2.1 ijm.2.2) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]
          exact (min_le_left _ _).trans hi.2
        · rw [h1]
          rcases min_cases ijm.2.1 ijm.2.2 with ⟨h2, _⟩ | ⟨h2, _⟩
          · rw [h2]
            exact (min_le_right _ _).trans ((min_le_left _ _).trans hj.2)
          · rw [h2]
            exact (min_le_right _ _).trans ((min_le_right _ _).trans hm.2)
      exact hbase.trans (mul_le_mul_of_nonneg_right hmin_wn (by
        positivity [modeNorm_nonneg (u t.1), modeNorm_nonneg (u t.2.1), modeNorm_nonneg (u t.2.2)]))
    calc
      ∑ t ∈ active.filter (fun t => τ t = ijm), |triadFluxTerm T K u t|
          ≤ ∑ t ∈ active.filter (fun t => τ t = ijm),
              shellWavenumber (min ijm.1 (min ijm.2.1 ijm.2.2)) *
                (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) :=
            Finset.sum_le_sum hpt_le
      _ ≤ ∑ t ∈ shellTriads T ijm.1 ijm.2.1 ijm.2.2,
            shellWavenumber (min ijm.1 (min ijm.2.1 ijm.2.2)) *
              (modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_shell fun t _ _ => by
              positivity [shellWavenumber_pos (min ijm.1 (min ijm.2.1 ijm.2.2)),
                modeNorm_nonneg (u t.1), modeNorm_nonneg (u t.2.1), modeNorm_nonneg (u t.2.2)]
      _ = shellWavenumber (min ijm.1 (min ijm.2.1 ijm.2.2)) *
            ∑ t ∈ shellTriads T ijm.1 ijm.2.1 ijm.2.2,
              modeNorm (u t.1) * modeNorm (u t.2.1) * modeNorm (u t.2.2) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ F ijm :=
            mul_le_mul_of_nonneg_left (young_triad_shell_bound T u ijm.1 ijm.2.1 ijm.2.2)
              (shellWavenumber_pos _).le
  -- Cover `validShells` by the 6 permutations of `(n₁, n₂, n₂ + b)`.
  let paramSet : Finset (Fin 6 × ℕ × ℕ × ℕ) :=
    Finset.univ ×ˢ (Finset.range (J + 3) ×ˢ (Finset.Ico J (M + 1) ×ˢ ({0, 1} : Finset ℕ)))
  let g : Fin 6 × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ :=
    fun x => permTriple x.1 x.2.1 x.2.2.1 (x.2.2.1 + x.2.2.2)
  have hcover : validShells ⊆ paramSet.image g := by
    intro ijm hijm
    rcases Finset.mem_image.mp hijm with ⟨t, ht_act, rfl⟩
    obtain ⟨ht_cl, hne⟩ := Finset.mem_filter.mp ht_act
    obtain ⟨hp0, hq0, hr0, hmin_lt, hmax_gt⟩ :=
      (triadFluxTerm_support_and_le hKpos huI ht_cl).1 hne
    set i := shellIndex t.1.1
    set j := shellIndex t.2.1.1
    set m := shellIndex t.2.2.1
    have hi_sh : inDyadicShell i t.1.1 := inDyadicShell_shellIndex hp0
    have hj_sh : inDyadicShell j t.2.1.1 := inDyadicShell_shellIndex hq0
    have hm_sh : inDyadicShell m t.2.2.1 := inDyadicShell_shellIndex hr0
    have hi_M : i ≤ M := shellIndex_le_activeShellCutoff T J t.1
    have hj_M : j ≤ M := shellIndex_le_activeShellCutoff T J t.2.1
    have hm_M : m ≤ M := shellIndex_le_activeShellCutoff T J t.2.2
    set n₁ := min i (min j m)
    set n₃ := max i (max j m)
    set n₂ := i + j + m - n₁ - n₃
    obtain ⟨hn12, hn23, idx, hperm⟩ := exists_permTriple_sorted i j m
    have hn1_le : n₁ ≤ J + 2 := by
      have h2K : 2 * K < (2 : ℝ) ^ (J + 2) := by
        linarith [show (2 : ℝ) ^ (J + 2) = 2 * (2 : ℝ) ^ (J + 1) by ring]
      rcases min_cases (waveNorm t.2.1.1) (waveNorm t.2.2.1) with ⟨hmc, _⟩ | ⟨hmc, _⟩
      · have hj_lt : (2 : ℝ) ^ j < (2 : ℝ) ^ (J + 3) := by
          have := hj_sh.1
          linarith [show (2 : ℝ) ^ (J + 3) = 2 * (2 : ℝ) ^ (J + 2) by ring]
        have hj_le : j ≤ J + 2 := Nat.lt_succ_iff.mp (pow_two_strictMono hj_lt)
        have : n₁ ≤ j := (min_le_right _ _).trans (min_le_left _ _)
        omega
      · have hm_lt : (2 : ℝ) ^ m < (2 : ℝ) ^ (J + 3) := by
          have := hm_sh.1
          linarith [show (2 : ℝ) ^ (J + 3) = 2 * (2 : ℝ) ^ (J + 2) by ring]
        have hm_le : m ≤ J + 2 := Nat.lt_succ_iff.mp (pow_two_strictMono hm_lt)
        have : n₁ ≤ m := (min_le_right _ _).trans (min_le_right _ _)
        omega
    have hn3_ge : J + 1 ≤ n₃ := by
      rcases max_cases (waveNorm t.2.1.1) (waveNorm t.2.2.1) with ⟨hmc, _⟩ | ⟨hmc, _⟩
      · have hj_gt : (2 : ℝ) ^ J < (2 : ℝ) ^ j := by linarith [hj_sh.2]
        have hj_ge : J + 1 ≤ j := pow_two_strictMono hj_gt
        have : j ≤ n₃ := (le_max_left _ _).trans (le_max_right _ _)
        omega
      · have hm_gt : (2 : ℝ) ^ J < (2 : ℝ) ^ m := by linarith [hm_sh.2]
        have hm_ge : J + 1 ≤ m := pow_two_strictMono hm_gt
        have : m ≤ n₃ := (le_max_right _ _).trans (le_max_right _ _)
        omega
    have hn3_le_succ : n₃ ≤ n₂ + 1 := by
      have hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht_cl).2
      fin_cases idx
      · -- (n₁, n₂, n₃) = (i, j, m)
        have hi_eq : n₁ = i := congrArg Prod.fst hperm
        have hj_eq : n₂ = j := congrArg (Prod.fst ∘ Prod.snd) hperm
        have hm_eq : n₃ = m := congrArg (Prod.snd ∘ Prod.snd) hperm
        have hr_le : waveNorm t.2.2.1 ≤ waveNorm t.1.1 + waveNorm t.2.1.1 := by
          rw [eq_neg_of_add_eq_zero_right hpqr, waveNorm_neg]
          exact waveNorm_add_le _ _
        have hpow : (2 : ℝ) ^ n₃ < (2 : ℝ) ^ (n₂ + 2) := by
          rw [hm_eq]
          have h1 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) (hi_eq ▸ hn12)
          have h2 : (2 : ℝ) ^ j = (2 : ℝ) ^ n₂ := by rw [hj_eq]
          linarith [hm_sh.1, hi_sh.2, hj_sh.2,
            show (2 : ℝ) ^ (n₂ + 2) = 4 * (2 : ℝ) ^ n₂ by ring]
        exact Nat.lt_succ_iff.mp (pow_two_strictMono hpow)
      · -- (n₁, n₃, n₂) = (i, j, m)
        have hi_eq : n₁ = i := congrArg Prod.fst hperm
        have hj_eq : n₃ = j := congrArg (Prod.fst ∘ Prod.snd) hperm
        have hm_eq : n₂ = m := congrArg (Prod.snd ∘ Prod.snd) hperm
        have hq_le : waveNorm t.2.1.1 ≤ waveNorm t.1.1 + waveNorm t.2.2.1 := by
          have hpqr' : t.1.1 + t.2.2.1 + t.2.1.1 = 0 := by rw [add_right_comm]; exact hpqr
          rw [eq_neg_of_add_eq_zero_right hpqr', waveNorm_neg]
          exact waveNorm_add_le _ _
        have hpow : (2 : ℝ) ^ n₃ < (2 : ℝ) ^ (n₂ + 2) := by
          rw [hj_eq]
          have h1 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) (hi_eq ▸ hn12)
          have h2 : (2 : ℝ) ^ m = (2 : ℝ) ^ n₂ := by rw [hm_eq]
          linarith [hj_sh.1, hi_sh.2, hm_sh.2,
            show (2 : ℝ) ^ (n₂ + 2) = 4 * (2 : ℝ) ^ n₂ by ring]
        exact Nat.lt_succ_iff.mp (pow_two_strictMono hpow)
      · -- (n₂, n₁, n₃) = (i, j, m)
        have hi_eq : n₂ = i := congrArg Prod.fst hperm
        have hj_eq : n₁ = j := congrArg (Prod.fst ∘ Prod.snd) hperm
        have hm_eq : n₃ = m := congrArg (Prod.snd ∘ Prod.snd) hperm
        have hr_le : waveNorm t.2.2.1 ≤ waveNorm t.1.1 + waveNorm t.2.1.1 := by
          rw [eq_neg_of_add_eq_zero_right hpqr, waveNorm_neg]
          exact waveNorm_add_le _ _
        have hpow : (2 : ℝ) ^ n₃ < (2 : ℝ) ^ (n₂ + 2) := by
          rw [hm_eq]
          have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) (hj_eq ▸ hn12)
          have h2 : (2 : ℝ) ^ i = (2 : ℝ) ^ n₂ := by rw [hi_eq]
          linarith [hm_sh.1, hi_sh.2, hj_sh.2,
            show (2 : ℝ) ^ (n₂ + 2) = 4 * (2 : ℝ) ^ n₂ by ring]
        exact Nat.lt_succ_iff.mp (pow_two_strictMono hpow)
      · -- (n₂, n₃, n₁) = (i, j, m)
        have hi_eq : n₂ = i := congrArg Prod.fst hperm
        have hj_eq : n₃ = j := congrArg (Prod.fst ∘ Prod.snd) hperm
        have hm_eq : n₁ = m := congrArg (Prod.snd ∘ Prod.snd) hperm
        have hq_le : waveNorm t.2.1.1 ≤ waveNorm t.1.1 + waveNorm t.2.2.1 := by
          have hpqr' : t.1.1 + t.2.2.1 + t.2.1.1 = 0 := by rw [add_right_comm]; exact hpqr
          rw [eq_neg_of_add_eq_zero_right hpqr', waveNorm_neg]
          exact waveNorm_add_le _ _
        have hpow : (2 : ℝ) ^ n₃ < (2 : ℝ) ^ (n₂ + 2) := by
          rw [hj_eq]
          have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) (hm_eq ▸ hn12)
          have h2 : (2 : ℝ) ^ i = (2 : ℝ) ^ n₂ := by rw [hi_eq]
          linarith [hj_sh.1, hi_sh.2, hm_sh.2,
            show (2 : ℝ) ^ (n₂ + 2) = 4 * (2 : ℝ) ^ n₂ by ring]
        exact Nat.lt_succ_iff.mp (pow_two_strictMono hpow)
      · -- (n₃, n₁, n₂) = (i, j, m)
        have hi_eq : n₃ = i := congrArg Prod.fst hperm
        have hj_eq : n₁ = j := congrArg (Prod.fst ∘ Prod.snd) hperm
        have hm_eq : n₂ = m := congrArg (Prod.snd ∘ Prod.snd) hperm
        have hp_le : waveNorm t.1.1 ≤ waveNorm t.2.1.1 + waveNorm t.2.2.1 := by
          have hpqr' : t.2.1.1 + t.2.2.1 + t.1.1 = 0 := by abel_nf at hpqr ⊢; exact hpqr
          rw [eq_neg_of_add_eq_zero_right hpqr', waveNorm_neg]
          exact waveNorm_add_le _ _
        have hpow : (2 : ℝ) ^ n₃ < (2 : ℝ) ^ (n₂ + 2) := by
          rw [hi_eq]
          have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) (hj_eq ▸ hn12)
          have h2 : (2 : ℝ) ^ m = (2 : ℝ) ^ n₂ := by rw [hm_eq]
          linarith [hi_sh.1, hj_sh.2, hm_sh.2,
            show (2 : ℝ) ^ (n₂ + 2) = 4 * (2 : ℝ) ^ n₂ by ring]
        exact Nat.lt_succ_iff.mp (pow_two_strictMono hpow)
      · -- (n₃, n₂, n₁) = (i, j, m)
        have hi_eq : n₃ = i := congrArg Prod.fst hperm
        have hj_eq : n₂ = j := congrArg (Prod.fst ∘ Prod.snd) hperm
        have hm_eq : n₁ = m := congrArg (Prod.snd ∘ Prod.snd) hperm
        have hp_le : waveNorm t.1.1 ≤ waveNorm t.2.1.1 + waveNorm t.2.2.1 := by
          have hpqr' : t.2.1.1 + t.2.2.1 + t.1.1 = 0 := by abel_nf at hpqr ⊢; exact hpqr
          rw [eq_neg_of_add_eq_zero_right hpqr', waveNorm_neg]
          exact waveNorm_add_le _ _
        have hpow : (2 : ℝ) ^ n₃ < (2 : ℝ) ^ (n₂ + 2) := by
          rw [hi_eq]
          have h1 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) (hm_eq ▸ hn12)
          have h2 : (2 : ℝ) ^ j = (2 : ℝ) ^ n₂ := by rw [hj_eq]
          linarith [hi_sh.1, hj_sh.2, hm_sh.2,
            show (2 : ℝ) ^ (n₂ + 2) = 4 * (2 : ℝ) ^ n₂ by ring]
        exact Nat.lt_succ_iff.mp (pow_two_strictMono hpow)
    have hn3_M : n₃ ≤ M := max_le hi_M (max_le hj_M hm_M)
    have hn2_J : J ≤ n₂ := by omega
    have hn2_M : n₂ < M + 1 := by omega
    set b := n₃ - n₂
    have hb_mem : b ∈ ({0, 1} : Finset ℕ) := by
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with hb | hb <;> simp [hb]
    refine Finset.mem_image.mpr ⟨(idx, n₁, n₂, b), ?_, ?_⟩
    · dsimp [paramSet]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn1_le),
          Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hn2_J, hn2_M⟩, hb_mem⟩⟩⟩
    · dsimp [g]
      have hn3_eq : n₂ + b = n₃ := by omega
      rw [hn3_eq]
      exact hperm
  have hF_perm_le : ∀ (idx : Fin 6) (n₁ n₂ b : ℕ),
      F (permTriple idx n₁ n₂ (n₂ + b)) ≤
        shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b) := by
    intro idx n₁ n₂ b
    have hmin_le : min (permTriple idx n₁ n₂ (n₂ + b)).1
        (min (permTriple idx n₁ n₂ (n₂ + b)).2.1 (permTriple idx n₁ n₂ (n₂ + b)).2.2) ≤ n₁ := by
      fin_cases idx <;> dsimp [permTriple]
      · exact min_le_left _ _
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
    have hwn_le : shellWavenumber (min (permTriple idx n₁ n₂ (n₂ + b)).1
        (min (permTriple idx n₁ n₂ (n₂ + b)).2.1 (permTriple idx n₁ n₂ (n₂ + b)).2.2)) ≤
        shellWavenumber n₁ := pow_le_pow_right₀ (by norm_num) hmin_le
    have hamp_eq :
        shellAmp T u (permTriple idx n₁ n₂ (n₂ + b)).1 *
          shellAmp T u (permTriple idx n₁ n₂ (n₂ + b)).2.1 *
          shellAmp T u (permTriple idx n₁ n₂ (n₂ + b)).2.2 =
        shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b) := by
      fin_cases idx <;> dsimp [permTriple] <;> ring
    dsimp [F]
    rw [hamp_eq]
    have hamp_nn : 0 ≤ shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b) := by
      positivity [shellAmp_nonneg T u n₁, shellAmp_nonneg T u n₂, shellAmp_nonneg T u (n₂ + b)]
    calc
      shellWavenumber _ * (shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b))
          ≤ shellWavenumber n₁ * (shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b)) :=
            mul_le_mul_of_nonneg_right hwn_le hamp_nn
      _ = shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b) := by ring
  calc
    |∑ t ∈ closedTriads T, triadFluxTerm T K u t|
        ≤ ∑ t ∈ active, |triadFluxTerm T K u t| := hsum_active
    _ = ∑ ijm ∈ validShells, ∑ t ∈ active.filter (fun t => τ t = ijm), |triadFluxTerm T K u t| :=
          hpart
    _ ≤ ∑ ijm ∈ validShells, F ijm := Finset.sum_le_sum hfiber_le
    _ ≤ ∑ ijm ∈ paramSet.image g, F ijm :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun ijm _ _ => hF_nn ijm
    _ ≤ ∑ x ∈ paramSet, F (g x) := Finset.sum_image_le_of_nonneg fun y _ => hF_nn y
    _ ≤ ∑ x ∈ paramSet,
          shellWavenumber x.2.1 * shellAmp T u x.2.1 * shellAmp T u x.2.2.1 *
            shellAmp T u (x.2.2.1 + x.2.2.2) :=
          Finset.sum_le_sum fun x _ => hF_perm_le x.1 x.2.1 x.2.2.1 x.2.2.2
    _ = 6 * ∑ n₁ ∈ Finset.range (J + 3), ∑ n₂ ∈ Finset.Ico J (M + 1),
          shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ *
            (shellAmp T u n₂ + shellAmp T u (n₂ + 1)) := by
          dsimp [paramSet]
          rw [Finset.sum_product]
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          congr 1
          rw [Finset.sum_product]
          dsimp only
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.sum_product]
          dsimp only
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          have h01 : ({0, 1} : Finset ℕ) = insert 0 {1} := rfl
          rw [h01, Finset.sum_insert (by decide), Finset.sum_singleton, add_zero]
          ring

/-! ## Section 5: CCFS Shell-Locality Kernel, Besov `K^{1 - 3α}` Decay, and Zero Flux Limit -/

/-- The Cheskidov–Constantin–Friedlander–Shvydkoy (2008) dyadic shell-locality kernel
`κ(J, n) = 2^{-(2/3)|n - J|}` concentrating the energy flux on shells `n` near `J = ⌊log₂ K⌋`. -/
def localityKernel (J n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(2 / 3 : ℝ) * |(n : ℝ) - (J : ℝ)|)

/-- Universal constant `C = 416` in the CCFS shell-localized cubic flux bound. -/
def fluxLocalityConst : ℝ := 416

theorem localityKernel_pos (J n : ℕ) : 0 < localityKernel J n :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma geom_sum_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, r ^ k) ≤ 1 / (1 - r) := by
  have hid : (1 - r) * (∑ k ∈ Finset.range N, r ^ k) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

private lemma geom_sum_le_of_gt_one {r : ℝ} (hr1 : 1 < r) (N : ℕ) :
    (∑ k ∈ Finset.range N, r ^ k) ≤ r ^ N / (r - 1) := by
  have hid : (r - 1) * (∑ k ∈ Finset.range N, r ^ k) = r ^ N - 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hpos : 0 < r - 1 := by linarith
  rw [le_div_iff₀ hpos, mul_comm]
  linarith

private lemma two_rpow_neg_two_thirds_le : (2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 / 3 := by
  by_contra hgt
  push Not at hgt
  have hcube : (2 / 3 : ℝ) ^ 3 < ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 :=
    pow_lt_pow_left₀ hgt (by norm_num) (by decide)
  have hrhs : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hrhs] at hcube
  norm_num at hcube

private lemma sum_localityKernel_Ico_le (J N : ℕ) :
    (∑ n ∈ Finset.Ico J N, localityKernel J n) ≤ 3 := by
  by_cases hJN : J < N
  · have hbij : (∑ n ∈ Finset.Ico J N, localityKernel J n) =
        ∑ k ∈ Finset.range (N - J), ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k := by
      refine Finset.sum_bij (fun n _ => n - J) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        simp only [Finset.mem_range]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Ico] at ha hb
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨J + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_Ico] at hn
        dsimp [localityKernel]
        have habs : |(n : ℝ) - (J : ℝ)| = ((n - J : ℕ) : ℝ) := by
          have hnJ : (J : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hcast : ((n - J : ℕ) : ℝ) = (n : ℝ) - (J : ℝ) := by
            have : (J + (n - J) : ℕ) = n := by omega
            have hR : ((J + (n - J) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
            push_cast at hR
            linarith
          rw [hcast, abs_of_nonneg (by linarith)]
        rw [habs, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hbij]
    have hmono : (∑ k ∈ Finset.range (N - J), ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ k) ≤
        ∑ k ∈ Finset.range (N - J), (2 / 3 : ℝ) ^ k :=
      Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (by positivity) two_rpow_neg_two_thirds_le k
    have hgeom := geom_sum_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) (N - J)
    linarith [show (1 : ℝ) / (1 - 2 / 3) = 3 by norm_num]
  · rw [Finset.Ico_eq_empty hJN, Finset.sum_empty]
    norm_num

private lemma sum_localityKernel_range_le (J : ℕ) :
    (∑ n ∈ Finset.range (J + 3), localityKernel J n) ≤ 5 := by
  have hsplit : Finset.range (J + 3) = Finset.range J ∪ Finset.Ico J (J + 3) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range J) (Finset.Ico J (J + 3)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_range, Finset.mem_Ico] at hn1 hn2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhi : (∑ n ∈ Finset.Ico J (J + 3), localityKernel J n) ≤ 3 :=
    sum_localityKernel_Ico_le J (J + 3)
  have hlo : (∑ n ∈ Finset.range J, localityKernel J n) ≤ 2 := by
    have hflip : (∑ n ∈ Finset.range J, localityKernel J n) =
        ∑ k ∈ Finset.range J, ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (k + 1) := by
      let e : ℕ → ℕ := fun k => J - 1 - k
      have hbij : Finset.sum (Finset.range J) (fun n => localityKernel J n) =
          Finset.sum (Finset.range J) (fun k => localityKernel J (J - 1 - k)) := by
        refine Finset.sum_bij (fun n _ => J - 1 - n) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_range] at hn ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
        · intro b hb; simp only [Finset.mem_range] at hb
          exact ⟨J - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
        · intro a ha; simp only [Finset.mem_range] at ha
          have : J - 1 - (J - 1 - a) = a := by omega
          rw [this]
      rw [hbij]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkJ : k < J := Finset.mem_range.mp hk
      dsimp [localityKernel]
      have habs : |((J - 1 - k : ℕ) : ℝ) - (J : ℝ)| = ((k + 1 : ℕ) : ℝ) := by
        have hnat : (J - 1 - k) + (k + 1) = J := by omega
        have hcast : ((J - 1 - k : ℕ) : ℝ) - (J : ℝ) = -((k + 1 : ℕ) : ℝ) := by
          have : ((J - 1 - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (J : ℝ) := by exact_mod_cast hnat
          linarith
        rw [hcast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [habs, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hflip]
    have hmono : (∑ k ∈ Finset.range J, ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (k + 1)) ≤
        (2 / 3 : ℝ) * ∑ k ∈ Finset.range J, (2 / 3 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have := pow_le_pow_left₀ (by positivity) two_rpow_neg_two_thirds_le (k + 1)
      linarith [show (2 / 3 : ℝ) ^ (k + 1) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ k by ring]
    have hgeom := geom_sum_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) J
    linarith [show (1 : ℝ) / (1 - 2 / 3) = 3 by norm_num]
  linarith

/-- **Cheskidov–Constantin–Friedlander–Shvydkoy (2008, Eq. 20) localized cubic shell flux bound:**
For every record-domain dimension `d`, finite truncation `T`, solenoidal real field `u`, and
`K ≥ 1` (`J = dyadicIndex K`, `M = activeShellCutoff T J`),
`|Π_K(u)| ≤ 416 ∑_{n ≤ M+1} 2^{-(2/3)|n - J|} A_n(u)³ K_n`. -/
theorem energyFlux_abs_le_localized_shells {d : ℕ} (T : TruncD d) {K : ℝ} (hK : 1 ≤ K)
    {u : ModeField T} (huI : IsIncomp T u) (huR : IsReal T u) :
    let J := dyadicIndex K
    let M := activeShellCutoff T J
    |energyFlux T K u| ≤
      fluxLocalityConst * ∑ n ∈ Finset.range (M + 2),
        localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n := by
  intro J M
  have htwo := energyFlux_abs_le_two_scale_shells T hK huI huR
  dsimp only at htwo
  set B : ℕ → ℝ := fun n => (shellAmp T u n) ^ 3 * shellWavenumber n
  have hB_nn : ∀ n, 0 ≤ B n := fun n =>
    mul_nonneg (pow_nonneg (shellAmp_nonneg T u n) 3) (shellWavenumber_pos n).le
  -- Pointwise bound on `2^{n₁} A_{n₁} A_{n₂} A_{n₂ + b}` for `n₁ ≤ J+2`, `n₂ ≥ J`, `b ∈ {0, 1}`.
  have hterm : ∀ (n₁ n₂ b : ℕ), n₁ ≤ J + 2 → J ≤ n₂ → b ≤ 1 →
      shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b) ≤
        (8 / 3 : ℝ) *
          (localityKernel J n₁ * localityKernel J n₂ * B n₁ +
           localityKernel J n₁ * localityKernel J n₂ * B n₂ +
           localityKernel J n₁ * localityKernel J (n₂ + b) * B (n₂ + b)) := by
    intro n₁ n₂ b hn1 hn2 hb
    set x := (shellWavenumber n₁) ^ ((1 : ℝ) / 3) * shellAmp T u n₁
    set y := (shellWavenumber n₂) ^ ((1 : ℝ) / 3) * shellAmp T u n₂
    set z := (shellWavenumber (n₂ + b)) ^ ((1 : ℝ) / 3) * shellAmp T u (n₂ + b)
    have hx_nn : 0 ≤ x := mul_nonneg (Real.rpow_nonneg (shellWavenumber_pos n₁).le _) (shellAmp_nonneg _ _ _)
    have hy_nn : 0 ≤ y := mul_nonneg (Real.rpow_nonneg (shellWavenumber_pos n₂).le _) (shellAmp_nonneg _ _ _)
    have hz_nn : 0 ≤ z := mul_nonneg (Real.rpow_nonneg (shellWavenumber_pos _).le _) (shellAmp_nonneg _ _ _)
    have hx3 : x ^ 3 = B n₁ := by
      dsimp [x, B]
      rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (shellWavenumber_pos n₁).le]
      norm_num; ring
    have hy3 : y ^ 3 = B n₂ := by
      dsimp [y, B]
      rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (shellWavenumber_pos n₂).le]
      norm_num; ring
    have hz3 : z ^ 3 = B (n₂ + b) := by
      dsimp [z, B]
      rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (shellWavenumber_pos _).le]
      norm_num; ring
    have ham : x * y * z ≤ (B n₁ + B n₂ + B (n₂ + b)) / 3 := by
      simpa [hx3, hy3, hz3] using am_gm_three hx_nn hy_nn hz_nn
    set e : ℝ := (2 * (n₁ : ℝ) - (n₂ : ℝ) - ((n₂ + b : ℕ) : ℝ)) / 3
    have hprod_eq : shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b) =
        (2 : ℝ) ^ e * (x * y * z) := by
      dsimp [x, y, z, shellWavenumber, e]
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hpow_comb : (2 : ℝ) ^ e * ((((2 : ℝ) ^ n₁) ^ ((1 : ℝ) / 3)) *
          (((2 : ℝ) ^ n₂) ^ ((1 : ℝ) / 3)) * (((2 : ℝ) ^ (n₂ + b)) ^ ((1 : ℝ) / 3))) =
          (2 : ℝ) ^ n₁ := by
        rw [← Real.rpow_natCast 2 n₁, ← Real.rpow_natCast 2 n₂, ← Real.rpow_natCast 2 (n₂ + b),
          ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le, ← Real.rpow_mul h2pos.le,
          ← Real.rpow_add h2pos, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
        congr 1
        dsimp [e]
        ring
      calc
        (2 : ℝ) ^ n₁ * shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b)
            = ((2 : ℝ) ^ e * ((((2 : ℝ) ^ n₁) ^ ((1 : ℝ) / 3)) *
                (((2 : ℝ) ^ n₂) ^ ((1 : ℝ) / 3)) * (((2 : ℝ) ^ (n₂ + b)) ^ ((1 : ℝ) / 3)))) *
              (shellAmp T u n₁ * shellAmp T u n₂ * shellAmp T u (n₂ + b)) := by
              rw [hpow_comb]; ring
        _ = (2 : ℝ) ^ e *
            ((((2 : ℝ) ^ n₁) ^ ((1 : ℝ) / 3) * shellAmp T u n₁) *
             (((2 : ℝ) ^ n₂) ^ ((1 : ℝ) / 3) * shellAmp T u n₂) *
             (((2 : ℝ) ^ (n₂ + b)) ^ ((1 : ℝ) / 3) * shellAmp T u (n₂ + b))) := by ring
    have hn1_abs : (n₁ : ℝ) - (J : ℝ) ≤ 4 - |(n₁ : ℝ) - (J : ℝ)| := by
      have hn1R : (n₁ : ℝ) ≤ (J : ℝ) + 2 := by exact_mod_cast hn1
      rcases le_total (n₁ : ℝ) (J : ℝ) with hle | hge
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hn2_abs : |(n₂ : ℝ) - (J : ℝ)| = (n₂ : ℝ) - (J : ℝ) := by
      have hn2R : (J : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn2
      exact abs_of_nonneg (by linarith)
    have hn3_abs : |((n₂ + b : ℕ) : ℝ) - (J : ℝ)| = (n₂ : ℝ) + (b : ℝ) - (J : ℝ) := by
      have hn2R : (J : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn2
      have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      push_cast
      rw [abs_of_nonneg (by linarith)]
    have he_le12 : e ≤ 3 - (2 / 3 : ℝ) * |(n₁ : ℝ) - (J : ℝ)| -
        (2 / 3 : ℝ) * |(n₂ : ℝ) - (J : ℝ)| := by
      rw [hn2_abs]
      dsimp [e]
      have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      push_cast
      linarith
    have he_le13 : e ≤ 3 - (2 / 3 : ℝ) * |(n₁ : ℝ) - (J : ℝ)| -
        (2 / 3 : ℝ) * |((n₂ + b : ℕ) : ℝ) - (J : ℝ)| := by
      rw [hn3_abs]
      dsimp [e]
      have hbR : (b : ℝ) ≤ 1 := by exact_mod_cast hb
      push_cast
      linarith
    have hpow12 : (2 : ℝ) ^ e ≤ 8 * localityKernel J n₁ * localityKernel J n₂ := by
      have h1 : (2 : ℝ) ^ e ≤
          (2 : ℝ) ^ (3 - (2 / 3 : ℝ) * |(n₁ : ℝ) - (J : ℝ)| -
            (2 / 3 : ℝ) * |(n₂ : ℝ) - (J : ℝ)|) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le12
      have h2 : (2 : ℝ) ^ (3 - (2 / 3 : ℝ) * |(n₁ : ℝ) - (J : ℝ)| -
            (2 / 3 : ℝ) * |(n₂ : ℝ) - (J : ℝ)|) =
          8 * localityKernel J n₁ * localityKernel J n₂ := by
        dsimp [localityKernel]
        have hpos : (0 : ℝ) < 2 := by norm_num
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [h8, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 1; ring
      exact h1.trans_eq h2
    have hpow13 : (2 : ℝ) ^ e ≤ 8 * localityKernel J n₁ * localityKernel J (n₂ + b) := by
      have h1 : (2 : ℝ) ^ e ≤
          (2 : ℝ) ^ (3 - (2 / 3 : ℝ) * |(n₁ : ℝ) - (J : ℝ)| -
            (2 / 3 : ℝ) * |((n₂ + b : ℕ) : ℝ) - (J : ℝ)|) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le13
      have h2 : (2 : ℝ) ^ (3 - (2 / 3 : ℝ) * |(n₁ : ℝ) - (J : ℝ)| -
            (2 / 3 : ℝ) * |((n₂ + b : ℕ) : ℝ) - (J : ℝ)|) =
          8 * localityKernel J n₁ * localityKernel J (n₂ + b) := by
        dsimp [localityKernel]
        have hpos : (0 : ℝ) < 2 := by norm_num
        have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [h8, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 1; ring
      exact h1.trans_eq h2
    rw [hprod_eq]
    calc
      (2 : ℝ) ^ e * (x * y * z)
          ≤ (2 : ℝ) ^ e * ((B n₁ + B n₂ + B (n₂ + b)) / 3) :=
            mul_le_mul_of_nonneg_left ham (Real.rpow_nonneg (by norm_num) _)
      _ = ((2 : ℝ) ^ e * B n₁ + (2 : ℝ) ^ e * B n₂ + (2 : ℝ) ^ e * B (n₂ + b)) / 3 := by ring
      _ ≤ ((8 * localityKernel J n₁ * localityKernel J n₂) * B n₁ +
           (8 * localityKernel J n₁ * localityKernel J n₂) * B n₂ +
           (8 * localityKernel J n₁ * localityKernel J (n₂ + b)) * B (n₂ + b)) / 3 := by
            have t1 := mul_le_mul_of_nonneg_right hpow12 (hB_nn n₁)
            have t2 := mul_le_mul_of_nonneg_right hpow12 (hB_nn n₂)
            have t3 := mul_le_mul_of_nonneg_right hpow13 (hB_nn (n₂ + b))
            linarith
      _ = (8 / 3 : ℝ) *
          (localityKernel J n₁ * localityKernel J n₂ * B n₁ +
           localityKernel J n₁ * localityKernel J n₂ * B n₂ +
           localityKernel J n₁ * localityKernel J (n₂ + b) * B (n₂ + b)) := by ring
  -- Sum over `n₁ ∈ range (J + 3)` and `n₂ ∈ Ico J (M + 1)`.
  set S_all := ∑ n ∈ Finset.range (M + 2), localityKernel J n * B n
  have hsub_n1 : Finset.range (J + 3) ⊆ Finset.range (M + 2) := by
    intro n hn
    have hJM : J + 3 ≤ M := le_max_right _ _
    simp only [Finset.mem_range] at hn ⊢
    omega
  have hsub_n2 : Finset.Ico J (M + 1) ⊆ Finset.range (M + 2) := by
    intro n hn
    simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢
    omega
  have hsum_n1_B : (∑ n₁ ∈ Finset.range (J + 3), localityKernel J n₁ * B n₁) ≤ S_all :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_n1 fun n _ _ =>
      mul_nonneg (localityKernel_pos J n).le (hB_nn n)
  have hsum_n2_B : (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J n₂ * B n₂) ≤ S_all :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_n2 fun n _ _ =>
      mul_nonneg (localityKernel_pos J n).le (hB_nn n)
  have hsum_n2_succ_B :
      (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J (n₂ + 1) * B (n₂ + 1)) ≤ S_all := by
    have hinj : Set.InjOn (fun n : ℕ => n + 1) (Finset.Ico J (M + 1) : Set ℕ) :=
      fun _ _ _ _ h => Nat.succ.inj h
    have himg_sub : (Finset.Ico J (M + 1)).image (fun n => n + 1) ⊆ Finset.range (M + 2) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      simp only [Finset.mem_Ico] at hn
      simp only [Finset.mem_range]
      omega
    calc
      ∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J (n₂ + 1) * B (n₂ + 1)
          = ∑ m ∈ (Finset.Ico J (M + 1)).image (fun n => n + 1), localityKernel J m * B m :=
            (Finset.sum_image (f := fun m => localityKernel J m * B m) hinj).symm
      _ ≤ S_all := Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun n _ _ =>
            mul_nonneg (localityKernel_pos J n).le (hB_nn n)
  have hK_n1 : (∑ n₁ ∈ Finset.range (J + 3), localityKernel J n₁) ≤ 5 :=
    sum_localityKernel_range_le J
  have hK_n2 : (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J n₂) ≤ 3 :=
    sum_localityKernel_Ico_le J (M + 1)
  have hS_nn : 0 ≤ S_all :=
    Finset.sum_nonneg fun n _ => mul_nonneg (localityKernel_pos J n).le (hB_nn n)
  have hdouble :
      (∑ n₁ ∈ Finset.range (J + 3), ∑ n₂ ∈ Finset.Ico J (M + 1),
        shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ *
          (shellAmp T u n₂ + shellAmp T u (n₂ + 1))) ≤ (208 / 3 : ℝ) * S_all := by
    have hinner : ∀ n₁ ∈ Finset.range (J + 3), ∀ n₂ ∈ Finset.Ico J (M + 1),
        shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ *
            (shellAmp T u n₂ + shellAmp T u (n₂ + 1)) ≤
          (8 / 3 : ℝ) *
            (2 * (localityKernel J n₁ * B n₁) * localityKernel J n₂ +
             2 * localityKernel J n₁ * (localityKernel J n₂ * B n₂) +
             localityKernel J n₁ * (localityKernel J n₂ * B n₂) +
             localityKernel J n₁ * (localityKernel J (n₂ + 1) * B (n₂ + 1))) := by
      intro n₁ hn₁ n₂ hn₂
      have hn1_le : n₁ ≤ J + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)
      have hn2_ge : J ≤ n₂ := (Finset.mem_Ico.mp hn₂).1
      have hb0 := hterm n₁ n₂ 0 hn1_le hn2_ge (by decide)
      have hb1 := hterm n₁ n₂ 1 hn1_le hn2_ge (by decide)
      rw [add_zero] at hb0
      linarith
    have hstep1 :
        (∑ n₁ ∈ Finset.range (J + 3), ∑ n₂ ∈ Finset.Ico J (M + 1),
          shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ *
            (shellAmp T u n₂ + shellAmp T u (n₂ + 1))) ≤
        (8 / 3 : ℝ) * (
          2 * (∑ n₁ ∈ Finset.range (J + 3), localityKernel J n₁ * B n₁) *
              (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J n₂) +
          3 * (∑ n₁ ∈ Finset.range (J + 3), localityKernel J n₁) *
              (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J n₂ * B n₂) +
          (∑ n₁ ∈ Finset.range (J + 3), localityKernel J n₁) *
              (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J (n₂ + 1) * B (n₂ + 1))) := by
      calc
        (∑ n₁ ∈ Finset.range (J + 3), ∑ n₂ ∈ Finset.Ico J (M + 1),
            shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ *
              (shellAmp T u n₂ + shellAmp T u (n₂ + 1)))
            ≤ ∑ n₁ ∈ Finset.range (J + 3), ∑ n₂ ∈ Finset.Ico J (M + 1),
                (8 / 3 : ℝ) *
                  (2 * (localityKernel J n₁ * B n₁) * localityKernel J n₂ +
                   2 * localityKernel J n₁ * (localityKernel J n₂ * B n₂) +
                   localityKernel J n₁ * (localityKernel J n₂ * B n₂) +
                   localityKernel J n₁ * (localityKernel J (n₂ + 1) * B (n₂ + 1))) :=
              Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => hinner n₁ hn₁ n₂ hn₂
        _ = _ := by
              simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
              congr 1
              have f1 : (∑ x ∈ Finset.range (J + 3), ∑ y ∈ Finset.Ico J (M + 1),
                  2 * (localityKernel J x * B x) * localityKernel J y) =
                  2 * (∑ x ∈ Finset.range (J + 3), localityKernel J x * B x) *
                    (∑ y ∈ Finset.Ico J (M + 1), localityKernel J y) := by
                trans (∑ x ∈ Finset.range (J + 3), 2 * (localityKernel J x * B x)) *
                    (∑ y ∈ Finset.Ico J (M + 1), localityKernel J y)
                · rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
                · rw [← Finset.mul_sum]
              have f2 : (∑ x ∈ Finset.range (J + 3), ∑ y ∈ Finset.Ico J (M + 1),
                  2 * localityKernel J x * (localityKernel J y * B y)) =
                  2 * (∑ x ∈ Finset.range (J + 3), localityKernel J x) *
                    (∑ y ∈ Finset.Ico J (M + 1), localityKernel J y * B y) := by
                trans (∑ x ∈ Finset.range (J + 3), 2 * localityKernel J x) *
                    (∑ y ∈ Finset.Ico J (M + 1), localityKernel J y * B y)
                · rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
                · rw [← Finset.mul_sum]
              have f3 : (∑ x ∈ Finset.range (J + 3), ∑ y ∈ Finset.Ico J (M + 1),
                  localityKernel J x * (localityKernel J y * B y)) =
                  (∑ x ∈ Finset.range (J + 3), localityKernel J x) *
                    (∑ y ∈ Finset.Ico J (M + 1), localityKernel J y * B y) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
              have f4 : (∑ x ∈ Finset.range (J + 3), ∑ y ∈ Finset.Ico J (M + 1),
                  localityKernel J x * (localityKernel J (y + 1) * B (y + 1))) =
                  (∑ x ∈ Finset.range (J + 3), localityKernel J x) *
                    (∑ y ∈ Finset.Ico J (M + 1), localityKernel J (y + 1) * B (y + 1)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
              rw [f1, f2, f3, f4]
              ring
    have p1 : (∑ n₁ ∈ Finset.range (J + 3), localityKernel J n₁ * B n₁) *
        (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J n₂) ≤ S_all * 3 :=
      mul_le_mul hsum_n1_B hK_n2
        (Finset.sum_nonneg fun n _ => (localityKernel_pos J n).le) hS_nn
    have p2 : (∑ n₁ ∈ Finset.range (J + 3), localityKernel J n₁) *
        (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J n₂ * B n₂) ≤ 5 * S_all :=
      mul_le_mul hK_n1 hsum_n2_B
        (Finset.sum_nonneg fun n _ => mul_nonneg (localityKernel_pos J n).le (hB_nn n))
        (by norm_num)
    have p3 : (∑ n₁ ∈ Finset.range (J + 3), localityKernel J n₁) *
        (∑ n₂ ∈ Finset.Ico J (M + 1), localityKernel J (n₂ + 1) * B (n₂ + 1)) ≤ 5 * S_all :=
      mul_le_mul hK_n1 hsum_n2_succ_B
        (Finset.sum_nonneg fun n _ => mul_nonneg (localityKernel_pos J _).le (hB_nn _))
        (by norm_num)
    linarith
  calc
    |energyFlux T K u| ≤ 6 * ((208 / 3 : ℝ) * S_all) :=
      htwo.trans (mul_le_mul_of_nonneg_left hdouble (by norm_num))
    _ = fluxLocalityConst * S_all := by unfold fluxLocalityConst; ring
    _ = fluxLocalityConst * ∑ n ∈ Finset.range (M + 2),
          localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n := by
          dsimp [S_all, B]
          congr 1
          exact Finset.sum_congr rfl fun n _ => by ring

/-- **Local-band corollary (`|Π_K(u)| ≤ C_R (∑_{shells near K} A_n³) K`):**
When the active shells of `u` lie within `R` dyadic octaves of `J = dyadicIndex K` (`A_n = 0` for
`n > J + R`), `|Π_K(u)| ≤ (416 · 2^R) (∑_{n = 0}^{J + R} A_n(u)³) K`. -/
theorem energyFlux_abs_le_window_mul_K {d : ℕ} (T : TruncD d) {K : ℝ} (hK : 1 ≤ K)
    {u : ModeField T} (huI : IsIncomp T u) (huR : IsReal T u)
    (R : ℕ) (hband : ∀ n : ℕ, dyadicIndex K + R < n → shellAmp T u n = 0) :
    |energyFlux T K u| ≤
      (fluxLocalityConst * (2 : ℝ) ^ R) *
        (∑ n ∈ Finset.range (dyadicIndex K + R + 1), (shellAmp T u n) ^ 3) * K := by
  set J := dyadicIndex K
  set M := activeShellCutoff T J
  obtain ⟨hKJ_lo, _⟩ := dyadicIndex_spec hK
  have hloc := energyFlux_abs_le_localized_shells T hK huI huR
  dsimp only at hloc
  have hker_le_one : ∀ n, localityKernel J n ≤ 1 := fun n => by
    unfold localityKernel
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
  have hsum_le :
      (∑ n ∈ Finset.range (M + 2),
        localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n) ≤
      (2 : ℝ) ^ R * K * ∑ n ∈ Finset.range (J + R + 1), (shellAmp T u n) ^ 3 := by
    have hsplit : (∑ n ∈ Finset.range (M + 2),
        localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n) ≤
        ∑ n ∈ Finset.range (J + R + 1),
          localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n := by
      by_cases hsub : M + 2 ≤ J + R + 1
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsub) fun n _ _ =>
          mul_nonneg (mul_nonneg (localityKernel_pos J n).le (pow_nonneg (shellAmp_nonneg T u n) 3))
            (shellWavenumber_pos n).le
      · push Not at hsub
        rw [← Finset.sum_range_add_sum_Ico _ hsub.le]
        have htail : (∑ n ∈ Finset.Ico (J + R + 1) (M + 2),
            localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hgt : J + R < n := by
            have := (Finset.mem_Ico.mp hn).1; omega
          rw [hband n hgt]; ring
        linarith
    calc
      (∑ n ∈ Finset.range (M + 2),
          localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n)
          ≤ ∑ n ∈ Finset.range (J + R + 1),
              localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n := hsplit
      _ ≤ ∑ n ∈ Finset.range (J + R + 1),
            (shellAmp T u n) ^ 3 * ((2 : ℝ) ^ R * K) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_le : n ≤ J + R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
            have hwn_le : shellWavenumber n ≤ (2 : ℝ) ^ R * K := by
              calc
                shellWavenumber n ≤ (2 : ℝ) ^ (J + R) := pow_le_pow_right₀ (by norm_num) hn_le
                _ = (2 : ℝ) ^ R * (2 : ℝ) ^ J := by rw [pow_add]; ring
                _ ≤ (2 : ℝ) ^ R * K := mul_le_mul_of_nonneg_left hKJ_lo (by positivity)
            have hk1 := hker_le_one n
            have ha3 := pow_nonneg (shellAmp_nonneg T u n) 3
            calc
              localityKernel J n * (shellAmp T u n) ^ 3 * shellWavenumber n
                  ≤ 1 * (shellAmp T u n) ^ 3 * ((2 : ℝ) ^ R * K) :=
                    mul_le_mul (mul_le_mul_of_nonneg_right hk1 ha3) hwn_le
                      (shellWavenumber_pos n).le (mul_nonneg zero_le_one ha3)
              _ = (shellAmp T u n) ^ 3 * ((2 : ℝ) ^ R * K) := by ring
      _ = (2 : ℝ) ^ R * K * ∑ n ∈ Finset.range (J + R + 1), (shellAmp T u n) ^ 3 := by
            rw [← Finset.sum_mul]; ring
  calc
    |energyFlux T K u| ≤ fluxLocalityConst *
        ((2 : ℝ) ^ R * K * ∑ n ∈ Finset.range (J + R + 1), (shellAmp T u n) ^ 3) :=
      hloc.trans (mul_le_mul_of_nonneg_left hsum_le (by unfold fluxLocalityConst; norm_num))
    _ = (fluxLocalityConst * (2 : ℝ) ^ R) *
          (∑ n ∈ Finset.range (J + R + 1), (shellAmp T u n) ^ 3) * K := by ring

/-- **Besov-type dyadic shell decay hypothesis on Fourier coefficients:**
Every dyadic shell `Δ_n` satisfies `A_n(u) ≤ M K_n^{-α}` (`K_n = 2ⁿ`). -/
def HasBesovShellDecay {d : ℕ} (T : TruncD d) (u : ModeField T) (M α : ℝ) : Prop :=
  ∀ n : ℕ, shellAmp T u n ≤ M * (shellWavenumber n) ^ (-α)

/-- Explicit exponent-dependent constant `C'(α)` in `|Π_K(u)| ≤ C'(α) M³ K^{1 - 3α}`
for `0 < α < 1`. -/
def besovFluxConst (α : ℝ) : ℝ :=
  12 * (2 : ℝ) ^ (3 - α) / (((2 : ℝ) ^ (1 - α) - 1) * (1 - (2 : ℝ) ^ (-2 * α)))

theorem besovFluxConst_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < besovFluxConst α := by
  unfold besovFluxConst
  have h1 : 1 < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-2 * α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hnum : 0 < 12 * (2 : ℝ) ^ (3 - α) := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  exact div_pos hnum (mul_pos (by linarith) (by linarith))

private lemma rpow_antitone_of_nonpos {a b z : ℝ} (ha : 0 < a) (hab : a ≤ b) (hz : z ≤ 0) :
    b ^ z ≤ a ^ z := by
  have hb : 0 < b := ha.trans_le hab
  have h1 : a ^ (-z) ≤ b ^ (-z) := Real.rpow_le_rpow ha.le hab (by linarith)
  have h2 : (b ^ (-z))⁻¹ ≤ (a ^ (-z))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos ha (-z)) h1
  simpa [Real.rpow_neg ha.le, Real.rpow_neg hb.le] using h2

/-- **Besov-type energy-flux scaling bound (`|Π_K(u)| ≤ C'(α) M³ K^{1 - 3α}`):**
Uniformly across every record-domain dimension `d`, every finite truncation `T`, every solenoidal
real field `u` satisfying `HasBesovShellDecay T u M α` (`0 < α < 1`, `M ≥ 0`), and every `K ≥ 1`,
`|Π_K(u)| ≤ besovFluxConst α * M ^ 3 * K ^ (1 - 3 * α)`. -/
theorem energyFlux_abs_le_besov {d : ℕ} (T : TruncD d) {u : ModeField T} {M α K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (huI : IsIncomp T u) (huR : IsReal T u)
    (hbesov : HasBesovShellDecay T u M α) :
    |energyFlux T K u| ≤ besovFluxConst α * M ^ 3 * K ^ (1 - 3 * α) := by
  set J := dyadicIndex K
  set N := activeShellCutoff T J
  obtain ⟨hKJ_lo, hKJ_hi⟩ := dyadicIndex_spec hK
  have hKpos : 0 < K := by linarith
  have htwo := energyFlux_abs_le_two_scale_shells T hK huI huR
  dsimp only at htwo
  set r₁ := (2 : ℝ) ^ (1 - α)
  set r₂ := (2 : ℝ) ^ (-2 * α)
  have hr₁_gt : 1 < r₁ := Real.one_lt_rpow (by norm_num) (by linarith)
  have hr₂_nn : 0 ≤ r₂ := Real.rpow_nonneg (by norm_num) _
  have hr₂_lt : r₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- Bound the low-shell sum `∑_{n₁ < J+3} 2^{n₁} A_{n₁}`.
  have hlow_sum :
      (∑ n₁ ∈ Finset.range (J + 3), shellWavenumber n₁ * shellAmp T u n₁) ≤
        ((2 : ℝ) ^ (3 * (1 - α)) / (r₁ - 1)) * M * K ^ (1 - α) := by
    have hpt : ∀ n₁ ∈ Finset.range (J + 3),
        shellWavenumber n₁ * shellAmp T u n₁ ≤ M * r₁ ^ n₁ := by
      intro n₁ _
      have hb := hbesov n₁
      have hpow : shellWavenumber n₁ * (shellWavenumber n₁) ^ (-α) = r₁ ^ n₁ := by
        dsimp [shellWavenumber, r₁]
        rw [← Real.rpow_natCast 2 n₁, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast _ n₁,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      calc
        shellWavenumber n₁ * shellAmp T u n₁
            ≤ shellWavenumber n₁ * (M * (shellWavenumber n₁) ^ (-α)) :=
              mul_le_mul_of_nonneg_left hb (shellWavenumber_pos n₁).le
        _ = M * (shellWavenumber n₁ * (shellWavenumber n₁) ^ (-α)) := by ring
        _ = M * r₁ ^ n₁ := by rw [hpow]
    have hgeom := geom_sum_le_of_gt_one hr₁_gt (J + 3)
    have hr1J : r₁ ^ J ≤ K ^ (1 - α) := by
      have : r₁ ^ J = ((2 : ℝ) ^ J) ^ (1 - α) := by
        dsimp [r₁]
        rw [← Real.rpow_natCast _ J, ← Real.rpow_natCast 2 J,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [this]
      exact Real.rpow_le_rpow (by positivity) hKJ_lo (by linarith)
    have hr1_3 : r₁ ^ (J + 3) = (2 : ℝ) ^ (3 * (1 - α)) * r₁ ^ J := by
      rw [pow_add, mul_comm]
      congr 1
      dsimp [r₁]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    calc
      ∑ n₁ ∈ Finset.range (J + 3), shellWavenumber n₁ * shellAmp T u n₁
          ≤ ∑ n₁ ∈ Finset.range (J + 3), M * r₁ ^ n₁ := Finset.sum_le_sum hpt
      _ = M * ∑ n₁ ∈ Finset.range (J + 3), r₁ ^ n₁ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * (r₁ ^ (J + 3) / (r₁ - 1)) := mul_le_mul_of_nonneg_left hgeom hM
      _ = ((2 : ℝ) ^ (3 * (1 - α)) / (r₁ - 1)) * M * r₁ ^ J := by rw [hr1_3]; ring
      _ ≤ ((2 : ℝ) ^ (3 * (1 - α)) / (r₁ - 1)) * M * K ^ (1 - α) :=
            mul_le_mul_of_nonneg_left hr1J
              (mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)) hM)
  -- Bound the high-shell sum `∑_{J ≤ n₂ ≤ N} A_{n₂} (A_{n₂} + A_{n₂ + 1})`.
  have hhigh_sum :
      (∑ n₂ ∈ Finset.Ico J (N + 1),
        shellAmp T u n₂ * (shellAmp T u n₂ + shellAmp T u (n₂ + 1))) ≤
        (2 * (2 : ℝ) ^ (2 * α) / (1 - r₂)) * M ^ 2 * K ^ (-2 * α) := by
    have hpt : ∀ n₂ ∈ Finset.Ico J (N + 1),
        shellAmp T u n₂ * (shellAmp T u n₂ + shellAmp T u (n₂ + 1)) ≤
          2 * M ^ 2 * r₂ ^ n₂ := by
      intro n₂ _
      have hb2 := hbesov n₂
      have hb3 := hbesov (n₂ + 1)
      have hdec : (shellWavenumber (n₂ + 1)) ^ (-α) ≤ (shellWavenumber n₂) ^ (-α) := by
        have hle : shellWavenumber n₂ ≤ shellWavenumber (n₂ + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ n₂)
        exact rpow_antitone_of_nonpos (shellWavenumber_pos n₂) hle (by linarith)
      have hb3' : shellAmp T u (n₂ + 1) ≤ M * (shellWavenumber n₂) ^ (-α) :=
        hb3.trans (mul_le_mul_of_nonneg_left hdec hM)
      have hsq : ((shellWavenumber n₂) ^ (-α)) ^ 2 = r₂ ^ n₂ := by
        dsimp [shellWavenumber, r₂]
        rw [← Real.rpow_natCast 2 n₂, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast _ n₂, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have ha_nn := shellAmp_nonneg T u n₂
      have ha_sum_nn : 0 ≤ shellAmp T u n₂ + shellAmp T u (n₂ + 1) :=
        add_nonneg (shellAmp_nonneg T u n₂) (shellAmp_nonneg T u (n₂ + 1))
      calc
        shellAmp T u n₂ * (shellAmp T u n₂ + shellAmp T u (n₂ + 1))
            ≤ (M * (shellWavenumber n₂) ^ (-α)) * (2 * (M * (shellWavenumber n₂) ^ (-α))) :=
              mul_le_mul hb2 (by linarith) ha_sum_nn
                (mul_nonneg hM (Real.rpow_nonneg (shellWavenumber_pos n₂).le _))
        _ = 2 * M ^ 2 * ((shellWavenumber n₂) ^ (-α)) ^ 2 := by ring
        _ = 2 * M ^ 2 * r₂ ^ n₂ := by rw [hsq]
    have hJM : J ≤ N + 1 := by
      have : J + 3 ≤ N := le_max_right _ _
      omega
    have hreindex : (∑ n₂ ∈ Finset.Ico J (N + 1), r₂ ^ n₂) =
        r₂ ^ J * ∑ k ∈ Finset.range (N + 1 - J), r₂ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n₂ _ => n₂ - J) ?_ ?_ ?_ ?_
      · intro n₂ hn₂
        simp only [Finset.mem_Ico] at hn₂
        simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_Ico] at ha hb; omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨J + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n₂ hn₂
        simp only [Finset.mem_Ico] at hn₂
        have : J + (n₂ - J) = n₂ := by omega
        rw [← pow_add, this]
    have hgeom := geom_sum_le_of_lt_one hr₂_nn hr₂_lt (N + 1 - J)
    have hr2J : r₂ ^ J ≤ (2 : ℝ) ^ (2 * α) * K ^ (-2 * α) := by
      have hK_half : K / 2 < (2 : ℝ) ^ J := by
        linarith [show (2 : ℝ) ^ (J + 1) = 2 * (2 : ℝ) ^ J by ring]
      have h1 : r₂ ^ J = ((2 : ℝ) ^ J) ^ (-2 * α) := by
        dsimp [r₂]
        rw [← Real.rpow_natCast _ J, ← Real.rpow_natCast 2 J,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have h2 : ((2 : ℝ) ^ J) ^ (-2 * α) ≤ (K / 2) ^ (-2 * α) :=
        rpow_antitone_of_nonpos (by linarith) hK_half.le (by linarith)
      have h3 : (K / 2) ^ (-2 * α) = (2 : ℝ) ^ (2 * α) * K ^ (-2 * α) := by
        rw [div_eq_mul_inv, Real.mul_rpow hKpos.le (by norm_num),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring_nf
      exact (h1.trans_le h2).trans_eq h3
    calc
      (∑ n₂ ∈ Finset.Ico J (N + 1),
          shellAmp T u n₂ * (shellAmp T u n₂ + shellAmp T u (n₂ + 1)))
          ≤ ∑ n₂ ∈ Finset.Ico J (N + 1), 2 * M ^ 2 * r₂ ^ n₂ := Finset.sum_le_sum hpt
      _ = 2 * M ^ 2 * (r₂ ^ J * ∑ k ∈ Finset.range (N + 1 - J), r₂ ^ k) := by
            rw [← Finset.mul_sum, hreindex]
      _ ≤ 2 * M ^ 2 * (r₂ ^ J * (1 / (1 - r₂))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr₂_nn J)) (by positivity)
      _ = (2 / (1 - r₂)) * M ^ 2 * r₂ ^ J := by ring
      _ ≤ (2 / (1 - r₂)) * M ^ 2 * ((2 : ℝ) ^ (2 * α) * K ^ (-2 * α)) :=
            mul_le_mul_of_nonneg_left hr2J
              (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (sq_nonneg M))
      _ = (2 * (2 : ℝ) ^ (2 * α) / (1 - r₂)) * M ^ 2 * K ^ (-2 * α) := by ring
  -- Factor the double sum and combine powers of `2` and `K`.
  have hfactor :
      (∑ n₁ ∈ Finset.range (J + 3), ∑ n₂ ∈ Finset.Ico J (N + 1),
        shellWavenumber n₁ * shellAmp T u n₁ * shellAmp T u n₂ *
          (shellAmp T u n₂ + shellAmp T u (n₂ + 1))) =
      (∑ n₁ ∈ Finset.range (J + 3), shellWavenumber n₁ * shellAmp T u n₁) *
      (∑ n₂ ∈ Finset.Ico J (N + 1),
        shellAmp T u n₂ * (shellAmp T u n₂ + shellAmp T u (n₂ + 1))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n₂ _ => by ring
  have hprod_le :
      (∑ n₁ ∈ Finset.range (J + 3), shellWavenumber n₁ * shellAmp T u n₁) *
      (∑ n₂ ∈ Finset.Ico J (N + 1),
        shellAmp T u n₂ * (shellAmp T u n₂ + shellAmp T u (n₂ + 1))) ≤
      (((2 : ℝ) ^ (3 * (1 - α)) / (r₁ - 1)) * M * K ^ (1 - α)) *
      (((2 * (2 : ℝ) ^ (2 * α) / (1 - r₂)) * M ^ 2 * K ^ (-2 * α))) :=
    mul_le_mul hlow_sum hhigh_sum
      (Finset.sum_nonneg fun n₂ _ => mul_nonneg (shellAmp_nonneg T u n₂)
        (add_nonneg (shellAmp_nonneg T u n₂) (shellAmp_nonneg T u (n₂ + 1))))
      (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)) hM)
        (Real.rpow_nonneg hKpos.le _))
  have h2_comb : (2 : ℝ) ^ (3 * (1 - α)) * (2 : ℝ) ^ (2 * α) = (2 : ℝ) ^ (3 - α) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hK_comb : K ^ (1 - α) * K ^ (-2 * α) = K ^ (1 - 3 * α) := by
    rw [← Real.rpow_add hKpos]
    congr 1; ring
  calc
    |energyFlux T K u|
        ≤ 6 * (((2 : ℝ) ^ (3 * (1 - α)) / (r₁ - 1)) * M * K ^ (1 - α) *
            ((2 * (2 : ℝ) ^ (2 * α) / (1 - r₂)) * M ^ 2 * K ^ (-2 * α))) := by
          rw [hfactor] at htwo
          exact htwo.trans (mul_le_mul_of_nonneg_left hprod_le (by norm_num))
    _ = (12 * ((2 : ℝ) ^ (3 * (1 - α)) * (2 : ℝ) ^ (2 * α)) / ((r₁ - 1) * (1 - r₂))) *
          M ^ 3 * (K ^ (1 - α) * K ^ (-2 * α)) := by
          have hr1_ne : r₁ - 1 ≠ 0 := sub_ne_zero.mpr hr₁_gt.ne'
          have hr2_ne : 1 - r₂ ≠ 0 := sub_ne_zero.mpr hr₂_lt.ne'
          field_simp [hr1_ne, hr2_ne]
          ring
    _ = besovFluxConst α * M ^ 3 * K ^ (1 - 3 * α) := by
          rw [h2_comb, hK_comb]; rfl

/-- When `α > 1/3`, the Besov flux bound `C' M³ K^{1 - 3α}` tends to `0` as `K → +∞`. -/
theorem besov_upper_bound_tendsto_zero {α : ℝ} (hα : 1 / 3 < α) (C' M : ℝ) :
    Tendsto (fun K : ℝ => C' * M ^ 3 * K ^ (1 - 3 * α)) atTop (𝓝 0) := by
  have hexp : 1 - 3 * α = -(3 * α - 1) := by ring
  have hpos : 0 < 3 * α - 1 := by linarith
  have hrpow : Tendsto (fun K : ℝ => K ^ (1 - 3 * α)) atTop (𝓝 0) := by
    rw [hexp]
    exact tendsto_rpow_neg_atTop hpos
  simpa using hrpow.const_mul (C' * M ^ 3)

/-- Monotonicity of `HasBesovShellDecay` in the exponent `α`: if `β ≤ α` and `M ≥ 0`, then
decay with exponent `α` implies decay with exponent `β`. -/
theorem HasBesovShellDecay.mono_exp {d : ℕ} {T : TruncD d} {u : ModeField T}
    {M α β : ℝ} (hM : 0 ≤ M) (hβα : β ≤ α) (h : HasBesovShellDecay T u M α) :
    HasBesovShellDecay T u M β := by
  intro n
  refine (h n).trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact Real.rpow_le_rpow_of_exponent_le (shellWavenumber_ge_one n) (by linarith)

/-- **Uniform vanishing-flux theorem across truncation families for all `α > 1/3`:**
For any indexed family of finite truncations `T a` and solenoidal real fields `u a` on a
`d`-dimensional torus record domain satisfying `HasBesovShellDecay (T a) (u a) M α` uniformly
with `α > 1/3` (`M ≥ 0` — with no upper cap on `α`), the energy flux `Π_K(u_a)` converges to `0`
as `K → +∞` uniformly across the entire family `a : ι`. -/
theorem uniform_energyFlux_tendsto_zero_of_besov {d : ℕ} {ι : Type*}
    (T : ι → TruncD d) (u : (a : ι) → ModeField (T a))
    {M α : ℝ} (hM : 0 ≤ M) (hα : 1 / 3 < α)
    (huI : ∀ a, IsIncomp (T a) (u a)) (huR : ∀ a, IsReal (T a) (u a))
    (hbesov : ∀ a, HasBesovShellDecay (T a) (u a) M α) :
    ∀ ε > 0, ∃ K₁ ≥ 1, ∀ K ≥ K₁, ∀ a : ι, |energyFlux (T a) K (u a)| < ε := by
  -- Clamp `α` to `β = min α (2/3) ∈ (1/3, 1)` so `energyFlux_abs_le_besov` applies for all `α > 1/3`.
  set β := min α (2 / 3)
  have hβ_gt : 1 / 3 < β := lt_min hα (by norm_num)
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := (min_le_right α (2 / 3)).trans_lt (by norm_num)
  have hβ_le : β ≤ α := min_le_left α (2 / 3)
  have htend := besov_upper_bound_tendsto_zero hβ_gt (besovFluxConst β) M
  intro ε hε
  have hev : ∀ᶠ K : ℝ in atTop, besovFluxConst β * M ^ 3 * K ^ (1 - 3 * β) < ε :=
    (tendsto_order.mp htend).2 ε hε
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₀, hK₀⟩
  refine ⟨max 1 K₀, le_max_left _ _, fun K hK a => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left 1 K₀).trans hK
  have hKK₀ : K₀ ≤ K := (le_max_right 1 K₀).trans hK
  have hb_a : HasBesovShellDecay (T a) (u a) M β := (hbesov a).mono_exp hM hβ_le
  exact (energyFlux_abs_le_besov (T a) hβ0 hβ1 hM hK1 (huI a) (huR a) hb_a).trans_lt (hK₀ K hKK₀)

/-- **No uniform flux anomaly above Onsager's threshold (`α > 1/3`):**
No family of solenoidal real fields `(T a, u a)` satisfying `HasBesovShellDecay` with `α > 1/3`
can sustain a positive energy-flux floor `ε₀ > 0` at arbitrarily high wavenumbers `K`. -/
theorem no_uniform_flux_anomaly_of_besov {d : ℕ} {ι : Type*}
    (T : ι → TruncD d) (u : (a : ι) → ModeField (T a))
    {M α : ℝ} (hM : 0 ≤ M) (hα : 1 / 3 < α)
    (huI : ∀ a, IsIncomp (T a) (u a)) (huR : ∀ a, IsReal (T a) (u a))
    (hbesov : ∀ a, HasBesovShellDecay (T a) (u a) M α) :
    ¬ ∃ ε₀ > 0, ∀ K₁ : ℝ, ∃ K ≥ K₁, ∃ a : ι, ε₀ ≤ |energyFlux (T a) K (u a)| := by
  rintro ⟨ε₀, hε₀, hfloor⟩
  obtain ⟨K₁, _, hsmall⟩ :=
    uniform_energyFlux_tendsto_zero_of_besov T u hM hα huI huR hbesov ε₀ hε₀
  obtain ⟨K, hKK₁, a, hge⟩ := hfloor K₁
  exact lt_irrefl _ (hge.trans_lt (hsmall K hKK₁ a))

/-- Non-vacuity witness on 3D `Unification.Triads.witnessTrunc`: there exists a non-zero
solenoidal real velocity field satisfying `HasBesovShellDecay` for every `α > 0`. -/
theorem exists_nontrivial_besov_field (α : ℝ) :
    ∃ (T : TruncD 3) (u : ModeField T) (M : ℝ),
      0 < M ∧ u ≠ 0 ∧ IsIncomp T u ∧ IsReal T u ∧ HasBesovShellDecay T u M α := by
  let k₀ : WaveVecD 3 := ![1, 0, 0]
  let nk₀ : WaveVecD 3 := -k₀
  let Kset : Finset (WaveVecD 3) := {k₀, nk₀}
  have hneg : ∀ {k : WaveVecD 3}, k ∈ Kset → -k ∈ Kset := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [Finset.mem_singleton.mp hk', neg_neg]
      exact Finset.mem_insert_self _ _
  let T : TruncD 3 := ⟨Kset, hneg⟩
  let u : ModeField T := fun _ => ![0, 1, 0]
  have hu_ne : u ≠ 0 := by
    intro h0
    have hk_mem : k₀ ∈ T.K := Finset.mem_insert_self _ _
    have := congrFun (congrFun h0 ⟨k₀, hk_mem⟩) 1
    norm_num [u] at this
  have huI : IsIncomp T u := by
    rintro ⟨k, hk⟩
    change kDot k ![0, 1, 0] = 0
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · simp [kDot, k₀, Fin.sum_univ_three]
    · rcases Finset.mem_singleton.mp hk' with rfl
      simp [kDot, nk₀, k₀, Fin.sum_univ_three]
  have huR : IsReal T u := by
    intro k; ext j; fin_cases j <;> simp [u, vecConj]
  -- Since `T` is finite, `A_n(u) = 0` for all `n > maxShell T`; pick `M` dominating active shells.
  let Bmax : ℝ := (Finset.range (maxShell T + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun n => shellAmp T u n * (shellWavenumber n) ^ α)
  let M : ℝ := max 1 Bmax
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left 1 Bmax)
  have hbesov : HasBesovShellDecay T u M α := by
    intro n
    by_cases hn : n ≤ maxShell T
    · have hmem : n ∈ Finset.range (maxShell T + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
      have hle : shellAmp T u n * (shellWavenumber n) ^ α ≤ M :=
        (Finset.le_sup' (fun m => shellAmp T u m * (shellWavenumber m) ^ α) hmem).trans
          (le_max_right 1 Bmax)
      have hpos : 0 < (shellWavenumber n) ^ α := Real.rpow_pos_of_pos (shellWavenumber_pos n) α
      calc
        shellAmp T u n = (shellAmp T u n * (shellWavenumber n) ^ α) *
            (shellWavenumber n) ^ (-α) := by
          rw [mul_assoc, ← Real.rpow_add (shellWavenumber_pos n), add_neg_cancel, Real.rpow_zero,
            mul_one]
        _ ≤ M * (shellWavenumber n) ^ (-α) :=
          mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (shellWavenumber_pos n).le _)
    · push Not at hn
      have hempty : shellModes T n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        have hsh : inDyadicShell n k.1 := (Finset.mem_filter.mp hk).2
        have hk0 : k.1 ≠ 0 := by
          intro h0
          unfold inDyadicShell at hsh
          rw [h0, waveNorm_zero] at hsh
          have : (0 : ℝ) < (2 : ℝ) ^ n / 2 := by positivity
          linarith [hsh.1]
        have heq : n = shellIndex k.1 := inDyadicShell_unique hsh (inDyadicShell_shellIndex hk0)
        have hle : shellIndex k.1 ≤ maxShell T := Finset.le_sup k.2
        omega
      have hamp0 : shellAmp T u n = 0 := by
        unfold shellAmp shellSum32
        rw [hempty, Finset.sum_empty, Real.zero_rpow (by norm_num)]
      rw [hamp0]
      exact mul_nonneg hM_pos.le (Real.rpow_nonneg (shellWavenumber_pos n).le _)
  exact ⟨T, u, M, hM_pos, hu_ne, huI, huR, hbesov⟩

/-! ## Section 6: Square-Summable Infinite Fourier Series on `𝕋ᵈ` (`ℓ²(ℤᵈ)`) -/

/-- Full Fourier velocity field `û : ℤᵈ → ℂᵈ` on the `d`-dimensional torus record domain `𝕋ᵈ`. -/
abbrev InfField (d : ℕ) := WaveVecD d → VecD d

/-- Pointwise Fourier incompressibility `k · û(k) = 0` for all `k ∈ ℤᵈ`. -/
def IsIncompInf {d : ℕ} (u : InfField d) : Prop :=
  ∀ k : WaveVecD d, kDot k (u k) = 0

/-- Pointwise Fourier reality `û(-k) = conj(û(k))` for all `k ∈ ℤᵈ`. -/
def IsRealInf {d : ℕ} (u : InfField d) : Prop :=
  ∀ k : WaveVecD d, u (-k) = vecConj (u k)

/-- Square-summability `∑_{k ∈ ℤᵈ} ‖û(k)‖₂² < ∞` (`L²(𝕋ᵈ)` finite kinetic energy by Parseval). -/
def IsSquareSummable {d : ℕ} (u : InfField d) : Prop :=
  Summable (fun k : WaveVecD d => modeNorm (u k) ^ 2)

/-- Finite grain `K₀` for a full Fourier field: `û(k) = 0` whenever `|k| > K₀`. -/
def HasFiniteGrainInf {d : ℕ} (u : InfField d) (K₀ : ℝ) : Prop :=
  ∀ k : WaveVecD d, K₀ < waveNorm k → u k = 0

/-- Symmetric integer lattice cube `[-N, N]ᵈ ⊆ ℤᵈ`. -/
def cubeFinset (d N : ℕ) : Finset (WaveVecD d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))

theorem mem_cubeFinset {d N : ℕ} {k : WaveVecD d} :
    k ∈ cubeFinset d N ↔ ∀ j : Fin d, -(N : ℤ) ≤ k j ∧ k j ≤ (N : ℤ) := by
  simp [cubeFinset, Fintype.mem_piFinset, Finset.mem_Icc]

theorem mem_cubeFinset_of_waveNorm_le {d N : ℕ} {k : WaveVecD d} (hk : waveNorm k ≤ (N : ℝ)) :
    k ∈ cubeFinset d N := by
  rw [mem_cubeFinset]
  intro j
  have hj : |(k j : ℝ)| ≤ (N : ℝ) := (abs_coord_le_waveNorm k j).trans hk
  obtain ⟨hlo, hhi⟩ := abs_le.mp hj
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Symmetric cubic Fourier truncation `[-N, N]ᵈ` as a `TruncD d`. -/
def cubeTrunc (d N : ℕ) : TruncD d where
  K := cubeFinset d N
  neg_mem := by
    intro k hk
    rw [mem_cubeFinset] at hk ⊢
    intro j
    obtain ⟨hlo, hhi⟩ := hk j
    simp only [Pi.neg_apply]
    omega

/-- Restriction of a full Fourier field `u : InfField d` to `cubeTrunc d N`. -/
def restrictCube {d : ℕ} (N : ℕ) (u : InfField d) : ModeField (cubeTrunc d N) :=
  fun k => u k.1

theorem restrictCube_isIncomp {d : ℕ} (N : ℕ) {u : InfField d} (hu : IsIncompInf u) :
    IsIncomp (cubeTrunc d N) (restrictCube N u) :=
  fun k => hu k.1

theorem restrictCube_isReal {d : ℕ} (N : ℕ) {u : InfField d} (hu : IsRealInf u) :
    IsReal (cubeTrunc d N) (restrictCube N u) :=
  fun k => hu k.1

/-- Explicit `Finset` of all lattice wavevectors in the `n`-th dyadic shell `Δ_n ⊆ ℤᵈ`. -/
def dyadicShellFinset (d n : ℕ) : Finset (WaveVecD d) :=
  (cubeFinset d (2 ^ n)).filter (fun k => inDyadicShell n k)

theorem mem_dyadicShellFinset {d n : ℕ} {k : WaveVecD d} :
    k ∈ dyadicShellFinset d n ↔ inDyadicShell n k := by
  unfold dyadicShellFinset
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨mem_cubeFinset_of_waveNorm_le ?_, h⟩
    simpa using h.2

/-- Fourier-`ℓ^{3/2}` dyadic shell amplitude `A_n(u)` of an infinite-mode field `u : InfField d`
(each shell `Δ_n` in `ℤᵈ` is finite, so `A_n(u)` is a finite sum). -/
def shellAmpInf {d : ℕ} (u : InfField d) (n : ℕ) : ℝ :=
  (∑ k ∈ dyadicShellFinset d n, (Real.sqrt (modeNorm (u k))) ^ 3) ^ ((2 : ℝ) / 3)

theorem shellAmpInf_nonneg {d : ℕ} (u : InfField d) (n : ℕ) :
    0 ≤ shellAmpInf u n :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _

theorem shellAmp_restrictCube_le {d : ℕ} (N : ℕ) (u : InfField d) (n : ℕ) :
    shellAmp (cubeTrunc d N) (restrictCube N u) n ≤ shellAmpInf u n := by
  unfold shellAmp shellSum32 shellAmpInf
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) ?_ (by norm_num)
  let emb : (cubeTrunc d N).K ↪ WaveVecD d := Function.Embedding.subtype _
  have hsub : (shellModes (cubeTrunc d N) n).map emb ⊆ dyadicShellFinset d n := by
    intro k hk
    rcases Finset.mem_map.mp hk with ⟨k', hk', rfl⟩
    exact mem_dyadicShellFinset.mpr (Finset.mem_filter.mp hk').2
  calc
    ∑ k ∈ shellModes (cubeTrunc d N) n, (Real.sqrt (modeNorm (restrictCube N u k))) ^ 3
        = ∑ k ∈ (shellModes (cubeTrunc d N) n).map emb, (Real.sqrt (modeNorm (u k))) ^ 3 :=
          (Finset.sum_map _ emb (fun k => (Real.sqrt (modeNorm (u k))) ^ 3)).symm
    _ ≤ ∑ k ∈ dyadicShellFinset d n, (Real.sqrt (modeNorm (u k))) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- Besov-type dyadic shell decay `A_n(u) ≤ M K_n^{-α}` for a full Fourier series `u : InfField d`. -/
def HasBesovShellDecayInf {d : ℕ} (u : InfField d) (M α : ℝ) : Prop :=
  ∀ n : ℕ, shellAmpInf u n ≤ M * (shellWavenumber n) ^ (-α)

theorem HasBesovShellDecayInf.restrictCube {d : ℕ} {u : InfField d} {M α : ℝ}
    (h : HasBesovShellDecayInf u M α) (N : ℕ) :
    HasBesovShellDecay (cubeTrunc d N) (restrictCube N u) M α :=
  fun n => (shellAmp_restrictCube_le N u n).trans (h n)

theorem HasBesovShellDecayInf.mono_exp {d : ℕ} {u : InfField d} {M α β : ℝ}
    (hM : 0 ≤ M) (hβα : β ≤ α) (h : HasBesovShellDecayInf u M α) :
    HasBesovShellDecayInf u M β := by
  intro n
  refine (h n).trans (mul_le_mul_of_nonneg_left ?_ hM)
  exact Real.rpow_le_rpow_of_exponent_le (shellWavenumber_ge_one n) (by linarith)

/-- Divergence-form triad summand `Re(-i (r · û(p)) (û(-p - r) · û(r)))` pairing low-pass mode `r`
with arbitrary mode `p ∈ ℤᵈ` (`q = -p - r`). -/
def modeFluxPair {d : ℕ} (u : InfField d) (r p : WaveVecD d) : ℝ :=
  (-Complex.I * kDot r (u p) * cDot (u (-p - r)) (u r)).re

/-- Absolute summability of `p ↦ modeFluxPair u r p` for every square-summable field `u ∈ ℓ²(ℤᵈ)`. -/
theorem summable_modeFluxPair {d : ℕ} {u : InfField d} (hu : IsSquareSummable u)
    (r : WaveVecD d) :
    Summable (modeFluxPair u r) := by
  let shiftEquiv : WaveVecD d ≃ WaveVecD d :=
    { toFun := fun p => -p - r
      invFun := fun q => -q - r
      left_inv := fun p => by ext j; simp
      right_inv := fun q => by ext j; simp }
  have hshift : Summable (fun p : WaveVecD d => modeNorm (u (-p - r)) ^ 2) :=
    (Equiv.summable_iff shiftEquiv).mpr hu
  have hmaj : Summable (fun p : WaveVecD d =>
      (waveNorm r * modeNorm (u r) / 2) *
        (modeNorm (u p) ^ 2 + modeNorm (u (-p - r)) ^ 2)) :=
    (hu.add hshift).mul_left _
  refine Summable.of_norm_bounded hmaj fun p => ?_
  rw [Real.norm_eq_abs]
  have h1 : |modeFluxPair u r p| ≤
      (waveNorm r * modeNorm (u p)) * (modeNorm (u (-p - r)) * modeNorm (u r)) := by
    unfold modeFluxPair
    calc
      |(-Complex.I * kDot r (u p) * cDot (u (-p - r)) (u r)).re|
          ≤ ‖-Complex.I * kDot r (u p) * cDot (u (-p - r)) (u r)‖ := Complex.abs_re_le_norm _
      _ = ‖kDot r (u p)‖ * ‖cDot (u (-p - r)) (u r)‖ := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      _ ≤ (waveNorm r * modeNorm (u p)) * (modeNorm (u (-p - r)) * modeNorm (u r)) :=
            mul_le_mul (norm_kDot_le r (u p)) (norm_cDot_le _ _) (norm_nonneg _)
              (mul_nonneg (waveNorm_nonneg r) (modeNorm_nonneg (u p)))
  have h2 : modeNorm (u p) * modeNorm (u (-p - r)) ≤
      (modeNorm (u p) ^ 2 + modeNorm (u (-p - r)) ^ 2) / 2 := by
    have := sq_nonneg (modeNorm (u p) - modeNorm (u (-p - r)))
    linarith
  have hc_nn : 0 ≤ waveNorm r * modeNorm (u r) :=
    mul_nonneg (waveNorm_nonneg r) (modeNorm_nonneg (u r))
  calc
    |modeFluxPair u r p|
        ≤ (waveNorm r * modeNorm (u r)) * (modeNorm (u p) * modeNorm (u (-p - r))) := by
          linarith
    _ ≤ (waveNorm r * modeNorm (u r)) *
          ((modeNorm (u p) ^ 2 + modeNorm (u (-p - r)) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h2 hc_nn
    _ = (waveNorm r * modeNorm (u r) / 2) *
          (modeNorm (u p) ^ 2 + modeNorm (u (-p - r)) ^ 2) := by ring

/-- **Infinite-mode energy flux `Π_K^∞(u)` across wavenumber `K`** for a velocity field
`u : ℤᵈ → ℂᵈ` on the `d`-dimensional torus record domain `𝕋ᵈ`.
Because `lowPassWeight K r = 0` for `|r| ≥ 2K`, the outer sum over `r` is finite while the inner
convolution sum over `p ∈ ℤᵈ` converges absolutely for every square-summable `u ∈ ℓ²(ℤᵈ)`. -/
def energyFluxInf {d : ℕ} (K : ℝ) (u : InfField d) : ℝ :=
  if K ≤ 0 then 0
  else
    ∑ r ∈ cubeFinset d (Nat.ceil (2 * K)),
      lowPassWeight K r * ∑' p : WaveVecD d, modeFluxPair u r p

/-- **Galerkin convergence of energy flux (`Π_K(u|_{[-N,N]ᵈ}) → Π_K^∞(u)` as `N → ∞`):**
For every divergence-free, real, square-summable Fourier field `u` on `𝕋ᵈ` and every `K > 0`,
the finite-truncation energy fluxes converge to `energyFluxInf K u` as `N → ∞`. -/
theorem energyFlux_restrictCube_tendsto {d : ℕ} {K : ℝ} (hK : 0 < K)
    {u : InfField d} (huI : IsIncompInf u) (huR : IsRealInf u) (huS : IsSquareSummable u) :
    Tendsto (fun N : ℕ => energyFlux (cubeTrunc d N) K (restrictCube N u))
      atTop (𝓝 (energyFluxInf K u)) := by
  set M₀ := Nat.ceil (2 * K)
  have hFluxEq : ∀ N : ℕ, M₀ ≤ N →
      energyFlux (cubeTrunc d N) K (restrictCube N u) =
        ∑ r ∈ cubeFinset d M₀,
          lowPassWeight K r *
            ∑ p ∈ (cubeFinset d N).filter (fun p => -p - r ∈ cubeFinset d N),
              modeFluxPair u r p := by
    intro N hNM
    let TN := cubeTrunc d N
    let uN := restrictCube N u
    have htri := triForm_eq_triad_sum_of_solenoidal_real_d TN uN uN
      (lowPass_isIncomp TN K (restrictCube_isIncomp N huI))
      (lowPass_isReal TN K (restrictCube_isReal N huR))
    have hexp : energyFlux TN K uN =
        ∑ t ∈ closedTriads TN,
          lowPassWeight K t.2.2.1 * modeFluxPair u t.2.2.1 t.1.1 := by
      unfold energyFlux
      rw [htri, Complex.re_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht).2
      have hq_eq : t.2.1.1 = -t.1.1 - t.2.2.1 := by
        have h' : t.1.1 + t.2.2.1 + t.2.1.1 = 0 := by rw [add_right_comm]; exact hpqr
        have := eq_neg_of_add_eq_zero_right h'
        abel_nf at this ⊢; exact this
      have hdot : kDot t.2.1.1 (u t.1.1) = -kDot t.2.2.1 (u t.1.1) := by
        simp [hq_eq, sub_eq_add_neg, kDot_add_left_d, kDot_neg_d, huI t.1.1]
      have hlow : cDot (uN t.2.1) (lowPass TN K uN t.2.2) =
          (lowPassWeight K t.2.2.1 : ℂ) * cDot (u t.2.1.1) (u t.2.2.1) := by
        unfold lowPass uN restrictCube cDot
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      change (Complex.I * kDot t.2.1.1 (u t.1.1) *
        cDot (uN t.2.1) (lowPass TN K uN t.2.2)).re = _
      rw [hlow, hdot, hq_eq]
      unfold modeFluxPair
      have hre : (Complex.I * -kDot t.2.2.1 (u t.1.1) *
          ((lowPassWeight K t.2.2.1 : ℂ) * cDot (u (-t.1.1 - t.2.2.1)) (u t.2.2.1))) =
          (lowPassWeight K t.2.2.1 : ℂ) *
            (-Complex.I * kDot t.2.2.1 (u t.1.1) * cDot (u (-t.1.1 - t.2.2.1)) (u t.2.2.1)) := by
        ring
      rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hexp]
    -- Reindex `closedTriads TN` as pairs `(r, p)` with `r ∈ cubeFinset d N`, `p ∈ filter ...`.
    let S_all := (cubeFinset d N).sigma
      (fun r => (cubeFinset d N).filter (fun p => -p - r ∈ cubeFinset d N))
    have hbij : (∑ t ∈ closedTriads TN, lowPassWeight K t.2.2.1 * modeFluxPair u t.2.2.1 t.1.1) =
        ∑ rp ∈ S_all, lowPassWeight K rp.1 * modeFluxPair u rp.1 rp.2 := by
      refine Finset.sum_bij (fun t _ => ⟨t.2.2.1, t.1.1⟩) ?_ ?_ ?_ ?_
      · intro t ht
        have hpqr : t.1.1 + t.2.1.1 + t.2.2.1 = 0 := (Finset.mem_filter.mp ht).2
        have hq_eq : -t.1.1 - t.2.2.1 = t.2.1.1 := by
          have h' : t.1.1 + t.2.2.1 + t.2.1.1 = 0 := by rw [add_right_comm]; exact hpqr
          have := eq_neg_of_add_eq_zero_right h'
          abel_nf at this ⊢; exact this.symm
        exact Finset.mem_sigma.mpr ⟨t.2.2.2, Finset.mem_filter.mpr ⟨t.1.2, hq_eq ▸ t.2.1.2⟩⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have hr12 : t₁.2.2.1 = t₂.2.2.1 := congrArg Sigma.fst heq
        have hp12 : t₁.1.1 = t₂.1.1 := by
          have h2 : (⟨t₁.2.2.1, t₁.1.1⟩ : (_ : WaveVecD d) × WaveVecD d).2 =
              (⟨t₂.2.2.1, t₂.1.1⟩ : (_ : WaveVecD d) × WaveVecD d).2 := congrArg Sigma.snd heq
          exact h2
        have hpqr1 : t₁.1.1 + t₁.2.1.1 + t₁.2.2.1 = 0 := (Finset.mem_filter.mp ht₁).2
        have hpqr2 : t₂.1.1 + t₂.2.1.1 + t₂.2.2.1 = 0 := (Finset.mem_filter.mp ht₂).2
        have hq12 : t₁.2.1.1 = t₂.2.1.1 := by
          have h1' : t₁.1.1 + t₁.2.2.1 + t₁.2.1.1 = 0 := by rw [add_right_comm]; exact hpqr1
          have h2' : t₂.1.1 + t₂.2.2.1 + t₂.2.1.1 = 0 := by rw [add_right_comm]; exact hpqr2
          rw [eq_neg_of_add_eq_zero_right h1', eq_neg_of_add_eq_zero_right h2', hp12, hr12]
        exact Prod.ext (Subtype.ext hp12) (Prod.ext (Subtype.ext hq12) (Subtype.ext hr12))
      · intro rp hrp
        obtain ⟨hr_mem, hp_filt⟩ := Finset.mem_sigma.mp hrp
        obtain ⟨hp_mem, hq_mem⟩ := Finset.mem_filter.mp hp_filt
        let t : TN.K × TN.K × TN.K :=
          (⟨rp.2, hp_mem⟩, ⟨-rp.2 - rp.1, hq_mem⟩, ⟨rp.1, hr_mem⟩)
        refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        dsimp [t]; abel
      · intro _ _; rfl
    rw [hbij, Finset.sum_sigma]
    have hpull_w : (∑ r ∈ cubeFinset d N,
        ∑ p ∈ (cubeFinset d N).filter (fun p => -p - r ∈ cubeFinset d N),
          lowPassWeight K (⟨r, p⟩ : (_ : WaveVecD d) × WaveVecD d).1 *
            modeFluxPair u (⟨r, p⟩ : (_ : WaveVecD d) × WaveVecD d).1
              (⟨r, p⟩ : (_ : WaveVecD d) × WaveVecD d).2) =
        ∑ r ∈ cubeFinset d N,
          lowPassWeight K r *
            ∑ p ∈ (cubeFinset d N).filter (fun p => -p - r ∈ cubeFinset d N),
              modeFluxPair u r p := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      exact (Finset.mul_sum _ _ _).symm
    rw [hpull_w]
    have hsub_cube : cubeFinset d M₀ ⊆ cubeFinset d N := by
      intro r hr
      rw [mem_cubeFinset] at hr ⊢
      intro j
      obtain ⟨hlo, hhi⟩ := hr j
      exact ⟨by omega, by omega⟩
    symm
    refine Finset.sum_subset hsub_cube fun r _ hr_not => ?_
    have hge : 2 * K ≤ waveNorm r := by
      by_contra hlt
      push Not at hlt
      exact hr_not (mem_cubeFinset_of_waveNorm_le (hlt.le.trans (Nat.le_ceil _)))
    rw [lowPassWeight_eq_zero_of_ge hK hge, zero_mul]
  -- Pass to `N → ∞` term by term on the finite outer sum `r ∈ cubeFinset d M₀`.
  have hinner_lim : ∀ r ∈ cubeFinset d M₀,
      Tendsto (fun N : ℕ =>
        lowPassWeight K r *
          ∑ p ∈ (cubeFinset d N).filter (fun p => -p - r ∈ cubeFinset d N),
            modeFluxPair u r p)
        atTop (𝓝 (lowPassWeight K r * ∑' p : WaveVecD d, modeFluxPair u r p)) := by
    intro r _
    have hexhaust : Tendsto
        (fun N : ℕ => (cubeFinset d N).filter (fun p => -p - r ∈ cubeFinset d N))
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro A
      let N₁ : ℕ := A.sup (fun p => Nat.ceil (waveNorm p) + Nat.ceil (waveNorm (-p - r)))
      refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN p hpA => ?_⟩
      have hle_sup : Nat.ceil (waveNorm p) + Nat.ceil (waveNorm (-p - r)) ≤ N :=
        (Finset.le_sup (f := fun q => Nat.ceil (waveNorm q) + Nat.ceil (waveNorm (-q - r))) hpA).trans hN
      have hpN : waveNorm p ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_right _ _ |>.trans hle_sup))
      have hqN : waveNorm (-p - r) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_add_left _ _ |>.trans hle_sup))
      exact Finset.mem_filter.mpr
        ⟨mem_cubeFinset_of_waveNorm_le hpN, mem_cubeFinset_of_waveNorm_le hqN⟩
    have htsum : Tendsto
        (fun N : ℕ => ∑ p ∈ (cubeFinset d N).filter (fun p => -p - r ∈ cubeFinset d N),
          modeFluxPair u r p)
        atTop (𝓝 (∑' p : WaveVecD d, modeFluxPair u r p)) :=
      (summable_modeFluxPair huS r).hasSum.comp hexhaust
    exact htsum.const_mul (lowPassWeight K r)
  have hsum_lim : Tendsto
      (fun N : ℕ => ∑ r ∈ cubeFinset d M₀,
        lowPassWeight K r *
          ∑ p ∈ (cubeFinset d N).filter (fun p => -p - r ∈ cubeFinset d N),
            modeFluxPair u r p)
      atTop (𝓝 (energyFluxInf K u)) := by
    unfold energyFluxInf
    have hnot : ¬ K ≤ 0 := not_le.mpr hK
    simp only [hnot, ↓reduceIte]
    exact tendsto_finsetSum _ hinner_lim
  exact hsum_lim.congr' (Filter.eventually_atTop.mpr ⟨M₀, fun N hN => (hFluxEq N hN).symm⟩)

/-- **Infinite-mode Besov flux bound (`|Π_K^∞(u)| ≤ C'(α) M³ K^{1 - 3α}`):**
For any divergence-free, real, square-summable Fourier field `u : ℤᵈ → ℂᵈ` satisfying
`HasBesovShellDecayInf u M α` with `0 < α < 1`, `M ≥ 0`, and `K ≥ 1`,
`|energyFluxInf K u| ≤ besovFluxConst α * M ^ 3 * K ^ (1 - 3 * α)`. -/
theorem energyFluxInf_abs_le_besov {d : ℕ} {u : InfField d} {M α K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (huI : IsIncompInf u) (huR : IsRealInf u) (huS : IsSquareSummable u)
    (hbesov : HasBesovShellDecayInf u M α) :
    |energyFluxInf K u| ≤ besovFluxConst α * M ^ 3 * K ^ (1 - 3 * α) := by
  have hlim : Tendsto (fun N : ℕ => |energyFlux (cubeTrunc d N) K (restrictCube N u)|)
      atTop (𝓝 |energyFluxInf K u|) :=
    (energyFlux_restrictCube_tendsto (by linarith : 0 < K) huI huR huS).abs
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
  exact energyFlux_abs_le_besov (cubeTrunc d N) hα0 hα1 hM hK
    (restrictCube_isIncomp N huI) (restrictCube_isReal N huR) (hbesov.restrictCube N)

/-- **Energy-conserving half of Onsager's conjecture in Fourier / shell flux form (`α > 1/3`):**
Every divergence-free, real, square-summable Fourier velocity field `u : ℤᵈ → ℂᵈ` on a
`d`-dimensional torus record domain satisfying `HasBesovShellDecayInf u M α` with `α > 1/3`
(`M ≥ 0`) has vanishing limiting energy flux `lim_{K → +∞} Π_K^∞(u) = 0`. -/
theorem energyFluxInf_tendsto_zero_of_besov {d : ℕ} {u : InfField d} {M α : ℝ}
    (hM : 0 ≤ M) (hα : 1 / 3 < α)
    (huI : IsIncompInf u) (huR : IsRealInf u) (huS : IsSquareSummable u)
    (hbesov : HasBesovShellDecayInf u M α) :
    Tendsto (fun K : ℝ => energyFluxInf K u) atTop (𝓝 0) := by
  set β := min α (2 / 3)
  have hβ_gt : 1 / 3 < β := lt_min hα (by norm_num)
  have hβ0 : 0 < β := by linarith
  have hβ1 : β < 1 := (min_le_right α (2 / 3)).trans_lt (by norm_num)
  have hbesov_β : HasBesovShellDecayInf u M β := hbesov.mono_exp hM (min_le_left _ _)
  have hupper := besov_upper_bound_tendsto_zero hβ_gt (besovFluxConst β) M
  have habs : Tendsto (fun K : ℝ => |energyFluxInf K u|) atTop (𝓝 0) :=
    squeeze_zero' (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, fun K hK =>
        energyFluxInf_abs_le_besov hβ0 hβ1 hM hK huI huR huS hbesov_β⟩)
      hupper
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- **Corollary — No dissipative flux anomaly for square-summable fields with `α > 1/3`:**
Such a field cannot sustain a positive anomalous energy-flux floor `ε₀ > 0` across arbitrarily
large wavenumbers `K`. -/
theorem no_flux_anomaly_inf_of_besov {d : ℕ} {u : InfField d} {M α : ℝ}
    (hM : 0 ≤ M) (hα : 1 / 3 < α)
    (huI : IsIncompInf u) (huR : IsRealInf u) (huS : IsSquareSummable u)
    (hbesov : HasBesovShellDecayInf u M α) :
    ¬ ∃ ε₀ > 0, ∀ K₁ : ℝ, ∃ K ≥ K₁, ε₀ ≤ |energyFluxInf K u| := by
  rintro ⟨ε₀, hε₀, hfloor⟩
  have htend := (energyFluxInf_tendsto_zero_of_besov hM hα huI huR huS hbesov).abs
  rw [abs_zero] at htend
  have hev : ∀ᶠ K : ℝ in atTop, |energyFluxInf K u| < ε₀ := (tendsto_order.mp htend).2 ε₀ hε₀
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨K₁, hK₁⟩
  obtain ⟨K, hKK₁, hge⟩ := hfloor K₁
  exact lt_irrefl _ (hge.trans_lt (hK₁ K hKK₁))

/-- **Infinite-mode CCFS shell-localized cubic flux bound:**
For any divergence-free, real, square-summable Fourier field `u : ℤᵈ → ℂᵈ` and `K ≥ 1` such that
`n ↦ localityKernel (dyadicIndex K) n * shellAmpInf u n ^ 3 * shellWavenumber n` is summable,
`|energyFluxInf K u| ≤ fluxLocalityConst * ∑' n : ℕ, localityKernel (dyadicIndex K) n * shellAmpInf u n ^ 3 * shellWavenumber n`. -/
theorem energyFluxInf_abs_le_localized_shells {d : ℕ} {u : InfField d} {K : ℝ} (hK : 1 ≤ K)
    (huI : IsIncompInf u) (huR : IsRealInf u) (huS : IsSquareSummable u)
    (hsum : Summable (fun n : ℕ =>
      localityKernel (dyadicIndex K) n * (shellAmpInf u n) ^ 3 * shellWavenumber n)) :
    |energyFluxInf K u| ≤
      fluxLocalityConst * ∑' n : ℕ,
        localityKernel (dyadicIndex K) n * (shellAmpInf u n) ^ 3 * shellWavenumber n := by
  have hlim : Tendsto (fun N : ℕ => |energyFlux (cubeTrunc d N) K (restrictCube N u)|)
      atTop (𝓝 |energyFluxInf K u|) :=
    (energyFlux_restrictCube_tendsto (by linarith : 0 < K) huI huR huS).abs
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
  have hN := energyFlux_abs_le_localized_shells (cubeTrunc d N) hK
    (restrictCube_isIncomp N huI) (restrictCube_isReal N huR)
  dsimp only at hN
  refine hN.trans (mul_le_mul_of_nonneg_left ?_ (by unfold fluxLocalityConst; norm_num))
  have hmono : (∑ n ∈ Finset.range (activeShellCutoff (cubeTrunc d N) (dyadicIndex K) + 2),
      localityKernel (dyadicIndex K) n *
        (shellAmp (cubeTrunc d N) (restrictCube N u) n) ^ 3 * shellWavenumber n) ≤
      ∑ n ∈ Finset.range (activeShellCutoff (cubeTrunc d N) (dyadicIndex K) + 2),
        localityKernel (dyadicIndex K) n * (shellAmpInf u n) ^ 3 * shellWavenumber n := by
    refine Finset.sum_le_sum fun n _ => ?_
    have hcube : (shellAmp (cubeTrunc d N) (restrictCube N u) n) ^ 3 ≤ (shellAmpInf u n) ^ 3 :=
      pow_le_pow_left₀ (shellAmp_nonneg _ _ _) (shellAmp_restrictCube_le N u n) 3
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcube (localityKernel_pos _ _).le)
      (shellWavenumber_pos n).le
  exact hmono.trans (hsum.sum_le_tsum _ fun n _ =>
    mul_nonneg (mul_nonneg (localityKernel_pos _ _).le (pow_nonneg (shellAmpInf_nonneg u n) 3))
      (shellWavenumber_pos n).le)

/-- **Infinite-series finite-grain corollary (`K > 2 K₀`):**
If `u : ℤᵈ → ℂᵈ` is divergence-free, real, and has no modes beyond `K₀` (`K₀ ≥ 0`), then `u`
is automatically square-summable and satisfies `Π_K^∞(u) = 0` for all `K > 2 K₀`
(and in fact all `K ≥ K₀` with `K > 0`). -/
theorem energyFluxInf_eq_zero_above_two_mul_grain {d : ℕ} {u : InfField d} {K₀ K : ℝ}
    (hK₀ : 0 ≤ K₀) (huI : IsIncompInf u) (huR : IsRealInf u)
    (hgrain : HasFiniteGrainInf u K₀) (hK : 2 * K₀ < K) :
    energyFluxInf K u = 0 := by
  have hKpos : 0 < K := by linarith
  have hKK₀ : K₀ ≤ K := by linarith
  have huS : IsSquareSummable u := by
    refine summable_of_ne_finset_zero (s := cubeFinset d (Nat.ceil K₀)) fun k hk => ?_
    have hgt : K₀ < waveNorm k := by
      by_contra hle
      push Not at hle
      exact hk (mem_cubeFinset_of_waveNorm_le (hle.trans (Nat.le_ceil _)))
    simp [hgrain k hgt]
  have hlim := energyFlux_restrictCube_tendsto hKpos huI huR huS
  have hzero : ∀ N : ℕ, energyFlux (cubeTrunc d N) K (restrictCube N u) = 0 := fun N =>
    energyFlux_eq_zero_above_grain (cubeTrunc d N)
      (restrictCube_isIncomp N huI) (restrictCube_isReal N huR)
      (fun k hk => hgrain k.1 hk) hKpos hKK₀
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N => (hzero N).symm)

end

end Unification.OnsagerFlux

#print axioms Unification.OnsagerFlux.waveNormSq_nonneg
#print axioms Unification.OnsagerFlux.waveNormSq_cast_eq
#print axioms Unification.OnsagerFlux.waveNorm_nonneg
#print axioms Unification.OnsagerFlux.waveNorm_zero
#print axioms Unification.OnsagerFlux.waveNorm_neg
#print axioms Unification.OnsagerFlux.sq_waveNorm
#print axioms Unification.OnsagerFlux.abs_coord_le_waveNorm
#print axioms Unification.OnsagerFlux.waveNorm_ge_one_of_ne_zero
#print axioms Unification.OnsagerFlux.waveNorm_add_le
#print axioms Unification.OnsagerFlux.abs_waveNorm_sub_le
#print axioms Unification.OnsagerFlux.abs_waveNorm_sub_le_of_triad
#print axioms Unification.OnsagerFlux.modeNorm_nonneg
#print axioms Unification.OnsagerFlux.modeNorm_zero
#print axioms Unification.OnsagerFlux.sq_modeNorm
#print axioms Unification.OnsagerFlux.modeNorm_vecConj
#print axioms Unification.OnsagerFlux.modeNorm_eq_zero_iff
#print axioms Unification.OnsagerFlux.norm_cDot_le
#print axioms Unification.OnsagerFlux.norm_kDot_le
#print axioms Unification.OnsagerFlux.lowPassWeight_nonneg
#print axioms Unification.OnsagerFlux.lowPassWeight_le_one
#print axioms Unification.OnsagerFlux.lowPassWeight_neg
#print axioms Unification.OnsagerFlux.lowPassWeight_eq_one_of_le
#print axioms Unification.OnsagerFlux.lowPassWeight_eq_zero_of_ge
#print axioms Unification.OnsagerFlux.abs_lowPassWeight_sub_le_one
#print axioms Unification.OnsagerFlux.abs_lowPassWeight_sub_le
#print axioms Unification.OnsagerFlux.lowPass_add_highPass
#print axioms Unification.OnsagerFlux.lowPass_isIncomp
#print axioms Unification.OnsagerFlux.lowPass_isReal
#print axioms Unification.OnsagerFlux.highPass_isIncomp
#print axioms Unification.OnsagerFlux.highPass_isReal
#print axioms Unification.OnsagerFlux.energyFlux3_eq_energyFlux
#print axioms Unification.OnsagerFlux.triForm_eq_triad_sum_of_solenoidal_real_d
#print axioms Unification.OnsagerFlux.triForm_skew_last_two_d
#print axioms Unification.OnsagerFlux.energy_conservation_d
#print axioms Unification.OnsagerFlux.energyFlux_eq_neg_highPass
#print axioms Unification.OnsagerFlux.energyFlux_eq_symm_triad_sum
#print axioms Unification.OnsagerFlux.triadFluxTerm_support_and_le
#print axioms Unification.OnsagerFlux.navierQuad_eq_zero_above_two_mul
#print axioms Unification.OnsagerFlux.energyFlux_eq_zero_above_grain
#print axioms Unification.OnsagerFlux.energyFlux_eq_zero_above_two_mul_grain
#print axioms Unification.OnsagerFlux.shellWavenumber_pos
#print axioms Unification.OnsagerFlux.shellWavenumber_ge_one
#print axioms Unification.OnsagerFlux.inDyadicShell_shellIndex
#print axioms Unification.OnsagerFlux.inDyadicShell_unique
#print axioms Unification.OnsagerFlux.exists_unique_dyadicShell
#print axioms Unification.OnsagerFlux.shellSum32_nonneg
#print axioms Unification.OnsagerFlux.shellAmp_nonneg
#print axioms Unification.OnsagerFlux.shellAmp_cube
#print axioms Unification.OnsagerFlux.shellAmp_eq_rpow_three_halves
#print axioms Unification.OnsagerFlux.young_triad_shell_bound
#print axioms Unification.OnsagerFlux.dyadicIndex_spec
#print axioms Unification.OnsagerFlux.shellIndex_le_activeShellCutoff
#print axioms Unification.OnsagerFlux.energyFlux_abs_le_two_scale_shells
#print axioms Unification.OnsagerFlux.localityKernel_pos
#print axioms Unification.OnsagerFlux.energyFlux_abs_le_localized_shells
#print axioms Unification.OnsagerFlux.energyFlux_abs_le_window_mul_K
#print axioms Unification.OnsagerFlux.besovFluxConst_pos
#print axioms Unification.OnsagerFlux.energyFlux_abs_le_besov
#print axioms Unification.OnsagerFlux.besov_upper_bound_tendsto_zero
#print axioms Unification.OnsagerFlux.HasBesovShellDecay.mono_exp
#print axioms Unification.OnsagerFlux.uniform_energyFlux_tendsto_zero_of_besov
#print axioms Unification.OnsagerFlux.no_uniform_flux_anomaly_of_besov
#print axioms Unification.OnsagerFlux.exists_nontrivial_besov_field
#print axioms Unification.OnsagerFlux.mem_cubeFinset
#print axioms Unification.OnsagerFlux.mem_cubeFinset_of_waveNorm_le
#print axioms Unification.OnsagerFlux.restrictCube_isIncomp
#print axioms Unification.OnsagerFlux.restrictCube_isReal
#print axioms Unification.OnsagerFlux.mem_dyadicShellFinset
#print axioms Unification.OnsagerFlux.shellAmpInf_nonneg
#print axioms Unification.OnsagerFlux.shellAmp_restrictCube_le
#print axioms Unification.OnsagerFlux.HasBesovShellDecayInf.restrictCube
#print axioms Unification.OnsagerFlux.HasBesovShellDecayInf.mono_exp
#print axioms Unification.OnsagerFlux.summable_modeFluxPair
#print axioms Unification.OnsagerFlux.energyFlux_restrictCube_tendsto
#print axioms Unification.OnsagerFlux.energyFluxInf_abs_le_localized_shells
#print axioms Unification.OnsagerFlux.energyFluxInf_abs_le_besov
#print axioms Unification.OnsagerFlux.energyFluxInf_tendsto_zero_of_besov
#print axioms Unification.OnsagerFlux.no_flux_anomaly_inf_of_besov
#print axioms Unification.OnsagerFlux.energyFluxInf_eq_zero_above_two_mul_grain
