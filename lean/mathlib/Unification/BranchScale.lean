import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Unification.EntanglementSharedStructure
import Unification.MeasurementAsErasure
import Unification.Metatime
import Unification.OmegaBridge
import Unification.TripodRecord

/-!
# Scale-dependent three-site pricing and its endpoint ratios

The scalar profile `hypEquilateralInsize L R` lies strictly between zero and both `L / 2`
and `2 * R * arsinh (1 / 2)` for positive `L, R`. Its normalization `hypFlatness x`,
where `x = L / R`, decreases strictly from the limiting value `1` at zero to `0` at infinity.

A `ScalePricingLaw` interpolates between the equilateral flat and tripod prices. Its
profile assumptions imply that the cost ratio is nondecreasing in `L / R`, with limits
`2` and `9/4`. The explicit profile `hypFlatness` gives strict increase. The modeled heat
costs in `ThreeWayRecord` have the same ratio at a common alphabet size `q ≥ 2`. At
`q = 1` both logarithmic heat terms vanish. The separate power bound compares alphabets
of sizes `n ≥ 2` and `q ≥ 2`.

For general positive arm lengths, a family with linearly scaled pairwise distances and an
assumed normalized-rate limit at `dStar` gives the corresponding tripod cost-ratio limit.
This constructs an abstract `WholeBranchingSpectralBridge`. The final theorem collects
separate results on cut-relative ranks, pinching, heat, clocks, and additive cut pricing.
-/

namespace Unification.BranchScale

open Finset Filter Set Topology
open Unification.OmegaBridge
open Unification.TripodRecord

noncomputable section

/-! ## Scalar insize and its normalized profile -/

section HyperbolicInsize

/-- Derivative of `Real.tanh`: `d/du tanh u = 1 / (cosh u)²`. -/
theorem hasDerivAt_tanh (u : ℝ) : HasDerivAt Real.tanh (1 / (Real.cosh u) ^ 2) u := by
  have hfn : Real.tanh = fun t => Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfn]
  have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
  convert h using 1
  have hsq := Real.cosh_sq_sub_sinh_sq u
  field_simp [(Real.cosh_pos u).ne']
  linarith

/-- `Real.tanh` is strictly increasing on `ℝ`. -/
theorem tanh_strictMono : StrictMono Real.tanh :=
  strictMono_of_deriv_pos fun u => by
    rw [(hasDerivAt_tanh u).deriv]
    positivity

/-- For `u > 0`, `0 < Real.tanh u`. -/
theorem tanh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  have h := tanh_strictMono hu
  rwa [Real.tanh_zero] at h

/-- For every `u : ℝ`, `Real.tanh u < 1`. -/
theorem tanh_lt_one (u : ℝ) : Real.tanh u < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos u)]
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  rw [Real.sinh_eq, Real.cosh_eq]
  linarith

/-- For `u > 0`, `1 < Real.cosh u`. -/
theorem one_lt_cosh_of_pos {u : ℝ} (hu : 0 < u) : 1 < Real.cosh u := by
  have hsq : (Real.cosh u) ^ 2 = 1 + (Real.sinh u) ^ 2 := Real.cosh_sq' u
  have hsinh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
  nlinarith

/-- `Real.cosh` is strictly increasing on `[0, ∞)`. -/
theorem cosh_strictMonoOn_Ici : StrictMonoOn Real.cosh (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact Real.continuous_cosh.continuousOn
  · intro u hu
    rw [interior_Ici] at hu
    rw [Real.deriv_cosh]
    exact Real.sinh_pos_iff.mpr hu

/-- `Real.tanh u → 1` as `u → ∞`. -/
theorem tendsto_tanh_atTop : Tendsto Real.tanh atTop (nhds 1) := by
  have hrew : ∀ u : ℝ, Real.tanh u = (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
    intro u
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hmul : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcancel : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hden1 : (Real.exp u + Real.exp (-u)) / 2 ≠ 0 := by positivity
    have hden2 : 1 + Real.exp (-2 * u) ≠ 0 := by positivity
    rw [div_eq_div_iff hden1 hden2, hmul]
    have hL : (Real.exp u - Real.exp (-u)) / 2 * (1 + Real.exp (-u) * Real.exp (-u)) =
        (Real.exp u - Real.exp (-u) + (Real.exp u * Real.exp (-u)) * Real.exp (-u) -
          Real.exp (-u) * Real.exp (-u) * Real.exp (-u)) / 2 := by ring
    have hR : (1 - Real.exp (-u) * Real.exp (-u)) * ((Real.exp u + Real.exp (-u)) / 2) =
        (Real.exp u + Real.exp (-u) - (Real.exp u * Real.exp (-u)) * Real.exp (-u) -
          Real.exp (-u) * Real.exp (-u) * Real.exp (-u)) / 2 := by ring
    rw [hL, hR, hcancel]
    ring
  have hfn : Real.tanh = fun u => (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := funext hrew
  rw [hfn]
  have hneg : Tendsto (fun u : ℝ => -2 * u) atTop atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
  have hexp0 : Tendsto (fun u : ℝ => Real.exp (-2 * u)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hnum : Tendsto (fun u : ℝ => 1 - Real.exp (-2 * u)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hexp0
  have hden : Tendsto (fun u : ℝ => 1 + Real.exp (-2 * u)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add hexp0
  have hq : Tendsto (fun u : ℝ => (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)))
      atTop (nhds ((1 - 0) / (1 + 0))) := hnum.div hden (by norm_num)
  simpa using hq

/-- Scalar insize profile at side length `L` and scale `R`. -/
def hypEquilateralInsize (L R : ℝ) : ℝ :=
  2 * R * Real.arsinh ((1 / 2) * Real.tanh (L / (2 * R)))

/-- Dimensionless half-scale insize function `f(u) = 2 * arsinh ((1 / 2) * tanh u)`. -/
def hypInsizeCore (u : ℝ) : ℝ :=
  2 * Real.arsinh ((1 / 2) * Real.tanh u)

/-- **Dimensionless hyperbolic flatness fraction** `φ(x) = insize(L, R) / (L / 2)` as a function
of `x = L / R > 0`: `φ(x) = hypInsizeCore (x / 2) / (x / 2) = 4 * arsinh ((1/2) * tanh (x/2)) / x`. -/
def hypFlatness (x : ℝ) : ℝ :=
  4 * Real.arsinh ((1 / 2) * Real.tanh (x / 2)) / x

/-- Exact relation `hypFlatness (L / R) = hypEquilateralInsize L R / (L / 2)` for `L, R > 0`. -/
theorem hypFlatness_eq_insize_div_half {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    hypFlatness (L / R) = hypEquilateralInsize L R / (L / 2) := by
  unfold hypFlatness hypEquilateralInsize
  have hdiv : L / R / 2 = L / (2 * R) := by field_simp [hR.ne']
  rw [hdiv]
  field_simp [hL.ne', hR.ne']
  ring

/-- Two expressions for the hyperbolic cosine of the scalar profile divided by `R > 0`. -/
theorem hypEquilateralInsize_cosh_eq {L R : ℝ} (hR : 0 < R) :
    Real.cosh (hypEquilateralInsize L R / R) =
      1 + (1 / 2) * (Real.tanh (L / (2 * R))) ^ 2 ∧
    Real.cosh (hypEquilateralInsize L R / R) =
      3 / 2 - 1 / (2 * (Real.cosh (L / (2 * R))) ^ 2) := by
  set u := L / (2 * R)
  set w := Real.arsinh ((1 / 2) * Real.tanh u)
  have harg : hypEquilateralInsize L R / R = 2 * w := by
    unfold hypEquilateralInsize
    change 2 * R * w / R = 2 * w
    field_simp [hR.ne']
  have hcosh2 : Real.cosh (2 * w) = 1 + 2 * (Real.sinh w) ^ 2 := by
    have hadd : Real.cosh (2 * w) = Real.cosh w * Real.cosh w + Real.sinh w * Real.sinh w := by
      rw [two_mul, Real.cosh_add]
    have hsq := Real.cosh_sq' w
    nlinarith
  have h1 : Real.cosh (hypEquilateralInsize L R / R) = 1 + (1 / 2) * (Real.tanh u) ^ 2 := by
    rw [harg, hcosh2, Real.sinh_arsinh]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, Real.tanh_eq_sinh_div_cosh]
  have hsq := Real.cosh_sq_sub_sinh_sq u
  field_simp [(Real.cosh_pos u).ne']
  linarith

/-- Logarithmic form of the limiting constant. -/
theorem two_mul_arsinh_half_eq_log :
    2 * Real.arsinh (1 / 2) = Real.log ((3 + Real.sqrt 5) / 2) := by
  rw [Real.arsinh]
  have hcast : (2 : ℝ) * Real.log ((1 : ℝ) / 2 + Real.sqrt (1 + ((1 : ℝ) / 2) ^ 2)) =
      ((2 : ℕ) : ℝ) * Real.log ((1 : ℝ) / 2 + Real.sqrt (1 + ((1 : ℝ) / 2) ^ 2)) := by norm_num
  rw [hcast, ← Real.log_pow]
  congr 1
  have h54 : (1 : ℝ) + ((1 : ℝ) / 2) ^ 2 = 5 / 4 := by norm_num
  rw [h54]
  have hsq54 : Real.sqrt ((5 : ℝ) / 4) = Real.sqrt 5 / 2 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  rw [hsq54]
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  nlinarith

/-- Derivative of `hypInsizeCore u = 2 * arsinh ((1 / 2) * tanh u)`. -/
def hypInsizeCoreDeriv (u : ℝ) : ℝ :=
  1 / ((Real.cosh u) ^ 2 * Real.sqrt (1 + ((1 / 2) * Real.tanh u) ^ 2))

theorem hasDerivAt_hypInsizeCore (u : ℝ) :
    HasDerivAt hypInsizeCore (hypInsizeCoreDeriv u) u := by
  let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.tanh t
  have hfn : hypInsizeCore = fun t => (2 : ℝ) * (Real.arsinh ∘ g) t := rfl
  have h1 : HasDerivAt g ((1 / 2 : ℝ) * (1 / (Real.cosh u) ^ 2)) u :=
    (hasDerivAt_tanh u).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (Real.arsinh ∘ g)
      ((Real.sqrt (1 + (g u) ^ 2))⁻¹ * ((1 / 2 : ℝ) * (1 / (Real.cosh u) ^ 2))) u :=
    (Real.hasDerivAt_arsinh (g u)).comp u h1
  have h3 : HasDerivAt (fun t => (2 : ℝ) * (Real.arsinh ∘ g) t)
      ((2 : ℝ) * ((Real.sqrt (1 + (g u) ^ 2))⁻¹ * ((1 / 2 : ℝ) * (1 / (Real.cosh u) ^ 2)))) u :=
    h2.const_mul (2 : ℝ)
  have heq :
      (2 : ℝ) * ((Real.sqrt (1 + (g u) ^ 2))⁻¹ * ((1 / 2 : ℝ) * (1 / (Real.cosh u) ^ 2))) =
        hypInsizeCoreDeriv u := by
    dsimp only [g]
    unfold hypInsizeCoreDeriv
    simp only [one_div, mul_inv]
    ring
  rw [hfn, ← heq]
  exact h3

@[simp]
theorem hypInsizeCore_zero : hypInsizeCore 0 = 0 := by
  simp [hypInsizeCore]

@[simp]
theorem hypInsizeCoreDeriv_zero : hypInsizeCoreDeriv 0 = 1 := by
  simp [hypInsizeCoreDeriv]

/-- `hypInsizeCoreDeriv` is strictly decreasing on `[0, ∞)`. -/
theorem hypInsizeCoreDeriv_strictAntiOn :
    StrictAntiOn hypInsizeCoreDeriv (Set.Ici 0) := by
  intro a ha b hb hab
  unfold hypInsizeCoreDeriv
  have hca_pos : 0 < Real.cosh a := Real.cosh_pos a
  have hcb_pos : 0 < Real.cosh b := Real.cosh_pos b
  have hcosh_lt : Real.cosh a < Real.cosh b := cosh_strictMonoOn_Ici ha hb hab
  have hcosh_sq_lt : (Real.cosh a) ^ 2 < (Real.cosh b) ^ 2 := by nlinarith
  have hta_nn : 0 ≤ Real.tanh a := by
    have := tanh_strictMono.monotone ha
    rwa [Real.tanh_zero] at this
  have htb_gt : Real.tanh a < Real.tanh b := tanh_strictMono hab
  have hsq_lt : 1 + ((1 / 2) * Real.tanh a) ^ 2 < 1 + ((1 / 2) * Real.tanh b) ^ 2 := by
    nlinarith
  have hsqrt_lt : Real.sqrt (1 + ((1 / 2) * Real.tanh a) ^ 2) <
      Real.sqrt (1 + ((1 / 2) * Real.tanh b) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hsq_lt
  have hden_a : 0 < (Real.cosh a) ^ 2 * Real.sqrt (1 + ((1 / 2) * Real.tanh a) ^ 2) := by
    positivity
  have hden_lt : (Real.cosh a) ^ 2 * Real.sqrt (1 + ((1 / 2) * Real.tanh a) ^ 2) <
      (Real.cosh b) ^ 2 * Real.sqrt (1 + ((1 / 2) * Real.tanh b) ^ 2) :=
    mul_lt_mul'' hcosh_sq_lt hsqrt_lt (by positivity) (by positivity)
  exact one_div_lt_one_div_of_lt hden_a hden_lt

/-- For every `u > 0`, strict concavity of `hypInsizeCore` yields:
`u * hypInsizeCoreDeriv u < hypInsizeCore u ∧ hypInsizeCore u < u`. -/
theorem hypInsizeCore_concavity_bounds {u : ℝ} (hu : 0 < u) :
    u * hypInsizeCoreDeriv u < hypInsizeCore u ∧ hypInsizeCore u < u := by
  have hcont : ContinuousOn hypInsizeCore (Set.Icc 0 u) :=
    fun t _ => (hasDerivAt_hypInsizeCore t).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt hypInsizeCore (hypInsizeCoreDeriv t) t :=
    fun t _ => hasDerivAt_hypInsizeCore t
  obtain ⟨c, ⟨hc0, hcu⟩, hslope⟩ := exists_hasDerivAt_eq_slope hypInsizeCore hypInsizeCoreDeriv
    hu hcont hderiv
  rw [hypInsizeCore_zero, sub_zero, sub_zero] at hslope
  have hlt1 : hypInsizeCoreDeriv u < hypInsizeCoreDeriv c :=
    hypInsizeCoreDeriv_strictAntiOn (le_of_lt hc0) (le_of_lt hu) hcu
  have hlt2 : hypInsizeCoreDeriv c < 1 := by
    rw [← hypInsizeCoreDeriv_zero]
    exact hypInsizeCoreDeriv_strictAntiOn (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (le_of_lt hc0) hc0
  rw [hslope] at hlt1 hlt2
  constructor
  · have := (lt_div_iff₀ hu).mp hlt1
    linarith
  · exact (div_lt_one hu).mp hlt2

/-- For positive `L, R`, the insize profile lies strictly between zero and each of
`L / 2` and `2 * R * arsinh (1 / 2)`. -/
theorem hypEquilateralInsize_bounds {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    0 < hypEquilateralInsize L R ∧
    hypEquilateralInsize L R < L / 2 ∧
    hypEquilateralInsize L R < 2 * R * Real.arsinh (1 / 2) := by
  set u := L / (2 * R)
  have hu : 0 < u := div_pos hL (by positivity)
  have ht_pos : 0 < Real.tanh u := tanh_pos_of_pos hu
  have ht_lt : Real.tanh u < 1 := tanh_lt_one u
  refine ⟨?_, ?_, ?_⟩
  · unfold hypEquilateralInsize
    have hars : 0 < Real.arsinh ((1 / 2) * Real.tanh u) :=
      Real.arsinh_pos_iff.mpr (by positivity)
    positivity
  · have hcore := (hypInsizeCore_concavity_bounds hu).2
    unfold hypInsizeCore at hcore
    unfold hypEquilateralInsize
    have hmul := mul_lt_mul_of_pos_left hcore hR
    have hRu : R * u = L / 2 := by unfold u; field_simp [hR.ne']
    linarith
  · unfold hypEquilateralInsize
    have hars_lt : Real.arsinh ((1 / 2) * Real.tanh u) < Real.arsinh (1 / 2) :=
      Real.arsinh_lt_arsinh.mpr (by linarith)
    nlinarith

/-- **Dimensionless hyperbolic flatness fraction lies strictly in `(0, 1)` for all `x > 0`.** -/
theorem hypFlatness_mem_Ioo {x : ℝ} (hx : 0 < x) :
    0 < hypFlatness x ∧ hypFlatness x < 1 := by
  have h1 := hypEquilateralInsize_bounds hx zero_lt_one
  have heq := hypFlatness_eq_insize_div_half hx zero_lt_one
  rw [div_one] at heq
  rw [heq]
  exact ⟨div_pos h1.1 (by linarith), (div_lt_one (by linarith)).mpr h1.2.1⟩

/-- The normalized insize profile is strictly decreasing on positive scales. -/
theorem hypFlatness_strictAntiOn : StrictAntiOn hypFlatness (Set.Ioi 0) := by
  have hg : StrictAntiOn (fun u : ℝ => hypInsizeCore u / u) (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · intro u hu
      exact (((hasDerivAt_hypInsizeCore u).continuousAt).div continuousAt_id
        (ne_of_gt hu)).continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hd : HasDerivAt (fun t => hypInsizeCore t / t)
          ((hypInsizeCoreDeriv u * u - hypInsizeCore u * 1) / u ^ 2) u :=
        (hasDerivAt_hypInsizeCore u).div (hasDerivAt_id u) hu.ne'
      rw [hd.deriv]
      have hconc := (hypInsizeCore_concavity_bounds hu).1
      exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hu)
  intro a ha b hb hab
  have hrew : ∀ x : ℝ, hypFlatness x = hypInsizeCore (x / 2) / (x / 2) := fun x => by
    unfold hypFlatness hypInsizeCore
    by_cases hx : x = 0
    · simp [hx]
    · field_simp [hx]; ring
  rw [hrew a, hrew b]
  exact hg (Set.mem_Ioi.mpr (half_pos (Set.mem_Ioi.mp ha)))
    (Set.mem_Ioi.mpr (half_pos (Set.mem_Ioi.mp hb))) (by linarith)

/-- The normalized insize profile tends to one as `x → 0+`. -/
theorem tendsto_hypFlatness_zero :
    Tendsto hypFlatness (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hslope : Tendsto (fun u : ℝ => hypInsizeCore u / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hd := hasDerivAt_hypInsizeCore 0
    rw [hypInsizeCoreDeriv_zero] at hd
    have hs := hasDerivAt_iff_tendsto_slope.mp hd
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) ({0}ᶜ) :=
      nhdsWithin_mono 0 fun x hx => ne_of_gt hx
    have hs' := hs.mono_left hsub
    refine hs'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [slope_def_field, hypInsizeCore_zero]
  have hhalf : Tendsto (fun x : ℝ => x / 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun x : ℝ => x / 2) 0 :=
        ((continuous_id : Continuous (fun x : ℝ => x)).div_const (2 : ℝ)).continuousAt
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Set.mem_Ioi.mpr (half_pos (Set.mem_Ioi.mp hx))
  have hcomp := hslope.comp hhalf
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  change hypInsizeCore (x / 2) / (x / 2) = hypFlatness x
  unfold hypInsizeCore hypFlatness
  field_simp [hx0]
  ring

/-- At fixed `R > 0`, the insize profile tends to `R * log ((3 + √5) / 2)` as `L → ∞`.
The normalized profile tends to zero as `x → ∞`. -/
theorem tendsto_hypEquilateralInsize_and_flatness_atTop :
    (∀ R : ℝ, 0 < R →
      Tendsto (fun L : ℝ => hypEquilateralInsize L R) atTop
        (nhds (R * Real.log ((3 + Real.sqrt 5) / 2)))) ∧
    Tendsto hypFlatness atTop (nhds 0) := by
  have hcore_top : Tendsto (fun u : ℝ => hypInsizeCore u) atTop (nhds (2 * Real.arsinh (1 / 2))) := by
    unfold hypInsizeCore
    have h1 : Tendsto (fun u : ℝ => (1 / 2 : ℝ) * Real.tanh u) atTop (nhds ((1 / 2 : ℝ) * 1)) :=
      tendsto_tanh_atTop.const_mul (1 / 2 : ℝ)
    rw [mul_one] at h1
    exact ((Real.continuous_arsinh.continuousAt.tendsto.comp h1).const_mul 2)
  constructor
  · intro R hR
    have hdiv : Tendsto (fun L : ℝ => L / (2 * R)) atTop atTop :=
      Filter.Tendsto.atTop_div_const (by positivity) tendsto_id
    have hcomp := (hcore_top.comp hdiv).const_mul R
    have hlim : R * (2 * Real.arsinh (1 / 2)) = R * Real.log ((3 + Real.sqrt 5) / 2) := by
      rw [two_mul_arsinh_half_eq_log]
    rw [hlim] at hcomp
    refine hcomp.congr fun L => ?_
    change R * hypInsizeCore (L / (2 * R)) = hypEquilateralInsize L R
    unfold hypInsizeCore hypEquilateralInsize
    ring
  · have hhalf : Tendsto (fun x : ℝ => x / 2) atTop atTop :=
      Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
    have hnum := hcore_top.comp hhalf
    have hinv : Tendsto (fun x : ℝ => (x / 2)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hhalf
    have hprod : Tendsto (fun x : ℝ => hypInsizeCore (x / 2) * (x / 2)⁻¹) atTop
        (nhds (2 * Real.arsinh (1 / 2) * 0)) := hnum.mul hinv
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    unfold hypInsizeCore hypFlatness
    field_simp [hx.ne']
    ring

end HyperbolicInsize

/-! ## Scale-dependent shared worth -/

section ScalePricing

/-- The flat endpoint assigns shared rate `3 * L / 2` to an equilateral pricing record
with mutual distance `L > 0`. -/
def equilateralFlatGeom (L : ℝ) (hL : 0 < L) : ThreeSiteGeometry where
  d₁₂ := L
  d₂₃ := L
  d₃₁ := L
  hd₁₂ := hL.le
  hd₂₃ := hL.le
  hd₃₁ := hL.le
  tri₁₂ := by linarith
  tri₂₃ := by linarith
  tri₃₁ := by linarith
  sharedRate := (3 : ℝ) / 2 * L
  hRatePos := by positivity

/-- **Proved Tripod Endpoint (`ratio = 9 / 4`):** equilateral three-site geometry at mutual
distance `L > 0` (arm lengths `L / 2, L / 2, L / 2`) built directly from
`TripodRecord.tripodGeometry`. -/
def equilateralTripodGeom (L : ℝ) (hL : 0 < L) : ThreeSiteGeometry :=
  tripodGeometry (L / 2) (L / 2) (L / 2) (half_pos hL) (half_pos hL) (half_pos hL)

/-- Exact evaluation of `OmegaBridge.dStar` on equal arms `(L/2, L/2, L/2)`: `(4 / 3) * L`. -/
theorem dStar_equilateral {L : ℝ} (hL : 0 < L) :
    OmegaBridge.dStar (L / 2) (L / 2) (L / 2) = (4 : ℝ) / 3 * L := by
  unfold OmegaBridge.dStar
  field_simp [hL.ne']
  ring

/-- At mutual distance `L > 0`, the flat endpoint has perimeter `3 * L` and satisfies
`IsEuclideanFlat`. Its shared rate `3 * L / 2` and cost ratio `2` agree with those of
the classical cut price with equal weights `L / 2`. -/
theorem equilateralFlat_endpoint {L : ℝ} (hL : 0 < L) :
    let g := equilateralFlatGeom L hL
    let c : ClassicalCutPrice := ⟨L / 2, L / 2, L / 2, by linarith, by linarith, by linarith, by linarith⟩
    g.perimeter = 3 * L ∧
    g.sharedRate = (3 : ℝ) / 2 * L ∧
    g.IsEuclideanFlat ∧
    g.costRatio = 2 ∧
    g.sharedRate = c.toGeometry.sharedRate ∧
    c.toGeometry.costRatio = 2 := by
  dsimp only
  have hper : (equilateralFlatGeom L hL).perimeter = 3 * L := by
    unfold equilateralFlatGeom ThreeSiteGeometry.perimeter; ring
  have hflat : (equilateralFlatGeom L hL).IsEuclideanFlat := by
    unfold ThreeSiteGeometry.IsEuclideanFlat
    rw [hper]
    change (3 : ℝ) / 2 * L = 3 * L / 2
    ring
  have hrat : (equilateralFlatGeom L hL).costRatio = 2 :=
    flat_cost_ratio_eq_two (equilateralFlatGeom L hL) (by rw [hper]; positivity) hflat
  let c : ClassicalCutPrice := ⟨L / 2, L / 2, L / 2, by linarith, by linarith, by linarith, by linarith⟩
  have hcut := classicalCutPrice_isEuclideanFlat c
  refine ⟨hper, rfl, hflat, hrat, ?_, hcut.2⟩
  change (3 : ℝ) / 2 * L = L / 2 + L / 2 + L / 2
  ring

/-- **Proved Tripod Endpoint Theorem (from `TripodRecord` and `OmegaBridge`):**
at mutual distance `L > 0`, `equilateralTripodGeom L hL` has pairwise wire distances `L`,
perimeter `3 * L`, shared-label rate `dStar (L/2, L/2, L/2) = (4 / 3) * L`, fails
`IsEuclideanFlat`, and attains the exact branching ratio `9 / 4`. -/
theorem equilateralTripod_endpoint {L : ℝ} (hL : 0 < L) :
    let g := equilateralTripodGeom L hL
    g.d₁₂ = L ∧ g.d₂₃ = L ∧ g.d₃₁ = L ∧
    g.perimeter = 3 * L ∧
    g.sharedRate = OmegaBridge.dStar (L / 2) (L / 2) (L / 2) ∧
    g.sharedRate = (4 : ℝ) / 3 * L ∧
    ¬ g.IsEuclideanFlat ∧
    g.costRatio = (9 : ℝ) / 4 := by
  dsimp only
  have hh : 0 < L / 2 := half_pos hL
  refine ⟨by unfold equilateralTripodGeom tripodGeometry; ring,
    by unfold equilateralTripodGeom tripodGeometry; ring,
    by unfold equilateralTripodGeom tripodGeometry; ring,
    by rw [equilateralTripodGeom, tripodGeometry_perimeter]; ring,
    by rw [equilateralTripodGeom, tripodGeometry_sharedRate],
    by rw [equilateralTripodGeom, tripodGeometry_sharedRate, dStar_equilateral hL],
    tripod_not_euclideanFlat hh hh hh,
    (tripod_cost_ratio_eq_nine_fourths_iff hh hh hh).mpr ⟨rfl, rfl⟩⟩

/-- For an equilateral geometry satisfying `dStar ≤ sharedRate ≤ perimeter / 2`, the
cost ratio lies in `[2, 9/4]`. The lower and upper endpoint equalities characterize flat
and tripod pricing, respectively. -/
theorem equilateral_ratio_bounds_of_rate_bounds (g : ThreeSiteGeometry) {L : ℝ} (hL : 0 < L)
    (hd₁₂ : g.d₁₂ = L) (hd₂₃ : g.d₂₃ = L) (hd₃₁ : g.d₃₁ = L)
    (hlo : OmegaBridge.dStar (L / 2) (L / 2) (L / 2) ≤ g.sharedRate)
    (hhi : g.sharedRate ≤ g.perimeter / 2) :
    (4 : ℝ) / 3 * L ≤ g.sharedRate ∧
    g.sharedRate ≤ (3 : ℝ) / 2 * L ∧
    2 ≤ g.costRatio ∧
    g.costRatio ≤ (9 : ℝ) / 4 ∧
    (g.costRatio = 2 ↔ g.IsEuclideanFlat) ∧
    (g.costRatio = (9 : ℝ) / 4 ↔ g.sharedRate = OmegaBridge.dStar (L / 2) (L / 2) (L / 2)) := by
  have hper : g.perimeter = 3 * L := by
    unfold ThreeSiteGeometry.perimeter; linarith
  have hdstar := dStar_equilateral hL
  have hlo' : (4 : ℝ) / 3 * L ≤ g.sharedRate := by linarith
  have hhi' : g.sharedRate ≤ (3 : ℝ) / 2 * L := by linarith
  have hrpos : 0 < g.sharedRate := g.hRatePos
  refine ⟨hlo', hhi', ?_, ?_, ?_, ?_⟩
  · unfold ThreeSiteGeometry.costRatio
    rw [le_div_iff₀ hrpos, hper]
    linarith
  · unfold ThreeSiteGeometry.costRatio
    rw [div_le_iff₀ hrpos, hper]
    linarith
  · unfold ThreeSiteGeometry.costRatio ThreeSiteGeometry.IsEuclideanFlat
    rw [div_eq_iff hrpos.ne']
    constructor <;> intro h <;> linarith
  · unfold ThreeSiteGeometry.costRatio
    rw [div_eq_iff hrpos.ne', hper, hdstar]
    constructor <;> intro h <;> linarith

@[deprecated equilateral_ratio_bounds_of_rate_bounds (since := "2026-12-11")]
alias equilateral_universal_sandwich := equilateral_ratio_bounds_of_rate_bounds

/-- An interpolation profile on positive scales, valued in `[0, 1]` and nonincreasing,
with limit one at zero from above and limit zero at infinity. -/
structure ScalePricingLaw where
  /-- Dimensionless flatness fraction `θ(L / R) ∈ [0, 1]` governing the interpolation between the
  tripod bound `D_*` (`θ = 0`) and the Euclidean flat rate `per / 2` (`θ = 1`). -/
  flatness : ℝ → ℝ
  /-- Flatness lies in `[0, 1]` for every positive scale ratio `x = L / R > 0`. -/
  flatness_mem : ∀ {x : ℝ}, 0 < x → flatness x ∈ Set.Icc (0 : ℝ) 1
  /-- Flatness is nonincreasing in the dimensionless scale `x = L / R > 0`. -/
  flatness_anti : AntitoneOn flatness (Set.Ioi 0)
  /-- Locally flat small-scale limit: `flatness (L / R) → 1` as `L / R → 0+`. -/
  flatness_small_scale : Tendsto flatness (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
  /-- Large-scale branching limit: `flatness (L / R) → 0` as `L / R → ∞`. -/
  flatness_large_scale : Tendsto flatness atTop (nhds 0)

namespace ScalePricingLaw

/-- The model's shared-label worth for three sites at mutual distance `L`, interpolating
between the equal-arm tripod rate and `3 * L / 2` with weight `law.flatness (L / R)`. -/
def sharedWorth (law : ScalePricingLaw) (L R : ℝ) : ℝ :=
  OmegaBridge.dStar (L / 2) (L / 2) (L / 2) +
    law.flatness (L / R) * ((3 : ℝ) / 2 * L - OmegaBridge.dStar (L / 2) (L / 2) (L / 2))

/-- For positive `L`, the shared worth factors into `L` times a coefficient depending on
`L / R`. -/
theorem sharedWorth_eq (law : ScalePricingLaw) {L R : ℝ} (hL : 0 < L) :
    law.sharedWorth L R = ((4 : ℝ) / 3 + (1 / 6) * law.flatness (L / R)) * L := by
  unfold sharedWorth
  rw [dStar_equilateral hL]
  ring

/-- Normalized shared-label worth per unit side length `D(L, R) / L`. -/
def unitWorth (law : ScalePricingLaw) (x : ℝ) : ℝ :=
  (4 : ℝ) / 3 + (1 / 6) * law.flatness x

theorem sharedWorth_div_L (law : ScalePricingLaw) {L R : ℝ} (hL : 0 < L) :
    law.sharedWorth L R / L = law.unitWorth (L / R) := by
  rw [law.sharedWorth_eq hL, unitWorth]
  field_simp [hL.ne']

/-- For positive `L, R`, the shared worth lies between the tripod and flat rates. -/
theorem sharedWorth_bounds (law : ScalePricingLaw) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    (equilateralTripodGeom L hL).sharedRate ≤ law.sharedWorth L R ∧
    law.sharedWorth L R ≤ (equilateralFlatGeom L hL).sharedRate ∧
    (4 : ℝ) / 3 * L ≤ law.sharedWorth L R ∧
    law.sharedWorth L R ≤ (3 : ℝ) / 2 * L := by
  have hx : 0 < L / R := div_pos hL hR
  obtain ⟨h0, h1⟩ := law.flatness_mem hx
  have htrip := (equilateralTripod_endpoint hL).2.2.2.2.2.1
  have hflat := (equilateralFlat_endpoint hL).2.1
  rw [law.sharedWorth_eq hL, htrip, hflat]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Strict positivity of `sharedWorth law L R` for `L, R > 0`. -/
theorem sharedWorth_pos (law : ScalePricingLaw) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    0 < law.sharedWorth L R := by
  have hlo := (law.sharedWorth_bounds hL hR).2.2.1
  linarith

/-- The pricing record at mutual distance `L > 0` with model scale `R > 0`. -/
def scaleGeom (law : ScalePricingLaw) (L R : ℝ) (hL : 0 < L) (hR : 0 < R) : ThreeSiteGeometry where
  d₁₂ := L
  d₂₃ := L
  d₃₁ := L
  hd₁₂ := hL.le
  hd₂₃ := hL.le
  hd₃₁ := hL.le
  tri₁₂ := by linarith
  tri₂₃ := by linarith
  tri₃₁ := by linarith
  sharedRate := law.sharedWorth L R
  hRatePos := law.sharedWorth_pos hL hR

/-- Dimensionless pairwise-to-shared cost ratio as a function of `x = L / R`:
`costRatioAt law x = 18 / (8 + flatness x)`. -/
def costRatioAt (law : ScalePricingLaw) (x : ℝ) : ℝ :=
  18 / (8 + law.flatness x)

/-- The surplus is `costRatioAt law x - 2`. For `x > 0`, it equals
`2 * (1 - law.flatness x) / (8 + law.flatness x)`. -/
def branchingSurplusAt (law : ScalePricingLaw) (x : ℝ) : ℝ :=
  law.costRatioAt x - 2

/-- Exact identity `(scaleGeom law L R hL hR).costRatio = costRatioAt law (L / R)`. -/
theorem scaleGeom_costRatio (law : ScalePricingLaw) {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    (law.scaleGeom L R hL hR).costRatio = law.costRatioAt (L / R) := by
  unfold ThreeSiteGeometry.costRatio ThreeSiteGeometry.perimeter costRatioAt
  dsimp only [scaleGeom]
  rw [law.sharedWorth_eq hL]
  have hx : 0 < L / R := div_pos hL hR
  have hden : 0 < 8 + law.flatness (L / R) := by linarith [(law.flatness_mem hx).1]
  have hden2 : 0 < (4 : ℝ) / 3 + 1 / 6 * law.flatness (L / R) := by linarith [(law.flatness_mem hx).1]
  rw [div_eq_div_iff (mul_ne_zero hden2.ne' hL.ne') hden.ne']
  ring

/-- For `x > 0`, the surplus equals `2 * (1 - law.flatness x) / (8 + law.flatness x)`. -/
theorem branchingSurplusAt_eq (law : ScalePricingLaw) {x : ℝ} (hx : 0 < x) :
    law.branchingSurplusAt x = 2 * (1 - law.flatness x) / (8 + law.flatness x) := by
  unfold branchingSurplusAt costRatioAt
  have hden : 8 + law.flatness x ≠ 0 := by linarith [(law.flatness_mem hx).1]
  field_simp [hden]
  ring

/-- At positive scale, the model ratio lies in `[2, 9/4]` and its surplus in `[0, 1/4]`. -/
theorem costRatioAt_bounds (law : ScalePricingLaw) {x : ℝ} (hx : 0 < x) :
    2 ≤ law.costRatioAt x ∧ law.costRatioAt x ≤ (9 : ℝ) / 4 ∧
    0 ≤ law.branchingSurplusAt x ∧ law.branchingSurplusAt x ≤ (1 : ℝ) / 4 := by
  obtain ⟨h0, h1⟩ := law.flatness_mem hx
  have hden : 0 < 8 + law.flatness x := by linarith
  have hlo : 2 ≤ law.costRatioAt x := by
    unfold costRatioAt
    rw [le_div_iff₀ hden]
    linarith
  have hhi : law.costRatioAt x ≤ (9 : ℝ) / 4 := by
    unfold costRatioAt
    rw [div_le_iff₀ hden]
    linarith
  refine ⟨hlo, hhi, by unfold branchingSurplusAt; linarith, by unfold branchingSurplusAt; linarith⟩

/-- **Monotonicity in dimensionless scale `x = L / R > 0`:**
1. `unitWorth` is antitone on `(0, ∞)`.
2. `costRatioAt` and `branchingSurplusAt` are monotone on `(0, ∞)`. -/
theorem monotonicity_in_dimensionless_scale (law : ScalePricingLaw) :
    AntitoneOn law.unitWorth (Set.Ioi 0) ∧
    MonotoneOn law.costRatioAt (Set.Ioi 0) ∧
    MonotoneOn law.branchingSurplusAt (Set.Ioi 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    unfold unitWorth
    have hf := law.flatness_anti ha hb hab
    linarith
  · intro a ha b hb hab
    unfold costRatioAt
    have hf := law.flatness_anti ha hb hab
    have hdb : 0 < 8 + law.flatness b := by linarith [(law.flatness_mem hb).1]
    exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 18) hdb (by linarith)
  · intro a ha b hb hab
    unfold branchingSurplusAt
    have hf := law.flatness_anti ha hb hab
    have hdb : 0 < 8 + law.flatness b := by linarith [(law.flatness_mem hb).1]
    have hc : law.costRatioAt a ≤ law.costRatioAt b := by
      unfold costRatioAt
      exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 18) hdb (by linarith)
    linarith

/-- For positive `L` and `R`, increasing `L` at fixed `R` weakly decreases normalized worth
and weakly increases the ratio. Increasing `R` at fixed `L` weakly increases shared worth
and weakly decreases the ratio. -/
theorem monotonicity_in_L_and_R (law : ScalePricingLaw) :
    (∀ {R L₁ L₂ : ℝ}, 0 < R → 0 < L₁ → L₁ ≤ L₂ →
      law.sharedWorth L₂ R / L₂ ≤ law.sharedWorth L₁ R / L₁ ∧
      law.costRatioAt (L₁ / R) ≤ law.costRatioAt (L₂ / R)) ∧
    (∀ {L R₁ R₂ : ℝ}, 0 < L → 0 < R₁ → R₁ ≤ R₂ →
      law.sharedWorth L R₁ ≤ law.sharedWorth L R₂ ∧
      law.costRatioAt (L / R₂) ≤ law.costRatioAt (L / R₁)) := by
  have hm := law.monotonicity_in_dimensionless_scale
  constructor
  · intro R L₁ L₂ hR hL₁ hle
    have hL₂ : 0 < L₂ := lt_of_lt_of_le hL₁ hle
    have hx₁ : 0 < L₁ / R := div_pos hL₁ hR
    have hx₂ : 0 < L₂ / R := div_pos hL₂ hR
    have hxle : L₁ / R ≤ L₂ / R := div_le_div_of_nonneg_right hle hR.le
    rw [law.sharedWorth_div_L hL₁, law.sharedWorth_div_L hL₂]
    exact ⟨hm.1 hx₁ hx₂ hxle, hm.2.1 hx₁ hx₂ hxle⟩
  · intro L R₁ R₂ hL hR₁ hle
    have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hle
    have hx₁ : 0 < L / R₁ := div_pos hL hR₁
    have hx₂ : 0 < L / R₂ := div_pos hL hR₂
    have hxle : L / R₂ ≤ L / R₁ := div_le_div_of_nonneg_left hL.le hR₁ hle
    have hfl : law.flatness (L / R₁) ≤ law.flatness (L / R₂) :=
      law.flatness_anti hx₂ hx₁ hxle
    rw [law.sharedWorth_eq hL, law.sharedWorth_eq hL]
    exact ⟨by nlinarith, hm.2.1 hx₂ hx₁ hxle⟩

/-- **Proved Small-Scale Endpoint Limit (`L / R → 0+`, flat record regime):**
- `unitWorth x → 3 / 2` (matching `equilateralFlatGeom`),
- `costRatioAt x → 2` (matching `TripodRecord.flat_cost_ratio_eq_two`),
- `branchingSurplusAt x → 0`. -/
theorem tendsto_small_scale_flat (law : ScalePricingLaw) :
    Tendsto law.unitWorth (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 : ℝ) / 2)) ∧
    Tendsto law.costRatioAt (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
    Tendsto law.branchingSurplusAt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hf := law.flatness_small_scale
  have hu : Tendsto law.unitWorth (nhdsWithin 0 (Set.Ioi 0)) (nhds ((3 : ℝ) / 2)) := by
    unfold unitWorth
    have h : Tendsto (fun x => (4 : ℝ) / 3 + (1 / 6) * law.flatness x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((4 : ℝ) / 3 + (1 / 6) * 1)) :=
      (tendsto_const_nhds (x := (4 : ℝ) / 3)).add (hf.const_mul ((1 : ℝ) / 6))
    rwa [show (4 : ℝ) / 3 + (1 / 6) * 1 = 3 / 2 by norm_num] at h
  have hc : Tendsto law.costRatioAt (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    unfold costRatioAt
    have hden : Tendsto (fun x => (8 : ℝ) + law.flatness x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 + 1)) :=
      (tendsto_const_nhds (x := (8 : ℝ))).add hf
    have hdiv : Tendsto (fun x => (18 : ℝ) / ((8 : ℝ) + law.flatness x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((18 : ℝ) / (8 + 1))) :=
      (tendsto_const_nhds (x := (18 : ℝ))).div hden (by norm_num : (8 : ℝ) + 1 ≠ 0)
    rwa [show (18 : ℝ) / (8 + 1) = 2 by norm_num] at hdiv
  have hs : Tendsto law.branchingSurplusAt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    unfold branchingSurplusAt
    simpa using hc.sub (tendsto_const_nhds (x := (2 : ℝ)))
  exact ⟨hu, hc, hs⟩

/-- **Proved Large-Scale Endpoint Limit (`L / R → ∞`, branching tripod regime):**
- `unitWorth x → 4 / 3` (matching `equilateralTripodGeom` / `OmegaBridge.dStar`),
- `costRatioAt x → 9 / 4` (matching `TripodRecord.tripod_cost_ratio_eq_nine_fourths_iff`),
- `branchingSurplusAt x → 1 / 4`. -/
theorem tendsto_large_scale_tripod (law : ScalePricingLaw) :
    Tendsto law.unitWorth atTop (nhds ((4 : ℝ) / 3)) ∧
    Tendsto law.costRatioAt atTop (nhds ((9 : ℝ) / 4)) ∧
    Tendsto law.branchingSurplusAt atTop (nhds ((1 : ℝ) / 4)) := by
  have hf := law.flatness_large_scale
  have hu : Tendsto law.unitWorth atTop (nhds ((4 : ℝ) / 3)) := by
    unfold unitWorth
    have h : Tendsto (fun x => (4 : ℝ) / 3 + (1 / 6) * law.flatness x)
        atTop (nhds ((4 : ℝ) / 3 + (1 / 6) * 0)) :=
      (tendsto_const_nhds (x := (4 : ℝ) / 3)).add (hf.const_mul ((1 : ℝ) / 6))
    simpa using h
  have hc : Tendsto law.costRatioAt atTop (nhds ((9 : ℝ) / 4)) := by
    unfold costRatioAt
    have hden : Tendsto (fun x => (8 : ℝ) + law.flatness x) atTop (nhds (8 + 0)) :=
      (tendsto_const_nhds (x := (8 : ℝ))).add hf
    have hdiv : Tendsto (fun x => (18 : ℝ) / ((8 : ℝ) + law.flatness x))
        atTop (nhds ((18 : ℝ) / (8 + 0))) :=
      (tendsto_const_nhds (x := (18 : ℝ))).div hden (by norm_num : (8 : ℝ) + 0 ≠ 0)
    rwa [show (18 : ℝ) / (8 + 0) = 9 / 4 by norm_num] at hdiv
  have hs : Tendsto law.branchingSurplusAt atTop (nhds ((1 : ℝ) / 4)) := by
    unfold branchingSurplusAt
    have h := hc.sub (tendsto_const_nhds (x := (2 : ℝ)))
    simpa [show (9 : ℝ) / 4 - 2 = 1 / 4 by norm_num] using h
  exact ⟨hu, hc, hs⟩

/-- At fixed `R > 0`, the ratio tends to `2` as `L → 0+` and to `9/4` as `L → ∞`.
At fixed `L > 0`, it tends to `2` as `R → ∞` and to `9/4` as `R → 0+`. -/
theorem endpoint_limits_in_L_and_R (law : ScalePricingLaw) :
    (∀ {R : ℝ}, 0 < R →
      Tendsto (fun L => law.costRatioAt (L / R)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
      Tendsto (fun L => law.costRatioAt (L / R)) atTop (nhds ((9 : ℝ) / 4))) ∧
    (∀ {L : ℝ}, 0 < L →
      Tendsto (fun R => law.costRatioAt (L / R)) atTop (nhds 2) ∧
      Tendsto (fun R => law.costRatioAt (L / R)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((9 : ℝ) / 4))) := by
  have hsm := law.tendsto_small_scale_flat.2.1
  have hlg := law.tendsto_large_scale_tripod.2.1
  constructor
  · intro R hR
    refine ⟨?_, ?_⟩
    · have hdiv : Tendsto (fun L : ℝ => L / R) (nhdsWithin 0 (Set.Ioi 0))
          (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun L : ℝ => L / R) 0 :=
            ((continuous_id : Continuous (fun L : ℝ => L)).div_const R).continuousAt
          have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using ht
        · filter_upwards [self_mem_nhdsWithin] with L hL
          exact div_pos hL hR
      exact hsm.comp hdiv
    · have hdiv : Tendsto (fun L : ℝ => L / R) atTop atTop :=
        Filter.Tendsto.atTop_div_const hR tendsto_id
      exact hlg.comp hdiv
  · intro L hL
    refine ⟨?_, ?_⟩
    · have hdiv : Tendsto (fun R : ℝ => L / R) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hmul := tendsto_inv_atTop_zero.const_mul L
          simpa [div_eq_mul_inv] using hmul
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          exact div_pos hL hR
      exact hsm.comp hdiv
    · have hdiv : Tendsto (fun R : ℝ => L / R) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hinv : Tendsto (fun R : ℝ => R⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
          tendsto_inv_nhdsGT_zero
        have hmul := Filter.Tendsto.const_mul_atTop hL hinv
        simpa [div_eq_mul_inv] using hmul
      exact hlg.comp hdiv

end ScalePricingLaw

/-- A pricing law with the normalized insize profile as its interpolation weight. -/
def hyperbolicInsizeLaw : ScalePricingLaw where
  flatness := hypFlatness
  flatness_mem := fun hx => ⟨(hypFlatness_mem_Ioo hx).1.le, (hypFlatness_mem_Ioo hx).2.le⟩
  flatness_anti := hypFlatness_strictAntiOn.antitoneOn
  flatness_small_scale := tendsto_hypFlatness_zero
  flatness_large_scale := tendsto_hypEquilateralInsize_and_flatness_atTop.2

/-- **Strict interior separation & strict monotonicity for `hyperbolicInsizeLaw`:**
for every finite `L, R > 0`, `2 < costRatio < 9/4` (`0 < branchingSurplus < 1/4`),
`costRatio` is strictly increasing in `L / R` (and in `L` at fixed `R`), and strictly decreasing
in `R` at fixed `L`. -/
theorem hyperbolicInsizeLaw_strict_properties :
    (∀ {x : ℝ}, 0 < x →
      2 < hyperbolicInsizeLaw.costRatioAt x ∧
      hyperbolicInsizeLaw.costRatioAt x < (9 : ℝ) / 4 ∧
      0 < hyperbolicInsizeLaw.branchingSurplusAt x ∧
      hyperbolicInsizeLaw.branchingSurplusAt x < (1 : ℝ) / 4) ∧
    StrictMonoOn hyperbolicInsizeLaw.costRatioAt (Set.Ioi 0) ∧
    (∀ {R : ℝ}, 0 < R → StrictMonoOn (fun L => hyperbolicInsizeLaw.costRatioAt (L / R)) (Set.Ioi 0)) ∧
    (∀ {L : ℝ}, 0 < L → StrictAntiOn (fun R => hyperbolicInsizeLaw.costRatioAt (L / R)) (Set.Ioi 0)) := by
  have hmono : StrictMonoOn hyperbolicInsizeLaw.costRatioAt (Set.Ioi 0) := by
    intro a ha b hb hab
    unfold ScalePricingLaw.costRatioAt hyperbolicInsizeLaw
    have hlt := hypFlatness_strictAntiOn ha hb hab
    have hdb : 0 < 8 + hypFlatness b := by linarith [(hypFlatness_mem_Ioo hb).1]
    exact div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 18) hdb (by linarith)
  refine ⟨?_, hmono, ?_, ?_⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hypFlatness_mem_Ioo hx
    have hden : 0 < 8 + hypFlatness x := by linarith
    have hlo : 2 < hyperbolicInsizeLaw.costRatioAt x := by
      unfold ScalePricingLaw.costRatioAt hyperbolicInsizeLaw
      rw [lt_div_iff₀ hden]
      linarith
    have hhi : hyperbolicInsizeLaw.costRatioAt x < (9 : ℝ) / 4 := by
      unfold ScalePricingLaw.costRatioAt hyperbolicInsizeLaw
      rw [div_lt_iff₀ hden]
      linarith
    exact ⟨hlo, hhi, by unfold ScalePricingLaw.branchingSurplusAt; linarith,
      by unfold ScalePricingLaw.branchingSurplusAt; linarith⟩
  · intro R hR L₁ hL₁ L₂ hL₂ hlt
    exact hmono (div_pos hL₁ hR) (div_pos hL₂ hR) (div_lt_div_of_pos_right hlt hR)
  · intro L hL R₁ hR₁ R₂ hR₂ hlt
    exact hmono (div_pos hL hR₂) (div_pos hL hR₁) (div_lt_div_of_pos_left hL hR₁ hlt)

end ScalePricing

/-! ## Endpoint neighborhoods and record heat costs -/

section RecordReading

/-- For every positive tolerance, sufficiently small positive `L / R` places the model
ratio within that tolerance of `2`, and sufficiently large `L / R` places it within that
tolerance of `9/4`. -/
theorem scale_ratio_endpoint_neighborhoods (law : ScalePricingLaw) {η : ℝ} (hη : 0 < η) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ {L R : ℝ}, 0 < L → 0 < R → L < ε * R →
      2 ≤ law.costRatioAt (L / R) ∧
      law.costRatioAt (L / R) < 2 + η ∧
      law.branchingSurplusAt (L / R) < η) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ {L R : ℝ}, 0 < L → 0 < R → M * R < L →
      (9 : ℝ) / 4 - η < law.costRatioAt (L / R) ∧
      law.costRatioAt (L / R) ≤ (9 : ℝ) / 4 ∧
      (1 : ℝ) / 4 - η < law.branchingSurplusAt (L / R) ∧
      law.branchingSurplusAt (L / R) ≤ (1 : ℝ) / 4) := by
  constructor
  · have hlim := law.tendsto_small_scale_flat.2.2
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨ε, hε, hball⟩ := hlim η hη
    refine ⟨ε, hε, fun {L R} hL hR hLR => ?_⟩
    have hx : 0 < L / R := div_pos hL hR
    have hxlt : L / R < ε := (div_lt_iff₀ hR).mpr hLR
    have hdist : dist (L / R) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx]
      exact hxlt
    have hs := hball hx hdist
    rw [Real.dist_eq, sub_zero] at hs
    have hb := law.costRatioAt_bounds hx
    have hslt : law.branchingSurplusAt (L / R) < η := (abs_lt.mp hs).2
    refine ⟨hb.1, ?_, hslt⟩
    unfold ScalePricingLaw.branchingSurplusAt at hslt
    linarith
  · have hlim := law.tendsto_large_scale_tripod.2.2
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨M₀, hM₀⟩ := hlim η hη
    let M := max M₀ 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M, hMpos, fun {L R} hL hR hLR => ?_⟩
    have hx : 0 < L / R := div_pos hL hR
    have hxgt : M₀ ≤ L / R := le_trans (le_max_left _ _) ((lt_div_iff₀ hR).mpr hLR).le
    have hs := hM₀ (L / R) hxgt
    rw [Real.dist_eq] at hs
    have hb := law.costRatioAt_bounds hx
    have hslo : (1 : ℝ) / 4 - η < law.branchingSurplusAt (L / R) := by
      have h1 := (abs_lt.mp hs).1
      linarith
    refine ⟨?_, hb.2.1, hslo, hb.2.2.2⟩
    unfold ScalePricingLaw.branchingSurplusAt at hslo
    linarith

@[deprecated scale_ratio_endpoint_neighborhoods (since := "2026-12-11")]
alias record_vs_whole_scale_regimes := scale_ratio_endpoint_neighborhoods

/-- At a common alphabet size `q ≥ 2`, the modeled triangle-to-shared heat-cost ratio is
`2 + surplus`. At `q = 1` the logarithmic heat terms vanish. For `n ≥ 2`, if the triangle
heat cost at `n` is at most the shared heat cost at `q ≥ 2`, then `n^(2 + surplus) ≤ q`.
The equal-weight cut price has ratio `2`, so the difference of ratios equals the surplus. -/
theorem scaleThreeWayRecord_cost_ratio_and_surplus (law : ScalePricingLaw)
    {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (bath : Landauer.ThermalBath) {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) :
    let r : ThreeWayRecord := ⟨q, hq, law.scaleGeom L R hL hR, bath⟩
    let c : ClassicalCutPrice :=
      ⟨L / 2, L / 2, L / 2, by linarith, by linarith, by linarith, by linarith⟩
    ThreeWayRecord.triangleHeatCost bath (law.scaleGeom L R hL hR) q / r.sharedHeatCost =
      2 + law.branchingSurplusAt (L / R) ∧
    (ThreeWayRecord.triangleHeatCost bath (law.scaleGeom L R hL hR) n ≤ r.sharedHeatCost →
      (n : ℝ) ^ (2 + law.branchingSurplusAt (L / R)) ≤ (q : ℝ)) ∧
    c.toGeometry.costRatio = 2 ∧
    law.costRatioAt (L / R) - c.toGeometry.costRatio = law.branchingSurplusAt (L / R) := by
  dsimp only
  set r : ThreeWayRecord := ⟨q, hq, law.scaleGeom L R hL hR, bath⟩
  set c : ClassicalCutPrice :=
    ⟨L / 2, L / 2, L / 2, by linarith, by linarith, by linarith, by linarith⟩
  have hcr : (law.scaleGeom L R hL hR).costRatio = 2 + law.branchingSurplusAt (L / R) := by
    rw [law.scaleGeom_costRatio hL hR]
    unfold ScalePricingLaw.branchingSurplusAt
    ring
  have hheat : ThreeWayRecord.triangleHeatCost bath (law.scaleGeom L R hL hR) q / r.sharedHeatCost =
      2 + law.branchingSurplusAt (L / R) := by
    have h1 := ThreeWayRecord.threeWayRecord_cost_ratio_heat r
    simpa [r, hcr] using h1
  have hmono : ThreeWayRecord.triangleHeatCost bath (law.scaleGeom L R hL hR) n ≤ r.sharedHeatCost →
      (n : ℝ) ^ (2 + law.branchingSurplusAt (L / R)) ≤ (q : ℝ) := by
    intro hM
    have h1 := (ThreeWayRecord.threeWayRecord_monotonicity_exponent r hn hM).2
    simpa [r, hcr] using h1
  have hcut := (classicalCutPrice_isEuclideanFlat c).2
  refine ⟨hheat, hmono, hcut, ?_⟩
  rw [hcut]
  rfl

end RecordReading

/-! ## Pricing families and their limiting bridge -/

section DischargeAndSpineAudit

/-- A family of three-site pricing records with linearly scaled pairwise distances and
finite-scale rate bounds. For each positive arm triple, the normalized shared rate is
assumed to converge to `dStar`. The family also carries an independent positive constant
`delta`. -/
structure LargeScaleBranchingDischarge where
  /-- An auxiliary real constant. -/
  delta : ℝ
  /-- The auxiliary constant is positive. -/
  hDeltaPos : 0 < delta
  /-- A three-site pricing record for positive arm lengths and positive scale factor. -/
  geomAtScale : (a₁ a₂ a₃ s : ℝ) → 0 < a₁ → 0 < a₂ → 0 < a₃ → 0 < s → ThreeSiteGeometry
  /-- Pairwise wire distances scale linearly as `s * (a_i + a_j)`. -/
  hd₁₂ : ∀ a₁ a₂ a₃ s h₁ h₂ h₃ hs, (geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).d₁₂ = s * (a₁ + a₂)
  hd₂₃ : ∀ a₁ a₂ a₃ s h₁ h₂ h₃ hs, (geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).d₂₃ = s * (a₂ + a₃)
  hd₃₁ : ∀ a₁ a₂ a₃ s h₁ h₂ h₃ hs, (geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).d₃₁ = s * (a₃ + a₁)
  /-- The assumed lower and upper bounds on the rate at each positive scale. -/
  hSandwich : ∀ a₁ a₂ a₃ s h₁ h₂ h₃ hs,
    s * OmegaBridge.dStar a₁ a₂ a₃ ≤ (geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).sharedRate ∧
    (geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).sharedRate ≤ s * (a₁ + a₂ + a₃)
  /-- For every positive arm triple, the normalized shared rate converges to `dStar`
  as the scale grows. -/
  hAsymptoticContact : ∀ a₁ a₂ a₃ (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃),
    Tendsto
      (fun s : ℝ =>
        if hs : 0 < s then (geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).sharedRate / s else 0)
      atTop (nhds (OmegaBridge.dStar a₁ a₂ a₃))
  /-- Provenance tag describing what supplies this discharge. -/
  citation : String

/-- Dividing any fixed real constant by the scale gives a limit of zero at infinity. -/
theorem tendsto_const_div_scale (c : ℝ) :
    Tendsto (fun s : ℝ => c / s) atTop (nhds 0) := by
  simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul c

/-- As `s → ∞`, `delta / s → 0`. The distance equations and the assumed normalized-rate
limit imply convergence of the cost ratio to the tripod cost ratio. -/
theorem LargeScaleBranchingDischarge.asymptotic_limits (d : LargeScaleBranchingDischarge)
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    Tendsto (fun s : ℝ => d.delta / s) atTop (nhds 0) ∧
    Tendsto
      (fun s : ℝ =>
        if hs : 0 < s then (d.geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).costRatio else 0)
      atTop (nhds ((tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).costRatio)) := by
  constructor
  · exact tendsto_const_div_scale d.delta
  · have hrate := d.hAsymptoticContact a₁ a₂ a₃ h₁ h₂ h₃
    have hdpos : 0 < OmegaBridge.dStar a₁ a₂ a₃ := OmegaBridge.dStar_pos h₁ h₂ h₃
    have hdiv : Tendsto
        (fun s : ℝ =>
          (2 * (a₁ + a₂ + a₃)) /
            (if hs : 0 < s then (d.geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).sharedRate / s else 0))
        atTop (nhds ((2 * (a₁ + a₂ + a₃)) / OmegaBridge.dStar a₁ a₂ a₃)) :=
      tendsto_const_nhds.div hrate hdpos.ne'
    have htarget :
        (2 * (a₁ + a₂ + a₃)) / OmegaBridge.dStar a₁ a₂ a₃ =
          (tripodGeometry a₁ a₂ a₃ h₁ h₂ h₃).costRatio := by
      unfold ThreeSiteGeometry.costRatio
      rw [tripodGeometry_perimeter, tripodGeometry_sharedRate]
    rw [htarget] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [dite_eq_left hs]
    unfold ThreeSiteGeometry.costRatio ThreeSiteGeometry.perimeter
    rw [d.hd₁₂ a₁ a₂ a₃ s h₁ h₂ h₃ hs, d.hd₂₃ a₁ a₂ a₃ s h₁ h₂ h₃ hs,
      d.hd₃₁ a₁ a₂ a₃ s h₁ h₂ h₃ hs]
    have hrpos := (d.geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).hRatePos
    field_simp [hs.ne', hrpos.ne']
    ring

/-- Construct a bridge with arm-sum distances and shared rate equal to the assumed
normalized-rate limit. -/
def LargeScaleBranchingDischarge.toWholeBranchingBridge
    (d : LargeScaleBranchingDischarge) : WholeBranchingSpectralBridge where
  wholeGeom := fun a₁ a₂ a₃ h₁ h₂ h₃ =>
    { d₁₂ := a₁ + a₂
      d₂₃ := a₂ + a₃
      d₃₁ := a₃ + a₁
      hd₁₂ := by linarith
      hd₂₃ := by linarith
      hd₃₁ := by linarith
      tri₁₂ := by linarith
      tri₂₃ := by linarith
      tri₃₁ := by linarith
      sharedRate := limUnder atTop (fun s : ℝ =>
        if hs : 0 < s then (d.geomAtScale a₁ a₂ a₃ s h₁ h₂ h₃ hs).sharedRate / s else 0)
      hRatePos := by
        rw [(d.hAsymptoticContact a₁ a₂ a₃ h₁ h₂ h₃).limUnder_eq]
        exact OmegaBridge.dStar_pos h₁ h₂ h₃ }
  hd₁₂ := fun _ _ _ _ _ _ => rfl
  hd₂₃ := fun _ _ _ _ _ _ => rfl
  hd₃₁ := fun _ _ _ _ _ _ => rfl
  hSharedRate := fun a₁ a₂ a₃ h₁ h₂ h₃ =>
    (d.hAsymptoticContact a₁ a₂ a₃ h₁ h₂ h₃).limUnder_eq
  citation := d.citation

/-- Apply `whole_vs_record_geometry_separation` to the constructed bridge. Its whole-side
ratio equals `9/4` exactly when the three arms are equal. -/
theorem discharge_wholeBranchingSpectralBridge (d : LargeScaleBranchingDischarge)
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    let bridge := d.toWholeBranchingBridge
    let c : ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
    let gRec := c.toGeometry
    let gWhole := bridge.wholeGeom a₁ a₂ a₃ h₁ h₂ h₃
    (gRec.d₁₂ = gWhole.d₁₂ ∧ gRec.d₂₃ = gWhole.d₂₃ ∧ gRec.d₃₁ = gWhole.d₃₁ ∧
      gRec.perimeter = gWhole.perimeter) ∧
    (gRec.IsEuclideanFlat ∧ gRec.costRatio = 2) ∧
    (¬ gWhole.IsEuclideanFlat ∧
      gWhole.sharedRate < gRec.sharedRate ∧
      2 < gWhole.costRatio ∧
      gWhole.costRatio ≤ (9 : ℝ) / 4 ∧
      (gWhole.costRatio = (9 : ℝ) / 4 ↔ a₁ = a₂ ∧ a₂ = a₃)) ∧
    (¬ Dequantization.ZeroSumFree ℂ ∧
      Dequantization.ZeroSumFree (Dequantization.BoltzmannSemiring gRec.sharedRate gRec.hRatePos)) :=
  whole_vs_record_geometry_separation d.toWholeBranchingBridge h₁ h₂ h₃

/-- Construct a pricing family using the profile argument `s * (a₁ + a₂ + a₃) / R`.
Its normalized rate converges to `dStar`. The auxiliary positive constant is
`R * log ((3 + √5) / 2)`. -/
def scalePricingLawDischarge (law : ScalePricingLaw) {R : ℝ} (hR : 0 < R) :
    LargeScaleBranchingDischarge where
  delta := R * Real.log ((3 + Real.sqrt 5) / 2)
  hDeltaPos := by
    have hlog : 0 < Real.log ((3 + Real.sqrt 5) / 2) := by
      rw [← two_mul_arsinh_half_eq_log]
      have : 0 < Real.arsinh (1 / 2) := Real.arsinh_pos_iff.mpr (by norm_num)
      linarith
    exact mul_pos hR hlog
  geomAtScale := fun a₁ a₂ a₃ s h₁ h₂ h₃ hs =>
    let x := s * (a₁ + a₂ + a₃) / R
    let θ := law.flatness x
    { d₁₂ := s * (a₁ + a₂)
      d₂₃ := s * (a₂ + a₃)
      d₃₁ := s * (a₃ + a₁)
      hd₁₂ := by positivity
      hd₂₃ := by positivity
      hd₃₁ := by positivity
      tri₁₂ := by nlinarith
      tri₂₃ := by nlinarith
      tri₃₁ := by nlinarith
      sharedRate :=
        s * (OmegaBridge.dStar a₁ a₂ a₃ + θ * ((a₁ + a₂ + a₃) - OmegaBridge.dStar a₁ a₂ a₃))
      hRatePos := by
        have hx : 0 < x := by positivity
        have hθ0 : 0 ≤ θ := (law.flatness_mem hx).1
        have hgap : 0 < (a₁ + a₂ + a₃) - OmegaBridge.dStar a₁ a₂ a₃ := by
          unfold OmegaBridge.dStar
          have hharm : 0 < a₁ * a₂ * a₃ / (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) := by positivity
          linarith
        have hdpos := OmegaBridge.dStar_pos h₁ h₂ h₃
        have hprod : 0 ≤ θ * ((a₁ + a₂ + a₃) - OmegaBridge.dStar a₁ a₂ a₃) :=
          mul_nonneg hθ0 hgap.le
        exact mul_pos hs (by linarith) }
  hd₁₂ := fun _ _ _ _ _ _ _ _ => rfl
  hd₂₃ := fun _ _ _ _ _ _ _ _ => rfl
  hd₃₁ := fun _ _ _ _ _ _ _ _ => rfl
  hSandwich := fun a₁ a₂ a₃ s h₁ h₂ h₃ hs => by
    dsimp only
    have hx : 0 < s * (a₁ + a₂ + a₃) / R := by positivity
    obtain ⟨h0, h1⟩ := law.flatness_mem hx
    have hgap : 0 ≤ (a₁ + a₂ + a₃) - OmegaBridge.dStar a₁ a₂ a₃ := by
      unfold OmegaBridge.dStar
      have hharm : 0 < a₁ * a₂ * a₃ / (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) := by positivity
      linarith
    have hlo_inner : OmegaBridge.dStar a₁ a₂ a₃ ≤
        OmegaBridge.dStar a₁ a₂ a₃ +
          law.flatness (s * (a₁ + a₂ + a₃) / R) *
            ((a₁ + a₂ + a₃) - OmegaBridge.dStar a₁ a₂ a₃) := by
      have := mul_nonneg h0 hgap
      linarith
    have hhi_inner :
        OmegaBridge.dStar a₁ a₂ a₃ +
          law.flatness (s * (a₁ + a₂ + a₃) / R) *
            ((a₁ + a₂ + a₃) - OmegaBridge.dStar a₁ a₂ a₃) ≤
          a₁ + a₂ + a₃ := by
      have := mul_le_of_le_one_left hgap h1
      linarith
    exact ⟨mul_le_mul_of_nonneg_left hlo_inner hs.le, mul_le_mul_of_nonneg_left hhi_inner hs.le⟩
  hAsymptoticContact := fun a₁ a₂ a₃ h₁ h₂ h₃ => by
    have hscale : Tendsto (fun s : ℝ => s * (a₁ + a₂ + a₃) / R) atTop atTop :=
      Filter.Tendsto.atTop_div_const hR
        (Filter.Tendsto.atTop_mul_const (by linarith : 0 < a₁ + a₂ + a₃) tendsto_id)
    have hθ0 : Tendsto (fun s : ℝ => law.flatness (s * (a₁ + a₂ + a₃) / R)) atTop (nhds 0) :=
      law.flatness_large_scale.comp hscale
    have hlim : Tendsto
        (fun s : ℝ => OmegaBridge.dStar a₁ a₂ a₃ +
          law.flatness (s * (a₁ + a₂ + a₃) / R) *
            ((a₁ + a₂ + a₃) - OmegaBridge.dStar a₁ a₂ a₃))
        atTop (nhds (OmegaBridge.dStar a₁ a₂ a₃)) := by
      have h := (tendsto_const_nhds (x := OmegaBridge.dStar a₁ a₂ a₃)).add
        (hθ0.mul_const ((a₁ + a₂ + a₃) - OmegaBridge.dStar a₁ a₂ a₃))
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp only [dite_eq_left hs]
    field_simp [hs.ne']
  citation := "ScalePricingLaw interpolation at scaled total arm length"

/-! ### Cut ranks, pinching, clocks, and additive pricing -/

/-- For any normalized `ψ`, two cuts give ranks `1` and `min a b`. For the specified GHZ
state and first-coordinate block map, pinching gives a block-diagonal separable state
with positive relative entropy from the original. Processes with the specified initial
block distribution and final readout obey the heat bound below. The identity trajectory
exhibits silent change, and the additive cut price on positive arms has ratio `2` and
shared rate strictly above `dStar`. -/
theorem spine_partial_supply_and_remaining_gap
    {Src : Type*} [Fintype Src]
    {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hq : 2 ≤ q)
    (ψ : Fin (a * b) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (bath : Landauer.ThermalBath) (pSrc : Landauer.ProbDist Src) (read : Src → Fin q)
    (C : Metatime.RegisteredClock) {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {a₁ a₂ a₃ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) :
    -- (1) EntanglementSharedStructure: cut-relativity on the whole:
    ((∃ V_prod : Matrix (Fin (a * b)) (Fin (a * b)) ℂ,
        EntanglementSharedStructure.IsUnitary V_prod ∧
        EntanglementSharedStructure.IsProductState
          (EntanglementSharedStructure.bipartiteCoeff a b V_prod ψ) ∧
        EntanglementSharedStructure.sharedDim
          (EntanglementSharedStructure.bipartiteCoeff a b V_prod ψ) = 1) ∧
      (∃ V_max : Matrix (Fin (a * b)) (Fin (a * b)) ℂ,
        EntanglementSharedStructure.IsUnitary V_max ∧
        EntanglementSharedStructure.sharedDim
          (EntanglementSharedStructure.bipartiteCoeff a b V_max ψ) = min a b ∧
        ¬ EntanglementSharedStructure.IsProductState
          (EntanglementSharedStructure.bipartiteCoeff a b V_max ψ))) ∧
    -- (2) Pinching and the heat bound under the stated endpoint conditions.
    (let h1 : 1 ≤ q := by omega
     let ρ := EntanglementSharedStructure.pureDensity (ghzFlattening q)
       (ghzFlattening_isPureState h1)
     let blk : Fin q × (Fin q × Fin q) → Fin q := Prod.fst
     let ρ_pinched := MeasurementAsErasure.pinchDensity blk ρ
     MeasurementAsErasure.IsBlockDiagonal blk ρ_pinched.mat ∧
     EntanglementSharedStructure.IsSeparable ρ_pinched.mat ∧
     0 < MeasurementAsErasure.quantumRelEnt ρ ρ_pinched ∧
     (∀ w : Landauer.ThermodynamicProcess (Ω := Src × Fin q) bath,
       w.initial = pSrc.prod (MeasurementAsErasure.blockDist blk ρ) →
       w.final = FeedbackBound.codeReadoutJoint pSrc read →
       landauerBit bath * Real.logb 2 (q : ℝ) ≤ w.heat ∧ 0 < w.heat)) ∧
    -- (3) Silent change for the identity trajectory.
    Metatime.SilentChange (fun r : ℝ => r) C ∧
    -- (4) The separately specified additive price has ratio 2 and exceeds dStar.
    (let c : ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
     c.toGeometry.IsEuclideanFlat ∧
     c.toGeometry.costRatio = 2 ∧
     OmegaBridge.dStar a₁ a₂ a₃ < c.toGeometry.sharedRate) := by
  have h1 := whole_sharedDim_is_cut_relative ha hb ψ hψ
  have h2 := ghzFlattening_pinch_collapses_to_classical_record hq bath pSrc read
  have h3 := (Metatime.metatime_arrow_witness C ht).2.2
  let c : ClassicalCutPrice := ⟨a₁, a₂, a₃, h₁.le, h₂.le, h₃.le, by linarith⟩
  have h4a := classicalCutPrice_isEuclideanFlat c
  have h4b := (classicalCutPrice_cannot_branch c h₁ h₂ h₃).2
  exact ⟨h1, ⟨h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩, h3, ⟨h4a.1, h4a.2, h4b⟩⟩

end DischargeAndSpineAudit

end

end Unification.BranchScale

/-! ## Axiom Verification (Standard Three Lean Axioms Only) -/

#print axioms Unification.BranchScale.hasDerivAt_tanh
#print axioms Unification.BranchScale.tanh_strictMono
#print axioms Unification.BranchScale.tanh_pos_of_pos
#print axioms Unification.BranchScale.tanh_lt_one
#print axioms Unification.BranchScale.one_lt_cosh_of_pos
#print axioms Unification.BranchScale.cosh_strictMonoOn_Ici
#print axioms Unification.BranchScale.tendsto_tanh_atTop
#print axioms Unification.BranchScale.hypFlatness_eq_insize_div_half
#print axioms Unification.BranchScale.hypEquilateralInsize_cosh_eq
#print axioms Unification.BranchScale.two_mul_arsinh_half_eq_log
#print axioms Unification.BranchScale.hasDerivAt_hypInsizeCore
#print axioms Unification.BranchScale.hypInsizeCoreDeriv_strictAntiOn
#print axioms Unification.BranchScale.hypInsizeCore_concavity_bounds
#print axioms Unification.BranchScale.hypEquilateralInsize_bounds
#print axioms Unification.BranchScale.hypFlatness_mem_Ioo
#print axioms Unification.BranchScale.hypFlatness_strictAntiOn
#print axioms Unification.BranchScale.tendsto_hypFlatness_zero
#print axioms Unification.BranchScale.tendsto_hypEquilateralInsize_and_flatness_atTop
#print axioms Unification.BranchScale.dStar_equilateral
#print axioms Unification.BranchScale.equilateralFlat_endpoint
#print axioms Unification.BranchScale.equilateralTripod_endpoint
#print axioms Unification.BranchScale.equilateral_ratio_bounds_of_rate_bounds
#print axioms Unification.BranchScale.ScalePricingLaw.sharedWorth_eq
#print axioms Unification.BranchScale.ScalePricingLaw.sharedWorth_div_L
#print axioms Unification.BranchScale.ScalePricingLaw.sharedWorth_bounds
#print axioms Unification.BranchScale.ScalePricingLaw.sharedWorth_pos
#print axioms Unification.BranchScale.ScalePricingLaw.scaleGeom_costRatio
#print axioms Unification.BranchScale.ScalePricingLaw.branchingSurplusAt_eq
#print axioms Unification.BranchScale.ScalePricingLaw.costRatioAt_bounds
#print axioms Unification.BranchScale.ScalePricingLaw.monotonicity_in_dimensionless_scale
#print axioms Unification.BranchScale.ScalePricingLaw.monotonicity_in_L_and_R
#print axioms Unification.BranchScale.ScalePricingLaw.tendsto_small_scale_flat
#print axioms Unification.BranchScale.ScalePricingLaw.tendsto_large_scale_tripod
#print axioms Unification.BranchScale.ScalePricingLaw.endpoint_limits_in_L_and_R
#print axioms Unification.BranchScale.hyperbolicInsizeLaw_strict_properties
#print axioms Unification.BranchScale.scale_ratio_endpoint_neighborhoods
#print axioms Unification.BranchScale.scaleThreeWayRecord_cost_ratio_and_surplus
#print axioms Unification.BranchScale.tendsto_const_div_scale
#print axioms Unification.BranchScale.LargeScaleBranchingDischarge.asymptotic_limits
#print axioms Unification.BranchScale.discharge_wholeBranchingSpectralBridge
#print axioms Unification.BranchScale.spine_partial_supply_and_remaining_gap
