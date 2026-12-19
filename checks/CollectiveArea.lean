import Unification.RegistrationHeat.LinkCrofton

/-!
# Does averaging two sector counts preserve metric area?

Run from lean/mathlib with `lake env lean ../../checks/CollectiveArea.lean`
after building Unification.RegistrationHeat.LinkCrofton.

Take one isotropic direction law μ with finite, nonzero first absolute moment.
In each sector apply an invertible diagonal map A to the collective direction.
By linkCount_map and linkCount_isotropic, in units of μ's count on the first
axis, the count at bivector x is ‖Aᵀ x‖₂. Each sector separately admits a
metric (linear_image_links_metric). For a centred base law with covariance I,
the squared normalised count also equals the response variance in that sector.

READING: a receiver samples either sector with equal weight and averages
the absolute responses. This choice of what is registered is an input.
The two sectors index laws, independently of how many modes produce each law.

Control for a standard Gaussian base: take *both* independent responses
and sum them with coefficients 1/√2 before taking the absolute value.
The sum is Gaussian with the same covariance 25 I as the mixture, hence
has normalised count 5‖x‖₂. Only the coupling arithmetic and the four
probes are tested here. The Gaussian law and either receiver rule are
model choices, not consequences of reversible exchange.
-/

namespace CollectiveArea
open Matrix MeasureTheory Unification.RegistrationCore.LinkCrofton

private def gains (sector : Bool) : Fin 3 → ℚ :=
  if sector then ![7, 1, 5] else ![1, 7, 5]

private def coupling (sector : Bool) := diagonal (gains sector)

/- Check that the same coupling used in the arithmetic below acts on the
argument of the existing Crofton count by transpose. -/
section
variable (s : Bool) (μ : Measure (Fin 3 → ℝ)) (hμ : Isotropic μ) (x : Fin 3 → ℝ)
#check
  let A := (coupling s).map (fun r : ℚ => (r : ℝ))
  let y := Aᵀ *ᵥ x
  ((linkCount_map A μ x).trans (linkCount_isotropic hμ y) :
    linkCount (μ.map (A *ᵥ ·)) x = linkCount μ e₀ * Real.sqrt (y ⬝ᵥ y))
end

private def q (sector : Bool) (x : Fin 3 → ℚ) : ℚ :=
  let v := (coupling sector)ᵀ *ᵥ x
  v ⬝ᵥ v

-- For a centred base law with covariance I the pooled covariance is 25 I.
private def cov (s : Bool) := coupling s * (coupling s)ᵀ
#guard cov false + cov true == (50 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ)

-- Check r = ((√a + √b)/2)² exactly. Keep the sign before squaring
-- 4r - a - b = 2√(ab), or the difference of the two roots would pass too.
private def isMeanSquared (a b r : ℚ) : Bool :=
  let d := 4 * r - a - b
  decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ d ^ 2 = 4 * a * b)

private def mixture (x : Fin 3 → ℚ) := isMeanSquared (q false x) (q true x)

private def sumVariance (x : Fin 3 → ℚ) := (q false x + q true x) / 2

private def u : Fin 3 → ℚ := ![1, 0, 0]
private def v : Fin 3 → ℚ := ![0, 1, 0]

-- The Gaussian sum passes this test. Passing four probes alone does not
-- imply a metric. The matrix equality above covers arbitrary arguments.
#guard sumVariance u == 25 && sumVariance v == 25 &&
  sumVariance (u + v) + sumVariance (u - v) == 2 * sumVariance u + 2 * sumVariance v

-- A single unequal pair of sides rules out every quadratic form by
-- qform_parallelogram. Every probe is a bivector by cross_surj.
#guard
  let axis : ℚ := 16
  let diag : ℚ := 50
  mixture u axis && mixture v axis && mixture (u + v) diag && mixture (u - v) diag &&
    diag + diag != 2 * axis + 2 * axis
#guard !mixture u 9

end CollectiveArea
