import Whole.ZeitlinHardness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed

/-!
# An affine Euler–Zeitlin orbit on high superdiagonals

A stream operator that preserves the usual (noncyclic) superdiagonal filtration
gives an exact affine solution on sufficiently far upper diagonals. This file
proves the filtration and both sandwich equations for the isospectral midpoint.
The sphere stencil preserves every superdiagonal flag when its wraparound coefficients vanish.
-/

namespace Whole.SphericalFlagFlow

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- Matrix entries of displacement strictly below `d` vanish. -/
def Band (d : ℕ) (A : Square n K) : Prop :=
  ∀ (i j : Fin n), (j : ℕ) < (i : ℕ) + d → A i j = 0

theorem band_add {a b : Square n K} {d : ℕ} (ha : Band d a) (hb : Band d b) :
    Band d (a + b) := by
  intro i j h
  simp [ha i j h, hb i j h]

theorem band_sub {a b : Square n K} {d : ℕ} (ha : Band d a) (hb : Band d b) :
    Band d (a - b) := by
  intro i j h
  simp [ha i j h, hb i j h]

theorem band_smul {a : Square n K} {d : ℕ} (t : K) (ha : Band d a) :
    Band d (t • a) := by
  intro i j h
  simp [ha i j h]

theorem band_weaken {a : Square n K} {d e : ℕ} (h : d ≤ e) (ha : Band e a) :
    Band d a := by
  intro i j h'
  exact ha i j (by omega)

theorem band_mul {a b : Square n K} {d e : ℕ} (ha : Band d a) (hb : Band e b) :
    Band (d+e) (a * b) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero (s := Finset.univ)
  intro k _
  by_cases hk : (k : ℕ) < (i : ℕ) + d
  · simp [ha i k hk]
  · simp [hb k j (by omega)]

theorem band_vanish {a : Square n K} {d : ℕ} (hd : n ≤ d) (ha : Band d a) : a = 0 := by
  apply Matrix.ext
  intro i j
  exact ha i j (by have := j.isLt; omega)

variable (Δ L : Square n K →ₗ[K] Square n K)
variable (keep : ∀ {p : ℕ} {x : Square n K}, 0 < p → Band p x → Band p (L x))

include keep

theorem field_band {d : ℕ} (pos : 0 < d) {x : Square n K} (hx : Band d x) :
    Band (d+d) (zeitlinField K Δ L x) :=
  band_sub (band_mul (keep pos hx) hx) (band_mul hx (keep pos hx))

/-- The quadratic vector field is constant on the entire affine trajectory. -/
theorem field_on_line {d : ℕ} (hd : n ≤ 3*d) (pos : 0 < d) {x : Square n K}
    (hx : Band d x) (t : K) :
    zeitlinField K Δ L (x + t • zeitlinField K Δ L x) = zeitlinField K Δ L x := by
  let y := t • zeitlinField K Δ L x
  have hy : Band (d+d) y := band_smul t (field_band Δ L keep pos hx)
  have hy' : Band d y := band_weaken (by omega) hy
  have h₁ := band_vanish (by omega : n ≤ d+(d+d)) (band_mul (keep pos hx) hy)
  have h₂ := band_vanish (by omega : n ≤ d+d+d) (band_mul (keep (by omega) hy) hx)
  have h₃ := band_vanish (by omega : n ≤ d+d+d) (band_mul (keep (by omega) hy) hy')
  have h₄ := band_vanish (by omega : n ≤ d+(d+d)) (band_mul hx (keep (by omega) hy))
  have h₅ := band_vanish (by omega : n ≤ d+d+d) (band_mul hy (keep pos hx))
  have h₆ := band_vanish (by omega : n ≤ d+d+d) (band_mul hy (keep pos hy'))
  change L (x+y) * (x+y) - (x+y) * L (x+y) = L x * x - x * L x
  simp [map_add, add_mul, mul_add, h₁, h₂, h₃, h₄, h₅, h₆]

/-- Each factor is on the flag, so the cubic term of the sandwich vanishes. -/
theorem midpoint_sandwich {d : ℕ} (hd : n ≤ 3*d) (pos : 0 < d) {u : Square n K}
    (hu : Band d u) (c : K) :
    (1 + c • L u) * u * (1 - c • L u) = u + c • zeitlinField K Δ L u := by
  let p := c • L u
  have hp : Band d p := band_smul c (keep pos hu)
  have zero := band_vanish (by omega : n ≤ d+d+d) (band_mul (band_mul hp hu) hp)
  change (1 + p) * u * (1 - p) = u + c • (L u * u - u * L u)
  rw [add_mul, one_mul, mul_sub, mul_one, add_mul, zero, add_zero]
  simp [p, smul_sub]
  abel

/-- Both exact midpoint equations for the explicit stage; the step length is `2c`. -/
theorem midpoint_on_flag {d : ℕ} (hd : n ≤ 3*d) (pos : 0 < d) {x : Square n K}
    (hx : Band d x) (c : K) :
    let q := zeitlinField K Δ L x
    let u := x + c • q
    (1 - c • L u) * u * (1 + c • L u) = x ∧
    (1 + c • L u) * u * (1 - c • L u) = x + (c+c) • q := by
  dsimp only
  let q := zeitlinField K Δ L x
  let u := x + c • q
  have hu : Band d u := band_add hx (band_weaken (by omega : d ≤ d+d) (band_smul c (field_band Δ L keep pos hx)))
  have fixed : zeitlinField K Δ L u = q := field_on_line Δ L keep hd pos hx c
  constructor
  · have eqn := midpoint_sandwich Δ L keep hd pos hu (-c)
    simp only [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] at eqn
    rw [fixed] at eqn
    simpa [u] using eqn
  · have eqn := midpoint_sandwich Δ L keep hd pos hu c
    rw [fixed] at eqn
    simpa [u, add_smul, add_assoc] using eqn

omit keep

section Derivative
open scoped Matrix.Norms.Elementwise
variable (D P : Square n ℂ →ₗ[ℂ] Square n ℂ)
variable (diag : ∀ {p : ℕ} {x : Square n ℂ}, 0 < p → Band p x → Band p (P x))

include diag

/-- At each complex time the explicit line differentiates to the model vector field. -/
theorem exact_orbit {d : ℕ} (hd : n ≤ 3*d) (pos : 0 < d) {x : Square n ℂ}
    (hx : Band d x) (t : ℂ) :
    HasDerivAt (fun s : ℂ => x + s • zeitlinField ℂ D P x)
      (zeitlinField ℂ D P (x + t • zeitlinField ℂ D P x)) t := by
  rw [field_on_line D P diag hd pos hx t]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun s : ℂ => x i j + s * zeitlinField ℂ D P x i j)
    (zeitlinField ℂ D P x i j) t
  rw [hasDerivAt_const_add_iff]
  convert! (hasDerivAt_id t).mul_const (zeitlinField ℂ D P x i j) using 1
  simp

end Derivative

/-- The sphere stencil has ordinary, noncyclic boundaries. The finite index arithmetic
in the existing stencil is cyclic, so both wraparound coefficients must vanish. -/
theorem localLaplacian_band [NeZero n] (a up down : Square n K)
    (hu : ∀ i j : Fin n, (n ≤ i.val + 1 ∨ n ≤ j.val + 1) → up i j = 0)
    (hl : ∀ i j : Fin n, i.val = 0 ∨ j.val = 0 → down i j = 0)
    {p : ℕ} {x : Square n K} (hx : Band p x) :
    Band p (Whole.localLaplacian a up down x) := by
  intro i j h
  have plus : up i j * x (i+1) (j+1) = 0 := by
    by_cases hi : i.val + 1 < n
    · by_cases hj : j.val + 1 < n
      · apply mul_eq_zero_of_right
        apply hx
        rw [Fin.val_add_one_of_lt' hi, Fin.val_add_one_of_lt' hj]
        omega
      · rw [hu i j (Or.inr (by omega)), zero_mul]
    · rw [hu i j (Or.inl (by omega)), zero_mul]
  have minus : down i j * x (i-1) (j-1) = 0 := by
    by_cases hi : i.val = 0
    · rw [hl i j (Or.inl hi), zero_mul]
    · by_cases hj : j.val = 0
      · rw [hl i j (Or.inr hj), zero_mul]
      · apply mul_eq_zero_of_right
        apply hx
        rw [Fin.val_sub_one_of_ne_zero (i := i) (by simpa using hi),
          Fin.val_sub_one_of_ne_zero (i := j) (by simpa using hj)]
        omega
  change a i j * x i j + up i j * x (i+1) (j+1) + down i j * x (i-1) (j-1) = 0
  rw [hx i j h, mul_zero, plus, minus, add_zero, add_zero]

/-- Positive ladder coefficient, with the last raising edge omitted. -/
noncomputable def raiseWeight (i : Fin n) : ℝ :=
  Real.sqrt ((i.val + 1 : ℕ) * ((n - 1 - i.val : ℕ) : ℝ))

/-- Negative ladder coefficient, with the first lowering edge omitted. -/
noncomputable def lowerWeight (i : Fin n) : ℝ :=
  Real.sqrt ((i.val : ℝ) * (n - i.val : ℕ))

noncomputable def magneticWeight (i : Fin n) : ℂ := i.val - ((n : ℂ) - 1) / 2

/-- The Hoppe–Yau double commutator expanded in the unitary magnetic basis:
diagonal coefficient 2s(s+1)−2m_i m_j and both physical adjacent-ladder products. -/
noncomputable def spinLaplacian (n : ℕ) [NeZero n] : Square n ℂ →ₗ[ℂ] Square n ℂ :=
  Whole.localLaplacian
    (Matrix.of fun i j => ((n : ℂ)^2 - 1)/2 - 2 * magneticWeight i * magneticWeight j)
    (Matrix.of fun i j => -((raiseWeight i * raiseWeight j : ℝ) : ℂ))
    (Matrix.of fun i j => -((lowerWeight i * lowerWeight j : ℝ) : ℂ))

theorem spinLaplacian_band [NeZero n] {p : ℕ} {x : Square n ℂ} (hx : Band p x) :
    Band p (spinLaplacian n x) := by
  apply localLaplacian_band _ _ _ _ _ hx
  · intro i j hij
    rcases hij with h | h
    · have : n - 1 - i.val = 0 := by omega
      simp [raiseWeight, this]
    · have : n - 1 - j.val = 0 := by omega
      simp [raiseWeight, this]
  · intro i j hij
    rcases hij with h | h <;> simp [lowerWeight, h]

/-- The matrices on the kth upper flag form a finite-dimensional vector space. -/
def bandSpace (K : Type*) [Field K] (n p : ℕ) : Submodule K (Square n K) where
  carrier := {x | Band p x}
  zero_mem' := by intro i j _; rfl
  add_mem' := fun hx hy => band_add hx hy
  smul_mem' := fun t _ hx => band_smul t hx

/-- Every positive flag has a preimage on the same flag. The assumed inverse of the
full Laplacian is allowed to return any additive scalar matrix. On the flag the scalar
ambiguity disappears, so injectivity of the restricted endomorphism gives surjectivity. -/
theorem band_preimage (D P : Square n K →ₗ[K] Square n K) (anchor : Fin n)
    (inv : Whole.InverseModScalars K D P) {d : ℕ} (pos : 0 < d)
    (keepD : ∀ x, Band d x → Band d (D x)) {w : Square n K} (hw : Band d w) :
    ∃ x : Square n K, Band d x ∧ D x = w := by
  let B := bandSpace K n d
  let T : B →ₗ[K] B := D.restrict (p := B) (q := B) keepD
  have inj : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro u hu
    have dz : D (u : Square n K) = 0 := congrArg Subtype.val hu
    obtain ⟨c, hc⟩ := inv (u : Square n K)
    rw [dz, map_zero] at hc
    have xu : (u : Square n K) anchor anchor = 0 := u.property anchor anchor (by omega)
    have z := congrArg (fun M : Square n K => M anchor anchor) hc
    have cz : c = 0 := by simpa [xu] using z.symm
    rw [cz, zero_smul, add_zero] at hc
    exact Subtype.ext hc.symm
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp inj) (⟨w,hw⟩ : B)
  exact ⟨u, u.property, congrArg Subtype.val hu⟩

/-- Fix the additive gauge of the stream solution by setting the chosen diagonal
entry to zero. This changes no vorticity commutator. -/
noncomputable def anchoredStream (P : Square n K →ₗ[K] Square n K) (a : Fin n) :
    Square n K →ₗ[K] Square n K :=
  P - ((Matrix.entryLinearMap K K a a).comp P).smulRight (1 : Square n K)

theorem anchoredStream_field (D P : Square n K →ₗ[K] Square n K) (a : Fin n) (x : Square n K) :
    Whole.zeitlinField K D (anchoredStream P a) x = Whole.zeitlinField K D P x := by
  change (P x - (P x a a) • 1) * x - x * (P x - (P x a a) • 1) = _
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  change _ = P x * x - x * P x
  abel

/-- Gauge-fixed inversion preserves every positive flag of a flag-preserving Laplacian. -/
theorem anchoredStream_band (D P : Square n K →ₗ[K] Square n K) (a : Fin n)
    (inv : Whole.InverseModScalars K D P) {p : ℕ} (pos : 0 < p)
    (keepD : ∀ x, Band p x → Band p (D x)) {w : Square n K} (hw : Band p w) :
    Band p (anchoredStream P a w) := by
  obtain ⟨s, hs, rfl⟩ := band_preimage D P a inv pos keepD hw
  obtain ⟨c, hc⟩ := inv s
  have hz := hs a a (by omega)
  change Band p (P (D s) - (P (D s) a a) • 1)
  rw [hc]
  simpa [hz] using hs

/-- On the actual spin stencil the full vector field, with any inverse modulo scalars,
is constant on the line. No hypothesis that its inverse preserves flags is needed. -/
theorem spin_field_on_line [NeZero n] (P : Square n ℂ →ₗ[ℂ] Square n ℂ) (a : Fin n)
    (inverse : Whole.InverseModScalars ℂ (spinLaplacian n) P) {d : ℕ}
    (cut : n ≤ 3*d) (pos : 0 < d) {w : Square n ℂ} (hw : Band d w) (t : ℂ) :
    Whole.zeitlinField ℂ (spinLaplacian n) P (w + t • Whole.zeitlinField ℂ (spinLaplacian n) P w)
      = Whole.zeitlinField ℂ (spinLaplacian n) P w := by
  have preserve {p : ℕ} {x : Square n ℂ} (hp : 0 < p) (hx : Band p x) :
      Band p (anchoredStream P a x) :=
    anchoredStream_band (spinLaplacian n) P a inverse hp (fun _ => spinLaplacian_band) hx
  simpa only [anchoredStream_field] using
    field_on_line (spinLaplacian n) (anchoredStream P a) preserve cut pos hw t
/-- For a trace-zero stream solver the scalar ambiguity already vanishes on every
positive flag. This is the usual gauge for the physical inverse of the spin Laplacian. -/
theorem spin_inverse_band [NeZero n] (P : Square n ℂ →ₗ[ℂ] Square n ℂ) (a : Fin n)
    (inverse : Whole.InverseModScalars ℂ (spinLaplacian n) P)
    (trace_zero : ∀ w, (P w).trace = 0) {d : ℕ} (pos : 0 < d) {w : Square n ℂ} (hw : Band d w) :
    Band d (P w) := by
  obtain ⟨s, hs, rfl⟩ := band_preimage (spinLaplacian n) P a inverse pos
    (fun _ => spinLaplacian_band) hw
  obtain ⟨c, h⟩ := inverse s
  have sz : s.trace = 0 := Finset.sum_eq_zero (fun i _ => hs i i (by omega))
  have z := trace_zero (spinLaplacian n s)
  rw [h, Matrix.trace_add, sz, zero_add, Matrix.trace_smul, Matrix.trace_one] at z
  have cn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have cz : c = 0 := (mul_eq_zero.mp (by simpa using z : c * (n : ℂ) = 0)).resolve_right cn
  simpa [h,cz] using hs

/-- The explicit complex orbit solves the differential equation at each time. -/
theorem spin_exact_orbit [NeZero n] (P : Square n ℂ →ₗ[ℂ] Square n ℂ) (a : Fin n)
    (inverse : Whole.InverseModScalars ℂ (spinLaplacian n) P) {d : ℕ}
    (cut : n ≤ 3*d) (pos : 0 < d) {w : Square n ℂ} (hw : Band d w) (t : ℂ) :
    HasDerivAt (fun s : ℂ => w + s • Whole.zeitlinField ℂ (spinLaplacian n) P w)
      (Whole.zeitlinField ℂ (spinLaplacian n) P (w + t • Whole.zeitlinField ℂ (spinLaplacian n) P w)) t := by
  have preserve {p : ℕ} {x : Square n ℂ} (hp : 0 < p) (hx : Band p x) :
      Band p (anchoredStream P a x) :=
    anchoredStream_band (spinLaplacian n) P a inverse hp (fun _ => spinLaplacian_band) hx
  simpa only [anchoredStream_field] using
    exact_orbit (spinLaplacian n) (anchoredStream P a) preserve cut pos hw t

/-- Both isospectral midpoint equations hold at the explicit stage for the actual spin
stencil with the trace-zero stream gauge. The statement exhibits a stage at every step
size; no uniqueness of the implicit solver is asserted. -/
theorem spin_midpoint [NeZero n] (P : Square n ℂ →ₗ[ℂ] Square n ℂ) (a : Fin n)
    (inverse : Whole.InverseModScalars ℂ (spinLaplacian n) P) (trace_zero : ∀ w, (P w).trace = 0)
    {d : ℕ} (cut : n ≤ 3*d) (pos : 0 < d) {w : Square n ℂ} (hw : Band d w) (c : ℂ) :
    let q := Whole.zeitlinField ℂ (spinLaplacian n) P w
    let u := w + c • q
    (1-c • P u)*u*(1+c • P u) = w ∧ (1+c • P u)*u*(1-c • P u) = w + (c+c) • q := by
  apply midpoint_on_flag (spinLaplacian n) P _ cut pos hw c
  exact fun hp hx => spin_inverse_band P a inverse trace_zero hp hx

end Whole.SphericalFlagFlow
