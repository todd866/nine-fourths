import Whole.SeparatingTest
import Whole.Objections
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Triad Structure of Incompressible 3D Euler / Navier–Stokes Equations

This module proves from the Fourier-mode equations of incompressible 3D fluid motion on
the periodic box (for arbitrary finite truncations `K ⊆ ℤ³` closed under negation) as
much of Hinge Hypothesis `(H1)` ("a turbulent flow is a whole upstream of spacetime") as
is pure mathematics:

- **(I1) Closed triangles**: The Leray-projected quadratic advection term
  `N_k(a, b) = P_k (∑_{p+q=k} i (a(p) · q) b(q))` preserves incompressibility and
  reality, couples mode `k` only to pairs `(p, q)` with `p + q = k`, and its trilinear
  form `T(a, b, c) = ∑_k conj(c(k)) · N_k(a, b)` is a sum strictly over closed triads
  `p + q + r = 0`. On solenoidal real fields `T` is real-valued, skew-symmetric in its
  last two slots, and conserves inviscid energy (`T(a, u, u) = 0`).
- **(I2) Translations are clock shifts**: A spatial translation by `s ∈ ℝ³` multiplies
  `û(k)` by `e^{i k · s}`. Every closed-triad term (`p + q + r = 0`) and the full
  trilinear form are invariant, while any single-mode (`k ≠ 0`), pair (`p + q ≠ 0`), or
  non-closed triple (`p + q + r ≠ 0`) is not invariant. We connect this directly to the
  Clock Theorem gauge action `Whole.ClockEquiv` from `Whole/Objections.lean` (and
  `ontology/formal/ClockTheorem.lean`): translation on wavevector differences `k_i - k_j`
  is an instance of `Whole.ClockEquiv` whose closed-triangle invariants are precisely
  `(k_a - k_b) + (k_b - k_c) + (k_c - k_a) = 0`.
- **(I3) Linear damping does not touch it**: Reusing `Whole/Objections.lean`
  (`Whole.polarize_quadPlusLinear`, `Whole.symBilinearOfQuad_indep_linear`,
  `Whole.symTensor_indep_linear`), the viscous term `-ν |k|² û(k)` vanishes identically
  under polarisation, leaving the symmetric bilinear interaction tensor and all of its
  invariants strictly independent of viscosity `ν`.
- **(I4) Fourier phases depend on the spatial origin**: A record invariant under spatial
  translations can recover only translation-invariant observables, such as closed-triad
  products. We prove the Fourier-phase analogue of `Whole.clockEquiv_entry_not_invariant`:
  the value of a nonzero Fourier mode cannot be recovered from such a record, and when
  `K` contains two linearly independent wavevectors `k₁, k₂`, the phase of `k₁` can be
  flipped by a translation while holding `k₂` and every triad invariant fixed.
- **(I5) Concrete 3D solenoidal witness (`S ≠ 0`) & Galerkin extension**: On the explicit
  6-wavevector 3D triad truncation `K_w = {±(1,0,0), ±(0,1,0), ±(-1,-1,0)}`, five explicit
  Gaussian-integer solenoidal real fields produce three symmetric real `2 × 2` response
  slices of the polarized Navier–Stokes nonlinearity (identical for every viscosity `ν`)
  whose separating-test commutator `Whole.separatingTest M₀ M₁ M₂ = !![0, -4; 4, 0] ≠ 0`.
  By `Whole.separatingTest_simultaneous_diagonal` and `Whole.separatingTest_limit_real`,
  these slices cannot be simultaneously diagonalized or even approached as an entrywise
  limit of simultaneously diagonalizable triples. Moreover, extending the witness fields
  by zero proves the exact same `S ≠ 0` obstruction for **every** finite Fourier
  truncation `K ⊇ K_w` (including every periodic box `[-N, N]³` with `N ≥ 1`).

## Scope Boundary (Mathematics vs. Physical Content of H1)
Everything in (I1)–(I5) for arbitrary finite Galerkin truncations `K ⊆ ℤ³` (including all
`K ⊇ K_w`) is pure proved mathematics with no physical hypotheses. The passage from finite
Fourier truncations to the infinite-dimensional continuum 3D Navier–Stokes PDE and to
real turbulent flows (where spacetime holds only a finite record of the continuum flow)
is the physical content of Hinge Hypothesis `(H1)`, packaged explicitly in the hypothesis
structure `ContinuumTurbulenceBridge` at the end of this file.
-/

namespace Unification.Triads

open Finset Matrix Filter
open scoped BigOperators Topology TensorProduct

/-! ### Section 0: Finite Fourier Truncations, Dot Products, and Leray Projection -/

/-- Three-dimensional integer wavevector `k ∈ ℤ³`. -/
abbrev WaveVec := Fin 3 → ℤ

/-- Three-component complex Fourier velocity amplitude `û(k) ∈ ℂ³`. -/
abbrev Vec3C := Fin 3 → ℂ

/-- A finite Fourier truncation `K ⊆ ℤ³` closed under negation (`k ∈ K → -k ∈ K`). -/
structure Truncation where
  /-- Finite set of retained wavevectors. -/
  K : Finset WaveVec
  /-- Closure under negation, required to formulate real fields `û(-k) = conj(û(k))`. -/
  neg_mem : ∀ {k : WaveVec}, k ∈ K → -k ∈ K

/-- Negation involution on the retained wavevectors `T.K`. -/
def Truncation.neg (T : Truncation) (k : T.K) : T.K :=
  ⟨-k.1, T.neg_mem k.2⟩

@[simp]
theorem Truncation.neg_val (T : Truncation) (k : T.K) : (T.neg k).1 = -k.1 := rfl

@[simp]
theorem Truncation.neg_neg (T : Truncation) (k : T.K) : T.neg (T.neg k) = k := by
  ext j
  simp [Truncation.neg]

/-- Negation as a bijection `T.K ≃ T.K` for reindexing sums over `T.K`. -/
def Truncation.negEquiv (T : Truncation) : T.K ≃ T.K where
  toFun := T.neg
  invFun := T.neg
  left_inv := T.neg_neg
  right_inv := T.neg_neg

/-- Complex bilinear dot product `u · v = ∑_{j=0}^2 u_j v_j` on `ℂ³`. -/
def cDot (u v : Vec3C) : ℂ :=
  ∑ j : Fin 3, u j * v j

/-- Pairing `k · v = ∑_{j=0}^2 k_j v_j` between a wavevector `k ∈ ℤ³` and `v ∈ ℂ³`. -/
def kDot (k : WaveVec) (v : Vec3C) : ℂ :=
  ∑ j : Fin 3, (k j : ℂ) * v j

/-- Real pairing `k · s = ∑_{j=0}^2 k_j s_j` between a wavevector `k ∈ ℤ³` and shift `s ∈ ℝ³`. -/
def kDotReal (k : WaveVec) (s : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, (k j : ℝ) * s j

/-- Squared Euclidean norm `|k|² = k₀² + k₁² + k₂²` in `ℤ`. -/
def waveNormSq (k : WaveVec) : ℤ :=
  ∑ j : Fin 3, k j * k j

/-- Componentwise complex conjugation on `ℂ³`. -/
def vecConj (v : Vec3C) : Vec3C :=
  fun j => starRingEnd ℂ (v j)

/-- Leray projection `P_k(v) = v - ((k · v) / |k|²) k` in Fourier space.
    (At `k = 0`, division by `0` in `ℂ` yields `0`, so `P_0(v) = v`, which still satisfies
    `0 · P_0(v) = 0`.) -/
noncomputable def leray (k : WaveVec) (v : Vec3C) : Vec3C :=
  fun j => v j - (kDot k v / (waveNormSq k : ℂ)) * (k j : ℂ)

/-! Basic algebraic identities for `cDot`, `kDot`, `kDotReal`, `waveNormSq`, `vecConj`, `leray`. -/
section VectorLemmas

lemma cDot_comm (u v : Vec3C) : cDot u v = cDot v u := by
  unfold cDot
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma cDot_add_left (u₁ u₂ v : Vec3C) : cDot (u₁ + u₂) v = cDot u₁ v + cDot u₂ v := by
  simp [cDot, add_mul, Finset.sum_add_distrib]

lemma cDot_add_right (u v₁ v₂ : Vec3C) : cDot u (v₁ + v₂) = cDot u v₁ + cDot u v₂ := by
  simp [cDot, mul_add, Finset.sum_add_distrib]

lemma cDot_smul_left (α : ℂ) (u v : Vec3C) : cDot (α • u) v = α * cDot u v := by
  simp [cDot, Finset.mul_sum, mul_assoc]

lemma cDot_smul_right (α : ℂ) (u v : Vec3C) : cDot u (α • v) = α * cDot u v := by
  simp [cDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma cDot_zero_left (v : Vec3C) : cDot 0 v = 0 := by simp [cDot]
lemma cDot_zero_right (u : Vec3C) : cDot u 0 = 0 := by simp [cDot]

lemma cDot_sum_right {ι : Type*} (s : Finset ι) (u : Vec3C) (f : ι → Vec3C) :
    cDot u (∑ i ∈ s, f i) = ∑ i ∈ s, cDot u (f i) := by
  unfold cDot
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma kDot_zero_left (v : Vec3C) : kDot 0 v = 0 := by simp [kDot]
lemma kDot_zero_right (k : WaveVec) : kDot k 0 = 0 := by simp [kDot]

lemma kDot_neg (k : WaveVec) (v : Vec3C) : kDot (-k) v = -kDot k v := by
  simp [kDot, Finset.sum_neg_distrib]

lemma kDot_add_left (p q : WaveVec) (v : Vec3C) : kDot (p + q) v = kDot p v + kDot q v := by
  simp [kDot, add_mul, Finset.sum_add_distrib]

lemma kDot_add_right (k : WaveVec) (u v : Vec3C) : kDot k (u + v) = kDot k u + kDot k v := by
  simp [kDot, mul_add, Finset.sum_add_distrib]

lemma kDot_smul (k : WaveVec) (α : ℂ) (v : Vec3C) : kDot k (α • v) = α * kDot k v := by
  simp [kDot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma kDot_rsmul (k : WaveVec) (r : ℝ) (v : Vec3C) : kDot k (r • v) = (r : ℂ) * kDot k v := by
  have h : (r • v : Vec3C) = (r : ℂ) • v := by
    ext j
    simp [Complex.real_smul]
  rw [h, kDot_smul]

lemma kDot_sum_right {ι : Type*} (s : Finset ι) (k : WaveVec) (f : ι → Vec3C) :
    kDot k (∑ i ∈ s, f i) = ∑ i ∈ s, kDot k (f i) := by
  unfold kDot
  simp only [Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma kDotReal_zero (s : Fin 3 → ℝ) : kDotReal 0 s = 0 := by simp [kDotReal]

lemma kDotReal_neg (k : WaveVec) (s : Fin 3 → ℝ) : kDotReal (-k) s = -kDotReal k s := by
  simp [kDotReal, Finset.sum_neg_distrib]

lemma kDotReal_add (p q : WaveVec) (s : Fin 3 → ℝ) :
    kDotReal (p + q) s = kDotReal p s + kDotReal q s := by
  simp [kDotReal, add_mul, Finset.sum_add_distrib]

lemma kDotReal_sub (p q : WaveVec) (s : Fin 3 → ℝ) :
    kDotReal (p - q) s = kDotReal p s - kDotReal q s := by
  simp [kDotReal, sub_mul, Finset.sum_sub_distrib]

lemma kDotReal_add_right (k : WaveVec) (s₁ s₂ : Fin 3 → ℝ) :
    kDotReal k (s₁ + s₂) = kDotReal k s₁ + kDotReal k s₂ := by
  simp [kDotReal, mul_add, Finset.sum_add_distrib]

lemma waveNormSq_neg (k : WaveVec) : waveNormSq (-k) = waveNormSq k := by
  simp [waveNormSq]

lemma waveNormSq_pos_of_ne_zero {k : WaveVec} (hk : k ≠ 0) : 0 < waveNormSq k := by
  have hne : ∃ j : Fin 3, k j ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  rcases hne with ⟨j₀, hj₀⟩
  have hsq_nonneg : ∀ j : Fin 3, 0 ≤ k j * k j := fun j => mul_self_nonneg (k j)
  have hsq_pos : 0 < k j₀ * k j₀ := mul_self_pos.mpr hj₀
  unfold waveNormSq
  exact Finset.sum_pos' (fun j _ => hsq_nonneg j) ⟨j₀, Finset.mem_univ j₀, hsq_pos⟩

lemma waveNormSq_complex_ne_zero {k : WaveVec} (hk : k ≠ 0) : (waveNormSq k : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (waveNormSq_pos_of_ne_zero hk))

@[simp]
lemma vecConj_zero : vecConj 0 = 0 := by ext j; simp [vecConj]

@[simp]
lemma vecConj_vecConj (v : Vec3C) : vecConj (vecConj v) = v := by
  ext j; simp [vecConj]

lemma vecConj_add (u v : Vec3C) : vecConj (u + v) = vecConj u + vecConj v := by
  ext j; simp [vecConj]

lemma vecConj_smul (α : ℂ) (v : Vec3C) :
    vecConj (α • v) = (starRingEnd ℂ α) • vecConj v := by
  ext j; simp [vecConj]

lemma vecConj_rsmul (r : ℝ) (v : Vec3C) : vecConj (r • v) = r • vecConj v := by
  ext j
  simp [vecConj, Complex.real_smul]

lemma vecConj_sum {ι : Type*} (s : Finset ι) (f : ι → Vec3C) :
    vecConj (∑ i ∈ s, f i) = ∑ i ∈ s, vecConj (f i) := by
  ext j
  simp [vecConj, Finset.sum_apply]

lemma conj_cDot (u v : Vec3C) :
    starRingEnd ℂ (cDot u v) = cDot (vecConj u) (vecConj v) := by
  simp [cDot, vecConj]

lemma conj_kDot (k : WaveVec) (v : Vec3C) :
    starRingEnd ℂ (kDot k v) = kDot k (vecConj v) := by
  simp [kDot, vecConj]

lemma leray_zero (k : WaveVec) : leray k 0 = 0 := by
  ext j; simp [leray, kDot_zero_right]

lemma leray_add (k : WaveVec) (u v : Vec3C) :
    leray k (u + v) = leray k u + leray k v := by
  ext j
  simp only [leray, Pi.add_apply, kDot_add_right]
  ring

lemma leray_smul (k : WaveVec) (α : ℂ) (v : Vec3C) :
    leray k (α • v) = α • leray k v := by
  ext j
  simp only [leray, Pi.smul_apply, smul_eq_mul, kDot_smul]
  ring

lemma leray_sum {ι : Type*} (s : Finset ι) (k : WaveVec) (f : ι → Vec3C) :
    leray k (∑ i ∈ s, f i) = ∑ i ∈ s, leray k (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [leray_zero]
  | cons a s ha ih => simp [Finset.sum_cons, leray_add, ih]

lemma leray_neg (k : WaveVec) (v : Vec3C) : leray (-k) v = leray k v := by
  ext j
  simp only [leray, kDot_neg, waveNormSq_neg, Pi.neg_apply, Int.cast_neg]
  ring

lemma vecConj_leray (k : WaveVec) (v : Vec3C) :
    vecConj (leray k v) = leray k (vecConj v) := by
  ext j
  simp [vecConj, leray, conj_kDot]

/-- The Leray projection `P_k(v)` is always divergence-free: `k · P_k(v) = 0`. -/
theorem leray_incomp (k : WaveVec) (v : Vec3C) : kDot k (leray k v) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp [kDot]
  · have hne : (waveNormSq k : ℂ) ≠ 0 := waveNormSq_complex_ne_zero hk
    have hnorm : (∑ j : Fin 3, (k j : ℂ) * (k j : ℂ)) = (waveNormSq k : ℂ) := by
      simp [waveNormSq]
    calc
      kDot k (leray k v)
        = ∑ j : Fin 3, ((k j : ℂ) * v j - (kDot k v / (waveNormSq k : ℂ)) * ((k j : ℂ) * (k j : ℂ))) := by
            change (∑ j : Fin 3, (k j : ℂ) * (v j - (kDot k v / (waveNormSq k : ℂ)) * (k j : ℂ))) = _
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = kDot k v - (kDot k v / (waveNormSq k : ℂ)) * (∑ j : Fin 3, (k j : ℂ) * (k j : ℂ)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      _ = kDot k v - (kDot k v / (waveNormSq k : ℂ)) * (waveNormSq k : ℂ) := by rw [hnorm]
      _ = 0 := by rw [div_mul_cancel₀ _ hne, sub_self]

/-- On any vector `c` orthogonal to `k` (`k · c = 0`), the Leray projection drops out of `c · P_k(v)`. -/
theorem cDot_leray_of_incomp {k : WaveVec} {c : Vec3C} (hc : kDot k c = 0) (v : Vec3C) :
    cDot c (leray k v) = cDot c v := by
  calc
    cDot c (leray k v)
      = ∑ j : Fin 3, (c j * v j - (kDot k v / (waveNormSq k : ℂ)) * ((k j : ℂ) * c j)) := by
          unfold cDot leray
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = cDot c v - (kDot k v / (waveNormSq k : ℂ)) * kDot k c := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    _ = cDot c v := by rw [hc, mul_zero, sub_zero]

/-- On any incompressible mode `c` (`k · c = 0`), `conj(c) · P_k(v) = conj(c) · v`. -/
theorem cDot_vecConj_leray_of_incomp {k : WaveVec} {c : Vec3C} (hc : kDot k c = 0) (v : Vec3C) :
    cDot (vecConj c) (leray k v) = cDot (vecConj c) v := by
  apply cDot_leray_of_incomp
  rw [← conj_kDot, hc, map_zero]

end VectorLemmas

/-! ### Section 1: Truncated Fourier Fields, Navier–Stokes Operators, and (I1) Closed Triangles -/

/-- A truncated Fourier velocity field `û : K → ℂ³`. -/
abbrev ModeField (T : Truncation) := T.K → Vec3C

/-- Incompressibility in Fourier space: `k · û(k) = 0` for every retained wavevector `k ∈ K`. -/
def IsIncomp (T : Truncation) (u : ModeField T) : Prop :=
  ∀ k : T.K, kDot k.1 (u k) = 0

/-- Reality condition in Fourier space: `û(-k) = conj(û(k))` for every retained wavevector `k ∈ K`. -/
def IsReal (T : Truncation) (u : ModeField T) : Prop :=
  ∀ k : T.K, u (T.neg k) = vecConj (u k)

/-- The finite-dimensional real vector space of truncated incompressible real velocity fields on `T`. -/
def SolenoidalRealSpace (T : Truncation) : Submodule ℝ (ModeField T) where
  carrier := { u | IsIncomp T u ∧ IsReal T u }
  zero_mem' := ⟨fun k => kDot_zero_right k.1, fun k => by simp⟩
  add_mem' := by
    rintro u v ⟨huI, huR⟩ ⟨hvI, hvR⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · simp only [Pi.add_apply, kDot_add_right, huI k, hvI k, add_zero]
    · simp only [Pi.add_apply, vecConj_add, huR k, hvR k]
  smul_mem' := by
    rintro r u ⟨huI, huR⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · simp only [Pi.smul_apply, kDot_rsmul, huI k, mul_zero]
    · simp only [Pi.smul_apply, vecConj_rsmul, huR k]

instance instFiniteDimensionalModeField (T : Truncation) :
    FiniteDimensional ℝ (ModeField T) :=
  inferInstance

instance instFiniteDimensionalSolenoidalRealSpace (T : Truncation) :
    FiniteDimensional ℝ (SolenoidalRealSpace T) :=
  inferInstance

/-- Raw (unprojected) quadratic advection sum over the truncation `T`:
    `∑_{p, q ∈ K, p + q = k} i (a(p) · q) b(q)`. -/
def advectRaw (T : Truncation) (a b : ModeField T) (k : T.K) : Vec3C :=
  ∑ p : T.K, ∑ q : T.K,
    if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (a p)) • b q else 0

/-- Quadratic Navier–Stokes nonlinearity in Fourier space:
    `N_k(a, b) = P_k (∑_{p, q ∈ K, p + q = k} i (a(p) · q) b(q))`. -/
noncomputable def navierQuad (T : Truncation) (a b : ModeField T) (k : T.K) : Vec3C :=
  leray k.1 (advectRaw T a b k)

/-- Viscous linear damping `-ν |k|² û(k)` in Fourier space. -/
noncomputable def viscousTerm (T : Truncation) (ν : ℝ) (u : ModeField T) (k : T.K) : Vec3C :=
  (-ν * (waveNormSq k.1 : ℝ)) • u k

lemma viscousTerm_eq_complex (T : Truncation) (ν : ℝ) (u : ModeField T) (k : T.K) :
    viscousTerm T ν u k = (-(ν : ℂ) * (waveNormSq k.1 : ℂ)) • u k := by
  ext j
  simp [viscousTerm, Complex.real_smul]

/-- The Navier–Stokes trilinear form `T(a, b, c) = ∑_{k ∈ K} conj(c(k)) · N_k(a, b)`. -/
noncomputable def triForm (T : Truncation) (a b c : ModeField T) : ℂ :=
  ∑ k : T.K, cDot (vecConj (c k)) (navierQuad T a b k)

/-- Symmetrized (polarized) Navier–Stokes trilinear form `(1/2)(T(a, b, c) + T(b, a, c))`. -/
noncomputable def symTriForm (T : Truncation) (a b c : ModeField T) : ℂ :=
  (1 / 2 : ℂ) * (triForm T a b c + triForm T b a c)

/-- The finite set of closed wavevector triads `(p, q, r) ∈ K³` satisfying `p + q + r = 0`. -/
def closedTriads (T : Truncation) : Finset (T.K × T.K × T.K) :=
  Finset.univ.filter (fun t => t.1.1 + t.2.1.1 + t.2.2.1 = 0)

/-- The finite set of mode pairs `(p, q) ∈ K²` coupling into wavevector `k` (`p + q = k`). -/
def couplingPairs (T : Truncation) (k : T.K) : Finset (T.K × T.K) :=
  Finset.univ.filter (fun pq => pq.1.1 + pq.2.1 = k.1)

/-- The Leray-projected quadratic term always produces an incompressible field. -/
theorem navierQuad_preserves_incomp (T : Truncation) (a b : ModeField T) :
    IsIncomp T (navierQuad T a b) :=
  fun k => leray_incomp k.1 _

/-- The quadratic Navier–Stokes term preserves the Fourier reality condition `û(-k) = conj(û(k))`. -/
theorem navierQuad_preserves_real (T : Truncation) {a b : ModeField T}
    (ha : IsReal T a) (hb : IsReal T b) :
    IsReal T (navierQuad T a b) := by
  intro k
  unfold navierQuad
  rw [Truncation.neg_val, leray_neg, vecConj_leray]
  congr 1
  unfold advectRaw
  rw [vecConj_sum]
  rw [← Equiv.sum_comp T.negEquiv]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [vecConj_sum]
  rw [← Equiv.sum_comp T.negEquiv]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (if -p.1 + -q.1 = -k.1 then (Complex.I * kDot (-q.1) (a (T.neg p))) • b (T.neg q) else 0) =
    vecConj (if p.1 + q.1 = k.1 then (Complex.I * kDot q.1 (a p)) • b q else 0)
  have hiff : (-p.1 + -q.1 = -k.1) ↔ (p.1 + q.1 = k.1) := by
    constructor <;> intro h
    · ext j
      have hj := congrFun h j
      simp only [Pi.add_apply, Pi.neg_apply] at hj
      simp only [Pi.add_apply]
      omega
    · rw [← h, neg_add_rev, add_comm]
  by_cases hpq : p.1 + q.1 = k.1
  · simp only [hiff.mpr hpq, hpq, ↓reduceIte, ha p, hb q, kDot_neg, vecConj_smul, map_mul,
      Complex.conj_I, conj_kDot]
    congr 1
    ring
  · simp only [mt hiff.mp hpq, hpq, ↓reduceIte, vecConj_zero]

/-- (I1, mode-coupling form) The quadratic interaction `N_k(a, b)` couples mode `k` exclusively
    to pairs `(p, q) ∈ K²` with `p + q = k`. -/
theorem navierQuad_eq_pair_sum (T : Truncation) (a b : ModeField T) (k : T.K) :
    navierQuad T a b k =
      ∑ pq ∈ couplingPairs T k,
        (Complex.I * kDot pq.2.1 (a pq.1)) • leray k.1 (b pq.2) := by
  unfold navierQuad advectRaw couplingPairs
  rw [leray_sum]
  simp_rw [leray_sum]
  rw [← Fintype.sum_prod_type', Finset.sum_filter]
  refine Finset.sum_congr rfl fun pq _ => ?_
  split_ifs
  · rw [leray_smul]
  · exact leray_zero k.1

/-- (I1, general trilinear form) The Navier–Stokes trilinear form
    `T(a, b, c) = ∑_k conj(c(k)) · N_k(a, b)` is a sum strictly over closed triads
    `(p, q, r) ∈ K³` with `p + q + r = 0`. -/
theorem triForm_eq_triad_sum (T : Truncation) (a b c : ModeField T) :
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
      rw [Truncation.neg_val, leray_neg, leray_sum, cDot_sum_right]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [leray_sum, cDot_sum_right]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hiff : (p.1 + q.1 = -r.1) ↔ (p.1 + q.1 + r.1 = 0) := by
        constructor <;> intro h
        · rw [h, neg_add_cancel]
        · exact eq_neg_of_add_eq_zero_left h
      by_cases h : p.1 + q.1 + r.1 = 0
      · simp only [hiff.mpr h, neg_add_cancel, ↓reduceIte, leray_smul, cDot_smul_right]
      · simp only [h, mt hiff.mp h, ↓reduceIte, leray_zero, cDot_zero_right]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  dsimp only [Truncation.negEquiv, Equiv.coe_fn_mk]
  rw [hstep, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]

/-- (I1, solenoidal real form) When `c` is incompressible and real, Leray projection drops out
    and `conj(c(-r)) = c(r)`, so `T(a, b, c)` takes the canonical closed-triad form
    `∑_{p+q+r=0} i (a(p) · q) (b(q) · c(r))`. -/
theorem triForm_eq_triad_sum_of_solenoidal_real (T : Truncation) (a b : ModeField T)
    {c : ModeField T} (hcI : IsIncomp T c) (hcR : IsReal T c) :
    triForm T a b c =
      ∑ t ∈ closedTriads T,
        Complex.I * kDot t.2.1.1 (a t.1) * cDot (b t.2.1) (c t.2.2) := by
  rw [triForm_eq_triad_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hcr : vecConj (c (T.neg t.2.2)) = c t.2.2 := by
    rw [hcR t.2.2, vecConj_vecConj]
  rw [hcr, cDot_leray_of_incomp (hcI t.2.2), cDot_comm]

/-- For real fields `a, b, c`, the trilinear form `T(a, b, c)` is real-valued. -/
theorem triForm_isReal (T : Truncation) {a b c : ModeField T}
    (ha : IsReal T a) (hb : IsReal T b) (hc : IsReal T c) :
    starRingEnd ℂ (triForm T a b c) = triForm T a b c := by
  have hN : IsReal T (navierQuad T a b) := navierQuad_preserves_real T ha hb
  unfold triForm
  rw [map_sum, ← Equiv.sum_comp T.negEquiv]
  refine Finset.sum_congr rfl fun k _ => ?_
  change starRingEnd ℂ (cDot (vecConj (c (T.neg k))) (navierQuad T a b (T.neg k))) =
    cDot (vecConj (c k)) (navierQuad T a b k)
  rw [conj_cDot, hc k, hN k, vecConj_vecConj, vecConj_vecConj]

lemma triForm_im_zero (T : Truncation) {a b c : ModeField T}
    (ha : IsReal T a) (hb : IsReal T b) (hc : IsReal T c) :
    (triForm T a b c).im = 0 := by
  have h := triForm_isReal T ha hb hc
  exact Complex.conj_eq_iff_im.mp h

/-- Skew-symmetry in the last two slots on solenoidal real fields:
    `T(a, b, c) = -T(a, c, b)`. -/
theorem triForm_skew_last_two (T : Truncation) {a b c : ModeField T}
    (haI : IsIncomp T a) (hbI : IsIncomp T b) (hbR : IsReal T b)
    (hcI : IsIncomp T c) (hcR : IsReal T c) :
    triForm T a b c = -triForm T a c b := by
  rw [triForm_eq_triad_sum_of_solenoidal_real T a b hcI hcR,
    triForm_eq_triad_sum_of_solenoidal_real T a c hbI hbR]
  unfold closedTriads
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
  let swap : (T.K × T.K × T.K) ≃ (T.K × T.K × T.K) :=
    { toFun := fun t => (t.1, t.2.2, t.2.1)
      invFun := fun t => (t.1, t.2.2, t.2.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← Equiv.sum_comp swap]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (if t.1.1 + t.2.2.1 + t.2.1.1 = 0 then
      Complex.I * kDot t.2.2.1 (a t.1) * cDot (b t.2.2) (c t.2.1)
    else 0) =
    -(if t.1.1 + t.2.1.1 + t.2.2.1 = 0 then
      Complex.I * kDot t.2.1.1 (a t.1) * cDot (c t.2.1) (b t.2.2)
    else 0)
  have hiff : (t.1.1 + t.2.2.1 + t.2.1.1 = 0) ↔ (t.1.1 + t.2.1.1 + t.2.2.1 = 0) := by
    rw [add_right_comm]
  by_cases h : t.1.1 + t.2.1.1 + t.2.2.1 = 0
  · simp only [h, hiff.mpr h, ↓reduceIte]
    have hq : t.2.2.1 = -(t.1.1 + t.2.1.1) := eq_neg_of_add_eq_zero_right h
    have hdot : kDot t.2.2.1 (a t.1) = -kDot t.2.1.1 (a t.1) := by
      rw [hq, kDot_neg, kDot_add_left, haI t.1, zero_add]
    rw [hdot, cDot_comm (b t.2.2) (c t.2.1)]
    ring
  · simp only [h, mt hiff.mp h, ↓reduceIte, neg_zero]

/-- Inviscid energy conservation on the truncated system: for solenoidal real `a, u`,
    the closed-triad energy-transfer form `T(a, u, u)` vanishes identically (in particular
    `B(u, u, u) = T(u, u, u) = 0`). -/
theorem energy_conservation (T : Truncation) {a u : ModeField T}
    (haI : IsIncomp T a) (huI : IsIncomp T u) (huR : IsReal T u) :
    triForm T a u u = 0 := by
  have h := triForm_skew_last_two T haI huI huR huI huR
  have h2 : triForm T a u u + triForm T a u u = 0 := by
    calc
      triForm T a u u + triForm T a u u = -triForm T a u u + triForm T a u u := by rw [← h]
      _ = 0 := neg_add_cancel _
  have h2' : (2 : ℂ) * triForm T a u u = 0 := by
    rw [two_mul]; exact h2
  exact (mul_eq_zero.mp h2').resolve_left (by norm_num)

/-! ### Section 2: (I2) Spatial Translations as Clock Shifts & Connection to the Clock Theorem -/

/-- Fourier translation phase factor `e^{i k · s}` for wavevector `k ∈ ℤ³` and spatial shift
    `s ∈ ℝ³`. -/
noncomputable def phaseFactor (k : WaveVec) (s : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (kDotReal k s : ℂ))

/-- Spatial translation by `s ∈ ℝ³` acting on truncated Fourier modes:
    `û(k) ↦ e^{i k · s} û(k)`. -/
noncomputable def translate (T : Truncation) (s : Fin 3 → ℝ) (u : ModeField T) : ModeField T :=
  fun k => phaseFactor k.1 s • u k

lemma phaseFactor_zero (s : Fin 3 → ℝ) : phaseFactor 0 s = 1 := by
  simp [phaseFactor, kDotReal_zero]

lemma phaseFactor_zero_shift (k : WaveVec) : phaseFactor k 0 = 1 := by
  simp [phaseFactor, kDotReal]

lemma phaseFactor_ne_zero (k : WaveVec) (s : Fin 3 → ℝ) : phaseFactor k s ≠ 0 :=
  Complex.exp_ne_zero _

lemma phaseFactor_add (p q : WaveVec) (s : Fin 3 → ℝ) :
    phaseFactor (p + q) s = phaseFactor p s * phaseFactor q s := by
  unfold phaseFactor
  rw [kDotReal_add, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma phaseFactor_neg (k : WaveVec) (s : Fin 3 → ℝ) :
    phaseFactor (-k) s = (phaseFactor k s)⁻¹ := by
  unfold phaseFactor
  rw [kDotReal_neg, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma phaseFactor_neg_eq_conj (k : WaveVec) (s : Fin 3 → ℝ) :
    phaseFactor (-k) s = starRingEnd ℂ (phaseFactor k s) := by
  unfold phaseFactor
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    kDotReal_neg, Complex.ofReal_neg]
  congr 1
  ring

lemma phaseFactor_sub (p q : WaveVec) (s : Fin 3 → ℝ) :
    phaseFactor (p - q) s = phaseFactor p s / phaseFactor q s := by
  rw [sub_eq_add_neg, phaseFactor_add, phaseFactor_neg, div_eq_mul_inv]

lemma phaseFactor_add_shift (k : WaveVec) (s₁ s₂ : Fin 3 → ℝ) :
    phaseFactor k (s₁ + s₂) = phaseFactor k s₁ * phaseFactor k s₂ := by
  unfold phaseFactor
  rw [kDotReal_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma translate_zero (T : Truncation) (u : ModeField T) :
    translate T 0 u = u := by
  ext k j
  simp [translate, phaseFactor_zero_shift]

lemma translate_add (T : Truncation) (s₁ s₂ : Fin 3 → ℝ) (u : ModeField T) :
    translate T (s₁ + s₂) u = translate T s₁ (translate T s₂ u) := by
  ext k j
  simp [translate, phaseFactor_add_shift, mul_assoc]

lemma translate_preserves_incomp (T : Truncation) (s : Fin 3 → ℝ) {u : ModeField T}
    (hu : IsIncomp T u) : IsIncomp T (translate T s u) := by
  intro k
  simp [translate, kDot_smul, hu k]

lemma translate_preserves_real (T : Truncation) (s : Fin 3 → ℝ) {u : ModeField T}
    (hu : IsReal T u) : IsReal T (translate T s u) := by
  intro k
  simp [translate, vecConj_smul, hu k, phaseFactor_neg_eq_conj]

/-- (I2, triad phase cancellation) Whenever `p + q + r = 0`, the three translation phase
    factors multiply to `e^{i (p + q + r) · s} = 1`. -/
theorem phaseFactor_triad_eq_one {p q r : WaveVec} (h : p + q + r = 0) (s : Fin 3 → ℝ) :
    phaseFactor p s * phaseFactor q s * phaseFactor r s = 1 := by
  rw [← phaseFactor_add, ← phaseFactor_add, h, phaseFactor_zero]

/-- (I2, per-triad invariance) Every closed-triad summand (`p + q + r = 0`) of the
    Navier–Stokes trilinear form is invariant under every spatial translation `s ∈ ℝ³`. -/
theorem triadTerm_translate_invariant (T : Truncation) (a b c : ModeField T)
    {p q r : T.K} (hpqr : p.1 + q.1 + r.1 = 0) (s : Fin 3 → ℝ) :
    Complex.I * kDot q.1 (translate T s a p) *
      cDot (vecConj (translate T s c (T.neg r))) (leray r.1 (translate T s b q)) =
    Complex.I * kDot q.1 (a p) *
      cDot (vecConj (c (T.neg r))) (leray r.1 (b q)) := by
  simp only [translate, kDot_smul, leray_smul, vecConj_smul, cDot_smul_left, cDot_smul_right,
    Truncation.neg_val]
  have hconj : starRingEnd ℂ (phaseFactor (-r.1) s) = phaseFactor r.1 s := by
    rw [phaseFactor_neg_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hconj]
  have h1 : phaseFactor p.1 s * phaseFactor q.1 s * phaseFactor r.1 s = 1 :=
    phaseFactor_triad_eq_one hpqr s
  calc
    Complex.I * (phaseFactor p.1 s * kDot q.1 (a p)) *
      (phaseFactor q.1 s * (phaseFactor r.1 s *
        cDot (vecConj (c (T.neg r))) (leray r.1 (b q))))
      = (phaseFactor p.1 s * phaseFactor q.1 s * phaseFactor r.1 s) *
          (Complex.I * kDot q.1 (a p) *
            cDot (vecConj (c (T.neg r))) (leray r.1 (b q))) := by ring
    _ = Complex.I * kDot q.1 (a p) *
          cDot (vecConj (c (T.neg r))) (leray r.1 (b q)) := by rw [h1, one_mul]

/-- The quadratic Navier–Stokes operator is translation-equivariant. -/
theorem navierQuad_translate_equivariant (T : Truncation) (s : Fin 3 → ℝ) (a b : ModeField T) :
    navierQuad T (translate T s a) (translate T s b) = translate T s (navierQuad T a b) := by
  ext k j
  simp only [navierQuad_eq_pair_sum, translate, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    kDot_smul, leray_smul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  have hsum : pq.1.1 + pq.2.1 = k.1 := (Finset.mem_filter.mp hpq).2
  have hph : phaseFactor pq.1.1 s * phaseFactor pq.2.1 s = phaseFactor k.1 s := by
    rw [← phaseFactor_add, hsum]
  calc
    Complex.I * (phaseFactor pq.1.1 s * kDot pq.2.1 (a pq.1)) *
        (phaseFactor pq.2.1 s * leray k.1 (b pq.2) j)
      = (phaseFactor pq.1.1 s * phaseFactor pq.2.1 s) *
          (Complex.I * kDot pq.2.1 (a pq.1) * leray k.1 (b pq.2) j) := by ring
    _ = phaseFactor k.1 s *
          (Complex.I * kDot pq.2.1 (a pq.1) * leray k.1 (b pq.2) j) := by rw [hph]

/-- (I2) The Navier–Stokes trilinear form `T(a, b, c)` is invariant under every spatial
    translation `s ∈ ℝ³`. -/
theorem triForm_translate_invariant (T : Truncation) (s : Fin 3 → ℝ) (a b c : ModeField T) :
    triForm T (translate T s a) (translate T s b) (translate T s c) = triForm T a b c := by
  rw [triForm_eq_triad_sum, triForm_eq_triad_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  exact triadTerm_translate_invariant T a b c (Finset.mem_filter.mp ht).2 s

/-- The symmetrized Navier–Stokes trilinear form is invariant under every spatial translation. -/
theorem symTriForm_translate_invariant (T : Truncation) (s : Fin 3 → ℝ) (a b c : ModeField T) :
    symTriForm T (translate T s a) (translate T s b) (translate T s c) =
      symTriForm T a b c := by
  unfold symTriForm
  rw [triForm_translate_invariant, triForm_translate_invariant]

/-- Existence of a half-period shift `s ∈ ℝ³` giving `e^{i w · s} = -1` for any nonzero
    wavevector `w ≠ 0`. -/
theorem exists_shift_phaseFactor_eq_neg_one {w : WaveVec} (hw : w ≠ 0) :
    ∃ s : Fin 3 → ℝ, phaseFactor w s = -1 := by
  have hne : ∃ j₀ : Fin 3, w j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  rcases hne with ⟨j₀, hj₀⟩
  have hj₀R : (w j₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
  refine ⟨Pi.single j₀ (Real.pi / (w j₀ : ℝ)), ?_⟩
  have hdot : kDotReal w (Pi.single j₀ (Real.pi / (w j₀ : ℝ))) = Real.pi := by
    unfold kDotReal
    rw [Finset.sum_eq_single j₀]
    · simp only [Pi.single_eq_same]
      exact mul_div_cancel₀ Real.pi hj₀R
    · intro j _ hjj
      simp [Pi.single_eq_of_ne hjj]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  unfold phaseFactor
  rw [hdot, mul_comm]
  exact Complex.exp_pi_mul_I

/-- (I2, character non-degeneracy) A translation phase factor `e^{i w · s}` equals `1` for all
    spatial shifts `s ∈ ℝ³` if and only if the total wavevector vanishes (`w = 0`). -/
theorem phaseFactor_all_eq_one_iff (w : WaveVec) :
    (∀ s : Fin 3 → ℝ, phaseFactor w s = 1) ↔ w = 0 := by
  constructor
  · intro hall
    by_contra hw
    obtain ⟨s, hs⟩ := exists_shift_phaseFactor_eq_neg_one hw
    have h1 := hall s
    rw [hs] at h1
    norm_num at h1
  · rintro rfl s
    exact phaseFactor_zero s

/-- (I2, single-mode non-invariance) Any nonzero mode amplitude `û(k) ≠ 0` at a nonzero
    wavevector `k ≠ 0` is changed by some spatial translation `s ∈ ℝ³`. -/
theorem single_mode_not_translate_invariant (T : Truncation) (u : ModeField T) (k : T.K)
    (hk : k.1 ≠ 0) (huk : u k ≠ 0) :
    ∃ s : Fin 3 → ℝ, translate T s u k ≠ u k := by
  obtain ⟨s, hs⟩ := exists_shift_phaseFactor_eq_neg_one hk
  refine ⟨s, ?_⟩
  intro heq
  have hneg : -u k = u k := by
    simpa [translate, hs] using heq
  have h2 : (2 : ℂ) • u k = 0 := by
    ext j
    have hj := congrFun hneg j
    simp only [Pi.neg_apply] at hj
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -hj
  apply huk
  ext j
  have hj := congrFun h2 j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_left (by norm_num)

/-- (I2, pair-term non-invariance) Any nonzero pair term at `(p, q)` with `p + q ≠ 0` is
    not invariant under spatial translations. -/
theorem pair_term_not_translate_invariant {p q : WaveVec} (hpq : p + q ≠ 0)
    {c : ℂ} (hc : c ≠ 0) :
    ∃ s : Fin 3 → ℝ, (phaseFactor p s * phaseFactor q s) * c ≠ c := by
  obtain ⟨s, hs⟩ := exists_shift_phaseFactor_eq_neg_one hpq
  refine ⟨s, ?_⟩
  rw [← phaseFactor_add, hs]
  intro heq
  apply hc
  linear_combination -(heq / 2)

/-- (I2, exact closed-triangle criterion — Clock Theorem correspondence)
    A nonzero cubic mode monomial `c` at wavevectors `(p, q, r)` is invariant under all
    spatial translations `s ∈ ℝ³` if and only if `(p, q, r)` forms a closed triangle
    `p + q + r = 0`. -/
theorem triad_monomial_invariant_iff (p q r : WaveVec) {c : ℂ} (hc : c ≠ 0) :
    (∀ s : Fin 3 → ℝ, (phaseFactor p s * phaseFactor q s * phaseFactor r s) * c = c) ↔
      p + q + r = 0 := by
  have hph : ∀ s : Fin 3 → ℝ,
      phaseFactor p s * phaseFactor q s * phaseFactor r s = phaseFactor (p + q + r) s := by
    intro s
    rw [phaseFactor_add, phaseFactor_add]
  simp_rw [hph]
  constructor
  · intro hall
    refine (phaseFactor_all_eq_one_iff (p + q + r)).mp fun s => ?_
    exact mul_right_cancel₀ hc (by simpa [one_mul] using hall s)
  · intro hzero s
    rw [hzero, phaseFactor_zero, one_mul]

/-- Fourier translation acting on a pair array indexed by wavevectors `k : Fin n → WaveVec`
    via wavevector differences `k_i - k_j`: `X_{ij} ↦ e^{i (k_i - k_j) · s} X_{ij}`. -/
noncomputable def pairTranslate {n : ℕ} (k : Fin n → WaveVec) (s : Fin 3 → ℝ)
    (X : Fin n → Fin n → ℂ) : Fin n → Fin n → ℂ :=
  fun i j => phaseFactor (k i - k j) s * X i j

/-- (I2, bridge to `Whole.ClockEquiv`) Spatial translation on Fourier-difference pair arrays
    is an instance of the Clock Theorem gauge action `Whole.ClockEquiv` from
    `Whole/Objections.lean`, with per-part clock factors `u_i = e^{i k_i · s}`. -/
theorem pairTranslate_clockEquiv {n : ℕ} (k : Fin n → WaveVec) (s : Fin 3 → ℝ)
    (X : Fin n → Fin n → ℂ) :
    Whole.ClockEquiv X (pairTranslate k s X) := by
  refine ⟨fun i => phaseFactor (k i) s, fun i => phaseFactor_ne_zero (k i) s, fun i j => ?_⟩
  unfold pairTranslate
  rw [phaseFactor_sub]
  ring

/-- (I2, Clock Theorem closed-triangle invariants) Every closed triangle product
    `X_{ab} X_{bc} X_{ca}` of Fourier-difference entries is invariant under `pairTranslate`,
    reflecting the closed-triad identity `(k_a - k_b) + (k_b - k_c) + (k_c - k_a) = 0`. -/
theorem pairTranslate_triangle_invariant {n : ℕ} (k : Fin n → WaveVec) (s : Fin 3 → ℝ)
    (X : Fin n → Fin n → ℂ) (a b c : Fin n) :
    pairTranslate k s X a b * pairTranslate k s X b c * pairTranslate k s X c a =
      X a b * X b c * X c a := by
  have hsum : (k a - k b) + (k b - k c) + (k c - k a) = 0 := by
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    ring
  have h1 := phaseFactor_triad_eq_one hsum s
  unfold pairTranslate
  calc
    phaseFactor (k a - k b) s * X a b *
        (phaseFactor (k b - k c) s * X b c) *
        (phaseFactor (k c - k a) s * X c a)
      = (phaseFactor (k a - k b) s * phaseFactor (k b - k c) s * phaseFactor (k c - k a) s) *
          (X a b * X b c * X c a) := by ring
    _ = X a b * X b c * X c a := by rw [h1, one_mul]

/-! ### Section 3: (I3) Linear Viscous Damping Does Not Touch the Quadratic / Trilinear Law -/

/-- The quadratic Navier–Stokes nonlinearity packaged as an `ℝ`-bilinear map on `ModeField T`. -/
noncomputable def navierBilin (T : Truncation) :
    ModeField T →ₗ[ℝ] ModeField T →ₗ[ℝ] ModeField T where
  toFun a :=
    { toFun := fun b => navierQuad T a b
      map_add' := fun b₁ b₂ => by
        ext k j
        simp only [navierQuad_eq_pair_sum, Pi.add_apply, leray_add, smul_add,
          Finset.sum_add_distrib, Finset.sum_apply]
      map_smul' := fun r b => by
        ext k j
        have hr : ∀ q : T.K, (r • b) q = (r : ℂ) • b q := fun q => by
          ext m; simp [Complex.real_smul]
        simp only [navierQuad_eq_pair_sum, hr, leray_smul, smul_smul, RingHom.id_apply,
          Pi.smul_apply, Finset.sum_apply, Complex.real_smul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun pq _ => ?_
        ring }
  map_add' a₁ a₂ := by
    apply LinearMap.ext
    intro b
    ext k j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      navierQuad_eq_pair_sum, kDot_add_right, mul_add, add_smul, Finset.sum_add_distrib,
      Finset.sum_apply]
  map_smul' r a := by
    apply LinearMap.ext
    intro b
    ext k j
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, navierQuad_eq_pair_sum, kDot_rsmul, Finset.sum_apply,
      Complex.real_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun pq _ => ?_
    ring

/-- The quadratic Navier–Stokes nonlinearity restricted to the finite-dimensional real space
    `SolenoidalRealSpace T` of incompressible real fields. -/
noncomputable def navierSolenoidalBilin (T : Truncation) :
    SolenoidalRealSpace T →ₗ[ℝ] SolenoidalRealSpace T →ₗ[ℝ] SolenoidalRealSpace T where
  toFun a :=
    { toFun := fun b =>
        ⟨navierQuad T a.1 b.1,
          navierQuad_preserves_incomp T a.1 b.1,
          navierQuad_preserves_real T a.2.2 b.2.2⟩
      map_add' := fun b₁ b₂ => by
        apply Subtype.ext
        exact (navierBilin T a.1).map_add b₁.1 b₂.1
      map_smul' := fun r b => by
        apply Subtype.ext
        exact (navierBilin T a.1).map_smul r b.1 }
  map_add' a₁ a₂ := by
    ext b k j
    have h := congrFun (congrFun (congrArg (fun f => f b.1) ((navierBilin T).map_add a₁.1 a₂.1)) k) j
    exact h
  map_smul' r a := by
    ext b k j
    have h := congrFun (congrFun (congrArg (fun f => f b.1) ((navierBilin T).map_smul r a.1)) k) j
    exact h

lemma viscousTerm_preserves_incomp (T : Truncation) (ν : ℝ) {u : ModeField T}
    (hu : IsIncomp T u) : IsIncomp T (viscousTerm T ν u) := by
  intro k
  rw [viscousTerm, kDot_rsmul, hu k, mul_zero]

lemma viscousTerm_preserves_real (T : Truncation) (ν : ℝ) {u : ModeField T}
    (hu : IsReal T u) : IsReal T (viscousTerm T ν u) := by
  intro k
  rw [viscousTerm, viscousTerm, Truncation.neg_val, waveNormSq_neg, vecConj_rsmul, hu k]

/-- The viscous damping operator `u ↦ -ν |k|² u(k)` as an `ℝ`-linear endomorphism of
    `SolenoidalRealSpace T`. -/
noncomputable def viscLin (T : Truncation) (ν : ℝ) :
    SolenoidalRealSpace T →ₗ[ℝ] SolenoidalRealSpace T where
  toFun u :=
    ⟨viscousTerm T ν u.1,
      viscousTerm_preserves_incomp T ν u.2.1,
      viscousTerm_preserves_real T ν u.2.2⟩
  map_add' u₁ u₂ := by
    ext k j
    simp [viscousTerm, smul_add]
  map_smul' r u := by
    ext k j
    simp [viscousTerm, Complex.real_smul]
    ring

/-- Full truncated Navier–Stokes right-hand side `F_ν(u) = N(u, u) - ν |k|² u` on
    `SolenoidalRealSpace T`, expressed directly via `Whole.quadPlusLinear`. -/
noncomputable def navierStokesRHS (T : Truncation) (ν : ℝ) :
    SolenoidalRealSpace T → SolenoidalRealSpace T :=
  Whole.quadPlusLinear (navierSolenoidalBilin T) (viscLin T ν)

/-- (I3, polarisation via `Whole/Objections.lean`) Polarising the full viscous Navier–Stokes
    right-hand side `F_ν(u) = N(u, u) - ν |k|² u` recovers `N(a, b) + N(b, a)`, with zero
    contribution from viscosity `ν`. -/
theorem navierStokes_polarize_eq (T : Truncation) (ν : ℝ)
    (a b : SolenoidalRealSpace T) :
    Whole.polarize (navierStokesRHS T ν) a b =
      navierSolenoidalBilin T a b + navierSolenoidalBilin T b a :=
  Whole.polarize_quadPlusLinear (navierSolenoidalBilin T) (viscLin T ν) a b

/-- (I3, viscosity independence of the symmetric bilinear law) For any two viscosities
    `ν₁, ν₂ ∈ ℝ` (in particular viscous Navier–Stokes `ν > 0` vs. inviscid Euler `ν = 0`),
    the symmetric bilinear part recovered by polarisation is identical. -/
theorem navierStokes_symBilinear_indep_viscosity (T : Truncation) (ν₁ ν₂ : ℝ) :
    Whole.symBilinearOfQuad (navierSolenoidalBilin T) (viscLin T ν₁) =
      Whole.symBilinearOfQuad (navierSolenoidalBilin T) (viscLin T ν₂) :=
  Whole.symBilinearOfQuad_indep_linear (navierSolenoidalBilin T) (viscLin T ν₁) (viscLin T ν₂)

/-- (I3, tensor & invariant independence via `Whole.symTensor_indep_linear`) Both the lifted
    bilinear tensor and every invariant of the symmetric bilinear part (tensor rank, border
    rank, excess, and all separating-test slices) are strictly independent of viscosity `ν`. -/
theorem navierStokes_symTensor_indep_viscosity (T : Truncation) (ν₁ ν₂ : ℝ) :
    TensorProduct.lift (Whole.symBilinearOfQuad (navierSolenoidalBilin T) (viscLin T ν₁)) =
      TensorProduct.lift (Whole.symBilinearOfQuad (navierSolenoidalBilin T) (viscLin T ν₂)) ∧
    ∀ {α : Type*}
      (inv : (SolenoidalRealSpace T →ₗ[ℝ] SolenoidalRealSpace T →ₗ[ℝ] SolenoidalRealSpace T) → α),
      inv (Whole.symBilinearOfQuad (navierSolenoidalBilin T) (viscLin T ν₁)) =
        inv (Whole.symBilinearOfQuad (navierSolenoidalBilin T) (viscLin T ν₂)) :=
  Whole.symTensor_indep_linear (navierSolenoidalBilin T) (viscLin T ν₁) (viscLin T ν₂)

/-- (I3, trilinear pairing form) Pairing `Whole.symBilinearOfQuad` of the viscous
    Navier–Stokes RHS with any test field `c` yields `symTriForm T a b c`, independently of `ν`. -/
theorem symTriForm_eq_symBilinearOfQuad (T : Truncation) (ν : ℝ)
    (a b c : SolenoidalRealSpace T) :
    symTriForm T a.1 b.1 c.1 =
      ∑ k : T.K,
        cDot (vecConj (c.1 k))
          ((Whole.symBilinearOfQuad (navierSolenoidalBilin T) (viscLin T ν) a b).1 k) := by
  rw [Whole.symBilinearOfQuad_eq]
  unfold symTriForm triForm Whole.symBilinear
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower, Submodule.coe_add,
    Pi.smul_apply, Pi.add_apply]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hr : ((1 / 2 : ℝ) • (navierQuad T a.1 b.1 k + navierQuad T b.1 a.1 k) : Vec3C) =
      (1 / 2 : ℂ) • (navierQuad T a.1 b.1 k + navierQuad T b.1 a.1 k) := by
    ext j
    simp [Complex.real_smul]
    ring
  change (1 / 2 : ℂ) * (cDot (vecConj (c.1 k)) (navierQuad T a.1 b.1 k) +
      cDot (vecConj (c.1 k)) (navierQuad T b.1 a.1 k)) =
    cDot (vecConj (c.1 k)) ((1 / 2 : ℝ) • (navierQuad T a.1 b.1 k + navierQuad T b.1 a.1 k))
  rw [hr, cDot_smul_right, cDot_add_right]

/-- (I3, direct scalar polarisation) Polarising the scalar pairing
    `u ↦ ∑_k conj(c(k)) · (N_k(u, u) - ν |k|² u(k))` yields `T(a, b, c) + T(b, a, c)`,
    completely independent of viscosity `ν`. -/
theorem navierStokes_trilinear_polarize_indep_viscosity (T : Truncation) (ν : ℝ)
    (a b c : SolenoidalRealSpace T) :
    let F : SolenoidalRealSpace T → ℂ :=
      fun u => ∑ k : T.K, cDot (vecConj (c.1 k)) ((navierStokesRHS T ν u).1 k)
    F (a + b) - F a - F b = triForm T a.1 b.1 c.1 + triForm T b.1 a.1 c.1 := by
  intro F
  have hpol : ∀ k : T.K,
      (navierStokesRHS T ν (a + b)).1 k - (navierStokesRHS T ν a).1 k -
        (navierStokesRHS T ν b).1 k =
      navierQuad T a.1 b.1 k + navierQuad T b.1 a.1 k := by
    intro k
    have h := congrFun (congrArg Subtype.val (navierStokes_polarize_eq T ν a b)) k
    simpa [Whole.polarize, navierSolenoidalBilin] using h
  unfold F triForm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hlin : cDot (vecConj (c.1 k)) ((navierStokesRHS T ν (a + b)).1 k) -
      cDot (vecConj (c.1 k)) ((navierStokesRHS T ν a).1 k) -
      cDot (vecConj (c.1 k)) ((navierStokesRHS T ν b).1 k) =
      cDot (vecConj (c.1 k))
        ((navierStokesRHS T ν (a + b)).1 k - (navierStokesRHS T ν a).1 k -
          (navierStokesRHS T ν b).1 k) := by
    simp [cDot, mul_sub, Finset.sum_sub_distrib]
  rw [hlin, hpol k, cDot_add_right]

/-! ### Section 4: (I4) Spatial-Translation Invariance and Fourier-Phase Recovery -/

/-- Translation equivalence of instantaneous Fourier velocity fields: `v` is obtained from `u`
    by a spatial translation `s ∈ ℝ³`. -/
def TransEquiv (T : Truncation) (u v : ModeField T) : Prop :=
  ∃ s : Fin 3 → ℝ, v = translate T s u

lemma transEquiv_refl (T : Truncation) (u : ModeField T) : TransEquiv T u u :=
  ⟨0, (translate_zero T u).symm⟩

lemma transEquiv_symm (T : Truncation) {u v : ModeField T} (h : TransEquiv T u v) :
    TransEquiv T v u := by
  rcases h with ⟨s, rfl⟩
  refine ⟨-s, ?_⟩
  rw [← translate_add, neg_add_cancel, translate_zero]

lemma transEquiv_trans (T : Truncation) {u v w : ModeField T}
    (h1 : TransEquiv T u v) (h2 : TransEquiv T v w) : TransEquiv T u w := by
  rcases h1 with ⟨s₁, rfl⟩
  rcases h2 with ⟨s₂, rfl⟩
  exact ⟨s₂ + s₁, (translate_add T s₂ s₁ u).symm⟩

/-- A record on instantaneous velocity fields that is invariant under changes of spatial origin. -/
def IsEqualTimeRecord (T : Truncation) {α : Type*} (f : ModeField T → α) : Prop :=
  ∀ (s : Fin 3 → ℝ) (u : ModeField T), f (translate T s u) = f u

theorem equalTimeRecord_of_transEquiv (T : Truncation) {α : Type*} {f : ModeField T → α}
    (hf : IsEqualTimeRecord T f) {u v : ModeField T} (h : TransEquiv T u v) :
    f v = f u := by
  rcases h with ⟨s, rfl⟩
  exact hf s u

/-- Every closed-triad cubic amplitude product `u(p)_{j₁} u(q)_{j₂} u(r)_{j₃}` with
    `p + q + r = 0` is an equal-time translation-invariant record. -/
theorem triadProduct_isEqualTimeRecord (T : Truncation) {p q r : T.K}
    (hpqr : p.1 + q.1 + r.1 = 0) (j₁ j₂ j₃ : Fin 3) :
    IsEqualTimeRecord T (fun u => u p j₁ * u q j₂ * u r j₃) := by
  intro s u
  simp only [translate, Pi.smul_apply, smul_eq_mul]
  have h1 := phaseFactor_triad_eq_one hpqr s
  calc
    phaseFactor p.1 s * u p j₁ * (phaseFactor q.1 s * u q j₂) *
        (phaseFactor r.1 s * u r j₃)
      = (phaseFactor p.1 s * phaseFactor q.1 s * phaseFactor r.1 s) *
          (u p j₁ * u q j₂ * u r j₃) := by ring
    _ = u p j₁ * u q j₂ * u r j₃ := by rw [h1, one_mul]

/-- The diagonal trilinear form `u ↦ T(u, u, u)` is an equal-time translation-invariant record. -/
theorem triForm_diag_isEqualTimeRecord (T : Truncation) :
    IsEqualTimeRecord T (fun u => triForm T u u u) :=
  fun s u => triForm_translate_invariant T s u u u

/-- (I4, analogue of `Whole.clockEquiv_entry_not_invariant` for a single Fourier mode)
    For any solenoidal real field `u` and any nonzero mode `k` with `u k ≠ 0`, there is a
    translation-equivalent solenoidal real field `v` that agrees with `u` on every
    translation-invariant equal-time record (including every closed-triad product and
    `triForm`), yet has a different mode value `v k ≠ u k`. -/
theorem fourier_phase_not_invariant (T : Truncation) {u : ModeField T}
    (huI : IsIncomp T u) (huR : IsReal T u) (k : T.K) (hk : k.1 ≠ 0) (huk : u k ≠ 0) :
    ∃ v : ModeField T,
      IsIncomp T v ∧ IsReal T v ∧ TransEquiv T u v ∧
      (∀ (p q r : T.K), p.1 + q.1 + r.1 = 0 → ∀ j₁ j₂ j₃ : Fin 3,
        v p j₁ * v q j₂ * v r j₃ = u p j₁ * u q j₂ * u r j₃) ∧
      v k ≠ u k := by
  obtain ⟨s, hne⟩ := single_mode_not_translate_invariant T u k hk huk
  refine ⟨translate T s u,
    translate_preserves_incomp T s huI,
    translate_preserves_real T s huR,
    ⟨s, rfl⟩,
    fun p q r hpqr j₁ j₂ j₃ => triadProduct_isEqualTimeRecord T hpqr j₁ j₂ j₃ s u,
    hne⟩

/-- Every nonzero wavevector `k ∈ ℤ³` admits a nonzero real perpendicular vector `e ∈ ℤ³`. -/
lemma exists_perp_vec {k : WaveVec} (_hk : k ≠ 0) :
    ∃ e : Vec3C, kDot k e = 0 ∧ vecConj e = e ∧ e ≠ 0 := by
  by_cases h0 : k 0 = 0
  · refine ⟨fun j => if j = 0 then 1 else 0, ?_, ?_, ?_⟩
    · simp [kDot, h0]
    · ext j; fin_cases j <;> simp [vecConj]
    · intro h
      have := congrFun h 0
      simp at this
  · refine ⟨fun j => if j = 0 then -(k 1 : ℂ) else if j = 1 then (k 0 : ℂ) else 0, ?_, ?_, ?_⟩
    · simp [kDot, Fin.sum_univ_three]
      ring
    · ext j; fin_cases j <;> simp [vecConj]
    · intro h
      have := congrFun h 1
      simp only [Fin.reduceEq, ↓reduceIte, Pi.zero_apply] at this
      exact h0 (Int.cast_eq_zero.mp this)

/-- For every nonzero wavevector `k ∈ T.K`, there exists a solenoidal real field `u` on `T`
    with `u k ≠ 0`. -/
theorem exists_solenoidal_real_ne_zero (T : Truncation) (k : T.K) (hk : k.1 ≠ 0) :
    ∃ u : ModeField T, IsIncomp T u ∧ IsReal T u ∧ u k ≠ 0 := by
  obtain ⟨e, heI, heR, he0⟩ := exists_perp_vec hk
  let u : ModeField T := fun m => if m = k ∨ m = T.neg k then e else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · intro m
    dsimp only [u]
    split_ifs with hm
    · rcases hm with rfl | rfl
      · exact heI
      · rw [Truncation.neg_val, kDot_neg, heI, neg_zero]
    · exact kDot_zero_right m.1
  · intro m
    dsimp only [u]
    have hiff : (T.neg m = k ∨ T.neg m = T.neg k) ↔ (m = k ∨ m = T.neg k) := by
      constructor
      · rintro (h | h)
        · right
          calc m = T.neg (T.neg m) := (T.neg_neg m).symm
            _ = T.neg k := by rw [h]
        · left
          calc m = T.neg (T.neg m) := (T.neg_neg m).symm
            _ = T.neg (T.neg k) := by rw [h]
            _ = k := T.neg_neg k
      · rintro (rfl | rfl)
        · right; rfl
        · left; exact T.neg_neg k
    by_cases hm : m = k ∨ m = T.neg k
    · simp only [hm, hiff.mpr hm, ↓reduceIte, heR]
    · simp only [hm, mt hiff.mp hm, ↓reduceIte, vecConj_zero]
  · simp [u, he0]

/-- (I4, impossibility of single-mode registration) No equal-time translation-invariant
    record `f : ModeField T → α` can determine the value (or phase) of any nonzero Fourier
    mode `u k` on solenoidal real fields. -/
theorem no_single_mode_registration (T : Truncation) {α : Type*} (f : ModeField T → α)
    (hf : IsEqualTimeRecord T f) (k : T.K) (hk : k.1 ≠ 0) :
    ¬ ∃ recover : α → Vec3C,
        ∀ u : ModeField T, IsIncomp T u → IsReal T u → recover (f u) = u k := by
  rintro ⟨recover, hrec⟩
  obtain ⟨u, huI, huR, huk⟩ := exists_solenoidal_real_ne_zero T k hk
  obtain ⟨v, hvI, hvR, htrans, _, hvk⟩ := fourier_phase_not_invariant T huI huR k hk huk
  have hfu : f v = f u := equalTimeRecord_of_transEquiv T hf htrans
  have h1 : recover (f u) = u k := hrec u huI huR
  have h2 : recover (f v) = v k := hrec v hvI hvR
  rw [hfu, h1] at h2
  exact hvk h2.symm

/-- Linear independence of two integer wavevectors `k₁, k₂ ∈ ℤ³` over `ℝ`, witnessed by a
    nonzero `2 × 2` minor `k₁ a * k₂ b - k₁ b * k₂ a ≠ 0`. -/
def WaveVecIndep (k₁ k₂ : WaveVec) : Prop :=
  ∃ a b : Fin 3, k₁ a * k₂ b - k₁ b * k₂ a ≠ 0

/-- Given two linearly independent wavevectors `k₁, k₂ ∈ ℤ³`, there exists a spatial shift
    `s ∈ ℝ³` that flips the phase of `k₁` (`e^{i k₁ · s} = -1`) while fixing the phase of
    `k₂` (`e^{i k₂ · s} = 1`). -/
theorem exists_shift_indep_phase_flip {k₁ k₂ : WaveVec} (hind : WaveVecIndep k₁ k₂) :
    ∃ s : Fin 3 → ℝ, phaseFactor k₁ s = -1 ∧ phaseFactor k₂ s = 1 := by
  rcases hind with ⟨a, b, hdetZ⟩
  have hab : a ≠ b := by
    intro h
    subst h
    exact hdetZ (sub_self _)
  let d : ℝ := (k₁ a : ℝ) * (k₂ b : ℝ) - (k₁ b : ℝ) * (k₂ a : ℝ)
  have hd : d ≠ 0 := by
    dsimp only [d]
    exact_mod_cast hdetZ
  let s : Fin 3 → ℝ :=
    fun j =>
      if j = a then Real.pi * (k₂ b : ℝ) / d
      else if j = b then -(Real.pi * (k₂ a : ℝ)) / d
      else 0
  have hsum : ∀ f : Fin 3 → ℝ,
      (∀ j, j ≠ a → j ≠ b → f j = 0) →
      ∑ j : Fin 3, f j = f a + f b := by
    intro f hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase a).erase b, f j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
      have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      exact hf j hja hjb
    rw [hrest, add_zero]
  have hdot1 : kDotReal k₁ s = Real.pi := by
    unfold kDotReal
    rw [hsum]
    · simp only [s, ↓reduceIte, hab.symm]
      field_simp [hd]
      dsimp only [d]
      ring
    · intro j hja hjb
      simp [s, hja, hjb]
  have hdot2 : kDotReal k₂ s = 0 := by
    unfold kDotReal
    rw [hsum]
    · simp only [s, ↓reduceIte, hab.symm]
      field_simp [hd]
      ring
    · intro j hja hjb
      simp [s, hja, hjb]
  refine ⟨s, ?_, ?_⟩
  · unfold phaseFactor
    rw [hdot1, mul_comm]
    exact Complex.exp_pi_mul_I
  · unfold phaseFactor
    rw [hdot2, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- (I4, two-independent-wavevectors phase non-invariance)
    When `T.K` contains two linearly independent wavevectors `k₁, k₂`, for any solenoidal
    real field `u` with `u k₁ ≠ 0`, there is a translation-equivalent solenoidal real field
    `v` that preserves every equal-time translation-invariant record and every closed-triad
    invariant AND fixes mode `k₂` (`v k₂ = u k₂`), yet changes mode `k₁` (`v k₁ ≠ u k₁`). -/
theorem fourier_indep_phase_not_invariant (T : Truncation) {u : ModeField T}
    (huI : IsIncomp T u) (huR : IsReal T u)
    {k₁ k₂ : T.K} (hind : WaveVecIndep k₁.1 k₂.1) (hu1 : u k₁ ≠ 0) :
    ∃ v : ModeField T,
      IsIncomp T v ∧ IsReal T v ∧ TransEquiv T u v ∧
      (∀ (p q r : T.K), p.1 + q.1 + r.1 = 0 → ∀ j₁ j₂ j₃ : Fin 3,
        v p j₁ * v q j₂ * v r j₃ = u p j₁ * u q j₂ * u r j₃) ∧
      v k₂ = u k₂ ∧ v k₁ ≠ u k₁ := by
  obtain ⟨s, hs1, hs2⟩ := exists_shift_indep_phase_flip hind
  refine ⟨translate T s u,
    translate_preserves_incomp T s huI,
    translate_preserves_real T s huR,
    ⟨s, rfl⟩,
    fun p q r hpqr j₁ j₂ j₃ => triadProduct_isEqualTimeRecord T hpqr j₁ j₂ j₃ s u,
    ?_, ?_⟩
  · simp [translate, hs2]
  · intro heq
    have hneg : -u k₁ = u k₁ := by
      simpa [translate, hs1] using heq
    apply hu1
    ext j
    have hj := congrFun hneg j
    simp only [Pi.neg_apply] at hj
    have h2 : (2 : ℂ) * u k₁ j = 0 := by linear_combination -hj
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ### Section 5: (I5) Concrete 3D Solenoidal Witness (`S ≠ 0`) & Arbitrary Galerkin Extensions -/

/-- The six wavevectors of the minimal 3D closed triad:
    `±(1, 0, 0)`, `±(0, 1, 0)`, `±(-1, -1, 0)`. -/
def k1p : WaveVec := ![1, 0, 0]
def k1m : WaveVec := ![-1, 0, 0]
def k2p : WaveVec := ![0, 1, 0]
def k2m : WaveVec := ![0, -1, 0]
def k3p : WaveVec := ![-1, -1, 0]
def k3m : WaveVec := ![1, 1, 0]

/-- Explicit 6-wavevector finite set `K_w ⊆ ℤ³` closed under negation. -/
def witnessK : Finset WaveVec := {k1p, k1m, k2p, k2m, k3p, k3m}

lemma neg_k1p : -k1p = k1m := by ext j; fin_cases j <;> rfl
lemma neg_k1m : -k1m = k1p := by ext j; fin_cases j <;> rfl
lemma neg_k2p : -k2p = k2m := by ext j; fin_cases j <;> rfl
lemma neg_k2m : -k2m = k2p := by ext j; fin_cases j <;> rfl
lemma neg_k3p : -k3p = k3m := by ext j; fin_cases j <;> rfl
lemma neg_k3m : -k3m = k3p := by ext j; fin_cases j <;> rfl

/-- The explicit 3D closed-triad truncation `witnessTrunc`. -/
def witnessTrunc : Truncation where
  K := witnessK
  neg_mem := by
    intro k hk
    simp only [witnessK, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · right; left; exact neg_k1p
    · left; exact neg_k1m
    · right; right; right; left; exact neg_k2p
    · right; right; left; exact neg_k2m
    · right; right; right; right; right; exact neg_k3p
    · right; right; right; right; left; exact neg_k3m

/-- `witnessTrunc` contains two linearly independent wavevectors `(1,0,0)` and `(0,1,0)`,
    so the phase non-invariance theorem (I4) applies directly to it. -/
theorem witnessTrunc_indep : WaveVecIndep k1p k2p :=
  ⟨0, 1, by norm_num [k1p, k2p]⟩

/-- Ambient total definitions on `WaveVec → Vec3C` of the five Gaussian-integer solenoidal
    real fields used to witness `S ≠ 0` on `witnessTrunc` and every larger truncation
    `T ⊇ witnessTrunc`.
    - `wBasisVal 0` (`e₀`): `(0, 1, 0)` at `±k₁`, `(1, -1, 0)` at `±k₃`.
    - `wBasisVal 1` (`e₁`): `(0, ∓i, 0)` at `±k₁`, `(0, 0, 1)` at `±k₃` (uses 3rd axis `z`).
    - `wProbeVal 0` (`p₀`): `(∓i, 0, 1)` at `±k₂`.
    - `wProbeVal 1` (`p₁`): `(∓i, 0, 0)` at `±k₂`.
    - `wProbeVal 2` (`p₂`): `(0, 0, ∓i)` at `±k₂`. -/
def wBasisVal : Fin 2 → WaveVec → Vec3C
  | 0, k =>
      if k = k1p ∨ k = k1m then ![0, 1, 0]
      else if k = k3p ∨ k = k3m then ![1, -1, 0]
      else 0
  | 1, k =>
      if k = k1p then ![0, -Complex.I, 0]
      else if k = k1m then ![0, Complex.I, 0]
      else if k = k3p ∨ k = k3m then ![0, 0, 1]
      else 0

def wProbeVal : Fin 3 → WaveVec → Vec3C
  | 0, k =>
      if k = k2p then ![-Complex.I, 0, 1]
      else if k = k2m then ![Complex.I, 0, 1]
      else 0
  | 1, k =>
      if k = k2p then ![-Complex.I, 0, 0]
      else if k = k2m then ![Complex.I, 0, 0]
      else 0
  | 2, k =>
      if k = k2p then ![0, 0, -Complex.I]
      else if k = k2m then ![0, 0, Complex.I]
      else 0

/-- Restrict an ambient `WaveVec → Vec3C` field to any truncation `T`. -/
def restrictField (T : Truncation) (f : WaveVec → Vec3C) : ModeField T :=
  fun k => f k.1

/-! Distinctness lemmas for the 6 witness wavevectors. -/
section WitnessDistinct
lemma k1p_ne_k1m : k1p ≠ k1m := fun h => by have := congrFun h 0; norm_num [k1p, k1m] at this
lemma k1p_ne_k2p : k1p ≠ k2p := fun h => by have := congrFun h 0; norm_num [k1p, k2p] at this
lemma k1p_ne_k2m : k1p ≠ k2m := fun h => by have := congrFun h 0; norm_num [k1p, k2m] at this
lemma k1p_ne_k3p : k1p ≠ k3p := fun h => by have := congrFun h 0; norm_num [k1p, k3p] at this
lemma k1p_ne_k3m : k1p ≠ k3m := fun h => by have := congrFun h 1; norm_num [k1p, k3m] at this
lemma k1m_ne_k2p : k1m ≠ k2p := fun h => by have := congrFun h 0; norm_num [k1m, k2p] at this
lemma k1m_ne_k2m : k1m ≠ k2m := fun h => by have := congrFun h 0; norm_num [k1m, k2m] at this
lemma k1m_ne_k3p : k1m ≠ k3p := fun h => by have := congrFun h 1; norm_num [k1m, k3p] at this
lemma k1m_ne_k3m : k1m ≠ k3m := fun h => by have := congrFun h 0; norm_num [k1m, k3m] at this
lemma k2p_ne_k2m : k2p ≠ k2m := fun h => by have := congrFun h 1; norm_num [k2p, k2m] at this
lemma k2p_ne_k3p : k2p ≠ k3p := fun h => by have := congrFun h 0; norm_num [k2p, k3p] at this
lemma k2p_ne_k3m : k2p ≠ k3m := fun h => by have := congrFun h 0; norm_num [k2p, k3m] at this
lemma k2m_ne_k3p : k2m ≠ k3p := fun h => by have := congrFun h 0; norm_num [k2m, k3p] at this
lemma k2m_ne_k3m : k2m ≠ k3m := fun h => by have := congrFun h 0; norm_num [k2m, k3m] at this
lemma k3p_ne_k3m : k3p ≠ k3m := fun h => by have := congrFun h 0; norm_num [k3p, k3m] at this
end WitnessDistinct

lemma wBasisVal_incomp (i : Fin 2) (k : WaveVec) : kDot k (wBasisVal i k) = 0 := by
  fin_cases i
  · dsimp only [wBasisVal]
    split_ifs with h1 h2
    · rcases h1 with rfl | rfl <;> simp [kDot, Fin.sum_univ_three, k1p, k1m]
    · rcases h2 with rfl | rfl <;> simp [kDot, Fin.sum_univ_three, k3p, k3m]
    · exact kDot_zero_right k
  · dsimp only [wBasisVal]
    split_ifs with h1 h2 h3
    · subst h1; simp [kDot, Fin.sum_univ_three, k1p]
    · subst h2; simp [kDot, Fin.sum_univ_three, k1m]
    · rcases h3 with rfl | rfl <;> simp [kDot, Fin.sum_univ_three, k3p, k3m]
    · exact kDot_zero_right k

lemma wBasisVal_real (i : Fin 2) (k : WaveVec) :
    wBasisVal i (-k) = vecConj (wBasisVal i k) := by
  fin_cases i
  · dsimp only [wBasisVal]
    have h1 : (-k = k1p ∨ -k = k1m) ↔ (k = k1p ∨ k = k1m) := by
      constructor <;> rintro (h | h)
      · right; rw [← neg_neg k, h, neg_k1p]
      · left; rw [← neg_neg k, h, neg_k1m]
      · right; rw [h, neg_k1p]
      · left; rw [h, neg_k1m]
    have h3 : (-k = k3p ∨ -k = k3m) ↔ (k = k3p ∨ k = k3m) := by
      constructor <;> rintro (h | h)
      · right; rw [← neg_neg k, h, neg_k3p]
      · left; rw [← neg_neg k, h, neg_k3m]
      · right; rw [h, neg_k3p]
      · left; rw [h, neg_k3m]
    by_cases hk1 : k = k1p ∨ k = k1m
    · simp only [hk1, h1.mpr hk1, ↓reduceIte]
      ext j; fin_cases j <;> simp [vecConj]
    · simp only [hk1, mt h1.mp hk1, ↓reduceIte]
      by_cases hk3 : k = k3p ∨ k = k3m
      · simp only [hk3, h3.mpr hk3, ↓reduceIte]
        ext j; fin_cases j <;> simp [vecConj]
      · simp only [hk3, mt h3.mp hk3, ↓reduceIte, vecConj_zero]
  · dsimp only [wBasisVal]
    have h3 : (-k = k3p ∨ -k = k3m) ↔ (k = k3p ∨ k = k3m) := by
      constructor <;> rintro (h | h)
      · right; rw [← neg_neg k, h, neg_k3p]
      · left; rw [← neg_neg k, h, neg_k3m]
      · right; rw [h, neg_k3p]
      · left; rw [h, neg_k3m]
    by_cases hk1p : k = k1p
    · subst hk1p
      simp only [neg_k1p, k1p_ne_k1m.symm, ↓reduceIte]
      ext j; fin_cases j <;> simp [vecConj]
    · by_cases hk1m : k = k1m
      · subst hk1m
        simp only [neg_k1m, k1p_ne_k1m.symm, ↓reduceIte]
        ext j; fin_cases j <;> simp [vecConj]
      · have hnk1p : -k ≠ k1p := fun h => hk1m (by rw [← neg_neg k, h, neg_k1p])
        have hnk1m : -k ≠ k1m := fun h => hk1p (by rw [← neg_neg k, h, neg_k1m])
        simp only [hnk1p, hnk1m, hk1p, hk1m, ↓reduceIte]
        by_cases hk3 : k = k3p ∨ k = k3m
        · simp only [hk3, h3.mpr hk3, ↓reduceIte]
          ext j; fin_cases j <;> simp [vecConj]
        · simp only [hk3, mt h3.mp hk3, ↓reduceIte, vecConj_zero]

lemma wProbeVal_incomp (r : Fin 3) (k : WaveVec) : kDot k (wProbeVal r k) = 0 := by
  fin_cases r <;> dsimp only [wProbeVal] <;>
    split_ifs with h1 h2
  all_goals first
    | (subst h1; simp [kDot, Fin.sum_univ_three, k2p])
    | (subst h2; simp [kDot, Fin.sum_univ_three, k2m])
    | exact kDot_zero_right k

lemma wProbeVal_real (r : Fin 3) (k : WaveVec) :
    wProbeVal r (-k) = vecConj (wProbeVal r k) := by
  fin_cases r <;> dsimp only [wProbeVal] <;>
  · by_cases hk2p : k = k2p
    · subst hk2p
      simp only [neg_k2p, k2p_ne_k2m.symm, ↓reduceIte]
      ext j; fin_cases j <;> simp [vecConj]
    · by_cases hk2m : k = k2m
      · subst hk2m
        simp only [neg_k2m, k2p_ne_k2m.symm, ↓reduceIte]
        ext j; fin_cases j <;> simp [vecConj]
      · have hnk2p : -k ≠ k2p := fun h => hk2m (by rw [← neg_neg k, h, neg_k2p])
        have hnk2m : -k ≠ k2m := fun h => hk2p (by rw [← neg_neg k, h, neg_k2m])
        simp only [hnk2p, hnk2m, hk2p, hk2m, ↓reduceIte, vecConj_zero]

/-- On ANY truncation `T`, the restricted witness basis and probe fields are valid elements of
    `SolenoidalRealSpace T`. -/
def wBasis (T : Truncation) (i : Fin 2) : SolenoidalRealSpace T :=
  ⟨restrictField T (wBasisVal i),
    fun k => wBasisVal_incomp i k.1,
    fun k => wBasisVal_real i k.1⟩

def wProbe (T : Truncation) (r : Fin 3) : SolenoidalRealSpace T :=
  ⟨restrictField T (wProbeVal r),
    fun k => wProbeVal_incomp r k.1,
    fun k => wProbeVal_real r k.1⟩

lemma wBasisVal_support (i : Fin 2) {k : WaveVec} (hk : k ∉ witnessK) :
    wBasisVal i k = 0 := by
  have hk1p : k ≠ k1p := fun h => hk (by rw [h]; simp [witnessK])
  have hk1m : k ≠ k1m := fun h => hk (by rw [h]; simp [witnessK])
  have hk3p : k ≠ k3p := fun h => hk (by rw [h]; simp [witnessK])
  have hk3m : k ≠ k3m := fun h => hk (by rw [h]; simp [witnessK])
  fin_cases i <;> simp [wBasisVal, hk1p, hk1m, hk3p, hk3m]

lemma wProbeVal_support (r : Fin 3) {k : WaveVec} (hk : k ≠ k2p) (hk' : k ≠ k2m) :
    wProbeVal r k = 0 := by
  fin_cases r <;> simp [wProbeVal, hk, hk']

/-- Exact closed-form evaluation of `triForm T (wBasis T i) (wBasis T j) (wProbe T r)` for
    **every** finite truncation `T` with `witnessK ⊆ T.K`: because the basis fields are
    supported on `{±k₁, ±k₃}` and the probe fields on `{±k₂}`, only the four closed triads
    `(k₁, k₃, k₂)`, `(k₃, k₁, k₂)`, `(-k₁, -k₃, -k₂)`, `(-k₃, -k₁, -k₂)` contribute! -/
lemma triForm_witness_formula (T : Truncation) (hsub : witnessK ⊆ T.K)
    (a b c : WaveVec → Vec3C)
    (ha_supp : ∀ k, k ≠ k1p → k ≠ k1m → k ≠ k3p → k ≠ k3m → a k = 0)
    (hb_supp : ∀ k, k ≠ k1p → k ≠ k1m → k ≠ k3p → k ≠ k3m → b k = 0)
    (hc_supp : ∀ k, k ≠ k2p → k ≠ k2m → c k = 0)
    (hcI : ∀ k, kDot k (c k) = 0)
    (hcR : ∀ k, c (-k) = vecConj (c k)) :
    triForm T (restrictField T a) (restrictField T b) (restrictField T c) =
      Complex.I * kDot k3p (a k1p) * cDot (b k3p) (c k2p) +
      Complex.I * kDot k1p (a k3p) * cDot (b k1p) (c k2p) +
      Complex.I * kDot k3m (a k1m) * cDot (b k3m) (c k2m) +
      Complex.I * kDot k1m (a k3m) * cDot (b k1m) (c k2m) := by
  have hmem : ∀ w ∈ witnessK, w ∈ T.K := fun w hw => hsub hw
  have hk1pT : k1p ∈ T.K := hmem k1p (by simp [witnessK])
  have hk1mT : k1m ∈ T.K := hmem k1m (by simp [witnessK])
  have hk2pT : k2p ∈ T.K := hmem k2p (by simp [witnessK])
  have hk2mT : k2m ∈ T.K := hmem k2m (by simp [witnessK])
  have hk3pT : k3p ∈ T.K := hmem k3p (by simp [witnessK])
  have hk3mT : k3m ∈ T.K := hmem k3m (by simp [witnessK])
  rw [triForm_eq_triad_sum_of_solenoidal_real T (restrictField T a) (restrictField T b)
    (c := restrictField T c) (fun k => hcI k.1) (fun k => hcR k.1)]
  unfold closedTriads
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- Convert subtype sums over T.K to Finset sums over T.K
  have hsum_eq :
      (∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (a p.1) * cDot (b q.1) (c r.1)
          else 0) =
        ∑ r ∈ T.K, ∑ p ∈ T.K, ∑ q ∈ T.K,
          if p + q + r = 0 then
            Complex.I * kDot q (a p) * cDot (b q) (c r)
          else 0 := by
    calc
      (∑ p : T.K, ∑ q : T.K, ∑ r : T.K,
          if p.1 + q.1 + r.1 = 0 then
            Complex.I * kDot q.1 (a p.1) * cDot (b q.1) (c r.1)
          else 0)
        = ∑ p : T.K, ∑ q : T.K, ∑ r ∈ T.K,
            if p.1 + q.1 + r = 0 then
              Complex.I * kDot q.1 (a p.1) * cDot (b q.1) (c r)
            else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_coe_sort T.K (fun r =>
              if p.1 + q.1 + r = 0 then Complex.I * kDot q.1 (a p.1) * cDot (b q.1) (c r) else 0)
      _ = ∑ p : T.K, ∑ q ∈ T.K, ∑ r ∈ T.K,
            if p.1 + q + r = 0 then
              Complex.I * kDot q (a p.1) * cDot (b q) (c r)
            else 0 := by
          refine Finset.sum_congr rfl fun p _ =>
            Finset.sum_coe_sort T.K (fun q => ∑ r ∈ T.K,
              if p.1 + q + r = 0 then Complex.I * kDot q (a p.1) * cDot (b q) (c r) else 0)
      _ = ∑ p ∈ T.K, ∑ q ∈ T.K, ∑ r ∈ T.K,
            if p + q + r = 0 then
              Complex.I * kDot q (a p) * cDot (b q) (c r)
            else 0 :=
          Finset.sum_coe_sort T.K (fun p => ∑ q ∈ T.K, ∑ r ∈ T.K,
            if p + q + r = 0 then Complex.I * kDot q (a p) * cDot (b q) (c r) else 0)
      _ = ∑ p ∈ T.K, ∑ r ∈ T.K, ∑ q ∈ T.K,
            if p + q + r = 0 then
              Complex.I * kDot q (a p) * cDot (b q) (c r)
            else 0 := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ r ∈ T.K, ∑ p ∈ T.K, ∑ q ∈ T.K,
            if p + q + r = 0 then
              Complex.I * kDot q (a p) * cDot (b q) (c r)
            else 0 := Finset.sum_comm
  dsimp only [restrictField]
  rw [hsum_eq]
  -- Helper: collapse a Finset sum over T.K to a subset when f vanishes outside it
  have collapse2 : ∀ (f : WaveVec → ℂ),
      (∀ k, k ≠ k2p → k ≠ k2m → f k = 0) →
      ∑ r ∈ T.K, f r = f k2p + f k2m := by
    intro f hf
    rw [← Finset.add_sum_erase _ _ hk2pT]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨k2p_ne_k2m.symm, hk2mT⟩)]
    have h0 : ∑ r ∈ (T.K.erase k2p).erase k2m, f r = 0 :=
      Finset.sum_eq_zero fun r hr =>
        hf r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Finset.mem_erase.mp hr).1
    rw [h0, add_zero]
  have collapse4 : ∀ (f : WaveVec → ℂ),
      (∀ k, k ≠ k1p → k ≠ k1m → k ≠ k3p → k ≠ k3m → f k = 0) →
      ∑ p ∈ T.K, f p = f k1p + f k1m + f k3p + f k3m := by
    intro f hf
    rw [← Finset.add_sum_erase _ _ hk1pT]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨k1p_ne_k1m.symm, hk1mT⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨k1m_ne_k3p.symm, Finset.mem_erase.mpr ⟨k1p_ne_k3p.symm, hk3pT⟩⟩)]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨k3p_ne_k3m.symm,
        Finset.mem_erase.mpr ⟨k1m_ne_k3m.symm,
          Finset.mem_erase.mpr ⟨k1p_ne_k3m.symm, hk3mT⟩⟩⟩)]
    have h0 : ∑ p ∈ (((T.K.erase k1p).erase k1m).erase k3p).erase k3m, f p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have h3m : p ≠ k3m := (Finset.mem_erase.mp hp).1
      have hp1 := (Finset.mem_erase.mp hp).2
      have h3p : p ≠ k3p := (Finset.mem_erase.mp hp1).1
      have hp2 := (Finset.mem_erase.mp hp1).2
      have h1m : p ≠ k1m := (Finset.mem_erase.mp hp2).1
      have h1p : p ≠ k1p := (Finset.mem_erase.mp (Finset.mem_erase.mp hp2).2).1
      exact hf p h1p h1m h3p h3m
    rw [h0, add_zero]
    ring
  rw [collapse2]
  · -- For r = k2p and r = k2m, collapse p and q to {k1p, k1m, k3p, k3m}
    have hinner : ∀ r : WaveVec,
        (∑ p ∈ T.K, ∑ q ∈ T.K,
          if p + q + r = 0 then Complex.I * kDot q (a p) * cDot (b q) (c r) else 0) =
        ∑ p ∈ ({k1p, k1m, k3p, k3m} : Finset WaveVec),
          ∑ q ∈ ({k1p, k1m, k3p, k3m} : Finset WaveVec),
            if p + q + r = 0 then Complex.I * kDot q (a p) * cDot (b q) (c r) else 0 := by
      intro r
      rw [collapse4]
      · have hq : ∀ p : WaveVec,
            (∑ q ∈ T.K,
              if p + q + r = 0 then Complex.I * kDot q (a p) * cDot (b q) (c r) else 0) =
            (if p + k1p + r = 0 then Complex.I * kDot k1p (a p) * cDot (b k1p) (c r) else 0) +
            (if p + k1m + r = 0 then Complex.I * kDot k1m (a p) * cDot (b k1m) (c r) else 0) +
            (if p + k3p + r = 0 then Complex.I * kDot k3p (a p) * cDot (b k3p) (c r) else 0) +
            (if p + k3m + r = 0 then Complex.I * kDot k3m (a p) * cDot (b k3m) (c r) else 0) := by
          intro p
          apply collapse4
          intro q h1 h2 h3 h4
          split_ifs
          · rw [hb_supp q h1 h2 h3 h4, cDot_zero_left, mul_zero]
          · rfl
        simp_rw [hq]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, k1p_ne_k1m, k1p_ne_k3p, k1p_ne_k3m,
          k1m_ne_k3p, k1m_ne_k3m, k3p_ne_k3m, or_self, not_false_eq_true]
        ring
      · intro p h1 h2 h3 h4
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs
        · rw [ha_supp p h1 h2 h3 h4, kDot_zero_right, mul_zero, zero_mul]
        · rfl
    rw [hinner k2p, hinner k2m]
    -- Now only 4 × 4 + 4 × 4 = 32 concrete wavevector sum checks remain!
    have hsum_k2p :
        (∑ p ∈ ({k1p, k1m, k3p, k3m} : Finset WaveVec),
          ∑ q ∈ ({k1p, k1m, k3p, k3m} : Finset WaveVec),
            if p + q + k2p = 0 then Complex.I * kDot q (a p) * cDot (b q) (c k2p) else 0) =
        Complex.I * kDot k3p (a k1p) * cDot (b k3p) (c k2p) +
        Complex.I * kDot k1p (a k3p) * cDot (b k1p) (c k2p) := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, k1p_ne_k1m, k1p_ne_k3p, k1p_ne_k3m,
        k1m_ne_k3p, k1m_ne_k3m, k3p_ne_k3m, or_self, not_false_eq_true]
      have hpos1 : k1p + k3p + k2p = 0 := by ext j; fin_cases j <;> norm_num [k1p, k2p, k3p]
      have hpos2 : k3p + k1p + k2p = 0 := by ext j; fin_cases j <;> norm_num [k1p, k2p, k3p]
      have hn1 : k1p + k1p + k2p ≠ 0 := fun h => by have := congrFun h 0; norm_num [k1p, k2p] at this
      have hn2 : k1p + k1m + k2p ≠ 0 := fun h => by have := congrFun h 1; norm_num [k1p, k1m, k2p] at this
      have hn3 : k1p + k3m + k2p ≠ 0 := fun h => by have := congrFun h 0; norm_num [k1p, k3m, k2p] at this
      have hn4 : k1m + k1p + k2p ≠ 0 := fun h => by have := congrFun h 1; norm_num [k1m, k1p, k2p] at this
      have hn5 : k1m + k1m + k2p ≠ 0 := fun h => by have := congrFun h 0; norm_num [k1m, k2p] at this
      have hn6 : k1m + k3p + k2p ≠ 0 := fun h => by have := congrFun h 0; norm_num [k1m, k3p, k2p] at this
      have hn7 : k1m + k3m + k2p ≠ 0 := fun h => by have := congrFun h 1; norm_num [k1m, k3m, k2p] at this
      have hn8 : k3p + k1m + k2p ≠ 0 := fun h => by have := congrFun h 0; norm_num [k3p, k1m, k2p] at this
      have hn9 : k3p + k3p + k2p ≠ 0 := fun h => by have := congrFun h 0; norm_num [k3p, k2p] at this
      have hn10 : k3p + k3m + k2p ≠ 0 := fun h => by have := congrFun h 1; norm_num [k3p, k3m, k2p] at this
      have hn11 : k3m + k1p + k2p ≠ 0 := fun h => by have := congrFun h 0; norm_num [k3m, k1p, k2p] at this
      have hn12 : k3m + k1m + k2p ≠ 0 := fun h => by have := congrFun h 1; norm_num [k3m, k1m, k2p] at this
      have hn13 : k3m + k3p + k2p ≠ 0 := fun h => by have := congrFun h 1; norm_num [k3m, k3p, k2p] at this
      have hn14 : k3m + k3m + k2p ≠ 0 := fun h => by have := congrFun h 0; norm_num [k3m, k2p] at this
      simp only [hpos1, hpos2, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12,
        hn13, hn14, ↓reduceIte, add_zero, zero_add]
    have hsum_k2m :
        (∑ p ∈ ({k1p, k1m, k3p, k3m} : Finset WaveVec),
          ∑ q ∈ ({k1p, k1m, k3p, k3m} : Finset WaveVec),
            if p + q + k2m = 0 then Complex.I * kDot q (a p) * cDot (b q) (c k2m) else 0) =
        Complex.I * kDot k3m (a k1m) * cDot (b k3m) (c k2m) +
        Complex.I * kDot k1m (a k3m) * cDot (b k1m) (c k2m) := by
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.sum_singleton, k1p_ne_k1m, k1p_ne_k3p, k1p_ne_k3m,
        k1m_ne_k3p, k1m_ne_k3m, k3p_ne_k3m, or_self, not_false_eq_true]
      have hpos1 : k1m + k3m + k2m = 0 := by ext j; fin_cases j <;> norm_num [k1m, k2m, k3m]
      have hpos2 : k3m + k1m + k2m = 0 := by ext j; fin_cases j <;> norm_num [k1m, k2m, k3m]
      have hn1 : k1p + k1p + k2m ≠ 0 := fun h => by have := congrFun h 0; norm_num [k1p, k2m] at this
      have hn2 : k1p + k1m + k2m ≠ 0 := fun h => by have := congrFun h 1; norm_num [k1p, k1m, k2m] at this
      have hn3 : k1p + k3p + k2m ≠ 0 := fun h => by have := congrFun h 1; norm_num [k1p, k3p, k2m] at this
      have hn4 : k1p + k3m + k2m ≠ 0 := fun h => by have := congrFun h 0; norm_num [k1p, k3m, k2m] at this
      have hn5 : k1m + k1p + k2m ≠ 0 := fun h => by have := congrFun h 1; norm_num [k1m, k1p, k2m] at this
      have hn6 : k1m + k1m + k2m ≠ 0 := fun h => by have := congrFun h 0; norm_num [k1m, k2m] at this
      have hn7 : k1m + k3p + k2m ≠ 0 := fun h => by have := congrFun h 0; norm_num [k1m, k3p, k2m] at this
      have hn8 : k3p + k1p + k2m ≠ 0 := fun h => by have := congrFun h 1; norm_num [k3p, k1p, k2m] at this
      have hn9 : k3p + k1m + k2m ≠ 0 := fun h => by have := congrFun h 0; norm_num [k3p, k1m, k2m] at this
      have hn10 : k3p + k3p + k2m ≠ 0 := fun h => by have := congrFun h 0; norm_num [k3p, k2m] at this
      have hn11 : k3p + k3m + k2m ≠ 0 := fun h => by have := congrFun h 1; norm_num [k3p, k3m, k2m] at this
      have hn12 : k3m + k1p + k2m ≠ 0 := fun h => by have := congrFun h 0; norm_num [k3m, k1p, k2m] at this
      have hn13 : k3m + k3p + k2m ≠ 0 := fun h => by have := congrFun h 1; norm_num [k3m, k3p, k2m] at this
      have hn14 : k3m + k3m + k2m ≠ 0 := fun h => by have := congrFun h 0; norm_num [k3m, k2m] at this
      simp only [hpos1, hpos2, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12,
        hn13, hn14, ↓reduceIte, add_zero, zero_add]
    rw [hsum_k2p, hsum_k2m]
    ring
  · intro r hr1 hr2
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    split_ifs
    · rw [hc_supp r hr1 hr2, cDot_zero_right, mul_zero]
    · rfl

/-- Complex response slices `M_r(i, j) = symTriForm T (wBasis T i) (wBasis T j) (wProbe T r)`
    of the polarized 3D incompressible Navier–Stokes nonlinearity on any truncation `T`. -/
noncomputable def nsSlicesC (T : Truncation) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun r i j => symTriForm T (wBasis T i).1 (wBasis T j).1 (wProbe T r).1

/-- Real response slices obtained by taking the real part of `nsSlicesC T` (every imaginary
    part vanishes identically because the fields are real!). -/
noncomputable def nsSlicesR (T : Truncation) : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun r i j => (nsSlicesC T r i j).re

/-- Exact evaluation of `triForm T (wBasis T i) (wBasis T j) (wProbe T r)` for every
    truncation `T` with `witnessK ⊆ T.K`. -/
lemma triForm_witness_eval (T : Truncation) (hsub : witnessK ⊆ T.K)
    (i j : Fin 2) (r : Fin 3) :
    triForm T (wBasis T i).1 (wBasis T j).1 (wProbe T r).1 =
      Complex.I * kDot k3p (wBasisVal i k1p) * cDot (wBasisVal j k3p) (wProbeVal r k2p) +
      Complex.I * kDot k1p (wBasisVal i k3p) * cDot (wBasisVal j k1p) (wProbeVal r k2p) +
      Complex.I * kDot k3m (wBasisVal i k1m) * cDot (wBasisVal j k3m) (wProbeVal r k2m) +
      Complex.I * kDot k1m (wBasisVal i k3m) * cDot (wBasisVal j k1m) (wProbeVal r k2m) := by
  apply triForm_witness_formula T hsub (wBasisVal i) (wBasisVal j) (wProbeVal r)
  · intro k h1 h2 h3 h4; fin_cases i <;> simp [wBasisVal, h1, h2, h3, h4]
  · intro k h1 h2 h3 h4; fin_cases j <;> simp [wBasisVal, h1, h2, h3, h4]
  · intro k h1 h2; exact wProbeVal_support r h1 h2
  · exact wProbeVal_incomp r
  · exact wProbeVal_real r

/-- Exact computation of the three complex response slices of the polarized 3D Navier–Stokes
    law on **every** truncation `T` containing `witnessK`. -/
theorem nsSlicesC_zero (T : Truncation) (hsub : witnessK ⊆ T.K) :
    nsSlicesC T 0 = !![(-2 : ℂ), 0; 0, -2] := by
  ext i j
  unfold nsSlicesC symTriForm
  rw [triForm_witness_eval T hsub i j 0, triForm_witness_eval T hsub j i 0]
  fin_cases i <;> fin_cases j <;>
    simp [wBasisVal, wProbeVal, kDot, cDot, Fin.sum_univ_three, k1p, k1m, k2p, k2m, k3p, k3m] <;>
    ring

theorem nsSlicesC_one (T : Truncation) (hsub : witnessK ⊆ T.K) :
    nsSlicesC T 1 = !![(-2 : ℂ), 0; 0, 0] := by
  ext i j
  unfold nsSlicesC symTriForm
  rw [triForm_witness_eval T hsub i j 1, triForm_witness_eval T hsub j i 1]
  fin_cases i <;> fin_cases j <;>
    (simp [wBasisVal, wProbeVal, kDot, cDot, Fin.sum_univ_three, k1p, k1m, k2p, k2m, k3p, k3m];
     try ring)

theorem nsSlicesC_two (T : Truncation) (hsub : witnessK ⊆ T.K) :
    nsSlicesC T 2 = !![(0 : ℂ), -1; -1, 0] := by
  ext i j
  unfold nsSlicesC symTriForm
  rw [triForm_witness_eval T hsub i j 2, triForm_witness_eval T hsub j i 2]
  fin_cases i <;> fin_cases j <;>
    simp [wBasisVal, wProbeVal, kDot, cDot, Fin.sum_univ_three, k1p, k1m, k2p, k2m, k3p, k3m] <;>
    ring

/-- All entries of `nsSlicesC T` are purely real (`im = 0`). -/
theorem nsSlicesC_im_zero (T : Truncation) (r : Fin 3) (i j : Fin 2) :
    (nsSlicesC T r i j).im = 0 := by
  unfold nsSlicesC symTriForm
  have h1 := triForm_im_zero T (wBasis T i).2.2 (wBasis T j).2.2 (wProbe T r).2.2
  have h2 := triForm_im_zero T (wBasis T j).2.2 (wBasis T i).2.2 (wProbe T r).2.2
  simp [h1, h2]

theorem nsSlicesR_zero (T : Truncation) (hsub : witnessK ⊆ T.K) :
    nsSlicesR T 0 = !![(-2 : ℝ), 0; 0, -2] := by
  ext i j
  unfold nsSlicesR
  rw [nsSlicesC_zero T hsub]
  fin_cases i <;> fin_cases j <;> norm_num

theorem nsSlicesR_one (T : Truncation) (hsub : witnessK ⊆ T.K) :
    nsSlicesR T 1 = !![(-2 : ℝ), 0; 0, 0] := by
  ext i j
  unfold nsSlicesR
  rw [nsSlicesC_one T hsub]
  fin_cases i <;> fin_cases j <;> norm_num

theorem nsSlicesR_two (T : Truncation) (hsub : witnessK ⊆ T.K) :
    nsSlicesR T 2 = !![(0 : ℝ), -1; -1, 0] := by
  ext i j
  unfold nsSlicesR
  rw [nsSlicesC_two T hsub]
  fin_cases i <;> fin_cases j <;> norm_num

/-- (I5, exact separating-test matrix) For every truncation `T` with `witnessK ⊆ T.K`, the
    separating-test commutator `M₁ adj(M₀) M₂ - M₂ adj(M₀) M₁` on the real symmetric
    Navier–Stokes response slices equals `!![0, -4; 4, 0]`. -/
theorem nsSlicesR_separatingTest_eq (T : Truncation) (hsub : witnessK ⊆ T.K) :
    Whole.separatingTest (nsSlicesR T 0) (nsSlicesR T 1) (nsSlicesR T 2) =
      !![(0 : ℝ), -4; 4, 0] := by
  rw [nsSlicesR_zero T hsub, nsSlicesR_one T hsub, nsSlicesR_two T hsub]
  unfold Whole.separatingTest
  have hadj : Matrix.adjugate !![(-2 : ℝ), 0; 0, -2] = !![(-2 : ℝ), 0; 0, -2] := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hadj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- (I5, main witness theorem — arbitrary finite Galerkin truncation `T ⊇ witnessTrunc`)
    For every finite Fourier truncation `T` containing the minimal 3D triad `witnessK`
    (in particular `witnessTrunc` itself and every periodic box `[-N, N]³` with `N ≥ 1`),
    the polarized 3D incompressible Navier–Stokes response slices carry nonvanishing triangle
    content: `Whole.separatingTest (nsSlicesR T 0) (nsSlicesR T 1) (nsSlicesR T 2) ≠ 0`. -/
theorem galerkin_separatingTest_ne_zero (T : Truncation) (hsub : witnessK ⊆ T.K) :
    Whole.separatingTest (nsSlicesR T 0) (nsSlicesR T 1) (nsSlicesR T 2) ≠ 0 := by
  intro h
  rw [nsSlicesR_separatingTest_eq T hsub] at h
  have h01 := congrFun (congrFun h 0) 1
  norm_num at h01

/-- Concrete 6-wavevector witness instantiation on `witnessTrunc`. -/
theorem witness_separatingTest_ne_zero :
    Whole.separatingTest (nsSlicesR witnessTrunc 0) (nsSlicesR witnessTrunc 1)
      (nsSlicesR witnessTrunc 2) ≠ 0 :=
  galerkin_separatingTest_ne_zero witnessTrunc (Finset.Subset.refl _)

/-- Complex-valued separating-test witness on `witnessTrunc` (and every `T ⊇ witnessTrunc`). -/
theorem galerkin_separatingTest_complex_ne_zero (T : Truncation) (hsub : witnessK ⊆ T.K) :
    Whole.separatingTest (nsSlicesC T 0) (nsSlicesC T 1) (nsSlicesC T 2) ≠ 0 := by
  intro h
  rw [nsSlicesC_zero T hsub, nsSlicesC_one T hsub, nsSlicesC_two T hsub] at h
  unfold Whole.separatingTest at h
  have hadj : Matrix.adjugate !![(-2 : ℂ), 0; 0, -2] = !![(-2 : ℂ), 0; 0, -2] := by
    rw [Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hadj] at h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- (I5, exact non-separability) For every truncation `T` with `witnessK ⊆ T.K`, the 3D
    Navier–Stokes response slices cannot be simultaneously diagonalized (`M_i = U D_i V`). -/
theorem galerkin_not_simultaneous_diagonal (T : Truncation) (hsub : witnessK ⊆ T.K) :
    ¬ ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 3 → Fin 2 → ℝ),
        ∀ i, nsSlicesR T i = U * Matrix.diagonal (d i) * V := by
  rintro ⟨U, V, d, hM⟩
  exact galerkin_separatingTest_ne_zero T hsub
    (Whole.separatingTest_simultaneous_diagonal U V d (nsSlicesR T) hM)

/-- (I5, border-rank / limit non-separability) For every truncation `T` with `witnessK ⊆ T.K`,
    the 3D Navier–Stokes response slices cannot even be realized as an entrywise limit of
    simultaneously diagonalizable triples `U_k D_k⁽ⁱ⁾ V_k`. -/
theorem galerkin_not_limit_of_simultaneous_diagonal (T : Truncation) (hsub : witnessK ⊆ T.K) :
    ¬ ∃ (U V : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
        (d : ℕ → Fin 3 → Fin 2 → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k i, Mseq k i = U k * Matrix.diagonal (d k i) * V k) ∧
        (∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (𝓝 (nsSlicesR T i r c))) := by
  rintro ⟨U, V, d, Mseq, hseq, hlim⟩
  exact galerkin_separatingTest_ne_zero T hsub
    (Whole.separatingTest_limit_real U V d Mseq (nsSlicesR T) hseq hlim)

/-- (Combined I3 + I5 package) For every finite truncation `T` containing `witnessK` and
    every viscosity `ν ∈ ℝ`, the polarized Navier–Stokes slices computed from the full
    viscous RHS `N(u, u) - ν |k|² u` carry nonvanishing triangle content (`S ≠ 0`), independent
    of `ν`, and cannot be simultaneously diagonalized or approximated by diagonal triples. -/
theorem truncated_navierStokes_carries_triangle_content (T : Truncation) (hsub : witnessK ⊆ T.K)
    (ν : ℝ) :
    let M : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun r i j =>
        (∑ k : T.K,
          cDot (vecConj ((wProbe T r).1 k))
            ((Whole.symBilinearOfQuad (navierSolenoidalBilin T) (viscLin T ν)
              (wBasis T i) (wBasis T j)).1 k)).re
    Whole.separatingTest (M 0) (M 1) (M 2) ≠ 0 ∧
    (¬ ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 3 → Fin 2 → ℝ),
        ∀ i, M i = U * Matrix.diagonal (d i) * V) ∧
    (¬ ∃ (U V : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
        (d : ℕ → Fin 3 → Fin 2 → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k i, Mseq k i = U k * Matrix.diagonal (d k i) * V k) ∧
        (∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (𝓝 (M i r c)))) := by
  intro M
  have hMeq : M = nsSlicesR T := by
    funext r
    ext i j
    dsimp only [M, nsSlicesR, nsSlicesC]
    rw [symTriForm_eq_symBilinearOfQuad T ν (wBasis T i) (wBasis T j) (wProbe T r)]
  rw [hMeq]
  exact ⟨galerkin_separatingTest_ne_zero T hsub,
    galerkin_not_simultaneous_diagonal T hsub,
    galerkin_not_limit_of_simultaneous_diagonal T hsub⟩

/-! ### Section 6: Boundary Between Proved Finite-Truncation Mathematics and H1's Physical Content -/

/-- Explicit physical hypothesis bridging the proved finite-truncation mathematics (I1)–(I5)
    to Hinge Hypothesis `(H1)` for continuum 3D turbulent flows:

    - **Proved above (no physical assumptions)**: for every finite Fourier truncation `T` with
      `witnessK ⊆ T.K` and every viscosity `ν ∈ ℝ`, the incompressible 3D Navier–Stokes
      interaction is a closed-triad form invariant under spatial translations, untouched by
      linear viscosity under polarisation, incapable of registering single-mode Fourier phases
      in any equal-time translation-invariant record, and carries nonvanishing triangle
      content `Whole.separatingTest (nsSlicesR T 0) (nsSlicesR T 1) (nsSlicesR T 2) ≠ 0`.
    - **Physical content of `(H1)` (Navier 1822 / Stokes 1845 / Kolmogorov 1941 / Hinge H1)**:
      the passage from finite Galerkin truncations to the infinite-dimensional continuum PDE
      and real turbulent flows — namely, that a real turbulent flow's effective trilinear
      response slices `M_cont` on an active triad sector agree with (are the continuum
      Galerkin limit of) finite-truncation Navier–Stokes slices containing `witnessK`. -/
structure ContinuumTurbulenceBridge where
  /-- Sequence of finite Fourier truncations approaching the continuum flow (Galerkin ladder). -/
  truncs : ℕ → Truncation
  /-- Every truncation in the Galerkin ladder retains the minimal 3D triad `witnessK`. -/
  hContains : ∀ n : ℕ, witnessK ⊆ (truncs n).K
  /-- Effective `2 × 2` response slices of the real continuum turbulent flow on the witness
      solenoidal triad sector (Navier 1822 / Stokes 1845 / Kolmogorov 1941; Hinge H1). -/
  M_cont : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  /-- Continuum passage hypothesis (Hinge H1): the continuum flow's response slices are the
      entrywise Galerkin limit of the finite-truncation Navier–Stokes slices `nsSlicesR (truncs n)`. -/
  hGalerkinLimit :
    ∀ i r c, Tendsto (fun n => nsSlicesR (truncs n) i r c) atTop (𝓝 (M_cont i r c))

/-- Conditional on the continuum Galerkin passage (`ContinuumTurbulenceBridge`), the
    continuum turbulent flow's response slices satisfy `Whole.separatingTest ≠ 0` and cannot
    be simultaneously diagonalized or approached as an entrywise limit of simultaneously
    diagonalizable triples. -/
theorem continuum_turbulence_carries_triangle_content (b : ContinuumTurbulenceBridge) :
    Whole.separatingTest (b.M_cont 0) (b.M_cont 1) (b.M_cont 2) ≠ 0 ∧
    (¬ ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 3 → Fin 2 → ℝ),
        ∀ i, b.M_cont i = U * Matrix.diagonal (d i) * V) ∧
    (¬ ∃ (U V : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
        (d : ℕ → Fin 3 → Fin 2 → ℝ)
        (Mseq : ℕ → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k i, Mseq k i = U k * Matrix.diagonal (d k i) * V k) ∧
        (∀ i r c, Tendsto (fun k => Mseq k i r c) atTop (𝓝 (b.M_cont i r c)))) := by
  have hMeq : b.M_cont = nsSlicesR witnessTrunc := by
    funext i
    ext r c
    have hconst : ∀ n : ℕ, nsSlicesR (b.truncs n) i r c = nsSlicesR witnessTrunc i r c := by
      intro n
      match i with
      | 0 =>
        rw [nsSlicesR_zero (b.truncs n) (b.hContains n),
            nsSlicesR_zero witnessTrunc (Finset.Subset.refl _)]
      | 1 =>
        rw [nsSlicesR_one (b.truncs n) (b.hContains n),
            nsSlicesR_one witnessTrunc (Finset.Subset.refl _)]
      | 2 =>
        rw [nsSlicesR_two (b.truncs n) (b.hContains n),
            nsSlicesR_two witnessTrunc (Finset.Subset.refl _)]
    have hlim_const : Tendsto (fun n => nsSlicesR (b.truncs n) i r c) atTop
        (𝓝 (nsSlicesR witnessTrunc i r c)) :=
      tendsto_const_nhds.congr fun n => (hconst n).symm
    exact tendsto_nhds_unique (b.hGalerkinLimit i r c) hlim_const
  rw [hMeq]
  exact ⟨witness_separatingTest_ne_zero,
    galerkin_not_simultaneous_diagonal witnessTrunc (Finset.Subset.refl _),
    galerkin_not_limit_of_simultaneous_diagonal witnessTrunc (Finset.Subset.refl _)⟩

end Unification.Triads

#print axioms Unification.Triads.Truncation.neg_val
#print axioms Unification.Triads.Truncation.neg_neg
#print axioms Unification.Triads.leray_incomp
#print axioms Unification.Triads.cDot_leray_of_incomp
#print axioms Unification.Triads.cDot_vecConj_leray_of_incomp
#print axioms Unification.Triads.navierQuad_preserves_incomp
#print axioms Unification.Triads.navierQuad_preserves_real
#print axioms Unification.Triads.navierQuad_eq_pair_sum
#print axioms Unification.Triads.triForm_eq_triad_sum
#print axioms Unification.Triads.triForm_eq_triad_sum_of_solenoidal_real
#print axioms Unification.Triads.triForm_isReal
#print axioms Unification.Triads.triForm_skew_last_two
#print axioms Unification.Triads.energy_conservation
#print axioms Unification.Triads.phaseFactor_triad_eq_one
#print axioms Unification.Triads.triadTerm_translate_invariant
#print axioms Unification.Triads.navierQuad_translate_equivariant
#print axioms Unification.Triads.triForm_translate_invariant
#print axioms Unification.Triads.symTriForm_translate_invariant
#print axioms Unification.Triads.exists_shift_phaseFactor_eq_neg_one
#print axioms Unification.Triads.phaseFactor_all_eq_one_iff
#print axioms Unification.Triads.single_mode_not_translate_invariant
#print axioms Unification.Triads.pair_term_not_translate_invariant
#print axioms Unification.Triads.triad_monomial_invariant_iff
#print axioms Unification.Triads.pairTranslate_clockEquiv
#print axioms Unification.Triads.pairTranslate_triangle_invariant
#print axioms Unification.Triads.navierStokes_polarize_eq
#print axioms Unification.Triads.navierStokes_symBilinear_indep_viscosity
#print axioms Unification.Triads.navierStokes_symTensor_indep_viscosity
#print axioms Unification.Triads.symTriForm_eq_symBilinearOfQuad
#print axioms Unification.Triads.navierStokes_trilinear_polarize_indep_viscosity
#print axioms Unification.Triads.equalTimeRecord_of_transEquiv
#print axioms Unification.Triads.triadProduct_isEqualTimeRecord
#print axioms Unification.Triads.triForm_diag_isEqualTimeRecord
#print axioms Unification.Triads.fourier_phase_not_invariant
#print axioms Unification.Triads.exists_solenoidal_real_ne_zero
#print axioms Unification.Triads.no_single_mode_registration
#print axioms Unification.Triads.exists_shift_indep_phase_flip
#print axioms Unification.Triads.fourier_indep_phase_not_invariant
#print axioms Unification.Triads.witnessTrunc_indep
#print axioms Unification.Triads.nsSlicesC_zero
#print axioms Unification.Triads.nsSlicesC_one
#print axioms Unification.Triads.nsSlicesC_two
#print axioms Unification.Triads.nsSlicesC_im_zero
#print axioms Unification.Triads.nsSlicesR_zero
#print axioms Unification.Triads.nsSlicesR_one
#print axioms Unification.Triads.nsSlicesR_two
#print axioms Unification.Triads.nsSlicesR_separatingTest_eq
#print axioms Unification.Triads.galerkin_separatingTest_ne_zero
#print axioms Unification.Triads.witness_separatingTest_ne_zero
#print axioms Unification.Triads.galerkin_separatingTest_complex_ne_zero
#print axioms Unification.Triads.galerkin_not_simultaneous_diagonal
#print axioms Unification.Triads.galerkin_not_limit_of_simultaneous_diagonal
#print axioms Unification.Triads.truncated_navierStokes_carries_triangle_content
#print axioms Unification.Triads.continuum_turbulence_carries_triangle_content
