import Mathlib

/-!
# Gauss's law, Wilson loops and reflection positivity on any graph

N. Craig, "Hamiltonian Formulation of Chiral Lattice Gauge Theories" (2026), Eq. (1), Eq. (S2) and
p. S4. The paper works on a periodic cubic lattice with `SU(5)` links. Everything here holds for an
arbitrary set of sites, arbitrary links between them and link variables in any monoid, so the
paper's lattice is an instance.

1. **Paths (`pathProd_gauge`).** A gauge rotation `k` acts on links by
   `(k • U) x y = k x * U x y * (k y)⁻¹` (Eq. (S2) with `x = j`, `y = j + î`). The ordered product
   of links along any path then changes by `k` at its first site and `k⁻¹` at its last.
2. **Plaquettes (`plaquette_gauge`).** Around a closed path the product is conjugated, so for
   matrix links the trace, and with it the plaquette energy `1 - Re tr U_p / N` of Eq. (1), is
   gauge invariant.
3. **Gauss's law (`physical_invariant`).** If every gauge transformation commutes with a linear
   operator `H` (INPUT: `D g` is the joint action on links and matter of Eq. (S2), and `hcov` is
   commutation with it, which the covariance `D_A[ρ(kU)] = D(ρk) D_A[ρU] D(ρk)†` of p. S4 gives
   for the full Hamiltonian; fixed-link symmetry alone is not enough, as p. S4 notes), then `H` maps the physical (gauge-invariant) vectors to physical vectors. No
   finiteness, inner product or compactness is used.
4. **Reflection positivity (`reflection_positive`).** For any family `T t` of symmetric operators on
   an inner product space with `T (s + t) = T s ∘ T t` for `s, t ≥ 0` (INPUT: the semigroup
   `e^{-tH}`; for an unbounded `H` bounded below its existence is the spectral theorem), the Gram
   sum `∑ᵢ ∑ⱼ ⟪ψᵢ, T (tᵢ + tⱼ) ψⱼ⟫` equals `‖∑ⱼ T tⱼ ψⱼ‖²`, so it is real and nonnegative. This is
   the vector form; correlators of operator strings follow by taking `ψⱼ = Oⱼ Ω` and are not stated
   separately. No
   time-reversal symmetry is assumed, as the paper says. `reflection_positive_scalar` shows the
   inputs are jointly satisfiable.
-/

namespace Unification.ChiralLattice.Gauge

open scoped InnerProductSpace

/-! ## Section 1: link products along paths -/

section Paths

variable {S M : Type*} [Monoid M]

/-- Gauge rotation of the link variables: `(k • U) x y = k x * U x y * (k y)⁻¹`. -/
def gaugeLink (k : S → Mˣ) (U : S → S → M) : S → S → M :=
  fun x y => (k x : M) * U x y * ((k y)⁻¹ : Mˣ)

/-- The ordered product of links along the path that starts at `x` and visits the list `l`. -/
def pathProd (U : S → S → M) : S → List S → M
  | _, [] => 1
  | x, y :: l => U x y * pathProd U y l

/-- The last site of the path that starts at `x` and visits `l`. -/
def pathEnd : S → List S → S
  | x, [] => x
  | _, y :: l => pathEnd y l

/-- **A gauge rotation changes a path product only at its two ends.** -/
theorem pathProd_gauge (k : S → Mˣ) (U : S → S → M) (x : S) (l : List S) :
    pathProd (gaugeLink k U) x l = (k x : M) * pathProd U x l * ((k (pathEnd x l))⁻¹ : Mˣ) := by
  induction l generalizing x with
  | nil => simp [pathProd, pathEnd]
  | cons y l ih =>
    simp only [pathProd, pathEnd, ih, gaugeLink, mul_assoc, Units.inv_mul_cancel_left]

/-- Around a closed path the product is conjugated by the rotation at its base site. -/
theorem loop_gauge (k : S → Mˣ) (U : S → S → M) (x : S) (l : List S) (hl : pathEnd x l = x) :
    pathProd (gaugeLink k U) x l = (k x : M) * pathProd U x l * ((k x)⁻¹ : Mˣ) := by
  rw [pathProd_gauge, hl]

end Paths

section Plaquette

variable {S n : Type*} [Fintype n] [DecidableEq n]

/-- The Kogut–Susskind plaquette energy `1 - Re tr U_p / N` of Eq. (1). `N` is a normalisation,
`N = 5` for `SU(5)`; gauge invariance holds for every `N`. -/
noncomputable def plaquetteEnergy (N : ℕ) (A : Matrix n n ℂ) : ℝ := 1 - (A.trace).re / N

/-- **The plaquette energy is gauge invariant** on every closed path of every graph. -/
theorem plaquette_gauge (N : ℕ) (k : S → (Matrix n n ℂ)ˣ) (U : S → S → Matrix n n ℂ) (x : S)
    (l : List S) (hl : pathEnd x l = x) :
    plaquetteEnergy N (pathProd (gaugeLink k U) x l) = plaquetteEnergy N (pathProd U x l) := by
  rw [loop_gauge k U x l hl, plaquetteEnergy, plaquetteEnergy, Matrix.trace_mul_comm,
    ← mul_assoc, Units.inv_mul, one_mul]

end Plaquette

/-! ## Section 2: Gauss's law -/

section Gauss

variable {R V G : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- The physical vectors: those fixed by every gauge transformation (Eq. (S2)). -/
def physical (D : G → V →ₗ[R] V) : Set V := {ψ | ∀ g, D g ψ = ψ}

/-- **A covariant Hamiltonian preserves Gauss's law.** INPUT: `H` commutes with every gauge
transformation `D g`. -/
theorem physical_invariant (D : G → V →ₗ[R] V) (H : V →ₗ[R] V)
    (hcov : ∀ g, D g ∘ₗ H = H ∘ₗ D g) {ψ : V} (hψ : ψ ∈ physical D) : H ψ ∈ physical D := by
  intro g
  have h := congrArg (fun F : V →ₗ[R] V => F ψ) (hcov g)
  simp only [LinearMap.comp_apply] at h
  rw [h, hψ g]

/-- Every power of a covariant `H` preserves the physical vectors. -/
theorem physical_invariant_pow (D : G → V →ₗ[R] V) (H : V →ₗ[R] V)
    (hcov : ∀ g, D g ∘ₗ H = H ∘ₗ D g) (m : ℕ) {ψ : V} (hψ : ψ ∈ physical D) :
    (H ^ m) ψ ∈ physical D := by
  induction m with
  | zero => simpa using hψ
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact physical_invariant D H hcov ih

end Gauss

/-! ## Section 3: reflection positivity -/

section Reflection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Reflection positivity.** For symmetric `T t` forming a semigroup on `t ≥ 0`, and nonnegative
times `tᵢ`, `∑ᵢ ∑ⱼ ⟪ψᵢ, T (tᵢ + tⱼ) ψⱼ⟫ = ‖∑ⱼ T tⱼ ψⱼ‖²`. -/
theorem reflection_positive {ι : Type*} (s : Finset ι) (T : ℝ → E →ₗ[ℂ] E)
    (hsym : ∀ t, 0 ≤ t → (T t).IsSymmetric)
    (hsg : ∀ a b, 0 ≤ a → 0 ≤ b → T (a + b) = T a ∘ₗ T b)
    (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) (ψ : ι → E) :
    ∑ i ∈ s, ∑ j ∈ s, ⟪ψ i, T (t i + t j) (ψ j)⟫_ℂ =
      ((‖∑ j ∈ s, T (t j) (ψ j)‖ ^ 2 : ℝ) : ℂ) := by
  have key : ∑ i ∈ s, ∑ j ∈ s, ⟪ψ i, T (t i + t j) (ψ j)⟫_ℂ =
      ⟪∑ i ∈ s, T (t i) (ψ i), ∑ j ∈ s, T (t j) (ψ j)⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hsg _ _ (ht i hi) (ht j hj), LinearMap.comp_apply, ← hsym (t i) (ht i hi)]
  rw [key, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The Gram sum of reflection positivity has nonnegative real part and zero imaginary part. -/
theorem reflection_positive_nonneg {ι : Type*} (s : Finset ι) (T : ℝ → E →ₗ[ℂ] E)
    (hsym : ∀ t, 0 ≤ t → (T t).IsSymmetric)
    (hsg : ∀ a b, 0 ≤ a → 0 ≤ b → T (a + b) = T a ∘ₗ T b)
    (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) (ψ : ι → E) :
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, ⟪ψ i, T (t i + t j) (ψ j)⟫_ℂ).re ∧
      (∑ i ∈ s, ∑ j ∈ s, ⟪ψ i, T (t i + t j) (ψ j)⟫_ℂ).im = 0 := by
  rw [reflection_positive s T hsym hsg t ht ψ, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

/-- The inputs of `reflection_positive` are jointly satisfiable: `T t = e^{-t E₀} · 1` for any real
`E₀`, the semigroup of a Hamiltonian that is a multiple of the identity. -/
theorem reflection_positive_scalar (E₀ : ℝ) :
    let T : ℝ → E →ₗ[ℂ] E := fun t => ((Real.exp (-t * E₀) : ℝ) : ℂ) • LinearMap.id
    (∀ t, 0 ≤ t → (T t).IsSymmetric) ∧ (∀ a b, 0 ≤ a → 0 ≤ b → T (a + b) = T a ∘ₗ T b) := by
  refine ⟨fun t _ x y => ?_, fun a b _ _ => ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
  · ext x
    simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring

end Reflection

end Unification.ChiralLattice.Gauge

#print axioms Unification.ChiralLattice.Gauge.pathProd_gauge
#print axioms Unification.ChiralLattice.Gauge.loop_gauge
#print axioms Unification.ChiralLattice.Gauge.plaquette_gauge
#print axioms Unification.ChiralLattice.Gauge.physical_invariant
#print axioms Unification.ChiralLattice.Gauge.physical_invariant_pow
#print axioms Unification.ChiralLattice.Gauge.reflection_positive
#print axioms Unification.ChiralLattice.Gauge.reflection_positive_nonneg
#print axioms Unification.ChiralLattice.Gauge.reflection_positive_scalar
