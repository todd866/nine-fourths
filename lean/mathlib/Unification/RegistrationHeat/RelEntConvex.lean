import Unification.RegistrationHeat.KrausBound

/-!
# Joint convexity of quantum relative entropy, and the entropy a pinching produces

Finite dimensions, density matrices on `ℂ^ι`, `D(ρ ‖ σ) = Re tr(ρ (log ρ − log σ))`
(`quantumRelEnt`). Everything here is a **THEOREM**; no hypothesis is named.

**The integral formula** (`quantumRelEnt_eq_integral`). With `ρ = Σ p_i u_i u_iᴴ`,
`σ = Σ q_j v_j v_jᴴ` and `ker σ ⊆ ker ρ`,
`D(ρ ‖ σ) = ∫₀¹ Σ_{ij} |⟨u_i, v_j⟩|² p_i (p_i − q_j) / ((1 − u) p_i + u q_j) du`
(the scalar identity is `integral_relKern`: `∫₀¹ x (x − y) / ((1 − u) x + u y) du = x log x − x log y`).

**The integrand is jointly convex** (`relInt_mix_le`). For `u ∈ (0, 1)` it equals
`(1 − Φ(ρ, σ) / ((1 − u) u)) / (1 − u)` (`relInt_eq`), where
`Φ(ρ, σ) = Σ_{ij} |⟨u_i, v_j⟩|² a_i b_j / (a_i + b_j)`, `a_i = (1 − u) p_i`, `b_j = u q_j`, is a
minimum of functions linear in the pair (`relPhi_le`, `relPhi_attained`):
`Φ(ρ, σ) = min_X ((1 − u) Re tr(Xᴴ ρ X) + u Re tr((1 − X) σ (1 − X)ᴴ))`. The entrywise form is
`a b / (a + b) ‖z + w‖² ≤ a ‖z‖² + b ‖w‖²` (`harm_le`), with equality at `z = b c / (a + b)`
(`harm_eq`). A minimum of linear functions is concave (`relPhi_mix_ge`), so `D` is jointly convex:

* `quantumRelEnt_mix_le`: `D(Σ w ρ ‖ Σ w σ) ≤ Σ_a w(a) D(ρ_a ‖ σ_a)` whenever `ker σ_a ⊆ ker ρ_a`
  (the support of the mixture follows, `ker_mix`).

This is the Lindblad–Uhlmann joint convexity (comparison: it is equivalent in strength to quantum
strong subadditivity, Lieb–Ruskai 1973); the proof here is the parallel-sum argument, built from
the eigen-expansion `quantumRelEnt_eq_sum` and Klein's support lemma `ker_entry`.

**The entropy a pinching produces is convex in the state.**
* `pinch_gain_convex`: `S(P(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) (S(P σ_a) − S(σ_a))`, from
  `S(P ρ) − S(ρ) = D(ρ ‖ P ρ)` (`vonNeumann_pinch_sub_eq_relEnt`) and `P(Σ w σ) = Σ w P σ`.
* `unitary_pinch_gain_convex`: the same for a unitary followed by a pinching, the step of every
  quantum history (`QuantumHistory.stepKraus`).
-/

namespace Unification.RegistrationCore
open MeasurementAsErasure Matrix Landauer Finset
open scoped ComplexOrder
noncomputable section

/-- The integrand `x (x − y) / ((1 − u) x + u y)`. -/
def relKern (u x y : ℝ) : ℝ := x * (x - y) / ((1 - u) * x + u * y)

theorem relKern_den_pos {u x y : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - u) * x + u * y := by
  rcases hu0.eq_or_lt with h | h
  · subst h; simpa using hx
  · nlinarith [mul_pos h hy, mul_nonneg (sub_nonneg.2 hu1) hx.le]

theorem integral_relKern {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ u in (0 : ℝ)..1, relKern u x y = x * Real.log x - x * Real.log y := by
  have hpos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - u) * x + u * y := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact relKern_den_pos hu.1 hu.2 hx hy
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => -x * Real.log ((1 - u) * x + u * y)) (relKern u x y) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => (1 - u) * x + u * y) (y - x) u := by
      have := ((hasDerivAt_id u).mul_const (y - x)).const_add x
      convert this using 1
      · funext v; simp only [id]; ring
      · simp
    have h2 := (h1.log (hpos u hu).ne').const_mul (-x)
    convert h2 using 1
    unfold relKern; field_simp; ring
  have hcont : ContinuousOn (fun u => relKern u x y) (Set.uIcc (0 : ℝ) 1) := by
    unfold relKern
    exact ContinuousOn.div (continuous_const.mul (continuous_const.sub continuous_const)).continuousOn
      (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).continuousOn fun u hu => (hpos u hu).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  simp; ring

theorem relKern_zero_left (u y : ℝ) : relKern u 0 y = 0 := by simp [relKern]

/-- For `u ∈ (0,1)` and `x, y ≥ 0`: `relKern u x y = (x − x y / ((1−u)x + u y)) / (1 − u)`. -/
theorem relKern_eq {u x y : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    relKern u x y = (x - x * y / ((1 - u) * x + u * y)) / (1 - u) := by
  have h1u : 0 < 1 - u := by linarith
  rcases (add_nonneg (mul_nonneg h1u.le hx) (mul_nonneg hu0.le hy)).eq_or_lt with h | h
  · have hx0 : x = 0 := by nlinarith [mul_nonneg h1u.le hx, mul_nonneg hu0.le hy]
    subst hx0; simp [relKern]
  · have hm : (1 - u) * x + u * y ≠ 0 := h.ne'
    have h1 : (1 - u) ≠ 0 := h1u.ne'
    unfold relKern
    rw [eq_div_iff h1, div_mul_eq_mul_div, eq_sub_iff_add_eq,
      ← add_div, div_eq_iff hm]
    ring

/-- The harmonic bound: `a b / (a + b) ‖z + w‖² ≤ a ‖z‖² + b ‖w‖²` for `a, b ≥ 0`. -/
theorem harm_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z w : ℂ) :
    a * b / (a + b) * ‖z + w‖ ^ 2 ≤ a * ‖z‖ ^ 2 + b * ‖w‖ ^ 2 := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · rw [← h]; simp; positivity
  · rw [div_mul_eq_mul_div, div_le_iff₀ h]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    nlinarith [sq_nonneg (a * z.re - b * w.re), sq_nonneg (a * z.im - b * w.im)]

/-- The weight attaining `harm_le`. -/
def harmWt (a b : ℝ) : ℝ := if a + b = 0 then 1 else b / (a + b)

theorem harm_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℂ) :
    a * ‖(harmWt a b : ℂ) * c‖ ^ 2 + b * ‖c - (harmWt a b : ℂ) * c‖ ^ 2 =
      a * b / (a + b) * ‖c‖ ^ 2 := by
  have e : c - (harmWt a b : ℂ) * c = ((1 - harmWt a b : ℝ) : ℂ) * c := by push_cast; ring
  rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  unfold harmWt
  split_ifs with h
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · field_simp; ring

theorem relKern_intervalIntegrable {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntervalIntegrable (fun u => relKern u x y) MeasureTheory.volume 0 1 := by
  have hpos : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < (1 - u) * x + u * y := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact relKern_den_pos hu.1 hu.2 hx hy
  refine ContinuousOn.intervalIntegrable ?_
  exact ContinuousOn.div (continuous_const.mul (continuous_const.sub continuous_const)).continuousOn
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn fun u hu => (hpos u hu).ne'

/-! ## Quadratic forms in two eigenbases -/

section Quad

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem re_star_mul_mul (z : ℂ) (d : ℝ) : (star z * (d : ℂ) * z).re = d * ‖z‖ ^ 2 := by
  have : star z * (d : ℂ) * z = ((d * Complex.normSq z : ℝ) : ℂ) := by
    rw [Complex.star_def]; push_cast; rw [← Complex.mul_conj]; ring
  rw [this, Complex.ofReal_re, Complex.sq_norm]

theorem conjTranspose_diag_mul_apply (Z : Matrix ι ι ℂ) (d : ι → ℝ) (j : ι) :
    (Zᴴ * diagonal (fun k => (d k : ℂ)) * Z) j j = ∑ i, star (Z i j) * (d i : ℂ) * Z i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, conjTranspose_apply]

theorem diag_mul_conjTranspose_apply (Z : Matrix ι ι ℂ) (d : ι → ℝ) (i : ι) :
    (Z * diagonal (fun k => (d k : ℂ)) * Zᴴ) i i = ∑ j, star (Z i j) * (d j : ℂ) * Z i j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_diagonal, conjTranspose_apply]; ring

theorem trace_conjTranspose_diag_mul (Z : Matrix ι ι ℂ) (d : ι → ℝ) :
    ((Zᴴ * diagonal (fun k => (d k : ℂ)) * Z).trace).re = ∑ i, ∑ j, d i * ‖Z i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, conjTranspose_diag_mul_apply, Complex.re_sum]
  simp only [re_star_mul_mul]

theorem trace_diag_mul_conjTranspose (Z : Matrix ι ι ℂ) (d : ι → ℝ) :
    ((Z * diagonal (fun k => (d k : ℂ)) * Zᴴ).trace).re = ∑ i, ∑ j, d j * ‖Z i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, diag_mul_conjTranspose_apply, Complex.re_sum]
  simp only [re_star_mul_mul]

theorem spectral_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A = hA.eigenvectorUnitary.val * diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) *
      star hA.eigenvectorUnitary.val := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem

/-- `Re tr(Xᴴ A X) = Σ_{ij} p_i ‖(Uᴴ X V)_{ij}‖²` for `A = U diag(p) Uᴴ` and unitary `V`. -/
theorem trace_quad_left {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {V : Matrix ι ι ℂ}
    (hV : V * star V = 1) (X : Matrix ι ι ℂ) :
    ((Xᴴ * A * X).trace).re = ∑ i, ∑ j, hA.eigenvalues i *
      ‖(star hA.eigenvectorUnitary.val * X * V) i j‖ ^ 2 := by
  rw [← trace_conjTranspose_diag_mul]
  set U := hA.eigenvectorUnitary.val
  have e : (star U * X * V)ᴴ * diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) *
      (star U * X * V) = star V * (Xᴴ * (U * diagonal (fun k => ((hA.eigenvalues k : ℝ) : ℂ)) *
        star U) * X) * V := by
    simp only [← star_eq_conjTranspose, star_mul, star_star, Matrix.mul_assoc]
  rw [e, ← spectral_eq hA, Matrix.trace_mul_comm (star V * _) V, ← Matrix.mul_assoc, hV,
    Matrix.one_mul]

/-- `Re tr(Y B Yᴴ) = Σ_{ij} q_j ‖(Uᴴ Y V)_{ij}‖²` for `B = V diag(q) Vᴴ` and unitary `U`. -/
theorem trace_quad_right {B : Matrix ι ι ℂ} (hB : B.IsHermitian) {U : Matrix ι ι ℂ}
    (hU : U * star U = 1) (Y : Matrix ι ι ℂ) :
    ((Y * B * Yᴴ).trace).re = ∑ i, ∑ j, hB.eigenvalues j *
      ‖(star U * Y * hB.eigenvectorUnitary.val) i j‖ ^ 2 := by
  rw [← trace_diag_mul_conjTranspose]
  set V := hB.eigenvectorUnitary.val
  have e : (star U * Y * V) * diagonal (fun k => ((hB.eigenvalues k : ℝ) : ℂ)) *
      (star U * Y * V)ᴴ = star U * (Y * (V * diagonal (fun k => ((hB.eigenvalues k : ℝ) : ℂ)) *
        star V) * Yᴴ) * U := by
    simp only [← star_eq_conjTranspose, star_mul, star_star, Matrix.mul_assoc]
  rw [e, ← spectral_eq hB, Matrix.trace_mul_comm (star U * _) U, ← Matrix.mul_assoc, hU,
    Matrix.one_mul]

end Quad

/-! ## The harmonic form of two states, and its variational characterisation -/

section Variational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The overlap `Uᴴ V` of the eigenbases of `ρ` and `σ`. -/
def ovl (ρ σ : DensityMatrix ι) : Matrix ι ι ℂ :=
  star ρ.isHermitian.eigenvectorUnitary.val * σ.isHermitian.eigenvectorUnitary.val

/-- The harmonic form `Σ_{ij} |⟨u_i, v_j⟩|² (α p_i)(β q_j) / (α p_i + β q_j)`. -/
def relPhi (α β : ℝ) (ρ σ : DensityMatrix ι) : ℝ :=
  ∑ i, ∑ j, ‖ovl ρ σ i j‖ ^ 2 * ((α * ρ.isHermitian.eigenvalues i) *
    (β * σ.isHermitian.eigenvalues j) / (α * ρ.isHermitian.eigenvalues i +
      β * σ.isHermitian.eigenvalues j))

theorem eig_nonneg (ρ : DensityMatrix ι) (i : ι) : 0 ≤ ρ.isHermitian.eigenvalues i :=
  ρ.posSemidef.eigenvalues_nonneg i

theorem star_mul_one_sub_mul (U X V : Matrix ι ι ℂ) :
    star U * (1 - X) * V = star U * V - star U * X * V := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]

/-- **THEOREM** (the harmonic form is a minimum). For `α, β ≥ 0` and every matrix `X`,
`Φ_{α,β}(ρ, σ) ≤ α Re tr(Xᴴ ρ X) + β Re tr((1 − X) σ (1 − X)ᴴ)`. -/
theorem relPhi_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ρ σ : DensityMatrix ι)
    (X : Matrix ι ι ℂ) :
    relPhi α β ρ σ ≤ α * ((Xᴴ * ρ.mat * X).trace).re +
      β * (((1 - X) * σ.mat * (1 - X)ᴴ).trace).re := by
  set U := ρ.isHermitian.eigenvectorUnitary.val
  set V := σ.isHermitian.eigenvectorUnitary.val
  have hU : U * star U = 1 := ρ.isHermitian.eigenvectorUnitary.2.2
  have hV : V * star V = 1 := σ.isHermitian.eigenvectorUnitary.2.2
  rw [trace_quad_left ρ.isHermitian hV X, trace_quad_right σ.isHermitian hU (1 - X),
    star_mul_one_sub_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold relPhi
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := harm_le (mul_nonneg hα (eig_nonneg ρ i)) (mul_nonneg hβ (eig_nonneg σ j))
    ((star U * X * V) i j) ((star U * V - star U * X * V) i j)
  rw [Matrix.sub_apply, add_sub_cancel] at h
  rw [Matrix.sub_apply]
  change ‖(star U * V) i j‖ ^ 2 * _ ≤ _
  linarith

/-- **THEOREM** (the minimum is attained). -/
theorem relPhi_attained (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (ρ σ : DensityMatrix ι) :
    ∃ X : Matrix ι ι ℂ, relPhi α β ρ σ = α * ((Xᴴ * ρ.mat * X).trace).re +
      β * (((1 - X) * σ.mat * (1 - X)ᴴ).trace).re := by
  set U := ρ.isHermitian.eigenvectorUnitary.val
  set V := σ.isHermitian.eigenvectorUnitary.val
  have hU : U * star U = 1 := ρ.isHermitian.eigenvectorUnitary.2.2
  have hV : V * star V = 1 := σ.isHermitian.eigenvectorUnitary.2.2
  have hU' : star U * U = 1 := ρ.isHermitian.eigenvectorUnitary.2.1
  have hV' : star V * V = 1 := σ.isHermitian.eigenvectorUnitary.2.1
  set p := ρ.isHermitian.eigenvalues
  set q := σ.isHermitian.eigenvalues
  let X'' : Matrix ι ι ℂ := fun i j => (harmWt (α * p i) (β * q j) : ℂ) * (star U * V) i j
  refine ⟨U * X'' * star V, ?_⟩
  have hX : star U * (U * X'' * star V) * V = X'' := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_assoc, hV',
      Matrix.mul_one]
  rw [trace_quad_left ρ.isHermitian hV, trace_quad_right σ.isHermitian hU,
    star_mul_one_sub_mul, hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold relPhi
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := harm_eq (mul_nonneg hα (eig_nonneg ρ i)) (mul_nonneg hβ (eig_nonneg σ j))
    ((star U * V) i j)
  rw [Matrix.sub_apply]
  change ‖(star U * V) i j‖ ^ 2 * _ = _
  simp only [X''] at h ⊢
  linarith

end Variational

/-! ## Mixtures -/

section Mixture

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The mixture `Σ_a w(a) σ_a` of density matrices. -/
def mixDensity (w : ProbDist α) (σ : α → DensityMatrix ι) : DensityMatrix ι where
  mat := ∑ a, ((w.prob a : ℝ) : ℂ) • (σ a).mat
  posSemidef := posSemidef_sum _ fun a _ =>
    (σ a).posSemidef.smul (by exact_mod_cast w.nonneg a)
  trace_eq_one := by
    rw [trace_sum]
    simp_rw [trace_smul, (σ _).trace_eq_one, smul_eq_mul, mul_one]
    exact_mod_cast w.sum_eq_one

omit [DecidableEq ι] in
theorem re_trace_mul_sum_mul (L R : Matrix ι ι ℂ) (c : α → ℝ) (M : α → Matrix ι ι ℂ) :
    ((L * (∑ a, ((c a : ℝ) : ℂ) • M a) * R).trace).re = ∑ a, c a * ((L * M a * R).trace).re := by
  rw [Matrix.mul_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- **THEOREM** (the harmonic form is jointly concave). For `α, β ≥ 0`,
`Σ_a w(a) Φ_{α,β}(ρ_a, σ_a) ≤ Φ_{α,β}(Σ w ρ, Σ w σ)`. -/
theorem relPhi_mix_ge {α' β' : ℝ} (hα : 0 ≤ α') (hβ : 0 ≤ β') (w : ProbDist α)
    (ρ σ : α → DensityMatrix ι) :
    ∑ a, w.prob a * relPhi α' β' (ρ a) (σ a) ≤ relPhi α' β' (mixDensity w ρ) (mixDensity w σ) := by
  obtain ⟨X, hX⟩ := relPhi_attained α' β' hα hβ (mixDensity w ρ) (mixDensity w σ)
  rw [hX]
  change _ ≤ α' * ((Xᴴ * (∑ a, ((w.prob a : ℝ) : ℂ) • (ρ a).mat) * X).trace).re +
    β' * (((1 - X) * (∑ a, ((w.prob a : ℝ) : ℂ) • (σ a).mat) * (1 - X)ᴴ).trace).re
  rw [re_trace_mul_sum_mul, re_trace_mul_sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h := mul_le_mul_of_nonneg_left (relPhi_le hα hβ (ρ a) (σ a) X) (w.nonneg a)
  linarith

end Mixture

/-! ## Relative entropy as an integral of the harmonic form -/

section Integral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem unitary_row_norm_sq {U : Matrix ι ι ℂ} (hU : U * star U = 1) (i : ι) :
    (∑ j : ι, ‖U i j‖ ^ 2) = 1 := by
  have hent := congrArg Complex.re (congrFun (congrFun hU i) i)
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.re_sum, Complex.one_re] at hent
  rw [← hent]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem ovl_row (ρ σ : DensityMatrix ι) (i : ι) : ∑ j, ‖ovl ρ σ i j‖ ^ 2 = 1 := by
  apply unitary_row_norm_sq
  have hU' : star ρ.isHermitian.eigenvectorUnitary.val * ρ.isHermitian.eigenvectorUnitary.val = 1 :=
    ρ.isHermitian.eigenvectorUnitary.2.1
  have hV : σ.isHermitian.eigenvectorUnitary.val * star σ.isHermitian.eigenvectorUnitary.val = 1 :=
    σ.isHermitian.eigenvectorUnitary.2.2
  unfold ovl
  rw [star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc σ.isHermitian.eigenvectorUnitary.val,
    hV, Matrix.one_mul, hU']

/-- Trace pairing of `A` against `spectralMap hB g` expands in the unitary overlap `C = U_Aᴴ U_B`. -/
theorem re_trace_mul_spectralMap_gen {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    let C : Matrix ι ι ℂ := star hA.eigenvectorUnitary.val * hB.eigenvectorUnitary.val
    ((A * spectralMap hB g).trace).re =
      ∑ i : ι, ∑ j : ι, hA.eigenvalues i * g (hB.eigenvalues j) * ‖C i j‖ ^ 2 := by
  dsimp only
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val
  set V : Matrix ι ι ℂ := hB.eigenvectorUnitary.val
  set C : Matrix ι ι ℂ := star U * V
  set p := hA.eigenvalues
  set q := hB.eigenvalues
  have hspecA : A = U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hCstar : star C = star V * U := by
    simp [C, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
  have htr : (A * spectralMap hB g).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ p) * C *
        Matrix.diagonal (fun k => (g (q k) : ℂ)) * star C).trace := by
    change (A * (V * Matrix.diagonal (fun k => (g (q k) : ℂ)) * star V)).trace = _
    rw [hspecA]
    have h1 : (U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U *
        (V * Matrix.diagonal (fun k => (g (q k) : ℂ)) * star V)).trace =
        (star V * (U * Matrix.diagonal (RCLike.ofReal ∘ p) * (star U * V) *
        Matrix.diagonal (fun k => (g (q k) : ℂ)))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ (star V)]
      simp only [Matrix.mul_assoc]
    rw [h1]
    have h2 : star V * (U * Matrix.diagonal (RCLike.ofReal ∘ p) * (star U * V) *
        Matrix.diagonal (fun k => (g (q k) : ℂ))) =
        star C * (Matrix.diagonal (RCLike.ofReal ∘ p) * C *
        Matrix.diagonal (fun k => (g (q k) : ℂ))) := by
      rw [hCstar]
      simp only [C, Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  have hterm : (p i : ℂ) * C i j * (g (q j) : ℂ) * star (C i j) =
      ((p i * g (q j) * ‖C i j‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : C i j * star (C i j) = ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      (p i : ℂ) * C i j * (g (q j) : ℂ) * star (C i j)
          = (p i : ℂ) * (g (q j) : ℂ) * (C i j * star (C i j)) := by ring
      _ = (p i : ℂ) * (g (q j) : ℂ) * ((‖C i j‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
      _ = ((p i * g (q j) * ‖C i j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hterm, Complex.ofReal_re]

/-- `Re Tr(A * g(A)) = ∑ i, λ_i * g(λ_i)`. -/
theorem re_trace_self_mul_spectralMap_gen {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (g : ℝ → ℝ) :
    ((A * spectralMap hA g).trace).re = ∑ i : ι, hA.eigenvalues i * g (hA.eigenvalues i) := by
  set U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val
  set p := hA.eigenvalues
  have hUU : star U * U = 1 := hA.eigenvectorUnitary.2.1
  have hspecA : A = U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have htr : (A * spectralMap hA g).trace =
      (Matrix.diagonal (RCLike.ofReal ∘ p) * Matrix.diagonal (fun k => (g (p k) : ℂ))).trace := by
    calc
      (A * spectralMap hA g).trace
          = (U * Matrix.diagonal (RCLike.ofReal ∘ p) * (star U * U) *
              Matrix.diagonal (fun k => (g (p k) : ℂ)) * star U).trace := by
                change (A * (U * Matrix.diagonal (fun k => (g (p k) : ℂ)) * star U)).trace = _
                rw [hspecA]
                simp only [Matrix.mul_assoc]
      _ = (U * (Matrix.diagonal (RCLike.ofReal ∘ p) *
              Matrix.diagonal (fun k => (g (p k) : ℂ))) * star U).trace := by
                rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (star U * U * (Matrix.diagonal (RCLike.ofReal ∘ p) *
              Matrix.diagonal (fun k => (g (p k) : ℂ)))).trace := by
                rw [Matrix.trace_mul_comm _ (star U)]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUU, Matrix.one_mul]
  rw [htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
  have : ((p i : ℂ) * (g (p i) : ℂ)) = ((p i * g (p i) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]


/-- `Re tr(ρ g(σ)) = Σ_{ij} p_i g(q_j) |⟨u_i, v_j⟩|²`. -/
theorem re_trace_mul_spectralMap (ρ σ : DensityMatrix ι) (g : ℝ → ℝ) :
    ((ρ.mat * spectralMap σ.isHermitian g).trace).re = ∑ i, ∑ j,
      ρ.isHermitian.eigenvalues i * g (σ.isHermitian.eigenvalues j) * ‖ovl ρ σ i j‖ ^ 2 :=
  re_trace_mul_spectralMap_gen ρ.isHermitian σ.isHermitian g

/-- `Re tr(ρ g(ρ)) = Σ_i p_i g(p_i)`. -/
theorem re_trace_self_mul_spectralMap (ρ : DensityMatrix ι) (g : ℝ → ℝ) :
    ((ρ.mat * spectralMap ρ.isHermitian g).trace).re =
      ∑ i, ρ.isHermitian.eigenvalues i * g (ρ.isHermitian.eigenvalues i) :=
  re_trace_self_mul_spectralMap_gen ρ.isHermitian g

/-- **THEOREM** (relative entropy in the two eigenbases).
`D(ρ ‖ σ) = Σ_{ij} |⟨u_i, v_j⟩|² (p_i log p_i − p_i log q_j)`. -/
theorem quantumRelEnt_eq_sum (ρ σ : DensityMatrix ι) :
    quantumRelEnt ρ σ = ∑ i, ∑ j, ‖ovl ρ σ i j‖ ^ 2 *
      (ρ.isHermitian.eigenvalues i * Real.log (ρ.isHermitian.eigenvalues i) -
        ρ.isHermitian.eigenvalues i * Real.log (σ.isHermitian.eigenvalues j)) := by
  unfold quantumRelEnt matrixLog
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, re_trace_self_mul_spectralMap,
    re_trace_mul_spectralMap]
  have h : ∀ i, ρ.isHermitian.eigenvalues i * Real.log (ρ.isHermitian.eigenvalues i) =
      ∑ j, ‖ovl ρ σ i j‖ ^ 2 * (ρ.isHermitian.eigenvalues i *
        Real.log (ρ.isHermitian.eigenvalues i)) := by
    intro i; rw [← Finset.sum_mul, ovl_row, one_mul]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **THEOREM** (support). If `ker σ ⊆ ker ρ` and `q_j = 0`, then `p_i |⟨u_i, v_j⟩|² = 0`. -/
theorem ker_entry {ρ σ : DensityMatrix ι}
    (hker : ∀ v : ι → ℂ, σ.mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0) (i j : ι)
    (hq0 : σ.isHermitian.eigenvalues j = 0) :
    ρ.isHermitian.eigenvalues i * ‖ovl ρ σ i j‖ ^ 2 = 0 := by
  set U := ρ.isHermitian.eigenvectorUnitary.val
  set V := σ.isHermitian.eigenvectorUnitary.val
  set p := ρ.isHermitian.eigenvalues
  set q := σ.isHermitian.eigenvalues
  have hUU : star U * U = 1 := ρ.isHermitian.eigenvectorUnitary.2.1
  have hVV : star V * V = 1 := σ.isHermitian.eigenvectorUnitary.2.1
  have hspec_σ : σ.mat = V * Matrix.diagonal (RCLike.ofReal ∘ q) * star V := by
    simpa [Unitary.conjStarAlgAut_apply] using σ.isHermitian.spectral_theorem
  have hspec_ρ : ρ.mat = U * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using ρ.isHermitian.spectral_theorem
  let vj : ι → ℂ := fun k => V k j
  have hvj_σ : σ.mat *ᵥ vj = 0 := by
    have hSV : σ.mat * V = V * Matrix.diagonal (RCLike.ofReal ∘ q) := by
      calc σ.mat * V = V * Matrix.diagonal (RCLike.ofReal ∘ q) * (star V * V) := by
              conv_lhs => rw [hspec_σ]
              simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (RCLike.ofReal ∘ q) := by rw [hVV, Matrix.mul_one]
    ext k
    have hent := congrFun (congrFun hSV k) j
    simpa [Matrix.mulVec, dotProduct, vj, Matrix.mul_apply, Matrix.diagonal_apply, hq0] using hent
  have hvj_ρ : ρ.mat *ᵥ vj = 0 := hker vj hvj_σ
  have hUρ : star U * ρ.mat = Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
    calc star U * ρ.mat = (star U * U) * Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by
            conv_lhs => rw [hspec_ρ]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ p) * star U := by rw [hUU, Matrix.one_mul]
  have hzero_c : (p i : ℂ) * ovl ρ σ i j = 0 := by
    have h1 : (star U *ᵥ (ρ.mat *ᵥ vj)) i = 0 := by simp [hvj_ρ]
    rw [Matrix.mulVec_mulVec, hUρ] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul] at h1
    simpa [ovl, U, V, vj, Matrix.mul_apply, Finset.mul_sum, mul_assoc] using h1
  rcases mul_eq_zero.mp hzero_c with hp0 | hC0
  · rw [Complex.ofReal_eq_zero.mp hp0, zero_mul]
  · simp [hC0]

end Integral

section Convex

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The integrand `Σ_{ij} |⟨u_i, v_j⟩|² p_i (p_i − q_j) / ((1 − u) p_i + u q_j)`. -/
def relInt (u : ℝ) (ρ σ : DensityMatrix ι) : ℝ :=
  ∑ i, ∑ j, ‖ovl ρ σ i j‖ ^ 2 *
    relKern u (ρ.isHermitian.eigenvalues i) (σ.isHermitian.eigenvalues j)

theorem ii_sum {κ : Type*} (s : Finset κ) {f : κ → ℝ → ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 1) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) MeasureTheory.volume 0 1 := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  funext u; rw [Finset.sum_apply]

theorem term_integral {c x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x * c = 0) :
    IntervalIntegrable (fun u => c * relKern u x y) MeasureTheory.volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, c * relKern u x y = c * (x * Real.log x - x * Real.log y) := by
  rcases hx.eq_or_lt with hx0 | hxp
  · subst hx0
    simp only [relKern_zero_left, mul_zero, zero_mul, sub_zero]
    exact ⟨intervalIntegrable_const, by simp⟩
  rcases hy.eq_or_lt with hy0 | hyp
  · have hc : c = 0 := by
      rcases mul_eq_zero.mp (h hy0.symm) with h1 | h1
      · exact absurd h1 hxp.ne'
      · exact h1
    subst hc
    simp only [zero_mul]
    exact ⟨intervalIntegrable_const, by simp⟩
  · exact ⟨(relKern_intervalIntegrable hxp hyp).const_mul c,
      by rw [intervalIntegral.integral_const_mul, integral_relKern hxp hyp]⟩

theorem relInt_term (hker : ∀ v : ι → ℂ, σ.mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0) (i j : ι) :
    IntervalIntegrable (fun u => ‖ovl ρ σ i j‖ ^ 2 *
        relKern u (ρ.isHermitian.eigenvalues i) (σ.isHermitian.eigenvalues j))
        MeasureTheory.volume 0 1 ∧
      ∫ u in (0 : ℝ)..1, ‖ovl ρ σ i j‖ ^ 2 *
        relKern u (ρ.isHermitian.eigenvalues i) (σ.isHermitian.eigenvalues j) =
      ‖ovl ρ σ i j‖ ^ 2 * (ρ.isHermitian.eigenvalues i * Real.log (ρ.isHermitian.eigenvalues i) -
        ρ.isHermitian.eigenvalues i * Real.log (σ.isHermitian.eigenvalues j)) :=
  term_integral (eig_nonneg ρ i) (eig_nonneg σ j) (ker_entry hker i j)

theorem relInt_intervalIntegrable {ρ σ : DensityMatrix ι}
    (hker : ∀ v : ι → ℂ, σ.mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0) :
    IntervalIntegrable (fun u => relInt u ρ σ) MeasureTheory.volume 0 1 := by
  unfold relInt
  have h1 : ∀ i, IntervalIntegrable (fun u => ∑ j, ‖ovl ρ σ i j‖ ^ 2 *
      relKern u (ρ.isHermitian.eigenvalues i) (σ.isHermitian.eigenvalues j))
      MeasureTheory.volume 0 1 := by
    intro i
    exact ii_sum _ fun j _ => (relInt_term hker i j).1
  exact ii_sum _ fun i _ => h1 i

/-- **THEOREM** (relative entropy as an integral). If `ker σ ⊆ ker ρ`,
`D(ρ ‖ σ) = ∫₀¹ Σ_{ij} |⟨u_i, v_j⟩|² p_i (p_i − q_j) / ((1 − u) p_i + u q_j) du`. -/
theorem quantumRelEnt_eq_integral {ρ σ : DensityMatrix ι}
    (hker : ∀ v : ι → ℂ, σ.mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0) :
    quantumRelEnt ρ σ = ∫ u in (0 : ℝ)..1, relInt u ρ σ := by
  rw [quantumRelEnt_eq_sum]
  unfold relInt
  rw [intervalIntegral.integral_finsetSum fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (relInt_term hker i j).1]
    exact Finset.sum_congr rfl fun j _ => (relInt_term hker i j).2.symm
  · exact ii_sum _ fun j _ => (relInt_term hker i j).1

theorem sum_ovl_eig (ρ σ : DensityMatrix ι) :
    ∑ i, ∑ j, ‖ovl ρ σ i j‖ ^ 2 * ρ.isHermitian.eigenvalues i = 1 := by
  rw [← ρ.sum_eigenvalues_eq_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ovl_row, one_mul]

theorem dsum_aux {κ : Type*} [Fintype κ] (a b : κ → κ → ℝ) (k d : ℝ) :
    ∑ i, ∑ j, (a i j - b i j / k) / d = (∑ i, ∑ j, a i j - (∑ i, ∑ j, b i j) / k) / d := by
  simp only [sub_div, Finset.sum_sub_distrib, Finset.sum_div]

/-- **THEOREM**. For `u ∈ (0, 1)`, the integrand is `(1 − Φ_{1−u,u}(ρ,σ) / ((1−u)u)) / (1 − u)`. -/
theorem relInt_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (ρ σ : DensityMatrix ι) :
    relInt u ρ σ = (1 - relPhi (1 - u) u ρ σ / ((1 - u) * u)) / (1 - u) := by
  have hk : (1 - u) * u ≠ 0 := (mul_pos (by linarith) hu0).ne'
  have hterm : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ c : ℝ, c * relKern u x y =
      (c * x - c * ((1 - u) * x * (u * y) / ((1 - u) * x + u * y)) / ((1 - u) * u)) / (1 - u) := by
    intro x y hx hy c
    rw [relKern_eq hu0 hu1 hx hy]
    have e : (1 - u) * x * (u * y) / ((1 - u) * x + u * y) / ((1 - u) * u) =
        x * y / ((1 - u) * x + u * y) := by
      rw [div_div, show (1 - u) * x * (u * y) = ((1 - u) * u) * (x * y) by ring,
        mul_comm ((1 - u) * x + u * y), mul_div_mul_left _ _ hk]
    rw [mul_div_assoc c ((1 - u) * x * (u * y) / ((1 - u) * x + u * y)), e]; ring
  have h1 : relInt u ρ σ = ∑ i, ∑ j, (‖ovl ρ σ i j‖ ^ 2 * ρ.isHermitian.eigenvalues i -
      ‖ovl ρ σ i j‖ ^ 2 * ((1 - u) * ρ.isHermitian.eigenvalues i *
        (u * σ.isHermitian.eigenvalues j) / ((1 - u) * ρ.isHermitian.eigenvalues i +
          u * σ.isHermitian.eigenvalues j)) / ((1 - u) * u)) / (1 - u) := by
    unfold relInt
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      hterm _ _ (eig_nonneg ρ i) (eig_nonneg σ j) _
  rw [h1, dsum_aux, sum_ovl_eig]
  rfl

/-- **THEOREM** (the integrand is jointly convex). For `u ∈ (0,1)`,
`relInt u (Σ w ρ) (Σ w σ) ≤ Σ_a w(a) relInt u ρ_a σ_a`. -/
theorem relInt_mix_le {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (w : ProbDist α)
    (ρ σ : α → DensityMatrix ι) :
    relInt u (mixDensity w ρ) (mixDensity w σ) ≤ ∑ a, w.prob a * relInt u (ρ a) (σ a) := by
  have hd : 0 < 1 - u := by linarith
  have hk : 0 < (1 - u) * u := mul_pos hd hu0
  have hΦ := relPhi_mix_ge hd.le hu0.le w ρ σ
  simp_rw [relInt_eq hu0 hu1]
  have e : ∑ a, w.prob a * ((1 - relPhi (1 - u) u (ρ a) (σ a) / ((1 - u) * u)) / (1 - u)) =
      (1 - (∑ a, w.prob a * relPhi (1 - u) u (ρ a) (σ a)) / ((1 - u) * u)) / (1 - u) := by
    have : ∀ a, w.prob a * ((1 - relPhi (1 - u) u (ρ a) (σ a) / ((1 - u) * u)) / (1 - u)) =
        (w.prob a - w.prob a * relPhi (1 - u) u (ρ a) (σ a) / ((1 - u) * u)) / (1 - u) := by
      intro a; ring
    simp_rw [this]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, w.sum_eq_one, ← Finset.sum_div]
  rw [e]
  apply div_le_div_of_nonneg_right _ hd.le
  have := div_le_div_of_nonneg_right hΦ hk.le
  linarith

/-- **THEOREM** (support of a mixture). If `ker σ_a ⊆ ker ρ_a` for every `a` of positive weight,
then `ker(Σ w σ) ⊆ ker(Σ w ρ)`. -/
theorem ker_mix (w : ProbDist α) (ρ σ : α → DensityMatrix ι)
    (hker : ∀ a, ∀ v : ι → ℂ, (σ a).mat *ᵥ v = 0 → (ρ a).mat *ᵥ v = 0) :
    ∀ v : ι → ℂ, (mixDensity w σ).mat *ᵥ v = 0 → (mixDensity w ρ).mat *ᵥ v = 0 := by
  intro v hv
  have hq : ∀ a, 0 ≤ star v ⬝ᵥ ((((w.prob a : ℝ) : ℂ) • (σ a).mat) *ᵥ v) := fun a =>
    ((σ a).posSemidef.smul (by exact_mod_cast w.nonneg a :
      (0 : ℂ) ≤ ((w.prob a : ℝ) : ℂ))).dotProduct_mulVec_nonneg v
  have hsum : ∑ a, star v ⬝ᵥ ((((w.prob a : ℝ) : ℂ) • (σ a).mat) *ᵥ v) = 0 := by
    have : star v ⬝ᵥ ((mixDensity w σ).mat *ᵥ v) = 0 := by rw [hv]; simp
    rw [← this]
    change _ = star v ⬝ᵥ ((∑ a, ((w.prob a : ℝ) : ℂ) • (σ a).mat) *ᵥ v)
    rw [Matrix.sum_mulVec, dotProduct_sum]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hq a).1 hsum
  change (∑ a, ((w.prob a : ℝ) : ℂ) • (ρ a).mat) *ᵥ v = 0
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases hw : w.prob a = 0
  · simp [hw]
  · have h1 := ((σ a).posSemidef.smul (by exact_mod_cast w.nonneg a :
      (0 : ℂ) ≤ ((w.prob a : ℝ) : ℂ))).dotProduct_mulVec_zero_iff.1 (hz a (Finset.mem_univ a))
    rw [Matrix.smul_mulVec] at h1
    have h2 : (σ a).mat *ᵥ v = 0 := by
      have hw' : ((w.prob a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw
      exact (smul_eq_zero.1 h1).resolve_left hw'
    rw [Matrix.smul_mulVec, hker a v h2, smul_zero]

/-- **THEOREM** (joint convexity of quantum relative entropy). For a law `w` and pairs of states
with `ker σ_a ⊆ ker ρ_a`, `D(Σ w ρ ‖ Σ w σ) ≤ Σ_a w(a) D(ρ_a ‖ σ_a)`. -/
theorem quantumRelEnt_mix_le (w : ProbDist α) (ρ σ : α → DensityMatrix ι)
    (hker : ∀ a, ∀ v : ι → ℂ, (σ a).mat *ᵥ v = 0 → (ρ a).mat *ᵥ v = 0) :
    quantumRelEnt (mixDensity w ρ) (mixDensity w σ) ≤
      ∑ a, w.prob a * quantumRelEnt (ρ a) (σ a) := by
  rw [quantumRelEnt_eq_integral (ker_mix w ρ σ hker)]
  simp_rw [quantumRelEnt_eq_integral (hker _)]
  have hint : ∀ a ∈ (Finset.univ : Finset α), IntervalIntegrable
      (fun u => w.prob a * relInt u (ρ a) (σ a)) MeasureTheory.volume 0 1 :=
    fun a _ => (relInt_intervalIntegrable (hker a)).const_mul _
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hint]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (relInt_intervalIntegrable (ker_mix w ρ σ hker)) ?_ fun u hu => relInt_mix_le hu.1 hu.2 w ρ σ
  exact ii_sum _ hint

end Convex

/-! ## The entropy a unitary-then-pinching step produces is convex in the state -/

section Pinch

variable {ι β α : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] [Fintype α]

theorem unitaryConjDensity_mix {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (w : ProbDist α)
    (σ : α → DensityMatrix ι) :
    unitaryConjDensity hU (mixDensity w σ) =
      mixDensity w (fun a => unitaryConjDensity hU (σ a)) := by
  apply DensityMatrix.ext
  change U * (∑ a, ((w.prob a : ℝ) : ℂ) • (σ a).mat) * Uᴴ =
    ∑ a, ((w.prob a : ℝ) : ℂ) • (U * (σ a).mat * Uᴴ)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem pinchDensity_mix (blk : ι → β) (w : ProbDist α) (σ : α → DensityMatrix ι) :
    pinchDensity blk (mixDensity w σ) = mixDensity w (fun a => pinchDensity blk (σ a)) := by
  apply DensityMatrix.ext
  change ∑ b, blockProj blk b * (∑ a, ((w.prob a : ℝ) : ℂ) • (σ a).mat) * blockProj blk b =
    ∑ a, ((w.prob a : ℝ) : ℂ) • ∑ b, blockProj blk b * (σ a).mat * blockProj blk b
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **THEOREM** (convexity of the entropy a pinching produces). For blocks `blk`, a law `w` and
states `σ_a`, `S(P(Σ w σ)) − S(Σ w σ) ≤ Σ_a w(a) (S(P σ_a) − S(σ_a))`. -/
theorem pinch_gain_convex (blk : ι → β) (w : ProbDist α) (σ : α → DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk (mixDensity w σ)) - vonNeumannEntropy (mixDensity w σ) ≤
      ∑ a, w.prob a * (vonNeumannEntropy (pinchDensity blk (σ a)) - vonNeumannEntropy (σ a)) := by
  rw [vonNeumann_pinch_sub_eq_relEnt, pinchDensity_mix]
  simp_rw [vonNeumann_pinch_sub_eq_relEnt]
  exact quantumRelEnt_mix_le w σ _ fun a => ker_pinch_le_ker blk (σ a)

/-- **THEOREM** (convexity of the entropy a unitary-then-pinching step produces). For a unitary
`U`, blocks `blk`, a law `w` and states `σ_a`,
`S(P(U (Σ w σ) Uᴴ)) − S(Σ w σ) ≤ Σ_a w(a) (S(P(U σ_a Uᴴ)) − S(σ_a))`. -/
theorem unitary_pinch_gain_convex (blk : ι → β) {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1)
    (w : ProbDist α) (σ : α → DensityMatrix ι) :
    vonNeumannEntropy (pinchDensity blk (unitaryConjDensity hU (mixDensity w σ))) -
        vonNeumannEntropy (mixDensity w σ) ≤
      ∑ a, w.prob a * (vonNeumannEntropy (pinchDensity blk (unitaryConjDensity hU (σ a))) -
        vonNeumannEntropy (σ a)) := by
  rw [← vonNeumann_unitaryConj hU (mixDensity w σ), unitaryConjDensity_mix]
  simp_rw [← vonNeumann_unitaryConj hU (σ _)]
  exact pinch_gain_convex blk w _

end Pinch

end

end Unification.RegistrationCore

#print axioms Unification.RegistrationCore.integral_relKern
#print axioms Unification.RegistrationCore.harm_le
#print axioms Unification.RegistrationCore.harm_eq
#print axioms Unification.RegistrationCore.trace_quad_left
#print axioms Unification.RegistrationCore.trace_quad_right
#print axioms Unification.RegistrationCore.relPhi_le
#print axioms Unification.RegistrationCore.relPhi_attained
#print axioms Unification.RegistrationCore.relPhi_mix_ge
#print axioms Unification.RegistrationCore.quantumRelEnt_eq_sum
#print axioms Unification.RegistrationCore.ker_entry
#print axioms Unification.RegistrationCore.quantumRelEnt_eq_integral
#print axioms Unification.RegistrationCore.relInt_eq
#print axioms Unification.RegistrationCore.relInt_mix_le
#print axioms Unification.RegistrationCore.ker_mix
#print axioms Unification.RegistrationCore.quantumRelEnt_mix_le
#print axioms Unification.RegistrationCore.pinch_gain_convex
#print axioms Unification.RegistrationCore.unitary_pinch_gain_convex
