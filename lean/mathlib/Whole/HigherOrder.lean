import Whole.FirstOrderLaw
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
A homogeneous polynomial of degree `r` has one coefficient per multi-index of
total degree `r`. A vector-valued polynomial also has an output index. These
coordinates model `V ⊗ Sym^r(V*)` over the reals.

For a diagonal change of variables with entries `t ^ dᵢ`, a coefficient of
`e_b xⁿ` has weight `t ^ (d_b - ∑ nᵢ dᵢ)`: the vector transforms directly
and the polynomial variables by the inverse. The proof only uses integral
exponents summing to zero, so these changes all have determinant one.

The full special-linear argument uses the orbit of a pure power.
-/

namespace Whole

/-- Bounded exponents make the finite coordinate basis explicit. -/
abbrev MultiIndex3 (r : ℕ) :=
  {n : Fin 3 → Fin (r + 1) // ∑ i, (n i : ℕ) = r}

abbrev Jet3 (r : ℕ) := (Fin 3 × MultiIndex3 r) → ℝ

def jetExponent {r : ℕ} (d : Fin 3 → ℤ) (j : Fin 3 × MultiIndex3 r) : ℤ :=
  d j.1 - ∑ i, (j.2.val i : ℤ) * d i

theorem diagonal_weight_det (t : ℝ) (ht : t ≠ 0) (d : Fin 3 → ℤ) (hd : ∑ i, d i = 0) :
    (Matrix.diagonal (fun i => t ^ d i)).det = 1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_three, ← zpow_add₀ ht, ← zpow_add₀ ht,
    ← Fin.sum_univ_three, hd, zpow_zero]

/-- Restriction of jet equivariance to determinant-one diagonal changes
of the form diag(t^d₀,t^d₁,t^d₂), for every nonzero real t. -/
def JetTorusEquivariant {r : ℕ} (L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3) : Prop :=
  ∀ (t : ℝ), t ≠ 0 → ∀ (d : Fin 3 → ℤ), ∑ i, d i = 0 → ∀ a J,
    L ((fun i => t ^ d i) * a) ((fun j => t ^ jetExponent d j) * J) =
      (fun k => t ^ d k) * L a J

theorem no_higher_law_of_mod {r : ℕ} (hr : r % 3 ≠ 1)
    (L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3) (h : JetTorusEquivariant L) : L = 0 := by
  let d : Fin 3 → ℤ := ![1, 1, -2]
  have hd : ∑ i, d i = 0 := by decide
  apply bilinear_zero_of_weights (fun i => (2 : ℝ) ^ d i)
    (fun j => (2 : ℝ) ^ jetExponent d j) (fun k => (2 : ℝ) ^ d k) L
    (h 2 (by norm_num) d hd)
  intro i j k heq
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at heq
  have exponents := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) ≠ 1) heq
  obtain ⟨b, n⟩ := j
  have degree := n.property
  rw [Fin.sum_univ_three] at degree
  have residue (s : Fin 3) : d s % 3 = 1 := by fin_cases s <;> decide
  have hi := residue i
  have hb := residue b
  have hk := residue k
  simp only [jetExponent, Fin.sum_univ_three] at exponents
  change d i + (d b - ((n.val 0 : ℤ) * 1 + (n.val 1 : ℤ) * 1 +
    (n.val 2 : ℤ) * (-2))) = d k at exponents
  omega

theorem no_second_order_law (L : Vec3 →ₗ[ℝ] Jet3 2 →ₗ[ℝ] Vec3)
    (h : JetTorusEquivariant L) : L = 0 := no_higher_law_of_mod (by decide) L h

theorem no_third_order_law (L : Vec3 →ₗ[ℝ] Jet3 3 →ₗ[ℝ] Vec3)
    (h : JetTorusEquivariant L) : L = 0 := no_higher_law_of_mod (by decide) L h

/-- Interpret a jet table as a vector-valued homogeneous polynomial. -/
noncomputable def evalJet {r : ℕ} (J : Jet3 r) (x : Vec3) : Vec3 := fun b =>
  ∑ n : MultiIndex3 r, J (b, n) * ∏ i, (x i) ^ (n.val i : ℕ)

/-- The graph of the special-linear change of variables on homogeneous polynomials:
the transformed jet satisfies J′(g x) = g J(x) at every x. -/
def JetSLEquivariant {r : ℕ} (L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3) : Prop :=
  ∀ (g : SL3) (a : Vec3) (J J' : Jet3 r),
    (∀ x, evalJet J' ((g : Matrix _ _ ℝ).mulVec x) =
      (g : Matrix _ _ ℝ).mulVec (evalJet J x)) →
    L ((g : Matrix _ _ ℝ).mulVec a) J' = (g : Matrix _ _ ℝ).mulVec (L a J)

/-- Monomial weights implement the diagonal case of polynomial change of variables. -/
theorem evalJet_diagonal {r : ℕ} (t : ℝ) (ht : t ≠ 0) (d : Fin 3 → ℤ)
    (J : Jet3 r) (x : Vec3) :
    evalJet ((fun j => t ^ jetExponent d j) * J) ((fun i => t ^ d i) * x) =
      (fun b => t ^ d b) * evalJet J x := by
  funext b
  simp only [evalJet, Pi.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [mul_pow, Finset.prod_mul_distrib]
  have weight (i : Fin 3) : (t ^ d i) ^ (n.val i : ℕ) = t ^ ((n.val i : ℤ) * d i) := by
    rw [zpow_mul', zpow_natCast]
  have cancel : t ^ jetExponent d (b, n) * (∏ i, (t ^ d i) ^ (n.val i : ℕ)) = t ^ d b := by
    simp only [weight, Fin.prod_univ_three, ← zpow_add₀ ht, jetExponent, Fin.sum_univ_three,
      sub_add_cancel]
  calc
    _ = (t ^ jetExponent d (b, n) * ∏ i, (t ^ d i) ^ (n.val i : ℕ)) *
        (J (b, n) * ∏ i, x i ^ (n.val i : ℕ)) := by ac_rfl
    _ = _ := by rw [cancel]

theorem jet_torus_of_sl {r : ℕ} (L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3)
    (h : JetSLEquivariant L) : JetTorusEquivariant L := by
  intro t ht d hd a J
  let g : SL3 := ⟨Matrix.diagonal (fun i => t ^ d i), diagonal_weight_det t ht d hd⟩
  have act (x : Vec3) : (g : Matrix _ _ ℝ).mulVec x = (fun i => t ^ d i) * x :=
    funext (Matrix.mulVec_diagonal _ _)
  simpa only [act] using h g a J ((fun j => t ^ jetExponent d j) * J)
    (fun x => by simpa only [act] using evalJet_diagonal t ht d J x)

theorem no_higher_sl_law_of_mod {r : ℕ} (hr : r % 3 ≠ 1)
    (L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3) (h : JetSLEquivariant L) : L = 0 :=
  no_higher_law_of_mod hr L (jet_torus_of_sl L h)

theorem no_second_order_sl_law (L : Vec3 →ₗ[ℝ] Jet3 2 →ₗ[ℝ] Vec3)
    (h : JetSLEquivariant L) : L = 0 := no_higher_sl_law_of_mod (by decide) L h

theorem no_third_order_sl_law (L : Vec3 →ₗ[ℝ] Jet3 3 →ₗ[ℝ] Vec3)
    (h : JetSLEquivariant L) : L = 0 := no_higher_sl_law_of_mod (by decide) L h

/-- Exponent vector for the monomial in the first variable alone. -/
def axisIndex (r : ℕ) : MultiIndex3 r :=
  ⟨![⟨r, by omega⟩, 0, 0], by simp [Fin.sum_univ_three]⟩

noncomputable def axisJet (r : ℕ) (v : Vec3) : Jet3 r :=
  fun j => if j.2 = axisIndex r then v j.1 else 0

theorem eval_axisJet (r : ℕ) (v x : Vec3) :
    evalJet (axisJet r v) x = (x 0 ^ r) • v := by
  funext b
  rw [evalJet, Finset.sum_eq_single (axisIndex r)]
  · simp [axisJet, axisIndex, Fin.prod_univ_three, mul_comm]
  · intro n _ hn
    simp [axisJet, hn]
  · simp

/-- The torus kills a pure power of degree at least four in every vector direction. -/
theorem axisJet_vanish {r : ℕ} (hr : 4 ≤ r)
    (L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3) (h : JetTorusEquivariant L) (a v : Vec3) :
    L a (axisJet r v) = 0 := by
  classical
  let A : Vec3 →ₗ[ℝ] Jet3 r :=
    LinearMap.pi fun j => if j.2 = axisIndex r then LinearMap.proj j.1 else 0
  have hA (v : Vec3) : A v = axisJet r v := by
    funext j
    by_cases hj : j.2 = axisIndex r <;> simp [A, axisJet, hj]
  let T : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] Vec3 := A.lcomp ℝ _ |>.comp L
  let d : Fin 3 → ℤ := ![2, -1, -1]
  have hd : ∑ i, d i = 0 := by decide
  have hT : T = 0 := by
    apply bilinear_zero_of_weights (fun i => (2 : ℝ) ^ d i)
      (fun b => (2 : ℝ) ^ (d b - 2 * (r : ℤ))) (fun k => (2 : ℝ) ^ d k)
    · intro u w
      change L _ (A _) = _ * L u (A w)
      rw [hA, hA, ← h 2 (by norm_num) d hd]
      congr 1
      funext ⟨b,n⟩
      by_cases hn : n = axisIndex r
      · subst n
        simp [axisJet, jetExponent, axisIndex, Fin.sum_univ_three, d, mul_comm]
      · simp [axisJet, hn]
    · intro i b k he
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at he
      have eq := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2)
        (by norm_num : (2 : ℝ) ≠ 1) he
      have bounds (j : Fin 3) : -1 ≤ d j ∧ d j ≤ 2 := by fin_cases j <;> decide
      have := bounds i
      have := bounds b
      have := bounds k
      omega
  rw [← hA]
  change T a v = 0
  simp [hT]

abbrev jetDegrees {r : ℕ} (n : MultiIndex3 r) : Fin 3 → ℕ := fun i => n.val i
abbrev jetMultiplicity {r : ℕ} (n : MultiIndex3 r) := Nat.multinomial Finset.univ (jetDegrees n)

/-- Coefficients of the power of a linear form times a fixed vector. -/
noncomputable def powerJet (r : ℕ) (w v : Vec3) : Jet3 r := fun (b,n) =>
  v b * (jetMultiplicity n : ℝ) * ∏ i, w i ^ jetDegrees n i

theorem eval_powerJet (r : ℕ) (w v x : Vec3) :
    evalJet (powerJet r w v) x = (∑ i, w i * x i)^r • v := by
  classical
  have expn := Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun i => w i * x i) r
  funext b
  simp only [Pi.smul_apply, smul_eq_mul, expn, Finset.sum_mul, evalJet, powerJet]
  apply Finset.sum_bij (fun n _ => jetDegrees n)
  · intro n _
    simp [jetDegrees, n.property]
  · intro n _ m _ he
    exact Subtype.ext (funext fun i => Fin.ext (congrFun he i))
  · intro n hn
    have hh : ∑ i, n i = r := (Finset.mem_piAntidiag.mp hn).1
    exact ⟨⟨fun i => ⟨n i, by
      have := Finset.single_le_sum (f := n) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩, hh⟩, Finset.mem_univ _, rfl⟩
  · intro n _
    simp only [mul_pow, Finset.prod_mul_distrib, jetMultiplicity]
    ring

/-- Transport to the first coordinate using a triangular determinant-one matrix. -/
theorem powerJet_vanish {r : ℕ} (hr : 4 ≤ r)
    (L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3) (h : JetSLEquivariant L)
    (a w v : Vec3) (hw : w 0 ≠ 0) : L a (powerJet r w v) = 0 := by
  let g : SL3 := ⟨!![w 0, w 1, w 2; 0, (w 0)⁻¹, 0; 0, 0, 1], by
    simp [Matrix.det_fin_three, hw]⟩
  have row (x : Vec3) : (g.val.mulVec x) 0 = ∑ i, w i * x i := by
    simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have eq := h g a (powerJet r w v) (axisJet r (g.val.mulVec v)) (fun x => by
    rw [eval_axisJet, row, eval_powerJet, Matrix.mulVec_smul])
  rw [axisJet_vanish hr L (jet_torus_of_sl L h)] at eq
  have cancel : (g⁻¹).val * g.val = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  simpa only [Matrix.mulVec_mulVec, cancel, Matrix.one_mulVec, Matrix.mulVec_zero] using congrArg (g⁻¹).val.mulVec eq.symm

/-- The coefficients of the pure powers span all homogeneous jets over the reals. -/
theorem no_higher_sl_law {r : ℕ} (hr : r ≠ 1)
    (L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3) (h : JetSLEquivariant L) : L = 0 := by
  classical
  by_cases small : r % 3 ≠ 1
  · exact no_higher_sl_law_of_mod small L h
  have large : 4 ≤ r := by omega
  apply LinearMap.ext
  intro a
  apply (Pi.basisFun ℝ _).ext
  rintro ⟨b,n⟩
  funext k
  let e (m : MultiIndex3 r) := Finsupp.equivFunOnFinite.symm (jetDegrees m)
  have inj : Function.Injective e := fun m n he => Subtype.ext
    (funext fun i => Fin.ext (congrArg (fun z : Fin 3 →₀ ℕ => z i) he))
  let c (m : MultiIndex3 r) := (jetMultiplicity m : ℝ) * L a (Pi.single (b,m) 1) k
  let P : MvPolynomial (Fin 3) ℝ := ∑ m, MvPolynomial.monomial (e m) (c m)
  have zero : P = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite _)
    intro w hw
    have z := congrFun (powerJet_vanish large L h a w (Pi.single b 1)
      (ne_of_gt (hw 0 (Set.mem_univ _)))) k
    have split : powerJet r w (Pi.single b 1) =
        ∑ m : MultiIndex3 r, ((jetMultiplicity m : ℝ) * ∏ i, w i ^ jetDegrees m i) •
          Pi.single (b,m) (1 : ℝ) := by
      funext ⟨i,m⟩
      by_cases hi : b = i
      · subst i
        simp [powerJet, Finset.sum_apply, Pi.single_apply]
      · simp [powerJet, Finset.sum_apply, Ne.symm hi]
    rw [split, map_sum] at z
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at z
    simp only [P, map_sum, MvPolynomial.eval_monomial, map_zero]
    convert z using 1
    apply Finset.sum_congr rfl
    intro m _
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
    change (_ * _) * _ = (_ * _) * _
    ac_rfl
  have coeff := congrArg (fun p : MvPolynomial (Fin 3) ℝ => p.coeff (e n)) zero
  simp [P, MvPolynomial.coeff_monomial, inj.eq_iff] at coeff
  have pos : (0 : ℝ) < jetMultiplicity n := by exact_mod_cast Nat.multinomial_pos _ _
  simpa only [Pi.basisFun_apply, LinearMap.zero_apply, Pi.zero_apply] using
    (mul_eq_zero.mp coeff).resolve_left pos.ne'

/-- Polynomial divergence, evaluated at an arbitrary point. -/
noncomputable def jetDivergence (r : ℕ) : Jet3 r →ₗ[ℝ] (Vec3 → ℝ) :=
  LinearMap.pi fun x => ∑ b : Fin 3, ∑ n : MultiIndex3 r,
    ((jetDegrees n b : ℝ) * ∏ i, x i ^ (jetDegrees n i - if i = b then 1 else 0)) •
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 × MultiIndex3 r => ℝ) (b,n)

noncomputable abbrev SolenoidalJet (r : ℕ) := LinearMap.ker (jetDivergence r)

/-- Equivariance tested only on pairs of divergence-free coefficient tables. -/
def SolenoidalEquivariant {r : ℕ} (T : Vec3 →ₗ[ℝ] SolenoidalJet r →ₗ[ℝ] Vec3) : Prop :=
  ∀ (g : SL3) a (J J' : SolenoidalJet r),
    (∀ x, evalJet J'.val (g.val.mulVec x) = g.val.mulVec (evalJet J.val x)) →
    T (g.val.mulVec a) J' = g.val.mulVec (T a J)

/-- The equivariant extension step for a law on the divergence kernel. -/
def HasSolenoidalExtension {r : ℕ} (T : Vec3 →ₗ[ℝ] SolenoidalJet r →ₗ[ℝ] Vec3) : Prop :=
  ∃ L : Vec3 →ₗ[ℝ] Jet3 r →ₗ[ℝ] Vec3, JetSLEquivariant L ∧ ∀ a J, L a J.val = T a J

theorem no_higher_solenoidal_law_of_extension {r : ℕ} (hr : r ≠ 1)
    (T : Vec3 →ₗ[ℝ] SolenoidalJet r →ₗ[ℝ] Vec3)
    (extend : SolenoidalEquivariant T → HasSolenoidalExtension T)
    (h : SolenoidalEquivariant T) : T = 0 := by
  obtain ⟨L, equiv, restrict⟩ := extend h
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro J
  rw [← restrict, no_higher_sl_law hr L equiv]
  rfl

/-- The degree-one monomials, ordered as the columns of the Jacobian. -/
def firstIndex (j : Fin 3) : MultiIndex3 1 :=
  ⟨Pi.single j 1, by fin_cases j <;> decide⟩

noncomputable def firstIndices : Fin 3 ≃ MultiIndex3 1 :=
  Equiv.ofBijective firstIndex (by decide)

noncomputable def firstTable : Mat3 →ₗ[ℝ] Jet3 1 where
  toFun M j := M j.1 (firstIndices.symm j.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem firstTable_entry (M : Mat3) (b j : Fin 3) :
    firstTable M (b, firstIndices j) = M b j := by
  change M b (firstIndices.symm (firstIndices j)) = _
  rw [firstIndices.symm_apply_apply]

theorem eval_firstTable (M : Mat3) (x : Vec3) : evalJet (firstTable M) x = M.mulVec x := by
  funext b
  rw [evalJet, ← firstIndices.sum_comp]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro i _
  change M b (firstIndices.symm (firstIndices i)) * _ = _
  rw [firstIndices.symm_apply_apply]
  congr 1
  fin_cases i <;> simp [firstIndices, firstIndex, Fin.prod_univ_three, Pi.single_apply]

theorem divergence_firstTable (M : Mat3) (x : Vec3) :
    jetDivergence 1 (firstTable M) x = M.trace := by
  simp only [jetDivergence, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, ← firstIndices.sum_comp (g := fun n => _), firstTable_entry]
  rw [Matrix.trace, Fin.sum_univ_three]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, firstIndex, firstIndices,
    jetDegrees, Pi.single_apply, Matrix.diag]

/-- Projection onto trace-free matrices along the scalar matrices. -/
noncomputable def traceFreePart : Mat3 →ₗ[ℝ] Mat3 :=
  LinearMap.id - (1 / 3 : ℝ) • (Matrix.traceLinearMap (Fin 3) ℝ ℝ).smulRight 1

theorem traceFreePart_apply (M : Mat3) :
    traceFreePart M = M - (M.trace / 3) • 1 := by
  simp [traceFreePart, smul_smul, div_eq_inv_mul]

noncomputable def solenoidalFirstTable : Mat3 →ₗ[ℝ] SolenoidalJet 1 :=
  (firstTable.comp traceFreePart).codRestrict _ fun M => by
    apply LinearMap.mem_ker.mpr
    funext x
    simp [divergence_firstTable, traceFreePart_apply]

/-- Every law defined on divergence-free first jets is a single contraction. -/
theorem first_solenoidal_law (T : Vec3 →ₗ[ℝ] SolenoidalJet 1 →ₗ[ℝ] Vec3)
    (h : SolenoidalEquivariant T) : ∃ α : ℝ, ∀ a (J : SolenoidalJet 1),
      T a J = α • (fun b => ∑ i, J.val (b, firstIndices i) * a i) := by
  let S : JetLaw := (solenoidalFirstTable.lcomp ℝ _).comp T
  have equiv : FirstOrderEquivariant S := by
    intro g a M
    apply h
    intro x
    change evalJet (firstTable (traceFreePart (g.val * M * (g⁻¹).val))) (g.val.mulVec x) =
      g.val.mulVec (evalJet (firstTable (traceFreePart M)) x)
    have inv : (g⁻¹).val * g.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [eval_firstTable, eval_firstTable, traceFreePart_apply, traceFreePart_apply,
      Matrix.trace_mul_cycle, inv, one_mul, Matrix.sub_mulVec, Matrix.sub_mulVec,
      Matrix.mulVec_sub, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x (g⁻¹).val g.val, inv, Matrix.one_mulVec]
  obtain ⟨α, law⟩ := first_order_trace_free S equiv
  refine ⟨α, fun a J => ?_⟩
  let M : Mat3 := fun b i => J.val (b, firstIndices i)
  have table : firstTable M = J.val := by
    funext ⟨b,n⟩
    obtain ⟨i,rfl⟩ := firstIndices.surjective n
    exact firstTable_entry M b i
  have tr : M.trace = 0 := by
    rw [← divergence_firstTable M 0, table]
    exact congrFun (LinearMap.mem_ker.mp J.property) 0
  have hj : solenoidalFirstTable M = J := by
    apply Subtype.ext
    change firstTable (traceFreePart M) = _
    simpa [traceFreePart_apply, tr] using table
  change T a J = α • M.mulVec a
  rw [← hj]
  exact law a M tr

open MvPolynomial Matrix
abbrev JetPolynomial := MvPolynomial (Fin 3) ℝ

noncomputable def jetPowers {r : ℕ} (n : MultiIndex3 r) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (jetDegrees n)

theorem jet_powers_injective {r : ℕ} : Function.Injective (jetPowers (r := r)) :=
  fun _ _ h => Subtype.ext (funext fun i => Fin.ext (congrArg (fun u : Fin 3 →₀ ℕ => u i) h))

theorem jet_powers_degree {r : ℕ} (n : MultiIndex3 r) : (jetPowers n).degree = r := by
  rw [Finsupp.degree_eq_sum]; exact n.property

/-- Coefficient-table and polynomial descriptions of a homogeneous vector jet. -/
noncomputable def jetPolys (r : ℕ) : Jet3 r →ₗ[ℝ] (Fin 3 → JetPolynomial) where
  toFun J b := ∑ n, monomial (jetPowers n) (J (b,n))
  map_add' J K := by ext1 b; simp [Finset.sum_add_distrib]
  map_smul' c J := by ext1 b; simp [Finset.smul_sum,MvPolynomial.smul_monomial]

noncomputable def jetCoeffs (r : ℕ) : (Fin 3 → JetPolynomial) →ₗ[ℝ] Jet3 r where
  toFun P j := (P j.1).coeff (jetPowers j.2)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem jet_coeffs_polys {r : ℕ} (J : Jet3 r) : jetCoeffs r (jetPolys r J) = J := by
  funext ⟨b,n⟩
  simp [jetCoeffs,jetPolys,coeff_monomial,jet_powers_injective.eq_iff]

theorem jet_polys_coeffs {r : ℕ} (P : Fin 3 → JetPolynomial) (h : ∀ b, (P b).IsHomogeneous r) :
    jetPolys r (jetCoeffs r P) = P := by
  funext b
  ext e
  by_cases degree : e.degree = r
  · let n : MultiIndex3 r := ⟨fun i => ⟨e i,by have := Finsupp.le_degree i e; omega⟩,by
      simpa [Finsupp.degree_eq_sum] using degree⟩
    have eq : jetPowers n = e := by ext; rfl
    rw [← eq]
    simp [jetPolys,jetCoeffs,coeff_monomial,jet_powers_injective.eq_iff]
  · have no (n : MultiIndex3 r) : jetPowers n ≠ e := fun eq =>
      degree (eq ▸ jet_powers_degree n)
    have zero : (P b).coeff e = 0 := by
      by_contra bad
      apply degree
      rw [Finsupp.degree_eq_weight_one]
      exact h b bad
    simp [jetPolys,jetCoeffs,coeff_monomial,no,zero]

theorem jet_poly_homogeneous {r : ℕ} (J : Jet3 r) (b : Fin 3) :
    (jetPolys r J b).IsHomogeneous r := by
  apply IsHomogeneous.sum
  intro n _
  exact isHomogeneous_monomial _ (jet_powers_degree n)

theorem jet_eval_poly {r : ℕ} (J : Jet3 r) (x : Vec3) (b : Fin 3) :
    eval x (jetPolys r J b) = evalJet J x b := by
  simp only [jetPolys,LinearMap.coe_mk,AddHom.coe_mk,map_sum,eval_monomial,evalJet]
  apply Finset.sum_congr rfl; intro n _
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  rfl

noncomputable def polyDivergence : (Fin 3 → JetPolynomial) →ₗ[ℝ] JetPolynomial :=
  ∑ b, (pderiv b).toLinearMap.comp (LinearMap.proj b)

theorem divergence_polynomial {r : ℕ} (J : Jet3 r) (x : Vec3) :
    eval x (polyDivergence (jetPolys r J)) = jetDivergence r J x := by
  simp only [polyDivergence,LinearMap.sum_apply,map_sum,LinearMap.comp_apply,LinearMap.proj_apply,
    jetPolys,LinearMap.coe_mk,AddHom.coe_mk,
    jetDivergence,LinearMap.pi_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro n _
  change eval x (pderiv b (monomial _ _)) = _
  rw [pderiv_monomial,eval_monomial,Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  simp [jetPowers,Finsupp.single_apply,eq_comm]
  ring

/-- Pull a scalar polynomial back along an ordinary matrix. -/
noncomputable def jetSub (g : Mat3) : JetPolynomial →ₐ[ℝ] JetPolynomial :=
  bind₁ (fun i => ∑ j, C (g i j)*X j)

theorem jet_sub_eval (g : Mat3) (P : JetPolynomial) (x : Vec3) :
    eval x (jetSub g P) = eval (g.mulVec x) P := by
  change eval₂Hom _ _ (bind₁ _ _) = _
  rw [eval₂Hom_bind₁]
  congr 2
  funext i
  simp [Matrix.mulVec,dotProduct]

theorem jet_sub_chain (g : Mat3) (P : JetPolynomial) (j : Fin 3) :
    pderiv j (jetSub g P) = ∑ i, C (g i j)*jetSub g (pderiv i P) := by
  have gen (a : Fin 3) : jetSub g (X a) = ∑ k, C (g a k)*X k := by simp [jetSub]
  have coeff (a : ℝ) : jetSub g (C a) = C a := by simp [jetSub]
  induction P using MvPolynomial.induction_on with
  | C a => simp [coeff]
  | add p q hp hq => simp [hp,hq,mul_add,Finset.sum_add_distrib]
  | mul_X p a ih =>
    simp [gen,Derivation.leibniz,Pi.single_apply,ih,mul_add,mul_ite,
      Finset.sum_add_distrib,mul_comm]
    simp only [apply_ite,map_zero,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp only [Fin.sum_univ_three]
    ring

/-- Trace of the polynomial Jacobian commutes with a volume-coordinate change. -/
theorem divergence_relabelling {r : ℕ} (g : SL3) (J J' : Jet3 r)
    (changeVar : ∀ x, evalJet J' (g.val.mulVec x) = g.val.mulVec (evalJet J x)) :
    jetSub g.val (polyDivergence (jetPolys r J')) = polyDivergence (jetPolys r J) := by
  let G := (MvPolynomial.C : ℝ →+* JetPolynomial).mapMatrix g.val
  let Gi := (MvPolynomial.C : ℝ →+* JetPolynomial).mapMatrix (g⁻¹).val
  let jac (P : Fin 3 → JetPolynomial) := of fun i j => pderiv j (P i)
  have law i : jetSub g.val (jetPolys r J' i) = ∑ k, C (g.val i k)*jetPolys r J k := by
    apply MvPolynomial.funext
    intro x
    simpa [jet_sub_eval,jet_eval_poly,Matrix.mulVec,dotProduct] using congrFun (changeVar x) i
  have mat : ((jetSub g.val).toRingHom.mapMatrix (jac (jetPolys r J'))) * G = G * jac (jetPolys r J) := by
    apply Matrix.ext; intro i j
    have eq := congrArg (pderiv j) (law i)
    rw [jet_sub_chain] at eq
    simpa [jac,G,Matrix.mul_apply,RingHom.mapMatrix_apply,mul_comm] using eq
  have inv : Gi*G = 1 := by
    have h : (g⁻¹).val * g.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,Matrix.SpecialLinearGroup.coe_one]
    exact (map_mul (C : ℝ →+* JetPolynomial).mapMatrix _ _).symm.trans ((congrArg _ h).trans (map_one _))
  have inverse : G*Gi = 1 := by
    have h : g.val * (g⁻¹).val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,Matrix.SpecialLinearGroup.coe_one]
    exact (map_mul (C : ℝ →+* JetPolynomial).mapMatrix _ _).symm.trans ((congrArg _ h).trans (map_one _))
  have eq := congrArg (fun A => (A*Gi).trace) mat
  change ((_ * G) * Gi).trace = ((G * _) * Gi).trace at eq
  rw [Matrix.mul_assoc,inverse,mul_one,Matrix.trace_mul_cycle,inv,one_mul] at eq
  simpa [polyDivergence,Matrix.trace,Matrix.diag,jac,RingHom.mapMatrix_apply] using eq

theorem poly_div_apply (P : Fin 3 → JetPolynomial) : polyDivergence P = ∑ b, pderiv b (P b) := by
  simp [polyDivergence]

theorem poly_div_degree_zero (P : Fin 3 → JetPolynomial) (hp : ∀ b, (P b).IsHomogeneous 0) :
    polyDivergence P = 0 := by
  rw [poly_div_apply]
  apply Finset.sum_eq_zero; intro b _
  have hb := hp b
  rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hb
  rw [hb,pderiv_C]

theorem poly_div_homogeneous {r : ℕ} (P : Fin 3 → JetPolynomial) (hp : ∀ b, (P b).IsHomogeneous r) :
    (polyDivergence P).IsHomogeneous (r-1) := by
  rw [poly_div_apply]
  apply IsHomogeneous.sum; intro b _
  exact (hp b).pderiv

/-- Subtract x div(P)/(r+2). This polynomial projection commutes with all
linear relabellings because divergence is the trace of the derivative. -/
noncomputable def radialProjection (r : ℕ) :
    (Fin 3 → JetPolynomial) →ₗ[ℝ] (Fin 3 → JetPolynomial) where
  toFun P b := P b - C ((r+2:ℝ)⁻¹)*(X b*polyDivergence P)
  map_add' P Q := by ext1 b; simp [mul_add]; abel
  map_smul' c P := by ext1 b; simp only [map_smul,Pi.smul_apply,RingHom.id_apply]; simp [Algebra.smul_def]; ring

theorem radial_projection_homogeneous {r : ℕ} (P : Fin 3 → JetPolynomial)
    (hp : ∀ b, (P b).IsHomogeneous r) (b : Fin 3) : (radialProjection r P b).IsHomogeneous r := by
  change IsHomogeneous (P b - C _ * (X b * polyDivergence P)) r
  cases r with
  | zero => simpa [poly_div_degree_zero P hp] using hp b
  | succ r =>
    apply (hp b).sub
    apply IsHomogeneous.C_mul
    simpa [Nat.add_comm] using (isHomogeneous_X ℝ b).mul (poly_div_homogeneous P hp)

theorem radial_projection_div {r : ℕ} (P : Fin 3 → JetPolynomial)
    (hp : ∀ b, (P b).IsHomogeneous r) : polyDivergence (radialProjection r P) = 0 := by
  let d := polyDivergence P
  have kernel : ∑ b : Fin 3, pderiv b (X b*d) = C (r+2:ℝ)*d := by
    simp only [Derivation.leibniz,smul_eq_mul,pderiv_X,Pi.single_eq_same,mul_one,
      Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    cases r with
    | zero => simp [d,poly_div_degree_zero P hp]
    | succ r =>
      have deg : d.IsHomogeneous r := poly_div_homogeneous P hp
      rw [deg.sum_X_mul_pderiv]
      simp only [Nat.cast_succ,map_add,map_one,map_natCast,nsmul_eq_mul]; norm_num [map_ofNat]; ring
  have calcDiv : polyDivergence (radialProjection r P) = d - C ((r+2:ℝ)⁻¹)*(∑ b : Fin 3, pderiv b (X b*d)) := by
    change polyDivergence (radialProjection r P) = polyDivergence P - _
    rw [poly_div_apply,poly_div_apply]
    simp [radialProjection,d,Derivation.leibniz,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [calcDiv,kernel,← mul_assoc,← map_mul,inv_mul_cancel₀ (by positivity),map_one,one_mul,sub_self]

noncomputable def solenoidalProjection (r : ℕ) : Jet3 r →ₗ[ℝ] SolenoidalJet r :=
  ((jetCoeffs r).comp ((radialProjection r).comp (jetPolys r))).codRestrict _ fun J => by
    apply LinearMap.mem_ker.mpr
    funext x
    rw [← divergence_polynomial]
    change eval x (polyDivergence (jetPolys r (jetCoeffs r (radialProjection r (jetPolys r J))))) = 0
    rw [jet_polys_coeffs _ (radial_projection_homogeneous _ (jet_poly_homogeneous J)),
      radial_projection_div _ (jet_poly_homogeneous J),map_zero]

theorem solenoidal_projection_eval {r : ℕ} (J : Jet3 r) (x : Vec3) :
    evalJet (solenoidalProjection r J).val x =
      evalJet J x - (((r+2:ℝ)⁻¹ * jetDivergence r J x) • x) := by
  funext b
  rw [← jet_eval_poly]
  change eval x (jetPolys r (jetCoeffs r (radialProjection r (jetPolys r J))) b) = _
  rw [jet_polys_coeffs _ (radial_projection_homogeneous _ (jet_poly_homogeneous J))]
  simp [radialProjection,jet_eval_poly,divergence_polynomial]; ring

theorem solenoidal_projection_fixed {r : ℕ} (J : SolenoidalJet r) : solenoidalProjection r J.val = J := by
  have z : polyDivergence (jetPolys r J.val) = 0 := by
    apply MvPolynomial.funext; intro x
    rw [divergence_polynomial,LinearMap.mem_ker.mp J.property,map_zero]; rfl
  apply Subtype.ext
  change jetCoeffs r (radialProjection r (jetPolys r J.val)) = J.val
  have fixed : radialProjection r (jetPolys r J.val) = jetPolys r J.val := by
    funext b; simp [radialProjection,z]
  rw [fixed,jet_coeffs_polys]

theorem solenoidal_extension {r : ℕ} (T : Vec3 →ₗ[ℝ] SolenoidalJet r →ₗ[ℝ] Vec3)
    (eqv : SolenoidalEquivariant T) : HasSolenoidalExtension T := by
  let L := ((solenoidalProjection r).lcomp ℝ Vec3).comp T
  refine ⟨L,?_,fun a J => ?_⟩
  · intro g a J J' h
    apply eqv
    intro x
    have d := congrArg (eval x) (divergence_relabelling g J J' h)
    rw [jet_sub_eval,divergence_polynomial,divergence_polynomial] at d
    rw [solenoidal_projection_eval,solenoidal_projection_eval,h,d,Matrix.mulVec_sub,Matrix.mulVec_smul]
  · change T a (solenoidalProjection r J.val) = T a J
    rw [solenoidal_projection_fixed]

/-- Equivariant laws on divergence-free jets vanish at every order except one. -/
theorem no_higher_solenoidal_law {r : ℕ} (hr : r ≠ 1)
    (T : Vec3 →ₗ[ℝ] SolenoidalJet r →ₗ[ℝ] Vec3) (h : SolenoidalEquivariant T) : T = 0 :=
  no_higher_solenoidal_law_of_extension hr T (solenoidal_extension T) h

end Whole
