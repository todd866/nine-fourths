import Whole.ZeitlinWeyl
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Finite torus quantisation and matrix dynamics

We use the finite clock and cyclic shift of the Zeitlin torus as the chosen model.
Their matrix entries determine the commutator. Integer Fourier labels retain the sign
of the Weyl half phase when an index crosses the boundary of the cyclic lattice.
The limit is pointwise on structure constants at fixed Fourier labels.

The Lax equation is the hypothesis on a given differentiable trajectory. The fixed
Hamiltonian evolution is the exponential solution of the corresponding linear equation.
-/

namespace Unification.Quantum

open Matrix Filter
open scoped Matrix Topology Matrix.Norms.L2Operator ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The dimensionless deformation parameter for the unit Fourier torus. -/
def hbar (N : ℕ) : ℝ := 2 * Real.pi / N

theorem hbar_pos (N : ℕ) [NeZero N] : 0 < hbar N := by
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))

/-- Oriented area of a pair of Fourier labels. -/
def cross (m n : ℤ × ℤ) : ℤ := m.1 * n.2 - m.2 * n.1

/-- The cyclic shift by `b` applied after the diagonal clock of frequency `a`. -/
def clockShiftMode (N : ℕ) [NeZero N] (a b : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  of fun i j => if i = j + b then ZMod.stdAddChar (a * j) else 0

/-- The second Fourier generator is the cyclic shift used by the existing Zeitlin lift. -/
theorem clockShiftMode_forwardShift (N : ℕ) [NeZero N] (i j : Fin N) :
    clockShiftMode N 0 1 (ZMod.finEquiv N i) (ZMod.finEquiv N j) =
      Whole.forwardShift (fun _ : Fin N => (1 : ℂ)) i j := by
  have step : ZMod.finEquiv N j + 1 = ZMod.finEquiv N (j+1) := by simp
  simp only [clockShiftMode, Whole.forwardShift, of_apply, zero_mul, AddChar.map_zero_eq_one]
  rw [step]
  simp only [EmbeddingLike.apply_eq_iff_eq]

theorem clockShiftMode_mul (N : ℕ) [NeZero N] (a b c d : ZMod N) :
    clockShiftMode N a b * clockShiftMode N c d =
      ZMod.stdAddChar (a*d) • clockShiftMode N (a+c) (b+d) := by
  ext i j
  simp only [Matrix.mul_apply, clockShiftMode, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (j+d)]
  · simp only [ite_true]
    rw [show j+d+b = j+(b+d) by abel]
    split <;> try simp only [zero_mul, mul_zero]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  · intro k _ hk
    simp [hk]
  · simp

/-- Weyl's symmetrised mode, labelled by an integer lift of the two cyclic frequencies. -/
def weylMode (N : ℕ) [NeZero N] (m : ℤ × ℤ) : Matrix (ZMod N) (ZMod N) ℂ :=
  Complex.exp (Real.pi * Complex.I * m.1 * m.2 / N) •
    clockShiftMode N (m.1 : ZMod N) (m.2 : ZMod N)

/-- Shifting the first lift by one lattice period changes only the Weyl half-phase.
In particular the sine formula with bare modular addition would miss a sign. -/
theorem weylMode_wrap (N : ℕ) [NeZero N] (a b : ℤ) :
    weylMode N (a + N, b) = ((-1 : ℂ) ^ b) • weylMode N (a,b) := by
  simp only [weylMode, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero, smul_smul]
  congr 1
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hn]
  ring

/-- Choosing the canonical integer representatives gives a basis of the full matrix algebra.
On each cyclic diagonal the coefficients are independent finite Fourier characters. -/
def weylBasis (N : ℕ) [NeZero N] :
    Module.Basis (ZMod N × ZMod N) ℂ (Matrix (ZMod N) (ZMod N) ℂ) := by
  let f := fun m : ZMod N × ZMod N => weylMode N ((m.1.val : ℤ), (m.2.val : ℤ))
  apply basisOfLinearIndependentOfCardEqFinrank (b := f)
  · have hinj : Function.Injective (ZMod.stdAddChar (N := N)).mulShift := by
      intro a b h
      exact ZMod.injective_stdAddChar (by simpa using DFunLike.congr_fun h 1)
    have chars := (AddChar.linearIndependent (ZMod N) ℂ).comp _ hinj
    apply Fintype.linearIndependent_iff.mpr
    intro g hg m
    obtain ⟨a,b⟩ := m
    let w := fun (k : ZMod N) => Complex.exp (Real.pi * Complex.I * k.val * b.val / N)
    have hd : ∑ k : ZMod N, (g (k,b) * w k) • ((ZMod.stdAddChar.mulShift k : AddChar (ZMod N) ℂ) : ZMod N → ℂ) = 0 := by
      funext j
      have hh := congrArg (fun A : Matrix (ZMod N) (ZMod N) ℂ => A (j+b) j) hg
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, f,
        weylMode, clockShiftMode, of_apply, ZMod.natCast_val,
        add_right_inj, Fintype.sum_prod_type, mul_ite, mul_zero] at hh
      simpa [Finset.sum_apply, AddChar.mulShift_apply, w, mul_assoc] using hh
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp chars _ hd a)).resolve_right
      (Complex.exp_ne_zero _)
  · simp [Module.finrank_matrix]

theorem weylBasis_apply (N : ℕ) [NeZero N] (m : ZMod N × ZMod N) :
    weylBasis N m = weylMode N ((m.1.val : ℤ), (m.2.val : ℤ)) := by
  unfold weylBasis
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Matrix multiplication yields the half-area phase. Addition takes place on the lifts. -/
theorem weylMode_mul (N : ℕ) [NeZero N] (m n : ℤ × ℤ) :
    weylMode N m * weylMode N n =
      Complex.exp (Real.pi * Complex.I * cross m n / N) • weylMode N (m+n) := by
  simp only [weylMode, smul_mul_assoc, mul_smul_comm, clockShiftMode_mul, smul_smul,
    Prod.fst_add, Prod.snd_add, Int.cast_add]
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  refine congrArg (fun z : ℂ => z • clockShiftMode N (↑m.1 + ↑n.1) (↑m.2 + ↑n.2)) ?_
  simp only [← Complex.exp_add, cross, Int.cast_sub, Int.cast_mul]
  refine congrArg Complex.exp ?_
  ring

/-- The matrix commutator in symmetric Weyl ordering. At a wrap, replacing the lifted
sum with its canonical residue can change the sign of the basis element. -/
theorem weyl_sine_bracket (N : ℕ) [NeZero N] (m n : ℤ × ℤ) :
    weylMode N m * weylMode N n - weylMode N n * weylMode N m =
      (2 * Complex.I * (Real.sin (Real.pi * cross m n / N) : ℂ)) • weylMode N (m+n) := by
  rw [weylMode_mul, weylMode_mul, add_comm n m, ← sub_smul]
  congr 1
  have neg : cross n m = -(cross m n) := by unfold cross; ring
  rw [neg, Int.cast_neg]
  let x : ℝ := Real.pi * cross m n / N
  have ep : (Real.pi : ℂ) * Complex.I * cross m n / N = x * Complex.I := by
    dsimp [x]; push_cast; ring
  have en : (Real.pi : ℂ) * Complex.I * -(cross m n : ℂ) / N = -(x : ℂ) * Complex.I := by
    dsimp [x]; push_cast; ring
  rw [ep, en, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_sin]
  ring

/-- The sign acquired by reducing both integer coordinates of a Weyl mode.
The mixed term accounts for both coordinates crossing a period. -/
theorem weylMode_translate_periods (N : ℕ) [NeZero N] (a b k l : ℤ) :
    weylMode N (a + N*k, b + N*l) =
      ((-1 : ℂ) ^ (a*l + b*k + N*k*l)) • weylMode N (a,b) := by
  simp only [weylMode, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, smul_smul]
  congr 1
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp [hn]
  ring

/-- Canonical representatives of cyclic Weyl frequencies. -/
def modeLift {N : ℕ} (m : ZMod N × ZMod N) : ℤ × ℤ := (m.1.val, m.2.val)

/-- Carry in adding two canonical frequency coordinates. -/
def modeCarry {N : ℕ} (a b : ZMod N) : ℤ := ((a.val + b.val) / N : ℕ)

/-- On the modular Weyl basis the output frequency is exactly `m+n`.
The sign records the carries of its two coordinates and their mixed contribution. -/
theorem modular_weyl_sine_bracket (N : ℕ) [NeZero N] (m n : ZMod N × ZMod N) :
    let r := modeLift (m+n)
    let k := modeCarry m.1 n.1
    let l := modeCarry m.2 n.2
    weylBasis N m * weylBasis N n - weylBasis N n * weylBasis N m =
      (2 * Complex.I * (Real.sin (Real.pi * cross (modeLift m) (modeLift n) / N) : ℂ) *
        (-1 : ℂ) ^ (r.1*l + r.2*k + N*k*l)) • weylBasis N (m+n) := by
  intro r k l
  have splitCoord (u v : ZMod N) :
      (u.val : ℤ) + v.val = (u+v).val + (N : ℤ) * modeCarry u v := by
    rw [ZMod.val_add, modeCarry]
    exact_mod_cast (Nat.mod_add_div (u.val+v.val) N).symm
  have hsum : modeLift m + modeLift n = (r.1 + N*k, r.2 + N*l) :=
    Prod.ext (splitCoord _ _) (splitCoord _ _)
  simp only [weylBasis_apply]
  change weylMode N (modeLift m) * weylMode N (modeLift n) -
    weylMode N (modeLift n) * weylMode N (modeLift m) = _ • weylMode N r
  rw [weyl_sine_bracket, hsum, weylMode_translate_periods, smul_smul]

/-- The real coefficient in the limiting theorem is exactly the complex coefficient
of the commutator divided by iℏ. -/
theorem rescaled_weyl_bracket (N : ℕ) [NeZero N] (m n : ℤ × ℤ) :
    (1 / (Complex.I * (hbar N : ℂ))) •
      (weylMode N m * weylMode N n - weylMode N n * weylMode N m) =
        ((2 * Real.sin (Real.pi * cross m n / N) / hbar N : ℝ) : ℂ) • weylMode N (m+n) := by
  rw [weyl_sine_bracket, smul_smul]
  congr 1
  push_cast
  field_simp [Complex.I_ne_zero]

/-- Dividing the sine coefficient by iℏ gives the classical area in the pointwise limit. -/
theorem poisson_coefficient_limit (d : ℤ) :
    Tendsto (fun N : ℕ => 2 * Real.sin (Real.pi * d / N) / hbar N) atTop (𝓝 (d : ℝ)) := by
  by_cases hd : d = 0
  · subst d
    simp
  have hx := Real.continuous_sinc.continuousAt.tendsto.comp
    (tendsto_const_div_atTop_nhds_zero_nat (Real.pi * d))
  have h := hx.mul_const (d : ℝ)
  simp only [Real.sinc_zero, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  change Real.sinc (Real.pi * d / N) * d = _
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hd') hN')]
  unfold hbar
  field_simp

section Dynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

/-- The product rule propagates a Lax equation through every matrix power. -/
theorem lax_power_deriv {W : ℝ → M} {B : M} {t : ℝ}
    (h : HasDerivAt W (B * W t - W t * B) t) (k : ℕ) :
    HasDerivAt (fun s => W s ^ k) (B * W t ^ k - W t ^ k * B) t := by
  induction k with
  | zero => simpa using (hasDerivAt_const t (1 : M))
  | succ k ih =>
    simp only [pow_succ]
    convert ih.mul h using 1
    noncomm_ring

/-- Every trace power of a Lax trajectory is conserved, including when its generator
depends on the state. No smoothness of the choice of generator is required. -/
theorem lax_trace_powers {W B : ℝ → M}
    (h : ∀ t, HasDerivAt W (B t * W t - W t * B t) t) (k : ℕ) (s t : ℝ) :
    (W s ^ k).trace = (W t ^ k).trace := by
  let L := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have hz (x : ℝ) : HasDerivAt (fun y => (W y ^ k).trace) 0 x := by
    have hh := L.hasFDerivAt.comp_hasDerivAt x (lax_power_deriv (h x) k)
    change HasDerivAt _ (Matrix.trace (_ - _)) x at hh
    simpa [L, Function.comp_def, Matrix.trace_sub, Matrix.trace_mul_comm (B x)] using hh
  exact is_const_of_deriv_eq_zero (fun x => (hz x).differentiableAt) (fun x => (hz x).deriv) s t

/-- A Lax trajectory has constant characteristic polynomial and hence constant spectrum,
including algebraic multiplicities. Locally its tangent agrees with a conjugation orbit. -/
theorem lax_isospectral {W B : ℝ → M}
    (h : ∀ t, HasDerivAt W (B t * W t - W t * B t) t) (s t : ℝ) :
    (W s).charpoly = (W t).charpoly := by
  classical
  apply Polynomial.funext
  intro z
  let F := fun A : M => A.charpoly.eval z
  have hd : Differentiable ℝ F := by
    simp only [F, Matrix.eval_charpoly, Matrix.det_apply', Matrix.sub_apply]
    apply Differentiable.fun_sum
    intro σ _
    apply Differentiable.const_mul
    generalize (Finset.univ : Finset ι) = u
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
      simp only [Finset.prod_insert hi]
      apply Differentiable.mul _ ih
      apply Differentiable.const_sub
      exact (Matrix.entryLinearMap ℝ ℂ (σ i) i).toContinuousLinearMap.differentiable
  have hz (x : ℝ) : HasDerivAt (F ∘ W) 0 x := by
    let U := fun r : ℝ => NormedSpace.exp (r • B x)
    let V := fun r : ℝ => NormedSpace.exp (r • (-B x))
    let C := fun r => U r * W x * V r
    have c0 : C 0 = W x := by simp [C,U,V]
    have hc : HasDerivAt C (B x * W x - W x * B x) 0 := by
      convert ((hasDerivAt_exp_smul_const' (B x) (0 : ℝ)).mul_const (W x)).mul
          (hasDerivAt_exp_smul_const (-B x) (0 : ℝ)) using 1
      simp [sub_eq_add_neg]
    have heq : F ∘ C = fun _ => F (W x) := by
      funext r
      change ((U r * W x * V r).charpoly).eval z = _
      rw [Matrix.charpoly_mul_comm, ← mul_assoc]
      have vu : V r * U r = 1 := by
        dsimp [U,V]
        rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_left]
        simp
      rw [vu, one_mul]
    have hf := (hd (W x)).hasFDerivAt
    have hc' := ((c0 ▸ hf : HasFDerivAt F (fderiv ℝ F (W x)) (C 0))).comp_hasDerivAt 0 hc
    rw [heq] at hc'
    rw [← hc'.unique (hasDerivAt_const (0 : ℝ) (F (W x)))]
    exact hf.comp_hasDerivAt x (h x)
  exact is_const_of_deriv_eq_zero (fun x => (hz x).differentiableAt) (fun x => (hz x).deriv) s t

/-- Generator of the von Neumann equation for a fixed Hamiltonian and real ℏ. -/
def hamiltonianGenerator (H : M) (ℏ : ℝ) : M := (-Complex.I / (ℏ : ℂ)) • H

/-- Time-evolution operator exp(−itH/ℏ). -/
def propagator (H : M) (ℏ t : ℝ) : M := NormedSpace.exp (t • hamiltonianGenerator H ℏ)

omit [Fintype ι] [DecidableEq ι] in
theorem generator_adjoint {H : M} (hH : H.IsHermitian) (ℏ : ℝ) :
    (hamiltonianGenerator H ℏ)ᴴ = -hamiltonianGenerator H ℏ := by
  simp [hamiltonianGenerator, Matrix.conjTranspose_smul, hH.eq, ← neg_smul, neg_div]

theorem propagator_adjoint {H : M} (hH : H.IsHermitian) (ℏ t : ℝ) :
    (propagator H ℏ t)ᴴ = NormedSpace.exp (t • (-hamiltonianGenerator H ℏ)) := by
  rw [propagator, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul]
  simp [generator_adjoint hH]

/-- Hermitian Hamiltonians exponentiate to unitary matrices. -/
theorem propagator_unitary {H : M} (hH : H.IsHermitian) (ℏ t : ℝ) :
    propagator H ℏ t ∈ unitary M := by
  let +nondep : NormedAlgebra ℚ M := .restrictScalars ℚ ℂ M
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  change (t • hamiltonianGenerator H ℏ)ᴴ = _
  simp [Matrix.conjTranspose_smul, generator_adjoint hH]

/-- The matrix exponential solves the von Neumann initial value equation. -/
theorem unitary_orbit_deriv {H : M} (hH : H.IsHermitian) (ρ : M) (ℏ t : ℝ) :
    let R := fun s => propagator H ℏ s * ρ * (propagator H ℏ s)ᴴ
    HasDerivAt R ((-Complex.I / (ℏ : ℂ)) • (H * R t - R t * H)) t := by
  intro R
  let G := hamiltonianGenerator H ℏ
  let U := propagator H ℏ
  have hU : HasDerivAt U (G * U t) t := hasDerivAt_exp_smul_const' G t
  have hV : HasDerivAt (fun s => (U s)ᴴ) ((U t)ᴴ * (-G)) t := by
    simpa only [U, propagator_adjoint hH, G] using hasDerivAt_exp_smul_const (-G) t
  convert (hU.mul_const ρ).mul hV using 1
  change _ = G * propagator H ℏ t * ρ * _ + _ * (_ * -G)
  dsimp [G, hamiltonianGenerator]
  simp only [R, U, smul_mul_assoc, mul_smul_comm, mul_neg, ← mul_assoc, sub_eq_add_neg, smul_add, smul_neg]

/-- Removing the exponential evolution from any solution gives a constant matrix. -/
theorem von_neumann_solution {H : M} (hH : H.IsHermitian) (ℏ : ℝ) (ρ : ℝ → M)
    (hρ : ∀ t, HasDerivAt ρ ((-Complex.I / (ℏ : ℂ)) • (H * ρ t - ρ t * H)) t) (t : ℝ) :
    ρ t = propagator H ℏ t * ρ 0 * (propagator H ℏ t)ᴴ := by
  let G := hamiltonianGenerator H ℏ
  let U := propagator H ℏ
  let R := fun s => (U s)ᴴ * ρ s * U s
  have hz (s : ℝ) : HasDerivAt R 0 s := by
    have hV : HasDerivAt (fun r => (U r)ᴴ) ((U s)ᴴ * (-G)) s := by
      simpa only [U, propagator_adjoint hH, G] using hasDerivAt_exp_smul_const (-G) s
    have hU : HasDerivAt U (G * U s) s := hasDerivAt_exp_smul_const' G s
    have hr : HasDerivAt ρ (G * ρ s - ρ s * G) s := by
      simpa [G, hamiltonianGenerator, smul_sub] using hρ s
    convert (hV.mul hr).mul hU using 1
    simp only [Pi.mul_apply]
    noncomm_ring
  have eq := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt) (fun s => (hz s).deriv) t 0
  have RR : R 0 = ρ 0 := by simp [R,U,propagator]
  rw [RR] at eq
  have uu : U t * (U t)ᴴ = 1 := (Unitary.mem_iff.mp (propagator_unitary hH ℏ t)).2
  rw [← eq]
  dsimp [R]
  simp only [← mul_assoc]
  rw [mul_assoc, uu, mul_one, one_mul]

/-- Unitary evolution preserves both density conditions. -/
theorem propagator_preserves_density {H ρ : M} (hH : H.IsHermitian) (hρ : ρ.PosSemidef)
    (hn : ρ.trace = 1) (ℏ t : ℝ) :
    let U := propagator H ℏ t
    (U * ρ * Uᴴ).PosSemidef ∧ (U * ρ * Uᴴ).trace = 1 := by
  intro U
  refine ⟨hρ.mul_mul_conjTranspose_same _, ?_⟩
  have vu : Uᴴ * U = 1 := (Unitary.mem_iff.mp (propagator_unitary hH ℏ t)).1
  rw [Matrix.trace_mul_cycle, vu, one_mul, hn]
end Dynamics

end
end Unification.Quantum

#print axioms Unification.Quantum.hbar_pos
#print axioms Unification.Quantum.clockShiftMode_forwardShift
#print axioms Unification.Quantum.weylMode_wrap
#print axioms Unification.Quantum.clockShiftMode_mul
#print axioms Unification.Quantum.weylBasis_apply
#print axioms Unification.Quantum.weylMode_mul
#print axioms Unification.Quantum.weyl_sine_bracket
#print axioms Unification.Quantum.weylMode_translate_periods
#print axioms Unification.Quantum.modular_weyl_sine_bracket
#print axioms Unification.Quantum.rescaled_weyl_bracket
#print axioms Unification.Quantum.poisson_coefficient_limit
#print axioms Unification.Quantum.lax_power_deriv
#print axioms Unification.Quantum.lax_trace_powers
#print axioms Unification.Quantum.lax_isospectral
#print axioms Unification.Quantum.generator_adjoint
#print axioms Unification.Quantum.propagator_adjoint
#print axioms Unification.Quantum.propagator_unitary
#print axioms Unification.Quantum.unitary_orbit_deriv
#print axioms Unification.Quantum.von_neumann_solution
#print axioms Unification.Quantum.propagator_preserves_density
