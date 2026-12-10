import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Functions on a clock are a tensor of its prime-power clocks

Counting stacks dimension from a one-dimensional base, much like a matrix product. A tick on
`ℤ/N` is a joint tick of one clock per prime-power factor of `N`. A function of the tick splits
into a combination of products of functions of the separate clocks. The space of functions has
dimension `N`, the product of the factors' dimensions. The trivial clock `ℤ/1` contributes a
one-dimensional space. This is the tensor unit, so stacking it changes nothing: `1` is the clock
every stack contains. The Fourier transform on `ℤ/N` factors the same way into the transforms of
the pieces.

**THEOREM**. For coprime `m` and `n`, `ZMod (m * n) ≃+* ZMod m × ZMod n`. This is
`ZMod.chineseRemainder`.

**THEOREM**. For coprime `m` and `n`,
`(ZMod (m * n) → ℂ) ≃ₗ[ℂ] (ZMod m → ℂ) ⊗[ℂ] (ZMod n → ℂ)`. On basis vectors,
`pulse a ⊗ pulse b` maps to the pulse of the joint tick. The dimension of the function space is
the period, so the stack has dimension `m * n`.

**THEOREM**. `ZMod 1` is a singleton, so `(ZMod 1 → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] V`, and dimension multiplies
with unit `1`. Over the prime-power factorisation `N = ∏ p^{k_p}`, the iterated stack has
dimension `∏ p^{k_p} = N`, which is the dimension of the functions on `ℤ/N`.

**THEOREM**. Under the Chinese remainder map, each additive character of `ℤ/(mn)` is the product
of a character of `ℤ/m` and a character of `ℤ/n`, and this pairing of frequencies is a bijection.
After reindexing rows by the tick split and columns by the frequency pairing, the DFT matrix of
`ℤ/(mn)` is the Kronecker product of the two DFT matrices.

**BRIDGE** (Good–Thomas). The prime-factor FFT: the transform on a product of coprime periods is
the Kronecker product of the transforms on the factors. The two-factor case is the theorem above.

**BRIDGE** (primon gas). The partition function of the primon gas is the Euler product, a tensor
product over primes.

**BRIDGE** (Bost–Connes). The Bost–Connes system builds its equilibrium states from the same
prime-power decomposition of the positive integers.

**BRIDGE** (tensor rank). The exponent of fast matrix multiplication is a tensor rank.

**THESIS**. A model of complexity as stacked tensor factors over a one-dimensional base, one
factor per prime clock.

## REPORT

**THEOREM**. `tickSplit` is `ZMod.chineseRemainder`. `stackEquiv` is the linear equivalence of the
function space of the joint clock with the tensor product of the function spaces of the pieces,
and it sends `pulse a ⊗ₜ pulse b` to the pulse of the joint tick. `finrank` of the functions on
a clock equals the period. `unitStackEquiv` identifies `(ZMod 1 → ℂ) ⊗[ℂ] V` with `V`. The
iterated stack over `p ↦ p^{k_p}` has `finrank` equal to `N`. `char_factor` writes each additive
character of `ℤ/(mn)` as a product of one character from each factor, `charIndexEquiv` is the
bijection on frequencies, and `dftMatrix_kronecker` is the Kronecker product of the DFT matrices
after that reindexing.

The proofs use `ZMod.chineseRemainder`, `Module.Basis.tensorProduct`, `Basis.piTensorProduct`,
`Module.finrank_tensorProduct`, `TensorProduct.lid`, `ZMod.toCircle`, `ZMod.injective_toCircle`,
`ZMod.stdAddChar`, `ZMod.dft_apply`, `Matrix.kronecker`,
`Nat.prod_primeFactors_coe_pow_factorization`, `Nat.coprime_primes` and `Nat.Coprime.pow`.

The iterated Good–Thomas algorithm beyond two factors, the primon gas, Bost–Connes and the
matrix-multiplication exponent are **BRIDGE**. The reading of complexity as stacked prime clocks
is **THESIS**.
-/

namespace Unification.TensorStack

open scoped BigOperators TensorProduct

noncomputable section

/-! ### Ticks split -/

section Ticks

variable {m n : ℕ}

/-- **DEFINITION** (Chinese remainder, `ZMod.chineseRemainder`). A tick on the joint clock
`ℤ/(mn)` is a pair of ticks, one on each piece. Addition and wrapping split the same way. -/
def tickSplit (h : m.Coprime n) : ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- **DEFINITION**. The tick split as a plain equivalence of tick sets. -/
def tickEquiv (h : m.Coprime n) : ZMod (m * n) ≃ ZMod m × ZMod n := (tickSplit h).toEquiv

theorem tickEquiv_apply (h : m.Coprime n) (x : ZMod (m * n)) : tickEquiv h x = tickSplit h x := rfl

theorem tickEquiv_symm_apply (h : m.Coprime n) (p : ZMod m × ZMod n) :
    (tickEquiv h).symm p = (tickSplit h).symm p := rfl

variable [NeZero m] [NeZero n]

/-- **THEOREM**. The two coordinates of a tick are its residues on the pieces. -/
theorem tickSplit_apply (h : m.Coprime n) (x : ZMod (m * n)) :
    tickSplit h x = (((x.val : ℕ) : ZMod m), ((x.val : ℕ) : ZMod n)) := by
  have hdiv : m.lcm n ∣ m * n := by simp [Nat.lcm_dvd_iff]
  change ZMod.castHom hdiv (ZMod m × ZMod n) x = _
  apply Prod.ext
  · simp [ZMod.castHom_apply]
  · simp [ZMod.castHom_apply]

/-- **THEOREM**. Two numbers give the same joint tick once they give the same tick on every
piece. -/
private theorem cast_eq_cast_iff {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (x y : ℕ) :
    (x : ZMod (m * n)) = (y : ZMod (m * n)) ↔ (x : ZMod m) = (y : ZMod m) ∧ (x : ZMod n) = (y : ZMod n) := by
  simp only [ZMod.natCast_eq_natCast_iff, Nat.modEq_and_modEq_iff_modEq_mul h]

/-- **THEOREM**. A number and its remainder modulo a multiple give the same tick. -/
private theorem cast_mod_dvd {d M : ℕ} [NeZero d] (dd : d ∣ M) (x : ℕ) :
    ((x % M : ℕ) : ZMod d) = (x : ZMod d) := by
  rw [ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd x dd

/-- **THEOREM**. Reading a basis through a reindexing gives the coordinate pulse. -/
private theorem basis_reindex_equivFun {ι ι' M : Type} [Fintype ι] [Finite ι'] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] (b : Module.Basis ι ℂ M) (e : ι ≃ ι') (i' : ι') :
    (b.reindex e).equivFun (b (Equiv.symm e i')) = Finsupp.single i' 1 := by
  rw [Module.Basis.equivFun_apply, ← Module.Basis.reindex_apply, Module.Basis.repr_self]

end Ticks

/-! ### Functions tensor -/

section Stack

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- **DEFINITION**. The unit pulse: the function on the clock `ZMod N` that reads `1` at the
tick `a` and `0` everywhere else. -/
def pulse {N : ℕ} (a : ZMod N) : ZMod N → ℂ := Pi.single a 1

theorem pulse_apply {N : ℕ} (a b : ZMod N) : pulse a b = if b = a then 1 else 0 := by
  simp [pulse, Pi.single_apply]

/-- **DEFINITION**. The stack: the function space of the joint clock, read as the tensor
product of the function spaces of the pieces. -/
def stackEquiv (h : m.Coprime n) :
    (ZMod m → ℂ) ⊗[ℂ] (ZMod n → ℂ) ≃ₗ[ℂ] (ZMod (m * n) → ℂ) :=
  (((Pi.basisFun ℂ (ZMod m)).tensorProduct (Pi.basisFun ℂ (ZMod n))).reindex
    (Equiv.symm (tickEquiv h))).equivFun

/-- **THEOREM**. On basis vectors the stack is `pulse a ⊗ pulse b ↦ pulse (tickSplit (a, b))`:
the pulses of the joint clock are the products of the pulses of the pieces. -/
theorem stackEquiv_delta (h : m.Coprime n) (a : ZMod m) (b : ZMod n) :
    stackEquiv h (pulse a ⊗ₜ[ℂ] pulse b) = pulse ((tickSplit h).symm (a, b)) := by
  have hb : ((Pi.basisFun ℂ (ZMod m)).tensorProduct (Pi.basisFun ℂ (ZMod n))).reindex
      (Equiv.symm (tickEquiv h)) ((tickSplit h).symm (a, b)) = pulse a ⊗ₜ[ℂ] pulse b := by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm_apply, tickEquiv_apply,
      (tickSplit h).apply_symm_apply, Module.Basis.tensorProduct_apply, Pi.basisFun_apply,
      Pi.basisFun_apply]
    rfl
  rw [stackEquiv, ← hb, Module.Basis.reindex_apply _ _ _, basis_reindex_equivFun]
  funext y
  simp [pulse_apply, Finsupp.single_apply, eq_comm]

/-- **THEOREM**. A product of a function of the `m`-clock and a function of the `n`-clock
is the product of the two readings on the joint clock. -/
theorem stackEquiv_tmul (h : m.Coprime n) (u : ZMod m → ℂ) (v : ZMod n → ℂ) :
    stackEquiv h (u ⊗ₜ[ℂ] v) = fun x => u (tickSplit h x).1 * v (tickSplit h x).2 := by
  have lift : (stackEquiv h : (ZMod m → ℂ) ⊗[ℂ] (ZMod n → ℂ) →ₗ[ℂ] (ZMod (m * n) → ℂ)) =
      TensorProduct.lift (LinearMap.mk₂ ℂ
        (fun (u : ZMod m → ℂ) (v : ZMod n → ℂ) (x : ZMod (m * n)) =>
          u (tickSplit h x).1 * v (tickSplit h x).2)
        (by intro u₁ u₂ v; funext x; simp [add_mul])
        (by intro c u v; funext x; simp [Pi.smul_apply, smul_eq_mul, mul_assoc])
        (by intro u v₁ v₂; funext x; simp [mul_add])
        (by intro c u v; funext x; simp [Pi.smul_apply, smul_eq_mul, mul_left_comm])) := by
    refine Module.Basis.ext
      (b := (Pi.basisFun ℂ (ZMod m)).tensorProduct (Pi.basisFun ℂ (ZMod n))) ?_
    rintro ⟨a, b⟩
    rw [Module.Basis.tensorProduct_apply, TensorProduct.lift.tmul, Pi.basisFun_apply,
      Pi.basisFun_apply]
    change stackEquiv h (pulse a ⊗ₜ[ℂ] pulse b) =
      fun x => pulse a (tickSplit h x).1 * pulse b (tickSplit h x).2
    rw [stackEquiv_delta, ← tickEquiv_symm_apply]
    funext x
    simp only [pulse_apply]
    have hiff :
        x = (tickEquiv h).symm (a, b) ↔
          (tickSplit h x).1 = a ∧ (tickSplit h x).2 = b := by
      rw [eq_comm, (tickEquiv h).symm_apply_eq, eq_comm, tickEquiv_apply, Prod.ext_iff]
    by_cases hp : (tickSplit h x).1 = a <;> by_cases hq : (tickSplit h x).2 = b <;>
      simp [hp, hq, hiff]
  change (stackEquiv h : (ZMod m → ℂ) ⊗[ℂ] (ZMod n → ℂ) →ₗ[ℂ] (ZMod (m * n) → ℂ)) (u ⊗ₜ[ℂ] v) = _
  rw [lift, TensorProduct.lift.tmul]
  rfl

/-- **THEOREM**. The space of functions on a clock has the clock's period as its dimension. -/
theorem finrank_clock (N : ℕ) [NeZero N] : Module.finrank ℂ (ZMod N → ℂ) = N := by
  rw [Module.finrank_fintype_fun_eq_card, ZMod.card]

/-- **THEOREM**. The dimension of the stack is the product of the dimensions of the pieces. -/
theorem finrank_stack :
    Module.finrank ℂ ((ZMod m → ℂ) ⊗[ℂ] (ZMod n → ℂ)) = m * n := by
  rw [Module.finrank_tensorProduct, finrank_clock, finrank_clock]

/-- **THEOREM**. Every function on the joint clock is a combination of products of functions
on the pieces. -/
theorem stackEquiv_symm_apply (h : m.Coprime n) (f : ZMod (m * n) → ℂ) :
    (stackEquiv h).symm f = ∑ a, ∑ b, f ((tickSplit h).symm (a, b)) •
      (pulse a ⊗ₜ[ℂ] pulse b) := by
  classical
  rw [stackEquiv, Module.Basis.equivFun_symm_apply]
  have hb :
      ∀ i,
        ((Pi.basisFun ℂ (ZMod m)).tensorProduct (Pi.basisFun ℂ (ZMod n))).reindex
            (Equiv.symm (tickEquiv h)) i =
          pulse (tickSplit h i).1 ⊗ₜ[ℂ] pulse (tickSplit h i).2 := fun i => by
    rw [Module.Basis.reindex_apply, Equiv.symm_symm_apply, tickEquiv_apply,
      Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
    rfl
  simp_rw [hb, ← (tickEquiv h).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [tickEquiv_symm_apply, (tickSplit h).apply_symm_apply]

end Stack

/-! ### Characters factor -/

section Characters

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- **DEFINITION**. The frequency of a character of the joint clock, read off on each clock:
the joint frequency `k` appears as `k / n` on the `m`-clock and as `k / m` on the `n`-clock. -/
def charIndex (h : m.Coprime n) (k : ZMod (m * n)) : ZMod m × ZMod n :=
  ((k.val : ZMod m) * (((ZMod.unitOfCoprime n h.symm)⁻¹ : (ZMod m)ˣ) : ZMod m),
    (k.val : ZMod n) * (((ZMod.unitOfCoprime m h)⁻¹ : (ZMod n)ˣ) : ZMod n))

/-- **THEOREM**. A coprime number is invertible modulo the modulus. -/
private theorem unit_inv_mul {a b : ℕ} [NeZero b] (h : a.Coprime b) :
    (((ZMod.unitOfCoprime a h)⁻¹ : (ZMod b)ˣ) : ZMod b) * (a : ZMod b) = 1 := by
  rw [← ZMod.coe_unitOfCoprime a h]
  exact Units.inv_mul (ZMod.unitOfCoprime a h)

private theorem unit_mul_inv {a b : ℕ} [NeZero b] (h : a.Coprime b) :
    (a : ZMod b) * (((ZMod.unitOfCoprime a h)⁻¹ : (ZMod b)ˣ) : ZMod b) = 1 := by
  rw [mul_comm]
  exact unit_inv_mul h

/-- **THEOREM**. Reading the joint frequency on the `m`-clock and scaling by `n` returns the
joint frequency modulo `m`; likewise on the `n`-clock with `m`. -/
private theorem charIndex_mul (h : m.Coprime n) (k : ZMod (m * n)) :
    (((charIndex h k).1.val * n : ℕ) : ZMod m) = (k.val : ZMod m) ∧
      (((charIndex h k).2.val * m : ℕ) : ZMod n) = (k.val : ZMod n) := by
  constructor
  · rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    show ((k.val : ZMod m) * (((ZMod.unitOfCoprime n h.symm)⁻¹ : (ZMod m)ˣ) : ZMod m)) * (n : ZMod m) =
      (k.val : ZMod m)
    rw [mul_assoc, unit_inv_mul h.symm, mul_one]
  · rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    show ((k.val : ZMod n) * (((ZMod.unitOfCoprime m h)⁻¹ : (ZMod n)ˣ) : ZMod n)) * (m : ZMod n) =
      (k.val : ZMod n)
    rw [mul_assoc, unit_inv_mul h, mul_one]

/-- **THEOREM**. The pair of frequencies recombines into the joint frequency. -/
private theorem charIndex_eq (h : m.Coprime n) (k : ZMod (m * n)) :
    (((charIndex h k).1.val * n + (charIndex h k).2.val * m : ℕ) : ZMod (m * n)) =
      (k.val : ZMod (m * n)) := by
  have hmul := charIndex_mul h k
  have h1 : (((charIndex h k).1.val : ℕ) : ZMod m) * (n : ZMod m) = (k.val : ZMod m) := by
    rw [← Nat.cast_mul]
    exact hmul.1
  have h2 : (((charIndex h k).2.val : ℕ) : ZMod n) * (m : ZMod n) = (k.val : ZMod n) := by
    rw [← Nat.cast_mul]
    exact hmul.2
  rw [cast_eq_cast_iff h]
  constructor
  · simp only [Nat.cast_add, Nat.cast_mul]
    linear_combination h1 + ((charIndex h k).2.val : ZMod m) • ZMod.natCast_self m
  · simp only [Nat.cast_add, Nat.cast_mul]
    linear_combination h2 + ((charIndex h k).1.val : ZMod n) • ZMod.natCast_self n

/-- **THEOREM**. A character of one clock is the character of the joint clock with its
frequency scaled by the other period. -/
private theorem toCircle_lift_left {m n : ℕ} [NeZero m] [NeZero n] (j : ℕ) :
    ZMod.toCircle (N := m) ((j : ℕ) : ZMod m) =
      ZMod.toCircle (N := m * n) ((j * n : ℕ) : ZMod (m * n)) := by
  refine Circle.coe_injective ?_
  rw [ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  push_cast
  ring

private theorem toCircle_lift_right {m n : ℕ} [NeZero m] [NeZero n] (j : ℕ) :
    ZMod.toCircle (N := n) ((j : ℕ) : ZMod n) =
      ZMod.toCircle (N := m * n) ((j * m : ℕ) : ZMod (m * n)) := by
  refine Circle.coe_injective ?_
  rw [ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  push_cast
  ring

/-- **THEOREM** (Good–Thomas character factorisation). A character of the joint clock is the
product of one character of each clock: `χ_k (x) = χ_{k/n}(x mod m) · χ_{k/m}(x mod n)`. -/
theorem char_factor (h : m.Coprime n) (k x : ZMod (m * n)) :
    ZMod.toCircle (k * x) =
      ZMod.toCircle (N := m) ((charIndex h k).1 * (tickSplit h x).1) *
        ZMod.toCircle (N := n) ((charIndex h k).2 * (tickSplit h x).2) := by
  have kx : (k * x : ZMod (m * n)) = ((k.val * x.val : ℕ) : ZMod (m * n)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have A : ZMod.toCircle (N := m) ((charIndex h k).1 * ((x.val : ℕ) : ZMod m)) =
      ZMod.toCircle (N := m) (((charIndex h k).1.val * x.val : ℕ) : ZMod m) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  have B : ZMod.toCircle (N := n) ((charIndex h k).2 * ((x.val : ℕ) : ZMod n)) =
      ZMod.toCircle (N := n) (((charIndex h k).2.val * x.val : ℕ) : ZMod n) := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hmul := ((ZMod.natCast_eq_natCast_iff _ _ _).mp (charIndex_eq h k)).mul_right x.val
  have hmul' : (charIndex h k).1.val * x.val * n + (charIndex h k).2.val * x.val * m ≡
      k.val * x.val [MOD m * n] := by
    rw [show (charIndex h k).1.val * x.val * n + (charIndex h k).2.val * x.val * m =
      ((charIndex h k).1.val * n + (charIndex h k).2.val * m) * x.val from by ring]
    exact hmul
  rw [tickSplit_apply, kx, A, B,
    toCircle_lift_left (m := m) (n := n) ((charIndex h k).1.val * x.val),
    toCircle_lift_right (m := m) (n := n) ((charIndex h k).2.val * x.val),
    ← (ZMod.toCircle (N := m * n)).map_add_eq_mul, ← Nat.cast_add]
  refine congrArg (ZMod.toCircle (N := m * n)) ?_
  rw [ZMod.natCast_eq_natCast_iff]
  exact hmul'.symm

/-- **DEFINITION**. Frequencies pair up: the frequency of a joint character is a pair of
frequencies, one per clock, and `(a, b)` comes from the joint frequency `a · n + b · m`. -/
def charIndexEquiv (h : m.Coprime n) : ZMod (m * n) ≃ ZMod m × ZMod n where
  toFun := charIndex h
  invFun p := ((p.1.val * n + p.2.val * m : ℕ) : ZMod (m * n))
  left_inv k := by
    show (((charIndex h k).1.val * n + (charIndex h k).2.val * m : ℕ) : ZMod (m * n)) = k
    exact (charIndex_eq h k).trans (ZMod.natCast_zmod_val k)
  right_inv p := by
    have hm : (((p.1.val * n + p.2.val * m) % (m * n) : ℕ) : ZMod m) =
        ((p.1.val * n : ℕ) : ZMod m) := by
      rw [cast_mod_dvd (dvd_mul_right m n), Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        ZMod.natCast_self m, mul_zero, add_zero]
    have hn : (((p.1.val * n + p.2.val * m) % (m * n) : ℕ) : ZMod n) =
        ((p.2.val * m : ℕ) : ZMod n) := by
      rw [cast_mod_dvd (dvd_mul_left n m), Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        ZMod.natCast_self n, mul_zero, zero_add]
    show charIndex h (((p.1.val * n + p.2.val * m : ℕ) : ZMod (m * n))) = p
    simp only [charIndex, ZMod.val_natCast, hm, hn, Nat.cast_mul, mul_assoc, unit_mul_inv h,
      unit_mul_inv h.symm, mul_one, ZMod.natCast_zmod_val]

/-- **THEOREM**. The pairing of frequencies is a bijection onto the characters of the joint
clock: distinct pairs of characters give distinct characters of the joint clock, and
`char_factor` shows every joint character arises this way. -/
theorem char_pair_injective (h : m.Coprime n) :
    Function.Injective (fun (p : ZMod m × ZMod n) (x : ZMod (m * n)) =>
      ZMod.toCircle (N := m) (p.1 * (tickSplit h x).1) *
        ZMod.toCircle (N := n) (p.2 * (tickSplit h x).2)) := by
  intro p q hpq
  have h1 := congrFun hpq 1
  dsimp only at h1
  have h11 : (tickSplit h 1).1 = 1 ∧ (tickSplit h 1).2 = 1 := by
    rw [tickSplit_apply]
    simp
  rw [h11.1, h11.2, ← ZMod.natCast_zmod_val p.1, ← ZMod.natCast_zmod_val p.2,
    ← ZMod.natCast_zmod_val q.1, ← ZMod.natCast_zmod_val q.2] at h1
  simp only [mul_one] at h1
  rw [toCircle_lift_left (m := m) (n := n) p.1.val, toCircle_lift_right (m := m) (n := n) p.2.val,
    toCircle_lift_left (m := m) (n := n) q.1.val, toCircle_lift_right (m := m) (n := n) q.2.val,
    ← (ZMod.toCircle (N := m * n)).map_add_eq_mul, ← (ZMod.toCircle (N := m * n)).map_add_eq_mul] at h1
  have h2 := ZMod.injective_toCircle h1
  rw [← Nat.cast_add, ← Nat.cast_add] at h2
  have hsym (r : ZMod m × ZMod n) :
      (charIndexEquiv h).symm r = ((r.1.val * n + r.2.val * m : ℕ) : ZMod (m * n)) := rfl
  rw [← (charIndexEquiv h).apply_symm_apply p, hsym p, h2, ← hsym q]
  exact (charIndexEquiv h).apply_symm_apply q

/-- **DEFINITION**. The DFT matrix of the clock `ZMod N`: the entry in row `k`, column `j` is
the standard character on the tick `j · k`, reversed in sign as in `ZMod.dft`. -/
def dftMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun k j => ZMod.stdAddChar (-(j * k))

/-- **THEOREM**. `ZMod.dft` is application of the DFT matrix. -/
theorem dft_eq_matrix (N : ℕ) [NeZero N] (Φ : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft Φ k = ∑ j, dftMatrix N k j * Φ j := by
  rw [ZMod.dft_apply]
  simp [dftMatrix, smul_eq_mul]

/-- **THEOREM** (Good–Thomas). After reindexing rows by the tick split and columns by the
frequency pairing, the DFT matrix of the joint clock is the Kronecker product of the DFT
matrices of the two clocks. -/
theorem dftMatrix_kronecker (h : m.Coprime n) :
    (dftMatrix (m * n)).submatrix
        (fun p : ZMod n × ZMod m => Equiv.symm (tickEquiv h) (p.2, p.1))
        (fun p : ZMod n × ZMod m => Equiv.symm (charIndexEquiv h) (p.2, p.1)) =
      Matrix.kronecker (dftMatrix n) (dftMatrix m) := by
  ext ⟨k₂, k₁⟩ ⟨j₂, j₁⟩
  simp only [Matrix.submatrix_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, dftMatrix]
  have ht : charIndex h (Equiv.symm (charIndexEquiv h) (j₁, j₂)) = (j₁, j₂) :=
    Equiv.apply_symm_apply (charIndexEquiv h) (j₁, j₂)
  have hx : tickSplit h (Equiv.symm (tickEquiv h) (k₁, k₂)) = (k₁, k₂) :=
    (tickSplit h).apply_symm_apply _
  have hx1 : (tickSplit h (-(Equiv.symm (tickEquiv h) (k₁, k₂)))).1 = -k₁ := by
    rw [map_neg, hx]
    simp
  have hx2 : (tickSplit h (-(Equiv.symm (tickEquiv h) (k₁, k₂)))).2 = -k₂ := by
    rw [map_neg, hx]
    simp
  change ((ZMod.toCircle (N := m * n)
      (-(Equiv.symm (charIndexEquiv h) (j₁, j₂) * Equiv.symm (tickEquiv h) (k₁, k₂))) : ℂ)) =
    ((ZMod.toCircle (N := n) (-(j₂ * k₂)) : ℂ) * (ZMod.toCircle (N := m) (-(j₁ * k₁)) : ℂ))
  rw [show -(Equiv.symm (charIndexEquiv h) (j₁, j₂) * Equiv.symm (tickEquiv h) (k₁, k₂)) =
    Equiv.symm (charIndexEquiv h) (j₁, j₂) * -(Equiv.symm (tickEquiv h) (k₁, k₂)) from by ring,
    char_factor h _ _, ht, hx1, hx2]
  dsimp only
  have hn2 : ZMod.toCircle (N := n) (-(j₂ * k₂)) = ZMod.toCircle (N := n) (j₂ * -k₂) := by
    congr 1
    ring
  have hm2 : ZMod.toCircle (N := m) (-(j₁ * k₁)) = ZMod.toCircle (N := m) (j₁ * -k₁) := by
    congr 1
    ring
  rw [hn2, hm2, Circle.coe_mul, mul_comm]

end Characters

/-! ### The trivial clock is the unit -/

section Unit

/-- **DEFINITION**. Stacking the trivial clock `ℤ/1` on any complex vector space changes
nothing: its function space is `ℂ`, the tensor unit. -/
def unitStackEquiv (V : Type) [AddCommGroup V] [Module ℂ V] :
    (ZMod 1 → ℂ) ⊗[ℂ] V ≃ₗ[ℂ] V :=
  (LinearEquiv.rTensor V (LinearEquiv.funUnique (ZMod 1) ℂ ℂ)) ≪≫ₗ TensorProduct.lid ℂ V

/-- **THEOREM**. The trivial clock is a single tick, so its function space has dimension `1`. -/
theorem card_one : Fintype.card (ZMod 1) = 1 := by simp

/-- **THEOREM**. Stacking the trivial clock multiplies the dimension by `1`. -/
theorem finrank_unitStack (V : Type) [AddCommGroup V] [Module ℂ V] :
    Module.finrank ℂ ((ZMod 1 → ℂ) ⊗[ℂ] V) = Module.finrank ℂ V := by
  rw [Module.finrank_tensorProduct, finrank_clock, one_mul]

/-- **THEOREM**. Stacking the trivial clock changes nothing: its pulse times any vector is
that vector. -/
theorem unitStackEquiv_tmul (V : Type) [AddCommGroup V] [Module ℂ V] (v : V) :
    unitStackEquiv V (pulse 0 ⊗ₜ[ℂ] v) = v := by
  rw [unitStackEquiv, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
    LinearEquiv.funUnique_apply, TensorProduct.lid_tmul, Function.eval_apply, pulse_apply]
  split_ifs with h
  · exact one_smul _ _
  · exact False.elim (h (Subsingleton.elim _ _))

end Unit

/-! ### The stack over the prime-power factorisation -/

section Factorisation

/-- **DEFINITION**. The period of the prime-power clock of a prime `p ∣ N`: `p^{k_p}`, where
`k_p` is the number of factors `p` in `N`. -/
def primePower (N : ℕ) (p : ℕ) : ℕ := p ^ N.factorization p

/-- **DEFINITION**. The functions on the prime-power clock of a prime `p ∣ N`. -/
abbrev primeClockSpace (N : ℕ) (p : N.primeFactors) : Type :=
  ZMod (primePower N (p : ℕ)) → ℂ

local instance (N : ℕ) (p : N.primeFactors) : NeZero (primePower N (p : ℕ)) :=
  ⟨pow_ne_zero _ (Nat.Prime.ne_zero (Nat.prime_of_mem_primeFactors p.property))⟩

/-- **DEFINITION**. The stack over the prime-power factorisation: one tensor factor per prime
power `p^{k_p} ∥ N`. -/
abbrev primeStack (N : ℕ) : Type := ⨂[ℂ] p : N.primeFactors, primeClockSpace N p

/-- **DEFINITION**. The tick of each prime-power clock. -/
def factorTick (N : ℕ) (x : ZMod N) : ∀ p : N.primeFactors, ZMod (primePower N (p : ℕ)) :=
  fun _ => (x.val : ℕ)

/-- **THEOREM**. A number is determined modulo a least common multiple by its residues
modulo each factor. -/
private theorem modEq_finset_lcm {ι : Type*} (s : Finset ι) (f : ι → ℕ) {a b : ℕ} :
    a ≡ b [MOD s.lcm f] ↔ ∀ i ∈ s, a ≡ b [MOD f i] := by
  classical
  induction s using Finset.induction with
  | empty => simp [Finset.lcm_empty, Nat.modEq_one]
  | insert x s _ ih =>
    rw [Finset.lcm_insert, lcm_eq_nat_lcm, ← Nat.modEq_and_modEq_iff_modEq_lcm,
      Finset.forall_mem_insert, ih]

/-- **THEOREM**. The prime powers of a factorisation are pairwise coprime. -/
private theorem prime_powers_coprime (N : ℕ) :
    Set.Pairwise (↑N.primeFactors : Set ℕ) (Function.onFun Nat.Coprime (primePower N)) := by
  intro x hx y hy hxy
  exact Nat.Coprime.pow _ _ <| (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hx)
    (Nat.prime_of_mem_primeFactors hy)).mpr hxy

/-- **THEOREM**. The prime powers of the factorisation are pairwise coprime and multiply to
`N`, so their least common multiple is `N`. -/
private theorem lcm_prime_powers (N : ℕ) (hN : N ≠ 0) :
    N.primeFactors.lcm (primePower N) = N := by
  rw [Finset.lcm_eq_prod (prime_powers_coprime N)]
  exact (Nat.prod_primeFactors_pow_factorization hN).symm

/-- **THEOREM**. `N` is the product `∏ p^{k_p}` over its prime factors. -/
theorem prod_prime_powers (N : ℕ) (hN : N ≠ 0) :
    ∏ p : N.primeFactors, primePower N (p : ℕ) = N :=
  (Nat.prod_primeFactors_coe_pow_factorization hN).symm

/-- **THEOREM** (Chinese remainder, iterated). A tick is determined by its readings on the
prime-power clocks. -/
theorem factorTick_injective (N : ℕ) (hN : N ≠ 0) : Function.Injective (factorTick N) := by
  have : NeZero N := ⟨hN⟩
  intro x y hxy
  have hmod : ∀ p ∈ N.primeFactors, x.val ≡ y.val [MOD primePower N p] := by
    intro p hp
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrFun hxy ⟨p, hp⟩)
  have hl : x.val ≡ y.val [MOD N.primeFactors.lcm (primePower N)] :=
    (modEq_finset_lcm _ _).mpr hmod
  rw [lcm_prime_powers N hN] at hl
  apply ZMod.val_injective
  rw [Nat.ModEq, Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt y.val_lt] at hl
  exact hl

/-- **THEOREM**. The prime-power clocks are in bijection with the joint clock. -/
theorem factorTick_bijective (N : ℕ) (hN : N ≠ 0) : Function.Bijective (factorTick N) := by
  have : NeZero N := ⟨hN⟩
  classical
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨factorTick_injective N hN, ?_⟩
  rw [ZMod.card, Fintype.card_pi]
  simp only [ZMod.card]
  exact (prod_prime_powers N hN).symm

/-- **DEFINITION**. The joint tick as a function of the prime-power ticks. -/
def factorTickEquiv (N : ℕ) (hN : N ≠ 0) :
    ZMod N ≃ ∀ p : N.primeFactors, ZMod (primePower N (p : ℕ)) :=
  Equiv.ofBijective (factorTick N) (factorTick_bijective N hN)

/-- **THEOREM**. The joint tick with prescribed prime-power readings reduces to those
readings on every prime-power clock. -/
theorem factorTickEquiv_symm (N : ℕ) (hN : N ≠ 0)
    (a : ∀ p : N.primeFactors, ZMod (primePower N (p : ℕ))) (p : N.primeFactors) :
    (((Equiv.symm (factorTickEquiv N hN) a).val : ℕ) : ZMod (primePower N (p : ℕ))) = a p :=
  congrFun (Equiv.apply_symm_apply (factorTickEquiv N hN) a) p

/-- **DEFINITION**. The iterated stack is the function space of the whole clock. -/
def factorStackEquiv (N : ℕ) [NeZero N] (hN : N ≠ 0) :
    primeStack N ≃ₗ[ℂ] (ZMod N → ℂ) :=
  ((Basis.piTensorProduct (fun p : N.primeFactors =>
    Pi.basisFun ℂ (ZMod (primePower N (p : ℕ))))).reindex
    (Equiv.symm (factorTickEquiv N hN))).equivFun

/-- **THEOREM**. On basis vectors the iterated stack sends the product of the pulses of the
prime-power clocks to the pulse of the joint tick. -/
theorem factorStackEquiv_tprod (N : ℕ) [NeZero N] (hN : N ≠ 0)
    (a : ∀ p : N.primeFactors, ZMod (primePower N (p : ℕ))) :
    factorStackEquiv N hN (⨂ₜ[ℂ] p, pulse (a p)) =
      pulse (Equiv.symm (factorTickEquiv N hN) a) := by
  classical
  have hb : (Basis.piTensorProduct (fun p : N.primeFactors =>
      Pi.basisFun ℂ (ZMod (primePower N (p : ℕ))))).reindex (Equiv.symm (factorTickEquiv N hN))
        (Equiv.symm (factorTickEquiv N hN) a) = ⨂ₜ[ℂ] p, pulse (a p) := by
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Basis.piTensorProduct_apply]
    simp_rw [Pi.basisFun_apply]
    rfl
  rw [factorStackEquiv, ← hb, Module.Basis.reindex_apply, basis_reindex_equivFun]
  funext y
  simp [pulse_apply, Finsupp.single_apply, eq_comm]

/-- **THEOREM**. The dimension of the stack is the product of the prime powers. -/
theorem finrank_primeStack (N : ℕ) :
    Module.finrank ℂ (primeStack N) = ∏ p : N.primeFactors, primePower N (p : ℕ) := by
  classical
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct (fun p : N.primeFactors =>
    Pi.basisFun ℂ (ZMod (primePower N (p : ℕ))))), Fintype.card_pi]
  simp only [ZMod.card]

/-- **THEOREM**. The dimension of the iterated stack is `∏ p^{k_p} = N`, the dimension of
the function space on the whole clock. -/
theorem finrank_primeStack_eq (N : ℕ) [NeZero N] (hN : N ≠ 0) :
    Module.finrank ℂ (primeStack N) = N := by
  rw [finrank_primeStack, prod_prime_powers N hN]

end Factorisation

#print axioms tickEquiv_apply
#print axioms tickEquiv_symm_apply
#print axioms tickSplit_apply
#print axioms cast_eq_cast_iff
#print axioms cast_mod_dvd
#print axioms basis_reindex_equivFun
#print axioms pulse_apply
#print axioms stackEquiv_delta
#print axioms stackEquiv_tmul
#print axioms finrank_clock
#print axioms finrank_stack
#print axioms stackEquiv_symm_apply
#print axioms unit_inv_mul
#print axioms unit_mul_inv
#print axioms charIndex_mul
#print axioms charIndex_eq
#print axioms toCircle_lift_left
#print axioms toCircle_lift_right
#print axioms char_factor
#print axioms char_pair_injective
#print axioms dft_eq_matrix
#print axioms dftMatrix_kronecker
#print axioms card_one
#print axioms finrank_unitStack
#print axioms unitStackEquiv_tmul
#print axioms modEq_finset_lcm
#print axioms prime_powers_coprime
#print axioms lcm_prime_powers
#print axioms prod_prime_powers
#print axioms factorTick_injective
#print axioms factorTick_bijective
#print axioms factorTickEquiv_symm
#print axioms factorStackEquiv_tprod
#print axioms finrank_primeStack
#print axioms finrank_primeStack_eq

end

end Unification.TensorStack
