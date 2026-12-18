import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic
import Unification.MeasurementAsErasure
import Unification.RecordRequiresErasure
import Unification.TimeFromReversibleWhole

/-!
# Problem of Time as a Feature: Change Without Landauer Time vs. Registered Clocks

Formalizes the distinction between reversible change in a whole and thermodynamic clock time at a
finite cut: the whole undergoes reversible unitary/bijective evolution without accruing Landauer
time (change = reversible transformation, time = registered merging). The Wheeler–DeWitt
constraint `H Ψ = 0` appears as a special stationary frame, not the general model of the whole;
time exists at cuts as paid registrations.

## Mathematical Scope & Physics Status

Every theorem below is a finite-dimensional statement about complex matrices (`Matrix ι ι ℂ`),
finite cuts (`TimeFromReversibleWhole.FiniteCut`), block-diagonalisation pinches
(`MeasurementAsErasure.pinch`), and finite-register Landauer bounds (`RecordRequiresErasure`,
`Landauer`).

- **CONJECTURE (physics identifications):** identifying the finite-dimensional unitary evolution
  `U(t) = exp(-i H t)` with the reversible whole of quantum gravity, identifying the zero-energy
  subspace `H Ψ = 0` with the Wheeler–DeWitt constraint, identifying reading a clock with
  block-diagonalisation at a physical cut, and identifying thermodynamic clock cost with
  `Landauer.ThermalBath` dissipation are **physical conjectures**, not proved physics.
- **Prior art (Part 2):** the conditional relational-evolution identity in the stationary
  `H Ψ = 0` frame formalizes known physics due to **Page & Wootters (1983)**,
  *"Evolution without evolution: Dynamics described by stationary observables"*,
  Phys. Rev. D 27, 2885 (specialized here to a finite cyclic clock `ZMod c`).

## Main Results

1. **Section 1 — Change Without Time (Reversible Unitary Whole, `U(t) = exp(-i H t)`):**
   - `unitaryExp hH t` defines `exp(-i t H)` via the spectral decomposition of any finite-dim
     Hermitian Hamiltonian `H`, satisfies `U(0) = 1`, `U(t + s) = U(t) U(s)`, unitarity
     `Uᴴ U = U Uᴴ = 1`, and the Schrödinger equation `d/dt U(t) = -i H U(t)`
     (`unitaryExp_hasDerivAt_entry`).
   - **Global observables genuinely change:** `exists_changing_observable_of_distinct_eigenvalues`
     proves that whenever `H` has distinct eigenvalues `λ₁ ≠ λ₂` and `exp(-i t (λ₁ - λ₂)) ≠ 1`,
     there exist a density matrix `ρ` (the proof constructs a pure witness `pureDensity`) and a
     Hermitian observable `A` whose expectation value strictly changes
     (`expectation A (evolveDensity hH t ρ) ≠ expectation A ρ`). A concrete 2-level witness
     (`qubitHz`, `qubitSx`, `qubitPlus`, `t = π / 2`) exhibits `U ≠ 1` and `⟨σ_x⟩` changing from
     `1` to `-1`.
   - **Constant unitary entropy alongside separate zero-heat permutation models:** along any unitary
     evolution, von Neumann entropy, purity, and Rényi-2 entropy are strictly constant
     (`vonNeumann_evolveDensity`) and evolution is a bijection on `DensityMatrix ι`; on separate
     finite reversible permutation models, `cutTime` of the identity cut stays `0` for all `k`
     (`cutTime_identityCut_eq_zero`), and there exists a zero-heat (`heat = 0`)
     `ThermodynamicProcess` implementing any finite permutation on probability distributions.
   - **Contrast (`contrast_identity_vs_nontrivial_reversible_evolution`):** juxtaposes identity
     qubit evolution (`H = 0`, `U = 1`, no observable change, constant entropy, plus `cutTime = 0`
     for `Equiv.refl Bool`, with no heat conjunct) with nontrivial reversible qubit evolution
     (`H_z`, `t = π / 2`, `U ≠ 1`, observable change on a witness, constant entropy, bijectivity)
     presented alongside a separate zero-heat Boolean swap model (without supplying a thermodynamic
     implementation linking the qubit evolution to the Boolean swap).
   - **Wheeler–DeWitt special frame (`wheelerDeWitt_stationary_frame`):** states `H Ψ = 0` as a
     special energy-eigenstate frame in which `U(t) Ψ = Ψ` and all global expectations are
     stationary (change is relational only), not as the general model of the whole.

2. **Section 2 — Page–Wootters Conditioning (Special Stationary Frame `H Ψ = 0`; Prior Art:
   Page & Wootters 1983):**
   - On a finite cyclic clock `ZMod c` (`[NeZero c]`) with orthonormal time eigenbasis `|t⟩`,
     `clockHamiltonian c` is Hermitian and generates the cyclic shift unitary `clockShift c`:
     `unitaryExp (clockHamiltonian_isHermitian c) 1 = clockShift c`.
   - For the total Hamiltonian `H_tot = H_c ⊗ 1 + 1 ⊗ H_s`, `unitaryExp hHtot 1 = S_c ⊗ U_s`
     where `U_s = exp(-i H_s)`.
   - `pageWootters_relational_evolution`: any stationary state `H_tot Ψ = 0` has conditional
     system states `ψ(t) ∝ (⟨t| ⊗ 1) Ψ` obeying the exact relational evolution identity
     `ψ(t + 1) = U_s ψ(t)` and `ψ(t + n) = U_s^n ψ(t)` for all `t : ZMod c`, `n : ℕ`.
   - `pwHistoryVec` / `pwHistoryDensity`: explicitly constructs normalized solutions to
     `H_tot Ψ = 0` for every clock-commensurate system Hamiltonian `H_s` and unit initial state
     `ψ₀`, with exact uniform clock distribution on `ZMod c`.

3. **Section 3 — Reading the Clock is a Registration (New Content):**
   - `clock_registration_pinch_and_heat`: proves the unitary-dilation / block-diagonalisation
     identities (`MeasurementAsErasure.pinch Prod.fst`), nondecreasing von Neumann entropy
     (`S(ρ) ≤ S(P(ρ))`), and heat lower bounds `≥ k_B T ln 2 · H₂(p_clock)` (or `R` times this) for
     specified overwrite (assuming an independent prior register `pSrc.prod p_clock`), reset, and
     clean-record processes. Strict Page–Wootters bounds (`c ≥ 2`, `H₂ = log₂ c ≥ 1`, strict
     entropy increase, strict purity drop, and `≥ k_B T ln 2 · log₂ c`) are proved separately in
     `pwHistory_clock_registration_strict`.
   - `registered_ticks_advance_cutTime` & `cyclic_clock_registered_ticks_cost`: in the general
     theorem, assuming nonempty memory saturated at `t₀`, doubling of realized histories at every
     step, and a `CutThermodynamicBridge`, `cutTime` advances by `≥ 1` bit per step and total heat
     is `≥ k_B T ln 2 · n` (note that increasing `cutTime` alone does not imply memory erasure:
     cf. `TimeFromReversibleWhole.passive_cut_unbounded_cutTime_zero_memory_erasure`). In the
     cyclic-clock theorem (`c ≥ 2`), on the bilateral shift `movingSurfaceWhole (ZMod c)` (all
     sequences `ℤ → ZMod c`, not `cyclicClockWhole c`), `cutTime` equals `n · log₂ c`, and both a
     supplied `CutThermodynamicBridge` and `CleanRecordRun` / `DirectCleanRecordRun` export the
     `k_B T ln 2 · n ≤ heat` floor.
   - `unregistered_relational_time_zero_cost_no_arrow`: shows that stationary unitary evolution on
     `ρ_PW` preserves entropy alongside `cutTime = 0` on `cyclicClockWhole c` and existence of a
     separate zero-heat shift permutation process on `ZMod c`.

4. **Section 4 — Countermodels:**
   - `countermodel_trivial_clock_c_eq_one`: a clock with `c = 1` has no distinguishable readings,
     no relational evolution (`ψ(t + 1) = ψ(t)`), trivial pinching, zero entropy change, zero
     heat, and `cutTime = 0` for all `t` (no ticks).
   - `countermodel_unread_reversible_clock`: an explicit `c ≥ 2` qubit Page–Wootters system
     exhibits nontrivial relational evolution (`ψ(1) ≠ ψ(0)`) with constant unitary entropy and
     purity, juxtaposed with `cutTime = 0` on `cyclicClockWhole c` and existence of a separate
     zero-heat permutation process on `ZMod c`.
-/

namespace Unification.StationaryWholeClock

open Matrix Finset Filter
open scoped BigOperators ComplexOrder MatrixOrder Kronecker
open Unification.MeasurementAsErasure

noncomputable section

/-! ## Section 1: Change Without Time (Reversible Unitary Whole `U(t) = exp(-i H t)`) -/

section ChangeWithoutTime

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complex-valued spectral functional calculus `g(H) = U diag(g(λ)) Uᴴ` for a finite-dimensional
Hermitian matrix `H`. -/
def spectralMapC {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (g : ℝ → ℂ) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  U * Matrix.diagonal (fun i => g (hH.eigenvalues i)) * star U

/-- **Basis independence of spectral functional calculus:** if `H = U diag(lam) Uᴴ` for any
unitary matrix `U` and real spectrum `lam : ι → ℝ`, then `spectralMapC hH g = U diag(g ∘ lam) Uᴴ`.
In particular, `unitaryExp` is completely independent of the choice of eigenbasis. -/
theorem spectralMapC_eq_of_unitary_diag {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {U : Matrix ι ι ℂ} (hU₁ : star U * U = 1) (hU₂ : U * star U = 1)
    (lam : ι → ℝ) (hdiag : H = U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U)
    (g : ℝ → ℂ) :
    spectralMapC hH g = U * Matrix.diagonal (fun i => g (lam i)) * star U := by
  set V : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  set eig := hH.eigenvalues
  have hVV₁ : star V * V = 1 := hH.eigenvectorUnitary.2.1
  have hVV₂ : V * star V = 1 := hH.eigenvectorUnitary.2.2
  have hspecV : H = V * Matrix.diagonal (RCLike.ofReal ∘ eig) * star V := by
    simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  set C : Matrix ι ι ℂ := star V * U
  have hCD_raw : Matrix.diagonal (RCLike.ofReal ∘ eig) * C =
      C * Matrix.diagonal (fun i => (lam i : ℂ)) := by
    calc
      Matrix.diagonal (RCLike.ofReal ∘ eig) * C
          = (star V * V) * Matrix.diagonal (RCLike.ofReal ∘ eig) * (star V * U) := by
              rw [hVV₁, Matrix.one_mul]
      _ = star V * H * U := by
              rw [hspecV]; simp only [Matrix.mul_assoc]
      _ = star V * (U * Matrix.diagonal (fun i => (lam i : ℂ)) * star U) * U := by rw [hdiag]
      _ = (star V * U) * Matrix.diagonal (fun i => (lam i : ℂ)) * (star U * U) := by
              simp only [Matrix.mul_assoc]
      _ = C * Matrix.diagonal (fun i => (lam i : ℂ)) := by rw [hU₁, Matrix.mul_one]
  have hCg : Matrix.diagonal (fun i => g (eig i)) * C =
      C * Matrix.diagonal (fun i => g (lam i)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hC0 : C i j = 0
    · simp [hC0]
    · have hent := congrFun (congrFun hCD_raw i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal] at hent
      have hdiff : ((eig i - lam j : ℝ) : ℂ) * C i j = 0 := by
        push_cast
        linear_combination hent
      rcases mul_eq_zero.mp hdiff with heq | h0
      · have hlam : eig i = lam j := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp heq)
        rw [hlam, mul_comm]
      · exact (hC0 h0).elim
  change V * Matrix.diagonal (fun i => g (eig i)) * star V = _
  calc
    V * Matrix.diagonal (fun i => g (eig i)) * star V
        = V * Matrix.diagonal (fun i => g (eig i)) * (star V * (U * star U)) := by
            rw [hU₂, Matrix.mul_one]
    _ = V * (Matrix.diagonal (fun i => g (eig i)) * C) * star U := by
            simp only [C, Matrix.mul_assoc]
    _ = V * (C * Matrix.diagonal (fun i => g (lam i))) * star U := by rw [hCg]
    _ = (V * star V) * U * Matrix.diagonal (fun i => g (lam i)) * star U := by
            simp only [C, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => g (lam i)) * star U := by rw [hVV₂, Matrix.one_mul]

/-- Unitary time-evolution operator `U(t) = exp(-i t H)` generated by a finite-dimensional
Hermitian Hamiltonian `H`. -/
def unitaryExp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) : Matrix ι ι ℂ :=
  spectralMapC hH (fun lam => Complex.exp (-Complex.I * (t : ℂ) * (lam : ℂ)))

/-- `exp(-i · 0 · H) = 1`. -/
theorem unitaryExp_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    unitaryExp hH 0 = 1 := by
  unfold unitaryExp spectralMapC
  simp [hH.eigenvectorUnitary.2.2]

/-- Group law `exp(-i (t + s) H) = exp(-i t H) * exp(-i s H)`. -/
theorem unitaryExp_add {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t s : ℝ) :
    unitaryExp hH (t + s) = unitaryExp hH t * unitaryExp hH s := by
  unfold unitaryExp spectralMapC
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  have hUU : star U * U = 1 := hH.eigenvectorUnitary.2.1
  calc
    U * Matrix.diagonal (fun i => Complex.exp (-Complex.I * ((t + s : ℝ) : ℂ) * (hH.eigenvalues i : ℂ))) * star U
        = U * (Matrix.diagonal (fun i => Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) *
            Matrix.diagonal (fun i => Complex.exp (-Complex.I * (s : ℂ) * (hH.eigenvalues i : ℂ)))) * star U := by
              congr 2
              rw [Matrix.diagonal_mul_diagonal]
              congr 1
              ext i
              rw [← Complex.exp_add]
              congr 1
              push_cast
              ring
    _ = U * Matrix.diagonal (fun i => Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) *
          (star U * U) *
          Matrix.diagonal (fun i => Complex.exp (-Complex.I * (s : ℂ) * (hH.eigenvalues i : ℂ))) * star U := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (fun i => Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) * star U) *
          (U * Matrix.diagonal (fun i => Complex.exp (-Complex.I * (s : ℂ) * (hH.eigenvalues i : ℂ))) * star U) := by
            simp only [Matrix.mul_assoc]

/-- Adjoint of `exp(-i t H)` is `exp(+i t H) = exp(-i (-t) H)`. -/
theorem unitaryExp_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (unitaryExp hH t)ᴴ = unitaryExp hH (-t) := by
  unfold unitaryExp spectralMapC
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  change (U * Matrix.diagonal (fun i => Complex.exp (-Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ))) * Uᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  simp only [Matrix.star_eq_conjTranspose]
  congr 2
  congr 1
  ext i
  simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I]

/-- `unitaryExp hH t` is unitary: `U(t) U(t)ᴴ = 1` and `U(t)ᴴ U(t) = 1`. -/
theorem unitaryExp_isUnitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    unitaryExp hH t * (unitaryExp hH t)ᴴ = 1 ∧
    (unitaryExp hH t)ᴴ * unitaryExp hH t = 1 := by
  rw [unitaryExp_conjTranspose, ← unitaryExp_add, ← unitaryExp_add, add_neg_cancel, neg_add_cancel,
    unitaryExp_zero]
  exact ⟨rfl, rfl⟩

/-- Natural-number powers: `(exp(-i t H))^n = exp(-i (n * t) H)`. -/
theorem unitaryExp_pow {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (n : ℕ) :
    (unitaryExp hH t) ^ n = unitaryExp hH ((n : ℝ) * t) := by
  induction n with
  | zero => simp [unitaryExp_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← unitaryExp_add]
    congr 1
    push_cast
    ring

/-- **Schrödinger differential equation:** entrywise, `d/dt [exp(-i t H)] = -i H exp(-i t H)`. -/
theorem unitaryExp_hasDerivAt_entry {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (i j : ι) :
    HasDerivAt (fun s : ℝ => unitaryExp hH s i j)
      (((-Complex.I) • (H * unitaryExp hH t)) i j) t := by
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  set lam := hH.eigenvalues
  have hUU : star U * U = 1 := hH.eigenvectorUnitary.2.1
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hentry : ∀ s : ℝ, unitaryExp hH s i j =
      ∑ k : ι, U i k * Complex.exp (-Complex.I * (s : ℂ) * (lam k : ℂ)) * star (U j k) := by
    intro s
    unfold unitaryExp spectralMapC
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, U, lam]
  have hrhs : ((-Complex.I) • (H * unitaryExp hH t)) i j =
      ∑ k : ι, U i k *
        (Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ)) * (-Complex.I * (lam k : ℂ))) *
        star (U j k) := by
    have hprod : H * unitaryExp hH t =
        U * Matrix.diagonal (fun k => (lam k : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ))) * star U := by
      unfold unitaryExp spectralMapC
      calc
        H * (U * Matrix.diagonal (fun k => Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ))) * star U)
            = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * (star U * U) *
                Matrix.diagonal (fun k => Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ))) * star U := by
                  rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (RCLike.ofReal ∘ lam) *
                Matrix.diagonal (fun k => Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ)))) * star U := by
                  rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by
                  rw [Matrix.diagonal_mul_diagonal]
                  rfl
    rw [Matrix.smul_apply, smul_eq_mul, hprod, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hrhs]
  have hfun : (fun s : ℝ => unitaryExp hH s i j) =
      fun s : ℝ => ∑ k : ι, U i k * Complex.exp (-Complex.I * (s : ℂ) * (lam k : ℂ)) * star (U j k) :=
    funext hentry
  rw [hfun]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have harg : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ) * (lam k : ℂ))
      (-Complex.I * (lam k : ℂ)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (-Complex.I * (lam k : ℂ)) * (s : ℂ))
        ((-Complex.I * (lam k : ℂ)) * 1) t := h1.const_mul (-Complex.I * (lam k : ℂ))
    simpa [mul_assoc, mul_comm, mul_left_comm] using h2
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ) * (lam k : ℂ)))
      (Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ)) * (-Complex.I * (lam k : ℂ))) t :=
    harg.cexp
  exact (hexp.const_mul (U i k)).mul_const (star (U j k))

/-- Action of `exp(-i t H)` on any eigenvector `H ψ = E ψ`: `exp(-i t H) ψ = exp(-i t E) ψ`. -/
theorem unitaryExp_mulVec_of_eigen {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : ι → ℂ} {E : ℝ} (heig : H *ᵥ ψ = (E : ℂ) • ψ) (t : ℝ) :
    unitaryExp hH t *ᵥ ψ = Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) • ψ := by
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  set lam := hH.eigenvalues
  have hUU₁ : star U * U = 1 := hH.eigenvectorUnitary.2.1
  have hUU₂ : U * star U = 1 := hH.eigenvectorUnitary.2.2
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
    simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  set w : ι → ℂ := star U *ᵥ ψ
  have hw : ∀ k : ι, (lam k : ℂ) * w k = (E : ℂ) * w k := by
    intro k
    have h1 : (star U *ᵥ (H *ᵥ ψ)) k = (star U *ᵥ ((E : ℂ) • ψ)) k := by rw [heig]
    have hL : (star U *ᵥ (H *ᵥ ψ)) k = (lam k : ℂ) * w k := by
      rw [Matrix.mulVec_mulVec, hspec]
      have hmul : star U * (U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U) =
          Matrix.diagonal (RCLike.ofReal ∘ lam) * star U := by
        simp only [← Matrix.mul_assoc, hUU₁, Matrix.one_mul]
      rw [hmul, ← Matrix.mulVec_mulVec]
      simp [w, Matrix.mulVec_diagonal]
    have hR : (star U *ᵥ ((E : ℂ) • ψ)) k = (E : ℂ) * w k := by
      rw [Matrix.mulVec_smul]
      rfl
    rw [hL, hR] at h1
    exact h1
  have hdiag_w :
      Matrix.diagonal (fun k => Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ))) *ᵥ w =
        Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) • w := by
    ext k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hwk : w k = 0
    · simp [hwk]
    · have hdiff : ((lam k - E : ℝ) : ℂ) * w k = 0 := by
        push_cast
        linear_combination hw k
      have hlamE : lam k = E :=
        sub_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hwk))
      rw [hlamE]
  unfold unitaryExp spectralMapC
  calc
    (U * Matrix.diagonal (fun k => Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ))) * star U) *ᵥ ψ
        = U *ᵥ (Matrix.diagonal (fun k => Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ))) *ᵥ w) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = U *ᵥ (Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) • w) := by rw [hdiag_w]
    _ = Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) • (U *ᵥ (star U *ᵥ ψ)) := by
            rw [Matrix.mulVec_smul]
    _ = Complex.exp (-Complex.I * (t : ℂ) * (E : ℂ)) • ψ := by
            rw [Matrix.mulVec_mulVec, hUU₂, Matrix.one_mulVec]

/-- Zero-energy eigenvector invariance: if `H ψ = 0`, then `exp(-i t H) ψ = ψ` for all `t`. -/
theorem unitaryExp_mulVec_of_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : ι → ℂ} (h0 : H *ᵥ ψ = 0) (t : ℝ) :
    unitaryExp hH t *ᵥ ψ = ψ := by
  have heig : H *ᵥ ψ = ((0 : ℝ) : ℂ) • ψ := by simpa using h0
  simpa using unitaryExp_mulVec_of_eigen hH heig t

/-- Unitary time evolution of a density matrix: `ρ(t) = U(t) ρ U(t)ᴴ`. -/
def evolveDensity {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (ρ : DensityMatrix ι) :
    DensityMatrix ι :=
  unitaryConjDensity (unitaryExp_isUnitary hH t).2 ρ

@[simp]
theorem evolveDensity_mat {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (ρ : DensityMatrix ι) :
    (evolveDensity hH t ρ).mat = unitaryExp hH t * ρ.mat * (unitaryExp hH t)ᴴ := rfl

theorem evolveDensity_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ρ : DensityMatrix ι) :
    evolveDensity hH 0 ρ = ρ := by
  apply DensityMatrix.ext
  simp [evolveDensity_mat, unitaryExp_zero]

theorem evolveDensity_add {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t s : ℝ) (ρ : DensityMatrix ι) :
    evolveDensity hH (t + s) ρ = evolveDensity hH t (evolveDensity hH s ρ) := by
  apply DensityMatrix.ext
  simp only [evolveDensity_mat, unitaryExp_add, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Unitary evolution is a bijection on `DensityMatrix ι`: no histories ever merge. -/
def evolveEquiv {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    DensityMatrix ι ≃ DensityMatrix ι where
  toFun := evolveDensity hH t
  invFun := evolveDensity hH (-t)
  left_inv ρ := by rw [← evolveDensity_add, neg_add_cancel, evolveDensity_zero]
  right_inv ρ := by rw [← evolveDensity_add, add_neg_cancel, evolveDensity_zero]

/-- The finite-dimensional unitary whole as a `TimeFromReversibleWhole.ReversibleWhole` on
`DensityMatrix ι`. -/
def unitaryReversibleWhole {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    TimeFromReversibleWhole.ReversibleWhole (DensityMatrix ι) :=
  ⟨evolveEquiv hH t⟩

/-- Von Neumann entropy of the whole is strictly constant under unitary evolution `U(t)`. -/
theorem vonNeumann_evolveDensity {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ρ : DensityMatrix ι) :
    vonNeumannEntropy (evolveDensity hH t ρ) = vonNeumannEntropy ρ :=
  vonNeumann_unitaryConj (unitaryExp_isUnitary hH t).2 ρ

/-- Purity of the whole is strictly constant under unitary evolution `U(t)`. -/
theorem purity_evolveDensity {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ρ : DensityMatrix ι) :
    purity (evolveDensity hH t ρ).mat = purity ρ.mat :=
  purity_unitaryConj (unitaryExp_isUnitary hH t).2 ρ.mat

/-- Rényi-2 entropy of the whole is strictly constant under unitary evolution `U(t)`. -/
theorem renyi2Entropy_evolveDensity {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ρ : DensityMatrix ι) :
    renyi2Entropy (evolveDensity hH t ρ).mat = renyi2Entropy ρ.mat :=
  renyi2Entropy_unitaryConj (unitaryExp_isUnitary hH t).2 ρ.mat

/-- Pure state density matrix `|ψ⟩⟨ψ|` associated with a unit vector `ψ : ι → ℂ`. -/
def pureMat (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

omit [Fintype ι] [DecidableEq ι] in
theorem pureMat_posSemidef (ψ : ι → ℂ) : (pureMat ψ).PosSemidef := by
  have h1 : pureMat ψ = Matrix.vecMulVec ψ (star ψ) := by
    ext i j
    simp [pureMat, Matrix.vecMulVec_apply]
  rw [h1]
  exact Matrix.posSemidef_vecMulVec_self_star ψ

omit [DecidableEq ι] in
theorem pureMat_trace (ψ : ι → ℂ) (hNorm : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    (pureMat ψ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, pureMat, Matrix.of_apply]
  have hterm : ∀ i : ι, ψ i * star (ψ i) = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm, ← Complex.ofReal_sum, hNorm, Complex.ofReal_one]

/-- Pure state `|ψ⟩⟨ψ|` as a `DensityMatrix ι`. -/
def pureDensity (ψ : ι → ℂ) (hNorm : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) : DensityMatrix ι where
  mat := pureMat ψ
  posSemidef := pureMat_posSemidef ψ
  trace_eq_one := pureMat_trace ψ hNorm

@[simp]
theorem pureDensity_mat (ψ : ι → ℂ) (hNorm : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    (pureDensity ψ hNorm).mat = pureMat ψ := rfl

/-- Unitary matrix preserves vector norm squared (`∑ i, ‖(U *ᵥ ψ) i‖² = ∑ i, ‖ψ i‖²`). -/
theorem sum_norm_sq_mulVec_of_unitary {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (ψ : ι → ℂ) :
    ∑ i : ι, ‖(U *ᵥ ψ) i‖ ^ 2 = ∑ i : ι, ‖ψ i‖ ^ 2 := by
  have hdot : star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hre := congrArg Complex.re hdot
  simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
  have hL : ∀ i : ι, (star ((U *ᵥ ψ) i) * (U *ᵥ ψ) i).re = ‖(U *ᵥ ψ) i‖ ^ 2 := fun i => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hR : ∀ i : ι, (star (ψ i) * ψ i).re = ‖ψ i‖ ^ 2 := fun i => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hL, hR] at hre
  exact hre

/-- Conjugating a pure state `|ψ⟩⟨ψ|` by any matrix `U` gives `|U ψ⟩⟨U ψ|`. -/
theorem unitaryConj_pureMat (U : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    unitaryConj U (pureMat ψ) = pureMat (U *ᵥ ψ) := by
  ext i j
  simp only [unitaryConj, pureMat, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- Pure state evolution: `evolveDensity hH t |ψ⟩⟨ψ| = |U(t) ψ⟩⟨U(t) ψ|`. -/
theorem evolveDensity_pure {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ)
    (ψ : ι → ℂ) (hNorm : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    evolveDensity hH t (pureDensity ψ hNorm) =
      pureDensity (unitaryExp hH t *ᵥ ψ)
        (by rw [sum_norm_sq_mulVec_of_unitary (unitaryExp_isUnitary hH t).2, hNorm]) := by
  apply DensityMatrix.ext
  exact unitaryConj_pureMat (unitaryExp hH t) ψ

/-- Expectation value `⟨A⟩_ρ = Tr(A ρ)` of an observable `A` in state `ρ`. -/
def expectation (A : Matrix ι ι ℂ) (ρ : DensityMatrix ι) : ℂ :=
  (A * ρ.mat).trace

/-- For a pure state `|ψ⟩⟨ψ|`, `⟨A⟩ = ∑ i j, star (ψ i) * A i j * ψ j = ψᴴ A ψ`. -/
theorem expectation_pure (A : Matrix ι ι ℂ) (ψ : ι → ℂ) (hNorm : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    expectation A (pureDensity ψ hNorm) = star ψ ⬝ᵥ (A *ᵥ ψ) := by
  simp only [expectation, pureDensity_mat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    pureMat, Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **General observable change under nontrivial unitary evolution:**
Whenever a finite-dimensional Hermitian Hamiltonian `H` has two eigenvalues `λ₁, λ₂` and time `t`
with `exp(-i t (λ₁ - λ₂)) ≠ 1`, there exist a density matrix `ρ` (the proof uses a pure witness
`pureDensity`) and a Hermitian observable `A` whose global expectation value strictly changes:
`expectation A (evolveDensity hH t ρ) ≠ expectation A ρ`. -/
theorem exists_changing_observable_of_distinct_eigenvalues
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {i₀ j₀ : ι} {t : ℝ}
    (hne : Complex.exp (-Complex.I * (t : ℂ) * ((hH.eigenvalues i₀ - hH.eigenvalues j₀ : ℝ) : ℂ)) ≠ 1) :
    ∃ (ρ : DensityMatrix ι) (A : Matrix ι ι ℂ),
      A.IsHermitian ∧ expectation A (evolveDensity hH t ρ) ≠ expectation A ρ := by
  have hij : i₀ ≠ j₀ := by
    rintro rfl
    simp at hne
  set U : Matrix ι ι ℂ := hH.eigenvectorUnitary.val
  set lam := hH.eigenvalues
  have hUU₁ : star U * U = 1 := hH.eigenvectorUnitary.2.1
  -- Eigenbasis vectors u₁ = U(·, i₀), u₂ = U(·, j₀)
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)
  let e : ι → ℂ := fun k => if k = i₀ ∨ k = j₀ then c else 0
  let ψ : ι → ℂ := U *ᵥ e
  have hc_sq : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    simp only [c, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2, inv_pow,
      Real.sq_sqrt two_pos.le, one_div]
  have he_norm : ∑ k : ι, ‖e k‖ ^ 2 = 1 := by
    have hsplit : ∑ k : ι, ‖e k‖ ^ 2 = ‖e i₀‖ ^ 2 + ‖e j₀‖ ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j₀, ‖e k‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≠ j₀ := (Finset.mem_erase.mp hk).1
        have hk2 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [e, hk1, hk2]
      rw [hrest, add_zero]
    rw [hsplit]
    simp [e, hc_sq]
    norm_num
  have hψ_norm : ∑ k : ι, ‖ψ k‖ ^ 2 = 1 := by
    have hU' : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hUU₁
    rw [sum_norm_sq_mulVec_of_unitary hU' e, he_norm]
  -- Observable A = U * (|i₀⟩⟨j₀| + |j₀⟩⟨i₀|) * Uᴴ
  let X : Matrix ι ι ℂ := Matrix.single i₀ j₀ (1 : ℂ) + Matrix.single j₀ i₀ (1 : ℂ)
  have hXH : X.IsHermitian := by
    ext p q
    simp only [X, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.single_apply, star_add]
    rw [add_comm]
    congr 1
    · by_cases h : j₀ = q ∧ i₀ = p
      · simp [h]
      · have h' : ¬ (i₀ = p ∧ j₀ = q) := fun h1 => h ⟨h1.2, h1.1⟩
        simp [h, h']
    · by_cases h : i₀ = q ∧ j₀ = p
      · simp [h]
      · have h' : ¬ (j₀ = p ∧ i₀ = q) := fun h1 => h ⟨h1.2, h1.1⟩
        simp [h, h']
  let A : Matrix ι ι ℂ := U * X * Uᴴ
  have hAH : A.IsHermitian := unitaryConj_isHermitian U hXH
  -- Compute ⟨A⟩_ρ = eᴴ X e = 1
  have hExp0 : expectation A (pureDensity ψ hψ_norm) = 1 := by
    rw [expectation_pure]
    have hU' : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hUU₁
    have hstep : star ψ ⬝ᵥ (A *ᵥ ψ) = star e ⬝ᵥ (X *ᵥ e) := by
      simp only [ψ, A, Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul]
      have hmul : Uᴴ * (U * X * Uᴴ * U) = X := by
        calc Uᴴ * (U * X * Uᴴ * U) = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hU', Matrix.one_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have hmul2 : Uᴴ * U * X * Uᴴ * U = X := by
        calc Uᴴ * U * X * Uᴴ * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hU', Matrix.one_mul, Matrix.mul_one]
      rw [hmul2]
    rw [hstep]
    have hXe : ∀ k : ι, (X *ᵥ e) k = if k = i₀ then c else if k = j₀ then c else 0 := by
      intro k
      simp only [X, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.single_apply]
      by_cases hki : k = i₀
      · subst hki
        rw [Finset.sum_eq_single j₀]
        · simp [hij, e]
        · intro l _ hl
          simp [Ne.symm hl, Ne.symm hij]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · by_cases hkj : k = j₀
        · subst hkj
          rw [Finset.sum_eq_single i₀]
          · simp [hij, Ne.symm hij, e]
          · intro l _ hl
            simp [Ne.symm hl, hij]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hi' : i₀ ≠ k := Ne.symm hki
          have hj' : j₀ ≠ k := Ne.symm hkj
          simp only [hki, hkj, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ => by simp [hi', hj']
    simp only [dotProduct, Pi.star_apply, hXe]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j₀,
        star (e k) * (if k = i₀ then c else if k = j₀ then c else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, add_zero]
    have hcs : star c * c = (1 / 2 : ℂ) := by
      have : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this, hc_sq]
      push_cast
      ring
    simp only [e, ↓reduceIte, true_or, or_true, Ne.symm hij, hcs]
    norm_num
  -- Compute ⟨A⟩_{ρ(t)} = Re(exp(-i t (λ_{i₀} - λ_{j₀})))
  let θ : ℝ := -(t * (lam i₀ - lam j₀))
  have hExpT : expectation A (evolveDensity hH t (pureDensity ψ hψ_norm)) =
      ((Real.cos θ : ℝ) : ℂ) := by
    rw [evolveDensity_pure, expectation_pure]
    set D : Matrix ι ι ℂ := Matrix.diagonal (fun k => Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ)))
    have hU' : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hUU₁
    have hUψ : unitaryExp hH t *ᵥ ψ = U *ᵥ (D *ᵥ e) := by
      change (U * D * Uᴴ) *ᵥ (U *ᵥ e) = U *ᵥ (D *ᵥ e)
      rw [Matrix.mulVec_mulVec]
      have hmul : U * D * Uᴴ * U = U * D := by
        calc U * D * Uᴴ * U = U * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = U * D := by rw [hU', Matrix.mul_one]
      rw [hmul, ← Matrix.mulVec_mulVec]
    rw [hUψ]
    set v : ι → ℂ := D *ᵥ e
    have hstep : star (U *ᵥ v) ⬝ᵥ (A *ᵥ (U *ᵥ v)) = star v ⬝ᵥ (X *ᵥ v) := by
      simp only [A, Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul]
      have hmul2 : Uᴴ * U * X * Uᴴ * U = X := by
        calc Uᴴ * U * X * Uᴴ * U = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hU', Matrix.one_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmul2]
    rw [hstep]
    have hv_apply : ∀ k : ι, v k = Complex.exp (-Complex.I * (t : ℂ) * (lam k : ℂ)) * e k := fun k => by
      simp [v, D, Matrix.mulVec_diagonal]
    have hXv : ∀ k : ι, (X *ᵥ v) k = if k = i₀ then v j₀ else if k = j₀ then v i₀ else 0 := by
      intro k
      simp only [X, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.single_apply]
      by_cases hki : k = i₀
      · subst hki
        rw [Finset.sum_eq_single j₀]
        · simp [hij]
        · intro l _ hl; simp [Ne.symm hl, Ne.symm hij]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · by_cases hkj : k = j₀
        · subst hkj
          rw [Finset.sum_eq_single i₀]
          · simp [hij, Ne.symm hij]
          · intro l _ hl; simp [Ne.symm hl, hij]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have hi' : i₀ ≠ k := Ne.symm hki
          have hj' : j₀ ≠ k := Ne.symm hkj
          simp only [hki, hkj, ↓reduceIte]
          refine Finset.sum_eq_zero fun l _ => by simp [hi', hj']
    simp only [dotProduct, Pi.star_apply, hXv]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase i₀).erase j₀,
        star (v k) * (if k = i₀ then v j₀ else if k = j₀ then v i₀ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, add_zero]
    simp only [↓reduceIte, Ne.symm hij, hv_apply, e, true_or, or_true]
    have hcs : star c * c = (1 / 2 : ℂ) := by
      have : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this, hc_sq]
      push_cast
      ring
    have hstar_exp : ∀ r : ℝ,
        star (Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ))) =
          Complex.exp (Complex.I * (t : ℂ) * (r : ℂ)) := fun r => by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, Complex.conj_I]
    simp only [star_mul', hstar_exp]
    have hterm1 :
        Complex.exp (Complex.I * (t : ℂ) * (lam i₀ : ℂ)) * star c *
          (Complex.exp (-Complex.I * (t : ℂ) * (lam j₀ : ℂ)) * c) =
        (1 / 2 : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      calc
        Complex.exp (Complex.I * (t : ℂ) * (lam i₀ : ℂ)) * star c *
            (Complex.exp (-Complex.I * (t : ℂ) * (lam j₀ : ℂ)) * c)
            = (star c * c) *
                (Complex.exp (Complex.I * (t : ℂ) * (lam i₀ : ℂ)) *
                  Complex.exp (-Complex.I * (t : ℂ) * (lam j₀ : ℂ))) := by ring
        _ = (1 / 2 : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
              rw [hcs, ← Complex.exp_add]
              congr 2
              simp only [θ]
              push_cast
              ring
    have hterm2 :
        Complex.exp (Complex.I * (t : ℂ) * (lam j₀ : ℂ)) * star c *
          (Complex.exp (-Complex.I * (t : ℂ) * (lam i₀ : ℂ)) * c) =
        (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      calc
        Complex.exp (Complex.I * (t : ℂ) * (lam j₀ : ℂ)) * star c *
            (Complex.exp (-Complex.I * (t : ℂ) * (lam i₀ : ℂ)) * c)
            = (star c * c) *
                (Complex.exp (Complex.I * (t : ℂ) * (lam j₀ : ℂ)) *
                  Complex.exp (-Complex.I * (t : ℂ) * (lam i₀ : ℂ))) := by ring
        _ = (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
              rw [hcs, ← Complex.exp_add]
              congr 2
              simp only [θ]
              push_cast
              ring
    rw [hterm1, hterm2]
    rw [Complex.ofReal_cos, Complex.cos]
    ring
  refine ⟨pureDensity ψ hψ_norm, A, hAH, ?_⟩
  rw [hExpT, hExp0]
  intro hEq
  have hcos1 : Real.cos θ = 1 := by
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hEq
  have hsin0 : Real.sin θ = 0 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [hcos1] at hsq
    nlinarith
  apply hne
  have harg : -Complex.I * (t : ℂ) * ((lam i₀ - lam j₀ : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos1, hsin0]
  simp

/-! ### Identity / Fully-Resolving Cut (`cutTime = 0`) and Zero Landauer Heat -/

/-- The **identity / fully-resolving cut** on a finite state space `Omega`: memory `M = Omega`
resolves every state of the whole (`obs = id`, `u _ o = o`). -/
def identityCut (Omega : Type*) [Fintype Omega] :
    TimeFromReversibleWhole.FiniteCut Omega Omega Omega where
  obs := id
  u _ o := o

/-- On any finite state space `Omega`, the identity / fully-resolving cut has `cutTime = 0` at
every step `t : ℕ`, and for every `t ≥ 1` no two realized histories ever merge. -/
theorem cutTime_identityCut_eq_zero {Omega : Type*} [Fintype Omega] [Nonempty Omega]
    (W : TimeFromReversibleWhole.ReversibleWhole Omega) (m₀ : Omega) :
    (∀ t : ℕ, TimeFromReversibleWhole.cutTime W (identityCut Omega) t = 0) ∧
    (∀ t : ℕ, 1 ≤ t →
      Set.InjOn (TimeFromReversibleWhole.foldHistory (identityCut Omega) m₀)
        (TimeFromReversibleWhole.realizedHistories W (identityCut Omega) t)) := by
  constructor
  · intro t
    unfold TimeFromReversibleWhole.cutTime TimeFromReversibleWhole.mergedBitsLower
    have hle : TimeFromReversibleWhole.histCount W (identityCut Omega) t ≤ Fintype.card Omega := by
      unfold TimeFromReversibleWhole.histCount TimeFromReversibleWhole.realizedHistories
      have himg : Set.range (TimeFromReversibleWhole.history W (identityCut Omega) t) =
          TimeFromReversibleWhole.history W (identityCut Omega) t '' (Set.univ : Set Omega) := by
        simp
      rw [himg]
      calc
        (TimeFromReversibleWhole.history W (identityCut Omega) t '' (Set.univ : Set Omega)).ncard
            ≤ (Set.univ : Set Omega).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = Fintype.card Omega := by simp
    have hMpos : (1 : ℝ) ≤ (Fintype.card Omega : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Omega)
    have hlogM : 0 ≤ Real.logb 2 (Fintype.card Omega : ℝ) :=
      Real.logb_nonneg one_lt_two hMpos
    by_cases h0 : TimeFromReversibleWhole.histCount W (identityCut Omega) t = 0
    · rw [h0, Nat.cast_zero, Real.logb_zero]
      exact max_eq_left (by linarith)
    · have hpos : (0 : ℝ) < (TimeFromReversibleWhole.histCount W (identityCut Omega) t : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hlog : Real.logb 2 (TimeFromReversibleWhole.histCount W (identityCut Omega) t : ℝ) ≤
          Real.logb 2 (Fintype.card Omega : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two hpos (by exact_mod_cast hle)
      exact max_eq_left (by linarith)
  · intro t ht h₁ hh₁ h₂ hh₂ hfold
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rcases hh₁ with ⟨w₁, rfl⟩
    rcases hh₂ with ⟨w₂, rfl⟩
    have hrec : ∀ w : Omega,
        TimeFromReversibleWhole.foldHistory (identityCut Omega) m₀
          (TimeFromReversibleWhole.history W (identityCut Omega) (k + 1) w) = W.T^[k] w := by
      intro w
      simp [TimeFromReversibleWhole.foldHistory, TimeFromReversibleWhole.history, identityCut]
    rw [hrec w₁, hrec w₂] at hfold
    have hw : w₁ = w₂ := (W.T.injective.iterate k) hfold
    rw [hw]

/-- Pushforward of a finite probability distribution along a bijection `σ : Equiv.Perm α`. -/
def permProbDist {α : Type*} [Fintype α] (σ : Equiv.Perm α) (p : Landauer.ProbDist α) :
    Landauer.ProbDist α where
  prob a := p.prob (σ.symm a)
  nonneg a := p.nonneg (σ.symm a)
  sum_eq_one := by
    rw [Equiv.sum_comp σ.symm (fun a => p.prob a)]
    exact p.sum_eq_one

/-- Reversibly permuting a finite distribution preserves Shannon entropy identically and admits
an explicit zero-heat (`heat = 0`) thermodynamic process. -/
theorem reversible_perm_zero_heat {α : Type*} [Fintype α]
    (bath : Landauer.ThermalBath) (σ : Equiv.Perm α) (p : Landauer.ProbDist α) :
    Landauer.shannonEntropy (permProbDist σ p) = Landauer.shannonEntropy p ∧
    ∃ proc : Landauer.ThermodynamicProcess (Ω := α) bath,
      proc.initial = p ∧ proc.final = permProbDist σ p ∧ proc.heat = 0 := by
  have hH : Landauer.shannonEntropy (permProbDist σ p) = Landauer.shannonEntropy p := by
    unfold Landauer.shannonEntropy permProbDist
    exact Equiv.sum_comp σ.symm (fun a => Real.negMulLog (p.prob a))
  let proc : Landauer.ThermodynamicProcess (Ω := α) bath :=
    { initial := p
      final := permProbDist σ p
      heat := 0
      second_law := by
        simp [Landauer.ThermalBath.entropyChange, Landauer.gibbsEntropy, hH] }
  exact ⟨hH, ⟨proc, rfl, rfl, rfl⟩⟩

/-! ### Concrete 2-Level Witness and Contrast Theorem -/

/-- Qubit Pauli-Z Hamiltonian `H_z = diag(1, -1)`. -/
def qubitHz : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

theorem qubitHz_isHermitian : qubitHz.IsHermitian := by
  rw [qubitHz, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i <;> simp [IsSelfAdjoint]

/-- Qubit Pauli-X observable `σ_x = [[0, 1], [1, 0]]`. -/
def qubitSx : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

theorem qubitSx_isHermitian : qubitSx.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitSx]

/-- Qubit `|+⟩ = (1/√2, 1/√2)` vector. -/
def qubitPlusVec : Fin 2 → ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]

theorem qubitPlusVec_norm_sq : ∑ i : Fin 2, ‖qubitPlusVec i‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  simp [Fin.sum_univ_two, qubitPlusVec, abs_of_pos h2, Real.sq_sqrt two_pos.le]
  norm_num

/-- Qubit `|+⟩⟨+|` pure density matrix. -/
def qubitPlus : DensityMatrix (Fin 2) :=
  pureDensity qubitPlusVec qubitPlusVec_norm_sq

/-- Explicit formula `exp(-i t H_z) = diag(e^{-it}, e^{it})`. -/
theorem unitaryExp_qubitHz (t : ℝ) :
    unitaryExp qubitHz_isHermitian t =
      Matrix.diagonal ![Complex.exp (-Complex.I * (t : ℂ)), Complex.exp (Complex.I * (t : ℂ))] := by
  let lam : Fin 2 → ℝ := ![1, -1]
  have hdiag : qubitHz = (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun i => (lam i : ℂ)) * star (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [star_one, Matrix.one_mul, Matrix.mul_one, qubitHz]
    congr 1
    ext i
    fin_cases i <;> simp [lam]
  rw [unitaryExp, spectralMapC_eq_of_unitary_diag qubitHz_isHermitian
    (by simp) (by simp) lam hdiag]
  simp only [star_one, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i
  fin_cases i <;> simp [lam]

/-- At `t = π / 2`, `exp(-i (π / 2) H_z) = diag(-i, i) ≠ 1`. -/
theorem unitaryExp_qubitHz_half_pi_ne_one :
    unitaryExp qubitHz_isHermitian (Real.pi / 2) ≠ 1 := by
  rw [unitaryExp_qubitHz]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.cons_val_zero] at h00
  have hval : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have harg : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    simp
  rw [hval] at h00
  have him := congrArg Complex.im h00
  simp at him

/-- Exact oscillation of `⟨σ_x⟩` under `exp(-i t H_z)`: `⟨σ_x⟩(t) = cos(2 t)`. -/
theorem expectation_qubitSx_evolve (t : ℝ) :
    expectation qubitSx (evolveDensity qubitHz_isHermitian t qubitPlus) =
      ((Real.cos (2 * t) : ℝ) : ℂ) := by
  rw [qubitPlus, evolveDensity_pure, expectation_pure, unitaryExp_qubitHz]
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt two_pos.le, one_div,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, qubitSx, qubitPlusVec,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, zero_mul,
    zero_add, add_zero, one_mul, Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, map_neg, map_inv₀, Complex.conj_I, neg_neg]
  have h1 : Complex.exp (Complex.I * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (Complex.exp (Complex.I * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * Complex.exp ((2 * t : ℂ) * Complex.I) := by
    calc
      Complex.exp (Complex.I * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) := by ring
      _ = (1 / 2 : ℂ) * Complex.exp ((2 * t : ℂ) * Complex.I) := by
              rw [hinv, ← Complex.exp_add]
              congr 2
              ring
  have h2' : Complex.exp (-Complex.I * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-Complex.I * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * Complex.exp (-((2 * t : ℂ) * Complex.I)) := by
    calc
      Complex.exp (-Complex.I * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (t : ℂ)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * (t : ℂ))) := by ring
      _ = (1 / 2 : ℂ) * Complex.exp (-((2 * t : ℂ) * Complex.I)) := by
              rw [hinv, ← Complex.exp_add]
              congr 2
              ring
  have hinv_cast : ((Real.sqrt 2 : ℂ))⁻¹ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
  simp only [hinv_cast]
  rw [h1, h2', Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

/-- **Contrast Theorem (`contrast_identity_vs_nontrivial_reversible_evolution`):**
1. **Identity evolution (`H = 0`, `U(t) = 1`):** no global observable changes
   (`expectation A (evolveDensity 0 t ρ) = expectation A ρ` for all `A, ρ, t`), von Neumann entropy
   is constant, and `cutTime` of the identity cut on `Equiv.refl Bool` is `0` (this branch makes no
   heat claim).
2. **Nontrivial reversible evolution (`H = H_z`, `t = π / 2`) alongside a separate zero-heat
   permutation model:** `U(π / 2) ≠ 1` and on the witness `qubitPlus` the observable `σ_x` changes
   (`⟨σ_x⟩(0) = 1 ≠ -1 = ⟨σ_x⟩(π / 2)`), while:
   - von Neumann entropy is constant and evolution is bijective on `DensityMatrix (Fin 2)`;
   - on the separate 2-state reversible permutation `Equiv.swap false true` on `Bool`, the identity
     cut has `cutTime = 0` for all `k : ℕ`, and for any `pBool` there exists a zero-heat
     (`heat = 0`) `ThermodynamicProcess` implementing the swap (no thermodynamic implementation
     linking the unitary qubit evolution to the Boolean swap is supplied). -/
theorem contrast_identity_vs_nontrivial_reversible_evolution
    (bath : Landauer.ThermalBath) (pBool : Landauer.ProbDist Bool) :
    -- (A) Identity evolution (H = 0): U = 1, no change, constant entropy, zero cutTime on Bool
    (let hZero : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by simp [Matrix.IsHermitian]
     (∀ t : ℝ, unitaryExp hZero t = 1) ∧
     (∀ (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (ρ : DensityMatrix (Fin 2)),
       expectation A (evolveDensity hZero t ρ) = expectation A ρ) ∧
     (∀ (t : ℝ) (ρ : DensityMatrix (Fin 2)),
       vonNeumannEntropy (evolveDensity hZero t ρ) = vonNeumannEntropy ρ) ∧
     (∀ k : ℕ, TimeFromReversibleWhole.cutTime
       (⟨Equiv.refl Bool⟩ : TimeFromReversibleWhole.ReversibleWhole Bool)
       (identityCut Bool) k = 0)) ∧
    -- (B) Nontrivial reversible evolution (H_z, t = π/2) alongside a separate zero-heat Bool swap
    (unitaryExp qubitHz_isHermitian (Real.pi / 2) ≠ 1 ∧
     expectation qubitSx qubitPlus = 1 ∧
     expectation qubitSx (evolveDensity qubitHz_isHermitian (Real.pi / 2) qubitPlus) = -1 ∧
     expectation qubitSx (evolveDensity qubitHz_isHermitian (Real.pi / 2) qubitPlus) ≠
       expectation qubitSx qubitPlus ∧
     (∀ ρ : DensityMatrix (Fin 2),
       vonNeumannEntropy (evolveDensity qubitHz_isHermitian (Real.pi / 2) ρ) =
         vonNeumannEntropy ρ) ∧
     Function.Bijective (evolveDensity qubitHz_isHermitian (Real.pi / 2)) ∧
     (∀ k : ℕ, TimeFromReversibleWhole.cutTime
       (⟨Equiv.swap false true⟩ : TimeFromReversibleWhole.ReversibleWhole Bool)
       (identityCut Bool) k = 0) ∧
     (∃ proc : Landauer.ThermodynamicProcess (Ω := Bool) bath,
       proc.initial = pBool ∧
       proc.final = permProbDist (Equiv.swap false true) pBool ∧
       proc.heat = 0)) := by
  have hZero : (0 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by simp [Matrix.IsHermitian]
  have hU0 : ∀ t : ℝ, unitaryExp hZero t = 1 := fun t => by
    have hdiag : (0 : Matrix (Fin 2) (Fin 2) ℂ) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal (fun _ : Fin 2 => ((0 : ℝ) : ℂ)) *
          star (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
    rw [unitaryExp, spectralMapC_eq_of_unitary_diag hZero (by simp) (by simp) (fun _ => 0) hdiag]
    simp
  have hExp0 : expectation qubitSx qubitPlus = 1 := by
    have h := expectation_qubitSx_evolve 0
    rw [evolveDensity_zero] at h
    simpa using h
  have hExpPi : expectation qubitSx (evolveDensity qubitHz_isHermitian (Real.pi / 2) qubitPlus) = -1 := by
    have h := expectation_qubitSx_evolve (Real.pi / 2)
    have h2pi : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2pi, Real.cos_pi] at h
    simpa using h
  have hNe : expectation qubitSx (evolveDensity qubitHz_isHermitian (Real.pi / 2) qubitPlus) ≠
      expectation qubitSx qubitPlus := by
    rw [hExpPi, hExp0]
    norm_num
  refine ⟨⟨hU0, fun t A ρ => ?_, fun t ρ => vonNeumann_evolveDensity hZero t ρ,
    (cutTime_identityCut_eq_zero ⟨Equiv.refl Bool⟩ false).1⟩,
    ⟨unitaryExp_qubitHz_half_pi_ne_one, hExp0, hExpPi, hNe,
      fun ρ => vonNeumann_evolveDensity qubitHz_isHermitian (Real.pi / 2) ρ,
      (evolveEquiv qubitHz_isHermitian (Real.pi / 2)).bijective,
      (cutTime_identityCut_eq_zero ⟨Equiv.swap false true⟩ false).1,
      (reversible_perm_zero_heat bath (Equiv.swap false true) pBool).2⟩⟩
  have hEq : evolveDensity hZero t ρ = ρ := by
    apply DensityMatrix.ext
    simp [evolveDensity_mat, hU0 t]
  rw [hEq]

/-- **Wheeler–DeWitt Special Stationary Frame (`H Ψ = 0`):**
When the whole is in a zero-energy eigenstate `H *ᵥ ψ = 0`, global unitary evolution fixes `ψ`
and `|ψ⟩⟨ψ|` at every `t : ℝ`, and every global observable expectation is constant.
This is a **special energy-eigenstate frame** (not the general model of the whole) in which
change can appear only relationally between subsystems (Section 2). -/
theorem wheelerDeWitt_stationary_frame {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : ι → ℂ} (hNorm : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) (hWdW : H *ᵥ ψ = 0) :
    (∀ t : ℝ, unitaryExp hH t *ᵥ ψ = ψ) ∧
    (∀ t : ℝ, evolveDensity hH t (pureDensity ψ hNorm) = pureDensity ψ hNorm) ∧
    (∀ (t : ℝ) (A : Matrix ι ι ℂ),
      expectation A (evolveDensity hH t (pureDensity ψ hNorm)) =
        expectation A (pureDensity ψ hNorm)) := by
  have hv : ∀ t : ℝ, unitaryExp hH t *ᵥ ψ = ψ := unitaryExp_mulVec_of_zero hH hWdW
  have hρ : ∀ t : ℝ, evolveDensity hH t (pureDensity ψ hNorm) = pureDensity ψ hNorm := fun t => by
    apply DensityMatrix.ext
    simp only [evolveDensity_pure, pureDensity_mat, hv t]
  exact ⟨hv, hρ, fun t A => by rw [hρ t]⟩

end ChangeWithoutTime

/-! ## Section 2: Page–Wootters Conditioning (Finite Cyclic Stationary Frame; Prior Art: Page–Wootters 1983) -/

section PageWootters

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Helper: finite geometric sum of `c`-th roots of unity over `ZMod c`. -/
private lemma sum_zmod_exp_eq (c : ℕ) [NeZero c] (m : ℤ) :
    (∑ t : ZMod c, Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) * (m : ℂ) / (c : ℂ))) =
      if (m : ZMod c) = 0 then (c : ℂ) else 0 := by
  have hc_pos : 0 < c := NeZero.pos c
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (c : ℂ))
  have hsum_eq :
      (∑ t : ZMod c, Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) * (m : ℂ) / (c : ℂ))) =
        ∑ k ∈ Finset.range c, ζ ^ k := by
    have hfin :
        (∑ t : ZMod c, Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) * (m : ℂ) / (c : ℂ))) =
          ∑ k : Fin c, ζ ^ k.val := by
      cases c with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ d =>
        change (∑ k : Fin (d + 1), Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) * (m : ℂ) / ((d + 1 : ℕ) : ℂ))) =
          ∑ k : Fin (d + 1), ζ ^ k.val
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [ζ, ← Complex.exp_nat_mul]
        congr 1
        ring
    rw [hfin, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) c]
  rw [hsum_eq]
  by_cases hm : (m : ZMod c) = 0
  · rw [ite_eq_left_iff.mpr fun h => absurd hm h]
    have hdvd : (c : ℤ) ∣ m := (ZMod.intCast_zmod_eq_zero_iff_dvd m c).mp hm
    obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      simp only [ζ]
      have harg : 2 * Real.pi * Complex.I * (((c : ℤ) * q : ℤ) : ℂ) / (c : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hc_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hmc : (m : ℂ) = (q : ℂ) * (c : ℂ) := by
        have hmul : (m : ℂ) * (2 * Real.pi * Complex.I) =
            (q : ℂ) * (c : ℂ) * (2 * Real.pi * Complex.I) := by
          have := congrArg (fun x => x * (c : ℂ)) hq
          rw [div_mul_cancel₀ _ hc_ne] at this
          linear_combination this
        exact mul_right_cancel₀ h2piI hmul
      have hmZ : m = q * (c : ℤ) := by
        exact_mod_cast hmc
      exact hm ((ZMod.intCast_zmod_eq_zero_iff_dvd m c).mpr ⟨q, by linarith⟩)
    have hζc : ζ ^ c = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : (c : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (c : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hc_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : (∑ k ∈ Finset.range c, ζ ^ k) * (ζ - 1) = ζ ^ c - 1 := geom_sum_mul ζ c
    rw [hζc, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- Cyclic clock shift unitary `S_c : |t⟩ ↦ |t + 1⟩` on `ℂ^(ZMod c)`. -/
def clockShift (c : ℕ) [NeZero c] : Matrix (ZMod c) (ZMod c) ℂ :=
  Matrix.of fun t₁ t₂ => if t₁ = t₂ + 1 then (1 : ℂ) else 0

/-- `clockShift c` is unitary: `S_c S_cᴴ = 1` and `S_cᴴ S_c = 1`. -/
theorem clockShift_isUnitary (c : ℕ) [NeZero c] :
    clockShift c * (clockShift c)ᴴ = 1 ∧ (clockShift c)ᴴ * clockShift c = 1 := by
  constructor
  · ext t₁ t₂
    simp only [Matrix.mul_apply, clockShift, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (t₁ - 1)]
    · have h1 : t₁ - 1 + 1 = t₁ := by abel
      by_cases ht : t₁ = t₂
      · subst ht
        simp [h1]
      · simp [h1, ht, Ne.symm ht]
    · intro r _ hr
      have hne : t₁ ≠ r + 1 := fun h => hr (by rw [h]; abel)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · ext t₁ t₂
    simp only [Matrix.mul_apply, clockShift, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (t₁ + 1)]
    · by_cases ht : t₁ = t₂
      · subst ht; simp
      · have hne : t₁ + 1 ≠ t₂ + 1 := fun h => ht (add_right_cancel h)
        simp [ht, hne]
    · intro r _ hr
      simp [hr]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Discrete Fourier transform unitary `F_c` on `ℂ^(ZMod c)`:
`(F_c)_{t, k} = (1 / √c) exp(-2π i t k / c)`. -/
def clockDFT (c : ℕ) [NeZero c] : Matrix (ZMod c) (ZMod c) ℂ :=
  Matrix.of fun t k =>
    (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (t.val : ℂ) * (k.val : ℂ) / (c : ℂ))

/-- `clockDFT c` is unitary: `F_cᴴ F_c = 1` and `F_c F_cᴴ = 1`. -/
theorem clockDFT_isUnitary (c : ℕ) [NeZero c] :
    star (clockDFT c) * clockDFT c = 1 ∧ clockDFT c * star (clockDFT c) = 1 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hinv_sq : (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) =
      ((c : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hc_pos.le,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have h1 : star (clockDFT c) * clockDFT c = 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      clockDFT, Matrix.of_apply, Matrix.one_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_mul, map_neg, Complex.conj_I,
      map_ofNat, map_natCast]
    have hrew : ∀ t : ZMod c,
        (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * -Complex.I * (t.val : ℂ) * (k₁.val : ℂ) / (c : ℂ)) *
          ((((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) * (k₂.val : ℂ) / (c : ℂ))) =
        (c : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) * (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ℂ) / (c : ℂ)) := by
      intro t
      calc
        _ = ((((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (-2 * (Real.pi : ℂ) * -Complex.I * (t.val : ℂ) * (k₁.val : ℂ) / (c : ℂ)) *
                Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) * (k₂.val : ℂ) / (c : ℂ))) := by ring
        _ = (c : ℂ)⁻¹ * _ := by
              rw [hinv_sq, ← Complex.exp_add]
              congr 2
              push_cast
              ring
    simp_rw [hrew, ← Finset.mul_sum, sum_zmod_exp_eq c ((k₁.val : ℤ) - (k₂.val : ℤ))]
    have hiff : (((k₁.val : ℤ) - (k₂.val : ℤ) : ℤ) : ZMod c) = 0 ↔ k₁ = k₂ := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero]
    by_cases hk : k₁ = k₂
    · simp [hk, inv_mul_cancel₀ hc_ne]
    · simp [hk, sub_eq_zero]
  have h2 : clockDFT c * star (clockDFT c) = 1 := by
    ext t₁ t₂
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      clockDFT, Matrix.of_apply, Matrix.one_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.exp_conj, map_div₀, map_mul, map_neg, Complex.conj_I,
      map_ofNat, map_natCast]
    have hrew : ∀ k : ZMod c,
        (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t₁.val : ℂ) * (k.val : ℂ) / (c : ℂ)) *
          ((((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) *
            Complex.exp (-2 * (Real.pi : ℂ) * -Complex.I * (t₂.val : ℂ) * (k.val : ℂ) / (c : ℂ))) =
        (c : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
          (((t₂.val : ℤ) - (t₁.val : ℤ) : ℤ) : ℂ) / (c : ℂ)) := by
      intro k
      calc
        _ = ((((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ)) *
              (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t₁.val : ℂ) * (k.val : ℂ) / (c : ℂ)) *
                Complex.exp (-2 * (Real.pi : ℂ) * -Complex.I * (t₂.val : ℂ) * (k.val : ℂ) / (c : ℂ))) := by ring
        _ = (c : ℂ)⁻¹ * _ := by
              rw [hinv_sq, ← Complex.exp_add]
              congr 2
              push_cast
              ring
    simp_rw [hrew, ← Finset.mul_sum, sum_zmod_exp_eq c ((t₂.val : ℤ) - (t₁.val : ℤ))]
    by_cases ht : t₁ = t₂
    · simp [ht, inv_mul_cancel₀ hc_ne]
    · simp [ht, sub_eq_zero, Ne.symm ht]
  exact ⟨h1, h2⟩

/-- Clock Hamiltonian `H_c = F_c diag(-2π k / c) F_cᴴ` generating the cyclic shift on `ZMod c`. -/
def clockHamiltonian (c : ℕ) [NeZero c] : Matrix (ZMod c) (ZMod c) ℂ :=
  clockDFT c *
    Matrix.diagonal (fun k : ZMod c => ((-2 * Real.pi * (k.val : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
    star (clockDFT c)

theorem clockHamiltonian_isHermitian (c : ℕ) [NeZero c] :
    (clockHamiltonian c).IsHermitian := by
  have hD : (Matrix.diagonal (fun k : ZMod c =>
      ((-2 * Real.pi * (k.val : ℝ) / (c : ℝ) : ℝ) : ℂ))).IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro k
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  simpa [clockHamiltonian, unitaryConj, Matrix.star_eq_conjTranspose] using
    unitaryConj_isHermitian (clockDFT c) hD

/-- **Clock shift generation:** `exp(-i · 1 · H_c) = clockShift c`, so `H_c` generates the exact
cyclic shift `|t⟩ ↦ |t + 1⟩` on `ZMod c`. -/
theorem unitaryExp_clockHamiltonian_one (c : ℕ) [NeZero c] :
    unitaryExp (clockHamiltonian_isHermitian c) 1 = clockShift c := by
  have hF := clockDFT_isUnitary c
  let lam : ZMod c → ℝ := fun k => -2 * Real.pi * (k.val : ℝ) / (c : ℝ)
  have hdiag : clockHamiltonian c =
      clockDFT c * Matrix.diagonal (fun k => (lam k : ℂ)) * star (clockDFT c) := rfl
  rw [unitaryExp, spectralMapC_eq_of_unitary_diag (clockHamiltonian_isHermitian c) hF.1 hF.2 lam hdiag]
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hinv_sq : (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) =
      ((c : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt hc_pos.le,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  ext t₁ t₂
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    clockShift, Matrix.of_apply]
  have hrew : ∀ k : ZMod c,
      clockDFT c t₁ k * Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (lam k : ℂ)) *
        star (clockDFT c t₂ k) =
      (c : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) *
        (((t₂.val : ℤ) + 1 - (t₁.val : ℤ) : ℤ) : ℂ) / (c : ℂ)) := by
    intro k
    simp only [clockDFT, Matrix.of_apply, lam, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_div₀, map_mul, map_neg, Complex.conj_I, map_ofNat, map_natCast]
    calc
      _ = ((((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ)) *
            ((Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t₁.val : ℂ) * (k.val : ℂ) / (c : ℂ)) *
              Complex.exp (-Complex.I * 1 * (-2 * (Real.pi : ℂ) * (k.val : ℂ) / (c : ℂ)))) *
              Complex.exp (-2 * (Real.pi : ℂ) * -Complex.I * (t₂.val : ℂ) * (k.val : ℂ) / (c : ℂ))) := by
            push_cast; ring
      _ = (c : ℂ)⁻¹ * _ := by
            rw [hinv_sq, ← Complex.exp_add, ← Complex.exp_add]
            congr 2
            push_cast
            ring
  simp_rw [hrew, ← Finset.mul_sum, sum_zmod_exp_eq c ((t₂.val : ℤ) + 1 - (t₁.val : ℤ))]
  by_cases ht : t₁ = t₂ + 1
  · simp [ht, inv_mul_cancel₀ hc_ne]
  · simp [ht, sub_eq_zero, Ne.symm ht]

/-- Total Page–Wootters Hamiltonian `H_tot = H_c ⊗ 1 + 1 ⊗ H_s` on `ZMod c × σ`. -/
def totalHamiltonian (c : ℕ) [NeZero c] (H_s : Matrix σ σ ℂ) :
    Matrix (ZMod c × σ) (ZMod c × σ) ℂ :=
  clockHamiltonian c ⊗ₖ (1 : Matrix σ σ ℂ) + (1 : Matrix (ZMod c) (ZMod c) ℂ) ⊗ₖ H_s

omit [Fintype σ] in
theorem totalHamiltonian_isHermitian (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
    (hHs : H_s.IsHermitian) :
    (totalHamiltonian c H_s).IsHermitian := by
  have h1 : (clockHamiltonian c ⊗ₖ (1 : Matrix σ σ ℂ)).IsHermitian := by
    change (clockHamiltonian c ⊗ₖ (1 : Matrix σ σ ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, (clockHamiltonian_isHermitian c).eq, Matrix.conjTranspose_one]
  have h2 : ((1 : Matrix (ZMod c) (ZMod c) ℂ) ⊗ₖ H_s).IsHermitian := by
    change ((1 : Matrix (ZMod c) (ZMod c) ℂ) ⊗ₖ H_s)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hHs.eq]
  exact h1.add h2

/-- Factorization of total unitary evolution: `exp(-i t (H_c ⊗ 1 + 1 ⊗ H_s)) = exp(-i t H_c) ⊗ exp(-i t H_s)`. -/
theorem unitaryExp_totalHamiltonian (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
    (hHs : H_s.IsHermitian) (t : ℝ) :
    unitaryExp (totalHamiltonian_isHermitian c hHs) t =
      unitaryExp (clockHamiltonian_isHermitian c) t ⊗ₖ unitaryExp hHs t := by
  set Uc : Matrix (ZMod c) (ZMod c) ℂ := (clockHamiltonian_isHermitian c).eigenvectorUnitary.val
  set Us : Matrix σ σ ℂ := hHs.eigenvectorUnitary.val
  set lamc := (clockHamiltonian_isHermitian c).eigenvalues
  set lams := hHs.eigenvalues
  have hUc₁ : star Uc * Uc = 1 := (clockHamiltonian_isHermitian c).eigenvectorUnitary.2.1
  have hUc₂ : Uc * star Uc = 1 := (clockHamiltonian_isHermitian c).eigenvectorUnitary.2.2
  have hUs₁ : star Us * Us = 1 := hHs.eigenvectorUnitary.2.1
  have hUs₂ : Us * star Us = 1 := hHs.eigenvectorUnitary.2.2
  have hspecC : clockHamiltonian c = Uc * Matrix.diagonal (RCLike.ofReal ∘ lamc) * star Uc := by
    simpa [Unitary.conjStarAlgAut_apply] using (clockHamiltonian_isHermitian c).spectral_theorem
  have hspecS : H_s = Us * Matrix.diagonal (RCLike.ofReal ∘ lams) * star Us := by
    simpa [Unitary.conjStarAlgAut_apply] using hHs.spectral_theorem
  set U : Matrix (ZMod c × σ) (ZMod c × σ) ℂ := Uc ⊗ₖ Us
  have hUstar : star U = star Uc ⊗ₖ star Us := by
    simp [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  have hU₁ : star U * U = 1 := by
    rw [hUstar, ← Matrix.mul_kronecker_mul, hUc₁, hUs₁, Matrix.one_kronecker_one]
  have hU₂ : U * star U = 1 := by
    rw [hUstar, ← Matrix.mul_kronecker_mul, hUc₂, hUs₂, Matrix.one_kronecker_one]
  let lam : ZMod c × σ → ℝ := fun p => lamc p.1 + lams p.2
  have hdiag : totalHamiltonian c H_s =
      U * Matrix.diagonal (fun p => (lam p : ℂ)) * star U := by
    have hDsplit : Matrix.diagonal (fun p : ZMod c × σ => (lam p : ℂ)) =
        Matrix.diagonal (fun k => (lamc k : ℂ)) ⊗ₖ (1 : Matrix σ σ ℂ) +
        (1 : Matrix (ZMod c) (ZMod c) ℂ) ⊗ₖ Matrix.diagonal (fun j => (lams j : ℂ)) := by
      ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
      simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Prod.mk.injEq, lam]
      by_cases hk : k₁ = k₂ <;> by_cases hj : j₁ = j₂ <;> simp [hk, hj]
    rw [hDsplit, Matrix.mul_add, Matrix.add_mul, hUstar]
    simp only [U, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hUs₂, hUc₂]
    unfold totalHamiltonian
    rw [hspecC, hspecS]
    rfl
  rw [unitaryExp, spectralMapC_eq_of_unitary_diag (totalHamiltonian_isHermitian c hHs) hU₁ hU₂ lam hdiag]
  have hDexp : Matrix.diagonal (fun p : ZMod c × σ =>
      Complex.exp (-Complex.I * (t : ℂ) * (lam p : ℂ))) =
      Matrix.diagonal (fun k => Complex.exp (-Complex.I * (t : ℂ) * (lamc k : ℂ))) ⊗ₖ
      Matrix.diagonal (fun j => Complex.exp (-Complex.I * (t : ℂ) * (lams j : ℂ))) := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    simp only [Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq, lam]
    by_cases hk : k₁ = k₂ <;> by_cases hj : j₁ = j₂
    · simp only [hk, hj, and_self, ↓reduceIte, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [hk, hj]
    · simp [hk, hj]
    · simp [hk, hj]
  rw [hDexp, hUstar]
  simp only [U, ← Matrix.mul_kronecker_mul]
  rfl

/-- Unit-step total evolution is `clockShift c ⊗ U_s`. -/
theorem unitaryExp_totalHamiltonian_one (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
    (hHs : H_s.IsHermitian) :
    unitaryExp (totalHamiltonian_isHermitian c hHs) 1 =
      clockShift c ⊗ₖ unitaryExp hHs 1 := by
  rw [unitaryExp_totalHamiltonian, unitaryExp_clockHamiltonian_one]

/-- Raw Page–Wootters conditional system vector `(⟨t| ⊗ 1) Ψ`. -/
def rawConditionalState {c : ℕ} (Ψ : ZMod c × σ → ℂ) (t : ZMod c) : σ → ℂ :=
  fun s => Ψ (t, s)

/-- Scaled Page–Wootters conditional system vector `ψ(t) = √c · (⟨t| ⊗ 1) Ψ`.
(This scaling yields a unit vector under normalized history assumptions such as `pwHistoryVec` with
`‖ψ₀‖² = 1`; for an arbitrary stationary `Ψ`, e.g. `Ψ = 0`, multiplying by `√c` does not normalize
`Ψ`.) -/
def conditionalState (c : ℕ) (Ψ : ZMod c × σ → ℂ) (t : ZMod c) : σ → ℂ :=
  ((Real.sqrt (c : ℝ) : ℝ) : ℂ) • rawConditionalState Ψ t

/-- **Page–Wootters Relational Evolution Theorem (Prior art: Page & Wootters 1983):**
In the special stationary frame `H_tot Ψ = 0` (`H_tot = H_c ⊗ 1 + 1 ⊗ H_s`, where `H_c` generates
the cyclic clock shift `S_c` on `ZMod c` and `U_s = exp(-i H_s)`):
1. The global state `Ψ` is stationary under `U_tot(t) = exp(-i t H_tot)` for all `t : ℝ`;
2. `(S_c ⊗ U_s) Ψ = Ψ`;
3. The conditional system vector `ψ(t) ∝ (⟨t| ⊗ 1) Ψ` obeys the exact relational evolution law
   `ψ(t + 1) = U_s ψ(t)` (both raw and `√c`-scaled) and `ψ(t + n) = exp(-i n H_s) ψ(t) = U_s^n ψ(t)`
   for every `t : ZMod c` and `n : ℕ`. -/
theorem pageWootters_relational_evolution (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
    (hHs : H_s.IsHermitian) {Ψ : ZMod c × σ → ℂ}
    (hWdW : totalHamiltonian c H_s *ᵥ Ψ = 0) :
    (∀ s : ℝ, unitaryExp (totalHamiltonian_isHermitian c hHs) s *ᵥ Ψ = Ψ) ∧
    ((clockShift c ⊗ₖ unitaryExp hHs 1) *ᵥ Ψ = Ψ) ∧
    (∀ t : ZMod c, rawConditionalState Ψ (t + 1) = unitaryExp hHs 1 *ᵥ rawConditionalState Ψ t) ∧
    (∀ t : ZMod c, conditionalState c Ψ (t + 1) = unitaryExp hHs 1 *ᵥ conditionalState c Ψ t) ∧
    (∀ (t : ZMod c) (n : ℕ),
      conditionalState c Ψ (t + (n : ZMod c)) = unitaryExp hHs (n : ℝ) *ᵥ conditionalState c Ψ t ∧
      conditionalState c Ψ (t + (n : ZMod c)) = (unitaryExp hHs 1) ^ n *ᵥ conditionalState c Ψ t) := by
  have hStat : ∀ s : ℝ, unitaryExp (totalHamiltonian_isHermitian c hHs) s *ᵥ Ψ = Ψ :=
    unitaryExp_mulVec_of_zero (totalHamiltonian_isHermitian c hHs) hWdW
  have hShift : (clockShift c ⊗ₖ unitaryExp hHs 1) *ᵥ Ψ = Ψ := by
    rw [← unitaryExp_totalHamiltonian_one c hHs]
    exact hStat 1
  have hRaw : ∀ t : ZMod c,
      rawConditionalState Ψ (t + 1) = unitaryExp hHs 1 *ᵥ rawConditionalState Ψ t := by
    intro t
    ext s
    have hcomp := congrFun hShift (t + 1, s)
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, clockShift, Matrix.of_apply,
      Fintype.sum_prod_type] at hcomp
    rw [Finset.sum_eq_single t] at hcomp
    · simp only [↓reduceIte, one_mul] at hcomp
      simpa [rawConditionalState, Matrix.mulVec, dotProduct] using hcomp.symm
    · intro t' _ ht'
      have hne : t + 1 ≠ t' + 1 := fun h => ht' (add_right_cancel h).symm
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hCond : ∀ t : ZMod c,
      conditionalState c Ψ (t + 1) = unitaryExp hHs 1 *ᵥ conditionalState c Ψ t := by
    intro t
    unfold conditionalState
    rw [hRaw t, Matrix.mulVec_smul]
  have hIter : ∀ (t : ZMod c) (n : ℕ),
      conditionalState c Ψ (t + (n : ZMod c)) = unitaryExp hHs (n : ℝ) *ᵥ conditionalState c Ψ t ∧
      conditionalState c Ψ (t + (n : ZMod c)) = (unitaryExp hHs 1) ^ n *ᵥ conditionalState c Ψ t := by
    intro t n
    have hpow : conditionalState c Ψ (t + (n : ZMod c)) =
        (unitaryExp hHs 1) ^ n *ᵥ conditionalState c Ψ t := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hadd : t + ((n + 1 : ℕ) : ZMod c) = (t + (n : ZMod c)) + 1 := by push_cast; abel
        rw [hadd, hCond, ih, Matrix.mulVec_mulVec, ← pow_succ']
    have hpow_eq : (unitaryExp hHs 1) ^ n = unitaryExp hHs (n : ℝ) := by
      simpa using unitaryExp_pow hHs 1 n
    exact ⟨hpow_eq ▸ hpow, hpow⟩
  exact ⟨hStat, hShift, hRaw, hCond, hIter⟩

/-! ### Explicit Construction of Normalized Page–Wootters Stationary History States -/

/-- A system Hamiltonian `H_s` is **clock-commensurate** with a cyclic clock `ZMod c` if every
eigenvalue lies in the principal discrete Fourier grid `{2π k / c | k : ZMod c}` (a sufficient
spectral condition for periodicity `U_s^c = 1`; periodicity alone also allows shifts by integer
multiples of `2π`). -/
def ClockCommensurate (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ} (hHs : H_s.IsHermitian) : Prop :=
  ∀ j : σ, ∃ k : ZMod c, hHs.eigenvalues j = 2 * Real.pi * (k.val : ℝ) / (c : ℝ)

/-- Explicit Page–Wootters history vector:
`Ψ_PW(t, s) = (1 / √c) (exp(-i t H_s) ψ₀)_s` on `ZMod c × σ`. -/
def pwHistoryVec (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ} (hHs : H_s.IsHermitian)
    (ψ₀ : σ → ℂ) : ZMod c × σ → ℂ :=
  fun p => (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) * (unitaryExp hHs (p.1.val : ℝ) *ᵥ ψ₀) p.2

/-- Normalization: if `‖ψ₀‖² = 1`, then `‖Ψ_PW‖² = 1`. -/
theorem pwHistoryVec_norm_sq (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ} (hHs : H_s.IsHermitian)
    {ψ₀ : σ → ℂ} (hNorm : ∑ s : σ, ‖ψ₀ s‖ ^ 2 = 1) :
    ∑ p : ZMod c × σ, ‖pwHistoryVec c hHs ψ₀ p‖ ^ 2 = 1 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hsq : ‖(((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (c : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hc_pos),
      inv_pow, Real.sq_sqrt hc_pos.le]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ t : ZMod c,
      ∑ s : σ, ‖pwHistoryVec c hHs ψ₀ (t, s)‖ ^ 2 = (c : ℝ)⁻¹ := by
    intro t
    simp only [pwHistoryVec, norm_mul, mul_pow, hsq, ← Finset.mul_sum]
    rw [sum_norm_sq_mulVec_of_unitary (unitaryExp_isUnitary hHs (t.val : ℝ)).2 ψ₀, hNorm, mul_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc_pos.ne'

/-- Explicit Page–Wootters history density matrix `ρ_PW = |Ψ_PW⟩⟨Ψ_PW|`. -/
def pwHistoryDensity (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ} (hHs : H_s.IsHermitian)
    (ψ₀ : σ → ℂ) (hNorm : ∑ s : σ, ‖ψ₀ s‖ ^ 2 = 1) : DensityMatrix (ZMod c × σ) :=
  pureDensity (pwHistoryVec c hHs ψ₀) (pwHistoryVec_norm_sq c hHs hNorm)

/-- The conditional state of `pwHistoryVec` at clock reading `t` is literally `exp(-i t H_s) ψ₀`. -/
theorem conditionalState_pwHistoryVec (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
    (hHs : H_s.IsHermitian) (ψ₀ : σ → ℂ) (t : ZMod c) :
    conditionalState c (pwHistoryVec c hHs ψ₀) t = unitaryExp hHs (t.val : ℝ) *ᵥ ψ₀ := by
  have hsqrt_ne : ((Real.sqrt (c : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos c))).ne'
  ext s
  simp only [conditionalState, rawConditionalState, pwHistoryVec, Pi.smul_apply, smul_eq_mul]
  have hcancel : ((Real.sqrt (c : ℝ) : ℝ) : ℂ) * (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) = 1 := by
    norm_cast
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos c))).ne'
  rw [← mul_assoc, hcancel, one_mul]

/-- **Exact Wheeler–DeWitt stationarity of `pwHistoryVec`:**
Whenever `H_s` is clock-commensurate with `ZMod c`, `H_tot *ᵥ Ψ_PW = 0` holds identically. -/
theorem totalHamiltonian_mulVec_pwHistoryVec (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
    (hHs : H_s.IsHermitian) (hComm : ClockCommensurate c hHs) (ψ₀ : σ → ℂ) :
    totalHamiltonian c H_s *ᵥ pwHistoryVec c hHs ψ₀ = 0 := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  -- Action of clockHamiltonian on any Fourier column k of clockDFT
  have hHc_col : ∀ k : ZMod c,
      clockHamiltonian c *ᵥ (fun t => clockDFT c t k) =
        (((-2 * Real.pi * (k.val : ℝ) / (c : ℝ) : ℝ) : ℂ)) • (fun t => clockDFT c t k) := by
    intro k
    have hF := clockDFT_isUnitary c
    have hmat : clockHamiltonian c * clockDFT c =
        clockDFT c * Matrix.diagonal (fun m : ZMod c =>
          ((-2 * Real.pi * (m.val : ℝ) / (c : ℝ) : ℝ) : ℂ)) := by
      unfold clockHamiltonian
      calc
        clockDFT c * Matrix.diagonal (fun m : ZMod c =>
            ((-2 * Real.pi * (m.val : ℝ) / (c : ℝ) : ℝ) : ℂ)) * star (clockDFT c) * clockDFT c
            = clockDFT c * Matrix.diagonal (fun m : ZMod c =>
                ((-2 * Real.pi * (m.val : ℝ) / (c : ℝ) : ℝ) : ℂ)) * (star (clockDFT c) * clockDFT c) := by
                simp only [Matrix.mul_assoc]
        _ = _ := by rw [hF.1, Matrix.mul_one]
    ext t
    have hent := congrFun (congrFun hmat t) k
    rw [Matrix.mul_diagonal] at hent
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hent
  -- Expand ψ₀ in the eigenbasis of H_s
  set Us : Matrix σ σ ℂ := hHs.eigenvectorUnitary.val
  set lams := hHs.eigenvalues
  have hUs₁ : star Us * Us = 1 := hHs.eigenvectorUnitary.2.1
  have hspecS : H_s = Us * Matrix.diagonal (RCLike.ofReal ∘ lams) * star Us := by
    simpa [Unitary.conjStarAlgAut_apply] using hHs.spectral_theorem
  have hHs_col : ∀ j : σ,
      H_s *ᵥ (fun s => Us s j) = ((lams j : ℝ) : ℂ) • (fun s => Us s j) := by
    intro j
    have hmat : H_s * Us = Us * Matrix.diagonal (RCLike.ofReal ∘ lams) := by
      calc H_s * Us = Us * Matrix.diagonal (RCLike.ofReal ∘ lams) * (star Us * Us) := by
              rw [hspecS]; simp only [Matrix.mul_assoc]
        _ = Us * Matrix.diagonal (RCLike.ofReal ∘ lams) := by rw [hUs₁, Matrix.mul_one]
    ext s
    have hent := congrFun (congrFun hmat s) j
    rw [Matrix.mul_diagonal] at hent
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, mul_comm] using hent
  -- Express pwHistoryVec as a sum of zero-energy product modes
  set coeff : σ → ℂ := star Us *ᵥ ψ₀
  choose kOf hkOf using hComm
  have hdecomp : pwHistoryVec c hHs ψ₀ =
      ∑ j : σ, coeff j • (fun p : ZMod c × σ => clockDFT c p.1 (kOf j) * Us p.2 j) := by
    ext ⟨t, s⟩
    simp only [pwHistoryVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, clockDFT, Matrix.of_apply]
    have hexp_vec : (unitaryExp hHs (t.val : ℝ) *ᵥ ψ₀) s =
        ∑ j : σ, Us s j * Complex.exp (-Complex.I * (t.val : ℂ) * (lams j : ℂ)) * coeff j := by
      unfold unitaryExp spectralMapC
      change ((Us * Matrix.diagonal (fun j => Complex.exp (-Complex.I * (t.val : ℂ) * (lams j : ℂ))) *
        star Us) *ᵥ ψ₀) s = _
      rw [← Matrix.mulVec_mulVec]
      simp only [coeff, Matrix.mulVec, dotProduct, Matrix.mul_diagonal]
    rw [hexp_vec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlj : lams j = 2 * Real.pi * ((kOf j).val : ℝ) / (c : ℝ) := hkOf j
    rw [hlj]
    have harg : -Complex.I * (t.val : ℂ) * ((2 * Real.pi * ((kOf j).val : ℝ) / (c : ℝ) : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * (t.val : ℂ) * ((kOf j).val : ℂ) / (c : ℂ) := by
      push_cast
      ring
    rw [harg]
    ring
  rw [hdecomp, Matrix.mulVec_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mulVec_smul]
  have hmode0 : totalHamiltonian c H_s *ᵥ (fun p : ZMod c × σ => clockDFT c p.1 (kOf j) * Us p.2 j) = 0 := by
    ext ⟨t, s⟩
    simp only [totalHamiltonian, Matrix.add_mulVec, Pi.add_apply, Pi.zero_apply]
    have hkron : ∀ (A : Matrix (ZMod c) (ZMod c) ℂ) (B : Matrix σ σ ℂ)
        (v : ZMod c → ℂ) (w : σ → ℂ),
        ((A ⊗ₖ B) *ᵥ (fun p : ZMod c × σ => v p.1 * w p.2)) (t, s) =
          (A *ᵥ v) t * (B *ᵥ w) s := fun A B v w => by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => by ring
    have h1 := hkron (clockHamiltonian c) 1 (fun x => clockDFT c x (kOf j)) (fun y => Us y j)
    have h2 := hkron 1 H_s (fun x => clockDFT c x (kOf j)) (fun y => Us y j)
    rw [h1, h2, Matrix.one_mulVec, Matrix.one_mulVec, hHc_col (kOf j), hHs_col j]
    have hlj : lams j = 2 * Real.pi * ((kOf j).val : ℝ) / (c : ℝ) := hkOf j
    rw [hlj]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hmode0, smul_zero]

/-- The clock marginal distribution of `pwHistoryDensity` under clock-eigenspace pinching
`clockBlk := Prod.fst` is the exact **uniform distribution** on `ZMod c`. -/
theorem blockDist_pwHistoryDensity (c : ℕ) [NeZero c] {H_s : Matrix σ σ ℂ}
    (hHs : H_s.IsHermitian) (ψ₀ : σ → ℂ) (hNorm : ∑ s : σ, ‖ψ₀ s‖ ^ 2 = 1) :
    blockDist (Prod.fst : ZMod c × σ → ZMod c) (pwHistoryDensity c hHs ψ₀ hNorm) =
      @Landauer.ProbDist.uniform (ZMod c) _ inferInstance := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (NeZero.pos c)
  have hsq : ‖(((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (c : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hc_pos),
      inv_pow, Real.sq_sqrt hc_pos.le]
  ext t
  simp only [blockDist_prob, trace_blockProj_mul, pwHistoryDensity, pureDensity_mat, pureMat,
    Matrix.of_apply, Landauer.ProbDist.uniform, ZMod.card, Complex.re_sum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · simp only [↓reduceIte]
    have hterm : ∀ s : σ,
        (pwHistoryVec c hHs ψ₀ (t, s) * star (pwHistoryVec c hHs ψ₀ (t, s))).re =
          ‖pwHistoryVec c hHs ψ₀ (t, s)‖ ^ 2 := fun s => by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, pwHistoryVec, norm_mul, mul_pow, hsq, ← Finset.mul_sum]
    rw [sum_norm_sq_mulVec_of_unitary (unitaryExp_isUnitary hHs (t.val : ℝ)).2 ψ₀, hNorm, mul_one]
  · intro t' _ ht'
    refine Finset.sum_eq_zero fun s _ => by simp [ht']
  · intro hm; exact absurd (Finset.mem_univ _) hm

end PageWootters

/-! ## Section 3: Reading the Clock is a Registration (New Content) -/

section ClockRegistration

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Clock-eigenspace block partition `Prod.fst : ZMod c × σ → ZMod c`. -/
def clockBlk (c : ℕ) (σ : Type*) : ZMod c × σ → ZMod c := Prod.fst

/-- **Part (3A) — Clock block-diagonalisation identities and Landauer bounds for clean processes:**
For any joint clock–system density matrix `ρ : DensityMatrix (ZMod c × σ)` and thermal bath `bath`:
1. Unitary dilation `measurementUnitary (clockBlk c σ) 0` followed by partial trace over the
   pointer register recovers exact block-diagonalisation `pinch (clockBlk c σ) ρ.mat` onto clock
   eigenspaces, while partial trace over clock–system recovers the diagonal clock distribution
   `p_clock = blockDist (clockBlk c σ) ρ`;
2. Pinching does not decrease von Neumann entropy (`S(ρ) ≤ S(P(ρ))`);
3. For specified clean processes — an overwrite `w` starting from an independent prior register
   holding `p_clock` (`w.initial = pSrc.prod p_clock`) to `codeReadoutJoint pSrc read`, a reset
   from `p_clock` to `pointMass blank`, or `R`-step `CleanRecordRun` / `DirectCleanRecordRun` —
   heat is at least `k_B T ln 2 · H₂(p_clock)` (respectively `k_B T ln 2 · R · H₂(p_clock)`).
See `pwHistory_clock_registration_strict` below for the separate strict bounds on the
Page–Wootters state `ρ_PW` when `2 ≤ c`. -/
theorem clock_registration_pinch_and_heat (c : ℕ) [NeZero c]
    {Src : Type*} [Fintype Src]
    (bath : Landauer.ThermalBath)
    (ρ : DensityMatrix (ZMod c × σ))
    (pSrc : Landauer.ProbDist Src) (read : Src → ZMod c) :
    let blk := clockBlk c σ
    let p := blockDist blk ρ
    partialTraceRight (measurementDilation blk 0 ρ.mat) = pinch blk ρ.mat ∧
    partialTraceLeft (measurementDilation blk 0 ρ.mat) =
      Matrix.diagonal (fun t : ZMod c => (p.prob t : ℂ)) ∧
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (pinchDensity blk ρ) ∧
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × ZMod c) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      bath.kT * Real.log 2 * shannonEntropyBits p ≤ w.heat) ∧
    (∀ (blank : ZMod c) (reset : Landauer.ThermodynamicProcess (Ω := ZMod c) bath),
      reset.initial = p →
      reset.final = Landauer.ProbDist.pointMass blank →
      bath.kT * Real.log 2 * shannonEntropyBits p ≤ reset.heat) ∧
    (∀ (R : ℕ) (run : RecordRequiresErasure.CleanRecordRun Src (ZMod c) bath R (shannonEntropyBits p)),
      bath.kT * Real.log 2 * (R : ℝ) * shannonEntropyBits p ≤ run.totalHeat) ∧
    (∀ (R : ℕ) (run : RecordRequiresErasure.DirectCleanRecordRun Src (ZMod c) bath R
        (shannonEntropyBits p)),
      bath.kT * Real.log 2 * (R : ℝ) * shannonEntropyBits p ≤ run.totalHeat) := by
  dsimp only
  have hCut := block_diagonalisation_as_cut (clockBlk c σ) (0 : ZMod c) ρ
  have hHeat := blockRecord_average_heat_ge bath (clockBlk c σ) ρ pSrc read
  exact ⟨hCut.2.2.2.2.1, hCut.2.2.2.2.2, vonNeumann_pinch_ge (clockBlk c σ) ρ,
    hHeat.1, hHeat.2.2.1, hHeat.2.2.2.1, hHeat.2.2.2.2⟩

/-- Specialization of `clock_registration_pinch_and_heat` to the Page–Wootters stationary history
state `ρ_PW` for any clock with `2 ≤ c`: `H₂(p_clock) = log₂ c ≥ 1`, pinching onto clock
eigenspaces **strictly** increases von Neumann entropy and **strictly** decreases purity, and any
overwrite `w` starting from an independent prior register holding `p_clock`
(`w.initial = pSrc.prod p_clock`) pays at least `k_B T ln 2 · log₂ c ≥ k_B T ln 2`. -/
theorem pwHistory_clock_registration_strict (c : ℕ) [NeZero c] (hc : 2 ≤ c)
    {Src : Type*} [Fintype Src]
    {H_s : Matrix σ σ ℂ} (hHs : H_s.IsHermitian)
    (ψ₀ : σ → ℂ) (hNorm : ∑ s : σ, ‖ψ₀ s‖ ^ 2 = 1)
    (bath : Landauer.ThermalBath)
    (pSrc : Landauer.ProbDist Src) (read : Src → ZMod c) :
    let blk := clockBlk c σ
    let ρ := pwHistoryDensity c hHs ψ₀ hNorm
    let p := blockDist blk ρ
    shannonEntropyBits p = Real.logb 2 (c : ℝ) ∧
    1 ≤ shannonEntropyBits p ∧
    vonNeumannEntropy ρ < vonNeumannEntropy (pinchDensity blk ρ) ∧
    purity (pinch blk ρ.mat) < purity ρ.mat ∧
    (∀ w : Landauer.ThermodynamicProcess (Ω := Src × ZMod c) bath,
      w.initial = pSrc.prod p →
      w.final = FeedbackBound.codeReadoutJoint pSrc read →
      bath.kT * Real.log 2 * Real.logb 2 (c : ℝ) ≤ w.heat ∧
      bath.kT * Real.log 2 ≤ w.heat) := by
  dsimp only
  set blk := clockBlk c σ
  set ρ := pwHistoryDensity c hHs ψ₀ hNorm
  set p := blockDist blk ρ
  have hp_unif : p = @Landauer.ProbDist.uniform (ZMod c) _ inferInstance :=
    blockDist_pwHistoryDensity c hHs ψ₀ hNorm
  have hH_bits : shannonEntropyBits p = Real.logb 2 (c : ℝ) := by
    unfold shannonEntropyBits Real.logb
    rw [hp_unif, Landauer.shannonEntropy_uniform, ZMod.card]
  have hH_ge1 : 1 ≤ shannonEntropyBits p := by
    rw [hH_bits]
    have hcard : 2 ≤ Fintype.card (ZMod c) := by simpa [ZMod.card] using hc
    simpa [ZMod.card] using RecordRequiresErasure.logb_card_ge_one hcard
  -- Exhibit a nonzero off-clock-block entry between t = 0 and t = 1
  have h01_ne : (0 : ZMod c) ≠ (1 : ZMod c) := by
    intro h
    have h01 : ((1 : ℕ) : ZMod c) = 0 := by simpa using h.symm
    have hdvd : c ∣ 1 := (ZMod.natCast_eq_zero_iff 1 c).mp h01
    have hle : c ≤ 1 := Nat.le_of_dvd one_pos hdvd
    omega
  have hex_s0 : ∃ s₀ : σ, (unitaryExp hHs ((0 : ZMod c).val : ℝ) *ᵥ ψ₀) s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ s : σ, ‖(unitaryExp hHs ((0 : ZMod c).val : ℝ) *ᵥ ψ₀) s‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hall s]; simp
    rw [sum_norm_sq_mulVec_of_unitary (unitaryExp_isUnitary hHs _).2, hNorm] at hsum
    exact one_ne_zero hsum
  have hex_s1 : ∃ s₁ : σ, (unitaryExp hHs ((1 : ZMod c).val : ℝ) *ᵥ ψ₀) s₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ s : σ, ‖(unitaryExp hHs ((1 : ZMod c).val : ℝ) *ᵥ ψ₀) s‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [hall s]; simp
    rw [sum_norm_sq_mulVec_of_unitary (unitaryExp_isUnitary hHs _).2, hNorm] at hsum
    exact one_ne_zero hsum
  obtain ⟨s₀, hs₀⟩ := hex_s0
  obtain ⟨s₁, hs₁⟩ := hex_s1
  have hsqrt_ne : (((Real.sqrt (c : ℝ))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos c))).ne')
  have hoff : ∃ p₁ p₂ : ZMod c × σ, blk p₁ ≠ blk p₂ ∧ ρ.mat p₁ p₂ ≠ 0 := by
    refine ⟨((0 : ZMod c), s₀), ((1 : ZMod c), s₁), h01_ne, ?_⟩
    simp only [ρ, pwHistoryDensity, pureDensity_mat, pureMat, Matrix.of_apply, pwHistoryVec]
    refine mul_ne_zero (mul_ne_zero hsqrt_ne hs₀) ?_
    rw [star_ne_zero]
    exact mul_ne_zero hsqrt_ne hs₁
  have hvn_lt : vonNeumannEntropy ρ < vonNeumannEntropy (pinchDensity blk ρ) :=
    (vonNeumann_pinch_gt_iff blk ρ).mpr hoff
  have hpur_lt : purity (pinch blk ρ.mat) < purity ρ.mat :=
    (purity_pinch_lt_iff blk ρ.isHermitian).mpr hoff
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  refine ⟨hH_bits, hH_ge1, hvn_lt, hpur_lt, fun w hI hF => ?_⟩
  have h1 := (clock_registration_pinch_and_heat c bath ρ pSrc read).2.2.2.1 w hI hF
  rw [hH_bits] at h1
  have hlog1 : 1 ≤ Real.logb 2 (c : ℝ) := hH_bits ▸ hH_ge1
  have hge : bath.kT * Real.log 2 ≤ bath.kT * Real.log 2 * Real.logb 2 (c : ℝ) := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hlog1 hlandPos
  exact ⟨h1, hge.trans h1⟩

/-- **Part (3B, general) — Conditional `cutTime` advance and heat bound under saturation, doubling,
and a thermodynamic bridge:**
Distinguishable ticks alone do not imply one bit of `cutTime` per step, nor does increasing
`cutTime` alone imply memory erasure (cf.
`TimeFromReversibleWhole.passive_cut_unbounded_cutTime_zero_memory_erasure`). Assuming a reversible
whole `W` and finite cut `C` with nonempty memory `M` saturated at step `t₀`
(`|M| ≤ histCount W C t₀`), doubling of realized histories at each of `n` subsequent steps
(`2 * histCount W C (t₀ + k) ≤ histCount W C (t₀ + k + 1)`), and a
`CutThermodynamicBridge W C Cell bath`:
1. Each step advances `cutTime` by at least `1` bit:
   `1 ≤ cutTime W C (t₀ + k + 1) - cutTime W C (t₀ + k)`;
2. `(n : ℝ) ≤ cutTime W C (t₀ + n) - cutTime W C t₀` and `(n : ℝ) ≤ cutTime W C (t₀ + n)`;
3. `bath.kT * Real.log 2 * (n : ℝ) ≤ bath.kT * Real.log 2 * cutTime W C (t₀ + n)` and
   `bath.kT * Real.log 2 * (n : ℝ) ≤ (bridge.run (t₀ + n)).totalHeat`. -/
theorem registered_ticks_advance_cutTime {Omega O M Cell : Type*}
    [Fintype M] [Nonempty M] [DecidableEq Cell] [Fintype Cell]
    {bath : Landauer.ThermalBath}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega)
    (C : TimeFromReversibleWhole.FiniteCut Omega O M)
    (t₀ n : ℕ)
    (hSat : Fintype.card M ≤ TimeFromReversibleWhole.histCount W C t₀)
    (hBranch : ∀ k < n,
      2 * TimeFromReversibleWhole.histCount W C (t₀ + k) ≤
        TimeFromReversibleWhole.histCount W C (t₀ + k + 1))
    (bridge : TimeFromReversibleWhole.CutThermodynamicBridge W C Cell bath) :
    (∀ k < n,
      1 ≤ TimeFromReversibleWhole.cutTime W C (t₀ + k + 1) -
        TimeFromReversibleWhole.cutTime W C (t₀ + k)) ∧
    ((n : ℝ) ≤ TimeFromReversibleWhole.cutTime W C (t₀ + n) -
      TimeFromReversibleWhole.cutTime W C t₀) ∧
    ((n : ℝ) ≤ TimeFromReversibleWhole.cutTime W C (t₀ + n)) ∧
    (bath.kT * Real.log 2 * (n : ℝ) ≤
      bath.kT * Real.log 2 * TimeFromReversibleWhole.cutTime W C (t₀ + n)) ∧
    (bath.kT * Real.log 2 * (n : ℝ) ≤ (bridge.run (t₀ + n)).totalHeat) := by
  have hMpos : 0 < Fintype.card M := Fintype.card_pos
  have hMR : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr hMpos
  have hgeM : ∀ k ≤ n, Fintype.card M ≤ TimeFromReversibleWhole.histCount W C (t₀ + k) := by
    intro k hk
    induction k with
    | zero => simpa using hSat
    | succ k ih =>
      have hk' := ih (Nat.le_of_succ_le hk)
      have hb := hBranch k (Nat.lt_of_succ_le hk)
      rw [← Nat.add_assoc]
      omega
  have hcut_eq : ∀ k ≤ n,
      TimeFromReversibleWhole.cutTime W C (t₀ + k) =
        TimeFromReversibleWhole.mergedBitsLower W C (t₀ + k) := by
    intro k hk
    unfold TimeFromReversibleWhole.cutTime TimeFromReversibleWhole.mergedBitsLower
    have hleR : (Fintype.card M : ℝ) ≤ (TimeFromReversibleWhole.histCount W C (t₀ + k) : ℝ) := by
      exact_mod_cast hgeM k hk
    have hlog := Real.logb_le_logb_of_le one_lt_two hMR hleR
    exact max_eq_right (by linarith)
  have hstep : ∀ k < n,
      1 ≤ TimeFromReversibleWhole.cutTime W C (t₀ + k + 1) -
        TimeFromReversibleWhole.cutTime W C (t₀ + k) := by
    intro k hk
    rw [show t₀ + k + 1 = t₀ + (k + 1) from rfl, hcut_eq (k + 1) (Nat.succ_le_of_lt hk),
      hcut_eq k (Nat.le_of_lt hk)]
    unfold TimeFromReversibleWhole.mergedBitsLower
    have hhk_pos : (0 : ℝ) < (TimeFromReversibleWhole.histCount W C (t₀ + k) : ℝ) := by
      have := lt_of_lt_of_le hMpos (hgeM k (Nat.le_of_lt hk))
      exact_mod_cast this
    have hbR : (2 : ℝ) * (TimeFromReversibleWhole.histCount W C (t₀ + k) : ℝ) ≤
        (TimeFromReversibleWhole.histCount W C (t₀ + (k + 1)) : ℝ) := by
      exact_mod_cast hBranch k hk
    have hlog : Real.logb 2 ((2 : ℝ) * (TimeFromReversibleWhole.histCount W C (t₀ + k) : ℝ)) ≤
        Real.logb 2 (TimeFromReversibleWhole.histCount W C (t₀ + (k + 1)) : ℝ) :=
      Real.logb_le_logb_of_le one_lt_two (mul_pos two_pos hhk_pos) hbR
    rw [Real.logb_mul two_ne_zero hhk_pos.ne', Real.logb_self_eq_one one_lt_two] at hlog
    linarith
  have hdiff : (n : ℝ) ≤ TimeFromReversibleWhole.cutTime W C (t₀ + n) -
      TimeFromReversibleWhole.cutTime W C t₀ := by
    have hsum : (n : ℝ) ≤ ∑ k ∈ Finset.range n,
        (TimeFromReversibleWhole.cutTime W C (t₀ + k + 1) -
          TimeFromReversibleWhole.cutTime W C (t₀ + k)) := by
      calc
        (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.mp hk)
    have htelescope : ∑ k ∈ Finset.range n,
        (TimeFromReversibleWhole.cutTime W C (t₀ + k + 1) -
          TimeFromReversibleWhole.cutTime W C (t₀ + k)) =
        TimeFromReversibleWhole.cutTime W C (t₀ + n) -
          TimeFromReversibleWhole.cutTime W C t₀ := by
      simpa only [Nat.add_assoc, Nat.add_zero] using
        Finset.sum_range_sub (fun k => TimeFromReversibleWhole.cutTime W C (t₀ + k)) n
    linarith
  have htot : (n : ℝ) ≤ TimeFromReversibleWhole.cutTime W C (t₀ + n) := by
    linarith [TimeFromReversibleWhole.cutTime_nonneg W C t₀]
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hheat1 : bath.kT * Real.log 2 * (n : ℝ) ≤
      bath.kT * Real.log 2 * TimeFromReversibleWhole.cutTime W C (t₀ + n) :=
    mul_le_mul_of_nonneg_left htot hlandPos
  have hheat2 : bath.kT * Real.log 2 * (n : ℝ) ≤ (bridge.run (t₀ + n)).totalHeat :=
    hheat1.trans (TimeFromReversibleWhole.landauer_per_merge W C bridge (t₀ + n)).2.1
  exact ⟨hstep, hdiff, htot, hheat1, hheat2⟩

/-- Finite clock-register cut reading a cyclic clock `ZMod c` into a full `ZMod c` register
along the bilateral shift `movingSurfaceWhole (ZMod c)`. -/
def clockRegisterCut (c : ℕ) [NeZero c] :
    TimeFromReversibleWhole.FiniteCut (ℤ → ZMod c) (ZMod c) (ZMod c) :=
  RecordRequiresErasure.movingSurfaceCut (ZMod c) (ZMod c) id

/-- **Part (3B, bilateral-shift clock register) — Exact `cutTime` on `movingSurfaceWhole (ZMod c)`
and `k_B T ln 2 · n` heat floors:**
For `2 ≤ c`, `n : ℕ`, and the bilateral shift whole `W = movingSurfaceWhole (ZMod c)` on all
sequences `ℤ → ZMod c` (not the deterministic cyclic shift `cyclicClockWhole c`), given a
`CutThermodynamicBridge` `bridge` on `(W, clockRegisterCut c)`:
1. `cutTime W (clockRegisterCut c) (1 + n) = n · log₂ c`;
2. Every step advances `cutTime` by at least `1` bit (the proof establishes the exact step
   increment `log₂ c ≥ 1`);
3. `(n : ℝ) ≤ cutTime W (clockRegisterCut c) (1 + n)`;
4. Exports the heat floor `k_B T ln 2 · n ≤ heat` for `bridge.run (1 + n)` and for any `n`-step
   `CleanRecordRun` or `DirectCleanRecordRun` over `p_clock` (derived in the proof from the
   stronger intermediate `k_B T ln 2 · n · log₂ c` bounds). -/
theorem cyclic_clock_registered_ticks_cost (c : ℕ) [NeZero c] (hc : 2 ≤ c)
    {Cell Src : Type*} [DecidableEq Cell] [Fintype Cell] [Fintype Src]
    {bath : Landauer.ThermalBath}
    {H_s : Matrix σ σ ℂ} (hHs : H_s.IsHermitian)
    (ψ₀ : σ → ℂ) (hNorm : ∑ s : σ, ‖ψ₀ s‖ ^ 2 = 1)
    (bridge : TimeFromReversibleWhole.CutThermodynamicBridge
      (RecordRequiresErasure.movingSurfaceWhole (ZMod c)) (clockRegisterCut c) Cell bath)
    (n : ℕ) :
    let W := RecordRequiresErasure.movingSurfaceWhole (ZMod c)
    let C := clockRegisterCut c
    let p_clock := blockDist (clockBlk c σ) (pwHistoryDensity c hHs ψ₀ hNorm)
    TimeFromReversibleWhole.cutTime W C (1 + n) = (n : ℝ) * Real.logb 2 (c : ℝ) ∧
    (∀ k : ℕ,
      1 ≤ TimeFromReversibleWhole.cutTime W C (1 + k + 1) -
        TimeFromReversibleWhole.cutTime W C (1 + k)) ∧
    (n : ℝ) ≤ TimeFromReversibleWhole.cutTime W C (1 + n) ∧
    bath.kT * Real.log 2 * (n : ℝ) ≤ (bridge.run (1 + n)).totalHeat ∧
    (∀ run : RecordRequiresErasure.CleanRecordRun Src (ZMod c) bath n (shannonEntropyBits p_clock),
      bath.kT * Real.log 2 * (n : ℝ) ≤ run.totalHeat) ∧
    (∀ run : RecordRequiresErasure.DirectCleanRecordRun Src (ZMod c) bath n
        (shannonEntropyBits p_clock),
      bath.kT * Real.log 2 * (n : ℝ) ≤ run.totalHeat) := by
  dsimp only
  let W := RecordRequiresErasure.movingSurfaceWhole (ZMod c)
  let C := clockRegisterCut c
  let p_clock := blockDist (clockBlk c σ) (pwHistoryDensity c hHs ψ₀ hNorm)
  have hcard : 2 ≤ Fintype.card (ZMod c) := by simpa [ZMod.card] using hc
  have hlog_ge1 : 1 ≤ Real.logb 2 (c : ℝ) := by
    simpa [ZMod.card] using RecordRequiresErasure.logb_card_ge_one hcard
  have hlog_nn : 0 ≤ Real.logb 2 (c : ℝ) := by linarith
  have hcut_formula : ∀ m : ℕ,
      TimeFromReversibleWhole.cutTime W C (1 + m) = (m : ℝ) * Real.logb 2 (c : ℝ) := by
    intro m
    have hraw := RecordRequiresErasure.movingSurfaceCut_cutTime_eq (A := ZMod c) (M := ZMod c)
      hcard id (1 + m)
    simp only [ZMod.card] at hraw
    have hsimp : ((1 + m : ℕ) : ℝ) * Real.logb 2 (c : ℝ) - Real.logb 2 (c : ℝ) =
        (m : ℝ) * Real.logb 2 (c : ℝ) := by
      push_cast
      ring
    rw [hsimp] at hraw
    change TimeFromReversibleWhole.cutTime (RecordRequiresErasure.movingSurfaceWhole (ZMod c))
      (RecordRequiresErasure.movingSurfaceCut (ZMod c) (ZMod c) id) (1 + m) = _
    rw [hraw, max_eq_right (mul_nonneg (Nat.cast_nonneg m) hlog_nn)]
  have hstep : ∀ k : ℕ,
      1 ≤ TimeFromReversibleWhole.cutTime W C (1 + k + 1) -
        TimeFromReversibleWhole.cutTime W C (1 + k) := by
    intro k
    rw [show 1 + k + 1 = 1 + (k + 1) from rfl, hcut_formula (k + 1), hcut_formula k]
    have hdiff : ((k + 1 : ℕ) : ℝ) * Real.logb 2 (c : ℝ) - (k : ℝ) * Real.logb 2 (c : ℝ) =
        Real.logb 2 (c : ℝ) := by push_cast; ring
    rw [hdiff]
    exact hlog_ge1
  have hn_le : (n : ℝ) ≤ TimeFromReversibleWhole.cutTime W C (1 + n) := by
    rw [hcut_formula n]
    simpa [mul_one] using mul_le_mul_of_nonneg_left hlog_ge1 (Nat.cast_nonneg n)
  have hlandPos : 0 ≤ bath.kT * Real.log 2 :=
    (mul_pos bath.kT_pos (Real.log_pos one_lt_two)).le
  have hbridge : bath.kT * Real.log 2 * (n : ℝ) ≤ (bridge.run (1 + n)).totalHeat :=
    (mul_le_mul_of_nonneg_left hn_le hlandPos).trans
      (TimeFromReversibleWhole.landauer_per_merge W C bridge (1 + n)).2.1
  have hH_bits : shannonEntropyBits p_clock = Real.logb 2 (c : ℝ) := by
    unfold shannonEntropyBits Real.logb
    change Landauer.shannonEntropy (blockDist Prod.fst (pwHistoryDensity c hHs ψ₀ hNorm)) / Real.log 2 = _
    rw [blockDist_pwHistoryDensity c hHs ψ₀ hNorm, Landauer.shannonEntropy_uniform, ZMod.card]
  have hH_ge1 : 1 ≤ shannonEntropyBits p_clock := hH_bits ▸ hlog_ge1
  have hmul_ge : bath.kT * Real.log 2 * (n : ℝ) ≤
      bath.kT * Real.log 2 * (n : ℝ) * shannonEntropyBits p_clock := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hH_ge1 (mul_nonneg hlandPos (Nat.cast_nonneg n))
  refine ⟨hcut_formula n, hstep, hn_le, hbridge, fun run => hmul_ge.trans run.totalHeat_ge.2.2,
    fun run => hmul_ge.trans run.totalHeat_ge⟩

/-- Trivial non-registering cut (`O = Unit`, `M = Unit`): registers no distinctions at all. -/
def trivialCut (Omega : Type*) : TimeFromReversibleWhole.FiniteCut Omega Unit Unit where
  obs _ := ()
  u _ _ := ()

/-- A non-registering cut (`trivialCut`) always has `cutTime = 0`. -/
theorem cutTime_trivialCut_eq_zero {Omega : Type*}
    (W : TimeFromReversibleWhole.ReversibleWhole Omega) (t : ℕ) :
    TimeFromReversibleWhole.cutTime W (trivialCut Omega) t = 0 := by
  unfold TimeFromReversibleWhole.cutTime TimeFromReversibleWhole.mergedBitsLower
  have hle : TimeFromReversibleWhole.histCount W (trivialCut Omega) t ≤ 1 := by
    unfold TimeFromReversibleWhole.histCount
    calc
      (TimeFromReversibleWhole.realizedHistories W (trivialCut Omega) t).ncard
          ≤ (Set.univ : Set (Fin t → Unit)).ncard :=
            Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = 1 := by simp
  have hlog : Real.logb 2 (TimeFromReversibleWhole.histCount W (trivialCut Omega) t : ℝ) = 0 := by
    interval_cases h : TimeFromReversibleWhole.histCount W (trivialCut Omega) t <;> simp
  simp [hlog]

/-- Reversible cyclic shift on `ZMod c` as a `TimeFromReversibleWhole.ReversibleWhole`. -/
def cyclicClockWhole (c : ℕ) [NeZero c] : TimeFromReversibleWhole.ReversibleWhole (ZMod c) where
  T := Equiv.addRight (1 : ZMod c)

/-- **Part (3C) — Relational time that is never registered (no cut) has zero cost and no arrow:**
For the unpinched Page–Wootters stationary state `ρ_PW = |Ψ_PW⟩⟨Ψ_PW|`:
1. Relational evolution `ψ(t + 1) = U_s ψ(t)` holds for all `t : ZMod c`;
2. Global evolution `U_tot(s) = exp(-i s H_tot)` is two-sided invertible, preserves `ρ_PW`, and
   leaves von Neumann entropy and purity unchanged (no arrow);
3. Both the non-registering cut (`trivialCut`) and the fully-resolving reversible cut
   (`identityCut (ZMod c)` on `cyclicClockWhole c`) have `cutTime = 0` for every `t : ℕ`;
4. The reversible clock shift admits an explicit zero-heat (`heat = 0`) thermodynamic process. -/
theorem unregistered_relational_time_zero_cost_no_arrow (c : ℕ) [NeZero c]
    {H_s : Matrix σ σ ℂ} (hHs : H_s.IsHermitian) (hComm : ClockCommensurate c hHs)
    (ψ₀ : σ → ℂ) (hNorm : ∑ s : σ, ‖ψ₀ s‖ ^ 2 = 1)
    (bath : Landauer.ThermalBath) :
    let Ψ := pwHistoryVec c hHs ψ₀
    let ρ := pwHistoryDensity c hHs ψ₀ hNorm
    let hHtot := totalHamiltonian_isHermitian c hHs
    (∀ t : ZMod c, conditionalState c Ψ (t + 1) = unitaryExp hHs 1 *ᵥ conditionalState c Ψ t) ∧
    (∀ s : ℝ, unitaryExp hHtot s * (unitaryExp hHtot s)ᴴ = 1 ∧
      (unitaryExp hHtot s)ᴴ * unitaryExp hHtot s = 1) ∧
    (∀ s : ℝ, evolveDensity hHtot s ρ = ρ) ∧
    (∀ s : ℝ, vonNeumannEntropy (evolveDensity hHtot s ρ) = vonNeumannEntropy ρ) ∧
    (∀ k : ℕ, TimeFromReversibleWhole.cutTime (cyclicClockWhole c) (trivialCut (ZMod c)) k = 0) ∧
    (∀ k : ℕ, TimeFromReversibleWhole.cutTime (cyclicClockWhole c) (identityCut (ZMod c)) k = 0) ∧
    (∃ proc : Landauer.ThermodynamicProcess (Ω := ZMod c) bath,
      proc.initial = blockDist (clockBlk c σ) ρ ∧
      proc.final = permProbDist (Equiv.addRight (1 : ZMod c)) (blockDist (clockBlk c σ) ρ) ∧
      proc.heat = 0) := by
  dsimp only
  have hWdW := totalHamiltonian_mulVec_pwHistoryVec c hHs hComm ψ₀
  have hPW := pageWootters_relational_evolution c hHs hWdW
  have hStat := wheelerDeWitt_stationary_frame (totalHamiltonian_isHermitian c hHs)
    (pwHistoryVec_norm_sq c hHs hNorm) hWdW
  exact ⟨hPW.2.2.2.1,
    fun s => unitaryExp_isUnitary (totalHamiltonian_isHermitian c hHs) s,
    hStat.2.1,
    fun s => vonNeumann_evolveDensity (totalHamiltonian_isHermitian c hHs) s _,
    cutTime_trivialCut_eq_zero (cyclicClockWhole c),
    (cutTime_identityCut_eq_zero (cyclicClockWhole c) 0).1,
    (reversible_perm_zero_heat bath (Equiv.addRight (1 : ZMod c))
      (blockDist (clockBlk c σ) (pwHistoryDensity c hHs ψ₀ hNorm))).2⟩

end ClockRegistration

/-! ## Section 4: Countermodels -/

section Countermodels

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **Countermodel 1 (`c = 1`, trivial clock — no distinguishable readings, no relational
evolution, no ticks):**
When `c = 1`, `ZMod 1` has only a single reading:
1. Every two clock values are identical (`∀ t₁ t₂ : ZMod 1, t₁ = t₂`);
2. `clockShift 1 = 1` and `clockHamiltonian 1 = 0`;
3. For any joint state `Ψ : ZMod 1 × σ → ℂ`, the conditional state is constant
   (`conditionalState 1 Ψ (t + 1) = conditionalState 1 Ψ t` — no relational evolution);
4. Pinching onto clock eigenspaces is a no-op (`pinch = id`, `offBlock = 0`, zero entropy increase);
5. The clock distribution is a point mass with `H₂ = 0`, admitting a zero-heat clean write;
6. For the clock-registration cut on `movingSurfaceWhole (ZMod 1)`, `histCount = 1` and
   `cutTime = 0` for **every** step `t : ℕ` (no ticks ever register). -/
theorem countermodel_trivial_clock_c_eq_one
    {Src : Type*} [Fintype Src]
    (bath : Landauer.ThermalBath)
    (Ψ : ZMod 1 × σ → ℂ)
    (ρ : DensityMatrix (ZMod 1 × σ))
    (pSrc : Landauer.ProbDist Src) (read : Src → ZMod 1) :
    (∀ t₁ t₂ : ZMod 1, t₁ = t₂) ∧
    clockShift 1 = 1 ∧
    clockHamiltonian 1 = 0 ∧
    (∀ t₁ t₂ : ZMod 1, conditionalState 1 Ψ t₁ = conditionalState 1 Ψ t₂) ∧
    pinch (clockBlk 1 σ) ρ.mat = ρ.mat ∧
    offBlock (clockBlk 1 σ) ρ.mat = 0 ∧
    vonNeumannEntropy (pinchDensity (clockBlk 1 σ) ρ) = vonNeumannEntropy ρ ∧
    blockDist (clockBlk 1 σ) ρ = Landauer.ProbDist.pointMass (0 : ZMod 1) ∧
    shannonEntropyBits (blockDist (clockBlk 1 σ) ρ) = 0 ∧
    (∃ w : Landauer.ThermodynamicProcess (Ω := Src × ZMod 1) bath,
      w.initial = pSrc.prod (blockDist (clockBlk 1 σ) ρ) ∧
      w.final = FeedbackBound.codeReadoutJoint pSrc read ∧
      w.heat = 0) ∧
    (∀ t : ℕ, TimeFromReversibleWhole.histCount
      (RecordRequiresErasure.movingSurfaceWhole (ZMod 1)) (clockRegisterCut 1) t = 1) ∧
    (∀ t : ℕ, TimeFromReversibleWhole.cutTime
      (RecordRequiresErasure.movingSurfaceWhole (ZMod 1)) (clockRegisterCut 1) t = 0) := by
  have hsub : ∀ t₁ t₂ : ZMod 1, t₁ = t₂ := fun t₁ t₂ => Subsingleton.elim t₁ t₂
  have hshift1 : clockShift 1 = 1 := by
    ext t₁ t₂
    have ht : t₁ = t₂ := hsub t₁ t₂
    have ht1 : t₁ = t₂ + 1 := hsub t₁ (t₂ + 1)
    simp only [clockShift, Matrix.of_apply, Matrix.one_apply, ht, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h => absurd (hsub t₂ (t₂ + 1)) h
  have hHc1 : clockHamiltonian 1 = 0 := by
    unfold clockHamiltonian
    have hD0 : Matrix.diagonal (fun k : ZMod 1 =>
        ((-2 * Real.pi * (k.val : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ)) = 0 := by
      ext i j
      have hi : i = 0 := hsub i 0
      subst hi
      simp [Matrix.diagonal_apply]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  have hbd : IsBlockDiagonal (clockBlk 1 σ) ρ.mat := fun p q hpq =>
    absurd (hsub p.1 q.1) hpq
  have hpinch : pinch (clockBlk 1 σ) ρ.mat = ρ.mat :=
    (pinch_eq_self_iff (clockBlk 1 σ) ρ.mat).mpr hbd
  have hoff : offBlock (clockBlk 1 σ) ρ.mat = 0 :=
    (offBlock_eq_zero_iff (clockBlk 1 σ) ρ.mat).mpr hbd
  have hvn : vonNeumannEntropy (pinchDensity (clockBlk 1 σ) ρ) = vonNeumannEntropy ρ :=
    (vonNeumann_pinch_eq_iff (clockBlk 1 σ) ρ).mpr hbd
  have hpm : blockDist (clockBlk 1 σ) ρ = Landauer.ProbDist.pointMass (0 : ZMod 1) := by
    ext t
    have ht : t = 0 := hsub t 0
    subst ht
    have hsum := (blockDist (clockBlk 1 σ) ρ).sum_eq_one
    have h1 : (∑ x : ZMod 1, (blockDist (clockBlk 1 σ) ρ).prob x) =
        (blockDist (clockBlk 1 σ) ρ).prob 0 := by
      rw [Finset.sum_eq_single (0 : ZMod 1)]
      · intro x _ hx; exact absurd (hsub x 0) hx
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [h1] at hsum
    rw [hsum]
    simp [Landauer.ProbDist.pointMass]
  have hH0 : shannonEntropyBits (blockDist (clockBlk 1 σ) ρ) = 0 := by
    unfold shannonEntropyBits
    rw [hpm, Landauer.shannonEntropy_pointMass, zero_div]
  have hWrite0 : ∃ w : Landauer.ThermodynamicProcess (Ω := Src × ZMod 1) bath,
      w.initial = pSrc.prod (blockDist (clockBlk 1 σ) ρ) ∧
      w.final = FeedbackBound.codeReadoutJoint pSrc read ∧
      w.heat = 0 :=
    (RecordRequiresErasure.write_free_only_onto_blank bath pSrc
      (blockDist (clockBlk 1 σ) ρ) read).2.1.mpr ⟨0, hpm⟩
  have hcount : ∀ t : ℕ, TimeFromReversibleWhole.histCount
      (RecordRequiresErasure.movingSurfaceWhole (ZMod 1)) (clockRegisterCut 1) t = 1 := by
    intro t
    unfold TimeFromReversibleWhole.histCount TimeFromReversibleWhole.realizedHistories
    have hrange : Set.range (TimeFromReversibleWhole.history
        (RecordRequiresErasure.movingSurfaceWhole (ZMod 1)) (clockRegisterCut 1) t) =
        Set.univ := by
      ext h
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨fun _ => 0, funext fun i => hsub _ _⟩
    rw [hrange]
    simp
  have hcut0 : ∀ t : ℕ, TimeFromReversibleWhole.cutTime
      (RecordRequiresErasure.movingSurfaceWhole (ZMod 1)) (clockRegisterCut 1) t = 0 := by
    intro t
    unfold TimeFromReversibleWhole.cutTime TimeFromReversibleWhole.mergedBitsLower
    rw [hcount t]
    simp
  exact ⟨hsub, hshift1, hHc1, fun t₁ t₂ => by rw [hsub t₁ t₂], hpinch, hoff, hvn, hpm, hH0,
    hWrite0, hcount, hcut0⟩

/-- Concrete qubit system Hamiltonian `H_s = diag(0, 2π / c)` on `Fin 2`
(clock-commensurate for `2 ≤ c`; see `pwQubitHs_clockCommensurate`). -/
def pwQubitHs (c : ℕ) [NeZero c] : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![0, ((2 * Real.pi / (c : ℝ) : ℝ) : ℂ)]

theorem pwQubitHs_isHermitian (c : ℕ) [NeZero c] : (pwQubitHs c).IsHermitian := by
  rw [pwQubitHs, Matrix.isHermitian_diagonal_iff]
  intro i
  fin_cases i
  · simp [IsSelfAdjoint]
  · change IsSelfAdjoint (((2 * Real.pi / (c : ℝ) : ℝ) : ℂ))
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]

theorem pwQubitHs_clockCommensurate (c : ℕ) [NeZero c] (hc : 2 ≤ c) :
    ClockCommensurate c (pwQubitHs_isHermitian c) := by
  intro j
  have heig_mem : (pwQubitHs_isHermitian c).eigenvalues j ∈ ({0, 2 * Real.pi / (c : ℝ)} : Set ℝ) := by
    -- The eigenvalues of a diagonal matrix are its diagonal entries
    let v : Fin 2 → ℂ := (pwQubitHs_isHermitian c).eigenvectorBasis j
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm := (pwQubitHs_isHermitian c).eigenvectorBasis.orthonormal.1 j
      have hvec0 : (pwQubitHs_isHermitian c).eigenvectorBasis j = 0 := by
        ext i
        exact congrFun h0 i
      rw [hvec0] at hnorm
      simp at hnorm
    have hact : pwQubitHs c *ᵥ v = ((pwQubitHs_isHermitian c).eigenvalues j : ℂ) • v :=
      (pwQubitHs_isHermitian c).mulVec_eigenvectorBasis j
    by_cases hv0 : v 0 ≠ 0
    · left
      have hcomp := congrFun hact 0
      simp only [pwQubitHs, Matrix.mulVec_diagonal, Matrix.cons_val_zero, zero_mul, Pi.smul_apply,
        smul_eq_mul] at hcomp
      have h0 : ((pwQubitHs_isHermitian c).eigenvalues j : ℂ) = 0 :=
        (mul_eq_zero.mp hcomp.symm).resolve_right hv0
      exact Complex.ofReal_eq_zero.mp h0
    · push Not at hv0
      have hv1 : v 1 ≠ 0 := by
        intro h1
        apply hv_ne
        ext i
        fin_cases i <;> [exact hv0; exact h1]
      right
      have hcomp := congrFun hact 1
      simp only [pwQubitHs, Matrix.mulVec_diagonal, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul] at hcomp
      have heq : ((2 * Real.pi / (c : ℝ) : ℝ) : ℂ) = ((pwQubitHs_isHermitian c).eigenvalues j : ℂ) :=
        mul_right_cancel₀ hv1 hcomp
      exact (Complex.ofReal_injective heq).symm
  rcases heig_mem with h0 | h1
  · refine ⟨0, ?_⟩
    simp [h0]
  · rw [Set.mem_singleton_iff] at h1
    refine ⟨1, ?_⟩
    have hval1 : (1 : ZMod c).val = 1 := ZMod.val_one'' (by omega : c ≠ 1)
    simp [h1, hval1]

/-- Explicit formula `exp(-i t H_s) = diag(1, exp(-i t · 2π / c))` for `pwQubitHs c`. -/
theorem unitaryExp_pwQubitHs (c : ℕ) [NeZero c] (t : ℝ) :
    unitaryExp (pwQubitHs_isHermitian c) t =
      Matrix.diagonal ![1, Complex.exp (-Complex.I * (t : ℂ) * ((2 * Real.pi / (c : ℝ) : ℝ) : ℂ))] := by
  let lam : Fin 2 → ℝ := ![0, 2 * Real.pi / (c : ℝ)]
  have hdiag : pwQubitHs c = (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (fun i => (lam i : ℂ)) * star (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [star_one, Matrix.one_mul, Matrix.mul_one, pwQubitHs]
    congr 1
    ext i
    fin_cases i <;> simp [lam]
  rw [unitaryExp, spectralMapC_eq_of_unitary_diag (pwQubitHs_isHermitian c)
    (by simp) (by simp) lam hdiag]
  simp only [star_one, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i
  fin_cases i <;> simp [lam]

/-- **Countermodel 2 (Unread / reversible / no-pinch clock with `2 ≤ c`):**
For any `2 ≤ c`, the explicit qubit Page–Wootters system `(ZMod c, pwQubitHs c, qubitPlusVec)` has:
1. Exact Wheeler–DeWitt stationarity `H_tot Ψ_PW = 0`;
2. **Genuine nontrivial relational evolution exists (Part 2):**
   `∀ t : ZMod c, conditionalState c Ψ_PW (t + 1) = U_s *ᵥ conditionalState c Ψ_PW t`, AND
   `conditionalState c Ψ_PW 1 ≠ conditionalState c Ψ_PW 0` (the conditional system state genuinely
   changes between clock readings `0` and `1`!);
3. **Yet without pinching / registration:**
   - global evolution `U_tot(s)` is two-sided invertible and preserves von Neumann entropy & purity;
   - `cutTime = 0` for all `k : ℕ` (both on the trivial non-registering cut and on the unread
     fully-resolving cyclic shift);
   - and an explicit zero-heat (`heat = 0`) thermodynamic process exists: time is NOT registered. -/
theorem countermodel_unread_reversible_clock (c : ℕ) [NeZero c] (hc : 2 ≤ c)
    (bath : Landauer.ThermalBath) :
    let hHs := pwQubitHs_isHermitian c
    let Ψ := pwHistoryVec c hHs qubitPlusVec
    let ρ := pwHistoryDensity c hHs qubitPlusVec qubitPlusVec_norm_sq
    let hHtot := totalHamiltonian_isHermitian c hHs
    totalHamiltonian c (pwQubitHs c) *ᵥ Ψ = 0 ∧
    (∀ t : ZMod c, conditionalState c Ψ (t + 1) = unitaryExp hHs 1 *ᵥ conditionalState c Ψ t) ∧
    conditionalState c Ψ 1 ≠ conditionalState c Ψ 0 ∧
    (∀ s : ℝ, vonNeumannEntropy (evolveDensity hHtot s ρ) = vonNeumannEntropy ρ) ∧
    (∀ s : ℝ, purity (evolveDensity hHtot s ρ).mat = purity ρ.mat) ∧
    (∀ k : ℕ, TimeFromReversibleWhole.cutTime (cyclicClockWhole c) (trivialCut (ZMod c)) k = 0) ∧
    (∀ k : ℕ, TimeFromReversibleWhole.cutTime (cyclicClockWhole c) (identityCut (ZMod c)) k = 0) ∧
    (∃ proc : Landauer.ThermodynamicProcess (Ω := ZMod c) bath,
      proc.initial = blockDist (clockBlk c (Fin 2)) ρ ∧
      proc.final = permProbDist (Equiv.addRight (1 : ZMod c)) (blockDist (clockBlk c (Fin 2)) ρ) ∧
      proc.heat = 0) := by
  dsimp only
  set hHs := pwQubitHs_isHermitian c
  set Ψ := pwHistoryVec c hHs qubitPlusVec
  set ρ := pwHistoryDensity c hHs qubitPlusVec qubitPlusVec_norm_sq
  have hComm := pwQubitHs_clockCommensurate c hc
  have hWdW := totalHamiltonian_mulVec_pwHistoryVec c hHs hComm qubitPlusVec
  have hUnreg := unregistered_relational_time_zero_cost_no_arrow c hHs hComm qubitPlusVec
    qubitPlusVec_norm_sq bath
  have hDiff : conditionalState c Ψ 1 ≠ conditionalState c Ψ 0 := by
    intro hEq
    rw [conditionalState_pwHistoryVec, conditionalState_pwHistoryVec] at hEq
    have hval1 : (1 : ZMod c).val = 1 := ZMod.val_one'' (by omega : c ≠ 1)
    have hval0 : (0 : ZMod c).val = 0 := ZMod.val_zero
    rw [hval1, hval0, Nat.cast_one, Nat.cast_zero, unitaryExp_zero, Matrix.one_mulVec,
      unitaryExp_pwQubitHs] at hEq
    have hcomp := congrFun hEq 1
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, qubitPlusVec] at hcomp
    have hsqrt_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne')
    have hexp1 : Complex.exp (-Complex.I * 1 * ((2 * Real.pi / (c : ℝ) : ℝ) : ℂ)) = 1 := by
      have hmul : Complex.exp (-Complex.I * 1 * ((2 * Real.pi / (c : ℝ) : ℝ) : ℂ)) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simpa using hcomp
      exact mul_right_cancel₀ hsqrt_ne hmul
    rw [Complex.exp_eq_one_iff] at hexp1
    obtain ⟨q, hq⟩ := hexp1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
    have hqc : (-1 : ℂ) = (q : ℂ) * (c : ℂ) := by
      have h1 : (-1 : ℂ) * (2 * Real.pi * Complex.I) =
          (q : ℂ) * (c : ℂ) * (2 * Real.pi * Complex.I) := by
        have h2 := congrArg (fun x => x * (c : ℂ)) hq
        push_cast at h2
        have h3 : -Complex.I * 1 * (2 * (Real.pi : ℂ) / (c : ℂ)) * (c : ℂ) =
            (-1 : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hc_ne]
        rw [h3] at h2
        linear_combination h2
      exact mul_right_cancel₀ h2piI h1
    have hqZ : (-1 : ℤ) = q * (c : ℤ) := by exact_mod_cast hqc
    have hdvd : (c : ℤ) ∣ (-1 : ℤ) := ⟨q, by linarith⟩
    have hle : c ≤ 1 := by
      have h1 : c ∣ (-1 : ℤ).natAbs := Int.natCast_dvd.mp hdvd
      exact Nat.le_of_dvd one_pos (by simpa using h1)
    omega
  exact ⟨hWdW, hUnreg.1, hDiff, hUnreg.2.2.2.1,
    fun s => purity_evolveDensity (totalHamiltonian_isHermitian c hHs) s ρ,
    hUnreg.2.2.2.2.1, hUnreg.2.2.2.2.2.1, hUnreg.2.2.2.2.2.2⟩

end Countermodels

end

end Unification.StationaryWholeClock

-- Audit coverage: verify every theorem uses only the standard three axioms
-- (`propext`, `Classical.choice`, `Quot.sound`)
#print axioms Unification.StationaryWholeClock.spectralMapC_eq_of_unitary_diag
#print axioms Unification.StationaryWholeClock.unitaryExp_zero
#print axioms Unification.StationaryWholeClock.unitaryExp_add
#print axioms Unification.StationaryWholeClock.unitaryExp_conjTranspose
#print axioms Unification.StationaryWholeClock.unitaryExp_isUnitary
#print axioms Unification.StationaryWholeClock.unitaryExp_pow
#print axioms Unification.StationaryWholeClock.unitaryExp_hasDerivAt_entry
#print axioms Unification.StationaryWholeClock.unitaryExp_mulVec_of_eigen
#print axioms Unification.StationaryWholeClock.unitaryExp_mulVec_of_zero
#print axioms Unification.StationaryWholeClock.evolveDensity_mat
#print axioms Unification.StationaryWholeClock.evolveDensity_zero
#print axioms Unification.StationaryWholeClock.evolveDensity_add
#print axioms Unification.StationaryWholeClock.vonNeumann_evolveDensity
#print axioms Unification.StationaryWholeClock.purity_evolveDensity
#print axioms Unification.StationaryWholeClock.renyi2Entropy_evolveDensity
#print axioms Unification.StationaryWholeClock.pureMat_posSemidef
#print axioms Unification.StationaryWholeClock.pureMat_trace
#print axioms Unification.StationaryWholeClock.pureDensity_mat
#print axioms Unification.StationaryWholeClock.sum_norm_sq_mulVec_of_unitary
#print axioms Unification.StationaryWholeClock.unitaryConj_pureMat
#print axioms Unification.StationaryWholeClock.evolveDensity_pure
#print axioms Unification.StationaryWholeClock.expectation_pure
#print axioms Unification.StationaryWholeClock.exists_changing_observable_of_distinct_eigenvalues
#print axioms Unification.StationaryWholeClock.cutTime_identityCut_eq_zero
#print axioms Unification.StationaryWholeClock.reversible_perm_zero_heat
#print axioms Unification.StationaryWholeClock.qubitHz_isHermitian
#print axioms Unification.StationaryWholeClock.qubitSx_isHermitian
#print axioms Unification.StationaryWholeClock.qubitPlusVec_norm_sq
#print axioms Unification.StationaryWholeClock.unitaryExp_qubitHz
#print axioms Unification.StationaryWholeClock.unitaryExp_qubitHz_half_pi_ne_one
#print axioms Unification.StationaryWholeClock.expectation_qubitSx_evolve
#print axioms Unification.StationaryWholeClock.contrast_identity_vs_nontrivial_reversible_evolution
#print axioms Unification.StationaryWholeClock.wheelerDeWitt_stationary_frame
#print axioms Unification.StationaryWholeClock.clockShift_isUnitary
#print axioms Unification.StationaryWholeClock.clockDFT_isUnitary
#print axioms Unification.StationaryWholeClock.clockHamiltonian_isHermitian
#print axioms Unification.StationaryWholeClock.unitaryExp_clockHamiltonian_one
#print axioms Unification.StationaryWholeClock.totalHamiltonian_isHermitian
#print axioms Unification.StationaryWholeClock.unitaryExp_totalHamiltonian
#print axioms Unification.StationaryWholeClock.unitaryExp_totalHamiltonian_one
#print axioms Unification.StationaryWholeClock.pageWootters_relational_evolution
#print axioms Unification.StationaryWholeClock.pwHistoryVec_norm_sq
#print axioms Unification.StationaryWholeClock.conditionalState_pwHistoryVec
#print axioms Unification.StationaryWholeClock.totalHamiltonian_mulVec_pwHistoryVec
#print axioms Unification.StationaryWholeClock.blockDist_pwHistoryDensity
#print axioms Unification.StationaryWholeClock.clock_registration_pinch_and_heat
#print axioms Unification.StationaryWholeClock.pwHistory_clock_registration_strict
#print axioms Unification.StationaryWholeClock.registered_ticks_advance_cutTime
#print axioms Unification.StationaryWholeClock.cyclic_clock_registered_ticks_cost
#print axioms Unification.StationaryWholeClock.cutTime_trivialCut_eq_zero
#print axioms Unification.StationaryWholeClock.unregistered_relational_time_zero_cost_no_arrow
#print axioms Unification.StationaryWholeClock.countermodel_trivial_clock_c_eq_one
#print axioms Unification.StationaryWholeClock.pwQubitHs_isHermitian
#print axioms Unification.StationaryWholeClock.pwQubitHs_clockCommensurate
#print axioms Unification.StationaryWholeClock.unitaryExp_pwQubitHs
#print axioms Unification.StationaryWholeClock.countermodel_unread_reversible_clock
