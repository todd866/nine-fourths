import Mathlib.LinearAlgebra.Matrix.Kronecker
import Unification.MetatimeArrow
import Unification.Quantum.Dynamics

/-!
# Page–Wootters conditioning and metatime beneath the stationary whole

Formalizes the comparison (Ian, 5 Dec 2026):
*"physics generally calls it timeless. They don't have a theory of metatime."*

In canonical quantum gravity, the Wheeler–DeWitt constraint `H |Ψ⟩ = 0` makes the state of the
whole **stationary** (physics' word for a fixed point of the joint constraint dynamics, often
informally called "timeless"). Page and Wootters (1983) recover evolution relative to a clock by
splitting the stationary whole into a clock register and a system register and conditioning on clock
readings.

Our reading: the whole that physics calls timeless changes in **metatime** (ordered, undirected,
uncounted, as formalized in `Unification.MetatimeArrow`). The Page–Wootters split supplies a
reversible clock cut that recovers ordered conditional evolution from a stationary whole, but it
supplies no arrow of time, no persistence under a finite clock, and no account of the underlying
incommensurate change beneath the clock.

## Formalization model and honest flags

We work in the **finite-dimensional quantum unitary setting** (not bare permutations):
- Clock register: `ZMod N` (`[NeZero N]`) with Hilbert space `ZMod N → ℂ`, standard basis
  `clockKet t := Pi.single t 1`, and unitary shift `clockShift N := Quantum.clockShiftMode N 0 1`
  reused directly from `Unification.Quantum.Dynamics`.
- System register: any finite type `S` (`[Fintype S] [DecidableEq S]`) with Hilbert space `S → ℂ`
  and a unitary matrix `U ∈ unitary (Matrix S S ℂ)` satisfying the cyclic closure condition
  `U ^ N = 1`.
- Composite Hilbert space: `ZMod N × S → ℂ`, with joint unitary step
  `jointStepOp N U := clockShift N ⊗ₖ U` and discrete Wheeler–DeWitt constraint operator
  `wdwConstraint N U := jointStepOp N U - 1`.

**Honest flags on where hypotheses carry the work:**
1. **Cyclic closure `U ^ N = 1` (Sections 1–5)**: matching a finite `N`-state cyclic clock `ZMod N`
   requires `U ^ N = 1` so that `historyState N U φ = ∑ t, |t⟩ ⊗ U^t φ` wraps cleanly around `ZMod N`
   and is exact under `clockShift N ⊗ₖ U`. This same finiteness forces periodicity of period `N` in
   Section 5. (An unbounded clock `ℤ` avoids periodic saturation while still lacking an arrow.)
2. **Unnormalized history state**: `historyState N U φ` is written without the `1 / √N` prefactor
   (so conditioning on `t` yields `U^t φ` directly without rescaling; its squared norm is `N` times
   that of `φ`).
3. **Distinctness of conditional states (`stationary_but_changing`)**: nontriviality of conditional
   change rests explicitly on `U.mulVec φ ≠ φ` (for consecutive distinctness) or on the full-period
   condition `∀ t ≠ 0, (U ^ t.val).mulVec φ ≠ φ` (for all `N` slices pairwise distinct). We provide
   an explicit witness for every `N ≥ 2` (`stationary_but_changing_witness`).
4. **No arrow on the Page–Wootters cut (`page_wootters_no_arrow`)**: reversibility and exact
   reconstruction of the entire stationary state `Ψ` from a single clock slice `(t₀, conditionalState Ψ t₀)`
   hold on the Wheeler–DeWitt stationary subspace for pure unitary conditioning with no non-injective
   record readout attached. Attaching an irreversible readout leaves pure Page–Wootters conditioning
   and enters `Unification.MetatimeArrow`.
5. **Finite-clock saturation and merging (`finite_clock_saturates`, `finite_clock_merges_metatime`)**:
   saturation at `≤ N` and merging of distinct moments on an irrational metatime orbit follow from
   the finite cardinality `N` of the clock register `ZMod N`, mirroring `finite_storage_saturates`.
6. **Thermodynamic contrast (`metatime_beneath_page_wootters`)**: the Landauer dissipation half is
   inherited from `MetatimeArrow.metatime_cut_arrow` / `entropy_follows_record`, with its explicit
   hypotheses (bounded resetting memory, Second Law `Landauer.ThermodynamicProcess.second_law`, and
   nontrivial pre-reset entropy).
-/

namespace Unification.PageWootters

open Filter Matrix
open scoped BigOperators Kronecker
open Unification.FixedSector
open Unification.Landauer
open Unification.Metatime
open Unification.MetatimeArrow
open Unification.NestedPulseClock
open Unification.NoReentry
open Unification.OscillatorArrow
open Unification.Quantum

noncomputable section

/-! ## 1. Discrete clock shift, history state, and stationarity -/

section HistoryState

variable {N : ℕ} [NeZero N]
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The unitary forward clock shift `|t⟩ ↦ |t + 1⟩` on `ZMod N`, reusing
`Unification.Quantum.clockShiftMode N 0 1`. -/
def clockShift (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  clockShiftMode N 0 1

/-- Standard computational-basis vector `|t⟩` of the `N`-state clock register `ZMod N`. -/
def clockKet (t : ZMod N) : ZMod N → ℂ :=
  Pi.single t (1 : ℂ)

/-- Rank-one clock projector `|t⟩⟨t|` on `ZMod N`. -/
def clockProj (t : ZMod N) : Matrix (ZMod N) (ZMod N) ℂ :=
  vecMulVec (clockKet t) (star (clockKet t))

/-- Elementary tensor vector `c ⊗ v` in the composite coordinate space `ZMod N × S → ℂ`. -/
def tensorVec (c : ZMod N → ℂ) (v : S → ℂ) : ZMod N × S → ℂ :=
  fun p => c p.1 * v p.2

/-- The joint clock-and-system step operator `clockShift N ⊗ₖ U` on `ZMod N × S → ℂ`. -/
def jointStepOp (N : ℕ) [NeZero N] (U : Matrix S S ℂ) :
    Matrix (ZMod N × S) (ZMod N × S) ℂ :=
  clockShift N ⊗ₖ U

/-- The discrete Wheeler–DeWitt constraint operator `clockShift N ⊗ₖ U - 1`. A composite state
satisfies the discrete Wheeler–DeWitt constraint iff it is stationary under `jointStepOp N U`. -/
def wdwConstraint (N : ℕ) [NeZero N] (U : Matrix S S ℂ) :
    Matrix (ZMod N × S) (ZMod N × S) ℂ :=
  jointStepOp N U - 1

/-- The Page–Wootters history state `|Ψ⟩ = ∑ t : ZMod N, |t⟩ ⊗ U^t |φ⟩` in `ZMod N × S → ℂ`. -/
def historyState (N : ℕ) [NeZero N] (U : Matrix S S ℂ) (φ : S → ℂ) : ZMod N × S → ℂ :=
  ∑ t : ZMod N, tensorVec (clockKet t) ((U ^ t.val).mulVec φ)

/-- Conditioning a composite state `Ψ : ZMod N × S → ℂ` on clock reading `t : ZMod N`
(equivalently taking the partial inner product `⟨t|Ψ⟩`). -/
def conditionalState (Ψ : ZMod N × S → ℂ) (t : ZMod N) : S → ℂ :=
  fun s => Ψ (t, s)

theorem clockShift_apply (i j : ZMod N) :
    clockShift N i j = if i = j + 1 then 1 else 0 := by
  simp [clockShift, clockShiftMode]

theorem clockShift_conjTranspose :
    (clockShift N)ᴴ = clockShiftMode N 0 (-1) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, clockShift, clockShiftMode, Matrix.of_apply, zero_mul,
    AddChar.map_zero_eq_one]
  have hiff : j = i + 1 ↔ i = j + (-1) := by
    constructor <;> intro h <;> subst h <;> abel
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact star_zero ℂ

theorem clockShiftMode_zero_zero :
    clockShiftMode N 0 0 = (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [clockShiftMode, Matrix.one_apply, h]

/-- The clock shift `clockShift N` is a unitary matrix on `ZMod N`. -/
theorem clockShift_unitary :
    clockShift N ∈ unitary (Matrix (ZMod N) (ZMod N) ℂ) := by
  rw [Unitary.mem_iff]
  change (clockShift N)ᴴ * clockShift N = 1 ∧ clockShift N * (clockShift N)ᴴ = 1
  rw [clockShift_conjTranspose]
  constructor
  · rw [clockShift, clockShiftMode_mul]
    simp [clockShiftMode_zero_zero]
  · rw [clockShift, clockShiftMode_mul]
    simp [clockShiftMode_zero_zero]

theorem clockShift_pow (k : ℕ) :
    (clockShift N) ^ k = clockShiftMode N 0 (k : ZMod N) := by
  induction k with
  | zero =>
    simpa using clockShiftMode_zero_zero.symm
  | succ k ih =>
    rw [pow_succ, ih, clockShift, clockShiftMode_mul]
    simp [Nat.cast_add]

theorem clockShift_pow_N :
    (clockShift N) ^ N = (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  rw [clockShift_pow, ZMod.natCast_self, clockShiftMode_zero_zero]

theorem clockShift_mulVec_clockKet (t : ZMod N) :
    (clockShift N).mulVec (clockKet t) = clockKet (t + 1) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, clockShift_apply, clockKet]
  rw [Finset.sum_eq_single t]
  · by_cases h : i = t + 1 <;> simp [h]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A ∈ unitary (Matrix α α ℂ)) (hB : B ∈ unitary (Matrix β β ℂ)) :
    A ⊗ₖ B ∈ unitary (Matrix (α × β) (α × β) ℂ) := by
  rw [Unitary.mem_iff] at hA hB ⊢
  change (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 ∧ (A ⊗ₖ B) * (A ⊗ₖ B)ᴴ = 1
  change Aᴴ * A = 1 ∧ A * Aᴴ = 1 at hA
  change Bᴴ * B = 1 ∧ B * Bᴴ = 1 at hB
  constructor
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.1, hB.1,
      Matrix.one_kronecker_one]
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA.2, hB.2,
      Matrix.one_kronecker_one]

/-- The joint clock-and-system step `jointStepOp N U` is unitary whenever `U` is unitary. -/
theorem jointStepOp_unitary {U : Matrix S S ℂ} (hU : U ∈ unitary (Matrix S S ℂ)) :
    jointStepOp N U ∈ unitary (Matrix (ZMod N × S) (ZMod N × S) ℂ) :=
  kronecker_mem_unitary clockShift_unitary hU

omit [NeZero N] in
/-- Under the cyclic closure condition `U ^ N = 1`, `U ^ (k : ZMod N).val = U ^ k`. -/
theorem pow_zmod_natCast {U : Matrix S S ℂ} (hUN : U ^ N = 1) (k : ℕ) :
    U ^ (k : ZMod N).val = U ^ k := by
  rw [ZMod.val_natCast]
  have hdiv := (Nat.div_add_mod k N).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hUN, one_pow, one_mul]

/-- Under `U ^ N = 1`, matrix powers respect addition in `ZMod N`. -/
theorem pow_zmod_add {U : Matrix S S ℂ} (hUN : U ^ N = 1) (t s : ZMod N) :
    U ^ (t + s).val = U ^ t.val * U ^ s.val := by
  have hcast : t + s = ((t.val + s.val : ℕ) : ZMod N) := by
    simp [Nat.cast_add]
  rw [hcast, pow_zmod_natCast hUN, pow_add]

theorem pow_zmod_succ {U : Matrix S S ℂ} (hUN : U ^ N = 1) (t : ZMod N) :
    U * U ^ t.val = U ^ (t + 1).val := by
  have h := pow_zmod_add hUN (1 : ZMod N) t
  rw [add_comm (1 : ZMod N) t] at h
  rw [h]
  have h1 : U ^ (1 : ZMod N).val = U := by
    simpa using pow_zmod_natCast hUN 1
  rw [h1]

theorem pow_zmod_neg {U : Matrix S S ℂ} (hU : U ∈ unitary (Matrix S S ℂ))
    (hUN : U ^ N = 1) (t : ZMod N) :
    U ^ (-t).val = (Uᴴ) ^ t.val := by
  have hUl : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hUr : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  have hpow_inv : ∀ k : ℕ, U ^ k * (Uᴴ) ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc U (Uᴴ), hUr, one_mul, ih]
  have hcancel : U ^ (-t).val * U ^ t.val = 1 := by
    rw [← pow_zmod_add hUN, neg_add_cancel, ZMod.val_zero, pow_zero]
  calc
    U ^ (-t).val = U ^ (-t).val * 1 := (Matrix.mul_one _).symm
    _ = U ^ (-t).val * (U ^ t.val * (Uᴴ) ^ t.val) := by rw [hpow_inv t.val]
    _ = (U ^ (-t).val * U ^ t.val) * (Uᴴ) ^ t.val := (Matrix.mul_assoc _ _ _).symm
    _ = (Uᴴ) ^ t.val := by rw [hcancel, Matrix.one_mul]

omit [NeZero N] in
theorem conjTranspose_pow_N {U : Matrix S S ℂ} (hUN : U ^ N = 1) :
    (Uᴴ) ^ N = 1 := by
  rw [← Matrix.conjTranspose_pow, hUN, Matrix.conjTranspose_one]

/-- Coordinate evaluation of the history state: at `(t, s)` it equals `(U ^ t.val).mulVec φ s`. -/
@[simp] theorem historyState_apply (U : Matrix S S ℂ) (φ : S → ℂ) (t : ZMod N) (s : S) :
    historyState N U φ (t, s) = (U ^ t.val).mulVec φ s := by
  unfold historyState
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single t]
  · simp [tensorVec, clockKet]
  · intro t' _ ht'
    simp [tensorVec, clockKet, Ne.symm ht']
  · intro h
    exact absurd (Finset.mem_univ t) h

omit [DecidableEq S] in
/-- Coordinate action of `jointStepOp N U`: shift the clock forward by `1` and apply `U` to the
previous clock slice. -/
theorem jointStepOp_mulVec_apply (U : Matrix S S ℂ) (Ψ : ZMod N × S → ℂ) (t : ZMod N) (s : S) :
    (jointStepOp N U).mulVec Ψ (t, s) = U.mulVec (conditionalState Ψ (t - 1)) s := by
  simp only [Matrix.mulVec, dotProduct, jointStepOp, Matrix.kroneckerMap_apply, clockShift_apply,
    Fintype.sum_prod_type, conditionalState]
  rw [Finset.sum_eq_single (t - 1)]
  · simp
  · intro t' _ ht'
    have hne : t ≠ t' + 1 := by
      intro h
      apply ht'
      rw [h]
      abel
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ (t - 1)) h

/-- **History state stationarity (`history_state_stationary`)**:
For any unitary `U` on a finite system `S` with cyclic closure `U ^ N = 1` and any system state
`φ : S → ℂ`, the Page–Wootters history state `Ψ = ∑ t, |t⟩ ⊗ U^t φ` is:
1. stationary under the joint clock-and-system step: `(clockShift N ⊗ₖ U) Ψ = Ψ`;
2. in the kernel of the discrete Wheeler–DeWitt constraint: `(clockShift N ⊗ₖ U - 1) Ψ = 0`;
3. fixed by every iterate `(clockShift N ⊗ₖ U)^k`;
4. evolved by a genuinely unitary joint operator `clockShift N ⊗ₖ U ∈ unitary _`.

*Flag*: exact stationarity on a finite cyclic clock `ZMod N` uses the closure hypothesis `U ^ N = 1`.
"Stationary" is physics' word for a Wheeler–DeWitt fixed point of the whole's joint dynamics. -/
theorem history_state_stationary {U : Matrix S S ℂ}
    (hU : U ∈ unitary (Matrix S S ℂ)) (hUN : U ^ N = 1) (φ : S → ℂ) :
    let Ψ := historyState N U φ
    (jointStepOp N U).mulVec Ψ = Ψ ∧
    (wdwConstraint N U).mulVec Ψ = 0 ∧
    (∀ k : ℕ, ((jointStepOp N U) ^ k).mulVec Ψ = Ψ) ∧
    jointStepOp N U ∈ unitary (Matrix (ZMod N × S) (ZMod N × S) ℂ) := by
  dsimp only
  have hfix : (jointStepOp N U).mulVec (historyState N U φ) = historyState N U φ := by
    funext ⟨t, s⟩
    rw [jointStepOp_mulVec_apply, historyState_apply]
    have hslice : conditionalState (historyState N U φ) (t - 1) = (U ^ (t - 1).val).mulVec φ := by
      funext s'
      exact historyState_apply U φ (t - 1) s'
    rw [hslice, Matrix.mulVec_mulVec, pow_zmod_succ hUN (t - 1), sub_add_cancel]
  have hwdw : (wdwConstraint N U).mulVec (historyState N U φ) = 0 := by
    rw [wdwConstraint, Matrix.sub_mulVec, hfix, Matrix.one_mulVec, sub_self]
  have hiter : ∀ k : ℕ, ((jointStepOp N U) ^ k).mulVec (historyState N U φ) = historyState N U φ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hfix]
  exact ⟨hfix, hwdw, hiter, jointStepOp_unitary hU⟩

/-- **Exact characterization of the discrete Wheeler–DeWitt subspace (`stationary_iff_historyState`)**:
Under `U ^ N = 1`, a composite state `Ψ : ZMod N × S → ℂ` is stationary under `jointStepOp N U`
(equivalently, satisfies `(wdwConstraint N U).mulVec Ψ = 0`) if and only if it is the history state
generated from its `t = 0` conditional slice `conditionalState Ψ 0`. -/
theorem stationary_iff_historyState {U : Matrix S S ℂ} (hUN : U ^ N = 1)
    (Ψ : ZMod N × S → ℂ) :
    (jointStepOp N U).mulVec Ψ = Ψ ↔ Ψ = historyState N U (conditionalState Ψ 0) := by
  constructor
  · intro hfix
    have hstep : ∀ t : ZMod N, conditionalState Ψ (t + 1) = U.mulVec (conditionalState Ψ t) := by
      intro t
      funext s
      have h := congrFun hfix (t + 1, s)
      rw [jointStepOp_mulVec_apply, add_sub_cancel_right] at h
      exact h.symm
    have hnat : ∀ k : ℕ, conditionalState Ψ (k : ZMod N) = (U ^ k).mulVec (conditionalState Ψ 0) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, hstep, ih, pow_succ', Matrix.mulVec_mulVec]
    funext ⟨t, s⟩
    rw [historyState_apply]
    have ht := hnat t.val
    rw [ZMod.natCast_zmod_val] at ht
    exact congrFun ht s
  · intro hΨ
    rw [hΨ]
    funext ⟨t, s⟩
    rw [jointStepOp_mulVec_apply, historyState_apply]
    have hslice : conditionalState (historyState N U (conditionalState Ψ 0)) (t - 1) =
        (U ^ (t - 1).val).mulVec (conditionalState Ψ 0) := by
      funext s'
      exact historyState_apply U (conditionalState Ψ 0) (t - 1) s'
    rw [hslice, Matrix.mulVec_mulVec, pow_zmod_succ hUN (t - 1), sub_add_cancel]

end HistoryState

/-! ## 2. Time from the cut: Page–Wootters conditional evolution -/

section ConditionalEvolution

variable {N : ℕ} [NeZero N]
variable {S : Type*} [Fintype S] [DecidableEq S]

omit [Fintype S] [DecidableEq S] in
/-- `conditionalState Ψ t` is the partial inner product `⟨t|Ψ⟩ = ∑ t', star (clockKet t t') * Ψ (t', ·)`. -/
theorem conditionalState_eq_inner_proj (Ψ : ZMod N × S → ℂ) (t : ZMod N) (s : S) :
    conditionalState Ψ t s = ∑ t' : ZMod N, star (clockKet t t') * Ψ (t', s) := by
  rw [Finset.sum_eq_single t]
  · simp [conditionalState, clockKet]
  · intro t' _ ht'
    simp [clockKet, ht']
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- Projecting `Ψ` onto clock reading `t` via `|t⟩⟨t| ⊗ 1` isolates `|t⟩ ⊗ conditionalState Ψ t`. -/
theorem clockProj_mulVec (Ψ : ZMod N × S → ℂ) (t : ZMod N) :
    (clockProj t ⊗ₖ (1 : Matrix S S ℂ)).mulVec Ψ = tensorVec (clockKet t) (conditionalState Ψ t) := by
  funext ⟨t', s'⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, clockProj, Matrix.vecMulVec_apply,
    Matrix.one_apply, Fintype.sum_prod_type, tensorVec, conditionalState]
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single s']
    · simp [clockKet]
    · intro s _ hs
      simp [Ne.symm hs]
    · intro h
      exact absurd (Finset.mem_univ s') h
  · intro t'' _ ht''
    simp [clockKet, Pi.single_apply, ht'']
  · intro h
    exact absurd (Finset.mem_univ t) h

/-- **Time from the cut (`conditional_state_evolves`)**:
Conditioning the stationary history state `Ψ = historyState N U φ` on clock reading `t : ZMod N`
returns the evolved system state `(U ^ t.val).mulVec φ`:
1. `conditionalState Ψ t = (U ^ t.val).mulVec φ` for every `t : ZMod N`;
2. discrete Schrödinger step: `conditionalState Ψ (t + 1) = U.mulVec (conditionalState Ψ t)`;
3. multi-step evolution: `conditionalState Ψ (k : ZMod N) = (U ^ k).mulVec φ` for every `k : ℕ`;
4. projective conditioning: `(clockProj t ⊗ₖ 1).mulVec Ψ = tensorVec (clockKet t) ((U ^ t.val).mulVec φ)`.

Thus a stationary whole contains ordered evolution recovered relative to the clock register. -/
theorem conditional_state_evolves {U : Matrix S S ℂ} (hUN : U ^ N = 1) (φ : S → ℂ) :
    let Ψ := historyState N U φ
    (∀ t : ZMod N, conditionalState Ψ t = (U ^ t.val).mulVec φ) ∧
    (∀ t : ZMod N, conditionalState Ψ (t + 1) = U.mulVec (conditionalState Ψ t)) ∧
    (∀ k : ℕ, conditionalState Ψ (k : ZMod N) = (U ^ k).mulVec φ) ∧
    (∀ t : ZMod N,
      (clockProj t ⊗ₖ (1 : Matrix S S ℂ)).mulVec Ψ =
        tensorVec (clockKet t) ((U ^ t.val).mulVec φ)) := by
  dsimp only
  have hcond : ∀ t : ZMod N, conditionalState (historyState N U φ) t = (U ^ t.val).mulVec φ := by
    intro t
    funext s
    exact historyState_apply U φ t s
  refine ⟨hcond, ?_, ?_, ?_⟩
  · intro t
    rw [hcond (t + 1), hcond t, Matrix.mulVec_mulVec, pow_zmod_succ hUN t]
  · intro k
    rw [hcond (k : ZMod N), pow_zmod_natCast hUN k]
  · intro t
    rw [clockProj_mulVec, hcond t]

end ConditionalEvolution

/-! ## 3. Stationary but changing (Ian's point) and the `U = 1` contrast -/

section StationaryButChanging

variable {N : ℕ} [NeZero N]
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Stationary does not mean unchanging (`stationary_but_changing`)**:
For any unitary `U` with `U ^ N = 1` and system state `φ`, the whole `Ψ = historyState N U φ`
satisfies the Wheeler–DeWitt stationarity constraint, yet:
1. whenever `U.mulVec φ ≠ φ` (nontrivial one-step change), every consecutive pair of conditional
   slices is distinct (`conditionalState Ψ (t + 1) ≠ conditionalState Ψ t`), so `conditionalState Ψ`
   is nonconstant;
2. all `N` conditional slices are pairwise distinct (`Function.Injective (conditionalState Ψ)`)
   if and only if `φ` has no proper return before `N` (`∀ t : ZMod N, t ≠ 0 → (U ^ t.val).mulVec φ ≠ φ`),
   in which case `Nat.card (Set.range (conditionalState Ψ)) = N`.

*Flag*: distinctness of the conditional slices requires a nontrivial system orbit (`U.mulVec φ ≠ φ`
or full period `N`); see `stationary_but_changing_witness` for a concrete unitary witness for every
`N ≥ 2`, and `no_change_no_conditional_time` for the collapse when `U = 1`. -/
theorem stationary_but_changing {U : Matrix S S ℂ}
    (hU : U ∈ unitary (Matrix S S ℂ)) (hUN : U ^ N = 1) (φ : S → ℂ) :
    let Ψ := historyState N U φ
    -- (1) The whole is stationary
    ((jointStepOp N U).mulVec Ψ = Ψ ∧ (wdwConstraint N U).mulVec Ψ = 0) ∧
    -- (2) Nontrivial step -> every consecutive pair of conditional slices differs
    (U.mulVec φ ≠ φ → ∀ t : ZMod N, conditionalState Ψ (t + 1) ≠ conditionalState Ψ t) ∧
    -- (3) Full-period orbit <-> all N conditional slices are pairwise distinct
    (Function.Injective (conditionalState Ψ) ↔
      ∀ t : ZMod N, t ≠ 0 → (U ^ t.val).mulVec φ ≠ φ) ∧
    ((∀ t : ZMod N, t ≠ 0 → (U ^ t.val).mulVec φ ≠ φ) →
      Nat.card (Set.range (conditionalState Ψ)) = N) := by
  dsimp only
  have hstat := history_state_stationary hU hUN φ
  have hevol := conditional_state_evolves hUN φ
  have hUl : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hpow_left_inv : ∀ t : ZMod N, (Uᴴ) ^ t.val * U ^ t.val = 1 := by
    intro t
    have hmul := pow_zmod_add hUN (-t) t
    rw [neg_add_cancel, ZMod.val_zero, pow_zero, pow_zmod_neg hU hUN t] at hmul
    exact hmul.symm
  have hconsec : U.mulVec φ ≠ φ →
      ∀ t : ZMod N, conditionalState (historyState N U φ) (t + 1) ≠
        conditionalState (historyState N U φ) t := by
    intro hne t heq
    apply hne
    rw [hevol.1 (t + 1), hevol.1 t, ← pow_zmod_succ hUN t] at heq
    have hmul := congrArg ((Uᴴ) ^ t.val).mulVec heq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hmul
    have hcomm : (Uᴴ) ^ t.val * (U * U ^ t.val) = U * ((Uᴴ) ^ t.val * U ^ t.val) := by
      have hUconj : (Uᴴ) ^ t.val * U = U * (Uᴴ) ^ t.val := by
        have h1 : Uᴴ * U = U * Uᴴ := hUl.trans (Unitary.mem_iff.mp hU).2.symm
        exact (Commute.pow_left h1 t.val).eq
      calc
        (Uᴴ) ^ t.val * (U * U ^ t.val) = ((Uᴴ) ^ t.val * U) * U ^ t.val :=
          (Matrix.mul_assoc _ _ _).symm
        _ = (U * (Uᴴ) ^ t.val) * U ^ t.val := by rw [hUconj]
        _ = U * ((Uᴴ) ^ t.val * U ^ t.val) := Matrix.mul_assoc _ _ _
    rw [hcomm, hpow_left_inv t, Matrix.mul_one, Matrix.one_mulVec] at hmul
    exact hmul
  have hinj_iff : Function.Injective (conditionalState (historyState N U φ)) ↔
      ∀ t : ZMod N, t ≠ 0 → (U ^ t.val).mulVec φ ≠ φ := by
    constructor
    · intro hinj t ht heq
      apply ht
      apply hinj
      rw [hevol.1 t, hevol.1 0, ZMod.val_zero, pow_zero, Matrix.one_mulVec]
      exact heq
    · intro hfull t₁ t₂ heq
      by_contra hne
      have hdiff : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr hne
      apply hfull (t₁ - t₂) hdiff
      rw [hevol.1 t₁, hevol.1 t₂] at heq
      have hmul := congrArg ((Uᴴ) ^ t₂.val).mulVec heq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpow_left_inv t₂, Matrix.one_mulVec,
        ← pow_zmod_neg hU hUN t₂, ← pow_zmod_add hUN (-t₂) t₁, neg_add_eq_sub] at hmul
      exact hmul
  refine ⟨⟨hstat.1, hstat.2.1⟩, hconsec, hinj_iff, ?_⟩
  intro hfull
  have hinj := hinj_iff.mpr hfull
  rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, ZMod.card]

/-- Concrete witness for every `N ≥ 2`: on `S = ZMod N` with `U = clockShift N` and `φ = clockKet 0`,
the history state is stationary under `jointStepOp N (clockShift N)`, yet all `N` conditional slices
are pairwise distinct (and equal `clockKet t`). -/
theorem stationary_but_changing_witness (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    let U := clockShift N
    let φ := clockKet (0 : ZMod N)
    let Ψ := historyState N U φ
    U ∈ unitary (Matrix (ZMod N) (ZMod N) ℂ) ∧
    U ^ N = 1 ∧
    (jointStepOp N U).mulVec Ψ = Ψ ∧
    (wdwConstraint N U).mulVec Ψ = 0 ∧
    (∀ t : ZMod N, conditionalState Ψ t = clockKet t) ∧
    Function.Injective (conditionalState Ψ) ∧
    Nat.card (Set.range (conditionalState Ψ)) = N ∧
    conditionalState Ψ 0 ≠ conditionalState Ψ 1 := by
  dsimp only
  have hpow_ket : ∀ k : ℕ, ((clockShift N) ^ k).mulVec (clockKet (0 : ZMod N)) = clockKet (k : ZMod N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, clockShift_mulVec_clockKet, Nat.cast_add, Nat.cast_one]
  have hcond : ∀ t : ZMod N,
      conditionalState (historyState N (clockShift N) (clockKet 0)) t = clockKet t := by
    intro t
    rw [(conditional_state_evolves clockShift_pow_N (clockKet 0)).1 t, hpow_ket,
      ZMod.natCast_zmod_val]
  have hket_inj : Function.Injective (clockKet (N := N)) := by
    intro t₁ t₂ heq
    have h := congrFun heq t₁
    simp only [clockKet, Pi.single_apply, ite_true] at h
    by_contra hne
    simp [hne] at h
  have hinj : Function.Injective (conditionalState (historyState N (clockShift N) (clockKet 0))) := by
    intro t₁ t₂ heq
    rw [hcond t₁, hcond t₂] at heq
    exact hket_inj heq
  have h01 : (0 : ZMod N) ≠ (1 : ZMod N) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega : N ≠ 1)] at hval
    omega
  have hstat := history_state_stationary clockShift_unitary clockShift_pow_N (clockKet (0 : ZMod N))
  refine ⟨clockShift_unitary, clockShift_pow_N, hstat.1, hstat.2.1, hcond, hinj, ?_, ?_⟩
  · rw [Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card, ZMod.card]
  · intro heq
    exact h01 (hinj heq)

/-- **No change, no conditional time (`no_change_no_conditional_time`)**:
When the system dynamics is trivial (`U = 1`, or more generally `U.mulVec φ = φ`), the history state
factors as an unentangled product `(fun _ => 1) ⊗ φ`, every conditional slice equals `φ`, and by
`MetatimeArrow.no_change_no_time` any finite-alphabet readout along `U.mulVec` is constant with
complexity `1` and admits no strict dynamical order. -/
theorem no_change_no_conditional_time {α : Type*} [Finite α]
    (φ : S → ℂ) (R : (S → ℂ) → α) :
    let U : Matrix S S ℂ := 1
    let Ψ := historyState N U φ
    -- (1) History state is an unentangled product and all conditional slices are equal
    (Ψ = tensorVec (fun _ => (1 : ℂ)) φ ∧
      (∀ t : ZMod N, conditionalState Ψ t = φ) ∧
      (∀ t₁ t₂ : ZMod N, conditionalState Ψ t₁ = conditionalState Ψ t₂) ∧
      Nat.card (Set.range (conditionalState Ψ)) = 1) ∧
    -- (2) Direct link to MetatimeArrow.no_change_no_time: trivial system step yields no time
    (let w₀ : ℕ → α := fun k => R (U.mulVec^[k] φ);
      (∀ k : ℕ, w₀ k = R φ) ∧
      (∀ n : ℕ, complexity w₀ n = 1) ∧
      (∀ n : ℕ, recordHistory U.mulVec R n φ = List.replicate n (R φ)) ∧
      ¬ ∃ Rel : (S → ℂ) → (S → ℂ) → Prop,
        IsStrictOrder (S → ℂ) Rel ∧ ∀ v : S → ℂ, Rel v (U.mulVec v)) := by
  dsimp only
  have hU_id : ((1 : Matrix S S ℂ).mulVec : (S → ℂ) → (S → ℂ)) = id := by
    funext v
    exact Matrix.one_mulVec v
  have hprod : historyState N (1 : Matrix S S ℂ) φ = tensorVec (fun _ => (1 : ℂ)) φ := by
    funext ⟨t, s⟩
    simp [historyState_apply, tensorVec]
  have hcond : ∀ t : ZMod N, conditionalState (historyState N (1 : Matrix S S ℂ) φ) t = φ := by
    intro t
    funext s
    simp [conditionalState, historyState_apply]
  have hcard : Nat.card (Set.range (conditionalState (historyState N (1 : Matrix S S ℂ) φ))) = 1 := by
    have hunique : Unique (Set.range (conditionalState (historyState N (1 : Matrix S S ℂ) φ))) :=
      { default := ⟨φ, 0, hcond 0⟩
        uniq := by rintro ⟨v, t, rfl⟩; exact Subtype.ext (hcond t) }
    exact Nat.card_unique
  have hno := (no_change_no_time φ R).1
  rw [← hU_id] at hno
  exact ⟨⟨hprod, hcond, fun t₁ t₂ => (hcond t₁).trans (hcond t₂).symm, hcard⟩, hno⟩

end StationaryButChanging

/-! ## 4. What Page–Wootters lacks: direction -/

section DirectionLacking

variable {N : ℕ} [NeZero N]
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Clock-reversal unitary matrix `|t⟩ ↦ |-t⟩` on `ZMod N`. -/
def clockReverse (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  Matrix.of fun i j => if i = -j then 1 else 0

/-- Composite Page–Wootters mirror operator `clockReverse N ⊗ₖ 1` on `ZMod N × S → ℂ`. -/
def pwMirrorOp (N : ℕ) [NeZero N] (S : Type*) [Fintype S] [DecidableEq S] :
    Matrix (ZMod N × S) (ZMod N × S) ℂ :=
  clockReverse N ⊗ₖ (1 : Matrix S S ℂ)

/-- Clock-reversal mirror involution on composite states: `(pwMirror Ψ) (t, s) = Ψ (-t, s)`. -/
def pwMirror (Ψ : ZMod N × S → ℂ) : ZMod N × S → ℂ :=
  fun p => Ψ (-p.1, p.2)

theorem clockReverse_conjTranspose :
    (clockReverse N)ᴴ = clockReverse N := by
  ext i j
  simp only [Matrix.conjTranspose_apply, clockReverse, Matrix.of_apply]
  have hiff : j = -i ↔ i = -j := ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · exact star_zero ℂ

theorem clockReverse_mul_self :
    clockReverse N * clockReverse N = (1 : Matrix (ZMod N) (ZMod N) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, clockReverse, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-j)]
  · by_cases h : i = j
    · simp [h]
    · simp [h]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ (-j)) h

theorem clockReverse_unitary :
    clockReverse N ∈ unitary (Matrix (ZMod N) (ZMod N) ℂ) := by
  rw [Unitary.mem_iff]
  change (clockReverse N)ᴴ * clockReverse N = 1 ∧ clockReverse N * (clockReverse N)ᴴ = 1
  rw [clockReverse_conjTranspose, clockReverse_mul_self]
  exact ⟨rfl, rfl⟩

theorem pwMirrorOp_unitary :
    pwMirrorOp N S ∈ unitary (Matrix (ZMod N × S) (ZMod N × S) ℂ) :=
  kronecker_mem_unitary clockReverse_unitary (one_mem (unitary (Matrix S S ℂ)))

theorem pwMirrorOp_mul_self :
    pwMirrorOp N S * pwMirrorOp N S = 1 := by
  unfold pwMirrorOp
  rw [← Matrix.mul_kronecker_mul, clockReverse_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]

theorem pwMirrorOp_mulVec (Ψ : ZMod N × S → ℂ) :
    (pwMirrorOp N S).mulVec Ψ = pwMirror Ψ := by
  funext ⟨t, s⟩
  simp only [Matrix.mulVec, dotProduct, pwMirrorOp, Matrix.kroneckerMap_apply, clockReverse,
    Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type, pwMirror]
  rw [Finset.sum_eq_single (-t)]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'
      simp [Ne.symm hs']
    · intro h
      exact absurd (Finset.mem_univ s) h
  · intro t' _ ht'
    have hne : t ≠ -t' := fun h => ht' (by rw [h, neg_neg])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ (-t)) h

omit [NeZero N] [Fintype S] [DecidableEq S] in
theorem pwMirror_involutive : Function.Involutive (pwMirror (N := N) (S := S)) := by
  intro Ψ
  funext ⟨t, s⟩
  simp [pwMirror]

/-- **Page–Wootters has an exact mirror (`page_wootters_has_mirror`)**:
Reversing the clock (`t ↦ -t`) and reversing the system unitary (`U ↦ Uᴴ`) produces an equally valid
stationary history state and conditional evolution, and the *very same* original history state `Ψ`
is simultaneously stationary under the time-reversed joint step `(jointStepOp N U)ᴴ`:
1. `Uᴴ` is unitary with `(Uᴴ) ^ N = 1`;
2. the unitary involution `pwMirrorOp N S` maps `historyState N U φ` to `historyState N Uᴴ φ`,
   which is stationary under `jointStepOp N Uᴴ` and evolves by `Uᴴ` (`conditionalState ... t = (Uᴴ)^t φ`);
3. the *same* `Ψ = historyState N U φ` is also stationary under the reversed joint step
   `(jointStepOp N U)ᴴ = (clockShift N)ᴴ ⊗ₖ Uᴴ`, and conditioning `Ψ` on `-t` evolves backward by `Uᴴ`:
   `conditionalState Ψ (-(t + 1)) = Uᴴ.mulVec (conditionalState Ψ (-t))`;
4. link to `OscillatorArrow.reversible_order_has_mirror`: on any underlying irrational metatime
   rotation `rot θ`, the inverse rotation `rot (-θ)` has the exact reverse order conjugated by
   `reflectOrbit θ x` and admits no `ExitWithoutReturn`. -/
theorem page_wootters_has_mirror {U : Matrix S S ℂ}
    (hU : U ∈ unitary (Matrix S S ℂ)) (hUN : U ^ N = 1) (φ : S → ℂ)
    {θ : ℝ} (hθ : Irrational θ) (x : Phase) :
    let Ψ := historyState N U φ
    let Ψ_rev := historyState N Uᴴ φ
    -- (1) Reversed unitary is equally valid
    (Uᴴ ∈ unitary (Matrix S S ℂ) ∧ (Uᴴ) ^ N = 1) ∧
    -- (2) Unitary mirror maps Ψ to Ψ_rev, which is stationary and evolves by Uᴴ
    (pwMirrorOp N S ∈ unitary (Matrix (ZMod N × S) (ZMod N × S) ℂ) ∧
      (pwMirrorOp N S).mulVec Ψ = Ψ_rev ∧
      (jointStepOp N Uᴴ).mulVec Ψ_rev = Ψ_rev ∧
      (∀ t : ZMod N, conditionalState Ψ_rev t = ((Uᴴ) ^ t.val).mulVec φ) ∧
      (∀ t : ZMod N, conditionalState Ψ_rev t = conditionalState Ψ (-t))) ∧
    -- (3) The same Ψ is also stationary under the reversed joint step (jointStepOp N U)ᴴ
    ((jointStepOp N U)ᴴ.mulVec Ψ = Ψ ∧
      (∀ t : ZMod N, conditionalState Ψ (-(t + 1)) = Uᴴ.mulVec (conditionalState Ψ (-t)))) ∧
    -- (4) Link to OscillatorArrow.reversible_order_has_mirror
    (OrbitSet (-θ) x = OrbitSet θ x ∧
      (∀ y z : OrbitSet θ x,
        orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) ↔ orbitLt θ x z y) ∧
      (∀ y z : OrbitSet θ x,
        orbitLt θ x (reflectOrbit θ x y) (reflectOrbit θ x z) ↔ orbitLt θ x z y) ∧
      (∀ C : Set Phase, ¬ ExitWithoutReturn (rotBulk θ) C)) := by
  dsimp only
  have hU_star : Uᴴ ∈ unitary (Matrix S S ℂ) := Unitary.star_mem hU
  have hUN_star : (Uᴴ) ^ N = 1 := conjTranspose_pow_N hUN
  have hmir_eq : (pwMirrorOp N S).mulVec (historyState N U φ) = historyState N Uᴴ φ := by
    rw [pwMirrorOp_mulVec]
    funext ⟨t, s⟩
    simp only [pwMirror, historyState_apply, pow_zmod_neg hU hUN t]
  have hrev_stat := history_state_stationary hU_star hUN_star φ
  have hrev_evol := conditional_state_evolves hUN_star φ
  have hstat := history_state_stationary hU hUN φ
  have hsame_rev : (jointStepOp N U)ᴴ.mulVec (historyState N U φ) = historyState N U φ := by
    have hV_inv : (jointStepOp N U)ᴴ * jointStepOp N U = 1 := (Unitary.mem_iff.mp hstat.2.2.2).1
    calc
      (jointStepOp N U)ᴴ.mulVec (historyState N U φ)
          = (jointStepOp N U)ᴴ.mulVec ((jointStepOp N U).mulVec (historyState N U φ)) := by
            rw [hstat.1]
      _ = ((jointStepOp N U)ᴴ * jointStepOp N U).mulVec (historyState N U φ) :=
            Matrix.mulVec_mulVec _ _ _
      _ = historyState N U φ := by rw [hV_inv, Matrix.one_mulVec]
  have hcond_neg : ∀ t : ZMod N,
      conditionalState (historyState N U φ) (-t) = conditionalState (historyState N Uᴴ φ) t := by
    intro t
    funext s
    simp only [conditionalState, historyState_apply, pow_zmod_neg hU hUN t]
  have hcond_rev_step : ∀ t : ZMod N,
      conditionalState (historyState N U φ) (-(t + 1)) =
        Uᴴ.mulVec (conditionalState (historyState N U φ) (-t)) := by
    intro t
    rw [hcond_neg (t + 1), hcond_neg t, hrev_evol.2.1 t]
  have hosc := reversible_order_has_mirror hθ x
  exact ⟨⟨hU_star, hUN_star⟩,
    ⟨pwMirrorOp_unitary, hmir_eq, hrev_stat.1, hrev_evol.1, fun t => (hcond_neg t).symm⟩,
    ⟨hsame_rev, hcond_rev_step⟩,
    ⟨hosc.2.1, hosc.2.2.1, hosc.2.2.2.1.2.2.2, fun C => (hosc.2.2.2.2.2 C).1⟩⟩

/-- The `ℤ`-group bulk generated by the unitary joint Page–Wootters operator `jointStepOp N U`
acting on composite states `ZMod N × S → ℂ`. -/
def pwJointBulk {U : Matrix S S ℂ} (hU : U ∈ unitary (Matrix S S ℂ)) :
    Bulk (Multiplicative ℤ) (ZMod N × S → ℂ) where
  action :=
    let V : unitary (Matrix (ZMod N × S) (ZMod N × S) ℂ) := ⟨jointStepOp N U, jointStepOp_unitary hU⟩
    { smul := fun g Ψ => ((V ^ (Multiplicative.toAdd g : ℤ) : unitary _).val).mulVec Ψ
      one_smul := fun Ψ => by
        change ((V ^ (0 : ℤ) : unitary _).val).mulVec Ψ = Ψ
        simp
      mul_smul := fun g₁ g₂ Ψ => by
        change ((V ^ ((Multiplicative.toAdd g₁ : ℤ) + (Multiplicative.toAdd g₂ : ℤ)) : unitary _).val).mulVec Ψ =
          ((V ^ (Multiplicative.toAdd g₁ : ℤ) : unitary _).val).mulVec
            (((V ^ (Multiplicative.toAdd g₂ : ℤ) : unitary _).val).mulVec Ψ)
        rw [_root_.zpow_add, Matrix.mulVec_mulVec]
        rfl }

/-- The `ℤ`-group bulk of reversible `(clock, conditional state)` steps
`(t, φ) ↦ (t + n, U^n φ)` on `ZMod N × (S → ℂ)`. -/
def pwConditionalBulk {U : Matrix S S ℂ} (hU : U ∈ unitary (Matrix S S ℂ)) :
    Bulk (Multiplicative ℤ) (ZMod N × (S → ℂ)) where
  action :=
    let Uu : unitary (Matrix S S ℂ) := ⟨U, hU⟩
    { smul := fun g p =>
        (p.1 + ((Multiplicative.toAdd g : ℤ) : ZMod N),
          ((Uu ^ (Multiplicative.toAdd g : ℤ) : unitary _).val).mulVec p.2)
      one_smul := fun ⟨t, φ⟩ => by
        apply Prod.ext
        · change t + ((0 : ℤ) : ZMod N) = t
          simp
        · change ((Uu ^ (0 : ℤ) : unitary _).val).mulVec φ = φ
          simp
      mul_smul := fun g₁ g₂ ⟨t, φ⟩ => by
        apply Prod.ext
        · change t + (((Multiplicative.toAdd g₁ : ℤ) + (Multiplicative.toAdd g₂ : ℤ) : ℤ) : ZMod N) =
            (t + ((Multiplicative.toAdd g₂ : ℤ) : ZMod N)) + ((Multiplicative.toAdd g₁ : ℤ) : ZMod N)
          push_cast
          abel
        · change ((Uu ^ ((Multiplicative.toAdd g₁ : ℤ) + (Multiplicative.toAdd g₂ : ℤ)) : unitary _).val).mulVec φ =
            ((Uu ^ (Multiplicative.toAdd g₁ : ℤ) : unitary _).val).mulVec
              (((Uu ^ (Multiplicative.toAdd g₂ : ℤ) : unitary _).val).mulVec φ)
          rw [_root_.zpow_add, Matrix.mulVec_mulVec]
          rfl }

/-- The Wheeler–DeWitt stationary subspace `{ Ψ | (jointStepOp N U).mulVec Ψ = Ψ }`. -/
def StationarySubspace (N : ℕ) [NeZero N] (U : Matrix S S ℂ) : Set (ZMod N × S → ℂ) :=
  { Ψ | (jointStepOp N U).mulVec Ψ = Ψ }

/-- Reconstruct the unique stationary history state from a single clock reading `t₀` and its
conditional system state `v : S → ℂ`. -/
def reconstructFromSlice (N : ℕ) [NeZero N] (U : Matrix S S ℂ) (t₀ : ZMod N) (v : S → ℂ) :
    ZMod N × S → ℂ :=
  historyState N U (((Uᴴ) ^ t₀.val).mulVec v)

/-- Conditioning on any fixed clock reading `t₀` is a **bijection** between the Wheeler–DeWitt
stationary subspace and the system state space `S → ℂ`, with explicit inverse
`reconstructFromSlice N U t₀`. -/
def pwCutEquiv {U : Matrix S S ℂ} (hU : U ∈ unitary (Matrix S S ℂ)) (hUN : U ^ N = 1)
    (t₀ : ZMod N) :
    StationarySubspace N U ≃ (S → ℂ) where
  toFun Ψ := conditionalState Ψ.1 t₀
  invFun v := ⟨reconstructFromSlice N U t₀ v,
    (history_state_stationary hU hUN (((Uᴴ) ^ t₀.val).mulVec v)).1⟩
  left_inv Ψ := by
    apply Subtype.ext
    have hΨ := (stationary_iff_historyState hUN Ψ.1).mp Ψ.2
    have hslice : conditionalState Ψ.1 t₀ = (U ^ t₀.val).mulVec (conditionalState Ψ.1 0) := by
      conv_lhs => rw [hΨ]
      exact (conditional_state_evolves hUN (conditionalState Ψ.1 0)).1 t₀
    change historyState N U (((Uᴴ) ^ t₀.val).mulVec (conditionalState Ψ.1 t₀)) = Ψ.1
    rw [hslice, Matrix.mulVec_mulVec, ← pow_zmod_neg hU hUN t₀, ← pow_zmod_add hUN (-t₀) t₀,
      neg_add_cancel, ZMod.val_zero, pow_zero, Matrix.one_mulVec]
    exact hΨ.symm
  right_inv v := by
    change conditionalState (historyState N U (((Uᴴ) ^ t₀.val).mulVec v)) t₀ = v
    rw [(conditional_state_evolves hUN _).1 t₀, Matrix.mulVec_mulVec, ← pow_zmod_neg hU hUN t₀,
      ← pow_zmod_add hUN t₀ (-t₀), add_neg_cancel, ZMod.val_zero, pow_zero, Matrix.one_mulVec]

/-- **Page–Wootters produces no arrow (`page_wootters_no_arrow`)**:
Unlike a record cut (`MetatimeArrow.arrow_lives_on_record_side`), the Page–Wootters clock cut
applies no non-injective readout and discards nothing into an inaccessible bulk:
1. **No one-way exit**: neither the composite unitary bulk `pwJointBulk hU` nor the conditional
   step bulk `pwConditionalBulk hU` admits `ExitWithoutReturn` on any subset (`NoReentry.group_no_exit_without_return`).
2. **Reversible bijection, zero underdetermination**: at every clock reading `t₀ : ZMod N`,
   conditioning `Ψ ↦ conditionalState Ψ t₀` is a bijection `StationarySubspace N U ≃ (S → ℂ)`
   (`pwCutEquiv`): every single conditional slice uniquely reconstructs the entire stationary whole
   `Ψ`, and hence every other slice `conditionalState Ψ t` (contrast `record_underdetermines_bulk`).
3. **Reversible and autonomous conditional step**: the conditional step `U.mulVec` is bijective with
   two-sided inverse `Uᴴ.mulVec`, so the next and previous conditional states are deterministic
   functions of the current conditional state alone (contrast `record_step_not_autonomous`).
4. **No strict clock order**: on the finite cyclic clock `ZMod N`, no strict order makes `t ↦ t + 1`
   strictly increasing.

*Flag*: parts (2)–(3) hold on the Wheeler–DeWitt stationary subspace for pure unitary conditioning
with no non-injective readout attached. Attaching an irreversible record readout leaves pure
Page–Wootters conditioning and enters `Unification.MetatimeArrow`. -/
theorem page_wootters_no_arrow {U : Matrix S S ℂ}
    (hU : U ∈ unitary (Matrix S S ℂ)) (hUN : U ^ N = 1) :
    -- (1) Group bulks forbid one-way exit everywhere
    (∀ C : Set (ZMod N × S → ℂ), ¬ ExitWithoutReturn (pwJointBulk (N := N) hU) C) ∧
    (∀ C : Set (ZMod N × (S → ℂ)), ¬ ExitWithoutReturn (pwConditionalBulk (N := N) hU) C) ∧
    -- (2) Conditioning at any clock reading t₀ is a bijection on StationarySubspace (zero underdetermination)
    (∀ t₀ : ZMod N,
      Function.Bijective (fun Ψ : StationarySubspace N U => conditionalState Ψ.1 t₀) ∧
      (∀ Ψ : StationarySubspace N U,
        reconstructFromSlice N U t₀ (conditionalState Ψ.1 t₀) = Ψ.1) ∧
      (∀ Ψ₁ Ψ₂ : StationarySubspace N U,
        conditionalState Ψ₁.1 t₀ = conditionalState Ψ₂.1 t₀ → Ψ₁ = Ψ₂)) ∧
    -- (3) Conditional evolution is a reversible autonomous bijection (U.mulVec ↔ Uᴴ.mulVec)
    (Function.LeftInverse Uᴴ.mulVec U.mulVec ∧
      Function.RightInverse Uᴴ.mulVec U.mulVec ∧
      ∀ Ψ : StationarySubspace N U, ∀ t : ZMod N,
        conditionalState Ψ.1 (t + 1) = U.mulVec (conditionalState Ψ.1 t) ∧
        conditionalState Ψ.1 (t - 1) = Uᴴ.mulVec (conditionalState Ψ.1 t)) ∧
    -- (4) No strict order on the finite clock makes the clock tick t ↦ t + 1 strictly increasing
    (¬ ∃ Rel : ZMod N → ZMod N → Prop,
      IsStrictOrder (ZMod N) Rel ∧ ∀ t : ZMod N, Rel t (t + 1)) := by
  have hUl : Uᴴ * U = 1 := (Unitary.mem_iff.mp hU).1
  have hUr : U * Uᴴ = 1 := (Unitary.mem_iff.mp hU).2
  have hleft : Function.LeftInverse Uᴴ.mulVec U.mulVec := fun v => by
    rw [Matrix.mulVec_mulVec, hUl, Matrix.one_mulVec]
  have hright : Function.RightInverse Uᴴ.mulVec U.mulVec := fun v => by
    rw [Matrix.mulVec_mulVec, hUr, Matrix.one_mulVec]
  have hcut : ∀ t₀ : ZMod N,
      Function.Bijective (fun Ψ : StationarySubspace N U => conditionalState Ψ.1 t₀) ∧
      (∀ Ψ : StationarySubspace N U,
        reconstructFromSlice N U t₀ (conditionalState Ψ.1 t₀) = Ψ.1) ∧
      (∀ Ψ₁ Ψ₂ : StationarySubspace N U,
        conditionalState Ψ₁.1 t₀ = conditionalState Ψ₂.1 t₀ → Ψ₁ = Ψ₂) := by
    intro t₀
    let e := pwCutEquiv hU hUN t₀
    refine ⟨e.bijective, fun Ψ => congrArg Subtype.val (e.left_inv Ψ), fun Ψ₁ Ψ₂ h => e.injective h⟩
  have haut : ∀ Ψ : StationarySubspace N U, ∀ t : ZMod N,
      conditionalState Ψ.1 (t + 1) = U.mulVec (conditionalState Ψ.1 t) ∧
      conditionalState Ψ.1 (t - 1) = Uᴴ.mulVec (conditionalState Ψ.1 t) := by
    intro Ψ t
    have hΨ := (stationary_iff_historyState hUN Ψ.1).mp Ψ.2
    have hfwd : conditionalState Ψ.1 (t + 1) = U.mulVec (conditionalState Ψ.1 t) := by
      rw [hΨ]
      exact (conditional_state_evolves hUN (conditionalState Ψ.1 0)).2.1 t
    have hbwd : conditionalState Ψ.1 (t - 1) = Uᴴ.mulVec (conditionalState Ψ.1 t) := by
      have hprev := (stationary_iff_historyState hUN Ψ.1).mp Ψ.2
      have h1 : conditionalState Ψ.1 ((t - 1) + 1) = U.mulVec (conditionalState Ψ.1 (t - 1)) := by
        rw [hprev]
        exact (conditional_state_evolves hUN (conditionalState Ψ.1 0)).2.1 (t - 1)
      rw [sub_add_cancel] at h1
      rw [h1, hleft]
    exact ⟨hfwd, hbwd⟩
  have hno_clock_ord : ¬ ∃ Rel : ZMod N → ZMod N → Prop,
      IsStrictOrder (ZMod N) Rel ∧ ∀ t : ZMod N, Rel t (t + 1) := by
    rintro ⟨Rel, hRel, hstep⟩
    have _ : IsStrictOrder (ZMod N) Rel := hRel
    have hreach : ∀ k : ℕ, 0 < k → ∀ t : ZMod N, Rel t (t + (k : ZMod N)) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        intro t
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · simpa using hstep t
        · have h1 := ih hk' t
          have h2 := hstep (t + (k : ZMod N))
          rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
          exact _root_.trans h1 h2
    have hloop := hreach N (Nat.pos_of_ne_zero (NeZero.ne N)) 0
    simp only [ZMod.natCast_self, add_zero] at hloop
    exact irrefl (0 : ZMod N) hloop
  exact ⟨fun C => group_no_exit_without_return (pwJointBulk hU) C,
    fun C => group_no_exit_without_return (pwConditionalBulk hU) C,
    hcut, ⟨hleft, hright, haut⟩, hno_clock_ord⟩

end DirectionLacking

/-! ## 5. What Page–Wootters lacks: persistence -/

section PersistenceLacking

variable {N : ℕ} [NeZero N]
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **A finite Page–Wootters clock saturates at `N` (`finite_clock_saturates`)**:
Because the clock register `ZMod N` has finite cardinality `N` (with `U ^ N = 1`):
1. the clock-indexed conditional history `k ↦ conditionalState Ψ (k : ZMod N)` is strictly periodic
   of period `N`;
2. its distinguishable conditional states never exceed `N` (both over all `ℕ` and over any finite
   window `Fin m`, matching `OscillatorArrow.finite_storage_saturates`);
3. for *any* finite-alphabet readout `R : (S → ℂ) → α`, the observed conditional itinerary
   `w k = R (conditionalState Ψ (k : ZMod N))` is `EventuallyPeriodic`, has `complexity w n ≤ N` for
   all `n`, and stalls completely for all `n ≥ N` (`complexity w n = complexity w N`), directly via
   `MetatimeArrow.no_change_no_time` (mirroring `OscillatorArrow.commensurate_record_saturates`);
4. no strict order on the visited conditional orbit can make `U.mulVec` strictly increasing.

*Flag*: saturation at `N` is forced by the finite clock size `N` and cyclic closure `U ^ N = 1`. -/
theorem finite_clock_saturates {U : Matrix S S ℂ} (hUN : U ^ N = 1) (φ : S → ℂ)
    {α : Type*} [Finite α] (R : (S → ℂ) → α) :
    let Ψ := historyState N U φ
    let condNat : ℕ → (S → ℂ) := fun k => conditionalState Ψ (k : ZMod N)
    let w : ℕ → α := fun k => R (condNat k)
    let Fwd := Set.range (fun k : ℕ => U.mulVec^[k] φ)
    let stepFwd : Fwd → Fwd := fun y =>
      ⟨U.mulVec y.1, by
        obtain ⟨k, hk⟩ := y.2
        exact ⟨k + 1, by dsimp only at hk ⊢; rw [Function.iterate_succ_apply', hk]⟩⟩
    -- (1) Periodicity of conditional history
    (∀ k : ℕ, condNat (k + N) = condNat k) ∧
    -- (2) Total and finite-window distinguishable conditional states cap at N
    (Nat.card (Set.range condNat) ≤ N ∧
      ∀ m : ℕ, Nat.card (Set.range (fun k : Fin m => condNat k.val)) ≤ N) ∧
    -- (3) Any finite-alphabet readout saturates at ≤ N and stalls for all n ≥ N
    (EventuallyPeriodic w ∧
      (∀ n : ℕ, complexity w n ≤ N) ∧
      (∀ n : ℕ, N ≤ n → complexity w n = complexity w N)) ∧
    -- (4) No strict dynamical order on the conditional orbit
    (¬ ∃ Rel : Fwd → Fwd → Prop, IsStrictOrder Fwd Rel ∧ ∀ y : Fwd, Rel y (stepFwd y)) := by
  dsimp only
  have hevol := conditional_state_evolves hUN φ
  have hiter : ∀ k : ℕ, U.mulVec^[k] φ = (U ^ k).mulVec φ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', Matrix.mulVec_mulVec]
  have hUN_iter : U.mulVec^[N] φ = φ := by
    rw [hiter N, hUN, Matrix.one_mulVec]
  have hper : ∀ k : ℕ,
      conditionalState (historyState N U φ) ((k + N : ℕ) : ZMod N) =
        conditionalState (historyState N U φ) (k : ZMod N) := by
    intro k
    simp [Nat.cast_add]
  have hcard_all :
      Nat.card (Set.range (fun k : ℕ => conditionalState (historyState N U φ) (k : ZMod N))) ≤ N := by
    let g : ZMod N → Set.range (fun k : ℕ => conditionalState (historyState N U φ) (k : ZMod N)) :=
      fun t => ⟨conditionalState (historyState N U φ) t, t.val, by simp⟩
    have hg_surj : Function.Surjective g := by
      rintro ⟨v, k, rfl⟩
      exact ⟨(k : ZMod N), rfl⟩
    have hle := Nat.card_le_card_of_surjective g hg_surj
    simpa [Nat.card_eq_fintype_card, ZMod.card] using hle
  have hcard_win : ∀ m : ℕ,
      Nat.card (Set.range (fun k : Fin m => conditionalState (historyState N U φ) (k.val : ZMod N))) ≤ N := by
    intro m
    let store : ℕ → (S → ℂ) → ZMod N := fun k _ => (k : ZMod N)
    have hfin := finite_storage_saturates store φ m
    rw [ZMod.card] at hfin
    let f : Set.range (fun k : Fin m => store k.val φ) →
        Set.range (fun k : Fin m => conditionalState (historyState N U φ) (k.val : ZMod N)) :=
      fun t => ⟨conditionalState (historyState N U φ) t.1, by
        obtain ⟨k, hk⟩ := t.2
        refine ⟨k, ?_⟩
        dsimp only [store] at hk ⊢
        rw [hk]⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨v, k, rfl⟩
      exact ⟨⟨(k.val : ZMod N), k, rfl⟩, rfl⟩
    exact (Nat.card_le_card_of_surjective f hf_surj).trans hfin
  have hno := (no_change_no_time φ R).2 U.mulVec N (Nat.pos_of_ne_zero (NeZero.ne N)) hUN_iter
  have hw_eq : (fun k : ℕ => R (conditionalState (historyState N U φ) (k : ZMod N))) =
      (fun k : ℕ => R (U.mulVec^[k] φ)) := by
    funext k
    rw [hevol.2.2.1 k, hiter k]
  rw [← hw_eq] at hno
  exact ⟨hper, ⟨hcard_all, hcard_win⟩, ⟨hno.1, hno.2.1, hno.2.2.1⟩, hno.2.2.2⟩

/-- **No finite clock registers incommensurate metatime without merging distinct moments
(`finite_clock_merges_metatime`)**:
For any irrational rotation `rot θ` on `Phase = AddCircle (1 : ℝ)` (incommensurate metatime change)
and any finite `N`-state clock readout `clock : Phase → ZMod N` (`[NeZero N]`):
1. **Early collision (pigeonhole within `N` steps)**: there exist distinct forward moments
   `m < n ≤ N` with distinct phases (`orbit θ x m ≠ orbit θ x n`) ordered in metatime
   (`orbitLt θ x (orbitNat θ x m) (orbitNat θ x n)`), yet identical finite clock reading
   `clock (orbit θ x m) = clock (orbit θ x n)`;
2. **Infinitely many moments merged on a single clock reading**: there exists a clock reading
   `t : ZMod N` whose preimage `{ k : ℕ | clock (orbit θ x (k : ℤ)) = t }` is infinite;
3. **No injective registration**: `clock ∘ (fun k : ℕ => orbit θ x k)` is not injective, and no
   injective map exists from `OrbitSet θ x` into `ZMod N`;
4. **Cannot separate Sturmian records (`MetatimeArrow.finite_storage_cannot_separate_sturmian`)**:
   once `n ≥ N`, no map from the `n + 1` Sturmian length-`n` factors into `ZMod N` is injective.

*Flag*: the merging obstruction is a cardinality/pigeonhole consequence of restricting the clock to
a finite register `ZMod N` while the underlying irrational rotation visits infinitely many distinct
metatime states. -/
theorem finite_clock_merges_metatime {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    (N : ℕ) [NeZero N] (clock : Phase → ZMod N) :
    -- (1) Collision within the first N + 1 moments
    (∃ m n : ℕ, m < n ∧ n ≤ N ∧
      orbit θ x (m : ℤ) ≠ orbit θ x (n : ℤ) ∧
      orbitLt θ x (orbitNat θ x m) (orbitNat θ x n) ∧
      clock (orbit θ x (m : ℤ)) = clock (orbit θ x (n : ℤ))) ∧
    -- (2) Some single clock reading merges infinitely many distinct metatime moments
    (∃ t : ZMod N, { k : ℕ | clock (orbit θ x (k : ℤ)) = t }.Infinite) ∧
    -- (3) No injective clock registration of the orbit
    (¬ Function.Injective (fun k : ℕ => clock (orbit θ x (k : ℤ))) ∧
      ¬ ∃ f : OrbitSet θ x → ZMod N, Function.Injective f) ∧
    -- (4) Cannot separate Sturmian records once n ≥ N
    (∀ n : ℕ, N ≤ n →
      ¬ ∃ encode : factors (arcItinerary θ (Int.fract θ) x) n → ZMod N,
          Function.Injective encode) := by
  have horb_inj := incommensurate_orbit_injective hθ x
  -- (1) Pigeonhole on Fin (N + 1) → ZMod N
  have hcol : ∃ m n : ℕ, m < n ∧ n ≤ N ∧
      orbit θ x (m : ℤ) ≠ orbit θ x (n : ℤ) ∧
      orbitLt θ x (orbitNat θ x m) (orbitNat θ x n) ∧
      clock (orbit θ x (m : ℤ)) = clock (orbit θ x (n : ℤ)) := by
    let f : Fin (N + 1) → ZMod N := fun i => clock (orbit θ x (i.val : ℤ))
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have hcard := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin, ZMod.card] at hcard
      omega
    obtain ⟨i, j, hij_eq, hij_ne⟩ : ∃ i j : Fin (N + 1), f i = f j ∧ i ≠ j := by
      by_contra h
      push Not at h
      exact hnotinj h
    have hval_ne : i.val ≠ j.val := fun h => hij_ne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · refine ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, ?_, ?_, hij_eq⟩
      · intro heq
        have h := horb_inj heq
        omega
      · rw [orbitLt_iff_index_lt hθ x]
        simp only [orbitNat, orbitIndex_orbit]
        exact Int.ofNat_lt.mpr hlt
    · refine ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, ?_, ?_, hij_eq.symm⟩
      · intro heq
        have h := horb_inj heq
        omega
      · rw [orbitLt_iff_index_lt hθ x]
        simp only [orbitNat, orbitIndex_orbit]
        exact Int.ofNat_lt.mpr hgt
  -- (2) Infinite fiber by finite union over ZMod N
  have hinf_fiber : ∃ t : ZMod N, { k : ℕ | clock (orbit θ x (k : ℤ)) = t }.Infinite := by
    by_contra h
    push Not at h
    have hfin_all : (Set.univ : Set ℕ).Finite := by
      have hunion : (Set.univ : Set ℕ) =
          ⋃ t : ZMod N, { k : ℕ | clock (orbit θ x (k : ℤ)) = t } := by
        ext k
        simp
      rw [hunion]
      exact Set.finite_iUnion h
    exact Set.infinite_univ hfin_all
  -- (3) Non-injectivity on ℕ and OrbitSet
  have hnot_inj_nat : ¬ Function.Injective (fun k : ℕ => clock (orbit θ x (k : ℤ))) := by
    intro hinj
    obtain ⟨m, n, hmn, _, _, _, heq⟩ := hcol
    have := hinj heq
    omega
  have hnot_inj_orb : ¬ ∃ f : OrbitSet θ x → ZMod N, Function.Injective f := by
    rintro ⟨f, hf⟩
    have hcomp : Function.Injective (fun k : ℕ => f (orbitNat θ x k)) := by
      intro a b hab
      have h := congrArg Subtype.val (hf hab)
      have h' := horb_inj h
      omega
    have hfin : Finite ℕ := Finite.of_injective _ hcomp
    exact not_finite ℕ
  -- (4) Sturmian separation obstruction via MetatimeArrow
  have hsturm : ∀ n : ℕ, N ≤ n →
      ¬ ∃ encode : factors (arcItinerary θ (Int.fract θ) x) n → ZMod N,
          Function.Injective encode := by
    intro n hn
    have h := (finite_storage_cannot_separate_sturmian hθ x (ZMod N)).2 n
    rw [ZMod.card] at h
    exact h hn
  exact ⟨hcol, hinf_fiber, ⟨hnot_inj_nat, hnot_inj_orb⟩, hsturm⟩

end PersistenceLacking

/-! ## 6. Summary: what metatime adds beneath Page–Wootters -/

section Summary

/-- **Metatime beneath Page–Wootters (`metatime_beneath_page_wootters`)**:
Juxtaposes the finite-dimensional quantum Page–Wootters construction against the metatime + record
cut spine (`Unification.MetatimeArrow.metatime_cut_arrow`):

1. **Page–Wootters (stationary whole + reversible clock cut)**:
   - Stationary whole: `(jointStepOp N U).mulVec Ψ = Ψ` and `(wdwConstraint N U).mulVec Ψ = 0`.
   - Conditional evolution relative to the clock: `conditionalState Ψ (t + 1) = U.mulVec (conditionalState Ψ t)`
     and `conditionalState Ψ (k : ZMod N) = (U ^ k).mulVec φ`.
   - Stationary ≠ unchanging: nontrivial `U.mulVec φ ≠ φ` yields distinct consecutive conditional
     slices, whereas `U = 1` collapses all conditional slices to `φ`.
   - No arrow: exact unitary mirror (`pwMirrorOp` maps `Ψ` to `historyState N Uᴴ φ`; the same `Ψ`
     is stationary under `(jointStepOp N U)ᴴ`), no `ExitWithoutReturn` on `pwJointBulk hU`, and
     exact reconstruction of `Ψ` from any single clock reading `t₀`.
   - Finite-clock saturation and merging: conditional history repeats with period `N`, any readout
     complexity saturates at `≤ N` for `n ≥ N`, and any finite `ZMod N` clock merges infinitely many
     distinct moments of an irrational metatime orbit.

2. **Metatime + record cut (`MetatimeArrow`)**:
   - Underlying incommensurate change (`rot θ` never fixes any phase, `orbit θ x` is injective,
     `orbitLt θ x` linearly orders `OrbitSet θ x`, mirror `rot (-θ)` with no invariant/symmetric
     global clock).
   - Registered time order + direction on the record side: `ForwardHalfOrbit θ x ≃o RecordPoint`,
     prefix extension selects `orbitLt θ x` and rules out `orbitLt (-θ) x`, joint step is lossless
     while the record cut is non-autonomous and infinitely underdetermines the bulk.
   - Non-saturating distinguishability: `complexity w n = n + 1` and `recordEntropy w n = Real.log (n + 1)`
     diverge to `+∞` forever.
   - Landauer thermodynamic cost: bounded storage saturates, while bounded resetting recorders
     obeying the Second Law dissipate strictly rising, unbounded heat and bath entropy in the
     record-extension direction. -/
theorem metatime_beneath_page_wootters
    -- Page–Wootters data
    {N : ℕ} [NeZero N] {S : Type*} [Fintype S] [DecidableEq S]
    {U : Matrix S S ℂ} (hU : U ∈ unitary (Matrix S S ℂ)) (hUN : U ^ N = 1) (φ : S → ℂ)
    {α : Type*} [Finite α] (R_pw : (S → ℂ) → α)
    -- Metatime + record cut data
    {θ : ℝ} (hθ : Irrational θ) (x : Phase)
    (clock : Phase → ZMod N)
    (ι : Type*) [Fintype ι]
    (bath : ThermalBath) (Storage : Type*) [Fintype Storage]
    {M L : ℕ}
    [Fintype (factors (arcItinerary θ (Int.fract θ) x) L)]
    (bitRec : ResettingBitRecorder M bath)
    (winRec : ResettingWindowRecorder (arcItinerary θ (Int.fract θ) x) L bath) :
    let Ψ := historyState N U φ
    let c := Int.fract θ
    let R := arcReadout c
    let w := arcItinerary θ c x
    letI := orbitLinearOrder hθ x
    -- Part A: Page–Wootters = stationary whole + reversible clock cut
    (-- A1: stationary whole + conditional evolution
      ((jointStepOp N U).mulVec Ψ = Ψ ∧
        (wdwConstraint N U).mulVec Ψ = 0 ∧
        (∀ t : ZMod N, conditionalState Ψ (t + 1) = U.mulVec (conditionalState Ψ t)) ∧
        (∀ k : ℕ, conditionalState Ψ (k : ZMod N) = (U ^ k).mulVec φ)) ∧
      -- A2: stationary ≠ unchanging (and U = 1 contrast)
      ((U.mulVec φ ≠ φ → ∀ t : ZMod N, conditionalState Ψ (t + 1) ≠ conditionalState Ψ t) ∧
        (∀ t₁ t₂ : ZMod N,
          conditionalState (historyState N (1 : Matrix S S ℂ) φ) t₁ =
            conditionalState (historyState N (1 : Matrix S S ℂ) φ) t₂)) ∧
      -- A3: no arrow (mirror + group no-exit + reversible reconstruction from any slice)
      (((pwMirrorOp N S).mulVec Ψ = historyState N Uᴴ φ ∧
          (jointStepOp N U)ᴴ.mulVec Ψ = Ψ) ∧
        (∀ C : Set (ZMod N × S → ℂ), ¬ ExitWithoutReturn (pwJointBulk (N := N) hU) C) ∧
        (∀ t₀ : ZMod N, ∀ Ψ' : StationarySubspace N U,
          reconstructFromSlice N U t₀ (conditionalState Ψ'.1 t₀) = Ψ'.1)) ∧
      -- A4: finite clock saturates at N and merges irrational metatime
      ((∀ k : ℕ, conditionalState Ψ ((k + N : ℕ) : ZMod N) = conditionalState Ψ (k : ZMod N)) ∧
        (∀ n : ℕ, N ≤ n →
          complexity (fun k => R_pw (conditionalState Ψ (k : ZMod N))) n =
            complexity (fun k => R_pw (conditionalState Ψ (k : ZMod N))) N) ∧
        (∃ t : ZMod N, { k : ℕ | clock (orbit θ x (k : ℤ)) = t }.Infinite))) ∧
    -- Part B: Metatime + record cut (MetatimeArrow)
    (-- B1: ordered, undirected, uncounted change of the whole
      ((∀ y : Phase, rot θ y ≠ y) ∧
        Function.Injective (orbit θ x) ∧
        (∀ y z : OrbitSet θ x, y < z ↔ orbitLt θ x y z) ∧
        (∀ y z : OrbitSet θ x,
          orbitLt (-θ) x (toNegOrbit θ x y) (toNegOrbit θ x z) ↔ orbitLt θ x z y) ∧
        GlobalObstruction ι) ∧
      -- B2: registered order + direction on the record side (non-autonomous, underdetermined)
      ((∃ e : ForwardHalfOrbit θ x ≃o RecordPoint (rot θ) R x,
          ∀ n : ℕ, (e ⟨orbitNat θ x n, n, rfl⟩).val = recordHistory (rot θ) R n x) ∧
        (¬ ∀ m n : ℕ,
          (recordHistory (rot θ) R m x <+: recordHistory (rot θ) R n x ∧
           recordHistory (rot θ) R m x ≠ recordHistory (rot θ) R n x) →
          orbitLt (-θ) x (toNegOrbit θ x (orbitNat θ x m)) (toNegOrbit θ x (orbitNat θ x n))) ∧
        (∀ n : ℕ, ¬ ∃ F : List Bool → List Bool,
          ∀ s : Phase, F (recordHistory (rot θ) R n s) = recordHistory (rot θ) R (n + 1) s) ∧
        (∀ n : ℕ, (compatibleBulk (rot θ) R (recordHistory (rot θ) R n x)).Infinite)) ∧
      -- B3: non-saturating distinguishability (exact Sturmian n + 1 and diverging record entropy)
      ((∀ n : ℕ, complexity w n = n + 1) ∧
        StrictMono (recordEntropy w) ∧
        Tendsto (recordEntropy w) atTop atTop) ∧
      -- B4: Landauer cost on bounded resetting recorders
      ((∀ n : ℕ, Fintype.card Storage ≤ n →
          ¬ ∃ encode : factors w n → Storage, Function.Injective encode) ∧
        Monotone bitRec.cumHeat ∧
        Tendsto bitRec.cumBathEntropy atTop atTop ∧
        StrictMono winRec.cumBathEntropy ∧
        (∀ m : ℕ, (m : ℝ) * (bath.kT * Real.log ((L + 1 : ℕ) : ℝ)) ≤ winRec.cumHeat m) ∧
        Tendsto winRec.cumBathEntropy atTop atTop)) := by
  dsimp only
  have hstat := history_state_stationary hU hUN φ
  have hevol := conditional_state_evolves hUN φ
  have hchg := stationary_but_changing hU hUN φ
  have hno := no_change_no_conditional_time (N := N) φ R_pw
  have hmir := page_wootters_has_mirror hU hUN φ hθ x
  have hnoarr := page_wootters_no_arrow hU hUN
  have hsat := finite_clock_saturates hUN φ R_pw
  have hmerge := finite_clock_merges_metatime hθ x N clock
  have hmeta := metatime_cut_arrow hθ x ι bath Storage bitRec winRec
  refine ⟨⟨⟨hstat.1, hstat.2.1, hevol.2.1, hevol.2.2.1⟩,
      ⟨hchg.2.1, hno.1.2.2.1⟩,
      ⟨⟨hmir.2.1.2.1, hmir.2.2.1.1⟩, hnoarr.1, fun t₀ => (hnoarr.2.2.1 t₀).2.1⟩,
      ⟨hsat.1, hsat.2.2.1.2.2, hmerge.2.1⟩⟩,
    ⟨⟨hmeta.1.1, hmeta.1.2.1, hmeta.1.2.2.1, hmeta.1.2.2.2.1, hmeta.1.2.2.2.2.2.2⟩,
      ⟨hmeta.2.2.2.1.1, hmeta.2.2.2.1.2.1, hmeta.2.2.1.1, hmeta.2.2.1.2.1⟩,
      ⟨fun n => sturmian_complexity hθ x n, hmeta.2.2.2.1.2.2.2.2.2.1,
        hmeta.2.2.2.1.2.2.2.2.2.2.2⟩,
      ⟨hmeta.2.2.2.2.1, hmeta.2.2.2.2.2.1, hmeta.2.2.2.2.2.2.1, hmeta.2.2.2.2.2.2.2.2.1,
        hmeta.2.2.2.2.2.2.2.2.2.1, hmeta.2.2.2.2.2.2.2.2.2.2⟩⟩⟩

/-- Concrete nested-pulse instantiation (`θ = Real.log 3 / Real.log 2`, `N ≥ 2`, `S = ZMod N`,
`U = clockShift N`, `φ = clockKet 0`): exhibits a genuinely stationary yet changing `N`-state
Page–Wootters history state alongside the non-saturating, directed, Landauer-dissipating metatime
record cut of `two_three_metatime_cut_arrow`. -/
theorem two_three_metatime_beneath_page_wootters (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (x : Phase) (clock : Phase → ZMod N) (bath : ThermalBath)
    (Storage : Type*) [Fintype Storage]
    {M L : ℕ}
    [Fintype (factors (arcItinerary (Real.log 3 / Real.log 2)
      (Int.fract (Real.log 3 / Real.log 2)) x) L)]
    (bitRec : ResettingBitRecorder M bath)
    (winRec : ResettingWindowRecorder (arcItinerary (Real.log 3 / Real.log 2)
      (Int.fract (Real.log 3 / Real.log 2)) x) L bath) :
    let U := clockShift N
    let φ := clockKet (0 : ZMod N)
    let Ψ := historyState N U φ
    let θ := Real.log 3 / Real.log 2
    let w := arcItinerary θ (Int.fract θ) x
    (jointStepOp N U).mulVec Ψ = Ψ ∧
    Function.Injective (conditionalState Ψ) ∧
    conditionalState Ψ 0 ≠ conditionalState Ψ 1 ∧
    (∃ t : ZMod N, { k : ℕ | clock (orbit θ x (k : ℤ)) = t }.Infinite) ∧
    (∀ n : ℕ, complexity w n = n + 1) ∧
    StrictMono winRec.cumBathEntropy ∧
    Tendsto winRec.cumBathEntropy atTop atTop := by
  dsimp only
  have hw := stationary_but_changing_witness N hN
  have hθ := two_three_irrational_ratio
  have hmain := metatime_beneath_page_wootters clockShift_unitary clockShift_pow_N
    (clockKet (0 : ZMod N)) (fun v : ZMod N → ℂ => decide (v 0 = 0))
    hθ x clock Unit bath Storage bitRec winRec
  exact ⟨hw.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2,
    hmain.1.2.2.2.2.2, hmain.2.2.2.1.1, hmain.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2.2⟩

end Summary

end

end Unification.PageWootters
