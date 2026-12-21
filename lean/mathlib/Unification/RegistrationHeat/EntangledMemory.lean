import Unification.RegistrationHeat.KrausConvex

/-!
# The quantum heat law when the memory starts entangled with the system

`QuantumStretch.lean` proved `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN` for a record whose memory
starts uncorrelated with the system (`QuantumCutRecord`) or classically correlated with it through a
classical–quantum state (`CQCutRecord`). This module takes an arbitrary joint state `ω` of the
system `ℂ^ι` and the memory `ℂ^M`, entangled included.

**The model** (`EntangledHistory`). At step `k` the system is conjugated by `U k` and pinched onto
`Π_b ⊗ 1`; the memory is not touched by the system's steps. The memory's basis `|m⟩` is its record
basis: the cut's update `u k` acts on it, so the first write reads the memory in that basis.

**What entanglement with the memory changes, and what it does not** (every item a THEOREM).
* `EntangledHistory.sysMarginal_state`: the system's state `tr_M ω_k` is the state of the history
  that starts from `tr_M ω`. `memMarginal_state`: the memory's state `tr_S ω_k` is `tr_S ω` at every
  step.
* `toCQ`, `cqState_toCQ_apply`, `mixDensity_condState`, `toCQ_law_prob`: reading the memory in its
  record basis dephases it, `ω ↦ Σ_m |m⟩⟨m| ω |m⟩⟨m| = Σ_m ν(m) ρ_m ⊗ |m⟩⟨m|`; this leaves the
  system's state unchanged, and the law of (memory reading, outcomes) is the Born law
  `tr((K_b ⊗ |m⟩⟨m|) ω (K_b ⊗ |m⟩⟨m|)ᴴ)` of `ω` itself. `eq_cqState_of_dephased`: a memory with no
  coherence between its record states is classically correlated with the system.
* `EntangledCutRecord.quantum_clausius_stretch`: for a memory that starts in any joint state with
  the system, over any stretch `[p, q)`, `heat + k_B T ΔH(memory) ≥ k_B T (S(tr_M ω_q) −
  S(tr_M ω_p))`. **No correction term.** The heat law in the form the stretch theorem states holds
  for an entangled start.
* The conditional form. With `S(S|M) = S(ω) − S(tr_S ω)` (negative for an entangled `ω`) and
  `I(S:M) = S(tr_M ω) + S(tr_S ω) − S(ω)`:
  `condVN_stretch_le`: `ΔS(S|M) ≤ H(b_p … b_{q−1} | b₀ … b_{p−1})`;
  `quantum_clausius_conditional`: `heat + k_B T ΔH(memory) ≥ k_B T (ΔS(S|M) − (I_p − I_q))`, with
  `I_p − I_q` the correlation the collapses export from system and memory (the whole keeps it).
* `bell_conditional_uncorrected_fails`: the correction cannot be dropped. For the Bell pair
  `Φ = |ψ⟩⟨ψ|`, `ψ = (|00⟩ + |11⟩)/√2`, pinched once in `{|0⟩, |1⟩}`, with a record that keeps its
  content, `heat + k_B T ΔH(memory) = 0 < k_B T ln 2 = k_B T ΔS(S|M)`: `S(S|M)` rises from `−ln 2`
  to `0`, the system's entropy does not change, and `I₀ − I₁ = ln 2`.
* Corollaries (the earlier laws are cases): `CQCutRecord.quantum_clausius_stretch` (new: the
  classical–quantum law over any stretch), `CQCutRecord.quantum_clausius_stretch_of_entangled`,
  `quantum_clausius_of_entangled`, `QuantumCutRecord.quantum_clausius_stretch_of_entangled`,
  through `CQHistory.toEntangled` (`cqState`) and `QuantumCutRecord.prodCQ`.
* The horizon: `HorizonPencil.EntangledHorizonStretch` (NAMED HYPOTHESIS: each pencil's record is
  the memory of an `EntangledCutRecord`), with `entropy_le_bits`, `condProduced_le_bits`, `heat_ge`,
  `entropy_le_area`; `QuantumHorizonStretch.toEntangled` embeds the product-start structure with the
  same entropy produced.

**NAMED HYPOTHESES.** `EntangledCutRecord` (one second-law process per registration, from the
derived law of (memory, outcome); the same physical input as `QuantumCutRecord` and `CQCutRecord`),
`EntangledHorizonStretch`.

**NOT SHOWN.** (i) The bound with quantum side information, `S(tr_M ω_{k+1}) − S(tr_M ω_k) ≤
S(b_k | M)` for the memory left unread (comparison: it follows from the monotonicity of the Holevo
quantity, equivalently strong subadditivity); the record here reads the memory in a basis.
(ii) A record whose writes act coherently on the memory without reading it. (iii) `I_p ≥ I_q`, that
the system's collapses never create system–memory correlation (comparison: monotonicity of relative
entropy under the pinching `P ⊗ id`).
-/

namespace Unification.RegistrationCore

open MeasurementAsErasure Matrix Landauer Finset
open scoped ComplexOrder Kronecker

noncomputable section

/-! ## Partial traces and the memory's record basis -/

section PartialTrace

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]

/-- The isometry `ℂ^ι → ℂ^ι ⊗ ℂ^M`, `|i⟩ ↦ |i⟩ ⊗ |m⟩`: the system with the memory at `m`. -/
def memSel (m : M) : Matrix (ι × M) ι ℂ := fun x i => if x = (i, m) then 1 else 0

/-- The isometry `ℂ^M → ℂ^ι ⊗ ℂ^M`, `|m⟩ ↦ |i⟩ ⊗ |m⟩`. -/
def sysSel (i : ι) : Matrix (ι × M) M ℂ := fun x m => if x = (i, m) then 1 else 0

theorem memSel_conj_apply (m : M) (X : Matrix (ι × M) (ι × M) ℂ) (i j : ι) :
    ((memSel m)ᴴ * X * memSel m : Matrix ι ι ℂ) i j = X (i, m) (j, m) := by
  simp only [Matrix.mul_apply, conjTranspose_apply, memSel]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (j, m) (fun x _ hx => by simp [hx]) (by simp)]
  simp

theorem sysSel_conj_apply (i : ι) (X : Matrix (ι × M) (ι × M) ℂ) (m m' : M) :
    ((sysSel i)ᴴ * X * sysSel i : Matrix M M ℂ) m m' = X (i, m) (i, m') := by
  simp only [Matrix.mul_apply, conjTranspose_apply, sysSel]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (i, m') (fun x _ hx => by simp [hx]) (by simp)]
  simp

theorem memSel_isometry (m : M) : (memSel (ι := ι) m)ᴴ * memSel (ι := ι) m = (1 : Matrix ι ι ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, memSel, Matrix.one_apply]
  simp only [apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (i, m) (fun x _ hx => by simp [hx]) (by simp)]
  by_cases h : i = j <;> simp [h]

/-- The memory's block of a joint matrix at record state `m`: `⟨m| X |m⟩`, an operator on the
system. -/
def memBlock (X : Matrix (ι × M) (ι × M) ℂ) (m : M) : Matrix ι ι ℂ := (memSel (ι := ι) m)ᴴ * X * memSel m

/-- The partial trace over the memory: `tr_M X = Σ_m ⟨m| X |m⟩`. -/
def trMem (X : Matrix (ι × M) (ι × M) ℂ) : Matrix ι ι ℂ := fun i j => ∑ m, X (i, m) (j, m)

/-- The partial trace over the system: `tr_S X = Σ_i ⟨i| X |i⟩`. -/
def trSys (X : Matrix (ι × M) (ι × M) ℂ) : Matrix M M ℂ := fun m m' => ∑ i, X (i, m) (i, m')

theorem trMem_eq_sum_memBlock (X : Matrix (ι × M) (ι × M) ℂ) : trMem X = ∑ m, memBlock X m := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [memBlock, memSel_conj_apply, trMem]

theorem trSys_eq_sum (X : Matrix (ι × M) (ι × M) ℂ) :
    trSys X = ∑ i, (sysSel (M := M) i)ᴴ * X * sysSel i := by
  ext m m'
  rw [Matrix.sum_apply]
  simp only [sysSel_conj_apply, trSys]

omit [DecidableEq ι] [DecidableEq M] in
theorem trace_trMem (X : Matrix (ι × M) (ι × M) ℂ) : (trMem X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, trMem]
  rw [Fintype.sum_prod_type]

omit [DecidableEq ι] [DecidableEq M] in
theorem trace_trSys (X : Matrix (ι × M) (ι × M) ℂ) : (trSys X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, trSys]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- The system's state: the partial trace of the joint state over the memory. -/
def sysMarginal (ω : DensityMatrix (ι × M)) : DensityMatrix ι where
  mat := trMem ω.mat
  posSemidef := by
    rw [trMem_eq_sum_memBlock]
    exact posSemidef_sum _ fun m _ => ω.posSemidef.conjTranspose_mul_mul_same _
  trace_eq_one := by rw [trace_trMem, ω.trace_eq_one]

/-- The memory's state: the partial trace of the joint state over the system. -/
def memMarginal (ω : DensityMatrix (ι × M)) : DensityMatrix M where
  mat := trSys ω.mat
  posSemidef := by
    rw [trSys_eq_sum]
    exact posSemidef_sum _ fun i _ => ω.posSemidef.conjTranspose_mul_mul_same _
  trace_eq_one := by rw [trace_trSys, ω.trace_eq_one]

omit [DecidableEq ι] in
/-- `tr_M ((A ⊗ 1) X (B ⊗ 1)) = A (tr_M X) B`: an operator on the system passes through the trace
over the memory. -/
theorem trMem_kron_conj (A B : Matrix ι ι ℂ) (X : Matrix (ι × M) (ι × M) ℂ) :
    trMem ((A ⊗ₖ (1 : Matrix M M ℂ)) * X * (B ⊗ₖ (1 : Matrix M M ℂ))) = A * trMem X * B := by
  ext i j
  simp only [trMem, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
/-- `tr_S ((A ⊗ 1) X (B ⊗ 1)) = tr_S (((B A) ⊗ 1) X)`: the cyclicity of the trace over the system. -/
theorem trSys_kron_conj (A B : Matrix ι ι ℂ) (X : Matrix (ι × M) (ι × M) ℂ) :
    trSys ((A ⊗ₖ (1 : Matrix M M ℂ)) * X * (B ⊗ₖ (1 : Matrix M M ℂ))) =
      trSys (((B * A) ⊗ₖ (1 : Matrix M M ℂ)) * X) := by
  ext m m'
  simp only [trSys, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq M] in
theorem trMem_sum {α : Type*} (s : Finset α) (X : α → Matrix (ι × M) (ι × M) ℂ) :
    trMem (∑ a ∈ s, X a) = ∑ a ∈ s, trMem (X a) := by
  ext i j
  simp only [trMem, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq ι] [Fintype M] [DecidableEq M] in
theorem trSys_sum {α : Type*} (s : Finset α) (X : α → Matrix (ι × M) (ι × M) ℂ) :
    trSys (∑ a ∈ s, X a) = ∑ a ∈ s, trSys (X a) := by
  ext i j
  simp only [trSys, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq ι] [Fintype M] [DecidableEq M] in
theorem trSys_add (X Y : Matrix (ι × M) (ι × M) ℂ) : trSys (X + Y) = trSys X + trSys Y := by
  ext i j; simp only [trSys, Matrix.add_apply, Finset.sum_add_distrib]

theorem trSys_one_kron_mul (X : Matrix (ι × M) (ι × M) ℂ) :
    trSys (((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix M M ℂ)) * X) = trSys X := by
  rw [one_kronecker_one, Matrix.one_mul]

omit [Fintype ι] [Fintype M] in
/-- The blocks of `blk` seen on the joint space: `Π_b ⊗ 1`. -/
theorem blockProj_fst {β : Type*} [DecidableEq β] (blk : ι → β) (b : β) :
    blockProj (fun x : ι × M => blk x.1) b = blockProj blk b ⊗ₖ (1 : Matrix M M ℂ) := by
  ext x y
  rw [blockProj_apply, kronecker_apply, blockProj_apply, Matrix.one_apply]
  obtain ⟨i, m⟩ := x
  obtain ⟨j, m'⟩ := y
  by_cases hij : i = j <;> by_cases hm : m = m' <;> simp [hij, hm]

omit [Fintype ι] [DecidableEq ι] [Fintype M] in
theorem kron_one_sum {α : Type*} (s : Finset α) (C : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, C a) ⊗ₖ (1 : Matrix M M ℂ) = ∑ a ∈ s, C a ⊗ₖ (1 : Matrix M M ℂ) := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

omit [Fintype M] in
/-- `A ⊗ |m⟩⟨m| = S_m A S_mᴴ`. -/
theorem kron_single_eq (A : Matrix ι ι ℂ) (m : M) :
    A ⊗ₖ Matrix.single m m (1 : ℂ) = memSel m * A * (memSel (ι := ι) m)ᴴ := by
  ext ⟨i, n⟩ ⟨j, n'⟩
  rw [kronecker_apply, Matrix.single_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, memSel, apply_ite star, star_one, star_zero,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  by_cases h1 : n = m <;> by_cases h2 : n' = m <;> simp [h1, h2, Prod.ext_iff, eq_comm]
  all_goals intro h
  all_goals simp_all

/-- `tr(A ⟨m|X|m⟩ Aᴴ) = tr((A ⊗ |m⟩⟨m|) X (A ⊗ |m⟩⟨m|)ᴴ)`: the Born weight of `A` on the system
with the memory read at `m`. -/
theorem trace_memBlock_conj (A : Matrix ι ι ℂ) (X : Matrix (ι × M) (ι × M) ℂ) (m : M) :
    (A * memBlock X m * Aᴴ).trace =
      ((A ⊗ₖ Matrix.single m m (1 : ℂ)) * X * (A ⊗ₖ Matrix.single m m (1 : ℂ))ᴴ).trace := by
  rw [kron_single_eq]
  have e : memSel m * A * (memSel (ι := ι) m)ᴴ * X * (memSel m * A * (memSel (ι := ι) m)ᴴ)ᴴ =
      memSel m * (A * memBlock X m * Aᴴ) * (memSel (ι := ι) m)ᴴ := by
    simp only [memBlock, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [e]
  conv_rhs => rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, memSel_isometry, Matrix.one_mul]

end PartialTrace

/-! ## A memory entangled with the system: the joint history -/

section Joint

variable {ι M β : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype β]
  [DecidableEq β]

/-- **A system and a memory in an arbitrary joint state.** `ω` is any density matrix on
`ℂ^ι ⊗ ℂ^M`: product, classically correlated or entangled. At step `k` the system is conjugated
by `U k` and pinched onto the blocks `blk k`; the memory is not touched by the system's steps. The
memory's basis `|m⟩` is its record basis: the cut's update `u` acts on it. -/
structure EntangledHistory (ι M β : Type*) [Fintype ι] [DecidableEq ι] [Fintype M]
    [DecidableEq M] where
  ω : DensityMatrix (ι × M)
  U : ℕ → Matrix ι ι ℂ
  unitary : ∀ k, (U k)ᴴ * U k = 1
  blk : ℕ → ι → β

namespace EntangledHistory

variable (E : EntangledHistory ι M β)

omit [Fintype β] [DecidableEq β] in
theorem kron_unitary (k : ℕ) :
    (E.U k ⊗ₖ (1 : Matrix M M ℂ))ᴴ * (E.U k ⊗ₖ (1 : Matrix M M ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, E.unitary k, Matrix.one_mul,
    one_kronecker_one]

/-- The history of system and memory together: `U k ⊗ 1`, then the pinching onto `Π_b ⊗ 1`. -/
def joint : QuantumHistory (ι × M) β where
  ρ₀ := E.ω
  U k := E.U k ⊗ₖ (1 : Matrix M M ℂ)
  unitary := E.kron_unitary
  blk k x := E.blk k x.1

/-- The system's own history, from its marginal `tr_M ω`. -/
def sys : QuantumHistory ι β := ⟨sysMarginal E.ω, E.U, E.unitary, E.blk⟩

theorem pinch_fst (k : ℕ) (Y : Matrix (ι × M) (ι × M) ℂ) :
    pinch (fun x : ι × M => E.blk k x.1) Y =
      ∑ b, (blockProj (E.blk k) b ⊗ₖ (1 : Matrix M M ℂ)) * Y *
        (blockProj (E.blk k) b ⊗ₖ (1 : Matrix M M ℂ)) := by
  unfold pinch
  simp_rw [blockProj_fst]

theorem trMem_step (k : ℕ) (X : Matrix (ι × M) (ι × M) ℂ) :
    trMem (pinch (fun x : ι × M => E.blk k x.1) (unitaryConj (E.U k ⊗ₖ (1 : Matrix M M ℂ)) X)) =
      pinch (E.blk k) (unitaryConj (E.U k) (trMem X)) := by
  rw [pinch_fst, trMem_sum]
  unfold pinch unitaryConj
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_one, trMem_kron_conj, trMem_kron_conj]

theorem trSys_step (k : ℕ) (X : Matrix (ι × M) (ι × M) ℂ) :
    trSys (pinch (fun x : ι × M => E.blk k x.1) (unitaryConj (E.U k ⊗ₖ (1 : Matrix M M ℂ)) X)) =
      trSys X := by
  rw [pinch_fst, trSys_sum]
  simp_rw [trSys_kron_conj, blockProj_mul_same]
  rw [← trSys_sum, ← Finset.sum_mul, ← kron_one_sum, sum_blockProj, trSys_one_kron_mul]
  unfold unitaryConj
  rw [conjTranspose_kronecker, conjTranspose_one, trSys_kron_conj, E.unitary k, trSys_one_kron_mul]

/-- **THEOREM** (the system's state is its own history). After `k` steps the system's marginal of
the joint state is the state of the history that starts from `tr_M ω`: whatever the memory holds,
entangled or not, it does not change what the system's steps do to the system. -/
theorem sysMarginal_state (k : ℕ) : sysMarginal (E.joint.state k) = E.sys.state k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply DensityMatrix.ext
    change trMem (pinch (fun x : ι × M => E.blk k x.1)
      (unitaryConj (E.U k ⊗ₖ (1 : Matrix M M ℂ)) (E.joint.state k).mat)) = _
    rw [E.trMem_step]
    change _ = pinch (E.blk k) (unitaryConj (E.U k) (E.sys.state k).mat)
    rw [← ih]
    rfl

/-- **THEOREM** (the memory's state is untouched). After `k` steps the memory's marginal of the
joint state is its marginal at the start. -/
theorem memMarginal_state (k : ℕ) : memMarginal (E.joint.state k) = memMarginal E.ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply DensityMatrix.ext
    change trSys (pinch (fun x : ι × M => E.blk k x.1)
      (unitaryConj (E.U k ⊗ₖ (1 : Matrix M M ℂ)) (E.joint.state k).mat)) = _
    rw [E.trSys_step]
    exact congrArg DensityMatrix.mat ih

/-! ### The memory read in its record basis -/

/-- The law of the memory's record state at the start: `ν(m) = ⟨m| tr_S ω |m⟩`. -/
def memLaw : ProbDist M := diagDist (memMarginal E.ω)

omit [Fintype β] [DecidableEq β] in
theorem trace_memBlock (m : M) : (memBlock E.ω.mat m).trace = ((E.memLaw.prob m : ℝ) : ℂ) := by
  have h : (memBlock E.ω.mat m).trace = (memMarginal E.ω).mat m m := by
    simp only [Matrix.trace, Matrix.diag, memBlock, memSel_conj_apply]
    rfl
  rw [h]
  exact ((memMarginal E.ω).diag_eq_ofReal m).symm

omit [Fintype β] [DecidableEq β] in
theorem memBlock_posSemidef (m : M) : (memBlock E.ω.mat m).PosSemidef :=
  E.ω.posSemidef.conjTranspose_mul_mul_same _

/-- The system's state given that the memory reads `m` (the system's marginal if `ν(m) = 0`). -/
def condState (m : M) : DensityMatrix ι :=
  if h : E.memLaw.prob m = 0 then sysMarginal E.ω else
    { mat := (((E.memLaw.prob m)⁻¹ : ℝ) : ℂ) • memBlock E.ω.mat m
      posSemidef := (E.memBlock_posSemidef m).smul (by
        exact_mod_cast inv_nonneg.2 (E.memLaw.nonneg m))
      trace_eq_one := by
        rw [trace_smul, E.trace_memBlock, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ h,
          Complex.ofReal_one] }

omit [Fintype β] [DecidableEq β] in
/-- **THEOREM**. `ν(m) ρ_m = ⟨m| ω |m⟩` for every `m`. -/
theorem smul_condState (m : M) :
    ((E.memLaw.prob m : ℝ) : ℂ) • (E.condState m).mat = memBlock E.ω.mat m := by
  by_cases h : E.memLaw.prob m = 0
  · have h0 : memBlock E.ω.mat m = 0 := by
      rw [← (E.memBlock_posSemidef m).trace_eq_zero_iff, E.trace_memBlock, h, Complex.ofReal_zero]
    rw [h0, h, Complex.ofReal_zero, zero_smul]
  · unfold condState
    simp only [h, ↓reduceDIte]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_smul]

/-- **The memory read in its record basis.** The classical–quantum state
`Σ_m ν(m) |m⟩⟨m| ⊗ ρ_m` obtained by dephasing the memory of `ω` in its record basis, with the
system's steps. -/
def toCQ : CQHistory M ι β := ⟨E.memLaw, E.condState, E.U, E.unitary, E.blk⟩

omit [Fintype β] [DecidableEq β] in
/-- **THEOREM**. Dephasing the memory does not change the system's state: `Σ_m ν(m) ρ_m = tr_M ω`. -/
theorem mixDensity_condState : mixDensity E.memLaw E.condState = sysMarginal E.ω := by
  apply DensityMatrix.ext
  change ∑ m, ((E.memLaw.prob m : ℝ) : ℂ) • (E.condState m).mat = trMem E.ω.mat
  simp_rw [E.smul_condState]
  exact (trMem_eq_sum_memBlock _).symm

omit [Fintype β] [DecidableEq β] in
theorem toCQ_mixed : E.toCQ.mixed = E.sys := by
  unfold CQHistory.mixed sys
  rw [show E.toCQ.ν = E.memLaw from rfl, show E.toCQ.ρ = E.condState from rfl,
    mixDensity_condState]
  rfl

/-- **THEOREM** (the system's state, entangled start). After `k` steps the system's marginal of
the joint state is the state of the classical–quantum history obtained by reading the memory in
its record basis. -/
theorem sysMarginal_state_eq_cq (k : ℕ) : sysMarginal (E.joint.state k) = E.toCQ.mixed.state k := by
  rw [E.sysMarginal_state, E.toCQ_mixed]

/-- The record's law in terms of the memory's block: `p(m, b) = tr(K_b ⟨m|ω|m⟩ K_bᴴ)`. -/
theorem toCQ_law_prob_block (k : ℕ) (m : M) (b : Fin k → β) :
    (E.toCQ.law k).prob (m, b) =
      ((E.sys.seqOp k b * memBlock E.ω.mat m * (E.sys.seqOp k b)ᴴ).trace).re := by
  rw [← E.smul_condState]
  change E.memLaw.prob m * ((E.toCQ.comp m).seqDist k).prob b = _
  rw [seqDist_prob, E.toCQ.seqOp_comp, E.toCQ_mixed, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rfl

/-- **THEOREM** (the Born rule for the record's law). The probability that the memory reads `m`
and the first `k` outcomes are `b` is `tr((K_b ⊗ |m⟩⟨m|) ω (K_b ⊗ |m⟩⟨m|)ᴴ)`, with
`K_b = Π_{b_{k−1}} U_{k−1} ⋯ Π_{b₀} U₀` the system's operator of those outcomes. So the record's law
used below is derived from the joint state `ω`, entangled or not, by the Born rule. -/
theorem toCQ_law_prob (k : ℕ) (m : M) (b : Fin k → β) :
    (E.toCQ.law k).prob (m, b) =
      (((E.sys.seqOp k b ⊗ₖ Matrix.single m m (1 : ℂ)) * E.ω.mat *
        (E.sys.seqOp k b ⊗ₖ Matrix.single m m (1 : ℂ))ᴴ).trace).re := by
  rw [← trace_memBlock_conj]
  exact E.toCQ_law_prob_block k m b

end EntangledHistory

end Joint

/-! ## The classical–quantum record over a stretch -/

section CQStretch

variable {ι M β : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype β]
  [DecidableEq β]

namespace CQCutRecord

variable {bath : ThermalBath} (R : CQCutRecord bath M ι β)

/-- **THEOREM** (one step, prior correlated through a classical–quantum state).
`S(ρ_{k+1}) − S(ρ_k) ≤ H(b_k | memory_k)`. -/
theorem step_entropy_le_memJoint (k : ℕ) :
    vonNeumannEntropy (R.cq.mixed.state (k + 1)) - vonNeumannEntropy (R.cq.mixed.state k) ≤
      condEntropy (R.toHistory.joint k) := by
  have h1 := R.cq.step_entropy_le k
  rw [← R.cq.condEntropy_fullJoint k] at h1
  exact h1.trans (R.cq.condEntropy_fullJoint_le_memJoint R.u k)

/-- **THEOREM** (the stretch bound, classical–quantum prior). For `p ≤ q`,
`S(ρ_q) − S(ρ_p) ≤ Σ_{k∈[p,q)} H(b_k | memory_k)`. -/
theorem entropy_stretch_le_condInfo {p q : ℕ} (hpq : p ≤ q) :
    vonNeumannEntropy (R.cq.mixed.state q) - vonNeumannEntropy (R.cq.mixed.state p) ≤
      R.toHistory.condInfo p q := by
  induction q, hpq using Nat.le_induction with
  | base => simp [CorrRecordHistory.condInfo]
  | succ q hpq ih =>
    rw [CorrRecordHistory.condInfo, Finset.sum_Ico_succ_top hpq]
    have := R.step_entropy_le_memJoint q
    rw [CorrRecordHistory.condInfo] at ih
    linarith

/-- **THEOREM** (quantum Clausius over any stretch, classical–quantum prior). For `p ≤ q`,
`heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN` over `[p, q)`, no mutual-information term. At `p = 0` this
is `CQCutRecord.quantum_clausius`. -/
theorem quantum_clausius_stretch {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (R.cq.mixed.state q) - vonNeumannEntropy (R.cq.mixed.state p)) -
      (shannonEntropy (R.toHistory.record q) - shannonEntropy (R.toHistory.record p))) ≤
      R.toHistory.heat p q := by
  have h1 := R.toHistory.heat_ge hpq
  have h2 := R.entropy_stretch_le_condInfo hpq
  have := bath.kT_pos
  nlinarith

end CQCutRecord

end CQStretch

/-! ## The record of an entangled memory -/

section EntRecord

variable {ι M β : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype β]
  [DecidableEq β]

/-- **NAMED HYPOTHESIS: the record of a memory that starts in any joint state with the system.**
The memory of an `EntangledHistory` absorbs the outcome of step `k` by the cut's update `u k`, which
acts on its record basis; at every step one second-law process takes the law of (memory, outcome)
to the updated memory, the outcome's carrier left at `slot`. The law of (memory, outcome) is the
Born law of the joint state with the memory read in its record basis
(`EntangledHistory.toCQ_law_prob`). The same physical input as `CQCutRecord` and
`QuantumCutRecord`: one second-law process per registration. -/
structure EntangledCutRecord (bath : ThermalBath) (ι M β : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype M] [DecidableEq M] [Fintype β] [DecidableEq β] where
  ent : EntangledHistory ι M β
  u : ℕ → M → β → M
  slot : β
  proc : ℕ → ThermodynamicProcess (Ω := M × β) bath
  initial_eq : ∀ k, (proc k).initial = ent.toCQ.memJoint u k
  final_eq : ∀ k, (proc k).final = (fstDist (ent.toCQ.memJoint u (k + 1))).prod
    (ProbDist.pointMass slot)

namespace EntangledCutRecord

variable {bath : ThermalBath} (R : EntangledCutRecord bath ι M β)

/-- The same registrations, with the memory read in its record basis. -/
def toCQRecord : CQCutRecord bath M ι β :=
  ⟨R.ent.toCQ, R.u, R.slot, R.proc, R.initial_eq, R.final_eq⟩

/-- The registrations as a record history. -/
def toHistory : CorrRecordHistory bath M β := R.toCQRecord.toHistory

/-- The entropy of the system's state after `k` steps, `S(tr_M ω_k)`. -/
def sysEntropy (k : ℕ) : ℝ := vonNeumannEntropy (sysMarginal (R.ent.joint.state k))

/-- **THEOREM** (quantum Clausius for a memory entangled with the system, any stretch). For
`p ≤ q`, `heat + k_B T ΔH(memory) ≥ k_B T ΔS_vN`, with `ΔS_vN` the entropy produced in the system's
state over `[p, q)`. No correction term: the start may be entangled. -/
theorem quantum_clausius_stretch {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((R.sysEntropy q - R.sysEntropy p) -
      (shannonEntropy (R.toHistory.record q) - shannonEntropy (R.toHistory.record p))) ≤
      R.toHistory.heat p q := by
  have h := R.toCQRecord.quantum_clausius_stretch hpq
  unfold sysEntropy
  rw [R.ent.sysMarginal_state_eq_cq, R.ent.sysMarginal_state_eq_cq]
  exact h

/-- **THEOREM** (the entropy bound behind it). `S(tr_M ω_q) − S(tr_M ω_p) ≤
Σ_{k∈[p,q)} H(b_k | memory_k)`. -/
theorem sysEntropy_stretch_le {p q : ℕ} (hpq : p ≤ q) :
    R.sysEntropy q - R.sysEntropy p ≤ R.toHistory.condInfo p q := by
  have h := R.toCQRecord.entropy_stretch_le_condInfo hpq
  unfold sysEntropy
  rw [R.ent.sysMarginal_state_eq_cq, R.ent.sysMarginal_state_eq_cq]
  exact h

/-! ### The conditional form -/

/-- The joint entropy `S(ω_k)` of system and memory. -/
def jointEntropy (k : ℕ) : ℝ := vonNeumannEntropy (R.ent.joint.state k)

/-- The memory's entropy `S(tr_S ω_k)`. -/
def memEntropy (k : ℕ) : ℝ := vonNeumannEntropy (memMarginal (R.ent.joint.state k))

/-- The conditional von Neumann entropy `S(S | M)_k = S(ω_k) − S(tr_S ω_k)`; negative for an
entangled state such as `Φ`. -/
def condVN (k : ℕ) : ℝ := R.jointEntropy k - R.memEntropy k

/-- The quantum mutual information `I(S : M)_k = S(tr_M ω_k) + S(tr_S ω_k) − S(ω_k)`. -/
def mutualVN (k : ℕ) : ℝ := R.sysEntropy k + R.memEntropy k - R.jointEntropy k

theorem condVN_add_mutualVN (k : ℕ) : R.condVN k + R.mutualVN k = R.sysEntropy k := by
  unfold condVN mutualVN; ring

theorem memEntropy_eq (k : ℕ) : R.memEntropy k = R.memEntropy 0 := by
  unfold memEntropy
  rw [R.ent.memMarginal_state k]
  rfl

/-- **THEOREM** (the conditional entropy over a stretch, with the labels' own information). For
`p ≤ q`, `S(S|M)_q − S(S|M)_p ≤ H(b_p … b_{q−1} | b₀ … b_{p−1})`: the memory's content does not
enter. -/
theorem condVN_stretch_le {p q : ℕ} (hpq : p ≤ q) :
    R.condVN q - R.condVN p ≤ ∑ k ∈ Finset.Ico p q, condEntropy (R.ent.joint.seqJoint k) := by
  have h := (R.ent.joint.entropy_stretch_le hpq).1
  unfold condVN jointEntropy
  rw [R.memEntropy_eq q, R.memEntropy_eq p]
  linarith

/-- **THEOREM** (the corrected conditional law). For `p ≤ q`,
`heat + k_B T ΔH(memory) ≥ k_B T (ΔS(S|M) − (I(S:M)_p − I(S:M)_q))`. The correction is the
system–memory correlation that the collapses of the stretch export from system and memory. It is the stretch theorem
rewritten by `S(S|M) + I(S:M) = S(S)`, so it is exactly as sharp. The correlation is exported from
system and memory, not from the whole: each pinching is the partial trace of a unitary. -/
theorem quantum_clausius_conditional {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((R.condVN q - R.condVN p) - (R.mutualVN p - R.mutualVN q) -
      (shannonEntropy (R.toHistory.record q) - shannonEntropy (R.toHistory.record p))) ≤
      R.toHistory.heat p q := by
  have h := R.quantum_clausius_stretch hpq
  have e1 := R.condVN_add_mutualVN p
  have e2 := R.condVN_add_mutualVN q
  have e : (R.condVN q - R.condVN p) - (R.mutualVN p - R.mutualVN q) =
      R.sysEntropy q - R.sysEntropy p := by linarith
  rw [e]; exact h

end EntangledCutRecord

end EntRecord

/-! ## The new law generalises the earlier ones -/

section Reduction

variable {ι M β : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype β]
  [DecidableEq β]

theorem corrRecordHistory_eq {bath : ThermalBath} {R : Type*} [Fintype R] [DecidableEq R]
    {A B : CorrRecordHistory bath R β} (hj : A.joint = B.joint) (ha : A.absorb = B.absorb)
    (hs : A.slot = B.slot) (hp : A.proc = B.proc) : A = B := by
  cases A; cases B
  cases hj; cases ha; cases hs; cases hp
  rfl

/-- The classical–quantum state `Σ_m ν(m) ρ_m ⊗ |m⟩⟨m|`. -/
def cqState (ν : ProbDist M) (ρ : M → DensityMatrix ι) : DensityMatrix (ι × M) where
  mat := ∑ m, ((ν.prob m : ℝ) : ℂ) • ((ρ m).mat ⊗ₖ Matrix.single m m (1 : ℂ))
  posSemidef := posSemidef_sum _ fun m _ => by
    rw [kron_single_eq]
    exact ((ρ m).posSemidef.mul_mul_conjTranspose_same _).smul (by exact_mod_cast ν.nonneg m)
  trace_eq_one := by
    rw [trace_sum]
    simp_rw [trace_smul, kron_single_eq, Matrix.trace_mul_comm (memSel _ * _), ← Matrix.mul_assoc,
      memSel_isometry, Matrix.one_mul, (ρ _).trace_eq_one, smul_eq_mul, mul_one]
    exact_mod_cast ν.sum_eq_one

theorem memBlock_cqState (ν : ProbDist M) (ρ : M → DensityMatrix ι) (m : M) :
    memBlock (cqState ν ρ).mat m = ((ν.prob m : ℝ) : ℂ) • (ρ m).mat := by
  ext i j
  rw [memBlock, memSel_conj_apply]
  change (∑ m', ((ν.prob m' : ℝ) : ℂ) • ((ρ m').mat ⊗ₖ Matrix.single m' m' (1 : ℂ))) (i, m) (j, m) = _
  rw [Matrix.sum_apply, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'
    simp [hm']
  · simp

theorem cqState_apply (ν : ProbDist M) (ρ : M → DensityMatrix ι) (i j : ι) (m m' : M) :
    (cqState ν ρ).mat (i, m) (j, m') = if m = m' then ((ν.prob m : ℝ) : ℂ) * (ρ m).mat i j else 0 := by
  change (∑ n, ((ν.prob n : ℝ) : ℂ) • ((ρ n).mat ⊗ₖ Matrix.single n n (1 : ℂ))) (i, m) (j, m') = _
  rw [Matrix.sum_apply, Finset.sum_eq_single m]
  · by_cases h : m = m' <;> simp [h]
  · intro n _ hn
    simp only [Matrix.smul_apply, kronecker_apply, Matrix.single_apply]
    simp [hn]
  · simp

omit [Fintype β] [DecidableEq β] in
/-- **THEOREM** (reading the memory is dephasing it). The classical–quantum state of
`EntangledHistory.toCQ` is `ω` with every entry between two different record states of the memory
set to zero: `Σ_m |m⟩⟨m| ω |m⟩⟨m|`. -/
theorem EntangledHistory.cqState_toCQ_apply (E : EntangledHistory ι M β) (i j : ι) (m m' : M) :
    (cqState E.memLaw E.condState).mat (i, m) (j, m') =
      if m = m' then E.ω.mat (i, m) (j, m) else 0 := by
  rw [cqState_apply]
  by_cases h : m = m'
  · subst h
    simp only [↓reduceIte]
    have := congrFun (congrFun (E.smul_condState m) i) j
    rw [Matrix.smul_apply, smul_eq_mul, memBlock, memSel_conj_apply] at this
    exact this
  · simp only [h, ↓reduceIte]

omit [Fintype β] [DecidableEq β] in
/-- **THEOREM** (a memory already dephased in its record basis is classically correlated). If `ω`
has no entry between two different record states of the memory, `ω` is the classical–quantum state
`Σ_m ν(m) ρ_m ⊗ |m⟩⟨m|` of `toCQ`. So entanglement with the memory is possible only while the memory
holds coherence between its record states, before it is read. -/
theorem EntangledHistory.eq_cqState_of_dephased (E : EntangledHistory ι M β)
    (h : ∀ i j m m', m ≠ m' → E.ω.mat (i, m) (j, m') = 0) :
    cqState E.memLaw E.condState = E.ω := by
  apply DensityMatrix.ext
  ext ⟨i, m⟩ ⟨j, m'⟩
  rw [E.cqState_toCQ_apply]
  by_cases hm : m = m'
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte, h i j m m' hm]

namespace CQHistory

variable (Q : CQHistory M ι β)

/-- The classical–quantum history as a joint history of system and memory. -/
def toEntangled : EntangledHistory ι M β := ⟨cqState Q.ν Q.ρ, Q.U, Q.unitary, Q.blk⟩

omit [Fintype β] [DecidableEq β] in
theorem toEntangled_memLaw : Q.toEntangled.memLaw = Q.ν := by
  ext m
  have h := Q.toEntangled.trace_memBlock m
  change (memBlock (cqState Q.ν Q.ρ).mat m).trace = _ at h
  rw [memBlock_cqState, trace_smul, (Q.ρ m).trace_eq_one, smul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

omit [Fintype β] [DecidableEq β] in
theorem toEntangled_condState {m : M} (hm : Q.ν.prob m ≠ 0) :
    Q.toEntangled.condState m = Q.ρ m := by
  apply DensityMatrix.ext
  have h := Q.toEntangled.smul_condState m
  change _ = memBlock (cqState Q.ν Q.ρ).mat m at h
  rw [memBlock_cqState, Q.toEntangled_memLaw] at h
  have hc : ((Q.ν.prob m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm
  exact smul_right_injective _ hc h

theorem toEntangled_law (k : ℕ) : Q.toEntangled.toCQ.law k = Q.law k := by
  ext ⟨m, b⟩
  change Q.toEntangled.memLaw.prob m * ((Q.toEntangled.toCQ.comp m).seqDist k).prob b =
    Q.ν.prob m * ((Q.comp m).seqDist k).prob b
  rw [Q.toEntangled_memLaw]
  by_cases hm : Q.ν.prob m = 0
  · rw [hm, zero_mul, zero_mul]
  · have : Q.toEntangled.toCQ.comp m = Q.comp m := by
      unfold comp
      rw [show Q.toEntangled.toCQ.ρ m = Q.toEntangled.condState m from rfl,
        Q.toEntangled_condState hm]
      rfl
    rw [this]

theorem toEntangled_memJoint (u : ℕ → M → β → M) (k : ℕ) :
    Q.toEntangled.toCQ.memJoint u k = Q.memJoint u k := by
  unfold memJoint fullJoint
  rw [Q.toEntangled_law]

omit [Fintype β] [DecidableEq β] in
theorem sysMarginal_cqState : sysMarginal (cqState Q.ν Q.ρ) = mixDensity Q.ν Q.ρ := by
  apply DensityMatrix.ext
  change trMem (cqState Q.ν Q.ρ).mat = ∑ m, ((Q.ν.prob m : ℝ) : ℂ) • (Q.ρ m).mat
  rw [trMem_eq_sum_memBlock]
  simp_rw [memBlock_cqState]

/-- **THEOREM**. The system's state of the joint history of a classical–quantum start is the
state of the classical–quantum history. -/
theorem toEntangled_sysMarginal_state (k : ℕ) :
    sysMarginal (Q.toEntangled.joint.state k) = Q.mixed.state k := by
  rw [Q.toEntangled.sysMarginal_state]
  have : Q.toEntangled.sys = Q.mixed := by
    unfold EntangledHistory.sys mixed
    rw [show Q.toEntangled.ω = cqState Q.ν Q.ρ from rfl, Q.sysMarginal_cqState]
    rfl
  rw [this]

end CQHistory

namespace CQCutRecord

variable {bath : ThermalBath} (R : CQCutRecord bath M ι β)

/-- A record of a classical–quantum start, as the record of a joint state. -/
def toEntangled : EntangledCutRecord bath ι M β where
  ent := R.cq.toEntangled
  u := R.u
  slot := R.slot
  proc := R.proc
  initial_eq k := by rw [R.cq.toEntangled_memJoint]; exact R.initial_eq k
  final_eq k := by rw [R.cq.toEntangled_memJoint]; exact R.final_eq k

theorem toEntangled_toHistory : R.toEntangled.toHistory = R.toHistory :=
  corrRecordHistory_eq (funext fun k => R.cq.toEntangled_memJoint R.u k) rfl rfl rfl

theorem toEntangled_sysEntropy (k : ℕ) :
    R.toEntangled.sysEntropy k = vonNeumannEntropy (R.cq.mixed.state k) := by
  unfold EntangledCutRecord.sysEntropy
  rw [show R.toEntangled.ent = R.cq.toEntangled from rfl, R.cq.toEntangled_sysMarginal_state]

/-- **THEOREM** (corollary: the classical–quantum law is the case of a classical–quantum start).
`CQCutRecord.quantum_clausius_stretch`, obtained from `EntangledCutRecord.quantum_clausius_stretch`
applied to `toEntangled`. -/
theorem quantum_clausius_stretch_of_entangled {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (R.cq.mixed.state q) - vonNeumannEntropy (R.cq.mixed.state p)) -
      (shannonEntropy (R.toHistory.record q) - shannonEntropy (R.toHistory.record p))) ≤
      R.toHistory.heat p q := by
  have h := R.toEntangled.quantum_clausius_stretch hpq
  rwa [R.toEntangled_toHistory, R.toEntangled_sysEntropy, R.toEntangled_sysEntropy] at h

/-- **THEOREM** (corollary). `CQCutRecord.quantum_clausius` from the entangled law, at `p = 0`. -/
theorem quantum_clausius_of_entangled (t : ℕ) :
    bath.kT * ((vonNeumannEntropy (R.cq.mixed.state t) - vonNeumannEntropy R.cq.mixed.ρ₀) -
      (shannonEntropy (R.toHistory.record t) - shannonEntropy (R.toHistory.record 0))) ≤
      R.toHistory.heat 0 t := by
  have h := R.quantum_clausius_stretch_of_entangled (Nat.zero_le t)
  rwa [show R.cq.mixed.state 0 = R.cq.mixed.ρ₀ from rfl] at h

end CQCutRecord

namespace QuantumCutRecord

variable {bath : ThermalBath} (Q : QuantumCutRecord bath ι β M)

/-- The product start `ρ₀ ⊗ ν` as a classical–quantum history: `ρ_m = ρ₀` for every `m`. -/
def prodCQ : CQHistory M ι β := ⟨Q.init, fun _ => Q.hist.ρ₀, Q.hist.U, Q.hist.unitary, Q.hist.blk⟩

theorem prodCQ_law (k : ℕ) : Q.prodCQ.law k = Q.init.prod (Q.hist.seqDist k) := by
  ext x; rfl

theorem prodCQ_memJoint (k : ℕ) : Q.prodCQ.memJoint Q.u k = Q.hist.recJoint Q.init Q.u k := by
  rw [QuantumHistory.recJoint_eq_push]
  unfold CQHistory.memJoint CQHistory.fullJoint QuantumHistory.recFullJoint
  rw [Q.prodCQ_law]

theorem prodCQ_mixed : Q.prodCQ.mixed = Q.hist := by
  have h : mixDensity Q.init (fun _ : M => Q.hist.ρ₀) = Q.hist.ρ₀ := by
    apply DensityMatrix.ext
    change ∑ m, ((Q.init.prob m : ℝ) : ℂ) • Q.hist.ρ₀.mat = Q.hist.ρ₀.mat
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, Q.init.sum_eq_one, Complex.ofReal_one, one_smul]
  unfold CQHistory.mixed
  rw [show Q.prodCQ.ν = Q.init from rfl, show Q.prodCQ.ρ = fun _ => Q.hist.ρ₀ from rfl, h]
  rfl

/-- The product start as a record of a classical–quantum state. -/
def toCQRecord : CQCutRecord bath M ι β where
  cq := Q.prodCQ
  u := Q.u
  slot := Q.slot
  proc := Q.proc
  initial_eq k := by rw [Q.prodCQ_memJoint]; exact Q.initial_eq k
  final_eq k := by
    rw [Q.prodCQ_memJoint, QuantumHistory.fstDist_recJoint]; exact Q.final_eq k

theorem toCQRecord_toHistory : Q.toCQRecord.toHistory = Q.toHistory :=
  corrRecordHistory_eq (funext fun k => Q.prodCQ_memJoint k) rfl rfl rfl

/-- **THEOREM** (corollary: the product law is the case of a product start).
`QuantumCutRecord.quantum_clausius_stretch`, obtained from the entangled law through
`toCQRecord.toEntangled`. -/
theorem quantum_clausius_stretch_of_entangled {p q : ℕ} (hpq : p ≤ q) :
    bath.kT * ((vonNeumannEntropy (Q.hist.state q) - vonNeumannEntropy (Q.hist.state p)) -
      (shannonEntropy (Q.toHistory.record q) - shannonEntropy (Q.toHistory.record p))) ≤
      Q.toHistory.heat p q := by
  have h := Q.toCQRecord.quantum_clausius_stretch_of_entangled hpq
  rw [Q.toCQRecord_toHistory] at h
  rwa [show Q.toCQRecord.cq.mixed = Q.hist from Q.prodCQ_mixed] at h

end QuantumCutRecord

end Reduction

/-! ## The conditional count needs its correction: a Bell pair -/

section Bell

/-- The law `½ δ_{(0,0)} + ½ δ_{(1,1)}` on two bits. -/
def bellDist : ProbDist (Bool × Bool) where
  prob x := if x.1 = x.2 then 1 / 2 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp [Fintype.sum_prod_type]

theorem bellDist_prob_of_ne {x : Bool × Bool} (h : x.1 ≠ x.2) : bellDist.prob x = 0 := by
  simp [bellDist, h]

theorem shannonEntropy_bellDist : shannonEntropy bellDist = Real.log 2 := by
  unfold shannonEntropy
  simp only [bellDist, Fintype.sum_prod_type, Fintype.univ_bool,
    Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton, ite_true, Bool.false_eq_true, ite_false, Real.negMulLog_zero]
  rw [Real.negMulLog, one_div, Real.log_inv]
  ring

/-- The maximally entangled state `Φ = |ψ⟩⟨ψ|`, `ψ = (|00⟩ + |11⟩)/√2`, of system and memory. -/
def bellState : DensityMatrix (Bool × Bool) := sqrtState bellDist

theorem bellState_mat (x y : Bool × Bool) :
    bellState.mat x y = ((Real.sqrt (bellDist.prob x) * Real.sqrt (bellDist.prob y) : ℝ) : ℂ) := by
  simp only [bellState, sqrtState, Matrix.vecMulVec_apply, Pi.star_apply, sqrtAmp,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]

theorem bellState_mat_of_ne {x y : Bool × Bool} (h : x.1 ≠ x.2 ∨ y.1 ≠ y.2) :
    bellState.mat x y = 0 := by
  rw [bellState_mat]
  rcases h with h | h <;> simp [bellDist_prob_of_ne h]

/-- The Bell pair with no unitary and the system pinched in `{|0⟩, |1⟩}` at every step. -/
def bellHistory : EntangledHistory Bool Bool Bool where
  ω := bellState
  U _ := 1
  unitary _ := by simp
  blk _ := id

/-- A diagonal state has the Shannon entropy of its diagonal. -/
theorem vonNeumann_of_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι)
    (h : ∀ i j, i ≠ j → ρ.mat i j = 0) :
    vonNeumannEntropy ρ = shannonEntropy (diagDist ρ) := by
  have e : pinchDensity (fun i : ι => i) ρ = ρ := by
    apply DensityMatrix.ext
    rw [pinchDensity_mat, pinch_eq_self_iff]
    exact fun i j hij => h i j hij
  rw [← vonNeumann_pinch_id, e]

theorem bellHistory_state_one :
    bellHistory.joint.state 1 = pinchDensity (fun x : Bool × Bool => x) bellState := by
  apply DensityMatrix.ext
  change pinch (fun x : Bool × Bool => x.1)
    (unitaryConj ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) bellState.mat) = _
  rw [one_kronecker_one]
  unfold unitaryConj
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, pinchDensity_mat]
  ext x y
  rw [pinch_apply, pinch_apply]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases h1 : x.1 = y.1
    · simp only [h1, hxy, ↓reduceIte]
      apply bellState_mat_of_ne
      by_contra hc
      push Not at hc
      exact hxy (Prod.ext h1 (by rw [← hc.1, ← hc.2, h1]))
    · simp [h1, hxy]

theorem bell_jointEntropy_zero : vonNeumannEntropy bellHistory.joint.ρ₀ = 0 :=
  vonNeumann_sqrtState bellDist

theorem bell_jointEntropy_one : vonNeumannEntropy (bellHistory.joint.state 1) = Real.log 2 := by
  rw [bellHistory_state_one, vonNeumann_pinch_id]
  change shannonEntropy (diagDist (sqrtState bellDist)) = _
  rw [diagDist_sqrtState, shannonEntropy_bellDist]

theorem bell_sysMarginal_offdiag (i j : Bool) (h : i ≠ j) : (sysMarginal bellState).mat i j = 0 := by
  change ∑ m, bellState.mat (i, m) (j, m) = 0
  refine Finset.sum_eq_zero fun m _ => bellState_mat_of_ne ?_
  by_contra hc
  push Not at hc
  exact h (hc.1.trans hc.2.symm)

theorem bell_memMarginal_offdiag (m m' : Bool) (h : m ≠ m') :
    (memMarginal bellState).mat m m' = 0 := by
  change ∑ i, bellState.mat (i, m) (i, m') = 0
  refine Finset.sum_eq_zero fun i _ => bellState_mat_of_ne ?_
  by_contra hc
  push Not at hc
  exact h (hc.1.symm.trans hc.2)

theorem bell_memMarginal_diag (m : Bool) : (memMarginal bellState).mat m m = 1 / 2 := by
  change ∑ i, bellState.mat (i, m) (i, m) = 1 / 2
  simp only [bellState_mat, Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_singleton]
  cases m <;> simp [bellDist] <;>
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] <;> norm_num

theorem bell_memEntropy : vonNeumannEntropy (memMarginal bellState) = Real.log 2 := by
  rw [vonNeumann_of_diagonal _ bell_memMarginal_offdiag]
  have : diagDist (memMarginal bellState) = ProbDist.uniform := by
    ext m
    change ((memMarginal bellState).mat m m).re = _
    rw [bell_memMarginal_diag]
    simp [ProbDist.uniform]
  rw [this, shannonEntropy_uniform]
  simp

theorem bell_sysState_one : bellHistory.sys.state 1 = bellHistory.sys.state 0 := by
  apply DensityMatrix.ext
  change pinch id (unitaryConj 1 (sysMarginal bellState).mat) = (sysMarginal bellState).mat
  unfold unitaryConj
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, pinch_eq_self_iff]
  exact fun i j hij => bell_sysMarginal_offdiag i j hij

/-- The record of the Bell pair: the memory keeps its content (it already holds the label), each
step by the second-law process that exports exactly `k_B T (H(initial) − H(final))`. -/
def bellRecord (bath : ThermalBath) : EntangledCutRecord bath Bool Bool Bool where
  ent := bellHistory
  u _ m _ := m
  slot := false
  proc k := tightProcess bath (bellHistory.toCQ.memJoint (fun _ m _ => m) k)
    ((fstDist (bellHistory.toCQ.memJoint (fun _ m _ => m) (k + 1))).prod
      (ProbDist.pointMass false))
  initial_eq _ := rfl
  final_eq _ := rfl

theorem pushDist_prob_eq_zero {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (f : Ω → Ω') (p : ProbDist Ω) (y : Ω') (h : ∀ x, f x = y → p.prob x = 0) :
    (pushDist f p).prob y = 0 := by
  rw [pushDist_prob]
  exact Finset.sum_eq_zero fun x hx => h x (Finset.mem_filter.1 hx).2

theorem bell_law_one_of_ne (m : Bool) (b : Fin 1 → Bool) (h : b 0 ≠ m) :
    (bellHistory.toCQ.law 1).prob (m, b) = 0 := by
  rw [bellHistory.toCQ_law_prob_block]
  have e : bellHistory.sys.seqOp 1 b = blockProj id (b 0) := by
    simp [QuantumHistory.seqOp, bellHistory, EntangledHistory.sys]
  rw [e, blockProj_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc, blockProj_mul_same]
  have : (blockProj id (b 0) * memBlock bellState.mat m).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockProj_apply, id]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = b 0
      · subst hi
        rw [memBlock, memSel_conj_apply, bellState_mat_of_ne (Or.inl h)]
        simp
      · simp [hi]
    · simp [hij]
  change (blockProj id (b 0) * memBlock bellState.mat m).trace.re = 0
  rw [this, Complex.zero_re]

/-- **THEOREM**. In the Bell pair's record the label of the first collapse is a copy of what the
memory reads: `H(b₀ | memory₀) = 0`. -/
theorem bell_condEntropy_zero :
    condEntropy (bellHistory.toCQ.memJoint (fun _ m _ => m) 0) = 0 := by
  set J := bellHistory.toCQ.memJoint (fun _ m _ => m) 0
  have hJ : ∀ m b, b ≠ m → J.prob (m, b) = 0 := by
    intro m b hbm
    refine pushDist_prob_eq_zero _ _ _ fun y hy => ?_
    obtain ⟨⟨m', c⟩, b'⟩ := y
    simp only [cutMemAt, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    refine pushDist_prob_eq_zero _ _ _ fun z hz => ?_
    obtain ⟨m'', d⟩ := z
    simp only [Prod.mk.injEq] at hz
    obtain ⟨⟨rfl, -⟩, rfl⟩ := hz
    exact bell_law_one_of_ne m'' d hbm
  unfold condEntropy
  refine Finset.sum_eq_zero fun x _ => ?_
  obtain ⟨m, b⟩ := x
  by_cases hbm : b = m
  · subst hbm
    have hf : (fstDist J).prob b = J.prob (b, b) := by
      unfold fstDist
      rw [pushDist_fst_prob, Fintype.sum_bool]
      cases b
      · rw [hJ false true (by decide), zero_add]
      · rw [hJ true false (by decide), add_zero]
    rw [hf]
    by_cases h0 : J.prob (b, b) = 0
    · simp [h0]
    · simp [div_self h0]
  · simp [hJ m b hbm]

/-- **THEOREM** (the uncorrected conditional count fails for an entangled start). For the Bell pair
`Φ` of system and memory, pinched once in `{|0⟩, |1⟩}`, with a record that keeps its content:
`heat + k_B T ΔH(memory) = 0 < k_B T ln 2 = k_B T ΔS(S|M)` over the first step. The conditional
entropy starts at `−ln 2` and rises to `0`; the system's own entropy does not change; and the
correlation exported from system and memory, `I(S:M)₀ − I(S:M)₁ = ln 2`, is exactly the correction term of
`EntangledCutRecord.quantum_clausius_conditional`. -/
theorem bell_conditional_uncorrected_fails (bath : ThermalBath) :
    let R := bellRecord bath
    R.toHistory.heat 0 1 +
        bath.kT * (shannonEntropy (R.toHistory.record 1) - shannonEntropy (R.toHistory.record 0)) = 0 ∧
      R.condVN 0 = -Real.log 2 ∧ R.condVN 1 = 0 ∧
      R.toHistory.heat 0 1 +
        bath.kT * (shannonEntropy (R.toHistory.record 1) - shannonEntropy (R.toHistory.record 0)) <
        bath.kT * (R.condVN 1 - R.condVN 0) ∧
      R.sysEntropy 1 = R.sysEntropy 0 ∧
      R.mutualVN 0 - R.mutualVN 1 = Real.log 2 := by
  intro R
  have hmem : ∀ k, R.memEntropy k = Real.log 2 := fun k => by
    rw [R.memEntropy_eq k]; exact bell_memEntropy
  have hj0 : R.jointEntropy 0 = 0 := bell_jointEntropy_zero
  have hj1 : R.jointEntropy 1 = Real.log 2 := bell_jointEntropy_one
  have hs : R.sysEntropy 1 = R.sysEntropy 0 := by
    unfold EntangledCutRecord.sysEntropy
    rw [R.ent.sysMarginal_state, R.ent.sysMarginal_state]
    change vonNeumannEntropy (bellHistory.sys.state 1) = vonNeumannEntropy (bellHistory.sys.state 0)
    rw [bell_sysState_one]
  have hheat : R.toHistory.heat 0 1 +
      bath.kT * (shannonEntropy (R.toHistory.record 1) - shannonEntropy (R.toHistory.record 0)) = 0 := by
    simp only [CorrRecordHistory.heat, Nat.Ico_zero_eq_range, Finset.range_one, Finset.sum_singleton]
    change bath.kT * (shannonEntropy (bellHistory.toCQ.memJoint (fun _ m _ => m) 0) -
      shannonEntropy ((fstDist (bellHistory.toCQ.memJoint (fun _ m _ => m) 1)).prod
        (ProbDist.pointMass false))) +
      bath.kT * (shannonEntropy (fstDist (bellHistory.toCQ.memJoint (fun _ m _ => m) 1)) -
        shannonEntropy (fstDist (bellHistory.toCQ.memJoint (fun _ m _ => m) 0))) = 0
    rw [shannonEntropy_prod_pointMass, shannonEntropy_eq_add_condEntropy, bell_condEntropy_zero]
    ring
  have hc0 : R.condVN 0 = -Real.log 2 := by unfold EntangledCutRecord.condVN; rw [hj0, hmem]; ring
  have hc1 : R.condVN 1 = 0 := by unfold EntangledCutRecord.condVN; rw [hj1, hmem]; ring
  have hlog := Real.log_pos one_lt_two
  have hk := bath.kT_pos
  refine ⟨hheat, hc0, hc1, ?_, hs, ?_⟩
  · rw [hheat, hc0, hc1]; nlinarith
  · unfold EntangledCutRecord.mutualVN; rw [hs, hj0, hj1, hmem, hmem]; ring

end Bell

end

end Unification.RegistrationCore

/-! ## The horizon's quantum step with an entangled memory -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson MeasurementAsErasure

noncomputable section

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*} {L : LostRegistrars H ι} {C : CrossSection H}

/-- **NAMED HYPOTHESIS: the horizon record is the memory of a cut whose memory may start entangled
with the system.** For every null generator `k`, the record of the pencil of `k` is the memory of an
`EntangledCutRecord` on `ℂ^{V k} ⊗ ℂ^R`, `R` the pencil's record states: the pencil's system and
its record may start in any joint state. -/
structure EntangledHorizonStretch (Hc : HorizonCut L C) where
  /-- The system's basis on the pencil of `k`. -/
  V : (Fin d → ℝ) → Type
  [instF : ∀ k, Fintype (V k)]
  [instD : ∀ k, DecidableEq (V k)]
  /-- The record of the pencil of `k`, its memory possibly entangled with the system. -/
  ent : (k : Fin d → ℝ) →
    EntangledCutRecord (Hc.pencil k).bath (V k) (Hc.pencil k).R (Hc.pencil k).β
  realises : ∀ k, IsNull k → (Hc.pencil k).hist.toCorrRecordHistory = (ent k).toHistory

attribute [instance] EntangledHorizonStretch.instF EntangledHorizonStretch.instD

namespace EntangledHorizonStretch

variable {Hc : HorizonCut L C} (Es : EntangledHorizonStretch Hc)

/-- The entropy produced in the system's state over the pencil of `k`. -/
def entropyProduced (k : Fin d → ℝ) : ℝ :=
  (Es.ent k).sysEntropy (Hc.pencil k).q - (Es.ent k).sysEntropy (Hc.pencil k).p

/-- The change of the conditional entropy `S(S | M)` over the pencil of `k`. -/
def condProduced (k : Fin d → ℝ) : ℝ :=
  (Es.ent k).condVN (Hc.pencil k).q - (Es.ent k).condVN (Hc.pencil k).p

/-- The system–memory correlation the pencil's collapses export from system and memory,
`I(S:M)_p − I(S:M)_q`. -/
def exportedCorrelation (k : Fin d → ℝ) : ℝ :=
  (Es.ent k).mutualVN (Hc.pencil k).p - (Es.ent k).mutualVN (Hc.pencil k).q

/-- **THEOREM** (the horizon's quantum step, entangled memory). On every null generator,
`S(tr_M ω_q) − S(tr_M ω_p) ≤ ln 2 · L.bits k`. -/
theorem entropy_le_bits {k : Fin d → ℝ} (hk : IsNull k) :
    Es.entropyProduced k ≤ Real.log 2 * L.bits k := by
  have h := (Es.ent k).sysEntropy_stretch_le (Hc.pencil k).hpq
  have e : (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q =
      (Es.ent k).toHistory.condInfo (Hc.pencil k).p (Hc.pencil k).q :=
    congrArg (fun G => CorrRecordHistory.condInfo G (Hc.pencil k).p (Hc.pencil k).q)
      (Es.realises k hk)
  rw [← e, Hc.labels_are_lost k hk] at h
  exact h

/-- **THEOREM** (the conditional form on the horizon). On every null generator,
`ΔS(S|M) − (I_p − I_q) ≤ ln 2 · L.bits k`; the correction cannot be dropped
(`bell_conditional_uncorrected_fails`). -/
theorem condProduced_le_bits {k : Fin d → ℝ} (hk : IsNull k) :
    Es.condProduced k - Es.exportedCorrelation k ≤ Real.log 2 * L.bits k := by
  have h := Es.entropy_le_bits hk
  have e1 := (Es.ent k).condVN_add_mutualVN (Hc.pencil k).p
  have e2 := (Es.ent k).condVN_add_mutualVN (Hc.pencil k).q
  unfold condProduced exportedCorrelation
  unfold entropyProduced at h
  linarith

/-- **THEOREM** (the horizon's heat, entangled memory). Saturated at the start of the pencil of a
null `k`, the record exports at least `k_B T (ΔS_vN − ln 2 σ δA)`. -/
theorem heat_ge {k : Fin d → ℝ} (hk : IsNull k) (hs : Hc.SaturatedStart k) :
    (Hc.pencil k).bath.kT * (Es.entropyProduced k - Real.log 2 * (C.σ * H.deltaA k)) ≤
      Hc.heat k := by
  have h1 := Hc.heat_ge hk hs
  have h2 := Es.entropy_le_bits hk
  have := (Hc.pencil k).bath.kT_pos
  nlinarith

/-- **THEOREM** (the balance bounds the entropy by the area, entangled memory). -/
theorem entropy_le_area (hB : RegistrationBalance L C) {k : Fin d → ℝ} (hk : IsNull k) :
    Es.entropyProduced k ≤ Real.log 2 * (C.σ * H.deltaA k) := by
  have h := Es.entropy_le_bits hk
  rwa [hB k hk, C.gained_eq hk] at h

end EntangledHorizonStretch

/-- The product-start horizon record (`QuantumHorizonStretch`) as an entangled one. -/
def QuantumHorizonStretch.toEntangled {Hc : HorizonCut L C} (Qs : QuantumHorizonStretch Hc) :
    EntangledHorizonStretch Hc where
  V := Qs.V
  ent k := (Qs.quantum k).toCQRecord.toEntangled
  realises k hk := by
    rw [CQCutRecord.toEntangled_toHistory, QuantumCutRecord.toCQRecord_toHistory]
    exact Qs.realises k hk

/-- **THEOREM**. The embedding keeps the entropy produced, so `EntangledHorizonStretch.entropy_le_bits`
contains `QuantumHorizonStretch.entropy_le_bits`. -/
theorem QuantumHorizonStretch.toEntangled_entropyProduced {Hc : HorizonCut L C}
    (Qs : QuantumHorizonStretch Hc) (k : Fin d → ℝ) :
    Qs.toEntangled.entropyProduced k = Qs.entropyProduced k := by
  unfold EntangledHorizonStretch.entropyProduced QuantumHorizonStretch.entropyProduced
  change (Qs.quantum k).toCQRecord.toEntangled.sysEntropy _ -
    (Qs.quantum k).toCQRecord.toEntangled.sysEntropy _ = _
  rw [CQCutRecord.toEntangled_sysEntropy, CQCutRecord.toEntangled_sysEntropy]
  rw [show (Qs.quantum k).toCQRecord.cq.mixed = (Qs.quantum k).hist from
    (Qs.quantum k).prodCQ_mixed]

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.memSel_conj_apply
#print axioms Unification.RegistrationCore.sysSel_conj_apply
#print axioms Unification.RegistrationCore.memSel_isometry
#print axioms Unification.RegistrationCore.trMem_eq_sum_memBlock
#print axioms Unification.RegistrationCore.trSys_eq_sum
#print axioms Unification.RegistrationCore.trace_trMem
#print axioms Unification.RegistrationCore.trace_trSys
#print axioms Unification.RegistrationCore.trMem_kron_conj
#print axioms Unification.RegistrationCore.trSys_kron_conj
#print axioms Unification.RegistrationCore.trMem_sum
#print axioms Unification.RegistrationCore.trSys_sum
#print axioms Unification.RegistrationCore.trSys_add
#print axioms Unification.RegistrationCore.trSys_one_kron_mul
#print axioms Unification.RegistrationCore.blockProj_fst
#print axioms Unification.RegistrationCore.kron_one_sum
#print axioms Unification.RegistrationCore.kron_single_eq
#print axioms Unification.RegistrationCore.trace_memBlock_conj
#print axioms Unification.RegistrationCore.EntangledHistory.kron_unitary
#print axioms Unification.RegistrationCore.EntangledHistory.pinch_fst
#print axioms Unification.RegistrationCore.EntangledHistory.trMem_step
#print axioms Unification.RegistrationCore.EntangledHistory.trSys_step
#print axioms Unification.RegistrationCore.EntangledHistory.sysMarginal_state
#print axioms Unification.RegistrationCore.EntangledHistory.memMarginal_state
#print axioms Unification.RegistrationCore.EntangledHistory.trace_memBlock
#print axioms Unification.RegistrationCore.EntangledHistory.memBlock_posSemidef
#print axioms Unification.RegistrationCore.EntangledHistory.smul_condState
#print axioms Unification.RegistrationCore.EntangledHistory.mixDensity_condState
#print axioms Unification.RegistrationCore.EntangledHistory.toCQ_mixed
#print axioms Unification.RegistrationCore.EntangledHistory.sysMarginal_state_eq_cq
#print axioms Unification.RegistrationCore.EntangledHistory.toCQ_law_prob_block
#print axioms Unification.RegistrationCore.EntangledHistory.toCQ_law_prob
#print axioms Unification.RegistrationCore.CQCutRecord.step_entropy_le_memJoint
#print axioms Unification.RegistrationCore.CQCutRecord.entropy_stretch_le_condInfo
#print axioms Unification.RegistrationCore.CQCutRecord.quantum_clausius_stretch
#print axioms Unification.RegistrationCore.EntangledCutRecord.quantum_clausius_stretch
#print axioms Unification.RegistrationCore.EntangledCutRecord.sysEntropy_stretch_le
#print axioms Unification.RegistrationCore.EntangledCutRecord.condVN_add_mutualVN
#print axioms Unification.RegistrationCore.EntangledCutRecord.memEntropy_eq
#print axioms Unification.RegistrationCore.EntangledCutRecord.condVN_stretch_le
#print axioms Unification.RegistrationCore.EntangledCutRecord.quantum_clausius_conditional
#print axioms Unification.RegistrationCore.corrRecordHistory_eq
#print axioms Unification.RegistrationCore.memBlock_cqState
#print axioms Unification.RegistrationCore.cqState_apply
#print axioms Unification.RegistrationCore.EntangledHistory.cqState_toCQ_apply
#print axioms Unification.RegistrationCore.EntangledHistory.eq_cqState_of_dephased
#print axioms Unification.RegistrationCore.CQHistory.toEntangled_memLaw
#print axioms Unification.RegistrationCore.CQHistory.toEntangled_condState
#print axioms Unification.RegistrationCore.CQHistory.toEntangled_law
#print axioms Unification.RegistrationCore.CQHistory.toEntangled_memJoint
#print axioms Unification.RegistrationCore.CQHistory.sysMarginal_cqState
#print axioms Unification.RegistrationCore.CQHistory.toEntangled_sysMarginal_state
#print axioms Unification.RegistrationCore.CQCutRecord.toEntangled_toHistory
#print axioms Unification.RegistrationCore.CQCutRecord.toEntangled_sysEntropy
#print axioms Unification.RegistrationCore.CQCutRecord.quantum_clausius_stretch_of_entangled
#print axioms Unification.RegistrationCore.CQCutRecord.quantum_clausius_of_entangled
#print axioms Unification.RegistrationCore.QuantumCutRecord.prodCQ_law
#print axioms Unification.RegistrationCore.QuantumCutRecord.prodCQ_memJoint
#print axioms Unification.RegistrationCore.QuantumCutRecord.prodCQ_mixed
#print axioms Unification.RegistrationCore.QuantumCutRecord.toCQRecord_toHistory
#print axioms Unification.RegistrationCore.QuantumCutRecord.quantum_clausius_stretch_of_entangled
#print axioms Unification.RegistrationCore.bellDist_prob_of_ne
#print axioms Unification.RegistrationCore.shannonEntropy_bellDist
#print axioms Unification.RegistrationCore.bellState_mat
#print axioms Unification.RegistrationCore.bellState_mat_of_ne
#print axioms Unification.RegistrationCore.vonNeumann_of_diagonal
#print axioms Unification.RegistrationCore.bellHistory_state_one
#print axioms Unification.RegistrationCore.bell_jointEntropy_zero
#print axioms Unification.RegistrationCore.bell_jointEntropy_one
#print axioms Unification.RegistrationCore.bell_sysMarginal_offdiag
#print axioms Unification.RegistrationCore.bell_memMarginal_offdiag
#print axioms Unification.RegistrationCore.bell_memMarginal_diag
#print axioms Unification.RegistrationCore.bell_memEntropy
#print axioms Unification.RegistrationCore.bell_sysState_one
#print axioms Unification.RegistrationCore.pushDist_prob_eq_zero
#print axioms Unification.RegistrationCore.bell_law_one_of_ne
#print axioms Unification.RegistrationCore.bell_condEntropy_zero
#print axioms Unification.RegistrationCore.bell_conditional_uncorrected_fails
#print axioms Unification.RegistrationCore.HorizonPencil.EntangledHorizonStretch.entropy_le_bits
#print axioms Unification.RegistrationCore.HorizonPencil.EntangledHorizonStretch.condProduced_le_bits
#print axioms Unification.RegistrationCore.HorizonPencil.EntangledHorizonStretch.heat_ge
#print axioms Unification.RegistrationCore.HorizonPencil.EntangledHorizonStretch.entropy_le_area
#print axioms Unification.RegistrationCore.HorizonPencil.QuantumHorizonStretch.toEntangled_entropyProduced
