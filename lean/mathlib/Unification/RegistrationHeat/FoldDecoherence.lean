import Unification.EntanglementSharedStructure
import Unification.RegistrationHeat.HorizonCollapse
import Unification.RegistrationHeat.QuantumClausius
import Unification.RegistrationHeat.EntropyFirstLaw

/-!
# The folds as decoherence: when a pure system enters the record

Premise 23 of `docs/ONTOLOGY.md`: the first and second folds are also how a pure quantum system
decoheres and enters the record. The folds' fourth statement: the first fold is not durable until
the second; a distinction made reversibly can be unmade, and holds only once there are independent
parts to hold it. This module proves what that means for a finite quantum system, where it is
reversible, where it is not, and when the bit is paid. Rung: finitely many parts, each with
finitely many values `α`, density matrices on `ℂ^(J → α)`; the inflow of section P for the part
that is lost.

**The objects.** Parts `J` (the system is one of them). The branching state
`branch c = Σ_a c_a |a…a⟩` (`branch`). A holder of the parts `p : J → Prop` holds the partial
trace over the others, `heldMat p c = M Mᴴ`, `M = coeff p c` the same pure state reshaped across
the cut (`coeff_eq_branch`, `coeff_isPure`); `heldState` is it as a density matrix.

**§1. What a holder holds.** (THEOREMS, for every amplitude vector `c`.)
* `heldMat_eq_diagonal`: if some part is not held, the held state is `Σ_a |c_a|² |a…a⟩⟨a…a|`, a
  classical mixture: every entry between different configurations vanishes.
* `heldMat_weight`: its weights are `|c_a|²`. No weight rule is assumed: this is the partial trace.
* `heldMat_phase_blind`: it depends on `c` only through `|c_a|`.
* `entropy_heldState`: its entropy is `H(|c|²)` if some part is held and some is not, `0`
  otherwise (the whole is pure).
* `mutualInfo_plateau` (formalisation of a KNOWN RESULT: the redundancy plateau of quantum
  Darwinism for the branching state; Zurek, Nature Physics 5, 181 (2009); Blume-Kohout and Zurek
  2006): two holders of disjoint nonempty sets of parts share `I = H(|c|²)` if some part is held
  by neither, `2 H(|c|²)` if between them they hold every part.
* `no_restore`, `canUndo_iff`: a holder can undo the branching (some map whatsoever sends what it
  holds to `|c⟩⟨c|` for every `c`) exactly when it holds every part. With one part missing, `c` and
  the same `c` with one amplitude's sign flipped give the same held state.

**§2. The copy.** `copy s`: every part adds the system's value (a controlled shift; CNOT for
`ZMod 2`), a permutation of the configurations (`copy_inner`: unitary). `copy_ready`: it takes the
system in `c` with every part at `0` (`ready`, a product: `ready_product`) to the branching state.
`uncopy_branch`: its inverse, acting on all parts jointly, takes the branching state back, for
every `c`. That is recoherence, with the witness.

**§3. The first fold registers nothing.** `firstFold_count_zero`, `firstFold_heat_zero`: the
record of what a cut holding the system and every part holds has count zero and pays nothing at
the copy (`ExchangeSpace.desc_count_zero_of_recoverable`). `finite_recoheres`: in a whole with
finitely many configurations nothing is lost for ever (`HorizonCollapse.finite_whole_returns`).

**§4. The second fold: a part lost for ever.** `inflow_leaves`: in section P's inflow, the
content of the crossing layer reaches no layer of any finite set `F` after some step.
`lost_cannot_undo`: so a party that reads finitely many layers, and holds every other part, can
never again undo the branching (`heldAt`). `lost_registers`: every finite record that reads the
crossing layer and keeps its latest observation has an unending count
(`HorizonCollapse.horizon_unending`).

**§5. The bit is paid at the loss.** `heldMat_eq_pinch`: the held state after a part is lost is
the pinching, onto the value of one held part, of the held parts' own pure branching state
(`pureOn`, entropy `0`: `entropy_pureOn`). So the loss is the step of `QuantumHistory.repeated`,
and `lossHistory_entropy`: it produces `H(|c|²)`. `loss_heat`: a record of the held parts that
registers that step (`QuantumCutRecord`, the NAMED HYPOTHESIS of the quantum heat law, with a full
memory) exports at least `k_B T H(|c|²)` over it: `k_B T ln 2` per bit; exactly one bit for two
equal weights. `loss_entropy_eq_modEnergy`: that entropy is the modular energy `⟨K⟩` of the
pre-loss state under the post-loss record's own generator `K = −ln ρ`, and the post-loss state's
own `⟨K⟩`; exact, since a pinching has no first-law shortfall (`EntropyFirstLaw.pinch_modEnergy_eq`).

**§6. The two folds.**
* `first_fold`: the system and one part. The system alone is decohered (diagonal, entropy
  `H(|c|²)`); the whole is pure; `I = 2 H(|c|²)`; a holder of both can undo it, neither alone can.
* `second_fold`: the system, a kept part `r`, a lost part `k`. `I(s : r) = H(|c|²)`; no holder that
  lacks `k` can undo; after `k` enters the inflow no finite party ever can.
* `record_holds_iff`: a holder of the system that lacks a part carries, in its other parts,
  `H(|c|²)` about the system if it holds some other part and `0` if not. Durable (a part lost) and
  in the record (a part kept besides the system) needs two parts besides the system.

**INPUTS.** Section P's inflow as the model of a part lost for ever; the quantum heat law's
`QuantumCutRecord` for the heat. The copy is one choice of reversible step that makes the
branching state; `heldMat` and the theorems of §1 hold for the branching state however it is made.

**NOT SHOWN.** Partial branching (a part that holds an imperfect copy, `I < H`); environments that
start mixed (hazy environments: Zwolak, Quan and Zurek, PRL 103, 110402 (2009)); the
spectrum-broadcast structure for general interactions (Brandão, Piani and Horodecki, Nature
Communications 6, 7908 (2015)) beyond the branching state; that a particular physical environment
(photons scattered off the system, the prime modes) realises the parts and the inflow.
-/

namespace Unification.RegistrationCore.FoldDecoherence

open MeasurementAsErasure Matrix Finset
open Unification.EntanglementSharedStructure
open TimeFromReversibleWhole ExchangeSpace HorizonCollapse EntropyFirstLaw

noncomputable section

/-! ## 0. Sums over the constant configurations -/

section Const

variable {H α : Type*} [Fintype H] [DecidableEq H] [Fintype α] [DecidableEq α]

/-- The configuration in which every part reads `a`. -/
abbrev cst (H : Type*) (a : α) : H → α := fun _ => a

omit [Fintype H] [DecidableEq H] [Fintype α] [DecidableEq α] in
theorem cst_inj [Nonempty H] {a b : α} : cst H a = cst H b ↔ a = b :=
  ⟨fun h => congrFun h (Classical.arbitrary H), fun h => h ▸ rfl⟩

omit [DecidableEq H] in
/-- At most one term of `Σ_a [e = a…a] v a` survives when there is a part, so any map fixing `0`
passes through the sum. -/
theorem map_sum_cst {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Nonempty H]
    (φ : M → N) (h0 : φ 0 = 0) (e : H → α) (v : α → M) :
    φ (∑ a, if e = cst H a then v a else 0) = ∑ a, if e = cst H a then φ (v a) else 0 := by
  classical
  by_cases h : ∃ a, e = cst H a
  · obtain ⟨a₀, rfl⟩ := h
    rw [Finset.sum_eq_single a₀, Finset.sum_eq_single a₀]
    · simp
    · intro b _ hb; simp [cst_inj, Ne.symm hb]
    · simp
    · intro b _ hb; simp [cst_inj, Ne.symm hb]
    · simp
  · push Not at h
    simp [h, h0]

/-- `Σ_g (Σ_a [g = a…a] X a) · Z g = Σ_a X a · Z (a…a)`. -/
theorem sum_cst_mul {R : Type*} [CommSemiring R] (X : α → R)
    (Z : (H → α) → R) :
    ∑ g : H → α, (∑ a, if g = cst H a then X a else 0) * Z g = ∑ a, X a * Z (cst H a) := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

omit [DecidableEq H] in
/-- `Σ_b [a…a = b…b] Y b = Y a` when there is a part. -/
theorem sum_cst_eq [Nonempty H] {R : Type*} [AddCommMonoid R] (a : α) (Y : α → R) :
    ∑ b, (if cst H a = cst H b then Y b else 0) = Y a := by
  simp_rw [cst_inj]
  simp

end Const

/-! ## 1. The branching state and what a holder of some of its parts holds -/

section Branching

variable {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]

/-- The branching state of parts `J` (the system is one of them): amplitude `c a` on the
configuration where every part reads `a`, zero elsewhere. -/
def branch (c : α → ℂ) (x : J → α) : ℂ := ∑ a, if x = cst J a then c a else 0

variable (p : J → Prop) [DecidablePred p]

/-- A configuration of the whole from a configuration of the held parts and one of the rest. -/
def glue (e : {j // p j} → α) (g : {j // ¬ p j} → α) : J → α :=
  (Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm (e, g)

omit [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] in
theorem glue_eq_cst_iff (e : {j // p j} → α) (g : {j // ¬ p j} → α) (a : α) :
    glue p e g = cst J a ↔ e = cst _ a ∧ g = cst _ a := by
  constructor
  · intro h
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · have := congrFun h j.1
      simpa [glue, Equiv.piEquivPiSubtypeProd, j.2] using this
    · have := congrFun h j.1
      simpa [glue, Equiv.piEquivPiSubtypeProd, j.2] using this
  · rintro ⟨rfl, rfl⟩
    funext j
    by_cases hj : p j <;> simp [glue, Equiv.piEquivPiSubtypeProd, hj]

/-- The branching state as a matrix from the held parts' configurations to the rest's: the pure
state of the whole cut between the parts `p` holds and the parts it does not. -/
def coeff (c : α → ℂ) : Matrix ({j // p j} → α) ({j // ¬ p j} → α) ℂ :=
  fun e g => ∑ a, if e = cst _ a ∧ g = cst _ a then c a else 0

omit [DecidableEq J] in
/-- **THEOREM**. The matrix is the one state `branch c` of the whole, reshaped along the cut. -/
theorem coeff_eq_branch (c : α → ℂ) (e : {j // p j} → α) (g : {j // ¬ p j} → α) :
    coeff p c e g = branch c (glue p e g) := by
  simp only [coeff, branch, glue_eq_cst_iff]

/-- What a holder of the parts `p` holds: the partial trace of the whole's pure state over the
other parts, `Tr_rest |ψ⟩⟨ψ| = M Mᴴ` (`EntanglementSharedStructure.reducedLeft`). -/
def heldMat (c : α → ℂ) : Matrix ({j // p j} → α) ({j // p j} → α) ℂ :=
  coeff p c * (coeff p c)ᴴ

/-- The weights `|c a|²`. -/
def weight (c : α → ℂ) (a : α) : ℝ := ‖c a‖ ^ 2

/-- The Shannon entropy (nats) of the weights `|c a|²`. -/
def branchEntropy (c : α → ℂ) : ℝ := ∑ a, Real.negMulLog (weight c a)

/-- A normalised amplitude vector. -/
def Normed (c : α → ℂ) : Prop := ∑ a, weight c a = 1

omit [DecidablePred p] in
theorem sum_norm_branch [Nonempty J] (c : α → ℂ) :
    ∑ x : J → α, ‖branch c x‖ ^ 2 = ∑ a, weight c a := by
  have h : ∀ x : J → α, ‖branch c x‖ ^ 2 = ∑ a, if x = cst J a then ‖c a‖ ^ 2 else 0 := fun x =>
    map_sum_cst (fun z : ℂ => ‖z‖ ^ 2) (by simp) x c
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [weight]

/-- **THEOREM**. The whole's state is pure and normalised, whichever cut it is read across. -/
theorem coeff_isPure [Nonempty J] {c : α → ℂ} (hc : Normed c) : IsPureState (coeff p c) := by
  rw [isPureState_iff_sum_norm_sq]
  simp_rw [coeff_eq_branch]
  rw [← Fintype.sum_prod_type' (f := fun e g => ‖branch c (glue p e g)‖ ^ 2)]
  have := Equiv.sum_comp (Equiv.piEquivPiSubtypeProd p (fun _ => α)).symm
    (fun x => ‖branch c x‖ ^ 2)
  simp only [glue]
  rw [this, sum_norm_branch]
  exact hc

/-- The held parts' state as a density matrix. -/
def heldState [Nonempty J] (c : α → ℂ) (hc : Normed c) : DensityMatrix ({j // p j} → α) :=
  reducedLeft (coeff p c) (coeff_isPure p hc)

theorem heldState_mat [Nonempty J] (c : α → ℂ) (hc : Normed c) :
    (heldState p c hc).mat = heldMat p c := rfl

/-- **THEOREM** (what is held when some part is not). If some part is not held, the held parts'
state has entry `Σ_a [e = a…a ∧ f = a…a] |c a|²` at `(e, f)`. -/
theorem heldMat_apply (hl : ∃ j, ¬ p j) (c : α → ℂ) (e f : {j // p j} → α) :
    heldMat p c e f = ∑ a, if e = cst _ a ∧ f = cst _ a then ((weight c a : ℝ) : ℂ) else 0 := by
  obtain ⟨j₀, hj₀⟩ := hl
  have : Nonempty {j // ¬ p j} := ⟨⟨j₀, hj₀⟩⟩
  have hco : ∀ e g, coeff p c e g =
      ∑ a, if g = cst _ a then (if e = cst _ a then c a else 0) else 0 := fun e g => by
    simp only [coeff]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases h1 : e = cst _ a <;> by_cases h2 : g = cst _ a <;> simp [h1, h2]
  have hcf : ∀ f (a : α), coeff p c f (cst _ a) = if f = cst _ a then c a else 0 := fun f a => by
    rw [hco]; exact sum_cst_eq a (fun b => if f = cst _ b then c b else 0)
  simp only [heldMat, Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [hco e]
  rw [sum_cst_mul (fun a => if e = cst _ a then c a else 0) (fun g => star (coeff p c f g))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hcf]
  by_cases he : e = cst _ a <;> by_cases hf : f = cst _ a <;> simp [he, hf, weight,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The diagonal of the held state: `d e = Σ_a [e = a…a] |c a|²`. -/
def heldDiag (c : α → ℂ) (e : {j // p j} → α) : ℝ := ∑ a, if e = cst _ a then weight c a else 0

/-- **THEOREM** (decohered: a classical mixture). If some part is not held, the held state is
diagonal: `Σ_a |c a|² |a…a⟩⟨a…a|`. Every entry between two different configurations vanishes. -/
theorem heldMat_eq_diagonal (hl : ∃ j, ¬ p j) (c : α → ℂ) :
    heldMat p c = diagonal fun e => ((heldDiag p c e : ℝ) : ℂ) := by
  ext e f
  rw [heldMat_apply p hl, diagonal_apply]
  by_cases hef : e = f
  · subst hef
    simp only [↓reduceIte]
    rw [heldDiag, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp_all
  · simp only [hef, ↓reduceIte]
    exact Finset.sum_eq_zero fun a _ => by
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hef
      · rfl

/-- **THEOREM** (the weights are a partial trace). If some part is not held and some part is, the
held state's weight on `a…a` is `|c a|²`. No weight rule is assumed: this is the partial trace. -/
theorem heldMat_weight (hl : ∃ j, ¬ p j) (hh : ∃ j, p j) (c : α → ℂ) (a : α) :
    heldMat p c (cst _ a) (cst _ a) = ((weight c a : ℝ) : ℂ) := by
  obtain ⟨j₁, hj₁⟩ := hh
  have : Nonempty {j // p j} := ⟨⟨j₁, hj₁⟩⟩
  rw [heldMat_eq_diagonal p hl, diagonal_apply_eq, heldDiag, sum_cst_eq a (weight c)]

/-- **THEOREM** (blind to the phases). If some part is not held, the held state depends on the
amplitudes only through their moduli: two superpositions with the same weights give the same
held state, whatever their relative phases. -/
theorem heldMat_phase_blind (hl : ∃ j, ¬ p j) {c c' : α → ℂ} (h : ∀ a, ‖c a‖ = ‖c' a‖) :
    heldMat p c = heldMat p c' := by
  rw [heldMat_eq_diagonal p hl, heldMat_eq_diagonal p hl]
  simp [heldDiag, weight, h]

/-- **THEOREM** (the entropy of what is held). For a normalised superposition, the held state has
entropy `H(|c|²)` (nats) when some part is held and some is not, and `0` otherwise (all parts
held: the whole, pure; no part held: nothing). -/
theorem entropy_heldState [Nonempty J] {c : α → ℂ} (hc : Normed c) :
    vonNeumannEntropy (heldState p c hc) =
      if (∃ j, p j) ∧ (∃ j, ¬ p j) then branchEntropy c else 0 := by
  split_ifs with h
  · obtain ⟨⟨j₁, hj₁⟩, hl⟩ := h
    have : Nonempty {j // p j} := ⟨⟨j₁, hj₁⟩⟩
    have hd : (heldState p c hc).mat = diagonal fun e => ((heldDiag p c e : ℝ) : ℂ) := by
      rw [heldState_mat]; exact heldMat_eq_diagonal p hl c
    rw [vonNeumannEntropy_diagonal _ (heldDiag p c) hd]
    have hφ : ∀ e, Real.negMulLog (heldDiag p c e) =
        ∑ a, if e = cst _ a then Real.negMulLog (weight c a) else 0 := fun e =>
      map_sum_cst Real.negMulLog Real.negMulLog_zero e (weight c)
    simp_rw [hφ]
    rw [Finset.sum_comm]
    simp [branchEntropy]
  · rw [heldState, vonNeumannEntropy_reducedLeft_eq_zero_iff]
    refine le_antisymm ((sharedDim_le_min _).trans ?_) (one_le_sharedDim (coeff_isPure p hc))
    rw [not_and_or] at h
    rcases h with h | h
    · push Not at h
      refine min_le_of_left_le (Fintype.card_le_one_iff.mpr fun x y => funext fun j => ?_)
      exact absurd j.2 (h j.1)
    · push Not at h
      refine min_le_of_right_le (Fintype.card_le_one_iff.mpr fun x y => funext fun j => ?_)
      exact absurd (h j.1) j.2

/-- The mutual information `S(p) + S(q) − S(p ∪ q)` between what two holders hold. -/
def mutualInfo [Nonempty J] (c : α → ℂ) (hc : Normed c) (q : J → Prop) [DecidablePred q] : ℝ :=
  vonNeumannEntropy (heldState p c hc) + vonNeumannEntropy (heldState q c hc) -
    vonNeumannEntropy (heldState (fun j => p j ∨ q j) c hc)

/-- **THEOREM** (the redundancy plateau; Zurek's quantum Darwinism for the branching state). Let
two holders hold disjoint, nonempty sets of parts. If some part is held by neither, their mutual
information is `H(|c|²)`: each holds the full classical information about `a` and nothing more.
If between them they hold every part, it is `2 H(|c|²)`, the pure-state value: only all the parts
together hold the quantum information. -/
theorem mutualInfo_plateau [Nonempty J] {c : α → ℂ} (hc : Normed c) (q : J → Prop)
    [DecidablePred q] (hp : ∃ j, p j) (hq : ∃ j, q j) (hpq : ∀ j, ¬ (p j ∧ q j)) :
    mutualInfo p c hc q =
      if ∃ j, ¬ (p j ∨ q j) then branchEntropy c else 2 * branchEntropy c := by
  obtain ⟨jp, hjp⟩ := hp
  obtain ⟨jq, hjq⟩ := hq
  have hp' : (∃ j, p j) ∧ ∃ j, ¬ p j := ⟨⟨jp, hjp⟩, jq, fun h => hpq jq ⟨h, hjq⟩⟩
  have hq' : (∃ j, q j) ∧ ∃ j, ¬ q j := ⟨⟨jq, hjq⟩, jp, fun h => hpq jp ⟨hjp, h⟩⟩
  have hu : ∃ j, p j ∨ q j := ⟨jp, Or.inl hjp⟩
  rw [mutualInfo, entropy_heldState p hc, entropy_heldState q hc, entropy_heldState _ hc]
  simp only [hp', hq', hu, true_and, ↓reduceIte]
  split_ifs <;> ring

/-- The pure state `|c⟩⟨c|` of the system alone. -/
def pureMat (c : α → ℂ) : Matrix α α ℂ := fun a b => c a * star (c b)

/-- A holder of the parts `p` **can undo** the branching: some map whatsoever (not required to be
physical) takes what it holds to the system's original pure state `|c⟩⟨c|`, for every
superposition `c`. -/
def CanUndo : Prop :=
  ∃ f : Matrix ({j // p j} → α) ({j // p j} → α) ℂ → Matrix α α ℂ, ∀ c : α → ℂ, f (heldMat p c) = pureMat c

/-- **THEOREM** (no holder of fewer than all the parts can restore the coherence). If some part is
not held, then for every superposition with two nonzero amplitudes `c a₀`, `c a₁`, and its copy
with the sign of `c a₁` flipped, no map at all takes the held state to `|c⟩⟨c|` and `|c'⟩⟨c'|`
respectively: the two held states are equal and the two pure states are not. -/
theorem no_restore (hl : ∃ j, ¬ p j) (c : α → ℂ) {a₀ a₁ : α} (h01 : a₀ ≠ a₁) (h0 : c a₀ ≠ 0)
    (h1 : c a₁ ≠ 0) (f : Matrix ({j // p j} → α) ({j // p j} → α) ℂ → Matrix α α ℂ) :
    ¬ (f (heldMat p c) = pureMat c ∧
        f (heldMat p (fun a => if a = a₁ then -c a else c a)) =
          pureMat (fun a => if a = a₁ then -c a else c a)) := by
  rintro ⟨hf, hf'⟩
  rw [← heldMat_phase_blind p hl (c := c) (fun a => by split_ifs <;> simp), hf] at hf'
  have := congrFun (congrFun hf' a₀) a₁
  simp only [pureMat, h01, ↓reduceIte, star_neg, mul_neg] at this
  have hz : c a₀ * star (c a₁) = 0 := by linear_combination this / 2
  exact mul_ne_zero h0 (star_ne_zero.mpr h1) hz

/-- **THEOREM** (who can undo it: the holders of every part, and only they). With at least one
part and at least two values, a holder can undo the branching exactly when it holds every part. -/
theorem canUndo_iff [Nonempty J] [Nontrivial α] : CanUndo (α := α) p ↔ ∀ j, p j := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra hl
    push Not at hl
    obtain ⟨a₀, a₁, h01⟩ := exists_pair_ne α
    exact no_restore p hl (fun a => if a = a₀ ∨ a = a₁ then 1 else 0) h01 (by simp)
      (by simp) f ⟨hf _, hf _⟩
  · intro hall
    have : IsEmpty {j // ¬ p j} := ⟨fun j => j.2 (hall j.1)⟩
    have : Nonempty {j // p j} := ⟨⟨Classical.arbitrary J, hall _⟩⟩
    have hU : Unique ({j // ¬ p j} → α) := Pi.uniqueOfIsEmpty _
    refine ⟨fun M a b => M (cst _ a) (cst _ b), fun c => ?_⟩
    funext a b
    have hco : ∀ a (g : {j // ¬ p j} → α), coeff p c (cst _ a) g = c a := fun a g => by
      simp only [coeff]
      have hs : ∀ b, (g = cst {j // ¬ p j} b) ↔ True := fun b => iff_true_intro (Subsingleton.elim _ _)
      simp only [hs, and_true, cst_inj]
      simp
    simp only [heldMat, Matrix.mul_apply, Matrix.conjTranspose_apply, hco, pureMat]
    rw [Fintype.sum_unique]

end Branching

/-! ## 2. The copy: a reversible step that makes the branching state, and its undoing -/

section Copy

variable {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] [AddGroup α]

/-- The copy step with the system at part `s`: every other part adds the system's value,
`|a⟩|e_j⟩ ↦ |a⟩|e_j + a⟩` (a controlled shift, the CNOT for `α = ZMod 2`). A permutation of the
configurations. -/
def copy (s : J) : (J → α) ≃ (J → α) where
  toFun x j := if j = s then x s else x j + x s
  invFun x j := if j = s then x s else x j - x s
  left_inv x := by funext j; by_cases h : j = s <;> simp [h]
  right_inv x := by funext j; by_cases h : j = s <;> simp [h]

/-- The ready state: the system in the superposition `c`, every other part at `0`. -/
def ready (s : J) (c : α → ℂ) (x : J → α) : ℂ :=
  ∑ a, if x = Function.update (0 : J → α) s a then c a else 0

omit [Fintype J] [Fintype α] [DecidableEq α] in
theorem copy_update (s : J) (a : α) : copy s (Function.update (0 : J → α) s a) = cst J a := by
  funext j
  by_cases h : j = s
  · subst h; simp [copy]
  · simp [copy, h]

/-- **THEOREM** (the first fold is a reversible step). The copy takes the ready state to the
branching state, `ψ ↦ ψ ∘ copy⁻¹`, for every superposition `c`. -/
theorem copy_ready (s : J) (c : α → ℂ) (x : J → α) :
    ready s c ((copy s).symm x) = branch c x := by
  simp only [ready, branch]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : (copy s).symm x = Function.update (0 : J → α) s a ↔ x = cst J a := by
    rw [Equiv.symm_apply_eq, copy_update, eq_comm]
  simp only [h]

/-- **THEOREM** (recoherence). The inverse step, acting on the system and every part jointly,
takes the branching state back to the ready state, for every superposition `c`. -/
theorem uncopy_branch (s : J) (c : α → ℂ) (x : J → α) : branch c (copy s x) = ready s c x := by
  rw [← copy_ready s c (copy s x), Equiv.symm_apply_apply]

/-- **THEOREM**. The ready state is a product: the system in `c`, every other part at `0`. -/
theorem ready_product (s : J) (c : α → ℂ) (x : J → α) :
    ready s c x = if ∀ j, j ≠ s → x j = 0 then c (x s) else 0 := by
  simp only [ready]
  split_ifs with h
  · have hx : x = Function.update (0 : J → α) s (x s) := by
      funext j; by_cases hj : j = s
      · subst hj; simp
      · simp [hj, h j hj]
    rw [Finset.sum_eq_single (x s)]
    · simp only [← hx, ↓reduceIte]
    · intro b _ hb
      have : x ≠ Function.update (0 : J → α) s b := fun he => hb (by rw [he]; simp)
      simp only [this, ↓reduceIte]
    · simp
  · push Not at h
    obtain ⟨j, hj, hx⟩ := h
    exact Finset.sum_eq_zero fun a _ => by
      have : x ≠ Function.update (0 : J → α) s a := fun he => hx (by rw [he]; simp [hj])
      simp only [this, ↓reduceIte]

omit [DecidableEq α] in
/-- **THEOREM** (the copy is unitary). It permutes the configurations, so it preserves every inner
product: `Σ_x conj (φ (copy⁻¹ x)) ψ (copy⁻¹ x) = Σ_x conj (φ x) ψ x`. -/
theorem copy_inner (s : J) (φ ψ : (J → α) → ℂ) :
    ∑ x, star (φ ((copy s).symm x)) * ψ ((copy s).symm x) = ∑ x, star (φ x) * ψ x :=
  Equiv.sum_comp (copy s).symm (fun x => star (φ x) * ψ x)

end Copy

/-! ## 3. The first fold registers nothing -/

section FirstFold

variable {J α R : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] [AddGroup α]

/-- The copy as a step of a whole: the system and its parts, and the rest `R` untouched. -/
def copyWhole (s : J) : Metatime.ForwardWhole ((J → α) × R) := ⟨Prod.map (copy s) id⟩

omit [Fintype J] [Fintype α] [DecidableEq α] in
/-- **THEOREM**. A cut that holds the system and every part can undo the copy from what it holds. -/
theorem copy_recoverable (s : J) :
    Recoverable (copyWhole (R := R) s).T (Prod.fst : (J → α) × R → J → α) :=
  ⟨(copy s).symm, fun w => by simp [copyWhole]⟩

omit [Fintype J] [Fintype α] [DecidableEq α] in
theorem copyWhole_surjective (s : J) : Function.Surjective (copyWhole (α := α) (R := R) s).T :=
  fun w => ⟨((copy s).symm w.1, w.2), by simp [copyWhole]⟩

omit [DecidableEq α] in
/-- **THEOREM** (the first fold is not a registration). The record of what a cut holding the
system and every part holds has count zero at every step of the copy. -/
theorem firstFold_count_zero (s : J) (m₀ : J → α) (t : ℕ) :
    (cutCount (copyWhole (R := R) s) (descRecord Prod.fst) m₀).count t = 0 :=
  desc_count_zero_of_recoverable _ (copyWhole_surjective s) (copy_recoverable s) m₀ t

omit [DecidableEq α] in
/-- **THEOREM** (and pays nothing). The same record's Landauer ledger exports no heat over any
stretch. -/
theorem firstFold_heat_zero (bath : Landauer.ThermalBath) {ħ : ℝ} (hħ : 0 < ħ) (s : J)
    (m₀ : J → α) {p q : ℕ} (hpq : p ≤ q) :
    (cutHeat bath hħ (copyWhole (R := R) s) (descRecord Prod.fst) m₀).heat q -
      (cutHeat bath hħ (copyWhole (R := R) s) (descRecord Prod.fst) m₀).heat p = 0 :=
  (cutHeat bath hħ _ _ m₀).paid_only_registered p q hpq (by
    show (cutCount _ (descRecord Prod.fst) m₀).elapsed p q = 0
    simp [TickCount.elapsed, firstFold_count_zero s m₀])

omit [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] [AddGroup α] in
/-- **THEOREM** (in a finite whole nothing is lost for ever). In a whole with finitely many
configurations, every injective step returns every configuration after a common period, and
nothing any cut tells apart is lost for ever (`HorizonCollapse.finite_whole_returns`). -/
theorem finite_recoheres {Q : Type*} [Finite (J → α)] [Finite R]
    (T : (J → α) × R → (J → α) × R) (hT : Function.Injective T) :
    (∃ n, 1 ≤ n ∧ ∀ w, T^[n] w = w) ∧ ∀ π : (J → α) × R → Q, ¬ LostForever T π :=
  finite_whole_returns hT

end FirstFold

/-! ## 4. The second fold: a part lost for ever -/

section Lost

variable {L : Type*}

/-- **THEOREM** (the lost part leaves every finite cut for ever). In the inflow whole
(`HorizonCollapse.inflow`) what is at layer `0` now is at layer `−t` after `t` steps. For every
finite set `F` of layers there is a step after which layer `−t` is never in `F`, and the content
of layer `0` affects no layer of `F` again. -/
theorem inflow_leaves (F : Finset ℤ) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → -(t : ℤ) ∉ F ∧ ∀ r ∈ F, ∀ (x : ℤ → L) (l : L),
      ((inflowWhole (L := L)).T^[t] (Function.update x 0 l)) r = (inflowWhole.T^[t] x) r := by
  refine ⟨F.sum (fun r => r.natAbs) + 1, fun t ht => ⟨fun hm => ?_, fun r hr x l => ?_⟩⟩
  · have := Finset.single_le_sum (f := fun r : ℤ => r.natAbs) (fun _ _ => Nat.zero_le _) hm
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at this
    omega
  · have hb := Finset.single_le_sum (f := fun r : ℤ => r.natAbs) (fun _ _ => Nat.zero_le _) hr
    have hne : r + (t : ℤ) ≠ 0 := by omega
    rw [inflow_iterate, inflow_iterate, Function.update_of_ne hne]

/-- The parts a party holds at step `t`: every part other than `k`, and `k` only while the layer
`−t` that carries its content is one of the finitely many layers `F` the party reads. -/
def heldAt {J : Type*} [DecidableEq J] (k : J) (F : Finset ℤ) (t : ℕ) (j : J) : Prop :=
  j ≠ k ∨ -(t : ℤ) ∈ F

instance {J : Type*} [DecidableEq J] (k : J) (F : Finset ℤ) (t : ℕ) :
    DecidablePred (heldAt k F t) := fun _ => instDecidableOr

/-- **THEOREM** (durable: no finite party can undo it). Let part `k` of the branching state be
carried into the inflow. For every party that reads finitely many layers `F` and holds every other
part, there is a step after which it can never undo the branching. -/
theorem lost_cannot_undo {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
    [Nonempty J] [Nontrivial α] (k : J) (F : Finset ℤ) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ¬ CanUndo (α := α) (heldAt k F t) := by
  obtain ⟨t₀, ht⟩ := inflow_leaves (L := α) F
  refine ⟨t₀, fun t htt hu => ?_⟩
  have := (canUndo_iff _).1 hu k
  rcases this with h | h
  · exact h rfl
  · exact (ht t htt).1 h

/-- **THEOREM** (and the loss is registered, for ever). Every finite record that reads the layer
the lost part crosses, and keeps its latest observation, has an unending count
(`HorizonCollapse.horizon_unending`, with the part's values as the layer's states). -/
theorem lost_registers {α M : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [Fintype M]
    [DecidableEq M] (hα : 2 ≤ Fintype.card α) (C : FiniteCut (ℤ → α) α M)
    (hobs : ∀ x, C.obs x = x 0) (hK : KeepsLatest C) (m₀ : M) :
    (cutCount inflowWhole C m₀).Unending :=
  horizon_unending hα C hobs hK m₀

end Lost

/-! ## 5. The bit is paid at the second fold -/

section Heat

variable {K α : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype α] [DecidableEq α]

/-- The branching state of the parts `K` alone, as a column: the held parts' pure state before a
part is lost. -/
def column (c : α → ℂ) : Matrix (K → α) Unit ℂ := fun x _ => branch c x

theorem column_isPure {c : α → ℂ} (hc : Normed c) : IsPureState (column (K := K) c) := by
  rw [isPureState_iff_sum_norm_sq]
  simp only [column, Finset.univ_unique, Finset.sum_singleton]
  rw [sum_norm_branch]; exact hc

/-- The pure state `|ψ_K⟩⟨ψ_K|` of the branching state on the parts `K`. -/
def pureOn (c : α → ℂ) (hc : Normed c) : DensityMatrix (K → α) :=
  reducedLeft (column c) (column_isPure hc)

/-- **THEOREM**. It is pure: entropy zero. -/
theorem entropy_pureOn {c : α → ℂ} (hc : Normed c) : vonNeumannEntropy (pureOn (K := K) c hc) = 0 := by
  rw [pureOn, vonNeumannEntropy_reducedLeft_eq_zero_iff]
  exact le_antisymm ((sharedDim_le_min _).trans (min_le_of_right_le (by simp)))
    (one_le_sharedDim (column_isPure hc))

theorem pureOn_mat (c : α → ℂ) (hc : Normed c) (e f : K → α) :
    (pureOn c hc).mat e f = branch c e * star (branch c f) := by
  simp [pureOn, column, Matrix.mul_apply]

omit [DecidableEq K] [Nonempty K] in
theorem branch_eq_zero {c : α → ℂ} {e : K → α} (he : ∀ a, e ≠ cst K a) : branch c e = 0 :=
  Finset.sum_eq_zero fun a _ => by simp [he a]

omit [DecidableEq K] in
theorem branch_cst (c : α → ℂ) (a : α) : branch c (cst K a) = c a := sum_cst_eq a c

end Heat

section HeatHeld

variable {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
variable (p : J → Prop) [DecidablePred p]

/-- **THEOREM** (losing a part is the pinching). If some part is not held, the held parts' state is
the pinching, onto the value of any one held part `j₀`, of the branching state of the held parts
alone: `Tr_lost |ψ⟩⟨ψ| = P(|ψ_held⟩⟨ψ_held|)` with blocks labelled by `a`. -/
theorem heldMat_eq_pinch [Nonempty {j // p j}] (hl : ∃ j, ¬ p j) (j₀ : {j // p j}) {c : α → ℂ} (hc : Normed c) :
    heldMat p c = pinch (fun e => e j₀) (pureOn (K := {j // p j}) (α := α) c hc).mat := by
  ext e f
  rw [heldMat_apply p hl, pinch_apply, pureOn_mat]
  by_cases he : ∃ a, e = cst _ a
  · obtain ⟨a, rfl⟩ := he
    by_cases hf : ∃ b, f = cst _ b
    · obtain ⟨b, rfl⟩ := hf
      rw [branch_cst, branch_cst]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · simp [weight, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro b _ hb; simp [cst_inj, Ne.symm hb]
        · simp
      · simp only [cst, hab, ↓reduceIte]
        exact Finset.sum_eq_zero fun d _ => by
          split_ifs with h
          · exact absurd ((cst_inj.1 h.1).trans (cst_inj.1 h.2).symm) hab
          · rfl
    · push Not at hf
      rw [branch_eq_zero hf, star_zero, mul_zero, ite_self]
      exact Finset.sum_eq_zero fun d _ => by simp [hf d]
  · push Not at he
    rw [branch_eq_zero he, zero_mul, ite_self]
    exact Finset.sum_eq_zero fun d _ => by simp [he d]

/-- The history of the held parts at the step a part is lost: start in their pure branching
state, then the pinching onto the value `a` of the held part `j₀`. -/
def lossHistory [Nonempty {j // p j}] (j₀ : {j // p j}) {c : α → ℂ} (hc : Normed c) : QuantumHistory ({j // p j} → α) α :=
  QuantumHistory.repeated (pureOn c hc) (fun e => e j₀)

/-- **THEOREM** (the step a part is lost produces the entropy `H(|c|²)`). Over the first step of
the loss history the held parts' entropy goes from `0` to `H(|c|²)`. -/
theorem lossHistory_entropy [Nonempty J] [Nonempty {j // p j}] (hl : ∃ j, ¬ p j) (j₀ : {j // p j}) {c : α → ℂ}
    (hc : Normed c) :
    vonNeumannEntropy ((lossHistory p j₀ hc).state 1) -
      vonNeumannEntropy (lossHistory p j₀ hc).ρ₀ = branchEntropy c := by
  have hs : (lossHistory p j₀ hc).state 1 = heldState p c hc := by
    apply DensityMatrix.ext
    rw [QuantumHistory.state_succ, heldState_mat, heldMat_eq_pinch p hl j₀ hc]
    show pinch _ ((lossHistory p j₀ hc).pre 0).mat = _
    rw [lossHistory, QuantumHistory.repeated_pre_mat]
    rfl
  rw [hs, entropy_heldState p hc, ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨j₀.1, j₀.2⟩, hl⟩)]
  show _ - vonNeumannEntropy (pureOn c hc) = _
  rw [entropy_pureOn, sub_zero]

/-- **THEOREM** (the bit is paid when the part is lost). Let a record of the held parts register
the loss step (`QuantumCutRecord`, the NAMED HYPOTHESIS of the quantum heat law) with a full
memory. Its heat over that step is at least `k_B T H(|c|²)`, that is `k_B T ln 2` per bit of
`H(|c|²)/ln 2`. For two equal weights this is exactly one bit: `k_B T ln 2`. -/
theorem loss_heat [Nonempty J] [Nonempty {j // p j}] (hl : ∃ j, ¬ p j) (j₀ : {j // p j}) {c : α → ℂ} (hc : Normed c)
    {bath : Landauer.ThermalBath} {M : Type*} [Fintype M] [DecidableEq M]
    (Q : QuantumCutRecord bath ({j // p j} → α) α M) (hQ : Q.hist = lossHistory p j₀ hc)
    (hfull : Landauer.shannonEntropy Q.init = Real.log (Fintype.card M : ℝ)) :
    bath.kT * branchEntropy c ≤ Q.toHistory.heat 0 1 := by
  have h := (Q.quantum_clausius_of_full hfull 1).1
  rw [hQ, lossHistory_entropy p hl j₀ hc] at h
  exact h

/-- **THEOREM** (the entropy of the fold is energy locked into the configuration). With
`K = −ln ρ_held` the post-fold record's own modular Hamiltonian (`EntropyFirstLaw.modEnergy`), the
entropy produced when a part is lost equals the modular energy of the pre-fold pure state,
`H(|c|²) = ⟨K⟩_{ψ_held}`, and equals the post-fold state's own `⟨K⟩`. Exact, not first order:
the shortfall `D` of the first law vanishes for a pinching (`pinch_modEnergy_eq`). At the fold's
temperature `T`, `k_B T H(|c|²) = ⟨k_B T K⟩`: energy, measured by the record's own generator. -/
theorem loss_entropy_eq_modEnergy [Nonempty J] [Nonempty {j // p j}] (hl : ∃ j, ¬ p j) (j₀ : {j // p j})
    {c : α → ℂ} (hc : Normed c) :
    branchEntropy c = modEnergy (heldState p c hc) (pureOn c hc) ∧
      branchEntropy c = modEnergy (heldState p c hc) (heldState p c hc) := by
  have hs : heldState p c hc = pinchDensity (fun e => e j₀) (pureOn c hc) := by
    apply DensityMatrix.ext
    rw [heldState_mat, heldMat_eq_pinch p hl j₀ hc]; rfl
  have hH : vonNeumannEntropy (heldState p c hc) = branchEntropy c := by
    rw [entropy_heldState p hc, ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨j₀.1, j₀.2⟩, hl⟩)]
  have h1 := entropy_eq_modEnergy (heldState p c hc)
  refine ⟨?_, by rw [← hH, h1]⟩
  rw [← hH, h1, hs, pinch_modEnergy_eq]

end HeatHeld

/-! ## 6. The two folds side by side -/

section Folds

variable {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]

/-- Holding the single part `s`. -/
def isPart (s j : J) : Prop := j = s

instance (s : J) : DecidablePred (isPart s) := fun j => inferInstanceAs (Decidable (j = s))

omit [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] in
theorem isPart_iff {s j : J} : isPart s j ↔ j = s := Iff.rfl

/-- **THEOREM** (the first fold: a distinction made reversibly). The system `s` and one other part
`e`, and nothing else, in the branching state `Σ c_a |a⟩|a⟩`:
* the system alone is decohered: its state is diagonal with entropy `H(|c|²)`;
* the whole is pure (entropy `0`), and the mutual information is `2 H(|c|²)`: all of the system's
  entropy is correlation with `e`, none is registered;
* the branching can be undone by a holder of both, and by neither alone. -/
theorem first_fold [Nonempty J] [Nontrivial α] {s e : J} (hse : s ≠ e) (hJ : ∀ j, j = s ∨ j = e)
    {c : α → ℂ} (hc : Normed c) :
    heldMat (isPart s) c = diagonal (fun x => ((heldDiag (isPart s) c x : ℝ) : ℂ)) ∧
      vonNeumannEntropy (heldState (isPart s) c hc) = branchEntropy c ∧
      vonNeumannEntropy (heldState (fun (_ : J) => True) c hc) = 0 ∧
      mutualInfo (isPart s) c hc (isPart e) = 2 * branchEntropy c ∧
      CanUndo (α := α) (fun (_ : J) => True) ∧ ¬ CanUndo (α := α) (isPart s) ∧
      ¬ CanUndo (α := α) (isPart e) := by
  have hls : ∃ j, ¬ isPart s j := ⟨e, fun h => hse h.symm⟩
  refine ⟨heldMat_eq_diagonal _ hls c, ?_, ?_, ?_, (canUndo_iff _).2 fun _ => trivial,
    fun h => hse.symm ((canUndo_iff _).1 h e), fun h => hse ((canUndo_iff _).1 h s)⟩
  · rw [entropy_heldState (isPart s) hc, ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨s, rfl⟩, hls⟩)]
  · rw [entropy_heldState (fun (_ : J) => True) hc, ite_eq_right_of_eq_false _ _ (eq_false (fun h => by obtain ⟨_, j, hj⟩ := h; exact hj trivial))]
  · rw [mutualInfo_plateau (isPart s) hc (isPart e) ⟨s, rfl⟩ ⟨e, rfl⟩
      (fun j h => hse ((isPart_iff.1 h.1).symm.trans (isPart_iff.1 h.2))),
      ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨j, hj⟩ => hj ((hJ j).imp isPart_iff.2 isPart_iff.2)))]

/-- **THEOREM** (the second fold: independent parts hold the distinction). The system `s`, a part
`r` that is kept and a part `k` that is lost, all distinct, in the branching state:
* the kept part alone holds the full classical information, `I(s : r) = H(|c|²)`;
* no holder that lacks `k` can undo the branching, whatever else it holds;
* after `k` is carried into the inflow, no party reading finitely many layers ever can. -/
theorem second_fold [Nonempty J] [Nontrivial α] {s r k : J} (hsr : s ≠ r) (hsk : s ≠ k)
    (hrk : r ≠ k) {c : α → ℂ} (hc : Normed c) :
    mutualInfo (isPart s) c hc (isPart r) = branchEntropy c ∧
      (∀ (q : J → Prop) [DecidablePred q], ¬ q k → ¬ CanUndo (α := α) q) ∧
      ∀ F : Finset ℤ, ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → ¬ CanUndo (α := α) (heldAt k F t) := by
  refine ⟨?_, fun q _ hq h => hq ((canUndo_iff q).1 h k), fun F => lost_cannot_undo k F⟩
  rw [mutualInfo_plateau (isPart s) hc (isPart r) ⟨s, rfl⟩ ⟨r, rfl⟩
    (fun j h => hsr ((isPart_iff.1 h.1).symm.trans (isPart_iff.1 h.2))),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨k, fun h => h.elim (fun h => hsk (isPart_iff.1 h).symm)
      (fun h => hrk (isPart_iff.1 h).symm)⟩)]

/-- **THEOREM** (readable in the record exactly when a part other than the system is kept). Let a
holder of the parts `p` hold the system `s` and lack some part `k`. The information the rest of
what it holds carries about the system is `H(|c|²)` if it holds some part other than `s`, and `0`
if it holds only `s`. So a distinction that is both durable (a part lost) and in the record (a
part kept, other than the system) needs at least two parts besides the system. -/
theorem record_holds_iff [Nonempty J] (p : J → Prop) [DecidablePred p] {s k : J} (hs : p s)
    (hk : ¬ p k) {c : α → ℂ} (hc : Normed c) :
    mutualInfo (isPart s) c hc (fun j => p j ∧ j ≠ s) =
      if ∃ j, p j ∧ j ≠ s then branchEntropy c else 0 := by
  have hsk : s ≠ k := fun h => hk (h ▸ hs)
  split_ifs with h
  · rw [mutualInfo_plateau (isPart s) hc (fun j => p j ∧ j ≠ s) ⟨s, rfl⟩ h (fun j h' => h'.2.2 (isPart_iff.1 h'.1)),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨k, fun h' => h'.elim (fun h' => hsk (isPart_iff.1 h').symm) (fun h' => hk h'.1)⟩)]
  · push Not at h
    rw [mutualInfo, entropy_heldState (isPart s) hc, entropy_heldState (fun j => p j ∧ j ≠ s) hc,
      entropy_heldState (fun j => isPart s j ∨ (p j ∧ j ≠ s)) hc,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨s, rfl⟩, k, fun h' => hsk (isPart_iff.1 h').symm⟩),
      ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨⟨j, hj⟩, _⟩ => hj.2 (h j hj.1))),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨s, Or.inl rfl⟩, k, fun h' => h'.elim (fun h' => hsk (isPart_iff.1 h').symm)
        (fun h' => hk h'.1)⟩)]
    ring

end Folds

end

end Unification.RegistrationCore.FoldDecoherence

#print axioms Unification.RegistrationCore.FoldDecoherence.cst_inj
#print axioms Unification.RegistrationCore.FoldDecoherence.map_sum_cst
#print axioms Unification.RegistrationCore.FoldDecoherence.sum_cst_mul
#print axioms Unification.RegistrationCore.FoldDecoherence.sum_cst_eq
#print axioms Unification.RegistrationCore.FoldDecoherence.glue_eq_cst_iff
#print axioms Unification.RegistrationCore.FoldDecoherence.coeff_eq_branch
#print axioms Unification.RegistrationCore.FoldDecoherence.sum_norm_branch
#print axioms Unification.RegistrationCore.FoldDecoherence.coeff_isPure
#print axioms Unification.RegistrationCore.FoldDecoherence.heldState_mat
#print axioms Unification.RegistrationCore.FoldDecoherence.heldMat_apply
#print axioms Unification.RegistrationCore.FoldDecoherence.heldMat_eq_diagonal
#print axioms Unification.RegistrationCore.FoldDecoherence.heldMat_weight
#print axioms Unification.RegistrationCore.FoldDecoherence.heldMat_phase_blind
#print axioms Unification.RegistrationCore.FoldDecoherence.entropy_heldState
#print axioms Unification.RegistrationCore.FoldDecoherence.mutualInfo_plateau
#print axioms Unification.RegistrationCore.FoldDecoherence.no_restore
#print axioms Unification.RegistrationCore.FoldDecoherence.canUndo_iff
#print axioms Unification.RegistrationCore.FoldDecoherence.copy_update
#print axioms Unification.RegistrationCore.FoldDecoherence.copy_ready
#print axioms Unification.RegistrationCore.FoldDecoherence.uncopy_branch
#print axioms Unification.RegistrationCore.FoldDecoherence.ready_product
#print axioms Unification.RegistrationCore.FoldDecoherence.copy_inner
#print axioms Unification.RegistrationCore.FoldDecoherence.copy_recoverable
#print axioms Unification.RegistrationCore.FoldDecoherence.copyWhole_surjective
#print axioms Unification.RegistrationCore.FoldDecoherence.firstFold_count_zero
#print axioms Unification.RegistrationCore.FoldDecoherence.firstFold_heat_zero
#print axioms Unification.RegistrationCore.FoldDecoherence.finite_recoheres
#print axioms Unification.RegistrationCore.FoldDecoherence.inflow_leaves
#print axioms Unification.RegistrationCore.FoldDecoherence.lost_cannot_undo
#print axioms Unification.RegistrationCore.FoldDecoherence.lost_registers
#print axioms Unification.RegistrationCore.FoldDecoherence.column_isPure
#print axioms Unification.RegistrationCore.FoldDecoherence.entropy_pureOn
#print axioms Unification.RegistrationCore.FoldDecoherence.pureOn_mat
#print axioms Unification.RegistrationCore.FoldDecoherence.branch_eq_zero
#print axioms Unification.RegistrationCore.FoldDecoherence.branch_cst
#print axioms Unification.RegistrationCore.FoldDecoherence.heldMat_eq_pinch
#print axioms Unification.RegistrationCore.FoldDecoherence.lossHistory_entropy
#print axioms Unification.RegistrationCore.FoldDecoherence.loss_heat
#print axioms Unification.RegistrationCore.FoldDecoherence.loss_entropy_eq_modEnergy
#print axioms Unification.RegistrationCore.FoldDecoherence.isPart_iff
#print axioms Unification.RegistrationCore.FoldDecoherence.first_fold
#print axioms Unification.RegistrationCore.FoldDecoherence.second_fold
#print axioms Unification.RegistrationCore.FoldDecoherence.record_holds_iff
