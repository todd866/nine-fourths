import Unification.EntanglementSharedStructure
import Unification.RegistrationHeat.HorizonCollapse
import Unification.RegistrationHeat.QuantumClausius
import Unification.RegistrationHeat.EntropyFirstLaw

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

/-- **THEOREM** (the first fold is not a registration). The record of what a cut holding the
system and every part holds has count zero at every step of the copy. -/
theorem firstFold_count_zero (s : J) (m₀ : J → α) (t : ℕ) :
    (cutCount (copyWhole (R := R) s) (descRecord Prod.fst) m₀).count t = 0 :=
  desc_count_zero_of_recoverable _ (copyWhole_surjective s) (copy_recoverable s) m₀ t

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

end

end Unification.RegistrationCore.FoldDecoherence
