import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-!
# The weights of a registration: what fixes them

`docs/archive/REGISTRATION_HEAT_LOG.md`, section S. A registration is a dimensional collapse of a
finite whole onto the alternatives of a complete registration. A **weight rule** assigns to a state
of the whole, written in the coordinates `c : α → ℂ` of those alternatives, the weights with which
the alternatives occur in the record (`WeightRule`). Nothing here assumes the weights are
`‖c a‖ ^ 2`.

Conditions, each a separate named hypothesis (a `Prop` on rules):

* `PhaseBlind`: changing the phase of each alternative's amplitude, a reversible change inside
  each alternative that the registration does not read, leaves the weights unchanged.
* `Relabel`: the weights do not depend on how the alternatives are labelled.
* `Blind` (H1, the programme's no-signalling): two cuts register the parts `ι` and `κ` of one
  whole jointly. The weights of the record of `ι` are the sum of the joint weights over the
  alternatives of `κ` (`marginal`). `Blind` says that this record depends only on the state of
  `ι` the cut reads (`reduced`). It contains `UnreadBlind`: a reversible change of the unread part
  (`unread U`, `U` unitary) does not change the record of `ι` (`blind_unreadBlind`).
* `Unoccupied` (H1′): adjoining to the registration alternatives in which the whole has no
  amplitude does not change the weights of the others. The whole has infinitely many modes and a
  finite cut cannot count the ones nothing occupies.

Results:

* `born_of_blind` (THEOREM): a rule with `PhaseBlind`, `Relabel`, `Blind` and `Unoccupied` gives
  every alternative the weight `‖c a‖ ^ 2`, for every finite number of alternatives, two
  included. The proof derives additivity under coarse-graining (`W_coarse`) from `Blind`; no
  additivity is assumed.
* `bornRule_*` (THEOREM): the rule `‖c a‖ ^ 2` has all four properties, so they are consistent.
* `fRule_linear` (THEOREM): a rule `f (‖c a‖²) / ∑ f (‖c b‖²)` with `Blind` and `f 0 = 0` has
  `f x = 2 f(1/2) x` on `[0, 1)`.
* `power_not_unreadBlind` (THEOREM): for the power rules `|c|^k`, `k ≠ 0, 2`, an explicit
  two-qubit whole and a rational reflection of the unread qubit change the record of the read
  qubit. The condition is `(9/25)^(k/2) + (16/25)^(k/2) = 1`, the 3-4-5 triangle, which holds
  only at `k = 2`. `power_zero_not_unoccupied`: `k = 0` violates `Unoccupied` instead.
* `depol_*` (THEOREM): the rule `(1 - λ) ‖c a‖² + λ / |α|` has `PhaseBlind`, `Relabel` and
  `Blind` but not `Unoccupied` (`λ > 0`): `Unoccupied` is not implied by the others.
* `power_four_lowers_count`, `power_one_lowers_count` (THEOREM): for `k = 4` and `k = 1` the
  record of a cut whose read state is diagonal has lower binary entropy than that state.
* `flat_not_blind` (THEOREM): the rule with `f x = x` on `[0, 1/2]` and `x (3/2 - x)` above
  violates `Blind`. Section S argues (NOT SHOWN here) that it never lowers a cut's count.

Rung: every whole here is finite (`Fintype`). The rule's inputs are amplitudes of finitely many
alternatives; section S says what transfers to the infinite-dimensional whole.
-/

namespace Unification.Quantum.BornFromHeat

open Finset

/-! ## States, rules, conditions -/

/-- A state of a finite whole in the coordinates of a complete registration. -/
def IsState {α : Type} [Fintype α] (c : α → ℂ) : Prop := ∑ a, ‖c a‖ ^ 2 = 1

/-- A weight rule: for every finite set of alternatives `α` and every state `c`, a probability
vector on `α`, the weights with which the alternatives occur in the record. -/
structure WeightRule where
  /-- The weight of alternative `a` when the whole is in state `c`. -/
  weight : (α : Type) → [Fintype α] → (α → ℂ) → α → ℝ
  /-- Weights are nonnegative. -/
  nonneg : ∀ (α : Type) [Fintype α] (c : α → ℂ), IsState c → ∀ a, 0 ≤ weight α c a
  /-- Weights sum to one. -/
  sum_one : ∀ (α : Type) [Fintype α] (c : α → ℂ), IsState c → ∑ a, weight α c a = 1

/-- NAMED HYPOTHESIS. A change of phase of each alternative's amplitude leaves the weights. -/
def PhaseBlind (R : WeightRule) : Prop :=
  ∀ (α : Type) [Fintype α] (c u : α → ℂ), (∀ a, ‖u a‖ = 1) → IsState c →
    R.weight α (fun a => u a * c a) = R.weight α c

/-- NAMED HYPOTHESIS. Relabelling the alternatives relabels the weights. -/
def Relabel (R : WeightRule) : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (e : β ≃ α) (c : α → ℂ), IsState c →
    R.weight β (c ∘ e) = R.weight α c ∘ e

/-- The state of the part `ι` of a whole `ι × κ`, as the cut that reads `ι` holds it. -/
def reduced {ι κ : Type} [Fintype κ] (Ψ : ι × κ → ℂ) : ι → ι → ℂ :=
  fun i j => ∑ k, Ψ (i, k) * star (Ψ (j, k))

/-- The record of the cut reading `ι` when `ι` and `κ` are registered jointly: the joint weights
summed over the alternatives of `κ`. -/
def marginal (R : WeightRule) {ι κ : Type} [Fintype ι] [Fintype κ] (Ψ : ι × κ → ℂ)
    (i : ι) : ℝ :=
  ∑ k, R.weight (ι × κ) Ψ (i, k)

/-- NAMED HYPOTHESIS (H1). The record of the cut reading `ι` depends only on the state it reads. -/
def Blind (R : WeightRule) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (Ψ Φ : ι × κ → ℂ), IsState Ψ → IsState Φ →
    reduced Ψ = reduced Φ → ∀ i, marginal R Ψ i = marginal R Φ i

/-- NAMED HYPOTHESIS (H1′). Alternatives with no amplitude do not change the others' weights. -/
def Unoccupied (R : WeightRule) : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (c : α → ℂ), IsState c → ∀ a,
    R.weight (α ⊕ β) (Sum.elim c 0) (Sum.inl a) = R.weight α c a

/-- A reversible change `U` of the unread part `κ` of the whole `ι × κ`. -/
def unread {ι κ : Type} [Fintype κ] (U : Matrix κ κ ℂ) (Ψ : ι × κ → ℂ) : ι × κ → ℂ :=
  fun x => ∑ k', U x.2 k' * Ψ (x.1, k')

/-- NAMED HYPOTHESIS. A unitary change of the unread part leaves the record of the read part. -/
def UnreadBlind (R : WeightRule) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ),
    U.conjTranspose * U = 1 →
    ∀ Ψ : ι × κ → ℂ, IsState Ψ → ∀ i, marginal R (unread U Ψ) i = marginal R Ψ i

/-! ## Unread unitaries do not change what the cut reads -/

theorem reduced_unread {ι κ : Type} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ)
    (hU : U.conjTranspose * U = 1) (Ψ : ι × κ → ℂ) : reduced (unread U Ψ) = reduced Ψ := by
  classical
  funext i j
  have h : ∀ a b : κ, ∑ k, star (U k b) * U k a = if b = a then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hU b) a
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have key : ∀ k, (∑ a, U k a * Ψ (i, a)) * star (∑ b, U k b * Ψ (j, b)) =
      ∑ a, ∑ b, (Ψ (i, a) * star (Ψ (j, b))) * (star (U k b) * U k a) := by
    intro k
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [star_mul']; ring
  show ∑ k, (∑ a, U k a * Ψ (i, a)) * star (∑ b, U k b * Ψ (j, b)) =
    ∑ k, Ψ (i, k) * star (Ψ (j, k))
  calc ∑ k, (∑ a, U k a * Ψ (i, a)) * star (∑ b, U k b * Ψ (j, b))
      = ∑ k, ∑ a, ∑ b, (Ψ (i, a) * star (Ψ (j, b))) * (star (U k b) * U k a) :=
        Finset.sum_congr rfl fun k _ => key k
    _ = ∑ a, ∑ b, ∑ k, (Ψ (i, a) * star (Ψ (j, b))) * (star (U k b) * U k a) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, (Ψ (i, a) * star (Ψ (j, b))) * (if b = a then 1 else 0) := by
        simp_rw [← Finset.mul_sum, h]
    _ = ∑ a, Ψ (i, a) * star (Ψ (j, a)) := by simp

theorem isState_iff_reduced {ι κ : Type} [Fintype ι] [Fintype κ] (Ψ : ι × κ → ℂ) :
    IsState Ψ ↔ ∑ i, reduced Ψ i i = 1 := by
  have h : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [IsState, reduced, h, Fintype.sum_prod_type]
  constructor
  · intro hs; exact_mod_cast hs
  · intro hs; exact_mod_cast hs

theorem isState_unread {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ)
    (hU : U.conjTranspose * U = 1) {Ψ : ι × κ → ℂ} (hΨ : IsState Ψ) :
    IsState (unread U Ψ) := by
  rw [isState_iff_reduced, reduced_unread U hU]
  exact (isState_iff_reduced Ψ).1 hΨ

/-- `Blind` contains `UnreadBlind`. -/
theorem blind_unreadBlind {R : WeightRule} (hB : Blind R) : UnreadBlind R := by
  intro ι κ _ _ _ U hU Ψ hΨ i
  exact hB ι κ (unread U Ψ) Ψ (isState_unread U hU hΨ) hΨ (reduced_unread U hU Ψ) i

/-! ## The rule on branch weights -/

/-- Probability vectors. -/
def IsProb {α : Type} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- The rule read on the real amplitudes `√(p a)`. -/
noncomputable def W (R : WeightRule) (α : Type) [Fintype α] (p : α → ℝ) : α → ℝ :=
  R.weight α (fun a => ((Real.sqrt (p a) : ℝ) : ℂ))

theorem norm_sqrt_sq {x : ℝ} (hx : 0 ≤ x) : ‖((Real.sqrt x : ℝ) : ℂ)‖ ^ 2 = x := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hx]

theorem isState_sqrt {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p) :
    IsState (fun a => ((Real.sqrt (p a) : ℝ) : ℂ)) := by
  simp only [IsState, norm_sqrt_sq (hp.1 _)]
  exact hp.2

section W
variable {R : WeightRule}

theorem W_nonneg {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p) (a : α) :
    0 ≤ W R α p a := R.nonneg α _ (isState_sqrt hp) a

theorem W_sum {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p) : ∑ a, W R α p a = 1 :=
  R.sum_one α _ (isState_sqrt hp)

theorem weight_eq_W (hP : PhaseBlind R) {α : Type} [Fintype α] {c : α → ℂ} (hc : IsState c) :
    R.weight α c = W R α (fun a => ‖c a‖ ^ 2) := by
  classical
  set u : α → ℂ := fun a => if c a = 0 then 1 else ((‖c a‖ : ℝ) : ℂ) / c a with hu
  have hu1 : ∀ a, ‖u a‖ = 1 := by
    intro a
    by_cases h : c a = 0
    · simp [hu, h]
    · simp [hu, h, Complex.norm_real]
  have huc : (fun a => u a * c a) = fun a => ((Real.sqrt (‖c a‖ ^ 2) : ℝ) : ℂ) := by
    funext a
    rw [Real.sqrt_sq (norm_nonneg _)]
    by_cases h : c a = 0
    · simp [hu, h]
    · simp [hu, h]
  rw [← hP α c u hu1 hc, huc]
  rfl

theorem W_relabel (hR : Relabel R) {α β : Type} [Fintype α] [Fintype β] (e : β ≃ α)
    {p : α → ℝ} (hp : IsProb p) : W R β (p ∘ e) = W R α p ∘ e :=
  hR α β e _ (isState_sqrt hp)

theorem W_unoccupied (hU : Unoccupied R) {α β : Type} [Fintype α] [Fintype β] {p : α → ℝ}
    (hp : IsProb p) (a : α) : W R (α ⊕ β) (Sum.elim p 0) (Sum.inl a) = W R α p a := by
  have h : (fun x : α ⊕ β => ((Real.sqrt (Sum.elim p (0 : β → ℝ) x) : ℝ) : ℂ)) =
      Sum.elim (fun a => ((Real.sqrt (p a) : ℝ) : ℂ)) (0 : β → ℂ) := by
    funext x; cases x <;> simp
  unfold W
  rw [h]
  exact hU α β _ (isState_sqrt hp) a

/-- Equal branch weights get equal weights. -/
theorem W_swap (hR : Relabel R) {α : Type} [Fintype α] [DecidableEq α] {p : α → ℝ}
    (hp : IsProb p) {a a' : α} (h : p a = p a') : W R α p a = W R α p a' := by
  have hs : p ∘ Equiv.swap a a' = p := by
    funext x
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  have := congrFun (W_relabel hR (Equiv.swap a a') hp) a
  rw [hs] at this
  simpa using this

/-- A vector with zeros adjoined: its weights are the old ones, and zero on what was adjoined. -/
theorem W_pad (hR : Relabel R) (hU : Unoccupied R) {α γ : Type} [Fintype α] [Fintype γ]
    (e : α → γ) (he : Function.Injective e) {p : α → ℝ} (hp : IsProb p) (q : γ → ℝ)
    (hq1 : ∀ a, q (e a) = p a) (hq0 : ∀ c, c ∉ Set.range e → q c = 0) :
    (∀ a, W R γ q (e a) = W R α p a) ∧ (∀ c, c ∉ Set.range e → W R γ q c = 0) := by
  classical
  let C := {c : γ // c ∉ Set.range e}
  let E : α ⊕ C ≃ γ :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl C)).trans
      (Equiv.sumCompl (fun c => c ∈ Set.range e))
  have hEl : ∀ a, E (Sum.inl a) = e a := fun a => rfl
  have hEr : ∀ c : C, E (Sum.inr c) = c.1 := fun c => rfl
  have hqE : q ∘ E = Sum.elim p 0 := by
    funext x
    cases x with
    | inl a => simp [hEl, hq1]
    | inr c => simp [hEr, hq0 c.1 c.2]
  have hpe : IsProb (Sum.elim p (0 : C → ℝ)) := by
    refine ⟨fun x => ?_, ?_⟩
    · cases x with
      | inl a => exact hp.1 a
      | inr c => simp
    · rw [Fintype.sum_sum_type]; simp [hp.2]
  have hq : IsProb q := by
    refine ⟨fun c => ?_, ?_⟩
    · by_cases hc : c ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hc; rw [hq1]; exact hp.1 a
      · rw [hq0 c hc]
    · rw [← Equiv.sum_comp E q]
      have : (fun x => q (E x)) = Sum.elim p 0 := hqE
      rw [this]; exact hpe.2
  have hrel := W_relabel hR E hq
  rw [hqE] at hrel
  have hval : ∀ x, W R γ q (E x) = W R (α ⊕ C) (Sum.elim p 0) x := fun x =>
    (congrFun hrel x).symm
  have hin : ∀ a, W R γ q (e a) = W R α p a := by
    intro a
    rw [← hEl, hval, W_unoccupied hU hp]
  refine ⟨hin, fun c hc => ?_⟩
  have hsum := W_sum (R := R) hpe
  rw [Fintype.sum_sum_type] at hsum
  have hl : ∑ a, W R (α ⊕ C) (Sum.elim p 0) (Sum.inl a) = 1 := by
    simp only [W_unoccupied hU hp]; exact W_sum hp
  have hr : ∑ c : C, W R (α ⊕ C) (Sum.elim p 0) (Sum.inr c) = 0 := by linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => W_nonneg hpe (Sum.inr c))).1 hr
    ⟨c, hc⟩ (Finset.mem_univ _)
  have hv := hval (Sum.inr ⟨c, hc⟩)
  rw [hEr] at hv
  rw [hv]
  exact hz

/-- Coarse-graining a branch-weight vector along `π`. -/
def push {α β : Type} [Fintype α] [DecidableEq β] (π : α → β) (p : α → ℝ) (b : β) : ℝ :=
  ∑ a, if π a = b then p a else 0

theorem push_isProb {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (π : α → β)
    {p : α → ℝ} (hp : IsProb p) : IsProb (push π p) := by
  refine ⟨fun b => Finset.sum_nonneg fun a _ => ?_, ?_⟩
  · split_ifs
    · exact hp.1 a
    · exact le_rfl
  · unfold push
    rw [Finset.sum_comm]
    simp [hp.2]

theorem reduced_sqrt {ι κ : Type} [Fintype κ] (q : ι × κ → ℝ) (i j : ι) :
    reduced (fun x => ((Real.sqrt (q x) : ℝ) : ℂ)) i j =
      ((∑ k, Real.sqrt (q (i, k)) * Real.sqrt (q (j, k)) : ℝ) : ℂ) := by
  simp [reduced, Complex.conj_ofReal]

/-- THEOREM. Additivity under coarse-graining, derived from `Blind`, `Relabel`, `Unoccupied`. -/
theorem W_coarse (hR : Relabel R) (hU : Unoccupied R) (hB : Blind R) {α β : Type}
    [Fintype α] [Fintype β] [DecidableEq β] (π : α → β) {p : α → ℝ} (hp : IsProb p) (b : β) :
    W R β (push π p) b = ∑ a, if π a = b then W R α p a else 0 := by
  classical
  -- the two wholes `β × (α ⊕ β)`
  let q1 : β × (α ⊕ β) → ℝ := fun x =>
    Sum.elim (fun a => if π a = x.1 then p a else 0) (fun _ => 0) x.2
  let q2 : β × (α ⊕ β) → ℝ := fun x =>
    Sum.elim (fun _ => 0) (fun b' => if b' = x.1 then push π p x.1 else 0) x.2
  let e1 : α → β × (α ⊕ β) := fun a => (π a, Sum.inl a)
  let e2 : β → β × (α ⊕ β) := fun b => (b, Sum.inr b)
  have he1 : Function.Injective e1 := by
    intro a a' h; simp only [e1, Prod.mk.injEq, Sum.inl.injEq] at h; exact h.2
  have he2 : Function.Injective e2 := by
    intro a a' h; simp only [e2, Prod.mk.injEq] at h; exact h.1
  have hpp := push_isProb π hp
  have r1 : ∀ x, x ∉ Set.range e1 → q1 x = 0 := by
    rintro ⟨b', k⟩ hx
    cases k with
    | inl a =>
      simp only [q1, Sum.elim_inl]
      split_ifs with h
      · exact absurd ⟨a, by simp [e1, h]⟩ hx
      · rfl
    | inr _ => rfl
  have r2 : ∀ x, x ∉ Set.range e2 → q2 x = 0 := by
    rintro ⟨b', k⟩ hx
    cases k with
    | inl _ => rfl
    | inr b'' =>
      simp only [q2, Sum.elim_inr]
      split_ifs with h
      · exact absurd ⟨b', by simp [e2, h]⟩ hx
      · rfl
  have P1 := W_pad hR hU e1 he1 hp q1 (fun a => by simp [q1, e1]) r1
  have P2 := W_pad hR hU e2 he2 hpp q2 (fun b => by simp [q2, e2]) r2
  have hq1 : IsProb q1 := by
    refine ⟨fun x => ?_, ?_⟩
    · rcases x with ⟨b', k⟩
      cases k with
      | inl a => simp only [q1, Sum.elim_inl]; split_ifs; exacts [hp.1 a, le_rfl]
      | inr _ => exact le_rfl
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_sum_type, q1, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_comm]; simp [hp.2]
  have hq2 : IsProb q2 := by
    refine ⟨fun x => ?_, ?_⟩
    · rcases x with ⟨b', k⟩
      cases k with
      | inl _ => exact le_rfl
      | inr b'' => simp only [q2, Sum.elim_inr]; split_ifs; exacts [hpp.1 b', le_rfl]
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_sum_type, q2, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
        zero_add]
      simpa using hpp.2
  -- the cut reading `β` holds the same state in both
  have hred : reduced (fun x => ((Real.sqrt (q1 x) : ℝ) : ℂ)) =
      reduced (fun x => ((Real.sqrt (q2 x) : ℝ) : ℂ)) := by
    funext i j
    rw [reduced_sqrt, reduced_sqrt]
    congr 1
    simp only [Fintype.sum_sum_type, q1, q2, Sum.elim_inl, Sum.elim_inr, Real.sqrt_zero,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    by_cases hij : i = j
    · subst hij
      have f1 : ∀ a, Real.sqrt (if π a = i then p a else 0) *
          Real.sqrt (if π a = i then p a else 0) = if π a = i then p a else 0 :=
        fun a => Real.mul_self_sqrt (by split_ifs; exacts [hp.1 a, le_rfl])
      have f2 : ∀ b' : β, Real.sqrt (if b' = i then push π p i else 0) *
          Real.sqrt (if b' = i then push π p i else 0) = if b' = i then push π p i else 0 :=
        fun b' => Real.mul_self_sqrt (by split_ifs; exacts [hpp.1 i, le_rfl])
      simp only [f1, f2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    · have h1 : ∀ a, (Real.sqrt (if π a = i then p a else 0)) *
          Real.sqrt (if π a = j then p a else 0) = 0 := by
        intro a
        split_ifs with h h'
        · exact absurd (h.symm.trans h') hij
        all_goals simp
      have h2 : ∀ b' : β, Real.sqrt (if b' = i then push π p i else 0) *
          Real.sqrt (if b' = j then push π p j else 0) = 0 := by
        intro b'
        split_ifs with h h'
        · exact absurd (h.symm.trans h') hij
        all_goals simp
      simp [h1, h2]
  have hB' := hB β (α ⊕ β) _ _ (isState_sqrt hq1) (isState_sqrt hq2) hred b
  simp only [marginal] at hB'
  change ∑ k, W R _ q1 (b, k) = ∑ k, W R _ q2 (b, k) at hB'
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hB'
  have m1 : ∀ a, W R _ q1 (b, Sum.inl a) = if π a = b then W R α p a else 0 := by
    intro a
    split_ifs with h
    · have := P1.1 a; simp only [e1, h] at this; exact this
    · refine P1.2 _ ?_
      rintro ⟨a', ha'⟩
      simp only [e1, Prod.mk.injEq, Sum.inl.injEq] at ha'
      exact h (ha'.2 ▸ ha'.1)
  have m1' : ∀ b' : β, W R _ q1 (b, Sum.inr b') = 0 := by
    intro b'; refine P1.2 _ ?_
    rintro ⟨a', ha'⟩; simp [e1] at ha'
  have m2 : ∀ a, W R _ q2 (b, Sum.inl a) = 0 := by
    intro a; refine P2.2 _ ?_
    rintro ⟨b', hb'⟩; simp [e2] at hb'
  have m2' : ∀ b' : β, W R _ q2 (b, Sum.inr b') = if b' = b then W R β (push π p) b else 0 := by
    intro b'
    split_ifs with h
    · subst h; exact P2.1 b'
    · refine P2.2 _ ?_
      rintro ⟨b'', hb''⟩
      simp only [e2, Prod.mk.injEq, Sum.inr.injEq] at hb''
      exact h (hb''.2.symm.trans hb''.1)
  simp only [m1, m1', m2, m2', Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_ite_eq' Finset.univ b, Finset.mem_univ, ite_true] at hB'
  exact hB'.symm

/-- Uniform branch weights get uniform weights. -/
theorem W_uniform (hR : Relabel R) {α : Type} [Fintype α] {p : α → ℝ} (hp : IsProb p)
    (hu : ∀ a a', p a = p a') (a : α) : W R α p a = 1 / Fintype.card α := by
  classical
  have heq : ∀ a', W R α p a' = W R α p a := fun a' => W_swap hR hp (hu a' a)
  have hs := W_sum (R := R) hp
  simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
    exact_mod_cast this.ne'
  field_simp
  linarith

/-- Rational branch weights: `p a = m a / N` gets the weight `m a / N`. -/
theorem W_rational (hR : Relabel R) (hU : Unoccupied R) (hB : Blind R) {α : Type}
    [Fintype α] [DecidableEq α] (m : α → ℕ) (hN : 0 < ∑ a, m a) (a : α) :
    W R α (fun a => (m a : ℝ) / (∑ b, m b : ℕ)) a = (m a : ℝ) / (∑ b, m b : ℕ) := by
  classical
  set N := ∑ b, m b with hNdef
  let σ := Σ a : α, Fin (m a)
  have hcard : Fintype.card σ = N := by simp [σ, Fintype.card_sigma, hNdef]
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let u : σ → ℝ := fun _ => 1 / N
  have hu : IsProb u := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [u, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    field_simp
  have hpush : push Sigma.fst u = fun a => (m a : ℝ) / N := by
    funext a
    simp only [push, u]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single a]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp
  have hc := W_coarse hR hU hB (Sigma.fst : σ → α) hu a
  rw [hpush] at hc
  rw [hc]
  have hw : ∀ x : σ, W R σ u x = 1 / N := by
    intro x; rw [W_uniform hR hu (fun _ _ => rfl) x, hcard]
  calc (∑ x : σ, if x.1 = a then W R σ u x else 0) = ∑ x : σ, if x.1 = a then u x else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_; rw [hw x]
    _ = (m a : ℝ) / N := congrFun hpush a

/-- Two alternatives with branch weights `t` and `1 - t`. -/
def bin (t : ℝ) : Bool → ℝ := fun b => if b then t else 1 - t

theorem bin_isProb {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : IsProb (bin t) := by
  refine ⟨fun b => ?_, ?_⟩
  · cases b <;> simp [bin] <;> linarith
  · simp [bin]

/-- The weight the rule gives to a branch of weight `t` against the rest. -/
noncomputable def g (R : WeightRule) (t : ℝ) : ℝ := W R Bool (bin t) true

theorem W_eq_g (hR : Relabel R) (hU : Unoccupied R) (hB : Blind R) {α : Type} [Fintype α]
    [DecidableEq α] {p : α → ℝ} (hp : IsProb p) (a : α) : W R α p a = g R (p a) := by
  have hc := W_coarse hR hU hB (fun x => decide (x = a)) hp true
  have hpush : push (fun x => decide (x = a)) p = bin (p a) := by
    funext b
    cases b
    · simp only [push, bin, Bool.false_eq_true, ite_false]
      have : ∑ x, p x = p a + ∑ x, (if decide (x = a) = false then p x else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [decide_true, Bool.true_eq_false, ite_false, zero_add]
        refine Finset.sum_congr rfl fun x hx => ?_
        have : x ≠ a := Finset.ne_of_mem_erase hx
        simp [this]
      linarith [hp.2]
    · simp [push, bin]
  rw [hpush] at hc
  rw [g, hc]
  simp

theorem g_rat (hR : Relabel R) (hU : Unoccupied R) (hB : Blind R) {m N : ℕ} (hmN : m ≤ N)
    (hN : 0 < N) : g R ((m : ℝ) / N) = (m : ℝ) / N := by
  let mm : Bool → ℕ := fun b => if b then m else N - m
  have hsum : ∑ b, mm b = N := by simp [mm, Nat.add_sub_cancel' hmN]
  have hr := W_rational hR hU hB mm (by rw [hsum]; exact hN) true
  rw [hsum] at hr
  have hb : (fun b => (mm b : ℝ) / (N : ℕ)) = bin ((m : ℝ) / N) := by
    funext b
    cases b
    · simp only [mm, bin, Bool.false_eq_true, ite_false]
      rw [Nat.cast_sub hmN]
      field_simp
    · simp [mm, bin]
  rw [hb] at hr
  simpa [g, mm] using hr

theorem g_mono (hR : Relabel R) (hU : Unoccupied R) (hB : Blind R) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1) : g R s ≤ g R t := by
  let v : Fin 3 → ℝ := ![s, t - s, 1 - t]
  have hv : IsProb v := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp [v] <;> linarith
    · simp [v, Fin.sum_univ_three]
  have c1 := W_coarse hR hU hB (fun x : Fin 3 => decide (x = 0)) hv true
  have c2 := W_coarse hR hU hB (fun x : Fin 3 => decide (x ≠ 2)) hv true
  have p1 : push (fun x : Fin 3 => decide (x = 0)) v = bin s := by
    funext b; cases b <;> simp [push, bin, v, Fin.sum_univ_three]
  have p2 : push (fun x : Fin 3 => decide (x ≠ 2)) v = bin t := by
    funext b; cases b <;> simp [push, bin, v, Fin.sum_univ_three]
  rw [p1] at c1
  rw [p2] at c2
  simp only [Fin.sum_univ_three] at c1 c2
  simp at c1 c2
  rw [g, g, c1, c2]
  linarith [W_nonneg (R := R) hv 1]

theorem g_eq (hR : Relabel R) (hU : Unoccupied R) (hB : Blind R) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : g R t = t := by
  have hrat : ∀ q : ℚ, 0 ≤ (q : ℝ) → (q : ℝ) ≤ 1 → g R q = q := by
    intro q hq0 hq1
    have hq0' : 0 ≤ q := by exact_mod_cast hq0
    have hnum : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0')
    have hqeq : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def]
      congr 1
      exact_mod_cast hnum.symm
    have hden : 0 < q.den := q.den_pos
    have hle : q.num.toNat ≤ q.den := by
      have : (q.num.toNat : ℝ) / q.den ≤ 1 := hqeq ▸ hq1
      rw [div_le_one (by exact_mod_cast hden)] at this
      exact_mod_cast this
    rw [hqeq]
    exact g_rat hR hU hB hle hden
  have gb := bin_isProb h0 h1
  have g0 : 0 ≤ g R t := W_nonneg gb true
  have g1 : g R t ≤ 1 := by
    have := W_sum (R := R) gb
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton] at this
    have := W_nonneg (R := R) gb false
    unfold g; linarith
  apply le_antisymm
  · by_contra h
    replace h := not_le.mp h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq0 : 0 ≤ (q : ℝ) := by linarith
    have hm := g_mono hR hU hB h0 hq1.le (by linarith)
    rw [hrat q hq0 (by linarith)] at hm
    linarith
  · by_contra h
    replace h := not_le.mp h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq0 : 0 ≤ (q : ℝ) := by linarith
    have hm := g_mono hR hU hB hq0 hq2.le h1
    rw [hrat q hq0 (by linarith)] at hm
    linarith

/-- THEOREM. A weight rule with `PhaseBlind`, `Relabel`, `Blind` and `Unoccupied` gives every
alternative of every complete registration of every finite whole the weight `‖c a‖ ^ 2`. -/
theorem born_of_blind (hP : PhaseBlind R) (hR : Relabel R) (hB : Blind R)
    (hU : Unoccupied R) {α : Type} [Fintype α] {c : α → ℂ} (hc : IsState c) (a : α) :
    R.weight α c a = ‖c a‖ ^ 2 := by
  classical
  have hp : IsProb (fun a => ‖c a‖ ^ 2) := ⟨fun a => by positivity, hc⟩
  rw [weight_eq_W hP hc, W_eq_g hR hU hB hp a]
  refine g_eq hR hU hB (by positivity) ?_
  calc ‖c a‖ ^ 2 ≤ ∑ b, ‖c b‖ ^ 2 :=
        Finset.single_le_sum (f := fun b => ‖c b‖ ^ 2) (fun b _ => by positivity)
          (Finset.mem_univ a)
    _ = 1 := hc

/-- The coarse-graining additivity of `W_coarse`, for the rule's own weights on states. -/
theorem born_additive (hP : PhaseBlind R) (hR : Relabel R) (hB : Blind R)
    (hU : Unoccupied R) {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (π : α → β)
    {c : α → ℂ} (hc : IsState c) (b : β) :
    W R β (push π (fun a => ‖c a‖ ^ 2)) b = ∑ a, if π a = b then R.weight α c a else 0 := by
  have hp : IsProb (fun a => ‖c a‖ ^ 2) := ⟨fun a => by positivity, hc⟩
  rw [W_coarse hR hU hB π hp b, weight_eq_W hP hc]

end W

/-! ## The rule `‖c a‖²` has every property -/

/-- The rule `‖c a‖ ^ 2`. -/
noncomputable def bornRule : WeightRule where
  weight := fun _ _ c a => ‖c a‖ ^ 2
  nonneg := fun _ _ _ _ _ => by positivity
  sum_one := fun _ _ _ hc => hc

theorem marginal_bornRule {ι κ : Type} [Fintype ι] [Fintype κ] (Ψ : ι × κ → ℂ) (i : ι) :
    marginal bornRule Ψ i = (reduced Ψ i i).re := by
  have h : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [marginal, reduced, h]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  rfl

theorem bornRule_phaseBlind : PhaseBlind bornRule := by
  intro α _ c u hu _
  funext a
  show ‖u a * c a‖ ^ 2 = ‖c a‖ ^ 2
  rw [norm_mul, hu a, one_mul]

theorem bornRule_relabel : Relabel bornRule := fun _ _ _ _ _ _ _ => rfl

theorem bornRule_blind : Blind bornRule := by
  intro ι κ _ _ Ψ Φ _ _ h i
  rw [marginal_bornRule, marginal_bornRule, h]

theorem bornRule_unoccupied : Unoccupied bornRule := fun _ _ _ _ _ _ _ => rfl

/-! ## Rules `f (‖c a‖²) / ∑ f (‖c b‖²)` -/

section FRule
variable (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x) (hfp : ∀ x, 0 < x → 0 < f x)
include hf0 hfp

theorem fsum_pos {α : Type} [Fintype α] {c : α → ℂ} (hc : IsState c) :
    0 < ∑ b, f (‖c b‖ ^ 2) := by
  have : ∃ a, c a ≠ 0 := by
    by_contra h
    push Not at h
    simp [IsState, h] at hc
  obtain ⟨a, ha⟩ := this
  exact Finset.sum_pos' (fun b _ => hf0 _ (by positivity))
    ⟨a, Finset.mem_univ a, hfp _ (by positivity)⟩

/-- The rule `f (‖c a‖²) / ∑ f (‖c b‖²)`. -/
noncomputable def fRule : WeightRule where
  weight := fun _ _ c a => f (‖c a‖ ^ 2) / ∑ b, f (‖c b‖ ^ 2)
  nonneg := fun _ _ _ hc _ =>
    div_nonneg (hf0 _ (by positivity)) (fsum_pos f hf0 hfp hc).le
  sum_one := fun _ _ _ hc => by
    rw [← Finset.sum_div]; exact div_self (fsum_pos f hf0 hfp hc).ne'

theorem fRule_phaseBlind : PhaseBlind (fRule f hf0 hfp) := by
  intro α _ c u hu _
  funext a
  simp only [fRule, norm_mul, hu, one_mul]

theorem fRule_relabel : Relabel (fRule f hf0 hfp) := by
  intro α β _ _ e c _
  funext b
  simp only [fRule, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp e (fun a => f (‖c a‖ ^ 2))

theorem fRule_unoccupied (h0 : f 0 = 0) : Unoccupied (fRule f hf0 hfp) := by
  intro α β _ _ c _ a
  simp [fRule, Fintype.sum_sum_type, h0]

/-- THEOREM. With `Blind` and `f 0 = 0`, `f` is linear on `[0, 1)`: `f x = 2 f(1/2) x`. -/
theorem fRule_linear (hB : Blind (fRule f hf0 hfp)) (h0 : f 0 = 0) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : f x = 2 * f (1 / 2) * x := by
  have hborn : ∀ {α : Type} [Fintype α] {v : α → ℝ}, IsProb v → ∀ a,
      f (v a) / ∑ b, f (v b) = v a ∧ 0 < ∑ b, f (v b) := by
    intro α _ v hv a
    have hs := isState_sqrt hv
    have := born_of_blind (fRule_phaseBlind f hf0 hfp) (fRule_relabel f hf0 hfp) hB
      (fRule_unoccupied f hf0 hfp h0) hs a
    have hpos := fsum_pos f hf0 hfp hs
    simp only [fRule, norm_sqrt_sq (hv.1 _)] at this hpos
    exact ⟨this, hpos⟩
  have low : ∀ y, 0 ≤ y → y ≤ 1 / 2 → f y = 2 * f (1 / 2) * y := by
    intro y hy0 hy1
    let v : Fin 3 → ℝ := ![y, 1 / 2 - y, 1 / 2]
    have hv : IsProb v := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [v] <;> linarith
      · simp [v, Fin.sum_univ_three]; ring
    obtain ⟨h1, hS⟩ := hborn hv 0
    obtain ⟨h2, -⟩ := hborn hv 2
    simp only [v] at h1 h2 hS
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at h1 h2
    set S := ∑ b, f (![y, 1 / 2 - y, 1 / 2] b)
    rw [div_eq_iff hS.ne'] at h1 h2
    rw [h1, h2]; ring
  by_cases hx : x ≤ 1 / 2
  · exact low x hx0 hx
  · push Not at hx
    let v : Fin 2 → ℝ := ![x, 1 - x]
    have hv : IsProb v := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [v] <;> linarith
      · simp [v, Fin.sum_univ_two]
    obtain ⟨h1, hS⟩ := hborn hv 0
    obtain ⟨h2, -⟩ := hborn hv 1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 hS
    set S := ∑ b, f (![x, 1 - x] b)
    rw [div_eq_iff hS.ne'] at h1 h2
    have hl := low (1 - x) (by linarith) (by linarith)
    have hS2 : S = 2 * f (1 / 2) := by
      have : (1 - x) * S = (1 - x) * (2 * f (1 / 2)) := by rw [← h2, hl]; ring
      exact mul_left_cancel₀ (by linarith) this
    rw [h1, hS2]; ring

end FRule

/-! ## The power rules `|c|^k` -/

/-- The power rule `f x = x ^ (k/2)`, weights `|c_a|^k / ∑ |c_b|^k`. -/
noncomputable def powerRule (k : ℝ) : WeightRule :=
  fRule (fun x => x ^ (k / 2)) (fun _ hx => Real.rpow_nonneg hx _)
    (fun _ hx => Real.rpow_pos_of_pos hx _)

theorem powerRule_unoccupied {k : ℝ} (hk : k ≠ 0) : Unoccupied (powerRule k) :=
  fRule_unoccupied _ _ _ (Real.zero_rpow (by intro h; apply hk; linarith))

theorem powerRule_two {α : Type} [Fintype α] {c : α → ℂ} (hc : IsState c) (a : α) :
    (powerRule 2).weight α c a = ‖c a‖ ^ 2 := by
  simp only [powerRule, fRule]
  norm_num
  rw [show ∑ b, ‖c b‖ ^ 2 = 1 from hc, div_one]

/-- THEOREM. `k = 0` (every alternative weighted alike) violates `Unoccupied`. -/
theorem power_zero_not_unoccupied : ¬ Unoccupied (powerRule 0) := by
  intro h
  have hs : IsState (fun _ : Unit => (1 : ℂ)) := by simp [IsState]
  have := h Unit Unit _ hs ()
  simp [powerRule, fRule] at this

/-- The read qubit `ι` and the unread qubit `κ`: `(3/5)|00⟩ + (4/5)|1⟩(3/5|0⟩ + 4/5|1⟩)`. -/
noncomputable def Ψw : Fin 2 × Fin 2 → ℂ :=
  fun x => ((![![3 / 5, 0], ![12 / 25, 16 / 25]] x.1 x.2 : ℝ) : ℂ)

/-- The same whole after the reflection `Hw` of the unread qubit. -/
noncomputable def Φw : Fin 2 × Fin 2 → ℂ :=
  fun x => ((![![9 / 25, 12 / 25], ![4 / 5, 0]] x.1 x.2 : ℝ) : ℂ)

/-- A rational reflection of the unread qubit, exchanging `|0⟩` and `3/5|0⟩ + 4/5|1⟩`. -/
noncomputable def Hw : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, 4 / 5; 4 / 5, -3 / 5]

theorem Hw_unitary : Hw.conjTranspose * Hw = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hw, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat] <;>
    norm_num

theorem witness_step : unread Hw Ψw = Φw := by
  funext x
  rcases x with ⟨i, k⟩
  fin_cases i <;> fin_cases k <;> simp [unread, Hw, Ψw, Φw, Fin.sum_univ_two] <;> norm_num

theorem nsq (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem witness_state : IsState Ψw := by
  simp only [IsState, Fintype.sum_prod_type, Fin.sum_univ_two, Ψw, nsq]
  norm_num

/-- The cut reading `ι` holds the same state before and after the unread reflection. -/
theorem witness_reduced : reduced Ψw = reduced Φw := by
  rw [← witness_step, reduced_unread Hw Hw_unitary]

theorem marginal_fRule (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hfp : ∀ x, 0 < x → 0 < f x) {ι κ : Type} [Fintype ι] [Fintype κ] (Ψ : ι × κ → ℂ)
    (i : ι) : marginal (fRule f hf0 hfp) Ψ i =
      (∑ k, f (‖Ψ (i, k)‖ ^ 2)) / ∑ x, f (‖Ψ x‖ ^ 2) := by
  simp only [marginal, fRule, Finset.sum_div]

theorem pyth (s : ℝ) : (9 / 25 : ℝ) ^ s + (16 / 25 : ℝ) ^ s = 1 ↔ s = 1 := by
  constructor
  · intro h
    by_contra hs
    rcases lt_or_gt_of_ne hs with hs | hs
    · have a1 := Real.rpow_lt_rpow_of_exponent_gt (x := 9 / 25) (by norm_num) (by norm_num) hs
      have a2 := Real.rpow_lt_rpow_of_exponent_gt (x := 16 / 25) (by norm_num) (by norm_num) hs
      rw [Real.rpow_one] at a1 a2
      linarith
    · have a1 := Real.rpow_lt_rpow_of_exponent_gt (x := 9 / 25) (by norm_num) (by norm_num) hs
      have a2 := Real.rpow_lt_rpow_of_exponent_gt (x := 16 / 25) (by norm_num) (by norm_num) hs
      rw [Real.rpow_one] at a1 a2
      linarith
  · rintro rfl; norm_num

/-- THEOREM. For `k ≠ 0, 2` the power rule violates `UnreadBlind`: on the two-qubit whole
`Ψw`, the reflection `Hw` of the unread qubit changes the record of the read qubit. -/
theorem power_not_unreadBlind {k : ℝ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) :
    ¬ UnreadBlind (powerRule k) := by
  intro h
  have hm := h (Fin 2) (Fin 2) Hw Hw_unitary Ψw witness_state 0
  rw [witness_step] at hm
  set s := k / 2 with hsdef
  have hs0 : s ≠ 0 := by intro h'; apply hk0; linarith
  have hs1 : s ≠ 1 := by intro h'; apply hk2; linarith
  set A := (9 / 25 : ℝ) ^ s with hA
  set B := (16 / 25 : ℝ) ^ s with hB
  have Ap : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have Bp : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have z : (0 : ℝ) ^ s = 0 := Real.zero_rpow hs0
  have e1 : ((3 / 5 : ℝ) ^ 2) ^ s = A := by rw [hA]; norm_num
  have e2 : ((12 / 25 : ℝ) ^ 2) ^ s = A * B := by
    rw [hA, hB, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e3 : ((16 / 25 : ℝ) ^ 2) ^ s = B * B := by
    rw [hB, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e4 : ((9 / 25 : ℝ) ^ 2) ^ s = A * A := by
    rw [hA, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have e5 : ((4 / 5 : ℝ) ^ 2) ^ s = B := by rw [hB]; norm_num
  have e0 : ((0 : ℝ) ^ 2) ^ s = 0 := by rw [sq, mul_zero, z]
  simp only [powerRule, marginal_fRule, Fintype.sum_prod_type, Fin.sum_univ_two, Ψw, Φw, nsq,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← hsdef] at hm
  rw [e0, e1, e2, e3, e4, e5] at hm
  have d1 : 0 < A * A + A * B + (B + 0) := by positivity
  have d2 : 0 < A + 0 + (A * B + B * B) := by positivity
  rw [div_eq_div_iff d1.ne' d2.ne'] at hm
  have key : A * B * ((A + B) ^ 2 - 1) = 0 := by linear_combination hm
  have hAB : (A + B) ^ 2 = 1 := by
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' (by positivity)
    · linarith
  have hsum : A + B = 1 := by nlinarith
  exact hs1 ((pyth s).1 hsum)

/-- THEOREM. For `k ≠ 0, 2` the power rule violates `Blind`. -/
theorem power_not_blind {k : ℝ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) : ¬ Blind (powerRule k) :=
  fun h => power_not_unreadBlind hk0 hk2 (blind_unreadBlind h)

/-! ## `Unoccupied` is not implied: the depolarised rule -/

theorem card_pos_of_state {α : Type} [Fintype α] {c : α → ℂ} (hc : IsState c) :
    0 < Fintype.card α := by
  rcases isEmpty_or_nonempty α with h | h
  · simp [IsState] at hc
  · exact Fintype.card_pos

/-- The rule `(1 - l) ‖c a‖² + l / |α|`: the weights `‖c a‖²` mixed with equal weights. -/
noncomputable def depolRule (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) : WeightRule where
  weight := fun α _ c a => (1 - l) * ‖c a‖ ^ 2 + l / Fintype.card α
  nonneg := fun _ _ _ _ _ => by
    have : 0 ≤ 1 - l := by linarith
    positivity
  sum_one := fun α _ c hc => by
    have hn : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast (card_pos_of_state hc).ne'
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ b, ‖c b‖ ^ 2 = 1 from hc,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

section Depol
variable {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)

theorem depol_phaseBlind : PhaseBlind (depolRule l h0 h1) := by
  intro α _ c u hu _
  funext a
  simp only [depolRule, norm_mul, hu, one_mul]

theorem depol_relabel : Relabel (depolRule l h0 h1) := by
  intro α β _ _ e c _
  funext b
  simp only [depolRule, Function.comp_apply, Fintype.card_congr e]

theorem depol_blind : Blind (depolRule l h0 h1) := by
  intro ι κ _ _ Ψ Φ _ _ h i
  have key : ∀ Ψ : ι × κ → ℂ, marginal (depolRule l h0 h1) Ψ i =
      (1 - l) * marginal bornRule Ψ i + ∑ _k : κ, l / Fintype.card (ι × κ) := by
    intro Ψ
    simp only [marginal, depolRule, bornRule, Finset.sum_add_distrib, Finset.mul_sum]
  rw [key, key, marginal_bornRule, marginal_bornRule, h]

/-- THEOREM. For `l > 0` the depolarised rule violates `Unoccupied`. -/
theorem depol_not_unoccupied (hl : 0 < l) : ¬ Unoccupied (depolRule l h0 h1) := by
  intro h
  have hs : IsState (fun _ : Unit => (1 : ℂ)) := by simp [IsState]
  have := h Unit Unit _ hs ()
  simp [depolRule] at this
  linarith

end Depol

/-! ## A cut's count lowered: `k = 4` and `k = 1` -/

/-- `(3/5)|00⟩ + (4/5)|11⟩`: the cut reading the first qubit holds `diag(9/25, 16/25)`. -/
noncomputable def Ψ4 : Fin 2 × Fin 2 → ℂ :=
  fun x => ((![![3 / 5, 0], ![0, 4 / 5]] x.1 x.2 : ℝ) : ℂ)

theorem Ψ4_state : IsState Ψ4 := by
  simp only [IsState, Fintype.sum_prod_type, Fin.sum_univ_two, Ψ4, nsq]
  norm_num

theorem Ψ4_reduced : reduced Ψ4 = fun i j => if i = j then ((![9 / 25, 16 / 25] i : ℝ) : ℂ)
    else 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [reduced, Ψ4, Fin.sum_univ_two] <;> norm_num

/-- THEOREM. Under `k = 4` the record of the cut has weight `81/337` on `0`, and its binary
entropy is below that of the diagonal state `diag(9/25, 16/25)` the cut held. -/
theorem power_four_lowers_count :
    marginal (powerRule 4) Ψ4 0 = 81 / 337 ∧
      Real.binEntropy (81 / 337) < Real.binEntropy (9 / 25) := by
  constructor
  · have t : ∀ x : ℝ, x ^ ((4 : ℝ) / 2) = x ^ 2 := by
      intro x; norm_num
    simp only [powerRule, marginal_fRule, Fintype.sum_prod_type, Fin.sum_univ_two, Ψ4, nsq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [t]
    norm_num
  · apply Real.binEntropy_strictMonoOn
    · constructor <;> norm_num
    · constructor <;> norm_num
    · norm_num

/-- `(4/5)|0⟩(3/5|0⟩ + 4/5|1⟩) + (3/5)|1⟩|2⟩`: the cut reading the qubit holds
`diag(16/25, 9/25)`. -/
noncomputable def Ψ1 : Fin 2 × Fin 3 → ℂ :=
  fun x => ((![![12 / 25, 16 / 25, 0], ![0, 0, 3 / 5]] x.1 x.2 : ℝ) : ℂ)

theorem Ψ1_state : IsState Ψ1 := by
  simp only [IsState, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Ψ1, nsq]
  norm_num

theorem Ψ1_reduced : reduced Ψ1 = fun i j => if i = j then ((![16 / 25, 9 / 25] i : ℝ) : ℂ)
    else 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [reduced, Ψ1, Fin.sum_univ_three] <;> norm_num

/-- THEOREM. Under `k = 1` the record of the cut has weight `28/43` on `0`, and its binary
entropy is below that of the diagonal state `diag(16/25, 9/25)` the cut held. -/
theorem power_one_lowers_count :
    marginal (powerRule 1) Ψ1 0 = 28 / 43 ∧
      Real.binEntropy (28 / 43) < Real.binEntropy (16 / 25) := by
  constructor
  · have r : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 : ℝ) / 2) = x := by
      intro x hx
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hx]
    simp only [powerRule, marginal_fRule, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_three, Ψ1, nsq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [r _ (by norm_num), r _ (by norm_num), r _ (by norm_num), r _ (by norm_num)]
    norm_num
  · apply Real.binEntropy_strictAntiOn
    · constructor <;> norm_num
    · constructor <;> norm_num
    · norm_num

/-! ## The second law in count form does not select the weights: a flattened rule -/

/-- `f x = x` up to `1/2`, `x (3/2 - min x 1)` above: large branches flattened. -/
noncomputable def flatF (x : ℝ) : ℝ := if x ≤ 1 / 2 then x else x * (3 / 2 - min x 1)

theorem flatF_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ flatF x := by
  unfold flatF
  split_ifs
  · exact hx
  · have : min x 1 ≤ 1 := min_le_right _ _
    have : 0 ≤ 3 / 2 - min x 1 := by linarith
    positivity

theorem flatF_pos (x : ℝ) (hx : 0 < x) : 0 < flatF x := by
  unfold flatF
  split_ifs
  · exact hx
  · have : min x 1 ≤ 1 := min_le_right _ _
    have : 0 < 3 / 2 - min x 1 := by linarith
    positivity

/-- The flattened rule. -/
noncomputable def flatRule : WeightRule := fRule flatF flatF_nonneg flatF_pos

theorem flatRule_phaseBlind : PhaseBlind flatRule := fRule_phaseBlind _ _ _

theorem flatRule_relabel : Relabel flatRule := fRule_relabel _ _ _

theorem flatRule_unoccupied : Unoccupied flatRule :=
  fRule_unoccupied _ _ _ (by simp [flatF])

/-- THEOREM. The flattened rule violates `Blind`: `flatF (3/4) = 9/16 ≠ 3/4`. -/
theorem flat_not_blind : ¬ Blind flatRule := by
  intro h
  have := fRule_linear flatF flatF_nonneg flatF_pos h (by simp [flatF])
    (x := 3 / 4) (by norm_num) (by norm_num)
  simp only [flatF] at this
  norm_num at this

end Unification.Quantum.BornFromHeat

#print axioms Unification.Quantum.BornFromHeat.reduced_unread
#print axioms Unification.Quantum.BornFromHeat.isState_iff_reduced
#print axioms Unification.Quantum.BornFromHeat.isState_unread
#print axioms Unification.Quantum.BornFromHeat.blind_unreadBlind
#print axioms Unification.Quantum.BornFromHeat.norm_sqrt_sq
#print axioms Unification.Quantum.BornFromHeat.isState_sqrt
#print axioms Unification.Quantum.BornFromHeat.W_nonneg
#print axioms Unification.Quantum.BornFromHeat.W_sum
#print axioms Unification.Quantum.BornFromHeat.weight_eq_W
#print axioms Unification.Quantum.BornFromHeat.W_relabel
#print axioms Unification.Quantum.BornFromHeat.W_unoccupied
#print axioms Unification.Quantum.BornFromHeat.W_swap
#print axioms Unification.Quantum.BornFromHeat.W_pad
#print axioms Unification.Quantum.BornFromHeat.push_isProb
#print axioms Unification.Quantum.BornFromHeat.reduced_sqrt
#print axioms Unification.Quantum.BornFromHeat.W_coarse
#print axioms Unification.Quantum.BornFromHeat.W_uniform
#print axioms Unification.Quantum.BornFromHeat.W_rational
#print axioms Unification.Quantum.BornFromHeat.bin_isProb
#print axioms Unification.Quantum.BornFromHeat.W_eq_g
#print axioms Unification.Quantum.BornFromHeat.g_rat
#print axioms Unification.Quantum.BornFromHeat.g_mono
#print axioms Unification.Quantum.BornFromHeat.g_eq
#print axioms Unification.Quantum.BornFromHeat.born_of_blind
#print axioms Unification.Quantum.BornFromHeat.born_additive
#print axioms Unification.Quantum.BornFromHeat.marginal_bornRule
#print axioms Unification.Quantum.BornFromHeat.bornRule_phaseBlind
#print axioms Unification.Quantum.BornFromHeat.bornRule_relabel
#print axioms Unification.Quantum.BornFromHeat.bornRule_blind
#print axioms Unification.Quantum.BornFromHeat.bornRule_unoccupied
#print axioms Unification.Quantum.BornFromHeat.fsum_pos
#print axioms Unification.Quantum.BornFromHeat.fRule_phaseBlind
#print axioms Unification.Quantum.BornFromHeat.fRule_relabel
#print axioms Unification.Quantum.BornFromHeat.fRule_unoccupied
#print axioms Unification.Quantum.BornFromHeat.fRule_linear
#print axioms Unification.Quantum.BornFromHeat.powerRule_unoccupied
#print axioms Unification.Quantum.BornFromHeat.powerRule_two
#print axioms Unification.Quantum.BornFromHeat.power_zero_not_unoccupied
#print axioms Unification.Quantum.BornFromHeat.Hw_unitary
#print axioms Unification.Quantum.BornFromHeat.witness_step
#print axioms Unification.Quantum.BornFromHeat.nsq
#print axioms Unification.Quantum.BornFromHeat.witness_state
#print axioms Unification.Quantum.BornFromHeat.witness_reduced
#print axioms Unification.Quantum.BornFromHeat.marginal_fRule
#print axioms Unification.Quantum.BornFromHeat.pyth
#print axioms Unification.Quantum.BornFromHeat.power_not_unreadBlind
#print axioms Unification.Quantum.BornFromHeat.power_not_blind
#print axioms Unification.Quantum.BornFromHeat.card_pos_of_state
#print axioms Unification.Quantum.BornFromHeat.depol_phaseBlind
#print axioms Unification.Quantum.BornFromHeat.depol_relabel
#print axioms Unification.Quantum.BornFromHeat.depol_blind
#print axioms Unification.Quantum.BornFromHeat.depol_not_unoccupied
#print axioms Unification.Quantum.BornFromHeat.Ψ4_state
#print axioms Unification.Quantum.BornFromHeat.Ψ4_reduced
#print axioms Unification.Quantum.BornFromHeat.power_four_lowers_count
#print axioms Unification.Quantum.BornFromHeat.Ψ1_state
#print axioms Unification.Quantum.BornFromHeat.Ψ1_reduced
#print axioms Unification.Quantum.BornFromHeat.power_one_lowers_count
#print axioms Unification.Quantum.BornFromHeat.flatF_nonneg
#print axioms Unification.Quantum.BornFromHeat.flatF_pos
#print axioms Unification.Quantum.BornFromHeat.flatRule_phaseBlind
#print axioms Unification.Quantum.BornFromHeat.flatRule_relabel
#print axioms Unification.Quantum.BornFromHeat.flatRule_unoccupied
#print axioms Unification.Quantum.BornFromHeat.flat_not_blind
