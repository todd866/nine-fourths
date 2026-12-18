import Unification.TimeFromReversibleWhole

/-!
# Relative clock rates from ordered events

Counting constant configurations gives a fraction of state space, without
a sampling law or a claim about frequencies along a particular orbit.
On a permutation orbit the steps in (a,b] count the closing shared event
once. Strictly increasing labels can leave gaps of arbitrary size.

The clock of a cut separately counts merged memory bits. Its value depends
on the possible histories seen by the reader across the whole state space.
-/

noncomputable section
namespace Unification.EventCount

open TimeFromReversibleWhole
open scoped Classical

abbrev Configuration (N m : ℕ) := Fin N → Fin m

/-- All coordinates have the same position. -/
abbrev Aligned (N m : ℕ) := {x : Configuration N m // ∀ i j, x i = x j}

variable {N m : ℕ}

theorem configuration_counts (hN : 0 < N) (m : ℕ) :
    Fintype.card (Configuration N m) = m ^ N ∧ Fintype.card (Aligned N m) = m := by
  let e : Aligned N m ≃ Fin m :=
    { toFun := fun x => x.val ⟨0, hN⟩
      invFun := fun a => ⟨fun _ => a, fun _ _ => rfl⟩
      left_inv := fun x => Subtype.ext (funext fun i => x.property ⟨0, hN⟩ i)
      right_inv := fun _ => rfl }
  exact ⟨by simp [Configuration], (Fintype.card_congr e).trans (Fintype.card_fin m)⟩

def perAligned (m N : ℕ) : ℕ :=
  Fintype.card (Configuration N m) / Fintype.card (Aligned N m)

theorem per_aligned (hN : 0 < N) (hm : 0 < m) : perAligned m N = m ^ (N - 1) := by
  obtain ⟨all, same⟩ := configuration_counts hN m
  rw [perAligned, all, same, ← Nat.sub_add_cancel hN, pow_succ, Nat.mul_div_cancel _ hm]
  simp

theorem per_aligned_increases (hm : 2 ≤ m) : StrictMonoOn (perAligned m) (Set.Ici 1) := by
  intro a ha b hb hab
  change 1 ≤ a at ha
  change 1 ≤ b at hb
  rw [per_aligned ha (by omega), per_aligned hb (by omega)]
  exact Nat.pow_lt_pow_right hm (by omega)

variable {Ω : Type*} (T : Equiv.Perm Ω) (x : Ω)

/-- The step-indexed indicator of visiting an event set. The orbit
construction works on any state space, in particular on a finite one. -/
def eventSequence (E : Set Ω) (k : ℕ) : Bool := decide (T^[k] x ∈ E)

def eventSteps (E : Set Ω) (a b : ℕ) : Finset ℕ :=
  (Finset.Ioc a b).filter fun k => eventSequence T x E k = true

def ticks (E : Set Ω) (a b : ℕ) : ℕ := (eventSteps T x E a b).card

/-- Two visits to E with no intervening visit. -/
def Consecutive (E : Set Ω) (a b : ℕ) : Prop :=
  a < b ∧ T^[a] x ∈ E ∧ T^[b] x ∈ E ∧ ∀ k, a < k → k < b → T^[k] x ∉ E

def rate (A B : Set Ω) (a b : ℕ) : ℚ := (ticks T x A a b : ℚ) / ticks T x B a b

variable {ι : Type*} [LinearOrder ι]

/-- Read the relabelled trace on actual labels up to the closing step.
Unused labels contribute nothing, whatever values the trace assigns there. -/
def labelledSteps (e : ℕ ↪o ι) (trace : ι → Ω) (E : Set Ω) (a b : ℕ) : Finset ι :=
  ((Finset.Iic b).map e.toEmbedding).filter fun i => e a < i ∧ i ≤ e b ∧ trace i ∈ E

theorem relabel_steps (e : ℕ ↪o ι) (trace : ι → Ω) (agree : ∀ k, trace (e k) = T^[k] x)
    (E : Set Ω) (a b : ℕ) :
    labelledSteps e trace E a b = (eventSteps T x E a b).map e.toEmbedding := by
  rw [labelledSteps, Finset.filter_map]
  apply congrArg (Finset.map e.toEmbedding)
  ext k
  simp [eventSteps, eventSequence, agree]
  tauto

/-- Consecutive shared visits delimit one shared tick. Both individual
counts are positive. Their ratio is the quotient of cardinalities on
every order-preserving relabelling of the same orbit. -/
theorem relative_rate (A B : Set Ω) {a b : ℕ} (h : Consecutive T x (A ∩ B) a b) :
    ticks T x (A ∩ B) a b = 1 ∧ 0 < ticks T x A a b ∧ 0 < ticks T x B a b ∧
    ∀ (e : ℕ ↪o ι) (trace : ι → Ω), (∀ k, trace (e k) = T^[k] x) →
      rate T x A B a b =
        ((labelledSteps e trace A a b).card : ℚ) / (labelledSteps e trace B a b).card := by
  obtain ⟨hab, _, last, gap⟩ := h
  have mem (E : Set Ω) (hb : T^[b] x ∈ E) : b ∈ eventSteps T x E a b := by
    simp [eventSteps, eventSequence, hab, hb]
  have unique : eventSteps T x (A ∩ B) a b = {b} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem _ last, ?_⟩
    intro k hk
    simp only [eventSteps, Finset.mem_filter, Finset.mem_Ioc, eventSequence,
      decide_eq_true_eq] at hk
    exact hk.1.2.eq_or_lt.resolve_right fun hkb => gap k hk.1.1 hkb hk.2
  refine ⟨by simp [ticks, unique], Finset.card_pos.mpr ⟨b, mem A last.1⟩,
    Finset.card_pos.mpr ⟨b, mem B last.2⟩, ?_⟩
  intro e trace agree
  simp only [relabel_steps T x e trace agree, Finset.card_map, rate, ticks]

/-- Overwrite the memory with the current event indicator at every step. -/
def eventCut (E : Set Ω) : FiniteCut Ω Bool Bool :=
  ⟨fun y => decide (y ∈ E), fun _ o => o⟩

/-- Compare memory immediately after each event. By `updateCutTime_mono`
and `updateCutTime_sub_le_step_rate` the increment lies between zero and
the number of steps. Its exact value sums the realized merge costs. -/
theorem cut_between_events (E : Set Ω) {a b : ℕ} (h : Consecutive T x E a b) (initial : Bool) :
    let W := (ReversibleWhole.mk T).toForwardWhole
    let C := eventCut E
    let Δ := updateCutTime W C initial (b + 1) - updateCutTime W C initial (a + 1)
    Δ = ∑ k ∈ Finset.Ico (a + 1) (b + 1), stepMergedBits W C initial k ∧
    0 ≤ Δ ∧ Δ ≤ (b : ℝ) - a := by
  intro W C Δ
  have hab := Nat.succ_le_succ h.1.le
  refine ⟨(Finset.sum_Ico_eq_sub _ hab).symm,
    sub_nonneg.mpr (updateCutTime_mono W C initial hab), ?_⟩
  have upper := updateCutTime_sub_le_step_rate W C initial hab
  simp only [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two, one_mul,
    Nat.cast_succ, add_sub_add_right_eq_sub] at upper
  exact upper

/-- On the full binary shift, `overwriteCut_updateCutTime_eq` gives one
bit per step after the first update. Thus the post-event difference here
is exactly the step gap. This equality uses the full shift hypothesis. -/
theorem shift_cut_between_events (a b : ℕ) (initial : Bool) :
    let W := bernoulliReversibleWhole.toForwardWhole
    let C := eventCut {y : ℤ → Bool | y 0 = true}
    updateCutTime W C initial (b + 1) - updateCutTime W C initial (a + 1) = (b : ℝ) - a := by
  intro W C
  have eq : C = (⟨fun y => y 0, fun _ o => o⟩ : FiniteCut (ℤ → Bool) Bool Bool) := by
    simp [C, eventCut]
  have law := (overwriteCut_updateCutTime_eq initial).2.2.2.2.1
  rw [eq, law _ (by omega), law _ (by omega)]
  simp

end Unification.EventCount
end
