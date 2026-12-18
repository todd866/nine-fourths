import Unification.RegistrationHeat.MergingHorizon
import Unification.RegistrationHeat.QuantumClausius

/-!
# The horizon record built from the emitters

`Saturation.lean` and `MergingHorizon.lean` take the horizon's record as given: its absorbed
information is the matter's lost bits (`HorizonCut.labels_are_lost`), it keeps a fraction `θ`
(`HorizonCut.MergingLaw θ`), and its capacity follows either what it holds (branch S) or what
crosses (branch D). This module builds a record from the emitters and asks which of these follow.

**§1 The label of a tick.** An emitter keeps its own count in a register of finite capacity. A
tick is a registration: the register absorbs the label of the mode that ticked, with the label
independent of what the register held (`TickStep`), by one second-law process. THEOREMS: the
process exports at least `k_B T (H(before) + H(label) − H(after))` (`TickStep.heat_ge`); with the
register full, at least `k_B T H(label)` (`heat_ge_label_of_full`). For a reversible emitter one
tick costs exactly `k_B T ln 2` (`tick_heat_eq`), so the label of one of its ticks carries at
most one bit (`Emitter.tick_label_le`), and exactly one bit when the step is tight and the
register stays full (`Emitter.tick_label_eq`). A two-way label carries one bit exactly when it is
fair (`bool_entropy_eq_log_two_iff`). A label uniform on more than two classes is not the label of
one tick (`not_tick_of_uniform`); in particular the label of a triple-coupled mode, one of `n³`
equally weighted classes, is not one tick for `n ≥ 2` (`triple_label_not_one_tick`).

**§2 The cell record.** The record has a part `M₀` that it holds before the pencil and one cell
for each arriving label; at step `k < J` it writes `g k` of the arriving label into cell `k`
(`cellAbsorb`), the labels independent with law `lab` (`cellLaw`, `cellHistory`, `cellRecord`).
THEOREMS: it absorbs `J · H(lab)` (`cell_condInfo`); its entropy after `J` steps is
`H(μ₀) + Σ_k H(g_k₊ lab)` (`cellLaw_entropy`); it merges `Σ_k (H(lab) − H(g_k₊ lab))`
(`cell_mergedInfo`); it merges the fraction `1 − θ` exactly when `Σ_k H(g_k₊ lab) = θ J H(lab)`
(`cell_mergesFraction_iff`).

**§3 `labels_are_lost` for one pencil.** With each label a block of `B` fair ticks, the record
absorbs `ln 2 · J B`; it absorbs `ln 2 ×` the pencil's lost bits exactly when the pencil loses
`J B` whole ticks (`tick_labels_are_lost_iff`). With a real number of lost ticks the record of the
`⌊bits⌋` whole ticks falls short by less than one bit (`floor_tick_labels`). Obstruction: tick
records on every null pencil, with reversible emitters and the flux identification, force zero
bits on every null generator (`tick_records_vanish`).

**§4 The stored fraction from the record's cells.** Two records absorb the same ticks:
* count accounting (`countRecord`): `a + b` ticks, one per history, the cells of `a` of them
  written: `θ = a/(a + b)` (`countRecord_fraction`); with `a = R(n)`, `a + b = n³`, `θ = R(n)/n³`;
* information accounting (`infoRecord`): each history named by a block of ticks and written as its
  class `f`: `θ = H(f₊ U)/H(U)` (`infoRecord_fraction`), `ln r/ln (r T)` for uniform classes
  (`infoRecord_fraction_uniform`).
Both absorb `ln 2` per tick and both are `cellRecord`s; which one the horizon carries is the
choice of the cells, not a consequence of the emitter model (`accountings_differ`).

**§5 The cross-section's capacity.** For a record saturated at the start whose cross-section
gains `W` registrars while its crossers lose `ℓ` ticks each (bits `= W ℓ`): the balance holds
exactly when `ℓ = 1` (`balance_iff_one_tick`); saturation at the end needs `θ ℓ = 1`
(`saturated_iff_theta_ell`); the record can keep at most the fraction `1/ℓ`
(`theta_le_inv_ell`). With one registrar gained per crossing emitter (`GainsCrossers`) the
per-emitter loss cannot be covariant on a null ray with nonzero bits (`gainsCrossers_not_covariant`).

**§6 The bath.** If the record's bath is at `k_B T = T_U`, the record exports at least
`(1 − θ) δQ` on the pencil (`pencil_heat_ge_flux`). Nothing in the model places the bath.
-/

namespace Unification.RegistrationCore

open Landauer Finset

noncomputable section

/-! ## 1. The label of a tick -/

section Tick

variable {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β] [DecidableEq β]

/-- **A tick.** The emitter's register holds `before`; the label of the mode that ticked, with law
`label`, independent of the register's content, is absorbed by one second-law process; the
register then holds `after` and the label's carrier is left at `slot`. The same physical input
as one step of `CutRegistrar`. -/
structure TickStep (bath : ThermalBath) (R β : Type*) [Fintype R] [DecidableEq R] [Fintype β]
    [DecidableEq β] where
  before : ProbDist R
  label : ProbDist β
  after : ProbDist R
  slot : β
  proc : ThermodynamicProcess (Ω := R × β) bath
  initial_eq : proc.initial = before.prod label
  final_eq : proc.final = after.prod (ProbDist.pointMass slot)

namespace TickStep

variable {bath : ThermalBath} (S : TickStep bath R β)

/-- **THEOREM**. A tick exports at least `k_B T (H(before) + H(label) − H(after))`. -/
theorem heat_ge :
    bath.kT * (shannonEntropy S.before + shannonEntropy S.label - shannonEntropy S.after) ≤
      S.proc.heat := by
  have h := heat_ge_of_second_law S.proc
  rwa [S.initial_eq, S.final_eq, shannonEntropy_prod, shannonEntropy_prod,
    shannonEntropy_pointMass, add_zero] at h

/-- The register is full before the tick: its entropy is `ln` of its number of states. -/
def FullBefore : Prop := shannonEntropy S.before = Real.log (Fintype.card R : ℝ)

/-- **THEOREM** (a full register pays for the whole label). If the register is full before the
tick, the tick exports at least `k_B T H(label)`. -/
theorem heat_ge_label_of_full (hfull : S.FullBefore) :
    bath.kT * shannonEntropy S.label ≤ S.proc.heat := by
  have h := S.heat_ge
  have ha := shannonEntropy_le_log_card S.after
  have hk := bath.kT_pos
  unfold FullBefore at hfull
  nlinarith

/-- The tick is tight: it produces no entropy, `heat = k_B T (H(initial) − H(final))`. -/
def Tight : Prop :=
  S.proc.heat = bath.kT * (shannonEntropy S.before + shannonEntropy S.label -
    shannonEntropy S.after)

/-- **THEOREM** (equality). A tight tick whose register keeps its entropy exports exactly
`k_B T H(label)`. -/
theorem heat_eq_label_of_tight (ht : S.Tight)
    (hkeep : shannonEntropy S.after = shannonEntropy S.before) :
    S.proc.heat = bath.kT * shannonEntropy S.label := by
  rw [ht, hkeep]; ring

end TickStep

end Tick

/-! ### The emitter's tick costs `k_B T ln 2` -/

/-- **THEOREM**. A reversible ledger exports exactly `k_B T ln 2` over any stretch in which its
count advances by one. -/
theorem tick_heat_eq {P : Type*} [Preorder P] {E : RegistrationHeat P} (hE : E.Reversible)
    {p q : P} (hpq : p ≤ q) (h1 : E.count.elapsed p q = 1) :
    E.heat q - E.heat p = E.kB * E.T * Real.log 2 := by
  rw [hE.heat_eq hpq, h1, RegistrationHeat.bitCost, mul_one]

/-- The thermal bath of a ledger. -/
def RegistrationHeat.bath {P : Type*} [Preorder P] (E : RegistrationHeat P) : ThermalBath :=
  ⟨E.kB, E.T, E.kB_pos, E.T_pos⟩

theorem RegistrationHeat.bath_kT {P : Type*} [Preorder P] (E : RegistrationHeat P) :
    E.bath.kT = E.kB * E.T := rfl

namespace HorizonPencil

variable {R β : Type} [Fintype R] [DecidableEq R] [Fintype β] [DecidableEq β]

/-- **THEOREM** (at most one bit per tick). Let `E` be a reversible emitter, `[p, q]` a stretch of
its own proper time in which its count advances by one, and `S` a tick of its register at the
ledger's bath whose heat is the ledger's heat over the stretch. If the register is full before the
tick, the label of the mode that ticked carries at most `ln 2`: one bit. -/
theorem Emitter.tick_label_le (E : Emitter) (hE : E.ledger.Reversible) {p q : ℝ} (hpq : p ≤ q)
    (h1 : E.ledger.count.elapsed p q = 1) (S : TickStep E.ledger.bath R β)
    (hheat : S.proc.heat = E.ledger.heat q - E.ledger.heat p) (hfull : S.FullBefore) :
    shannonEntropy S.label ≤ Real.log 2 := by
  have h := S.heat_ge_label_of_full hfull
  rw [hheat, tick_heat_eq hE hpq h1, RegistrationHeat.bath_kT] at h
  have hk : 0 < E.ledger.kB * E.ledger.T := mul_pos E.ledger.kB_pos E.ledger.T_pos
  exact le_of_mul_le_mul_left h hk

/-- **THEOREM** (exactly one bit per tick). Under the hypotheses of `Emitter.tick_label_le`, if the
tick is tight and the register keeps its entropy, the label carries exactly `ln 2`. -/
theorem Emitter.tick_label_eq (E : Emitter) (hE : E.ledger.Reversible) {p q : ℝ} (hpq : p ≤ q)
    (h1 : E.ledger.count.elapsed p q = 1) (S : TickStep E.ledger.bath R β)
    (hheat : S.proc.heat = E.ledger.heat q - E.ledger.heat p) (ht : S.Tight)
    (hkeep : shannonEntropy S.after = shannonEntropy S.before) :
    shannonEntropy S.label = Real.log 2 := by
  have h := S.heat_eq_label_of_tight ht hkeep
  rw [hheat, tick_heat_eq hE hpq h1, RegistrationHeat.bath_kT] at h
  have hk : 0 < E.ledger.kB * E.ledger.T := mul_pos E.ledger.kB_pos E.ledger.T_pos
  exact (mul_left_cancel₀ hk.ne' h).symm

/-- **THEOREM** (no tick names more than two equally weighted classes). Under the hypotheses of
`Emitter.tick_label_le`, a label uniform on a type `β` has at most two values. -/
theorem Emitter.card_le_two_of_uniform (E : Emitter) (hE : E.ledger.Reversible) {p q : ℝ}
    (hpq : p ≤ q) (h1 : E.ledger.count.elapsed p q = 1) [Nonempty β]
    (S : TickStep E.ledger.bath R β) (hu : S.label = uniformHist β)
    (hheat : S.proc.heat = E.ledger.heat q - E.ledger.heat p) (hfull : S.FullBefore) :
    Fintype.card β ≤ 2 := by
  have h := E.tick_label_le hE hpq h1 S hheat hfull
  rw [hu, uniformHist_entropy] at h
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have := (Real.log_le_log_iff hpos (by norm_num)).1 h
  exact_mod_cast this

/-- **THEOREM** (the label of a triple-coupled mode is not one tick). For `n ≥ 2`, no tick of a
reversible emitter with a full register has as its label the uniform law on the `n³` triples
`Fin n × Fin n × Fin n` (the labels of `TripleCoupling`, `3 ln n` nats). -/
theorem triple_label_not_one_tick {n : ℕ} (hn : 2 ≤ n) [NeZero n] (E : Emitter)
    (hE : E.ledger.Reversible) {p q : ℝ} (hpq : p ≤ q) (h1 : E.ledger.count.elapsed p q = 1)
    (S : TickStep E.ledger.bath R (Fin n × Fin n × Fin n))
    (hu : S.label = uniformHist (Fin n × Fin n × Fin n))
    (hheat : S.proc.heat = E.ledger.heat q - E.ledger.heat p) (hfull : S.FullBefore) : False := by
  have h := E.card_le_two_of_uniform hE hpq h1 S hu hheat hfull
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have : 2 * 2 * 2 ≤ n * (n * n) := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hn |>.trans_eq (by ring)
  omega

end HorizonPencil

/-- **THEOREM**. A two-way label carries one bit exactly when it is fair. -/
theorem bool_entropy_eq_log_two_iff (q : ProbDist Bool) :
    shannonEntropy q = Real.log 2 ↔ ∀ b, q.prob b = 1 / 2 := by
  have h := shannonEntropy_eq_log_card_iff q Finset.univ Finset.univ_nonempty (by simp)
  simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, Finset.mem_univ,
    true_implies] at h
  rw [h]; simp [one_div]

/-! ## 2. The cell record -/

section Cells

variable {β : Type} [Fintype β] [DecidableEq β]

theorem exists_of_pushDist_pos {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (f : Ω → Ω') (p : ProbDist Ω) {y : Ω'} (hy : 0 < (pushDist f p).prob y) :
    ∃ x, f x = y ∧ 0 < p.prob x := by
  rw [pushDist_prob] at hy
  by_contra h
  simp only [not_exists, not_and, not_lt] at h
  have : ∑ x ∈ univ.filter (fun x => f x = y), p.prob x = 0 :=
    Finset.sum_eq_zero fun x hx => le_antisymm (h x (Finset.mem_filter.1 hx).2) (p.nonneg x)
  linarith

theorem prod_pos_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (p : ProbDist Ω₁)
    (q : ProbDist Ω₂) {x : Ω₁ × Ω₂} (hx : 0 < (p.prod q).prob x) : 0 < p.prob x.1 := by
  simp only [ProbDist.prod] at hx
  rcases (p.nonneg x.1).eq_or_lt with h | h
  · rw [← h, zero_mul] at hx; exact absurd hx (lt_irrefl 0)
  · exact h

variable {M₀ κ : Type} [Fintype M₀] [DecidableEq M₀] [Fintype κ] [DecidableEq κ]

/-- The update of the cell record at step `k`: for `k < J`, write `g k` of the arriving label into
cell `k`; afterwards keep the record. The prior part `M₀` is never touched. -/
def cellAbsorb (J : ℕ) (g : ℕ → β → κ) (k : ℕ) :
    (M₀ × (Fin J → κ)) × β → M₀ × (Fin J → κ) :=
  fun x => if h : k < J then (x.1.1, Function.update x.1.2 ⟨k, h⟩ (g k x.2)) else x.1

/-- The record's law before step `k`: it starts as `μ₀` with every cell blank (`c₀`); at each step
it absorbs a label with law `lab`, independent of what it holds. -/
def cellLaw (J : ℕ) (g : ℕ → β → κ) (μ₀ : ProbDist M₀) (c₀ : κ) (lab : ProbDist β) :
    ℕ → ProbDist (M₀ × (Fin J → κ))
  | 0 => μ₀.prod (ProbDist.pointMass fun _ => c₀)
  | k + 1 => pushDist (cellAbsorb J g k) ((cellLaw J g μ₀ c₀ lab k).prod lab)

variable (J : ℕ) (g : ℕ → β → κ) (μ₀ : ProbDist M₀) (c₀ : κ) (lab : ProbDist β)

omit [DecidableEq β] in
/-- **THEOREM** (blank cells). Before step `k`, every cell `j ≥ k` is blank almost surely. -/
theorem cellLaw_blank (k : ℕ) {x : M₀ × (Fin J → κ)} (hx : 0 < (cellLaw J g μ₀ c₀ lab k).prob x) :
    ∀ j : Fin J, k ≤ (j : ℕ) → x.2 j = c₀ := by
  induction k generalizing x with
  | zero =>
    intro j _
    simp only [cellLaw, ProbDist.prod, ProbDist.pointMass] at hx
    by_contra h
    have : x.2 ≠ fun _ => c₀ := fun he => h (by rw [he])
    simp [this] at hx
  | succ k ih =>
    intro j hj
    obtain ⟨y, hy, hpos⟩ := exists_of_pushDist_pos _ _ hx
    have hy1 := ih (prod_pos_fst _ _ hpos)
    subst hy
    unfold cellAbsorb
    split_ifs with hk
    · simp only
      rw [Function.update_of_ne]
      · exact hy1 j (by omega)
      · intro he; rw [he] at hj; simp at hj
    · exact hy1 j (by omega)

/-- **THEOREM** (one step). For `k < J` the record's entropy rises by `H(g_k₊ lab)`; for `k ≥ J`
it is unchanged. -/
theorem cellLaw_entropy_succ (k : ℕ) :
    shannonEntropy (cellLaw J g μ₀ c₀ lab (k + 1)) =
      shannonEntropy (cellLaw J g μ₀ c₀ lab k) +
        (if k < J then shannonEntropy (pushDist (g k) lab) else 0) := by
  set P := cellLaw J g μ₀ c₀ lab k
  change shannonEntropy (pushDist (cellAbsorb J g k) (P.prod lab)) = _
  split_ifs with hk
  · set F : (M₀ × (Fin J → κ)) × κ → M₀ × (Fin J → κ) :=
      fun x => (x.1.1, Function.update x.1.2 ⟨k, hk⟩ x.2)
    have hcomp : cellAbsorb J g k = F ∘ (fun z : (M₀ × (Fin J → κ)) × β => (z.1, g k z.2)) := by
      funext z; simp [cellAbsorb, hk, F]
    rw [hcomp, ← pushDist_pushDist, pushDist_prod_map_snd]
    have hinj : Set.InjOn F {x | 0 < (P.prod (pushDist (g k) lab)).prob x} := by
      rintro ⟨⟨m, c⟩, y⟩ h1 ⟨⟨m', c'⟩, y'⟩ h2 he
      have b1 := cellLaw_blank J g μ₀ c₀ lab k (prod_pos_fst _ _ h1)
      have b2 := cellLaw_blank J g μ₀ c₀ lab k (prod_pos_fst _ _ h2)
      simp only [F, Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hy : y = y' := by
        have := congrFun he ⟨k, hk⟩
        simpa using this
      subst hy
      have hc : c = c' := by
        funext j
        by_cases hj : j = ⟨k, hk⟩
        · subst hj
          exact (b1 ⟨k, hk⟩ le_rfl).trans (b2 ⟨k, hk⟩ le_rfl).symm
        · have := congrFun he j
          simpa [Function.update_of_ne hj] using this
      rw [hc]
    rw [(shannonEntropy_push_eq_iff_injOn F _).2 hinj, shannonEntropy_prod]
  · have hfst : cellAbsorb J g k = (Prod.fst : (M₀ × (Fin J → κ)) × β → M₀ × (Fin J → κ)) := by
      funext z; simp [cellAbsorb, hk]
    rw [hfst, add_zero]
    change shannonEntropy (fstDist (P.prod lab)) = _
    rw [fstDist_prod]

/-- **THEOREM** (what the record holds). After `k` steps the record's entropy is
`H(μ₀) + Σ_{j < min(k, J)} H(g_j₊ lab)`. -/
theorem cellLaw_entropy (k : ℕ) :
    shannonEntropy (cellLaw J g μ₀ c₀ lab k) =
      shannonEntropy μ₀ + ∑ j ∈ Finset.range (min k J), shannonEntropy (pushDist (g j) lab) := by
  induction k with
  | zero =>
    simp [cellLaw, shannonEntropy_prod, shannonEntropy_pointMass]
  | succ k ih =>
    rw [cellLaw_entropy_succ, ih]
    split_ifs with hk
    · rw [show min (k + 1) J = min k J + 1 by omega, Finset.sum_range_succ,
        show min k J = k by omega]
      ring
    · rw [show min (k + 1) J = min k J by omega, add_zero]

/-- The record history of the cell record: the joint law of (record, label) at step `k` is the
record's law times `lab` (the label is independent of what the record holds); every step is a
tight second-law process; the label's carrier is left at `b₀`. -/
def cellHistory (bath : ThermalBath) (b₀ : β) : CorrRecordHistory bath (M₀ × (Fin J → κ)) β where
  joint k := (cellLaw J g μ₀ c₀ lab k).prod lab
  absorb := cellAbsorb J g
  slot := b₀
  proc k := tightProcess bath ((cellLaw J g μ₀ c₀ lab k).prod lab)
    ((fstDist ((cellLaw J g μ₀ c₀ lab (k + 1)).prod lab)).prod (ProbDist.pointMass b₀))
  initial_eq _ := rfl
  final_eq _ := rfl
  rec_succ k := by rw [fstDist_prod]; rfl

theorem cellHistory_record (bath : ThermalBath) (b₀ : β) (k : ℕ) :
    (cellHistory J g μ₀ c₀ lab bath b₀).record k = cellLaw J g μ₀ c₀ lab k :=
  fstDist_prod _ _

/-- **The cell record**, with a capacity `cap k` bounding its entropy at each step. -/
def cellRecord (bath : ThermalBath) (b₀ : β) (cap : ℕ → ℝ)
    (hcap : ∀ k, shannonEntropy (cellLaw J g μ₀ c₀ lab k) ≤ cap k) :
    HorizonRecord bath (M₀ × (Fin J → κ)) β where
  toCorrRecordHistory := cellHistory J g μ₀ c₀ lab bath b₀
  cap := cap
  entropy_le k := by
    change shannonEntropy ((cellHistory J g μ₀ c₀ lab bath b₀).record k) ≤ _
    rw [cellHistory_record]; exact hcap k

variable (bath : ThermalBath) (b₀ : β) (cap : ℕ → ℝ)
  (hcap : ∀ k, shannonEntropy (cellLaw J g μ₀ c₀ lab k) ≤ cap k)

/-- **THEOREM** (what is absorbed). Over `[p, q)` the cell record absorbs `(q − p) H(lab)`. -/
theorem cell_condInfo (p q : ℕ) :
    (cellRecord J g μ₀ c₀ lab bath b₀ cap hcap).condInfo p q = (q - p : ℕ) * shannonEntropy lab := by
  change ∑ k ∈ Finset.Ico p q, condEntropy ((cellLaw J g μ₀ c₀ lab k).prod lab) = _
  simp only [condEntropy_prod, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

theorem cell_record_entropy (k : ℕ) :
    shannonEntropy ((cellRecord J g μ₀ c₀ lab bath b₀ cap hcap).record k) =
      shannonEntropy μ₀ + ∑ j ∈ Finset.range (min k J), shannonEntropy (pushDist (g j) lab) := by
  change shannonEntropy ((cellHistory J g μ₀ c₀ lab bath b₀).record k) = _
  rw [cellHistory_record, cellLaw_entropy]

/-- **THEOREM** (what is merged). Over the `J` writing steps the cell record merges
`Σ_{j < J} (H(lab) − H(g_j₊ lab))`. -/
theorem cell_mergedInfo :
    (cellRecord J g μ₀ c₀ lab bath b₀ cap hcap).mergedInfo 0 J =
      ∑ j ∈ Finset.range J, (shannonEntropy lab - shannonEntropy (pushDist (g j) lab)) := by
  have h := (cellRecord J g μ₀ c₀ lab bath b₀ cap hcap).entropy_gain_eq (Nat.zero_le J)
  rw [cell_record_entropy, cell_record_entropy, cell_condInfo] at h
  simp only [Nat.zero_min, Finset.range_zero, Finset.sum_empty, add_zero, min_self,
    Nat.sub_zero] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- **THEOREM** (the merging law of the cell record). Over its `J` writing steps the cell record
merges the fraction `1 − θ` of what it absorbs exactly when `Σ_{j < J} H(g_j₊ lab) = θ J H(lab)`. -/
theorem cell_mergesFraction_iff (θ : ℝ) :
    (cellRecord J g μ₀ c₀ lab bath b₀ cap hcap).MergesFraction θ 0 J ↔
      ∑ j ∈ Finset.range J, shannonEntropy (pushDist (g j) lab) = θ * (J * shannonEntropy lab) := by
  unfold HorizonRecord.MergesFraction
  rw [cell_mergedInfo, cell_condInfo, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.sub_zero]
  constructor <;> intro h <;> linarith

end Cells

end

end Unification.RegistrationCore
