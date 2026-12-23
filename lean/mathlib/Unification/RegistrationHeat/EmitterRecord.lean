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
choice of the write map, not a consequence of the emitter model.
On one pencil both branches are inhabited by the count record: one bit of capacity per arriving
tick gives branch D's identity (`countRecordTick_branchD`), one per written cell gives branch S
(`countRecordCell_branchS`).

**§5 The cross-section's capacity.** For a record saturated at the start whose cross-section
gains `W` registrars while its crossers lose `ℓ` ticks each (bits `= W ℓ`): the balance holds
exactly when `ℓ = 1` (`balance_iff_one_tick`); saturation at the end needs `θ ℓ = 1`
(`saturated_iff_theta_ell`); the record can keep at most the fraction `1/ℓ`
(`theta_le_inv_ell`). With one registrar gained per crossing emitter (`GainsCrossers`) the
per-emitter loss cannot be covariant on a null ray with nonzero bits (`gainsCrossers_not_covariant`).

**§6 The bath.** If the record's bath is at `k_B T = T_U` (a **NAMED HYPOTHESIS**, the argument
`hT`), the record exports at least `(1 − θ) δQ` on the pencil (`pencil_heat_ge_flux`). Nothing in
the model places the bath.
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

omit [DecidableEq β] in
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

omit [DecidableEq β] in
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

/-! ## 3. Tick labels -/

section Ticks

/-- **THEOREM**. A block of `B` fair ticks, equally weighted, carries `B ln 2`. -/
theorem tickBlock_entropy (B : ℕ) :
    shannonEntropy (uniformHist (Fin B → Bool)) = B * Real.log 2 := by
  rw [uniformHist_entropy]
  simp [Fintype.card_bool, Real.log_pow]

/-- **THEOREM**. The label `uniformHist (Fin B → Bool)` is `B` independent fair two-way labels:
its law is the product of fair bits, `2^{−B}` on every block. -/
theorem tickBlock_prob (B : ℕ) (x : Fin B → Bool) :
    (uniformHist (Fin B → Bool)).prob x = (1 / 2 : ℝ) ^ B := by
  simp [uniformHist, ProbDist.uniformOn, Fintype.card_bool]

end Ticks

/-! ## 4. The two accountings -/

section Accountings

variable {M₀ : Type} [Fintype M₀] [DecidableEq M₀]

/-- **Count accounting.** One fair tick per history, `a + b` histories; the cells of the first `a`
are written, the rest are left blank (their tick is merged). -/
def countWrite (a : ℕ) : ℕ → Bool → Bool := fun j x => if j < a then x else false

theorem countWrite_entropy (a j : ℕ) :
    shannonEntropy (pushDist (countWrite a j) (uniformHist Bool)) =
      if j < a then Real.log 2 else 0 := by
  unfold countWrite
  split_ifs with h
  · rw [pushDist_id', uniformHist_entropy]; simp
  · rw [pushDist_const, shannonEntropy_pointMass]

theorem sum_range_ite_lt (m a : ℕ) (c : ℝ) :
    ∑ j ∈ Finset.range m, (if j < a then c else 0) = (min m a : ℕ) * c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [show min (m + 1) a = min m a + 1 by omega]; push_cast; ring
    · rw [show min (m + 1) a = min m a by omega]; ring

/-- **THEOREM** (what the count record holds). After `k` ticks it holds `H(μ₀) + min(k, a) ln 2`. -/
theorem countLaw_entropy (a b : ℕ) (μ₀ : ProbDist M₀) (k : ℕ) :
    shannonEntropy (cellLaw (a + b) (countWrite a) μ₀ false (uniformHist Bool) k) =
      shannonEntropy μ₀ + (min k a : ℕ) * Real.log 2 := by
  rw [cellLaw_entropy]
  simp_rw [countWrite_entropy]
  rw [sum_range_ite_lt, show min (min k (a + b)) a = min k a by omega]

/-- **THEOREM** (count accounting: `θ = a/(a + b)`). The count record of `a + b` fair ticks with
`a` written merges the fraction `b/(a + b)` of what it absorbs, whatever its capacity. With
`a = R(n)` and `a + b = n³`: `θ = R(n)/n³`. -/
theorem countRecord_fraction (a b : ℕ) (hab : 0 < a + b) (μ₀ : ProbDist M₀) (bath : ThermalBath)
    (cap : ℕ → ℝ)
    (hcap : ∀ k, shannonEntropy (cellLaw (a + b) (countWrite a) μ₀ false (uniformHist Bool) k) ≤
      cap k) :
    (cellRecord (a + b) (countWrite a) μ₀ false (uniformHist Bool) bath false cap hcap).MergesFraction
      ((a : ℝ) / (a + b)) 0 (a + b) := by
  rw [cell_mergesFraction_iff]
  simp_rw [countWrite_entropy]
  rw [sum_range_ite_lt, uniformHist_entropy]
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  rw [show min (a + b) a = a by omega]
  have : ((a : ℝ) + b) ≠ 0 := by exact_mod_cast hab.ne'
  push_cast
  field_simp

/-- **THEOREM** (information accounting: `θ = H(f₊ U)/H(U)`). Each step absorbs one equally
weighted history `x` of a type `Hh` (for instance a block of ticks `Fin B → Bool`) and writes its
class `f x`. Over `J` steps the record merges the fraction `1 − H(f₊ U)/H(U)` of what it
absorbs. -/
theorem infoRecord_fraction {Hh κ : Type} [Fintype Hh] [DecidableEq Hh] [Nonempty Hh] [Fintype κ]
    [DecidableEq κ] (f : Hh → κ) (c₀ : κ) (h₀ : Hh) (J : ℕ) (μ₀ : ProbDist M₀)
    (bath : ThermalBath) (cap : ℕ → ℝ)
    (hcap : ∀ k, shannonEntropy (cellLaw J (fun _ => f) μ₀ c₀ (uniformHist Hh) k) ≤ cap k)
    (hU : shannonEntropy (uniformHist Hh) ≠ 0) :
    (cellRecord J (fun _ => f) μ₀ c₀ (uniformHist Hh) bath h₀ cap hcap).MergesFraction
      (shannonEntropy (pushDist f (uniformHist Hh)) / shannonEntropy (uniformHist Hh)) 0 J := by
  rw [cell_mergesFraction_iff, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

open MergingRecord in
/-- **THEOREM** (information accounting, uniform classes). If every written class merges `T`
histories and `r` classes are written (`r T ≥ 2`), the stored fraction is `ln r / ln (r T)`
(`storedFraction r T`): at the power law `w/3`, `3/4` at `w = 9/4` (`fraction_power`); with the
library's `R(n)` cells of `n³` histories it is `ln R(n)/ln n³`, which tends to `3/4`
given `TimeFromCancellation.MatMulExponent (9 / 4)` (`rankFraction_tendsto`). -/
theorem infoRecord_fraction_uniform {Hh κ : Type} [Fintype Hh] [DecidableEq Hh] [Nonempty Hh]
    [Fintype κ] [DecidableEq κ] {f : Hh → κ} {T : ℕ} (hT : ∀ c ∈ written f, (fibre f c).card = T)
    (c₀ : κ) (h₀ : Hh) (J : ℕ) (μ₀ : ProbDist M₀) (bath : ThermalBath) (cap : ℕ → ℝ)
    (hcap : ∀ k, shannonEntropy (cellLaw J (fun _ => f) μ₀ c₀ (uniformHist Hh) k) ≤ cap k)
    (hU : 2 ≤ Fintype.card Hh) :
    (cellRecord J (fun _ => f) μ₀ c₀ (uniformHist Hh) bath h₀ cap hcap).MergesFraction
      (storedFraction (registrations f) T) 0 J := by
  have hne : shannonEntropy (uniformHist Hh) ≠ 0 := by
    rw [uniformHist_entropy]
    exact (Real.log_pos (by exact_mod_cast hU)).ne'
  have h := infoRecord_fraction f c₀ h₀ J μ₀ bath cap hcap hne
  obtain ⟨h1, -⟩ := push_uniformHist_uniform hT
  have hcard : (Fintype.card Hh : ℝ) = registrations f * T := by
    exact_mod_cast card_eq_registrations_mul hT
  rw [h1, uniformHist_entropy, hcard] at h
  exact h


/-! ### Both capacities on the count record -/

section CountCapacities

variable (a b : ℕ) (μ₀ : ProbDist M₀) (bath : ThermalBath)

/-- Capacity of one bit per arriving tick (one cell per tick, written or blank). -/
def capPerTick : ℕ → ℝ := fun k => shannonEntropy μ₀ + (min k (a + b) : ℕ) * Real.log 2

/-- Capacity of one bit per written cell. -/
def capPerCell : ℕ → ℝ := fun k => shannonEntropy μ₀ + (min k a : ℕ) * Real.log 2

theorem capPerTick_ge (k : ℕ) :
    shannonEntropy (cellLaw (a + b) (countWrite a) μ₀ false (uniformHist Bool) k) ≤
      capPerTick a b μ₀ k := by
  rw [countLaw_entropy]; unfold capPerTick
  have : ((min k a : ℕ) : ℝ) ≤ (min k (a + b) : ℕ) := by exact_mod_cast (by omega)
  nlinarith [Real.log_pos one_lt_two]

theorem capPerCell_eq (k : ℕ) :
    shannonEntropy (cellLaw (a + b) (countWrite a) μ₀ false (uniformHist Bool) k) =
      capPerCell a μ₀ k := countLaw_entropy a b μ₀ k

/-- The count record with one bit of capacity per arriving tick. -/
def countRecordTick : HorizonRecord bath (M₀ × (Fin (a + b) → Bool)) Bool :=
  cellRecord (a + b) (countWrite a) μ₀ false (uniformHist Bool) bath false (capPerTick a b μ₀)
    (capPerTick_ge a b μ₀)

/-- The count record with one bit of capacity per written cell. -/
def countRecordCell : HorizonRecord bath (M₀ × (Fin (a + b) → Bool)) Bool :=
  cellRecord (a + b) (countWrite a) μ₀ false (uniformHist Bool) bath false (capPerCell a μ₀)
    (fun k => (capPerCell_eq a b μ₀ k).le)

theorem countRecordTick_condInfo :
    (countRecordTick a b μ₀ bath).condInfo 0 (a + b) = (a + b : ℕ) * Real.log 2 := by
  unfold countRecordTick
  rw [cell_condInfo, uniformHist_entropy, Nat.sub_zero]; simp

/-- **THEOREM** (capacity per tick: branch D on one pencil). The count record with one bit of
capacity per arriving tick is saturated at the start, its capacity grows by exactly what it
absorbs, `(a + b) ln 2`, it ends short of capacity by `b ln 2`, and that is exactly what it
merged. -/
theorem countRecordTick_branchD :
    (countRecordTick a b μ₀ bath).Saturated 0 ∧
      (countRecordTick a b μ₀ bath).cap (a + b) - (countRecordTick a b μ₀ bath).cap 0 =
        (countRecordTick a b μ₀ bath).condInfo 0 (a + b) ∧
      (countRecordTick a b μ₀ bath).deficit (a + b) = b * Real.log 2 ∧
      (countRecordTick a b μ₀ bath).mergedInfo 0 (a + b) = b * Real.log 2 := by
  have he : ∀ k, shannonEntropy ((countRecordTick a b μ₀ bath).record k) =
      shannonEntropy μ₀ + (min k a : ℕ) * Real.log 2 := fun k => by
    unfold countRecordTick; rw [cell_record_entropy, ← cellLaw_entropy, countLaw_entropy]
  have hc : ∀ k, (countRecordTick a b μ₀ bath).cap k = capPerTick a b μ₀ k := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold HorizonRecord.Saturated; rw [he, hc]; simp [capPerTick]
  · rw [hc, hc, countRecordTick_condInfo]; simp [capPerTick]
  · unfold HorizonRecord.deficit; rw [he, hc]; unfold capPerTick
    rw [show min (a + b) (a + b) = a + b by omega, show min (a + b) a = a by omega]; push_cast; ring
  · have h := (countRecordTick a b μ₀ bath).entropy_gain_eq (Nat.zero_le (a + b))
    rw [he, he, countRecordTick_condInfo] at h
    rw [show min (a + b) a = a by omega] at h
    simp at h; push_cast at h; linarith

/-- **THEOREM** (capacity per written cell: branch S on one pencil). The count record with one
bit of capacity per written cell is saturated at every step, and its capacity grows by `a ln 2`,
the fraction `a/(a + b)` of what it absorbs. -/
theorem countRecordCell_branchS :
    (∀ k, (countRecordCell a b μ₀ bath).Saturated k) ∧
      (countRecordCell a b μ₀ bath).cap (a + b) - (countRecordCell a b μ₀ bath).cap 0 =
        a * Real.log 2 := by
  refine ⟨fun k => ?_, ?_⟩
  · unfold HorizonRecord.Saturated countRecordCell
    rw [cell_record_entropy, ← cellLaw_entropy]; exact capPerCell_eq a b μ₀ k
  · change capPerCell a μ₀ (a + b) - capPerCell a μ₀ 0 = _
    unfold capPerCell; rw [show min (a + b) a = a by omega]; simp

end CountCapacities

end Accountings

end

end Unification.RegistrationCore

/-! ## 5. On a horizon pencil -/

namespace Unification.RegistrationCore.HorizonPencil

open Landauer Jacobson Matrix

noncomputable section

variable {d : ℕ} {H : HorizonGeometry d} {ι : Type*}

/-- **THEOREM** (`labels_are_lost` for one pencil, exactly). Let a pencil's record be a cell record
whose `J` labels are blocks of `B` fair ticks. It absorbs `ln 2 ×` the pencil's lost bits exactly
when the pencil loses `J B` ticks. -/
theorem tick_labels_are_lost_iff {M₀ κ : Type} [Fintype M₀] [DecidableEq M₀] [Fintype κ]
    [DecidableEq κ] (L : LostRegistrars H ι) (k : Fin d → ℝ) (B J : ℕ) (g : ℕ → (Fin B → Bool) → κ)
    (μ₀ : ProbDist M₀) (c₀ : κ) (bath : ThermalBath) (b₀ : Fin B → Bool) (cap : ℕ → ℝ)
    (hcap : ∀ k, shannonEntropy (cellLaw J g μ₀ c₀ (uniformHist (Fin B → Bool)) k) ≤ cap k) :
    (cellRecord J g μ₀ c₀ (uniformHist (Fin B → Bool)) bath b₀ cap hcap).condInfo 0 J =
        Real.log 2 * L.bits k ↔ L.bits k = (J * B : ℕ) := by
  rw [cell_condInfo, tickBlock_entropy, Nat.sub_zero]
  have hl := (Real.log_pos one_lt_two).ne'
  push_cast
  constructor
  · intro h; apply mul_left_cancel₀ hl; linarith
  · intro h; rw [h]; ring

/-- **THEOREM** (the nearest statement for a real count). If the pencil loses `bits ≥ 0` ticks,
not necessarily a whole number, the cell record of its `⌊bits⌋` whole fair ticks absorbs at most
`ln 2 · bits`, and falls short of it by less than one bit. -/
theorem floor_tick_labels {M₀ κ : Type} [Fintype M₀] [DecidableEq M₀] [Fintype κ] [DecidableEq κ]
    (L : LostRegistrars H ι) (k : Fin d → ℝ) (g : ℕ → (Fin 1 → Bool) → κ) (μ₀ : ProbDist M₀)
    (c₀ : κ) (bath : ThermalBath) (b₀ : Fin 1 → Bool) (cap : ℕ → ℝ)
    (hcap : ∀ j, shannonEntropy (cellLaw ⌊L.bits k⌋₊ g μ₀ c₀ (uniformHist (Fin 1 → Bool)) j) ≤
      cap j) :
    let I := (cellRecord ⌊L.bits k⌋₊ g μ₀ c₀ (uniformHist (Fin 1 → Bool)) bath b₀ cap hcap).condInfo
      0 ⌊L.bits k⌋₊
    I ≤ Real.log 2 * L.bits k ∧ Real.log 2 * L.bits k < I + Real.log 2 := by
  intro I
  have hI : I = (⌊L.bits k⌋₊ : ℝ) * Real.log 2 := by
    simp only [I]; rw [cell_condInfo, tickBlock_entropy, Nat.sub_zero]; push_cast; ring
  have hl := Real.log_pos one_lt_two
  have h0 := L.bits_nonneg k
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one (L.bits k)
  rw [hI]
  constructor <;> nlinarith

/-- **THEOREM** (obstruction: tick records cannot sit on every null pencil). With reversible
emitters and the named flux identification, if on every null generator the horizon record absorbs
a whole number of bits (`N ln 2`, as every record of whole fair ticks does, `cell_condInfo`,
`tickBlock_entropy`), then no null pencil loses a bit. -/
theorem tick_records_vanish {L : LostRegistrars H ι} {C : CrossSection H} (Hc : HorizonCut L C)
    (hR : L.Reversible)
    (hticks : ∀ k, IsNull k → ∃ N : ℕ,
      (Hc.pencil k).hist.condInfo (Hc.pencil k).p (Hc.pencil k).q = N * Real.log 2) :
    ∀ k, IsNull k → L.bits k = 0 := by
  refine Hc.bits_eq_zero_of_log_nat hR fun k hk => ?_
  obtain ⟨N, hN⟩ := hticks k hk
  exact ⟨2 ^ N, by rw [hN]; push_cast; rw [Real.log_pow]⟩

/-! ### The cross-section's capacity -/

namespace HorizonCut

variable {L : LostRegistrars H ι} {C : CrossSection H} {Hc : HorizonCut L C}

/-- **THEOREM** (the end deficit, exactly). Under the merging law, with the record saturated at
the start, the record of a null pencil ends short of its capacity by
`ln 2 (gained − θ · bits)`. -/
theorem deficitStop_eq {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) :
    Hc.deficitStop k = Real.log 2 * (C.gained k - θ k * L.bits k) := by
  have h := (Hc.pencil k).hist.growth_sub_info_eq (Hc.pencil k).hpq
  rw [Hc.growth_eq hk, Hc.labels_are_lost k hk, ← C.gained_eq hk] at h
  have hm := merged_eq hθ hk
  unfold HorizonCut.merged at hm
  have hd0 : (Hc.pencil k).hist.deficit (Hc.pencil k).p = 0 :=
    ((Hc.pencil k).hist.saturated_iff _).1 hs
  unfold deficitStop
  rw [hd0, hm] at h
  linarith

/-- **THEOREM**. Under the merging law, saturated at the start: `θ · bits ≤ gained`. A record
cannot keep more than its cross-section's new capacity. -/
theorem theta_bits_le_gained {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) : θ k * L.bits k ≤ C.gained k := by
  have h := deficitStop_eq hθ hk hs
  have h0 := (Hc.pencil k).hist.deficit_nonneg (Hc.pencil k).q
  unfold deficitStop at h
  have hl := Real.log_pos one_lt_two
  nlinarith

/-- **THEOREM** (the balance with `ℓ` ticks per gained registrar). If the cross-section gains `W > 0`
registrars on the pencil of `k` and the pencil's lost bits are `W ℓ` (each gained registrar standing
for `ℓ` lost ticks), the balance holds there exactly when `ℓ = 1`. -/
theorem balance_iff_one_tick {k : Fin d → ℝ} {W ℓ : ℝ} (hW : 0 < W) (hg : C.gained k = W)
    (hb : L.bits k = W * ℓ) : L.bits k = C.gained k ↔ ℓ = 1 := by
  rw [hg, hb]
  constructor
  · intro h; field_simp at h; linarith [h]
  · intro h; rw [h, mul_one]

/-- **THEOREM** (saturation with `ℓ` ticks per gained registrar). Under the merging law, saturated
at the start, with `W > 0` registrars gained and bits `W ℓ`: the record is saturated at the end
exactly when `θ ℓ = 1`. -/
theorem saturated_iff_theta_ell {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) {W ℓ : ℝ} (hW : 0 < W) (hg : C.gained k = W)
    (hb : L.bits k = W * ℓ) : Hc.SaturatedStop k ↔ θ k * ℓ = 1 := by
  have h := deficitStop_eq hθ hk hs
  rw [hg, hb] at h
  unfold SaturatedStop
  rw [HorizonRecord.saturated_iff]
  change Hc.deficitStop k = 0 ↔ _
  rw [h]
  have hl := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h0
    have : W - θ k * (W * ℓ) = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 hl
      · exact h1
    have : W * (1 - θ k * ℓ) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith
  · intro h1
    have : W - θ k * (W * ℓ) = 0 := by
      have : θ k * (W * ℓ) = W * (θ k * ℓ) := by ring
      rw [this, h1, mul_one, sub_self]
    rw [this, mul_zero]

/-- **THEOREM** (the stored fraction is at most one per tick). Under the merging law, saturated at
the start, with `W > 0` registrars gained and bits `W ℓ`: `θ ℓ ≤ 1`. -/
theorem theta_le_inv_ell {θ : (Fin d → ℝ) → ℝ} (hθ : Hc.MergingLaw θ) {k : Fin d → ℝ}
    (hk : IsNull k) (hs : Hc.SaturatedStart k) {W ℓ : ℝ} (hW : 0 < W) (hg : C.gained k = W)
    (hb : L.bits k = W * ℓ) : θ k * ℓ ≤ 1 := by
  have h := theta_bits_le_gained hθ hk hs
  rw [hg, hb] at h
  have : W * (θ k * ℓ) ≤ W * 1 := by nlinarith
  exact le_of_mul_le_mul_left this hW

end HorizonCut

/-- **NAMED HYPOTHESIS** (`GainsCrossers`, the lattice-cut reading of `cutFamily`): on every null
generator the registrars the cross-section gains are the crossing emitters, counted with weights
`W k`, and each loses `b k` ticks over the pencil, so that `bits = W b`. -/
def GainsCrossers (L : LostRegistrars H ι) (C : CrossSection H) (W b : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ k, IsNull k → C.gained k = W k ∧ L.bits k = W k * b k

/-- **THEOREM** (obstruction: gained crossers with covariant clocks). With reversible emitters and
the flux identification, if the cross-section gains the crossing emitters (`GainsCrossers`) and
each emitter's loss is covariant, `b (t k) = |t| b k`, then no null pencil loses a bit. The
geometry makes `W = σ δA` scale as `t²`, the heat law makes `bits` scale as `t²`, and `W b` would
scale as `|t|³`. -/
theorem gainsCrossers_not_covariant {L : LostRegistrars H ι} {C : CrossSection H}
    {W b : (Fin d → ℝ) → ℝ} (hR : L.Reversible) (hG : GainsCrossers L C W b)
    (hcov : ∀ k, IsNull k → ∀ t : ℝ, t ≠ 0 → b (t • k) = |t| * b k) :
    ∀ k, IsNull k → L.bits k = 0 := by
  intro k hk
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  obtain ⟨hk2, hδ⟩ := deltaA_smul H hk h2
  have hb2 := L.bits_smul hR hk h2
  obtain ⟨hg1, hb1⟩ := hG k hk
  obtain ⟨hg2, hb2'⟩ := hG _ hk2
  have hW2 : W ((2 : ℝ) • k) = 4 * W k := by
    rw [← hg2, ← hg1, C.gained_eq hk2, C.gained_eq hk, hδ]; ring
  rw [hb2', hW2, hcov k hk 2 h2, hb1] at hb2
  rw [hb1]
  have : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [this] at hb2
  nlinarith

/-! ### The bath -/

/-- **THEOREM** (the merged heat on one pencil). Let a record on the pencil of a null `k` absorb
`ln 2 × bits` (`labels_are_lost` at `k`) and merge the fraction `1 − θ` of it, and let its bath be
at `k_B T = T_U`. With reversible emitters and the flux identification, it exports at least
`(1 − θ) δQ`. -/
theorem pencil_heat_ge_flux {R β : Type*} [Fintype R] [DecidableEq R] [Fintype β] [DecidableEq β]
    {bath : ThermalBath} (L : LostRegistrars H ι) (hR : L.Reversible) {k : Fin d → ℝ}
    (hk : IsNull k) (Hr : HorizonRecord bath R β) {p q : ℕ} {θ : ℝ}
    (hlab : Hr.condInfo p q = Real.log 2 * L.bits k) (hθ : Hr.MergesFraction θ p q)
    (hT : bath.kT = H.TU) : (1 - θ) * H.deltaQ k ≤ Hr.heat p q := by
  have h := Hr.heat_ge_merged p q
  unfold HorizonRecord.MergesFraction at hθ
  rw [hθ, hlab, hT] at h
  rw [L.heat_law hR k hk]
  linarith

end

end Unification.RegistrationCore.HorizonPencil

#print axioms Unification.RegistrationCore.TickStep.heat_ge
#print axioms Unification.RegistrationCore.TickStep.heat_ge_label_of_full
#print axioms Unification.RegistrationCore.TickStep.heat_eq_label_of_tight
#print axioms Unification.RegistrationCore.tick_heat_eq
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.tick_label_le
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.tick_label_eq
#print axioms Unification.RegistrationCore.HorizonPencil.Emitter.card_le_two_of_uniform
#print axioms Unification.RegistrationCore.HorizonPencil.triple_label_not_one_tick
#print axioms Unification.RegistrationCore.bool_entropy_eq_log_two_iff
#print axioms Unification.RegistrationCore.cellLaw_blank
#print axioms Unification.RegistrationCore.cellLaw_entropy_succ
#print axioms Unification.RegistrationCore.cellLaw_entropy
#print axioms Unification.RegistrationCore.cell_condInfo
#print axioms Unification.RegistrationCore.cell_record_entropy
#print axioms Unification.RegistrationCore.cell_mergedInfo
#print axioms Unification.RegistrationCore.cell_mergesFraction_iff
#print axioms Unification.RegistrationCore.tickBlock_entropy
#print axioms Unification.RegistrationCore.tickBlock_prob
#print axioms Unification.RegistrationCore.countLaw_entropy
#print axioms Unification.RegistrationCore.countRecord_fraction
#print axioms Unification.RegistrationCore.infoRecord_fraction
#print axioms Unification.RegistrationCore.infoRecord_fraction_uniform
#print axioms Unification.RegistrationCore.countRecordTick_condInfo
#print axioms Unification.RegistrationCore.countRecordTick_branchD
#print axioms Unification.RegistrationCore.countRecordCell_branchS
#print axioms Unification.RegistrationCore.HorizonPencil.tick_labels_are_lost_iff
#print axioms Unification.RegistrationCore.HorizonPencil.floor_tick_labels
#print axioms Unification.RegistrationCore.HorizonPencil.tick_records_vanish
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.deficitStop_eq
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.theta_bits_le_gained
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.balance_iff_one_tick
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.saturated_iff_theta_ell
#print axioms Unification.RegistrationCore.HorizonPencil.HorizonCut.theta_le_inv_ell
#print axioms Unification.RegistrationCore.HorizonPencil.gainsCrossers_not_covariant
#print axioms Unification.RegistrationCore.HorizonPencil.pencil_heat_ge_flux
