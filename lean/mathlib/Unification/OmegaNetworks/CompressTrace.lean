-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.CompressExpense

/-!
# Installing a sequence of encoded tensor expansions

Each encoded bit at initialization depends on at most one exterior bit.
The intermediate representations can change between steps. The construction
unites their dictionaries and bounds the cost of the entire sequence.
-/

namespace Unification.OmegaNetworks.Compression.Assembly

universe v

theorem Finishes.widen {F : Type} [Field F] {x y : Wire} {X : Snapshot.{v} F x y}
    {u s : ℕ} {L : Set (Table F)}
    (h : Finishes F u L X s) {v : ℕ} {T : Set (Table F)}
    (hu : u ≤ v) (hL : L ⊆ T) : Finishes F v T X s :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen hu hL, he⟩
end Unification.OmegaNetworks.Compression.Assembly

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds
open Assembly

variable {F : Type} [Field F] {x y : Wire}

/-- A snapshot whose initial encoding has at most one input per bit. -/
structure Encoded (F : Type) [Field F] (x y : Wire) where
  snapshot : Snapshot.{1} F x y
  projected : ∀ i, Install.Depends (snapshot.port.code ∘
    (fun p => snapshot.encode i p.1 p.2) ∘ (bits (.pair x y)).symm) 1

namespace Encoded

theorem start (E : Encoded F x y) {u : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (i : E.snapshot.state) :
    Map F u L (.wire (.pair x y)) E.snapshot.port (fun p => E.snapshot.encode i p.1 p.2)
      (4 * (wd x + wd y + 34 * E.snapshot.port.width)) := by
  apply Map.circuit hu
  have h := (E.projected i).bnet F
  rw [card_slots] at h
  exact h

theorem installation {k : Val x → Val y → F} {d u n m : ℕ} {L : Finset (Table F)}
    (R Q : Encoded F (copies x d) (copies y d)) (i : R.snapshot.state)
    (z : F) (h : (fun x y => z * R.snapshot.eval i x y) = power k d) (hu : 3 ≤ u)
    (run : Transforms F u L R.snapshot Q.snapshot n)
    (stop : Finishes F u L Q.snapshot m) :
    ∃ I : Installation k d, I.labels = L ∧ I.u = u ∧
      I.cost ≤ 140 * (R.snapshot.port.width + d * (wd x + wd y)) + n + m + 1 := by
  let v := 4 * (wd (copies x d) + wd (copies y d) + 34 * R.snapshot.port.width)
  let A : Installation k d :=
    ⟨u, hu, L, R.snapshot, Q.snapshot, i, z, h, v, n, m, R.start hu i, run, stop⟩
  refine ⟨A, rfl, rfl, ?_⟩
  change v + (n + m) + 4 * (d * wd y) + 1 ≤ 140 * (R.snapshot.port.width + d * (wd x + wd y)) + n + m + 1
  simp only [v, wd_copies, mul_add]
  omega

end Encoded
end Unification.OmegaNetworks.Compression.Rounds
end

/-!
# Accounting for a sequence of encoded rounds

Each round carries its own finite dictionary. Their union suffices for
the entire sequence, and the network cost is the sum of the round costs.
The initialization and terminal contraction are paid separately.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression
open Assembly Finset
open scoped Classical

namespace Assembly.Transforms
universe v
variable {F : Type} [Field F] {x y : Wire}

/-- Compose a nonempty sequence, with one arity ceiling for the whole
sequence. No copy of the intermediate wires is charged at composition. -/
theorem sequence (X : ℕ → Snapshot.{v} F x y) (keys : ℕ → Finset (Table F))
    (cost : ℕ → ℕ) {cap n : ℕ} (hn : 0 < n)
    (step : ∀ i < n, Transforms F cap (keys i) (X i) (X (i + 1)) (cost i)) :
    Transforms F cap (↑((range n).biUnion keys) : Set (Table F))
      (X 0) (X n) (∑ i ∈ range n, cost i) := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ, range_add_one, biUnion_insert]
    have last := (step n (by omega)).widen le_rfl
      (show (↑(keys n) : Set (Table F)) ⊆ ↑(keys n ∪ (range n).biUnion keys) from
        fun t ht => mem_union_left _ ht)
    by_cases hz : n = 0
    · subst n
      simpa using last
    · have first := (ih (Nat.pos_of_ne_zero hz) (fun i hi => step i (by omega))).widen le_rfl
        (show (↑((range n).biUnion keys) : Set (Table F)) ⊆ ↑(keys n ∪ (range n).biUnion keys) from
          fun t ht => mem_union_right _ ht)
      exact first.comp last

end Assembly.Transforms

namespace Rounds
variable {F : Type} [Field F] {x y : Wire}

/-- Install the rounds between initialization and the terminal evaluator,
keeping the original exact tensor power and accounting for every label. -/
theorem Encoded.install_sequence {k : Val x → Val y → F} {d cap j m : ℕ}
    (P : ℕ → Encoded F (copies x d) (copies y d))
    (keys : ℕ → Finset (Table F)) (endKeys : Finset (Table F))
    (cost : ℕ → ℕ) (hj : 0 < j) (hu : 3 ≤ cap)
    (i : (P 0).snapshot.state) (scalar : F)
    (exactPower : (fun a b => scalar * (P 0).snapshot.eval i a b) = power k d)
    (step : ∀ l < j, Transforms F cap (keys l) (P l).snapshot (P (l + 1)).snapshot (cost l))
    (finish : Finishes F cap endKeys (P j).snapshot m) :
    ∃ I : Installation k d, I.u = cap ∧
      I.labels = (range j).biUnion keys ∪ endKeys ∧
      I.labels.card ≤ (∑ l ∈ range j, (keys l).card) + endKeys.card ∧
      I.cost ≤ 140 * ((P 0).snapshot.port.width + d * (wd x + wd y)) +
        (∑ l ∈ range j, cost l) + m + 1 := by
  classical
  let L := (range j).biUnion keys ∪ endKeys
  have run := (Transforms.sequence (fun l => (P l).snapshot) keys cost hj step).widen le_rfl
    (show (↑((range j).biUnion keys) : Set (Table F)) ⊆ ↑L from fun t ht => mem_union_left _ ht)
  have stop := finish.widen (v := cap) (T := (↑L : Set (Table F))) le_rfl
    (fun t ht => mem_union_right _ ht)
  obtain ⟨I, hL, hU, hcost⟩ := (P 0).installation (P j) i scalar exactPower hu run stop
  refine ⟨I, hU, hL, ?_, hcost⟩
  rw [hL]
  exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)

end Rounds
end Unification.OmegaNetworks.Compression
end

/-!
# Iteration of bounded round constructions

Each step may choose the next representation and its tables from the
current representation. This packages those choices into one
installation, with the cost and vocabulary bounded by the given sums.
-/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Encoded

open Assembly Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

private theorem choose_rounds {cap j : ℕ} (P : Encoded F x y)
    (good : ℕ → Encoded F x y → Prop) (start : good 0 P)
    (cost limit : ℕ → ℕ)
    (next : ∀ i < j, ∀ Q : Encoded F x y, good i Q →
      ∃ (R : Encoded F x y) (L : Finset (Table F)), good (i + 1) R ∧ L.card ≤ limit i ∧
        Transforms F cap L Q.snapshot R.snapshot (cost i)) :
    ∃ (R : ℕ → Encoded F x y) (keys : ℕ → Finset (Table F)), R 0 = P ∧
      (∀ i ≤ j, good i (R i)) ∧
      ∀ i < j, (keys i).card ≤ limit i ∧
        Transforms F cap (keys i) (R i).snapshot (R (i + 1)).snapshot (cost i) := by
  induction j with
  | zero =>
    exact ⟨fun _ => P, fun _ => ∅, rfl, fun i hi => (Nat.eq_zero_of_le_zero hi) ▸ start,
      fun i hi => by omega⟩
  | succ j ih =>
    obtain ⟨R, keys, hzero, hgood, hstep⟩ := ih (fun i hi => next i (Nat.lt_succ_of_lt hi))
    obtain ⟨Q, L, hQ, hL, step⟩ := next j (Nat.lt_succ_self _) (R j) (hgood j le_rfl)
    refine ⟨Function.update R (j + 1) Q, Function.update keys j L, ?_, ?_, ?_⟩
    · simpa using hzero
    · intro i hi
      by_cases he : i = j + 1
      · subst i
        simpa using hQ
      · rw [Function.update_of_ne he]
        exact hgood i (by omega)
    · intro i hi
      by_cases he : i = j
      · subst i
        simpa [Function.update_of_ne (show j ≠ j + 1 by omega)] using And.intro hL step
      · rw [Function.update_of_ne he, Function.update_of_ne (show i ≠ j + 1 by omega),
          Function.update_of_ne (show i + 1 ≠ j + 1 by omega)]
        exact hstep i (by omega)

theorem install_rounds {a b : Wire} {k : Val a → Val b → F} {d cap j : ℕ}
    (P : Encoded F (copies a d) (copies b d)) (good : ℕ → Encoded F (copies a d) (copies b d) → Prop)
    (start : good 0 P) (hj : 0 < j) (hcap : 3 ≤ cap)
    (state : P.snapshot.state) (z : F)
    (exactPower : (fun x y => z * P.snapshot.eval state x y) = power k d)
    (cost limit : ℕ → ℕ)
    (next : ∀ i < j, ∀ Q : Encoded F (copies a d) (copies b d), good i Q →
      ∃ (R : Encoded F (copies a d) (copies b d)) (L : Finset (Table F)),
        good (i + 1) R ∧ L.card ≤ limit i ∧ Transforms F cap L Q.snapshot R.snapshot (cost i))
    (endCost endLimit : ℕ)
    (terminal : ∀ Q : Encoded F (copies a d) (copies b d), good j Q →
      ∃ L : Finset (Table F), L.card ≤ endLimit ∧ Finishes F cap L Q.snapshot endCost) :
    ∃ I : Installation k d, I.u = cap ∧
      I.labels.card ≤ (∑ i ∈ range j, limit i) + endLimit ∧
      I.cost ≤ 140 * (P.snapshot.port.width + d * (wd a + wd b)) +
        (∑ i ∈ range j, cost i) + endCost + 1 := by
  classical
  obtain ⟨R, keys, hzero, hgood, hstep⟩ := choose_rounds P good start cost limit next
  obtain ⟨L, hL, finish⟩ := terminal (R j) (hgood j le_rfl)
  have hin : ∃ state : (R 0).snapshot.state, (fun x y => z * (R 0).snapshot.eval state x y) = power k d := by
    rw [hzero]
    exact ⟨state, exactPower⟩
  obtain ⟨i, hi⟩ := hin
  obtain ⟨I, hu, _, hk, hc⟩ := Encoded.install_sequence R keys L cost hj hcap i z hi
    (fun l hl => (hstep l hl).2) finish
  refine ⟨I, hu, hk.trans (Nat.add_le_add ?_ hL), ?_⟩
  · exact sum_le_sum (fun l hl => (hstep l (mem_range.mp hl)).1)
  · simpa only [hzero] using hc

end Unification.OmegaNetworks.Compression.Rounds.Encoded
end

/-! # Installing a sequence with a uniform per-stage cost -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Encoded

open Assembly Finset

variable {F : Type} [Field F] {x y : Wire}

theorem install_with_bounds {k : Val x → Val y → F} {d cap j labelLimit : ℕ}
    (P : Encoded F (copies x d) (copies y d))
    (good : ℕ → Encoded F (copies x d) (copies y d) → Prop)
    (start : good 0 P) (hj : 0 < j) (hcap : 3 ≤ cap)
    (state : P.snapshot.state) (z : F)
    (exactPower : (fun a b => z * P.snapshot.eval state a b) = power k d)
    (budget : ℝ) (hb : 0 ≤ budget)
    (startCost : ((140 * (P.snapshot.port.width + d * (wd x + wd y)) + 1 : ℕ) : ℝ) ≤ budget)
    (next : ∀ i < j, ∀ Q : Encoded F (copies x d) (copies y d), good i Q →
      ∃ (R : Encoded F (copies x d) (copies y d)) (L : Finset (Table F)) (u m : ℕ),
        good (i + 1) R ∧ L.card ≤ labelLimit ∧ u ≤ cap ∧ (m : ℝ) ≤ budget ∧
        Transforms F u L Q.snapshot R.snapshot m)
    (terminal : ∀ Q : Encoded F (copies x d) (copies y d), good j Q →
      ∃ (L : Finset (Table F)) (u m : ℕ),
        L.card ≤ labelLimit ∧ u ≤ cap ∧ (m : ℝ) ≤ budget ∧ Finishes F u L Q.snapshot m) :
    ∃ I : Installation k d, I.u = cap ∧ I.labels.card ≤ (j + 1) * labelLimit ∧
      (I.cost : ℝ) ≤ (j + 2) * budget := by
  let w := ⌊budget⌋₊
  have next' i (hi : i < j) Q (hQ : good i Q) :
      ∃ (R : Encoded F (copies x d) (copies y d)) (L : Finset (Table F)),
        good (i + 1) R ∧ L.card ≤ labelLimit ∧ Transforms F cap L Q.snapshot R.snapshot w := by
    obtain ⟨R, L, u, m, hr, hl, hu, hm, ht⟩ := next i hi Q hQ
    exact ⟨R, L, hr, hl, (ht.mono (Nat.le_floor hm)).widen hu Set.Subset.rfl⟩
  have terminal' Q (hQ : good j Q) :
      ∃ L : Finset (Table F), L.card ≤ labelLimit ∧ Finishes F cap L Q.snapshot w := by
    obtain ⟨L, u, m, hl, hu, hm, ht⟩ := terminal Q hQ
    obtain ⟨f, hf, he⟩ := ht.widen hu Set.Subset.rfl
    exact ⟨L, hl, f, hf.mono (Nat.le_floor hm), he⟩
  obtain ⟨I, hi, hl, hcost⟩ := install_rounds P good start hj hcap state z exactPower
    (fun _ => w) (fun _ => labelLimit) next' w labelLimit terminal'
  simp only [sum_const, card_range, nsmul_eq_mul] at hl hcost
  change I.labels.card ≤ j * labelLimit + labelLimit at hl
  change I.cost ≤ _ + j * w + w + 1 at hcost
  refine ⟨I, hi, hl.trans_eq (by rw [add_mul, one_mul]), ?_⟩
  have hf : (w : ℝ) ≤ budget := Nat.floor_le hb
  have hprod := mul_le_mul_of_nonneg_left hf (show (0 : ℝ) ≤ j by positivity)
  have hc : (I.cost : ℝ) ≤ (140 : ℝ) * (P.snapshot.port.width + d * (wd x + wd y)) +
      (j : ℝ) * w + w + 1 := by exact_mod_cast hcost
  push_cast at startCost
  nlinarith only [hc, startCost, hf, hprod]

end Unification.OmegaNetworks.Compression.Rounds.Encoded
end

/-! # Uniform assembly with one common arity ceiling -/

noncomputable section
namespace Unification.OmegaNetworks.Compression.Rounds.Levels

open Assembly Filter

variable {δ : ℝ} {p : Design δ} {M T₀ : ℕ} {a b ξ : ℝ}

/-- A family of round invariants with a bounded initial encoding,
a transition from each nonterminal level and a terminal evaluator.
Both the dictionary and arity limits apply separately to each step. -/
def Trace {F : Type} [Field F] {x y : Wire} (v : Levels p M) (n m : ℕ) (a C : ℝ)
    (r q B s : ℕ) (k : Val x → Val y → F) : Prop :=
  let h : ℝ := Nat.clog 2 n
  let W := C * (Real.log h) ^ r * h ^ (a * δ / 12)
  let budget := W * v.expense h m (wd x + wd y) q
  let cap := W * (p.D * (v.finalWidth : ℝ))
  let menu := B * (Nat.clog 2 n) ^ s
  ∃ (P : Encoded F (copies x v.batch) (copies y v.batch))
    (good : ℕ → Encoded F (copies x v.batch) (copies y v.batch) → Prop)
    (i : P.snapshot.state) (z : F),
    good 0 P ∧
    (fun a b => z * P.snapshot.eval i a b) = power k v.batch ∧
    ((140 * (P.snapshot.port.width + v.batch * (wd x + wd y)) + 1 : ℕ) : ℝ) ≤ budget ∧
    (∀ j < v.j, ∀ Q, good j Q →
      ∃ (R : Encoded F (copies x v.batch) (copies y v.batch)) (L : Finset (Table F)) (u t : ℕ),
        good (j + 1) R ∧ L.card ≤ menu ∧ (u : ℝ) ≤ cap ∧ (t : ℝ) ≤ budget ∧
          Transforms F u L Q.snapshot R.snapshot t) ∧
    (∀ Q, good v.j Q →
      ∃ (L : Finset (Table F)) (u t : ℕ), L.card ≤ menu ∧ (u : ℝ) ≤ cap ∧ (t : ℝ) ≤ budget ∧
        Finishes F u L Q.snapshot t)

/-- The per-round bounds fit the installation budget for every sufficiently
large size, uniformly over the field and the tensor. -/
theorem installed_trace (ha : 0 < a) (ha' : a ≤ 1) (hδ : 0 < δ)
    (C : ℝ) (hC : 1 ≤ C) (r q B s : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M) (m : ℕ), v.Suits n T₀ a b ξ →
      ∀ (F : Type) [Field F] (x y : Wire) (k : Val x → Val y → F),
      v.Trace n m a C r q B s k →
        v.Installed n m (p.groupRate * q) a k := by
  have hl := (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1
  filter_upwards [hl, Levels.installed_of_round_budget (p:=p) (R:=M) (T₀:=T₀) (b:=b)
    (ξ:=ξ) ha ha' hδ C r q B s] with n hlog bound v m ok F _ x y k
  rintro ⟨P, good, i, z, h₀, exactPower, initial, next, final⟩
  let h : ℝ := Nat.clog 2 n
  let W := C * (Real.log h) ^ r * h ^ (a * δ / 12)
  let budget := W * v.expense h m (wd x + wd y) q
  let cap := W * (p.D * (v.finalWidth : ℝ))
  let menu := B * (Nat.clog 2 n) ^ s
  have hh : 1 ≤ h := ok.2.1.le
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hlog)) (Real.one_le_rpow hh (by positivity))
  have hD : (3 : ℝ) ≤ p.D := by exact_mod_cast (show 3 ≤ p.D by have := p.large; omega)
  have hwidth : (1 : ℝ) ≤ v.finalWidth := by
    exact_mod_cast (show 1 ≤ v.finalWidth by unfold Levels.finalWidth; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hcap : (3 : ℝ) ≤ cap := hD.trans
    ((le_mul_of_one_le_right (by positivity) hwidth).trans (le_mul_of_one_le_left (by positivity) hW))
  have hpos : 0 ≤ cap := (by norm_num : (0 : ℝ) ≤ 3).trans hcap
  have hbudget : 0 ≤ budget := by unfold budget W Levels.expense Levels.finalBudget; positivity
  have next' j (hj : j < v.j) Q (hq₀ : good j Q) :
      ∃ (R : Encoded F (copies x v.batch) (copies y v.batch)) (L : Finset (Table F)) (u t : ℕ),
        good (j + 1) R ∧ L.card ≤ menu ∧ u ≤ ⌊cap⌋₊ ∧ (t : ℝ) ≤ budget ∧
          Transforms F u L Q.snapshot R.snapshot t := by
    obtain ⟨R, L, u, t, hR, hL, hu, ht, hnet⟩ := next j hj Q hq₀
    exact ⟨R, L, u, t, hR, hL, Nat.le_floor hu, ht, hnet⟩
  have final' Q (hq₀ : good v.j Q) :
      ∃ (L : Finset (Table F)) (u t : ℕ), L.card ≤ menu ∧ u ≤ ⌊cap⌋₊ ∧ (t : ℝ) ≤ budget ∧
        Finishes F u L Q.snapshot t := by
    obtain ⟨L, u, t, hL, hu, ht, hnet⟩ := final Q hq₀
    exact ⟨L, u, t, hL, Nat.le_floor hu, ht, hnet⟩
  obtain ⟨I, hu, hL, hs⟩ := P.install_with_bounds good h₀ ok.1
    (Nat.le_floor (by simpa using hcap)) i z exactPower budget hbudget initial next' final'
  refine bound v m ok F x y k I hL ?_ ?_
  · simpa only [abs_of_nonneg (zero_le_one.trans hC)] using hs
  · have hc : (I.u : ℝ) ≤ cap := by rw [hu]; exact Nat.floor_le hpos
    have hsum : (1 : ℝ) ≤ (v.j : ℝ) + 2 := by
      have := Nat.cast_nonneg (α := ℝ) v.j
      linarith
    have hle : (I.u : ℝ) ≤ (v.j + 2) * cap :=
      hc.trans (le_mul_of_one_le_left hpos hsum)
    simpa only [abs_of_nonneg (zero_le_one.trans hC)] using hle

end Unification.OmegaNetworks.Compression.Rounds.Levels
end
