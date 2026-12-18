-- SPDX-License-Identifier: Apache-2.0
-- Adapted to the local network namespace and list estimates.
import Unification.OmegaNetworks.HardColoring
import Unification.OmegaNetworks.HardAlphabet
import Unification.OmegaNetworks.Services
import Unification.OmegaNetworks.HardDiagram
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

section
/-! # Products of weights on disjoint sets of named bits -/

namespace Unification.OmegaNetworks.Install

private def optionSlots {V : Type} (I : Option V → Type) :
    I none ⊕ (Σ v : V, I (some v)) ≃ (Σ v, I v) where
  toFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  invFun
    | ⟨none, i⟩ => .inl i
    | ⟨some v, i⟩ => .inr ⟨v, i⟩
  left_inv := by rintro (i|⟨v, i⟩) <;> rfl
  right_inv := by rintro ⟨_|v, i⟩ <;> rfl

/-- Parallel deterministic circuits with disjoint local inputs. -/
theorem BNet.sigma {F : Type} [Field F] {V : Type} [Fintype V]
    {I J : V → Type} [∀ v, Fintype (I v)] [∀ v, Fintype (J v)]
    (f : ∀ v, (I v → Bool) → J v → Bool) {m : V → ℕ} (h : ∀ v, BNet F (f v) (m v)) :
    BNet F (fun (x : (Σ v, I v) → Bool) (j : Σ v, J v) =>
      f j.1 (fun i => x ⟨j.1, i⟩) j.2) (∑ v, m v) := by
  classical
  revert V
  apply Fintype.induction_empty_option
  · intro A B _ e ih I J _ _ f m h
    let := Fintype.ofEquiv B e.symm
    have k := ih (fun v => f (e v)) (fun v => h (e v))
    rw [← e.sum_comp m]
    let p := Equiv.sigmaCongrLeft (β := J) e
    convert k.rename (Equiv.sigmaCongrLeft e) p using 1
    funext x j
    obtain ⟨y, rfl⟩ := p.surjective j
    let g (z : Σ v, J (e v)) := f (e z.1) (fun i => x ⟨e z.1, i⟩) z.2
    exact congrArg g (p.symm_apply_apply y).symm
  · intro I J _ _ f m h
    let : IsEmpty (Σ v, I v) := ⟨fun p => p.1.elim⟩
    let : IsEmpty (Σ v, J v) := ⟨fun p => p.1.elim⟩
    apply BNet.of_layout (a := .unit) (b := .unit) (Equiv.equivEmpty _) (Equiv.equivEmpty _)
    rw [Fintype.sum_empty]
    exact DNet.id F .unit
  · intro V _ ih I J _ _ f m h
    have k := ih (fun v => f (some v)) (fun v => h (some v))
    rw [Fintype.sum_option]
    convert ((h none).parallel k).rename (optionSlots I) (optionSlots J) using 1
    funext x j
    rcases j with ⟨_|v, j⟩ <;> rfl

/-- Read a common input into an arbitrary finite collection of circuits. -/
theorem BNet.collect {F I J V : Type} [Field F] [Fintype I] [Fintype J] [Fintype V]
    (f : V → (I → Bool) → J → Bool) {m : ℕ} (h : ∀ v, BNet F (f v) m) :
    BNet F (fun x (t : V × J) => f t.1 x t.2)
      (Fintype.card I + Fintype.card V * (2 * Fintype.card I + m)) := by
  have k := ((BNet.sigma f h).pull (fun p => p.2)).rename (Equiv.refl I) (Equiv.sigmaEquivProd V J)
  apply k.mono
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  exact le_of_eq (by ring)

namespace Weight

/-- The cost of a disjoint product is at most the sum of local costs,
even if each factor uses its own set of coordinates. -/
theorem sigma_prod {F : Type} [Field F] {V : Type} [Fintype V]
    {I : V → Type} [∀ v, Fintype (I v)]
    (f : ∀ v, (I v → Bool) → F) {m : V → ℕ} (h : ∀ v, Weight F (f v) (m v)) :
    Weight F (fun x : (Σ v, I v) → Bool => ∏ v, f v (fun i => x ⟨v, i⟩)) (∑ v, m v) := by
  classical
  revert V
  apply Fintype.induction_empty_option
  · intro A B _ e ih I _ f m h
    let := Fintype.ofEquiv B e.symm
    have k := ih (fun v => f (e v)) (fun v => h (e v))
    rw [← e.sum_comp m]
    convert k.rename (Equiv.sigmaCongrLeft e) using 1
    funext x
    rw [← e.prod_comp]
    rfl
  · intro I _ f m h
    have : IsEmpty (Σ v, I v) := ⟨fun p => p.1.elim⟩
    apply of_layout (a := .unit) (Equiv.equivEmpty _)
    exact ⟨0, Nat.zero_le _, by simpa using (Net.empty (F := F))⟩
  · intro V _ ih I _ f m h
    have k := ih (fun v => f (some v)) (fun v => h (some v))
    rw [Fintype.sum_option]
    convert ((h none).parallel k).rename (optionSlots I) using 1
    funext x
    rw [Fintype.prod_option]
    rfl

/-- Enable a factor with one control bit. On the inactive branch its
weight is one, independently of its private assignments. -/
theorem branch {F I : Type} [Field F] [Fintype I] {f : (I → Bool) → F} {m : ℕ}
    (h : Weight F f m) :
    Weight F (fun x : Unit ⊕ I → Bool => if x (.inl ()) then f (x ∘ Sum.inr) else 1)
      (1000 * (m + Fintype.card I + 1)) := by
  have hf (b : Unit → Bool) :
      Weight F (fun x => if b () then f x else 1) (m + Fintype.card I) := by
    by_cases hb : b () = true
    · simpa [hb] using h.mono (Nat.le_add_right m (Fintype.card I))
    · intro a i
      obtain ⟨v, hv, hs⟩ := DNet.discard F a
      refine ⟨v, ?_, ?_⟩
      · rw [Fintype.card_congr i, card_slots]
        omega
      · simpa [hb] using hs
  apply (switch _ hf).mono
  simp [switchCost, localCost]
  omega

end Weight
end Unification.OmegaNetworks.Install
end

section
/-!
# Efficient high-arity tables

A diagram may use a high-arity table if its scalar entries have a
trivalent realization of size quasilinear in its arity. The processor
needs only a circuit description for this table.
-/

namespace Unification.OmegaNetworks.Processor

open Install
variable {F : Type} [Field F] {a b : Wire}

abbrev PortsOf (T : Table F) := slots T.1 ⊕ slots T.2.1

def weight (T : Table F) (s : PortsOf T → Bool) : F :=
  T.2.2 ((bits T.1).symm (s ∘ Sum.inl)) ((bits T.2.1).symm (s ∘ Sum.inr))

private theorem of_net {k : Val a → Val b → F} {m : ℕ} (h : Net F a b k m) :
    Weight F (weight ⟨a, b, k⟩) (m + wd b) := by
  have t := ((h.par (Tagged.cap b)).pre (.assoc a b b)).post (.swap _ _)
  apply Weight.of_layout (a := .pair a b) (.refl _)
  refine ⟨m + wd b, le_rfl, ?_⟩
  convert t.trace using 1
  funext x y
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change k ((bits a).symm (bits a x.1)) ((bits b).symm (bits b x.2)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A common overhead bound for each argument and vertex. -/
def rate (K q D : ℕ) := 2 + K * (1 + Nat.clog 2 (1 + D)) ^ q

theorem weight_cheap {T : Table F} {K q D : ℕ} (hd : arity T ≤ D)
    (ht : arity T ≤ 3 ∨ T ∈ Cheap F K q) :
    Weight F (weight T) ((1 + arity T) * rate K q D) := by
  have hi : wd T.2.1 ≤ arity T := Nat.le_add_left _ _
  rcases ht with ht | ⟨m, hm, hn⟩
  · refine (of_net (Net.table _ _ T.2.2 ht)).mono ?_
    unfold rate
    exact (Nat.add_le_add_left hi 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine (of_net hn).mono ?_
    calc
      _ ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + arity T)) ^ q + arity T := Nat.add_le_add hm hi
      _ ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + D)) ^ q + arity T := by gcongr
      _ ≤ _ := by unfold rate; ring_nf; omega

end Unification.OmegaNetworks.Processor
end

section
/-!
# Arithmetic on count fields in public reports

A fixed nonnegative linear combination of input bits requires only
linear work times the register width. The output is modulo the size
of the register. Comparisons below require explicit no-overflow bounds.
-/

namespace Unification.OmegaNetworks.Processor

open Install Coloring
variable {F I J : Type} [Field F] {w m n : ℕ}

def digits (w k : ℕ) : slots (word w) → Bool := (Control.decode w).symm (Fin.ofNat (2 ^ w) k)

def Register (F : Type) [Field F] (w : ℕ) (f : (I → Bool) → ℕ) (m : ℕ) :=
  BNet F (fun x => digits w (f x)) m

namespace Register

variable {f : (I → Bool) → ℕ}

theorem mono (h : Register F w f m) (le : m ≤ n) : Register F w f n := BNet.mono h le

theorem rename (h : Register F w f m) (e : I ≃ J) :
    Register F w (fun x => f (x ∘ e)) m := BNet.rename h e (.refl _)

theorem const [Fintype I] (k : ℕ) :
    Register F w (fun _ : I → Bool => k) (Fintype.card I + 16 * w) := by
  have h : Depends (fun _ : I → Bool => digits w k) 0 :=
    fun _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
  simpa [Register, localCost] using h.bnet F

private theorem of_bit (k : ℕ) :
    Register F w (fun x : Unit → Bool => if x () then k else 0) (1 + 34 * w) := by
  have h : Depends (fun x : Unit → Bool => digits w (if x () then k else 0)) 1 := by
    intro i
    exact ⟨{()}, by simp, fun x y h => by simp only [h () (by simp)]⟩
  simpa [Register, localCost] using h.bnet F

theorem add_disjoint [Fintype I] [Fintype J] {g : (J → Bool) → ℕ}
    (h : Register F w f m) (k : Register F w g n) :
    Register F w (fun x => f (x ∘ Sum.inl) + g (x ∘ Sum.inr)) (m + n + 10000 * (1 + w)) := by
  have hb := (BNet.parallel h k).comp (numeric_add F w)
  unfold Register
  convert hb using 1
  funext x
  let i := f (x ∘ Sum.inl)
  let j := g (x ∘ Sum.inr)
  change digits w (i + j) = (Control.decode w).symm
    (Control.decode w (digits w i) + Control.decode w (digits w j))
  simp only [digits, Equiv.apply_symm_apply]
  exact congrArg _ (Fin.ext (Nat.add_mod i j (2 ^ w)))

private def optionEquiv (I : Type) : Unit ⊕ I ≃ Option I :=
  ⟨Sum.elim (fun _ => none) some, fun x => x.elim (.inl ()) Sum.inr,
    by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩

theorem weighted [Fintype I] (F : Type) [Field F] (w : ℕ) (k : I → ℕ) :
    Register F w (fun x => ∑ i, if x i then k i else 0)
      (20000 * (1 + Fintype.card I) * (1 + w)) := by
  classical
  revert I
  apply Fintype.induction_empty_option
  · intro A B _ e ih k
    let _ := Fintype.ofEquiv B e.symm
    rw [← Fintype.card_congr e]
    convert (ih (k ∘ e)).rename e using 1
    funext x
    rw [← e.sum_comp]
    rfl
  · intro k
    simp only [Fintype.sum_empty]
    exact (const 0).mono (by simp; omega)
  · intro I _ ih k
    have h := ((of_bit (F := F) (w := w) (k none)).add_disjoint (ih (k ∘ some))).rename (optionEquiv I)
    simp_rw [Fintype.sum_option]
    apply h.mono
    rw [Fintype.card_option]
    ring_nf
    omega

theorem less [Fintype I] {g : (I → Bool) → ℕ}
    (h : Register F w f m) (k : Register F w g n)
    (hf : ∀ x, f x < 2 ^ w) (hg : ∀ x, g x < 2 ^ w) :
    BNet F (fun x (_ : Unit) => decide (f x < g x)) (5 * Fintype.card I + m + n + 1000 * (1 + w)) := by
  have hb := (BNet.pair h k).comp (numeric_lt F w)
  convert hb using 1
  funext x i
  change _ = decide (Control.decode w (digits w (f x)) < Control.decode w (digits w (g x)))
  simp only [digits, Equiv.apply_symm_apply]
  change _ = decide (f x % 2 ^ w < g x % 2 ^ w)
  rw [Nat.mod_eq_of_lt (hf x), Nat.mod_eq_of_lt (hg x)]

end Register
end Unification.OmegaNetworks.Processor
end

section
/-! # Addresses in a concatenation of variable-width records -/

namespace Unification.OmegaNetworks.Processor

open Finset
variable {J : Type} [Fintype J] [LinearOrder J] (w : J → ℕ)

/-- Zero-based start position in the concatenation. -/
def start (j : J) := ∑ i ∈ univ.filter (fun i => i < j), w i

theorem start_le (j : J) (s : Finset J) (h : ∀ i ≤ j, i ∈ s) :
    start w j + w j ≤ ∑ i ∈ s, w i := by
  let t := univ.filter (fun i => i < j)
  have ht : insert j t ⊆ s := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact h _ le_rfl
    · exact h i (mem_filter.mp hi).2.le
  have hh := sum_le_sum_of_subset (f := w) ht
  rw [sum_insert (by simp [t])] at hh
  exact (Nat.add_comm _ _).le.trans hh

theorem start_left (i j : J) (h : i < j) : start w i + w i ≤ start w j :=
  start_le w i _ (fun _ hk => mem_filter.mpr ⟨mem_univ _, hk.trans_lt h⟩)

theorem serial_rank {t : ℕ} (ht : Fintype.card (Lex (Σ i, Fin (w i))) = t)
    (s : Lex (Σ i, Fin (w i))) :
    ((Fintype.orderIsoFinOfCardEq _ ht).symm s).val = start w s.1 + s.2.val := by
  let f (p : Lex (Σ i, Fin (w i))) : Fin t := ⟨start w p.1 + p.2.val, by
    have h := start_le w p.1 univ (fun _ _ => mem_univ _)
    have he : ∑ i, w i = t := by simpa using ht
    exact (Nat.add_lt_add_left p.2.isLt _).trans_le (h.trans_eq he)⟩
  have hm : StrictMono f := by
    intro p q hp
    rcases Sigma.Lex.lt_def.mp hp with hl|⟨he, hl⟩
    · exact ((Nat.add_lt_add_left p.2.isLt _).trans_le (start_left w _ _ hl)).trans_le
        (Nat.le_add_right _ _)
    · obtain ⟨i, u⟩ := p
      obtain ⟨j, v⟩ := q
      change i = j at he
      subst j
      exact Nat.add_lt_add_left hl _
  have hs := (Fintype.bijective_iff_injective_and_card f).2 ⟨hm.injective, by simpa using ht⟩
  rw [Subsingleton.elim (Fintype.orderIsoFinOfCardEq _ ht).symm
    (StrictMono.orderIsoOfSurjective f hm hs.2)]
  rfl

end Unification.OmegaNetworks.Processor
end

section
/-!
# Canonical dyadic allocation

A slot contains a processor number or a sentinel larger than every
processor number. Ordering the slots of each capacity makes the assignment
unique. Otherwise the contraction could count a transcript several times.
-/

namespace Unification.OmegaNetworks.Transcript
open Finset

def seats (P V j : ℕ) := min P (2 * V / 2 ^ j)

abbrev Slot (P V k : ℕ) := Σ j : Fin (k + 1), Fin (seats P V j.val)

def capacity {P V k : ℕ} (s : Slot P V k) := 2 ^ s.1.val

theorem card_slots (P V k : ℕ) : Fintype.card (Slot P V k) ≤ (k + 1) * P := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ _ : Fin (k + 1), P := sum_le_sum fun _ _ => min_le_left _ _
    _ = _ := by simp

theorem sum_capacity (P V k : ℕ) : ∑ s : Slot P V k, capacity s ≤ (k + 1) * (2 * V) := by
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ _ : Fin (k + 1), 2 * V := by
      apply sum_le_sum
      intro j _
      simp only [capacity, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    _ = _ := by simp

variable {P V k : ℕ}

/-- All processors charged in the dyadic interval ending at `2^j`. -/
def bucket (charge : Fin P → ℕ) (j : ℕ) := univ.filter fun i => Nat.clog 2 (charge i) = j

theorem pow_clog_le_twice {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases h : 1 < x
  · have hlt := Nat.pow_pred_clog_lt_self 2 h
    have hpos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) h
    rw [show Nat.clog 2 x = (Nat.clog 2 x).pred + 1 from (Nat.succ_pred_eq_of_pos hpos).symm, pow_succ']
    omega
  · have : x = 1 := by omega
    subst x
    decide

theorem bucket_capacity {charge : Fin P → ℕ} (hpos : ∀ i, 0 < charge i)
    (hsum : ∑ i, charge i ≤ V) (j : ℕ) : (bucket charge j).card ≤ seats P V j := by
  apply le_min
  · simpa using (bucket charge j).card_le_univ
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ = ∑ _ ∈ bucket charge j, 2 ^ j := by simp
      _ ≤ ∑ i ∈ bucket charge j, 2 * charge i := by
        refine sum_le_sum fun i hi => ?_
        rw [← (mem_filter.mp hi).2]
        exact pow_clog_le_twice (hpos i)
      _ ≤ ∑ i, 2 * charge i := sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * V := by simp only [two_mul, sum_add_distrib]; omega

/-- Every listed processor occurs once, in the initial sorted segment.
The last element of `Fin (P+1)` denotes an unused slot. -/
def OrderedSeats {n : ℕ} (s : Finset (Fin P)) (f : Fin n → Fin (P + 1)) : Prop :=
  Monotone f ∧ (∀ x, (∃ i, f i = x.castSucc) ↔ x ∈ s) ∧
    ∀ i j, f i = f j → f i ≠ Fin.last P → i = j

theorem unique_seats {n : ℕ} (s : Finset (Fin P)) (hs : s.card ≤ n) :
    ∃! f : Fin n → Fin (P + 1), OrderedSeats s f := by
  let seq := s.orderEmbOfFin rfl
  let f (i : Fin n) := if hi : i.val < s.card then (seq ⟨i, hi⟩).castSucc else Fin.last P
  have good : OrderedSeats s f := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      by_cases h : j.val < s.card
      · have h' : i.val < s.card := lt_of_le_of_lt hij h
        simp only [f, dite_eq_left h, dite_eq_left h']
        exact seq.monotone hij
      · rw [show f j = Fin.last P by simp [f, h]]; exact Fin.le_last _
    · intro x
      constructor
      · rintro ⟨i, he⟩
        have hi : i.val < s.card := by
          by_contra! hh
          rw [show f i = Fin.last P by simp [f, hh.not_gt]] at he
          exact Fin.castSucc_ne_last x he.symm
        simp only [f, dite_eq_left hi, Fin.castSucc_inj] at he
        exact he ▸ s.orderEmbOfFin_mem rfl _
      · intro hx
        obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨x, hx⟩
        refine ⟨Fin.castLE hs j, ?_⟩
        simp only [f, Fin.val_castLE, dite_eq_left j.isLt, Fin.eta]
        exact congrArg (fun p : s => p.val.castSucc) hj
    · intro i j he hi
      have h₁ : i.val < s.card := by by_contra! h; exact hi (dite_eq_right h.not_gt)
      have h₂ : j.val < s.card := by by_contra! h; exact hi (he.trans (dite_eq_right h.not_gt))
      simp only [f, dite_eq_left h₁, dite_eq_left h₂, Fin.castSucc_inj] at he
      exact Fin.ext (congrArg (fun z : Fin s.card => z.val) (seq.injective he))
  refine ⟨f, good, fun g hg => funext fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have aux (a b : Fin n → Fin (P + 1)) (ha : OrderedSeats s a) (hb : OrderedSeats s b)
        (prev : ∀ j, j < i → a j = b j) : ¬a i < b i := by
      intro h
      have hlast : a i ≠ Fin.last P := ne_of_lt (h.trans_le (Fin.le_last _))
      obtain ⟨x, hx⟩ := Fin.exists_castSucc_eq.mpr hlast
      obtain ⟨j, hj⟩ := (hb.2.1 x).mpr ((ha.2.1 x).mp ⟨i, hx.symm⟩)
      have hji : j < i := lt_of_not_ge (fun hle => (hb.1 hle).not_gt (hj.trans hx ▸ h))
      have eq : a i = a j := hx.symm.trans (hj.symm.trans (prev j hji).symm)
      exact hji.ne' (ha.2.2 i j eq hlast)
    exact le_antisymm (le_of_not_gt (aux f g good hg (fun j hj => (ih j hj).symm)))
      (le_of_not_gt (aux g f hg good ih))

end Unification.OmegaNetworks.Transcript
end

section
/-!
# Realizing a weighted sum of products

Each factor receives its own list of argument positions from a common
tape. Positions may be repeated or unused. Summation is over all private
bits, with multiplicity, in the ground field.
-/

namespace Unification.OmegaNetworks

variable {F : Type} [Field F] {a b : Wire} {u s : ℕ} {L : Set (Table F)}

theorem Wide.trivalent {k : Val a → Val b → F} (h : Wide F 3 L a b k s) :
    ∃ v ≤ s, Net F a b k v := by
  obtain ⟨G, he, had, hc⟩ := h.diagram
  refine ⟨Fintype.card G.V, ?_, he ▸ G.net (fun v => (had v).1)⟩
  rw [← hc]
  unfold Diagram.cost
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact Nat.le_add_right _ _

namespace Transcript

open Install

variable {I : Type} [Fintype I] (A : I → Wire) (k : (i : I) → Val (A i) → F)
variable (cost : I → ℕ)

-- Collect the factor tables first. Duplicating the tape once per factor
-- would charge the entire tape even for a local read.
private theorem collect {c : Wire} (read : (i : I) → slots (A i) → slots c)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ (d : Wire) (r : slots d → slots c) (f : Val d → F) (t : ℕ),
      Wide F u L d .unit (fun x _ => f x) t ∧
      t ≤ ∑ i, cost i ∧ ∀ x, f (project r x) = ∏ i, k i (project (read i) x) := by
  classical
  generalize (Finset.univ : Finset I) = S
  induction S using Finset.induction_on with
  | empty => exact ⟨.unit, Empty.elim, fun _ => 1, 0, .empty, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨d, r, f, t, hf, ht, he⟩ := ih
    obtain ⟨n, hn, hk⟩ := h i
    refine ⟨.pair (A i) d, Sum.elim (read i) r, fun x => k i x.1 * f x.2, n + t,
      (hk.par hf).post (.unit' _), by rw [Finset.sum_insert hi]; omega, ?_⟩
    intro x
    rw [Finset.prod_insert hi, ← he]
    rfl

variable {c : Wire} (read : (i : I) → slots (A i) → slots (.pair (.pair a b) c))

def value (x : Val a) (y : Val b) :=
  ∑ z : Val c, ∏ i, k i (project (read i) ((x, y), z))

private theorem close (hu : 3 ≤ u) {v : ℕ} (f : Val (.pair (.pair a b) c) → F)
    (hf : Wide F u L (.pair (.pair a b) c) .unit (fun x _ => f x) v) :
    ∃ s ≤ v + 4 * (wd b + wd c), Wide F u L a b (fun x y => ∑ z : Val c, f ((x, y), z)) s := by
  obtain ⟨t, ht, cup⟩ := (Net.cup F b).includeWide (L := L) hu
  have ones (d : Wire) : Net F .unit d (fun _ _ => 1) (wd d) := by
    induction d with
    | bit => exact .table _ _ _ (by decide)
    | unit => exact .empty
    | pair _ _ ih ig => simpa only [wd, one_mul] using (ih.par ig).pre (.unit' _)
  obtain ⟨q, hq, free⟩ := (ones c).includeWide (L := L) hu
  have h₁ := ((hf.par free).pre (.unit' _)).trace
  have h₂ := (((h₁.par cup).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + q + t, by omega, ?_⟩
  simpa only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h₂

theorem wide (hu : 3 ≤ u)
    (h : ∀ i, ∃ t ≤ cost i, Wide F u L (A i) .unit (fun x _ => k i x) t) :
    ∃ s ≤ 8 * (wd a + wd b + wd c) + 9 * ∑ i, cost i, Wide F u L a b (value A k read) s := by
  obtain ⟨d, r, f, t, hf, ht, he⟩ := collect A k cost read h
  obtain ⟨n, hn, hp⟩ := project_net F r
  obtain ⟨v, hv, hp⟩ := hp.includeWide (L := L) hu
  have hall : Wide F u L (.pair (.pair a b) c) .unit
      (fun x _ => ∏ i, k i (project (read i) x)) (v + t) := by
    simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he]
      using hp.comp hf
  obtain ⟨s, hs, hw⟩ := close hu _ hall
  have hw' := hf.width
  simp only [wd] at hn hw'
  exact ⟨s, by omega, hw⟩

theorem net (h : ∀ i, ∃ t ≤ cost i, Net F (A i) .unit (fun x _ => k i x) t) :
    ∃ s ≤ 8 * (wd a + wd b + wd c) + 36 * ∑ i, cost i, Net F a b (value A k read) s := by
  have hw (i : I) : ∃ n ≤ 4 * cost i, Wide F 3 ∅ (A i) .unit (fun x _ => k i x) n := by
    obtain ⟨t, ht, hn⟩ := h i
    obtain ⟨n, hm, hn⟩ := hn.wide
    exact ⟨n, hm.trans (Nat.mul_le_mul_left _ ht), hn⟩
  obtain ⟨t, ht, hn⟩ := wide A k _ read le_rfl hw
  obtain ⟨s, hs, h⟩ := hn.trivalent
  rw [← Finset.mul_sum] at ht
  exact ⟨s, by omega, h⟩

end Transcript
end Unification.OmegaNetworks
end

/-! # A fixed weighted transcript on named bits -/

noncomputable section
namespace Unification.OmegaNetworks.Transcript
open Install Classical

variable {F I X Y : Type} [Field F] [Fintype I] [Fintype X] [Fintype Y]
variable {Z : I → Type} [∀ i, Fintype (Z i)]

/-- A value for each possible assignment, obtained by summing over all
hidden bits. Each local factor addresses the public or the hidden tape. -/
def weightedSum (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y)
    (x : X → Bool) : F :=
  ∑ y : Y → Bool, ∏ i, k i (Sum.elim x y ∘ read i)

/-- The cost here counts all ports, including both ends of every wire. -/
def WideWeight (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    {X : Type} (f : (X → Bool) → F) (m : ℕ) : Prop :=
  ∀ (a : Wire) (i : X ≃ slots a), ∃ v ≤ m, Wide F u L a .unit (fun x _ => f (bits a x ∘ i)) v

variable {u : ℕ} {L : Set (Table F)}

omit [Fintype X] in
theorem of_weight {f : (X → Bool) → F} {n : ℕ} (hu : 3 ≤ u) (h : Weight F f n) :
    WideWeight F u L f (4 * n) := by
  intro a i
  obtain ⟨w, hw, h⟩ := h a i
  obtain ⟨v, hv, h⟩ := h.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left 4 hw), h⟩

variable (k : (i : I) → (Z i → Bool) → F) (read : (i : I) → Z i → X ⊕ Y) (cost : I → ℕ)

theorem wide_sum (hu : 3 ≤ u) (h : ∀ i, WideWeight F u L (k i) (cost i)) :
    WideWeight F u L (weightedSum k read)
      (8 * (Fintype.card X + Fintype.card Y) + 9 * ∑ i, cost i) := by
  intro a ix
  let c := word (Fintype.card Y)
  let iy : Y ≃ slots (word (Fintype.card Y)) := Fintype.equivOfCardEq (by simp)
  let A := fun i => word (Fintype.card (Z i))
  let iz (i : I) : Z i ≃ slots (word (Fintype.card (Z i))) := Fintype.equivOfCardEq (by simp)
  let f (i : I) (x : Val (A i)) := k i (bits (A i) x ∘ iz i)
  let place : X ⊕ Y → slots (.pair (.pair a .unit) c) :=
    Sum.elim (fun x => .inl (.inl (ix x))) (fun y => .inr (iy y))
  let r (i : I) := place ∘ read i ∘ (iz i).symm
  obtain ⟨s, hs, hv⟩ := wide A f cost r hu (fun i => h i _ (iz i))
  refine ⟨s, by simpa [wd, c, Fintype.card_congr ix] using hs, ?_⟩
  have he : value (a := a) (b := .unit) (c := c) A f r = fun x _ => weightedSum k read (bits a x ∘ ix) := by
    funext x t
    unfold value weightedSum
    let e := (bits c).trans (iy.symm.arrowCongr (Equiv.refl Bool))
    refine @Fintype.sum_equiv (Val c) (Y → Bool) F (valFintype c) _ _ e _ _ ?_
    intro y
    apply Finset.prod_congr rfl
    intro i _
    apply congrArg (k i)
    funext z
    simp only [Function.comp_apply, bits_project, r, Equiv.symm_apply_apply]
    cases read i z <;> rfl
  rwa [he] at hv

theorem weight_sum (h : ∀ i, Weight F (k i) (cost i)) :
    Weight F (weightedSum k read) (8 * (Fintype.card X + Fintype.card Y) + 36 * ∑ i, cost i) := by
  intro a ix
  obtain ⟨s, hs, hw⟩ := wide_sum k read (fun i => 4 * cost i) le_rfl
    (fun i => of_weight (L := ∅) le_rfl (h i)) a ix
  obtain ⟨t, ht, hn⟩ := hw.trivalent
  rw [← Finset.mul_sum] at hs
  exact ⟨t, by omega, hn⟩

end Unification.OmegaNetworks.Transcript
end
